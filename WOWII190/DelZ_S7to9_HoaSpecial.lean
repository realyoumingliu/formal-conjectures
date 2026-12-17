import WOWII190.DelZ_Absorption_Split
import WOWII190.DelZ_S10_HoaSpecial

/-!
# `DelZ_S7to9_HoaSpecial.lean` — Hoa Window Closure for `s ∈ {7, 8, 9}`, `5 ≤ Δ ≤ s - 2` (0 sorry)

Closes EVERY `(s, Δ, a)` cell in the Hoa window for `7 ≤ s ≤ 9`, `5 ≤ Δ ≤ s - 2`:
1. `split7to9_cert1_ne`: decidable `SplitCert1 s Δ a` certificate; ONLY fails at
   `(8, 6, 2)`, `(9, 6, 2)`, `(9, 7, 2)`.
2. `split7to9_cert2_ne`: decidable `SplitCert2 s Δ a` certificate; ONLY fails at
   `(7, 5, 1)`, `(8, 6, 1)`, `(8, 6, 2)`, `(9, 6, 2)`, `(9, 7, 1)`, `(9, 7, 2)`.
3. `delZ_hoa_branchII_s7to9_special`: closes all 6 `SplitCert2` failures in Branch II
   (`∀ w ∈ W, G.Adj w z`) via `hCase2b_any` (`delZ_case2b_branchII_tight` + 3/4-vertex CDS)
   and single-shot `exists_subset_undom_lt` (`m = Δ - 2`).
4. `delZ_hoa_branchI_s7to9_a1`: closes `(7, 5, 1)`, `(8, 6, 1)`, `(9, 7, 1)` in Branch I
   (where `SplitCert1` passes but `SplitCert2` fails; here `Nb1 = S_W`, `M = ∅`).
5. `delZ_hoa_branchI_s7to9_a2`: closes all 3 `SplitCert1` failures `(8, 6, 2)`, `(9, 6, 2)`,
   `(9, 7, 2)` in Branch I using `delZ_case2b_branchI` (`Δ + a ≤ s`), `exists_subset_undom_lt`,
   3-step greedy (`9 → 6 → 3 → 1` at `(9, 7, 2)`), and `S0 ×ˢ Sr` (`3 * 3 = 9 > 4` at `(8, 6, 2)`).
6. `delZ_absurd_of_hoa_window_s7to9_le_s_sub2`: top-level window closure theorem.
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma split7to9_cert1_ne {s Δ a : ℕ} (hs7 : 7 ≤ s) (hs9 : s ≤ 9)
    (hΔ5 : 5 ≤ Δ) (hΔ_le : Δ ≤ s - 2) (ha : 2 * a + 2 ≤ Δ) (ha1 : 1 ≤ a)
    (hne : ¬ ((s = 8 ∧ Δ = 6 ∧ a = 2) ∨ (s = 9 ∧ Δ = 6 ∧ a = 2) ∨ (s = 9 ∧ Δ = 7 ∧ a = 2))) :
    SplitCert1 s Δ a := by
  have hcheck : ∀ s ∈ List.range' 7 3, ∀ Δ ∈ List.range' 5 3, ∀ a ∈ List.range' 1 2,
      Δ ≤ s - 2 → 2 * a + 2 ≤ Δ →
      ¬ ((s = 8 ∧ Δ = 6 ∧ a = 2) ∨ (s = 9 ∧ Δ = 6 ∧ a = 2) ∨ (s = 9 ∧ Δ = 7 ∧ a = 2)) →
      (List.range' 1 (a + 1)).any (fun q =>
        (decide (q = a + 1) ||
          decide ((s + Δ - a - 1) * Nat.choose (a - 1) (q - 1) < Nat.choose (s - 1) (q - 1))) &&
        (List.range' (a + 1) (Δ - 2 * a - 1)).any (fun u =>
          decide ((2 * Δ - 3 - a) * Nat.choose (Δ + q - 3) u < (Δ - u - a) * Nat.choose s u))) = true := by
    decide
  have h := hcheck s (List.mem_range'.mpr ⟨s - 7, by omega, by omega⟩)
    Δ (List.mem_range'.mpr ⟨Δ - 5, by omega, by omega⟩)
    a (List.mem_range'.mpr ⟨a - 1, by omega, by omega⟩) hΔ_le ha hne
  obtain ⟨q, hqmem, hqok⟩ := List.any_eq_true.mp h
  obtain ⟨hq1, hqu⟩ := Bool.and_eq_true_iff.mp hqok
  obtain ⟨u, humem, huok⟩ := List.any_eq_true.mp hqu
  obtain ⟨iq, hiq, rfl⟩ := List.mem_range'.mp hqmem
  obtain ⟨iu, hiu, rfl⟩ := List.mem_range'.mp humem
  intro _
  refine ⟨1 + 1 * iq, by omega, by omega, ?_, a + 1 + 1 * iu, by omega, by omega, of_decide_eq_true huok⟩
  intro hle
  rcases Bool.or_eq_true_iff.mp hq1 with h1 | h2
  · exact absurd (of_decide_eq_true h1) (by omega)
  · exact of_decide_eq_true h2

lemma split7to9_cert2_ne {s Δ a : ℕ} (hs7 : 7 ≤ s) (hs9 : s ≤ 9)
    (hΔ5 : 5 ≤ Δ) (hΔ_le : Δ ≤ s - 2) (ha : 2 * a + 2 ≤ Δ)
    (hne : ¬ ((s = 7 ∧ Δ = 5 ∧ a = 1) ∨ (s = 8 ∧ Δ = 6 ∧ a = 1) ∨ (s = 8 ∧ Δ = 6 ∧ a = 2) ∨
      (s = 9 ∧ Δ = 6 ∧ a = 2) ∨ (s = 9 ∧ Δ = 7 ∧ a = 1) ∨ (s = 9 ∧ Δ = 7 ∧ a = 2))) :
    SplitCert2 s Δ a := by
  have hcheck : ∀ s ∈ List.range' 7 3, ∀ Δ ∈ List.range' 5 3, ∀ a ∈ List.range' 0 3,
      Δ ≤ s - 2 → 2 * a + 2 ≤ Δ →
      ¬ ((s = 7 ∧ Δ = 5 ∧ a = 1) ∨ (s = 8 ∧ Δ = 6 ∧ a = 1) ∨ (s = 8 ∧ Δ = 6 ∧ a = 2) ∨
        (s = 9 ∧ Δ = 6 ∧ a = 2) ∨ (s = 9 ∧ Δ = 7 ∧ a = 1) ∨ (s = 9 ∧ Δ = 7 ∧ a = 2)) →
      ((List.range' (a + 1) (Δ - 2 * a - 1)).any (fun u =>
          decide ((2 * Δ - 3 - a) * Nat.choose (Δ - 1) u < (Δ - u - a) * Nat.choose (s - 1) u)) ||
       (List.range' 1 (Δ - a - 2)).any (fun u =>
          decide ((2 * Δ - 3 - a) * Nat.choose (Δ - 1) u < (Δ - u - a - 1) * Nat.choose (s - 1) u))) = true := by
    decide
  have h := hcheck s (List.mem_range'.mpr ⟨s - 7, by omega, by omega⟩)
    Δ (List.mem_range'.mpr ⟨Δ - 5, by omega, by omega⟩)
    a (List.mem_range'.mpr ⟨a, by omega, by omega⟩) hΔ_le ha hne
  rcases Bool.or_eq_true_iff.mp h with hb1 | hb2
  · obtain ⟨u, humem, huok⟩ := List.any_eq_true.mp hb1
    obtain ⟨iu, hiu, rfl⟩ := List.mem_range'.mp humem
    exact Or.inl ⟨a + 1 + 1 * iu, by omega, by omega, of_decide_eq_true huok⟩
  · obtain ⟨u, humem, huok⟩ := List.any_eq_true.mp hb2
    obtain ⟨iu, hiu, rfl⟩ := List.mem_range'.mp humem
    exact Or.inr ⟨1 + 1 * iu, by omega, by omega, of_decide_eq_true huok⟩

/-- **Branch II (`∀ w ∈ W, G.Adj w z`) closure for ALL 6 `SplitCert2` failures at `s ∈ {7, 8, 9}`**. -/
lemma delZ_hoa_branchII_s7to9_special (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ a : ℕ}
    (hcell : (s = 7 ∧ Δ = 5 ∧ a = 1) ∨ (s = 8 ∧ Δ = 6 ∧ a = 1) ∨ (s = 8 ∧ Δ = 6 ∧ a = 2) ∨
      (s = 9 ∧ Δ = 6 ∧ a = 2) ∨ (s = 9 ∧ Δ = 7 ∧ a = 1) ∨ (s = 9 ∧ Δ = 7 ∧ a = 2))
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hn : Fintype.card V = 2 * s + Δ)
    (W S_W : Finset V) (hWne : W.Nonempty) (hWdisj : Disjoint W S_W)
    (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_card : s + 3 ≤ W.card + Δ)
    (hSW_eq : S_W.card = s - 1 + a)
    (hW_all_z : ∀ w ∈ W, G.Adj w z) :
    (2 * s : ℝ) ≤ Ls G := by
  have hparams : 7 ≤ s ∧ s ≤ 9 ∧ 5 ≤ Δ ∧ Δ + 2 ≤ s := by
    rcases hcell with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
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
  have hWSW_le : W.card + S_W.card ≤ 2 * s + Δ - 1 := by
    have hle := card_le_card hWSW_sub
    rw [card_union_of_disjoint hWdisj, card_erase_of_mem (mem_univ z), card_univ, hn] at hle
    exact hle
  have hT_card : T.card + W.card + S_W.card = 2 * s + Δ - 1 := by
    dsimp only [T]
    rw [card_sdiff, inter_eq_left.mpr hWSW_sub, card_erase_of_mem (mem_univ z), card_univ,
      card_union_of_disjoint hWdisj, hn]
    omega
  have hT_le : T.card ≤ 2 * Δ - 3 - a := by omega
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
      (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card + M.card + u + 1 ≤ Δ → (2 * s : ℝ) ≤ Ls G := by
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
    · exact delZ_case2b_branchII_tight G hConn z hrest hn W S_W hWdisj hzW hzSW
        hW_all_z hW_nbr hW_card w₀ hw₀W x₀ hx₀T hno (by omega)
    · push Not at hno
      obtain ⟨u₁, hu₁Nw, hx₀u₁⟩ := hno
      have hx₀z_ne : x₀ ≠ z := (mem_erase.mp (mem_sdiff.mp hx₀T).1).1
      have hT_no_W : ∀ w ∈ W, ¬ G.Adj x₀ w := fun w hwW hxw =>
        (mem_sdiff.mp hx₀T).2 (mem_union_right _
          (hW_nbr w hwW (mem_erase.mpr ⟨hx₀z_ne, (G.mem_neighborFinset w x₀).mpr hxw.symm⟩)))
      have hTM_card : (T ∪ M).card + W.card + Nw.card = 2 * s + Δ - 1 := by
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
        · rw [mem_union, mem_union]
          exact Or.inr (mem_inter.mpr ⟨mem_singleton.mpr hvz, hv⟩)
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
        have hvno := (mem_filter.mp hv).2
        have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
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
          dsimp only [D]
          have h1 := card_insert_le x₀ ({z, w₀} : Finset V)
          have h2 := card_insert_le z ({w₀} : Finset V)
          simp at h2; omega
        have hD_conn : (G.induce (D : Set V)).Connected :=
          connected_insert_of_adj G {z, w₀}
            (connected_insert_star G z {w₀} fun v hv => by rw [mem_singleton.mp hv]; exact (hW_all_z w₀ hw₀W).symm)
            x₀ z (mem_insert_self _ _) hx0z.symm
        have hz_card : ({z} ∩ G.neighborFinset x₀).card ≤ 1 := by
          have := card_le_card (inter_subset_left (s₁ := ({z} : Finset V)) (s₂ := G.neighborFinset x₀))
          simpa using this
        let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
        have hR_sub : R ⊆ (T ∪ M) \ Cov := hR_sub_gen D (by simp [D]) (by simp [D]) (by simp [D])
        have hR_card : R.card + Cov.card ≤ (T ∪ M).card := by
          have h1 := card_le_card hR_sub
          rw [card_sdiff, inter_eq_left.mpr hCov_sub] at h1
          have h2 : Cov.card ≤ (T ∪ M).card := card_le_card hCov_sub
          omega
        have habs := cds_absorption G hConn D ⟨x₀, by simp [D]⟩ hD_conn
        have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
        exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs
      · let D : Finset V := {x₀, u₁, w₀, z}
        have hD_card : D.card ≤ 4 := by
          dsimp only [D]
          have h1 := card_insert_le x₀ ({u₁, w₀, z} : Finset V)
          have h2 := card_insert_le u₁ ({w₀, z} : Finset V)
          have h3 := card_insert_le w₀ ({z} : Finset V)
          simp at h3; omega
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
        have hR_sub : R ⊆ (T ∪ M) \ Cov := hR_sub_gen D (by simp [D]) (by simp [D]) (by simp [D])
        have hR_card : R.card + Cov.card ≤ (T ∪ M).card := by
          have h1 := card_le_card hR_sub
          rw [card_sdiff, inter_eq_left.mpr hCov_sub] at h1
          have h2 : Cov.card ≤ (T ∪ M).card := card_le_card hCov_sub
          omega
        have habs := cds_absorption G hConn D ⟨x₀, by simp [D]⟩ hD_conn
        have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
        exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs
  by_cases hall : ∀ x ∈ T, (Nw \ G.neighborFinset x).card ≤ Δ - 2
  · rcases hcell with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · -- (7, 5, 1): 6 * C(3, 2) = 18 < 2 * C(6, 2) = 30
      have hineq : T.card * Nat.choose 3 2 < 2 * Nat.choose Nw.card 2 :=
        (Nat.mul_le_mul_right _ hT_le).trans_lt ((show 6 * Nat.choose 3 2 < 2 * Nat.choose 6 2 by decide).trans_le
          (Nat.mul_le_mul_left 2 (Nat.choose_le_choose 2 hNw_card)))
      obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T hall hineq
      exact hclose_U U 2 hUsub hUc le_rfl (by omega)
    · -- (8, 6, 1): 8 * C(4, 2) = 48 < 3 * C(7, 2) = 63
      have hineq : T.card * Nat.choose 4 2 < 3 * Nat.choose Nw.card 2 :=
        (Nat.mul_le_mul_right _ hT_le).trans_lt ((show 8 * Nat.choose 4 2 < 3 * Nat.choose 7 2 by decide).trans_le
          (Nat.mul_le_mul_left 3 (Nat.choose_le_choose 2 hNw_card)))
      obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T hall hineq
      exact hclose_U U 2 hUsub hUc le_rfl (by omega)
    · -- (8, 6, 2): 7 * C(4, 3) = 28 < 1 * C(7, 3) = 35
      have hineq : T.card * Nat.choose 4 3 < 1 * Nat.choose Nw.card 3 :=
        (Nat.mul_le_mul_right _ hT_le).trans_lt ((show 7 * Nat.choose 4 3 < 1 * Nat.choose 7 3 by decide).trans_le
          (Nat.mul_le_mul_left 1 (Nat.choose_le_choose 3 hNw_card)))
      obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T hall hineq
      exact hclose_U U 3 hUsub hUc le_rfl (by omega)
    · -- (9, 6, 2): 7 * C(4, 3) = 28 < 1 * C(8, 3) = 56
      have hineq : T.card * Nat.choose 4 3 < 1 * Nat.choose Nw.card 3 :=
        (Nat.mul_le_mul_right _ hT_le).trans_lt ((show 7 * Nat.choose 4 3 < 1 * Nat.choose 8 3 by decide).trans_le
          (Nat.mul_le_mul_left 1 (Nat.choose_le_choose 3 hNw_card)))
      obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T hall hineq
      exact hclose_U U 3 hUsub hUc le_rfl (by omega)
    · -- (9, 7, 1): 10 * C(5, 2) = 100 < 4 * C(8, 2) = 112
      have hineq : T.card * Nat.choose 5 2 < 4 * Nat.choose Nw.card 2 :=
        (Nat.mul_le_mul_right _ hT_le).trans_lt ((show 10 * Nat.choose 5 2 < 4 * Nat.choose 8 2 by decide).trans_le
          (Nat.mul_le_mul_left 4 (Nat.choose_le_choose 2 hNw_card)))
      obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T hall hineq
      exact hclose_U U 2 hUsub hUc le_rfl (by omega)
    · -- (9, 7, 2): 9 * C(5, 3) = 90 < 2 * C(8, 3) = 112
      have hineq : T.card * Nat.choose 5 3 < 2 * Nat.choose Nw.card 3 :=
        (Nat.mul_le_mul_right _ hT_le).trans_lt ((show 9 * Nat.choose 5 3 < 2 * Nat.choose 8 3 by decide).trans_le
          (Nat.mul_le_mul_left 2 (Nat.choose_le_choose 3 hNw_card)))
      obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T hall hineq
      exact hclose_U U 3 hUsub hUc le_rfl (by omega)
  · push Not at hall
    obtain ⟨x₀, hx₀T, hx₀_m⟩ := hall
    exact hCase2b_any x₀ hx₀T (by omega)

/-- **Branch I (`∃ b₁ ∈ W, ¬ G.Adj b₁ z`) closure for `a = 1` cells `(7, 5, 1)`, `(8, 6, 1)`, `(9, 7, 1)`**
    (where `SplitCert1` holds but `SplitCert2` fails; here `Nb1 = S_W` and `M = ∅`). -/
lemma delZ_hoa_branchI_s7to9_a1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ : ℕ}
    (hcell : (s = 7 ∧ Δ = 5) ∨ (s = 8 ∧ Δ = 6) ∨ (s = 9 ∧ Δ = 7))
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hn : Fintype.card V = 2 * s + Δ)
    (W S_W : Finset V) (hWdisj : Disjoint W S_W) (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_card : s + 3 ≤ W.card + Δ)
    (hSW_eq : S_W.card = s)
    (b₁ : V) (hb₁W : b₁ ∈ W) (hb₁z : ¬ G.Adj b₁ z) :
    (2 * s : ℝ) ≤ Ls G := by
  have hparams : 7 ≤ s ∧ s ≤ 9 ∧ 5 ≤ Δ ∧ Δ + 2 = s := by
    rcases hcell with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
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
  have hWSW_le : W.card + S_W.card ≤ 2 * s + Δ - 1 := by
    have hle := card_le_card hWSW_sub
    rw [card_union_of_disjoint hWdisj, card_erase_of_mem (mem_univ z), card_univ, hn] at hle
    exact hle
  have hT_card : T.card + W.card + s = 2 * s + Δ - 1 := by
    dsimp only [T]
    rw [card_sdiff, inter_eq_left.mpr hWSW_sub, card_erase_of_mem (mem_univ z), card_univ,
      card_union_of_disjoint hWdisj, hn, hSW_eq]
    omega
  have hT_le : T.card ≤ 2 * Δ - 4 := by omega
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
      (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card + u + 2 ≤ Δ → (2 * s : ℝ) ≤ Ls G := by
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
  by_cases hall : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ Δ - 1
  · rcases hcell with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- (7, 5, 1): 6 * C(4, 2) = 36 < 2 * C(7, 2) = 42
      have hineq : T.card * Nat.choose 4 2 < 2 * Nat.choose Nb1.card 2 := by
        rw [hNb1_card]; exact (Nat.mul_le_mul_right _ hT_le).trans_lt (by decide)
      obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nb1 T hall hineq
      exact hclose_U U 2 hUsub hUc le_rfl (by omega)
    · -- (8, 6, 1): 8 * C(5, 2) = 80 < 3 * C(8, 2) = 84
      have hineq : T.card * Nat.choose 5 2 < 3 * Nat.choose Nb1.card 2 := by
        rw [hNb1_card]; exact (Nat.mul_le_mul_right _ hT_le).trans_lt (by decide)
      obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nb1 T hall hineq
      exact hclose_U U 2 hUsub hUc le_rfl (by omega)
    · -- (9, 7, 1): 10 * C(6, 3) = 200 < 3 * C(9, 3) = 252
      have hineq : T.card * Nat.choose 6 3 < 3 * Nat.choose Nb1.card 3 := by
        rw [hNb1_card]; exact (Nat.mul_le_mul_right _ hT_le).trans_lt (by decide)
      obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nb1 T hall hineq
      exact hclose_U U 3 hUsub hUc (by omega) (by omega)
  · push Not at hall
    obtain ⟨x₀, hx₀T, hx₀_m⟩ := hall
    by_cases hno : ∀ u ∈ Nb1, ¬ G.Adj x₀ u
    · have hM0 : (S_W \ Nb1).card ≤ 1 - 1 := by rw [hNb1_eq_SW, sdiff_self]; simp
      exact delZ_case2b_branchI G hConn z (a := 1) hrest hn W S_W hWdisj hzW hzSW
        hW_nbr hW_card (by omega) (by omega) b₁ hb₁W hb₁z hNb1_sub hNb1_ge le_rfl hM0 x₀ hx₀T hno (by omega)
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
        dsimp only [D]
        have h1 := card_insert_le x₀ ({b₁, u₀, u₁} : Finset V)
        have h2 := card_insert_le b₁ ({u₀, u₁} : Finset V)
        have h3 := card_insert_le u₀ ({u₁} : Finset V)
        simp at h3; omega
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
      have hTz_card : Tz.card + W.card = s + Δ := by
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
        have : (Nb1 ∩ G.neighborFinset x₀).card ≤ Nb1.card := card_le_card inter_subset_left
        omega
      let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
      have hR_sub : R ⊆ Tz \ Cov := fun v hv => by
        have hvno := (mem_filter.mp hv).2
        have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
        have hvnotW : v ∉ W := fun hvW => by
          obtain ⟨u', hu'U, hu'v⟩ := hW_hit_2 U (hU_sub.trans hNb1_sub) (by omega) v hvW
          rcases mem_insert.mp hu'U with hu'0 | hu'1
          · rw [hu'0] at hu'v; exact hvno u₀ (by simp [D]) hu'v
          · rw [mem_singleton.mp hu'1] at hu'v; exact hvno u₁ (by simp [D]) hu'v
        have hvnotSW : v ∉ S_W := fun hvSW => by
          rw [← hNb1_eq_SW] at hvSW
          exact hvno b₁ (by simp [D]) ((G.mem_neighborFinset b₁ v).mp hvSW)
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
        have h1 := card_le_card hR_sub
        rw [card_sdiff, inter_eq_left.mpr hCov_sub] at h1
        have h2 : Cov.card ≤ Tz.card := card_le_card hCov_sub
        omega
      have habs := cds_absorption G hConn D ⟨x₀, by simp [D]⟩ hD_conn
      have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs

/-- **Branch I (`∃ b₁ ∈ W, ¬ G.Adj b₁ z`) closure for ALL 3 `SplitCert1` failures:
    `(8, 6, 2)`, `(9, 6, 2)`, `(9, 7, 2)`**. -/
lemma delZ_hoa_branchI_s7to9_a2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ : ℕ}
    (hcell : (s = 8 ∧ Δ = 6) ∨ (s = 9 ∧ Δ = 6) ∨ (s = 9 ∧ Δ = 7))
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hn : Fintype.card V = 2 * s + Δ)
    (W S_W : Finset V) (hWdisj : Disjoint W S_W) (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_card : s + 3 ≤ W.card + Δ)
    (hSW_eq : S_W.card = s + 1)
    (b₁ : V) (hb₁W : b₁ ∈ W) (hb₁z : ¬ G.Adj b₁ z) :
    (2 * s : ℝ) ≤ Ls G := by
  have hparams : 8 ≤ s ∧ s ≤ 9 ∧ 6 ≤ Δ ∧ Δ + 2 ≤ s := by
    rcases hcell with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  let Nb1 := G.neighborFinset b₁
  have hz_not_Nb1 : z ∉ Nb1 := fun h => hb₁z ((G.mem_neighborFinset b₁ z).mp h)
  have hNb1_sub : Nb1 ⊆ S_W := by
    have h := hW_nbr b₁ hb₁W; rwa [erase_eq_of_notMem hz_not_Nb1] at h
  have hNb1_ge : s ≤ Nb1.card := by
    dsimp only [Nb1]; rw [G.card_neighborFinset_eq_degree]; exact hrest b₁ (fun h => hzW (h ▸ hb₁W))
  have hNb1_le : Nb1.card ≤ S_W.card := card_le_card hNb1_sub
  let M : Finset V := S_W \ Nb1
  have hM_eq : M.card = S_W.card - Nb1.card := by
    dsimp only [M]; rw [card_sdiff, inter_eq_left.mpr hNb1_sub]
  have hM_le1 : M.card ≤ 1 := by omega
  let T : Finset V := Finset.univ.erase z \ (W ∪ S_W)
  have hz_not_WSW : z ∉ W ∪ S_W := fun h => (mem_union.mp h).elim hzW hzSW
  have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx =>
    mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), mem_univ x⟩
  have hWSW_le : W.card + S_W.card ≤ 2 * s + Δ - 1 := by
    have hle := card_le_card hWSW_sub
    rw [card_union_of_disjoint hWdisj, card_erase_of_mem (mem_univ z), card_univ, hn] at hle
    exact hle
  have hT_card : T.card + W.card + S_W.card = 2 * s + Δ - 1 := by
    dsimp only [T]
    rw [card_sdiff, inter_eq_left.mpr hWSW_sub, card_erase_of_mem (mem_univ z), card_univ,
      card_union_of_disjoint hWdisj, hn]
    omega
  have hT_le : T.card ≤ 2 * Δ - 5 := by omega
  let TMz := insert z (T ∪ M)
  have hTMz_card : TMz.card + W.card + Nb1.card = 2 * s + Δ := by
    have hz_not_TM : z ∉ T ∪ M := fun h => (mem_union.mp h).elim
      (fun hT => (mem_erase.mp (mem_sdiff.mp hT).1).1 rfl) (fun hM => hzSW (mem_sdiff.mp hM).1)
    have hTM_disj : Disjoint T M := Finset.disjoint_left.mpr fun x hxT hxM =>
      (mem_sdiff.mp hxT).2 (mem_union_right _ (mem_sdiff.mp hxM).1)
    dsimp only [TMz]; rw [card_insert_of_notMem hz_not_TM, card_union_of_disjoint hTM_disj]; omega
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
  have hclose_U : ∀ (U : Finset V) (u : ℕ), U ⊆ Nb1 → U.card = u → 3 ≤ u →
      (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card + M.card + u + 2 ≤ Δ → (2 * s : ℝ) ≤ Ls G := by
    intro U u hUsub hUc hu3 hbound
    let D := insert b₁ U
    have hD_card : D.card ≤ u + 1 := by dsimp only [D]; have := card_insert_le b₁ U; omega
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_star G b₁ U fun v hv => (G.mem_neighborFinset b₁ v).mp (hUsub hv)
    let RT := T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)
    let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
    have hR_sub : R ⊆ insert z (M ∪ RT) := fun v hv => by
      have hvno := (mem_filter.mp hv).2
      by_cases hvz : v = z
      · rw [hvz]; exact mem_insert_self _ _
      · have hvnotW : v ∉ W := fun hvW => by
          obtain ⟨u', hu'U, hu'v⟩ := hW_hit_3 U (hUsub.trans hNb1_sub) (by omega) v hvW
          exact hvno u' (mem_insert_of_mem hu'U) hu'v
        by_cases hvSW : v ∈ S_W
        · by_cases hvNb : v ∈ Nb1
          · exact absurd ((G.mem_neighborFinset b₁ v).mp hvNb) (hvno b₁ (mem_insert_self _ _))
          · exact mem_insert_of_mem (mem_union_left _ (mem_sdiff.mpr ⟨hvSW, hvNb⟩))
        · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩,
            fun h => (mem_union.mp h).elim hvnotW hvSW⟩, fun w hw => hvno w (mem_insert_of_mem hw)⟩))
    have hR_card : R.card ≤ 1 + M.card + RT.card := by
      have h1 := card_le_card hR_sub
      have h2 := card_insert_le z (M ∪ RT)
      have h3 := card_union_le M RT
      omega
    dsimp only [RT] at hR_card
    have habs := cds_absorption G hConn D ⟨b₁, mem_insert_self _ _⟩ hD_conn
    have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
    exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs
  have hPair_for_u0 : ∀ u₀ ∈ Nb1, W.card < Nb1.card →
      ∃ u₁ ∈ Nb1.erase u₀, ∀ w ∈ W, G.Adj u₀ w ∨ G.Adj u₁ w := by
    intro u₀ hu₀Nb hWlt
    let B := W.filter (fun w => ¬ G.Adj u₀ w)
    have hB_sub : B ⊆ W.erase b₁ := fun w hw => by
      have hwW := (mem_filter.mp hw).1; have hno := (mem_filter.mp hw).2
      exact mem_erase.mpr ⟨fun h => hno (h ▸ ((G.mem_neighborFinset b₁ u₀).mp hu₀Nb).symm), hwW⟩
    have hB_card : B.card ≤ W.card - 1 := by
      have := card_le_card hB_sub; rw [card_erase_of_mem hb₁W] at this; exact this
    have hmiss1 : ∀ w ∈ B, (Nb1.erase u₀ \ G.neighborFinset w).card ≤ 1 := fun w hw => by
      have hwW := (mem_filter.mp hw).1; have hno := (mem_filter.mp hw).2
      have hsub : Nb1.erase u₀ \ G.neighborFinset w ⊆ (S_W \ (G.neighborFinset w).erase z).erase u₀ := fun y hy => by
        have hyer := (mem_sdiff.mp hy).1; have hyn := (mem_sdiff.mp hy).2
        exact mem_erase.mpr ⟨(mem_erase.mp hyer).1, mem_sdiff.mpr ⟨hNb1_sub (mem_erase.mp hyer).2,
          fun h => hyn (mem_erase.mp h).2⟩⟩
      have hu₀_in : u₀ ∈ S_W \ (G.neighborFinset w).erase z := mem_sdiff.mpr ⟨hNb1_sub hu₀Nb,
        fun h => hno ((G.mem_neighborFinset w u₀).mp (mem_erase.mp h).2).symm⟩
      have h1 := card_le_card hsub
      have h2 : (S_W \ (G.neighborFinset w).erase z).card = S_W.card - ((G.neighborFinset w).erase z).card := by
        rw [card_sdiff, inter_eq_left.mpr (hW_nbr w hwW)]
      rw [card_erase_of_mem hu₀_in, h2] at h1
      have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
      by_cases hz : z ∈ G.neighborFinset w
      · have := card_erase_of_mem hz; omega
      · rw [erase_eq_of_notMem hz] at h1; omega
    let Bad := (Nb1.erase u₀).filter (fun u₁ => ∃ w ∈ B, ¬ G.Adj u₁ w)
    have hBad_sub : Bad ⊆ B.biUnion (fun w => Nb1.erase u₀ \ G.neighborFinset w) := fun u₁ hu₁ => by
      obtain ⟨hu₁er, w, hwB, hno⟩ := mem_filter.mp hu₁
      exact mem_biUnion.mpr ⟨w, hwB, mem_sdiff.mpr ⟨hu₁er, fun h => hno ((G.mem_neighborFinset w u₁).mp h).symm⟩⟩
    have hBad_le : Bad.card ≤ B.card := by
      calc Bad.card ≤ (B.biUnion (fun w => Nb1.erase u₀ \ G.neighborFinset w)).card := card_le_card hBad_sub
        _ ≤ ∑ w ∈ B, (Nb1.erase u₀ \ G.neighborFinset w).card := card_biUnion_le
        _ ≤ ∑ _w ∈ B, 1 := sum_le_sum hmiss1
        _ = B.card := by simp
    have hgood_pos : 0 < ((Nb1.erase u₀) \ Bad).card := by
      have hBad_sub' : Bad ⊆ Nb1.erase u₀ := filter_subset _ _
      rw [card_sdiff, inter_eq_left.mpr hBad_sub', card_erase_of_mem hu₀Nb]; omega
    obtain ⟨u₁, hu₁⟩ := card_pos.mp hgood_pos
    refine ⟨u₁, (mem_sdiff.mp hu₁).1, fun w hwW => ?_⟩
    by_cases h0 : G.Adj u₀ w
    · exact Or.inl h0
    · right
      by_contra h1
      exact (mem_sdiff.mp hu₁).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu₁).1, w, mem_filter.mpr ⟨hwW, h0⟩, h1⟩)
  have hCase2b_a2 : ∀ x₀ ∈ T, 4 ≤ (Nb1 \ G.neighborFinset x₀).card →
      s + 3 ≤ W.card + (Nb1 \ G.neighborFinset x₀).card → (2 * s : ℝ) ≤ Ls G := by
    intro x₀ hx₀T hmiss4 hsum
    by_cases hno : ∀ u ∈ Nb1, ¬ G.Adj x₀ u
    · exact delZ_case2b_branchI G hConn z (a := 2) hrest hn W S_W hWdisj hzW hzSW
        hW_nbr hW_card (by omega) (by omega) b₁ hb₁W hb₁z hNb1_sub hNb1_ge (by omega) hM_le1 x₀ hx₀T hno (by omega)
    · push Not at hno
      obtain ⟨u₀, hu₀Nb, hx₀u₀⟩ := hno
      have hx₀z_ne : x₀ ≠ z := (mem_erase.mp (mem_sdiff.mp hx₀T).1).1
      have hT_no_W : ∀ w ∈ W, ¬ G.Adj x₀ w := fun w hwW hxw =>
        (mem_sdiff.mp hx₀T).2 (mem_union_right _
          (hW_nbr w hwW (mem_erase.mpr ⟨hx₀z_ne, (G.mem_neighborFinset w x₀).mpr hxw.symm⟩)))
      let Cov := insert x₀ (G.neighborFinset x₀ ∩ TMz)
      have hCov_sub : Cov ⊆ TMz := insert_subset (mem_insert_of_mem (mem_union_left _ hx₀T)) inter_subset_right
      have hCov_card : Cov.card = (G.neighborFinset x₀ ∩ TMz).card + 1 :=
        card_insert_of_notMem fun h => G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp (mem_inter.mp h).1)
      have hNx_cover : G.neighborFinset x₀ ⊆ (Nb1 ∩ G.neighborFinset x₀) ∪ (G.neighborFinset x₀ ∩ TMz) := fun v hv => by
        have hxv := (G.mem_neighborFinset x₀ v).mp hv
        by_cases hvz : v = z
        · exact mem_union_right _ (mem_inter.mpr ⟨hv, hvz ▸ mem_insert_self z (T ∪ M)⟩)
        · by_cases hvNb : v ∈ Nb1
          · exact mem_union_left _ (mem_inter.mpr ⟨hvNb, hv⟩)
          · by_cases hvSW : v ∈ S_W
            · exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hvNb⟩))⟩)
            · exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_insert_of_mem (mem_union_left _ (mem_sdiff.mpr
                ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩, fun h => (mem_union.mp h).elim (fun hW => hT_no_W v hW hxv) hvSW⟩))⟩)
      have hNx_le : (G.neighborFinset x₀).card ≤ (Nb1 ∩ G.neighborFinset x₀).card + (G.neighborFinset x₀ ∩ TMz).card :=
        (card_le_card hNx_cover).trans (card_union_le _ _)
      have hdeg := hrest x₀ hx₀z_ne; rw [← G.card_neighborFinset_eq_degree] at hdeg
      have hNb_split : (Nb1 \ G.neighborFinset x₀).card + (Nb1 ∩ G.neighborFinset x₀).card = Nb1.card := by
        rw [card_sdiff, inter_comm]
        have : (Nb1 ∩ G.neighborFinset x₀).card ≤ Nb1.card := card_le_card inter_subset_left
        omega
      have hR_sub_gen : ∀ D : Finset V, x₀ ∈ D → b₁ ∈ D → (∀ w ∈ W, w ∈ D ∨ ∃ d ∈ D, G.Adj d w) →
          ((Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)) ⊆ TMz \ Cov := by
        intro D hx₀D hb₁D hWdom v hv
        have hvno := (mem_filter.mp hv).2
        have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
        have hvTMz : v ∈ TMz := by
          by_cases hvW : v ∈ W
          · rcases hWdom v hvW with hvD | ⟨d, hdD, hdv⟩
            · exact absurd hvD hvnotD
            · exact absurd hdv (hvno d hdD)
          · by_cases hvSW : v ∈ S_W
            · by_cases hvNb : v ∈ Nb1
              · exact absurd ((G.mem_neighborFinset b₁ v).mp hvNb) (hvno b₁ hb₁D)
              · exact mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hvNb⟩))
            · by_cases hvz : v = z
              · exact hvz ▸ mem_insert_self z (T ∪ M)
              · exact mem_insert_of_mem (mem_union_left _ (mem_sdiff.mpr
                  ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩, fun h => (mem_union.mp h).elim hvW hvSW⟩))
        refine mem_sdiff.mpr ⟨hvTMz, fun hvCov => ?_⟩
        rcases mem_insert.mp hvCov with rfl | hN
        · exact hvnotD hx₀D
        · exact hvno x₀ hx₀D ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp hN).1)
      by_cases hWlt : W.card < Nb1.card
      · obtain ⟨u₁, hu₁er, hdom⟩ := hPair_for_u0 u₀ hu₀Nb hWlt
        have hu₁Nb : u₁ ∈ Nb1 := (mem_erase.mp hu₁er).2
        let D : Finset V := {x₀, b₁, u₀, u₁}
        have hD_card : D.card ≤ 4 := by
          dsimp only [D]
          have h1 := card_insert_le x₀ ({b₁, u₀, u₁} : Finset V)
          have h2 := card_insert_le b₁ ({u₀, u₁} : Finset V)
          have h3 := card_insert_le u₀ ({u₁} : Finset V)
          simp at h3; omega
        have hD_conn : (G.induce (D : Set V)).Connected :=
          connected_insert_of_adj G {b₁, u₀, u₁}
            (connected_insert_star G b₁ {u₀, u₁} fun v hv => by
              rcases mem_insert.mp hv with hv0 | h1
              · rw [hv0]; exact (G.mem_neighborFinset b₁ u₀).mp hu₀Nb
              · rw [mem_singleton.mp h1]; exact (G.mem_neighborFinset b₁ u₁).mp hu₁Nb)
            x₀ u₀ (mem_insert_of_mem (mem_insert_self _ _)) hx₀u₀.symm
        let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
        have hR_sub : R ⊆ TMz \ Cov := hR_sub_gen D (by simp [D]) (by simp [D]) fun w hw => by
          rcases hdom w hw with h0 | h1
          · exact Or.inr ⟨u₀, by simp [D], h0⟩
          · exact Or.inr ⟨u₁, by simp [D], h1⟩
        have hR_card : R.card + Cov.card ≤ TMz.card := by
          have h1 := card_le_card hR_sub
          rw [card_sdiff, inter_eq_left.mpr hCov_sub] at h1
          have h2 : Cov.card ≤ TMz.card := card_le_card hCov_sub
          omega
        have habs := cds_absorption G hConn D ⟨x₀, by simp [D]⟩ hD_conn
        have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
        exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs
      · obtain ⟨U0, hU0sub, hU0c⟩ := exists_subset_card_eq (show 2 ≤ (Nb1.erase u₀).card by rw [card_erase_of_mem hu₀Nb]; omega)
        have hu₀not : u₀ ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
        let U := insert u₀ U0
        have hUsub : U ⊆ Nb1 := insert_subset hu₀Nb (hU0sub.trans (erase_subset _ _))
        have hUc : U.card = 3 := by dsimp only [U]; rw [card_insert_of_notMem hu₀not, hU0c]
        let D := insert x₀ (insert b₁ U)
        have hD_card : D.card ≤ 5 := by
          dsimp only [D]; have h1 := card_insert_le x₀ (insert b₁ U); have h2 := card_insert_le b₁ U; omega
        have hD_conn : (G.induce (D : Set V)).Connected :=
          connected_insert_of_adj G (insert b₁ U)
            (connected_insert_star G b₁ U fun v hv => (G.mem_neighborFinset b₁ v).mp (hUsub hv))
            x₀ u₀ (mem_insert_of_mem (mem_insert_self _ _)) hx₀u₀.symm
        let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
        have hR_sub : R ⊆ TMz \ Cov := hR_sub_gen D (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
          fun w hw => by
            obtain ⟨u, huU, huw⟩ := hW_hit_3 U (hUsub.trans hNb1_sub) (by omega) w hw
            exact Or.inr ⟨u, mem_insert_of_mem (mem_insert_of_mem huU), huw⟩
        have hR_card : R.card + Cov.card ≤ TMz.card := by
          have h1 := card_le_card hR_sub
          rw [card_sdiff, inter_eq_left.mpr hCov_sub] at h1
          have h2 : Cov.card ≤ TMz.card := card_le_card hCov_sub
          omega
        have habs := cds_absorption G hConn D ⟨x₀, mem_insert_self _ _⟩ hD_conn
        have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
        exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs
  rcases hcell with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- Cell (8, 6, 2)
    by_cases h6 : ∃ x₀ ∈ T, 6 ≤ (Nb1 \ G.neighborFinset x₀).card
    · obtain ⟨x₀, hx₀T, hx₀m⟩ := h6
      exact hCase2b_a2 x₀ hx₀T (by omega) (by omega)
    · push Not at h6
      by_cases h4 : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ 4
      · have hineq : T.card * Nat.choose 4 3 < 1 * Nat.choose Nb1.card 3 :=
          (Nat.mul_le_mul_right _ hT_le).trans_lt ((show 7 * Nat.choose 4 3 < 1 * Nat.choose 8 3 by decide).trans_le
            (Nat.mul_le_mul_left 1 (Nat.choose_le_choose 3 hNb1_ge)))
        obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nb1 T h4 hineq
        exact hclose_U U 3 hUsub hUc le_rfl (by omega)
      · push Not at h4
        obtain ⟨x₀, hx₀T, hx₀5⟩ := h4
        by_cases hNb9 : 9 ≤ Nb1.card
        · have hM0 : M.card = 0 := by omega
          have hineq : T.card * Nat.choose 5 3 < 2 * Nat.choose Nb1.card 3 :=
            (Nat.mul_le_mul_right _ hT_le).trans_lt ((show 7 * Nat.choose 5 3 < 2 * Nat.choose 9 3 by decide).trans_le
              (Nat.mul_le_mul_left 2 (Nat.choose_le_choose 3 hNb9)))
          obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nb1 T (fun x hx => by have := h6 x hx; omega) hineq
          exact hclose_U U 3 hUsub hUc le_rfl (by omega)
        · by_cases hW6 : 6 ≤ W.card
          · exact hCase2b_a2 x₀ hx₀T (by omega) (by omega)
          · -- Tight corner: Nb1.card = 8, M.card = 1, W.card = 5, T.card = 7, miss(x₀) = 5, ∀ x ∈ T, miss(x) ≤ 5
            have hNb8 : Nb1.card = 8 := by omega
            have hW5 : W.card = 5 := by omega
            have hx₀_miss5 : (Nb1 \ G.neighborFinset x₀).card = 5 := by have := h6 x₀ hx₀T; omega
            let S0 := Nb1 ∩ G.neighborFinset x₀
            have hS0_card : S0.card = 3 := by
              have hsp : (Nb1 \ G.neighborFinset x₀).card + S0.card = Nb1.card := by
                dsimp only [S0]; rw [card_sdiff, inter_comm]
                have : (Nb1 ∩ G.neighborFinset x₀).card ≤ Nb1.card := card_le_card inter_subset_left
                omega
              omega
            have hx₀z_ne : x₀ ≠ z := (mem_erase.mp (mem_sdiff.mp hx₀T).1).1
            have hT_no_W : ∀ w ∈ W, ¬ G.Adj x₀ w := fun w hwW hxw =>
              (mem_sdiff.mp hx₀T).2 (mem_union_right _
                (hW_nbr w hwW (mem_erase.mpr ⟨hx₀z_ne, (G.mem_neighborFinset w x₀).mpr hxw.symm⟩)))
            let Cov := insert x₀ (G.neighborFinset x₀ ∩ TMz)
            have hCov_sub : Cov ⊆ TMz := insert_subset (mem_insert_of_mem (mem_union_left _ hx₀T)) inter_subset_right
            have hCov_card : Cov.card = (G.neighborFinset x₀ ∩ TMz).card + 1 :=
              card_insert_of_notMem fun h => G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp (mem_inter.mp h).1)
            have hNx_cover : G.neighborFinset x₀ ⊆ S0 ∪ (G.neighborFinset x₀ ∩ TMz) := fun v hv => by
              have hxv := (G.mem_neighborFinset x₀ v).mp hv
              by_cases hvz : v = z
              · exact mem_union_right _ (mem_inter.mpr ⟨hv, hvz ▸ mem_insert_self z (T ∪ M)⟩)
              · by_cases hvNb : v ∈ Nb1
                · exact mem_union_left _ (mem_inter.mpr ⟨hvNb, hv⟩)
                · by_cases hvSW : v ∈ S_W
                  · exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hvNb⟩))⟩)
                  · exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_insert_of_mem (mem_union_left _ (mem_sdiff.mpr
                      ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩, fun h => (mem_union.mp h).elim (fun hW => hT_no_W v hW hxv) hvSW⟩))⟩)
            have hdeg := hrest x₀ hx₀z_ne; rw [← G.card_neighborFinset_eq_degree] at hdeg
            have hCov_ge6 : 6 ≤ Cov.card := by
              have hle := (card_le_card hNx_cover).trans (card_union_le _ _); omega
            let R0 := TMz \ Cov
            have hR0_le3 : R0.card ≤ 3 := by
              dsimp only [R0]; rw [card_sdiff, inter_eq_left.mpr hCov_sub]; omega
            have hFinish4 : ∀ (u₀ u₁ : V), u₀ ∈ S0 → u₁ ∈ Nb1 →
                (∀ w ∈ W, w = b₁ ∨ G.Adj u₀ w ∨ G.Adj u₁ w) →
                (R0.card ≤ 2 ∨ ∃ r ∈ R0, G.Adj u₀ r ∨ G.Adj u₁ r) → (16 : ℝ) ≤ Ls G := by
              intro u₀ u₁ hu₀S0 hu₁Nb hWdom hRcut
              have hu₀Nb : u₀ ∈ Nb1 := (mem_inter.mp hu₀S0).1
              have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (mem_inter.mp hu₀S0).2
              let D : Finset V := {x₀, b₁, u₀, u₁}
              have hD_card : D.card ≤ 4 := by
                dsimp only [D]
                have h1 := card_insert_le x₀ ({b₁, u₀, u₁} : Finset V)
                have h2 := card_insert_le b₁ ({u₀, u₁} : Finset V)
                have h3 := card_insert_le u₀ ({u₁} : Finset V)
                simp at h3; omega
              have hD_conn : (G.induce (D : Set V)).Connected :=
                connected_insert_of_adj G {b₁, u₀, u₁}
                  (connected_insert_star G b₁ {u₀, u₁} fun v hv => by
                    rcases mem_insert.mp hv with hv0 | h1
                    · rw [hv0]; exact (G.mem_neighborFinset b₁ u₀).mp hu₀Nb
                    · rw [mem_singleton.mp h1]; exact (G.mem_neighborFinset b₁ u₁).mp hu₁Nb)
                  x₀ u₀ (mem_insert_of_mem (mem_insert_self _ _)) hx₀u₀.symm
              let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
              have hR_sub0 : R ⊆ R0 := fun v hv => by
                have hvno := (mem_filter.mp hv).2
                have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
                have hvTMz : v ∈ TMz := by
                  by_cases hvW : v ∈ W
                  · rcases hWdom v hvW with rfl | h0 | h1
                    · exact absurd (by simp [D]) hvnotD
                    · exact absurd h0 (hvno u₀ (by simp [D]))
                    · exact absurd h1 (hvno u₁ (by simp [D]))
                  · by_cases hvSW : v ∈ S_W
                    · by_cases hvNb : v ∈ Nb1
                      · exact absurd ((G.mem_neighborFinset b₁ v).mp hvNb) (hvno b₁ (by simp [D]))
                      · exact mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hvNb⟩))
                    · by_cases hvz : v = z
                      · exact hvz ▸ mem_insert_self z (T ∪ M)
                      · exact mem_insert_of_mem (mem_union_left _ (mem_sdiff.mpr
                          ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩, fun h => (mem_union.mp h).elim hvW hvSW⟩))
                refine mem_sdiff.mpr ⟨hvTMz, fun hvCov => ?_⟩
                rcases mem_insert.mp hvCov with rfl | hN
                · exact hvnotD (by simp [D])
                · exact hvno x₀ (by simp [D]) ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp hN).1)
              have hR_le2 : R.card ≤ 2 := by
                rcases hRcut with hle2 | ⟨r, hrR0, hradj⟩
                · exact (card_le_card hR_sub0).trans hle2
                · have hr_notR : r ∉ R := fun hrR => by
                    have hno := (mem_filter.mp hrR).2
                    rcases hradj with h0 | h1
                    · exact hno u₀ (by simp [D]) h0
                    · exact hno u₁ (by simp [D]) h1
                  have hsub : R ⊆ R0.erase r := fun v hv => mem_erase.mpr ⟨fun h => hr_notR (h ▸ hv), hR_sub0 hv⟩
                  have h1 := card_le_card hsub; rw [card_erase_of_mem hrR0] at h1; omega
              have habs := cds_absorption G hConn D ⟨x₀, by simp [D]⟩ hD_conn
              have h16 : 16 ≤ Fintype.card V - D.card - R.card := by omega
              exact (show (16 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h16).trans habs
            by_cases hR02 : R0.card ≤ 2
            · obtain ⟨u₀, hu₀S0⟩ := card_pos.mp (by omega : 0 < S0.card)
              obtain ⟨u₁, hu₁er, hdom⟩ := hPair_for_u0 u₀ (mem_inter.mp hu₀S0).1 (by omega)
              have h := hFinish4 u₀ u₁ hu₀S0 (mem_erase.mp hu₁er).2 (fun w hw => Or.inr (hdom w hw)) (Or.inl hR02)
              norm_num; exact h
            · have hR0_eq3 : R0.card = 3 := by omega
              have hR0T_pos : 0 < (R0 \ insert z M).card := by
                have h1 := card_sdiff_add_card_inter R0 (insert z M)
                have h2 : (R0 ∩ insert z M).card ≤ (insert z M).card := card_le_card inter_subset_right
                have h3 := card_insert_le z M
                omega
              obtain ⟨r, hr_sd⟩ := card_pos.mp hR0T_pos
              have hrR0 : r ∈ R0 := (mem_sdiff.mp hr_sd).1
              have hr_notzM : r ∉ insert z M := (mem_sdiff.mp hr_sd).2
              have hrT : r ∈ T := by
                have hrTMz : r ∈ TMz := (mem_sdiff.mp hrR0).1
                rcases mem_insert.mp hrTMz with hrz | hrTM
                · exact absurd (hrz ▸ mem_insert_self z M) hr_notzM
                · rcases mem_union.mp hrTM with hrT | hrM
                  · exact hrT
                  · exact absurd (mem_insert_of_mem hrM) hr_notzM
              let Sr := Nb1 ∩ G.neighborFinset r
              have hSr_ge3 : 3 ≤ Sr.card := by
                have hsp : (Nb1 \ G.neighborFinset r).card + Sr.card = Nb1.card := by
                  dsimp only [Sr]; rw [card_sdiff, inter_comm]
                  have : (Nb1 ∩ G.neighborFinset r).card ≤ Nb1.card := card_le_card inter_subset_left
                  omega
                have hr5 := h6 r hrT; omega
              by_cases hhit : ∃ u₀ ∈ S0, u₀ ∈ Sr
              · obtain ⟨u₀, hu₀S0, hu₀Sr⟩ := hhit
                obtain ⟨u₁, hu₁er, hdom⟩ := hPair_for_u0 u₀ (mem_inter.mp hu₀S0).1 (by omega)
                have hu₀r : G.Adj u₀ r := ((G.mem_neighborFinset r u₀).mp (mem_inter.mp hu₀Sr).2).symm
                have h := hFinish4 u₀ u₁ hu₀S0 (mem_erase.mp hu₁er).2 (fun w hw => Or.inr (hdom w hw))
                  (Or.inr ⟨r, hrR0, Or.inl hu₀r⟩)
                norm_num; exact h
              · push Not at hhit
                have hdisj_S : Disjoint S0 Sr := Finset.disjoint_left.mpr hhit
                let BadP := (S0 ×ˢ Sr).filter (fun p => ∃ w ∈ W.erase b₁, ¬ G.Adj p.1 w ∧ ¬ G.Adj p.2 w)
                have hBadP_sub : BadP ⊆ (W.erase b₁).biUnion
                    (fun w => (S0 \ G.neighborFinset w) ×ˢ (Sr \ G.neighborFinset w)) := fun p hp => by
                  obtain ⟨hpP, w, hwW, h1, h2⟩ := mem_filter.mp hp
                  obtain ⟨hp1, hp2⟩ := mem_product.mp hpP
                  exact mem_biUnion.mpr ⟨w, hwW, mem_product.mpr
                    ⟨mem_sdiff.mpr ⟨hp1, fun h => h1 ((G.mem_neighborFinset w p.1).mp h).symm⟩,
                     mem_sdiff.mpr ⟨hp2, fun h => h2 ((G.mem_neighborFinset w p.2).mp h).symm⟩⟩⟩
                have hprod_le1 : ∀ w ∈ W.erase b₁, ((S0 \ G.neighborFinset w) ×ˢ (Sr \ G.neighborFinset w)).card ≤ 1 := by
                  intro w hw
                  have hwW : w ∈ W := (mem_erase.mp hw).2
                  have hd : Disjoint (S0 \ G.neighborFinset w) (Sr \ G.neighborFinset w) :=
                    hdisj_S.mono sdiff_subset sdiff_subset
                  have hunion_sub : (S0 \ G.neighborFinset w) ∪ (Sr \ G.neighborFinset w) ⊆
                      S_W \ (G.neighborFinset w).erase z := fun y hy => by
                    rcases mem_union.mp hy with h1 | h2
                    · exact mem_sdiff.mpr ⟨hNb1_sub (mem_inter.mp (mem_sdiff.mp h1).1).1,
                        fun h => (mem_sdiff.mp h1).2 (mem_erase.mp h).2⟩
                    · exact mem_sdiff.mpr ⟨hNb1_sub (mem_inter.mp (mem_sdiff.mp h2).1).1,
                        fun h => (mem_sdiff.mp h2).2 (mem_erase.mp h).2⟩
                  have hsum2 : (S0 \ G.neighborFinset w).card + (Sr \ G.neighborFinset w).card ≤ 2 := by
                    have h1 := card_le_card hunion_sub
                    have h2 : (S_W \ (G.neighborFinset w).erase z).card = S_W.card - ((G.neighborFinset w).erase z).card := by
                      rw [card_sdiff, inter_eq_left.mpr (hW_nbr w hwW)]
                    rw [card_union_of_disjoint hd, h2] at h1
                    have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
                    by_cases hz : z ∈ G.neighborFinset w
                    · have := card_erase_of_mem hz; omega
                    · rw [erase_eq_of_notMem hz] at h1; omega
                  rw [card_product]
                  set p := (S0 \ G.neighborFinset w).card
                  set q := (Sr \ G.neighborFinset w).card
                  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with hp | hp | hp <;> rw [hp] <;> omega
                have hBadP_le4 : BadP.card ≤ 4 := by
                  calc BadP.card
                      ≤ ((W.erase b₁).biUnion (fun w => (S0 \ G.neighborFinset w) ×ˢ (Sr \ G.neighborFinset w))).card :=
                        card_le_card hBadP_sub
                    _ ≤ ∑ w ∈ W.erase b₁, ((S0 \ G.neighborFinset w) ×ˢ (Sr \ G.neighborFinset w)).card := card_biUnion_le
                    _ ≤ ∑ _w ∈ W.erase b₁, 1 := sum_le_sum hprod_le1
                    _ = (W.erase b₁).card := by simp
                    _ = 4 := by rw [card_erase_of_mem hb₁W]; omega
                have hgood_pos : 0 < ((S0 ×ˢ Sr) \ BadP).card := by
                  have hBadP_sub' : BadP ⊆ S0 ×ˢ Sr := filter_subset _ _
                  rw [card_sdiff, inter_eq_left.mpr hBadP_sub', card_product]
                  have : 9 ≤ S0.card * Sr.card := by nlinarith
                  omega
                obtain ⟨⟨u₀, u₁⟩, hp⟩ := card_pos.mp hgood_pos
                have hu₀S0 : u₀ ∈ S0 := (mem_product.mp (mem_sdiff.mp hp).1).1
                have hu₁Sr : u₁ ∈ Sr := (mem_product.mp (mem_sdiff.mp hp).1).2
                have hu₁r : G.Adj u₁ r := ((G.mem_neighborFinset r u₁).mp (mem_inter.mp hu₁Sr).2).symm
                have hdom : ∀ w ∈ W, w = b₁ ∨ G.Adj u₀ w ∨ G.Adj u₁ w := fun w hwW => by
                  by_cases hwb : w = b₁
                  · exact Or.inl hwb
                  · right; by_contra hno; push Not at hno
                    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1, w, mem_erase.mpr ⟨hwb, hwW⟩, hno⟩)
                have h := hFinish4 u₀ u₁ hu₀S0 (mem_inter.mp hu₁Sr).1 hdom (Or.inr ⟨r, hrR0, Or.inr hu₁r⟩)
                norm_num; exact h
  · -- Cell (9, 6, 2)
    by_cases h6 : ∃ x₀ ∈ T, 6 ≤ (Nb1 \ G.neighborFinset x₀).card
    · obtain ⟨x₀, hx₀T, hx₀m⟩ := h6
      exact hCase2b_a2 x₀ hx₀T (by omega) (by omega)
    · push Not at h6
      have hineq : T.card * Nat.choose 5 3 < 1 * Nat.choose Nb1.card 3 :=
        (Nat.mul_le_mul_right _ hT_le).trans_lt ((show 7 * Nat.choose 5 3 < 1 * Nat.choose 9 3 by decide).trans_le
          (Nat.mul_le_mul_left 1 (Nat.choose_le_choose 3 hNb1_ge)))
      obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nb1 T (fun x hx => by have := h6 x hx; omega) hineq
      exact hclose_U U 3 hUsub hUc le_rfl (by omega)
  · -- Cell (9, 7, 2)
    by_cases h7 : ∃ x₀ ∈ T, 7 ≤ (Nb1 \ G.neighborFinset x₀).card
    · obtain ⟨x₀, hx₀T, hx₀m⟩ := h7
      exact hCase2b_a2 x₀ hx₀T (by omega) (by omega)
    · push Not at h7
      by_cases hNb10 : 10 ≤ Nb1.card
      · have hM0 : M.card = 0 := by omega
        have hineq : T.card * Nat.choose 6 3 < 3 * Nat.choose Nb1.card 3 :=
          (Nat.mul_le_mul_right _ hT_le).trans_lt ((show 9 * Nat.choose 6 3 < 3 * Nat.choose 10 3 by decide).trans_le
            (Nat.mul_le_mul_left 3 (Nat.choose_le_choose 3 hNb10)))
        obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nb1 T (fun x hx => by have := h7 x hx; omega) hineq
        exact hclose_U U 3 hUsub hUc le_rfl (by omega)
      · -- Nb1.card = 9, 3-step greedy d = 3: 9 → 6 → 3 → 1
        have hNb9 : Nb1.card = 9 := by omega
        have hdeg3 : ∀ x ∈ T, 3 ≤ (Nb1 ∩ G.neighborFinset x).card := fun x hx => by
          have h1 : (Nb1 \ G.neighborFinset x).card = Nb1.card - (Nb1 ∩ G.neighborFinset x).card := by
            rw [card_sdiff, inter_comm]
          have h2 := h7 x hx; omega
        have hGreedyD : ∀ (A Q : Finset V) (bound : ℕ), 1 ≤ A.card →
            (∀ x ∈ Q, 3 ≤ (A ∩ G.neighborFinset x).card) →
            (bound < Q.card → (Q.card - bound - 1) * A.card < Q.card * 3) →
            ∃ u ∈ A, (Q.filter (fun x => ¬ G.Adj u x)).card ≤ bound ∧
              ∀ x ∈ Q.filter (fun x => ¬ G.Adj u x), 3 ≤ (A.erase u ∩ G.neighborFinset x).card := by
          intro A Q bound hApos hd hcond
          by_cases hle : Q.card ≤ bound
          · obtain ⟨u, huA⟩ := card_pos.mp hApos
            refine ⟨u, huA, (card_le_card (filter_subset _ _)).trans hle, fun x hx => ?_⟩
            have hsub : A ∩ G.neighborFinset x ⊆ A.erase u ∩ G.neighborFinset x := fun v hv =>
              mem_inter.mpr ⟨mem_erase.mpr ⟨fun h => (mem_filter.mp hx).2
                (h ▸ ((G.mem_neighborFinset x v).mp (mem_inter.mp hv).2).symm), (mem_inter.mp hv).1⟩, (mem_inter.mp hv).2⟩
            exact (hd x (mem_filter.mp hx).1).trans (card_le_card hsub)
          · obtain ⟨u, huA, hhit⟩ := exists_greedy_hit_gt G A Q hd (hcond (by omega))
            refine ⟨u, huA, ?_, fun x hx => ?_⟩
            · have h1 : (Q.filter (fun x => ¬ G.Adj u x)).card + (Q.filter (fun x => G.Adj u x)).card = Q.card := by
                rw [add_comm, card_filter_add_card_filter_not]
              omega
            · have hsub : A ∩ G.neighborFinset x ⊆ A.erase u ∩ G.neighborFinset x := fun v hv =>
                mem_inter.mpr ⟨mem_erase.mpr ⟨fun h => (mem_filter.mp hx).2
                  (h ▸ ((G.mem_neighborFinset x v).mp (mem_inter.mp hv).2).symm), (mem_inter.mp hv).1⟩, (mem_inter.mp hv).2⟩
              exact (hd x (mem_filter.mp hx).1).trans (card_le_card hsub)
        obtain ⟨u₁, hu₁, hT1c, hd1⟩ := hGreedyD Nb1 T 6 (by omega) hdeg3 (fun _ => by rw [hNb9]; omega)
        let A1 := Nb1.erase u₁; let T1 := T.filter (fun x => ¬ G.Adj u₁ x)
        have hA1c : A1.card = 8 := by dsimp only [A1]; rw [card_erase_of_mem hu₁]; omega
        have hT1c' : T1.card ≤ 6 := hT1c
        obtain ⟨u₂, hu₂, hT2c, hd2⟩ := hGreedyD A1 T1 3 (by omega) hd1 (fun _ => by rw [hA1c]; omega)
        let A2 := A1.erase u₂; let T2 := T1.filter (fun x => ¬ G.Adj u₂ x)
        have hA2c : A2.card = 7 := by dsimp only [A2]; rw [card_erase_of_mem hu₂]; omega
        have hT2c' : T2.card ≤ 3 := hT2c
        obtain ⟨u₃, hu₃, hT3c, _⟩ := hGreedyD A2 T2 1 (by omega) hd2 (fun _ => by rw [hA2c]; omega)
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
        exact hclose_U U 3 hUsub hUc le_rfl (by omega)

/-- **Complete Hoa Window Closure for `s ∈ {7, 8, 9}`, `5 ≤ Δ ≤ s - 2` (0 sorry)**. -/
theorem delZ_absurd_of_hoa_window_s7to9_le_s_sub2 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ : ℕ}
    (hs7 : 7 ≤ s) (hs9 : s ≤ 9) (hΔ5 : 5 ≤ Δ) (hΔ_le : Δ ≤ s - 2)
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hLs : Ls G < 2 * (s : ℝ))
    (W S_W : Finset V) (hW_ne : W.Nonempty) (hdisj : Disjoint W S_W)
    (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_lb : s + 3 ≤ W.card + Δ)
    (hSW_ub : 2 * S_W.card + 4 ≤ 2 * s + Δ) : False := by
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
  have ha : 2 * a + 2 ≤ Δ := by omega
  have hΔa : Δ + (S_W.card - (s - 1)) ≤ s := by omega
  have hs6 : 6 ≤ s := by omega
  have hΔ4 : 4 ≤ Δ := by omega
  have hΔ2 : Δ + 2 ≤ s := by omega
  by_cases hBrI : ∃ b₁ ∈ W, ¬ G.Adj b₁ z
  · obtain ⟨b₁, hb₁W, hb₁_notz⟩ := hBrI
    by_cases hspec : (s = 7 ∧ Δ = 5 ∧ a = 1) ∨ (s = 8 ∧ Δ = 6 ∧ a = 1) ∨ (s = 8 ∧ Δ = 6 ∧ a = 2) ∨
        (s = 9 ∧ Δ = 6 ∧ a = 2) ∨ (s = 9 ∧ Δ = 7 ∧ a = 1) ∨ (s = 9 ∧ Δ = 7 ∧ a = 2)
    · have h2s : (2 * s : ℝ) ≤ Ls G := by
        rcases hspec with ⟨hs, hΔ, ha1⟩ | ⟨hs, hΔ, ha1⟩ | ⟨hs, hΔ, ha2⟩ |
          ⟨hs, hΔ, ha2⟩ | ⟨hs, hΔ, ha1⟩ | ⟨hs, hΔ, ha2⟩
        · exact delZ_hoa_branchI_s7to9_a1 G hConn z (Or.inl ⟨hs, hΔ⟩) hrest hn W S_W hdisj hzW hzSW
            hW_nbr hW_lb (by omega) b₁ hb₁W hb₁_notz
        · exact delZ_hoa_branchI_s7to9_a1 G hConn z (Or.inr (Or.inl ⟨hs, hΔ⟩)) hrest hn W S_W hdisj hzW hzSW
            hW_nbr hW_lb (by omega) b₁ hb₁W hb₁_notz
        · exact delZ_hoa_branchI_s7to9_a2 G hConn z (Or.inl ⟨hs, hΔ⟩) hrest hn W S_W hdisj hzW hzSW
            hW_nbr hW_lb (by omega) b₁ hb₁W hb₁_notz
        · exact delZ_hoa_branchI_s7to9_a2 G hConn z (Or.inr (Or.inl ⟨hs, hΔ⟩)) hrest hn W S_W hdisj hzW hzSW
            hW_nbr hW_lb (by omega) b₁ hb₁W hb₁_notz
        · exact delZ_hoa_branchI_s7to9_a1 G hConn z (Or.inr (Or.inr ⟨hs, hΔ⟩)) hrest hn W S_W hdisj hzW hzSW
            hW_nbr hW_lb (by omega) b₁ hb₁W hb₁_notz
        · exact delZ_hoa_branchI_s7to9_a2 G hConn z (Or.inr (Or.inr ⟨hs, hΔ⟩)) hrest hn W S_W hdisj hzW hzSW
            hW_nbr hW_lb (by omega) b₁ hb₁W hb₁_notz
      linarith
    · have hcert1 : (∃ b₁ ∈ W, ¬ G.Adj b₁ z) → SplitCert1 s Δ (S_W.card - (s - 1)) := fun _ ha1 =>
        split7to9_cert1_ne hs7 hs9 hΔ5 hΔ_le ha ha1 (by
          rintro (h1 | h2 | h3)
          · exact hspec (Or.inr (Or.inr (Or.inl h1)))
          · exact hspec (Or.inr (Or.inr (Or.inr (Or.inl h2))))
          · exact hspec (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3)))))) ha1
      have hcert2 : SplitCert2 s Δ (S_W.card - (s - 1)) := split7to9_cert2_ne hs7 hs9 hΔ5 hΔ_le ha hspec
      have hLs2 : (2 * (s : ℕ) : ℝ) ≤ Ls G :=
        delZ_hoa_e_cancellation_split G hConn z hs6 hΔ4 hΔ2 hrest hn
          W S_W hW_ne hdisj hzW hzSW hW_nbr hW_lb hSW_ub hΔa hcert1 hcert2
      linarith
  · push Not at hBrI
    by_cases hspec : (s = 7 ∧ Δ = 5 ∧ a = 1) ∨ (s = 8 ∧ Δ = 6 ∧ a = 1) ∨ (s = 8 ∧ Δ = 6 ∧ a = 2) ∨
        (s = 9 ∧ Δ = 6 ∧ a = 2) ∨ (s = 9 ∧ Δ = 7 ∧ a = 1) ∨ (s = 9 ∧ Δ = 7 ∧ a = 2)
    · have h2s := delZ_hoa_branchII_s7to9_special G hConn z hspec hrest hn W S_W hW_ne hdisj hzW hzSW
        hW_nbr hW_lb hSW_eq hBrI
      linarith
    · have hcert1 : (∃ b₁ ∈ W, ¬ G.Adj b₁ z) → SplitCert1 s Δ (S_W.card - (s - 1)) := fun ⟨b₁, hb₁, hnz⟩ =>
        absurd (hBrI b₁ hb₁) hnz
      have hcert2 : SplitCert2 s Δ (S_W.card - (s - 1)) := split7to9_cert2_ne hs7 hs9 hΔ5 hΔ_le ha hspec
      have hLs2 : (2 * (s : ℕ) : ℝ) ≤ Ls G :=
        delZ_hoa_e_cancellation_split G hConn z hs6 hΔ4 hΔ2 hrest hn
          W S_W hW_ne hdisj hzW hzSW hW_nbr hW_lb hSW_ub hΔa hcert1 hcert2
      linarith

end WOWII190
