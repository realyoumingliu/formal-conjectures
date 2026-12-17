import WOWII190.DelZ_ShortestPath_Case2b
import WOWII190.DelZ_S11_Case2b_93

/-!
# `DelZ_S11_HoaSpecial.lean` — All special Hoa-window cells for `s = 11` (0 sorry)
Closes all 6 special `(Δ, a)` cells at `s = 11`:
1. `delZ_hoa_branchII_11_special`: Branch II for `(11,8,3)`, `(11,9,2)`, `(11,9,3)`.
2. `delZ_hoa_branchI_11_a2`: Branch I for `(11,8,2)` (`385 < 495`) & `(11,9,2)` (`910 < 990`).
3. `delZ_hoa_branchI_11_8_3`: Branch I for `(11,8,3)` (2-step greedy `30 < 36` + `5+28=33 < 45`).
4. `delZ_hoa_branchI_11_9_3`: Branch I for `(11,9,3)` (4-step greedy + `4+36=40 < 45` + direct shortest-path).
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Reusable double-counting lemma: if `∀ x ∈ T, |(A \ N(x))| ≤ m` and
    `T.card * C(m, u) < k * C(A.card, u)`, then `∃ U ⊆ A, U.card = u ∧ |(T \ N(U))| < k`. -/
lemma exists_subset_undom_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    (A T : Finset V) {u m k : ℕ}
    (hmiss : ∀ x ∈ T, (A \ G.neighborFinset x).card ≤ m)
    (hineq : T.card * Nat.choose m u < k * Nat.choose A.card u) :
    ∃ U ⊆ A, U.card = u ∧ (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card < k := by
  let Pu := A.powersetCard u
  let RT (U : Finset V) := T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)
  have hsum_eq : ∑ U ∈ Pu, (RT U).card = ∑ x ∈ T, ((A \ G.neighborFinset x).powersetCard u).card := by
    have h1 : ∀ U ∈ Pu, (RT U).card = ∑ x ∈ T, if U ⊆ A \ G.neighborFinset x then 1 else 0 := fun U hU => by
      have hUsub := (mem_powersetCard.mp hU).1; rw [card_filter]; refine sum_congr rfl fun x _ => ?_
      have hiff : (∀ w ∈ U, ¬ G.Adj w x) ↔ U ⊆ A \ G.neighborFinset x :=
        ⟨fun h w hw => mem_sdiff.mpr ⟨hUsub hw, fun hwx => h w hw ((G.mem_neighborFinset x w).mp hwx).symm⟩,
         fun h w hw hwx => (mem_sdiff.mp (h hw)).2 ((G.mem_neighborFinset x w).mpr hwx.symm)⟩
      simp [hiff]
    rw [sum_congr rfl h1, sum_comm]; refine sum_congr rfl fun x _ => ?_
    have h2 : (A \ G.neighborFinset x).powersetCard u = Pu.filter (fun U => U ⊆ A \ G.neighborFinset x) := by
      ext U; simp only [Pu, mem_powersetCard, mem_filter]
      exact ⟨fun ⟨hs, hc⟩ => ⟨⟨hs.trans sdiff_subset, hc⟩, hs⟩, fun ⟨⟨_, hc⟩, hs⟩ => ⟨hs, hc⟩⟩
    rw [h2, card_filter]
  by_contra hno; push Not at hno
  have hge : k * Pu.card ≤ ∑ U ∈ Pu, (RT U).card := by
    calc k * Pu.card = ∑ _U ∈ Pu, k := by simp [mul_comm]
      _ ≤ ∑ U ∈ Pu, (RT U).card := sum_le_sum fun U hU => hno U (mem_powersetCard.mp hU).1 (mem_powersetCard.mp hU).2
  have hle : ∑ x ∈ T, ((A \ G.neighborFinset x).powersetCard u).card ≤ T.card * Nat.choose m u := by
    calc ∑ x ∈ T, ((A \ G.neighborFinset x).powersetCard u).card
        = ∑ x ∈ T, Nat.choose (A \ G.neighborFinset x).card u := sum_congr rfl fun x _ => card_powersetCard u _
      _ ≤ ∑ _x ∈ T, Nat.choose m u := sum_le_sum fun x hx => Nat.choose_le_choose u (hmiss x hx)
      _ = T.card * Nat.choose m u := by simp
  have hPu : Pu.card = Nat.choose A.card u := card_powersetCard u A
  rw [hPu, hsum_eq] at hge; omega

/-- Reusable greedy-step lemma: if `∀ x ∈ T, d ≤ |A ∩ N(x)|` and `t * A.card < T.card * d`,
    then `∃ u ∈ A, t + 1 ≤ |T ∩ N(u)|`. -/
lemma exists_greedy_hit_gt (G : SimpleGraph V) [DecidableRel G.Adj]
    (A T : Finset V) {d t : ℕ}
    (hdeg : ∀ x ∈ T, d ≤ (A ∩ G.neighborFinset x).card)
    (hineq : t * A.card < T.card * d) :
    ∃ u ∈ A, t + 1 ≤ (T.filter (fun x => G.Adj u x)).card := by
  have hsum : ∑ u ∈ A, (T.filter (fun x => G.Adj u x)).card = ∑ x ∈ T, (A ∩ G.neighborFinset x).card := by
    have h1 : ∀ u ∈ A, (T.filter (fun x => G.Adj u x)).card = ∑ x ∈ T, if G.Adj u x then 1 else 0 := fun u _ => by
      rw [card_filter]
    have h2 : ∀ x ∈ T, (A ∩ G.neighborFinset x).card = ∑ u ∈ A, if G.Adj u x then 1 else 0 := fun x _ => by
      rw [show A ∩ G.neighborFinset x = A.filter (fun u => G.Adj u x) by ext u; simp [mem_inter, mem_filter, G.mem_neighborFinset, adj_comm], card_filter]
    rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2]
  have hlb : T.card * d ≤ ∑ u ∈ A, (T.filter (fun x => G.Adj u x)).card := by
    rw [hsum]; calc T.card * d = ∑ _x ∈ T, d := by simp
      _ ≤ ∑ x ∈ T, (A ∩ G.neighborFinset x).card := sum_le_sum hdeg
  by_contra hall; push Not at hall
  have hub : ∑ u ∈ A, (T.filter (fun x => G.Adj u x)).card ≤ t * A.card := by
    calc ∑ u ∈ A, (T.filter (fun x => G.Adj u x)).card ≤ ∑ _u ∈ A, t := sum_le_sum fun u hu => by have := hall u hu; omega
      _ = t * A.card := by simp [mul_comm]
  omega

/-- **Branch II closure for `(11,8,3)`, `(11,9,2)`, `(11,9,3)` (0 sorry).** -/
theorem delZ_hoa_branchII_11_special (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ a : ℕ}
    (hcell : (Δ = 8 ∧ a = 3) ∨ (Δ = 9 ∧ a = 2) ∨ (Δ = 9 ∧ a = 3))
    (hrest : ∀ v : V, v ≠ z → 11 ≤ G.degree v)
    (hn : Fintype.card V = 22 + Δ)
    (W S_W : Finset V) (hW_ne : W.Nonempty) (hdisj : Disjoint W S_W)
    (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_lb : 14 ≤ W.card + Δ) (hSW_eq : S_W.card = 10 + a)
    (hW_all_z : ∀ w ∈ W, G.Adj w z) :
    (22 : ℝ) ≤ Ls G := by
  obtain ⟨w₀, hw₀W⟩ := hW_ne
  let T := (Finset.univ.erase z) \ (W ∪ S_W)
  let Nw := (G.neighborFinset w₀).erase z
  let M := S_W \ Nw
  have hNw_sub : Nw ⊆ S_W := hW_nbr w₀ hw₀W
  have hNw_card : 10 ≤ Nw.card := by
    have h1 := hrest w₀ (fun h => hzW (h ▸ hw₀W)); rw [← G.card_neighborFinset_eq_degree] at h1
    have h2 : z ∈ G.neighborFinset w₀ := (G.mem_neighborFinset w₀ z).mpr (hW_all_z w₀ hw₀W)
    have h3 : Nw.card = (G.neighborFinset w₀).card - 1 := card_erase_of_mem h2; omega
  have hNw_le : Nw.card ≤ S_W.card := card_le_card hNw_sub
  have hM_card : M.card = S_W.card - Nw.card := by dsimp only [M]; rw [card_sdiff, inter_eq_left.mpr hNw_sub]
  have hM_le : M.card ≤ a := by omega
  have hz_not_WSW : z ∉ W ∪ S_W := fun h => (mem_union.mp h).elim hzW hzSW
  have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx => mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), mem_univ x⟩
  have hT_card_eq : T.card = 21 + Δ - (W.card + S_W.card) := by
    dsimp only [T]
    rw [card_sdiff, inter_eq_left.mpr hWSW_sub, card_erase_of_mem (mem_univ z), card_univ, card_union_of_disjoint hdisj]; omega
  have hT_le : T.card ≤ 2 * Δ - 3 - a := by omega
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := fun x hxT w hwW hxw => by
    have hxz : x ≠ z := (mem_erase.mp (mem_sdiff.mp hxT).1).1
    exact (mem_sdiff.mp hxT).2 (mem_union_right _ (hW_nbr w hwW (mem_erase.mpr ⟨hxz, (G.mem_neighborFinset w x).mpr hxw.symm⟩)))
  have hTM_disj : Disjoint T M := Finset.disjoint_left.mpr fun x hxT hxM =>
    (mem_sdiff.mp hxT).2 (mem_union_right _ (mem_sdiff.mp hxM).1)
  have hTM_card : (T ∪ M).card = T.card + M.card := card_union_of_disjoint hTM_disj
  have hW_hit : ∀ U : Finset V, U ⊆ S_W → a + 1 ≤ U.card → ∀ w ∈ W, ∃ u ∈ U, G.Adj u w := fun U hUsub hUa w hwW => by
    by_contra hno; push Not at hno
    have hsub : (G.neighborFinset w).erase z ⊆ S_W \ U := fun u hu =>
      mem_sdiff.mpr ⟨hW_nbr w hwW hu, fun huU => hno u huU ((G.mem_neighborFinset w u).mp (mem_erase.mp hu).2).symm⟩
    have hle := card_le_card hsub; rw [card_sdiff, inter_eq_left.mpr hUsub] at hle
    have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
    have hz : z ∈ G.neighborFinset w := (G.mem_neighborFinset w z).mpr (hW_all_z w hwW)
    have := card_erase_of_mem hz; omega
  have hclose_U : ∀ (U : Finset V) (u : ℕ), U ⊆ Nw → U.card = u → a + 1 ≤ u →
      (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card + M.card + u + 1 ≤ Δ → (22 : ℝ) ≤ Ls G := by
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
    have h22 : 22 ≤ Fintype.card V - D.card - R.card := by omega
    exact (show (22 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h22).trans habs
  by_cases hall : ∀ x ∈ T, (Nw \ G.neighborFinset x).card ≤ Δ - 2
  · rcases hcell with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h10 : Nat.choose 10 4 ≤ Nat.choose Nw.card 4 := Nat.choose_le_choose 4 hNw_card
      have hineq : T.card * Nat.choose 6 4 < 1 * Nat.choose Nw.card 4 :=
        (Nat.mul_le_mul_right _ hT_le).trans_lt ((show 10 * Nat.choose 6 4 < 1 * Nat.choose 10 4 by decide).trans_le (Nat.mul_le_mul_left 1 h10))
      obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T hall hineq
      exact hclose_U U 4 hUsub hUc le_rfl (by omega)
    · have h10 : Nat.choose 10 3 ≤ Nat.choose Nw.card 3 := Nat.choose_le_choose 3 hNw_card
      have hineq : T.card * Nat.choose 7 3 < 4 * Nat.choose Nw.card 3 :=
        (Nat.mul_le_mul_right _ hT_le).trans_lt ((show 13 * Nat.choose 7 3 < 4 * Nat.choose 10 3 by decide).trans_le (Nat.mul_le_mul_left 4 h10))
      obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T hall hineq
      exact hclose_U U 3 hUsub hUc le_rfl (by omega)
    · by_cases h11 : T.card ≤ 11 ∨ 11 ≤ Nw.card
      · have hineq : T.card * Nat.choose 7 4 < 2 * Nat.choose Nw.card 4 := by
          rcases h11 with hT11 | hN11
          · exact (Nat.mul_le_mul_right _ hT11).trans_lt
              ((show 11 * Nat.choose 7 4 < 2 * Nat.choose 10 4 by decide).trans_le (Nat.mul_le_mul_left 2 (Nat.choose_le_choose 4 hNw_card)))
          · exact (Nat.mul_le_mul_right _ hT_le).trans_lt
              ((show 12 * Nat.choose 7 4 < 2 * Nat.choose 11 4 by decide).trans_le (Nat.mul_le_mul_left 2 (Nat.choose_le_choose 4 hN11)))
        obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T hall hineq
        exact hclose_U U 4 hUsub hUc le_rfl (by omega)
      · have hT12 : T.card = 12 := by omega
        have hN10 : Nw.card = 10 := by omega
        have hdeg3 : ∀ x ∈ T, 3 ≤ (Nw ∩ G.neighborFinset x).card := fun x hx => by
          have h1 : (Nw \ G.neighborFinset x).card = Nw.card - (Nw ∩ G.neighborFinset x).card := by rw [card_sdiff, inter_comm]
          have h2 := hall x hx; omega
        obtain ⟨u₁, hu₁Nw, hu₁hit⟩ := exists_greedy_hit_gt G Nw T (d := 3) (t := 3) hdeg3 (by omega)
        let T1 := T.filter (fun x => ¬ G.Adj u₁ x)
        have hT1c : T1.card ≤ 8 := by
          have h1 : T1.card + (T.filter (fun x => G.Adj u₁ x)).card = T.card := by
            dsimp only [T1]; rw [add_comm, filter_card_add_filter_neg_card_eq_card]
          omega
        have hmiss6 : ∀ x ∈ T1, (Nw.erase u₁ \ G.neighborFinset x).card ≤ 6 := fun x hx => by
          have hxT := (mem_filter.mp hx).1; have hno := (mem_filter.mp hx).2
          have hu₁in : u₁ ∈ Nw \ G.neighborFinset x := mem_sdiff.mpr ⟨hu₁Nw, fun h => hno ((G.mem_neighborFinset x u₁).mp h).symm⟩
          have heq : Nw.erase u₁ \ G.neighborFinset x = (Nw \ G.neighborFinset x).erase u₁ := by ext v; simp [mem_sdiff, mem_erase]; tauto
          rw [heq, card_erase_of_mem hu₁in]; have := hall x hxT; omega
        have her9 : (Nw.erase u₁).card = 9 := by rw [card_erase_of_mem hu₁Nw]; omega
        have hineq : T1.card * Nat.choose 6 3 < 2 * Nat.choose (Nw.erase u₁).card 3 := by
          rw [her9]; exact (Nat.mul_le_mul_right _ hT1c).trans_lt (by decide)
        obtain ⟨U0, hU0sub, hU0c, hRT1⟩ := exists_subset_undom_lt G (Nw.erase u₁) T1 hmiss6 hineq
        have hu₁not : u₁ ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
        have hRT_sub : T.filter (fun x => ∀ w ∈ insert u₁ U0, ¬ G.Adj w x) ⊆ T1.filter (fun x => ∀ w ∈ U0, ¬ G.Adj w x) := fun x hx => by
          have hxT := (mem_filter.mp hx).1; have hno := (mem_filter.mp hx).2
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨hxT, hno u₁ (mem_insert_self _ _)⟩, fun w hw => hno w (mem_insert_of_mem hw)⟩
        have hRT_lt2 : (T.filter (fun x => ∀ w ∈ insert u₁ U0, ¬ G.Adj w x)).card < 2 := (card_le_card hRT_sub).trans_lt hRT1
        exact hclose_U (insert u₁ U0) 4 (insert_subset hu₁Nw (hU0sub.trans (erase_subset _ _))) (by rw [card_insert_of_notMem hu₁not, hU0c]) le_rfl (by omega)
  · push Not at hall
    obtain ⟨x₀, hx₀T, hx₀_miss⟩ := hall
    have hx₀z : x₀ ≠ z := (mem_erase.mp (mem_sdiff.mp hx₀T).1).1
    let Cov := insert x₀ (G.neighborFinset x₀ ∩ (T ∪ M))
    have hCov_sub : Cov ⊆ T ∪ M := insert_subset (mem_union_left _ hx₀T) inter_subset_right
    have hCov_c : Cov.card = (G.neighborFinset x₀ ∩ (T ∪ M)).card + 1 :=
      card_insert_of_notMem fun h => G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp (mem_inter.mp h).1)
    have hmiss_eq : (Nw \ G.neighborFinset x₀).card = Nw.card - (Nw ∩ G.neighborFinset x₀).card := by rw [card_sdiff, inter_comm]
    have hinter_le : (Nw ∩ G.neighborFinset x₀).card ≤ Nw.card := card_le_card inter_subset_left
    have hdegx : 11 ≤ (G.neighborFinset x₀).card := by rw [G.card_neighborFinset_eq_degree]; exact hrest x₀ hx₀z
    by_cases hx₀_adjz : G.Adj x₀ z
    · let D : Finset V := {x₀, z, w₀}
      have hD_card : D.card ≤ 3 := by
        dsimp only [D]; have h1 := card_insert_le x₀ ({z, w₀} : Finset V); have h2 := card_insert_le z ({w₀} : Finset V); simp at h2; omega
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_of_adj G {z, w₀} (connected_insert_star G z {w₀} fun v hv => by rw [mem_singleton.mp hv]; exact (hW_all_z w₀ hw₀W).symm)
          x₀ z (mem_insert_self _ _) hx₀_adjz.symm
      have hN_sub : G.neighborFinset x₀ ⊆ insert z ((Nw ∩ G.neighborFinset x₀) ∪ (G.neighborFinset x₀ ∩ (T ∪ M))) := fun v hv => by
        have hxv := (G.mem_neighborFinset x₀ v).mp hv
        by_cases hvz : v = z
        · rw [hvz]; exact mem_insert_self _ _
        · refine mem_insert_of_mem ?_
          by_cases hvNw : v ∈ Nw
          · exact mem_union_left _ (mem_inter.mpr ⟨hvNw, hv⟩)
          · refine mem_union_right _ (mem_inter.mpr ⟨hv, ?_⟩)
            by_cases hvSW : v ∈ S_W
            · exact mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hvNw⟩)
            · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩, fun h => (mem_union.mp h).elim (fun hW => hT_no_W x₀ hx₀T v hW hxv) hvSW⟩)
      have hCov_lb : 11 + (Nw \ G.neighborFinset x₀).card ≤ Cov.card + Nw.card := by
        have h1 := (card_le_card hN_sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1))
        omega
      let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
      have hR_sub : R ⊆ (T ∪ M) \ Cov := fun v hv => by
        have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
        have hvz : v ≠ z := fun h => hvnotD (h ▸ mem_insert_of_mem (mem_insert_self _ _))
        have hvnotW : v ∉ W := fun hvW => hvno z (mem_insert_of_mem (mem_insert_self _ _)) (hW_all_z v hvW).symm
        refine mem_sdiff.mpr ⟨?_, fun hvCov => ?_⟩
        · by_cases hvSW : v ∈ S_W
          · by_cases hvNw : v ∈ Nw
            · exact absurd ((G.mem_neighborFinset w₀ v).mp (mem_erase.mp hvNw).2) (hvno w₀ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
            · exact mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hvNw⟩)
          · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩, fun h => (mem_union.mp h).elim hvnotW hvSW⟩)
        · rcases mem_insert.mp hvCov with hvx | hvN
          · exact hvnotD (hvx ▸ mem_insert_self _ _)
          · exact hvno x₀ (mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp hvN).1)
      have hR_card : R.card ≤ Δ - 3 := by
        have h1 := card_le_card hR_sub; rw [card_sdiff, inter_eq_left.mpr hCov_sub] at h1; omega
      have habs := cds_absorption G hConn D ⟨x₀, mem_insert_self _ _⟩ hD_conn
      have h22 : 22 ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (22 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h22).trans habs
    · by_cases hx₀_pos : 0 < (Nw ∩ G.neighborFinset x₀).card
      · obtain ⟨u₀, hu₀⟩ := card_pos.mp hx₀_pos
        have hu₀Nw : u₀ ∈ Nw := (mem_inter.mp hu₀).1
        have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (mem_inter.mp hu₀).2
        have hw₀u₀ : G.Adj w₀ u₀ := (G.mem_neighborFinset w₀ u₀).mp (mem_erase.mp hu₀Nw).2
        let D : Finset V := {x₀, u₀, w₀, z}
        have hD_card : D.card ≤ 4 := by
          dsimp only [D]; have h1 := card_insert_le x₀ ({u₀, w₀, z} : Finset V)
          have h2 := card_insert_le u₀ ({w₀, z} : Finset V); have h3 := card_insert_le w₀ ({z} : Finset V); simp at h3; omega
        have hD_conn : (G.induce (D : Set V)).Connected :=
          connected_insert_of_adj G {u₀, w₀, z}
            (connected_insert_of_adj G {w₀, z}
              (connected_insert_star G w₀ {z} fun v hv => by rw [mem_singleton.mp hv]; exact hW_all_z w₀ hw₀W)
              u₀ w₀ (mem_insert_self _ _) hw₀u₀)
            x₀ u₀ (mem_insert_self _ _) hx₀u₀.symm
        have hN_sub : G.neighborFinset x₀ ⊆ (Nw ∩ G.neighborFinset x₀) ∪ (G.neighborFinset x₀ ∩ (T ∪ M)) := fun v hv => by
          have hxv := (G.mem_neighborFinset x₀ v).mp hv
          have hvz : v ≠ z := fun h => hx₀_adjz (h ▸ hxv)
          by_cases hvNw : v ∈ Nw
          · exact mem_union_left _ (mem_inter.mpr ⟨hvNw, hv⟩)
          · refine mem_union_right _ (mem_inter.mpr ⟨hv, ?_⟩)
            by_cases hvSW : v ∈ S_W
            · exact mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hvNw⟩)
            · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩, fun h => (mem_union.mp h).elim (fun hW => hT_no_W x₀ hx₀T v hW hxv) hvSW⟩)
        have hCov_lb : 12 + (Nw \ G.neighborFinset x₀).card ≤ Cov.card + Nw.card := by
          have h1 := (card_le_card hN_sub).trans (card_union_le _ _); omega
        let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
        have hR_sub : R ⊆ (T ∪ M) \ Cov := fun v hv => by
          have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
          have hvz : v ≠ z := fun h => hvnotD (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
          have hvnotW : v ∉ W := fun hvW => hvno z (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))) (hW_all_z v hvW).symm
          refine mem_sdiff.mpr ⟨?_, fun hvCov => ?_⟩
          · by_cases hvSW : v ∈ S_W
            · by_cases hvNw : v ∈ Nw
              · exact absurd ((G.mem_neighborFinset w₀ v).mp (mem_erase.mp hvNw).2) (hvno w₀ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
              · exact mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hvNw⟩)
            · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩, fun h => (mem_union.mp h).elim hvnotW hvSW⟩)
          · rcases mem_insert.mp hvCov with hvx | hvN
            · exact hvnotD (hvx ▸ mem_insert_self _ _)
            · exact hvno x₀ (mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp hvN).1)
        have hR_card : R.card ≤ Δ - 4 := by
          have h1 := card_le_card hR_sub; rw [card_sdiff, inter_eq_left.mpr hCov_sub] at h1; omega
        have habs := cds_absorption G hConn D ⟨x₀, mem_insert_self _ _⟩ hD_conn
        have h22 : 22 ≤ Fintype.card V - D.card - R.card := by omega
        exact (show (22 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h22).trans habs
      · have hx₀_zero : ∀ u ∈ Nw, ¬ G.Adj x₀ u := fun u hu hxu =>
          hx₀_pos (card_pos.mpr ⟨u, mem_inter.mpr ⟨hu, (G.mem_neighborFinset x₀ u).mpr hxu⟩⟩)
        have h22 := delZ_case2b_branchII G hConn z (s := 11) (Δ := Δ)
          hrest (by omega) W S_W hdisj hzW hzSW hW_all_z hW_nbr (by omega)
          w₀ hw₀W x₀ hx₀T hx₀_zero (by omega)
        norm_num at h22; exact h22

/-- **Branch I closure for `(s = 11, Δ ∈ {8, 9}, a = 2)` (0 sorry)**:
    - `(11,8,2)`: `11 * C(7,3) = 385 < 3 * C(11,3) = 495`; `miss ≥ 8` uses any 3-subset `U ⊆ Nb1` (dominates `W`).
    - `(11,9,2)`: `13 * C(8,4) = 910 < 3 * C(11,4) = 990`; `miss ≥ 9` uses any 3-subset `U ⊆ Nb1` (dominates `W`). -/
theorem delZ_hoa_branchI_11_a2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ : ℕ} (hΔ89 : Δ = 8 ∨ Δ = 9)
    (hrest : ∀ v : V, v ≠ z → 11 ≤ G.degree v)
    (hn : Fintype.card V = 22 + Δ)
    (W S_W : Finset V) (hW_ne : W.Nonempty) (hdisj : Disjoint W S_W)
    (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_lb : 14 ≤ W.card + Δ) (hSW_eq : S_W.card = 12)
    (b₁ : V) (hb₁W : b₁ ∈ W) (hb₁_notz : ¬ G.Adj b₁ z) :
    (22 : ℝ) ≤ Ls G := by
  let T := (Finset.univ.erase z) \ (W ∪ S_W)
  let Nb1 := G.neighborFinset b₁
  let M := S_W \ Nb1
  have hNb1_sub : Nb1 ⊆ S_W := fun u hu =>
    hW_nbr b₁ hb₁W (mem_erase.mpr ⟨fun h => hb₁_notz (h ▸ (G.mem_neighborFinset b₁ u).mp hu), hu⟩)
  have hNb1_card : 11 ≤ Nb1.card := by rw [G.card_neighborFinset_eq_degree]; exact hrest b₁ (fun h => hzW (h ▸ hb₁W))
  have hNb_le : Nb1.card ≤ S_W.card := card_le_card hNb1_sub
  have hM_card : M.card = S_W.card - Nb1.card := by dsimp only [M]; rw [card_sdiff, inter_eq_left.mpr hNb1_sub]
  have hM_le1 : M.card ≤ 1 := by omega
  have hz_not_WSW : z ∉ W ∪ S_W := fun h => (mem_union.mp h).elim hzW hzSW
  have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx => mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), mem_univ x⟩
  have hT_card_eq : T.card = 21 + Δ - (W.card + 12) := by
    dsimp only [T]
    rw [card_sdiff, inter_eq_left.mpr hWSW_sub, card_erase_of_mem (mem_univ z), card_univ, card_union_of_disjoint hdisj]; omega
  have hT_le : T.card ≤ 2 * Δ - 5 := by omega
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := fun x hxT w hwW hxw => by
    have hxz : x ≠ z := (mem_erase.mp (mem_sdiff.mp hxT).1).1
    exact (mem_sdiff.mp hxT).2 (mem_union_right _ (hW_nbr w hwW (mem_erase.mpr ⟨hxz, (G.mem_neighborFinset w x).mpr hxw.symm⟩)))
  have hTM_disj : Disjoint T M := Finset.disjoint_left.mpr fun x hxT hxM =>
    (mem_sdiff.mp hxT).2 (mem_union_right _ (mem_sdiff.mp hxM).1)
  have hTMz_card : (insert z (T ∪ M)).card = T.card + M.card + 1 := by
    have hz_not_TM : z ∉ T ∪ M := fun h => (mem_union.mp h).elim
      (fun hT => (mem_erase.mp (mem_sdiff.mp hT).1).1 rfl) (fun hM => hzSW (mem_sdiff.mp hM).1)
    rw [card_insert_of_notMem hz_not_TM, card_union_of_disjoint hTM_disj]
  have hW_hit_3 : ∀ U : Finset V, U ⊆ S_W → 3 ≤ U.card → ∀ w ∈ W, ∃ u ∈ U, G.Adj u w := fun U hUsub hU3 w hwW => by
    by_contra hno; push Not at hno
    have hsub : (G.neighborFinset w).erase z ⊆ S_W \ U := fun u hu =>
      mem_sdiff.mpr ⟨hW_nbr w hwW hu, fun huU => hno u huU ((G.mem_neighborFinset w u).mp (mem_erase.mp hu).2).symm⟩
    have hle := card_le_card hsub; rw [card_sdiff, inter_eq_left.mpr hUsub] at hle
    have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
    by_cases hz : z ∈ G.neighborFinset w
    · have := card_erase_of_mem hz; omega
    · rw [erase_eq_of_notMem hz] at hle; omega
  have hClose_star : ∀ (U : Finset V) (u : ℕ), U ⊆ Nb1 → U.card = u → 3 ≤ u →
      (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card + M.card + u + 2 ≤ Δ → (22 : ℝ) ≤ Ls G := by
    intro U u hUsub hUc hu3 hbound
    let D := insert b₁ U
    have hD_card : D.card ≤ u + 1 := by dsimp only [D]; have := card_insert_le b₁ U; omega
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
        · obtain ⟨u, huU, huv⟩ := hW_hit_3 U (hUsub.trans hNb1_sub) (by omega) v hvW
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
    have h22 : 22 ≤ Fintype.card V - D.card - R.card := by omega
    exact (show (22 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h22).trans habs
  by_cases hall : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ Δ - 1
  · rcases hΔ89 with rfl | rfl
    · have h11 : Nat.choose 11 3 ≤ Nat.choose Nb1.card 3 := Nat.choose_le_choose 3 hNb1_card
      have hineq : T.card * Nat.choose 7 3 < 3 * Nat.choose Nb1.card 3 :=
        (Nat.mul_le_mul_right _ hT_le).trans_lt ((show 11 * Nat.choose 7 3 < 3 * Nat.choose 11 3 by decide).trans_le (Nat.mul_le_mul_left 3 h11))
      obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nb1 T hall hineq
      exact hClose_star U 3 hUsub hUc le_rfl (by omega)
    · have h11 : Nat.choose 11 4 ≤ Nat.choose Nb1.card 4 := Nat.choose_le_choose 4 hNb1_card
      have hineq : T.card * Nat.choose 8 4 < 3 * Nat.choose Nb1.card 4 :=
        (Nat.mul_le_mul_right _ hT_le).trans_lt ((show 13 * Nat.choose 8 4 < 3 * Nat.choose 11 4 by decide).trans_le (Nat.mul_le_mul_left 3 h11))
      obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nb1 T hall hineq
      exact hClose_star U 4 hUsub hUc (by omega) (by omega)
  · push Not at hall
    have hCov_ge : ∀ x ∈ T, 11 + (Nb1 \ G.neighborFinset x).card + 1 ≤
        (insert x (G.neighborFinset x ∩ insert z (T ∪ M))).card + Nb1.card := fun x hxT => by
      have hxz : x ≠ z := (mem_erase.mp (mem_sdiff.mp hxT).1).1
      have hsub : G.neighborFinset x ⊆ (Nb1 ∩ G.neighborFinset x) ∪ (G.neighborFinset x ∩ insert z (T ∪ M)) := fun w hw => by
        have hxw := (G.mem_neighborFinset x w).mp hw
        by_cases hwNb : w ∈ Nb1
        · exact mem_union_left _ (mem_inter.mpr ⟨hwNb, hw⟩)
        · refine mem_union_right _ (mem_inter.mpr ⟨hw, ?_⟩)
          by_cases hwz : w = z
          · rw [hwz]; exact mem_insert_self _ _
          · refine mem_insert_of_mem ?_
            by_cases hwSW : w ∈ S_W
            · exact mem_union_right _ (mem_sdiff.mpr ⟨hwSW, hwNb⟩)
            · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwz, mem_univ w⟩, fun h => (mem_union.mp h).elim (fun hW => hT_no_W x hxT w hW hxw) hwSW⟩)
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      have h2 : (Nb1 \ G.neighborFinset x).card = Nb1.card - (Nb1 ∩ G.neighborFinset x).card := by rw [card_sdiff, inter_comm]
      have h3 : (Nb1 ∩ G.neighborFinset x).card ≤ Nb1.card := card_le_card inter_subset_left
      have h4 : 11 ≤ (G.neighborFinset x).card := by rw [G.card_neighborFinset_eq_degree]; exact hrest x hxz
      have h5 : (insert x (G.neighborFinset x ∩ insert z (T ∪ M))).card = (G.neighborFinset x ∩ insert z (T ∪ M)).card + 1 :=
        card_insert_of_notMem fun h => G.loopless.irrefl x ((G.mem_neighborFinset x x).mp (mem_inter.mp h).1)
      omega
    have hClose_x : ∀ x₀ ∈ T, ∀ u₀ ∈ Nb1, G.Adj x₀ u₀ →
        ∀ U : Finset V, U ⊆ Nb1 → u₀ ∈ U → U.card = 3 →
        (∃ extra : Finset V, extra ⊆ insert z (T ∪ M) \ insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M)) ∧
          (∀ v ∈ extra, ∃ u ∈ U, G.Adj u v) ∧
          (insert z (T ∪ M)).card - (insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))).card - extra.card ≤ Δ - 5) →
        (22 : ℝ) ≤ Ls G := by
      intro x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ U hUsub hu₀U hU3 ⟨extra, hexSub, hexDom, hrem⟩
      let D := insert x₀ (insert b₁ U)
      have hD_card : D.card ≤ 5 := by dsimp only [D]; have h1 := card_insert_le x₀ (insert b₁ U); have h2 := card_insert_le b₁ U; omega
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_of_adj G (insert b₁ U)
          (connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw))
          x₀ u₀ (mem_insert_of_mem hu₀U) hx₀u₀.symm
      let Cov := insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))
      have hCov_sub : Cov ⊆ insert z (T ∪ M) := insert_subset (mem_insert_of_mem (mem_union_left _ hx₀T)) inter_subset_right
      let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
      have hR_sub : R ⊆ (insert z (T ∪ M) \ Cov) \ extra := fun v hv => by
        have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
        refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨?_, fun hvCov => ?_⟩, fun hvEx => ?_⟩
        · by_cases hvz : v = z
          · rw [hvz]; exact mem_insert_self _ _
          · refine mem_insert_of_mem ?_
            by_cases hvW : v ∈ W
            · obtain ⟨u, huU, huv⟩ := hW_hit_3 U (hUsub.trans hNb1_sub) (by omega) v hvW
              exact absurd huv (hvno u (mem_insert_of_mem (mem_insert_of_mem huU)))
            · by_cases hvSW : v ∈ S_W
              · by_cases hvNb : v ∈ Nb1
                · exact absurd ((G.mem_neighborFinset b₁ v).mp hvNb) (hvno b₁ (mem_insert_of_mem (mem_insert_self _ _)))
                · exact mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hvNb⟩)
              · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩, fun h => (mem_union.mp h).elim hvW hvSW⟩)
        · rcases mem_insert.mp hvCov with hvx | hvN
          · exact hvnotD (hvx ▸ mem_insert_self _ _)
          · exact hvno x₀ (mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp hvN).1)
        · obtain ⟨u, huU, huv⟩ := hexDom v hvEx; exact hvno u (mem_insert_of_mem (mem_insert_of_mem huU)) huv
      have hR_le : R.card ≤ Δ - 5 := by
        have h1 := card_le_card hR_sub
        rw [card_sdiff, inter_eq_left.mpr hexSub, card_sdiff, inter_eq_left.mpr hCov_sub] at h1
        dsimp only [Cov] at h1; omega
      have habs := cds_absorption G hConn D ⟨x₀, mem_insert_self _ _⟩ hD_conn
      have h22 : 22 ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (22 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h22).trans habs
    by_cases hge_hi : ∃ x₀ ∈ T, Δ + 1 ≤ (Nb1 \ G.neighborFinset x₀).card
    · obtain ⟨x₀, hx₀T, hx₀_m⟩ := hge_hi
      by_cases hx₀_pos : 0 < (Nb1 ∩ G.neighborFinset x₀).card
      · obtain ⟨u₀, hu₀⟩ := card_pos.mp hx₀_pos
        have hu₀Nb1 : u₀ ∈ Nb1 := (mem_inter.mp hu₀).1
        have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (mem_inter.mp hu₀).2
        obtain ⟨U0, hU0sub, hU0c⟩ := exists_subset_card_eq (show 2 ≤ (Nb1.erase u₀).card by rw [card_erase_of_mem hu₀Nb1]; omega)
        have hu₀_not : u₀ ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
        refine hClose_x x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ (insert u₀ U0) (insert_subset hu₀Nb1 (hU0sub.trans (erase_subset _ _)))
          (mem_insert_self _ _) (by rw [card_insert_of_notMem hu₀_not, hU0c])
          ⟨∅, empty_subset _, fun _ h => absurd h (notMem_empty _), ?_⟩
        have := hCov_ge x₀ hx₀T; rw [card_empty, Nat.sub_zero]; omega
      · have hx₀_zero : ∀ u ∈ Nb1, ¬ G.Adj x₀ u := fun u hu hxu =>
          hx₀_pos (card_pos.mpr ⟨u, mem_inter.mpr ⟨hu, (G.mem_neighborFinset x₀ u).mpr hxu⟩⟩)
        have h22 := delZ_case2b_branchI G hConn z (s := 11) (Δ := Δ) (a := 2)
          hrest hn W S_W hdisj hzW hzSW hW_nbr hW_lb (by omega) (by omega) b₁ hb₁W hb₁_notz
          hNb1_sub hNb1_card (by omega) (by change M.card ≤ 1; omega) x₀ hx₀T hx₀_zero (by omega)
        norm_num at h22; exact h22
    · push Not at hge_hi
      obtain ⟨x₀, hx₀T, hx₀_m⟩ := hall
      have hx₀_pos : 0 < (Nb1 ∩ G.neighborFinset x₀).card := by
        have h1 : (Nb1 \ G.neighborFinset x₀).card = Nb1.card - (Nb1 ∩ G.neighborFinset x₀).card := by rw [card_sdiff, inter_comm]
        have h2 := hge_hi x₀ hx₀T; omega
      obtain ⟨u₀, hu₀⟩ := card_pos.mp hx₀_pos
      have hu₀Nb1 : u₀ ∈ Nb1 := (mem_inter.mp hu₀).1
      have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (mem_inter.mp hu₀).2
      let Cov := insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))
      have hCov_sub : Cov ⊆ insert z (T ∪ M) := insert_subset (mem_insert_of_mem (mem_union_left _ hx₀T)) inter_subset_right
      have hRem_le : (insert z (T ∪ M) \ Cov).card ≤ Δ - 4 := by
        have := hCov_ge x₀ hx₀T; rw [card_sdiff, inter_eq_left.mpr hCov_sub]; dsimp only [Cov]; omega
      by_cases hRem_ok : (insert z (T ∪ M) \ Cov).card ≤ Δ - 5
      · obtain ⟨U0, hU0sub, hU0c⟩ := exists_subset_card_eq (show 2 ≤ (Nb1.erase u₀).card by rw [card_erase_of_mem hu₀Nb1]; omega)
        have hu₀_not : u₀ ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
        refine hClose_x x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ (insert u₀ U0) (insert_subset hu₀Nb1 (hU0sub.trans (erase_subset _ _)))
          (mem_insert_self _ _) (by rw [card_insert_of_notMem hu₀_not, hU0c])
          ⟨∅, empty_subset _, fun _ h => absurd h (notMem_empty _), ?_⟩
        rw [card_sdiff, inter_eq_left.mpr hCov_sub] at hRem_ok; dsimp only [Cov] at hRem_ok; rw [card_empty, Nat.sub_zero]; omega
      · have hex_y : ∃ y ∈ insert z (T ∪ M) \ Cov, y ∈ T := by
          by_contra hno; push Not at hno
          have hsub : insert z (T ∪ M) \ Cov ⊆ insert z M := fun v hv => by
            rcases mem_insert.mp (mem_sdiff.mp hv).1 with hvz | hvTM
            · rw [hvz]; exact mem_insert_self _ _
            · rcases mem_union.mp hvTM with hvT | hvM
              · exact absurd hvT (hno v hv)
              · exact mem_insert_of_mem hvM
          have h1 := card_le_card hsub; have h2 := card_insert_le z M; omega
        obtain ⟨y, hyRem, hyT⟩ := hex_y
        have hy_miss : ((Nb1.erase u₀) \ G.neighborFinset y).card ≤ Δ :=
          (card_le_card (sdiff_subset_sdiff (erase_subset _ _) (Subset.refl _))).trans (by have := hge_hi y hyT; omega)
        obtain ⟨u₁, hu₁⟩ := card_pos.mp (show 0 < ((Nb1.erase u₀) ∩ G.neighborFinset y).card by
          have h1 : ((Nb1.erase u₀) \ G.neighborFinset y).card = (Nb1.erase u₀).card - ((Nb1.erase u₀) ∩ G.neighborFinset y).card := by rw [card_sdiff, inter_comm]
          have h2 : (Nb1.erase u₀).card = Nb1.card - 1 := card_erase_of_mem hu₀Nb1; omega)
        have hu₁er : u₁ ∈ Nb1.erase u₀ := (mem_inter.mp hu₁).1
        have hu₁y : G.Adj u₁ y := ((G.mem_neighborFinset y u₁).mp (mem_inter.mp hu₁).2).symm
        obtain ⟨u₂, hu₂⟩ := card_pos.mp (show 0 < ((Nb1.erase u₀).erase u₁).card by
          rw [card_erase_of_mem hu₁er, card_erase_of_mem hu₀Nb1]; omega)
        have hu₁ne : u₁ ≠ u₀ := (mem_erase.mp hu₁er).1
        have hu₂ne1 : u₂ ≠ u₁ := (mem_erase.mp hu₂).1
        have hu₂ne0 : u₂ ≠ u₀ := (mem_erase.mp (mem_of_mem_erase hu₂)).1
        let U : Finset V := {u₀, u₁, u₂}
        have hUsub : U ⊆ Nb1 := insert_subset hu₀Nb1 (insert_subset (mem_of_mem_erase hu₁er) (singleton_subset_iff.mpr (mem_of_mem_erase (mem_of_mem_erase hu₂))))
        have hU3 : U.card = 3 := by
          dsimp only [U]
          rw [card_insert_of_notMem (by simp [hu₁ne.symm, hu₂ne0.symm]), card_insert_of_notMem (by simp [hu₂ne1.symm]), card_singleton]
        refine hClose_x x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ U hUsub (mem_insert_self _ _) hU3
          ⟨{y}, singleton_subset_iff.mpr hyRem, fun v hv => by rw [mem_singleton.mp hv]; exact ⟨u₁, mem_insert_of_mem (mem_insert_self _ _), hu₁y⟩, ?_⟩
        rw [card_sdiff, inter_eq_left.mpr hCov_sub] at hRem_le; dsimp only [Cov] at hRem_le; rw [card_singleton]; omega

/-- **Branch I closure for `(s = 11, Δ ∈ {8, 9}, a = 3)` (0 sorry)**:
    - `(11,8,3)`: `miss ≤ 7` uses 2-step greedy + `3 * C(5,2) = 30 < C(9,2) = 36`;
      `miss ≥ 8` uses `BadW + BadY ≤ 5 + 28 = 33 < 45` or `delZ_case2b_branchI` (`8+3=11`).
    - `(11,9,3)`: `miss ≤ 8` uses 4-step greedy (`12→8→5→3→1`);
      `miss ≥ 9` uses `BadW + BadY ≤ 4 + 36 = 40 < 45` or direct shortest-path (`|W|=5` vs `|W|≥6`)! -/
theorem delZ_hoa_branchI_11_a3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ : ℕ} (hΔ89 : Δ = 8 ∨ Δ = 9)
    (hrest : ∀ v : V, v ≠ z → 11 ≤ G.degree v)
    (hn : Fintype.card V = 22 + Δ)
    (W S_W : Finset V) (hW_ne : W.Nonempty) (hdisj : Disjoint W S_W)
    (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_lb : 14 ≤ W.card + Δ) (hSW_eq : S_W.card = 13)
    (b₁ : V) (hb₁W : b₁ ∈ W) (hb₁_notz : ¬ G.Adj b₁ z) :
    (22 : ℝ) ≤ Ls G := by
  let T := (Finset.univ.erase z) \ (W ∪ S_W)
  let Nb1 := G.neighborFinset b₁
  let M := S_W \ Nb1
  have hNb1_sub : Nb1 ⊆ S_W := fun u hu =>
    hW_nbr b₁ hb₁W (mem_erase.mpr ⟨fun h => hb₁_notz (h ▸ (G.mem_neighborFinset b₁ u).mp hu), hu⟩)
  have hNb1_card : 11 ≤ Nb1.card := by rw [G.card_neighborFinset_eq_degree]; exact hrest b₁ (fun h => hzW (h ▸ hb₁W))
  have hNb_le : Nb1.card ≤ S_W.card := card_le_card hNb1_sub
  have hM_card : M.card = S_W.card - Nb1.card := by dsimp only [M]; rw [card_sdiff, inter_eq_left.mpr hNb1_sub]
  have hM_le2 : M.card ≤ 2 := by omega
  have hz_not_WSW : z ∉ W ∪ S_W := fun h => (mem_union.mp h).elim hzW hzSW
  have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx => mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), mem_univ x⟩
  have hT_card_eq : T.card = 21 + Δ - (W.card + 13) := by
    dsimp only [T]
    rw [card_sdiff, inter_eq_left.mpr hWSW_sub, card_erase_of_mem (mem_univ z), card_univ, card_union_of_disjoint hdisj]; omega
  have hT_le : T.card ≤ 2 * Δ - 6 := by omega
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := fun x hxT w hwW hxw => by
    have hxz : x ≠ z := (mem_erase.mp (mem_sdiff.mp hxT).1).1
    exact (mem_sdiff.mp hxT).2 (mem_union_right _ (hW_nbr w hwW (mem_erase.mpr ⟨hxz, (G.mem_neighborFinset w x).mpr hxw.symm⟩)))
  have hTM_disj : Disjoint T M := Finset.disjoint_left.mpr fun x hxT hxM =>
    (mem_sdiff.mp hxT).2 (mem_union_right _ (mem_sdiff.mp hxM).1)
  have hTMz_card : (insert z (T ∪ M)).card = T.card + M.card + 1 := by
    have hz_not_TM : z ∉ T ∪ M := fun h => (mem_union.mp h).elim
      (fun hT => (mem_erase.mp (mem_sdiff.mp hT).1).1 rfl) (fun hM => hzSW (mem_sdiff.mp hM).1)
    rw [card_insert_of_notMem hz_not_TM, card_union_of_disjoint hTM_disj]
  have hW_hit_4 : ∀ U : Finset V, U ⊆ S_W → 4 ≤ U.card → ∀ w ∈ W, ∃ u ∈ U, G.Adj u w := fun U hUsub hU4 w hwW => by
    by_contra hno; push Not at hno
    have hsub : (G.neighborFinset w).erase z ⊆ S_W \ U := fun u hu =>
      mem_sdiff.mpr ⟨hW_nbr w hwW hu, fun huU => hno u huU ((G.mem_neighborFinset w u).mp (mem_erase.mp hu).2).symm⟩
    have hle := card_le_card hsub; rw [card_sdiff, inter_eq_left.mpr hUsub] at hle
    have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
    by_cases hz : z ∈ G.neighborFinset w
    · have := card_erase_of_mem hz; omega
    · rw [erase_eq_of_notMem hz] at hle; omega
  have hClose_star4 : ∀ U : Finset V, U ⊆ Nb1 → U.card = 4 →
      (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card + M.card + 6 ≤ Δ → (22 : ℝ) ≤ Ls G := by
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
    have h22 : 22 ≤ Fintype.card V - D.card - R.card := by omega
    exact (show (22 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h22).trans habs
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
        mem_inter.mpr ⟨mem_erase.mpr ⟨fun h => (mem_filter.mp hx).2 (h ▸ ((G.mem_neighborFinset x v).mp (mem_inter.mp hv).2).symm), (mem_inter.mp hv).1⟩, (mem_inter.mp hv).2⟩
      exact (hdeg x (mem_filter.mp hx).1).trans (card_le_card hsub)
  by_cases hall : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ Δ - 1
  · by_cases hNb12 : 12 ≤ Nb1.card
    · rcases hΔ89 with rfl | rfl
      · have hineq : T.card * Nat.choose 7 4 < 1 * Nat.choose Nb1.card 4 :=
          (Nat.mul_le_mul_right _ hT_le).trans_lt
            ((show 10 * Nat.choose 7 4 < 1 * Nat.choose 12 4 by decide).trans_le (Nat.mul_le_mul_left 1 (Nat.choose_le_choose 4 hNb12)))
        obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nb1 T hall hineq
        exact hClose_star4 U hUsub hUc (by omega)
      · have hineq : T.card * Nat.choose 8 4 < 2 * Nat.choose Nb1.card 4 :=
          (Nat.mul_le_mul_right _ hT_le).trans_lt
            ((show 12 * Nat.choose 8 4 < 2 * Nat.choose 12 4 by decide).trans_le (Nat.mul_le_mul_left 2 (Nat.choose_le_choose 4 hNb12)))
        obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nb1 T hall hineq
        exact hClose_star4 U hUsub hUc (by omega)
    · have hNb11 : Nb1.card = 11 := by omega
      rcases hΔ89 with rfl | rfl
      · by_cases hT9 : T.card ≤ 9
        · have hineq : T.card * Nat.choose 7 4 < 1 * Nat.choose Nb1.card 4 := by
            rw [hNb11]; exact (Nat.mul_le_mul_right _ hT9).trans_lt (by decide)
          obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nb1 T hall hineq
          exact hClose_star4 U hUsub hUc (by omega)
        · have hT10 : T.card = 10 := by omega
          have hdeg4 : ∀ x ∈ T, 4 ≤ (Nb1 ∩ G.neighborFinset x).card := fun x hx => by
            have h1 : (Nb1 \ G.neighborFinset x).card = Nb1.card - (Nb1 ∩ G.neighborFinset x).card := by rw [card_sdiff, inter_comm]
            have h2 := hall x hx; omega
          obtain ⟨u₁, hu₁A, hT1c, hdeg1⟩ := hGreedyStep Nb1 T 4 3 hdeg4 (by omega)
          let A1 := Nb1.erase u₁; let T1 := T.filter (fun x => ¬ G.Adj u₁ x)
          have hT1c' : T1.card ≤ 6 := by dsimp only [T1]; omega
          have hA1c : A1.card = 10 := by dsimp only [A1]; rw [card_erase_of_mem hu₁A]; omega
          have hstep2 : ∃ u₂ ∈ A1, (T1.filter (fun x => ¬ G.Adj u₂ x)).card ≤ 3 ∧
              ∀ x ∈ T1.filter (fun x => ¬ G.Adj u₂ x), (A1.erase u₂ \ G.neighborFinset x).card ≤ 5 := by
            by_cases hT1_3 : T1.card ≤ 3
            · obtain ⟨u₂, hu₂A1⟩ := card_pos.mp (by omega : 0 < A1.card)
              refine ⟨u₂, hu₂A1, (card_le_card (filter_subset _ _)).trans hT1_3, fun x hx => ?_⟩
              have hsub : A1 ∩ G.neighborFinset x ⊆ A1.erase u₂ ∩ G.neighborFinset x := fun v hv =>
                mem_inter.mpr ⟨mem_erase.mpr ⟨fun h => (mem_filter.mp hx).2 (h ▸ ((G.mem_neighborFinset x v).mp (mem_inter.mp hv).2).symm), (mem_inter.mp hv).1⟩, (mem_inter.mp hv).2⟩
              have h1 : (A1.erase u₂ \ G.neighborFinset x).card = (A1.erase u₂).card - (A1.erase u₂ ∩ G.neighborFinset x).card := by rw [card_sdiff, inter_comm]
              have h2 := (hdeg1 x (mem_filter.mp hx).1).trans (card_le_card hsub)
              have h3 : (A1.erase u₂).card = 9 := by rw [card_erase_of_mem hu₂A1]; omega
              omega
            · obtain ⟨u₂, hu₂A1, hT2c, hdeg2⟩ := hGreedyStep A1 T1 4 (T1.card - 4) hdeg1 (by rw [hA1c]; omega)
              refine ⟨u₂, hu₂A1, by omega, fun x hx => ?_⟩
              have h1 : (A1.erase u₂ \ G.neighborFinset x).card = (A1.erase u₂).card - (A1.erase u₂ ∩ G.neighborFinset x).card := by rw [card_sdiff, inter_comm]
              have h2 := hdeg2 x hx; have h3 : (A1.erase u₂).card = 9 := by rw [card_erase_of_mem hu₂A1]; omega
              omega
          obtain ⟨u₂, hu₂A1, hT2c, hmiss5⟩ := hstep2
          let A2 := A1.erase u₂; let T2 := T1.filter (fun x => ¬ G.Adj u₂ x)
          have hA2c : A2.card = 9 := by dsimp only [A2]; rw [card_erase_of_mem hu₂A1]; omega
          have hineq : T2.card * Nat.choose 5 2 < 1 * Nat.choose A2.card 2 := by
            rw [hA2c]; exact (Nat.mul_le_mul_right _ hT2c).trans_lt (by decide)
          obtain ⟨U0, hU0sub, hU0c, hRT2⟩ := exists_subset_undom_lt G A2 T2 hmiss5 hineq
          have hu₂not : u₂ ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
          have hu₁not : u₁ ∉ insert u₂ U0 := fun h => by
            rcases mem_insert.mp h with h12 | hu1U
            · exact (mem_erase.mp hu₂A1).1 h12.symm
            · exact (mem_erase.mp (mem_of_mem_erase (hU0sub hu1U))).1 rfl
          let U := insert u₁ (insert u₂ U0)
          have hRT_sub : T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x) ⊆ T2.filter (fun x => ∀ w ∈ U0, ¬ G.Adj w x) := fun x hx => by
            have hxT := (mem_filter.mp hx).1; have hno := (mem_filter.mp hx).2
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hxT, hno u₁ (mem_insert_self _ _)⟩,
              hno u₂ (mem_insert_of_mem (mem_insert_self _ _))⟩, fun w hw => hno w (mem_insert_of_mem (mem_insert_of_mem hw))⟩
          have hRT_0 : (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card < 1 := (card_le_card hRT_sub).trans_lt hRT2
          exact hClose_star4 U (insert_subset hu₁A (insert_subset (mem_of_mem_erase hu₂A1) (hU0sub.trans ((erase_subset _ _).trans (erase_subset _ _)))))
            (by dsimp only [U]; rw [card_insert_of_notMem hu₁not, card_insert_of_notMem hu₂not, hU0c]) (by omega)
      · have hdeg3 : ∀ x ∈ T, 3 ≤ (Nb1 ∩ G.neighborFinset x).card := fun x hx => by
          have h1 : (Nb1 \ G.neighborFinset x).card = Nb1.card - (Nb1 ∩ G.neighborFinset x).card := by rw [card_sdiff, inter_comm]
          have h2 := hall x hx; omega
        have hstep : ∀ (A Q : Finset V) (bound : ℕ), 1 ≤ A.card → (∀ x ∈ Q, 3 ≤ (A ∩ G.neighborFinset x).card) →
            (bound < Q.card → (Q.card - bound - 1) * A.card < Q.card * 3) →
            ∃ u ∈ A, (Q.filter (fun x => ¬ G.Adj u x)).card ≤ bound ∧
              ∀ x ∈ Q.filter (fun x => ¬ G.Adj u x), 3 ≤ (A.erase u ∩ G.neighborFinset x).card := by
          intro A Q bound hApos hd hcond
          by_cases hle : Q.card ≤ bound
          · obtain ⟨u, huA⟩ := card_pos.mp hApos
            refine ⟨u, huA, (card_le_card (filter_subset _ _)).trans hle, fun x hx => ?_⟩
            have hsub : A ∩ G.neighborFinset x ⊆ A.erase u ∩ G.neighborFinset x := fun v hv =>
              mem_inter.mpr ⟨mem_erase.mpr ⟨fun h => (mem_filter.mp hx).2 (h ▸ ((G.mem_neighborFinset x v).mp (mem_inter.mp hv).2).symm), (mem_inter.mp hv).1⟩, (mem_inter.mp hv).2⟩
            exact (hd x (mem_filter.mp hx).1).trans (card_le_card hsub)
          · obtain ⟨u, huA, hQc, hd'⟩ := hGreedyStep A Q 3 (Q.card - bound - 1) hd (hcond (by omega))
            exact ⟨u, huA, by omega, hd'⟩
        have hT12 : T.card ≤ 12 := hT_le
        obtain ⟨u₁, hu₁, hT1c, hd1⟩ := hstep Nb1 T 8 (by omega) hdeg3 (fun _ => by rw [hNb11]; omega)
        let A1 := Nb1.erase u₁; let T1 := T.filter (fun x => ¬ G.Adj u₁ x)
        have hT1c' : T1.card ≤ 8 := hT1c
        have hA1c : A1.card = 10 := by dsimp only [A1]; rw [card_erase_of_mem hu₁]; omega
        obtain ⟨u₂, hu₂, hT2c, hd2⟩ := hstep A1 T1 5 (by omega) hd1 (fun _ => by rw [hA1c]; omega)
        let A2 := A1.erase u₂; let T2 := T1.filter (fun x => ¬ G.Adj u₂ x)
        have hT2c' : T2.card ≤ 5 := hT2c
        have hA2c : A2.card = 9 := by dsimp only [A2]; rw [card_erase_of_mem hu₂]; omega
        obtain ⟨u₃, hu₃, hT3c, hd3⟩ := hstep A2 T2 3 (by omega) hd2 (fun _ => by rw [hA2c]; omega)
        let A3 := A2.erase u₃; let T3 := T2.filter (fun x => ¬ G.Adj u₃ x)
        have hT3c' : T3.card ≤ 3 := hT3c
        have hA3c : A3.card = 8 := by dsimp only [A3]; rw [card_erase_of_mem hu₃]; omega
        obtain ⟨u₄, hu₄, hT4c, _⟩ := hstep A3 T3 1 (by omega) hd3 (fun _ => by rw [hA3c]; omega)
        let U : Finset V := {u₁, u₂, u₃, u₄}
        have hu12 : u₁ ≠ u₂ := (mem_erase.mp hu₂).1.symm
        have hu13 : u₁ ≠ u₃ := (mem_erase.mp (mem_of_mem_erase hu₃)).1.symm
        have hu14 : u₁ ≠ u₄ := (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hu₄))).1.symm
        have hu23 : u₂ ≠ u₃ := (mem_erase.mp hu₃).1.symm
        have hu24 : u₂ ≠ u₄ := (mem_erase.mp (mem_of_mem_erase hu₄)).1.symm
        have hu34 : u₃ ≠ u₄ := (mem_erase.mp hu₄).1.symm
        have hUc : U.card = 4 := by
          dsimp only [U]
          rw [card_insert_of_notMem (by simp [hu12, hu13, hu14]),
              card_insert_of_notMem (by simp [hu23, hu24]),
              card_insert_of_notMem (by simp [hu34]), card_singleton]
        have hUsub : U ⊆ Nb1 := insert_subset hu₁ (insert_subset (mem_of_mem_erase hu₂)
          (insert_subset (mem_of_mem_erase (mem_of_mem_erase hu₃))
            (singleton_subset_iff.mpr (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hu₄))))))
        have hRT_sub : T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x) ⊆ T3.filter (fun x => ¬ G.Adj u₄ x) := fun x hx => by
          have hxT := (mem_filter.mp hx).1; have hno := (mem_filter.mp hx).2
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hxT, hno u₁ (mem_insert_self _ _)⟩,
            hno u₂ (mem_insert_of_mem (mem_insert_self _ _))⟩,
            hno u₃ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))⟩,
            hno u₄ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))⟩
        have hRT_le1 : (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card ≤ 1 := (card_le_card hRT_sub).trans hT4c
        exact hClose_star4 U hUsub hUc (by omega)
  · push Not at hall
    have hCov_ge : ∀ x ∈ T, 11 + (Nb1 \ G.neighborFinset x).card + 1 ≤
        (insert x (G.neighborFinset x ∩ insert z (T ∪ M))).card + Nb1.card := fun x hxT => by
      have hxz : x ≠ z := (mem_erase.mp (mem_sdiff.mp hxT).1).1
      have hsub : G.neighborFinset x ⊆ (Nb1 ∩ G.neighborFinset x) ∪ (G.neighborFinset x ∩ insert z (T ∪ M)) := fun w hw => by
        have hxw := (G.mem_neighborFinset x w).mp hw
        by_cases hwNb : w ∈ Nb1
        · exact mem_union_left _ (mem_inter.mpr ⟨hwNb, hw⟩)
        · refine mem_union_right _ (mem_inter.mpr ⟨hw, ?_⟩)
          by_cases hwz : w = z
          · rw [hwz]; exact mem_insert_self _ _
          · refine mem_insert_of_mem ?_
            by_cases hwSW : w ∈ S_W
            · exact mem_union_right _ (mem_sdiff.mpr ⟨hwSW, hwNb⟩)
            · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwz, mem_univ w⟩, fun h => (mem_union.mp h).elim (fun hW => hT_no_W x hxT w hW hxw) hwSW⟩)
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      have h2 : (Nb1 \ G.neighborFinset x).card = Nb1.card - (Nb1 ∩ G.neighborFinset x).card := by rw [card_sdiff, inter_comm]
      have h3 : (Nb1 ∩ G.neighborFinset x).card ≤ Nb1.card := card_le_card inter_subset_left
      have h4 : 11 ≤ (G.neighborFinset x).card := by rw [G.card_neighborFinset_eq_degree]; exact hrest x hxz
      have h5 : (insert x (G.neighborFinset x ∩ insert z (T ∪ M))).card = (G.neighborFinset x ∩ insert z (T ∪ M)).card + 1 :=
        card_insert_of_notMem fun h => G.loopless.irrefl x ((G.mem_neighborFinset x x).mp (mem_inter.mp h).1)
      omega
    have hClose_D5 : ∀ x₀ ∈ T, ∀ u₀ ∈ Nb1, G.Adj x₀ u₀ →
        ∀ U : Finset V, U ⊆ Nb1 → u₀ ∈ U → U.card = 3 → (∀ w ∈ W, ∃ u ∈ U, G.Adj u w) →
        (∃ extra : Finset V, extra ⊆ insert z (T ∪ M) \ insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M)) ∧
          (∀ v ∈ extra, ∃ u ∈ U, G.Adj u v) ∧
          (insert z (T ∪ M)).card - (insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))).card - extra.card ≤ Δ - 5) →
        (22 : ℝ) ≤ Ls G := by
      intro x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ U hUsub hu₀U hU3 hUdomW ⟨extra, hexSub, hexDom, hrem⟩
      let D := insert x₀ (insert b₁ U)
      have hD_card : D.card ≤ 5 := by dsimp only [D]; have h1 := card_insert_le x₀ (insert b₁ U); have h2 := card_insert_le b₁ U; omega
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_of_adj G (insert b₁ U)
          (connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw))
          x₀ u₀ (mem_insert_of_mem hu₀U) hx₀u₀.symm
      let Cov := insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))
      have hCov_sub : Cov ⊆ insert z (T ∪ M) := insert_subset (mem_insert_of_mem (mem_union_left _ hx₀T)) inter_subset_right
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
                · exact absurd ((G.mem_neighborFinset b₁ v).mp hvNb) (hvno b₁ (mem_insert_of_mem (mem_insert_self _ _)))
                · exact mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hvNb⟩)
              · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩, fun h => (mem_union.mp h).elim hvW hvSW⟩)
        · rcases mem_insert.mp hvCov with hvx | hvN
          · exact hvnotD (hvx ▸ mem_insert_self _ _)
          · exact hvno x₀ (mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp hvN).1)
        · obtain ⟨u, huU, huv⟩ := hexDom v hvEx; exact hvno u (mem_insert_of_mem (mem_insert_of_mem huU)) huv
      have hR_le : R.card ≤ Δ - 5 := by
        have h1 := card_le_card hR_sub
        rw [card_sdiff, inter_eq_left.mpr hexSub, card_sdiff, inter_eq_left.mpr hCov_sub] at h1
        dsimp only [Cov] at h1; omega
      have habs := cds_absorption G hConn D ⟨x₀, mem_insert_self _ _⟩ hD_conn
      have h22 : 22 ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (22 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h22).trans habs
    have hBadPairs_le : ∀ u₀ ∈ Nb1, ∀ (B : Finset V), B ⊆ W.filter (fun w => ¬ G.Adj u₀ w) →
        (((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w)).card ≤ B.card := by
      intro u₀ hu₀Nb1 B hBsub
      have hmissB : ∀ w ∈ B, ((Nb1.erase u₀) \ G.neighborFinset w).card ≤ 2 := fun w hw => by
        have hwW : w ∈ W := (mem_filter.mp (hBsub hw)).1
        have hwu : ¬ G.Adj u₀ w := (mem_filter.mp (hBsub hw)).2
        have hsub : (G.neighborFinset w).erase z ⊆ (G.neighborFinset w ∩ Nb1.erase u₀) ∪ M := fun y hy => by
          have hySW : y ∈ S_W := hW_nbr w hwW hy; have hyN : y ∈ G.neighborFinset w := (mem_erase.mp hy).2
          by_cases hyNb : y ∈ Nb1
          · exact mem_union_left _ (mem_inter.mpr ⟨hyN, mem_erase.mpr ⟨fun h => hwu (h ▸ (G.mem_neighborFinset w y).mp hyN).symm, hyNb⟩⟩)
          · exact mem_union_right _ (mem_sdiff.mpr ⟨hySW, hyNb⟩)
        have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
        have h1 := (card_le_card hsub).trans (card_union_le _ _)
        have h2 : (Nb1.erase u₀ \ G.neighborFinset w).card = (Nb1.erase u₀).card - (G.neighborFinset w ∩ Nb1.erase u₀).card := by rw [card_sdiff]
        have her : (Nb1.erase u₀).card = Nb1.card - 1 := card_erase_of_mem hu₀Nb1
        rw [h2, her]
        by_cases hz : z ∈ G.neighborFinset w
        · have := card_erase_of_mem hz; omega
        · rw [erase_eq_of_notMem hz] at h1; omega
      have hsub : ((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w) ⊆
          B.biUnion (fun w => ((Nb1.erase u₀) \ G.neighborFinset w).powersetCard 2) := fun U0 hU0 => by
        obtain ⟨hU0Pu, w, hwB, hwNo⟩ := mem_filter.mp hU0; obtain ⟨hU0sub, hU0c⟩ := mem_powersetCard.mp hU0Pu
        exact mem_biUnion.mpr ⟨w, hwB, mem_powersetCard.mpr ⟨fun u hu => mem_sdiff.mpr ⟨hU0sub hu,
          fun hwu => hwNo u hu ((G.mem_neighborFinset w u).mp hwu).symm⟩, hU0c⟩⟩
      calc (((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w)).card
          ≤ (B.biUnion (fun w => ((Nb1.erase u₀) \ G.neighborFinset w).powersetCard 2)).card := card_le_card hsub
        _ ≤ ∑ w ∈ B, (((Nb1.erase u₀) \ G.neighborFinset w).powersetCard 2).card := card_biUnion_le
        _ = ∑ w ∈ B, Nat.choose ((Nb1.erase u₀) \ G.neighborFinset w).card 2 := sum_congr rfl fun w _ => card_powersetCard 2 _
        _ ≤ ∑ _w ∈ B, Nat.choose 2 2 := sum_le_sum fun w hw => Nat.choose_le_choose 2 (hmissB w hw)
        _ = B.card := by simp
    by_cases hge_hi : ∃ x₀ ∈ T, Δ + 1 ≤ (Nb1 \ G.neighborFinset x₀).card
    · obtain ⟨x₀, hx₀T, hx₀_m⟩ := hge_hi
      by_cases hx₀_pos : 0 < (Nb1 ∩ G.neighborFinset x₀).card
      · obtain ⟨u₀, hu₀⟩ := card_pos.mp hx₀_pos
        have hu₀Nb1 : u₀ ∈ Nb1 := (mem_inter.mp hu₀).1
        have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (mem_inter.mp hu₀).2
        let B := W.filter (fun w => ¬ G.Adj u₀ w)
        have hB_le17 : B.card ≤ 17 := by
          have h1 : B.card ≤ W.card := card_le_card (filter_subset _ _)
          have hTpos : 1 ≤ T.card := card_pos.mpr ⟨x₀, hx₀T⟩; omega
        have hPu_ge45 : 45 ≤ ((Nb1.erase u₀).powersetCard 2).card := by
          rw [card_powersetCard, card_erase_of_mem hu₀Nb1]
          have : Nat.choose 10 2 ≤ Nat.choose (Nb1.card - 1) 2 := Nat.choose_le_choose 2 (by omega)
          have h45 : Nat.choose 10 2 = 45 := by decide
          omega
        have hbad := hBadPairs_le u₀ hu₀Nb1 B (Subset.refl _)
        obtain ⟨U0, hU0_sd⟩ := card_pos.mp (show 0 < (((Nb1.erase u₀).powersetCard 2) \
            (((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w))).card by
          rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _)]; omega)
        have hU0Pu := (mem_sdiff.mp hU0_sd).1
        have hU0ok : ∀ w ∈ B, ∃ u ∈ U0, G.Adj u w := by by_contra hno; push Not at hno; exact (mem_sdiff.mp hU0_sd).2 (mem_filter.mpr ⟨hU0Pu, hno⟩)
        obtain ⟨hU0sub, hU0c⟩ := mem_powersetCard.mp hU0Pu
        have hu₀_not : u₀ ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
        refine hClose_D5 x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ (insert u₀ U0) (insert_subset hu₀Nb1 (hU0sub.trans (erase_subset _ _)))
          (mem_insert_self _ _) (by rw [card_insert_of_notMem hu₀_not, hU0c]) (fun w hwW => ?_)
          ⟨∅, empty_subset _, fun _ h => absurd h (notMem_empty _), ?_⟩
        · by_cases hwu : G.Adj u₀ w
          · exact ⟨u₀, mem_insert_self _ _, hwu⟩
          · obtain ⟨u, hu, huv⟩ := hU0ok w (mem_filter.mpr ⟨hwW, hwu⟩); exact ⟨u, mem_insert_of_mem hu, huv⟩
        · have := hCov_ge x₀ hx₀T; rw [card_empty, Nat.sub_zero]; omega
      · have hx₀_zero : ∀ u ∈ Nb1, ¬ G.Adj x₀ u := fun u hu hxu =>
          hx₀_pos (card_pos.mpr ⟨u, mem_inter.mpr ⟨hu, (G.mem_neighborFinset x₀ u).mpr hxu⟩⟩)
        rcases hΔ89 with rfl | rfl
        · have h22 := delZ_case2b_branchI G hConn z (s := 11) (Δ := 8) (a := 3)
            hrest hn W S_W hdisj hzW hzSW hW_nbr hW_lb (by omega) (by omega) b₁ hb₁W hb₁_notz
            hNb1_sub hNb1_card (by omega) (by change M.card ≤ 2; omega) x₀ hx₀T hx₀_zero (by omega)
          norm_num at h22; exact h22
        · exact delZ_case2b_branchI_11_9_3 G hConn z hrest hn W S_W hdisj hzW hzSW hW_nbr (by omega) hSW_eq
            b₁ hb₁W hb₁_notz hNb1_sub hNb1_card x₀ hx₀T hx₀_zero
    · push Not at hge_hi
      obtain ⟨x₀, hx₀T, hx₀_m⟩ := hall
      have hx₀_pos : 0 < (Nb1 ∩ G.neighborFinset x₀).card := by
        have h1 : (Nb1 \ G.neighborFinset x₀).card = Nb1.card - (Nb1 ∩ G.neighborFinset x₀).card := by rw [card_sdiff, inter_comm]
        have h2 := hge_hi x₀ hx₀T; omega
      obtain ⟨u₀, hu₀⟩ := card_pos.mp hx₀_pos
      have hu₀Nb1 : u₀ ∈ Nb1 := (mem_inter.mp hu₀).1
      have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (mem_inter.mp hu₀).2
      let B := W.filter (fun w => ¬ G.Adj u₀ w)
      have hPu_ge45 : 45 ≤ ((Nb1.erase u₀).powersetCard 2).card := by
        rw [card_powersetCard, card_erase_of_mem hu₀Nb1]
        have : Nat.choose 10 2 ≤ Nat.choose (Nb1.card - 1) 2 := Nat.choose_le_choose 2 (by omega)
        have h45 : Nat.choose 10 2 = 45 := by decide
        omega
      let Cov := insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))
      have hCov_sub : Cov ⊆ insert z (T ∪ M) := insert_subset (mem_insert_of_mem (mem_union_left _ hx₀T)) inter_subset_right
      have hRem_le : (insert z (T ∪ M) \ Cov).card ≤ Δ - 4 := by
        have := hCov_ge x₀ hx₀T; rw [card_sdiff, inter_eq_left.mpr hCov_sub]; dsimp only [Cov]; omega
      by_cases hRem_ok : (insert z (T ∪ M) \ Cov).card ≤ Δ - 5
      · have hB_le17 : B.card ≤ 17 := by
          have h1 : B.card ≤ W.card := card_le_card (filter_subset _ _)
          have hTpos : 1 ≤ T.card := card_pos.mpr ⟨x₀, hx₀T⟩; omega
        have hbad := hBadPairs_le u₀ hu₀Nb1 B (Subset.refl _)
        obtain ⟨U0, hU0_sd⟩ := card_pos.mp (show 0 < (((Nb1.erase u₀).powersetCard 2) \
            (((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w))).card by
          rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _)]; omega)
        have hU0Pu := (mem_sdiff.mp hU0_sd).1
        have hU0ok : ∀ w ∈ B, ∃ u ∈ U0, G.Adj u w := by by_contra hno; push Not at hno; exact (mem_sdiff.mp hU0_sd).2 (mem_filter.mpr ⟨hU0Pu, hno⟩)
        obtain ⟨hU0sub, hU0c⟩ := mem_powersetCard.mp hU0Pu
        have hu₀_not : u₀ ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
        refine hClose_D5 x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ (insert u₀ U0) (insert_subset hu₀Nb1 (hU0sub.trans (erase_subset _ _)))
          (mem_insert_self _ _) (by rw [card_insert_of_notMem hu₀_not, hU0c]) (fun w hwW => ?_)
          ⟨∅, empty_subset _, fun _ h => absurd h (notMem_empty _), ?_⟩
        · by_cases hwu : G.Adj u₀ w
          · exact ⟨u₀, mem_insert_self _ _, hwu⟩
          · obtain ⟨u, hu, huv⟩ := hU0ok w (mem_filter.mpr ⟨hwW, hwu⟩); exact ⟨u, mem_insert_of_mem hu, huv⟩
        · rw [card_sdiff, inter_eq_left.mpr hCov_sub] at hRem_ok; dsimp only [Cov] at hRem_ok; rw [card_empty, Nat.sub_zero]; omega
      · have hRem_eq : (insert z (T ∪ M) \ Cov).card = Δ - 4 := by omega
        have hTeq : T.card = 2 * Δ - 6 := by
          have := hCov_ge x₀ hx₀T; rw [card_sdiff, inter_eq_left.mpr hCov_sub] at hRem_eq; dsimp only [Cov] at hRem_eq; omega
        have hB_le : B.card ≤ 13 - Δ := by
          have hb1_notB : b₁ ∉ B := fun h => (mem_filter.mp h).2 ((G.mem_neighborFinset b₁ u₀).mp hu₀Nb1).symm
          have hsub : B ⊆ W.erase b₁ := fun w hw => mem_erase.mpr ⟨fun h => hb1_notB (h ▸ hw), (mem_filter.mp hw).1⟩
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
        have hy_miss : ((Nb1.erase u₀) \ G.neighborFinset y).card ≤ Δ :=
          (card_le_card (sdiff_subset_sdiff (erase_subset _ _) (Subset.refl _))).trans (by have := hge_hi y hyT; omega)
        let BadW := ((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w)
        let BadY := ((Nb1.erase u₀) \ G.neighborFinset y).powersetCard 2
        have hBadW_le : BadW.card ≤ 13 - Δ := (hBadPairs_le u₀ hu₀Nb1 B (Subset.refl _)).trans hB_le
        have hBad_lt45 : BadW.card + BadY.card < 45 := by
          have hY : BadY.card ≤ Nat.choose Δ 2 := by rw [card_powersetCard]; exact Nat.choose_le_choose 2 hy_miss
          rcases hΔ89 with rfl | rfl
          · have h28 : Nat.choose 8 2 = 28 := by decide
            omega
          · have h36 : Nat.choose 9 2 = 36 := by decide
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
        refine hClose_D5 x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ (insert u₀ U0) (insert_subset hu₀Nb1 (hU0sub.trans (erase_subset _ _)))
          (mem_insert_self _ _) (by rw [card_insert_of_notMem hu₀_not, hU0c]) (fun w hwW => ?_)
          ⟨{y}, singleton_subset_iff.mpr hyRem, fun v hv => by
            rw [mem_singleton.mp hv]; obtain ⟨u, hu, huy⟩ := hU0_hit_y; exact ⟨u, mem_insert_of_mem hu, huy⟩, ?_⟩
        · by_cases hwu : G.Adj u₀ w
          · exact ⟨u₀, mem_insert_self _ _, hwu⟩
          · by_contra hno; push Not at hno
            exact hU0_notBadW (mem_filter.mpr ⟨hU0Pu, w, mem_filter.mpr ⟨hwW, hwu⟩, fun u hu => hno u (mem_insert_of_mem hu)⟩)
        · rw [card_sdiff, inter_eq_left.mpr hCov_sub] at hRem_eq; dsimp only [Cov] at hRem_eq; rw [card_singleton]; omega

end WOWII190
