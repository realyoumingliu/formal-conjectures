import WOWII190.DelZ_Split_Cert
import WOWII190.DelZ_Absorption
import WOWII190.DelZ_ShortestPath_Case2b

/-!
# `DelZ_Absorption_Split.lean` — unconditional (`h2Δ`-free) Hoa absorption (0 sorry)

Verbatim transplant of `DelZ_Absorption.delZ_hoa_e_cancellation` (lines 24-599 of that file)
with the **dead parameter `h2Δ : 2 * Δ ≤ s + 3` removed** (it is never used in the proof body;
verified by grep — it occurs only in the signature, and downstream it is re-derived from
`two_mul_dCapDelZ_le`).

`s ∈ [13, 18]` split certificates (`split13to18_cert1` / `split13to18_cert2`) live in
`WOWII190.DelZ_Split_Cert`.

Stage 1 (this revision): verbatim copy, `h2Δ`-free, `hF2_I` / `hF2_II` still taken as hypotheses.
Stage 2 will replace `hF2_I` / `hF2_II` by the compressed `split13to18_cert1` / `cert2`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Opaque wrapper for the `s ∈ [13,18]` Branch-1 split certificate.
Being a `def`, `omega` sees only the atom `SplitCert1 s Δ A` and never tries to
linearise the `Nat.choose` terms inside. -/
def SplitCert1 (s Δ A : ℕ) : Prop :=
  1 ≤ A → ∃ q : ℕ, 1 ≤ q ∧ q ≤ A + 1 ∧
    (q ≤ A → (s + Δ - A - 1) * Nat.choose (A - 1) (q - 1) <
      Nat.choose (s - 1) (q - 1)) ∧
    ∃ u : ℕ, A + 1 ≤ u ∧ u ≤ Δ - A - 1 ∧
      (2 * Δ - 3 - A) * Nat.choose (Δ + q - 3) u <
        (Δ - u - A) * Nat.choose s u

/-- Opaque wrapper for the `s ∈ [13,18]` Branch-2 split certificate. -/
def SplitCert2 (s Δ A : ℕ) : Prop :=
  (∃ u : ℕ, A + 1 ≤ u ∧ u ≤ Δ - A - 1 ∧
      (2 * Δ - 3 - A) * Nat.choose (Δ - 1) u <
        (Δ - u - A) * Nat.choose (s - 1) u) ∨
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ Δ - A - 2 ∧
      (2 * Δ - 3 - A) * Nat.choose (Δ - 1) u <
        (Δ - u - A - 1) * Nat.choose (s - 1) u


/-! ## Sharpened `delZ` Hoa Absorption & Complete `s ≥ 19` 1-Tough Closure (`DelZ_Absorption.lean`, 0 sorry)
Proves:
1. `delZ_hoa_e_cancellation`: For `2 * Δ ≤ s + 3`, `4 ≤ Δ`, given `(W, S_W)` avoiding `z` with
   `∀ w ∈ W, (N_G(w)).erase z ⊆ S_W`, `s + 3 ≤ W.card + Δ`, `2 * S_W.card + 4 ≤ 2 * s + Δ`,
   and the `F2` (`F1` in Branch I, `F1 ∨ z-in-D` in Branch II) binomial condition at
   `a = S_W.card - (s - 1)`, we get `2s ≤ Ls G`.
2. `delZ_f1_binom_ge_55`: Pure algebraic `u = a + 1` certificate for ALL `s ≥ 55`, `3 * Δ ≤ s + 12`.
3. `delZ_f2_19to54`: Decidable `F2` certificate for ALL `19 ≤ s ≤ 54`, `4 ≤ Δ ≤ dCapDelZ s`.
4. `delZ_close_ge19_of_oneTough`: For ALL `s ≥ 19`, connected `G` with `∀ v ≠ z, s ≤ G.degree v`,
   `G.degree z < s`, `2s + 1 ≤ n`, `IsOneTough (G - z)`, and `Ls G < 2s`, `G` is traceable!
-/

/-- **Core `F2` Absorption Theorem for `δ(G) < s` (`Δ + a + 1 ≤ s`, `Δ + 2 ≤ s`, 0 sorry!)**:
Directly yields `(2 * s : ℝ) ≤ Ls G` from any valid `(W, S_W)` pair avoiding `z`. -/
theorem delZ_hoa_e_cancellation_split (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ : ℕ} (hs : 6 ≤ s) (hΔ : 4 ≤ Δ)
    (hΔ2 : Δ + 2 ≤ s)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hn : Fintype.card V = 2 * s + Δ)
    (W S_W : Finset V) (hWne : W.Nonempty) (hdisj : Disjoint W S_W)
    (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_card : s + 3 ≤ W.card + Δ)
    (hSW_hi : 2 * S_W.card + 4 ≤ 2 * s + Δ)
    (hΔa : Δ + (S_W.card - (s - 1)) ≤ s)
    (hCert1 : (∃ b₁ ∈ W, ¬ G.Adj b₁ z) → SplitCert1 s Δ (S_W.card - (s - 1)))
    (hCert2 : SplitCert2 s Δ (S_W.card - (s - 1))) :
    (2 * s : ℝ) ≤ Ls G := by
  have hSW_lo : s - 1 ≤ S_W.card := by
    obtain ⟨w₀, hw₀⟩ := hWne
    have h1 := Finset.card_le_card (hW_nbr w₀ hw₀)
    have h2 := hrest w₀ (fun h => hzW (h ▸ hw₀))
    rw [← G.card_neighborFinset_eq_degree] at h2
    by_cases hz : z ∈ G.neighborFinset w₀
    · have := Finset.card_erase_of_mem hz; omega
    · rw [Finset.erase_eq_of_notMem hz] at h1; omega
  set a := S_W.card - (s - 1)
  have hSW_eq : S_W.card = s - 1 + a := by omega
  have h2a_le : 2 * a + 2 ≤ Δ := by omega
  let T := (Finset.univ.erase z) \ (W ∪ S_W)
  have hz_not_WSW : z ∉ W ∪ S_W := fun h => (Finset.mem_union.mp h).elim hzW hzSW
  have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx =>
    Finset.mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), Finset.mem_univ x⟩
  have hT_card : T.card = 2 * s + Δ - 1 - W.card - S_W.card := by
    dsimp [T]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hWSW_sub,
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
        Finset.card_union_of_disjoint hdisj]; omega
  have hT_le : T.card ≤ 2 * Δ - 3 - a := by omega
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := by
    intro x hxT w hwW hxw
    have hxz : x ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxT).1).1
    have hxSW : x ∈ S_W := hW_nbr w hwW (Finset.mem_erase.mpr ⟨hxz, (G.mem_neighborFinset w x).mpr hxw.symm⟩)
    exact (Finset.mem_sdiff.mp hxT).2 (Finset.mem_union_right _ hxSW)
  have hW_hit_U : ∀ U : Finset V, U ⊆ S_W → a + 1 ≤ U.card → ∀ w ∈ W, ∃ u ∈ U, G.Adj u w := by
    intro U hUsub hUcard w hwW
    by_contra hno; push Not at hno
    have hsub : (G.neighborFinset w).erase z ⊆ S_W \ U := fun u hu =>
      Finset.mem_sdiff.mpr ⟨hW_nbr w hwW hu, fun huU =>
        hno u huU ((G.mem_neighborFinset w u).mp (Finset.mem_erase.mp hu).2).symm⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUsub] at hle
    have hdw := hrest w (fun h => hzW (h ▸ hwW))
    rw [← G.card_neighborFinset_eq_degree] at hdw
    have her : s - 1 ≤ ((G.neighborFinset w).erase z).card := by
      by_cases hz : z ∈ G.neighborFinset w
      · have := Finset.card_erase_of_mem hz; omega
      · rw [Finset.erase_eq_of_notMem hz]; omega
    omega
  have hPigeon : ∀ (B Nb1 : Finset V) (u dmax bnd c : ℕ),
      (∀ x ∈ B, (Nb1 \ G.neighborFinset x).card ≤ dmax) →
      c * Nat.choose dmax u < bnd * Nat.choose Nb1.card u →
      (hBcard : B.card ≤ c) →
      ∃ U ∈ Nb1.powersetCard u, (B.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card < bnd := by
    intro B Nb1 u dmax bnd c hmiss hineq hBcard
    let Pu := Nb1.powersetCard u
    let RT (U : Finset V) := B.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)
    have hsum_eq : ∑ U ∈ Pu, (RT U).card =
        ∑ x ∈ B, ((Nb1 \ G.neighborFinset x).powersetCard u).card := by
      have h1 : ∀ U ∈ Pu, (RT U).card = ∑ x ∈ B, if U ⊆ Nb1 \ G.neighborFinset x then 1 else 0 := by
        intro U hU
        have hUsub := (Finset.mem_powersetCard.mp hU).1
        rw [Finset.card_filter]; refine Finset.sum_congr rfl fun x _ => ?_
        have hiff : (∀ w ∈ U, ¬ G.Adj w x) ↔ U ⊆ Nb1 \ G.neighborFinset x :=
          ⟨fun h w hw => Finset.mem_sdiff.mpr ⟨hUsub hw, fun hwx => h w hw ((G.mem_neighborFinset x w).mp hwx).symm⟩,
           fun h w hw hwx => (Finset.mem_sdiff.mp (h hw)).2 ((G.mem_neighborFinset x w).mpr hwx.symm)⟩
        simp [hiff]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h2 : (Nb1 \ G.neighborFinset x).powersetCard u =
          Pu.filter (fun U => U ⊆ Nb1 \ G.neighborFinset x) := by
        ext U; simp only [Pu, Finset.mem_powersetCard, Finset.mem_filter]
        exact ⟨fun ⟨hs, hc⟩ => ⟨⟨hs.trans Finset.sdiff_subset, hc⟩, hs⟩, fun ⟨⟨_, hc⟩, hs⟩ => ⟨hs, hc⟩⟩
      rw [h2, Finset.card_filter]
    have hsum_lt : ∑ U ∈ Pu, (RT U).card < bnd * Pu.card := by
      rw [hsum_eq, Finset.card_powersetCard]
      have hle1 : ∑ x ∈ B, ((Nb1 \ G.neighborFinset x).powersetCard u).card ≤
          B.card * Nat.choose dmax u := by
        calc ∑ x ∈ B, ((Nb1 \ G.neighborFinset x).powersetCard u).card
            = ∑ x ∈ B, Nat.choose (Nb1 \ G.neighborFinset x).card u :=
              Finset.sum_congr rfl fun x _ => Finset.card_powersetCard u _
          _ ≤ ∑ _x ∈ B, Nat.choose dmax u :=
              Finset.sum_le_sum fun x hx => Nat.choose_le_choose u (hmiss x hx)
          _ = B.card * Nat.choose dmax u := by simp
      have hle2 : B.card * Nat.choose dmax u ≤ c * Nat.choose dmax u :=
        Nat.mul_le_mul_right _ hBcard
      exact lt_of_le_of_lt (hle1.trans hle2) hineq
    by_contra hall; push Not at hall
    have hge : bnd * Pu.card ≤ ∑ U ∈ Pu, (RT U).card := by
      calc bnd * Pu.card = ∑ _U ∈ Pu, bnd := by simp [mul_comm]
        _ ≤ ∑ U ∈ Pu, (RT U).card := Finset.sum_le_sum hall
    omega
  by_cases hBranchI : ∃ b₁ ∈ W, ¬ G.Adj b₁ z
  · -- Branch I: ∃ b₁ ∈ W \ N_G(z) ⇒ |Nb1| ≥ s, |M| ≤ a - 1, a ≥ 1
    obtain ⟨b₁, hb₁W, hb₁_notz⟩ := hBranchI
    let Nb1 := G.neighborFinset b₁
    have hNb1_sub : Nb1 ⊆ S_W := by
      intro u hu
      have huz : u ≠ z := fun h => hb₁_notz (h ▸ (G.mem_neighborFinset b₁ u).mp hu)
      exact hW_nbr b₁ hb₁W (Finset.mem_erase.mpr ⟨huz, hu⟩)
    have hNb1_card : s ≤ Nb1.card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest b₁ (fun h => hzW (h ▸ hb₁W))
    have ha1 : 1 ≤ a := by have := Finset.card_le_card hNb1_sub; omega
    have hCert1' := hCert1 ⟨b₁, hb₁W, hb₁_notz⟩
    simp only [SplitCert1] at hCert1'
    obtain ⟨q, hq1, hq2, hqineq, u, hulo, huhi, huineq⟩ := hCert1' ha1
    clear hCert1 hCert1' hCert2
    let M := S_W \ Nb1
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
    by_cases hCase2 : ∃ x₀ ∈ T, Δ + q - 2 ≤ (Nb1 \ G.neighborFinset x₀).card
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
      have hx₀_cov_card : s + (Δ + q - 2) ≤ (G.neighborFinset x₀ ∩ insert z (T ∪ M)).card + Nb1.card := by
        have hle := (Finset.card_le_card hsub_x₀).trans (Finset.card_union_le _ _)
        have hdiff : (Nb1 \ G.neighborFinset x₀).card = Nb1.card - (Nb1 ∩ G.neighborFinset x₀).card := by
          rw [Finset.card_sdiff, Finset.inter_comm]
        have hle_Nb1 : (Nb1 ∩ G.neighborFinset x₀).card ≤ Nb1.card := Finset.card_le_card Finset.inter_subset_left
        omega
      have hx₀_not_in_N : x₀ ∉ G.neighborFinset x₀ ∩ insert z (T ∪ M) := fun h =>
        G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp (Finset.mem_inter.mp h).1)
      by_cases hx₀_Nb1_pos : 0 < (Nb1 ∩ G.neighborFinset x₀).card
      swap
      · have hx₀_noNb1 : ∀ u ∈ G.neighborFinset b₁, ¬ G.Adj x₀ u := fun u hu hxu =>
          hx₀_Nb1_pos (Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨hu, (G.mem_neighborFinset x₀ u).mpr hxu⟩⟩)
        exact delZ_case2b_branchI G hConn z hrest hn W S_W hdisj hzW hzSW hW_nbr hW_card
          hSW_eq h2a_le b₁ hb₁W hb₁_notz hNb1_sub hNb1_card ha1
          (by change M.card ≤ a - 1; rw [hM_card, hSW_eq]; omega)
          x₀ hx₀T hx₀_noNb1 hΔa
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hx₀_Nb1_pos
      have hu₀Nb1 : u₀ ∈ Nb1 := (Finset.mem_inter.mp hu₀).1
      have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (Finset.mem_inter.mp hu₀).2
      have ha_le_er : a ≤ (Nb1.erase u₀).card := by rw [Finset.card_erase_of_mem hu₀Nb1]; omega
      have hexU0 : ∃ U0 : Finset V, U0 ⊆ Nb1.erase u₀ ∧ U0.card ≤ q - 1 ∧
          (∀ w ∈ W, ∃ u ∈ insert u₀ U0, G.Adj u w) := by
        by_cases hqa : q ≤ a
        · have hBcard : (W.filter (fun w => ¬ G.Adj u₀ w)).card ≤ s + Δ - a - 1 := by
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
          have hineq_q : (s + Δ - a - 1) * Nat.choose (a - 1) (q - 1) <
              1 * Nat.choose (Nb1.erase u₀).card (q - 1) := by
            rw [one_mul]; exact lt_of_lt_of_le (hqineq hqa) hch_er
          obtain ⟨U0, hU0Pu, hRT0⟩ :=
            hPigeon (W.filter (fun w => ¬ G.Adj u₀ w)) (Nb1.erase u₀) (q - 1) (a - 1) 1
              (s + Δ - a - 1) hmissB hineq_q hBcard
          obtain ⟨hU0sub, hU0card⟩ := Finset.mem_powersetCard.mp hU0Pu
          refine ⟨U0, hU0sub, by omega, fun w hwW => ?_⟩
          by_cases hwu : G.Adj u₀ w
          · exact ⟨u₀, Finset.mem_insert_self _ _, hwu⟩
          · by_contra hno; push Not at hno
            have hmem : w ∈ (W.filter (fun w => ¬ G.Adj u₀ w)).filter (fun x => ∀ u ∈ U0, ¬ G.Adj u x) :=
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hwW, hwu⟩,
                fun u hu => hno u (Finset.mem_insert_of_mem hu)⟩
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
            · obtain ⟨u, huU, huv⟩ := hU_dom_W v hvW
              exact False.elim (hvno u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv)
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
      have hNb1_le_SW : Nb1.card ≤ S_W.card := Finset.card_le_card hNb1_sub
      have habs := cds_absorption G hConn D ⟨x₀, Finset.mem_insert_self _ _⟩ hD_conn
      have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs
    · push Not at hCase2
      have hmiss : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ Δ + q - 3 := fun x hx => by
        have := hCase2 x hx; omega
      have hch_le : Nat.choose s u ≤ Nat.choose Nb1.card u := Nat.choose_le_choose u hNb1_card
      have hineq' : (2 * Δ - 3 - a) * Nat.choose (Δ + q - 3) u < (Δ - u - a) * Nat.choose Nb1.card u :=
        lt_of_lt_of_le huineq (Nat.mul_le_mul_left _ hch_le)
      obtain ⟨U, hUPu, hRT_lt⟩ := hPigeon T Nb1 u (Δ + q - 3) (Δ - u - a) (2 * Δ - 3 - a) hmiss hineq' hT_le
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
  · -- Branch II: ∀ w ∈ W, G.Adj w z
    push Not at hBranchI
    obtain ⟨b₁, hb₁W⟩ := hWne
    have hb₁z : G.Adj b₁ z := hBranchI b₁ hb₁W
    let Nb1 := (G.neighborFinset b₁).erase z
    have hNb1_sub : Nb1 ⊆ S_W := hW_nbr b₁ hb₁W
    have hNb1_le_SW : Nb1.card ≤ S_W.card := Finset.card_le_card hNb1_sub
    have hNb1_card : s - 1 ≤ Nb1.card := by
      have hdb1 := hrest b₁ (fun h => hzW (h ▸ hb₁W))
      rw [← G.card_neighborFinset_eq_degree] at hdb1
      have hz_in : z ∈ G.neighborFinset b₁ := (G.mem_neighborFinset b₁ z).mpr hb₁z
      dsimp [Nb1]; rw [Finset.card_erase_of_mem hz_in]; omega
    let M := S_W \ Nb1
    have hM_card : M.card = S_W.card - Nb1.card := by
      dsimp [M]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNb1_sub]
    have hTM_disj : Disjoint T M := Finset.disjoint_left.mpr fun x hxT hxM =>
      (Finset.mem_sdiff.mp hxT).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hxM).1)
    have hTM_card : (T ∪ M).card = T.card + M.card := Finset.card_union_of_disjoint hTM_disj
    have hBranchII_noNb1 : ∀ x₀ ∈ T, (Nb1 ∩ G.neighborFinset x₀).card = 0 → (2 * s : ℝ) ≤ Ls G := by
      intro x₀ hx₀T hzero
      have hx₀_noNb1 : ∀ u ∈ (G.neighborFinset b₁).erase z, ¬ G.Adj x₀ u := fun u hu hxu => by
        have hpos : 0 < (Nb1 ∩ G.neighborFinset x₀).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨hu, (G.mem_neighborFinset x₀ u).mpr hxu⟩⟩
        rw [hzero] at hpos; exact Nat.lt_irrefl 0 hpos
      exact delZ_case2b_branchII G hConn z hrest hn W S_W hdisj hzW hzSW hBranchI hW_nbr hW_card
        b₁ hb₁W x₀ hx₀T hx₀_noNb1 hΔ2
    have hcov_TM : ∀ x₀ ∈ T, s - 1 ≤ (G.neighborFinset x₀ ∩ (T ∪ M)).card + (Nb1 ∩ G.neighborFinset x₀).card := by
      intro x₀ hx₀T
      have hx₀z : x₀ ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx₀T).1).1
      have hsub_x₀ : G.neighborFinset x₀ ⊆
          (Nb1 ∩ G.neighborFinset x₀) ∪ (G.neighborFinset x₀ ∩ (T ∪ M)) ∪ ({z} ∩ G.neighborFinset x₀) := by
        intro w hw
        have hxw := (G.mem_neighborFinset x₀ w).mp hw
        by_cases hwz : w = z
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_singleton.mpr hwz, hw⟩)
        · apply Finset.mem_union_left
          by_cases hwNb1 : w ∈ Nb1
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwNb1, hw⟩)
          · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, ?_⟩)
            by_cases hwSW : w ∈ S_W
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwSW, hwNb1⟩)
            · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwz, Finset.mem_univ w⟩, fun hm => ?_⟩)
              exact (Finset.mem_union.mp hm).elim (fun hwW => hT_no_W x₀ hx₀T w hwW hxw) hwSW
      have hle := (Finset.card_le_card hsub_x₀).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hdx₀ : s ≤ (G.neighborFinset x₀).card := by
        rw [G.card_neighborFinset_eq_degree]; exact hrest x₀ hx₀z
      have hle_z : ({z} ∩ G.neighborFinset x₀).card ≤ 1 :=
        (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
      omega
    by_cases hCase2 : ∃ x₀ ∈ T, Δ ≤ (Nb1 \ G.neighborFinset x₀).card
    · obtain ⟨x₀, hx₀T, hmiss_hi⟩ := hCase2
      by_cases h0 : (Nb1 ∩ G.neighborFinset x₀).card = 0
      · exact hBranchII_noNb1 x₀ hx₀T h0
      · obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        have hu₀Nb1 : u₀ ∈ Nb1 := (Finset.mem_inter.mp hu₀).1
        have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (Finset.mem_inter.mp hu₀).2
        let D : Finset V := insert x₀ (insert z (insert b₁ {u₀}))
        have hD_card : D.card ≤ 4 := by
          calc D.card ≤ (insert z (insert b₁ ({u₀} : Finset V))).card + 1 := Finset.card_insert_le _ _
            _ ≤ (insert b₁ ({u₀} : Finset V)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ ≤ ({u₀} : Finset V).card + 1 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
            _ = 4 := by simp
        have hD_conn : (G.induce (D : Set V)).Connected :=
          connected_insert_of_adj G (insert z (insert b₁ {u₀}))
            (connected_insert_of_adj G (insert b₁ {u₀})
              (connected_insert_star G b₁ {u₀} fun w hw => by
                rw [Finset.mem_singleton.mp hw]; exact (G.mem_neighborFinset b₁ u₀).mp (Finset.mem_erase.mp hu₀Nb1).2)
              z b₁ (Finset.mem_insert_self _ _) hb₁z)
            x₀ u₀ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hx₀u₀.symm
        let Cov := insert x₀ (G.neighborFinset x₀ ∩ (T ∪ M))
        have hx₀_not_in : x₀ ∉ G.neighborFinset x₀ ∩ (T ∪ M) := fun h =>
          G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp (Finset.mem_inter.mp h).1)
        have hCov_sub : Cov ⊆ T ∪ M :=
          Finset.insert_subset (Finset.mem_union_left _ hx₀T) Finset.inter_subset_right
        have hCov_card : Cov.card = (G.neighborFinset x₀ ∩ (T ∪ M)).card + 1 :=
          Finset.card_insert_of_notMem hx₀_not_in
        have hdiff : (Nb1 \ G.neighborFinset x₀).card = Nb1.card - (Nb1 ∩ G.neighborFinset x₀).card := by
          rw [Finset.card_sdiff, Finset.inter_comm]
        have hle_Nb1 : (Nb1 ∩ G.neighborFinset x₀).card ≤ Nb1.card := Finset.card_le_card Finset.inter_subset_left
        have hcov_lo := hcov_TM x₀ hx₀T
        let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
        have hR_sub : R ⊆ (T ∪ M) \ Cov := by
          intro v hv
          have hvnotD := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
          have hvno := (Finset.mem_filter.mp hv).2
          refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
          · have hvz : v ≠ z := fun h => hvnotD (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            by_cases hvW : v ∈ W
            · exact False.elim (hvno z (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (hBranchI v hvW).symm)
            · by_cases hvSW : v ∈ S_W
              · by_cases hvNb1 : v ∈ Nb1
                · exact False.elim (hvno b₁ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
                    ((G.mem_neighborFinset b₁ v).mp (Finset.mem_erase.mp hvNb1).2))
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNb1⟩)
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                  fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩)
          · intro hvCov
            rcases Finset.mem_insert.mp hvCov with rfl | hvN
            · exact hvnotD (Finset.mem_insert_self _ _)
            · exact hvno x₀ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (Finset.mem_inter.mp hvN).1)
        have hR_card : R.card ≤ (T ∪ M).card - Cov.card := by
          have := Finset.card_le_card hR_sub
          rwa [Finset.card_sdiff, Finset.inter_eq_left.mpr hCov_sub] at this
        have habs := cds_absorption G hConn D ⟨x₀, Finset.mem_insert_self _ _⟩ hD_conn
        have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
        exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs
    · push Not at hCase2
      simp only [SplitCert2] at hCert2
      rcases hCert2 with hF1_II | hZinD
      · obtain ⟨u, hu_lo, hu_hi, hu_ineq⟩ := hF1_II
        have hmiss : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ Δ - 1 := fun x hx => by
          have := hCase2 x hx; omega
        have hch_le : Nat.choose (s - 1) u ≤ Nat.choose Nb1.card u := Nat.choose_le_choose u hNb1_card
        have hineq' : (2 * Δ - 3 - a) * Nat.choose (Δ - 1) u < (Δ - u - a) * Nat.choose Nb1.card u :=
          lt_of_lt_of_le hu_ineq (Nat.mul_le_mul_left _ hch_le)
        obtain ⟨U, hUPu, hRT_lt⟩ := hPigeon T Nb1 u (Δ - 1) (Δ - u - a) (2 * Δ - 3 - a) hmiss hineq' hT_le
        obtain ⟨hUsub, hUcard⟩ := Finset.mem_powersetCard.mp hUPu
        let D := insert b₁ U
        have hb₁_not_U : b₁ ∉ U := fun h =>
          G.loopless.irrefl b₁ ((G.mem_neighborFinset b₁ b₁).mp (Finset.mem_erase.mp (hUsub h)).2)
        have hD_card : D.card = u + 1 := by dsimp [D]; rw [Finset.card_insert_of_notMem hb₁_not_U, hUcard]
        have hD_conn : (G.induce (D : Set V)).Connected :=
          connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (Finset.mem_erase.mp (hUsub hw)).2
        let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
        have hR_sub : R ⊆ M ∪ T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x) := by
          intro v hv
          have hvno := (Finset.mem_filter.mp hv).2
          by_cases hvz : v = z
          · exact False.elim (hvno b₁ (Finset.mem_insert_self _ _) (hvz ▸ hb₁z))
          · by_cases hvW : v ∈ W
            · obtain ⟨u', hu'U, hu'v⟩ := hW_hit_U U (hUsub.trans hNb1_sub) (by omega) v hvW
              exact False.elim (hvno u' (Finset.mem_insert_of_mem hu'U) hu'v)
            · by_cases hvSW : v ∈ S_W
              · by_cases hvNb1 : v ∈ Nb1
                · exact False.elim (hvno b₁ (Finset.mem_insert_self _ _)
                    ((G.mem_neighborFinset b₁ v).mp (Finset.mem_erase.mp hvNb1).2))
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNb1⟩)
              · have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                  fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩
                exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvT, fun w hw =>
                  hvno w (Finset.mem_insert_of_mem hw)⟩)
        have hR_card : R.card ≤ M.card + (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card :=
          (Finset.card_le_card hR_sub).trans (Finset.card_union_le _ _)
        have habs := cds_absorption G hConn D ⟨b₁, Finset.mem_insert_self _ _⟩ hD_conn
        have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
        exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs
      · obtain ⟨u, hu1, hu_hi, hu_ineq⟩ := hZinD
        have hmiss : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ Δ - 1 := fun x hx => by
          have := hCase2 x hx; omega
        have hch_le : Nat.choose (s - 1) u ≤ Nat.choose Nb1.card u := Nat.choose_le_choose u hNb1_card
        have hineq' : (2 * Δ - 3 - a) * Nat.choose (Δ - 1) u < (Δ - u - a - 1) * Nat.choose Nb1.card u :=
          lt_of_lt_of_le hu_ineq (Nat.mul_le_mul_left _ hch_le)
        obtain ⟨U, hUPu, hRT_lt⟩ := hPigeon T Nb1 u (Δ - 1) (Δ - u - a - 1) (2 * Δ - 3 - a) hmiss hineq' hT_le
        obtain ⟨hUsub, hUcard⟩ := Finset.mem_powersetCard.mp hUPu
        let D := insert z (insert b₁ U)
        have hD_card : D.card ≤ u + 2 := by
          calc D.card ≤ (insert b₁ U).card + 1 := Finset.card_insert_le _ _
            _ ≤ U.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ = u + 2 := by omega
        have hD_conn : (G.induce (D : Set V)).Connected :=
          connected_insert_of_adj G (insert b₁ U)
            (connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (Finset.mem_erase.mp (hUsub hw)).2)
            z b₁ (Finset.mem_insert_self _ _) hb₁z
        let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
        have hR_sub : R ⊆ M ∪ T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x) := by
          intro v hv
          have hvnotD := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
          have hvno := (Finset.mem_filter.mp hv).2
          have hvz : v ≠ z := fun h => hvnotD (h ▸ Finset.mem_insert_self _ _)
          by_cases hvW : v ∈ W
          · exact False.elim (hvno z (Finset.mem_insert_self _ _) (hBranchI v hvW).symm)
          · by_cases hvSW : v ∈ S_W
            · by_cases hvNb1 : v ∈ Nb1
              · exact False.elim (hvno b₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                  ((G.mem_neighborFinset b₁ v).mp (Finset.mem_erase.mp hvNb1).2))
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNb1⟩)
            · have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvT, fun w hw =>
                hvno w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))⟩)
        have hR_card : R.card ≤ M.card + (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card :=
          (Finset.card_le_card hR_sub).trans (Finset.card_union_le _ _)
        have habs := cds_absorption G hConn D ⟨z, Finset.mem_insert_self _ _⟩ hD_conn
        have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
        exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs


end WOWII190
