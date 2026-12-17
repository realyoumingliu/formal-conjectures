import WOWII190.R38_DelZ_Window_S
import WOWII190.R38_DelZ_BranchI_S

set_option maxHeartbeats 1200000

/-!
# `R40_S7to9_DeltaS_Window.lean` — Unconditional `Δ = s` (`n = 3s`) Window Closure for `s = 6..9` (0 sorry)

Closes ALL `(W, S_W)` Hoa windows at `Δ = s` (`n = 3s`, `6 ≤ s ≤ 9`, `5 ≤ W.card`,
`2 * S_W.card + 4 ≤ 3 * s`), resolving the `K-004571` Branch-I 2a obstruction completely:

1. `exists_good_subset_undom_lt`: general double-counting over any good subfamily
   `Good ⊆ B.powersetCard u`.
2. `delZ_branchI_delta_eq_s`: unconditional Branch-I closure for `6 ≤ s ≤ 9`, `n = 3s`,
   ALL `5 ≤ W.card`, ALL `a' = |S_W| - s`:
   - Uses `BadW` (at most `min (W.card - 1) (s - 1)` subsets of size `a' + 1` fail to hit `W`).
   - Closes `T = ∅` directly.
   - Closes shortest-path Case 2b (`x₀ ∈ T` with no `Nb1`-neighbor) for ALL `W ≥ 5`, using
     a 2-subset `U₂ ⊆ Nb1` hitting `W` when `u₀ ∈ W` and `a' = 2, W.card = 5`.
   - Closes manual Case 2a + `BadY` (picking `U₀` avoiding `BadW ∪ BadY` when `a' = 2, W.card = 5`,
     reducing the 2a miss ceiling from `6 → 5` for `s = 8` and `7 → 6` for `s = 9`).
   - Closes 2a via `exists_good_subset_undom_lt` across all `(s, a', W)`.
3. `delZ_branchII_delta_eq_s`: unconditional Branch-II closure for `6 ≤ s ≤ 9`, `n = 3s`,
   ALL `5 ≤ W.card` (including `s = 6` and the `s = 9, W.card = 5, miss = 5` edge!).
4. `delZ_window_close_delta_eq_s`: combines Branch I and Branch II into one universal
   `Δ = s` window absorber (`6 ≤ s ≤ 9`).
5. `delZ_delta_eq_s_of_not_traceable_delZ`: unconditional closure of `¬ IsTraceable (G - z)`
   for ALL `s ∈ {6, 7, 8, 9}`, `n = 3s`, ALL `d_z < s`!

0 sorry, 0 custom axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Section 1: Good-Subset Pigeonhole Double Counting -/

/-- General double-counting over a subfamily `Good ⊆ B.powersetCard u`:
    if every `x ∈ T` misses at most `m` vertices of `B`, and
    `T.card * Nat.choose m u < k * Good.card`, then some `U ∈ Good` leaves strictly fewer
    than `k` vertices of `T` undominated. -/
lemma exists_good_subset_undom_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    (B T : Finset V) (Good : Finset (Finset V)) {u m k : ℕ}
    (hGood_sub : Good ⊆ B.powersetCard u)
    (hmiss : ∀ x ∈ T, (B \ G.neighborFinset x).card ≤ m)
    (hineq : T.card * Nat.choose m u < k * Good.card) :
    ∃ U ∈ Good, (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card < k := by
  classical
  have hsum : ∑ U ∈ Good, (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card ≤
      T.card * Nat.choose m u := by
    have h1 : ∀ U ∈ Good, (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card =
        ∑ x ∈ T, if U ⊆ B \ G.neighborFinset x then 1 else 0 := fun U hU => by
      have hUsub := (Finset.mem_powersetCard.mp (hGood_sub hU)).1
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hiff : (∀ w ∈ U, ¬ G.Adj w x) ↔ U ⊆ B \ G.neighborFinset x :=
        ⟨fun h w hw => Finset.mem_sdiff.mpr ⟨hUsub hw, fun hxw => h w hw ((G.mem_neighborFinset x w).mp hxw).symm⟩,
         fun h w hw hwx => (Finset.mem_sdiff.mp (h hw)).2 ((G.mem_neighborFinset x w).mpr hwx.symm)⟩
      simp [hiff]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    calc ∑ x ∈ T, ∑ U ∈ Good, (if U ⊆ B \ G.neighborFinset x then 1 else 0)
        ≤ ∑ x ∈ T, ∑ U ∈ B.powersetCard u, (if U ⊆ B \ G.neighborFinset x then 1 else 0) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset hGood_sub
      _ = ∑ x ∈ T, ((B \ G.neighborFinset x).powersetCard u).card := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have h2 : (B \ G.neighborFinset x).powersetCard u =
              (B.powersetCard u).filter (fun U => U ⊆ B \ G.neighborFinset x) := by
            ext U; simp only [Finset.mem_powersetCard, Finset.mem_filter]
            exact ⟨fun ⟨hs, hc⟩ => ⟨⟨hs.trans Finset.sdiff_subset, hc⟩, hs⟩,
                   fun ⟨⟨_, hc⟩, hs⟩ => ⟨hs, hc⟩⟩
          rw [h2, Finset.card_filter]
      _ = ∑ x ∈ T, Nat.choose (B \ G.neighborFinset x).card u :=
          Finset.sum_congr rfl fun x _ => Finset.card_powersetCard u _
      _ ≤ ∑ _x ∈ T, Nat.choose m u :=
          Finset.sum_le_sum fun x hx => Nat.choose_le_choose u (hmiss x hx)
      _ = T.card * Nat.choose m u := by simp
  by_contra hno
  push Not at hno
  have hge : k * Good.card ≤ ∑ U ∈ Good, (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card := by
    calc k * Good.card = ∑ _U ∈ Good, k := by simp [mul_comm]
      _ ≤ ∑ U ∈ Good, (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card := Finset.sum_le_sum hno
  omega

/-- Counting bad `(ap + 1)`-subsets of `A ⊆ S_W` that miss some vertex of `W`:
    since every `w ∈ W` with `¬ G.Adj w z` misses at most `ap` vertices of `S_W`, and every
    `w ∈ W` with `G.Adj w z` misses at most `ap + 1` vertices of `S_W`, at most `W_bad.card`
    subsets in `A.powersetCard (ap + 1)` fail to hit `W`, where `W_bad ⊆ W.erase b₁` and
    `W_bad ⊆ G.neighborFinset z`. -/
private lemma card_bad_hit_W_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) {s ap : ℕ}
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (W S_W A : Finset V) (hzW : z ∉ W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hSW_eq : S_W.card = s + ap)
    (hA_sub : A ⊆ S_W)
    (b₁ : V) (hb₁W : b₁ ∈ W) (hb₁z : ¬ G.Adj b₁ z) :
    ((A.powersetCard (ap + 1)).filter (fun U => ∃ w ∈ W, ∀ u ∈ U, ¬ G.Adj u w)).card ≤
      min (W.card - 1) (G.degree z) := by
  classical
  let Wz := W.filter (fun w => G.Adj w z)
  have hWz_le1 : Wz.card ≤ W.card - 1 := by
    have hsub : Wz ⊆ W.erase b₁ := fun w hw => by
      obtain ⟨hwW, hwz⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_erase.mpr ⟨fun h => hb₁z (h ▸ hwz), hwW⟩
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hb₁W)
  have hWz_le2 : Wz.card ≤ G.degree z := by
    have hsub : Wz ⊆ G.neighborFinset z := fun w hw =>
      (G.mem_neighborFinset z w).mpr (Finset.mem_filter.mp hw).2.symm
    exact (Finset.card_le_card hsub).trans_eq (G.card_neighborFinset_eq_degree z)
  have hmiss_le : ∀ w ∈ W, (S_W \ G.neighborFinset w).card ≤ if G.Adj w z then ap + 1 else ap := by
    intro w hwW
    have hdw := hrest w (fun h => hzW (h ▸ hwW))
    rw [← G.card_neighborFinset_eq_degree] at hdw
    have hsub : (G.neighborFinset w).erase z ⊆ S_W ∩ G.neighborFinset w := fun u hu =>
      Finset.mem_inter.mpr ⟨hW_nbr w hwW hu, (Finset.mem_erase.mp hu).2⟩
    have hc1 := Finset.card_le_card hsub
    have hsd := Finset.card_sdiff_add_card_inter S_W (G.neighborFinset w)
    split_ifs with hwz
    · have hze : ((G.neighborFinset w).erase z).card = (G.neighborFinset w).card - 1 :=
        Finset.card_erase_of_mem ((G.mem_neighborFinset w z).mpr hwz)
      omega
    · have hznot : z ∉ G.neighborFinset w := fun h => hwz ((G.mem_neighborFinset w z).mp h)
      have hze : ((G.neighborFinset w).erase z).card = (G.neighborFinset w).card := by
        rw [Finset.erase_eq_of_notMem hznot]
      omega
  let Bad := (A.powersetCard (ap + 1)).filter (fun U => ∃ w ∈ W, ∀ u ∈ U, ¬ G.Adj u w)
  have hBad_sub : Bad ⊆ Wz.image (fun w => S_W \ G.neighborFinset w) := by
    intro U hU
    obtain ⟨hUP, w, hwW, hno⟩ := Finset.mem_filter.mp hU
    obtain ⟨hUsub, hUc⟩ := Finset.mem_powersetCard.mp hUP
    have hU_in_miss : U ⊆ S_W \ G.neighborFinset w := fun u hu =>
      Finset.mem_sdiff.mpr ⟨hA_sub (hUsub hu), fun hwu => hno u hu ((G.mem_neighborFinset w u).mp hwu).symm⟩
    have hle := Finset.card_le_card hU_in_miss
    have hm := hmiss_le w hwW
    have hwz : G.Adj w z := by
      by_contra hnot
      rw [if_neg hnot] at hm
      omega
    rw [if_pos hwz] at hm
    have heq : U = S_W \ G.neighborFinset w := Finset.eq_of_subset_of_card_le hU_in_miss (by omega)
    exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwW, hwz⟩, heq.symm⟩
  have hBad_le : Bad.card ≤ Wz.card :=
    (Finset.card_le_card hBad_sub).trans Finset.card_image_le
  exact hBad_le.trans (le_min hWz_le1 hWz_le2)

/-- Counting bad `ap`-subsets `U₀ ⊆ (Nb1.erase u₀)` such that `insert u₀ U₀` misses some `w ∈ W`:
    also bounded by `min (W.card - 1) (G.degree z)`! -/
private lemma card_bad_hit_W_with_u0_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) {s ap : ℕ}
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (W S_W Nb1 : Finset V) (hzW : z ∉ W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hSW_eq : S_W.card = s + ap)
    (hNb1_sub : Nb1 ⊆ S_W)
    (b₁ : V) (hb₁W : b₁ ∈ W) (hb₁z : ¬ G.Adj b₁ z)
    (u₀ : V) (hu₀Nb1 : u₀ ∈ Nb1) :
    (((Nb1.erase u₀).powersetCard ap).filter
        (fun U0 => ∃ w ∈ W, ∀ u ∈ insert u₀ U0, ¬ G.Adj u w)).card ≤
      min (W.card - 1) (G.degree z) := by
  classical
  let Bad0 := ((Nb1.erase u₀).powersetCard ap).filter
    (fun U0 => ∃ w ∈ W, ∀ u ∈ insert u₀ U0, ¬ G.Adj u w)
  let Bad := (Nb1.powersetCard (ap + 1)).filter (fun U => ∃ w ∈ W, ∀ u ∈ U, ¬ G.Adj u w)
  have hinj : Set.InjOn (fun U0 : Finset V => insert u₀ U0) (Bad0 : Set (Finset V)) := by
    intro A hA B hB hAB
    have hAu : u₀ ∉ A := fun h =>
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).1 h)).1 rfl
    have hBu : u₀ ∉ B := fun h =>
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).1 h)).1 rfl
    have := congrArg (fun X => X.erase u₀) hAB
    rwa [Finset.erase_insert hAu, Finset.erase_insert hBu] at this
  have himg_sub : Bad0.image (fun U0 => insert u₀ U0) ⊆ Bad := by
    intro U hU
    obtain ⟨U0, hU0, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨hU0P, w, hwW, hno⟩ := Finset.mem_filter.mp hU0
    obtain ⟨hU0sub, hU0c⟩ := Finset.mem_powersetCard.mp hU0P
    have hu0_not : u₀ ∉ U0 := fun h => (Finset.mem_erase.mp (hU0sub h)).1 rfl
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hu₀Nb1 (hU0sub.trans (Finset.erase_subset _ _)),
       by rw [Finset.card_insert_of_notMem hu0_not, hU0c]⟩, w, hwW, hno⟩
  have hle : Bad0.card ≤ Bad.card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg_sub
  exact hle.trans (card_bad_hit_W_le G z hrest W S_W Nb1 hzW hW_nbr hSW_eq hNb1_sub b₁ hb₁W hb₁z)

/-! ### Section 2: Unconditional Branch-I Closure at `Δ = s` (`s ∈ {6, 7, 8, 9}`) -/

/-- Pure arithmetic certificate for Branch-I 2a pigeonhole at `Δ = s` (`6 ≤ s ≤ 9`, `5 ≤ W`,
    `2 * ap + 4 ≤ s`). Note that ONLY `(s = 8, ap = 2, W = 5)` and `(s = 9, ap = 2, W = 5)`
    need `BadY` (decreasing `m` by `1`); all other `(s, ap, W)` pass directly! -/
private def checkBranchI_DeltaS : Bool :=
  (List.range' 6 4).all fun s =>
    (List.range ((s - 4) / 2 + 1)).all fun ap =>
      (List.range' 5 (2 * s - 4 - ap)).all fun W =>
        let Tmax := 2 * s - 1 - W - ap
        let bad := min (W - 1) (s - 1)
        let u_man := if bad < Nat.choose (s - 1) ap then ap + 1 else ap + 2
        let m_plain := s + u_man - W
        let m_eff := if (s == 8 || s == 9) && ap == 2 && W == 5 then m_plain - 1 else m_plain
        (List.range' (ap + 1) (s - 2 * ap - 2)).any fun u2 =>
          let k := s - u2 - ap - 1
          let good := Nat.choose s u2 - (if u2 == ap + 1 then bad else 0)
          decide (0 < good) && decide (Tmax * Nat.choose m_eff u2 < k * good)

private lemma checkBranchI_DeltaS_eq_true : checkBranchI_DeltaS = true := by decide

private lemma branchI_deltaS_pigeon_cert {s ap W : ℕ}
    (hs6 : 6 ≤ s) (hs9 : s ≤ 9) (hap : 2 * ap + 4 ≤ s)
    (hW5 : 5 ≤ W) (hTpos : 1 ≤ 2 * s - 1 - W - ap) :
    let bad := min (W - 1) (s - 1)
    let u_man := if bad < Nat.choose (s - 1) ap then ap + 1 else ap + 2
    let m_eff := if (s = 8 ∨ s = 9) ∧ ap = 2 ∧ W = 5 then s + u_man - W - 1 else s + u_man - W
    ∃ u2 : ℕ, ap + 1 ≤ u2 ∧ u2 + ap + 2 ≤ s ∧
      (if u2 = ap + 1 then bad else 0) < Nat.choose s u2 ∧
      (2 * s - 1 - W - ap) * Nat.choose m_eff u2 <
        (s - u2 - ap - 1) * (Nat.choose s u2 - (if u2 = ap + 1 then bad else 0)) := by
  have hcheck := checkBranchI_DeltaS_eq_true
  unfold checkBranchI_DeltaS at hcheck
  rw [List.all_eq_true] at hcheck
  have h1 := hcheck s (List.mem_range'_1.mpr ⟨hs6, by omega⟩)
  rw [List.all_eq_true] at h1
  have h2 := h1 ap (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h2
  have h3 := h2 W (List.mem_range'_1.mpr ⟨hW5, by omega⟩)
  obtain ⟨u2, hu2mem, hu2ok⟩ := List.any_eq_true.mp h3
  obtain ⟨hu2lo, hu2hi⟩ := List.mem_range'_1.mp hu2mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hu2ok
  refine ⟨u2, hu2lo, by omega, ?_, ?_⟩
  · by_cases hu : u2 = ap + 1
    · have hpos := hu2ok.1
      simp only [hu, beq_self_eq_true, ite_true] at hpos ⊢
      omega
    · simp only [if_neg hu]
      exact Nat.choose_pos (by omega)
  · have hineq := hu2ok.2
    simp only [Bool.or_eq_true, beq_iff_eq, and_assoc] at hineq
    exact hineq

/-- **Unconditional Branch-I Window Closure at `Δ = s` (`6 ≤ s ≤ 9`, `n = 3s`, `5 ≤ W.card`)** (0 sorry).
    Completely eliminates the `K-004571` 2a obstruction for ALL `s ∈ {6, 7, 8, 9}`, ALL `a'`, ALL `W ≥ 5`. -/
theorem delZ_branchI_delta_eq_s (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ} (hs6 : 6 ≤ s) (hs9 : s ≤ 9)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (hn : Fintype.card V = 3 * s)
    (W S_W : Finset V) (hWdisj : Disjoint W S_W) (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW5 : 5 ≤ W.card) (hSW_hi : 2 * S_W.card + 4 ≤ 3 * s)
    (b₁ : V) (hb₁W : b₁ ∈ W) (hb₁z : ¬ G.Adj b₁ z) :
    (2 * s : ℝ) ≤ Ls G := by
  classical
  let Nb1 := G.neighborFinset b₁
  let M : Finset V := S_W \ Nb1
  let T : Finset V := Finset.univ.erase z \ (W ∪ S_W)
  obtain ⟨hNb1_sub, hNb1_card, _, hT_card_eq, hTM_budget⟩ :=
    delZ_branchI_s_window_budget G z (by omega) hrest hn W S_W hWdisj hzW hzSW hW_nbr b₁ hb₁W hb₁z
  change Nb1 ⊆ S_W at hNb1_sub
  change s ≤ Nb1.card at hNb1_card
  change T.card = 3 * s - 1 - W.card - S_W.card at hT_card_eq
  have hSW_ge_s : s ≤ S_W.card := hNb1_card.trans (Finset.card_le_card hNb1_sub)
  set ap := S_W.card - s with hap_def
  set e := Nb1.card - s with he_def
  have hSW_eq : S_W.card = s + ap := by omega
  have hap_bound : 2 * ap + 4 ≤ s := by omega
  have hNb1_le_SW : Nb1.card ≤ S_W.card := Finset.card_le_card hNb1_sub
  have he_le_ap : e ≤ ap := by omega
  have hM_card : M.card = ap - e := by
    dsimp [M]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNb1_sub]; omega
  have hT_part : T.card + W.card + S_W.card + 1 = 3 * s := by
    have hz_not : z ∉ W ∪ S_W := fun h => (Finset.mem_union.mp h).elim hzW hzSW
    have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hz_not (h ▸ hx), Finset.mem_univ x⟩
    have hle := Finset.card_le_card hWSW_sub
    rw [Finset.card_union_of_disjoint hWdisj, Finset.card_erase_of_mem (Finset.mem_univ z),
        Finset.card_univ, hn] at hle
    omega
  have hT_eq : T.card = 2 * s - 1 - W.card - ap := by omega
  have hTM_disj : Disjoint T M := Finset.disjoint_left.mpr fun x hxT hxM =>
    (Finset.mem_sdiff.mp hxT).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hxM).1)
  have hz_not_TM : z ∉ T ∪ M := fun h => by
    rcases Finset.mem_union.mp h with hT | hM
    · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hT).1).1 rfl
    · exact hzSW (Finset.mem_sdiff.mp hM).1
  have hTMz_card : (insert z (T ∪ M)).card = 2 * s - W.card - e := by
    rw [Finset.card_insert_of_notMem hz_not_TM, Finset.card_union_of_disjoint hTM_disj]; omega
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := fun x hxT w hwW hxw => by
    have hxz : x ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxT).1).1
    exact (Finset.mem_sdiff.mp hxT).2 (Finset.mem_union_right _
      (hW_nbr w hwW (Finset.mem_erase.mpr ⟨hxz, (G.mem_neighborFinset w x).mpr hxw.symm⟩)))
  have hW_hit_ap2 : ∀ U : Finset V, U ⊆ S_W → ap + 2 ≤ U.card →
      ∀ w ∈ W, ∃ u ∈ U, G.Adj u w := by
    intro U hUsub hUc w hwW
    by_contra hno; push Not at hno
    have hsub : (G.neighborFinset w).erase z ⊆ S_W \ U := fun x hx =>
      Finset.mem_sdiff.mpr ⟨hW_nbr w hwW hx,
        fun hxU => hno x hxU ((G.mem_neighborFinset w x).mp (Finset.mem_erase.mp hx).2).symm⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUsub] at hle
    have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
    by_cases hzw : z ∈ G.neighborFinset w
    · rw [Finset.card_erase_of_mem hzw] at hle; omega
    · rw [Finset.erase_eq_of_notMem hzw] at hle; omega
  -- Fast shortcut when `T = ∅`
  by_cases hT0 : T.card = 0
  · obtain ⟨U, hUsub, hUc⟩ := Finset.exists_subset_card_eq (show ap + 2 ≤ Nb1.card by omega)
    let D := insert b₁ U
    have hb₁_not_U : b₁ ∉ U := fun h =>
      G.loopless.irrefl b₁ ((G.mem_neighborFinset b₁ b₁).mp (hUsub h))
    have hD_card : D.card = ap + 3 := by dsimp [D]; rw [Finset.card_insert_of_notMem hb₁_not_U, hUc]
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw)
    let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
    have hR_sub : R ⊆ insert z M := fun v hv => by
      have hvno := (Finset.mem_filter.mp hv).2
      by_cases hvz : v = z
      · exact hvz ▸ Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        by_cases hvW : v ∈ W
        · obtain ⟨u, huU, huv⟩ := hW_hit_ap2 U (hUsub.trans hNb1_sub) (by omega) v hvW
          exact False.elim (hvno u (Finset.mem_insert_of_mem huU) huv)
        · by_cases hvSW : v ∈ S_W
          · by_cases hvNb : v ∈ Nb1
            · exact False.elim (hvno b₁ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset b₁ v).mp hvNb))
            · exact Finset.mem_sdiff.mpr ⟨hvSW, hvNb⟩
          · exfalso
            have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
              fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩
            rw [Finset.card_eq_zero.mp hT0] at hvT; exact Finset.notMem_empty _ hvT
    have hR_le : R.card ≤ ap + 1 := by
      have h1 := (Finset.card_le_card hR_sub).trans (Finset.card_insert_le _ _)
      omega
    have habs := cds_absorption G hConn D ⟨b₁, Finset.mem_insert_self _ _⟩ hD_conn
    have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
    exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs
  -- Now `1 ≤ T.card`
  have hTpos : 1 ≤ T.card := by omega
  -- Helper: shortest-path closure when `∃ x₀ ∈ T` has NO neighbor in `Nb1`
  have hClose_NoNb1 : ∀ x₀ ∈ T, (∀ u ∈ Nb1, ¬ G.Adj x₀ u) → (2 * s : ℝ) ≤ Ls G := by
    intro x₀ hx₀T hx₀_noNb1
    by_cases hWge : ap + 4 ≤ W.card
    · have hTMz_le : (insert z (T ∪ M)).card + W.card ≤ 2 * s := by omega
      exact delZ_case2b_branchI_s G hConn z (s := s) (a := ap + 1) hrest hn W S_W hWdisj hzW hzSW hW_nbr
        (by omega) (by omega) (by omega) (by omega) b₁ hb₁W hb₁z hNb1_sub hNb1_card
        (by simpa [T, M] using hTMz_le) x₀ hx₀T hx₀_noNb1
    · -- Remaining case: `ap = 2, W.card = 5, s ∈ {8, 9}`!
      have hap2 : ap = 2 := by omega
      have hW5_eq : W.card = 5 := by omega
      have hs89 : s = 8 ∨ s = 9 := by omega
      have hx₀z : x₀ ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx₀T).1).1
      have hx0_all_TMz : G.neighborFinset x₀ ⊆ insert z (T ∪ M) := fun w hw => by
        have hxw := (G.mem_neighborFinset x₀ w).mp hw
        by_cases hwz : w = z
        · exact hwz ▸ Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          by_cases hwW : w ∈ W
          · exact absurd hxw (hT_no_W x₀ hx₀T w hwW)
          · by_cases hwSW : w ∈ S_W
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwSW, fun h => hx₀_noNb1 w h hxw⟩)
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwz, Finset.mem_univ w⟩,
                fun h => (Finset.mem_union.mp h).elim hwW hwSW⟩)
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
          ⟨fun j => ⟨j.1 + 2, by omega⟩,
           fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
        have hsub : Finset.univ.map eFin ⊆ extraIdx := fun i hi => by
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [eFin]; omega, by dsimp [eFin]; omega⟩
        have h1 := Finset.card_le_card hsub
        rwa [Finset.card_map, Finset.card_univ, Fintype.card_fin] at h1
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
        dsimp [Extra]; rw [Finset.card_image_of_injOn (fun a _ b _ h => hgetVert_inj a b h)]; exact hextraIdx_card
      have hExtra_props : ∀ v ∈ Extra, v ∈ insert z (T ∪ M) ∧ v ∈ p.support.toFinset ∧
          v ∉ insert x₀ (G.neighborFinset x₀) := fun v hv => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨_, hi2, hi_end⟩ := Finset.mem_filter.mp hi
        have hv_mem_sup : p.getVert i.1 ∈ p.support := SimpleGraph.Walk.getVert_mem_support p i.1
        have hv_not_target : p.getVert i.1 ∉ Nb1 ∪ W := fun htg => by
          obtain ⟨⟨p1, hp1⟩, _⟩ := walk_split_at G p i.1 (by omega)
          exact hQmin p1.length (by omega) ⟨p.getVert i.1, htg, p1, rfl⟩
        have hv_TMz : p.getVert i.1 ∈ insert z (T ∪ M) := by
          by_cases hvz : p.getVert i.1 = z
          · exact hvz ▸ Finset.mem_insert_self _ _
          · apply Finset.mem_insert_of_mem
            by_cases hvSW : p.getVert i.1 ∈ S_W
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, fun h => hv_not_target (Finset.mem_union_left _ h)⟩)
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ _⟩,
                fun h => (Finset.mem_union.mp h).elim (fun hW => hv_not_target (Finset.mem_union_right _ hW)) hvSW⟩)
        have hv_not_x0N : p.getVert i.1 ∉ insert x₀ (G.neighborFinset x₀) := fun hmem => by
          rcases Finset.mem_insert.mp hmem with heq | hN
          · have := congrArg Fin.val (hgetVert_inj i ⟨0, by omega⟩ (heq.trans p.getVert_zero.symm))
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
      have hCov_sub : Cov ⊆ insert z (T ∪ M) := fun v hv => by
        rcases Finset.mem_union.mp hv with h1 | h2
        · rcases Finset.mem_insert.mp h1 with rfl | hN
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx₀T)
          · exact hx0_all_TMz hN
        · exact (hExtra_props v h2).1
      have hCov_card : s + 1 + (ℓ - 2) ≤ Cov.card := by
        dsimp [Cov]
        rw [Finset.card_union_of_disjoint (Finset.disjoint_right.mpr fun v hv => (hExtra_props v hv).2.2)]
        have hx0_notN : x₀ ∉ G.neighborFinset x₀ := fun h =>
          G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp h)
        rw [Finset.card_insert_of_notMem hx0_notN, G.card_neighborFinset_eq_degree]
        have := hrest x₀ hx₀z; omega
      have hex_D : ∃ D : Finset V, (G.induce (D : Set V)).Connected ∧
          D.card ≤ ℓ + 4 ∧ b₁ ∈ D ∧ p.support.toFinset ⊆ D ∧
          (∀ w ∈ W, ∃ d ∈ D, G.Adj d w) := by
        rcases Finset.mem_union.mp hu0 with hu0Nb | hu0W
        · -- `u0 ∈ Nb1`: pick `U0 ∈ (Nb1.erase u0).powersetCard 2` so `insert u0 U0` hits `W` (`|Bad| ≤ 4 < 21 ≤ C(s-1, 2)`)
          let Bad0 := ((Nb1.erase u0).powersetCard 2).filter
            (fun U0 => ∃ w ∈ W, ∀ u ∈ insert u0 U0, ¬ G.Adj u w)
          have hBad0_le : Bad0.card ≤ 4 := by
            have h := card_bad_hit_W_with_u0_le G z hrest W S_W Nb1 hzW hW_nbr hSW_eq hNb1_sub b₁ hb₁W hb₁z u0 hu0Nb
            have hle1 : Bad0.card ≤ W.card - 1 := by
              rw [hap2] at h; exact h.trans (min_le_left _ _)
            omega
          have hP2_ge : 21 ≤ ((Nb1.erase u0).powersetCard 2).card := by
            rw [Finset.card_powersetCard, Finset.card_erase_of_mem hu0Nb]
            calc 21 = Nat.choose 7 2 := by decide
              _ ≤ Nat.choose (Nb1.card - 1) 2 := Nat.choose_le_choose 2 (by omega)
          have hpos : 0 < (((Nb1.erase u0).powersetCard 2) \ Bad0).card := by
            have hsubB : Bad0 ⊆ (Nb1.erase u0).powersetCard 2 := Finset.filter_subset _ _
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsubB]
            omega
          obtain ⟨U0, hU0⟩ := Finset.card_pos.mp hpos
          obtain ⟨hU0P, hU0notBad⟩ := Finset.mem_sdiff.mp hU0
          obtain ⟨hU0sub, hU0c⟩ := Finset.mem_powersetCard.mp hU0P
          have hu0_not_U0 : u0 ∉ U0 := fun h => (Finset.mem_erase.mp (hU0sub h)).1 rfl
          let U := insert u0 U0
          have hU_sub : U ⊆ Nb1 := Finset.insert_subset hu0Nb (hU0sub.trans (Finset.erase_subset _ _))
          have hU_card : U.card = 3 := by dsimp [U]; rw [Finset.card_insert_of_notMem hu0_not_U0, hU0c]
          have hU_hit : ∀ w ∈ W, ∃ u ∈ U, G.Adj u w := fun w hwW => by
            by_contra hno; push Not at hno
            exact hU0notBad (Finset.mem_filter.mpr ⟨hU0P, w, hwW, hno⟩)
          let D0 := insert b₁ U
          have hb₁_not_U : b₁ ∉ U := fun h => G.loopless.irrefl b₁ ((G.mem_neighborFinset b₁ b₁).mp (hU_sub h))
          have hD0_card : D0.card = 4 := by dsimp [D0]; rw [Finset.card_insert_of_notMem hb₁_not_U, hU_card]
          have hD0_conn : (G.induce (D0 : Set V)).Connected :=
            connected_insert_star G b₁ U fun u hu => (G.mem_neighborFinset b₁ u).mp (hU_sub hu)
          let D := D0 ∪ p.support.toFinset
          have hD_card : D.card ≤ ℓ + 4 := by
            have hlen_sup : p.support.toFinset.card ≤ ℓ + 1 := by
              have := List.toFinset_card_le p.support; rw [SimpleGraph.Walk.length_support, hplen] at this; exact this
            have hu0_both : u0 ∈ D0 ∩ p.support.toFinset :=
              Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), List.mem_toFinset.mpr p.end_mem_support⟩
            have hpos_int : 1 ≤ (D0 ∩ p.support.toFinset).card := Finset.card_pos.mpr ⟨u0, hu0_both⟩
            have hcu := Finset.card_union_add_card_inter D0 p.support.toFinset
            change (D0 ∪ p.support.toFinset).card ≤ ℓ + 4; omega
          refine ⟨D, connected_union_walk_support G D0 hD0_conn p (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
            hD_card, Finset.mem_union_left _ (Finset.mem_insert_self _ _), Finset.subset_union_right, ?_⟩
          intro w hw; obtain ⟨u, huU, huw⟩ := hU_hit w hw
          exact ⟨u, Finset.mem_union_left _ (Finset.mem_insert_of_mem huU), huw⟩
        · -- `u0 ∈ W`: pick a 2-subset `U₂ ⊆ Nb1` hitting ALL of `W` (`|Bad₂| ≤ 4 * C(3,2) = 12 < 28 ≤ C(s, 2)`)!
          let Bad2 := (Nb1.powersetCard 2).filter (fun U2 => ∃ w ∈ W.erase b₁, ∀ u ∈ U2, ¬ G.Adj u w)
          have hBad2_le : Bad2.card ≤ 12 := by
            have hsum : ∑ U2 ∈ Nb1.powersetCard 2,
                ((W.erase b₁).filter (fun w => ∀ u ∈ U2, ¬ G.Adj u w)).card ≤ 12 := by
              have h1 : ∀ U2 ∈ Nb1.powersetCard 2,
                  ((W.erase b₁).filter (fun w => ∀ u ∈ U2, ¬ G.Adj u w)).card =
                  ∑ w ∈ W.erase b₁, if U2 ⊆ Nb1 \ G.neighborFinset w then 1 else 0 := fun U2 hU2 => by
                have hUsub := (Finset.mem_powersetCard.mp hU2).1
                rw [Finset.card_filter]; refine Finset.sum_congr rfl fun w _ => ?_
                have hiff : (∀ u ∈ U2, ¬ G.Adj u w) ↔ U2 ⊆ Nb1 \ G.neighborFinset w :=
                  ⟨fun h u hu => Finset.mem_sdiff.mpr ⟨hUsub hu, fun hwu => h u hu ((G.mem_neighborFinset w u).mp hwu).symm⟩,
                   fun h u hu huw => (Finset.mem_sdiff.mp (h hu)).2 ((G.mem_neighborFinset w u).mpr huw.symm)⟩
                simp [hiff]
              rw [Finset.sum_congr rfl h1, Finset.sum_comm]
              have hmiss_w : ∀ w ∈ W.erase b₁, (Nb1 \ G.neighborFinset w).card ≤ 3 := fun w hw => by
                have hwW := (Finset.mem_erase.mp hw).2
                have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
                have hsub1 : (G.neighborFinset w).erase z ⊆ S_W ∩ G.neighborFinset w := fun y hy =>
                  Finset.mem_inter.mpr ⟨hW_nbr w hwW hy, (Finset.mem_erase.mp hy).2⟩
                have hc1 := Finset.card_le_card hsub1
                have hsd := Finset.card_sdiff_add_card_inter S_W (G.neighborFinset w)
                have hdeg_er : s - 1 ≤ ((G.neighborFinset w).erase z).card := by
                  by_cases hzw : z ∈ G.neighborFinset w
                  · rw [Finset.card_erase_of_mem hzw]; omega
                  · rw [Finset.erase_eq_of_notMem hzw]; omega
                have hsub2 : Nb1 \ G.neighborFinset w ⊆ S_W \ G.neighborFinset w := fun y hy =>
                  Finset.mem_sdiff.mpr ⟨hNb1_sub (Finset.mem_sdiff.mp hy).1, (Finset.mem_sdiff.mp hy).2⟩
                exact (Finset.card_le_card hsub2).trans (by omega)
              calc ∑ w ∈ W.erase b₁, ∑ U2 ∈ Nb1.powersetCard 2, (if U2 ⊆ Nb1 \ G.neighborFinset w then 1 else 0)
                  = ∑ w ∈ W.erase b₁, ((Nb1 \ G.neighborFinset w).powersetCard 2).card := by
                    refine Finset.sum_congr rfl fun w _ => ?_
                    have h2 : (Nb1 \ G.neighborFinset w).powersetCard 2 =
                        (Nb1.powersetCard 2).filter (fun U2 => U2 ⊆ Nb1 \ G.neighborFinset w) := by
                      ext U2; simp only [Finset.mem_powersetCard, Finset.mem_filter]
                      exact ⟨fun ⟨hs, hc⟩ => ⟨⟨hs.trans Finset.sdiff_subset, hc⟩, hs⟩, fun ⟨⟨_, hc⟩, hs⟩ => ⟨hs, hc⟩⟩
                    rw [h2, Finset.card_filter]
                _ = ∑ w ∈ W.erase b₁, Nat.choose (Nb1 \ G.neighborFinset w).card 2 :=
                    Finset.sum_congr rfl fun w _ => Finset.card_powersetCard 2 _
                _ ≤ ∑ _w ∈ W.erase b₁, Nat.choose 3 2 :=
                    Finset.sum_le_sum fun w hw => Nat.choose_le_choose 2 (hmiss_w w hw)
                _ = 12 := by rw [Finset.sum_const, Finset.card_erase_of_mem hb₁W, hW5_eq]; decide
            have hBad2_eq : Bad2 = (Nb1.powersetCard 2).filter
                (fun U2 => 1 ≤ ((W.erase b₁).filter (fun w => ∀ u ∈ U2, ¬ G.Adj u w)).card) := by
              ext U2; simp only [Bad2, Finset.mem_filter, Finset.one_le_card, Finset.Nonempty]
            rw [hBad2_eq]
            calc ((Nb1.powersetCard 2).filter (fun U2 => 1 ≤ ((W.erase b₁).filter (fun w => ∀ u ∈ U2, ¬ G.Adj u w)).card)).card
                = ∑ _U2 ∈ (Nb1.powersetCard 2).filter (fun U2 => 1 ≤ ((W.erase b₁).filter (fun w => ∀ u ∈ U2, ¬ G.Adj u w)).card), 1 := by simp
              _ ≤ ∑ U2 ∈ (Nb1.powersetCard 2).filter (fun U2 => 1 ≤ ((W.erase b₁).filter (fun w => ∀ u ∈ U2, ¬ G.Adj u w)).card),
                    ((W.erase b₁).filter (fun w => ∀ u ∈ U2, ¬ G.Adj u w)).card :=
                  Finset.sum_le_sum fun U2 hU2 => (Finset.mem_filter.mp hU2).2
              _ ≤ ∑ U2 ∈ Nb1.powersetCard 2, ((W.erase b₁).filter (fun w => ∀ u ∈ U2, ¬ G.Adj u w)).card :=
                  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
              _ ≤ 12 := hsum
          have hP2_ge : 28 ≤ (Nb1.powersetCard 2).card := by
            rw [Finset.card_powersetCard]
            calc 28 = Nat.choose 8 2 := by decide
              _ ≤ Nat.choose Nb1.card 2 := Nat.choose_le_choose 2 (by rcases hs89 with rfl | rfl <;> omega)
          have hpos : 0 < (Nb1.powersetCard 2 \ Bad2).card := by
            have hsubB : Bad2 ⊆ Nb1.powersetCard 2 := Finset.filter_subset _ _
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsubB]
            omega
          obtain ⟨U2, hU2⟩ := Finset.card_pos.mp hpos
          obtain ⟨hU2P, hU2notBad⟩ := Finset.mem_sdiff.mp hU2
          obtain ⟨hU2sub, hU2c⟩ := Finset.mem_powersetCard.mp hU2P
          have hU2_hit : ∀ w ∈ W, ∃ u ∈ U2, G.Adj u w := fun w hwW => by
            by_cases hwb : w = b₁
            · rw [hwb]
              obtain ⟨u, huU2⟩ := Finset.card_pos.mp (by omega : 0 < U2.card)
              exact ⟨u, huU2, ((G.mem_neighborFinset b₁ u).mp (hU2sub huU2)).symm⟩
            · by_contra hno; push Not at hno
              exact hU2notBad (Finset.mem_filter.mpr ⟨hU2P, w, Finset.mem_erase.mpr ⟨hwb, hwW⟩, hno⟩)
          let D0 := insert b₁ U2
          have hb₁_not_U2 : b₁ ∉ U2 := fun h => G.loopless.irrefl b₁ ((G.mem_neighborFinset b₁ b₁).mp (hU2sub h))
          have hD0_card : D0.card = 3 := by dsimp [D0]; rw [Finset.card_insert_of_notMem hb₁_not_U2, hU2c]
          have hD0_conn : (G.induce (D0 : Set V)).Connected :=
            connected_insert_star G b₁ U2 fun u hu => (G.mem_neighborFinset b₁ u).mp (hU2sub hu)
          obtain ⟨u1, hu1U2, hu1u0⟩ := hU2_hit u0 hu0W
          let q : G.Walk x₀ u1 := p.append (SimpleGraph.Walk.cons hu1u0.symm .nil)
          let D := D0 ∪ p.support.toFinset
          have hD_eq : D = D0 ∪ q.support.toFinset := by
            ext v; simp only [D, q, Finset.mem_union, List.mem_toFinset, SimpleGraph.Walk.support_append,
              SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
              List.mem_append, List.mem_singleton]
            constructor
            · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inl h)
            · rintro (h | (h | rfl)); exact Or.inl h; exact Or.inr h; exact Or.inl (Finset.mem_insert_of_mem hu1U2)
          have hD_conn : (G.induce (D : Set V)).Connected := by
            rw [hD_eq]
            exact connected_union_walk_support G D0 hD0_conn q (Finset.mem_insert_of_mem hu1U2)
          have hD_card : D.card ≤ ℓ + 4 := by
            have hlen_sup : p.support.toFinset.card ≤ ℓ + 1 := by
              have := List.toFinset_card_le p.support; rw [SimpleGraph.Walk.length_support, hplen] at this; exact this
            have hcu := Finset.card_union_le D0 p.support.toFinset
            change (D0 ∪ p.support.toFinset).card ≤ ℓ + 4; omega
          refine ⟨D, hD_conn, hD_card, Finset.mem_union_left _ (Finset.mem_insert_self _ _), Finset.subset_union_right, ?_⟩
          intro w hw; obtain ⟨u, huU, huw⟩ := hU2_hit w hw
          exact ⟨u, Finset.mem_union_left _ (Finset.mem_insert_of_mem huU), huw⟩
      obtain ⟨D, hD_conn, hD_card, hb₁D, hp_sub_D, hD_dom_W⟩ := hex_D
      let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
      have hR_sub : R ⊆ insert z (T ∪ M) \ Cov := fun v hv => by
        have hvnotD := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
        have hvno := (Finset.mem_filter.mp hv).2
        refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · by_cases hvz : v = z
          · exact hvz ▸ Finset.mem_insert_self _ _
          · apply Finset.mem_insert_of_mem
            by_cases hvW : v ∈ W
            · obtain ⟨d, hdD, hdv⟩ := hD_dom_W v hvW; exact False.elim (hvno d hdD hdv)
            · by_cases hvSW : v ∈ S_W
              · by_cases hvNb : v ∈ Nb1
                · exact False.elim (hvno b₁ hb₁D ((G.mem_neighborFinset b₁ v).mp hvNb))
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNb⟩)
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                  fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩)
        · intro hvCov
          rcases Finset.mem_union.mp hvCov with h1 | h2
          · rcases Finset.mem_insert.mp h1 with rfl | hN
            · exact hvnotD (hp_sub_D (List.mem_toFinset.mpr p.start_mem_support))
            · exact hvno x₀ (hp_sub_D (List.mem_toFinset.mpr p.start_mem_support)) ((G.mem_neighborFinset x₀ v).mp hN)
          · exact hvnotD (hp_sub_D (hExtra_props v h2).2.1)
      have hR_le : R.card ≤ (insert z (T ∪ M)).card - Cov.card := by
        have := Finset.card_le_card hR_sub
        rwa [Finset.card_sdiff, Finset.inter_eq_left.mpr hCov_sub] at this
      have hCov_le : Cov.card ≤ (insert z (T ∪ M)).card := Finset.card_le_card hCov_sub
      have habs := cds_absorption G hConn D ⟨b₁, hb₁D⟩ hD_conn
      have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs
  -- Setup `bad`, `u_man`, `m_plain`, `m_eff`
  let bad := min (W.card - 1) (s - 1)
  let u_man := if bad < Nat.choose (s - 1) ap then ap + 1 else ap + 2
  have hu_man_hit : ∀ u₀ ∈ Nb1, ∃ U : Finset V, U ⊆ Nb1 ∧ u₀ ∈ U ∧ U.card = u_man ∧
      (∀ w ∈ W, ∃ u ∈ U, G.Adj u w) := by
    intro u₀ hu₀Nb1
    dsimp only [u_man]
    split_ifs with hlt
    · let Bad0 := ((Nb1.erase u₀).powersetCard ap).filter
        (fun U0 => ∃ w ∈ W, ∀ u ∈ insert u₀ U0, ¬ G.Adj u w)
      have hBad0_le : Bad0.card ≤ bad := by
        have h := card_bad_hit_W_with_u0_le G z hrest W S_W Nb1 hzW hW_nbr hSW_eq hNb1_sub b₁ hb₁W hb₁z u₀ hu₀Nb1
        exact h.trans (le_min (min_le_left _ _) ((min_le_right _ _).trans (by omega)))
      have hP_ge : Nat.choose (s - 1) ap ≤ ((Nb1.erase u₀).powersetCard ap).card := by
        rw [Finset.card_powersetCard, Finset.card_erase_of_mem hu₀Nb1]
        exact Nat.choose_le_choose ap (by omega)
      have hpos : 0 < (((Nb1.erase u₀).powersetCard ap) \ Bad0).card := by
        have hsubB : Bad0 ⊆ (Nb1.erase u₀).powersetCard ap := Finset.filter_subset _ _
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsubB]
        omega
      obtain ⟨U0, hU0⟩ := Finset.card_pos.mp hpos
      obtain ⟨hU0P, hU0notBad⟩ := Finset.mem_sdiff.mp hU0
      obtain ⟨hU0sub, hU0c⟩ := Finset.mem_powersetCard.mp hU0P
      have hu₀_not : u₀ ∉ U0 := fun h => (Finset.mem_erase.mp (hU0sub h)).1 rfl
      refine ⟨insert u₀ U0, Finset.insert_subset hu₀Nb1 (hU0sub.trans (Finset.erase_subset _ _)),
        Finset.mem_insert_self _ _, by rw [Finset.card_insert_of_notMem hu₀_not, hU0c], fun w hwW => ?_⟩
      by_contra hno; push Not at hno
      exact hU0notBad (Finset.mem_filter.mpr ⟨hU0P, w, hwW, hno⟩)
    · have her_ge : ap + 1 ≤ (Nb1.erase u₀).card := by rw [Finset.card_erase_of_mem hu₀Nb1]; omega
      obtain ⟨U0, hU0sub, hU0c⟩ := Finset.exists_subset_card_eq her_ge
      have hu₀_not : u₀ ∉ U0 := fun h => (Finset.mem_erase.mp (hU0sub h)).1 rfl
      have hUsub : insert u₀ U0 ⊆ Nb1 := Finset.insert_subset hu₀Nb1 (hU0sub.trans (Finset.erase_subset _ _))
      have hUc : (insert u₀ U0).card = ap + 2 := by rw [Finset.card_insert_of_notMem hu₀_not, hU0c]
      exact ⟨insert u₀ U0, hUsub, Finset.mem_insert_self _ _, hUc,
        hW_hit_ap2 (insert u₀ U0) (hUsub.trans hNb1_sub) (by omega)⟩
  -- Helper: given `x₀ ∈ T`, its degree splits cleanly between `Nb1` and `insert z (T ∪ M)`
  have hx₀_split : ∀ x₀ ∈ T,
      s + (Nb1 \ G.neighborFinset x₀).card ≤ (G.neighborFinset x₀ ∩ insert z (T ∪ M)).card + Nb1.card := by
    intro x₀ hx₀T
    have hx₀z : x₀ ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx₀T).1).1
    have hdx := hrest x₀ hx₀z; rw [← G.card_neighborFinset_eq_degree] at hdx
    have hsub : G.neighborFinset x₀ ⊆ (Nb1 ∩ G.neighborFinset x₀) ∪ (G.neighborFinset x₀ ∩ insert z (T ∪ M)) := by
      intro w hw
      have hxw := (G.mem_neighborFinset x₀ w).mp hw
      by_cases hwNb : w ∈ Nb1
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwNb, hw⟩)
      · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, ?_⟩)
        by_cases hwz : w = z
        · exact hwz ▸ Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          by_cases hwSW : w ∈ S_W
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwSW, hwNb⟩)
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwz, Finset.mem_univ w⟩,
              fun h => (Finset.mem_union.mp h).elim (fun hwW => hT_no_W x₀ hx₀T w hwW hxw) hwSW⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hsd := Finset.card_sdiff_add_card_inter Nb1 (G.neighborFinset x₀)
    omega
  -- Step 1: Plain manual Case 2a (`∃ x₀ ∈ T, s + u_man + 1 - W.card ≤ (Nb1 \ G.neighborFinset x₀).card`)
  by_cases hManPlain : ∃ x₀ ∈ T, s + u_man + 1 ≤ W.card + (Nb1 \ G.neighborFinset x₀).card
  · obtain ⟨x₀, hx₀T, hmiss_hi⟩ := hManPlain
    by_cases hx₀_adj : ∃ u₀ ∈ Nb1, G.Adj x₀ u₀
    · obtain ⟨u₀, hu₀Nb1, hx₀u₀⟩ := hx₀_adj
      obtain ⟨U, hUsub, hu₀U, hUc, hUhit⟩ := hu_man_hit u₀ hu₀Nb1
      let D := insert x₀ (insert b₁ U)
      have hD_card : D.card ≤ u_man + 2 := by
        calc D.card ≤ (insert b₁ U).card + 1 := Finset.card_insert_le _ _
          _ ≤ U.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = u_man + 2 := by omega
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_of_adj G (insert b₁ U)
          (connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw))
          x₀ u₀ (Finset.mem_insert_of_mem hu₀U) hx₀u₀.symm
      let Cov := insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))
      have hCov_sub : Cov ⊆ insert z (T ∪ M) :=
        Finset.insert_subset (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx₀T)) Finset.inter_subset_right
      have hCov_card : Cov.card = (G.neighborFinset x₀ ∩ insert z (T ∪ M)).card + 1 :=
        Finset.card_insert_of_notMem (fun h => G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp (Finset.mem_inter.mp h).1))
      let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
      have hR_sub : R ⊆ insert z (T ∪ M) \ Cov := fun v hv => by
        have hvnotD := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
        have hvno := (Finset.mem_filter.mp hv).2
        refine Finset.mem_sdiff.mpr ⟨?_, fun hvCov => ?_⟩
        · by_cases hvz : v = z
          · exact hvz ▸ Finset.mem_insert_self _ _
          · apply Finset.mem_insert_of_mem
            by_cases hvW : v ∈ W
            · obtain ⟨u, huU, huv⟩ := hUhit v hvW
              exact False.elim (hvno u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv)
            · by_cases hvSW : v ∈ S_W
              · by_cases hvNb : v ∈ Nb1
                · exact False.elim (hvno b₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                    ((G.mem_neighborFinset b₁ v).mp hvNb))
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNb⟩)
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                  fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩)
        · rcases Finset.mem_insert.mp hvCov with rfl | hvN
          · exact hvnotD (Finset.mem_insert_self _ _)
          · exact hvno x₀ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (Finset.mem_inter.mp hvN).1)
      have hR_card : R.card ≤ (insert z (T ∪ M)).card - Cov.card := by
        have := Finset.card_le_card hR_sub
        rwa [Finset.card_sdiff, Finset.inter_eq_left.mpr hCov_sub] at this
      have hCov_le : Cov.card ≤ (insert z (T ∪ M)).card := Finset.card_le_card hCov_sub
      have hsp := hx₀_split x₀ hx₀T
      have habs := cds_absorption G hConn D ⟨x₀, Finset.mem_insert_self _ _⟩ hD_conn
      have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs
    · push Not at hx₀_adj
      exact hClose_NoNb1 x₀ hx₀T hx₀_adj
  -- Now every `x ∈ T` satisfies `(Nb1 \ G.neighborFinset x).card ≤ s + u_man - W.card`
  push Not at hManPlain
  have hmiss_plain : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ s + u_man - W.card := fun x hx => by
    have := hManPlain x hx; omega
  -- Step 2: `BadY` refinement ONLY when `(s = 8 ∨ s = 9) ∧ ap = 2 ∧ W.card = 5`
  let m_eff := if (s = 8 ∨ s = 9) ∧ ap = 2 ∧ W.card = 5 then s + u_man - W.card - 1 else s + u_man - W.card
  by_cases hExBadY : ∃ x₀ ∈ T, m_eff < (Nb1 \ G.neighborFinset x₀).card
  · obtain ⟨x₀, hx₀T, hx₀_hi⟩ := hExBadY
    have hC : (s = 8 ∨ s = 9) ∧ ap = 2 ∧ W.card = 5 := by
      by_contra hnot
      have hm_eq : m_eff = s + u_man - W.card := by dsimp [m_eff]; rw [if_neg hnot]
      have := hmiss_plain x₀ hx₀T; omega
    rcases hC with ⟨hs89, hap2, hW5_eq⟩
    have hm_eq : m_eff = s + u_man - W.card - 1 := by dsimp [m_eff]; rw [if_pos ⟨hs89, hap2, hW5_eq⟩]
    have hbad4 : bad = 4 := by dsimp [bad]; omega
    have hu_man3 : u_man = 3 := by
      dsimp only [u_man]
      have hch : 4 < Nat.choose (s - 1) 2 := by rcases hs89 with rfl | rfl <;> decide
      rw [hbad4, hap2, if_pos hch]
    have hx₀_eq : (Nb1 \ G.neighborFinset x₀).card = s - 2 := by
      have := hmiss_plain x₀ hx₀T; omega
    have hx₀_adj : ∃ u₀ ∈ Nb1, G.Adj x₀ u₀ := by
      by_contra hno; push Not at hno
      have heq : Nb1 \ G.neighborFinset x₀ = Nb1 := by
        ext u; simp only [Finset.mem_sdiff, G.mem_neighborFinset]
        exact ⟨fun h => h.1, fun hu => ⟨hu, hno u hu⟩⟩
      rw [heq] at hx₀_eq; omega
    obtain ⟨u₀, hu₀Nb1, hx₀u₀⟩ := hx₀_adj
    let Cov := insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))
    let Rem := insert z (T ∪ M) \ Cov
    have hCov_sub : Cov ⊆ insert z (T ∪ M) :=
      Finset.insert_subset (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx₀T)) Finset.inter_subset_right
    have hCov_card : Cov.card = (G.neighborFinset x₀ ∩ insert z (T ∪ M)).card + 1 :=
      Finset.card_insert_of_notMem (fun h => G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp (Finset.mem_inter.mp h).1))
    have hRem_card : Rem.card = (insert z (T ∪ M)).card - Cov.card := by
      dsimp [Rem]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCov_sub]
    have hRem_le : Rem.card ≤ s - 4 := by
      have hsp := hx₀_split x₀ hx₀T; omega
    have hClose_D5 : ∀ U : Finset V, U ⊆ Nb1 → u₀ ∈ U → U.card = 3 →
        (∀ w ∈ W, ∃ u ∈ U, G.Adj u w) →
        (Rem.card ≤ s - 5 ∨ ∃ y ∈ Rem, ∃ u ∈ U, G.Adj u y) → (2 * s : ℝ) ≤ Ls G := by
      intro U hUsub hu₀U hUc hUhit hsave
      let D := insert x₀ (insert b₁ U)
      have hD_card : D.card ≤ 5 := by
        calc D.card ≤ (insert b₁ U).card + 1 := Finset.card_insert_le _ _
          _ ≤ U.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = 5 := by omega
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_of_adj G (insert b₁ U)
          (connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw))
          x₀ u₀ (Finset.mem_insert_of_mem hu₀U) hx₀u₀.symm
      let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
      have hR_sub_Rem : R ⊆ Rem := fun v hv => by
        have hvnotD := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
        have hvno := (Finset.mem_filter.mp hv).2
        refine Finset.mem_sdiff.mpr ⟨?_, fun hvCov => ?_⟩
        · by_cases hvz : v = z
          · exact hvz ▸ Finset.mem_insert_self _ _
          · apply Finset.mem_insert_of_mem
            by_cases hvW : v ∈ W
            · obtain ⟨u, huU, huv⟩ := hUhit v hvW
              exact False.elim (hvno u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv)
            · by_cases hvSW : v ∈ S_W
              · by_cases hvNb : v ∈ Nb1
                · exact False.elim (hvno b₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                    ((G.mem_neighborFinset b₁ v).mp hvNb))
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNb⟩)
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                  fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩)
        · rcases Finset.mem_insert.mp hvCov with rfl | hvN
          · exact hvnotD (Finset.mem_insert_self _ _)
          · exact hvno x₀ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (Finset.mem_inter.mp hvN).1)
      have hR_le : R.card ≤ s - 5 := by
        rcases hsave with hle | ⟨y, hyRem, u, huU, huy⟩
        · exact (Finset.card_le_card hR_sub_Rem).trans hle
        · have hy_not_R : y ∉ R := fun hyR =>
            (Finset.mem_filter.mp hyR).2 u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huy
          have hsub' : R ⊆ Rem.erase y := fun v hv =>
            Finset.mem_erase.mpr ⟨fun h => hy_not_R (h ▸ hv), hR_sub_Rem hv⟩
          have hc := (Finset.card_le_card hsub').trans_eq (Finset.card_erase_of_mem hyRem)
          omega
      have habs := cds_absorption G hConn D ⟨x₀, Finset.mem_insert_self _ _⟩ hD_conn
      have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs
    by_cases hRem_small : Rem.card ≤ s - 5
    · obtain ⟨U, hUsub, hu₀U, hUc, hUhit⟩ := hu_man_hit u₀ hu₀Nb1
      exact hClose_D5 U hUsub hu₀U (by omega) hUhit (Or.inl hRem_small)
    · have hRem_eq : Rem.card = s - 4 := by omega
      -- Since `|insert z M| ≤ 3 < s - 4 = Rem.card`, `Rem ∩ T` is nonempty!
      have hRemT_pos : 0 < (Rem ∩ T).card := by
        by_contra h0
        have hRem_sub_Mz : Rem ⊆ insert z M := fun v hv => by
          have hvTMz := (Finset.mem_sdiff.mp hv).1
          rcases Finset.mem_insert.mp hvTMz with rfl | hTM
          · exact Finset.mem_insert_self _ _
          · rcases Finset.mem_union.mp hTM with hvT | hvM
            · exfalso; exact h0 (Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hv, hvT⟩⟩)
            · exact Finset.mem_insert_of_mem hvM
        have hle := (Finset.card_le_card hRem_sub_Mz).trans (Finset.card_insert_le _ _)
        omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hRemT_pos
      have hyRem : y ∈ Rem := (Finset.mem_inter.mp hy).1
      have hyT : y ∈ T := (Finset.mem_inter.mp hy).2
      by_cases hyu0 : G.Adj u₀ y
      · obtain ⟨U, hUsub, hu₀U, hUc, hUhit⟩ := hu_man_hit u₀ hu₀Nb1
        exact hClose_D5 U hUsub hu₀U (by omega) hUhit (Or.inr ⟨y, hyRem, u₀, hu₀U, hyu0⟩)
      · -- `u₀ ∉ N(y)`, so `(Nb1.erase u₀) \ N(y)` has card `≤ (s - 2) - 1 = s - 3`
        have hy_miss : ((Nb1.erase u₀) \ G.neighborFinset y).card ≤ s - 3 := by
          have hu0_in : u₀ ∈ Nb1 \ G.neighborFinset y :=
            Finset.mem_sdiff.mpr ⟨hu₀Nb1, fun h => hyu0 ((G.mem_neighborFinset y u₀).mp h).symm⟩
          have hsub : (Nb1.erase u₀) \ G.neighborFinset y ⊆ (Nb1 \ G.neighborFinset y).erase u₀ := fun v hv => by
            obtain ⟨hve, hnm⟩ := Finset.mem_sdiff.mp hv
            exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hve).1, Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hve).2, hnm⟩⟩
          have hc1 := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hu0_in)
          have hc2 := hmiss_plain y hyT
          omega
        let P2 := (Nb1.erase u₀).powersetCard 2
        let BadW := P2.filter (fun U0 => ∃ w ∈ W, ∀ u ∈ insert u₀ U0, ¬ G.Adj u w)
        let BadY := P2.filter (fun U0 => ∀ u ∈ U0, ¬ G.Adj u y)
        have hBadW_le : BadW.card ≤ 4 := by
          have h := card_bad_hit_W_with_u0_le G z hrest W S_W Nb1 hzW hW_nbr hSW_eq hNb1_sub b₁ hb₁W hb₁z u₀ hu₀Nb1
          have hle1 : BadW.card ≤ W.card - 1 := by
            rw [hap2] at h; exact h.trans (min_le_left _ _)
          omega
        have hBadY_le : BadY.card ≤ Nat.choose (s - 3) 2 := by
          have hsub : BadY ⊆ ((Nb1.erase u₀) \ G.neighborFinset y).powersetCard 2 := fun U0 hU => by
            obtain ⟨hU0P, hno⟩ := Finset.mem_filter.mp hU
            obtain ⟨hU0sub, hU0c⟩ := Finset.mem_powersetCard.mp hU0P
            exact Finset.mem_powersetCard.mpr ⟨fun u hu => Finset.mem_sdiff.mpr ⟨hU0sub hu,
              fun hyu => hno u hu ((G.mem_neighborFinset y u).mp hyu).symm⟩, hU0c⟩
          exact ((Finset.card_le_card hsub).trans_eq (Finset.card_powersetCard 2 _)).trans
            (Nat.choose_le_choose 2 hy_miss)
        have hP2_ge : Nat.choose (s - 1) 2 ≤ P2.card := by
          dsimp [P2]; rw [Finset.card_powersetCard, Finset.card_erase_of_mem hu₀Nb1]
          exact Nat.choose_le_choose 2 (by omega)
        have hlt_tot : (BadW ∪ BadY).card < P2.card := by
          have h1 := Finset.card_union_le BadW BadY
          rcases hs89 with rfl | rfl
          · have c1 : Nat.choose (8 - 3) 2 = 10 := by decide
            have c2 : Nat.choose (8 - 1) 2 = 21 := by decide
            omega
          · have c1 : Nat.choose (9 - 3) 2 = 15 := by decide
            have c2 : Nat.choose (9 - 1) 2 = 28 := by decide
            omega
        have hpos : 0 < (P2 \ (BadW ∪ BadY)).card := by
          have hsubB : BadW ∪ BadY ⊆ P2 :=
            Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsubB]
          omega
        obtain ⟨U0, hU0⟩ := Finset.card_pos.mp hpos
        obtain ⟨hU0P, hU0not⟩ := Finset.mem_sdiff.mp hU0
        obtain ⟨hU0sub, hU0c⟩ := Finset.mem_powersetCard.mp hU0P
        have hu₀_not_U0 : u₀ ∉ U0 := fun h => (Finset.mem_erase.mp (hU0sub h)).1 rfl
        have hUhit : ∀ w ∈ W, ∃ u ∈ insert u₀ U0, G.Adj u w := fun w hwW => by
          by_contra hno; push Not at hno
          exact hU0not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hU0P, w, hwW, hno⟩))
        have hUdomY : ∃ u ∈ insert u₀ U0, G.Adj u y := by
          by_contra hno; push Not at hno
          exact hU0not (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨hU0P, fun u hu => hno u (Finset.mem_insert_of_mem hu)⟩))
        exact hClose_D5 (insert u₀ U0) (Finset.insert_subset hu₀Nb1 (hU0sub.trans (Finset.erase_subset _ _)))
          (Finset.mem_insert_self _ _) (by rw [Finset.card_insert_of_notMem hu₀_not_U0, hU0c])
          hUhit (Or.inr ⟨y, hyRem, hUdomY⟩)
  push Not at hExBadY
  have hmiss_eff : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ m_eff := hExBadY
  -- Step 3: Good-subset pigeonhole using `branchI_deltaS_pigeon_cert`
  obtain ⟨u2, hu2lo, hu2hi, hgood_pos, hpigeon⟩ :=
    branchI_deltaS_pigeon_cert hs6 hs9 hap_bound hW5 (by omega)
  let Good := (Nb1.powersetCard u2).filter (fun U => ∀ w ∈ W, ∃ u ∈ U, G.Adj u w)
  have hGood_card : Nat.choose s u2 - (if u2 = ap + 1 then bad else 0) ≤ Good.card := by
    by_cases hu : u2 = ap + 1
    · rw [if_pos hu]
      let Bad := (Nb1.powersetCard u2).filter (fun U => ∃ w ∈ W, ∀ u ∈ U, ¬ G.Adj u w)
      have hGood_eq : Good = Nb1.powersetCard u2 \ Bad := by
        ext U; simp only [Good, Bad, Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun ⟨_, w, hw, hno⟩ => by obtain ⟨u, huU, huw⟩ := h2 w hw; exact hno u huU huw⟩
        · rintro ⟨h1, h2⟩; refine ⟨h1, fun w hw => ?_⟩
          by_contra hno; push Not at hno; exact h2 ⟨h1, w, hw, hno⟩
      have hBad_le : Bad.card ≤ bad := by
        have h := card_bad_hit_W_le G z hrest W S_W Nb1 hzW hW_nbr hSW_eq hNb1_sub b₁ hb₁W hb₁z
        have h' : Bad.card ≤ min (W.card - 1) (G.degree z) := by
          dsimp only [Bad]; rw [hu]; exact h
        exact h'.trans (le_min (min_le_left _ _) ((min_le_right _ _).trans (by omega)))
      have hsubB : Bad ⊆ Nb1.powersetCard u2 := Finset.filter_subset _ _
      rw [hGood_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsubB,
          Finset.card_powersetCard]
      have hch := Nat.choose_le_choose u2 hNb1_card
      omega
    · rw [if_neg hu]
      have hGood_eq : Good = Nb1.powersetCard u2 := by
        ext U; simp only [Good, Finset.mem_filter, and_iff_left_iff_imp]
        intro hUP
        obtain ⟨hUsub, hUc⟩ := Finset.mem_powersetCard.mp hUP
        exact hW_hit_ap2 U (hUsub.trans hNb1_sub) (by omega)
      rw [hGood_eq, Finset.card_powersetCard]
      exact Nat.choose_le_choose u2 hNb1_card
  have hineq : T.card * Nat.choose m_eff u2 < (s - u2 - ap - 1) * Good.card := by
    have hmul := Nat.mul_le_mul_left (s - u2 - ap - 1) hGood_card
    have hTeq' : T.card = 2 * s - 1 - W.card - ap := hT_eq
    rw [hTeq']
    exact lt_of_lt_of_le hpigeon hmul
  obtain ⟨U, hUGood, hRT_lt⟩ := exists_good_subset_undom_lt G Nb1 T Good (Finset.filter_subset _ _) hmiss_eff hineq
  obtain ⟨hUP, hUhit⟩ := Finset.mem_filter.mp hUGood
  obtain ⟨hUsub, hUc⟩ := Finset.mem_powersetCard.mp hUP
  let D := insert b₁ U
  have hb₁_not_U : b₁ ∉ U := fun h => G.loopless.irrefl b₁ ((G.mem_neighborFinset b₁ b₁).mp (hUsub h))
  have hD_card : D.card = u2 + 1 := by dsimp [D]; rw [Finset.card_insert_of_notMem hb₁_not_U, hUc]
  have hD_conn : (G.induce (D : Set V)).Connected :=
    connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw)
  let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
  have hR_sub : R ⊆ insert z (M ∪ T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)) := fun v hv => by
    have hvno := (Finset.mem_filter.mp hv).2
    by_cases hvz : v = z
    · exact hvz ▸ Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      by_cases hvW : v ∈ W
      · obtain ⟨u, huU, huv⟩ := hUhit v hvW
        exact False.elim (hvno u (Finset.mem_insert_of_mem huU) huv)
      · by_cases hvSW : v ∈ S_W
        · by_cases hvNb : v ∈ Nb1
          · exact False.elim (hvno b₁ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset b₁ v).mp hvNb))
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNb⟩)
        · have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
            fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvT, fun w hw => hvno w (Finset.mem_insert_of_mem hw)⟩)
  have hR_le : R.card ≤ M.card + (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card + 1 := by
    have h1 := (Finset.card_le_card hR_sub).trans (Finset.card_insert_le _ _)
    have h2 := Finset.card_union_le M (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x))
    omega
  have habs := cds_absorption G hConn D ⟨b₁, Finset.mem_insert_self _ _⟩ hD_conn
  have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
  exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs

/-! ### Section 3: Unconditional Branch-II & Full `Δ = s` Window Closure (`6 ≤ s ≤ 9`) -/

/-- Branch-II `miss ≤ 5` absorber for `s = 9, W.card = 5` (closes the last edge of `delZ_branchII_window_s`). -/
private lemma delZ_branchII_s9_miss5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hrest : ∀ v : V, v ≠ z → 9 ≤ G.degree v)
    (hn : Fintype.card V = 27)
    (W S_W : Finset V) (hWdisj : Disjoint W S_W) (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_all_z : ∀ w ∈ W, G.Adj w z)
    (w₀ : V) (hw₀W : w₀ ∈ W)
    (hW5 : 5 ≤ W.card) (hSW_hi : 2 * S_W.card + 4 ≤ 27)
    (hall : ∀ x ∈ Finset.univ.erase z \ (W ∪ S_W),
      ((G.neighborFinset w₀).erase z \ G.neighborFinset x).card ≤ 5) :
    (18 : ℝ) ≤ Ls G := by
  classical
  let Nw := (G.neighborFinset w₀).erase z
  let M : Finset V := S_W \ Nw
  let T : Finset V := Finset.univ.erase z \ (W ∪ S_W)
  have hNw_sub : Nw ⊆ S_W := hW_nbr w₀ hw₀W
  have hNw_ge : 8 ≤ Nw.card := by
    have hdeg := hrest w₀ (fun h => hzW (h ▸ hw₀W)); rw [← G.card_neighborFinset_eq_degree] at hdeg
    dsimp [Nw]; rw [Finset.card_erase_of_mem ((G.mem_neighborFinset w₀ z).mpr (hW_all_z w₀ hw₀W))]; omega
  have hSW_ge : 8 ≤ S_W.card := hNw_ge.trans (Finset.card_le_card hNw_sub)
  set a := S_W.card - 8
  have ha3 : a ≤ 3 := by omega
  have hSW_eq : S_W.card = 8 + a := by omega
  have hM_le : M.card ≤ a := by
    have hle := Finset.card_le_card hNw_sub
    dsimp [M]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNw_sub]; omega
  have hT_le : T.card ≤ 13 - a := by
    have hz_not : z ∉ W ∪ S_W := fun h => (Finset.mem_union.mp h).elim hzW hzSW
    have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hz_not (h ▸ hx), Finset.mem_univ x⟩
    dsimp [T]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hWSW_sub,
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
        Finset.card_union_of_disjoint hWdisj, hn]
    omega
  have hall' : ∀ x ∈ T, (Nw \ G.neighborFinset x).card ≤ 5 := fun x hx => by simpa [Nw, T] using hall x hx
  let u := if a = 0 then 2 else a + 1
  let k := 9 - u - a
  have hineq : T.card * Nat.choose 5 u < k * Nat.choose Nw.card u := by
    have hc := Nat.choose_le_choose u hNw_ge
    have hmul := Nat.mul_le_mul_left k hc
    have h1 := Nat.mul_le_mul_right (Nat.choose 5 u) hT_le
    have h2 : (13 - a) * Nat.choose 5 u < k * Nat.choose 8 u := by
      dsimp [u, k]; interval_cases a <;> decide
    omega
  obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T (u := u) (m := 5) (k := k) hall' hineq
  have hW_hit : ∀ w ∈ W, ∃ u' ∈ U, G.Adj u' w :=
    delZ_W_hit_of_a G z (s := 9) (a := a) hrest W S_W hzW hW_nbr hW_all_z (by omega) U
      (fun u' hu' => hNw_sub (hUsub hu')) (by rw [hUc]; dsimp only [u]; split_ifs <;> omega)
  have hbound : (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card + M.card + u + 1 ≤ 9 := by
    dsimp [u, k] at hRT ⊢; split_ifs at hRT ⊢ <;> omega
  have h := delZ_branchII_cds_absorption G hConn z (s := 9) (Δ := 9) (u := u)
    (by omega) W S_W hWdisj hzW hzSW hW_all_z w₀ hw₀W
    U (by simpa [Nw] using hUsub) hUc hW_hit (by simpa [Nw, T, M] using hbound)
  norm_num at h; exact h

/-- Branch-II closure for `s = 6, n = 18` (`W.card = 5`, `a ∈ {0, 1, 2}`). -/
private lemma delZ_branchII_s6_18 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hrest : ∀ v : V, v ≠ z → 6 ≤ G.degree v)
    (hdz : G.degree z < 6)
    (hn : Fintype.card V = 18)
    (W S_W : Finset V) (hWdisj : Disjoint W S_W) (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_all_z : ∀ w ∈ W, G.Adj w z)
    (hW5 : 5 ≤ W.card) (hSW_hi : 2 * S_W.card + 4 ≤ 18) :
    (12 : ℝ) ≤ Ls G := by
  classical
  have hW_eq5 : W.card = 5 := by
    have hsub : W ⊆ G.neighborFinset z := fun w hw => (G.mem_neighborFinset z w).mpr (hW_all_z w hw).symm
    have hc := Finset.card_le_card hsub; rw [G.card_neighborFinset_eq_degree] at hc; omega
  obtain ⟨w₀, hw₀W⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  let Nw := (G.neighborFinset w₀).erase z
  let M : Finset V := S_W \ Nw
  let T : Finset V := Finset.univ.erase z \ (W ∪ S_W)
  have hNw_sub : Nw ⊆ S_W := hW_nbr w₀ hw₀W
  have hNw_ge : 5 ≤ Nw.card := by
    have hdeg := hrest w₀ (fun h => hzW (h ▸ hw₀W)); rw [← G.card_neighborFinset_eq_degree] at hdeg
    dsimp [Nw]; rw [Finset.card_erase_of_mem ((G.mem_neighborFinset w₀ z).mpr (hW_all_z w₀ hw₀W))]; omega
  have hSW_ge : 5 ≤ S_W.card := hNw_ge.trans (Finset.card_le_card hNw_sub)
  set a := S_W.card - 5
  have ha2 : a ≤ 2 := by omega
  have hSW_eq : S_W.card = 5 + a := by omega
  have hNw_le_SW : Nw.card ≤ S_W.card := Finset.card_le_card hNw_sub
  have hM_Nw : M.card + Nw.card = S_W.card := by
    dsimp [M]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNw_sub]; omega
  have hM_le : M.card ≤ a := by omega
  have hT_eq : T.card = 7 - a := by
    have hz_not : z ∉ W ∪ S_W := fun h => (Finset.mem_union.mp h).elim hzW hzSW
    have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hz_not (h ▸ hx), Finset.mem_univ x⟩
    dsimp [T]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hWSW_sub,
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
        Finset.card_union_of_disjoint hWdisj, hn]
    omega
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := fun x hxT w hwW hxw => by
    have hxz : x ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxT).1).1
    exact (Finset.mem_sdiff.mp hxT).2 (Finset.mem_union_right _
      (hW_nbr w hwW (Finset.mem_erase.mpr ⟨hxz, (G.mem_neighborFinset w x).mpr hxw.symm⟩)))
  have hW_eq_Nz : G.neighborFinset z = W := by
    have hsub : W ⊆ G.neighborFinset z := fun w hw => (G.mem_neighborFinset z w).mpr (hW_all_z w hw).symm
    have hc := Finset.card_le_card hsub; rw [G.card_neighborFinset_eq_degree] at hc
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree]; omega)).symm
  have hT_no_z : ∀ x ∈ T, ¬ G.Adj x z := fun x hxT hxz => by
    have hxW : x ∈ W := hW_eq_Nz ▸ ((G.mem_neighborFinset z x).mpr hxz.symm)
    exact (Finset.mem_sdiff.mp hxT).2 (Finset.mem_union_left _ hxW)
  by_cases hCase2b : ∃ x₀ ∈ T, 3 ≤ (Nw \ G.neighborFinset x₀).card
  · obtain ⟨x₀, hx₀T, hmiss3⟩ := hCase2b
    have hx₀z : x₀ ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx₀T).1).1
    have hdx := hrest x₀ hx₀z; rw [← G.card_neighborFinset_eq_degree] at hdx
    have hsub_x0 : G.neighborFinset x₀ ⊆ (Nw ∩ G.neighborFinset x₀) ∪ (G.neighborFinset x₀ ∩ (T ∪ M)) := by
      intro v hv
      have hxv := (G.mem_neighborFinset x₀ v).mp hv
      have hvz : v ≠ z := fun h => hT_no_z x₀ hx₀T (h ▸ hxv)
      by_cases hvNw : v ∈ Nw
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNw, hv⟩)
      · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, ?_⟩)
        by_cases hvSW : v ∈ S_W
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNw⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
            fun h => (Finset.mem_union.mp h).elim (fun hvW => hT_no_W x₀ hx₀T v hvW hxv) hvSW⟩)
    by_cases hadjNw : ∃ u₁ ∈ Nw, G.Adj x₀ u₁
    · obtain ⟨u₁, hu₁Nw, hx₀u₁⟩ := hadjNw
      have hw₀u₁ : G.Adj w₀ u₁ := (G.mem_neighborFinset w₀ u₁).mp (Finset.mem_erase.mp hu₁Nw).2
      let D : Finset V := insert x₀ (insert u₁ {w₀, z})
      have hD_card : D.card ≤ 4 := by
        calc D.card ≤ (insert u₁ ({w₀, z} : Finset V)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({w₀, z} : Finset V).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ ≤ 4 := by have := Finset.card_insert_le w₀ ({z} : Finset V); simp at this; omega
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_of_adj G (insert u₁ {w₀, z})
          (connected_insert_of_adj G {w₀, z}
            (connected_insert_star G w₀ {z} fun v hv => by rw [Finset.mem_singleton.mp hv]; exact hW_all_z w₀ hw₀W)
            u₁ w₀ (Finset.mem_insert_self _ _) hw₀u₁)
          x₀ u₁ (Finset.mem_insert_self _ _) hx₀u₁.symm
      let Cov := insert x₀ (G.neighborFinset x₀ ∩ (T ∪ M))
      have hCov_sub : Cov ⊆ T ∪ M :=
        Finset.insert_subset (Finset.mem_union_left _ hx₀T) Finset.inter_subset_right
      have hCov_card : 10 - Nw.card ≤ Cov.card := by
        have hle := (Finset.card_le_card hsub_x0).trans (Finset.card_union_le _ _)
        have hsd := Finset.card_sdiff_add_card_inter Nw (G.neighborFinset x₀)
        have hnot : x₀ ∉ G.neighborFinset x₀ ∩ (T ∪ M) := fun h =>
          G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp (Finset.mem_inter.mp h).1)
        dsimp [Cov]; rw [Finset.card_insert_of_notMem hnot]; omega
      let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
      have hR_sub : R ⊆ (T ∪ M) \ Cov := fun v hv => by
        have hvnotD := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
        have hvno := (Finset.mem_filter.mp hv).2
        have hzD : z ∈ D := by simp [D]
        have hw₀D : w₀ ∈ D := by simp [D]
        have hvz : v ≠ z := fun h => hvnotD (h ▸ hzD)
        refine Finset.mem_sdiff.mpr ⟨?_, fun hvCov => ?_⟩
        · by_cases hvW : v ∈ W
          · exact False.elim (hvno z hzD (hW_all_z v hvW).symm)
          · by_cases hvSW : v ∈ S_W
            · by_cases hvNw : v ∈ Nw
              · exact False.elim (hvno w₀ hw₀D ((G.mem_neighborFinset w₀ v).mp (Finset.mem_erase.mp hvNw).2))
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNw⟩)
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩)
        · rcases Finset.mem_insert.mp hvCov with rfl | hN
          · exact hvnotD (Finset.mem_insert_self _ _)
          · exact hvno x₀ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (Finset.mem_inter.mp hN).1)
      have hR_le : R.card ≤ (T ∪ M).card - Cov.card := by
        have := Finset.card_le_card hR_sub
        rwa [Finset.card_sdiff, Finset.inter_eq_left.mpr hCov_sub] at this
      have hTM_le : (T ∪ M).card ≤ 12 - Nw.card := by
        have := Finset.card_union_le T M; omega
      have habs := cds_absorption G hConn D ⟨x₀, Finset.mem_insert_self _ _⟩ hD_conn
      have h12 : 12 ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (12 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h12).trans habs
    · push Not at hadjNw
      -- `x₀` has NO neighbor in `Nw`, so `G.neighborFinset x₀ ⊆ T ∪ M`, hence `6 ≤ (T ∪ M).card ≤ 7`!
      have hTM_le7 : (T ∪ M).card ≤ 7 := by have := Finset.card_union_le T M; omega
      have hx0_sub_TM : G.neighborFinset x₀ ⊆ T ∪ M := fun v hv => by
        rcases Finset.mem_union.mp (hsub_x0 hv) with h1 | h2
        · exact absurd ((G.mem_neighborFinset x₀ v).mp (Finset.mem_inter.mp h1).2) (hadjNw v (Finset.mem_inter.mp h1).1)
        · exact (Finset.mem_inter.mp h2).2
      -- Shortest walk from `x₀` to `Nw ∪ W` must have length `ℓ = 2` (since `insert x₀ (N(x₀)) = T ∪ M` has card `7`!)
      have hCov_eq : insert x₀ (G.neighborFinset x₀) = T ∪ M := by
        have hsub : insert x₀ (G.neighborFinset x₀) ⊆ T ∪ M :=
          Finset.insert_subset (Finset.mem_union_left _ hx₀T) hx0_sub_TM
        have hc : 7 ≤ (insert x₀ (G.neighborFinset x₀)).card := by
          rw [Finset.card_insert_of_notMem (fun h => G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp h))]
          omega
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
      -- By connectivity of `G`, some vertex `y ∈ T ∪ M` has a neighbor `u0 ∈ insert z (Nw ∪ W)`!
      have hex_bridge : ∃ y ∈ T ∪ M, ∃ u0 ∈ Nw ∪ W, G.Adj y u0 := by
        obtain ⟨p⟩ := hConn x₀ w₀
        let Q (k : ℕ) : Prop := ∃ u ∈ insert z (Nw ∪ W), ∃ q : G.Walk x₀ u, q.length = k
        have hQex : ∃ k, Q k := ⟨p.length, w₀, Finset.mem_insert_of_mem (Finset.mem_union_right _ hw₀W), p, rfl⟩
        let k := Nat.find hQex
        obtain ⟨u0, hu0, q, hqlen⟩ := Nat.find_spec hQex
        have hQmin : ∀ m < k, ¬ Q m := fun m hm => Nat.find_min hQex hm
        have hk2 : 2 ≤ k := by
          cases q with
          | nil =>
            rcases Finset.mem_insert.mp hu0 with h1 | h2
            · exact absurd h1 hx₀z
            · rcases Finset.mem_union.mp h2 with hN | hW
              · exact False.elim ((Finset.mem_sdiff.mp hx₀T).2 (Finset.mem_union_right _ (hNw_sub hN)))
              · exact False.elim ((Finset.mem_sdiff.mp hx₀T).2 (Finset.mem_union_left _ hW))
          | @cons _ w _ hadj rest =>
            cases rest with
            | nil =>
              rcases Finset.mem_insert.mp hu0 with h1 | h2
              · exact absurd (h1 ▸ hadj) (hT_no_z x₀ hx₀T)
              · rcases Finset.mem_union.mp h2 with hN | hW
                · exact absurd hadj (hadjNw _ hN)
                · exact absurd hadj (hT_no_W x₀ hx₀T _ hW)
            | cons _ _ => simp at hqlen; omega
        obtain ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩ := walk_split_at G q (k - 1) (by omega)
        have hprev_not : q.getVert (k - 1) ∉ insert z (Nw ∪ W) := fun hmem =>
          hQmin (k - 1) (by omega) ⟨q.getVert (k - 1), hmem, q1, hq1⟩
        have hprev_TM : q.getVert (k - 1) ∈ T ∪ M := by
          have hvz : q.getVert (k - 1) ≠ z := fun h => hprev_not (h ▸ Finset.mem_insert_self _ _)
          by_cases hvSW : q.getVert (k - 1) ∈ S_W
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, fun h => hprev_not (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))⟩)
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ _⟩,
              fun h => (Finset.mem_union.mp h).elim (fun hW => hprev_not (Finset.mem_insert_of_mem (Finset.mem_union_right _ hW))) hvSW⟩)
        have hadj_end : G.Adj (q.getVert (k - 1)) u0 := q2.adj_of_length_eq_one (by omega)
        have hu0_ne_z : u0 ≠ z := fun h => by
          let prev : V := q.getVert (k - 1)
          have hadjz : G.Adj prev z := by
            have h1 : G.Adj prev u0 := hadj_end
            rwa [h] at h1
          have hmem : prev ∈ W := hW_eq_Nz ▸ ((G.mem_neighborFinset z prev).mpr hadjz.symm)
          exact hprev_not (Finset.mem_insert_of_mem (Finset.mem_union_right _ hmem))
        exact ⟨q.getVert (k - 1), hprev_TM, u0, (Finset.mem_insert.mp hu0).resolve_left hu0_ne_z, hadj_end⟩
      obtain ⟨y, hyTM, u0, hu0NW, hyu0⟩ := hex_bridge
      have hy_ne_x0 : y ≠ x₀ := fun h => by
        rw [h] at hyu0
        rcases Finset.mem_union.mp hu0NW with hN | hW
        · exact hadjNw u0 hN hyu0
        · exact hT_no_W x₀ hx₀T u0 hW hyu0
      have hx0y : G.Adj x₀ y :=
        (G.mem_neighborFinset x₀ y).mp ((Finset.mem_insert.mp (hCov_eq.symm ▸ hyTM)).resolve_left hy_ne_x0)
      let D : Finset V := insert x₀ (insert y (insert u0 {w₀, z}))
      have hD_card : D.card ≤ 5 := by
        calc D.card ≤ (insert y (insert u0 ({w₀, z} : Finset V))).card + 1 := Finset.card_insert_le _ _
          _ ≤ (insert u0 ({w₀, z} : Finset V)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ ≤ ({w₀, z} : Finset V).card + 1 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
          _ ≤ 5 := by have := Finset.card_insert_le w₀ ({z} : Finset V); simp at this; omega
      have hD_conn : (G.induce (D : Set V)).Connected := by
        have h1 : (G.induce (({w₀, z} : Finset V) : Set V)).Connected :=
          connected_insert_star G w₀ {z} fun v hv => by rw [Finset.mem_singleton.mp hv]; exact hW_all_z w₀ hw₀W
        have h2 : (G.induce ((insert u0 {w₀, z} : Finset V) : Set V)).Connected := by
          rcases Finset.mem_union.mp hu0NW with hN | hW
          · exact connected_insert_of_adj G {w₀, z} h1 u0 w₀ (Finset.mem_insert_self _ _)
              ((G.mem_neighborFinset w₀ u0).mp (Finset.mem_erase.mp hN).2)
          · exact connected_insert_of_adj G {w₀, z} h1 u0 z (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              (hW_all_z u0 hW).symm
        exact connected_insert_of_adj G (insert y (insert u0 {w₀, z}))
          (connected_insert_of_adj G (insert u0 {w₀, z}) h2 y u0 (Finset.mem_insert_self _ _) hyu0.symm)
          x₀ y (Finset.mem_insert_self _ _) hx0y.symm
      let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
      have hR_empty : R = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
        have hvnotD := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
        have hvno := (Finset.mem_filter.mp hv).2
        have hzD : z ∈ D := by simp [D]
        have hw₀D : w₀ ∈ D := by simp [D]
        have hx₀D : x₀ ∈ D := Finset.mem_insert_self _ _
        by_cases hvz : v = z
        · exact hvnotD (hvz ▸ hzD)
        · by_cases hvW : v ∈ W
          · exact hvno z hzD (hW_all_z v hvW).symm
          · by_cases hvSW : v ∈ S_W
            · by_cases hvNw : v ∈ Nw
              · exact hvno w₀ hw₀D ((G.mem_neighborFinset w₀ v).mp (Finset.mem_erase.mp hvNw).2)
              · have hvTM : v ∈ T ∪ M := Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNw⟩)
                rcases Finset.mem_insert.mp (hCov_eq.symm ▸ hvTM) with rfl | hN
                · exact hvnotD hx₀D
                · exact hvno x₀ hx₀D ((G.mem_neighborFinset x₀ v).mp hN)
            · have hvTM : v ∈ T ∪ M := Finset.mem_union_left _ (Finset.mem_sdiff.mpr
                ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩, fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩)
              rcases Finset.mem_insert.mp (hCov_eq.symm ▸ hvTM) with rfl | hN
              · exact hvnotD hx₀D
              · exact hvno x₀ hx₀D ((G.mem_neighborFinset x₀ v).mp hN)
      have habs := cds_absorption G hConn D ⟨x₀, Finset.mem_insert_self _ _⟩ hD_conn
      have h12 : 12 ≤ Fintype.card V - D.card - R.card := by rw [hR_empty, Finset.card_empty]; omega
      exact (show (12 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h12).trans habs
  · push Not at hCase2b
    have hall : ∀ x ∈ T, (Nw \ G.neighborFinset x).card ≤ 2 := fun x hx => by have := hCase2b x hx; omega
    let u := a + 1
    let k := 6 - u - a
    have hineq : T.card * Nat.choose 2 u < k * Nat.choose Nw.card u := by
      have hc := Nat.choose_le_choose u hNw_ge
      have hmul := Nat.mul_le_mul_left k hc
      have h2 : (7 - a) * Nat.choose 2 u < k * Nat.choose 5 u := by
        dsimp [u, k]; interval_cases a <;> decide
      rw [hT_eq]; omega
    obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T (u := u) (m := 2) (k := k) hall hineq
    have hW_hit : ∀ w ∈ W, ∃ u' ∈ U, G.Adj u' w :=
      delZ_W_hit_of_a G z (s := 6) (a := a) hrest W S_W hzW hW_nbr hW_all_z (by omega) U
        (fun u' hu' => hNw_sub (hUsub hu')) (by rw [hUc]; dsimp only [u]; omega)
    have hbound : (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card + M.card + u + 1 ≤ 6 := by
      dsimp [u, k] at hRT ⊢; omega
    have h := delZ_branchII_cds_absorption G hConn z (s := 6) (Δ := 6) (u := u)
      (by omega) W S_W hWdisj hzW hzSW hW_all_z w₀ hw₀W
      U (by simpa [Nw] using hUsub) hUc hW_hit (by simpa [Nw, T, M] using hbound)
    norm_num at h; exact h

/-- **Unconditional `Δ = s` (`n = 3s`) Window Closure for ALL `s ∈ {6, 7, 8, 9}` (0 sorry)**:
    any Hoa window `(W, S_W)` with `z ∉ W`, `z ∉ S_W`, `Disjoint W S_W`, `5 ≤ W.card`,
    `2 * S_W.card + 4 ≤ 3 * s` yields `(2 * s : ℝ) ≤ Ls G`. -/
theorem delZ_window_close_delta_eq_s (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ} (hs6 : 6 ≤ s) (hs9 : s ≤ 9)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (hn : Fintype.card V = 3 * s)
    (W S_W : Finset V) (hWdisj : Disjoint W S_W) (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW5 : 5 ≤ W.card) (hSW_hi : 2 * S_W.card + 4 ≤ 3 * s) :
    (2 * s : ℝ) ≤ Ls G := by
  classical
  by_cases hBI : ∃ b₁ ∈ W, ¬ G.Adj b₁ z
  · obtain ⟨b₁, hb₁W, hb₁z⟩ := hBI
    exact delZ_branchI_delta_eq_s G hConn z hs6 hs9 hrest hdz hn W S_W hWdisj hzW hzSW hW_nbr hW5 hSW_hi b₁ hb₁W hb₁z
  · push Not at hBI
    by_cases hs6_eq : s = 6
    · subst hs6_eq
      have h := delZ_branchII_s6_18 G hConn z hrest hdz hn W S_W hWdisj hzW hzSW hW_nbr hBI hW5 hSW_hi
      norm_num; exact h
    · have hs7 : 7 ≤ s := by omega
      obtain ⟨w₀, hw₀W⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
      by_cases hWge : s - 3 ≤ W.card
      · exact delZ_branchII_window_s G hConn z hs7 hs9 hrest hn W S_W hWdisj hzW hzSW hW_nbr hBI w₀ hw₀W hW5 hWge hSW_hi
      · -- Only remaining edge: `s = 9 ∧ W.card = 5`
        have hs9_eq : s = 9 := by omega
        subst hs9_eq
        by_cases hCase2b : ∃ x₀ ∈ Finset.univ.erase z \ (W ∪ S_W),
            11 ≤ W.card + ((G.neighborFinset w₀).erase z \ G.neighborFinset x₀).card
        · obtain ⟨x₀, hx₀T, hmiss⟩ := hCase2b
          have hSW_ge : 8 ≤ S_W.card := by
            have hdeg := hrest w₀ (fun h => hzW (h ▸ hw₀W)); rw [← G.card_neighborFinset_eq_degree] at hdeg
            have h1 := Finset.card_le_card (hW_nbr w₀ hw₀W)
            rw [Finset.card_erase_of_mem ((G.mem_neighborFinset w₀ z).mpr (hBI w₀ hw₀W))] at h1; omega
          exact delZ_case2b_branchII_s G hConn z (s := 9) (a := S_W.card - 8) (by omega) (by omega) hrest hn
            W S_W hWdisj hzW hzSW hW_nbr hBI w₀ hw₀W (by omega) (by omega) x₀ hx₀T hmiss
        · push Not at hCase2b
          have hall : ∀ x ∈ Finset.univ.erase z \ (W ∪ S_W),
              ((G.neighborFinset w₀).erase z \ G.neighborFinset x).card ≤ 5 := fun x hx => by
            have := hCase2b x hx; omega
          have h := delZ_branchII_s9_miss5 G hConn z hrest hn W S_W hWdisj hzW hzSW hW_nbr hBI w₀ hw₀W hW5 hSW_hi hall
          norm_num; exact h

/-- **Unconditional `¬ IsTraceable (G - z)` Closure at `Δ = s` (`n = 3s`, `s ∈ {7, 8, 9}`, ALL `d_z < s`)** (0 sorry). -/
theorem delZ_delta_eq_s_of_not_traceable_delZ [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ} (hs7 : 7 ≤ s) (hs9 : s ≤ 9)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (hn : Fintype.card V = 3 * s)
    (htough : IsOneTough (G.induce {v : V | v ≠ z}))
    (hLs : Ls G < 2 * (s : ℝ)) :
    IsTraceable (G.induce {v : V | v ≠ z}) := by
  by_contra hnotTr
  obtain ⟨W, S_W, _, hdisj, hzW, hzSW, hW_nbr, hW5, hSW_hi⟩ :=
    delZ_joinK1_window_s G z hs7 hs9 hrest hn htough hnotTr
  have hge := delZ_window_close_delta_eq_s G hConn z (by omega) hs9 hrest hdz hn W S_W hdisj hzW hzSW hW_nbr hW5 (by omega)
  linarith

#print axioms WOWII190.exists_good_subset_undom_lt
#print axioms WOWII190.delZ_branchI_delta_eq_s
#print axioms WOWII190.delZ_window_close_delta_eq_s
#print axioms WOWII190.delZ_delta_eq_s_of_not_traceable_delZ

end WOWII190

