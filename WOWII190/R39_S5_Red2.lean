import WOWII190.R38_S5_red2_close

set_option maxHeartbeats 1000000

/-!
# `R39_S5_Red2.lean` — Unconditional closure of `S5_k5_red2_d5hard` and `sock_k5_red2` (0 sorry)

Closes the final remaining sub-socket `S5_k5_red2_d5hard` of `S5_k5_sock_nobig_allbad6_red2`
(`Δ = 5`, fibre sizes `(4, 1, 1, 1, 1, 1)`, `∀ s ∈ S, |N(s) ∩ M| ≤ 6`), thereby unconditionally
proving `S5_k5_sock_nobig_allbad6_red2` (`S5_k5_sock_nobig_allbad6_red2_proved`).

## Proof outline (10 lines, no `hno_fib` needed)
Let `W := fib i1` (`|W| = 4`), `U := ⋃_{j ≠ i1} fib j` (`|U| = 5`), `M := W ∪ U` (`|M| = 9`).
For `w ∈ W`, set `a(w) := |N(w) ∩ S|` and `b(w) := a(w) + [z ~ w]`.
1. Every `u ∈ U` has `a(u) = 5` if `¬ z ~ u` and `a(u) = 4` if `z ~ u` (by `hdegS_lb` + `hnohub`),
   so `∑_{u ∈ U} a(u) = 25 - q` where `q := |N(z) ∩ U|`.
2. Double-counting `S`–`M` edges with `d_M(s) ≤ 6` gives
   `∑_{w ∈ W} b(w) = ∑_{s ∈ S} d_M(s) - 25 + (q + t) ≤ 30 - 25 + 4 = 9`
   (where `t := |N(z) ∩ W|`, `q + t ≤ deg z ≤ 4`), while every `b(w) ≥ 2` (`hdegS_lb`).
   Hence `∑_{s ∈ S} d_M(s) ≥ 29`, `|S6| ≥ 4` (where `S6 := {s ∈ S : d_M(s) = 6}`),
   at most one `w ∈ W` has `b(w) ≥ 3`, and EVERY `w ∈ W` satisfies `a(w) + 2 ≤ |S6|`
   (if `∑ b(w) ≤ 8`, all `a(w) ≤ b(w) ≤ 2` and `|S6| ≥ 4`; if `∑ b(w) = 9`, then `∑ d_M = 30`,
   so `|S6| = 5` and all `a(w) ≤ b(w) ≤ 3`).
3. No `w ∈ W` is adjacent to any `u ∈ U`: otherwise `|N(u) ∩ S6| ≥ |S6| - 1 > a(w)` yields
   `s ∈ N(u) ∩ S6` with `¬ s ~ w`, and `D = {u, s}` covers `≥ 12` vertices (`5 + 6 + 1` if `¬ z ~ u`,
   `4 + 6 + 1 + 1` if `z ~ u`), contradicting `hLs < 10`.
4. Thus `|insert w (N(w) ∩ W)| ≥ 6 - b(w)` for every `w ∈ W` (since `deg(w) ≥ 5` and `N(w) ∩ U = ∅`).
5. Since `∑_{s ∈ S6} |N(s) ∩ W| ≤ ∑_{w ∈ W} a(w) ≤ 9 < 3 * |S6|`, some `s ∈ S6` has
   `1 ≤ |N(s) ∩ W| ≤ 2`. Since at most one `w ∈ W` has `b(w) ≥ 3`, some `w ∈ N(s) ∩ W` satisfies
   `|N(s) ∩ W| + b(w) ≤ 4`.
6. Pick `u0 ∈ U` with `¬ z ~ u0` (`q ≤ 4 < 5`), so `N(u0) ⊇ S`. Then `D = {u0, s, w}` is connected
   (`u0 ~ s ~ w`) and its closed neighbourhood contains the disjoint union
   `S ⊔ (N(s) ∩ U) ⊔ insert w (N(w) ∩ W)` of size `≥ 5 + (6 - |N(s) ∩ W|) + (6 - b(w)) ≥ 13`,
   so `|D| + |R(D)| ≤ 3 + 2 = 5 = Δ`, contradicting `hLs < 10`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Unconditional proof of `S5_k5_red2_d5hard`** (0 sorry). -/
theorem S5_k5_red2_d5hard_proved (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (Δ : ℕ) (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7)
    (hn : Fintype.card V = 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    S5_k5_red2_d5hard G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno := by
  classical
  intro hΔ7' fib hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb hfull_of_S5
    hS_sub_cov hbig hzw_pos hnohub hΔ6 hnot1 hnot2b hnot3 hΔeq5 hle6
  -- ## 0. Cardinality & fibre classification `(4, 1, 1, 1, 1, 1)`
  have hcardV : Fintype.card V = 15 := by rw [hn, hΔeq5]
  have hsum9 : ∑ i : Fin 6, (fib i).card = 9 := by
    have h := hsum_fib; rw [hΔeq5] at h; simpa using h
  let M : Finset V := Finset.univ.biUnion fib
  have hM_notZS : ∀ v ∈ M, v ≠ z ∧ v ∉ S := by
    intro v hv
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
    have hnot := Finset.disjoint_left.mp hdisj_zS
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvi⟩)
    simp only [Finset.mem_insert] at hnot
    exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩
  let BIdx : Finset (Fin 6) := Finset.univ.filter (fun i => 2 ≤ (fib i).card)
  let SIdx : Finset (Fin 6) := Finset.univ.filter (fun i => (fib i).card = 1)
  have hBunion : BIdx ∪ SIdx = Finset.univ := by
    ext i
    simp only [BIdx, SIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := hfib_pos i; omega
  have hBdisj : Disjoint BIdx SIdx := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [BIdx, SIdx, Finset.mem_filter] at h1 h2; omega
  have hBS6 : BIdx.card + SIdx.card = 6 := by
    have h := congrArg Finset.card hBunion
    rw [Finset.card_union_of_disjoint hBdisj, Finset.card_univ, Fintype.card_fin] at h; omega
  have hSsum : ∑ i ∈ SIdx, (fib i).card = SIdx.card := by
    calc ∑ i ∈ SIdx, (fib i).card = ∑ _i ∈ SIdx, (1 : ℕ) :=
          Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2)
      _ = SIdx.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hBsum : ∑ i ∈ BIdx, (fib i).card = BIdx.card + 3 := by
    have hsplit : ∑ i ∈ BIdx, (fib i).card + ∑ i ∈ SIdx, (fib i).card = 9 := by
      rw [← Finset.sum_union hBdisj, hBunion]; exact hsum9
    omega
  have hnotall3 : ¬ ∀ i : Fin 6, (fib i).card ≤ 3 := fun hall => hnot2b ⟨hΔeq5, hall⟩
  push Not at hnotall3
  obtain ⟨i1, hi1gt⟩ := hnotall3
  have hi1card : (fib i1).card = 4 := by have := hbig i1; omega
  have hi1B : i1 ∈ BIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i1, by omega⟩
  have hBeq : BIdx = {i1} := by
    have hsp := Finset.add_sum_erase BIdx (fun i => (fib i).card) hi1B
    have hge : 2 * (BIdx.card - 1) ≤ ∑ i ∈ BIdx.erase i1, (fib i).card := by
      calc 2 * (BIdx.card - 1) = ∑ _i ∈ BIdx.erase i1, (2 : ℕ) := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hi1B, Nat.mul_comm]
        _ ≤ ∑ i ∈ BIdx.erase i1, (fib i).card :=
            Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2)
    have h1 : 1 ≤ BIdx.card := Finset.card_pos.mpr ⟨i1, hi1B⟩
    have hcard1 : BIdx.card = 1 := by omega
    have herase : BIdx.erase i1 = ∅ :=
      Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem hi1B]; omega)
    ext j; simp only [Finset.mem_singleton]
    constructor
    · intro hj; by_contra hne
      have : j ∈ BIdx.erase i1 := Finset.mem_erase.mpr ⟨hne, hj⟩
      rw [herase] at this; exact Finset.notMem_empty j this
    · rintro rfl; exact hi1B
  have hother : ∀ j : Fin 6, j ≠ i1 → (fib j).card = 1 := by
    intro j hj
    have hmem : j ∈ BIdx ∪ SIdx := by rw [hBunion]; exact Finset.mem_univ j
    rcases Finset.mem_union.mp hmem with h | h
    · rw [hBeq, Finset.mem_singleton] at h; exact absurd h hj
    · exact (Finset.mem_filter.mp h).2
  -- Partition `M = W ⊔ U`
  let W : Finset V := fib i1
  let J : Finset (Fin 6) := Finset.univ.erase i1
  let U : Finset V := J.biUnion fib
  have hWcard : W.card = 4 := hi1card
  have hJcard : J.card = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i1), Finset.card_univ, Fintype.card_fin]
  have hUcard : U.card = 5 := by
    rw [Finset.card_biUnion (hfib_disj.subset (Finset.subset_univ J))]
    calc ∑ j ∈ J, (fib j).card = ∑ _j ∈ J, (1 : ℕ) :=
          Finset.sum_congr rfl (fun j hj => hother j (Finset.mem_erase.mp hj).1)
      _ = J.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ = 5 := hJcard
  have hDisjWU : Disjoint W U := by
    rw [Finset.disjoint_left]; intro v hvW hvU
    obtain ⟨j, hjJ, hvj⟩ := Finset.mem_biUnion.mp hvU
    have hjne : j ≠ i1 := (Finset.mem_erase.mp hjJ).1
    exact (Finset.disjoint_left.mp (hfib_disj (Finset.mem_univ i1) (Finset.mem_univ j) hjne.symm)) hvW hvj
  have hM_eq_WU : M = W ∪ U := by
    ext v; simp only [M, W, U, J, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_erase]
    constructor
    · rintro ⟨i, hvi⟩
      by_cases hi : i = i1
      · exact Or.inl (hi ▸ hvi)
      · exact Or.inr ⟨i, ⟨hi, trivial⟩, hvi⟩
    · rintro (h | ⟨i, _, hvi⟩)
      · exact ⟨i1, h⟩
      · exact ⟨i, hvi⟩
  have hW_sub_M : W ⊆ M := by rw [hM_eq_WU]; exact Finset.subset_union_left
  have hU_sub_M : U ⊆ M := by rw [hM_eq_WU]; exact Finset.subset_union_right
  -- ## 1. Degree into `S` for `U` and `W`, and double counting `S`–`M`
  let a : V → ℕ := fun v => (G.neighborFinset v ∩ S).card
  let b : V → ℕ := fun w => a w + if G.Adj z w then 1 else 0
  let dM : V → ℕ := fun s => (G.neighborFinset s ∩ M).card
  have ha_le5 : ∀ v : V, a v ≤ 5 := fun v =>
    (Finset.card_le_card Finset.inter_subset_right).trans (le_of_eq hScard)
  have hu_a : ∀ u ∈ U, a u + (if G.Adj z u then 1 else 0) = 5 := by
    intro u hu
    obtain ⟨j, hjJ, huj⟩ := Finset.mem_biUnion.mp hu
    have hj1 : (fib j).card = 1 := hother j (Finset.mem_erase.mp hjJ).1
    have hlb := hdegS_lb j u huj
    rw [hj1] at hlb
    by_cases hzu : G.Adj z u
    · simp only [hzu, ↓reduceIte]
      have hge4 : 4 ≤ a u := hlb.1
      have hne5 : a u ≠ 5 := fun h5 =>
        hnohub ⟨j, hj1, u, huj, hfull_of_S5 u h5, hzu⟩
      have := ha_le5 u; omega
    · simp only [hzu, ↓reduceIte, add_zero]
      have hge5 : 5 ≤ a u := hlb.2 hzu
      have := ha_le5 u; omega
  have hw_b : ∀ w ∈ W, 2 ≤ b w := by
    intro w hw
    have hlb := hdegS_lb i1 w hw
    rw [hi1card] at hlb
    dsimp only [b, a]
    by_cases hzw : G.Adj z w
    · simp only [hzw, ↓reduceIte]; have := hlb.1; omega
    · simp only [hzw, ↓reduceIte, add_zero]; have := hlb.2 hzw; omega
  let q : ℕ := (G.neighborFinset z ∩ U).card
  let t : ℕ := (G.neighborFinset z ∩ W).card
  have hqt_le4 : q + t ≤ 4 := by
    have hdisj_qt : Disjoint (G.neighborFinset z ∩ U) (G.neighborFinset z ∩ W) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hDisjWU.symm
    have hsub : (G.neighborFinset z ∩ U) ∪ (G.neighborFinset z ∩ W) ⊆ G.neighborFinset z :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_qt, G.card_neighborFinset_eq_degree] at hc
    omega
  have hsum_zu : ∑ u ∈ U, (if G.Adj z u then (1 : ℕ) else 0) = q := by
    dsimp only [q]
    rw [← Finset.card_filter]
    congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_inter, G.mem_neighborFinset, and_comm]
  have hsum_zw : ∑ w ∈ W, (if G.Adj z w then (1 : ℕ) else 0) = t := by
    dsimp only [t]
    rw [← Finset.card_filter]
    congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_inter, G.mem_neighborFinset, and_comm]
  have hsum_aU : ∑ u ∈ U, a u + q = 25 := by
    calc ∑ u ∈ U, a u + q
        = ∑ u ∈ U, a u + ∑ u ∈ U, (if G.Adj z u then 1 else 0) := by rw [hsum_zu]
      _ = ∑ u ∈ U, (a u + if G.Adj z u then 1 else 0) := (Finset.sum_add_distrib).symm
      _ = ∑ _u ∈ U, (5 : ℕ) := Finset.sum_congr rfl hu_a
      _ = 25 := by rw [Finset.sum_const, hUcard, smul_eq_mul]
  have hsum_bW : ∑ w ∈ W, b w = ∑ w ∈ W, a w + t := by
    dsimp only [b]; rw [Finset.sum_add_distrib, hsum_zw]
  have hsum_bW_ge8 : 8 ≤ ∑ w ∈ W, b w := by
    calc 8 = ∑ _w ∈ W, (2 : ℕ) := by rw [Finset.sum_const, hWcard, smul_eq_mul]
      _ ≤ ∑ w ∈ W, b w := Finset.sum_le_sum hw_b
  -- Double counting `∑_{s ∈ S} dM s = ∑_{v ∈ M} a v`
  have hdouble : ∑ s ∈ S, dM s = ∑ w ∈ W, a w + ∑ u ∈ U, a u := by
    have hdc : ∑ s ∈ S, dM s = ∑ v ∈ M, a v := by
      have h1 : ∀ s ∈ S, dM s = ∑ v ∈ M, (if G.Adj s v then 1 else 0) := fun s _ => by
        dsimp only [dM]; rw [← Finset.card_filter]; congr 1; ext v
        simp only [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset, and_comm]
      have h2 : ∀ v ∈ M, a v = ∑ s ∈ S, (if G.Adj s v then 1 else 0) := fun v _ => by
        dsimp only [a]; rw [← Finset.card_filter]; congr 1; ext s
        simp only [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset, and_comm]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, ← Finset.sum_congr rfl h2]
    rw [hdc, hM_eq_WU, Finset.sum_union hDisjWU]
  have hsum_dM_le30 : ∑ s ∈ S, dM s ≤ 30 := by
    calc ∑ s ∈ S, dM s ≤ ∑ _s ∈ S, (6 : ℕ) := Finset.sum_le_sum (fun s hs => hle6 s hs)
      _ = 30 := by rw [Finset.sum_const, hScard, smul_eq_mul]
  -- Key arithmetic identity: `∑ b(w) + 25 = ∑ dM(s) + q + t`
  have hkey_eq : ∑ w ∈ W, b w + 25 = ∑ s ∈ S, dM s + q + t := by omega
  have hsum_bW_le9 : ∑ w ∈ W, b w ≤ 9 := by omega
  have hsum_dM_ge29 : 29 ≤ ∑ s ∈ S, dM s := by omega
  -- ## 2. `S6 := {s ∈ S : dM s = 6}` has size `≥ 4`, and `∀ w ∈ W, a w + 2 ≤ S6.card`
  let S6 : Finset V := S.filter (fun s => dM s = 6)
  have hS6_sub : S6 ⊆ S := Finset.filter_subset _ _
  have hS6_card_lb : ∑ s ∈ S, dM s ≤ 5 * 5 + S6.card := by
    have hsplit : S = S6 ∪ (S \ S6) := (Finset.union_sdiff_of_subset hS6_sub).symm
    have hdisj : Disjoint S6 (S \ S6) := Finset.disjoint_sdiff
    have hcard_sdiff : (S \ S6).card = 5 - S6.card := by
      rw [Finset.card_sdiff_of_subset hS6_sub, hScard]
    have hle_S6 : ∑ s ∈ S6, dM s = 6 * S6.card := by
      calc ∑ s ∈ S6, dM s = ∑ _s ∈ S6, (6 : ℕ) :=
            Finset.sum_congr rfl (fun s hs => (Finset.mem_filter.mp hs).2)
        _ = 6 * S6.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have hle_oth : ∑ s ∈ S \ S6, dM s ≤ 5 * (5 - S6.card) := by
      calc ∑ s ∈ S \ S6, dM s ≤ ∑ _s ∈ S \ S6, (5 : ℕ) := by
            refine Finset.sum_le_sum (fun s hs => ?_)
            have hsS : s ∈ S := (Finset.mem_sdiff.mp hs).1
            have hne6 : dM s ≠ 6 := fun h6 => (Finset.mem_sdiff.mp hs).2 (Finset.mem_filter.mpr ⟨hsS, h6⟩)
            have := hle6 s hsS; dsimp only [dM, M] at *; omega
        _ = 5 * (5 - S6.card) := by rw [Finset.sum_const, hcard_sdiff, smul_eq_mul, Nat.mul_comm]
    have hS6_le5 : S6.card ≤ 5 := (Finset.card_le_card hS6_sub).trans (le_of_eq hScard)
    calc ∑ s ∈ S, dM s = ∑ s ∈ S6, dM s + ∑ s ∈ S \ S6, dM s := by
          conv_lhs => rw [hsplit]
          exact Finset.sum_union hdisj
      _ ≤ 6 * S6.card + 5 * (5 - S6.card) := Nat.add_le_add (le_of_eq hle_S6) hle_oth
      _ = 5 * 5 + S6.card := by omega
  have hS6_ge4 : 4 ≤ S6.card := by omega
  have hb_le3 : ∀ w ∈ W, b w ≤ 3 := by
    intro w hw
    have hsp := Finset.add_sum_erase W b hw
    have hoth : 6 ≤ ∑ x ∈ W.erase w, b x := by
      calc 6 = ∑ _x ∈ W.erase w, (2 : ℕ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hw, hWcard, smul_eq_mul]
        _ ≤ ∑ x ∈ W.erase w, b x := Finset.sum_le_sum (fun x hx => hw_b x (Finset.mem_erase.mp hx).2)
    omega
  have hb_at_most_one_3 : ∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 → b w1 = 2 ∨ b w2 = 2 := by
    intro w1 hw1 w2 hw2 hne
    by_contra hcon; push Not at hcon
    have h1 : 3 ≤ b w1 := by have := hw_b w1 hw1; omega
    have h2 : 3 ≤ b w2 := by have := hw_b w2 hw2; omega
    have hsp1 := Finset.add_sum_erase W b hw1
    have hw2' : w2 ∈ W.erase w1 := Finset.mem_erase.mpr ⟨hne.symm, hw2⟩
    have hsp2 := Finset.add_sum_erase (W.erase w1) b hw2'
    have hoth : 4 ≤ ∑ x ∈ (W.erase w1).erase w2, b x := by
      calc 4 = ∑ _x ∈ (W.erase w1).erase w2, (2 : ℕ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hw2', Finset.card_erase_of_mem hw1,
              hWcard, smul_eq_mul]
        _ ≤ ∑ x ∈ (W.erase w1).erase w2, b x :=
            Finset.sum_le_sum (fun x hx => hw_b x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2)
    omega
  have ha_plus2_le_S6 : ∀ w ∈ W, a w + 2 ≤ S6.card := by
    intro w hw
    by_cases hsum8 : ∑ x ∈ W, b x = 8
    · have hsp := Finset.add_sum_erase W b hw
      have hoth : 6 ≤ ∑ x ∈ W.erase w, b x := by
        calc 6 = ∑ _x ∈ W.erase w, (2 : ℕ) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem hw, hWcard, smul_eq_mul]
          _ ≤ ∑ x ∈ W.erase w, b x := Finset.sum_le_sum (fun x hx => hw_b x (Finset.mem_erase.mp hx).2)
      have hbw2 : b w ≤ 2 := by omega
      have haw2 : a w ≤ 2 := by dsimp only [b] at hbw2; omega
      omega
    · have hsum9' : ∑ x ∈ W, b x = 9 := by omega
      have hsum_dM30 : ∑ s ∈ S, dM s = 30 := by omega
      have hS6_5 : 5 ≤ S6.card := by omega
      have hbw3 : b w ≤ 3 := hb_le3 w hw
      have haw3 : a w ≤ 3 := by dsimp only [b] at hbw3; omega
      omega
  -- ## 3. No edges between `W` and `U` (via `{u, s}` covering `≥ 12` vertices)
  have hno_WU : ∀ w ∈ W, ∀ u ∈ U, ¬ G.Adj w u := by
    intro w hw u hu hwu
    have hwM : w ∈ M := hW_sub_M hw
    have huM : u ∈ M := hU_sub_M hu
    have hcard_NuS6 : S6.card - (if G.Adj z u then 1 else 0) ≤ (G.neighborFinset u ∩ S6).card := by
      have hmiss : (S \ G.neighborFinset u).card = if G.Adj z u then 1 else 0 := by
        have h1 : (S \ G.neighborFinset u).card + (G.neighborFinset u ∩ S).card = S.card := by
          rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter S (G.neighborFinset u)
        have h2 := hu_a u hu
        dsimp only [a] at h2; omega
      have hsub : S6 \ (G.neighborFinset u ∩ S6) ⊆ S \ G.neighborFinset u := fun s hs => by
        have hs6 := (Finset.mem_sdiff.mp hs).1
        have hnot := (Finset.mem_sdiff.mp hs).2
        exact Finset.mem_sdiff.mpr ⟨hS6_sub hs6, fun h => hnot (Finset.mem_inter.mpr ⟨h, hs6⟩)⟩
      have h3 := Finset.card_le_card hsub
      have h4 : (S6 \ (G.neighborFinset u ∩ S6)).card + (G.neighborFinset u ∩ S6).card = S6.card :=
        Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right
      omega
    -- Since `a w < (G.neighborFinset u ∩ S6).card`, some `s ∈ N(u) ∩ S6` is NOT adjacent to `w`.
    have hex_s : ∃ s ∈ G.neighborFinset u ∩ S6, ¬ G.Adj s w := by
      by_contra hall; push Not at hall
      have hsub : G.neighborFinset u ∩ S6 ⊆ G.neighborFinset w ∩ S := fun s hs =>
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w s).mpr (hall s hs).symm,
          hS6_sub (Finset.mem_inter.mp hs).2⟩
      have hc := Finset.card_le_card hsub
      have ha2 := ha_plus2_le_S6 w hw
      dsimp only [a] at ha2
      by_cases hzu : G.Adj z u <;> simp only [hzu, ↓reduceIte] at hcard_NuS6 <;> omega
    obtain ⟨s, hs_mem, hnsw⟩ := hex_s
    have hus : G.Adj u s := (G.mem_neighborFinset u s).mp (Finset.mem_inter.mp hs_mem).1
    have hsS6 : s ∈ S6 := (Finset.mem_inter.mp hs_mem).2
    have hsS : s ∈ S := hS6_sub hsS6
    have hsdM6 : (G.neighborFinset s ∩ M).card = 6 := (Finset.mem_filter.mp hsS6).2
    -- `D = {u, s}` covers `≥ 12` vertices
    let D : Finset V := insert u {s}
    let R : Finset V := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
    have hDcard : D.card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])
    have hDne : D.Nonempty := ⟨u, Finset.mem_insert_self u {s}⟩
    have hDconn : (G.induce (D : Set V)).Connected := by
      refine connected_insert_star G u {s} (fun x hx => ?_)
      rw [Finset.mem_singleton.mp hx]; exact hus
    -- Build covered set `C` of size `≥ 12`
    let A1 : Finset V := G.neighborFinset u ∩ S
    let A2 : Finset V := insert w (G.neighborFinset s ∩ M)
    have hw_not_NsM : w ∉ G.neighborFinset s ∩ M := fun h =>
      hnsw ((G.mem_neighborFinset s w).mp (Finset.mem_inter.mp h).1)
    have hA2_card : A2.card = 7 := by
      dsimp only [A2]; rw [Finset.card_insert_of_notMem hw_not_NsM, hsdM6]
    have hDisjA1A2 : Disjoint A1 A2 := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      have hvS : v ∈ S := (Finset.mem_inter.mp hv1).2
      have hvM : v ∈ M := by
        rcases Finset.mem_insert.mp hv2 with rfl | h
        · exact hwM
        · exact (Finset.mem_inter.mp h).2
      exact (hM_notZS v hvM).2 hvS
    have hCov_sub : ∀ v ∈ A1 ∪ A2, v ∉ R := fun v hv hvR => by
      have hvmiss := (Finset.mem_filter.mp hvR).2
      rcases Finset.mem_union.mp hv with h1 | h2
      · exact hvmiss u (Finset.mem_insert_self u {s})
          ((G.mem_neighborFinset u v).mp (Finset.mem_inter.mp h1).1)
      · rcases Finset.mem_insert.mp h2 with rfl | h2'
        · exact hvmiss u (Finset.mem_insert_self u {s}) hwu.symm
        · exact hvmiss s (Finset.mem_insert_of_mem (Finset.mem_singleton_self s))
            ((G.mem_neighborFinset s v).mp (Finset.mem_inter.mp h2').1)
    have hRle3 : R.card ≤ 3 := by
      by_cases hzu : G.Adj z u
      · have hA1_card : A1.card = 4 := by
          have := hu_a u hu; simp only [hzu, ↓reduceIte] at this; dsimp only [A1, a] at *; omega
        have hz_not : z ∉ A1 ∪ A2 := fun h => by
          rcases Finset.mem_union.mp h with h1 | h2
          · exact hzS (Finset.mem_inter.mp h1).2
          · rcases Finset.mem_insert.mp h2 with hz | h2'
            · exact (hM_notZS w hwM).1 hz.symm
            · exact (hM_notZS z (Finset.mem_inter.mp h2').2).1 rfl
        have hRsub : R ⊆ Finset.univ \ insert z (A1 ∪ A2) := fun v hv => by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hmem => ?_⟩
          rcases Finset.mem_insert.mp hmem with rfl | hmem'
          · exact (Finset.mem_filter.mp hv).2 u (Finset.mem_insert_self u {s}) hzu.symm
          · exact hCov_sub v hmem' hv
        have h1 := Finset.card_le_card hRsub
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_insert_of_notMem hz_not, Finset.card_union_of_disjoint hDisjA1A2] at h1
        omega
      · have hA1_card : A1.card = 5 := by
          have := hu_a u hu; simp only [hzu, ↓reduceIte, add_zero] at this; dsimp only [A1, a] at *; omega
        have hRsub : R ⊆ Finset.univ \ (A1 ∪ A2) := fun v hv =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hmem => hCov_sub v hmem hv⟩
        have h1 := Finset.card_le_card hRsub
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_union_of_disjoint hDisjA1A2] at h1
        omega
    exact cds_absurd_of_uncov G hConn Δ hn hLs D hDne hDconn (by rw [hΔeq5]; dsimp only [R] at hRle3; omega)
  -- ## 4. Every `w ∈ W` has `|insert w (N(w) ∩ W)| ≥ 6 - b(w)`
  have hW_closed_lb : ∀ w ∈ W, 6 ≤ (insert w (G.neighborFinset w ∩ W)).card + b w := by
    intro w hw
    have hwM : w ∈ M := hW_sub_M hw
    have hdegw : 5 ≤ G.degree w := hrest w (hM_notZS w hwM).1
    rw [← G.card_neighborFinset_eq_degree] at hdegw
    have hsub : G.neighborFinset w ⊆
        (G.neighborFinset w ∩ W) ∪ ((G.neighborFinset w ∩ S) ∪
          (if G.Adj z w then {z} else ∅)) := fun x hx => by
      have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp hx
      rcases hpart x with rfl | hxS | ⟨i, hxi⟩
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (by simp [hwx.symm]))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxS⟩))
      · by_cases hi : i = i1
        · subst hi; exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxi⟩)
        · exfalso
          have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, hxi⟩
          exact hno_WU w hw x hxU hwx
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le (G.neighborFinset w ∩ S) (if G.Adj z w then ({z} : Finset V) else ∅)
    have h3 : (if G.Adj z w then ({z} : Finset V) else ∅).card = if G.Adj z w then 1 else 0 := by
      split_ifs <;> simp
    have hw_not_Nw : w ∉ G.neighborFinset w ∩ W := fun h =>
      G.irrefl ((G.mem_neighborFinset w w).mp (Finset.mem_inter.mp h).1)
    rw [Finset.card_insert_of_notMem hw_not_Nw]
    dsimp only [b, a]
    omega
  -- ## 5. Pigeonhole on `S6`: find `s ∈ S6` with `1 ≤ |N(s) ∩ W| ≤ 2`
  have hex_s_le2 : ∃ s ∈ S6, (G.neighborFinset s ∩ W).card ≤ 2 := by
    by_contra hall; push Not at hall
    have hsum_SW : ∑ s ∈ S6, (G.neighborFinset s ∩ W).card ≤ ∑ w ∈ W, a w := by
      have h1 : ∑ s ∈ S6, (G.neighborFinset s ∩ W).card =
          ∑ w ∈ W, (G.neighborFinset w ∩ S6).card := by
        have hL : ∀ s ∈ S6, (G.neighborFinset s ∩ W).card = ∑ w ∈ W, (if G.Adj s w then 1 else 0) :=
          fun s _ => by
            rw [← Finset.card_filter]; congr 1; ext w
            simp only [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset, and_comm]
        have hR : ∀ w ∈ W, (G.neighborFinset w ∩ S6).card = ∑ s ∈ S6, (if G.Adj s w then 1 else 0) :=
          fun w _ => by
            rw [← Finset.card_filter]; congr 1; ext s
            simp only [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩, fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩⟩
        rw [Finset.sum_congr rfl hL, Finset.sum_comm, ← Finset.sum_congr rfl hR]
      rw [h1]
      exact Finset.sum_le_sum (fun w _ =>
        Finset.card_le_card (Finset.inter_subset_inter_left hS6_sub))
    have hge12 : 3 * S6.card ≤ ∑ s ∈ S6, (G.neighborFinset s ∩ W).card := by
      calc 3 * S6.card = ∑ _s ∈ S6, (3 : ℕ) := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ s ∈ S6, (G.neighborFinset s ∩ W).card := Finset.sum_le_sum (fun s hs => hall s hs)
    omega
  obtain ⟨s, hsS6, hsW_le2⟩ := hex_s_le2
  have hsS : s ∈ S := hS6_sub hsS6
  have hsdM6 : (G.neighborFinset s ∩ M).card = 6 := (Finset.mem_filter.mp hsS6).2
  have hs_split : (G.neighborFinset s ∩ W).card + (G.neighborFinset s ∩ U).card = 6 := by
    have heq : (G.neighborFinset s ∩ W) ∪ (G.neighborFinset s ∩ U) = G.neighborFinset s ∩ M := by
      rw [← Finset.inter_union_distrib_left, hM_eq_WU]
    have hdisj : Disjoint (G.neighborFinset s ∩ W) (G.neighborFinset s ∩ U) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hDisjWU
    rw [← Finset.card_union_of_disjoint hdisj, heq, hsdM6]
  have hsU_le5 : (G.neighborFinset s ∩ U).card ≤ 5 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (le_of_eq hUcard)
  have hsW_pos : 1 ≤ (G.neighborFinset s ∩ W).card := by omega
  -- Pick `w ∈ N(s) ∩ W` with `(N(s) ∩ W).card + b w ≤ 4`
  have hex_w : ∃ w ∈ G.neighborFinset s ∩ W, (G.neighborFinset s ∩ W).card + b w ≤ 4 := by
    by_cases h1 : (G.neighborFinset s ∩ W).card = 1
    · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset s ∩ W).card)
      exact ⟨w, hw, by have := hb_le3 w (Finset.mem_inter.mp hw).2; omega⟩
    · have h2 : (G.neighborFinset s ∩ W).card = 2 := by omega
      obtain ⟨w1, hw1, w2, hw2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset s ∩ W).card)
      rcases hb_at_most_one_3 w1 (Finset.mem_inter.mp hw1).2 w2 (Finset.mem_inter.mp hw2).2 hne with hb1 | hb2
      · exact ⟨w1, hw1, by omega⟩
      · exact ⟨w2, hw2, by omega⟩
  obtain ⟨w, hwsW, hsum_le4⟩ := hex_w
  have hsw : G.Adj s w := (G.mem_neighborFinset s w).mp (Finset.mem_inter.mp hwsW).1
  have hwW : w ∈ W := (Finset.mem_inter.mp hwsW).2
  -- ## 6. Pick `u0 ∈ U` with `¬ z ~ u0` (adjacent to ALL of `S`), close with `D = {u0, s, w}`
  have hex_u0 : ∃ u0 ∈ U, ¬ G.Adj z u0 := by
    by_contra hall; push Not at hall
    have hsub : U ⊆ G.neighborFinset z := fun u hu => (G.mem_neighborFinset z u).mpr (hall u hu)
    have hc := Finset.card_le_card hsub
    rw [hUcard, G.card_neighborFinset_eq_degree] at hc; omega
  obtain ⟨u0, hu0U, hu0nz⟩ := hex_u0
  have hu0_a5 : a u0 = 5 := by
    have := hu_a u0 hu0U; simp only [hu0nz, ↓reduceIte, add_zero] at this; exact this
  have hu0_all : ∀ x ∈ S, G.Adj u0 x := hfull_of_S5 u0 hu0_a5
  have hu0s : G.Adj u0 s := hu0_all s hsS
  let D : Finset V := insert w (insert u0 {s})
  let R : Finset V := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
  have hDcard : D.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])))
  have hDne : D.Nonempty := ⟨w, Finset.mem_insert_self w _⟩
  have hDconn : (G.induce (D : Set V)).Connected := by
    have h1 : (G.induce ((insert u0 {s} : Finset V) : Set V)).Connected := by
      refine connected_insert_star G u0 {s} (fun x hx => ?_)
      rw [Finset.mem_singleton.mp hx]; exact hu0s
    exact connected_insert_of_adj G (insert u0 {s}) h1 w s
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self s)) hsw
  -- Covered set `C = S ⊔ (N(s) ∩ U) ⊔ insert w (N(w) ∩ W)` of size `≥ 13`
  let C1 : Finset V := G.neighborFinset s ∩ U
  let C2 : Finset V := insert w (G.neighborFinset w ∩ W)
  have hC2_sub_W : C2 ⊆ W := Finset.insert_subset hwW Finset.inter_subset_right
  have hDisj_C1C2 : Disjoint C1 C2 :=
    Disjoint.mono Finset.inter_subset_right hC2_sub_W hDisjWU.symm
  have hDisj_S_C1C2 : Disjoint S (C1 ∪ C2) := by
    rw [Finset.disjoint_left]; intro v hvS hvC
    have hvM : v ∈ M := by
      rcases Finset.mem_union.mp hvC with h1 | h2
      · exact hU_sub_M (Finset.mem_inter.mp h1).2
      · exact hW_sub_M (hC2_sub_W h2)
    exact (hM_notZS v hvM).2 hvS
  have hRsub : R ⊆ Finset.univ \ (S ∪ (C1 ∪ C2)) := fun v hv => by
    have hvnotD := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
    have hvmiss := (Finset.mem_filter.mp hv).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hmem => ?_⟩
    rcases Finset.mem_union.mp hmem with hvS | hv12
    · exact hvmiss u0 (Finset.mem_insert_of_mem (Finset.mem_insert_self u0 {s})) (hu0_all v hvS)
    · rcases Finset.mem_union.mp hv12 with hv1 | hv2
      · exact hvmiss s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self s)))
          ((G.mem_neighborFinset s v).mp (Finset.mem_inter.mp hv1).1)
      · rcases Finset.mem_insert.mp hv2 with hvw | hv2'
        · exact hvnotD (hvw ▸ Finset.mem_insert_self w _)
        · exact hvmiss w (Finset.mem_insert_self w _)
            ((G.mem_neighborFinset w v).mp (Finset.mem_inter.mp hv2').1)
  have hC_card : 13 ≤ (S ∪ (C1 ∪ C2)).card := by
    rw [Finset.card_union_of_disjoint hDisj_S_C1C2, Finset.card_union_of_disjoint hDisj_C1C2, hScard]
    have hC2_lb := hW_closed_lb w hwW
    dsimp only [C1, C2]
    omega
  have hRle2 : R.card ≤ 2 := by
    have h1 := Finset.card_le_card hRsub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at h1
    omega
  exact cds_absurd_of_uncov G hConn Δ hn hLs D hDne hDconn (by rw [hΔeq5]; dsimp only [R] at hRle2; omega)

/-- **Unconditional proof of `S5_k5_sock_nobig_allbad6_red2`** (0 sorry):
discharges `sock_k5_red2` of `R38_S5_assemble2.lean` completely. -/
theorem S5_k5_sock_nobig_allbad6_red2_proved (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (Δ : ℕ) (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7)
    (hn : Fintype.card V = 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    S5_k5_sock_nobig_allbad6_red2 G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno :=
  S5_k5_sock_nobig_allbad6_red2_of_d5hard G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno
    (S5_k5_red2_d5hard_proved G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno)

end WOWII190
