import WOWII190.DelZ_S11_HoaSpecial
import WOWII190.R38_DelZ_BranchII_A0

/-!
# `R38_DelZ_BranchII_Miss4.lean` — Case 2a (miss ≤ 4) Branch-II handler at `Δ = s`, general `a` (0 sorry)

Generalises `R38_DelZ_BranchII_A0.delZ_branchII_a0_s7_d7_miss4` (which was `s = 7, S_W.card = 6`,
i.e. `a = 0`) to **any `a ∈ {1,2,3}` and `s = 7..9`** at `Δ = s` (`n = 3s`).  The `a = 0` case
specialised `Nw = S_W`; here `M = S_W \ Nw` has `|M| ≤ a`, so the hitting set `U` must have size
`u = a + 1` (one larger than `a`) to guarantee `U` hits every `w ∈ W`, and the double-counting
`exists_subset_undom_lt` is run at `u = a + 1, m = 4, k = s − 2a − 1`.

The three `a = 0` facts become subtraction-free:

* hitting: `u > a` (here `u = a + 1`) forces `U ⊆ Nw` to hit `W` (`delZ_W_hit_of_a`);
* `T.card ≤ 2s − 5 − a` (from `T + W + S_W + 1 = 3s`, `S_W.card = s−1+a`, `5 ≤ W.card`);
* `|M| ≤ a` (from `Nw ⊆ S_W`, `s−1 ≤ |Nw|`).

Budget `|RT| + |M| + (a+1) + 1 ≤ s` then reduces to `|RT| ≤ s − 2a − 2`, which is exactly what
`exists_subset_undom_lt` returns (`|RT| < s − 2a − 1`) when
`T.card · C(4, a+1) < (s − 2a − 1) · C(Nw.card, a+1)` — verified by `interval_cases` on
`s ∈ {7,8,9}`, `a ∈ {1,2,3}` (with `2a + 2 ≤ s` from the window extract `2·|S_W|+4 ≤ 3s`).
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Hitting lemma for general slack `a` (0 sorry)**: if `S_W.card = s − 1 + a`, every `w ∈ W` is
adjacent to `z` (so `|N_G(w) \ {z}| ≥ s − 1` and `N_G(w) \ {z} ⊆ S_W`), and `U ⊆ S_W` has
`a < U.card`, then `U` hits every vertex of `W`. -/
lemma delZ_W_hit_of_a (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) {s a : ℕ}
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (W S_W : Finset V) (hzW : z ∉ W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_all_z : ∀ w ∈ W, G.Adj w z)
    (hSW_card : S_W.card = s - 1 + a)
    (U : Finset V) (hUsub : U ⊆ S_W) (hau : a < U.card) :
    ∀ w ∈ W, ∃ u' ∈ U, G.Adj u' w := by
  classical
  intro w hwW
  by_contra hno; push Not at hno
  have hsub : (G.neighborFinset w).erase z ⊆ S_W \ U := fun u hu =>
    Finset.mem_sdiff.mpr ⟨hW_nbr w hwW hu,
      fun huU => hno u huU ((G.mem_neighborFinset w u).mp (Finset.mem_erase.mp hu).2).symm⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUsub] at hle
  have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
  have hz : z ∈ G.neighborFinset w := (G.mem_neighborFinset w z).mpr (hW_all_z w hwW)
  rw [Finset.card_erase_of_mem hz] at hle
  have hU_le : U.card ≤ S_W.card := Finset.card_le_card hUsub
  omega

/-- **Fully assembled Case 2a (miss ≤ 4) Branch-II handler at `Δ = s`, general `a` (0 sorry)**. -/
theorem delZ_branchII_miss4_s (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s a : ℕ}
    (hs7 : 7 ≤ s) (hs9 : s ≤ 9) (ha1 : 1 ≤ a) (ha_s : 2 * a + 2 ≤ s)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hn : Fintype.card V = 3 * s)
    (W S_W : Finset V) (hWdisj : Disjoint W S_W) (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_all_z : ∀ w ∈ W, G.Adj w z)
    (w₀ : V) (hw₀W : w₀ ∈ W)
    (hSW_card : S_W.card = s - 1 + a) (hW5 : 5 ≤ W.card)
    (hall : ∀ x ∈ Finset.univ.erase z \ (W ∪ S_W),
      ((G.neighborFinset w₀).erase z \ G.neighborFinset x).card ≤ 4) :
    (2 * s : ℝ) ≤ Ls G := by
  classical
  let Nw := (G.neighborFinset w₀).erase z
  let M : Finset V := S_W \ Nw
  let T : Finset V := Finset.univ.erase z \ (W ∪ S_W)
  have ha3 : a ≤ 3 := by omega
  have hNw_sub : Nw ⊆ S_W := hW_nbr w₀ hw₀W
  have hNw_ge : s - 1 ≤ Nw.card := by
    have hdeg := hrest w₀ (fun h => hzW (h ▸ hw₀W)); rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hz : z ∈ G.neighborFinset w₀ := (G.mem_neighborFinset w₀ z).mpr (hW_all_z w₀ hw₀W)
    dsimp only [Nw]; rw [Finset.card_erase_of_mem hz]; omega
  have hM_le : M.card ≤ a := by
    have hNw_le_SW : Nw.card ≤ S_W.card := Finset.card_le_card hNw_sub
    dsimp only [M]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNw_sub, hSW_card]
    omega
  have hT_part : T.card + W.card + S_W.card + 1 = 3 * s := by
    dsimp [T]
    have hz_not_WSW : z ∉ W ∪ S_W := fun h => (Finset.mem_union.mp h).elim hzW hzSW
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
  have hT_le : T.card ≤ 2 * s - 5 - a := by
    rw [hSW_card] at hT_part
    omega
  have hall' : ∀ x ∈ T, (Nw \ G.neighborFinset x).card ≤ 4 := by
    intro x hx; simpa [Nw, T] using hall x hx
  have hineq : T.card * Nat.choose 4 (a + 1) < (s - 2 * a - 1) * Nat.choose Nw.card (a + 1) := by
    have hc : Nat.choose (s - 1) (a + 1) ≤ Nat.choose Nw.card (a + 1) :=
      Nat.choose_le_choose (a + 1) hNw_ge
    have hmul := Nat.mul_le_mul_left (s - 2 * a - 1) hc
    have hineq0 : T.card * Nat.choose 4 (a + 1) < (s - 2 * a - 1) * Nat.choose (s - 1) (a + 1) := by
      have h1 : T.card * Nat.choose 4 (a + 1) ≤ (2 * s - 5 - a) * Nat.choose 4 (a + 1) :=
        Nat.mul_le_mul_right (Nat.choose 4 (a + 1)) hT_le
      have h2 : (2 * s - 5 - a) * Nat.choose 4 (a + 1) < (s - 2 * a - 1) * Nat.choose (s - 1) (a + 1) := by
        interval_cases s <;> interval_cases a <;> first | omega | decide
      omega
    omega
  obtain ⟨U, hUsub, hUc, hRT⟩ :=
    exists_subset_undom_lt G Nw T (u := a + 1) (m := 4) (k := s - 2 * a - 1) hall' hineq
  have hW_hit : ∀ w ∈ W, ∃ u' ∈ U, G.Adj u' w :=
    delZ_W_hit_of_a G z hrest W S_W hzW hW_nbr hW_all_z hSW_card U
      (fun u' hu' => hNw_sub (hUsub hu')) (by omega)
  have hbound : (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card + M.card + (a + 1) + 1 ≤ s := by
    have hRTle : (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card + 2 * a + 2 ≤ s := by omega
    clear hRT hUc hineq hT_le hNw_ge hNw_sub hT_part hall hall' hSW_card
    omega
  have h := delZ_branchII_cds_absorption G hConn z (s := s) (Δ := s) (u := a + 1)
      (by omega : Fintype.card V = 2 * s + s) W S_W hWdisj hzW hzSW hW_all_z w₀ hw₀W
      U (by simpa [Nw] using hUsub) hUc hW_hit (by simpa [Nw, T, M] using hbound)
  exact h

#print axioms WOWII190.delZ_W_hit_of_a
#print axioms WOWII190.delZ_branchII_miss4_s

end WOWII190
