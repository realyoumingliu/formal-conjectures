import WOWII190.DelZ_S11_HoaSpecial
import WOWII190.Absorption

/-!
# `R38_DelZ_BranchII_A0.lean` — Self-contained CDS re-absorption engine for the S7–S10 residual (0 sorry)

This is a **self-contained engine** for the hardest half of the `Δ = s` 1-tough residual cells of
WOWII #190 (the "re-absorption in `G`" step).  It is deliberately stated with the window `(W, S_W)`
as a *hypothesis*, so it plugs into whichever window-production lemma eventually supplies it (the
`JoinK1 G′` window, or a `σ₃ = n−1` Hoa window).

Why this half is the hard half: the existing `HoaClosure.joinK1_hoa_window_extract` and
`hoa_e_cancellation_ls_ge_two_s` absorb a window *inside `G′`* and only reach `Ls G′ ≥ 2(s−1)`;
the residual cells need `Ls G ≥ 2s` in the full graph `G` (where the low vertex `z` has `δ(G) < s`,
so the `δ ≥ s` absorption engines cannot be applied directly).  The lemmas below do the
re-absorption in `G` directly via a connected dominating set (CDS).

Delivered lemmas:

1. `delZ_branchII_cds_absorption` — the general engine: a window `(W, S_W)` with every `w ∈ W`
   adjacent to `z`, a vertex `w₀ ∈ W`, a subset `U ⊆ N_G(w₀) \ {z}` of size `u` that hits all of `W`,
   and the cardinality budget `|RT| + |S_W \ N_G(w₀)| + u + 1 ≤ Δ`, implies `(2s : ℝ) ≤ Ls G`
   (for `n = 2s + Δ`).  Works for **any** `Δ`, including the open `Δ = s` regime.
2. `delZ_W_hit_of_a0` — for `a = 0` (`S_W.card = s − 1`), any nonempty `U ⊆ S_W` hits every `w ∈ W`.
3. `delZ_branchII_a0_s7_d7_miss4` — the fully assembled `(s = 7, Δ = 7, a = 0, Branch II, miss ≤ 4)`
   sub-case: from the window + the `miss ≤ 4` bound it concludes `(14 : ℝ) ≤ Ls G`.

The *missing* piece for the full `Δ = s` closure is the `miss ≥ 5` (Case 2b) branch for `Δ = s`,
which needs a new `delZ_case2b_branchII`-style handler (the existing one requires `Δ + 2 ≤ s`).
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Self-contained CDS re-absorption engine (Branch II, any `Δ`)** (0 sorry).

Given a connected graph `G` on `n = 2s + Δ` vertices, a vertex `z`, a window `(W, S_W)` disjoint
from `z` with every `w ∈ W` adjacent to `z`, a `w₀ ∈ W`, a subset `U ⊆ N_G(w₀)\{z}` of size `u`
that hits every vertex of `W`, and the budget
`|{x ∈ V \ ({z} ∪ W ∪ S_W) | ∀ w ∈ U, ¬ G.Adj w x}| + |S_W \ N_G(w₀)\{z}| + u + 1 ≤ Δ`,
then `(2s : ℝ) ≤ Ls G`. -/
theorem delZ_branchII_cds_absorption (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ u : ℕ}
    (hn : Fintype.card V = 2 * s + Δ)
    (W S_W : Finset V) (hWdisj : Disjoint W S_W) (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_all_z : ∀ w ∈ W, G.Adj w z)
    (w₀ : V) (hw₀W : w₀ ∈ W)
    (U : Finset V) (hUsub : U ⊆ (G.neighborFinset w₀).erase z) (hUc : U.card = u)
    (hW_hit : ∀ w ∈ W, ∃ u' ∈ U, G.Adj u' w)
    (hbound : ((Finset.univ.erase z \ (W ∪ S_W)).filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card +
        (S_W \ (G.neighborFinset w₀).erase z).card + u + 1 ≤ Δ) :
    (2 * s : ℝ) ≤ Ls G := by
  classical
  let Nw := (G.neighborFinset w₀).erase z
  let M : Finset V := S_W \ Nw
  let T : Finset V := Finset.univ.erase z \ (W ∪ S_W)
  let D : Finset V := insert w₀ U
  have hD_card : D.card ≤ u + 1 := by
    dsimp only [D]; have := Finset.card_insert_le w₀ U; omega
  have hD_conn : (G.induce (D : Set V)).Connected :=
    connected_insert_star G w₀ U (fun v hv =>
      (G.mem_neighborFinset w₀ v).mp (Finset.mem_erase.mp (hUsub hv)).2)
  let RT := T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)
  let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
  have hR_sub : R ⊆ M ∪ RT := by
    intro v hv
    have hvno := (Finset.mem_filter.mp hv).2
    have hvz : v ≠ z := fun h => hvno w₀ (Finset.mem_insert_self _ _) (h ▸ hW_all_z w₀ hw₀W)
    have hvnotW : v ∉ W := fun hvW => by
      obtain ⟨u', hu'U, hu'v⟩ := hW_hit v hvW
      exact hvno u' (Finset.mem_insert_of_mem hu'U) hu'v
    by_cases hvSW : v ∈ S_W
    · by_cases hvNw : v ∈ Nw
      · exact absurd ((G.mem_neighborFinset w₀ v).mp (Finset.mem_erase.mp hvNw).2)
          (hvno w₀ (Finset.mem_insert_self _ _))
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNw⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
          fun h => (Finset.mem_union.mp h).elim hvnotW hvSW⟩,
          fun w hw => hvno w (Finset.mem_insert_of_mem hw)⟩)
  have hR_card : R.card ≤ M.card + RT.card :=
    (Finset.card_le_card hR_sub).trans (Finset.card_union_le M RT)
  have habs := cds_absorption G hConn D ⟨w₀, Finset.mem_insert_self _ _⟩ hD_conn
  have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by
    have hb : RT.card + M.card + u + 1 ≤ Δ := by
      dsimp only [Nw, M, T, RT]
      exact hbound
    omega
  exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by
    exact_mod_cast h2s).trans habs

/-- **`a = 0` hitting lemma (0 sorry)**: if `S_W.card = s − 1` and every `w ∈ W` is adjacent to
`z` (so `N_G(w) \ {z}` has size `≥ s − 1` and is contained in `S_W`), then any nonempty `U ⊆ S_W`
hits every vertex of `W`. -/
lemma delZ_W_hit_of_a0 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) {s : ℕ}
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (W S_W : Finset V) (hzW : z ∉ W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_all_z : ∀ w ∈ W, G.Adj w z)
    (hSW_card : S_W.card = s - 1)
    (U : Finset V) (hUsub : U ⊆ S_W) (hU1 : 1 ≤ U.card) :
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

/-- **Fully assembled `(s = 7, Δ = 7, a = 0, Branch II, miss ≤ 4)` sub-case (0 sorry)**: from the
window `(W, S_W)` with `S_W.card = 6` (= `s − 1`), `5 ≤ W.card`, all of `W` adjacent to `z`, and the
`miss ≤ 4` bound on `T`, conclude `(14 : ℝ) ≤ Ls G` (the `2s` bound that contradicts `Ls G < 14`). -/
theorem delZ_branchII_a0_s7_d7_miss4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hrest : ∀ v : V, v ≠ z → 7 ≤ G.degree v)
    (hn : Fintype.card V = 21)
    (W S_W : Finset V) (hWdisj : Disjoint W S_W) (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_all_z : ∀ w ∈ W, G.Adj w z)
    (w₀ : V) (hw₀W : w₀ ∈ W)
    (hSW_card : S_W.card = 6) (hW5 : 5 ≤ W.card)
    (hall : ∀ x ∈ Finset.univ.erase z \ (W ∪ S_W),
      ((G.neighborFinset w₀).erase z \ G.neighborFinset x).card ≤ 4) :
    (14 : ℝ) ≤ Ls G := by
  classical
  let Nw := (G.neighborFinset w₀).erase z
  let T : Finset V := Finset.univ.erase z \ (W ∪ S_W)
  have hNw_sub : Nw ⊆ S_W := hW_nbr w₀ hw₀W
  have hNw_card_ge6 : 6 ≤ Nw.card := by
    have hdeg := hrest w₀ (fun h => hzW (h ▸ hw₀W)); rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hz : z ∈ G.neighborFinset w₀ := (G.mem_neighborFinset w₀ z).mpr (hW_all_z w₀ hw₀W)
    dsimp only [Nw]; rw [Finset.card_erase_of_mem hz]; omega
  have hNw_eq : Nw = S_W := Finset.eq_of_subset_of_card_le hNw_sub (by omega)
  have hNw_card : Nw.card = 6 := by rw [hNw_eq, hSW_card]
  have hT_card_le9 : T.card ≤ 9 := by
    dsimp only [T]
    have hz_not_WSW : z ∉ W ∪ S_W := fun h => (Finset.mem_union.mp h).elim hzW hzSW
    have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), Finset.mem_univ x⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hWSW_sub,
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
        Finset.card_union_of_disjoint hWdisj, hn]
    omega
  have hall' : ∀ x ∈ T, (Nw \ G.neighborFinset x).card ≤ 4 := by
    intro x hx; simpa [Nw, T] using hall x hx
  have hineq : T.card * Nat.choose 4 2 < 4 * Nat.choose Nw.card 2 := by
    calc T.card * Nat.choose 4 2 ≤ 9 * Nat.choose 4 2 := Nat.mul_le_mul_right _ hT_card_le9
      _ < 4 * Nat.choose 6 2 := by decide
      _ = 4 * Nat.choose Nw.card 2 := by rw [hNw_card]
  obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T (u := 2) (m := 4) (k := 4) hall' hineq
  have hU1 : 1 ≤ U.card := by omega
  have hW_hit : ∀ w ∈ W, ∃ u' ∈ U, G.Adj u' w :=
    delZ_W_hit_of_a0 G z hrest W S_W hzW hW_nbr hW_all_z hSW_card U
      (fun u' hu' => hNw_eq ▸ (hUsub hu')) hU1
  have hbound : (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card +
      (S_W \ Nw).card + 2 + 1 ≤ 7 := by
    have hRTle3 : (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card ≤ 3 := by omega
    have hM0 : (S_W \ Nw).card = 0 := by rw [hNw_eq, Finset.sdiff_self, Finset.card_empty]
    omega
  have h14 : (14 : ℝ) ≤ Ls G := by
    have h := delZ_branchII_cds_absorption G hConn z (s := 7) (Δ := 7) (u := 2)
      hn W S_W hWdisj hzW hzSW hW_all_z w₀ hw₀W U hUsub hUc hW_hit
      (by simpa [Nw, T] using hbound)
    norm_num at h
    exact h
  exact h14

#print axioms WOWII190.delZ_branchII_cds_absorption
#print axioms WOWII190.delZ_W_hit_of_a0
#print axioms WOWII190.delZ_branchII_a0_s7_d7_miss4

end WOWII190
