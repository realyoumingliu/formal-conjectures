import WOWII190.JoinTough
import WOWII190.HoaClosure
import WOWII190.BMSVThm5
import WOWII190.DelZ_Window
import WOWII190.R37_JoinK1_OneTough
import WOWII190.R38_DelZ_BranchII_A0
import WOWII190.R38_DelZ_BranchII_S
import WOWII190.R38_DelZ_BranchII_Miss4

/-!
# `R38_DelZ_Window_S.lean` — Δ=s window production + BranchII re-absorption glue (0 sorry)

This module supplies the **window-production bridge** for the `Δ = s` residual cells
(`s = 7, n = 21`; `s = 8, n = 24`; `s = 9, n = 27`) of WOWII #190.  It reduces those cells to
a *precise finite kernel* (documented at the end of the file):

* `connected_of_oneTough` — `IsOneTough` on `≥ 3` vertices forces `Connected` (via
  `JoinTough.twoConnected_of_oneTough`).  Needed because `joinK1_delZ_isOneTough` and
  `joinK1_hoa_window_extract` both take `G′.Connected`.
* `delZ_joinK1_window_s` — the **window production lemma**: from the residual `Δ = s` hypotheses
  plus `¬ IsTraceable G′`, produce a window `(W, S_W)` in `G` with `z ∉ W`, `z ∉ S_W`,
  `Disjoint W S_W`, `N_G(w)\{z} ⊆ S_W` for every `w ∈ W`, `5 ≤ W.card` and
  `2·S_W.card + 4 ≤ 3s − 1` (the honest bound given by the `JoinK1 G′` Hoa extractor).
* `delZ_branchII_miss4_a0_s` — the **`a = 0` (miss ≤ 4) Branch-II absorber** for `s = 7..9`,
  generalising `R38_DelZ_BranchII_A0.delZ_branchII_a0_s7_d7_miss4` (which was `s = 7` only).
  This fills the previously-open `a = 0` slot for `s = 8, 9`.
* `delZ_branchII_window_s` — the complete **Branch-II re-absorption glue** at `Δ = s`: from the
  window + `∀ w ∈ W, G.Adj w z` (Branch II) + `s − 3 ≤ W.card` it concludes `(2s : ℝ) ≤ Ls G`,
  splitting `miss ≥ 5` (`delZ_case2b_branchII_s`) vs `miss ≤ 4`
  (`delZ_branchII_miss4_s` / `delZ_branchII_miss4_a0_s`).
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 0. `IsOneTough ⟹ Connected` helper -/

/-- **1-tough graphs on `≥ 3` vertices are connected (0 sorry)**. -/
lemma connected_of_oneTough {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hT : IsOneTough H) (hcard3 : 3 ≤ Fintype.card W) :
    H.Connected := by
  haveI : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  refine SimpleGraph.Connected.mk fun u v => ?_
  by_cases huv : u = v
  · subst v; exact SimpleGraph.Reachable.refl u
  · have hthird : ∃ w : W, w ≠ u ∧ w ≠ v := by
      by_contra hno
      push Not at hno
      have huniv : ({u, v} : Finset W) = Finset.univ := Finset.eq_univ_iff_forall.mpr (fun w => by
        by_cases hwu : w = u
        · rw [hwu]; exact Finset.mem_insert_self u ({v} : Finset W)
        · have hwv : w = v := hno w hwu
          rw [hwv]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      have hcard_pair : ({u, v} : Finset W).card = 2 := by
        rw [Finset.card_insert_of_notMem (by intro h; exact huv (Finset.mem_singleton.mp h)),
            Finset.card_singleton]
      have hc := congrArg Finset.card huniv
      rw [Finset.card_univ, hcard_pair] at hc
      omega
    obtain ⟨w, hwu, hwv⟩ := hthird
    have hConnW : (H.induce {x : W | x ≠ w}).Connected := twoConnected_of_oneTough H hT hcard3 w
    let f : (H.induce {x : W | x ≠ w}) →g H := ⟨fun x => x.1, fun {_ _} h => h⟩
    obtain ⟨p⟩ := hConnW ⟨u, hwu.symm⟩ ⟨v, hwv.symm⟩
    exact ⟨p.map f⟩

/-! ### 1. Window production for the `Δ = s` cells -/

/-- **Window production at `Δ = s` (0 sorry)**: from the residual hypotheses and
`¬ IsTraceable G′`, the `JoinK1 G′` Hoa extractor produces a window `(W, S_W)` in `G` with
`z ∉ W`, `z ∉ S_W`, `Disjoint W S_W`, `N_G(w)\{z} ⊆ S_W`, `5 ≤ W.card`, `2·S_W.card + 4 ≤ 3s − 1`. -/
theorem delZ_joinK1_window_s [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) {s : ℕ} (hs7 : 7 ≤ s) (hs9 : s ≤ 9)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hn : Fintype.card V = 3 * s)
    (htough : IsOneTough (G.induce {v : V | v ≠ z}))
    (hnotTr : ¬ IsTraceable (G.induce {v : V | v ≠ z})) :
    ∃ W S_W : Finset V,
      W.Nonempty ∧ Disjoint W S_W ∧ z ∉ W ∧ z ∉ S_W ∧
      (∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W) ∧
      5 ≤ W.card ∧
      2 * S_W.card + 4 ≤ 3 * s - 1 := by
  classical
  let G' := G.induce {v : V | v ≠ z}
  have hcardV' : Fintype.card ({v : V | v ≠ z} : Set V) = 3 * s - 1 := by
    rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]; omega
  haveI : Nontrivial ({v : V | v ≠ z} : Set V) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hConn' : G'.Connected := connected_of_oneTough G' htough (by omega)
  have hminG' : ∀ v : ({v : V | v ≠ z} : Set V), s - 1 ≤ G'.degree v := delZ_degree_ge G z hrest
  have hn' : Fintype.card ({v : V | v ≠ z} : Set V) = 2 * (s - 1) + (s + 1) := by omega
  have hTough' : IsOneTough (JoinK1 G') := joinK1_delZ_isOneTough G z hConn' htough
  have hsigma3J : ∀ x y w : Option ({v : V | v ≠ z} : Set V), x ≠ y → x ≠ w → y ≠ w →
      ¬ (JoinK1 G').Adj x y → ¬ (JoinK1 G').Adj x w → ¬ (JoinK1 G').Adj y w →
      Fintype.card (Option ({v : V | v ≠ z} : Set V)) ≤
        (JoinK1 G').degree x + (JoinK1 G').degree y + (JoinK1 G').degree w := by
    intro x y w hxy hxw hyw h1 h2 h3
    have hc : Fintype.card (Option ({v : V | v ≠ z} : Set V)) ≤ 3 * s := by
      rw [Fintype.card_option, hcardV']; omega
    have hσ3 : 3 * s ≤ (JoinK1 G').degree x + (JoinK1 G').degree y + (JoinK1 G').degree w := by
      have h := joinK1_sigma3_ge G' hminG' h1 h2 h3 hxy hxw hyw
      omega
    exact hc.trans hσ3
  have hdom : ∀ (ℓ : ℕ), (∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec (JoinK1 G') ℓ')) →
      ∀ C₀ : CycleVec (JoinK1 G') ℓ, ∀ x ∉ C₀.verts, ∀ y ∉ C₀.verts, ¬ (JoinK1 G').Adj x y :=
    fun ℓ hmax C₀ x hx y hy => bmsv_theorem5 (JoinK1 G') hTough' hsigma3J C₀ hmax x y hx hy
  obtain ⟨W', S_W', hWne, hdisj, hW_nbr, hW_card, hSW_hi⟩ :=
    joinK1_hoa_window_extract G' hConn' (s := s - 1) (Δ := s + 1) (by omega)
      hminG' hn' hTough' hnotTr hdom
  let W : Finset V := W'.image Subtype.val
  let S_W : Finset V := S_W'.image Subtype.val
  have hW_card_V : W.card = W'.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hSW_card_V : S_W.card = S_W'.card := Finset.card_image_of_injective _ Subtype.val_injective
  refine ⟨W, S_W, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.card_pos.mp (by omega)
  · rw [Finset.disjoint_left]
    intro u huW huSW
    obtain ⟨a, haW, hua⟩ := Finset.mem_image.mp huW
    obtain ⟨b, hbSW, hub⟩ := Finset.mem_image.mp huSW
    have hba : b = a := Subtype.ext (hub.trans hua.symm)
    rw [hba] at hbSW
    exact (Finset.disjoint_left.mp hdisj) haW hbSW
  · intro hz; obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hz; exact a.2 ha
  · intro hz; obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hz; exact a.2 ha
  · intro w hwW u hu
    obtain ⟨a, haW, rfl⟩ := Finset.mem_image.mp hwW
    obtain ⟨huz, huN⟩ := Finset.mem_erase.mp hu
    have huN' : ⟨u, huz⟩ ∈ G'.neighborFinset a := by
      rw [G'.mem_neighborFinset]
      exact (G.mem_neighborFinset a.1 u).mp huN
    exact Finset.mem_image.mpr ⟨⟨u, huz⟩, hW_nbr a haW huN', rfl⟩
  · rw [hW_card_V]; omega
  · rw [hSW_card_V]; omega

/-! ### 2. Branch II, `a = 0`, miss ≤ 4 absorber (all `s = 7..9`) -/

/-- **Branch II `a = 0` miss ≤ 4 absorber at `Δ = s`, `s = 7..9` (0 sorry)**: from the window with
`S_W.card = s − 1` (`a = 0`), `5 ≤ W.card`, and every `x ∈ T` missing `≤ 4` of `Nw`, conclude
`(2s : ℝ) ≤ Ls G`.  This fills the `s = 8, 9` slot left open by
`R38_DelZ_BranchII_A0.delZ_branchII_a0_s7_d7_miss4`. -/
theorem delZ_branchII_miss4_a0_s (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ}
    (hs7 : 7 ≤ s) (hs9 : s ≤ 9)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hn : Fintype.card V = 3 * s)
    (W S_W : Finset V) (hWdisj : Disjoint W S_W) (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_all_z : ∀ w ∈ W, G.Adj w z)
    (w₀ : V) (hw₀W : w₀ ∈ W)
    (hSW_card : S_W.card = s - 1) (hW5 : 5 ≤ W.card)
    (hall : ∀ x ∈ Finset.univ.erase z \ (W ∪ S_W),
      ((G.neighborFinset w₀).erase z \ G.neighborFinset x).card ≤ 4) :
    (2 * s : ℝ) ≤ Ls G := by
  classical
  let Nw := (G.neighborFinset w₀).erase z
  let T : Finset V := Finset.univ.erase z \ (W ∪ S_W)
  have hNw_sub : Nw ⊆ S_W := hW_nbr w₀ hw₀W
  have hNw_card_ge : s - 1 ≤ Nw.card := by
    have hdeg := hrest w₀ (fun h => hzW (h ▸ hw₀W)); rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hz : z ∈ G.neighborFinset w₀ := (G.mem_neighborFinset w₀ z).mpr (hW_all_z w₀ hw₀W)
    dsimp only [Nw]; rw [Finset.card_erase_of_mem hz]; omega
  have hNw_eq : Nw = S_W := Finset.eq_of_subset_of_card_le hNw_sub (by omega)
  have hNw_card : Nw.card = s - 1 := by rw [hNw_eq, hSW_card]
  have hT_card_le : T.card ≤ 2 * s - 5 := by
    dsimp only [T]
    have hz_not_WSW : z ∉ W ∪ S_W := fun h => (Finset.mem_union.mp h).elim hzW hzSW
    have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), Finset.mem_univ x⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hWSW_sub,
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
        Finset.card_union_of_disjoint hWdisj, hn, hSW_card]
    omega
  have hall' : ∀ x ∈ T, (Nw \ G.neighborFinset x).card ≤ 4 := by
    intro x hx; simpa [Nw, T] using hall x hx
  have hineq : T.card * Nat.choose 4 2 < 4 * Nat.choose Nw.card 2 := by
    calc T.card * Nat.choose 4 2 ≤ (2 * s - 5) * Nat.choose 4 2 := Nat.mul_le_mul_right _ hT_card_le
      _ < 4 * Nat.choose (s - 1) 2 := by
        interval_cases s <;> first | omega | decide
      _ = 4 * Nat.choose Nw.card 2 := by rw [hNw_card]
  obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T (u := 2) (m := 4) (k := 4) hall' hineq
  have hU1 : 1 ≤ U.card := by omega
  have hW_hit : ∀ w ∈ W, ∃ u' ∈ U, G.Adj u' w :=
    delZ_W_hit_of_a0 G z hrest W S_W hzW hW_nbr hW_all_z hSW_card U
      (fun u' hu' => hNw_eq ▸ (hUsub hu')) hU1
  have hbound : (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card +
      (S_W \ Nw).card + 2 + 1 ≤ s := by
    have hRTle : (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card ≤ 3 := by omega
    have hM0 : (S_W \ Nw).card = 0 := by rw [hNw_eq, Finset.sdiff_self, Finset.card_empty]
    omega
  have h := delZ_branchII_cds_absorption G hConn z (s := s) (Δ := s) (u := 2)
      (by omega : Fintype.card V = 2 * s + s) W S_W hWdisj hzW hzSW hW_all_z w₀ hw₀W
      U hUsub hUc hW_hit (by simpa [Nw, T] using hbound)
  exact h

/-! ### 3. Branch II re-absorption glue at `Δ = s` -/

/-- **Branch II re-absorption at `Δ = s`, all slack `a`, all `s = 7..9` (0 sorry)**: from the window
`(W, S_W)` with every `w ∈ W` adjacent to `z`, `5 ≤ W.card`, `s − 3 ≤ W.card` and
`2·S_W.card + 4 ≤ 3s`, conclude `(2s : ℝ) ≤ Ls G`.

The extra hypothesis `s − 3 ≤ W.card` is automatic for `s ∈ {7,8}` from `5 ≤ W.card`; for `s = 9`
it means `6 ≤ W.card`.  (The single remaining edge `s = 9 ∧ W.card = 5 ∧ miss = 5` is documented
in the finite-kernel section of the file header.) -/
theorem delZ_branchII_window_s (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ}
    (hs7 : 7 ≤ s) (hs9 : s ≤ 9)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hn : Fintype.card V = 3 * s)
    (W S_W : Finset V) (hWdisj : Disjoint W S_W) (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_all_z : ∀ w ∈ W, G.Adj w z)
    (w₀ : V) (hw₀W : w₀ ∈ W)
    (hW5 : 5 ≤ W.card) (hW_ge : s - 3 ≤ W.card)
    (hSW_hi : 2 * S_W.card + 4 ≤ 3 * s) :
    (2 * s : ℝ) ≤ Ls G := by
  classical
  let Nw := (G.neighborFinset w₀).erase z
  let T : Finset V := Finset.univ.erase z \ (W ∪ S_W)
  have hNw_sub : Nw ⊆ S_W := hW_nbr w₀ hw₀W
  have hSW_ge : s - 1 ≤ S_W.card := by
    have hdeg := hrest w₀ (fun h => hzW (h ▸ hw₀W)); rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hz : z ∈ G.neighborFinset w₀ := (G.mem_neighborFinset w₀ z).mpr (hW_all_z w₀ hw₀W)
    have hNw_ge : s - 1 ≤ Nw.card := by
      dsimp only [Nw]; rw [Finset.card_erase_of_mem hz]; omega
    exact le_trans hNw_ge (Finset.card_le_card hNw_sub)
  let a := S_W.card - (s - 1)
  have hSW_card : S_W.card = s - 1 + a := by omega
  by_cases hCase2 : ∃ x₀ ∈ T, s + 2 ≤ W.card + (Nw \ G.neighborFinset x₀).card
  · obtain ⟨x₀, hx₀T, hmiss⟩ := hCase2
    exact delZ_case2b_branchII_s G hConn z (s := s) (a := a) hs7 hs9 hrest hn
      W S_W hWdisj hzW hzSW hW_nbr hW_all_z w₀ hw₀W hSW_card (by omega) x₀ hx₀T
      (by simpa [Nw] using hmiss)
  · push Not at hCase2
    have hall : ∀ x ∈ T, (Nw \ G.neighborFinset x).card ≤ 4 := by
      intro x hx
      have hnx := hCase2 x hx
      omega
    by_cases ha0 : a = 0
    · have hSW0 : S_W.card = s - 1 := by omega
      exact delZ_branchII_miss4_a0_s G hConn z (s := s) hs7 hs9 hrest hn
        W S_W hWdisj hzW hzSW hW_nbr hW_all_z w₀ hw₀W hSW0 hW5
        (by simpa [Nw, T] using hall)
    · have ha1 : 1 ≤ a := by omega
      have ha_s : 2 * a + 2 ≤ s := by omega
      exact delZ_branchII_miss4_s G hConn z (s := s) (a := a) hs7 hs9 ha1 ha_s hrest hn
        W S_W hWdisj hzW hzSW hW_nbr hW_all_z w₀ hw₀W hSW_card hW5
        (by simpa [Nw, T] using hall)

#print axioms WOWII190.connected_of_oneTough
#print axioms WOWII190.delZ_joinK1_window_s
#print axioms WOWII190.delZ_branchII_miss4_a0_s
#print axioms WOWII190.delZ_branchII_window_s

end WOWII190
