import WOWII190.DelZ_SmallDelta_S7to9

/-!
# `DelZ_SmallDelta_S7.lean` — Unconditional `2s + 1 ≤ n ≤ 2s + 4` closure for `7 ≤ s` (in particular `s = 7`)

Completes the unconditional closure of `2s + 1 ≤ n ≤ 2s + 4` (`Δ ∈ {1, 2, 3, 4}`) down to **`7 ≤ s`**
(closing `s = 7, 15 ≤ n ≤ 18` unconditionally without `IsOneTough`):

1. `delZ_smallDelta_k1_s7`: lowers `delZ_smallDelta_k1` (`|S| = 1`) from `8 ≤ s` to **`7 ≤ s`** by
   using `hdz : G.degree z < s` when `|C_a| = s + 3 = 10, |C_b| = s - 1 = 6` (`C_b ⊆ N(z)` forces
   `N(z) = C_b`, upgrading internal degrees in `C_a` from `5` to `6`, so `6 + 6 = 12 ≥ 11`).
2. `delZ_smallDelta_a1_s7`: lowers `delZ_smallDelta_a1` (`|S| = s`) from `8 ≤ s` to **`7 ≤ s`** by
   picking `x1 ∈ A1 ∩ A2` and `x2 ∈ A0` independently (`D = {x2, x1, w0}`, `|D| ≤ 3 = Δ`) in
   `Δ = 3, ¬ hS2`, and using `24 < 7 * 6` / `24 < 6 * 5` in `Δ = 4`.
3. `delZ_smallDelta_a2_s7`: lowers `delZ_smallDelta_a2` (`|S| = s + 1, Δ = 4`) from `8 ≤ s` to
   **`7 ≤ s`** using `|T0| ≥ s - 4 ≥ 3` (`2 * (s - 1) < 3 * (s - 1)`).
4. `delZ_close_2s1_to_2s4_uncond_s7`: combines `delZ_close_2s1_to_2s4_s7`, `delZ_smallDelta_a0_s7`,
   `delZ_smallDelta_k_mid_absurd_s7` (all from `DelZ_SmallDelta_S7to9`) with `delZ_smallDelta_k1_s7`,
   `delZ_smallDelta_a1_s7`, and `delZ_smallDelta_a2_s7`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`k = 1` (`|S| = 1`) small-`Δ` engine lowered to `7 ≤ s` (0 sorry)**:
Uses `hdz : G.degree z < s` at the single tight point (`s = 7, Δ = 4, |C_a| = 10, |C_b| = 6`):
`|C_b| = s - 1` forces `C_b ⊆ N(z)`, hence `N(z) = C_b` and no vertex in `C_a` is adjacent to `z`,
upgrading the internal degree bound in `C_a` from `s - 2 = 5` to `s - 1 = 6` (`6 + 6 = 12 ≥ 11`). -/
lemma delZ_smallDelta_k1_s7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ : ℕ}
    (hs : 7 ≤ s) (hΔ1 : 1 ≤ Δ) (hΔ4 : Δ ≤ 4)
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (hLs : Ls G < 2 * (s : ℝ))
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 1)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    IsTraceable G := by
  classical
  obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hScard
  have huz : u ≠ z := fun h => hzS (h ▸ mem_singleton_self u)
  let C0 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ ({u} : Finset V), f ⟨w, h⟩ = 0)
  let C1 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ ({u} : Finset V), f ⟨w, h⟩ = 1)
  have hz0 : z ∉ C0 := fun h => by simp only [C0, mem_filter] at h; exact h.2.choose.1 rfl
  have hz1 : z ∉ C1 := fun h => by simp only [C1, mem_filter] at h; exact h.2.choose.1 rfl
  have hu0 : u ∉ C0 := fun h => by simp only [C0, mem_filter] at h; exact h.2.choose.2 (mem_singleton_self u)
  have hu1 : u ∉ C1 := fun h => by simp only [C1, mem_filter] at h; exact h.2.choose.2 (mem_singleton_self u)
  have hdisj : Disjoint C0 C1 := by
    rw [Finset.disjoint_left]; intro w h0 h1
    simp only [C0, C1, mem_filter, mem_univ, true_and] at h0 h1
    exact absurd (h0.choose_spec.symm.trans h1.choose_spec) (by decide)
  have hpart : ∀ v : V, v ≠ z → v ≠ u → v ∈ C0 ∨ v ∈ C1 := by
    intro v hvz hvu
    have hvn : v ∉ ({u} : Finset V) := fun h => hvu (mem_singleton.mp h)
    have hfin : f ⟨v, hvz, hvn⟩ = 0 ∨ f ⟨v, hvz, hvn⟩ = 1 := by
      have := (f ⟨v, hvz, hvn⟩).isLt
      rcases (show (f ⟨v, hvz, hvn⟩).1 = 0 ∨ (f ⟨v, hvz, hvn⟩).1 = 1 by omega) with h0 | h1
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h1)
    rcases hfin with h0 | h1
    · exact Or.inl (mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvn⟩, h0⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvn⟩, h1⟩)
  have hno01 : ∀ a ∈ C0, ∀ b ∈ C1, ¬ G.Adj a b := by
    intro a ha b hb hadj
    simp only [C0, C1, mem_filter, mem_univ, true_and] at ha hb
    obtain ⟨ha', e0⟩ := ha; obtain ⟨hb', e1⟩ := hb
    exact absurd (e0.symm.trans ((hno ⟨a, ha'⟩ ⟨b, hb'⟩ hadj).trans e1)) (by decide)
  have hcard_sum : C0.card + C1.card + 2 = Fintype.card V := by
    have hun : insert z (insert u (C0 ∪ C1)) = Finset.univ := by
      ext v; simp only [mem_insert, mem_union, mem_univ, iff_true]
      by_cases hvz : v = z
      · exact Or.inl hvz
      · by_cases hvu : v = u
        · exact Or.inr (Or.inl hvu)
        · exact Or.inr (Or.inr (hpart v hvz hvu))
    have h := congrArg Finset.card hun
    rw [card_insert_of_notMem (by simp [huz.symm, hz0, hz1]),
        card_insert_of_notMem (by simp [hu0, hu1]),
        card_union_of_disjoint hdisj, card_univ] at h
    omega
  have hC0_min : ∀ v ∈ C0, s - 2 ≤ (G.neighborFinset v ∩ C0).card := by
    intro v hv
    have hsub : G.neighborFinset v ⊆ insert z (insert u (G.neighborFinset v ∩ C0)) := fun y hy => by
      have hadj : G.Adj v y := (G.mem_neighborFinset v y).mp hy
      by_cases hyz : y = z
      · rw [hyz]; exact mem_insert_self z _
      · by_cases hyu : y = u
        · exact mem_insert_of_mem (by rw [hyu]; exact mem_insert_self u _)
        · rcases hpart y hyz hyu with hy0 | hy1
          · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hy, hy0⟩))
          · exact absurd hadj (hno01 v hv y hy1)
    have h1 := card_le_card hsub
    have h2 := card_insert_le (a := z) (s := insert u (G.neighborFinset v ∩ C0))
    have h3 := card_insert_le (a := u) (s := G.neighborFinset v ∩ C0)
    have hdeg := hrest v (fun h => hz0 (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hC1_min : ∀ v ∈ C1, s - 2 ≤ (G.neighborFinset v ∩ C1).card := by
    intro v hv
    have hsub : G.neighborFinset v ⊆ insert z (insert u (G.neighborFinset v ∩ C1)) := fun y hy => by
      have hadj : G.Adj v y := (G.mem_neighborFinset v y).mp hy
      by_cases hyz : y = z
      · rw [hyz]; exact mem_insert_self z _
      · by_cases hyu : y = u
        · exact mem_insert_of_mem (by rw [hyu]; exact mem_insert_self u _)
        · rcases hpart y hyz hyu with hy0 | hy1
          · exact absurd hadj.symm (hno01 y hy0 v hv)
          · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hy, hy1⟩))
    have h1 := card_le_card hsub
    have h2 := card_insert_le (a := z) (s := insert u (G.neighborFinset v ∩ C1))
    have h3 := card_insert_le (a := u) (s := G.neighborFinset v ∩ C1)
    have hdeg := hrest v (fun h => hz1 (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hC0_ge : s - 1 ≤ C0.card := by
    obtain ⟨w, hw⟩ := hf 0
    have hwC0 : w.1 ∈ C0 := mem_filter.mpr ⟨mem_univ w.1, w.2, hw⟩
    have hsub : G.neighborFinset w.1 ∩ C0 ⊆ C0.erase w.1 := fun y hy =>
      mem_erase.mpr ⟨((G.mem_neighborFinset w.1 y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
    have h1 := card_le_card hsub; rw [card_erase_of_mem hwC0] at h1
    have := hC0_min w.1 hwC0; omega
  have hC1_ge : s - 1 ≤ C1.card := by
    obtain ⟨w, hw⟩ := hf 1
    have hwC1 : w.1 ∈ C1 := mem_filter.mpr ⟨mem_univ w.1, w.2, hw⟩
    have hsub : G.neighborFinset w.1 ∩ C1 ⊆ C1.erase w.1 := fun y hy =>
      mem_erase.mpr ⟨((G.mem_neighborFinset w.1 y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
    have h1 := card_le_card hsub; rw [card_erase_of_mem hwC1] at h1
    have := hC1_min w.1 hwC1; omega
  have hHC_side : ∀ (Ca Cb : Finset V),
      z ∉ Ca → z ∉ Cb → u ∉ Ca → u ∉ Cb → Disjoint Ca Cb →
      (∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb) →
      Ca.card + Cb.card + 2 = Fintype.card V →
      (∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b) →
      s - 1 ≤ Ca.card → s - 1 ≤ Cb.card →
      (∀ v ∈ Ca, s - 2 ≤ (G.neighborFinset v ∩ Ca).card) →
      ∀ a ∈ Ca, ∀ b ∈ Ca, a ≠ b →
        ∃ P : PathVec G (Ca.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Ca := by
    intro Ca Cb hza hzb hua hub hdj hp hcs hnab hCa_ge hCb_ge hCa_min a ha b hb hab
    refine hamPath_in_finset_of_ore G Ca (by omega) ?_ ha hb hab
    intro x hx y hy _ _
    by_cases hCa_le : Ca.card + 1 ≤ 2 * (s - 2)
    · have h1 := hCa_min x hx; have h2 := hCa_min y hy; omega
    · have hCb_eq : Cb.card = s - 1 := by omega
      have hCb_sub_Nz : Cb ⊆ G.neighborFinset z := fun w hw => by
        by_contra hnotz
        have hsub : G.neighborFinset w ⊆ insert u (Cb.erase w) := fun t ht => by
          have hadj := (G.mem_neighborFinset w t).mp ht
          by_cases htz : t = z
          · exact False.elim (hnotz ((G.mem_neighborFinset z w).mpr (htz ▸ hadj).symm))
          · by_cases htu : t = u
            · rw [htu]; exact mem_insert_self u _
            · rcases hp t htz htu with hta | htb
              · exact absurd hadj.symm (hnab t hta w hw)
              · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, htb⟩)
        have h1 := (card_le_card hsub).trans (card_insert_le u (Cb.erase w))
        rw [card_erase_of_mem hw] at h1
        have hdeg := hrest w (fun h => hzb (h ▸ hw)); rw [← G.card_neighborFinset_eq_degree] at hdeg
        omega
      have hNz_eq_Cb : G.neighborFinset z = Cb :=
        (Finset.eq_of_subset_of_card_le hCb_sub_Nz (by rw [G.card_neighborFinset_eq_degree]; omega)).symm
      have hCa_min1 : ∀ v ∈ Ca, s - 1 ≤ (G.neighborFinset v ∩ Ca).card := fun v hv => by
        have hsub : G.neighborFinset v ⊆ insert u (G.neighborFinset v ∩ Ca) := fun t ht => by
          have hadj := (G.mem_neighborFinset v t).mp ht
          by_cases htz : t = z
          · have hvNz : v ∈ G.neighborFinset z := (G.mem_neighborFinset z v).mpr (htz ▸ hadj).symm
            rw [hNz_eq_Cb] at hvNz
            exact absurd hvNz (Finset.disjoint_left.mp hdj hv)
          · by_cases htu : t = u
            · rw [htu]; exact mem_insert_self u _
            · rcases hp t htz htu with hta | htb
              · exact mem_insert_of_mem (mem_inter.mpr ⟨ht, hta⟩)
              · exact absurd hadj (hnab v hv t htb)
        have h1 := (card_le_card hsub).trans (card_insert_le u (G.neighborFinset v ∩ Ca))
        have hdeg := hrest v (fun h => hza (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg
        omega
      have h1 := hCa_min1 x hx; have h2 := hCa_min1 y hy; omega
  have hHC0 : ∀ a ∈ C0, ∀ b ∈ C0, a ≠ b →
      ∃ P : PathVec G (C0.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ C0 :=
    hHC_side C0 C1 hz0 hz1 hu0 hu1 hdisj hpart hcard_sum hno01 hC0_ge hC1_ge hC0_min
  have hHC1 : ∀ a ∈ C1, ∀ b ∈ C1, a ≠ b →
      ∃ P : PathVec G (C1.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ C1 :=
    hHC_side C1 C0 hz1 hz0 hu1 hu0 hdisj.symm (fun v hvz hvu => (hpart v hvz hvu).symm)
      (by omega) (fun a ha b hb h => hno01 b hb a ha h.symm) hC1_ge hC0_ge hC1_min
  let U0 := G.neighborFinset u ∩ C0
  let U1 := G.neighborFinset u ∩ C1
  have hU0c : U0.card = (G.neighborFinset u ∩ C0).card := rfl
  have hU1c : U1.card = (G.neighborFinset u ∩ C1).card := rfl
  have hu_sum : s - 1 ≤ U0.card + U1.card := by
    have hsub : G.neighborFinset u ⊆ insert z (U0 ∪ U1) := fun y hy => by
      have hadj : G.Adj u y := (G.mem_neighborFinset u y).mp hy
      by_cases hyz : y = z
      · rw [hyz]; exact mem_insert_self z _
      · have hyu : y ≠ u := hadj.ne.symm
        rcases hpart y hyz hyu with hy0 | hy1
        · exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨hy, hy0⟩))
        · exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨hy, hy1⟩))
    have h1 := card_le_card hsub; have h2 := card_insert_le (a := z) (s := U0 ∪ U1); have h3 := card_union_le U0 U1
    have hdeg := hrest u huz; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  by_cases hU0_e : U0 = ∅
  · exact k1_traceable_of_u_empty G hConn z u huz C0 C1 (by omega) (by omega) hdisj hz0 hz1 hu0 hu1
      hcard_sum hno01 hHC0 hHC1 hU0_e (by rw [hU0_e, card_empty] at hu_sum; omega)
  · by_cases hU1_e : U1 = ∅
    · exact k1_traceable_of_u_empty G hConn z u huz C1 C0 (by omega) (by omega) hdisj.symm hz1 hz0 hu1 hu0
        (by omega) (fun a ha b hb h => hno01 b hb a ha h.symm) hHC1 hHC0 hU1_e
        (by rw [hU1_e, card_empty] at hu_sum; omega)
    · have hU0_ne : U0.Nonempty := nonempty_iff_ne_empty.mpr hU0_e
      have hU1_ne : U1.Nonempty := nonempty_iff_ne_empty.mpr hU1_e
      have hglue_diff : ∀ (Ca Cb : Finset V), 3 ≤ Ca.card → 3 ≤ Cb.card → Disjoint Ca Cb →
          z ∉ Ca → z ∉ Cb → u ∉ Ca → u ∉ Cb → Ca.card + Cb.card + 2 = Fintype.card V →
          (∀ a ∈ Ca, ∀ b ∈ Ca, a ≠ b →
            ∃ P : PathVec G (Ca.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Ca) →
          (∀ a ∈ Cb, ∀ b ∈ Cb, a ≠ b →
            ∃ P : PathVec G (Cb.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Cb) →
          (G.neighborFinset u ∩ Cb).Nonempty →
          (∃ za ∈ Ca, ∃ ua ∈ Ca, za ≠ ua ∧ G.Adj z za ∧ G.Adj u ua) → IsTraceable G := by
        intro Ca Cb hCa3 hCb3 hdj hza hzb hua hub hcs hHCa hHCb hUb ⟨za, hzaC, ua, huaC, hne, hadj_z, hadj_u⟩
        obtain ⟨ub, hub'⟩ := hUb
        have hubC : ub ∈ Cb := (mem_inter.mp hub').2
        have hadj_ub : G.Adj u ub := (G.mem_neighborFinset u ub).mp (mem_inter.mp hub').1
        obtain ⟨bb, hbb⟩ := card_pos.mp (by rw [card_erase_of_mem hubC]; omega : 0 < (Cb.erase ub).card)
        obtain ⟨Pa, hPa0, hPal, hPaC⟩ := hHCa za hzaC ua huaC hne
        obtain ⟨Pb, hPb0, _, hPbC⟩ := hHCb ub hubC bb (mem_erase.mp hbb).2 (mem_erase.mp hbb).1.symm
        let Qa := Pa.consHead z (fun i h => hza (h ▸ hPaC i)) (hPa0 ▸ hadj_z)
        let Qb := Pb.consHead u (fun i h => hub (h ▸ hPbC i)) (hPb0 ▸ hadj_ub)
        have hQal : Qa.f (Fin.last _) = ua := by
          dsimp only [Qa, PathVec.consHead]
          have hnz : ¬ ((Fin.last (Ca.card - 1 + 1)).1 = 0) := by simp
          simp only [hnz, ↓reduceDIte]
          convert hPal using 2; exact Fin.ext (by simp)
        have hQb0 : Qb.f 0 = u := by simp [Qb, PathVec.consHead]
        have hQdisj : ∀ i j, Qa.f i ≠ Qb.f j := by
          intro i j; dsimp only [Qa, Qb, PathVec.consHead]
          split_ifs with h1 h2 h2
          · exact huz.symm
          · exact fun h => hzb (h ▸ hPbC _)
          · exact fun h => hua (h ▸ hPaC _)
          · exact fun h => (Finset.disjoint_left.mp hdj) (hPaC _) (h ▸ hPbC _)
        exact isTraceable_of_pathVec_card G (Qa.appendEdge Qb hQdisj (by rw [hQal, hQb0]; exact hadj_u.symm)) (by omega)
      have hglue_zu : ∀ (Ca Cb : Finset V), 3 ≤ Ca.card → 3 ≤ Cb.card → Disjoint Ca Cb →
          z ∉ Ca → z ∉ Cb → u ∉ Ca → u ∉ Cb → Ca.card + Cb.card + 2 = Fintype.card V →
          (∀ a ∈ Ca, ∀ b ∈ Ca, a ≠ b →
            ∃ P : PathVec G (Ca.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Ca) →
          (∀ a ∈ Cb, ∀ b ∈ Cb, a ≠ b →
            ∃ P : PathVec G (Cb.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Cb) →
          (G.neighborFinset u ∩ Cb).Nonempty →
          (∃ za ∈ Ca, G.Adj z za) → G.Adj z u → IsTraceable G := by
        intro Ca Cb hCa3 hCb3 hdj hza hzb hua hub hcs hHCa hHCb hUb ⟨za, hzaC, hadj_z⟩ hadj_zu
        obtain ⟨aa, haa⟩ := card_pos.mp (by rw [card_erase_of_mem hzaC]; omega : 0 < (Ca.erase za).card)
        obtain ⟨ub, hub'⟩ := hUb
        have hubC : ub ∈ Cb := (mem_inter.mp hub').2
        have hadj_ub : G.Adj u ub := (G.mem_neighborFinset u ub).mp (mem_inter.mp hub').1
        obtain ⟨bb, hbb⟩ := card_pos.mp (by rw [card_erase_of_mem hubC]; omega : 0 < (Cb.erase ub).card)
        obtain ⟨Pa, _, hPal, hPaC⟩ := hHCa aa (mem_erase.mp haa).2 za hzaC (mem_erase.mp haa).1
        obtain ⟨Pb, hPb0, _, hPbC⟩ := hHCb ub hubC bb (mem_erase.mp hbb).2 (mem_erase.mp hbb).1.symm
        let Qa := Pa.snocTail z (fun i h => hza (h ▸ hPaC i)) (hPal ▸ hadj_z.symm)
        let Qb := Pb.consHead u (fun i h => hub (h ▸ hPbC i)) (hPb0 ▸ hadj_ub)
        have hQal : Qa.f (Fin.last _) = z := by simp [Qa, PathVec.snocTail]
        have hQb0 : Qb.f 0 = u := by simp [Qb, PathVec.consHead]
        have hQdisj : ∀ i j, Qa.f i ≠ Qb.f j := by
          intro i j; dsimp only [Qa, Qb, PathVec.snocTail, PathVec.consHead]
          split_ifs with h1 h2 h2
          · exact fun h => hua (h ▸ hPaC _)
          · exact fun h => (Finset.disjoint_left.mp hdj) (hPaC _) (h ▸ hPbC _)
          · exact huz.symm
          · exact fun h => hzb (h ▸ hPbC _)
        exact isTraceable_of_pathVec_card G (Qa.appendEdge Qb hQdisj (by rw [hQal, hQb0]; exact hadj_zu)) (by omega)
      have hsingle_absurd : ∀ (Ca Cb : Finset V) (za : V),
          z ∉ Ca → z ∉ Cb → u ∉ Ca → u ∉ Cb → Disjoint Ca Cb →
          (∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb) →
          Ca.card + Cb.card = 2 * s + Δ - 2 →
          (∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b) →
          za ∈ Ca → G.Adj z za → G.Adj u za →
          (∀ w ∈ Ca, G.Adj z w → w = za) →
          (∀ w ∈ Ca, G.Adj u w → w = za) →
          (∀ w ∈ Cb, ¬ G.Adj z w) → ¬ G.Adj z u → False := by
        intro Ca Cb za hza hzb hua hub hdj hp hcs hnab hzaC hzza huza hZa hUa hZb hnzu
        let Na := G.neighborFinset za ∩ Ca
        let Ub := G.neighborFinset u ∩ Cb
        have hNa_c : s - 2 ≤ Na.card := by
          have hsub : G.neighborFinset za ⊆ insert z (insert u Na) := fun y hy => by
            have hadj : G.Adj za y := (G.mem_neighborFinset za y).mp hy
            by_cases hyz : y = z
            · rw [hyz]; exact mem_insert_self z _
            · by_cases hyu : y = u
              · exact mem_insert_of_mem (by rw [hyu]; exact mem_insert_self u _)
              · rcases hp y hyz hyu with hya | hyb
                · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hy, hya⟩))
                · exact absurd hadj (hnab za hzaC y hyb)
          have h1 := card_le_card hsub; have h2 := card_insert_le (a := z) (s := insert u Na)
          have h3 := card_insert_le (a := u) (s := Na)
          have hdeg := hrest za (fun h => hza (h ▸ hzaC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
        have hUb_c : s - 1 ≤ Ub.card := by
          have hsub : G.neighborFinset u ⊆ insert za Ub := fun y hy => by
            have hadj : G.Adj u y := (G.mem_neighborFinset u y).mp hy
            by_cases hyz : y = z
            · exact absurd (hyz ▸ hadj).symm hnzu
            · have hyu : y ≠ u := hadj.ne.symm
              rcases hp y hyz hyu with hya | hyb
              · rw [hUa y hya hadj]; exact mem_insert_self za _
              · exact mem_insert_of_mem (mem_inter.mpr ⟨hy, hyb⟩)
          have h1 := card_le_card hsub; have h2 := card_insert_le (a := za) (s := Ub)
          have hdeg := hrest u huz; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
        have hCa_ge : s + 1 ≤ Ca.card := by
          have hsub : Na ⊆ Ca.erase za := fun y hy =>
            mem_erase.mpr ⟨((G.mem_neighborFinset za y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
          obtain ⟨w, hw⟩ := card_pos.mp (by have := card_le_card hsub; omega : 0 < (Ca.erase za).card)
          have hwC : w ∈ Ca := (mem_erase.mp hw).2; have hwne : w ≠ za := (mem_erase.mp hw).1
          have hNw : G.neighborFinset w ⊆ Ca.erase w := fun y hy => by
            have hadj : G.Adj w y := (G.mem_neighborFinset w y).mp hy
            by_cases hyz : y = z
            · exact absurd (hZa w hwC (hyz ▸ hadj).symm) hwne
            · by_cases hyu : y = u
              · exact absurd (hUa w hwC (hyu ▸ hadj).symm) hwne
              · rcases hp y hyz hyu with hya | hyb
                · exact mem_erase.mpr ⟨hadj.ne.symm, hya⟩
                · exact absurd hadj (hnab w hwC y hyb)
          have h1 := card_le_card hNw; rw [card_erase_of_mem hwC] at h1
          have hdeg := hrest w (fun h => hza (h ▸ hwC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
        have hCb_ge : s ≤ Cb.card := by
          have hCb_pos : 0 < Cb.card := by
            have h1 : 0 < Ub.card := by have hh := hUb_c; omega
            exact lt_of_lt_of_le h1 (card_le_card (inter_subset_right : Ub ⊆ Cb))
          obtain ⟨w, hw⟩ := card_pos.mp hCb_pos
          have hNw : G.neighborFinset w ⊆ insert u (Cb.erase w) := fun y hy => by
            have hadj : G.Adj w y := (G.mem_neighborFinset w y).mp hy
            by_cases hyz : y = z
            · exact absurd (hyz ▸ hadj).symm (hZb w hw)
            · by_cases hyu : y = u
              · rw [hyu]; exact mem_insert_self u _
              · rcases hp y hyz hyu with hya | hyb
                · exact absurd hadj.symm (hnab y hya w hw)
                · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, hyb⟩)
          have h1 := card_le_card hNw; have h2 := card_insert_le (a := u) (s := Cb.erase w)
          rw [card_erase_of_mem hw] at h2
          have hdeg := hrest w (fun h => hzb (h ▸ hw)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
        let Ba := Ca \ insert za Na
        have hBa_c : Ba.card ≤ 3 := by
          have hsub : insert za Na ⊆ Ca := insert_subset hzaC inter_subset_right
          have hza_n : za ∉ Na := fun h => G.irrefl ((G.mem_neighborFinset za za).mp (mem_inter.mp h).1)
          have hle := card_le_card hsub
          have hsd := Finset.card_sdiff_of_subset hsub
          have hBac : Ba.card = (Ca \ insert za Na).card := rfl
          rw [card_insert_of_notMem hza_n] at hle hsd
          omega
        have hBa_miss : ∀ w ∈ Ba, (Na.filter (fun x => ¬ G.Adj x w)).card ≤ 1 := by
          intro w hw
          have hwC : w ∈ Ca := (mem_sdiff.mp hw).1; have hwn : w ∉ insert za Na := (mem_sdiff.mp hw).2
          have hwne : w ≠ za := fun h => hwn (h ▸ mem_insert_self za Na)
          have hNw : G.neighborFinset w ⊆ Ca.erase w := fun y hy => by
            have hadj : G.Adj w y := (G.mem_neighborFinset w y).mp hy
            by_cases hyz : y = z
            · exact absurd (hZa w hwC (hyz ▸ hadj).symm) hwne
            · by_cases hyu : y = u
              · exact absurd (hUa w hwC (hyu ▸ hadj).symm) hwne
              · rcases hp y hyz hyu with hya | hyb
                · exact mem_erase.mpr ⟨hadj.ne.symm, hya⟩
                · exact absurd hadj (hnab w hwC y hyb)
          have hsub : Na.filter (fun x => ¬ G.Adj x w) ⊆ (Ca.erase w) \ G.neighborFinset w := fun x hx => by
            have hxN : x ∈ Na := (mem_filter.mp hx).1
            have hxne : x ≠ w := fun h => hwn (mem_insert_of_mem (h ▸ hxN))
            exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxne, (inter_subset_right : Na ⊆ Ca) hxN⟩,
              fun hm => (mem_filter.mp hx).2 ((G.mem_neighborFinset w x).mp hm).symm⟩
          have h1 := card_le_card hsub; have h2 := card_le_card hNw
          rw [Finset.card_sdiff_of_subset hNw, card_erase_of_mem hwC] at h1
          have hdeg := hrest w (fun h => hza (h ▸ hwC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
        obtain ⟨va, hvaNa, hva0⟩ := exists_single_avg G Na Ba (r := 1) (m := 0) hBa_miss (by omega)
        have hva_dom : ∀ w ∈ Ba, G.Adj va w := by
          intro w hw
          by_contra hna
          have hpos : 0 < (Ba.filter (fun x => ¬ G.Adj va x)).card :=
            card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, hna⟩⟩
          omega
        by_cases hCb_s : Cb.card = s
        · let D : Finset V := insert va (insert u ({za} : Finset V))
          have hD_card : D.card ≤ Δ := by
            have h1 := card_insert_le (a := va) (s := insert u ({za} : Finset V))
            have h2 := card_insert_le (a := u) (s := ({za} : Finset V))
            rw [card_singleton] at h2; dsimp only [D]; omega
          have hD_conn : IsConnectedSet G D := by
            have h0 : IsConnectedSet G ({za} : Finset V) := ⟨⟨za, mem_singleton_self za⟩, fun x hx y hy => by
              rw [mem_singleton.mp hx, mem_singleton.mp hy]; exact rIn_refl G _ (mem_singleton_self za)⟩
            have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self za) huza
            have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self za))
              ((G.mem_neighborFinset za va).mp (mem_inter.mp hvaNa).1).symm
            exact h2
          have hD_dom : IsDomSet G D := by
            intro v
            by_cases hvz : v = z
            · exact ⟨za, by simp [D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z za).mpr hzza)⟩
            · by_cases hvu : v = u
              · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u _⟩
              · rcases hp v hvz hvu with hva | hvb
                · by_cases hvN : v ∈ insert za Na
                  · rcases mem_insert.mp hvN with hveq | hvN'
                    · exact ⟨za, by simp [D], by rw [hveq]; exact mem_insert_self za _⟩
                    · exact ⟨za, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v za).mpr
                        ((G.mem_neighborFinset za v).mp (mem_inter.mp hvN').1).symm)⟩
                  · exact ⟨va, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v va).mpr (hva_dom v (mem_sdiff.mpr ⟨hva, hvN⟩)).symm)⟩
                · have hvU : v ∈ Ub := by
                    by_contra hvnU
                    have hNw : G.neighborFinset v ⊆ Cb.erase v := fun y hy => by
                      have hadj : G.Adj v y := (G.mem_neighborFinset v y).mp hy
                      by_cases hyz : y = z
                      · exact absurd (hyz ▸ hadj).symm (hZb v hvb)
                      · by_cases hyu : y = u
                        · exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr (hyu ▸ hadj).symm, hvb⟩) hvnU
                        · rcases hp y hyz hyu with hya | hyb
                          · exact absurd hadj.symm (hnab y hya v hvb)
                          · exact mem_erase.mpr ⟨hadj.ne.symm, hyb⟩
                    have h1 := card_le_card hNw; rw [card_erase_of_mem hvb] at h1
                    have hdeg := hrest v (fun h => hzb (h ▸ hvb)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
                  exact ⟨u, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v u).mpr
                    ((G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1).symm)⟩
          have hls := ls_ge_of_cds G D hD_conn hD_dom
          have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
            exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
          linarith
        · have hCb_s1 : Cb.card = s + 1 := by omega
          have hΔ_eq4 : Δ = 4 := by omega
          obtain ⟨vb, hvbUb⟩ := card_pos.mp (by omega : 0 < Ub.card)
          let D : Finset V := insert vb (insert va (insert u ({za} : Finset V)))
          have hD_card : D.card ≤ Δ := by
            have h1 := card_insert_le (a := vb) (s := insert va (insert u ({za} : Finset V)))
            have h2 := card_insert_le (a := va) (s := insert u ({za} : Finset V))
            have h3 := card_insert_le (a := u) (s := ({za} : Finset V))
            rw [card_singleton] at h3; dsimp only [D]; omega
          have hD_conn : IsConnectedSet G D := by
            have h0 : IsConnectedSet G ({za} : Finset V) := ⟨⟨za, mem_singleton_self za⟩, fun x hx y hy => by
              rw [mem_singleton.mp hx, mem_singleton.mp hy]; exact rIn_refl G _ (mem_singleton_self za)⟩
            have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self za) huza
            have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self za))
              ((G.mem_neighborFinset za va).mp (mem_inter.mp hvaNa).1).symm
            have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_self u {za}))
              ((G.mem_neighborFinset u vb).mp (mem_inter.mp hvbUb).1).symm
            exact h3
          have hD_dom : IsDomSet G D := by
            intro v
            by_cases hvz : v = z
            · exact ⟨za, by simp [D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z za).mpr hzza)⟩
            · by_cases hvu : v = u
              · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u _⟩
              · rcases hp v hvz hvu with hva | hvb
                · by_cases hvN : v ∈ insert za Na
                  · rcases mem_insert.mp hvN with hveq | hvN'
                    · exact ⟨za, by simp [D], by rw [hveq]; exact mem_insert_self za _⟩
                    · exact ⟨za, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v za).mpr
                        ((G.mem_neighborFinset za v).mp (mem_inter.mp hvN').1).symm)⟩
                  · exact ⟨va, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v va).mpr (hva_dom v (mem_sdiff.mpr ⟨hva, hvN⟩)).symm)⟩
                · by_cases hvU : v ∈ Ub
                  · exact ⟨u, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v u).mpr
                      ((G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1).symm)⟩
                  · have hNw : G.neighborFinset v ⊆ Cb.erase v := fun y hy => by
                      have hadj : G.Adj v y := (G.mem_neighborFinset v y).mp hy
                      by_cases hyz : y = z
                      · exact absurd (hyz ▸ hadj).symm (hZb v hvb)
                      · by_cases hyu : y = u
                        · exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr (hyu ▸ hadj).symm, hvb⟩) hvU
                        · rcases hp y hyz hyu with hya | hyb
                          · exact absurd hadj.symm (hnab y hya v hvb)
                          · exact mem_erase.mpr ⟨hadj.ne.symm, hyb⟩
                    have hdeg := hrest v (fun h => hzb (h ▸ hvb)); rw [← G.card_neighborFinset_eq_degree] at hdeg
                    have heq := Finset.eq_of_subset_of_card_le hNw (by rw [card_erase_of_mem hvb]; omega)
                    have hvb_in : vb ∈ G.neighborFinset v := by
                      rw [heq]; exact mem_erase.mpr ⟨fun h => hvU (h ▸ hvbUb), (inter_subset_right : Ub ⊆ Cb) hvbUb⟩
                    exact ⟨vb, by simp [D], mem_insert_of_mem hvb_in⟩
          have hls := ls_ge_of_cds G D hD_conn hD_dom
          have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
            exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
          linarith
      by_cases h0d : ∃ z0 ∈ C0, ∃ u0 ∈ C0, z0 ≠ u0 ∧ G.Adj z z0 ∧ G.Adj u u0
      · exact hglue_diff C0 C1 (by omega) (by omega) hdisj hz0 hz1 hu0 hu1 hcard_sum hHC0 hHC1 hU1_ne h0d
      · by_cases h1d : ∃ z1 ∈ C1, ∃ u1 ∈ C1, z1 ≠ u1 ∧ G.Adj z z1 ∧ G.Adj u u1
        · exact hglue_diff C1 C0 (by omega) (by omega) hdisj.symm hz1 hz0 hu1 hu0 (by omega) hHC1 hHC0 hU0_ne h1d
        · by_cases hzC0 : ∃ z0 ∈ C0, G.Adj z z0
          · by_cases hzu : G.Adj z u
            · exact hglue_zu C0 C1 (by omega) (by omega) hdisj hz0 hz1 hu0 hu1 hcard_sum hHC0 hHC1 hU1_ne hzC0 hzu
            · exfalso
              obtain ⟨z0, hz0C, hadj_zz0⟩ := hzC0
              push Not at h0d h1d
              have hU0_eq : ∀ w ∈ C0, G.Adj u w → w = z0 := fun w hw haw => by
                by_contra hne; exact h0d z0 hz0C w hw (Ne.symm hne) hadj_zz0 haw
              obtain ⟨u0, hu0'⟩ := hU0_ne
              have hu0_eq : u0 = z0 := hU0_eq u0 (mem_inter.mp hu0').2 ((G.mem_neighborFinset u u0).mp (mem_inter.mp hu0').1)
              have hadj_uz0 : G.Adj u z0 := hu0_eq ▸ (G.mem_neighborFinset u u0).mp (mem_inter.mp hu0').1
              have hZ0_eq : ∀ w ∈ C0, G.Adj z w → w = z0 := fun w hw haw => by
                by_contra hne; exact h0d w hw z0 hz0C hne haw hadj_uz0
              have hU0_card1 : U0.card = 1 := by
                have heq : U0 = {z0} := by
                  ext w; simp only [U0, mem_inter, G.mem_neighborFinset, mem_singleton]
                  exact ⟨fun ⟨haw, hw0⟩ => hU0_eq w hw0 haw, fun h => h ▸ ⟨hadj_uz0, hz0C⟩⟩
                rw [heq, card_singleton]
              have hU1_ge2 : 2 ≤ U1.card := by omega
              have hZ1_empty : ∀ w ∈ C1, ¬ G.Adj z w := fun w hw haw => by
                have hpos : 0 < (U1.erase w).card := by
                  by_cases hm : w ∈ U1
                  · rw [card_erase_of_mem hm]; omega
                  · rw [erase_eq_of_notMem hm]; omega
                obtain ⟨u1, hu1'⟩ := card_pos.mp hpos
                exact h1d w hw u1 (mem_inter.mp (mem_erase.mp hu1').2).2 (mem_erase.mp hu1').1.symm
                  haw ((G.mem_neighborFinset u u1).mp (mem_inter.mp (mem_erase.mp hu1').2).1)
              exact hsingle_absurd C0 C1 z0 hz0 hz1 hu0 hu1 hdisj hpart (by omega) hno01 hz0C hadj_zz0 hadj_uz0 hZ0_eq hU0_eq hZ1_empty hzu
          · by_cases hzC1 : ∃ z1 ∈ C1, G.Adj z z1
            · by_cases hzu : G.Adj z u
              · exact hglue_zu C1 C0 (by omega) (by omega) hdisj.symm hz1 hz0 hu1 hu0 (by omega) hHC1 hHC0 hU0_ne hzC1 hzu
              · exfalso
                obtain ⟨z1, hz1C, hadj_zz1⟩ := hzC1
                push Not at h0d h1d hzC0
                have hU1_eq : ∀ w ∈ C1, G.Adj u w → w = z1 := fun w hw haw => by
                  by_contra hne; exact h1d z1 hz1C w hw (Ne.symm hne) hadj_zz1 haw
                obtain ⟨u1, hu1'⟩ := hU1_ne
                have hu1_eq : u1 = z1 := hU1_eq u1 (mem_inter.mp hu1').2 ((G.mem_neighborFinset u u1).mp (mem_inter.mp hu1').1)
                have hadj_uz1 : G.Adj u z1 := hu1_eq ▸ (G.mem_neighborFinset u u1).mp (mem_inter.mp hu1').1
                have hZ1_eq : ∀ w ∈ C1, G.Adj z w → w = z1 := fun w hw haw => by
                  by_contra hne; exact h1d w hw z1 hz1C hne haw hadj_uz1
                exact hsingle_absurd C1 C0 z1 hz1 hz0 hu1 hu0 hdisj.symm
                  (fun v hvz hvu => (hpart v hvz hvu).symm) (by omega)
                  (fun a ha b hb h => hno01 b hb a ha h.symm) hz1C hadj_zz1 hadj_uz1 hZ1_eq hU1_eq hzC0 hzu
            · exfalso
              push Not at hzC0 hzC1
              have hadj_zu : G.Adj z u := by
                obtain ⟨p⟩ := hConn z u
                cases p with
                | nil => exact absurd rfl huz.symm
                | cons hzw _ =>
                  rename_i w _
                  by_cases hwz : w = z
                  · exact absurd (hwz ▸ hzw) G.irrefl
                  · by_cases hwu : w = u
                    · exact hwu ▸ hzw
                    · rcases hpart w hwz hwu with hw0 | hw1
                      · exact absurd hzw (hzC0 w hw0)
                      · exact absurd hzw (hzC1 w hw1)
              have hC0_nbr : ∀ w ∈ C0, G.neighborFinset w ⊆ insert u (C0.erase w) := fun w hw y hy => by
                have hadj : G.Adj w y := (G.mem_neighborFinset w y).mp hy
                by_cases hyz : y = z
                · exact absurd (hyz ▸ hadj).symm (hzC0 w hw)
                · by_cases hyu : y = u
                  · rw [hyu]; exact mem_insert_self u _
                  · rcases hpart y hyz hyu with hy0 | hy1
                    · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, hy0⟩)
                    · exact absurd hadj (hno01 w hw y hy1)
              have hC1_nbr : ∀ w ∈ C1, G.neighborFinset w ⊆ insert u (C1.erase w) := fun w hw y hy => by
                have hadj : G.Adj w y := (G.mem_neighborFinset w y).mp hy
                by_cases hyz : y = z
                · exact absurd (hyz ▸ hadj).symm (hzC1 w hw)
                · by_cases hyu : y = u
                  · rw [hyu]; exact mem_insert_self u _
                  · rcases hpart y hyz hyu with hy0 | hy1
                    · exact absurd hadj.symm (hno01 y hy0 w hw)
                    · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, hy1⟩)
              have hC0_s : s ≤ C0.card := by
                obtain ⟨w, hw⟩ := hU0_ne; have hwC := (mem_inter.mp hw).2
                have h1 := card_le_card (hC0_nbr w hwC); have h2 := card_insert_le (a := u) (s := C0.erase w)
                rw [card_erase_of_mem hwC] at h2
                have hdeg := hrest w (fun h => hz0 (h ▸ hwC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
              have hC1_s : s ≤ C1.card := by
                obtain ⟨w, hw⟩ := hU1_ne; have hwC := (mem_inter.mp hw).2
                have h1 := card_le_card (hC1_nbr w hwC); have h2 := card_insert_le (a := u) (s := C1.erase w)
                rw [card_erase_of_mem hwC] at h2
                have hdeg := hrest w (fun h => hz1 (h ▸ hwC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
              have hside_le : ∀ (C : Finset V) (a : ℕ), z ∉ C → u ∉ C → C.card = s + a → a ≤ 2 →
                  (∀ w ∈ C, G.neighborFinset w ⊆ insert u (C.erase w)) → (G.neighborFinset u ∩ C).Nonempty →
                  ∃ E : Finset V, 2 * E.card ≤ 3 * a ∧ IsConnectedSet G (insert u E) ∧
                    ∀ v ∈ C, ∃ d ∈ insert u E, v = d ∨ G.Adj v d := by
                intro C a hzC huC hCc ha2 hCn hUn
                let U := G.neighborFinset u ∩ C
                rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
                · refine ⟨∅, by simp, ⟨⟨u, mem_insert_self u ∅⟩, fun x hx y hy => by
                    simp only [insert_empty_eq, mem_singleton] at hx hy; rw [hx, hy]; exact rIn_refl G _ (mem_insert_self u ∅)⟩, ?_⟩
                  intro v hvC
                  have hvU : v ∈ U := by
                    by_contra hvnU
                    have hNw : G.neighborFinset v ⊆ C.erase v := fun y hy => by
                      rcases mem_insert.mp (hCn v hvC hy) with hyu | hyC
                      · exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr (hyu ▸ (G.mem_neighborFinset v y).mp hy).symm, hvC⟩) hvnU
                      · exact hyC
                    have h1 := card_le_card hNw; rw [card_erase_of_mem hvC] at h1
                    have hdeg := hrest v (fun h => hzC (h ▸ hvC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
                  exact ⟨u, mem_insert_self u ∅, Or.inr ((G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1).symm⟩
                · obtain ⟨v0, hv0U⟩ := hUn
                  have hv0C : v0 ∈ C := (mem_inter.mp hv0U).2
                  have hconn : IsConnectedSet G (insert u ({v0} : Finset V)) := by
                    have h0 : IsConnectedSet G ({u} : Finset V) := ⟨⟨u, mem_singleton_self u⟩, fun x hx y hy => by
                      rw [mem_singleton.mp hx, mem_singleton.mp hy]; exact rIn_refl G _ (mem_singleton_self u)⟩
                    have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self u)
                      ((G.mem_neighborFinset u v0).mp (mem_inter.mp hv0U).1).symm
                    have hDeq : insert u ({v0} : Finset V) = insert v0 ({u} : Finset V) :=
                      Finset.insert_comm u v0 ∅
                    rw [hDeq]; exact h1
                  refine ⟨{v0}, by simp, hconn, fun v hvC => ?_⟩
                  by_cases hvU : v ∈ U
                  · exact ⟨u, mem_insert_self u _, Or.inr ((G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1).symm⟩
                  · have hNw : G.neighborFinset v ⊆ C.erase v := fun y hy => by
                      rcases mem_insert.mp (hCn v hvC hy) with hyu | hyC
                      · exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr (hyu ▸ (G.mem_neighborFinset v y).mp hy).symm, hvC⟩) hvU
                      · exact hyC
                    have hdeg := hrest v (fun h => hzC (h ▸ hvC)); rw [← G.card_neighborFinset_eq_degree] at hdeg
                    have heq := Finset.eq_of_subset_of_card_le hNw (by rw [card_erase_of_mem hvC]; omega)
                    have hv0_in : v0 ∈ G.neighborFinset v := by
                      rw [heq]; exact mem_erase.mpr ⟨fun h => hvU (h ▸ hv0U), hv0C⟩
                    exact ⟨v0, mem_insert_of_mem (mem_singleton_self v0), Or.inr ((G.mem_neighborFinset v v0).mp hv0_in)⟩
                · obtain ⟨v0, hv0U⟩ := hUn; have hv0C : v0 ∈ C := (mem_inter.mp hv0U).2
                  let M := (C \ U).filter (fun w => ¬ G.Adj v0 w)
                  have hM_c : M.card ≤ 2 := by
                    have hsub : M ⊆ C \ insert v0 (G.neighborFinset v0 ∩ C) := fun w hw => by
                      have hwC := (mem_sdiff.mp (mem_filter.mp hw).1).1
                      have hwnU := (mem_sdiff.mp (mem_filter.mp hw).1).2
                      have hna := (mem_filter.mp hw).2
                      refine mem_sdiff.mpr ⟨hwC, fun hm => ?_⟩
                      rcases mem_insert.mp hm with hweq | hm'
                      · exact hwnU (hweq ▸ hv0U)
                      · exact hna ((G.mem_neighborFinset v0 w).mp (mem_inter.mp hm').1)
                    have h1 := card_le_card hsub
                    have hsub2 : insert v0 (G.neighborFinset v0 ∩ C) ⊆ C := insert_subset hv0C inter_subset_right
                    have hv0_n : v0 ∉ G.neighborFinset v0 ∩ C := fun h => G.irrefl ((G.mem_neighborFinset v0 v0).mp (mem_inter.mp h).1)
                    have hle2 := card_le_card hsub2; have hsd := Finset.card_sdiff_of_subset hsub2
                    rw [card_insert_of_notMem hv0_n] at hle2 hsd
                    have hNv0 : s - 1 ≤ (G.neighborFinset v0 ∩ C).card := by
                      have h3 : G.neighborFinset v0 ⊆ insert u (G.neighborFinset v0 ∩ C) := fun y hy => by
                        rcases mem_insert.mp (hCn v0 hv0C hy) with hyu | hyC
                        · rw [hyu]; exact mem_insert_self u _
                        · exact mem_insert_of_mem (mem_inter.mpr ⟨hy, (mem_erase.mp hyC).2⟩)
                      have h4 := card_le_card h3; have h5 := card_insert_le (a := u) (s := G.neighborFinset v0 ∩ C)
                      have hdeg := hrest v0 (fun h => hzC (h ▸ hv0C)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
                    omega
                  have hpick_ex : ∀ w ∈ M, ∃ y ∈ G.neighborFinset v0 ∩ C, G.Adj w y := by
                    intro w hw
                    have hwC := (mem_sdiff.mp (mem_filter.mp hw).1).1
                    have hwnU := (mem_sdiff.mp (mem_filter.mp hw).1).2
                    have hNw_sub : G.neighborFinset w ⊆ C := fun y hy => by
                      rcases mem_insert.mp (hCn w hwC hy) with hyu | hyC
                      · exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr (hyu ▸ (G.mem_neighborFinset w y).mp hy).symm, hwC⟩) hwnU
                      · exact (mem_erase.mp hyC).2
                    have hNw_c : s ≤ (G.neighborFinset w ∩ C).card := by
                      rw [inter_eq_left.mpr hNw_sub, G.card_neighborFinset_eq_degree]; exact hrest w (fun h => hzC (h ▸ hwC))
                    have hNv0 : s - 1 ≤ (G.neighborFinset v0 ∩ C).card := by
                      have h3 : G.neighborFinset v0 ⊆ insert u (G.neighborFinset v0 ∩ C) := fun y hy => by
                        rcases mem_insert.mp (hCn v0 hv0C hy) with hyu | hyC
                        · rw [hyu]; exact mem_insert_self u _
                        · exact mem_insert_of_mem (mem_inter.mpr ⟨hy, (mem_erase.mp hyC).2⟩)
                      have h4 := card_le_card h3; have h5 := card_insert_le (a := u) (s := G.neighborFinset v0 ∩ C)
                      have hdeg := hrest v0 (fun h => hzC (h ▸ hv0C)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
                    have hinter : 0 < ((G.neighborFinset w ∩ C) ∩ (G.neighborFinset v0 ∩ C)).card := by
                      have hu : (G.neighborFinset w ∩ C) ∪ (G.neighborFinset v0 ∩ C) ⊆ C := union_subset inter_subset_right inter_subset_right
                      have h1 := card_le_card hu; have h2 := card_union_add_card_inter (G.neighborFinset w ∩ C) (G.neighborFinset v0 ∩ C); omega
                    obtain ⟨y, hy⟩ := card_pos.mp hinter
                    exact ⟨y, (mem_inter.mp hy).2, (G.mem_neighborFinset w y).mp (mem_inter.mp (mem_inter.mp hy).1).1⟩
                  let pick : V → V := fun w => if h : w ∈ M then (hpick_ex w h).choose else v0
                  let E : Finset V := insert v0 (M.image pick)
                  have hEc : E.card ≤ 3 := by
                    have h1 := card_insert_le (a := v0) (s := M.image pick)
                    have h2 := card_image_le (s := M) (f := pick); dsimp only [E]; omega
                  have huv0 : IsConnectedSet G ({u, v0} : Finset V) := by
                    have h0 : IsConnectedSet G ({u} : Finset V) := ⟨⟨u, mem_singleton_self u⟩, fun x hx y hy => by
                      rw [mem_singleton.mp hx, mem_singleton.mp hy]; exact rIn_refl G _ (mem_singleton_self u)⟩
                    have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self u)
                      ((G.mem_neighborFinset u v0).mp (mem_inter.mp hv0U).1).symm
                    have hDeq : ({u, v0} : Finset V) = insert v0 ({u} : Finset V) :=
                      Finset.insert_comm u v0 ∅
                    rw [hDeq]; exact h1
                  have hconn : IsConnectedSet G (insert u E) := by
                    have hun := isConnectedSet_union_of_each_adj G huv0 (E := M.image pick) fun e he => by
                      obtain ⟨w, hw, rfl⟩ := mem_image.mp he
                      have hy : pick w ∈ G.neighborFinset v0 ∩ C := by dsimp only [pick]; rw [dif_pos hw]; exact (hpick_ex w hw).choose_spec.1
                      exact ⟨v0, by simp, Or.inr ((G.mem_neighborFinset v0 _).mp (mem_inter.mp hy).1).symm⟩
                    have hDeq : insert u E = ({u, v0} ∪ M.image pick) := by
                      ext x
                      simp only [E, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, or_assoc]
                    rw [hDeq]; exact hun
                  refine ⟨E, by omega, hconn, fun v hvC => ?_⟩
                  by_cases hvU : v ∈ U
                  · exact ⟨u, mem_insert_self u E, Or.inr ((G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1).symm⟩
                  · by_cases ha : G.Adj v0 v
                    · exact ⟨v0, mem_insert_of_mem (mem_insert_self v0 _), Or.inr ha.symm⟩
                    · have hvM : v ∈ M := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvC, hvU⟩, ha⟩
                      have hadj : G.Adj v (pick v) := by dsimp only [pick]; rw [dif_pos hvM]; exact (hpick_ex v hvM).choose_spec.2
                      exact ⟨pick v, mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem pick hvM)), Or.inr hadj⟩
              obtain ⟨E0, hE0c, hE0conn, hE0dom⟩ := hside_le C0 (C0.card - s) hz0 hu0 (by omega) (by omega) hC0_nbr hU0_ne
              obtain ⟨E1, hE1c, hE1conn, hE1dom⟩ := hside_le C1 (C1.card - s) hz1 hu1 (by omega) (by omega) hC1_nbr hU1_ne
              let D : Finset V := insert u E0 ∪ insert u E1
              have hD_card : D.card ≤ Δ := by
                have h1 : D = insert u (E0 ∪ E1) := by
                  dsimp only [D]
                  rw [Finset.insert_union, Finset.union_insert]
                  exact Finset.insert_eq_self.mpr (mem_insert_self u _)
                rw [h1]
                have h2 := card_insert_le (a := u) (s := E0 ∪ E1)
                have h3 := card_union_le E0 E1
                have h4 : 2 * E0.card + 2 * E1.card ≤ 3 * (C0.card - s) + 3 * (C1.card - s) := by omega
                have h5 : (C0.card - s) + (C1.card - s) = Δ - 2 := by omega
                omega
              have hD_conn : IsConnectedSet G D := by
                refine ⟨⟨u, mem_union_left _ (mem_insert_self u E0)⟩, ?_⟩
                have hreach : ∀ x ∈ D, ReachIn G D x u := fun x hx => by
                  rcases mem_union.mp hx with h0 | h1
                  · obtain ⟨p, hp⟩ := hE0conn.2 x h0 u (mem_insert_self u E0)
                    exact ⟨p, fun w hw => mem_union_left _ (hp w hw)⟩
                  · obtain ⟨p, hp⟩ := hE1conn.2 x h1 u (mem_insert_self u E1)
                    exact ⟨p, fun w hw => mem_union_right _ (hp w hw)⟩
                intro x hx y hy; exact rIn_trans G D (hreach x hx) (rIn_symm G D (hreach y hy))
              have hD_dom : IsDomSet G D := by
                intro v
                by_cases hvz : v = z
                · exact ⟨u, mem_union_left _ (mem_insert_self u E0), by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z u).mpr hadj_zu)⟩
                · by_cases hvu : v = u
                  · exact ⟨u, mem_union_left _ (mem_insert_self u E0), by rw [hvu]; exact mem_insert_self u _⟩
                  · rcases hpart v hvz hvu with hv0 | hv1
                    · obtain ⟨d, hd, h⟩ := hE0dom v hv0
                      rcases h with hveq | hadj
                      · exact ⟨v, mem_union_left _ (hveq ▸ hd), mem_insert_self v _⟩
                      · exact ⟨d, mem_union_left _ hd, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hadj)⟩
                    · obtain ⟨d, hd, h⟩ := hE1dom v hv1
                      rcases h with hveq | hadj
                      · exact ⟨v, mem_union_right _ (hveq ▸ hd), mem_insert_self v _⟩
                      · exact ⟨d, mem_union_right _ hd, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hadj)⟩
              have hls := ls_ge_of_cds G D hD_conn hD_dom
              have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
                exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
              linarith


private lemma delZ_smallDelta_a1_noedge_absurd_s7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ} (hs : 7 ≤ s)
    (hn : Fintype.card V = 2 * s + 3)
    (hdz : G.degree z < s)
    (hLs : Ls G < 2 * (s : ℝ))
    (S W : Finset V) (_hzS : z ∉ S) (hzW : z ∉ W) (_hdisj : Disjoint S W)
    (hSc : S.card = s) (hWc : W.card = s + 2)
    (hpart : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W)
    (hW_full : ∀ w ∈ W, ¬ G.Adj z w → ∀ x ∈ S, G.Adj w x)
    (hW_miss : ∀ w ∈ W, (S.filter (fun x => ¬ G.Adj x w)).card ≤ 1) :
    False := by
  classical
  have hWnZ : 0 < (W \ G.neighborFinset z).card := by
    have h1 := card_le_card (inter_subset_left : G.neighborFinset z ∩ W ⊆ G.neighborFinset z)
    rw [G.card_neighborFinset_eq_degree] at h1
    have hsd : (W \ G.neighborFinset z).card = W.card - (G.neighborFinset z ∩ W).card := by
      have : W \ G.neighborFinset z = W \ (G.neighborFinset z ∩ W) := by ext x; simp
      rw [this, Finset.card_sdiff_of_subset inter_subset_right]
    omega
  obtain ⟨b1, hb1_sd⟩ := card_pos.mp hWnZ
  have hb1W : b1 ∈ W := (mem_sdiff.mp hb1_sd).1
  have hb1nz : ¬ G.Adj z b1 := fun h => (mem_sdiff.mp hb1_sd).2 ((G.mem_neighborFinset z b1).mpr h)
  have hb1_all : ∀ x ∈ S, G.Adj b1 x := hW_full b1 hb1W hb1nz
  have hz_ne : (G.neighborFinset z).Nonempty := by
    obtain ⟨p⟩ := hConn z b1
    cases p with
    | nil => exact absurd hb1W hzW
    | cons hzw _ => exact ⟨_, (G.mem_neighborFinset z _).mpr hzw⟩
  obtain ⟨vz, hvzN⟩ := hz_ne
  have hvz_adj : G.Adj z vz := (G.mem_neighborFinset z vz).mp hvzN
  have hvz_ne_z : vz ≠ z := hvz_adj.ne.symm
  rcases hpart vz with hveq | hvzS | hvzW
  · exact hvz_ne_z hveq
  · obtain ⟨x2, hx2⟩ := card_pos.mp (by rw [card_erase_of_mem hvzS]; omega : 0 < (S.erase vz).card)
    have hx2S : x2 ∈ S := (mem_erase.mp hx2).2
    have hx2ne : x2 ≠ vz := (mem_erase.mp hx2).1
    let D : Finset V := insert x2 (insert vz ({b1} : Finset V))
    have hD_card : D.card ≤ 3 := by
      have h1 := card_insert_le (a := x2) (s := insert vz ({b1} : Finset V))
      have h2 := card_insert_le (a := vz) (s := ({b1} : Finset V))
      rw [card_singleton] at h2; dsimp only [D]; omega
    have hD_conn : IsConnectedSet G D := by
      have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1) (hb1_all vz hvzS).symm
      exact isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self b1)) (hb1_all x2 hx2S).symm
    have hD_dom : IsDomSet G D := by
      intro v
      rcases hpart v with hveq | hvS | hvW
      · exact ⟨vz, mem_insert_of_mem (mem_insert_self vz _), by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z vz).mpr hvz_adj)⟩
      · exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1)),
          mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr (hb1_all v hvS).symm)⟩
      · by_cases h1 : G.Adj vz v
        · exact ⟨vz, mem_insert_of_mem (mem_insert_self vz _), mem_insert_of_mem ((G.mem_neighborFinset v vz).mpr h1.symm)⟩
        · by_cases h2 : G.Adj x2 v
          · exact ⟨x2, mem_insert_self x2 _, mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr h2.symm)⟩
          · exfalso
            have hsub : ({x2, vz} : Finset V) ⊆ S.filter (fun x => ¬ G.Adj x v) := fun y hy => by
              rcases mem_insert.mp hy with hyeq | hy'
              · rw [hyeq]; exact mem_filter.mpr ⟨hx2S, h2⟩
              · rw [mem_singleton.mp hy']; exact mem_filter.mpr ⟨hvzS, h1⟩
            have hc := card_le_card hsub; rw [card_pair hx2ne] at hc; have hm := hW_miss v hvW; omega
    have hls := ls_ge_of_cds G D hD_conn hD_dom
    have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
    linarith
  · let A := G.neighborFinset vz ∩ S
    let B := (W.erase vz).filter (fun w => G.Adj z w)
    have hAc : s - 1 ≤ A.card := by
      have h1 := hW_miss vz hvzW
      have h2 : S.filter (fun x => G.Adj x vz) = A := by
        ext x; simp [A, mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
      have h3 := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => G.Adj x vz)
      rw [h2] at h3; omega
    have hBc : B.card ≤ s - 2 := by
      have hsub : B ⊆ (G.neighborFinset z).erase vz := fun w hw =>
        mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hw).1).1, (G.mem_neighborFinset z w).mpr (mem_filter.mp hw).2⟩
      have h1 := card_le_card hsub; rw [card_erase_of_mem hvzN, G.card_neighborFinset_eq_degree] at h1; omega
    have hB_miss : ∀ w ∈ B, (A.filter (fun x => ¬ G.Adj x w)).card ≤ 1 := fun w hw =>
      le_trans (card_le_card (Finset.filter_subset_filter _ inter_subset_right))
        (hW_miss w (mem_erase.mp (mem_filter.mp hw).1).2)
    obtain ⟨x1, hx1A, hx1_zero⟩ := exists_single_avg G A B (r := 1) (m := 0) hB_miss (by omega)
    have hx1S : x1 ∈ S := (mem_inter.mp hx1A).2
    have hx1vz : G.Adj vz x1 := (G.mem_neighborFinset vz x1).mp (mem_inter.mp hx1A).1
    have hx1W : ∀ w ∈ W, G.Adj x1 w := fun w hw => by
      by_cases hweq : w = vz
      · rw [hweq]; exact hx1vz.symm
      · by_cases hwz : G.Adj z w
        · have hwB : w ∈ B := mem_filter.mpr ⟨mem_erase.mpr ⟨hweq, hw⟩, hwz⟩
          by_contra hna
          have hpos : 0 < (B.filter (fun b => ¬ G.Adj x1 b)).card := card_pos.mpr ⟨w, mem_filter.mpr ⟨hwB, hna⟩⟩
          omega
        · exact (hW_full w hw hwz x1 hx1S).symm
    let D : Finset V := insert vz (insert x1 ({b1} : Finset V))
    have hD_card : D.card ≤ 3 := by
      have h1 := card_insert_le (a := vz) (s := insert x1 ({b1} : Finset V))
      have h2 := card_insert_le (a := x1) (s := ({b1} : Finset V))
      rw [card_singleton] at h2; dsimp only [D]; omega
    have hD_conn : IsConnectedSet G D := by
      have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1) (hb1_all x1 hx1S).symm
      exact isConnectedSet_insert_of_adj G h1 (mem_insert_self x1 _) hx1vz
    have hD_dom : IsDomSet G D := by
      intro v
      rcases hpart v with hveq | hvS | hvW
      · exact ⟨vz, mem_insert_self vz _, by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z vz).mpr hvz_adj)⟩
      · exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1)),
          mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr (hb1_all v hvS).symm)⟩
      · exact ⟨x1, mem_insert_of_mem (mem_insert_self x1 _),
          mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr (hx1W v hvW).symm)⟩
    have hls := ls_ge_of_cds G D hD_conn hD_dom
    have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
    linarith

/-- **`a = 1` (`|S| = s`) small-`Δ` engine lowered to `7 ≤ s` (0 sorry)**:
In `Δ = 3, ¬ hS2`, picks `x1 ∈ A1 ∩ A2` (`|A1 ∩ A2| ≥ s - 5 ≥ 2`) and `x2 ∈ A0` (`|A0| ≥ s - 3 ≥ 4`)
independently to form `D = {x2, x1, w0}` of size `≤ 3 = Δ`, avoiding the `A0 ∩ A1 ∩ A2` triple intersection
that required `8 ≤ s`. In `Δ = 4`, uses `24 < 7 * 6 = 42` and `24 < 6 * 5 = 30`. -/
lemma delZ_smallDelta_a1_s7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ : ℕ}
    (hs : 7 ≤ s) (hΔ1 : 1 ≤ Δ) (hΔ4 : Δ ≤ 4)
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (hLs : Ls G < 2 * (s : ℝ))
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = s)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (s + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    IsTraceable G := by
  classical
  let fib : Fin (s + 1) → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (s + 1))) fib := by
    intro i _ j _ hij; change Disjoint (fib i) (fib j); rw [Finset.disjoint_left]
    intro w hw1 hw2; simp only [fib, mem_filter, mem_univ, true_and] at hw1 hw2
    exact hij (hw1.choose_spec.symm.trans hw2.choose_spec)
  have hfib_ne : ∀ i : Fin (s + 1), 1 ≤ (fib i).card := fun i => by
    obtain ⟨u, hu⟩ := hf i; exact card_pos.mpr ⟨u.1, mem_filter.mpr ⟨mem_univ u.1, u.2, hu⟩⟩
  have hunion_eq : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
    ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hwz : w = z
    · exact Or.inr (Or.inl hwz)
    · by_cases hwS : w ∈ S
      · exact Or.inr (Or.inr hwS)
      · exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
  have hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    simp only [mem_biUnion, mem_univ, true_and, fib, mem_filter] at hw1
    obtain ⟨_, ⟨hwz, hwS⟩, _⟩ := hw1
    rcases mem_insert.mp hw2 with hweq | hwS'
    · exact hwz hweq
    · exact hwS hwS'
  have hsum_fib : ∑ i : Fin (s + 1), (fib i).card = s + Δ - 1 := by
    have h := congrArg Finset.card hunion_eq
    rw [card_union_of_disjoint hdisj_zS, card_biUnion hfib_disj, card_insert_of_notMem hzS, card_univ] at h
    omega
  have hsum_ge : s + 1 ≤ ∑ i : Fin (s + 1), (fib i).card := by
    calc s + 1 = ∑ _i : Fin (s + 1), 1 := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hfib_ne i
  have hΔ2 : 2 ≤ Δ := by omega
  let I1 : Finset (Fin (s + 1)) := Finset.univ.filter (fun i => (fib i).card = 1)
  let I2 : Finset (Fin (s + 1)) := Finset.univ.filter (fun i => 2 ≤ (fib i).card)
  have hI_disj : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp only [I1, I2, mem_filter] at h1 h2; omega
  have hI_un : I1 ∪ I2 = Finset.univ := by
    ext i; simp only [mem_union, I1, I2, mem_filter, mem_univ, true_and, iff_true]
    have := hfib_ne i; omega
  have hI_part : I1.card + I2.card = s + 1 := by
    have := congrArg Finset.card hI_un
    rw [card_union_of_disjoint hI_disj, card_univ, Fintype.card_fin] at this; exact this
  let W1 : Finset V := I1.biUnion fib
  let R : Finset V := I2.biUnion fib
  have hW1_card : W1.card = I1.card := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _))]
    calc ∑ i ∈ I1, (fib i).card = ∑ _i ∈ I1, 1 := Finset.sum_congr rfl fun i hi => (mem_filter.mp hi).2
      _ = I1.card := by rw [sum_const, smul_eq_mul, mul_one]
  have hR_ge : 2 * I2.card ≤ R.card := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _))]
    calc 2 * I2.card = ∑ _i ∈ I2, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ i ∈ I2, (fib i).card := Finset.sum_le_sum fun i hi => (mem_filter.mp hi).2
  have hW1_R_sum : W1.card + R.card = s + Δ - 1 := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _)), card_biUnion (hfib_disj.subset (subset_univ _)),
        ← Finset.sum_union hI_disj, hI_un]; exact hsum_fib
  have hI2_le : I2.card ≤ Δ - 2 := by omega
  have hR_le : R.card ≤ 2 * (Δ - 2) := by omega
  have hzW1 : z ∉ W1 := fun h => by
    simp only [W1, mem_biUnion, fib, mem_filter] at h; obtain ⟨_, _, _, ⟨hz, _⟩, _⟩ := h; exact hz rfl
  have hzR : z ∉ R := fun h => by
    simp only [R, mem_biUnion, fib, mem_filter] at h; obtain ⟨_, _, _, ⟨hz, _⟩, _⟩ := h; exact hz rfl
  have hdisjSW1 : Disjoint S W1 := by
    rw [Finset.disjoint_left]; intro x hxS hxW
    simp only [W1, mem_biUnion, fib, mem_filter] at hxW; obtain ⟨_, _, _, ⟨_, hnS⟩, _⟩ := hxW; exact hnS hxS
  have hdisjSR : Disjoint S R := by
    rw [Finset.disjoint_left]; intro x hxS hxR
    simp only [R, mem_biUnion, fib, mem_filter] at hxR; obtain ⟨_, _, _, ⟨_, hnS⟩, _⟩ := hxR; exact hnS hxS
  have hdisjW1R : Disjoint W1 R := by
    rw [Finset.disjoint_left]; intro x hxW hxR
    simp only [W1, R, mem_biUnion] at hxW hxR
    obtain ⟨i1, hi1, h1⟩ := hxW; obtain ⟨i2, hi2, h2⟩ := hxR
    exact (Finset.disjoint_left.mp (hfib_disj (mem_univ i1) (mem_univ i2)
      (fun h => (Finset.disjoint_left.mp hI_disj) hi1 (h ▸ hi2)))) h1 h2
  have hpart_all : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W1 ∨ v ∈ R := fun v => by
    by_cases hvz : v = z
    · exact Or.inl hvz
    · by_cases hvS : v ∈ S
      · exact Or.inr (Or.inl hvS)
      · have hfib : v ∈ Finset.univ.biUnion fib := by
          have := hunion_eq ▸ mem_univ v
          rcases mem_union.mp this with h1 | h2
          · exact h1
          · exfalso; rcases mem_insert.mp h2 with hveq | hS; exact hvz hveq; exact hvS hS
        obtain ⟨i, _, hvi⟩ := mem_biUnion.mp hfib
        by_cases h1 : (fib i).card = 1
        · exact Or.inr (Or.inr (Or.inl (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, h1⟩, hvi⟩)))
        · have := hfib_ne i
          exact Or.inr (Or.inr (Or.inr (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, by omega⟩, hvi⟩)))
  have hW1_nbr : ∀ w ∈ W1, G.neighborFinset w ⊆ insert z S := by
    intro w hw
    simp only [W1, mem_biUnion, I1, mem_filter, mem_univ, true_and] at hw
    obtain ⟨i, hi1, hwi⟩ := hw; obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hwi).2
    intro x hx; have hadj : G.Adj w x := (G.mem_neighborFinset w x).mp hx
    by_cases hxz : x = z
    · rw [hxz]; exact mem_insert_self z S
    · by_cases hxS : x ∈ S
      · exact mem_insert_of_mem hxS
      · exfalso
        have hxi : x ∈ fib i := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩
        have hpair : ({w, x} : Finset V) ⊆ fib i := fun y hy => by
          rcases mem_insert.mp hy with hyeq | hy'
          · rw [hyeq]; exact hwi
          · rw [mem_singleton.mp hy']; exact hxi
        have := card_le_card hpair; rw [card_pair hadj.ne] at this; omega
  have hW1_degS : ∀ w ∈ W1, s - 1 ≤ (G.neighborFinset w ∩ S).card := fun w hw => by
    have hsub : G.neighborFinset w ⊆ insert z (G.neighborFinset w ∩ S) := fun x hx => by
      rcases mem_insert.mp (hW1_nbr w hw hx) with hxz | hxS
      · rw [hxz]; exact mem_insert_self z _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩)
    have h1 := card_le_card hsub; have h2 := card_insert_le (a := z) (s := G.neighborFinset w ∩ S)
    have hdeg := hrest w (fun h => hzW1 (h ▸ hw)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hW1_full : ∀ w ∈ W1, ¬ G.Adj z w → ∀ x ∈ S, G.Adj w x := fun w hw hnz => by
    have hsub : G.neighborFinset w ⊆ S := fun x hx => by
      rcases mem_insert.mp (hW1_nbr w hw hx) with hxz | hxS
      · exact absurd (hxz ▸ (G.mem_neighborFinset w x).mp hx).symm hnz
      · exact hxS
    have hdeg := hrest w (fun h => hzW1 (h ▸ hw)); rw [← G.card_neighborFinset_eq_degree] at hdeg
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro x hx; rw [← heq] at hx; exact (G.mem_neighborFinset w x).mp hx
  have hW1_miss : ∀ w ∈ W1, (S.filter (fun x => ¬ G.Adj x w)).card ≤ 1 := fun w hw => by
    have h1 := hW1_degS w hw
    have h2 : S.filter (fun x => G.Adj x w) = G.neighborFinset w ∩ S := by
      ext x; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
    have h3 := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => G.Adj x w)
    rw [h2] at h3; omega
  have hfib_le : ∀ i : Fin (s + 1), (fib i).card ≤ Δ - 1 := by
    intro i
    have hother : s ≤ ∑ j ∈ Finset.univ.erase i, (fib j).card := by
      calc s = ∑ _j ∈ Finset.univ.erase i, 1 := by
            rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, smul_eq_mul, mul_one]; simp
        _ ≤ _ := Finset.sum_le_sum fun j _ => hfib_ne j
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i)
    have htot : (fib i).card + ∑ j ∈ Finset.univ.erase i, (fib j).card = s + Δ - 1 := by
      rw [hsplit]; exact hsum_fib
    omega
  have hR_degS : ∀ v ∈ R, s - (Δ - 1) ≤ (G.neighborFinset v ∩ S).card := by
    intro v hv
    simp only [R, mem_biUnion, I2, mem_filter, mem_univ, true_and] at hv
    obtain ⟨i, _, hvi⟩ := hv; obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hvi).2
    have hsub : G.neighborFinset v ⊆ ((fib i).erase v) ∪ insert z (G.neighborFinset v ∩ S) := fun x hx => by
      have hadj : G.Adj v x := (G.mem_neighborFinset v x).mp hx
      by_cases hxz : x = z
      · rw [hxz]; exact mem_union_right _ (mem_insert_self z _)
      · by_cases hxS : x ∈ S
        · exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩))
        · refine mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, ?_⟩)
          exact mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩
    have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hle := card_le_card hsub; have h1 := card_union_le ((fib i).erase v) (insert z (G.neighborFinset v ∩ S))
    have h2 := card_insert_le (a := z) (s := G.neighborFinset v ∩ S); rw [card_erase_of_mem hvi] at h1
    have h3 := hfib_le i; omega
  rcases (show Δ = 2 ∨ Δ = 3 ∨ Δ = 4 by omega) with rfl | rfl | rfl
  · have hR0 : R = ∅ := card_eq_zero.mp (by omega)
    have hW1c : W1.card = s + 1 := by omega
    by_cases hNzW : ∃ z1 ∈ W1, G.Adj z z1
    · obtain ⟨z1, hz1W, hzz1⟩ := hNzW
      let W' := W1.erase z1
      have hW'c : W'.card = s := by rw [card_erase_of_mem hz1W]; omega
      have hdisjSW' : Disjoint S W' := Disjoint.mono_right (erase_subset z1 W1) hdisjSW1
      have hW'deg : ∀ x ∈ S, 2 ≤ (G.neighborFinset x ∩ W').card := fun x hx => by
        have hsub : W' \ G.neighborFinset z ⊆ G.neighborFinset x ∩ W' := fun w hw => by
          have hwW' := (mem_sdiff.mp hw).1; have hwW := (mem_erase.mp hwW').2
          have hwnz : ¬ G.Adj z w := fun h => (mem_sdiff.mp hw).2 ((G.mem_neighborFinset z w).mpr h)
          exact mem_inter.mpr ⟨(G.mem_neighborFinset x w).mpr (hW1_full w hwW hwnz x hx).symm, hwW'⟩
        have h1 := card_le_card hsub
        have h2 : (G.neighborFinset z ∩ W').card ≤ s - 2 := by
          have hs' : G.neighborFinset z ∩ W' ⊆ (G.neighborFinset z).erase z1 := fun w hw =>
            mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hw).2).1, (mem_inter.mp hw).1⟩
          have hc := card_le_card hs'
          rw [card_erase_of_mem ((G.mem_neighborFinset z z1).mpr hzz1), G.card_neighborFinset_eq_degree] at hc; omega
        have hsd : (W' \ G.neighborFinset z).card = W'.card - (G.neighborFinset z ∩ W').card := by
          have : W' \ G.neighborFinset z = W' \ (G.neighborFinset z ∩ W') := by ext y; simp
          rw [this, Finset.card_sdiff_of_subset inter_subset_right]
        omega
      have hore : ∀ x ∈ S, ∀ y ∈ W', ¬ G.Adj x y → s + 1 ≤ (G.neighborFinset x ∩ W').card + (G.neighborFinset y ∩ S).card :=
        fun x hx y hy _ => by have h1 := hW'deg x hx; have h2 := hW1_degS y (mem_erase.mp hy).2; omega
      obtain ⟨fx, fy, hfx_inj, hfy_inj, hfx_S, hfy_W', hs1, hs2⟩ :=
        bipartite_hamCycle_of_ore G S W' hdisjSW' (k := s) (by omega) hScard hW'c hore
      have hfx_surj : ∀ y ∈ S, ∃ i : Fin s, fx i = y := fun y hy => by
        have hsub : Finset.univ.image fx ⊆ S := fun x hx => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hfx_S i
        have heq : Finset.univ.image fx = S :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hfx_inj, Finset.card_univ, Fintype.card_fin]; omega)
        have hmem : y ∈ Finset.univ.image fx := by rw [heq]; exact hy
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
        exact ⟨i, hi⟩
      obtain ⟨x0, hx0⟩ := card_pos.mp (by have := hW1_degS z1 hz1W; omega : 0 < (G.neighborFinset z1 ∩ S).card)
      obtain ⟨r, hfxr⟩ := hfx_surj x0 (mem_inter.mp hx0).2
      have hadj_z1r : G.Adj z1 (fx r) := hfxr ▸ (G.mem_neighborFinset z1 x0).mp (mem_inter.mp hx0).1
      obtain ⟨P, hP0, _, hPSW'⟩ := bipartiteCycle_path_xy G S W' hdisjSW' (by omega) fx fy hfx_inj hfy_inj hfx_S hfy_W' hs1 hs2 r
      have hz1_not : ∀ i, P.f i ≠ z1 := fun i h => by
        rcases mem_union.mp (h ▸ hPSW' i) with hS | hW'
        · exact (Finset.disjoint_left.mp hdisjSW1) hS hz1W
        · exact (mem_erase.mp hW').1 rfl
      let Q1 := P.consHead z1 hz1_not (hP0 ▸ hadj_z1r)
      have hz_not : ∀ i, Q1.f i ≠ z := fun i h => by
        dsimp only [Q1, PathVec.consHead] at h
        split_ifs at h
        · exact hzW1 (h ▸ hz1W)
        · rcases mem_union.mp (h ▸ hPSW' _) with hS | hW'
          · exact hzS hS
          · exact hzW1 (mem_erase.mp hW').2
      let Q2 := Q1.consHead z hz_not (by simp [Q1, PathVec.consHead]; exact hzz1)
      exact isTraceable_of_pathVec_card G Q2 (by omega)
    · exfalso; push Not at hNzW
      obtain ⟨b1, hb1W⟩ := card_pos.mp (by omega : 0 < W1.card)
      have hz_ne : (G.neighborFinset z).Nonempty := by
        obtain ⟨p⟩ := hConn z b1
        cases p with
        | nil => exact absurd hb1W hzW1
        | cons hzw _ => exact ⟨_, (G.mem_neighborFinset z _).mpr hzw⟩
      obtain ⟨vz, hvzN⟩ := hz_ne
      have hvz_adj : G.Adj z vz := (G.mem_neighborFinset z vz).mp hvzN
      have hvzS : vz ∈ S := by
        rcases hpart_all vz with hveq | hS | hW | hR
        · exact absurd (hveq ▸ hvz_adj) G.irrefl
        · exact hS
        · exact absurd hvz_adj (hNzW vz hW)
        · rw [hR0] at hR; exact absurd hR (notMem_empty vz)
      let D : Finset V := insert vz ({b1} : Finset V)
      have hD_card : D.card ≤ 2 := by
        have h1 := card_insert_le (a := vz) (s := ({b1} : Finset V)); rw [card_singleton] at h1; dsimp only [D]; omega
      have hD_conn : IsConnectedSet G D :=
        isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1) (hW1_full b1 hb1W (hNzW b1 hb1W) vz hvzS).symm
      have hD_dom : IsDomSet G D := by
        intro v
        rcases hpart_all v with hveq | hvS | hvW | hvR
        · exact ⟨vz, mem_insert_self vz _, by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z vz).mpr hvz_adj)⟩
        · exact ⟨b1, mem_insert_of_mem (mem_singleton_self b1),
            mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr (hW1_full b1 hb1W (hNzW b1 hb1W) v hvS).symm)⟩
        · exact ⟨vz, mem_insert_self vz _,
            mem_insert_of_mem ((G.mem_neighborFinset v vz).mpr (hW1_full v hvW (hNzW v hvW) vz hvzS))⟩
        · rw [hR0] at hvR; exact absurd hvR (notMem_empty v)
      have hls := ls_ge_of_cds G D hD_conn hD_dom
      have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
      linarith
  · by_cases hI20 : I2.card = 0
    · exfalso
      have hI2e : I2 = ∅ := Finset.card_eq_zero.mp hI20
      have hR0 : R = ∅ := by dsimp only [R]; rw [hI2e, Finset.biUnion_empty]
      have hR0c : R.card = 0 := by rw [hR0]; exact card_empty
      have hW1s2 : W1.card = s + 2 := by omega
      exact delZ_smallDelta_a1_noedge_absurd_s7 G hConn z hs hn hdz hLs S W1 hzS hzW1 hdisjSW1 hScard hW1s2
        (fun v => by rcases hpart_all v with h1 | h2 | h3 | h4; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr h3); rw [hR0] at h4; exact absurd h4 (notMem_empty v))
        hW1_full hW1_miss
    · have hsum2 : (∑ i ∈ I1, (fib i).card) + (∑ i ∈ I2, (fib i).card) = s + 3 - 1 := by
        rw [← Finset.sum_union hI_disj, hI_un]; exact hsum_fib
      have hs1 : (∑ i ∈ I1, (fib i).card) = I1.card := by
        have hh : (∑ i ∈ I1, (fib i).card) = ∑ _i ∈ I1, (1:ℕ) :=
          Finset.sum_congr rfl fun i hi => (mem_filter.mp hi).2
        rw [hh, Finset.sum_const, smul_eq_mul, mul_one]
      have hs2 : (∑ i ∈ I2, (fib i).card) = 2 * I2.card := by
        have hle : (∑ i ∈ I2, (fib i).card) ≤ ∑ _i ∈ I2, (2:ℕ) :=
          Finset.sum_le_sum fun i hi => by have hl := hfib_le i; omega
        have hge : (∑ _i ∈ I2, (2:ℕ)) ≤ ∑ i ∈ I2, (fib i).card :=
          Finset.sum_le_sum fun i hi => (mem_filter.mp hi).2
        have e1 : (∑ _i ∈ I2, (2:ℕ)) = 2 * I2.card := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        omega
      have hkey : I1.card + 2 * I2.card = s + 3 - 1 := by rw [← hs1, ← hs2]; exact hsum2
      have hI2_1 : I2.card = 1 := by omega
      have hR_2 : R.card = 2 := by omega
      have hW1_s : W1.card = s := by omega
      obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hI2_1
      have hR_fib : R = fib i0 := by dsimp only [R]; rw [hi0, Finset.singleton_biUnion]
      obtain ⟨rx, ry, hrxry, hR_pair⟩ := Finset.card_eq_two.mp hR_2
      have hrxR : rx ∈ R := by rw [hR_pair]; simp
      have hryR : ry ∈ R := by rw [hR_pair]; simp
      by_cases hrxry_adj : G.Adj rx ry
      · by_cases hS2 : ∀ x ∈ S, 2 ≤ (G.neighborFinset x ∩ W1).card
        · have hore : ∀ x ∈ S, ∀ y ∈ W1, ¬ G.Adj x y → s + 1 ≤ (G.neighborFinset x ∩ W1).card + (G.neighborFinset y ∩ S).card :=
            fun x hx y hy _ => by have h1 := hS2 x hx; have h2 := hW1_degS y hy; omega
          obtain ⟨fx, fy, hfx_inj, hfy_inj, hfx_S, hfy_W1, hs1, hs2⟩ :=
            bipartite_hamCycle_of_ore G S W1 hdisjSW1 (k := s) (by omega) hScard hW1_s hore
          by_cases hmatch : ∃ j : Fin s, G.Adj z (fy j) ∧ G.Adj rx (fx j)
          · obtain ⟨j, hzj, hrxj⟩ := hmatch
            obtain ⟨P, hP0, hPl, hPSW⟩ := bipartiteCycle_path_yx G S W1 hdisjSW1 (by omega) fx fy hfx_inj hfy_inj hfx_S hfy_W1 hs1 hs2 j
            have hz_not : ∀ i, P.f i ≠ z := fun i h => by
              rcases mem_union.mp (h ▸ hPSW i) with hS | hW; exact hzS hS; exact hzW1 hW
            let Q1 := P.consHead z hz_not (hP0 ▸ hzj)
            have hQ1l : Q1.f (Fin.last _) = fx j := by
              dsimp only [Q1, PathVec.consHead]
              have hnz : ¬ ((Fin.last (2 * s - 1 + 1)).1 = 0) := by simp
              simp only [hnz, ↓reduceDIte]; convert hPl using 2; exact Fin.ext (by simp)
            have hrx_not : ∀ i, Q1.f i ≠ rx := fun i h => by
              dsimp only [Q1, PathVec.consHead] at h
              split_ifs at h
              · exact hzR (h ▸ hrxR)
              · rcases mem_union.mp (h ▸ hPSW _) with hS | hW
                · exact (Finset.disjoint_left.mp hdisjSR) hS hrxR
                · exact (Finset.disjoint_left.mp hdisjW1R) hW hrxR
            let Q2 := Q1.snocTail rx hrx_not (by rw [hQ1l]; exact hrxj.symm)
            have hry_not : ∀ i, Q2.f i ≠ ry := fun i h => by
              dsimp only [Q2, Q1, PathVec.snocTail, PathVec.consHead] at h
              split_ifs at h
              · exact hzR (h ▸ hryR)
              · rcases mem_union.mp (h ▸ hPSW _) with hS | hW
                · exact (Finset.disjoint_left.mp hdisjSR) hS hryR
                · exact (Finset.disjoint_left.mp hdisjW1R) hW hryR
              · exact hrxry h
            let Q3 := Q2.snocTail ry hry_not (by simp [Q2, PathVec.snocTail]; exact hrxry_adj)
            exact isTraceable_of_pathVec_card G Q3 (by omega)
          · exfalso; push Not at hmatch
            have hfy_surj : ∀ y ∈ W1, ∃ i : Fin s, fy i = y := fun y hy => by
              have hsub : Finset.univ.image fy ⊆ W1 := fun x hx => by
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hfy_W1 i
              have heq : Finset.univ.image fy = W1 :=
                Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hfy_inj, Finset.card_univ, Fintype.card_fin]; omega)
              have hmem : y ∈ Finset.univ.image fy := by rw [heq]; exact hy
              obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
              exact ⟨i, hi⟩
            have hWz_le2 : (G.neighborFinset z ∩ W1).card ≤ 2 := by
              let badIdx := Finset.univ.filter (fun j : Fin s => G.Adj z (fy j))
              have hbad_sub : badIdx.image fx ⊆ S.filter (fun x => ¬ G.Adj x rx) := fun x hx => by
                obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
                exact mem_filter.mpr ⟨hfx_S j, fun h => hmatch j (mem_filter.mp hj).2 h.symm⟩
              have h1 := card_le_card hbad_sub
              rw [card_image_of_injective _ hfx_inj] at h1
              have hrx_miss : (S.filter (fun x => ¬ G.Adj x rx)).card ≤ 2 := by
                have hd := hR_degS rx hrxR
                have h2 : S.filter (fun x => G.Adj x rx) = G.neighborFinset rx ∩ S := by
                  ext x; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
                have h3 := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => G.Adj x rx)
                rw [h2] at h3; omega
              have hWz_sub : G.neighborFinset z ∩ W1 ⊆ badIdx.image fy := fun w hw => by
                obtain ⟨j, hfyj⟩ := hfy_surj w (mem_inter.mp hw).2
                exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hfyj ▸ (G.mem_neighborFinset z w).mp (mem_inter.mp hw).1⟩, hfyj⟩
              have h2 := card_le_card hWz_sub; rw [card_image_of_injective _ hfy_inj] at h2; omega
            let T := (G.neighborFinset rx ∩ S) ∩ (G.neighborFinset ry ∩ S)
            have hTc_eq : T.card = ((G.neighborFinset rx ∩ S) ∩ (G.neighborFinset ry ∩ S)).card := rfl
            have hTc : s - 4 ≤ T.card := by
              have h1 := hR_degS rx hrxR; have h2 := hR_degS ry hryR
              have hu : (G.neighborFinset rx ∩ S) ∪ (G.neighborFinset ry ∩ S) ⊆ S := union_subset inter_subset_right inter_subset_right
              have h3 := card_le_card hu; have h4 := card_union_add_card_inter (G.neighborFinset rx ∩ S) (G.neighborFinset ry ∩ S); omega
            let Bz := G.neighborFinset z ∩ W1
            have hBz_miss : ∀ w ∈ Bz, (T.filter (fun x => ¬ G.Adj x w)).card ≤ 1 := fun w hw =>
              le_trans (card_le_card (Finset.filter_subset_filter _ (Subset.trans inter_subset_left inter_subset_right)))
                (hW1_miss w (mem_inter.mp hw).2)
            have hBzc : Bz.card = (G.neighborFinset z ∩ W1).card := rfl
            have hTc2 : T.card = ((G.neighborFinset rx ∩ S) ∩ (G.neighborFinset ry ∩ S)).card := rfl
            obtain ⟨x1, hx1T, hx1_zero⟩ := exists_single_avg G T Bz (r := 1) (m := 0) hBz_miss (by omega)
            have hx1S : x1 ∈ S := (mem_inter.mp (mem_inter.mp hx1T).1).2
            have hx1rx : G.Adj rx x1 := (G.mem_neighborFinset rx x1).mp (mem_inter.mp (mem_inter.mp hx1T).1).1
            have hx1ry : G.Adj ry x1 := (G.mem_neighborFinset ry x1).mp (mem_inter.mp (mem_inter.mp hx1T).2).1
            have hx1W1 : ∀ w ∈ W1, G.Adj x1 w := fun w hw => by
              by_cases hwz : G.Adj z w
              · have hwB : w ∈ Bz := mem_inter.mpr ⟨(G.mem_neighborFinset z w).mpr hwz, hw⟩
                by_contra hna
                have hpos : 0 < (Bz.filter (fun b => ¬ G.Adj x1 b)).card := card_pos.mpr ⟨w, mem_filter.mpr ⟨hwB, hna⟩⟩
                omega
              · exact (hW1_full w hw hwz x1 hx1S).symm
            have hWnZ : 0 < (W1 \ G.neighborFinset z).card := by
              have hsd : (W1 \ G.neighborFinset z).card = W1.card - (G.neighborFinset z ∩ W1).card := by
                have : W1 \ G.neighborFinset z = W1 \ (G.neighborFinset z ∩ W1) := by ext y; simp
                rw [this, Finset.card_sdiff_of_subset inter_subset_right]
              omega
            obtain ⟨b1, hb1_sd⟩ := card_pos.mp hWnZ
            have hb1W : b1 ∈ W1 := (mem_sdiff.mp hb1_sd).1
            have hb1_all : ∀ x ∈ S, G.Adj b1 x := hW1_full b1 hb1W (fun h => (mem_sdiff.mp hb1_sd).2 ((G.mem_neighborFinset z b1).mpr h))
            have hz_ne : (G.neighborFinset z).Nonempty := by
              obtain ⟨p⟩ := hConn z b1
              cases p with
              | nil => exact absurd hb1W hzW1
              | cons hzw _ => exact ⟨_, (G.mem_neighborFinset z _).mpr hzw⟩
            obtain ⟨vz, hvzN⟩ := hz_ne
            have hvz_adj : G.Adj z vz := (G.mem_neighborFinset z vz).mp hvzN
            let D : Finset V := insert vz (insert x1 ({b1} : Finset V))
            have hD_card : D.card ≤ 3 := by
              have h1 := card_insert_le (a := vz) (s := insert x1 ({b1} : Finset V))
              have h2 := card_insert_le (a := x1) (s := ({b1} : Finset V))
              rw [card_singleton] at h2; dsimp only [D]; omega
            have hD_conn : IsConnectedSet G D := by
              have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1) (hb1_all x1 hx1S).symm
              rcases hpart_all vz with hveq | hvS | hvW | hvR
              · exact absurd (hveq ▸ hvz_adj) G.irrefl
              · exact isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self b1)) (hb1_all vz hvS).symm
              · exact isConnectedSet_insert_of_adj G h1 (mem_insert_self x1 _) (hx1W1 vz hvW).symm
              · rw [hR_pair] at hvR
                rcases mem_insert.mp hvR with hveq | hv'
                · exact isConnectedSet_insert_of_adj G h1 (mem_insert_self x1 _) (hveq ▸ hx1rx)
                · exact isConnectedSet_insert_of_adj G h1 (mem_insert_self x1 _) ((mem_singleton.mp hv') ▸ hx1ry)
            have hD_dom : IsDomSet G D := by
              intro v
              rcases hpart_all v with hveq | hvS | hvW | hvR
              · exact ⟨vz, mem_insert_self vz _, by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z vz).mpr hvz_adj)⟩
              · exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1)),
                  mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr (hb1_all v hvS).symm)⟩
              · exact ⟨x1, mem_insert_of_mem (mem_insert_self x1 _),
                  mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr (hx1W1 v hvW).symm)⟩
              · rw [hR_pair] at hvR
                rcases mem_insert.mp hvR with hveq | hv'
                · exact ⟨x1, mem_insert_of_mem (mem_insert_self x1 _), by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset rx x1).mpr hx1rx)⟩
                · exact ⟨x1, mem_insert_of_mem (mem_insert_self x1 _), by rw [mem_singleton.mp hv']; exact mem_insert_of_mem ((G.mem_neighborFinset ry x1).mpr hx1ry)⟩
            have hls := ls_ge_of_cds G D hD_conn hD_dom
            have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
              exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
            linarith
        · exfalso; push Not at hS2
          obtain ⟨x0, hx0S, hx0_le1⟩ := hS2
          have hWnZ_le1 : (W1 \ G.neighborFinset z).card ≤ 1 := by
            have hsub : W1 \ G.neighborFinset z ⊆ G.neighborFinset x0 ∩ W1 := fun w hw => by
              have hwW := (mem_sdiff.mp hw).1
              have hwnz : ¬ G.Adj z w := fun h => (mem_sdiff.mp hw).2 ((G.mem_neighborFinset z w).mpr h)
              exact mem_inter.mpr ⟨(G.mem_neighborFinset x0 w).mpr (hW1_full w hwW hwnz x0 hx0S).symm, hwW⟩
            have := card_le_card hsub; omega
          have hNz_eq : G.neighborFinset z ⊆ W1 := by
            have hsd : (W1 \ G.neighborFinset z).card = W1.card - (G.neighborFinset z ∩ W1).card := by
              have : W1 \ G.neighborFinset z = W1 \ (G.neighborFinset z ∩ W1) := by ext y; simp
              rw [this, Finset.card_sdiff_of_subset inter_subset_right]
            have h1 := card_le_card (inter_subset_left : G.neighborFinset z ∩ W1 ⊆ G.neighborFinset z)
            rw [G.card_neighborFinset_eq_degree] at h1
            have heq := Finset.eq_of_subset_of_card_le (inter_subset_left : G.neighborFinset z ∩ W1 ⊆ G.neighborFinset z)
              (by rw [G.card_neighborFinset_eq_degree]; omega)
            rw [← heq]; exact inter_subset_right
          have hNz_c : (G.neighborFinset z).card = s - 1 := by
            have hsd : (W1 \ G.neighborFinset z).card = W1.card - (G.neighborFinset z).card := Finset.card_sdiff_of_subset hNz_eq
            rw [G.card_neighborFinset_eq_degree] at hsd ⊢; omega
          have hNz_W1_eq : ∀ w ∈ G.neighborFinset z, ¬ G.Adj w x0 := by
            intro w hw hadj
            have hsub : insert w (W1 \ G.neighborFinset z) ⊆ G.neighborFinset x0 ∩ W1 := fun y hy => by
              rcases mem_insert.mp hy with hyeq | hy'
              · rw [hyeq]; exact mem_inter.mpr ⟨(G.mem_neighborFinset x0 w).mpr hadj.symm, hNz_eq hw⟩
              · have hyW := (mem_sdiff.mp hy').1
                have hynz : ¬ G.Adj z y := fun h => (mem_sdiff.mp hy').2 ((G.mem_neighborFinset z y).mpr h)
                exact mem_inter.mpr ⟨(G.mem_neighborFinset x0 y).mpr (hW1_full y hyW hynz x0 hx0S).symm, hyW⟩
            have hc := card_le_card hsub
            rw [card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 hw), Finset.card_sdiff_of_subset hNz_eq] at hc; omega
          have hNz_full : ∀ w ∈ G.neighborFinset z, ∀ x ∈ S.erase x0, G.Adj w x := fun w hw => by
            have hsub : G.neighborFinset w ∩ S ⊆ S.erase x0 := fun x hx =>
              mem_erase.mpr ⟨fun h => hNz_W1_eq w hw (h ▸ (G.mem_neighborFinset w x).mp (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
            have hd := hW1_degS w (hNz_eq hw)
            have heq := Finset.eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hx0S]; omega)
            intro x hx; rw [← heq] at hx; exact (G.mem_neighborFinset w x).mp (mem_inter.mp hx).1
          have hx0_S : s - 3 ≤ (G.neighborFinset x0 ∩ S.erase x0).card := by
            have hsub : G.neighborFinset x0 ⊆ (G.neighborFinset x0 ∩ W1) ∪ (R ∪ (G.neighborFinset x0 ∩ S.erase x0)) := fun y hy => by
              have hadj := (G.mem_neighborFinset x0 y).mp hy
              rcases hpart_all y with hyeq | hyS | hyW | hyR
              · exfalso; exact (Finset.disjoint_left.mp hdisjSW1) hx0S (hNz_eq ((G.mem_neighborFinset z x0).mpr (hyeq ▸ hadj).symm))
              · exact mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨hy, mem_erase.mpr ⟨hadj.ne.symm, hyS⟩⟩))
              · exact mem_union_left _ (mem_inter.mpr ⟨hy, hyW⟩)
              · exact mem_union_right _ (mem_union_left _ hyR)
            have h1 := card_le_card hsub
            have h2 := card_union_le (G.neighborFinset x0 ∩ W1) (R ∪ (G.neighborFinset x0 ∩ S.erase x0))
            have h3 := card_union_le R (G.neighborFinset x0 ∩ S.erase x0)
            have hdeg := hrest x0 (fun h => hzS (h ▸ hx0S)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
          let A0 := G.neighborFinset x0 ∩ S.erase x0
          let A1 := G.neighborFinset rx ∩ S.erase x0
          let A2 := G.neighborFinset ry ∩ S.erase x0
          have hA1c : s - 3 ≤ A1.card := by
            have h1 := hR_degS rx hrxR
            have hsub : G.neighborFinset rx ∩ S ⊆ insert x0 A1 := fun y hy => by
              by_cases hyx : y = x0; rw [hyx]; exact mem_insert_self x0 _
              exact mem_insert_of_mem (mem_inter.mpr ⟨(mem_inter.mp hy).1, mem_erase.mpr ⟨hyx, (mem_inter.mp hy).2⟩⟩)
            have h2 := card_le_card hsub; have h3 := card_insert_le (a := x0) (s := A1); omega
          have hA2c : s - 3 ≤ A2.card := by
            have h1 := hR_degS ry hryR
            have hsub : G.neighborFinset ry ∩ S ⊆ insert x0 A2 := fun y hy => by
              by_cases hyx : y = x0; rw [hyx]; exact mem_insert_self x0 _
              exact mem_insert_of_mem (mem_inter.mpr ⟨(mem_inter.mp hy).1, mem_erase.mpr ⟨hyx, (mem_inter.mp hy).2⟩⟩)
            have h2 := card_le_card hsub; have h3 := card_insert_le (a := x0) (s := A2); omega
          have hA12_pos : 0 < (A1 ∩ A2).card := by
            have hu : A1 ∪ A2 ⊆ S.erase x0 := union_subset inter_subset_right inter_subset_right
            have hc := card_le_card hu; rw [card_erase_of_mem hx0S] at hc
            have hcu := card_union_add_card_inter A1 A2; omega
          obtain ⟨x1, hx1⟩ := card_pos.mp hA12_pos
          have hx1S' : x1 ∈ S.erase x0 := (mem_inter.mp (mem_inter.mp hx1).1).2
          have hx1S : x1 ∈ S := (mem_erase.mp hx1S').2
          have hx1rx : G.Adj rx x1 := (G.mem_neighborFinset rx x1).mp (mem_inter.mp (mem_inter.mp hx1).1).1
          have hx1ry : G.Adj ry x1 := (G.mem_neighborFinset ry x1).mp (mem_inter.mp (mem_inter.mp hx1).2).1
          have hA0c : s - 3 ≤ A0.card := hx0_S
          obtain ⟨x2, hx2⟩ := card_pos.mp (by omega : 0 < A0.card)
          have hx2S' : x2 ∈ S.erase x0 := (mem_inter.mp hx2).2
          have hx2x0 : G.Adj x0 x2 := (G.mem_neighborFinset x0 x2).mp (mem_inter.mp hx2).1
          obtain ⟨w0, hw0Nz⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset z).card)
          let D : Finset V := insert x2 (insert x1 ({w0} : Finset V))
          have hD_card : D.card ≤ 3 := by
            have h1 := card_insert_le (a := x2) (s := insert x1 ({w0} : Finset V))
            have h2 := card_insert_le (a := x1) (s := ({w0} : Finset V))
            rw [card_singleton] at h2; dsimp only [D]; omega
          have hD_conn : IsConnectedSet G D := by
            have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G w0) (mem_singleton_self w0)
              (hNz_full w0 hw0Nz x1 hx1S').symm
            exact isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self w0))
              (hNz_full w0 hw0Nz x2 hx2S').symm
          have hD_dom : IsDomSet G D := by
            intro v
            rcases hpart_all v with hveq | hvS | hvW | hvR
            · exact ⟨w0, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self w0)), by rw [hveq]; exact mem_insert_of_mem hw0Nz⟩
            · by_cases hvx0 : v = x0
              · exact ⟨x2, mem_insert_self x2 _, by rw [hvx0]; exact mem_insert_of_mem ((G.mem_neighborFinset x0 x2).mpr hx2x0)⟩
              · exact ⟨w0, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self w0)),
                  mem_insert_of_mem ((G.mem_neighborFinset v w0).mpr (hNz_full w0 hw0Nz v (mem_erase.mpr ⟨hvx0, hvS⟩)).symm)⟩
            · by_cases hvNz : v ∈ G.neighborFinset z
              · exact ⟨x1, mem_insert_of_mem (mem_insert_self x1 _), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr (hNz_full v hvNz x1 hx1S'))⟩
              · exact ⟨x1, mem_insert_of_mem (mem_insert_self x1 _), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr
                  (hW1_full v hvW (fun h => hvNz ((G.mem_neighborFinset z v).mpr h)) x1 hx1S))⟩
            · rw [hR_pair] at hvR
              rcases mem_insert.mp hvR with hveq | hv'
              · exact ⟨x1, mem_insert_of_mem (mem_insert_self x1 _), by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset rx x1).mpr hx1rx)⟩
              · exact ⟨x1, mem_insert_of_mem (mem_insert_self x1 _), by rw [mem_singleton.mp hv']; exact mem_insert_of_mem ((G.mem_neighborFinset ry x1).mpr hx1ry)⟩
          have hls := ls_ge_of_cds G D hD_conn hD_dom
          have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
            exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
          linarith
      · exfalso
        have hR_nbr : ∀ r ∈ R, G.neighborFinset r ⊆ insert z S := fun r hr x hx => by
          have hadj := (G.mem_neighborFinset r x).mp hx
          have hri : r ∈ fib i0 := hR_fib ▸ hr
          obtain ⟨⟨hrz, hrS⟩, hfr⟩ := (mem_filter.mp hri).2
          by_cases hxz : x = z
          · rw [hxz]; exact mem_insert_self z S
          · by_cases hxS : x ∈ S
            · exact mem_insert_of_mem hxS
            · exfalso
              have hxR : x ∈ R := by
                rw [hR_fib]; exact mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨r, hrz, hrS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfr⟩
              rw [hR_pair] at hr hxR
              rcases mem_insert.mp hr with hreq | hr' <;> rcases mem_insert.mp hxR with hxeq | hx'
              · exact G.irrefl (hreq ▸ hxeq ▸ hadj)
              · exact hrxry_adj (hreq ▸ (mem_singleton.mp hx') ▸ hadj)
              · exact hrxry_adj ((mem_singleton.mp hr') ▸ hxeq ▸ hadj).symm
              · exact G.irrefl ((mem_singleton.mp hr') ▸ (mem_singleton.mp hx') ▸ hadj)
        have hR_full : ∀ r ∈ R, ¬ G.Adj z r → ∀ x ∈ S, G.Adj r x := fun r hr hnz => by
          have hsub : G.neighborFinset r ⊆ S := fun x hx => by
            rcases mem_insert.mp (hR_nbr r hr hx) with hxz | hxS
            · exact absurd (hxz ▸ (G.mem_neighborFinset r x).mp hx).symm hnz
            · exact hxS
          have hdeg := hrest r (fun h => hzR (h ▸ hr)); rw [← G.card_neighborFinset_eq_degree] at hdeg
          have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
          intro x hx; rw [← heq] at hx; exact (G.mem_neighborFinset r x).mp hx
        have hR_miss : ∀ r ∈ R, (S.filter (fun x => ¬ G.Adj x r)).card ≤ 1 := fun r hr => by
          have hsub : G.neighborFinset r ⊆ insert z (G.neighborFinset r ∩ S) := fun x hx => by
            rcases mem_insert.mp (hR_nbr r hr hx) with hxz | hxS
            · rw [hxz]; exact mem_insert_self z _
            · exact mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩)
          have h1 := card_le_card hsub; have h2 := card_insert_le (a := z) (s := G.neighborFinset r ∩ S)
          have hdeg := hrest r (fun h => hzR (h ▸ hr)); rw [← G.card_neighborFinset_eq_degree] at hdeg
          have h3 : S.filter (fun x => G.Adj x r) = G.neighborFinset r ∩ S := by
            ext x; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
          have h4 := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => G.Adj x r)
          rw [h3] at h4; omega
        exact delZ_smallDelta_a1_noedge_absurd_s7 G hConn z hs hn hdz hLs S (W1 ∪ R) hzS
          (fun h => by rcases mem_union.mp h with h1 | h2; exact hzW1 h1; exact hzR h2)
          (Finset.disjoint_union_right.mpr ⟨hdisjSW1, hdisjSR⟩) hScard
          (by rw [card_union_of_disjoint hdisjW1R]; omega)
          (fun v => by rcases hpart_all v with h1 | h2 | h3 | h4; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (mem_union_left R h3)); exact Or.inr (Or.inr (mem_union_right W1 h4)))
          (fun w hw => by rcases mem_union.mp hw with h1 | h2; exact hW1_full w h1; exact hR_full w h2)
          (fun w hw => by rcases mem_union.mp hw with h1 | h2; exact hW1_miss w h1; exact hR_miss w h2)
  · exfalso
    have hW1_ge : s - 1 ≤ W1.card := by omega
    have hR_miss4 : ∀ v ∈ R, (S.filter (fun x => ¬ G.Adj x v)).card ≤ 3 := fun v hv => by
      have h1 := hR_degS v hv
      have h2 : S.filter (fun x => G.Adj x v) = G.neighborFinset v ∩ S := by
        ext x; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
      have h3 := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => G.Adj x v)
      rw [h2] at h3; omega
    by_cases hWnZ : ∃ b1 ∈ W1, ¬ G.Adj z b1
    · obtain ⟨b1, hb1W, hb1nz⟩ := hWnZ
      have hb1_all : ∀ x ∈ S, G.Adj b1 x := hW1_full b1 hb1W hb1nz
      obtain ⟨x1, hx1S, x2, hx2S, hx12, hM0⟩ := exists_ordered_pair_avg G S S R (Subset.refl S) (r := 3) (m := 0) hR_miss4 (by
        have h1 : R.card * 6 ≤ 4 * 6 := Nat.mul_le_mul_right 6 hR_le
        have h2 : 7 * 6 ≤ S.card * (S.card - 1) := Nat.mul_le_mul (by omega) (by omega)
        omega)
      have hR_dom : ∀ v ∈ R, G.Adj x1 v ∨ G.Adj x2 v := fun v hv => by
        by_contra h; push Not at h
        have hpos : 0 < (R.filter (fun v => ¬ G.Adj x1 v ∧ ¬ G.Adj x2 v)).card :=
          card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, h⟩⟩
        omega
      have hW1_dom : ∀ w ∈ W1, G.Adj x1 w ∨ G.Adj x2 w := fun w hw => by
        by_contra h; push Not at h
        have hsub : ({x1, x2} : Finset V) ⊆ S.filter (fun x => ¬ G.Adj x w) := fun y hy => by
          rcases mem_insert.mp hy with hyeq | hy'
          · rw [hyeq]; exact mem_filter.mpr ⟨hx1S, h.1⟩
          · rw [mem_singleton.mp hy']; exact mem_filter.mpr ⟨hx2S, h.2⟩
        have hc := card_le_card hsub; rw [card_pair hx12] at hc; have hm := hW1_miss w hw; omega
      have hz_ne : (G.neighborFinset z).Nonempty := by
        obtain ⟨p⟩ := hConn z b1
        cases p with
        | nil => exact absurd hb1W hzW1
        | cons hzw _ => exact ⟨_, (G.mem_neighborFinset z _).mpr hzw⟩
      obtain ⟨vz, hvzN⟩ := hz_ne
      have hvz_adj : G.Adj z vz := (G.mem_neighborFinset z vz).mp hvzN
      let D : Finset V := insert vz (insert x2 (insert x1 ({b1} : Finset V)))
      have hD_card : D.card ≤ 4 := by
        have h1 := card_insert_le (a := vz) (s := insert x2 (insert x1 ({b1} : Finset V)))
        have h2 := card_insert_le (a := x2) (s := insert x1 ({b1} : Finset V))
        have h3 := card_insert_le (a := x1) (s := ({b1} : Finset V))
        rw [card_singleton] at h3; dsimp only [D]; omega
      have hD_conn : IsConnectedSet G D := by
        have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1) (hb1_all x1 hx1S).symm
        have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self b1)) (hb1_all x2 hx2S).symm
        rcases hpart_all vz with hveq | hvS | hvW | hvR
        · exact absurd (hveq ▸ hvz_adj) G.irrefl
        · exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1))) (hb1_all vz hvS).symm
        · rcases hW1_dom vz hvW with ha1 | ha2
          · exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_self x1 _)) ha1.symm
          · exact isConnectedSet_insert_of_adj G h2 (mem_insert_self x2 _) ha2.symm
        · rcases hR_dom vz hvR with ha1 | ha2
          · exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_self x1 _)) ha1.symm
          · exact isConnectedSet_insert_of_adj G h2 (mem_insert_self x2 _) ha2.symm
      have hD_dom : IsDomSet G D := by
        intro v
        rcases hpart_all v with hveq | hvS | hvW | hvR
        · exact ⟨vz, mem_insert_self vz _, by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z vz).mpr hvz_adj)⟩
        · exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1))),
            mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr (hb1_all v hvS).symm)⟩
        · rcases hW1_dom v hvW with ha1 | ha2
          · exact ⟨x1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self x1 _)), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr ha1.symm)⟩
          · exact ⟨x2, mem_insert_of_mem (mem_insert_self x2 _), mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr ha2.symm)⟩
        · rcases hR_dom v hvR with ha1 | ha2
          · exact ⟨x1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self x1 _)), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr ha1.symm)⟩
          · exact ⟨x2, mem_insert_of_mem (mem_insert_self x2 _), mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr ha2.symm)⟩
      have hls := ls_ge_of_cds G D hD_conn hD_dom
      have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
      linarith
    · push Not at hWnZ
      obtain ⟨b1, hb1W⟩ := card_pos.mp (by omega : 0 < W1.card)
      let Nb1 := G.neighborFinset b1 ∩ S
      have hNb1c : s - 1 ≤ Nb1.card := hW1_degS b1 hb1W
      have hR_miss_Nb1 : ∀ v ∈ R, (Nb1.filter (fun x => ¬ G.Adj x v)).card ≤ 3 := fun v hv =>
        le_trans (card_le_card (Finset.filter_subset_filter _ inter_subset_right)) (hR_miss4 v hv)
      obtain ⟨x1, hx1N, x2, hx2N, hx12, hM0⟩ := exists_ordered_pair_avg G Nb1 Nb1 R (Subset.refl Nb1) (r := 3) (m := 0) hR_miss_Nb1 (by
        have h1 : R.card * 6 ≤ 4 * 6 := Nat.mul_le_mul_right 6 hR_le
        have h2 : 6 * 5 ≤ Nb1.card * (Nb1.card - 1) := Nat.mul_le_mul (by omega) (by omega)
        omega)
      have hx1S : x1 ∈ S := (mem_inter.mp hx1N).2
      have hx2S : x2 ∈ S := (mem_inter.mp hx2N).2
      have hx1b1 : G.Adj b1 x1 := (G.mem_neighborFinset b1 x1).mp (mem_inter.mp hx1N).1
      have hx2b1 : G.Adj b1 x2 := (G.mem_neighborFinset b1 x2).mp (mem_inter.mp hx2N).1
      have hR_dom : ∀ v ∈ R, G.Adj x1 v ∨ G.Adj x2 v := fun v hv => by
        by_contra h; push Not at h
        have hpos : 0 < (R.filter (fun v => ¬ G.Adj x1 v ∧ ¬ G.Adj x2 v)).card :=
          card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, h⟩⟩
        omega
      have hW1_dom : ∀ w ∈ W1, G.Adj x1 w ∨ G.Adj x2 w := fun w hw => by
        by_contra h; push Not at h
        have hsub : ({x1, x2} : Finset V) ⊆ S.filter (fun x => ¬ G.Adj x w) := fun y hy => by
          rcases mem_insert.mp hy with hyeq | hy'
          · rw [hyeq]; exact mem_filter.mpr ⟨hx1S, h.1⟩
          · rw [mem_singleton.mp hy']; exact mem_filter.mpr ⟨hx2S, h.2⟩
        have hc := card_le_card hsub; rw [card_pair hx12] at hc; have hm := hW1_miss w hw; omega
      by_cases hSN : S ⊆ Nb1
      · let D : Finset V := insert x2 (insert x1 ({b1} : Finset V))
        have hD_card : D.card ≤ 4 := by
          have h1 := card_insert_le (a := x2) (s := insert x1 ({b1} : Finset V))
          have h2 := card_insert_le (a := x1) (s := ({b1} : Finset V))
          rw [card_singleton] at h2; dsimp only [D]; omega
        have hD_conn : IsConnectedSet G D := by
          have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1) hx1b1.symm
          exact isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self b1)) hx2b1.symm
        have hD_dom : IsDomSet G D := by
          intro v
          rcases hpart_all v with hveq | hvS | hvW | hvR
          · exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1)),
              by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z b1).mpr (hWnZ b1 hb1W))⟩
          · exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1)),
              mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr ((G.mem_neighborFinset b1 v).mp (mem_inter.mp (hSN hvS)).1).symm)⟩
          · rcases hW1_dom v hvW with ha1 | ha2
            · exact ⟨x1, mem_insert_of_mem (mem_insert_self x1 _), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr ha1.symm)⟩
            · exact ⟨x2, mem_insert_self x2 _, mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr ha2.symm)⟩
          · rcases hR_dom v hvR with ha1 | ha2
            · exact ⟨x1, mem_insert_of_mem (mem_insert_self x1 _), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr ha1.symm)⟩
            · exact ⟨x2, mem_insert_self x2 _, mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr ha2.symm)⟩
        have hls := ls_ge_of_cds G D hD_conn hD_dom
        have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
        linarith
      · obtain ⟨s0, hs0S, hs0nN⟩ := Finset.not_subset.mp hSN
        have hs0_uniq : ∀ x ∈ S, x ≠ s0 → x ∈ Nb1 := fun x hx hne => by
          by_contra hxn
          have hsub : ({x, s0} : Finset V) ⊆ S \ Nb1 := fun y hy => by
            rcases mem_insert.mp hy with hyeq | hy'
            · rw [hyeq]; exact mem_sdiff.mpr ⟨hx, hxn⟩
            · rw [mem_singleton.mp hy']; exact mem_sdiff.mpr ⟨hs0S, hs0nN⟩
          have h1 := card_le_card hsub
          rw [card_pair hne] at h1
          have hsub2 : Nb1 ⊆ S := fun y hy => (mem_inter.mp hy).2
          have h2 : (S \ Nb1).card ≤ 1 := by
            rw [Finset.card_sdiff_of_subset hsub2, hScard]; omega
          omega
        have hy_ex : ∃ y, y ≠ z ∧ G.Adj s0 y := by
          have hsub : G.neighborFinset s0 ⊆ insert z ((G.neighborFinset s0).erase z) := fun y hy => by
            by_cases hyz : y = z; rw [hyz]; exact mem_insert_self z _
            exact mem_insert_of_mem (mem_erase.mpr ⟨hyz, hy⟩)
          have h1 := card_le_card hsub; have h2 := card_insert_le (a := z) (s := (G.neighborFinset s0).erase z)
          have hdeg := hrest s0 (fun h => hzS (h ▸ hs0S)); rw [← G.card_neighborFinset_eq_degree] at hdeg
          obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < ((G.neighborFinset s0).erase z).card)
          exact ⟨y, (mem_erase.mp hy).1, (G.mem_neighborFinset s0 y).mp (mem_erase.mp hy).2⟩
        obtain ⟨y, hyz, hs0y⟩ := hy_ex
        let D : Finset V := insert y (insert x2 (insert x1 ({b1} : Finset V)))
        have hD_card : D.card ≤ 4 := by
          have h1 := card_insert_le (a := y) (s := insert x2 (insert x1 ({b1} : Finset V)))
          have h2 := card_insert_le (a := x2) (s := insert x1 ({b1} : Finset V))
          have h3 := card_insert_le (a := x1) (s := ({b1} : Finset V))
          rw [card_singleton] at h3; dsimp only [D]; omega
        have hD_conn : IsConnectedSet G D := by
          have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1) hx1b1.symm
          have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self b1)) hx2b1.symm
          rcases hpart_all y with hyeq | hyS | hyW | hyR
          · exact absurd hyeq hyz
          · have hyN : y ∈ Nb1 := hs0_uniq y hyS hs0y.ne.symm
            exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1)))
              ((G.mem_neighborFinset b1 y).mp (mem_inter.mp hyN).1).symm
          · rcases hW1_dom y hyW with ha1 | ha2
            · exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_self x1 _)) ha1.symm
            · exact isConnectedSet_insert_of_adj G h2 (mem_insert_self x2 _) ha2.symm
          · rcases hR_dom y hyR with ha1 | ha2
            · exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_self x1 _)) ha1.symm
            · exact isConnectedSet_insert_of_adj G h2 (mem_insert_self x2 _) ha2.symm
        have hD_dom : IsDomSet G D := by
          intro v
          rcases hpart_all v with hveq | hvS | hvW | hvR
          · exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1))),
              by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z b1).mpr (hWnZ b1 hb1W))⟩
          · by_cases hvs0 : v = s0
            · exact ⟨y, mem_insert_self y _, by rw [hvs0]; exact mem_insert_of_mem ((G.mem_neighborFinset s0 y).mpr hs0y)⟩
            · exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1))),
                mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr ((G.mem_neighborFinset b1 v).mp (mem_inter.mp (hs0_uniq v hvS hvs0)).1).symm)⟩
          · rcases hW1_dom v hvW with ha1 | ha2
            · exact ⟨x1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self x1 _)), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr ha1.symm)⟩
            · exact ⟨x2, mem_insert_of_mem (mem_insert_self x2 _), mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr ha2.symm)⟩
          · rcases hR_dom v hvR with ha1 | ha2
            · exact ⟨x1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self x1 _)), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr ha1.symm)⟩
            · exact ⟨x2, mem_insert_of_mem (mem_insert_self x2 _), mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr ha2.symm)⟩
        have hls := ls_ge_of_cds G D hD_conn hD_dom
        have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
        linarith


/-- **`a = 2` (`|S| = s + 1, Δ = 4`) small-`Δ` engine lowered to `7 ≤ s` (0 sorry)**:
In `hNzW, ¬ hS3`, `|T0| ≥ s - 4 ≥ 3` gives `|Bz| * 2 ≤ 2 * (s - 1) < 3 * (s - 1) ≤ |T0| * (|Nb1| - 1)`
directly for all `7 ≤ s`. -/
lemma delZ_smallDelta_a2_s7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ}
    (hs : 7 ≤ s) (hn : Fintype.card V = 2 * s + 4)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (hLs : Ls G < 2 * (s : ℝ))
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = s + 1)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (s + 2))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    IsTraceable G := by
  classical
  let fib : Fin (s + 2) → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (s + 2))) fib := by
    intro i _ j _ hij; change Disjoint (fib i) (fib j); rw [Finset.disjoint_left]
    intro w hw1 hw2; simp only [fib, mem_filter, mem_univ, true_and] at hw1 hw2
    exact hij (hw1.choose_spec.symm.trans hw2.choose_spec)
  have hfib_ne : ∀ i : Fin (s + 2), 1 ≤ (fib i).card := fun i => by
    obtain ⟨u, hu⟩ := hf i; exact card_pos.mpr ⟨u.1, mem_filter.mpr ⟨mem_univ u.1, u.2, hu⟩⟩
  let W1 : Finset V := Finset.univ.biUnion fib
  have hunion_eq : W1 ∪ insert z S = Finset.univ := by
    ext w; simp only [W1, mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hwz : w = z
    · exact Or.inr (Or.inl hwz)
    · by_cases hwS : w ∈ S
      · exact Or.inr (Or.inr hwS)
      · exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
  have hdisj_zS : Disjoint W1 (insert z S) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    simp only [W1, mem_biUnion, mem_univ, true_and, fib, mem_filter] at hw1
    obtain ⟨_, ⟨hwz, hwS⟩, _⟩ := hw1
    rcases mem_insert.mp hw2 with hweq | hwS'
    · exact hwz hweq
    · exact hwS hwS'
  have hW1c : W1.card = s + 2 := by
    have h := congrArg Finset.card hunion_eq
    rw [card_union_of_disjoint hdisj_zS, card_insert_of_notMem hzS, card_univ] at h; omega
  have hfib_one : ∀ i : Fin (s + 2), (fib i).card = 1 := fun i => by
    have hsum : ∑ j : Fin (s + 2), (fib j).card = s + 2 := by
      rw [← card_biUnion hfib_disj]; exact hW1c
    have hother : s + 1 ≤ ∑ j ∈ Finset.univ.erase i, (fib j).card := by
      calc s + 1 = ∑ _j ∈ Finset.univ.erase i, 1 := by
            rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, smul_eq_mul, mul_one]; simp
        _ ≤ _ := Finset.sum_le_sum fun j _ => hfib_ne j
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i)
    have htot : (fib i).card + ∑ j ∈ Finset.univ.erase i, (fib j).card = s + 2 := by rw [hsplit]; exact hsum
    have h1 := hfib_ne i; omega
  have hzW1 : z ∉ W1 := fun h => (Finset.disjoint_left.mp hdisj_zS) h (mem_insert_self z S)
  have hdisjSW1 : Disjoint S W1 := by
    rw [Finset.disjoint_left]; intro x hxS hxW
    exact (Finset.disjoint_left.mp hdisj_zS) hxW (mem_insert_of_mem hxS)
  have hpart : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W1 := fun v => by
    have := hunion_eq ▸ mem_univ v
    rcases mem_union.mp this with hW | hzS'
    · exact Or.inr (Or.inr hW)
    · rcases mem_insert.mp hzS' with hveq | hS
      · exact Or.inl hveq
      · exact Or.inr (Or.inl hS)
  have hW1_nbr : ∀ w ∈ W1, G.neighborFinset w ⊆ insert z S := fun w hw => by
    obtain ⟨i, _, hwi⟩ := mem_biUnion.mp hw
    obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hwi).2
    intro x hx; have hadj := (G.mem_neighborFinset w x).mp hx
    by_cases hxz : x = z
    · rw [hxz]; exact mem_insert_self z S
    · by_cases hxS : x ∈ S
      · exact mem_insert_of_mem hxS
      · exfalso
        have hxi : x ∈ fib i := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩
        have hpair : ({w, x} : Finset V) ⊆ fib i := fun y hy => by
          rcases mem_insert.mp hy with hyeq | hy'
          · rw [hyeq]; exact hwi
          · rw [mem_singleton.mp hy']; exact hxi
        have := card_le_card hpair; rw [card_pair hadj.ne, hfib_one i] at this; omega
  have hW1_degS : ∀ w ∈ W1, s - 1 ≤ (G.neighborFinset w ∩ S).card := fun w hw => by
    have hsub : G.neighborFinset w ⊆ insert z (G.neighborFinset w ∩ S) := fun x hx => by
      rcases mem_insert.mp (hW1_nbr w hw hx) with hxz | hxS
      · rw [hxz]; exact mem_insert_self z _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩)
    have h1 := card_le_card hsub; have h2 := card_insert_le (a := z) (s := G.neighborFinset w ∩ S)
    have hdeg := hrest w (fun h => hzW1 (by rw [← h]; exact hw)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hW1_degS_nz : ∀ w ∈ W1, ¬ G.Adj z w → s ≤ (G.neighborFinset w ∩ S).card := fun w hw hnz => by
    have hsub : G.neighborFinset w ⊆ G.neighborFinset w ∩ S := fun x hx => by
      rcases mem_insert.mp (hW1_nbr w hw hx) with hxz | hxS
      · exact absurd (by rw [← hxz]; exact ((G.mem_neighborFinset w x).mp hx).symm) hnz
      · exact mem_inter.mpr ⟨hx, hxS⟩
    have h1 := card_le_card hsub
    have hdeg := hrest w (fun h => hzW1 (by rw [← h]; exact hw)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hW1_miss_nz : ∀ w ∈ W1, ¬ G.Adj z w → (S.filter (fun x => ¬ G.Adj x w)).card ≤ 1 := fun w hw hnz => by
    have h1 := hW1_degS_nz w hw hnz
    have h2 : S.filter (fun x => G.Adj x w) = G.neighborFinset w ∩ S := by
      ext x; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
    have h3 := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => G.Adj x w)
    rw [h2] at h3; omega
  have hW1_miss_z : ∀ w ∈ W1, (S.filter (fun x => ¬ G.Adj x w)).card ≤ 2 := fun w hw => by
    have h1 := hW1_degS w hw
    have h2 : S.filter (fun x => G.Adj x w) = G.neighborFinset w ∩ S := by
      ext x; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
    have h3 := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => G.Adj x w)
    rw [h2] at h3; omega
  by_cases hNzW : ∃ z1 ∈ W1, G.Adj z z1
  · obtain ⟨z1, hz1W, hzz1⟩ := hNzW
    let W' := W1.erase z1
    have hW'c : W'.card = s + 1 := by rw [card_erase_of_mem hz1W]; omega
    have hdisjSW' : Disjoint S W' := Disjoint.mono_right (erase_subset z1 W1) hdisjSW1
    by_cases hS3 : ∀ x ∈ S, 3 ≤ (G.neighborFinset x ∩ W').card
    · have hore : ∀ x ∈ S, ∀ y ∈ W', ¬ G.Adj x y → (s + 1) + 1 ≤ (G.neighborFinset x ∩ W').card + (G.neighborFinset y ∩ S).card :=
        fun x hx y hy _ => by have h1 := hS3 x hx; have h2 := hW1_degS y (mem_erase.mp hy).2; omega
      obtain ⟨fx, fy, hfx_inj, hfy_inj, hfx_S, hfy_W', hs1, hs2⟩ :=
        bipartite_hamCycle_of_ore G S W' hdisjSW' (k := s + 1) (by omega) hScard hW'c hore
      have hfx_surj : ∀ y ∈ S, ∃ i : Fin (s + 1), fx i = y := fun y hy => by
        have hsub : Finset.univ.image fx ⊆ S := fun x hx => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hfx_S i
        have heq : Finset.univ.image fx = S :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hfx_inj, Finset.card_univ, Fintype.card_fin, hScard])
        have hmem : y ∈ Finset.univ.image fx := by rw [heq]; exact hy
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
        exact ⟨i, hi⟩
      obtain ⟨x0, hx0⟩ := card_pos.mp (by have := hW1_degS z1 hz1W; omega : 0 < (G.neighborFinset z1 ∩ S).card)
      obtain ⟨r, hfxr⟩ := hfx_surj x0 (mem_inter.mp hx0).2
      have hadj_z1r : G.Adj z1 (fx r) := hfxr ▸ (G.mem_neighborFinset z1 x0).mp (mem_inter.mp hx0).1
      obtain ⟨P, hP0, _, hPSW'⟩ := bipartiteCycle_path_xy G S W' hdisjSW' (by omega) fx fy hfx_inj hfy_inj hfx_S hfy_W' hs1 hs2 r
      have hz1_not : ∀ i, P.f i ≠ z1 := fun i h => by
        rcases mem_union.mp (h ▸ hPSW' i) with hS | hW'
        · exact (Finset.disjoint_left.mp hdisjSW1) hS hz1W
        · exact (mem_erase.mp hW').1 rfl
      let Q1 := P.consHead z1 hz1_not (hP0 ▸ hadj_z1r)
      have hz_not : ∀ i, Q1.f i ≠ z := fun i h => by
        dsimp only [Q1, PathVec.consHead] at h
        split_ifs at h
        · exact hzW1 (h ▸ hz1W)
        · rcases mem_union.mp (h ▸ hPSW' _) with hS | hW'
          · exact hzS hS
          · exact hzW1 (mem_erase.mp hW').2
      let Q2 := Q1.consHead z hz_not (by simp [Q1, PathVec.consHead]; exact hzz1)
      exact isTraceable_of_pathVec_card G Q2 (by omega)
    · exfalso; push Not at hS3
      obtain ⟨x0, hx0S, hx0_le2⟩ := hS3
      have hWnZ_c : 3 ≤ (W' \ G.neighborFinset z).card := by
        have h1 : (G.neighborFinset z ∩ W').card ≤ s - 2 := by
          have hs' : G.neighborFinset z ∩ W' ⊆ (G.neighborFinset z).erase z1 := fun w hw =>
            mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hw).2).1, (mem_inter.mp hw).1⟩
          have hc := card_le_card hs'
          rw [card_erase_of_mem ((G.mem_neighborFinset z z1).mpr hzz1), G.card_neighborFinset_eq_degree] at hc; omega
        have hsd : (W' \ G.neighborFinset z).card = W'.card - (G.neighborFinset z ∩ W').card := by
          have : W' \ G.neighborFinset z = W' \ (G.neighborFinset z ∩ W') := by ext y; simp
          rw [this, Finset.card_sdiff_of_subset inter_subset_right]
        omega
      have hb1_ex : 0 < ((W' \ G.neighborFinset z) \ (G.neighborFinset x0 ∩ W')).card := by
        have hsub : (W' \ G.neighborFinset z) ∩ (G.neighborFinset x0 ∩ W') ⊆ G.neighborFinset x0 ∩ W' := inter_subset_right
        have h1 := card_le_card hsub
        have hsd : ((W' \ G.neighborFinset z) \ (G.neighborFinset x0 ∩ W')).card =
            (W' \ G.neighborFinset z).card - ((W' \ G.neighborFinset z) ∩ (G.neighborFinset x0 ∩ W')).card := by
          have : (W' \ G.neighborFinset z) \ (G.neighborFinset x0 ∩ W') =
              (W' \ G.neighborFinset z) \ ((W' \ G.neighborFinset z) ∩ (G.neighborFinset x0 ∩ W')) := by ext y; simp
          rw [this, Finset.card_sdiff_of_subset inter_subset_left]
        omega
      obtain ⟨b1, hb1⟩ := card_pos.mp hb1_ex
      have hb1W' : b1 ∈ W' := (mem_sdiff.mp (mem_sdiff.mp hb1).1).1
      have hb1W : b1 ∈ W1 := (mem_erase.mp hb1W').2
      have hb1nz : ¬ G.Adj z b1 := fun h => (mem_sdiff.mp (mem_sdiff.mp hb1).1).2 ((G.mem_neighborFinset z b1).mpr h)
      have hb1nx0 : ¬ G.Adj x0 b1 := fun h => (mem_sdiff.mp hb1).2 (mem_inter.mpr ⟨(G.mem_neighborFinset x0 b1).mpr h, hb1W'⟩)
      let Nb1 := G.neighborFinset b1 ∩ S
      have hNb1_eq : Nb1 = S.erase x0 := by
        have hsub : Nb1 ⊆ S.erase x0 := fun x hx =>
          mem_erase.mpr ⟨fun h => hb1nx0 (by rw [← h]; exact ((G.mem_neighborFinset b1 x).mp (mem_inter.mp hx).1).symm), (mem_inter.mp hx).2⟩
        have h1 := hW1_degS_nz b1 hb1W hb1nz
        have hNb1c : Nb1.card = (G.neighborFinset b1 ∩ S).card := rfl
        exact Finset.eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hx0S]; omega)
      have hNb1c : Nb1.card = s := by rw [hNb1_eq, card_erase_of_mem hx0S]; omega
      let T0 := Nb1 ∩ G.neighborFinset x0
      have hT0c : s - 4 ≤ T0.card := by
        have hT0eq : T0.card = (Nb1 ∩ G.neighborFinset x0).card := rfl
        have hsub : G.neighborFinset x0 ⊆ insert z (insert z1 ((G.neighborFinset x0 ∩ W') ∪ T0)) := fun y hy => by
          have hadj := (G.mem_neighborFinset x0 y).mp hy
          rcases hpart y with hyeq | hyS | hyW
          · rw [hyeq]; exact mem_insert_self z _
          · refine mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨?_, hy⟩)))
            rw [hNb1_eq]; exact mem_erase.mpr ⟨hadj.ne.symm, hyS⟩
          · by_cases hyz1 : y = z1
            · rw [hyz1]; exact mem_insert_of_mem (mem_insert_self z1 _)
            · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨hy, mem_erase.mpr ⟨hyz1, hyW⟩⟩)))
        have h1 := card_le_card hsub
        have h2 := card_insert_le (a := z) (s := insert z1 ((G.neighborFinset x0 ∩ W') ∪ T0))
        have h3 := card_insert_le (a := z1) (s := (G.neighborFinset x0 ∩ W') ∪ T0)
        have h4 := card_union_le (G.neighborFinset x0 ∩ W') T0
        have hdeg := hrest x0 (fun h => hzS (by rw [← h]; exact hx0S)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
      let Bz := W1.filter (fun w => G.Adj z w)
      have hBzc : Bz.card ≤ s - 1 := by
        have hBz_eq : Bz.card = (W1.filter (fun w => G.Adj z w)).card := rfl
        have hsub : Bz ⊆ G.neighborFinset z := fun w hw => (G.mem_neighborFinset z w).mpr (mem_filter.mp hw).2
        have h1 := card_le_card hsub; rw [G.card_neighborFinset_eq_degree] at h1; omega
      have hBz_miss : ∀ w ∈ Bz, (Nb1.filter (fun x => ¬ G.Adj x w)).card ≤ 2 := fun w hw =>
        le_trans (card_le_card (Finset.filter_subset_filter _ inter_subset_right)) (hW1_miss_z w (mem_filter.mp hw).1)
      obtain ⟨x1, hx1T0, x2, hx2N, hx12, hM0⟩ := exists_ordered_pair_avg G T0 Nb1 Bz inter_subset_left (r := 2) (m := 0) hBz_miss (by
        have h1 : Bz.card * 2 ≤ (s - 1) * 2 := Nat.mul_le_mul_right 2 hBzc
        have h2 : 3 * (s - 1) ≤ T0.card * (Nb1.card - 1) := Nat.mul_le_mul (by omega) (by omega)
        omega)
      have hx1N : x1 ∈ Nb1 := (mem_inter.mp hx1T0).1
      have hx1x0 : G.Adj x0 x1 := (G.mem_neighborFinset x0 x1).mp (mem_inter.mp hx1T0).2
      have hx1S : x1 ∈ S := (mem_inter.mp hx1N).2
      have hx2S : x2 ∈ S := (mem_inter.mp hx2N).2
      have hx1b1 : G.Adj b1 x1 := (G.mem_neighborFinset b1 x1).mp (mem_inter.mp hx1N).1
      have hx2b1 : G.Adj b1 x2 := (G.mem_neighborFinset b1 x2).mp (mem_inter.mp hx2N).1
      have hW1_dom : ∀ w ∈ W1, G.Adj x1 w ∨ G.Adj x2 w := fun w hw => by
        by_cases hwz : G.Adj z w
        · have hwB : w ∈ Bz := mem_filter.mpr ⟨hw, hwz⟩
          by_contra h; push Not at h
          have hpos : 0 < (Bz.filter (fun b => ¬ G.Adj x1 b ∧ ¬ G.Adj x2 b)).card :=
            card_pos.mpr ⟨w, mem_filter.mpr ⟨hwB, h⟩⟩
          omega
        · by_contra h; push Not at h
          have hsub : ({x1, x2} : Finset V) ⊆ S.filter (fun x => ¬ G.Adj x w) := fun y hy => by
            rcases mem_insert.mp hy with hyeq | hy'
            · rw [hyeq]; exact mem_filter.mpr ⟨hx1S, h.1⟩
            · rw [mem_singleton.mp hy']; exact mem_filter.mpr ⟨hx2S, h.2⟩
          have hc := card_le_card hsub; rw [card_pair hx12] at hc; have hm := hW1_miss_nz w hw hwz; omega
      let D : Finset V := insert z1 (insert x2 (insert x1 ({b1} : Finset V)))
      have hD_card : D.card ≤ 4 := by
        have h1 := card_insert_le (a := z1) (s := insert x2 (insert x1 ({b1} : Finset V)))
        have h2 := card_insert_le (a := x2) (s := insert x1 ({b1} : Finset V))
        have h3 := card_insert_le (a := x1) (s := ({b1} : Finset V))
        rw [card_singleton] at h3; dsimp only [D]; omega
      have hD_conn : IsConnectedSet G D := by
        have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1) hx1b1.symm
        have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self b1)) hx2b1.symm
        rcases hW1_dom z1 hz1W with ha1 | ha2
        · exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_self x1 _)) ha1.symm
        · exact isConnectedSet_insert_of_adj G h2 (mem_insert_self x2 _) ha2.symm
      have hD_dom : IsDomSet G D := by
        intro v
        rcases hpart v with hveq | hvS | hvW
        · exact ⟨z1, mem_insert_self z1 _, by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z z1).mpr hzz1)⟩
        · by_cases hvx0 : v = x0
          · exact ⟨x1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self x1 _)),
              by rw [hvx0]; exact mem_insert_of_mem ((G.mem_neighborFinset x0 x1).mpr hx1x0)⟩
          · have hvN : v ∈ Nb1 := by rw [hNb1_eq]; exact mem_erase.mpr ⟨hvx0, hvS⟩
            exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1))),
              mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr ((G.mem_neighborFinset b1 v).mp (mem_inter.mp hvN).1).symm)⟩
        · rcases hW1_dom v hvW with ha1 | ha2
          · exact ⟨x1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self x1 _)), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr ha1.symm)⟩
          · exact ⟨x2, mem_insert_of_mem (mem_insert_self x2 _), mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr ha2.symm)⟩
      have hls := ls_ge_of_cds G D hD_conn hD_dom
      have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
      linarith
  · exfalso; push Not at hNzW
    obtain ⟨b1, hb1W⟩ := card_pos.mp (by omega : 0 < W1.card)
    have hz_ne : (G.neighborFinset z).Nonempty := by
      obtain ⟨p⟩ := hConn z b1
      cases p with
      | nil => exact absurd hb1W hzW1
      | cons hzw _ => exact ⟨_, (G.mem_neighborFinset z _).mpr hzw⟩
    obtain ⟨vz, hvzN⟩ := hz_ne
    have hvz_adj : G.Adj z vz := (G.mem_neighborFinset z vz).mp hvzN
    have hvzS : vz ∈ S := by
      rcases hpart vz with hveq | hS | hW
      · exact absurd (hveq ▸ hvz_adj) G.irrefl
      · exact hS
      · exact absurd hvz_adj (hNzW vz hW)
    have hpair_dom_W1 : ∀ x1 ∈ S, ∀ x2 ∈ S, x1 ≠ x2 → ∀ w ∈ W1, G.Adj x1 w ∨ G.Adj x2 w := fun x1 hx1 x2 hx2 hne w hw => by
      by_contra h; push Not at h
      have hsub : ({x1, x2} : Finset V) ⊆ S.filter (fun x => ¬ G.Adj x w) := fun y hy => by
        rcases mem_insert.mp hy with hyeq | hy'
        · rw [hyeq]; exact mem_filter.mpr ⟨hx1, h.1⟩
        · rw [mem_singleton.mp hy']; exact mem_filter.mpr ⟨hx2, h.2⟩
      have hc := card_le_card hsub; rw [card_pair hne] at hc; have hm := hW1_miss_nz w hw (hNzW w hw); omega
    let Nb1 := G.neighborFinset b1 ∩ S
    have hNb1c : s ≤ Nb1.card := hW1_degS_nz b1 hb1W (hNzW b1 hb1W)
    by_cases hvzN' : vz ∈ Nb1
    · obtain ⟨x2, hx2⟩ := card_pos.mp (by rw [card_erase_of_mem hvzN']; omega : 0 < (Nb1.erase vz).card)
      have hx2N : x2 ∈ Nb1 := (mem_erase.mp hx2).2; have hx2ne : x2 ≠ vz := (mem_erase.mp hx2).1
      have hx2S : x2 ∈ S := (mem_inter.mp hx2N).2
      have h1_conn : IsConnectedSet G (insert x2 (insert vz ({b1} : Finset V))) := by
        have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1)
          ((G.mem_neighborFinset b1 vz).mp (mem_inter.mp hvzN').1).symm
        exact isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self b1))
          ((G.mem_neighborFinset b1 x2).mp (mem_inter.mp hx2N).1).symm
      by_cases hSN : S ⊆ Nb1
      · let D : Finset V := insert x2 (insert vz ({b1} : Finset V))
        have hD_card : D.card ≤ 4 := by
          have h1 := card_insert_le (a := x2) (s := insert vz ({b1} : Finset V))
          have h2 := card_insert_le (a := vz) (s := ({b1} : Finset V))
          rw [card_singleton] at h2; dsimp only [D]; omega
        have hD_dom : IsDomSet G D := by
          intro v
          rcases hpart v with hveq | hvS | hvW
          · exact ⟨vz, mem_insert_of_mem (mem_insert_self vz _), by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z vz).mpr hvz_adj)⟩
          · exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1)),
              mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr ((G.mem_neighborFinset b1 v).mp (mem_inter.mp (hSN hvS)).1).symm)⟩
          · rcases hpair_dom_W1 x2 hx2S vz hvzS hx2ne v hvW with ha1 | ha2
            · exact ⟨x2, mem_insert_self x2 _, mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr ha1.symm)⟩
            · exact ⟨vz, mem_insert_of_mem (mem_insert_self vz _), mem_insert_of_mem ((G.mem_neighborFinset v vz).mpr ha2.symm)⟩
        have hls := ls_ge_of_cds G D h1_conn hD_dom
        have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
        linarith
      · obtain ⟨s0, hs0S, hs0nN⟩ := Finset.not_subset.mp hSN
        have hs0_uniq : ∀ x ∈ S, x ≠ s0 → x ∈ Nb1 := fun x hx hne => by
          by_contra hxn
          have hsub : ({x, s0} : Finset V) ⊆ S \ Nb1 := fun y hy => by
            rcases mem_insert.mp hy with hyeq | hy'
            · rw [hyeq]; exact mem_sdiff.mpr ⟨hx, hxn⟩
            · rw [mem_singleton.mp hy']; exact mem_sdiff.mpr ⟨hs0S, hs0nN⟩
          have h1 := card_le_card hsub
          rw [card_pair hne] at h1
          have hsub2 : Nb1 ⊆ S := fun y hy => (mem_inter.mp hy).2
          have h2 : (S \ Nb1).card ≤ 1 := by
            rw [Finset.card_sdiff_of_subset hsub2, hScard]; omega
          omega
        have hy_ex : ∃ y, y ≠ z ∧ G.Adj s0 y := by
          have hsub : G.neighborFinset s0 ⊆ insert z ((G.neighborFinset s0).erase z) := fun y hy => by
            by_cases hyz : y = z; rw [hyz]; exact mem_insert_self z _
            exact mem_insert_of_mem (mem_erase.mpr ⟨hyz, hy⟩)
          have h1 := card_le_card hsub; have h2 := card_insert_le (a := z) (s := (G.neighborFinset s0).erase z)
          have hdeg := hrest s0 (fun h => hzS (by rw [← h]; exact hs0S)); rw [← G.card_neighborFinset_eq_degree] at hdeg
          obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < ((G.neighborFinset s0).erase z).card)
          exact ⟨y, (mem_erase.mp hy).1, (G.mem_neighborFinset s0 y).mp (mem_erase.mp hy).2⟩
        obtain ⟨y, hyz, hs0y⟩ := hy_ex
        let D : Finset V := insert y (insert x2 (insert vz ({b1} : Finset V)))
        have hD_card : D.card ≤ 4 := by
          have h1 := card_insert_le (a := y) (s := insert x2 (insert vz ({b1} : Finset V)))
          have h2 := card_insert_le (a := x2) (s := insert vz ({b1} : Finset V))
          have h3 := card_insert_le (a := vz) (s := ({b1} : Finset V))
          rw [card_singleton] at h3; dsimp only [D]; omega
        have hD_conn : IsConnectedSet G D := by
          rcases hpart y with hyeq | hyS | hyW
          · exact absurd hyeq hyz
          · have hyN := hs0_uniq y hyS hs0y.ne.symm
            exact isConnectedSet_insert_of_adj G h1_conn (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1)))
              ((G.mem_neighborFinset b1 y).mp (mem_inter.mp hyN).1).symm
          · rcases hpair_dom_W1 x2 hx2S vz hvzS hx2ne y hyW with ha1 | ha2
            · exact isConnectedSet_insert_of_adj G h1_conn (mem_insert_self x2 _) ha1.symm
            · exact isConnectedSet_insert_of_adj G h1_conn (mem_insert_of_mem (mem_insert_self vz _)) ha2.symm
        have hD_dom : IsDomSet G D := by
          intro v
          rcases hpart v with hveq | hvS | hvW
          · exact ⟨vz, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self vz _)),
              by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z vz).mpr hvz_adj)⟩
          · by_cases hvs0 : v = s0
            · exact ⟨y, mem_insert_self y _, by rw [hvs0]; exact mem_insert_of_mem ((G.mem_neighborFinset s0 y).mpr hs0y)⟩
            · exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1))),
                mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr ((G.mem_neighborFinset b1 v).mp (mem_inter.mp (hs0_uniq v hvS hvs0)).1).symm)⟩
          · rcases hpair_dom_W1 x2 hx2S vz hvzS hx2ne v hvW with ha1 | ha2
            · exact ⟨x2, mem_insert_of_mem (mem_insert_self x2 _), mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr ha1.symm)⟩
            · exact ⟨vz, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self vz _)), mem_insert_of_mem ((G.mem_neighborFinset v vz).mpr ha2.symm)⟩
        have hls := ls_ge_of_cds G D hD_conn hD_dom
        have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
        linarith
    · have hNb1_eq : Nb1 = S.erase vz := by
        have hsub : Nb1 ⊆ S.erase vz := fun x hx => mem_erase.mpr ⟨fun h => hvzN' (by rw [← h]; exact hx), (mem_inter.mp hx).2⟩
        exact Finset.eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hvzS]; omega)
      by_cases hN_adj : ∃ x1 ∈ Nb1, G.Adj vz x1
      · obtain ⟨x1, hx1N, hvzx1⟩ := hN_adj
        have hx1S : x1 ∈ S := (mem_inter.mp hx1N).2
        have hx1ne : x1 ≠ vz := hvzx1.ne.symm
        let D : Finset V := insert vz (insert x1 ({b1} : Finset V))
        have hD_card : D.card ≤ 4 := by
          have h1 := card_insert_le (a := vz) (s := insert x1 ({b1} : Finset V))
          have h2 := card_insert_le (a := x1) (s := ({b1} : Finset V))
          rw [card_singleton] at h2; dsimp only [D]; omega
        have hD_conn : IsConnectedSet G D := by
          have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1)
            ((G.mem_neighborFinset b1 x1).mp (mem_inter.mp hx1N).1).symm
          exact isConnectedSet_insert_of_adj G h1 (mem_insert_self x1 _) hvzx1
        have hD_dom : IsDomSet G D := by
          intro v
          rcases hpart v with hveq | hvS | hvW
          · exact ⟨vz, mem_insert_self vz _, by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z vz).mpr hvz_adj)⟩
          · by_cases hvvz : v = vz
            · exact ⟨vz, mem_insert_self vz _, by rw [hvvz]; exact mem_insert_self vz _⟩
            · have hvN : v ∈ Nb1 := by rw [hNb1_eq]; exact mem_erase.mpr ⟨hvvz, hvS⟩
              exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1)),
                mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr ((G.mem_neighborFinset b1 v).mp (mem_inter.mp hvN).1).symm)⟩
          · rcases hpair_dom_W1 x1 hx1S vz hvzS hx1ne v hvW with ha1 | ha2
            · exact ⟨x1, mem_insert_of_mem (mem_insert_self x1 _), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr ha1.symm)⟩
            · exact ⟨vz, mem_insert_self vz _, mem_insert_of_mem ((G.mem_neighborFinset v vz).mpr ha2.symm)⟩
        have hls := ls_ge_of_cds G D hD_conn hD_dom
        have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
        linarith
      · push Not at hN_adj
        have hsub : G.neighborFinset vz ⊆ insert z (G.neighborFinset vz ∩ W1) := fun y hy => by
          have hadj := (G.mem_neighborFinset vz y).mp hy
          rcases hpart y with hyeq | hyS | hyW
          · rw [hyeq]; exact mem_insert_self z _
          · have hyN : y ∈ Nb1 := by rw [hNb1_eq]; exact mem_erase.mpr ⟨hadj.ne.symm, hyS⟩
            exact absurd hadj (hN_adj y hyN)
          · exact mem_insert_of_mem (mem_inter.mpr ⟨hy, hyW⟩)
        have h1 := card_le_card hsub; have h2 := card_insert_le (a := z) (s := G.neighborFinset vz ∩ W1)
        have hdeg := hrest vz (fun h => hzS (by rw [← h]; exact hvzS)); rw [← G.card_neighborFinset_eq_degree] at hdeg
        obtain ⟨b2, hb2⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset vz ∩ W1).card)
        have hb2W : b2 ∈ W1 := (mem_inter.mp hb2).2
        have hvzb2 : G.Adj vz b2 := (G.mem_neighborFinset vz b2).mp (mem_inter.mp hb2).1
        have hx1_ex : 0 < (Nb1 ∩ G.neighborFinset b2).card := by
          have hsub2 : G.neighborFinset b2 ∩ S ⊆ insert vz (Nb1 ∩ G.neighborFinset b2) := fun y hy => by
            by_cases hyv : y = vz
            · rw [hyv]; exact mem_insert_self vz _
            · refine mem_insert_of_mem (mem_inter.mpr ⟨?_, (mem_inter.mp hy).1⟩)
              rw [hNb1_eq]; exact mem_erase.mpr ⟨hyv, (mem_inter.mp hy).2⟩
          have h3 := card_le_card hsub2; have h4 := card_insert_le (a := vz) (s := Nb1 ∩ G.neighborFinset b2)
          have h5 := hW1_degS_nz b2 hb2W (hNzW b2 hb2W); omega
        obtain ⟨x1, hx1⟩ := card_pos.mp hx1_ex
        have hx1N : x1 ∈ Nb1 := (mem_inter.mp hx1).1
        have hx1S : x1 ∈ S := (mem_inter.mp hx1N).2
        have hx1ne : x1 ≠ vz := fun h => hvzN' (by rw [← h]; exact hx1N)
        have hb2x1 : G.Adj b2 x1 := (G.mem_neighborFinset b2 x1).mp (mem_inter.mp hx1).2
        let D : Finset V := insert vz (insert b2 (insert x1 ({b1} : Finset V)))
        have hD_card : D.card ≤ 4 := by
          have h1' := card_insert_le (a := vz) (s := insert b2 (insert x1 ({b1} : Finset V)))
          have h2' := card_insert_le (a := b2) (s := insert x1 ({b1} : Finset V))
          have h3' := card_insert_le (a := x1) (s := ({b1} : Finset V))
          rw [card_singleton] at h3'; dsimp only [D]; omega
        have hD_conn : IsConnectedSet G D := by
          have h1' := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1)
            ((G.mem_neighborFinset b1 x1).mp (mem_inter.mp hx1N).1).symm
          have h2' := isConnectedSet_insert_of_adj G h1' (mem_insert_self x1 _) hb2x1
          exact isConnectedSet_insert_of_adj G h2' (mem_insert_self b2 _) hvzb2
        have hD_dom : IsDomSet G D := by
          intro v
          rcases hpart v with hveq | hvS | hvW
          · exact ⟨vz, mem_insert_self vz _, by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z vz).mpr hvz_adj)⟩
          · by_cases hvvz : v = vz
            · exact ⟨vz, mem_insert_self vz _, by rw [hvvz]; exact mem_insert_self vz _⟩
            · have hvN : v ∈ Nb1 := by rw [hNb1_eq]; exact mem_erase.mpr ⟨hvvz, hvS⟩
              exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1))),
                mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr ((G.mem_neighborFinset b1 v).mp (mem_inter.mp hvN).1).symm)⟩
          · rcases hpair_dom_W1 x1 hx1S vz hvzS hx1ne v hvW with ha1 | ha2
            · exact ⟨x1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self x1 _)), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr ha1.symm)⟩
            · exact ⟨vz, mem_insert_self vz _, mem_insert_of_mem ((G.mem_neighborFinset v vz).mpr ha2.symm)⟩
        have hls := ls_ge_of_cds G D hD_conn hD_dom
        have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
        linarith


/-- **Unconditional `n ∈ [2s+1, 2s+4]` closure for `7 ≤ s` (0 sorry)** (in particular `s = 7, 15 ≤ n ≤ 18`):
Combines `delZ_close_2s1_to_2s4_s7` (1-tough `G - z`), `delZ_smallDelta_a0_s7` (`|S| = s - 1`),
`delZ_smallDelta_k_mid_absurd_s7` (`2 ≤ |S| ≤ s - 2`), and the `7 ≤ s` non-1-tough engines
`delZ_smallDelta_k1_s7`, `delZ_smallDelta_a1_s7`, `delZ_smallDelta_a2_s7`. -/
theorem delZ_close_2s1_to_2s4_uncond_s7 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ} (hs : 7 ≤ s)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (hn_lo : 2 * s + 1 ≤ Fintype.card V)
    (hn_hi : Fintype.card V ≤ 2 * s + 4)
    (hLs : Ls G < 2 * (s : ℝ)) :
    IsTraceable G := by
  by_cases htough : IsOneTough (G.induce {v : V | v ≠ z})
  · exact delZ_close_2s1_to_2s4_s7 G hConn z hs hrest hdz hn_lo hn_hi htough hLs
  · set Δ := Fintype.card V - 2 * s with hΔ_def
    have hΔ1 : 1 ≤ Δ := by omega
    have hΔ4 : Δ ≤ 4 := by omega
    have hn_eq : Fintype.card V = 2 * s + Δ := by omega
    unfold IsOneTough at htough; push Not at htough
    obtain ⟨S', hS'_ne, f', hf', hno'⟩ := htough
    let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hzS : z ∉ S := fun h => by
      obtain ⟨⟨x, hx⟩, _, hxeq⟩ := mem_map.mp h; exact hx hxeq
    have hScard_eq : S.card = S'.card := card_map _
    have hS_ne : S.Nonempty := ⟨hS'_ne.choose.1, mem_map.mpr ⟨hS'_ne.choose, hS'_ne.choose_spec, rfl⟩⟩
    have hmem_S : ∀ w : V, (hw : w ≠ z) → (w ∈ S ↔ (⟨w, hw⟩ : {v : V | v ≠ z}) ∈ S') := fun w hw => by
      simp only [S, mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
      exact ⟨fun ⟨a, ha, hmem, heq⟩ => by subst heq; exact hmem, fun h => ⟨w, hw, h, rfl⟩⟩
    let f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1) := fun w =>
      Fin.cast (by omega : S'.card + 1 = S.card + 1)
        (f' ⟨⟨w.1, w.2.1⟩, fun hm => w.2.2 ((hmem_S w.1 w.2.1).mpr hm)⟩)
    have hf : Function.Surjective f := fun i => by
      obtain ⟨⟨⟨v, hv⟩, hvS'⟩, hfv⟩ := hf' (Fin.cast (by omega : S.card + 1 = S'.card + 1) i)
      refine ⟨⟨v, hv, fun hm => hvS' ((hmem_S v hv).mp hm)⟩, ?_⟩
      dsimp only [f]; rw [hfv]; exact Fin.ext (by simp)
    have hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v := fun u v huv => by
      have heq := hno' ⟨⟨u.1, u.2.1⟩, fun hm => u.2.2 ((hmem_S u.1 u.2.1).mpr hm)⟩
        ⟨⟨v.1, v.2.1⟩, fun hm => v.2.2 ((hmem_S v.1 v.2.1).mpr hm)⟩ huv
      dsimp only [f]; rw [heq]
    have hS_ub : S.card ≤ s + 1 := by
      have hsurj_le : S.card + 1 ≤ Fintype.card V - 1 - S.card := by
        have hcard_dom : Fintype.card {w : V // w ≠ z ∧ w ∉ S} = Fintype.card V - 1 - S.card := by
          rw [Fintype.card_subtype]
          have heq : (Finset.univ.filter (fun w : V => w ≠ z ∧ w ∉ S)) = Finset.univ \ insert z S := by
            ext w; simp [mem_sdiff, mem_insert, not_or]
          rw [heq, Finset.card_sdiff_of_subset (subset_univ _), card_univ, card_insert_of_notMem hzS]; omega
        have hle := Fintype.card_le_of_surjective f hf
        rw [Fintype.card_fin, hcard_dom] at hle; exact hle
      omega
    by_cases hk1 : S.card = 1
    · let f2 : {w : V // w ≠ z ∧ w ∉ S} → Fin 2 := fun w => Fin.cast (by omega : S.card + 1 = 2) (f w)
      have hf2 : Function.Surjective f2 := fun i => by
        obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : 2 = S.card + 1) i)
        exact ⟨w, by dsimp only [f2]; rw [hw]; exact Fin.ext (by simp)⟩
      have hno2 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f2 u = f2 v := fun u v huv => by
        dsimp only [f2]; rw [hno u v huv]
      exact delZ_smallDelta_k1_s7 G hConn z hs hΔ1 hΔ4 hn_eq hrest hdz hLs S hzS hk1 f2 hf2 hno2
    · by_cases hmid : S.card ≤ s - 2
      · exfalso
        exact delZ_smallDelta_k_mid_absurd_s7 G z hs hΔ4 hn_eq hrest hdz S hzS (by have h := Finset.card_pos.mpr hS_ne; omega) hmid f hf hno
      · by_cases ha0 : S.card = s - 1
        · let f0 : {w : V // w ≠ z ∧ w ∉ S} → Fin s := fun w => Fin.cast (by omega : S.card + 1 = s) (f w)
          have hf0 : Function.Surjective f0 := fun i => by
            obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : s = S.card + 1) i)
            exact ⟨w, by dsimp only [f0]; rw [hw]; exact Fin.ext (by simp)⟩
          have hno0 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f0 u = f0 v := fun u v huv => by
            dsimp only [f0]; rw [hno u v huv]
          exact delZ_smallDelta_a0_s7 G z hs hΔ1 hΔ4 hn_eq hrest hdz hLs S hzS ha0 f0 hf0 hno0
        · by_cases ha1 : S.card = s
          · let f1 : {w : V // w ≠ z ∧ w ∉ S} → Fin (s + 1) := fun w => Fin.cast (by omega : S.card + 1 = s + 1) (f w)
            have hf1 : Function.Surjective f1 := fun i => by
              obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : s + 1 = S.card + 1) i)
              exact ⟨w, by dsimp only [f1]; rw [hw]; exact Fin.ext (by simp)⟩
            have hno1 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f1 u = f1 v := fun u v huv => by
              dsimp only [f1]; rw [hno u v huv]
            exact delZ_smallDelta_a1_s7 G hConn z hs hΔ1 hΔ4 hn_eq hrest hdz hLs S hzS ha1 f1 hf1 hno1
          · have ha2 : S.card = s + 1 := by omega
            have hΔeq4 : Δ = 4 := by
              have hsurj_le : S.card + 1 ≤ Fintype.card V - 1 - S.card := by
                have hcard_dom : Fintype.card {w : V // w ≠ z ∧ w ∉ S} = Fintype.card V - 1 - S.card := by
                  rw [Fintype.card_subtype]
                  have heq : (Finset.univ.filter (fun w : V => w ≠ z ∧ w ∉ S)) = Finset.univ \ insert z S := by
                    ext w; simp [mem_sdiff, mem_insert, not_or]
                  rw [heq, Finset.card_sdiff_of_subset (subset_univ _), card_univ, card_insert_of_notMem hzS]; omega
                have hle := Fintype.card_le_of_surjective f hf
                rw [Fintype.card_fin, hcard_dom] at hle; exact hle
              omega
            let f2 : {w : V // w ≠ z ∧ w ∉ S} → Fin (s + 2) := fun w => Fin.cast (by omega : S.card + 1 = s + 2) (f w)
            have hf2 : Function.Surjective f2 := fun i => by
              obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : s + 2 = S.card + 1) i)
              exact ⟨w, by dsimp only [f2]; rw [hw]; exact Fin.ext (by simp)⟩
            have hno2 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f2 u = f2 v := fun u v huv => by
              dsimp only [f2]; rw [hno u v huv]
            exact delZ_smallDelta_a2_s7 G hConn z hs (by omega) hrest hdz hLs S hzS ha2 f2 hf2 hno2

end WOWII190
