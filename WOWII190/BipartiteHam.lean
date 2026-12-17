import WOWII190.OreTraceable

/-!
# BipartiteHam.lean

Two self-contained classical Hamiltonian graph theory theorems (0 sorry, 0 custom axioms):
1. `isHamiltonianConnected_of_ore`: Ore's Hamiltonian-connectedness theorem
   (`|W| ≥ 3`, `d(u) + d(v) ≥ |W| + 1` for non-adjacent `u ≠ v` ⇒ Hamiltonian `PathVec`
   between every `a ≠ b`).
2. `bipartite_hamCycle_of_ore`: Moon–Moser / Ore bipartite Hamiltonicity theorem
   (`|X| = |Y| = k ≥ 2`, `d_Y(x) + d_X(y) ≥ k + 1` for non-adjacent `x ∈ X, y ∈ Y` ⇒
   alternating Hamiltonian cycle on `X ∪ Y`).
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Ore's Hamiltonian-Connectedness Theorem (0 sorry!)**:
If `|W| ≥ 3` and every non-adjacent pair `u ≠ v` in `H` satisfies `H.degree u + H.degree v ≥ |W| + 1`,
then for every `a ≠ b`, there is a Hamiltonian `PathVec H (|W| - 1)` from `a` to `b`. -/
theorem isHamiltonianConnected_of_ore {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hn : 3 ≤ Fintype.card W)
    (hore : ∀ u v : W, u ≠ v → ¬ H.Adj u v → Fintype.card W + 1 ≤ H.degree u + H.degree v)
    (a b : W) (hab : a ≠ b) :
    ∃ P : PathVec H (Fintype.card W - 1), P.f 0 = a ∧ P.f (Fin.last (Fintype.card W - 1)) = b := by
  classical
  set n := Fintype.card W
  suffices hmain : ∀ m : ℕ, ∀ (H : SimpleGraph W) [DecidableRel H.Adj],
      (Finset.univ.filter (fun p : W × W => p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2)).card = m →
      (∀ u v : W, u ≠ v → ¬ H.Adj u v → n + 1 ≤ H.degree u + H.degree v) →
      ∃ P : PathVec H (n - 1), P.f 0 = a ∧ P.f (Fin.last (n - 1)) = b by
    exact hmain _ H rfl hore
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro H _ hm hore
    by_cases hfull : ∀ u v : W, u ≠ v → H.Adj u v
    · let Mid : Finset W := (Finset.univ.erase a).erase b
      have hb_in : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
      have hMid_card : Mid.card = n - 2 := by
        dsimp [Mid]
        rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
        omega
      let eMid : Fin (n - 2) ≃ Mid := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hMid_card])).symm
      let f : Fin n → W := fun i =>
        if h0 : i.1 = 0 then a
        else if hlast : i.1 = n - 1 then b
        else (eMid ⟨i.1 - 1, by omega⟩).1
      have hfinj : Function.Injective f := by
        intro i j hij
        dsimp only [f] at hij
        split_ifs at hij with hi0 hj0 hjlast hilast hj0' hjlast'
        · exact Fin.ext (by omega)
        · exact False.elim (hab hij)
        · have hm := (eMid ⟨j.1 - 1, by omega⟩).2
          exact False.elim ((Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 hij.symm)
        · exact False.elim (hab hij.symm)
        · exact Fin.ext (by omega)
        · have hm := (eMid ⟨j.1 - 1, by omega⟩).2
          exact False.elim ((Finset.mem_erase.mp hm).1 hij.symm)
        · have hm := (eMid ⟨i.1 - 1, by omega⟩).2
          exact False.elim ((Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 hij)
        · have hm := (eMid ⟨i.1 - 1, by omega⟩).2
          exact False.elim ((Finset.mem_erase.mp hm).1 hij)
        · have heq := eMid.injective (Subtype.ext hij)
          have := congrArg Fin.val heq; dsimp at this
          exact Fin.ext (by omega)
      refine ⟨⟨fun i => f ⟨i.1, by omega⟩,
        fun i j hij => Fin.ext (by have := congrArg Fin.val (hfinj hij); exact this),
        fun i => hfull _ _ (fun heq => by
          have := congrArg Fin.val (hfinj heq); dsimp at this; omega)⟩, ?_, ?_⟩
      · simp [f]
      · simp [f, show n - 1 ≠ 0 by omega]
    · push Not at hfull
      obtain ⟨u, v, huv, hnuv⟩ := hfull
      let H' : SimpleGraph W :=
        { Adj := fun x y => H.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)
          symm := ⟨fun x y h => by
            rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl h.symm
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          loopless := ⟨fun x h => by
            rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact H.loopless.irrefl x h
            · exact huv rfl
            · exact huv rfl⟩ }
      have hm' : (Finset.univ.filter (fun p : W × W => p.1 ≠ p.2 ∧ ¬ H'.Adj p.1 p.2)).card < m := by
        rw [← hm]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun p hp => ?_, fun heq => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨hp.1, fun h => hp.2 (Or.inl h)⟩
        · have hmem : (u, v) ∈ Finset.univ.filter (fun p : W × W => p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2) := by
            simp [huv, hnuv]
          rw [← heq] at hmem
          have h2 : ¬ H'.Adj u v := (Finset.mem_filter.mp hmem).2.2
          exact h2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have hore' : ∀ x y : W, x ≠ y → ¬ H'.Adj x y → n + 1 ≤ H'.degree x + H'.degree y := by
        intro x y hxy hnxy
        have hle : ∀ w : W, H.degree w ≤ H'.degree w := fun w => by
          rw [← H.card_neighborFinset_eq_degree, ← H'.card_neighborFinset_eq_degree]
          exact Finset.card_le_card fun z hz => (H'.mem_neighborFinset w z).mpr (Or.inl ((H.mem_neighborFinset w z).mp hz))
        have h1 := hore x y hxy (fun h => hnxy (Or.inl h))
        have := hle x; have := hle y; omega
      obtain ⟨P, hPa, hPb⟩ := ih _ hm' H' rfl hore'
      by_cases hP_in_H : ∀ i : Fin (n - 1), H.Adj (P.f i.castSucc) (P.f i.succ)
      · exact ⟨⟨P.f, P.inj, hP_in_H⟩, hPa, hPb⟩
      · push Not at hP_in_H
        obtain ⟨i₀, hi₀_notH⟩ := hP_in_H
        have hi₀_H' := P.adj i₀
        have hi₀_uv : (P.f i₀.castSucc = u ∧ P.f i₀.succ = v) ∨ (P.f i₀.castSucc = v ∧ P.f i₀.succ = u) :=
          hi₀_H'.resolve_left hi₀_notH
        let u₁ := P.f i₀.castSucc
        let v₁ := P.f i₀.succ
        have hu₁v₁_ore : n + 1 ≤ H.degree u₁ + H.degree v₁ := by
          have hdeg_eq : ∀ x y : W, x = y → H.degree x = H.degree y := fun x y h => by subst h; rfl
          rcases hi₀_uv with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [hdeg_eq u₁ u h1, hdeg_eq v₁ v h2]; exact hore u v huv hnuv
          · rw [hdeg_eq u₁ v h1, hdeg_eq v₁ u h2]; have := hore u v huv hnuv; omega
        have hP_other : ∀ j : Fin (n - 1), j ≠ i₀ → H.Adj (P.f j.castSucc) (P.f j.succ) := by
          intro j hj
          rcases P.adj j with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h
          · rcases hi₀_uv with ⟨h3, h4⟩ | ⟨h3, h4⟩
            · exact False.elim (hj (Fin.ext (by have := congrArg Fin.val (P.inj (h1.trans h3.symm)); dsimp at this; exact this)))
            · have := congrArg Fin.val (P.inj (h1.trans h4.symm))
              have := congrArg Fin.val (P.inj (h2.trans h3.symm))
              dsimp at *; omega
          · rcases hi₀_uv with ⟨h3, h4⟩ | ⟨h3, h4⟩
            · have := congrArg Fin.val (P.inj (h1.trans h4.symm))
              have := congrArg Fin.val (P.inj (h2.trans h3.symm))
              dsimp at *; omega
            · exact False.elim (hj (Fin.ext (by have := congrArg Fin.val (P.inj (h1.trans h3.symm)); dsimp at this; exact this)))
        have hP_bij : Function.Bijective P.f := (Fintype.bijective_iff_injective_and_card P.f).mpr
          ⟨P.inj, by rw [Fintype.card_fin]; omega⟩
        let eP : Fin (n - 1 + 1) ≃ W := Equiv.ofBijective P.f hP_bij
        let Su : Finset (Fin (n - 1)) :=
          (Finset.univ.erase i₀).filter (fun j => H.Adj u₁ (P.f j.castSucc))
        let Sv : Finset (Fin (n - 1)) :=
          (Finset.univ.erase i₀).filter (fun j => H.Adj v₁ (P.f j.succ))
        have hSu_card : H.degree u₁ - 1 ≤ Su.card := by
          have hdeg : (H.neighborFinset u₁).card = H.degree u₁ := H.card_neighborFinset_eq_degree u₁
          let T := (H.neighborFinset u₁).erase (P.f (Fin.last (n - 1)))
          have hT_card : H.degree u₁ - 1 ≤ T.card := by
            by_cases hm : P.f (Fin.last (n - 1)) ∈ H.neighborFinset u₁
            · dsimp [T]; rw [Finset.card_erase_of_mem hm, hdeg]
            · dsimp [T]; rw [Finset.erase_eq_of_notMem hm, hdeg]; omega
          have hT_le : T.card ≤ Su.card := by
            let phi : W → Fin (n - 1) := fun w =>
              if h : (eP.symm w).1 < n - 1 then ⟨(eP.symm w).1, h⟩ else i₀
            refine Finset.card_le_card_of_injOn phi ?_ ?_
            · intro w hw
              have hwn : w ∈ H.neighborFinset u₁ := (Finset.mem_erase.mp hw).2
              have hne_last : w ≠ P.f (Fin.last (n - 1)) := (Finset.mem_erase.mp hw).1
              have hidx : P.f (eP.symm w) = w := eP.apply_symm_apply w
              have hlt : (eP.symm w).1 < n - 1 := by
                by_contra hge
                have heq : eP.symm w = Fin.last (n - 1) := Fin.ext (by simp [Fin.last]; omega)
                exact hne_last (hidx.symm.trans (congrArg P.f heq))
              dsimp only [phi]; rw [dif_pos hlt]
              refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun heq => ?_, Finset.mem_univ _⟩, ?_⟩
              · have h1 : eP.symm w = i₀.castSucc := Fin.ext (by have := congrArg Fin.val heq; exact this)
                have hwu : w = u₁ := hidx.symm.trans (congrArg P.f h1)
                exact H.loopless.irrefl u₁ (hwu ▸ (H.mem_neighborFinset u₁ w).mp hwn)
              · have h2 : P.f (⟨(eP.symm w).1, hlt⟩ : Fin (n - 1)).castSucc = w := hidx
                exact h2.symm ▸ (H.mem_neighborFinset u₁ w).mp hwn
            · intro w₁ hw₁ w₂ hw₂ heq
              have hne1 : w₁ ≠ P.f (Fin.last (n - 1)) := (Finset.mem_erase.mp hw₁).1
              have hne2 : w₂ ≠ P.f (Fin.last (n - 1)) := (Finset.mem_erase.mp hw₂).1
              have hlt1 : (eP.symm w₁).1 < n - 1 := by
                by_contra hge; exact hne1 ((eP.apply_symm_apply w₁).symm.trans (congrArg P.f (Fin.ext (by simp [Fin.last]; omega))))
              have hlt2 : (eP.symm w₂).1 < n - 1 := by
                by_contra hge; exact hne2 ((eP.apply_symm_apply w₂).symm.trans (congrArg P.f (Fin.ext (by simp [Fin.last]; omega))))
              dsimp only [phi] at heq; rw [dif_pos hlt1, dif_pos hlt2] at heq
              exact eP.symm.injective (Fin.ext (by have := congrArg Fin.val heq; exact this))
          omega
        have hSv_card : H.degree v₁ - 1 ≤ Sv.card := by
          have hdeg : (H.neighborFinset v₁).card = H.degree v₁ := H.card_neighborFinset_eq_degree v₁
          let T := (H.neighborFinset v₁).erase (P.f 0)
          have hT_card : H.degree v₁ - 1 ≤ T.card := by
            by_cases hm : P.f 0 ∈ H.neighborFinset v₁
            · dsimp [T]; rw [Finset.card_erase_of_mem hm, hdeg]
            · dsimp [T]; rw [Finset.erase_eq_of_notMem hm, hdeg]; omega
          have hT_le : T.card ≤ Sv.card := by
            let psi : W → Fin (n - 1) := fun w =>
              if h : 0 < (eP.symm w).1 then ⟨(eP.symm w).1 - 1, by omega⟩ else i₀
            refine Finset.card_le_card_of_injOn psi ?_ ?_
            · intro w hw
              have hwn : w ∈ H.neighborFinset v₁ := (Finset.mem_erase.mp hw).2
              have hne0 : w ≠ P.f 0 := (Finset.mem_erase.mp hw).1
              have hidx : P.f (eP.symm w) = w := eP.apply_symm_apply w
              have hpos : 0 < (eP.symm w).1 := by
                by_contra h0
                have heq : eP.symm w = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
                exact hne0 (hidx.symm.trans (congrArg P.f heq))
              dsimp only [psi]; rw [dif_pos hpos]
              refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun heq => ?_, Finset.mem_univ _⟩, ?_⟩
              · have h1 : eP.symm w = i₀.succ := Fin.ext (by have := congrArg Fin.val heq; simp at this ⊢; omega)
                have hwv : w = v₁ := hidx.symm.trans (congrArg P.f h1)
                exact H.loopless.irrefl v₁ (hwv ▸ (H.mem_neighborFinset v₁ w).mp hwn)
              · have h2 : P.f (⟨(eP.symm w).1 - 1, by omega⟩ : Fin (n - 1)).succ = w := by
                  convert hidx using 2; exact Fin.ext (by simp [Fin.succ]; omega)
                exact h2.symm ▸ (H.mem_neighborFinset v₁ w).mp hwn
            · intro w₁ hw₁ w₂ hw₂ heq
              have hne1 : w₁ ≠ P.f 0 := (Finset.mem_erase.mp hw₁).1
              have hne2 : w₂ ≠ P.f 0 := (Finset.mem_erase.mp hw₂).1
              have hpos1 : 0 < (eP.symm w₁).1 := by
                by_contra h0; exact hne1 ((eP.apply_symm_apply w₁).symm.trans (congrArg P.f (Fin.ext (by rw [Fin.val_zero]; omega))))
              have hpos2 : 0 < (eP.symm w₂).1 := by
                by_contra h0; exact hne2 ((eP.apply_symm_apply w₂).symm.trans (congrArg P.f (Fin.ext (by rw [Fin.val_zero]; omega))))
              dsimp only [psi] at heq; rw [dif_pos hpos1, dif_pos hpos2] at heq
              exact eP.symm.injective (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
          omega
        have hinter_ne : (Su ∩ Sv).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hdisj : Disjoint Su Sv := Finset.disjoint_iff_inter_eq_empty.mpr hempty
          have hsub : Su ∪ Sv ⊆ Finset.univ.erase i₀ :=
            Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ i₀),
              Finset.card_univ, Fintype.card_fin] at hle
          omega
        obtain ⟨j, hj⟩ := hinter_ne
        have hjne : j ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).1).1
        have hju : H.Adj u₁ (P.f j.castSucc) := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2
        have hjv : H.Adj v₁ (P.f j.succ) := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2
        by_cases hlt : j.1 < i₀.1
        · let g : Fin (n - 1 + 1) → W := fun t =>
            if h1 : t.1 ≤ j.1 then P.f t
            else if h2 : t.1 ≤ i₀.1 then P.f ⟨i₀.1 + j.1 + 1 - t.1, by omega⟩
            else P.f t
          have hginj : Function.Injective g := by
            intro x y hxy
            dsimp only [g] at hxy
            split_ifs at hxy with hx1 hy1 hy2 hx2 hy1' hy2' <;>
              (have hval := congrArg Fin.val (P.inj hxy); (try dsimp only at hval); exact Fin.ext (by omega))
          refine ⟨⟨g, hginj, fun t => ?_⟩, ?_, ?_⟩
          · dsimp only [g]
            by_cases ht1 : t.1 < j.1
            · rw [dif_pos (by dsimp; omega), dif_pos (by dsimp; omega)]
              exact hP_other t (fun h => by rw [h] at ht1; omega)
            · by_cases ht2 : t.1 = j.1
              · rw [dif_pos (by dsimp; omega), dif_neg (by dsimp; omega), dif_pos (by dsimp; omega)]
                convert hju.symm using 2 <;> (apply Fin.ext; simp; try omega)
              · by_cases ht3 : t.1 < i₀.1
                · rw [dif_neg (by dsimp; omega), dif_pos (by dsimp; omega),
                      dif_neg (by dsimp; omega), dif_pos (by dsimp; omega)]
                  have h' := (hP_other ⟨i₀.1 + j.1 - t.1, by omega⟩ (fun h => by
                    have := congrArg Fin.val h; dsimp at this; omega)).symm
                  convert h' using 2 <;> (apply Fin.ext; simp; try omega)
                · by_cases ht4 : t.1 = i₀.1
                  · rw [dif_neg (by dsimp; omega), dif_pos (by dsimp; omega),
                        dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]
                    convert hjv.symm using 2 <;> (apply Fin.ext; simp; try omega)
                  · rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega),
                        dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]
                    exact hP_other t (fun h => by rw [h] at ht3 ht4; omega)
          · dsimp only [g]; rw [dif_pos (by simp)]; exact hPa
          · dsimp only [g]
            rw [dif_neg (by dsimp [Fin.last]; omega), dif_neg (by dsimp [Fin.last]; omega)]
            exact hPb
        · have hgt : i₀.1 < j.1 := by
            have : j.1 ≠ i₀.1 := fun h => hjne (Fin.ext h)
            omega
          let g : Fin (n - 1 + 1) → W := fun t =>
            if h1 : t.1 ≤ i₀.1 then P.f t
            else if h2 : t.1 ≤ j.1 then P.f ⟨i₀.1 + j.1 + 1 - t.1, by omega⟩
            else P.f t
          have hginj : Function.Injective g := by
            intro x y hxy
            dsimp only [g] at hxy
            split_ifs at hxy with hx1 hy1 hy2 hx2 hy1' hy2' <;>
              (have hval := congrArg Fin.val (P.inj hxy); (try dsimp only at hval); exact Fin.ext (by omega))
          refine ⟨⟨g, hginj, fun t => ?_⟩, ?_, ?_⟩
          · dsimp only [g]
            by_cases ht1 : t.1 < i₀.1
            · rw [dif_pos (by dsimp; omega), dif_pos (by dsimp; omega)]
              exact hP_other t (fun h => by rw [h] at ht1; omega)
            · by_cases ht2 : t.1 = i₀.1
              · rw [dif_pos (by dsimp; omega), dif_neg (by dsimp; omega), dif_pos (by dsimp; omega)]
                convert hju using 2 <;> (apply Fin.ext; simp; try omega)
              · by_cases ht3 : t.1 < j.1
                · rw [dif_neg (by dsimp; omega), dif_pos (by dsimp; omega),
                      dif_neg (by dsimp; omega), dif_pos (by dsimp; omega)]
                  have h' := (hP_other ⟨i₀.1 + j.1 - t.1, by omega⟩ (fun h => by
                    have := congrArg Fin.val h; dsimp at this; omega)).symm
                  convert h' using 2 <;> (apply Fin.ext; simp; try omega)
                · by_cases ht4 : t.1 = j.1
                  · rw [dif_neg (by dsimp; omega), dif_pos (by dsimp; omega),
                        dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]
                    convert hjv using 2 <;> (apply Fin.ext; simp; try omega)
                  · rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega),
                        dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]
                    exact hP_other t (fun h => by rw [h] at ht3 ht4; omega)
          · dsimp only [g]; rw [dif_pos (by simp)]; exact hPa
          · dsimp only [g]
            rw [dif_neg (by dsimp [Fin.last]; omega), dif_neg (by dsimp [Fin.last]; omega)]
            exact hPb

/-- **Moon–Moser / Ore Bipartite Hamiltonicity Theorem (0 sorry!)**. -/
theorem bipartite_hamCycle_of_ore (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) (hdisj : Disjoint X Y) {k : ℕ} (hk : 2 ≤ k)
    (hX : X.card = k) (hY : Y.card = k)
    (hore : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y →
      k + 1 ≤ (G.neighborFinset x ∩ Y).card + (G.neighborFinset y ∩ X).card) :
    ∃ (fx fy : Fin k → V),
      Function.Injective fx ∧ Function.Injective fy ∧
      (∀ i, fx i ∈ X) ∧ (∀ i, fy i ∈ Y) ∧
      (∀ i : Fin k, G.Adj (fx i) (fy i)) ∧
      (∀ i : Fin k, G.Adj (fy i) (fx ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)) := by
  classical
  haveI : NeZero k := ⟨by omega⟩
  suffices hmain : ∀ m : ℕ, ∀ (E : V → V → Prop) [DecidableRel E],
      ((X ×ˢ Y).filter (fun p => ¬ E p.1 p.2)).card = m →
      (∀ x ∈ X, ∀ y ∈ Y, ¬ E x y →
        k + 1 ≤ (Y.filter (fun y' => E x y')).card + (X.filter (fun x' => E x' y)).card) →
      ∃ (fx fy : Fin k → V),
        Function.Injective fx ∧ Function.Injective fy ∧
        (∀ i, fx i ∈ X) ∧ (∀ i, fy i ∈ Y) ∧
        (∀ i : Fin k, E (fx i) (fy i)) ∧
        (∀ i : Fin k, E (fx ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) (fy i)) by
    obtain ⟨fx, fy, hfx_inj, hfy_inj, hfx_mem, hfy_mem, h1, h2⟩ :=
      hmain _ (fun x y => G.Adj x y) rfl (fun x hx y hy hne => by
        have h1 : (Y.filter (fun y' => G.Adj x y')) = G.neighborFinset x ∩ Y := by
          ext w; simp [Finset.mem_inter, G.mem_neighborFinset, and_comm]
        have h2 : (X.filter (fun x' => G.Adj x' y)) = G.neighborFinset y ∩ X := by
          ext w; simp [Finset.mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
        rw [h1, h2]; exact hore x hx y hy hne)
    exact ⟨fx, fy, hfx_inj, hfy_inj, hfx_mem, hfy_mem, h1, fun i => (h2 i).symm⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro E _ hm hore
    by_cases hfull : ∀ x ∈ X, ∀ y ∈ Y, E x y
    · let eX : Fin k ≃ X := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hX])).symm
      let eY : Fin k ≃ Y := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hY])).symm
      refine ⟨fun i => (eX i).1, fun i => (eY i).1,
        fun i j h => eX.injective (Subtype.ext h),
        fun i j h => eY.injective (Subtype.ext h),
        fun i => (eX i).2, fun i => (eY i).2,
        fun i => hfull _ (eX i).2 _ (eY i).2,
        fun i => hfull _ (eX _).2 _ (eY i).2⟩
    · push Not at hfull
      obtain ⟨u, huX, v, hvY, hnuv⟩ := hfull
      let E' : V → V → Prop := fun x y => E x y ∨ (x = u ∧ y = v)
      have hm' : ((X ×ˢ Y).filter (fun p => ¬ E' p.1 p.2)).card < m := by
        rw [← hm]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun p hp => ?_, fun heq => ?_⟩
        · simp only [Finset.mem_filter] at hp ⊢
          exact ⟨hp.1, fun h => hp.2 (Or.inl h)⟩
        · have hmem : (u, v) ∈ (X ×ˢ Y).filter (fun p => ¬ E p.1 p.2) :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huX, hvY⟩, hnuv⟩
          rw [← heq] at hmem
          exact (Finset.mem_filter.mp hmem).2 (Or.inr ⟨rfl, rfl⟩)
      have hore' : ∀ x ∈ X, ∀ y ∈ Y, ¬ E' x y →
          k + 1 ≤ (Y.filter (fun y' => E' x y')).card + (X.filter (fun x' => E' x' y)).card := by
        intro x hx y hy hnxy
        have h1 := hore x hx y hy (fun h => hnxy (Or.inl h))
        have hle1 : (Y.filter (fun y' => E x y')).card ≤ (Y.filter (fun y' => E' x y')).card :=
          Finset.card_le_card fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, Or.inl (Finset.mem_filter.mp hw).2⟩
        have hle2 : (X.filter (fun x' => E x' y)).card ≤ (X.filter (fun x' => E' x' y)).card :=
          Finset.card_le_card fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, Or.inl (Finset.mem_filter.mp hw).2⟩
        omega
      obtain ⟨fx, fy, hfx_inj, hfy_inj, hfx_mem, hfy_mem, h1, h2⟩ := ih _ hm' E' rfl hore'
      by_cases hall : (∀ i : Fin k, E (fx i) (fy i)) ∧
          (∀ i : Fin k, E (fx ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) (fy i))
      · exact ⟨fx, fy, hfx_inj, hfy_inj, hfx_mem, hfy_mem, hall.1, hall.2⟩
      · have hpath : ∃ (gx gy : Fin k → V),
            Function.Injective gx ∧ Function.Injective gy ∧
            (∀ i, gx i ∈ X) ∧ (∀ i, gy i ∈ Y) ∧
            gx 0 = u ∧ gy ⟨k - 1, by omega⟩ = v ∧
            (∀ i : Fin k, E (gx i) (gy i)) ∧
            (∀ i : Fin (k - 1), E (gx ⟨i.1 + 1, by omega⟩) (gy ⟨i.1, by omega⟩)) := by
          by_cases h1all : ∀ i : Fin k, E (fx i) (fy i)
          · have h2ex : ∃ i : Fin k, ¬ E (fx ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) (fy i) := by
              by_contra h; push Not at h; exact hall ⟨h1all, h⟩
            obtain ⟨i₀, hi₀⟩ := h2ex
            obtain ⟨hu_eq, hv_eq⟩ := (h2 i₀).resolve_left hi₀
            let r := (i₀.1 + 1) % k
            let gx : Fin k → V := fun t => fx ⟨(r + t.1) % k, Nat.mod_lt _ (by omega)⟩
            let gy : Fin k → V := fun t => fy ⟨(r + t.1) % k, Nat.mod_lt _ (by omega)⟩
            have hshift_inj : ∀ a b : Fin k, (r + a.1) % k = (r + b.1) % k → a = b := by
              intro a b hab
              have : a.1 % k = b.1 % k := by
                have := congrArg (fun z => (z + (k - r % k)) % k) hab
                rw [Nat.mod_add_mod, Nat.mod_add_mod] at this
                have hr : r % k < k := Nat.mod_lt _ (by omega)
                have hdm : k * (r / k) + r % k = r := Nat.div_add_mod r k
                have h1' : (r + a.1 + (k - r % k)) % k = a.1 % k := by
                  rw [show r + a.1 + (k - r % k) = k * (r / k + 1) + a.1 by rw [Nat.mul_add, Nat.mul_one]; omega,
                      Nat.mul_add_mod]
                have h2' : (r + b.1 + (k - r % k)) % k = b.1 % k := by
                  rw [show r + b.1 + (k - r % k) = k * (r / k + 1) + b.1 by rw [Nat.mul_add, Nat.mul_one]; omega,
                      Nat.mul_add_mod]
                rw [h1', h2'] at this; exact this
              rw [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at this
              exact Fin.ext this
            have hgy_last : (r + (k - 1)) % k = i₀.1 := by
              dsimp [r]
              rw [Nat.mod_add_mod, show i₀.1 + 1 + (k - 1) = k + i₀.1 by omega,
                  Nat.add_mod_left, Nat.mod_eq_of_lt i₀.2]
            refine ⟨gx, gy,
              fun a b h => hshift_inj a b (congrArg Fin.val (hfx_inj h)),
              fun a b h => hshift_inj a b (congrArg Fin.val (hfy_inj h)),
              fun t => hfx_mem _, fun t => hfy_mem _,
              ?_, ?_, fun t => h1all _, fun t => ?_⟩
            · dsimp [gx]; convert hu_eq using 2; exact Fin.ext (by simp [r])
            · dsimp [gy]; convert hv_eq using 2; exact Fin.ext hgy_last
            · dsimp [gx, gy]
              set idx : Fin k := ⟨(r + t.1) % k, Nat.mod_lt _ (by omega)⟩
              have hne_i₀ : idx ≠ i₀ := by
                intro heq
                have hval : (r + t.1) % k = (r + (k - 1)) % k := (congrArg Fin.val heq).trans hgy_last.symm
                have := hshift_inj ⟨t.1, by omega⟩ ⟨k - 1, by omega⟩ hval
                have := congrArg Fin.val this; dsimp at this; omega
              have hstep : ((r + (t.1 + 1)) % k) = (idx.1 + 1) % k := by
                change (r + (t.1 + 1)) % k = ((r + t.1) % k + 1) % k
                rw [Nat.mod_add_mod (r + t.1) k 1, Nat.add_assoc]
              rcases h2 idx with hE | ⟨hx, hy⟩
              · convert hE using 2; exact Fin.ext hstep
              · exact False.elim (hne_i₀ (hfy_inj (hy.trans hv_eq.symm)))
          · push Not at h1all
            obtain ⟨i₀, hi₀⟩ := h1all
            obtain ⟨hu_eq, hv_eq⟩ := (h1 i₀).resolve_left hi₀
            let gx : Fin k → V := fun t => fx ⟨(i₀.1 + k - t.1) % k, Nat.mod_lt _ (by omega)⟩
            let gy : Fin k → V := fun t => fy ⟨(i₀.1 + 2 * k - 1 - t.1) % k, Nat.mod_lt _ (by omega)⟩
            have hrev_inj : ∀ c : ℕ, ∀ a b : Fin k, a.1 ≤ c → b.1 ≤ c →
                (c - a.1) % k = (c - b.1) % k → a = b := by
              intro c a b ha hb hmod
              have h1' : (c - a.1 + a.1 + b.1) % k = (c + b.1) % k := by congr 1; omega
              have h2' : (c - b.1 + a.1 + b.1) % k = (c + a.1) % k := by congr 1; omega
              have h3' : (c + b.1) % k = (c + a.1) % k := by
                rw [← h1', ← h2', Nat.add_mod (c - a.1 + a.1), Nat.add_mod (c - a.1), hmod,
                    ← Nat.add_mod (c - b.1), ← Nat.add_mod (c - b.1 + a.1)]
              have := congrArg (fun z => (z + (k - c % k)) % k) h3'
              rw [Nat.mod_add_mod, Nat.mod_add_mod] at this
              have hc : c % k < k := Nat.mod_lt _ (by omega)
              have hdm : k * (c / k) + c % k = c := Nat.div_add_mod c k
              have ha' : (c + a.1 + (k - c % k)) % k = a.1 := by
                rw [show c + a.1 + (k - c % k) = k * (c / k + 1) + a.1 by rw [Nat.mul_add, Nat.mul_one]; omega,
                    Nat.mul_add_mod, Nat.mod_eq_of_lt a.2]
              have hb' : (c + b.1 + (k - c % k)) % k = b.1 := by
                rw [show c + b.1 + (k - c % k) = k * (c / k + 1) + b.1 by rw [Nat.mul_add, Nat.mul_one]; omega,
                    Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
              rw [ha', hb'] at this; exact Fin.ext this.symm
            refine ⟨gx, gy,
              fun a b h => hrev_inj (i₀.1 + k) a b (by omega) (by omega) (congrArg Fin.val (hfx_inj h)),
              fun a b h => hrev_inj (i₀.1 + 2 * k - 1) a b (by omega) (by omega) (congrArg Fin.val (hfy_inj h)),
              fun t => hfx_mem _, fun t => hfy_mem _, ?_, ?_, fun t => ?_, fun t => ?_⟩
            · dsimp [gx]; convert hu_eq using 2; exact Fin.ext (by simp [Nat.mod_eq_of_lt i₀.2])
            · dsimp [gy]; convert hv_eq using 2
              exact Fin.ext (by
                dsimp only
                have : i₀.1 + 2 * k - 1 - (k - 1) = i₀.1 + k := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2])
            · dsimp [gx, gy]
              set j : Fin k := ⟨(i₀.1 + 2 * k - 1 - t.1) % k, Nat.mod_lt _ (by omega)⟩
              have hstep : (i₀.1 + k - t.1) % k = (j.1 + 1) % k := by
                dsimp [j]; rw [Nat.mod_add_mod]
                have : i₀.1 + 2 * k - 1 - t.1 + 1 = (i₀.1 + k - t.1) + k := by omega
                rw [this, Nat.add_mod_right]
              rcases h2 j with hE | ⟨hx, hy⟩
              · convert hE using 2; exact Fin.ext hstep
              · have hji : j = i₀ := hfy_inj (hy.trans hv_eq.symm)
                have hji1 : (j.1 + 1) % k = i₀.1 := congrArg Fin.val (hfx_inj (hx.trans hu_eq.symm))
                rw [hji] at hji1
                by_cases hlt : i₀.1 + 1 < k
                · rw [Nat.mod_eq_of_lt hlt] at hji1; omega
                · have heq : i₀.1 + 1 = k := by omega
                  rw [heq, Nat.mod_self] at hji1; omega
            · dsimp [gx, gy]
              set j : Fin k := ⟨(i₀.1 + 2 * k - 1 - t.1) % k, Nat.mod_lt _ (by omega)⟩
              have hsame : (i₀.1 + k - (t.1 + 1)) % k = j.1 := by
                dsimp [j]
                have : i₀.1 + 2 * k - 1 - t.1 = (i₀.1 + k - (t.1 + 1)) + k := by omega
                rw [this, Nat.add_mod_right]
              have hne_i₀ : j ≠ i₀ := by
                intro heq
                have hlast : (i₀.1 + 2 * k - 1 - (k - 1)) % k = i₀.1 := by
                  have : i₀.1 + 2 * k - 1 - (k - 1) = i₀.1 + k := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]
                have := hrev_inj (i₀.1 + 2 * k - 1) ⟨t.1, by omega⟩ ⟨k - 1, by omega⟩
                  (by omega) (by omega) ((congrArg Fin.val heq).trans hlast.symm)
                have := congrArg Fin.val this; dsimp at this; omega
              rcases h1 j with hE | ⟨hx, hy⟩
              · convert hE using 2; exact Fin.ext hsame
              · exact False.elim (hne_i₀ (hfy_inj (hy.trans hv_eq.symm)))
        obtain ⟨gx, gy, hgx_inj, hgy_inj, hgx_mem, hgy_mem, hgu, hgv, hE1, hE2⟩ := hpath
        let Su : Finset (Fin k) := Finset.univ.filter (fun j => E u (gy j))
        let Sv : Finset (Fin k) := Finset.univ.filter (fun j => E (gx j) v)
        have hgy_img : Finset.univ.image gy = Y := Finset.eq_of_subset_of_card_le
          (Finset.image_subset_iff.mpr fun j _ => hgy_mem j)
          (by rw [Finset.card_image_of_injective _ hgy_inj, Finset.card_univ, Fintype.card_fin, hY])
        have hgx_img : Finset.univ.image gx = X := Finset.eq_of_subset_of_card_le
          (Finset.image_subset_iff.mpr fun j _ => hgx_mem j)
          (by rw [Finset.card_image_of_injective _ hgx_inj, Finset.card_univ, Fintype.card_fin, hX])
        have hSu_card : Su.card = (Y.filter (fun y' => E u y')).card := by
          rw [← hgy_img, Finset.filter_image]
          exact (Finset.card_image_of_injective _ hgy_inj).symm
        have hSv_card : Sv.card = (X.filter (fun x' => E x' v)).card := by
          rw [← hgx_img, Finset.filter_image]
          exact (Finset.card_image_of_injective _ hgx_inj).symm
        have hsum_gt : k + 1 ≤ Su.card + Sv.card := by
          rw [hSu_card, hSv_card]; exact hore u huX v hvY hnuv
        have hinter_ne : (Su ∩ Sv).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hdisj' := Finset.disjoint_iff_inter_eq_empty.mpr hempty
          have hle := Finset.card_le_univ (Su ∪ Sv)
          rw [Finset.card_union_of_disjoint hdisj', Fintype.card_fin] at hle
          omega
        obtain ⟨j, hj⟩ := hinter_ne
        have hju : E u (gy j) := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2
        have hjv : E (gx j) v := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2
        have hj0 : 0 < j.1 := by
          by_contra h0
          have hj_eq : j = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
          rw [hj_eq, hgu] at hjv; exact hnuv hjv
        let hx : Fin k → V := fun t =>
          if h1 : t.1 ≤ j.1 then gx t
          else gx ⟨j.1 + k - t.1, by omega⟩
        let hy : Fin k → V := fun t =>
          if h1 : t.1 < j.1 then gy t
          else gy ⟨j.1 + k - 1 - t.1, by omega⟩
        have hhx_inj : Function.Injective hx := by
          intro a b hab
          dsimp only [hx] at hab
          split_ifs at hab with ha hb hb <;>
            (have hval := congrArg Fin.val (hgx_inj hab); (try dsimp only at hval); exact Fin.ext (by omega))
        have hhy_inj : Function.Injective hy := by
          intro a b hab
          dsimp only [hy] at hab
          split_ifs at hab with ha hb hb <;>
            (have hval := congrArg Fin.val (hgy_inj hab); (try dsimp only at hval); exact Fin.ext (by omega))
        refine ⟨hx, hy, hhx_inj, hhy_inj,
          fun t => by dsimp only [hx]; split_ifs <;> exact hgx_mem _,
          fun t => by dsimp only [hy]; split_ifs <;> exact hgy_mem _,
          fun t => ?_, fun t => ?_⟩
        · dsimp only [hx, hy]
          by_cases ht1 : t.1 < j.1
          · rw [dif_pos (by omega), dif_pos ht1]; exact hE1 t
          · by_cases ht2 : t.1 = j.1
            · rw [dif_pos (by omega), dif_neg ht1]
              have hgv' : gy ⟨j.1 + k - 1 - t.1, by omega⟩ = v := by
                convert hgv using 2; exact Fin.ext (by dsimp only; omega)
              rw [hgv']; convert hjv using 2; exact Fin.ext ht2
            · rw [dif_neg (by omega), dif_neg ht1]
              have h' := hE2 ⟨j.1 + k - 1 - t.1, by omega⟩
              convert h' using 2; apply Fin.ext; simp; try omega
        · dsimp only [hx, hy]
          by_cases ht1 : t.1 + 1 < j.1
          · have hmod : (t.1 + 1) % k = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
            rw [dif_pos (by rw [hmod]; omega), dif_pos (by omega)]
            have h' := hE2 ⟨t.1, by omega⟩
            convert h' using 2; apply Fin.ext; simp; try omega
          · by_cases ht2 : t.1 + 1 = j.1
            · have hmod : (t.1 + 1) % k = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
              rw [dif_pos (by rw [hmod]; omega), dif_pos (by omega)]
              have h' := hE2 ⟨t.1, by omega⟩
              convert h' using 2; apply Fin.ext; simp; try omega
            · by_cases ht3 : t.1 + 1 < k
              · have hmod : (t.1 + 1) % k = t.1 + 1 := Nat.mod_eq_of_lt ht3
                rw [dif_neg (by rw [hmod]; omega), dif_neg (by omega)]
                have h' := hE1 ⟨j.1 + k - 1 - t.1, by omega⟩
                convert h' using 2; apply Fin.ext; simp; try omega
              · have htk : t.1 = k - 1 := by omega
                have hmod : (t.1 + 1) % k = 0 := by rw [show t.1 + 1 = k by omega, Nat.mod_self]
                rw [dif_pos (by rw [hmod]; omega), dif_neg (by omega)]
                have hgu' : gx ⟨(t.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ = u := by
                  convert hgu using 2; exact Fin.ext hmod
                rw [hgu']; convert hju using 2; exact Fin.ext (by dsimp only; omega)

end WOWII190
