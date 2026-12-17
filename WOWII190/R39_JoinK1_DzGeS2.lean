import WOWII190.R39_Seed_Helpers
import WOWII190.HoaLemma9Case2
import WOWII190.R38_DelZ_Window_S

/-!
# `R39_JoinK1_DzGeS2.lean` — `JoinK1 G` Closure for `d_z ≥ s - 2` at `Δ = s - 1` (0 sorry)

Provides:
1. `joinK1_isOneTough_of_delZ`: `G.Connected → IsOneTough (G - z) → IsOneTough (JoinK1 G)`.
2. `delZ_hoa_branchI_z_in_W`: closes `z ∈ W, W.card = 5, S_W.card = s + 2` for `s ∈ {9, 10}`, `d_z ≥ 8`.
3. `delZ_joinK1_dz_eq_s_sub1`: closes `Δ = s - 1` for `s ∈ {9, 10}` when `G.degree z = s - 1`.
4. `delZ_joinK1_s10_dz8`: closes `s = 10, Δ = 9, G.degree z = 8` (`n = 29`).
-/

namespace WOWII190

open SimpleGraph Finset Classical

section Helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `G` is connected and `G - z` is 1-tough (with `n ≥ 4`), then `JoinK1 G` is 1-tough. -/
theorem joinK1_isOneTough_of_delZ [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hn4 : 4 ≤ Fintype.card V)
    (htough : IsOneTough (G.induce {v : V | v ≠ z})) :
    IsOneTough (JoinK1 G) := by
  classical
  let G' := G.induce {v : V | v ≠ z}
  have hcardV' : 3 ≤ Fintype.card ({v : V | v ≠ z} : Set V) := by
    rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]; omega
  have hConn' : G'.Connected := connected_of_oneTough G' htough hcardV'
  intro S hSne f hsurj
  by_cases hnone : (none : Option V) ∈ S
  · let S_V : Finset V := S.filterMap id (fun a b h => by cases a <;> cases b <;> simp_all)
    have hS_V_iff : ∀ v : V, v ∈ S_V ↔ (some v : Option V) ∈ S := fun v => by
      simp [S_V]
    have hS_card : S.card = S_V.card + 1 := by
      have hsub : S = insert (none : Option V) (S_V.image some) := by
        ext x; cases x with
        | none => simp [hnone]
        | some v => simp [hS_V_iff]
      have hnot : (none : Option V) ∉ S_V.image some := by simp
      rw [hsub, Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj h)]
    have hSV_le : S_V.card ≤ Fintype.card V := Finset.card_le_univ _
    by_cases hSV_ne : S_V.Nonempty
    · let S' : Finset ({v : V | v ≠ z} : Set V) :=
        Finset.univ.filter (fun v : ({v : V | v ≠ z} : Set V) => v.1 ∈ S_V)
      have hS'_iff : ∀ v : ({v : V | v ≠ z} : Set V), v ∈ S' ↔ (some v.1 : Option V) ∈ S := fun v => by
        simp [S', hS_V_iff]
      by_cases hzS : z ∈ S_V
      · have hS'_card : S'.card = S_V.card - 1 := by
          have hsub : S'.image Subtype.val = S_V.erase z := by
            ext v
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
              S']
            constructor
            · rintro ⟨u, hu, rfl⟩; exact ⟨u.2, hu⟩
            · rintro ⟨hvz, hvS⟩; exact ⟨⟨v, hvz⟩, hvS, rfl⟩
          have hle := congrArg Finset.card hsub
          rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_erase_of_mem hzS] at hle
          exact hle
        have hS'_le : S'.card ≤ Fintype.card ({v : V | v ≠ z} : Set V) := Finset.card_le_univ _
        have hSV_ge1 : 1 ≤ S_V.card := Finset.card_pos.mpr hSV_ne
        by_cases hS'_ne : S'.Nonempty
        · have hnotS_sub : ∀ v : {u : {w : V | w ≠ z} // u ∉ S'}, (some v.1.1 : Option V) ∉ S := fun v h =>
            v.2 ((hS'_iff v.1).mpr h)
          let g : {u : {w : V | w ≠ z} // u ∉ S'} → Fin (S'.card + 1) := fun v =>
            ⟨min (f ⟨some v.1.1, hnotS_sub v⟩).1 S'.card, by
              have := Nat.min_le_right (f ⟨some v.1.1, hnotS_sub v⟩).1 S'.card; omega⟩
          have hg_surj : Function.Surjective g := fun y => by
            have hy := y.2
            obtain ⟨w, hw⟩ := hsurj ⟨y.1, by omega⟩
            cases hw1 : w.1 with
            | none => exact absurd (hw1 ▸ hnone) w.2
            | some x =>
              by_cases hxz : x = z
              · exact absurd (hw1 ▸ hxz ▸ (hS_V_iff z).mp hzS) w.2
              · refine ⟨⟨⟨x, hxz⟩, fun h => w.2 (hw1 ▸ (hS'_iff _).mp h)⟩, Fin.ext ?_⟩
                dsimp only [g]
                have hweq : (⟨some x, hnotS_sub ⟨⟨x, hxz⟩, fun h => w.2 (hw1 ▸ (hS'_iff _).mp h)⟩⟩ :
                    {w : Option V // w ∉ S}) = w := Subtype.ext hw1.symm
                rw [hweq, hw]
                exact min_eq_left (by simp; omega)
          obtain ⟨u, v, huv, hne⟩ := htough S' hS'_ne g hg_surj
          refine ⟨⟨some u.1.1, hnotS_sub u⟩, ⟨some v.1.1, hnotS_sub v⟩, ?_, fun heq => hne (Fin.ext ?_)⟩
          · exact huv
          · dsimp only [g]; rw [heq]
        · rw [Finset.not_nonempty_iff_eq_empty] at hS'_ne
          have h0 : S'.card = 0 := by rw [hS'_ne, Finset.card_empty]
          have hS_V_eq : S_V = {z} := by
            have hc1 : S_V.card = 1 := by omega
            refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hzS, fun x hx => ?_⟩
            by_contra hxz
            have hmem : (⟨x, hxz⟩ : {w : V | w ≠ z}) ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
            rw [hS'_ne] at hmem; exact Finset.notMem_empty _ hmem
          have hS2 : S.card = 2 := by rw [hS_card, hS_V_eq, Finset.card_singleton]
          obtain ⟨w0, hw0⟩ := hsurj ⟨0, by omega⟩
          obtain ⟨w1, hw1⟩ := hsurj ⟨1, by omega⟩
          have hw0' : ∃ u0 : {w : V | w ≠ z}, w0.1 = some u0.1 := by
            cases h : w0.1 with
            | none => exact absurd (h ▸ hnone) w0.2
            | some x =>
              have hxz : x ≠ z := fun hx => w0.2 (h ▸ hx ▸ (hS_V_iff z).mp hzS)
              exact ⟨⟨x, hxz⟩, rfl⟩
          have hw1' : ∃ u1 : {w : V | w ≠ z}, w1.1 = some u1.1 := by
            cases h : w1.1 with
            | none => exact absurd (h ▸ hnone) w1.2
            | some x =>
              have hxz : x ≠ z := fun hx => w1.2 (h ▸ hx ▸ (hS_V_iff z).mp hzS)
              exact ⟨⟨x, hxz⟩, rfl⟩
          obtain ⟨u0, hu0⟩ := hw0'
          obtain ⟨u1, hu1⟩ := hw1'
          obtain ⟨p⟩ := hConn' u0 u1
          have hf_const : ∀ {a b : {w : V | w ≠ z}} (q : G'.Walk a b),
              ∀ (ha : (some a.1 : Option V) ∉ S) (hb : (some b.1 : Option V) ∉ S),
              (∃ u v : {w : Option V // w ∉ S}, (JoinK1 G).Adj u.1 v.1 ∧ f u ≠ f v) ∨
              f ⟨some a.1, ha⟩ = f ⟨some b.1, hb⟩ := by
            intro a b q ha hb
            induction q with
            | nil => exact Or.inr rfl
            | @cons x y c hxy rest ih =>
              have hy : (some y.1 : Option V) ∉ S := fun hyS =>
                y.2 (Finset.mem_singleton.mp (hS_V_eq ▸ (hS_V_iff y.1).mpr hyS))
              by_cases heq : f ⟨some x.1, ha⟩ = f ⟨some y.1, hy⟩
              · rcases ih hy hb with hex | hrest
                · exact Or.inl hex
                · exact Or.inr (heq.trans hrest)
              · exact Or.inl ⟨⟨some x.1, ha⟩, ⟨some y.1, hy⟩, hxy, heq⟩
          rcases hf_const p (hu0 ▸ w0.2) (hu1 ▸ w1.2) with hex | heq
          · exact hex
          · exfalso
            have hw0_eq : (⟨some u0.1, hu0 ▸ w0.2⟩ : {w : Option V // w ∉ S}) = w0 := Subtype.ext hu0.symm
            have hw1_eq : (⟨some u1.1, hu1 ▸ w1.2⟩ : {w : Option V // w ∉ S}) = w1 := Subtype.ext hu1.symm
            rw [hw0_eq, hw1_eq, hw0, hw1] at heq
            have h01 := congrArg Fin.val heq; simp at h01
      · -- `z ∉ S_V`, `S_V.Nonempty`
        have hS'_card : S'.card = S_V.card := by
          have hsub : S'.image Subtype.val = S_V := by
            ext v
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S']
            constructor
            · rintro ⟨u, hu, rfl⟩; exact hu
            · intro hvS
              have hvz : v ≠ z := fun h => hzS (h ▸ hvS)
              exact ⟨⟨v, hvz⟩, hvS, rfl⟩
          have hle := congrArg Finset.card hsub
          rwa [Finset.card_image_of_injective _ Subtype.val_injective] at hle
        have hS'_ne : S'.Nonempty := by
          obtain ⟨v, hv⟩ := hSV_ne
          have hvz : v ≠ z := fun h => hzS (h ▸ hv)
          exact ⟨⟨v, hvz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
        have hz_not_S : (some z : Option V) ∉ S := fun h => hzS ((hS_V_iff z).mpr h)
        let cz := f ⟨some z, hz_not_S⟩
        let σ := Equiv.swap cz (Fin.last S.card)
        let f' : {w : Option V // w ∉ S} → Fin (S.card + 1) := fun w => σ (f w)
        have hfz : f' ⟨some z, hz_not_S⟩ = Fin.last S.card := by
          dsimp only [f', σ]; exact Equiv.swap_apply_left _ _
        have hnotS_sub : ∀ v : {u : {w : V | w ≠ z} // u ∉ S'}, (some v.1.1 : Option V) ∉ S := fun v h =>
          v.2 ((hS'_iff v.1).mpr h)
        let g : {u : {w : V | w ≠ z} // u ∉ S'} → Fin (S'.card + 1) := fun v =>
          ⟨min (f' ⟨some v.1.1, hnotS_sub v⟩).1 S'.card, by
            have := Nat.min_le_right (f' ⟨some v.1.1, hnotS_sub v⟩).1 S'.card; omega⟩
        have hg_surj : Function.Surjective g := fun y => by
          have hy := y.2
          let ty : Fin (S.card + 1) := ⟨y.1, by omega⟩
          obtain ⟨w, hw⟩ := hsurj (σ.symm ty)
          have hfw' : f' w = ty := by dsimp only [f']; rw [hw, Equiv.apply_symm_apply]
          have hw_ne_z : w.1 ≠ some z := fun h => by
            have hweq : w = ⟨some z, hz_not_S⟩ := Subtype.ext h
            rw [hweq, hfz] at hfw'
            have hv := congrArg Fin.val hfw'
            simp only [Fin.val_last, ty] at hv; omega
          cases hw1 : w.1 with
          | none => exact absurd (hw1 ▸ hnone) w.2
          | some x =>
            have hxz : x ≠ z := fun h => hw_ne_z (hw1.trans (congrArg some h))
            refine ⟨⟨⟨x, hxz⟩, fun h => w.2 (hw1 ▸ (hS'_iff _).mp h)⟩, Fin.ext ?_⟩
            dsimp only [g]
            have hweq : (⟨some x, hnotS_sub ⟨⟨x, hxz⟩, fun h => w.2 (hw1 ▸ (hS'_iff _).mp h)⟩⟩ :
                {w : Option V // w ∉ S}) = w := Subtype.ext hw1.symm
            rw [hweq, hfw']
            exact min_eq_left (by dsimp [ty]; omega)
        obtain ⟨u, v, huv, hne⟩ := htough S' hS'_ne g hg_surj
        refine ⟨⟨some u.1.1, hnotS_sub u⟩, ⟨some v.1.1, hnotS_sub v⟩, huv, fun heq => hne (Fin.ext ?_)⟩
        dsimp only [g, f']; rw [heq]
    · -- `S_V = ∅`, `S = {none}`
      rw [Finset.not_nonempty_iff_eq_empty] at hSV_ne
      have hS1 : S.card = 1 := by rw [hS_card, hSV_ne, Finset.card_empty]
      obtain ⟨w0, hw0⟩ := hsurj ⟨0, by omega⟩
      obtain ⟨w1, hw1⟩ := hsurj ⟨1, by omega⟩
      have hw0' : ∃ u0 : V, w0.1 = some u0 := by
        cases h : w0.1 with
        | none => exact absurd (h ▸ hnone) w0.2
        | some x => exact ⟨x, rfl⟩
      have hw1' : ∃ u1 : V, w1.1 = some u1 := by
        cases h : w1.1 with
        | none => exact absurd (h ▸ hnone) w1.2
        | some x => exact ⟨x, rfl⟩
      obtain ⟨u0, hu0⟩ := hw0'
      obtain ⟨u1, hu1⟩ := hw1'
      obtain ⟨p⟩ := hConn u0 u1
      have hnotS_V : ∀ x : V, (some x : Option V) ∉ S := fun x hx => by
        have := (hS_V_iff x).mpr hx; rw [hSV_ne] at this; simp at this
      have hf_const : ∀ {a b : V} (q : G.Walk a b),
          (∃ u v : {w : Option V // w ∉ S}, (JoinK1 G).Adj u.1 v.1 ∧ f u ≠ f v) ∨
          f ⟨some a, hnotS_V a⟩ = f ⟨some b, hnotS_V b⟩ := by
        intro a b q
        induction q with
        | nil => exact Or.inr rfl
        | @cons x y c hxy rest ih =>
          by_cases heq : f ⟨some x, hnotS_V x⟩ = f ⟨some y, hnotS_V y⟩
          · rcases ih with hex | hrest
            · exact Or.inl hex
            · exact Or.inr (heq.trans hrest)
          · exact Or.inl ⟨⟨some x, hnotS_V x⟩, ⟨some y, hnotS_V y⟩, hxy, heq⟩
      rcases hf_const p with hex | heq
      · exact hex
      · exfalso
        have hw0_eq : (⟨some u0, hnotS_V u0⟩ : {w : Option V // w ∉ S}) = w0 := Subtype.ext hu0.symm
        have hw1_eq : (⟨some u1, hnotS_V u1⟩ : {w : Option V // w ∉ S}) = w1 := Subtype.ext hu1.symm
        rw [hw0_eq, hw1_eq, hw0, hw1] at heq
        have h01 := congrArg Fin.val heq; simp at h01
  · have hScard1 : 1 ≤ S.card := Finset.card_pos.mpr hSne
    obtain ⟨w1, hw1⟩ := hsurj ⟨0, by omega⟩
    obtain ⟨w2, hw2⟩ := hsurj ⟨1, by omega⟩
    have hneq_none : ∀ w : {w : Option V // w ∉ S}, w.1 ≠ none →
        (JoinK1 G).Adj (none : Option V) w.1 := fun w hw => by
      cases h : w.1 with
      | none => exact absurd h hw
      | some x => simp [JoinK1]
    by_cases h1 : w1.1 = none <;> by_cases h2 : w2.1 = none
    · exfalso
      have : w1 = w2 := Subtype.ext (h1.trans h2.symm)
      rw [this, hw2] at hw1
      have h01 := congrArg Fin.val hw1; simp at h01
    · exact ⟨⟨none, hnone⟩, w2, hneq_none w2 h2, fun heq => by
        have h1' : w1 = ⟨none, hnone⟩ := Subtype.ext h1
        rw [← h1', hw1, hw2] at heq
        have h01 := congrArg Fin.val heq; simp at h01⟩
    · exact ⟨w1, ⟨none, hnone⟩, (hneq_none w1 h1).symm, fun heq => by
        have h2' : w2 = ⟨none, hnone⟩ := Subtype.ext h2
        rw [← h2', hw1, hw2] at heq
        have h01 := congrArg Fin.val heq; simp at h01⟩
    · have hw1_ne : f ⟨none, hnone⟩ ≠ f w1 ∨ f ⟨none, hnone⟩ ≠ f w2 := by
        by_contra hno; push Not at hno
        have : f w1 = f w2 := hno.1.symm.trans hno.2
        rw [hw1, hw2] at this
        have h01 := congrArg Fin.val this; simp at h01
      rcases hw1_ne with h | h
      · exact ⟨⟨none, hnone⟩, w1, hneq_none w1 h1, h⟩
      · exact ⟨⟨none, hnone⟩, w2, hneq_none w2 h2, h⟩

end Helpers

section ZInW

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Branch I absorption when `z ∈ W`**, `W.card = 5`, `S_W.card = s + 2` (`s ∈ {9, 10}`, `d_z ≥ 8`). -/
theorem delZ_hoa_branchI_z_in_W (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ} (hs910 : s = 9 ∨ s = 10)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : 8 ≤ G.degree z)
    (hn : Fintype.card V = 3 * s - 1)
    (hLs : Ls G < 2 * (s : ℝ))
    (W S_W : Finset V) (hWdisj : Disjoint W S_W) (hzW : z ∈ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, G.neighborFinset w ⊆ S_W)
    (hW5 : W.card = 5) (hSW_eq : S_W.card = s + 2) :
    False := by
  classical
  have hW'_pos : 0 < (W.erase z).card := by rw [Finset.card_erase_of_mem hzW, hW5]; omega
  obtain ⟨b₁, hb₁_er⟩ := Finset.card_pos.mp hW'_pos
  have hb₁_ne_z : b₁ ≠ z := (Finset.mem_erase.mp hb₁_er).1
  have hb₁W : b₁ ∈ W := (Finset.mem_erase.mp hb₁_er).2
  let Nb1 := G.neighborFinset b₁
  let M := S_W \ Nb1
  let T := Finset.univ \ (W ∪ S_W)
  have hNb1_sub : Nb1 ⊆ S_W := hW_nbr b₁ hb₁W
  have hNb1_card : s ≤ Nb1.card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest b₁ hb₁_ne_z
  have hNb_le : Nb1.card ≤ S_W.card := Finset.card_le_card hNb1_sub
  have hM_card : M.card = S_W.card - Nb1.card := by
    dsimp only [M]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNb1_sub]
  have hM_le2 : M.card ≤ 2 := by omega
  have hWSW_card : (W ∪ S_W).card = s + 7 := by
    rw [Finset.card_union_of_disjoint hWdisj, hW5, hSW_eq]; omega
  have hT_card : T.card = 2 * s - 8 := by
    dsimp only [T]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, hWSW_card]; omega
  have hz_not_T : z ∉ T := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hzW)
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := fun x hxT w hwW hxw =>
    (Finset.mem_sdiff.mp hxT).2 (Finset.mem_union_right _
      (hW_nbr w hwW ((G.mem_neighborFinset w x).mpr hxw.symm)))
  have hTM_disj : Disjoint T M := Finset.disjoint_left.mpr fun x hxT hxM =>
    (Finset.mem_sdiff.mp hxT).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hxM).1)
  have hTM_card : (T ∪ M).card = 3 * s - 6 - Nb1.card := by
    rw [Finset.card_union_of_disjoint hTM_disj]; omega
  have hW_hit_3 : ∀ U : Finset V, U ⊆ S_W → 3 ≤ U.card → ∀ w ∈ W, w ≠ z → ∃ u ∈ U, G.Adj u w :=
    fun U hUsub hU3 w hwW hwz => by
      by_contra hno; push Not at hno
      have hsub : G.neighborFinset w ⊆ S_W \ U := fun u hu =>
        Finset.mem_sdiff.mpr ⟨hW_nbr w hwW hu, fun huU => hno u huU ((G.mem_neighborFinset w u).mp hu).symm⟩
      have hle := Finset.card_le_card hsub; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUsub] at hle
      have hdw := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdw
      omega
  have hz_miss_Nb1 : (Nb1 \ G.neighborFinset z).card ≤ s - 6 := by
    have hsub : G.neighborFinset z ⊆ S_W := hW_nbr z hzW
    have hsub2 : Nb1 \ G.neighborFinset z ⊆ S_W \ G.neighborFinset z := fun y hy =>
      Finset.mem_sdiff.mpr ⟨hNb1_sub (Finset.mem_sdiff.mp hy).1, (Finset.mem_sdiff.mp hy).2⟩
    have hle := Finset.card_le_card hsub2
    have hsw : (S_W \ G.neighborFinset z).card = S_W.card - (G.neighborFinset z).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    rw [G.card_neighborFinset_eq_degree] at hsw
    omega
  by_cases hall : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ s - 3
  · let Pu := Nb1.powersetCard 4
    let wt : ℕ := if s = 9 then 2 else 3
    let score (U : Finset V) : ℕ :=
      (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card + (if ∀ w ∈ U, ¬ G.Adj w z then wt else 0)
    have hsum_T : ∑ U ∈ Pu, (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card ≤
        T.card * Nat.choose (s - 3) 4 := by
      have h1 : ∀ U ∈ Pu, (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card =
          ∑ x ∈ T, if U ⊆ Nb1 \ G.neighborFinset x then 1 else 0 := fun U hU => by
        have hUsub := (Finset.mem_powersetCard.mp hU).1
        rw [Finset.card_filter]; refine Finset.sum_congr rfl fun x _ => ?_
        have hiff : (∀ w ∈ U, ¬ G.Adj w x) ↔ U ⊆ Nb1 \ G.neighborFinset x :=
          ⟨fun h w hw => Finset.mem_sdiff.mpr ⟨hUsub hw, fun hwx => h w hw ((G.mem_neighborFinset x w).mp hwx).symm⟩,
           fun h w hw hwx => (Finset.mem_sdiff.mp (h hw)).2 ((G.mem_neighborFinset x w).mpr hwx.symm)⟩
        simp [hiff]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      calc ∑ x ∈ T, ∑ U ∈ Pu, (if U ⊆ Nb1 \ G.neighborFinset x then 1 else 0)
          = ∑ x ∈ T, ((Nb1 \ G.neighborFinset x).powersetCard 4).card := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have h2 : (Nb1 \ G.neighborFinset x).powersetCard 4 =
                Pu.filter (fun U => U ⊆ Nb1 \ G.neighborFinset x) := by
              ext U; simp only [Pu, Finset.mem_powersetCard, Finset.mem_filter]
              exact ⟨fun ⟨hs, hc⟩ => ⟨⟨hs.trans Finset.sdiff_subset, hc⟩, hs⟩, fun ⟨⟨_, hc⟩, hs⟩ => ⟨hs, hc⟩⟩
            rw [h2, Finset.card_filter]
        _ = ∑ x ∈ T, Nat.choose (Nb1 \ G.neighborFinset x).card 4 :=
            Finset.sum_congr rfl fun x _ => Finset.card_powersetCard 4 _
        _ ≤ ∑ _x ∈ T, Nat.choose (s - 3) 4 :=
            Finset.sum_le_sum fun x hx => Nat.choose_le_choose 4 (hall x hx)
        _ = T.card * Nat.choose (s - 3) 4 := by simp
    have hsum_z : ∑ U ∈ Pu, (if ∀ w ∈ U, ¬ G.Adj w z then wt else 0) ≤
        wt * Nat.choose (s - 6) 4 := by
      have h1 : ∀ U ∈ Pu, (if ∀ w ∈ U, ¬ G.Adj w z then wt else 0) =
          if U ⊆ Nb1 \ G.neighborFinset z then wt else 0 := fun U hU => by
        have hUsub := (Finset.mem_powersetCard.mp hU).1
        have hiff : (∀ w ∈ U, ¬ G.Adj w z) ↔ U ⊆ Nb1 \ G.neighborFinset z :=
          ⟨fun h w hw => Finset.mem_sdiff.mpr ⟨hUsub hw, fun hwx => h w hw ((G.mem_neighborFinset z w).mp hwx).symm⟩,
           fun h w hw hwx => (Finset.mem_sdiff.mp (h hw)).2 ((G.mem_neighborFinset z w).mpr hwx.symm)⟩
        simp [hiff]
      rw [Finset.sum_congr rfl h1]
      have h2 : (Nb1 \ G.neighborFinset z).powersetCard 4 =
          Pu.filter (fun U => U ⊆ Nb1 \ G.neighborFinset z) := by
        ext U; simp only [Pu, Finset.mem_powersetCard, Finset.mem_filter]
        exact ⟨fun ⟨hs, hc⟩ => ⟨⟨hs.trans Finset.sdiff_subset, hc⟩, hs⟩, fun ⟨⟨_, hc⟩, hs⟩ => ⟨hs, hc⟩⟩
      calc ∑ U ∈ Pu, (if U ⊆ Nb1 \ G.neighborFinset z then wt else 0)
          = wt * (Pu.filter (fun U => U ⊆ Nb1 \ G.neighborFinset z)).card := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
        _ = wt * ((Nb1 \ G.neighborFinset z).powersetCard 4).card := by rw [← h2]
        _ = wt * Nat.choose (Nb1 \ G.neighborFinset z).card 4 := by rw [Finset.card_powersetCard]
        _ ≤ wt * Nat.choose (s - 6) 4 := Nat.mul_le_mul_left wt (Nat.choose_le_choose 4 hz_miss_Nb1)
    have hsum_lt : ∑ U ∈ Pu, score U < wt * Pu.card := by
      have hsplit : ∑ U ∈ Pu, score U =
          (∑ U ∈ Pu, (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card) +
          ∑ U ∈ Pu, (if ∀ w ∈ U, ¬ G.Adj w z then wt else 0) := Finset.sum_add_distrib
      rw [hsplit, Finset.card_powersetCard]
      have hch : Nat.choose s 4 ≤ Nat.choose Nb1.card 4 :=
        Nat.choose_le_choose 4 hNb1_card
      rcases hs910 with rfl | rfl
      · have hc64 : Nat.choose (9 - 3) 4 = 15 := by decide
        have hc34 : Nat.choose (9 - 6) 4 = 0 := by decide
        have hc94 : Nat.choose 9 4 = 126 := by decide
        have hwt : wt = 2 := by simp [wt]
        have h9 : T.card = 10 := by omega
        rw [h9, hc64] at hsum_T
        rw [hwt, hc34] at hsum_z
        rw [hwt]
        rw [hc94] at hch
        have hmul := Nat.mul_le_mul_left 2 hch
        omega
      · have hc74 : Nat.choose (10 - 3) 4 = 35 := by decide
        have hc44 : Nat.choose (10 - 6) 4 = 1 := by decide
        have hc104 : Nat.choose 10 4 = 210 := by decide
        have hwt : wt = 3 := by simp [wt]
        have h10 : T.card = 12 := by omega
        rw [h10, hc74] at hsum_T
        rw [hwt, hc44] at hsum_z
        rw [hwt]
        rw [hc104] at hch
        have hmul := Nat.mul_le_mul_left 3 hch
        omega
    obtain ⟨U, hUPu, hU_lt⟩ : ∃ U ∈ Pu, score U < wt := by
      by_contra hno; push Not at hno
      have hge : wt * Pu.card ≤ ∑ U ∈ Pu, score U := by
        calc wt * Pu.card = ∑ _U ∈ Pu, wt := by simp [mul_comm]
          _ ≤ ∑ U ∈ Pu, score U := Finset.sum_le_sum hno
      omega
    obtain ⟨hUsub, hUc⟩ := Finset.mem_powersetCard.mp hUPu
    have hz_hit : ∃ u ∈ U, G.Adj u z := by
      by_contra hno; push Not at hno
      have hge : wt ≤ score U := by dsimp only [score]; rw [if_pos hno]; omega
      omega
    have hRT_le : (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card ≤ wt - 1 := by
      dsimp only [score] at hU_lt; omega
    let D := insert b₁ U
    have hD_card : D.card ≤ 5 := by dsimp only [D]; have := Finset.card_insert_le b₁ U; omega
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw)
    let RT := T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)
    let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
    have hR_sub : R ⊆ M ∪ RT := fun v hv => by
      have hvno := (Finset.mem_filter.mp hv).2
      by_cases hvW : v ∈ W
      · by_cases hvz : v = z
        · obtain ⟨u, huU, huz⟩ := hz_hit
          exact absurd (hvz ▸ huz) (hvno u (Finset.mem_insert_of_mem huU))
        · obtain ⟨u, huU, huv⟩ := hW_hit_3 U (hUsub.trans hNb1_sub) (by omega) v hvW hvz
          exact absurd huv (hvno u (Finset.mem_insert_of_mem huU))
      · by_cases hvSW : v ∈ S_W
        · by_cases hvNb : v ∈ Nb1
          · exact absurd ((G.mem_neighborFinset b₁ v).mp hvNb) (hvno b₁ (Finset.mem_insert_self _ _))
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNb⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩, fun w hw => hvno w (Finset.mem_insert_of_mem hw)⟩)
    have hR_le : R.card ≤ M.card + RT.card := (Finset.card_le_card hR_sub).trans (Finset.card_union_le M RT)
    dsimp only [RT] at hR_le
    have habs := cds_absorption G hConn D ⟨b₁, Finset.mem_insert_self _ _⟩ hD_conn
    have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by
      rcases hs910 with rfl | rfl
      · have hwt : wt = 2 := by simp [wt]
        omega
      · have hwt : wt = 3 := by simp [wt]
        omega
    have h2s_le : 2 * (s : ℝ) ≤ Ls G := by
      have h1 : ((2 * s : ℕ) : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) := Nat.cast_le.mpr h2s
      have h1' : 2 * (s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) := by push_cast at h1; linarith
      exact h1'.trans habs
    exact absurd hLs (not_lt_of_ge h2s_le)
  · push Not at hall
    obtain ⟨x₀, hx₀T, hmiss_lo⟩ := hall
    have hCov_ge : s + (Nb1 \ G.neighborFinset x₀).card + 1 ≤
        (insert x₀ (G.neighborFinset x₀ ∩ (T ∪ M))).card + Nb1.card := by
      have hx₀z : x₀ ≠ z := fun h => hz_not_T (h ▸ hx₀T)
      have hsub : G.neighborFinset x₀ ⊆
          (Nb1 ∩ G.neighborFinset x₀) ∪ (G.neighborFinset x₀ ∩ (T ∪ M)) := fun w hw => by
        have hxw := (G.mem_neighborFinset x₀ w).mp hw
        by_cases hwNb : w ∈ Nb1
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwNb, hw⟩)
        · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, ?_⟩)
          by_cases hwW : w ∈ W
          · exact absurd hxw (hT_no_W x₀ hx₀T w hwW)
          · by_cases hwSW : w ∈ S_W
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwSW, hwNb⟩)
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                fun h => (Finset.mem_union.mp h).elim hwW hwSW⟩)
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 : (Nb1 \ G.neighborFinset x₀).card = Nb1.card - (Nb1 ∩ G.neighborFinset x₀).card := by
        rw [Finset.card_sdiff, Finset.inter_comm]
      have h3 : (Nb1 ∩ G.neighborFinset x₀).card ≤ Nb1.card := Finset.card_le_card Finset.inter_subset_left
      have h4 : s ≤ (G.neighborFinset x₀).card := by rw [G.card_neighborFinset_eq_degree]; exact hrest x₀ hx₀z
      have h5 : (insert x₀ (G.neighborFinset x₀ ∩ (T ∪ M))).card =
          (G.neighborFinset x₀ ∩ (T ∪ M)).card + 1 :=
        Finset.card_insert_of_notMem fun h => G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp (Finset.mem_inter.mp h).1)
      omega
    let Cov := insert x₀ (G.neighborFinset x₀ ∩ (T ∪ M))
    have hCov_sub : Cov ⊆ T ∪ M := Finset.insert_subset (Finset.mem_union_left _ hx₀T) Finset.inter_subset_right
    let Rem := (T ∪ M) \ Cov
    have hRem_card : Rem.card = (T ∪ M).card - Cov.card := by
      dsimp only [Rem]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCov_sub]
    have hRem_le : Rem.card ≤ s - 5 := by dsimp only [Cov] at hRem_card; omega
    have hClose_Rem_s7 : ∀ v ∈ T, ((T ∪ M) \ insert v (G.neighborFinset v ∩ (T ∪ M))).card ≤ s - 7 →
        (∀ u ∈ Nb1, ¬ G.Adj v u) → False := by
      intro v hvT hvRem_s7 hv_noNb1
      let Q (ℓ : ℕ) : Prop := ∃ u ∈ Nb1 ∪ W, ∃ p : G.Walk v u, p.length = ℓ
      have hQex : ∃ ℓ, Q ℓ := by
        obtain ⟨p⟩ := hConn v b₁; exact ⟨p.length, b₁, Finset.mem_union_right _ hb₁W, p, rfl⟩
      let ℓ := Nat.find hQex
      obtain ⟨u0, hu0, p, hplen⟩ := Nat.find_spec hQex
      have hQmin : ∀ ℓ' < ℓ, ¬ Q ℓ' := fun ℓ' hlt => Nat.find_min hQex hlt
      have hℓ_ge2 : 2 ≤ ℓ := by
        cases p with
        | nil =>
          rcases Finset.mem_union.mp hu0 with hNb | hW
          · exact False.elim ((Finset.mem_sdiff.mp hvT).2 (Finset.mem_union_right _ (hNb1_sub hNb)))
          · exact False.elim ((Finset.mem_sdiff.mp hvT).2 (Finset.mem_union_left _ hW))
        | @cons _ w _ hadj rest =>
          cases rest with
          | nil =>
            rcases Finset.mem_union.mp hu0 with hNb | hW
            · exact absurd hadj (hv_noNb1 _ hNb)
            · exact absurd hadj (hT_no_W v hvT _ hW)
          | cons _ _ =>
            simp only [SimpleGraph.Walk.length_cons] at hplen
            omega
      let extraIdx : Finset (Fin (ℓ + 1)) :=
        Finset.univ.filter (fun i : Fin (ℓ + 1) => 2 ≤ i.1 ∧ i.1 + 1 ≤ ℓ)
      have hextraIdx_card : ℓ - 2 ≤ extraIdx.card := by
        let eFin : Fin (ℓ - 2) ↪ Fin (ℓ + 1) :=
          ⟨fun j => ⟨j.1 + 2, by omega⟩,
           fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
        have hsub : Finset.univ.map eFin ⊆ extraIdx := fun i hi => by
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [eFin]; omega, by dsimp [eFin]; omega⟩
        have h1 := Finset.card_le_card hsub; rwa [Finset.card_map, Finset.card_univ, Fintype.card_fin] at h1
      let Extra : Finset V := extraIdx.image (fun i => p.getVert i.1)
      have hgetVert_inj : ∀ i j : Fin (ℓ + 1), p.getVert i.1 = p.getVert j.1 → i = j := by
        intro i j hij; by_contra hne
        wlog hlt : i.1 < j.1 generalizing i j
        · exact this j i hij.symm (Ne.symm hne) (by omega)
        obtain ⟨⟨p1, hp1⟩, _⟩ := walk_split_at G p i.1 (by rw [hplen]; omega)
        obtain ⟨_, ⟨p2, hp2⟩⟩ := walk_split_at G p j.1 (by rw [hplen]; omega)
        let hq : G.Walk v u0 := (p1.copy rfl hij).append p2
        have hqlen : hq.length < ℓ := by rw [hplen] at hp2; simp [hq, hp1, hp2]; omega
        exact hQmin hq.length hqlen ⟨u0, hu0, hq, rfl⟩
      have hExtra_card : Extra.card = extraIdx.card :=
        Finset.card_image_of_injOn fun a _ b _ h => hgetVert_inj a b h
      have hExtra_sub_Rem : Extra ⊆ (T ∪ M) \ insert v (G.neighborFinset v ∩ (T ∪ M)) := fun w hw => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
        have hi2 : 2 ≤ i.1 := (Finset.mem_filter.mp hi).2.1
        have hiℓ : i.1 + 1 ≤ ℓ := (Finset.mem_filter.mp hi).2.2
        have hv_not_NbW : p.getVert i.1 ∉ Nb1 ∪ W := fun hmem => by
          obtain ⟨⟨p1, hp1⟩, _⟩ := walk_split_at G p i.1 (by rw [hplen]; omega)
          exact hQmin i.1 (by omega) ⟨p.getVert i.1, hmem, p1, hp1⟩
        have hvTM : p.getVert i.1 ∈ T ∪ M := by
          by_cases hvW : p.getVert i.1 ∈ W
          · exact absurd (Finset.mem_union_right _ hvW) hv_not_NbW
          · by_cases hvSW : p.getVert i.1 ∈ S_W
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, fun h => hv_not_NbW (Finset.mem_union_left _ h)⟩)
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩)
        have hv_ne_v : p.getVert i.1 ≠ v := fun h => by
          have h0 := Fin.ext_iff.mp (hgetVert_inj i ⟨0, by omega⟩ (h.trans p.getVert_zero.symm))
          dsimp at h0; omega
        have hv_not_N : p.getVert i.1 ∉ G.neighborFinset v := fun h => by
          have hadj : G.Adj v (p.getVert i.1) := (G.mem_neighborFinset v _).mp h
          obtain ⟨_, ⟨p2, hp2⟩⟩ := walk_split_at G p i.1 (by rw [hplen]; omega)
          let hq : G.Walk v u0 := SimpleGraph.Walk.cons hadj p2
          have hqlen : hq.length < ℓ := by rw [hplen] at hp2; simp [hq, hp2]; omega
          exact hQmin hq.length hqlen ⟨u0, hu0, hq, rfl⟩
        refine Finset.mem_sdiff.mpr ⟨hvTM, fun hvCov => ?_⟩
        rcases Finset.mem_insert.mp hvCov with h1 | h2
        · exact hv_ne_v h1
        · exact hv_not_N (Finset.mem_inter.mp h2).1
      have hexU2 : ∃ U : Finset V, U ⊆ Nb1 ∧ U.card ≤ 2 ∧ ∀ w ∈ W, ∃ u ∈ U, G.Adj u w := by
        let NbZ := Nb1 ∩ G.neighborFinset z
        have hNbZ_ge : 6 ≤ NbZ.card := by
          have hsub : G.neighborFinset z ⊆ Nb1 ∪ M := fun w hw => by
            have hwSW := hW_nbr z hzW hw
            by_cases hwNb : w ∈ Nb1
            · exact Finset.mem_union_left _ hwNb
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwSW, hwNb⟩)
          have hle := Finset.card_le_card hsub
          have hu : (Nb1 ∪ M).card = Nb1.card + M.card := Finset.card_union_of_disjoint
            (Finset.disjoint_left.mpr fun w hw1 hw2 => (Finset.mem_sdiff.mp hw2).2 hw1)
          have hI : G.neighborFinset z ⊆ NbZ ∪ M := fun w hw => by
            rcases Finset.mem_union.mp (hsub hw) with hwNb | hwM
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwNb, hw⟩)
            · exact Finset.mem_union_right _ hwM
          have hle2 := (Finset.card_le_card hI).trans (Finset.card_union_le NbZ M)
          rw [G.card_neighborFinset_eq_degree] at hle2
          omega
        have hsum_miss : ∑ u ∈ NbZ, ((W.erase z).filter (fun w => ¬ G.Adj u w)).card ≤ 8 := by
          have h1 : ∀ u ∈ NbZ, ((W.erase z).filter (fun w => ¬ G.Adj u w)).card =
              ∑ w ∈ W.erase z, if ¬ G.Adj u w then 1 else 0 := fun u _ => Finset.card_filter _ _
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          have h2 : ∀ w ∈ W.erase z, (∑ u ∈ NbZ, if ¬ G.Adj u w then 1 else 0) ≤ 2 := fun w hw => by
            have hwz : w ≠ z := (Finset.mem_erase.mp hw).1
            have hwW : w ∈ W := (Finset.mem_erase.mp hw).2
            rw [← Finset.card_filter]
            have hsub : NbZ.filter (fun u => ¬ G.Adj u w) ⊆ S_W \ G.neighborFinset w := fun u hu => by
              obtain ⟨huNbZ, hnuw⟩ := Finset.mem_filter.mp hu
              exact Finset.mem_sdiff.mpr ⟨hNb1_sub (Finset.mem_inter.mp huNbZ).1,
                fun hwu => hnuw ((G.mem_neighborFinset w u).mp hwu).symm⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hW_nbr w hwW)] at hle
            have hdw := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdw
            omega
          calc ∑ w ∈ W.erase z, ∑ u ∈ NbZ, (if ¬ G.Adj u w then 1 else 0)
              ≤ ∑ _w ∈ W.erase z, 2 := Finset.sum_le_sum h2
            _ = (W.erase z).card * 2 := by simp
            _ = 8 := by rw [Finset.card_erase_of_mem hzW, hW5]
        obtain ⟨u₁, hu₁NbZ, hu₁_le⟩ : ∃ u₁ ∈ NbZ, ((W.erase z).filter (fun w => ¬ G.Adj u₁ w)).card ≤ 1 := by
          by_contra hno; push Not at hno
          have hge : 2 * NbZ.card ≤ ∑ u ∈ NbZ, ((W.erase z).filter (fun w => ¬ G.Adj u w)).card := by
            calc 2 * NbZ.card = ∑ _u ∈ NbZ, 2 := by simp [mul_comm]
              _ ≤ ∑ u ∈ NbZ, ((W.erase z).filter (fun w => ¬ G.Adj u w)).card := Finset.sum_le_sum hno
          omega
        have hu₁Nb1 : u₁ ∈ Nb1 := (Finset.mem_inter.mp hu₁NbZ).1
        have hu₁Z : G.Adj u₁ z := ((G.mem_neighborFinset z u₁).mp (Finset.mem_inter.mp hu₁NbZ).2).symm
        let Miss := (W.erase z).filter (fun w => ¬ G.Adj u₁ w)
        by_cases hM0 : Miss.Nonempty
        · obtain ⟨w₀, hw₀M⟩ := hM0
          have hw₀z : w₀ ≠ z := (Finset.mem_erase.mp (Finset.mem_filter.mp hw₀M).1).1
          have hw₀W : w₀ ∈ W := (Finset.mem_erase.mp (Finset.mem_filter.mp hw₀M).1).2
          have hMiss_eq : Miss = {w₀} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hw₀M, fun w hw => by
            by_contra hne
            have h2 : 2 ≤ Miss.card := Finset.one_lt_card.mpr ⟨w, hw, w₀, hw₀M, hne⟩
            dsimp only [Miss] at h2
            omega⟩
          have hex_u₂ : ∃ u₂ ∈ Nb1, G.Adj u₂ w₀ := by
            have hsub : (Nb1.erase u₁) \ G.neighborFinset w₀ ⊆ S_W \ G.neighborFinset w₀ := fun x hx =>
              Finset.mem_sdiff.mpr ⟨hNb1_sub (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).2, (Finset.mem_sdiff.mp hx).2⟩
            have hle := Finset.card_le_card hsub
            have hsw : (S_W \ G.neighborFinset w₀).card = S_W.card - (G.neighborFinset w₀).card := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hW_nbr w₀ hw₀W)]
            have hdw := hrest w₀ hw₀z; rw [← G.card_neighborFinset_eq_degree] at hdw
            have hmiss_le : ((Nb1.erase u₁) \ G.neighborFinset w₀).card ≤ 2 := by omega
            have hpos : 0 < ((Nb1.erase u₁) ∩ G.neighborFinset w₀).card := by
              have hs := Finset.card_sdiff_add_card_inter (Nb1.erase u₁) (G.neighborFinset w₀)
              rw [Finset.card_erase_of_mem hu₁Nb1] at hs; omega
            obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp hpos
            exact ⟨u₂, (Finset.mem_erase.mp (Finset.mem_inter.mp hu₂).1).2,
              ((G.mem_neighborFinset w₀ u₂).mp (Finset.mem_inter.mp hu₂).2).symm⟩
          obtain ⟨u₂, hu₂Nb1, hu₂w₀⟩ := hex_u₂
          refine ⟨{u₁, u₂}, Finset.insert_subset hu₁Nb1 (Finset.singleton_subset_iff.mpr hu₂Nb1),
            (Finset.card_insert_le _ _).trans (by simp), fun w hwW => ?_⟩
          by_cases hwz : w = z
          · exact ⟨u₁, Finset.mem_insert_self _ _, hwz ▸ hu₁Z⟩
          · by_cases hu₁w : G.Adj u₁ w
            · exact ⟨u₁, Finset.mem_insert_self _ _, hu₁w⟩
            · have hwm : w ∈ Miss := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwz, hwW⟩, hu₁w⟩
              rw [hMiss_eq, Finset.mem_singleton] at hwm
              exact ⟨u₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hwm ▸ hu₂w₀⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hM0
          refine ⟨{u₁}, Finset.singleton_subset_iff.mpr hu₁Nb1, by simp, fun w hwW => ?_⟩
          by_cases hwz : w = z
          · exact ⟨u₁, Finset.mem_singleton_self _, hwz ▸ hu₁Z⟩
          · by_contra hno; push Not at hno
            have hwm : w ∈ Miss := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwz, hwW⟩, fun h => hno u₁ (Finset.mem_singleton_self _) h⟩
            rw [hM0] at hwm; exact Finset.notMem_empty _ hwm
      obtain ⟨U, hUsub, hUc, hUdomW⟩ := hexU2
      have hBU_conn : (G.induce ((insert b₁ U : Finset V) : Set V)).Connected :=
        connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw)
      have hpsub : p.support.toFinset ⊆ insert v (insert (p.getVert 1) (insert u0 Extra)) := fun w hw => by
        obtain ⟨i, hiv, hi⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hw)
        rw [← hiv]
        rw [hplen] at hi
        have hi_le : i ≤ ℓ := hi
        by_cases hi0 : i = 0
        · rw [hi0, p.getVert_zero]; exact Finset.mem_insert_self _ _
        · by_cases hi1 : i = 1
          · rw [hi1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · by_cases hiℓ : i = ℓ
            · have hpe : p.getVert ℓ = u0 := by dsimp only [ℓ]; rw [← hplen]; exact p.getVert_length
              rw [hiℓ, hpe]
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_image.mpr ⟨⟨i, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, rfl⟩)))
      have hex_target : ∃ t ∈ insert b₁ U, G.Adj u0 t := by
        rcases Finset.mem_union.mp hu0 with hNb | hW
        · exact ⟨b₁, Finset.mem_insert_self _ _, ((G.mem_neighborFinset b₁ u0).mp hNb).symm⟩
        · obtain ⟨u, huU, huw⟩ := hUdomW u0 hW
          exact ⟨u, Finset.mem_insert_of_mem huU, huw.symm⟩
      obtain ⟨t, htBU, hu0t⟩ := hex_target
      let q : G.Walk v t := p.append (SimpleGraph.Walk.cons hu0t .nil)
      let D := insert b₁ U ∪ q.support.toFinset
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_union_walk_support G (insert b₁ U) hBU_conn q htBU
      have hqsub : q.support.toFinset ⊆ insert t p.support.toFinset := fun w hw => by
        have hmem' : w ∈ (p.append (SimpleGraph.Walk.cons hu0t .nil)).support := List.mem_toFinset.mp hw
        rw [SimpleGraph.Walk.support_append] at hmem'
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
          List.mem_append, List.mem_singleton] at hmem'
        rcases hmem' with hp | rfl
        · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hp)
        · exact Finset.mem_insert_self _ _
      have hD_sub : D ⊆ insert b₁ U ∪ insert v (insert (p.getVert 1) (insert u0 Extra)) := fun w hw => by
        rcases Finset.mem_union.mp hw with hvBU | hvq
        · exact Finset.mem_union_left _ hvBU
        · rcases Finset.mem_insert.mp (hqsub hvq) with rfl | hvp
          · exact Finset.mem_union_left _ htBU
          · exact Finset.mem_union_right _ (hpsub hvp)
      have hD_card : D.card ≤ Extra.card + 6 := by
        have h1 := (Finset.card_le_card hD_sub).trans (Finset.card_union_le _ _)
        have h2 := Finset.card_insert_le b₁ U
        have h3 := Finset.card_insert_le v (insert (p.getVert 1) (insert u0 Extra))
        have h4 := Finset.card_insert_le (p.getVert 1) (insert u0 Extra)
        have h5 := Finset.card_insert_le u0 Extra
        omega
      have hExtra_sub_D : Extra ⊆ D := fun w hw => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
        have hmem_p : p.getVert i.1 ∈ p.support := Walk.getVert_mem_support p i.1
        have hmem_q : p.getVert i.1 ∈ q.support := by
          dsimp only [q]; rw [SimpleGraph.Walk.support_append]
          exact List.mem_append_left _ hmem_p
        exact Finset.mem_union_right _ (List.mem_toFinset.mpr hmem_q)
      have hb₁D : b₁ ∈ D := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      have hvD : v ∈ D := Finset.mem_union_right _ (List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support q))
      have hU_sub_D : U ⊆ D := fun _ hu => Finset.mem_union_left _ (Finset.mem_insert_of_mem hu)
      let R := (Finset.univ \ D).filter (fun w => ∀ u ∈ D, ¬ G.Adj u w)
      have hR_sub : R ⊆ ((T ∪ M) \ insert v (G.neighborFinset v ∩ (T ∪ M))) \ Extra := fun w hw => by
        have hvnotD := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2
        have hvno := (Finset.mem_filter.mp hw).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, fun hvCov => ?_⟩, fun hvEx => ?_⟩
        · by_cases hvW : w ∈ W
          · obtain ⟨u, huU, huv⟩ := hUdomW w hvW
            exact absurd huv (hvno u (hU_sub_D huU))
          · by_cases hvSW : w ∈ S_W
            · by_cases hvNb : w ∈ Nb1
              · exact absurd ((G.mem_neighborFinset b₁ w).mp hvNb) (hvno b₁ hb₁D)
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNb⟩)
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩)
        · rcases Finset.mem_insert.mp hvCov with hvw | hvN
          · exact hvnotD (hvw ▸ hvD)
          · exact hvno v hvD ((G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hvN).1)
        · exact hvnotD (hExtra_sub_D hvEx)
      have hR_le : R.card ≤ ((T ∪ M) \ insert v (G.neighborFinset v ∩ (T ∪ M))).card - Extra.card := by
        have h1 := Finset.card_le_card hR_sub
        rwa [Finset.card_sdiff, Finset.inter_eq_left.mpr hExtra_sub_Rem] at h1
      have hEx_le_Rem : Extra.card ≤ ((T ∪ M) \ insert v (G.neighborFinset v ∩ (T ∪ M))).card :=
        Finset.card_le_card hExtra_sub_Rem
      have habs := cds_absorption G hConn D ⟨b₁, hb₁D⟩ hD_conn
      have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by
        rcases hs910 with rfl | rfl <;> omega
      have h2s_le : 2 * (s : ℝ) ≤ Ls G := by
        have h1 : ((2 * s : ℕ) : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) := Nat.cast_le.mpr h2s
        have h1' : 2 * (s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) := by push_cast at h1; linarith
        exact h1'.trans habs
      exact absurd hLs (not_lt_of_ge h2s_le)
    by_cases hx₀_Nb1 : (Nb1 ∩ G.neighborFinset x₀).Nonempty
    · obtain ⟨u₀, hu₀⟩ := hx₀_Nb1
      have hu₀Nb1 : u₀ ∈ Nb1 := (Finset.mem_inter.mp hu₀).1
      have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (Finset.mem_inter.mp hu₀).2
      have hBadPairs_le : ∀ (B : Finset V), B ⊆ W.filter (fun w => w ≠ z ∧ ¬ G.Adj u₀ w) →
          (((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w)).card ≤ B.card := by
        intro B hBsub
        have hmissB : ∀ w ∈ B, ((Nb1.erase u₀) \ G.neighborFinset w).card ≤ 2 := fun w hw => by
          have hwW : w ∈ W := (Finset.mem_filter.mp (hBsub hw)).1
          have hwz : w ≠ z := (Finset.mem_filter.mp (hBsub hw)).2.1
          have hwu : ¬ G.Adj u₀ w := (Finset.mem_filter.mp (hBsub hw)).2.2
          have hsub : G.neighborFinset w ⊆ (G.neighborFinset w ∩ Nb1.erase u₀) ∪ M := fun y hy => by
            have hySW : y ∈ S_W := hW_nbr w hwW hy
            by_cases hyNb : y ∈ Nb1
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, Finset.mem_erase.mpr
                ⟨fun h => hwu (h ▸ (G.mem_neighborFinset w y).mp hy).symm, hyNb⟩⟩)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hySW, hyNb⟩)
          have hdw := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdw
          have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have h2 : (Nb1.erase u₀ \ G.neighborFinset w).card =
              (Nb1.erase u₀).card - (G.neighborFinset w ∩ Nb1.erase u₀).card := by rw [Finset.card_sdiff]
          have her : (Nb1.erase u₀).card = Nb1.card - 1 := Finset.card_erase_of_mem hu₀Nb1
          omega
        let P2 := (Nb1.erase u₀).powersetCard 2
        have hsum_lt : ∑ U0 ∈ P2, (B.filter (fun w => ∀ u ∈ U0, ¬ G.Adj u w)).card ≤ B.card := by
          have h1 : ∀ U0 ∈ P2, (B.filter (fun w => ∀ u ∈ U0, ¬ G.Adj u w)).card =
              ∑ w ∈ B, if U0 ⊆ (Nb1.erase u₀) \ G.neighborFinset w then 1 else 0 := fun U0 hU0 => by
            have hUsub := (Finset.mem_powersetCard.mp hU0).1
            rw [Finset.card_filter]; refine Finset.sum_congr rfl fun w _ => ?_
            have hiff : (∀ u ∈ U0, ¬ G.Adj u w) ↔ U0 ⊆ (Nb1.erase u₀) \ G.neighborFinset w :=
              ⟨fun h u hu => Finset.mem_sdiff.mpr ⟨hUsub hu, fun hwu => h u hu ((G.mem_neighborFinset w u).mp hwu).symm⟩,
               fun h u hu hwu => (Finset.mem_sdiff.mp (h hu)).2 ((G.mem_neighborFinset w u).mpr hwu.symm)⟩
            simp [hiff]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          calc ∑ w ∈ B, ∑ U0 ∈ P2, (if U0 ⊆ (Nb1.erase u₀) \ G.neighborFinset w then 1 else 0)
              = ∑ w ∈ B, (((Nb1.erase u₀) \ G.neighborFinset w).powersetCard 2).card := by
                refine Finset.sum_congr rfl fun w _ => ?_
                have h2 : ((Nb1.erase u₀) \ G.neighborFinset w).powersetCard 2 =
                    P2.filter (fun U0 => U0 ⊆ (Nb1.erase u₀) \ G.neighborFinset w) := by
                  ext U0; simp only [P2, Finset.mem_powersetCard, Finset.mem_filter]
                  exact ⟨fun ⟨hs, hc⟩ => ⟨⟨hs.trans Finset.sdiff_subset, hc⟩, hs⟩, fun ⟨⟨_, hc⟩, hs⟩ => ⟨hs, hc⟩⟩
                rw [h2, Finset.card_filter]
            _ = ∑ w ∈ B, Nat.choose ((Nb1.erase u₀) \ G.neighborFinset w).card 2 :=
                Finset.sum_congr rfl fun w _ => Finset.card_powersetCard 2 _
            _ ≤ ∑ _w ∈ B, Nat.choose 2 2 :=
                Finset.sum_le_sum fun w hw => Nat.choose_le_choose 2 (hmissB w hw)
            _ = B.card := by simp
        have hsub : P2.filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w) =
            P2.filter (fun U0 => 1 ≤ (B.filter (fun w => ∀ u ∈ U0, ¬ G.Adj u w)).card) := by
          ext U0; simp only [Finset.mem_filter, Finset.one_le_card, Finset.Nonempty]
        rw [hsub]
        calc (P2.filter (fun U0 => 1 ≤ (B.filter (fun w => ∀ u ∈ U0, ¬ G.Adj u w)).card)).card
            = ∑ _U0 ∈ P2.filter (fun U0 => 1 ≤ (B.filter (fun w => ∀ u ∈ U0, ¬ G.Adj u w)).card), 1 := by simp
          _ ≤ ∑ U0 ∈ P2.filter (fun U0 => 1 ≤ (B.filter (fun w => ∀ u ∈ U0, ¬ G.Adj u w)).card),
                (B.filter (fun w => ∀ u ∈ U0, ¬ G.Adj u w)).card :=
              Finset.sum_le_sum fun U0 hU0 => (Finset.mem_filter.mp hU0).2
          _ ≤ ∑ U0 ∈ P2, (B.filter (fun w => ∀ u ∈ U0, ¬ G.Adj u w)).card :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ ≤ B.card := hsum_lt
      let B := W.filter (fun w => w ≠ z ∧ ¬ G.Adj u₀ w)
      have hB_le : B.card ≤ 3 := by
        have hsub : B ⊆ (W.erase b₁).erase z := fun w hw => by
          obtain ⟨hwW, hwz, hwu⟩ := Finset.mem_filter.mp hw
          refine Finset.mem_erase.mpr ⟨hwz, Finset.mem_erase.mpr ⟨fun h => ?_, hwW⟩⟩
          dsimp only [Nb1] at hu₀Nb1
          exact hwu ((G.mem_neighborFinset w u₀).mp (h ▸ hu₀Nb1)).symm
        have hle := Finset.card_le_card hsub
        have hb₁_mem_er : b₁ ∈ W := hb₁W
        have hz_mem_er : z ∈ W.erase b₁ := Finset.mem_erase.mpr ⟨hb₁_ne_z.symm, hzW⟩
        rw [Finset.card_erase_of_mem hz_mem_er, Finset.card_erase_of_mem hb₁_mem_er, hW5] at hle
        exact hle
      let BadZ := ((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ¬ G.Adj u₀ z ∧ ∀ u ∈ U0, ¬ G.Adj u z)
      have hBadZ_le : BadZ.card ≤ if s = 9 then 1 else 3 := by
        by_cases huz : G.Adj u₀ z
        · have : BadZ = ∅ := by
            ext U0; simp [BadZ, huz]
          rw [this, Finset.card_empty]; split_ifs <;> omega
        · have hz_miss_er : ((Nb1.erase u₀) \ G.neighborFinset z).card ≤ s - 7 := by
            have hu0_in : u₀ ∈ Nb1 \ G.neighborFinset z :=
              Finset.mem_sdiff.mpr ⟨hu₀Nb1, fun h => huz ((G.mem_neighborFinset z u₀).mp h).symm⟩
            have hsub : (Nb1.erase u₀) \ G.neighborFinset z ⊆ (Nb1 \ G.neighborFinset z).erase u₀ := by
              intro y hy; obtain ⟨hye, hnm⟩ := Finset.mem_sdiff.mp hy
              exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hye).1, Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hye).2, hnm⟩⟩
            have h1 := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hu0_in)
            omega
          have hsub : BadZ ⊆ ((Nb1.erase u₀) \ G.neighborFinset z).powersetCard 2 := fun U0 hU => by
            obtain ⟨hU0, _, hno⟩ := Finset.mem_filter.mp hU
            obtain ⟨hUsub, hUc⟩ := Finset.mem_powersetCard.mp hU0
            exact Finset.mem_powersetCard.mpr ⟨fun u hu => Finset.mem_sdiff.mpr ⟨hUsub hu,
              fun hzu => hno u hu ((G.mem_neighborFinset z u).mp hzu).symm⟩, hUc⟩
          have h1 := (Finset.card_le_card hsub).trans_eq (Finset.card_powersetCard 2 _)
          have h2 := h1.trans (Nat.choose_le_choose 2 hz_miss_er)
          rcases hs910 with rfl | rfl
          · exact h2.trans (by decide)
          · exact h2.trans (by decide)
      let BadW := ((Nb1.erase u₀).powersetCard 2).filter
        (fun U0 => ∃ w ∈ W, ∀ u ∈ insert u₀ U0, ¬ G.Adj u w)
      have hBadW_sub : BadW ⊆
          (((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w)) ∪ BadZ := by
        intro U0 hU0
        obtain ⟨hUP2, w, hwW, hno⟩ := Finset.mem_filter.mp hU0
        by_cases hwz : w = z
        · subst hwz
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hUP2,
            hno u₀ (Finset.mem_insert_self _ _), fun u hu => hno u (Finset.mem_insert_of_mem hu)⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hUP2, w,
            Finset.mem_filter.mpr ⟨hwW, hwz, hno u₀ (Finset.mem_insert_self _ _)⟩,
            fun u hu => hno u (Finset.mem_insert_of_mem hu)⟩)
      have hBadW_le : BadW.card ≤ if s = 9 then 4 else 6 := by
        have h1 := (Finset.card_le_card hBadW_sub).trans (Finset.card_union_le _ _)
        have h2 := hBadPairs_le B Finset.Subset.rfl
        split_ifs at hBadZ_le ⊢ <;> omega
      have hClose_D5 : ∀ U : Finset V, U ⊆ Nb1 → u₀ ∈ U → U.card = 3 →
          (∀ w ∈ W, ∃ u ∈ U, G.Adj u w) →
          (∃ extra : Finset V, extra ⊆ Rem ∧ (∀ v ∈ extra, ∃ u ∈ U, G.Adj u v) ∧
            Rem.card - extra.card ≤ s - 6) → False := by
        intro U hUsub hu₀U hU3 hUdomW ⟨extra, hexSub, hexDom, hrem⟩
        let D := insert x₀ (insert b₁ U)
        have hD_card : D.card ≤ 5 := by
          dsimp only [D]; have h1 := Finset.card_insert_le x₀ (insert b₁ U); have h2 := Finset.card_insert_le b₁ U; omega
        have hD_conn : (G.induce (D : Set V)).Connected :=
          connected_insert_of_adj G (insert b₁ U)
            (connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw))
            x₀ u₀ (Finset.mem_insert_of_mem hu₀U) hx₀u₀.symm
        let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
        have hR_sub : R ⊆ Rem \ extra := fun v hv => by
          have hvnotD := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
          have hvno := (Finset.mem_filter.mp hv).2
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, fun hvCov => ?_⟩, fun hvEx => ?_⟩
          · by_cases hvW : v ∈ W
            · obtain ⟨u, huU, huv⟩ := hUdomW v hvW
              exact absurd huv (hvno u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)))
            · by_cases hvSW : v ∈ S_W
              · by_cases hvNb : v ∈ Nb1
                · exact absurd ((G.mem_neighborFinset b₁ v).mp hvNb)
                    (hvno b₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNb⟩)
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                  fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩)
          · rcases Finset.mem_insert.mp hvCov with hvx | hvN
            · exact hvnotD (hvx ▸ Finset.mem_insert_self _ _)
            · exact hvno x₀ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (Finset.mem_inter.mp hvN).1)
          · obtain ⟨u, huU, huv⟩ := hexDom v hvEx
            exact hvno u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv
        have hR_le : R.card ≤ s - 6 := by
          have h1 := Finset.card_le_card hR_sub
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hexSub] at h1
          omega
        have habs := cds_absorption G hConn D ⟨x₀, Finset.mem_insert_self _ _⟩ hD_conn
        have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by
          rcases hs910 with rfl | rfl <;> omega
        have h2s_le : 2 * (s : ℝ) ≤ Ls G := by
          have h1 : ((2 * s : ℕ) : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) := Nat.cast_le.mpr h2s
          have h1' : 2 * (s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) := by push_cast at h1; linarith
          exact h1'.trans habs
        exact absurd hLs (not_lt_of_ge h2s_le)
      have her_ge : s - 1 ≤ (Nb1.erase u₀).card := by rw [Finset.card_erase_of_mem hu₀Nb1]; omega
      have hP2_ge : Nat.choose (s - 1) 2 ≤ ((Nb1.erase u₀).powersetCard 2).card := by
        rw [Finset.card_powersetCard]; exact Nat.choose_le_choose 2 her_ge
      by_cases hRem_easy : Rem.card ≤ s - 6
      · have hP2_gt : BadW.card < ((Nb1.erase u₀).powersetCard 2).card := by
          rcases hs910 with rfl | rfl
          · have hc82 : Nat.choose 8 2 = 28 := by decide
            rw [hc82] at hP2_ge
            have hbw : BadW.card ≤ 4 := by simpa using hBadW_le
            omega
          · have hc92 : Nat.choose 9 2 = 36 := by decide
            rw [hc92] at hP2_ge
            have hbw : BadW.card ≤ 6 := by simpa using hBadW_le
            omega
        have hsub_bw : BadW ⊆ (Nb1.erase u₀).powersetCard 2 := Finset.filter_subset _ _
        have hdiff_pos : 0 < ((Nb1.erase u₀).powersetCard 2 \ BadW).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_bw]; omega
        obtain ⟨U0, hU0⟩ := Finset.card_pos.mp hdiff_pos
        obtain ⟨hU0_mem, hU0_notBad⟩ := Finset.mem_sdiff.mp hU0
        obtain ⟨hU0_sub, hU0_card⟩ := Finset.mem_powersetCard.mp hU0_mem
        have hu₀_not_U0 : u₀ ∉ U0 := fun h => (Finset.mem_erase.mp (hU0_sub h)).1 rfl
        have hUdomW : ∀ w ∈ W, ∃ u ∈ insert u₀ U0, G.Adj u w := fun w hwW => by
          by_contra hno; push Not at hno
          exact hU0_notBad (Finset.mem_filter.mpr ⟨hU0_mem, w, hwW, hno⟩)
        exact hClose_D5 (insert u₀ U0) (Finset.insert_subset hu₀Nb1 (hU0_sub.trans (Finset.erase_subset _ _)))
          (Finset.mem_insert_self _ _) (by rw [Finset.card_insert_of_notMem hu₀_not_U0, hU0_card])
          hUdomW ⟨∅, Finset.empty_subset _, fun _ h => False.elim (Finset.notMem_empty _ h), by simp; omega⟩
      · have hRem_exact : Rem.card = s - 5 := by dsimp only [Cov] at hRem_card; omega
        have hmiss_eq : (Nb1 \ G.neighborFinset x₀).card = s - 2 := by
          dsimp only [Cov] at hRem_card; omega
        have hRem_T : (Rem ∩ T).Nonempty := by
          by_contra hno; rw [Finset.not_nonempty_iff_eq_empty] at hno
          have hsub : Rem ⊆ M := fun v hv => by
            have hvTM : v ∈ T ∪ M := (Finset.mem_sdiff.mp hv).1
            rcases Finset.mem_union.mp hvTM with hvT | hvM
            · have : v ∈ Rem ∩ T := Finset.mem_inter.mpr ⟨hv, hvT⟩
              rw [hno] at this; exact False.elim (Finset.notMem_empty _ this)
            · exact hvM
          have := (Finset.card_le_card hsub).trans hM_le2
          rcases hs910 with rfl | rfl <;> omega
        obtain ⟨y, hy⟩ := hRem_T
        have hyRem : y ∈ Rem := (Finset.mem_inter.mp hy).1
        have hyT : y ∈ T := (Finset.mem_inter.mp hy).2
        have hy_miss : ((Nb1.erase u₀) \ G.neighborFinset y).card ≤ s - 2 := by
          by_contra hgt; push Not at hgt
          have h1 : ((Nb1.erase u₀) \ G.neighborFinset y).card ≤ (Nb1 \ G.neighborFinset y).card :=
            Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.erase_subset _ _) Finset.Subset.rfl)
          have hCov_y : s + (Nb1 \ G.neighborFinset y).card + 1 ≤
              (insert y (G.neighborFinset y ∩ (T ∪ M))).card + Nb1.card := by
            have hyz : y ≠ z := fun h => hz_not_T (h ▸ hyT)
            have hsub : G.neighborFinset y ⊆
                (Nb1 ∩ G.neighborFinset y) ∪ (G.neighborFinset y ∩ (T ∪ M)) := fun w hw => by
              have hyw := (G.mem_neighborFinset y w).mp hw
              by_cases hwNb : w ∈ Nb1
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwNb, hw⟩)
              · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, ?_⟩)
                by_cases hwW : w ∈ W
                · exact absurd hyw (hT_no_W y hyT w hwW)
                · by_cases hwSW : w ∈ S_W
                  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwSW, hwNb⟩)
                  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                      fun h => (Finset.mem_union.mp h).elim hwW hwSW⟩)
            have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            have h3 : (Nb1 \ G.neighborFinset y).card = Nb1.card - (Nb1 ∩ G.neighborFinset y).card := by
              rw [Finset.card_sdiff, Finset.inter_comm]
            have h4 : (Nb1 ∩ G.neighborFinset y).card ≤ Nb1.card := Finset.card_le_card Finset.inter_subset_left
            have h5 : s ≤ (G.neighborFinset y).card := by rw [G.card_neighborFinset_eq_degree]; exact hrest y hyz
            have h6 : (insert y (G.neighborFinset y ∩ (T ∪ M))).card =
                (G.neighborFinset y ∩ (T ∪ M)).card + 1 :=
              Finset.card_insert_of_notMem fun h => G.loopless.irrefl y ((G.mem_neighborFinset y y).mp (Finset.mem_inter.mp h).1)
            omega
          let CovY := insert y (G.neighborFinset y ∩ (T ∪ M))
          have hCovY_sub : CovY ⊆ T ∪ M := Finset.insert_subset (Finset.mem_union_left _ hyT) Finset.inter_subset_right
          let RemY := (T ∪ M) \ CovY
          have hRemY_card : RemY.card ≤ s - 6 := by
            have h1' : RemY.card = (T ∪ M).card - CovY.card := by
              dsimp only [RemY]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCovY_sub]
            dsimp only [CovY] at h1'
            omega
          have hy_Nb1 : (Nb1 ∩ G.neighborFinset y).Nonempty := by
            by_contra hno; rw [Finset.not_nonempty_iff_eq_empty] at hno
            have hy_no : ∀ u ∈ Nb1, ¬ G.Adj y u := fun u hu hyu => by
              have : u ∈ Nb1 ∩ G.neighborFinset y := Finset.mem_inter.mpr ⟨hu, (G.mem_neighborFinset y u).mpr hyu⟩
              rw [hno] at this; exact Finset.notMem_empty _ this
            have hsub : G.neighborFinset y ⊆ T ∪ M := fun w hw => by
              have hyw := (G.mem_neighborFinset y w).mp hw
              by_cases hwW : w ∈ W
              · exact absurd hyw (hT_no_W y hyT w hwW)
              · by_cases hwSW : w ∈ S_W
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwSW, fun h => hy_no w h hyw⟩)
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                    fun h => (Finset.mem_union.mp h).elim hwW hwSW⟩)
            have hdeg := hrest y (fun h => hz_not_T (h ▸ hyT)); rw [← G.card_neighborFinset_eq_degree] at hdeg
            have hc1 : CovY.card = (G.neighborFinset y).card + 1 := by
              dsimp only [CovY]; rw [Finset.inter_eq_left.mpr hsub]
              exact Finset.card_insert_of_notMem fun h => G.loopless.irrefl y ((G.mem_neighborFinset y y).mp h)
            have hc2 : RemY.card = (T ∪ M).card - CovY.card := by
              dsimp only [RemY]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCovY_sub]
            have hRemY_s7 : RemY.card ≤ s - 7 := by omega
            exact hClose_Rem_s7 y hyT hRemY_s7 hy_no
          obtain ⟨u₁, hu₁⟩ := hy_Nb1
          have hu₁Nb1 : u₁ ∈ Nb1 := (Finset.mem_inter.mp hu₁).1
          have hyu₁ : G.Adj y u₁ := (G.mem_neighborFinset y u₁).mp (Finset.mem_inter.mp hu₁).2
          let BadW1 := ((Nb1.erase u₁).powersetCard 2).filter
            (fun U0 => ∃ w ∈ W, ∀ u ∈ insert u₁ U0, ¬ G.Adj u w)
          let B1 := W.filter (fun w => w ≠ z ∧ ¬ G.Adj u₁ w)
          have hB1_le : B1.card ≤ 3 := by
            have hsub : B1 ⊆ (W.erase b₁).erase z := fun w hw => by
              obtain ⟨hwW, hwz, hwu⟩ := Finset.mem_filter.mp hw
              refine Finset.mem_erase.mpr ⟨hwz, Finset.mem_erase.mpr ⟨fun h => ?_, hwW⟩⟩
              dsimp only [Nb1] at hu₁Nb1
              exact hwu ((G.mem_neighborFinset w u₁).mp (h ▸ hu₁Nb1)).symm
            have hle := Finset.card_le_card hsub
            have hz_mem_er : z ∈ W.erase b₁ := Finset.mem_erase.mpr ⟨hb₁_ne_z.symm, hzW⟩
            rw [Finset.card_erase_of_mem hz_mem_er, Finset.card_erase_of_mem hb₁W, hW5] at hle
            exact hle
          have hBadW1_le : BadW1.card ≤ if s = 9 then 4 else 6 := by
            have hmissB1 : ∀ w ∈ B1, ((Nb1.erase u₁) \ G.neighborFinset w).card ≤ 2 := fun w hw => by
              have hwW : w ∈ W := (Finset.mem_filter.mp hw).1
              have hwz : w ≠ z := (Finset.mem_filter.mp hw).2.1
              have hwu : ¬ G.Adj u₁ w := (Finset.mem_filter.mp hw).2.2
              have hsub : G.neighborFinset w ⊆ (G.neighborFinset w ∩ Nb1.erase u₁) ∪ M := fun y' hy' => by
                have hySW : y' ∈ S_W := hW_nbr w hwW hy'
                by_cases hyNb : y' ∈ Nb1
                · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy', Finset.mem_erase.mpr
                    ⟨fun h => hwu (h ▸ (G.mem_neighborFinset w y').mp hy').symm, hyNb⟩⟩)
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hySW, hyNb⟩)
              have hdw := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdw
              have h1' := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
              have h2' : (Nb1.erase u₁ \ G.neighborFinset w).card =
                  (Nb1.erase u₁).card - (G.neighborFinset w ∩ Nb1.erase u₁).card := by rw [Finset.card_sdiff]
              have her : (Nb1.erase u₁).card = Nb1.card - 1 := Finset.card_erase_of_mem hu₁Nb1
              have hle_er : (G.neighborFinset w ∩ Nb1.erase u₁).card ≤ (Nb1.erase u₁).card :=
                Finset.card_le_card Finset.inter_subset_right
              omega
            let P2' := (Nb1.erase u₁).powersetCard 2
            have hBP2 : (P2'.filter (fun U0 => ∃ w ∈ B1, ∀ u ∈ U0, ¬ G.Adj u w)).card ≤ B1.card := by
              have hsum : ∑ U0 ∈ P2', (B1.filter (fun w => ∀ u ∈ U0, ¬ G.Adj u w)).card ≤ B1.card := by
                have h1' : ∀ U0 ∈ P2', (B1.filter (fun w => ∀ u ∈ U0, ¬ G.Adj u w)).card =
                    ∑ w ∈ B1, if U0 ⊆ (Nb1.erase u₁) \ G.neighborFinset w then 1 else 0 := fun U0 hU0 => by
                  have hUsub := (Finset.mem_powersetCard.mp hU0).1
                  rw [Finset.card_filter]; refine Finset.sum_congr rfl fun w _ => ?_
                  have hiff : (∀ u ∈ U0, ¬ G.Adj u w) ↔ U0 ⊆ (Nb1.erase u₁) \ G.neighborFinset w :=
                    ⟨fun h u hu => Finset.mem_sdiff.mpr ⟨hUsub hu, fun hwu => h u hu ((G.mem_neighborFinset w u).mp hwu).symm⟩,
                     fun h u hu hwu => (Finset.mem_sdiff.mp (h hu)).2 ((G.mem_neighborFinset w u).mpr hwu.symm)⟩
                  simp [hiff]
                rw [Finset.sum_congr rfl h1', Finset.sum_comm]
                calc ∑ w ∈ B1, ∑ U0 ∈ P2', (if U0 ⊆ (Nb1.erase u₁) \ G.neighborFinset w then 1 else 0)
                    = ∑ w ∈ B1, (((Nb1.erase u₁) \ G.neighborFinset w).powersetCard 2).card := by
                      refine Finset.sum_congr rfl fun w _ => ?_
                      have h2' : ((Nb1.erase u₁) \ G.neighborFinset w).powersetCard 2 =
                          P2'.filter (fun U0 => U0 ⊆ (Nb1.erase u₁) \ G.neighborFinset w) := by
                        ext U0; simp only [P2', Finset.mem_powersetCard, Finset.mem_filter]
                        exact ⟨fun ⟨hs, hc⟩ => ⟨⟨hs.trans Finset.sdiff_subset, hc⟩, hs⟩, fun ⟨⟨_, hc⟩, hs⟩ => ⟨hs, hc⟩⟩
                      rw [h2', Finset.card_filter]
                  _ = ∑ w ∈ B1, Nat.choose ((Nb1.erase u₁) \ G.neighborFinset w).card 2 :=
                      Finset.sum_congr rfl fun w _ => Finset.card_powersetCard 2 _
                  _ ≤ ∑ _w ∈ B1, Nat.choose 2 2 :=
                      Finset.sum_le_sum fun w hw => Nat.choose_le_choose 2 (hmissB1 w hw)
                  _ = B1.card := by simp
              have hsub : P2'.filter (fun U0 => ∃ w ∈ B1, ∀ u ∈ U0, ¬ G.Adj u w) =
                  P2'.filter (fun U0 => 1 ≤ (B1.filter (fun w => ∀ u ∈ U0, ¬ G.Adj u w)).card) := by
                ext U0; simp only [Finset.mem_filter, Finset.one_le_card, Finset.Nonempty]
              rw [hsub]
              calc (P2'.filter (fun U0 => 1 ≤ (B1.filter (fun w => ∀ u ∈ U0, ¬ G.Adj u w)).card)).card
                  = ∑ _U0 ∈ P2'.filter (fun U0 => 1 ≤ (B1.filter (fun w => ∀ u ∈ U0, ¬ G.Adj u w)).card), 1 := by simp
                _ ≤ ∑ U0 ∈ P2'.filter (fun U0 => 1 ≤ (B1.filter (fun w => ∀ u ∈ U0, ¬ G.Adj u w)).card),
                      (B1.filter (fun w => ∀ u ∈ U0, ¬ G.Adj u w)).card :=
                    Finset.sum_le_sum fun U0 hU0 => (Finset.mem_filter.mp hU0).2
                _ ≤ ∑ U0 ∈ P2', (B1.filter (fun w => ∀ u ∈ U0, ¬ G.Adj u w)).card :=
                    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
                _ ≤ B1.card := hsum
            let BadZ1 := P2'.filter (fun U0 => ¬ G.Adj u₁ z ∧ ∀ u ∈ U0, ¬ G.Adj u z)
            have hBadZ1_le : BadZ1.card ≤ if s = 9 then 1 else 3 := by
              by_cases huz : G.Adj u₁ z
              · have : BadZ1 = ∅ := by ext U0; simp [BadZ1, huz]
                rw [this, Finset.card_empty]; split_ifs <;> omega
              · have hz_miss_er : ((Nb1.erase u₁) \ G.neighborFinset z).card ≤ s - 7 := by
                  have hu1_in : u₁ ∈ Nb1 \ G.neighborFinset z :=
                    Finset.mem_sdiff.mpr ⟨hu₁Nb1, fun h => huz ((G.mem_neighborFinset z u₁).mp h).symm⟩
                  have hsub : (Nb1.erase u₁) \ G.neighborFinset z ⊆ (Nb1 \ G.neighborFinset z).erase u₁ := by
                    intro w hw; obtain ⟨hwe, hnm⟩ := Finset.mem_sdiff.mp hw
                    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hwe).1, Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hwe).2, hnm⟩⟩
                  have h1' := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hu1_in)
                  omega
                have hsub : BadZ1 ⊆ ((Nb1.erase u₁) \ G.neighborFinset z).powersetCard 2 := fun U0 hU => by
                  obtain ⟨hU0, _, hno⟩ := Finset.mem_filter.mp hU
                  obtain ⟨hUsub, hUc⟩ := Finset.mem_powersetCard.mp hU0
                  exact Finset.mem_powersetCard.mpr ⟨fun u hu => Finset.mem_sdiff.mpr ⟨hUsub hu,
                    fun hzu => hno u hu ((G.mem_neighborFinset z u).mp hzu).symm⟩, hUc⟩
                have h1' := (Finset.card_le_card hsub).trans_eq (Finset.card_powersetCard 2 _)
                have h2' := h1'.trans (Nat.choose_le_choose 2 hz_miss_er)
                rcases hs910 with rfl | rfl
                · exact h2'.trans (by decide)
                · exact h2'.trans (by decide)
            have hBadW1_sub : BadW1 ⊆ P2'.filter (fun U0 => ∃ w ∈ B1, ∀ u ∈ U0, ¬ G.Adj u w) ∪ BadZ1 := by
              intro U0 hU0
              obtain ⟨hUP2, w, hwW, hno⟩ := Finset.mem_filter.mp hU0
              by_cases hwz : w = z
              · subst hwz
                exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hUP2,
                  hno u₁ (Finset.mem_insert_self _ _), fun u hu => hno u (Finset.mem_insert_of_mem hu)⟩)
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hUP2, w,
                  Finset.mem_filter.mpr ⟨hwW, hwz, hno u₁ (Finset.mem_insert_self _ _)⟩,
                  fun u hu => hno u (Finset.mem_insert_of_mem hu)⟩)
            have h1' := (Finset.card_le_card hBadW1_sub).trans (Finset.card_union_le _ _)
            split_ifs at hBadZ1_le ⊢ <;> omega
          have hP2'_ge : Nat.choose (s - 1) 2 ≤ ((Nb1.erase u₁).powersetCard 2).card := by
            rw [Finset.card_powersetCard, Finset.card_erase_of_mem hu₁Nb1]
            exact Nat.choose_le_choose 2 (by omega)
          have hP2'_gt : BadW1.card < ((Nb1.erase u₁).powersetCard 2).card := by
            rcases hs910 with rfl | rfl
            · have hc82 : Nat.choose 8 2 = 28 := by decide
              rw [hc82] at hP2'_ge
              have h9 : BadW1.card ≤ 4 := by simpa using hBadW1_le
              omega
            · have hc92 : Nat.choose 9 2 = 36 := by decide
              rw [hc92] at hP2'_ge
              have h10 : BadW1.card ≤ 6 := by simpa using hBadW1_le
              omega
          have hsub_bw1 : BadW1 ⊆ (Nb1.erase u₁).powersetCard 2 := Finset.filter_subset _ _
          have hdiff1_pos : 0 < ((Nb1.erase u₁).powersetCard 2 \ BadW1).card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_bw1]; omega
          obtain ⟨U0, hU0⟩ := Finset.card_pos.mp hdiff1_pos
          obtain ⟨hU0_mem, hU0_notBad⟩ := Finset.mem_sdiff.mp hU0
          obtain ⟨hU0_sub, hU0_card⟩ := Finset.mem_powersetCard.mp hU0_mem
          have hu₁_not_U0 : u₁ ∉ U0 := fun h => (Finset.mem_erase.mp (hU0_sub h)).1 rfl
          have hUdomW : ∀ w ∈ W, ∃ u ∈ insert u₁ U0, G.Adj u w := fun w hwW => by
            by_contra hno; push Not at hno
            exact hU0_notBad (Finset.mem_filter.mpr ⟨hU0_mem, w, hwW, hno⟩)
          let D := insert y (insert b₁ (insert u₁ U0))
          have hD_card : D.card ≤ 5 := by
            dsimp only [D]; have h1' := Finset.card_insert_le y (insert b₁ (insert u₁ U0))
            have h2' := Finset.card_insert_le b₁ (insert u₁ U0)
            have h3' := Finset.card_insert_le u₁ U0; omega
          have hU_sub : insert u₁ U0 ⊆ Nb1 := Finset.insert_subset hu₁Nb1 (hU0_sub.trans (Finset.erase_subset _ _))
          have hD_conn : (G.induce (D : Set V)).Connected :=
            connected_insert_of_adj G (insert b₁ (insert u₁ U0))
              (connected_insert_star G b₁ (insert u₁ U0) fun w hw => (G.mem_neighborFinset b₁ w).mp (hU_sub hw))
              y u₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hyu₁.symm
          let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
          have hR_sub : R ⊆ RemY := fun v hv => by
            have hvnotD := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
            have hvno := (Finset.mem_filter.mp hv).2
            refine Finset.mem_sdiff.mpr ⟨?_, fun hvCov => ?_⟩
            · by_cases hvW : v ∈ W
              · obtain ⟨u, huU, huv⟩ := hUdomW v hvW
                exact absurd huv (hvno u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)))
              · by_cases hvSW : v ∈ S_W
                · by_cases hvNb : v ∈ Nb1
                  · exact absurd ((G.mem_neighborFinset b₁ v).mp hvNb)
                      (hvno b₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
                  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNb⟩)
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                    fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩)
            · rcases Finset.mem_insert.mp hvCov with hvy | hvN
              · exact hvnotD (hvy ▸ Finset.mem_insert_self _ _)
              · exact hvno y (Finset.mem_insert_self _ _) ((G.mem_neighborFinset y v).mp (Finset.mem_inter.mp hvN).1)
          have hR_le : R.card ≤ s - 6 := (Finset.card_le_card hR_sub).trans hRemY_card
          have habs := cds_absorption G hConn D ⟨y, Finset.mem_insert_self _ _⟩ hD_conn
          have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by
            clear hRem_exact hmiss_eq hRem_le hCov_ge hmiss_lo
            rcases hs910 with rfl | rfl <;> omega
          have h2s_le : 2 * (s : ℝ) ≤ Ls G := by
            have h1 : ((2 * s : ℕ) : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) := Nat.cast_le.mpr h2s
            have h1' : 2 * (s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) := by push_cast at h1; linarith
            exact h1'.trans habs
          exact absurd hLs (not_lt_of_ge h2s_le)
        -- `hy_miss : ((Nb1.erase u₀) \ G.neighborFinset y).card ≤ s - 2`
        let BadY := ((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∀ u ∈ U0, ¬ G.Adj u y)
        have hBadY_sub : BadY ⊆ ((Nb1.erase u₀) \ G.neighborFinset y).powersetCard 2 := fun U0 hU => by
          obtain ⟨hU0, hno⟩ := Finset.mem_filter.mp hU
          obtain ⟨hUsub, hUc⟩ := Finset.mem_powersetCard.mp hU0
          exact Finset.mem_powersetCard.mpr ⟨fun u hu => Finset.mem_sdiff.mpr ⟨hUsub hu,
            fun hyu => hno u hu ((G.mem_neighborFinset y u).mp hyu).symm⟩, hUc⟩
        have hBadY_le : BadY.card ≤ Nat.choose (s - 2) 2 :=
          ((Finset.card_le_card hBadY_sub).trans_eq (Finset.card_powersetCard 2 _)).trans
            (Nat.choose_le_choose 2 hy_miss)
        have hlt_tot : (BadW ∪ BadY).card < ((Nb1.erase u₀).powersetCard 2).card := by
          have h1 := Finset.card_union_le BadW BadY
          rcases hs910 with rfl | rfl
          · have hc72 : Nat.choose 7 2 = 21 := by decide
            have hc82 : Nat.choose 8 2 = 28 := by decide
            rw [hc72] at hBadY_le; rw [hc82] at hP2_ge
            have hbw : BadW.card ≤ 4 := by simpa using hBadW_le
            omega
          · have hc82 : Nat.choose 8 2 = 28 := by decide
            have hc92 : Nat.choose 9 2 = 36 := by decide
            rw [hc82] at hBadY_le; rw [hc92] at hP2_ge
            have hbw : BadW.card ≤ 6 := by simpa using hBadW_le
            omega
        have hsub_tot : BadW ∪ BadY ⊆ (Nb1.erase u₀).powersetCard 2 :=
          Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hdiff_tot_pos : 0 < ((Nb1.erase u₀).powersetCard 2 \ (BadW ∪ BadY)).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_tot]
          omega
        obtain ⟨U0, hU0⟩ := Finset.card_pos.mp hdiff_tot_pos
        obtain ⟨hU0_mem, hU0_not⟩ := Finset.mem_sdiff.mp hU0
        obtain ⟨hU0_sub, hU0_card⟩ := Finset.mem_powersetCard.mp hU0_mem
        have hu₀_not_U0 : u₀ ∉ U0 := fun h => (Finset.mem_erase.mp (hU0_sub h)).1 rfl
        have hUdomW : ∀ w ∈ W, ∃ u ∈ insert u₀ U0, G.Adj u w := fun w hwW => by
          by_contra hno; push Not at hno
          exact hU0_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hU0_mem, w, hwW, hno⟩))
        have hUdomY : ∃ u ∈ insert u₀ U0, G.Adj u y := by
          by_contra hno; push Not at hno
          exact hU0_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hU0_mem,
            fun u hu => hno u (Finset.mem_insert_of_mem hu)⟩))
        exact hClose_D5 (insert u₀ U0) (Finset.insert_subset hu₀Nb1 (hU0_sub.trans (Finset.erase_subset _ _)))
          (Finset.mem_insert_self _ _) (by rw [Finset.card_insert_of_notMem hu₀_not_U0, hU0_card])
          hUdomW ⟨{y}, Finset.singleton_subset_iff.mpr hyRem, fun v hv => by
            rw [Finset.mem_singleton.mp hv]; exact hUdomY, by simp; omega⟩
    · -- `Nb1 ∩ G.neighborFinset x₀ = ∅`: shortest walk from `x₀` to `Nb1 ∪ W`!
      rw [Finset.not_nonempty_iff_eq_empty] at hx₀_Nb1
      have hx₀_noNb1 : ∀ u ∈ Nb1, ¬ G.Adj x₀ u := fun u hu hxu => by
        have : u ∈ Nb1 ∩ G.neighborFinset x₀ := Finset.mem_inter.mpr ⟨hu, (G.mem_neighborFinset x₀ u).mpr hxu⟩
        rw [hx₀_Nb1] at this; exact Finset.notMem_empty _ this
      have hx₀_all_TM : G.neighborFinset x₀ ⊆ T ∪ M := fun w hw => by
        have hxw := (G.mem_neighborFinset x₀ w).mp hw
        by_cases hwW : w ∈ W
        · exact absurd hxw (hT_no_W x₀ hx₀T w hwW)
        · by_cases hwSW : w ∈ S_W
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwSW, fun h => hx₀_noNb1 w h hxw⟩)
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
              fun h => (Finset.mem_union.mp h).elim hwW hwSW⟩)
      have hRem_le_s7 : Rem.card ≤ s - 7 := by
        have hdeg := hrest x₀ (fun h => hz_not_T (h ▸ hx₀T))
        rw [← G.card_neighborFinset_eq_degree] at hdeg
        have hCov_eq : insert x₀ (G.neighborFinset x₀ ∩ (T ∪ M)) = insert x₀ (G.neighborFinset x₀) := by
          rw [Finset.inter_eq_left.mpr hx₀_all_TM]
        have hx0_not : x₀ ∉ G.neighborFinset x₀ := fun h => G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp h)
        have hc : (insert x₀ (G.neighborFinset x₀)).card = (G.neighborFinset x₀).card + 1 :=
          Finset.card_insert_of_notMem hx0_not
        have hRem_eq : Rem.card = (T ∪ M).card - (insert x₀ (G.neighborFinset x₀ ∩ (T ∪ M))).card := hRem_card
        rw [hCov_eq] at hRem_eq
        clear hClose_Rem_s7
        omega
      exact hClose_Rem_s7 x₀ hx₀T hRem_le_s7 hx₀_noNb1

/-- **Closes `Δ = s - 1` for `s ∈ {9, 10}` when `G.degree z = s - 1`** (`d_z = 8` for `s=9`, `d_z = 9` for `s=10`). -/
theorem delZ_joinK1_dz_eq_s_sub1 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ} (hs910 : s = 9 ∨ s = 10)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z = s - 1)
    (hn : Fintype.card V = 3 * s - 1)
    (htough : IsOneTough (G.induce {v : V | v ≠ z}))
    (hLs : Ls G < 2 * (s : ℝ)) :
    IsTraceable G := by
  classical
  by_contra hnotT
  let H := JoinK1 G
  have htoughH : IsOneTough H := joinK1_isOneTough_of_delZ G hConn z (by omega) htough
  have hcardH : Fintype.card (Option V) = 3 * s := by
    rw [Fintype.card_option, hn]; omega
  have hminH : ∀ v : Option V, s ≤ H.degree v := fun v => by
    cases v with
    | none =>
      rw [← H.card_neighborFinset_eq_degree]
      have hsub : Finset.univ.erase (none : Option V) ⊆ H.neighborFinset none := fun w hw => by
        have hne := (Finset.mem_erase.mp hw).1
        cases w with
        | none => exact absurd rfl hne
        | some x => simp [H, JoinK1]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardH] at hle
      omega
    | some x =>
      rw [← H.card_neighborFinset_eq_degree]
      have hsub : insert (none : Option V) ((G.neighborFinset x).image some) ⊆ H.neighborFinset (some x) := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · simp [H, JoinK1]
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw'
          exact (H.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset x y).mp hy)
      have hnot : (none : Option V) ∉ (G.neighborFinset x).image some := by simp
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj h),
          G.card_neighborFinset_eq_degree] at hle
      by_cases hxz : x = z
      · subst hxz; omega
      · have := hrest x hxz; omega
  have hsigma3 : ∀ x y w : Option V, x ≠ y → x ≠ w → y ≠ w →
      ¬ H.Adj x y → ¬ H.Adj x w → ¬ H.Adj y w →
      3 * s ≤ H.degree x + H.degree y + H.degree w := fun x y w _ _ _ _ _ _ => by
    have := hminH x; have := hminH y; have := hminH w; omega
  have hcyc3 : ∃ ℓ : ℕ, 3 ≤ ℓ ∧ Nonempty (CycleVec H ℓ) :=
    exists_cycle_of_minDeg_ge2 H (fun v => by have := hminH v; omega)
  obtain ⟨ℓ, C₀, hmax⟩ := exists_max_cycleVec H hcyc3
  have hℓ_le : ℓ ≤ Fintype.card (Option V) := by
    have hc := Finset.card_le_card (Finset.subset_univ C₀.verts)
    rwa [C₀.card_verts, Finset.card_univ] at hc
  have hℓ_lt : ℓ < Fintype.card (Option V) := by
    by_contra hge
    have hℓ_eq : ℓ = Fintype.card (Option V) := by omega
    exact hnotT (isTraceable_of_hamCycle_joinK1 G (hℓ_eq ▸ C₀))
  have hdom_all : ∀ C : CycleVec H ℓ, ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ H.Adj x y := fun C x hx y hy =>
    bmsv_theorem5 H htoughH (fun a b c h1 h2 h3 h4 h5 h6 => (by omega : Fintype.card (Option V) ≤ _).trans (hsigma3 a b c h1 h2 h3 h4 h5 h6)) C hmax x y hx hy
  have hseed : ∃ (C : CycleVec H ℓ) (v : Option V), v ∉ C.verts ∧ 3 * s ≤ 3 * H.degree v := by
    obtain ⟨v, hv⟩ : ∃ v : Option V, v ∉ C₀.verts := by
      by_contra hall; push Not at hall
      have hc := congrArg Finset.card (Finset.eq_univ_iff_forall.mpr hall)
      rw [C₀.card_verts, Finset.card_univ] at hc; omega
    exact ⟨C₀, v, hv, by have := hminH v; omega⟩
  obtain ⟨I, hI_indep, hI_card, hNI_card⟩ :=
    hoa_theorem1 H htoughH hmax hdom_all hℓ_lt (by omega : Fintype.card (Option V) ≤ 3 * s) hsigma3 hseed
  rw [hcardH] at hI_card hℓ_lt
  let N_I : Finset (Option V) := Finset.univ.filter (fun w : Option V => ∃ x ∈ I, H.Adj x w)
  change 2 * N_I.card + 2 ≤ ℓ at hNI_card
  have hnone_not_I : (none : Option V) ∉ I := fun hnone => by
    have hI_ge5 : 5 ≤ I.card := by omega
    obtain ⟨x, hxI, hx_ne⟩ := Finset.exists_mem_ne (by omega : 1 < I.card) (none : Option V)
    exact hI_indep none hnone x hxI (by cases x with | none => exact absurd rfl hx_ne | some v => simp [H, JoinK1])
  have hnone_in_NI : (none : Option V) ∈ N_I := by
    obtain ⟨x, hxI⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxI, ?_⟩
    cases hx : x with
    | none => exact absurd (hx ▸ hxI) hnone_not_I
    | some v => simp [H, JoinK1]
  let W : Finset V := I.filterMap id (fun a b h => by cases a <;> cases b <;> simp_all)
  let S_W : Finset V := N_I.filterMap id (fun a b h => by cases a <;> cases b <;> simp_all)
  have hW_iff : ∀ v : V, v ∈ W ↔ (some v : Option V) ∈ I := fun v => by simp [W]
  have hSW_iff : ∀ v : V, v ∈ S_W ↔ (some v : Option V) ∈ N_I := fun v => by simp [S_W]
  have hW_card : W.card = I.card := by
    have hsub : I = W.image some := by
      ext x; cases x with
      | none => simp [hnone_not_I]
      | some v => simp [hW_iff]
    rw [hsub, Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj h)]
  have hSW_card : S_W.card + 1 = N_I.card := by
    have hsub : N_I = insert (none : Option V) (S_W.image some) := by
      ext x; cases x with
      | none => simp [hnone_in_NI]
      | some v => simp [hSW_iff]
    have hnot : (none : Option V) ∉ S_W.image some := by simp
    rw [hsub, Finset.card_insert_of_notMem hnot,
        Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj h)]
  have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
  have hdisj : Disjoint W S_W := Finset.disjoint_left.mpr fun x hxW hxSW => by
    obtain ⟨y, hyI, hyx⟩ := (Finset.mem_filter.mp ((hSW_iff x).mp hxSW)).2
    exact hI_indep y hyI (some x) ((hW_iff x).mp hxW) hyx
  have hW_nbr : ∀ w ∈ W, G.neighborFinset w ⊆ S_W := fun w hwW u hu => by
    rw [hSW_iff]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, some w, (hW_iff w).mp hwW, (G.mem_neighborFinset w u).mp hu⟩
  have h2NI : 2 * N_I.card ≤ 3 * s - 3 := by omega
  have hSW_ub : 2 * S_W.card + 4 ≤ 3 * s - 1 := by omega
  by_cases hzW : z ∈ W
  · have hzSW : z ∉ S_W := Finset.disjoint_left.mp hdisj hzW
    let W' := W.erase z
    have hW'disj : Disjoint W' S_W := hdisj.mono_left (Finset.erase_subset _ _)
    have hzW' : z ∉ W' := Finset.notMem_erase z W
    have hW'_nbr : ∀ w ∈ W', (G.neighborFinset w).erase z ⊆ S_W := fun w hw =>
      (Finset.erase_subset z _).trans (hW_nbr w (Finset.mem_erase.mp hw).2)
    have hW'card_eq : W'.card = W.card - 1 := Finset.card_erase_of_mem hzW
    by_cases hbig : 5 ≤ W'.card ∨ S_W.card ≤ s + 1
    · have hW'ne : W'.Nonempty := Finset.card_pos.mp (by omega)
      have hSW_lb : s - 1 ≤ S_W.card := by
        obtain ⟨b, hbW'⟩ := hW'ne
        have hbz : b ≠ z := (Finset.mem_erase.mp hbW').1
        have hbW : b ∈ W := (Finset.mem_erase.mp hbW').2
        have h1 : s ≤ (G.neighborFinset b).card := by rw [G.card_neighborFinset_eq_degree]; exact hrest b hbz
        have h2 := Finset.card_le_card (hW_nbr b hbW)
        omega
      have hW'4 : 4 ≤ W'.card := by
        have hI5 : 5 ≤ I.card := by omega
        omega
      have hW'5_if : (s = 10 ∧ S_W.card = 12 ∨ s = 9 ∧ S_W.card = 11) → 5 ≤ W'.card := by
        intro h; rcases hbig with h5 | hle
        · exact h5
        · rcases h with ⟨hs_eq, hsw_eq⟩ | ⟨hs_eq, hsw_eq⟩ <;> omega
      rcases hs910 with rfl | rfl
      · exact delZ_absurd_of_hoa_window_s7to9_s_sub1 G hConn z
          (by omega) (by omega) hn hrest hLs W' S_W hW'ne hW'disj hzW' hzSW hW'_nbr
          (by omega) hSW_ub (fun h => hW'5_if (Or.inr (by
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
            · omega
            · omega
            · exact ⟨rfl, h2⟩)))
      · exact delZ_absurd_of_hoa_window_s10 G hConn z (Δ := 9)
          (by omega) (by omega) (by omega) hrest hLs W' S_W hW'ne hW'disj hzW' hzSW hW'_nbr
          (by omega) hSW_ub (fun _ h => hW'5_if (Or.inl ⟨rfl, by omega⟩))
    · push Not at hbig
      have hW5 : W.card = 5 := by omega
      have hSW_eq : S_W.card = s + 2 := by
        have hSW_lb : s - 1 ≤ S_W.card := by
          obtain ⟨b, hbW'⟩ := Finset.card_pos.mp (by omega : 0 < W'.card)
          have hbz : b ≠ z := (Finset.mem_erase.mp hbW').1
          have hbW : b ∈ W := (Finset.mem_erase.mp hbW').2
          have h1 : s ≤ (G.neighborFinset b).card := by rw [G.card_neighborFinset_eq_degree]; exact hrest b hbz
          have h2 := Finset.card_le_card (hW_nbr b hbW)
          omega
        omega
      exact delZ_hoa_branchI_z_in_W G hConn z hs910 hrest (by omega) hn hLs W S_W hdisj hzW hzSW hW_nbr hW5 hSW_eq
  · let S_W' := S_W.erase z
    have hdisj' : Disjoint W S_W' := hdisj.mono_right (Finset.erase_subset _ _)
    have hzSW' : z ∉ S_W' := Finset.notMem_erase z S_W
    have hW_nbr' : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W' := fun w hw u hu =>
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1, hW_nbr w hw (Finset.mem_erase.mp hu).2⟩
    have hSW'_ub : 2 * S_W'.card + 4 ≤ 3 * s - 1 := by
      have hle : S_W'.card ≤ S_W.card := Finset.card_le_card (Finset.erase_subset z S_W)
      omega
    have hW5 : 5 ≤ W.card := by omega
    rcases hs910 with rfl | rfl
    · exact delZ_absurd_of_hoa_window_s7to9_s_sub1 G hConn z
        (by omega) (by omega) hn hrest hLs W S_W' hW_ne hdisj' hzW hzSW' hW_nbr'
        (by omega) hSW'_ub (fun _ => by omega)
    · exact delZ_absurd_of_hoa_window_s10 G hConn z (Δ := 9)
        (by omega) (by omega) (by omega) hrest hLs W S_W' hW_ne hdisj' hzW hzSW' hW_nbr'
        (by omega) hSW'_ub (fun _ _ => by omega)

end ZInW

end WOWII190
