import WOWII190.R38_S4_KCells13

/-!
# `R38_S4_KCells14.lean` — `s = 4`, `n = 11`, `|S| = 3`: the two remaining sub-cells

`n = 11`, `|S| = 3`, `T = S ∪ {z}` (`|T| = 4`), 4 fibres with `Σ |F_i| = 7`.
`R38_S4_KCells13` closed the sub-cell `(2,2,2,1)` (all fibres `≤ 2`).  This file closes the
two remaining sub-cells:

* `s4_tdisc_k3_n11_3211_contra` — fibre multiset `(3,2,1,1)` (all fibres `≤ 3`, some `= 3`):
  contradiction via the 3-vertex CDS `D = {a} ∪ H`, where `a` is a singleton fibre (hence
  adjacent to all of `T`) and `H ⊆ T` is a 2-subset chosen by the pigeonhole
  `s4y_two_subset_exists` to miss all `T ∖ N(w)` of the (at most 3) fibre vertices with
  `|N(w) ∩ T| = 2`.
* `s4_tdisc_k3_n11_4111_contra` — fibre multiset `(4,1,1,1)` (some fibre `≥ 4`): the three
  singleton fibres are adjacent to all of `T`, so `deg z = 3` and `N(z) = {a₁,a₂,a₃}`; hence
  the 4-fibre `Q` has no neighbour of `z`, so `N_T(q) = N_S(q) ≠ ∅`.  Split on
  `(A1) ∃ s ∈ S, ∀ q ∈ Q, N_S(q) ≠ {s}` (then `D = {a₁} ∪ (S ∖ {s})`);
  `(A2) ∀ s ∈ S, ∃ q ∈ Q, N_S(q) = {s}` (then `q₁` is adjacent to all of `Q ∖ {q₁}` and
  `D = {a₁, s₀, q₁}`).
* `s4_tdisc_k3_n11_contra` — the combined `n = 11`, `|S| = 3` closure: **`False`** from the
  socket hypotheses (plus `deg z < 4` for the `(4,1,1,1)` sub-cell).

All contradictions are with `Ls G < 8` via `delZ_s4_cds_contra` (`|D| ≤ 3 = 11 - 8`).
0 sorry, no `native_decide`, axioms ⊆ {propext, Classical.choice, Quot.sound}.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 0. Helpers -/

private lemma s4z_singleton_connected (G : SimpleGraph V) (a : V) :
    IsConnectedSet G {a} := by
  refine ⟨⟨a, Finset.mem_singleton_self a⟩, ?_⟩
  intro x hx y hy
  rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
  exact reachIn_refl (Finset.mem_singleton_self a)

/-- Fibre-vertex `T`-degree bound: `|F| + |N(v) ∩ T| ≥ 5` for `v ∉ T` in fibre `F`
(`deg v ≥ 4`, `N(v) ⊆ F ∪ T`, `v ∉ N(v)`).  Copy of the private `s4y_fiber_bound`. -/
private lemma s4z_fiber_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (v : V) (hvz : v ≠ z) (hvS : v ∉ S) :
    5 ≤ (delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩)).card
      + (G.neighborFinset v ∩ (S ∪ {z})).card := by
  classical
  set j : Fin (S.card + 1) := f ⟨v, hvz, hvS⟩ with hjdef
  have hmem : v ∈ delZ_s4_cutFiber z S f j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨hvz, hvS⟩, rfl⟩
  have hNsub : G.neighborFinset v ⊆ delZ_s4_cutFiber z S f j ∪ (S ∪ {z}) := by
    intro w hw
    have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    rcases delZ_s4_cutFiber_closed G z S f hno j v hmem w hadj with h | h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
  have hsubAB : G.neighborFinset v ⊆
      (G.neighborFinset v ∩ delZ_s4_cutFiber z S f j)
        ∪ (G.neighborFinset v ∩ (S ∪ {z})) := by
    intro w hw
    rcases Finset.mem_union.mp (hNsub hw) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, h⟩)
  have hAle : (G.neighborFinset v ∩ delZ_s4_cutFiber z S f j).card
      ≤ (delZ_s4_cutFiber z S f j).card - 1 := by
    have hsube : G.neighborFinset v ∩ delZ_s4_cutFiber z S f j
        ⊆ (delZ_s4_cutFiber z S f j).erase v := by
      intro x hx
      have hx1 := (Finset.mem_inter.mp hx).1
      have hx2 := (Finset.mem_inter.mp hx).2
      exact Finset.mem_erase.mpr
        ⟨fun h => G.loopless.irrefl v (h ▸ (G.mem_neighborFinset v x).mp hx1), hx2⟩
    calc (G.neighborFinset v ∩ delZ_s4_cutFiber z S f j).card
        ≤ ((delZ_s4_cutFiber z S f j).erase v).card := Finset.card_le_card hsube
      _ = (delZ_s4_cutFiber z S f j).card - 1 := Finset.card_erase_of_mem hmem
  have hfibpos : 1 ≤ (delZ_s4_cutFiber z S f j).card := Finset.card_pos.mpr ⟨v, hmem⟩
  have hdeg : 4 ≤ (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest v hvz
  have hcle : (G.neighborFinset v).card
      ≤ (G.neighborFinset v ∩ delZ_s4_cutFiber z S f j).card
        + (G.neighborFinset v ∩ (S ∪ {z})).card :=
    le_trans (Finset.card_le_card hsubAB) (Finset.card_union_le _ _)
  omega

/-- **Four-term pigeonhole (upper bound)**: if `g` has four positive values summing to `7`,
then `g i₀ ≤ 4`. -/
private lemma s4z_sum_le_of_others {α : Type*} [Fintype α] [DecidableEq α] (g : α → ℕ)
    (hcard : Fintype.card α = 4) (hpos : ∀ i, 1 ≤ g i) (i0 : α)
    (hs : ∑ i, g i = 7) : g i0 ≤ 4 := by
  have hsplit : ∑ i, g i = g i0 + ∑ i ∈ Finset.univ.erase i0, g i :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
  have hc : (Finset.univ.erase i0).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, hcard]
  have hge : 3 ≤ ∑ i ∈ Finset.univ.erase i0, g i := by
    calc 3 = ∑ _i ∈ Finset.univ.erase i0, (1 : ℕ) := by rw [Finset.sum_const, hc]; simp
      _ ≤ ∑ i ∈ Finset.univ.erase i0, g i := Finset.sum_le_sum fun i _ => hpos i
  omega

/-- **Four-term pigeonhole (uniqueness)**: if `g` has four positive values summing to `7`
and `g i₀ = 4`, then every other value equals `1`. -/
private lemma s4z_other_card_one {α : Type*} [Fintype α] [DecidableEq α] (g : α → ℕ)
    (hcard : Fintype.card α = 4) (hpos : ∀ i, 1 ≤ g i) (i0 : α)
    (hs : ∑ i, g i = 7) (hi0 : g i0 = 4) (i : α) (hne : i ≠ i0) : g i = 1 := by
  have hsplit : ∑ t, g t = g i0 + ∑ t ∈ Finset.univ.erase i0, g t :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
  have hmem : i ∈ Finset.univ.erase i0 :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
  have hsplit2 : ∑ t ∈ Finset.univ.erase i0, g t
      = g i + ∑ t ∈ (Finset.univ.erase i0).erase i, g t :=
    (Finset.add_sum_erase _ _ hmem).symm
  have hc2 : ((Finset.univ.erase i0).erase i).card = 2 := by
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ i0),
      Finset.card_univ, hcard]
  have hge : 2 ≤ ∑ t ∈ (Finset.univ.erase i0).erase i, g t := by
    calc 2 = ∑ _t ∈ (Finset.univ.erase i0).erase i, (1 : ℕ) := by
          rw [Finset.sum_const, hc2]; simp
      _ ≤ ∑ t ∈ (Finset.univ.erase i0).erase i, g t :=
          Finset.sum_le_sum fun t _ => hpos t
  have := hpos i
  omega

/-- **Four-term pigeonhole (lower bound)**: two distinct entries each `≥ 3` in a positive
4-tuple force sum `≥ 8`. -/
private lemma s4z_sum_bound_two {α : Type*} [Fintype α] [DecidableEq α] (g : α → ℕ)
    (hcard : Fintype.card α = 4) (hpos : ∀ i, 1 ≤ g i)
    (i j : α) (hij : i ≠ j) (hi : 3 ≤ g i) (hj : 3 ≤ g j) :
    8 ≤ ∑ t, g t := by
  have hsplit1 : ∑ t, g t = g i + ∑ t ∈ Finset.univ.erase i, g t :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hjm : j ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hsplit2 : ∑ t ∈ Finset.univ.erase i, g t
      = g j + ∑ t ∈ (Finset.univ.erase i).erase j, g t :=
    (Finset.add_sum_erase _ _ hjm).symm
  have hc : ((Finset.univ.erase i).erase j).card = 2 := by
    rw [Finset.card_erase_of_mem hjm, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, hcard]
  have hge : 2 ≤ ∑ t ∈ (Finset.univ.erase i).erase j, g t := by
    calc 2 = ∑ _t ∈ (Finset.univ.erase i).erase j, (1 : ℕ) := by
          rw [Finset.sum_const, hc]; simp
      _ ≤ ∑ t ∈ (Finset.univ.erase i).erase j, g t :=
          Finset.sum_le_sum fun t _ => hpos t
  omega

/-! ### 1. Sub-cell `(3,2,1,1)`: all fibres `≤ 3` and some fibre `= 3` -/

/-- **`n = 11`, `|S| = 3`, fibre multiset `(3,2,1,1)`**: contradiction via the CDS
`D = {a} ∪ H` (`a` a singleton fibre, `H` a 2-subset of `T` picked by `s4y_two_subset_exists`). -/
theorem s4_tdisc_k3_n11_3211_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hLs : Ls G < 8) (hn : Fintype.card V = 11)
    (S : Finset V) (hzS : z ∉ S) (hS3 : S.card = 3)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hle3 : ∀ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card ≤ 3)
    (hsome3 : ∃ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card = 3) : False := by
  classical
  have hTcard : (S ∪ {z}).card = 4 := by
    have hdisj : Disjoint S ({z} : Finset V) :=
      Finset.disjoint_left.mpr (fun x hx hxz => hzS (Finset.mem_singleton.mp hxz ▸ hx))
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, hS3]
  have hfib1 : ∀ i : Fin (S.card + 1), 1 ≤ (delZ_s4_cutFiber z S f i).card := fun i =>
    Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
  have hsum7 : ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card = 7 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    omega
  have hcard4 : Fintype.card (Fin (S.card + 1)) = 4 := by
    rw [Fintype.card_fin]; omega
  -- a singleton fibre exists
  have hex1 : ∃ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card = 1 := by
    by_contra hc
    push_neg at hc
    have hge2 : ∀ i : Fin (S.card + 1), 2 ≤ (delZ_s4_cutFiber z S f i).card := fun i => by
      have := hfib1 i; have := hc i; omega
    have hle : ∑ i : Fin (S.card + 1), (2 : ℕ)
        ≤ ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card :=
      Finset.sum_le_sum fun i _ => hge2 i
    have hcnt : ∑ _i : Fin (S.card + 1), (2 : ℕ) = 8 := by
      rw [Finset.sum_const, Finset.card_univ, hcard4]; simp
    omega
  obtain ⟨i0, hi0⟩ := hex1
  obtain ⟨a, haeq⟩ := Finset.card_eq_one.mp hi0
  have haF : a ∈ delZ_s4_cutFiber z S f i0 := by rw [haeq]; exact Finset.mem_singleton_self a
  have haT : ∀ t ∈ S ∪ {z}, G.Adj a t :=
    s4_tdisc_singleton_univ G z hrest S hzS f hno i0 a haeq hS3
  have haz : a ≠ z := fun h => delZ_s4_cutFiber_not_mem_z z S f i0 (h ▸ haF)
  have haS : a ∉ S := fun h =>
    Finset.disjoint_left.mp (delZ_s4_cutFiber_disjoint_S z S f i0) haF h
  -- the 3-fibre is unique
  obtain ⟨i3, hi3⟩ := hsome3
  have huniq3 : ∀ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card = 3 → i = i3 := by
    intro i hi
    by_contra hne
    have hle8 := s4z_sum_bound_two (fun i => (delZ_s4_cutFiber z S f i).card) hcard4 hfib1
      i i3 hne (by omega) (by omega)
    omega
  -- the "bad" vertices: `|N(w) ∩ T| = 2`, all inside the unique 3-fibre
  let badW : Finset V := Finset.univ.filter (fun w =>
    ∃ (_ : w ≠ z) (_ : w ∉ S), w ≠ a ∧ (G.neighborFinset w ∩ (S ∪ {z})).card = 2)
  let Cfun : V → Finset V := fun w => (S ∪ {z}) \ G.neighborFinset w
  let badF : Finset (Finset V) := badW.image Cfun
  have hbadW_sub : badW ⊆ delZ_s4_cutFiber z S f i3 := by
    intro w hw
    simp only [badW, Finset.mem_filter] at hw
    obtain ⟨_, hwz, hwS, hwa, hwc⟩ := hw
    have hmem : w ∈ delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, ⟨hwz, hwS⟩, rfl⟩
    have hb := s4z_fiber_bound G z hrest S hzS f hno w hwz hwS
    have hle := hle3 (f ⟨w, hwz, hwS⟩)
    have h3 : (delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩)).card = 3 := by omega
    have heq := huniq3 (f ⟨w, hwz, hwS⟩) h3
    rw [heq] at hmem
    exact hmem
  have hbadW_card : badW.card ≤ 3 := by
    calc badW.card ≤ (delZ_s4_cutFiber z S f i3).card := Finset.card_le_card hbadW_sub
      _ = 3 := hi3
  have hbadF_card : badF.card ≤ 3 := le_trans Finset.card_image_le hbadW_card
  have hbadF_sub : ∀ Cc ∈ badF, Cc ⊆ S ∪ {z} ∧ Cc.card = 2 := by
    intro Cc hCc
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hCc
    simp only [badW, Finset.mem_filter] at hw
    obtain ⟨_, hwz, hwS, hwa, hwc⟩ := hw
    refine ⟨Finset.sdiff_subset, ?_⟩
    show ((S ∪ {z}) \ G.neighborFinset w).card = 2
    have heq : (S ∪ {z}) \ G.neighborFinset w
        = (S ∪ {z}) \ (G.neighborFinset w ∩ (S ∪ {z})) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [heq, Finset.card_sdiff_of_subset Finset.inter_subset_right, hTcard, hwc]
  obtain ⟨H, hHT, hHcard, hHnot⟩ :=
    s4y_two_subset_exists (S ∪ {z}) hTcard badF hbadF_card hbadF_sub
  obtain ⟨h1, h2, h12, hHeq⟩ := Finset.card_eq_two.mp hHcard
  have h1H : h1 ∈ H := by rw [hHeq]; exact Finset.mem_insert_self _ _
  have h2H : h2 ∈ H := by
    rw [hHeq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have h1T : h1 ∈ S ∪ {z} := hHT h1H
  have h2T : h2 ∈ S ∪ {z} := hHT h2H
  have ha1 : G.Adj a h1 := haT h1 h1T
  have ha2 : G.Adj a h2 := haT h2 h2T
  let D : Finset V := insert h2 (insert h1 {a})
  have haD : a ∈ D :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self a))
  have h1D : h1 ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_self h1 {a})
  have h2D : h2 ∈ D := Finset.mem_insert_self h2 _
  have hDcard : D.card ≤ Fintype.card V - 8 := by
    have hA := Finset.card_insert_le h2 (insert h1 ({a} : Finset V))
    have hB := Finset.card_insert_le h1 ({a} : Finset V)
    simp only [Finset.card_singleton] at hB
    change (insert h2 (insert h1 {a}) : Finset V).card ≤ Fintype.card V - 8
    rw [hn]
    omega
  have hDconn : IsConnectedSet G D := by
    have h0 : IsConnectedSet G {a} := s4z_singleton_connected G a
    have h1' : IsConnectedSet G (insert h1 {a}) :=
      isConnectedSet_insert_of_adj G h0 (Finset.mem_singleton_self a) ha1.symm
    exact isConnectedSet_insert_of_adj G h1'
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self a)) ha2.symm
  have hDdom : IsDomSet G D := by
    intro w
    by_cases hwT : w ∈ S ∪ {z}
    · refine ⟨a, haD, ?_⟩
      show a ∈ closedN G w
      exact Finset.mem_insert_of_mem ((G.mem_neighborFinset w a).mpr (haT w hwT).symm)
    · by_cases hwa : w = a
      · refine ⟨a, haD, ?_⟩
        show a ∈ closedN G w
        rw [← hwa]
        exact Finset.mem_insert_self w _
      · have hwz : w ≠ z := fun h => hwT (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
        have hwS : w ∉ S := fun h => hwT (Finset.mem_union_left _ h)
        have hb := s4z_fiber_bound G z hrest S hzS f hno w hwz hwS
        have hle := hle3 (f ⟨w, hwz, hwS⟩)
        have hnt : 2 ≤ (G.neighborFinset w ∩ (S ∪ {z})).card := by omega
        have hex : ∃ t ∈ H, G.Adj w t := by
          by_cases hge3 : 3 ≤ (G.neighborFinset w ∩ (S ∪ {z})).card
          · by_contra hno'
            push_neg at hno'
            have hsub : G.neighborFinset w ∩ (S ∪ {z}) ⊆ (S ∪ {z}) \ H := by
              intro x hx
              obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
              exact Finset.mem_sdiff.mpr
                ⟨hx2, fun hxH => hno' x hxH ((G.mem_neighborFinset w x).mp hx1)⟩
            have hc : ((S ∪ {z}) \ H).card = 2 := by
              rw [Finset.card_sdiff_of_subset hHT, hTcard, hHcard]
            have := Finset.card_le_card hsub
            omega
          · have hwc : (G.neighborFinset w ∩ (S ∪ {z})).card = 2 := by omega
            have hwb : w ∈ badW := by
              simp only [badW, Finset.mem_filter]
              exact ⟨Finset.mem_univ w, hwz, hwS, hwa, hwc⟩
            have hCb : Cfun w ∈ badF := Finset.mem_image.mpr ⟨w, hwb, rfl⟩
            have hne : Cfun w ≠ H := fun h => hHnot (h ▸ hCb)
            by_contra hno'
            push_neg at hno'
            have hsubH : H ⊆ Cfun w := by
              intro x hxH
              show x ∈ (S ∪ {z}) \ G.neighborFinset w
              exact Finset.mem_sdiff.mpr
                ⟨hHT hxH, fun hxN => hno' x hxH ((G.mem_neighborFinset w x).mp hxN)⟩
            have hcardC : (Cfun w).card = 2 := by
              show ((S ∪ {z}) \ G.neighborFinset w).card = 2
              have heq : (S ∪ {z}) \ G.neighborFinset w
                  = (S ∪ {z}) \ (G.neighborFinset w ∩ (S ∪ {z})) := by
                ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
              rw [heq, Finset.card_sdiff_of_subset Finset.inter_subset_right, hTcard, hwc]
            have hEq : Cfun w = H :=
              (Finset.eq_of_subset_of_card_le hsubH (by rw [hcardC, hHcard])).symm
            exact hne hEq
        obtain ⟨t, htH, hwt⟩ := hex
        have htD : t ∈ D := by
          rw [hHeq] at htH
          rcases Finset.mem_insert.mp htH with h | h
          · rw [h]; exact h1D
          · rw [Finset.mem_singleton.mp h]; exact h2D
        exact ⟨t, htD, Finset.mem_insert_of_mem ((G.mem_neighborFinset w t).mpr hwt)⟩
  exact delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D hDcard hDconn hDdom

/-! ### 2. Sub-cell `(4,1,1,1)`: some fibre `≥ 4` -/

/-- **`n = 11`, `|S| = 3`, fibre multiset `(4,1,1,1)`**: contradiction via the two cases
`(A1)` `D = {a₁} ∪ (S ∖ {s})` and `(A2)` `D = {a₁, s₀, q₁}`. -/
theorem s4_tdisc_k3_n11_4111_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8) (hn : Fintype.card V = 11)
    (S : Finset V) (hzS : z ∉ S) (hS3 : S.card = 3)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (iQ : Fin (S.card + 1)) (hQ4 : 4 ≤ (delZ_s4_cutFiber z S f iQ).card) : False := by
  classical
  have hTcard : (S ∪ {z}).card = 4 := by
    have hdisj : Disjoint S ({z} : Finset V) :=
      Finset.disjoint_left.mpr (fun x hx hxz => hzS (Finset.mem_singleton.mp hxz ▸ hx))
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, hS3]
  have hfib1 : ∀ i : Fin (S.card + 1), 1 ≤ (delZ_s4_cutFiber z S f i).card := fun i =>
    Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
  have hsum7 : ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card = 7 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    omega
  have hcard4 : Fintype.card (Fin (S.card + 1)) = 4 := by
    rw [Fintype.card_fin]; omega
  have hQcard : (delZ_s4_cutFiber z S f iQ).card = 4 := by
    have hle := s4z_sum_le_of_others (fun i => (delZ_s4_cutFiber z S f i).card) hcard4
      hfib1 iQ hsum7
    omega
  have hOcard : (Finset.univ.erase iQ : Finset (Fin (S.card + 1))).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ iQ), Finset.card_univ, hcard4]
  obtain ⟨i1, i2, i3, h12, h13, h23, hOeq⟩ := Finset.card_eq_three.mp hOcard
  have hmemO : ∀ j : Fin (S.card + 1),
      j ∈ Finset.univ.erase iQ ↔ j = i1 ∨ j = i2 ∨ j = i3 := by
    intro j
    rw [hOeq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  have h1ne : i1 ≠ iQ := by
    intro h
    have hmem : i1 ∈ Finset.univ.erase iQ := by
      rw [hOeq]; exact Finset.mem_insert_self _ _
    exact (Finset.mem_erase.mp hmem).1 h
  have h2ne : i2 ≠ iQ := by
    intro h
    have hmem : i2 ∈ Finset.univ.erase iQ := by
      rw [hOeq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    exact (Finset.mem_erase.mp hmem).1 h
  have h3ne : i3 ≠ iQ := by
    intro h
    have hmem : i3 ∈ Finset.univ.erase iQ := by
      rw [hOeq]; exact Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact (Finset.mem_erase.mp hmem).1 h
  have hc1 : (delZ_s4_cutFiber z S f i1).card = 1 :=
    s4z_other_card_one (fun i => (delZ_s4_cutFiber z S f i).card) hcard4 hfib1 iQ hsum7
      hQcard i1 h1ne
  have hc2 : (delZ_s4_cutFiber z S f i2).card = 1 :=
    s4z_other_card_one (fun i => (delZ_s4_cutFiber z S f i).card) hcard4 hfib1 iQ hsum7
      hQcard i2 h2ne
  have hc3 : (delZ_s4_cutFiber z S f i3).card = 1 :=
    s4z_other_card_one (fun i => (delZ_s4_cutFiber z S f i).card) hcard4 hfib1 iQ hsum7
      hQcard i3 h3ne
  obtain ⟨a1, ha1eq⟩ := Finset.card_eq_one.mp hc1
  obtain ⟨a2, ha2eq⟩ := Finset.card_eq_one.mp hc2
  obtain ⟨a3, ha3eq⟩ := Finset.card_eq_one.mp hc3
  have ha1T : ∀ t ∈ S ∪ {z}, G.Adj a1 t :=
    s4_tdisc_singleton_univ G z hrest S hzS f hno i1 a1 ha1eq hS3
  have ha2T : ∀ t ∈ S ∪ {z}, G.Adj a2 t :=
    s4_tdisc_singleton_univ G z hrest S hzS f hno i2 a2 ha2eq hS3
  have ha3T : ∀ t ∈ S ∪ {z}, G.Adj a3 t :=
    s4_tdisc_singleton_univ G z hrest S hzS f hno i3 a3 ha3eq hS3
  have ha1Fi1 : a1 ∈ delZ_s4_cutFiber z S f i1 := by
    rw [ha1eq]; exact Finset.mem_singleton_self a1
  have ha2Fi2 : a2 ∈ delZ_s4_cutFiber z S f i2 := by
    rw [ha2eq]; exact Finset.mem_singleton_self a2
  have ha3Fi3 : a3 ∈ delZ_s4_cutFiber z S f i3 := by
    rw [ha3eq]; exact Finset.mem_singleton_self a3
  have hdisj : ∀ i j : Fin (S.card + 1), i ≠ j →
      Disjoint (delZ_s4_cutFiber z S f i) (delZ_s4_cutFiber z S f j) := fun i j hij =>
    delZ_s4_cutFiber_disjoint z S f (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hd12 : a1 ≠ a2 := by
    rintro h
    have hmem : a1 ∈ delZ_s4_cutFiber z S f i2 := h ▸ ha2Fi2
    exact Finset.disjoint_left.mp (hdisj i1 i2 h12) ha1Fi1 hmem
  have hd13 : a1 ≠ a3 := by
    rintro h
    have hmem : a1 ∈ delZ_s4_cutFiber z S f i3 := h ▸ ha3Fi3
    exact Finset.disjoint_left.mp (hdisj i1 i3 h13) ha1Fi1 hmem
  have hd23 : a2 ≠ a3 := by
    rintro h
    have hmem : a2 ∈ delZ_s4_cutFiber z S f i3 := h ▸ ha3Fi3
    exact Finset.disjoint_left.mp (hdisj i2 i3 h23) ha2Fi2 hmem
  -- `z` is adjacent to exactly `a1, a2, a3`
  have hzsub : ({a1, a2, a3} : Finset V) ⊆ G.neighborFinset z := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [G.mem_neighborFinset]
    rcases hx with rfl | rfl | rfl
    · exact (ha1T z (Finset.mem_union_right _ (Finset.mem_singleton_self z))).symm
    · exact (ha2T z (Finset.mem_union_right _ (Finset.mem_singleton_self z))).symm
    · exact (ha3T z (Finset.mem_union_right _ (Finset.mem_singleton_self z))).symm
  have hzcard : ({a1, a2, a3} : Finset V).card = 3 := by
    have h1 : a1 ∉ ({a2, a3} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hd12, hd13⟩
    have h2 : a2 ∉ ({a3} : Finset V) := by
      simp only [Finset.mem_singleton]; exact hd23
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_singleton]
  have hdegz : (G.neighborFinset z).card = 3 := by
    have h1 : 3 ≤ (G.neighborFinset z).card := by
      calc 3 = ({a1, a2, a3} : Finset V).card := hzcard.symm
        _ ≤ (G.neighborFinset z).card := Finset.card_le_card hzsub
    have h2 : (G.neighborFinset z).card = G.degree z := G.card_neighborFinset_eq_degree z
    omega
  have hNz : G.neighborFinset z = {a1, a2, a3} :=
    (Finset.eq_of_subset_of_card_le hzsub (by rw [hdegz, hzcard])).symm
  have hqz : ∀ q ∈ delZ_s4_cutFiber z S f iQ, ¬ G.Adj z q := by
    intro q hq hadj
    have hqN : q ∈ G.neighborFinset z := (G.mem_neighborFinset z q).mpr hadj
    rw [hNz] at hqN
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqN
    rcases hqN with h | h | h
    · have : q ∈ delZ_s4_cutFiber z S f i1 := h ▸ ha1Fi1
      exact Finset.disjoint_left.mp (hdisj iQ i1 (Ne.symm h1ne)) hq this
    · have : q ∈ delZ_s4_cutFiber z S f i2 := h ▸ ha2Fi2
      exact Finset.disjoint_left.mp (hdisj iQ i2 (Ne.symm h2ne)) hq this
    · have : q ∈ delZ_s4_cutFiber z S f i3 := h ▸ ha3Fi3
      exact Finset.disjoint_left.mp (hdisj iQ i3 (Ne.symm h3ne)) hq this
  -- every `q ∈ Q` has a neighbour in `S`
  have hqS : ∀ q ∈ delZ_s4_cutFiber z S f iQ, (G.neighborFinset q ∩ S).Nonempty := by
    intro q hq
    have hqz' : q ≠ z := by
      intro h; rw [h] at hq; exact delZ_s4_cutFiber_not_mem_z z S f iQ hq
    have hqS' : q ∉ S :=
      Finset.disjoint_left.mp (delZ_s4_cutFiber_disjoint_S z S f iQ) hq
    have hb := s4z_fiber_bound G z hrest S hzS f hno q hqz' hqS'
    obtain ⟨_, ⟨h1', h2'⟩, hfeq⟩ := Finset.mem_filter.mp hq
    have heq1 : (⟨q, hqz', hqS'⟩ : {w : V // w ≠ z ∧ w ∉ S}) = ⟨q, h1', h2'⟩ := rfl
    rw [heq1, hfeq] at hb
    have hnt : 1 ≤ (G.neighborFinset q ∩ (S ∪ {z})).card := by omega
    have heq : G.neighborFinset q ∩ S = G.neighborFinset q ∩ (S ∪ {z}) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
      constructor
      · intro h; exact ⟨h.1, Or.inl h.2⟩
      · rintro ⟨h1', h2' | h2'⟩
        · exact ⟨h1', h2'⟩
        · exfalso
          exact hqz q hq (h2' ▸ ((G.mem_neighborFinset q x).mp h1').symm)
    rw [heq]
    exact Finset.card_pos.mp (by omega)
  -- coverage of `V`
  have hcov : ∀ w : V, w ∈ S ∪ {z} ∨ w ∈ delZ_s4_cutFiber z S f iQ ∨ w = a1 ∨ w = a2 ∨ w = a3 := by
    intro w
    by_cases hwT : w ∈ S ∪ {z}
    · exact Or.inl hwT
    · have hwz : w ≠ z := fun h => hwT (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
      have hwS : w ∉ S := fun h => hwT (Finset.mem_union_left _ h)
      have hmem : w ∈ delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, ⟨hwz, hwS⟩, rfl⟩
      by_cases hj : f ⟨w, hwz, hwS⟩ = iQ
      · rw [hj] at hmem
        exact Or.inr (Or.inl hmem)
      · have hO : f ⟨w, hwz, hwS⟩ ∈ Finset.univ.erase iQ :=
          Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩
        rcases (hmemO _).mp hO with h | h | h
        · have hmem' : w ∈ delZ_s4_cutFiber z S f i1 := by rw [← h]; exact hmem
          rw [ha1eq] at hmem'
          exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mp hmem')))
        · have hmem' : w ∈ delZ_s4_cutFiber z S f i2 := by rw [← h]; exact hmem
          rw [ha2eq] at hmem'
          exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mp hmem'))))
        · have hmem' : w ∈ delZ_s4_cutFiber z S f i3 := by rw [← h]; exact hmem
          rw [ha3eq] at hmem'
          exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp hmem'))))
  -- Case split
  by_cases hA1 : ∃ s ∈ S,
      ∀ q ∈ delZ_s4_cutFiber z S f iQ, G.neighborFinset q ∩ S ≠ {s}
  · obtain ⟨s, hsS, hs⟩ := hA1
    have hSeseq : (S.erase s).card = 2 := by
      rw [Finset.card_erase_of_mem hsS, hS3]
    obtain ⟨u, v, huv, hSeuv⟩ := Finset.card_eq_two.mp hSeseq
    have huS : u ∈ S := by
      have h : u ∈ S.erase s := by rw [hSeuv]; exact Finset.mem_insert_self _ _
      exact (Finset.mem_erase.mp h).2
    have hvS : v ∈ S := by
      have h : v ∈ S.erase s := by
        rw [hSeuv]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact (Finset.mem_erase.mp h).2
    have huT : u ∈ S ∪ {z} := Finset.mem_union_left _ huS
    have hvT : v ∈ S ∪ {z} := Finset.mem_union_left _ hvS
    let D : Finset V := insert v (insert u {a1})
    have ha1D : a1 ∈ D :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self a1))
    have huD : u ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_self u {a1})
    have hvD : v ∈ D := Finset.mem_insert_self v _
    have hDcard : D.card ≤ Fintype.card V - 8 := by
      have hA := Finset.card_insert_le v (insert u ({a1} : Finset V))
      have hB := Finset.card_insert_le u ({a1} : Finset V)
      simp only [Finset.card_singleton] at hB
      change (insert v (insert u {a1}) : Finset V).card ≤ Fintype.card V - 8
      rw [hn]
      omega
    have hDconn : IsConnectedSet G D := by
      have h0 : IsConnectedSet G {a1} := s4z_singleton_connected G a1
      have h1' : IsConnectedSet G (insert u {a1}) :=
        isConnectedSet_insert_of_adj G h0 (Finset.mem_singleton_self a1)
          (ha1T u huT).symm
      exact isConnectedSet_insert_of_adj G h1'
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self a1)) (ha1T v hvT).symm
    have hDdom : IsDomSet G D := by
      intro w
      rcases hcov w with hwT | hwQ | hwa1 | hwa2 | hwa3
      · refine ⟨a1, ha1D, ?_⟩
        show a1 ∈ closedN G w
        exact Finset.mem_insert_of_mem ((G.mem_neighborFinset w a1).mpr (ha1T w hwT).symm)
      · have hne1 := hs w hwQ
        have hexdiff : ∃ x ∈ G.neighborFinset w ∩ S, x ≠ s := by
          by_contra hc
          push_neg at hc
          apply hne1
          ext x
          simp only [Finset.mem_singleton]
          constructor
          · intro hx; exact hc x hx
          · intro hx
            obtain ⟨t0, ht0⟩ := hqS w hwQ
            have h0 : t0 = s := hc t0 ht0
            rw [hx, ← h0]
            exact ht0
        obtain ⟨t, ht, hts⟩ := hexdiff
        have htS : t ∈ S := (Finset.mem_inter.mp ht).2
        have htN : t ∈ G.neighborFinset w := (Finset.mem_inter.mp ht).1
        have htD : t ∈ D := by
          have htE : t ∈ S.erase s := Finset.mem_erase.mpr ⟨hts, htS⟩
          rw [hSeuv] at htE
          rcases Finset.mem_insert.mp htE with h | h
          · rw [h]; exact huD
          · rw [Finset.mem_singleton.mp h]; exact hvD
        exact ⟨t, htD, Finset.mem_insert_of_mem htN⟩
      · rw [hwa1]
        exact ⟨a1, ha1D, Finset.mem_insert_self a1 _⟩
      · rw [hwa2]
        refine ⟨u, huD, ?_⟩
        show u ∈ closedN G a2
        exact Finset.mem_insert_of_mem ((G.mem_neighborFinset a2 u).mpr (ha2T u huT))
      · rw [hwa3]
        refine ⟨u, huD, ?_⟩
        show u ∈ closedN G a3
        exact Finset.mem_insert_of_mem ((G.mem_neighborFinset a3 u).mpr (ha3T u huT))
    exact delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D hDcard hDconn hDdom
  · push_neg at hA1
    -- Case A2: `∀ s ∈ S, ∃ q ∈ Q, N_S(q) = {s}`
    obtain ⟨s0, hs0⟩ := Finset.card_pos.mp (by rw [hS3]; omega)
    obtain ⟨q1, hq1Q, hq1S⟩ := hA1 s0 hs0
    have hq1z : q1 ≠ z := by
      intro h; rw [h] at hq1Q; exact delZ_s4_cutFiber_not_mem_z z S f iQ hq1Q
    have hq1Sz : q1 ∉ S :=
      Finset.disjoint_left.mp (delZ_s4_cutFiber_disjoint_S z S f iQ) hq1Q
    have hdeg4 : 4 ≤ (G.neighborFinset q1).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest q1 hq1z
    have hNsub : G.neighborFinset q1 ⊆ (delZ_s4_cutFiber z S f iQ).erase q1 ∪ S := by
      intro w hw
      have hadj : G.Adj q1 w := (G.mem_neighborFinset q1 w).mp hw
      rcases delZ_s4_cutFiber_closed G z S f hno iQ q1 hq1Q w hadj with h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr
          ⟨fun he => G.loopless.irrefl q1 (he ▸ hadj), h⟩)
      · exact Finset.mem_union_right _ h
      · exfalso
        exact hqz q1 hq1Q (h ▸ hadj.symm)
    have hcardE : ((delZ_s4_cutFiber z S f iQ).erase q1).card = 3 := by
      rw [Finset.card_erase_of_mem hq1Q, hQcard]
    have hBcard : (G.neighborFinset q1 ∩ S).card = 1 := by
      rw [hq1S]; simp
    have hsubAB : G.neighborFinset q1 ⊆
        (G.neighborFinset q1 ∩ (delZ_s4_cutFiber z S f iQ).erase q1)
          ∪ (G.neighborFinset q1 ∩ S) := by
      intro w hw
      rcases Finset.mem_union.mp (hNsub hw) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, h⟩)
    have hAle : (G.neighborFinset q1 ∩ (delZ_s4_cutFiber z S f iQ).erase q1).card ≤ 3 := by
      calc (G.neighborFinset q1 ∩ (delZ_s4_cutFiber z S f iQ).erase q1).card
            ≤ ((delZ_s4_cutFiber z S f iQ).erase q1).card :=
            Finset.card_le_card Finset.inter_subset_right
        _ = 3 := hcardE
    have hcle := le_trans (Finset.card_le_card hsubAB) (Finset.card_union_le _ _)
    have hAcard : (G.neighborFinset q1 ∩ (delZ_s4_cutFiber z S f iQ).erase q1).card = 3 := by
      omega
    have hAeq : (G.neighborFinset q1 ∩ (delZ_s4_cutFiber z S f iQ).erase q1)
        = (delZ_s4_cutFiber z S f iQ).erase q1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hAcard, hcardE])
    have hq1nbr : ∀ q ∈ (delZ_s4_cutFiber z S f iQ).erase q1, G.Adj q1 q := by
      intro q hq
      have hmem : q ∈ G.neighborFinset q1 ∩ (delZ_s4_cutFiber z S f iQ).erase q1 := by
        rw [hAeq]; exact hq
      exact (G.mem_neighborFinset q1 q).mp (Finset.mem_inter.mp hmem).1
    have hq1s0 : G.Adj q1 s0 := by
      have hmem : s0 ∈ G.neighborFinset q1 ∩ S := by
        rw [hq1S]; exact Finset.mem_singleton_self s0
      exact (G.mem_neighborFinset q1 s0).mp (Finset.mem_inter.mp hmem).1
    let D : Finset V := insert q1 (insert s0 {a1})
    have ha1D : a1 ∈ D :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self a1))
    have hs0D : s0 ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_self s0 {a1})
    have hq1D : q1 ∈ D := Finset.mem_insert_self q1 _
    have hDcard : D.card ≤ Fintype.card V - 8 := by
      have hA := Finset.card_insert_le q1 (insert s0 ({a1} : Finset V))
      have hB := Finset.card_insert_le s0 ({a1} : Finset V)
      simp only [Finset.card_singleton] at hB
      change (insert q1 (insert s0 {a1}) : Finset V).card ≤ Fintype.card V - 8
      rw [hn]
      omega
    have hDconn : IsConnectedSet G D := by
      have h0 : IsConnectedSet G {a1} := s4z_singleton_connected G a1
      have h1' : IsConnectedSet G (insert s0 {a1}) :=
        isConnectedSet_insert_of_adj G h0 (Finset.mem_singleton_self a1)
          (ha1T s0 (Finset.mem_union_left _ hs0)).symm
      exact isConnectedSet_insert_of_adj G h1'
        (Finset.mem_insert_self s0 {a1}) hq1s0
    have hDdom : IsDomSet G D := by
      intro w
      rcases hcov w with hwT | hwQ | hwa1 | hwa2 | hwa3
      · refine ⟨a1, ha1D, ?_⟩
        show a1 ∈ closedN G w
        exact Finset.mem_insert_of_mem ((G.mem_neighborFinset w a1).mpr (ha1T w hwT).symm)
      · by_cases hwq1 : w = q1
        · rw [hwq1]
          exact ⟨q1, hq1D, Finset.mem_insert_self q1 _⟩
        · have hne : w ∈ (delZ_s4_cutFiber z S f iQ).erase q1 :=
            Finset.mem_erase.mpr ⟨hwq1, hwQ⟩
          refine ⟨q1, hq1D, ?_⟩
          show q1 ∈ closedN G w
          exact Finset.mem_insert_of_mem
            ((G.mem_neighborFinset w q1).mpr (hq1nbr w hne).symm)
      · rw [hwa1]
        exact ⟨a1, ha1D, Finset.mem_insert_self a1 _⟩
      · rw [hwa2]
        refine ⟨s0, hs0D, ?_⟩
        show s0 ∈ closedN G a2
        exact Finset.mem_insert_of_mem
          ((G.mem_neighborFinset a2 s0).mpr (ha2T s0 (Finset.mem_union_left _ hs0)))
      · rw [hwa3]
        refine ⟨s0, hs0D, ?_⟩
        show s0 ∈ closedN G a3
        exact Finset.mem_insert_of_mem
          ((G.mem_neighborFinset a3 s0).mpr (ha3T s0 (Finset.mem_union_left _ hs0)))
    exact delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D hDcard hDconn hDdom

/-! ### 3. Combined `n = 11`, `|S| = 3` closure -/

/-- **`n = 11`, `|S| = 3` closure**: the socket hypotheses (with `deg z < 4`) are
inconsistent. -/
theorem s4_tdisc_k3_n11_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8) (hn : Fintype.card V = 11)
    (S : Finset V) (hzS : z ∉ S) (hS3 : S.card = 3)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) : False := by
  classical
  by_cases hle2 : ∀ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card ≤ 2
  · exact s4_tdisc_k3_n11_fib_le2_contra G z hrest hLs hn S hzS hS3 f hf hno hle2
  · push_neg at hle2
    obtain ⟨i, hi⟩ := hle2
    by_cases hbig : ∃ i : Fin (S.card + 1), 4 ≤ (delZ_s4_cutFiber z S f i).card
    · obtain ⟨iQ, hQ⟩ := hbig
      exact s4_tdisc_k3_n11_4111_contra G z hrest hdz hLs hn S hzS hS3 f hf hno iQ hQ
    · push_neg at hbig
      have hle3 : ∀ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card ≤ 3 :=
        fun i => by have h := hbig i; omega
      have hi3 : (delZ_s4_cutFiber z S f i).card = 3 := by
        have h := hle3 i
        omega
      exact s4_tdisc_k3_n11_3211_contra G z hrest hLs hn S hzS hS3 f hf hno hle3
        ⟨i, hi3⟩

/-! ### 4. Reduction of the remaining socket to a **3-star witness** -/

/-- **3-star absorption contradiction**: a vertex u with two distinct neighbours , w whose
3-star {u, v, w} has closed neighbourhood of size ≥ 11 contradicts Ls G < 8
(s4_star_contra with A = {v, w}). -/
theorem s4_tdisc_star3_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hLs : Ls G < 8) (hn11 : 11 ≤ Fintype.card V)
    (u v w : V) (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w)
    (hcard : 11 ≤ ((insert u (insert v ({w} : Finset V))).biUnion
      (fun x => closedN G x)).card) : False := by
  have hA : (insert v ({w} : Finset V)) ⊆ G.neighborFinset u := by
    intro x hx
    rw [G.mem_neighborFinset]
    rcases Finset.mem_insert.mp hx with h | h
    · rw [h]; exact huv
    · rw [Finset.mem_singleton.mp h]; exact huw
  have hAcard : (insert v ({w} : Finset V)).card ≤ 2 := by
    have h := Finset.card_insert_le v ({w} : Finset V)
    simp only [Finset.card_singleton] at h
    omega
  refine s4_star_contra G hConn hLs hn11 u (insert v {w}) hA hAcard ?_
  omega

/-- **hcore reduced to the 3-star witness**: if every hcore socket instance admits a
3-star {u, v, w} with |N[{u,v,w}]| ≥ 11, then hcore holds, hence (by
s4_tdisc_socket_of_core) so does the whole hTdisc socket. -/
theorem s4_tdisc_socket_of_star3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 16)
    (hLs : Ls G < 8)
    (hstar3 : ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      (∀ s ∈ S, ∃ w : V, w ≠ z ∧ w ∉ S ∧ G.Adj s w) →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) →
      ∃ (u v w : V), G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
        11 ≤ ((insert u (insert v ({w} : Finset V))).biUnion
          (fun x => closedN G x)).card) :
    ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → IsTraceable G := by
  refine s4_tdisc_socket_of_core G hConn z hrest hdz hn1 hn2 hLs ?_
  intro S hzS hS3 hfib f hf hno hTdisc
  obtain ⟨u, v, w, huv, huw, hvw, hcard⟩ := hstar3 S hzS hS3 hfib f hf hno hTdisc
  exact (s4_tdisc_star3_contra G hConn hLs hn1 u v w huv huw hvw hcard).elim

#check @WOWII190.s4_tdisc_k3_n11_3211_contra
#check @WOWII190.s4_tdisc_k3_n11_4111_contra
#check @WOWII190.s4_tdisc_k3_n11_contra

#print axioms WOWII190.s4_tdisc_k3_n11_3211_contra
#print axioms WOWII190.s4_tdisc_k3_n11_4111_contra
#check @WOWII190.s4_tdisc_star3_contra
#check @WOWII190.s4_tdisc_socket_of_star3

#print axioms WOWII190.s4_tdisc_k3_n11_contra
#print axioms WOWII190.s4_tdisc_star3_contra
#print axioms WOWII190.s4_tdisc_socket_of_star3

end WOWII190
