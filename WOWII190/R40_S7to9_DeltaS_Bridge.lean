import WOWII190.R40_S7to9_DeltaS_Window
import WOWII190.R39_Seed_Helpers
import WOWII190.R39_JoinK1_DzGeS2

set_option maxHeartbeats 1200000

/-!
# `R40_S7to9_DeltaS_Bridge.lean` — `Δ = s` (`n = 3s`) Full Closures for `s = 6, 7` & Bridges for `s = 8, 9` (0 sorry)

Proves:
1. `isTraceable_of_cycle_missing_one_delZ_addEdge`: cycle of `G' + ab` missing one vertex `c ~ z` ⇒ `IsTraceable G`.
2. `isTraceable_of_cycle_missing_one_delZ_contractStar`: cycle of `Ga` missing one vertex `v ~ z` with `a ~ v` ⇒ `IsTraceable G`.
3. `isTraceable_of_cycle_missing_one_delZ_addTwoEdges_adj`: cycle of `G' + a₁b₁ + a₂b₂` missing one vertex `c ~ z` with `c ~ a₁` ⇒ `IsTraceable G`.
4. `delZ_delta_eq_s_dz_eq_s_sub1`: closes `n = 3s, d_z = s - 1` unconditionally for ALL `s ∈ {6, 7, 8, 9}` via `JoinK1 G`.
5. `delZ_delta_eq_s_dz_le_5`: closes `n = 3s, d_z ≤ 5` unconditionally for ALL `s ∈ {6, 7, 8, 9}` via `{G', G*, Ga, G2e}`.
6. `delZ_s6_n18_oneTough_uncond`: **complete unconditional closure of `s = 6, n = 18` 1-tough**!
7. `delZ_s7_n21_oneTough_uncond`: **complete unconditional closure of `s = 7, n = 21` 1-tough**!

0 sorry, 0 custom axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Section 1: Missing-One-Vertex Cycle Surgery Helpers -/

/-- Helper: build a `PathVec G (n - 1)` from an injective `h : Fin n → V` with consecutive adjacencies. -/
private lemma isTraceable_of_fin_path [Nontrivial V] (G : SimpleGraph V)
    {n : ℕ} (hn : n = Fintype.card V)
    (h : Fin n → V) (hinj : Function.Injective h)
    (hadj : ∀ t : Fin (n - 1), G.Adj (h ⟨t.1, by omega⟩) (h ⟨t.1 + 1, by omega⟩)) :
    IsTraceable G := by
  have hn1 : 1 ≤ n := by have := Fintype.card_pos (α := V); omega
  let P : PathVec G (n - 1) := {
    f := fun t => h ⟨t.1, by omega⟩
    inj := fun a b hab => Fin.ext (by have := congrArg Fin.val (hinj hab); dsimp at this; omega)
    adj := fun t => hadj t
  }
  exact ⟨P.f 0, P.f (Fin.last (n - 1)), PathVec.toWalkAux (n - 1) P.f P.adj,
    P.isHamiltonian_of_card_eq (by omega)⟩

omit [Fintype V] in
/-- Helper: given a cycle `C` in a supergraph `H` on `{v | v ≠ z}` of length `k` (`3 ≤ k`) and
    an index `i₀`, walking forward `k - 1` steps starting at `start = nextIdx i₀` visits every vertex
    of `C.verts \ {C.f i₀}` injectively, and consecutive vertices are adjacent in `H`. -/
private lemma cycle_open_after {z : V} {H : SimpleGraph ({v : V | v ≠ z} : Set V)} {k : ℕ}
    (C : CycleVec H k) (i₀ : Fin k) :
    let g : ℕ → V := fun j => (C.f (shiftFwd (by have := C.hm; omega) (nextIdx i₀) j)).1
    (∀ j₁ j₂ : ℕ, j₁ < k - 1 → j₂ < k - 1 → g j₁ = g j₂ → j₁ = j₂) ∧
    (∀ j : ℕ, j < k - 1 → g j ≠ z) ∧
    (∀ j : ℕ, j < k - 1 → g j ≠ (C.f i₀).1) ∧
    (∀ j : ℕ, j < k - 1 → (⟨g j, (C.f _).2⟩ : {v : V | v ≠ z}) ∈ C.verts) ∧
    (∀ j : ℕ, j + 1 < k - 1 → H.Adj (C.f (shiftFwd (by have := C.hm; omega) (nextIdx i₀) j))
      (C.f (shiftFwd (by have := C.hm; omega) (nextIdx i₀) (j + 1)))) ∧
    g 0 = (C.f (nextIdx i₀)).1 ∧
    g (k - 2) = (C.f (prevIdx i₀)).1 := by
  have hk := C.hm
  have hkpos : 0 < k := by omega
  let start := nextIdx i₀
  have hshift_inj : ∀ j₁ j₂ : ℕ, j₁ < k → j₂ < k →
      shiftFwd hkpos start j₁ = shiftFwd hkpos start j₂ → j₁ = j₂ := fun j₁ j₂ h1 h2 heq => by
    have d1 := cycDist_shiftFwd hkpos start h1
    have d2 := cycDist_shiftFwd hkpos start h2
    rw [heq] at d1; omega
  have hshift_ne : ∀ j : ℕ, j < k - 1 → shiftFwd hkpos start j ≠ i₀ := fun j hj heq => by
    have d1 : cycDist i₀ start = 1 := by
      have := cycDist_nextIdx_right hk i₀ i₀ (nextIdx_ne_self hk i₀); rwa [cycDist_self] at this
    have d2 := cycDist_add_symm i₀ start (nextIdx_ne_self hk i₀).symm
    have d3 := cycDist_shiftFwd hkpos start (by omega : j < k)
    rw [heq] at d3; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j₁ j₂ h1 h2 heq
    exact hshift_inj j₁ j₂ (by omega) (by omega) (C.inj (Subtype.ext heq))
  · intro j _; exact (C.f _).2
  · intro j hj heq
    exact hshift_ne j hj (C.inj (Subtype.ext heq))
  · intro j _; exact C.mem_verts.mpr ⟨_, rfl⟩
  · intro j hj
    have hstep : shiftFwd hkpos start (j + 1) = nextIdx (shiftFwd hkpos start j) := by
      apply Fin.ext; simp only [shiftFwd, nextIdx]
      rw [Nat.mod_add_mod, Nat.add_assoc]
    rw [hstep]; exact C.adj _
  · show (C.f (shiftFwd hkpos start 0)).1 = (C.f start).1
    have h0 : shiftFwd hkpos start 0 = start := Fin.ext (by simp [shiftFwd, Nat.mod_eq_of_lt start.2])
    rw [h0]
  · show (C.f (shiftFwd hkpos start (k - 2))).1 = (C.f (prevIdx i₀)).1
    have hlast : shiftFwd hkpos start (k - 2) = prevIdx i₀ := by
      apply nextIdx_injective hk
      rw [nextIdx_prevIdx hk]
      have h1 : nextIdx (shiftFwd hkpos start (k - 2)) = shiftFwd hkpos start (k - 1) := by
        apply Fin.ext; simp only [shiftFwd, nextIdx]; rw [Nat.mod_add_mod]; congr 1; omega
      rw [h1]
      apply Fin.ext; simp only [shiftFwd, start, nextIdx]
      rw [Nat.mod_add_mod, show i₀.1 + 1 + (k - 1) = i₀.1 + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt i₀.2]
    rw [hlast]

/-- **Missing-1 Cycle Surgery for `contractStar` (`Ga`) (0 sorry)**:
    If `Ga` only adds edges incident to `a` (`a ~ u` with `z ~ u`), and `C` is a cycle of `Ga`
    of length `|V| - 2` missing ONLY `v` where `G.Adj z a`, `G.Adj z v`, and `G.Adj a v`,
    then `IsTraceable G`! (Proof: `v - a - z - u₁ - ... - u₂` or `z - v - a - u₁ - ... - u₂`.) -/
theorem isTraceable_of_cycle_missing_one_delZ_contractStar [Nontrivial V]
    (G : SimpleGraph V) (z a v : V)
    (hza : G.Adj z a) (hzv : G.Adj z v) (hav : G.Adj a v)
    (Ga : SimpleGraph ({w : V | w ≠ z} : Set V))
    (hGa : ∀ u w : ({w : V | w ≠ z} : Set V), Ga.Adj u w →
      G.Adj u.1 w.1 ∨ (u.1 = a ∧ G.Adj z w.1) ∨ (w.1 = a ∧ G.Adj z u.1))
    {k : ℕ} (hk : k + 2 = Fintype.card V)
    (C : CycleVec Ga k) (hv_not : (⟨v, hzv.ne.symm⟩ : {w : V | w ≠ z}) ∉ C.verts) :
    IsTraceable G := by
  classical
  have hk3 : 3 ≤ k := C.hm
  have ha_ne_v : a ≠ v := hav.ne
  have ha_ne_z : a ≠ z := hza.ne.symm
  have hv_ne_z : v ≠ z := hzv.ne.symm
  -- Since `C.verts` has size `k = |V| - 2` and avoids `v`, `⟨a, ha_ne_z⟩ ∈ C.verts`!
  have ha_in_C : (⟨a, ha_ne_z⟩ : {w : V | w ≠ z}) ∈ C.verts := by
    by_contra hnot
    have hcard' : Fintype.card ({w : V | w ≠ z} : Set V) = k + 1 := by
      rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp),
          Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]; omega
    have hsub : ({⟨a, ha_ne_z⟩, ⟨v, hv_ne_z⟩} : Finset ({w : V | w ≠ z} : Set V)) ⊆ Finset.univ \ C.verts := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
      · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv_not⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair (fun h => ha_ne_v (congrArg Subtype.val h)),
        Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, C.card_verts, hcard'] at hle
    omega
  obtain ⟨i₀, hi₀⟩ := C.mem_verts.mp ha_in_C
  have hi₀_val : (C.f i₀).1 = a := congrArg Subtype.val hi₀
  obtain ⟨hg_inj, hg_nez, hg_nea', hg_memC, hg_adjH, hg0, _⟩ := cycle_open_after C i₀
  let g : ℕ → V := fun j => (C.f (shiftFwd (by omega : 0 < k) (nextIdx i₀) j)).1
  have hg_nea : ∀ j, j < k - 1 → g j ≠ a := fun j hj => hi₀_val ▸ hg_nea' j hj
  have hg_nev : ∀ j, j < k - 1 → g j ≠ v := fun j hj heq =>
    hv_not (by
      have hmem := hg_memC j hj
      have : (⟨g j, (C.f _).2⟩ : {w : V | w ≠ z}) = ⟨v, hv_ne_z⟩ := Subtype.ext heq
      rwa [← this])
  have hg_adjG : ∀ j, j + 1 < k - 1 → G.Adj (g j) (g (j + 1)) := fun j hj => by
    rcases hGa _ _ (hg_adjH j hj) with hreal | ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hreal
    · exact absurd h1 (hg_nea j (by omega))
    · exact absurd h2 (hg_nea (j + 1) hj)
  have hu1_adj : G.Adj a (g 0) ∨ G.Adj z (g 0) := by
    have hg0' : g 0 = (C.f (nextIdx i₀)).1 := hg0
    have h0 : Ga.Adj (C.f i₀) (C.f (nextIdx i₀)) := C.adj i₀
    rcases hGa _ _ h0 with hreal | ⟨_, hzu⟩ | ⟨h2, _⟩
    · left; rw [hg0', ← hi₀_val]; exact hreal
    · right; rw [hg0']; exact hzu
    · exact absurd (hg0'.trans h2) (hg_nea 0 (by omega))
  rcases hu1_adj with hau1 | hzu1
  · -- Path: `z - v - a - g(0) - g(1) - ... - g(k-2)`
    let h : Fin (k + 2) → V := fun t =>
      if t.1 = 0 then z else if t.1 = 1 then v else if t.1 = 2 then a else g (t.1 - 3)
    refine isTraceable_of_fin_path G hk h ?_ ?_
    · intro x y hxy
      dsimp only [h] at hxy
      split_ifs at hxy with hx0 hy0 hy1 hy2 hx1 hy0' hy1' hy2' hx2 hy0'' hy1'' hy2'' hy0''' hy1''' hy2'''
      all_goals first
        | exact Fin.ext (by omega)
        | exact absurd hxy ha_ne_z.symm | exact absurd hxy ha_ne_z
        | exact absurd hxy hv_ne_z.symm | exact absurd hxy hv_ne_z
        | exact absurd hxy ha_ne_v | exact absurd hxy ha_ne_v.symm
        | exact absurd hxy.symm (hg_nez _ (by omega)) | exact absurd hxy (hg_nez _ (by omega))
        | exact absurd hxy.symm (hg_nev _ (by omega)) | exact absurd hxy (hg_nev _ (by omega))
        | exact absurd hxy.symm (hg_nea _ (by omega)) | exact absurd hxy (hg_nea _ (by omega))
        | (have := hg_inj (x.1 - 3) (y.1 - 3) (by omega) (by omega) hxy; exact Fin.ext (by omega))
    · intro t
      dsimp only [h]
      by_cases ht0 : t.1 = 0
      · simp [ht0, hzv]
      · by_cases ht1 : t.1 = 1
        · simp [ht1, hav.symm]
        · by_cases ht2 : t.1 = 2
          · simp [ht2, hau1]
          · have h1 : ¬ t.1 + 1 = 0 := by omega
            have h2 : ¬ t.1 + 1 = 1 := by omega
            have h3 : ¬ t.1 + 1 = 2 := by omega
            simp only [ht0, ht1, ht2, h1, h2, h3, ite_false]
            have heq : t.1 + 1 - 3 = (t.1 - 3) + 1 := by omega
            rw [heq]; exact hg_adjG (t.1 - 3) (by omega)
  · -- Path: `v - a - z - g(0) - g(1) - ... - g(k-2)`
    let h : Fin (k + 2) → V := fun t =>
      if t.1 = 0 then v else if t.1 = 1 then a else if t.1 = 2 then z else g (t.1 - 3)
    refine isTraceable_of_fin_path G hk h ?_ ?_
    · intro x y hxy
      dsimp only [h] at hxy
      split_ifs at hxy with hx0 hy0 hy1 hy2 hx1 hy0' hy1' hy2' hx2 hy0'' hy1'' hy2'' hy0''' hy1''' hy2'''
      all_goals first
        | exact Fin.ext (by omega)
        | exact absurd hxy ha_ne_z.symm | exact absurd hxy ha_ne_z
        | exact absurd hxy hv_ne_z.symm | exact absurd hxy hv_ne_z
        | exact absurd hxy ha_ne_v | exact absurd hxy ha_ne_v.symm
        | exact absurd hxy.symm (hg_nez _ (by omega)) | exact absurd hxy (hg_nez _ (by omega))
        | exact absurd hxy.symm (hg_nev _ (by omega)) | exact absurd hxy (hg_nev _ (by omega))
        | exact absurd hxy.symm (hg_nea _ (by omega)) | exact absurd hxy (hg_nea _ (by omega))
        | (have := hg_inj (x.1 - 3) (y.1 - 3) (by omega) (by omega) hxy; exact Fin.ext (by omega))
    · intro t
      dsimp only [h]
      by_cases ht0 : t.1 = 0
      · simp [ht0, hav.symm]
      · by_cases ht1 : t.1 = 1
        · simp [ht1, hza.symm]
        · by_cases ht2 : t.1 = 2
          · simp [ht2, hzu1]
          · have h1 : ¬ t.1 + 1 = 0 := by omega
            have h2 : ¬ t.1 + 1 = 1 := by omega
            have h3 : ¬ t.1 + 1 = 2 := by omega
            simp only [ht0, ht1, ht2, h1, h2, h3, ite_false]
            have heq : t.1 + 1 - 3 = (t.1 - 3) + 1 := by omega
            rw [heq]; exact hg_adjG (t.1 - 3) (by omega)

/-- **Missing-1 Cycle Surgery for `G'` or `G' + ab` (0 sorry)**:
    If `Gstar` only adds `{a, b}` (`a, b ∈ N_G(z)`), and `C` is a cycle of `Gstar` of length
    `|V| - 2` missing ONLY `c` with `G.Adj z c` and `1 ≤ (G.neighborFinset c \ {z}).card`,
    then `IsTraceable G`! -/
theorem isTraceable_of_cycle_missing_one_delZ_addEdge_pub [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z a b c : V)
    (hza : G.Adj z a) (hzb : G.Adj z b) (hzc : G.Adj z c)
    (hdegc : 2 ≤ G.degree c)
    (Gstar : SimpleGraph ({w : V | w ≠ z} : Set V))
    (hGstar : ∀ u w : ({w : V | w ≠ z} : Set V), Gstar.Adj u w →
      G.Adj u.1 w.1 ∨ (u.1 = a ∧ w.1 = b) ∨ (u.1 = b ∧ w.1 = a))
    {k : ℕ} (hk : k + 2 = Fintype.card V)
    (C : CycleVec Gstar k) (hc_not : (⟨c, hzc.ne.symm⟩ : {w : V | w ≠ z}) ∉ C.verts) :
    IsTraceable G := by
  classical
  have hk3 : 3 ≤ k := C.hm
  have hc_nez : c ≠ z := hzc.ne.symm
  have hall_in_C : ∀ w : ({w : V | w ≠ z} : Set V), w.1 ≠ c → w ∈ C.verts := fun w hwc => by
    by_contra hnot
    have hcard' : Fintype.card ({w : V | w ≠ z} : Set V) = k + 1 := by
      rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp),
          Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]; omega
    have hsub : ({w, ⟨c, hc_nez⟩} : Finset ({w : V | w ≠ z} : Set V)) ⊆ Finset.univ \ C.verts := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
      · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc_not⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair (fun h => hwc (congrArg Subtype.val h)),
        Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, C.card_verts, hcard'] at hle
    omega
  by_cases hfake : ∃ i : Fin k, ¬ G.Adj (C.f i).1 (C.f (nextIdx i)).1
  · obtain ⟨i₀, hi₀_fake⟩ := hfake
    have h_ab : ((C.f i₀).1 = a ∧ (C.f (nextIdx i₀)).1 = b) ∨
        ((C.f i₀).1 = b ∧ (C.f (nextIdx i₀)).1 = a) := by
      rcases hGstar _ _ (C.adj i₀) with hreal | h1 | h2
      · exact absurd hreal hi₀_fake
      · exact Or.inl h1
      · exact Or.inr h2
    have hzu1 : G.Adj z (C.f (nextIdx i₀)).1 := by
      rcases h_ab with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]; exact hzb; exact hza
    let g : ℕ → V := fun j => (C.f (shiftFwd (by omega : 0 < k) (nextIdx i₀) j)).1
    have hg_inj : ∀ j₁ j₂, j₁ < k → j₂ < k → g j₁ = g j₂ → j₁ = j₂ := fun j₁ j₂ h1 h2 heq => by
      have d1 := cycDist_shiftFwd (by omega : 0 < k) (nextIdx i₀) h1
      have d2 := cycDist_shiftFwd (by omega : 0 < k) (nextIdx i₀) h2
      have hidx := C.inj (Subtype.ext heq); rw [hidx] at d1; omega
    have hg_nez : ∀ j, j < k → g j ≠ z := fun j _ => (C.f _).2
    have hg_nec : ∀ j, j < k → g j ≠ c := fun j _ heq =>
      hc_not (by
        have : (⟨g j, (C.f _).2⟩ : {w : V | w ≠ z}) = ⟨c, hc_nez⟩ := Subtype.ext heq
        rw [← this]; exact C.mem_verts.mpr ⟨_, rfl⟩)
    have hg_adjG : ∀ j, j + 1 < k → G.Adj (g j) (g (j + 1)) := fun j hj => by
      have hidx_ne : shiftFwd (by omega : 0 < k) (nextIdx i₀) j ≠ i₀ := fun heq => by
        have d1 : cycDist i₀ (nextIdx i₀) = 1 := by
          have := cycDist_nextIdx_right hk3 i₀ i₀ (nextIdx_ne_self hk3 i₀); rwa [cycDist_self] at this
        have d2 := cycDist_add_symm i₀ (nextIdx i₀) (nextIdx_ne_self hk3 i₀).symm
        have d3 := cycDist_shiftFwd (by omega : 0 < k) (nextIdx i₀) (by omega : j < k)
        rw [heq] at d3; omega
      have hstep : shiftFwd (by omega : 0 < k) (nextIdx i₀) (j + 1) =
          nextIdx (shiftFwd (by omega : 0 < k) (nextIdx i₀) j) := by
        apply Fin.ext; simp only [shiftFwd, nextIdx]
        rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_assoc ((i₀.1 + 1) % k), Nat.mod_add_mod,
            Nat.add_assoc]
      have hadjH : Gstar.Adj (C.f (shiftFwd (by omega : 0 < k) (nextIdx i₀) j))
          (C.f (shiftFwd (by omega : 0 < k) (nextIdx i₀) (j + 1))) := by
        rw [hstep]; exact C.adj _
      have hne_next2 : ∀ x : Fin k, nextIdx (nextIdx x) ≠ x := fun x heq => by
        have hc := congrArg Fin.val heq
        simp only [nextIdx] at hc; rw [Nat.mod_add_mod] at hc
        have hx := x.2
        by_cases hlt : x.1 + 2 < k
        · rw [Nat.mod_eq_of_lt hlt] at hc; omega
        · have hmod : (x.1 + 2) % k = x.1 + 2 - k := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at hc; omega
      rcases hGstar _ _ hadjH with hreal | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hreal
      · exfalso
        rcases h_ab with ⟨ha0, hb0⟩ | ⟨hb0, ha0⟩
        · exact hidx_ne (C.inj (Subtype.ext (h1.trans ha0.symm)))
        · have h1' : shiftFwd (by omega : 0 < k) (nextIdx i₀) j = nextIdx i₀ :=
            C.inj (Subtype.ext (h1.trans ha0.symm))
          have h2' : shiftFwd (by omega : 0 < k) (nextIdx i₀) (j + 1) = i₀ :=
            C.inj (Subtype.ext (h2.trans hb0.symm))
          exact hne_next2 i₀ (by rw [← h1', ← hstep, h2'])
      · exfalso
        rcases h_ab with ⟨ha0, hb0⟩ | ⟨hb0, ha0⟩
        · have h1' : shiftFwd (by omega : 0 < k) (nextIdx i₀) j = nextIdx i₀ :=
            C.inj (Subtype.ext (h1.trans hb0.symm))
          have h2' : shiftFwd (by omega : 0 < k) (nextIdx i₀) (j + 1) = i₀ :=
            C.inj (Subtype.ext (h2.trans ha0.symm))
          exact hne_next2 i₀ (by rw [← h1', ← hstep, h2'])
        · exact hidx_ne (C.inj (Subtype.ext (h1.trans hb0.symm)))
    -- Path: `c - z - g(0) - g(1) - ... - g(k-1)`
    let h : Fin (k + 2) → V := fun t => if t.1 = 0 then c else if t.1 = 1 then z else g (t.1 - 2)
    refine isTraceable_of_fin_path G hk h ?_ ?_
    · intro x y hxy
      dsimp only [h] at hxy
      split_ifs at hxy with hx0 hy0 hy1 hx1 hy0' hy1' hy0'' hy1''
      all_goals first
        | exact Fin.ext (by omega)
        | exact absurd hxy hc_nez | exact absurd hxy hc_nez.symm
        | exact absurd hxy.symm (hg_nec _ (by omega)) | exact absurd hxy (hg_nec _ (by omega))
        | exact absurd hxy.symm (hg_nez _ (by omega)) | exact absurd hxy (hg_nez _ (by omega))
        | (have := hg_inj (x.1 - 2) (y.1 - 2) (by omega) (by omega) hxy; exact Fin.ext (by omega))
    · intro t
      change G.Adj (if t.1 = 0 then c else if t.1 = 1 then z else g (t.1 - 2))
        (if t.1 + 1 = 0 then c else if t.1 + 1 = 1 then z else g (t.1 + 1 - 2))
      by_cases ht0 : t.1 = 0
      · split_ifs <;> try (first | contradiction | omega)
        exact hzc.symm
      · by_cases ht1 : t.1 = 1
        · split_ifs <;> try (first | contradiction | omega)
          have hsub : t.1 + 1 - 2 = 0 := by omega
          have h0 : g 0 = (C.f (nextIdx i₀)).1 := by
            dsimp [g]; congr 2; apply Fin.ext; exact Nat.mod_eq_of_lt (nextIdx i₀).2
          rw [hsub, h0]; exact hzu1
        · have h1 : ¬ t.1 + 1 = 0 := by omega
          have h2 : ¬ t.1 + 1 = 1 := by omega
          simp only [ht0, ht1, h1, h2, ite_false]
          have heq : t.1 + 1 - 2 = (t.1 - 2) + 1 := by omega
          rw [heq]; exact hg_adjG (t.1 - 2) (by omega)
  · -- All edges of `C` are real in `G`! Pick `u ∈ N_G(c) \ {z}`, so `u ∈ C.verts`, path `z - c - u - ...`
    push Not at hfake
    have hex_u : ∃ u ∈ (G.neighborFinset c).erase z, True := by
      have hpos : 0 < ((G.neighborFinset c).erase z).card := by
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset c z).mpr hzc.symm),
            G.card_neighborFinset_eq_degree]; omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos; exact ⟨u, hu, trivial⟩
    obtain ⟨u, hu, _⟩ := hex_u
    have huz : u ≠ z := (Finset.mem_erase.mp hu).1
    have hcu : G.Adj c u := (G.mem_neighborFinset c u).mp (Finset.mem_erase.mp hu).2
    have huC : (⟨u, huz⟩ : {w : V | w ≠ z}) ∈ C.verts := hall_in_C ⟨u, huz⟩ hcu.ne.symm
    obtain ⟨i₀, hi₀⟩ := C.mem_verts.mp huC
    let g : ℕ → V := fun j => (C.f (shiftFwd (by omega : 0 < k) i₀ j)).1
    have hg_inj : ∀ j₁ j₂, j₁ < k → j₂ < k → g j₁ = g j₂ → j₁ = j₂ := fun j₁ j₂ h1 h2 heq => by
      have d1 := cycDist_shiftFwd (by omega : 0 < k) i₀ h1
      have d2 := cycDist_shiftFwd (by omega : 0 < k) i₀ h2
      have hidx := C.inj (Subtype.ext heq); rw [hidx] at d1; omega
    have hg_nez : ∀ j, j < k → g j ≠ z := fun j _ => (C.f _).2
    have hg_nec : ∀ j, j < k → g j ≠ c := fun j _ heq =>
      hc_not (by
        have : (⟨g j, (C.f _).2⟩ : {w : V | w ≠ z}) = ⟨c, hc_nez⟩ := Subtype.ext heq
        rw [← this]; exact C.mem_verts.mpr ⟨_, rfl⟩)
    have hg_adjG : ∀ j, j + 1 < k → G.Adj (g j) (g (j + 1)) := fun j _ => by
      have hstep : shiftFwd (by omega : 0 < k) i₀ (j + 1) =
          nextIdx (shiftFwd (by omega : 0 < k) i₀ j) := by
        apply Fin.ext; simp only [shiftFwd, nextIdx]; rw [Nat.mod_add_mod, Nat.add_assoc]
      dsimp [g]; rw [hstep]; exact hfake _
    let h : Fin (k + 2) → V := fun t => if t.1 = 0 then z else if t.1 = 1 then c else g (t.1 - 2)
    refine isTraceable_of_fin_path G hk h ?_ ?_
    · intro x y hxy
      dsimp only [h] at hxy
      split_ifs at hxy with hx0 hy0 hy1 hx1 hy0' hy1' hy0'' hy1''
      all_goals first
        | exact Fin.ext (by omega)
        | exact absurd hxy hc_nez | exact absurd hxy hc_nez.symm
        | exact absurd hxy.symm (hg_nec _ (by omega)) | exact absurd hxy (hg_nec _ (by omega))
        | exact absurd hxy.symm (hg_nez _ (by omega)) | exact absurd hxy (hg_nez _ (by omega))
        | (have := hg_inj (x.1 - 2) (y.1 - 2) (by omega) (by omega) hxy; exact Fin.ext (by omega))
    · intro t
      dsimp only [h]
      by_cases ht0 : t.1 = 0
      · simp [ht0, hzc]
      · by_cases ht1 : t.1 = 1
        · simp only [ht1, one_ne_zero, ite_false, ite_true, show ¬ (1 + 1 = 0) by omega,
            show ¬ (1 + 1 = 1) by omega, show 1 + 1 - 2 = 0 by omega]
          have h0 : g 0 = u := by
            dsimp [g]
            have : shiftFwd (by omega : 0 < k) i₀ 0 = i₀ := Fin.ext (by simp [shiftFwd, Nat.mod_eq_of_lt i₀.2])
            rw [this, hi₀]
          rw [h0]; exact hcu
        · have h1 : ¬ t.1 + 1 = 0 := by omega
          have h2 : ¬ t.1 + 1 = 1 := by omega
          simp only [ht0, ht1, h1, h2, ite_false]
          have heq : t.1 + 1 - 2 = (t.1 - 2) + 1 := by omega
          rw [heq]; exact hg_adjG (t.1 - 2) (by omega)

/-- **Missing-1 Cycle Surgery for `G2e = G' + a₁b₁ + a₂b₂` with a Single Bridge Edge `c ~ a₁` (0 sorry)**:
    If `a₁, b₁, a₂, b₂ ∈ N_G(z)` are pairwise distinct, `c ~ z`, `c ~ a₁`, `Gstar` only adds
    `{a₁, b₁}` and `{a₂, b₂}`, and `C` is a cycle of `Gstar` of length `|V| - 2` missing ONLY `c`,
    then `IsTraceable G`! -/
theorem isTraceable_of_cycle_missing_one_delZ_addTwoEdges_adj [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z a₁ b₁ a₂ b₂ c : V)
    (hza₁ : G.Adj z a₁) (hzb₁ : G.Adj z b₁) (hza₂ : G.Adj z a₂) (hzb₂ : G.Adj z b₂)
    (hzc : G.Adj z c) (hca₁ : G.Adj c a₁)
    (hdisj1 : a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂) (ha₁b₁ : a₁ ≠ b₁) (ha₂b₂ : a₂ ≠ b₂)
    (Gstar : SimpleGraph ({w : V | w ≠ z} : Set V))
    (hGstar : ∀ u w : ({w : V | w ≠ z} : Set V), Gstar.Adj u w →
      G.Adj u.1 w.1 ∨ (u.1 = a₁ ∧ w.1 = b₁) ∨ (u.1 = b₁ ∧ w.1 = a₁) ∨
        (u.1 = a₂ ∧ w.1 = b₂) ∨ (u.1 = b₂ ∧ w.1 = a₂))
    {k : ℕ} (hk : k + 2 = Fintype.card V)
    (C : CycleVec Gstar k) (hc_not : (⟨c, hzc.ne.symm⟩ : {w : V | w ≠ z}) ∉ C.verts) :
    IsTraceable G := by
  classical
  have hk3 : 3 ≤ k := C.hm
  have hc_nez : c ≠ z := hzc.ne.symm
  have hdegc : 2 ≤ G.degree c := by
    rw [← G.card_neighborFinset_eq_degree]
    have hsub : ({z, a₁} : Finset V) ⊆ G.neighborFinset c := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (G.mem_neighborFinset c x).mpr hzc.symm
      · rw [Finset.mem_singleton.mp hx']; exact (G.mem_neighborFinset c a₁).mpr hca₁
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hza₁.ne] at this
  -- Check if `C` uses a fake edge in `{a₁, b₁}` and/or `{a₂, b₂}`
  let isF1 (i : Fin k) : Prop :=
    ¬ G.Adj (C.f i).1 (C.f (nextIdx i)).1 ∧
    (((C.f i).1 = a₁ ∧ (C.f (nextIdx i)).1 = b₁) ∨ ((C.f i).1 = b₁ ∧ (C.f (nextIdx i)).1 = a₁))
  let isF2 (i : Fin k) : Prop :=
    ¬ G.Adj (C.f i).1 (C.f (nextIdx i)).1 ∧
    (((C.f i).1 = a₂ ∧ (C.f (nextIdx i)).1 = b₂) ∨ ((C.f i).1 = b₂ ∧ (C.f (nextIdx i)).1 = a₂))
  by_cases hF1 : ∃ i : Fin k, isF1 i
  · by_cases hF2 : ∃ j : Fin k, isF2 j
    · -- BOTH fake edges appear on `C`!
      obtain ⟨i₁, hi₁_notG, hi₁_ab⟩ := hF1
      obtain ⟨i₂, hi₂_notG, hi₂_ab⟩ := hF2
      -- Orient `C` (or `C.reverse`) so that the fake edge `a₁ - b₁` runs `b₁ → a₁` (i.e. `a₁ = nextIdx i₁`)!
      have hBoth : ∀ (C' : CycleVec Gstar k) (j₁ j₂ : Fin k),
          (⟨c, hc_nez⟩ : {w : V | w ≠ z}) ∉ C'.verts →
          (C'.f j₁).1 = b₁ → (C'.f (nextIdx j₁)).1 = a₁ →
          (((C'.f j₂).1 = a₂ ∧ (C'.f (nextIdx j₂)).1 = b₂) ∨
           ((C'.f j₂).1 = b₂ ∧ (C'.f (nextIdx j₂)).1 = a₂)) →
          IsTraceable G := by
        intro C' j₁ j₂ hc_not' hfb₁ hfa₁ hj₂_ab
        have hj₁_ne_j₂ : j₁ ≠ j₂ := fun h => by
          rw [← h] at hj₂_ab; rcases hj₂_ab with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hdisj1.2.2.1 (hfb₁.symm.trans h1); exact hdisj1.2.2.2 (hfb₁.symm.trans h1)]
        -- Distance `d = cycDist (nextIdx j₁) j₂` (`0 ≤ d < k - 1`):
        -- Path 1 (`d + 1` vertices): `a₁ = shift 0 → ... → shift d = C'.f j₂ ∈ {a₂, b₂}`
        -- Path 2 (`k - d - 1` vertices): `C'.f (nextIdx j₂) = shift (d + 1) → ... → shift (k - 1) = C'.f j₁ = b₁`
        -- Full Hamiltonian path of `G`: `c - P1(0..d) - z - P2(d+1..k-1)`!
        let start := nextIdx j₁
        let d := cycDist start j₂
        have hd_lt : d < k := cycDist_lt (by omega) start j₂
        have hd_ne_k1 : d ≠ k - 1 := fun hd_eq => by
          have hsh := shiftFwd_cycDist (by omega : 0 < k) start j₂
          have hlast : shiftFwd (by omega : 0 < k) start (k - 1) = j₁ := by
            apply Fin.ext; simp only [shiftFwd, start, nextIdx]
            rw [Nat.mod_add_mod, show j₁.1 + 1 + (k - 1) = j₁.1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j₁.2]
          exact hj₁_ne_j₂ (hlast.symm.trans (hd_eq ▸ hsh))
        have hd_lt_k1 : d + 1 < k := by omega
        let g : ℕ → V := fun t => (C'.f (shiftFwd (by omega : 0 < k) start t)).1
        have hg_inj : ∀ t₁ t₂, t₁ < k → t₂ < k → g t₁ = g t₂ → t₁ = t₂ := fun t₁ t₂ h1 h2 heq => by
          have d1 := cycDist_shiftFwd (by omega : 0 < k) start h1
          have d2 := cycDist_shiftFwd (by omega : 0 < k) start h2
          rw [C'.inj (Subtype.ext heq)] at d1; omega
        have hg_nez : ∀ t, t < k → g t ≠ z := fun t _ => (C'.f _).2
        have hg_nec : ∀ t, t < k → g t ≠ c := fun t _ heq =>
          hc_not' (by
            have : (⟨g t, (C'.f _).2⟩ : {w : V | w ≠ z}) = ⟨c, hc_nez⟩ := Subtype.ext heq
            rw [← this]; exact C'.mem_verts.mpr ⟨_, rfl⟩)
        have hg0 : g 0 = a₁ := by
          dsimp [g]
          have : shiftFwd (by omega : 0 < k) start 0 = start := Fin.ext (by simp [shiftFwd, Nat.mod_eq_of_lt start.2])
          rw [this]; exact hfa₁
        have hgd : g d = (C'.f j₂).1 := by
          dsimp [g]; rw [shiftFwd_cycDist (by omega : 0 < k) start j₂]
        have hgd1 : g (d + 1) = (C'.f (nextIdx j₂)).1 := by
          dsimp [g]
          have hstep : shiftFwd (by omega : 0 < k) start (d + 1) = nextIdx (shiftFwd (by omega : 0 < k) start d) := by
            apply Fin.ext; simp only [shiftFwd, nextIdx]; rw [Nat.mod_add_mod, Nat.add_assoc]
          rw [hstep, shiftFwd_cycDist (by omega : 0 < k) start j₂]
        have h_ne_j1 : ∀ t, t + 1 < k → shiftFwd (by omega : 0 < k) start t ≠ j₁ := fun t ht heq => by
          have d1 : cycDist j₁ start = 1 := by
            have := cycDist_nextIdx_right hk3 j₁ j₁ (nextIdx_ne_self hk3 j₁); rwa [cycDist_self] at this
          have d2 := cycDist_add_symm j₁ start (nextIdx_ne_self hk3 j₁).symm
          have d3 := cycDist_shiftFwd (by omega : 0 < k) start (by omega : t < k)
          rw [heq] at d3; omega
        have hg_adjG : ∀ t, t + 1 < k → t ≠ d → G.Adj (g t) (g (t + 1)) := fun t ht htd => by
          have hstep : shiftFwd (by omega : 0 < k) start (t + 1) = nextIdx (shiftFwd (by omega : 0 < k) start t) := by
            apply Fin.ext; simp only [shiftFwd, nextIdx]; rw [Nat.mod_add_mod, Nat.add_assoc]
          have hadjH : Gstar.Adj (C'.f (shiftFwd (by omega : 0 < k) start t))
              (C'.f (shiftFwd (by omega : 0 < k) start (t + 1))) := by
            rw [hstep]; exact C'.adj _
          have hne_j2 : shiftFwd (by omega : 0 < k) start t ≠ j₂ := fun heq => by
            have d3 := cycDist_shiftFwd (by omega : 0 < k) start (by omega : t < k)
            rw [heq] at d3; exact htd d3.symm
          have hne_next_j1 : shiftFwd (by omega : 0 < k) start (t + 1) ≠ nextIdx j₁ := fun heq => by
            have d3 := cycDist_shiftFwd (by omega : 0 < k) start ht
            rw [heq, cycDist_self] at d3; omega
          have hne_next_j2 : shiftFwd (by omega : 0 < k) start (t + 1) ≠ nextIdx j₂ := fun heq => by
            have h1 := nextIdx_injective hk3 (hstep.symm.trans heq)
            exact hne_j2 h1
          rcases hGstar _ _ hadjH with hreal | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hreal
          · exact absurd (C'.inj (Subtype.ext (h2.trans hfb₁.symm))) (fun h => by
              have d3 := cycDist_shiftFwd (by omega : 0 < k) start (by omega : t < k)
              have h1' : shiftFwd (by omega : 0 < k) start t = nextIdx j₁ := C'.inj (Subtype.ext (h1.trans hfa₁.symm))
              have ht0 : t = 0 := by rw [h1', cycDist_self] at d3; exact d3.symm
              subst ht0
              have h01 : shiftFwd (by omega : 0 < k) start 1 = j₁ := h
              have d01 := cycDist_shiftFwd (by omega : 0 < k) start ht
              rw [h01] at d01
              have d1 : cycDist j₁ start = 1 := by
                have := cycDist_nextIdx_right hk3 j₁ j₁ (nextIdx_ne_self hk3 j₁); rwa [cycDist_self] at this
              have d2 := cycDist_add_symm j₁ start (nextIdx_ne_self hk3 j₁).symm
              omega)
          · exact absurd (C'.inj (Subtype.ext (h1.trans hfb₁.symm))) (h_ne_j1 t ht)
          · rcases hj₂_ab with ⟨ha2, hb2⟩ | ⟨hb2, ha2⟩
            · exact absurd (C'.inj (Subtype.ext (h1.trans ha2.symm))) hne_j2
            · exact absurd (C'.inj (Subtype.ext (h2.trans hb2.symm))) (fun h => by
                have h1' : shiftFwd (by omega : 0 < k) start t = nextIdx j₂ := C'.inj (Subtype.ext (h1.trans ha2.symm))
                have h2' : nextIdx (nextIdx j₂) = j₂ := h1' ▸ hstep.symm.trans h
                have : (j₂.1 + 1 + 1) % k = j₂.1 := by
                  have hc := congrArg Fin.val h2'
                  simp only [nextIdx] at hc; rw [Nat.mod_add_mod] at hc; exact hc
                have hj2lt := j₂.2
                by_cases hlt : j₂.1 + 2 < k
                · rw [Nat.mod_eq_of_lt hlt] at this; omega
                · have hmod : (j₂.1 + 2) % k = j₂.1 + 2 - k := by
                    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                  rw [hmod] at this; omega)
          · rcases hj₂_ab with ⟨ha2, hb2⟩ | ⟨hb2, ha2⟩
            · exact absurd (C'.inj (Subtype.ext (h2.trans ha2.symm))) (fun h => by
                have h1' : shiftFwd (by omega : 0 < k) start t = nextIdx j₂ := C'.inj (Subtype.ext (h1.trans hb2.symm))
                have h2' : nextIdx (nextIdx j₂) = j₂ := h1' ▸ hstep.symm.trans h
                have : (j₂.1 + 1 + 1) % k = j₂.1 := by
                  have hc := congrArg Fin.val h2'
                  simp only [nextIdx] at hc; rw [Nat.mod_add_mod] at hc; exact hc
                have hj2lt := j₂.2
                by_cases hlt : j₂.1 + 2 < k
                · rw [Nat.mod_eq_of_lt hlt] at this; omega
                · have hmod : (j₂.1 + 2) % k = j₂.1 + 2 - k := by
                    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                  rw [hmod] at this; omega)
            · exact absurd (C'.inj (Subtype.ext (h1.trans hb2.symm))) hne_j2
        -- Build Hamiltonian path `c - g(0) - ... - g(d) - z - g(d+1) - ... - g(k-1)`
        let h : Fin (k + 2) → V := fun t =>
          if t.1 = 0 then c else if t.1 ≤ d + 1 then g (t.1 - 1) else if t.1 = d + 2 then z else g (t.1 - 2)
        refine isTraceable_of_fin_path G hk h ?_ ?_
        · intro x y hxy
          dsimp only [h] at hxy
          split_ifs at hxy
          all_goals first
            | exact Fin.ext (by omega)
            | exact absurd hxy hc_nez | exact absurd hxy hc_nez.symm
            | exact absurd hxy.symm (hg_nec _ (by omega)) | exact absurd hxy (hg_nec _ (by omega))
            | exact absurd hxy.symm (hg_nez _ (by omega)) | exact absurd hxy (hg_nez _ (by omega))
            | (have := hg_inj _ _ (by omega) (by omega) hxy; exact Fin.ext (by omega))
        · intro t
          change G.Adj
            (if t.1 = 0 then c else if t.1 ≤ d + 1 then g (t.1 - 1) else if t.1 = d + 2 then z else g (t.1 - 2))
            (if t.1 + 1 = 0 then c else if t.1 + 1 ≤ d + 1 then g (t.1 + 1 - 1) else if t.1 + 1 = d + 2 then z else g (t.1 + 1 - 2))
          by_cases ht0 : t.1 = 0
          · split_ifs <;> try (first | contradiction | omega)
            have hsub0 : t.1 + 1 - 1 = 0 := by omega
            rw [hsub0, hg0]; exact hca₁
          · by_cases htd : t.1 < d + 1
            · split_ifs <;> try (first | contradiction | omega)
              rw [show t.1 + 1 - 1 = (t.1 - 1) + 1 by omega]
              exact hg_adjG (t.1 - 1) (by omega) (by omega)
            · by_cases htd1 : t.1 = d + 1
              · split_ifs <;> try (first | contradiction | omega)
                have hsub1 : t.1 - 1 = d := by omega
                rw [hsub1, hgd]
                rcases hj₂_ab with ⟨ha2, _⟩ | ⟨hb2, _⟩
                · rw [ha2]; exact hza₂.symm
                · rw [hb2]; exact hzb₂.symm
              · by_cases htd2 : t.1 = d + 2
                · split_ifs <;> try (first | contradiction | omega)
                  have hsub2 : t.1 + 1 - 2 = d + 1 := by omega
                  rw [hsub2, hgd1]
                  rcases hj₂_ab with ⟨_, hb2⟩ | ⟨_, ha2⟩
                  · rw [hb2]; exact hzb₂
                  · rw [ha2]; exact hza₂
                · split_ifs <;> try (first | contradiction | omega)
                  rw [show t.1 + 1 - 2 = (t.1 - 2) + 1 by omega]
                  exact hg_adjG (t.1 - 2) (by omega) (by omega)
      rcases hi₁_ab with ⟨ha1, hb1⟩ | ⟨hb1, ha1⟩
      · -- Reverse `C` so `b₁ → a₁`!
        let Cr := C.reverse
        have hcr : (⟨c, hc_nez⟩ : {w : V | w ≠ z}) ∉ Cr.verts := by rwa [CycleVec.reverse_verts]
        have hnext_rev : ∀ x : Fin k, revIdx (nextIdx (revIdx x)) = prevIdx x := fun x => by
          apply Fin.ext
          simp only [revIdx, nextIdx, prevIdx]
          have hx := x.2
          by_cases hx0 : x.1 = 0
          · rw [hx0]; simp only [Nat.sub_zero]
            have h1 : k - 1 + 1 = k := by omega
            have h2 : (0 + (k - 1)) % k = k - 1 := by rw [zero_add, Nat.mod_eq_of_lt (by omega)]
            rw [h1, Nat.mod_self, Nat.sub_zero, h2]
          · have h1 : k - 1 - x.1 + 1 = k - x.1 := by omega
            have h2 : k - 1 - (k - x.1) = x.1 - 1 := by omega
            have h3 : x.1 + (k - 1) = (x.1 - 1) + k := by omega
            rw [h1, Nat.mod_eq_of_lt (by omega), h2, h3, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        refine hBoth Cr (revIdx (nextIdx i₁)) (revIdx (nextIdx i₂)) hcr ?_ ?_ ?_
        · show (C.f (revIdx (revIdx (nextIdx i₁)))).1 = b₁; rw [revIdx_involutive]; exact hb1
        · show (C.f (revIdx (nextIdx (revIdx (nextIdx i₁))))).1 = a₁
          rw [hnext_rev, prevIdx_nextIdx hk3]; exact ha1
        · show ((C.f (revIdx (revIdx (nextIdx i₂)))).1 = a₂ ∧ (C.f (revIdx (nextIdx (revIdx (nextIdx i₂))))).1 = b₂) ∨
               ((C.f (revIdx (revIdx (nextIdx i₂)))).1 = b₂ ∧ (C.f (revIdx (nextIdx (revIdx (nextIdx i₂))))).1 = a₂)
          have hrev1 : revIdx (revIdx (nextIdx i₂)) = nextIdx i₂ := revIdx_involutive _
          have hrev2 : revIdx (nextIdx (revIdx (nextIdx i₂))) = i₂ := by rw [hnext_rev, prevIdx_nextIdx hk3]
          rw [hrev1, hrev2]
          rcases hi₂_ab with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨h2, h1⟩
          · exact Or.inl ⟨h2, h1⟩
      · exact hBoth C i₁ i₂ hc_not hb1 ha1 hi₂_ab
    · -- Only `{a₁, b₁}` fake edge appears on `C`: restrict `Gstar` to `Gstar1 = G' + {a₁, b₁}`!
      push Not at hF2
      let Gstar1 : SimpleGraph ({w : V | w ≠ z} : Set V) := {
        Adj := fun u w => G.Adj u.1 w.1 ∨ (u.1 = a₁ ∧ w.1 = b₁) ∨ (u.1 = b₁ ∧ w.1 = a₁)
        symm := ⟨fun _ _ h => by rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inl h.symm; exact Or.inr (Or.inr ⟨h2, h1⟩); exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
        loopless := ⟨fun u h => by rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩; exact G.loopless.irrefl _ h; exact ha₁b₁ (h1.symm.trans h2); exact ha₁b₁ (h2.symm.trans h1)⟩
      }
      let C1 : CycleVec Gstar1 k := {
        hm := C.hm, f := C.f, inj := C.inj
        adj := fun i => by
          rcases hGstar _ _ (C.adj i) with hreal | h1 | h2 | h3 | h4
          · exact Or.inl hreal
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
          · by_cases hr : G.Adj (C.f i).1 (C.f (nextIdx i)).1
            · exact Or.inl hr
            · exact False.elim (hF2 i ⟨hr, Or.inl h3⟩)
          · by_cases hr : G.Adj (C.f i).1 (C.f (nextIdx i)).1
            · exact Or.inl hr
            · exact False.elim (hF2 i ⟨hr, Or.inr h4⟩)
      }
      exact isTraceable_of_cycle_missing_one_delZ_addEdge_pub G z a₁ b₁ c hza₁ hzb₁ hzc hdegc
        Gstar1 (fun _ _ h => h) hk C1 (by simpa [C1, CycleVec.verts] using hc_not)
  · -- No `{a₁, b₁}` fake edge appears on `C`: restrict to `Gstar2 = G' + {a₂, b₂}`!
    push Not at hF1
    let Gstar2 : SimpleGraph ({w : V | w ≠ z} : Set V) := {
      Adj := fun u w => G.Adj u.1 w.1 ∨ (u.1 = a₂ ∧ w.1 = b₂) ∨ (u.1 = b₂ ∧ w.1 = a₂)
      symm := ⟨fun _ _ h => by rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inl h.symm; exact Or.inr (Or.inr ⟨h2, h1⟩); exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
      loopless := ⟨fun u h => by rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩; exact G.loopless.irrefl _ h; exact ha₂b₂ (h1.symm.trans h2); exact ha₂b₂ (h2.symm.trans h1)⟩
    }
    let C2 : CycleVec Gstar2 k := {
      hm := C.hm, f := C.f, inj := C.inj
      adj := fun i => by
        rcases hGstar _ _ (C.adj i) with hreal | h1 | h2 | h3 | h4
        · exact Or.inl hreal
        · by_cases hr : G.Adj (C.f i).1 (C.f (nextIdx i)).1
          · exact Or.inl hr
          · exact False.elim (hF1 i ⟨hr, Or.inl h1⟩)
        · by_cases hr : G.Adj (C.f i).1 (C.f (nextIdx i)).1
          · exact Or.inl hr
          · exact False.elim (hF1 i ⟨hr, Or.inr h2⟩)
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr h4)
    }
    exact isTraceable_of_cycle_missing_one_delZ_addEdge_pub G z a₂ b₂ c hza₂ hzb₂ hzc hdegc
      Gstar2 (fun _ _ h => h) hk C2 (by simpa [C2, CycleVec.verts] using hc_not)

/-! ### Section 2: Unconditional `d_z = s - 1` Closure at `Δ = s` (`s ∈ {6, 7, 8, 9}`) -/

/-- **Unconditional `d_z = s - 1` Closure at `Δ = s` (`n = 3s`, `6 ≤ s ≤ 9`) (0 sorry)**:
    applies `exists_hoa_seed_of_sigma3_le_3d1_pub` + `hoa_theorem1` to `H = JoinK1 G`
    (`|V(H)| = 3s + 1`, `δ(H) = s`, `σ₃(H) = 3s + 2`), producing `|W| ≥ 6` and `2|S_W| + 4 ≤ 3s`,
    which feeds directly into `delZ_window_close_delta_eq_s` in both `z ∈ W` and `z ∉ W`! -/
theorem delZ_delta_eq_s_dz_eq_s_sub1 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ} (hs6 : 6 ≤ s) (hs9 : s ≤ 9)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z = s - 1)
    (hn : Fintype.card V = 3 * s)
    (htough : IsOneTough (G.induce {v : V | v ≠ z}))
    (hLs : Ls G < 2 * (s : ℝ)) :
    IsTraceable G := by
  classical
  by_contra hnotT
  let H := JoinK1 G
  have htoughH : IsOneTough H := joinK1_isOneTough_of_delZ G hConn z (by omega) htough
  have hcardH : Fintype.card (Option V) = 3 * s + 1 := by rw [Fintype.card_option, hn]
  have hdeg_some : ∀ x : V, G.degree x + 1 ≤ H.degree (some x) := fun x => by
    rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    have hsub : insert (none : Option V) ((G.neighborFinset x).image some) ⊆ H.neighborFinset (some x) := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · simp [H, JoinK1]
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw'
        exact (H.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset x y).mp hy)
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_insert_of_notMem (by simp),
         Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj h)] at hle
  have hdeg_none : 3 * s ≤ H.degree (none : Option V) := by
    rw [← H.card_neighborFinset_eq_degree]
    have hsub : Finset.univ.erase (none : Option V) ⊆ H.neighborFinset none := fun w hw => by
      cases w with
      | none => exact absurd rfl (Finset.mem_erase.mp hw).1
      | some x => simp [H, JoinK1]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardH] at hle; omega
  have hminH : ∀ w : Option V, s ≤ H.degree w := fun w => by
    cases w with
    | none => omega
    | some x =>
      have := hdeg_some x
      by_cases hxz : x = z
      · subst hxz; omega
      · have := hrest x hxz; omega
  have hdeg_ne_z : ∀ w : Option V, w ≠ some z → s + 1 ≤ H.degree w := fun w hw => by
    cases w with
    | none => omega
    | some x =>
      have hxz : x ≠ z := fun h => hw (congrArg some h)
      have := hdeg_some x; have := hrest x hxz; omega
  have hsigma3_3s2 : ∀ x y w : Option V, x ≠ y → x ≠ w → y ≠ w →
      ¬ H.Adj x y → ¬ H.Adj x w → ¬ H.Adj y w →
      3 * s + 2 ≤ H.degree x + H.degree y + H.degree w := fun x y w hxy hxw hyw _ _ _ => by
    by_cases hx : x = some z
    · have hy := hdeg_ne_z y (fun h => hxy (hx.trans h.symm))
      have hw := hdeg_ne_z w (fun h => hxw (hx.trans h.symm))
      have hxm := hminH x; omega
    · by_cases hy : y = some z
      · have hxm := hdeg_ne_z x hx
        have hw := hdeg_ne_z w (fun h => hyw (hy.trans h.symm))
        have hym := hminH y; omega
      · have hxm := hdeg_ne_z x hx; have hym := hdeg_ne_z y hy; have hwm := hminH w; omega
  have hsigma3_3s1 : ∀ x y w : Option V, x ≠ y → x ≠ w → y ≠ w →
      ¬ H.Adj x y → ¬ H.Adj x w → ¬ H.Adj y w →
      3 * s + 1 ≤ H.degree x + H.degree y + H.degree w := fun x y w h1 h2 h3 h4 h5 h6 =>
    (by omega : 3 * s + 1 ≤ 3 * s + 2).trans (hsigma3_3s2 x y w h1 h2 h3 h4 h5 h6)
  obtain ⟨ℓ, C₀, hmax⟩ := exists_max_cycleVec H (exists_cycle_of_minDeg_ge2 H (fun v => by have := hminH v; omega))
  have hℓ_le : ℓ ≤ Fintype.card (Option V) := by
    have hc := Finset.card_le_card (Finset.subset_univ C₀.verts); rwa [C₀.card_verts, Finset.card_univ] at hc
  have hℓ_lt : ℓ < Fintype.card (Option V) := by
    by_contra hge; exact hnotT (isTraceable_of_hamCycle_joinK1 G ((by omega : ℓ = Fintype.card (Option V)) ▸ C₀))
  have hdom_all : ∀ C : CycleVec H ℓ, ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ H.Adj x y := fun C x hx y hy =>
    bmsv_theorem5 H htoughH (fun a b c h1 h2 h3 h4 h5 h6 => by
      have := hsigma3_3s1 a b c h1 h2 h3 h4 h5 h6; omega) C hmax x y hx hy
  obtain ⟨C₁, v₁, hv₁, hdeg_v1⟩ := exists_hoa_seed_of_sigma3_le_3d1_pub H htoughH (d := s) (σ₃ := 3 * s + 1)
    (by omega) hminH C₀ hmax hdom_all hℓ_lt (by omega) (by omega) hsigma3_3s1
  have hseed3s2 : ∃ (C : CycleVec H ℓ) (v : Option V), v ∉ C.verts ∧ 3 * s + 2 ≤ 3 * H.degree v :=
    ⟨C₁, v₁, hv₁, by omega⟩
  obtain ⟨I, hI_indep, hI_card, hNI_card⟩ :=
    hoa_theorem1 H htoughH hmax hdom_all hℓ_lt (by omega : Fintype.card (Option V) ≤ 3 * s + 2) hsigma3_3s2 hseed3s2
  rw [hcardH] at hI_card hℓ_lt
  let N_I : Finset (Option V) := Finset.univ.filter (fun w : Option V => ∃ x ∈ I, H.Adj x w)
  change 2 * N_I.card + 2 ≤ ℓ at hNI_card
  have hI6 : 6 ≤ I.card := by omega
  have hnone_not_I : (none : Option V) ∉ I := fun hnone => by
    obtain ⟨x, hxI, hx_ne⟩ := Finset.exists_mem_ne (by omega : 1 < I.card) (none : Option V)
    exact hI_indep none hnone x hxI (by cases x with | none => exact absurd rfl hx_ne | some v => simp [H, JoinK1])
  have hnone_in_NI : (none : Option V) ∈ N_I := by
    obtain ⟨x, hxI⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxI, ?_⟩
    cases hx : x with | none => exact absurd (hx ▸ hxI) hnone_not_I | some v => simp [H, JoinK1]
  let W : Finset V := I.filterMap id (fun a b h => by cases a <;> cases b <;> simp_all)
  let S_W : Finset V := N_I.filterMap id (fun a b h => by cases a <;> cases b <;> simp_all)
  have hW_iff : ∀ v : V, v ∈ W ↔ (some v : Option V) ∈ I := fun v => by simp [W]
  have hSW_iff : ∀ v : V, v ∈ S_W ↔ (some v : Option V) ∈ N_I := fun v => by simp [S_W]
  have hW_card : W.card = I.card := by
    have hsub : I = W.image some := by ext x; cases x with | none => simp [hnone_not_I] | some v => simp [hW_iff]
    rw [hsub, Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj h)]
  have hSW_card : S_W.card + 1 = N_I.card := by
    have hsub : N_I = insert (none : Option V) (S_W.image some) := by
      ext x; cases x with | none => simp [hnone_in_NI] | some v => simp [hSW_iff]
    rw [hsub, Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj h)]
  have hdisj : Disjoint W S_W := Finset.disjoint_left.mpr fun x hxW hxSW => by
    obtain ⟨y, hyI, hyx⟩ := (Finset.mem_filter.mp ((hSW_iff x).mp hxSW)).2
    exact hI_indep y hyI (some x) ((hW_iff x).mp hxW) hyx
  have hW_nbr : ∀ w ∈ W, G.neighborFinset w ⊆ S_W := fun w hwW u hu => by
    rw [hSW_iff]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, some w, (hW_iff w).mp hwW, (G.mem_neighborFinset w u).mp hu⟩
  have hSW_ub : 2 * S_W.card + 4 ≤ 3 * s := by omega
  by_cases hzW : z ∈ W
  · have hzSW : z ∉ S_W := Finset.disjoint_left.mp hdisj hzW
    let W' := W.erase z
    have hW'5 : 5 ≤ W'.card := by dsimp [W']; rw [Finset.card_erase_of_mem hzW]; omega
    have hge := delZ_window_close_delta_eq_s G hConn z hs6 hs9 hrest (by omega) hn W' S_W
      (hdisj.mono_left (Finset.erase_subset _ _)) (Finset.notMem_erase _ _) hzSW
      (fun w hw => (Finset.erase_subset z _).trans (hW_nbr w (Finset.mem_erase.mp hw).2)) hW'5 hSW_ub
    linarith
  · let S_W' := S_W.erase z
    have hSW'_ub : 2 * S_W'.card + 4 ≤ 3 * s := by
      have hle : S_W'.card ≤ S_W.card := Finset.card_le_card (Finset.erase_subset z S_W)
      omega
    have hge := delZ_window_close_delta_eq_s G hConn z hs6 hs9 hrest (by omega) hn W S_W'
      (hdisj.mono_right (Finset.erase_subset _ _)) hzW (Finset.notMem_erase _ _)
      (fun w hw u hu => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1, hW_nbr w hw (Finset.mem_erase.mp hu).2⟩)
      (by omega) hSW'_ub
    linarith

/-! ### Section 3: Unconditional `d_z ≤ 5` Closure at `Δ = s` (`s ∈ {6, 7, 8, 9}`) -/

/-- Supergraph Hoa window extractor at `Δ = s` (`|V(H)| = 3s - 1`, `σ₃(H) ≥ 3s - 1`):
    if `H` is a 1-tough supergraph of `G - z` with `σ₃(H) ≥ 3s - 1`, every vertex of degree `s - 1`
    in `H` forms a clique in `H` (so any longest cycle missing only degree-`(s-1)` vertices misses
    exactly one vertex!), and `H` has neither a Hamiltonian cycle nor a cycle missing a single
    degree-`(s-1)` vertex, then `G` has a Hoa window `(W, S_W)` closed by `delZ_window_close_delta_eq_s`! -/
private lemma delZ_delta_eq_s_of_supergraph_clique_low [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ} (hs6 : 6 ≤ s) (hs9 : s ≤ 9)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (hn : Fintype.card V = 3 * s)
    (htough : IsOneTough (G.induce {v : V | v ≠ z}))
    (hLs : Ls G < 2 * (s : ℝ))
    (H : SimpleGraph ({v : V | v ≠ z} : Set V)) [DecidableRel H.Adj]
    (hsub : ∀ u v : ({v : V | v ≠ z} : Set V), (G.induce {v : V | v ≠ z}).Adj u v → H.Adj u v)
    (hnoHam : IsEmpty (CycleVec H (Fintype.card ({v : V | v ≠ z} : Set V))))
    (hlow_clique : ∀ x y : ({v : V | v ≠ z} : Set V), x ≠ y →
      H.degree x < s → H.degree y < s → H.Adj x y)
    (hnoMiss1 : ∀ (C : CycleVec H (3 * s - 2)) (c : ({v : V | v ≠ z} : Set V)),
      c ∉ C.verts → H.degree c < s → False) : False := by
  classical
  let G' := G.induce {v : V | v ≠ z}
  have hcardV' : Fintype.card ({v : V | v ≠ z} : Set V) = 3 * s - 1 := by
    rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]; omega
  have htoughH : IsOneTough H := isOneTough_of_subgraph G' H hsub htough
  have hminH : ∀ v : ({v : V | v ≠ z} : Set V), s - 1 ≤ H.degree v := fun v => by
    have h1 : s - 1 ≤ G'.degree v := delZ_degree_ge G z hrest v
    have h2 : G'.degree v ≤ H.degree v := by
      rw [← G'.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun u hu => (H.mem_neighborFinset v u).mpr (hsub v u ((G'.mem_neighborFinset v u).mp hu))
    omega
  have hsigma3 : ∀ x y w : ({v : V | v ≠ z} : Set V), x ≠ y → x ≠ w → y ≠ w →
      ¬ H.Adj x y → ¬ H.Adj x w → ¬ H.Adj y w →
      3 * s - 1 ≤ H.degree x + H.degree y + H.degree w := fun x y w hxy hxw hyw nxy nxw nyw => by
    by_cases hx : H.degree x < s
    · have hy : s ≤ H.degree y := by by_contra h; exact nxy (hlow_clique x y hxy hx (by omega))
      have hw : s ≤ H.degree w := by by_contra h; exact nxw (hlow_clique x w hxw hx (by omega))
      have hxm := hminH x; omega
    · by_cases hy : H.degree y < s
      · have hw : s ≤ H.degree w := by by_contra h; exact nyw (hlow_clique y w hyw hy (by omega))
        have hym := hminH y; omega
      · have hwm := hminH w; omega
  haveI : Nonempty ({v : V | v ≠ z} : Set V) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨ℓ, C₀, hmax⟩ := exists_max_cycleVec H (exists_cycle_of_minDeg_ge2 H (fun v => by have := hminH v; omega))
  have hℓ_le : ℓ ≤ Fintype.card ({v : V | v ≠ z} : Set V) := by
    have hc := Finset.card_le_card (Finset.subset_univ C₀.verts); rwa [C₀.card_verts, Finset.card_univ] at hc
  have hℓ_lt : ℓ < Fintype.card ({v : V | v ≠ z} : Set V) := by
    by_contra hge
    exact hnoHam.false ((by omega : ℓ = Fintype.card ({v : V | v ≠ z} : Set V)) ▸ C₀)
  have hdom_all : ∀ C : CycleVec H ℓ, ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ H.Adj x y := fun C x hx y hy =>
    bmsv_theorem5 H htoughH (fun a b c h1 h2 h3 h4 h5 h6 => by
      have := hsigma3 a b c h1 h2 h3 h4 h5 h6; omega) C hmax x y hx hy
  have hseed : ∃ v₀ : ({v : V | v ≠ z} : Set V), v₀ ∉ C₀.verts ∧ 3 * s - 1 ≤ 3 * H.degree v₀ := by
    by_contra hno; push Not at hno
    have hall_low : ∀ v : ({v : V | v ≠ z} : Set V), v ∉ C₀.verts → H.degree v < s := fun v hv => by
      have := hno v hv; omega
    obtain ⟨c, hc_not⟩ : ∃ c : ({v : V | v ≠ z} : Set V), c ∉ C₀.verts := by
      by_contra hall; push Not at hall
      have hc := congrArg Finset.card (Finset.eq_univ_iff_forall.mpr hall)
      rw [C₀.card_verts, Finset.card_univ] at hc; omega
    have hunique : ∀ w : ({v : V | v ≠ z} : Set V), w ∉ C₀.verts → w = c := fun w hw => by
      by_contra hne
      exact hdom_all C₀ w hw c hc_not (hlow_clique w c hne (hall_low w hw) (hall_low c hc_not))
    have hdiff_eq : Finset.univ \ C₀.verts = {c} := by
      ext w; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨hunique w, fun h => h ▸ hc_not⟩
    have hℓ_eq : ℓ = 3 * s - 2 := by
      have h1 := congrArg Finset.card hdiff_eq
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
          C₀.card_verts, Finset.card_singleton, hcardV'] at h1
      omega
    exact hnoMiss1 (hℓ_eq ▸ C₀) c (by subst hℓ_eq; exact hc_not) (hall_low c hc_not)
  obtain ⟨v₀, hv₀, hdeg_v0⟩ := hseed
  obtain ⟨I, hI_indep, hI_card, hNI_card⟩ :=
    hoa_theorem1 H htoughH hmax hdom_all hℓ_lt (by omega : Fintype.card ({v : V | v ≠ z} : Set V) ≤ 3 * s - 1)
      hsigma3 ⟨C₀, v₀, hv₀, hdeg_v0⟩
  rw [hcardV'] at hI_card hℓ_lt
  let N_I := Finset.univ.filter (fun w : ({v : V | v ≠ z} : Set V) => ∃ x ∈ I, H.Adj x w)
  let W : Finset V := I.image Subtype.val
  let S_W : Finset V := N_I.image Subtype.val
  have hW_card : W.card = I.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hSW_card : S_W.card = N_I.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hdisj : Disjoint W S_W := Finset.disjoint_left.mpr fun u huW huSW => by
    obtain ⟨a, haI, rfl⟩ := Finset.mem_image.mp huW
    obtain ⟨b, hbN, hba⟩ := Finset.mem_image.mp huSW
    have hab : b = a := Subtype.ext hba
    obtain ⟨x, hxI, hxb⟩ := (Finset.mem_filter.mp (hab ▸ hbN)).2
    exact hI_indep x hxI a haI hxb
  have hzW : z ∉ W := fun h => by obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h; exact a.2 ha
  have hzSW : z ∉ S_W := fun h => by obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h; exact a.2 ha
  have hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W := fun w hwW u hu => by
    obtain ⟨a, haI, rfl⟩ := Finset.mem_image.mp hwW
    obtain ⟨huz, huN⟩ := Finset.mem_erase.mp hu
    exact Finset.mem_image.mpr ⟨⟨u, huz⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, haI, hsub a ⟨u, huz⟩ ((G.mem_neighborFinset a.1 u).mp huN)⟩, rfl⟩
  have hge := delZ_window_close_delta_eq_s G hConn z hs6 hs9 hrest hdz hn W S_W hdisj hzW hzSW hW_nbr
    (by omega) (by change 2 * N_I.card + 2 ≤ ℓ at hNI_card; omega)
  linarith

/-- **5-Vertex Graph Structure Lemma (0 sorry)**:
    Every graph `F` on `≤ 5` vertices satisfies one of:
    1. `F` is a clique (`G'` works);
    2. `F` has a non-edge `ab` whose complement `F \ {a, b}` is a clique (`G*` works);
    3. `F` has a vertex `a` with a non-neighbor whose neighborhood `N_F(a)` is a clique (`Ga` works);
    4. `F` has two disjoint non-edges `a₁b₁, a₂b₂` whose complement has `≤ 1` vertex `c`, and if `c` exists
       then `c` is adjacent to at least one of `a₁, b₁, a₂, b₂` (`G2e` works)! -/
private lemma le5_structure {U : Type*} [Fintype U] [DecidableEq U]
    (F : SimpleGraph U) [DecidableRel F.Adj] (hcard : Fintype.card U ≤ 5) :
    (∀ x y : U, x ≠ y → F.Adj x y) ∨
    (∃ a b : U, a ≠ b ∧ ¬ F.Adj a b ∧
      ∀ x y : U, x ≠ y → x ≠ a → x ≠ b → y ≠ a → y ≠ b → F.Adj x y) ∨
    (∃ a b : U, a ≠ b ∧ ¬ F.Adj a b ∧
      ∀ x y : U, x ≠ y → F.Adj a x → F.Adj a y → F.Adj x y) ∨
    (∃ a₁ b₁ a₂ b₂ : U, a₁ ≠ b₁ ∧ ¬ F.Adj a₁ b₁ ∧ a₂ ≠ b₂ ∧ ¬ F.Adj a₂ b₂ ∧
      a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧
      ∀ c : U, c ≠ a₁ → c ≠ b₁ → c ≠ a₂ → c ≠ b₂ →
        F.Adj c a₁ ∨ F.Adj c b₁ ∨ F.Adj c a₂ ∨ F.Adj c b₂) := by
  classical
  by_cases hcl : ∀ x y : U, x ≠ y → F.Adj x y
  · exact Or.inl hcl
  push Not at hcl
  obtain ⟨a₁, b₁, ha₁b₁, hna₁b₁⟩ := hcl
  by_cases hrest_cl : ∀ x y : U, x ≠ y → x ≠ a₁ → x ≠ b₁ → y ≠ a₁ → y ≠ b₁ → F.Adj x y
  · exact Or.inr (Or.inl ⟨a₁, b₁, ha₁b₁, hna₁b₁, hrest_cl⟩)
  push Not at hrest_cl
  obtain ⟨a₂, b₂, ha₂b₂, ha₂a₁, ha₂b₁, hb₂a₁, hb₂b₁, hna₂b₂⟩ := hrest_cl
  by_cases hall_adj : ∀ c : U, c ≠ a₁ → c ≠ b₁ → c ≠ a₂ → c ≠ b₂ →
      F.Adj c a₁ ∨ F.Adj c b₁ ∨ F.Adj c a₂ ∨ F.Adj c b₂
  · exact Or.inr (Or.inr (Or.inr ⟨a₁, b₁, a₂, b₂, ha₁b₁, hna₁b₁, ha₂b₂, hna₂b₂,
      ha₂a₁.symm, hb₂a₁.symm, ha₂b₁.symm, hb₂b₁.symm, hall_adj⟩))
  push Not at hall_adj
  obtain ⟨c, hca₁, hcb₁, hca₂, hcb₂, hn1, hn2, hn3, hn4⟩ := hall_adj
  -- `c` has NO neighbors at all in `U` (since `|U| ≤ 5` and `{a₁, b₁, a₂, b₂, c} = univ`)!
  refine Or.inr (Or.inr (Or.inl ⟨c, a₁, hca₁, hn1, fun x y _ hcx _ => ?_⟩))
  exfalso
  have h5 : ({a₁, b₁, a₂, b₂, c} : Finset U).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [ha₁b₁, ha₂a₁.symm, hb₂a₁.symm, hca₁.symm]),
        Finset.card_insert_of_notMem (by simp [ha₂b₁.symm, hb₂b₁.symm, hcb₁.symm]),
        Finset.card_insert_of_notMem (by simp [ha₂b₂, hca₂.symm]),
        Finset.card_pair hcb₂.symm]
  have huniv : ({a₁, b₁, a₂, b₂, c} : Finset U) = Finset.univ :=
    Finset.eq_univ_of_card _ (by have := Finset.card_le_univ ({a₁, b₁, a₂, b₂, c} : Finset U); omega)
  have hx : x ∈ ({a₁, b₁, a₂, b₂, c} : Finset U) := huniv ▸ Finset.mem_univ x
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact hn1 hcx
  · exact hn2 hcx
  · exact hn3 hcx
  · exact hn4 hcx
  · exact F.loopless.irrefl x hcx

/-- **Unconditional `d_z ≤ 5` Closure at `Δ = s` (`n = 3s`, `6 ≤ s ≤ 9`) (0 sorry)**! -/
theorem delZ_delta_eq_s_dz_le_5 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ} (hs6 : 6 ≤ s) (hs9 : s ≤ 9)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz5 : G.degree z ≤ 5)
    (hn : Fintype.card V = 3 * s)
    (htough : IsOneTough (G.induce {v : V | v ≠ z}))
    (hLs : Ls G < 2 * (s : ℝ)) :
    IsTraceable G := by
  classical
  by_contra hnotT
  let G' := G.induce {v : V | v ≠ z}
  have hdz_lt : G.degree z < s := by omega
  let Lset : Finset V := Finset.univ.filter (fun v : V => v ≠ z ∧ G.Adj z v ∧ G.degree v = s)
  have hL_card : Lset.card ≤ 5 := by
    have hsub : Lset ⊆ G.neighborFinset z := fun v hv => (G.mem_neighborFinset z v).mpr (Finset.mem_filter.mp hv).2.2.1
    have hc := Finset.card_le_card hsub; rw [G.card_neighborFinset_eq_degree] at hc; omega
  have hdegG'_of_notL : ∀ v : ({v : V | v ≠ z} : Set V), v.1 ∉ Lset → s ≤ G'.degree v := fun v hv => by
    have hdv := hrest v.1 v.2
    rw [← G'.card_neighborFinset_eq_degree]
    have hsub : (G.neighborFinset v.1).erase z ⊆ (G'.neighborFinset v).image Subtype.val := fun u hu => by
      obtain ⟨huz, huN⟩ := Finset.mem_erase.mp hu
      exact Finset.mem_image.mpr ⟨⟨u, huz⟩, (G'.mem_neighborFinset v ⟨u, huz⟩).mpr ((G.mem_neighborFinset v.1 u).mp huN), rfl⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hle
    by_cases hzv : G.Adj z v.1
    · have hdeg_gt : s < G.degree v.1 := by
        by_contra hle'; exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2, hzv, by omega⟩)
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v.1 z).mpr hzv.symm), G.card_neighborFinset_eq_degree] at hle
      omega
    · have hznot : z ∉ G.neighborFinset v.1 := fun h => hzv ((G.mem_neighborFinset v.1 z).mp h).symm
      rw [Finset.erase_eq_of_notMem hznot, G.card_neighborFinset_eq_degree] at hle; omega
  have hcard_L : Fintype.card ({v : V // v ∈ Lset} : Type _) ≤ 5 := by
    rw [Fintype.card_coe]; exact hL_card
  let F : SimpleGraph {v : V // v ∈ Lset} := G.induce (Lset : Set V)
  rcases le5_structure F hcard_L with hcl | ⟨a, b, hab, hnab, hrest_cl⟩ | ⟨a, b, hab, hnab, hstar_cl⟩ |
      ⟨a₁, b₁, a₂, b₂, ha₁b₁, hna₁b₁, ha₂b₂, hna₂b₂, ha₁a₂, ha₁b₂, hb₁a₂, hb₁b₂, hall_adj⟩
  · -- Case 1: `Lset` is a clique ⇒ `H = G'`!
    refine delZ_delta_eq_s_of_supergraph_clique_low G hConn z hs6 hs9 hrest hdz_lt hn htough hLs
      G' (fun _ _ h => h) ⟨fun C => hnotT (isTraceable_of_hamCycle_delZ G hConn z C)⟩ ?_ ?_
    · intro x y hxy hx hy
      have hxL : x.1 ∈ Lset := by by_contra h; exact absurd (hdegG'_of_notL x h) (by omega)
      have hyL : y.1 ∈ Lset := by by_contra h; exact absurd (hdegG'_of_notL y h) (by omega)
      exact hcl ⟨x.1, hxL⟩ ⟨y.1, hyL⟩ (fun h => hxy (Subtype.ext (congrArg (fun u : {v : V // v ∈ Lset} => u.1) h)))
    · intro C c hc_not hc_low
      have hcL : c.1 ∈ Lset := by by_contra h; exact absurd (hdegG'_of_notL c h) (by omega)
      have hzc : G.Adj z c.1 := (Finset.mem_filter.mp hcL).2.2.1
      have hdegc : 2 ≤ G.degree c.1 := by have := hrest c.1 c.2; omega
      exact hnotT (isTraceable_of_cycle_missing_one_delZ_addEdge_pub G z c.1 c.1 c.1 hzc hzc hzc hdegc
        G' (fun _ _ h => Or.inl h) (by omega) C hc_not)
  · -- Case 2: `G* = G' + ab`!
    have hza : G.Adj z a.1 := (Finset.mem_filter.mp a.2).2.2.1
    have hzb : G.Adj z b.1 := (Finset.mem_filter.mp b.2).2.2.1
    have habV : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    let Gstar : SimpleGraph ({v : V | v ≠ z} : Set V) := {
      Adj := fun u w => G'.Adj u w ∨ (u.1 = a.1 ∧ w.1 = b.1) ∨ (u.1 = b.1 ∧ w.1 = a.1)
      symm := ⟨fun _ _ h => by rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inl h.symm; exact Or.inr (Or.inr ⟨h2, h1⟩); exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
      loopless := ⟨fun u h => by rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩; exact G'.loopless.irrefl _ h; exact habV (h1.symm.trans h2); exact habV (h2.symm.trans h1)⟩
    }
    have hdeg_boost : ∀ u w : ({v : V | v ≠ z} : Set V), ¬ G'.Adj u w → Gstar.Adj u w →
        G'.degree u + 1 ≤ Gstar.degree u := fun u w hnot hadj => by
      rw [← G'.card_neighborFinset_eq_degree, ← Gstar.card_neighborFinset_eq_degree]
      have hsub : insert w (G'.neighborFinset u) ⊆ Gstar.neighborFinset u := fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (Gstar.mem_neighborFinset u x).mpr hadj
        · exact (Gstar.mem_neighborFinset u x).mpr (Or.inl ((G'.mem_neighborFinset u x).mp hx'))
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_insert_of_notMem (fun h => hnot ((G'.mem_neighborFinset u w).mp h))] at hle
    have hdeg_ge_G' : ∀ u : ({v : V | v ≠ z} : Set V), G'.degree u ≤ Gstar.degree u := fun u => by
      rw [← G'.card_neighborFinset_eq_degree, ← Gstar.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun x hx => (Gstar.mem_neighborFinset u x).mpr (Or.inl ((G'.mem_neighborFinset u x).mp hx))
    have hlow_props : ∀ u : ({v : V | v ≠ z} : Set V), Gstar.degree u < s →
        u.1 ∈ Lset ∧ u.1 ≠ a.1 ∧ u.1 ≠ b.1 := fun u hu => by
      have huL : u.1 ∈ Lset := by by_contra h; have := hdegG'_of_notL u h; have := hdeg_ge_G' u; omega
      have hG'deg : s - 1 ≤ G'.degree u := delZ_degree_ge G z hrest u
      have hua : u.1 ≠ a.1 := fun h => by
        have h1 := hdeg_boost u ⟨b.1, hzb.ne.symm⟩ (fun had => hnab (by change G.Adj a.1 b.1; rw [← h]; exact had)) (Or.inr (Or.inl ⟨h, rfl⟩))
        omega
      have hub : u.1 ≠ b.1 := fun h => by
        have h1 := hdeg_boost u ⟨a.1, hza.ne.symm⟩ (fun had => hnab (by change G.Adj a.1 b.1; rw [← h]; exact had.symm)) (Or.inr (Or.inr ⟨h, rfl⟩))
        omega
      exact ⟨huL, hua, hub⟩
    refine delZ_delta_eq_s_of_supergraph_clique_low G hConn z hs6 hs9 hrest hdz_lt hn htough hLs
      Gstar (fun _ _ h => Or.inl h)
      ⟨fun C => hnotT (isTraceable_of_hamCycle_delZ_addTwoEdges G hConn z a.1 b.1 a.1 b.1 hza hzb hza hzb habV habV Gstar
        (fun _ _ h => by rcases h with h | h1 | h2; exact Or.inl h; exact Or.inr (Or.inl h1); exact Or.inr (Or.inr (Or.inl h2))) C)⟩
      ?_ ?_
    · intro x y hxy hx hy
      obtain ⟨hxL, hxa, hxb⟩ := hlow_props x hx
      obtain ⟨hyL, hya, hyb⟩ := hlow_props y hy
      exact Or.inl (hrest_cl ⟨x.1, hxL⟩ ⟨y.1, hyL⟩ (fun h => hxy (Subtype.ext (congrArg (fun u : {v : V // v ∈ Lset} => u.1) h)))
        (fun h => hxa (congrArg (fun u : {v : V // v ∈ Lset} => u.1) h)) (fun h => hxb (congrArg (fun u : {v : V // v ∈ Lset} => u.1) h))
        (fun h => hya (congrArg (fun u : {v : V // v ∈ Lset} => u.1) h)) (fun h => hyb (congrArg (fun u : {v : V // v ∈ Lset} => u.1) h)))
    · intro C c hc_not hc_low
      obtain ⟨hcL, _, _⟩ := hlow_props c hc_low
      have hzc : G.Adj z c.1 := (Finset.mem_filter.mp hcL).2.2.1
      have hdegc : 2 ≤ G.degree c.1 := by have := hrest c.1 c.2; omega
      exact hnotT (isTraceable_of_cycle_missing_one_delZ_addEdge_pub G z a.1 b.1 c.1 hza hzb hzc hdegc
        Gstar (fun _ _ h => h) (by omega) C hc_not)
  · -- Case 3: `Ga` (`contractStar` at `a`)!
    have hza : G.Adj z a.1 := (Finset.mem_filter.mp a.2).2.2.1
    have hzb : G.Adj z b.1 := (Finset.mem_filter.mp b.2).2.2.1
    have habV : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    let Ga : SimpleGraph ({v : V | v ≠ z} : Set V) := {
      Adj := fun u w => G'.Adj u w ∨ (u.1 = a.1 ∧ G.Adj z w.1 ∧ w.1 ≠ a.1) ∨ (w.1 = a.1 ∧ G.Adj z u.1 ∧ u.1 ≠ a.1)
      symm := ⟨fun _ _ h => by rcases h with h | h1 | h2; exact Or.inl h.symm; exact Or.inr (Or.inr h1); exact Or.inr (Or.inl h2)⟩
      loopless := ⟨fun u h => by rcases h with h | ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩; exact G'.loopless.irrefl _ h; exact h3 h1; exact h3 h1⟩
    }
    have hdeg_boost : ∀ u w : ({v : V | v ≠ z} : Set V), ¬ G'.Adj u w → Ga.Adj u w →
        G'.degree u + 1 ≤ Ga.degree u := fun u w hnot hadj => by
      rw [← G'.card_neighborFinset_eq_degree, ← Ga.card_neighborFinset_eq_degree]
      have hsub : insert w (G'.neighborFinset u) ⊆ Ga.neighborFinset u := fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (Ga.mem_neighborFinset u x).mpr hadj
        · exact (Ga.mem_neighborFinset u x).mpr (Or.inl ((G'.mem_neighborFinset u x).mp hx'))
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_insert_of_notMem (fun h => hnot ((G'.mem_neighborFinset u w).mp h))] at hle
    have hdeg_ge_G' : ∀ u : ({v : V | v ≠ z} : Set V), G'.degree u ≤ Ga.degree u := fun u => by
      rw [← G'.card_neighborFinset_eq_degree, ← Ga.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun x hx => (Ga.mem_neighborFinset u x).mpr (Or.inl ((G'.mem_neighborFinset u x).mp hx))
    have hlow_props : ∀ u : ({v : V | v ≠ z} : Set V), Ga.degree u < s →
        u.1 ∈ Lset ∧ u.1 ≠ a.1 ∧ G.Adj a.1 u.1 := fun u hu => by
      have huL : u.1 ∈ Lset := by by_contra h; have := hdegG'_of_notL u h; have := hdeg_ge_G' u; omega
      have hzu : G.Adj z u.1 := (Finset.mem_filter.mp huL).2.2.1
      have hG'deg : s - 1 ≤ G'.degree u := delZ_degree_ge G z hrest u
      have hua : u.1 ≠ a.1 := fun h => by
        have h1 := hdeg_boost u ⟨b.1, hzb.ne.symm⟩ (fun had => hnab (by change G.Adj a.1 b.1; rw [← h]; exact had)) (Or.inr (Or.inl ⟨h, hzb, habV.symm⟩))
        omega
      have hau : G.Adj a.1 u.1 := by
        by_contra hnot
        have h1 := hdeg_boost u ⟨a.1, hza.ne.symm⟩ (fun had => hnot had.symm) (Or.inr (Or.inr ⟨rfl, hzu, hua⟩))
        omega
      exact ⟨huL, hua, hau⟩
    refine delZ_delta_eq_s_of_supergraph_clique_low G hConn z hs6 hs9 hrest hdz_lt hn htough hLs
      Ga (fun _ _ h => Or.inl h)
      ⟨fun C => hnotT (isTraceable_of_hamCycle_delZ_contractStar G hConn z a.1 hza Ga
        (fun _ _ h => by rcases h with h | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩; exact Or.inl h; exact Or.inr (Or.inl ⟨h1, h2⟩); exact Or.inr (Or.inr ⟨h1, h2⟩)) C)⟩
      ?_ ?_
    · intro x y hxy hx hy
      obtain ⟨hxL, _, hax⟩ := hlow_props x hx
      obtain ⟨hyL, _, hay⟩ := hlow_props y hy
      exact Or.inl (hstar_cl ⟨x.1, hxL⟩ ⟨y.1, hyL⟩ (fun h => hxy (Subtype.ext (congrArg (fun u : {v : V // v ∈ Lset} => u.1) h))) hax hay)
    · intro C c hc_not hc_low
      obtain ⟨hcL, _, hac⟩ := hlow_props c hc_low
      have hzc : G.Adj z c.1 := (Finset.mem_filter.mp hcL).2.2.1
      exact hnotT (isTraceable_of_cycle_missing_one_delZ_contractStar G z a.1 c.1 hza hzc hac Ga
        (fun _ _ h => by rcases h with h | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩; exact Or.inl h; exact Or.inr (Or.inl ⟨h1, h2⟩); exact Or.inr (Or.inr ⟨h1, h2⟩))
        (by omega) C hc_not)
  · -- Case 4: `G2e = G' + a₁b₁ + a₂b₂`!
    have hza₁ : G.Adj z a₁.1 := (Finset.mem_filter.mp a₁.2).2.2.1
    have hzb₁ : G.Adj z b₁.1 := (Finset.mem_filter.mp b₁.2).2.2.1
    have hza₂ : G.Adj z a₂.1 := (Finset.mem_filter.mp a₂.2).2.2.1
    have hzb₂ : G.Adj z b₂.1 := (Finset.mem_filter.mp b₂.2).2.2.1
    have ha₁b₁V : a₁.1 ≠ b₁.1 := fun h => ha₁b₁ (Subtype.ext h)
    have ha₂b₂V : a₂.1 ≠ b₂.1 := fun h => ha₂b₂ (Subtype.ext h)
    have hdisjV : a₁.1 ≠ a₂.1 ∧ a₁.1 ≠ b₂.1 ∧ b₁.1 ≠ a₂.1 ∧ b₁.1 ≠ b₂.1 :=
      ⟨fun h => ha₁a₂ (Subtype.ext h), fun h => ha₁b₂ (Subtype.ext h),
       fun h => hb₁a₂ (Subtype.ext h), fun h => hb₁b₂ (Subtype.ext h)⟩
    let G2e : SimpleGraph ({v : V | v ≠ z} : Set V) := {
      Adj := fun u w => G'.Adj u w ∨ (u.1 = a₁.1 ∧ w.1 = b₁.1) ∨ (u.1 = b₁.1 ∧ w.1 = a₁.1) ∨
        (u.1 = a₂.1 ∧ w.1 = b₂.1) ∨ (u.1 = b₂.1 ∧ w.1 = a₂.1)
      symm := ⟨fun _ _ h => by
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
        · exact Or.inr (Or.inl ⟨h2, h1⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))⟩
      loopless := ⟨fun u h => by
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact G'.loopless.irrefl _ h
        · exact ha₁b₁V (h1.symm.trans h2)
        · exact ha₁b₁V (h2.symm.trans h1)
        · exact ha₂b₂V (h1.symm.trans h2)
        · exact ha₂b₂V (h2.symm.trans h1)⟩
    }
    have hdeg_boost : ∀ u w : ({v : V | v ≠ z} : Set V), ¬ G'.Adj u w → G2e.Adj u w →
        G'.degree u + 1 ≤ G2e.degree u := fun u w hnot hadj => by
      rw [← G'.card_neighborFinset_eq_degree, ← G2e.card_neighborFinset_eq_degree]
      have hsub : insert w (G'.neighborFinset u) ⊆ G2e.neighborFinset u := fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (G2e.mem_neighborFinset u x).mpr hadj
        · exact (G2e.mem_neighborFinset u x).mpr (Or.inl ((G'.mem_neighborFinset u x).mp hx'))
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_insert_of_notMem (fun h => hnot ((G'.mem_neighborFinset u w).mp h))] at hle
    have hdeg_ge_G' : ∀ u : ({v : V | v ≠ z} : Set V), G'.degree u ≤ G2e.degree u := fun u => by
      rw [← G'.card_neighborFinset_eq_degree, ← G2e.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun x hx => (G2e.mem_neighborFinset u x).mpr (Or.inl ((G'.mem_neighborFinset u x).mp hx))
    have hlow_props : ∀ u : ({v : V | v ≠ z} : Set V), G2e.degree u < s →
        u.1 ∈ Lset ∧ u.1 ≠ a₁.1 ∧ u.1 ≠ b₁.1 ∧ u.1 ≠ a₂.1 ∧ u.1 ≠ b₂.1 := fun u hu => by
      have huL : u.1 ∈ Lset := by by_contra h; have := hdegG'_of_notL u h; have := hdeg_ge_G' u; omega
      have hG'deg : s - 1 ≤ G'.degree u := delZ_degree_ge G z hrest u
      have h1 : u.1 ≠ a₁.1 := fun h => by
        have := hdeg_boost u ⟨b₁.1, hzb₁.ne.symm⟩ (fun had => hna₁b₁ (by change G.Adj a₁.1 b₁.1; rw [← h]; exact had)) (Or.inr (Or.inl ⟨h, rfl⟩))
        omega
      have h2 : u.1 ≠ b₁.1 := fun h => by
        have := hdeg_boost u ⟨a₁.1, hza₁.ne.symm⟩ (fun had => hna₁b₁ (by change G.Adj a₁.1 b₁.1; rw [← h]; exact had.symm)) (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))
        omega
      have h3 : u.1 ≠ a₂.1 := fun h => by
        have := hdeg_boost u ⟨b₂.1, hzb₂.ne.symm⟩ (fun had => hna₂b₂ (by change G.Adj a₂.1 b₂.1; rw [← h]; exact had)) (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))))
        omega
      have h4 : u.1 ≠ b₂.1 := fun h => by
        have := hdeg_boost u ⟨a₂.1, hza₂.ne.symm⟩ (fun had => hna₂b₂ (by change G.Adj a₂.1 b₂.1; rw [← h]; exact had.symm)) (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))))
        omega
      exact ⟨huL, h1, h2, h3, h4⟩
    refine delZ_delta_eq_s_of_supergraph_clique_low G hConn z hs6 hs9 hrest hdz_lt hn htough hLs
      G2e (fun _ _ h => Or.inl h)
      ⟨fun C => hnotT (isTraceable_of_hamCycle_delZ_addTwoEdges G hConn z a₁.1 b₁.1 a₂.1 b₂.1 hza₁ hzb₁ hza₂ hzb₂ ha₁b₁V ha₂b₂V G2e
        (fun _ _ h => h) C)⟩
      ?_ ?_
    · -- At most 1 vertex of `Lset` lies outside `{a₁, b₁, a₂, b₂}` since `|Lset| ≤ 5`!
      intro x y hxy hx hy
      exfalso
      obtain ⟨hxL, hxa1, hxb1, hxa2, hxb2⟩ := hlow_props x hx
      obtain ⟨hyL, hya1, hyb1, hya2, hyb2⟩ := hlow_props y hy
      have hsub : ({a₁.1, b₁.1, a₂.1, b₂.1, x.1, y.1} : Finset V) ⊆ Lset := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [a₁.2, b₁.2, a₂.2, b₂.2, hxL, hyL]
      have h6 : ({a₁.1, b₁.1, a₂.1, b₂.1, x.1, y.1} : Finset V).card = 6 := by
        rw [Finset.card_insert_of_notMem (by simp [ha₁b₁V, hdisjV.1, hdisjV.2.1, hxa1.symm, hya1.symm]),
            Finset.card_insert_of_notMem (by simp [hdisjV.2.2.1, hdisjV.2.2.2, hxb1.symm, hyb1.symm]),
            Finset.card_insert_of_notMem (by simp [ha₂b₂V, hxa2.symm, hya2.symm]),
            Finset.card_insert_of_notMem (by simp [hxb2.symm, hyb2.symm]),
            Finset.card_pair (fun h => hxy (Subtype.ext h))]
      have := Finset.card_le_card hsub; omega
    · intro C c hc_not hc_low
      obtain ⟨hcL, hca1, hcb1, hca2, hcb2⟩ := hlow_props c hc_low
      have hzc : G.Adj z c.1 := (Finset.mem_filter.mp hcL).2.2.1
      have hadj_one := hall_adj ⟨c.1, hcL⟩ (fun h => hca1 (congrArg Subtype.val h))
        (fun h => hcb1 (congrArg Subtype.val h)) (fun h => hca2 (congrArg Subtype.val h))
        (fun h => hcb2 (congrArg Subtype.val h))
      rcases hadj_one with h1 | h2 | h3 | h4
      · exact hnotT (isTraceable_of_cycle_missing_one_delZ_addTwoEdges_adj G z a₁.1 b₁.1 a₂.1 b₂.1 c.1
          hza₁ hzb₁ hza₂ hzb₂ hzc h1 hdisjV ha₁b₁V ha₂b₂V G2e (fun _ _ h => h) (by omega) C hc_not)
      · exact hnotT (isTraceable_of_cycle_missing_one_delZ_addTwoEdges_adj G z b₁.1 a₁.1 a₂.1 b₂.1 c.1
          hzb₁ hza₁ hza₂ hzb₂ hzc h2 ⟨hdisjV.2.2.1, hdisjV.2.2.2, hdisjV.1, hdisjV.2.1⟩ ha₁b₁V.symm ha₂b₂V G2e
          (fun _ _ h => by rcases h with h | h1 | h2 | h3 | h4; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h1)); exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (Or.inr (Or.inl h3))); exact Or.inr (Or.inr (Or.inr (Or.inr h4))))
          (by omega) C hc_not)
      · exact hnotT (isTraceable_of_cycle_missing_one_delZ_addTwoEdges_adj G z a₂.1 b₂.1 a₁.1 b₁.1 c.1
          hza₂ hzb₂ hza₁ hzb₁ hzc h3 ⟨hdisjV.1.symm, hdisjV.2.2.1.symm, hdisjV.2.1.symm, hdisjV.2.2.2.symm⟩ ha₂b₂V ha₁b₁V G2e
          (fun _ _ h => by rcases h with h | h1 | h2 | h3 | h4; exact Or.inl h; exact Or.inr (Or.inr (Or.inr (Or.inl h1))); exact Or.inr (Or.inr (Or.inr (Or.inr h2))); exact Or.inr (Or.inl h3); exact Or.inr (Or.inr (Or.inl h4)))
          (by omega) C hc_not)
      · exact hnotT (isTraceable_of_cycle_missing_one_delZ_addTwoEdges_adj G z b₂.1 a₂.1 a₁.1 b₁.1 c.1
          hzb₂ hza₂ hza₁ hzb₁ hzc h4 ⟨hdisjV.2.1.symm, hdisjV.2.2.2.symm, hdisjV.1.symm, hdisjV.2.2.1.symm⟩ ha₂b₂V.symm ha₁b₁V G2e
          (fun _ _ h => by rcases h with h | h1 | h2 | h3 | h4; exact Or.inl h; exact Or.inr (Or.inr (Or.inr (Or.inl h1))); exact Or.inr (Or.inr (Or.inr (Or.inr h2))); exact Or.inr (Or.inr (Or.inl h3)); exact Or.inr (Or.inl h4))
          (by omega) C hc_not)

/-! ### Section 4: Complete Unconditional `1`-Tough Closures for `(s = 6, n = 18)` and `(s = 7, n = 21)` -/

/-- **Complete unconditional `1`-tough closure for `s = 6, n = 18` (`Δ = 6`)** (0 sorry). -/
theorem delZ_s6_n18_oneTough_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 6 ≤ G.degree v)
    (hdz : G.degree z < 6) (hn18 : Fintype.card V = 18)
    (htough : IsOneTough (G.induce {v : V | v ≠ z}))
    (hLs : Ls G < 12) : IsTraceable G :=
  delZ_delta_eq_s_dz_le_5 G hConn z (s := 6) (by omega) (by omega) hrest (by omega) hn18 htough (by norm_num; exact hLs)

/-- **Complete unconditional `1`-tough closure for `s = 7, n = 21` (`Δ = 7`)** (0 sorry). -/
theorem delZ_s7_n21_oneTough_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 7 ≤ G.degree v)
    (hdz : G.degree z < 7) (hn21 : Fintype.card V = 21)
    (htough : IsOneTough (G.induce {v : V | v ≠ z}))
    (hLs : Ls G < 14) : IsTraceable G := by
  by_cases hdz5 : G.degree z ≤ 5
  · exact delZ_delta_eq_s_dz_le_5 G hConn z (s := 7) (by omega) (by omega) hrest hdz5 hn21 htough (by norm_num; exact hLs)
  · exact delZ_delta_eq_s_dz_eq_s_sub1 G hConn z (s := 7) (by omega) (by omega) hrest (by omega) hn21 htough (by norm_num; exact hLs)

#print axioms WOWII190.isTraceable_of_cycle_missing_one_delZ_contractStar
#print axioms WOWII190.isTraceable_of_cycle_missing_one_delZ_addEdge_pub
#print axioms WOWII190.isTraceable_of_cycle_missing_one_delZ_addTwoEdges_adj
#print axioms WOWII190.delZ_delta_eq_s_dz_eq_s_sub1
#print axioms WOWII190.delZ_delta_eq_s_dz_le_5
#print axioms WOWII190.delZ_s6_n18_oneTough_uncond
#print axioms WOWII190.delZ_s7_n21_oneTough_uncond

end WOWII190
