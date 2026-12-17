import WOWII190.HoaTheorem1
import WOWII190.BMSVThm5
import WOWII190.Absorption
import WOWII190.ToughMaster

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## `G' = G - z` Window Extraction & `2s + 1 ≤ n ≤ 2s + 4` Closure (`DelZ_Window.lean`, 0 sorry)
Provides for `δ(G) < s` (`∀ v ≠ z, s ≤ G.degree v`):
1. `exists_cycle_of_minDeg_ge2`: every graph on nonempty `W` with `δ ≥ 2` has a cycle of length `≥ 3`.
2. `isTraceable_of_hamCycle_delZ`: if `G` is connected and `G - z` has a Hamiltonian cycle, `IsTraceable G`.
3. `delZ_degree_ge`: degree transfer from `G` to `G' = G - z`.
4. `delZ_hoa_window_extract`: applies `bmsv_theorem5` + `hoa_theorem1` directly to 1-tough
   non-Hamiltonian `G' = G - z` (`1 ≤ Δ ≤ s - 2`, `σ₃ = 3s - 3`, 1-line seed!), extracting
   `W, S_W : Finset V` avoiding `z` with `s + 3 ≤ W.card + Δ` and `2 * S_W.card + 4 ≤ 2s + Δ`.
5. `delZ_close_2s1_to_2s4`: closes ALL `2s + 1 ≤ n ≤ 2s + 4` (`s ≥ 10`) directly from
   `IsOneTough (G - z)` and `Ls G < 2s`!
-/

/-- Every finite graph on a nonempty vertex type with `δ(H) ≥ 2` contains a cycle of length `≥ 3`. -/
lemma exists_cycle_of_minDeg_ge2 {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hmin2 : ∀ v : W, 2 ≤ H.degree v) :
    ∃ ℓ : ℕ, 3 ≤ ℓ ∧ Nonempty (CycleVec H ℓ) := by
  obtain ⟨k, P, hmax⟩ := exists_max_pathVec H
  have hN0_sub : H.neighborFinset (P.f 0) ⊆ Finset.univ.image P.f := by
    intro w hw
    have hadj : H.Adj (P.f 0) w := (H.mem_neighborFinset _ _).mp hw
    by_contra hnot
    have hw_range : w ∉ Set.range P.f := by
      rintro ⟨j, rfl⟩; exact hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
    exact max_path_not_adj_outside_start P hmax hw_range hadj
  have hdeg0 : 2 ≤ (H.neighborFinset (P.f 0)).card := by
    rw [H.card_neighborFinset_eq_degree]; exact hmin2 (P.f 0)
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    have hle := Finset.card_le_card hN0_sub
    have himg : (Finset.univ.image P.f).card ≤ k + 1 := by
      calc (Finset.univ.image P.f).card ≤ (Finset.univ : Finset (Fin (k + 1))).card := Finset.card_image_le
        _ = k + 1 := by simp
    omega
  let S : Finset (Fin (k + 1)) := Finset.univ.filter (fun i : Fin (k + 1) => H.Adj (P.f 0) (P.f i))
  have hS_card : 2 ≤ S.card := by
    have hsub : H.neighborFinset (P.f 0) ⊆ S.image P.f := by
      intro w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hN0_sub hw)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.mem_neighborFinset _ _).mp hw⟩, rfl⟩
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    omega
  have h0_notS : (0 : Fin (k + 1)) ∉ S := by
    intro h; exact H.loopless.irrefl _ (Finset.mem_filter.mp h).2
  have hex_ge2 : ∃ i ∈ S, 2 ≤ i.1 := by
    by_contra hno; push Not at hno
    have hsub : S ⊆ {⟨1, by omega⟩} := by
      intro i hi
      have hlt := hno i hi
      have hne0 : i.1 ≠ 0 := fun h0 => h0_notS (by convert hi; exact Fin.ext h0.symm)
      rw [Finset.mem_singleton]; exact Fin.ext (by dsimp; omega)
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this; omega
  obtain ⟨j, hjS, hj2⟩ := hex_ge2
  have h0j : H.Adj (P.f 0) (P.f j) := (Finset.mem_filter.mp hjS).2
  refine ⟨j.1 + 1, by omega, ⟨{
    hm := by omega
    f := fun t => P.f ⟨t.1, by omega⟩
    inj := fun a b hab => Fin.ext (by have := congrArg Fin.val (P.inj hab); dsimp at this; exact this)
    adj := fun t => by
      by_cases ht : t.1 < j.1
      · have hmod : (t.1 + 1) % (j.1 + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have := P.adj ⟨t.1, by omega⟩
        convert this using 2 <;> (apply Fin.ext; simp [hmod])
      · have hteq : t.1 = j.1 := by omega
        have hmod : (t.1 + 1) % (j.1 + 1) = 0 := by rw [hteq, Nat.mod_self]
        convert h0j.symm using 2
        · apply Fin.ext; exact hteq
        · apply Fin.ext; exact hmod
  }⟩⟩

/-- If `G` is connected on nontrivial `V` and `G - z` has a Hamiltonian cycle, then `G` is traceable. -/
theorem isTraceable_of_hamCycle_delZ [Nontrivial V] (G : SimpleGraph V) (hConn : G.Connected) (z : V)
    (C : CycleVec (G.induce {v : V | v ≠ z}) (Fintype.card ({v : V | v ≠ z} : Set V))) :
    IsTraceable G := by
  set m := Fintype.card ({v : V | v ≠ z} : Set V)
  have hm_eq : m = Fintype.card V - 1 := by
    dsimp [m]
    rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
  have hm3 : 3 ≤ m := C.hm
  obtain ⟨y0, hy0⟩ := exists_ne z
  obtain ⟨p⟩ := hConn z y0
  have hex_adj : ∃ u : ({v : V | v ≠ z} : Set V), G.Adj z u.1 := by
    cases p with
    | nil => exact absurd rfl hy0
    | @cons _ w _ hadj _ => exact ⟨⟨w, (G.ne_of_adj hadj).symm⟩, hadj⟩
  obtain ⟨u, hzu⟩ := hex_adj
  have hbij : Function.Bijective C.f :=
    (Fintype.bijective_iff_injective_and_card C.f).mpr ⟨C.inj, Fintype.card_fin _⟩
  obtain ⟨r, hr⟩ := hbij.2 u
  let Pfull : PathVec G m := {
    f := fun t => if h : t.1 = 0 then z
      else (C.f ⟨(r.1 + (t.1 - 1)) % m, Nat.mod_lt _ (by omega)⟩).1
    inj := by
      intro a b hab
      dsimp only at hab
      by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
      · exact Fin.ext (by omega)
      · rw [dif_pos ha, dif_neg hb] at hab
        exact absurd hab.symm (C.f _).2
      · rw [dif_neg ha, dif_pos hb] at hab
        exact absurd hab (C.f _).2
      · rw [dif_neg ha, dif_neg hb] at hab
        have heq := C.inj (Subtype.ext hab)
        have hmod := congrArg Fin.val heq
        dsimp at hmod
        have hr_lt : r.1 < m := r.2
        have ha_lt : a.1 < m + 1 := a.2
        have hb_lt : b.1 < m + 1 := b.2
        have hsub : a.1 - 1 = b.1 - 1 := by
          by_cases hlea : r.1 + (a.1 - 1) < m
          · by_cases hleb : r.1 + (b.1 - 1) < m
            · rw [Nat.mod_eq_of_lt hlea, Nat.mod_eq_of_lt hleb] at hmod; omega
            · have hmb : (r.1 + (b.1 - 1)) % m = r.1 + (b.1 - 1) - m := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [Nat.mod_eq_of_lt hlea, hmb] at hmod; omega
          · by_cases hleb : r.1 + (b.1 - 1) < m
            · have hma : (r.1 + (a.1 - 1)) % m = r.1 + (a.1 - 1) - m := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hma, Nat.mod_eq_of_lt hleb] at hmod; omega
            · have hma : (r.1 + (a.1 - 1)) % m = r.1 + (a.1 - 1) - m := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              have hmb : (r.1 + (b.1 - 1)) % m = r.1 + (b.1 - 1) - m := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hma, hmb] at hmod; omega
        exact Fin.ext (by omega)
    adj := fun t => by
      simp only [Fin.val_castSucc, Fin.val_succ]
      by_cases ht : t.1 = 0
      · have ht1 : ¬ (t.1 + 1 = 0) := by omega
        rw [dif_pos ht, dif_neg ht1]
        have hr0 : (⟨(r.1 + (t.1 + 1 - 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = r := by
          apply Fin.ext; dsimp
          have : r.1 + t.1 = r.1 := by omega
          rw [this, Nat.mod_eq_of_lt r.2]
        rw [hr0, hr]; exact hzu
      · have ht1 : ¬ (t.1 + 1 = 0) := by omega
        rw [dif_neg ht, dif_neg ht1]
        let idx : Fin m := ⟨(r.1 + (t.1 - 1)) % m, Nat.mod_lt _ (by omega)⟩
        have hnext : (⟨(r.1 + (t.1 + 1 - 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
            ⟨(idx.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp [idx]
          have : r.1 + t.1 = (r.1 + (t.1 - 1)) + 1 := by omega
          rw [this, ← Nat.mod_add_mod]
        rw [hnext]; exact C.adj idx }
  exact ⟨Pfull.f 0, Pfull.f (Fin.last m),
    PathVec.toWalkAux m Pfull.f Pfull.adj,
    Pfull.isHamiltonian_of_card_eq (by omega)⟩

/-- Degree transfer from `G` to `G' = G.induce {v | v ≠ z}`. -/
lemma delZ_degree_ge (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    {s : ℕ} (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v) (v : ({v : V | v ≠ z} : Set V)) :
    s - 1 ≤ (G.induce {v : V | v ≠ z}).degree v := by
  let G' := G.induce {v : V | v ≠ z}
  have h1 := hrest v.1 v.2
  rw [← G.card_neighborFinset_eq_degree] at h1
  rw [← G'.card_neighborFinset_eq_degree]
  have hsub : (G.neighborFinset v.1).erase z ⊆ (G'.neighborFinset v).image Subtype.val := by
    intro w hw
    rw [Finset.mem_erase, G.mem_neighborFinset] at hw
    refine Finset.mem_image.mpr ⟨⟨w, hw.1⟩, ?_, rfl⟩
    rw [G'.mem_neighborFinset]; exact hw.2
  have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
  by_cases hz : z ∈ G.neighborFinset v.1
  · have := Finset.card_erase_of_mem hz; omega
  · rw [Finset.erase_eq_of_notMem hz] at hle; omega

/-- **Hoa Window Extraction directly on `G' = G - z` (`1 ≤ Δ ≤ s - 2`, 0 sorry!)**:
Uses `bmsv_theorem5` + `hoa_theorem1` on `G'` with `σ₃ = 3s - 3` (every vertex of `G'` satisfies
`3 * deg_{G'}(v) ≥ 3s - 3`, giving a 1-line seed!). -/
theorem delZ_hoa_window_extract [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ : ℕ} (hs : 6 ≤ s) (hΔ1 : 1 ≤ Δ) (hΔ_le : Δ ≤ s - 2)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hn : Fintype.card V = 2 * s + Δ)
    (htough : IsOneTough (G.induce {v : V | v ≠ z}))
    (hnotT : ¬ IsTraceable G) :
    ∃ W S_W : Finset V,
      W.Nonempty ∧ Disjoint W S_W ∧ z ∉ W ∧ z ∉ S_W ∧
      (∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W) ∧
      s + 3 ≤ W.card + Δ ∧
      2 * S_W.card + 4 ≤ 2 * s + Δ := by
  let G' := G.induce {v : V | v ≠ z}
  have hcardV' : Fintype.card ({v : V | v ≠ z} : Set V) = 2 * s + Δ - 1 := by
    rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]; omega
  haveI : Nonempty ({v : V | v ≠ z} : Set V) := Fintype.card_pos_iff.mp (by omega)
  have hminG' : ∀ v : ({v : V | v ≠ z} : Set V), s - 1 ≤ G'.degree v := delZ_degree_ge G z hrest
  have hcyc3 : ∃ ℓ : ℕ, 3 ≤ ℓ ∧ Nonempty (CycleVec G' ℓ) :=
    exists_cycle_of_minDeg_ge2 G' (fun v => by have := hminG' v; omega)
  obtain ⟨ℓ, C₀, hmax⟩ := exists_max_cycleVec G' hcyc3
  have hℓ_le : ℓ ≤ Fintype.card ({v : V | v ≠ z} : Set V) := by
    have hc := Finset.card_le_card (Finset.subset_univ C₀.verts)
    rwa [C₀.card_verts, Finset.card_univ] at hc
  have hℓ_lt : ℓ < Fintype.card ({v : V | v ≠ z} : Set V) := by
    by_contra hge
    have hℓ_eq : ℓ = Fintype.card ({v : V | v ≠ z} : Set V) := by omega
    exact hnotT (isTraceable_of_hamCycle_delZ G hConn z (hℓ_eq ▸ C₀))
  have hv₀_ex : ∃ v₀ : ({v : V | v ≠ z} : Set V), v₀ ∉ C₀.verts := by
    by_contra hall; push Not at hall
    have hc := congrArg Finset.card (Finset.eq_univ_iff_forall.mpr hall)
    rw [C₀.card_verts, Finset.card_univ] at hc; omega
  obtain ⟨v₀, hv₀⟩ := hv₀_ex
  have hσ3_ge : Fintype.card ({v : V | v ≠ z} : Set V) ≤ 3 * s - 3 := by omega
  have hsigma3 : ∀ x y w : ({v : V | v ≠ z} : Set V), x ≠ y → x ≠ w → y ≠ w →
      ¬ G'.Adj x y → ¬ G'.Adj x w → ¬ G'.Adj y w →
      3 * s - 3 ≤ G'.degree x + G'.degree y + G'.degree w := by
    intro x y w _ _ _ _ _ _
    have := hminG' x; have := hminG' y; have := hminG' w; omega
  have hdom_all : ∀ C : CycleVec G' ℓ, ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ G'.Adj x y := fun C x hx y hy =>
    bmsv_theorem5 G' htough (fun a b c h1 h2 h3 h4 h5 h6 => hσ3_ge.trans (hsigma3 a b c h1 h2 h3 h4 h5 h6))
      C hmax x y hx hy
  have hseed : ∃ (C : CycleVec G' ℓ) (v : ({v : V | v ≠ z} : Set V)),
      v ∉ C.verts ∧ 3 * s - 3 ≤ 3 * G'.degree v :=
    ⟨C₀, v₀, hv₀, by have := hminG' v₀; omega⟩
  obtain ⟨I, hI_indep, hI_card, hNI_card⟩ :=
    hoa_theorem1 G' htough hmax hdom_all hℓ_lt hσ3_ge hsigma3 hseed
  let N_I : Finset ({v : V | v ≠ z} : Set V) :=
    Finset.univ.filter (fun w : ({v : V | v ≠ z} : Set V) => ∃ x ∈ I, G'.Adj x w)
  have hNI_card' : 2 * N_I.card + 2 ≤ ℓ := hNI_card
  let W : Finset V := I.image Subtype.val
  let S_W : Finset V := N_I.image Subtype.val
  have hW_card : W.card = I.card := Finset.card_image_of_injective I Subtype.val_injective
  have hSW_card : S_W.card = N_I.card := Finset.card_image_of_injective N_I Subtype.val_injective
  refine ⟨W, S_W, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.card_pos.mp (by omega)
  · rw [Finset.disjoint_left]; intro x hxW hxSW
    obtain ⟨a, haI, rfl⟩ := Finset.mem_image.mp hxW
    obtain ⟨b, hbN, hba⟩ := Finset.mem_image.mp hxSW
    have hab : b = a := Subtype.ext hba
    subst hab
    obtain ⟨y, hyI, hyb⟩ := (Finset.mem_filter.mp hbN).2
    exact hI_indep y hyI b haI hyb
  · intro hz; obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hz; exact a.2 ha
  · intro hz; obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hz; exact a.2 ha
  · intro w hwW u hu
    obtain ⟨a, haI, rfl⟩ := Finset.mem_image.mp hwW
    obtain ⟨huz, huN⟩ := Finset.mem_erase.mp hu
    refine Finset.mem_image.mpr ⟨⟨u, huz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, haI, ?_⟩, rfl⟩
    exact (G.mem_neighborFinset a.1 u).mp huN
  · omega
  · omega

/-- **Unconditional Closure of `2s + 1 ≤ n ≤ 2s + 4` for `δ(G) < s` (`s ≥ 10`, 0 sorry!)**:
Given `G` connected, `10 ≤ s`, `∀ v ≠ z, s ≤ G.degree v`, `G.degree z < s`,
`2s + 1 ≤ n ≤ 2s + 4`, `IsOneTough (G - z)`, and `Ls G < 2s`, `G` is traceable! -/
theorem delZ_close_2s1_to_2s4 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ} (hs : 10 ≤ s)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (hn_lo : 2 * s + 1 ≤ Fintype.card V)
    (hn_hi : Fintype.card V ≤ 2 * s + 4)
    (htough : IsOneTough (G.induce {v : V | v ≠ z}))
    (hLs : Ls G < 2 * (s : ℝ)) :
    IsTraceable G := by
  by_contra hnotT
  set Δ := Fintype.card V - 2 * s
  have hΔ1 : 1 ≤ Δ := by omega
  have hΔ4 : Δ ≤ 4 := by omega
  have hn_eq : Fintype.card V = 2 * s + Δ := by omega
  obtain ⟨W, S_W, hWne, hdisj, hzW, hzSW, hW_nbr, hW_card, hSW_hi⟩ :=
    delZ_hoa_window_extract G hConn z (by omega) hΔ1 (by omega) hrest hn_eq htough hnotT
  by_cases hΔ3 : Δ ≤ 3
  · -- Δ ∈ {1, 2, 3}: |W| ≥ s, |S_W| ≤ s - 1 ⇒ direct contradiction to `IsOneTough (G - z)`!
    let V' := ({v : V | v ≠ z} : Set V)
    let S' : Finset V' := Finset.univ.filter (fun v : V' => v.1 ∈ S_W)
    have hS'_card : S'.card = S_W.card := by
      have himg : S'.image Subtype.val = S_W := by
        ext x; simp only [S', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, ha, hax⟩ => hax ▸ ha, fun hx => ⟨⟨x, fun h => hzSW (h ▸ hx)⟩, hx, rfl⟩⟩
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    have hS'_ne : S'.Nonempty := by
      obtain ⟨w₀, hw₀⟩ := hWne
      have h1 : (G.neighborFinset w₀).erase z ⊆ S_W := hW_nbr w₀ hw₀
      have h2 : s - 1 ≤ ((G.neighborFinset w₀).erase z).card := by
        have := hrest w₀ (fun h => hzW (h ▸ hw₀))
        rw [← G.card_neighborFinset_eq_degree] at this
        by_cases hz : z ∈ G.neighborFinset w₀
        · have := Finset.card_erase_of_mem hz; omega
        · rw [Finset.erase_eq_of_notMem hz]; omega
      have : 0 < S_W.card := lt_of_lt_of_le (by omega) (Finset.card_le_card h1)
      exact Finset.card_pos.mp (by omega)
    let W' : Finset V' := Finset.univ.filter (fun v : V' => v.1 ∈ W)
    have hW'_card : W'.card = W.card := by
      have himg : W'.image Subtype.val = W := by
        ext x; simp only [W', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, ha, hax⟩ => hax ▸ ha, fun hx => ⟨⟨x, fun h => hzW (h ▸ hx)⟩, hx, rfl⟩⟩
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    have hle_W : S'.card + 1 ≤ W'.card := by omega
    obtain ⟨W0, hW0_sub, hW0_card⟩ := Finset.exists_subset_card_eq hle_W
    let e : W0 ≃ Fin (S'.card + 1) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hW0_card])
    let f : {w : V' // w ∉ S'} → Fin (S'.card + 1) := fun w =>
      if hw : w.1 ∈ W0 then e ⟨w.1, hw⟩ else ⟨0, Nat.zero_lt_succ _⟩
    have hf_surj : Function.Surjective f := by
      intro i
      let x := e.symm i
      have hxW : x.1.1 ∈ W := (Finset.mem_filter.mp (hW0_sub x.2)).2
      have hx_notS' : x.1 ∉ S' := fun h => Finset.disjoint_left.mp hdisj hxW (Finset.mem_filter.mp h).2
      refine ⟨⟨x.1, hx_notS'⟩, ?_⟩
      dsimp only [f]; rw [dif_pos x.2]; exact e.apply_symm_apply i
    obtain ⟨u, v, huv, hne⟩ := htough S' hS'_ne f hf_surj
    have hu_not : u.1 ∉ W0 := by
      intro huW0
      have hvSW : v.1.1 ∈ S_W := hW_nbr u.1.1 (Finset.mem_filter.mp (hW0_sub huW0)).2
        (Finset.mem_erase.mpr ⟨v.1.2, (G.mem_neighborFinset u.1.1 v.1.1).mpr huv⟩)
      exact v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvSW⟩)
    have hv_not : v.1 ∉ W0 := by
      intro hvW0
      have huSW : u.1.1 ∈ S_W := hW_nbr v.1.1 (Finset.mem_filter.mp (hW0_sub hvW0)).2
        (Finset.mem_erase.mpr ⟨u.1.2, (G.mem_neighborFinset v.1.1 u.1.1).mpr huv.symm⟩)
      exact u.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huSW⟩)
    apply hne
    dsimp only [f]; rw [dif_neg hu_not, dif_neg hv_not]
  · -- Δ = 4 (n = 2s + 4): |W| ≥ s - 1, |S_W| ≤ s
    have hΔeq4 : Δ = 4 := by omega
    have hW_ge : s - 1 ≤ W.card := by omega
    have hSW_le : S_W.card ≤ s := by omega
    let T := (Finset.univ.erase z) \ (W ∪ S_W)
    have hz_not_WSW : z ∉ W ∪ S_W := fun h => (Finset.mem_union.mp h).elim hzW hzSW
    have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), Finset.mem_univ x⟩
    have hT_card : T.card = 2 * s + 3 - W.card - S_W.card := by
      dsimp [T]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hWSW_sub,
          Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
          Finset.card_union_of_disjoint hdisj]; omega
    have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := by
      intro x hxT w hwW hxw
      have hxz : x ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxT).1).1
      have hxSW : x ∈ S_W := hW_nbr w hwW (Finset.mem_erase.mpr ⟨hxz, (G.mem_neighborFinset w x).mpr hxw.symm⟩)
      exact (Finset.mem_sdiff.mp hxT).2 (Finset.mem_union_right _ hxSW)
    have hLs2 : (2 * s : ℝ) ≤ Ls G := by
      by_cases hnotAllZ : ∃ b₁ ∈ W, ¬ G.Adj b₁ z
      · -- Subcase 1: ∃ b₁ ∈ W \ N_G(z) ⇒ N_G(b₁) = S_W, |S_W| = s, |T| ≤ 4!
        obtain ⟨b₁, hb₁W, hb₁_notz⟩ := hnotAllZ
        have hb₁_sub : G.neighborFinset b₁ ⊆ S_W := by
          intro u hu
          have huz : u ≠ z := fun h => hb₁_notz (h ▸ (G.mem_neighborFinset b₁ u).mp hu)
          exact hW_nbr b₁ hb₁W (Finset.mem_erase.mpr ⟨huz, hu⟩)
        have hb₁_deg : s ≤ (G.neighborFinset b₁).card := by
          rw [G.card_neighborFinset_eq_degree]; exact hrest b₁ (fun h => hzW (h ▸ hb₁W))
        have hSW_eq : S_W.card = s := by have := Finset.card_le_card hb₁_sub; omega
        have hNb1_eq : G.neighborFinset b₁ = S_W :=
          Finset.eq_of_subset_of_card_le hb₁_sub (by omega)
        have hT_le4 : T.card ≤ 4 := by omega
        have hW_hit2 : ∀ U : Finset V, U ⊆ S_W → 2 ≤ U.card → ∀ w ∈ W, ∃ u ∈ U, G.Adj u w := by
          intro U hUsub hU2 w hwW
          by_contra hno; push Not at hno
          have hsub : (G.neighborFinset w).erase z ⊆ S_W \ U := fun u hu =>
            Finset.mem_sdiff.mpr ⟨hW_nbr w hwW hu, fun huU => hno u huU ((G.mem_neighborFinset w u).mp (Finset.mem_erase.mp hu).2).symm⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUsub] at hle
          have hdw := hrest w (fun h => hzW (h ▸ hwW))
          rw [← G.card_neighborFinset_eq_degree] at hdw
          have her : s - 1 ≤ ((G.neighborFinset w).erase z).card := by
            by_cases hz : z ∈ G.neighborFinset w
            · have := Finset.card_erase_of_mem hz; omega
            · rw [Finset.erase_eq_of_notMem hz]; omega
          omega
        by_cases hCaseA : ∃ x ∈ T, 4 ≤ (S_W \ G.neighborFinset x).card
        · -- Case A: x misses ≥ 4 of S_W ⇒ x dominates ALL of T AND z!
          obtain ⟨x, hxT, hxmiss⟩ := hCaseA
          have hxz : x ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxT).1).1
          have hsub_x : G.neighborFinset x ⊆
              (G.neighborFinset x ∩ S_W) ∪ (T.erase x) ∪ ({z} ∩ G.neighborFinset x) := by
            intro u hu
            have hxu := (G.mem_neighborFinset x u).mp hu
            by_cases huz : u = z
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_singleton.mpr huz, hu⟩)
            · apply Finset.mem_union_left
              by_cases huSW : u ∈ S_W
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, huSW⟩)
              · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨G.ne_of_adj hxu.symm, ?_⟩)
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨huz, Finset.mem_univ u⟩, fun hm => ?_⟩
                rcases Finset.mem_union.mp hm with huW | huSW'
                · exact hT_no_W x hxT u huW hxu
                · exact huSW huSW'
          have hx_inter_le : (G.neighborFinset x ∩ S_W).card ≤ s - 4 := by
            have h1 : (S_W \ G.neighborFinset x).card = S_W.card - (G.neighborFinset x ∩ S_W).card := by
              rw [Finset.card_sdiff]
            omega
          have hTer_le3 : (T.erase x).card ≤ 3 := by rw [Finset.card_erase_of_mem hxT]; omega
          have hz_le1 : ({z} ∩ G.neighborFinset x).card ≤ 1 :=
            (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
          have hdx := hrest x hxz
          rw [← G.card_neighborFinset_eq_degree] at hdx
          have hcu := (Finset.card_le_card hsub_x).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _))
          have hxz_adj : G.Adj x z := by
            have hpos : 1 ≤ ({z} ∩ G.neighborFinset x).card := by omega
            obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
            have huz := Finset.mem_singleton.mp (Finset.mem_inter.mp hu).1
            exact huz ▸ (G.mem_neighborFinset x u).mp (Finset.mem_inter.mp hu).2
          have hx_dom_T : ∀ y ∈ T, y ≠ x → G.Adj x y := by
            intro y hyT hyx
            have hTsub_eq : (G.neighborFinset x ∩ T.erase x).card = (T.erase x).card := by
              have hsub_x2 : G.neighborFinset x ⊆
                  (G.neighborFinset x ∩ S_W) ∪ (G.neighborFinset x ∩ T.erase x) ∪ ({z} ∩ G.neighborFinset x) := by
                intro u hu
                rcases Finset.mem_union.mp (hsub_x hu) with h1 | h2
                · rcases Finset.mem_union.mp h1 with ha | hb
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, hb⟩))
                · exact Finset.mem_union_right _ h2
              have hcu2 := (Finset.card_le_card hsub_x2).trans ((Finset.card_union_le _ _).trans
                (Nat.add_le_add_right (Finset.card_union_le _ _) _))
              have hle3 : (G.neighborFinset x ∩ T.erase x).card ≤ (T.erase x).card :=
                Finset.card_le_card Finset.inter_subset_right
              omega
            have heq : G.neighborFinset x ∩ T.erase x = T.erase x :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
            have hy_in : y ∈ G.neighborFinset x ∩ T.erase x :=
              heq.symm ▸ Finset.mem_erase.mpr ⟨hyx, hyT⟩
            exact (G.mem_neighborFinset x y).mp (Finset.mem_inter.mp hy_in).1
          have hx_SW_pos : 0 < (G.neighborFinset x ∩ S_W).card := by omega
          obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hx_SW_pos
          have hu₀SW : u₀ ∈ S_W := (Finset.mem_inter.mp hu₀).2
          have hxu₀ : G.Adj x u₀ := (G.mem_neighborFinset x u₀).mp (Finset.mem_inter.mp hu₀).1
          obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu₀SW]; omega : 0 < (S_W.erase u₀).card)
          have hu₁ne : u₁ ≠ u₀ := (Finset.mem_erase.mp hu₁).1
          have hu₁SW : u₁ ∈ S_W := (Finset.mem_erase.mp hu₁).2
          let D : Finset V := insert x (insert b₁ {u₀, u₁})
          have hD_card : D.card ≤ 4 := by
            calc D.card ≤ (insert b₁ ({u₀, u₁} : Finset V)).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({u₀, u₁} : Finset V).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
              _ ≤ 4 := by have := Finset.card_pair hu₁ne.symm; omega
          have hD_conn : (G.induce (D : Set V)).Connected :=
            connected_insert_of_adj G (insert b₁ {u₀, u₁})
              (connected_insert_star G b₁ {u₀, u₁} fun u hu => by
                rcases Finset.mem_insert.mp hu with hu0 | hu'
                · rw [hu0]; exact (G.mem_neighborFinset b₁ u₀).mp (hNb1_eq.symm ▸ hu₀SW)
                · rw [Finset.mem_singleton.mp hu']; exact (G.mem_neighborFinset b₁ u₁).mp (hNb1_eq.symm ▸ hu₁SW))
              x u₀ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hxu₀.symm
          let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
          have hR_empty : R = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
            have hvnotD : v ∉ D := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
            have hvno : ∀ u ∈ D, ¬ G.Adj u v := (Finset.mem_filter.mp hv).2
            by_cases hvz : v = z
            · exact hvno x (Finset.mem_insert_self _ _) (hvz ▸ hxz_adj)
            · by_cases hvW : v ∈ W
              · obtain ⟨u, huU, huv⟩ := hW_hit2 {u₀, u₁}
                  (Finset.insert_subset hu₀SW (Finset.singleton_subset_iff.mpr hu₁SW))
                  (by rw [Finset.card_pair hu₁ne.symm]) v hvW
                exact hvno u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv
              · by_cases hvSW : v ∈ S_W
                · exact hvno b₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                    ((G.mem_neighborFinset b₁ v).mp (hNb1_eq.symm ▸ hvSW))
                · have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                    fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩
                  have hvx : v ≠ x := fun h => hvnotD (h ▸ Finset.mem_insert_self _ _)
                  exact hvno x (Finset.mem_insert_self _ _) (hx_dom_T v hvT hvx)
          have habs := cds_absorption G hConn D ⟨x, Finset.mem_insert_self _ _⟩ hD_conn
          have hR0 : R.card = 0 := by rw [hR_empty, Finset.card_empty]
          have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
          exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs
        · -- Case B: ∀ x ∈ T, |S_W \ N(x)| ≤ 3 ⇒ 4 * C(3,2) = 12 < C(s,2) ⇒ ∃ {u₀, u₁} hitting all of T!
          push Not at hCaseA
          let P2 := S_W.powersetCard 2
          let RT (U : Finset V) := T.filter (fun x => ∀ u ∈ U, ¬ G.Adj u x)
          have hsum_eq : ∑ U ∈ P2, (RT U).card =
              ∑ x ∈ T, ((S_W \ G.neighborFinset x).powersetCard 2).card := by
            have h1 : ∀ U ∈ P2, (RT U).card = ∑ x ∈ T, if U ⊆ S_W \ G.neighborFinset x then 1 else 0 := by
              intro U hU
              have hUsub := (Finset.mem_powersetCard.mp hU).1
              rw [Finset.card_filter]; refine Finset.sum_congr rfl fun x _ => ?_
              have hiff : (∀ u ∈ U, ¬ G.Adj u x) ↔ U ⊆ S_W \ G.neighborFinset x :=
                ⟨fun h u hu => Finset.mem_sdiff.mpr ⟨hUsub hu, fun hux => h u hu ((G.mem_neighborFinset x u).mp hux).symm⟩,
                 fun h u hu hux => (Finset.mem_sdiff.mp (h hu)).2 ((G.mem_neighborFinset x u).mpr hux.symm)⟩
              simp [hiff]
            rw [Finset.sum_congr rfl h1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            have h2 : (S_W \ G.neighborFinset x).powersetCard 2 =
                P2.filter (fun U => U ⊆ S_W \ G.neighborFinset x) := by
              ext U; simp only [P2, Finset.mem_powersetCard, Finset.mem_filter]
              exact ⟨fun ⟨hs, hc⟩ => ⟨⟨hs.trans Finset.sdiff_subset, hc⟩, hs⟩, fun ⟨⟨_, hc⟩, hs⟩ => ⟨hs, hc⟩⟩
            rw [h2, Finset.card_filter]
          have hsum_lt : ∑ U ∈ P2, (RT U).card < 1 * P2.card := by
            rw [hsum_eq, one_mul, Finset.card_powersetCard, hSW_eq]
            have hle : ∑ x ∈ T, ((S_W \ G.neighborFinset x).powersetCard 2).card ≤ 12 := by
              calc ∑ x ∈ T, ((S_W \ G.neighborFinset x).powersetCard 2).card
                  = ∑ x ∈ T, Nat.choose (S_W \ G.neighborFinset x).card 2 :=
                    Finset.sum_congr rfl fun x _ => Finset.card_powersetCard 2 _
                _ ≤ ∑ _x ∈ T, Nat.choose 3 2 :=
                    Finset.sum_le_sum fun x hx => Nat.choose_le_choose 2 (by have := hCaseA x hx; omega)
                _ = T.card * 3 := by simp
                _ ≤ 12 := by omega
            have hcs : 45 ≤ Nat.choose s 2 := Nat.choose_le_choose 2 hs
            omega
          have hex_U : ∃ U ∈ P2, (RT U).card = 0 := by
            by_contra hall; push Not at hall
            have hge : P2.card ≤ ∑ U ∈ P2, (RT U).card := by
              calc P2.card = ∑ _U ∈ P2, 1 := by simp
                _ ≤ ∑ U ∈ P2, (RT U).card := Finset.sum_le_sum fun U hU => Nat.pos_of_ne_zero (hall U hU)
            omega
          obtain ⟨U, hUP2, hRT0⟩ := hex_U
          obtain ⟨hUsub, hUcard⟩ := Finset.mem_powersetCard.mp hUP2
          let D := insert b₁ U
          have hb₁_not_U : b₁ ∉ U := fun h => Finset.disjoint_left.mp hdisj hb₁W (hUsub h)
          have hD_card : D.card = 3 := by dsimp [D]; rw [Finset.card_insert_of_notMem hb₁_not_U, hUcard]
          have hD_conn : (G.induce (D : Set V)).Connected :=
            connected_insert_star G b₁ U fun u hu => (G.mem_neighborFinset b₁ u).mp (hNb1_eq.symm ▸ hUsub hu)
          let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
          have hR_sub : R ⊆ {z} := by
            intro v hv
            have hvno := (Finset.mem_filter.mp hv).2
            by_cases hvz : v = z
            · exact Finset.mem_singleton.mpr hvz
            · exfalso
              by_cases hvW : v ∈ W
              · obtain ⟨u, huU, huv⟩ := hW_hit2 U hUsub (by omega) v hvW
                exact hvno u (Finset.mem_insert_of_mem huU) huv
              · by_cases hvSW : v ∈ S_W
                · exact hvno b₁ (Finset.mem_insert_self _ _)
                    ((G.mem_neighborFinset b₁ v).mp (hNb1_eq.symm ▸ hvSW))
                · have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                    fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩
                  have hvRT : v ∈ RT U := Finset.mem_filter.mpr ⟨hvT, fun u hu =>
                    hvno u (Finset.mem_insert_of_mem hu)⟩
                  rw [Finset.card_eq_zero] at hRT0; rw [hRT0] at hvRT; exact Finset.notMem_empty v hvRT
          have hR_card : R.card ≤ 1 := (Finset.card_le_card hR_sub).trans (by simp)
          have habs := cds_absorption G hConn D ⟨b₁, Finset.mem_insert_self _ _⟩ hD_conn
          have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
          exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs
      · -- Subcase 2: W ⊆ N_G(z) ⇒ W = N_G(z), |W| = s - 1, T ∩ N_G(z) = ∅!
        push Not at hnotAllZ
        have hW_sub_Nz : W ⊆ G.neighborFinset z := fun w hw =>
          (G.mem_neighborFinset z w).mpr (hnotAllZ w hw).symm
        have hW_eq_Nz : W = G.neighborFinset z := by
          have hle : (G.neighborFinset z).card ≤ W.card := by
            rw [G.card_neighborFinset_eq_degree]; omega
          exact Finset.eq_of_subset_of_card_le hW_sub_Nz hle
        have hW_eq : W.card = s - 1 := by
          have := Finset.card_le_card hW_sub_Nz; rw [G.card_neighborFinset_eq_degree] at this; omega
        have hT_not_z : ∀ x ∈ T, ¬ G.Adj x z := by
          intro x hxT hxz
          have hxW : x ∈ W := hW_eq_Nz ▸ (G.mem_neighborFinset z x).mpr hxz.symm
          exact (Finset.mem_sdiff.mp hxT).2 (Finset.mem_union_left _ hxW)
        obtain ⟨b₁, hb₁W⟩ := hWne
        let Nb1 := (G.neighborFinset b₁).erase z
        have hNb1_sub : Nb1 ⊆ S_W := hW_nbr b₁ hb₁W
        have hNb1_card : s - 1 ≤ Nb1.card := by
          have hdb1 := hrest b₁ (fun h => hzW (h ▸ hb₁W))
          rw [← G.card_neighborFinset_eq_degree] at hdb1
          have hz_in : z ∈ G.neighborFinset b₁ := (G.mem_neighborFinset b₁ z).mpr (hnotAllZ b₁ hb₁W)
          dsimp [Nb1]; rw [Finset.card_erase_of_mem hz_in]; omega
        let M := S_W \ Nb1
        have hM_eq : M.card = S_W.card - Nb1.card := by
          dsimp [M]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNb1_sub]
        have hM_card : M.card ≤ 1 := by omega
        have hTM_card : (T ∪ M).card ≤ 5 := by
          have hTM_disj : Disjoint T M := Finset.disjoint_left.mpr fun x hxT hxM =>
            (Finset.mem_sdiff.mp hxT).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hxM).1)
          have hNb1_le_SW : Nb1.card ≤ S_W.card := Finset.card_le_card hNb1_sub
          rw [Finset.card_union_of_disjoint hTM_disj, hT_card, hM_eq]; omega
        have hR_sub_TM : ∀ (D : Finset V), z ∈ D → b₁ ∈ D →
            (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v) ⊆ T ∪ M := by
          intro D hzD hb₁D v hv
          have hvno := (Finset.mem_filter.mp hv).2
          have hvz : v ≠ z := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 (h ▸ hzD)
          by_cases hvW : v ∈ W
          · exact False.elim (hvno z hzD (hnotAllZ v hvW).symm)
          · by_cases hvSW : v ∈ S_W
            · by_cases hvNb1 : v ∈ Nb1
              · exact False.elim (hvno b₁ hb₁D ((G.mem_neighborFinset b₁ v).mp (Finset.mem_erase.mp hvNb1).2))
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNb1⟩)
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩)
        by_cases hM0 : M.card = 0
        · -- M = ∅ ⇒ Nb1 = S_W, |T| + |Nb1| = s + 4, every x ∈ T misses ≤ 3 of Nb1
          have hNb1_eq_SW : Nb1.card = S_W.card := by
            have := Finset.card_le_card hNb1_sub; omega
          have hT_le5 : T.card ≤ 5 := by omega
          have hmiss3 : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ 3 := by
            intro x hxT
            have hxz : x ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxT).1).1
            have hsub_x : G.neighborFinset x ⊆ (G.neighborFinset x ∩ Nb1) ∪ (T.erase x) := by
              intro u hu
              have hxu := (G.mem_neighborFinset x u).mp hu
              have huz : u ≠ z := fun h => hT_not_z x hxT (h ▸ hxu)
              by_cases huNb1 : u ∈ Nb1
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, huNb1⟩)
              · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨G.ne_of_adj hxu.symm, ?_⟩)
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨huz, Finset.mem_univ u⟩, fun hm => ?_⟩
                rcases Finset.mem_union.mp hm with huW | huSW
                · exact hT_no_W x hxT u huW hxu
                · have : u ∈ M := Finset.mem_sdiff.mpr ⟨huSW, huNb1⟩
                  rw [Finset.card_eq_zero] at hM0; rw [hM0] at this; exact Finset.notMem_empty u this
            have hle := (Finset.card_le_card hsub_x).trans (Finset.card_union_le _ _)
            rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hxT] at hle
            have hdx := hrest x hxz
            have hdiff : (Nb1 \ G.neighborFinset x).card = Nb1.card - (G.neighborFinset x ∩ Nb1).card := by
              rw [Finset.card_sdiff]
            omega
          let RT (u : V) := T.filter (fun x => ¬ G.Adj u x)
          have hsum_eq : ∑ u ∈ Nb1, (RT u).card = ∑ x ∈ T, (Nb1 \ G.neighborFinset x).card := by
            have h1 : ∀ u ∈ Nb1, (RT u).card = ∑ x ∈ T, if u ∈ Nb1 \ G.neighborFinset x then 1 else 0 := by
              intro u hu; rw [Finset.card_filter]; refine Finset.sum_congr rfl fun x _ => ?_
              have hiff : ¬ G.Adj u x ↔ u ∈ Nb1 \ G.neighborFinset x :=
                ⟨fun h => Finset.mem_sdiff.mpr ⟨hu, fun hm => h ((G.mem_neighborFinset x u).mp hm).symm⟩,
                 fun h hux => (Finset.mem_sdiff.mp h).2 ((G.mem_neighborFinset x u).mpr hux.symm)⟩
              simp [hiff]
            rw [Finset.sum_congr rfl h1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            have h2 : Nb1 \ G.neighborFinset x = Nb1.filter (fun u => u ∈ Nb1 \ G.neighborFinset x) := by
              ext u; simp only [Finset.mem_filter]
              exact ⟨fun h => ⟨(Finset.mem_sdiff.mp h).1, h⟩, fun h => h.2⟩
            rw [← Finset.card_filter, ← h2]
          have hsum_lt : ∑ u ∈ Nb1, (RT u).card < 2 * Nb1.card := by
            rw [hsum_eq]
            have hle : ∑ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ T.card * 3 := by
              calc ∑ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ ∑ _x ∈ T, 3 := Finset.sum_le_sum hmiss3
                _ = T.card * 3 := by simp
            omega
          have hex_u : ∃ u ∈ Nb1, (RT u).card ≤ 1 := by
            by_contra hall; push Not at hall
            have hge : 2 * Nb1.card ≤ ∑ u ∈ Nb1, (RT u).card := by
              calc 2 * Nb1.card = ∑ _u ∈ Nb1, 2 := by simp [mul_comm]
                _ ≤ ∑ u ∈ Nb1, (RT u).card := Finset.sum_le_sum fun u hu => by have := hall u hu; omega
            omega
          obtain ⟨u₀, hu₀, hRT1⟩ := hex_u
          let D : Finset V := insert z (insert b₁ {u₀})
          have hD_card : D.card ≤ 3 := by
            calc D.card ≤ (insert b₁ ({u₀} : Finset V)).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({u₀} : Finset V).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
              _ = 3 := by simp
          have hD_conn : (G.induce (D : Set V)).Connected :=
            connected_insert_of_adj G (insert b₁ {u₀})
              (connected_insert_star G b₁ {u₀} fun u hu => by
                rw [Finset.mem_singleton.mp hu]; exact (G.mem_neighborFinset b₁ u₀).mp (Finset.mem_erase.mp hu₀).2)
              z b₁ (Finset.mem_insert_self _ _) (hnotAllZ b₁ hb₁W)
          let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
          have hR_sub : R ⊆ RT u₀ := by
            intro v hv
            have hTM := hR_sub_TM D (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hv
            rcases Finset.mem_union.mp hTM with hvT | hvM
            · exact Finset.mem_filter.mpr ⟨hvT, (Finset.mem_filter.mp hv).2 u₀
                (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
            · rw [Finset.card_eq_zero] at hM0; rw [hM0] at hvM; exact False.elim (Finset.notMem_empty v hvM)
          have hR_card : R.card ≤ 1 := (Finset.card_le_card hR_sub).trans hRT1
          have habs := cds_absorption G hConn D ⟨z, Finset.mem_insert_self _ _⟩ hD_conn
          have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
          exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs
        · -- a' = 1: |S_W| = s, |Nb1| = s - 1, |M| = 1, |T| = 4
          have hM1 : M.card = 1 := by omega
          have hT_le4 : T.card ≤ 4 := by
            have hTM_disj : Disjoint T M := Finset.disjoint_left.mpr fun x hxT hxM =>
              (Finset.mem_sdiff.mp hxT).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hxM).1)
            have := hTM_card; rw [Finset.card_union_of_disjoint hTM_disj] at this; omega
          by_cases hfull : ∃ x ∈ T, 4 ≤ (G.neighborFinset x ∩ (T ∪ M)).card
          · -- x dominates ALL of T ∪ M ⇒ D = {z, b₁, u₀, x} has R = ∅!
            obtain ⟨x, hxT, hxTM4⟩ := hfull
            have hxz : x ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxT).1).1
            have hsub_x : G.neighborFinset x ⊆ (G.neighborFinset x ∩ Nb1) ∪ (G.neighborFinset x ∩ (T ∪ M)) := by
              intro u hu
              have hxu := (G.mem_neighborFinset x u).mp hu
              have huz : u ≠ z := fun h => hT_not_z x hxT (h ▸ hxu)
              by_cases huNb1 : u ∈ Nb1
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, huNb1⟩)
              · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, ?_⟩)
                by_cases huSW : u ∈ S_W
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨huSW, huNb1⟩)
                · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨huz, Finset.mem_univ u⟩, fun hm => ?_⟩)
                  rcases Finset.mem_union.mp hm with huW | huSW'
                  · exact hT_no_W x hxT u huW hxu
                  · exact huSW huSW'
            have hx_not_in : x ∉ G.neighborFinset x ∩ (T ∪ M) := fun h =>
              G.loopless.irrefl x ((G.mem_neighborFinset x x).mp (Finset.mem_inter.mp h).1)
            have hxTM_le4 : (G.neighborFinset x ∩ (T ∪ M)).card ≤ 4 := by
              have hsub : G.neighborFinset x ∩ (T ∪ M) ⊆ (T ∪ M).erase x := fun u hu =>
                Finset.mem_erase.mpr ⟨fun h => hx_not_in (h ▸ hu), (Finset.mem_inter.mp hu).2⟩
              have := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem (Finset.mem_union_left _ hxT)] at this; omega
            have hx_dom_TM : (T ∪ M).erase x ⊆ G.neighborFinset x := by
              have hsub : G.neighborFinset x ∩ (T ∪ M) ⊆ (T ∪ M).erase x := fun u hu =>
                Finset.mem_erase.mpr ⟨fun h => hx_not_in (h ▸ hu), (Finset.mem_inter.mp hu).2⟩
              have hcard_er : ((T ∪ M).erase x).card ≤ 4 := by
                rw [Finset.card_erase_of_mem (Finset.mem_union_left _ hxT)]; omega
              have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
              exact heq ▸ Finset.inter_subset_left
            have hx_Nb1_pos : 0 < (G.neighborFinset x ∩ Nb1).card := by
              have hle := (Finset.card_le_card hsub_x).trans (Finset.card_union_le _ _)
              rw [G.card_neighborFinset_eq_degree] at hle
              have := hrest x hxz; omega
            obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hx_Nb1_pos
            have hu₀Nb1 : u₀ ∈ Nb1 := (Finset.mem_inter.mp hu₀).2
            have hxu₀ : G.Adj x u₀ := (G.mem_neighborFinset x u₀).mp (Finset.mem_inter.mp hu₀).1
            let D : Finset V := insert x (insert z (insert b₁ {u₀}))
            have hD_card : D.card ≤ 4 := by
              calc D.card ≤ (insert z (insert b₁ ({u₀} : Finset V))).card + 1 := Finset.card_insert_le _ _
                _ ≤ (insert b₁ ({u₀} : Finset V)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
                _ ≤ ({u₀} : Finset V).card + 1 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
                _ = 4 := by simp
            have hD_conn : (G.induce (D : Set V)).Connected :=
              connected_insert_of_adj G (insert z (insert b₁ {u₀}))
                (connected_insert_of_adj G (insert b₁ {u₀})
                  (connected_insert_star G b₁ {u₀} fun u hu => by
                    rw [Finset.mem_singleton.mp hu]; exact (G.mem_neighborFinset b₁ u₀).mp (Finset.mem_erase.mp hu₀Nb1).2)
                  z b₁ (Finset.mem_insert_self _ _) (hnotAllZ b₁ hb₁W))
                x u₀ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hxu₀.symm
            let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
            have hR_empty : R = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
              have hTM := hR_sub_TM D (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) hv
              have hvx : v ≠ x := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 (h ▸ Finset.mem_insert_self _ _)
              have hvN := hx_dom_TM (Finset.mem_erase.mpr ⟨hvx, hTM⟩)
              exact (Finset.mem_filter.mp hv).2 x (Finset.mem_insert_self _ _) ((G.mem_neighborFinset x v).mp hvN)
            have habs := cds_absorption G hConn D ⟨x, Finset.mem_insert_self _ _⟩ hD_conn
            have hR0 : R.card = 0 := by rw [hR_empty, Finset.card_empty]
            have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
            exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs
          · -- ∀ x ∈ T, |N(x) ∩ (T ∪ M)| ≤ 3 ⇒ x misses ≤ 2 of Nb1 ⇒ 4 * 2 = 8 < 9 ≤ s - 1!
            push Not at hfull
            have hmiss2 : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ 2 := by
              intro x hxT
              have hxz : x ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxT).1).1
              have hsub_x : G.neighborFinset x ⊆ (G.neighborFinset x ∩ Nb1) ∪ (G.neighborFinset x ∩ (T ∪ M)) := by
                intro u hu
                have hxu := (G.mem_neighborFinset x u).mp hu
                have huz : u ≠ z := fun h => hT_not_z x hxT (h ▸ hxu)
                by_cases huNb1 : u ∈ Nb1
                · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, huNb1⟩)
                · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, ?_⟩)
                  by_cases huSW : u ∈ S_W
                  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨huSW, huNb1⟩)
                  · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨huz, Finset.mem_univ u⟩, fun hm => ?_⟩)
                    rcases Finset.mem_union.mp hm with huW | huSW'
                    · exact hT_no_W x hxT u huW hxu
                    · exact huSW huSW'
              have hle := (Finset.card_le_card hsub_x).trans (Finset.card_union_le _ _)
              rw [G.card_neighborFinset_eq_degree] at hle
              have hdx := hrest x hxz
              have h3 := hfull x hxT
              have hdiff : (Nb1 \ G.neighborFinset x).card = Nb1.card - (G.neighborFinset x ∩ Nb1).card := by
                rw [Finset.card_sdiff]
              have hNb1_le : Nb1.card ≤ s - 1 := by omega
              omega
            let RT (u : V) := T.filter (fun x => ¬ G.Adj u x)
            have hsum_eq : ∑ u ∈ Nb1, (RT u).card = ∑ x ∈ T, (Nb1 \ G.neighborFinset x).card := by
              have h1 : ∀ u ∈ Nb1, (RT u).card = ∑ x ∈ T, if u ∈ Nb1 \ G.neighborFinset x then 1 else 0 := by
                intro u hu; rw [Finset.card_filter]; refine Finset.sum_congr rfl fun x _ => ?_
                have hiff : ¬ G.Adj u x ↔ u ∈ Nb1 \ G.neighborFinset x :=
                  ⟨fun h => Finset.mem_sdiff.mpr ⟨hu, fun hm => h ((G.mem_neighborFinset x u).mp hm).symm⟩,
                   fun h hux => (Finset.mem_sdiff.mp h).2 ((G.mem_neighborFinset x u).mpr hux.symm)⟩
                simp [hiff]
              rw [Finset.sum_congr rfl h1, Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => ?_
              have h2 : Nb1 \ G.neighborFinset x = Nb1.filter (fun u => u ∈ Nb1 \ G.neighborFinset x) := by
                ext u; simp only [Finset.mem_filter]
                exact ⟨fun h => ⟨(Finset.mem_sdiff.mp h).1, h⟩, fun h => h.2⟩
              rw [← Finset.card_filter, ← h2]
            have hsum_lt : ∑ u ∈ Nb1, (RT u).card < Nb1.card := by
              rw [hsum_eq]
              have hle : ∑ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ T.card * 2 := by
                calc ∑ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ ∑ _x ∈ T, 2 := Finset.sum_le_sum hmiss2
                  _ = T.card * 2 := by simp
              omega
            have hex_u : ∃ u ∈ Nb1, (RT u).card = 0 := by
              by_contra hall; push Not at hall
              have hge : Nb1.card ≤ ∑ u ∈ Nb1, (RT u).card := by
                calc Nb1.card = ∑ _u ∈ Nb1, 1 := by simp
                  _ ≤ ∑ u ∈ Nb1, (RT u).card := Finset.sum_le_sum fun u hu => Nat.pos_of_ne_zero (hall u hu)
              omega
            obtain ⟨u₀, hu₀, hRT0⟩ := hex_u
            let D : Finset V := insert z (insert b₁ {u₀})
            have hD_card : D.card ≤ 3 := by
              calc D.card ≤ (insert b₁ ({u₀} : Finset V)).card + 1 := Finset.card_insert_le _ _
                _ ≤ ({u₀} : Finset V).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
                _ = 3 := by simp
            have hD_conn : (G.induce (D : Set V)).Connected :=
              connected_insert_of_adj G (insert b₁ {u₀})
                (connected_insert_star G b₁ {u₀} fun u hu => by
                  rw [Finset.mem_singleton.mp hu]; exact (G.mem_neighborFinset b₁ u₀).mp (Finset.mem_erase.mp hu₀).2)
                z b₁ (Finset.mem_insert_self _ _) (hnotAllZ b₁ hb₁W)
            let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
            have hR_sub : R ⊆ M := by
              intro v hv
              have hTM := hR_sub_TM D (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hv
              rcases Finset.mem_union.mp hTM with hvT | hvM
              · exfalso
                have hvRT : v ∈ RT u₀ := Finset.mem_filter.mpr ⟨hvT, (Finset.mem_filter.mp hv).2 u₀
                  (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
                rw [Finset.card_eq_zero] at hRT0; rw [hRT0] at hvRT; exact Finset.notMem_empty v hvRT
              · exact hvM
            have hR_card : R.card ≤ 1 := (Finset.card_le_card hR_sub).trans (by omega)
            have habs := cds_absorption G hConn D ⟨z, Finset.mem_insert_self _ _⟩ hD_conn
            have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
            exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs
    linarith

end WOWII190
