import WOWII190.R39_Seed_Helpers
import WOWII190.R38_S5_sockfib
import WOWII190.R38_S5_k6

set_option maxHeartbeats 1000000

/-!
# `R39_S5_OneTough_14_15.lean` — Unconditional `IsOneTough (G - z)` closure for `s = 5, n ∈ {14, 15}` (0 sorry)

Proves:
- `delZ_oneTough_s5_14`: For `n = 14`, `G.Connected`, `∀ v ≠ z, 5 ≤ G.degree v`, `G.degree z < 5`,
  `IsOneTough (G - z)` implies `IsTraceable G` (without even needing `Ls G < 10`!).
- `delZ_oneTough_s5_15`: For `n = 15`, `G.Connected`, `∀ v ≠ z, 5 ≤ G.degree v`, `G.degree z < 5`,
  `Ls G < 10`, `IsOneTough (G - z)` implies `IsTraceable G`.

## Proof summary
- **`d_z = 4`**: Apply `bmsv_theorem5` + `exists_hoa_seed_of_sigma3_le_3d1_pub` + `hoa_theorem1`
  to `H = JoinK1 G` (`|V(H)| = n + 1 ∈ {15, 16}`, `IsOneTough H` via `isOneTough_joinK1_of_delZ`,
  `δ(H) ≥ 5`, `σ₃(H) ≥ 16 = 3 * 5 + 1`):
  - `n = 14`: `I.card ≥ 6`, `N_I.card ≤ 6`, `N_I.card + I.card < 15` ⇒ `not_exists_oneTough_indep_tight`.
  - `n = 15`: `I.card ≥ 5`, `N_I.card ≤ 6` ⇒ `S_W = N_I \ {none}` has `|S_W| = 5`, `|W| ≥ 5`, `|T| ≤ 5`;
    closed in both `z ∉ W` and `z ∈ W` by a 3- or 4-vertex CDS (`cds_absurd_of_uncov`).
- **`d_z ≤ 3`**: Form `G* = G'` if `N_G(z)` is a clique, else `G* = G' + ab` for non-adjacent
  `a, b ∈ N_G(z)`. Then `IsOneTough G*`, `δ(G*) ≥ 4`, and at most one vertex of any independent
  triple in `G*` has degree 4, giving `σ₃(G*) ≥ 14 ≥ |V(G*)|`.
  If a longest cycle `C₀` of `G*` misses only a single vertex `c` (necessarily adjacent to `z`),
  `isTraceable_of_cycle_missing_one_delZ_addEdge` yields `IsTraceable G`; otherwise `C₀` misses
  a vertex of degree `≥ 5` (`3 * 5 ≥ 14`), supplying the `hoa_theorem1` seed:
  - `n = 14`: `I.card ≥ 6`, `N_I.card ≤ 5` ⇒ `not_exists_oneTough_indep_tight`.
  - `n = 15`: `I.card = 5`, `N_I.card = 5`, `|T| = 4` ⇒ closed by `cds_absurd_of_uncov`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Adding edges to a 1-tough graph preserves `IsOneTough`. -/
private lemma isOneTough_addEdge {W : Type*} [Fintype W] [DecidableEq W]
    (H H' : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel H'.Adj]
    (htough : IsOneTough H) (hle : ∀ u v : W, H.Adj u v → H'.Adj u v) :
    IsOneTough H' := fun S hSne f hsurj => by
  obtain ⟨u, v, huv, hne⟩ := htough S hSne f hsurj
  exact ⟨u, v, hle u.1 v.1 huv, hne⟩

/-- If `G*` on `V \ {z}` (obtained from `G - z` by optionally adding one edge `ab` between two
    neighbours of `z`) has a cycle `C` of length `|V| - 2` missing only a single vertex `c` with
    `G.Adj z c` and `c` has a neighbour on `C`, then `G` is traceable. -/
private lemma isTraceable_of_cycle_missing_one_delZ_addEdge [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (z a b : V) (hza : G.Adj z a) (hzb : G.Adj z b)
    (Gstar : SimpleGraph ({v : V | v ≠ z} : Set V))
    (hGstar : ∀ u v : ({v : V | v ≠ z} : Set V), Gstar.Adj u v →
      G.Adj u.1 v.1 ∨ (u.1 = a ∧ v.1 = b) ∨ (u.1 = b ∧ v.1 = a))
    {ℓ : ℕ} (hℓ_eq : ℓ + 2 = Fintype.card V)
    (C : CycleVec Gstar ℓ)
    (c : ({v : V | v ≠ z} : Set V)) (hc : c ∉ C.verts) (hzc : G.Adj z c.1)
    (hcnbr : ∃ i : Fin ℓ, G.Adj c.1 (C.f i).1) :
    IsTraceable G := by
  have hℓ3 : 3 ≤ ℓ := C.hm
  have hc_ne_Cf : ∀ i : Fin ℓ, (C.f i).1 ≠ c.1 := fun i h => hc (C.mem_verts.mpr ⟨i, Subtype.ext h⟩)
  by_cases huses : ∃ r : Fin ℓ, ¬ G.Adj (C.f r).1 (C.f ⟨(r.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩).1
  · -- `C` uses the added edge `ab` at step `r`: build path `c — z — C(r+1) — ... — C(r)`
    obtain ⟨r, hr_not⟩ := huses
    have hr_ab := (hGstar _ _ (C.adj r)).resolve_left hr_not
    have hnext_adj_z : G.Adj z (C.f ⟨(r.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩).1 := by
      rcases hr_ab with ⟨_, hb⟩ | ⟨_, ha⟩
      · rw [hb]; exact hzb
      · rw [ha]; exact hza
    have hmod2 : ∀ i : Fin ℓ, i.1 = (r.1 + 1) % ℓ → (i.1 + 1) % ℓ = r.1 → False := by
      intro i h1 h2; have hlt_r := r.2; have hlt_i := i.2
      by_cases hr1 : r.1 + 1 < ℓ
      · rw [Nat.mod_eq_of_lt hr1] at h1
        by_cases hi1 : i.1 + 1 < ℓ
        · rw [Nat.mod_eq_of_lt hi1] at h2; omega
        · have : i.1 + 1 = ℓ := by omega
          rw [this, Nat.mod_self] at h2; omega
      · have : r.1 + 1 = ℓ := by omega
        rw [this, Nat.mod_self] at h1
        have : i.1 + 1 < ℓ := by omega
        rw [Nat.mod_eq_of_lt this] at h2; omega
    have hother_adj : ∀ i : Fin ℓ, i ≠ r →
        G.Adj (C.f i).1 (C.f ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩).1 := by
      intro i hi
      rcases hGstar _ _ (C.adj i) with hGadj | ⟨hia, hib⟩ | ⟨hib, hia⟩
      · exact hGadj
      · exfalso; rcases hr_ab with ⟨hra, hrb⟩ | ⟨hrb, hra⟩
        · exact hi (C.inj (Subtype.ext (hia.trans hra.symm)))
        · exact hmod2 i (congrArg Fin.val (C.inj (Subtype.ext (hia.trans hra.symm))))
            (congrArg Fin.val (C.inj (Subtype.ext (hib.trans hrb.symm))))
      · exfalso; rcases hr_ab with ⟨hra, hrb⟩ | ⟨hrb, hra⟩
        · exact hmod2 i (congrArg Fin.val (C.inj (Subtype.ext (hib.trans hrb.symm))))
            (congrArg Fin.val (C.inj (Subtype.ext (hia.trans hra.symm))))
        · exact hi (C.inj (Subtype.ext (hib.trans hrb.symm)))
    let Pfull : PathVec G (ℓ + 1) := {
      f := fun t =>
        if h0 : t.1 = 0 then c.1
        else if h1 : t.1 = 1 then z
        else (C.f ⟨(r.1 + (t.1 - 1)) % ℓ, Nat.mod_lt _ (by omega)⟩).1
      inj := by
        intro x y hxy; dsimp only at hxy
        by_cases hx0 : x.1 = 0 <;> by_cases hy0 : y.1 = 0
        · exact Fin.ext (by omega)
        · rw [dif_pos hx0, dif_neg hy0] at hxy
          by_cases hy1 : y.1 = 1
          · rw [dif_pos hy1] at hxy; exact absurd hxy c.2
          · rw [dif_neg hy1] at hxy; exact absurd hxy.symm (hc_ne_Cf _)
        · rw [dif_neg hx0, dif_pos hy0] at hxy
          by_cases hx1 : x.1 = 1
          · rw [dif_pos hx1] at hxy; exact absurd hxy.symm c.2
          · rw [dif_neg hx1] at hxy; exact absurd hxy (hc_ne_Cf _)
        · rw [dif_neg hx0, dif_neg hy0] at hxy
          by_cases hx1 : x.1 = 1 <;> by_cases hy1 : y.1 = 1
          · exact Fin.ext (by omega)
          · rw [dif_pos hx1, dif_neg hy1] at hxy; exact absurd hxy.symm (C.f _).2
          · rw [dif_neg hx1, dif_pos hy1] at hxy; exact absurd hxy (C.f _).2
          · rw [dif_neg hx1, dif_neg hy1] at hxy
            have hmod := congrArg Fin.val (C.inj (Subtype.ext hxy)); dsimp at hmod
            have hr_lt := r.2; have hx_lt := x.2; have hy_lt := y.2
            have hmod_val : ∀ k : ℕ, 1 ≤ k → k ≤ ℓ → (r.1 + k) % ℓ = if r.1 + k < ℓ then r.1 + k else r.1 + k - ℓ := by
              intro k hk1 hkℓ
              by_cases hlt : r.1 + k < ℓ
              · rw [if_pos hlt, Nat.mod_eq_of_lt hlt]
              · rw [if_neg hlt, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hmod_val (x.1 - 1) (by omega) (by omega), hmod_val (y.1 - 1) (by omega) (by omega)] at hmod
            split_ifs at hmod <;> exact Fin.ext (by omega)
      adj := by
        intro t
        have ht_lt := t.2
        by_cases ht0 : t.1 = 0
        · have ht1 : t.1 + 1 = 1 := by omega
          have hne0 : ¬ (t.1 + 1 = 0) := by omega
          change G.Adj (if h0 : t.1 = 0 then c.1 else if h1 : t.1 = 1 then z else _)
            (if h0 : t.1 + 1 = 0 then c.1 else if h1 : t.1 + 1 = 1 then z else _)
          rw [dif_pos ht0, dif_neg hne0, dif_pos ht1]
          exact hzc.symm
        · by_cases ht1 : t.1 = 1
          · have hne0 : ¬ (t.1 + 1 = 0) := by omega
            have hne1 : ¬ (t.1 + 1 = 1) := by omega
            change G.Adj (if h0 : t.1 = 0 then c.1 else if h1 : t.1 = 1 then z else _)
              (if h0 : t.1 + 1 = 0 then c.1 else if h1 : t.1 + 1 = 1 then z else _)
            rw [dif_neg ht0, dif_pos ht1, dif_neg hne0, dif_neg hne1]
            convert hnext_adj_z using 3; apply Fin.ext; simp [ht1]
          · have hne0 : ¬ (t.1 + 1 = 0) := by omega
            have hne1 : ¬ (t.1 + 1 = 1) := by omega
            change G.Adj (if h0 : t.1 = 0 then c.1 else if h1 : t.1 = 1 then z else _)
              (if h0 : t.1 + 1 = 0 then c.1 else if h1 : t.1 + 1 = 1 then z else _)
            rw [dif_neg ht0, dif_neg ht1, dif_neg hne0, dif_neg hne1]
            let idx : Fin ℓ := ⟨(r.1 + (t.1 - 1)) % ℓ, Nat.mod_lt _ (by omega)⟩
            have hne_r : idx ≠ r := by
              intro h; have hval := congrArg Fin.val h; dsimp [idx] at hval
              have hr_lt := r.2
              by_cases hlt : r.1 + (t.1 - 1) < ℓ
              · rw [Nat.mod_eq_of_lt hlt] at hval; omega
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
            have hstep := hother_adj idx hne_r
            convert hstep using 3
            · apply Fin.ext; rfl
            · apply Fin.ext; dsimp [idx]; rw [Nat.mod_add_mod]
              congr 1; omega
    }
    exact ⟨Pfull.f 0, Pfull.f (Fin.last (ℓ + 1)), PathVec.toWalkAux (ℓ + 1) Pfull.f Pfull.adj,
      Pfull.isHamiltonian_of_card_eq (by omega)⟩
  · -- `C` lies completely in `G`: build path `z — c — C(i₀) — C(i₀+1) — ...`
    push Not at huses
    obtain ⟨i₀, hi₀⟩ := hcnbr
    let Pfull : PathVec G (ℓ + 1) := {
      f := fun t =>
        if h0 : t.1 = 0 then z
        else if h1 : t.1 = 1 then c.1
        else (C.f ⟨(i₀.1 + (t.1 - 2)) % ℓ, Nat.mod_lt _ (by omega)⟩).1
      inj := by
        intro x y hxy; dsimp only at hxy
        by_cases hx0 : x.1 = 0 <;> by_cases hy0 : y.1 = 0
        · exact Fin.ext (by omega)
        · rw [dif_pos hx0, dif_neg hy0] at hxy
          by_cases hy1 : y.1 = 1
          · rw [dif_pos hy1] at hxy; exact absurd hxy.symm c.2
          · rw [dif_neg hy1] at hxy; exact absurd hxy.symm (C.f _).2
        · rw [dif_neg hx0, dif_pos hy0] at hxy
          by_cases hx1 : x.1 = 1
          · rw [dif_pos hx1] at hxy; exact absurd hxy c.2
          · rw [dif_neg hx1] at hxy; exact absurd hxy (C.f _).2
        · rw [dif_neg hx0, dif_neg hy0] at hxy
          by_cases hx1 : x.1 = 1 <;> by_cases hy1 : y.1 = 1
          · exact Fin.ext (by omega)
          · rw [dif_pos hx1, dif_neg hy1] at hxy; exact absurd hxy.symm (hc_ne_Cf _)
          · rw [dif_neg hx1, dif_pos hy1] at hxy; exact absurd hxy (hc_ne_Cf _)
          · rw [dif_neg hx1, dif_neg hy1] at hxy
            have hmod := congrArg Fin.val (C.inj (Subtype.ext hxy)); dsimp at hmod
            have hi_lt := i₀.2; have hx_lt := x.2; have hy_lt := y.2
            have hmod_val : ∀ k : ℕ, k < ℓ → (i₀.1 + k) % ℓ = if i₀.1 + k < ℓ then i₀.1 + k else i₀.1 + k - ℓ := by
              intro k hkℓ
              by_cases hlt : i₀.1 + k < ℓ
              · rw [if_pos hlt, Nat.mod_eq_of_lt hlt]
              · rw [if_neg hlt, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hmod_val (x.1 - 2) (by omega), hmod_val (y.1 - 2) (by omega)] at hmod
            split_ifs at hmod <;> exact Fin.ext (by omega)
      adj := by
        intro t
        have ht_lt := t.2
        by_cases ht0 : t.1 = 0
        · have ht1 : t.1 + 1 = 1 := by omega
          have hne0 : ¬ (t.1 + 1 = 0) := by omega
          change G.Adj (if h0 : t.1 = 0 then z else if h1 : t.1 = 1 then c.1 else _)
            (if h0 : t.1 + 1 = 0 then z else if h1 : t.1 + 1 = 1 then c.1 else _)
          rw [dif_pos ht0, dif_neg hne0, dif_pos ht1]
          exact hzc
        · by_cases ht1 : t.1 = 1
          · have hne0 : ¬ (t.1 + 1 = 0) := by omega
            have hne1 : ¬ (t.1 + 1 = 1) := by omega
            change G.Adj (if h0 : t.1 = 0 then z else if h1 : t.1 = 1 then c.1 else _)
              (if h0 : t.1 + 1 = 0 then z else if h1 : t.1 + 1 = 1 then c.1 else _)
            rw [dif_neg ht0, dif_pos ht1, dif_neg hne0, dif_neg hne1]
            convert hi₀ using 3; apply Fin.ext; simp [ht1, Nat.mod_eq_of_lt i₀.2]
          · have hne0 : ¬ (t.1 + 1 = 0) := by omega
            have hne1 : ¬ (t.1 + 1 = 1) := by omega
            change G.Adj (if h0 : t.1 = 0 then z else if h1 : t.1 = 1 then c.1 else _)
              (if h0 : t.1 + 1 = 0 then z else if h1 : t.1 + 1 = 1 then c.1 else _)
            rw [dif_neg ht0, dif_neg ht1, dif_neg hne0, dif_neg hne1]
            let idx : Fin ℓ := ⟨(i₀.1 + (t.1 - 2)) % ℓ, Nat.mod_lt _ (by omega)⟩
            have hstep := huses idx
            convert hstep using 3
            · apply Fin.ext; rfl
            · apply Fin.ext; dsimp [idx]; rw [Nat.mod_add_mod]
              congr 1; omega
    }
    exact ⟨Pfull.f 0, Pfull.f (Fin.last (ℓ + 1)), PathVec.toWalkAux (ℓ + 1) Pfull.f Pfull.adj,
      Pfull.isHamiltonian_of_card_eq (by omega)⟩

/-- Shared `n = 15, Δ = 5` window closer: given disjoint `W, S_W ⊆ V \ {z}` with `|W| = 5`,
    `|S_W| = 5`, and `∀ w ∈ W, (N_G(w)).erase z ⊆ S_W`, contradict `Ls G < 10`. -/
private lemma delZ_oneTough_window_close_s5_15 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hn : Fintype.card V = 15)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v) (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (W S_W : Finset V) (hDisj : Disjoint W S_W) (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hWcard : W.card = 5) (hSWcard : S_W.card = 5)
    (hNsub : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W) : False := by
  classical
  let T : Finset V := (Finset.univ.erase z) \ (W ∪ S_W)
  have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z := fun v hv =>
    mem_erase.mpr ⟨fun h => by rcases mem_union.mp hv with h1 | h2; exact hzW (h ▸ h1); exact hzSW (h ▸ h2), mem_univ v⟩
  have hTcard : T.card = 4 := by
    dsimp only [T]
    rw [card_sdiff_of_subset hWSW_sub, card_erase_of_mem (mem_univ z), card_univ,
      card_union_of_disjoint hDisj, hn, hWcard, hSWcard]
  have hT_notZ : ∀ x ∈ T, x ≠ z := fun x hx => (mem_erase.mp (mem_sdiff.mp hx).1).1
  have hpart : ∀ v : V, v = z ∨ v ∈ W ∨ v ∈ S_W ∨ v ∈ T := fun v => by
    by_cases hvz : v = z; exact Or.inl hvz
    by_cases hvW : v ∈ W; exact Or.inr (Or.inl hvW)
    by_cases hvSW : v ∈ S_W; exact Or.inr (Or.inr (Or.inl hvSW))
    exact Or.inr (Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩, by simp [hvW, hvSW]⟩)))
  have hW_deg : ∀ w ∈ W, 4 ≤ (G.neighborFinset w ∩ S_W).card ∧
      (¬ G.Adj z w → (G.neighborFinset w ∩ S_W).card = 5) := fun w hw => by
    have hwz : w ≠ z := fun h => hzW (h ▸ hw)
    have hdw := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdw
    have heq : (G.neighborFinset w).erase z = G.neighborFinset w ∩ S_W := by
      ext x; simp only [mem_erase, mem_inter]
      constructor
      · intro hx; exact ⟨hx.2, hNsub w hw (mem_erase.mpr hx)⟩
      · intro ⟨hxN, hxSW⟩; exact ⟨fun h => hzSW (h ▸ hxSW), hxN⟩
    have hle5 : (G.neighborFinset w ∩ S_W).card ≤ 5 := (card_le_card inter_subset_right).trans (le_of_eq hSWcard)
    by_cases hzw : G.Adj z w
    · have hzmem : z ∈ G.neighborFinset w := (G.mem_neighborFinset w z).mpr hzw.symm
      have hc := card_erase_of_mem hzmem; rw [heq] at hc
      exact ⟨by omega, fun h => absurd hzw h⟩
    · have hznot : z ∉ G.neighborFinset w := fun h => hzw ((G.mem_neighborFinset w z).mp h).symm
      have hc : ((G.neighborFinset w).erase z).card = (G.neighborFinset w).card := by rw [erase_eq_of_notMem hznot]
      rw [heq] at hc; exact ⟨by omega, fun _ => by omega⟩
  have hW_cov2 : ∀ s1 ∈ S_W, ∀ s2 ∈ S_W, s1 ≠ s2 → ∀ w ∈ W, G.Adj s1 w ∨ G.Adj s2 w := by
    intro s1 hs1 s2 hs2 hne w hw
    by_contra hnone; push Not at hnone
    have hsub : G.neighborFinset w ∩ S_W ⊆ (S_W.erase s1).erase s2 := fun x hx =>
      mem_erase.mpr ⟨fun h => hnone.2 (h ▸ ((G.mem_neighborFinset w x).mp (mem_inter.mp hx).1).symm),
        mem_erase.mpr ⟨fun h => hnone.1 (h ▸ ((G.mem_neighborFinset w x).mp (mem_inter.mp hx).1).symm), (mem_inter.mp hx).2⟩⟩
    have hc := card_le_card hsub
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hs2⟩), card_erase_of_mem hs1, hSWcard] at hc
    have := (hW_deg w hw).1; omega
  obtain ⟨b1, hb1W, hb1_nz⟩ : ∃ b1 ∈ W, ¬ G.Adj z b1 := by
    by_contra hall; push Not at hall
    have hsub : W ⊆ G.neighborFinset z := fun w hw => (G.mem_neighborFinset z w).mpr (hall w hw)
    have hc := card_le_card hsub; rw [hWcard, G.card_neighborFinset_eq_degree] at hc; omega
  have hb1_all : ∀ s ∈ S_W, G.Adj b1 s := fun s hs => by
    have heq : G.neighborFinset b1 ∩ S_W = S_W :=
      eq_of_subset_of_card_le inter_subset_right (by rw [(hW_deg b1 hb1W).2 hb1_nz, hSWcard])
    exact (G.mem_neighborFinset b1 s).mp (mem_inter.mp (heq ▸ hs)).1
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := fun x hx w hw hxw => by
    have hx_in : x ∈ S_W := hNsub w hw (mem_erase.mpr ⟨hT_notZ x hx, (G.mem_neighborFinset w x).mpr hxw.symm⟩)
    exact (mem_sdiff.mp hx).2 (mem_union_right _ hx_in)
  -- If any `x ∈ T` has `|N(x) ∩ S_W| ≤ 1`, then `x` dominates `T ∪ {z}`, giving 4-vertex CDS `{b1, s1, s2, x}`
  have hT_ge2 : ∀ x ∈ T, 2 ≤ (G.neighborFinset x ∩ S_W).card := by
    intro x hxT
    by_contra hlt
    have hle1 : (G.neighborFinset x ∩ S_W).card ≤ 1 := by omega
    have hdx := hrest x (hT_notZ x hxT); rw [← G.card_neighborFinset_eq_degree] at hdx
    have hsub : G.neighborFinset x ⊆ insert z ((T.erase x) ∪ (G.neighborFinset x ∩ S_W)) := fun y hy => by
      have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hy
      rcases hpart y with hyz | hyW | hySW | hyT
      · rw [hyz]; exact mem_insert_self z _
      · exact absurd hxy (hT_no_W x hxT y hyW)
      · exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨hy, hySW⟩))
      · exact mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨hxy.ne.symm, hyT⟩))
    have hc := (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ (card_union_le _ _)))
    rw [card_erase_of_mem hxT, hTcard] at hc
    have heq1 : (G.neighborFinset x ∩ S_W).card = 1 := by omega
    have hEq : G.neighborFinset x = insert z ((T.erase x) ∪ (G.neighborFinset x ∩ S_W)) := by
      refine eq_of_subset_of_card_le hsub ?_
      have hc2 : (insert z ((T.erase x) ∪ (G.neighborFinset x ∩ S_W))).card ≤ 5 :=
        (card_insert_le _ _).trans (Nat.succ_le_succ ((card_union_le _ _).trans (by rw [card_erase_of_mem hxT, hTcard]; omega)))
      omega
    obtain ⟨s1, hs1_mem⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset x ∩ S_W).card)
    have hxs1 : G.Adj x s1 := (G.mem_neighborFinset x s1).mp (mem_inter.mp hs1_mem).1
    have hs1SW : s1 ∈ S_W := (mem_inter.mp hs1_mem).2
    obtain ⟨s2, hs2_er⟩ := card_pos.mp (by rw [card_erase_of_mem hs1SW, hSWcard]; omega : 0 < (S_W.erase s1).card)
    have hs2ne : s2 ≠ s1 := (mem_erase.mp hs2_er).1
    have hs2SW : s2 ∈ S_W := (mem_erase.mp hs2_er).2
    let D : Finset V := insert x (insert s1 (insert s2 {b1}))
    have hDcard : D.card ≤ 4 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
        (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))))
    have hDconn : (G.induce (D : Set V)).Connected := by
      have h1 : (G.induce ((insert s2 {b1} : Finset V) : Set V)).Connected := by
        refine connected_insert_star G s2 {b1} fun u hu => ?_
        rw [mem_singleton.mp hu]; exact (hb1_all s2 hs2SW).symm
      have h2 : (G.induce ((insert s1 (insert s2 {b1}) : Finset V) : Set V)).Connected :=
        connected_insert_of_adj G (insert s2 {b1}) h1 s1 b1 (mem_insert_of_mem (mem_singleton_self b1)) (hb1_all s1 hs1SW)
      exact connected_insert_of_adj G (insert s1 (insert s2 {b1})) h2 x s1 (mem_insert_self s1 _) hxs1.symm
    let R := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
    have hR0 : R = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro v hv
      have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
      have hvno := (mem_filter.mp hv).2
      rcases hpart v with hvz | hvW | hvSW | hvT
      · subst hvz; exact hvno x (mem_insert_self x _) ((G.mem_neighborFinset x v).mp (hEq ▸ mem_insert_self v _))
      · rcases hW_cov2 s1 hs1SW s2 hs2SW hs2ne.symm v hvW with ha | hb
        · exact hvno s1 (mem_insert_of_mem (mem_insert_self s1 _)) ha
        · exact hvno s2 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s2 _))) hb
      · exact hvno b1 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1)))) (hb1_all v hvSW)
      · by_cases hvx : v = x
        · exact hvnotD (hvx ▸ mem_insert_self x _)
        · exact hvno x (mem_insert_self x _) ((G.mem_neighborFinset x v).mp
            (hEq ▸ mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨hvx, hvT⟩))))
    exact cds_absurd_of_uncov G hConn 5 (by rw [hn]) hLs D ⟨x, mem_insert_self x _⟩ hDconn
      (by change D.card + R.card ≤ 5; rw [hR0, card_empty]; omega)
  -- Every `x ∈ T` has `|S_W \ N(x)| ≤ 3`, so `∑ C(|S_W \ N(x)|, 2) ≤ 4 * 3 = 12 < 20 = 2 * C(5, 2)`
  have hSWpow : (S_W.powersetCard 2).card = 10 := by rw [card_powersetCard, hSWcard]; decide
  have hsum_lt : ∑ x ∈ T, ((S_W \ G.neighborFinset x).powersetCard 2).card < 2 * (S_W.powersetCard 2).card := by
    have hle12 : ∑ x ∈ T, ((S_W \ G.neighborFinset x).powersetCard 2).card ≤ 12 := by
      calc ∑ x ∈ T, ((S_W \ G.neighborFinset x).powersetCard 2).card
          ≤ ∑ _x ∈ T, (3 : ℕ) := sum_le_sum fun x hx => by
            rw [card_powersetCard]
            have hsdiff : (S_W \ G.neighborFinset x).card + (G.neighborFinset x ∩ S_W).card = 5 := by
              rw [inter_comm, ← hSWcard]; exact card_sdiff_add_card_inter S_W (G.neighborFinset x)
            have hle3 : (S_W \ G.neighborFinset x).card ≤ 3 := by have := hT_ge2 x hx; omega
            exact (Nat.choose_le_choose 2 hle3).trans (by decide)
        _ = 12 := by rw [sum_const, hTcard, smul_eq_mul]
    rw [hSWpow]; omega
  obtain ⟨S', hS'mem, hS'lt2⟩ := exists_lt_miss_powersetCard_s5 G S_W T 2 2 hsum_lt
  obtain ⟨hS'sub, hS'c⟩ := mem_powersetCard.mp hS'mem
  obtain ⟨s1, hs1S', s2, hs2S', h12⟩ := Finset.one_lt_card.mp (by omega : 1 < S'.card)
  let D : Finset V := insert b1 S'
  have hDcard : D.card ≤ 3 := (card_insert_le _ _).trans (by omega)
  have hDconn : (G.induce (D : Set V)).Connected :=
    connected_insert_star G b1 S' fun s hs => hb1_all s (hS'sub hs)
  let R := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
  have hRsub : R ⊆ insert z (T.filter (fun x => ∀ s ∈ S', ¬ G.Adj s x)) := fun v hv => by
    have hvno := (mem_filter.mp hv).2
    rcases hpart v with hvz | hvW | hvSW | hvT
    · rw [hvz]; exact mem_insert_self z _
    · rcases hW_cov2 s1 (hS'sub hs1S') s2 (hS'sub hs2S') h12 v hvW with ha | hb
      · exact absurd ha (hvno s1 (mem_insert_of_mem hs1S'))
      · exact absurd hb (hvno s2 (mem_insert_of_mem hs2S'))
    · exact absurd (hb1_all v hvSW) (hvno b1 (mem_insert_self b1 _))
    · exact mem_insert_of_mem (mem_filter.mpr ⟨hvT, fun s hs => hvno s (mem_insert_of_mem hs)⟩)
  have hRle2 : R.card ≤ 2 := by
    have h1 := (card_le_card hRsub).trans (card_insert_le _ _); omega
  exact cds_absurd_of_uncov G hConn 5 (by rw [hn]) hLs D ⟨b1, mem_insert_self b1 _⟩ hDconn
    (by change D.card + R.card ≤ 5; omega)

/-- **`s = 5, n = 14`, `IsOneTough (G - z)` ⇒ `IsTraceable G`** (unconditional, 0 sorry; no `Ls` needed!). -/
theorem delZ_oneTough_s5_14 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hn : Fintype.card V = 14)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v) (hdz : G.degree z < 5)
    (htough : IsOneTough (G.induce {v : V | v ≠ z})) : IsTraceable G := by
  classical
  by_contra hnotT
  by_cases hdz4 : G.degree z = 4
  · -- `d_z = 4`: `JoinK1 G` has `|V(H)| = 15`, `δ(H) ≥ 5`, `σ₃(H) ≥ 16 = 3 * 5 + 1`
    let H := JoinK1 G
    have hcardH : Fintype.card (Option V) = 15 := by rw [Fintype.card_option, hn]
    have htoughH : IsOneTough H := isOneTough_joinK1_of_delZ G hConn z htough
    have hdegH : ∀ v : Option V, 5 ≤ H.degree v ∧ (v ≠ some z → 6 ≤ H.degree v) := fun v => by
      cases v with
      | none =>
        rw [← H.card_neighborFinset_eq_degree]
        have hsub : Finset.univ.erase (none : Option V) ⊆ H.neighborFinset none := fun w hw => by
          cases w with
          | none => exact absurd rfl (mem_erase.mp hw).1
          | some x => simp [H, JoinK1]
        have hle := card_le_card hsub
        rw [card_erase_of_mem (mem_univ _), card_univ, hcardH] at hle
        exact ⟨by omega, fun _ => by omega⟩
      | some x =>
        rw [← H.card_neighborFinset_eq_degree]
        have hsub : insert (none : Option V) ((G.neighborFinset x).image some) ⊆ H.neighborFinset (some x) := fun w hw => by
          rcases mem_insert.mp hw with rfl | hw'
          · simp [H, JoinK1]
          · obtain ⟨y, hy, rfl⟩ := mem_image.mp hw'
            exact (H.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset x y).mp hy)
        have hle := card_le_card hsub
        rw [card_insert_of_notMem (by simp), card_image_of_injective _ (fun _ _ h => Option.some.inj h),
          G.card_neighborFinset_eq_degree] at hle
        by_cases hxz : x = z
        · subst hxz; exact ⟨by omega, fun h => absurd rfl h⟩
        · have := hrest x hxz; exact ⟨by omega, fun _ => by omega⟩
    have hminH : ∀ v : Option V, 5 ≤ H.degree v := fun v => (hdegH v).1
    have hsigma3 : ∀ x y w : Option V, x ≠ y → x ≠ w → y ≠ w →
        ¬ H.Adj x y → ¬ H.Adj x w → ¬ H.Adj y w →
        16 ≤ H.degree x + H.degree y + H.degree w := fun x y w hxy hxw hyw _ _ _ => by
      by_cases hx : x = some z
      · have hy := (hdegH y).2 (fun h => hxy (hx.trans h.symm))
        have hw := (hdegH w).2 (fun h => hxw (hx.trans h.symm))
        have := hminH x; omega
      · by_cases hy : y = some z
        · have hx' := (hdegH x).2 hx
          have hw := (hdegH w).2 (fun h => hyw (hy.trans h.symm))
          have := hminH y; omega
        · have hx' := (hdegH x).2 hx; have hy' := (hdegH y).2 hy; have := hminH w; omega
    obtain ⟨ℓ, C₀, hmax⟩ := exists_max_cycleVec H (exists_cycle_of_minDeg_ge2 H (fun v => by have := hminH v; omega))
    have hℓ_le : ℓ ≤ 15 := by
      have hc := card_le_card (subset_univ C₀.verts); rw [C₀.card_verts, card_univ, hcardH] at hc; exact hc
    have hℓ_lt : ℓ < Fintype.card (Option V) := by
      rw [hcardH]; by_contra hge
      have hℓ_eq : ℓ = Fintype.card (Option V) := by rw [hcardH]; omega
      exact hnotT (isTraceable_of_hamCycle_joinK1 G (hℓ_eq ▸ C₀))
    have hdom_all : ∀ C : CycleVec H ℓ, ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ H.Adj x y := fun C x hx y hy =>
      bmsv_theorem5 H htoughH (fun a b c h1 h2 h3 h4 h5 h6 => (by omega : Fintype.card (Option V) ≤ 16).trans (hsigma3 a b c h1 h2 h3 h4 h5 h6)) C hmax x y hx hy
    have hseed := exists_hoa_seed_of_sigma3_le_3d1_pub H htoughH (d := 5) (by omega) hminH C₀ hmax
      hdom_all hℓ_lt (by omega) (by omega) hsigma3
    obtain ⟨I, hI_indep, hI_card, hNI_card⟩ :=
      hoa_theorem1 H htoughH hmax hdom_all hℓ_lt (by omega) hsigma3 hseed
    obtain ⟨x₀, hx₀I⟩ := card_pos.mp (by omega : 0 < I.card)
    have hN_ne : (Finset.univ.filter (fun w : Option V => ∃ x ∈ I, H.Adj x w)).Nonempty := by
      have hd : 0 < H.degree x₀ := by have := hminH x₀; omega
      rw [← H.card_neighborFinset_eq_degree] at hd
      obtain ⟨y, hy⟩ := card_pos.mp hd
      exact ⟨y, mem_filter.mpr ⟨mem_univ y, x₀, hx₀I, (H.mem_neighborFinset x₀ y).mp hy⟩⟩
    exact not_exists_oneTough_indep_tight H htoughH I hI_indep hN_ne
      (if h : (Finset.univ.filter (fun w : Option V => ∃ x ∈ I, H.Adj x w)).card < I.card
       then Or.inl h else Or.inr ⟨by omega, by omega⟩)
  · -- `d_z ≤ 3`: form `G*` on `V \ {z}` with `σ₃(G*) ≥ 14 > 13 = |V(G*)|`
    have hdz3 : G.degree z ≤ 3 := by omega
    let G' := G.induce {v : V | v ≠ z}
    have hcardV' : Fintype.card ({v : V | v ≠ z} : Set V) = 13 := by
      rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp),
        card_erase_of_mem (mem_univ z), card_univ, hn]
    haveI : Nonempty ({v : V | v ≠ z} : Set V) := Fintype.card_pos_iff.mp (by omega)
    have hminG' : ∀ v : ({v : V | v ≠ z} : Set V), 4 ≤ G'.degree v := delZ_degree_ge G z hrest
    have hdegG'_5 : ∀ v : ({v : V | v ≠ z} : Set V), ¬ G.Adj z v.1 → 5 ≤ G'.degree v := fun v hnz => by
      have hdv := hrest v.1 v.2; rw [← G.card_neighborFinset_eq_degree] at hdv
      rw [← G'.card_neighborFinset_eq_degree]
      have himg : (G'.neighborFinset v).image Subtype.val = G.neighborFinset v.1 := by
        ext x; simp only [mem_image, G'.mem_neighborFinset, G.mem_neighborFinset]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hx; exact ⟨⟨x, fun h => hnz (h ▸ hx.symm)⟩, hx, rfl⟩
      rw [← card_image_of_injective _ Subtype.val_injective, himg]; exact hdv
    have hclose_Gstar : ∀ (a b : V) (hza : G.Adj z a) (hzb : G.Adj z b)
        (Gstar : SimpleGraph ({v : V | v ≠ z} : Set V)) [DecidableRel Gstar.Adj]
        (hle : ∀ u v, G'.Adj u v → Gstar.Adj u v)
        (hGstar : ∀ u v, Gstar.Adj u v → G.Adj u.1 v.1 ∨ (u.1 = a ∧ v.1 = b) ∨ (u.1 = b ∧ v.1 = a))
        (hno2_deg4 : ∀ x y : ({v : V | v ≠ z} : Set V), x ≠ y → ¬ Gstar.Adj x y →
          5 ≤ Gstar.degree x ∨ 5 ≤ Gstar.degree y), False := by
      intro a b hza hzb Gstar _ hle hGstar hno2_deg4
      have htough_star : IsOneTough Gstar := isOneTough_addEdge G' Gstar htough hle
      have hmin_star : ∀ v : ({v : V | v ≠ z} : Set V), 4 ≤ Gstar.degree v := fun v =>
        (hminG' v).trans (by
          rw [← G'.card_neighborFinset_eq_degree, ← Gstar.card_neighborFinset_eq_degree]
          exact card_le_card fun x hx => (Gstar.mem_neighborFinset v x).mpr (hle v x ((G'.mem_neighborFinset v x).mp hx)))
      have hsigma3 : ∀ x y w : ({v : V | v ≠ z} : Set V), x ≠ y → x ≠ w → y ≠ w →
          ¬ Gstar.Adj x y → ¬ Gstar.Adj x w → ¬ Gstar.Adj y w →
          14 ≤ Gstar.degree x + Gstar.degree y + Gstar.degree w := fun x y w hxy hxw hyw nxy nxw nyw => by
        have hx4 := hmin_star x; have hy4 := hmin_star y; have hw4 := hmin_star w
        rcases hno2_deg4 x y hxy nxy with hx5 | hy5
        · rcases hno2_deg4 y w hyw nyw with hy5 | hw5 <;> omega
        · rcases hno2_deg4 x w hxw nxw with hx5 | hw5 <;> omega
      obtain ⟨ℓ, C₀, hmax⟩ := exists_max_cycleVec Gstar (exists_cycle_of_minDeg_ge2 Gstar (fun v => by have := hmin_star v; omega))
      have hℓ_le : ℓ ≤ 13 := by
        have hc := card_le_card (subset_univ C₀.verts); rw [C₀.card_verts, card_univ, hcardV'] at hc; exact hc
      have hℓ_lt : ℓ < Fintype.card ({v : V | v ≠ z} : Set V) := by
        rw [hcardV']; by_contra hge
        have hℓ_eq : ℓ = Fintype.card ({v : V | v ≠ z} : Set V) := by rw [hcardV']; omega
        exact hnotT (isTraceable_of_hamCycle_delZ_addEdge G hConn z a b hza hzb Gstar hGstar (hℓ_eq ▸ C₀))
      have hdom_all : ∀ C : CycleVec Gstar ℓ, ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ Gstar.Adj x y := fun C x hx y hy =>
        bmsv_theorem5 Gstar htough_star (fun p q r h1 h2 h3 h4 h5 h6 => (by omega : Fintype.card ({v : V | v ≠ z} : Set V) ≤ 14).trans (hsigma3 p q r h1 h2 h3 h4 h5 h6)) C hmax x y hx hy
      have hseed : ∃ (C : CycleVec Gstar ℓ) (v₀ : ({v : V | v ≠ z} : Set V)),
          v₀ ∉ C.verts ∧ 14 ≤ 3 * Gstar.degree v₀ := by
        by_cases hex5 : ∃ v₀ : ({v : V | v ≠ z} : Set V), v₀ ∉ C₀.verts ∧ 5 ≤ Gstar.degree v₀
        · obtain ⟨v₀, hv₀, hd5⟩ := hex5; exact ⟨C₀, v₀, hv₀, by omega⟩
        · exfalso
          push Not at hex5
          obtain ⟨c, hc⟩ : ∃ c : ({v : V | v ≠ z} : Set V), c ∉ C₀.verts := by
            by_contra hall; push Not at hall
            have hc := congrArg Finset.card (eq_univ_iff_forall.mpr hall)
            rw [C₀.card_verts, card_univ] at hc; omega
          have huniq : ∀ x : ({v : V | v ≠ z} : Set V), x ∉ C₀.verts → x = c := fun x hx => by
            by_contra hne
            rcases hno2_deg4 x c hne (hdom_all C₀ x hx c hc) with hx5 | hc5
            · exact absurd hx5 (by have := hex5 x hx; omega)
            · exact absurd hc5 (by have := hex5 c hc; omega)
          have hℓ12 : ℓ = 12 := by
            have hun : insert c C₀.verts = Finset.univ := eq_univ_iff_forall.mpr fun x => by
              by_cases hx : x ∈ C₀.verts; exact mem_insert_of_mem hx
              rw [huniq x hx]; exact mem_insert_self c _
            have := congrArg Finset.card hun
            rw [card_insert_of_notMem hc, C₀.card_verts, card_univ, hcardV'] at this; omega
          have hzc : G.Adj z c.1 := by
            by_contra hnz
            have h5 : 5 ≤ Gstar.degree c := (hdegG'_5 c hnz).trans (by
              rw [← G'.card_neighborFinset_eq_degree, ← Gstar.card_neighborFinset_eq_degree]
              exact card_le_card fun x hx => (Gstar.mem_neighborFinset c x).mpr (hle c x ((G'.mem_neighborFinset c x).mp hx)))
            have := hex5 c hc; omega
          have hcnbr : ∃ i : Fin ℓ, G.Adj c.1 (C₀.f i).1 := by
            have hd : 0 < G'.degree c := by have := hminG' c; omega
            rw [← G'.card_neighborFinset_eq_degree] at hd
            obtain ⟨y, hy⟩ := card_pos.mp hd
            have hcy : G'.Adj c y := (G'.mem_neighborFinset c y).mp hy
            have hyC : y ∈ C₀.verts := by
              by_contra hyn; exact G'.irrefl ((huniq y hyn) ▸ hcy)
            obtain ⟨i, hi⟩ := C₀.mem_verts.mp hyC
            exact ⟨i, hi ▸ hcy⟩
          exact hnotT (isTraceable_of_cycle_missing_one_delZ_addEdge G z a b hza hzb Gstar hGstar
            (by rw [hn, hℓ12]) C₀ c hc hzc hcnbr)
      obtain ⟨I, hI_indep, hI_card, hNI_card⟩ :=
        hoa_theorem1 Gstar htough_star hmax hdom_all hℓ_lt (by omega) hsigma3 hseed
      obtain ⟨x₀, hx₀I⟩ := card_pos.mp (by omega : 0 < I.card)
      have hN_ne : (Finset.univ.filter (fun w : ({v : V | v ≠ z} : Set V) => ∃ x ∈ I, Gstar.Adj x w)).Nonempty := by
        have hd : 0 < Gstar.degree x₀ := by have := hmin_star x₀; omega
        rw [← Gstar.card_neighborFinset_eq_degree] at hd
        obtain ⟨y, hy⟩ := card_pos.mp hd
        exact ⟨y, mem_filter.mpr ⟨mem_univ y, x₀, hx₀I, (Gstar.mem_neighborFinset x₀ y).mp hy⟩⟩
      exact not_exists_oneTough_indep_tight Gstar htough_star I hI_indep hN_ne (Or.inl (by omega))
    have hz_deg_pos : 0 < G.degree z := by
      haveI : Nonempty V := ⟨z⟩
      obtain ⟨y, hyne⟩ := exists_ne z
      obtain ⟨p⟩ := hConn z y
      cases p with
      | nil => exact absurd rfl hyne
      | @cons _ w _ hadj _ =>
        rw [← G.card_neighborFinset_eq_degree]
        exact card_pos.mpr ⟨w, (G.mem_neighborFinset z w).mpr hadj⟩
    obtain ⟨a0, ha0N⟩ := card_pos.mp (by rw [G.card_neighborFinset_eq_degree]; exact hz_deg_pos)
    have hza0 : G.Adj z a0 := (G.mem_neighborFinset z a0).mp ha0N
    by_cases hnonedge : ∃ a b : V, G.Adj z a ∧ G.Adj z b ∧ a ≠ b ∧ ¬ G.Adj a b
    · obtain ⟨a, b, hza, hzb, hab, hnab⟩ := hnonedge
      let Gstar : SimpleGraph ({v : V | v ≠ z} : Set V) := {
        Adj := fun u v => G'.Adj u v ∨ (u.1 = a ∧ v.1 = b) ∨ (u.1 = b ∧ v.1 = a)
        symm := ⟨fun _ _ h => by rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inl h1.symm; exact Or.inr (Or.inr ⟨h2, h1⟩); exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
        loopless := ⟨fun u h => by rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩; exact G'.irrefl h1; exact hab (h1.symm.trans h2); exact hab (h2.symm.trans h1)⟩
      }
      have hdeg_ab : ∀ v : ({v : V | v ≠ z} : Set V), v.1 = a ∨ v.1 = b → 5 ≤ Gstar.degree v := fun v hv => by
        rw [← Gstar.card_neighborFinset_eq_degree]
        have hother : ∃ w : ({v : V | v ≠ z} : Set V), w ∉ G'.neighborFinset v ∧ w ∈ Gstar.neighborFinset v := by
          rcases hv with rfl | rfl
          · refine ⟨⟨b, hzb.ne.symm⟩, fun h => hnab ((G'.mem_neighborFinset _ _).mp h), (Gstar.mem_neighborFinset _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
          · refine ⟨⟨a, hza.ne.symm⟩, fun h => hnab ((G'.mem_neighborFinset _ _).mp h).symm, (Gstar.mem_neighborFinset _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
        obtain ⟨w, hw_not, hw_in⟩ := hother
        have hsub : insert w (G'.neighborFinset v) ⊆ Gstar.neighborFinset v := insert_subset hw_in fun x hx =>
          (Gstar.mem_neighborFinset v x).mpr (Or.inl ((G'.mem_neighborFinset v x).mp hx))
        have hc := card_le_card hsub
        rw [card_insert_of_notMem hw_not, G'.card_neighborFinset_eq_degree] at hc
        have := hminG' v; omega
      exact hclose_Gstar a b hza hzb Gstar (fun _ _ h => Or.inl h) (fun _ _ h => h) fun x y hxy _ => by
        by_cases hxab : x.1 = a ∨ x.1 = b; exact Or.inl (hdeg_ab x hxab)
        by_cases hyab : y.1 = a ∨ y.1 = b; exact Or.inr (hdeg_ab y hyab)
        by_cases hzx : G.Adj z x.1
        · by_cases hzy : G.Adj z y.1
          · exfalso
            have hsub : ({a, b, x.1, y.1} : Finset V) ⊆ G.neighborFinset z := fun u hu => by
              simp only [mem_insert, mem_singleton] at hu
              rcases hu with hua | hub | hux | huy
              · rw [hua]; exact (G.mem_neighborFinset z a).mpr hza
              · rw [hub]; exact (G.mem_neighborFinset z b).mpr hzb
              · rw [hux]; exact (G.mem_neighborFinset z x.1).mpr hzx
              · rw [huy]; exact (G.mem_neighborFinset z y.1).mpr hzy
            have hcard4 : ({a, b, x.1, y.1} : Finset V).card = 4 := by
              have hxa : x.1 ≠ a := fun h => hxab (Or.inl h)
              have hxb : x.1 ≠ b := fun h => hxab (Or.inr h)
              have hya : y.1 ≠ a := fun h => hyab (Or.inl h)
              have hyb : y.1 ≠ b := fun h => hyab (Or.inr h)
              have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
              rw [card_insert_of_notMem (by simp [hab, hxa.symm, hya.symm]),
                  card_insert_of_notMem (by simp [hxb.symm, hyb.symm]),
                  card_insert_of_notMem (by simp [hxy']), card_singleton]
            have hc := card_le_card hsub; rw [hcard4, G.card_neighborFinset_eq_degree] at hc; omega
          · exact Or.inr ((hdegG'_5 y hzy).trans (by
              rw [← G'.card_neighborFinset_eq_degree, ← Gstar.card_neighborFinset_eq_degree]
              exact card_le_card fun u hu => (Gstar.mem_neighborFinset y u).mpr (Or.inl ((G'.mem_neighborFinset y u).mp hu))))
        · exact Or.inl ((hdegG'_5 x hzx).trans (by
            rw [← G'.card_neighborFinset_eq_degree, ← Gstar.card_neighborFinset_eq_degree]
            exact card_le_card fun u hu => (Gstar.mem_neighborFinset x u).mpr (Or.inl ((G'.mem_neighborFinset x u).mp hu))))
    · push Not at hnonedge
      exact hclose_Gstar a0 a0 hza0 hza0 G' (fun _ _ h => h) (fun _ _ h => Or.inl h) fun x y hxy nxy => by
        by_cases hzx : G.Adj z x.1
        · by_cases hzy : G.Adj z y.1
          · exact absurd (hnonedge x.1 y.1 hzx hzy (fun h => hxy (Subtype.ext h))) nxy
          · exact Or.inr (hdegG'_5 y hzy)
        · exact Or.inl (hdegG'_5 x hzx)

/-- **`s = 5, n = 15`, `IsOneTough (G - z)`, `Ls G < 10` ⇒ `IsTraceable G`** (unconditional, 0 sorry). -/
theorem delZ_oneTough_s5_15 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hn : Fintype.card V = 15)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v) (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (htough : IsOneTough (G.induce {v : V | v ≠ z})) : IsTraceable G := by
  classical
  by_contra hnotT
  by_cases hdz4 : G.degree z = 4
  · -- `d_z = 4`: `JoinK1 G` has `|V(H)| = 16`, `δ(H) ≥ 5`, `σ₃(H) ≥ 16 = 3 * 5 + 1`
    let H := JoinK1 G
    have hcardH : Fintype.card (Option V) = 16 := by rw [Fintype.card_option, hn]
    have htoughH : IsOneTough H := isOneTough_joinK1_of_delZ G hConn z htough
    have hdegH : ∀ v : Option V, 5 ≤ H.degree v ∧ (v ≠ some z → 6 ≤ H.degree v) := fun v => by
      cases v with
      | none =>
        rw [← H.card_neighborFinset_eq_degree]
        have hsub : Finset.univ.erase (none : Option V) ⊆ H.neighborFinset none := fun w hw => by
          cases w with
          | none => exact absurd rfl (mem_erase.mp hw).1
          | some x => simp [H, JoinK1]
        have hle := card_le_card hsub
        rw [card_erase_of_mem (mem_univ _), card_univ, hcardH] at hle
        exact ⟨by omega, fun _ => by omega⟩
      | some x =>
        rw [← H.card_neighborFinset_eq_degree]
        have hsub : insert (none : Option V) ((G.neighborFinset x).image some) ⊆ H.neighborFinset (some x) := fun w hw => by
          rcases mem_insert.mp hw with rfl | hw'
          · simp [H, JoinK1]
          · obtain ⟨y, hy, rfl⟩ := mem_image.mp hw'
            exact (H.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset x y).mp hy)
        have hle := card_le_card hsub
        rw [card_insert_of_notMem (by simp), card_image_of_injective _ (fun _ _ h => Option.some.inj h),
          G.card_neighborFinset_eq_degree] at hle
        by_cases hxz : x = z
        · subst hxz; exact ⟨by omega, fun h => absurd rfl h⟩
        · have := hrest x hxz; exact ⟨by omega, fun _ => by omega⟩
    have hminH : ∀ v : Option V, 5 ≤ H.degree v := fun v => (hdegH v).1
    have hsigma3 : ∀ x y w : Option V, x ≠ y → x ≠ w → y ≠ w →
        ¬ H.Adj x y → ¬ H.Adj x w → ¬ H.Adj y w →
        16 ≤ H.degree x + H.degree y + H.degree w := fun x y w hxy hxw hyw _ _ _ => by
      by_cases hx : x = some z
      · have hy := (hdegH y).2 (fun h => hxy (hx.trans h.symm))
        have hw := (hdegH w).2 (fun h => hxw (hx.trans h.symm))
        have := hminH x; omega
      · by_cases hy : y = some z
        · have hx' := (hdegH x).2 hx
          have hw := (hdegH w).2 (fun h => hyw (hy.trans h.symm))
          have := hminH y; omega
        · have hx' := (hdegH x).2 hx; have hy' := (hdegH y).2 hy; have := hminH w; omega
    obtain ⟨ℓ, C₀, hmax⟩ := exists_max_cycleVec H (exists_cycle_of_minDeg_ge2 H (fun v => by have := hminH v; omega))
    have hℓ_le : ℓ ≤ 16 := by
      have hc := card_le_card (subset_univ C₀.verts); rw [C₀.card_verts, card_univ, hcardH] at hc; exact hc
    have hℓ_lt : ℓ < Fintype.card (Option V) := by
      rw [hcardH]; by_contra hge
      have hℓ_eq : ℓ = Fintype.card (Option V) := by rw [hcardH]; omega
      exact hnotT (isTraceable_of_hamCycle_joinK1 G (hℓ_eq ▸ C₀))
    have hdom_all : ∀ C : CycleVec H ℓ, ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ H.Adj x y := fun C x hx y hy =>
      bmsv_theorem5 H htoughH (fun a b c h1 h2 h3 h4 h5 h6 => (by omega : Fintype.card (Option V) ≤ 16).trans (hsigma3 a b c h1 h2 h3 h4 h5 h6)) C hmax x y hx hy
    have hseed := exists_hoa_seed_of_sigma3_le_3d1_pub H htoughH (d := 5) (by omega) hminH C₀ hmax
      hdom_all hℓ_lt (by omega) (by omega) hsigma3
    obtain ⟨I, hI_indep, hI_card, hNI_card⟩ :=
      hoa_theorem1 H htoughH hmax hdom_all hℓ_lt (by omega) hsigma3 hseed
    let N_I : Finset (Option V) := Finset.univ.filter (fun w : Option V => ∃ x ∈ I, H.Adj x w)
    have hI_ge5 : 5 ≤ I.card := by omega
    have hNI_le6 : N_I.card ≤ 6 := by dsimp only [N_I]; omega
    have hnone_not_I : (none : Option V) ∉ I := fun hnone => by
      obtain ⟨x, hxI, hx_ne⟩ := exists_mem_ne (by omega : 1 < I.card) (none : Option V)
      exact hI_indep none hnone x hxI (by cases x with | none => exact absurd rfl hx_ne | some v => simp [H, JoinK1])
    have hnone_in_NI : (none : Option V) ∈ N_I := by
      obtain ⟨x, hxI⟩ := card_pos.mp (by omega : 0 < I.card)
      refine mem_filter.mpr ⟨mem_univ _, x, hxI, ?_⟩
      cases hx : x with
      | none => exact absurd (hx ▸ hxI) hnone_not_I
      | some v => simp [H, JoinK1]
    let W : Finset V := I.filterMap id (fun a b h => by cases a <;> cases b <;> simp_all)
    let S_W : Finset V := N_I.filterMap id (fun a b h => by cases a <;> cases b <;> simp_all)
    have hW_iff : ∀ v : V, v ∈ W ↔ (some v : Option V) ∈ I := fun v => by simp [W]
    have hSW_iff : ∀ v : V, v ∈ S_W ↔ (some v : Option V) ∈ N_I := fun v => by simp [S_W]
    have hW_card : W.card = I.card := by
      have himg : W.image some = I := by
        ext x; cases x with
        | none => simp [hnone_not_I]
        | some v => simp [hW_iff]
      rw [← himg, card_image_of_injective _ (fun _ _ h => Option.some.inj h)]
    have hSW_card_eq : S_W.card + 1 = N_I.card := by
      have himg : insert (none : Option V) (S_W.image some) = N_I := by
        ext x; cases x with
        | none => simp [hnone_in_NI]
        | some v => simp [hSW_iff]
      rw [← himg, card_insert_of_notMem (by simp), card_image_of_injective _ (fun _ _ h => Option.some.inj h)]
    have hDisj : Disjoint W S_W := by
      rw [Finset.disjoint_left]; intro v hvW hvSW
      obtain ⟨x, hxI, hxv⟩ := (mem_filter.mp ((hSW_iff v).mp hvSW)).2
      exact hI_indep x hxI (some v) ((hW_iff v).mp hvW) hxv
    have hNG_sub : ∀ w ∈ W, G.neighborFinset w ⊆ S_W := fun w hw u hu =>
      (hSW_iff u).mpr (mem_filter.mpr ⟨mem_univ _, some w, (hW_iff w).mp hw, (G.mem_neighborFinset w u).mp hu⟩)
    obtain ⟨b1, hb1W, hb1z⟩ : ∃ b1 ∈ W, b1 ≠ z := exists_mem_ne (by omega : 1 < W.card) z
    have hSW5 : S_W.card = 5 := by
      have h5 := hrest b1 hb1z; rw [← G.card_neighborFinset_eq_degree] at h5
      have hle := card_le_card (hNG_sub b1 hb1W); omega
    have hW_all_SW : ∀ w ∈ W, w ≠ z → ∀ s ∈ S_W, G.Adj w s := fun w hw hwz s hs => by
      have h5 := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at h5
      have heq : G.neighborFinset w = S_W := eq_of_subset_of_card_le (hNG_sub w hw) (by omega)
      exact (G.mem_neighborFinset w s).mp (heq ▸ hs)
    by_cases hzW : z ∈ W
    · -- `z ∈ W`: `N_G(z) ⊆ S_W` (size 4), all `w ∈ W \ {z}` have `N_G(w) = S_W`, `|W| ≥ 5`, `|T| ≤ 5`
      let T : Finset V := Finset.univ \ (W ∪ S_W)
      have hT_le5 : T.card ≤ 5 := by
        dsimp only [T]; rw [card_sdiff_of_subset (subset_univ _), card_univ, hn, card_union_of_disjoint hDisj]; omega
      have hT_notZ : ∀ x ∈ T, x ≠ z := fun x hx hxz => (mem_sdiff.mp hx).2 (mem_union_left _ (hxz ▸ hzW))
      have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := fun x hx w hw hxw =>
        (mem_sdiff.mp hx).2 (mem_union_right _ (hNG_sub w hw ((G.mem_neighborFinset w x).mpr hxw.symm)))
      have hpart3 : ∀ v : V, v ∈ W ∨ v ∈ S_W ∨ v ∈ T := fun v => by
        by_cases h1 : v ∈ W; exact Or.inl h1
        by_cases h2 : v ∈ S_W; exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_univ v, by simp [h1, h2]⟩))
      obtain ⟨s_z, hs_z_mem⟩ := card_pos.mp (by rw [G.card_neighborFinset_eq_degree, hdz4]; omega : 0 < (G.neighborFinset z).card)
      have hzs_z : G.Adj z s_z := (G.mem_neighborFinset z s_z).mp hs_z_mem
      have hs_z_SW : s_z ∈ S_W := hNG_sub z hzW hs_z_mem
      have hT_ge4 : ∀ x ∈ T, 4 ≤ (G.neighborFinset x ∩ S_W).card := by
        intro x hxT
        by_contra hlt
        have hle3 : (G.neighborFinset x ∩ S_W).card ≤ 3 := by omega
        have hdx := hrest x (hT_notZ x hxT); rw [← G.card_neighborFinset_eq_degree] at hdx
        have hNx_sub : G.neighborFinset x ⊆ (G.neighborFinset x ∩ S_W) ∪ (G.neighborFinset x ∩ T) := fun y hy => by
          have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hy
          rcases hpart3 y with hyW | hySW | hyT
          · exact absurd hxy (hT_no_W x hxT y hyW)
          · exact mem_union_left _ (mem_inter.mpr ⟨hy, hySW⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨hy, hyT⟩)
        have hdeg_split : 5 ≤ (G.neighborFinset x ∩ S_W).card + (G.neighborFinset x ∩ T).card := by
          have := (card_le_card hNx_sub).trans (card_union_le _ _); omega
        have hx_pos : 0 < (G.neighborFinset x ∩ S_W).card := by
          have hle4 : (G.neighborFinset x ∩ T).card ≤ 4 := by
            have hsub : G.neighborFinset x ∩ T ⊆ T.erase x := fun y hy =>
              mem_erase.mpr ⟨((G.mem_neighborFinset x y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
            have := card_le_card hsub; rw [card_erase_of_mem hxT] at this; omega
          omega
        by_cases hhit_z : ∃ s1 ∈ S_W, G.Adj x s1 ∧ G.Adj z s1
        · obtain ⟨s1, hs1SW, hxs1, hzs1⟩ := hhit_z
          let D : Finset V := insert x (insert s1 {b1})
          have hDcard : D.card ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))
          have hDconn : (G.induce (D : Set V)).Connected := by
            have h1 : (G.induce ((insert s1 {b1} : Finset V) : Set V)).Connected := by
              refine connected_insert_star G s1 {b1} fun u hu => ?_
              rw [mem_singleton.mp hu]; exact (hW_all_SW b1 hb1W hb1z s1 hs1SW).symm
            exact connected_insert_of_adj G (insert s1 {b1}) h1 x s1 (mem_insert_self s1 _) hxs1.symm
          let C3 : Finset V := insert x (G.neighborFinset x ∩ T)
          have hC3_sub : C3 ⊆ T := insert_subset hxT inter_subset_right
          have hC3_ge3 : 3 ≤ C3.card := by
            dsimp only [C3]
            rw [card_insert_of_notMem (fun h => G.irrefl ((G.mem_neighborFinset x x).mp (mem_inter.mp h).1))]
            omega
          have hDisj_WT : Disjoint W T := Disjoint.mono_right (sdiff_subset_sdiff (subset_refl _) subset_union_left) disjoint_sdiff_self_right
          have hDisj_SWT : Disjoint S_W T := Disjoint.mono_right (sdiff_subset_sdiff (subset_refl _) subset_union_right) disjoint_sdiff_self_right
          let R := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hRsub : R ⊆ Finset.univ \ (S_W ∪ (W ∪ C3)) := fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
            have hvno := (mem_filter.mp hv).2
            refine mem_sdiff.mpr ⟨mem_univ v, fun hm => ?_⟩
            rcases mem_union.mp hm with hvSW | hv23
            · exact hvno b1 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1))) (hW_all_SW b1 hb1W hb1z v hvSW)
            · rcases mem_union.mp hv23 with hvW | hv3
              · by_cases hvz : v = z
                · exact hvno s1 (mem_insert_of_mem (mem_insert_self s1 _)) (hvz ▸ hzs1.symm)
                · exact hvno s1 (mem_insert_of_mem (mem_insert_self s1 _)) (hW_all_SW v hvW hvz s1 hs1SW).symm
              · rcases mem_insert.mp hv3 with hvx | hv3'
                · exact hvnotD (hvx ▸ mem_insert_self x _)
                · exact hvno x (mem_insert_self x _) ((G.mem_neighborFinset x v).mp (mem_inter.mp hv3').1)
          have hCcard : 13 ≤ (S_W ∪ (W ∪ C3)).card := by
            rw [card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hDisj.symm, Disjoint.mono_right hC3_sub hDisj_SWT⟩),
              card_union_of_disjoint (Disjoint.mono_right hC3_sub hDisj_WT), hSW5]; omega
          have hRle2 : R.card ≤ 2 := by
            have h1 := card_le_card hRsub; rw [card_sdiff_of_subset (subset_univ _), card_univ, hn] at h1; omega
          exact cds_absurd_of_uncov G hConn 5 (by rw [hn]) hLs D ⟨x, mem_insert_self x _⟩ hDconn
            (by change D.card + R.card ≤ 5; omega)
        · push Not at hhit_z
          have hdisj_xz : Disjoint (G.neighborFinset x ∩ S_W) (G.neighborFinset z) := by
            rw [Finset.disjoint_left]; intro s hs1 hs2
            exact hhit_z s (mem_inter.mp hs1).2 ((G.mem_neighborFinset x s).mp (mem_inter.mp hs1).1) ((G.mem_neighborFinset z s).mp hs2)
          have hle1 : (G.neighborFinset x ∩ S_W).card ≤ 1 := by
            have hsub : (G.neighborFinset x ∩ S_W) ∪ G.neighborFinset z ⊆ S_W := union_subset inter_subset_right (hNG_sub z hzW)
            have hc := card_le_card hsub; rw [card_union_of_disjoint hdisj_xz, G.card_neighborFinset_eq_degree, hdz4, hSW5] at hc; omega
          obtain ⟨s1, hs1_mem⟩ := card_pos.mp hx_pos
          have hs1SW : s1 ∈ S_W := (mem_inter.mp hs1_mem).2
          have hxs1 : G.Adj x s1 := (G.mem_neighborFinset x s1).mp (mem_inter.mp hs1_mem).1
          let D : Finset V := insert x (insert s1 {b1})
          have hDcard : D.card ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))
          have hDconn : (G.induce (D : Set V)).Connected := by
            have h1 : (G.induce ((insert s1 {b1} : Finset V) : Set V)).Connected := by
              refine connected_insert_star G s1 {b1} fun u hu => ?_
              rw [mem_singleton.mp hu]; exact (hW_all_SW b1 hb1W hb1z s1 hs1SW).symm
            exact connected_insert_of_adj G (insert s1 {b1}) h1 x s1 (mem_insert_self s1 _) hxs1.symm
          let C3 : Finset V := insert x (G.neighborFinset x ∩ T)
          have hC3_sub : C3 ⊆ T := insert_subset hxT inter_subset_right
          have hC3_ge5 : 5 ≤ C3.card := by
            dsimp only [C3]
            rw [card_insert_of_notMem (fun h => G.irrefl ((G.mem_neighborFinset x x).mp (mem_inter.mp h).1))]
            omega
          have hDisj_WT : Disjoint W T := Disjoint.mono_right (sdiff_subset_sdiff (subset_refl _) subset_union_left) disjoint_sdiff_self_right
          have hDisj_SWT : Disjoint S_W T := Disjoint.mono_right (sdiff_subset_sdiff (subset_refl _) subset_union_right) disjoint_sdiff_self_right
          let R := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hRsub : R ⊆ Finset.univ \ (S_W ∪ (W.erase z ∪ C3)) := fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
            have hvno := (mem_filter.mp hv).2
            refine mem_sdiff.mpr ⟨mem_univ v, fun hm => ?_⟩
            rcases mem_union.mp hm with hvSW | hv23
            · exact hvno b1 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1))) (hW_all_SW b1 hb1W hb1z v hvSW)
            · rcases mem_union.mp hv23 with hvW | hv3
              · exact hvno s1 (mem_insert_of_mem (mem_insert_self s1 _))
                  (hW_all_SW v (mem_erase.mp hvW).2 (mem_erase.mp hvW).1 s1 hs1SW).symm
              · rcases mem_insert.mp hv3 with hvx | hv3'
                · exact hvnotD (hvx ▸ mem_insert_self x _)
                · exact hvno x (mem_insert_self x _) ((G.mem_neighborFinset x v).mp (mem_inter.mp hv3').1)
          have hCcard : 14 ≤ (S_W ∪ (W.erase z ∪ C3)).card := by
            rw [card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨Disjoint.mono_right (erase_subset _ _) hDisj.symm, Disjoint.mono_right hC3_sub hDisj_SWT⟩),
              card_union_of_disjoint (Disjoint.mono (erase_subset _ _) hC3_sub hDisj_WT),
              card_erase_of_mem hzW, hSW5]; omega
          have hRle1 : R.card ≤ 1 := by
            have h1 := card_le_card hRsub; rw [card_sdiff_of_subset (subset_univ _), card_univ, hn] at h1; omega
          exact cds_absurd_of_uncov G hConn 5 (by rw [hn]) hLs D ⟨x, mem_insert_self x _⟩ hDconn
            (by change D.card + R.card ≤ 5; omega)
      obtain ⟨s2, hs2_er⟩ := card_pos.mp (by rw [card_erase_of_mem hs_z_SW, hSW5]; omega : 0 < (S_W.erase s_z).card)
      have hs2ne : s2 ≠ s_z := (mem_erase.mp hs2_er).1
      have hs2SW : s2 ∈ S_W := (mem_erase.mp hs2_er).2
      let D : Finset V := insert b1 ({s_z, s2} : Finset V)
      have hDcard : D.card ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))
      have hDconn : (G.induce (D : Set V)).Connected := by
        refine connected_insert_star G b1 ({s_z, s2} : Finset V) fun s hs => ?_
        rcases mem_insert.mp hs with h1 | h2
        · rw [h1]; exact hW_all_SW b1 hb1W hb1z s_z hs_z_SW
        · rw [mem_singleton.mp h2]; exact hW_all_SW b1 hb1W hb1z s2 hs2SW
      let R := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
      have hR0 : R = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro v hv
        have hvno := (mem_filter.mp hv).2
        rcases hpart3 v with hvW | hvSW | hvT
        · by_cases hvz : v = z
          · exact hvno s_z (mem_insert_of_mem (mem_insert_self s_z _)) (hvz ▸ hzs_z.symm)
          · exact hvno s_z (mem_insert_of_mem (mem_insert_self s_z _)) (hW_all_SW v hvW hvz s_z hs_z_SW).symm
        · exact hvno b1 (mem_insert_self b1 _) (hW_all_SW b1 hb1W hb1z v hvSW)
        · have hcov : G.Adj s_z v ∨ G.Adj s2 v := by
            by_contra hnone; push Not at hnone
            have hsub : G.neighborFinset v ∩ S_W ⊆ (S_W.erase s_z).erase s2 := fun u hu =>
              mem_erase.mpr ⟨fun h => hnone.2 (h ▸ ((G.mem_neighborFinset v u).mp (mem_inter.mp hu).1).symm),
                mem_erase.mpr ⟨fun h => hnone.1 (h ▸ ((G.mem_neighborFinset v u).mp (mem_inter.mp hu).1).symm), (mem_inter.mp hu).2⟩⟩
            have hc := card_le_card hsub
            rw [card_erase_of_mem (mem_erase.mpr ⟨hs2ne, hs2SW⟩), card_erase_of_mem hs_z_SW, hSW5] at hc
            have := hT_ge4 v hvT; omega
          rcases hcov with ha | hb
          · exact hvno s_z (mem_insert_of_mem (mem_insert_self s_z _)) ha
          · exact hvno s2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self s2))) hb
      exact cds_absurd_of_uncov G hConn 5 (by rw [hn]) hLs D ⟨b1, mem_insert_self b1 _⟩ hDconn
        (by change D.card + R.card ≤ 5; rw [hR0, card_empty]; omega)
    · by_cases hzSW : z ∈ S_W
      · let I' : Finset ({v : V | v ≠ z} : Set V) :=
          Finset.univ.filter (fun v : ({v : V | v ≠ z} : Set V) => v.1 ∈ W)
        have hI'_card : I'.card = W.card := by
          have himg : I'.image Subtype.val = W := by
            ext x; simp only [I', mem_image, mem_filter, mem_univ, true_and]
            exact ⟨fun ⟨a, ha, hx⟩ => hx ▸ ha, fun hxW => ⟨⟨x, fun h => hzW (h ▸ hxW)⟩, hxW, rfl⟩⟩
          rw [← card_image_of_injective _ Subtype.val_injective, himg]
        have hI'_indep : ∀ x ∈ I', ∀ y ∈ I', ¬ (G.induce {v : V | v ≠ z}).Adj x y := fun x hx y hy hadj =>
          hI_indep (some x.1) ((hW_iff x.1).mp (mem_filter.mp hx).2) (some y.1) ((hW_iff y.1).mp (mem_filter.mp hy).2) hadj
        let N' : Finset ({v : V | v ≠ z} : Set V) :=
          Finset.univ.filter (fun u => ∃ x ∈ I', (G.induce {v : V | v ≠ z}).Adj x u)
        have hN'_sub : N'.image Subtype.val ⊆ S_W.erase z := fun u hu => by
          obtain ⟨y, hyN, rfl⟩ := mem_image.mp hu
          obtain ⟨x, hxI', hxy⟩ := (mem_filter.mp hyN).2
          exact mem_erase.mpr ⟨y.2, hNG_sub x.1 (mem_filter.mp hxI').2 ((G.mem_neighborFinset x.1 y.1).mpr hxy)⟩
        have hN'_le4 : N'.card ≤ 4 := by
          have hc := card_le_card hN'_sub
          rw [card_image_of_injective _ Subtype.val_injective, card_erase_of_mem hzSW, hSW5] at hc; exact hc
        have hN'_ne : N'.Nonempty := by
          have hdeg_b1 : 4 ≤ (G.induce {v : V | v ≠ z}).degree ⟨b1, hb1z⟩ := delZ_degree_ge G z hrest ⟨b1, hb1z⟩
          rw [← (G.induce {v : V | v ≠ z}).card_neighborFinset_eq_degree] at hdeg_b1
          obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < ((G.induce {v : V | v ≠ z}).neighborFinset ⟨b1, hb1z⟩).card)
          exact ⟨y, mem_filter.mpr ⟨mem_univ _, ⟨b1, hb1z⟩, mem_filter.mpr ⟨mem_univ _, hb1W⟩, ((G.induce {v : V | v ≠ z}).mem_neighborFinset _ _).mp hy⟩⟩
        exact not_exists_oneTough_indep_tight (G.induce {v : V | v ≠ z}) htough I' hI'_indep hN'_ne (Or.inl (by dsimp only [N'] at hN'_le4; omega))
      · by_cases hW5 : W.card = 5
        · exact delZ_oneTough_window_close_s5_15 G hConn z hn hrest hdz hLs W S_W hDisj hzW hzSW hW5 hSW5
            fun w hw => (erase_subset z _).trans (hNG_sub w hw)
        · let I' : Finset ({v : V | v ≠ z} : Set V) :=
            Finset.univ.filter (fun v : ({v : V | v ≠ z} : Set V) => v.1 ∈ W)
          have hI'_card : I'.card = W.card := by
            have himg : I'.image Subtype.val = W := by
              ext x; simp only [I', mem_image, mem_filter, mem_univ, true_and]
              exact ⟨fun ⟨a, ha, hx⟩ => hx ▸ ha, fun hxW => ⟨⟨x, fun h => hzW (h ▸ hxW)⟩, hxW, rfl⟩⟩
            rw [← card_image_of_injective _ Subtype.val_injective, himg]
          have hI'_indep : ∀ x ∈ I', ∀ y ∈ I', ¬ (G.induce {v : V | v ≠ z}).Adj x y := fun x hx y hy hadj =>
            hI_indep (some x.1) ((hW_iff x.1).mp (mem_filter.mp hx).2) (some y.1) ((hW_iff y.1).mp (mem_filter.mp hy).2) hadj
          let N' : Finset ({v : V | v ≠ z} : Set V) :=
            Finset.univ.filter (fun u => ∃ x ∈ I', (G.induce {v : V | v ≠ z}).Adj x u)
          have hN'_sub : N'.image Subtype.val ⊆ S_W := fun u hu => by
            obtain ⟨y, hyN, rfl⟩ := mem_image.mp hu
            obtain ⟨x, hxI', hxy⟩ := (mem_filter.mp hyN).2
            exact hNG_sub x.1 (mem_filter.mp hxI').2 ((G.mem_neighborFinset x.1 y.1).mpr hxy)
          have hN'_le5 : N'.card ≤ 5 := by
            have hc := card_le_card hN'_sub
            rw [card_image_of_injective _ Subtype.val_injective, hSW5] at hc; exact hc
          have hN'_ne : N'.Nonempty := by
            have hdeg_b1 : 4 ≤ (G.induce {v : V | v ≠ z}).degree ⟨b1, hb1z⟩ := delZ_degree_ge G z hrest ⟨b1, hb1z⟩
            rw [← (G.induce {v : V | v ≠ z}).card_neighborFinset_eq_degree] at hdeg_b1
            obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < ((G.induce {v : V | v ≠ z}).neighborFinset ⟨b1, hb1z⟩).card)
            exact ⟨y, mem_filter.mpr ⟨mem_univ _, ⟨b1, hb1z⟩, mem_filter.mpr ⟨mem_univ _, hb1W⟩, ((G.induce {v : V | v ≠ z}).mem_neighborFinset _ _).mp hy⟩⟩
          exact not_exists_oneTough_indep_tight (G.induce {v : V | v ≠ z}) htough I' hI'_indep hN'_ne (Or.inl (by dsimp only [N'] at hN'_le5; omega))
  · -- `d_z ≤ 3`: form `G*` on `V \ {z}` with `σ₃(G*) ≥ 14 = |V(G*)|`
    have hdz3 : G.degree z ≤ 3 := by omega
    let G' := G.induce {v : V | v ≠ z}
    have hcardV' : Fintype.card ({v : V | v ≠ z} : Set V) = 14 := by
      rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp),
        card_erase_of_mem (mem_univ z), card_univ, hn]
    haveI : Nonempty ({v : V | v ≠ z} : Set V) := Fintype.card_pos_iff.mp (by omega)
    have hminG' : ∀ v : ({v : V | v ≠ z} : Set V), 4 ≤ G'.degree v := delZ_degree_ge G z hrest
    have hdegG'_5 : ∀ v : ({v : V | v ≠ z} : Set V), ¬ G.Adj z v.1 → 5 ≤ G'.degree v := fun v hnz => by
      have hdv := hrest v.1 v.2; rw [← G.card_neighborFinset_eq_degree] at hdv
      rw [← G'.card_neighborFinset_eq_degree]
      have himg : (G'.neighborFinset v).image Subtype.val = G.neighborFinset v.1 := by
        ext x; simp only [mem_image, G'.mem_neighborFinset, G.mem_neighborFinset]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hx; exact ⟨⟨x, fun h => hnz (h ▸ hx.symm)⟩, hx, rfl⟩
      rw [← card_image_of_injective _ Subtype.val_injective, himg]; exact hdv
    have hclose_Gstar : ∀ (a b : V) (hza : G.Adj z a) (hzb : G.Adj z b)
        (Gstar : SimpleGraph ({v : V | v ≠ z} : Set V)) [DecidableRel Gstar.Adj]
        (hle : ∀ u v, G'.Adj u v → Gstar.Adj u v)
        (hGstar : ∀ u v, Gstar.Adj u v → G.Adj u.1 v.1 ∨ (u.1 = a ∧ v.1 = b) ∨ (u.1 = b ∧ v.1 = a))
        (hno2_deg4 : ∀ x y : ({v : V | v ≠ z} : Set V), x ≠ y → ¬ Gstar.Adj x y →
          5 ≤ Gstar.degree x ∨ 5 ≤ Gstar.degree y), False := by
      intro a b hza hzb Gstar _ hle hGstar hno2_deg4
      have htough_star : IsOneTough Gstar := isOneTough_addEdge G' Gstar htough hle
      have hmin_star : ∀ v : ({v : V | v ≠ z} : Set V), 4 ≤ Gstar.degree v := fun v =>
        (hminG' v).trans (by
          rw [← G'.card_neighborFinset_eq_degree, ← Gstar.card_neighborFinset_eq_degree]
          exact card_le_card fun x hx => (Gstar.mem_neighborFinset v x).mpr (hle v x ((G'.mem_neighborFinset v x).mp hx)))
      have hsigma3 : ∀ x y w : ({v : V | v ≠ z} : Set V), x ≠ y → x ≠ w → y ≠ w →
          ¬ Gstar.Adj x y → ¬ Gstar.Adj x w → ¬ Gstar.Adj y w →
          14 ≤ Gstar.degree x + Gstar.degree y + Gstar.degree w := fun x y w hxy hxw hyw nxy nxw nyw => by
        have hx4 := hmin_star x; have hy4 := hmin_star y; have hw4 := hmin_star w
        rcases hno2_deg4 x y hxy nxy with hx5 | hy5
        · rcases hno2_deg4 y w hyw nyw with hy5 | hw5 <;> omega
        · rcases hno2_deg4 x w hxw nxw with hx5 | hw5 <;> omega
      obtain ⟨ℓ, C₀, hmax⟩ := exists_max_cycleVec Gstar (exists_cycle_of_minDeg_ge2 Gstar (fun v => by have := hmin_star v; omega))
      have hℓ_le : ℓ ≤ 14 := by
        have hc := card_le_card (subset_univ C₀.verts); rw [C₀.card_verts, card_univ, hcardV'] at hc; exact hc
      have hℓ_lt : ℓ < Fintype.card ({v : V | v ≠ z} : Set V) := by
        rw [hcardV']; by_contra hge
        have hℓ_eq : ℓ = Fintype.card ({v : V | v ≠ z} : Set V) := by rw [hcardV']; omega
        exact hnotT (isTraceable_of_hamCycle_delZ_addEdge G hConn z a b hza hzb Gstar hGstar (hℓ_eq ▸ C₀))
      have hdom_all : ∀ C : CycleVec Gstar ℓ, ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ Gstar.Adj x y := fun C x hx y hy =>
        bmsv_theorem5 Gstar htough_star (fun p q r h1 h2 h3 h4 h5 h6 => (by omega : Fintype.card ({v : V | v ≠ z} : Set V) ≤ 14).trans (hsigma3 p q r h1 h2 h3 h4 h5 h6)) C hmax x y hx hy
      have hseed : ∃ (C : CycleVec Gstar ℓ) (v₀ : ({v : V | v ≠ z} : Set V)),
          v₀ ∉ C.verts ∧ 14 ≤ 3 * Gstar.degree v₀ := by
        by_cases hex5 : ∃ v₀ : ({v : V | v ≠ z} : Set V), v₀ ∉ C₀.verts ∧ 5 ≤ Gstar.degree v₀
        · obtain ⟨v₀, hv₀, hd5⟩ := hex5; exact ⟨C₀, v₀, hv₀, by omega⟩
        · exfalso
          push Not at hex5
          obtain ⟨c, hc⟩ : ∃ c : ({v : V | v ≠ z} : Set V), c ∉ C₀.verts := by
            by_contra hall; push Not at hall
            have hc := congrArg Finset.card (eq_univ_iff_forall.mpr hall)
            rw [C₀.card_verts, card_univ] at hc; omega
          have huniq : ∀ x : ({v : V | v ≠ z} : Set V), x ∉ C₀.verts → x = c := fun x hx => by
            by_contra hne
            rcases hno2_deg4 x c hne (hdom_all C₀ x hx c hc) with hx5 | hc5
            · exact absurd hx5 (by have := hex5 x hx; omega)
            · exact absurd hc5 (by have := hex5 c hc; omega)
          have hℓ13 : ℓ = 13 := by
            have hun : insert c C₀.verts = Finset.univ := eq_univ_iff_forall.mpr fun x => by
              by_cases hx : x ∈ C₀.verts; exact mem_insert_of_mem hx
              rw [huniq x hx]; exact mem_insert_self c _
            have := congrArg Finset.card hun
            rw [card_insert_of_notMem hc, C₀.card_verts, card_univ, hcardV'] at this; omega
          have hzc : G.Adj z c.1 := by
            by_contra hnz
            have h5 : 5 ≤ Gstar.degree c := (hdegG'_5 c hnz).trans (by
              rw [← G'.card_neighborFinset_eq_degree, ← Gstar.card_neighborFinset_eq_degree]
              exact card_le_card fun x hx => (Gstar.mem_neighborFinset c x).mpr (hle c x ((G'.mem_neighborFinset c x).mp hx)))
            have := hex5 c hc; omega
          have hcnbr : ∃ i : Fin ℓ, G.Adj c.1 (C₀.f i).1 := by
            have hd : 0 < G'.degree c := by have := hminG' c; omega
            rw [← G'.card_neighborFinset_eq_degree] at hd
            obtain ⟨y, hy⟩ := card_pos.mp hd
            have hcy : G'.Adj c y := (G'.mem_neighborFinset c y).mp hy
            have hyC : y ∈ C₀.verts := by
              by_contra hyn; exact G'.irrefl ((huniq y hyn) ▸ hcy)
            obtain ⟨i, hi⟩ := C₀.mem_verts.mp hyC
            exact ⟨i, hi ▸ hcy⟩
          exact hnotT (isTraceable_of_cycle_missing_one_delZ_addEdge G z a b hza hzb Gstar hGstar
            (by rw [hn, hℓ13]) C₀ c hc hzc hcnbr)
      obtain ⟨I, hI_indep, hI_card, hNI_card⟩ :=
        hoa_theorem1 Gstar htough_star hmax hdom_all hℓ_lt (by omega) hsigma3 hseed
      let N_I : Finset ({v : V | v ≠ z} : Set V) :=
        Finset.univ.filter (fun w => ∃ x ∈ I, Gstar.Adj x w)
      have hNI_le5 : N_I.card ≤ 5 := by dsimp only [N_I]; omega
      have hI_ge5 : 5 ≤ I.card := by omega
      obtain ⟨x₀, hx₀I⟩ := card_pos.mp (by omega : 0 < I.card)
      have hN_ne : N_I.Nonempty := by
        have hd : 0 < Gstar.degree x₀ := by have := hmin_star x₀; omega
        rw [← Gstar.card_neighborFinset_eq_degree] at hd
        obtain ⟨y, hy⟩ := card_pos.mp hd
        exact ⟨y, mem_filter.mpr ⟨mem_univ y, x₀, hx₀I, (Gstar.mem_neighborFinset x₀ y).mp hy⟩⟩
      by_cases hlt : N_I.card < I.card
      · exact not_exists_oneTough_indep_tight Gstar htough_star I hI_indep hN_ne (Or.inl hlt)
      · have hI5 : I.card = 5 := by omega
        have hNI5 : N_I.card = 5 := by omega
        let W : Finset V := I.image Subtype.val
        let S_W : Finset V := N_I.image Subtype.val
        have hW5 : W.card = 5 := (card_image_of_injective I Subtype.val_injective).trans hI5
        have hSW5 : S_W.card = 5 := (card_image_of_injective N_I Subtype.val_injective).trans hNI5
        have hDisj : Disjoint W S_W := by
          rw [Finset.disjoint_left]; intro v hvW hvSW
          obtain ⟨p, hpI, rfl⟩ := mem_image.mp hvW
          obtain ⟨q, hqN, hqp⟩ := mem_image.mp hvSW
          have hqe : q = p := Subtype.ext hqp; subst hqe
          obtain ⟨r, hrI, hrq⟩ := (mem_filter.mp hqN).2
          exact hI_indep r hrI q hpI hrq
        have hzW : z ∉ W := fun h => by obtain ⟨p, _, hpz⟩ := mem_image.mp h; exact p.2 hpz
        have hzSW : z ∉ S_W := fun h => by obtain ⟨p, _, hpz⟩ := mem_image.mp h; exact p.2 hpz
        have hNsub : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W := fun w hw u hu => by
          obtain ⟨p, hpI, rfl⟩ := mem_image.mp hw
          have huz : u ≠ z := (mem_erase.mp hu).1
          have hpu : G.Adj p.1 u := (G.mem_neighborFinset p.1 u).mp (mem_erase.mp hu).2
          exact mem_image.mpr ⟨⟨u, huz⟩, mem_filter.mpr ⟨mem_univ _, p, hpI, hle p ⟨u, huz⟩ hpu⟩, rfl⟩
        exact delZ_oneTough_window_close_s5_15 G hConn z hn hrest hdz hLs W S_W hDisj hzW hzSW hW5 hSW5 hNsub
    have hz_deg_pos : 0 < G.degree z := by
      haveI : Nonempty V := ⟨z⟩
      obtain ⟨y, hyne⟩ := exists_ne z
      obtain ⟨p⟩ := hConn z y
      cases p with
      | nil => exact absurd rfl hyne
      | @cons _ w _ hadj _ =>
        rw [← G.card_neighborFinset_eq_degree]
        exact card_pos.mpr ⟨w, (G.mem_neighborFinset z w).mpr hadj⟩
    obtain ⟨a0, ha0N⟩ := card_pos.mp (by rw [G.card_neighborFinset_eq_degree]; exact hz_deg_pos)
    have hza0 : G.Adj z a0 := (G.mem_neighborFinset z a0).mp ha0N
    by_cases hnonedge : ∃ a b : V, G.Adj z a ∧ G.Adj z b ∧ a ≠ b ∧ ¬ G.Adj a b
    · obtain ⟨a, b, hza, hzb, hab, hnab⟩ := hnonedge
      let Gstar : SimpleGraph ({v : V | v ≠ z} : Set V) := {
        Adj := fun u v => G'.Adj u v ∨ (u.1 = a ∧ v.1 = b) ∨ (u.1 = b ∧ v.1 = a)
        symm := ⟨fun _ _ h => by rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inl h1.symm; exact Or.inr (Or.inr ⟨h2, h1⟩); exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
        loopless := ⟨fun u h => by rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩; exact G'.irrefl h1; exact hab (h1.symm.trans h2); exact hab (h2.symm.trans h1)⟩
      }
      have hdeg_ab : ∀ v : ({v : V | v ≠ z} : Set V), v.1 = a ∨ v.1 = b → 5 ≤ Gstar.degree v := fun v hv => by
        rw [← Gstar.card_neighborFinset_eq_degree]
        have hother : ∃ w : ({v : V | v ≠ z} : Set V), w ∉ G'.neighborFinset v ∧ w ∈ Gstar.neighborFinset v := by
          rcases hv with rfl | rfl
          · refine ⟨⟨b, hzb.ne.symm⟩, fun h => hnab ((G'.mem_neighborFinset _ _).mp h), (Gstar.mem_neighborFinset _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
          · refine ⟨⟨a, hza.ne.symm⟩, fun h => hnab ((G'.mem_neighborFinset _ _).mp h).symm, (Gstar.mem_neighborFinset _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
        obtain ⟨w, hw_not, hw_in⟩ := hother
        have hsub : insert w (G'.neighborFinset v) ⊆ Gstar.neighborFinset v := insert_subset hw_in fun x hx =>
          (Gstar.mem_neighborFinset v x).mpr (Or.inl ((G'.mem_neighborFinset v x).mp hx))
        have hc := card_le_card hsub
        rw [card_insert_of_notMem hw_not, G'.card_neighborFinset_eq_degree] at hc
        have := hminG' v; omega
      exact hclose_Gstar a b hza hzb Gstar (fun _ _ h => Or.inl h) (fun _ _ h => h) fun x y hxy _ => by
        by_cases hxab : x.1 = a ∨ x.1 = b; exact Or.inl (hdeg_ab x hxab)
        by_cases hyab : y.1 = a ∨ y.1 = b; exact Or.inr (hdeg_ab y hyab)
        by_cases hzx : G.Adj z x.1
        · by_cases hzy : G.Adj z y.1
          · exfalso
            have hsub : ({a, b, x.1, y.1} : Finset V) ⊆ G.neighborFinset z := fun u hu => by
              simp only [mem_insert, mem_singleton] at hu
              rcases hu with hua | hub | hux | huy
              · rw [hua]; exact (G.mem_neighborFinset z a).mpr hza
              · rw [hub]; exact (G.mem_neighborFinset z b).mpr hzb
              · rw [hux]; exact (G.mem_neighborFinset z x.1).mpr hzx
              · rw [huy]; exact (G.mem_neighborFinset z y.1).mpr hzy
            have hcard4 : ({a, b, x.1, y.1} : Finset V).card = 4 := by
              have hxa : x.1 ≠ a := fun h => hxab (Or.inl h)
              have hxb : x.1 ≠ b := fun h => hxab (Or.inr h)
              have hya : y.1 ≠ a := fun h => hyab (Or.inl h)
              have hyb : y.1 ≠ b := fun h => hyab (Or.inr h)
              have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
              rw [card_insert_of_notMem (by simp [hab, hxa.symm, hya.symm]),
                  card_insert_of_notMem (by simp [hxb.symm, hyb.symm]),
                  card_insert_of_notMem (by simp [hxy']), card_singleton]
            have hc := card_le_card hsub; rw [hcard4, G.card_neighborFinset_eq_degree] at hc; omega
          · exact Or.inr ((hdegG'_5 y hzy).trans (by
              rw [← G'.card_neighborFinset_eq_degree, ← Gstar.card_neighborFinset_eq_degree]
              exact card_le_card fun u hu => (Gstar.mem_neighborFinset y u).mpr (Or.inl ((G'.mem_neighborFinset y u).mp hu))))
        · exact Or.inl ((hdegG'_5 x hzx).trans (by
            rw [← G'.card_neighborFinset_eq_degree, ← Gstar.card_neighborFinset_eq_degree]
            exact card_le_card fun u hu => (Gstar.mem_neighborFinset x u).mpr (Or.inl ((G'.mem_neighborFinset x u).mp hu))))
    · push Not at hnonedge
      exact hclose_Gstar a0 a0 hza0 hza0 G' (fun _ _ h => h) (fun _ _ h => Or.inl h) fun x y hxy nxy => by
        by_cases hzx : G.Adj z x.1
        · by_cases hzy : G.Adj z y.1
          · exact absurd (hnonedge x.1 y.1 hzx hzy (fun h => hxy (Subtype.ext h))) nxy
          · exact Or.inr (hdegG'_5 y hzy)
        · exact Or.inl (hdegG'_5 x hzx)

end WOWII190
