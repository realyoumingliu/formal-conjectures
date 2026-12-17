import WOWII190.DeadLeafPlus2

/-!
# `DeadLeafPlus2_Rooted.lean` — Root-Degree-Generalized `+2` Dead-Leaf Engine (0 sorry)

Generalizes `DeadLeafPlus2.deadLeaf_plus2_spanning_tree` and `deadLeaf_ls_ge_two_s_of_plus2_root`
from `s ≤ G.degree v₀` to arbitrary `d₀ ≥ s` (`d₀ ≤ G.degree v₀`), boosting the initial
potential lower bound from `(s - 3) * (s - 1)` to `(s - 3) * (d₀ - 1)`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Star tree rooted at `v₀` spanning `{v₀} ∪ N(v₀)` when `2 ≤ G.degree v₀`. -/
private lemma starSub_at_root (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V)
    (hd0_pos : 2 ≤ G.degree v₀) :
    ∃ T0 : Subgraph G, IsTree T0.coe ∧ v₀ ∈ T0.verts ∧
      (∀ w : V, G.Adj v₀ w → w ∈ T0.verts) ∧
      T0.degree v₀ = G.degree v₀ ∧
      T0.verts.toFinset.card = G.degree v₀ + 1 ∧
      (leafFinset T0).card = G.degree v₀ := by
  let Tbase : Subgraph G :=
    { verts := {v₀}, Adj := fun _ _ => False,
      adj_sub := fun h => False.elim h, edge_vert := fun h => False.elim h,
      symm := ⟨fun _ _ h => False.elim h⟩ }
  have hTbase : IsTree Tbase.coe := by
    haveI : Nonempty Tbase.verts := ⟨⟨v₀, rfl⟩⟩
    refine ⟨SimpleGraph.Connected.mk fun a b => ?_, fun _ p hp => ?_⟩
    · have ha : a = ⟨v₀, rfl⟩ := Subtype.ext a.2
      have hb : b = ⟨v₀, rfl⟩ := Subtype.ext b.2
      rw [ha, hb]
    · cases p with
      | nil => exact hp.ne_nil rfl
      | cons hadj _ => exact False.elim hadj
  let S0 := G.neighborFinset v₀
  have hS0_disj : ∀ w ∈ S0, w ∉ Tbase.verts := fun w hw hmem =>
    G.loopless.irrefl v₀ ((G.mem_neighborFinset v₀ w).mp hw |> fun h => hmem ▸ h)
  have hS0_adj : ∀ w ∈ S0, G.Adj v₀ w := fun w hw => (G.mem_neighborFinset v₀ w).mp hw
  let T0 := addStarSub Tbase v₀ rfl S0 hS0_adj
  have hT0 : IsTree T0.coe := isTree_addStarSub G Tbase hTbase v₀ rfl S0 hS0_disj hS0_adj
  have hdeg0_v0 : T0.degree v₀ = G.degree v₀ := by
    have hc := addStarSub_degree_center G Tbase v₀ rfl S0 hS0_disj hS0_adj
    have h0 : Tbase.degree v₀ = 0 := by
      change Fintype.card (Tbase.neighborSet v₀) = 0
      rw [Fintype.card_eq_zero_iff]; exact ⟨fun ⟨_, h⟩ => False.elim h⟩
    have hS0card : S0.card = G.degree v₀ := G.card_neighborFinset_eq_degree v₀
    have hc' : T0.degree v₀ = Tbase.degree v₀ + S0.card := by convert hc
    rw [hc', h0, hS0card, zero_add]
  have hV0 : T0.verts.toFinset.card = G.degree v₀ + 1 := by
    have hT0eq : T0.verts.toFinset = insert v₀ S0 := by ext u; simp [T0, addStarSub, Tbase]
    have hv0_not : v₀ ∉ S0 := fun h => G.loopless.irrefl v₀ ((G.mem_neighborFinset v₀ v₀).mp h)
    rw [hT0eq, Finset.card_insert_of_notMem hv0_not, G.card_neighborFinset_eq_degree]
  have hL0 : (leafFinset T0).card = G.degree v₀ := by
    have heq : leafFinset T0 = S0 := by
      ext v; simp only [leafFinset, Finset.mem_filter, Set.mem_toFinset]
      constructor
      · rintro ⟨hv | hv, hdeg_v⟩
        · have hv0' : v = v₀ := hv; rw [hv0'] at hdeg_v
          change T0.degree v₀ = 1 at hdeg_v; omega
        · exact hv
      · intro hv; exact ⟨Or.inr hv, addStarSub_degree_new G Tbase v₀ rfl S0 hS0_disj hS0_adj hv⟩
    rw [heq, G.card_neighborFinset_eq_degree]
  exact ⟨T0, hT0, Or.inl rfl, fun w h => Or.inr ((G.mem_neighborFinset v₀ w).mpr h), hdeg0_v0, hV0, hL0⟩

/-- **Tree-level `+2` Spanning Bonus Theorem (arbitrary root `v₀`, `deg(v₀) ≥ d₀ ≥ s ≥ 4`)**:
Generalizes `deadLeaf_plus2_spanning_tree` from `d₀ = s` to arbitrary `d₀ ≥ s`. -/
theorem deadLeaf_plus2_spanning_tree_deg (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    {s d₀ : ℕ} (hs : 4 ≤ s) (hsd : s ≤ d₀) (v₀ : V) (hd0 : d₀ ≤ G.degree v₀)
    (hmin_out : ∀ v : V, v ≠ v₀ → ¬ G.Adj v₀ v → s ≤ G.degree v)
    (hnotsp0 : G.degree v₀ + 1 < Fintype.card V) :
    ∃ Tfin : Subgraph G, Tfin.IsSpanning ∧ IsTree Tfin.coe ∧ 2 ≤ Tfin.degree v₀ ∧
      ((s : ℤ) - 3) * ((d₀ : ℤ) - 1) + 2 ≤
        (2 * (s : ℤ) - 5) * ((leafFinset Tfin).card : ℤ) - ((s : ℤ) - 3) * (Fintype.card V : ℤ) := by
  obtain ⟨T0, hT0, hv0_in0, hN0_in0, hdeg0_v0, hV0, hL0⟩ :=
    starSub_at_root G v₀ (by omega)
  have hT0_notsp : ¬ T0.IsSpanning := by
    intro hsp
    have heq : T0.verts.toFinset = Finset.univ := by ext u; simp [hsp u]
    have hVc : T0.verts.toFinset.card = Fintype.card V := by rw [heq, Finset.card_univ]
    omega
  have hPsi0 : ((s : ℤ) - 3) * ((d₀ : ℤ) - 1) ≤ deadLeafPsi s ∅ T0 := by
    unfold deadLeafPsi
    simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
    have hsZ : (4 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
    have hd0Z : (d₀ : ℤ) ≤ (G.degree v₀ : ℤ) := by exact_mod_cast hd0
    have hV0Z : (T0.verts.toFinset.card : ℤ) = (G.degree v₀ : ℤ) + 1 := by exact_mod_cast hV0
    have hL0Z : ((leafFinset T0).card : ℤ) = (G.degree v₀ : ℤ) := by exact_mod_cast hL0
    have hD0Z : (0 : ℤ) ≤ ((deadLeafFinset T0).card : ℤ) := Nat.cast_nonneg _
    nlinarith only [hsZ, hd0Z, hV0Z, hL0Z, hD0Z]
  have hmin_of_sub : ∀ T : Subgraph G, T0.verts ⊆ T.verts →
      ∀ v : V, v ∉ T.verts → s ≤ G.degree v := by
    intro T hsub v hvT
    exact hmin_out v (fun heq => hvT (hsub (heq ▸ hv0_in0))) (fun hadj => hvT (hsub (hN0_in0 v hadj)))
  have hrun : ∀ (k : ℕ) (T : Subgraph G), IsTree T.coe → T0.verts ⊆ T.verts →
      2 ≤ T.degree v₀ → 2 ≤ T.verts.toFinset.card → ¬ T.IsSpanning →
      Fintype.card V - T.verts.toFinset.card ≤ k →
      ∃ Tfin : Subgraph G, Tfin.IsSpanning ∧ IsTree Tfin.coe ∧ 2 ≤ Tfin.degree v₀ ∧
        deadLeafPsi s ∅ T + 2 ≤ deadLeafPsi s ∅ Tfin := by
    intro k
    induction k with
    | zero =>
      intro T _ _ _ _ hnotsp hk
      exfalso; apply hnotsp; intro w; by_contra hw
      have hss : T.verts.toFinset ⊂ Finset.univ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h =>
          hw (Set.mem_toFinset.mp (h ▸ Finset.mem_univ w))⟩
      have hlt : T.verts.toFinset.card < Fintype.card V := by simpa using Finset.card_lt_card hss
      omega
    | succ k ih =>
      intro T hT hsub hdegv0 hcard2 hnotsp hk
      obtain ⟨T', hT', hsub', hdeg_mono, hgt, hpsi⟩ :=
        deadLeaf_step_plus2 G hG hs T (hmin_of_sub T hsub) hT hcard2 hnotsp
      have hdegv0' : 2 ≤ T'.degree v₀ := le_trans hdegv0 (hdeg_mono v₀ (hsub hv0_in0))
      by_cases hsp' : T'.IsSpanning
      · rw [if_pos hsp'] at hpsi; exact ⟨T', hsp', hT', hdegv0', hpsi⟩
      · rw [if_neg hsp', add_zero] at hpsi
        obtain ⟨Tfin, hspfin, hTfin, hdegfin, hpsifin⟩ :=
          ih T' hT' (hsub.trans hsub') hdegv0' (by omega) hsp' (by omega)
        exact ⟨Tfin, hspfin, hTfin, hdegfin, by linarith⟩
  obtain ⟨Tfin, hspfin, hTfin, hdegfin, hpsifin⟩ :=
    hrun (Fintype.card V) T0 hT0 (Set.Subset.refl _) (by omega) (by omega) hT0_notsp (Nat.sub_le _ _)
  have hVfin : Tfin.verts.toFinset.card = Fintype.card V := by
    have : Tfin.verts.toFinset = Finset.univ := by ext u; simp [hspfin u]
    rw [this, Finset.card_univ]
  have hDfin : deadLeafFinset Tfin = leafFinset Tfin := by
    ext u; simp only [deadLeafFinset, Finset.mem_filter, and_iff_left_iff_imp]
    intro _ w _; exact hspfin w
  have htot : ((s : ℤ) - 3) * ((d₀ : ℤ) - 1) + 2 ≤ deadLeafPsi s ∅ Tfin := by linarith
  unfold deadLeafPsi at htot
  simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at htot
  rw [hDfin, hVfin] at htot
  refine ⟨Tfin, hspfin, hTfin, hdegfin, ?_⟩
  linarith

/-- **Root-Degree-Generalized `+2` Spanning Bonus Theorem (`deg(v₀) ≥ d₀ ≥ s ≥ 4`)**: -/
theorem deadLeaf_ls_ge_two_s_of_plus2_root_deg (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {s d₀ : ℕ} (hs : 4 ≤ s) (hsd : s ≤ d₀) (v₀ : V) (hd0 : d₀ ≤ G.degree v₀)
    (hmin_out : ∀ v : V, v ≠ v₀ → ¬ G.Adj v₀ v → s ≤ G.degree v)
    (hcard : (2 * (s : ℤ) - 5) * (2 * (s : ℤ) - 1) <
      ((s : ℤ) - 3) * ((Fintype.card V : ℤ) + (d₀ : ℤ) - 1) + 2) :
    (2 * s : ℝ) ≤ Ls G := by
  by_cases hbig : 2 * s ≤ G.degree v₀
  · obtain ⟨T0, hT0, _, _, _, _, hL0⟩ := starSub_at_root G v₀ (by omega)
    have hle : (2 * s : ℝ) ≤ ((leafFinset T0).card : ℝ) := by rw [hL0]; exact_mod_cast hbig
    exact hle.trans (ls_ge_leaves_of_subtree G hG T0 hT0)
  · have hnotsp0 : G.degree v₀ + 1 < Fintype.card V := by
      by_contra hle
      have hsZ : (4 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
      have hd0Z : (d₀ : ℤ) ≤ (G.degree v₀ : ℤ) := by exact_mod_cast hd0
      have hdeg_le : (G.degree v₀ : ℤ) ≤ 2 * (s : ℤ) - 1 := by omega
      have hV_le : (Fintype.card V : ℤ) ≤ (G.degree v₀ : ℤ) + 1 := by omega
      nlinarith
    obtain ⟨Tfin, _, hTfin, _, hbound⟩ :=
      deadLeaf_plus2_spanning_tree_deg G hG hs hsd v₀ hd0 hmin_out hnotsp0
    have hsZ : (4 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
    have hL_gt : 2 * (s : ℤ) - 1 < ((leafFinset Tfin).card : ℤ) := by
      nlinarith only [hsZ, hbound, hcard]
    have hL_ge : (2 * s : ℝ) ≤ ((leafFinset Tfin).card : ℝ) := by
      have : 2 * s ≤ (leafFinset Tfin).card := by omega
      exact_mod_cast this
    exact hL_ge.trans (ls_ge_leaves_of_subtree G hG Tfin hTfin)

/-! ### Immediate Corollaries -/

theorem deadLeaf_ls_ge_8_of_minDeg4_deg5_16 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hmin : ∀ v : V, 4 ≤ G.degree v)
    (hcard : 16 ≤ Fintype.card V) (hex : ∃ v₀ : V, 5 ≤ G.degree v₀) :
    (8 : ℝ) ≤ Ls G := by
  obtain ⟨v₀, hv₀⟩ := hex
  have h := deadLeaf_ls_ge_two_s_of_plus2_root_deg G hG (s := 4) (d₀ := 5)
    (by omega) (by omega) v₀ hv₀ (fun v _ _ => hmin v) (by norm_num; omega)
  norm_num at h; exact h

theorem deadLeaf_ls_ge_8_of_minDeg4_deg6_15 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hmin : ∀ v : V, 4 ≤ G.degree v)
    (hcard : 15 ≤ Fintype.card V) (hex : ∃ v₀ : V, 6 ≤ G.degree v₀) :
    (8 : ℝ) ≤ Ls G := by
  obtain ⟨v₀, hv₀⟩ := hex
  have h := deadLeaf_ls_ge_two_s_of_plus2_root_deg G hG (s := 4) (d₀ := 6)
    (by omega) (by omega) v₀ hv₀ (fun v _ _ => hmin v) (by norm_num; omega)
  norm_num at h; exact h

theorem deadLeaf_ls_ge_8_of_delZ_deg5_16 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (z v₀ : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hzv : G.Adj z v₀) (hd0 : 5 ≤ G.degree v₀) (hcard : 16 ≤ Fintype.card V) :
    (8 : ℝ) ≤ Ls G := by
  have h := deadLeaf_ls_ge_two_s_of_plus2_root_deg G hG (s := 4) (d₀ := 5)
    (by omega) (by omega) v₀ hd0 (fun v _ hnot => hrest v (fun heq => hnot (heq ▸ hzv.symm)))
    (by norm_num; omega)
  norm_num at h; exact h

theorem deadLeaf_ls_ge_10_of_delZ_deg6_17 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (z v₀ : V) (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hzv : G.Adj z v₀) (hd0 : 6 ≤ G.degree v₀) (hcard : 17 ≤ Fintype.card V) :
    (10 : ℝ) ≤ Ls G := by
  have h := deadLeaf_ls_ge_two_s_of_plus2_root_deg G hG (s := 5) (d₀ := 6)
    (by omega) (by omega) v₀ hd0 (fun v _ hnot => hrest v (fun heq => hnot (heq ▸ hzv.symm)))
    (by norm_num; omega)
  norm_num at h; exact h

theorem deadLeaf_ls_ge_12_of_delZ_deg7_20 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (z v₀ : V) (hrest : ∀ v : V, v ≠ z → 6 ≤ G.degree v)
    (hzv : G.Adj z v₀) (hd0 : 7 ≤ G.degree v₀) (hcard : 20 ≤ Fintype.card V) :
    (12 : ℝ) ≤ Ls G := by
  have h := deadLeaf_ls_ge_two_s_of_plus2_root_deg G hG (s := 6) (d₀ := 7)
    (by omega) (by omega) v₀ hd0 (fun v _ hnot => hrest v (fun heq => hnot (heq ▸ hzv.symm)))
    (by norm_num; omega)
  norm_num at h; exact h

theorem deadLeaf_ls_ge_14_of_delZ_deg8_22 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (z v₀ : V) (hrest : ∀ v : V, v ≠ z → 7 ≤ G.degree v)
    (hzv : G.Adj z v₀) (hd0 : 8 ≤ G.degree v₀) (hcard : 22 ≤ Fintype.card V) :
    (14 : ℝ) ≤ Ls G := by
  have h := deadLeaf_ls_ge_two_s_of_plus2_root_deg G hG (s := 7) (d₀ := 8)
    (by omega) (by omega) v₀ hd0 (fun v _ hnot => hrest v (fun heq => hnot (heq ▸ hzv.symm)))
    (by norm_num; omega)
  norm_num at h; exact h

theorem deadLeaf_ls_ge_16_of_delZ_deg9_25 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (z v₀ : V) (hrest : ∀ v : V, v ≠ z → 8 ≤ G.degree v)
    (hzv : G.Adj z v₀) (hd0 : 9 ≤ G.degree v₀) (hcard : 25 ≤ Fintype.card V) :
    (16 : ℝ) ≤ Ls G := by
  have h := deadLeaf_ls_ge_two_s_of_plus2_root_deg G hG (s := 8) (d₀ := 9)
    (by omega) (by omega) v₀ hd0 (fun v _ hnot => hrest v (fun heq => hnot (heq ▸ hzv.symm)))
    (by norm_num; omega)
  norm_num at h; exact h

end WOWII190
