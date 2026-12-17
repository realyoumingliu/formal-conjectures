import WOWII190.DeadLeafPlus2

/-!
# `DeadLeafPlus2_DoubleStar.lean` — Double-Star `+2` Dead-Leaf Engine (0 sorry)

Proves `deadLeaf_ls_ge_8_of_minDeg4_triangleFreeEdge_16`:
if `G` is connected on `n ≥ 16` vertices with `δ(G) ≥ 4` and has a triangle-free edge `xy`
(i.e. `Disjoint (G.neighborFinset x) (G.neighborFinset y)`), then `8 ≤ Ls G`.

Strategy:
1. Build the double-star tree `T0` on `{x, y} ∪ N(x) ∪ N(y)` via two `addStarSub` calls:
   first attach `N(x)` (which contains `y`) to `x`, then attach `(N(y)).erase x` to `y`.
2. Since `N(x)` and `N(y)` are disjoint and `G` is loopless, `(N(y)).erase x` is disjoint from
   `{x} ∪ N(x)`, giving `|V(T0)| = deg x + deg y` and `|L(T0)| = deg x + deg y - 2`,
   hence `deadLeafPsi 4 ∅ T0 ≥ deg x + deg y - 4 ≥ 4`.
3. If `T0` is spanning, `|L(T0)| = |V| - 2 ≥ 14 ≥ 8`.
4. Otherwise, run `DeadLeafPlus2.deadLeaf_step_plus2` (`s = 4`) to reach a spanning tree `Tfin`
   with `6 ≤ deadLeafPsi 4 ∅ Tfin = 3 * |L(Tfin)| - |V|`, so `22 ≤ 3 * |L(Tfin)|` and `8 ≤ |L(Tfin)|`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Double-star tree centered on a triangle-free edge `x ~ y` with `4 ≤ deg x, 4 ≤ deg y`,
spanning `{x, y} ∪ N(x) ∪ N(y)` with `deg x + deg y` vertices and `deg x + deg y - 2` leaves. -/
private lemma doubleStarSub_at_edge (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (hxy : G.Adj x y)
    (hdisj : Disjoint (G.neighborFinset x) (G.neighborFinset y))
    (hdx : 4 ≤ G.degree x) (hdy : 4 ≤ G.degree y) :
    ∃ T0 : Subgraph G, IsTree T0.coe ∧
      T0.verts.toFinset.card = G.degree x + G.degree y ∧
      (leafFinset T0).card = G.degree x + G.degree y - 2 := by
  let Tbase : Subgraph G :=
    { verts := {x}, Adj := fun _ _ => False,
      adj_sub := fun h => False.elim h, edge_vert := fun h => False.elim h,
      symm := ⟨fun _ _ h => False.elim h⟩ }
  have hTbase : IsTree Tbase.coe := by
    haveI : Nonempty Tbase.verts := ⟨⟨x, rfl⟩⟩
    refine ⟨SimpleGraph.Connected.mk fun a b => ?_, fun _ p hp => ?_⟩
    · have ha : a = ⟨x, rfl⟩ := Subtype.ext a.2
      have hb : b = ⟨x, rfl⟩ := Subtype.ext b.2
      rw [ha, hb]
    · cases p with
      | nil => exact hp.ne_nil rfl
      | cons hadj _ => exact False.elim hadj
  let Sx := G.neighborFinset x
  have hSx_disj : ∀ w ∈ Sx, w ∉ Tbase.verts := fun w hw hmem =>
    G.loopless.irrefl x ((G.mem_neighborFinset x w).mp hw |> fun h => hmem ▸ h)
  have hSx_adj : ∀ w ∈ Sx, G.Adj x w := fun w hw => (G.mem_neighborFinset x w).mp hw
  let T1 := addStarSub Tbase x rfl Sx hSx_adj
  have hT1 : IsTree T1.coe := isTree_addStarSub G Tbase hTbase x rfl Sx hSx_disj hSx_adj
  have hy_mem_Nx : y ∈ Sx := (G.mem_neighborFinset x y).mpr hxy
  have hx_in1 : x ∈ T1.verts := Or.inl rfl
  have hy_in1 : y ∈ T1.verts := Or.inr hy_mem_Nx
  have hdeg1_x : T1.degree x = G.degree x := by
    have hc := addStarSub_degree_center G Tbase x rfl Sx hSx_disj hSx_adj
    have h0 : Tbase.degree x = 0 := by
      change Fintype.card (Tbase.neighborSet x) = 0
      rw [Fintype.card_eq_zero_iff]; exact ⟨fun ⟨_, h⟩ => False.elim h⟩
    have hSxcard : Sx.card = G.degree x := G.card_neighborFinset_eq_degree x
    have hc' : T1.degree x = Tbase.degree x + Sx.card := by convert hc
    rw [hc', h0, hSxcard, zero_add]
  have hV1 : T1.verts.toFinset.card = G.degree x + 1 := by
    have hT1eq : T1.verts.toFinset = insert x Sx := by ext u; simp [T1, addStarSub, Tbase]
    have hx_not : x ∉ Sx := fun h => G.loopless.irrefl x ((G.mem_neighborFinset x x).mp h)
    rw [hT1eq, Finset.card_insert_of_notMem hx_not, G.card_neighborFinset_eq_degree]
  let Sy := (G.neighborFinset y).erase x
  have hx_mem_Ny : x ∈ G.neighborFinset y := (G.mem_neighborFinset y x).mpr hxy.symm
  have hSy_disj : ∀ w ∈ Sy, w ∉ T1.verts := by
    intro w hw hwT1
    rw [Finset.mem_erase] at hw
    rcases hwT1 with hw0 | hwSx
    · exact hw.1 hw0
    · exact Finset.disjoint_left.mp hdisj hwSx hw.2
  have hSy_adj : ∀ w ∈ Sy, G.Adj y w := fun w hw =>
    (G.mem_neighborFinset y w).mp (Finset.mem_erase.mp hw).2
  let T0 := addStarSub T1 y hy_in1 Sy hSy_adj
  have hT0 : IsTree T0.coe := isTree_addStarSub G T1 hT1 y hy_in1 Sy hSy_disj hSy_adj
  have hSy_card : Sy.card = G.degree y - 1 := by
    rw [Finset.card_erase_of_mem hx_mem_Ny, G.card_neighborFinset_eq_degree]
  have hV0 : T0.verts.toFinset.card = G.degree x + G.degree y := by
    have hcard_add := card_verts_addStarSub G T1 y hy_in1 Sy hSy_disj hSy_adj
    change T0.verts.toFinset.card = T1.verts.toFinset.card + Sy.card at hcard_add
    rw [hcard_add, hV1, hSy_card]
    omega
  have hxy_ne : x ≠ y := fun h => G.loopless.irrefl x (h ▸ hxy)
  have hdeg0_x : T0.degree x = G.degree x := by
    have ho := addStarSub_degree_other G T1 y hy_in1 Sy hSy_disj hSy_adj hx_in1 hxy_ne
    change T0.degree x = T1.degree x at ho
    rw [ho, hdeg1_x]
  have hdeg0_y : T0.degree y = G.degree y := by
    have hc := addStarSub_degree_center G T1 y hy_in1 Sy hSy_disj hSy_adj
    have h1y : T1.degree y = 1 := addStarSub_degree_new G Tbase x rfl Sx hSx_disj hSx_adj hy_mem_Nx
    change T0.degree y = T1.degree y + Sy.card at hc
    rw [hc, h1y, hSy_card]
    omega
  have hL0_eq : leafFinset T0 = Sx.erase y ∪ Sy := by
    ext v
    simp only [leafFinset, Finset.mem_filter, Set.mem_toFinset, Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro ⟨hvT0, hdeg_v⟩
      change T0.degree v = 1 at hdeg_v
      rcases hvT0 with (hvbase | hvSx) | hvSy
      · have hvx : v = x := hvbase
        subst hvx; omega
      · by_cases hvy : v = y
        · subst hvy; omega
        · exact Or.inl ⟨hvy, hvSx⟩
      · exact Or.inr hvSy
    · rintro (⟨hvy, hvSx⟩ | hvSy)
      · refine ⟨Or.inl (Or.inr hvSx), ?_⟩
        have hv1 : v ∈ T1.verts := Or.inr hvSx
        have ho := addStarSub_degree_other G T1 y hy_in1 Sy hSy_disj hSy_adj hv1 hvy
        have h1v : T1.degree v = 1 := addStarSub_degree_new G Tbase x rfl Sx hSx_disj hSx_adj hvSx
        change T0.degree v = 1
        rw [show T0.degree v = T1.degree v from ho, h1v]
      · exact ⟨Or.inr hvSy, addStarSub_degree_new G T1 y hy_in1 Sy hSy_disj hSy_adj hvSy⟩
  have hL0_disj : Disjoint (Sx.erase y) Sy := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hv1).2 (Finset.mem_erase.mp hv2).2
  have hL0 : (leafFinset T0).card = G.degree x + G.degree y - 2 := by
    rw [hL0_eq, Finset.card_union_of_disjoint hL0_disj,
      Finset.card_erase_of_mem hy_mem_Nx, hSy_card, G.card_neighborFinset_eq_degree]
    omega
  exact ⟨T0, hT0, hV0, hL0⟩

/-- **Double-Star `+2` Dead-Leaf Theorem**:
For a connected graph `G` with `δ(G) ≥ 4`, `|V| ≥ 16`, and at least one triangle-free edge
(`Disjoint (N x) (N y)`), we have `8 ≤ Ls G`. -/
theorem deadLeaf_ls_ge_8_of_minDeg4_triangleFreeEdge_16 [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hmin : ∀ v : V, 4 ≤ G.degree v) (hcard : 16 ≤ Fintype.card V)
    (hx : ∃ x y : V, G.Adj x y ∧ Disjoint (G.neighborFinset x) (G.neighborFinset y)) :
    (8 : ℝ) ≤ Ls G := by
  obtain ⟨x, y, hxy, hdisj⟩ := hx
  have hdx : 4 ≤ G.degree x := hmin x
  have hdy : 4 ≤ G.degree y := hmin y
  obtain ⟨T0, hT0, hV0, hL0⟩ := doubleStarSub_at_edge G x y hxy hdisj hdx hdy
  by_cases hsp0 : T0.IsSpanning
  · have hVeq : T0.verts.toFinset.card = Fintype.card V := by
      have : T0.verts.toFinset = Finset.univ := by ext u; simp [hsp0 u]
      rw [this, Finset.card_univ]
    have hL8 : 8 ≤ (leafFinset T0).card := by omega
    have hle : (8 : ℝ) ≤ ((leafFinset T0).card : ℝ) := by exact_mod_cast hL8
    exact hle.trans (ls_ge_leaves_of_subtree G hG T0 hT0)
  · have hPsi0 : (4 : ℤ) ≤ deadLeafPsi 4 ∅ T0 := by
      unfold deadLeafPsi
      simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
      have hV0Z : (T0.verts.toFinset.card : ℤ) = (G.degree x : ℤ) + (G.degree y : ℤ) := by
        exact_mod_cast hV0
      have hL0_add : (leafFinset T0).card + 2 = G.degree x + G.degree y := by omega
      have hL0Z : ((leafFinset T0).card : ℤ) + 2 = (G.degree x : ℤ) + (G.degree y : ℤ) := by
        exact_mod_cast hL0_add
      have hdxZ : (4 : ℤ) ≤ (G.degree x : ℤ) := by exact_mod_cast hdx
      have hdyZ : (4 : ℤ) ≤ (G.degree y : ℤ) := by exact_mod_cast hdy
      have hD0Z : (0 : ℤ) ≤ ((deadLeafFinset T0).card : ℤ) := Nat.cast_nonneg _
      have h4 : ((4 : ℕ) : ℤ) = 4 := rfl
      rw [h4]; linarith
    have hrun : ∀ (k : ℕ) (T : Subgraph G), IsTree T.coe →
        2 ≤ T.verts.toFinset.card → ¬ T.IsSpanning →
        Fintype.card V - T.verts.toFinset.card ≤ k →
        ∃ Tfin : Subgraph G, Tfin.IsSpanning ∧ IsTree Tfin.coe ∧
          deadLeafPsi 4 ∅ T + 2 ≤ deadLeafPsi 4 ∅ Tfin := by
      intro k
      induction k with
      | zero =>
        intro T _ _ hnotsp hk
        exfalso; apply hnotsp; intro w; by_contra hw
        have hss : T.verts.toFinset ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h =>
            hw (Set.mem_toFinset.mp (h ▸ Finset.mem_univ w))⟩
        have hlt : T.verts.toFinset.card < Fintype.card V := by simpa using Finset.card_lt_card hss
        omega
      | succ k ih =>
        intro T hT hcard2 hnotsp hk
        obtain ⟨T', hT', _, _, hgt, hpsi⟩ :=
          deadLeaf_step_plus2 G hG (by omega : 4 ≤ 4) T (fun v _ => hmin v) hT hcard2 hnotsp
        by_cases hsp' : T'.IsSpanning
        · rw [if_pos hsp'] at hpsi; exact ⟨T', hsp', hT', hpsi⟩
        · rw [if_neg hsp', add_zero] at hpsi
          obtain ⟨Tfin, hspfin, hTfin, hpsifin⟩ := ih T' hT' (by omega) hsp' (by omega)
          exact ⟨Tfin, hspfin, hTfin, by linarith⟩
    obtain ⟨Tfin, hspfin, hTfin, hpsifin⟩ :=
      hrun (Fintype.card V) T0 hT0 (by omega) hsp0 (Nat.sub_le _ _)
    have hVfin : Tfin.verts.toFinset.card = Fintype.card V := by
      have : Tfin.verts.toFinset = Finset.univ := by ext u; simp [hspfin u]
      rw [this, Finset.card_univ]
    have hDfin : deadLeafFinset Tfin = leafFinset Tfin := by
      ext u; simp only [deadLeafFinset, Finset.mem_filter, and_iff_left_iff_imp]
      intro _ w _; exact hspfin w
    have htot : (6 : ℤ) ≤ deadLeafPsi 4 ∅ Tfin := by linarith
    unfold deadLeafPsi at htot
    simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at htot
    rw [hDfin, hVfin] at htot
    norm_num at htot
    have hN : (16 : ℤ) ≤ (Fintype.card V : ℤ) := by exact_mod_cast hcard
    have hL8 : 8 ≤ (leafFinset Tfin).card := by
      have hL3 : (22 : ℤ) ≤ 3 * ((leafFinset Tfin).card : ℤ) := by linarith
      have hL3' : 22 ≤ 3 * (leafFinset Tfin).card := by exact_mod_cast hL3
      omega
    have hle : (8 : ℝ) ≤ ((leafFinset Tfin).card : ℝ) := by exact_mod_cast hL8
    exact hle.trans (ls_ge_leaves_of_subtree G hG Tfin hTfin)

end WOWII190
