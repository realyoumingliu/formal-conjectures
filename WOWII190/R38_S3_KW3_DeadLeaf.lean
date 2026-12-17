import WOWII190.KleitmanWest3
import WOWII190.TreeExt

/-!
# `R38_S3_KW3_DeadLeaf.lean` — dead-leaf-refined rooted Kleitman–West bound

0 `sorry`, 0 custom axioms, NO `native_decide`.

`kw3_leaf_bound_root_deadleaf`: like `kw3_leaf_bound_root`, but the root `v₀` has a
guaranteed **dead-leaf** neighbour `z` (`G.Adj v₀ z`, `G.degree z = 1`). This raises the
potential by one: `Fintype.card V + (2*d + 2) ≤ 4 * L` in the non-spanning branch
(the generic theorem only gives `2*d + 1`).
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem kw3_leaf_bound_root_deadleaf (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (v₀ : V) {d : ℕ} (hd : 3 ≤ d) (hd0 : d ≤ G.degree v₀)
    (z : V) (hzv₀ : G.Adj v₀ z) (hz1 : G.degree z = 1)
    (hmin_out : ∀ v : V, v ≠ v₀ → ¬ G.Adj v₀ v → 3 ≤ G.degree v) :
    ∃ L : ℕ, (L : ℝ) ≤ Ls G ∧
      (Fintype.card V + (2 * d + 2) ≤ 4 * L ∨ (Fintype.card V ≤ G.degree v₀ + 1 ∧ G.degree v₀ ≤ L)) := by
  let Tbase : Subgraph G :=
    { verts := {v₀}, Adj := fun _ _ => False, adj_sub := False.elim, edge_vert := False.elim,
      symm := ⟨fun _ _ => False.elim⟩ }
  have hTbase : IsTree Tbase.coe := by
    haveI : Nonempty Tbase.verts := ⟨⟨v₀, rfl⟩⟩
    refine ⟨SimpleGraph.Connected.mk fun a b => ?_, fun _ p hp => ?_⟩
    · have ha : a = ⟨v₀, rfl⟩ := Subtype.ext a.2; have hb : b = ⟨v₀, rfl⟩ := Subtype.ext b.2; rw [ha, hb]
    · cases p with | nil => exact hp.ne_nil rfl | cons hadj _ => exact False.elim hadj
  set S := G.neighborFinset v₀
  have hS_disj : ∀ w ∈ S, w ∉ Tbase.verts := fun w hw hm =>
    G.loopless.irrefl v₀ ((G.mem_neighborFinset v₀ w).mp hw |> fun h => hm ▸ h)
  have hS_adj : ∀ w ∈ S, G.Adj v₀ w := fun w hw => (G.mem_neighborFinset v₀ w).mp hw
  set T0 := addStarSub Tbase v₀ rfl S hS_adj
  have hT0 : IsTree T0.coe := isTree_addStarSub G Tbase hTbase v₀ rfl S hS_disj hS_adj
  have hV0 : T0.verts.toFinset.card = G.degree v₀ + 1 := by
    have h1 := card_verts_addStarSub G Tbase v₀ rfl S hS_disj hS_adj
    have htb : (@Set.toFinset V Tbase.verts _).card = 1 := by
      have heq : @Set.toFinset V Tbase.verts _ = {v₀} := by ext x; simp [Tbase]
      rw [heq, card_singleton]
    have hSc : S.card = G.degree v₀ := G.card_neighborFinset_eq_degree v₀
    have h1' : T0.verts.toFinset.card = (@Set.toFinset V Tbase.verts _).card + S.card := by convert h1
    omega
  have hL0 : (leafFinset T0).card = G.degree v₀ := by
    have heq : leafFinset T0 = S := by
      ext v; simp only [leafFinset, mem_filter, Set.mem_toFinset]
      constructor
      · rintro ⟨hv | hv, hdeg⟩
        · have hv0 : v = v₀ := hv; rw [hv0] at hdeg
          have hc := addStarSub_degree_center G Tbase v₀ rfl S hS_disj hS_adj
          have h0 : Tbase.degree v₀ = 0 := by
            change Fintype.card (Tbase.neighborSet v₀) = 0
            rw [Fintype.card_eq_zero_iff]; exact ⟨fun x => False.elim x.2⟩
          have hSc : S.card = G.degree v₀ := G.card_neighborFinset_eq_degree v₀
          have hc' : T0.degree v₀ = Tbase.degree v₀ + S.card := by convert hc
          change T0.degree v₀ = 1 at hdeg; omega
        · exact hv
      · intro hv; exact ⟨Or.inr hv, addStarSub_degree_new G Tbase v₀ rfl S hS_disj hS_adj hv⟩
    rw [heq, G.card_neighborFinset_eq_degree]
  by_cases hsp0 : T0.IsSpanning
  · have hn_le : Fintype.card V ≤ G.degree v₀ + 1 := by
      have : T0.verts.toFinset = Finset.univ := by ext v; simp [hsp0 v]
      have hc := congrArg Finset.card this; rw [card_univ] at hc; omega
    exact ⟨(leafFinset T0).card, ls_ge_leaves_of_subtree G hG T0 hT0, Or.inr ⟨hn_le, by omega⟩⟩
  · have hzS : z ∈ S := (G.mem_neighborFinset v₀ z).mpr hzv₀
    have hz_dead : z ∈ deadLeafFinset T0 := by
      rw [deadLeafFinset, mem_filter]
      refine ⟨?_, fun w hzw => ?_⟩
      · rw [leafFinset, mem_filter, Set.mem_toFinset]
        exact ⟨Or.inr hzS, addStarSub_degree_new G Tbase v₀ rfl S hS_disj hS_adj hzS⟩
      · have hwv0 : w = v₀ := by
          rw [← G.card_neighborFinset_eq_degree] at hz1
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hz1
          have h1 : w ∈ ({a} : Finset V) := ha ▸ (G.mem_neighborFinset z w).mpr hzw
          have h2 : v₀ ∈ ({a} : Finset V) := ha ▸ (G.mem_neighborFinset z v₀).mpr hzv₀.symm
          rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]
        rw [hwv0]; exact Or.inl rfl
    have hPsi0 : 2 * (d : ℤ) ≤ kwPsi G T0 := by
      unfold kwPsi
      have hD0 : 1 ≤ (deadLeafFinset T0).card := Finset.card_pos.mpr ⟨z, hz_dead⟩
      omega
    have hrun : ∀ k : ℕ, ∀ T : Subgraph G, IsTree T.coe → T0.verts ⊆ T.verts →
        Fintype.card V - T.verts.toFinset.card ≤ k → ¬ T.IsSpanning →
        2 * (d : ℤ) ≤ kwPsi G T →
        ∃ Tfin : Subgraph G, Tfin.IsSpanning ∧ IsTree Tfin.coe ∧ 2 * (d : ℤ) + 2 ≤ kwPsi G Tfin := by
      intro k; induction k with
      | zero =>
        intro T _ _ hk hnotsp _
        exfalso; apply hnotsp; intro v
        have heq : T.verts.toFinset = Finset.univ :=
          Finset.eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ]; omega)
        exact Set.mem_toFinset.mp (heq ▸ mem_univ v)
      | succ k ih =>
        intro T hT hsub hk hnotsp hPsi
        have hminT : ∀ v : V, v ∉ T.verts → 3 ≤ G.degree v := fun v hv =>
          hmin_out v (fun h => hv (hsub (Or.inl h)))
            (fun h => hv (hsub (Or.inr ((G.mem_neighborFinset v₀ v).mpr h))))
        have hcard2 : 2 ≤ T.verts.toFinset.card := by
          have := card_le_card (show T0.verts.toFinset ⊆ T.verts.toFinset from
            fun u hu => Set.mem_toFinset.mpr (hsub (Set.mem_toFinset.mp hu)))
          omega
        obtain ⟨T', hT', hsub', hlt, hstep⟩ := kw3_step G hG T hminT hT hcard2 hnotsp
        by_cases hsp' : T'.IsSpanning
        · rw [if_pos hsp'] at hstep; exact ⟨T', hsp', hT', by omega⟩
        · rw [if_neg hsp', add_zero] at hstep
          exact ih T' hT' (hsub.trans hsub') (by omega) hsp' (by omega)
    obtain ⟨Tfin, hspfin, hTfin, hPsifin⟩ := hrun (Fintype.card V) T0 hT0 (Set.Subset.refl _) (Nat.sub_le _ _) hsp0 hPsi0
    have hVfin : Tfin.verts.toFinset.card = Fintype.card V := by
      have : Tfin.verts.toFinset = Finset.univ := by ext v; simp [hspfin v]
      rw [this, card_univ]
    have hDfin : deadLeafFinset Tfin = leafFinset Tfin := by
      ext u; simp only [deadLeafFinset, mem_filter, and_iff_left_iff_imp]; intro _ w _; exact hspfin w
    unfold kwPsi at hPsifin; rw [hDfin, hVfin] at hPsifin
    exact ⟨(leafFinset Tfin).card, ls_ge_leaves_of_subtree G hG Tfin hTfin, Or.inl (by omega)⟩

/-- m0=1 application: with a pendant `z` attached to `u`, if `19 ≤ n + 2·deg u` then the
dead-leaf bound forces `6 ≤ Ls G`. -/
theorem ls_ge_six_m0_1_deadleaf (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (z u : V) (hdz : G.degree z = 1) (huz : G.Adj u z) (hd3 : 3 ≤ G.degree u)
    (hineq : 19 ≤ Fintype.card V + 2 * G.degree u)
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v) :
    (6 : ℝ) ≤ Ls G := by
  obtain ⟨L, hL, h1 | ⟨h2, h3⟩⟩ :=
    kw3_leaf_bound_root_deadleaf G hG u (d := G.degree u) hd3 (le_rfl) z huz hdz
      (fun v hv hnot => hrest v (fun hzv => hnot (hzv.symm ▸ huz)))
  · exact (show (6 : ℝ) ≤ (L : ℝ) by exact_mod_cast (by omega : 6 ≤ L)).trans hL
  · exact (show (6 : ℝ) ≤ (L : ℝ) by exact_mod_cast (by omega : 6 ≤ L)).trans hL

/-- n=11, m0=1, `deg u = 4`: the dead-leaf bound gives `6 ≤ Ls G`. -/
theorem ls_ge_six_m0_1_n11_deg4 (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (z u : V) (hdz : G.degree z = 1) (huz : G.Adj u z) (hdu : G.degree u = 4)
    (hn : Fintype.card V = 11) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v) :
    (6 : ℝ) ≤ Ls G := by
  exact ls_ge_six_m0_1_deadleaf G hG z u hdz huz (by omega) (by omega) hrest

end WOWII190
