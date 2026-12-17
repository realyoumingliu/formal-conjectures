import WOWII190.S3_CutVertex_Case2

/-!
# `S3_CutVertex_Case3.lean` — `comp_cds_le_sub3` Case 3 (0 sorry / 0 axiom)

Case 3 hypotheses (on top of the shared `hcomp` context `3 ≤ C.card`, `u ∉ C`,
`IsConnectedSet G C`, `∃ x ∈ C, G.Adj u x`):
  * `hr : ∃ r ∈ C, ¬ G.Adj u r` (not Case 1);
  * `hdeg2 : ∀ x ∈ C, G.Adj u x → (G.neighborFinset x ∩ C).card = 2` (not Case 2).

Plan (lead-verified shortest structure):
1. **Step 1** — pick `x ∈ N(u) ∩ C`; `deg_C(x) = 2` so `S := N(x) ∩ C` has `|S| = 2`.
   Grow the 2-star `x` over `S` into a spanning tree `T` of `C` with `x` internal.
   * If `3 ≤ |L(T)|` we are done via `internal_cds_of_tree` (lemma
     `case3_close_of_three_leaves` below).
2. Otherwise `|L(T)| = 2`, so `T` is a Hamiltonian path of `G[C]`; **TODO (next pass)**:
   the `Shortcut` / `3a` / `3b` / `3c` subcases operating on that path.

Landed here (all 0-sorry):
  * `fill_spanning_tree` — greedy fill maintaining `x` internal (no leaf-count invariant).
  * `case3_step1_tree` — build the star at `x` and fill to a spanning tree with `x` internal.
  * `case3_close_of_three_leaves` — the `3 ≤ |L(T)|` finish.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Greedy fill: extend a tree `T` (`T.verts ⊆ C`, `x` internal) to a spanning tree of the
connected set `C`, keeping `x` internal throughout. -/
lemma fill_spanning_tree {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : Finset V) (x : V) (hCconn : IsConnectedSet G C) :
    ∀ (m : ℕ) (T : Subgraph G), IsTree T.coe → T.verts.toFinset ⊆ C →
      x ∈ T.verts \ leafFinset T → 1 ≤ T.degree x → m = C.card - T.verts.toFinset.card →
      ∃ T' : Subgraph G, IsTree T'.coe ∧ T'.verts.toFinset = C ∧ x ∈ T'.verts \ leafFinset T' := by
  intro m
  induction m with
  | zero =>
      intro T hTree hsub hxE hxdeg hm
      have hdone : T.verts.toFinset = C := by
        have h0 : C.card - T.verts.toFinset.card = 0 := hm.symm
        have hle : C.card ≤ T.verts.toFinset.card := by omega
        exact Finset.eq_of_subset_of_card_le hsub hle
      exact ⟨T, hTree, hdone, hxE⟩
  | succ m ih =>
      intro T hTree hsub hxE hxdeg hm
      by_cases hdone : T.verts.toFinset = C
      · exact ⟨T, hTree, hdone, hxE⟩
      · have hAne : T.verts.toFinset.Nonempty := ⟨x, Set.mem_toFinset.mpr hxE.1⟩
        obtain ⟨a, haA, b, hbC, hbA, hab⟩ := exists_edge_leaving_set G hCconn hsub hAne hdone
        have haT : a ∈ T.verts := Set.mem_toFinset.mp haA
        have hb_notT : b ∉ T.verts := fun hbT => hbA (Set.mem_toFinset.mpr hbT)
        let T' := addStarSub T a haT {b} (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hab)
        have hT'tree : IsTree T'.coe := isTree_addStarSub G T hTree a haT {b}
          (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hb_notT) (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hab)
        have hT'card : T'.verts.toFinset.card = T.verts.toFinset.card + 1 :=
          card_verts_addStarSub G T a haT {b} (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hb_notT) (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hab)
        have hT'sub : T'.verts.toFinset ⊆ C := by
          intro z hz
          have hz' : z ∈ T'.verts := Set.mem_toFinset.mp hz
          rcases hz' with hzT | hzb
          · exact hsub (Set.mem_toFinset.mpr hzT)
          · rw [Finset.mem_singleton.mp (Finset.mem_coe.mp hzb)]; exact hbC
        have hxE' : x ∈ T'.verts \ leafFinset T' := by
          have hxT : x ∈ T.verts := hxE.1
          have hxL : x ∉ leafFinset T := fun h => hxE.2 (Finset.mem_coe.mpr h)
          have hxT1' : x ∈ T'.verts := Or.inl hxT
          have hmem : x ∈ T'.verts.toFinset \ leafFinset T' := by
            refine Finset.mem_sdiff.mpr ⟨Set.mem_toFinset.mpr hxT1', ?_⟩
            intro hxL'
            rw [leafFinset, Finset.mem_filter] at hxL'
            by_cases hax : a = x
            · subst a
              have hdegx' : T'.degree x = T.degree x + ({b} : Finset V).card := by
                convert addStarSub_degree_center G T x hxT {b}
                  (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hb_notT)
                  (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hab)
              have hpos : 1 ≤ T.degree x := hxdeg
              have hS1 : ({b} : Finset V).card = 1 := Finset.card_singleton b
              have hxL'2 : T'.degree x = 1 := hxL'.2
              omega
            · have hdegx' : T'.degree x = T.degree x := by
                convert addStarSub_degree_other G T a haT {b}
                  (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hb_notT)
                  (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hab) hxT (Ne.symm hax)
              exact hxL (Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hxT, hdegx' ▸ hxL'.2⟩)
          exact ⟨hxT1', (Finset.mem_sdiff.mp hmem).2⟩
        have hxdeg' : 1 ≤ T'.degree x := by
          by_cases haxx : a = x
          · subst a
            have hd : T'.degree x = T.degree x + ({b} : Finset V).card := by
              convert addStarSub_degree_center G T x haT {b}
                (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hb_notT)
                (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hab)
            have hS1 : ({b} : Finset V).card = 1 := Finset.card_singleton b
            omega
          · have hd : T'.degree x = T.degree x := by
              convert addStarSub_degree_other G T a haT {b}
                (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hb_notT)
                (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hab) hxE.1 (Ne.symm haxx)
            omega
        exact ih T' hT'tree hT'sub hxE' hxdeg' (by omega)

/-- **Case 3 Step 1**: from `x ∈ C` with `deg_C(x) = 2`, build a spanning tree of `C`
in which `x` is internal. -/
lemma case3_step1_tree {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : Finset V) (x : V) (hxC : x ∈ C) (hCconn : IsConnectedSet G C)
    (hdeg2 : (G.neighborFinset x ∩ C).card = 2) :
    ∃ T : Subgraph G, IsTree T.coe ∧ T.verts.toFinset = C ∧ x ∈ T.verts \ leafFinset T := by
  classical
  let S : Finset V := G.neighborFinset x ∩ C
  have hS_adj : ∀ w ∈ S, G.Adj x w := fun w hw =>
    (G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hw).1
  let T0 : Subgraph G := {
    verts := ({x} : Set V)
    Adj := fun _ _ => False
    adj_sub := by intro a b h; cases h
    edge_vert := by intro a b h; cases h
    symm := ⟨by intro a b h; cases h⟩ }
  have hxT0 : x ∈ T0.verts := by simp [T0]
  have hT0tree : IsTree T0.coe := by
    refine ⟨?_, ?_⟩
    · refine SimpleGraph.Connected.mk ?_
      rintro ⟨u, hu⟩ ⟨v, hv⟩
      have hu' : u = x := by simpa [T0] using hu
      have hv' : v = x := by simpa [T0] using hv
      subst u; subst v; exact SimpleGraph.Reachable.refl _
    · intro ⟨v, hv⟩ p hp
      cases p with
      | nil => exact hp.not_of_nil
      | @cons _ _ _ h rest => cases h
  have hS_disj : ∀ w ∈ S, w ∉ T0.verts := fun w hw hwT0 => by
    have hwx : w = x := by simpa [T0] using hwT0
    exact G.loopless.irrefl x (hwx.symm ▸ (hS_adj w hw))
  let T1 := addStarSub T0 x hxT0 S hS_adj
  have hT1tree : IsTree T1.coe := isTree_addStarSub G T0 hT0tree x hxT0 S hS_disj hS_adj
  have hx_in_T1 : x ∈ T1.verts \ leafFinset T1 := by
    have hxT1 : x ∈ T1.verts := Or.inl hxT0
    have hmem : x ∈ T1.verts.toFinset \ leafFinset T1 := by
      refine Finset.mem_sdiff.mpr ⟨Set.mem_toFinset.mpr hxT1, ?_⟩
      intro hxL
      rw [leafFinset, Finset.mem_filter] at hxL
      have hdegx : T1.degree x = T0.degree x + S.card := by
        convert addStarSub_degree_center G T0 x hxT0 S hS_disj hS_adj
      have h0 : T0.degree x = 0 := by
        change Fintype.card (T0.neighborSet x) = 0
        rw [Fintype.card_eq_zero_iff]; exact ⟨fun ⟨_, h⟩ => False.elim h⟩
      have hS2 : S.card = 2 := by dsimp [S]; exact hdeg2
      rw [hdegx, h0, hS2] at hxL
      omega
    exact ⟨hxT1, (Finset.mem_sdiff.mp hmem).2⟩
  have hT1sub : T1.verts.toFinset ⊆ C := by
    intro z hz
    have hz' : z ∈ T1.verts := Set.mem_toFinset.mp hz
    rcases hz' with hzx | hzS
    · rw [hzx]; exact hxC
    · exact (Finset.mem_inter.mp hzS).2
  exact fill_spanning_tree C x hCconn (C.card - T1.verts.toFinset.card) T1 hT1tree hT1sub hx_in_T1
    (by have hd : T1.degree x = T0.degree x + S.card := by
          convert addStarSub_degree_center G T0 x hxT0 S hS_disj hS_adj
        have hS2 : S.card = 2 := by dsimp [S]; exact hdeg2
        omega) rfl

/-- If the spanning tree built in Step 1 has `≥ 3` leaves, the internal-vertices CDS closes. -/
lemma case3_close_of_three_leaves {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : Finset V) (u x : V) (T : Subgraph G)
    (hverts : T.verts.toFinset = C) (hT : IsTree T.coe) (hCcard : 3 ≤ C.card)
    (hleaf : 3 ≤ (leafFinset T).card) (hxE : x ∈ C \ leafFinset T) (hux : G.Adj u x) :
    CompCDS G C u :=
  internal_cds_of_tree C u T hverts hT hCcard hleaf ⟨x, hxE, hux⟩

-- TODO (next pass, no `sorry` shipped): the `|L(T)| = 2` branch.  There `T` is a
-- Hamiltonian path `P = p₁ … p_m` of `G[C]` with `m = C.card ≥ 4` and `x = p_j` internal
-- (reverse so `j ≥ 3`):
--   * Shortcut: `C \ N(u) ⊆ {p_{j-1}, p_{j+1}}` ⇒ `E = {x}` closes;
--   * 3a: `p₁ ∈ N(u)` with second neighbour `p_i`, `3 ≤ i < m` ⇒ tree surgery gives 3 leaves;
--   * 3b: `p₁ ∉ N(u)` ⇒ `deg_C(p₁) ≥ 3` fan;
--   * 3c: `p₁ ~ p_m` (Hamiltonian cycle) reduces to 3b.

end WOWII190
