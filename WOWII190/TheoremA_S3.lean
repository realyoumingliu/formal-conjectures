import WOWII190.TheoremA_S34_Small
import WOWII190.KleitmanWest3
import WOWII190.S3_CutVertex_Final
import WOWII190.TheoremA_S3_N12_Part2

/-!
# `TheoremA_S3.lean` — Theorem A for `s = 3` (0 sorry, 0 custom axioms)

Unconditionally proves: every connected graph `G` with `δ(G) ≥ 3` and `Ls G < 6`
is traceable (`IsTraceable G`).

Case split on `n = Fintype.card V`:
- `n ≤ 11`: `TheoremA_S34_Small.isTraceable_of_minDeg_le_2s5_s34` (`s = 3`);
- `13 ≤ n`: `KleitmanWest3.kw3_ls_ge_six_of_minDeg_three_13` gives `6 ≤ Ls G`;
- `n = 12`:
  - `∃ v, 4 ≤ G.degree v`: `KleitmanWest3.kw3_ls_ge_six_of_n12_deg4` gives `6 ≤ Ls G`;
  - `∀ v, G.degree v = 3`:
    - `IsTwoConnected G`: `TheoremA_S3_N12_Part2.cubic12_two_conn_traceable`;
    - `¬ IsTwoConnected G`: cut vertex `u` separates `G - u` into exactly two connected
      components `C0, C1` (since `deg(u) = 3` and `|V \ {u}| = 11 < 3 * 4`),
      so `S3_CutVertex_Final.s3_cut_vertex_uncond` gives `6 ≤ Ls G`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The connected component of `x` in `G - u`. -/
private noncomputable def delComp (G : SimpleGraph V) (u x : V) : Finset V :=
  (Finset.univ.erase u).filter (fun w => ReachIn G (Finset.univ.erase u) x w)

private lemma mem_delComp_self (G : SimpleGraph V) {u x : V} (hx : x ∈ Finset.univ.erase u) :
    x ∈ delComp G u x :=
  Finset.mem_filter.mpr ⟨hx, rIn_refl G (Finset.univ.erase u) hx⟩

private lemma delComp_subset (G : SimpleGraph V) (u x : V) :
    delComp G u x ⊆ Finset.univ.erase u :=
  Finset.filter_subset _ _

private lemma delComp_closed_adj (G : SimpleGraph V) {u x v w : V}
    (hv : v ∈ delComp G u x) (hw : w ∈ Finset.univ.erase u) (hvw : G.Adj v w) :
    w ∈ delComp G u x := by
  have hvU : v ∈ Finset.univ.erase u := (Finset.mem_filter.mp hv).1
  have hxv : ReachIn G (Finset.univ.erase u) x v := (Finset.mem_filter.mp hv).2
  exact Finset.mem_filter.mpr ⟨hw, rIn_trans G _ hxv (rIn_step G _ hvU hw hvw)⟩

private lemma walk_support_in_delComp (G : SimpleGraph V) {u x a b : V}
    (p : G.Walk a b) (ha : a ∈ delComp G u x)
    (hp : ∀ z ∈ p.support, z ∈ Finset.univ.erase u) :
    ∀ z ∈ p.support, z ∈ delComp G u x := by
  induction p with
  | nil =>
    intro z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ ha
  | @cons a1 a2 a3 hadj rest ih =>
    intro z hz
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hzrest
    · exact ha
    · have ha2U : a2 ∈ Finset.univ.erase u :=
        hp a2 (List.mem_cons_of_mem _ (Walk.start_mem_support rest))
      have ha2 : a2 ∈ delComp G u x := delComp_closed_adj G ha ha2U hadj
      exact ih ha2 (fun y hy => hp y (List.mem_cons_of_mem _ hy)) z hzrest

private lemma delComp_isConnectedSet (G : SimpleGraph V) {u x : V}
    (hx : x ∈ Finset.univ.erase u) :
    IsConnectedSet G (delComp G u x) := by
  have hxC : x ∈ delComp G u x := mem_delComp_self G hx
  have hreach : ∀ w ∈ delComp G u x, ReachIn G (delComp G u x) x w := by
    intro w hw
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hw).2
    exact ⟨p, walk_support_in_delComp G p hxC hp⟩
  refine ⟨⟨x, hxC⟩, fun a ha b hb => ?_⟩
  exact rIn_trans G _ (rIn_symm G _ (hreach a ha)) (hreach b hb)

private lemma delComp_disjoint (G : SimpleGraph V) {u x y : V}
    (hy : y ∈ Finset.univ.erase u) (hynot : y ∉ delComp G u x) :
    Disjoint (delComp G u x) (delComp G u y) := by
  refine Finset.disjoint_left.mpr fun z hzx hzy => hynot ?_
  have hxz : ReachIn G (Finset.univ.erase u) x z := (Finset.mem_filter.mp hzx).2
  have hyz : ReachIn G (Finset.univ.erase u) y z := (Finset.mem_filter.mp hzy).2
  exact Finset.mem_filter.mpr ⟨hy, rIn_trans G _ hxz (rIn_symm G _ hyz)⟩

private lemma delComp_exists_adj_u (G : SimpleGraph V) (hConn : G.Connected)
    {u x : V} (hx : x ∈ Finset.univ.erase u) :
    ∃ y ∈ delComp G u x, G.Adj u y := by
  obtain ⟨p⟩ := hConn x u
  have hstep : ∀ {a b : V} (q : G.Walk a b), b = u → a ∈ delComp G u x →
      ∃ y ∈ delComp G u x, G.Adj u y := by
    intro a b q
    induction q with
    | nil =>
      intro hbu ha
      have haU : u ∈ Finset.univ.erase u := delComp_subset G u x (hbu ▸ ha)
      exact absurd rfl (Finset.mem_erase.mp haU).1
    | @cons a1 a2 _ hadj rest ih =>
      intro ha3u ha1
      by_cases ha2u : a2 = u
      · exact ⟨a1, ha1, ha2u ▸ hadj.symm⟩
      · have ha2U : a2 ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨ha2u, Finset.mem_univ a2⟩
        exact ih ha3u (delComp_closed_adj G ha1 ha2U hadj)
  exact hstep p rfl (mem_delComp_self G hx)

private lemma delComp_card_ge_four (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : ∀ v : V, G.degree v = 3) {u x : V} (hx : x ∈ Finset.univ.erase u)
    (hnu : (G.neighborFinset u ∩ delComp G u x).card ≤ 1) :
    4 ≤ (delComp G u x).card := by
  set C := delComp G u x
  have hxC : x ∈ C := mem_delComp_self G hx
  have huC : u ∉ C := fun h => (Finset.mem_erase.mp (delComp_subset G u x h)).1 rfl
  have hNsub : ∀ v ∈ C, G.neighborFinset v ⊆ insert u C := by
    intro v hv w hw
    have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    by_cases hwu : w = u
    · exact hwu ▸ Finset.mem_insert_self u C
    · have hwU : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩
      exact Finset.mem_insert_of_mem (delComp_closed_adj G hv hwU hvw)
  have hC3 : 3 ≤ C.card := by
    have hsub : G.neighborFinset x ⊆ (insert u C).erase x := fun w hw =>
      Finset.mem_erase.mpr ⟨((G.mem_neighborFinset x w).mp hw).ne.symm, hNsub x hxC hw⟩
    have hle := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, hcubic x,
        Finset.card_erase_of_mem (Finset.mem_insert_of_mem hxC),
        Finset.card_insert_of_notMem huC] at hle
    omega
  have hex_nonadj : ∃ v ∈ C, ¬ G.Adj u v := by
    by_contra hall
    push Not at hall
    have hsub : C ⊆ G.neighborFinset u ∩ C := fun v hv =>
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr (hall v hv), hv⟩
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨v, hvC, hnuv⟩ := hex_nonadj
  have hsubv : G.neighborFinset v ⊆ C.erase v := by
    intro w hw
    have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    have hwIns : w ∈ insert u C := hNsub v hvC hw
    have hwu : w ≠ u := fun h => hnuv (h ▸ hvw.symm)
    have hwC : w ∈ C := (Finset.mem_insert.mp hwIns).resolve_left hwu
    exact Finset.mem_erase.mpr ⟨hvw.ne.symm, hwC⟩
  have hle := Finset.card_le_card hsubv
  rw [G.card_neighborFinset_eq_degree, hcubic v, Finset.card_erase_of_mem hvC] at hle
  omega

private lemma cubic12_cut_vertex_ls_ge_six (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hcubic : ∀ v : V, G.degree v = 3) (hn : Fintype.card V = 12)
    (u : V) (hcut : ¬ IsConnectedSet G (Finset.univ.erase u)) :
    (6 : ℝ) ≤ Ls G := by
  have hUcard : (Finset.univ.erase u).card = 11 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hn]
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase u).card)
  set C0 := delComp G u x0
  have hx1_ex : ∃ x1 ∈ Finset.univ.erase u, x1 ∉ C0 := by
    by_contra hall
    push Not at hall
    have heq : Finset.univ.erase u = C0 :=
      Finset.Subset.antisymm (fun w hw => hall w hw) (delComp_subset G u x0)
    exact hcut (heq ▸ delComp_isConnectedSet G hx0)
  obtain ⟨x1, hx1, hx1_not0⟩ := hx1_ex
  set C1 := delComp G u x1
  have hdisj01 : Disjoint C0 C1 := delComp_disjoint G hx1 hx1_not0
  have hcover : Finset.univ.erase u = C0 ∪ C1 := by
    refine Finset.Subset.antisymm ?_ (Finset.union_subset (delComp_subset G u x0) (delComp_subset G u x1))
    by_contra hnsub
    rw [Finset.not_subset] at hnsub
    obtain ⟨x2, hx2, hx2not⟩ := hnsub
    have hx2_not0 : x2 ∉ C0 := fun h => hx2not (Finset.mem_union_left C1 h)
    have hx2_not1 : x2 ∉ C1 := fun h => hx2not (Finset.mem_union_right C0 h)
    set C2 := delComp G u x2
    have hdisj02 : Disjoint C0 C2 := delComp_disjoint G hx2 hx2_not0
    have hdisj12 : Disjoint C1 C2 := delComp_disjoint G hx2 hx2_not1
    have hdisj01_2 : Disjoint (C0 ∪ C1) C2 := Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩
    have hn0_pos : 1 ≤ (G.neighborFinset u ∩ C0).card := by
      obtain ⟨y, hy, huy⟩ := delComp_exists_adj_u G hConn hx0
      exact Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u y).mpr huy, hy⟩⟩
    have hn1_pos : 1 ≤ (G.neighborFinset u ∩ C1).card := by
      obtain ⟨y, hy, huy⟩ := delComp_exists_adj_u G hConn hx1
      exact Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u y).mpr huy, hy⟩⟩
    have hn2_pos : 1 ≤ (G.neighborFinset u ∩ C2).card := by
      obtain ⟨y, hy, huy⟩ := delComp_exists_adj_u G hConn hx2
      exact Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u y).mpr huy, hy⟩⟩
    have hNu_sum : (G.neighborFinset u ∩ C0).card + (G.neighborFinset u ∩ C1).card +
        (G.neighborFinset u ∩ C2).card ≤ 3 := by
      have hd01 : Disjoint (G.neighborFinset u ∩ C0) (G.neighborFinset u ∩ C1) :=
        hdisj01.mono Finset.inter_subset_right Finset.inter_subset_right
      have hd02 : Disjoint (G.neighborFinset u ∩ C0) (G.neighborFinset u ∩ C2) :=
        hdisj02.mono Finset.inter_subset_right Finset.inter_subset_right
      have hd12 : Disjoint (G.neighborFinset u ∩ C1) (G.neighborFinset u ∩ C2) :=
        hdisj12.mono Finset.inter_subset_right Finset.inter_subset_right
      have hd01_2 : Disjoint ((G.neighborFinset u ∩ C0) ∪ (G.neighborFinset u ∩ C1))
          (G.neighborFinset u ∩ C2) := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
      have hsub : ((G.neighborFinset u ∩ C0) ∪ (G.neighborFinset u ∩ C1)) ∪
          (G.neighborFinset u ∩ C2) ⊆ G.neighborFinset u :=
        Finset.union_subset (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
          Finset.inter_subset_left
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd01_2, Finset.card_union_of_disjoint hd01,
          G.card_neighborFinset_eq_degree, hcubic u] at hle
      exact hle
    have hC0_4 : 4 ≤ C0.card := delComp_card_ge_four G hcubic hx0
      (show (G.neighborFinset u ∩ C0).card ≤ 1 by omega)
    have hC1_4 : 4 ≤ C1.card := delComp_card_ge_four G hcubic hx1
      (show (G.neighborFinset u ∩ C1).card ≤ 1 by omega)
    have hC2_4 : 4 ≤ C2.card := delComp_card_ge_four G hcubic hx2
      (show (G.neighborFinset u ∩ C2).card ≤ 1 by omega)
    have hsubU : (C0 ∪ C1) ∪ C2 ⊆ Finset.univ.erase u :=
      Finset.union_subset (Finset.union_subset (delComp_subset G u x0) (delComp_subset G u x1))
        (delComp_subset G u x2)
    have hleU := Finset.card_le_card hsubU
    rw [Finset.card_union_of_disjoint hdisj01_2, Finset.card_union_of_disjoint hdisj01, hUcard] at hleU
    omega
  have hnocross : ∀ v ∈ C0, ∀ w ∈ C1, ¬ G.Adj v w := by
    intro v hv w hw hvw
    have hwC0 : w ∈ C0 := delComp_closed_adj G hv (delComp_subset G u x1 hw) hvw
    exact Finset.disjoint_left.mp hdisj01 hwC0 hw
  exact s3_cut_vertex_uncond G (fun v => by rw [hcubic v]) u C0 C1
    ⟨x0, mem_delComp_self G hx0⟩ ⟨x1, mem_delComp_self G hx1⟩
    hdisj01 hcover hnocross
    (delComp_exists_adj_u G hConn hx0) (delComp_exists_adj_u G hConn hx1)
    (delComp_isConnectedSet G hx0) (delComp_isConnectedSet G hx1)

/-- **Theorem A for `s = 3` (0 sorry, 0 custom axioms!)**:
Every connected graph `G` with minimum degree `δ(G) ≥ 3` and `Ls G < 6` is traceable. -/
theorem theoremA_s_eq_3 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hmin : ∀ v : V, 3 ≤ G.degree v) (hLs : Ls G < 6) :
    IsTraceable G := by
  by_cases hn11 : Fintype.card V ≤ 11
  · exact isTraceable_of_minDeg_le_2s5_s34 G hConn (s := 3) (by omega) (by omega) hmin (by omega)
      (by push_cast; linarith)
  · by_cases hn13 : 13 ≤ Fintype.card V
    · exfalso
      have h6 := kw3_ls_ge_six_of_minDeg_three_13 G hConn hmin hn13
      linarith
    · have hn12 : Fintype.card V = 12 := by omega
      by_cases hdeg4 : ∃ v : V, 4 ≤ G.degree v
      · exfalso
        obtain ⟨v₀, hv₀⟩ := hdeg4
        have h6 := kw3_ls_ge_six_of_n12_deg4 G hConn hmin (by omega) v₀ hv₀
        linarith
      · push Not at hdeg4
        have hcubic : ∀ v : V, G.degree v = 3 := fun v => by
          have := hmin v; have := hdeg4 v; omega
        by_cases hTwo : IsTwoConnected G
        · exact cubic12_two_conn_traceable G hTwo hcubic hn12
        · exfalso
          have hcut : ∃ u : V, ¬ IsConnectedSet G (Finset.univ.erase u) := by
            by_contra hall
            push Not at hall
            exact hTwo ⟨hConn, hall⟩
          obtain ⟨u, hu⟩ := hcut
          have h6 := cubic12_cut_vertex_ls_ge_six G hConn hcubic hn12 u hu
          linarith

end WOWII190
