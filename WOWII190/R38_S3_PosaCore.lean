import WOWII190.R38_S3_CellA
import WOWII190.R38_S3_PosaPlug
import WOWII190.R38_S3_KW3_DeadLeaf
import WOWII190.KleitmanWest3

/-!
# `R38_S3_PosaCore.lean` — cell (A) Pósa core: reductions (0 sorry)

This module provides the **provable reductions** that shrink the cell-(A) core
`¬ HasHamPathFromNuCellA G C1 u ⟹ CellAPosaCore G C1 u` (cut `hPosa` slot) to a
single graph-theoretic statement about small graphs (the "hard buckets").

Context (ambient hypotheses of `delZ_s3_9to13_cut_full`'s `hPosa` slot):
`G` connected, `9 ≤ |V| ≤ 13`, `∀ v ≠ z, 3 ≤ deg v`, `deg z < 3`, `G.Adj u z`,
`C1 = (univ.erase u).erase z`, `A := N(u) ∩ C1`, `¬ HasHamPathFromNuCellA G C1 u`.

Main results:

1. `cellA_ls_ge_six_of_cds` — **CDS route** (no hub/non-leaf condition needed):
   if `C1` carries a connected dominating set `D` with `|D| + 5 ≤ |C1|` meeting `A`,
   then `D ∪ {u}` is a CDS of `G` of size `≤ n - 6`, so `6 ≤ Ls G` by `ls_ge_of_cds`.
2. `cellA_ls_ge_six_of_n_plus_2du` / `..._deadleaf` — **Kleitman–West route**:
   `21 ≤ n + 2·deg u` (or `19 ≤ n + 2·deg u` with `deg z = 1`, dead-leaf refinement)
   forces `6 ≤ Ls G`.
3. `cellA_ls_ge_six_of_highA` — the same in terms of `A`:
   `17 ≤ |C1| + 2|A|` (or `15 ≤ |C1| + 2|A|` with `deg z = 1`) forces `6 ≤ Ls G`.
4. `cellA_ls_ge_six_of_deg_ge_six` / `cellA_posaCore_branch1_of_A_ge_five` — `|A| ≥ 5`
   gives `deg u ≥ 6`, hence branch (1) of `CellAPosaCore`.

Consequently only the **hard buckets** remain open:
`deg z = 1` and `|C1| + 2|A| ≤ 14` (`|A| = 2` with `n ≤ 12`, `|A| = 3` with `n ≤ 10`),
or `deg z = 2` and `|C1| + 2|A| ≤ 16`.  In these buckets the verified (geng, n ≤ 12)
core is exactly the existence of a CDS `D ⊆ C1` of `H = G[C1]` with `|D| ≤ |C1| - 5`
and `D ∩ A ≠ ∅`.

0 `sorry`, 0 custom axioms, NO `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Helper: walks in an induced subgraph lift to `G` -/

lemma reachIn_of_induce_connected (G : SimpleGraph V) (D : Finset V)
    (h : (G.induce (D : Set V)).Connected) {x y : V} (hx : x ∈ D) (hy : y ∈ D) :
    ReachIn G D x y := by
  obtain ⟨p⟩ := h ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨p.map ⟨fun v : (D : Set V) => (v : V), fun hh => hh⟩, ?_⟩
  rw [Walk.support_map]
  intro w hw
  rw [List.mem_map] at hw
  obtain ⟨v, -, rfl⟩ := hw
  exact v.2

/-! ## (1) CDS route: `D ⊆ C1` connected dominating, `|D| + 5 ≤ |C1|`, `D ∩ A ≠ ∅` -/

/-- **Cell-(A) CDS route**: a connected dominating set `D ⊆ C1` with `|D| + 5 ≤ |C1|`
that meets `A = N(u) ∩ C1` yields a connected dominating set `D ∪ {u}` of `G` of size
`≤ |V| - 6`, hence `6 ≤ Ls G`. -/
theorem cellA_ls_ge_six_of_cds (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : G.Adj u z)
    (C1 : Finset V) (hC1eq : C1 = (Finset.univ.erase u).erase z)
    (D : Finset V) (hDsub : D ⊆ C1) (hDne : D.Nonempty)
    (hDconn : (G.induce (D : Set V)).Connected)
    (hDdom : ∀ v ∈ C1, v ∉ D → ∃ d ∈ D, G.Adj d v)
    (hDhit : ∃ a ∈ D, G.Adj a u)
    (h5 : D.card + 5 ≤ C1.card) :
    (6 : ℝ) ≤ Ls G := by
  classical
  have hzC1 : z ∉ C1 := by
    rw [hC1eq]; intro hh; exact (Finset.mem_erase.mp hh).1 rfl
  have huC1 : u ∉ C1 := by
    rw [hC1eq]; intro hh
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp hh).2).1 rfl
  have hcover_eq : Finset.univ = insert z (insert u C1) := by
    ext x
    simp only [hC1eq, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro _
      by_cases hxz : x = z
      · exact Or.inl hxz
      · by_cases hxu : x = u
        · exact Or.inr (Or.inl hxu)
        · exact Or.inr (Or.inr ⟨hxz, hxu⟩)
    · rintro (rfl | rfl | ⟨_, _⟩) <;> simp
  have hcover : ∀ v : V, v = z ∨ v = u ∨ v ∈ C1 := by
    intro v
    have hv : v ∈ insert z (insert u C1) := by rw [← hcover_eq]; exact Finset.mem_univ v
    rcases Finset.mem_insert.mp hv with h | h
    · exact Or.inl h
    · rcases Finset.mem_insert.mp h with h' | hC
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr hC)
  have hcardV : Fintype.card V = C1.card + 2 := by
    have h1 : (insert z (insert u C1)).card = Fintype.card V := by
      rw [← hcover_eq]; exact Finset.card_univ
    have hznot : z ∉ insert u C1 := by
      intro hh
      rcases Finset.mem_insert.mp hh with h' | h'
      · exact huz.ne.symm h'
      · exact hzC1 h'
    rw [Finset.card_insert_of_notMem hznot, Finset.card_insert_of_notMem huC1] at h1
    omega
  let Dg : Finset V := insert u D
  have huD : u ∉ D := fun hh => huC1 (hDsub hh)
  have hDgcard : Dg.card = D.card + 1 := Finset.card_insert_of_notMem huD
  have hDom : IsDomSet G Dg := by
    intro v
    by_cases hvz : v = z
    · rw [hvz]
      exact ⟨u, Finset.mem_insert_self u D,
        by simp [closedN, G.mem_neighborFinset, huz.symm]⟩
    · by_cases hvu : v = u
      · rw [hvu]
        exact ⟨u, Finset.mem_insert_self u D, by simp [closedN]⟩
      · have hvC1 : v ∈ C1 := by
          rcases hcover v with hh | hh | hh
          · exact absurd hh hvz
          · exact absurd hh hvu
          · exact hh
        by_cases hvD : v ∈ D
        · exact ⟨v, Finset.mem_insert_of_mem hvD, by simp [closedN]⟩
        · obtain ⟨d, hdD, hdv⟩ := hDdom v hvC1 hvD
          exact ⟨d, Finset.mem_insert_of_mem hdD,
            by simp [closedN, G.mem_neighborFinset, hdv.symm]⟩
  have hConnDg : IsConnectedSet G Dg := by
    refine ⟨⟨u, Finset.mem_insert_self u D⟩, ?_⟩
    obtain ⟨a0, ha0D, ha0u⟩ := hDhit
    have hDreach : ∀ x ∈ D, ∀ y ∈ D, ReachIn G Dg x y := by
      intro x hx y hy
      obtain ⟨p, hp⟩ := reachIn_of_induce_connected G D hDconn hx hy
      exact ⟨p, fun w hw => Finset.mem_insert_of_mem (hp w hw)⟩
    have hureach : ∀ y ∈ D, ReachIn G Dg u y := by
      intro y hy
      obtain ⟨p, hp⟩ := hDreach a0 ha0D y hy
      refine ⟨Walk.cons ha0u.symm p, ?_⟩
      intro w hw
      simp only [Walk.support_cons, List.mem_cons] at hw
      rcases hw with hh | hw
      · rw [hh]
        exact Finset.mem_insert_self u D
      · exact hp w hw
    intro x hx y hy
    by_cases hxu : x = u
    · rw [hxu]
      by_cases hyu : y = u
      · rw [hyu]
        exact rIn_refl G Dg (Finset.mem_insert_self u D)
      · have hyD : y ∈ D := by
          rcases Finset.mem_insert.mp hy with hh | hh
          · exact absurd hh hyu
          · exact hh
        exact hureach y hyD
    · have hxD : x ∈ D := by
        rcases Finset.mem_insert.mp hx with hh | hh
        · exact absurd hh hxu
        · exact hh
      by_cases hyu : y = u
      · rw [hyu]
        exact rIn_symm G Dg (hureach x hxD)
      · have hyD : y ∈ D := by
          rcases Finset.mem_insert.mp hy with hh | hh
          · exact absurd hh hyu
          · exact hh
        exact hDreach x hxD y hyD
  have hcds := ls_ge_of_cds G Dg hConnDg hDom
  have hfin : 6 ≤ Fintype.card V - Dg.card := by omega
  exact le_trans (Nat.cast_le.mpr hfin) hcds

/-! ## (2) Kleitman–West route -/

/-- **Rooted Kleitman–West** (no dead leaf needed): `21 ≤ n + 2·deg u` forces `6 ≤ Ls G`. -/
theorem cellA_ls_ge_six_of_n_plus_2du (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : G.Adj u z)
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (h21 : 21 ≤ Fintype.card V + 2 * G.degree u) : (6 : ℝ) ≤ Ls G := by
  have hu : u ≠ z := huz.ne
  have hd3 : 3 ≤ G.degree u := hrest u hu
  have hmin_out : ∀ v : V, v ≠ u → ¬ G.Adj u v → 3 ≤ G.degree v := fun v _ hnot =>
    hrest v (fun hzv => hnot (hzv.symm ▸ huz))
  obtain ⟨L, hL, h1 | ⟨h2, h3⟩⟩ :=
    kw3_leaf_bound_root G hConn u (d := G.degree u) hd3 le_rfl hmin_out
  · have hL6 : 6 ≤ L := by omega
    exact (show (6 : ℝ) ≤ (L : ℝ) by exact_mod_cast hL6).trans hL
  · have hL6 : 6 ≤ L := by omega
    exact (show (6 : ℝ) ≤ (L : ℝ) by exact_mod_cast hL6).trans hL

/-- **Rooted Kleitman–West with dead leaf** `z`: `deg z = 1` and `19 ≤ n + 2·deg u`
force `6 ≤ Ls G`. -/
theorem cellA_ls_ge_six_of_n_plus_2du_deadleaf (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : G.Adj u z) (hdz : G.degree z = 1)
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (h19 : 19 ≤ Fintype.card V + 2 * G.degree u) : (6 : ℝ) ≤ Ls G :=
  ls_ge_six_m0_1_deadleaf G hConn z u hdz huz (hrest u huz.ne) h19 hrest

/-! ## (3) Thresholds in terms of `A = N(u) ∩ C1` -/

/-- With `C1 = (univ.erase u).erase z`: `|V| = |C1| + 2` and `deg u = |A| + 1`. -/
lemma cellA_card_rel (G : SimpleGraph V) [DecidableRel G.Adj] (z u : V) (huz : G.Adj u z)
    (C1 : Finset V) (hC1eq : C1 = (Finset.univ.erase u).erase z) :
    Fintype.card V = C1.card + 2 ∧
      G.degree u = (G.neighborFinset u ∩ C1).card + 1 := by
  classical
  have hzC1 : z ∉ C1 := by
    rw [hC1eq]; intro hh; exact (Finset.mem_erase.mp hh).1 rfl
  have huC1 : u ∉ C1 := by
    rw [hC1eq]; intro hh
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp hh).2).1 rfl
  have hcover_eq : Finset.univ = insert z (insert u C1) := by
    ext x
    simp only [hC1eq, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro _
      by_cases hxz : x = z
      · exact Or.inl hxz
      · by_cases hxu : x = u
        · exact Or.inr (Or.inl hxu)
        · exact Or.inr (Or.inr ⟨hxz, hxu⟩)
    · rintro (rfl | rfl | ⟨_, _⟩) <;> simp
  have hcardV : Fintype.card V = C1.card + 2 := by
    have h1 : (insert z (insert u C1)).card = Fintype.card V := by
      rw [← hcover_eq]; exact Finset.card_univ
    have hznot : z ∉ insert u C1 := by
      intro hh
      rcases Finset.mem_insert.mp hh with h' | h'
      · exact huz.ne.symm h'
      · exact hzC1 h'
    rw [Finset.card_insert_of_notMem hznot, Finset.card_insert_of_notMem huC1] at h1
    omega
  have hNu : G.neighborFinset u = insert z (G.neighborFinset u ∩ C1) := by
    ext w
    simp only [G.mem_neighborFinset, Finset.mem_insert, Finset.mem_inter]
    constructor
    · intro huw
      by_cases hwz : w = z
      · exact Or.inl hwz
      · refine Or.inr ⟨huw, ?_⟩
        have hwU : w ∈ insert z (insert u C1) := by
          rw [← hcover_eq]; exact Finset.mem_univ w
        rcases Finset.mem_insert.mp hwU with h' | h'
        · exact absurd h' hwz
        · rcases Finset.mem_insert.mp h' with h'' | hC
          · exact absurd h''.symm huw.ne
          · exact hC
    · rintro (rfl | ⟨huw, _⟩)
      · exact huz
      · exact huw
  have hdu : G.degree u = (G.neighborFinset u ∩ C1).card + 1 := by
    have hznot : z ∉ G.neighborFinset u ∩ C1 := by
      simp only [Finset.mem_inter, G.mem_neighborFinset]
      rintro ⟨-, hzC⟩; exact hzC1 hzC
    have h1 : (G.neighborFinset u).card = (G.neighborFinset u ∩ C1).card + 1 := by
      nth_rewrite 1 [hNu]
      rw [Finset.card_insert_of_notMem hznot]
    rw [← G.card_neighborFinset_eq_degree]
    exact h1
  exact ⟨hcardV, hdu⟩

/-- **Cell-(A) high-`A` reduction**: `17 ≤ |C1| + 2|A|` (or `15 ≤ …` with `deg z = 1`)
forces `6 ≤ Ls G`.  This covers all `|A| ≥ 4` and all `|A| = 3` with `n ≥ 10`
(resp. `n ≥ 12` without the dead-leaf). -/
theorem cellA_ls_ge_six_of_highA (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : G.Adj u z)
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (C1 : Finset V) (hC1eq : C1 = (Finset.univ.erase u).erase z)
    (h : 17 ≤ C1.card + 2 * (G.neighborFinset u ∩ C1).card ∨
         (G.degree z = 1 ∧ 15 ≤ C1.card + 2 * (G.neighborFinset u ∩ C1).card)) :
    (6 : ℝ) ≤ Ls G := by
  obtain ⟨hcardV, hdu⟩ := cellA_card_rel G z u huz C1 hC1eq
  rcases h with h17 | ⟨hdz, h15⟩
  · exact cellA_ls_ge_six_of_n_plus_2du G hConn z u huz hrest (by omega)
  · exact cellA_ls_ge_six_of_n_plus_2du_deadleaf G hConn z u huz hdz hrest (by omega)

/-! ## (4) Branch (1) of `CellAPosaCore` -/

/-- A vertex of degree `≥ 6` witnesses branch (1) of `CellAPosaCore`. -/
theorem cellA_posaCore_branch1_of_deg_ge_six (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (u v : V) (hv : 6 ≤ G.degree v) : CellAPosaCore G C1 u :=
  Or.inl ⟨v, hv⟩

/-- **`|A| ≥ 5`** forces `deg u ≥ 6`, hence branch (1) of `CellAPosaCore`. -/
theorem cellA_posaCore_branch1_of_A_ge_five (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) (huz : G.Adj u z)
    (C1 : Finset V) (hC1eq : C1 = (Finset.univ.erase u).erase z)
    (hA : 5 ≤ (G.neighborFinset u ∩ C1).card) : CellAPosaCore G C1 u := by
  obtain ⟨-, hdu⟩ := cellA_card_rel G z u huz C1 hC1eq
  exact cellA_posaCore_branch1_of_deg_ge_six G C1 u u (by omega)

/-- Assembly: `|A| ≥ 5` gives `6 ≤ Ls G`. -/
theorem cellA_ls_ge_six_of_A_ge_five (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : G.Adj u z)
    (C1 : Finset V) (hC1eq : C1 = (Finset.univ.erase u).erase z)
    (hA : 5 ≤ (G.neighborFinset u ∩ C1).card) : (6 : ℝ) ≤ Ls G := by
  obtain ⟨-, hdu⟩ := cellA_card_rel G z u huz C1 hC1eq
  exact ls_ge_six_of_degree_ge_six G hConn u (by omega)

/-! ## (5) CDS ⟹ branch (ii) of `CellAPosaCore` (leaf witness with internal hub) -/

/-- A tree with at least two vertices has no isolated vertex. -/
lemma tree_deg_pos_of_card_ge2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Subgraph G) (hT : IsTree T.coe) (hcard2 : 2 ≤ T.verts.toFinset.card)
    {x : V} (hx : x ∈ T.verts) (inst : Fintype (T.neighborSet x)) :
    1 ≤ @Subgraph.degree V G T x inst := by
  have hex : ∃ y ∈ T.verts.toFinset, y ≠ x := by
    by_contra hall; push Not at hall
    have hsub : T.verts.toFinset ⊆ {x} := fun y hy => mem_singleton.mpr (hall y hy)
    have := card_le_card hsub; rw [card_singleton] at this; omega
  obtain ⟨y, hy_mem, hyx⟩ := hex
  obtain ⟨p⟩ := hT.1 ⟨x, hx⟩ ⟨y, Set.mem_toFinset.mp hy_mem⟩
  cases p with
  | nil => exact absurd rfl hyx
  | @cons _ w _ hadj _ =>
    change 1 ≤ @Fintype.card (T.neighborSet x) inst
    exact Fintype.card_pos_iff.mpr ⟨⟨w.1, hadj⟩⟩

/-- A tree on at most one vertex has degree `0` everywhere. -/
lemma tree_deg_eq_zero_of_card_le1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Subgraph G) (hcard : T.verts.toFinset.card ≤ 1) {x : V} (hx : x ∈ T.verts)
    (inst : Fintype (T.neighborSet x)) :
    @Subgraph.degree V G T x inst = 0 := by
  change @Fintype.card (T.neighborSet x) inst = 0
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨y, hy⟩ => ?_⟩
  have hy' : T.Adj x y := hy
  have hyT : y ∈ T.verts := T.edge_vert (T.adj_symm hy')
  by_cases hxy : y = x
  · have h1 : G.Adj x y := T.adj_sub hy'
    rw [hxy] at h1
    exact G.loopless.irrefl x h1
  · have hsub : ({x, y} : Finset V) ⊆ T.verts.toFinset := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hz' | hz'
      · rw [hz']; exact Set.mem_toFinset.mpr hx
      · rw [Finset.mem_singleton.mp hz']; exact Set.mem_toFinset.mpr hyT
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm hxy)] at h2
    omega

/-- **Crossing edge**: in a connected induced graph on `D`, if `W ⊊ D` is nonempty then there
is an edge from `W` to `D \ W`. -/
lemma exists_crossing (G : SimpleGraph V) (D : Finset V)
    (hconn : (G.induce (D : Set V)).Connected) (W : Finset V) (hWD : W ⊆ D)
    (hWne : W.Nonempty) (hWproper : ∃ x ∈ D, x ∉ W) :
    ∃ y ∈ W, ∃ z ∈ D, z ∉ W ∧ G.Adj y z := by
  classical
  obtain ⟨w0, hw0⟩ := hWne
  obtain ⟨x0, hx0D, hx0W⟩ := hWproper
  obtain ⟨p⟩ := hconn ⟨w0, hWD hw0⟩ ⟨x0, hx0D⟩
  have hgen : ∀ {a b : (D : Set V)} (q : (G.induce (D : Set V)).Walk a b),
      a.1 ∈ W → b.1 ∉ W → ∃ y ∈ W, ∃ z : (D : Set V), z.1 ∉ W ∧ G.Adj y z.1 := by
    intro a b q
    induction q with
    | nil => intro ha hb; exact absurd ha hb
    | @cons a0 b0 c0 hadj rest ih =>
        intro ha0 hc0
        by_cases hb0 : b0.1 ∈ W
        · exact ih hb0 hc0
        · exact ⟨a0.1, ha0, b0, hb0, hadj⟩
  obtain ⟨y, hyW, z, hzW, hyz⟩ := hgen p hw0 (by simpa using hx0W)
  exact ⟨y, hyW, z.1, z.2, hzW, hyz⟩

/-- **Spanning tree with prescribed vertex of degree `≥ 2`**: a connected induced subgraph on
`D` in which `a ∈ D` has two neighbours admits a spanning tree with `2 ≤ degree a`. -/
lemma exists_tree_deg_ge_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) (hDconn : (G.induce (D : Set V)).Connected)
    (a : V) (haD : a ∈ D) (hdeg : 2 ≤ (G.neighborFinset a ∩ D).card) :
    ∃ T : Subgraph G, IsTree T.coe ∧ T.verts = (D : Set V) ∧ 2 ≤ T.degree a := by
  classical
  obtain ⟨b, hb, c, hc, hbc⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset a ∩ D).card)
  have hab : G.Adj a b := (G.mem_neighborFinset a b).mp (Finset.mem_inter.mp hb).1
  have hac : G.Adj a c := (G.mem_neighborFinset a c).mp (Finset.mem_inter.mp hc).1
  let Tbase : Subgraph G :=
    { verts := {a}, Adj := fun _ _ => False, adj_sub := False.elim, edge_vert := False.elim,
      symm := ⟨fun _ _ => False.elim⟩ }
  have hTbase : IsTree Tbase.coe := by
    haveI : Nonempty Tbase.verts := ⟨⟨a, rfl⟩⟩
    refine ⟨SimpleGraph.Connected.mk fun x y => ?_, fun _ p hp => ?_⟩
    · have hx : x = ⟨a, rfl⟩ := Subtype.ext x.2
      have hy : y = ⟨a, rfl⟩ := Subtype.ext y.2
      rw [hx, hy]
    · cases p with
      | nil => exact hp.ne_nil rfl
      | cons hadj _ => exact False.elim hadj
  have hdeg0 : Tbase.degree a = 0 := by
    change Fintype.card (Tbase.neighborSet a) = 0
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨_, h⟩ => False.elim h⟩
  let S : Finset V := {b, c}
  have hS_disj : ∀ w ∈ S, w ∉ Tbase.verts := by
    intro w hw
    have hw' : w = b ∨ w = c := by simpa [S] using hw
    intro hmem
    have hwa : w = a := hmem
    rcases hw' with h | h
    · rw [h] at hwa; exact hab.ne hwa.symm
    · rw [h] at hwa; exact hac.ne hwa.symm
  have hS_adj : ∀ w ∈ S, G.Adj a w := by
    intro w hw
    have hw' : w = b ∨ w = c := by simpa [S] using hw
    rcases hw' with h | h
    · rw [h]; exact hab
    · rw [h]; exact hac
  let T1 := addStarSub Tbase a rfl S hS_adj
  have hT1 : IsTree T1.coe := isTree_addStarSub G Tbase hTbase a rfl S hS_disj hS_adj
  have hT1verts : T1.verts = ({a, b, c} : Set V) := by
    ext x
    simp only [T1, addStarSub, Tbase, S, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  have hT1deg : 2 ≤ T1.degree a := by
    have h := addStarSub_degree_center G Tbase a rfl S hS_disj hS_adj
    have hcardS : S.card = 2 := by simp [S, hbc]
    have h0 : ∀ (inst : Fintype (Tbase.neighborSet a)),
        @Subgraph.degree V G Tbase a inst = 0 :=
      fun inst => tree_deg_eq_zero_of_card_le1 G Tbase (by simp [Tbase]) rfl inst
    rw [h, h0 _]
    rw [hcardS]
  have hsub_abc : ({a, b, c} : Set V) ⊆ T1.verts := by rw [hT1verts]
  have hsubD1 : T1.verts ⊆ (D : Set V) := by
    rw [hT1verts]
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact haD
    · exact (Finset.mem_inter.mp hb).2
    · exact (Finset.mem_inter.mp hc).2
  have hattach : ∀ (k : ℕ) (T : Subgraph G), IsTree T.coe → ({a, b, c} : Set V) ⊆ T.verts →
      T.verts ⊆ (D : Set V) → (D \ T.verts.toFinset).card ≤ k → 2 ≤ T.degree a →
      ∃ T' : Subgraph G, IsTree T'.coe ∧ T'.verts = (D : Set V) ∧ 2 ≤ T'.degree a := by
    intro k
    induction k with
    | zero =>
      intro T hT hsub hsubD hk hdegT
      have hDeq : T.verts = (D : Set V) := by
        refine Set.Subset.antisymm hsubD ?_
        intro x hxD
        by_contra hnot
        have hx' : x ∈ D \ T.verts.toFinset :=
          Finset.mem_sdiff.mpr ⟨hxD, fun hm => hnot (Set.mem_toFinset.mp hm)⟩
        have := Finset.card_pos.mpr ⟨x, hx'⟩
        omega
      exact ⟨T, hT, hDeq, hdegT⟩
    | succ k ih =>
      intro T hT hsub hsubD hk hdegT
      by_cases hdone : (D \ T.verts.toFinset).card = 0
      · have hDeq : T.verts = (D : Set V) := by
          refine Set.Subset.antisymm hsubD ?_
          intro x hxD
          by_contra hnot
          have hx' : x ∈ D \ T.verts.toFinset :=
            Finset.mem_sdiff.mpr ⟨hxD, fun hm => hnot (Set.mem_toFinset.mp hm)⟩
          have := Finset.card_pos.mpr ⟨x, hx'⟩
          omega
        exact ⟨T, hT, hDeq, hdegT⟩
      · have hWne : T.verts.toFinset.Nonempty :=
          ⟨a, Set.mem_toFinset.mpr (hsub (by simp))⟩
        have hWproper : ∃ x ∈ D, x ∉ T.verts.toFinset := by
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hdone)
          exact ⟨x, (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
        obtain ⟨y, hyW, z, hzD, hzW, hyz⟩ :=
          exists_crossing G D hDconn T.verts.toFinset
            (fun x hx => hsubD (Set.mem_toFinset.mp hx)) hWne hWproper
        have hyT : y ∈ T.verts := Set.mem_toFinset.mp hyW
        have hzT : z ∉ T.verts := fun hm => hzW (Set.mem_toFinset.mpr hm)
        let T' := addStarSub T y hyT {z} (fun w hw => by
          rw [Finset.mem_singleton.mp hw]; exact hyz)
        have hT' : IsTree T'.coe := isTree_addStarSub G T hT y hyT {z}
          (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hzT)
          (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hyz)
        have hT'verts : T'.verts = T.verts ∪ ({z} : Set V) := by
          ext v; simp [T', addStarSub]
        have hdegT' : 2 ≤ T'.degree a := by
          by_cases hya : y = a
          · rw [← hya]
            have h := addStarSub_degree_center G T y hyT {z}
              (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hzT)
              (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hyz)
            have hcard : ({z} : Finset V).card = 1 := Finset.card_singleton z
            rw [h, hcard]
            rw [← hya] at hdegT
            omega
          · have haT : a ∈ T.verts := hsub (by simp)
            have h := addStarSub_degree_other G T y hyT {z}
              (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hzT)
              (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hyz) haT
              (fun hh => hya hh.symm)
            rw [h]
            exact hdegT
        have hk' : (D \ T'.verts.toFinset).card ≤ k := by
          have heq : T'.verts.toFinset = insert z T.verts.toFinset := by
            ext v
            simp only [hT'verts, Set.mem_toFinset, Set.mem_union, Set.mem_singleton_iff,
              Finset.mem_insert]
            tauto
          rw [heq]
          have hset : D \ insert z T.verts.toFinset = (D \ T.verts.toFinset).erase z := by
            ext v
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            tauto
          rw [hset]
          have hzmem : z ∈ D \ T.verts.toFinset :=
            Finset.mem_sdiff.mpr ⟨hzD, fun hm => hzT (Set.mem_toFinset.mp hm)⟩
          have := Finset.card_erase_add_one hzmem
          omega
        exact ih T' hT' (by
            intro v hv
            rw [hT'verts]
            exact Or.inl (hsub hv))
          (fun v hv => by
            rw [hT'verts] at hv
            rcases hv with h1 | h2
            · exact hsubD h1
            · rw [Set.mem_singleton_iff.mp h2]; exact hzD)
          hk' hdegT'
  exact hattach (D \ T1.verts.toFinset).card T1 hT1 hsub_abc hsubD1 le_rfl hT1deg

/-- **Attach leaves to a tree**: attaching a finset `S` of vertices (each adjacent to some vertex
of `D ⊆ T.verts`) one by one as leaves yields a tree with vertex set `T.verts ∪ S`, keeping
`S` as leaves, not decreasing degrees of `D`, and not changing degrees of `T.verts \ D`. -/
lemma exists_attach_leaves (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Subgraph G) (hT : IsTree T.coe) (D S : Finset V)
    (hDsub : ∀ d ∈ D, d ∈ T.verts) (hSdisj : ∀ w ∈ S, w ∉ T.verts)
    (hf : ∀ w ∈ S, ∃ d ∈ D, G.Adj d w) :
    ∃ T' : Subgraph G, IsTree T'.coe ∧ T'.verts = T.verts ∪ (S : Set V) ∧
      (∀ w ∈ S, T'.degree w = 1) ∧
      (∀ d ∈ D, T.degree d ≤ T'.degree d) ∧
      (∀ v ∈ T.verts, v ∉ D → T'.degree v = T.degree v) := by
  classical
  have hmain : ∀ (S : Finset V) (T : Subgraph G), IsTree T.coe →
      (∀ d ∈ D, d ∈ T.verts) → (∀ w ∈ S, w ∉ T.verts) →
      (∀ w ∈ S, ∃ d ∈ D, G.Adj d w) →
      ∃ T' : Subgraph G, IsTree T'.coe ∧ T'.verts = T.verts ∪ (S : Set V) ∧
        (∀ w ∈ S, T'.degree w = 1) ∧
        (∀ d ∈ D, T.degree d ≤ T'.degree d) ∧
        (∀ v ∈ T.verts, v ∉ D → T'.degree v = T.degree v) := by
    intro S
    induction S using Finset.induction with
    | empty =>
        intro T hT hDsub hSdisj hf
        exact ⟨T, hT, by simp, fun w hw => absurd hw (Finset.notMem_empty w),
          fun d _ => le_refl _, fun v _ _ => rfl⟩
    | @insert w S hw ih =>
        intro T hT hDsub hSdisj hf
        have hwT : w ∉ T.verts := hSdisj w (Finset.mem_insert_self w S)
        have hSdisj' : ∀ u ∈ S, u ∉ T.verts := fun u hu => hSdisj u (Finset.mem_insert_of_mem hu)
        obtain ⟨d, hdD, hdw⟩ := hf w (Finset.mem_insert_self w S)
        have hdT : d ∈ T.verts := hDsub d hdD
        have hwT' : ∀ u ∈ ({w} : Finset V), u ∉ T.verts := fun u hu => by
          rw [Finset.mem_singleton.mp hu]; exact hwT
        have hwA' : ∀ u ∈ ({w} : Finset V), G.Adj d u := fun u hu => by
          rw [Finset.mem_singleton.mp hu]; exact hdw
        let T1 := addStarSub T d hdT {w} hwA'
        have hT1 : IsTree T1.coe := isTree_addStarSub G T hT d hdT {w} hwT' hwA'
        have hT1verts : T1.verts = T.verts ∪ ({w} : Set V) := by
          ext v; simp [T1, addStarSub]
        have hwT1 : T1.degree w = 1 :=
          addStarSub_degree_new G T d hdT {w} hwT' hwA' (Finset.mem_singleton_self w)
        have hDsub1 : ∀ d' ∈ D, d' ∈ T1.verts := fun d' hd' => by
          rw [hT1verts]; exact Or.inl (hDsub d' hd')
        have hSdisj1 : ∀ u ∈ S, u ∉ T1.verts := by
          intro u hu hmem
          rw [hT1verts] at hmem
          rcases hmem with h | h
          · exact hSdisj' u hu h
          · exact hw (Set.mem_singleton_iff.mp h ▸ hu)
        have hf' : ∀ u ∈ S, ∃ d' ∈ D, G.Adj d' u :=
          fun u hu => hf u (Finset.mem_insert_of_mem hu)
        obtain ⟨T2, hT2, hT2verts, hT2leaves, hT2mono, hT2keep⟩ :=
          ih T1 hT1 hDsub1 hSdisj1 hf'
        have hT2verts' : T2.verts = T.verts ∪ ({w} ∪ (S : Set V)) := by
          rw [hT2verts, hT1verts, Set.union_assoc]
        refine ⟨T2, hT2, ?_, ?_, ?_, ?_⟩
        · rw [hT2verts']
          ext v
          simp only [Set.mem_union, Finset.mem_coe, Finset.mem_insert, Set.mem_insert_iff,
            Set.mem_singleton_iff]
        · intro u hu
          rcases Finset.mem_insert.mp hu with huw | huS
          · rw [huw]
            have hwD : w ∉ D := fun h => hwT (hDsub w h)
            have hwT1v : w ∈ T1.verts := by rw [hT1verts]; exact Or.inr (Set.mem_singleton w)
            rw [hT2keep w hwT1v hwD, hwT1]
          · exact hT2leaves u huS
        · intro d' hd'
          refine le_trans ?_ (hT2mono d' hd')
          by_cases hdeq : d' = d
          · rw [hdeq]
            have h := addStarSub_degree_center G T d hdT {w} hwT' hwA'
            have hcard : ({w} : Finset V).card = 1 := Finset.card_singleton w
            rw [h, hcard]
            exact Nat.le_succ _
          · have h := addStarSub_degree_other G T d hdT {w} hwT' hwA' (hDsub d' hd') hdeq
            rw [h]
        · intro v hv hvD
          have hvT1 : v ∈ T1.verts := by rw [hT1verts]; exact Or.inl hv
          rw [hT2keep v hvT1 hvD]
          exact addStarSub_degree_other G T d hdT {w} hwT' hwA' hv
            (fun h => hvD (h ▸ hdD))
  exact hmain S T hT hDsub hSdisj hf

/-- **Cell-(A) CDS ⟹ branch (ii) of `CellAPosaCore`**: a connected dominating set
`D ⊆ C1` with `|D| + 5 ≤ |C1|`, meeting `N(u) ∩ C1` at a vertex `a` with
`|N(a) ∩ C1| ≥ 2`, yields a spanning tree of `C1` with `≥ 5` leaves and internal hub `a ~ u`. -/
theorem cellA_leafWitness_of_cds (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (u : V)
    (D : Finset V) (hDsub : D ⊆ C1) (hDne : D.Nonempty)
    (hDconn : (G.induce (D : Set V)).Connected)
    (hDdom : ∀ v ∈ C1, v ∉ D → ∃ d ∈ D, G.Adj d v)
    (a : V) (haD : a ∈ D) (hau : G.Adj a u)
    (h5 : D.card + 5 ≤ C1.card)
    (hadeg : 2 ≤ (G.neighborFinset a ∩ C1).card) :
    CellALeafWitness G C1 u := by
  classical
  let S : Finset V := C1 \ D
  have hScard : S.card = C1.card - D.card := by
    rw [Finset.card_sdiff]
    have hinter : D ∩ C1 = D := by
      ext x; simp only [Finset.mem_inter]; exact ⟨fun h => h.1, fun h => ⟨h, hDsub h⟩⟩
    rw [hinter]
  have hS5 : 5 ≤ S.card := by omega
  have hSD : ∀ w ∈ S, w ∉ D := fun w hw => (Finset.mem_sdiff.mp hw).2
  have hSC1 : ∀ w ∈ S, w ∈ C1 := fun w hw => (Finset.mem_sdiff.mp hw).1
  have hfinish : ∀ T : Subgraph G, IsTree T.coe → T.verts = (C1 : Set V) →
      2 ≤ T.degree a → S ⊆ leafFinset T → CellALeafWitness G C1 u := by
    intro T hT hTv hdegT hleaf
    refine ⟨T, hT, hTv, ?_, a, hau, ?_, hdegT⟩
    · have := Finset.card_le_card hleaf
      omega
    · rw [hTv]; exact hDsub haD
  by_cases hSa : (S.filter (fun w => G.Adj a w)).Nonempty
  · obtain ⟨T1, hT1, hT1v⟩ := exists_spanning_tree_of_connected_finset G D hDne hDconn
    let Sa : Finset V := S.filter (fun w => G.Adj a w)
    have hSaS : ∀ w ∈ Sa, w ∈ S := fun w hw => (Finset.mem_filter.mp hw).1
    have hSaT : ∀ w ∈ Sa, w ∉ T1.verts := fun w hw => by
      rw [hT1v]; exact hSD w (hSaS w hw)
    have hSa_adj : ∀ w ∈ Sa, G.Adj a w := fun w hw => (Finset.mem_filter.mp hw).2
    have haT1 : a ∈ T1.verts := by rw [hT1v]; exact haD
    let T2 := addStarSub T1 a haT1 Sa hSa_adj
    have hT2 : IsTree T2.coe := isTree_addStarSub G T1 hT1 a haT1 Sa hSaT hSa_adj
    have hT2v : T2.verts = (D : Set V) ∪ (Sa : Set V) := by
      ext v; simp [T2, addStarSub, hT1v]
    have hdeg2 : 2 ≤ T2.degree a := by
      have h := addStarSub_degree_center G T1 a haT1 Sa hSaT hSa_adj
      by_cases hD1 : D.card = 1
      · have hDsing : D = {a} := by
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨haD, fun x hx => ?_⟩
          by_contra hxa
          have hpair : ({a, x} : Finset V) ⊆ D := by
            intro z hz
            rcases Finset.mem_insert.mp hz with hz' | hz'
            · rw [hz']; exact haD
            · rw [Finset.mem_singleton.mp hz']; exact hx
          have h2 := Finset.card_le_card hpair
          rw [Finset.card_pair (Ne.symm hxa)] at h2
          omega
        have hT1deg0 : T1.degree a = 0 := by
          apply tree_deg_eq_zero_of_card_le1 G T1 _ haT1
          rw [hT1v, hDsing]
          simp
        have hle : (G.neighborFinset a ∩ C1) ⊆ Sa := by
          intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxN, hxC1⟩
          have hxa : x ≠ a := by
            intro h
            rw [h] at hxN
            exact G.loopless.irrefl a ((G.mem_neighborFinset a a).mp hxN)
          refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxC1, ?_⟩,
            (G.mem_neighborFinset a x).mp hxN⟩
          rw [hDsing]; simp [hxa]
        have hSa2 : 2 ≤ Sa.card := le_trans hadeg (Finset.card_le_card hle)
        rw [h, hT1deg0]; omega
      · have hD2 : 2 ≤ D.card := by
          have hpos : 1 ≤ D.card := Finset.card_pos.mpr ⟨a, haD⟩
          omega
        have hD2' : 2 ≤ T1.verts.toFinset.card := by
          have htv : T1.verts.toFinset = D := by ext x; simp [hT1v]
          rw [htv]; exact hD2
        have h1 : 1 ≤ T1.degree a := tree_deg_pos_of_card_ge2 G T1 hT1 hD2' haT1 _
        have hSa1 : 1 ≤ Sa.card := Finset.card_pos.mpr hSa
        rw [h]; omega
    let S' : Finset V := S \ Sa
    have hS'disj : ∀ w ∈ S', w ∉ T2.verts := by
      intro w hw
      rw [hT2v]
      rintro (hD | hSa')
      · exact hSD w (Finset.mem_sdiff.mp hw).1 hD
      · exact (Finset.mem_sdiff.mp hw).2 hSa'
    have hDsubT2 : ∀ d ∈ D, d ∈ T2.verts := fun d hd => by rw [hT2v]; exact Or.inl hd
    have hf : ∀ w ∈ S', ∃ d ∈ D, G.Adj d w := by
      intro w hw
      exact hDdom w (hSC1 w (Finset.mem_sdiff.mp hw).1) (hSD w (Finset.mem_sdiff.mp hw).1)
    obtain ⟨T3, hT3, hT3v, hT3leaf, hT3mono, hT3keep⟩ :=
      exists_attach_leaves G T2 hT2 D S' hDsubT2 hS'disj hf
    have hT3verts : T3.verts = (C1 : Set V) := by
      rw [hT3v, hT2v]
      ext v
      constructor
      · rintro ((hD | hSa') | hS')
        · exact hDsub hD
        · exact hSC1 v (hSaS v hSa')
        · exact hSC1 v (Finset.mem_sdiff.mp hS').1
      · intro hv
        by_cases hd : v ∈ D
        · exact Or.inl (Or.inl hd)
        · by_cases hsa : v ∈ Sa
          · exact Or.inl (Or.inr hsa)
          · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hv, hd⟩, hsa⟩)
    have hdeg3 : 2 ≤ T3.degree a := le_trans hdeg2 (hT3mono a haD)
    have hleaf3 : S ⊆ leafFinset T3 := by
      intro w hw
      have hwC1 := hSC1 w hw
      by_cases hsa : w ∈ Sa
      · have hwT2 : w ∈ T2.verts := by rw [hT2v]; exact Or.inr hsa
        have hwD : w ∉ D := hSD w hw
        have hkeep := hT3keep w hwT2 hwD
        have hdeg1 : T2.degree w = 1 := addStarSub_degree_new G T1 a haT1 Sa hSaT hSa_adj hsa
        rw [leafFinset, Finset.mem_filter, Set.mem_toFinset]
        exact ⟨by rw [hT3verts]; exact hwC1, by rw [hkeep, hdeg1]⟩
      · have hwS' : w ∈ S' := Finset.mem_sdiff.mpr ⟨hw, hsa⟩
        rw [leafFinset, Finset.mem_filter, Set.mem_toFinset]
        exact ⟨by rw [hT3verts]; exact hwC1, hT3leaf w hwS'⟩
    exact hfinish T3 hT3 hT3verts hdeg3 hleaf3
  · have hSa0 : ∀ w ∈ S, ¬ G.Adj a w := by
      intro w hw hadj
      exact hSa ⟨w, Finset.mem_filter.mpr ⟨hw, hadj⟩⟩
    have hND : 2 ≤ (G.neighborFinset a ∩ D).card := by
      have hsub : G.neighborFinset a ∩ C1 ⊆ G.neighborFinset a ∩ D := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxN, hxC1⟩
        refine Finset.mem_inter.mpr ⟨hxN, ?_⟩
        by_contra hxD
        exact hSa0 x (Finset.mem_sdiff.mpr ⟨hxC1, hxD⟩) ((G.mem_neighborFinset a x).mp hxN)
      exact le_trans hadeg (Finset.card_le_card hsub)
    obtain ⟨T1, hT1, hT1v, hT1deg⟩ := exists_tree_deg_ge_two G D hDconn a haD hND
    have hSdisj : ∀ w ∈ S, w ∉ T1.verts := fun w hw => by
      rw [hT1v]; exact hSD w hw
    have hDsubT1 : ∀ d ∈ D, d ∈ T1.verts := fun d hd => by rw [hT1v]; exact hd
    have hf : ∀ w ∈ S, ∃ d ∈ D, G.Adj d w := by
      intro w hw
      exact hDdom w (hSC1 w hw) (hSD w hw)
    obtain ⟨T2, hT2, hT2v, hT2leaf, hT2mono, hT2keep⟩ :=
      exists_attach_leaves G T1 hT1 D S hDsubT1 hSdisj hf
    have hT2verts : T2.verts = (C1 : Set V) := by
      rw [hT2v, hT1v]
      ext v
      simp only [Set.mem_union, Finset.mem_coe, S, Finset.mem_sdiff]
      constructor
      · rintro (h | ⟨h, -⟩)
        · exact hDsub h
        · exact h
      · intro hv
        by_cases hd : v ∈ D
        · exact Or.inl hd
        · exact Or.inr ⟨hv, hd⟩
    have hdeg2 : 2 ≤ T2.degree a := le_trans hT1deg (hT2mono a haD)
    have hleaf : S ⊆ leafFinset T2 := by
      intro w hw
      rw [leafFinset, Finset.mem_filter, Set.mem_toFinset]
      exact ⟨by rw [hT2verts]; exact hSC1 w hw, hT2leaf w hw⟩
    exact hfinish T2 hT2 hT2verts hdeg2 hleaf

/-- **Reduction of the Pósa-core socket**: CellAPosaCore follows from branch (1) or from a
CDS D ⊆ C1 with |D| + 5 ≤ |C1| through a hub  ∈ D ∩ N(u) with
|N(a) ∩ C1| ≥ 2 (the residual CDS statement). -/
theorem cellA_posaCore_of_cases (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (u : V)
    (h : (∃ v : V, 6 ≤ G.degree v) ∨
      ∃ D : Finset V, D ⊆ C1 ∧ D.Nonempty ∧ (G.induce (D : Set V)).Connected ∧
        (∀ v ∈ C1, v ∉ D → ∃ d ∈ D, G.Adj d v) ∧ D.card + 5 ≤ C1.card ∧
        ∃ a ∈ D, G.Adj a u ∧ 2 ≤ (G.neighborFinset a ∩ C1).card) :
    CellAPosaCore G C1 u := by
  rcases h with ⟨v, hv⟩ | ⟨D, hDsub, hDne, hDconn, hDdom, h5, a, haD, hau, hadeg⟩
  · exact cellA_posaCore_branch1_of_deg_ge_six G C1 u v hv
  · exact Or.inr (Or.inl (cellA_leafWitness_of_cds G C1 u D hDsub hDne hDconn hDdom
      a haD hau h5 hadeg))

/-! ## (6) External-neighbourhood route (via `ls_ge_external_nbrs`) and sharpened KW threshold -/

/-- **External-neighbourhood lower bound for `Ls`**: a connected nonempty vertex set `D₀`
with `≥ 6` external neighbours forces `6 ≤ Ls G`. -/
theorem ls_ge_six_of_ext_nbrs (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected)
    (D₀ : Finset V) (hne : D₀.Nonempty) (hconn : (G.induce (D₀ : Set V)).Connected)
    (h6 : 6 ≤ (Finset.univ.filter (fun v : V => v ∉ D₀ ∧ ∃ x ∈ D₀, G.Adj x v)).card) :
    (6 : ℝ) ≤ Ls G := by
  have h := ls_ge_external_nbrs G hConn D₀ hne hconn
  have h6' : (6 : ℝ) ≤
      ((Finset.univ.filter (fun v : V => v ∉ D₀ ∧ ∃ x ∈ D₀, G.Adj x v)).card : ℝ) := by
    exact_mod_cast h6
  linarith

/-- **Cell-(A) `{u, a}` witness**: with `deg z = 1`, `a ∈ C1`, `a ~ u`, the external
neighbourhood of the connected pair `{u, a}` contains `(A.erase a) ∪ {z} ∪ (N(a) ∩ C1)`
(`A = N(u) ∩ C1`); if that set has `≥ 6` elements then `6 ≤ Ls G`. -/
theorem cellA_ls_ge_six_of_ua_ext (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u a : V) (huz : G.Adj u z) (hdz1 : G.degree z = 1)
    (C1 : Finset V) (hC1eq : C1 = (Finset.univ.erase u).erase z)
    (hau : G.Adj a u) (haC1 : a ∈ C1)
    (h6 : 6 ≤ ((G.neighborFinset u ∩ C1).erase a ∪ {z} ∪ (G.neighborFinset a ∩ C1)).card) :
    (6 : ℝ) ≤ Ls G := by
  have hzC1 : z ∉ C1 := by
    rw [hC1eq]; intro h; exact (Finset.mem_erase.mp h).1 rfl
  have huC1 : u ∉ C1 := by
    rw [hC1eq]; intro h; exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have ha_ne_z : a ≠ z := fun h => hzC1 (h ▸ haC1)
  have hsub : ((G.neighborFinset u ∩ C1).erase a ∪ {z} ∪ (G.neighborFinset a ∩ C1))
      ⊆ Finset.univ.filter (fun v : V =>
          v ∉ ({u, a} : Finset V) ∧ ∃ x ∈ ({u, a} : Finset V), G.Adj x v) := by
    intro v hv
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ v, ?_, ?_⟩
    · intro hmem
      rcases Finset.mem_insert.mp hmem with hvu | hva
      · rw [hvu] at hv
        rcases Finset.mem_union.mp hv with hv' | hv'
        · rcases Finset.mem_union.mp hv' with hvA | hvz
          · exact G.loopless.irrefl u
              ((G.mem_neighborFinset u u).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hvA).2).1)
          · exact huz.ne (Finset.mem_singleton.mp hvz)
        · exact huC1 (Finset.mem_inter.mp hv').2
      · rw [Finset.mem_singleton.mp hva] at hv
        rcases Finset.mem_union.mp hv with hv' | hv'
        · rcases Finset.mem_union.mp hv' with hvA | hvz
          · exact (Finset.mem_erase.mp hvA).1 rfl
          · exact ha_ne_z (Finset.mem_singleton.mp hvz)
        · exact G.loopless.irrefl a
            ((G.mem_neighborFinset a a).mp (Finset.mem_inter.mp hv').1)
    · rcases Finset.mem_union.mp hv with hv' | hv'
      · rcases Finset.mem_union.mp hv' with hvA | hvz
        · exact ⟨u, Finset.mem_insert_self u _,
            (G.mem_neighborFinset u v).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hvA).2).1⟩
        · rw [Finset.mem_singleton.mp hvz]
          exact ⟨u, Finset.mem_insert_self u _, huz⟩
      · exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_singleton_self a),
          (G.mem_neighborFinset a v).mp (Finset.mem_inter.mp hv').1⟩
  have h6' : 6 ≤ (Finset.univ.filter (fun v : V =>
      v ∉ ({u, a} : Finset V) ∧ ∃ x ∈ ({u, a} : Finset V), G.Adj x v)).card :=
    le_trans h6 (Finset.card_le_card hsub)
  have hne : ({u, a} : Finset V).Nonempty := ⟨u, Finset.mem_insert_self u _⟩
  have hconn : (G.induce (({u, a} : Finset V) : Set V)).Connected := by
    haveI : Nonempty (({u, a} : Finset V) : Set V) := ⟨⟨u, by simp⟩⟩
    refine SimpleGraph.Connected.mk fun x y => ?_
    by_cases hxy : x = y
    · subst hxy; exact ⟨Walk.nil⟩
    · have hx : x.1 = u ∨ x.1 = a := by simpa using x.2
      have hy : y.1 = u ∨ y.1 = a := by simpa using y.2
      have hadj : (G.induce (({u, a} : Finset V) : Set V)).Adj x y := by
        change G.Adj x.1 y.1
        rcases hx with hx' | hx' <;> rcases hy with hy' | hy'
        · exact absurd (Subtype.ext (by rw [hx', hy'])) hxy
        · rw [hx', hy']; exact hau.symm
        · rw [hx', hy']; exact hau
        · exact absurd (Subtype.ext (by rw [hx', hy'])) hxy
      exact ⟨Walk.cons hadj Walk.nil⟩
  exact ls_ge_six_of_ext_nbrs G hConn {u, a} hne hconn h6'

/-- **Sharpened Kleitman–West threshold**: `20 ≤ n + 2·deg u` (instead of `21`) already
forces `6 ≤ Ls G` (the rooted bound gives `n + 2d + 1 ≤ 4L`, and `21 ≤ 4L` forces `L ≥ 6`). -/
theorem cellA_ls_ge_six_of_n_plus_2du20 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : G.Adj u z)
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (h20 : 20 ≤ Fintype.card V + 2 * G.degree u) : (6 : ℝ) ≤ Ls G := by
  have hu : u ≠ z := huz.ne
  have hd3 : 3 ≤ G.degree u := hrest u hu
  have hmin_out : ∀ v : V, v ≠ u → ¬ G.Adj u v → 3 ≤ G.degree v := fun v _ hnot =>
    hrest v (fun hzv => hnot (hzv.symm ▸ huz))
  obtain ⟨L, hL, h1 | ⟨h2, h3⟩⟩ :=
    kw3_leaf_bound_root G hConn u (d := G.degree u) hd3 le_rfl hmin_out
  · have hL6 : 6 ≤ L := by omega
    exact (show (6 : ℝ) ≤ (L : ℝ) by exact_mod_cast hL6).trans hL
  · have hL6 : 6 ≤ L := by omega
    exact (show (6 : ℝ) ≤ (L : ℝ) by exact_mod_cast hL6).trans hL

/-- Cell-(A) `h16`-form of the sharpened bound: `16 ≤ |C1| + 2|A|` forces `6 ≤ Ls G`. -/
theorem cellA_ls_ge_six_of_highA16 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : G.Adj u z)
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (C1 : Finset V) (hC1eq : C1 = (Finset.univ.erase u).erase z)
    (h16 : 16 ≤ C1.card + 2 * (G.neighborFinset u ∩ C1).card) : (6 : ℝ) ≤ Ls G := by
  obtain ⟨hcardV, hdu⟩ := cellA_card_rel G z u huz C1 hC1eq
  exact cellA_ls_ge_six_of_n_plus_2du20 G hConn z u huz hrest (by omega)

end WOWII190
