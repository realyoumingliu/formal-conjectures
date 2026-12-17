import WOWII190.JoinTough

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Connected Dominating Set Absorption & Hoa e-Cancellation Engine (0 sorry) -/

/-- Every nonempty connected finset `D` has a spanning subtree `T` of `G` with `T.verts = D`. -/
lemma exists_spanning_tree_of_connected_finset (G : SimpleGraph V)
    (D : Finset V) (hDne : D.Nonempty) (hDconn : (G.induce (D : Set V)).Connected) :
    ∃ T : Subgraph G, IsTree T.coe ∧ T.verts = (D : Set V) := by
  obtain ⟨d0, hd0⟩ := hDne
  let T0 : Subgraph G :=
    { verts := {d0}
      Adj := fun _ _ => False
      adj_sub := fun h => False.elim h
      edge_vert := fun h => False.elim h
      symm := ⟨fun _ _ h => False.elim h⟩ }
  have hT0 : IsTree T0.coe := by
    haveI : Nonempty T0.verts := ⟨⟨d0, rfl⟩⟩
    refine ⟨SimpleGraph.Connected.mk fun a b => ?_, fun _ p hp => ?_⟩
    · have ha : a = ⟨d0, rfl⟩ := Subtype.ext a.2
      have hb : b = ⟨d0, rfl⟩ := Subtype.ext b.2
      rw [ha, hb]
    · cases p with
      | nil => exact absurd hp.three_le_length (by simp)
      | cons hadj _ => exact False.elim hadj
  have hstep : ∀ (k : ℕ) (T : Subgraph G), IsTree T.coe → T.verts ⊆ (D : Set V) →
      T.verts.Nonempty → D.card - T.verts.toFinset.card ≤ k →
      ∃ T' : Subgraph G, IsTree T'.coe ∧ T'.verts = (D : Set V) := by
    intro k
    induction k with
    | zero =>
      intro T hT hsub _ hk
      have hsubF : T.verts.toFinset ⊆ D := fun v hv => hsub (Set.mem_toFinset.mp hv)
      have heqF : T.verts.toFinset = D :=
        Finset.eq_of_subset_of_card_le hsubF (by omega)
      refine ⟨T, hT, ?_⟩
      ext v; rw [← Set.mem_toFinset, heqF, Finset.mem_coe]
    | succ k ih =>
      intro T hT hsub hTne hk
      by_cases hall : D ⊆ T.verts.toFinset
      · refine ⟨T, hT, ?_⟩
        ext v; constructor
        · intro hv; exact hsub hv
        · intro hv; exact Set.mem_toFinset.mp (hall hv)
      · rw [Finset.not_subset] at hall
        obtain ⟨y0, hy0D, hy0not⟩ := hall
        have hy0T : y0 ∉ T.verts := fun h => hy0not (Set.mem_toFinset.mpr h)
        obtain ⟨x0, hx0T⟩ := hTne
        have hx0D : x0 ∈ D := hsub hx0T
        obtain ⟨p0⟩ := hDconn ⟨x0, hx0D⟩ ⟨y0, hy0D⟩
        have hex_edge : ∀ {a b : (D : Set V)} (p : (G.induce (D : Set V)).Walk a b),
            a.1 ∈ T.verts → b.1 ∉ T.verts →
            ∃ x ∈ T.verts, ∃ y ∈ D, y ∉ T.verts ∧ G.Adj x y := by
          intro a b p
          induction p with
          | nil => intro ha hb; exact absurd ha hb
          | @cons u w z hadj rest ihp =>
            intro hu hz
            by_cases hwT : w.1 ∈ T.verts
            · exact ihp hwT hz
            · exact ⟨u.1, hu, w.1, w.2, hwT, hadj⟩
        obtain ⟨x, hxT, y, hyD, hyT, hxy⟩ := hex_edge p0 hx0T hy0T
        let T1 := addLeafSub T y x hxT hxy.symm
        have hT1 : IsTree T1.coe := isTree_addLeafSub G T hT y x hyT hxT hxy.symm
        have hsub1 : T1.verts ⊆ (D : Set V) := by
          intro v hv
          rcases hv with rfl | hvT
          · exact hyD
          · exact hsub hvT
        have hcard1 : T1.verts.toFinset.card = T.verts.toFinset.card + 1 := by
          have heq : T1.verts.toFinset = insert y T.verts.toFinset := by
            ext v; simp [T1, addLeafSub]
          rw [heq, Finset.card_insert_of_notMem (fun h => hyT (Set.mem_toFinset.mp h))]
        exact ih T1 hT1 hsub1 ⟨x, Or.inr hxT⟩ (by omega)
  exact hstep D.card T0 hT0 (fun v hv => by rw [Set.mem_singleton_iff.mp hv]; exact hd0)
    ⟨d0, rfl⟩ (Nat.sub_le _ _)

/-- **Connected Dominating Set Absorption Lemma (`cds_absorption`)** (0 sorry):
If `D : Finset V` is nonempty and induces a connected subgraph of `G`, and
`R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)`,
then `Ls G ≥ n - |D| - |R|`. -/
theorem cds_absorption (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (D : Finset V) (hDne : D.Nonempty) (hDconn : (G.induce (D : Set V)).Connected) :
    ((Fintype.card V - D.card -
        ((Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)).card : ℕ) : ℝ) ≤ Ls G := by
  let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
  let N1 := (Finset.univ \ D).filter (fun v => ∃ u ∈ D, G.Adj u v)
  have hN1_card : N1.card = Fintype.card V - D.card - R.card := by
    have hdisj1 : Disjoint N1 R := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨u, huD, huv⟩ := (Finset.mem_filter.mp hv1).2
      exact (Finset.mem_filter.mp hv2).2 u huD huv
    have hunion1 : N1 ∪ R = Finset.univ \ D := by
      ext v; simp only [N1, R, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hv
        by_cases hex : ∃ u ∈ D, G.Adj u v
        · exact Or.inl ⟨hv, hex⟩
        · push Not at hex; exact Or.inr ⟨hv, hex⟩
    have h1 := Finset.card_union_of_disjoint hdisj1
    rw [hunion1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ] at h1
    omega
  obtain ⟨TD, hTD, hTDverts⟩ := exists_spanning_tree_of_connected_finset G D hDne hDconn
  have hattach : ∀ (S : Finset V), S ⊆ N1 →
      ∃ T : Subgraph G, IsTree T.coe ∧ T.verts = (D : Set V) ∪ (S : Set V) ∧
        ∀ w ∈ S, T.degree w = 1 := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      exact ⟨TD, hTD, by simp [hTDverts], fun _ h => absurd h (Finset.notMem_empty _)⟩
    | @insert w S hw ih =>
      intro hsub
      obtain ⟨T, hT, hTverts, hTdeg⟩ := ih (Finset.Subset.trans (Finset.subset_insert w S) hsub)
      have hwN1 : w ∈ N1 := hsub (Finset.mem_insert_self w S)
      have hwD : w ∉ D := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwN1).1).2
      obtain ⟨u, huD, huw⟩ := (Finset.mem_filter.mp hwN1).2
      have huT : u ∈ T.verts := by rw [hTverts]; exact Or.inl huD
      have hwT : w ∉ T.verts := by
        rw [hTverts]; rintro (h1 | h2)
        · exact hwD h1
        · exact hw h2
      let T' := addStarSub T u huT {w} (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact huw)
      have hdisj : ∀ z ∈ ({w} : Finset V), z ∉ T.verts := fun z hz => by
        rw [Finset.mem_singleton.mp hz]; exact hwT
      have hadj : ∀ z ∈ ({w} : Finset V), G.Adj u z := fun z hz => by
        rw [Finset.mem_singleton.mp hz]; exact huw
      refine ⟨T', isTree_addStarSub G T hT u huT {w} hdisj hadj, ?_, ?_⟩
      · ext v; simp only [T', addStarSub, hTverts, Set.mem_union, Finset.mem_coe,
          Finset.mem_insert, Finset.mem_singleton]; tauto
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzS
        · exact addStarSub_degree_new G T u huT {z} hdisj hadj (Finset.mem_singleton_self z)
        · have hzT : z ∈ T.verts := by rw [hTverts]; exact Or.inr hzS
          have hzu : z ≠ u := fun h => by
            subst h
            have hzN1 := hsub (Finset.mem_insert_of_mem hzS)
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hzN1).1).2 huD
          rw [addStarSub_degree_other G T u huT {w} hdisj hadj hzT hzu]
          exact hTdeg z hzS
  obtain ⟨T1, hT1, hT1verts, hT1deg⟩ := hattach N1 (Finset.Subset.refl N1)
  have hN1_sub : N1 ⊆ leafFinset T1 := by
    intro w hw
    rw [leafFinset, Finset.mem_filter, Set.mem_toFinset]
    exact ⟨by rw [hT1verts]; exact Or.inr hw, hT1deg w hw⟩
  have hle : N1.card ≤ (leafFinset T1).card := Finset.card_le_card hN1_sub
  rw [← hN1_card]
  exact (show (N1.card : ℝ) ≤ ((leafFinset T1).card : ℝ) by exact_mod_cast hle).trans
    (ls_ge_leaves_of_subtree G hG T1 hT1)

omit [Fintype V] in
/-- Helper: if `∀ u ∈ U, G.Adj b1 u`, then `insert b1 U` is connected. -/
lemma connected_insert_star (G : SimpleGraph V) (b1 : V) (U : Finset V)
    (hU : ∀ u ∈ U, G.Adj b1 u) :
    (G.induce ((insert b1 U : Finset V) : Set V)).Connected := by
  have hb1 : b1 ∈ (insert b1 U : Finset V) := Finset.mem_insert_self b1 U
  haveI : Nonempty ((insert b1 U : Finset V) : Set V) := ⟨⟨b1, hb1⟩⟩
  have hreach_b1 : ∀ x : ((insert b1 U : Finset V) : Set V),
      (G.induce ((insert b1 U : Finset V) : Set V)).Reachable ⟨b1, hb1⟩ x := by
    rintro ⟨v, hv⟩
    rcases Finset.mem_insert.mp hv with rfl | hvU
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (hU v hvU)
  exact SimpleGraph.Connected.mk fun a b => (hreach_b1 a).symm.trans (hreach_b1 b)

omit [Fintype V] in
/-- Helper: if `D0` is connected and `x` has a neighbor in `D0`, then `insert x D0` is connected. -/
lemma connected_insert_of_adj (G : SimpleGraph V) (D0 : Finset V)
    (hconn : (G.induce (D0 : Set V)).Connected) (x : V) (u : V) (hu : u ∈ D0) (hux : G.Adj u x) :
    (G.induce ((insert x D0 : Finset V) : Set V)).Connected := by
  haveI : Nonempty ((insert x D0 : Finset V) : Set V) := ⟨⟨x, Finset.mem_insert_self x D0⟩⟩
  let H1 := G.induce ((insert x D0 : Finset V) : Set V)
  have hlift : ∀ a b : (D0 : Set V),
      H1.Reachable ⟨a.1, Finset.mem_insert_of_mem a.2⟩ ⟨b.1, Finset.mem_insert_of_mem b.2⟩ := by
    intro a b
    obtain ⟨p⟩ := hconn a b
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons p1 p2 p3 hadj _ ih =>
      have h12 : H1.Adj ⟨p1.1, Finset.mem_insert_of_mem p1.2⟩ ⟨p2.1, Finset.mem_insert_of_mem p2.2⟩ := hadj
      exact (SimpleGraph.Adj.reachable h12).trans ih
  have hu_reach_x : H1.Reachable ⟨u, Finset.mem_insert_of_mem hu⟩ ⟨x, Finset.mem_insert_self x D0⟩ :=
    SimpleGraph.Adj.reachable hux
  have hto_u : ∀ a : ((insert x D0 : Finset V) : Set V),
      H1.Reachable a ⟨u, Finset.mem_insert_of_mem hu⟩ := by
    rintro ⟨v, hv⟩
    rcases Finset.mem_insert.mp hv with rfl | hvD
    · exact hu_reach_x.symm
    · exact hlift ⟨v, hvD⟩ ⟨u, hu⟩
  exact SimpleGraph.Connected.mk fun a b => (hto_u a).trans (hto_u b).symm

omit [Fintype V] in
/-- Helper: attaching a walk `p : G.Walk x u` onto a connected finset `D0` (with `u ∈ D0`)
yields a connected finset `D0 ∪ p.support.toFinset`. -/
lemma connected_union_walk_support (G : SimpleGraph V) (D0 : Finset V)
    (hconn : (G.induce (D0 : Set V)).Connected) {x u : V} (p : G.Walk x u) (hu : u ∈ D0) :
    (G.induce ((D0 ∪ p.support.toFinset : Finset V) : Set V)).Connected := by
  induction p with
  | @nil w =>
    have heq : D0 ∪ (SimpleGraph.Walk.nil : G.Walk w w).support.toFinset = D0 := by
      ext v; simp only [SimpleGraph.Walk.support_nil, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false, or_iff_left_iff_imp]
      rintro rfl; exact hu
    rw [heq]; exact hconn
  | @cons a b c hadj rest ih =>
    have hconn1 := ih hu
    have hb_in : b ∈ D0 ∪ rest.support.toFinset :=
      Finset.mem_union_right _ (List.mem_toFinset.mpr rest.start_mem_support)
    have hconn2 := connected_insert_of_adj G (D0 ∪ rest.support.toFinset) hconn1 a b hb_in hadj.symm
    have heq : insert a (D0 ∪ rest.support.toFinset) =
        D0 ∪ (SimpleGraph.Walk.cons hadj rest).support.toFinset := by
      ext v; simp [SimpleGraph.Walk.support_cons, Finset.mem_insert, Finset.mem_union, List.mem_toFinset]
    rwa [← heq]

omit [Fintype V] [DecidableEq V] in
/-- Splitting a walk `p : G.Walk x u` at index `i ≤ p.length` into prefix of length `i` and suffix of length `p.length - i`. -/
lemma walk_split_at (G : SimpleGraph V) {x u : V} (p : G.Walk x u) :
    ∀ i ≤ p.length,
      (∃ p1 : G.Walk x (p.getVert i), p1.length = i) ∧
      (∃ p2 : G.Walk (p.getVert i) u, p2.length = p.length - i) := by
  induction p with
  | nil =>
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact ⟨⟨SimpleGraph.Walk.nil, rfl⟩, ⟨SimpleGraph.Walk.nil, rfl⟩⟩
  | @cons a b c hadj rest ih =>
    intro i hi
    cases i with
    | zero =>
      exact ⟨⟨SimpleGraph.Walk.nil, rfl⟩, ⟨SimpleGraph.Walk.cons hadj rest, by simp⟩⟩
    | succ k =>
      simp only [SimpleGraph.Walk.length_cons] at hi
      obtain ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩ := ih k (by omega)
      refine ⟨⟨SimpleGraph.Walk.cons hadj p1, by simp [hp1]⟩, ⟨p2, by simp [hp2]⟩⟩

omit [DecidableEq V] in
/-- **Hoa + `x₀`-Split + `e`-Cancellation Master Theorem (`hoa_e_cancellation_ls_ge_two_s`)** (0 sorry):
Given connected `G` with `δ(G) ≥ s ≥ 4`, `n = 2s + Δ` (`6 ≤ Δ`), and a Hoa witness `(W, S_W)`:
- `W` nonempty independent, `Disjoint W S_W`, `∀ w ∈ W, N(w) ⊆ S_W`,
- `s + 7 ≤ |W| + Δ`, `|S_W| = s + a` with `Δ - 4 + a < s`,
- and `∃ u` with `a + 1 ≤ u`, `u + a + 1 ≤ Δ`, and
  `(2 * Δ - 7 - a) * C(Δ - 4 + a, u) < (Δ - u - a) * C(s, u)`,
then **`(2 * s : ℝ) ≤ Ls G`**! (0 sorry, pure `[propext, Classical.choice, Quot.sound]`) -/
theorem hoa_e_cancellation_ls_ge_two_s (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {s Δ : ℕ} (hs : 4 ≤ s) (hΔ : 6 ≤ Δ)
    (hmin : ∀ v : V, s ≤ G.degree v)
    (hn : Fintype.card V = 2 * s + Δ)
    (W S_W : Finset V) (hWne : W.Nonempty) (hWSW_disj : Disjoint W S_W)
    (hW_nbr : ∀ w ∈ W, G.neighborFinset w ⊆ S_W)
    (hW_card : s + 7 ≤ W.card + Δ)
    (hwin : Δ - 4 + (S_W.card - s) < s)
    (hbinom : ∃ u : ℕ, (S_W.card - s) + 1 ≤ u ∧ u + (S_W.card - s) + 1 ≤ Δ ∧
      (2 * Δ - 7 - (S_W.card - s)) * Nat.choose (Δ - 4 + (S_W.card - s)) u <
        (Δ - u - (S_W.card - s)) * Nat.choose s u) :
    (2 * s : ℝ) ≤ Ls G := by
  classical
  obtain ⟨b1, hb1W⟩ := hWne
  let Nb1 := G.neighborFinset b1
  have hNb1_sub : Nb1 ⊆ S_W := hW_nbr b1 hb1W
  have hNb1_card : s ≤ Nb1.card := by
    change s ≤ (G.neighborFinset b1).card
    rw [G.card_neighborFinset_eq_degree]; exact hmin b1
  have hSW_lo : s ≤ S_W.card := hNb1_card.trans (Finset.card_le_card hNb1_sub)
  let a := S_W.card - s
  let e := Nb1.card - s
  have he_le_a : e ≤ a := by
    have := Finset.card_le_card hNb1_sub; omega
  have ha_lt_s : a < s := by omega
  let M := S_W \ Nb1
  have hM_card : M.card = a - e := by
    dsimp [M]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNb1_sub]; omega
  let T := Finset.univ \ (W ∪ S_W)
  have hT_card : T.card = 2 * s + Δ - W.card - S_W.card := by
    dsimp [T]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Finset.card_union_of_disjoint hWSW_disj, hn]
    omega
  have hTM_disj : Disjoint T M := by
    rw [Finset.disjoint_left]
    intro v hvT hvM
    exact (Finset.mem_sdiff.mp hvT).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hvM).1)
  have hTM_card : (T ∪ M).card ≤ 2 * Δ - 7 - e := by
    rw [Finset.card_union_of_disjoint hTM_disj, hT_card, hM_card]
    have hWSW_le : W.card + S_W.card ≤ 2 * s + Δ := by
      have := Finset.card_le_univ (W ∪ S_W)
      rwa [Finset.card_union_of_disjoint hWSW_disj, hn] at this
    omega
  have hT_card_le : T.card ≤ 2 * Δ - 7 - a := by
    rw [hT_card]
    have hWSW_le : W.card + S_W.card ≤ 2 * s + Δ := by
      have := Finset.card_le_univ (W ∪ S_W)
      rwa [Finset.card_union_of_disjoint hWSW_disj, hn] at this
    omega
  have hW_hit : ∀ (U : Finset V), U ⊆ Nb1 → a + 1 ≤ U.card →
      ∀ w ∈ W, ∃ u ∈ U, G.Adj u w := by
    intro U hUsub hUcard w hwW
    by_contra hno; push Not at hno
    have hsub : G.neighborFinset w ⊆ S_W \ U := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨hW_nbr w hwW hx, fun hxU => hno x hxU ((G.mem_neighborFinset w x).mp hx).symm⟩
    have hle := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, Finset.card_sdiff,
        Finset.inter_eq_left.mpr (hUsub.trans hNb1_sub)] at hle
    have := hmin w; omega
  have hW_adj_Nb1 : ∀ w ∈ W, ∃ u ∈ Nb1, G.Adj w u := by
    intro w hwW
    obtain ⟨u, hu, huw⟩ := hW_hit Nb1 (Finset.Subset.refl Nb1) (by omega) w hwW
    exact ⟨u, hu, huw.symm⟩
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := by
    intro x hxT w hwW hxw
    have hxSW : x ∈ S_W := hW_nbr w hwW ((G.mem_neighborFinset w x).mpr hxw.symm)
    exact (Finset.mem_sdiff.mp hxT).2 (Finset.mem_union_right _ hxSW)
  have hR_sub_TM : ∀ (D U : Finset V), U ⊆ Nb1 → a + 1 ≤ U.card → insert b1 U ⊆ D →
      (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v) ⊆ T ∪ M := by
    intro D U hUsub hUcard hsubD v hv
    have hvno : ∀ u ∈ D, ¬ G.Adj u v := (Finset.mem_filter.mp hv).2
    by_cases hvW : v ∈ W
    · exfalso
      obtain ⟨u, huU, huv⟩ := hW_hit U hUsub hUcard v hvW
      exact hvno u (hsubD (Finset.mem_insert_of_mem huU)) huv
    · by_cases hvSW : v ∈ S_W
      · by_cases hvNb1 : v ∈ Nb1
        · exfalso
          exact hvno b1 (hsubD (Finset.mem_insert_self b1 U)) ((G.mem_neighborFinset b1 v).mp hvNb1)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNb1⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h =>
          (Finset.mem_union.mp h).elim hvW hvSW⟩)
  have hex_U_with : ∀ u0 ∈ Nb1, ∃ U : Finset V, U ⊆ Nb1 ∧ u0 ∈ U ∧ U.card = a + 1 := by
    intro u0 hu0
    have hcard_er : a ≤ (Nb1.erase u0).card := by
      rw [Finset.card_erase_of_mem hu0]; omega
    obtain ⟨U0, hU0sub, hU0card⟩ := Finset.exists_subset_card_eq hcard_er
    have hu0not : u0 ∉ U0 := fun h => (Finset.mem_erase.mp (hU0sub h)).1 rfl
    refine ⟨insert u0 U0, ?_, Finset.mem_insert_self u0 U0, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hu0
      · exact (Finset.mem_erase.mp (hU0sub hx')).2
    · rw [Finset.card_insert_of_notMem hu0not, hU0card]
  by_cases hCase2 : ∃ x0 ∈ T, Δ - 3 + a - e ≤ ((G.neighborFinset x0) ∩ (T ∪ M)).card
  · obtain ⟨x0, hx0T, hx0deg⟩ := hCase2
    by_cases hAdjNb1 : ∃ u0 ∈ Nb1, G.Adj x0 u0
    · obtain ⟨u0, hu0, hx0u0⟩ := hAdjNb1
      obtain ⟨U, hUsub, hu0U, hUcard⟩ := hex_U_with u0 hu0
      let D := insert x0 (insert b1 U)
      have hb1_not_U : b1 ∉ U := fun h =>
        G.loopless.irrefl b1 ((G.mem_neighborFinset b1 b1).mp (hUsub h))
      have hx0_not_b1U : x0 ∉ insert b1 U := by
        intro h
        rcases Finset.mem_insert.mp h with rfl | hx0U
        · exact (Finset.mem_sdiff.mp hx0T).2 (Finset.mem_union_left _ hb1W)
        · exact (Finset.mem_sdiff.mp hx0T).2 (Finset.mem_union_right _ (hNb1_sub (hUsub hx0U)))
      have hD_card : D.card = a + 3 := by
        dsimp [D]
        rw [Finset.card_insert_of_notMem hx0_not_b1U, Finset.card_insert_of_notMem hb1_not_U, hUcard]
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_of_adj G (insert b1 U)
          (connected_insert_star G b1 U fun u hu => (G.mem_neighborFinset b1 u).mp (hUsub hu))
          x0 u0 (Finset.mem_insert_of_mem hu0U) hx0u0.symm
      let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
      let Cov := insert x0 ((G.neighborFinset x0) ∩ (T ∪ M))
      have hCov_sub : Cov ⊆ T ∪ M := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact Finset.mem_union_left _ hx0T
        · exact (Finset.mem_inter.mp hv').2
      have hCov_card : Δ - 2 + a - e ≤ Cov.card := by
        have hx0notN : x0 ∉ (G.neighborFinset x0) ∩ (T ∪ M) := fun h =>
          G.loopless.irrefl x0 ((G.mem_neighborFinset x0 x0).mp (Finset.mem_inter.mp h).1)
        dsimp [Cov]; rw [Finset.card_insert_of_notMem hx0notN]; omega
      have hR_sub : R ⊆ (T ∪ M) \ Cov := by
        intro v hv
        refine Finset.mem_sdiff.mpr ⟨hR_sub_TM D U hUsub (by omega) (Finset.subset_insert _ _) hv, ?_⟩
        intro hvCov
        rcases Finset.mem_insert.mp hvCov with rfl | hvN
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 (Finset.mem_insert_self _ _)
        · exact (Finset.mem_filter.mp hv).2 x0 (Finset.mem_insert_self _ _)
            ((G.mem_neighborFinset x0 v).mp (Finset.mem_inter.mp hvN).1)
      have hR_card : R.card ≤ (T ∪ M).card - Cov.card := by
        have := Finset.card_le_card hR_sub
        rwa [Finset.card_sdiff, Finset.inter_eq_left.mpr hCov_sub] at this
      have hDR : D.card + R.card ≤ Δ := by omega
      have habs := cds_absorption G hG D ⟨x0, Finset.mem_insert_self _ _⟩ hD_conn
      have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs
    · push Not at hAdjNb1
      have hx0_all_TM : G.neighborFinset x0 ⊆ T ∪ M := by
        intro w hw
        have hxw : G.Adj x0 w := (G.mem_neighborFinset x0 w).mp hw
        by_cases hwW : w ∈ W
        · exact absurd hxw (hT_no_W x0 hx0T w hwW)
        · by_cases hwSW : w ∈ S_W
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwSW, fun h => hAdjNb1 w h hxw⟩)
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun h =>
              (Finset.mem_union.mp h).elim hwW hwSW⟩)
      let Q (ℓ : ℕ) : Prop := ∃ u ∈ Nb1, ∃ p : G.Walk x0 u, p.length = ℓ
      have hQex : ∃ ℓ, Q ℓ := by
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < Nb1.card)
        obtain ⟨p⟩ := hG x0 u
        exact ⟨p.length, u, hu, p, rfl⟩
      let ℓ := Nat.find hQex
      obtain ⟨u0, hu0, p, hplen⟩ := Nat.find_spec hQex
      have hQmin : ∀ ℓ' < ℓ, ¬ Q ℓ' := fun ℓ' hlt => Nat.find_min hQex hlt
      have hℓ_ge2 : 2 ≤ ℓ := by
        cases p with
        | nil => exact absurd (hNb1_sub hu0) (fun h => (Finset.mem_sdiff.mp hx0T).2 (Finset.mem_union_right _ h))
        | @cons _ w _ hadj rest =>
          cases rest with
          | nil => exact absurd hadj (hAdjNb1 _ hu0)
          | cons _ _ => simp at hplen; omega
      obtain ⟨U, hUsub, hu0U, hUcard⟩ := hex_U_with u0 hu0
      let D0 := insert b1 U
      have hD0_conn : (G.induce (D0 : Set V)).Connected :=
        connected_insert_star G b1 U fun u hu => (G.mem_neighborFinset b1 u).mp (hUsub hu)
      have hb1_not_U : b1 ∉ U := fun h =>
        G.loopless.irrefl b1 ((G.mem_neighborFinset b1 b1).mp (hUsub h))
      have hD0_card : D0.card = a + 2 := by
        dsimp [D0]; rw [Finset.card_insert_of_notMem hb1_not_U, hUcard]
      let D := D0 ∪ p.support.toFinset
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_union_walk_support G D0 hD0_conn p (Finset.mem_insert_of_mem hu0U)
      have hD_card : D.card ≤ a + 2 + ℓ := by
        have hlen_sup : p.support.toFinset.card ≤ ℓ + 1 := by
          have := List.toFinset_card_le p.support
          rw [SimpleGraph.Walk.length_support, hplen] at this; exact this
        have hu0_both : u0 ∈ D0 ∩ p.support.toFinset :=
          Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hu0U, List.mem_toFinset.mpr p.end_mem_support⟩
        have hpos_int : 1 ≤ (D0 ∩ p.support.toFinset).card := Finset.card_pos.mpr ⟨u0, hu0_both⟩
        have hcu := Finset.card_union_add_card_inter D0 p.support.toFinset
        change (D0 ∪ p.support.toFinset).card ≤ a + 2 + ℓ
        omega
      let extraIdx : Finset (Fin (ℓ + 1)) :=
        Finset.univ.filter (fun i : Fin (ℓ + 1) => 2 ≤ i.1 ∧ i.1 + 2 ≤ ℓ)
      have hextraIdx_card : ℓ - 3 ≤ extraIdx.card := by
        by_cases h3 : ℓ ≤ 3
        · omega
        · have heq : extraIdx.card = ℓ - 3 := by
            let eFin : Fin (ℓ - 3) ↪ Fin (ℓ + 1) :=
              ⟨fun j => ⟨j.1 + 2, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
            have hsub : Finset.univ.map eFin ⊆ extraIdx := by
              intro i hi
              obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [eFin]; omega, by dsimp [eFin]; omega⟩
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at h1
            have hsub2 : extraIdx ⊆ Finset.univ.map eFin := by
              intro i hi
              obtain ⟨_, h2, h3'⟩ := Finset.mem_filter.mp hi
              exact Finset.mem_map.mpr ⟨⟨i.1 - 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [eFin]; omega)⟩
            have h2 := Finset.card_le_card hsub2
            rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at h2
            omega
          omega
      let Extra : Finset V := extraIdx.image (fun i => p.getVert i.1)
      have hgetVert_inj : ∀ i j : Fin (ℓ + 1), p.getVert i.1 = p.getVert j.1 → i = j := by
        intro i j hij
        by_contra hne
        wlog hlt : i.1 < j.1 generalizing i j
        · exact this j i hij.symm (Ne.symm hne) (by omega)
        obtain ⟨⟨p1, hp1⟩, _⟩ := walk_split_at G p i.1 (by omega)
        obtain ⟨_, ⟨p2, hp2⟩⟩ := walk_split_at G p j.1 (by omega)
        let hq : G.Walk x0 u0 := (p1.copy rfl hij).append p2
        have hqlen : hq.length < ℓ := by
          change ((p1.copy rfl hij).append p2).length < ℓ
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy, hp1, hp2, hplen]
          omega
        exact hQmin hq.length hqlen ⟨u0, hu0, hq, rfl⟩
      have hExtra_card : ℓ - 3 ≤ Extra.card := by
        dsimp [Extra]
        rw [Finset.card_image_of_injOn (fun a _ b _ h => hgetVert_inj a b h)]
        exact hextraIdx_card
      have hExtra_props : ∀ v ∈ Extra, v ∈ T ∪ M ∧ v ∈ D ∧ v ∉ insert x0 (G.neighborFinset x0) := by
        intro v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨_, hi2, hi_end⟩ := Finset.mem_filter.mp hi
        have hv_mem_sup : p.getVert i.1 ∈ p.support := SimpleGraph.Walk.getVert_mem_support p i.1
        have hvD : p.getVert i.1 ∈ D := Finset.mem_union_right _ (List.mem_toFinset.mpr hv_mem_sup)
        have hv_not_Nb1 : p.getVert i.1 ∉ Nb1 := by
          intro hNb
          obtain ⟨⟨p1, hp1⟩, _⟩ := walk_split_at G p i.1 (by omega)
          exact hQmin p1.length (by omega) ⟨p.getVert i.1, hNb, p1, rfl⟩
        have hv_not_W : p.getVert i.1 ∉ W := by
          intro hW
          obtain ⟨u', hu'Nb, hadj'⟩ := hW_adj_Nb1 (p.getVert i.1) hW
          obtain ⟨⟨p1, hp1⟩, _⟩ := walk_split_at G p i.1 (by omega)
          let hq : G.Walk x0 u' := p1.append (SimpleGraph.Walk.cons hadj' SimpleGraph.Walk.nil)
          have hqlen : hq.length < ℓ := by
            change (p1.append (SimpleGraph.Walk.cons hadj' SimpleGraph.Walk.nil)).length < ℓ
            rw [SimpleGraph.Walk.length_append, hp1]; simp; omega
          exact hQmin hq.length hqlen ⟨u', hu'Nb, hq, rfl⟩
        have hv_TM : p.getVert i.1 ∈ T ∪ M := by
          by_cases hvSW : p.getVert i.1 ∈ S_W
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hv_not_Nb1⟩)
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
              (Finset.mem_union.mp h).elim hv_not_W hvSW⟩)
        have hv_not_x0N : p.getVert i.1 ∉ insert x0 (G.neighborFinset x0) := by
          intro hmem
          rcases Finset.mem_insert.mp hmem with heq | hN
          · have h0 : p.getVert (0 : Fin (ℓ + 1)).1 = x0 := p.getVert_zero
            have := congrArg Fin.val (hgetVert_inj i ⟨0, by omega⟩ (heq.trans h0.symm))
            dsimp at this; omega
          · have hadj0 : G.Adj x0 (p.getVert i.1) := (G.mem_neighborFinset x0 _).mp hN
            obtain ⟨_, ⟨p2, hp2⟩⟩ := walk_split_at G p i.1 (by omega)
            let hq : G.Walk x0 u0 := SimpleGraph.Walk.cons hadj0 p2
            have hqlen : hq.length < ℓ := by
              change (SimpleGraph.Walk.cons hadj0 p2).length < ℓ
              rw [SimpleGraph.Walk.length_cons, hp2, hplen]; omega
            exact hQmin hq.length hqlen ⟨u0, hu0, hq, rfl⟩
        exact ⟨hv_TM, hvD, hv_not_x0N⟩
      let Cov := insert x0 (G.neighborFinset x0) ∪ Extra
      have hCov_sub : Cov ⊆ T ∪ M := by
        intro v hv
        rcases Finset.mem_union.mp hv with h1 | h2
        · rcases Finset.mem_insert.mp h1 with rfl | hN
          · exact Finset.mem_union_left _ hx0T
          · exact hx0_all_TM hN
        · exact (hExtra_props v h2).1
      have hCov_disj : Disjoint (insert x0 (G.neighborFinset x0)) Extra := by
        rw [Finset.disjoint_right]
        intro v hv; exact (hExtra_props v hv).2.2
      have hCov_card : s + 1 + (ℓ - 3) ≤ Cov.card := by
        dsimp [Cov]
        rw [Finset.card_union_of_disjoint hCov_disj]
        have hx0_notN : x0 ∉ G.neighborFinset x0 := fun h =>
          G.loopless.irrefl x0 ((G.mem_neighborFinset x0 x0).mp h)
        rw [Finset.card_insert_of_notMem hx0_notN, G.card_neighborFinset_eq_degree]
        have := hmin x0; omega
      let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
      have hx0_in_D : x0 ∈ D :=
        Finset.mem_union_right _ (List.mem_toFinset.mpr p.start_mem_support)
      have hR_sub : R ⊆ (T ∪ M) \ Cov := by
        intro v hv
        refine Finset.mem_sdiff.mpr ⟨hR_sub_TM D U hUsub (by omega) Finset.subset_union_left hv, ?_⟩
        intro hvCov
        rcases Finset.mem_union.mp hvCov with h1 | h2
        · rcases Finset.mem_insert.mp h1 with rfl | hN
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 hx0_in_D
          · exact (Finset.mem_filter.mp hv).2 x0 hx0_in_D ((G.mem_neighborFinset x0 v).mp hN)
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 (hExtra_props v h2).2.1
      have hR_card : R.card ≤ (T ∪ M).card - Cov.card := by
        have := Finset.card_le_card hR_sub
        rwa [Finset.card_sdiff, Finset.inter_eq_left.mpr hCov_sub] at this
      have hCov_le_TM : Cov.card ≤ (T ∪ M).card := Finset.card_le_card hCov_sub
      have hDR : D.card + R.card ≤ Δ := by omega
      have habs := cds_absorption G hG D ⟨x0, hx0_in_D⟩ hD_conn
      have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs
  · push Not at hCase2
    obtain ⟨u, hu_lo, hu_hi, hu_ineq⟩ := hbinom
    have hmiss_le : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ Δ - 4 + a := by
      intro x hxT
      have hxTM_lt := hCase2 x hxT
      have hsub_x : G.neighborFinset x ⊆ (Nb1 ∩ G.neighborFinset x) ∪ ((G.neighborFinset x) ∩ (T ∪ M)) := by
        intro w hw
        have hxw : G.Adj x w := (G.mem_neighborFinset x w).mp hw
        by_cases hwNb1 : w ∈ Nb1
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwNb1, hw⟩)
        · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, ?_⟩)
          by_cases hwW : w ∈ W
          · exact absurd hxw (hT_no_W x hxT w hwW)
          · by_cases hwSW : w ∈ S_W
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwSW, hwNb1⟩)
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun h =>
                (Finset.mem_union.mp h).elim hwW hwSW⟩)
      have hle := (Finset.card_le_card hsub_x).trans (Finset.card_union_le _ _)
      rw [G.card_neighborFinset_eq_degree] at hle
      have hdiff : (Nb1 \ G.neighborFinset x).card = Nb1.card - (Nb1 ∩ G.neighborFinset x).card := by
        rw [Finset.card_sdiff, Finset.inter_comm]
      have := hmin x
      omega
    let Pu := Nb1.powersetCard u
    have hPu_card : Pu.card = Nat.choose Nb1.card u := Finset.card_powersetCard u Nb1
    have hchoose_le : Nat.choose s u ≤ Pu.card := by
      rw [hPu_card]; exact Nat.choose_le_choose u hNb1_card
    have hPu_pos : 0 < Pu.card := by
      have hcs_pos : 0 < Nat.choose s u := by
        by_contra h0
        have : Nat.choose s u = 0 := by omega
        rw [this, mul_zero] at hu_ineq; omega
      omega
    let RT (U : Finset V) : Finset V := T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)
    have hsum_eq : ∑ U ∈ Pu, (RT U).card =
        ∑ x ∈ T, ((Nb1 \ G.neighborFinset x).powersetCard u).card := by
      have h1 : ∀ U ∈ Pu, (RT U).card = ∑ x ∈ T, if U ⊆ Nb1 \ G.neighborFinset x then 1 else 0 := by
        intro U hU
        have hUsub : U ⊆ Nb1 := (Finset.mem_powersetCard.mp hU).1
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hiff : (∀ w ∈ U, ¬ G.Adj w x) ↔ U ⊆ Nb1 \ G.neighborFinset x := by
          constructor
          · intro h w hw
            exact Finset.mem_sdiff.mpr ⟨hUsub hw, fun hwx => h w hw ((G.mem_neighborFinset x w).mp hwx).symm⟩
          · intro h w hw hwx
            exact (Finset.mem_sdiff.mp (h hw)).2 ((G.mem_neighborFinset x w).mpr hwx.symm)
        simp [hiff]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h2 : ((Nb1 \ G.neighborFinset x).powersetCard u) =
          Pu.filter (fun U => U ⊆ Nb1 \ G.neighborFinset x) := by
        ext U; simp only [Pu, Finset.mem_powersetCard, Finset.mem_filter]
        constructor
        · rintro ⟨hsub, hcard⟩
          exact ⟨⟨hsub.trans Finset.sdiff_subset, hcard⟩, hsub⟩
        · rintro ⟨⟨_, hcard⟩, hsub⟩
          exact ⟨hsub, hcard⟩
      rw [h2, Finset.card_filter]
    have hsum_lt : ∑ U ∈ Pu, (RT U).card < (Δ - u - a) * Pu.card := by
      rw [hsum_eq]
      have hle1 : ∑ x ∈ T, ((Nb1 \ G.neighborFinset x).powersetCard u).card ≤
          T.card * Nat.choose (Δ - 4 + a) u := by
        calc ∑ x ∈ T, ((Nb1 \ G.neighborFinset x).powersetCard u).card
            = ∑ x ∈ T, Nat.choose (Nb1 \ G.neighborFinset x).card u :=
              Finset.sum_congr rfl fun x _ => Finset.card_powersetCard u _
          _ ≤ ∑ _x ∈ T, Nat.choose (Δ - 4 + a) u :=
              Finset.sum_le_sum fun x hx => Nat.choose_le_choose u (hmiss_le x hx)
          _ = T.card * Nat.choose (Δ - 4 + a) u := by simp
      have hle2 : T.card * Nat.choose (Δ - 4 + a) u ≤ (2 * Δ - 7 - a) * Nat.choose (Δ - 4 + a) u :=
        Nat.mul_le_mul_right _ hT_card_le
      have hle3 : (Δ - u - a) * Nat.choose s u ≤ (Δ - u - a) * Pu.card :=
        Nat.mul_le_mul_left _ hchoose_le
      exact lt_of_le_of_lt (hle1.trans hle2) (lt_of_lt_of_le hu_ineq hle3)
    have hex_U : ∃ U ∈ Pu, (RT U).card < Δ - u - a := by
      by_contra hall; push Not at hall
      have hge : (Δ - u - a) * Pu.card ≤ ∑ U ∈ Pu, (RT U).card := by
        calc (Δ - u - a) * Pu.card
            = ∑ _U ∈ Pu, (Δ - u - a) := by simp [mul_comm]
          _ ≤ ∑ U ∈ Pu, (RT U).card := Finset.sum_le_sum hall
      omega
    obtain ⟨U, hUPu, hRT_lt⟩ := hex_U
    obtain ⟨hUsub, hUcard⟩ := Finset.mem_powersetCard.mp hUPu
    let D := insert b1 U
    have hb1_not_U : b1 ∉ U := fun h =>
      G.loopless.irrefl b1 ((G.mem_neighborFinset b1 b1).mp (hUsub h))
    have hD_card : D.card = u + 1 := by
      dsimp [D]; rw [Finset.card_insert_of_notMem hb1_not_U, hUcard]
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_star G b1 U fun w hw => (G.mem_neighborFinset b1 w).mp (hUsub hw)
    let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
    have hR_sub : R ⊆ M ∪ RT U := by
      intro v hv
      have hTM := hR_sub_TM D U hUsub (by omega) (Finset.Subset.refl D) hv
      rcases Finset.mem_union.mp hTM with hvT | hvM
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvT, fun w hw =>
          (Finset.mem_filter.mp hv).2 w (Finset.mem_insert_of_mem hw)⟩)
      · exact Finset.mem_union_left _ hvM
    have hR_card : R.card ≤ M.card + (RT U).card :=
      (Finset.card_le_card hR_sub).trans (Finset.card_union_le _ _)
    have hDR : D.card + R.card ≤ Δ := by omega
    have habs := cds_absorption G hG D ⟨b1, Finset.mem_insert_self _ _⟩ hD_conn
    have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
    exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs

end WOWII190
