import WOWII190.R39_S4_K1_NoCN10_YHam

/-!
# `R39_S4_K1_NoCN10.lean` — Unconditional closure of `{4,8}`, `{4,9}`, `{4,10}`, `{5,9}` (`S4_E1_6Cells = 0`)

Main results (0 sorry, no `native_decide`, axioms ⊆ `{propext, Classical.choice, Quot.sound}`):

1. `nc10_X_dom_by_uz_4` / `nc10_X_dom_by_uz_plus1_5` — when `|X| = 4`, `{u, z}` already dominates
   all of `X`; when `|X| = 5`, `{u, z, x₁}` dominates all of `X` for any `{u, z}`-anchor `x₁ ∈ X`.
2. `nc10_connected_of_hLs_48_49_410` — in `{4,8}`, `{4,9}`, `{4,10}` under `Ls G < 8`, `Y` must
   induce a connected graph.
3. `nc10_y8_2cds_or_hamPath_deg3` — every connected `8`-vertex `δ ≥ 3` fibre `Y` either has a
   `2`-CDS containing a degree-3 vertex, or carries a spanning `8`-path ending at a degree-3
   vertex, or carries a Hamiltonian `8`-cycle.
4. `nc10_Y_cds_both` — every connected `b`-vertex (`8 ≤ b ≤ 10`) `δ ≥ 3` fibre `Y` (`deg ≥ 4`
   outside `Au ∪ Az`) with disjoint nonempty `Au, Az ⊆ Y` has a connected dominating set
   `D_Y ⊆ Y` of size `≤ b - 4` hitting both `Au` and `Az`.
5. `nc10_Y_single_anchor` — every connected `b`-vertex (`b ∈ {9, 10}`) `δ ≥ 3` fibre `Y` with
   nonempty `A ⊆ Y` has a connected dominating set `D_Y ⊆ Y` of size `≤ b - 5` hitting `A`.
6. `nc10_traceable_4_8_9_10`, `nc10_traceable_59`, `delZ_s4_k1_noCN10_reduced` — completely
   eliminates all remaining `hE1_notuz_rest` cells (`S4_E1_6Cells = 0`).
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Part 0 — Small helpers & budget-extension engine -/

private lemma induce_deg_eq_inter_nc10 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u : (C : Set V)) :
    (G.induce (C : Set V)).degree u = (G.neighborFinset u.1 ∩ C).card := by
  let H := G.induce (C : Set V)
  rw [← H.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
  · intro w hw
    exact mem_inter.mpr ⟨(G.mem_neighborFinset u.1 w.1).mpr ((H.mem_neighborFinset u w).mp hw), w.2⟩
  · intro w1 _ w2 _ h; exact Subtype.ext h
  · intro y hy
    exact ⟨⟨y, (mem_inter.mp hy).2⟩, (H.mem_neighborFinset u ⟨y, (mem_inter.mp hy).2⟩).mpr
      ((G.mem_neighborFinset u.1 y).mp (mem_inter.mp hy).1), rfl⟩

omit [Fintype V] in
private lemma exists_edge_leaving_nc10 (G : SimpleGraph V) (hConn : G.Connected)
    (L : Finset V) {a b : V} (ha : a ∈ L) (hb : b ∉ L) :
    ∃ x ∈ L, ∃ t ∉ L, G.Adj x t := by
  obtain ⟨Wwalk⟩ := hConn a b
  have aux : ∀ {u v : V} (W : G.Walk u v), u ∈ L → v ∉ L → ∃ x ∈ L, ∃ t ∉ L, G.Adj x t := by
    intro u v W; induction W with
    | nil => intro hu hv; exact absurd hu hv
    | @cons u1 v1 w1 hadj _ ih =>
      intro hu1 hw1
      by_cases hv1 : v1 ∈ L
      · exact ih hv1 hw1
      · exact ⟨u1, hu1, v1, hv1, hadj⟩
  exact aux Wwalk ha hb

private lemma isDomSet_of_mem_or_adj_nc10 (G : SimpleGraph V) [DecidableRel G.Adj] {D : Finset V}
    (h : ∀ v : V, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) : IsDomSet G D := fun v => by
  rcases h v with hv | ⟨d, hd, hadj⟩
  · exact ⟨v, hv, Finset.mem_insert_self v _⟩
  · exact ⟨d, hd, Finset.mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hadj.symm)⟩

omit [Fintype V] [DecidableEq V] in
private lemma isConnectedSet_singleton_nc10 (G : SimpleGraph V) (x : V) :
    IsConnectedSet G {x} :=
  ⟨⟨x, Finset.mem_singleton_self x⟩, fun a ha b hb => by
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
    exact ⟨SimpleGraph.Walk.nil, fun w hw => by simpa using hw⟩⟩

omit [Fintype V] in
private lemma isConnectedSet_union_adj_nc10 (G : SimpleGraph V) {A B : Finset V}
    (hA : IsConnectedSet G A) (hB : IsConnectedSet G B) {a b : V}
    (ha : a ∈ A) (hb : b ∈ B) (hab : G.Adj a b) :
    IsConnectedSet G (A ∪ B) := by
  refine ⟨⟨a, Finset.mem_union_left _ ha⟩, fun p hp q hq => ?_⟩
  have hto : ∀ t ∈ A ∪ B, ReachIn G (A ∪ B) t a := fun t ht => by
    rcases Finset.mem_union.mp ht with htA | htB
    · obtain ⟨W, hW⟩ := hA.2 t htA a ha
      exact ⟨W, fun w hw => Finset.mem_union_left _ (hW w hw)⟩
    · obtain ⟨W, hW⟩ := hB.2 t htB b hb
      exact rIn_trans G _ ⟨W, fun w hw => Finset.mem_union_right _ (hW w hw)⟩
        (rIn_step G _ (Finset.mem_union_right _ hb) (Finset.mem_union_left _ ha) hab.symm)
  exact rIn_trans G _ (hto p hp) (rIn_symm G _ (hto q hq))

omit [Fintype V] in
private lemma isConnectedSet_union_via_nc10 (G : SimpleGraph V) {A B : Finset V}
    (hA : IsConnectedSet G A) (hB : IsConnectedSet G B) {p a b : V}
    (ha : a ∈ A) (hb : b ∈ B) (hpa : G.Adj p a) (hpb : G.Adj p b) :
    IsConnectedSet G (insert p (A ∪ B)) := by
  have h1 := isConnectedSet_insert_of_adj G hA ha hpa
  have hp1 : p ∈ insert p A := Finset.mem_insert_self _ _
  have h2 := isConnectedSet_union_adj_nc10 G h1 hB hp1 hb hpb
  have heq : insert p A ∪ B = insert p (A ∪ B) := by ext x; simp [or_assoc]
  exact heq ▸ h2

private lemma isConnectedSet_of_pathVec_nc10 (G : SimpleGraph V) (Y : Finset V)
    {k : ℕ} (P : PathVec (G.induce (Y : Set V)) k) :
    IsConnectedSet G (Finset.univ.image (fun i : Fin (k + 1) => (P.f i).1)) := by
  let D : Finset V := Finset.univ.image (fun i : Fin (k + 1) => (P.f i).1)
  refine ⟨⟨(P.f 0).1, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩, fun a ha b hb => ?_⟩
  have hto0 : ∀ i : Fin (k + 1), ReachIn G D (P.f 0).1 (P.f i).1 := fun i => by
    induction i using Fin.induction with
    | zero =>
      exact ⟨SimpleGraph.Walk.nil, fun w hw => by
        simp at hw; rw [hw]; exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
    | succ j ih =>
      exact rIn_trans G D ih
        (rIn_step G D (Finset.mem_image_of_mem _ (Finset.mem_univ j.castSucc))
          (Finset.mem_image_of_mem _ (Finset.mem_univ j.succ)) (P.adj j))
  obtain ⟨ia, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨ib, _, rfl⟩ := Finset.mem_image.mp hb
  exact rIn_trans G D (rIn_symm G D (hto0 ia)) (hto0 ib)

private lemma exists_edge_into_uncovered_nc10 (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (hYconn : (G.induce (Y : Set V)).Connected)
    (D : Finset V) (hDY : D ⊆ Y) (hDne : D.Nonempty)
    {r : V} (hrY : r ∈ Y) (hr_unc : r ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d r) :
    ∃ w ∈ Y, (∃ d ∈ D, G.Adj d w) ∧ ∃ r' ∈ Y, (r' ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d r') ∧ G.Adj w r' := by
  let H := G.induce (Y : Set V)
  let Cov : Finset V := Y.filter (fun y => y ∈ D ∨ ∃ d ∈ D, G.Adj d y)
  obtain ⟨d0, hd0⟩ := hDne
  obtain ⟨W⟩ := hYconn ⟨d0, hDY hd0⟩ ⟨r, hrY⟩
  have aux : ∀ {u v : (Y : Set V)} (Wk : H.Walk u v), u.1 ∈ Cov → v.1 ∉ Cov →
      ∃ x ∈ Y, x ∈ Cov ∧ ∃ y ∈ Y, y ∉ Cov ∧ G.Adj x y := by
    intro u v Wk
    induction Wk with
    | nil => intro hu hv; exact absurd hu hv
    | @cons u1 v1 w1 hadj _ ih =>
      intro hu1 hw1
      by_cases hv1 : v1.1 ∈ Cov
      · exact ih hv1 hw1
      · exact ⟨u1.1, u1.2, hu1, v1.1, v1.2, hv1, hadj⟩
  have hd0Cov : d0 ∈ Cov := Finset.mem_filter.mpr ⟨hDY hd0, Or.inl hd0⟩
  have hrCov : r ∉ Cov := fun h => by
    rcases (Finset.mem_filter.mp h).2 with h1 | h2
    · exact hr_unc.1 h1
    · obtain ⟨d, hd, hadj⟩ := h2; exact hr_unc.2 d hd hadj
  obtain ⟨w, hwY, hwCov, r', hr'Y, hr'Cov, hwr'⟩ := aux W hd0Cov hrCov
  have hr'_unc : r' ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d r' :=
    ⟨fun h => hr'Cov (Finset.mem_filter.mpr ⟨hr'Y, Or.inl h⟩),
     fun d hd h => hr'Cov (Finset.mem_filter.mpr ⟨hr'Y, Or.inr ⟨d, hd, h⟩⟩)⟩
  rcases (Finset.mem_filter.mp hwCov).2 with hwD | hw_adj
  · exact absurd hwr' (hr'_unc.2 w hwD)
  · exact ⟨w, hwY, hw_adj, r', hr'Y, hr'_unc, hwr'⟩

private lemma extend_cds_budget_nc10 (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (hYconn : (G.induce (Y : Set V)).Connected) :
    ∀ (budget : ℕ) (D : Finset V), D ⊆ Y → D.Nonempty → IsConnectedSet G D →
      (Y.filter (fun y => y ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d y)).card ≤ budget →
      ∃ D' : Finset V, D' ⊆ Y ∧ D ⊆ D' ∧ D'.card ≤ D.card + budget ∧
        IsConnectedSet G D' ∧ ∀ y ∈ Y, y ∈ D' ∨ ∃ d ∈ D', G.Adj d y := by
  intro budget
  induction budget with
  | zero =>
    intro D hDY _ hDconn hR0
    have hRempty : Y.filter (fun y => y ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d y) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hR0)
    refine ⟨D, hDY, Subset.rfl, by omega, hDconn, fun y hy => ?_⟩
    by_contra hno; push Not at hno
    have hm : y ∈ Y.filter (fun y => y ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d y) :=
      Finset.mem_filter.mpr ⟨hy, hno.1, hno.2⟩
    rw [hRempty] at hm
    exact Finset.notMem_empty _ hm
  | succ b ih =>
    intro D hDY hDne hDconn hRle
    let R := Y.filter (fun y => y ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d y)
    by_cases hRe : R = ∅
    · refine ⟨D, hDY, Subset.rfl, by omega, hDconn, fun y hy => ?_⟩
      by_contra hno; push Not at hno
      have hm : y ∈ R := Finset.mem_filter.mpr ⟨hy, hno.1, hno.2⟩
      rw [hRe] at hm; exact Finset.notMem_empty _ hm
    · obtain ⟨r, hrR⟩ := Finset.nonempty_iff_ne_empty.mpr hRe
      obtain ⟨hrY, hr_unc⟩ := Finset.mem_filter.mp hrR
      obtain ⟨w, hwY, ⟨dw, hdwD, hdww⟩, r', hr'Y, hr'_unc, hwr'⟩ :=
        exists_edge_into_uncovered_nc10 G Y hYconn D hDY hDne hrY hr_unc
      have hw_notD : w ∉ D := fun h => hr'_unc.2 w h hwr'
      let D1 := insert w D
      have hD1_sub : D1 ⊆ Y := Finset.insert_subset hwY hDY
      have hD1_conn : IsConnectedSet G D1 := isConnectedSet_insert_of_adj G hDconn hdwD hdww.symm
      let R1 := Y.filter (fun y => y ∉ D1 ∧ ∀ d ∈ D1, ¬ G.Adj d y)
      have hR1_sub : R1 ⊆ R.erase r' := fun y hy => by
        obtain ⟨hyY, hyD1, hyno1⟩ := Finset.mem_filter.mp hy
        refine Finset.mem_erase.mpr ⟨fun hyr' => ?_, Finset.mem_filter.mpr ⟨hyY, ?_, ?_⟩⟩
        · exact hyno1 w (Finset.mem_insert_self _ _) (hyr' ▸ hwr')
        · exact fun h => hyD1 (Finset.mem_insert_of_mem h)
        · exact fun d hd => hyno1 d (Finset.mem_insert_of_mem hd)
      have hr'_mem : r' ∈ R := Finset.mem_filter.mpr ⟨hr'Y, hr'_unc⟩
      have hR1_le : R1.card ≤ b := by
        have h1 := Finset.card_le_card hR1_sub
        rw [Finset.card_erase_of_mem hr'_mem] at h1
        change R.card ≤ b + 1 at hRle
        omega
      obtain ⟨D', hD'Y, hD1D', hD'c, hD'conn, hD'dom⟩ :=
        ih D1 hD1_sub ⟨w, Finset.mem_insert_self _ _⟩ hD1_conn hR1_le
      have hD1c : D1.card = D.card + 1 := Finset.card_insert_of_notMem hw_notD
      exact ⟨D', hD'Y, (Finset.subset_insert w D).trans hD1D', by omega, hD'conn, hD'dom⟩

/-! ## Part 1 — Small-fibre `X` (`|X| ∈ {4, 5}`) domination & Ham-path helpers -/

private lemma nc10_X_dom_by_uz_4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (u z : V) (X : Finset V) (hX4 : X.card = 4) (hXz : ∀ v ∈ X, v ≠ z)
    (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hspX : ∀ v ∈ X, (G.neighborFinset v ∩ X).card + (G.neighborFinset v ∩ ({u, z} : Finset V)).card = G.degree v) :
    ∀ x ∈ X, G.Adj u x ∨ G.Adj z x := by
  intro x hx
  have hsub : G.neighborFinset x ∩ X ⊆ X.erase x := fun w hw =>
    Finset.mem_erase.mpr ⟨fun heq => G.loopless.irrefl x
      (heq ▸ (G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩
  have hle : (G.neighborFinset x ∩ X).card ≤ 3 := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hx, hX4] at h1; exact h1
  have hsp := hspX x hx; have hd4 := hrest x (hXz x hx)
  have hpos : 0 < (G.neighborFinset x ∩ ({u, z} : Finset V)).card := by omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
  have hxt : G.Adj x t := (G.mem_neighborFinset x t).mp (Finset.mem_inter.mp ht).1
  rcases Finset.mem_insert.mp (Finset.mem_inter.mp ht).2 with rfl | htz
  · exact Or.inl hxt.symm
  · exact Or.inr ((Finset.mem_singleton.mp htz) ▸ hxt).symm

private lemma nc10_X_dom_by_uz_plus1_5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (u z : V) (X : Finset V) (hX5 : X.card = 5) (hXz : ∀ v ∈ X, v ≠ z)
    (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hspX : ∀ v ∈ X, (G.neighborFinset v ∩ X).card + (G.neighborFinset v ∩ ({u, z} : Finset V)).card = G.degree v)
    (x1 : V) (hx1X : x1 ∈ X) :
    ∀ x ∈ X, x = x1 ∨ G.Adj u x ∨ G.Adj z x ∨ G.Adj x1 x := by
  intro x hx
  by_cases hxx1 : x = x1
  · exact Or.inl hxx1
  · by_cases hpos : 0 < (G.neighborFinset x ∩ ({u, z} : Finset V)).card
    · obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
      have hxt : G.Adj x t := (G.mem_neighborFinset x t).mp (Finset.mem_inter.mp ht).1
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp ht).2 with rfl | htz
      · exact Or.inr (Or.inl hxt.symm)
      · exact Or.inr (Or.inr (Or.inl ((Finset.mem_singleton.mp htz) ▸ hxt).symm))
    · have h0 : (G.neighborFinset x ∩ ({u, z} : Finset V)).card = 0 := by omega
      have hsp := hspX x hx; have hd4 := hrest x (hXz x hx)
      have hsub : G.neighborFinset x ∩ X ⊆ X.erase x := fun w hw =>
        Finset.mem_erase.mpr ⟨fun heq => G.loopless.irrefl x
          (heq ▸ (G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩
      have heq : G.neighborFinset x ∩ X = X.erase x :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hx, hX5]; omega)
      have hx1m : x1 ∈ G.neighborFinset x ∩ X := by
        rw [heq]; exact Finset.mem_erase.mpr ⟨Ne.symm hxx1, hx1X⟩
      exact Or.inr (Or.inr (Or.inr ((G.mem_neighborFinset x x1).mp (Finset.mem_inter.mp hx1m).1).symm))

private lemma nc10_X4_conn_uz_pair (G : SimpleGraph V) [DecidableRel G.Adj]
    (u z : V) (X : Finset V) (hX4 : X.card = 4)
    (hXmin : ∀ v ∈ X, 2 ≤ (G.neighborFinset v ∩ X).card)
    (hdom : ∀ x ∈ X, G.Adj u x ∨ G.Adj z x)
    (huX : ∃ x ∈ X, G.Adj u x) (hzX : ∃ x ∈ X, G.Adj z x) :
    ∃ xu ∈ X, ∃ xz ∈ X, G.Adj u xu ∧ G.Adj z xz ∧ (xu = xz ∨ G.Adj xu xz) := by
  by_cases hboth : ∃ x ∈ X, G.Adj u x ∧ G.Adj z x
  · obtain ⟨x, hx, hux, hzx⟩ := hboth
    exact ⟨x, hx, x, hx, hux, hzx, Or.inl rfl⟩
  · push Not at hboth
    obtain ⟨xu, hxuX, huxu⟩ := huX
    obtain ⟨xz, hxzX, hzxz⟩ := hzX
    have hxune : xu ≠ xz := fun h => hboth xu hxuX huxu (h ▸ hzxz)
    by_cases hax : G.Adj xu xz
    · exact ⟨xu, hxuX, xz, hxzX, huxu, hzxz, Or.inr hax⟩
    · have hsubu : G.neighborFinset xu ∩ X ⊆ (X.erase xu).erase xz := fun w hw =>
        Finset.mem_erase.mpr ⟨fun heq => hax (heq ▸ (G.mem_neighborFinset xu w).mp (Finset.mem_inter.mp hw).1),
          Finset.mem_erase.mpr ⟨fun heq => G.loopless.irrefl xu
            (heq ▸ (G.mem_neighborFinset xu w).mp (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩⟩
      have hcard_er : ((X.erase xu).erase xz).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxune.symm, hxzX⟩),
            Finset.card_erase_of_mem hxuX, hX4]
      have hequ : G.neighborFinset xu ∩ X = (X.erase xu).erase xz :=
        Finset.eq_of_subset_of_card_le hsubu (by rw [hcard_er]; exact hXmin xu hxuX)
      have hsubz : G.neighborFinset xz ∩ X ⊆ (X.erase xu).erase xz := fun w hw =>
        Finset.mem_erase.mpr ⟨fun heq => G.loopless.irrefl xz
            (heq ▸ (G.mem_neighborFinset xz w).mp (Finset.mem_inter.mp hw).1),
          Finset.mem_erase.mpr ⟨fun heq => hax (heq ▸ (G.mem_neighborFinset xz w).mp (Finset.mem_inter.mp hw).1).symm,
            (Finset.mem_inter.mp hw).2⟩⟩
      have heqz : G.neighborFinset xz ∩ X = (X.erase xu).erase xz :=
        Finset.eq_of_subset_of_card_le hsubz (by rw [hcard_er]; exact hXmin xz hxzX)
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [hcard_er]; omega : 0 < ((X.erase xu).erase xz).card)
      have hwX : w ∈ X := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
      have hxuw : G.Adj xu w := (G.mem_neighborFinset xu w).mp (Finset.mem_inter.mp (hequ ▸ hw)).1
      have hxzw : G.Adj xz w := (G.mem_neighborFinset xz w).mp (Finset.mem_inter.mp (heqz ▸ hw)).1
      rcases hdom w hwX with huw | hzw
      · exact ⟨w, hwX, xz, hxzX, huw, hzxz, Or.inr hxzw.symm⟩
      · exact ⟨xu, hxuX, w, hwX, huxu, hzw, Or.inr hxuw⟩

private lemma nc10_X4_hamPath_uz (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (hX4 : X.card = 4)
    (hXmin : ∀ v ∈ X, 2 ≤ (G.neighborFinset v ∩ X).card)
    (AuX AzX : Finset V) (hAuSub : AuX ⊆ X) (hAzSub : AzX ⊆ X)
    (hdisj : Disjoint AuX AzX) (hAuNe : AuX.Nonempty) (hAzNe : AzX.Nonempty)
    (hcov : ∀ x ∈ X, x ∈ AuX ∨ x ∈ AzX) :
    ∃ xz ∈ AzX, ∃ xu ∈ AuX, ∃ PX : PathVec G 3,
      PX.f 0 = xz ∧ PX.f (Fin.last 3) = xu ∧ ∀ i, PX.f i ∈ X := by
  have hore : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ¬ G.Adj a b →
      X.card ≤ (G.neighborFinset a ∩ X).card + (G.neighborFinset b ∩ X).card := fun a ha b hb _ _ => by
    have := hXmin a ha; have := hXmin b hb; omega
  obtain ⟨Cyc⟩ := nc2_hamCycle_of_ore_finset G X (by omega) hore
  let C0 : CycleVec (G.induce (X : Set V)) 4 := hX4 ▸ Cyc
  have hcardX : Fintype.card (X : Set V) = 4 := (Fintype.card_coe X).trans hX4
  have hbij : Function.Bijective C0.f :=
    (Fintype.bijective_iff_injective_and_card C0.f).mpr ⟨C0.inj, by rw [Fintype.card_fin, hcardX]⟩
  obtain ⟨z0, hz0⟩ := hAzNe
  obtain ⟨iz, hiz⟩ := hbij.2 ⟨z0, hAzSub hz0⟩
  let C := C0.rotate iz
  have h0Az : (C.f 0).1 ∈ AzX := by
    have h0' : C.f 0 = C0.f iz := by
      dsimp [C, CycleVec.rotate]
      congr 1; ext; simp [Nat.mod_eq_of_lt iz.2]
    rw [h0', hiz]; exact hz0
  have hadj : ∀ a b : Fin 4, (a.1 + 1) % 4 = b.1 → G.Adj (C.f a).1 (C.f b).1 := fun a b h => by
    have ha := C.adj a
    have heq : (⟨(a.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = b := Fin.ext h
    rw [heq] at ha; exact ha
  have mkP : ∀ (p : Fin 4 → Fin 4), Function.Injective p →
      (∀ i : Fin 3, G.Adj (C.f (p i.castSucc)).1 (C.f (p i.succ)).1) →
      (C.f (p 0)).1 ∈ AzX → (C.f (p (Fin.last 3))).1 ∈ AuX →
      ∃ xz ∈ AzX, ∃ xu ∈ AuX, ∃ PX : PathVec G 3,
        PX.f 0 = xz ∧ PX.f (Fin.last 3) = xu ∧ ∀ i, PX.f i ∈ X := fun p hp ha h0 hl =>
    ⟨_, h0, _, hl, ⟨fun i => (C.f (p i)).1, fun _ _ heq => hp (C.inj (Subtype.ext heq)), ha⟩, rfl, rfl,
      fun i => (C.f (p i)).2⟩
  by_cases h1Au : (C.f 1).1 ∈ AuX
  · exact mkP ![0, 3, 2, 1] (by decide) (fun i => by
      fin_cases i
      · exact (hadj 3 0 (by decide)).symm
      · exact (hadj 2 3 (by decide)).symm
      · exact (hadj 1 2 (by decide)).symm) h0Az h1Au
  · by_cases h3Au : (C.f 3).1 ∈ AuX
    · exact mkP ![0, 1, 2, 3] (by decide) (fun i => by
        fin_cases i
        · exact hadj 0 1 (by decide)
        · exact hadj 1 2 (by decide)
        · exact hadj 2 3 (by decide)) h0Az h3Au
    · have h1Az : (C.f 1).1 ∈ AzX := (hcov _ (C.f 1).2).resolve_left h1Au
      obtain ⟨u0, hu0⟩ := hAuNe
      obtain ⟨iu, hiu⟩ := hbij.2 ⟨u0, hAuSub hu0⟩
      have h2Au : (C.f 2).1 ∈ AuX := by
        -- Only vertex not in AzX among `{0, 1, 2, 3}` must be `2`!
        by_contra h2n
        have h2Az : (C.f 2).1 ∈ AzX := (hcov _ (C.f 2).2).resolve_left h2n
        have h3Az : (C.f 3).1 ∈ AzX := (hcov _ (C.f 3).2).resolve_left h3Au
        have hCbij : Function.Bijective C.f :=
          (Fintype.bijective_iff_injective_and_card C.f).mpr ⟨C.inj, by rw [Fintype.card_fin, hcardX]⟩
        obtain ⟨k, hk⟩ := hCbij.2 ⟨u0, hAuSub hu0⟩
        have hkAz : (C.f k).1 ∈ AzX := by
          fin_cases k
          · exact h0Az
          · exact h1Az
          · exact h2Az
          · exact h3Az
        rw [hk] at hkAz
        exact Finset.disjoint_left.mp hdisj hu0 hkAz
      exact mkP ![1, 0, 3, 2] (by decide) (fun i => by
        fin_cases i
        · exact (hadj 0 1 (by decide)).symm
        · exact (hadj 3 0 (by decide)).symm
        · exact (hadj 2 3 (by decide)).symm) h1Az h2Au

/-! ## Part 2 — Disconnected `Y` elimination for `{4,8}`, `{4,9}`, `{4,10}` -/

private lemma nc10_block_cds1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (hB4 : 4 ≤ B.card) (hB6 : B.card ≤ 6)
    (hdeg : ∀ v ∈ B, 3 ≤ (G.neighborFinset v ∩ B).card)
    (x0 : V) (hx0 : x0 ∈ B) :
    ∃ D : Finset V, D ⊆ B ∧ x0 ∈ D ∧ D.card ≤ (if B.card = 4 then 1 else 2) ∧
      IsConnectedSet G D ∧ ∀ v ∈ B, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
  by_cases h4 : B.card = 4
  · refine ⟨{x0}, Finset.singleton_subset_iff.mpr hx0, Finset.mem_singleton_self _,
      by rw [if_pos h4, Finset.card_singleton], isConnectedSet_singleton_nc10 G x0, fun v hv => ?_⟩
    by_cases hvx : v = x0
    · exact Or.inl (Finset.mem_singleton.mpr hvx)
    · have hsub : G.neighborFinset x0 ∩ B ⊆ B.erase x0 := fun w hw =>
        Finset.mem_erase.mpr ⟨fun heq => G.loopless.irrefl x0
          (heq ▸ (G.mem_neighborFinset x0 w).mp (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩
      have heq : G.neighborFinset x0 ∩ B = B.erase x0 :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hx0, h4]; exact hdeg x0 hx0)
      have hvm : v ∈ G.neighborFinset x0 ∩ B := by rw [heq]; exact Finset.mem_erase.mpr ⟨hvx, hv⟩
      exact Or.inr ⟨x0, Finset.mem_singleton_self _, (G.mem_neighborFinset x0 v).mp (Finset.mem_inter.mp hvm).1⟩
  · obtain ⟨D, hsub, hx0D, hDc, hconn, hdom⟩ := nc7_cds_of_size567 G B (by omega) (by omega) hdeg x0 hx0
    rw [if_pos (by omega)] at hDc
    exact ⟨D, hsub, hx0D, by rw [if_neg h4]; exact hDc, hconn, hdom⟩

private lemma nc10_block_cds2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (hB4 : 4 ≤ B.card) (hB6 : B.card ≤ 6)
    (hdeg : ∀ v ∈ B, 3 ≤ (G.neighborFinset v ∩ B).card)
    (x1 x2 : V) (hx1 : x1 ∈ B) (hx2 : x2 ∈ B) :
    ∃ D : Finset V, D ⊆ B ∧ x1 ∈ D ∧ x2 ∈ D ∧ D.card ≤ (if B.card = 4 then 2 else 3) ∧
      IsConnectedSet G D ∧ ∀ v ∈ B, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
  obtain ⟨D0, hsub0, hx1D0, hD0c, hconn0, hdom0⟩ := nc10_block_cds1 G B hB4 hB6 hdeg x1 hx1
  rcases hdom0 x2 hx2 with hx2D0 | ⟨d, hd, hdx2⟩
  · refine ⟨D0, hsub0, hx1D0, hx2D0, ?_, hconn0, hdom0⟩
    split_ifs at hD0c ⊢ <;> omega
  · let D := insert x2 D0
    refine ⟨D, Finset.insert_subset hx2 hsub0, Finset.mem_insert_of_mem hx1D0, Finset.mem_insert_self _ _,
      ?_, isConnectedSet_insert_of_adj G hconn0 hd hdx2.symm, fun v hv => ?_⟩
    · dsimp only [D]; have := Finset.card_insert_le x2 D0; split_ifs at hD0c ⊢ <;> omega
    · rcases hdom0 v hv with h | ⟨d', hd', hadj⟩
      · exact Or.inl (Finset.mem_insert_of_mem h)
      · exact Or.inr ⟨d', Finset.mem_insert_of_mem hd', hadj⟩

private lemma nc10_three_block_X4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (u z : V) (huz : u ≠ z) (hnotuz : ¬ G.Adj u z)
    (X B1 B2 : Finset V)
    (huzX : u ∉ X ∧ z ∉ X) (huz1 : u ∉ B1 ∧ z ∉ B1) (huz2 : u ∉ B2 ∧ z ∉ B2)
    (hpart : ∀ w : V, w ≠ z → w ≠ u → w ∈ X ∨ w ∈ B1 ∨ w ∈ B2)
    (hnoX1 : ∀ a ∈ X, ∀ b ∈ B1, ¬ G.Adj a b)
    (hnoX2 : ∀ a ∈ X, ∀ b ∈ B2, ¬ G.Adj a b)
    (hno12 : ∀ a ∈ B1, ∀ b ∈ B2, ¬ G.Adj a b)
    (hX4 : X.card = 4) (hXmin : ∀ v ∈ X, 2 ≤ (G.neighborFinset v ∩ X).card)
    (hXdom : ∀ x ∈ X, G.Adj u x ∨ G.Adj z x)
    (hlo1 : 4 ≤ B1.card) (hhi1 : B1.card ≤ 6)
    (hlo2 : 4 ≤ B2.card) (hhi2 : B2.card ≤ 6)
    (hdeg1 : ∀ v ∈ B1, 3 ≤ (G.neighborFinset v ∩ B1).card)
    (hdeg2 : ∀ v ∈ B2, 3 ≤ (G.neighborFinset v ∩ B2).card)
    (hbud : (if B1.card = 4 then 1 else 2) + (if B2.card = 4 then 1 else 2) + 4 ≤ Fintype.card V - 8)
    (hn11 : 11 ≤ Fintype.card V)
    (hLs : Ls G < 8) : False := by
  classical
  have hof_rich_B : ∀ (R A : Finset V),
      4 ≤ R.card → R.card ≤ 6 → 4 ≤ A.card → A.card ≤ 6 →
      (∀ v ∈ R, 3 ≤ (G.neighborFinset v ∩ R).card) →
      (∀ v ∈ A, 3 ≤ (G.neighborFinset v ∩ A).card) →
      (∀ w : V, w ≠ z → w ≠ u → w ∈ X ∨ w ∈ R ∨ w ∈ A) →
      (∃ ru ∈ R, G.Adj u ru) → (∃ rz ∈ R, G.Adj z rz) →
      (∃ a ∈ A, G.Adj u a ∨ G.Adj z a) →
      (if R.card = 4 then 2 else 3) + (if A.card = 4 then 1 else 2) + 2 ≤ Fintype.card V - 8 →
      False := by
    intro R A hR4 hR6 hA4 hA6 hdR hdA hpt ⟨ru, hruR, huru⟩ ⟨rz, hrzR, hzrz⟩ ⟨a, haA, hauz⟩ hb
    obtain ⟨DR, _, hruDR, hrzDR, hDRc, hDRconn, hDRdom⟩ := nc10_block_cds2 G R hR4 hR6 hdR ru rz hruR hrzR
    obtain ⟨DA, _, haDA, hDAc, hDAconn, hDAdom⟩ := nc10_block_cds1 G A hA4 hA6 hdA a haA
    let D0 : Finset V := insert z (insert u DR)
    have hD0_conn : IsConnectedSet G D0 :=
      isConnectedSet_insert_of_adj G
        (isConnectedSet_insert_of_adj G hDRconn hruDR huru)
        (Finset.mem_insert_of_mem hrzDR) hzrz
    have huD0 : u ∈ D0 := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hzD0 : z ∈ D0 := Finset.mem_insert_self _ _
    let D : Finset V := D0 ∪ DA
    have hD_conn : IsConnectedSet G D := by
      rcases hauz with h | h
      · exact isConnectedSet_union_adj_nc10 G hD0_conn hDAconn huD0 haDA h
      · exact isConnectedSet_union_adj_nc10 G hD0_conn hDAconn hzD0 haDA h
    have hD_card : D.card ≤ Fintype.card V - 8 := by
      dsimp only [D, D0]
      have h1 := Finset.card_union_le (insert z (insert u DR)) DA
      have h2 := Finset.card_insert_le z (insert u DR)
      have h3 := Finset.card_insert_le u DR
      split_ifs at hDRc hDAc hb <;> omega
    refine delZ_s4_cds_contra G hLs hn11 D hD_card hD_conn (isDomSet_of_mem_or_adj_nc10 G fun v => ?_)
    by_cases hvz : v = z
    · exact Or.inl (hvz ▸ Finset.mem_union_left _ hzD0)
    · by_cases hvu : v = u
      · exact Or.inl (hvu ▸ Finset.mem_union_left _ huD0)
      · rcases hpt v hvz hvu with hvX | hvR | hvA
        · rcases hXdom v hvX with huv | hzv
          · exact Or.inr ⟨u, Finset.mem_union_left _ huD0, huv⟩
          · exact Or.inr ⟨z, Finset.mem_union_left _ hzD0, hzv⟩
        · rcases hDRdom v hvR with h | ⟨d, hd, hadj⟩
          · exact Or.inl (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
          · exact Or.inr ⟨d, Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd)), hadj⟩
        · rcases hDAdom v hvA with h | ⟨d, hd, hadj⟩
          · exact Or.inl (Finset.mem_union_right _ h)
          · exact Or.inr ⟨d, Finset.mem_union_right _ hd, hadj⟩
  have hanc_blk : ∀ (B O1 O2 : Finset V), B.Nonempty → u ∉ B → z ∉ B →
      (∀ w : V, w ≠ z → w ≠ u → w ∈ B ∨ w ∈ O1 ∨ w ∈ O2) →
      (∀ a ∈ B, ∀ b ∈ O1, ¬ G.Adj a b) → (∀ a ∈ B, ∀ b ∈ O2, ¬ G.Adj a b) →
      ∃ b ∈ B, G.Adj u b ∨ G.Adj z b := by
    intro B O1 O2 ⟨b0, hb0⟩ huB hzB hpt hno1 hno2
    obtain ⟨x, hxB, t, htB, hxt⟩ := exists_edge_leaving_nc10 G hConn B hb0 huB
    by_cases htu : t = u
    · exact ⟨x, hxB, Or.inl (htu ▸ hxt).symm⟩
    · by_cases htz : t = z
      · exact ⟨x, hxB, Or.inr (htz ▸ hxt).symm⟩
      · exfalso
        rcases hpt t htz htu with htB' | ht1 | ht2
        · exact htB htB'
        · exact hno1 x hxB t ht1 hxt
        · exact hno2 x hxB t ht2 hxt
  have haX := hanc_blk X B1 B2 (Finset.card_pos.mp (by omega)) huzX.1 huzX.2 hpart hnoX1 hnoX2
  have ha1 := hanc_blk B1 X B2 (Finset.card_pos.mp (by omega)) huz1.1 huz1.2
    (fun w hz hu => by rcases hpart w hz hu with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h))
    (fun a ha b hb h => hnoX1 b hb a ha h.symm) hno12
  have ha2 := hanc_blk B2 X B1 (Finset.card_pos.mp (by omega)) huz2.1 huz2.2
    (fun w hz hu => by rcases hpart w hz hu with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h)
    (fun a ha b hb h => hnoX2 b hb a ha h.symm) (fun a ha b hb h => hno12 b hb a ha h.symm)
  by_cases hr1 : (∃ x ∈ B1, G.Adj u x) ∧ (∃ x ∈ B1, G.Adj z x)
  · refine hof_rich_B B1 B2 hlo1 hhi1 hlo2 hhi2 hdeg1 hdeg2 hpart hr1.1 hr1.2 ha2 ?_
    split_ifs at hbud ⊢ <;> omega
  · by_cases hr2 : (∃ x ∈ B2, G.Adj u x) ∧ (∃ x ∈ B2, G.Adj z x)
    · refine hof_rich_B B2 B1 hlo2 hhi2 hlo1 hhi1 hdeg2 hdeg1
        (fun w hz hu => by rcases hpart w hz hu with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
        hr2.1 hr2.2 ha1 ?_
      split_ifs at hbud ⊢ <;> omega
    · by_cases hrX : (∃ x ∈ X, G.Adj u x) ∧ (∃ x ∈ X, G.Adj z x)
      · obtain ⟨xu, hxuX, xz, hxzX, huxu, hzxz, hconnX⟩ :=
          nc10_X4_conn_uz_pair G u z X hX4 hXmin hXdom hrX.1 hrX.2
        let DX : Finset V := {xu, xz}
        have hDX_conn : IsConnectedSet G DX := by
          rcases hconnX with rfl | hadj
          · have : ({xu, xu} : Finset V) = {xu} := Finset.pair_eq_singleton xu
            dsimp only [DX]; rw [this]; exact isConnectedSet_singleton_nc10 G xu
          · exact isConnectedSet_insert_of_adj G (isConnectedSet_singleton_nc10 G xz)
              (Finset.mem_singleton_self _) hadj
        have hDX_card : DX.card ≤ 2 := Finset.card_le_two
        let D0 : Finset V := insert z (insert u DX)
        have hD0_conn : IsConnectedSet G D0 :=
          isConnectedSet_insert_of_adj G
            (isConnectedSet_insert_of_adj G hDX_conn (Finset.mem_insert_self _ _) huxu)
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hzxz
        have huD0 : u ∈ D0 := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        have hzD0 : z ∈ D0 := Finset.mem_insert_self _ _
        obtain ⟨a1, ha1B1, ha1uz⟩ := ha1
        obtain ⟨a2, ha2B2, ha2uz⟩ := ha2
        obtain ⟨D1, _, ha1D1, hD1c, hD1conn, hD1dom⟩ := nc10_block_cds1 G B1 hlo1 hhi1 hdeg1 a1 ha1B1
        obtain ⟨D2, _, ha2D2, hD2c, hD2conn, hD2dom⟩ := nc10_block_cds1 G B2 hlo2 hhi2 hdeg2 a2 ha2B2
        have hD01_conn : IsConnectedSet G (D0 ∪ D1) := by
          rcases ha1uz with h | h
          · exact isConnectedSet_union_adj_nc10 G hD0_conn hD1conn huD0 ha1D1 h
          · exact isConnectedSet_union_adj_nc10 G hD0_conn hD1conn hzD0 ha1D1 h
        let D : Finset V := (D0 ∪ D1) ∪ D2
        have hD_conn : IsConnectedSet G D := by
          rcases ha2uz with h | h
          · exact isConnectedSet_union_adj_nc10 G hD01_conn hD2conn (Finset.mem_union_left _ huD0) ha2D2 h
          · exact isConnectedSet_union_adj_nc10 G hD01_conn hD2conn (Finset.mem_union_left _ hzD0) ha2D2 h
        have hD_card : D.card ≤ Fintype.card V - 8 := by
          dsimp only [D, D0]
          have h1 := Finset.card_union_le (insert z (insert u DX) ∪ D1) D2
          have h2 := Finset.card_union_le (insert z (insert u DX)) D1
          have h3 := Finset.card_insert_le z (insert u DX)
          have h4 := Finset.card_insert_le u DX
          split_ifs at hD1c hD2c hbud <;> omega
        refine delZ_s4_cds_contra G hLs hn11 D hD_card hD_conn (isDomSet_of_mem_or_adj_nc10 G fun v => ?_)
        by_cases hvz : v = z
        · exact Or.inl (hvz ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hzD0))
        · by_cases hvu : v = u
          · exact Or.inl (hvu ▸ Finset.mem_union_left _ (Finset.mem_union_left _ huD0))
          · rcases hpart v hvz hvu with hvX | hv1 | hv2
            · rcases hXdom v hvX with huv | hzv
              · exact Or.inr ⟨u, Finset.mem_union_left _ (Finset.mem_union_left _ huD0), huv⟩
              · exact Or.inr ⟨z, Finset.mem_union_left _ (Finset.mem_union_left _ hzD0), hzv⟩
            · rcases hD1dom v hv1 with h | ⟨d, hd, hadj⟩
              · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ h))
              · exact Or.inr ⟨d, Finset.mem_union_left _ (Finset.mem_union_right _ hd), hadj⟩
            · rcases hD2dom v hv2 with h | ⟨d, hd, hadj⟩
              · exact Or.inl (Finset.mem_union_right _ h)
              · exact Or.inr ⟨d, Finset.mem_union_right _ hd, hadj⟩
      · -- None of `X, B1, B2` is rich ⇒ `{u} ∪ (u-blocks)` cannot reach `z`!
        let Lu : Finset V := insert u
          ((if ∃ x ∈ X, G.Adj u x then X else ∅) ∪
           (if ∃ x ∈ B1, G.Adj u x then B1 else ∅) ∪
           (if ∃ x ∈ B2, G.Adj u x then B2 else ∅))
        have huLu : u ∈ Lu := Finset.mem_insert_self _ _
        have hzLu : z ∉ Lu := by
          intro hm
          rcases Finset.mem_insert.mp hm with hzu | hm'
          · exact huz.symm hzu
          · rcases Finset.mem_union.mp hm' with hm'' | h2
            · rcases Finset.mem_union.mp hm'' with h0 | h1
              · split_ifs at h0; exact huzX.2 h0; exact Finset.notMem_empty z h0
              · split_ifs at h1; exact huz1.2 h1; exact Finset.notMem_empty z h1
            · split_ifs at h2; exact huz2.2 h2; exact Finset.notMem_empty z h2
        obtain ⟨x, hxLu, t, htLu, hxt⟩ := exists_edge_leaving_nc10 G hConn Lu huLu hzLu
        have htu : t ≠ u := fun h => htLu (h ▸ huLu)
        have hmem_if : ∀ (B : Finset V) (hB : ∃ y ∈ B, G.Adj u y) (v : V), v ∈ B →
            (B = X ∨ B = B1 ∨ B = B2) → v ∈ Lu := by
          intro B hB v hv hwhich
          apply Finset.mem_insert_of_mem
          rcases hwhich with rfl | rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by rw [if_pos hB]; exact hv))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by rw [if_pos hB]; exact hv))
          · exact Finset.mem_union_right _ (by rw [if_pos hB]; exact hv)
        rcases Finset.mem_insert.mp hxLu with rfl | hxB
        · have htz : t ≠ z := fun h => hnotuz (h ▸ hxt)
          rcases hpart t htz htu with ht0 | ht1 | ht2
          · exact htLu (hmem_if X ⟨t, ht0, hxt⟩ t ht0 (Or.inl rfl))
          · exact htLu (hmem_if B1 ⟨t, ht1, hxt⟩ t ht1 (Or.inr (Or.inl rfl)))
          · exact htLu (hmem_if B2 ⟨t, ht2, hxt⟩ t ht2 (Or.inr (Or.inr rfl)))
        · have hblk_step : ∀ (B O1 O2 : Finset V), (∃ y ∈ B, G.Adj u y) →
              ¬ ((∃ y ∈ B, G.Adj u y) ∧ (∃ y ∈ B, G.Adj z y)) →
              (∀ w : V, w ≠ z → w ≠ u → w ∈ B ∨ w ∈ O1 ∨ w ∈ O2) →
              (∀ a ∈ B, ∀ b ∈ O1, ¬ G.Adj a b) → (∀ a ∈ B, ∀ b ∈ O2, ¬ G.Adj a b) →
              (B = X ∨ B = B1 ∨ B = B2) → x ∈ B → False := by
            intro B O1 O2 hBu hBnr hpt hno1 hno2 hwhich hxB'
            have htz : t ≠ z := fun h => hBnr ⟨hBu, ⟨x, hxB', (h ▸ hxt).symm⟩⟩
            rcases hpt t htz htu with htB | ht1 | ht2
            · exact htLu (hmem_if B hBu t htB hwhich)
            · exact hno1 x hxB' t ht1 hxt
            · exact hno2 x hxB' t ht2 hxt
          rcases Finset.mem_union.mp hxB with hx01 | hx2
          · rcases Finset.mem_union.mp hx01 with hx0 | hx1
            · by_cases h0 : ∃ y ∈ X, G.Adj u y
              · rw [if_pos h0] at hx0
                exact hblk_step X B1 B2 h0 hrX hpart hnoX1 hnoX2 (Or.inl rfl) hx0
              · rw [if_neg h0] at hx0; exact Finset.notMem_empty x hx0
            · by_cases h1 : ∃ y ∈ B1, G.Adj u y
              · rw [if_pos h1] at hx1
                exact hblk_step B1 X B2 h1 hr1
                  (fun w hz hu => by rcases hpart w hz hu with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h))
                  (fun a ha b hb h => hnoX1 b hb a ha h.symm) hno12 (Or.inr (Or.inl rfl)) hx1
              · rw [if_neg h1] at hx1; exact Finset.notMem_empty x hx1
          · by_cases h2 : ∃ y ∈ B2, G.Adj u y
            · rw [if_pos h2] at hx2
              exact hblk_step B2 X B1 h2 hr2
                (fun w hz hu => by rcases hpart w hz hu with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h)
                (fun a ha b hb h => hnoX2 b hb a ha h.symm) (fun a ha b hb h => hno12 b hb a ha h.symm)
                (Or.inr (Or.inr rfl)) hx2
            · rw [if_neg h2] at hx2; exact Finset.notMem_empty x hx2

private lemma nc10_connected_of_hLs_48_49_410 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (u z : V) (huz : u ≠ z) (hnotuz : ¬ G.Adj u z)
    (X Y : Finset V)
    (hzX : z ∉ X) (huX : u ∉ X) (hzY : z ∉ Y) (huY : u ∉ Y)
    (hpart : ∀ w : V, w ≠ z → w ≠ u → w ∈ X ∨ w ∈ Y)
    (hnoXY : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y)
    (hcardV : X.card + Y.card + 2 = Fintype.card V)
    (hX4 : X.card = 4) (hYlo : 8 ≤ Y.card) (hYhi : Y.card ≤ 10)
    (hXmin : ∀ v ∈ X, 2 ≤ (G.neighborFinset v ∩ X).card)
    (hXdom : ∀ x ∈ X, G.Adj u x ∨ G.Adj z x)
    (hYint : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card)
    (hLs : Ls G < 8) :
    (G.induce (Y : Set V)).Connected := by
  classical
  haveI : Nonempty (Y : Set V) := by
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
    exact ⟨⟨y, hy⟩⟩
  by_contra hdisc
  have hnotall : ¬ ∀ a b : (Y : Set V), (G.induce (Y : Set V)).Reachable a b := fun h =>
    hdisc (SimpleGraph.Connected.mk h)
  push Not at hnotall
  obtain ⟨y1, y2, hnotr⟩ := hnotall
  let Y1 : Finset V := Y.filter (fun w => ∃ hw : w ∈ Y, (G.induce (Y : Set V)).Reachable y1 ⟨w, hw⟩)
  let Y2 : Finset V := Y \ Y1
  have hY1_sub : Y1 ⊆ Y := Finset.filter_subset _ _
  have hY2_sub : Y2 ⊆ Y := Finset.sdiff_subset
  have hy1_Y1 : y1.1 ∈ Y1 := Finset.mem_filter.mpr ⟨y1.2, y1.2, SimpleGraph.Reachable.refl y1⟩
  have hy2_Y2 : y2.1 ∈ Y2 := Finset.mem_sdiff.mpr ⟨y2.2, fun hm => by
    rcases Finset.mem_filter.mp hm with ⟨_, hw, hr⟩
    exact hnotr (by convert hr)⟩
  have hY1_cl : ∀ a ∈ Y1, ∀ b ∈ Y, G.Adj a b → b ∈ Y1 := by
    intro a ha b hb hab
    rcases Finset.mem_filter.mp ha with ⟨haY, _, hr⟩
    refine Finset.mem_filter.mpr ⟨hb, hb, hr.trans ?_⟩
    exact (show (G.induce (Y : Set V)).Adj ⟨a, haY⟩ ⟨b, hb⟩ from hab).reachable
  have hY2_cl : ∀ a ∈ Y2, ∀ b ∈ Y, G.Adj a b → b ∈ Y2 := fun a ha b hb hab =>
    Finset.mem_sdiff.mpr ⟨hb, fun hb1 =>
      (Finset.mem_sdiff.mp ha).2 (hY1_cl b hb1 a (Finset.mem_sdiff.mp ha).1 hab.symm)⟩
  have hY1_4 : 4 ≤ Y1.card := nc4_comp_card_ge4 G Y Y1 hY1_sub ⟨y1.1, hy1_Y1⟩ hYint hY1_cl
  have hY2_4 : 4 ≤ Y2.card := nc4_comp_card_ge4 G Y Y2 hY2_sub ⟨y2.1, hy2_Y2⟩ hYint hY2_cl
  have hYsum_card : Y1.card + Y2.card = Y.card := by
    dsimp only [Y2]; have := Finset.card_sdiff_add_card_eq_card hY1_sub; omega
  have hnoY12 : ∀ a ∈ Y1, ∀ b ∈ Y2, ¬ G.Adj a b := fun a ha b hb hab =>
    (Finset.mem_sdiff.mp hb).2 (hY1_cl a ha b (hY2_sub hb) hab)
  have hY1_int : ∀ v ∈ Y1, 3 ≤ (G.neighborFinset v ∩ Y1).card := fun v hv => by
    have hsub : G.neighborFinset v ∩ Y ⊆ G.neighborFinset v ∩ Y1 := fun w hw =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
        hY1_cl v hv w (Finset.mem_inter.mp hw).2 ((G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1)⟩
    exact (hYint v (hY1_sub hv)).trans (Finset.card_le_card hsub)
  have hY2_int : ∀ v ∈ Y2, 3 ≤ (G.neighborFinset v ∩ Y2).card := fun v hv => by
    have hsub : G.neighborFinset v ∩ Y ⊆ G.neighborFinset v ∩ Y2 := fun w hw =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
        hY2_cl v hv w (Finset.mem_inter.mp hw).2 ((G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1)⟩
    exact (hYint v (hY2_sub hv)).trans (Finset.card_le_card hsub)
  refine nc10_three_block_X4 G hConn u z huz hnotuz X Y1 Y2
    ⟨huX, hzX⟩ ⟨fun h => huY (hY1_sub h), fun h => hzY (hY1_sub h)⟩
    ⟨fun h => huY (hY2_sub h), fun h => hzY (hY2_sub h)⟩
    (fun w hwz hwu => by
      rcases hpart w hwz hwu with hX | hY
      · exact Or.inl hX
      · by_cases h1 : w ∈ Y1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hY, h1⟩)))
    (fun a ha b hb => hnoXY a ha b (hY1_sub hb))
    (fun a ha b hb => hnoXY a ha b (hY2_sub hb))
    hnoY12 hX4 hXmin hXdom hY1_4 (by omega) hY2_4 (by omega) hY1_int hY2_int ?_ (by omega) hLs
  split_ifs <;> omega

/-! ## Part 3 — `8`-vertex `δ ≥ 3` fibre: `2`-CDS with deg-3 vertex, or `8`-path ending at deg-3, or `8`-cycle -/

private lemma deg_contra_fin8_nc10 {X : Type*} [Fintype X] [DecidableEq X]
    (H : SimpleGraph X) [DecidableRel H.Adj]
    (v : Fin 8 → X) (hinj : Function.Injective v) (hsurj : Function.Surjective v)
    (k : Fin 8) (S : Finset (Fin 8)) (hdeg : S.card < H.degree (v k))
    (hsub : ∀ j : Fin 8, H.Adj (v k) (v j) → j ∈ S) : False := by
  have hle : (H.neighborFinset (v k)).card ≤ S.card := by
    calc (H.neighborFinset (v k)).card
        ≤ (S.image v).card := Finset.card_le_card fun w hw => by
          obtain ⟨j, rfl⟩ := hsurj w
          exact Finset.mem_image_of_mem v (hsub j ((H.mem_neighborFinset _ _).mp hw))
      _ ≤ S.card := Finset.card_image_le
  rw [H.card_neighborFinset_eq_degree] at hle
  omega

private lemma force_adj_fin8_nc10 {X : Type*} [Fintype X] [DecidableEq X]
    (H : SimpleGraph X) [DecidableRel H.Adj]
    (v : Fin 8 → X) (hinj : Function.Injective v) (hsurj : Function.Surjective v)
    (k t : Fin 8) (S : Finset (Fin 8)) (htS : t ∈ S) (hdeg : S.card ≤ H.degree (v k))
    (hsub : ∀ j : Fin 8, H.Adj (v k) (v j) → j ∈ S) : H.Adj (v k) (v t) := by
  by_contra hnt
  refine deg_contra_fin8_nc10 H v hinj hsurj k (S.erase t) ?_ ?_
  · rw [Finset.card_erase_of_mem htS]
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨t, htS⟩
    omega
  · intro j hj
    exact Finset.mem_erase.mpr ⟨fun h => hnt (h ▸ hj), hsub j hj⟩

private lemma max_path_len_ge6_of_deg3_nc10 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC8 : C.card = 8) (hCconn : (G.induce (C : Set V)).Connected)
    (hdegC : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    {k : ℕ} (P : PathVec (G.induce (C : Set V)) k)
    (hmax : ∀ k', PathVec (G.induce (C : Set V)) k' → k' ≤ k) : 6 ≤ k := by
  let H := G.induce (C : Set V)
  have hcardC : Fintype.card (C : Set V) = C.card := Fintype.card_coe C
  have hH_min : ∀ u : (C : Set V), 3 ≤ H.degree u := fun u => by
    rw [induce_deg_eq_inter_nc10]; exact hdegC u.1 u.2
  by_contra hlt; push Not at hlt
  have hk_lt : k + 1 < Fintype.card (C : Set V) := by omega
  obtain ⟨mFin, w, hw, hmadj⟩ := exists_edge_from_path_outside H hCconn P (by omega)
  have hm1 : 1 ≤ mFin.1 := by
    by_contra h0
    have hm0 : mFin = 0 := Fin.ext (by change mFin.1 = 0; omega)
    rw [hm0] at hmadj
    exact max_path_not_adj_outside_start P hmax hw hmadj
  have hmk : mFin.1 < k := by
    by_contra hge
    have hmk_eq : mFin = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
    rw [hmk_eq] at hmadj
    have hrev_hw : w ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hw ⟨t.rev, ht⟩
    have hrev_adj : H.Adj (P.reverse.f 0) w := by rw [P.reverse_zero]; exact hmadj
    exact max_path_not_adj_outside_start P.reverse hmax hrev_hw hrev_adj
  have h0_in : ∀ u, H.Adj (P.f 0) u → u ∈ Set.range P.f := fun u hu => by
    by_contra hnot; exact max_path_not_adj_outside_start P hmax hnot hu
  have hk_in : ∀ u, H.Adj (P.f (Fin.last k)) u → u ∈ Set.range P.f := fun u hu => by
    by_contra hnot
    have hrev_not : u ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hnot ⟨t.rev, ht⟩
    have hrev_adj : H.Adj (P.reverse.f 0) u := by rw [P.reverse_zero]; exact hu
    exact max_path_not_adj_outside_start P.reverse hmax hrev_not hrev_adj
  have hdeg_sum : k + 1 ≤ H.degree (P.f 0) + H.degree (P.f (Fin.last k)) := by
    have := hH_min (P.f 0); have := hH_min (P.f (Fin.last k)); omega
  obtain ⟨i, h0i, hik⟩ := ore_pigeonhole_on_path H P h0_in hk_in hdeg_sum
  exact max_path_no_ore_swap P hmax hw mFin.2 hmadj i ⟨h0i, hik⟩

private lemma nc10_y8_2cds_or_hamPath_deg3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (hY8 : Y.card = 8) (hYconn : (G.induce (Y : Set V)).Connected)
    (hYint : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card) :
    (∃ D : Finset V, D ⊆ Y ∧ D.card = 2 ∧ IsConnectedSet G D ∧
      (∀ w ∈ Y, w ∈ D ∨ ∃ d ∈ D, G.Adj d w) ∧
      ∃ a ∈ D, (G.neighborFinset a ∩ Y).card = 3) ∨
    (∃ P : PathVec (G.induce (Y : Set V)) 7, (G.induce (Y : Set V)).degree (P.f (Fin.last 7)) = 3) ∨
    Nonempty (CycleVec (G.induce (Y : Set V)) 8) := by
  classical
  let H := G.induce (Y : Set V)
  have hcardY : Fintype.card (Y : Set V) = 8 := (Fintype.card_coe Y).trans hY8
  have hdegH : ∀ u : (Y : Set V), 3 ≤ H.degree u := fun u => by
    rw [induce_deg_eq_inter_nc10]; exact hYint u.1 u.2
  have hex_k : ∃ k : ℕ, Nonempty (PathVec H k) ∧ ∀ k', PathVec H k' → k' ≤ k := by
    let S : Finset ℕ := (Finset.range 9).filter (fun k => Nonempty (PathVec H k))
    have h0S : 0 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
      exact ⟨⟨fun _ => ⟨y0, hy0⟩, fun i j _ => Fin.ext (by omega), fun i => Fin.elim0 i⟩⟩
    obtain ⟨k, hkS, hkmax⟩ := Finset.exists_max_image S id ⟨0, h0S⟩
    refine ⟨k, (Finset.mem_filter.mp hkS).2, fun k' P' => ?_⟩
    have hk'8 : k' < 9 := by
      have hle := Fintype.card_le_of_injective P'.f P'.inj
      rw [Fintype.card_fin, hcardY] at hle; omega
    exact hkmax k' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk'8, ⟨P'⟩⟩)
  obtain ⟨k, ⟨P⟩, hmax⟩ := hex_k
  have hk_ge6 : 6 ≤ k := max_path_len_ge6_of_deg3_nc10 G Y hY8 hYconn hYint P hmax
  have hk_le7 : k ≤ 7 := by
    have hle := Fintype.card_le_of_injective P.f P.inj
    rw [Fintype.card_fin, hcardY] at hle; omega
  rcases (by omega : k = 6 ∨ k = 7) with rfl | rfl
  · left
    have hnotall : ∃ w : (Y : Set V), w ∉ Set.range P.f := by
      by_contra hall; push Not at hall
      have h1 := Finset.card_le_card (fun w _ => by
        obtain ⟨j, rfl⟩ := hall w; exact Finset.mem_image_of_mem P.f (Finset.mem_univ j) :
        Finset.univ ⊆ Finset.univ.image P.f)
      rw [Finset.card_univ, hcardY, Finset.card_image_of_injective _ P.inj, Finset.card_univ, Fintype.card_fin] at h1
      omega
    obtain ⟨w, hwP⟩ := hnotall
    let v : Fin 8 → (Y : Set V) := fun i =>
      if h : i.val < 7 then P.f ⟨i.val, h⟩ else w
    have hvinj : Function.Injective v := fun i j hij => by
      by_cases hi : i.val < 7 <;> by_cases hj : j.val < 7
      · simp only [v, dif_pos hi, dif_pos hj] at hij
        have := congrArg Fin.val (P.inj hij); ext; exact this
      · simp only [v, dif_pos hi, dif_neg hj] at hij; exact absurd ⟨⟨i.val, hi⟩, hij⟩ hwP
      · simp only [v, dif_neg hi, dif_pos hj] at hij; exact absurd ⟨⟨j.val, hj⟩, hij.symm⟩ hwP
      · ext; omega
    have hvsurj : Function.Surjective v :=
      ((Fintype.bijective_iff_injective_and_card v).mpr ⟨hvinj, by rw [Fintype.card_fin, hcardY]⟩).2
    have e01 : H.Adj (v 0) (v 1) := by dsimp [v]; exact P.adj 0
    have e12 : H.Adj (v 1) (v 2) := by dsimp [v]; exact P.adj 1
    have e23 : H.Adj (v 2) (v 3) := by dsimp [v]; exact P.adj 2
    have e34 : H.Adj (v 3) (v 4) := by dsimp [v]; exact P.adj 3
    have e45 : H.Adj (v 4) (v 5) := by dsimp [v]; exact P.adj 4
    have e56 : H.Adj (v 5) (v 6) := by dsimp [v]; exact P.adj 5
    have hno_p8 : ∀ (perm : Fin 8 → Fin 8), Function.Injective perm →
        (∀ i : Fin 7, H.Adj (v (perm i.castSucc)) (v (perm i.succ))) → False := fun perm hp hs => by
      have := hmax 7 ⟨fun i => v (perm i), hvinj.comp hp, hs⟩; omega
    have hw0 : ¬ H.Adj (v 7) (v 0) := fun h => hno_p8 ![7,0,1,2,3,4,5,6] (by decide) fun j => by
      fin_cases j <;> first | exact h | exact e01 | exact e12 | exact e23 | exact e34 | exact e45 | exact e56
    have hw6 : ¬ H.Adj (v 7) (v 6) := fun h => hno_p8 ![0,1,2,3,4,5,6,7] (by decide) fun j => by
      fin_cases j <;> first | exact h.symm | exact e01 | exact e12 | exact e23 | exact e34 | exact e45 | exact e56
    have hw12 : ¬ (H.Adj (v 7) (v 1) ∧ H.Adj (v 7) (v 2)) := fun ⟨ha, hb⟩ =>
      hno_p8 ![0,1,7,2,3,4,5,6] (by decide) fun j => by
        fin_cases j <;> first | exact ha.symm | exact hb | exact e01 | exact e23 | exact e34 | exact e45 | exact e56
    have hw23 : ¬ (H.Adj (v 7) (v 2) ∧ H.Adj (v 7) (v 3)) := fun ⟨ha, hb⟩ =>
      hno_p8 ![0,1,2,7,3,4,5,6] (by decide) fun j => by
        fin_cases j <;> first | exact ha.symm | exact hb | exact e01 | exact e12 | exact e34 | exact e45 | exact e56
    have hw34 : ¬ (H.Adj (v 7) (v 3) ∧ H.Adj (v 7) (v 4)) := fun ⟨ha, hb⟩ =>
      hno_p8 ![0,1,2,3,7,4,5,6] (by decide) fun j => by
        fin_cases j <;> first | exact ha.symm | exact hb | exact e01 | exact e12 | exact e23 | exact e45 | exact e56
    have hw45 : ¬ (H.Adj (v 7) (v 4) ∧ H.Adj (v 7) (v 5)) := fun ⟨ha, hb⟩ =>
      hno_p8 ![0,1,2,3,4,7,5,6] (by decide) fun j => by
        fin_cases j <;> first | exact ha.symm | exact hb | exact e01 | exact e12 | exact e23 | exact e34 | exact e56
    have hw2 : ¬ H.Adj (v 7) (v 2) := fun h2 => by
      have h1 : ¬ H.Adj (v 7) (v 1) := fun h => hw12 ⟨h, h2⟩
      have h3 : ¬ H.Adj (v 7) (v 3) := fun h => hw23 ⟨h2, h⟩
      by_cases h4 : H.Adj (v 7) (v 4)
      · have h5 : ¬ H.Adj (v 7) (v 5) := fun h => hw45 ⟨h4, h⟩
        exact deg_contra_fin8_nc10 H v hvinj hvsurj 7 {2, 4} (by have := hdegH (v 7); simp; omega)
          fun j hj => by fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
      · exact deg_contra_fin8_nc10 H v hvinj hvsurj 7 {2, 5} (by have := hdegH (v 7); simp; omega)
          fun j hj => by fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
    have hw4 : ¬ H.Adj (v 7) (v 4) := fun h4 => by
      have h3 : ¬ H.Adj (v 7) (v 3) := fun h => hw34 ⟨h, h4⟩
      have h5 : ¬ H.Adj (v 7) (v 5) := fun h => hw45 ⟨h4, h⟩
      exact deg_contra_fin8_nc10 H v hvinj hvsurj 7 {1, 4} (by have := hdegH (v 7); simp; omega)
        fun j hj => by fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
    have hw_sub : ∀ j : Fin 8, H.Adj (v 7) (v j) → j ∈ ({1, 3, 5} : Finset (Fin 8)) := fun j hj => by
      fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
    have hw1 : H.Adj (v 7) (v 1) := force_adj_fin8_nc10 H v hvinj hvsurj 7 1 {1, 3, 5} (by simp)
      (by have := hdegH (v 7); simp; omega) hw_sub
    have hw3 : H.Adj (v 7) (v 3) := force_adj_fin8_nc10 H v hvinj hvsurj 7 3 {1, 3, 5} (by simp)
      (by have := hdegH (v 7); simp; omega) hw_sub
    have hw5 : H.Adj (v 7) (v 5) := force_adj_fin8_nc10 H v hvinj hvsurj 7 5 {1, 3, 5} (by simp)
      (by have := hdegH (v 7); simp; omega) hw_sub
    have hw_deg3 : (G.neighborFinset (v 7).1 ∩ Y).card = 3 := by
      rw [← induce_deg_eq_inter_nc10]
      change H.degree (v 7) = 3
      have hle : H.degree (v 7) ≤ 3 := by
        by_contra hgt
        exact deg_contra_fin8_nc10 H v hvinj hvsurj 7 {1, 3, 5} (by simp; omega) hw_sub
      have hge := hdegH (v 7); omega
    have h04 : ¬ H.Adj (v 0) (v 4) := fun h => hno_p8 ![7,3,2,1,0,4,5,6] (by decide) fun j => by
      fin_cases j <;> first | exact hw3 | exact e23.symm | exact e12.symm | exact e01.symm | exact h | exact e45 | exact e56
    have h24 : ¬ H.Adj (v 2) (v 4) := fun h => hno_p8 ![0,1,7,3,2,4,5,6] (by decide) fun j => by
      fin_cases j <;> first | exact e01 | exact hw1.symm | exact hw3 | exact e23.symm | exact h | exact e45 | exact e56
    have h46 : ¬ H.Adj (v 4) (v 6) := fun h => hno_p8 ![0,1,2,3,7,5,6,4] (by decide) fun j => by
      fin_cases j <;> first | exact e01 | exact e12 | exact e23 | exact hw3.symm | exact hw5 | exact e56 | exact h.symm
    have h41 : H.Adj (v 4) (v 1) := force_adj_fin8_nc10 H v hvinj hvsurj 4 1 {1, 3, 5} (by simp)
      (by have := hdegH (v 4); simp; omega) fun j hj => by
        fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
    have h06 : ¬ H.Adj (v 0) (v 6) := fun h => hno_p8 ![7,1,2,3,4,5,6,0] (by decide) fun j => by
      fin_cases j <;> first | exact hw1 | exact e12 | exact e23 | exact e34 | exact e45 | exact e56 | exact h.symm
    have h26 : ¬ H.Adj (v 2) (v 6) := fun h => hno_p8 ![0,1,7,5,4,3,2,6] (by decide) fun j => by
      fin_cases j <;> first | exact e01 | exact hw1.symm | exact hw5 | exact e45.symm | exact e34.symm | exact e23.symm | exact h
    have h61 : H.Adj (v 6) (v 1) := force_adj_fin8_nc10 H v hvinj hvsurj 6 1 {1, 3, 5} (by simp)
      (by have := hdegH (v 6); simp; omega) fun j hj => by
        fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
    let D : Finset V := {(v 7).1, (v 1).1}
    have hne71 : (v 7).1 ≠ (v 1).1 := fun h => H.loopless.irrefl (v 7) (Subtype.ext h ▸ hw1)
    refine ⟨D, fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact (v 7).2
        · rw [Finset.mem_singleton.mp hx1]; exact (v 1).2,
      Finset.card_pair hne71,
      isConnectedSet_insert_of_adj G (isConnectedSet_singleton_nc10 G (v 1).1) (Finset.mem_singleton_self _) hw1,
      fun y hy => ?_, (v 7).1, Finset.mem_insert_self _ _, hw_deg3⟩
    obtain ⟨j, hj⟩ := hvsurj ⟨y, hy⟩
    have hy_eq : y = (v j).1 := congrArg Subtype.val hj.symm
    rw [hy_eq]
    fin_cases j
    · exact Or.inr ⟨(v 1).1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), e01.symm⟩
    · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · exact Or.inr ⟨(v 1).1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), e12⟩
    · exact Or.inr ⟨(v 7).1, Finset.mem_insert_self _ _, hw3⟩
    · exact Or.inr ⟨(v 1).1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h41.symm⟩
    · exact Or.inr ⟨(v 7).1, Finset.mem_insert_self _ _, hw5⟩
    · exact Or.inr ⟨(v 1).1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h61.symm⟩
    · exact Or.inl (Finset.mem_insert_self _ _)
  · right
    by_cases hsum : H.degree (P.f 0) + H.degree (P.f (Fin.last 7)) ≤ 7
    · have h0ge := hdegH (P.f 0); have h7ge := hdegH (P.f (Fin.last 7))
      rcases (by omega : H.degree (P.f 0) = 3 ∨ H.degree (P.f (Fin.last 7)) = 3) with hd0 | hd7
      · left; exact ⟨P.reverse, by rw [P.reverse_last]; exact hd0⟩
      · left; exact ⟨P, hd7⟩
    · right
      have hvsurj : Function.Surjective P.f :=
        ((Fintype.bijective_iff_injective_and_card P.f).mpr ⟨P.inj, by rw [Fintype.card_fin, hcardY]⟩).2
      let A : Finset (Fin 7) := Finset.univ.filter (fun i : Fin 7 => H.Adj (P.f 0) (P.f i.succ))
      let M : Finset (Fin 7) := Finset.univ.filter (fun i : Fin 7 => H.Adj (P.f i.castSucc) (P.f (Fin.last 7)))
      have hA_card : A.card = H.degree (P.f 0) := by
        rw [← H.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun i _ => P.f i.succ) ?_ ?_ ?_
        · intro i hi; exact (H.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hi).2
        · intro i _ j _ h; exact Fin.succ_injective _ (P.inj h)
        · intro w hw; obtain ⟨j, rfl⟩ := hvsurj w
          have hj0 : j ≠ 0 := fun h => H.loopless.irrefl _ (h ▸ (H.mem_neighborFinset _ _).mp hw)
          refine ⟨j.pred hj0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          simpa using (H.mem_neighborFinset _ _).mp hw
      have hM_card : M.card = H.degree (P.f (Fin.last 7)) := by
        rw [← H.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun i _ => P.f i.castSucc) ?_ ?_ ?_
        · intro i hi; exact (H.mem_neighborFinset _ _).mpr ((Finset.mem_filter.mp hi).2).symm
        · intro i _ j _ h; exact Fin.castSucc_injective _ (P.inj h)
        · intro w hw; obtain ⟨j, rfl⟩ := hvsurj w
          have hjl : j ≠ Fin.last 7 := fun h => H.loopless.irrefl _ (h ▸ (H.mem_neighborFinset _ _).mp hw)
          refine ⟨j.castPred hjl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          simpa using ((H.mem_neighborFinset _ _).mp hw).symm
      have hAM_ne : (A ∩ M).Nonempty := by
        apply Finset.card_pos.mp
        have hu := Finset.card_union_add_card_inter A M
        have hle : (A ∪ M).card ≤ 7 :=
          (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
        omega
      obtain ⟨m, hm⟩ := hAM_ne
      have hmA : H.Adj (P.f 0) (P.f m.succ) := (Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).2
      have hmM : H.Adj (P.f m.castSucc) (P.f (Fin.last 7)) := (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2
      exact ⟨⟨by omega, fun i =>
        if h : i.val ≤ m.val then P.f ⟨m.val - i.val, by omega⟩ else P.f ⟨i.val, by omega⟩,
        fun i j hij => by
          by_cases hi : i.val ≤ m.val <;> by_cases hj : j.val ≤ m.val
          · simp only [dif_pos hi, dif_pos hj] at hij
            have hv := congrArg Fin.val (P.inj hij); simp at hv; ext; omega
          · simp only [dif_pos hi, dif_neg hj] at hij
            have hv := congrArg Fin.val (P.inj hij); simp at hv; omega
          · simp only [dif_neg hi, dif_pos hj] at hij
            have hv := congrArg Fin.val (P.inj hij); simp at hv; omega
          · simp only [dif_neg hi, dif_neg hj] at hij
            have hv := congrArg Fin.val (P.inj hij); simp at hv; ext; omega,
        fun i => by
          by_cases hi : i.val < m.val
          · have hi1 : i.val ≤ m.val := by omega
            have hn : (i.val + 1) % 8 = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hi2 : (i.val + 1) % 8 ≤ m.val := by omega
            simp only [dif_pos hi1, dif_pos hi2]
            have hstep := P.adj ⟨m.val - (i.val + 1), by omega⟩
            convert hstep.symm using 2 <;> ext <;> simp [hn] <;> omega
          · by_cases him : i.val = m.val
            · have hi1 : i.val ≤ m.val := by omega
              have hn : (i.val + 1) % 8 = m.val + 1 := by rw [him]; exact Nat.mod_eq_of_lt (by omega)
              have hi2 : ¬ (i.val + 1) % 8 ≤ m.val := by omega
              simp only [dif_pos hi1, dif_neg hi2]
              have hL : P.f ⟨m.val - i.val, by omega⟩ = P.f 0 := congrArg P.f (Fin.ext (by simp [him]))
              have hR : P.f ⟨(i.val + 1) % 8, Nat.mod_lt _ (by omega)⟩ = P.f m.succ :=
                congrArg P.f (Fin.ext (by simp [hn]))
              rw [hL, hR]; exact hmA
            · by_cases hil : i.val < 7
              · have hi1 : ¬ i.val ≤ m.val := by omega
                have hn : (i.val + 1) % 8 = i.val + 1 := Nat.mod_eq_of_lt (by omega)
                have hi2 : ¬ (i.val + 1) % 8 ≤ m.val := by omega
                simp only [dif_neg hi1, dif_neg hi2]
                have hstep := P.adj ⟨i.val, hil⟩
                convert hstep using 2 <;> ext <;> simp [hn]
              · have hi_eq : i.val = 7 := by omega
                have hi1 : ¬ i.val ≤ m.val := by omega
                have hi2 : (i.val + 1) % 8 ≤ m.val := by rw [hi_eq]; simp
                simp only [dif_neg hi1, dif_pos hi2]
                convert hmM.symm using 2 <;> ext <;> simp [hi_eq]⟩⟩

/-! ## Part 4 — Connected `Y` (`8 ≤ |Y| ≤ 10`) CDS builders (`both-anchor` and `single-anchor`) -/

private lemma nc10_R_nbr_split (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y D NY R : Finset V)
    (hNY : NY = (Y \ D).filter (fun w => ∃ d ∈ D, G.Adj d w))
    (hR : R = Y.filter (fun y => y ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d y))
    (r : V) (hr : r ∈ R) :
    (G.neighborFinset r ∩ Y ⊆ R.erase r ∪ NY.filter (fun w => G.Adj w r)) ∧
    Disjoint (R.erase r) (NY.filter (fun w => G.Adj w r)) ∧
    ((R.erase r).card + (NY.filter (fun w => G.Adj w r)).card ≤ (G.neighborFinset r ∩ Y).card →
      ∀ u ∈ R.erase r, G.Adj r u) := by
  have hrY : r ∈ Y := (hR ▸ hr |> Finset.mem_filter.mp).1
  have hrUnc := (hR ▸ hr |> Finset.mem_filter.mp).2
  have hsub : G.neighborFinset r ∩ Y ⊆ R.erase r ∪ NY.filter (fun w => G.Adj w r) := fun u hu => by
    have huY := (Finset.mem_inter.mp hu).2
    have hru : G.Adj r u := (G.mem_neighborFinset r u).mp (Finset.mem_inter.mp hu).1
    have hne : u ≠ r := fun h => G.loopless.irrefl r (h ▸ hru)
    by_cases huD : u ∈ D
    · exact absurd hru.symm (hrUnc.2 u huD)
    · by_cases huNY : u ∈ NY
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huNY, hru.symm⟩)
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hR ▸ Finset.mem_filter.mpr
          ⟨huY, huD, fun d hd hdu => huNY (hNY ▸ Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨huY, huD⟩, d, hd, hdu⟩)⟩⟩)
  have hdisj : Disjoint (R.erase r) (NY.filter (fun w => G.Adj w r)) :=
    Finset.disjoint_left.mpr fun u hu hnu => by
      have huD : u ∉ D := (hR ▸ (Finset.mem_erase.mp hu).2 |> Finset.mem_filter.mp).2.1
      have hno : ∀ d ∈ D, ¬ G.Adj d u := (hR ▸ (Finset.mem_erase.mp hu).2 |> Finset.mem_filter.mp).2.2
      obtain ⟨d, hd, hdu⟩ := (hNY ▸ (Finset.mem_filter.mp hnu).1 |> Finset.mem_filter.mp).2
      exact hno d hd hdu
  refine ⟨hsub, hdisj, fun hle u hu => ?_⟩
  have heq : G.neighborFinset r ∩ Y = R.erase r ∪ NY.filter (fun w => G.Adj w r) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_union_of_disjoint hdisj]; exact hle)
  exact (G.mem_neighborFinset r u).mp (Finset.mem_inter.mp (heq ▸ Finset.mem_union_left _ hu)).1

private lemma nc10_zero_NY_of_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (NY R : Finset V) (hNY_lt : NY.card < R.card)
    (h1 : ∀ w ∈ NY, (R.filter (fun r => G.Adj w r)).card ≤ 1) :
    ∃ r ∈ R, (NY.filter (fun w => G.Adj w r)).card = 0 := by
  have hsum_le : ∑ w ∈ NY, (R.filter (fun r => G.Adj w r)).card ≤ NY.card := by
    calc ∑ w ∈ NY, (R.filter (fun r => G.Adj w r)).card
        ≤ ∑ _w ∈ NY, 1 := Finset.sum_le_sum fun w hw => h1 w hw
      _ = NY.card := by simp
  have hsum_eq : ∑ w ∈ NY, (R.filter (fun r => G.Adj w r)).card =
      ∑ r ∈ R, (NY.filter (fun w => G.Adj w r)).card := by
    simp only [Finset.card_filter]; rw [Finset.sum_comm]
  by_contra hall; push Not at hall
  have hge : R.card ≤ ∑ r ∈ R, (NY.filter (fun w => G.Adj w r)).card := by
    calc R.card = ∑ _r ∈ R, 1 := by simp
      _ ≤ ∑ r ∈ R, (NY.filter (fun w => G.Adj w r)).card :=
        Finset.sum_le_sum fun r hr => Nat.pos_of_ne_zero (hall r hr)
  omega

private lemma pathVec_of_walk_isPath_nc10 {W : Type*} (H : SimpleGraph W)
    {u v : W} (p : H.Walk u v) (hp : p.IsPath) :
    ∃ P : PathVec H p.length, P.f 0 = u ∧ P.f (Fin.last p.length) = v := by
  refine ⟨{
    f := fun i => p.getVert i.1
    inj := fun i j hij => by
      dsimp only at hij
      have hi : i.1 < p.support.length := by rw [p.length_support]; exact i.2
      have hj : j.1 < p.support.length := by rw [p.length_support]; exact j.2
      have hgi : p.support[i.1]'hi = p.getVert i.1 :=
        (SimpleGraph.Walk.getVert_eq_support_getElem p (Nat.le_of_lt_succ i.2)).symm
      have hgj : p.support[j.1]'hj = p.getVert j.1 :=
        (SimpleGraph.Walk.getVert_eq_support_getElem p (Nat.le_of_lt_succ j.2)).symm
      rw [← hgi, ← hgj] at hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hp.support_nodup).mp hij)
    adj := fun i => SimpleGraph.Walk.adj_getVert_succ p i.2
  }, SimpleGraph.Walk.getVert_zero p, SimpleGraph.Walk.getVert_length p⟩

private lemma nc10_Y_cds_both_d_aux (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (hYconn : (G.induce (Y : Set V)).Connected)
    (Au Az : Finset V) (D : Finset V) (hDY : D ⊆ Y)
    (hAuD : (D ∩ Au).Nonempty) (hAzD : (D ∩ Az).Nonempty)
    (hDconn : IsConnectedSet G D) (hDc : D.card ≤ Y.card - 4)
    (R : Finset V) (hR_eq : R = Y.filter (fun y => y ∉ D ∧ ∀ x ∈ D, ¬ G.Adj x y))
    (hRle : R.card ≤ Y.card - 4 - D.card) :
    ∃ DY : Finset V, DY ⊆ Y ∧ DY.card ≤ Y.card - 4 ∧ IsConnectedSet G DY ∧
      (DY ∩ Au).Nonempty ∧ (DY ∩ Az).Nonempty ∧
      ∀ y ∈ Y, y ∈ DY ∨ ∃ d ∈ DY, G.Adj d y := by
  obtain ⟨a, ha⟩ := hAuD; obtain ⟨c, hc⟩ := hAzD
  obtain ⟨DY, hDYY, hDDY, hDYc, hDYconn, hDYdom⟩ :=
    extend_cds_budget_nc10 G Y hYconn (Y.card - 4 - D.card) D hDY ⟨a, (Finset.mem_inter.mp ha).1⟩ hDconn (hR_eq ▸ hRle)
  exact ⟨DY, hDYY, by omega, hDYconn,
    ⟨a, Finset.mem_inter.mpr ⟨hDDY (Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp ha).2⟩⟩,
    ⟨c, Finset.mem_inter.mpr ⟨hDDY (Finset.mem_inter.mp hc).1, (Finset.mem_inter.mp hc).2⟩⟩, hDYdom⟩

set_option maxHeartbeats 800000 in
private lemma nc10_Y_cds_both_d1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (hY8 : 8 ≤ Y.card) (hY10 : Y.card ≤ 10)
    (hYconn : (G.induce (Y : Set V)).Connected)
    (hYint : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card)
    (Au Az : Finset V) (hYdeg4 : ∀ v ∈ Y, v ∉ Au → v ∉ Az → 4 ≤ (G.neighborFinset v ∩ Y).card)
    (P : PathVec (G.induce (Y : Set V)) 1)
    (hP0_Au : (P.f 0).1 ∈ Au) (hPd_Az : (P.f (Fin.last 1)).1 ∈ Az)
    (hN0_ge2 : (((Y \ Finset.univ.image (fun i : Fin (1 + 1) => (P.f i).1)).filter
      (fun w => ∃ x ∈ Finset.univ.image (fun i : Fin (1 + 1) => (P.f i).1), G.Adj x w)).filter
      (fun w => G.Adj (P.f 0).1 w)).card ≥ 2)
    (hNd_ge2 : (((Y \ Finset.univ.image (fun i : Fin (1 + 1) => (P.f i).1)).filter
      (fun w => ∃ x ∈ Finset.univ.image (fun i : Fin (1 + 1) => (P.f i).1), G.Adj x w)).filter
      (fun w => G.Adj (P.f (Fin.last 1)).1 w)).card ≥ 2) :
    ∃ DY : Finset V, DY ⊆ Y ∧ DY.card ≤ Y.card - 4 ∧ IsConnectedSet G DY ∧
      (DY ∩ Au).Nonempty ∧ (DY ∩ Az).Nonempty ∧
      ∀ y ∈ Y, y ∈ DY ∨ ∃ d ∈ DY, G.Adj d y := by
  classical
  let hfinish_extend := nc10_Y_cds_both_d_aux G Y hYconn Au Az
  let D0 : Finset V := Finset.univ.image (fun i : Fin (1 + 1) => (P.f i).1)
  have hD0_sub : D0 ⊆ Y := fun y hy => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact (P.f i).2
  have hD0_card : D0.card = 1 + 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => P.inj (Subtype.ext h)), Finset.card_univ, Fintype.card_fin]
  have hD0_conn : IsConnectedSet G D0 := isConnectedSet_of_pathVec_nc10 G Y P
  have hD0_Au : (D0 ∩ Au).Nonempty :=
    ⟨(P.f 0).1, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ 0), hP0_Au⟩⟩
  have hD0_Az : (D0 ∩ Az).Nonempty :=
    ⟨(P.f (Fin.last 1)).1, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hPd_Az⟩⟩
  let NY : Finset V := (Y \ D0).filter (fun w => ∃ x ∈ D0, G.Adj x w)
  let R0 : Finset V := Y.filter (fun y => y ∉ D0 ∧ ∀ x ∈ D0, ¬ G.Adj x y)
  have hpart_D0 : D0.card + NY.card + R0.card = Y.card := by
    have hdisj1 : Disjoint D0 NY := Finset.disjoint_left.mpr fun x hx h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hx
    have hdisj2 : Disjoint (D0 ∪ NY) R0 := Finset.disjoint_left.mpr fun x hx h => by
      have hR := (Finset.mem_filter.mp h).2
      rcases Finset.mem_union.mp hx with hD | hN
      · exact hR.1 hD
      · obtain ⟨d', hd', hadj⟩ := (Finset.mem_filter.mp hN).2
        exact hR.2 d' hd' hadj
    have hunion : D0 ∪ NY ∪ R0 = Y := by
      ext y; constructor
      · intro h
        rcases Finset.mem_union.mp h with h1 | hR
        · rcases Finset.mem_union.mp h1 with hD | hN
          · exact hD0_sub hD
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hN).1).1
        · exact (Finset.mem_filter.mp hR).1
      · intro hy
        by_cases hyD : y ∈ D0
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hyD)
        · by_cases hyN : ∃ x ∈ D0, G.Adj x y
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy, hyD⟩, hyN⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, hyD, by push Not at hyN; exact hyN⟩)
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1] at hc
    exact hc
  have hN0_ge2' : 2 ≤ (NY.filter (fun w => G.Adj (P.f 0).1 w)).card := by convert hN0_ge2
  have hNd_ge2' : 2 ≤ (NY.filter (fun w => G.Adj (P.f (Fin.last 1)).1 w)).card := by convert hNd_ge2
  have hNY_ge2 : 2 ≤ NY.card :=
    hN0_ge2'.trans (Finset.card_le_card (Finset.filter_subset _ _))
  by_cases hNY3 : 3 ≤ NY.card
  · by_cases hRle : R0.card ≤ Y.card - 6
    · exact hfinish_extend D0 hD0_sub hD0_Au hD0_Az hD0_conn (by omega) R0 rfl (by omega)
    · -- `NY.card = 3`, `R0.card = Y.card - 5 ∈ {3, 4, 5}`
      have hNY_eq3 : NY.card = 3 := by omega
      have hR_eq : R0.card = Y.card - 5 := by omega
      by_cases h2hit : ∃ w ∈ NY, 2 ≤ (R0.filter (fun r => G.Adj w r)).card
      · obtain ⟨w, hwNY, hw2⟩ := h2hit
        have hwY : w ∈ Y := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwNY).1).1
        have hw_notD0 : w ∉ D0 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwNY).1).2
        obtain ⟨x, hxD0, hxw⟩ := (Finset.mem_filter.mp hwNY).2
        let D1 := insert w D0
        have hD1_card : D1.card = 3 := by dsimp [D1]; rw [Finset.card_insert_of_notMem hw_notD0, hD0_card]
        have hD1_sub : D1 ⊆ Y := Finset.insert_subset hwY hD0_sub
        have hD1_conn : IsConnectedSet G D1 := isConnectedSet_insert_of_adj G hD0_conn hxD0 hxw.symm
        let R1 := Y.filter (fun y => y ∉ D1 ∧ ∀ d ∈ D1, ¬ G.Adj d y)
        have hR1_sub : R1 ⊆ R0 \ R0.filter (fun r => G.Adj w r) := fun r hr => by
          obtain ⟨hrY, hrD1, hrno1⟩ := Finset.mem_filter.mp hr
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hrY, fun h => hrD1 (Finset.mem_insert_of_mem h),
            fun d hd => hrno1 d (Finset.mem_insert_of_mem hd)⟩,
            fun hf => hrno1 w (Finset.mem_insert_self _ _) (Finset.mem_filter.mp hf).2⟩
        have hR1_le : R1.card ≤ Y.card - 7 := by
          have h1 := Finset.card_le_card hR1_sub
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _)] at h1
          omega
        exact hfinish_extend D1 hD1_sub
          ⟨(P.f 0).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ 0)), hP0_Au⟩⟩
          ⟨(P.f (Fin.last 1)).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)), hPd_Az⟩⟩
          hD1_conn (by omega) R1 rfl (by omega)
      · push Not at h2hit
        have hw_le1 : ∀ w ∈ NY, (R0.filter (fun r => G.Adj w r)).card ≤ 1 := fun w hw => by
          have := h2hit w hw; omega
        have hsum_le3 : ∑ w ∈ NY, (R0.filter (fun r => G.Adj w r)).card ≤ 3 := by
          calc ∑ w ∈ NY, (R0.filter (fun r => G.Adj w r)).card
              ≤ ∑ _w ∈ NY, 1 := Finset.sum_le_sum fun w hw => hw_le1 w hw
            _ = NY.card := by simp
            _ = 3 := hNY_eq3
        have hsum_eq : ∑ w ∈ NY, (R0.filter (fun r => G.Adj w r)).card =
            ∑ r ∈ R0, (NY.filter (fun w => G.Adj w r)).card := by
          simp only [Finset.card_filter]; rw [Finset.sum_comm]
        by_cases hY8e : Y.card = 8
        · -- `R0.card = 3`, `NY.card = 3`: every `r ∈ R0` has `= 1` in `NY` and hits all of `R0.erase r`!
          have hR3 : R0.card = 3 := by omega
          have hr_ge1 : ∀ r ∈ R0, 1 ≤ (NY.filter (fun w => G.Adj w r)).card := fun r hr => by
            obtain ⟨hsub, hdisj_rn, _⟩ := nc10_R_nbr_split G Y D0 NY R0 rfl rfl r hr
            have hc := Finset.card_le_card hsub
            rw [Finset.card_union_of_disjoint hdisj_rn, Finset.card_erase_of_mem hr, hR3] at hc
            have hdeg3 := hYint r (Finset.mem_filter.mp hr).1
            omega
          have hall_eq1 : ∀ r ∈ R0, (NY.filter (fun w => G.Adj w r)).card = 1 := fun r hr => by
            by_contra hne
            have h2 : 2 ≤ (NY.filter (fun w => G.Adj w r)).card := by have := hr_ge1 r hr; omega
            have hsum_ge4 : 4 ≤ ∑ x ∈ R0, (NY.filter (fun w => G.Adj w x)).card := by
              have h1 : ∑ x ∈ R0.erase r, 1 ≤ ∑ x ∈ R0.erase r, (NY.filter (fun w => G.Adj w x)).card :=
                Finset.sum_le_sum fun x hx => hr_ge1 x (Finset.mem_erase.mp hx).2
              rw [Finset.sum_const, Finset.card_erase_of_mem hr, hR3, smul_eq_mul, mul_one] at h1
              rw [← Finset.add_sum_erase R0 _ hr]; omega
            omega
          obtain ⟨r1, hr1⟩ := Finset.card_pos.mp (by omega : 0 < R0.card)
          obtain ⟨w1, hw1f⟩ := Finset.card_pos.mp (by have := hr_ge1 r1 hr1; omega : 0 < (NY.filter (fun w => G.Adj w r1)).card)
          have hw1NY : w1 ∈ NY := (Finset.mem_filter.mp hw1f).1
          have hw1r1 : G.Adj w1 r1 := (Finset.mem_filter.mp hw1f).2
          have hw1Y : w1 ∈ Y := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw1NY).1).1
          obtain ⟨x, hxD0, hxw1⟩ := (Finset.mem_filter.mp hw1NY).2
          have hr1Y : r1 ∈ Y := (Finset.mem_filter.mp hr1).1
          obtain ⟨_, _, hall_adj⟩ := nc10_R_nbr_split G Y D0 NY R0 rfl rfl r1 hr1
          have hr1_all : ∀ r ∈ R0.erase r1, G.Adj r1 r := hall_adj (by
            rw [Finset.card_erase_of_mem hr1, hR3, hall_eq1 r1 hr1]; exact hYint r1 hr1Y)
          let D2 := insert r1 (insert w1 D0)
          have hD2_conn : IsConnectedSet G D2 :=
            isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD0_conn hxD0 hxw1.symm)
              (Finset.mem_insert_self _ _) hw1r1.symm
          have hD2_sub : D2 ⊆ Y := Finset.insert_subset hr1Y (Finset.insert_subset hw1Y hD0_sub)
          have hD2_card : D2.card ≤ 4 := by
            dsimp only [D2]
            have h1 := Finset.card_insert_le r1 (insert w1 D0)
            have h2 := Finset.card_insert_le w1 D0
            omega
          refine hfinish_extend D2 hD2_sub
            ⟨(P.f 0).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem _ (Finset.mem_univ 0))), hP0_Au⟩⟩
            ⟨(P.f (Fin.last 1)).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem _ (Finset.mem_univ _))), hPd_Az⟩⟩
            hD2_conn (by omega) _ rfl ?_
          have hR2_0 : Y.filter (fun y => y ∉ D2 ∧ ∀ d ∈ D2, ¬ G.Adj d y) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro r hr
            obtain ⟨hrY, hrD2, hrno⟩ := Finset.mem_filter.mp hr
            have hrR0 : r ∈ R0 := Finset.mem_filter.mpr ⟨hrY,
              fun h => hrD2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)),
              fun d hd => hrno d (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd))⟩
            have hr_ne : r ≠ r1 := fun h => hrD2 (h ▸ Finset.mem_insert_self _ _)
            exact hrno r1 (Finset.mem_insert_self _ _) (hr1_all r (Finset.mem_erase.mpr ⟨hr_ne, hrR0⟩))
          rw [hR2_0, Finset.card_empty]; omega
        · -- `Y.card ∈ {9, 10}`, `NY.card = 3`, `R0.card ∈ {4, 5}`: `∃ r1 ∈ R0` with `0` nbrs in `NY`!
          obtain ⟨r1, hr1R0, hr1_zero⟩ := nc10_zero_NY_of_sum G NY R0 (by omega) hw_le1
          have hr1Y : r1 ∈ Y := (Finset.mem_filter.mp hr1R0).1
          have hdeg_r1 := hYint r1 hr1Y
          obtain ⟨_, _, hall_adj⟩ := nc10_R_nbr_split G Y D0 NY R0 rfl rfl r1 hr1R0
          -- By connectivity of `Y`, `∃ w0 ∈ NY, r0 ∈ R0, w0 ~ r0`!
          obtain ⟨r0_mem, hr0_mem⟩ := Finset.card_pos.mp (by omega : 0 < R0.card)
          obtain ⟨w0, hw0Y, ⟨dw, hdwD0, hdww⟩, r0, hr0Y, hr0_unc, hw0r0⟩ :=
            exists_edge_into_uncovered_nc10 G Y hYconn D0 hD0_sub
              ⟨(P.f 0).1, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
              (Finset.mem_filter.mp hr0_mem).1 (Finset.mem_filter.mp hr0_mem).2
          have hw0_notD0 : w0 ∉ D0 := fun h => hr0_unc.2 w0 h hw0r0
          have hw0NY : w0 ∈ NY := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw0Y, hw0_notD0⟩, dw, hdwD0, hdww⟩
          have hr0R0 : r0 ∈ R0 := Finset.mem_filter.mpr ⟨hr0Y, hr0_unc⟩
          have hr0_ne_r1 : r0 ≠ r1 := fun h => by
            have hm : w0 ∈ NY.filter (fun w => G.Adj w r1) := Finset.mem_filter.mpr ⟨hw0NY, h ▸ hw0r0⟩
            rw [Finset.card_eq_zero.mp hr1_zero] at hm; exact Finset.notMem_empty _ hm
          by_cases hY9e : Y.card = 9
          · -- `R0.card = 4`: `r1` hits ALL `3` others of `R0` (`r1 ~ r0`), so `{P0, P1, w0, r0, r1}` (`card ≤ 5`) works!
            have hR4 : R0.card = 4 := by omega
            have hr1_all : ∀ r ∈ R0.erase r1, G.Adj r1 r := hall_adj (by
              rw [Finset.card_erase_of_mem hr1R0, hR4, hr1_zero]; exact hdeg_r1)
            have hr1r0 : G.Adj r1 r0 := hr1_all r0 (Finset.mem_erase.mpr ⟨hr0_ne_r1, hr0R0⟩)
            let D2 := insert r1 (insert r0 (insert w0 D0))
            have hD2_conn : IsConnectedSet G D2 :=
              isConnectedSet_insert_of_adj G
                (isConnectedSet_insert_of_adj G
                  (isConnectedSet_insert_of_adj G hD0_conn hdwD0 hdww.symm)
                  (Finset.mem_insert_self _ _) hw0r0.symm)
                (Finset.mem_insert_self _ _) hr1r0
            have hD2_sub : D2 ⊆ Y := Finset.insert_subset hr1Y (Finset.insert_subset hr0Y (Finset.insert_subset hw0Y hD0_sub))
            have hD2_card : D2.card ≤ 5 := by
              dsimp only [D2]
              have h1 := Finset.card_insert_le r1 (insert r0 (insert w0 D0))
              have h2 := Finset.card_insert_le r0 (insert w0 D0)
              have h3 := Finset.card_insert_le w0 D0; omega
            refine hfinish_extend D2 hD2_sub
              ⟨(P.f 0).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ 0)))), hP0_Au⟩⟩
              ⟨(P.f (Fin.last 1)).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))), hPd_Az⟩⟩
              hD2_conn (by omega) _ rfl ?_
            have hR2_0 : Y.filter (fun y => y ∉ D2 ∧ ∀ d ∈ D2, ¬ G.Adj d y) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro r hr; obtain ⟨hrY, hrD2, hrno⟩ := Finset.mem_filter.mp hr
              have hrR0 : r ∈ R0 := Finset.mem_filter.mpr ⟨hrY,
                fun h => hrD2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))),
                fun d hd => hrno d (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd)))⟩
              have hr_ne : r ≠ r1 := fun h => hrD2 (h ▸ Finset.mem_insert_self _ _)
              exact hrno r1 (Finset.mem_insert_self _ _) (hr1_all r (Finset.mem_erase.mpr ⟨hr_ne, hrR0⟩))
            rw [hR2_0, Finset.card_empty]; omega
          · -- `Y.card = 10`, `R0.card = 5`:
            have hY10e : Y.card = 10 := by omega
            have hR5 : R0.card = 5 := by omega
            -- If `r0 ~ r1`: `{P0, P1, w0, r0, r1}` (`card ≤ 5`) leaves `≤ 1` vertex of `R0` (`deg_{R0}(r1) ≥ 3`), so `extend` finishes!
            by_cases hr1r0 : G.Adj r1 r0
            · let D2 := insert r1 (insert r0 (insert w0 D0))
              have hD2_conn : IsConnectedSet G D2 :=
                isConnectedSet_insert_of_adj G
                  (isConnectedSet_insert_of_adj G
                    (isConnectedSet_insert_of_adj G hD0_conn hdwD0 hdww.symm)
                    (Finset.mem_insert_self _ _) hw0r0.symm)
                  (Finset.mem_insert_self _ _) hr1r0
              have hD2_sub : D2 ⊆ Y := Finset.insert_subset hr1Y (Finset.insert_subset hr0Y (Finset.insert_subset hw0Y hD0_sub))
              have hD2_card : D2.card ≤ 5 := by
                dsimp only [D2]
                have h1 := Finset.card_insert_le r1 (insert r0 (insert w0 D0))
                have h2 := Finset.card_insert_le r0 (insert w0 D0)
                have h3 := Finset.card_insert_le w0 D0; omega
              let R2 := Y.filter (fun y => y ∉ D2 ∧ ∀ d ∈ D2, ¬ G.Adj d y)
              have hR2_sub : R2 ⊆ (R0.erase r1) \ (G.neighborFinset r1 ∩ Y) := fun r hr => by
                obtain ⟨hrY, hrD2, hrno⟩ := Finset.mem_filter.mp hr
                have hrR0 : r ∈ R0 := Finset.mem_filter.mpr ⟨hrY,
                  fun h => hrD2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))),
                  fun d hd => hrno d (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd)))⟩
                have hr_ne : r ≠ r1 := fun h => hrD2 (h ▸ Finset.mem_insert_self _ _)
                exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hr_ne, hrR0⟩, fun hm =>
                  hrno r1 (Finset.mem_insert_self _ _) ((G.mem_neighborFinset r1 r).mp (Finset.mem_inter.mp hm).1)⟩
              have hN_sub : G.neighborFinset r1 ∩ Y ⊆ R0.erase r1 := fun u hu => by
                obtain ⟨hsub1, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 rfl rfl r1 hr1R0
                rcases Finset.mem_union.mp (hsub1 hu) with h | h
                · exact h
                · rw [Finset.card_eq_zero.mp hr1_zero] at h; exact absurd h (Finset.notMem_empty _)
              have hR2_le : R2.card ≤ 1 := by
                have h1 := Finset.card_le_card hR2_sub
                rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hN_sub, Finset.card_erase_of_mem hr1R0, hR5] at h1
                omega
              exact hfinish_extend D2 hD2_sub
                ⟨(P.f 0).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ 0)))), hP0_Au⟩⟩
                ⟨(P.f (Fin.last 1)).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))), hPd_Az⟩⟩
                hD2_conn (by omega) R2 rfl (by omega)
            · -- `r1 ≁ r0`: `r1` hits ALL 3 vertices of `(R0.erase r1).erase r0`!
              have hN_sub : G.neighborFinset r1 ∩ Y ⊆ (R0.erase r1).erase r0 := fun u hu => by
                obtain ⟨hsub1, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 rfl rfl r1 hr1R0
                rcases Finset.mem_union.mp (hsub1 hu) with h | h
                · refine Finset.mem_erase.mpr ⟨fun hur0 => ?_, h⟩
                  exact hr1r0 (hur0 ▸ (G.mem_neighborFinset r1 u).mp (Finset.mem_inter.mp hu).1)
                · rw [Finset.card_eq_zero.mp hr1_zero] at h; exact absurd h (Finset.notMem_empty _)
              have hN_eq : G.neighborFinset r1 ∩ Y = (R0.erase r1).erase r0 :=
                Finset.eq_of_subset_of_card_le hN_sub (by
                  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr0_ne_r1, hr0R0⟩),
                      Finset.card_erase_of_mem hr1R0, hR5]; exact hdeg_r1)
              have hr1_all3 : ∀ a ∈ (R0.erase r1).erase r0, G.Adj r1 a := fun a ha =>
                (G.mem_neighborFinset r1 a).mp (Finset.mem_inter.mp (hN_eq ▸ ha)).1
              by_cases hr0_has_a : ∃ a ∈ (R0.erase r1).erase r0, G.Adj r0 a
              · obtain ⟨a, ha3, hr0a⟩ := hr0_has_a
                have haY : a ∈ Y := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha3).2).2).1
                let D2 := insert r1 (insert a (insert r0 (insert w0 D0)))
                have hD2_conn : IsConnectedSet G D2 :=
                  isConnectedSet_insert_of_adj G
                    (isConnectedSet_insert_of_adj G
                      (isConnectedSet_insert_of_adj G
                        (isConnectedSet_insert_of_adj G hD0_conn hdwD0 hdww.symm)
                        (Finset.mem_insert_self _ _) hw0r0.symm)
                      (Finset.mem_insert_self _ _) hr0a.symm)
                    (Finset.mem_insert_self _ _) (hr1_all3 a ha3)
                have hD2_sub : D2 ⊆ Y := Finset.insert_subset hr1Y
                  (Finset.insert_subset haY (Finset.insert_subset hr0Y (Finset.insert_subset hw0Y hD0_sub)))
                have hD2_card : D2.card ≤ 6 := by
                  dsimp only [D2]
                  have h1 := Finset.card_insert_le r1 (insert a (insert r0 (insert w0 D0)))
                  have h2 := Finset.card_insert_le a (insert r0 (insert w0 D0))
                  have h3 := Finset.card_insert_le r0 (insert w0 D0)
                  have h4 := Finset.card_insert_le w0 D0; omega
                refine hfinish_extend D2 hD2_sub
                  ⟨(P.f 0).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                      (Finset.mem_image_of_mem _ (Finset.mem_univ 0))))), hP0_Au⟩⟩
                  ⟨(P.f (Fin.last 1)).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                      (Finset.mem_image_of_mem _ (Finset.mem_univ _))))), hPd_Az⟩⟩
                  hD2_conn (by omega) _ rfl ?_
                have hR2_0 : Y.filter (fun y => y ∉ D2 ∧ ∀ d ∈ D2, ¬ G.Adj d y) = ∅ := by
                  rw [Finset.eq_empty_iff_forall_notMem]; intro r hr
                  obtain ⟨hrY, hrD2, hrno⟩ := Finset.mem_filter.mp hr
                  have hrR0 : r ∈ R0 := Finset.mem_filter.mpr ⟨hrY,
                    fun h => hrD2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))),
                    fun d hd => hrno d (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd))))⟩
                  have hr_ne1 : r ≠ r1 := fun h => hrD2 (h ▸ Finset.mem_insert_self _ _)
                  have hr_ne0 : r ≠ r0 := fun h => hrD2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
                  exact hrno r1 (Finset.mem_insert_self _ _)
                    (hr1_all3 r (Finset.mem_erase.mpr ⟨hr_ne0, Finset.mem_erase.mpr ⟨hr_ne1, hrR0⟩⟩))
                rw [hR2_0, Finset.card_empty]; omega
              · -- `r0` hits `0` vertices of `R0.erase r0` ⇒ `N_Y(r0) = NY` (`NY.card = 3`), so `R0.erase r0` (`≠ ∅`) is disconnected!
                push Not at hr0_has_a
                obtain ⟨hsub0, hdisj0, _⟩ := nc10_R_nbr_split G Y D0 NY R0 rfl rfl r0 hr0R0
                have hsub0' : G.neighborFinset r0 ∩ Y ⊆ NY.filter (fun w => G.Adj w r0) := fun u hu => by
                  rcases Finset.mem_union.mp (hsub0 hu) with h | h
                  · have hu_ne1 : u ≠ r1 := fun h1 => hr1r0 (h1 ▸ (G.mem_neighborFinset r0 u).mp (Finset.mem_inter.mp hu).1).symm
                    exact absurd ((G.mem_neighborFinset r0 u).mp (Finset.mem_inter.mp hu).1)
                      (hr0_has_a u (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1, Finset.mem_erase.mpr ⟨hu_ne1, (Finset.mem_erase.mp h).2⟩⟩))
                  · exact h
                have hNY_r0 : NY.filter (fun w => G.Adj w r0) = NY :=
                  Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
                    (by have := (Finset.card_le_card hsub0').trans' (hYint r0 hr0Y); omega)
                -- Every `w ∈ NY` hits `r0`, and `∀ w ∈ NY, |N(w) ∩ R0| ≤ 1`, so NO `w ∈ NY` hits `R0.erase r0`!
                have hno_NY_R0e : ∀ w ∈ NY, ∀ r ∈ R0.erase r0, ¬ G.Adj w r := fun w hw r hr hwr => by
                  have hw' : w ∈ NY.filter (fun w => G.Adj w r0) := hNY_r0.symm ▸ hw
                  have hw_r0 : G.Adj w r0 := (Finset.mem_filter.mp hw').2
                  have h2 : 2 ≤ (R0.filter (fun x => G.Adj w x)).card :=
                    Finset.one_lt_card.mpr ⟨r0, Finset.mem_filter.mpr ⟨hr0R0, hw_r0⟩,
                      r, Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hr).2, hwr⟩, (Finset.mem_erase.mp hr).1.symm⟩
                  have := hw_le1 w hw; omega
                -- Thus `R0.erase r0` has NO edge leaving it in `Y`, contradicting `hYconn`!
                exfalso
                let L : Finset V := R0.erase r0
                have hr1L : r1 ∈ L := Finset.mem_erase.mpr ⟨hr0_ne_r1.symm, hr1R0⟩
                have hP0L : (P.f 0).1 ∉ L := fun h =>
                  (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2.1 (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
                obtain ⟨Wwalk⟩ := hYconn ⟨r1, hr1Y⟩ (P.f 0)
                have aux : ∀ {u1 v1 : (Y : Set V)} (Wk : (G.induce (Y : Set V)).Walk u1 v1), u1.1 ∈ L → v1.1 ∉ L →
                    ∃ a ∈ L, ∃ b ∈ Y, b ∉ L ∧ G.Adj a b := by
                  intro u1 v1 Wk; induction Wk with
                  | nil => intro hu hv; exact absurd hu hv
                  | @cons a1 b1 c1 hadj _ ih =>
                    intro ha1 hc1
                    by_cases hb1 : b1.1 ∈ L
                    · exact ih hb1 hc1
                    · exact ⟨a1.1, ha1, b1.1, b1.2, hb1, hadj⟩
                obtain ⟨a, haL, b, hbY, hbL, hab⟩ := aux Wwalk hr1L hP0L
                have haR0 := (Finset.mem_erase.mp haL).2
                by_cases hbD0 : b ∈ D0
                · exact (Finset.mem_filter.mp haR0).2.2 b hbD0 hab.symm
                · by_cases hbNY : b ∈ NY
                  · exact hno_NY_R0e b hbNY a haL hab.symm
                  · by_cases hbr0 : b = r0
                    · have ha_ne1 : a ≠ r1 := fun h => hr1r0 (h ▸ (hbr0 ▸ hab))
                      exact hr0_has_a a (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp haL).1,
                        Finset.mem_erase.mpr ⟨ha_ne1, haR0⟩⟩) (hbr0 ▸ hab).symm
                    · exact hbL (Finset.mem_erase.mpr ⟨hbr0, Finset.mem_filter.mpr ⟨hbY, hbD0, fun d hd hdb =>
                        hbNY (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hbY, hbD0⟩, d, hd, hdb⟩)⟩⟩)
  · -- `NY.card = 2`: `NY = {w₁, w₂}`, `P.f 0` and `P.f 1` both hit `w₁` and `w₂`!
    have hNY_eq2 : NY.card = 2 := by omega
    obtain ⟨w1, w2, hne12, hNY_pair⟩ := Finset.card_eq_two.mp hNY_eq2
    have hw1NY : w1 ∈ NY := hNY_pair ▸ Finset.mem_insert_self _ _
    have hw2NY : w2 ∈ NY := hNY_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hw1Y : w1 ∈ Y := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw1NY).1).1
    have hw2Y : w2 ∈ Y := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw2NY).1).1
    have hw1_notD0 : w1 ∉ D0 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw1NY).1).2
    have hw2_notD0 : w2 ∉ D0 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw2NY).1).2
    have hN0_eq : NY.filter (fun w => G.Adj (P.f 0).1 w) = NY :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hN1_eq : NY.filter (fun w => G.Adj (P.f (Fin.last 1)).1 w) = NY :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hP0w1 : G.Adj (P.f 0).1 w1 := (Finset.mem_filter.mp (hN0_eq ▸ hw1NY)).2
    have hP0w2 : G.Adj (P.f 0).1 w2 := (Finset.mem_filter.mp (hN0_eq ▸ hw2NY)).2
    have hP1w1 : G.Adj (P.f (Fin.last 1)).1 w1 := (Finset.mem_filter.mp (hN1_eq ▸ hw1NY)).2
    have hP1w2 : G.Adj (P.f (Fin.last 1)).1 w2 := (Finset.mem_filter.mp (hN1_eq ▸ hw2NY)).2
    let D1 := insert w2 (insert w1 D0)
    have hD1_sub : D1 ⊆ Y := Finset.insert_subset hw2Y (Finset.insert_subset hw1Y hD0_sub)
    have hD1_conn : IsConnectedSet G D1 :=
      isConnectedSet_insert_of_adj G
        (isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_image_of_mem _ (Finset.mem_univ 0)) hP0w1.symm)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ 0))) hP0w2.symm
    have hD1_card : D1.card = 4 := by
      dsimp [D1]; rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hw1_notD0, hD0_card]
      intro hm; rcases Finset.mem_insert.mp hm with h | h
      · exact hne12 h.symm
      · exact hw2_notD0 h
    have hD1_Au : (D1 ∩ Au).Nonempty := ⟨(P.f 0).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ 0))), hP0_Au⟩⟩
    have hD1_Az : (D1 ∩ Az).Nonempty := ⟨(P.f (Fin.last 1)).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))), hPd_Az⟩⟩
    let R1 := Y.filter (fun y => y ∉ D1 ∧ ∀ d ∈ D1, ¬ G.Adj d y)
    have hR1_sub_R0 : R1 ⊆ R0 := fun r hr => by
      obtain ⟨hrY, hrD1, hrno⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨hrY,
        fun h => hrD1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)),
        fun d hd => hrno d (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd))⟩
    have hR0_card : R0.card = Y.card - 4 := by omega
    -- Every `r ∈ R1` has `0` nbrs in `D0 ∪ {w₁, w₂}`, so `G.neighborFinset r ∩ Y ⊆ R0.erase r`!
    have hr1_degR0 : ∀ r ∈ R1, (G.neighborFinset r ∩ Y) ⊆ R0.erase r := fun r hr u hu => by
      obtain ⟨hsub, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 rfl rfl r (hR1_sub_R0 hr)
      rcases Finset.mem_union.mp (hsub hu) with h | h
      · exact h
      · exfalso
        have hw : u ∈ NY := (Finset.mem_filter.mp h).1
        have hadj : G.Adj u r := (Finset.mem_filter.mp h).2
        rw [hNY_pair] at hw
        rcases Finset.mem_insert.mp hw with hu1 | hu2
        · rw [hu1] at hadj
          exact (Finset.mem_filter.mp hr).2.2 w1 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hadj
        · rw [Finset.mem_singleton.mp hu2] at hadj
          exact (Finset.mem_filter.mp hr).2.2 w2 (Finset.mem_insert_self _ _) hadj
    by_cases hR1_le : R1.card ≤ Y.card - 8
    · exact hfinish_extend D1 hD1_sub hD1_Au hD1_Az hD1_conn (by omega) R1 rfl (by omega)
    · -- `R1.card > Y.card - 8`: `R1 ≠ ∅`, pick edge from `R0 \ R1` (`w ∈ {w₁, w₂}`) into `R1`!
      have hR1_ne : R1.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨r_pick, hr_pick⟩ := hR1_ne
      obtain ⟨x0, hx0Y, ⟨dx, hdxD1, hdx0⟩, r', hr'Y, hr'_unc, hx0r'⟩ :=
        exists_edge_into_uncovered_nc10 G Y hYconn D1 hD1_sub
          ⟨(P.f 0).1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ 0)))⟩
          (Finset.mem_filter.mp hr_pick).1 (Finset.mem_filter.mp hr_pick).2
      have hr'R1 : r' ∈ R1 := Finset.mem_filter.mpr ⟨hr'Y, hr'_unc⟩
      have hr'R0 : r' ∈ R0 := hR1_sub_R0 hr'R1
      have hx0_notD1 : x0 ∉ D1 := fun h => hr'_unc.2 x0 h hx0r'
      have hx0R0 : x0 ∈ R0 := Finset.mem_filter.mpr ⟨hx0Y,
        fun h => hx0_notD1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)),
        fun d hd hdx => by
          have hx0NY : x0 ∈ NY := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx0Y, fun h => hx0_notD1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))⟩, d, hd, hdx⟩
          rw [hNY_pair] at hx0NY
          rcases Finset.mem_insert.mp hx0NY with rfl | hx2
          · exact absurd (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hx0_notD1
          · rw [Finset.mem_singleton.mp hx2] at hx0_notD1; exact absurd (Finset.mem_insert_self _ _) hx0_notD1⟩
      -- Since `dx ∈ D1` and `G.Adj dx x0` and `x0 ∈ R0` (not adj to `D0`), `dx ∈ {w₁, w₂}`!
      have hdx_w12 : dx = w1 ∨ dx = w2 := by
        rcases Finset.mem_insert.mp hdxD1 with rfl | h1
        · exact Or.inr rfl
        · rcases Finset.mem_insert.mp h1 with rfl | h0
          · exact Or.inl rfl
          · exact absurd hdx0 ((Finset.mem_filter.mp hx0R0).2.2 dx h0)
      -- Helper given `w, w'` with `{w, w'} = {w₁, w₂}` and `G.Adj w x0`!
      have h5_of_w : ∀ (w w' : V), w ∈ NY → w' ∈ NY → w ≠ w' →
          G.Adj (P.f 0).1 w → G.Adj (P.f (Fin.last 1)).1 w →
          G.Adj (P.f 0).1 w' → G.Adj (P.f (Fin.last 1)).1 w' → G.Adj w x0 →
          ∃ D_out : Finset V, D_out ⊆ Y ∧ D_out.card ≤ Y.card - 4 ∧ IsConnectedSet G D_out ∧
            (D_out ∩ Au).Nonempty ∧ (D_out ∩ Az).Nonempty ∧ ∀ y ∈ Y, y ∈ D_out ∨ ∃ d ∈ D_out, G.Adj d y := by
        intro w w' hwNY hw'NY hww' hP0w hP1w hP0w' hP1w' hwx0
        have hwY : w ∈ Y := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwNY).1).1
        have hw'Y : w' ∈ Y := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw'NY).1).1
        have hNY_ww' : NY = {w, w'} := by
          have h1 : {w, w'} ⊆ NY := Finset.insert_subset hwNY (Finset.singleton_subset_iff.mpr hw'NY)
          exact (Finset.eq_of_subset_of_card_le h1 (by rw [Finset.card_pair hww', hNY_eq2])).symm
        -- Note: every `y ∈ Y \ R0` is `∈ D0` or `∈ {w, w'}` (hence dominated by `D0`!).
        have hcov_nonR0 : ∀ y ∈ Y, y ∉ R0 →
            y ∈ D0 ∨ G.Adj (P.f 0).1 y := fun y hy hyR0 => by
          by_cases hyD0 : y ∈ D0
          · exact Or.inl hyD0
          · have hyNY : y ∈ NY := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy, hyD0⟩, by
              by_contra hno; push Not at hno
              exact hyR0 (Finset.mem_filter.mpr ⟨hy, hyD0, hno⟩)⟩
            rw [hNY_ww'] at hyNY
            rcases Finset.mem_insert.mp hyNY with rfl | h2
            · exact Or.inr hP0w
            · rw [Finset.mem_singleton.mp h2]; exact Or.inr hP0w'
        by_cases hY8e : Y.card = 8
        · -- `b = 8`, `R0.card = 4`, need `card ≤ 4`!
          have hR4 : R0.card = 4 := by omega
          have hr'_all : ∀ r ∈ R0.erase r', G.Adj r' r := by
            intro r hr
            have heq : G.neighborFinset r' ∩ Y = R0.erase r' :=
              Finset.eq_of_subset_of_card_le (hr1_degR0 r' hr'R1)
                (by rw [Finset.card_erase_of_mem hr'R0, hR4]; exact hYint r' hr'Y)
            exact (G.mem_neighborFinset r' r).mp (Finset.mem_inter.mp (heq ▸ hr)).1
          let Dx0 := insert x0 (insert w D0)
          have hDx0_sub : Dx0 ⊆ Y := Finset.insert_subset hx0Y (Finset.insert_subset hwY hD0_sub)
          have hDx0_conn : IsConnectedSet G Dx0 :=
            isConnectedSet_insert_of_adj G
              (isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_image_of_mem _ (Finset.mem_univ 0)) hP0w.symm)
              (Finset.mem_insert_self _ _) hwx0.symm
          have hDx0_card : Dx0.card ≤ 4 := by
            dsimp only [Dx0]
            have h1 := Finset.card_insert_le x0 (insert w D0); have h2 := Finset.card_insert_le w D0; omega
          have hDx0_Au : (Dx0 ∩ Au).Nonempty := ⟨(P.f 0).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ 0))), hP0_Au⟩⟩
          have hDx0_Az : (Dx0 ∩ Az).Nonempty := ⟨(P.f (Fin.last 1)).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))), hPd_Az⟩⟩
          by_cases hDx0_dom : ∀ r ∈ R0, G.Adj w r ∨ G.Adj x0 r ∨ r = x0
          · refine ⟨Dx0, hDx0_sub, by omega, hDx0_conn, hDx0_Au, hDx0_Az, fun y hy => ?_⟩
            by_cases hyR0 : y ∈ R0
            · rcases hDx0_dom y hyR0 with h | h | rfl
              · exact Or.inr ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), h⟩
              · exact Or.inr ⟨x0, Finset.mem_insert_self _ _, h⟩
              · exact Or.inl (Finset.mem_insert_self _ _)
            · rcases hcov_nonR0 y hy hyR0 with hyD0 | h0y
              · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyD0))
              · exact Or.inr ⟨(P.f 0).1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_image_of_mem _ (Finset.mem_univ 0))), h0y⟩
          · push Not at hDx0_dom
            obtain ⟨r_star, hr_star_R0, hnw_s, hnx0_s, hne_x0_s⟩ := hDx0_dom
            have hr_star_Y : r_star ∈ Y := (Finset.mem_filter.mp hr_star_R0).1
            have hne_r'_s : r_star ≠ r' := fun h => hnx0_s (h ▸ hx0r')
            have hr'_s : G.Adj r' r_star := hr'_all r_star (Finset.mem_erase.mpr ⟨hne_r'_s, hr_star_R0⟩)
            have hx0_ne_r' : x0 ≠ r' := fun h => G.loopless.irrefl x0 (h ▸ hx0r')
            -- `(R0.erase r').erase x0` has 2 elements `{r_star, a}`!
            have hcard_2 : (((R0.erase r').erase x0).erase r_star).card = 1 := by
              have h1 : x0 ∈ R0.erase r' := Finset.mem_erase.mpr ⟨hx0_ne_r', hx0R0⟩
              have h2 : r_star ∈ (R0.erase r').erase x0 :=
                Finset.mem_erase.mpr ⟨hne_x0_s, Finset.mem_erase.mpr ⟨hne_r'_s, hr_star_R0⟩⟩
              rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, Finset.card_erase_of_mem hr'R0, hR4]
            obtain ⟨a, ha_mem⟩ := Finset.card_eq_one.mp hcard_2
            have ha_er : a ∈ ((R0.erase r').erase x0).erase r_star := ha_mem ▸ Finset.mem_singleton_self _
            have ha_ne_s : a ≠ r_star := (Finset.mem_erase.mp ha_er).1
            have ha_ne_x0 : a ≠ x0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha_er).2).1
            have ha_ne_r' : a ≠ r' := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha_er).2).2).1
            have haR0 : a ∈ R0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha_er).2).2).2
            have haY : a ∈ Y := (Finset.mem_filter.mp haR0).1
            have hr'_a : G.Adj r' a := hr'_all a (Finset.mem_erase.mpr ⟨ha_ne_r', haR0⟩)
            -- `N_Y(r_star) ⊆ {w', r', a}` and `deg_Y(r_star) ≥ 3` ⇒ `N_Y(r_star) = {w', r', a}` and `r_star ∈ Au ∪ Az`!
            have hNs_sub : G.neighborFinset r_star ∩ Y ⊆ {w', r', a} := fun u hu => by
              obtain ⟨hsub_s, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 rfl rfl r_star hr_star_R0
              rcases Finset.mem_union.mp (hsub_s hu) with h | h
              · have huR0 := (Finset.mem_erase.mp h).2
                have hu_nes := (Finset.mem_erase.mp h).1
                by_cases hur' : u = r'
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _ |> fun hh => hur' ▸ hh)
                · by_cases hua : u = a
                  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hua))
                  · by_cases hux0 : u = x0
                    · exact absurd (hux0 ▸ (G.mem_neighborFinset r_star u).mp (Finset.mem_inter.mp hu).1).symm hnx0_s
                    · exfalso
                      have hum : u ∈ ((R0.erase r').erase x0).erase r_star :=
                        Finset.mem_erase.mpr ⟨hu_nes, Finset.mem_erase.mpr ⟨hux0, Finset.mem_erase.mpr ⟨hur', huR0⟩⟩⟩
                      rw [ha_mem, Finset.mem_singleton] at hum; exact hua hum
              · have huNY := (Finset.mem_filter.mp h).1
                have hadj := (Finset.mem_filter.mp h).2
                rw [hNY_ww'] at huNY
                rcases Finset.mem_insert.mp huNY with rfl | huw'
                · exact absurd hadj hnw_s
                · rw [Finset.mem_singleton.mp huw']; exact Finset.mem_insert_self _ _
            have hcard_3 : ({w', r', a} : Finset V).card ≤ 3 := by
              have h1 := Finset.card_insert_le w' {r', a}; have h2 := Finset.card_insert_le r' {a}; rw [Finset.card_singleton] at h2; omega
            have hNs_eq : G.neighborFinset r_star ∩ Y = {w', r', a} :=
              Finset.eq_of_subset_of_card_le hNs_sub (by have := hYint r_star hr_star_Y; omega)
            have hw's : G.Adj w' r_star :=
              ((G.mem_neighborFinset r_star w').mp (Finset.mem_inter.mp (hNs_eq ▸ Finset.mem_insert_self _ _)).1).symm
            have has : G.Adj a r_star :=
              ((G.mem_neighborFinset r_star a).mp (Finset.mem_inter.mp (hNs_eq ▸ Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).1).symm
            have hs_deg3 : (G.neighborFinset r_star ∩ Y).card = 3 := by
              have := Finset.card_le_card hNs_sub
              have := hYint r_star hr_star_Y; omega
            have hs_anc : r_star ∈ Au ∨ r_star ∈ Az := by
              by_contra hno; push Not at hno
              have := hYdeg4 r_star hr_star_Y hno.1 hno.2; omega
            -- `deg_Y(x0) ≥ 3` and `N_Y(x0) ⊆ {w, w', r', a}` (since `x0 ≁ r_star`) ⇒ `x0 ~ w' ∨ x0 ~ a`!
            have hx0_hit : G.Adj w' x0 ∨ G.Adj a x0 := by
              by_contra hno; push Not at hno
              have hNx0_sub : G.neighborFinset x0 ∩ Y ⊆ {w, r'} := fun u hu => by
                obtain ⟨hsub_x, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 rfl rfl x0 hx0R0
                rcases Finset.mem_union.mp (hsub_x hu) with h | h
                · have huR0 := (Finset.mem_erase.mp h).2
                  have hu_nex := (Finset.mem_erase.mp h).1
                  by_cases hur' : u = r'
                  · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hur')
                  · by_cases hus : u = r_star
                    · exact absurd (hus ▸ (G.mem_neighborFinset x0 u).mp (Finset.mem_inter.mp hu).1) hnx0_s
                    · exfalso
                      have hum : u ∈ ((R0.erase r').erase x0).erase r_star :=
                        Finset.mem_erase.mpr ⟨hus, Finset.mem_erase.mpr ⟨hu_nex, Finset.mem_erase.mpr ⟨hur', huR0⟩⟩⟩
                      rw [ha_mem, Finset.mem_singleton] at hum
                      exact hno.2 (hum ▸ (G.mem_neighborFinset x0 u).mp (Finset.mem_inter.mp hu).1).symm
                · have huNY := (Finset.mem_filter.mp h).1
                  have hadj := (Finset.mem_filter.mp h).2
                  rw [hNY_ww'] at huNY
                  rcases Finset.mem_insert.mp huNY with rfl | huw'
                  · exact Finset.mem_insert_self _ _
                  · rw [Finset.mem_singleton.mp huw'] at hadj; exact absurd hadj hno.1
              have hle2 : (G.neighborFinset x0 ∩ Y).card ≤ 2 :=
                (Finset.card_le_card hNx0_sub).trans Finset.card_le_two
              have := hYint x0 hx0Y; omega
            -- Build `{end_p, w', r_star, a}` (`card ≤ 4`): covers `D0, w, w', r_star, a, r', x0`!
            have hbuild : ∀ (ep : V) (hepD0 : ep ∈ D0) (hepY : ep ∈ Y) (hepw' : G.Adj ep w')
                (hAu_hit : r_star ∈ Au ∨ ep ∈ Au) (hAz_hit : r_star ∈ Az ∨ ep ∈ Az),
                ∃ D_out : Finset V, D_out ⊆ Y ∧ D_out.card ≤ 4 ∧ IsConnectedSet G D_out ∧
                  (D_out ∩ Au).Nonempty ∧ (D_out ∩ Az).Nonempty ∧ ∀ y ∈ Y, y ∈ D_out ∨ ∃ d ∈ D_out, G.Adj d y := by
              intro ep hepD0 hepY hepw' hAu_h hAz_h
              let D2 : Finset V := {ep, w', r_star, a}
              have hD2_sub : D2 ⊆ Y := Finset.insert_subset hepY (Finset.insert_subset hw'Y
                (Finset.insert_subset hr_star_Y (Finset.singleton_subset_iff.mpr haY)))
              have hD2_card : D2.card ≤ 4 := by
                dsimp only [D2]
                have h1 := Finset.card_insert_le ep {w', r_star, a}
                have h2 := Finset.card_insert_le w' {r_star, a}
                have h3 := Finset.card_insert_le r' {a} -- wait `r_star`!
                have h3' := Finset.card_insert_le r_star {a}; rw [Finset.card_singleton] at h3'
                omega
              have hD2_conn : IsConnectedSet G D2 :=
                isConnectedSet_insert_of_adj G
                  (isConnectedSet_insert_of_adj G
                    (isConnectedSet_insert_of_adj G (isConnectedSet_singleton_nc10 G a)
                      (Finset.mem_singleton_self _) has.symm)
                    (Finset.mem_insert_self _ _) hw's)
                  (Finset.mem_insert_self _ _) hepw'
              refine ⟨D2, hD2_sub, hD2_card, hD2_conn, ?_, ?_, fun y hy => ?_⟩
              · rcases hAu_h with h | h
                · exact ⟨r_star, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), h⟩⟩
                · exact ⟨ep, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, h⟩⟩
              · rcases hAz_h with h | h
                · exact ⟨r_star, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), h⟩⟩
                · exact ⟨ep, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, h⟩⟩
              · by_cases hyD0 : y ∈ D0
                · by_cases hyep : y = ep
                  · exact Or.inl (hyep ▸ Finset.mem_insert_self _ _)
                  · -- `D0 = {P0, P1}` and `P0 ~ P1`, so `ep` dominates the other vertex of `D0`!
                    have hD0_adj : G.Adj ep y := by
                      obtain ⟨ie, _, hie⟩ := Finset.mem_image.mp hepD0
                      obtain ⟨iy, _, hiy⟩ := Finset.mem_image.mp hyD0
                      rw [← hie, ← hiy]
                      have hne_i : ie ≠ iy := fun h => hyep (by rw [← hiy, ← hie, h])
                      fin_cases ie <;> fin_cases iy
                      · exact absurd rfl hne_i
                      · exact P.adj 0
                      · exact (P.adj 0).symm
                      · exact absurd rfl hne_i
                    exact Or.inr ⟨ep, Finset.mem_insert_self _ _, hD0_adj⟩
                · by_cases hyNY : y ∈ NY
                  · rw [hNY_ww'] at hyNY
                    rcases Finset.mem_insert.mp hyNY with hyw | hyw'
                    · have hep_w : G.Adj ep w := by
                        obtain ⟨ie, _, hie⟩ := Finset.mem_image.mp hepD0
                        rw [← hie]; fin_cases ie; exact hP0w; exact hP1w
                      exact Or.inr ⟨ep, Finset.mem_insert_self _ _, hyw ▸ hep_w⟩
                    · rw [Finset.mem_singleton.mp hyw']
                      exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                  · have hyR0 : y ∈ R0 := Finset.mem_filter.mpr ⟨hy, hyD0, fun d hd hdy =>
                      hyNY (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy, hyD0⟩, d, hd, hdy⟩)⟩
                    by_cases hy_s : y = r_star
                    · exact Or.inl (hy_s ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
                    · by_cases hy_a : y = a
                      · exact Or.inl (hy_a ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
                      · by_cases hy_r' : y = r'
                        · exact Or.inr ⟨a, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
                            hy_r' ▸ hr'_a.symm⟩
                        · have hy_x0 : y = x0 := by
                            by_contra hnx
                            have hm : y ∈ ((R0.erase r').erase x0).erase r_star :=
                              Finset.mem_erase.mpr ⟨hy_s, Finset.mem_erase.mpr ⟨hnx, Finset.mem_erase.mpr ⟨hy_r', hyR0⟩⟩⟩
                            rw [ha_mem, Finset.mem_singleton] at hm; exact hy_a hm
                          rw [hy_x0]
                          rcases hx0_hit with h | h
                          · exact Or.inr ⟨w', Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), h⟩
                          · exact Or.inr ⟨a, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))), h⟩
            rcases hs_anc with hsAu | hsAz
            · obtain ⟨D_out, h1, h2, h3, h4, h5, h6⟩ :=
                hbuild (P.f (Fin.last 1)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (P.f (Fin.last 1)).2
                  hP1w' (Or.inl hsAu) (Or.inr hPd_Az)
              exact ⟨D_out, h1, by omega, h3, h4, h5, h6⟩
            · obtain ⟨D_out, h1, h2, h3, h4, h5, h6⟩ :=
                hbuild (P.f 0).1 (Finset.mem_image_of_mem _ (Finset.mem_univ 0)) (P.f 0).2
                  hP0w' (Or.inr hP0_Au) (Or.inl hsAz)
              exact ⟨D_out, h1, by omega, h3, h4, h5, h6⟩
        · by_cases hY9e : Y.card = 9
          · -- `b = 9`, `R0.card = 5`, need `card ≤ 5`!
            have hR5 : R0.card = 5 := by omega
            let D2 := insert r' (insert x0 (insert w D0))
            have hD2_sub : D2 ⊆ Y := Finset.insert_subset hr'Y (Finset.insert_subset hx0Y (Finset.insert_subset hwY hD0_sub))
            have hD2_conn : IsConnectedSet G D2 :=
              isConnectedSet_insert_of_adj G
                (isConnectedSet_insert_of_adj G
                  (isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_image_of_mem _ (Finset.mem_univ 0)) hP0w.symm)
                  (Finset.mem_insert_self _ _) hwx0.symm)
                (Finset.mem_insert_self _ _) hx0r'.symm
            have hD2_card : D2.card ≤ 5 := by
              dsimp only [D2]
              have h1 := Finset.card_insert_le r' (insert x0 (insert w D0))
              have h2 := Finset.card_insert_le x0 (insert w D0)
              have h3 := Finset.card_insert_le w D0; omega
            have hD2_Au : (D2 ∩ Au).Nonempty := ⟨(P.f 0).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ 0)))), hP0_Au⟩⟩
            have hD2_Az : (D2 ∩ Az).Nonempty := ⟨(P.f (Fin.last 1)).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))), hPd_Az⟩⟩
            have hN_r'_ge3 : 3 ≤ (G.neighborFinset r' ∩ R0.erase r').card := by
              have hsub : G.neighborFinset r' ∩ Y ⊆ G.neighborFinset r' ∩ R0.erase r' := fun u hu =>
                Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1, hr1_degR0 r' hr'R1 hu⟩
              exact (hYint r' hr'Y).trans (Finset.card_le_card hsub)
            by_cases hD2_dom : ∀ r ∈ R0, r ∈ D2 ∨ ∃ d ∈ D2, G.Adj d r
            · refine ⟨D2, hD2_sub, by omega, hD2_conn, hD2_Au, hD2_Az, fun y hy => ?_⟩
              by_cases hyR0 : y ∈ R0
              · exact hD2_dom y hyR0
              · rcases hcov_nonR0 y hy hyR0 with hyD0 | h0y
                · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyD0)))
                · exact Or.inr ⟨(P.f 0).1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ 0)))), h0y⟩
            · -- `R0 \ (D2 ∪ N(D2))` has size `1` (`= {r_star}`), and `(R0 \ {r', r_star}) = {x0, a, b}` (`card = 3`)!
              push Not at hD2_dom
              obtain ⟨r_star, hr_star_R0, hr_star_notD2, hr_star_no⟩ := hD2_dom
              have hr_star_Y : r_star ∈ Y := (Finset.mem_filter.mp hr_star_R0).1
              have hne_r'_s : r_star ≠ r' := fun h => hr_star_notD2 (h ▸ Finset.mem_insert_self _ _)
              have hne_x0_s : r_star ≠ x0 := fun h => hr_star_notD2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              have hnw_s : ¬ G.Adj w r_star := fun h => hr_star_no w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) h
              have hnx0_s : ¬ G.Adj x0 r_star := fun h => hr_star_no x0 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) h
              have hnr'_s : ¬ G.Adj r' r_star := fun h => hr_star_no r' (Finset.mem_insert_self _ _) h
              -- `G.neighborFinset r' ∩ R0.erase r' ⊆ (R0.erase r').erase r_star` (`card = 3` ⇒ equality!)
              have hNr'_sub : G.neighborFinset r' ∩ R0.erase r' ⊆ (R0.erase r').erase r_star := fun u hu =>
                Finset.mem_erase.mpr ⟨fun hus => hnr'_s (hus ▸ (G.mem_neighborFinset r' u).mp (Finset.mem_inter.mp hu).1),
                  (Finset.mem_inter.mp hu).2⟩
              have hNr'_eq : G.neighborFinset r' ∩ R0.erase r' = (R0.erase r').erase r_star :=
                Finset.eq_of_subset_of_card_le hNr'_sub (by
                  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_r'_s, hr_star_R0⟩),
                      Finset.card_erase_of_mem hr'R0, hR5]; exact hN_r'_ge3)
              have hr'_all3 : ∀ u ∈ (R0.erase r').erase r_star, G.Adj r' u := fun u hu =>
                (G.mem_neighborFinset r' u).mp (Finset.mem_inter.mp (hNr'_eq ▸ hu)).1
              -- Notice `r_star ∉ R1` (else `r_star` hits `≥ 3` of `R0.erase r_star`, and `r_star ≁ r'`, `r_star ≁ x0`, only `2` vertices left in `R0 \ {r_star, r', x0}`!)
              have hs_w' : G.Adj w' r_star := by
                by_contra hnw'
                have hs_sub : G.neighborFinset r_star ∩ Y ⊆ ((R0.erase r_star).erase r').erase x0 := fun u hu => by
                  obtain ⟨hsub_s, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 rfl rfl r_star hr_star_R0
                  rcases Finset.mem_union.mp (hsub_s hu) with h | h
                  · refine Finset.mem_erase.mpr ⟨fun hux0 => hnx0_s (hux0 ▸ (G.mem_neighborFinset r_star u).mp (Finset.mem_inter.mp hu).1).symm,
                      Finset.mem_erase.mpr ⟨fun hur' => hnr'_s (hur' ▸ (G.mem_neighborFinset r_star u).mp (Finset.mem_inter.mp hu).1).symm, h⟩⟩
                  · have huNY := (Finset.mem_filter.mp h).1
                    have hadj := (Finset.mem_filter.mp h).2
                    rw [hNY_ww'] at huNY
                    rcases Finset.mem_insert.mp huNY with rfl | huw'
                    · exact absurd hadj hnw_s
                    · rw [Finset.mem_singleton.mp huw'] at hadj; exact absurd hadj hnw'
                have hle2 : (G.neighborFinset r_star ∩ Y).card ≤ 2 := by
                  have h1 := Finset.card_le_card hs_sub
                  have hx0_ne_r'_0 : x0 ≠ r' := fun h => G.loopless.irrefl x0 (h ▸ hx0r')
                  have hx0_in : x0 ∈ (R0.erase r_star).erase r' := Finset.mem_erase.mpr ⟨hx0_ne_r'_0,
                    Finset.mem_erase.mpr ⟨hne_x0_s.symm, hx0R0⟩⟩
                  have hr'_in : r' ∈ R0.erase r_star := Finset.mem_erase.mpr ⟨hne_r'_s.symm, hr'R0⟩
                  rw [Finset.card_erase_of_mem hx0_in, Finset.card_erase_of_mem hr'_in,
                      Finset.card_erase_of_mem hr_star_R0, hR5] at h1; exact h1
                have := hYint r_star hr_star_Y; omega
              -- `r_star` has `deg_Y(r_star) ≥ 3` and `r_star ≁ w, x0, r'` ⇒ `r_star` hits ALL 2 vertices `{a, b}` of `((R0.erase r').erase r_star).erase x0`!
              have hx0_ne_r'_2 : x0 ≠ r' := fun h => G.loopless.irrefl x0 (h ▸ hx0r')
              have hcard_ab : (((R0.erase r').erase r_star).erase x0).card = 2 := by
                have h1 : r_star ∈ R0.erase r' := Finset.mem_erase.mpr ⟨hne_r'_s, hr_star_R0⟩
                have h2 : x0 ∈ (R0.erase r').erase r_star := Finset.mem_erase.mpr ⟨hne_x0_s.symm,
                  Finset.mem_erase.mpr ⟨hx0_ne_r'_2, hx0R0⟩⟩
                rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, Finset.card_erase_of_mem hr'R0, hR5]
              obtain ⟨a, b, hab_ne, hab_eq⟩ := Finset.card_eq_two.mp hcard_ab
              have ha_mem : a ∈ ((R0.erase r').erase r_star).erase x0 := hab_eq ▸ Finset.mem_insert_self _ _
              have hb_mem : b ∈ ((R0.erase r').erase r_star).erase x0 := hab_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              have ha_ne_x0 : a ≠ x0 := (Finset.mem_erase.mp ha_mem).1
              have hb_ne_x0 : b ≠ x0 := (Finset.mem_erase.mp hb_mem).1
              have ha_ne_s : a ≠ r_star := (Finset.mem_erase.mp (Finset.mem_erase.mp ha_mem).2).1
              have hb_ne_s : b ≠ r_star := (Finset.mem_erase.mp (Finset.mem_erase.mp hb_mem).2).1
              have ha_ne_r' : a ≠ r' := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha_mem).2).2).1
              have hb_ne_r' : b ≠ r' := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hb_mem).2).2).1
              have haR0 : a ∈ R0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha_mem).2).2).2
              have hbR0 : b ∈ R0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hb_mem).2).2).2
              have haY : a ∈ Y := (Finset.mem_filter.mp haR0).1
              have hbY : b ∈ Y := (Finset.mem_filter.mp hbR0).1
              have hs_sub2 : G.neighborFinset r_star ∩ Y ⊆ insert w' (((R0.erase r').erase r_star).erase x0) := fun u hu => by
                obtain ⟨hsub_s, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 rfl rfl r_star hr_star_R0
                rcases Finset.mem_union.mp (hsub_s hu) with h | h
                · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun hux0 =>
                    hnx0_s (hux0 ▸ (G.mem_neighborFinset r_star u).mp (Finset.mem_inter.mp hu).1).symm,
                    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1,
                      Finset.mem_erase.mpr ⟨fun hur' =>
                        hnr'_s (hur' ▸ (G.mem_neighborFinset r_star u).mp (Finset.mem_inter.mp hu).1).symm,
                        (Finset.mem_erase.mp h).2⟩⟩⟩)
                · have huNY := (Finset.mem_filter.mp h).1
                  have hadj := (Finset.mem_filter.mp h).2
                  rw [hNY_ww'] at huNY
                  rcases Finset.mem_insert.mp huNY with rfl | huw'
                  · exact absurd hadj hnw_s
                  · rw [Finset.mem_singleton.mp huw']; exact Finset.mem_insert_self _ _
              have hcard_3 : (insert w' (((R0.erase r').erase r_star).erase x0)).card ≤ 3 :=
                (Finset.card_insert_le _ _).trans (by rw [hcard_ab])
              have hs_eq2 : G.neighborFinset r_star ∩ Y = insert w' (((R0.erase r').erase r_star).erase x0) :=
                Finset.eq_of_subset_of_card_le hs_sub2 (by have := hYint r_star hr_star_Y; omega)
              have hsa : G.Adj a r_star := ((G.mem_neighborFinset r_star a).mp
                (Finset.mem_inter.mp (hs_eq2 ▸ Finset.mem_insert_of_mem ha_mem)).1).symm
              have hsb : G.Adj b r_star := ((G.mem_neighborFinset r_star b).mp
                (Finset.mem_inter.mp (hs_eq2 ▸ Finset.mem_insert_of_mem hb_mem)).1).symm
              have hr'a : G.Adj r' a := hr'_all3 a (Finset.mem_erase.mpr ⟨ha_ne_s, Finset.mem_erase.mpr ⟨ha_ne_r', haR0⟩⟩)
              have hr'b : G.Adj r' b := hr'_all3 b (Finset.mem_erase.mpr ⟨hb_ne_s, Finset.mem_erase.mpr ⟨hb_ne_r', hbR0⟩⟩)
              have hs_deg3 : (G.neighborFinset r_star ∩ Y).card = 3 := by
                have h1 := Finset.card_le_card hs_sub2
                have h2 := Finset.card_insert_le w' {a, b}
                have h3 := Finset.card_insert_le a {b}
                rw [Finset.card_singleton] at h3
                have := hYint r_star hr_star_Y; omega
              have hs_anc : r_star ∈ Au ∨ r_star ∈ Az := by
                by_contra hno; push Not at hno
                have := hYdeg4 r_star hr_star_Y hno.1 hno.2; omega
              -- `deg_Y(x0) ≥ 3`, `x0 ≁ r_star`, `N_Y(x0) ⊆ {w, w', r', a, b}` (`w ≁ r_star` etc.): `x0` hits `w' ∨ a ∨ b`!
              have hx0_hit : G.Adj w' x0 ∨ G.Adj a x0 ∨ G.Adj b x0 := by
                by_contra hno; push Not at hno
                have hNx0_sub : G.neighborFinset x0 ∩ Y ⊆ {w, r'} := fun u hu => by
                  obtain ⟨hsub_x, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 rfl rfl x0 hx0R0
                  rcases Finset.mem_union.mp (hsub_x hu) with h | h
                  · have huR0 := (Finset.mem_erase.mp h).2
                    have hu_nex := (Finset.mem_erase.mp h).1
                    by_cases hur' : u = r'
                    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hur')
                    · by_cases hus : u = r_star
                      · exact absurd (hus ▸ (G.mem_neighborFinset x0 u).mp (Finset.mem_inter.mp hu).1) hnx0_s
                      · exfalso
                        have hum : u ∈ ((R0.erase r').erase r_star).erase x0 :=
                          Finset.mem_erase.mpr ⟨hu_nex, Finset.mem_erase.mpr ⟨hus, Finset.mem_erase.mpr ⟨hur', huR0⟩⟩⟩
                        rw [hab_eq] at hum
                        rcases Finset.mem_insert.mp hum with rfl | hub
                        · exact hno.2.1 ((G.mem_neighborFinset x0 u).mp (Finset.mem_inter.mp hu).1).symm
                        · rw [Finset.mem_singleton.mp hub] at hu
                          exact hno.2.2 ((G.mem_neighborFinset x0 b).mp (Finset.mem_inter.mp hu).1).symm
                  · have huNY := (Finset.mem_filter.mp h).1
                    have hadj := (Finset.mem_filter.mp h).2
                    rw [hNY_ww'] at huNY
                    rcases Finset.mem_insert.mp huNY with rfl | huw'
                    · exact Finset.mem_insert_self _ _
                    · rw [Finset.mem_singleton.mp huw'] at hadj; exact absurd hadj hno.1
                have hle2 : (G.neighborFinset x0 ∩ Y).card ≤ 2 :=
                  (Finset.card_le_card hNx0_sub).trans Finset.card_le_two
                have := hYint x0 hx0Y; omega
              -- Given `c ∈ {a, b}` with `x0 ~ c ∨ x0 ~ w'` (`{ep, w', r_star, c}` or `{ep, w', r_star, a, b}`): actually `{ep, w', r_star, a, b}` (`card ≤ 5`!) ALWAYS covers `Y` WITHOUT even needing `hx0_hit`? Wait: `{ep, w', r_star, a, b}` covers `x0` ONLY via `hx0_hit`!
              let D_core : Finset V := {w', r_star, a, b}
              have hDc_sub : D_core ⊆ Y := Finset.insert_subset hw'Y (Finset.insert_subset hr_star_Y
                (Finset.insert_subset haY (Finset.singleton_subset_iff.mpr hbY)))
              have hDc_card : D_core.card ≤ 4 := by
                dsimp only [D_core]
                have h1 := Finset.card_insert_le w' {r_star, a, b}
                have h2 := Finset.card_insert_le r_star {a, b}
                have h3 := Finset.card_insert_le a {b}
                rw [Finset.card_singleton] at h3; omega
              have hDc_conn : IsConnectedSet G D_core := by
                have hS1 := isConnectedSet_singleton_nc10 G r_star
                have hS2 := isConnectedSet_insert_of_adj G hS1 (Finset.mem_singleton_self _) hsb
                have hS3 := isConnectedSet_insert_of_adj G hS2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hsa
                have hS4 := isConnectedSet_insert_of_adj G hS3 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hs_w'
                have heq : insert w' (insert a (insert b {r_star})) = D_core := by
                  ext z; simp [D_core, or_comm, or_left_comm, or_assoc]
                exact heq ▸ hS4
              have hbuild9 : ∀ (ep : V) (hepD0 : ep ∈ D0) (hepY : ep ∈ Y) (hepw' : G.Adj ep w')
                  (hAu_h : r_star ∈ Au ∨ ep ∈ Au) (hAz_h : r_star ∈ Az ∨ ep ∈ Az),
                  ∃ D_out : Finset V, D_out ⊆ Y ∧ D_out.card ≤ 5 ∧ IsConnectedSet G D_out ∧
                    (D_out ∩ Au).Nonempty ∧ (D_out ∩ Az).Nonempty ∧ ∀ y ∈ Y, y ∈ D_out ∨ ∃ d ∈ D_out, G.Adj d y := by
                intro ep hepD0 hepY hepw' hAu_h hAz_h
                let D3 := insert ep D_core
                have hD3_conn : IsConnectedSet G D3 :=
                  isConnectedSet_insert_of_adj G hDc_conn (Finset.mem_insert_self _ _) hepw'
                refine ⟨D3, Finset.insert_subset hepY hDc_sub, (Finset.card_insert_le _ _).trans (by omega), hD3_conn, ?_, ?_, fun y hy => ?_⟩
                · rcases hAu_h with h | h
                  · exact ⟨r_star, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), h⟩⟩
                  · exact ⟨ep, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, h⟩⟩
                · rcases hAz_h with h | h
                  · exact ⟨r_star, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), h⟩⟩
                  · exact ⟨ep, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, h⟩⟩
                · by_cases hyD0 : y ∈ D0
                  · by_cases hyep : y = ep
                    · exact Or.inl (hyep ▸ Finset.mem_insert_self _ _)
                    · have hD0_adj : G.Adj ep y := by
                        obtain ⟨ie, _, hie⟩ := Finset.mem_image.mp hepD0
                        obtain ⟨iy, _, hiy⟩ := Finset.mem_image.mp hyD0
                        rw [← hie, ← hiy]
                        have hne_i : ie ≠ iy := fun h => hyep (by rw [← hiy, ← hie, h])
                        fin_cases ie <;> fin_cases iy
                        · exact absurd rfl hne_i
                        · exact P.adj 0
                        · exact (P.adj 0).symm
                        · exact absurd rfl hne_i
                      exact Or.inr ⟨ep, Finset.mem_insert_self _ _, hD0_adj⟩
                  · by_cases hyNY : y ∈ NY
                    · rw [hNY_ww'] at hyNY
                      rcases Finset.mem_insert.mp hyNY with hyw | hyw'
                      · have hep_w : G.Adj ep w := by
                          obtain ⟨ie, _, hie⟩ := Finset.mem_image.mp hepD0
                          rw [← hie]; fin_cases ie; exact hP0w; exact hP1w
                        exact Or.inr ⟨ep, Finset.mem_insert_self _ _, hyw ▸ hep_w⟩
                      · rw [Finset.mem_singleton.mp hyw']
                        exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                    · have hyR0 : y ∈ R0 := Finset.mem_filter.mpr ⟨hy, hyD0, fun d hd hdy =>
                        hyNY (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy, hyD0⟩, d, hd, hdy⟩)⟩
                      by_cases hy_s : y = r_star
                      · exact Or.inl (hy_s ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
                      · by_cases hy_a : y = a
                        · exact Or.inl (hy_a ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
                        · by_cases hy_b : y = b
                          · exact Or.inl (hy_b ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
                          · by_cases hy_r' : y = r'
                            · exact Or.inr ⟨a, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))),
                                hy_r' ▸ hr'a.symm⟩
                            · have hy_x0 : y = x0 := by
                                by_contra hnx
                                have hm : y ∈ ((R0.erase r').erase r_star).erase x0 :=
                                  Finset.mem_erase.mpr ⟨hnx, Finset.mem_erase.mpr ⟨hy_s, Finset.mem_erase.mpr ⟨hy_r', hyR0⟩⟩⟩
                                rw [hab_eq] at hm
                                rcases Finset.mem_insert.mp hm with hya | hyb
                                · exact hy_a hya
                                · exact hy_b (Finset.mem_singleton.mp hyb)
                              rw [hy_x0]
                              rcases hx0_hit with h | h | h
                              · exact Or.inr ⟨w', Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), h⟩
                              · exact Or.inr ⟨a, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))), h⟩
                              · exact Or.inr ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))), h⟩
              rcases hs_anc with hsAu | hsAz
              · obtain ⟨D_out, h1, h2, h3, h4, h5, h6⟩ :=
                  hbuild9 (P.f (Fin.last 1)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (P.f (Fin.last 1)).2
                    hP1w' (Or.inl hsAu) (Or.inr hPd_Az)
                exact ⟨D_out, h1, by omega, h3, h4, h5, h6⟩
              · obtain ⟨D_out, h1, h2, h3, h4, h5, h6⟩ :=
                  hbuild9 (P.f 0).1 (Finset.mem_image_of_mem _ (Finset.mem_univ 0)) (P.f 0).2
                    hP0w' (Or.inr hP0_Au) (Or.inl hsAz)
                exact ⟨D_out, h1, by omega, h3, h4, h5, h6⟩
          · -- `b = 10`, `R0.card = 6`, need `card ≤ 6`!
            have hY10e : Y.card = 10 := by omega
            have hR6 : R0.card = 6 := by omega
            let D2 := insert r' (insert x0 (insert w D0))
            have hD2_sub : D2 ⊆ Y := Finset.insert_subset hr'Y (Finset.insert_subset hx0Y (Finset.insert_subset hwY hD0_sub))
            have hD2_conn : IsConnectedSet G D2 :=
              isConnectedSet_insert_of_adj G
                (isConnectedSet_insert_of_adj G
                  (isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_image_of_mem _ (Finset.mem_univ 0)) hP0w.symm)
                  (Finset.mem_insert_self _ _) hwx0.symm)
                (Finset.mem_insert_self _ _) hx0r'.symm
            have hD2_card : D2.card ≤ 5 := by
              dsimp only [D2]
              have h1 := Finset.card_insert_le r' (insert x0 (insert w D0))
              have h2 := Finset.card_insert_le x0 (insert w D0)
              have h3 := Finset.card_insert_le w D0; omega
            have hD2_Au : (D2 ∩ Au).Nonempty := ⟨(P.f 0).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ 0)))), hP0_Au⟩⟩
            have hD2_Az : (D2 ∩ Az).Nonempty := ⟨(P.f (Fin.last 1)).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))), hPd_Az⟩⟩
            let R2 := Y.filter (fun y => y ∉ D2 ∧ ∀ d ∈ D2, ¬ G.Adj d y)
            have hR2_sub : R2 ⊆ (R0.erase r').erase x0 \ (G.neighborFinset r' ∩ Y) := fun r hr => by
              obtain ⟨hrY, hrD2, hrno⟩ := Finset.mem_filter.mp hr
              have hrR0 : r ∈ R0 := Finset.mem_filter.mpr ⟨hrY,
                fun h => hrD2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))),
                fun d hd => hrno d (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd)))⟩
              have hne_r' : r ≠ r' := fun h => hrD2 (h ▸ Finset.mem_insert_self _ _)
              have hne_x0 : r ≠ x0 := fun h => hrD2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne_x0, Finset.mem_erase.mpr ⟨hne_r', hrR0⟩⟩,
                fun hm => hrno r' (Finset.mem_insert_self _ _) ((G.mem_neighborFinset r' r).mp (Finset.mem_inter.mp hm).1)⟩
            have hx0_ne_r' : x0 ≠ r' := fun h => G.loopless.irrefl x0 (h ▸ hx0r')
            have hN_r'_er : (G.neighborFinset r' ∩ ((R0.erase r').erase x0)).card ≥ 2 := by
              have hsub : (G.neighborFinset r' ∩ Y).erase x0 ⊆ G.neighborFinset r' ∩ ((R0.erase r').erase x0) := fun u hu => by
                obtain ⟨hux0, huN⟩ := Finset.mem_erase.mp hu
                exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp huN).1,
                  Finset.mem_erase.mpr ⟨hux0, hr1_degR0 r' hr'R1 huN⟩⟩
              have h1 := Finset.card_le_card hsub
              have he := Finset.card_erase_le (s := G.neighborFinset r' ∩ Y) (a := x0)
              have hdeg := hYint r' hr'Y
              by_cases hx0in : x0 ∈ G.neighborFinset r' ∩ Y
              · rw [Finset.card_erase_of_mem hx0in] at h1; omega
              · rw [Finset.erase_eq_of_notMem hx0in] at h1; omega
            have hR2_le2 : R2.card ≤ 2 := by
              have hsub2 : R2 ⊆ ((R0.erase r').erase x0) \ (G.neighborFinset r' ∩ ((R0.erase r').erase x0)) := fun r hr => by
                have h1 := hR2_sub hr
                exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h1).1, fun hm =>
                  (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hm).1,
                    (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_inter.mp hm).2).2).2).1⟩)⟩
              have h1 := Finset.card_le_card hsub2
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right,
                  Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx0_ne_r', hx0R0⟩),
                  Finset.card_erase_of_mem hr'R0, hR6] at h1
              omega
            by_cases hR2_le1 : R2.card ≤ 1
            · exact hfinish_extend D2 hD2_sub hD2_Au hD2_Az hD2_conn (by omega) R2 rfl (by omega)
            · have hR2_eq2 : R2.card = 2 := by omega
              obtain ⟨ra, rb, hrab_ne, hR2_pair⟩ := Finset.card_eq_two.mp hR2_eq2
              have hra_mem : ra ∈ R2 := hR2_pair ▸ Finset.mem_insert_self _ _
              have hrb_mem : rb ∈ R2 := hR2_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              by_cases hboth_w' : G.Adj w' ra ∧ G.Adj w' rb
              · let D3 := insert w' D2
                have hD3_conn : IsConnectedSet G D3 :=
                  isConnectedSet_insert_of_adj G hD2_conn (Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ 0))))) hP0w'.symm
                refine hfinish_extend D3 (Finset.insert_subset hw'Y hD2_sub)
                  ⟨hD2_Au.choose, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hD2_Au.choose_spec).1, (Finset.mem_inter.mp hD2_Au.choose_spec).2⟩⟩
                  ⟨hD2_Az.choose, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hD2_Az.choose_spec).1, (Finset.mem_inter.mp hD2_Az.choose_spec).2⟩⟩
                  hD3_conn ((Finset.card_insert_le _ _).trans (by omega)) _ rfl ?_
                have hR3_0 : Y.filter (fun y => y ∉ D3 ∧ ∀ d ∈ D3, ¬ G.Adj d y) = ∅ := by
                  rw [Finset.eq_empty_iff_forall_notMem]; intro r hr
                  obtain ⟨hrY, hrD3, hrno⟩ := Finset.mem_filter.mp hr
                  have hrR2 : r ∈ R2 := Finset.mem_filter.mpr ⟨hrY,
                    fun h => hrD3 (Finset.mem_insert_of_mem h),
                    fun d hd => hrno d (Finset.mem_insert_of_mem hd)⟩
                  rw [hR2_pair] at hrR2
                  rcases Finset.mem_insert.mp hrR2 with rfl | hrb
                  · exact hrno w' (Finset.mem_insert_self _ _) hboth_w'.1
                  · rw [Finset.mem_singleton.mp hrb] at hrno
                    exact hrno w' (Finset.mem_insert_self _ _) hboth_w'.2
                rw [hR3_0, Finset.card_empty]; omega
              · -- At least one of `ra, rb` does NOT hit `w'`, so it hits ALL of `{other, u1, u2}` (`N(r') ∩ (R0 \ {x0})` = `{u1, u2}`), and the other hits `≥ 1` of `{u1, u2}`!
                have hU2_card : (G.neighborFinset r' ∩ ((R0.erase r').erase x0)).card = 2 := by
                  have h1 := Finset.card_le_card (Finset.inter_subset_right : G.neighborFinset r' ∩ ((R0.erase r').erase x0) ⊆ (R0.erase r').erase x0)
                  have h2 : ((R0.erase r').erase x0).card = 4 := by
                    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx0_ne_r', hx0R0⟩), Finset.card_erase_of_mem hr'R0, hR6]
                  have hdisj_U : Disjoint R2 (G.neighborFinset r' ∩ ((R0.erase r').erase x0)) :=
                    Finset.disjoint_left.mpr fun u hu hm =>
                      (Finset.mem_filter.mp hu).2.2 r' (Finset.mem_insert_self _ _) ((G.mem_neighborFinset r' u).mp (Finset.mem_inter.mp hm).1)
                  have hu_sub : R2 ∪ G.neighborFinset r' ∩ ((R0.erase r').erase x0) ⊆ (R0.erase r').erase x0 :=
                    Finset.union_subset (fun r hr => (Finset.mem_sdiff.mp (hR2_sub hr)).1) Finset.inter_subset_right
                  have hle := Finset.card_le_card hu_sub
                  rw [Finset.card_union_of_disjoint hdisj_U, hR2_eq2] at hle; omega
                have hpart_4 : R2 ∪ G.neighborFinset r' ∩ ((R0.erase r').erase x0) = (R0.erase r').erase x0 := by
                  have hdisj_U : Disjoint R2 (G.neighborFinset r' ∩ ((R0.erase r').erase x0)) :=
                    Finset.disjoint_left.mpr fun u hu hm =>
                      (Finset.mem_filter.mp hu).2.2 r' (Finset.mem_insert_self _ _) ((G.mem_neighborFinset r' u).mp (Finset.mem_inter.mp hm).1)
                  have hu_sub : R2 ∪ G.neighborFinset r' ∩ ((R0.erase r').erase x0) ⊆ (R0.erase r').erase x0 :=
                    Finset.union_subset (fun r hr => (Finset.mem_sdiff.mp (hR2_sub hr)).1) Finset.inter_subset_right
                  refine Finset.eq_of_subset_of_card_le hu_sub ?_
                  rw [Finset.card_union_of_disjoint hdisj_U, hR2_eq2, hU2_card,
                      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx0_ne_r', hx0R0⟩),
                      Finset.card_erase_of_mem hr'R0, hR6]
                have hU_sub : ∀ r ∈ R2, ¬ G.Adj w' r →
                    ∀ u ∈ G.neighborFinset r' ∩ ((R0.erase r').erase x0), G.Adj r u := fun r hr hnw' => by
                  have hrY : r ∈ Y := (Finset.mem_filter.mp hr).1
                  have hrR0 : r ∈ R0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hR2_sub hr)).1).2).2
                  have hrno := (Finset.mem_filter.mp hr).2.2
                  let other := if r = ra then rb else ra
                  have hoth_mem : other ∈ R2 := by
                    dsimp [other]; split_ifs
                    · exact hrb_mem
                    · exact hra_mem
                  have hoth_ne : other ≠ r := by
                    dsimp [other]; split_ifs with h
                    · rw [h]; exact hrab_ne.symm
                    · exact fun heq => h heq.symm
                  have hr_sub : G.neighborFinset r ∩ Y ⊆
                      insert other (G.neighborFinset r' ∩ ((R0.erase r').erase x0)) := fun v hv => by
                    obtain ⟨hsub_r, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 rfl rfl r hrR0
                    rcases Finset.mem_union.mp (hsub_r hv) with h | h
                    · have hvR0 := (Finset.mem_erase.mp h).2
                      have hv_ner := (Finset.mem_erase.mp h).1
                      by_cases hvr' : v = r'
                      · exact absurd (hvr' ▸ (G.mem_neighborFinset r v).mp (Finset.mem_inter.mp hv).1).symm
                          (hrno r' (Finset.mem_insert_self _ _))
                      · by_cases hvx0 : v = x0
                        · exact absurd (hvx0 ▸ (G.mem_neighborFinset r v).mp (Finset.mem_inter.mp hv).1).symm
                            (hrno x0 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
                        · have hv4 : v ∈ (R0.erase r').erase x0 :=
                            Finset.mem_erase.mpr ⟨hvx0, Finset.mem_erase.mpr ⟨hvr', hvR0⟩⟩
                          rw [← hpart_4] at hv4
                          rcases Finset.mem_union.mp hv4 with hvR2 | hvU
                          · rw [hR2_pair] at hvR2
                            have hv_oth : v = other := by
                              dsimp [other]; split_ifs with hreq
                              · rcases Finset.mem_insert.mp hvR2 with hva | hvb
                                · exact absurd (hva.trans hreq.symm) hv_ner
                                · exact Finset.mem_singleton.mp hvb
                              · have hrr : r = rb := by
                                  have hr' := hr; rw [hR2_pair] at hr'
                                  rcases Finset.mem_insert.mp hr' with ha | hb
                                  · exact absurd ha hreq
                                  · exact Finset.mem_singleton.mp hb
                                rcases Finset.mem_insert.mp hvR2 with hva | hvb
                                · exact hva
                                · exact absurd ((Finset.mem_singleton.mp hvb).trans hrr.symm) hv_ner
                            exact hv_oth ▸ Finset.mem_insert_self _ _
                          · exact Finset.mem_insert_of_mem hvU
                    · have huNY := (Finset.mem_filter.mp h).1
                      have hadj := (Finset.mem_filter.mp h).2
                      rw [hNY_ww'] at huNY
                      rcases Finset.mem_insert.mp huNY with huw | huw'
                      · exact absurd (huw ▸ hadj) (hrno w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
                      · rw [Finset.mem_singleton.mp huw'] at hadj; exact absurd hadj hnw'
                  have hcard_3 : (insert other (G.neighborFinset r' ∩ ((R0.erase r').erase x0))).card ≤ 3 :=
                    (Finset.card_insert_le _ _).trans (by rw [hU2_card])
                  have heq : G.neighborFinset r ∩ Y = insert other (G.neighborFinset r' ∩ ((R0.erase r').erase x0)) :=
                    Finset.eq_of_subset_of_card_le hr_sub (by have := hYint r hrY; omega)
                  intro u hu
                  exact (G.mem_neighborFinset r u).mp (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem hu)).1
                -- Pick the element `r_miss ∈ {ra, rb}` not adj to `w'`, and let `r_other` be the other!
                have hhit_U_pair : ∀ r_miss r_other : V, r_miss ∈ R2 → r_other ∈ R2 → r_miss ≠ r_other →
                    ¬ G.Adj w' r_miss →
                    ∃ D_out : Finset V, D_out ⊆ Y ∧ D_out.card ≤ 6 ∧ IsConnectedSet G D_out ∧
                      (D_out ∩ Au).Nonempty ∧ (D_out ∩ Az).Nonempty ∧ ∀ y ∈ Y, y ∈ D_out ∨ ∃ d ∈ D_out, G.Adj d y := by
                  intro r_miss r_other hrm hro hne hnw'm
                  have hroY : r_other ∈ Y := (Finset.mem_filter.mp hro).1
                  have hroR0 : r_other ∈ R0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hR2_sub hro)).1).2).2
                  have hrono := (Finset.mem_filter.mp hro).2.2
                  -- `r_other` hits `≥ 1` vertex `u ∈ N(r') ∩ ((R0.erase r').erase x0)` (`N_Y(r_other) ⊆ {w', r_miss} ∪ U`!)
                  have hU_hit_ro : ∃ u ∈ G.neighborFinset r' ∩ ((R0.erase r').erase x0), G.Adj r_other u := by
                    by_contra hnoU; push Not at hnoU
                    have hsub_ro : G.neighborFinset r_other ∩ Y ⊆ {w', r_miss} := fun v hv => by
                      obtain ⟨hsub_r, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 rfl rfl r_other hroR0
                      rcases Finset.mem_union.mp (hsub_r hv) with h | h
                      · have hvR0 := (Finset.mem_erase.mp h).2
                        have hv_nero := (Finset.mem_erase.mp h).1
                        by_cases hvr' : v = r'
                        · exact absurd (hvr' ▸ (G.mem_neighborFinset r_other v).mp (Finset.mem_inter.mp hv).1).symm
                            (hrono r' (Finset.mem_insert_self _ _))
                        · by_cases hvx0 : v = x0
                          · exact absurd (hvx0 ▸ (G.mem_neighborFinset r_other v).mp (Finset.mem_inter.mp hv).1).symm
                              (hrono x0 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
                          · have hv4 : v ∈ (R0.erase r').erase x0 :=
                              Finset.mem_erase.mpr ⟨hvx0, Finset.mem_erase.mpr ⟨hvr', hvR0⟩⟩
                            rw [← hpart_4] at hv4
                            rcases Finset.mem_union.mp hv4 with hvR2 | hvU
                            · rw [hR2_pair] at hvR2
                              have hvm : v = r_miss := by
                                have hro_pair : r_other = ra ∨ r_other = rb := by
                                  have hro' := hro; rw [hR2_pair] at hro'
                                  rcases Finset.mem_insert.mp hro' with rfl | h1
                                  · exact Or.inl rfl
                                  · exact Or.inr (Finset.mem_singleton.mp h1)
                                have hrm' := hrm; rw [hR2_pair] at hrm'
                                rcases Finset.mem_insert.mp hrm' with hma | hmb
                                · rcases Finset.mem_insert.mp hvR2 with rfl | hvb
                                  · exact hma.symm
                                  · exfalso; have hvb' := Finset.mem_singleton.mp hvb; rw [hvb'] at hv_nero
                                    rcases hro_pair with rfl | rfl
                                    · exact hne (hma ▸ rfl)
                                    · exact hv_nero rfl
                                · rcases Finset.mem_insert.mp hvR2 with rfl | hvb
                                  · exfalso
                                    rcases hro_pair with rfl | rfl
                                    · exact hv_nero rfl
                                    · exact hne ((Finset.mem_singleton.mp hmb) ▸ rfl)
                                  · exact (Finset.mem_singleton.mp hvb).trans (Finset.mem_singleton.mp hmb).symm
                              exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hvm)
                            · exact absurd ((G.mem_neighborFinset r_other v).mp (Finset.mem_inter.mp hv).1) (hnoU v hvU)
                      · have huNY := (Finset.mem_filter.mp h).1
                        have hadj := (Finset.mem_filter.mp h).2
                        rw [hNY_ww'] at huNY
                        rcases Finset.mem_insert.mp huNY with huw | huw'
                        · exact absurd (huw ▸ hadj) (hrono w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
                        · rw [Finset.mem_singleton.mp huw']; exact Finset.mem_insert_self _ _
                    have hle2 : (G.neighborFinset r_other ∩ Y).card ≤ 2 :=
                      (Finset.card_le_card hsub_ro).trans Finset.card_le_two
                    have := hYint r_other hroY; omega
                  obtain ⟨u, huU, hrou⟩ := hU_hit_ro
                  have hrmu : G.Adj r_miss u := hU_sub r_miss hrm hnw'm u huU
                  have hr'u : G.Adj r' u := (G.mem_neighborFinset r' u).mp (Finset.mem_inter.mp huU).1
                  have huY : u ∈ Y := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
                    (Finset.mem_inter.mp huU).2).2).2).1
                  let D3 := insert u D2
                  have hD3_conn : IsConnectedSet G D3 :=
                    isConnectedSet_insert_of_adj G hD2_conn (Finset.mem_insert_self _ _) hr'u.symm
                  have hR3_0 : Y.filter (fun y => y ∉ D3 ∧ ∀ d ∈ D3, ¬ G.Adj d y) = ∅ := by
                    rw [Finset.eq_empty_iff_forall_notMem]; intro r hr
                    obtain ⟨hrY, hrD3, hrno⟩ := Finset.mem_filter.mp hr
                    have hrR2 : r ∈ R2 := Finset.mem_filter.mpr ⟨hrY,
                      fun h => hrD3 (Finset.mem_insert_of_mem h),
                      fun d hd => hrno d (Finset.mem_insert_of_mem hd)⟩
                    rw [hR2_pair] at hrR2
                    rcases Finset.mem_insert.mp hrR2 with hra | hrb
                    · have : r_miss = ra ∨ r_other = ra := by
                        have := hrm; rw [hR2_pair] at this
                        rcases Finset.mem_insert.mp this with h | h
                        · exact Or.inl h
                        · have hro' := hro; rw [hR2_pair] at hro'
                          rcases Finset.mem_insert.mp hro' with h2 | h2
                          · exact Or.inr h2
                          · exact absurd ((Finset.mem_singleton.mp h).trans (Finset.mem_singleton.mp h2).symm) hne
                      rcases this with rfl | rfl
                      · exact hrno u (Finset.mem_insert_self _ _) (hra ▸ hrmu.symm)
                      · exact hrno u (Finset.mem_insert_self _ _) (hra ▸ hrou.symm)
                    · have hrb' := Finset.mem_singleton.mp hrb
                      have : r_miss = rb ∨ r_other = rb := by
                        have := hrm; rw [hR2_pair] at this
                        rcases Finset.mem_insert.mp this with h | h
                        · have hro' := hro; rw [hR2_pair] at hro'
                          rcases Finset.mem_insert.mp hro' with h2 | h2
                          · exact absurd (h.trans h2.symm) hne
                          · exact Or.inr (Finset.mem_singleton.mp h2)
                        · exact Or.inl (Finset.mem_singleton.mp h)
                      rcases this with rfl | rfl
                      · exact hrno u (Finset.mem_insert_self _ _) (hrb' ▸ hrmu.symm)
                      · exact hrno u (Finset.mem_insert_self _ _) (hrb' ▸ hrou.symm)
                  obtain ⟨D_out, h1, h2, h3, h4, h5, h6⟩ := hfinish_extend D3 (Finset.insert_subset huY hD2_sub)
                    ⟨hD2_Au.choose, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hD2_Au.choose_spec).1, (Finset.mem_inter.mp hD2_Au.choose_spec).2⟩⟩
                    ⟨hD2_Az.choose, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hD2_Az.choose_spec).1, (Finset.mem_inter.mp hD2_Az.choose_spec).2⟩⟩
                    hD3_conn ((Finset.card_insert_le _ _).trans (by omega)) _ rfl (by rw [hR3_0, Finset.card_empty]; omega)
                  exact ⟨D_out, h1, by omega, h3, h4, h5, h6⟩
                by_cases haw' : G.Adj w' ra
                · have hbw' : ¬ G.Adj w' rb := fun h => hboth_w' ⟨haw', h⟩
                  obtain ⟨D_out, h1, h2, h3, h4, h5, h6⟩ := hhit_U_pair rb ra hrb_mem hra_mem hrab_ne.symm hbw'
                  exact ⟨D_out, h1, by omega, h3, h4, h5, h6⟩
                · obtain ⟨D_out, h1, h2, h3, h4, h5, h6⟩ := hhit_U_pair ra rb hra_mem hrb_mem hrab_ne haw'
                  exact ⟨D_out, h1, by omega, h3, h4, h5, h6⟩
      rcases hdx_w12 with hdx1 | hdx2
      · exact h5_of_w w1 w2 hw1NY hw2NY hne12 hP0w1 hP1w1 hP0w2 hP1w2 (hdx1 ▸ hdx0)
      · exact h5_of_w w2 w1 hw2NY hw1NY hne12.symm hP0w2 hP1w2 hP0w1 hP1w1 (hdx2 ▸ hdx0)

set_option maxHeartbeats 800000 in
private lemma nc10_Y_cds_both_d2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (hY8 : 8 ≤ Y.card) (hY10 : Y.card ≤ 10)
    (hYconn : (G.induce (Y : Set V)).Connected)
    (hYint : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card)
    (Au Az : Finset V) (hYdeg4 : ∀ v ∈ Y, v ∉ Au → v ∉ Az → 4 ≤ (G.neighborFinset v ∩ Y).card)
    (P : PathVec (G.induce (Y : Set V)) 2)
    (hP0_Au : (P.f 0).1 ∈ Au) (hPd_Az : (P.f (Fin.last 2)).1 ∈ Az)
    (hN0_ge2 : (((Y \ Finset.univ.image (fun i : Fin (2 + 1) => (P.f i).1)).filter
      (fun w => ∃ x ∈ Finset.univ.image (fun i : Fin (2 + 1) => (P.f i).1), G.Adj x w)).filter
      (fun w => G.Adj (P.f 0).1 w)).card ≥ 2)
    (hNd_ge2 : (((Y \ Finset.univ.image (fun i : Fin (2 + 1) => (P.f i).1)).filter
      (fun w => ∃ x ∈ Finset.univ.image (fun i : Fin (2 + 1) => (P.f i).1), G.Adj x w)).filter
      (fun w => G.Adj (P.f (Fin.last 2)).1 w)).card ≥ 2) :
    ∃ DY : Finset V, DY ⊆ Y ∧ DY.card ≤ Y.card - 4 ∧ IsConnectedSet G DY ∧
      (DY ∩ Au).Nonempty ∧ (DY ∩ Az).Nonempty ∧
      ∀ y ∈ Y, y ∈ DY ∨ ∃ d ∈ DY, G.Adj d y := by
  classical
  let hfinish_extend := nc10_Y_cds_both_d_aux G Y hYconn Au Az
  let D0 : Finset V := Finset.univ.image (fun i : Fin (2 + 1) => (P.f i).1)
  have hD0_sub : D0 ⊆ Y := fun y hy => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact (P.f i).2
  have hD0_card : D0.card = 2 + 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => P.inj (Subtype.ext h)), Finset.card_univ, Fintype.card_fin]
  have hD0_conn : IsConnectedSet G D0 := isConnectedSet_of_pathVec_nc10 G Y P
  have hD0_Au : (D0 ∩ Au).Nonempty :=
    ⟨(P.f 0).1, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ 0), hP0_Au⟩⟩
  have hD0_Az : (D0 ∩ Az).Nonempty :=
    ⟨(P.f (Fin.last 2)).1, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hPd_Az⟩⟩
  let NY : Finset V := (Y \ D0).filter (fun w => ∃ x ∈ D0, G.Adj x w)
  let R0 : Finset V := Y.filter (fun y => y ∉ D0 ∧ ∀ x ∈ D0, ¬ G.Adj x y)
  have hpart_D0 : D0.card + NY.card + R0.card = Y.card := by
    have hdisj1 : Disjoint D0 NY := Finset.disjoint_left.mpr fun x hx h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hx
    have hdisj2 : Disjoint (D0 ∪ NY) R0 := Finset.disjoint_left.mpr fun x hx h => by
      have hR := (Finset.mem_filter.mp h).2
      rcases Finset.mem_union.mp hx with hD | hN
      · exact hR.1 hD
      · obtain ⟨d', hd', hadj⟩ := (Finset.mem_filter.mp hN).2
        exact hR.2 d' hd' hadj
    have hunion : D0 ∪ NY ∪ R0 = Y := by
      ext y; constructor
      · intro h
        rcases Finset.mem_union.mp h with h1 | hR
        · rcases Finset.mem_union.mp h1 with hD | hN
          · exact hD0_sub hD
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hN).1).1
        · exact (Finset.mem_filter.mp hR).1
      · intro hy
        by_cases hyD : y ∈ D0
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hyD)
        · by_cases hyN : ∃ x ∈ D0, G.Adj x y
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy, hyD⟩, hyN⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, hyD, by push Not at hyN; exact hyN⟩)
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1] at hc
    exact hc
  have hN0_ge2' : 2 ≤ (NY.filter (fun w => G.Adj (P.f 0).1 w)).card := by convert hN0_ge2
  have hNd_ge2' : 2 ≤ (NY.filter (fun w => G.Adj (P.f (Fin.last 2)).1 w)).card := by convert hNd_ge2
  have hNY_ge2 : 2 ≤ NY.card :=
    hN0_ge2'.trans (Finset.card_le_card (Finset.filter_subset _ _))
  by_cases hNY3 : 3 ≤ NY.card
  · by_cases hRle : R0.card ≤ Y.card - 7
    · exact hfinish_extend D0 hD0_sub hD0_Au hD0_Az hD0_conn (by omega) R0 rfl (by omega)
    · -- `NY.card = 3`, `R0.card = Y.card - 6 ∈ {2, 3, 4}`!
      have hNY_eq3 : NY.card = 3 := by omega
      have hR_eq : R0.card = Y.card - 6 := by omega
      by_cases h2hit : ∃ w ∈ NY, 2 ≤ (R0.filter (fun r => G.Adj w r)).card
      · obtain ⟨w, hwNY, hw2⟩ := h2hit
        have hwY : w ∈ Y := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwNY).1).1
        have hw_notD0 : w ∉ D0 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwNY).1).2
        obtain ⟨x, hxD0, hxw⟩ := (Finset.mem_filter.mp hwNY).2
        let D1 := insert w D0
        have hD1_card : D1.card = 4 := by dsimp [D1]; rw [Finset.card_insert_of_notMem hw_notD0, hD0_card]
        have hD1_sub : D1 ⊆ Y := Finset.insert_subset hwY hD0_sub
        have hD1_conn : IsConnectedSet G D1 := isConnectedSet_insert_of_adj G hD0_conn hxD0 hxw.symm
        let R1 := Y.filter (fun y => y ∉ D1 ∧ ∀ d ∈ D1, ¬ G.Adj d y)
        have hR1_sub : R1 ⊆ R0 \ R0.filter (fun r => G.Adj w r) := fun r hr => by
          obtain ⟨hrY, hrD1, hrno1⟩ := Finset.mem_filter.mp hr
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hrY, fun h => hrD1 (Finset.mem_insert_of_mem h),
            fun d hd => hrno1 d (Finset.mem_insert_of_mem hd)⟩,
            fun hf => hrno1 w (Finset.mem_insert_self _ _) (Finset.mem_filter.mp hf).2⟩
        have hR1_le : R1.card ≤ Y.card - 8 := by
          have h1 := Finset.card_le_card hR1_sub
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _)] at h1; omega
        exact hfinish_extend D1 hD1_sub
          ⟨(P.f 0).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ 0)), hP0_Au⟩⟩
          ⟨(P.f (Fin.last 2)).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)), hPd_Az⟩⟩
          hD1_conn (by omega) R1 rfl (by omega)
      · push Not at h2hit
        have hw_le1 : ∀ w ∈ NY, (R0.filter (fun r => G.Adj w r)).card ≤ 1 := fun w hw => by have := h2hit w hw; omega
        have hsum_le3 : ∑ w ∈ NY, (R0.filter (fun r => G.Adj w r)).card ≤ 3 := by
          calc ∑ w ∈ NY, (R0.filter (fun r => G.Adj w r)).card
              ≤ ∑ _w ∈ NY, 1 := Finset.sum_le_sum fun w hw => hw_le1 w hw
            _ = NY.card := by simp
            _ = 3 := hNY_eq3
        have hsum_eq : ∑ w ∈ NY, (R0.filter (fun r => G.Adj w r)).card =
            ∑ r ∈ R0, (NY.filter (fun w => G.Adj w r)).card := by
          simp only [Finset.card_filter]; rw [Finset.sum_comm]
        by_cases hY8e : Y.card = 8
        · -- `R0.card = 2`, impossible since each `r ∈ R0` has `≥ 2` in `NY` (`∑ ≥ 4 > 3`)!
          have hR2 : R0.card = 2 := by omega
          have hr_ge2 : ∀ r ∈ R0, 2 ≤ (NY.filter (fun w => G.Adj w r)).card := fun r hr => by
            obtain ⟨hsub, hdisj_rn, _⟩ := nc10_R_nbr_split G Y D0 NY R0 rfl rfl r hr
            have hc := Finset.card_le_card hsub
            rw [Finset.card_union_of_disjoint hdisj_rn, Finset.card_erase_of_mem hr, hR2] at hc
            have hdeg3 := hYint r (Finset.mem_filter.mp hr).1
            omega
          have hsum_ge4 : 4 ≤ ∑ r ∈ R0, (NY.filter (fun w => G.Adj w r)).card := by
            calc 4 = ∑ _r ∈ R0, 2 := by simp [hR2]
              _ ≤ ∑ r ∈ R0, (NY.filter (fun w => G.Adj w r)).card := Finset.sum_le_sum hr_ge2
          omega
        · by_cases hY9e : Y.card = 9
          · -- `R0.card = 3`, `NY.card = 3`: every `r ∈ R0` has `= 1` in `NY` and hits all of `R0.erase r`!
            have hR3 : R0.card = 3 := by omega
            have hr_ge1 : ∀ r ∈ R0, 1 ≤ (NY.filter (fun w => G.Adj w r)).card := fun r hr => by
              obtain ⟨hsub, hdisj_rn, _⟩ := nc10_R_nbr_split G Y D0 NY R0 rfl rfl r hr
              have hc := Finset.card_le_card hsub
              rw [Finset.card_union_of_disjoint hdisj_rn, Finset.card_erase_of_mem hr, hR3] at hc
              have hdeg3 := hYint r (Finset.mem_filter.mp hr).1
              omega
            have hall_eq1 : ∀ r ∈ R0, (NY.filter (fun w => G.Adj w r)).card = 1 := fun r hr => by
              by_contra hne
              have h2 : 2 ≤ (NY.filter (fun w => G.Adj w r)).card := by have := hr_ge1 r hr; omega
              have hsum_ge4 : 4 ≤ ∑ x ∈ R0, (NY.filter (fun w => G.Adj w x)).card := by
                have h1 : ∑ x ∈ R0.erase r, 1 ≤ ∑ x ∈ R0.erase r, (NY.filter (fun w => G.Adj w x)).card :=
                  Finset.sum_le_sum fun x hx => hr_ge1 x (Finset.mem_erase.mp hx).2
                rw [Finset.sum_const, Finset.card_erase_of_mem hr, hR3, smul_eq_mul, mul_one] at h1
                rw [← Finset.add_sum_erase R0 _ hr]; omega
              omega
            obtain ⟨r1, hr1⟩ := Finset.card_pos.mp (by omega : 0 < R0.card)
            obtain ⟨w1, hw1f⟩ := Finset.card_pos.mp (by have := hr_ge1 r1 hr1; omega : 0 < (NY.filter (fun w => G.Adj w r1)).card)
            have hw1NY : w1 ∈ NY := (Finset.mem_filter.mp hw1f).1
            have hw1r1 : G.Adj w1 r1 := (Finset.mem_filter.mp hw1f).2
            have hw1Y : w1 ∈ Y := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw1NY).1).1
            obtain ⟨x, hxD0, hxw1⟩ := (Finset.mem_filter.mp hw1NY).2
            have hr1Y : r1 ∈ Y := (Finset.mem_filter.mp hr1).1
            obtain ⟨_, _, hall_adj⟩ := nc10_R_nbr_split G Y D0 NY R0 rfl rfl r1 hr1
            have hr1_all : ∀ r ∈ R0.erase r1, G.Adj r1 r := hall_adj (by
              rw [Finset.card_erase_of_mem hr1, hR3, hall_eq1 r1 hr1]; exact hYint r1 hr1Y)
            let D2 := insert r1 (insert w1 D0)
            have hD2_conn : IsConnectedSet G D2 :=
              isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD0_conn hxD0 hxw1.symm)
                (Finset.mem_insert_self _ _) hw1r1.symm
            have hD2_sub : D2 ⊆ Y := Finset.insert_subset hr1Y (Finset.insert_subset hw1Y hD0_sub)
            have hD2_card : D2.card ≤ 5 := by
              dsimp only [D2]
              have h1 := Finset.card_insert_le r1 (insert w1 D0); have h2 := Finset.card_insert_le w1 D0; omega
            refine hfinish_extend D2 hD2_sub
              ⟨(P.f 0).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem _ (Finset.mem_univ 0))), hP0_Au⟩⟩
              ⟨(P.f (Fin.last 2)).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem _ (Finset.mem_univ _))), hPd_Az⟩⟩
              hD2_conn (by omega) _ rfl ?_
            have hR2_0 : Y.filter (fun y => y ∉ D2 ∧ ∀ d ∈ D2, ¬ G.Adj d y) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro r hr
              obtain ⟨hrY, hrD2, hrno⟩ := Finset.mem_filter.mp hr
              have hrR0 : r ∈ R0 := Finset.mem_filter.mpr ⟨hrY,
                fun h => hrD2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)),
                fun d hd => hrno d (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd))⟩
              have hr_ne : r ≠ r1 := fun h => hrD2 (h ▸ Finset.mem_insert_self _ _)
              exact hrno r1 (Finset.mem_insert_self _ _) (hr1_all r (Finset.mem_erase.mpr ⟨hr_ne, hrR0⟩))
            rw [hR2_0, Finset.card_empty]; omega
          · -- `Y.card = 10`, `R0.card = 4`: `nc10_zero_NY_of_sum` gives `r1 ∈ R0` with `0` in `NY` (`r1` hits ALL `3` others of `R0`!)
            have hY10e : Y.card = 10 := by omega
            have hR4 : R0.card = 4 := by omega
            obtain ⟨r1, hr1R0, hr1_zero⟩ := nc10_zero_NY_of_sum G NY R0 (by omega) hw_le1
            have hr1Y : r1 ∈ Y := (Finset.mem_filter.mp hr1R0).1
            obtain ⟨_, _, hall_adj⟩ := nc10_R_nbr_split G Y D0 NY R0 rfl rfl r1 hr1R0
            have hr1_all : ∀ r ∈ R0.erase r1, G.Adj r1 r := hall_adj (by
              rw [Finset.card_erase_of_mem hr1R0, hR4, hr1_zero]; exact hYint r1 hr1Y)
            obtain ⟨w0, hw0Y, ⟨dw, hdwD0, hdww⟩, r0, hr0Y, hr0_unc, hw0r0⟩ :=
              exists_edge_into_uncovered_nc10 G Y hYconn D0 hD0_sub
                ⟨(P.f 0).1, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩ hr1Y (Finset.mem_filter.mp hr1R0).2
            have hw0_notD0 : w0 ∉ D0 := fun h => hr0_unc.2 w0 h hw0r0
            have hw0NY : w0 ∈ NY := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw0Y, hw0_notD0⟩, dw, hdwD0, hdww⟩
            have hr0R0 : r0 ∈ R0 := Finset.mem_filter.mpr ⟨hr0Y, hr0_unc⟩
            have hr0_ne_r1 : r0 ≠ r1 := fun h => by
              have hm : w0 ∈ NY.filter (fun w => G.Adj w r1) := Finset.mem_filter.mpr ⟨hw0NY, h ▸ hw0r0⟩
              rw [Finset.card_eq_zero.mp hr1_zero] at hm; exact Finset.notMem_empty _ hm
            have hr1r0 : G.Adj r1 r0 := hr1_all r0 (Finset.mem_erase.mpr ⟨hr0_ne_r1, hr0R0⟩)
            let D2 := insert r1 (insert r0 (insert w0 D0))
            have hD2_conn : IsConnectedSet G D2 :=
              isConnectedSet_insert_of_adj G
                (isConnectedSet_insert_of_adj G
                  (isConnectedSet_insert_of_adj G hD0_conn hdwD0 hdww.symm)
                  (Finset.mem_insert_self _ _) hw0r0.symm)
                (Finset.mem_insert_self _ _) hr1r0
            have hD2_sub : D2 ⊆ Y := Finset.insert_subset hr1Y (Finset.insert_subset hr0Y (Finset.insert_subset hw0Y hD0_sub))
            have hD2_card : D2.card ≤ 6 := by
              dsimp only [D2]
              have h1 := Finset.card_insert_le r1 (insert r0 (insert w0 D0))
              have h2 := Finset.card_insert_le r0 (insert w0 D0)
              have h3 := Finset.card_insert_le w0 D0; omega
            refine hfinish_extend D2 hD2_sub
              ⟨(P.f 0).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ 0)))), hP0_Au⟩⟩
              ⟨(P.f (Fin.last 2)).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))), hPd_Az⟩⟩
              hD2_conn (by omega) _ rfl ?_
            have hR2_0 : Y.filter (fun y => y ∉ D2 ∧ ∀ d ∈ D2, ¬ G.Adj d y) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro r hr
              obtain ⟨hrY, hrD2, hrno⟩ := Finset.mem_filter.mp hr
              have hrR0 : r ∈ R0 := Finset.mem_filter.mpr ⟨hrY,
                fun h => hrD2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))),
                fun d hd => hrno d (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd)))⟩
              have hr_ne : r ≠ r1 := fun h => hrD2 (h ▸ Finset.mem_insert_self _ _)
              exact hrno r1 (Finset.mem_insert_self _ _) (hr1_all r (Finset.mem_erase.mpr ⟨hr_ne, hrR0⟩))
            rw [hR2_0, Finset.card_empty]; omega
  · -- `NY.card = 2`: `NY = {w₁, w₂}`, `P.f 0` and `P.f 2` both hit `w₁` and `w₂`!
    have hNY_eq2 : NY.card = 2 := by omega
    obtain ⟨w1, w2, hne12, hNY_pair⟩ := Finset.card_eq_two.mp hNY_eq2
    have hw1NY : w1 ∈ NY := hNY_pair ▸ Finset.mem_insert_self _ _
    have hw2NY : w2 ∈ NY := hNY_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hw1Y : w1 ∈ Y := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw1NY).1).1
    have hw2Y : w2 ∈ Y := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw2NY).1).1
    have hN0_eq : NY.filter (fun w => G.Adj (P.f 0).1 w) = NY :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hN2_eq : NY.filter (fun w => G.Adj (P.f (Fin.last 2)).1 w) = NY :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hP0w1 : G.Adj (P.f 0).1 w1 := (Finset.mem_filter.mp (hN0_eq ▸ hw1NY)).2
    have hP0w2 : G.Adj (P.f 0).1 w2 := (Finset.mem_filter.mp (hN0_eq ▸ hw2NY)).2
    have hP2w1 : G.Adj (P.f (Fin.last 2)).1 w1 := (Finset.mem_filter.mp (hN2_eq ▸ hw1NY)).2
    have hP2w2 : G.Adj (P.f (Fin.last 2)).1 w2 := (Finset.mem_filter.mp (hN2_eq ▸ hw2NY)).2
    -- `D1 := {(P.f 0).1, w1, (P.f 2).1, w2}` (`card ≤ 4`, covers `D0 ∪ NY` since `P.f 0 ~ P.f 1`!)
    let D1 : Finset V := {(P.f 0).1, w1, (P.f (Fin.last 2)).1, w2}
    have hD1_sub : D1 ⊆ Y := Finset.insert_subset (P.f 0).2 (Finset.insert_subset hw1Y
      (Finset.insert_subset (P.f (Fin.last 2)).2 (Finset.singleton_subset_iff.mpr hw2Y)))
    have hD1_conn : IsConnectedSet G D1 := by
      have hS1 := isConnectedSet_singleton_nc10 G w2
      have hS2 := isConnectedSet_insert_of_adj G hS1 (Finset.mem_singleton_self _) hP0w2
      have hS3 := isConnectedSet_insert_of_adj G hS2 (Finset.mem_insert_self _ _) hP0w1.symm
      have hS4 := isConnectedSet_insert_of_adj G hS3 (Finset.mem_insert_self _ _) hP2w1
      have heq : insert (P.f (Fin.last 2)).1 (insert w1 (insert (P.f 0).1 {w2})) = D1 := by
        ext z; simp [D1, or_comm, or_left_comm, or_assoc]
      exact heq ▸ hS4
    have hD1_card : D1.card ≤ 4 := by
      dsimp only [D1]
      have h1 := Finset.card_insert_le (P.f 0).1 {w1, (P.f (Fin.last 2)).1, w2}
      have h2 := Finset.card_insert_le w1 {(P.f (Fin.last 2)).1, w2}
      have h3 := Finset.card_insert_le (P.f (Fin.last 2)).1 {w2}
      rw [Finset.card_singleton] at h3; omega
    have hD1_Au : (D1 ∩ Au).Nonempty := ⟨(P.f 0).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hP0_Au⟩⟩
    have hD1_Az : (D1 ∩ Az).Nonempty := ⟨(P.f (Fin.last 2)).1, Finset.mem_inter.mpr
      ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), hPd_Az⟩⟩
    let R1 := Y.filter (fun y => y ∉ D1 ∧ ∀ d ∈ D1, ¬ G.Adj d y)
    have hR1_sub_R0 : R1 ⊆ R0 := fun r hr => by
      obtain ⟨hrY, hrD1, hrno⟩ := Finset.mem_filter.mp hr
      refine Finset.mem_filter.mpr ⟨hrY, fun h => ?_, fun d hd => ?_⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
        fin_cases i
        · exact hrD1 (Finset.mem_insert_self _ _)
        · exact hrno (P.f 0).1 (Finset.mem_insert_self _ _) (P.adj 0)
        · exact hrD1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
        fin_cases i
        · exact hrno (P.f 0).1 (Finset.mem_insert_self _ _)
        · intro h1r
          -- Wait: `P.f 1 ∈ D0` COULD hit `r`? If `P.f 1 ~ r`, then `r ∈ NY = {w1, w2} ⊆ D1`, contradicting `hrD1`!
          have hrNY : r ∈ NY := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hrY, fun hD0 => by
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hD0
            rw [← hj] at hrD1 hrno
            fin_cases j
            · exact hrD1 (Finset.mem_insert_self _ _)
            · exact hrno (P.f 0).1 (Finset.mem_insert_self _ _) (P.adj 0)
            · exact hrD1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))⟩,
            (P.f 1).1, Finset.mem_image_of_mem _ (Finset.mem_univ 1), h1r⟩
          rw [hNY_pair] at hrNY
          rcases Finset.mem_insert.mp hrNY with rfl | hr2
          · exact hrD1 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · rw [Finset.mem_singleton.mp hr2] at hrD1
            exact hrD1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
        · exact hrno (P.f (Fin.last 2)).1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    have hR0_card : R0.card = Y.card - 5 := by omega
    have hr1_degR0 : ∀ r ∈ R1, G.neighborFinset r ∩ Y ⊆ R0.erase r := fun r hr u hu => by
      obtain ⟨hsub, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 rfl rfl r (hR1_sub_R0 hr)
      rcases Finset.mem_union.mp (hsub hu) with h | h
      · exact h
      · exfalso
        have hw : u ∈ NY := (Finset.mem_filter.mp h).1
        have hadj : G.Adj u r := (Finset.mem_filter.mp h).2
        rw [hNY_pair] at hw
        rcases Finset.mem_insert.mp hw with hu1 | hu2
        · rw [hu1] at hadj
          exact (Finset.mem_filter.mp hr).2.2 w1 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hadj
        · rw [Finset.mem_singleton.mp hu2] at hadj
          exact (Finset.mem_filter.mp hr).2.2 w2
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))) hadj
    by_cases hR1_le : R1.card ≤ Y.card - 8
    · exact hfinish_extend D1 hD1_sub hD1_Au hD1_Az hD1_conn (by omega) R1 rfl (by omega)
    · -- `Y.card ∈ {9, 10}` (`Y.card = 8` has `R0.card = 3` ⇒ every `r ∈ R1` has `deg ≤ 2 < 3`, impossible!)
      have hR1_ne : R1.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨r_pick, hr_pick⟩ := hR1_ne
      have hY_ge9 : 9 ≤ Y.card := by
        by_contra hlt
        have hR0_3 : R0.card = 3 := by omega
        have hrY := (Finset.mem_filter.mp hr_pick).1
        have h1 := (Finset.card_le_card (hr1_degR0 r_pick hr_pick))
        rw [Finset.card_erase_of_mem (hR1_sub_R0 hr_pick), hR0_3] at h1
        have := hYint r_pick hrY; omega
      obtain ⟨x0, hx0Y, ⟨dx, hdxD1, hdx0⟩, r', hr'Y, hr'_unc, hx0r'⟩ :=
        exists_edge_into_uncovered_nc10 G Y hYconn D1 hD1_sub
          ⟨(P.f 0).1, Finset.mem_insert_self _ _⟩
          (Finset.mem_filter.mp hr_pick).1 (Finset.mem_filter.mp hr_pick).2
      have hr'R1 : r' ∈ R1 := Finset.mem_filter.mpr ⟨hr'Y, hr'_unc⟩
      have hr'R0 : r' ∈ R0 := hR1_sub_R0 hr'R1
      have hx0_notD1 : x0 ∉ D1 := fun h => hr'_unc.2 x0 h hx0r'
      have hdx_w12 : dx = w1 ∨ dx = w2 := by
        have h_not_D0_adj : ∀ i : Fin 3, (i = 0 ∨ i = Fin.last 2) → ¬ G.Adj (P.f i).1 x0 := fun i hi hadj => by
          have hx0NY : x0 ∈ NY := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx0Y, fun hD0 => by
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hD0; rw [← hj] at hx0_notD1 hx0r'
            fin_cases j
            · exact hx0_notD1 (Finset.mem_insert_self _ _)
            · have hr'NY : r' ∈ NY := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hr'Y, fun hD0' => by
                obtain ⟨jj, _, hjj⟩ := Finset.mem_image.mp hD0'; rw [← hjj] at hr'_unc
                fin_cases jj
                · exact hr'_unc.1 (Finset.mem_insert_self _ _)
                · exact hr'_unc.2 (P.f 0).1 (Finset.mem_insert_self _ _) (P.adj 0)
                · exact hr'_unc.1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))⟩,
                (P.f 1).1, Finset.mem_image_of_mem _ (Finset.mem_univ 1), hx0r'⟩
              rw [hNY_pair] at hr'NY
              rcases Finset.mem_insert.mp hr'NY with h11 | h22
              · exact hr'_unc.1 (h11 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              · rw [Finset.mem_singleton.mp h22] at hr'_unc
                exact hr'_unc.1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
            · exact hx0_notD1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))⟩,
            (P.f i).1, Finset.mem_image_of_mem _ (Finset.mem_univ i), hadj⟩
          rw [hNY_pair] at hx0NY
          rcases Finset.mem_insert.mp hx0NY with rfl | hx2
          · exact hx0_notD1 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · rw [Finset.mem_singleton.mp hx2] at hx0_notD1
            exact hx0_notD1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
        rcases Finset.mem_insert.mp hdxD1 with rfl | h1
        · exact absurd hdx0 (h_not_D0_adj 0 (Or.inl rfl))
        · rcases Finset.mem_insert.mp h1 with rfl | h2
          · exact Or.inl rfl
          · rcases Finset.mem_insert.mp h2 with rfl | h3
            · exact absurd hdx0 (h_not_D0_adj (Fin.last 2) (Or.inr rfl))
            · rw [Finset.mem_singleton.mp h3]; exact Or.inr rfl
      have hbuild_d2 : ∀ (w w' : V), w ∈ NY → w' ∈ NY → w ≠ w' →
          G.Adj (P.f 0).1 w → G.Adj (P.f (Fin.last 2)).1 w → G.Adj (P.f 0).1 w' → G.Adj w x0 →
          ∃ DY : Finset V, DY ⊆ Y ∧ DY.card ≤ Y.card - 4 ∧ IsConnectedSet G DY ∧
            (DY ∩ Au).Nonempty ∧ (DY ∩ Az).Nonempty ∧ ∀ y ∈ Y, y ∈ DY ∨ ∃ d ∈ DY, G.Adj d y := by
        intro w w' hwNY hw'NY hww' hP0w hP2w hP0w' hwx0
        have hwY : w ∈ Y := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwNY).1).1
        have hw'Y : w' ∈ Y := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw'NY).1).1
        have hNY_ww' : NY = {w, w'} := (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hwNY (Finset.singleton_subset_iff.mpr hw'NY))
          (by rw [Finset.card_pair hww', hNY_eq2])).symm
        let D2 : Finset V := {(P.f 0).1, w, (P.f (Fin.last 2)).1, x0, r'}
        have hD2_sub : D2 ⊆ Y := Finset.insert_subset (P.f 0).2 (Finset.insert_subset hwY
          (Finset.insert_subset (P.f (Fin.last 2)).2 (Finset.insert_subset hx0Y (Finset.singleton_subset_iff.mpr hr'Y))))
        -- Wait: check order in `isConnectedSet_insert_of_adj`! `{P0, w, P2, x0, r'}`:
        -- start `{r'}`, insert `x0` (`x0 ~ r'`), insert `P2` (`P2 ~ w`? No, `w` isn't in `{x0, r'}` yet!),
        -- so insert `w` first (`w ~ x0`), then `P2` (`P2 ~ w`), then `P0` (`P0 ~ w`)!
        have hD2_conn' : IsConnectedSet G D2 := by
          have hS1 := isConnectedSet_singleton_nc10 G r'
          have hS2 := isConnectedSet_insert_of_adj G hS1 (Finset.mem_singleton_self _) hx0r'
          have hS3 := isConnectedSet_insert_of_adj G hS2 (Finset.mem_insert_self _ _) hwx0
          have hS4 := isConnectedSet_insert_of_adj G hS3 (Finset.mem_insert_self _ _) hP2w
          have hS5 := isConnectedSet_insert_of_adj G hS4 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hP0w
          have heq : insert (P.f 0).1 (insert (P.f (Fin.last 2)).1 (insert w (insert x0 {r'}))) = D2 := by
            ext z; simp [D2, or_comm, or_left_comm, or_assoc]
          exact heq ▸ hS5
        have hD2_card : D2.card ≤ 5 := by
          dsimp only [D2]
          have h1 := Finset.card_insert_le (P.f 0).1 {w, (P.f (Fin.last 2)).1, x0, r'}
          have h2 := Finset.card_insert_le w {(P.f (Fin.last 2)).1, x0, r'}
          have h3 := Finset.card_insert_le (P.f (Fin.last 2)).1 {x0, r'}
          have h4 := Finset.card_insert_le x0 {r'}; rw [Finset.card_singleton] at h4; omega
        have hD2_Au : (D2 ∩ Au).Nonempty := ⟨(P.f 0).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hP0_Au⟩⟩
        have hD2_Az : (D2 ∩ Az).Nonempty := ⟨(P.f (Fin.last 2)).1, Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), hPd_Az⟩⟩
        let R2 := Y.filter (fun y => y ∉ D2 ∧ ∀ d ∈ D2, ¬ G.Adj d y)
        have hR2_sub : R2 ⊆ (R0.erase r') \ (G.neighborFinset r' ∩ Y) := fun r hr => by
          obtain ⟨hrY, hrD2, hrno⟩ := Finset.mem_filter.mp hr
          have hrR0 : r ∈ R0 := Finset.mem_filter.mpr ⟨hrY,
            fun h => by
              obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h; rw [← hj] at hrD2 hrno
              fin_cases j
              · exact hrD2 (Finset.mem_insert_self _ _)
              · exact hrno (P.f 0).1 (Finset.mem_insert_self _ _) (P.adj 0)
              · exact hrD2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))),
            fun d hd hdr => by
              obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hd; rw [← hj] at hdr
              fin_cases j
              · exact hrno (P.f 0).1 (Finset.mem_insert_self _ _) hdr
              · have hrNY : r ∈ NY := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hrY, fun hD0 => by
                  obtain ⟨jj, _, hjj⟩ := Finset.mem_image.mp hD0; rw [← hjj] at hrD2 hrno
                  fin_cases jj
                  · exact hrD2 (Finset.mem_insert_self _ _)
                  · exact hrno (P.f 0).1 (Finset.mem_insert_self _ _) (P.adj 0)
                  · exact hrD2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))⟩,
                  (P.f 1).1, Finset.mem_image_of_mem _ (Finset.mem_univ 1), hdr⟩
                rw [hNY_ww'] at hrNY
                rcases Finset.mem_insert.mp hrNY with rfl | hrw'
                · exact hrD2 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                · exact hrno (P.f 0).1 (Finset.mem_insert_self _ _) ((Finset.mem_singleton.mp hrw') ▸ hP0w')
              · exact hrno (P.f (Fin.last 2)).1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) hdr⟩
          have hr_ne : r ≠ r' := fun h => hrD2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hr_ne, hrR0⟩, fun hm =>
            hrno r' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
              ((G.mem_neighborFinset r' r).mp (Finset.mem_inter.mp hm).1)⟩
        have hR2_le : R2.card ≤ Y.card - 9 := by
          have h1 := Finset.card_le_card hR2_sub
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hr1_degR0 r' hr'R1),
              Finset.card_erase_of_mem hr'R0, hR0_card] at h1
          have hdeg := hYint r' hr'Y; omega
        exact hfinish_extend D2 hD2_sub hD2_Au hD2_Az hD2_conn' (by omega) R2 rfl (by omega)
      rcases hdx_w12 with hdx1 | hdx2
      · exact hbuild_d2 w1 w2 hw1NY hw2NY hne12 hP0w1 hP2w1 hP0w2 (hdx1 ▸ hdx0)
      · exact hbuild_d2 w2 w1 hw2NY hw1NY hne12.symm hP0w2 hP2w2 hP0w1 (hdx2 ▸ hdx0)

set_option maxHeartbeats 800000 in
private lemma nc10_Y_cds_both (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (hY8 : 8 ≤ Y.card) (hY10 : Y.card ≤ 10)
    (hYconn : (G.induce (Y : Set V)).Connected)
    (hYint : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card)
    (Au Az : Finset V) (hAuSub : Au ⊆ Y) (hAzSub : Az ⊆ Y)
    (hdisj : Disjoint Au Az) (hAuNe : Au.Nonempty) (hAzNe : Az.Nonempty)
    (hYdeg4 : ∀ v ∈ Y, v ∉ Au → v ∉ Az → 4 ≤ (G.neighborFinset v ∩ Y).card) :
    ∃ DY : Finset V, DY ⊆ Y ∧ DY.card ≤ Y.card - 4 ∧ IsConnectedSet G DY ∧
      (DY ∩ Au).Nonempty ∧ (DY ∩ Az).Nonempty ∧
      ∀ y ∈ Y, y ∈ DY ∨ ∃ d ∈ DY, G.Adj d y := by
  classical
  let H := G.induce (Y : Set V)
  have hcardY : Fintype.card (Y : Set V) = Y.card := Fintype.card_coe Y
  have hH_min : ∀ u : (Y : Set V), 3 ≤ H.degree u := fun u => by
    rw [induce_deg_eq_inter_nc10]; exact hYint u.1 u.2
  -- Shortest `H`-path from `Au` to `Az`
  let S_len : Finset ℕ := (Finset.range (Y.card + 1)).filter
    (fun k => ∃ P : PathVec H k, (P.f 0).1 ∈ Au ∧ (P.f (Fin.last k)).1 ∈ Az)
  have hS_ne : S_len.Nonempty := by
    obtain ⟨a0, ha0⟩ := hAuNe; obtain ⟨c0, hc0⟩ := hAzNe
    obtain ⟨W⟩ := hYconn ⟨a0, hAuSub ha0⟩ ⟨c0, hAzSub hc0⟩
    let q := W.toPath
    obtain ⟨P, hP0, hPl⟩ := pathVec_of_walk_isPath_nc10 H q.1 q.2
    have hlen : q.1.length < Y.card + 1 := by
      have hnd : q.1.support.Nodup := q.2.support_nodup
      have hle := hnd.length_le_card
      rw [q.1.length_support, hcardY] at hle; omega
    exact ⟨q.1.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlen, P, by rw [hP0]; exact ha0, by rw [hPl]; exact hc0⟩⟩
  let d := S_len.min' hS_ne
  have hd_mem : d ∈ S_len := Finset.min'_mem S_len hS_ne
  have hd_min : ∀ k, (∃ P : PathVec H k, (P.f 0).1 ∈ Au ∧ (P.f (Fin.last k)).1 ∈ Az) → d ≤ k := by
    intro k hk
    by_cases hlt : k < Y.card + 1
    · exact Finset.min'_le S_len k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hk⟩)
    · obtain ⟨P, _⟩ := hk
      have hle := Fintype.card_le_of_injective P.f P.inj
      rw [Fintype.card_fin, hcardY] at hle; omega
  obtain ⟨P, hP0_Au, hPd_Az⟩ := (Finset.mem_filter.mp hd_mem).2
  have hd1 : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have hfl : Fin.last d = 0 := Fin.ext (by simp [Fin.last, hd0])
    rw [hfl] at hPd_Az
    exact Finset.disjoint_left.mp hdisj hP0_Au hPd_Az
  have hno_chord : ∀ i j : Fin (d + 1), i.1 < j.1 → H.Adj (P.f i) (P.f j) → j.1 = i.1 + 1 := by
    intro i j hij hadj
    by_contra hne
    have hgap : i.1 + 2 ≤ j.1 := by omega
    let k' := d - (j.1 - i.1 - 1)
    have hk'lt : k' < d := by omega
    let P' : PathVec H k' := {
      f := fun t => if t.1 ≤ i.1 then P.f ⟨t.1, by omega⟩ else P.f ⟨t.1 + (j.1 - i.1 - 1), by omega⟩
      inj := fun t1 t2 h12 => by
        dsimp only at h12
        by_cases h1 : t1.1 ≤ i.1 <;> by_cases h2 : t2.1 ≤ i.1
        · rw [if_pos h1, if_pos h2] at h12
          have := congrArg Fin.val (P.inj h12); ext; exact this
        · rw [if_pos h1, if_neg h2] at h12
          have := congrArg Fin.val (P.inj h12); dsimp at this; exfalso; omega
        · rw [if_neg h1, if_pos h2] at h12
          have := congrArg Fin.val (P.inj h12); dsimp at this; exfalso; omega
        · rw [if_neg h1, if_neg h2] at h12
          have := congrArg Fin.val (P.inj h12); dsimp at this; ext; omega
      adj := fun t => by
        by_cases ht1 : t.1 < i.1
        · rw [if_pos (by change t.1 ≤ i.1; omega), if_pos (by change t.1 + 1 ≤ i.1; omega)]
          exact P.adj ⟨t.1, by omega⟩
        · by_cases ht2 : t.1 = i.1
          · rw [if_pos (by change t.1 ≤ i.1; omega), if_neg (by change ¬ (t.1 + 1 ≤ i.1); omega)]
            convert hadj using 2 <;> ext <;> dsimp <;> omega
          · rw [if_neg (by change ¬ t.1 ≤ i.1; omega), if_neg (by change ¬ (t.1 + 1 ≤ i.1); omega)]
            have hstep := P.adj ⟨t.1 + (j.1 - i.1 - 1), by omega⟩
            convert hstep using 2 <;> ext <;> dsimp <;> omega
    }
    have h0' : (P'.f 0).1 ∈ Au := by
      have h0le : (0 : Fin (k' + 1)).1 ≤ i.1 := Nat.zero_le _
      change (if (0 : Fin (k' + 1)).1 ≤ i.1 then P.f ⟨0, by omega⟩ else P.f ⟨0 + (j.1 - i.1 - 1), by omega⟩).1 ∈ Au
      rw [if_pos h0le]
      exact hP0_Au
    have hl' : (P'.f (Fin.last k')).1 ∈ Az := by
      have hnle : ¬ (Fin.last k').1 ≤ i.1 := by simp [Fin.last]; omega
      change (if (Fin.last k').1 ≤ i.1 then P.f ⟨(Fin.last k').1, by omega⟩ else P.f ⟨(Fin.last k').1 + (j.1 - i.1 - 1), by omega⟩).1 ∈ Az
      rw [if_neg hnle]
      have hidx : (⟨(Fin.last k').1 + (j.1 - i.1 - 1), by omega⟩ : Fin (d + 1)) = Fin.last d :=
        Fin.ext (by simp [Fin.last]; omega)
      rw [hidx]; exact hPd_Az
    exact absurd (hd_min k' ⟨P', h0', hl'⟩) (by omega)
  have hmid_deg4 : ∀ i : Fin (d + 1), 0 < i.1 → i.1 < d → 4 ≤ H.degree (P.f i) := fun i hi0 hid => by
    refine (induce_deg_eq_inter_nc10 G Y (P.f i)).symm ▸ hYdeg4 (P.f i).1 (P.f i).2 ?_ ?_
    · intro hiAu
      let k' := d - i.1
      let P' : PathVec H k' := {
        f := fun t => P.f ⟨t.1 + i.1, by omega⟩
        inj := fun t1 t2 h12 => by have := congrArg Fin.val (P.inj h12); dsimp at this; ext; omega
        adj := fun t => by
          have hstep := P.adj ⟨t.1 + i.1, by omega⟩
          convert hstep using 2 <;> ext <;> dsimp <;> omega }
      have h0' : (P'.f 0).1 ∈ Au := by
        have hidx : (⟨(0 : Fin (k' + 1)).1 + i.1, by omega⟩ : Fin (d + 1)) = i := Fin.ext (by simp)
        change (P.f ⟨(0 : Fin (k' + 1)).1 + i.1, by omega⟩).1 ∈ Au
        rw [hidx]; exact hiAu
      have hl' : (P'.f (Fin.last k')).1 ∈ Az := by
        have hidx : (⟨(Fin.last k').1 + i.1, by omega⟩ : Fin (d + 1)) = Fin.last d :=
          Fin.ext (by simp [Fin.last]; omega)
        change (P.f ⟨(Fin.last k').1 + i.1, by omega⟩).1 ∈ Az
        rw [hidx]; exact hPd_Az
      exact absurd (hd_min k' ⟨P', h0', hl'⟩) (by omega)
    · intro hiAz
      let k' := i.1
      let P' : PathVec H k' := {
        f := fun t => P.f ⟨t.1, by omega⟩
        inj := fun t1 t2 h12 => by have := congrArg Fin.val (P.inj h12); dsimp at this; ext; omega
        adj := fun t => P.adj ⟨t.1, by omega⟩ }
      have h0' : (P'.f 0).1 ∈ Au := hP0_Au
      have hl' : (P'.f (Fin.last k')).1 ∈ Az := by
        have hidx : (⟨(Fin.last k').1, by omega⟩ : Fin (d + 1)) = i := Fin.ext (by simp [Fin.last]; rfl)
        change (P.f ⟨(Fin.last k').1, by omega⟩).1 ∈ Az
        rw [hidx]; exact hiAz
      exact absurd (hd_min k' ⟨P', h0', hl'⟩) (by omega)
  let D0 : Finset V := Finset.univ.image (fun i : Fin (d + 1) => (P.f i).1)
  have hD0_sub : D0 ⊆ Y := fun y hy => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact (P.f i).2
  have hD0_card : D0.card = d + 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => P.inj (Subtype.ext h)), Finset.card_univ, Fintype.card_fin]
  have hD0_conn : IsConnectedSet G D0 := isConnectedSet_of_pathVec_nc10 G Y P
  have hD0_Au : ((D0 ∩ Au).Nonempty) :=
    ⟨(P.f 0).1, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ 0), hP0_Au⟩⟩
  have hD0_Az : ((D0 ∩ Az).Nonempty) :=
    ⟨(P.f (Fin.last d)).1, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hPd_Az⟩⟩
  let NY : Finset V := (Y \ D0).filter (fun w => ∃ x ∈ D0, G.Adj x w)
  let R0 : Finset V := Y.filter (fun y => y ∉ D0 ∧ ∀ x ∈ D0, ¬ G.Adj x y)
  have hpart_D0 : D0.card + NY.card + R0.card = Y.card := by
    have hdisj1 : Disjoint D0 NY := Finset.disjoint_left.mpr fun x hx h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hx
    have hdisj2 : Disjoint (D0 ∪ NY) R0 := Finset.disjoint_left.mpr fun x hx h => by
      have hR := (Finset.mem_filter.mp h).2
      rcases Finset.mem_union.mp hx with hD | hN
      · exact hR.1 hD
      · obtain ⟨d', hd', hadj⟩ := (Finset.mem_filter.mp hN).2
        exact hR.2 d' hd' hadj
    have hunion : D0 ∪ NY ∪ R0 = Y := by
      ext y; constructor
      · intro h
        rcases Finset.mem_union.mp h with h1 | hR
        · rcases Finset.mem_union.mp h1 with hD | hN
          · exact hD0_sub hD
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hN).1).1
        · exact (Finset.mem_filter.mp hR).1
      · intro hy
        by_cases hyD : y ∈ D0
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hyD)
        · by_cases hyN : ∃ x ∈ D0, G.Adj x y
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy, hyD⟩, hyN⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, hyD, by push Not at hyN; exact hyN⟩)
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1] at hc
    exact hc
  have hN0_ge2 : (NY.filter (fun w => G.Adj (P.f 0).1 w)).card ≥ 2 := by
    have hsub : (H.neighborFinset (P.f 0)).erase (P.f ⟨1, by omega⟩) ⊆
        (NY.filter (fun w => G.Adj (P.f 0).1 w)).attach.image (fun w => ⟨w.1, (Finset.mem_sdiff.mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp w.2).1).1).1⟩) := fun u hu => by
      obtain ⟨hu1, huN⟩ := Finset.mem_erase.mp hu
      have hadj0 : G.Adj (P.f 0).1 u.1 := (H.mem_neighborFinset _ _).mp huN
      have hu_notD0 : u.1 ∉ D0 := fun hD => by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hD
        have hj' : P.f j = u := Subtype.ext hj
        have hj0 : 0 < j.1 := by
          by_contra h0; have : j = 0 := Fin.ext (by change j.1 = 0; omega)
          exact H.loopless.irrefl _ (hj' ▸ this ▸ (H.mem_neighborFinset _ _).mp huN)
        have hj1 := hno_chord 0 j hj0 (hj' ▸ (H.mem_neighborFinset _ _).mp huN)
        exact hu1 (hj' ▸ congrArg P.f (Fin.ext (by change j.1 = 1; have h0v : (0 : Fin (d + 1)).1 = 0 := rfl; rw [h0v] at hj1; exact hj1)))
      have huNY : u.1 ∈ NY.filter (fun w => G.Adj (P.f 0).1 w) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨u.2, hu_notD0⟩,
          (P.f 0).1, Finset.mem_image_of_mem _ (Finset.mem_univ 0), hadj0⟩, hadj0⟩
      exact Finset.mem_image.mpr ⟨⟨u.1, huNY⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
    have hc := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_attach]))
    have hdeg0 := hH_min (P.f 0)
    rw [← H.card_neighborFinset_eq_degree] at hdeg0
    have he := Finset.card_erase_le (s := H.neighborFinset (P.f 0)) (a := P.f ⟨1, by omega⟩)
    by_cases h1in : P.f ⟨1, by omega⟩ ∈ H.neighborFinset (P.f 0)
    · have hce := Finset.card_erase_of_mem h1in; omega
    · rw [Finset.erase_eq_of_notMem h1in] at hc; omega
  have hNd_ge2 : (NY.filter (fun w => G.Adj (P.f (Fin.last d)).1 w)).card ≥ 2 := by
    have hsub : (H.neighborFinset (P.f (Fin.last d))).erase (P.f ⟨d - 1, by omega⟩) ⊆
        (NY.filter (fun w => G.Adj (P.f (Fin.last d)).1 w)).attach.image (fun w => ⟨w.1, (Finset.mem_sdiff.mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp w.2).1).1).1⟩) := fun u hu => by
      obtain ⟨hu1, huN⟩ := Finset.mem_erase.mp hu
      have hadj_d : G.Adj (P.f (Fin.last d)).1 u.1 := (H.mem_neighborFinset _ _).mp huN
      have hu_notD0 : u.1 ∉ D0 := fun hD => by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hD
        have hj' : P.f j = u := Subtype.ext hj
        have hjd : j.1 < d := by
          by_contra hge; have : j = Fin.last d := Fin.ext (by simp [Fin.last]; omega)
          exact H.loopless.irrefl _ (hj' ▸ this ▸ (H.mem_neighborFinset _ _).mp huN)
        have hj1 := hno_chord j (Fin.last d) (by simpa [Fin.last] using hjd)
          ((hj' ▸ (H.mem_neighborFinset _ _).mp huN).symm)
        exact hu1 (hj' ▸ congrArg P.f (Fin.ext (by simp [Fin.last] at hj1 ⊢; omega)))
      have huNY : u.1 ∈ NY.filter (fun w => G.Adj (P.f (Fin.last d)).1 w) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨u.2, hu_notD0⟩,
          (P.f (Fin.last d)).1, Finset.mem_image_of_mem _ (Finset.mem_univ _), hadj_d⟩, hadj_d⟩
      exact Finset.mem_image.mpr ⟨⟨u.1, huNY⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
    have hc := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_attach]))
    have hdegd := hH_min (P.f (Fin.last d))
    rw [← H.card_neighborFinset_eq_degree] at hdegd
    by_cases hdin : P.f ⟨d - 1, by omega⟩ ∈ H.neighborFinset (P.f (Fin.last d))
    · have hce := Finset.card_erase_of_mem hdin; omega
    · rw [Finset.erase_eq_of_notMem hdin] at hc; omega
  have hN0_ge2' : 2 ≤ (NY.filter (fun w => G.Adj (P.f 0).1 w)).card := hN0_ge2
  have hNY_ge2 : 2 ≤ NY.card :=
    hN0_ge2'.trans (Finset.card_le_card (Finset.filter_subset _ _))
  let hfinish_extend := nc10_Y_cds_both_d_aux G Y hYconn Au Az
  by_cases hd3 : 3 ≤ d
  · -- Case `d ≥ 3`: `N_Y(P₀)\D₀` and `N_Y(P_d)\D₀` are disjoint ⇒ `NY.card ≥ 4` ⇒ `R₀.card ≤ Y.card - 4 - D₀.card`!
    have hdisj_0d : Disjoint (NY.filter (fun w => G.Adj (P.f 0).1 w))
        (NY.filter (fun w => G.Adj (P.f (Fin.last d)).1 w)) := by
      rw [Finset.disjoint_left]; intro w hw0 hwd
      have hwY : w ∈ Y := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hw0).1).1).1
      have h0w : H.Adj (P.f 0) ⟨w, hwY⟩ := (Finset.mem_filter.mp hw0).2
      have hdw : H.Adj (P.f (Fin.last d)) ⟨w, hwY⟩ := (Finset.mem_filter.mp hwd).2
      have hne0d : P.f 0 ≠ P.f (Fin.last d) := fun h => by
        have := congrArg Fin.val (P.inj h); simp [Fin.last] at this; omega
      have hne0w : P.f 0 ≠ ⟨w, hwY⟩ := fun h => H.loopless.irrefl _ (h ▸ h0w)
      have hnewd : (⟨w, hwY⟩ : (Y : Set V)) ≠ P.f (Fin.last d) := fun h => H.loopless.irrefl _ (h ▸ hdw)
      let P2 : PathVec H 2 := {
        f := ![P.f 0, ⟨w, hwY⟩, P.f (Fin.last d)]
        inj := fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [hne0d, hne0w, hnewd, hne0w.symm, hnewd.symm, hne0d.symm]
        adj := fun i => by fin_cases i; exact h0w; exact hdw.symm }
      have h0' : (P2.f 0).1 ∈ Au := hP0_Au
      have hl' : (P2.f (Fin.last 2)).1 ∈ Az := hPd_Az
      exact absurd (hd_min 2 ⟨P2, h0', hl'⟩) (by omega)
    have hNY_ge4 : 4 ≤ NY.card := by
      have hu := Finset.card_union_of_disjoint hdisj_0d
      have hsub : NY.filter (fun w => G.Adj (P.f 0).1 w) ∪
          NY.filter (fun w => G.Adj (P.f (Fin.last d)).1 w) ⊆ NY :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hle := Finset.card_le_card hsub; omega
    exact hfinish_extend D0 hD0_sub hD0_Au hD0_Az hD0_conn (by omega) R0 rfl (by omega)
  · dsimp only [NY] at hN0_ge2 hNd_ge2
    rcases (by omega : d = 1 ∨ d = 2) with hd1_eq | hd2_eq
    · let P1 : PathVec H 1 := {
        f := fun i => P.f ⟨i.1, by omega⟩
        inj := fun i j hij => Fin.ext (by have := congrArg Fin.val (P.inj hij); dsimp at this; exact this)
        adj := fun i => by have h := P.adj ⟨i.1, by omega⟩; convert h using 2 <;> ext <;> dsimp <;> omega }
      have hD0_1 : Finset.univ.image (fun i : Fin (1 + 1) => (P1.f i).1) = D0 := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, D0, P1]
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨⟨i.1, by omega⟩, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨⟨i.1, by omega⟩, rfl⟩
      have hP0_1 : (P1.f 0).1 = (P.f 0).1 := rfl
      have hPd_1 : (P1.f (Fin.last 1)).1 = (P.f (Fin.last d)).1 :=
        congrArg (fun x => x.1) (congrArg P.f (Fin.ext (by simp [Fin.last, hd1_eq])))
      have hPd_1' : (P1.f 1).1 = (P.f (Fin.last d)).1 := hPd_1
      exact nc10_Y_cds_both_d1 G Y hY8 hY10 hYconn hYint Au Az hYdeg4 P1
        (hP0_1 ▸ hP0_Au) (hPd_1 ▸ hPd_Az)
        (by convert hN0_ge2 using 2; ext w; simp [hD0_1, hP0_1])
        (by convert hNd_ge2 using 2; ext w; simp [hD0_1, hPd_1'])
    · let P2 : PathVec H 2 := {
        f := fun i => P.f ⟨i.1, by omega⟩
        inj := fun i j hij => Fin.ext (by have := congrArg Fin.val (P.inj hij); dsimp at this; exact this)
        adj := fun i => by have h := P.adj ⟨i.1, by omega⟩; convert h using 2 <;> ext <;> dsimp <;> omega }
      have hD0_2 : Finset.univ.image (fun i : Fin (2 + 1) => (P2.f i).1) = D0 := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, D0, P2]
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨⟨i.1, by omega⟩, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨⟨i.1, by omega⟩, rfl⟩
      have hP0_2 : (P2.f 0).1 = (P.f 0).1 := rfl
      have hPd_2 : (P2.f (Fin.last 2)).1 = (P.f (Fin.last d)).1 :=
        congrArg (fun x => x.1) (congrArg P.f (Fin.ext (by simp [Fin.last, hd2_eq])))
      have hPd_2' : (P2.f 2).1 = (P.f (Fin.last d)).1 := hPd_2
      exact nc10_Y_cds_both_d2 G Y hY8 hY10 hYconn hYint Au Az hYdeg4 P2
        (hP0_2 ▸ hP0_Au) (hPd_2 ▸ hPd_Az)
        (by convert hN0_ge2 using 2; ext w; simp [hD0_2, hP0_2])
        (by convert hNd_ge2 using 2; ext w; simp [hD0_2, hPd_2'])

private lemma nc10_X5_rich_cds3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (hX5 : X.card = 5)
    (hXint : ∀ v ∈ X, 3 ≤ (G.neighborFinset v ∩ X).card)
    (Au Az : Finset V) (hAuSub : Au ⊆ X) (hAzSub : Az ⊆ X) (hdisj : Disjoint Au Az)
    (hAuNe : Au.Nonempty) (hAzNe : Az.Nonempty)
    (hXdeg4 : ∀ v ∈ X, v ∉ Au → v ∉ Az → 4 ≤ (G.neighborFinset v ∩ X).card) :
    ∃ DX : Finset V, DX ⊆ X ∧ DX.card ≤ 3 ∧ IsConnectedSet G DX ∧
      (DX ∩ Au).Nonempty ∧ (DX ∩ Az).Nonempty ∧
      ∀ x ∈ X, x ∈ DX ∨ ∃ d ∈ DX, G.Adj d x := by
  classical
  let H := G.induce (X : Set V)
  have hcardX : Fintype.card (X : Set V) = 5 := (Fintype.card_coe X).trans hX5
  have hH_min : ∀ u : (X : Set V), 3 ≤ H.degree u := fun u => by
    rw [induce_deg_eq_inter_nc10]; exact hXint u.1 u.2
  haveI : Nonempty (X : Set V) := ⟨⟨hAuNe.choose, hAuSub hAuNe.choose_spec⟩⟩
  have hXconn : H.Connected := by
    refine SimpleGraph.Connected.mk fun a b => ?_
    by_cases hab : H.Adj a b
    · exact SimpleGraph.Adj.reachable hab
    · by_cases heq : a = b
      · subst heq; exact SimpleGraph.Reachable.refl _
      · have hsum : (H.neighborFinset a ∩ H.neighborFinset b).Nonempty := by
          apply Finset.card_pos.mp
          have hu := Finset.card_union_add_card_inter (H.neighborFinset a) (H.neighborFinset b)
          have hle : (H.neighborFinset a ∪ H.neighborFinset b).card ≤ 5 :=
            (Finset.card_le_card (Finset.subset_univ _)).trans (by rw [Finset.card_univ, hcardX])
          have ha := hH_min a; have hb := hH_min b
          rw [← H.card_neighborFinset_eq_degree] at ha hb; omega
        obtain ⟨c, hc⟩ := hsum
        exact (SimpleGraph.Adj.reachable ((H.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hc).1)).trans
          (SimpleGraph.Adj.reachable ((H.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hc).2).symm)
  let S_len : Finset ℕ := (Finset.range 6).filter (fun k =>
    ∃ P : PathVec H k, (P.f 0).1 ∈ Au ∧ (P.f (Fin.last k)).1 ∈ Az)
  have hS_ne : S_len.Nonempty := by
    obtain ⟨a, ha⟩ := hAuNe; obtain ⟨c, hc⟩ := hAzNe
    obtain ⟨w⟩ := hXconn ⟨a, hAuSub ha⟩ ⟨c, hAzSub hc⟩
    let p := w.toPath
    obtain ⟨P, hP0, hPl⟩ := pathVec_of_walk_isPath_nc10 H p.1 p.2
    have hk5 : p.1.length < 6 := by
      have hle := Fintype.card_le_of_injective P.f P.inj
      rw [Fintype.card_fin, hcardX] at hle; omega
    exact ⟨p.1.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk5, P,
      by rw [hP0]; exact ha, by rw [hPl]; exact hc⟩⟩
  let d := S_len.min' hS_ne
  have hd_mem : d ∈ S_len := Finset.min'_mem S_len hS_ne
  have hd_min : ∀ k, (∃ P : PathVec H k, (P.f 0).1 ∈ Au ∧ (P.f (Fin.last k)).1 ∈ Az) → d ≤ k := fun k hk => by
    by_cases hk5 : k < 6
    · exact Finset.min'_le S_len k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk5, hk⟩)
    · obtain ⟨P, _⟩ := hk; have hle := Fintype.card_le_of_injective P.f P.inj
      rw [Fintype.card_fin, hcardX] at hle; omega
  obtain ⟨P, hP0_Au, hPd_Az⟩ := (Finset.mem_filter.mp hd_mem).2
  have hd1 : 1 ≤ d := by
    by_contra h0; have hd0 : d = 0 := by omega
    have hfl : Fin.last d = 0 := Fin.ext (by simp [Fin.last, hd0])
    rw [hfl] at hPd_Az; exact Finset.disjoint_left.mp hdisj hP0_Au hPd_Az
  have hno_chord : ∀ i j : Fin (d + 1), i.1 < j.1 → H.Adj (P.f i) (P.f j) → j.1 = i.1 + 1 := by
    intro i j hij hadj; by_contra hne
    have hgap : i.1 + 2 ≤ j.1 := by omega
    let k' := d - (j.1 - i.1 - 1)
    let P' : PathVec H k' := {
      f := fun t => if t.1 ≤ i.1 then P.f ⟨t.1, by omega⟩ else P.f ⟨t.1 + (j.1 - i.1 - 1), by omega⟩
      inj := fun t1 t2 h12 => by
        dsimp only at h12
        by_cases h1 : t1.1 ≤ i.1 <;> by_cases h2 : t2.1 ≤ i.1
        · simp only [if_pos h1, if_pos h2] at h12; have := congrArg Fin.val (P.inj h12); dsimp at this; ext; omega
        · simp only [if_pos h1, if_neg h2] at h12; have := congrArg Fin.val (P.inj h12); dsimp at this; omega
        · simp only [if_neg h1, if_pos h2] at h12; have := congrArg Fin.val (P.inj h12); dsimp at this; omega
        · simp only [if_neg h1, if_neg h2] at h12; have := congrArg Fin.val (P.inj h12); dsimp at this; ext; omega
      adj := fun t => by
        dsimp only [Fin.coe_castSucc, Fin.val_succ]
        by_cases h1 : t.1 + 1 ≤ i.1
        · rw [if_pos (by omega : t.1 ≤ i.1), if_pos h1]
          have hstep := P.adj ⟨t.1, by omega⟩; convert hstep using 2 <;> ext <;> dsimp <;> omega
        · by_cases h2 : t.1 = i.1
          · rw [if_pos (by omega : t.1 ≤ i.1), if_neg h1]
            have ha : (⟨t.1, by omega⟩ : Fin (d + 1)) = i := Fin.ext h2
            have hb : (⟨(t.1 + 1) + (j.1 - i.1 - 1), by omega⟩ : Fin (d + 1)) = j := Fin.ext (by dsimp; omega)
            rw [ha, hb]; exact hadj
          · rw [if_neg (by omega : ¬ t.1 ≤ i.1), if_neg (by omega : ¬ t.1 + 1 ≤ i.1)]
            have hstep := P.adj ⟨t.1 + (j.1 - i.1 - 1), by omega⟩; convert hstep using 2 <;> ext <;> dsimp <;> omega }
    have h0' : (P'.f 0).1 ∈ Au := by
      have h0le : (0 : Fin (k' + 1)).1 ≤ i.1 := Nat.zero_le _
      change (if (0 : Fin (k' + 1)).1 ≤ i.1 then P.f ⟨0, by omega⟩ else P.f ⟨0 + (j.1 - i.1 - 1), by omega⟩).1 ∈ Au
      rw [if_pos h0le]; exact hP0_Au
    have hl' : (P'.f (Fin.last k')).1 ∈ Az := by
      have hnle : ¬ (Fin.last k').1 ≤ i.1 := by simp [Fin.last]; omega
      change (if (Fin.last k').1 ≤ i.1 then P.f ⟨(Fin.last k').1, by omega⟩ else P.f ⟨(Fin.last k').1 + (j.1 - i.1 - 1), by omega⟩).1 ∈ Az
      rw [if_neg hnle]
      have hidx : (⟨(Fin.last k').1 + (j.1 - i.1 - 1), by omega⟩ : Fin (d + 1)) = Fin.last d :=
        Fin.ext (by simp [Fin.last]; omega)
      rw [hidx]; exact hPd_Az
    exact absurd (hd_min k' ⟨P', h0', hl'⟩) (by omega)
  have hd_le2 : d ≤ 2 := by
    by_contra hd3
    have h1_notAu : (P.f ⟨1, by omega⟩).1 ∉ Au := fun h => by
      let k' := d - 1
      let P' : PathVec H k' := {
        f := fun t => P.f ⟨t.1 + 1, by omega⟩
        inj := fun t1 t2 h12 => by have := congrArg Fin.val (P.inj h12); dsimp at this; ext; omega
        adj := fun t => by have hstep := P.adj ⟨t.1 + 1, by omega⟩; convert hstep using 2 <;> ext <;> dsimp <;> omega }
      have h0' : (P'.f 0).1 ∈ Au := h
      have hl' : (P'.f (Fin.last k')).1 ∈ Az := by
        have hidx : (⟨(Fin.last k').1 + 1, by omega⟩ : Fin (d + 1)) = Fin.last d := Fin.ext (by simp [Fin.last]; omega)
        change (P.f ⟨(Fin.last k').1 + 1, by omega⟩).1 ∈ Az; rw [hidx]; exact hPd_Az
      exact absurd (hd_min k' ⟨P', h0', hl'⟩) (by omega)
    have h1_notAz : (P.f ⟨1, by omega⟩).1 ∉ Az := fun h => by
      let P' : PathVec H 1 := {
        f := fun t => P.f ⟨t.1, by omega⟩
        inj := fun t1 t2 h12 => by have := congrArg Fin.val (P.inj h12); dsimp at this; ext; omega
        adj := fun t => P.adj ⟨t.1, by omega⟩ }
      exact absurd (hd_min 1 ⟨P', hP0_Au, h⟩) (by omega)
    have hdeg4 : 4 ≤ H.degree (P.f ⟨1, by omega⟩) :=
      (induce_deg_eq_inter_nc10 G X _).symm ▸ hXdeg4 _ (P.f ⟨1, by omega⟩).2 h1_notAu h1_notAz
    have hfull : ∀ w : (X : Set V), w ≠ P.f ⟨1, by omega⟩ → H.Adj (P.f ⟨1, by omega⟩) w := by
      intro w hw
      by_contra hnot
      have hsub : H.neighborFinset (P.f ⟨1, by omega⟩) ⊆ (Finset.univ.erase (P.f ⟨1, by omega⟩)).erase w := fun u hu =>
        Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ (H.mem_neighborFinset _ _).mp hu),
          Finset.mem_erase.mpr ⟨fun h => H.loopless.irrefl _ (h ▸ (H.mem_neighborFinset _ _).mp hu), Finset.mem_univ _⟩⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardX,
          H.card_neighborFinset_eq_degree] at hc
      omega
    have hne : P.f (Fin.last d) ≠ P.f ⟨1, by omega⟩ := fun h => by
      have := congrArg Fin.val (P.inj h); simp [Fin.last] at this; omega
    have hj := hno_chord ⟨1, by omega⟩ (Fin.last d) (by simp [Fin.last]; omega) (hfull _ hne)
    simp [Fin.last] at hj; omega
  let D0 : Finset V := Finset.univ.image (fun i : Fin (d + 1) => (P.f i).1)
  have hD0_sub : D0 ⊆ X := fun y hy => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact (P.f i).2
  have hD0_card : D0.card = d + 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => P.inj (Subtype.ext h)), Finset.card_univ, Fintype.card_fin]
  refine ⟨D0, hD0_sub, by omega, isConnectedSet_of_pathVec_nc10 G X P,
    ⟨(P.f 0).1, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ 0), hP0_Au⟩⟩,
    ⟨(P.f (Fin.last d)).1, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hPd_Az⟩⟩,
    fun x hx => ?_⟩
  by_cases hxD : x ∈ D0
  · exact Or.inl hxD
  · rcases (by omega : d = 1 ∨ d = 2) with hd1_eq | hd2_eq
    · by_contra hno; push Not at hno
      have hsub : G.neighborFinset x ∩ X ⊆ (X \ D0).erase x := fun u hu => by
        have huX := (Finset.mem_inter.mp hu).2
        have hxu : G.Adj x u := (G.mem_neighborFinset x u).mp (Finset.mem_inter.mp hu).1
        refine Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl _ (h ▸ hxu),
          Finset.mem_sdiff.mpr ⟨huX, fun huD => hno.2 u huD hxu.symm⟩⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hx, hxD⟩),
          Finset.card_sdiff_of_subset hD0_sub, hX5, hD0_card, hd1_eq] at hc
      have := hXint x hx; omega
    · have h1_notAu : (P.f ⟨1, by omega⟩).1 ∉ Au := fun h => by
        let k' := d - 1
        let P' : PathVec H k' := {
          f := fun t => P.f ⟨t.1 + 1, by omega⟩
          inj := fun t1 t2 h12 => by have := congrArg Fin.val (P.inj h12); dsimp at this; ext; omega
          adj := fun t => by have hstep := P.adj ⟨t.1 + 1, by omega⟩; convert hstep using 2 <;> ext <;> dsimp <;> omega }
        have hl' : (P'.f (Fin.last k')).1 ∈ Az := by
          have hidx : (⟨(Fin.last k').1 + 1, by omega⟩ : Fin (d + 1)) = Fin.last d := Fin.ext (by simp [Fin.last]; omega)
          change (P.f ⟨(Fin.last k').1 + 1, by omega⟩).1 ∈ Az; rw [hidx]; exact hPd_Az
        exact absurd (hd_min k' ⟨P', h, hl'⟩) (by omega)
      have h1_notAz : (P.f ⟨1, by omega⟩).1 ∉ Az := fun h => by
        let P' : PathVec H 1 := {
          f := fun t => P.f ⟨t.1, by omega⟩
          inj := fun t1 t2 h12 => by have := congrArg Fin.val (P.inj h12); dsimp at this; ext; omega
          adj := fun t => P.adj ⟨t.1, by omega⟩ }
        exact absurd (hd_min 1 ⟨P', hP0_Au, h⟩) (by omega)
      have hdeg4 : 4 ≤ H.degree (P.f ⟨1, by omega⟩) :=
        (induce_deg_eq_inter_nc10 G X _).symm ▸ hXdeg4 _ (P.f ⟨1, by omega⟩).2 h1_notAu h1_notAz
      have hne : (⟨x, hx⟩ : (X : Set V)) ≠ P.f ⟨1, by omega⟩ := fun h => by
        have hx1 : x = (P.f ⟨1, by omega⟩).1 := congrArg Subtype.val h
        exact hxD (hx1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hfull : H.Adj (P.f ⟨1, by omega⟩) ⟨x, hx⟩ := by
        by_contra hnot
        have hsub : H.neighborFinset (P.f ⟨1, by omega⟩) ⊆
            (Finset.univ.erase (P.f ⟨1, by omega⟩)).erase ⟨x, hx⟩ := fun u hu =>
          Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ (H.mem_neighborFinset _ _).mp hu),
            Finset.mem_erase.mpr ⟨fun h => H.loopless.irrefl _ (h ▸ (H.mem_neighborFinset _ _).mp hu), Finset.mem_univ _⟩⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardX,
            H.card_neighborFinset_eq_degree] at hc
        omega
      exact Or.inr ⟨(P.f ⟨1, by omega⟩).1, Finset.mem_image_of_mem _ (Finset.mem_univ _), hfull⟩

private lemma exists_edge_leaving_induce_nc10 (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (hYconn : (G.induce (Y : Set V)).Connected)
    (L : Finset V) {a b : V} (ha : a ∈ L) (haY : a ∈ Y) (hb : b ∉ L) (hbY : b ∈ Y) :
    ∃ x ∈ L, ∃ w ∈ Y, w ∉ L ∧ G.Adj x w := by
  obtain ⟨Wwalk⟩ := hYconn ⟨a, haY⟩ ⟨b, hbY⟩
  have aux : ∀ {u1 v1 : (Y : Set V)} (Wk : (G.induce (Y : Set V)).Walk u1 v1), u1.1 ∈ L → v1.1 ∉ L →
      ∃ x ∈ L, ∃ w ∈ Y, w ∉ L ∧ G.Adj x w := by
    intro u1 v1 Wk; induction Wk with
    | nil => intro hu hv; exact absurd hu hv
    | @cons a1 b1 c1 hadj _ ih =>
      intro ha1 hc1
      by_cases hb1 : b1.1 ∈ L
      · exact ih hb1 hc1
      · exact ⟨a1.1, ha1, b1.1, b1.2, hb1, hadj⟩
  exact aux Wwalk ha hb

private lemma nc10_Y_single_anchor_deg4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (hY8 : 8 ≤ Y.card) (hY10 : Y.card ≤ 10)
    (hYconn : (G.induce (Y : Set V)).Connected)
    (hYint : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card)
    (A : Finset V) (hASub : A ⊆ Y) (a0 : V) (ha0A : a0 ∈ A)
    (hdeg4 : 4 ≤ (G.neighborFinset a0 ∩ Y).card) :
    ∃ DY : Finset V, DY ⊆ Y ∧ DY.card ≤ Y.card - 5 ∧ IsConnectedSet G DY ∧
      (DY ∩ A).Nonempty ∧ ∀ y ∈ Y, y ∈ DY ∨ ∃ d ∈ DY, G.Adj d y := by
  classical
  have ha0Y : a0 ∈ Y := hASub ha0A
  let D0 : Finset V := {a0}
  let NY : Finset V := (G.neighborFinset a0 ∩ Y)
  let R0 : Finset V := Y.filter (fun y => y ∉ D0 ∧ ∀ x ∈ D0, ¬ G.Adj x y)
  have hD0_sub : D0 ⊆ Y := Finset.singleton_subset_iff.mpr ha0Y
  have hD0_conn : IsConnectedSet G D0 := isConnectedSet_singleton_nc10 G a0
  have hD0_A : (D0 ∩ A).Nonempty := ⟨a0, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, ha0A⟩⟩
  have hNY_eq : NY = (Y \ D0).filter (fun w => ∃ x ∈ D0, G.Adj x w) := by
    ext w; simp only [NY, D0, Finset.mem_inter, G.mem_neighborFinset, Finset.mem_filter,
      Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨fun ⟨hadj, hwY⟩ => ⟨⟨hwY, fun h => G.loopless.irrefl a0 (h ▸ hadj)⟩, a0, rfl, hadj⟩,
      fun ⟨⟨hwY, _⟩, _, rfl, hadj⟩ => ⟨hadj, hwY⟩⟩
  have hpart_D0 : 1 + NY.card + R0.card = Y.card := by
    have hdisj1 : Disjoint D0 NY := Finset.disjoint_left.mpr fun x hx h =>
      G.loopless.irrefl a0 ((Finset.mem_singleton.mp hx) ▸ (G.mem_neighborFinset a0 x).mp (Finset.mem_inter.mp h).1)
    have hdisj2 : Disjoint (D0 ∪ NY) R0 := Finset.disjoint_left.mpr fun x hx h => by
      have hR := (Finset.mem_filter.mp h).2
      rcases Finset.mem_union.mp hx with hD | hN
      · exact hR.1 hD
      · exact hR.2 a0 (Finset.mem_singleton_self _) ((G.mem_neighborFinset a0 x).mp (Finset.mem_inter.mp hN).1)
    have hunion : D0 ∪ NY ∪ R0 = Y := by
      ext y; constructor
      · intro h
        rcases Finset.mem_union.mp h with h1 | hR
        · rcases Finset.mem_union.mp h1 with hD | hN
          · exact hD0_sub hD
          · exact (Finset.mem_inter.mp hN).2
        · exact (Finset.mem_filter.mp hR).1
      · intro hy
        by_cases hya : y = a0
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr hya))
        · by_cases hadj : G.Adj a0 y
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a0 y).mpr hadj, hy⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, fun h => hya (Finset.mem_singleton.mp h),
              fun _ hx => (Finset.mem_singleton.mp hx) ▸ hadj⟩)
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
        Finset.card_singleton] at hc
    exact hc
  have hfinish : ∀ (D : Finset V), D ⊆ Y → (D ∩ A).Nonempty → IsConnectedSet G D → D.card ≤ Y.card - 5 →
      (R : Finset V) → R = Y.filter (fun y => y ∉ D ∧ ∀ x ∈ D, ¬ G.Adj x y) → R.card ≤ Y.card - 5 - D.card →
      ∃ DY : Finset V, DY ⊆ Y ∧ DY.card ≤ Y.card - 5 ∧ IsConnectedSet G DY ∧
        (DY ∩ A).Nonempty ∧ ∀ y ∈ Y, y ∈ DY ∨ ∃ d ∈ DY, G.Adj d y := fun D hDY hDA hDc hDle R hReq hRle => by
    obtain ⟨a, ha⟩ := hDA
    obtain ⟨DY, hDYY, hDDY, hDYc, hDYconn, hDYdom⟩ :=
      extend_cds_budget_nc10 G Y hYconn (Y.card - 5 - D.card) D hDY ⟨a, (Finset.mem_inter.mp ha).1⟩ hDc (hReq ▸ hRle)
    exact ⟨DY, hDYY, by omega, hDYconn,
      ⟨a, Finset.mem_inter.mpr ⟨hDDY (Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp ha).2⟩⟩, hDYdom⟩
  have hNY_ge4 : 4 ≤ NY.card := hdeg4
  by_cases hNY5 : 5 ≤ NY.card
  · have hD0c : D0.card = 1 := Finset.card_singleton a0
    exact hfinish D0 hD0_sub hD0_A hD0_conn (by omega) R0 rfl (by omega)
  · have hNY_eq4 : NY.card = 4 := by omega
    have hR0_card : R0.card = Y.card - 5 := by omega
    by_cases h2hit : ∃ w ∈ NY, 2 ≤ (R0.filter (fun r => G.Adj w r)).card
    · obtain ⟨w, hwNY, hw2⟩ := h2hit
      have hwY : w ∈ Y := (Finset.mem_inter.mp hwNY).2
      have haw : G.Adj a0 w := (G.mem_neighborFinset a0 w).mp (Finset.mem_inter.mp hwNY).1
      have hw_notD0 : w ∉ D0 := fun h => G.loopless.irrefl a0 ((Finset.mem_singleton.mp h) ▸ haw)
      let D1 := insert w D0
      have hD1_card : D1.card = 2 := by dsimp [D1, D0]; rw [Finset.card_insert_of_notMem hw_notD0, Finset.card_singleton]
      have hD1_conn : IsConnectedSet G D1 := isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_singleton_self _) haw.symm
      let R1 := Y.filter (fun y => y ∉ D1 ∧ ∀ d ∈ D1, ¬ G.Adj d y)
      have hR1_sub : R1 ⊆ R0 \ R0.filter (fun r => G.Adj w r) := fun r hr => by
        obtain ⟨hrY, hrD1, hrno⟩ := Finset.mem_filter.mp hr
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hrY,
          fun h => hrD1 (Finset.mem_insert_of_mem h), fun d hd => hrno d (Finset.mem_insert_of_mem hd)⟩,
          fun hm => hrno w (Finset.mem_insert_self _ _) (Finset.mem_filter.mp hm).2⟩
      have hR1_le : R1.card ≤ Y.card - 7 := by
        have h1 := Finset.card_le_card hR1_sub
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hR0_card] at h1; omega
      exact hfinish D1 (Finset.insert_subset hwY hD0_sub)
        ⟨a0, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ha0A⟩⟩
        hD1_conn (by omega) R1 rfl (by omega)
    · push Not at h2hit
      have hw_le1 : ∀ w ∈ NY, (R0.filter (fun r => G.Adj w r)).card ≤ 1 := fun w hw => by have := h2hit w hw; omega
      have hsum_le4 : ∑ w ∈ NY, (R0.filter (fun r => G.Adj w r)).card ≤ 4 := by
        calc ∑ w ∈ NY, (R0.filter (fun r => G.Adj w r)).card
            ≤ ∑ _w ∈ NY, 1 := Finset.sum_le_sum fun w hw => hw_le1 w hw
          _ = NY.card := by simp
          _ = 4 := hNY_eq4
      have hsum_eq : ∑ w ∈ NY, (R0.filter (fun r => G.Adj w r)).card =
          ∑ r ∈ R0, (NY.filter (fun w => G.Adj w r)).card := by
        simp only [Finset.card_filter]; rw [Finset.sum_comm]
      by_cases hY8e : Y.card = 8
      · have hR3 : R0.card = 3 := by omega
        have hr_ge1 : ∀ r ∈ R0, 1 ≤ (NY.filter (fun w => G.Adj w r)).card := fun r hr => by
          obtain ⟨hsub, hdisj_rn, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r hr
          have hc := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj_rn, Finset.card_erase_of_mem hr, hR3] at hc
          have := hYint r (Finset.mem_filter.mp hr).1; omega
        have hex_full : ∃ r ∈ R0, ∀ u ∈ R0.erase r, G.Adj r u := by
          by_contra hno; push Not at hno
          have hr_ge2 : ∀ r ∈ R0, 2 ≤ (NY.filter (fun w => G.Adj w r)).card := fun r hr => by
            obtain ⟨u, hu, hnu⟩ := hno r hr
            obtain ⟨hsub, hdisj_rn, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r hr
            have hsub' : G.neighborFinset r ∩ Y ⊆ (R0.erase r).erase u ∪ NY.filter (fun w => G.Adj w r) := fun v hv => by
              rcases Finset.mem_union.mp (hsub hv) with h | h
              · refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun huv => ?_, h⟩)
                exact hnu (huv ▸ (G.mem_neighborFinset r v).mp (Finset.mem_inter.mp hv).1)
              · exact Finset.mem_union_right _ h
            have hdisj' : Disjoint ((R0.erase r).erase u) (NY.filter (fun w => G.Adj w r)) :=
              Finset.disjoint_left.mpr fun x hx hy => Finset.disjoint_left.mp hdisj_rn (Finset.mem_erase.mp hx).2 hy
            have hc := Finset.card_le_card hsub'
            rw [Finset.card_union_of_disjoint hdisj', Finset.card_erase_of_mem hu, Finset.card_erase_of_mem hr, hR3] at hc
            have := hYint r (Finset.mem_filter.mp hr).1; omega
          have hsum_ge6 : 6 ≤ ∑ r ∈ R0, (NY.filter (fun w => G.Adj w r)).card := by
            calc 6 = ∑ _r ∈ R0, 2 := by rw [Finset.sum_const, hR3, smul_eq_mul]
              _ ≤ ∑ r ∈ R0, (NY.filter (fun w => G.Adj w r)).card := Finset.sum_le_sum fun r hr => hr_ge2 r hr
          omega
        obtain ⟨r1, hr1R0, hr1_all⟩ := hex_full
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by have := hr_ge1 r1 hr1R0; omega : 0 < (NY.filter (fun w => G.Adj w r1)).card)
        have hwNY := (Finset.mem_filter.mp hw).1
        have hwr1 := (Finset.mem_filter.mp hw).2
        have hwY := (Finset.mem_inter.mp hwNY).2
        have hr1Y := (Finset.mem_filter.mp hr1R0).1
        have haw := (G.mem_neighborFinset a0 w).mp (Finset.mem_inter.mp hwNY).1
        let D2 := insert r1 (insert w D0)
        have hD2_conn : IsConnectedSet G D2 :=
          isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_singleton_self _) haw.symm)
            (Finset.mem_insert_self _ _) hwr1.symm
        have hD2_card : D2.card ≤ 3 := by
          dsimp only [D2, D0]
          have h1 := Finset.card_insert_le r1 (insert w {a0})
          have h2 := Finset.card_insert_le w {a0}
          rw [Finset.card_singleton] at h2; omega
        refine ⟨D2, Finset.insert_subset hr1Y (Finset.insert_subset hwY hD0_sub), by omega, hD2_conn,
          ⟨a0, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), ha0A⟩⟩,
          fun y hy => ?_⟩
        by_cases hyD0 : y = a0
        · exact Or.inl (hyD0 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        · by_cases hyNY : y ∈ NY
          · exact Or.inr ⟨a0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
              (G.mem_neighborFinset a0 y).mp (Finset.mem_inter.mp hyNY).1⟩
          · have hyR0 : y ∈ R0 := Finset.mem_filter.mpr ⟨hy, fun h => hyD0 (Finset.mem_singleton.mp h),
              fun _ hx hadj => hyNY (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a0 y).mpr ((Finset.mem_singleton.mp hx) ▸ hadj), hy⟩)⟩
            by_cases hyr1 : y = r1
            · exact Or.inl (hyr1 ▸ Finset.mem_insert_self _ _)
            · exact Or.inr ⟨r1, Finset.mem_insert_self _ _, hr1_all y (Finset.mem_erase.mpr ⟨hyr1, hyR0⟩)⟩
      · by_cases hY9e : Y.card = 9
        · have hR4 : R0.card = 4 := by omega
          by_cases hzero : ∃ r ∈ R0, (NY.filter (fun w => G.Adj w r)).card = 0
          · obtain ⟨r1, hr1R0, hr1z⟩ := hzero
            have hr1Y := (Finset.mem_filter.mp hr1R0).1
            obtain ⟨hsub1, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r1 hr1R0
            have hN_sub : G.neighborFinset r1 ∩ Y ⊆ R0.erase r1 := fun u hu => by
              rcases Finset.mem_union.mp (hsub1 hu) with h | h
              · exact h
              · rw [Finset.card_eq_zero.mp hr1z] at h; exact absurd h (Finset.notMem_empty _)
            have hN_eq : G.neighborFinset r1 ∩ Y = R0.erase r1 :=
              Finset.eq_of_subset_of_card_le hN_sub (by rw [Finset.card_erase_of_mem hr1R0, hR4]; exact hYint r1 hr1Y)
            have hr1_all : ∀ r ∈ R0.erase r1, G.Adj r1 r := fun r hr =>
              (G.mem_neighborFinset r1 r).mp (Finset.mem_inter.mp (hN_eq ▸ hr)).1
            have hR0_sub : R0 ⊆ Y := Finset.filter_subset _ _
            obtain ⟨r', hr'R0, w, hwY, hw_notR0, hr'w⟩ :=
              exists_edge_leaving_induce_nc10 G Y hYconn R0 hr1R0 hr1Y
                (show a0 ∉ R0 from fun h => (Finset.mem_filter.mp h).2.1 (Finset.mem_singleton_self _)) ha0Y
            have hne_r'1 : r' ≠ r1 := fun h => by
              have : w ∈ NY := by
                by_cases hwa0 : w = a0
                · exfalso; exact (Finset.mem_filter.mp hr'R0).2.2 a0 (Finset.mem_singleton_self _) (hwa0 ▸ hr'w).symm
                · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a0 w).mpr (by
                    by_contra hno; exact hw_notR0 (Finset.mem_filter.mpr ⟨hwY, fun h1 => hwa0 (Finset.mem_singleton.mp h1),
                      fun _ hx => (Finset.mem_singleton.mp hx) ▸ hno⟩)), hwY⟩
              have : w ∈ NY.filter (fun u => G.Adj u r1) := Finset.mem_filter.mpr ⟨this, (h ▸ hr'w).symm⟩
              rw [Finset.card_eq_zero.mp hr1z] at this; exact Finset.notMem_empty _ this
            have hwNY : w ∈ NY := by
              by_cases hwa0 : w = a0
              · exfalso; exact (Finset.mem_filter.mp hr'R0).2.2 a0 (Finset.mem_singleton_self _) (hwa0 ▸ hr'w).symm
              · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a0 w).mpr (by
                  by_contra hno; exact hw_notR0 (Finset.mem_filter.mpr ⟨hwY, fun h1 => hwa0 (Finset.mem_singleton.mp h1),
                    fun _ hx => (Finset.mem_singleton.mp hx) ▸ hno⟩)), hwY⟩
            have haw := (G.mem_neighborFinset a0 w).mp (Finset.mem_inter.mp hwNY).1
            have hr1r' := hr1_all r' (Finset.mem_erase.mpr ⟨hne_r'1, hr'R0⟩)
            let D3 := insert r1 (insert r' (insert w D0))
            have hD3_conn : IsConnectedSet G D3 :=
              isConnectedSet_insert_of_adj G
                (isConnectedSet_insert_of_adj G
                  (isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_singleton_self _) haw.symm)
                  (Finset.mem_insert_self _ _) hr'w)
                (Finset.mem_insert_self _ _) hr1r'
            have hD3_card : D3.card ≤ 4 := by
              dsimp only [D3, D0]
              have h1 := Finset.card_insert_le r1 (insert r' (insert w {a0}))
              have h2 := Finset.card_insert_le r' (insert w {a0})
              have h3 := Finset.card_insert_le w {a0}; rw [Finset.card_singleton] at h3; omega
            refine ⟨D3, Finset.insert_subset hr1Y (Finset.insert_subset (Finset.mem_filter.mp hr'R0).1
              (Finset.insert_subset hwY hD0_sub)), by omega, hD3_conn,
              ⟨a0, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))), ha0A⟩⟩, fun y hy => ?_⟩
            by_cases hyD0 : y = a0
            · exact Or.inl (hyD0 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
            · by_cases hyNY : y ∈ NY
              · exact Or.inr ⟨a0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
                  (G.mem_neighborFinset a0 y).mp (Finset.mem_inter.mp hyNY).1⟩
              · have hyR0 : y ∈ R0 := Finset.mem_filter.mpr ⟨hy, fun h => hyD0 (Finset.mem_singleton.mp h),
                  fun _ hx hadj => hyNY (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a0 y).mpr ((Finset.mem_singleton.mp hx) ▸ hadj), hy⟩)⟩
                by_cases hy1 : y = r1
                · exact Or.inl (hy1 ▸ Finset.mem_insert_self _ _)
                · exact Or.inr ⟨r1, Finset.mem_insert_self _ _, hr1_all y (Finset.mem_erase.mpr ⟨hy1, hyR0⟩)⟩
          · push Not at hzero
            have hr_ge1 : ∀ r ∈ R0, 1 ≤ (NY.filter (fun w => G.Adj w r)).card := fun r hr => Nat.pos_of_ne_zero (hzero r hr)
            have hr_eq1 : ∀ r ∈ R0, (NY.filter (fun w => G.Adj w r)).card = 1 := fun r hr => by
              by_contra hne
              have h2 : 2 ≤ (NY.filter (fun w => G.Adj w r)).card := by have := hr_ge1 r hr; omega
              have hsum_ge5 : 5 ≤ ∑ x ∈ R0, (NY.filter (fun w => G.Adj w x)).card := by
                have h1 : ∑ x ∈ R0.erase r, 1 ≤ ∑ x ∈ R0.erase r, (NY.filter (fun w => G.Adj w x)).card :=
                  Finset.sum_le_sum fun x hx => hr_ge1 x (Finset.mem_erase.mp hx).2
                rw [Finset.sum_const, Finset.card_erase_of_mem hr, hR4, smul_eq_mul, mul_one] at h1
                rw [← Finset.add_sum_erase R0 _ hr]; omega
              omega
            have hr_R0_ge2 : ∀ r ∈ R0, 2 ≤ (G.neighborFinset r ∩ R0.erase r).card := fun r hr => by
              obtain ⟨hsub, hdisj_rn, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r hr
              have hsub' : G.neighborFinset r ∩ Y ⊆ (G.neighborFinset r ∩ R0.erase r) ∪ NY.filter (fun w => G.Adj w r) := fun u hu => by
                rcases Finset.mem_union.mp (hsub hu) with h | h
                · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1, h⟩)
                · exact Finset.mem_union_right _ h
              have hc := (Finset.card_le_card hsub').trans (Finset.card_union_le _ _)
              rw [hr_eq1 r hr] at hc; have := hYint r (Finset.mem_filter.mp hr).1; omega
            obtain ⟨r1, hr1R0⟩ := Finset.card_pos.mp (by omega : 0 < R0.card)
            obtain ⟨w1, hw1⟩ := Finset.card_pos.mp (by rw [hr_eq1 r1 hr1R0]; omega : 0 < (NY.filter (fun w => G.Adj w r1)).card)
            have hw1NY := (Finset.mem_filter.mp hw1).1
            have hw1r1 := (Finset.mem_filter.mp hw1).2
            have hw1Y := (Finset.mem_inter.mp hw1NY).2
            have hr1Y := (Finset.mem_filter.mp hr1R0).1
            have haw1 := (G.mem_neighborFinset a0 w1).mp (Finset.mem_inter.mp hw1NY).1
            by_cases hall1 : ∀ r ∈ R0.erase r1, G.Adj r1 r
            · let D2 := insert r1 (insert w1 D0)
              have hD2_conn : IsConnectedSet G D2 :=
                isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_singleton_self _) haw1.symm)
                  (Finset.mem_insert_self _ _) hw1r1.symm
              have hD2_card : D2.card ≤ 4 := by
                dsimp only [D2, D0]
                have h1 := Finset.card_insert_le r1 (insert w1 {a0})
                have h2 := Finset.card_insert_le w1 {a0}; rw [Finset.card_singleton] at h2; omega
              refine ⟨D2, Finset.insert_subset hr1Y (Finset.insert_subset hw1Y hD0_sub), by omega, hD2_conn,
                ⟨a0, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), ha0A⟩⟩,
                fun y hy => ?_⟩
              by_cases hyD0 : y = a0
              · exact Or.inl (hyD0 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
              · by_cases hyNY : y ∈ NY
                · exact Or.inr ⟨a0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
                    (G.mem_neighborFinset a0 y).mp (Finset.mem_inter.mp hyNY).1⟩
                · have hyR0 : y ∈ R0 := Finset.mem_filter.mpr ⟨hy, fun h => hyD0 (Finset.mem_singleton.mp h),
                    fun _ hx hadj => hyNY (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a0 y).mpr ((Finset.mem_singleton.mp hx) ▸ hadj), hy⟩)⟩
                  by_cases hy1 : y = r1
                  · exact Or.inl (hy1 ▸ Finset.mem_insert_self _ _)
                  · exact Or.inr ⟨r1, Finset.mem_insert_self _ _, hall1 y (Finset.mem_erase.mpr ⟨hy1, hyR0⟩)⟩
            · push Not at hall1
              obtain ⟨r4, hr4e, hr14⟩ := hall1
              have hr4R0 := (Finset.mem_erase.mp hr4e).2
              have hr4_ne1 := (Finset.mem_erase.mp hr4e).1
              have hpair_sub : (G.neighborFinset r1 ∩ R0.erase r1) ⊆ (R0.erase r1).erase r4 := fun u hu =>
                Finset.mem_erase.mpr ⟨fun h => hr14 (h ▸ (G.mem_neighborFinset r1 u).mp (Finset.mem_inter.mp hu).1),
                  (Finset.mem_inter.mp hu).2⟩
              have h4_sub : (G.neighborFinset r4 ∩ R0.erase r4) ⊆ (R0.erase r1).erase r4 := fun u hu =>
                Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_inter.mp hu).2).1,
                  Finset.mem_erase.mpr ⟨fun h => hr14 (h ▸ (G.mem_neighborFinset r4 u).mp (Finset.mem_inter.mp hu).1).symm,
                    (Finset.mem_erase.mp (Finset.mem_inter.mp hu).2).2⟩⟩
              have hcard2 : ((R0.erase r1).erase r4).card = 2 := by
                rw [Finset.card_erase_of_mem hr4e, Finset.card_erase_of_mem hr1R0, hR4]
              have h1eq : G.neighborFinset r1 ∩ R0.erase r1 = (R0.erase r1).erase r4 :=
                Finset.eq_of_subset_of_card_le hpair_sub (by rw [hcard2]; exact hr_R0_ge2 r1 hr1R0)
              have h4eq : G.neighborFinset r4 ∩ R0.erase r4 = (R0.erase r1).erase r4 :=
                Finset.eq_of_subset_of_card_le h4_sub (by rw [hcard2]; exact hr_R0_ge2 r4 hr4R0)
              obtain ⟨r2, hr2m⟩ := Finset.card_pos.mp (by rw [hcard2]; omega : 0 < ((R0.erase r1).erase r4).card)
              have hr2R0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr2m).2).2
              have hr2Y := (Finset.mem_filter.mp hr2R0).1
              have hr12 : G.Adj r1 r2 := (G.mem_neighborFinset r1 r2).mp (Finset.mem_inter.mp (h1eq ▸ hr2m)).1
              have hr42 : G.Adj r4 r2 := (G.mem_neighborFinset r4 r2).mp (Finset.mem_inter.mp (h4eq ▸ hr2m)).1
              let D3 := insert r2 (insert r1 (insert w1 D0))
              have hD3_conn : IsConnectedSet G D3 :=
                isConnectedSet_insert_of_adj G
                  (isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_singleton_self _) haw1.symm)
                    (Finset.mem_insert_self _ _) hw1r1.symm)
                  (Finset.mem_insert_self _ _) hr12.symm
              have hD3_card : D3.card ≤ 4 := by
                dsimp only [D3, D0]
                have h1 := Finset.card_insert_le r2 (insert r1 (insert w1 {a0}))
                have h2 := Finset.card_insert_le r1 (insert w1 {a0})
                have h3 := Finset.card_insert_le w1 {a0}; rw [Finset.card_singleton] at h3; omega
              refine ⟨D3, Finset.insert_subset hr2Y (Finset.insert_subset hr1Y (Finset.insert_subset hw1Y hD0_sub)),
                by omega, hD3_conn,
                ⟨a0, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))), ha0A⟩⟩, fun y hy => ?_⟩
              by_cases hyD0 : y = a0
              · exact Or.inl (hyD0 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
              · by_cases hyNY : y ∈ NY
                · exact Or.inr ⟨a0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
                    (G.mem_neighborFinset a0 y).mp (Finset.mem_inter.mp hyNY).1⟩
                · have hyR0 : y ∈ R0 := Finset.mem_filter.mpr ⟨hy, fun h => hyD0 (Finset.mem_singleton.mp h),
                    fun _ hx hadj => hyNY (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a0 y).mpr ((Finset.mem_singleton.mp hx) ▸ hadj), hy⟩)⟩
                  by_cases hy1 : y = r1
                  · exact Or.inl (hy1 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                  · by_cases hy4 : y = r4
                    · exact Or.inr ⟨r2, Finset.mem_insert_self _ _, hy4 ▸ hr42.symm⟩
                    · exact Or.inr ⟨r1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
                        (G.mem_neighborFinset r1 y).mp (Finset.mem_inter.mp (h1eq ▸ Finset.mem_erase.mpr ⟨hy4, Finset.mem_erase.mpr ⟨hy1, hyR0⟩⟩)).1⟩
        · have hY10e : Y.card = 10 := by omega
          have hR5 : R0.card = 5 := by omega
          obtain ⟨r1, hr1R0, hr1z⟩ := nc10_zero_NY_of_sum G NY R0 (by omega) hw_le1
          have hr1Y := (Finset.mem_filter.mp hr1R0).1
          obtain ⟨r', hr'R0, w, hwY, hw_notR0, hr'w⟩ :=
            exists_edge_leaving_induce_nc10 G Y hYconn R0 hr1R0 hr1Y
              (show a0 ∉ R0 from fun h => (Finset.mem_filter.mp h).2.1 (Finset.mem_singleton_self _)) ha0Y
          have hwNY : w ∈ NY := by
            by_cases hwa0 : w = a0
            · exfalso; exact (Finset.mem_filter.mp hr'R0).2.2 a0 (Finset.mem_singleton_self _) (hwa0 ▸ hr'w).symm
            · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a0 w).mpr (by
                by_contra hno; exact hw_notR0 (Finset.mem_filter.mpr ⟨hwY, fun h1 => hwa0 (Finset.mem_singleton.mp h1),
                  fun _ hx => (Finset.mem_singleton.mp hx) ▸ hno⟩)), hwY⟩
          have haw := (G.mem_neighborFinset a0 w).mp (Finset.mem_inter.mp hwNY).1
          have hr'Y := (Finset.mem_filter.mp hr'R0).1
          have hne_r'1 : r' ≠ r1 := fun h => by
            have : w ∈ NY.filter (fun u => G.Adj u r1) := Finset.mem_filter.mpr ⟨hwNY, (h ▸ hr'w).symm⟩
            rw [Finset.card_eq_zero.mp hr1z] at this; exact Finset.notMem_empty _ this
          obtain ⟨hsub1, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r1 hr1R0
          have hr1_sub : G.neighborFinset r1 ∩ Y ⊆ R0.erase r1 := fun u hu => by
            rcases Finset.mem_union.mp (hsub1 hu) with h | h
            · exact h
            · rw [Finset.card_eq_zero.mp hr1z] at h; exact absurd h (Finset.notMem_empty _)
          have hdeg_r1 : 3 ≤ (G.neighborFinset r1 ∩ R0.erase r1).card := by
            have hc := Finset.card_le_card (Finset.subset_inter (Finset.inter_subset_left) hr1_sub :
              G.neighborFinset r1 ∩ Y ⊆ G.neighborFinset r1 ∩ R0.erase r1)
            have := hYint r1 hr1Y; omega
          by_cases hr'r1 : G.Adj r' r1
          · let D3 := insert r1 (insert r' (insert w D0))
            have hD3_conn : IsConnectedSet G D3 :=
              isConnectedSet_insert_of_adj G
                (isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_singleton_self _) haw.symm)
                  (Finset.mem_insert_self _ _) hr'w)
                (Finset.mem_insert_self _ _) hr'r1.symm
            have hD3_card : D3.card ≤ 4 := by
              dsimp only [D3, D0]
              have h1 := Finset.card_insert_le r1 (insert r' (insert w {a0}))
              have h2 := Finset.card_insert_le r' (insert w {a0})
              have h3 := Finset.card_insert_le w {a0}; rw [Finset.card_singleton] at h3; omega
            let R3 := Y.filter (fun y => y ∉ D3 ∧ ∀ d ∈ D3, ¬ G.Adj d y)
            have hR3_sub : R3 ⊆ (R0.erase r1) \ (G.neighborFinset r1 ∩ R0.erase r1) := fun r hr => by
              obtain ⟨hrY, hrD3, hrno⟩ := Finset.mem_filter.mp hr
              have hrR0 : r ∈ R0 := Finset.mem_filter.mpr ⟨hrY,
                fun h => hrD3 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))),
                fun d hd => hrno d (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd)))⟩
              have hne1 : r ≠ r1 := fun h => hrD3 (h ▸ Finset.mem_insert_self _ _)
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne1, hrR0⟩, fun hm =>
                hrno r1 (Finset.mem_insert_self _ _) ((G.mem_neighborFinset r1 r).mp (Finset.mem_inter.mp hm).1)⟩
            have hR3_le : R3.card ≤ 1 := by
              have h1 := Finset.card_le_card hR3_sub
              rw [Finset.card_sdiff_of_subset Finset.inter_subset_right,
                  Finset.card_erase_of_mem hr1R0, hR5] at h1; omega
            exact hfinish D3 (Finset.insert_subset hr1Y (Finset.insert_subset hr'Y (Finset.insert_subset hwY hD0_sub)))
              ⟨a0, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))), ha0A⟩⟩
              hD3_conn (by omega) R3 rfl (by omega)
          · have hr1_sub2 : G.neighborFinset r1 ∩ Y ⊆ (R0.erase r1).erase r' := fun u hu =>
              Finset.mem_erase.mpr ⟨fun h => hr'r1 (h ▸ (G.mem_neighborFinset r1 u).mp (Finset.mem_inter.mp hu).1).symm,
                hr1_sub hu⟩
            have hr1_eq2 : G.neighborFinset r1 ∩ Y = (R0.erase r1).erase r' :=
              Finset.eq_of_subset_of_card_le hr1_sub2 (by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_r'1, hr'R0⟩),
                    Finset.card_erase_of_mem hr1R0, hR5]; exact hYint r1 hr1Y)
            have hr1_all3 : ∀ r ∈ (R0.erase r1).erase r', G.Adj r1 r := fun r hr =>
              (G.mem_neighborFinset r1 r).mp (Finset.mem_inter.mp (hr1_eq2 ▸ hr)).1
            by_cases hr'_hit : ∃ r2 ∈ (R0.erase r1).erase r', G.Adj r' r2
            · obtain ⟨r2, hr2m, hr'2⟩ := hr'_hit
              have hr2R0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr2m).2).2
              have hr2Y := (Finset.mem_filter.mp hr2R0).1
              have hr12 := hr1_all3 r2 hr2m
              let D4 := insert r1 (insert r2 (insert r' (insert w D0)))
              have hD4_conn : IsConnectedSet G D4 :=
                isConnectedSet_insert_of_adj G
                  (isConnectedSet_insert_of_adj G
                    (isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_singleton_self _) haw.symm)
                      (Finset.mem_insert_self _ _) hr'w)
                    (Finset.mem_insert_self _ _) hr'2.symm)
                  (Finset.mem_insert_self _ _) hr12
              have hD4_card : D4.card ≤ 5 := by
                dsimp only [D4, D0]
                have h1 := Finset.card_insert_le r1 (insert r2 (insert r' (insert w {a0})))
                have h2 := Finset.card_insert_le r2 (insert r' (insert w {a0}))
                have h3 := Finset.card_insert_le r' (insert w {a0})
                have h4 := Finset.card_insert_le w {a0}; rw [Finset.card_singleton] at h4; omega
              refine ⟨D4, Finset.insert_subset hr1Y (Finset.insert_subset hr2Y
                (Finset.insert_subset hr'Y (Finset.insert_subset hwY hD0_sub))), by omega, hD4_conn,
                ⟨a0, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))), ha0A⟩⟩,
                fun y hy => ?_⟩
              by_cases hyD0 : y = a0
              · exact Or.inl (hyD0 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
              · by_cases hyNY : y ∈ NY
                · exact Or.inr ⟨a0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))),
                    (G.mem_neighborFinset a0 y).mp (Finset.mem_inter.mp hyNY).1⟩
                · have hyR0 : y ∈ R0 := Finset.mem_filter.mpr ⟨hy, fun h => hyD0 (Finset.mem_singleton.mp h),
                    fun _ hx hadj => hyNY (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a0 y).mpr ((Finset.mem_singleton.mp hx) ▸ hadj), hy⟩)⟩
                  by_cases hy1 : y = r1
                  · exact Or.inl (hy1 ▸ Finset.mem_insert_self _ _)
                  · by_cases hyr' : y = r'
                    · exact Or.inl (hyr' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
                    · exact Or.inr ⟨r1, Finset.mem_insert_self _ _,
                        hr1_all3 y (Finset.mem_erase.mpr ⟨hyr', Finset.mem_erase.mpr ⟨hy1, hyR0⟩⟩)⟩
            · push Not at hr'_hit
              obtain ⟨hsub', _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r' hr'R0
              have hr'_sub_NY : G.neighborFinset r' ∩ Y ⊆ NY.filter (fun u => G.Adj u r') := fun u hu => by
                rcases Finset.mem_union.mp (hsub' hu) with h | h
                · have huR0 := (Finset.mem_erase.mp h).2
                  have hne_ur' := (Finset.mem_erase.mp h).1
                  by_cases hu1 : u = r1
                  · exact absurd (hu1 ▸ (G.mem_neighborFinset r' u).mp (Finset.mem_inter.mp hu).1) hr'r1
                  · exact absurd ((G.mem_neighborFinset r' u).mp (Finset.mem_inter.mp hu).1)
                      (hr'_hit u (Finset.mem_erase.mpr ⟨hne_ur', Finset.mem_erase.mpr ⟨hu1, huR0⟩⟩))
                · exact h
              have hNY_r'_ge3 : 3 ≤ (NY.filter (fun u => G.Adj u r')).card :=
                (hYint r' hr'Y).trans (Finset.card_le_card hr'_sub_NY)
              have hno_r'_rest : ∀ u ∈ NY.filter (fun x => G.Adj x r'), ∀ r ∈ R0.erase r', ¬ G.Adj u r :=
                fun u hu r hr hur => by
                  have h2 : 2 ≤ (R0.filter (fun x => G.Adj u x)).card := Finset.one_lt_card.mpr
                    ⟨r', Finset.mem_filter.mpr ⟨hr'R0, (Finset.mem_filter.mp hu).2⟩,
                     r, Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hr).2, hur⟩, (Finset.mem_erase.mp hr).1.symm⟩
                  have := hw_le1 u (Finset.mem_filter.mp hu).1; omega
              obtain ⟨r_hit, hr_hit_e, w4, hw4Y, hw4_ne, hrh_w4⟩ :=
                exists_edge_leaving_induce_nc10 G Y hYconn (R0.erase r')
                  (Finset.mem_erase.mpr ⟨hne_r'1.symm, hr1R0⟩) hr1Y
                  (show a0 ∉ R0.erase r' from fun h => (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2.1 (Finset.mem_singleton_self _)) ha0Y
              have hr_hit_R0 := (Finset.mem_erase.mp hr_hit_e).2
              have hne_rh_r' := (Finset.mem_erase.mp hr_hit_e).1
              have hw4_ner' : w4 ≠ r' := fun h => by
                rw [h] at hrh_w4
                by_cases hrh1 : r_hit = r1
                · exact hr'r1 (hrh1 ▸ hrh_w4).symm
                · exact hr'_hit r_hit (Finset.mem_erase.mpr ⟨hne_rh_r', Finset.mem_erase.mpr ⟨hrh1, hr_hit_R0⟩⟩) hrh_w4.symm
              have hw4NY : w4 ∈ NY := by
                by_cases hwa0 : w4 = a0
                · exfalso; exact (Finset.mem_filter.mp hr_hit_R0).2.2 a0 (Finset.mem_singleton_self _) (hwa0 ▸ hrh_w4).symm
                · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a0 w4).mpr (by
                    by_contra hno; exact hw4_ne (Finset.mem_erase.mpr ⟨hw4_ner', Finset.mem_filter.mpr ⟨hw4Y,
                      fun h => hwa0 (Finset.mem_singleton.mp h), fun _ hx => (Finset.mem_singleton.mp hx) ▸ hno⟩⟩)), hw4Y⟩
              have haw4 := (G.mem_neighborFinset a0 w4).mp (Finset.mem_inter.mp hw4NY).1
              have hw4_notr' : ¬ G.Adj w4 r' := fun h => hno_r'_rest w4 (Finset.mem_filter.mpr ⟨hw4NY, h⟩) r_hit hr_hit_e hrh_w4.symm
              have hNY_notr' : (NY.filter (fun u => ¬ G.Adj u r')).card ≤ 1 := by
                have hc := Finset.card_filter_add_card_filter_not (s := NY) (p := fun u => G.Adj u r'); omega
              have hNY_notr'_eq : NY.filter (fun u => ¬ G.Adj u r') = {w4} :=
                (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hw4NY, hw4_notr'⟩))
                  (by rw [Finset.card_singleton]; exact hNY_notr')).symm
              have hall_hit_rh : ∀ r ∈ (R0.erase r').erase r_hit, G.Adj r_hit r := fun r hr => by
                have hr_e := (Finset.mem_erase.mp hr).2
                have hne_r_rh := (Finset.mem_erase.mp hr).1
                have hrR0 := (Finset.mem_erase.mp hr_e).2
                have hrY := (Finset.mem_filter.mp hrR0).1
                have hno_NY_r : ∀ u ∈ NY, ¬ G.Adj u r := fun u hu hur => by
                  by_cases hur' : G.Adj u r'
                  · exact hno_r'_rest u (Finset.mem_filter.mpr ⟨hu, hur'⟩) r hr_e hur
                  · have huw4 : u = w4 := Finset.mem_singleton.mp (hNY_notr'_eq ▸ Finset.mem_filter.mpr ⟨hu, hur'⟩)
                    have h2 : 2 ≤ (R0.filter (fun x => G.Adj w4 x)).card := Finset.one_lt_card.mpr
                      ⟨r_hit, Finset.mem_filter.mpr ⟨hr_hit_R0, hrh_w4.symm⟩,
                       r, Finset.mem_filter.mpr ⟨hrR0, huw4 ▸ hur⟩, hne_r_rh.symm⟩
                    have := hw_le1 w4 hw4NY; omega
                obtain ⟨hsub_r, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r hrR0
                have hsub_r' : G.neighborFinset r ∩ Y ⊆ (R0.erase r').erase r := fun u hu => by
                  rcases Finset.mem_union.mp (hsub_r hu) with h | h
                  · refine Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1, Finset.mem_erase.mpr ⟨fun hur' => ?_, (Finset.mem_erase.mp h).2⟩⟩
                    have hur := (G.mem_neighborFinset r u).mp (Finset.mem_inter.mp hu).1
                    rw [hur'] at hur
                    by_cases hr1 : r = r1
                    · exact hr'r1 (hr1 ▸ hur).symm
                    · exact hr'_hit r (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr_e).1, Finset.mem_erase.mpr ⟨hr1, hrR0⟩⟩) hur.symm
                  · exact absurd (Finset.mem_filter.mp h).2 (hno_NY_r u (Finset.mem_filter.mp h).1)
                have hcard_e : ((R0.erase r').erase r).card = 3 := by
                  rw [Finset.card_erase_of_mem hr_e, Finset.card_erase_of_mem hr'R0, hR5]
                have heq := Finset.eq_of_subset_of_card_le hsub_r' (by rw [hcard_e]; exact hYint r hrY)
                exact ((G.mem_neighborFinset r r_hit).mp (Finset.mem_inter.mp (heq ▸
                  Finset.mem_erase.mpr ⟨hne_r_rh.symm, hr_hit_e⟩)).1).symm
              let D4 := insert r_hit (insert w4 (insert r' (insert w D0)))
              have hD4_conn : IsConnectedSet G D4 := by
                have hS0 := isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_singleton_self _) haw.symm
                have hS1 := isConnectedSet_insert_of_adj G hS0 (Finset.mem_insert_self _ _) hr'w
                have hS2 := isConnectedSet_insert_of_adj G hS1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) haw4.symm
                exact isConnectedSet_insert_of_adj G hS2 (Finset.mem_insert_self _ _) hrh_w4
              have hD4_card : D4.card ≤ 5 := by
                dsimp only [D4, D0]
                have h1 := Finset.card_insert_le r_hit (insert w4 (insert r' (insert w {a0})))
                have h2 := Finset.card_insert_le w4 (insert r' (insert w {a0}))
                have h3 := Finset.card_insert_le r' (insert w {a0})
                have h4 := Finset.card_insert_le w {a0}; rw [Finset.card_singleton] at h4; omega
              refine ⟨D4, Finset.insert_subset (Finset.mem_filter.mp hr_hit_R0).1 (Finset.insert_subset hw4Y
                (Finset.insert_subset hr'Y (Finset.insert_subset hwY hD0_sub))), by omega, hD4_conn,
                ⟨a0, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))), ha0A⟩⟩,
                fun y hy => ?_⟩
              by_cases hyD0 : y = a0
              · exact Or.inl (hyD0 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
              · by_cases hyNY : y ∈ NY
                · exact Or.inr ⟨a0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))),
                    (G.mem_neighborFinset a0 y).mp (Finset.mem_inter.mp hyNY).1⟩
                · have hyR0 : y ∈ R0 := Finset.mem_filter.mpr ⟨hy, fun h => hyD0 (Finset.mem_singleton.mp h),
                    fun _ hx hadj => hyNY (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a0 y).mpr ((Finset.mem_singleton.mp hx) ▸ hadj), hy⟩)⟩
                  by_cases hyr' : y = r'
                  · exact Or.inl (hyr' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
                  · by_cases hyrh : y = r_hit
                    · exact Or.inl (hyrh ▸ Finset.mem_insert_self _ _)
                    · exact Or.inr ⟨r_hit, Finset.mem_insert_self _ _,
                        hall_hit_rh y (Finset.mem_erase.mpr ⟨hyrh, Finset.mem_erase.mpr ⟨hyr', hyR0⟩⟩)⟩

private lemma nc10_Y_single_anchor_all3_b8 (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (hY8 : Y.card = 8)
    (hYconn : (G.induce (Y : Set V)).Connected)
    (hYint : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card)
    (A : Finset V) (hASub : A ⊆ Y)
    (hYdeg4 : ∀ v ∈ Y, v ∉ A → 4 ≤ (G.neighborFinset v ∩ Y).card)
    (a0 v0 : V) (ha0A : a0 ∈ A) (hv0Y : v0 ∈ Y) (hv0nA : v0 ∉ A)
    (ha0v0 : G.Adj a0 v0) (ha0_deg3 : (G.neighborFinset a0 ∩ Y).card = 3) :
    ∃ DY : Finset V, DY ⊆ Y ∧ DY.card ≤ 3 ∧ IsConnectedSet G DY ∧
      (DY ∩ A).Nonempty ∧ ∀ y ∈ Y, y ∈ DY ∨ ∃ d ∈ DY, G.Adj d y := by
  classical
  have ha0Y : a0 ∈ Y := hASub ha0A
  have hdeg4_v0 : 4 ≤ (G.neighborFinset v0 ∩ Y).card := hYdeg4 v0 hv0Y hv0nA
  let D0 : Finset V := {v0}
  let NY : Finset V := G.neighborFinset v0 ∩ Y
  let R0 : Finset V := Y.filter (fun y => y ∉ D0 ∧ ∀ x ∈ D0, ¬ G.Adj x y)
  have hD0_sub : D0 ⊆ Y := Finset.singleton_subset_iff.mpr hv0Y
  have hD0_conn : IsConnectedSet G D0 := isConnectedSet_singleton_nc10 G v0
  have ha0NY : a0 ∈ NY := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v0 a0).mpr ha0v0.symm, ha0Y⟩
  have hpart_D0 : 1 + NY.card + R0.card = 8 := by
    have hdisj1 : Disjoint D0 NY := Finset.disjoint_left.mpr fun x hx h =>
      G.loopless.irrefl v0 ((Finset.mem_singleton.mp hx) ▸ (G.mem_neighborFinset v0 x).mp (Finset.mem_inter.mp h).1)
    have hdisj2 : Disjoint (D0 ∪ NY) R0 := Finset.disjoint_left.mpr fun x hx h => by
      have hR := (Finset.mem_filter.mp h).2
      rcases Finset.mem_union.mp hx with hD | hN
      · exact hR.1 hD
      · exact hR.2 v0 (Finset.mem_singleton_self _) ((G.mem_neighborFinset v0 x).mp (Finset.mem_inter.mp hN).1)
    have hunion : D0 ∪ NY ∪ R0 = Y := by
      ext y; constructor
      · intro h
        rcases Finset.mem_union.mp h with h1 | hR
        · rcases Finset.mem_union.mp h1 with hD | hN
          · exact hD0_sub hD
          · exact (Finset.mem_inter.mp hN).2
        · exact (Finset.mem_filter.mp hR).1
      · intro hy
        by_cases hyv : y = v0
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr hyv))
        · by_cases hadj : G.Adj v0 y
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v0 y).mpr hadj, hy⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, fun h => hyv (Finset.mem_singleton.mp h),
              fun x hx => (Finset.mem_singleton.mp hx).symm ▸ hadj⟩)
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
        Finset.card_singleton, hY8] at hc
    exact hc
  have hNY_eq : NY = (Y \ D0).filter (fun w => ∃ x ∈ D0, G.Adj x w) := by
    ext w; simp only [NY, D0, Finset.mem_inter, G.mem_neighborFinset, Finset.mem_filter,
      Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨fun ⟨hadj, hwY⟩ => ⟨⟨hwY, fun h => G.loopless.irrefl v0 (h ▸ hadj)⟩, v0, rfl, hadj⟩,
      fun ⟨⟨hwY, _⟩, _, rfl, hadj⟩ => ⟨hadj, hwY⟩⟩
  have hNY_ge4 : 4 ≤ NY.card := hdeg4_v0
  have hcov_base : ∀ y ∈ Y, y ∈ D0 ∨ y ∈ NY ∨ y ∈ R0 := fun y hy => by
    by_cases hyv : y = v0
    · exact Or.inl (hyv ▸ Finset.mem_singleton_self _)
    · by_cases hadj : G.Adj v0 y
      · exact Or.inr (Or.inl (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v0 y).mpr hadj, hy⟩))
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hy, fun h => hyv (Finset.mem_singleton.mp h),
          fun x hx => (Finset.mem_singleton.mp hx).symm ▸ hadj⟩))
  have hbuild_v0w : ∀ (w : V) (hwNY : w ∈ NY)
      (S_hit : ∀ y ∈ R0, y = w ∨ y = a0 ∨ G.Adj w y ∨ G.Adj a0 y),
      ∃ DY : Finset V, DY ⊆ Y ∧ DY.card ≤ 3 ∧ IsConnectedSet G DY ∧
        (DY ∩ A).Nonempty ∧ ∀ y ∈ Y, y ∈ DY ∨ ∃ d ∈ DY, G.Adj d y := fun w hwNY S_hit => by
    let D := insert a0 (insert w D0)
    have hvw : G.Adj v0 w := (G.mem_neighborFinset v0 w).mp (Finset.mem_inter.mp hwNY).1
    have hS1 := isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_singleton_self _) hvw.symm
    have hS2 := isConnectedSet_insert_of_adj G hS1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) ha0v0
    have hDc : D.card ≤ 3 := by
      dsimp only [D, D0]
      have h1 := Finset.card_insert_le a0 (insert w {v0}); have h2 := Finset.card_insert_le w {v0}
      rw [Finset.card_singleton] at h2; omega
    refine ⟨D, Finset.insert_subset ha0Y (Finset.insert_subset (Finset.mem_inter.mp hwNY).2 hD0_sub),
      hDc, hS2, ⟨a0, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, ha0A⟩⟩, fun y hy => ?_⟩
    rcases hcov_base y hy with hyD | hyN | hyR
    · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyD))
    · exact Or.inr ⟨v0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
        (G.mem_neighborFinset v0 y).mp (Finset.mem_inter.mp hyN).1⟩
    · rcases S_hit y hyR with rfl | rfl | hwy | hay
      · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exact Or.inl (Finset.mem_insert_self _ _)
      · exact Or.inr ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hwy⟩
      · exact Or.inr ⟨a0, Finset.mem_insert_self _ _, hay⟩
  by_cases hNY5 : 5 ≤ NY.card
  · by_cases hR0 : R0.card = 0
    · exact hbuild_v0w a0 ha0NY (fun y hy => absurd (Finset.card_eq_zero.mp hR0 ▸ hy) (Finset.notMem_empty _))
    · by_cases hR1 : R0.card = 1
      · obtain ⟨r1, hr1_eq⟩ := Finset.card_eq_one.mp hR1
        have hr1R0 : r1 ∈ R0 := hr1_eq ▸ Finset.mem_singleton_self _
        have hr1Y := (Finset.mem_filter.mp hr1R0).1
        by_cases ha0r1 : G.Adj a0 r1
        · exact hbuild_v0w a0 ha0NY (fun y hy => Or.inr (Or.inr (Or.inr ((Finset.mem_singleton.mp (hr1_eq ▸ hy)) ▸ ha0r1))))
        · by_cases hr1A : r1 ∈ A
          · obtain ⟨hsub1, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r1 hr1R0
            have hsub1' : G.neighborFinset r1 ∩ Y ⊆ NY.filter (fun w => G.Adj w r1) := fun u hu => by
              rcases Finset.mem_union.mp (hsub1 hu) with h | h
              · exfalso; have huR0 := (Finset.mem_erase.mp h).2; rw [hr1_eq, Finset.mem_singleton] at huR0
                exact (Finset.mem_erase.mp h).1 huR0
              · exact h
            obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
              have hc := Finset.card_le_card hsub1'; have := hYint r1 hr1Y; omega :
              0 < (NY.filter (fun w => G.Adj w r1)).card)
            have hwNY := (Finset.mem_filter.mp hw).1
            have hwr1 := (Finset.mem_filter.mp hw).2
            have hvw := (G.mem_neighborFinset v0 w).mp (Finset.mem_inter.mp hwNY).1
            let D := insert r1 (insert w D0)
            have hDc : D.card ≤ 3 := by
              dsimp only [D, D0]; have h1 := Finset.card_insert_le r1 (insert w {v0})
              have h2 := Finset.card_insert_le w {v0}; rw [Finset.card_singleton] at h2; omega
            refine ⟨D, Finset.insert_subset hr1Y (Finset.insert_subset (Finset.mem_inter.mp hwNY).2 hD0_sub), hDc,
              isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_singleton_self _) hvw.symm)
                (Finset.mem_insert_self _ _) hwr1.symm,
              ⟨r1, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hr1A⟩⟩, fun y hy => ?_⟩
            rcases hcov_base y hy with hyD | hyN | hyR
            · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyD))
            · exact Or.inr ⟨v0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
                (G.mem_neighborFinset v0 y).mp (Finset.mem_inter.mp hyN).1⟩
            · exact Or.inl ((Finset.mem_singleton.mp (hr1_eq ▸ hyR)) ▸ Finset.mem_insert_self _ _)
          · have hr1_ge4 : 4 ≤ (G.neighborFinset r1 ∩ Y).card := hYdeg4 r1 hr1Y hr1A
            obtain ⟨hsub1, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r1 hr1R0
            have hsub_r1 : G.neighborFinset r1 ∩ Y ⊆ NY.erase a0 := fun u hu => by
              rcases Finset.mem_union.mp (hsub1 hu) with h | h
              · exfalso; have huR0 := (Finset.mem_erase.mp h).2; rw [hr1_eq, Finset.mem_singleton] at huR0
                exact (Finset.mem_erase.mp h).1 huR0
              · exact Finset.mem_erase.mpr ⟨fun hua0 => ha0r1 (hua0 ▸ (Finset.mem_filter.mp h).2),
                  (Finset.mem_filter.mp h).1⟩
            have ha0_sub : (G.neighborFinset a0 ∩ Y).erase v0 ⊆ NY.erase a0 := fun u hu => by
              have hu1 := Finset.mem_erase.mp hu
              have hu_int := Finset.mem_inter.mp hu1.2
              have ha0u := (G.mem_neighborFinset a0 u).mp hu_int.1
              have huY := hu_int.2
              refine Finset.mem_erase.mpr ⟨fun hua0 => G.loopless.irrefl a0 (hua0 ▸ ha0u), ?_⟩
              rcases hcov_base u huY with huD | huN | huR
              · exact absurd (Finset.mem_singleton.mp huD) hu1.1
              · exact huN
              · have hu1' : u = r1 := Finset.mem_singleton.mp (hr1_eq ▸ huR); exact absurd (hu1' ▸ ha0u) ha0r1
            have hcard_na0 : (NY.erase a0).card ≤ 5 := by rw [Finset.card_erase_of_mem ha0NY]; omega
            have ha0_deg2 : 2 ≤ ((G.neighborFinset a0 ∩ Y).erase v0).card := by
              rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a0 v0).mpr ha0v0, hv0Y⟩),
                  ha0_deg3]
            have hinter : ((G.neighborFinset r1 ∩ Y) ∩ ((G.neighborFinset a0 ∩ Y).erase v0)).Nonempty := by
              apply Finset.card_pos.mp
              have hc := Finset.card_union_add_card_inter (G.neighborFinset r1 ∩ Y) ((G.neighborFinset a0 ∩ Y).erase v0)
              have hu : ((G.neighborFinset r1 ∩ Y) ∪ (G.neighborFinset a0 ∩ Y).erase v0).card ≤ (NY.erase a0).card :=
                Finset.card_le_card (Finset.union_subset hsub_r1 ha0_sub)
              omega
            obtain ⟨w, hw⟩ := hinter
            have hw1 := (Finset.mem_inter.mp hw).1
            have hwNY : w ∈ NY := (Finset.mem_erase.mp (hsub_r1 hw1)).2
            have hwr1 : G.Adj w r1 := ((G.mem_neighborFinset r1 w).mp (Finset.mem_inter.mp hw1).1).symm
            exact hbuild_v0w w hwNY (fun y hy => Or.inr (Or.inr (Or.inl (by have hy1 : y = r1 := Finset.mem_singleton.mp (hr1_eq ▸ hy); exact hy1 ▸ hwr1))))
      · have hNY5e : NY.card = 5 := by omega
        have hR2 : R0.card = 2 := by omega
        obtain ⟨r1, r2, hne12, hr12_eq⟩ := Finset.card_eq_two.mp hR2
        have hr1R0 : r1 ∈ R0 := hr12_eq ▸ Finset.mem_insert_self _ _
        have hr2R0 : r2 ∈ R0 := hr12_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hr1Y := (Finset.mem_filter.mp hr1R0).1
        have hr2Y := (Finset.mem_filter.mp hr2R0).1
        by_cases hcommon : ∃ w ∈ NY, G.Adj w r1 ∧ G.Adj w r2
        · obtain ⟨w, hwNY, hw1, hw2⟩ := hcommon
          exact hbuild_v0w w hwNY (fun y hy => by
            rw [hr12_eq, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl <;> exact Or.inr (Or.inr (Or.inl (by assumption))))
        · push Not at hcommon
          have hr_NY_ge2 : ∀ r ∈ R0, 2 ≤ (NY.filter (fun w => G.Adj w r)).card := fun r hr => by
            obtain ⟨hsub, hdisj_rn, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r hr
            have hc := Finset.card_le_card hsub
            rw [Finset.card_union_of_disjoint hdisj_rn, Finset.card_erase_of_mem hr, hR2] at hc
            have := hYint r (Finset.mem_filter.mp hr).1; omega
          have hdisj_N12 : Disjoint (NY.filter (fun w => G.Adj w r1)) (NY.filter (fun w => G.Adj w r2)) :=
            Finset.disjoint_left.mpr fun w h1 h2 =>
              hcommon w (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          have hr12_adj : G.Adj r1 r2 := by
            by_contra hno
            have hge3 : ∀ r ∈ R0, 3 ≤ (NY.filter (fun w => G.Adj w r)).card := fun r hr => by
              obtain ⟨hsub, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r hr
              have hsub' : G.neighborFinset r ∩ Y ⊆ NY.filter (fun w => G.Adj w r) := fun u hu => by
                rcases Finset.mem_union.mp (hsub hu) with h | h
                · exfalso; have hru := (G.mem_neighborFinset r u).mp (Finset.mem_inter.mp hu).1
                  have he := Finset.mem_erase.mp h
                  rw [hr12_eq, Finset.mem_insert, Finset.mem_singleton] at hr he
                  rcases hr with rfl | rfl <;> rcases he.2 with rfl | rfl
                  · exact he.1 rfl
                  · exact hno hru
                  · exact hno hru.symm
                  · exact he.1 rfl
                · exact h
              exact (hYint r (Finset.mem_filter.mp hr).1).trans (Finset.card_le_card hsub')
            have hc := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _) :
              NY.filter (fun w => G.Adj w r1) ∪ NY.filter (fun w => G.Adj w r2) ⊆ NY)
            rw [Finset.card_union_of_disjoint hdisj_N12, hNY5e] at hc
            have := hge3 r1 hr1R0; have := hge3 r2 hr2R0; omega
          have hpair_dom : ∀ (r_a r_b : V), r_a ∈ R0 → r_b ∈ R0 → G.Adj r_a r_b → (r_a = r1 ∧ r_b = r2 ∨ r_a = r2 ∧ r_b = r1) →
              ∀ (w : V) (hwNY : w ∈ NY) (hwr : G.Adj w r_a) (hanch : w ∈ A ∨ r_a ∈ A),
              ∃ DY : Finset V, DY ⊆ Y ∧ DY.card ≤ 3 ∧ IsConnectedSet G DY ∧
                (DY ∩ A).Nonempty ∧ ∀ y ∈ Y, y ∈ DY ∨ ∃ d ∈ DY, G.Adj d y :=
              fun r_a r_b _ _ hrab hcases w hwNY hwr hanch => by
            have hvw := (G.mem_neighborFinset v0 w).mp (Finset.mem_inter.mp hwNY).1
            let D := insert r_a (insert w D0)
            have hDc : D.card ≤ 3 := by
              dsimp only [D, D0]; have h1 := Finset.card_insert_le r_a (insert w {v0})
              have h2 := Finset.card_insert_le w {v0}; rw [Finset.card_singleton] at h2; omega
            have hDA : (D ∩ A).Nonempty := by
              rcases hanch with hwA | hrA
              · exact ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hwA⟩⟩
              · exact ⟨r_a, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hrA⟩⟩
            refine ⟨D, Finset.insert_subset (by rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption)
              (Finset.insert_subset (Finset.mem_inter.mp hwNY).2 hD0_sub), hDc,
              isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_singleton_self _) hvw.symm)
                (Finset.mem_insert_self _ _) hwr.symm, hDA, fun y hy => ?_⟩
            rcases hcov_base y hy with hyD | hyN | hyR
            · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyD))
            · exact Or.inr ⟨v0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
                (G.mem_neighborFinset v0 y).mp (Finset.mem_inter.mp hyN).1⟩
            · rw [hr12_eq, Finset.mem_insert, Finset.mem_singleton] at hyR
              rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hyR with rfl | rfl
              · exact Or.inl (Finset.mem_insert_self _ _)
              · exact Or.inr ⟨r_a, Finset.mem_insert_self _ _, hrab⟩
              · exact Or.inr ⟨r_a, Finset.mem_insert_self _ _, hrab⟩
              · exact Or.inl (Finset.mem_insert_self _ _)
          by_cases ha01 : G.Adj a0 r1
          · exact hpair_dom r1 r2 hr1R0 hr2R0 hr12_adj (Or.inl ⟨rfl, rfl⟩) a0 ha0NY ha01 (Or.inl ha0A)
          · by_cases ha02 : G.Adj a0 r2
            · exact hpair_dom r2 r1 hr2R0 hr1R0 hr12_adj.symm (Or.inr ⟨rfl, rfl⟩) a0 ha0NY ha02 (Or.inl ha0A)
            · by_cases hr1A : r1 ∈ A
              · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by have := hr_NY_ge2 r1 hr1R0; omega :
                  0 < (NY.filter (fun w => G.Adj w r1)).card)
                exact hpair_dom r1 r2 hr1R0 hr2R0 hr12_adj (Or.inl ⟨rfl, rfl⟩) w
                  (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2 (Or.inr hr1A)
              · by_cases hr2A : r2 ∈ A
                · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by have := hr_NY_ge2 r2 hr2R0; omega :
                    0 < (NY.filter (fun w => G.Adj w r2)).card)
                  exact hpair_dom r2 r1 hr2R0 hr1R0 hr12_adj.symm (Or.inr ⟨rfl, rfl⟩) w
                    (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2 (Or.inr hr2A)
                · exfalso
                  have h3_1 : 3 ≤ ((NY.erase a0).filter (fun w => G.Adj w r1)).card := by
                    obtain ⟨hsub, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r1 hr1R0
                    have hsub' : G.neighborFinset r1 ∩ Y ⊆ {r2} ∪ (NY.erase a0).filter (fun w => G.Adj w r1) := fun u hu => by
                      rcases Finset.mem_union.mp (hsub hu) with h | h
                      · have he := Finset.mem_erase.mp h; rw [hr12_eq, Finset.mem_insert, Finset.mem_singleton] at he
                        rcases he.2 with rfl | rfl
                        · exact absurd rfl he.1
                        · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
                      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
                          ⟨fun hua0 => ha01 (hua0 ▸ (Finset.mem_filter.mp h).2), (Finset.mem_filter.mp h).1⟩,
                          (Finset.mem_filter.mp h).2⟩)
                    have hc := (Finset.card_le_card hsub').trans (Finset.card_union_le _ _)
                    rw [Finset.card_singleton] at hc; have := hYdeg4 r1 hr1Y hr1A; omega
                  have h3_2 : 3 ≤ ((NY.erase a0).filter (fun w => G.Adj w r2)).card := by
                    obtain ⟨hsub, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r2 hr2R0
                    have hsub' : G.neighborFinset r2 ∩ Y ⊆ {r1} ∪ (NY.erase a0).filter (fun w => G.Adj w r2) := fun u hu => by
                      rcases Finset.mem_union.mp (hsub hu) with h | h
                      · have he := Finset.mem_erase.mp h; rw [hr12_eq, Finset.mem_insert, Finset.mem_singleton] at he
                        rcases he.2 with rfl | rfl
                        · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
                        · exact absurd rfl he.1
                      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
                          ⟨fun hua0 => ha02 (hua0 ▸ (Finset.mem_filter.mp h).2), (Finset.mem_filter.mp h).1⟩,
                          (Finset.mem_filter.mp h).2⟩)
                    have hc := (Finset.card_le_card hsub').trans (Finset.card_union_le _ _)
                    rw [Finset.card_singleton] at hc; have := hYdeg4 r2 hr2Y hr2A; omega
                  have hdisj' : Disjoint ((NY.erase a0).filter (fun w => G.Adj w r1)) ((NY.erase a0).filter (fun w => G.Adj w r2)) :=
                    Finset.disjoint_left.mpr fun w h1 h2 =>
                      hcommon w (Finset.mem_erase.mp (Finset.mem_filter.mp h1).1).2
                        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
                  have hc := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _) :
                    (NY.erase a0).filter (fun w => G.Adj w r1) ∪ (NY.erase a0).filter (fun w => G.Adj w r2) ⊆ NY.erase a0)
                  rw [Finset.card_union_of_disjoint hdisj', Finset.card_erase_of_mem ha0NY, hNY5e] at hc; omega
  · have hNY4e : NY.card = 4 := by omega
    have hR3 : R0.card = 3 := by omega
    by_cases h2hit : ∃ w ∈ NY, 2 ≤ (R0.filter (fun r => G.Adj w r)).card
    · obtain ⟨w, hwNY, hw2⟩ := h2hit
      by_cases hw3 : (R0.filter (fun r => G.Adj w r)).card = 3
      · have heq : R0.filter (fun r => G.Adj w r) = R0 :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hR3, hw3])
        exact hbuild_v0w w hwNY (fun y hy => Or.inr (Or.inr (Or.inl (Finset.mem_filter.mp (heq ▸ hy)).2)))
      · have hw_eq2 : (R0.filter (fun r => G.Adj w r)).card = 2 := by
          have := Finset.card_le_card (Finset.filter_subset (fun r => G.Adj w r) R0); omega
        let R1 := R0 \ R0.filter (fun r => G.Adj w r)
        have hR1_card : R1.card = 1 := by
          dsimp only [R1]; rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hR3, hw_eq2]
        obtain ⟨r3, hr3_eq⟩ := Finset.card_eq_one.mp hR1_card
        have hr3R1 : r3 ∈ R1 := hr3_eq ▸ Finset.mem_singleton_self _
        have hr3R0 : r3 ∈ R0 := (Finset.mem_sdiff.mp hr3R1).1
        have hr3Y := (Finset.mem_filter.mp hr3R0).1
        have hwr3 : ¬ G.Adj w r3 := fun h => (Finset.mem_sdiff.mp hr3R1).2 (Finset.mem_filter.mpr ⟨hr3R0, h⟩)
        have hcov_w : ∀ r ∈ R0, r ≠ r3 → G.Adj w r := fun r hr hne => by
          by_contra hno
          have hrR1 : r ∈ R1 := Finset.mem_sdiff.mpr ⟨hr, fun hm => hno (Finset.mem_filter.mp hm).2⟩
          rw [hr3_eq, Finset.mem_singleton] at hrR1; exact hne hrR1
        by_cases ha0r3 : G.Adj a0 r3
        · exact hbuild_v0w w hwNY (fun y hy => by
            by_cases hy3 : y = r3
            · exact Or.inr (Or.inr (Or.inr (hy3 ▸ ha0r3)))
            · exact Or.inr (Or.inr (Or.inl (hcov_w y hy hy3))))
        · obtain ⟨r1, r2, hne12, hr12_eq⟩ := Finset.card_eq_two.mp (by
            have : (R0.erase r3).card = 2 := by rw [Finset.card_erase_of_mem hr3R0, hR3]
            exact this)
          have hr1R0 : r1 ∈ R0 := (Finset.mem_erase.mp (hr12_eq ▸ Finset.mem_insert_self _ _)).2
          have hr2R0 : r2 ∈ R0 := (Finset.mem_erase.mp (hr12_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
          have hne13 : r1 ≠ r3 := (Finset.mem_erase.mp (hr12_eq ▸ Finset.mem_insert_self _ _)).1
          have hne23 : r2 ≠ r3 := (Finset.mem_erase.mp (hr12_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
          have hr1Y := (Finset.mem_filter.mp hr1R0).1
          have hr2Y := (Finset.mem_filter.mp hr2R0).1
          have hwr1 : G.Adj w r1 := hcov_w r1 hr1R0 hne13
          have hwr2 : G.Adj w r2 := hcov_w r2 hr2R0 hne23
          have hwY := (Finset.mem_inter.mp hwNY).2
          have hvw := (G.mem_neighborFinset v0 w).mp (Finset.mem_inter.mp hwNY).1
          have hR0_cases : ∀ y ∈ R0, y = r1 ∨ y = r2 ∨ y = r3 := fun y hy => by
            by_cases hy3 : y = r3
            · exact Or.inr (Or.inr hy3)
            · have hy_e : y ∈ R0.erase r3 := Finset.mem_erase.mpr ⟨hy3, hy⟩
              rw [hr12_eq, Finset.mem_insert, Finset.mem_singleton] at hy_e
              rcases hy_e with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
          by_cases hwa0 : w = a0
          · have ha0r1 : G.Adj a0 r1 := hwa0 ▸ hwr1
            have ha0r2 : G.Adj a0 r2 := hwa0 ▸ hwr2
            by_cases h31 : G.Adj r3 r1
            · let D := insert r1 (insert a0 D0)
              have hDc : D.card ≤ 3 := by
                dsimp only [D, D0]; have h1 := Finset.card_insert_le r1 (insert a0 {v0})
                have h2 := Finset.card_insert_le a0 {v0}; rw [Finset.card_singleton] at h2; omega
              refine ⟨D, Finset.insert_subset hr1Y (Finset.insert_subset ha0Y hD0_sub), hDc,
                isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_singleton_self _) ha0v0)
                  (Finset.mem_insert_self _ _) ha0r1.symm,
                ⟨a0, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ha0A⟩⟩, fun y hy => ?_⟩
              rcases hcov_base y hy with hyD | hyN | hyR
              · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyD))
              · exact Or.inr ⟨v0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
                  (G.mem_neighborFinset v0 y).mp (Finset.mem_inter.mp hyN).1⟩
              · rcases hR0_cases y hyR with rfl | rfl | rfl
                · exact Or.inl (Finset.mem_insert_self _ _)
                · exact Or.inr ⟨a0, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ha0r2⟩
                · exact Or.inr ⟨r1, Finset.mem_insert_self _ _, h31.symm⟩
            · by_cases h32 : G.Adj r3 r2
              · let D := insert r2 (insert a0 D0)
                have hDc : D.card ≤ 3 := by
                  dsimp only [D, D0]; have h1 := Finset.card_insert_le r2 (insert a0 {v0})
                  have h2 := Finset.card_insert_le a0 {v0}; rw [Finset.card_singleton] at h2; omega
                refine ⟨D, Finset.insert_subset hr2Y (Finset.insert_subset ha0Y hD0_sub), hDc,
                  isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_singleton_self _) ha0v0)
                    (Finset.mem_insert_self _ _) ha0r2.symm,
                  ⟨a0, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ha0A⟩⟩, fun y hy => ?_⟩
                rcases hcov_base y hy with hyD | hyN | hyR
                · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyD))
                · exact Or.inr ⟨v0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
                    (G.mem_neighborFinset v0 y).mp (Finset.mem_inter.mp hyN).1⟩
                · rcases hR0_cases y hyR with rfl | rfl | rfl
                  · exact Or.inr ⟨a0, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ha0r1⟩
                  · exact Or.inl (Finset.mem_insert_self _ _)
                  · exact Or.inr ⟨r2, Finset.mem_insert_self _ _, h32.symm⟩
              · obtain ⟨hsub3, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r3 hr3R0
                have hsub3' : G.neighborFinset r3 ∩ Y ⊆ NY.erase a0 := fun u hu => by
                  rcases Finset.mem_union.mp (hsub3 hu) with h | h
                  · exfalso; have hur := (G.mem_neighborFinset r3 u).mp (Finset.mem_inter.mp hu).1
                    have he := Finset.mem_erase.mp h
                    rcases hR0_cases u he.2 with rfl | rfl | rfl
                    · exact h31 hur
                    · exact h32 hur
                    · exact he.1 rfl
                  · exact Finset.mem_erase.mpr ⟨fun hua0 => ha0r3 (hua0 ▸ (Finset.mem_filter.mp h).2),
                      (Finset.mem_filter.mp h).1⟩
                have h3_eq : G.neighborFinset r3 ∩ Y = NY.erase a0 :=
                  Finset.eq_of_subset_of_card_le hsub3' (by rw [Finset.card_erase_of_mem ha0NY, hNY4e]; exact hYint r3 hr3Y)
                have hr3_deg3 : (G.neighborFinset r3 ∩ Y).card = 3 := by
                  rw [h3_eq, Finset.card_erase_of_mem ha0NY, hNY4e]
                have hr3A : r3 ∈ A := by
                  by_contra hno; have := hYdeg4 r3 hr3Y hno; omega
                have hr3_allN : ∀ x ∈ NY.erase a0, G.Adj r3 x := fun x hx =>
                  (G.mem_neighborFinset r3 x).mp (Finset.mem_inter.mp (h3_eq ▸ hx)).1
                by_cases hwi : ∃ wi ∈ NY.erase a0, G.Adj wi r1 ∧ G.Adj wi r2
                · obtain ⟨wi, hwi_e, hwi1, hwi2⟩ := hwi
                  have hwiNY := (Finset.mem_erase.mp hwi_e).2
                  exact hbuild_v0w wi hwiNY (fun y hy => by
                    rcases hR0_cases y hy with rfl | rfl | rfl
                    · exact Or.inr (Or.inr (Or.inl hwi1))
                    · exact Or.inr (Or.inr (Or.inl hwi2))
                    · exact Or.inr (Or.inr (Or.inl (hr3_allN wi hwi_e).symm)))
                · push Not at hwi
                  have h1_sub : G.neighborFinset r1 ∩ Y ⊆ insert a0 (insert r2 (NY.erase a0)) := fun u hu => by
                    obtain ⟨hsub1, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r1 hr1R0
                    rcases Finset.mem_union.mp (hsub1 hu) with h | h
                    · have he := Finset.mem_erase.mp h
                      rcases hR0_cases u he.2 with h1 | h2 | h3
                      · exact absurd h1 he.1
                      · exact h2 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                      · exact absurd ((G.mem_neighborFinset r1 r3).mp (Finset.mem_inter.mp (h3 ▸ hu)).1).symm h31
                    · by_cases hua0 : u = a0
                      · exact hua0 ▸ Finset.mem_insert_self _ _
                      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hua0, (Finset.mem_filter.mp h).1⟩))
                  have hr1_hit_NY : (G.neighborFinset r1 ∩ (NY.erase a0)).Nonempty := by
                    apply Finset.card_pos.mp
                    have hsub1' : G.neighborFinset r1 ∩ Y ⊆ {a0, r2} ∪ (G.neighborFinset r1 ∩ (NY.erase a0)) := fun u hu => by
                      have hu1 := h1_sub hu
                      simp only [Finset.mem_insert] at hu1
                      rcases hu1 with rfl | rfl | huN
                      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
                      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1, huN⟩)
                    have hc := (Finset.card_le_card hsub1').trans (Finset.card_union_le _ _)
                    have h2le : ({a0, r2} : Finset V).card ≤ 2 := by
                      have := Finset.card_insert_le a0 {r2}; rw [Finset.card_singleton] at this; omega
                    have := hYint r1 hr1Y; omega
                  obtain ⟨w1, hw1m⟩ := hr1_hit_NY
                  have hw1e := (Finset.mem_inter.mp hw1m).2
                  have hr1w1 : G.Adj r1 w1 := (G.mem_neighborFinset r1 w1).mp (Finset.mem_inter.mp hw1m).1
                  have hw1NY := (Finset.mem_erase.mp hw1e).2
                  have hw1Y := (Finset.mem_inter.mp hw1NY).2
                  have hvw1 := (G.mem_neighborFinset v0 w1).mp (Finset.mem_inter.mp hw1NY).1
                  have hr3w1 : G.Adj r3 w1 := hr3_allN w1 hw1e
                  have h12_adj : G.Adj r1 r2 := by
                    by_contra hno12
                    have hsub1_N : G.neighborFinset r1 ∩ Y ⊆ insert a0 (NY.erase a0) := fun u hu => by
                      have hu1 := h1_sub hu; simp only [Finset.mem_insert] at hu1
                      rcases hu1 with h | h | huN
                      · exact h ▸ Finset.mem_insert_self _ _
                      · exact absurd (h ▸ (G.mem_neighborFinset r1 u).mp (Finset.mem_inter.mp hu).1) hno12
                      · exact Finset.mem_insert_of_mem huN
                    have hsub2_N : G.neighborFinset r2 ∩ Y ⊆ insert a0 (NY.erase a0) := fun u hu => by
                      obtain ⟨hsub2, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r2 hr2R0
                      rcases Finset.mem_union.mp (hsub2 hu) with h | h
                      · have he := Finset.mem_erase.mp h
                        rcases hR0_cases u he.2 with h1 | h2 | h3
                        · exact absurd ((G.mem_neighborFinset r2 r1).mp (Finset.mem_inter.mp (h1 ▸ hu)).1).symm hno12
                        · exact absurd h2 he.1
                        · exact absurd ((G.mem_neighborFinset r2 r3).mp (Finset.mem_inter.mp (h3 ▸ hu)).1).symm h32
                      · by_cases hua0 : u = a0
                        · exact hua0 ▸ Finset.mem_insert_self _ _
                        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hua0, (Finset.mem_filter.mp h).1⟩)
                    have hc1 : 2 ≤ ((NY.erase a0).filter (fun x => G.Adj r1 x)).card := by
                      have hs : G.neighborFinset r1 ∩ Y ⊆ {a0} ∪ (NY.erase a0).filter (fun x => G.Adj r1 x) := fun u hu => by
                        rcases Finset.mem_insert.mp (hsub1_N hu) with rfl | huN
                        · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
                        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huN, (G.mem_neighborFinset r1 u).mp (Finset.mem_inter.mp hu).1⟩)
                      have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _); rw [Finset.card_singleton] at hc
                      have := hYint r1 hr1Y; omega
                    have hc2 : 2 ≤ ((NY.erase a0).filter (fun x => G.Adj r2 x)).card := by
                      have hs : G.neighborFinset r2 ∩ Y ⊆ {a0} ∪ (NY.erase a0).filter (fun x => G.Adj r2 x) := fun u hu => by
                        rcases Finset.mem_insert.mp (hsub2_N hu) with rfl | huN
                        · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
                        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huN, (G.mem_neighborFinset r2 u).mp (Finset.mem_inter.mp hu).1⟩)
                      have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _); rw [Finset.card_singleton] at hc
                      have := hYint r2 hr2Y; omega
                    have hdisj12 : Disjoint ((NY.erase a0).filter (fun x => G.Adj r1 x)) ((NY.erase a0).filter (fun x => G.Adj r2 x)) :=
                      Finset.disjoint_left.mpr fun x h1 h2 => hwi x (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h1).2.symm (Finset.mem_filter.mp h2).2.symm
                    have hc := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _) :
                      (NY.erase a0).filter (fun x => G.Adj r1 x) ∪ (NY.erase a0).filter (fun x => G.Adj r2 x) ⊆ NY.erase a0)
                    rw [Finset.card_union_of_disjoint hdisj12, Finset.card_erase_of_mem ha0NY, hNY4e] at hc; omega
                  let D := insert r1 (insert r3 ({w1} : Finset V))
                  have hDc : D.card ≤ 3 := by
                    dsimp only [D]; have h1 := Finset.card_insert_le r1 (insert r3 {w1})
                    have h2 := Finset.card_insert_le r3 {w1}; rw [Finset.card_singleton] at h2; omega
                  refine ⟨D, Finset.insert_subset hr1Y (Finset.insert_subset hr3Y (Finset.singleton_subset_iff.mpr hw1Y)),
                    hDc, isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G (isConnectedSet_singleton_nc10 G w1)
                      (Finset.mem_singleton_self _) hr3w1) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hr1w1,
                    ⟨r3, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hr3A⟩⟩, fun y hy => ?_⟩
                  rcases hcov_base y hy with hyD | hyN | hyR
                  · rw [Finset.mem_singleton.mp hyD]; exact Or.inr ⟨w1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hvw1.symm⟩
                  · by_cases hya0 : y = a0
                    · exact Or.inr ⟨r1, Finset.mem_insert_self _ _, hya0 ▸ ha0r1.symm⟩
                    · exact Or.inr ⟨r3, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hr3_allN y (Finset.mem_erase.mpr ⟨hya0, hyN⟩)⟩
                  · rcases hR0_cases y hyR with rfl | rfl | rfl
                    · exact Or.inl (Finset.mem_insert_self _ _)
                    · exact Or.inr ⟨r1, Finset.mem_insert_self _ _, h12_adj⟩
                    · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · have hW_sub_e : (NY.erase a0).erase w ⊆ NY := fun x hx => (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
            have hW_card : ((NY.erase a0).erase w).card = 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwa0, hwNY⟩), Finset.card_erase_of_mem ha0NY, hNY4e]
            obtain ⟨w1, w2, hne_w12, hw12_eq⟩ := Finset.card_eq_two.mp hW_card
            have hw1m : w1 ∈ (NY.erase a0).erase w := hw12_eq ▸ Finset.mem_insert_self _ _
            have hw2m : w2 ∈ (NY.erase a0).erase w := hw12_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            have hw1NY := hW_sub_e hw1m; have hw2NY := hW_sub_e hw2m
            have hw1Y := (Finset.mem_inter.mp hw1NY).2; have hw2Y := (Finset.mem_inter.mp hw2NY).2
            have hvw1 := (G.mem_neighborFinset v0 w1).mp (Finset.mem_inter.mp hw1NY).1
            have hvw2 := (G.mem_neighborFinset v0 w2).mp (Finset.mem_inter.mp hw2NY).1
            have hw1_nea0 : w1 ≠ a0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw1m).2).1
            have hw2_nea0 : w2 ≠ a0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw2m).2).1
            have hw1_new : w1 ≠ w := (Finset.mem_erase.mp hw1m).1
            have hw2_new : w2 ≠ w := (Finset.mem_erase.mp hw2m).1
            have hNY_cases : ∀ y ∈ NY, y = a0 ∨ y = w ∨ y = w1 ∨ y = w2 := fun y hy => by
              by_cases hya : y = a0
              · exact Or.inl hya
              · by_cases hyw : y = w
                · exact Or.inr (Or.inl hyw)
                · have hy_e : y ∈ (NY.erase a0).erase w := Finset.mem_erase.mpr ⟨hyw, Finset.mem_erase.mpr ⟨hya, hy⟩⟩
                  rw [hw12_eq, Finset.mem_insert, Finset.mem_singleton] at hy_e
                  rcases hy_e with rfl | rfl
                  · exact Or.inr (Or.inr (Or.inl rfl))
                  · exact Or.inr (Or.inr (Or.inr rfl))
            have htry_v0_r3 : ∀ (x : V) (hxNY : x ∈ NY) (hxr3 : G.Adj x r3) (hxa : x ∈ A ∨ r3 ∈ A)
                (h1 : x = r1 ∨ G.Adj x r1 ∨ G.Adj r3 r1) (h2 : x = r2 ∨ G.Adj x r2 ∨ G.Adj r3 r2),
                ∃ DY : Finset V, DY ⊆ Y ∧ DY.card ≤ 3 ∧ IsConnectedSet G DY ∧
                  (DY ∩ A).Nonempty ∧ ∀ y ∈ Y, y ∈ DY ∨ ∃ d ∈ DY, G.Adj d y := fun x hxNY hxr3 hxa h1 h2 => by
              have hvx := (G.mem_neighborFinset v0 x).mp (Finset.mem_inter.mp hxNY).1
              let D := insert r3 (insert x D0)
              have hDc : D.card ≤ 3 := by
                dsimp only [D, D0]; have ha := Finset.card_insert_le r3 (insert x {v0})
                have hb := Finset.card_insert_le x {v0}; rw [Finset.card_singleton] at hb; omega
              have hDA : (D ∩ A).Nonempty := by
                rcases hxa with hxA | hrA
                · exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hxA⟩⟩
                · exact ⟨r3, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hrA⟩⟩
              refine ⟨D, Finset.insert_subset hr3Y (Finset.insert_subset (Finset.mem_inter.mp hxNY).2 hD0_sub), hDc,
                isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_singleton_self _) hvx.symm)
                  (Finset.mem_insert_self _ _) hxr3.symm, hDA, fun y hy => ?_⟩
              rcases hcov_base y hy with hyD | hyN | hyR
              · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyD))
              · exact Or.inr ⟨v0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
                  (G.mem_neighborFinset v0 y).mp (Finset.mem_inter.mp hyN).1⟩
              · rcases hR0_cases y hyR with rfl | rfl | rfl
                · rcases h1 with rfl | hxr | hr3r
                  · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                  · exact Or.inr ⟨x, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hxr⟩
                  · exact Or.inr ⟨r3, Finset.mem_insert_self _ _, hr3r⟩
                · rcases h2 with rfl | hxr | hr3r
                  · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                  · exact Or.inr ⟨x, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hxr⟩
                  · exact Or.inr ⟨r3, Finset.mem_insert_self _ _, hr3r⟩
                · exact Or.inl (Finset.mem_insert_self _ _)
            have htry_3set : ∀ (p q t : V) (hpY : p ∈ Y) (hqY : q ∈ Y) (htY : t ∈ Y)
                (hpq : G.Adj p q) (hqt : G.Adj q t) (hA : p ∈ A ∨ q ∈ A ∨ t ∈ A)
                (hcov : ∀ y ∈ Y, y = p ∨ y = q ∨ y = t ∨ G.Adj p y ∨ G.Adj q y ∨ G.Adj t y),
                ∃ DY : Finset V, DY ⊆ Y ∧ DY.card ≤ 3 ∧ IsConnectedSet G DY ∧
                  (DY ∩ A).Nonempty ∧ ∀ y ∈ Y, y ∈ DY ∨ ∃ d ∈ DY, G.Adj d y :=
                fun p q t hpY hqY htY hpq hqt hA hcov => by
              let D := insert t (insert q ({p} : Finset V))
              have hDc : D.card ≤ 3 := by
                dsimp only [D]; have ha := Finset.card_insert_le t (insert q {p})
                have hb := Finset.card_insert_le q {p}; rw [Finset.card_singleton] at hb; omega
              have hDA : (D ∩ A).Nonempty := by
                rcases hA with ha | hb | hc
                · exact ⟨p, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), ha⟩⟩
                · exact ⟨q, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hb⟩⟩
                · exact ⟨t, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hc⟩⟩
              refine ⟨D, Finset.insert_subset htY (Finset.insert_subset hqY (Finset.singleton_subset_iff.mpr hpY)), hDc,
                isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G (isConnectedSet_singleton_nc10 G p)
                  (Finset.mem_singleton_self _) hpq.symm) (Finset.mem_insert_self _ _) hqt.symm, hDA, fun y hy => ?_⟩
              rcases hcov y hy with rfl | rfl | rfl | hp | hq | ht
              · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
              · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              · exact Or.inl (Finset.mem_insert_self _ _)
              · exact Or.inr ⟨p, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hp⟩
              · exact Or.inr ⟨q, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hq⟩
              · exact Or.inr ⟨t, Finset.mem_insert_self _ _, ht⟩
            have hr3_sub4 : G.neighborFinset r3 ∩ Y ⊆ {w1, w2, r1, r2} := fun u hu => by
              obtain ⟨hsub3, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r3 hr3R0
              have hur3 := (G.mem_neighborFinset r3 u).mp (Finset.mem_inter.mp hu).1
              rcases Finset.mem_union.mp (hsub3 hu) with h | h
              · have he := Finset.mem_erase.mp h
                rcases hR0_cases u he.2 with rfl | rfl | rfl
                · simp
                · simp
                · exact absurd rfl he.1
              · rcases hNY_cases u (Finset.mem_filter.mp h).1 with rfl | rfl | rfl | rfl
                · exact absurd hur3.symm ha0r3
                · exact absurd hur3.symm hwr3
                · simp
                · simp
            by_cases hr3nA : r3 ∉ A
            · have hr3_all4 : G.neighborFinset r3 ∩ Y = {w1, w2, r1, r2} := by
                refine Finset.eq_of_subset_of_card_le hr3_sub4 ?_
                have hc4 : ({w1, w2, r1, r2} : Finset V).card ≤ 4 := by
                  have h1 := Finset.card_insert_le w1 {w2, r1, r2}; have h2 := Finset.card_insert_le w2 {r1, r2}
                  have h3 := Finset.card_insert_le r1 {r2}; rw [Finset.card_singleton] at h3; omega
                exact hc4.trans (hYdeg4 r3 hr3Y hr3nA)
              have h3w1 : G.Adj r3 w1 := (G.mem_neighborFinset r3 w1).mp (Finset.mem_inter.mp (hr3_all4.symm ▸ (by simp : _ ∈ ({w1, w2, r1, r2} : Finset V)))).1
              have h3w2 : G.Adj r3 w2 := (G.mem_neighborFinset r3 w2).mp (Finset.mem_inter.mp (hr3_all4.symm ▸ (by simp : _ ∈ ({w1, w2, r1, r2} : Finset V)))).1
              have h3r1 : G.Adj r3 r1 := (G.mem_neighborFinset r3 r1).mp (Finset.mem_inter.mp (hr3_all4.symm ▸ (by simp : _ ∈ ({w1, w2, r1, r2} : Finset V)))).1
              have h3r2 : G.Adj r3 r2 := (G.mem_neighborFinset r3 r2).mp (Finset.mem_inter.mp (hr3_all4.symm ▸ (by simp : _ ∈ ({w1, w2, r1, r2} : Finset V)))).1
              have hcov_a0_r_r3 : ∀ (r : V), r ∈ Y → G.Adj a0 r → G.Adj r r3 → G.Adj r w →
                  ∃ DY : Finset V, DY ⊆ Y ∧ DY.card ≤ 3 ∧ IsConnectedSet G DY ∧
                    (DY ∩ A).Nonempty ∧ ∀ y ∈ Y, y ∈ DY ∨ ∃ d ∈ DY, G.Adj d y := fun r hrY har hr3 hrw =>
                htry_3set a0 r r3 ha0Y hrY hr3Y har hr3 (Or.inl ha0A) (fun y hy => by
                  rcases hcov_base y hy with hyD | hyN | hyR
                  · rw [Finset.mem_singleton.mp hyD]; exact Or.inr (Or.inr (Or.inr (Or.inl ha0v0)))
                  · rcases hNY_cases y hyN with rfl | rfl | rfl | rfl
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hrw))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3w1))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3w2))))
                  · rcases hR0_cases y hyR with rfl | rfl | rfl
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3r1))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3r2))))
                    · exact Or.inr (Or.inr (Or.inl rfl)))
              by_cases ha0r1 : G.Adj a0 r1
              · exact hcov_a0_r_r3 r1 hr1Y ha0r1 h3r1.symm hwr1.symm
              · by_cases ha0r2 : G.Adj a0 r2
                · exact hcov_a0_r_r3 r2 hr2Y ha0r2 h3r2.symm hwr2.symm
                · have ha0_sub : (G.neighborFinset a0 ∩ Y).erase v0 ⊆ {w, w1, w2} := fun u hu => by
                    have hu1 := Finset.mem_erase.mp hu
                    have ha0u := (G.mem_neighborFinset a0 u).mp (Finset.mem_inter.mp hu1.2).1
                    rcases hcov_base u (Finset.mem_inter.mp hu1.2).2 with huD | huN | huR
                    · exact absurd (Finset.mem_singleton.mp huD) hu1.1
                    · rcases hNY_cases u huN with h | h | h | h
                      · exact absurd (h ▸ ha0u) (G.loopless.irrefl a0)
                      · simp [h]
                      · simp [h]
                      · simp [h]
                    · rcases hR0_cases u huR with rfl | rfl | rfl
                      · exact absurd ha0u ha0r1
                      · exact absurd ha0u ha0r2
                      · exact absurd ha0u ha0r3
                  have hcov_w12_r3 : ∀ (x : V), x ∈ NY → x ∈ Y → G.Adj a0 x → G.Adj r3 x → (G.Adj a0 w ∨ G.Adj w x) →
                      ∃ DY : Finset V, DY ⊆ Y ∧ DY.card ≤ 3 ∧ IsConnectedSet G DY ∧
                        (DY ∩ A).Nonempty ∧ ∀ y ∈ Y, y ∈ DY ∨ ∃ d ∈ DY, G.Adj d y := fun x _ hxY hax hx3 hwx =>
                    htry_3set a0 x r3 ha0Y hxY hr3Y hax hx3.symm (Or.inl ha0A) (fun y hy => by
                      rcases hcov_base y hy with hyD | hyN | hyR
                      · rw [Finset.mem_singleton.mp hyD]; exact Or.inr (Or.inr (Or.inr (Or.inl ha0v0)))
                      · rcases hNY_cases y hyN with rfl | rfl | rfl | rfl
                        · exact Or.inl rfl
                        · rcases hwx with haw | hwx'
                          · exact Or.inr (Or.inr (Or.inr (Or.inl haw)))
                          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwx'.symm))))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3w1))))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3w2))))
                      · rcases hR0_cases y hyR with rfl | rfl | rfl
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3r1))))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3r2))))
                        · exact Or.inr (Or.inr (Or.inl rfl)))
                  by_cases ha0w : G.Adj a0 w
                  · have hhit_w12 : G.Adj a0 w1 ∨ G.Adj a0 w2 := by
                      by_contra hno; push Not at hno
                      have hs : (G.neighborFinset a0 ∩ Y).erase v0 ⊆ {w} := fun u hu => by
                        have := ha0_sub hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                        rcases this with h | h | h
                        · exact h ▸ Finset.mem_singleton_self _
                        · exact absurd (h ▸ (G.mem_neighborFinset a0 u).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hu).2).1) hno.1
                        · exact absurd (h ▸ (G.mem_neighborFinset a0 u).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hu).2).1) hno.2
                      have hc := Finset.card_le_card hs
                      rw [Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a0 v0).mpr ha0v0, hv0Y⟩),
                          ha0_deg3] at hc; omega
                    rcases hhit_w12 with haw1 | haw2
                    · exact hcov_w12_r3 w1 hw1NY hw1Y haw1 h3w1 (Or.inl ha0w)
                    · exact hcov_w12_r3 w2 hw2NY hw2Y haw2 h3w2 (Or.inl ha0w)
                  · have ha0_eq2 : (G.neighborFinset a0 ∩ Y).erase v0 ⊆ {w1, w2} := fun u hu => by
                      have := ha0_sub hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                      rcases this with h | h | h
                      · exact absurd (h ▸ (G.mem_neighborFinset a0 u).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hu).2).1) ha0w
                      · simp [h]
                      · simp [h]
                    have heq2 : (G.neighborFinset a0 ∩ Y).erase v0 = {w1, w2} :=
                      Finset.eq_of_subset_of_card_le ha0_eq2 (by
                        rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hne_w12), Finset.card_singleton,
                            Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a0 v0).mpr ha0v0, hv0Y⟩), ha0_deg3])
                    have haw1 : G.Adj a0 w1 := (G.mem_neighborFinset a0 w1).mp
                      (Finset.mem_inter.mp (Finset.mem_erase.mp (heq2 ▸ Finset.mem_insert_self _ _)).2).1
                    have haw2 : G.Adj a0 w2 := (G.mem_neighborFinset a0 w2).mp
                      (Finset.mem_inter.mp (Finset.mem_erase.mp (heq2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2).1
                    by_cases hww1 : G.Adj w w1
                    · exact hcov_w12_r3 w1 hw1NY hw1Y haw1 h3w1 (Or.inr hww1)
                    · by_cases hww2 : G.Adj w w2
                      · exact hcov_w12_r3 w2 hw2NY hw2Y haw2 h3w2 (Or.inr hww2)
                      · have hw_sub : G.neighborFinset w ∩ Y ⊆ {v0, r1, r2} := fun u hu => by
                          have hwu := (G.mem_neighborFinset w u).mp (Finset.mem_inter.mp hu).1
                          rcases hcov_base u (Finset.mem_inter.mp hu).2 with huD | huN | huR
                          · rw [Finset.mem_singleton.mp huD]; simp
                          · rcases hNY_cases u huN with h | h | h | h
                            · exact absurd (h ▸ hwu).symm ha0w
                            · exact absurd (h ▸ hwu) (G.loopless.irrefl w)
                            · exact absurd (h ▸ hwu) hww1
                            · exact absurd (h ▸ hwu) hww2
                          · rcases hR0_cases u huR with rfl | rfl | rfl
                            · simp
                            · simp
                            · exact absurd hwu hwr3
                        have hw_deg3 : (G.neighborFinset w ∩ Y).card = 3 := by
                          have hc := Finset.card_le_card hw_sub
                          have hc3 : ({v0, r1, r2} : Finset V).card ≤ 3 := by
                            have ha := Finset.card_insert_le v0 {r1, r2}; have hb := Finset.card_insert_le r1 {r2}
                            rw [Finset.card_singleton] at hb; omega
                          have := hYint w hwY; omega
                        have hwA : w ∈ A := by by_contra hno; have := hYdeg4 w hwY hno; omega
                        exact htry_3set v0 w r1 hv0Y hwY hr1Y hvw hwr1 (Or.inr (Or.inl hwA)) (fun y hy => by
                          rcases hcov_base y hy with hyD | hyN | hyR
                          · rw [Finset.mem_singleton.mp hyD]; exact Or.inl rfl
                          · exact Or.inr (Or.inr (Or.inr (Or.inl ((G.mem_neighborFinset v0 y).mp (Finset.mem_inter.mp hyN).1))))
                          · rcases hR0_cases y hyR with rfl | rfl | rfl
                            · exact Or.inr (Or.inr (Or.inl rfl))
                            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwr2))))
                            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3r1.symm)))))
            · have hr3A : r3 ∈ A := by push Not at hr3nA; exact hr3nA
              by_cases h3both : G.Adj r3 r1 ∧ G.Adj r3 r2
              · have hhit_w12 : G.Adj r3 w1 ∨ G.Adj r3 w2 := by
                  by_contra hno; push Not at hno
                  have hs : G.neighborFinset r3 ∩ Y ⊆ {r1, r2} := fun u hu => by
                    have := hr3_sub4 hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                    rcases this with h | h | h | h
                    · exact absurd ((G.mem_neighborFinset r3 w1).mp (Finset.mem_inter.mp (h ▸ hu)).1) hno.1
                    · exact absurd ((G.mem_neighborFinset r3 w2).mp (Finset.mem_inter.mp (h ▸ hu)).1) hno.2
                    · simp [h]
                    · simp [h]
                  have hc := Finset.card_le_card hs
                  have hc2 : ({r1, r2} : Finset V).card ≤ 2 := by
                    have := Finset.card_insert_le r1 {r2}; rw [Finset.card_singleton] at this; omega
                  have := hYint r3 hr3Y; omega
                rcases hhit_w12 with h3w1 | h3w2
                · exact htry_v0_r3 w1 hw1NY h3w1.symm (Or.inr hr3A) (Or.inr (Or.inr h3both.1)) (Or.inr (Or.inr h3both.2))
                · exact htry_v0_r3 w2 hw2NY h3w2.symm (Or.inr hr3A) (Or.inr (Or.inr h3both.1)) (Or.inr (Or.inr h3both.2))
              · have hmiss_aux : ∀ (r_hit r_miss : V), r_hit ∈ R0 → r_miss ∈ R0 → r_hit ≠ r_miss →
                    (r_hit = r1 ∧ r_miss = r2 ∨ r_hit = r2 ∧ r_miss = r1) →
                    G.Adj w r_hit → G.Adj w r_miss → ¬ G.Adj a0 r3 →
                    G.Adj r3 r_hit → ¬ G.Adj r3 r_miss →
                    ∃ DY : Finset V, DY ⊆ Y ∧ DY.card ≤ 3 ∧ IsConnectedSet G DY ∧
                      (DY ∩ A).Nonempty ∧ ∀ y ∈ Y, y ∈ DY ∨ ∃ d ∈ DY, G.Adj d y :=
                    fun r_hit r_miss hr_hitR0 hr_missR0 hne_hm hhm hwr_h hwr_m ha03 h3h h3m => by
                  have hr_hitY := (Finset.mem_filter.mp hr_hitR0).1
                  have hr_missY := (Finset.mem_filter.mp hr_missR0).1
                  have hR0_hm : ∀ y ∈ R0, y = r_hit ∨ y = r_miss ∨ y = r3 := fun y hy => by
                    rcases hR0_cases y hy with h | h | h <;>
                      rcases hhm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h, h1, h2]
                  have hsub3_miss : G.neighborFinset r3 ∩ Y ⊆ {w1, w2, r_hit} := fun u hu => by
                    have := hr3_sub4 hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                    rcases hhm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases this with h | h | h | h <;> have hu' := h ▸ hu
                    · simp [h]
                    · simp [h]
                    · simp [h]
                    · exact absurd ((G.mem_neighborFinset r3 r_miss).mp (Finset.mem_inter.mp hu').1) h3m
                    · simp [h]
                    · simp [h]
                    · exact absurd ((G.mem_neighborFinset r3 r_miss).mp (Finset.mem_inter.mp hu').1) h3m
                    · simp [h]
                  have heq3_miss : G.neighborFinset r3 ∩ Y = {w1, w2, r_hit} :=
                    Finset.eq_of_subset_of_card_le hsub3_miss (by
                      have hc3 : ({w1, w2, r_hit} : Finset V).card ≤ 3 := by
                        have ha := Finset.card_insert_le w1 {w2, r_hit}; have hb := Finset.card_insert_le w2 {r_hit}
                        rw [Finset.card_singleton] at hb; omega
                      exact hc3.trans (hYint r3 hr3Y))
                  have h3w1 : G.Adj r3 w1 := (G.mem_neighborFinset r3 w1).mp (Finset.mem_inter.mp (heq3_miss.symm ▸ (by simp : _ ∈ ({w1, w2, r_hit} : Finset V)))).1
                  have h3w2 : G.Adj r3 w2 := (G.mem_neighborFinset r3 w2).mp (Finset.mem_inter.mp (heq3_miss.symm ▸ (by simp : _ ∈ ({w1, w2, r_hit} : Finset V)))).1
                  by_cases hw1m' : G.Adj w1 r_miss
                  · rcases hhm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact htry_v0_r3 w1 hw1NY h3w1.symm (Or.inr hr3A) (Or.inr (Or.inr h3h)) (Or.inr (Or.inl hw1m'))
                    · exact htry_v0_r3 w1 hw1NY h3w1.symm (Or.inr hr3A) (Or.inr (Or.inl hw1m')) (Or.inr (Or.inr h3h))
                  · by_cases hw2m' : G.Adj w2 r_miss
                    · rcases hhm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · exact htry_v0_r3 w2 hw2NY h3w2.symm (Or.inr hr3A) (Or.inr (Or.inr h3h)) (Or.inr (Or.inl hw2m'))
                      · exact htry_v0_r3 w2 hw2NY h3w2.symm (Or.inr hr3A) (Or.inr (Or.inl hw2m')) (Or.inr (Or.inr h3h))
                    · have hsub_m : G.neighborFinset r_miss ∩ Y ⊆ {w, a0, r_hit} := fun u hu => by
                        obtain ⟨hsubm, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r_miss hr_missR0
                        have hmu := (G.mem_neighborFinset r_miss u).mp (Finset.mem_inter.mp hu).1
                        rcases Finset.mem_union.mp (hsubm hu) with h | h
                        · have he := Finset.mem_erase.mp h
                          rcases hR0_hm u he.2 with rfl | rfl | rfl
                          · simp
                          · exact absurd rfl he.1
                          · exact absurd hmu.symm h3m
                        · rcases hNY_cases u (Finset.mem_filter.mp h).1 with rfl | rfl | rfl | rfl
                          · simp
                          · simp
                          · exact absurd hmu.symm hw1m'
                          · exact absurd hmu.symm hw2m'
                      have heq_m : G.neighborFinset r_miss ∩ Y = {w, a0, r_hit} :=
                        Finset.eq_of_subset_of_card_le hsub_m (by
                          have hc3 : ({w, a0, r_hit} : Finset V).card ≤ 3 := by
                            have ha := Finset.card_insert_le w {a0, r_hit}; have hb := Finset.card_insert_le a0 {r_hit}
                            rw [Finset.card_singleton] at hb; omega
                          exact hc3.trans (hYint r_miss hr_missY))
                      have hma0 : G.Adj a0 r_miss := ((G.mem_neighborFinset r_miss a0).mp (Finset.mem_inter.mp (heq_m.symm ▸ (by simp : _ ∈ ({w, a0, r_hit} : Finset V)))).1).symm
                      have hmrh : G.Adj r_hit r_miss := ((G.mem_neighborFinset r_miss r_hit).mp (Finset.mem_inter.mp (heq_m.symm ▸ (by simp : _ ∈ ({w, a0, r_hit} : Finset V)))).1).symm
                      have hcov_w_rh_r3 : ∀ (hc : G.Adj a0 w ∨ G.Adj a0 r_hit),
                          ∃ DY : Finset V, DY ⊆ Y ∧ DY.card ≤ 3 ∧ IsConnectedSet G DY ∧
                            (DY ∩ A).Nonempty ∧ ∀ y ∈ Y, y ∈ DY ∨ ∃ d ∈ DY, G.Adj d y := fun hc =>
                        htry_3set w r_hit r3 hwY hr_hitY hr3Y hwr_h h3h.symm (Or.inr (Or.inr hr3A)) (fun y hy => by
                          rcases hcov_base y hy with hyD | hyN | hyR
                          · rw [Finset.mem_singleton.mp hyD]; exact Or.inr (Or.inr (Or.inr (Or.inl hvw.symm)))
                          · rcases hNY_cases y hyN with rfl | rfl | rfl | rfl
                            · rcases hc with haw | har
                              · exact Or.inr (Or.inr (Or.inr (Or.inl haw.symm)))
                              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl har.symm))))
                            · exact Or.inl rfl
                            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3w1))))
                            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3w2))))
                          · rcases hR0_hm y hyR with rfl | rfl | rfl
                            · exact Or.inr (Or.inl rfl)
                            · exact Or.inr (Or.inr (Or.inr (Or.inl hwr_m)))
                            · exact Or.inr (Or.inr (Or.inl rfl)))
                      by_cases ha0w : G.Adj a0 w
                      · exact hcov_w_rh_r3 (Or.inl ha0w)
                      · by_cases ha0rh : G.Adj a0 r_hit
                        · exact hcov_w_rh_r3 (Or.inr ha0rh)
                        · have ha0_sub' : (G.neighborFinset a0 ∩ Y).erase v0 ⊆ {r_miss, w1, w2} := fun u hu => by
                            have hu1 := Finset.mem_erase.mp hu
                            have ha0u := (G.mem_neighborFinset a0 u).mp (Finset.mem_inter.mp hu1.2).1
                            rcases hcov_base u (Finset.mem_inter.mp hu1.2).2 with huD | huN | huR
                            · exact absurd (Finset.mem_singleton.mp huD) hu1.1
                            · rcases hNY_cases u huN with h | h | h | h
                              · exact absurd (h ▸ ha0u) (G.loopless.irrefl a0)
                              · exact absurd (h ▸ ha0u) ha0w
                              · simp [h]
                              · simp [h]
                            · rcases hR0_hm u huR with rfl | rfl | rfl
                              · exact absurd ha0u ha0rh
                              · simp
                              · exact absurd ha0u ha03
                          have hhit_w12 : G.Adj a0 w1 ∨ G.Adj a0 w2 := by
                            by_contra hno; push Not at hno
                            have hs : (G.neighborFinset a0 ∩ Y).erase v0 ⊆ {r_miss} := fun u hu => by
                              have := ha0_sub' hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                              rcases this with h | h | h
                              · exact h ▸ Finset.mem_singleton_self _
                              · exact absurd (h ▸ (G.mem_neighborFinset a0 u).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hu).2).1) hno.1
                              · exact absurd (h ▸ (G.mem_neighborFinset a0 u).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hu).2).1) hno.2
                            have hc := Finset.card_le_card hs
                            rw [Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a0 v0).mpr ha0v0, hv0Y⟩),
                                ha0_deg3] at hc; omega
                          have hsolve_xy : ∀ (x z : V), x ∈ NY → z ∈ NY → x ∈ Y → z ∈ Y →
                              G.Adj v0 x → G.Adj v0 z → G.Adj r3 x → G.Adj r3 z → G.Adj a0 x →
                              (x = w1 ∧ z = w2 ∨ x = w2 ∧ z = w1) →
                              ∃ DY : Finset V, DY ⊆ Y ∧ DY.card ≤ 3 ∧ IsConnectedSet G DY ∧
                                (DY ∩ A).Nonempty ∧ ∀ u ∈ Y, u ∈ DY ∨ ∃ d ∈ DY, G.Adj d u :=
                              fun x z _ _ hxY hzY hvx hvz h3x h3z hax hxz => by
                            have hNY_xz : ∀ u ∈ NY, u = a0 ∨ u = w ∨ u = x ∨ u = z := fun u hu => by
                              rcases hNY_cases u hu with rfl | rfl | rfl | rfl <;>
                                rcases hxz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
                            by_cases hwx : G.Adj w x
                            · exact htry_3set w x r3 hwY hxY hr3Y hwx h3x.symm (Or.inr (Or.inr hr3A)) (fun u hu => by
                                rcases hcov_base u hu with huD | huN | huR
                                · rw [Finset.mem_singleton.mp huD]; exact Or.inr (Or.inr (Or.inr (Or.inl hvw.symm)))
                                · rcases hNY_xz u huN with rfl | rfl | rfl | rfl
                                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hax.symm))))
                                  · exact Or.inl rfl
                                  · exact Or.inr (Or.inl rfl)
                                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3z))))
                                · rcases hR0_hm u huR with rfl | rfl | rfl
                                  · exact Or.inr (Or.inr (Or.inr (Or.inl hwr_h)))
                                  · exact Or.inr (Or.inr (Or.inr (Or.inl hwr_m)))
                                  · exact Or.inr (Or.inr (Or.inl rfl)))
                            · by_cases hxr_h : G.Adj x r_hit
                              · exact htry_3set v0 a0 x hv0Y ha0Y hxY ha0v0.symm hax (Or.inr (Or.inl ha0A)) (fun u hu => by
                                  rcases hcov_base u hu with huD | huN | huR
                                  · rw [Finset.mem_singleton.mp huD]; exact Or.inl rfl
                                  · exact Or.inr (Or.inr (Or.inr (Or.inl ((G.mem_neighborFinset v0 u).mp (Finset.mem_inter.mp huN).1))))
                                  · rcases hR0_hm u huR with rfl | rfl | rfl
                                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hxr_h))))
                                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hma0))))
                                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3x.symm)))))
                              · by_cases hrhA : r_hit ∈ A
                                · exact htry_3set v0 w r_hit hv0Y hwY hr_hitY hvw hwr_h (Or.inr (Or.inr hrhA)) (fun u hu => by
                                    rcases hcov_base u hu with huD | huN | huR
                                    · rw [Finset.mem_singleton.mp huD]; exact Or.inl rfl
                                    · exact Or.inr (Or.inr (Or.inr (Or.inl ((G.mem_neighborFinset v0 u).mp (Finset.mem_inter.mp huN).1))))
                                    · rcases hR0_hm u huR with rfl | rfl | rfl
                                      · exact Or.inr (Or.inr (Or.inl rfl))
                                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwr_m))))
                                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3h.symm)))))
                                · have hrh_ge4 : 4 ≤ (G.neighborFinset r_hit ∩ Y).card := hYdeg4 r_hit hr_hitY hrhA
                                  have hrh_sub : G.neighborFinset r_hit ∩ Y ⊆ {w, r_miss, r3, z} := fun u hu => by
                                    have hru := (G.mem_neighborFinset r_hit u).mp (Finset.mem_inter.mp hu).1
                                    rcases hcov_base u (Finset.mem_inter.mp hu).2 with huD | huN | huR
                                    · exact absurd (Finset.mem_singleton.mp huD) (fun h => (Finset.mem_filter.mp hr_hitR0).2.2 v0 (Finset.mem_singleton_self _) (h ▸ hru).symm)
                                    · rcases hNY_xz u huN with rfl | rfl | rfl | rfl
                                      · exact absurd hru.symm ha0rh
                                      · simp
                                      · exact absurd hru.symm hxr_h
                                      · simp
                                    · rcases hR0_hm u huR with h | h | h
                                      · exact absurd (h ▸ hru) (G.loopless.irrefl r_hit)
                                      · simp [h]
                                      · simp [h]
                                  have hrh_eq4 : G.neighborFinset r_hit ∩ Y = {w, r_miss, r3, z} :=
                                    Finset.eq_of_subset_of_card_le hrh_sub (by
                                      have hc4 : ({w, r_miss, r3, z} : Finset V).card ≤ 4 := by
                                        have ha := Finset.card_insert_le w {r_miss, r3, z}
                                        have hb := Finset.card_insert_le r_miss {r3, z}
                                        have hc := Finset.card_insert_le r3 {z}; rw [Finset.card_singleton] at hc; omega
                                      exact hc4.trans hrh_ge4)
                                  have hrhz : G.Adj r_hit z := (G.mem_neighborFinset r_hit z).mp (Finset.mem_inter.mp (hrh_eq4.symm ▸ (by simp : _ ∈ ({w, r_miss, r3, z} : Finset V)))).1
                                  exact htry_3set a0 r_miss r_hit ha0Y hr_missY hr_hitY hma0 hmrh.symm (Or.inl ha0A) (fun u hu => by
                                    rcases hcov_base u hu with huD | huN | huR
                                    · rw [Finset.mem_singleton.mp huD]; exact Or.inr (Or.inr (Or.inr (Or.inl ha0v0)))
                                    · rcases hNY_xz u huN with rfl | rfl | rfl | rfl
                                      · exact Or.inl rfl
                                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwr_m.symm))))
                                      · exact Or.inr (Or.inr (Or.inr (Or.inl hax)))
                                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hrhz))))
                                    · rcases hR0_hm u huR with rfl | rfl | rfl
                                      · exact Or.inr (Or.inr (Or.inl rfl))
                                      · exact Or.inr (Or.inl rfl)
                                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3h.symm)))))
                          rcases hhit_w12 with haw1 | haw2
                          · exact hsolve_xy w1 w2 hw1NY hw2NY hw1Y hw2Y hvw1 hvw2 h3w1 h3w2 haw1 (Or.inl ⟨rfl, rfl⟩)
                          · exact hsolve_xy w2 w1 hw2NY hw1NY hw2Y hw1Y hvw2 hvw1 h3w2 h3w1 haw2 (Or.inr ⟨rfl, rfl⟩)
                by_cases h31 : G.Adj r3 r1
                · have hnot32 : ¬ G.Adj r3 r2 := fun h => h3both ⟨h31, h⟩
                  exact hmiss_aux r1 r2 hr1R0 hr2R0 hne12 (Or.inl ⟨rfl, rfl⟩) hwr1 hwr2 ha0r3 h31 hnot32
                · have h32 : G.Adj r3 r2 := by
                    by_contra hno32
                    have hs : G.neighborFinset r3 ∩ Y ⊆ {w1, w2} := fun u hu => by
                      have := hr3_sub4 hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                      rcases this with h | h | h | h <;> have hu' := h ▸ hu
                      · simp [h]
                      · simp [h]
                      · exact absurd ((G.mem_neighborFinset r3 r1).mp (Finset.mem_inter.mp hu').1) h31
                      · exact absurd ((G.mem_neighborFinset r3 r2).mp (Finset.mem_inter.mp hu').1) hno32
                    have hc := Finset.card_le_card hs
                    have hc2 : ({w1, w2} : Finset V).card ≤ 2 := by
                      have := Finset.card_insert_le w1 {w2}; rw [Finset.card_singleton] at this; omega
                    have := hYint r3 hr3Y; omega
                  exact hmiss_aux r2 r1 hr2R0 hr1R0 hne12.symm (Or.inr ⟨rfl, rfl⟩) hwr2 hwr1 ha0r3 h32 h31
    · push Not at h2hit
      have hw_le1 : ∀ w ∈ NY, (R0.filter (fun r => G.Adj w r)).card ≤ 1 := fun w hw => by have := h2hit w hw; omega
      have hsum_le4 : ∑ w ∈ NY, (R0.filter (fun r => G.Adj w r)).card ≤ 4 := by
        calc ∑ w ∈ NY, (R0.filter (fun r => G.Adj w r)).card
            ≤ ∑ _w ∈ NY, 1 := Finset.sum_le_sum fun w hw => hw_le1 w hw
          _ = NY.card := by simp
          _ = 4 := hNY4e
      have hsum_eq : ∑ w ∈ NY, (R0.filter (fun r => G.Adj w r)).card =
          ∑ r ∈ R0, (NY.filter (fun w => G.Adj w r)).card := by
        simp only [Finset.card_filter]; rw [Finset.sum_comm]
      have hr_ge1 : ∀ r ∈ R0, 1 ≤ (NY.filter (fun w => G.Adj w r)).card := fun r hr => by
        obtain ⟨hsub, hdisj_rn, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r hr
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj_rn, Finset.card_erase_of_mem hr, hR3] at hc
        have := hYint r (Finset.mem_filter.mp hr).1; omega
      have hfull_r : ∀ r ∈ R0, (NY.filter (fun w => G.Adj w r)).card = 1 → ∀ u ∈ R0.erase r, G.Adj r u := by
        intro r hr hr1
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [hr1]; omega : 0 < (NY.filter (fun w => G.Adj w r)).card)
        obtain ⟨hsub, hdisj_rn, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r hr
        have hsub' : G.neighborFinset r ∩ Y ⊆ R0.erase r ∪ {w} := fun u hu => by
          rcases Finset.mem_union.mp (hsub hu) with h | h
          · exact Finset.mem_union_left _ h
          · have heq : NY.filter (fun x => G.Adj x r) = {w} :=
              (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hw)
                (by rw [Finset.card_singleton]; omega)).symm
            exact Finset.mem_union_right _ (heq ▸ h)
        have heq_all : G.neighborFinset r ∩ Y = R0.erase r ∪ {w} := by
          refine Finset.eq_of_subset_of_card_le hsub' ?_
          have hdisj' : Disjoint (R0.erase r) {w} := Finset.disjoint_singleton_right.mpr fun hm =>
            (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).2.2 v0 (Finset.mem_singleton_self _)
              ((G.mem_neighborFinset v0 w).mp (Finset.mem_inter.mp (Finset.mem_filter.mp hw).1).1)
          rw [Finset.card_union_of_disjoint hdisj', Finset.card_singleton, Finset.card_erase_of_mem hr, hR3]
          exact hYint r (Finset.mem_filter.mp hr).1
        intro u hu; exact (G.mem_neighborFinset r u).mp (Finset.mem_inter.mp (heq_all ▸ Finset.mem_union_left _ hu)).1
      by_cases ha0_hit : ∃ r ∈ R0, G.Adj a0 r
      · obtain ⟨r1, hr1R0, ha0r1⟩ := ha0_hit
        have hex_r_all : ∃ r ∈ R0, G.Adj a0 r ∧ ∀ u ∈ R0.erase r, G.Adj r u := by
          by_cases h1eq : (NY.filter (fun w => G.Adj w r1)).card = 1
          · exact ⟨r1, hr1R0, ha0r1, hfull_r r1 hr1R0 h1eq⟩
          · have hr1_ge2 : 2 ≤ (NY.filter (fun w => G.Adj w r1)).card := by have := hr_ge1 r1 hr1R0; omega
            have hR0e_eq1 : ∀ r ∈ R0.erase r1, (NY.filter (fun w => G.Adj w r)).card = 1 := fun r hr => by
              by_contra hne
              have hr_ge2 : 2 ≤ (NY.filter (fun w => G.Adj w r)).card := by have := hr_ge1 r (Finset.mem_erase.mp hr).2; omega
              have hge5 : 5 ≤ ∑ x ∈ R0, (NY.filter (fun w => G.Adj w x)).card := by
                obtain ⟨r_o, hr_o_eq⟩ := Finset.card_eq_one.mp (by
                  rw [Finset.card_erase_of_mem hr, Finset.card_erase_of_mem hr1R0, hR3] : ((R0.erase r1).erase r).card = 1)
                have hr_o_R0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (hr_o_eq ▸ Finset.mem_singleton_self _)).2).2
                rw [← Finset.add_sum_erase R0 _ hr1R0,
                    ← Finset.add_sum_erase (R0.erase r1) _ hr, hr_o_eq, Finset.sum_singleton]
                have := hr_ge1 r_o hr_o_R0; omega
              omega
            obtain ⟨r2, hr2e⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hr1R0, hR3]; omega : 0 < (R0.erase r1).card)
            have hr2R0 := (Finset.mem_erase.mp hr2e).2
            have hr2_all := hfull_r r2 hr2R0 (hR0e_eq1 r2 hr2e)
            obtain ⟨r3, hr3e⟩ := Finset.card_pos.mp (by
              rw [Finset.card_erase_of_mem hr2e, Finset.card_erase_of_mem hr1R0, hR3]; omega : 0 < ((R0.erase r1).erase r2).card)
            have hr3R0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr3e).2).2
            have hr3_all := hfull_r r3 hr3R0 (hR0e_eq1 r3 (Finset.mem_erase.mp hr3e).2)
            refine ⟨r1, hr1R0, ha0r1, fun u hu => ?_⟩
            by_cases hu2 : u = r2
            · exact (hu2 ▸ hr2_all r1 (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr2e).1.symm, hr1R0⟩)).symm
            · have hu_eq : u ∈ (R0.erase r1).erase r2 := Finset.mem_erase.mpr ⟨hu2, hu⟩
              obtain ⟨r3', hr3'_eq⟩ := Finset.card_eq_one.mp (by
                rw [Finset.card_erase_of_mem hr2e, Finset.card_erase_of_mem hr1R0, hR3] : ((R0.erase r1).erase r2).card = 1)
              have hur3 : u = r3 := by
                have hu1 : u = r3' := Finset.mem_singleton.mp (hr3'_eq ▸ hu_eq)
                have h31 : r3 = r3' := Finset.mem_singleton.mp (hr3'_eq ▸ hr3e)
                exact hu1.trans h31.symm
              exact (hur3 ▸ hr3_all r1 (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hr3e).2).1.symm, hr1R0⟩)).symm
        obtain ⟨r_a, hr_aR0, ha0ra, hra_all⟩ := hex_r_all
        let D := insert r_a (insert a0 D0)
        have hDc : D.card ≤ 3 := by
          dsimp only [D, D0]; have h1 := Finset.card_insert_le r_a (insert a0 {v0})
          have h2 := Finset.card_insert_le a0 {v0}; rw [Finset.card_singleton] at h2; omega
        refine ⟨D, Finset.insert_subset (Finset.mem_filter.mp hr_aR0).1 (Finset.insert_subset ha0Y hD0_sub), hDc,
          isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_singleton_self _) ha0v0)
            (Finset.mem_insert_self _ _) ha0ra.symm,
          ⟨a0, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ha0A⟩⟩, fun y hy => ?_⟩
        rcases hcov_base y hy with hyD | hyN | hyR
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyD))
        · exact Or.inr ⟨v0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
            (G.mem_neighborFinset v0 y).mp (Finset.mem_inter.mp hyN).1⟩
        · by_cases hyra : y = r_a
          · exact Or.inl (hyra ▸ Finset.mem_insert_self _ _)
          · exact Or.inr ⟨r_a, Finset.mem_insert_self _ _, hra_all y (Finset.mem_erase.mpr ⟨hyra, hyR⟩)⟩
      · push Not at ha0_hit
        have hsum_le3 : ∑ r ∈ R0, (NY.filter (fun w => G.Adj w r)).card ≤ 3 := by
          rw [← hsum_eq]
          have hzero_a0 : (R0.filter (fun r => G.Adj a0 r)).card = 0 :=
            Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r hr => ha0_hit r hr)
          rw [← Finset.add_sum_erase NY _ ha0NY, hzero_a0, zero_add]
          calc ∑ w ∈ NY.erase a0, (R0.filter (fun r => G.Adj w r)).card
              ≤ ∑ _w ∈ NY.erase a0, 1 := Finset.sum_le_sum fun w hw => hw_le1 w (Finset.mem_erase.mp hw).2
            _ = (NY.erase a0).card := by simp
            _ = 3 := by rw [Finset.card_erase_of_mem ha0NY, hNY4e]
        have hall_eq1 : ∀ r ∈ R0, (NY.filter (fun w => G.Adj w r)).card = 1 := fun r hr => by
          by_contra hne
          have hr_ge2 : 2 ≤ (NY.filter (fun w => G.Adj w r)).card := by have := hr_ge1 r hr; omega
          have hge4 : 4 ≤ ∑ x ∈ R0, (NY.filter (fun w => G.Adj w x)).card := by
            have h1 : ∑ x ∈ R0.erase r, 1 ≤ ∑ x ∈ R0.erase r, (NY.filter (fun w => G.Adj w x)).card :=
              Finset.sum_le_sum fun x hx => hr_ge1 x (Finset.mem_erase.mp hx).2
            rw [Finset.sum_const, Finset.card_erase_of_mem hr, hR3, smul_eq_mul, mul_one] at h1
            rw [← Finset.add_sum_erase R0 _ hr]; omega
          omega
        obtain ⟨r1, hr1R0⟩ := Finset.card_pos.mp (by omega : 0 < R0.card)
        have hr1Y := (Finset.mem_filter.mp hr1R0).1
        have hr1_all := hfull_r r1 hr1R0 (hall_eq1 r1 hr1R0)
        obtain ⟨w1, hw1⟩ := Finset.card_pos.mp (by rw [hall_eq1 r1 hr1R0]; omega : 0 < (NY.filter (fun w => G.Adj w r1)).card)
        have hw1NY := (Finset.mem_filter.mp hw1).1
        have hw1r1 := (Finset.mem_filter.mp hw1).2
        have hw1Y := (Finset.mem_inter.mp hw1NY).2
        have hvw1 := (G.mem_neighborFinset v0 w1).mp (Finset.mem_inter.mp hw1NY).1
        have hr1A : r1 ∈ A := by
          by_contra hno
          obtain ⟨hsub1, hdisj_rn, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r1 hr1R0
          have hc := Finset.card_le_card hsub1
          rw [Finset.card_union_of_disjoint hdisj_rn, Finset.card_erase_of_mem hr1R0, hR3, hall_eq1 r1 hr1R0] at hc
          have := hYdeg4 r1 hr1Y hno; omega
        let D := insert r1 (insert w1 D0)
        have hDc : D.card ≤ 3 := by
          dsimp only [D, D0]; have h1 := Finset.card_insert_le r1 (insert w1 {v0})
          have h2 := Finset.card_insert_le w1 {v0}; rw [Finset.card_singleton] at h2; omega
        refine ⟨D, Finset.insert_subset hr1Y (Finset.insert_subset hw1Y hD0_sub), hDc,
          isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_singleton_self _) hvw1.symm)
            (Finset.mem_insert_self _ _) hw1r1.symm,
          ⟨r1, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hr1A⟩⟩, fun y hy => ?_⟩
        rcases hcov_base y hy with hyD | hyN | hyR
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyD))
        · exact Or.inr ⟨v0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
            (G.mem_neighborFinset v0 y).mp (Finset.mem_inter.mp hyN).1⟩
        · by_cases hy1 : y = r1
          · exact Or.inl (hy1 ▸ Finset.mem_insert_self _ _)
          · exact Or.inr ⟨r1, Finset.mem_insert_self _ _, hr1_all y (Finset.mem_erase.mpr ⟨hy1, hyR⟩)⟩

private lemma nc10_Y_single_anchor_all3_b910 (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (hY9 : 9 ≤ Y.card) (hY10 : Y.card ≤ 10)
    (hYconn : (G.induce (Y : Set V)).Connected)
    (hYint : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card)
    (A : Finset V) (hASub : A ⊆ Y)
    (hYdeg4 : ∀ v ∈ Y, v ∉ A → 4 ≤ (G.neighborFinset v ∩ Y).card)
    (a0 v0 : V) (ha0A : a0 ∈ A) (hv0Y : v0 ∈ Y) (hv0nA : v0 ∉ A) (ha0v0 : G.Adj a0 v0) :
    ∃ DY : Finset V, DY ⊆ Y ∧ DY.card ≤ Y.card - 5 ∧ IsConnectedSet G DY ∧
      (DY ∩ A).Nonempty ∧ ∀ y ∈ Y, y ∈ DY ∨ ∃ d ∈ DY, G.Adj d y := by
  classical
  have ha0Y : a0 ∈ Y := hASub ha0A
  have hdeg4_v0 : 4 ≤ (G.neighborFinset v0 ∩ Y).card := hYdeg4 v0 hv0Y hv0nA
  let D0 : Finset V := {v0}
  let NY : Finset V := G.neighborFinset v0 ∩ Y
  let R0 : Finset V := Y.filter (fun y => y ∉ D0 ∧ ∀ x ∈ D0, ¬ G.Adj x y)
  have hD0_sub : D0 ⊆ Y := Finset.singleton_subset_iff.mpr hv0Y
  have hD0_conn : IsConnectedSet G D0 := isConnectedSet_singleton_nc10 G v0
  have ha0NY : a0 ∈ NY := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v0 a0).mpr ha0v0.symm, ha0Y⟩
  have hNY_eq : NY = (Y \ D0).filter (fun w => ∃ x ∈ D0, G.Adj x w) := by
    ext w; simp only [NY, D0, Finset.mem_inter, G.mem_neighborFinset, Finset.mem_filter,
      Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨fun ⟨hadj, hwY⟩ => ⟨⟨hwY, fun h => G.loopless.irrefl v0 (h ▸ hadj)⟩, v0, rfl, hadj⟩,
      fun ⟨⟨hwY, _⟩, _, rfl, hadj⟩ => ⟨hadj, hwY⟩⟩
  have hpart_D0 : 1 + NY.card + R0.card = Y.card := by
    have hdisj1 : Disjoint D0 NY := Finset.disjoint_left.mpr fun x hx h =>
      G.loopless.irrefl v0 ((Finset.mem_singleton.mp hx) ▸ (G.mem_neighborFinset v0 x).mp (Finset.mem_inter.mp h).1)
    have hdisj2 : Disjoint (D0 ∪ NY) R0 := Finset.disjoint_left.mpr fun x hx h => by
      have hR := (Finset.mem_filter.mp h).2
      rcases Finset.mem_union.mp hx with hD | hN
      · exact hR.1 hD
      · exact hR.2 v0 (Finset.mem_singleton_self _) ((G.mem_neighborFinset v0 x).mp (Finset.mem_inter.mp hN).1)
    have hunion : D0 ∪ NY ∪ R0 = Y := by
      ext y; constructor
      · intro h
        rcases Finset.mem_union.mp h with h1 | hR
        · rcases Finset.mem_union.mp h1 with hD | hN
          · exact hD0_sub hD
          · exact (Finset.mem_inter.mp hN).2
        · exact (Finset.mem_filter.mp hR).1
      · intro hy
        by_cases hyv : y = v0
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr hyv))
        · by_cases hadj : G.Adj v0 y
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v0 y).mpr hadj, hy⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, fun h => hyv (Finset.mem_singleton.mp h),
              fun x hx => (Finset.mem_singleton.mp hx).symm ▸ hadj⟩)
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1, Finset.card_singleton] at hc
    exact hc
  have hcov_base : ∀ y ∈ Y, y ∈ D0 ∨ y ∈ NY ∨ y ∈ R0 := fun y hy => by
    by_cases hyv : y = v0
    · exact Or.inl (hyv ▸ Finset.mem_singleton_self _)
    · by_cases hadj : G.Adj v0 y
      · exact Or.inr (Or.inl (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v0 y).mpr hadj, hy⟩))
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hy, fun h => hyv (Finset.mem_singleton.mp h),
          fun x hx => (Finset.mem_singleton.mp hx).symm ▸ hadj⟩))
  have hfinish : ∀ (D : Finset V), D ⊆ Y → (D ∩ A).Nonempty → IsConnectedSet G D → D.card ≤ Y.card - 5 →
      (R : Finset V) → R = Y.filter (fun y => y ∉ D ∧ ∀ x ∈ D, ¬ G.Adj x y) → R.card ≤ Y.card - 5 - D.card →
      ∃ DY : Finset V, DY ⊆ Y ∧ DY.card ≤ Y.card - 5 ∧ IsConnectedSet G DY ∧
        (DY ∩ A).Nonempty ∧ ∀ y ∈ Y, y ∈ DY ∨ ∃ d ∈ DY, G.Adj d y := fun D hDY hDA hDc hDle R hReq hRle => by
    obtain ⟨a, ha⟩ := hDA
    obtain ⟨DY, hDYY, hDDY, _, hDYconn, hDYdom⟩ :=
      extend_cds_budget_nc10 G Y hYconn (Y.card - 5 - D.card) D hDY ⟨a, (Finset.mem_inter.mp ha).1⟩ hDc (hReq ▸ hRle)
    exact ⟨DY, hDYY, by omega, hDYconn,
      ⟨a, Finset.mem_inter.mpr ⟨hDDY (Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp ha).2⟩⟩, hDYdom⟩
  have hNY_ge4 : 4 ≤ NY.card := hdeg4_v0
  by_cases hNY5 : 5 ≤ NY.card
  · let D1 := insert a0 D0
    have ha0_notD0 : a0 ∉ D0 := fun h => G.loopless.irrefl v0 ((Finset.mem_singleton.mp h) ▸ ha0v0)
    have hD1_card : D1.card = 2 := by dsimp only [D1, D0]; rw [Finset.card_insert_of_notMem ha0_notD0, Finset.card_singleton]
    have hD1_conn : IsConnectedSet G D1 := isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_singleton_self _) ha0v0
    let R1 := Y.filter (fun y => y ∉ D1 ∧ ∀ d ∈ D1, ¬ G.Adj d y)
    have hR1_sub : R1 ⊆ R0 := fun r hr => by
      obtain ⟨hrY, hrD1, hrno⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨hrY, fun h => hrD1 (Finset.mem_insert_of_mem h),
        fun d hd => hrno d (Finset.mem_insert_of_mem hd)⟩
    have hR1_le : R1.card ≤ Y.card - 6 := (Finset.card_le_card hR1_sub).trans (by omega)
    by_cases hR1_ok : R1.card ≤ Y.card - 7
    · exact hfinish D1 (Finset.insert_subset ha0Y hD0_sub)
        ⟨a0, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, ha0A⟩⟩ hD1_conn (by omega) R1 rfl (by omega)
    · have hNY5e : NY.card = 5 := by have := Finset.card_le_card hR1_sub; omega
      have hR0_card : R0.card = Y.card - 6 := by omega
      have hR1_eq : R1 = R0 := Finset.eq_of_subset_of_card_le hR1_sub (by omega)
      have ha0_noR : ∀ r ∈ R0, ¬ G.Adj a0 r := fun r hr =>
        (Finset.mem_filter.mp (hR1_eq ▸ hr)).2.2 a0 (Finset.mem_insert_self _ _)
      by_cases h2hit : ∃ w ∈ NY, 2 ≤ (R0.filter (fun r => G.Adj w r)).card
      · obtain ⟨w, hwNY, hw2⟩ := h2hit
        have hwY := (Finset.mem_inter.mp hwNY).2
        have hvw := (G.mem_neighborFinset v0 w).mp (Finset.mem_inter.mp hwNY).1
        let D2 := insert w D1
        have hD2_card : D2.card ≤ 3 := by dsimp only [D2]; have := Finset.card_insert_le w D1; omega
        have hD2_conn : IsConnectedSet G D2 := isConnectedSet_insert_of_adj G hD1_conn
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hvw.symm
        let R2 := Y.filter (fun y => y ∉ D2 ∧ ∀ d ∈ D2, ¬ G.Adj d y)
        have hR2_sub : R2 ⊆ R0 \ R0.filter (fun r => G.Adj w r) := fun r hr => by
          obtain ⟨hrY, hrD2, hrno⟩ := Finset.mem_filter.mp hr
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hrY,
            fun h => hrD2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)),
            fun d hd => hrno d (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd))⟩,
            fun hm => hrno w (Finset.mem_insert_self _ _) (Finset.mem_filter.mp hm).2⟩
        have hR2_le : R2.card ≤ Y.card - 8 := by
          have h1 := Finset.card_le_card hR2_sub
          rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hR0_card] at h1; omega
        exact hfinish D2 (Finset.insert_subset hwY (Finset.insert_subset ha0Y hD0_sub))
          ⟨a0, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ha0A⟩⟩
          hD2_conn (by omega) R2 rfl (by omega)
      · push Not at h2hit
        have hw_le1 : ∀ w ∈ NY, (R0.filter (fun r => G.Adj w r)).card ≤ 1 := fun w hw => by have := h2hit w hw; omega
        have hsum_le5 : ∑ w ∈ NY, (R0.filter (fun r => G.Adj w r)).card ≤ 5 := by
          calc ∑ w ∈ NY, (R0.filter (fun r => G.Adj w r)).card
              ≤ ∑ _w ∈ NY, 1 := Finset.sum_le_sum fun w hw => hw_le1 w hw
            _ = NY.card := by simp
            _ = 5 := hNY5e
        have hsum_eq : ∑ w ∈ NY, (R0.filter (fun r => G.Adj w r)).card =
            ∑ r ∈ R0, (NY.filter (fun w => G.Adj w r)).card := by
          simp only [Finset.card_filter]; rw [Finset.sum_comm]
        by_cases hY9e : Y.card = 9
        · have hR3 : R0.card = 3 := by omega
          have hr_ge1 : ∀ r ∈ R0, 1 ≤ (NY.filter (fun w => G.Adj w r)).card := fun r hr => by
            obtain ⟨hsub, hdisj_rn, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r hr
            have hc := Finset.card_le_card hsub
            rw [Finset.card_union_of_disjoint hdisj_rn, Finset.card_erase_of_mem hr, hR3] at hc
            have := hYint r (Finset.mem_filter.mp hr).1; omega
          have hnot_all2 : ¬ (∀ r ∈ R0, 2 ≤ (NY.filter (fun w => G.Adj w r)).card) := fun h => by
            have hge6 : 6 ≤ ∑ r ∈ R0, (NY.filter (fun w => G.Adj w r)).card := by
              calc 6 = ∑ _r ∈ R0, 2 := by rw [Finset.sum_const, hR3, smul_eq_mul]
                _ ≤ ∑ r ∈ R0, (NY.filter (fun w => G.Adj w r)).card := Finset.sum_le_sum fun r hr => h r hr
            omega
          push Not at hnot_all2
          obtain ⟨r1, hr1R0, hr1_lt2⟩ := hnot_all2
          have hr1_eq1 : (NY.filter (fun w => G.Adj w r1)).card = 1 := by have := hr_ge1 r1 hr1R0; omega
          obtain ⟨w1, hw1⟩ := Finset.card_pos.mp (by rw [hr1_eq1]; omega : 0 < (NY.filter (fun w => G.Adj w r1)).card)
          have hw1NY := (Finset.mem_filter.mp hw1).1
          have hw1r1 := (Finset.mem_filter.mp hw1).2
          have hw1Y := (Finset.mem_inter.mp hw1NY).2
          have hvw1 := (G.mem_neighborFinset v0 w1).mp (Finset.mem_inter.mp hw1NY).1
          have hr1_all : ∀ r ∈ R0.erase r1, G.Adj r1 r := by
            obtain ⟨hsub, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r1 hr1R0
            have hsub' : G.neighborFinset r1 ∩ Y ⊆ R0.erase r1 ∪ {w1} := fun u hu => by
              rcases Finset.mem_union.mp (hsub hu) with h | h
              · exact Finset.mem_union_left _ h
              · have heq : NY.filter (fun x => G.Adj x r1) = {w1} :=
                  (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hw1) (by rw [Finset.card_singleton]; omega)).symm
                exact Finset.mem_union_right _ (heq ▸ h)
            have heq_all : G.neighborFinset r1 ∩ Y = R0.erase r1 ∪ {w1} := by
              refine Finset.eq_of_subset_of_card_le hsub' ?_
              have hdisj' : Disjoint (R0.erase r1) {w1} := Finset.disjoint_singleton_right.mpr fun hm =>
                (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).2.2 v0 (Finset.mem_singleton_self _)
                  ((G.mem_neighborFinset v0 w1).mp (Finset.mem_inter.mp hw1NY).1)
              rw [Finset.card_union_of_disjoint hdisj', Finset.card_singleton, Finset.card_erase_of_mem hr1R0, hR3]
              exact hYint r1 (Finset.mem_filter.mp hr1R0).1
            intro r hr; exact (G.mem_neighborFinset r1 r).mp (Finset.mem_inter.mp (heq_all ▸ Finset.mem_union_left _ hr)).1
          let D3 := insert r1 (insert w1 D1)
          have hD3_card : D3.card ≤ 4 := by
            dsimp only [D3]; have ha := Finset.card_insert_le r1 (insert w1 D1)
            have hb := Finset.card_insert_le w1 D1; omega
          refine ⟨D3, Finset.insert_subset (Finset.mem_filter.mp hr1R0).1
            (Finset.insert_subset hw1Y (Finset.insert_subset ha0Y hD0_sub)), by omega,
            isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD1_conn
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hvw1.symm)
              (Finset.mem_insert_self _ _) hw1r1.symm,
            ⟨a0, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), ha0A⟩⟩,
            fun y hy => ?_⟩
          rcases hcov_base y hy with hyD | hyN | hyR
          · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyD)))
          · exact Or.inr ⟨v0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
              (G.mem_neighborFinset v0 y).mp (Finset.mem_inter.mp hyN).1⟩
          · by_cases hy1 : y = r1
            · exact Or.inl (hy1 ▸ Finset.mem_insert_self _ _)
            · exact Or.inr ⟨r1, Finset.mem_insert_self _ _, hr1_all y (Finset.mem_erase.mpr ⟨hy1, hyR⟩)⟩
        · have hY10e : Y.card = 10 := by omega
          have hR4 : R0.card = 4 := by omega
          by_cases hzero : ∃ r ∈ R0, (NY.filter (fun w => G.Adj w r)).card = 0
          · obtain ⟨r1, hr1R0, hr1z⟩ := hzero
            have hr1Y := (Finset.mem_filter.mp hr1R0).1
            obtain ⟨hsub1, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r1 hr1R0
            have hN_sub : G.neighborFinset r1 ∩ Y ⊆ R0.erase r1 := fun u hu => by
              rcases Finset.mem_union.mp (hsub1 hu) with h | h
              · exact h
              · rw [Finset.card_eq_zero.mp hr1z] at h; exact absurd h (Finset.notMem_empty _)
            have hN_eq : G.neighborFinset r1 ∩ Y = R0.erase r1 :=
              Finset.eq_of_subset_of_card_le hN_sub (by rw [Finset.card_erase_of_mem hr1R0, hR4]; exact hYint r1 hr1Y)
            have hr1_all : ∀ r ∈ R0.erase r1, G.Adj r1 r := fun r hr =>
              (G.mem_neighborFinset r1 r).mp (Finset.mem_inter.mp (hN_eq ▸ hr)).1
            obtain ⟨r', hr'R0, w, hwY, hw_notR0, hr'w⟩ :=
              exists_edge_leaving_induce_nc10 G Y hYconn R0 hr1R0 hr1Y
                (show v0 ∉ R0 from fun h => (Finset.mem_filter.mp h).2.1 (Finset.mem_singleton_self _)) hv0Y
            have hwNY : w ∈ NY := by
              by_cases hwv : w = v0
              · exfalso; exact (Finset.mem_filter.mp hr'R0).2.2 v0 (Finset.mem_singleton_self _) (hwv ▸ hr'w).symm
              · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v0 w).mpr (by
                  by_contra hno; exact hw_notR0 (Finset.mem_filter.mpr ⟨hwY, fun h1 => hwv (Finset.mem_singleton.mp h1),
                    fun x hx => (Finset.mem_singleton.mp hx).symm ▸ hno⟩)), hwY⟩
            have hvw := (G.mem_neighborFinset v0 w).mp (Finset.mem_inter.mp hwNY).1
            have hne_r'1 : r' ≠ r1 := fun h => by
              have : w ∈ NY.filter (fun u => G.Adj u r1) := Finset.mem_filter.mpr ⟨hwNY, (h ▸ hr'w).symm⟩
              rw [Finset.card_eq_zero.mp hr1z] at this; exact Finset.notMem_empty _ this
            have hr1r' := hr1_all r' (Finset.mem_erase.mpr ⟨hne_r'1, hr'R0⟩)
            let D4 := insert r1 (insert r' (insert w D1))
            have hD4_card : D4.card ≤ 5 := by
              dsimp only [D4]; have ha := Finset.card_insert_le r1 (insert r' (insert w D1))
              have hb := Finset.card_insert_le r' (insert w D1); have hc := Finset.card_insert_le w D1; omega
            have hD4_conn : IsConnectedSet G D4 :=
              isConnectedSet_insert_of_adj G
                (isConnectedSet_insert_of_adj G
                  (isConnectedSet_insert_of_adj G hD1_conn (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hvw.symm)
                  (Finset.mem_insert_self _ _) hr'w)
                (Finset.mem_insert_self _ _) hr1r'
            refine ⟨D4, Finset.insert_subset hr1Y (Finset.insert_subset (Finset.mem_filter.mp hr'R0).1
              (Finset.insert_subset hwY (Finset.insert_subset ha0Y hD0_sub))), by omega, hD4_conn,
              ⟨a0, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))), ha0A⟩⟩, fun y hy => ?_⟩
            rcases hcov_base y hy with hyD | hyN | hyR
            · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyD))))
            · exact Or.inr ⟨v0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))),
                (G.mem_neighborFinset v0 y).mp (Finset.mem_inter.mp hyN).1⟩
            · by_cases hy1 : y = r1
              · exact Or.inl (hy1 ▸ Finset.mem_insert_self _ _)
              · exact Or.inr ⟨r1, Finset.mem_insert_self _ _, hr1_all y (Finset.mem_erase.mpr ⟨hy1, hyR⟩)⟩
          · push Not at hzero
            have hr_ge1 : ∀ r ∈ R0, 1 ≤ (NY.filter (fun w => G.Adj w r)).card := fun r hr => Nat.pos_of_ne_zero (hzero r hr)
            have hnot_all2 : ¬ (∀ r ∈ R0, 2 ≤ (NY.filter (fun w => G.Adj w r)).card) := fun h => by
              have hge8 : 8 ≤ ∑ r ∈ R0, (NY.filter (fun w => G.Adj w r)).card := by
                calc 8 = ∑ _r ∈ R0, 2 := by rw [Finset.sum_const, hR4, smul_eq_mul]
                  _ ≤ ∑ r ∈ R0, (NY.filter (fun w => G.Adj w r)).card := Finset.sum_le_sum fun r hr => h r hr
              omega
            push Not at hnot_all2
            obtain ⟨r1, hr1R0, hr1_lt2⟩ := hnot_all2
            have hr1_eq1 : (NY.filter (fun w => G.Adj w r1)).card = 1 := by have := hr_ge1 r1 hr1R0; omega
            obtain ⟨w1, hw1⟩ := Finset.card_pos.mp (by rw [hr1_eq1]; omega : 0 < (NY.filter (fun w => G.Adj w r1)).card)
            have hw1NY := (Finset.mem_filter.mp hw1).1
            have hw1r1 := (Finset.mem_filter.mp hw1).2
            have hw1Y := (Finset.mem_inter.mp hw1NY).2
            have hvw1 := (G.mem_neighborFinset v0 w1).mp (Finset.mem_inter.mp hw1NY).1
            have hr1Y := (Finset.mem_filter.mp hr1R0).1
            have hr1_R0_ge2 : 2 ≤ (G.neighborFinset r1 ∩ R0.erase r1).card := by
              obtain ⟨hsub, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r1 hr1R0
              have hsub' : G.neighborFinset r1 ∩ Y ⊆ (G.neighborFinset r1 ∩ R0.erase r1) ∪ NY.filter (fun w => G.Adj w r1) := fun u hu => by
                rcases Finset.mem_union.mp (hsub hu) with h | h
                · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1, h⟩)
                · exact Finset.mem_union_right _ h
              have hc := (Finset.card_le_card hsub').trans (Finset.card_union_le _ _)
              rw [hr1_eq1] at hc; have := hYint r1 hr1Y; omega
            let D3 := insert r1 (insert w1 D1)
            have hD3_card : D3.card ≤ 4 := by
              dsimp only [D3]; have ha := Finset.card_insert_le r1 (insert w1 D1)
              have hb := Finset.card_insert_le w1 D1; omega
            let R3 := Y.filter (fun y => y ∉ D3 ∧ ∀ d ∈ D3, ¬ G.Adj d y)
            have hR3_sub : R3 ⊆ (R0.erase r1) \ (G.neighborFinset r1 ∩ R0.erase r1) := fun r hr => by
              obtain ⟨hrY, hrD3, hrno⟩ := Finset.mem_filter.mp hr
              have hrR0 : r ∈ R0 := Finset.mem_filter.mpr ⟨hrY,
                fun h => hrD3 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))),
                fun d hd => hrno d (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd)))⟩
              have hne1 : r ≠ r1 := fun h => hrD3 (h ▸ Finset.mem_insert_self _ _)
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne1, hrR0⟩, fun hm =>
                hrno r1 (Finset.mem_insert_self _ _) ((G.mem_neighborFinset r1 r).mp (Finset.mem_inter.mp hm).1)⟩
            have hR3_le : R3.card ≤ 1 := by
              have h1 := Finset.card_le_card hR3_sub
              rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, Finset.card_erase_of_mem hr1R0, hR4] at h1; omega
            exact hfinish D3 (Finset.insert_subset hr1Y (Finset.insert_subset hw1Y (Finset.insert_subset ha0Y hD0_sub)))
              ⟨a0, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), ha0A⟩⟩
              (isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD1_conn
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hvw1.symm)
                (Finset.mem_insert_self _ _) hw1r1.symm)
              (by omega) R3 rfl (by omega)
  · have hNY4e : NY.card = 4 := by omega
    have hR0_card : R0.card = Y.card - 5 := by omega
    by_cases h2hit : ∃ w ∈ NY, 2 ≤ (R0.filter (fun r => G.Adj w r)).card
    · obtain ⟨w, hwNY, hw2⟩ := h2hit
      have hwY := (Finset.mem_inter.mp hwNY).2
      have hvw := (G.mem_neighborFinset v0 w).mp (Finset.mem_inter.mp hwNY).1
      have hw_notD0 : w ∉ D0 := fun h => G.loopless.irrefl v0 ((Finset.mem_singleton.mp h) ▸ hvw)
      let D1w := insert w D0
      have hD1w_card : D1w.card = 2 := by dsimp only [D1w, D0]; rw [Finset.card_insert_of_notMem hw_notD0, Finset.card_singleton]
      have hD1w_conn : IsConnectedSet G D1w := isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_singleton_self _) hvw.symm
      let R1w := R0 \ R0.filter (fun r => G.Adj w r)
      have hR1w_eq : R1w = Y.filter (fun y => y ∉ D1w ∧ ∀ d ∈ D1w, ¬ G.Adj d y) := by
        ext y; simp only [R1w, D1w, R0, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨⟨hyY, hyD0, hyno⟩, hnot⟩
          exact ⟨hyY, fun h => by rcases h with h1 | h1; exact hyno v0 (Finset.mem_singleton_self _) (h1 ▸ hvw); exact hyD0 h1,
            fun d hd => by rcases hd with rfl | hd'; exact fun h => hnot ⟨⟨hyY, hyD0, hyno⟩, h⟩; exact hyno d hd'⟩
        · rintro ⟨hyY, hyD, hyno⟩
          exact ⟨⟨hyY, fun h => hyD (Or.inr h), fun d hd => hyno d (Or.inr hd)⟩,
            fun hm => hyno w (Or.inl rfl) hm.2⟩
      have hR1w_le : R1w.card ≤ Y.card - 7 := by
        dsimp only [R1w]; rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hR0_card]; omega
      by_cases hw3 : 3 ≤ (R0.filter (fun r => G.Adj w r)).card
      · have hR1w_le3 : R1w.card ≤ Y.card - 8 := by
          dsimp only [R1w]; rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hR0_card]; omega
        let D2 := insert a0 D1w
        have hD2_card : D2.card ≤ 3 := by dsimp only [D2]; have := Finset.card_insert_le a0 D1w; omega
        have hD2_conn : IsConnectedSet G D2 := isConnectedSet_insert_of_adj G hD1w_conn
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) ha0v0
        let R2 := Y.filter (fun y => y ∉ D2 ∧ ∀ d ∈ D2, ¬ G.Adj d y)
        have hR2_sub : R2 ⊆ R1w := fun y hy => by
          rw [hR1w_eq]; obtain ⟨hyY, hyD, hyno⟩ := Finset.mem_filter.mp hy
          exact Finset.mem_filter.mpr ⟨hyY, fun h => hyD (Finset.mem_insert_of_mem h),
            fun d hd => hyno d (Finset.mem_insert_of_mem hd)⟩
        have hR2_le : R2.card ≤ Y.card - 8 := (Finset.card_le_card hR2_sub).trans hR1w_le3
        exact hfinish D2 (Finset.insert_subset ha0Y (Finset.insert_subset hwY hD0_sub))
          ⟨a0, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, ha0A⟩⟩ hD2_conn (by omega) R2 rfl (by omega)
      · have hw_eq2 : (R0.filter (fun r => G.Adj w r)).card = 2 := by omega
        have hR1w_card : R1w.card = Y.card - 7 := by
          dsimp only [R1w]; rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hR0_card, hw_eq2]; omega
        by_cases hwa0 : w = a0
        · exact hfinish D1w (Finset.insert_subset hwY hD0_sub)
            ⟨a0, Finset.mem_inter.mpr ⟨hwa0 ▸ Finset.mem_insert_self _ _, ha0A⟩⟩ hD1w_conn (by omega) R1w hR1w_eq (by omega)
        · by_cases hY9e : Y.card = 9
          · have hR1_2 : R1w.card = 2 := by omega
            obtain ⟨r3, r4, hne34, hr34_eq⟩ := Finset.card_eq_two.mp hR1_2
            have hr3R1 : r3 ∈ R1w := hr34_eq ▸ Finset.mem_insert_self _ _
            have hr4R1 : r4 ∈ R1w := hr34_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            have hr3R0 : r3 ∈ R0 := (Finset.mem_sdiff.mp hr3R1).1
            have hr4R0 : r4 ∈ R0 := (Finset.mem_sdiff.mp hr4R1).1
            have hr3Y := (Finset.mem_filter.mp hr3R0).1
            have hr4Y := (Finset.mem_filter.mp hr4R0).1
            by_cases ha0_hit : G.Adj a0 r3 ∨ G.Adj a0 r4
            · let D2 := insert a0 D1w
              have hD2_card : D2.card ≤ 3 := by dsimp only [D2]; have := Finset.card_insert_le a0 D1w; omega
              have hD2_conn : IsConnectedSet G D2 := isConnectedSet_insert_of_adj G hD1w_conn
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) ha0v0
              let R2 := Y.filter (fun y => y ∉ D2 ∧ ∀ d ∈ D2, ¬ G.Adj d y)
              have hR2_ssub : R2 ⊂ R1w := Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy => by
                rw [hR1w_eq]; obtain ⟨hyY, hyD, hyno⟩ := Finset.mem_filter.mp hy
                exact Finset.mem_filter.mpr ⟨hyY, fun h => hyD (Finset.mem_insert_of_mem h),
                  fun d hd => hyno d (Finset.mem_insert_of_mem hd)⟩, fun heq => by
                rcases ha0_hit with ha3 | ha4
                · exact (Finset.mem_filter.mp (heq ▸ hr3R1)).2.2 a0 (Finset.mem_insert_self _ _) ha3
                · exact (Finset.mem_filter.mp (heq ▸ hr4R1)).2.2 a0 (Finset.mem_insert_self _ _) ha4⟩
              have hR2_le : R2.card ≤ 1 := by have := Finset.card_lt_card hR2_ssub; omega
              exact hfinish D2 (Finset.insert_subset ha0Y (Finset.insert_subset hwY hD0_sub))
                ⟨a0, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, ha0A⟩⟩ hD2_conn (by omega) R2 rfl (by omega)
            · push Not at ha0_hit
              let M : Finset V := (NY.erase a0).erase w ∪ R0.filter (fun r => G.Adj w r)
              have hM_disj : Disjoint ((NY.erase a0).erase w) (R0.filter (fun r => G.Adj w r)) :=
                Finset.disjoint_left.mpr fun x hx1 hx2 =>
                  (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).2.2 v0 (Finset.mem_singleton_self _)
                    ((G.mem_neighborFinset v0 x).mp (Finset.mem_inter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx1).2).2).1)
              have hM_card : M.card = 4 := by
                dsimp only [M]; rw [Finset.card_union_of_disjoint hM_disj,
                  Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwa0, hwNY⟩), Finset.card_erase_of_mem ha0NY,
                  hNY4e, hw_eq2]
              have hM_sub : M ⊆ Y := Finset.union_subset
                (fun x hx => (Finset.mem_inter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2).2)
                (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
              have hr_sub_M : ∀ r ∈ R1w, G.neighborFinset r ∩ Y ⊆ (R1w.erase r) ∪ M := fun r hr u hu => by
                have hrR0 := (Finset.mem_sdiff.mp hr).1
                have hur := (G.mem_neighborFinset r u).mp (Finset.mem_inter.mp hu).1
                obtain ⟨hsub, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r hrR0
                rcases Finset.mem_union.mp (hsub hu) with h | h
                · by_cases huw : G.Adj w u
                  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp h).2, huw⟩))
                  · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1,
                      Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp h).2, fun hm => huw (Finset.mem_filter.mp hm).2⟩⟩)
                · have huNY := (Finset.mem_filter.mp h).1
                  have hu_nea0 : u ≠ a0 := fun h1 => by
                    rw [hr34_eq, Finset.mem_insert, Finset.mem_singleton] at hr
                    rcases hr with rfl | rfl
                    · exact ha0_hit.1 (h1 ▸ hur.symm)
                    · exact ha0_hit.2 (h1 ▸ hur.symm)
                  have hu_new : u ≠ w := fun h1 => (Finset.mem_filter.mp (hR1w_eq ▸ hr)).2.2 w (Finset.mem_insert_self _ _) (h1 ▸ hur.symm)
                  exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hu_new, Finset.mem_erase.mpr ⟨hu_nea0, huNY⟩⟩))
              have hM_conn : ∀ x ∈ M, G.Adj v0 x ∨ G.Adj w x := fun x hx => by
                rcases Finset.mem_union.mp hx with h | h
                · exact Or.inl ((G.mem_neighborFinset v0 x).mp (Finset.mem_inter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2).1)
                · exact Or.inr (Finset.mem_filter.mp h).2
              by_cases hM_both : ∃ x ∈ M, G.Adj x r3 ∧ G.Adj x r4
              · obtain ⟨x, hxM, hx3, hx4⟩ := hM_both
                have hD2c : IsConnectedSet G (insert a0 D1w) := isConnectedSet_insert_of_adj G hD1w_conn
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) ha0v0
                have hD3c : IsConnectedSet G (insert x (insert a0 D1w)) := by
                  rcases hM_conn x hxM with hvx | hwx
                  · exact isConnectedSet_insert_of_adj G hD2c (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hvx.symm
                  · exact isConnectedSet_insert_of_adj G hD2c (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hwx.symm
                let D3 := insert x (insert a0 D1w)
                have hD3_card : D3.card ≤ 4 := by
                  dsimp only [D3]; have ha := Finset.card_insert_le x (insert a0 D1w)
                  have hb := Finset.card_insert_le a0 D1w; omega
                refine ⟨D3, Finset.insert_subset (hM_sub hxM) (Finset.insert_subset ha0Y (Finset.insert_subset hwY hD0_sub)),
                  by omega, hD3c, ⟨a0, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ha0A⟩⟩,
                  fun y hy => ?_⟩
                rcases hcov_base y hy with hyD | hyN | hyR
                · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyD)))
                · exact Or.inr ⟨v0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
                    (G.mem_neighborFinset v0 y).mp (Finset.mem_inter.mp hyN).1⟩
                · by_cases hy3 : y = r3
                  · exact Or.inr ⟨x, Finset.mem_insert_self _ _, hy3 ▸ hx3⟩
                  · by_cases hy4 : y = r4
                    · exact Or.inr ⟨x, Finset.mem_insert_self _ _, hy4 ▸ hx4⟩
                    · have hy_w : G.Adj w y := by
                        by_contra hno
                        have hyR1 : y ∈ R1w := Finset.mem_sdiff.mpr ⟨hyR, fun hm => hno (Finset.mem_filter.mp hm).2⟩
                        rw [hr34_eq, Finset.mem_insert, Finset.mem_singleton] at hyR1
                        rcases hyR1 with h1 | h1 <;> [exact hy3 h1; exact hy4 h1]
                      exact Or.inr ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), hy_w⟩
              · push Not at hM_both
                have hdisj_M34 : Disjoint (M.filter (fun x => G.Adj x r3)) (M.filter (fun x => G.Adj x r4)) :=
                  Finset.disjoint_left.mpr fun x h1 h2 => hM_both x (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
                have hr3_M : ∀ (r_o : V), (r_o = r4 → True) → r3 ∉ A → 3 ≤ (M.filter (fun x => G.Adj x r3)).card := fun _ _ hr3nA => by
                  have hs : G.neighborFinset r3 ∩ Y ⊆ {r4} ∪ M.filter (fun x => G.Adj x r3) := fun u hu => by
                    rcases Finset.mem_union.mp (hr_sub_M r3 hr3R1 hu) with h | h
                    · have he := Finset.mem_erase.mp h; rw [hr34_eq, Finset.mem_insert, Finset.mem_singleton] at he
                      rcases he.2 with rfl | rfl
                      · exact absurd rfl he.1
                      · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
                    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, ((G.mem_neighborFinset r3 u).mp (Finset.mem_inter.mp hu).1).symm⟩)
                  have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _); rw [Finset.card_singleton] at hc
                  have := hYdeg4 r3 hr3Y hr3nA; omega
                have hr4_M : r4 ∉ A → 3 ≤ (M.filter (fun x => G.Adj x r4)).card := fun hr4nA => by
                  have hs : G.neighborFinset r4 ∩ Y ⊆ {r3} ∪ M.filter (fun x => G.Adj x r4) := fun u hu => by
                    rcases Finset.mem_union.mp (hr_sub_M r4 hr4R1 hu) with h | h
                    · have he := Finset.mem_erase.mp h; rw [hr34_eq, Finset.mem_insert, Finset.mem_singleton] at he
                      rcases he.2 with rfl | rfl
                      · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
                      · exact absurd rfl he.1
                    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, ((G.mem_neighborFinset r4 u).mp (Finset.mem_inter.mp hu).1).symm⟩)
                  have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _); rw [Finset.card_singleton] at hc
                  have := hYdeg4 r4 hr4Y hr4nA; omega
                have hA34 : r3 ∈ A ∨ r4 ∈ A := by
                  by_contra hno; push Not at hno
                  have h1 := hr3_M r4 (fun _ => trivial) hno.1
                  have h2 := hr4_M hno.2
                  have hc := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _) :
                    M.filter (fun x => G.Adj x r3) ∪ M.filter (fun x => G.Adj x r4) ⊆ M)
                  rw [Finset.card_union_of_disjoint hdisj_M34, hM_card] at hc; omega
                have h34_adj : G.Adj r3 r4 := by
                  by_contra hno34
                  have h3m : 2 ≤ (M.filter (fun x => G.Adj x r3)).card := by
                    have hs : G.neighborFinset r3 ∩ Y ⊆ M.filter (fun x => G.Adj x r3) := fun u hu => by
                      rcases Finset.mem_union.mp (hr_sub_M r3 hr3R1 hu) with h | h
                      · exfalso; have he := Finset.mem_erase.mp h; rw [hr34_eq, Finset.mem_insert, Finset.mem_singleton] at he
                        rcases he.2 with rfl | rfl
                        · exact he.1 rfl
                        · exact hno34 ((G.mem_neighborFinset r3 u).mp (Finset.mem_inter.mp hu).1)
                      · exact Finset.mem_filter.mpr ⟨h, ((G.mem_neighborFinset r3 u).mp (Finset.mem_inter.mp hu).1).symm⟩
                    have := hYint r3 hr3Y; have hc := Finset.card_le_card hs; omega
                  have h4m : 2 ≤ (M.filter (fun x => G.Adj x r4)).card := by
                    have hs : G.neighborFinset r4 ∩ Y ⊆ M.filter (fun x => G.Adj x r4) := fun u hu => by
                      rcases Finset.mem_union.mp (hr_sub_M r4 hr4R1 hu) with h | h
                      · exfalso; have he := Finset.mem_erase.mp h; rw [hr34_eq, Finset.mem_insert, Finset.mem_singleton] at he
                        rcases he.2 with rfl | rfl
                        · exact hno34 ((G.mem_neighborFinset r4 u).mp (Finset.mem_inter.mp hu).1).symm
                        · exact he.1 rfl
                      · exact Finset.mem_filter.mpr ⟨h, ((G.mem_neighborFinset r4 u).mp (Finset.mem_inter.mp hu).1).symm⟩
                    have := hYint r4 hr4Y; have hc := Finset.card_le_card hs; omega
                  have hne_or : 3 ≤ (M.filter (fun x => G.Adj x r3)).card ∨ 3 ≤ (M.filter (fun x => G.Adj x r4)).card := by
                    have hs3 : ∀ r ∈ R1w, (M.filter (fun x => G.Adj x r)).card ≥ 3 := fun r hr => by
                      have hs : G.neighborFinset r ∩ Y ⊆ M.filter (fun x => G.Adj x r) := fun u hu => by
                        rcases Finset.mem_union.mp (hr_sub_M r hr hu) with h | h
                        · exfalso; have he := Finset.mem_erase.mp h; rw [hr34_eq, Finset.mem_insert, Finset.mem_singleton] at hr he
                          rcases hr with rfl | rfl <;> rcases he.2 with rfl | rfl
                          · exact he.1 rfl
                          · exact hno34 ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hu).1)
                          · exact hno34 ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hu).1).symm
                          · exact he.1 rfl
                        · exact Finset.mem_filter.mpr ⟨h, ((G.mem_neighborFinset r u).mp (Finset.mem_inter.mp hu).1).symm⟩
                      exact (hYint r (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).1).trans (Finset.card_le_card hs)
                    exact Or.inl (hs3 r3 hr3R1)
                  have hc := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _) :
                    M.filter (fun x => G.Adj x r3) ∪ M.filter (fun x => G.Adj x r4) ⊆ M)
                  rw [Finset.card_union_of_disjoint hdisj_M34, hM_card] at hc
                  rcases hne_or with h3 | h4 <;> omega
                have hr_pair : ∀ (ra rb : V), ra ∈ R1w → rb ∈ R1w → ra ∈ Y → ra ∈ A → G.Adj ra rb →
                    (ra = r3 ∧ rb = r4 ∨ ra = r4 ∧ rb = r3) →
                    ∃ DY : Finset V, DY ⊆ Y ∧ DY.card ≤ 4 ∧ IsConnectedSet G DY ∧
                      (DY ∩ A).Nonempty ∧ ∀ y ∈ Y, y ∈ DY ∨ ∃ d ∈ DY, G.Adj d y :=
                    fun ra rb hraR1 _ hraY hraA hrab hcases => by
                  have hM_ra : 2 ≤ (M.filter (fun x => G.Adj x ra)).card := by
                    have hs : G.neighborFinset ra ∩ Y ⊆ {rb} ∪ M.filter (fun x => G.Adj x ra) := fun u hu => by
                      rcases Finset.mem_union.mp (hr_sub_M ra hraR1 hu) with h | h
                      · have he := Finset.mem_erase.mp h; rw [hr34_eq, Finset.mem_insert, Finset.mem_singleton] at he
                        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he.2 with rfl | rfl
                        · exact absurd rfl he.1
                        · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
                        · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
                        · exact absurd rfl he.1
                      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, ((G.mem_neighborFinset ra u).mp (Finset.mem_inter.mp hu).1).symm⟩)
                    have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _); rw [Finset.card_singleton] at hc
                    have := hYint ra hraY; omega
                  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (M.filter (fun x => G.Adj x ra)).card)
                  have hxM := (Finset.mem_filter.mp hx).1
                  have hxra := (Finset.mem_filter.mp hx).2
                  have hD2c : IsConnectedSet G (insert x D1w) := by
                    rcases hM_conn x hxM with hvx | hwx
                    · exact isConnectedSet_insert_of_adj G hD1w_conn (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hvx.symm
                    · exact isConnectedSet_insert_of_adj G hD1w_conn (Finset.mem_insert_self _ _) hwx.symm
                  let D3 := insert ra (insert x D1w)
                  have hD3_card : D3.card ≤ 4 := by
                    dsimp only [D3]; have ha := Finset.card_insert_le ra (insert x D1w)
                    have hb := Finset.card_insert_le x D1w; omega
                  refine ⟨D3, Finset.insert_subset hraY (Finset.insert_subset (hM_sub hxM) (Finset.insert_subset hwY hD0_sub)),
                    by omega, isConnectedSet_insert_of_adj G hD2c (Finset.mem_insert_self _ _) hxra.symm,
                    ⟨ra, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hraA⟩⟩, fun y hy => ?_⟩
                  rcases hcov_base y hy with hyD | hyN | hyR
                  · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyD)))
                  · exact Or.inr ⟨v0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
                      (G.mem_neighborFinset v0 y).mp (Finset.mem_inter.mp hyN).1⟩
                  · by_cases hyra : y = ra
                    · exact Or.inl (hyra ▸ Finset.mem_insert_self _ _)
                    · by_cases hyrb : y = rb
                      · exact Or.inr ⟨ra, Finset.mem_insert_self _ _, hyrb ▸ hrab⟩
                      · have hy_w : G.Adj w y := by
                          by_contra hno
                          have hyR1 : y ∈ R1w := Finset.mem_sdiff.mpr ⟨hyR, fun hm => hno (Finset.mem_filter.mp hm).2⟩
                          rw [hr34_eq, Finset.mem_insert, Finset.mem_singleton] at hyR1
                          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hyR1 with h1 | h1
                          · exact hyra h1
                          · exact hyrb h1
                          · exact hyrb h1
                          · exact hyra h1
                        exact Or.inr ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), hy_w⟩
                rcases hA34 with hr3A | hr4A
                · obtain ⟨DY, h1, h2, h3, h4, h5⟩ := hr_pair r3 r4 hr3R1 hr4R1 hr3Y hr3A h34_adj (Or.inl ⟨rfl, rfl⟩)
                  exact ⟨DY, h1, by omega, h3, h4, h5⟩
                · obtain ⟨DY, h1, h2, h3, h4, h5⟩ := hr_pair r4 r3 hr4R1 hr3R1 hr4Y hr4A h34_adj.symm (Or.inr ⟨rfl, rfl⟩)
                  exact ⟨DY, h1, by omega, h3, h4, h5⟩
          · have hY10e : Y.card = 10 := by omega
            have hR1_3 : R1w.card = 3 := by omega
            let M : Finset V := (NY.erase w) ∪ R0.filter (fun r => G.Adj w r)
            have hM_disj : Disjoint (NY.erase w) (R0.filter (fun r => G.Adj w r)) :=
              Finset.disjoint_left.mpr fun x hx1 hx2 =>
                (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).2.2 v0 (Finset.mem_singleton_self _)
                  ((G.mem_neighborFinset v0 x).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hx1).2).1)
            have hM_card : M.card = 5 := by
              dsimp only [M]; rw [Finset.card_union_of_disjoint hM_disj, Finset.card_erase_of_mem hwNY, hNY4e, hw_eq2]
            have hM_sub : M ⊆ Y := Finset.union_subset
              (fun x hx => (Finset.mem_inter.mp (Finset.mem_erase.mp hx).2).2)
              (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
            have hM_conn : ∀ x ∈ M, G.Adj v0 x ∨ G.Adj w x := fun x hx => by
              rcases Finset.mem_union.mp hx with h | h
              · exact Or.inl ((G.mem_neighborFinset v0 x).mp (Finset.mem_inter.mp (Finset.mem_erase.mp h).2).1)
              · exact Or.inr (Finset.mem_filter.mp h).2
            have ha0M : a0 ∈ M := Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h => hwa0 h.symm, ha0NY⟩)
            by_cases hM2 : ∃ x ∈ M, 2 ≤ (R1w.filter (fun r => G.Adj x r)).card
            · obtain ⟨x, hxM, hx2⟩ := hM2
              by_cases hxa0 : x = a0
              · let D2 := insert a0 D1w
                have hD2_card : D2.card ≤ 3 := by dsimp only [D2]; have := Finset.card_insert_le a0 D1w; omega
                have hD2_conn : IsConnectedSet G D2 := isConnectedSet_insert_of_adj G hD1w_conn
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) ha0v0
                let R2 := Y.filter (fun y => y ∉ D2 ∧ ∀ d ∈ D2, ¬ G.Adj d y)
                have hR2_sub : R2 ⊆ R1w \ R1w.filter (fun r => G.Adj x r) := fun y hy => by
                  obtain ⟨hyY, hyD, hyno⟩ := Finset.mem_filter.mp hy
                  have hyR1 : y ∈ R1w := hR1w_eq ▸ Finset.mem_filter.mpr ⟨hyY, fun h => hyD (Finset.mem_insert_of_mem h),
                    fun d hd => hyno d (Finset.mem_insert_of_mem hd)⟩
                  exact Finset.mem_sdiff.mpr ⟨hyR1, fun hm => hyno a0 (Finset.mem_insert_self _ _) (hxa0 ▸ (Finset.mem_filter.mp hm).2)⟩
                have hR2_le : R2.card ≤ 1 := by
                  have h1 := Finset.card_le_card hR2_sub
                  rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hR1_3] at h1; omega
                exact hfinish D2 (Finset.insert_subset ha0Y (Finset.insert_subset hwY hD0_sub))
                  ⟨a0, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, ha0A⟩⟩ hD2_conn (by omega) R2 rfl (by omega)
              · have hD2c : IsConnectedSet G (insert x D1w) := by
                  rcases hM_conn x hxM with hvx | hwx
                  · exact isConnectedSet_insert_of_adj G hD1w_conn (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hvx.symm
                  · exact isConnectedSet_insert_of_adj G hD1w_conn (Finset.mem_insert_self _ _) hwx.symm
                let D3 := insert a0 (insert x D1w)
                have hD3_card : D3.card ≤ 4 := by
                  dsimp only [D3]; have ha := Finset.card_insert_le a0 (insert x D1w)
                  have hb := Finset.card_insert_le x D1w; omega
                let R3 := Y.filter (fun y => y ∉ D3 ∧ ∀ d ∈ D3, ¬ G.Adj d y)
                have hR3_sub : R3 ⊆ R1w \ R1w.filter (fun r => G.Adj x r) := fun y hy => by
                  obtain ⟨hyY, hyD, hyno⟩ := Finset.mem_filter.mp hy
                  have hyR1 : y ∈ R1w := hR1w_eq ▸ Finset.mem_filter.mpr ⟨hyY,
                    fun h => hyD (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)),
                    fun d hd => hyno d (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd))⟩
                  exact Finset.mem_sdiff.mpr ⟨hyR1, fun hm => hyno x (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                    (Finset.mem_filter.mp hm).2⟩
                have hR3_le : R3.card ≤ 1 := by
                  have h1 := Finset.card_le_card hR3_sub
                  rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hR1_3] at h1; omega
                exact hfinish D3 (Finset.insert_subset ha0Y (Finset.insert_subset (hM_sub hxM) (Finset.insert_subset hwY hD0_sub)))
                  ⟨a0, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, ha0A⟩⟩
                  (isConnectedSet_insert_of_adj G hD2c (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) ha0v0)
                  (by omega) R3 rfl (by omega)
            · push Not at hM2
              have hx_le1 : ∀ x ∈ M, (R1w.filter (fun r => G.Adj x r)).card ≤ 1 := fun x hx => by have := hM2 x hx; omega
              have hsum_le5 : ∑ x ∈ M, (R1w.filter (fun r => G.Adj x r)).card ≤ 5 := by
                calc ∑ x ∈ M, (R1w.filter (fun r => G.Adj x r)).card
                    ≤ ∑ _x ∈ M, 1 := Finset.sum_le_sum fun x hx => hx_le1 x hx
                  _ = M.card := by simp
                  _ = 5 := hM_card
              have hsum_eq : ∑ x ∈ M, (R1w.filter (fun r => G.Adj x r)).card =
                  ∑ r ∈ R1w, (M.filter (fun x => G.Adj x r)).card := by
                simp only [Finset.card_filter]; rw [Finset.sum_comm]
              have hr_sub_M : ∀ r ∈ R1w, G.neighborFinset r ∩ Y ⊆ (R1w.erase r) ∪ M := fun r hr u hu => by
                have hrR0 := (Finset.mem_sdiff.mp hr).1
                have hur := (G.mem_neighborFinset r u).mp (Finset.mem_inter.mp hu).1
                obtain ⟨hsub, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r hrR0
                rcases Finset.mem_union.mp (hsub hu) with h | h
                · by_cases huw : G.Adj w u
                  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp h).2, huw⟩))
                  · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1,
                      Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp h).2, fun hm => huw (Finset.mem_filter.mp hm).2⟩⟩)
                · have huNY := (Finset.mem_filter.mp h).1
                  have hu_new : u ≠ w := fun h1 => (Finset.mem_filter.mp (hR1w_eq ▸ hr)).2.2 w (Finset.mem_insert_self _ _) (h1 ▸ hur.symm)
                  exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hu_new, huNY⟩))
              have hr_M_ge1 : ∀ r ∈ R1w, 1 ≤ (M.filter (fun x => G.Adj x r)).card := fun r hr => by
                have hs : G.neighborFinset r ∩ Y ⊆ (R1w.erase r) ∪ M.filter (fun x => G.Adj x r) := fun u hu => by
                  rcases Finset.mem_union.mp (hr_sub_M r hr hu) with h | h
                  · exact Finset.mem_union_left _ h
                  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, ((G.mem_neighborFinset r u).mp (Finset.mem_inter.mp hu).1).symm⟩)
                have hdisj' : Disjoint (R1w.erase r) (M.filter (fun x => G.Adj x r)) :=
                  Finset.disjoint_left.mpr fun x hx1 hx2 => by
                    have hxR1 := (Finset.mem_erase.mp hx1).2
                    rcases Finset.mem_union.mp (Finset.mem_filter.mp hx2).1 with h | h
                    · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxR1).1).2.2 v0 (Finset.mem_singleton_self _)
                        ((G.mem_neighborFinset v0 x).mp (Finset.mem_inter.mp (Finset.mem_erase.mp h).2).1)
                    · exact (Finset.mem_sdiff.mp hxR1).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxR1).1, (Finset.mem_filter.mp h).2⟩)
                have hc := Finset.card_le_card hs
                rw [Finset.card_union_of_disjoint hdisj', Finset.card_erase_of_mem hr, hR1_3] at hc
                have := hYint r (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).1; omega
              have hr_notA_ge2 : ∀ r ∈ R1w, r ∉ A → 2 ≤ (M.filter (fun x => G.Adj x r)).card := fun r hr hrnA => by
                have hs : G.neighborFinset r ∩ Y ⊆ (R1w.erase r) ∪ M.filter (fun x => G.Adj x r) := fun u hu => by
                  rcases Finset.mem_union.mp (hr_sub_M r hr hu) with h | h
                  · exact Finset.mem_union_left _ h
                  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, ((G.mem_neighborFinset r u).mp (Finset.mem_inter.mp hu).1).symm⟩)
                have hdisj' : Disjoint (R1w.erase r) (M.filter (fun x => G.Adj x r)) :=
                  Finset.disjoint_left.mpr fun x hx1 hx2 => by
                    have hxR1 := (Finset.mem_erase.mp hx1).2
                    rcases Finset.mem_union.mp (Finset.mem_filter.mp hx2).1 with h | h
                    · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxR1).1).2.2 v0 (Finset.mem_singleton_self _)
                        ((G.mem_neighborFinset v0 x).mp (Finset.mem_inter.mp (Finset.mem_erase.mp h).2).1)
                    · exact (Finset.mem_sdiff.mp hxR1).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxR1).1, (Finset.mem_filter.mp h).2⟩)
                have hc := Finset.card_le_card hs
                rw [Finset.card_union_of_disjoint hdisj', Finset.card_erase_of_mem hr, hR1_3] at hc
                have := hYdeg4 r (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).1 hrnA; omega
              have hex_r_fullA : ∃ r ∈ R1w, r ∈ A ∧ (M.filter (fun x => G.Adj x r)).card = 1 := by
                by_contra hno; push Not at hno
                have hall_ge2 : ∀ r ∈ R1w, 2 ≤ (M.filter (fun x => G.Adj x r)).card := fun r hr => by
                  by_cases hrA : r ∈ A
                  · have := hr_M_ge1 r hr; have := hno r hr hrA; omega
                  · exact hr_notA_ge2 r hr hrA
                have hge6 : 6 ≤ ∑ r ∈ R1w, (M.filter (fun x => G.Adj x r)).card := by
                  calc 6 = ∑ _r ∈ R1w, 2 := by rw [Finset.sum_const, hR1_3, smul_eq_mul]
                    _ ≤ ∑ r ∈ R1w, (M.filter (fun x => G.Adj x r)).card := Finset.sum_le_sum fun r hr => hall_ge2 r hr
                omega
              obtain ⟨r1, hr1R1, hr1A, hr1_eq1⟩ := hex_r_fullA
              have hr1Y := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr1R1).1).1
              obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hr1_eq1]; omega : 0 < (M.filter (fun x => G.Adj x r1)).card)
              have hxM := (Finset.mem_filter.mp hx).1
              have hxr1 := (Finset.mem_filter.mp hx).2
              have hr1_all : ∀ r ∈ R1w.erase r1, G.Adj r1 r := by
                have hs : G.neighborFinset r1 ∩ Y ⊆ R1w.erase r1 ∪ {x} := fun u hu => by
                  rcases Finset.mem_union.mp (hr_sub_M r1 hr1R1 hu) with h | h
                  · exact Finset.mem_union_left _ h
                  · have heq : M.filter (fun y => G.Adj y r1) = {x} :=
                      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx) (by rw [Finset.card_singleton]; omega)).symm
                    exact Finset.mem_union_right _ (heq ▸ Finset.mem_filter.mpr ⟨h, ((G.mem_neighborFinset r1 u).mp (Finset.mem_inter.mp hu).1).symm⟩)
                have hdisj' : Disjoint (R1w.erase r1) {x} := Finset.disjoint_singleton_right.mpr fun hm => by
                  have hxR1 := (Finset.mem_erase.mp hm).2
                  rcases Finset.mem_union.mp hxM with h | h
                  · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxR1).1).2.2 v0 (Finset.mem_singleton_self _)
                      ((G.mem_neighborFinset v0 x).mp (Finset.mem_inter.mp (Finset.mem_erase.mp h).2).1)
                  · exact (Finset.mem_sdiff.mp hxR1).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxR1).1, (Finset.mem_filter.mp h).2⟩)
                have heq_all : G.neighborFinset r1 ∩ Y = R1w.erase r1 ∪ {x} :=
                  Finset.eq_of_subset_of_card_le hs (by
                    rw [Finset.card_union_of_disjoint hdisj', Finset.card_singleton, Finset.card_erase_of_mem hr1R1, hR1_3]
                    exact hYint r1 hr1Y)
                intro r hr; exact (G.mem_neighborFinset r1 r).mp (Finset.mem_inter.mp (heq_all ▸ Finset.mem_union_left _ hr)).1
              have hD2c : IsConnectedSet G (insert x D1w) := by
                rcases hM_conn x hxM with hvx | hwx
                · exact isConnectedSet_insert_of_adj G hD1w_conn (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hvx.symm
                · exact isConnectedSet_insert_of_adj G hD1w_conn (Finset.mem_insert_self _ _) hwx.symm
              let D3 := insert r1 (insert x D1w)
              have hD3_card : D3.card ≤ 4 := by
                dsimp only [D3]; have ha := Finset.card_insert_le r1 (insert x D1w)
                have hb := Finset.card_insert_le x D1w; omega
              refine ⟨D3, Finset.insert_subset hr1Y (Finset.insert_subset (hM_sub hxM) (Finset.insert_subset hwY hD0_sub)),
                by omega, isConnectedSet_insert_of_adj G hD2c (Finset.mem_insert_self _ _) hxr1.symm,
                ⟨r1, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hr1A⟩⟩, fun y hy => ?_⟩
              rcases hcov_base y hy with hyD | hyN | hyR
              · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyD)))
              · exact Or.inr ⟨v0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
                  (G.mem_neighborFinset v0 y).mp (Finset.mem_inter.mp hyN).1⟩
              · by_cases hy1 : y = r1
                · exact Or.inl (hy1 ▸ Finset.mem_insert_self _ _)
                · by_cases hyw : G.Adj w y
                  · exact Or.inr ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), hyw⟩
                  · have hyR1 : y ∈ R1w := Finset.mem_sdiff.mpr ⟨hyR, fun hm => hyw (Finset.mem_filter.mp hm).2⟩
                    exact Or.inr ⟨r1, Finset.mem_insert_self _ _, hr1_all y (Finset.mem_erase.mpr ⟨hy1, hyR1⟩)⟩
    · push Not at h2hit
      have hw_le1 : ∀ w ∈ NY, (R0.filter (fun r => G.Adj w r)).card ≤ 1 := fun w hw => by have := h2hit w hw; omega
      have hsum_le4 : ∑ w ∈ NY, (R0.filter (fun r => G.Adj w r)).card ≤ 4 := by
        calc ∑ w ∈ NY, (R0.filter (fun r => G.Adj w r)).card
            ≤ ∑ _w ∈ NY, 1 := Finset.sum_le_sum fun w hw => hw_le1 w hw
          _ = NY.card := by simp
          _ = 4 := hNY4e
      have hsum_eq : ∑ w ∈ NY, (R0.filter (fun r => G.Adj w r)).card =
          ∑ r ∈ R0, (NY.filter (fun w => G.Adj w r)).card := by
        simp only [Finset.card_filter]; rw [Finset.sum_comm]
      by_cases hY9e : Y.card = 9
      · have hR4 : R0.card = 4 := by omega
        by_cases hzero : ∃ r ∈ R0, (NY.filter (fun w => G.Adj w r)).card = 0
        · obtain ⟨r1, hr1R0, hr1z⟩ := hzero
          have hr1Y := (Finset.mem_filter.mp hr1R0).1
          obtain ⟨hsub1, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r1 hr1R0
          have hN_sub : G.neighborFinset r1 ∩ Y ⊆ R0.erase r1 := fun u hu => by
            rcases Finset.mem_union.mp (hsub1 hu) with h | h
            · exact h
            · rw [Finset.card_eq_zero.mp hr1z] at h; exact absurd h (Finset.notMem_empty _)
          have hr1A : r1 ∈ A := by
            by_contra hno
            have hc := Finset.card_le_card hN_sub
            rw [Finset.card_erase_of_mem hr1R0, hR4] at hc
            have := hYdeg4 r1 hr1Y hno; omega
          have hN_eq : G.neighborFinset r1 ∩ Y = R0.erase r1 :=
            Finset.eq_of_subset_of_card_le hN_sub (by rw [Finset.card_erase_of_mem hr1R0, hR4]; exact hYint r1 hr1Y)
          have hr1_all : ∀ r ∈ R0.erase r1, G.Adj r1 r := fun r hr =>
            (G.mem_neighborFinset r1 r).mp (Finset.mem_inter.mp (hN_eq ▸ hr)).1
          obtain ⟨r', hr'R0, w, hwY, hw_notR0, hr'w⟩ :=
            exists_edge_leaving_induce_nc10 G Y hYconn R0 hr1R0 hr1Y
              (show v0 ∉ R0 from fun h => (Finset.mem_filter.mp h).2.1 (Finset.mem_singleton_self _)) hv0Y
          have hwNY : w ∈ NY := by
            by_cases hwv : w = v0
            · exfalso; exact (Finset.mem_filter.mp hr'R0).2.2 v0 (Finset.mem_singleton_self _) (hwv ▸ hr'w).symm
            · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v0 w).mpr (by
                by_contra hno; exact hw_notR0 (Finset.mem_filter.mpr ⟨hwY, fun h1 => hwv (Finset.mem_singleton.mp h1),
                  fun x hx => (Finset.mem_singleton.mp hx).symm ▸ hno⟩)), hwY⟩
          have hvw := (G.mem_neighborFinset v0 w).mp (Finset.mem_inter.mp hwNY).1
          have hne_r'1 : r' ≠ r1 := fun h => by
            have : w ∈ NY.filter (fun u => G.Adj u r1) := Finset.mem_filter.mpr ⟨hwNY, (h ▸ hr'w).symm⟩
            rw [Finset.card_eq_zero.mp hr1z] at this; exact Finset.notMem_empty _ this
          have hr1r' := hr1_all r' (Finset.mem_erase.mpr ⟨hne_r'1, hr'R0⟩)
          let D3 := insert r1 (insert r' (insert w D0))
          have hD3_card : D3.card ≤ 4 := by
            dsimp only [D3, D0]; have ha := Finset.card_insert_le r1 (insert r' (insert w {v0}))
            have hb := Finset.card_insert_le r' (insert w {v0}); have hc := Finset.card_insert_le w {v0}
            rw [Finset.card_singleton] at hc; omega
          have hD3_conn : IsConnectedSet G D3 :=
            isConnectedSet_insert_of_adj G
              (isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_singleton_self _) hvw.symm)
                (Finset.mem_insert_self _ _) hr'w)
              (Finset.mem_insert_self _ _) hr1r'
          refine ⟨D3, Finset.insert_subset hr1Y (Finset.insert_subset (Finset.mem_filter.mp hr'R0).1
            (Finset.insert_subset hwY hD0_sub)), by omega, hD3_conn,
            ⟨r1, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hr1A⟩⟩, fun y hy => ?_⟩
          rcases hcov_base y hy with hyD | hyN | hyR
          · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyD)))
          · exact Or.inr ⟨v0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
              (G.mem_neighborFinset v0 y).mp (Finset.mem_inter.mp hyN).1⟩
          · by_cases hy1 : y = r1
            · exact Or.inl (hy1 ▸ Finset.mem_insert_self _ _)
            · exact Or.inr ⟨r1, Finset.mem_insert_self _ _, hr1_all y (Finset.mem_erase.mpr ⟨hy1, hyR⟩)⟩
        · push Not at hzero
          have hr_ge1 : ∀ r ∈ R0, 1 ≤ (NY.filter (fun w => G.Adj w r)).card := fun r hr => Nat.pos_of_ne_zero (hzero r hr)
          have hr_eq1 : ∀ r ∈ R0, (NY.filter (fun w => G.Adj w r)).card = 1 := fun r hr => by
            by_contra hne
            have h2 : 2 ≤ (NY.filter (fun w => G.Adj w r)).card := by have := hr_ge1 r hr; omega
            have hsum_ge5 : 5 ≤ ∑ x ∈ R0, (NY.filter (fun w => G.Adj w x)).card := by
              have h1 : ∑ x ∈ R0.erase r, 1 ≤ ∑ x ∈ R0.erase r, (NY.filter (fun w => G.Adj w x)).card :=
                Finset.sum_le_sum fun x hx => hr_ge1 x (Finset.mem_erase.mp hx).2
              rw [Finset.sum_const, Finset.card_erase_of_mem hr, hR4, smul_eq_mul, mul_one] at h1
              rw [← Finset.add_sum_erase R0 _ hr]; omega
            omega
          have hw_eq1 : ∀ w ∈ NY, (R0.filter (fun r => G.Adj w r)).card = 1 := fun w hw => by
            by_contra hne
            have h0 : (R0.filter (fun r => G.Adj w r)).card = 0 := by have := hw_le1 w hw; omega
            have hsum_le3 : ∑ x ∈ NY, (R0.filter (fun r => G.Adj x r)).card ≤ 3 := by
              rw [← Finset.add_sum_erase NY _ hw, h0, zero_add]
              calc ∑ x ∈ NY.erase w, (R0.filter (fun r => G.Adj x r)).card
                  ≤ ∑ _x ∈ NY.erase w, 1 := Finset.sum_le_sum fun x hx => hw_le1 x (Finset.mem_erase.mp hx).2
                _ = (NY.erase w).card := by simp
                _ = 3 := by rw [Finset.card_erase_of_mem hw, hNY4e]
            have hsum_ge4 : 4 ≤ ∑ r ∈ R0, (NY.filter (fun w => G.Adj w r)).card := by
              calc 4 = ∑ _r ∈ R0, 1 := by rw [Finset.sum_const, hR4, smul_eq_mul, mul_one]
                _ ≤ ∑ r ∈ R0, (NY.filter (fun w => G.Adj w r)).card := Finset.sum_le_sum fun r hr => hr_ge1 r hr
            omega
          obtain ⟨r1, hr1⟩ := Finset.card_pos.mp (by rw [hw_eq1 a0 ha0NY]; omega : 0 < (R0.filter (fun r => G.Adj a0 r)).card)
          have hr1R0 := (Finset.mem_filter.mp hr1).1
          have ha0r1 := (Finset.mem_filter.mp hr1).2
          have hr1Y := (Finset.mem_filter.mp hr1R0).1
          have hr_R0_ge2 : ∀ r ∈ R0, 2 ≤ (G.neighborFinset r ∩ R0.erase r).card := fun r hr => by
            obtain ⟨hsub, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r hr
            have hsub' : G.neighborFinset r ∩ Y ⊆ (G.neighborFinset r ∩ R0.erase r) ∪ NY.filter (fun w => G.Adj w r) := fun u hu => by
              rcases Finset.mem_union.mp (hsub hu) with h | h
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1, h⟩)
              · exact Finset.mem_union_right _ h
            have hc := (Finset.card_le_card hsub').trans (Finset.card_union_le _ _)
            rw [hr_eq1 r hr] at hc; have := hYint r (Finset.mem_filter.mp hr).1; omega
          by_cases hall1 : ∀ r ∈ R0.erase r1, G.Adj r1 r
          · let D2 := insert r1 (insert a0 D0)
            have hD2_card : D2.card ≤ 4 := by
              dsimp only [D2, D0]; have ha := Finset.card_insert_le r1 (insert a0 {v0})
              have hb := Finset.card_insert_le a0 {v0}; rw [Finset.card_singleton] at hb; omega
            refine ⟨D2, Finset.insert_subset hr1Y (Finset.insert_subset ha0Y hD0_sub), by omega,
              isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_singleton_self _) ha0v0)
                (Finset.mem_insert_self _ _) ha0r1.symm,
              ⟨a0, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ha0A⟩⟩, fun y hy => ?_⟩
            rcases hcov_base y hy with hyD | hyN | hyR
            · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyD))
            · exact Or.inr ⟨v0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
                (G.mem_neighborFinset v0 y).mp (Finset.mem_inter.mp hyN).1⟩
            · by_cases hy1 : y = r1
              · exact Or.inl (hy1 ▸ Finset.mem_insert_self _ _)
              · exact Or.inr ⟨r1, Finset.mem_insert_self _ _, hall1 y (Finset.mem_erase.mpr ⟨hy1, hyR⟩)⟩
          · push Not at hall1
            obtain ⟨r4, hr4e, hr14⟩ := hall1
            have hr4R0 := (Finset.mem_erase.mp hr4e).2
            have hpair_sub : (G.neighborFinset r1 ∩ R0.erase r1) ⊆ (R0.erase r1).erase r4 := fun u hu =>
              Finset.mem_erase.mpr ⟨fun h => hr14 (h ▸ (G.mem_neighborFinset r1 u).mp (Finset.mem_inter.mp hu).1),
                (Finset.mem_inter.mp hu).2⟩
            have h4_sub : (G.neighborFinset r4 ∩ R0.erase r4) ⊆ (R0.erase r1).erase r4 := fun u hu =>
              Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_inter.mp hu).2).1,
                Finset.mem_erase.mpr ⟨fun h => hr14 (h ▸ (G.mem_neighborFinset r4 u).mp (Finset.mem_inter.mp hu).1).symm,
                  (Finset.mem_erase.mp (Finset.mem_inter.mp hu).2).2⟩⟩
            have hcard2 : ((R0.erase r1).erase r4).card = 2 := by
              rw [Finset.card_erase_of_mem hr4e, Finset.card_erase_of_mem hr1R0, hR4]
            have h1eq : G.neighborFinset r1 ∩ R0.erase r1 = (R0.erase r1).erase r4 :=
              Finset.eq_of_subset_of_card_le hpair_sub (by rw [hcard2]; exact hr_R0_ge2 r1 hr1R0)
            have h4eq : G.neighborFinset r4 ∩ R0.erase r4 = (R0.erase r1).erase r4 :=
              Finset.eq_of_subset_of_card_le h4_sub (by rw [hcard2]; exact hr_R0_ge2 r4 hr4R0)
            obtain ⟨r2, hr2m⟩ := Finset.card_pos.mp (by rw [hcard2]; omega : 0 < ((R0.erase r1).erase r4).card)
            have hr2R0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr2m).2).2
            have hr2Y := (Finset.mem_filter.mp hr2R0).1
            have hr12 : G.Adj r1 r2 := (G.mem_neighborFinset r1 r2).mp (Finset.mem_inter.mp (h1eq ▸ hr2m)).1
            have hr42 : G.Adj r4 r2 := (G.mem_neighborFinset r4 r2).mp (Finset.mem_inter.mp (h4eq ▸ hr2m)).1
            let D3 := insert r2 (insert r1 (insert a0 D0))
            have hD3_card : D3.card ≤ 4 := by
              dsimp only [D3, D0]; have ha := Finset.card_insert_le r2 (insert r1 (insert a0 {v0}))
              have hb := Finset.card_insert_le r1 (insert a0 {v0}); have hc := Finset.card_insert_le a0 {v0}
              rw [Finset.card_singleton] at hc; omega
            refine ⟨D3, Finset.insert_subset hr2Y (Finset.insert_subset hr1Y (Finset.insert_subset ha0Y hD0_sub)),
              by omega, isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G
                (isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_singleton_self _) ha0v0)
                (Finset.mem_insert_self _ _) ha0r1.symm) (Finset.mem_insert_self _ _) hr12.symm,
              ⟨a0, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), ha0A⟩⟩,
              fun y hy => ?_⟩
            rcases hcov_base y hy with hyD | hyN | hyR
            · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyD)))
            · exact Or.inr ⟨v0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
                (G.mem_neighborFinset v0 y).mp (Finset.mem_inter.mp hyN).1⟩
            · by_cases hy1 : y = r1
              · exact Or.inl (hy1 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              · by_cases hy4 : y = r4
                · exact Or.inr ⟨r2, Finset.mem_insert_self _ _, hy4 ▸ hr42.symm⟩
                · exact Or.inr ⟨r1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
                    (G.mem_neighborFinset r1 y).mp (Finset.mem_inter.mp (h1eq ▸ Finset.mem_erase.mpr ⟨hy4, Finset.mem_erase.mpr ⟨hy1, hyR⟩⟩)).1⟩
      · have hY10e : Y.card = 10 := by omega
        have hR5 : R0.card = 5 := by omega
        obtain ⟨r1, hr1R0, hr1z⟩ := nc10_zero_NY_of_sum G NY R0 (by omega) hw_le1
        have hr1Y := (Finset.mem_filter.mp hr1R0).1
        obtain ⟨r', hr'R0, w, hwY, hw_notR0, hr'w⟩ :=
          exists_edge_leaving_induce_nc10 G Y hYconn R0 hr1R0 hr1Y
            (show v0 ∉ R0 from fun h => (Finset.mem_filter.mp h).2.1 (Finset.mem_singleton_self _)) hv0Y
        have hwNY : w ∈ NY := by
          by_cases hwv : w = v0
          · exfalso; exact (Finset.mem_filter.mp hr'R0).2.2 v0 (Finset.mem_singleton_self _) (hwv ▸ hr'w).symm
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v0 w).mpr (by
              by_contra hno; exact hw_notR0 (Finset.mem_filter.mpr ⟨hwY, fun h1 => hwv (Finset.mem_singleton.mp h1),
                fun x hx => (Finset.mem_singleton.mp hx).symm ▸ hno⟩)), hwY⟩
        have hvw := (G.mem_neighborFinset v0 w).mp (Finset.mem_inter.mp hwNY).1
        have hr'Y := (Finset.mem_filter.mp hr'R0).1
        have hne_r'1 : r' ≠ r1 := fun h => by
          have : w ∈ NY.filter (fun u => G.Adj u r1) := Finset.mem_filter.mpr ⟨hwNY, (h ▸ hr'w).symm⟩
          rw [Finset.card_eq_zero.mp hr1z] at this; exact Finset.notMem_empty _ this
        obtain ⟨hsub1, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r1 hr1R0
        have hr1_sub : G.neighborFinset r1 ∩ Y ⊆ R0.erase r1 := fun u hu => by
          rcases Finset.mem_union.mp (hsub1 hu) with h | h
          · exact h
          · rw [Finset.card_eq_zero.mp hr1z] at h; exact absurd h (Finset.notMem_empty _)
        have hdeg_r1 : 3 ≤ (G.neighborFinset r1 ∩ R0.erase r1).card := by
          have hc := Finset.card_le_card (Finset.subset_inter Finset.inter_subset_left hr1_sub :
            G.neighborFinset r1 ∩ Y ⊆ G.neighborFinset r1 ∩ R0.erase r1)
          have := hYint r1 hr1Y; omega
        by_cases hr'r1 : G.Adj r' r1
        · let D3 := insert r1 (insert r' (insert w D0))
          have hD3_card : D3.card ≤ 4 := by
            dsimp only [D3, D0]; have ha := Finset.card_insert_le r1 (insert r' (insert w {v0}))
            have hb := Finset.card_insert_le r' (insert w {v0}); have hc := Finset.card_insert_le w {v0}
            rw [Finset.card_singleton] at hc; omega
          have hD3_conn : IsConnectedSet G D3 :=
            isConnectedSet_insert_of_adj G
              (isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_singleton_self _) hvw.symm)
                (Finset.mem_insert_self _ _) hr'w)
              (Finset.mem_insert_self _ _) hr'r1.symm
          let R3 := Y.filter (fun y => y ∉ D3 ∧ ∀ d ∈ D3, ¬ G.Adj d y)
          have hR3_sub : R3 ⊆ (R0.erase r1) \ (G.neighborFinset r1 ∩ R0.erase r1) := fun r hr => by
            obtain ⟨hrY, hrD3, hrno⟩ := Finset.mem_filter.mp hr
            have hrR0 : r ∈ R0 := Finset.mem_filter.mpr ⟨hrY,
              fun h => hrD3 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))),
              fun d hd => hrno d (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd)))⟩
            have hne1 : r ≠ r1 := fun h => hrD3 (h ▸ Finset.mem_insert_self _ _)
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne1, hrR0⟩, fun hm =>
              hrno r1 (Finset.mem_insert_self _ _) ((G.mem_neighborFinset r1 r).mp (Finset.mem_inter.mp hm).1)⟩
          have hR3_le : R3.card ≤ 1 := by
            have h1 := Finset.card_le_card hR3_sub
            rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, Finset.card_erase_of_mem hr1R0, hR5] at h1; omega
          by_cases hD3_A : (D3 ∩ A).Nonempty
          · exact hfinish D3 (Finset.insert_subset hr1Y (Finset.insert_subset hr'Y (Finset.insert_subset hwY hD0_sub)))
              hD3_A hD3_conn (by omega) R3 rfl (by omega)
          · by_cases hR3_0 : R3.card = 0
            · exact hfinish (insert a0 D3) (Finset.insert_subset ha0Y (Finset.insert_subset hr1Y
                (Finset.insert_subset hr'Y (Finset.insert_subset hwY hD0_sub))))
                ⟨a0, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, ha0A⟩⟩
                (isConnectedSet_insert_of_adj G hD3_conn (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))) ha0v0)
                (by have := Finset.card_insert_le a0 D3; omega)
                (Y.filter (fun y => y ∉ insert a0 D3 ∧ ∀ d ∈ insert a0 D3, ¬ G.Adj d y)) rfl
                (by
                  have hs : Y.filter (fun y => y ∉ insert a0 D3 ∧ ∀ d ∈ insert a0 D3, ¬ G.Adj d y) ⊆ R3 := fun y hy => by
                    obtain ⟨hyY, hyD, hyno⟩ := Finset.mem_filter.mp hy
                    exact Finset.mem_filter.mpr ⟨hyY, fun h => hyD (Finset.mem_insert_of_mem h),
                      fun d hd => hyno d (Finset.mem_insert_of_mem hd)⟩
                  have := (Finset.card_le_card hs).trans (by omega : R3.card ≤ 0)
                  have := Finset.card_insert_le a0 D3; omega)
            · have hR3_1 : R3.card = 1 := by omega
              obtain ⟨r_miss, hrm_eq⟩ := Finset.card_eq_one.mp hR3_1
              have hrm_R3 : r_miss ∈ R3 := hrm_eq ▸ Finset.mem_singleton_self _
              have hrm_R0 : r_miss ∈ R0 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hR3_sub hrm_R3)).1).2
              have hrm_Y := (Finset.mem_filter.mp hrm_R0).1
              have hrm_ne1 : r_miss ≠ r1 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hR3_sub hrm_R3)).1).1
              have hrm_ner' : r_miss ≠ r' := fun h => (Finset.mem_filter.mp hrm_R3).2.1
                (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              have hrm_no1 : ¬ G.Adj r1 r_miss := (Finset.mem_filter.mp hrm_R3).2.2 r1 (Finset.mem_insert_self _ _)
              have hrm_nor' : ¬ G.Adj r' r_miss := (Finset.mem_filter.mp hrm_R3).2.2 r'
                (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              have hrm_now : ¬ G.Adj w r_miss := (Finset.mem_filter.mp hrm_R3).2.2 w
                (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
              have hwa0 : w ≠ a0 := fun h => hD3_A ⟨w, Finset.mem_inter.mpr
                ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), h ▸ ha0A⟩⟩
              have hr1_eq3 : G.neighborFinset r1 ∩ Y = ((R0.erase r1).erase r_miss) := by
                refine Finset.eq_of_subset_of_card_le (fun u hu => Finset.mem_erase.mpr
                  ⟨fun h => hrm_no1 (h ▸ (G.mem_neighborFinset r1 u).mp (Finset.mem_inter.mp hu).1), hr1_sub hu⟩) ?_
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hrm_ne1, hrm_R0⟩),
                    Finset.card_erase_of_mem hr1R0, hR5]; exact hYint r1 hr1Y
              have hr1_cov3 : ∀ r ∈ (R0.erase r1).erase r_miss, G.Adj r1 r := fun r hr =>
                (G.mem_neighborFinset r1 r).mp (Finset.mem_inter.mp (hr1_eq3 ▸ hr)).1
              have hrem2_card : (((R0.erase r1).erase r_miss).erase r').card = 2 := by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hrm_ner'.symm, Finset.mem_erase.mpr ⟨hne_r'1, hr'R0⟩⟩),
                    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hrm_ne1, hrm_R0⟩), Finset.card_erase_of_mem hr1R0, hR5]
              obtain ⟨r2, r3, hne23, hr23_eq⟩ := Finset.card_eq_two.mp hrem2_card
              have hr2m : r2 ∈ ((R0.erase r1).erase r_miss).erase r' := hr23_eq ▸ Finset.mem_insert_self _ _
              have hr3m : r3 ∈ ((R0.erase r1).erase r_miss).erase r' := hr23_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              have hr2R0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr2m).2).2).2
              have hr3R0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr3m).2).2).2
              have hr2Y := (Finset.mem_filter.mp hr2R0).1; have hr3Y := (Finset.mem_filter.mp hr3R0).1
              have h12 : G.Adj r1 r2 := hr1_cov3 r2 (Finset.mem_erase.mp hr2m).2
              have h13 : G.Adj r1 r3 := hr1_cov3 r3 (Finset.mem_erase.mp hr3m).2
              have hR0_5cases : ∀ r ∈ R0, r = r1 ∨ r = r' ∨ r = r_miss ∨ r = r2 ∨ r = r3 := fun r hr => by
                by_cases h1 : r = r1
                · exact Or.inl h1
                · by_cases hm : r = r_miss
                  · exact Or.inr (Or.inr (Or.inl hm))
                  · by_cases hr' : r = r'
                    · exact Or.inr (Or.inl hr')
                    · have hm3 : r ∈ ((R0.erase r1).erase r_miss).erase r' :=
                        Finset.mem_erase.mpr ⟨hr', Finset.mem_erase.mpr ⟨hm, Finset.mem_erase.mpr ⟨h1, hr⟩⟩⟩
                      rw [hr23_eq, Finset.mem_insert, Finset.mem_singleton] at hm3
                      rcases hm3 with rfl | rfl <;> [exact Or.inr (Or.inr (Or.inr (Or.inl rfl))); exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))]
              have hW_card : ((NY.erase a0).erase w).card = 2 := by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwa0, hwNY⟩), Finset.card_erase_of_mem ha0NY, hNY4e]
              obtain ⟨w1, w2, hnew12, hw12_eq⟩ := Finset.card_eq_two.mp hW_card
              have hw1m : w1 ∈ (NY.erase a0).erase w := hw12_eq ▸ Finset.mem_insert_self _ _
              have hw2m : w2 ∈ (NY.erase a0).erase w := hw12_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              have hw1NY := (Finset.mem_erase.mp (Finset.mem_erase.mp hw1m).2).2
              have hw2NY := (Finset.mem_erase.mp (Finset.mem_erase.mp hw2m).2).2
              have hw1Y := (Finset.mem_inter.mp hw1NY).2; have hw2Y := (Finset.mem_inter.mp hw2NY).2
              have hvw1 := (G.mem_neighborFinset v0 w1).mp (Finset.mem_inter.mp hw1NY).1
              have hvw2 := (G.mem_neighborFinset v0 w2).mp (Finset.mem_inter.mp hw2NY).1
              have hNY_4cases : ∀ u ∈ NY, u = a0 ∨ u = w ∨ u = w1 ∨ u = w2 := fun u hu => by
                by_cases ha : u = a0
                · exact Or.inl ha
                · by_cases hw' : u = w
                  · exact Or.inr (Or.inl hw')
                  · have hm2 : u ∈ (NY.erase a0).erase w := Finset.mem_erase.mpr ⟨hw', Finset.mem_erase.mpr ⟨ha, hu⟩⟩
                    rw [hw12_eq, Finset.mem_insert, Finset.mem_singleton] at hm2
                    rcases hm2 with rfl | rfl <;> [exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))]
              by_cases ha0_rm : G.Adj a0 r_miss
              · let D4 := insert a0 D3
                have hD4_card : D4.card ≤ 5 := by dsimp only [D4]; have := Finset.card_insert_le a0 D3; omega
                refine ⟨D4, Finset.insert_subset ha0Y (Finset.insert_subset hr1Y (Finset.insert_subset hr'Y
                  (Finset.insert_subset hwY hD0_sub))), by omega,
                  isConnectedSet_insert_of_adj G hD3_conn (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))) ha0v0,
                  ⟨a0, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, ha0A⟩⟩, fun y hy => ?_⟩
                rcases hcov_base y hy with hyD | hyN | hyR
                · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyD))))
                · exact Or.inr ⟨v0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))),
                    (G.mem_neighborFinset v0 y).mp (Finset.mem_inter.mp hyN).1⟩
                · rcases hR0_5cases y hyR with rfl | rfl | rfl | rfl | rfl
                  · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                  · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
                  · exact Or.inr ⟨a0, Finset.mem_insert_self _ _, ha0_rm⟩
                  · exact Or.inr ⟨r1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), h12⟩
                  · exact Or.inr ⟨r1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), h13⟩
              · have hrm_sub : G.neighborFinset r_miss ∩ Y ⊆ {w1, w2, r2, r3} := fun u hu => by
                  obtain ⟨hsubm, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r_miss hrm_R0
                  have hur := (G.mem_neighborFinset r_miss u).mp (Finset.mem_inter.mp hu).1
                  rcases Finset.mem_union.mp (hsubm hu) with h | h
                  · have he := Finset.mem_erase.mp h
                    rcases hR0_5cases u he.2 with rfl | rfl | rfl | rfl | rfl
                    · exact absurd hur.symm hrm_no1
                    · exact absurd hur.symm hrm_nor'
                    · exact absurd rfl he.1
                    · simp
                    · simp
                  · rcases hNY_4cases u (Finset.mem_filter.mp h).1 with rfl | rfl | rfl | rfl
                    · exact absurd hur.symm ha0_rm
                    · exact absurd hur.symm hrm_now
                    · simp
                    · simp
                by_cases hrm_A : r_miss ∈ A
                · have hhit_w12 : G.Adj r_miss w1 ∨ G.Adj r_miss w2 := by
                    by_contra hno; push Not at hno
                    have hs : G.neighborFinset r_miss ∩ Y ⊆ {r2, r3} := fun u hu => by
                      have := hrm_sub hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                      rcases this with h | h | h | h
                      · exact absurd (h ▸ (G.mem_neighborFinset r_miss u).mp (Finset.mem_inter.mp hu).1) hno.1
                      · exact absurd (h ▸ (G.mem_neighborFinset r_miss u).mp (Finset.mem_inter.mp hu).1) hno.2
                      · simp [h]
                      · simp [h]
                    have hc := Finset.card_le_card hs; have hc2 : ({r2, r3} : Finset V).card ≤ 2 := by
                      have := Finset.card_insert_le r2 {r3}; rw [Finset.card_singleton] at this; omega
                    have := hYint r_miss hrm_Y; omega
                  have hhit_r23 : G.Adj r_miss r2 ∨ G.Adj r_miss r3 := by
                    by_contra hno; push Not at hno
                    have hs : G.neighborFinset r_miss ∩ Y ⊆ {w1, w2} := fun u hu => by
                      have := hrm_sub hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                      rcases this with h | h | h | h
                      · simp [h]
                      · simp [h]
                      · exact absurd (h ▸ (G.mem_neighborFinset r_miss u).mp (Finset.mem_inter.mp hu).1) hno.1
                      · exact absurd (h ▸ (G.mem_neighborFinset r_miss u).mp (Finset.mem_inter.mp hu).1) hno.2
                    have hc := Finset.card_le_card hs; have hc2 : ({w1, w2} : Finset V).card ≤ 2 := by
                      have := Finset.card_insert_le w1 {w2}; rw [Finset.card_singleton] at this; omega
                    have := hYint r_miss hrm_Y; omega
                  obtain ⟨wx, hwxNY, hwxY, hvwx, hrmwx⟩ : ∃ wx ∈ NY, wx ∈ Y ∧ G.Adj v0 wx ∧ G.Adj r_miss wx := by
                    rcases hhit_w12 with h1 | h2
                    · exact ⟨w1, hw1NY, hw1Y, hvw1, h1⟩
                    · exact ⟨w2, hw2NY, hw2Y, hvw2, h2⟩
                  obtain ⟨rx, hrxY, h1rx, hrmrx⟩ : ∃ rx ∈ Y, G.Adj r1 rx ∧ G.Adj r_miss rx := by
                    rcases hhit_r23 with h2 | h3
                    · exact ⟨r2, hr2Y, h12, h2⟩
                    · exact ⟨r3, hr3Y, h13, h3⟩
                  let D4 := insert r1 (insert rx (insert r_miss (insert wx D0)))
                  have hD4_card : D4.card ≤ 5 := by
                    dsimp only [D4, D0]; have ha := Finset.card_insert_le r1 (insert rx (insert r_miss (insert wx {v0})))
                    have hb := Finset.card_insert_le rx (insert r_miss (insert wx {v0}))
                    have hc := Finset.card_insert_le r_miss (insert wx {v0}); have hd := Finset.card_insert_le wx {v0}
                    rw [Finset.card_singleton] at hd; omega
                  refine ⟨D4, Finset.insert_subset hr1Y (Finset.insert_subset hrxY (Finset.insert_subset hrm_Y
                    (Finset.insert_subset hwxY hD0_sub))), by omega,
                    isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G
                      (isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_singleton_self _) hvwx.symm)
                      (Finset.mem_insert_self _ _) hrmwx) (Finset.mem_insert_self _ _) hrmrx.symm)
                      (Finset.mem_insert_self _ _) h1rx,
                    ⟨r_miss, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), hrm_A⟩⟩,
                    fun y hy => ?_⟩
                  rcases hcov_base y hy with hyD | hyN | hyR
                  · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyD))))
                  · exact Or.inr ⟨v0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))),
                      (G.mem_neighborFinset v0 y).mp (Finset.mem_inter.mp hyN).1⟩
                  · rcases hR0_5cases y hyR with rfl | rfl | rfl | rfl | rfl
                    · exact Or.inl (Finset.mem_insert_self _ _)
                    · exact Or.inr ⟨r1, Finset.mem_insert_self _ _, hr'r1.symm⟩
                    · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
                    · exact Or.inr ⟨r1, Finset.mem_insert_self _ _, h12⟩
                    · exact Or.inr ⟨r1, Finset.mem_insert_self _ _, h13⟩
                · have hrm_all4 : G.neighborFinset r_miss ∩ Y = {w1, w2, r2, r3} :=
                    Finset.eq_of_subset_of_card_le hrm_sub (by
                      have hc4 : ({w1, w2, r2, r3} : Finset V).card ≤ 4 := by
                        have ha := Finset.card_insert_le w1 {w2, r2, r3}; have hb := Finset.card_insert_le w2 {r2, r3}
                        have hc := Finset.card_insert_le r2 {r3}; rw [Finset.card_singleton] at hc; omega
                      exact hc4.trans (hYdeg4 r_miss hrm_Y hrm_A))
                  have hrm_w1 : G.Adj r_miss w1 := (G.mem_neighborFinset r_miss w1).mp
                    (Finset.mem_inter.mp (hrm_all4.symm ▸ (by simp : _ ∈ ({w1, w2, r2, r3} : Finset V)))).1
                  have hrm_w2 : G.Adj r_miss w2 := (G.mem_neighborFinset r_miss w2).mp
                    (Finset.mem_inter.mp (hrm_all4.symm ▸ (by simp : _ ∈ ({w1, w2, r2, r3} : Finset V)))).1
                  have hrm_r2 : G.Adj r_miss r2 := (G.mem_neighborFinset r_miss r2).mp
                    (Finset.mem_inter.mp (hrm_all4.symm ▸ (by simp : _ ∈ ({w1, w2, r2, r3} : Finset V)))).1
                  have hrm_r3 : G.Adj r_miss r3 := (G.mem_neighborFinset r_miss r3).mp
                    (Finset.mem_inter.mp (hrm_all4.symm ▸ (by simp : _ ∈ ({w1, w2, r2, r3} : Finset V)))).1
                  have hr'_r23_case : ∀ (ra rb : V), ra ∈ Y → G.Adj r' ra → G.Adj r1 ra → G.Adj r_miss ra → G.Adj r_miss rb →
                      (ra = r2 ∧ rb = r3 ∨ ra = r3 ∧ rb = r2) →
                      ∃ DY : Finset V, DY ⊆ Y ∧ DY.card ≤ 5 ∧ IsConnectedSet G DY ∧
                        (DY ∩ A).Nonempty ∧ ∀ y ∈ Y, y ∈ DY ∨ ∃ d ∈ DY, G.Adj d y :=
                      fun ra rb hraY hr'ra h1ra hrmra hrmrb hcases => by
                    let D4 := insert ra (insert r_miss (insert w1 (insert a0 D0)))
                    have hD4_card : D4.card ≤ 5 := by
                      dsimp only [D4, D0]; have ha := Finset.card_insert_le ra (insert r_miss (insert w1 (insert a0 {v0})))
                      have hb := Finset.card_insert_le r_miss (insert w1 (insert a0 {v0}))
                      have hc := Finset.card_insert_le w1 (insert a0 {v0}); have hd := Finset.card_insert_le a0 {v0}
                      rw [Finset.card_singleton] at hd; omega
                    refine ⟨D4, Finset.insert_subset hraY (Finset.insert_subset hrm_Y (Finset.insert_subset hw1Y
                      (Finset.insert_subset ha0Y hD0_sub))), by omega,
                      isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G
                        (isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_singleton_self _) ha0v0)
                        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hvw1.symm)
                        (Finset.mem_insert_self _ _) hrm_w1)
                        (Finset.mem_insert_self _ _) hrmra.symm,
                      ⟨a0, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))), ha0A⟩⟩, fun y hy => ?_⟩
                    rcases hcov_base y hy with hyD | hyN | hyR
                    · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyD))))
                    · exact Or.inr ⟨v0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))),
                        (G.mem_neighborFinset v0 y).mp (Finset.mem_inter.mp hyN).1⟩
                    · rcases hR0_5cases y hyR with rfl | rfl | rfl | rfl | rfl
                      · exact Or.inr ⟨ra, Finset.mem_insert_self _ _, h1ra.symm⟩
                      · exact Or.inr ⟨ra, Finset.mem_insert_self _ _, hr'ra.symm⟩
                      · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                      · rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                        · exact Or.inl (Finset.mem_insert_self _ _)
                        · exact Or.inr ⟨r_miss, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hrmrb⟩
                      · rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                        · exact Or.inr ⟨r_miss, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hrmrb⟩
                        · exact Or.inl (Finset.mem_insert_self _ _)
                  by_cases hr'2 : G.Adj r' r2
                  · obtain ⟨DY, h1, h2, h3, h4, h5⟩ := hr'_r23_case r2 r3 hr2Y hr'2 h12 hrm_r2 hrm_r3 (Or.inl ⟨rfl, rfl⟩)
                    exact ⟨DY, h1, by omega, h3, h4, h5⟩
                  · by_cases hr'3 : G.Adj r' r3
                    · obtain ⟨DY, h1, h2, h3, h4, h5⟩ := hr'_r23_case r3 r2 hr3Y hr'3 h13 hrm_r3 hrm_r2 (Or.inr ⟨rfl, rfl⟩)
                      exact ⟨DY, h1, by omega, h3, h4, h5⟩
                    · have hw1_nor' : ¬ G.Adj w1 r' := fun h => by
                        have h2 : 2 ≤ (R0.filter (fun x => G.Adj w1 x)).card := Finset.one_lt_card.mpr
                          ⟨r_miss, Finset.mem_filter.mpr ⟨hrm_R0, hrm_w1.symm⟩, r', Finset.mem_filter.mpr ⟨hr'R0, h⟩, hrm_ner'⟩
                        have := hw_le1 w1 hw1NY; omega
                      have hw2_nor' : ¬ G.Adj w2 r' := fun h => by
                        have h2 : 2 ≤ (R0.filter (fun x => G.Adj w2 x)).card := Finset.one_lt_card.mpr
                          ⟨r_miss, Finset.mem_filter.mpr ⟨hrm_R0, hrm_w2.symm⟩, r', Finset.mem_filter.mpr ⟨hr'R0, h⟩, hrm_ner'⟩
                        have := hw_le1 w2 hw2NY; omega
                      have hr'_sub : G.neighborFinset r' ∩ Y ⊆ {a0, w, r1} := fun u hu => by
                        obtain ⟨hsub', _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r' hr'R0
                        have hur := (G.mem_neighborFinset r' u).mp (Finset.mem_inter.mp hu).1
                        rcases Finset.mem_union.mp (hsub' hu) with h | h
                        · have he := Finset.mem_erase.mp h
                          rcases hR0_5cases u he.2 with rfl | rfl | rfl | rfl | rfl
                          · simp
                          · exact absurd rfl he.1
                          · exact absurd hur hrm_nor'
                          · exact absurd hur hr'2
                          · exact absurd hur hr'3
                        · rcases hNY_4cases u (Finset.mem_filter.mp h).1 with rfl | rfl | rfl | rfl
                          · simp
                          · simp
                          · exact absurd hur.symm hw1_nor'
                          · exact absurd hur.symm hw2_nor'
                      have hr'_eq3 : G.neighborFinset r' ∩ Y = {a0, w, r1} :=
                        Finset.eq_of_subset_of_card_le hr'_sub (by
                          have hc3 : ({a0, w, r1} : Finset V).card ≤ 3 := by
                            have ha := Finset.card_insert_le a0 {w, r1}; have hb := Finset.card_insert_le w {r1}
                            rw [Finset.card_singleton] at hb; omega
                          exact hc3.trans (hYint r' hr'Y))
                      have ha0r' : G.Adj a0 r' := ((G.mem_neighborFinset r' a0).mp
                        (Finset.mem_inter.mp (hr'_eq3.symm ▸ (by simp : _ ∈ ({a0, w, r1} : Finset V)))).1).symm
                      let D3' := insert r1 (insert r' (insert a0 D0))
                      have hD3'_card : D3'.card ≤ 4 := by
                        dsimp only [D3', D0]; have ha := Finset.card_insert_le r1 (insert r' (insert a0 {v0}))
                        have hb := Finset.card_insert_le r' (insert a0 {v0}); have hc := Finset.card_insert_le a0 {v0}
                        rw [Finset.card_singleton] at hc; omega
                      have hD3'_conn : IsConnectedSet G D3' :=
                        isConnectedSet_insert_of_adj G
                          (isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_singleton_self _) ha0v0)
                            (Finset.mem_insert_self _ _) ha0r'.symm)
                          (Finset.mem_insert_self _ _) hr'r1.symm
                      let R3' := Y.filter (fun y => y ∉ D3' ∧ ∀ d ∈ D3', ¬ G.Adj d y)
                      have hR3'_sub : R3' ⊆ {r_miss} := fun y hy => by
                        obtain ⟨hyY, hyD, hyno⟩ := Finset.mem_filter.mp hy
                        rcases hcov_base y hyY with hyD0 | hyN | hyR
                        · exact absurd (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyD0))) hyD
                        · exact absurd ((G.mem_neighborFinset v0 y).mp (Finset.mem_inter.mp hyN).1)
                            (hyno v0 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
                        · rcases hR0_5cases y hyR with rfl | rfl | rfl | rfl | rfl
                          · exact absurd (Finset.mem_insert_self _ _) hyD
                          · exact absurd (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hyD
                          · exact Finset.mem_singleton_self _
                          · exact absurd h12 (hyno r1 (Finset.mem_insert_self _ _))
                          · exact absurd h13 (hyno r1 (Finset.mem_insert_self _ _))
                      have hR3'_le : R3'.card ≤ 1 := (Finset.card_le_card hR3'_sub).trans (by rw [Finset.card_singleton])
                      exact hfinish D3' (Finset.insert_subset hr1Y (Finset.insert_subset hr'Y (Finset.insert_subset ha0Y hD0_sub)))
                        ⟨a0, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), ha0A⟩⟩
                        hD3'_conn (by omega) R3' rfl (by omega)
        · have hr1_sub2 : G.neighborFinset r1 ∩ Y ⊆ (R0.erase r1).erase r' := fun u hu =>
            Finset.mem_erase.mpr ⟨fun h => hr'r1 (h ▸ (G.mem_neighborFinset r1 u).mp (Finset.mem_inter.mp hu).1).symm, hr1_sub hu⟩
          have hr1_eq2 : G.neighborFinset r1 ∩ Y = (R0.erase r1).erase r' :=
            Finset.eq_of_subset_of_card_le hr1_sub2 (by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_r'1, hr'R0⟩), Finset.card_erase_of_mem hr1R0, hR5]; exact hYint r1 hr1Y)
          have hr1_deg3 : (G.neighborFinset r1 ∩ Y).card = 3 := by
            rw [hr1_eq2, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_r'1, hr'R0⟩), Finset.card_erase_of_mem hr1R0, hR5]
          have hr1A : r1 ∈ A := by by_contra hno; have := hYdeg4 r1 hr1Y hno; omega
          have hr1_all3 : ∀ r ∈ (R0.erase r1).erase r', G.Adj r1 r := fun r hr =>
            (G.mem_neighborFinset r1 r).mp (Finset.mem_inter.mp (hr1_eq2 ▸ hr)).1
          by_cases hr'_hit : ∃ r2 ∈ (R0.erase r1).erase r', G.Adj r' r2
          · obtain ⟨r2, hr2m, hr'2⟩ := hr'_hit
            have hr2R0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr2m).2).2
            have hr2Y := (Finset.mem_filter.mp hr2R0).1
            have hr12 := hr1_all3 r2 hr2m
            let D4 := insert r1 (insert r2 (insert r' (insert w D0)))
            have hD4_card : D4.card ≤ 5 := by
              dsimp only [D4, D0]; have ha := Finset.card_insert_le r1 (insert r2 (insert r' (insert w {v0})))
              have hb := Finset.card_insert_le r2 (insert r' (insert w {v0}))
              have hc := Finset.card_insert_le r' (insert w {v0}); have hd := Finset.card_insert_le w {v0}
              rw [Finset.card_singleton] at hd; omega
            refine ⟨D4, Finset.insert_subset hr1Y (Finset.insert_subset hr2Y (Finset.insert_subset hr'Y
              (Finset.insert_subset hwY hD0_sub))), by omega,
              isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G
                (isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_singleton_self _) hvw.symm)
                (Finset.mem_insert_self _ _) hr'w) (Finset.mem_insert_self _ _) hr'2.symm)
                (Finset.mem_insert_self _ _) hr12,
              ⟨r1, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hr1A⟩⟩, fun y hy => ?_⟩
            rcases hcov_base y hy with hyD | hyN | hyR
            · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyD))))
            · exact Or.inr ⟨v0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))),
                (G.mem_neighborFinset v0 y).mp (Finset.mem_inter.mp hyN).1⟩
            · by_cases hy1 : y = r1
              · exact Or.inl (hy1 ▸ Finset.mem_insert_self _ _)
              · by_cases hyr' : y = r'
                · exact Or.inl (hyr' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
                · exact Or.inr ⟨r1, Finset.mem_insert_self _ _, hr1_all3 y (Finset.mem_erase.mpr ⟨hyr', Finset.mem_erase.mpr ⟨hy1, hyR⟩⟩)⟩
          · push Not at hr'_hit
            obtain ⟨hsub', _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r' hr'R0
            have hr'_sub_NY : G.neighborFinset r' ∩ Y ⊆ NY.filter (fun u => G.Adj u r') := fun u hu => by
              rcases Finset.mem_union.mp (hsub' hu) with h | h
              · have huR0 := (Finset.mem_erase.mp h).2; have hne_ur' := (Finset.mem_erase.mp h).1
                by_cases hu1 : u = r1
                · exact absurd (hu1 ▸ (G.mem_neighborFinset r' u).mp (Finset.mem_inter.mp hu).1) hr'r1
                · exact absurd ((G.mem_neighborFinset r' u).mp (Finset.mem_inter.mp hu).1)
                    (hr'_hit u (Finset.mem_erase.mpr ⟨hne_ur', Finset.mem_erase.mpr ⟨hu1, huR0⟩⟩))
              · exact h
            have hNY_r'_ge3 : 3 ≤ (NY.filter (fun u => G.Adj u r')).card :=
              (hYint r' hr'Y).trans (Finset.card_le_card hr'_sub_NY)
            have hno_r'_rest : ∀ u ∈ NY.filter (fun x => G.Adj x r'), ∀ r ∈ R0.erase r', ¬ G.Adj u r :=
              fun u hu r hr hur => by
                have h2 : 2 ≤ (R0.filter (fun x => G.Adj u x)).card := Finset.one_lt_card.mpr
                  ⟨r', Finset.mem_filter.mpr ⟨hr'R0, (Finset.mem_filter.mp hu).2⟩,
                   r, Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hr).2, hur⟩, (Finset.mem_erase.mp hr).1.symm⟩
                have := hw_le1 u (Finset.mem_filter.mp hu).1; omega
            obtain ⟨r_hit, hr_hit_e, w4, hw4Y, hw4_ne, hrh_w4⟩ :=
              exists_edge_leaving_induce_nc10 G Y hYconn (R0.erase r')
                (Finset.mem_erase.mpr ⟨hne_r'1.symm, hr1R0⟩) hr1Y
                (show v0 ∉ R0.erase r' from fun h => (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2.1 (Finset.mem_singleton_self _)) hv0Y
            have hr_hit_R0 := (Finset.mem_erase.mp hr_hit_e).2
            have hne_rh_r' := (Finset.mem_erase.mp hr_hit_e).1
            have hw4_ner' : w4 ≠ r' := fun h => by
              rw [h] at hrh_w4
              by_cases hrh1 : r_hit = r1
              · exact hr'r1 (hrh1 ▸ hrh_w4).symm
              · exact hr'_hit r_hit (Finset.mem_erase.mpr ⟨hne_rh_r', Finset.mem_erase.mpr ⟨hrh1, hr_hit_R0⟩⟩) hrh_w4.symm
            have hw4NY : w4 ∈ NY := by
              by_cases hwv : w4 = v0
              · exfalso; exact (Finset.mem_filter.mp hr_hit_R0).2.2 v0 (Finset.mem_singleton_self _) (hwv ▸ hrh_w4).symm
              · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v0 w4).mpr (by
                  by_contra hno; exact hw4_ne (Finset.mem_erase.mpr ⟨hw4_ner', Finset.mem_filter.mpr ⟨hw4Y,
                    fun h => hwv (Finset.mem_singleton.mp h), fun x hx => (Finset.mem_singleton.mp hx).symm ▸ hno⟩⟩)), hw4Y⟩
            have hvw4 := (G.mem_neighborFinset v0 w4).mp (Finset.mem_inter.mp hw4NY).1
            have hw4_notr' : ¬ G.Adj w4 r' := fun h => hno_r'_rest w4 (Finset.mem_filter.mpr ⟨hw4NY, h⟩) r_hit hr_hit_e hrh_w4.symm
            have hNY_notr' : (NY.filter (fun u => ¬ G.Adj u r')).card ≤ 1 := by
              have hc := Finset.card_filter_add_card_filter_not (s := NY) (p := fun u => G.Adj u r'); omega
            have hr'A : r' ∈ A := by
              by_contra hno
              have h4 : 4 ≤ (NY.filter (fun u => G.Adj u r')).card :=
                (hYdeg4 r' hr'Y hno).trans (Finset.card_le_card hr'_sub_NY)
              have h0 : (NY.filter (fun u => ¬ G.Adj u r')).card = 0 := by
                have hc := Finset.card_filter_add_card_filter_not (s := NY) (p := fun u => G.Adj u r'); omega
              have hm : w4 ∈ NY.filter (fun u => ¬ G.Adj u r') := Finset.mem_filter.mpr ⟨hw4NY, hw4_notr'⟩
              rw [Finset.card_eq_zero.mp h0] at hm; exact Finset.notMem_empty _ hm
            have hNY_notr'_eq : NY.filter (fun u => ¬ G.Adj u r') = {w4} :=
              (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hw4NY, hw4_notr'⟩))
                (by rw [Finset.card_singleton]; exact hNY_notr')).symm
            have hall_hit_rh : ∀ r ∈ (R0.erase r').erase r_hit, G.Adj r_hit r := fun r hr => by
              have hr_e := (Finset.mem_erase.mp hr).2; have hne_r_rh := (Finset.mem_erase.mp hr).1
              have hrR0 := (Finset.mem_erase.mp hr_e).2; have hrY := (Finset.mem_filter.mp hrR0).1
              have hno_NY_r : ∀ u ∈ NY, ¬ G.Adj u r := fun u hu hur => by
                by_cases hur' : G.Adj u r'
                · exact hno_r'_rest u (Finset.mem_filter.mpr ⟨hu, hur'⟩) r hr_e hur
                · have huw4 : u = w4 := Finset.mem_singleton.mp (hNY_notr'_eq ▸ Finset.mem_filter.mpr ⟨hu, hur'⟩)
                  have h2 : 2 ≤ (R0.filter (fun x => G.Adj w4 x)).card := Finset.one_lt_card.mpr
                    ⟨r_hit, Finset.mem_filter.mpr ⟨hr_hit_R0, hrh_w4.symm⟩,
                     r, Finset.mem_filter.mpr ⟨hrR0, huw4 ▸ hur⟩, hne_r_rh.symm⟩
                  have := hw_le1 w4 hw4NY; omega
              obtain ⟨hsub_r, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl r hrR0
              have hsub_r' : G.neighborFinset r ∩ Y ⊆ (R0.erase r').erase r := fun u hu => by
                rcases Finset.mem_union.mp (hsub_r hu) with h | h
                · refine Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1, Finset.mem_erase.mpr ⟨fun hur' => ?_, (Finset.mem_erase.mp h).2⟩⟩
                  have hur := (G.mem_neighborFinset r u).mp (Finset.mem_inter.mp hu).1; rw [hur'] at hur
                  by_cases h1 : r = r1
                  · exact hr'r1 (h1 ▸ hur).symm
                  · exact hr'_hit r (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr_e).1, Finset.mem_erase.mpr ⟨h1, hrR0⟩⟩) hur.symm
                · exact absurd (Finset.mem_filter.mp h).2 (hno_NY_r u (Finset.mem_filter.mp h).1)
              have hcard_e : ((R0.erase r').erase r).card = 3 := by
                rw [Finset.card_erase_of_mem hr_e, Finset.card_erase_of_mem hr'R0, hR5]
              have heq := Finset.eq_of_subset_of_card_le hsub_r' (by rw [hcard_e]; exact hYint r hrY)
              exact ((G.mem_neighborFinset r r_hit).mp (Finset.mem_inter.mp (heq ▸
                Finset.mem_erase.mpr ⟨hne_r_rh.symm, hr_hit_e⟩)).1).symm
            let D4 := insert r_hit (insert w4 (insert r' (insert w D0)))
            have hD4_card : D4.card ≤ 5 := by
              dsimp only [D4, D0]; have ha := Finset.card_insert_le r_hit (insert w4 (insert r' (insert w {v0})))
              have hb := Finset.card_insert_le w4 (insert r' (insert w {v0})); have hc := Finset.card_insert_le r' (insert w {v0})
              have hd := Finset.card_insert_le w {v0}; rw [Finset.card_singleton] at hd; omega
            have hD4_conn : IsConnectedSet G D4 := by
              have hS0 := isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_singleton_self _) hvw.symm
              have hS1 := isConnectedSet_insert_of_adj G hS0 (Finset.mem_insert_self _ _) hr'w
              have hS2 := isConnectedSet_insert_of_adj G hS1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hvw4.symm
              exact isConnectedSet_insert_of_adj G hS2 (Finset.mem_insert_self _ _) hrh_w4
            refine ⟨D4, Finset.insert_subset (Finset.mem_filter.mp hr_hit_R0).1 (Finset.insert_subset hw4Y
              (Finset.insert_subset hr'Y (Finset.insert_subset hwY hD0_sub))), by omega, hD4_conn,
              ⟨r', Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), hr'A⟩⟩,
              fun y hy => ?_⟩
            rcases hcov_base y hy with hyD | hyN | hyR
            · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyD))))
            · exact Or.inr ⟨v0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))),
                (G.mem_neighborFinset v0 y).mp (Finset.mem_inter.mp hyN).1⟩
            · by_cases hyr' : y = r'
              · exact Or.inl (hyr' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
              · by_cases hyrh : y = r_hit
                · exact Or.inl (hyrh ▸ Finset.mem_insert_self _ _)
                · exact Or.inr ⟨r_hit, Finset.mem_insert_self _ _,
                    hall_hit_rh y (Finset.mem_erase.mpr ⟨hyrh, Finset.mem_erase.mpr ⟨hyr', hyR⟩⟩)⟩

private lemma nc10_Y_single_anchor_8_10 (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (hY8 : 8 ≤ Y.card) (hY10 : Y.card ≤ 10)
    (hYconn : (G.induce (Y : Set V)).Connected)
    (hYint : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card)
    (A : Finset V) (hASub : A ⊆ Y) (hANe : A.Nonempty)
    (hYdeg4 : ∀ v ∈ Y, v ∉ A → 4 ≤ (G.neighborFinset v ∩ Y).card) :
    A = Y ∨ ∃ DY : Finset V, DY ⊆ Y ∧ DY.card ≤ Y.card - 5 ∧ IsConnectedSet G DY ∧
      (DY ∩ A).Nonempty ∧ ∀ y ∈ Y, y ∈ DY ∨ ∃ d ∈ DY, G.Adj d y := by
  classical
  by_cases hAY : A = Y
  · exact Or.inl hAY
  · right
    by_cases hex4 : ∃ a0 ∈ A, 4 ≤ (G.neighborFinset a0 ∩ Y).card
    · obtain ⟨a0, ha0A, ha0deg4⟩ := hex4
      exact nc10_Y_single_anchor_deg4 G Y hY8 hY10 hYconn hYint A hASub a0 ha0A ha0deg4
    · push Not at hex4
      have hne_rem : ∃ b ∈ Y, b ∉ A := by
        by_contra hno; push Not at hno
        exact hAY (Finset.Subset.antisymm hASub hno)
      obtain ⟨b0, hb0Y, hb0nA⟩ := hne_rem
      obtain ⟨a_start, ha_startA⟩ := hANe
      obtain ⟨a0, ha0A, v0, hv0Y, hv0nA, ha0v0⟩ :=
        exists_edge_leaving_induce_nc10 G Y hYconn A ha_startA (hASub ha_startA) hb0nA hb0Y
      by_cases hY8e : Y.card = 8
      · have ha0_deg3 : (G.neighborFinset a0 ∩ Y).card = 3 := by
          have := hex4 a0 ha0A; have := hYint a0 (hASub ha0A); omega
        obtain ⟨DY, hDYY, hDYc, hDYconn, hDYA, hDYdom⟩ :=
          nc10_Y_single_anchor_all3_b8 G Y hY8e hYconn hYint A hASub hYdeg4 a0 v0 ha0A hv0Y hv0nA ha0v0 ha0_deg3
        exact ⟨DY, hDYY, by omega, hDYconn, hDYA, hDYdom⟩
      · exact nc10_Y_single_anchor_all3_b910 G Y (by omega) hY10 hYconn hYint A hASub hYdeg4 a0 v0 ha0A hv0Y hv0nA ha0v0

private lemma nc10_Y_3reg_b10_cds5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (hY10 : Y.card = 10)
    (hYconn : (G.induce (Y : Set V)).Connected)
    (hY3 : ∀ v ∈ Y, (G.neighborFinset v ∩ Y).card = 3) :
    ∃ DY : Finset V, DY ⊆ Y ∧ DY.card ≤ 5 ∧ IsConnectedSet G DY ∧
      DY.Nonempty ∧ ∀ y ∈ Y, y ∈ DY ∨ ∃ d ∈ DY, G.Adj d y := by
  classical
  have hYint : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card := fun v hv => by rw [hY3 v hv]
  -- Step 1: find `v0 ∈ Y` and `w0 ∈ NY(v0)` such that `w0` has NO neighbor in `NY(v0)`.
  have hex_v0 : ∃ v0 ∈ Y, ∃ w0 ∈ G.neighborFinset v0 ∩ Y,
      ∀ u ∈ G.neighborFinset v0 ∩ Y, ¬ G.Adj w0 u := by
    obtain ⟨v_any, hv_any⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
    let N0 := G.neighborFinset v_any ∩ Y
    by_cases h0 : ∃ w0 ∈ N0, ∀ u ∈ N0, ¬ G.Adj w0 u
    · exact ⟨v_any, hv_any, h0⟩
    · push Not at h0
      have hN0_3 : N0.card = 3 := hY3 v_any hv_any
      obtain ⟨a, b, c, hab, hac, hbc, hN0_eq⟩ := Finset.card_eq_three.mp hN0_3
      have haN0 : a ∈ N0 := hN0_eq ▸ Finset.mem_insert_self _ _
      have hbN0 : b ∈ N0 := hN0_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hcN0 : c ∈ N0 := hN0_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have ha_ex := h0 a haN0; have hb_ex := h0 b hbN0; have hc_ex := h0 c hcN0
      -- In a 3-vertex graph {a,b,c} where every vertex has ≥ 1 neighbor, some vertex has degree 2!
      have hex_deg2 : ∃ w2 ∈ N0, ∀ u ∈ N0.erase w2, G.Adj w2 u := by
        obtain ⟨u1, hu1, hau1⟩ := ha_ex; obtain ⟨u2, hu2, hbu2⟩ := hb_ex; obtain ⟨u3, hu3, hcu3⟩ := hc_ex
        rw [hN0_eq] at hu1 hu2 hu3
        rcases Finset.mem_insert.mp hu1 with rfl | h1
        · exact absurd hau1 (G.loopless.irrefl _)
        · rcases Finset.mem_insert.mp h1 with h1b | h1c
          · rw [h1b] at hau1
            rcases Finset.mem_insert.mp hu3 with h3a | h3'
            · rw [h3a] at hcu3
              refine ⟨a, haN0, fun u hu => ?_⟩
              have hne := (Finset.mem_erase.mp hu).1; have hm := (Finset.mem_erase.mp hu).2
              rw [hN0_eq] at hm
              rcases Finset.mem_insert.mp hm with h | h
              · exact absurd h hne
              · rcases Finset.mem_insert.mp h with rfl | h'
                · exact hau1
                · rw [Finset.mem_singleton.mp h']; exact hcu3.symm
            · rcases Finset.mem_insert.mp h3' with h3b | h3c
              · rw [h3b] at hcu3
                refine ⟨b, hbN0, fun u hu => ?_⟩
                have hne := (Finset.mem_erase.mp hu).1; have hm := (Finset.mem_erase.mp hu).2
                rw [hN0_eq] at hm
                rcases Finset.mem_insert.mp hm with rfl | h
                · exact hau1.symm
                · rcases Finset.mem_insert.mp h with h' | h'
                  · exact absurd h' hne
                  · rw [Finset.mem_singleton.mp h']; exact hcu3.symm
              · rw [Finset.mem_singleton.mp h3c] at hcu3; exact absurd hcu3 (G.loopless.irrefl _)
          · rw [Finset.mem_singleton.mp h1c] at hau1
            rcases Finset.mem_insert.mp hu2 with h2a | h2'
            · rw [h2a] at hbu2
              refine ⟨a, haN0, fun u hu => ?_⟩
              have hne := (Finset.mem_erase.mp hu).1; have hm := (Finset.mem_erase.mp hu).2
              rw [hN0_eq] at hm
              rcases Finset.mem_insert.mp hm with h | h
              · exact absurd h hne
              · rcases Finset.mem_insert.mp h with rfl | h'
                · exact hbu2.symm
                · rw [Finset.mem_singleton.mp h']; exact hau1
            · rcases Finset.mem_insert.mp h2' with h2b | h2c
              · rw [h2b] at hbu2; exact absurd hbu2 (G.loopless.irrefl _)
              · rw [Finset.mem_singleton.mp h2c] at hbu2
                refine ⟨c, hcN0, fun u hu => ?_⟩
                have hne := (Finset.mem_erase.mp hu).1; have hm := (Finset.mem_erase.mp hu).2
                rw [hN0_eq] at hm
                rcases Finset.mem_insert.mp hm with rfl | h
                · exact hau1.symm
                · rcases Finset.mem_insert.mp h with rfl | h'
                  · exact hbu2.symm
                  · exact absurd (Finset.mem_singleton.mp h') hne
      obtain ⟨w2, hw2N0, hw2_all⟩ := hex_deg2
      have hN0_e2 : (N0.erase w2).card = 2 := by rw [Finset.card_erase_of_mem hw2N0, hN0_3]
      obtain ⟨w1, w3, hne13, hw13_eq⟩ := Finset.card_eq_two.mp hN0_e2
      have hw1m := hw13_eq ▸ Finset.mem_insert_self _ _
      have hw3m := hw13_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hw1N0 := (Finset.mem_erase.mp hw1m).2; have hw3N0 := (Finset.mem_erase.mp hw3m).2
      have hw1Y := (Finset.mem_inter.mp hw1N0).2; have hw2Y := (Finset.mem_inter.mp hw2N0).2
      have hw3Y := (Finset.mem_inter.mp hw3N0).2
      have hvw1 := (G.mem_neighborFinset v_any w1).mp (Finset.mem_inter.mp hw1N0).1
      have hvw2 := (G.mem_neighborFinset v_any w2).mp (Finset.mem_inter.mp hw2N0).1
      have hvw3 := (G.mem_neighborFinset v_any w3).mp (Finset.mem_inter.mp hw3N0).1
      have hw21 := hw2_all w1 hw1m; have hw23 := hw2_all w3 hw3m
      have hne_vw1 : v_any ≠ w1 := G.ne_of_adj hvw1; have hne_vw2 : v_any ≠ w2 := G.ne_of_adj hvw2
      have hne_vw3 : v_any ≠ w3 := G.ne_of_adj hvw3
      have hne12 : w1 ≠ w2 := (Finset.mem_erase.mp hw1m).1; have hne32 : w3 ≠ w2 := (Finset.mem_erase.mp hw3m).1
      have h13_no : ¬ G.Adj w1 w3 := by
        intro h13
        let K : Finset V := {v_any, w1, w2, w3}
        have hK_mem : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y := fun x hx y hy hne => by
          simp only [K, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
          all_goals
            first
            | exact absurd rfl hne
            | exact hvw1
            | exact hvw2
            | exact hvw3
            | exact hvw1.symm
            | exact hw21.symm
            | exact h13
            | exact hvw2.symm
            | exact hw21
            | exact hw23
            | exact hvw3.symm
            | exact h13.symm
            | exact hw23.symm
        have hK4 : K.card = 4 := by
          dsimp only [K]; rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_singleton] <;> simp [hne_vw1, hne_vw2, hne_vw3, hne12, hne13, hne32.symm]
        have hrem : ∃ b0 ∈ Y, b0 ∉ K := by
          by_contra hno; push Not at hno; have hc := Finset.card_le_card hno; omega
        obtain ⟨b0, hb0Y, hb0nK⟩ := hrem
        obtain ⟨x, hxK, t, htY, htnK, hxt⟩ :=
          exists_edge_leaving_induce_nc10 G Y hYconn K (Finset.mem_insert_self _ _) hv_any hb0nK hb0Y
        have hsub : K.erase x ⊆ G.neighborFinset x ∩ Y := fun y hy => by
          have hyK := (Finset.mem_erase.mp hy).2
          have hyY : y ∈ Y := by
            simp only [K, Finset.mem_insert, Finset.mem_singleton] at hyK
            rcases hyK with rfl | rfl | rfl | rfl <;> assumption
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr (hK_mem x hxK y hyK (Finset.mem_erase.mp hy).1.symm), hyY⟩
        have hxY : x ∈ Y := by
          simp only [K, Finset.mem_insert, Finset.mem_singleton] at hxK
          rcases hxK with rfl | rfl | rfl | rfl <;> assumption
        have heq : G.neighborFinset x ∩ Y = K.erase x :=
          (Finset.eq_of_subset_of_card_le hsub (le_of_eq (by rw [Finset.card_erase_of_mem hxK, hK4, hY3 x hxY]))).symm
        have htm : t ∈ G.neighborFinset x ∩ Y := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x t).mpr hxt, htY⟩
        rw [heq] at htm; exact htnK (Finset.mem_erase.mp htm).2
      have hw1_sub : {v_any, w2} ⊆ G.neighborFinset w1 ∩ Y := fun u hu => by
        rcases Finset.mem_insert.mp hu with h | hu2
        · exact h ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w1 v_any).mpr hvw1.symm, hv_any⟩
        · rw [Finset.mem_singleton.mp hu2]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w1 w2).mpr hw21.symm, hw2Y⟩
      have hw1_diff : ((G.neighborFinset w1 ∩ Y) \ {v_any, w2}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hw1_sub, Finset.card_pair hne_vw2, hY3 w1 hw1Y]
      obtain ⟨r1, hr1_eq⟩ := Finset.card_eq_one.mp hw1_diff
      have hr1_m : r1 ∈ (G.neighborFinset w1 ∩ Y) \ {v_any, w2} := hr1_eq ▸ Finset.mem_singleton_self _
      have hr1_int := (Finset.mem_sdiff.mp hr1_m).1
      have hr1Y := (Finset.mem_inter.mp hr1_int).2
      have hw1r1 := (G.mem_neighborFinset w1 r1).mp (Finset.mem_inter.mp hr1_int).1
      have hr1_nev : r1 ≠ v_any := fun h => (Finset.mem_sdiff.mp hr1_m).2 (h ▸ Finset.mem_insert_self _ _)
      have hr1_new2 : r1 ≠ w2 := fun h => (Finset.mem_sdiff.mp hr1_m).2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hr1_new3 : r1 ≠ w3 := fun h => h13_no (h ▸ hw1r1)
      have hw1_eq3 : G.neighborFinset w1 ∩ Y = {v_any, w2, r1} :=
        (Finset.eq_of_subset_of_card_le (fun u hu => by
          rcases Finset.mem_insert.mp hu with h | hu1
          · exact h ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w1 v_any).mpr hvw1.symm, hv_any⟩
          · rcases Finset.mem_insert.mp hu1 with h | hur
            · exact h ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w1 w2).mpr hw21.symm, hw2Y⟩
            · rw [Finset.mem_singleton.mp hur]; exact hr1_int)
          (by
            have hc3 : ({v_any, w2, r1} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hne_vw2, hr1_nev.symm]),
                  Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hr1_new2.symm), Finset.card_singleton]
            rw [hc3, hY3 w1 hw1Y])).symm
      have hw2_eq3 : G.neighborFinset w2 ∩ Y = {v_any, w1, w3} :=
        (Finset.eq_of_subset_of_card_le (fun u hu => by
          rcases Finset.mem_insert.mp hu with h | hu1
          · exact h ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w2 v_any).mpr hvw2.symm, hv_any⟩
          · rcases Finset.mem_insert.mp hu1 with h | hu3
            · exact h ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w2 w1).mpr hw21, hw1Y⟩
            · rw [Finset.mem_singleton.mp hu3]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w2 w3).mpr hw23, hw3Y⟩)
          (by
            have hc3 : ({v_any, w1, w3} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hne_vw1, hne_vw3]),
                  Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hne13), Finset.card_singleton]
            rw [hc3, hY3 w2 hw2Y])).symm
      have hv_eq3 : N0 = {w1, w2, w3} :=
        (Finset.eq_of_subset_of_card_le (fun u hu => by
          rcases Finset.mem_insert.mp hu with h | hu2
          · exact h ▸ hw1N0
          · rcases Finset.mem_insert.mp hu2 with h | hu3
            · exact h ▸ hw2N0
            · rw [Finset.mem_singleton.mp hu3]; exact hw3N0)
          (by
            have hc3 : ({w1, w2, w3} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
                  Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hne32.symm), Finset.card_singleton]
            rw [hc3, hN0_3])).symm
      refine ⟨r1, hr1Y, w1, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset r1 w1).mpr hw1r1.symm, hw1Y⟩, fun u hu hwu => ?_⟩
      have hur1 := (G.mem_neighborFinset r1 u).mp (Finset.mem_inter.mp hu).1
      have huw1 : u ∈ G.neighborFinset w1 ∩ Y := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w1 u).mpr hwu, (Finset.mem_inter.mp hu).2⟩
      rw [hw1_eq3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at huw1
      rcases huw1 with h | h | h
      · have hr1N0 : r1 ∈ N0 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v_any r1).mpr (h ▸ hur1).symm, hr1Y⟩
        rw [hv_eq3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr1N0
        rcases hr1N0 with h1 | h1 | h1
        · exact G.ne_of_adj hw1r1 h1.symm
        · exact hr1_new2 h1
        · exact hr1_new3 h1
      · have hr1w2 : r1 ∈ G.neighborFinset w2 ∩ Y := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w2 r1).mpr (h ▸ hur1).symm, hr1Y⟩
        rw [hw2_eq3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr1w2
        rcases hr1w2 with h1 | h1 | h1
        · exact hr1_nev h1
        · exact G.ne_of_adj hw1r1 h1.symm
        · exact hr1_new3 h1
      · exact G.loopless.irrefl r1 (h ▸ hur1)
  obtain ⟨v0, hv0Y, w0, hw0NY, hw0_iso⟩ := hex_v0
  let D0 : Finset V := {v0}
  let NY : Finset V := G.neighborFinset v0 ∩ Y
  let R0 : Finset V := Y.filter (fun y => y ∉ D0 ∧ ∀ x ∈ D0, ¬ G.Adj x y)
  have hD0_sub : D0 ⊆ Y := Finset.singleton_subset_iff.mpr hv0Y
  have hD0_conn : IsConnectedSet G D0 := isConnectedSet_singleton_nc10 G v0
  have hNY_card : NY.card = 3 := hY3 v0 hv0Y
  have hNY_eq : NY = (Y \ D0).filter (fun w => ∃ x ∈ D0, G.Adj x w) := by
    ext w; simp only [NY, D0, Finset.mem_inter, G.mem_neighborFinset, Finset.mem_filter,
      Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨fun ⟨hadj, hwY⟩ => ⟨⟨hwY, fun h => G.loopless.irrefl v0 (h ▸ hadj)⟩, v0, rfl, hadj⟩,
      fun ⟨⟨hwY, _⟩, _, rfl, hadj⟩ => ⟨hadj, hwY⟩⟩
  have hpart_D0 : 1 + NY.card + R0.card = 10 := by
    have hdisj1 : Disjoint D0 NY := Finset.disjoint_left.mpr fun x hx h =>
      G.loopless.irrefl v0 ((Finset.mem_singleton.mp hx) ▸ (G.mem_neighborFinset v0 x).mp (Finset.mem_inter.mp h).1)
    have hdisj2 : Disjoint (D0 ∪ NY) R0 := Finset.disjoint_left.mpr fun x hx h => by
      have hR := (Finset.mem_filter.mp h).2
      rcases Finset.mem_union.mp hx with hD | hN
      · exact hR.1 hD
      · exact hR.2 v0 (Finset.mem_singleton_self _) ((G.mem_neighborFinset v0 x).mp (Finset.mem_inter.mp hN).1)
    have hunion : D0 ∪ NY ∪ R0 = Y := by
      ext y; constructor
      · intro h; rcases Finset.mem_union.mp h with h1 | hR
        · rcases Finset.mem_union.mp h1 with hD | hN
          · exact hD0_sub hD
          · exact (Finset.mem_inter.mp hN).2
        · exact (Finset.mem_filter.mp hR).1
      · intro hy
        by_cases hyv : y = v0
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr hyv))
        · by_cases hadj : G.Adj v0 y
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v0 y).mpr hadj, hy⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, fun h => hyv (Finset.mem_singleton.mp h),
              fun x hx => (Finset.mem_singleton.mp hx).symm ▸ hadj⟩)
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1, Finset.card_singleton] at hc
    omega
  have hR6 : R0.card = 6 := by omega
  have hcov_base : ∀ y ∈ Y, y ∈ D0 ∨ y ∈ NY ∨ y ∈ R0 := fun y hy => by
    by_cases hyv : y = v0
    · exact Or.inl (hyv ▸ Finset.mem_singleton_self _)
    · by_cases hadj : G.Adj v0 y
      · exact Or.inr (Or.inl (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v0 y).mpr hadj, hy⟩))
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hy, fun h => hyv (Finset.mem_singleton.mp h),
          fun x hx => (Finset.mem_singleton.mp hx).symm ▸ hadj⟩))
  have hfinish : ∀ (D : Finset V), D ⊆ Y → D.Nonempty → IsConnectedSet G D → D.card ≤ 5 →
      (R : Finset V) → R = Y.filter (fun y => y ∉ D ∧ ∀ x ∈ D, ¬ G.Adj x y) → R.card ≤ 5 - D.card →
      ∃ DY : Finset V, DY ⊆ Y ∧ DY.card ≤ 5 ∧ IsConnectedSet G DY ∧
        DY.Nonempty ∧ ∀ y ∈ Y, y ∈ DY ∨ ∃ d ∈ DY, G.Adj d y := fun D hDY hDne hDc hDle R hReq hRle => by
    obtain ⟨DY, hDYY, hDDY, _, hDYconn, hDYdom⟩ :=
      extend_cds_budget_nc10 G Y hYconn (5 - D.card) D hDY hDne hDc (hReq ▸ hRle)
    obtain ⟨a, ha⟩ := hDne
    exact ⟨DY, hDYY, by omega, hDYconn, ⟨a, hDDY ha⟩, hDYdom⟩
  -- Pick `w ∈ NY, r ∈ R0` (`w ~ r`) maximizing `(R0.filter (fun y => y = r ∨ G.Adj w y ∨ G.Adj r y)).card`.
  let P_pairs : Finset (V × V) := (NY ×ˢ R0).filter (fun p => G.Adj p.1 p.2)
  have hw0_R0 : (R0.filter (fun r => G.Adj w0 r)).card = 2 := by
    have hw0Y := (Finset.mem_inter.mp hw0NY).2
    have hvw0 := (G.mem_neighborFinset v0 w0).mp (Finset.mem_inter.mp hw0NY).1
    have hsub : G.neighborFinset w0 ∩ Y ⊆ {v0} ∪ R0.filter (fun r => G.Adj w0 r) := fun u hu => by
      have hwu := (G.mem_neighborFinset w0 u).mp (Finset.mem_inter.mp hu).1
      rcases hcov_base u (Finset.mem_inter.mp hu).2 with huD | huN | huR
      · exact Finset.mem_union_left _ huD
      · exact absurd hwu (hw0_iso u huN)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huR, hwu⟩)
    have hdisj' : Disjoint ({v0} : Finset V) (R0.filter (fun r => G.Adj w0 r)) :=
      Finset.disjoint_singleton_left.mpr fun hm => (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.1 (Finset.mem_singleton_self _)
    have hge2 : 2 ≤ (R0.filter (fun r => G.Adj w0 r)).card := by
      have hc := Finset.card_le_card hsub; rw [Finset.card_union_of_disjoint hdisj', Finset.card_singleton, hY3 w0 hw0Y] at hc; omega
    have hle2 : (R0.filter (fun r => G.Adj w0 r)).card ≤ 2 := by
      have hsub2 : insert v0 (R0.filter (fun r => G.Adj w0 r)) ⊆ G.neighborFinset w0 ∩ Y := fun u hu => by
        rcases Finset.mem_insert.mp hu with h | hr
        · exact h ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w0 v0).mpr hvw0.symm, hv0Y⟩
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w0 u).mpr (Finset.mem_filter.mp hr).2, (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1⟩
      have hnv0 : v0 ∉ R0.filter (fun r => G.Adj w0 r) := fun hm =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.1 (Finset.mem_singleton_self _)
      have hc := Finset.card_le_card hsub2; rw [Finset.card_insert_of_notMem hnv0, hY3 w0 hw0Y] at hc; omega
    omega
  have hP_ne : P_pairs.Nonempty := by
    obtain ⟨r0, hr0⟩ := Finset.card_pos.mp (by rw [hw0_R0]; omega : 0 < (R0.filter (fun r => G.Adj w0 r)).card)
    exact ⟨(w0, r0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw0NY, (Finset.mem_filter.mp hr0).1⟩, (Finset.mem_filter.mp hr0).2⟩⟩
  let sc : V × V → ℕ := fun p => (R0.filter (fun y => y = p.2 ∨ G.Adj p.1 y ∨ G.Adj p.2 y)).card
  obtain ⟨⟨w, r⟩, hwr_mem, hwr_max⟩ := Finset.exists_max_image P_pairs sc hP_ne
  have hwNY : w ∈ NY := (Finset.mem_product.mp (Finset.mem_filter.mp hwr_mem).1).1
  have hrR0 : r ∈ R0 := (Finset.mem_product.mp (Finset.mem_filter.mp hwr_mem).1).2
  have hwr : G.Adj w r := (Finset.mem_filter.mp hwr_mem).2
  have hwY := (Finset.mem_inter.mp hwNY).2; have hrY := (Finset.mem_filter.mp hrR0).1
  have hvw := (G.mem_neighborFinset v0 w).mp (Finset.mem_inter.mp hwNY).1
  have hsc_ge3 : 3 ≤ sc (w, r) := by
    by_contra hlt; push Not at hlt
    have hall_le2 : ∀ p ∈ P_pairs, sc p ≤ 2 := fun p hp => by have := hwr_max p hp; omega
    obtain ⟨r1, r2, hne12, hr12_eq⟩ := Finset.card_eq_two.mp hw0_R0
    have hr1m := hr12_eq ▸ Finset.mem_insert_self _ _
    have hr2m := hr12_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hr1R0 := (Finset.mem_filter.mp hr1m).1; have hr2R0 := (Finset.mem_filter.mp hr2m).1
    have hw0r1 := (Finset.mem_filter.mp hr1m).2; have hw0r2 := (Finset.mem_filter.mp hr2m).2
    have hdeg_NY_ge2 : ∀ ri ∈ R0, G.Adj w0 ri → 2 ≤ (NY.filter (fun u => G.Adj u ri)).card := fun ri hri hw0ri => by
      have hsc_ri : sc (w0, ri) ≤ 2 := hall_le2 (w0, ri) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw0NY, hri⟩, hw0ri⟩)
      have hR0_ri_sub : G.neighborFinset ri ∩ R0.erase ri ⊆ R0.filter (fun y => y = ri ∨ G.Adj w0 y ∨ G.Adj ri y) \ {ri} := fun u hu =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_inter.mp hu).2).2,
          Or.inr (Or.inr ((G.mem_neighborFinset ri u).mp (Finset.mem_inter.mp hu).1))⟩,
          fun hm => (Finset.mem_erase.mp (Finset.mem_inter.mp hu).2).1 (Finset.mem_singleton.mp hm)⟩
      have hri_in : ri ∈ R0.filter (fun y => y = ri ∨ G.Adj w0 y ∨ G.Adj ri y) := Finset.mem_filter.mpr ⟨hri, Or.inl rfl⟩
      have hR0_le1 : (G.neighborFinset ri ∩ R0.erase ri).card ≤ 1 := by
        have hc := Finset.card_le_card hR0_ri_sub
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hri_in), Finset.card_singleton] at hc
        change sc (w0, ri) - 1 ≥ (G.neighborFinset ri ∩ R0.erase ri).card at hc; omega
      obtain ⟨hsub, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl ri hri
      have hsub' : G.neighborFinset ri ∩ Y ⊆ (G.neighborFinset ri ∩ R0.erase ri) ∪ NY.filter (fun u => G.Adj u ri) := fun u hu => by
        rcases Finset.mem_union.mp (hsub hu) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1, h⟩)
        · exact Finset.mem_union_right _ h
      have hc := (Finset.card_le_card hsub').trans (Finset.card_union_le _ _)
      rw [hY3 ri (Finset.mem_filter.mp hri).1] at hc; omega
    have hNY_e2_card : (NY.erase w0).card = 2 := by rw [Finset.card_erase_of_mem hw0NY, hNY_card]
    obtain ⟨w1, w2, hne_w12, hw12_eq⟩ := Finset.card_eq_two.mp hNY_e2_card
    have hw1NY := (Finset.mem_erase.mp (hw12_eq ▸ Finset.mem_insert_self _ _)).2
    have hw2NY := (Finset.mem_erase.mp (hw12_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
    have hw1_new0 := (Finset.mem_erase.mp (hw12_eq ▸ Finset.mem_insert_self _ _)).1
    have hw2_new0 := (Finset.mem_erase.mp (hw12_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
    have hNY_cases : ∀ u ∈ NY, u = w0 ∨ u = w1 ∨ u = w2 := fun u hu => by
      by_cases h0 : u = w0; exact Or.inl h0
      have hm := Finset.mem_erase.mpr ⟨h0, hu⟩; rw [hw12_eq, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
    have hr1_NY : 2 ≤ (NY.filter (fun u => G.Adj u r1)).card := hdeg_NY_ge2 r1 hr1R0 hw0r1
    have hr2_NY : 2 ≤ (NY.filter (fun u => G.Adj u r2)).card := hdeg_NY_ge2 r2 hr2R0 hw0r2
    -- Since `w0` is only 1 vertex in `NY`, `NY.erase w0 = {w1, w2}` has ≥ 1 neighbor of `r1` and ≥ 1 of `r2`!
    -- Specifically, `w1` and `w2` each hit `r1` OR `r2`!
    have hhit_12 : ∀ ri ∈ R0, 2 ≤ (NY.filter (fun u => G.Adj u ri)).card →
        G.Adj w1 ri ∨ G.Adj w2 ri := fun ri _ h2 => by
      by_contra hno; push Not at hno
      have hs : NY.filter (fun u => G.Adj u ri) ⊆ {w0} := fun u hu => by
        rcases hNY_cases u (Finset.mem_filter.mp hu).1 with rfl | rfl | rfl
        · exact Finset.mem_singleton_self _
        · exact absurd (Finset.mem_filter.mp hu).2 hno.1
        · exact absurd (Finset.mem_filter.mp hu).2 hno.2
      have hc := Finset.card_le_card hs; rw [Finset.card_singleton] at hc; omega
    -- Furthermore, `sum_{ri in {r1, r2}} |(NY.erase w0).filter (Adj · ri)| ≥ 2`!
    have h12_sum : 2 ≤ ((NY.erase w0).filter (fun u => G.Adj u r1)).card +
        ((NY.erase w0).filter (fun u => G.Adj u r2)).card := by
      have hle : ∀ ri : V, (NY.filter (fun u => G.Adj u ri)).card ≤ ((NY.erase w0).filter (fun u => G.Adj u ri)).card + 1 := fun ri => by
        have hs : NY.filter (fun u => G.Adj u ri) ⊆ insert w0 ((NY.erase w0).filter (fun u => G.Adj u ri)) := fun u hu => by
          by_cases hu0 : u = w0
          · exact hu0 ▸ Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hu0, (Finset.mem_filter.mp hu).1⟩, (Finset.mem_filter.mp hu).2⟩)
        exact (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
      have := hle r1; have := hle r2; omega
    -- Wait: what if `w1 ~ w2`? Then `(R0.filter (Adj w1 ·)).card ≤ 1` and `(R0.filter (Adj w2 ·)).card ≤ 1`!
    have hw_R0_le : ∀ wi ∈ NY.erase w0, (R0.filter (fun y => G.Adj wi y)).card ≤ 2 := fun wi hwi => by
      have hwiNY := (Finset.mem_erase.mp hwi).2
      have hwiY := (Finset.mem_inter.mp hwiNY).2
      have hvwi := (G.mem_neighborFinset v0 wi).mp (Finset.mem_inter.mp hwiNY).1
      have hs : insert v0 (R0.filter (fun y => G.Adj wi y)) ⊆ G.neighborFinset wi ∩ Y := fun u hu => by
        rcases Finset.mem_insert.mp hu with h | hr
        · exact h ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset wi v0).mpr hvwi.symm, hv0Y⟩
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset wi u).mpr (Finset.mem_filter.mp hr).2, (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1⟩
      have hnv0 : v0 ∉ R0.filter (fun y => G.Adj wi y) := fun hm =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.1 (Finset.mem_singleton_self _)
      have hc := Finset.card_le_card hs; rw [Finset.card_insert_of_notMem hnv0, hY3 wi hwiY] at hc; omega
    -- Count total edges from `{w1, w2}` into `R0 \ {r1, r2}` (card = 4):
    let R_rest : Finset V := (R0.erase r1).erase r2
    have hRr_card : R_rest.card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne12.symm, hr2R0⟩), Finset.card_erase_of_mem hr1R0, hR6]
    have hsum_rest : ((R_rest.filter (fun y => G.Adj w1 y)).card + (R_rest.filter (fun y => G.Adj w2 y)).card) ≤ 2 := by
      have hpart_wi : ∀ wi : V, (R_rest.filter (fun y => G.Adj wi y)).card +
          ((({r1, r2} : Finset V)).filter (fun y => G.Adj wi y)).card ≤ (R0.filter (fun y => G.Adj wi y)).card := fun wi => by
        have hdisj' : Disjoint (R_rest.filter (fun y => G.Adj wi y)) (({r1, r2} : Finset V).filter (fun y => G.Adj wi y)) :=
          Finset.disjoint_left.mpr fun u hu1 hu2 => by
            have huR := (Finset.mem_filter.mp hu1).1
            rcases Finset.mem_insert.mp (Finset.mem_filter.mp hu2).1 with rfl | h2
            · exact (Finset.mem_erase.mp (Finset.mem_erase.mp huR).2).1 rfl
            · exact (Finset.mem_erase.mp huR).1 (Finset.mem_singleton.mp h2)
        rw [← Finset.card_union_of_disjoint hdisj']
        refine Finset.card_le_card fun u hu => ?_
        rcases Finset.mem_union.mp hu with h1 | h2
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_filter.mp h1).1).2).2,
            (Finset.mem_filter.mp h1).2⟩
        · refine Finset.mem_filter.mpr ⟨?_, (Finset.mem_filter.mp h2).2⟩
          rcases Finset.mem_insert.mp (Finset.mem_filter.mp h2).1 with rfl | h2'
          · exact hr1R0
          · rw [Finset.mem_singleton.mp h2']; exact hr2R0
      have h12_match : ((({r1, r2} : Finset V)).filter (fun y => G.Adj w1 y)).card +
          ((({r1, r2} : Finset V)).filter (fun y => G.Adj w2 y)).card =
          ((NY.erase w0).filter (fun u => G.Adj u r1)).card + ((NY.erase w0).filter (fun u => G.Adj u r2)).card := by
        simp only [Finset.card_filter, Finset.sum_insert (Finset.notMem_singleton.mpr hne12), Finset.sum_singleton,
          hw12_eq, Finset.sum_insert (Finset.notMem_singleton.mpr hne_w12), adj_comm]
        omega
      have ha1 := hpart_wi w1; have ha2 := hpart_wi w2
      have hb1 := hw_R0_le w1 (hw12_eq ▸ Finset.mem_insert_self _ _)
      have hb2 := hw_R0_le w2 (hw12_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      omega
    -- By `exists_edge_leaving_induce_nc10`, `R_rest` (`card = 4`) sends ≥ 1 edge to `NY` (which can only hit `w1` or `w2`)!
    obtain ⟨t_any, ht_any⟩ := Finset.card_pos.mp (by rw [hRr_card]; omega : 0 < R_rest.card)
    have ht_R0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht_any).2).2
    obtain ⟨t, htRr, x, hxY, hxnRr, htx⟩ := exists_edge_leaving_induce_nc10 G Y hYconn R_rest ht_any
      (Finset.mem_filter.mp ht_R0).1 (show v0 ∉ R_rest from fun h =>
        (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2).2.1 (Finset.mem_singleton_self _)) hv0Y
    -- Wait: `x` could be in `{r1, r2}`! Instead use `L := Y \ R_rest` (`v0 ∈ L`, `t_any ∈ R_rest`, `t_any ∉ L`)!
    -- Actually, look at `sum_{y in R_rest} (NY.filter (Adj · y)).card ≤ 2`!
    have hsum_Rr : ∑ y ∈ R_rest, (NY.filter (fun u => G.Adj u y)).card ≤ 2 := by
      have heq_s : ∑ y ∈ R_rest, (NY.filter (fun u => G.Adj u y)).card =
          (R_rest.filter (fun y => G.Adj w1 y)).card + (R_rest.filter (fun y => G.Adj w2 y)).card := by
        have hstep : ∀ y ∈ R_rest, (NY.filter (fun u => G.Adj u y)).card =
            (if G.Adj w1 y then 1 else 0) + (if G.Adj w2 y then 1 else 0) := fun y hy => by
          have hy1 : y ≠ r1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          have hy2 : y ≠ r2 := (Finset.mem_erase.mp hy).1
          have hnow0 : ¬ G.Adj w0 y := fun h => by
            have hm : y ∈ R0.filter (fun r => G.Adj w0 r) := Finset.mem_filter.mpr
              ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2, h⟩
            rw [hr12_eq, Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2 <;> [exact hy1 h1; exact hy2 h2]
          have hsum_ny : (NY.filter (fun u => G.Adj u y)).card =
              ∑ u ∈ NY, (if G.Adj u y then 1 else 0) := by rw [Finset.card_filter]
          rw [hsum_ny, ← Finset.add_sum_erase NY _ hw0NY, if_neg hnow0, zero_add, hw12_eq,
              Finset.sum_insert (Finset.notMem_singleton.mpr hne_w12), Finset.sum_singleton]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter]
      rw [heq_s]; exact hsum_rest
    -- Now consider `t ∈ R_rest`: any `y ∈ R_rest` with `(NY.filter (Adj · y)).card ≥ 1` must have `(NY.filter (Adj · y)).card = 2`!
    -- Wait: if `(NY.filter (Adj · y)).card = 1`, say `wi ~ y`, then `deg_{R0}(y) = 2`, so `y` has `≥ 1` neighbor in `R0.erase y` (actually `2`!), giving `sc(wi, y) ≥ 3`!
    have hRr_0_or_2 : ∀ y ∈ R_rest, (NY.filter (fun u => G.Adj u y)).card = 0 ∨
        (NY.filter (fun u => G.Adj u y)).card = 2 := fun y hy => by
      have hyR0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
      have hyY := (Finset.mem_filter.mp hyR0).1
      have hle2 : (NY.filter (fun u => G.Adj u y)).card ≤ 2 := by
        have hs : NY.filter (fun u => G.Adj u y) ⊆ NY.erase w0 := fun u hu => by
          refine Finset.mem_erase.mpr ⟨fun h0 => ?_, (Finset.mem_filter.mp hu).1⟩
          have hm : y ∈ R0.filter (fun r => G.Adj w0 r) := Finset.mem_filter.mpr ⟨hyR0, h0 ▸ (Finset.mem_filter.mp hu).2⟩
          rw [hr12_eq, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2
          · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1 h1
          · exact (Finset.mem_erase.mp hy).1 h2
        exact (Finset.card_le_card hs).trans (by rw [hNY_e2_card])
      by_cases hz : (NY.filter (fun u => G.Adj u y)).card = 0
      · exact Or.inl hz
      · by_cases h2 : (NY.filter (fun u => G.Adj u y)).card = 2
        · exact Or.inr h2
        · exfalso
          have h1 : (NY.filter (fun u => G.Adj u y)).card = 1 := by omega
          obtain ⟨wi, hwi⟩ := Finset.card_pos.mp (by omega : 0 < (NY.filter (fun u => G.Adj u y)).card)
          have hwiNY := (Finset.mem_filter.mp hwi).1; have hwiy := (Finset.mem_filter.mp hwi).2
          have hsc_wi : sc (wi, y) ≤ 2 := hall_le2 (wi, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hwiNY, hyR0⟩, hwiy⟩)
          obtain ⟨hsub, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl y hyR0
          have hR0_y_ge2 : 2 ≤ (G.neighborFinset y ∩ R0.erase y).card := by
            have hsub' : G.neighborFinset y ∩ Y ⊆ (G.neighborFinset y ∩ R0.erase y) ∪ NY.filter (fun u => G.Adj u y) := fun u hu => by
              rcases Finset.mem_union.mp (hsub hu) with h | h
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1, h⟩)
              · exact Finset.mem_union_right _ h
            have hc := (Finset.card_le_card hsub').trans (Finset.card_union_le _ _)
            rw [hY3 y hyY, h1] at hc; omega
          have hsub_sc : insert y (G.neighborFinset y ∩ R0.erase y) ⊆
              R0.filter (fun z => z = y ∨ G.Adj wi z ∨ G.Adj y z) := fun u hu => by
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact Finset.mem_filter.mpr ⟨hyR0, Or.inl rfl⟩
            · exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_inter.mp hu').2).2,
                Or.inr (Or.inr ((G.mem_neighborFinset y u).mp (Finset.mem_inter.mp hu').1))⟩
          have hny : y ∉ G.neighborFinset y ∩ R0.erase y := fun hm => (Finset.mem_erase.mp (Finset.mem_inter.mp hm).2).1 rfl
          have hc := Finset.card_le_card hsub_sc
          rw [Finset.card_insert_of_notMem hny] at hc
          have hc' : 1 + (G.neighborFinset y ∩ R0.erase y).card ≤ sc (wi, y) := by rw [add_comm]; exact hc
          omega
    -- Since `sum_{y in R_rest} |(NY.filter (Adj · y))| ≤ 2` and each nonzero term is `2`,
    -- at least `3` vertices `{t1, t2, t3}` in `R_rest` have `0` neighbors in `NY`!
    -- Even better: if NO vertex in `R_rest` has `2` neighbors in `NY`, all `4` vertices have `0` neighbors in `NY`!
    -- Wait: if SOME `t0 ∈ R_rest` has `2` neighbors in `NY` (`w1, w2`), then `w1, w2` use `2` edges on `t0` + `2` edges on `{r1, r2}`,
    -- leaving ZERO edges from `NY` to `R_rest.erase t0` (3 vertices) AND `t0` has only 1 edge to `R_rest.erase t0`!
    by_cases hex2 : ∃ t0 ∈ R_rest, (NY.filter (fun u => G.Adj u t0)).card = 2
    · obtain ⟨t0, ht0Rr, ht0_2⟩ := hex2
      have ht0R0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht0Rr).2).2
      have ht0Y := (Finset.mem_filter.mp ht0R0).1
      have ht0_rem : ∀ y ∈ R_rest.erase t0, (NY.filter (fun u => G.Adj u y)).card = 0 := fun y hy => by
        by_contra hnz
        have h2 : (NY.filter (fun u => G.Adj u y)).card = 2 := by
          rcases hRr_0_or_2 y (Finset.mem_erase.mp hy).2 with h0 | h2'
          · exact absurd h0 hnz
          · exact h2'
        have h4 : 4 ≤ ∑ z ∈ R_rest, (NY.filter (fun u => G.Adj u z)).card := by
          have hs : ({t0, y} : Finset V) ⊆ R_rest := Finset.insert_subset ht0Rr (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mp hy).2)
          have h1 := Finset.sum_le_sum_of_subset (f := fun z => (NY.filter (fun u => G.Adj u z)).card) hs
          rw [Finset.sum_pair (Finset.mem_erase.mp hy).1.symm, ht0_2, h2] at h1; exact h1
        omega
      -- Also `t0` has `1` neighbor in `R0.erase t0` (total edges from `R_rest.erase t0` to `Y \ (R_rest.erase t0)` ≤ 1? Wait: what about `{r1, r2}`!)
      -- Remember `r1, r2` ALSO have `deg_NY ≥ 2` and `w1 ~ r_a, w2 ~ r_b`, wait if `r1 ~ r2`, `r1, r2` have `0` edges to `R_rest`!
      -- Actually `r1` and `r2` have `deg_NY(r1) ≥ 2` and `deg_NY(r2) ≥ 2` AND `w1 ~ t0, w2 ~ t0`,
      -- so `w1` has ONLY `v0, t0` + 1 more (`r1` or `r2`), `w2` has ONLY `v0, t0` + 1 more (`r1` or `r2`),
      -- so `w1, w2` have `0` edges to `r1, r2` left? Wait: `w1` uses 1 on `t0`, `w2` uses 1 on `t0`,
      -- `h12_sum ≥ 2` forces `w1` and `w2` to use BOTH remaining slots on `{r1, r2}`, so `w1 ~ r_a`, `w2 ~ r_b`,
      -- AND `r1` and `r2` have `deg_{NY} = 2` (`w0` + 1 of `{w1, w2}`), SO `r1` and `r2` EACH HAVE `1` EDGE IN `R0`!!
      -- Wait: if `r1 ~ t0`? Then `t0` has `deg_NY = 2` (`w1, w2`) + `1` (`r1`), so `t0` has `0` edges to `R_rest.erase t0`!!
      -- Let's check: `r1` and `r2` have AT MOST `1` edge each to `R_rest.erase t0` (`≤ 2`), and `t0` has AT MOST `1` edge (`≤ 1`),
      -- actually `r1, r2` CANNOT BOTH hit `R_rest.erase t0` AND `r1 ~ r2`... wait: just sum degrees of `R_rest.erase t0` (size 3)!
      -- Any `z ∈ R_rest.erase t0` has `deg_{NY}(z) = 0`, so its 3 neighbors are in `R_rest.erase t0` (≤ 2!) + `{t0, r1, r2}`!
      -- Wait: `r1, r2, t0` send AT MOST 1 + 1 + 1 = 3 edges total to `R_rest.erase t0`!
      --Wait: if `r1, r2, t0` send 1+1+1=3 edges to `R_rest.erase t0` (e.g. `K_3` on `R_rest.erase t0` + 1-1 matching to `{r1,r2,t0}`),
      -- THEN `sc(w1, t0)` or `{v0, w1, t0, ...}`: wait `r1` is NOT adjacent to `r2` (`w1 ~ r1 ~ y1`, `w2 ~ r2 ~ y2`),
      -- THEN **`{v0, w1, r1, y1}`? Wait: let's check what happens in `R_rest.erase t0` if `r1 ~ y1` and `r2 ~ y2` (`sc(w0, r1) = |{r1, r2, y1}|`? Still `2` if `y1 ∉ {r2}`? NO `{r1, y1}` ALREADY HAS SIZE `2` (`y1 ≠ r1, r2`), AND `w0 ~ r2`, SO `sc(w0, r1) = |{r1, r2, y1}| = 3`!!)**!!
      -- OHHHHHHH!! `w0` COVERS `r2`, `r1` COVERS `r1` AND `y1` (`y1 ∈ R_rest`, SO `y1 ≠ r1, r2`), WHICH MAKES `sc(w0, r1) ≥ 3` IMMEDIATELY!!
      -- SO NEITHER `r1` NOR `r2` CAN HAVE **ANY** NEIGHBOR IN `R_rest`!!
      have hno_12_Rr : ∀ ri ∈ ({r1, r2} : Finset V), ∀ y ∈ R_rest, ¬ G.Adj ri y := fun ri hri y hy hriy => by
        have hriR0 : ri ∈ R0 := by rcases Finset.mem_insert.mp hri with rfl | h2; exact hr1R0; rw [Finset.mem_singleton.mp h2]; exact hr2R0
        have hw0ri : G.Adj w0 ri := by rcases Finset.mem_insert.mp hri with rfl | h2; exact hw0r1; rw [Finset.mem_singleton.mp h2]; exact hw0r2
        have hsc_ri : sc (w0, ri) ≤ 2 := hall_le2 (w0, ri) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw0NY, hriR0⟩, hw0ri⟩)
        have hsub3 : ({r1, r2, y} : Finset V) ⊆ R0.filter (fun z => z = ri ∨ G.Adj w0 z ∨ G.Adj ri z) := fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_filter.mpr ⟨hr1R0, Or.inr (Or.inl hw0r1)⟩
          · rcases Finset.mem_insert.mp hz' with rfl | hzy
            · exact Finset.mem_filter.mpr ⟨hr2R0, Or.inr (Or.inl hw0r2)⟩
            · rw [Finset.mem_singleton.mp hzy]
              exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2, Or.inr (Or.inr hriy)⟩
        have hy1 : y ≠ r1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
        have hy2 : y ≠ r2 := (Finset.mem_erase.mp hy).1
        have hc3 : ({r1, r2, y} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · exact Finset.notMem_singleton.mpr hy2.symm
          · simp [hne12, hy1.symm]
        have hc := Finset.card_le_card hsub3; rw [hc3] at hc; change 3 ≤ sc (w0, ri) at hc; omega
      -- Now EVERY vertex in `R_rest.erase t0` (`3` vertices) can ONLY have neighbors in `R_rest.erase t0` (≤ 2) and `{t0}` (`≤ 1`)!
      --Wait: `t0` has `deg_NY = 2` (`|NY ∩ N(t0)| = 2`), so `t0` has AT MOST `1` neighbor in `R_rest.erase t0`!
      -- Thus `(R_rest.erase t0).filter (Adj t0 ·)` has card ≤ 1, leaving ≥ 2 vertices in `R_rest.erase t0` with `deg_Y ≤ 2`!
      have ht0_R_le1 : ((R_rest.erase t0).filter (fun z => G.Adj t0 z)).card ≤ 1 := by
        obtain ⟨hsub, hdisj_t0, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl t0 ht0R0
        have hs : (R_rest.filter (fun z => G.Adj t0 z)) ∪ NY.filter (fun u => G.Adj u t0) ⊆ G.neighborFinset t0 ∩ Y := fun u hu => by
          rcases Finset.mem_union.mp hu with h | h
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t0 u).mpr (Finset.mem_filter.mp h).2,
              (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2).2).1⟩
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t0 u).mpr (Finset.mem_filter.mp h).2.symm,
              (Finset.mem_inter.mp (Finset.mem_filter.mp h).1).2⟩
        have hdisj_u : Disjoint (R_rest.filter (fun z => G.Adj t0 z)) (NY.filter (fun u => G.Adj u t0)) :=
          Finset.disjoint_left.mpr fun u hu1 hu2 =>
            (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hu1).1).2).2).2.2
              v0 (Finset.mem_singleton_self _) ((G.mem_neighborFinset v0 u).mp (Finset.mem_inter.mp (Finset.mem_filter.mp hu2).1).1)
        have hc := Finset.card_le_card hs; rw [Finset.card_union_of_disjoint hdisj_u, hY3 t0 ht0Y, ht0_2] at hc
        exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset t0 R_rest))).trans (by omega)
      have hcard_e3 : (R_rest.erase t0).card = 3 := by rw [Finset.card_erase_of_mem ht0Rr, hRr_card]
      obtain ⟨z0, hz0m⟩ := Finset.card_pos.mp (by
        have hc := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun z => G.Adj t0 z) (R_rest.erase t0))
        omega : 0 < ((R_rest.erase t0) \ (R_rest.erase t0).filter (fun z => G.Adj t0 z)).card)
      have hz0e := (Finset.mem_sdiff.mp hz0m).1
      have hz0R0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz0e).2).2).2
      have hz0_not_t0 : ¬ G.Adj t0 z0 := fun h => (Finset.mem_sdiff.mp hz0m).2 (Finset.mem_filter.mpr ⟨hz0e, h⟩)
      have hz0_sub : G.neighborFinset z0 ∩ Y ⊆ (R_rest.erase t0).erase z0 := fun u hu => by
        obtain ⟨hsub_z, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl z0 hz0R0
        have huz := (G.mem_neighborFinset z0 u).mp (Finset.mem_inter.mp hu).1
        rcases Finset.mem_union.mp (hsub_z hu) with h | h
        · have he := Finset.mem_erase.mp h
          by_cases hu1 : u = r1
          · exact absurd (hu1 ▸ huz.symm) (hno_12_Rr r1 (Finset.mem_insert_self _ _) z0 (Finset.mem_erase.mp hz0e).2)
          · by_cases hu2 : u = r2
            · exact absurd (hu2 ▸ huz.symm) (hno_12_Rr r2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) z0 (Finset.mem_erase.mp hz0e).2)
            · by_cases hut0 : u = t0
              · exact absurd (hut0 ▸ huz.symm) hz0_not_t0
              · exact Finset.mem_erase.mpr ⟨he.1, Finset.mem_erase.mpr ⟨hut0, Finset.mem_erase.mpr ⟨hu2, Finset.mem_erase.mpr ⟨hu1, he.2⟩⟩⟩⟩
        · have hz0_0 := ht0_rem z0 hz0e
          rw [Finset.card_eq_zero.mp hz0_0] at h; exact absurd h (Finset.notMem_empty _)
      have hc := Finset.card_le_card hz0_sub
      rw [Finset.card_erase_of_mem hz0e, hcard_e3, hY3 z0 (Finset.mem_filter.mp hz0R0).1] at hc; omega
    · -- No vertex in `R_rest` has `2` neighbors in `NY` ⇒ ALL `4` vertices in `R_rest` have `0` neighbors in `NY`!
      push Not at hex2
      have hRr_0 : ∀ y ∈ R_rest, (NY.filter (fun u => G.Adj u y)).card = 0 := fun y hy => by
        rcases hRr_0_or_2 y hy with h0 | h2; exact h0; exact absurd h2 (hex2 y hy)
      -- Then `(R_rest)` (`card = 4`) only connects to `NY` via `0` edges, wait: `{r1, r2}` also can't connect to `R_rest`?
      -- Wait: earlier `hno_12_Rr` proved `¬ Adj ri y` for all `ri ∈ {r1, r2}, y ∈ R_rest`!
      -- Wait: `hno_12_Rr` ONLY used `hall_le2` (`sc(w0, ri) ≤ 2`), which ALREADY holds here!
      have hno_12_Rr : ∀ ri ∈ ({r1, r2} : Finset V), ∀ y ∈ R_rest, ¬ G.Adj ri y := fun ri hri y hy hriy => by
        have hriR0 : ri ∈ R0 := by rcases Finset.mem_insert.mp hri with rfl | h2; exact hr1R0; rw [Finset.mem_singleton.mp h2]; exact hr2R0
        have hw0ri : G.Adj w0 ri := by rcases Finset.mem_insert.mp hri with rfl | h2; exact hw0r1; rw [Finset.mem_singleton.mp h2]; exact hw0r2
        have hsc_ri : sc (w0, ri) ≤ 2 := hall_le2 (w0, ri) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw0NY, hriR0⟩, hw0ri⟩)
        have hsub3 : ({r1, r2, y} : Finset V) ⊆ R0.filter (fun z => z = ri ∨ G.Adj w0 z ∨ G.Adj ri z) := fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_filter.mpr ⟨hr1R0, Or.inr (Or.inl hw0r1)⟩
          · rcases Finset.mem_insert.mp hz' with rfl | hzy
            · exact Finset.mem_filter.mpr ⟨hr2R0, Or.inr (Or.inl hw0r2)⟩
            · rw [Finset.mem_singleton.mp hzy]
              exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2, Or.inr (Or.inr hriy)⟩
        have hy1 : y ≠ r1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
        have hy2 : y ≠ r2 := (Finset.mem_erase.mp hy).1
        have hc3 : ({r1, r2, y} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · exact Finset.notMem_singleton.mpr hy2.symm
          · simp [hne12, hy1.symm]
        have hc := Finset.card_le_card hsub3; rw [hc3] at hc; change 3 ≤ sc (w0, ri) at hc; omega
      obtain ⟨y, hyRr, t, htY, htnRr, hyt⟩ := exists_edge_leaving_induce_nc10 G Y hYconn R_rest ht_any
        (Finset.mem_filter.mp ht_R0).1 (show v0 ∉ R_rest from fun h =>
          (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2).2.1 (Finset.mem_singleton_self _)) hv0Y
      have hyR0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hyRr).2).2
      rcases hcov_base t htY with htD | htN | htR
      · exact (Finset.mem_filter.mp hyR0).2.2 v0 (Finset.mem_singleton_self _) ((Finset.mem_singleton.mp htD) ▸ hyt).symm
      · have hm : t ∈ NY.filter (fun u => G.Adj u y) := Finset.mem_filter.mpr ⟨htN, hyt.symm⟩
        rw [Finset.card_eq_zero.mp (hRr_0 y hyRr)] at hm; exact Finset.notMem_empty _ hm
      · by_cases ht1 : t = r1
        · exact hno_12_Rr r1 (Finset.mem_insert_self _ _) y hyRr (ht1 ▸ hyt).symm
        · by_cases ht2 : t = r2
          · exact hno_12_Rr r2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) y hyRr (ht2 ▸ hyt).symm
          · exact htnRr (Finset.mem_erase.mpr ⟨ht2, Finset.mem_erase.mpr ⟨ht1, htR⟩⟩)
  -- Step 3: `3 ≤ sc (w, r)`. Build `{v0, w, r}` (`card = 3`), leaving `Rp := R0 \ covered` (`card = 6 - sc(w, r) ≤ 3`).
  let Cov : Finset V := R0.filter (fun y => y = r ∨ G.Adj w y ∨ G.Adj r y)
  let D2 : Finset V := insert r (insert w D0)
  have hD2_card : D2.card ≤ 3 := by
    dsimp only [D2, D0]; have ha := Finset.card_insert_le r (insert w {v0})
    have hb := Finset.card_insert_le w {v0}; rw [Finset.card_singleton] at hb; omega
  have hD2_conn : IsConnectedSet G D2 := isConnectedSet_insert_of_adj G
    (isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_singleton_self _) hvw.symm)
    (Finset.mem_insert_self _ _) hwr.symm
  let Rp : Finset V := Y.filter (fun y => y ∉ D2 ∧ ∀ d ∈ D2, ¬ G.Adj d y)
  have hRp_eq : Rp = R0 \ Cov := by
    ext y; simp only [Rp, D2, D0, R0, Cov, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hyY, hyD, hyno⟩
      refine ⟨⟨hyY, fun h => hyD (Or.inr (Or.inr h)), fun d hd => hyno d (Or.inr (Or.inr hd))⟩, fun hm => ?_⟩
      rcases hm.2 with rfl | hwy | hry
      · exact hyD (Or.inl rfl)
      · exact hyno w (Or.inr (Or.inl rfl)) hwy
      · exact hyno r (Or.inl rfl) hry
    · rintro ⟨⟨hyY, hyD0, hyno0⟩, hnot⟩
      refine ⟨hyY, fun h => ?_, fun d hd => ?_⟩
      · rcases h with h1 | h1 | h'
        · exact hnot ⟨⟨hyY, hyD0, hyno0⟩, Or.inl h1⟩
        · exact hyno0 v0 rfl (h1 ▸ hvw)
        · exact hyD0 h'
      · rcases hd with rfl | rfl | hd'
        · exact fun h => hnot ⟨⟨hyY, hyD0, hyno0⟩, Or.inr (Or.inr h)⟩
        · exact fun h => hnot ⟨⟨hyY, hyD0, hyno0⟩, Or.inr (Or.inl h)⟩
        · exact hyno0 d hd'
  have hRp_card : Rp.card ≤ 3 := by
    rw [hRp_eq, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hR6]; change 6 - sc (w, r) ≤ 3; omega
  by_cases hRp2 : Rp.card ≤ 2
  · exact hfinish D2 (Finset.insert_subset hrY (Finset.insert_subset hwY hD0_sub))
      ⟨v0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
      hD2_conn (by omega) Rp rfl (by omega)
  · have hRp3 : Rp.card = 3 := by omega
    have hCov3 : Cov.card = 3 := by
      have hCov_le : Cov.card ≤ 6 := (Finset.card_le_card (Finset.filter_subset _ R0)).trans (le_of_eq hR6)
      have h1 : Rp.card = R0.card - Cov.card := by rw [hRp_eq]; exact Finset.card_sdiff_of_subset (Finset.filter_subset _ R0)
      omega
    let M : Finset V := (NY.erase w) ∪ (Cov.erase r)
    have hrCov : r ∈ Cov := Finset.mem_filter.mpr ⟨hrR0, Or.inl rfl⟩
    have hM_disj : Disjoint (NY.erase w) (Cov.erase r) := Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hx2).2).1).2.2 v0
        (Finset.mem_singleton_self _) ((G.mem_neighborFinset v0 x).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hx1).2).1)
    have hM_card : M.card = 4 := by
      dsimp only [M]; rw [Finset.card_union_of_disjoint hM_disj, Finset.card_erase_of_mem hwNY,
        Finset.card_erase_of_mem hrCov, hNY_card, hCov3]
    have hM_sub : M ⊆ Y := Finset.union_subset
      (fun x hx => (Finset.mem_inter.mp (Finset.mem_erase.mp hx).2).2)
      (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).1).1)
    have hM_adj : ∀ x ∈ M, ∃ d ∈ D2, G.Adj d x := fun x hx => by
      rcases Finset.mem_union.mp hx with h | h
      · exact ⟨v0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
          (G.mem_neighborFinset v0 x).mp (Finset.mem_inter.mp (Finset.mem_erase.mp h).2).1⟩
      · rcases (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2 with h1 | h2 | h3
        · exact absurd h1 (Finset.mem_erase.mp h).1
        · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), h2⟩
        · exact ⟨r, Finset.mem_insert_self _ _, h3⟩
    by_cases hM2 : ∃ x ∈ M, 2 ≤ (Rp.filter (fun y => G.Adj x y)).card
    · obtain ⟨x, hxM, hx2⟩ := hM2
      obtain ⟨d, hdD2, hdx⟩ := hM_adj x hxM
      let D3 := insert x D2
      have hD3_card : D3.card ≤ 4 := by dsimp only [D3]; have := Finset.card_insert_le x D2; omega
      let R3 := Y.filter (fun y => y ∉ D3 ∧ ∀ d ∈ D3, ¬ G.Adj d y)
      have hR3_sub : R3 ⊆ Rp \ Rp.filter (fun y => G.Adj x y) := fun y hy => by
        obtain ⟨hyY, hyD3, hyno3⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hyY, fun h => hyD3 (Finset.mem_insert_of_mem h),
          fun d hd => hyno3 d (Finset.mem_insert_of_mem hd)⟩, fun hm => hyno3 x (Finset.mem_insert_self _ _) (Finset.mem_filter.mp hm).2⟩
      have hR3_le : R3.card ≤ 1 := by
        have h1 := Finset.card_le_card hR3_sub
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hRp3] at h1; omega
      exact hfinish D3 (Finset.insert_subset (hM_sub hxM) (Finset.insert_subset hrY (Finset.insert_subset hwY hD0_sub)))
        ⟨x, Finset.mem_insert_self _ _⟩ (isConnectedSet_insert_of_adj G hD2_conn hdD2 hdx.symm) (by omega) R3 rfl (by omega)
    · push Not at hM2
      have hRp_sub_M : ∀ y ∈ Rp, G.neighborFinset y ∩ Y ⊆ (Rp.erase y) ∪ M := fun y hy u hu => by
        have hyR0 := (Finset.mem_sdiff.mp (hRp_eq ▸ hy)).1
        have huy := (G.mem_neighborFinset y u).mp (Finset.mem_inter.mp hu).1
        obtain ⟨hsub, _, _⟩ := nc10_R_nbr_split G Y D0 NY R0 hNY_eq rfl y hyR0
        rcases Finset.mem_union.mp (hsub hu) with h | h
        · by_cases huCov : u ∈ Cov
          · have hne_ur : u ≠ r := fun h1 => (Finset.mem_filter.mp hy).2.2 r (Finset.mem_insert_self _ _) (h1 ▸ huy.symm)
            exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne_ur, huCov⟩))
          · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1,
              hRp_eq.symm ▸ Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp h).2, huCov⟩⟩)
        · have hu_new : u ≠ w := fun h1 => (Finset.mem_filter.mp hy).2.2 w
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (h1 ▸ huy.symm)
          exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hu_new, (Finset.mem_filter.mp h).1⟩))
      -- Every `y ∈ Rp` has `|(M.filter (Adj · y))| ≤ 1`? No, `≤ 1` for each `x ∈ M`, Wait: `|M| = 4`, so sum ≤ 4!
      -- Wait: `Rp` has 3 vertices, each has `deg_{Rp}(y) ≤ 2` so `deg_M(y) ≥ 1`, AND if `sum_{y in Rp} deg_M(y) ≤ 4`,
      -- Actually look: if NO `x ∈ M` hits `≥ 2` of `Rp`, then EVERY `x ∈ M` hits `≤ 1` of `Rp`, so `sum_{y ∈ Rp} deg_M(y) ≤ |M| = 4`?
      -- Wait: `|Rp| = 3`, `K_3` gives `deg_M(y) = 1` each (`sum = 3`), OR `P_3` gives `2 + 1 + 2 = 5 > 4`!!
      -- SO `Rp` MUST BE `K_3` (ALL PAIRWISE ADJACENT, `∀ a b ∈ Rp, a ≠ b → G.Adj a b`)!!
      have hRp_all : ∀ a ∈ Rp, ∀ b ∈ Rp, a ≠ b → G.Adj a b := by
        by_contra hno; push Not at hno
        obtain ⟨a, haRp, b, hbRp, hne_ab, hnoab⟩ := hno
        have haM : 2 ≤ (M.filter (fun x => G.Adj x a)).card := by
          have hs : G.neighborFinset a ∩ Y ⊆ ((Rp.erase a).erase b) ∪ M.filter (fun x => G.Adj x a) := fun u hu => by
            rcases Finset.mem_union.mp (hRp_sub_M a haRp hu) with h | h
            · exact Finset.mem_union_left _ (Finset.mem_erase.mpr
                ⟨fun hub => hnoab (hub ▸ (G.mem_neighborFinset a u).mp (Finset.mem_inter.mp hu).1), h⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, ((G.mem_neighborFinset a u).mp (Finset.mem_inter.mp hu).1).symm⟩)
          have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_ab.symm, hbRp⟩),
              Finset.card_erase_of_mem haRp, hRp3, hY3 a (Finset.mem_filter.mp haRp).1] at hc; omega
        have hbM : 2 ≤ (M.filter (fun x => G.Adj x b)).card := by
          have hs : G.neighborFinset b ∩ Y ⊆ ((Rp.erase b).erase a) ∪ M.filter (fun x => G.Adj x b) := fun u hu => by
            rcases Finset.mem_union.mp (hRp_sub_M b hbRp hu) with h | h
            · exact Finset.mem_union_left _ (Finset.mem_erase.mpr
                ⟨fun hua => hnoab (hua ▸ (G.mem_neighborFinset b u).mp (Finset.mem_inter.mp hu).1).symm, h⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, ((G.mem_neighborFinset b u).mp (Finset.mem_inter.mp hu).1).symm⟩)
          have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_ab, haRp⟩),
              Finset.card_erase_of_mem hbRp, hRp3, hY3 b (Finset.mem_filter.mp hbRp).1] at hc; omega
        have hc_ex : ∃ c ∈ Rp, c ≠ a ∧ c ≠ b := by
          have hcard1 : ((Rp.erase a).erase b).card = 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_ab.symm, hbRp⟩), Finset.card_erase_of_mem haRp, hRp3]
          obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((Rp.erase a).erase b).card)
          exact ⟨c, (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2,
            (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1, (Finset.mem_erase.mp hc).1⟩
        obtain ⟨c, hcRp, hca, hcb⟩ := hc_ex
        have hcM : 1 ≤ (M.filter (fun x => G.Adj x c)).card := by
          have hs : G.neighborFinset c ∩ Y ⊆ (Rp.erase c) ∪ M.filter (fun x => G.Adj x c) := fun u hu => by
            rcases Finset.mem_union.mp (hRp_sub_M c hcRp hu) with h | h
            · exact Finset.mem_union_left _ h
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, ((G.mem_neighborFinset c u).mp (Finset.mem_inter.mp hu).1).symm⟩)
          have hc' := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
          rw [Finset.card_erase_of_mem hcRp, hRp3, hY3 c (Finset.mem_filter.mp hcRp).1] at hc'; omega
        have hsum_le4 : ∑ x ∈ M, (Rp.filter (fun y => G.Adj x y)).card ≤ 4 := by
          calc ∑ x ∈ M, (Rp.filter (fun y => G.Adj x y)).card
              ≤ ∑ _x ∈ M, 1 := Finset.sum_le_sum fun x hx => by have := hM2 x hx; omega
            _ = M.card := by simp
            _ = 4 := hM_card
        have hsum_eq : ∑ x ∈ M, (Rp.filter (fun y => G.Adj x y)).card =
            ∑ y ∈ Rp, (M.filter (fun x => G.Adj x y)).card := by
          simp only [Finset.card_filter]; rw [Finset.sum_comm]
        have hge5 : 5 ≤ ∑ y ∈ Rp, (M.filter (fun x => G.Adj x y)).card := by
          have hRp_eq3 : Rp = {a, b, c} := by
            refine (Finset.eq_of_subset_of_card_le (fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact haRp
              · rcases Finset.mem_insert.mp hz' with rfl | hzc
                · exact hbRp
                · rw [Finset.mem_singleton.mp hzc]; exact hcRp)
              (by
                have hc3 : ({a, b, c} : Finset V).card = 3 := by
                  rw [Finset.card_insert_of_notMem (by simp [hne_ab, hca.symm]),
                      Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hcb.symm), Finset.card_singleton]
                omega)).symm
          rw [hRp_eq3, Finset.sum_insert (by simp [hne_ab, hca.symm]),
              Finset.sum_insert (Finset.notMem_singleton.mpr hcb.symm), Finset.sum_singleton]
          omega
        omega
      -- Every vertex in `Rp` (`K_3`) has `≥ 1` neighbor in `M`.
      -- Could ALL 3 vertices of `Rp` only hit `NY.erase w` (card = 2)? NO! By Pigeonhole, some `x ∈ NY.erase w` would hit ≥ 2 of `Rp`!
      -- Therefore, SOME `a0 ∈ Rp` hits SOME `x ∈ Cov.erase r`!
      have hex_Cov : ∃ a0 ∈ Rp, ∃ x ∈ Cov.erase r, G.Adj x a0 := by
        by_contra hno; push Not at hno
        have hNY_all : ∀ a0 ∈ Rp, ∃ x ∈ NY.erase w, G.Adj x a0 := fun a0 ha0 => by
          have h1 : 1 ≤ (M.filter (fun x => G.Adj x a0)).card := by
            have hs : G.neighborFinset a0 ∩ Y ⊆ (Rp.erase a0) ∪ M.filter (fun x => G.Adj x a0) := fun u hu => by
              rcases Finset.mem_union.mp (hRp_sub_M a0 ha0 hu) with h | h
              · exact Finset.mem_union_left _ h
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, ((G.mem_neighborFinset a0 u).mp (Finset.mem_inter.mp hu).1).symm⟩)
            have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
            rw [Finset.card_erase_of_mem ha0, hRp3, hY3 a0 (Finset.mem_filter.mp ha0).1] at hc; omega
          obtain ⟨x, hx⟩ := Finset.card_pos.mp h1
          have hxM := (Finset.mem_filter.mp hx).1; have hxa0 := (Finset.mem_filter.mp hx).2
          rcases Finset.mem_union.mp hxM with hN | hC
          · exact ⟨x, hN, hxa0⟩
          · exact absurd hxa0 (hno a0 ha0 x hC)
        have hsum_ge3 : 3 ≤ ∑ x ∈ NY.erase w, (Rp.filter (fun y => G.Adj x y)).card := by
          have heq_s : ∑ x ∈ NY.erase w, (Rp.filter (fun y => G.Adj x y)).card =
              ∑ y ∈ Rp, ((NY.erase w).filter (fun x => G.Adj x y)).card := by
            simp only [Finset.card_filter]; rw [Finset.sum_comm]
          rw [heq_s]
          calc 3 = Rp.card := hRp3.symm
            _ = ∑ _y ∈ Rp, 1 := by simp
            _ ≤ ∑ y ∈ Rp, ((NY.erase w).filter (fun x => G.Adj x y)).card := Finset.sum_le_sum fun y hy => by
              obtain ⟨x, hx, hxy⟩ := hNY_all y hy; exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxy⟩⟩
        have hle2 : ∑ x ∈ NY.erase w, (Rp.filter (fun y => G.Adj x y)).card ≤ 2 := by
          calc ∑ x ∈ NY.erase w, (Rp.filter (fun y => G.Adj x y)).card
              ≤ ∑ _x ∈ NY.erase w, 1 := Finset.sum_le_sum fun x hx => by
                have := hM2 x (Finset.mem_union_left _ hx); omega
            _ = (NY.erase w).card := by simp
            _ = 2 := by rw [Finset.card_erase_of_mem hwNY, hNY_card]
        omega
      obtain ⟨a0, ha0Rp, x, hxCov, hxa0⟩ := hex_Cov
      have hxY := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hxCov).2).1).1
      have ha0Y := (Finset.mem_filter.mp ha0Rp).1
      obtain ⟨d, hdD2, hdx⟩ := hM_adj x (Finset.mem_union_right _ hxCov)
      let D4 := insert a0 (insert x D2)
      have hD4_card : D4.card ≤ 5 := by
        dsimp only [D4]; have ha := Finset.card_insert_le a0 (insert x D2)
        have hb := Finset.card_insert_le x D2; omega
      have hD4_conn : IsConnectedSet G D4 := isConnectedSet_insert_of_adj G
        (isConnectedSet_insert_of_adj G hD2_conn hdD2 hdx.symm) (Finset.mem_insert_self _ _) hxa0.symm
      refine ⟨D4, Finset.insert_subset ha0Y (Finset.insert_subset hxY (Finset.insert_subset hrY (Finset.insert_subset hwY hD0_sub))),
        hD4_card, hD4_conn, ⟨a0, Finset.mem_insert_self _ _⟩, fun y hy => ?_⟩
      rcases hcov_base y hy with hyD | hyN | hyR
      · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyD))))
      · exact Or.inr ⟨v0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))),
          (G.mem_neighborFinset v0 y).mp (Finset.mem_inter.mp hyN).1⟩
      · by_cases hyCov : y ∈ Cov
        · rcases (Finset.mem_filter.mp hyCov).2 with rfl | hwy | hry
          · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
          · exact Or.inr ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))), hwy⟩
          · exact Or.inr ⟨r, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), hry⟩
        · have hyRp : y ∈ Rp := hRp_eq.symm ▸ Finset.mem_sdiff.mpr ⟨hyR, hyCov⟩
          by_cases hya0 : y = a0
          · exact Or.inl (hya0 ▸ Finset.mem_insert_self _ _)
          · exact Or.inr ⟨a0, Finset.mem_insert_self _ _, hRp_all a0 ha0Rp y hyRp (fun h => hya0 h.symm)⟩

private lemma nc10_Y_has_cds_b5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (hY9 : 9 ≤ Y.card) (hY10 : Y.card ≤ 10)
    (hYconn : (G.induce (Y : Set V)).Connected)
    (hYint : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card) :
    ∃ DY : Finset V, DY ⊆ Y ∧ DY.card ≤ Y.card - 5 ∧ IsConnectedSet G DY ∧
      DY.Nonempty ∧ ∀ y ∈ Y, y ∈ DY ∨ ∃ d ∈ DY, G.Adj d y := by
  classical
  by_cases hex4 : ∃ v0 ∈ Y, 4 ≤ (G.neighborFinset v0 ∩ Y).card
  · obtain ⟨v0, hv0Y, hv0deg4⟩ := hex4
    obtain ⟨DY, hDYY, hDYc, hDYconn, ⟨a, ha⟩, hDYdom⟩ :=
      nc10_Y_single_anchor_deg4 G Y (by omega) hY10 hYconn hYint Y Subset.rfl v0 hv0Y hv0deg4
    exact ⟨DY, hDYY, hDYc, hDYconn, ⟨a, (Finset.mem_inter.mp ha).1⟩, hDYdom⟩
  · push Not at hex4
    have hY3 : ∀ v ∈ Y, (G.neighborFinset v ∩ Y).card = 3 := fun v hv => by
      have := hYint v hv; have := hex4 v hv; omega
    by_cases hY9e : Y.card = 9
    · -- A 9-vertex 3-regular graph does not exist (`9 * 3 = 27` is odd, while `∑ v ∈ Y, deg_Y(v)` is even!).
      exfalso
      let H := G.induce (Y : Set V)
      have hsum_even : Even (∑ v : (Y : Set V), H.degree v) := by
        rw [SimpleGraph.sum_degrees_eq_twice_card_edges]; exact even_two_mul _
      have hsum_27 : ∑ v : (Y : Set V), H.degree v = 27 := by
        calc ∑ v : (Y : Set V), H.degree v
            = ∑ v : (Y : Set V), 3 := Finset.sum_congr rfl fun v _ => by
              rw [induce_deg_eq_inter_nc10]; exact hY3 v.1 v.2
          _ = Fintype.card (Y : Set V) * 3 := by simp
          _ = 27 := by have hcY : Fintype.card (Y : Set V) = 9 := (Fintype.card_coe Y).trans hY9e; rw [hcY]
      rw [hsum_27] at hsum_even
      exact absurd hsum_even (by decide)
    · have hY10e : Y.card = 10 := by omega
      obtain ⟨DY, hDYY, hDYc, hDYconn, hDYne, hDYdom⟩ := nc10_Y_3reg_b10_cds5 G Y hY10e hYconn hY3
      exact ⟨DY, hDYY, by omega, hDYconn, hDYne, hDYdom⟩

private lemma nc10_X5_hamPath_uz (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (hX5 : X.card = 5)
    (hXint : ∀ v ∈ X, 3 ≤ (G.neighborFinset v ∩ X).card)
    (Au Az : Finset V) (hAuSub : Au ⊆ X) (hAzSub : Az ⊆ X) (hdisj : Disjoint Au Az)
    (hAuNe : Au.Nonempty) (hAzNe : Az.Nonempty) :
    ∃ xz ∈ Az, ∃ xu ∈ Au, ∃ PX : PathVec G 4,
      PX.f 0 = xz ∧ PX.f (Fin.last 4) = xu ∧ ∀ i, PX.f i ∈ X := by
  classical
  obtain ⟨Cyc⟩ := nc2_hamCycle_of_ore_finset G X (by omega) fun a ha b hb _ _ => by
    have := hXint a ha; have := hXint b hb; omega
  let C0 : CycleVec (G.induce (X : Set V)) 5 := hX5 ▸ Cyc
  let H := G.induce (X : Set V)
  have hcardX : Fintype.card (X : Set V) = 5 := (Fintype.card_coe X).trans hX5
  have hbij : Function.Bijective C0.f :=
    (Fintype.bijective_iff_injective_and_card C0.f).mpr ⟨C0.inj, by rw [Fintype.card_fin, hcardX]⟩
  obtain ⟨xz0, hxz0Az⟩ := hAzNe
  obtain ⟨iz, hiz⟩ := hbij.2 ⟨xz0, hAzSub hxz0Az⟩
  let C := C0.rotate iz
  have h0' : C.f 0 = C0.f iz := by
    dsimp [C, CycleVec.rotate]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt iz.2]
  have hC0 : (C.f 0).1 ∈ Az := by rw [h0', hiz]; exact hxz0Az
  have hC_surj : Function.Surjective C.f :=
    ((Fintype.bijective_iff_injective_and_card C.f).mpr ⟨C.inj, by rw [Fintype.card_fin, hcardX]⟩).2
  obtain ⟨xu0, hxu0Au⟩ := hAuNe
  obtain ⟨j0, hj0⟩ := hC_surj ⟨xu0, hAuSub hxu0Au⟩
  have hj0_ne0 : j0.1 ≠ 0 := fun h => by
    have heq : xu0 = xz0 := by
      have h1 := congrArg (fun x => x.1) ((congrArg C.f (Fin.ext h)).trans h0')
      rw [hj0, hiz] at h1; exact h1
    exact Finset.disjoint_left.mp hdisj hxu0Au (heq ▸ hxz0Az)
  have hadj : ∀ a b : Fin 5, (a.1 + 1) % 5 = b.1 → H.Adj (C.f a) (C.f b) := fun a b h => by
    have ha := C.adj a
    have heq : (⟨(a.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = b := Fin.ext h
    rw [heq] at ha; exact ha
  let mkP : ∀ (p : Fin 5 → Fin 5), Function.Injective p →
      (∀ i : Fin 4, H.Adj (C.f (p i.castSucc)) (C.f (p i.succ))) →
      (C.f (p 0)).1 ∈ Az → (C.f (p (Fin.last 4))).1 ∈ Au →
      ∃ xz ∈ Az, ∃ xu ∈ Au, ∃ PX : PathVec G 4,
        PX.f 0 = xz ∧ PX.f (Fin.last 4) = xu ∧ ∀ i, PX.f i ∈ X := fun p hp ha h0 hl =>
    ⟨_, h0, _, hl, ⟨fun i => (C.f (p i)).1, fun _ _ heq => hp (C.inj (Subtype.ext heq)), ha⟩, rfl, rfl,
      fun i => (C.f (p i)).2⟩
  rcases (by omega : j0.1 = 1 ∨ j0.1 = 2 ∨ j0.1 = 3 ∨ j0.1 = 4) with h1 | h2 | h3 | h4
  · have hxu1 : (C.f 1).1 ∈ Au := by
      have := congrArg (fun x => x.1) ((congrArg C.f (show (1 : Fin 5) = j0 from Fin.ext h1.symm)).trans hj0)
      rw [this]; exact hxu0Au
    exact mkP ![0, 4, 3, 2, 1] (by decide) (fun i => by
      fin_cases i
      · exact (hadj 4 0 (by decide)).symm
      · exact (hadj 3 4 (by decide)).symm
      · exact (hadj 2 3 (by decide)).symm
      · exact (hadj 1 2 (by decide)).symm) hC0 hxu1
  · have hdeg1 : 3 ≤ H.degree (C.f 1) := by rw [induce_deg_eq_inter_nc10]; exact hXint (C.f 1).1 (C.f 1).2
    have h1_hit : H.Adj (C.f 1) (C.f 3) ∨ H.Adj (C.f 1) (C.f 4) := by
      by_contra hno; push Not at hno
      have hs : H.neighborFinset (C.f 1) ⊆ {C.f 0, C.f 2} := fun y hy => by
        obtain ⟨k, rfl⟩ := hC_surj y
        have hk := (H.mem_neighborFinset (C.f 1) (C.f k)).mp hy
        fin_cases k
        · simp
        · exact absurd hk (H.loopless.irrefl _)
        · simp
        · exact absurd hk hno.1
        · exact absurd hk hno.2
      have hc := Finset.card_le_card hs; rw [H.card_neighborFinset_eq_degree] at hc
      have hc2 : ({C.f 0, C.f 2} : Finset (X : Set V)).card ≤ 2 := Finset.card_insert_le _ _ |>.trans (by simp)
      omega
    have hxu2 : (C.f 2).1 ∈ Au := by
      have := congrArg (fun x => x.1) ((congrArg C.f (show (2 : Fin 5) = j0 from Fin.ext h2.symm)).trans hj0)
      rw [this]; exact hxu0Au
    rcases h1_hit with h13 | h14
    · exact mkP ![0, 4, 3, 1, 2] (by decide) (fun i => by
        fin_cases i
        · exact (hadj 4 0 (by decide)).symm
        · exact (hadj 3 4 (by decide)).symm
        · exact h13.symm
        · exact hadj 1 2 (by decide)) hC0 hxu2
    · exact mkP ![0, 1, 4, 3, 2] (by decide) (fun i => by
        fin_cases i
        · exact hadj 0 1 (by decide)
        · exact h14
        · exact (hadj 3 4 (by decide)).symm
        · exact (hadj 2 3 (by decide)).symm) hC0 hxu2
  · have hdeg4 : 3 ≤ H.degree (C.f 4) := by rw [induce_deg_eq_inter_nc10]; exact hXint (C.f 4).1 (C.f 4).2
    have h4_hit : H.Adj (C.f 4) (C.f 1) ∨ H.Adj (C.f 4) (C.f 2) := by
      by_contra hno; push Not at hno
      have hs : H.neighborFinset (C.f 4) ⊆ {C.f 0, C.f 3} := fun y hy => by
        obtain ⟨k, rfl⟩ := hC_surj y
        have hk := (H.mem_neighborFinset (C.f 4) (C.f k)).mp hy
        fin_cases k
        · simp
        · exact absurd hk hno.1
        · exact absurd hk hno.2
        · simp
        · exact absurd hk (H.loopless.irrefl _)
      have hc := Finset.card_le_card hs; rw [H.card_neighborFinset_eq_degree] at hc
      have hc2 : ({C.f 0, C.f 3} : Finset (X : Set V)).card ≤ 2 := Finset.card_insert_le _ _ |>.trans (by simp)
      omega
    have hxu3 : (C.f 3).1 ∈ Au := by
      have := congrArg (fun x => x.1) ((congrArg C.f (show (3 : Fin 5) = j0 from Fin.ext h3.symm)).trans hj0)
      rw [this]; exact hxu0Au
    rcases h4_hit with h41 | h42
    · exact mkP ![0, 4, 1, 2, 3] (by decide) (fun i => by
        fin_cases i
        · exact (hadj 4 0 (by decide)).symm
        · exact h41
        · exact hadj 1 2 (by decide)
        · exact hadj 2 3 (by decide)) hC0 hxu3
    · exact mkP ![0, 1, 2, 4, 3] (by decide) (fun i => by
        fin_cases i
        · exact hadj 0 1 (by decide)
        · exact hadj 1 2 (by decide)
        · exact h42.symm
        · exact (hadj 3 4 (by decide)).symm) hC0 hxu3
  · have hxu4 : (C.f 4).1 ∈ Au := by
      have := congrArg (fun x => x.1) ((congrArg C.f (show (4 : Fin 5) = j0 from Fin.ext h4.symm)).trans hj0)
      rw [this]; exact hxu0Au
    exact mkP ![0, 1, 2, 3, 4] (by decide) (fun i => by
      fin_cases i
      · exact hadj 0 1 (by decide)
      · exact hadj 1 2 (by decide)
      · exact hadj 2 3 (by decide)
      · exact hadj 3 4 (by decide)) hC0 hxu4

private lemma nc10_connected_of_hLs_59 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (u z : V) (huz : u ≠ z) (hnotuz : ¬ G.Adj u z)
    (X Y : Finset V)
    (hzX : z ∉ X) (huX : u ∉ X) (hzY : z ∉ Y) (huY : u ∉ Y)
    (hpart : ∀ w : V, w ≠ z → w ≠ u → w ∈ X ∨ w ∈ Y)
    (hnoXY : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y)
    (hcardV : X.card + Y.card + 2 = Fintype.card V)
    (hX5 : X.card = 5) (hY9 : Y.card = 9)
    (hXint : ∀ v ∈ X, 3 ≤ (G.neighborFinset v ∩ X).card)
    (hYint : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card)
    (hLs : Ls G < 8) :
    (G.induce (Y : Set V)).Connected := by
  classical
  haveI : Nonempty (Y : Set V) := by
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
    exact ⟨⟨y, hy⟩⟩
  by_contra hdisc
  have hnotall : ¬ ∀ a b : (Y : Set V), (G.induce (Y : Set V)).Reachable a b := fun h =>
    hdisc (SimpleGraph.Connected.mk h)
  push Not at hnotall
  obtain ⟨y1, y2, hnotr⟩ := hnotall
  let Y1 : Finset V := Y.filter (fun w => ∃ hw : w ∈ Y, (G.induce (Y : Set V)).Reachable y1 ⟨w, hw⟩)
  let Y2 : Finset V := Y \ Y1
  have hY1_sub : Y1 ⊆ Y := Finset.filter_subset _ _
  have hY2_sub : Y2 ⊆ Y := Finset.sdiff_subset
  have hy1_Y1 : y1.1 ∈ Y1 := Finset.mem_filter.mpr ⟨y1.2, y1.2, SimpleGraph.Reachable.refl y1⟩
  have hy2_Y2 : y2.1 ∈ Y2 := Finset.mem_sdiff.mpr ⟨y2.2, fun hm => by
    rcases Finset.mem_filter.mp hm with ⟨_, hw, hr⟩; exact hnotr (by convert hr)⟩
  have hY1_cl : ∀ a ∈ Y1, ∀ b ∈ Y, G.Adj a b → b ∈ Y1 := fun a ha b hb hab => by
    rcases Finset.mem_filter.mp ha with ⟨haY, _, hr⟩
    exact Finset.mem_filter.mpr ⟨hb, hb, hr.trans (show (G.induce (Y : Set V)).Adj ⟨a, haY⟩ ⟨b, hb⟩ from hab).reachable⟩
  have hY2_cl : ∀ a ∈ Y2, ∀ b ∈ Y, G.Adj a b → b ∈ Y2 := fun a ha b hb hab =>
    Finset.mem_sdiff.mpr ⟨hb, fun hb1 => (Finset.mem_sdiff.mp ha).2 (hY1_cl b hb1 a (Finset.mem_sdiff.mp ha).1 hab.symm)⟩
  have hY1_4 : 4 ≤ Y1.card := nc4_comp_card_ge4 G Y Y1 hY1_sub ⟨y1.1, hy1_Y1⟩ hYint hY1_cl
  have hY2_4 : 4 ≤ Y2.card := nc4_comp_card_ge4 G Y Y2 hY2_sub ⟨y2.1, hy2_Y2⟩ hYint hY2_cl
  have hYsum : Y1.card + Y2.card = 9 := by
    dsimp only [Y2]; have := Finset.card_sdiff_add_card_eq_card hY1_sub; omega
  have hY1_hi : Y1.card ≤ 5 := by omega
  have hY2_hi : Y2.card ≤ 5 := by omega
  have hnoY12 : ∀ a ∈ Y1, ∀ b ∈ Y2, ¬ G.Adj a b := fun a ha b hb hab =>
    (Finset.mem_sdiff.mp hb).2 (hY1_cl a ha b (hY2_sub hb) hab)
  have hY1_int : ∀ v ∈ Y1, 3 ≤ (G.neighborFinset v ∩ Y1).card := fun v hv => by
    have hsub : G.neighborFinset v ∩ Y ⊆ G.neighborFinset v ∩ Y1 := fun w hw =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
        hY1_cl v hv w (Finset.mem_inter.mp hw).2 ((G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1)⟩
    exact (hYint v (hY1_sub hv)).trans (Finset.card_le_card hsub)
  have hY2_int : ∀ v ∈ Y2, 3 ≤ (G.neighborFinset v ∩ Y2).card := fun v hv => by
    have hsub : G.neighborFinset v ∩ Y ⊆ G.neighborFinset v ∩ Y2 := fun w hw =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
        hY2_cl v hv w (Finset.mem_inter.mp hw).2 ((G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1)⟩
    exact (hYint v (hY2_sub hv)).trans (Finset.card_le_card hsub)
  -- Three components `X` (`5`), `Y1` (`4` or `5`), `Y2` (`5` or `4`)!
  have hpart3 : ∀ w : V, w ≠ z → w ≠ u → w ∈ X ∨ w ∈ Y1 ∨ w ∈ Y2 := fun w hwz hwu => by
    rcases hpart w hwz hwu with hX | hY
    · exact Or.inl hX
    · by_cases h1 : w ∈ Y1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hY, h1⟩))
  have hof_rich : ∀ (R A B : Finset V), 4 ≤ R.card → R.card ≤ 5 → 4 ≤ A.card → A.card ≤ 5 →
      4 ≤ B.card → B.card ≤ 5 →
      (∀ v ∈ R, 3 ≤ (G.neighborFinset v ∩ R).card) →
      (∀ v ∈ A, 3 ≤ (G.neighborFinset v ∩ A).card) →
      (∀ v ∈ B, 3 ≤ (G.neighborFinset v ∩ B).card) →
      (∀ w : V, w ≠ z → w ≠ u → w ∈ R ∨ w ∈ A ∨ w ∈ B) →
      (∃ ru ∈ R, G.Adj u ru) → (∃ rz ∈ R, G.Adj z rz) →
      (∃ a ∈ A, G.Adj u a ∨ G.Adj z a) → (∃ b ∈ B, G.Adj u b ∨ G.Adj z b) →
      (if R.card = 4 then 2 else 3) + (if A.card = 4 then 1 else 2) + (if B.card = 4 then 1 else 2) ≤ 6 →
      False := by
    intro R A B hR4 hR5 hA4 hA5 hB4 hB5 hdR hdA hdB hpt ⟨ru, hruR, huru⟩ ⟨rz, hrzR, hzrz⟩ ⟨a, haA, hauz⟩ ⟨b, hbB, hbuz⟩ hbud
    obtain ⟨DR, _, hruDR, hrzDR, hDRc, hDRconn, hDRdom⟩ := nc10_block_cds2 G R hR4 (by omega) hdR ru rz hruR hrzR
    obtain ⟨DA, _, haDA, hDAc, hDAconn, hDAdom⟩ := nc10_block_cds1 G A hA4 (by omega) hdA a haA
    obtain ⟨DB, _, hbDB, hDBc, hDBconn, hDBdom⟩ := nc10_block_cds1 G B hB4 (by omega) hdB b hbB
    let D : Finset V := insert u (insert z (DR ∪ DA ∪ DB))
    have hD_card : D.card ≤ 8 := by
      dsimp only [D]
      have h1 := Finset.card_insert_le u (insert z (DR ∪ DA ∪ DB))
      have h2 := Finset.card_insert_le z (DR ∪ DA ∪ DB)
      have h3 := Finset.card_union_le (DR ∪ DA) DB
      have h4 := Finset.card_union_le DR DA
      by_cases hR4e : R.card = 4 <;> by_cases hA4e : A.card = 4 <;> by_cases hB4e : B.card = 4 <;>
        simp only [hR4e, hA4e, hB4e, ite_true, ite_false] at hDRc hDAc hDBc hbud <;> omega
    have hD_sub : DR ⊆ D ∧ DA ⊆ D ∧ DB ⊆ D :=
      ⟨fun v hv => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hv))),
       fun v hv => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hv))),
       fun v hv => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hv))⟩
    have huD : u ∈ D := Finset.mem_insert_self _ _
    have hzD : z ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hto_u : ∀ x ∈ D, ReachIn G D x u := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact ⟨SimpleGraph.Walk.nil, fun w hw => by simp at hw; exact hw ▸ huD⟩
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · obtain ⟨W, hW⟩ := hDRconn.2 rz hrzDR ru hruDR
          exact rIn_trans G D (rIn_step G D hzD (hD_sub.1 hrzDR) hzrz)
            (rIn_trans G D ⟨W, fun w hw => hD_sub.1 (hW w hw)⟩ (rIn_step G D (hD_sub.1 hruDR) huD huru.symm))
        · rcases Finset.mem_union.mp hx2 with hx12 | hxB
          · rcases Finset.mem_union.mp hx12 with hxR | hxA
            · obtain ⟨W, hW⟩ := hDRconn.2 x hxR ru hruDR
              exact rIn_trans G D ⟨W, fun w hw => hD_sub.1 (hW w hw)⟩ (rIn_step G D (hD_sub.1 hruDR) huD huru.symm)
            · obtain ⟨W, hW⟩ := hDAconn.2 x hxA a haDA
              have hWalk := (⟨W, fun w hw => hD_sub.2.1 (hW w hw)⟩ : ReachIn G D x a)
              rcases hauz with hua | hza
              · exact rIn_trans G D hWalk (rIn_step G D (hD_sub.2.1 haDA) huD hua.symm)
              · obtain ⟨WR, hWR⟩ := hDRconn.2 rz hrzDR ru hruDR
                exact rIn_trans G D hWalk (rIn_trans G D (rIn_step G D (hD_sub.2.1 haDA) hzD hza.symm)
                  (rIn_trans G D (rIn_step G D hzD (hD_sub.1 hrzDR) hzrz)
                    (rIn_trans G D ⟨WR, fun w hw => hD_sub.1 (hWR w hw)⟩ (rIn_step G D (hD_sub.1 hruDR) huD huru.symm))))
          · obtain ⟨W, hW⟩ := hDBconn.2 x hxB b hbDB
            have hWalk := (⟨W, fun w hw => hD_sub.2.2 (hW w hw)⟩ : ReachIn G D x b)
            rcases hbuz with hub | hzb
            · exact rIn_trans G D hWalk (rIn_step G D (hD_sub.2.2 hbDB) huD hub.symm)
            · obtain ⟨WR, hWR⟩ := hDRconn.2 rz hrzDR ru hruDR
              exact rIn_trans G D hWalk (rIn_trans G D (rIn_step G D (hD_sub.2.2 hbDB) hzD hzb.symm)
                (rIn_trans G D (rIn_step G D hzD (hD_sub.1 hrzDR) hzrz)
                  (rIn_trans G D ⟨WR, fun w hw => hD_sub.1 (hWR w hw)⟩ (rIn_step G D (hD_sub.1 hruDR) huD huru.symm))))
    have hD_conn : IsConnectedSet G D := ⟨⟨u, huD⟩, fun x hx y hy => rIn_trans G D (hto_u x hx) (rIn_symm G D (hto_u y hy))⟩
    have hD_dom : IsDomSet G D := isDomSet_of_mem_or_adj_nc10 G fun v => by
      by_cases hvu : v = u
      · exact Or.inl (hvu ▸ huD)
      · by_cases hvz : v = z
        · exact Or.inl (hvz ▸ hzD)
        · rcases hpt v hvz hvu with hR | hA | hB
          · rcases hDRdom v hR with h | ⟨d, hd, hdv⟩
            · exact Or.inl (hD_sub.1 h)
            · exact Or.inr ⟨d, hD_sub.1 hd, hdv⟩
          · rcases hDAdom v hA with h | ⟨d, hd, hdv⟩
            · exact Or.inl (hD_sub.2.1 h)
            · exact Or.inr ⟨d, hD_sub.2.1 hd, hdv⟩
          · rcases hDBdom v hB with h | ⟨d, hd, hdv⟩
            · exact Or.inl (hD_sub.2.2 h)
            · exact Or.inr ⟨d, hD_sub.2.2 hd, hdv⟩
    exact delZ_s4_cds_contra G hLs (by omega) D (by omega) hD_conn hD_dom
  -- Use `nc3_rich_or` or direct edge-leaving argument on each of `X, Y1, Y2` to get anchors!
  have hanc_of : ∀ (C : Finset V), z ∉ C → u ∉ C → C.Nonempty →
      (∀ a ∈ C, ∀ b ∉ C, b ≠ z → b ≠ u → ¬ G.Adj a b) →
      ∃ c ∈ C, G.Adj u c ∨ G.Adj z c := by
    intro C hzC huC hCne hnoC
    obtain ⟨c0, hc0⟩ := hCne
    obtain ⟨c, hcC, t, ht_notC, hct⟩ := exists_edge_leaving_nc10 G hConn C hc0 hzC
    by_cases htu : t = u
    · exact ⟨c, hcC, Or.inl (htu ▸ hct.symm)⟩
    · by_cases htz : t = z
      · exact ⟨c, hcC, Or.inr (htz ▸ hct.symm)⟩
      · exact absurd hct (hnoC c hcC t ht_notC htz htu)
  have hXanc := hanc_of X hzX huX (Finset.card_pos.mp (by omega)) fun a ha b hb hbz hbu => by
    rcases hpart b hbz hbu with h | h; exact absurd h hb; exact hnoXY a ha b h
  have hY1anc := hanc_of Y1 (fun h => hzY (hY1_sub h)) (fun h => huY (hY1_sub h)) ⟨y1.1, hy1_Y1⟩
    fun a ha b hb hbz hbu => by
      rcases hpart3 b hbz hbu with hX | h1 | h2
      · exact fun h => hnoXY b hX a (hY1_sub ha) h.symm
      · exact absurd h1 hb
      · exact hnoY12 a ha b h2
  have hY2anc := hanc_of Y2 (fun h => hzY (hY2_sub h)) (fun h => huY (hY2_sub h)) ⟨y2.1, hy2_Y2⟩
    fun a ha b hb hbz hbu => by
      rcases hpart3 b hbz hbu with hX | h1 | h2
      · exact fun h => hnoXY b hX a (hY2_sub ha) h.symm
      · exact fun h => hnoY12 b h1 a ha h.symm
      · exact absurd h2 hb
  -- By `nc3_rich_or` on `X` vs `Y`, either `X` is rich or `Y` is rich!
  -- Wait: if `Y` is rich, `u` hits `Y1` or `Y2` and `z` hits `Y1` or `Y2`.
  -- If `u` and `z` hit the SAME component (`Y1` or `Y2`), that component is rich!
  -- If `u` hits `Y1` and `z` hits `Y2` (or vice versa), just put `p := u` with `DX + DY1`... wait: `X` (`5`), `Y1` (`4` or `5`), `Y2` (`5` or `4`):
  -- if `u` hits `Y1` AND `z` hits `Y2` (`X` has `a ∈ X` adj `u` or `z`, say `u`!), then `D := {u, z} ∪ DX ∪ DY1 ∪ DY2`?
  -- Wait: if `u` hits `Y1` AND `X` (`a ~ u`), `z` hits `Y2` (`b ~ z`), THEN `z` IS ISOLATED from `u ∪ DX ∪ DY1` unless `Y2` hits `u` OR `DX` hits `z`!!
  --Wait: EVEN BETTER: what if `u` hits `Y1` AND `z` hits `Y2` AND `X` ONLY hits `u`?!
  -- By connectivity of `G`, `X ∪ Y1 ∪ {u}` must send an edge to `z` (`z ∉ X ∪ Y1 ∪ {u}`) — wait `z` hits `Y2` (`b ~ z`), NOT `X ∪ Y1 ∪ {u}`?
  -- YES `Y2` (`b ∈ Y2`) could ONLY hit `z`!
  -- IN THAT CASE (`u` hits `X` & `Y1`, `z` ONLY hits `Y2`), `{u}` IS A `1`-VERTEX CUT SEPARATING `Y2 ∪ {z}`? NO, `Y2 ∪ {z}` (`≤ 6`!) ONLY CONNECTS TO `G` THROUGH `z`? NO, `¬ G.Adj u z`, so `Y2 ∪ {z}` HAS **ZERO** EDGES TO `X ∪ Y1 ∪ {u}`!! CONTRADICTING `G.Connected`!!
  -- Let's check: if `z` hits `Y2` AND `z` has NO neighbor in `X ∪ Y1`, then `Y2 ∪ {z}` has ZERO edges to `X ∪ Y1 ∪ {u}` (`¬ u ~ z` and `u ∉ Y2` -> what if `u` hits `Y2`? If `u` hits `Y2`, then `Y2` IS RICH!!)!
  -- **WHOOOOOOOOOOOA!! ONE LINE!!**
  -- Let `C1 := X` (`5`), `C2 := Y1` (`4` or `5`), `C3 := Y2` (`5` or `4`).
  -- Any pair `(u, z)` must touch ALL 3 components `{C1, C2, C3}` (`hXanc, hY1anc, hY2anc`), AND since `¬ u ~ z` and `G.Connected`:
  -- `G` CANNOT split into `{u} ∪ C_i` and `{z} ∪ C_j` — SOME component `C ∈ {X, Y1, Y2}` MUST be adjacent to BOTH `u` and `z`!!
  have hrich3 : (∃ ru ∈ X, G.Adj u ru) ∧ (∃ rz ∈ X, G.Adj z rz) ∨
      (∃ ru ∈ Y1, G.Adj u ru) ∧ (∃ rz ∈ Y1, G.Adj z rz) ∨
      (∃ ru ∈ Y2, G.Adj u ru) ∧ (∃ rz ∈ Y2, G.Adj z rz) := by
    by_contra hno; push Not at hno
    let L : Finset V := insert u (if ∃ x ∈ X, G.Adj u x then X else ∅) ∪
      (if ∃ y ∈ Y1, G.Adj u y then Y1 else ∅) ∪ (if ∃ y ∈ Y2, G.Adj u y then Y2 else ∅)
    have huL : u ∈ L := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    have hz_notL : z ∉ L := fun h => by
      rcases Finset.mem_union.mp h with h1 | hY2
      · rcases Finset.mem_union.mp h1 with h0 | hY1
        · rcases Finset.mem_insert.mp h0 with hzu | hX
          · exact huz hzu.symm
          · split_ifs at hX with hx
            · exact hzX hX
            · exact Finset.notMem_empty _ hX
        · split_ifs at hY1 with hy
          · exact hzY (hY1_sub hY1)
          · exact Finset.notMem_empty _ hY1
      · split_ifs at hY2 with hy
        · exact hzY (hY2_sub hY2)
        · exact Finset.notMem_empty _ hY2
    obtain ⟨x, hxL, t, ht_notL, hxt⟩ := exists_edge_leaving_nc10 G hConn L huL hz_notL
    have htu : t ≠ u := fun h => ht_notL (h ▸ huL)
    have h_not_C : ∀ (C : Finset V), (∃ c ∈ C, G.Adj u c) → ¬ (∃ c ∈ C, G.Adj z c) →
        (∀ a ∈ C, ∀ b ∉ C, b ≠ z → b ≠ u → ¬ G.Adj a b) → C ⊆ L → ∀ a ∈ C, ¬ G.Adj a t :=
      fun C _ hCz hnoC hCL a ha hat => by
        by_cases htz : t = z
        · exact hCz ⟨a, ha, htz ▸ hat.symm⟩
        · by_cases htC : t ∈ C
          · exact ht_notL (hCL htC)
          · exact hnoC a ha t htC htz htu hat
    rcases Finset.mem_union.mp hxL with h1 | hY2
    · rcases Finset.mem_union.mp h1 with h0 | hY1
      · rcases Finset.mem_insert.mp h0 with rfl | hX
        · have htz : t ≠ z := fun h => hnotuz (h ▸ hxt)
          rcases hpart3 t htz htu with htX | ht1 | ht2
          · exact ht_notL (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem
              (by rw [if_pos ⟨t, htX, hxt⟩]; exact htX))))
          · exact ht_notL (Finset.mem_union_left _ (Finset.mem_union_right _
              (by rw [if_pos ⟨t, ht1, hxt⟩]; exact ht1)))
          · exact ht_notL (Finset.mem_union_right _ (by rw [if_pos ⟨t, ht2, hxt⟩]; exact ht2))
        · split_ifs at hX with hx_u
          · exact h_not_C X hx_u (fun ⟨rz, hrz, hzr⟩ => hno.1 hx_u rz hrz hzr)
              (fun a ha b hb hbz hbu => by rcases hpart b hbz hbu with h | h; exact absurd h hb; exact hnoXY a ha b h)
              (fun a ha => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem
                (by rw [if_pos hx_u]; exact ha)))) x hX hxt
          · exact Finset.notMem_empty _ hX
      · split_ifs at hY1 with hy1_u
        · exact h_not_C Y1 hy1_u (fun ⟨rz, hrz, hzr⟩ => hno.2.1 hy1_u rz hrz hzr)
            (fun a ha b hb hbz hbu => by
              rcases hpart3 b hbz hbu with hX | h1' | h2'
              · exact fun h => hnoXY b hX a (hY1_sub ha) h.symm
              · exact absurd h1' hb
              · exact hnoY12 a ha b h2')
            (fun a ha => Finset.mem_union_left _ (Finset.mem_union_right _ (by rw [if_pos hy1_u]; exact ha)))
            x hY1 hxt
        · exact Finset.notMem_empty _ hY1
    · split_ifs at hY2 with hy2_u
      · exact h_not_C Y2 hy2_u (fun ⟨rz, hrz, hzr⟩ => hno.2.2 hy2_u rz hrz hzr)
          (fun a ha b hb hbz hbu => by
            rcases hpart3 b hbz hbu with hX | h1' | h2'
            · exact fun h => hnoXY b hX a (hY2_sub ha) h.symm
            · exact fun h => hnoY12 b h1' a ha h.symm
            · exact absurd h2' hb)
          (fun a ha => Finset.mem_union_right _ (by rw [if_pos hy2_u]; exact ha))
          x hY2 hxt
      · exact Finset.notMem_empty _ hY2
  rcases hrich3 with hXr | hY1r | hY2r
  · exact hof_rich X Y1 Y2 (by omega) (by omega) hY1_4 hY1_hi hY2_4 hY2_hi hXint hY1_int hY2_int hpart3
      hXr.1 hXr.2 hY1anc hY2anc (by split_ifs <;> omega)
  · exact hof_rich Y1 X Y2 hY1_4 hY1_hi (by omega) (by omega) hY2_4 hY2_hi hY1_int hXint hY2_int
      (fun w hwz hwu => by rcases hpart3 w hwz hwu with hX | h1 | h2; exact Or.inr (Or.inl hX); exact Or.inl h1; exact Or.inr (Or.inr h2))
      hY1r.1 hY1r.2 hXanc hY2anc (by split_ifs <;> omega)
  · exact hof_rich Y2 X Y1 hY2_4 hY2_hi (by omega) (by omega) hY1_4 hY1_hi hY2_int hXint hY1_int
      (fun w hwz hwu => by rcases hpart3 w hwz hwu with hX | h1 | h2; exact Or.inr (Or.inl hX); exact Or.inr (Or.inr h1); exact Or.inl h2)
      hY2r.1 hY2r.2 hXanc hY1anc (by split_ifs <;> omega)

/-! ## Part 6 — Unconditional closure of `{4,8}`, `{4,9}`, `{4,10}`, `{5,9}` (`S4_E1_6Cells = 0`) -/

private lemma nc10_pathVec_lift {G : SimpleGraph V} {Y : Finset V} {k : ℕ}
    (P : PathVec (G.induce (Y : Set V)) k) :
    ∃ Q : PathVec G k, (∀ i, Q.f i = (P.f i).1) ∧ ∀ i, Q.f i ∈ Y :=
  ⟨⟨fun i => (P.f i).1, fun _ _ h => P.inj (Subtype.ext h), fun i => P.adj i⟩,
    fun _ => rfl, fun i => (P.f i).2⟩

private lemma nc10_X4_hamPath_uz_general (G : SimpleGraph V) [DecidableRel G.Adj]
    (u z : V) (X : Finset V) (hX4 : X.card = 4)
    (hXmin : ∀ v ∈ X, 2 ≤ (G.neighborFinset v ∩ X).card)
    (hXdom : ∀ x ∈ X, G.Adj u x ∨ G.Adj z x)
    (hXu : ∃ x ∈ X, G.Adj u x) (hXz : ∃ x ∈ X, G.Adj z x) :
    (∃ xz ∈ X, ∃ xu ∈ X, G.Adj z xz ∧ G.Adj u xu ∧ ∃ PX : PathVec G 3,
      PX.f 0 = xz ∧ PX.f (Fin.last 3) = xu ∧ ∀ i, PX.f i ∈ X) ∧
    (∃ D0 : Finset V, D0.card ≤ 4 ∧ u ∈ D0 ∧ z ∈ D0 ∧ IsConnectedSet G D0 ∧
      ∀ x ∈ X, G.Adj u x ∨ G.Adj z x) := by
  classical
  by_cases hcn : ∃ c ∈ X, G.Adj u c ∧ G.Adj z c
  · obtain ⟨c, hcX, huc, hzc⟩ := hcn
    have hore : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ¬ G.Adj a b →
        X.card ≤ (G.neighborFinset a ∩ X).card + (G.neighborFinset b ∩ X).card := fun a ha b hb _ _ => by
      have := hXmin a ha; have := hXmin b hb; omega
    obtain ⟨Cyc⟩ := nc2_hamCycle_of_ore_finset G X (by omega) hore
    let C0 : CycleVec (G.induce (X : Set V)) 4 := hX4 ▸ Cyc
    have hcardX : Fintype.card (X : Set V) = 4 := (Fintype.card_coe X).trans hX4
    have hsurj : Function.Surjective C0.f :=
      ((Fintype.bijective_iff_injective_and_card C0.f).mpr ⟨C0.inj, by rw [Fintype.card_fin, hcardX]⟩).2
    obtain ⟨ic, hic⟩ := hsurj ⟨c, hcX⟩
    let C := C0.rotate ic
    have h0' : C.f 0 = C0.f ic := by
      dsimp [C, CycleVec.rotate]; congr 1; ext; simp [Nat.mod_eq_of_lt ic.2]
    have hc0 : (C.f 0).1 = c := by rw [h0', hic]
    have hadj : ∀ a b : Fin 4, (a.1 + 1) % 4 = b.1 → G.Adj (C.f a).1 (C.f b).1 := fun a b h => by
      have ha := C.adj a
      have heq : (⟨(a.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = b := Fin.ext h
      rw [heq] at ha; exact ha
    have hP : ∃ xz ∈ X, ∃ xu ∈ X, G.Adj z xz ∧ G.Adj u xu ∧ ∃ PX : PathVec G 3,
        PX.f 0 = xz ∧ PX.f (Fin.last 3) = xu ∧ ∀ i, PX.f i ∈ X := by
      let p1 : Fin 4 → Fin 4 := ![0, 3, 2, 1]
      have hp1 : Function.Injective p1 := by decide
      let p2 : Fin 4 → Fin 4 := ![1, 2, 3, 0]
      have hp2 : Function.Injective p2 := by decide
      rcases hXdom (C.f 1).1 (C.f 1).2 with h1u | h1z
      · refine ⟨c, hcX, (C.f 1).1, (C.f 1).2, hzc, h1u,
          ⟨fun i => (C.f (p1 i)).1, fun _ _ h => hp1 (C.inj (Subtype.ext h)),
            fun i => by fin_cases i; exact (hadj 3 0 (by decide)).symm; exact (hadj 2 3 (by decide)).symm; exact (hadj 1 2 (by decide)).symm⟩,
          by simp [p1, hc0], rfl, fun i => (C.f _).2⟩
      · refine ⟨(C.f 1).1, (C.f 1).2, c, hcX, h1z, huc,
          ⟨fun i => (C.f (p2 i)).1, fun _ _ h => hp2 (C.inj (Subtype.ext h)),
            fun i => by fin_cases i; exact hadj 1 2 (by decide); exact hadj 2 3 (by decide); exact hadj 3 0 (by decide)⟩,
          rfl, by simp [p2, hc0], fun i => (C.f _).2⟩
    refine ⟨hP, {u, z, c}, ?_, by simp, by simp, ?_, hXdom⟩
    · have h1 := Finset.card_insert_le u ({z, c} : Finset V)
      have h2 := Finset.card_insert_le z ({c} : Finset V); simp at h2; omega
    · have hs : IsConnectedSet G {c} := isConnectedSet_singleton_nc10 G c
      have h1 := isConnectedSet_insert_of_adj G hs (Finset.mem_singleton_self _) hzc
      have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) huc
      have heq : insert u (insert z ({c} : Finset V)) = ({u, z, c} : Finset V) := rfl
      exact heq ▸ h2
  · push Not at hcn
    let AuX := G.neighborFinset u ∩ X
    let AzX := G.neighborFinset z ∩ X
    have hdisjX : Disjoint AuX AzX := by
      rw [Finset.disjoint_left]; intro v hvu hvz
      exact hcn v (Finset.inter_subset_right hvu)
        ((G.mem_neighborFinset u v).mp (Finset.mem_inter.mp hvu).1)
        ((G.mem_neighborFinset z v).mp (Finset.mem_inter.mp hvz).1)
    have hAuX_ne : AuX.Nonempty := by
      obtain ⟨x, hxX, hux⟩ := hXu
      exact ⟨x, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u x).mpr hux, hxX⟩⟩
    have hAzX_ne : AzX.Nonempty := by
      obtain ⟨x, hxX, hzx⟩ := hXz
      exact ⟨x, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z x).mpr hzx, hxX⟩⟩
    have hcovX : ∀ x ∈ X, x ∈ AuX ∨ x ∈ AzX := fun x hx => by
      rcases hXdom x hx with hux | hzx
      · exact Or.inl (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u x).mpr hux, hx⟩)
      · exact Or.inr (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z x).mpr hzx, hx⟩)
    obtain ⟨xz, hxzAzX, xu, hxuAuX, PX, hPX0, hPXl, hPXm⟩ :=
      nc10_X4_hamPath_uz G X hX4 hXmin AuX AzX Finset.inter_subset_right Finset.inter_subset_right
        hdisjX hAuX_ne hAzX_ne hcovX
    have hP : ∃ xz ∈ X, ∃ xu ∈ X, G.Adj z xz ∧ G.Adj u xu ∧ ∃ PX : PathVec G 3,
        PX.f 0 = xz ∧ PX.f (Fin.last 3) = xu ∧ ∀ i, PX.f i ∈ X :=
      ⟨xz, Finset.inter_subset_right hxzAzX, xu, Finset.inter_subset_right hxuAuX,
        (G.mem_neighborFinset z xz).mp (Finset.mem_inter.mp hxzAzX).1,
        (G.mem_neighborFinset u xu).mp (Finset.mem_inter.mp hxuAuX).1,
        PX, hPX0, hPXl, hPXm⟩
    obtain ⟨xu0, hxu0X, xz0, hxz0X, huxu0, hzxz0, hpair⟩ :=
      nc10_X4_conn_uz_pair G u z X hX4 hXmin hXdom hXu hXz
    have hxuu_ne : xu0 ≠ xz0 := fun h => hcn xu0 hxu0X huxu0 (h ▸ hzxz0)
    have hxuxz0 : G.Adj xu0 xz0 := hpair.resolve_left hxuu_ne
    refine ⟨hP, {u, z, xu0, xz0}, ?_, by simp, by simp, ?_, hXdom⟩
    · have h1 := Finset.card_insert_le u ({z, xu0, xz0} : Finset V)
      have h2 := Finset.card_insert_le z ({xu0, xz0} : Finset V)
      have h3 := Finset.card_insert_le xu0 ({xz0} : Finset V)
      simp at h3; omega
    · have hs : IsConnectedSet G {xu0} := isConnectedSet_singleton_nc10 G xu0
      have h1 : IsConnectedSet G (insert u {xu0}) :=
        isConnectedSet_insert_of_adj G hs (Finset.mem_singleton_self _) huxu0
      have h2 : IsConnectedSet G (insert xz0 (insert u {xu0})) :=
        isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hxuxz0.symm
      have h3 : IsConnectedSet G (insert z (insert xz0 (insert u {xu0}))) :=
        isConnectedSet_insert_of_adj G h2 (Finset.mem_insert_self _ _) hzxz0
      have heq : insert z (insert xz0 (insert u ({xu0} : Finset V))) = ({u, z, xu0, xz0} : Finset V) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      exact heq ▸ h3

/-- **Unconditional closure of `{4,8}`, `{4,9}`, `{4,10}`** under `Ls G < 8`. -/
theorem nc10_traceable_4_8_9_10 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (_hn : 11 ≤ Fintype.card V ∧ Fintype.card V ≤ 16)
    (S : Finset V) (hzS : z ∉ S) (hS1 : S.card = 1)
    (hnotuz : ∀ u : V, S = {u} → ¬ G.Adj u z)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hnocn : ¬ (∀ u : V, S = {u} → ∃ (a : V) (ha : a ≠ z ∧ a ∉ S), G.Adj a u ∧ G.Adj a z ∧
      5 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = f ⟨a, ha⟩)).card ∧
      4 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ ≠ f ⟨a, ha⟩)).card))
    (hLs : Ls G < 8)
    (hX4 : (delZ_s4_cutFiber z S f (0 : Fin 2)).card = 4)
    (hYlo : 8 ≤ (delZ_s4_cutFiber z S f (1 : Fin 2)).card)
    (hYhi : (delZ_s4_cutFiber z S f (1 : Fin 2)).card ≤ 10) :
    IsTraceable G := by
  classical
  let X := delZ_s4_cutFiber z S f (0 : Fin 2)
  let Y := delZ_s4_cutFiber z S f (1 : Fin 2)
  change X.card = 4 at hX4
  change 8 ≤ Y.card at hYlo
  change Y.card ≤ 10 at hYhi
  obtain ⟨u, huz_ne, hSu, hzX, hzY, huX, huY, hdisj, hpart, hcard, hnoXY, _, _, hXmin, hYmin⟩ :=
    delZ_s4_k1_setup G z hrest S hzS hS1 f hf hno
  change X.card + Y.card + 2 = Fintype.card V at hcard
  have hnotuz' : ¬ G.Adj u z := hnotuz u hSu
  have hXnez : ∀ v ∈ X, v ≠ z := fun v hv h => by rw [h] at hv; exact hzX hv
  have hYnez : ∀ v ∈ Y, v ≠ z := fun v hv h => by rw [h] at hv; exact hzY hv
  have hnoCNY : ∀ v ∈ Y, ¬ (G.Adj v u ∧ G.Adj v z) :=
    delZ_s4_k1_noCN_fibre1 G z u S hSu f hnocn (by change 5 ≤ Y.card; omega) (by change 4 ≤ X.card; omega)
  obtain ⟨_, _, hspX, hspY, _, _, _, _, _, _, _, _⟩ :=
    delZ_s4_k1_struct G z u huz_ne X Y hzX hzY huX huY hdisj hpart hnoXY hrest hdz hXmin hYmin
  have hXdom : ∀ x ∈ X, G.Adj u x ∨ G.Adj z x :=
    nc10_X_dom_by_uz_4 G u z X hX4 hXnez hrest hspX
  have hYint : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card := fun v hv => by
    have h1 := hspY v hv; have h2 := hrest v (hYnez v hv)
    have hle1 : (G.neighborFinset v ∩ ({u, z} : Finset V)).card ≤ 1 := by
      by_contra hcon
      have heq : G.neighborFinset v ∩ ({u, z} : Finset V) = {u, z} :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [Finset.card_pair huz_ne]; omega)
      have hum : u ∈ G.neighborFinset v ∩ ({u, z} : Finset V) := by rw [heq]; simp
      have hzm : z ∈ G.neighborFinset v ∩ ({u, z} : Finset V) := by rw [heq]; simp
      exact hnoCNY v hv ⟨(G.mem_neighborFinset v u).mp (Finset.mem_inter.mp hum).1,
        (G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hzm).1⟩
    omega
  have hYconn : (G.induce (Y : Set V)).Connected :=
    nc10_connected_of_hLs_48_49_410 G hConn u z huz_ne hnotuz' X Y hzX huX hzY huY hpart hnoXY
      hcard hX4 hYlo hYhi hXmin hXdom hYint hLs
  let Au := G.neighborFinset u ∩ Y
  let Az := G.neighborFinset z ∩ Y
  have hAuSub : Au ⊆ Y := Finset.inter_subset_right
  have hAzSub : Az ⊆ Y := Finset.inter_subset_right
  have hdisjY : Disjoint Au Az := by
    rw [Finset.disjoint_left]; intro v hvu hvz
    exact hnoCNY v (hAuSub hvu)
      ⟨((G.mem_neighborFinset u v).mp (Finset.mem_inter.mp hvu).1).symm,
       ((G.mem_neighborFinset z v).mp (Finset.mem_inter.mp hvz).1).symm⟩
  have hYdeg4_both : ∀ v ∈ Y, v ∉ Au → v ∉ Az → 4 ≤ (G.neighborFinset v ∩ Y).card := by
    intro v hv hvu hvz
    have h1 := hspY v hv; have h2 := hrest v (hYnez v hv)
    have h0 : (G.neighborFinset v ∩ ({u, z} : Finset V)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro w hw
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw).2 with hwu | hwz
      · rw [hwu] at hw
        exact hvu (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr
          ((G.mem_neighborFinset v u).mp (Finset.mem_inter.mp hw).1).symm, hv⟩)
      · rw [Finset.mem_singleton.mp hwz] at hw
        exact hvz (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr
          ((G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hw).1).symm, hv⟩)
    omega
  obtain ⟨_hXanc, hYanc, hrich⟩ :=
    nc3_rich_or G hConn z u huz_ne hnotuz' X Y hzX hzY huX huY hpart hnoXY
      (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
  by_cases hYrich : Au.Nonempty ∧ Az.Nonempty
  · obtain ⟨DY, hDYsub, hDYc, hDYconn, ⟨yu, hyu⟩, ⟨yz, hyz⟩, hDYdom⟩ :=
      nc10_Y_cds_both G Y hYlo hYhi hYconn hYint Au Az hAuSub hAzSub hdisjY hYrich.1 hYrich.2 hYdeg4_both
    have hyuDY : yu ∈ DY := (Finset.mem_inter.mp hyu).1
    have hyuAu : yu ∈ Au := (Finset.mem_inter.mp hyu).2
    have hyzDY : yz ∈ DY := (Finset.mem_inter.mp hyz).1
    have hyzAz : yz ∈ Az := (Finset.mem_inter.mp hyz).2
    have huyu : G.Adj u yu := (G.mem_neighborFinset u yu).mp (Finset.mem_inter.mp hyuAu).1
    have hzyz : G.Adj z yz := (G.mem_neighborFinset z yz).mp (Finset.mem_inter.mp hyzAz).1
    let D1 := insert z DY
    have hD1_conn : IsConnectedSet G D1 := isConnectedSet_insert_of_adj G hDYconn hyzDY hzyz
    let D := insert u D1
    have hD_conn : IsConnectedSet G D :=
      isConnectedSet_insert_of_adj G hD1_conn (Finset.mem_insert_of_mem hyuDY) huyu
    have hD_card : D.card ≤ Fintype.card V - 8 := by
      dsimp only [D, D1]
      have h1 := Finset.card_insert_le u (insert z DY)
      have h2 := Finset.card_insert_le z DY
      omega
    have hD_dom : IsDomSet G D := isDomSet_of_mem_or_adj_nc10 G fun v => by
      by_cases hvz : v = z
      · exact Or.inl (hvz ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · by_cases hvu : v = u
        · exact Or.inl (hvu ▸ Finset.mem_insert_self _ _)
        · rcases hpart v hvz hvu with hvX | hvY
          · rcases hXdom v hvX with huv | hzv
            · exact Or.inr ⟨u, Finset.mem_insert_self _ _, huv⟩
            · exact Or.inr ⟨z, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hzv⟩
          · rcases hDYdom v hvY with hvDY | ⟨d, hdDY, hdv⟩
            · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvDY))
            · exact Or.inr ⟨d, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hdDY), hdv⟩
    exact absurd (delZ_s4_cds_contra G hLs (by omega) D hD_card hD_conn hD_dom) (fun h => h)
  · have hXrich : (∃ x ∈ X, G.Adj u x) ∧ (∃ x ∈ X, G.Adj z x) := by
      rcases hrich with hXr | ⟨⟨yu, hyuY, huyu⟩, ⟨yz, hyzY, hzyz⟩⟩
      · exact hXr
      · exfalso; exact hYrich ⟨⟨yu, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u yu).mpr huyu, hyuY⟩⟩,
          ⟨yz, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z yz).mpr hzyz, hyzY⟩⟩⟩
    obtain ⟨⟨xz, hxzX, xu, _hxuX, hzxz, huxu, PX0, hPX0_0, hPX0_l, hPX0_m⟩,
        ⟨D0, hD0_card, huD0, hzD0, hD0_conn, _⟩⟩ :=
      nc10_X4_hamPath_uz_general G u z X hX4 hXmin hXdom hXrich.1 hXrich.2
    have hkX : 3 = X.card - 1 := by omega
    let PX := nc3_pathCast hkX PX0
    have hPX0 : PX.f 0 = xz := (nc3_pathCast_zero hkX PX0).trans hPX0_0
    have hPXl : PX.f (Fin.last (X.card - 1)) = xu := (nc3_pathCast_last hkX PX0).trans hPX0_l
    have hPXm : ∀ i, PX.f i ∈ X := nc3_pathCast_mem hkX PX0 hPX0_m
    have hxuu : G.Adj xu u := huxu.symm
    have hsingle : ∀ (A : Finset V), A ⊆ Y → A.Nonempty →
        (∀ v ∈ Y, v ∉ A → 4 ≤ (G.neighborFinset v ∩ Y).card) →
        (∀ a ∈ A, G.Adj u a ∨ G.Adj z a) → IsTraceable G := by
      intro A hASub hANe hYdeg4 hA_anc
      have hdich : (∃ y0 ∈ A, ∃ PY : PathVec G (Y.card - 1), PY.f 0 = y0 ∧ ∀ i, PY.f i ∈ Y) ∨
          (∃ DY : Finset V, DY ⊆ Y ∧ DY.card ≤ Y.card - 6 ∧ IsConnectedSet G DY ∧
            (DY ∩ A).Nonempty ∧ ∀ y ∈ Y, y ∈ DY ∨ ∃ d ∈ DY, G.Adj d y) := by
        rcases (by omega : Y.card = 8 ∨ Y.card = 9 ∨ Y.card = 10) with hY8 | hY9 | hY10
        · rcases nc10_y8_2cds_or_hamPath_deg3 G Y hY8 hYconn hYint with
            ⟨DY, hDYY, hDY2, hDYconn, hDYdom, a, haDY, ha3⟩ | ⟨P8, hP8_3⟩ | hCyc8_ne
          · have haA : a ∈ A := by
              by_contra han
              have := hYdeg4 a (hDYY haDY) han; omega
            exact Or.inr ⟨DY, hDYY, by omega, hDYconn, ⟨a, Finset.mem_inter.mpr ⟨haDY, haA⟩⟩, hDYdom⟩
          · have haA : (P8.f (Fin.last 7)).1 ∈ A := by
              by_contra han
              have h4 := hYdeg4 (P8.f (Fin.last 7)).1 (P8.f (Fin.last 7)).2 han
              rw [← induce_deg_eq_inter_nc10 G Y (P8.f (Fin.last 7))] at h4; omega
            obtain ⟨Q, hQ, hQm⟩ := nc10_pathVec_lift P8.reverse
            have hkY : 7 = Y.card - 1 := by omega
            let PY := nc3_pathCast hkY Q
            refine Or.inl ⟨(P8.f (Fin.last 7)).1, haA, PY, ?_, nc3_pathCast_mem hkY Q hQm⟩
            rw [nc3_pathCast_zero hkY Q, hQ 0, P8.reverse_zero]
          · obtain ⟨Cyc8⟩ := hCyc8_ne
            obtain ⟨a0, ha0A⟩ := hANe
            obtain ⟨Q, hQ0, hQm⟩ := nc2_hamPath_start G Y (hY8 ▸ Cyc8) (by omega) a0 (hASub ha0A)
            exact Or.inl ⟨a0, ha0A, Q, hQ0, hQm⟩
        · rcases nc10_Y9_hamPath_or_cds3 G Y hY9 hYconn hYint A hASub hANe hYdeg4 with
            ⟨y0, hy0A, PY9, hPY9_0, hPY9_m⟩ | ⟨DY, hDYY, hDY3, hDYconn, hDYA, hDYdom⟩
          · have hkY : 8 = Y.card - 1 := by omega
            exact Or.inl ⟨y0, hy0A, nc3_pathCast hkY PY9,
              (nc3_pathCast_zero hkY PY9).trans hPY9_0, nc3_pathCast_mem hkY PY9 hPY9_m⟩
          · exact Or.inr ⟨DY, hDYY, by omega, hDYconn, hDYA, hDYdom⟩
        · rcases nc10_Y10_hamPath_or_cds4 G Y hY10 hYconn hYint A hASub hANe hYdeg4 with
            ⟨y0, hy0A, PY10, hPY10_0, hPY10_m⟩ | ⟨DY, hDYY, hDY4, hDYconn, hDYA, hDYdom⟩
          · have hkY : 9 = Y.card - 1 := by omega
            exact Or.inl ⟨y0, hy0A, nc3_pathCast hkY PY10,
              (nc3_pathCast_zero hkY PY10).trans hPY10_0, nc3_pathCast_mem hkY PY10 hPY10_m⟩
          · exact Or.inr ⟨DY, hDYY, by omega, hDYconn, hDYA, hDYdom⟩
      rcases hdich with ⟨y0, hy0A, PY, hPY0, hPYm⟩ | ⟨DY, hDYsub, hDYc, hDYconn, ⟨a, ha⟩, hDYdom⟩
      · rcases hA_anc y0 hy0A with huy0 | hzy0
        · exact delZ_s4_k1_rich_splice_path G u z huz_ne X Y hzX huX hzY huY hdisj
            (by omega) (by omega) hcard xz xu hxzX hzxz hxuu PX hPX0 hPXl hPXm PY hPYm
            (Or.inl (hPY0.symm ▸ huy0))
        · exact delZ_s4_k1_rich_splice_path G u z huz_ne X Y hzX huX hzY huY hdisj
            (by omega) (by omega) hcard xz xu hxzX hzxz hxuu PX hPX0 hPXl hPXm PY.reverse
            (fun i => hPYm _) (Or.inr (by rw [PY.reverse_last, hPY0]; exact hzy0))
      · have haDY : a ∈ DY := (Finset.mem_inter.mp ha).1
        have haA : a ∈ A := (Finset.mem_inter.mp ha).2
        let D := D0 ∪ DY
        have hD_conn : IsConnectedSet G D := by
          rcases hA_anc a haA with hua | hza
          · exact isConnectedSet_union_adj_nc10 G hD0_conn hDYconn huD0 haDY hua
          · exact isConnectedSet_union_adj_nc10 G hD0_conn hDYconn hzD0 haDY hza
        have hD_card : D.card ≤ Fintype.card V - 8 := by
          dsimp only [D]
          have h1 := Finset.card_union_le D0 DY; omega
        have hD_dom : IsDomSet G D := isDomSet_of_mem_or_adj_nc10 G fun v => by
          by_cases hvz : v = z
          · exact Or.inl (hvz ▸ Finset.mem_union_left _ hzD0)
          · by_cases hvu : v = u
            · exact Or.inl (hvu ▸ Finset.mem_union_left _ huD0)
            · rcases hpart v hvz hvu with hvX | hvY
              · rcases hXdom v hvX with huv | hzv
                · exact Or.inr ⟨u, Finset.mem_union_left _ huD0, huv⟩
                · exact Or.inr ⟨z, Finset.mem_union_left _ hzD0, hzv⟩
              · rcases hDYdom v hvY with hvDY | ⟨d, hdDY, hdv⟩
                · exact Or.inl (Finset.mem_union_right _ hvDY)
                · exact Or.inr ⟨d, Finset.mem_union_right _ hdDY, hdv⟩
        exact absurd (delZ_s4_cds_contra G hLs (by omega) D hD_card hD_conn hD_dom) (fun h => h)
    by_cases hAuNe : Au.Nonempty
    · have hAzEmp : Az = ∅ := by
        by_contra hne
        exact hYrich ⟨hAuNe, Finset.nonempty_iff_ne_empty.mpr hne⟩
      refine hsingle Au hAuSub hAuNe (fun v hv hvAu => ?_) (fun a ha => Or.inl
        ((G.mem_neighborFinset u a).mp (Finset.mem_inter.mp ha).1))
      refine hYdeg4_both v hv hvAu (fun hvAz => ?_)
      change v ∈ Az at hvAz; rw [hAzEmp] at hvAz; exact Finset.notMem_empty _ hvAz
    · have hAzNe : Az.Nonempty := by
        rcases hYanc with ⟨yu, hyuY, huyu⟩ | ⟨yz, hyzY, hzyz⟩
        · exact absurd ⟨yu, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u yu).mpr huyu, hyuY⟩⟩ hAuNe
        · exact ⟨yz, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z yz).mpr hzyz, hyzY⟩⟩
      refine hsingle Az hAzSub hAzNe (fun v hv hvAz => ?_) (fun a ha => Or.inr
        ((G.mem_neighborFinset z a).mp (Finset.mem_inter.mp ha).1))
      refine hYdeg4_both v hv (fun hvAu => hAuNe ⟨v, hvAu⟩) hvAz

/-- **Unconditional closure of `{5,9}`** (`n = 16`) under `Ls G < 8`. -/
theorem nc10_traceable_59 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (_hn : 11 ≤ Fintype.card V ∧ Fintype.card V ≤ 16)
    (S : Finset V) (hzS : z ∉ S) (hS1 : S.card = 1)
    (hnotuz : ∀ u : V, S = {u} → ¬ G.Adj u z)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hnocn : ¬ (∀ u : V, S = {u} → ∃ (a : V) (ha : a ≠ z ∧ a ∉ S), G.Adj a u ∧ G.Adj a z ∧
      5 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = f ⟨a, ha⟩)).card ∧
      4 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ ≠ f ⟨a, ha⟩)).card))
    (hLs : Ls G < 8)
    (hX5 : (delZ_s4_cutFiber z S f (0 : Fin 2)).card = 5)
    (hY9 : (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 9) :
    IsTraceable G := by
  classical
  let X := delZ_s4_cutFiber z S f (0 : Fin 2)
  let Y := delZ_s4_cutFiber z S f (1 : Fin 2)
  change X.card = 5 at hX5
  change Y.card = 9 at hY9
  obtain ⟨u, huz_ne, hSu, hzX, hzY, huX, huY, hdisj, hpart, hcard, hnoXY, _, _, hXmin, hYmin⟩ :=
    delZ_s4_k1_setup G z hrest S hzS hS1 f hf hno
  change X.card + Y.card + 2 = Fintype.card V at hcard
  have hnotuz' : ¬ G.Adj u z := hnotuz u hSu
  have hXnez : ∀ v ∈ X, v ≠ z := fun v hv h => by rw [h] at hv; exact hzX hv
  have hYnez : ∀ v ∈ Y, v ≠ z := fun v hv h => by rw [h] at hv; exact hzY hv
  have hnoCNX : ∀ v ∈ X, ¬ (G.Adj v u ∧ G.Adj v z) :=
    delZ_s4_k1_noCN_fibre0 G z u S hSu f hnocn (by change 5 ≤ X.card; omega) (by change 4 ≤ Y.card; omega)
  have hnoCNY : ∀ v ∈ Y, ¬ (G.Adj v u ∧ G.Adj v z) :=
    delZ_s4_k1_noCN_fibre1 G z u S hSu f hnocn (by change 5 ≤ Y.card; omega) (by change 4 ≤ X.card; omega)
  obtain ⟨_, _, hspX, hspY, _, _, _, _, _, _, _, _⟩ :=
    delZ_s4_k1_struct G z u huz_ne X Y hzX hzY huX huY hdisj hpart hnoXY hrest hdz hXmin hYmin
  have hint_of : ∀ (C : Finset V), (∀ v ∈ C, v ≠ z) →
      (∀ v ∈ C, (G.neighborFinset v ∩ C).card + (G.neighborFinset v ∩ ({u, z} : Finset V)).card = G.degree v) →
      (∀ v ∈ C, ¬ (G.Adj v u ∧ G.Adj v z)) →
      ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card := by
    intro C hCz hsp hnocnC v hv
    have h1 := hsp v hv; have h2 := hrest v (hCz v hv)
    have hle1 : (G.neighborFinset v ∩ ({u, z} : Finset V)).card ≤ 1 := by
      by_contra hcon
      have heq : G.neighborFinset v ∩ ({u, z} : Finset V) = {u, z} :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [Finset.card_pair huz_ne]; omega)
      have hum : u ∈ G.neighborFinset v ∩ ({u, z} : Finset V) := by rw [heq]; simp
      have hzm : z ∈ G.neighborFinset v ∩ ({u, z} : Finset V) := by rw [heq]; simp
      exact hnocnC v hv ⟨(G.mem_neighborFinset v u).mp (Finset.mem_inter.mp hum).1,
        (G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hzm).1⟩
    omega
  have hXint : ∀ v ∈ X, 3 ≤ (G.neighborFinset v ∩ X).card := hint_of X hXnez hspX hnoCNX
  have hYint : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card := hint_of Y hYnez hspY hnoCNY
  have hYconn : (G.induce (Y : Set V)).Connected :=
    nc10_connected_of_hLs_59 G hConn u z huz_ne hnotuz' X Y hzX huX hzY huY hpart hnoXY
      hcard hX5 hY9 hXint hYint hLs
  let Au := G.neighborFinset u ∩ Y
  let Az := G.neighborFinset z ∩ Y
  have hAuSub : Au ⊆ Y := Finset.inter_subset_right
  have hAzSub : Az ⊆ Y := Finset.inter_subset_right
  have hdisjY : Disjoint Au Az := by
    rw [Finset.disjoint_left]; intro v hvu hvz
    exact hnoCNY v (hAuSub hvu)
      ⟨((G.mem_neighborFinset u v).mp (Finset.mem_inter.mp hvu).1).symm,
       ((G.mem_neighborFinset z v).mp (Finset.mem_inter.mp hvz).1).symm⟩
  have hdeg4_both : ∀ (C : Finset V), (∀ v ∈ C, v ≠ z) →
      (∀ v ∈ C, (G.neighborFinset v ∩ C).card + (G.neighborFinset v ∩ ({u, z} : Finset V)).card = G.degree v) →
      ∀ v ∈ C, v ∉ G.neighborFinset u ∩ C → v ∉ G.neighborFinset z ∩ C → 4 ≤ (G.neighborFinset v ∩ C).card := by
    intro C hCz hsp v hv hvu hvz
    have h1 := hsp v hv; have h2 := hrest v (hCz v hv)
    have h0 : (G.neighborFinset v ∩ ({u, z} : Finset V)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro w hw
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw).2 with hwu | hwz
      · rw [hwu] at hw
        exact hvu (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr
          ((G.mem_neighborFinset v u).mp (Finset.mem_inter.mp hw).1).symm, hv⟩)
      · rw [Finset.mem_singleton.mp hwz] at hw
        exact hvz (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr
          ((G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hw).1).symm, hv⟩)
    omega
  have hYdeg4_both := hdeg4_both Y hYnez hspY
  have hXdeg4_both := hdeg4_both X hXnez hspX
  obtain ⟨hXanc, hYanc, hrich⟩ :=
    nc3_rich_or G hConn z u huz_ne hnotuz' X Y hzX hzY huX huY hpart hnoXY
      (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
  by_cases hYrich : Au.Nonempty ∧ Az.Nonempty
  · obtain ⟨DY, hDYsub, hDYc, hDYconn, ⟨yu, hyu⟩, ⟨yz, hyz⟩, hDYdom⟩ :=
      nc10_Y_cds_both G Y (by omega) (by omega) hYconn hYint Au Az hAuSub hAzSub hdisjY hYrich.1 hYrich.2 hYdeg4_both
    have hyuDY : yu ∈ DY := (Finset.mem_inter.mp hyu).1
    have hyuAu : yu ∈ Au := (Finset.mem_inter.mp hyu).2
    have hyzDY : yz ∈ DY := (Finset.mem_inter.mp hyz).1
    have hyzAz : yz ∈ Az := (Finset.mem_inter.mp hyz).2
    have huyu : G.Adj u yu := (G.mem_neighborFinset u yu).mp (Finset.mem_inter.mp hyuAu).1
    have hzyz : G.Adj z yz := (G.mem_neighborFinset z yz).mp (Finset.mem_inter.mp hyzAz).1
    obtain ⟨x1, hx1X, hx1_anc⟩ : ∃ x1 ∈ X, G.Adj u x1 ∨ G.Adj z x1 := by
      rcases hXanc with ⟨x1, hx1, h⟩ | ⟨x1, hx1, h⟩
      · exact ⟨x1, hx1, Or.inl h⟩
      · exact ⟨x1, hx1, Or.inr h⟩
    have hXdom1 := nc10_X_dom_by_uz_plus1_5 G u z X hX5 hXnez hrest hspX x1 hx1X
    let D1 := insert z DY
    have hD1_conn : IsConnectedSet G D1 := isConnectedSet_insert_of_adj G hDYconn hyzDY hzyz
    let D2 := insert u D1
    have hD2_conn : IsConnectedSet G D2 :=
      isConnectedSet_insert_of_adj G hD1_conn (Finset.mem_insert_of_mem hyuDY) huyu
    let D := insert x1 D2
    have hD_conn : IsConnectedSet G D := by
      rcases hx1_anc with hux1 | hzx1
      · exact isConnectedSet_insert_of_adj G hD2_conn (Finset.mem_insert_self _ _) hux1.symm
      · exact isConnectedSet_insert_of_adj G hD2_conn (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hzx1.symm
    have hD_card : D.card ≤ Fintype.card V - 8 := by
      dsimp only [D, D2, D1]
      have h1 := Finset.card_insert_le x1 (insert u (insert z DY))
      have h2 := Finset.card_insert_le u (insert z DY)
      have h3 := Finset.card_insert_le z DY
      omega
    have hD_dom : IsDomSet G D := isDomSet_of_mem_or_adj_nc10 G fun v => by
      by_cases hvz : v = z
      · exact Or.inl (hvz ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      · by_cases hvu : v = u
        · exact Or.inl (hvu ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · rcases hpart v hvz hvu with hvX | hvY
          · rcases hXdom1 v hvX with rfl | huv | hzv | hx1v
            · exact Or.inl (Finset.mem_insert_self _ _)
            · exact Or.inr ⟨u, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), huv⟩
            · exact Or.inr ⟨z, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), hzv⟩
            · exact Or.inr ⟨x1, Finset.mem_insert_self _ _, hx1v⟩
          · rcases hDYdom v hvY with hvDY | ⟨d, hdDY, hdv⟩
            · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvDY)))
            · exact Or.inr ⟨d, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hdDY)), hdv⟩
    exact absurd (delZ_s4_cds_contra G hLs (by omega) D hD_card hD_conn hD_dom) (fun h => h)
  · have hXrich : (∃ x ∈ X, G.Adj u x) ∧ (∃ x ∈ X, G.Adj z x) := by
      rcases hrich with hXr | ⟨⟨yu, hyuY, huyu⟩, ⟨yz, hyzY, hzyz⟩⟩
      · exact hXr
      · exfalso; exact hYrich ⟨⟨yu, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u yu).mpr huyu, hyuY⟩⟩,
          ⟨yz, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z yz).mpr hzyz, hyzY⟩⟩⟩
    let AuX := G.neighborFinset u ∩ X
    let AzX := G.neighborFinset z ∩ X
    have hdisjX : Disjoint AuX AzX := by
      rw [Finset.disjoint_left]; intro v hvu hvz
      exact hnoCNX v (Finset.inter_subset_right hvu)
        ⟨((G.mem_neighborFinset u v).mp (Finset.mem_inter.mp hvu).1).symm,
         ((G.mem_neighborFinset z v).mp (Finset.mem_inter.mp hvz).1).symm⟩
    have hAuX_ne : AuX.Nonempty := by
      obtain ⟨x, hxX, hux⟩ := hXrich.1
      exact ⟨x, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u x).mpr hux, hxX⟩⟩
    have hAzX_ne : AzX.Nonempty := by
      obtain ⟨x, hxX, hzx⟩ := hXrich.2
      exact ⟨x, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z x).mpr hzx, hxX⟩⟩
    obtain ⟨xz, hxzAzX, xu, hxuAuX, PX0, hPX0_0, hPX0_l, hPX0_m⟩ :=
      nc10_X5_hamPath_uz G X hX5 hXint AuX AzX Finset.inter_subset_right Finset.inter_subset_right
        hdisjX hAuX_ne hAzX_ne
    have hkX : 4 = X.card - 1 := by omega
    let PX := nc3_pathCast hkX PX0
    have hPX0 : PX.f 0 = xz := (nc3_pathCast_zero hkX PX0).trans hPX0_0
    have hPXl : PX.f (Fin.last (X.card - 1)) = xu := (nc3_pathCast_last hkX PX0).trans hPX0_l
    have hPXm : ∀ i, PX.f i ∈ X := nc3_pathCast_mem hkX PX0 hPX0_m
    have hxzX : xz ∈ X := Finset.inter_subset_right hxzAzX
    have hzxz : G.Adj z xz := (G.mem_neighborFinset z xz).mp (Finset.mem_inter.mp hxzAzX).1
    have hxuu : G.Adj xu u := ((G.mem_neighborFinset u xu).mp (Finset.mem_inter.mp hxuAuX).1).symm
    have hsingle : ∀ (A : Finset V), A ⊆ Y → A.Nonempty →
        (∀ v ∈ Y, v ∉ A → 4 ≤ (G.neighborFinset v ∩ Y).card) →
        (∀ a ∈ A, G.Adj u a ∨ G.Adj z a) → IsTraceable G := by
      intro A hASub hANe hYdeg4 hA_anc
      rcases nc10_Y9_hamPath_or_cds3 G Y hY9 hYconn hYint A hASub hANe hYdeg4 with
        ⟨y0, hy0A, PY0, hPY0_0, hPY0_m⟩ | ⟨DY, hDYsub, hDY3, hDYconn, ⟨a, ha⟩, hDYdom⟩
      · have hkY : 8 = Y.card - 1 := by omega
        let PY := nc3_pathCast hkY PY0
        have hPY0 : PY.f 0 = y0 := (nc3_pathCast_zero hkY PY0).trans hPY0_0
        have hPYm : ∀ i, PY.f i ∈ Y := nc3_pathCast_mem hkY PY0 hPY0_m
        rcases hA_anc y0 hy0A with huy0 | hzy0
        · exact delZ_s4_k1_rich_splice_path G u z huz_ne X Y hzX huX hzY huY hdisj
            (by omega) (by omega) hcard xz xu hxzX hzxz hxuu PX hPX0 hPXl hPXm PY hPYm
            (Or.inl (hPY0.symm ▸ huy0))
        · exact delZ_s4_k1_rich_splice_path G u z huz_ne X Y hzX huX hzY huY hdisj
            (by omega) (by omega) hcard xz xu hxzX hzxz hxuu PX hPX0 hPXl hPXm PY.reverse
            (fun i => hPYm _) (Or.inr (by rw [PY.reverse_last, hPY0]; exact hzy0))
      · have haDY : a ∈ DY := (Finset.mem_inter.mp ha).1
        have haA : a ∈ A := (Finset.mem_inter.mp ha).2
        obtain ⟨DX, hDXsub, hDX3, hDXconn, ⟨xu', hxu'⟩, ⟨xz', hxz'⟩, hDXdom⟩ :=
          nc10_X5_rich_cds3 G X hX5 hXint AuX AzX Finset.inter_subset_right Finset.inter_subset_right
            hdisjX hAuX_ne hAzX_ne hXdeg4_both
        have hxu'DX : xu' ∈ DX := (Finset.mem_inter.mp hxu').1
        have hxu'Au : xu' ∈ AuX := (Finset.mem_inter.mp hxu').2
        have hxz'DX : xz' ∈ DX := (Finset.mem_inter.mp hxz').1
        have hxz'Az : xz' ∈ AzX := (Finset.mem_inter.mp hxz').2
        have huxu' : G.Adj u xu' := (G.mem_neighborFinset u xu').mp (Finset.mem_inter.mp hxu'Au).1
        have hzxz' : G.Adj z xz' := (G.mem_neighborFinset z xz').mp (Finset.mem_inter.mp hxz'Az).1
        let D0 := insert u (insert z DX)
        have hD0_conn : IsConnectedSet G D0 :=
          isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hDXconn hxz'DX hzxz')
            (Finset.mem_insert_of_mem hxu'DX) huxu'
        let D := D0 ∪ DY
        have hD_conn : IsConnectedSet G D := by
          rcases hA_anc a haA with hua | hza
          · exact isConnectedSet_union_adj_nc10 G hD0_conn hDYconn (Finset.mem_insert_self _ _) haDY hua
          · exact isConnectedSet_union_adj_nc10 G hD0_conn hDYconn
              (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) haDY hza
        have hD_card : D.card ≤ Fintype.card V - 8 := by
          dsimp only [D, D0]
          have h1 := Finset.card_union_le (insert u (insert z DX)) DY
          have h2 := Finset.card_insert_le u (insert z DX)
          have h3 := Finset.card_insert_le z DX
          omega
        have hD_dom : IsDomSet G D := isDomSet_of_mem_or_adj_nc10 G fun v => by
          by_cases hvz : v = z
          · exact Or.inl (hvz ▸ Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
          · by_cases hvu : v = u
            · exact Or.inl (hvu ▸ Finset.mem_union_left _ (Finset.mem_insert_self _ _))
            · rcases hpart v hvz hvu with hvX | hvY
              · rcases hDXdom v hvX with hvDX | ⟨d, hdDX, hdv⟩
                · exact Or.inl (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvDX)))
                · exact Or.inr ⟨d, Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hdDX)), hdv⟩
              · rcases hDYdom v hvY with hvDY | ⟨d, hdDY, hdv⟩
                · exact Or.inl (Finset.mem_union_right _ hvDY)
                · exact Or.inr ⟨d, Finset.mem_union_right _ hdDY, hdv⟩
        exact absurd (delZ_s4_cds_contra G hLs (by omega) D hD_card hD_conn hD_dom) (fun h => h)
    by_cases hAuNe : Au.Nonempty
    · have hAzEmp : Az = ∅ := by
        by_contra hne
        exact hYrich ⟨hAuNe, Finset.nonempty_iff_ne_empty.mpr hne⟩
      refine hsingle Au hAuSub hAuNe (fun v hv hvAu => ?_) (fun a ha => Or.inl
        ((G.mem_neighborFinset u a).mp (Finset.mem_inter.mp ha).1))
      refine hYdeg4_both v hv hvAu (fun hvAz => ?_)
      change v ∈ Az at hvAz; rw [hAzEmp] at hvAz; exact Finset.notMem_empty _ hvAz
    · have hAzNe : Az.Nonempty := by
        rcases hYanc with ⟨yu, hyuY, huyu⟩ | ⟨yz, hyzY, hzyz⟩
        · exact absurd ⟨yu, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u yu).mpr huyu, hyuY⟩⟩ hAuNe
        · exact ⟨yz, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z yz).mpr hzyz, hyzY⟩⟩
      refine hsingle Az hAzSub hAzNe (fun v hv hvAz => ?_) (fun a ha => Or.inr
        ((G.mem_neighborFinset z a).mp (Finset.mem_inter.mp ha).1))
      refine hYdeg4_both v hv (fun hvAu => hAuNe ⟨v, hvAu⟩) hvAz

/-- **Complete unconditional closure of `hE1_notuz_rest` (`S4_E1_6Cells = 0`)**:
all 4 remaining cells `{4,8}`, `{4,9}`, `{4,10}`, `{5,9}` are unconditionally discharged! -/
theorem delZ_s4_k1_noCN10_reduced (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn : 11 ≤ Fintype.card V ∧ Fintype.card V ≤ 16)
    (S : Finset V) (hzS : z ∉ S) (hS1 : S.card = 1)
    (hnotuz : ∀ u : V, S = {u} → ¬ G.Adj u z)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hnocn : ¬ (∀ u : V, S = {u} → ∃ (a : V) (ha : a ≠ z ∧ a ∉ S), G.Adj a u ∧ G.Adj a z ∧
      5 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = f ⟨a, ha⟩)).card ∧
      4 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ ≠ f ⟨a, ha⟩)).card))
    (h36 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 6))
    (h63 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 6 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3))
    (h45 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 4 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 5))
    (h54 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 5 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 4))
    (h46 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 4 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 6))
    (h64 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 6 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 4))
    (h37 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 7))
    (h73 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 7 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3))
    (h38 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 8))
    (h83 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 8 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3))
    (h39 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 9))
    (h93 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 9 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3))
    (h310 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 10))
    (h103 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 10 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3))
    (h311 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 11))
    (h113 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 11 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3))
    (hLs : Ls G < 8) :
    IsTraceable G := by
  refine delZ_s4_k1_noCN9_reduced G hConn z hrest hdz hn S hzS hS1 hnotuz f hf hno hnocn
    h36 h63 h45 h54 h46 h64 h37 h73 h38 h83 h39 h93 h310 h103 h311 h113 hLs ?_
  intro f' hf' hno' hnocn' a b hab e0 e1
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact nc10_traceable_4_8_9_10 G hConn z hrest hdz hn S hzS hS1 hnotuz f' hf' hno' hnocn' hLs e0 (by omega) (by omega)
  · exact nc10_traceable_4_8_9_10 G hConn z hrest hdz hn S hzS hS1 hnotuz f' hf' hno' hnocn' hLs e0 (by omega) (by omega)
  · exact nc10_traceable_4_8_9_10 G hConn z hrest hdz hn S hzS hS1 hnotuz f' hf' hno' hnocn' hLs e0 (by omega) (by omega)
  · exact nc10_traceable_59 G hConn z hrest hdz hn S hzS hS1 hnotuz f' hf' hno' hnocn' hLs e0 e1

#print axioms WOWII190.nc10_traceable_4_8_9_10
#print axioms WOWII190.nc10_traceable_59
#print axioms WOWII190.delZ_s4_k1_noCN10_reduced

end WOWII190

