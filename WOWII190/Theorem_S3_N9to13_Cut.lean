import WOWII190.Theorem_S3_N7N8
import WOWII190.TheoremA_S3
import WOWII190.TheoremA_S4_BranchA_Cut
import WOWII190.R38_S3_TwinBridge
import WOWII190.R38_S3_CellB

/-!
# `Theorem_S3_N9to13_Cut.lean` — `s = 3, δ < 3` Cut-Vertex Closure (partial assembly)

Target `delZ_s3_9to13_cut`:
Every connected graph `G` on `9 ≤ n ≤ 13` vertices with `∃ z, G.degree z < 3 ∧ ∀ v ≠ z, 3 ≤ G.degree v`,
`Ls G < 6`, and `¬ IsTwoConnected G` is traceable (`IsTraceable G`).

**Status**: the module is GREEN (0 `sorry`, 0 custom axioms, NO `native_decide`) and now
exports `delZ_s3_9to13_cut` for the two fully-assembled cut configurations
(`z` cut vertex, or `u ≠ z` with disconnected nonempty `z`-component complement), plus
`delZ_s3_9to13_cut_traceable_of_ls_lt6`. The remaining "`m0 = 1`" two-component closure
(`u ≠ z`, complement connected) still needs its `c0_dichotomy` / `c1_dichotomy_ge2` /
`kw3_m0_1_*` / `m0_1_n12_twin` dispatch (see `STATUS_S3_CUT.md`).
-/

namespace WOWII190

open SimpleGraph Finset Classical

set_option maxErrors 400

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Section 1: `delComp` & Cut-Vertex Splitting (`u = z` and multi-component `u ≠ z`) -/

/-- The connected component of `x` in `G - u`. -/
noncomputable def delComp (G : SimpleGraph V) (u x : V) : Finset V :=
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
    (hp : ∀ w ∈ p.support, w ∈ Finset.univ.erase u) :
    ∀ w ∈ p.support, w ∈ delComp G u x := by
  induction p with
  | nil =>
    intro w hw
    simp only [Walk.support_nil, List.mem_singleton] at hw
    exact hw ▸ ha
  | @cons a1 a2 _ hadj rest ih =>
    intro w hw
    simp only [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hwrest
    · exact ha
    · have ha2U : a2 ∈ Finset.univ.erase u :=
        hp a2 (List.mem_cons_of_mem _ (Walk.start_mem_support rest))
      have ha2 : a2 ∈ delComp G u x := delComp_closed_adj G ha ha2U hadj
      exact ih ha2 (fun y hy => hp y (List.mem_cons_of_mem _ hy)) w hwrest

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

private lemma delComp_neighborFinset_sub (G : SimpleGraph V) [DecidableRel G.Adj]
    {u x : V} : ∀ v ∈ delComp G u x, G.neighborFinset v ⊆ insert u (delComp G u x) := by
  intro v hv w hw
  have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
  by_cases hwu : w = u
  · rw [hwu]; exact Finset.mem_insert_self u _
  · have hwU : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩
    exact Finset.mem_insert_of_mem (delComp_closed_adj G hv hwU hvw)

private lemma comp_deg_ge_three_of_no_z (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (u : V) (C : Finset V) (hCne : C.Nonempty) (huC : u ∉ C) (hzC : z ∉ C)
    (hclosed : ∀ v ∈ C, G.neighborFinset v ⊆ insert u C) :
    3 ≤ C.card ∧ ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ insert u C).card := by
  have hnei : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ insert u C).card := by
    intro v hv
    have hvz : v ≠ z := fun h => hzC (h ▸ hv)
    have hdeg : 3 ≤ G.degree v := hrest v hvz
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hinter : G.neighborFinset v ∩ insert u C = G.neighborFinset v := by
      ext w; exact ⟨fun h => (Finset.mem_inter.mp h).1, fun h => Finset.mem_inter.mpr ⟨h, hclosed v hv h⟩⟩
    rwa [hinter]
  refine ⟨?_, hnei⟩
  obtain ⟨v, hv⟩ := hCne
  have h3 := hnei v hv
  have hsub : G.neighborFinset v ∩ insert u C ⊆ (insert u C).erase v := by
    intro w hw
    have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
    exact Finset.mem_erase.mpr ⟨hvw.ne.symm, (Finset.mem_inter.mp hw).2⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hv), Finset.card_insert_of_notMem huC] at hle
  omega

/-- `delComp G u z` cannot have exactly 2 vertices: the non-`z` vertex would have degree ≤ 2
(only `u` and `z` are possible neighbours), contradicting `3 ≤ G.degree`. -/
private lemma delComp_card_ne_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (u : V) (hzC0 : z ∈ delComp G u z) :
    (delComp G u z).card ≠ 2 := by
  intro hcard
  have herase : ((delComp G u z).erase z).card = 1 := by
    rw [Finset.card_erase_of_mem hzC0, hcard]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp herase
  have hw_mem : w ∈ (delComp G u z).erase z := hw ▸ (by simp : w ∈ ({w} : Finset V))
  have hwz : w ≠ z := (Finset.mem_erase.mp hw_mem).1
  have hwC0 : w ∈ delComp G u z := (Finset.mem_erase.mp hw_mem).2
  have hC0eq : delComp G u z = insert z ({w} : Finset V) := by
    rw [← Finset.insert_erase hzC0, hw]
  have hclosed : G.neighborFinset w ⊆ insert u (delComp G u z) :=
    delComp_neighborFinset_sub (G := G) (u := u) (x := z) w hwC0
  have hNw_sub : G.neighborFinset w ⊆ ({u, z} : Finset V) := by
    intro v hv
    have hv_ins : v ∈ insert u (delComp G u z) := hclosed hv
    rcases Finset.mem_insert.mp hv_ins with hvu | hvC0
    · rw [hvu]; exact Finset.mem_insert_self u ({z} : Finset V)
    · have hvzw : v = z ∨ v = w := by
        rw [hC0eq] at hvC0
        rcases Finset.mem_insert.mp hvC0 with hvz | hvw
        · exact Or.inl hvz
        · exact Or.inr (Finset.mem_singleton.mp hvw)
      rcases hvzw with hvz | hvw
      · rw [hvz]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
      · have hwv : G.Adj w v := (G.mem_neighborFinset w v).mp hv
        exact False.elim (hwv.ne hvw.symm)
  have hcard_le : (G.neighborFinset w).card ≤ 2 := by
    have hcard_uz : ({u, z} : Finset V).card ≤ 2 := by
      by_cases huz : u = z
      · rw [huz]; simp
      · simp [huz]
    exact (Finset.card_le_card hNw_sub).trans hcard_uz
  have hdeg_le2 : G.degree w ≤ 2 := by
    rw [← G.card_neighborFinset_eq_degree]
    exact hcard_le
  have hdeg_ge3 : 3 ≤ G.degree w := hrest w hwz
  omega

/-- If `C0, C1` partition `univ.erase u` and `3 ≤ C1.card`, then `C0.card ≤ 9` when `n ≤ 13`. -/
private lemma delComp_card_le_nine (u : V) (C0 C1 : Finset V)
    (hcover : Finset.univ.erase u = C0 ∪ C1) (hdisj : Disjoint C0 C1)
    (hn13 : Fintype.card V ≤ 13) (hC1card3 : 3 ≤ C1.card) :
    C0.card ≤ 9 := by
  have hcard : C0.card + C1.card = Fintype.card V - 1 := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [← hcover, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at h1
    omega
  omega

/-- **Case `u = z`**: `z` is a cut-vertex with `G.degree z < 3`, so `G.degree z = 2` and `G - z`
splits into two components `C0, C1`, both satisfying `comp_cds_le_sub3`, forcing `6 ≤ Ls G`. -/
private lemma delZ_cut_at_z [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn6 : 6 ≤ Fintype.card V)
    (hcut : ¬ IsConnectedSet G (Finset.univ.erase z)) :
    (6 : ℝ) ≤ Ls G := by
  have hdz_pos : 1 ≤ G.degree z := degree_pos_of_connected G hConn z
  have hdz2 : G.degree z = 2 := by
    by_contra hne
    have hdz1 : G.degree z = 1 := by omega
    rw [← G.card_neighborFinset_eq_degree] at hdz1
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hdz1
    have hwU : w ∈ Finset.univ.erase z := by
      have hzw : G.Adj z w := (G.mem_neighborFinset z w).mp (hw_eq ▸ Finset.mem_singleton_self w)
      exact Finset.mem_erase.mpr ⟨hzw.ne.symm, Finset.mem_univ w⟩
    have hall : ∀ x ∈ Finset.univ.erase z, x ∈ delComp G z w := by
      intro x hx
      obtain ⟨y, hy, hzy⟩ := delComp_exists_adj_u G hConn hx
      have hyw : y = w := by
        have hmem : y ∈ ({w} : Finset V) := hw_eq ▸ (G.mem_neighborFinset z y).mpr hzy
        exact Finset.mem_singleton.mp hmem
      have hxreach : ReachIn G (Finset.univ.erase z) x w := hyw ▸ (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨hx, rIn_symm G _ hxreach⟩
    have heq : Finset.univ.erase z = delComp G z w :=
      Finset.Subset.antisymm hall (delComp_subset G z w)
    exact hcut (heq ▸ delComp_isConnectedSet G hwU)
  rw [← G.card_neighborFinset_eq_degree] at hdz2
  obtain ⟨a, b, hab, hNab⟩ := Finset.card_eq_two.mp hdz2
  have haU : a ∈ Finset.univ.erase z := by
    have hza : G.Adj z a := (G.mem_neighborFinset z a).mp (hNab ▸ by simp)
    exact Finset.mem_erase.mpr ⟨hza.ne.symm, Finset.mem_univ a⟩
  have hbU : b ∈ Finset.univ.erase z := by
    have hzb : G.Adj z b := (G.mem_neighborFinset z b).mp (hNab ▸ by simp)
    exact Finset.mem_erase.mpr ⟨hzb.ne.symm, Finset.mem_univ b⟩
  set C0 := delComp G z a
  set C1 := delComp G z b
  have hb_not0 : b ∉ C0 := by
    intro hb0
    have hall : ∀ x ∈ Finset.univ.erase z, x ∈ C0 := by
      intro x hx
      obtain ⟨y, hy, hzy⟩ := delComp_exists_adj_u G hConn hx
      have hyab : y = a ∨ y = b := by
        have hmem : y ∈ ({a, b} : Finset V) := hNab ▸ (G.mem_neighborFinset z y).mpr hzy
        simpa using hmem
      rcases hyab with rfl | hyb
      · exact Finset.mem_filter.mpr ⟨hx, rIn_symm G _ (Finset.mem_filter.mp hy).2⟩
      · rw [hyb] at hy
        have hxy : ReachIn G (Finset.univ.erase z) x b := (Finset.mem_filter.mp hy).2
        have hab_r : ReachIn G (Finset.univ.erase z) a b := (Finset.mem_filter.mp hb0).2
        exact Finset.mem_filter.mpr ⟨hx, rIn_trans G _ hab_r (rIn_symm G _ hxy)⟩
    have heq : Finset.univ.erase z = C0 :=
      Finset.Subset.antisymm hall (delComp_subset G z a)
    exact hcut (heq ▸ delComp_isConnectedSet G haU)
  have hdisj : Disjoint C0 C1 := delComp_disjoint G hbU hb_not0
  have hcover : Finset.univ.erase z = C0 ∪ C1 := by
    refine Finset.Subset.antisymm ?_ (Finset.union_subset (delComp_subset G z a) (delComp_subset G z b))
    intro x hx
    obtain ⟨y, hy, hzy⟩ := delComp_exists_adj_u G hConn hx
    have hyab : y = a ∨ y = b := by
      have hmem : y ∈ ({a, b} : Finset V) := hNab ▸ (G.mem_neighborFinset z y).mpr hzy
      simpa using hmem
    rcases hyab with rfl | rfl
    · exact Finset.mem_union_left C1 (Finset.mem_filter.mpr ⟨hx, rIn_symm G _ (Finset.mem_filter.mp hy).2⟩)
    · exact Finset.mem_union_right C0 (Finset.mem_filter.mpr ⟨hx, rIn_symm G _ (Finset.mem_filter.mp hy).2⟩)
  have hz_not0 : z ∉ C0 := fun h => (Finset.mem_erase.mp (delComp_subset G z a h)).1 rfl
  have hz_not1 : z ∉ C1 := fun h => (Finset.mem_erase.mp (delComp_subset G z b h)).1 rfl
  obtain ⟨hC0card, hC0nei⟩ := comp_deg_ge_three_of_no_z G z hrest z C0
    ⟨a, mem_delComp_self G haU⟩ hz_not0 hz_not0 (fun v hv => delComp_neighborFinset_sub G v hv)
  obtain ⟨hC1card, hC1nei⟩ := comp_deg_ge_three_of_no_z G z hrest z C1
    ⟨b, mem_delComp_self G hbU⟩ hz_not1 hz_not1 (fun v hv => delComp_neighborFinset_sub G v hv)
  obtain ⟨E0, hE0sub, hE0card, hE0conn, hE0dom⟩ := comp_cds_le_sub3 G C0 z hC0card hz_not0
    (delComp_isConnectedSet G haU) (delComp_exists_adj_u G hConn haU) hC0nei
  obtain ⟨E1, hE1sub, hE1card, hE1conn, hE1dom⟩ := comp_cds_le_sub3 G C1 z hC1card hz_not1
    (delComp_isConnectedSet G hbU) (delComp_exists_adj_u G hConn hbU) hC1nei
  let D : Finset V := insert z (E0 ∪ E1)
  have hE0subD : insert z E0 ⊆ D := fun w hw => by
    rcases Finset.mem_insert.mp hw with hwz | hw0
    · rw [hwz]; exact Finset.mem_insert_self z _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left E1 hw0)
  have hE1subD : insert z E1 ⊆ D := fun w hw => by
    rcases Finset.mem_insert.mp hw with hwz | hw1
    · rw [hwz]; exact Finset.mem_insert_self z _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right E0 hw1)
  have hreach_z : ∀ w ∈ D, ReachIn G D w z := fun w hw => by
    rcases Finset.mem_insert.mp hw with hwz | hwE
    · rw [hwz]; exact rIn_refl G D (Finset.mem_insert_self z _)
    · rcases Finset.mem_union.mp hwE with hw0 | hw1
      · exact reachIn_mono_sub G hE0subD (hE0conn.2 w (Finset.mem_insert_of_mem hw0) z (Finset.mem_insert_self z _))
      · exact reachIn_mono_sub G hE1subD (hE1conn.2 w (Finset.mem_insert_of_mem hw1) z (Finset.mem_insert_self z _))
  have hDconn : IsConnectedSet G D :=
    ⟨⟨z, Finset.mem_insert_self z _⟩, fun x hx y hy =>
      rIn_trans G D (hreach_z x hx) (rIn_symm G D (hreach_z y hy))⟩
  have hDdom : IsDomSet G D := fun v => by
    by_cases hvz : v = z
    · subst v; exact ⟨z, Finset.mem_insert_self z _, Finset.mem_insert_self z _⟩
    · have hvU : v ∈ C0 ∪ C1 := by rw [← hcover]; exact Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩
      rcases Finset.mem_union.mp hvU with hv0 | hv1
      · obtain ⟨d, hd0, hdcl⟩ := hE0dom v hv0; exact ⟨d, hE0subD hd0, hdcl⟩
      · obtain ⟨d, hd1, hdcl⟩ := hE1dom v hv1; exact ⟨d, hE1subD hd1, hdcl⟩
  have hC0C1 : C0.card + C1.card = Fintype.card V - 1 := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [← hcover, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ] at h1
    omega
  have hDcard : D.card ≤ Fintype.card V - 6 := by
    dsimp [D]
    calc (insert z (E0 ∪ E1)).card ≤ (E0 ∪ E1).card + 1 := Finset.card_insert_le _ _
      _ ≤ E0.card + E1.card + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ (C0.card - 3) + (C1.card - 3) + 1 := by omega
      _ = Fintype.card V - 6 := by omega
  have h6le : (6 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by exact_mod_cast (by omega : 6 ≤ Fintype.card V - D.card)
  exact h6le.trans (ls_ge_of_cds G D hDconn hDdom)

/-- **Multi-component `u ≠ z`**: if `(Finset.univ.erase u) \ delComp G u z` is disconnected,
it contains two disjoint components `C1, C2` without `z`, each saving `≥ 3`, forcing `6 ≤ Ls G`. -/
private lemma delZ_cut_multi_comp (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (u : V) (huz : u ≠ z) (hn6 : 6 ≤ Fintype.card V)
    (hnot_conn_rest : ¬ IsConnectedSet G ((Finset.univ.erase u) \ delComp G u z))
    (hrest_ne : ((Finset.univ.erase u) \ delComp G u z).Nonempty) :
    (6 : ℝ) ≤ Ls G := by
  set C0 := delComp G u z
  set Crest := (Finset.univ.erase u) \ C0
  have hzU : z ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huz.symm, Finset.mem_univ z⟩
  have hzC0 : z ∈ C0 := mem_delComp_self G hzU
  obtain ⟨x1, hx1_mem⟩ := hrest_ne
  have hx1U : x1 ∈ Finset.univ.erase u := (Finset.mem_sdiff.mp hx1_mem).1
  have hx1_not0 : x1 ∉ C0 := (Finset.mem_sdiff.mp hx1_mem).2
  set C1 := delComp G u x1
  have hdisj01 : Disjoint C0 C1 := delComp_disjoint G hx1U hx1_not0
  have hC1_sub_rest : C1 ⊆ Crest := fun w hw =>
    Finset.mem_sdiff.mpr ⟨delComp_subset G u x1 hw, Finset.disjoint_right.mp hdisj01 hw⟩
  have hx2_ex : ∃ x2 ∈ Crest, x2 ∉ C1 := by
    by_contra hall; push Not at hall
    have heq : Crest = C1 := Finset.Subset.antisymm hall hC1_sub_rest
    exact hnot_conn_rest (heq ▸ delComp_isConnectedSet G hx1U)
  obtain ⟨x2, hx2_mem, hx2_not1⟩ := hx2_ex
  have hx2U : x2 ∈ Finset.univ.erase u := (Finset.mem_sdiff.mp hx2_mem).1
  have hx2_not0 : x2 ∉ C0 := (Finset.mem_sdiff.mp hx2_mem).2
  set C2 := delComp G u x2
  have hdisj02 : Disjoint C0 C2 := delComp_disjoint G hx2U hx2_not0
  have hdisj12 : Disjoint C1 C2 := delComp_disjoint G hx2U hx2_not1
  have huC1 : u ∉ C1 := fun h => (Finset.mem_erase.mp (delComp_subset G u x1 h)).1 rfl
  have huC2 : u ∉ C2 := fun h => (Finset.mem_erase.mp (delComp_subset G u x2 h)).1 rfl
  have hzC1 : z ∉ C1 := fun h => Finset.disjoint_left.mp hdisj01 hzC0 h
  have hzC2 : z ∉ C2 := fun h => Finset.disjoint_left.mp hdisj02 hzC0 h
  obtain ⟨hC1card, hC1nei⟩ := comp_deg_ge_three_of_no_z G z hrest u C1
    ⟨x1, mem_delComp_self G hx1U⟩ huC1 hzC1 (fun v hv => delComp_neighborFinset_sub G v hv)
  obtain ⟨hC2card, hC2nei⟩ := comp_deg_ge_three_of_no_z G z hrest u C2
    ⟨x2, mem_delComp_self G hx2U⟩ huC2 hzC2 (fun v hv => delComp_neighborFinset_sub G v hv)
  obtain ⟨E1, hE1sub, hE1card, hE1conn, hE1dom⟩ := comp_cds_le_sub3 G C1 u hC1card huC1
    (delComp_isConnectedSet G hx1U) (delComp_exists_adj_u G hConn hx1U) hC1nei
  obtain ⟨E2, hE2sub, hE2card, hE2conn, hE2dom⟩ := comp_cds_le_sub3 G C2 u hC2card huC2
    (delComp_isConnectedSet G hx2U) (delComp_exists_adj_u G hConn hx2U) hC2nei
  let Erem := (Finset.univ.erase u) \ (C1 ∪ C2)
  let D := insert u (Erem ∪ E1 ∪ E2)
  have hE1subD : insert u E1 ⊆ D := fun w hw => by
    rcases Finset.mem_insert.mp hw with hwu | hw1
    · rw [hwu]; exact Finset.mem_insert_self u _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left E2 (Finset.mem_union_right Erem hw1))
  have hE2subD : insert u E2 ⊆ D := fun w hw => by
    rcases Finset.mem_insert.mp hw with hwu | hw2
    · rw [hwu]; exact Finset.mem_insert_self u _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hw2)
  have hEremsubD : insert u Erem ⊆ D := fun w hw => by
    rcases Finset.mem_insert.mp hw with hwu | hwr
    · rw [hwu]; exact Finset.mem_insert_self u _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left E2 (Finset.mem_union_left E1 hwr))
  have hreach_u : ∀ w ∈ D, ReachIn G D w u := fun w hw => by
    rcases Finset.mem_insert.mp hw with hwu | hw'
    · rw [hwu]; exact rIn_refl G D (Finset.mem_insert_self u _)
    · rcases Finset.mem_union.mp hw' with hw1 | hw2
      · rcases Finset.mem_union.mp hw1 with hwr | hw1'
        · have hwU : w ∈ Finset.univ.erase u := (Finset.mem_sdiff.mp hwr).1
          have hw_not12 : w ∉ C1 ∪ C2 := (Finset.mem_sdiff.mp hwr).2
          have hCw_sub : delComp G u w ⊆ Erem := by
            intro y hy
            refine Finset.mem_sdiff.mpr ⟨delComp_subset G u w hy, fun hy12 => hw_not12 ?_⟩
            rcases Finset.mem_union.mp hy12 with hy1 | hy2
            · have hxy1 : ReachIn G (Finset.univ.erase u) x1 y := (Finset.mem_filter.mp hy1).2
              have hwy : ReachIn G (Finset.univ.erase u) w y := (Finset.mem_filter.mp hy).2
              exact Finset.mem_union_left C2 (Finset.mem_filter.mpr
                ⟨hwU, rIn_trans G _ hxy1 (rIn_symm G _ hwy)⟩)
            · have hxy2 : ReachIn G (Finset.univ.erase u) x2 y := (Finset.mem_filter.mp hy2).2
              have hwy : ReachIn G (Finset.univ.erase u) w y := (Finset.mem_filter.mp hy).2
              exact Finset.mem_union_right C1 (Finset.mem_filter.mpr
                ⟨hwU, rIn_trans G _ hxy2 (rIn_symm G _ hwy)⟩)
          obtain ⟨y, hyCw, huy⟩ := delComp_exists_adj_u G hConn hwU
          have hwy : ReachIn G (delComp G u w) w y :=
            (delComp_isConnectedSet G hwU).2 w (mem_delComp_self G hwU) y hyCw
          have hwyD : ReachIn G D w y :=
            reachIn_mono_sub G (fun a ha => hEremsubD (Finset.mem_insert_of_mem (hCw_sub ha))) hwy
          have hyuD : ReachIn G D y u :=
            rIn_step G D (hEremsubD (Finset.mem_insert_of_mem (hCw_sub hyCw)))
              (Finset.mem_insert_self u _) huy.symm
          exact rIn_trans G D hwyD hyuD
        · exact reachIn_mono_sub G hE1subD (hE1conn.2 w (Finset.mem_insert_of_mem hw1') u (Finset.mem_insert_self u _))
      · exact reachIn_mono_sub G hE2subD (hE2conn.2 w (Finset.mem_insert_of_mem hw2) u (Finset.mem_insert_self u _))
  have hDconn : IsConnectedSet G D :=
    ⟨⟨u, Finset.mem_insert_self u _⟩, fun x hx y hy =>
      rIn_trans G D (hreach_u x hx) (rIn_symm G D (hreach_u y hy))⟩
  have hDdom : IsDomSet G D := fun v => by
    by_cases hvu : v = u
    · subst v; exact ⟨u, Finset.mem_insert_self u _, Finset.mem_insert_self u _⟩
    · by_cases hv1 : v ∈ C1
      · obtain ⟨d, hd1, hdcl⟩ := hE1dom v hv1; exact ⟨d, hE1subD hd1, hdcl⟩
      · by_cases hv2 : v ∈ C2
        · obtain ⟨d, hd2, hdcl⟩ := hE2dom v hv2; exact ⟨d, hE2subD hd2, hdcl⟩
        · have hvrem : v ∈ Erem := Finset.mem_sdiff.mpr
            ⟨Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩, by simp [hv1, hv2]⟩
          exact ⟨v, hEremsubD (Finset.mem_insert_of_mem hvrem), Finset.mem_insert_self v _⟩
  have hC12_sub : C1 ∪ C2 ⊆ Finset.univ.erase u :=
    Finset.union_subset (delComp_subset G u x1) (delComp_subset G u x2)
  have hErem_card : Erem.card + C1.card + C2.card = Fintype.card V - 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hC12_sub
    have h2 := Finset.card_union_of_disjoint hdisj12
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at h1
    change Erem.card + (C1 ∪ C2).card = Fintype.card V - 1 at h1
    omega
  have hDcard : D.card ≤ Fintype.card V - 6 := by
    dsimp [D]
    calc (insert u (Erem ∪ E1 ∪ E2)).card
        ≤ (Erem ∪ E1 ∪ E2).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Erem ∪ E1).card + E2.card + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ Erem.card + E1.card + E2.card + 1 := by
          have := Finset.card_union_le Erem E1; omega
      _ ≤ Erem.card + (C1.card - 3) + (C2.card - 3) + 1 := by omega
      _ = Fintype.card V - 6 := by omega
  have h6le : (6 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by exact_mod_cast (by omega : 6 ≤ Fintype.card V - D.card)
  exact h6le.trans (ls_ge_of_cds G D hDconn hDdom)

/-! ## Section 2: `CompCDS_k` & `HasHamPathFromNu` & Gluing Lemmas -/

/-- `CompCDS_k` and `compCDS_k_mono` are imported from `WOWII190.R38_S3_CellB` (public,
definitionally identical).  The local `compCDS_k_of_compCDS` bridge stays here. -/

private lemma compCDS_k_of_compCDS (G : SimpleGraph V) [DecidableRel G.Adj]
    {C : Finset V} {u : V} (h3 : 3 ≤ C.card) (h : CompCDS G C u) :
    CompCDS_k G C u 3 := by
  obtain ⟨E, hEsub, hEcard, hEconn, hEdom⟩ := h
  exact ⟨E, hEsub, by omega, hEconn, hEdom⟩

/-- `C` has a Hamiltonian path starting at some neighbor of `u`. -/
def HasHamPathFromNu (G : SimpleGraph V) (C : Finset V) (u : V) : Prop :=
  ∃ P : PathVec G (C.card - 1), (∀ i, P.f i ∈ C) ∧ (∀ v ∈ C, ∃ i, P.f i = v) ∧ G.Adj u (P.f 0)

private lemma hasHamPathFromNu_of_end (G : SimpleGraph V) {C : Finset V} {u : V}
    (P : PathVec G (C.card - 1)) (hcov : ∀ i, P.f i ∈ C) (hsurj : ∀ v ∈ C, ∃ i, P.f i = v)
    (hend : G.Adj u (P.f (Fin.last (C.card - 1)))) : HasHamPathFromNu G C u := by
  refine ⟨P.reverse, fun i => hcov i.rev, fun v hv => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hsurj v hv
    exact ⟨i.rev, by simp [PathVec.reverse, hi]⟩
  · rw [P.reverse_zero]; exact hend

private lemma hasHamPathFromNu_of_cycle (G : SimpleGraph V) {C : Finset V} {u : V}
    (hCne : 3 ≤ C.card) (Ccyc : CycleVec (G.induce (C : Set V)) C.card)
    (hux : ∃ x ∈ C, G.Adj u x) : HasHamPathFromNu G C u := by
  obtain ⟨x, hxC, hux_adj⟩ := hux
  have hx_mem : (⟨x, hxC⟩ : (C : Set V)) ∈ Ccyc.verts := by
    have hsub : Ccyc.verts ⊆ Finset.univ := Finset.subset_univ _
    have heq : Ccyc.verts = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [Ccyc.card_verts, Finset.card_univ]; simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact le_rfl
    rw [heq]; exact Finset.mem_univ _
  obtain ⟨r, hr⟩ := Ccyc.mem_verts.mp hx_mem
  let C' := Ccyc.rotate r
  have hC'0 : (C'.f ⟨0, by omega⟩).1 = x := by
    have : C'.f ⟨0, by omega⟩ = Ccyc.f r := by
      dsimp [C', CycleVec.rotate]; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt r.2])
    rw [this, hr]
  let P : PathVec G (C.card - 1) :=
    { f := fun i => (C'.f ⟨i.1, by omega⟩).1
      inj := fun a b hab => by
        have h := C'.inj (Subtype.ext hab)
        exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; exact this)
      adj := fun i => by
        have hadj := C'.adj ⟨i.1, by omega⟩
        have hmod : (⟨(i.1 + 1) % C.card, Nat.mod_lt _ (by omega)⟩ : Fin C.card) = ⟨i.1 + 1, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hmod] at hadj
        exact hadj }
  refine ⟨P, fun i => (C'.f ⟨i.1, by omega⟩).2, fun v hv => ?_, ?_⟩
  · have hv_mem : (⟨v, hv⟩ : (C : Set V)) ∈ C'.verts := by
      have heq : C'.verts = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [C'.card_verts, Finset.card_univ]; simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact le_rfl)
      rw [heq]; exact Finset.mem_univ _
    obtain ⟨j, hj⟩ := C'.mem_verts.mp hv_mem
    exact ⟨⟨j.1, by omega⟩, by simpa [P] using congrArg Subtype.val hj⟩
  · change G.Adj u (C'.f ⟨0, by omega⟩).1
    rw [hC'0]; exact hux_adj

/-- **Path gluing**: if `C0, C1` partition `V \ {u}` and each has a Hamiltonian path starting at
a neighbor of `u`, then `G` is traceable (`P0.reverse - u - P1`). -/
private lemma traceable_of_hamPath_gluing (G : SimpleGraph V)
    (u : V) (C0 C1 : Finset V) (hC0pos : 1 ≤ C0.card) (hC1pos : 1 ≤ C1.card)
    (hdisj : Disjoint C0 C1) (hcover : Finset.univ.erase u = C0 ∪ C1)
    (hP0 : HasHamPathFromNu G C0 u) (hP1 : HasHamPathFromNu G C1 u) :
    IsTraceable G := by
  obtain ⟨P0, hP0cov, hP0surj, hP0u⟩ := hP0
  obtain ⟨P1, hP1cov, hP1surj, hP1u⟩ := hP1
  have hu_not_union : u ∉ C0 ∪ C1 := fun h => by
    have : u ∈ Finset.univ.erase u := hcover ▸ h
    exact (Finset.mem_erase.mp this).1 rfl
  have hu0 : u ∉ C0 := fun h => hu_not_union (Finset.mem_union_left C1 h)
  have hu1 : u ∉ C1 := fun h => hu_not_union (Finset.mem_union_right C0 h)
  let m0 := C0.card
  let m1 := C1.card
  have hfull : m0 + m1 + 1 = Fintype.card V := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [← hcover, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at h1
    omega
  let Q0 := P0.reverse
  let g : Fin (m0 + m1 + 1) → V := fun t =>
    if hlt : t.1 < m0 then Q0.f ⟨t.1, by omega⟩
    else if heq : t.1 = m0 then u
    else P1.f ⟨t.1 - (m0 + 1), by omega⟩
  have hginj : Function.Injective g := by
    intro a b hab
    dsimp only [g] at hab
    split_ifs at hab with ha1 ha2 hb1 hb2 hb1 hb2 hb1 hb2
    · have h := congrArg Fin.val (Q0.inj hab); dsimp at h; exact Fin.ext h
    · exact absurd (hab ▸ hP0cov _) hu0
    · exact absurd (hab ▸ hP1cov _) (fun h => Finset.disjoint_left.mp hdisj (hP0cov _) h)
    · exact absurd (hab.symm ▸ hP0cov _) hu0
    · exact Fin.ext (by omega)
    · exact absurd (hab ▸ hP1cov _) hu1
    · exact absurd (hab.symm ▸ hP1cov _) (fun h => Finset.disjoint_left.mp hdisj (hP0cov _) h)
    · exact absurd (hab.symm ▸ hP1cov _) hu1
    · have h := congrArg Fin.val (P1.inj hab); dsimp at h; exact Fin.ext (by omega)
  have hgadj : ∀ t : Fin (m0 + m1), G.Adj (g t.castSucc) (g t.succ) := by
    intro t
    dsimp only [g]
    simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases ht1 : t.1 + 1 < m0
    · rw [dif_pos (by omega), dif_pos ht1]
      have h := Q0.adj ⟨t.1, by omega⟩
      convert h using 2 <;> exact Fin.ext (by simp)
    · by_cases ht2 : t.1 + 1 = m0
      · rw [dif_pos (by omega), dif_neg (by omega), dif_pos ht2]
        have hlast : (⟨t.1, by omega⟩ : Fin ((m0 - 1) + 1)) = Fin.last (m0 - 1) :=
          Fin.ext (by simp [Fin.last]; omega)
        rw [hlast]
        convert hP0u.symm using 1
        simpa [Q0] using congrArg (fun v => v) (P0.reverse_last)
      · by_cases ht3 : t.1 = m0
        · rw [dif_neg (by omega), dif_pos ht3, dif_neg (by omega), dif_neg (by omega)]
          convert hP1u using 2; exact Fin.ext (by simp; omega)
        · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
          have h := P1.adj ⟨t.1 - (m0 + 1), by omega⟩
          convert h using 2 <;> exact Fin.ext (by simp; try omega)
  let Pfull : PathVec G (m0 + m1) := ⟨g, hginj, hgadj⟩
  exact ⟨Pfull.f 0, Pfull.f (Fin.last (m0 + m1)), PathVec.toWalkAux _ Pfull.f Pfull.adj,
    Pfull.isHamiltonian_of_card_eq hfull⟩

/- **CDS gluing**: imported from `WOWII190.R38_S3_CellB` (`ls6_of_compCDS_gluing`, public,
definitionally identical). -/

/-! ## Section 3: `kw3` Rooted Tree Engines -/

section KW3Engines

variable {W : Type*} [Fintype W] [DecidableEq W]

private lemma kw3_from_T0_tree (H : SimpleGraph W) [DecidableRel H.Adj] (hH : H.Connected)
    (T0 : Subgraph H) (hT0 : IsTree T0.coe) (hcard2 : 2 ≤ T0.verts.toFinset.card)
    (hmin_out : ∀ v : W, v ∉ T0.verts → 3 ≤ H.degree v)
    (c : ℤ) (hc : c ≤ kwPsi H T0) (hnotsp : ¬ T0.IsSpanning) :
    ∃ Tfin : Subgraph H, Tfin.IsSpanning ∧ IsTree Tfin.coe ∧ c + 2 ≤ kwPsi H Tfin := by
  have hrun : ∀ k : ℕ, ∀ T : Subgraph H, IsTree T.coe → T0.verts ⊆ T.verts →
      Fintype.card W - T.verts.toFinset.card ≤ k → ¬ T.IsSpanning →
      c ≤ kwPsi H T →
      ∃ Tfin : Subgraph H, Tfin.IsSpanning ∧ IsTree Tfin.coe ∧ c + 2 ≤ kwPsi H Tfin := by
    intro k; induction k with
    | zero =>
      intro T _ _ hk hns _
      exfalso; apply hns; intro v
      have heq : T.verts.toFinset = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ]; omega)
      exact Set.mem_toFinset.mp (heq ▸ Finset.mem_univ v)
    | succ k ih =>
      intro T hT hsub hk hns hPsi
      have hminT : ∀ v : W, v ∉ T.verts → 3 ≤ H.degree v := fun v hv => hmin_out v (fun h => hv (hsub h))
      have hcardT : 2 ≤ T.verts.toFinset.card := by
        have := Finset.card_le_card (show T0.verts.toFinset ⊆ T.verts.toFinset from
          fun u hu => Set.mem_toFinset.mpr (hsub (Set.mem_toFinset.mp hu)))
        omega
      obtain ⟨T', hT', hsub', hlt, hstep⟩ := kw3_step H hH T hminT hT hcardT hns
      by_cases hsp' : T'.IsSpanning
      · rw [if_pos hsp'] at hstep; exact ⟨T', hsp', hT', by omega⟩
      · rw [if_neg hsp', add_zero] at hstep
        exact ih T' hT' (hsub.trans hsub') (by omega) hsp' (by omega)
  exact hrun (Fintype.card W) T0 hT0 (Set.Subset.refl _) (Nat.sub_le _ _) hnotsp hc

private lemma kw3_bound_of_T0 (H : SimpleGraph W) [DecidableRel H.Adj] (hH : H.Connected)
    (T0 : Subgraph H) (hT0 : IsTree T0.coe) (hcard2 : 2 ≤ T0.verts.toFinset.card)
    (hmin_out : ∀ v : W, v ∉ T0.verts → 3 ≤ H.degree v)
    (c : ℤ) (hc : c ≤ kwPsi H T0) (hnotsp : ¬ T0.IsSpanning) :
    ∃ L : ℕ, (L : ℝ) ≤ Ls H ∧ (Fintype.card W : ℤ) + c + 2 ≤ 4 * (L : ℤ) := by
  obtain ⟨Tfin, hspfin, hTfin, hPsifin⟩ :=
    kw3_from_T0_tree H hH T0 hT0 hcard2 hmin_out c hc hnotsp
  have hVfin : Tfin.verts.toFinset.card = Fintype.card W := by
    have : Tfin.verts.toFinset = Finset.univ := by ext v; simp [hspfin v]
    rw [this, Finset.card_univ]
  have hDfin : deadLeafFinset Tfin = leafFinset Tfin := by
    ext u; simp only [deadLeafFinset, Finset.mem_filter, and_iff_left_iff_imp]
    intro _ w _; exact hspfin w
  unfold kwPsi at hPsifin; rw [hDfin, hVfin] at hPsifin
  exact ⟨(leafFinset Tfin).card, ls_ge_leaves_of_subtree H hH Tfin hTfin, by omega⟩

private lemma addStarSub_deg_ge (H : SimpleGraph W) [DecidableRel H.Adj]
    (T : Subgraph H) (x : W) (hx : x ∈ T.verts) (S : Finset W)
    (hS_disj : ∀ w ∈ S, w ∉ T.verts) (hS_adj : ∀ w ∈ S, H.Adj x w)
    {v₀ : W} (hv₀ : v₀ ∈ T.verts) :
    T.degree v₀ ≤ (addStarSub T x hx S hS_adj).degree v₀ := by
  by_cases h : v₀ = x
  · subst h
    have hc := addStarSub_degree_center H T v₀ hx S hS_disj hS_adj
    have hc' : (addStarSub T v₀ hx S hS_adj).degree v₀ = T.degree v₀ + S.card := by convert hc
    omega
  · have hc := addStarSub_degree_other H T x hx S hS_disj hS_adj hv₀ h
    have hc' : (addStarSub T x hx S hS_adj).degree v₀ = T.degree v₀ := by convert hc
    omega

private lemma kw_deadLeaf_addStarSub_spanning'' {H : SimpleGraph W} [DecidableRel H.Adj]
    (T : Subgraph H) (x : W) (hx : x ∈ T.verts) (S : Finset W)
    (hS_disj : ∀ w ∈ S, w ∉ T.verts) (hS_adj : ∀ w ∈ S, H.Adj x w)
    (hx_not_dead : x ∉ deadLeafFinset T) (hsp : (addStarSub T x hx S hS_adj).IsSpanning) :
    (deadLeafFinset T).card + S.card ≤ (deadLeafFinset (addStarSub T x hx S hS_adj)).card := by
  have hD_sub := deadLeaf_subset_addStarSub H T x hx S hS_disj hS_adj hx_not_dead
  have hS_sub : S ⊆ deadLeafFinset (addStarSub T x hx S hS_adj) := fun w hw => by
    rw [deadLeafFinset, mem_filter, leafFinset, mem_filter, Set.mem_toFinset]
    exact ⟨⟨Or.inr hw, addStarSub_degree_new H T x hx S hS_disj hS_adj hw⟩, fun u _ => hsp u⟩
  have hdisj : Disjoint (deadLeafFinset T) S := Finset.disjoint_left.mpr fun w hwD hwS => by
    rw [deadLeafFinset, mem_filter, leafFinset, mem_filter, Set.mem_toFinset] at hwD
    exact hS_disj w hwS hwD.1.1
  have hle := card_le_card (union_subset hD_sub hS_sub)
  rwa [card_union_of_disjoint hdisj] at hle

private lemma tree_deg_pos_ge2 (H : SimpleGraph W) [DecidableRel H.Adj]
    (T : Subgraph H) (hT : IsTree T.coe) (hcard2 : 2 ≤ T.verts.toFinset.card)
    {x : W} (hx : x ∈ T.verts) : 1 ≤ T.degree x := by
  have hex : ∃ y ∈ T.verts.toFinset, y ≠ x := by
    by_contra hall; push Not at hall
    have hsub : T.verts.toFinset ⊆ {x} := fun y hy => mem_singleton.mpr (hall y hy)
    have := card_le_card hsub; rw [card_singleton] at this; omega
  obtain ⟨y, hy_mem, hyx⟩ := hex
  obtain ⟨p⟩ := hT.1 ⟨x, hx⟩ ⟨y, Set.mem_toFinset.mp hy_mem⟩
  cases p with
  | nil => exact absurd rfl hyx
  | @cons _ w _ hadj _ =>
    change 1 ≤ Fintype.card (T.neighborSet x)
    exact Fintype.card_pos_iff.mpr ⟨⟨w.1, hadj⟩⟩

private lemma kw3_step_mono' (H : SimpleGraph W) [DecidableRel H.Adj] (hH : H.Connected)
    (T : Subgraph H) (hmin : ∀ v : W, v ∉ T.verts → 3 ≤ H.degree v)
    (hT : IsTree T.coe) (hcard2 : 2 ≤ T.verts.toFinset.card) (hnotsp : ¬ T.IsSpanning)
    (v₀ : W) (hv₀ : v₀ ∈ T.verts) (hv₀_int : 2 ≤ T.degree v₀) :
    ∃ T' : Subgraph H, IsTree T'.coe ∧ T.verts ⊆ T'.verts ∧
      T.verts.toFinset.card < T'.verts.toFinset.card ∧
      2 ≤ T'.degree v₀ ∧
      kwPsi H T + (if T'.IsSpanning then 2 else 0) ≤ kwPsi H T' := by
  by_cases hM1 : ∃ x ∈ T.verts, 2 ≤ T.degree x ∧ ∃ y : W, y ∉ T.verts ∧ H.Adj x y
  · obtain ⟨x, hx, hx_int, y, hy, hxy⟩ := hM1
    set S : Finset W := {y}
    have hS_disj : ∀ w ∈ S, w ∉ T.verts := fun w hw => by rw [mem_singleton.mp hw]; exact hy
    have hS_adj : ∀ w ∈ S, H.Adj x w := fun w hw => by rw [mem_singleton.mp hw]; exact hxy
    set T' := addStarSub T x hx S hS_adj
    have hx_nd : x ∉ deadLeafFinset T := fun h => by
      rw [deadLeafFinset, mem_filter, leafFinset, mem_filter] at h; omega
    have hT' := isTree_addStarSub H T hT x hx S hS_disj hS_adj
    have hV' : T'.verts.toFinset.card = T.verts.toFinset.card + 1 := by
      rw [card_verts_addStarSub H T x hx S hS_disj hS_adj, card_singleton]
    have hL' : (leafFinset T').card = (leafFinset T).card + 1 := by
      rw [card_leaf_addStarSub_of_internal H T x hx hx_int S hS_disj hS_adj, card_singleton]
    have hdeg_v₀ : 2 ≤ T'.degree v₀ :=
      hv₀_int.trans (addStarSub_deg_ge H T x hx S hS_disj hS_adj hv₀)
    refine ⟨T', hT', fun _ h => Or.inl h, by omega, hdeg_v₀, ?_⟩
    unfold kwPsi; split_ifs with hsp
    · have hD' := kw_deadLeaf_addStarSub_spanning'' T x hx S hS_disj hS_adj hx_nd hsp
      have : (deadLeafFinset T).card + 1 ≤ (deadLeafFinset T').card := by simpa [T', S] using hD'
      omega
    · have hD' : (deadLeafFinset T).card ≤ (deadLeafFinset T').card :=
        card_le_card (deadLeaf_subset_addStarSub H T x hx S hS_disj hS_adj hx_nd)
      omega
  · by_cases hM2 : ∃ x ∈ T.verts, T.degree x = 1 ∧ 2 ≤ ((H.neighborFinset x).filter (fun w => w ∉ T.verts)).card
    · obtain ⟨x, hx, hx_leaf, hr⟩ := hM2
      set S := (H.neighborFinset x).filter (fun w => w ∉ T.verts)
      have hS_disj : ∀ w ∈ S, w ∉ T.verts := fun w hw => (mem_filter.mp hw).2
      have hS_adj : ∀ w ∈ S, H.Adj x w := fun w hw => (H.mem_neighborFinset x w).mp (mem_filter.mp hw).1
      set T' := addStarSub T x hx S hS_adj
      have hx_nd : x ∉ deadLeafFinset T := fun h => by
        obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < S.card)
        rw [deadLeafFinset, mem_filter] at h; exact hS_disj w hw (h.2 w (hS_adj w hw))
      have hT' := isTree_addStarSub H T hT x hx S hS_disj hS_adj
      have hV' : T'.verts.toFinset.card = T.verts.toFinset.card + S.card :=
        card_verts_addStarSub H T x hx S hS_disj hS_adj
      have hL' : (leafFinset T').card + 1 = (leafFinset T).card + S.card :=
        card_leaf_addStarSub_of_leaf H T x hx hx_leaf S (by omega) hS_disj hS_adj
      have hdeg_v₀ : 2 ≤ T'.degree v₀ :=
        hv₀_int.trans (addStarSub_deg_ge H T x hx S hS_disj hS_adj hv₀)
      refine ⟨T', hT', fun _ h => Or.inl h, by omega, hdeg_v₀, ?_⟩
      unfold kwPsi; split_ifs with hsp
      · have hD' := kw_deadLeaf_addStarSub_spanning'' T x hx S hS_disj hS_adj hx_nd hsp
        change (deadLeafFinset T).card + S.card ≤ (deadLeafFinset T').card at hD'
        omega
      · have hD' : (deadLeafFinset T).card ≤ (deadLeafFinset T').card :=
          card_le_card (deadLeaf_subset_addStarSub H T x hx S hS_disj hS_adj hx_nd)
        omega
    · by_cases hM3 : ∃ x ∈ T.verts, T.degree x = 1 ∧ ∃ y : W, y ∉ T.verts ∧ H.Adj x y ∧
          2 ≤ ((H.neighborFinset y).filter (fun w => w ∉ T.verts ∧ w ≠ y)).card
      · obtain ⟨x, hx, hx_leaf, y, hy, hxy, hr⟩ := hM3
        set S1 : Finset W := {y}
        have hS1_disj : ∀ w ∈ S1, w ∉ T.verts := fun w hw => by rw [mem_singleton.mp hw]; exact hy
        have hS1_adj : ∀ w ∈ S1, H.Adj x w := fun w hw => by rw [mem_singleton.mp hw]; exact hxy
        set T1 := addStarSub T x hx S1 hS1_adj
        have hx_nd : x ∉ deadLeafFinset T := fun h => by
          rw [deadLeafFinset, mem_filter] at h; exact hy (h.2 y hxy)
        have hT1 := isTree_addStarSub H T hT x hx S1 hS1_disj hS1_adj
        have hy1 : y ∈ T1.verts := Or.inr (mem_singleton_self y)
        have hy_leaf1 : T1.degree y = 1 := addStarSub_degree_new H T x hx S1 hS1_disj hS1_adj (mem_singleton_self y)
        set S2 := (H.neighborFinset y).filter (fun w => w ∉ T.verts ∧ w ≠ y)
        have hS2_disj : ∀ w ∈ S2, w ∉ T1.verts := fun w hw hm => by
          have ⟨h1, h2⟩ := (mem_filter.mp hw).2
          rcases hm with hT_in | hS1_in
          · exact h1 hT_in
          · exact h2 (mem_singleton.mp hS1_in)
        have hS2_adj : ∀ w ∈ S2, H.Adj y w := fun w hw => (H.mem_neighborFinset y w).mp (mem_filter.mp hw).1
        set T2 := addStarSub T1 y hy1 S2 hS2_adj
        have hy_nd1 : y ∉ deadLeafFinset T1 := fun h => by
          obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < S2.card)
          rw [deadLeafFinset, mem_filter] at h; exact hS2_disj w hw (h.2 w (hS2_adj w hw))
        have hT2 := isTree_addStarSub H T1 hT1 y hy1 S2 hS2_disj hS2_adj
        have hV1 : T1.verts.toFinset.card = T.verts.toFinset.card + 1 := by
          rw [card_verts_addStarSub H T x hx S1 hS1_disj hS1_adj, card_singleton]
        have hV2 : T2.verts.toFinset.card = T1.verts.toFinset.card + S2.card :=
          card_verts_addStarSub H T1 y hy1 S2 hS2_disj hS2_adj
        have hL1 : (leafFinset T1).card + 1 = (leafFinset T).card + 1 := by
          rw [card_leaf_addStarSub_of_leaf H T x hx hx_leaf S1 (by simp [S1]) hS1_disj hS1_adj, card_singleton]
        have hL2 : (leafFinset T2).card + 1 = (leafFinset T1).card + S2.card :=
          card_leaf_addStarSub_of_leaf H T1 y hy1 hy_leaf1 S2 (by omega) hS2_disj hS2_adj
        have hD1 : (deadLeafFinset T).card ≤ (deadLeafFinset T1).card :=
          card_le_card (deadLeaf_subset_addStarSub H T x hx S1 hS1_disj hS1_adj hx_nd)
        have hdeg_v₀1 : 2 ≤ T1.degree v₀ :=
          hv₀_int.trans (addStarSub_deg_ge H T x hx S1 hS1_disj hS1_adj hv₀)
        have hdeg_v₀2 : 2 ≤ T2.degree v₀ :=
          hdeg_v₀1.trans (addStarSub_deg_ge H T1 y hy1 S2 hS2_disj hS2_adj (Or.inl hv₀))
        refine ⟨T2, hT2, fun _ h => Or.inl (Or.inl h), by omega, hdeg_v₀2, ?_⟩
        unfold kwPsi; split_ifs with hsp
        · have hD2 := kw_deadLeaf_addStarSub_spanning'' T1 y hy1 S2 hS2_disj hS2_adj hy_nd1 hsp
          change (deadLeafFinset T1).card + S2.card ≤ (deadLeafFinset T2).card at hD2
          omega
        · have hD2 : (deadLeafFinset T1).card ≤ (deadLeafFinset T2).card :=
            card_le_card (deadLeaf_subset_addStarSub H T1 y hy1 S2 hS2_disj hS2_adj hy_nd1)
          omega
      · have hcross : ∃ x ∈ T.verts, ∃ y : W, y ∉ T.verts ∧ H.Adj x y := by
          obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < T.verts.toFinset.card)
          have ha' : a ∈ T.verts := Set.mem_toFinset.mp ha
          obtain ⟨b, hb⟩ : ∃ b : W, b ∉ T.verts := by by_contra hall; push Not at hall; exact hnotsp hall
          obtain ⟨p⟩ := hH a b
          have hstep : ∀ {u v : W} (q : H.Walk u v), u ∈ T.verts → v ∉ T.verts →
              ∃ x ∈ T.verts, ∃ y : W, y ∉ T.verts ∧ H.Adj x y := by
            intro u v q; induction q with
            | nil => intro hu hv; exact absurd hu hv
            | @cons u1 u2 u3 hadj rest ih =>
              intro hu1 hu3; by_cases hu2 : u2 ∈ T.verts
              · exact ih hu2 hu3
              · exact ⟨u1, hu1, u2, hu2, hadj⟩
          exact hstep p ha' hb
        obtain ⟨x, hx, y, hy, hxy⟩ := hcross
        have hx_pos := tree_deg_pos_ge2 H T hT hcard2 hx
        have hx_leaf : T.degree x = 1 := by by_contra hne; exact hM1 ⟨x, hx, by omega, y, hy, hxy⟩
        set S : Finset W := {y}
        have hS_disj : ∀ w ∈ S, w ∉ T.verts := fun w hw => by rw [mem_singleton.mp hw]; exact hy
        have hS_adj : ∀ w ∈ S, H.Adj x w := fun w hw => by rw [mem_singleton.mp hw]; exact hxy
        set T' := addStarSub T x hx S hS_adj
        have hx_nd : x ∉ deadLeafFinset T := fun h => by
          rw [deadLeafFinset, mem_filter] at h; exact hy (h.2 y hxy)
        have hT' := isTree_addStarSub H T hT x hx S hS_disj hS_adj
        have hV' : T'.verts.toFinset.card = T.verts.toFinset.card + 1 := by
          rw [card_verts_addStarSub H T x hx S hS_disj hS_adj, card_singleton]
        have hL' : (leafFinset T').card = (leafFinset T).card := by
          have h : (leafFinset T').card + 1 = (leafFinset T).card + S.card :=
            card_leaf_addStarSub_of_leaf H T x hx hx_leaf S (by simp [S]) hS_disj hS_adj
          rw [card_singleton] at h; omega
        set B := (H.neighborFinset y).filter (fun w => w ∈ T.verts ∧ w ≠ x)
        have hB_sub_D' : B ⊆ deadLeafFinset T' := by
          intro w hw
          have hwy : H.Adj y w := (H.mem_neighborFinset y w).mp (mem_filter.mp hw).1
          have ⟨hwT, hwx⟩ := (mem_filter.mp hw).2
          have hw_pos := tree_deg_pos_ge2 H T hT hcard2 hwT
          have hw_leaf : T.degree w = 1 := by by_contra hne; exact hM1 ⟨w, hwT, by omega, y, hy, hwy.symm⟩
          have hw_deg' : T'.degree w = 1 := by
            rw [addStarSub_degree_other H T x hx S hS_disj hS_adj hwT hwx, hw_leaf]
          rw [deadLeafFinset, mem_filter, leafFinset, mem_filter, Set.mem_toFinset]
          refine ⟨⟨Or.inl hwT, hw_deg'⟩, fun u hwu => ?_⟩
          by_cases huT : u ∈ T.verts
          · exact Or.inl huT
          · by_cases huy : u = y
            · exact Or.inr (huy ▸ mem_singleton_self y)
            · exfalso
              have h2 : 2 ≤ ((H.neighborFinset w).filter (fun v => v ∉ T.verts)).card := by
                have hsub : ({y, u} : Finset W) ⊆ (H.neighborFinset w).filter (fun v => v ∉ T.verts) := by
                  intro v hv; rcases mem_insert.mp hv with hv1 | hv'
                  · rw [hv1]; exact mem_filter.mpr ⟨(H.mem_neighborFinset w y).mpr hwy.symm, hy⟩
                  · rw [mem_singleton.mp hv']; exact mem_filter.mpr ⟨(H.mem_neighborFinset w u).mpr hwu, huT⟩
                have hc := card_le_card hsub; rw [card_pair (Ne.symm huy)] at hc; exact hc
              exact hM2 ⟨w, hwT, hw_leaf, h2⟩
        have hB_disj_D : Disjoint (deadLeafFinset T) B := Finset.disjoint_left.mpr fun w hwD hwB => by
          rw [deadLeafFinset, mem_filter] at hwD
          exact hy (hwD.2 y ((H.mem_neighborFinset y w).mp (mem_filter.mp hwB).1).symm)
        have hD_sub_D' : deadLeafFinset T ⊆ deadLeafFinset T' :=
          deadLeaf_subset_addStarSub H T x hx S hS_disj hS_adj hx_nd
        set Out := (H.neighborFinset y).filter (fun w => w ∉ T.verts ∧ w ≠ y)
        have hOut_le1 : Out.card ≤ 1 := by
          by_contra hgt
          have h2 : 2 ≤ ((H.neighborFinset y).filter (fun w => w ∉ T.verts ∧ w ≠ y)).card := by
            change 2 ≤ Out.card; omega
          exact hM3 ⟨x, hx, hx_leaf, y, hy, hxy, h2⟩
        have hNy_sub : H.neighborFinset y ⊆ insert x (B ∪ Out) := fun w hw => by
          have hwy : H.Adj y w := (H.mem_neighborFinset y w).mp hw
          by_cases hwx : w = x
          · rw [hwx]; exact mem_insert_self x _
          · refine mem_insert_of_mem ?_
            by_cases hwT : w ∈ T.verts
            · exact mem_union_left _ (mem_filter.mpr ⟨hw, hwT, hwx⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨hw, hwT, hwy.ne.symm⟩)
        have hdeg_y : 3 ≤ (H.neighborFinset y).card := by rw [H.card_neighborFinset_eq_degree]; exact hmin y hy
        have hB_Out : 3 ≤ 1 + B.card + Out.card := by
          have h1 := card_le_card hNy_sub; have h2 := card_insert_le x (B ∪ Out); have h3 := card_union_le B Out; omega
        have hdeg_v₀ : 2 ≤ T'.degree v₀ :=
          hv₀_int.trans (addStarSub_deg_ge H T x hx S hS_disj hS_adj hv₀)
        refine ⟨T', hT', fun _ h => Or.inl h, by omega, hdeg_v₀, ?_⟩
        unfold kwPsi; split_ifs with hsp
        · have hOut0 : Out.card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro w hw; have ⟨hwT, hwy⟩ := (mem_filter.mp hw).2
            rcases hsp w with h1 | h2
            · exact hwT h1
            · exact hwy (mem_singleton.mp h2)
          have hy_in_D' : y ∈ deadLeafFinset T' := by
            rw [deadLeafFinset, mem_filter, leafFinset, mem_filter, Set.mem_toFinset]
            exact ⟨⟨Or.inr (mem_singleton_self y),
              addStarSub_degree_new H T x hx S hS_disj hS_adj (mem_singleton_self y)⟩, fun u _ => hsp u⟩
          have hy_not_DB : y ∉ deadLeafFinset T ∪ B := fun h => by
            rcases mem_union.mp h with hD | hB
            · rw [deadLeafFinset, mem_filter, leafFinset, mem_filter, Set.mem_toFinset] at hD; exact hy hD.1.1
            · exact hy (mem_filter.mp hB).2.1
          have hc := card_le_card (insert_subset hy_in_D' (union_subset hD_sub_D' hB_sub_D'))
          rw [card_insert_of_notMem hy_not_DB, card_union_of_disjoint hB_disj_D] at hc; omega
        · by_cases hOut0 : Out.card = 0
          · have hy_in_D' : y ∈ deadLeafFinset T' := by
              rw [deadLeafFinset, mem_filter, leafFinset, mem_filter, Set.mem_toFinset]
              refine ⟨⟨Or.inr (mem_singleton_self y),
                addStarSub_degree_new H T x hx S hS_disj hS_adj (mem_singleton_self y)⟩, fun u hyu => ?_⟩
              by_cases huT : u ∈ T.verts
              · exact Or.inl huT
              · exfalso
                have huOut : u ∈ Out := mem_filter.mpr ⟨(H.mem_neighborFinset y u).mpr hyu, huT, hyu.ne.symm⟩
                rw [card_eq_zero] at hOut0; rw [hOut0] at huOut; exact notMem_empty u huOut
            have hy_not_D : y ∉ deadLeafFinset T := fun hD => by
              rw [deadLeafFinset, mem_filter, leafFinset, mem_filter, Set.mem_toFinset] at hD; exact hy hD.1.1
            have hc := card_le_card (insert_subset hy_in_D' hD_sub_D')
            rw [card_insert_of_notMem hy_not_D] at hc; omega
          · have hB1 : 1 ≤ B.card := by omega
            have hc := card_le_card (union_subset hD_sub_D' hB_sub_D')
            rw [card_union_of_disjoint hB_disj_D] at hc; omega

private lemma kw3_mono_from_T0 (H : SimpleGraph W) [DecidableRel H.Adj] (hH : H.Connected)
    (T0 : Subgraph H) (hT0 : IsTree T0.coe) (hcard2 : 2 ≤ T0.verts.toFinset.card)
    (v₀ : W) (hv₀ : v₀ ∈ T0.verts) (hv₀_int : 2 ≤ T0.degree v₀)
    (hmin_out : ∀ v : W, v ∉ T0.verts → 3 ≤ H.degree v)
    (c : ℤ) (hc : c ≤ kwPsi H T0) (hnotsp : ¬ T0.IsSpanning) :
    ∃ Tfin : Subgraph H, Tfin.IsSpanning ∧ IsTree Tfin.coe ∧ 2 ≤ Tfin.degree v₀ ∧
      (Fintype.card W : ℤ) + c + 2 ≤ 4 * ((leafFinset Tfin).card : ℤ) := by
  have hrun : ∀ k : ℕ, ∀ T : Subgraph H, IsTree T.coe → T0.verts ⊆ T.verts →
      Fintype.card W - T.verts.toFinset.card ≤ k → ¬ T.IsSpanning →
      2 ≤ T.degree v₀ → c ≤ kwPsi H T →
      ∃ Tfin : Subgraph H, Tfin.IsSpanning ∧ IsTree Tfin.coe ∧ 2 ≤ Tfin.degree v₀ ∧
        c + 2 ≤ kwPsi H Tfin := by
    intro k; induction k with
    | zero =>
      intro T _ _ hk hns _ _
      exfalso; apply hns; intro v
      have heq : T.verts.toFinset = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ]; omega)
      exact Set.mem_toFinset.mp (heq ▸ Finset.mem_univ v)
    | succ k ih =>
      intro T hT hsub hk hns hdeg_v₀ hPsi
      have hminT : ∀ v : W, v ∉ T.verts → 3 ≤ H.degree v := fun v hv => hmin_out v (fun h => hv (hsub h))
      have hcardT : 2 ≤ T.verts.toFinset.card := by
        have := Finset.card_le_card (show T0.verts.toFinset ⊆ T.verts.toFinset from
          fun u hu => Set.mem_toFinset.mpr (hsub (Set.mem_toFinset.mp hu)))
        omega
      obtain ⟨T', hT', hsub', hlt, hdeg_v₀', hstep⟩ :=
        kw3_step_mono' H hH T hminT hT hcardT hns v₀ (hsub hv₀) hdeg_v₀
      by_cases hsp' : T'.IsSpanning
      · rw [if_pos hsp'] at hstep; exact ⟨T', hsp', hT', hdeg_v₀', by omega⟩
      · rw [if_neg hsp', add_zero] at hstep
        exact ih T' hT' (hsub.trans hsub') (by omega) hsp' hdeg_v₀' (by omega)
  obtain ⟨Tfin, hspfin, hTfin, hdeg_fin, hPsifin⟩ :=
    hrun (Fintype.card W) T0 hT0 (Set.Subset.refl _) (Nat.sub_le _ _) hnotsp hv₀_int hc
  have hVfin : Tfin.verts.toFinset.card = Fintype.card W := by
    have : Tfin.verts.toFinset = Finset.univ := by ext v; simp [hspfin v]
    rw [this, Finset.card_univ]
  have hDfin : deadLeafFinset Tfin = leafFinset Tfin := by
    ext u; simp only [deadLeafFinset, Finset.mem_filter, and_iff_left_iff_imp]
    intro _ w _; exact hspfin w
  unfold kwPsi at hPsifin; rw [hDfin, hVfin] at hPsifin
  exact ⟨Tfin, hspfin, hTfin, hdeg_fin, by omega⟩

end KW3Engines

/-- Lift a spanning tree `T` of `G.induce (insert u C)` (`2 ≤ T.degree u`, `k ≤ |L(T)|`)
to `CompCDS_k G C u k`. -/
private lemma tree_neighbor_of_leaf_not_leaf (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Subgraph G) (hT : IsTree T.coe) (hcard3 : 3 ≤ T.verts.toFinset.card)
    {u w : V} (hu_deg : T.degree u = 1) (huw : T.Adj u w) :
    2 ≤ T.degree w := by
  have hwT : w ∈ T.verts := T.edge_vert huw.symm
  have hwpos : 1 ≤ T.degree w := tree_deg_pos_ge2 G T hT (by omega) hwT
  by_contra hlt
  have hw_deg : T.degree w = 1 := by omega
  exact not_adj_leaves_of_tree T hT hcard3 hu_deg hw_deg huw

private lemma induce_connected_of_isConnectedSet {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hS : IsConnectedSet G S) : (G.induce (S : Set V)).Connected := by
  obtain ⟨x0, hx0⟩ := hS.1
  haveI : Nonempty (S : Set V) := ⟨⟨x0, hx0⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  obtain ⟨p, hp⟩ := hS.2 a.1 a.2 b.1 b.2
  have lift_in : ∀ {x y : V} (q : G.Walk x y) (hx : x ∈ S) (hy : y ∈ S),
      (∀ z ∈ q.support, z ∈ S) → Reachable (G.induce (S : Set V)) ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y q
    induction q with
    | nil => intro hx hy _; exact Reachable.refl _
    | @cons x1 x2 x3 hadj rest ih =>
      intro hx1 hx3 hsup
      have hx2 : x2 ∈ S := hsup x2 (List.mem_cons_of_mem _ (Walk.start_mem_support rest))
      exact (Adj.reachable (show (G.induce (S : Set V)).Adj ⟨x1, hx1⟩ ⟨x2, hx2⟩ from hadj)).trans
        (ih hx2 hx3 (fun z hz => hsup z (List.mem_cons_of_mem _ hz)))
  exact lift_in p a.2 b.2 hp

private lemma induce_degree_eq_card_inter {G : SimpleGraph V} [DecidableRel G.Adj]
    (S : Finset V) (v : (S : Set V)) :
    (G.induce (S : Set V)).degree v = (G.neighborFinset v.1 ∩ S).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
  · intro w hw
    have hadj : (G.induce (S : Set V)).Adj v w := ((G.induce (S : Set V)).mem_neighborFinset v w).mp hw
    exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v.1 w.1).mpr hadj, w.2⟩
  · intro a _ b _ hab; exact Subtype.ext hab
  · intro y hy
    have hy1 := (G.mem_neighborFinset v.1 y).mp (Finset.mem_inter.mp hy).1
    have hy2 := (Finset.mem_inter.mp hy).2
    exact ⟨⟨y, hy2⟩, ((G.induce (S : Set V)).mem_neighborFinset v ⟨y, hy2⟩).mpr hy1, rfl⟩

private lemma kw3_leaf_bound_root_tree' {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hH : H.Connected)
    (v₀ : W) {d : ℕ} (hd : 2 ≤ d) (hd0 : d ≤ H.degree v₀)
    (hmin_out : ∀ v : W, v ≠ v₀ → ¬ H.Adj v₀ v → 3 ≤ H.degree v) :
    ∃ Tfin : Subgraph H, Tfin.IsSpanning ∧ IsTree Tfin.coe ∧ 2 ≤ Tfin.degree v₀ ∧
      (Fintype.card W + (2 * (d : ℤ) + 1) ≤ 4 * ((leafFinset Tfin).card : ℤ) ∨
        (Fintype.card W ≤ H.degree v₀ + 1 ∧ H.degree v₀ ≤ (leafFinset Tfin).card)) := by
  let Tbase : Subgraph H :=
    { verts := {v₀}, Adj := fun _ _ => False, adj_sub := False.elim, edge_vert := False.elim,
      symm := ⟨fun _ _ => False.elim⟩ }
  have hTbase : IsTree Tbase.coe := by
    haveI : Nonempty Tbase.verts := ⟨⟨v₀, rfl⟩⟩
    refine ⟨SimpleGraph.Connected.mk fun a b => ?_, fun _ p hp => ?_⟩
    · rw [Subtype.ext (a.2.trans b.2.symm)]
    · cases p with | nil => exact hp.ne_nil rfl | cons hadj _ => exact False.elim hadj
  set S0 := H.neighborFinset v₀
  have hS0_disj : ∀ w ∈ S0, w ∉ Tbase.verts := fun w hw hm =>
    H.loopless.irrefl v₀ ((H.mem_neighborFinset v₀ w).mp hw |> fun h => hm ▸ h)
  have hS0_adj : ∀ w ∈ S0, H.Adj v₀ w := fun w hw => (H.mem_neighborFinset v₀ w).mp hw
  set T0 := addStarSub Tbase v₀ rfl S0 hS0_adj
  have hT0 : IsTree T0.coe := isTree_addStarSub H Tbase hTbase v₀ rfl S0 hS0_disj hS0_adj
  have hT0_deg : T0.degree v₀ = H.degree v₀ := by
    have hc := addStarSub_degree_center H Tbase v₀ rfl S0 hS0_disj hS0_adj
    have h0 : Tbase.degree v₀ = 0 := by
      change Fintype.card (Tbase.neighborSet v₀) = 0
      rw [Fintype.card_eq_zero_iff]; exact ⟨fun ⟨_, h⟩ => False.elim h⟩
    have hSc : S0.card = H.degree v₀ := H.card_neighborFinset_eq_degree v₀
    have hc' : T0.degree v₀ = Tbase.degree v₀ + S0.card := by convert hc
    omega
  have hV0 : T0.verts.toFinset.card = H.degree v₀ + 1 := by
    have h1 := card_verts_addStarSub H Tbase v₀ rfl S0 hS0_disj hS0_adj
    have htb : (@Set.toFinset W Tbase.verts _).card = 1 := by
      have heq : @Set.toFinset W Tbase.verts _ = {v₀} := by ext x; simp [Tbase]
      rw [heq, Finset.card_singleton]
    have hSc : S0.card = H.degree v₀ := H.card_neighborFinset_eq_degree v₀
    have h1' : T0.verts.toFinset.card = (@Set.toFinset W Tbase.verts _).card + S0.card := by convert h1
    omega
  have hL0 : (leafFinset T0).card = H.degree v₀ := by
    have heq : leafFinset T0 = S0 := by
      ext v; simp only [leafFinset, Finset.mem_filter, Set.mem_toFinset]
      constructor
      · rintro ⟨hv | hv, hdeg⟩
        · have hv0 : v = v₀ := hv; rw [hv0] at hdeg
          have hdeg' : T0.degree v₀ = 1 := by convert hdeg
          omega
        · exact hv
      · intro hv; exact ⟨Or.inr hv, addStarSub_degree_new H Tbase v₀ rfl S0 hS0_disj hS0_adj hv⟩
    rw [heq, H.card_neighborFinset_eq_degree]
  by_cases hsp0 : T0.IsSpanning
  · have hn_le : Fintype.card W ≤ H.degree v₀ + 1 := by
      have : T0.verts.toFinset = Finset.univ := by ext v; simp [hsp0 v]
      have hc := congrArg Finset.card this; rw [Finset.card_univ] at hc; omega
    exact ⟨T0, hsp0, hT0, by omega, Or.inr ⟨hn_le, by omega⟩⟩
  · have hPsi0 : (2 * (d : ℤ) - 1) ≤ kwPsi H T0 := by unfold kwPsi; omega
    have hmin_T0 : ∀ v : W, v ∉ T0.verts → 3 ≤ H.degree v := fun v hv =>
      hmin_out v (fun h => hv (Or.inl h)) (fun h => hv (Or.inr ((H.mem_neighborFinset v₀ v).mpr h)))
    obtain ⟨Tfin, hspfin, hTfin, hdeg_fin, hPsifin⟩ :=
      kw3_mono_from_T0 H hH T0 hT0 (by omega) v₀ (Or.inl rfl) (by omega) hmin_T0 (2 * (d : ℤ) - 1) hPsi0 hsp0
    exact ⟨Tfin, hspfin, hTfin, hdeg_fin, Or.inl (by omega)⟩

private lemma compCDS_k_of_induce_tree_any (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u : V) (huC : u ∉ C) (hC3 : 3 ≤ C.card)
    (T : Subgraph (G.induce ((insert u C : Finset V) : Set V)))
    (hTsp : T.IsSpanning) (hTtree : IsTree T.coe)
    {k : ℕ} (hkL : (2 ≤ T.degree ⟨u, Finset.mem_insert_self u C⟩ ∧ k ≤ (leafFinset T).card) ∨
      k + 1 ≤ (leafFinset T).card) :
    CompCDS_k G C u k := by
  let U := insert u C
  let T' : Subgraph G :=
    { verts := {x : V | x ∈ U}
      Adj := fun x y => ∃ (hx : x ∈ U) (hy : y ∈ U), T.Adj ⟨x, hx⟩ ⟨y, hy⟩
      adj_sub := fun ⟨_, _, hadj⟩ => T.adj_sub hadj
      edge_vert := fun ⟨hx, _, _⟩ => hx
      symm := ⟨fun _ _ ⟨hx, hy, hadj⟩ => ⟨hy, hx, T.adj_symm hadj⟩⟩ }
  have hT'verts : ∀ (inst : Fintype T'.verts), @Set.toFinset V T'.verts inst = U := fun _ => by
    ext x; simp [T']
  have huU : u ∈ U := Finset.mem_insert_self u C
  haveI : Nonempty T'.verts := ⟨⟨u, huU⟩⟩
  let iso : T.coe ≃g T'.coe :=
    { toFun := fun x => ⟨x.1.1, x.1.2⟩
      invFun := fun x => ⟨⟨x.1, x.2⟩, hTsp ⟨x.1, x.2⟩⟩
      left_inv := fun x => by ext; rfl
      right_inv := fun x => by ext; rfl
      map_rel_iff' := fun {x y} =>
        ⟨fun ⟨_, _, hadj⟩ => hadj, fun hadj => ⟨x.1.2, y.1.2, hadj⟩⟩ }
  have hT'tree : IsTree T'.coe := by
    refine ⟨?_, ?_⟩
    · exact SimpleGraph.Connected.mk fun x y => by
        obtain ⟨p⟩ := hTtree.connected (iso.symm x) (iso.symm y)
        exact ⟨by simpa using p.map iso.toHom⟩
    · intro x p hp
      have hp' : (p.map iso.symm.toHom).IsCycle := hp.map iso.symm.injective
      exact hTtree.isAcyclic _ hp'
  have hT'deg : ∀ x (hx : x ∈ U), ∀ (inst : Fintype (T'.neighborSet x)),
      @Subgraph.degree V G T' x inst = T.degree ⟨x, hx⟩ := fun x hx inst => by
    change @Fintype.card (T'.neighborSet x) inst = Fintype.card (T.neighborSet ⟨x, hx⟩)
    exact @Fintype.card_congr _ _ inst _
      { toFun := fun w => ⟨⟨w.1, w.2.2.1⟩, w.2.2.2⟩
        invFun := fun w => ⟨w.1.1, ⟨hx, w.1.2, w.2⟩⟩
        left_inv := fun w => by ext; rfl
        right_inv := fun w => by ext; rfl }
  have hLcard : (leafFinset T').card = (leafFinset T).card := by
    let f : ↥(U : Set V) → V := Subtype.val
    have himg : (leafFinset T).image f = leafFinset T' := by
      ext v; simp only [Finset.mem_image, leafFinset, Finset.mem_filter, Set.mem_toFinset, f]
      constructor
      · rintro ⟨⟨x, hx⟩, ⟨_, hdeg⟩, rfl⟩; exact ⟨hx, by rw [hT'deg x hx _]; exact hdeg⟩
      · rintro ⟨hv, hdeg⟩; exact ⟨⟨v, hv⟩, ⟨hTsp ⟨v, hv⟩, by rw [← hT'deg v hv _]; exact hdeg⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  have hUcard4 : 4 ≤ U.card := by
    rw [Finset.card_insert_of_notMem huC]; omega
  have hUdom : ∀ v ∈ U, ∃ d ∈ U \ leafFinset T', d ∈ closedN G v :=
    internal_dom_of_tree U T' (hT'verts _) hT'tree (by omega)
  have hIconn : IsConnectedSet G (U \ leafFinset T') := by
    have hIne : (U \ leafFinset T').Nonempty := by
      obtain ⟨d, hd, _⟩ := hUdom u huU; exact ⟨d, hd⟩
    exact internal_conn_of_tree T' U (hT'verts _) hT'tree hIne
  by_cases huL : u ∈ leafFinset T'
  · have hk1 : k + 1 ≤ (leafFinset T).card := by
      rcases hkL with ⟨h2, _⟩ | h
      · exfalso
        rw [leafFinset, Finset.mem_filter] at huL
        have hdeg1 := huL.2
        rw [hT'deg u huU _] at hdeg1; omega
      · exact h
    let E := C \ leafFinset T'
    have hE_eq : U \ leafFinset T' = E := by
      ext v; simp only [E, U, Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hvC, hvL⟩
        · exact absurd huL hvL
        · exact ⟨hvC, hvL⟩
      · rintro ⟨hvC, hvL⟩; exact ⟨Or.inr hvC, hvL⟩
    have hEconn_set : IsConnectedSet G E := hE_eq ▸ hIconn
    have hTu_deg1 : T.degree ⟨u, huU⟩ = 1 := by
      rw [leafFinset, Finset.mem_filter] at huL
      have h1 := huL.2
      rw [hT'deg u huU _] at h1
      exact h1
    have hux_ex : ∃ w ∈ E, G.Adj u w := by
      have hpos : 0 < Fintype.card (T.neighborSet ⟨u, huU⟩) := by
        change 0 < T.degree ⟨u, huU⟩; omega
      obtain ⟨w⟩ := Fintype.card_pos_iff.mp hpos
      have hwU : w.1.1 ∈ U := w.1.2
      have hwu : w.1.1 ≠ u := fun h => (T.adj_sub w.2).ne (Subtype.ext h.symm)
      have hwC : w.1.1 ∈ C := (Finset.mem_insert.mp hwU).resolve_left hwu
      have hw_notL : w.1.1 ∉ leafFinset T' := by
        intro hwL
        have hTverts_card3 : 3 ≤ T.verts.toFinset.card := by
          have heq : T.verts.toFinset = Finset.univ := by
            ext x; simp only [Set.mem_toFinset, Finset.mem_univ, iff_true]; exact hTsp x
          rw [heq, Finset.card_univ]; simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact le_trans (by omega) hUcard4
        have hw_deg2 := tree_neighbor_of_leaf_not_leaf (G.induce (U : Set V)) T hTtree
          (by convert hTverts_card3) hTu_deg1 w.2
        rw [leafFinset, Finset.mem_filter] at hwL
        have hw_deg1 : T.degree w.1 = 1 := by
          have h1 := hwL.2
          rw [hT'deg w.1.1 hwU _] at h1
          exact h1
        omega
      exact ⟨w.1.1, Finset.mem_sdiff.mpr ⟨hwC, hw_notL⟩, T.adj_sub w.2⟩
    obtain ⟨w, hwE, huw⟩ := hux_ex
    have hL_sub_U : leafFinset T' ⊆ U := fun v hv => by
      have := (Finset.mem_filter.mp hv).1; rwa [hT'verts _] at this
    have hL_card_sub : (leafFinset T' \ {u}).card + 1 = (leafFinset T').card := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr huL)
      rw [Finset.card_singleton] at this; exact this
    have hE_eq2 : E = C \ (leafFinset T' \ {u}) := by
      ext v; simp only [E, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨hvC, hvL⟩; exact ⟨hvC, fun h => hvL h.1⟩
      · rintro ⟨hvC, hvL⟩; exact ⟨hvC, fun h => hvL ⟨h, fun hvu => huC (hvu ▸ hvC)⟩⟩
    have hL'_sub_C : leafFinset T' \ {u} ⊆ C := fun v hv => by
      have h1 := (Finset.mem_sdiff.mp hv).1
      have h2 := (Finset.mem_sdiff.mp hv).2
      exact (Finset.mem_insert.mp (hL_sub_U h1)).resolve_left (fun h => h2 (Finset.mem_singleton.mpr h))
    have hEcard : E.card + k ≤ C.card := by
      have hsum := Finset.card_sdiff_add_card_eq_card hL'_sub_C
      have hsum' : E.card + (leafFinset T' \ {u}).card = C.card := by
        rw [hE_eq2]; exact hsum
      omega
    refine ⟨E, Finset.sdiff_subset, hEcard, isConnectedSet_insert_of_adj G hEconn_set hwE huw, fun v hvC => ?_⟩
    obtain ⟨d, hdU, hdcl⟩ := hUdom v (Finset.mem_insert_of_mem hvC)
    exact ⟨d, Finset.mem_insert_of_mem (hE_eq ▸ hdU), hdcl⟩
  · have hk_le : k ≤ (leafFinset T).card := by
      rcases hkL with ⟨_, h⟩ | h <;> omega
    have hL_sub_C : leafFinset T' ⊆ C := fun v hv => by
      have hv1 := (Finset.mem_filter.mp hv).1
      rw [hT'verts _] at hv1
      exact (Finset.mem_insert.mp hv1).resolve_left (fun h => huL (h ▸ hv))
    let E := C \ leafFinset T'
    have hEU_eq : insert u E = U \ leafFinset T' := by
      ext v; simp only [E, U, Finset.mem_insert, Finset.mem_sdiff]
      constructor
      · rintro (hvu | ⟨hvC, hvL⟩)
        · rw [hvu]; exact ⟨Or.inl rfl, huL⟩
        · exact ⟨Or.inr hvC, hvL⟩
      · rintro ⟨hvu | hvC, hvL⟩
        · exact Or.inl hvu
        · exact Or.inr ⟨hvC, hvL⟩
    have hEcard : E.card + k ≤ C.card := by
      have hsum := Finset.card_sdiff_add_card_eq_card hL_sub_C
      change E.card + (leafFinset T').card = C.card at hsum
      omega
    refine ⟨E, Finset.sdiff_subset, hEcard, hEU_eq ▸ hIconn, fun v hvC => ?_⟩
    obtain ⟨d, hdU, hdcl⟩ := hUdom v (Finset.mem_insert_of_mem hvC)
    exact ⟨d, hEU_eq ▸ hdU, hdcl⟩

private lemma kw3_Gprime_mono (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (u : V) (huC : u ∉ C1) (hC1conn : IsConnectedSet G C1)
    (hux : ∃ x ∈ C1, G.Adj u x)
    (hminC1 : ∀ v ∈ C1, 3 ≤ (G.neighborFinset v ∩ insert u C1).card)
    (hcases : C1.card = 9 ∨
      (C1.card = 8 ∧ 2 ≤ (G.neighborFinset u ∩ C1).card) ∨
      (C1.card = 7 ∧ 3 ≤ (G.neighborFinset u ∩ C1).card) ∨
      (C1.card = 6 ∧ 4 ≤ (G.neighborFinset u ∩ C1).card)) :
    CompCDS_k G C1 u 4 := by
  have hC1_3 : 3 ≤ C1.card := by rcases hcases with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  let U := insert u C1
  let H := G.induce (U : Set V)
  have hUconn : IsConnectedSet G U := isConnectedSet_insert_of_adj G hC1conn hux.choose_spec.1 hux.choose_spec.2
  have hHconn : H.Connected := induce_connected_of_isConnectedSet hUconn
  have hcardW : Fintype.card (U : Set V) = C1.card + 1 := by
    simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact Finset.card_insert_of_notMem huC
  have hHdeg : ∀ v : (U : Set V), H.degree v = (G.neighborFinset v.1 ∩ U).card :=
    induce_degree_eq_card_inter U
  have hHdeg_C1 : ∀ v : (U : Set V), v.1 ∈ C1 → 3 ≤ H.degree v := fun v hv => by
    rw [hHdeg]; exact hminC1 v.1 hv
  have hHdeg_u : H.degree ⟨u, Finset.mem_insert_self u C1⟩ = (G.neighborFinset u ∩ C1).card := by
    rw [hHdeg]
    congr 1; ext w
    simp only [Finset.mem_inter, U, Finset.mem_insert, G.mem_neighborFinset]
    exact ⟨fun ⟨hw, hwm⟩ => ⟨hw, hwm.resolve_left (fun h => G.loopless.irrefl u (h ▸ hw))⟩,
      fun ⟨hw, hwC⟩ => ⟨hw, Or.inr hwC⟩⟩
  by_cases hm9 : C1.card = 9
  · obtain ⟨v0, hv0C, huv0⟩ := hux
    have hv0U : v0 ∈ U := Finset.mem_insert_of_mem hv0C
    let r0 : (U : Set V) := ⟨v0, hv0U⟩
    have hd0 : 3 ≤ H.degree r0 := hHdeg_C1 r0 hv0C
    have hmin_out : ∀ v : (U : Set V), v ≠ r0 → ¬ H.Adj r0 v → 3 ≤ H.degree v :=
      fun v _ hnot => by
        by_cases hvu : v.1 = u
        · exfalso; apply hnot
          have hv_eq : v = ⟨u, Finset.mem_insert_self u C1⟩ := Subtype.ext hvu
          rw [hv_eq]; exact huv0.symm
        · exact hHdeg_C1 v ((Finset.mem_insert.mp v.2).resolve_left hvu)
    obtain ⟨T, hTsp, hTtree, _, hTbound⟩ := kw3_leaf_bound_root_tree' H hHconn r0 (d := 3) (by omega) hd0 hmin_out
    have hL5 : 5 ≤ (leafFinset T).card := by
      rw [hcardW, hm9] at hTbound
      rcases hTbound with h1 | ⟨h2, h3⟩ <;> omega
    exact compCDS_k_of_induce_tree_any G C1 u huC hC1_3 T hTsp hTtree (Or.inr hL5)
  · let rU : (U : Set V) := ⟨u, Finset.mem_insert_self u C1⟩
    have hmin_out : ∀ v : (U : Set V), v ≠ rU → ¬ H.Adj rU v → 3 ≤ H.degree v := fun v hvu _ =>
      hHdeg_C1 v ((Finset.mem_insert.mp v.2).resolve_left (fun h => hvu (Subtype.ext h)))
    rcases hcases with h9 | ⟨h8, hk⟩ | ⟨h7, hk⟩ | ⟨h6, hk⟩
    · exact absurd h9 hm9
    · obtain ⟨Tfin, hspfin, hTfin, hdeg_fin, hTb⟩ :=
        kw3_leaf_bound_root_tree' H hHconn rU (d := 2) (le_refl 2) (by rw [hHdeg_u]; omega) hmin_out
      have hL4 : 4 ≤ (leafFinset Tfin).card := by
        rw [hcardW, h8] at hTb
        rcases hTb with h1 | ⟨h2, h3⟩ <;> omega
      exact compCDS_k_of_induce_tree_any G C1 u huC hC1_3 Tfin hspfin hTfin (Or.inl ⟨hdeg_fin, hL4⟩)
    · obtain ⟨Tfin, hspfin, hTfin, hdeg_fin, hTb⟩ :=
        kw3_leaf_bound_root_tree' H hHconn rU (d := 3) (by omega) (by rw [hHdeg_u]; omega) hmin_out
      have hL4 : 4 ≤ (leafFinset Tfin).card := by
        rw [hcardW, h7] at hTb
        rcases hTb with h1 | ⟨h2, h3⟩ <;> omega
      exact compCDS_k_of_induce_tree_any G C1 u huC hC1_3 Tfin hspfin hTfin (Or.inl ⟨hdeg_fin, hL4⟩)
    · obtain ⟨Tfin, hspfin, hTfin, hdeg_fin, hTb⟩ :=
        kw3_leaf_bound_root_tree' H hHconn rU (d := 4) (by omega) (by rw [hHdeg_u]; omega) hmin_out
      have hL4 : 4 ≤ (leafFinset Tfin).card := by
        rw [hcardW, h6] at hTb
        rcases hTb with h1 | ⟨h2, h3⟩ <;> omega
      exact compCDS_k_of_induce_tree_any G C1 u huC hC1_3 Tfin hspfin hTfin (Or.inl ⟨hdeg_fin, hL4⟩)

/-! ### `kw3` Engines for `m0 = 1` (`C0 = {z}`, `G.degree z = 1`, `G.Adj u z`) -/

/-- Build a star `Subgraph G` centered at `r` with leaves `S`, then optionally attach `z` to `u`. -/
private lemma starSub_isTree (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) (S : Finset V) (hrS : r ∉ S) (hS_adj : ∀ w ∈ S, G.Adj r w) :
    let Tbase : Subgraph G :=
      { verts := {r}
        Adj := fun _ _ => False
        adj_sub := fun h => False.elim h
        edge_vert := fun h => False.elim h
        symm := ⟨fun _ _ h => False.elim h⟩ }
    IsTree (addStarSub Tbase r rfl S hS_adj).coe := by
  intro Tbase
  have hTbase : IsTree Tbase.coe := by
    haveI : Nonempty Tbase.verts := ⟨⟨r, rfl⟩⟩
    refine ⟨SimpleGraph.Connected.mk fun a b => ?_, fun _ p hp => ?_⟩
    · rw [Subtype.ext (a.2.trans b.2.symm)]
    · cases p with
      | nil => exact absurd hp.three_le_length (by simp)
      | cons hadj _ => exact False.elim hadj
  exact isTree_addStarSub G Tbase hTbase r rfl S (fun w hw hm => hrS ((hm : w = r) ▸ hw)) hS_adj

/-- `n = 13`, `C0 = {z}`, `G.degree z = 1`, `G.Adj u z` ⇒ `6 ≤ Ls G`. -/
private lemma kw3_m0_1_n13 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz1 : G.degree z = 1) (u : V) (huz : G.Adj u z) (hn13 : Fintype.card V = 13) :
    (6 : ℝ) ≤ Ls G := by
  have huz_ne : u ≠ z := huz.ne
  have hdu3 : 3 ≤ G.degree u := hrest u huz_ne
  let Tbase : Subgraph G :=
    { verts := {u}
      Adj := fun _ _ => False
      adj_sub := fun h => False.elim h
      edge_vert := fun h => False.elim h
      symm := ⟨fun _ _ h => False.elim h⟩ }
  let S := G.neighborFinset u
  have huS : u ∉ S := fun h => G.loopless.irrefl u ((G.mem_neighborFinset u u).mp h)
  have hS_adj : ∀ w ∈ S, G.Adj u w := fun w hw => (G.mem_neighborFinset u w).mp hw
  let T0 := addStarSub Tbase u rfl S hS_adj
  have hT0 : IsTree T0.coe := starSub_isTree G u S huS hS_adj
  have hS_disj : ∀ w ∈ S, w ∉ Tbase.verts := fun w hw hm => huS ((hm : w = u) ▸ hw)
  have hV0 : T0.verts.toFinset.card = G.degree u + 1 := by
    have h1 := card_verts_addStarSub G Tbase u rfl S hS_disj hS_adj
    have hb : (@Set.toFinset V Tbase.verts _).card = 1 := by
      have : (@Set.toFinset V Tbase.verts _) = {u} := by ext x; simp [Tbase]
      rw [this, Finset.card_singleton]
    have hSc : S.card = G.degree u := G.card_neighborFinset_eq_degree u
    have h1' : T0.verts.toFinset.card = (@Set.toFinset V Tbase.verts _).card + S.card := by convert h1
    omega
  have hL0 : (leafFinset T0).card = G.degree u := by
    have heq : leafFinset T0 = S := by
      ext v; simp only [leafFinset, Finset.mem_filter, Set.mem_toFinset]
      constructor
      · rintro ⟨hv | hv, hdeg⟩
        · have hvu : v = u := hv; rw [hvu] at hdeg
          have hdu : T0.degree u = S.card := by
            have hc := addStarSub_degree_center G Tbase u rfl S hS_disj hS_adj
            have hb0 : Tbase.degree u = 0 := by
              change Fintype.card (Tbase.neighborSet u) = 0
              rw [Fintype.card_eq_zero_iff]; exact ⟨fun x => False.elim x.2⟩
            have hc' : T0.degree u = Tbase.degree u + S.card := by convert hc
            omega
          rw [G.card_neighborFinset_eq_degree] at hdu; omega
        · exact hv
      · intro hv; exact ⟨Or.inr hv, addStarSub_degree_new G Tbase u rfl S hS_disj hS_adj hv⟩
    rw [heq, G.card_neighborFinset_eq_degree]
  have hzS : z ∈ S := (G.mem_neighborFinset u z).mpr huz
  have hz_dead : z ∈ deadLeafFinset T0 := by
    rw [deadLeafFinset, Finset.mem_filter, leafFinset, Finset.mem_filter, Set.mem_toFinset]
    refine ⟨⟨Or.inr hzS, addStarSub_degree_new G Tbase u rfl S hS_disj hS_adj hzS⟩, fun w hzw => ?_⟩
    have hwu : w = u := by
      rw [← G.card_neighborFinset_eq_degree] at hdz1
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hdz1
      have h1 : w ∈ ({a} : Finset V) := ha ▸ (G.mem_neighborFinset z w).mpr hzw
      have h2 : u ∈ ({a} : Finset V) := ha ▸ (G.mem_neighborFinset z u).mpr huz.symm
      rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]
    exact Or.inl hwu
  have hD0 : 1 ≤ (deadLeafFinset T0).card := Finset.card_pos.mpr ⟨z, hz_dead⟩
  by_cases hsp0 : T0.IsSpanning
  · have hVeq : T0.verts.toFinset.card = 13 := by
      have : T0.verts.toFinset = Finset.univ := by ext x; simp [hsp0 x]
      rw [this, Finset.card_univ, hn13]
    have hL6 : (6 : ℝ) ≤ ((leafFinset T0).card : ℝ) := by exact_mod_cast (by omega : 6 ≤ (leafFinset T0).card)
    exact hL6.trans (ls_ge_leaves_of_subtree G hConn T0 hT0)
  · have hz_in_T0 : z ∈ T0.verts := Or.inr hzS
    have hmin_out : ∀ v : V, v ∉ T0.verts → 3 ≤ G.degree v := fun v hv =>
      hrest v (fun h => hv (h ▸ hz_in_T0))
    have hPsi0 : (6 : ℤ) ≤ kwPsi G T0 := by unfold kwPsi; omega
    obtain ⟨L, hL, hbound⟩ := kw3_bound_of_T0 G hConn T0 hT0 (by omega) hmin_out 6 hPsi0 hsp0
    have hL6 : (6 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by rw [hn13] at hbound; omega : 6 ≤ L)
    exact hL6.trans hL

/-- High degree `u` with `G.Adj u z` closes `n = 12 (deg u ≥ 4)`, `n ≥ 10 (deg u ≥ 5)`,
`n ≥ 9 (deg u ≥ 6)` via `kw3_leaf_bound_root`. -/
private lemma kw3_m0_1_high_deg_u (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (u : V) (huz : G.Adj u z)
    (hcond : (12 ≤ Fintype.card V ∧ 4 ≤ G.degree u) ∨
             (10 ≤ Fintype.card V ∧ 5 ≤ G.degree u) ∨
             (9 ≤ Fintype.card V ∧ 6 ≤ G.degree u)) :
    (6 : ℝ) ≤ Ls G := by
  have hmin_out : ∀ v : V, v ≠ u → ¬ G.Adj u v → 3 ≤ G.degree v := fun v _ hnot =>
    hrest v (fun h => hnot (h ▸ huz))
  rcases hcond with ⟨hn, hdu⟩ | ⟨hn, hdu⟩ | ⟨hn, hdu⟩
  · obtain ⟨L, hL, h1 | ⟨h2, h3⟩⟩ := kw3_leaf_bound_root G hConn u (d := 4) (by omega) hdu hmin_out
    · have : 6 ≤ L := by omega
      exact (by exact_mod_cast this : (6 : ℝ) ≤ (L : ℝ)).trans hL
    · have : 6 ≤ L := by omega
      exact (by exact_mod_cast this : (6 : ℝ) ≤ (L : ℝ)).trans hL
  · obtain ⟨L, hL, h1 | ⟨h2, h3⟩⟩ := kw3_leaf_bound_root G hConn u (d := 5) (by omega) hdu hmin_out
    · have : 6 ≤ L := by omega
      exact (by exact_mod_cast this : (6 : ℝ) ≤ (L : ℝ)).trans hL
    · have : 6 ≤ L := by omega
      exact (by exact_mod_cast this : (6 : ℝ) ≤ (L : ℝ)).trans hL
  · obtain ⟨L, hL, h1 | ⟨h2, h3⟩⟩ := kw3_leaf_bound_root G hConn u (d := 6) (by omega) hdu hmin_out
    · have : 6 ≤ L := by omega
      exact (by exact_mod_cast this : (6 : ℝ) ≤ (L : ℝ)).trans hL
    · have : 6 ≤ L := by omega
      exact (by exact_mod_cast this : (6 : ℝ) ≤ (L : ℝ)).trans hL

private lemma degree_one_unique_nbr (G : SimpleGraph V) [DecidableRel G.Adj]
    {z u w : V} (hdz1 : G.degree z = 1) (hzu : G.Adj z u) (hzw : G.Adj z w) : w = u := by
  rw [← G.card_neighborFinset_eq_degree] at hdz1
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hdz1
  have h1 : w ∈ ({a} : Finset V) := ha ▸ (G.mem_neighborFinset z w).mpr hzw
  have h2 : u ∈ ({a} : Finset V) := ha ▸ (G.mem_neighborFinset z u).mpr hzu
  rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]

private lemma deadLeaf_z_of_u (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Subgraph G) {z u : V} (hdz1 : G.degree z = 1) (hzu : G.Adj z u)
    (hzL : z ∈ leafFinset T) (huT : u ∈ T.verts) : z ∈ deadLeafFinset T := by
  rw [deadLeafFinset, Finset.mem_filter]
  refine ⟨hzL, fun w hzw => ?_⟩
  rw [degree_one_unique_nbr G hdz1 hzu hzw]
  exact huT

/-- Helper: attach a single leaf `y` to `x ∈ T.verts` (`T.degree x = 1`), keeping leaf count constant. -/
private lemma attach_to_leaf_card_leaf (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Subgraph G) (x y : V) (hx : x ∈ T.verts) (hx_leaf : T.degree x = 1)
    (hy : y ∉ T.verts) (hy_adj : ∀ w ∈ ({y} : Finset V), G.Adj x w) :
    let T' := addStarSub T x hx {y} hy_adj
    T'.verts.toFinset.card = T.verts.toFinset.card + 1 ∧
    (leafFinset T').card = (leafFinset T).card ∧
    T'.degree y = 1 := by
  intro T'
  have hy_disj : ∀ w ∈ ({y} : Finset V), w ∉ T.verts := fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hy
  have hV := card_verts_addStarSub G T x hx {y} hy_disj hy_adj
  rw [Finset.card_singleton] at hV
  have hL := card_leaf_addStarSub_of_leaf G T x hx hx_leaf {y} (by simp) hy_disj hy_adj
  rw [Finset.card_singleton] at hL
  have hdeg := addStarSub_degree_new G T x hx {y} hy_disj hy_adj (Finset.mem_singleton_self y)
  have hV' : T'.verts.toFinset.card = T.verts.toFinset.card + 1 := by convert hV
  have hL' : (leafFinset T').card = (leafFinset T).card := by change (leafFinset T').card + 1 = (leafFinset T).card + 1 at hL; omega
  have hdeg' : T'.degree y = 1 := by convert hdeg
  exact ⟨hV', hL', hdeg'⟩

/-- `n ∈ {11, 12}`, `C0 = {z}`, `G.degree z = 1`, `G.Adj u z`, `v0 ∈ C1`, `5 ≤ G.degree v0`,
and `2 ≤ |(N(u) \ {z})|` ⇒ `6 ≤ Ls G`. -/
private lemma kw3_finish_T0 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (T0 : Subgraph G) (hT0 : IsTree T0.coe) (hV2 : 2 ≤ T0.verts.toFinset.card)
    (hzT0 : z ∈ T0.verts) (c : ℤ) (hc : c ≤ kwPsi G T0)
    (h21 : 21 ≤ (Fintype.card V : ℤ) + c + 2)
    (hsp_ok : T0.IsSpanning → 6 ≤ (leafFinset T0).card) : (6 : ℝ) ≤ Ls G := by
  by_cases hsp0 : T0.IsSpanning
  · exact (by exact_mod_cast hsp_ok hsp0 : (6 : ℝ) ≤ ((leafFinset T0).card : ℝ)).trans
      (ls_ge_leaves_of_subtree G hConn T0 hT0)
  · have hmin_out : ∀ v : V, v ∉ T0.verts → 3 ≤ G.degree v := fun v hv =>
      hrest v (fun h => hv (h ▸ hzT0))
    obtain ⟨L, hL, hbound⟩ := kw3_bound_of_T0 G hConn T0 hT0 hV2 hmin_out c hc hsp0
    have hL6 : 6 ≤ L := by omega
    exact (by exact_mod_cast hL6 : (6 : ℝ) ≤ (L : ℝ)).trans hL

private lemma kw3_m0_1_n11_n12_deg5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz1 : G.degree z = 1) (u : V) (huz : G.Adj u z)
    (hn11 : 11 ≤ Fintype.card V) (hn12 : Fintype.card V ≤ 12)
    (v0 : V) (hv0z : v0 ≠ z) (hv0u : v0 ≠ u) (hv0_deg5 : 5 ≤ G.degree v0) :
    (6 : ℝ) ≤ Ls G := by
  have hdu3 : 3 ≤ G.degree u := hrest u huz.ne
  have hNu_erase_card : 2 ≤ ((G.neighborFinset u).erase z).card := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u z).mpr huz), G.card_neighborFinset_eq_degree]
    omega
  let Tbase : Subgraph G :=
    { verts := {v0}
      Adj := fun _ _ => False
      adj_sub := fun h => False.elim h
      edge_vert := fun h => False.elim h
      symm := ⟨fun _ _ h => False.elim h⟩ }
  let S := G.neighborFinset v0
  have hv0S : v0 ∉ S := fun h => G.loopless.irrefl v0 ((G.mem_neighborFinset v0 v0).mp h)
  have hS_adj : ∀ w ∈ S, G.Adj v0 w := fun w hw => (G.mem_neighborFinset v0 w).mp hw
  have hS_disj : ∀ w ∈ S, w ∉ Tbase.verts := fun w hw hm => hv0S ((hm : w = v0) ▸ hw)
  let Tstar := addStarSub Tbase v0 rfl S hS_adj
  have hTstar : IsTree Tstar.coe := starSub_isTree G v0 S hv0S hS_adj
  have hVstar : Tstar.verts.toFinset.card = G.degree v0 + 1 := by
    have h1 := card_verts_addStarSub G Tbase v0 rfl S hS_disj hS_adj
    have hb : (@Set.toFinset V Tbase.verts _).card = 1 := by
      have : (@Set.toFinset V Tbase.verts _) = {v0} := by ext x; simp [Tbase]
      rw [this, Finset.card_singleton]
    have hSc : S.card = G.degree v0 := G.card_neighborFinset_eq_degree v0
    have h1' : Tstar.verts.toFinset.card = (@Set.toFinset V Tbase.verts _).card + S.card := by convert h1
    omega
  have hLstar_eq : leafFinset Tstar = S := by
    ext v; simp only [leafFinset, Finset.mem_filter, Set.mem_toFinset]
    constructor
    · rintro ⟨hv | hv, hdeg⟩
      · have hvv0 : v = v0 := hv; rw [hvv0] at hdeg
        have hdv0 : Tstar.degree v0 = S.card := by
          have hc := addStarSub_degree_center G Tbase v0 rfl S hS_disj hS_adj
          have hb0 : Tbase.degree v0 = 0 := by
            change Fintype.card (Tbase.neighborSet v0) = 0
            rw [Fintype.card_eq_zero_iff]; exact ⟨fun x => False.elim x.2⟩
          have hc' : Tstar.degree v0 = Tbase.degree v0 + S.card := by convert hc
          omega
        rw [G.card_neighborFinset_eq_degree] at hdv0; omega
      · exact hv
    · intro hv; exact ⟨Or.inr hv, addStarSub_degree_new G Tbase v0 rfl S hS_disj hS_adj hv⟩
  have hLstar : (leafFinset Tstar).card = G.degree v0 := by
    rw [hLstar_eq, G.card_neighborFinset_eq_degree]
  have hz_not_S : z ∉ S := fun h => hv0u (degree_one_unique_nbr G hdz1 huz.symm ((G.mem_neighborFinset v0 z).mp h).symm)
  have hz_not_star : z ∉ Tstar.verts := by
    rintro (hzv | h)
    · exact hv0z hzv.symm
    · exact hz_not_S h
  by_cases huv0 : G.Adj u v0
  · -- Case A: u ∈ S
    have huS : u ∈ S := (G.mem_neighborFinset v0 u).mpr huv0.symm
    have hu_star : u ∈ Tstar.verts := Or.inr huS
    have hu_leaf : Tstar.degree u = 1 := by
      have hm := hLstar_eq ▸ huS
      rw [leafFinset, Finset.mem_filter] at hm
      convert hm.2
    have hz_disj : ∀ w ∈ ({z} : Finset V), w ∉ Tstar.verts := fun w hw => by
      rw [Finset.mem_singleton.mp hw]; exact hz_not_star
    have hz_adj : ∀ w ∈ ({z} : Finset V), G.Adj u w := fun w hw => by
      rw [Finset.mem_singleton.mp hw]; exact huz
    let T0 := addStarSub Tstar u hu_star {z} hz_adj
    have hT0 := isTree_addStarSub G Tstar hTstar u hu_star {z} hz_disj hz_adj
    obtain ⟨hV0, hL0, hz_deg0⟩ := attach_to_leaf_card_leaf G Tstar u z hu_star hu_leaf hz_not_star hz_adj
    change T0.verts.toFinset.card = Tstar.verts.toFinset.card + 1 at hV0
    change (leafFinset T0).card = (leafFinset Tstar).card at hL0
    have hz_dead : z ∈ deadLeafFinset T0 :=
      deadLeaf_z_of_u G T0 hdz1 huz.symm
        (Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (Or.inr (Finset.mem_singleton_self z)), hz_deg0⟩)
        (Or.inl hu_star)
    have hD0 : 1 ≤ (deadLeafFinset T0).card := Finset.card_pos.mpr ⟨z, hz_dead⟩
    have hPsi0 : (9 : ℤ) ≤ kwPsi G T0 := by unfold kwPsi; omega
    exact kw3_finish_T0 G hConn z hrest T0 hT0 (by omega) (Or.inr (Finset.mem_singleton_self z)) 9 hPsi0 (by omega)
      (fun hsp => by
        have hVc : T0.verts.toFinset.card = Fintype.card V := by
          have heq : T0.verts.toFinset = Finset.univ := by ext w; simp [hsp w]
          rw [heq, Finset.card_univ]
        omega)
  · -- Case B: ¬ G.Adj u v0
    have hu_not_star : u ∉ Tstar.verts := by
      rintro (huv' | huS)
      · exact hv0u huv'.symm
      · exact huv0 ((G.mem_neighborFinset v0 u).mp huS).symm
    by_cases hux : ∃ x ∈ S, G.Adj u x
    · -- Subcase B1: u ~ x ∈ S
      obtain ⟨x, hxS, hux_adj⟩ := hux
      have hx_star : x ∈ Tstar.verts := Or.inr hxS
      have hx_leaf : Tstar.degree x = 1 := by
        have hm := hLstar_eq ▸ hxS
        rw [leafFinset, Finset.mem_filter] at hm
        convert hm.2
      have hu_disj : ∀ w ∈ ({u} : Finset V), w ∉ Tstar.verts := fun w hw => by
        rw [Finset.mem_singleton.mp hw]; exact hu_not_star
      have hu_adj : ∀ w ∈ ({u} : Finset V), G.Adj x w := fun w hw => by
        rw [Finset.mem_singleton.mp hw]; exact hux_adj.symm
      let T1 := addStarSub Tstar x hx_star {u} hu_adj
      have hT1 := isTree_addStarSub G Tstar hTstar x hx_star {u} hu_disj hu_adj
      obtain ⟨hV1, hL1, hu_leaf1⟩ := attach_to_leaf_card_leaf G Tstar x u hx_star hx_leaf hu_not_star hu_adj
      change T1.verts.toFinset.card = Tstar.verts.toFinset.card + 1 at hV1
      change (leafFinset T1).card = (leafFinset Tstar).card at hL1
      have hu_T1 : u ∈ T1.verts := Or.inr (Finset.mem_singleton_self u)
      have hz_not_T1 : z ∉ T1.verts := by
        rintro (hzs | hzu)
        · exact hz_not_star hzs
        · exact huz.ne.symm (Finset.mem_singleton.mp hzu)
      have hz_disj1 : ∀ w ∈ ({z} : Finset V), w ∉ T1.verts := fun w hw => by
        rw [Finset.mem_singleton.mp hw]; exact hz_not_T1
      have hz_adj1 : ∀ w ∈ ({z} : Finset V), G.Adj u w := fun w hw => by
        rw [Finset.mem_singleton.mp hw]; exact huz
      let T0 := addStarSub T1 u hu_T1 {z} hz_adj1
      have hT0 := isTree_addStarSub G T1 hT1 u hu_T1 {z} hz_disj1 hz_adj1
      obtain ⟨hV0, hL0, hz_deg0⟩ := attach_to_leaf_card_leaf G T1 u z hu_T1 hu_leaf1 hz_not_T1 hz_adj1
      change T0.verts.toFinset.card = T1.verts.toFinset.card + 1 at hV0
      change (leafFinset T0).card = (leafFinset T1).card at hL0
      have hz_dead : z ∈ deadLeafFinset T0 :=
        deadLeaf_z_of_u G T0 hdz1 huz.symm
          (Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (Or.inr (Finset.mem_singleton_self z)), hz_deg0⟩)
          (Or.inl hu_T1)
      have hD0 : 1 ≤ (deadLeafFinset T0).card := Finset.card_pos.mpr ⟨z, hz_dead⟩
      have hPsi0 : (8 : ℤ) ≤ kwPsi G T0 := by unfold kwPsi; omega
      exact kw3_finish_T0 G hConn z hrest T0 hT0 (by omega) (Or.inr (Finset.mem_singleton_self z)) 8 hPsi0 (by omega)
        (fun hsp => by
          have : T0.verts.toFinset.card = Fintype.card V := by
            have heq : T0.verts.toFinset = Finset.univ := by ext y; simp [hsp y]
            rw [heq, Finset.card_univ]
          omega)
    · -- Subcase B2: ∀ x ∈ S, ¬ G.Adj u x
      push Not at hux
      let NuR := (G.neighborFinset u).erase z
      have hNuR_ge2 : 2 ≤ NuR.card := hNu_erase_card
      let R := Finset.univ \ insert u (insert z (insert v0 S))
      have hNuR_sub : NuR ⊆ R := fun w hw => by
        have hne_z : w ≠ z := (Finset.mem_erase.mp hw).1
        have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_erase.mp hw).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
        intro hm; simp only [Finset.mem_insert] at hm
        rcases hm with rfl | rfl | rfl | hwS
        · exact G.loopless.irrefl w huw
        · exact hne_z rfl
        · exact huv0 huw
        · exact hux w hwS huw
      have hR_card : R.card + G.degree v0 + 3 = Fintype.card V := by
        have hsub : insert u (insert z (insert v0 S)) ⊆ Finset.univ := Finset.subset_univ _
        have h1 := Finset.card_sdiff_add_card_eq_card hsub
        have hz_not_v0S : z ∉ insert v0 S := by
          intro hm; simp only [Finset.mem_insert] at hm
          rcases hm with rfl | hzS
          · exact hv0z rfl
          · exact hz_not_S hzS
        have hu_not_zv0S : u ∉ insert z (insert v0 S) := by
          intro hm; simp only [Finset.mem_insert] at hm
          rcases hm with rfl | rfl | huS
          · exact huz.ne rfl
          · exact hv0u rfl
          · exact huv0 ((G.mem_neighborFinset v0 u).mp huS).symm
        rw [Finset.card_insert_of_notMem hu_not_zv0S, Finset.card_insert_of_notMem hz_not_v0S,
          Finset.card_insert_of_notMem hv0S, G.card_neighborFinset_eq_degree, Finset.card_univ] at h1
        change R.card + (G.degree v0 + 1 + 1 + 1) = Fintype.card V at h1
        omega
      have attach_y_u_zy2 : ∀ (y : V), y ∉ Tstar.verts → y ≠ u → y ≠ z →
          (∃ x ∈ S, G.Adj x y) → G.Adj u y →
          (∃ y2 ∈ NuR, y2 ≠ y) → (6 : ℝ) ≤ Ls G := by
        intro y hy_star hyu hyz ⟨x, hxS, hxy⟩ huy ⟨y2, hy2_mem, hy2_ne⟩
        have hy2_not_star : y2 ∉ Tstar.verts := by
          have h := hNuR_sub hy2_mem
          have h2 := (Finset.mem_sdiff.mp h).2
          intro hm; apply h2
          rcases hm with hvv0 | hwS
          · have h' : y2 = v0 := hvv0; rw [h']; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self v0 _))
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwS))
        have hy2_ne_u : y2 ≠ u := (G.mem_neighborFinset u y2).mp (Finset.mem_erase.mp hy2_mem).2 |>.ne.symm
        have hy2_ne_z : y2 ≠ z := (Finset.mem_erase.mp hy2_mem).1
        have huy2 : G.Adj u y2 := (G.mem_neighborFinset u y2).mp (Finset.mem_erase.mp hy2_mem).2
        have hx_star : x ∈ Tstar.verts := Or.inr hxS
        have hx_leaf : Tstar.degree x = 1 := by
          have hm := hLstar_eq ▸ hxS
          rw [leafFinset, Finset.mem_filter] at hm
          convert hm.2
        have hy_disj : ∀ w ∈ ({y} : Finset V), w ∉ Tstar.verts := fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hy_star
        have hy_adj : ∀ w ∈ ({y} : Finset V), G.Adj x w := fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hxy
        let T1 := addStarSub Tstar x hx_star {y} hy_adj
        have hT1 := isTree_addStarSub G Tstar hTstar x hx_star {y} hy_disj hy_adj
        obtain ⟨hV1, hL1, hy_leaf1⟩ := attach_to_leaf_card_leaf G Tstar x y hx_star hx_leaf hy_star hy_adj
        change T1.verts.toFinset.card = Tstar.verts.toFinset.card + 1 at hV1
        change (leafFinset T1).card = (leafFinset Tstar).card at hL1
        have hy_T1 : y ∈ T1.verts := Or.inr (Finset.mem_singleton_self y)
        have hu_not_T1 : u ∉ T1.verts := by
          rintro (h | h)
          · exact hu_not_star h
          · exact hyu (Finset.mem_singleton.mp h).symm
        have hu_disj1 : ∀ w ∈ ({u} : Finset V), w ∉ T1.verts := fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hu_not_T1
        have hu_adj1 : ∀ w ∈ ({u} : Finset V), G.Adj y w := fun w hw => by rw [Finset.mem_singleton.mp hw]; exact huy.symm
        let T2 := addStarSub T1 y hy_T1 {u} hu_adj1
        have hT2 := isTree_addStarSub G T1 hT1 y hy_T1 {u} hu_disj1 hu_adj1
        obtain ⟨hV2, hL2, hu_leaf2⟩ := attach_to_leaf_card_leaf G T1 y u hy_T1 hy_leaf1 hu_not_T1 hu_adj1
        change T2.verts.toFinset.card = T1.verts.toFinset.card + 1 at hV2
        change (leafFinset T2).card = (leafFinset T1).card at hL2
        have hu_T2 : u ∈ T2.verts := Or.inr (Finset.mem_singleton_self u)
        let Sz : Finset V := {z, y2}
        have hSz_disj : ∀ w ∈ Sz, w ∉ T2.verts := fun w hw hm => by
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · rcases hm with (hzs | hzy) | hzu
            · exact hz_not_star hzs
            · exact hyz (Finset.mem_singleton.mp hzy).symm
            · exact huz.ne.symm (Finset.mem_singleton.mp hzu)
          · rw [Finset.mem_singleton.mp hw'] at hm
            rcases hm with (hs | hy2) | hzu
            · exact hy2_not_star hs
            · exact hy2_ne (Finset.mem_singleton.mp hy2)
            · exact hy2_ne_u (Finset.mem_singleton.mp hzu)
        have hSz_adj : ∀ w ∈ Sz, G.Adj u w := fun w hw => by
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact huz
          · rw [Finset.mem_singleton.mp hw']; exact huy2
        let T0 := addStarSub T2 u hu_T2 Sz hSz_adj
        have hT0 := isTree_addStarSub G T2 hT2 u hu_T2 Sz hSz_disj hSz_adj
        have hV0 : T0.verts.toFinset.card = G.degree v0 + 5 := by
          have h1 := card_verts_addStarSub G T2 u hu_T2 Sz hSz_disj hSz_adj
          rw [Finset.card_pair hy2_ne_z.symm] at h1
          have h1' : T0.verts.toFinset.card = T2.verts.toFinset.card + 2 := by convert h1
          omega
        have hL0 : (leafFinset T0).card = G.degree v0 + 1 := by
          have h1 := card_leaf_addStarSub_of_leaf G T2 u hu_T2 hu_leaf2 Sz (by rw [Finset.card_pair hy2_ne_z.symm]; omega) hSz_disj hSz_adj
          rw [Finset.card_pair hy2_ne_z.symm] at h1
          change (leafFinset T0).card + 1 = (leafFinset T2).card + 2 at h1
          omega
        have hz_dead : z ∈ deadLeafFinset T0 :=
          deadLeaf_z_of_u G T0 hdz1 huz.symm
            (Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (Or.inr (Finset.mem_insert_self z _)),
              addStarSub_degree_new G T2 u hu_T2 Sz hSz_disj hSz_adj (Finset.mem_insert_self z _)⟩)
            (Or.inl hu_T2)
        have hD0 : 1 ≤ (deadLeafFinset T0).card := Finset.card_pos.mpr ⟨z, hz_dead⟩
        have hPsi0 : (9 : ℤ) ≤ kwPsi G T0 := by unfold kwPsi; omega
        exact kw3_finish_T0 G hConn z hrest T0 hT0 (by omega) (Or.inr (Finset.mem_insert_self z _)) 9 hPsi0 (by omega)
          (fun hsp => by
            have : T0.verts.toFinset.card = Fintype.card V := by
              have heq : T0.verts.toFinset = Finset.univ := by ext w; simp [hsp w]
              rw [heq, Finset.card_univ]
            omega)
      by_cases hNuR_to_S : ∃ y ∈ NuR, ∃ x ∈ S, G.Adj x y
      · obtain ⟨y, hy_mem, x, hxS, hxy⟩ := hNuR_to_S
        have hy_R := hNuR_sub hy_mem
        have hy_not_star : y ∉ Tstar.verts := fun hm =>
          (Finset.mem_sdiff.mp hy_R).2 (by
            rcases hm with hvv0 | hwS
            · have h' : y = v0 := hvv0; rw [h']; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self v0 _))
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwS)))
        have hyu : y ≠ u := fun h => (Finset.mem_sdiff.mp hy_R).2 (by rw [h]; exact Finset.mem_insert_self u _)
        have hyz : y ≠ z := (Finset.mem_erase.mp hy_mem).1
        have huy : G.Adj u y := (G.mem_neighborFinset u y).mp (Finset.mem_erase.mp hy_mem).2
        obtain ⟨y2, hy2_mem⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hy_mem]; omega : 0 < (NuR.erase y).card)
        exact attach_y_u_zy2 y hy_not_star hyu hyz ⟨x, hxS, hxy⟩ huy
          ⟨y2, (Finset.mem_erase.mp hy2_mem).2, (Finset.mem_erase.mp hy2_mem).1⟩
      · -- No edge between NuR and S! So R' = R \ NuR connects S and NuR
        push Not at hNuR_to_S
        let R' := R \ NuR
        have hR'_card : R'.card + NuR.card = R.card := Finset.card_sdiff_add_card_eq_card hNuR_sub
        have hUconn : IsConnectedSet G (Finset.univ : Finset V) :=
          ⟨⟨v0, Finset.mem_univ v0⟩, fun a _ b _ => by
            obtain ⟨p⟩ := hConn a b; exact ⟨p, fun w _ => Finset.mem_univ w⟩⟩
        have hS_to_R' : ∃ x ∈ S, ∃ y3 ∈ R', G.Adj x y3 := by
          have hne_done : insert v0 S ≠ Finset.univ := fun heq => by
            obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < NuR.card)
            have hwR := hNuR_sub hw
            exact (Finset.mem_sdiff.mp hwR).2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (heq ▸ Finset.mem_univ w)))
          obtain ⟨x, hxA, y3, _, hy3A, hxy3⟩ :=
            exists_edge_leaving_set G hUconn (Finset.subset_univ _) ⟨v0, Finset.mem_insert_self v0 S⟩ hne_done
          have hxS : x ∈ S := (Finset.mem_insert.mp hxA).resolve_left fun h => by
            subst h; exact hy3A (Finset.mem_insert_of_mem ((G.mem_neighborFinset x y3).mpr hxy3))
          have hy3_ne_u : y3 ≠ u := fun h => hux x hxS (h ▸ hxy3).symm
          have hy3_ne_z : y3 ≠ z := fun h => by
            subst h
            have hxu : x = u := degree_one_unique_nbr G hdz1 huz.symm hxy3.symm
            exact huv0 ((G.mem_neighborFinset v0 u).mp (hxu ▸ hxS)).symm
          have hy3_R : y3 ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y3, by
            intro hm; simp only [Finset.mem_insert] at hm
            rcases hm with h1 | h2 | h3 | hy3S
            · exact hy3_ne_u h1
            · exact hy3_ne_z h2
            · rw [h3] at hy3A; exact hy3A (Finset.mem_insert_self v0 _)
            · exact hy3A (Finset.mem_insert_of_mem hy3S)⟩
          have hy3_not_NuR : y3 ∉ NuR := fun h => hNuR_to_S y3 h x hxS hxy3
          exact ⟨x, hxS, y3, Finset.mem_sdiff.mpr ⟨hy3_R, hy3_not_NuR⟩, hxy3⟩
        have hNuR_to_R' : ∃ y1 ∈ NuR, ∃ y4 ∈ R', G.Adj y1 y4 := by
          let A := insert u (insert z NuR)
          have hAne : A.Nonempty := ⟨u, Finset.mem_insert_self u _⟩
          have hAdone : A ≠ Finset.univ := fun heq => by
            have hv0A : v0 ∈ A := heq ▸ Finset.mem_univ v0
            rcases Finset.mem_insert.mp hv0A with rfl | hv0'
            · exact hv0u rfl
            · rcases Finset.mem_insert.mp hv0' with rfl | hv0NuR
              · exact hv0z rfl
              · exact (Finset.mem_sdiff.mp (hNuR_sub hv0NuR)).2
                  (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self v0 S)))
          obtain ⟨y1, hy1A, y4, _, hy4A, hy14⟩ :=
            exists_edge_leaving_set G hUconn (Finset.subset_univ _) hAne hAdone
          have hy1_NuR : y1 ∈ NuR := by
            rcases Finset.mem_insert.mp hy1A with rfl | hy1'
            · exfalso; apply hy4A
              by_cases hy4z : y4 = z
              · rw [hy4z]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self z _)
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hy4z, (G.mem_neighborFinset y1 y4).mpr hy14⟩))
            · rcases Finset.mem_insert.mp hy1' with rfl | hy1''
              · exfalso; apply hy4A
                have hy4u : y4 = u := degree_one_unique_nbr G hdz1 huz.symm hy14
                rw [hy4u]; exact Finset.mem_insert_self u _
              · exact hy1''
          have hy4_R : y4 ∈ R := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ y4, ?_⟩
            intro hm; simp only [Finset.mem_insert] at hm
            rcases hm with h1 | h2 | h3 | hy4S
            · rw [h1] at hy4A; exact hy4A (Finset.mem_insert_self u _)
            · rw [h2] at hy4A; exact hy4A (Finset.mem_insert_of_mem (Finset.mem_insert_self z _))
            · exact (Finset.mem_sdiff.mp (hNuR_sub hy1_NuR)).2
                (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((G.mem_neighborFinset v0 y1).mpr (h3 ▸ hy14.symm)))))
            · exact hNuR_to_S y1 hy1_NuR y4 hy4S hy14.symm
          have hy4_not_NuR : y4 ∉ NuR := fun h => hy4A (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
          exact ⟨y1, hy1_NuR, y4, Finset.mem_sdiff.mpr ⟨hy4_R, hy4_not_NuR⟩, hy14⟩
        obtain ⟨x, hxS, y3, hy3R', hxy3⟩ := hS_to_R'
        obtain ⟨y1, hy1NuR, y4, hy4R', hy14⟩ := hNuR_to_R'
        have attach_p2_close : ∀ (y : V), y ∈ R' → ∀ x0 ∈ S, G.Adj x0 y →
            ∀ y0 ∈ NuR, G.Adj y y0 → (6 : ℝ) ≤ Ls G := by
          intro y hyR' x0 hx0S hx0y y0 hy0NuR hyy0
          have hyR := (Finset.mem_sdiff.mp hyR').1
          have hy0R := hNuR_sub hy0NuR
          have hy_not_star : y ∉ Tstar.verts := fun hm =>
            (Finset.mem_sdiff.mp hyR).2 (by
              rcases hm with hvv0 | hwS
              · have h' : y = v0 := hvv0; rw [h']; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self v0 _))
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwS)))
          have hy0_not_star : y0 ∉ Tstar.verts := fun hm =>
            (Finset.mem_sdiff.mp hy0R).2 (by
              rcases hm with hvv0 | hwS
              · have h' : y0 = v0 := hvv0; rw [h']; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self v0 _))
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwS)))
          have hy0_ne_y : y0 ≠ y := fun h => (Finset.mem_sdiff.mp hyR').2 (h ▸ hy0NuR)
          have hyu : y ≠ u := fun h => (Finset.mem_sdiff.mp hyR).2 (by rw [h]; exact Finset.mem_insert_self u _)
          have hyz : y ≠ z := fun h => (Finset.mem_sdiff.mp hyR).2 (Finset.mem_insert_of_mem (by rw [h]; exact Finset.mem_insert_self z _))
          have hy0u : y0 ≠ u := fun h => (Finset.mem_sdiff.mp hy0R).2 (by rw [h]; exact Finset.mem_insert_self u _)
          have hy0z : y0 ≠ z := (Finset.mem_erase.mp hy0NuR).1
          have huy0 : G.Adj u y0 := (G.mem_neighborFinset u y0).mp (Finset.mem_erase.mp hy0NuR).2
          obtain ⟨y2, hy2_mem⟩ := Finset.card_pos.mp (by
            rw [Finset.card_erase_of_mem hy0NuR]; omega : 0 < (NuR.erase y0).card)
          have hy2_ne_y0 : y2 ≠ y0 := (Finset.mem_erase.mp hy2_mem).1
          have hy2NuR := (Finset.mem_erase.mp hy2_mem).2
          have hy2R := hNuR_sub hy2NuR
          have hy2_not_star : y2 ∉ Tstar.verts := fun hm =>
            (Finset.mem_sdiff.mp hy2R).2 (by
              rcases hm with hvv0 | hwS
              · have h' : y2 = v0 := hvv0; rw [h']; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self v0 _))
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwS)))
          have hy2_ne_y : y2 ≠ y := fun h => (Finset.mem_sdiff.mp hyR').2 (h ▸ hy2NuR)
          have hy2u : y2 ≠ u := fun h => (Finset.mem_sdiff.mp hy2R).2 (by rw [h]; exact Finset.mem_insert_self u _)
          have hy2z : y2 ≠ z := (Finset.mem_erase.mp hy2NuR).1
          have huy2 : G.Adj u y2 := (G.mem_neighborFinset u y2).mp (Finset.mem_erase.mp hy2NuR).2
          have hx0_star : x0 ∈ Tstar.verts := Or.inr hx0S
          have hx0_leaf : Tstar.degree x0 = 1 := by
            have hm := hLstar_eq ▸ hx0S
            rw [leafFinset, Finset.mem_filter] at hm
            convert hm.2
          have hy_disj : ∀ w ∈ ({y} : Finset V), w ∉ Tstar.verts := fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hy_not_star
          have hy_adj : ∀ w ∈ ({y} : Finset V), G.Adj x0 w := fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hx0y
          let T1 := addStarSub Tstar x0 hx0_star {y} hy_adj
          have hT1 := isTree_addStarSub G Tstar hTstar x0 hx0_star {y} hy_disj hy_adj
          obtain ⟨hV1, hL1, hy_leaf1⟩ := attach_to_leaf_card_leaf G Tstar x0 y hx0_star hx0_leaf hy_not_star hy_adj
          change T1.verts.toFinset.card = Tstar.verts.toFinset.card + 1 at hV1
          change (leafFinset T1).card = (leafFinset Tstar).card at hL1
          have hy_T1 : y ∈ T1.verts := Or.inr (Finset.mem_singleton_self y)
          have hy0_not_T1 : y0 ∉ T1.verts := by
            rintro (h | h)
            · exact hy0_not_star h
            · exact hy0_ne_y (Finset.mem_singleton.mp h)
          have hy0_disj1 : ∀ w ∈ ({y0} : Finset V), w ∉ T1.verts := fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hy0_not_T1
          have hy0_adj1 : ∀ w ∈ ({y0} : Finset V), G.Adj y w := fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hyy0
          let T2 := addStarSub T1 y hy_T1 {y0} hy0_adj1
          have hT2 := isTree_addStarSub G T1 hT1 y hy_T1 {y0} hy0_disj1 hy0_adj1
          obtain ⟨hV2, hL2, hy0_leaf2⟩ := attach_to_leaf_card_leaf G T1 y y0 hy_T1 hy_leaf1 hy0_not_T1 hy0_adj1
          change T2.verts.toFinset.card = T1.verts.toFinset.card + 1 at hV2
          change (leafFinset T2).card = (leafFinset T1).card at hL2
          have hy0_T2 : y0 ∈ T2.verts := Or.inr (Finset.mem_singleton_self y0)
          have hu_not_T2 : u ∉ T2.verts := by
            rintro ((h | h) | h)
            · exact hu_not_star h
            · exact hyu (Finset.mem_singleton.mp h).symm
            · exact hy0u (Finset.mem_singleton.mp h).symm
          have hu_disj2 : ∀ w ∈ ({u} : Finset V), w ∉ T2.verts := fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hu_not_T2
          have hu_adj2 : ∀ w ∈ ({u} : Finset V), G.Adj y0 w := fun w hw => by rw [Finset.mem_singleton.mp hw]; exact huy0.symm
          let T3 := addStarSub T2 y0 hy0_T2 {u} hu_adj2
          have hT3 := isTree_addStarSub G T2 hT2 y0 hy0_T2 {u} hu_disj2 hu_adj2
          obtain ⟨hV3, hL3, hu_leaf3⟩ := attach_to_leaf_card_leaf G T2 y0 u hy0_T2 hy0_leaf2 hu_not_T2 hu_adj2
          change T3.verts.toFinset.card = T2.verts.toFinset.card + 1 at hV3
          change (leafFinset T3).card = (leafFinset T2).card at hL3
          have hu_T3 : u ∈ T3.verts := Or.inr (Finset.mem_singleton_self u)
          let Sz : Finset V := {z, y2}
          have hSz_disj : ∀ w ∈ Sz, w ∉ T3.verts := fun w hw hm => by
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · rcases hm with (((h | h) | h) | h)
              · exact hz_not_star h
              · exact hyz (Finset.mem_singleton.mp h).symm
              · exact hy0z (Finset.mem_singleton.mp h).symm
              · exact huz.ne.symm (Finset.mem_singleton.mp h)
            · rw [Finset.mem_singleton.mp hw'] at hm
              rcases hm with (((h | h) | h) | h)
              · exact hy2_not_star h
              · exact hy2_ne_y (Finset.mem_singleton.mp h)
              · exact hy2_ne_y0 (Finset.mem_singleton.mp h)
              · exact hy2u (Finset.mem_singleton.mp h)
          have hSz_adj : ∀ w ∈ Sz, G.Adj u w := fun w hw => by
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact huz
            · rw [Finset.mem_singleton.mp hw']; exact huy2
          let T0 := addStarSub T3 u hu_T3 Sz hSz_adj
          have hT0 := isTree_addStarSub G T3 hT3 u hu_T3 Sz hSz_disj hSz_adj
          have hV0 : T0.verts.toFinset.card = G.degree v0 + 6 := by
            have h1 := card_verts_addStarSub G T3 u hu_T3 Sz hSz_disj hSz_adj
            rw [Finset.card_pair hy2z.symm] at h1
            have h1' : T0.verts.toFinset.card = T3.verts.toFinset.card + 2 := by convert h1
            omega
          have hL0 : (leafFinset T0).card = G.degree v0 + 1 := by
            have h1 := card_leaf_addStarSub_of_leaf G T3 u hu_T3 hu_leaf3 Sz (by rw [Finset.card_pair hy2z.symm]; omega) hSz_disj hSz_adj
            rw [Finset.card_pair hy2z.symm] at h1
            change (leafFinset T0).card + 1 = (leafFinset T3).card + 2 at h1
            omega
          have hz_dead : z ∈ deadLeafFinset T0 :=
            deadLeaf_z_of_u G T0 hdz1 huz.symm
              (Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (Or.inr (Finset.mem_insert_self z _)),
                addStarSub_degree_new G T3 u hu_T3 Sz hSz_disj hSz_adj (Finset.mem_insert_self z _)⟩)
              (Or.inl hu_T3)
          have hD0 : 1 ≤ (deadLeafFinset T0).card := Finset.card_pos.mpr ⟨z, hz_dead⟩
          have hPsi0 : (8 : ℤ) ≤ kwPsi G T0 := by unfold kwPsi; omega
          exact kw3_finish_T0 G hConn z hrest T0 hT0 (by omega) (Or.inr (Finset.mem_insert_self z _)) 8 hPsi0 (by omega)
            (fun hsp => by
              have : T0.verts.toFinset.card = Fintype.card V := by
                have heq : T0.verts.toFinset = Finset.univ := by ext w; simp [hsp w]
                rw [heq, Finset.card_univ]
              omega)
        by_cases hy34 : y3 = y4
        · exact attach_p2_close y3 hy3R' x hxS hxy3 y1 hy1NuR (hy34 ▸ hy14.symm)
        · -- y3 ≠ y4 ⇒ R'.card = 2, n = 12, deg v0 = 5, NuR.card = 2
          have h2R' : 2 ≤ R'.card := Finset.one_lt_card.mpr ⟨y3, hy3R', y4, hy4R', hy34⟩
          have hR'2 : R'.card = 2 := by omega
          by_cases hy4S : ∃ x' ∈ S, G.Adj x' y4
          · obtain ⟨x', hx'S, hx'y4⟩ := hy4S
            exact attach_p2_close y4 hy4R' x' hx'S hx'y4 y1 hy1NuR hy14.symm
          · push Not at hy4S
            by_cases hy3_y4 : G.Adj y3 y4
            · have hy3R := (Finset.mem_sdiff.mp hy3R').1
              have hy4R := (Finset.mem_sdiff.mp hy4R').1
              have hy1R := hNuR_sub hy1NuR
              have hy3_not_star : y3 ∉ Tstar.verts := fun hm =>
                (Finset.mem_sdiff.mp hy3R).2 (by
                  rcases hm with hvv0 | hwS
                  · have h' : y3 = v0 := hvv0; rw [h']; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self v0 _))
                  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwS)))
              have hy4_not_star : y4 ∉ Tstar.verts := fun hm =>
                (Finset.mem_sdiff.mp hy4R).2 (by
                  rcases hm with hvv0 | hwS
                  · have h' : y4 = v0 := hvv0; rw [h']; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self v0 _))
                  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwS)))
              have hy1_not_star : y1 ∉ Tstar.verts := fun hm =>
                (Finset.mem_sdiff.mp hy1R).2 (by
                  rcases hm with hvv0 | hwS
                  · have h' : y1 = v0 := hvv0; rw [h']; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self v0 _))
                  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwS)))
              have hy1_ne_y3 : y1 ≠ y3 := fun h => (Finset.mem_sdiff.mp hy3R').2 (h ▸ hy1NuR)
              have hy1_ne_y4 : y1 ≠ y4 := fun h => (Finset.mem_sdiff.mp hy4R').2 (h ▸ hy1NuR)
              have hy3u : y3 ≠ u := fun h => (Finset.mem_sdiff.mp hy3R).2 (by rw [h]; exact Finset.mem_insert_self u _)
              have hy4u : y4 ≠ u := fun h => (Finset.mem_sdiff.mp hy4R).2 (by rw [h]; exact Finset.mem_insert_self u _)
              have hy1u : y1 ≠ u := fun h => (Finset.mem_sdiff.mp hy1R).2 (by rw [h]; exact Finset.mem_insert_self u _)
              have hy3z : y3 ≠ z := fun h => (Finset.mem_sdiff.mp hy3R).2 (Finset.mem_insert_of_mem (by rw [h]; exact Finset.mem_insert_self z _))
              have hy4z : y4 ≠ z := fun h => (Finset.mem_sdiff.mp hy4R).2 (Finset.mem_insert_of_mem (by rw [h]; exact Finset.mem_insert_self z _))
              have hy1z : y1 ≠ z := (Finset.mem_erase.mp hy1NuR).1
              have huy1 : G.Adj u y1 := (G.mem_neighborFinset u y1).mp (Finset.mem_erase.mp hy1NuR).2
              obtain ⟨y2, hy2_mem⟩ := Finset.card_pos.mp (by
                rw [Finset.card_erase_of_mem hy1NuR]; omega : 0 < (NuR.erase y1).card)
              have hy2_ne_y1 : y2 ≠ y1 := (Finset.mem_erase.mp hy2_mem).1
              have hy2NuR := (Finset.mem_erase.mp hy2_mem).2
              have hy2R := hNuR_sub hy2NuR
              have hy2_not_star : y2 ∉ Tstar.verts := fun hm =>
                (Finset.mem_sdiff.mp hy2R).2 (by
                  rcases hm with hvv0 | hwS
                  · have h' : y2 = v0 := hvv0; rw [h']; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self v0 _))
                  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwS)))
              have hy2_ne_y3 : y2 ≠ y3 := fun h => (Finset.mem_sdiff.mp hy3R').2 (h ▸ hy2NuR)
              have hy2_ne_y4 : y2 ≠ y4 := fun h => (Finset.mem_sdiff.mp hy4R').2 (h ▸ hy2NuR)
              have hy2u : y2 ≠ u := fun h => (Finset.mem_sdiff.mp hy2R).2 (by rw [h]; exact Finset.mem_insert_self u _)
              have hy2z : y2 ≠ z := (Finset.mem_erase.mp hy2NuR).1
              have huy2 : G.Adj u y2 := (G.mem_neighborFinset u y2).mp (Finset.mem_erase.mp hy2NuR).2
              have hx_star : x ∈ Tstar.verts := Or.inr hxS
              have hx_leaf : Tstar.degree x = 1 := by
                have hm := hLstar_eq ▸ hxS
                rw [leafFinset, Finset.mem_filter] at hm
                convert hm.2
              let T1 := addStarSub Tstar x hx_star {y3} (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hxy3)
              have hT1 := isTree_addStarSub G Tstar hTstar x hx_star {y3}
                (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hy3_not_star)
                (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hxy3)
              obtain ⟨_, hL1, hy3_leaf1⟩ := attach_to_leaf_card_leaf G Tstar x y3 hx_star hx_leaf hy3_not_star _
              change (leafFinset T1).card = (leafFinset Tstar).card at hL1
              have hy3_T1 : y3 ∈ T1.verts := Or.inr (Finset.mem_singleton_self y3)
              have hy4_not_T1 : y4 ∉ T1.verts := by
                rintro (h | h)
                · exact hy4_not_star h
                · exact hy34 (Finset.mem_singleton.mp h).symm
              let T2 := addStarSub T1 y3 hy3_T1 {y4} (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hy3_y4)
              have hT2 := isTree_addStarSub G T1 hT1 y3 hy3_T1 {y4}
                (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hy4_not_T1)
                (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hy3_y4)
              obtain ⟨_, hL2, hy4_leaf2⟩ := attach_to_leaf_card_leaf G T1 y3 y4 hy3_T1 hy3_leaf1 hy4_not_T1 _
              change (leafFinset T2).card = (leafFinset T1).card at hL2
              have hy4_T2 : y4 ∈ T2.verts := Or.inr (Finset.mem_singleton_self y4)
              have hy1_not_T2 : y1 ∉ T2.verts := by
                rintro ((h | h) | h)
                · exact hy1_not_star h
                · exact hy1_ne_y3 (Finset.mem_singleton.mp h)
                · exact hy1_ne_y4 (Finset.mem_singleton.mp h)
              let T3 := addStarSub T2 y4 hy4_T2 {y1} (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hy14.symm)
              have hT3 := isTree_addStarSub G T2 hT2 y4 hy4_T2 {y1}
                (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hy1_not_T2)
                (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hy14.symm)
              obtain ⟨_, hL3, hy1_leaf3⟩ := attach_to_leaf_card_leaf G T2 y4 y1 hy4_T2 hy4_leaf2 hy1_not_T2 _
              change (leafFinset T3).card = (leafFinset T2).card at hL3
              have hy1_T3 : y1 ∈ T3.verts := Or.inr (Finset.mem_singleton_self y1)
              have hu_not_T3 : u ∉ T3.verts := by
                rintro (((h | h) | h) | h)
                · exact hu_not_star h
                · exact hy3u (Finset.mem_singleton.mp h).symm
                · exact hy4u (Finset.mem_singleton.mp h).symm
                · exact hy1u (Finset.mem_singleton.mp h).symm
              let T4 := addStarSub T3 y1 hy1_T3 {u} (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact huy1.symm)
              have hT4 := isTree_addStarSub G T3 hT3 y1 hy1_T3 {u}
                (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hu_not_T3)
                (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact huy1.symm)
              obtain ⟨_, hL4, hu_leaf4⟩ := attach_to_leaf_card_leaf G T3 y1 u hy1_T3 hy1_leaf3 hu_not_T3 _
              change (leafFinset T4).card = (leafFinset T3).card at hL4
              have hu_T4 : u ∈ T4.verts := Or.inr (Finset.mem_singleton_self u)
              let Sz : Finset V := {z, y2}
              have hSz_disj : ∀ w ∈ Sz, w ∉ T4.verts := fun w hw hm => by
                rcases Finset.mem_insert.mp hw with rfl | hw'
                · rcases hm with ((((h | h) | h) | h) | h)
                  · exact hz_not_star h
                  · exact hy3z (Finset.mem_singleton.mp h).symm
                  · exact hy4z (Finset.mem_singleton.mp h).symm
                  · exact hy1z (Finset.mem_singleton.mp h).symm
                  · exact huz.ne.symm (Finset.mem_singleton.mp h)
                · rw [Finset.mem_singleton.mp hw'] at hm
                  rcases hm with ((((h | h) | h) | h) | h)
                  · exact hy2_not_star h
                  · exact hy2_ne_y3 (Finset.mem_singleton.mp h)
                  · exact hy2_ne_y4 (Finset.mem_singleton.mp h)
                  · exact hy2_ne_y1 (Finset.mem_singleton.mp h)
                  · exact hy2u (Finset.mem_singleton.mp h)
              have hSz_adj : ∀ w ∈ Sz, G.Adj u w := fun w hw => by
                rcases Finset.mem_insert.mp hw with rfl | hw'
                · exact huz
                · rw [Finset.mem_singleton.mp hw']; exact huy2
              let T0 := addStarSub T4 u hu_T4 Sz hSz_adj
              have hT0 := isTree_addStarSub G T4 hT4 u hu_T4 Sz hSz_disj hSz_adj
              have hL0 : (leafFinset T0).card = G.degree v0 + 1 := by
                have h1 := card_leaf_addStarSub_of_leaf G T4 u hu_T4 hu_leaf4 Sz (by rw [Finset.card_pair hy2z.symm]; omega) hSz_disj hSz_adj
                rw [Finset.card_pair hy2z.symm] at h1
                change (leafFinset T0).card + 1 = (leafFinset T4).card + 2 at h1
                omega
              have hL6 : (6 : ℝ) ≤ ((leafFinset T0).card : ℝ) := by exact_mod_cast (by omega : 6 ≤ (leafFinset T0).card)
              exact hL6.trans (ls_ge_leaves_of_subtree G hConn T0 hT0)
            · -- ¬ G.Adj y3 y4 ⇒ G.neighborFinset y4 ⊆ NuR, impossible since NuR.card = 2 < 3 ≤ G.degree y4!
              exfalso
              have hy4R := (Finset.mem_sdiff.mp hy4R').1
              have hy4_ne_u : y4 ≠ u := fun h => (Finset.mem_sdiff.mp hy4R).2 (by rw [h]; exact Finset.mem_insert_self u _)
              have hy4_ne_z : y4 ≠ z := fun h => (Finset.mem_sdiff.mp hy4R).2 (Finset.mem_insert_of_mem (by rw [h]; exact Finset.mem_insert_self z _))
              have hy4_ne_v0 : y4 ≠ v0 := fun h => (Finset.mem_sdiff.mp hy4R).2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by rw [h]; exact Finset.mem_insert_self v0 _)))
              have hy4_not_S : y4 ∉ S := fun h => (Finset.mem_sdiff.mp hy4R).2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
              have hsub_NuR : G.neighborFinset y4 ⊆ NuR := fun w hw => by
                have hy4w : G.Adj y4 w := (G.mem_neighborFinset y4 w).mp hw
                by_cases hw_NuR : w ∈ NuR
                · exact hw_NuR
                · exfalso
                  by_cases hwR : w ∈ R
                  · have hwR' : w ∈ R' := Finset.mem_sdiff.mpr ⟨hwR, hw_NuR⟩
                    have hR'_pair : R' = {y3, y4} := by
                      apply Finset.Subset.antisymm _ (fun a ha => by
                        rcases Finset.mem_insert.mp ha with rfl | ha'
                        · exact hy3R'
                        · rw [Finset.mem_singleton.mp ha']; exact hy4R')
                      have hsub2 : ({y3, y4} : Finset V) ⊆ R' := fun a ha => by
                        rcases Finset.mem_insert.mp ha with rfl | ha'
                        · exact hy3R'
                        · rw [Finset.mem_singleton.mp ha']; exact hy4R'
                      exact fun a ha => by
                        have hcard2 : ({y3, y4} : Finset V).card = 2 := Finset.card_pair hy34
                        have heq : ({y3, y4} : Finset V) = R' := Finset.eq_of_subset_of_card_le hsub2 (by omega)
                        exact heq ▸ ha
                    rw [hR'_pair] at hwR'
                    rcases Finset.mem_insert.mp hwR' with rfl | hw4
                    · exact hy3_y4 hy4w.symm
                    · rw [Finset.mem_singleton.mp hw4] at hy4w; exact G.loopless.irrefl y4 hy4w
                  · have hmem : w ∈ insert u (insert z (insert v0 S)) := by
                      by_contra hnot
                      exact hwR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot⟩)
                    simp only [Finset.mem_insert] at hmem
                    rcases hmem with h1 | h2 | h3 | hwS
                    · exact (Finset.mem_sdiff.mp hy4R').2 (Finset.mem_erase.mpr ⟨hy4_ne_z, (G.mem_neighborFinset u y4).mpr (h1 ▸ hy4w.symm)⟩)
                    · exact hy4_ne_u (degree_one_unique_nbr G hdz1 huz.symm (h2 ▸ hy4w.symm))
                    · exact hy4_not_S ((G.mem_neighborFinset v0 y4).mpr (h3 ▸ hy4w.symm))
                    · exact hy4S w hwS hy4w.symm
              have hdeg4 := hrest y4 hy4_ne_z
              rw [← G.card_neighborFinset_eq_degree] at hdeg4
              have hc := Finset.card_le_card hsub_NuR
              omega

/-- `n = 12`, `C0 = {z}`, `G.degree z = 1`, `G.Adj u z`, `G.degree u = 3`, `N(u) \ {z} = {a, b}`:
if `¬ (G.Adj a b ∧ |N(a) ∩ C1| = 2 ∧ |N(b) ∩ C1| = 2)` ⇒ `6 ≤ Ls G`. -/
private lemma kw3_m0_1_n12_k2_reduce (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz1 : G.degree z = 1) (u : V) (huz : G.Adj u z) (hn12 : Fintype.card V = 12)
    (hdu3 : G.degree u = 3) (a b : V) (hab_ne : a ≠ b)
    (hNu : G.neighborFinset u = {z, a, b})
    (hnot_twin : ¬ (G.Adj a b ∧ (G.neighborFinset a ∩ ((Finset.univ.erase u).erase z)).card = 2 ∧
      (G.neighborFinset b ∩ ((Finset.univ.erase u).erase z)).card = 2)) :
    (6 : ℝ) ≤ Ls G := by
  let C1 := (Finset.univ.erase u).erase z
  have haz : a ≠ z := by
    intro h
    have hcard : ({z, a, b} : Finset V).card ≤ 2 := by
      rw [h]; simpa [Finset.insert_idem] using Finset.card_le_two
    have h3 : (G.neighborFinset u).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdu3]
    rw [hNu] at h3; omega
  have hbz : b ≠ z := by
    intro h
    have hcard : ({z, a, b} : Finset V).card ≤ 2 := by
      rw [h]
      have : ({z, a, z} : Finset V) = {a, z} := by ext x; simp
      rw [this]; exact Finset.card_le_two
    have h3 : (G.neighborFinset u).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdu3]
    rw [hNu] at h3; omega
  have hua : G.Adj u a := (G.mem_neighborFinset u a).mp (hNu ▸ by simp)
  have hub : G.Adj u b := (G.mem_neighborFinset u b).mp (hNu ▸ by simp)
  have hau : a ≠ u := hua.ne.symm
  have hbu : b ≠ u := hub.ne.symm
  let Tbase : Subgraph G :=
    { verts := {u}
      Adj := fun _ _ => False
      adj_sub := fun h => False.elim h
      edge_vert := fun h => False.elim h
      symm := ⟨fun _ _ h => False.elim h⟩ }
  let Su := G.neighborFinset u
  have huSu : u ∉ Su := fun h => G.loopless.irrefl u ((G.mem_neighborFinset u u).mp h)
  have hSu_adj : ∀ w ∈ Su, G.Adj u w := fun w hw => (G.mem_neighborFinset u w).mp hw
  have hSu_disj : ∀ w ∈ Su, w ∉ Tbase.verts := fun w hw hm => huSu ((hm : w = u) ▸ hw)
  let Tu := addStarSub Tbase u rfl Su hSu_adj
  have hTu : IsTree Tu.coe := starSub_isTree G u Su huSu hSu_adj
  have hSu_card : Su.card = 3 := by
    have h1 : Su.card = G.degree u := G.card_neighborFinset_eq_degree u
    omega
  have hVu : Tu.verts.toFinset.card = 4 := by
    have h1 := card_verts_addStarSub G Tbase u rfl Su hSu_disj hSu_adj
    have hb : (@Set.toFinset V Tbase.verts _).card = 1 := by
      have : (@Set.toFinset V Tbase.verts _) = {u} := by ext x; simp [Tbase]
      rw [this, Finset.card_singleton]
    have h1' : Tu.verts.toFinset.card = (@Set.toFinset V Tbase.verts _).card + Su.card := by convert h1
    omega
  have hLu_eq : leafFinset Tu = Su := by
    ext v; simp only [leafFinset, Finset.mem_filter, Set.mem_toFinset]
    constructor
    · rintro ⟨hv | hv, hdeg⟩
      · have hvu : v = u := hv; rw [hvu] at hdeg
        have hdu : Tu.degree u = Su.card := by
          have hc := addStarSub_degree_center G Tbase u rfl Su hSu_disj hSu_adj
          have hb0 : Tbase.degree u = 0 := by
            change Fintype.card (Tbase.neighborSet u) = 0
            rw [Fintype.card_eq_zero_iff]; exact ⟨fun x => False.elim x.2⟩
          have hc' : Tu.degree u = Tbase.degree u + Su.card := by convert hc
          omega
        have hdeg' : Tu.degree u = 1 := by convert hdeg
        omega
      · exact hv
    · intro hv; exact ⟨Or.inr hv, addStarSub_degree_new G Tbase u rfl Su hSu_disj hSu_adj hv⟩
  have hLu : (leafFinset Tu).card = 3 := by rw [hLu_eq, hSu_card]
  have hzSu : z ∈ Su := (G.mem_neighborFinset u z).mpr huz
  have hz_dead : z ∈ deadLeafFinset Tu :=
    deadLeaf_z_of_u G Tu hdz1 huz.symm (hLu_eq ▸ hzSu) (Or.inl rfl)
  have close_from_x : ∀ x ∈ ({a, b} : Finset V),
      2 ≤ (G.neighborFinset x ∩ (C1 \ {a, b})).card → (6 : ℝ) ≤ Ls G := by
    intro x hxab hSx_card
    have hxSu : x ∈ Su := by
      dsimp [Su]; rw [hNu]
      rcases Finset.mem_insert.mp hxab with rfl | hx'
      · simp
      · rw [Finset.mem_singleton.mp hx']; simp
    have hx_Tu : x ∈ Tu.verts := Or.inr hxSu
    have hx_leaf : Tu.degree x = 1 := by
      have hmem := hLu_eq ▸ hxSu
      rw [leafFinset, Finset.mem_filter] at hmem
      convert hmem.2
    let Sx := G.neighborFinset x ∩ (C1 \ {a, b})
    have hSx_disj : ∀ w ∈ Sx, w ∉ Tu.verts := fun w hw hm => by
      have hwC1 : w ∈ C1 \ {a, b} := (Finset.mem_inter.mp hw).2
      have hw1 := (Finset.mem_sdiff.mp hwC1).1
      have hw2 := (Finset.mem_sdiff.mp hwC1).2
      rcases hm with hwu | hwSu
      · have hwu' : w = u := hwu
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp hw1).2).1 hwu'
      · have hwm : w ∈ ({z, a, b} : Finset V) := by simpa [Su, hNu] using hwSu
        rcases Finset.mem_insert.mp hwm with rfl | hwm'
        · exact (Finset.mem_erase.mp hw1).1 rfl
        · exact hw2 hwm'
    have hSx_adj : ∀ w ∈ Sx, G.Adj x w := fun w hw => (G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hw).1
    let T0 := addStarSub Tu x hx_Tu Sx hSx_adj
    have hT0 := isTree_addStarSub G Tu hTu x hx_Tu Sx hSx_disj hSx_adj
    have hV0 : T0.verts.toFinset.card = 4 + Sx.card := by
      have h1 := card_verts_addStarSub G Tu x hx_Tu Sx hSx_disj hSx_adj
      have h1' : T0.verts.toFinset.card = Tu.verts.toFinset.card + Sx.card := by convert h1
      omega
    have hL0 : (leafFinset T0).card = 2 + Sx.card := by
      have hSx2 : 2 ≤ Sx.card := hSx_card
      have h1 := card_leaf_addStarSub_of_leaf G Tu x hx_Tu hx_leaf Sx (by omega) hSx_disj hSx_adj
      change (leafFinset T0).card + 1 = (leafFinset Tu).card + Sx.card at h1
      omega
    have hxz : x ≠ z := by
      rcases Finset.mem_insert.mp hxab with rfl | hx'
      · exact haz
      · rw [Finset.mem_singleton.mp hx']; exact hbz
    have hz_deg0 : T0.degree z = 1 := by
      rw [addStarSub_degree_other G Tu x hx_Tu Sx hSx_disj hSx_adj (Or.inr hzSu) hxz.symm]
      have hm := hLu_eq ▸ hzSu
      rw [leafFinset, Finset.mem_filter] at hm
      convert hm.2
    have hz_dead0 : z ∈ deadLeafFinset T0 :=
      deadLeaf_z_of_u G T0 hdz1 huz.symm
        (Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (Or.inl (Or.inr hzSu)), hz_deg0⟩)
        (Or.inl (Or.inl rfl))
    have hD0 : 1 ≤ (deadLeafFinset T0).card := Finset.card_pos.mpr ⟨z, hz_dead0⟩
    have hSx2 : 2 ≤ Sx.card := hSx_card
    have hPsi0 : (7 : ℤ) ≤ kwPsi G T0 := by unfold kwPsi; omega
    by_cases hsp0 : T0.IsSpanning
    · have : T0.verts.toFinset.card = 12 := by
        have heq : T0.verts.toFinset = Finset.univ := by ext y; simp [hsp0 y]
        rw [heq, Finset.card_univ, hn12]
      have hL6 : (6 : ℝ) ≤ ((leafFinset T0).card : ℝ) := by exact_mod_cast (by omega : 6 ≤ (leafFinset T0).card)
      exact hL6.trans (ls_ge_leaves_of_subtree G hConn T0 hT0)
    · have hmin_out : ∀ v : V, v ∉ T0.verts → 3 ≤ G.degree v := fun v hv =>
        hrest v (fun h => hv (h ▸ Or.inl (Or.inr hzSu)))
      obtain ⟨L, hL, hbound⟩ := kw3_bound_of_T0 G hConn T0 hT0 (by omega) hmin_out 7 hPsi0 hsp0
      have hL6 : (6 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by rw [hn12] at hbound; omega : 6 ≤ L)
      exact hL6.trans hL
  -- Helper: bound |N(x) ∩ (C1 \ {a, b})| from |N(x) ∩ C1| and ¬ G.Adj a b (or 3 ≤ |N(x) ∩ C1|)
  have deg_outside_ab : ∀ (x y : V), x ≠ y → (x = a ∧ y = b ∨ x = b ∧ y = a) →
      (G.neighborFinset x ∩ C1).card ≤ (G.neighborFinset x ∩ (C1 \ {a, b})).card + (if G.Adj x y then 1 else 0) := by
    intro x y hxy hpair
    have hsub : G.neighborFinset x ∩ C1 ⊆ insert y (G.neighborFinset x ∩ (C1 \ {a, b})) := by
      intro w hw
      have hxw : G.Adj x w := (G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hw).1
      have hwC1 : w ∈ C1 := (Finset.mem_inter.mp hw).2
      by_cases hwy : w = y
      · rw [hwy]; exact Finset.mem_insert_self y _
      · refine Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, Finset.mem_sdiff.mpr ⟨hwC1, ?_⟩⟩)
        intro hwab
        rcases Finset.mem_insert.mp hwab with hwa | hwb
        · rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact G.loopless.irrefl w (hwa ▸ hxw)
          · exact hwy hwa
        · have hwb' := Finset.mem_singleton.mp hwb
          rcases hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact hwy hwb'
          · exact G.loopless.irrefl w (hwb' ▸ hxw)
    split_ifs with h_adj
    · have hc := Finset.card_le_card hsub
      exact hc.trans (Finset.card_insert_le _ _)
    · have hsub2 : G.neighborFinset x ∩ C1 ⊆ G.neighborFinset x ∩ (C1 \ {a, b}) := fun w hw => by
        have hw1 := hsub hw
        rcases Finset.mem_insert.mp hw1 with rfl | hw2
        · exact absurd ((G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hw).1) h_adj
        · exact hw2
      simpa using Finset.card_le_card hsub2
  have ha_ge2 : 2 ≤ (G.neighborFinset a ∩ C1).card := by
    have hda3 : 3 ≤ G.degree a := hrest a haz
    rw [← G.card_neighborFinset_eq_degree] at hda3
    have hsub : G.neighborFinset a ⊆ insert u (G.neighborFinset a ∩ C1) := fun w hw => by
      have haw : G.Adj a w := (G.mem_neighborFinset a w).mp hw
      by_cases hwu : w = u
      · rw [hwu]; exact Finset.mem_insert_self u _
      · have hwz : w ≠ z := fun h => hau (degree_one_unique_nbr G hdz1 huz.symm (h ▸ haw.symm))
        exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hw, Finset.mem_erase.mpr ⟨hwz, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
  have hb_ge2 : 2 ≤ (G.neighborFinset b ∩ C1).card := by
    have hdb3 : 3 ≤ G.degree b := hrest b hbz
    rw [← G.card_neighborFinset_eq_degree] at hdb3
    have hsub : G.neighborFinset b ⊆ insert u (G.neighborFinset b ∩ C1) := fun w hw => by
      have hbw : G.Adj b w := (G.mem_neighborFinset b w).mp hw
      by_cases hwu : w = u
      · rw [hwu]; exact Finset.mem_insert_self u _
      · have hwz : w ≠ z := fun h => hbu (degree_one_unique_nbr G hdz1 huz.symm (h ▸ hbw.symm))
        exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hw, Finset.mem_erase.mpr ⟨hwz, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
  by_cases hab : G.Adj a b
  · have h3_or : 3 ≤ (G.neighborFinset a ∩ C1).card ∨ 3 ≤ (G.neighborFinset b ∩ C1).card := by
      by_contra hnot; push Not at hnot
      dsimp [C1] at ha_ge2 hb_ge2 hnot
      exact hnot_twin ⟨hab, by omega, by omega⟩
    rcases h3_or with ha3 | hb3
    · have h := deg_outside_ab a b hab_ne (Or.inl ⟨rfl, rfl⟩)
      rw [if_pos hab] at h
      exact close_from_x a (by simp) (by omega)
    · have h := deg_outside_ab b a hab_ne.symm (Or.inr ⟨rfl, rfl⟩)
      rw [if_pos hab.symm] at h
      exact close_from_x b (by simp) (by omega)
  · have h := deg_outside_ab a b hab_ne (Or.inl ⟨rfl, rfl⟩)
    rw [if_neg hab] at h
    exact close_from_x a (by simp) (by omega)

/-! ## Section 4: `comp_cds_save3` & `c0_dichotomy` (`3 ≤ C0.card ≤ 9`) -/

private lemma internal_cds_of_spanning_tree {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (T : Subgraph H) (hTsp : T.IsSpanning) (hT : IsTree T.coe)
    (a : W) (haL : a ∉ leafFinset T) (hL3 : 3 ≤ (leafFinset T).card)
    (hn3 : 3 ≤ Fintype.card W) :
    ∃ D : Finset W, a ∈ D ∧ D.card + 3 ≤ Fintype.card W ∧ IsConnectedSet H D ∧ IsDomSet H D := by
  have hTverts : T.verts.toFinset = Finset.univ := by ext x; simp [hTsp x]
  let D := Finset.univ \ leafFinset T
  have haD : a ∈ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haL⟩
  have hDconn : IsConnectedSet H D := internal_conn_of_tree T Finset.univ hTverts hT ⟨a, haD⟩
  have hDdom : IsDomSet H D := fun v => internal_dom_of_tree Finset.univ T hTverts hT
    (by rw [Finset.card_univ]; exact hn3) v (Finset.mem_univ v)
  have hDcard : D.card + 3 ≤ Fintype.card W := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (leafFinset T))
    change D.card + (leafFinset T).card = Finset.univ.card at h
    rw [Finset.card_univ] at h
    omega
  exact ⟨D, haD, hDcard, hDconn, hDdom⟩

private lemma isConnectedSet_pair_of_adj {W : Type*} [DecidableEq W]
    (H : SimpleGraph W) {x y : W} (hxy : H.Adj x y) :
    IsConnectedSet H ({x, y} : Finset W) := by
  refine ⟨⟨x, Finset.mem_insert_self x _⟩, fun a ha b hb => ?_⟩
  have hstep : ∀ w ∈ ({x, y} : Finset W), ReachIn H {x, y} w x := fun w hw => by
    rcases Finset.mem_insert.mp hw with hwx | hw'
    · rw [hwx]; exact rIn_refl H _ (Finset.mem_insert_self x _)
    · rw [Finset.mem_singleton.mp hw']
      exact rIn_step H _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
        (Finset.mem_insert_self x _) hxy.symm
  exact rIn_trans H _ (hstep a ha) (rIn_symm H _ (hstep b hb))

private lemma isConnectedSet_triple_of_adj {W : Type*} [DecidableEq W]
    (H : SimpleGraph W) {a b c : W} (hab : H.Adj a b) (hbc : H.Adj b c) :
    IsConnectedSet H ({a, b, c} : Finset W) := by
  have hb_in : b ∈ ({a, b, c} : Finset W) := Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
  have ha_in : a ∈ ({a, b, c} : Finset W) := Finset.mem_insert_self a _
  have hc_in : c ∈ ({a, b, c} : Finset W) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
  refine ⟨⟨b, hb_in⟩, fun x hx y hy => ?_⟩
  have hstep : ∀ w ∈ ({a, b, c} : Finset W), ReachIn H {a, b, c} w b := fun w hw => by
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact rIn_step H _ ha_in hb_in hab
    · rcases Finset.mem_insert.mp hw' with rfl | hw''
      · exact rIn_refl H _ hb_in
      · rw [Finset.mem_singleton.mp hw'']; exact rIn_step H _ hc_in hb_in hbc.symm
  exact rIn_trans H _ (hstep x hx) (rIn_symm H _ (hstep y hy))

/-- **`comp_cds_save3`**: A connected graph `H` on `5 ≤ n ≤ 8` vertices with `2 ≤ H.degree a`
and `∀ v ≠ a, 3 ≤ H.degree v` has a connected dominating set `D` with `a ∈ D` and `|D| + 3 ≤ n`. -/
private lemma comp_cds_save3 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hH : H.Connected)
    (a : W) (hda : 2 ≤ H.degree a) (hmin : ∀ v : W, v ≠ a → 3 ≤ H.degree v)
    (hn5 : 5 ≤ Fintype.card W) (hn8 : Fintype.card W ≤ 8) :
    ∃ D : Finset W, a ∈ D ∧ D.card + 3 ≤ Fintype.card W ∧ IsConnectedSet H D ∧ IsDomSet H D := by
  by_cases hda3 : 3 ≤ H.degree a
  · have hmin_all : ∀ v : W, 3 ≤ H.degree v := fun v => by
      by_cases hva : v = a
      · exact hva ▸ hda3
      · exact hmin v hva
    by_cases hn5eq : Fintype.card W = 5
    · by_cases hda4 : H.degree a = 4
      · refine ⟨{a}, Finset.mem_singleton_self a, by rw [Finset.card_singleton]; omega, ?_, fun v => ?_⟩
        · exact ⟨⟨a, Finset.mem_singleton_self a⟩, fun x hx y hy => by
            rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
            exact rIn_refl H _ (Finset.mem_singleton_self a)⟩
        · by_cases hva : v = a
          · rw [hva]; exact ⟨a, Finset.mem_singleton_self a, Finset.mem_insert_self a _⟩
          · have hsub : insert a (H.neighborFinset a) ⊆ Finset.univ := Finset.subset_univ _
            have hcard : (insert a (H.neighborFinset a)).card = 5 := by
              rw [Finset.card_insert_of_notMem (fun h => H.loopless.irrefl a ((H.mem_neighborFinset a a).mp h)),
                H.card_neighborFinset_eq_degree, hda4]
            have heq : insert a (H.neighborFinset a) = Finset.univ :=
              Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_univ, hn5eq])
            have hv_mem : v ∈ insert a (H.neighborFinset a) := heq ▸ Finset.mem_univ v
            exact ⟨a, Finset.mem_singleton_self a, Finset.mem_insert.mpr (by
              rcases Finset.mem_insert.mp hv_mem with rfl | hN
              · exact absurd rfl hva
              · exact Or.inr ((H.mem_neighborFinset v a).mpr ((H.mem_neighborFinset a v).mp hN).symm))⟩
      · have hda3eq : H.degree a = 3 := by
          have : H.degree a ≤ 4 := by
            have := H.card_neighborFinset_eq_degree a
            have hsub : H.neighborFinset a ⊆ Finset.univ.erase a := fun w hw =>
              Finset.mem_erase.mpr ⟨((H.mem_neighborFinset a w).mp hw).ne.symm, Finset.mem_univ w⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hn5eq] at hc
            omega
          omega
        let R := Finset.univ \ insert a (H.neighborFinset a)
        have hRc : R.card = 1 := by
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert a (H.neighborFinset a)))
          rw [Finset.card_insert_of_notMem (fun h => H.loopless.irrefl a ((H.mem_neighborFinset a a).mp h)),
            H.card_neighborFinset_eq_degree, hda3eq, Finset.card_univ, hn5eq] at h1
          dsimp [R]; omega
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hRc
        have hwR : w ∈ R := hw_eq ▸ Finset.mem_singleton_self w
        have hwa : w ≠ a := fun h => (Finset.mem_sdiff.mp hwR).2 (by rw [h]; exact Finset.mem_insert_self a _)
        have hnw : ¬ H.Adj a w := fun h => (Finset.mem_sdiff.mp hwR).2
          (Finset.mem_insert_of_mem ((H.mem_neighborFinset a w).mpr h))
        have hsubw : H.neighborFinset w ⊆ H.neighborFinset a := fun x hx => by
          have hwx : H.Adj w x := (H.mem_neighborFinset w x).mp hx
          by_contra hxa
          have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by
            intro hm; simp only [Finset.mem_insert] at hm
            rcases hm with hxa' | hxN
            · exact hnw (hxa'.symm ▸ hwx.symm)
            · exact hxa hxN⟩
          rw [hw_eq] at hxR
          exact H.loopless.irrefl w (Finset.mem_singleton.mp hxR ▸ hwx)
        have hdw3 : 3 ≤ (H.neighborFinset w).card := by rw [H.card_neighborFinset_eq_degree]; exact hmin_all w
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w).card)
        have hwb : H.Adj w b := (H.mem_neighborFinset w b).mp hb
        have hab : H.Adj a b := (H.mem_neighborFinset a b).mp (hsubw hb)
        refine ⟨{a, b}, Finset.mem_insert_self a _, ?_, isConnectedSet_pair_of_adj H hab, fun v => ?_⟩
        · have := Finset.card_insert_le a {b}; rw [Finset.card_singleton] at this; omega
        · by_cases hv_mem : v ∈ insert a (H.neighborFinset a)
          · rcases Finset.mem_insert.mp hv_mem with hva | hvN
            · rw [hva]; exact ⟨a, Finset.mem_insert_self a _, Finset.mem_insert_self a _⟩
            · exact ⟨a, Finset.mem_insert_self a _, Finset.mem_insert_of_mem ((H.mem_neighborFinset v a).mpr ((H.mem_neighborFinset a v).mp hvN).symm)⟩
          · have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_mem⟩
            rw [hw_eq, Finset.mem_singleton] at hvR; subst v
            exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b),
              Finset.mem_insert_of_mem ((H.mem_neighborFinset w b).mpr hwb)⟩
    · -- 6 ≤ n ≤ 8, 3 ≤ deg a: star at a + kw3_mono_from_T0
      have hn6 : 6 ≤ Fintype.card W := by omega
      let Tbase : Subgraph H :=
        { verts := {a}
          Adj := fun _ _ => False
          adj_sub := fun h => False.elim h
          edge_vert := fun h => False.elim h
          symm := ⟨fun _ _ h => False.elim h⟩ }
      let S := H.neighborFinset a
      have haS : a ∉ S := fun h => H.loopless.irrefl a ((H.mem_neighborFinset a a).mp h)
      have hS_adj : ∀ w ∈ S, H.Adj a w := fun w hw => (H.mem_neighborFinset a w).mp hw
      have hS_disj : ∀ w ∈ S, w ∉ Tbase.verts := fun w hw hm => haS ((hm : w = a) ▸ hw)
      let T0 := addStarSub Tbase a rfl S hS_adj
      have hT0 : IsTree T0.coe := starSub_isTree H a S haS hS_adj
      have hV0 : T0.verts.toFinset.card = H.degree a + 1 := by
        have h1 := card_verts_addStarSub H Tbase a rfl S hS_disj hS_adj
        have hb : (@Set.toFinset W Tbase.verts _).card = 1 := by
          have : (@Set.toFinset W Tbase.verts _) = {a} := by ext x; simp [Tbase]
          rw [this, Finset.card_singleton]
        have hSc : S.card = H.degree a := H.card_neighborFinset_eq_degree a
        have h1' : T0.verts.toFinset.card = (@Set.toFinset W Tbase.verts _).card + S.card := by convert h1
        omega
      have hL0 : (leafFinset T0).card = H.degree a := by
        have heq : leafFinset T0 = S := by
          ext v; simp only [leafFinset, Finset.mem_filter, Set.mem_toFinset]
          constructor
          · rintro ⟨hv | hv, hdeg⟩
            · have hva : v = a := hv; rw [hva] at hdeg
              have hda : T0.degree a = S.card := by
                have hc := addStarSub_degree_center H Tbase a rfl S hS_disj hS_adj
                have hb0 : Tbase.degree a = 0 := by
                  change Fintype.card (Tbase.neighborSet a) = 0
                  rw [Fintype.card_eq_zero_iff]; exact ⟨fun x => False.elim x.2⟩
                have hc' : T0.degree a = Tbase.degree a + S.card := by convert hc
                omega
              rw [H.card_neighborFinset_eq_degree] at hda; omega
            · exact hv
          · intro hv; exact ⟨Or.inr hv, addStarSub_degree_new H Tbase a rfl S hS_disj hS_adj hv⟩
        rw [heq, H.card_neighborFinset_eq_degree]
      have hT0deg_a : 2 ≤ T0.degree a := by
        have hc := addStarSub_degree_center H Tbase a rfl S hS_disj hS_adj
        have hSc : S.card = H.degree a := H.card_neighborFinset_eq_degree a
        have hc' : T0.degree a = Tbase.degree a + S.card := by convert hc
        omega
      by_cases hsp0 : T0.IsSpanning
      · have haL : a ∉ leafFinset T0 := fun h => by
          have := (Finset.mem_filter.mp h).2; omega
        exact internal_cds_of_spanning_tree H T0 hsp0 hT0 a haL (by omega) (by omega)
      · have hPsi0 : (5 : ℤ) ≤ kwPsi H T0 := by unfold kwPsi; omega
        obtain ⟨Tfin, hspfin, hTfin, hdeg_fin, hbound⟩ :=
          kw3_mono_from_T0 H hH T0 hT0 (by omega) a (Or.inl rfl) hT0deg_a
            (fun v _ => hmin_all v) 5 hPsi0 hsp0
        have haL : a ∉ leafFinset Tfin := fun h => by
          have := (Finset.mem_filter.mp h).2; omega
        exact internal_cds_of_spanning_tree H Tfin hspfin hTfin a haL (by omega) (by omega)
  · -- H.degree a = 2
    have hda2 : H.degree a = 2 := by omega
    rw [← H.card_neighborFinset_eq_degree] at hda2
    obtain ⟨b, c, hbc, hNbc⟩ := Finset.card_eq_two.mp hda2
    have hab : H.Adj a b := (H.mem_neighborFinset a b).mp (hNbc ▸ by simp)
    have hac : H.Adj a c := (H.mem_neighborFinset a c).mp (hNbc ▸ by simp)
    have hba : b ≠ a := hab.ne.symm
    have hca : c ≠ a := hac.ne.symm
    by_cases hn7 : 7 ≤ Fintype.card W
    · -- n ∈ {7, 8}: {a, b, c, x} + kw3_mono_from_T0
      have hdb3 : 3 ≤ H.degree b := hmin b hba
      rw [← H.card_neighborFinset_eq_degree] at hdb3
      have hsub_b : 2 ≤ ((H.neighborFinset b).erase a).card := by
        rw [Finset.card_erase_of_mem ((H.mem_neighborFinset b a).mpr hab.symm)]; omega
      obtain ⟨x, hx_mem⟩ := Finset.card_pos.mp (by
        by_cases hcx : c ∈ (H.neighborFinset b).erase a
        · rw [Finset.card_erase_of_mem hcx, Finset.card_erase_of_mem ((H.mem_neighborFinset b a).mpr hab.symm)]; omega
        · rw [Finset.erase_eq_of_notMem hcx, Finset.card_erase_of_mem ((H.mem_neighborFinset b a).mpr hab.symm)]; omega :
        0 < (((H.neighborFinset b).erase a).erase c).card)
      have hxc : x ≠ c := (Finset.mem_erase.mp hx_mem).1
      have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx_mem).2).1
      have hbx : H.Adj b x := (H.mem_neighborFinset b x).mp
        (Finset.mem_erase.mp (Finset.mem_erase.mp hx_mem).2).2
      have hxb : x ≠ b := hbx.ne.symm
      let Tbase : Subgraph H :=
        { verts := {a}
          Adj := fun _ _ => False
          adj_sub := fun h => False.elim h
          edge_vert := fun h => False.elim h
          symm := ⟨fun _ _ h => False.elim h⟩ }
      let S0 : Finset W := {b, c}
      have haS0 : a ∉ S0 := by
        intro haS0'
        rcases Finset.mem_insert.mp haS0' with hba' | ha'
        · exact hba hba'.symm
        · exact hca (Finset.mem_singleton.mp ha').symm
      have hS0_adj : ∀ w ∈ S0, H.Adj a w := fun w hw => by
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hab
        · rw [Finset.mem_singleton.mp hw']; exact hac
      have hS0_disj : ∀ w ∈ S0, w ∉ Tbase.verts := fun w hw hm => haS0 ((hm : w = a) ▸ hw)
      let T1 := addStarSub Tbase a rfl S0 hS0_adj
      have hT1 := starSub_isTree H a S0 haS0 hS0_adj
      have hb_T1 : b ∈ T1.verts := Or.inr (Finset.mem_insert_self b _)
      have hb_leaf1 : T1.degree b = 1 :=
        addStarSub_degree_new H Tbase a rfl S0 hS0_disj hS0_adj (Finset.mem_insert_self b _)
      have hx_not_T1 : x ∉ T1.verts := by
        rintro (hxa' | hxb')
        · exact hxa hxa'
        · rcases Finset.mem_insert.mp hxb' with hxb'' | hxc'
          · exact hxb hxb''
          · exact hxc (Finset.mem_singleton.mp hxc')
      have hx_disj : ∀ w ∈ ({x} : Finset W), w ∉ T1.verts := fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hx_not_T1
      have hx_adj : ∀ w ∈ ({x} : Finset W), H.Adj b w := fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hbx
      let T0 := addStarSub T1 b hb_T1 {x} hx_adj
      have hT0 := isTree_addStarSub H T1 hT1 b hb_T1 {x} hx_disj hx_adj
      have hV1 : T1.verts.toFinset.card = 3 := by
        have h1 := card_verts_addStarSub H Tbase a rfl S0 hS0_disj hS0_adj
        have hb0 : (@Set.toFinset W Tbase.verts _).card = 1 := by
          have : (@Set.toFinset W Tbase.verts _) = {a} := by ext z; simp [Tbase]
          rw [this, Finset.card_singleton]
        have h1' : T1.verts.toFinset.card = (@Set.toFinset W Tbase.verts _).card + S0.card := by convert h1
        have hb0' : (@Set.toFinset W Tbase.verts _).card = 1 := by convert hb0
        rw [Finset.card_pair hbc] at h1'; omega
      have hL1 : (leafFinset T1).card = 2 := by
        have heq : leafFinset T1 = S0 := by
          ext v; simp only [leafFinset, Finset.mem_filter, Set.mem_toFinset]
          constructor
          · rintro ⟨hv | hv, hdeg⟩
            · have hva : v = a := hv; rw [hva] at hdeg
              have hda : T1.degree a = S0.card := by
                have hc := addStarSub_degree_center H Tbase a rfl S0 hS0_disj hS0_adj
                have hb0 : Tbase.degree a = 0 := by
                  change Fintype.card (Tbase.neighborSet a) = 0
                  rw [Fintype.card_eq_zero_iff]; exact ⟨fun z => False.elim z.2⟩
                have hc' : T1.degree a = Tbase.degree a + S0.card := by convert hc
                rw [hb0] at hc'; omega
              rw [Finset.card_pair hbc] at hda
              have hdeg' : T1.degree a = 1 := by convert hdeg
              omega
            · exact hv
          · intro hv; exact ⟨Or.inr hv, addStarSub_degree_new H Tbase a rfl S0 hS0_disj hS0_adj hv⟩
        rw [heq, Finset.card_pair hbc]
      obtain ⟨hV0, hL0, _⟩ := attach_to_leaf_card_leaf H T1 b x hb_T1 hb_leaf1 hx_not_T1 _
      change T0.verts.toFinset.card = T1.verts.toFinset.card + 1 at hV0
      change (leafFinset T0).card = (leafFinset T1).card at hL0
      have hT0deg_a : 2 ≤ T0.degree a := by
        have ha_T1 : a ∈ T1.verts := Or.inl rfl
        have h1 : T1.degree a = 2 := by
          have hc := addStarSub_degree_center H Tbase a rfl S0 hS0_disj hS0_adj
          have hb0 : Tbase.degree a = 0 := by
            change Fintype.card (Tbase.neighborSet a) = 0
            rw [Fintype.card_eq_zero_iff]; exact ⟨fun z => False.elim z.2⟩
          have hc' : T1.degree a = Tbase.degree a + S0.card := by convert hc
          rw [hb0, Finset.card_pair hbc] at hc'; omega
        have h2 := addStarSub_deg_ge H T1 b hb_T1 {x} hx_disj hx_adj ha_T1
        have h2' : T1.degree a ≤ T0.degree a := by convert h2
        omega
      have hsp0 : ¬ T0.IsSpanning := fun hsp => by
        have : T0.verts.toFinset.card = Fintype.card W := by
          have heq : T0.verts.toFinset = Finset.univ := by ext z; simp [hsp z]
          rw [heq, Finset.card_univ]
        omega
      have hPsi0 : (2 : ℤ) ≤ kwPsi H T0 := by unfold kwPsi; omega
      have hmin_out : ∀ v : W, v ∉ T0.verts → 3 ≤ H.degree v := fun v hv =>
        hmin v (fun h => hv (Or.inl (Or.inl h)))
      obtain ⟨Tfin, hspfin, hTfin, hdeg_fin, hbound⟩ :=
        kw3_mono_from_T0 H hH T0 hT0 (by omega) a (Or.inl (Or.inl rfl)) hT0deg_a hmin_out 2 hPsi0 hsp0
      have haL : a ∉ leafFinset Tfin := fun h => by
        have := (Finset.mem_filter.mp h).2; omega
      exact internal_cds_of_spanning_tree H Tfin hspfin hTfin a haL (by omega) (by omega)
    · -- n = 5 or n = 6, deg a = 2
      let R := Finset.univ \ insert a (H.neighborFinset a)
      have ha_not_N : a ∉ H.neighborFinset a := fun h => H.loopless.irrefl a ((H.mem_neighborFinset a a).mp h)
      have hR_card : R.card + 3 = Fintype.card W := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert a (H.neighborFinset a)))
        have hNc : (H.neighborFinset a).card = 2 := by rw [hNbc, Finset.card_pair hbc]
        rw [Finset.card_insert_of_notMem ha_not_N, hNc, Finset.card_univ] at h1
        change R.card + (2 + 1) = Fintype.card W at h1
        omega
      have hR_prop : ∀ r ∈ R, r ≠ a ∧ r ≠ b ∧ r ≠ c ∧ ¬ H.Adj a r := fun r hr => by
        have hr' := (Finset.mem_sdiff.mp hr).2
        have hra : r ≠ a := fun h => hr' (by rw [h]; exact Finset.mem_insert_self a _)
        have hrN : r ∉ H.neighborFinset a := fun h => hr' (Finset.mem_insert_of_mem h)
        have hrb : r ≠ b := fun h => hrN (hNbc ▸ (by rw [h]; exact Finset.mem_insert_self b _))
        have hrc : r ≠ c := fun h => hrN (hNbc ▸ (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self c)))
        exact ⟨hra, hrb, hrc, fun h => hrN ((H.mem_neighborFinset a r).mpr h)⟩
      by_cases hn5eq : Fintype.card W = 5
      · have hR2 : R.card = 2 := by omega
        obtain ⟨x, y, hxy, hRxy⟩ := Finset.card_eq_two.mp hR2
        have hx := hR_prop x (hRxy ▸ by simp)
        have hy := hR_prop y (hRxy ▸ by simp)
        have hN_sub : ∀ r ∈ R, H.neighborFinset r ⊆ {b, c, (if r = x then y else x)} := fun r hr w hw => by
          have hrw : H.Adj r w := (H.mem_neighborFinset r w).mp hw
          by_cases hwR : w ∈ R
          · rw [hRxy] at hwR
            rcases Finset.mem_insert.mp hwR with hwx | hw'
            · split_ifs with hrx
              · rw [hrx, hwx] at hrw; exact absurd hrw (H.loopless.irrefl x)
              · rw [hwx]; simp
            · have hwy := Finset.mem_singleton.mp hw'
              split_ifs with hrx
              · rw [hwy]; simp
              · have hry : r = y := by
                  rcases (hRxy ▸ hr : r ∈ ({x, y} : Finset W)) |> Finset.mem_insert.mp with h1 | h2
                  · exact absurd h1 hrx
                  · exact Finset.mem_singleton.mp h2
                rw [hry, hwy] at hrw; exact absurd hrw (H.loopless.irrefl y)
          · have hm : w ∈ insert a (H.neighborFinset a) := by
              by_contra hnot; exact hwR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot⟩)
            rcases Finset.mem_insert.mp hm with hwa | hwN
            · exact absurd hrw.symm (hwa ▸ (hR_prop r hr).2.2.2)
            · rw [hNbc] at hwN
              rcases Finset.mem_insert.mp hwN with rfl | hw'
              · simp
              · rw [Finset.mem_singleton.mp hw']; simp
        have hbx : H.Adj b x := by
          have hsub := hN_sub x (hRxy ▸ by simp); rw [if_pos rfl] at hsub
          have hdx := hmin x hx.1; rw [← H.card_neighborFinset_eq_degree] at hdx
          have hle := Finset.card_le_card hsub
          have h3 : ({b, c, y} : Finset W).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hy.2.2.1.symm]
            intro hmem
            rcases Finset.mem_insert.mp hmem with h1 | h2
            · exact hbc h1
            · exact hy.2.1.symm (Finset.mem_singleton.mp h2)
          have heq : H.neighborFinset x = {b, c, y} := Finset.eq_of_subset_of_card_le hsub (by omega)
          exact ((H.mem_neighborFinset x b).mp (heq ▸ by simp)).symm
        have hby : H.Adj b y := by
          have hsub := hN_sub y (hRxy ▸ by simp); rw [if_neg hxy.symm] at hsub
          have hdy := hmin y hy.1; rw [← H.card_neighborFinset_eq_degree] at hdy
          have h3 : ({b, c, x} : Finset W).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hx.2.2.1.symm]
            intro hmem
            rcases Finset.mem_insert.mp hmem with h1 | h2
            · exact hbc h1
            · exact hx.2.1.symm (Finset.mem_singleton.mp h2)
          have heq : H.neighborFinset y = {b, c, x} := Finset.eq_of_subset_of_card_le hsub (by omega)
          exact ((H.mem_neighborFinset y b).mp (heq ▸ by simp)).symm
        refine ⟨{a, b}, Finset.mem_insert_self a _, by
          have := Finset.card_insert_le a {b}; rw [Finset.card_singleton] at this; omega,
          isConnectedSet_pair_of_adj H hab, fun v => ?_⟩
        by_cases hvR : v ∈ R
        · rw [hRxy] at hvR
          rcases Finset.mem_insert.mp hvR with hvx | hv'
          · rw [hvx]; exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b), Finset.mem_insert_of_mem ((H.mem_neighborFinset x b).mpr hbx.symm)⟩
          · rw [Finset.mem_singleton.mp hv']
            exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b), Finset.mem_insert_of_mem ((H.mem_neighborFinset y b).mpr hby.symm)⟩
        · have hm : v ∈ insert a (H.neighborFinset a) := by
            by_contra hnot; exact hvR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩)
          rcases Finset.mem_insert.mp hm with hva | hvN
          · rw [hva]; exact ⟨a, Finset.mem_insert_self a _, Finset.mem_insert_self a _⟩
          · exact ⟨a, Finset.mem_insert_self a _, Finset.mem_insert_of_mem ((H.mem_neighborFinset v a).mpr ((H.mem_neighborFinset a v).mp hvN).symm)⟩
      · -- n = 6, deg a = 2
        have hn6eq : Fintype.card W = 6 := by omega
        have hR3 : R.card = 3 := by omega
        by_cases hexR : ∃ r ∈ R, 2 ≤ (H.neighborFinset r ∩ R).card
        · obtain ⟨r, hrR, hr_deg2⟩ := hexR
          have hrp := hR_prop r hrR
          have hr_sub_R : H.neighborFinset r ∩ R ⊆ R.erase r := fun w hw =>
            Finset.mem_erase.mpr ⟨((H.mem_neighborFinset r w).mp (Finset.mem_inter.mp hw).1).ne.symm,
              (Finset.mem_inter.mp hw).2⟩
          have hr_eq_R : H.neighborFinset r ∩ R = R.erase r :=
            Finset.eq_of_subset_of_card_le hr_sub_R (by rw [Finset.card_erase_of_mem hrR]; omega)
          have hr_dom_R : ∀ w ∈ R, w = r ∨ H.Adj r w := fun w hw => by
            by_cases hwr : w = r
            · exact Or.inl hwr
            · exact Or.inr ((H.mem_neighborFinset r w).mp (Finset.mem_inter.mp (hr_eq_R ▸ Finset.mem_erase.mpr ⟨hwr, hw⟩)).1)
          have hr_hits_bc : H.Adj r b ∨ H.Adj r c := by
            by_contra hnot; push Not at hnot
            have hsub : H.neighborFinset r ⊆ R.erase r := fun w hw => by
              have hrw : H.Adj r w := (H.mem_neighborFinset r w).mp hw
              refine Finset.mem_erase.mpr ⟨hrw.ne.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩⟩
              intro hmem
              rcases Finset.mem_insert.mp hmem with rfl | hwN
              · exact hrp.2.2.2 hrw.symm
              · rw [hNbc] at hwN
                rcases Finset.mem_insert.mp hwN with rfl | hw'
                · exact hnot.1 hrw
                · rw [Finset.mem_singleton.mp hw'] at hrw; exact hnot.2 hrw
            have hdr := hmin r hrp.1; rw [← H.card_neighborFinset_eq_degree] at hdr
            have hc := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hrR] at hc; omega
          have close_axr : ∀ x y : W, (x = b ∧ y = c ∨ x = c ∧ y = b) →
              H.Adj x r → (H.Adj x y ∨ H.Adj r y) →
              ∃ D : Finset W, a ∈ D ∧ D.card + 3 ≤ Fintype.card W ∧ IsConnectedSet H D ∧ IsDomSet H D := by
            intro x y hpair hxr hdom_y
            have hax : H.Adj a x := by
              rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact hab
              · exact hac
            refine ⟨{a, x, r}, Finset.mem_insert_self a _, ?_, isConnectedSet_triple_of_adj H hax hxr, fun v => ?_⟩
            · have := Finset.card_insert_le a {x, r}; have := Finset.card_insert_le x {r}; rw [Finset.card_singleton] at *; omega
            · by_cases hvR : v ∈ R
              · rcases hr_dom_R v hvR with hvr | hrv
                · rw [hvr]; exact ⟨r, by simp, Finset.mem_insert_self r _⟩
                · exact ⟨r, by simp, Finset.mem_insert_of_mem ((H.mem_neighborFinset v r).mpr hrv.symm)⟩
              · have hm : v ∈ insert a (H.neighborFinset a) := by
                  by_contra hnot; exact hvR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩)
                rcases Finset.mem_insert.mp hm with hva | hvN
                · rw [hva]; exact ⟨a, by simp, Finset.mem_insert_self a _⟩
                · rw [hNbc] at hvN
                  rcases Finset.mem_insert.mp hvN with hvb | hv'
                  · rw [hvb]; rcases hpair with ⟨hxb, _⟩ | ⟨hxc, hyb⟩
                    · exact ⟨x, by simp, by rw [hxb]; exact Finset.mem_insert_self b _⟩
                    · rcases hdom_y with hxy | hry
                      · exact ⟨x, by simp, Finset.mem_insert_of_mem ((H.mem_neighborFinset b x).mpr (hyb ▸ hxy.symm))⟩
                      · exact ⟨r, by simp, Finset.mem_insert_of_mem ((H.mem_neighborFinset b r).mpr (hyb ▸ hry.symm))⟩
                  · rw [Finset.mem_singleton.mp hv']
                    rcases hpair with ⟨hxb, hyc⟩ | ⟨hxc, _⟩
                    · rcases hdom_y with hxy | hry
                      · exact ⟨x, by simp, Finset.mem_insert_of_mem ((H.mem_neighborFinset c x).mpr (hyc ▸ hxy.symm))⟩
                      · exact ⟨r, by simp, Finset.mem_insert_of_mem ((H.mem_neighborFinset c r).mpr (hyc ▸ hry.symm))⟩
                    · exact ⟨x, by simp, by rw [hxc]; exact Finset.mem_insert_self c _⟩
          by_cases hbc_adj : H.Adj b c
          · rcases hr_hits_bc with hrb | hrc
            · exact close_axr b c (Or.inl ⟨rfl, rfl⟩) hrb.symm (Or.inl hbc_adj)
            · exact close_axr c b (Or.inr ⟨rfl, rfl⟩) hrc.symm (Or.inl hbc_adj.symm)
          · by_cases hboth : H.Adj r b ∧ H.Adj r c
            · exact close_axr b c (Or.inl ⟨rfl, rfl⟩) hboth.1.symm (Or.inr hboth.2)
            · rcases hr_hits_bc with hrb | hrc
              · have hnrc : ¬ H.Adj r c := fun h => hboth ⟨hrb, h⟩
                -- c avoids a? No, c ~ a, avoids b and r ⇒ c is adj to both r2, r3 ∈ R.erase r!
                have hc_sub : (H.neighborFinset c).erase a ⊆ R.erase r := fun w hw => by
                  have hwa : w ≠ a := (Finset.mem_erase.mp hw).1
                  have hcw : H.Adj c w := (H.mem_neighborFinset c w).mp (Finset.mem_erase.mp hw).2
                  refine Finset.mem_erase.mpr ⟨fun h => hnrc (h ▸ hcw.symm), Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩⟩
                  intro hmem
                  rcases Finset.mem_insert.mp hmem with hwa' | hwN
                  · exact hwa hwa'
                  · rw [hNbc] at hwN
                    rcases Finset.mem_insert.mp hwN with rfl | hw'
                    · exact hbc_adj hcw.symm
                    · rw [Finset.mem_singleton.mp hw'] at hcw; exact H.loopless.irrefl c hcw
                have hdc3 := hmin c hca; rw [← H.card_neighborFinset_eq_degree] at hdc3
                have hc_eq : (H.neighborFinset c).erase a = R.erase r :=
                  Finset.eq_of_subset_of_card_le hc_sub (by
                    rw [Finset.card_erase_of_mem ((H.mem_neighborFinset c a).mpr hac.symm),
                      Finset.card_erase_of_mem hrR]; omega)
                -- b avoids c and a? b ~ a, so b hits at least one r2 ∈ R.erase r!
                have hdb3 := hmin b hba; rw [← H.card_neighborFinset_eq_degree] at hdb3
                have hbr2 : ∃ r2 ∈ R.erase r, H.Adj b r2 := by
                  by_contra hnot; push Not at hnot
                  have hb_sub : H.neighborFinset b ⊆ {a, r} := fun w hw => by
                    have hbw : H.Adj b w := (H.mem_neighborFinset b w).mp hw
                    by_cases hwR : w ∈ R
                    · by_cases hwr : w = r
                      · exact Finset.mem_insert_of_mem (hwr ▸ Finset.mem_singleton_self r)
                      · exact absurd hbw (hnot w (Finset.mem_erase.mpr ⟨hwr, hwR⟩))
                    · have hm : w ∈ insert a (H.neighborFinset a) := by
                        by_contra hnot'; exact hwR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot'⟩)
                      rcases Finset.mem_insert.mp hm with hwa' | hwN
                      · rw [hwa']; exact Finset.mem_insert_self a _
                      · rw [hNbc] at hwN
                        rcases Finset.mem_insert.mp hwN with rfl | hw'
                        · exact absurd hbw (H.loopless.irrefl _)
                        · rw [Finset.mem_singleton.mp hw'] at hbw; exact absurd hbw hbc_adj
                  have hc := Finset.card_le_card hb_sub
                  have := Finset.card_insert_le a {r}; rw [Finset.card_singleton] at this; omega
                obtain ⟨r2, hr2_mem, hbr2⟩ := hbr2
                have hr2_R := (Finset.mem_erase.mp hr2_mem).2
                have hr2_ne_r := (Finset.mem_erase.mp hr2_mem).1
                have hcr2 : H.Adj c r2 := (H.mem_neighborFinset c r2).mp (Finset.mem_erase.mp (hc_eq ▸ hr2_mem)).2
                have hrr2 : H.Adj r r2 := ((H.mem_neighborFinset r r2).mp (Finset.mem_inter.mp (hr_eq_R ▸ hr2_mem)).1)
                refine ⟨{a, c, r2}, Finset.mem_insert_self a _, ?_, isConnectedSet_triple_of_adj H hac hcr2, fun v => ?_⟩
                · have := Finset.card_insert_le a {c, r2}; have := Finset.card_insert_le c {r2}; rw [Finset.card_singleton] at *; omega
                · by_cases hvR : v ∈ R
                  · by_cases hvr : v = r
                    · rw [hvr]; exact ⟨r2, by simp, Finset.mem_insert_of_mem ((H.mem_neighborFinset r r2).mpr hrr2)⟩
                    · have hcv : H.Adj c v := (H.mem_neighborFinset c v).mp (Finset.mem_erase.mp (hc_eq ▸ Finset.mem_erase.mpr ⟨hvr, hvR⟩)).2
                      exact ⟨c, by simp, Finset.mem_insert_of_mem ((H.mem_neighborFinset v c).mpr hcv.symm)⟩
                  · have hm : v ∈ insert a (H.neighborFinset a) := by
                      by_contra hnot'; exact hvR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot'⟩)
                    rcases Finset.mem_insert.mp hm with hva | hvN
                    · rw [hva]; exact ⟨a, by simp, Finset.mem_insert_self a _⟩
                    · rw [hNbc] at hvN
                      rcases Finset.mem_insert.mp hvN with hvb | hv'
                      · rw [hvb]; exact ⟨r2, by simp, Finset.mem_insert_of_mem ((H.mem_neighborFinset b r2).mpr hbr2)⟩
                      · rw [Finset.mem_singleton.mp hv']; exact ⟨c, by simp, Finset.mem_insert_self c _⟩
              · have hnrb : ¬ H.Adj r b := fun h => hboth ⟨h, hrc⟩
                have hb_sub : (H.neighborFinset b).erase a ⊆ R.erase r := fun w hw => by
                  have hwa : w ≠ a := (Finset.mem_erase.mp hw).1
                  have hbw : H.Adj b w := (H.mem_neighborFinset b w).mp (Finset.mem_erase.mp hw).2
                  refine Finset.mem_erase.mpr ⟨fun h => hnrb (h ▸ hbw.symm), Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩⟩
                  intro hmem
                  rcases Finset.mem_insert.mp hmem with hwa' | hwN
                  · exact hwa hwa'
                  · rw [hNbc] at hwN
                    rcases Finset.mem_insert.mp hwN with hwb' | hw'
                    · exact H.loopless.irrefl b (hwb' ▸ hbw)
                    · rw [Finset.mem_singleton.mp hw'] at hbw; exact hbc_adj hbw
                have hdb3 := hmin b hba; rw [← H.card_neighborFinset_eq_degree] at hdb3
                have hb_eq : (H.neighborFinset b).erase a = R.erase r :=
                  Finset.eq_of_subset_of_card_le hb_sub (by
                    rw [Finset.card_erase_of_mem ((H.mem_neighborFinset b a).mpr hab.symm),
                      Finset.card_erase_of_mem hrR]; omega)
                have hdc3 := hmin c hca; rw [← H.card_neighborFinset_eq_degree] at hdc3
                have hcr2 : ∃ r2 ∈ R.erase r, H.Adj c r2 := by
                  by_contra hnot; push Not at hnot
                  have hc_sub : H.neighborFinset c ⊆ {a, r} := fun w hw => by
                    have hcw : H.Adj c w := (H.mem_neighborFinset c w).mp hw
                    by_cases hwR : w ∈ R
                    · by_cases hwr : w = r
                      · exact Finset.mem_insert_of_mem (hwr ▸ Finset.mem_singleton_self r)
                      · exact absurd hcw (hnot w (Finset.mem_erase.mpr ⟨hwr, hwR⟩))
                    · have hm : w ∈ insert a (H.neighborFinset a) := by
                        by_contra hnot'; exact hwR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot'⟩)
                      rcases Finset.mem_insert.mp hm with hwa' | hwN
                      · rw [hwa']; exact Finset.mem_insert_self a _
                      · rw [hNbc] at hwN
                        rcases Finset.mem_insert.mp hwN with rfl | hw'
                        · exact absurd hcw.symm hbc_adj
                        · rw [Finset.mem_singleton.mp hw'] at hcw; exact absurd hcw (H.loopless.irrefl c)
                  have hc := Finset.card_le_card hc_sub
                  have := Finset.card_insert_le a {r}; rw [Finset.card_singleton] at this; omega
                obtain ⟨r2, hr2_mem, hcr2⟩ := hcr2
                have hbr2 : H.Adj b r2 := (H.mem_neighborFinset b r2).mp (Finset.mem_erase.mp (hb_eq ▸ hr2_mem)).2
                have hrr2 : H.Adj r r2 := ((H.mem_neighborFinset r r2).mp (Finset.mem_inter.mp (hr_eq_R ▸ hr2_mem)).1)
                refine ⟨{a, b, r2}, Finset.mem_insert_self a _, ?_, isConnectedSet_triple_of_adj H hab hbr2, fun v => ?_⟩
                · have := Finset.card_insert_le a {b, r2}; have := Finset.card_insert_le b {r2}; rw [Finset.card_singleton] at *; omega
                · by_cases hvR : v ∈ R
                  · by_cases hvr : v = r
                    · rw [hvr]; exact ⟨r2, by simp, Finset.mem_insert_of_mem ((H.mem_neighborFinset r r2).mpr hrr2)⟩
                    · have hbv : H.Adj b v := (H.mem_neighborFinset b v).mp (Finset.mem_erase.mp (hb_eq ▸ Finset.mem_erase.mpr ⟨hvr, hvR⟩)).2
                      exact ⟨b, by simp, Finset.mem_insert_of_mem ((H.mem_neighborFinset v b).mpr hbv.symm)⟩
                  · have hm : v ∈ insert a (H.neighborFinset a) := by
                      by_contra hnot'; exact hvR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot'⟩)
                    rcases Finset.mem_insert.mp hm with hva | hvN
                    · rw [hva]; exact ⟨a, by simp, Finset.mem_insert_self a _⟩
                    · rw [hNbc] at hvN
                      rcases Finset.mem_insert.mp hvN with hvb | hv'
                      · rw [hvb]; exact ⟨b, by simp, Finset.mem_insert_self b _⟩
                      · rw [Finset.mem_singleton.mp hv']
                        exact ⟨r2, by simp, Finset.mem_insert_of_mem ((H.mem_neighborFinset c r2).mpr hcr2)⟩
        · -- Every r ∈ R has ≤ 1 neighbor in R, hence hits BOTH b and c! D = {b, a, c}
          push Not at hexR
          have hr_both : ∀ r ∈ R, H.Adj r b ∧ H.Adj r c := fun r hr => by
            have hrp := hR_prop r hr
            have hle1 := hexR r hr
            have hsub : H.neighborFinset r ⊆ (H.neighborFinset r ∩ R) ∪ {b, c} := fun w hw => by
              have hrw : H.Adj r w := (H.mem_neighborFinset r w).mp hw
              by_cases hwR : w ∈ R
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwR⟩)
              · refine Finset.mem_union_right _ ?_
                have hm : w ∈ insert a (H.neighborFinset a) := by
                  by_contra hnot; exact hwR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot⟩)
                rcases Finset.mem_insert.mp hm with rfl | hwN
                · exact absurd hrw.symm hrp.2.2.2
                · rw [hNbc] at hwN; exact hwN
            have hdr := hmin r hrp.1; rw [← H.card_neighborFinset_eq_degree] at hdr
            have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            have hb_in : b ∈ H.neighborFinset r := by
              by_contra hnot
              have hsub2 : H.neighborFinset r ⊆ (H.neighborFinset r ∩ R) ∪ {c} := fun w hw => by
                rcases Finset.mem_union.mp (hsub hw) with hw1 | hw2
                · exact Finset.mem_union_left _ hw1
                · rcases Finset.mem_insert.mp hw2 with rfl | hw3
                  · exact absurd hw hnot
                  · exact Finset.mem_union_right _ hw3
              have hc2 := (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
              rw [Finset.card_singleton] at hc2; omega
            have hc_in : c ∈ H.neighborFinset r := by
              by_contra hnot
              have hsub2 : H.neighborFinset r ⊆ (H.neighborFinset r ∩ R) ∪ {b} := fun w hw => by
                rcases Finset.mem_union.mp (hsub hw) with hw1 | hw2
                · exact Finset.mem_union_left _ hw1
                · rcases Finset.mem_insert.mp hw2 with hwb | hw3
                  · exact Finset.mem_union_right _ (hwb ▸ Finset.mem_singleton_self b)
                  · rw [Finset.mem_singleton.mp hw3] at hw; exact absurd hw hnot
              have hc2 := (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
              rw [Finset.card_singleton] at hc2; omega
            exact ⟨(H.mem_neighborFinset r b).mp hb_in, (H.mem_neighborFinset r c).mp hc_in⟩
          refine ⟨{b, a, c}, by simp, ?_, isConnectedSet_triple_of_adj H hab.symm hac, fun v => ?_⟩
          · have := Finset.card_insert_le b {a, c}; have := Finset.card_insert_le a {c}; rw [Finset.card_singleton] at *; omega
          · by_cases hvR : v ∈ R
            · exact ⟨b, by simp, Finset.mem_insert_of_mem ((H.mem_neighborFinset v b).mpr (hr_both v hvR).1)⟩
            · have hm : v ∈ insert a (H.neighborFinset a) := by
                by_contra hnot; exact hvR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩)
              rcases Finset.mem_insert.mp hm with hva | hvN
              · rw [hva]; exact ⟨a, by simp, Finset.mem_insert_self a _⟩
              · rw [hNbc] at hvN
                rcases Finset.mem_insert.mp hvN with hvb | hv'
                · rw [hvb]; exact ⟨b, by simp, Finset.mem_insert_self b _⟩
                · rw [Finset.mem_singleton.mp hv']; exact ⟨c, by simp, Finset.mem_insert_self c _⟩

/-- Helper: lift `PathVec (G.induce C) k` to `PathVec G k`. -/
private def liftPathVec {G : SimpleGraph V} {C : Finset V} {k : ℕ}
    (P : PathVec (G.induce (C : Set V)) k) : PathVec G k where
  f i := (P.f i).1
  inj _ _ h := P.inj (Subtype.ext h)
  adj i := P.adj i

private lemma c0_path_z_end_close (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u x : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (C0 : Finset V) (hzC0 : z ∈ C0) (huC0 : u ∉ C0) (hC0_6 : 6 ≤ C0.card)
    (hclosed : ∀ v ∈ C0, G.neighborFinset v ⊆ insert u C0)
    (P : PathVec G (C0.card - 1))
    (hcover : ∀ i, P.f i ∈ C0) (hsurj : ∀ v ∈ C0, ∃ i, P.f i = v)
    (hP0z : P.f 0 = z)
    (hx_eq : P.f ⟨C0.card - 2, by omega⟩ = x) (hux : G.Adj u x)
    (hx_deg2 : (G.neighborFinset x ∩ C0).card = 2)
    (hnu0 : ¬ G.Adj u (P.f 0)) (hnulast : ¬ G.Adj u (P.f (Fin.last (C0.card - 1))))
    (hnocyc : ¬ G.Adj (P.f 0) (P.f (Fin.last (C0.card - 1)))) :
    CompCDS_k G C0 u 3 ∨ HasHamPathFromNu G C0 u := by
  let m := C0.card
  have hm6 : 6 ≤ m := hC0_6
  have hm_eq : m = C0.card := rfl
  let last := P.f (Fin.last (m - 1))
  have hlast_ne_z : last ≠ z := by
    intro h; rw [← hP0z] at h
    have := congrArg Fin.val (P.inj h); dsimp [Fin.last] at this; omega
  have hlast_deg3 : 3 ≤ (G.neighborFinset last ∩ C0).card := by
    have hd3 := hrest last hlast_ne_z
    rw [← G.card_neighborFinset_eq_degree] at hd3
    have hsub : G.neighborFinset last ⊆ G.neighborFinset last ∩ C0 := fun w hw => by
      have hlw : G.Adj last w := (G.mem_neighborFinset last w).mp hw
      have hw_ins := hclosed last (hcover _) hw
      rcases Finset.mem_insert.mp hw_ins with rfl | hwC
      · exact absurd hlw.symm hnulast
      · exact Finset.mem_inter.mpr ⟨hw, hwC⟩
    exact hd3.trans (Finset.card_le_card hsub)
  by_cases hex_i : ∃ i : ℕ, ∃ (hi1 : 1 ≤ i) (hi5 : i ≤ m - 5),
      G.Adj last (P.f ⟨i, by dsimp [m] at hi5; omega⟩)
  · obtain ⟨i, hi1, hi5, hlast_i⟩ := hex_i
    let g : Fin ((m - 1) + 1) → V := fun t =>
      if h : t.1 ≤ m - 2 - i then P.f ⟨i + 1 + t.1, by dsimp [m] at *; omega⟩
      else P.f ⟨m - 1 - t.1, by dsimp [m] at *; omega⟩
    have hginj : Function.Injective g := by
      intro a b hab
      dsimp only [g] at hab
      split_ifs at hab <;> have h := congrArg Fin.val (P.inj hab) <;> dsimp at h <;> exact Fin.ext (by omega)
    have hgadj : ∀ t : Fin (m - 1), G.Adj (g t.castSucc) (g t.succ) := fun t => by
      dsimp only [g]; simp only [Fin.val_castSucc, Fin.val_succ]
      by_cases h1 : t.1 + 1 ≤ m - 2 - i
      · rw [dif_pos (by omega), dif_pos h1]
        have := P.adj ⟨i + 1 + t.1, by dsimp [m] at *; omega⟩
        convert this using 2 <;> exact Fin.ext (by simp; try omega)
      · by_cases h2 : t.1 ≤ m - 2 - i
        · rw [dif_pos h2, dif_neg h1]
          have h1e : (⟨i + 1 + t.1, by dsimp [m] at *; omega⟩ : Fin ((m - 1) + 1)) = Fin.last (m - 1) :=
            Fin.ext (by simp [Fin.last]; omega)
          have h2e : (⟨m - 1 - (t.1 + 1), by dsimp [m] at *; omega⟩ : Fin ((m - 1) + 1)) = ⟨i, by dsimp [m] at *; omega⟩ :=
            Fin.ext (by simp; omega)
          rw [h1e, h2e]; exact hlast_i
        · rw [dif_neg (by omega), dif_neg (by omega)]
          have := (P.adj ⟨m - 2 - t.1, by dsimp [m] at *; omega⟩).symm
          convert this using 2 <;> exact Fin.ext (by simp; try omega)
    let Q : PathVec G (m - 1) := ⟨g, hginj, hgadj⟩
    have hQcover : ∀ k, Q.f k ∈ C0 := fun k => by dsimp [Q, g]; split_ifs <;> exact hcover _
    have hQsurj : ∀ v ∈ C0, ∃ k, Q.f k = v := fun v hv => by
      obtain ⟨k, hk⟩ := hsurj v hv
      by_cases hk1 : i + 1 ≤ k.1
      · refine ⟨⟨k.1 - (i + 1), by dsimp [m] at *; omega⟩, ?_⟩
        dsimp [Q, g]; rw [dif_pos (by omega), ← hk]; congr 1; exact Fin.ext (by simp; try omega)
      · refine ⟨⟨m - 1 - k.1, by dsimp [m] at *; omega⟩, ?_⟩
        dsimp [Q, g]; rw [dif_neg (by omega), ← hk]; congr 1; exact Fin.ext (by simp; try omega)
    by_cases huQ0 : G.Adj u (Q.f 0)
    · exact Or.inr ⟨Q, hQcover, hQsurj, huQ0⟩
    · refine Or.inl (compCDS_k_of_compCDS G (by omega) ?_)
      have hQ0_eq : Q.f 0 = P.f ⟨i + 1, by dsimp [m] at *; omega⟩ := by
        dsimp [Q, g]
      have hQ0_nez : Q.f 0 ≠ z := by
        rw [hQ0_eq, ← hP0z]; intro h
        have := congrArg Fin.val (P.inj h); dsimp at this; omega
      have hQ0_deg3 : 3 ≤ (G.neighborFinset (Q.f 0) ∩ C0).card := by
        have hd3 := hrest (Q.f 0) hQ0_nez
        rw [← G.card_neighborFinset_eq_degree] at hd3
        have hsub : G.neighborFinset (Q.f 0) ⊆ G.neighborFinset (Q.f 0) ∩ C0 := fun w hw => by
          have hqw : G.Adj (Q.f 0) w := (G.mem_neighborFinset (Q.f 0) w).mp hw
          rcases Finset.mem_insert.mp (hclosed (Q.f 0) (hQcover 0) hw) with rfl | hwC
          · exact absurd hqw.symm huQ0
          · exact Finset.mem_inter.mpr ⟨hw, hwC⟩
        exact hd3.trans (Finset.card_le_card hsub)
      let jQ : Fin ((m - 1) + 1) := ⟨m - 3 - i, by dsimp [m] at *; omega⟩
      have hxQ : Q.f jQ = x := by
        dsimp [Q, g, jQ]; rw [dif_pos (by omega), ← hx_eq]; congr 1; exact Fin.ext (by simp; try omega)
      exact case3_path_sub3b C0 u x m Q rfl huC0 hux hQcover hQsurj jQ (by dsimp [jQ]; omega)
        (by dsimp [jQ]; omega) hxQ hx_deg2 hQ0_deg3
  · push Not at hex_i
    have hlast_sub : G.neighborFinset last ∩ C0 ⊆ {P.f ⟨m - 4, by omega⟩, P.f ⟨m - 3, by omega⟩, x} := by
      intro w hw
      have hlw : G.Adj last w := (G.mem_neighborFinset last w).mp (Finset.mem_inter.mp hw).1
      obtain ⟨k, rfl⟩ := hsurj w (Finset.mem_inter.mp hw).2
      have hk_ne_0 : k.1 ≠ 0 := fun h0 => by
        have hke : k = 0 := Fin.ext h0
        rw [hke] at hlw; exact hnocyc hlw.symm
      have hk_ne_last : k.1 ≠ m - 1 := fun hl => by
        have hke : k = Fin.last (m - 1) := Fin.ext (by simp [Fin.last]; exact hl)
        rw [hke] at hlw; exact G.loopless.irrefl last hlw
      have hk_ge : m - 4 ≤ k.1 := by
        by_contra hlt
        exact hex_i k.1 (by omega) (by omega) (by convert hlw)
      have hk_cases : k.1 = m - 4 ∨ k.1 = m - 3 ∨ k.1 = m - 2 := by dsimp [m] at *; omega
      rcases hk_cases with hk4 | hk3 | hk2
      · rw [show k = ⟨m - 4, by omega⟩ from Fin.ext hk4]; simp
      · rw [show k = ⟨m - 3, by omega⟩ from Fin.ext hk3]; simp
      · rw [show k = ⟨m - 2, by omega⟩ from Fin.ext hk2, hx_eq]; simp
    have hlast_eq : G.neighborFinset last ∩ C0 = {P.f ⟨m - 4, by omega⟩, P.f ⟨m - 3, by omega⟩, x} :=
      Finset.eq_of_subset_of_card_le hlast_sub (by
        have := Finset.card_insert_le (P.f ⟨m - 4, by omega⟩) {P.f ⟨m - 3, by omega⟩, x}
        have := Finset.card_insert_le (P.f ⟨m - 3, by omega⟩) {x}
        rw [Finset.card_singleton] at *; omega)
    have hlast_m4 : G.Adj last (P.f ⟨m - 4, by omega⟩) := by
      have hmem : P.f ⟨m - 4, by omega⟩ ∈ G.neighborFinset last ∩ C0 := hlast_eq ▸ by simp
      exact (G.mem_neighborFinset last _).mp (Finset.mem_inter.mp hmem).1
    have close_minus3 : ∀ (a b c : V), a ∈ C0 → b ∈ C0 → c ∈ C0 →
        a ≠ b → a ≠ c → b ≠ c →
        IsConnectedSet G (insert u (C0 \ {a, b, c})) →
        (∀ v ∈ ({a, b, c} : Finset V), ∃ d ∈ insert u (C0 \ {a, b, c}), d ∈ closedN G v) →
        CompCDS_k G C0 u 3 := by
      intro a b c haC hbC hcC hab hac hbc hconn hdom3
      let E0 := C0 \ {a, b, c}
      have hcard3 : ({a, b, c} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
      have hsub3 : ({a, b, c} : Finset V) ⊆ C0 := fun v hv => by
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact haC
        · rcases Finset.mem_insert.mp hv' with rfl | hv''
          · exact hbC
          · rw [Finset.mem_singleton.mp hv'']; exact hcC
      have hEcard : E0.card + 3 ≤ C0.card := by
        have h1 := Finset.card_sdiff_add_card_eq_card hsub3
        rw [hcard3] at h1
        change E0.card + 3 = C0.card at h1
        omega
      refine ⟨E0, Finset.sdiff_subset, hEcard, hconn, fun v hv => ?_⟩
      by_cases hv3 : v ∈ ({a, b, c} : Finset V)
      · exact hdom3 v hv3
      · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hv, hv3⟩), Finset.mem_insert_self v _⟩
    let p1 := P.f ⟨1, by omega⟩
    have hp1_nez : p1 ≠ z := fun h => by
      rw [← hP0z] at h; have := congrArg Fin.val (P.inj h); dsimp at this; omega
    have hp1_not_x_adj : ¬ G.Adj p1 x := by
      intro h
      have hmem_m3 : P.f ⟨m - 3, by omega⟩ ∈ G.neighborFinset x ∩ C0 := by
        rw [Finset.mem_inter, G.mem_neighborFinset]
        exact ⟨by rw [← hx_eq]; convert (P.adj ⟨m - 3, by omega⟩).symm using 2 <;> exact Fin.ext (by simp; try omega), hcover _⟩
      have hmem_last : last ∈ G.neighborFinset x ∩ C0 := by
        rw [Finset.mem_inter, G.mem_neighborFinset]
        exact ⟨by rw [← hx_eq]; convert P.adj ⟨m - 2, by omega⟩ using 2 <;> exact Fin.ext (by simp [Fin.last]; try omega), hcover _⟩
      have hne_m3_last : P.f ⟨m - 3, by omega⟩ ≠ last := fun heq => by
        have := congrArg Fin.val (P.inj heq); dsimp [Fin.last] at this; omega
      have hsub2 : ({P.f ⟨m - 3, by omega⟩, last} : Finset V) ⊆ G.neighborFinset x ∩ C0 := fun w hw => by
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hmem_m3
        · rw [Finset.mem_singleton.mp hw']; exact hmem_last
      have hx_eq2 := Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hne_m3_last]; omega)
      have hp1_in : p1 ∈ G.neighborFinset x ∩ C0 :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x p1).mpr h.symm, hcover _⟩
      rw [← hx_eq2] at hp1_in
      rcases Finset.mem_insert.mp hp1_in with h1 | h2
      · have := congrArg Fin.val (P.inj h1); dsimp at this; omega
      · rw [Finset.mem_singleton] at h2; have := congrArg Fin.val (P.inj h2); dsimp [Fin.last] at this; omega
    have hp1_deg3 : 3 ≤ G.degree p1 := hrest p1 hp1_nez
    rw [← G.card_neighborFinset_eq_degree] at hp1_deg3
    have hp1_has_w : ∃ w ∈ G.neighborFinset p1, w ≠ P.f 0 ∧ w ≠ P.f ⟨2, by omega⟩ := by
      by_contra hnot; push Not at hnot
      have hsub : G.neighborFinset p1 ⊆ {P.f 0, P.f ⟨2, by omega⟩} := fun w hw => by
        by_cases h0 : w = P.f 0
        · rw [h0]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hnot w hw h0))
      have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      rw [Finset.card_singleton] at hc; omega
    obtain ⟨w, hw_mem, hw_ne0, hw_ne2⟩ := hp1_has_w
    have hp1w : G.Adj p1 w := (G.mem_neighborFinset p1 w).mp hw_mem
    have hw_ins := hclosed p1 (hcover _) hw_mem
    have h0m4 : P.f 0 ≠ P.f ⟨m - 4, by omega⟩ := fun h => by
      have := congrArg Fin.val (P.inj h); dsimp at this; omega
    have h0m3 : P.f 0 ≠ P.f ⟨m - 3, by omega⟩ := fun h => by
      have := congrArg Fin.val (P.inj h); dsimp at this; omega
    have hm4m3 : P.f ⟨m - 4, by omega⟩ ≠ P.f ⟨m - 3, by omega⟩ := fun h => by
      have := congrArg Fin.val (P.inj h); dsimp at this; omega
    have h0last : P.f 0 ≠ last := fun h => by
      have := congrArg Fin.val (P.inj h); dsimp [Fin.last] at this; omega
    have hm4last : P.f ⟨m - 4, by omega⟩ ≠ last := fun h => by
      have := congrArg Fin.val (P.inj h); dsimp [Fin.last] at this; omega
    have h02 : P.f 0 ≠ P.f ⟨2, by omega⟩ := fun h => by
      have := congrArg Fin.val (P.inj h); dsimp at this; omega
    have h2m3 : P.f ⟨2, by omega⟩ ≠ P.f ⟨m - 3, by omega⟩ := fun h => by
      have := congrArg Fin.val (P.inj h); dsimp at this; omega
    have path_reach_seg : ∀ (E' : Finset V) (a b : ℕ) (hab : a ≤ b) (hbm : b ≤ m - 1),
        (∀ (t : ℕ) (ht1 : a ≤ t) (ht2 : t ≤ b), P.f ⟨t, by dsimp [m] at hbm; omega⟩ ∈ E') →
        ReachIn G E' (P.f ⟨a, by dsimp [m] at hab hbm; omega⟩) (P.f ⟨b, by dsimp [m] at hbm; omega⟩) := by
      intro E' a b hab hbm hseg
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
      subst hd
      induction d with
      | zero => exact rIn_refl G E' (hseg a (le_refl a) (by omega))
      | succ d ih =>
        have h1 := ih (by omega) (by dsimp [m] at *; omega) (fun t ht1 ht2 => hseg t ht1 (by omega))
        have hstep := rIn_step G E' (hseg (a + d) (by omega) (by omega))
          (hseg (a + d + 1) (by omega) (by omega))
          (by convert P.adj ⟨a + d, by dsimp [m] at hbm; omega⟩ using 2 <;> exact Fin.ext (by simp; try omega))
        exact rIn_trans G E' h1 hstep
    rcases Finset.mem_insert.mp hw_ins with hwu | hwC
    · rw [hwu] at hp1w
      let E0 := C0 \ {P.f 0, P.f ⟨m - 4, by dsimp [m] at *; omega⟩, P.f ⟨m - 3, by dsimp [m] at *; omega⟩}
      have huE : u ∈ insert u E0 := Finset.mem_insert_self u _
      have hx_in : x ∈ insert u E0 := Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hx_eq ▸ hcover _, by
        intro hm; rw [← hx_eq] at hm
        rcases Finset.mem_insert.mp hm with h1 | hm'
        · have := congrArg Fin.val (P.inj h1); dsimp at this; omega
        · rcases Finset.mem_insert.mp hm' with h2 | h3
          · have := congrArg Fin.val (P.inj h2); dsimp at this; omega
          · rw [Finset.mem_singleton] at h3; have := congrArg Fin.val (P.inj h3); dsimp at this; omega⟩)
      have hlast_in : last ∈ insert u E0 := Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hcover _, by
        intro hm
        rcases Finset.mem_insert.mp hm with h1 | hm'
        · exact h0last h1.symm
        · rcases Finset.mem_insert.mp hm' with h2 | h3
          · exact hm4last h2.symm
          · rw [Finset.mem_singleton] at h3; have := congrArg Fin.val (P.inj h3); dsimp [Fin.last] at this; omega⟩)
      have hseg_in : ∀ (t : ℕ) (ht1 : 1 ≤ t) (ht5 : t ≤ m - 5), P.f ⟨t, by dsimp [m] at ht5; omega⟩ ∈ insert u E0 := fun t ht1 ht5 =>
        Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hcover _, by
          intro hm
          rcases Finset.mem_insert.mp hm with h1 | hm'
          · have := congrArg Fin.val (P.inj h1); dsimp at this; omega
          · rcases Finset.mem_insert.mp hm' with h2 | h3
            · have := congrArg Fin.val (P.inj h2); dsimp at this; omega
            · rw [Finset.mem_singleton] at h3; have := congrArg Fin.val (P.inj h3); dsimp at this; omega⟩)
      have hreach_u : ∀ v ∈ insert u E0, ReachIn G (insert u E0) v u := fun v hv => by
        rcases Finset.mem_insert.mp hv with rfl | hvE
        · exact rIn_refl G _ huE
        · obtain ⟨k, rfl⟩ := hsurj v (Finset.mem_sdiff.mp hvE).1
          have hnot3 := (Finset.mem_sdiff.mp hvE).2
          have hk0 : k.1 ≠ 0 := fun h => hnot3 (by have heq : k = 0 := Fin.ext h; rw [heq]; exact Finset.mem_insert_self _ _)
          have hkm4 : k.1 ≠ m - 4 := fun h => hnot3 (by have heq : k = ⟨m - 4, by dsimp [m] at *; omega⟩ := Fin.ext h; rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          have hkm3 : k.1 ≠ m - 3 := fun h => hnot3 (by have heq : k = ⟨m - 3, by dsimp [m] at *; omega⟩ := Fin.ext h; rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          by_cases hk5 : k.1 ≤ m - 5
          · have h1k := path_reach_seg (insert u E0) 1 k.1 (by omega) (by omega) (fun t ht1 ht2 => hseg_in t ht1 (by omega))
            have h1u : ReachIn G (insert u E0) p1 u := rIn_step G _ (hseg_in 1 (le_refl 1) (by omega)) huE hp1w
            exact rIn_trans G _ (rIn_symm G _ h1k) h1u
          · have hk_or : k.1 = m - 2 ∨ k.1 = m - 1 := by dsimp [m] at *; omega
            rcases hk_or with hk2 | hk1
            · rw [show P.f k = x from by rw [← hx_eq]; congr 1; exact Fin.ext hk2]
              exact rIn_step G _ hx_in huE hux.symm
            · rw [show P.f k = last from by congr 1; exact Fin.ext (by simp [Fin.last]; exact hk1)]
              have hlast_x : G.Adj last x := by
                rw [← hx_eq]; convert (P.adj ⟨m - 2, by dsimp [m] at *; omega⟩).symm using 2 <;> exact Fin.ext (by simp [Fin.last]; try omega)
              exact rIn_trans G _ (rIn_step G _ hlast_in hx_in hlast_x) (rIn_step G _ hx_in huE hux.symm)
      refine Or.inl (close_minus3 (P.f 0) (P.f ⟨m - 4, by dsimp [m] at *; omega⟩) (P.f ⟨m - 3, by dsimp [m] at *; omega⟩)
        (hcover _) (hcover _) (hcover _) h0m4 h0m3 hm4m3 ⟨⟨u, huE⟩, fun a ha b hb =>
          rIn_trans G _ (hreach_u a ha) (rIn_symm G _ (hreach_u b hb))⟩ (fun v hv => ?_))
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact ⟨p1, hseg_in 1 (le_refl 1) (by omega), Finset.mem_insert_of_mem
          ((G.mem_neighborFinset (P.f 0) p1).mpr (by convert P.adj ⟨0, by dsimp [m] at *; omega⟩ using 2 <;> exact Fin.ext (by simp)))⟩
      · rcases Finset.mem_insert.mp hv' with rfl | hv''
        · exact ⟨last, hlast_in, Finset.mem_insert_of_mem ((G.mem_neighborFinset _ last).mpr hlast_m4.symm)⟩
        · rw [Finset.mem_singleton.mp hv'']
          exact ⟨x, hx_in, Finset.mem_insert_of_mem ((G.mem_neighborFinset _ x).mpr (by
            rw [← hx_eq]; convert P.adj ⟨m - 3, by dsimp [m] at *; omega⟩ using 2 <;> exact Fin.ext (by simp; try omega)))⟩
    · obtain ⟨i, rfl⟩ := hsurj w hwC
      have hi_ne0 : i.1 ≠ 0 := fun h => hw_ne0 (by congr 1; exact Fin.ext h)
      have hi_ne1 : i.1 ≠ 1 := fun h => by
        have : P.f i = p1 := by congr 1; exact Fin.ext h
        rw [this] at hp1w; exact G.loopless.irrefl p1 hp1w
      have hi_ne2 : i.1 ≠ 2 := fun h => hw_ne2 (by congr 1; exact Fin.ext h)
      have hi_nex : i.1 ≠ m - 2 := fun h => by
        have : P.f i = x := by rw [← hx_eq]; congr 1; exact Fin.ext h
        exact hp1_not_x_adj (this ▸ hp1w)
      by_cases hi_last : i.1 = m - 1
      · let E0 := C0 \ {P.f 0, P.f ⟨m - 4, by dsimp [m] at *; omega⟩, P.f ⟨m - 3, by dsimp [m] at *; omega⟩}
        have huE : u ∈ insert u E0 := Finset.mem_insert_self u _
        have hx_in : x ∈ insert u E0 := Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hx_eq ▸ hcover _, by
          intro hm; rw [← hx_eq] at hm
          rcases Finset.mem_insert.mp hm with h1 | hm'
          · have := congrArg Fin.val (P.inj h1); dsimp at this; omega
          · rcases Finset.mem_insert.mp hm' with h2 | h3
            · have := congrArg Fin.val (P.inj h2); dsimp at this; omega
            · rw [Finset.mem_singleton] at h3; have := congrArg Fin.val (P.inj h3); dsimp at this; omega⟩)
        have hlast_in : last ∈ insert u E0 := Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hcover _, by
          intro hm
          rcases Finset.mem_insert.mp hm with h1 | hm'
          · exact h0last h1.symm
          · rcases Finset.mem_insert.mp hm' with h2 | h3
            · exact hm4last h2.symm
            · rw [Finset.mem_singleton] at h3; have := congrArg Fin.val (P.inj h3); dsimp [Fin.last] at this; omega⟩)
        have hseg_in : ∀ (t : ℕ) (ht1 : 1 ≤ t) (ht5 : t ≤ m - 5), P.f ⟨t, by dsimp [m] at ht5; omega⟩ ∈ insert u E0 := fun t ht1 ht5 =>
          Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hcover _, by
            intro hm
            rcases Finset.mem_insert.mp hm with h1 | hm'
            · have := congrArg Fin.val (P.inj h1); dsimp at this; omega
            · rcases Finset.mem_insert.mp hm' with h2 | h3
              · have := congrArg Fin.val (P.inj h2); dsimp at this; omega
              · rw [Finset.mem_singleton] at h3; have := congrArg Fin.val (P.inj h3); dsimp at this; omega⟩)
        have hlast_x : G.Adj last x := by
          rw [← hx_eq]; convert (P.adj ⟨m - 2, by dsimp [m] at *; omega⟩).symm using 2 <;> exact Fin.ext (by simp [Fin.last]; try omega)
        have hp1_last : G.Adj p1 last := by convert hp1w using 2; exact Fin.ext (by simp [Fin.last]; exact hi_last.symm)
        have hreach_u : ∀ v ∈ insert u E0, ReachIn G (insert u E0) v u := fun v hv => by
          rcases Finset.mem_insert.mp hv with rfl | hvE
          · exact rIn_refl G _ huE
          · obtain ⟨k, rfl⟩ := hsurj v (Finset.mem_sdiff.mp hvE).1
            have hnot3 := (Finset.mem_sdiff.mp hvE).2
            have hk0 : k.1 ≠ 0 := fun h => hnot3 (by have heq : k = 0 := Fin.ext h; rw [heq]; exact Finset.mem_insert_self _ _)
            have hkm4 : k.1 ≠ m - 4 := fun h => hnot3 (by have heq : k = ⟨m - 4, by dsimp [m] at *; omega⟩ := Fin.ext h; rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            have hkm3 : k.1 ≠ m - 3 := fun h => hnot3 (by have heq : k = ⟨m - 3, by dsimp [m] at *; omega⟩ := Fin.ext h; rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            by_cases hk5 : k.1 ≤ m - 5
            · have h1k := path_reach_seg (insert u E0) 1 k.1 (by omega) (by omega) (fun t ht1 ht2 => hseg_in t ht1 (by omega))
              have h1u : ReachIn G (insert u E0) p1 u :=
                rIn_trans G _ (rIn_step G _ (hseg_in 1 (le_refl 1) (by omega)) hlast_in hp1_last)
                  (rIn_trans G _ (rIn_step G _ hlast_in hx_in hlast_x) (rIn_step G _ hx_in huE hux.symm))
              exact rIn_trans G _ (rIn_symm G _ h1k) h1u
            · have hk_or : k.1 = m - 2 ∨ k.1 = m - 1 := by dsimp [m] at *; omega
              rcases hk_or with hk2 | hk1
              · rw [show P.f k = x from by rw [← hx_eq]; congr 1; exact Fin.ext hk2]
                exact rIn_step G _ hx_in huE hux.symm
              · rw [show P.f k = last from by congr 1; exact Fin.ext (by simp [Fin.last]; exact hk1)]
                exact rIn_trans G _ (rIn_step G _ hlast_in hx_in hlast_x) (rIn_step G _ hx_in huE hux.symm)
        refine Or.inl (close_minus3 (P.f 0) (P.f ⟨m - 4, by omega⟩) (P.f ⟨m - 3, by omega⟩)
          (hcover _) (hcover _) (hcover _) h0m4 h0m3 hm4m3 ⟨⟨u, huE⟩, fun a ha b hb =>
            rIn_trans G _ (hreach_u a ha) (rIn_symm G _ (hreach_u b hb))⟩ (fun v hv => ?_))
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact ⟨p1, hseg_in 1 (le_refl 1) (by omega), Finset.mem_insert_of_mem
            ((G.mem_neighborFinset (P.f 0) p1).mpr (by convert P.adj ⟨0, by omega⟩ using 2 <;> exact Fin.ext (by simp)))⟩
        · rcases Finset.mem_insert.mp hv' with rfl | hv''
          · exact ⟨last, hlast_in, Finset.mem_insert_of_mem ((G.mem_neighborFinset _ last).mpr hlast_m4.symm)⟩
          · rw [Finset.mem_singleton.mp hv'']
            exact ⟨x, hx_in, Finset.mem_insert_of_mem ((G.mem_neighborFinset _ x).mpr (by
              rw [← hx_eq]; convert P.adj ⟨m - 3, by dsimp [m] at *; omega⟩ using 2 <;> exact Fin.ext (by simp; try omega)))⟩
      · by_cases hi_m3 : i.1 = m - 3
        · let E0 := C0 \ {P.f 0, P.f ⟨m - 4, by dsimp [m] at *; omega⟩, last}
          have huE : u ∈ insert u E0 := Finset.mem_insert_self u _
          have hx_in : x ∈ insert u E0 := Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hx_eq ▸ hcover _, by
            intro hm; rw [← hx_eq] at hm
            rcases Finset.mem_insert.mp hm with h1 | hm'
            · have := congrArg Fin.val (P.inj h1); dsimp at this; omega
            · rcases Finset.mem_insert.mp hm' with h2 | h3
              · have := congrArg Fin.val (P.inj h2); dsimp at this; omega
              · rw [Finset.mem_singleton] at h3; have := congrArg Fin.val (P.inj h3); dsimp [Fin.last] at this; omega⟩)
          have hm3_in : P.f ⟨m - 3, by dsimp [m] at *; omega⟩ ∈ insert u E0 := Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hcover _, by
            intro hm
            rcases Finset.mem_insert.mp hm with h1 | hm'
            · exact h0m3 h1.symm
            · rcases Finset.mem_insert.mp hm' with h2 | h3
              · exact hm4m3 h2.symm
              · rw [Finset.mem_singleton] at h3; have := congrArg Fin.val (P.inj h3); dsimp [Fin.last] at this; omega⟩)
          have hseg_in : ∀ (t : ℕ) (ht1 : 1 ≤ t) (ht5 : t ≤ m - 5), P.f ⟨t, by dsimp [m] at ht5; omega⟩ ∈ insert u E0 := fun t ht1 ht5 =>
            Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hcover _, by
              intro hm
              rcases Finset.mem_insert.mp hm with h1 | hm'
              · have := congrArg Fin.val (P.inj h1); dsimp at this; omega
              · rcases Finset.mem_insert.mp hm' with h2 | h3
                · have := congrArg Fin.val (P.inj h2); dsimp at this; omega
                · rw [Finset.mem_singleton] at h3; have := congrArg Fin.val (P.inj h3); dsimp [Fin.last] at this; omega⟩)
          have hm3_x : G.Adj (P.f ⟨m - 3, by dsimp [m] at *; omega⟩) x := by
            rw [← hx_eq]; convert P.adj ⟨m - 3, by dsimp [m] at *; omega⟩ using 2 <;> exact Fin.ext (by simp; try omega)
          have hp1_m3 : G.Adj p1 (P.f ⟨m - 3, by dsimp [m] at *; omega⟩) := by convert hp1w using 2; exact Fin.ext hi_m3.symm
          have hreach_u : ∀ v ∈ insert u E0, ReachIn G (insert u E0) v u := fun v hv => by
            rcases Finset.mem_insert.mp hv with rfl | hvE
            · exact rIn_refl G _ huE
            · obtain ⟨k, rfl⟩ := hsurj v (Finset.mem_sdiff.mp hvE).1
              have hnot3 := (Finset.mem_sdiff.mp hvE).2
              have hk0 : k.1 ≠ 0 := fun h => hnot3 (by have heq : k = 0 := Fin.ext h; rw [heq]; exact Finset.mem_insert_self _ _)
              have hkm4 : k.1 ≠ m - 4 := fun h => hnot3 (by have heq : k = ⟨m - 4, by dsimp [m] at *; omega⟩ := Fin.ext h; rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              have hklast : k.1 ≠ m - 1 := fun h => hnot3 (by
                have heq : P.f k = last := by congr 1; exact Fin.ext (by simp [Fin.last]; exact h)
                rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
              have hm3_u : ReachIn G (insert u E0) (P.f ⟨m - 3, by dsimp [m] at *; omega⟩) u :=
                rIn_trans G _ (rIn_step G _ hm3_in hx_in hm3_x) (rIn_step G _ hx_in huE hux.symm)
              by_cases hk5 : k.1 ≤ m - 5
              · have h1k := path_reach_seg (insert u E0) 1 k.1 (by omega) (by omega) (fun t ht1 ht2 => hseg_in t ht1 (by omega))
                have h1u : ReachIn G (insert u E0) p1 u :=
                  rIn_trans G _ (rIn_step G _ (hseg_in 1 (le_refl 1) (by omega)) hm3_in hp1_m3) hm3_u
                exact rIn_trans G _ (rIn_symm G _ h1k) h1u
              · have hk_or : k.1 = m - 3 ∨ k.1 = m - 2 := by dsimp [m] at *; omega
                rcases hk_or with hk3 | hk2
                · rw [show P.f k = P.f ⟨m - 3, by dsimp [m] at *; omega⟩ from by congr 1; exact Fin.ext hk3]
                  exact hm3_u
                · rw [show P.f k = x from by rw [← hx_eq]; congr 1; exact Fin.ext hk2]
                  exact rIn_step G _ hx_in huE hux.symm
          refine Or.inl (close_minus3 (P.f 0) (P.f ⟨m - 4, by dsimp [m] at *; omega⟩) last
            (hcover _) (hcover _) (hcover _) h0m4 h0last hm4last ⟨⟨u, huE⟩, fun a ha b hb =>
              rIn_trans G _ (hreach_u a ha) (rIn_symm G _ (hreach_u b hb))⟩ (fun v hv => ?_))
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact ⟨p1, hseg_in 1 (le_refl 1) (by omega), Finset.mem_insert_of_mem
              ((G.mem_neighborFinset (P.f 0) p1).mpr (by convert P.adj ⟨0, by dsimp [m] at *; omega⟩ using 2 <;> exact Fin.ext (by simp)))⟩
          · rcases Finset.mem_insert.mp hv' with rfl | hv''
            · exact ⟨P.f ⟨m - 3, by dsimp [m] at *; omega⟩, hm3_in, Finset.mem_insert_of_mem
                ((G.mem_neighborFinset _ _).mpr (by convert P.adj ⟨m - 4, by dsimp [m] at *; omega⟩ using 2 <;> exact Fin.ext (by simp; try omega)))⟩
            · rw [Finset.mem_singleton.mp hv'']
              exact ⟨x, hx_in, Finset.mem_insert_of_mem ((G.mem_neighborFinset _ x).mpr (by
                rw [← hx_eq]; convert (P.adj ⟨m - 2, by dsimp [m] at *; omega⟩).symm using 2 <;> exact Fin.ext (by simp [Fin.last]; try omega)))⟩
        · have hi3 : 3 ≤ i.1 := by omega
          have hi_m4 : i.1 ≤ m - 4 := by dsimp [m] at *; omega
          let E0 := C0 \ {P.f 0, P.f ⟨2, by dsimp [m] at *; omega⟩, P.f ⟨m - 3, by dsimp [m] at *; omega⟩}
          have huE : u ∈ insert u E0 := Finset.mem_insert_self u _
          have hx_in : x ∈ insert u E0 := Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hx_eq ▸ hcover _, by
            intro hm; rw [← hx_eq] at hm
            rcases Finset.mem_insert.mp hm with h1 | hm'
            · have := congrArg Fin.val (P.inj h1); dsimp at this; omega
            · rcases Finset.mem_insert.mp hm' with h2 | h3
              · have := congrArg Fin.val (P.inj h2); dsimp at this; omega
              · rw [Finset.mem_singleton] at h3; have := congrArg Fin.val (P.inj h3); dsimp [m] at this; omega⟩)
          have hlast_in : last ∈ insert u E0 := Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hcover _, by
            intro hm
            rcases Finset.mem_insert.mp hm with h1 | hm'
            · exact h0last h1.symm
            · rcases Finset.mem_insert.mp hm' with h2 | h3
              · have := congrArg Fin.val (P.inj h2); dsimp [Fin.last] at this; omega
              · rw [Finset.mem_singleton] at h3; have := congrArg Fin.val (P.inj h3); dsimp [Fin.last] at this; omega⟩)
          have hp1_in : p1 ∈ insert u E0 := Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hcover _, by
            intro hm
            rcases Finset.mem_insert.mp hm with h1 | hm'
            · have := congrArg Fin.val (P.inj h1); dsimp at this; omega
            · rcases Finset.mem_insert.mp hm' with h2 | h3
              · have := congrArg Fin.val (P.inj h2); dsimp at this; omega
              · rw [Finset.mem_singleton] at h3; have := congrArg Fin.val (P.inj h3); dsimp at this; omega⟩)
          have hseg2_in : ∀ (t : ℕ) (ht3 : 3 ≤ t) (ht4 : t ≤ m - 4), P.f ⟨t, by dsimp [m] at ht4; omega⟩ ∈ insert u E0 := fun t ht3 ht4 =>
            Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hcover _, by
              intro hm
              rcases Finset.mem_insert.mp hm with h1 | hm'
              · have := congrArg Fin.val (P.inj h1); dsimp at this; omega
              · rcases Finset.mem_insert.mp hm' with h2 | h3
                · have := congrArg Fin.val (P.inj h2); dsimp at this; omega
                · rw [Finset.mem_singleton] at h3; have := congrArg Fin.val (P.inj h3); dsimp at this; omega⟩)
          have hlast_x : G.Adj last x := by
            rw [← hx_eq]; convert (P.adj ⟨m - 2, by dsimp [m] at *; omega⟩).symm using 2 <;> exact Fin.ext (by simp [Fin.last]; try omega)
          have hm4_u : ReachIn G (insert u E0) (P.f ⟨m - 4, by dsimp [m] at *; omega⟩) u :=
            rIn_trans G _ (rIn_step G _ (hseg2_in (m - 4) (by omega) (le_refl _)) hlast_in hlast_m4.symm)
              (rIn_trans G _ (rIn_step G _ hlast_in hx_in hlast_x) (rIn_step G _ hx_in huE hux.symm))
          have hreach_u : ∀ v ∈ insert u E0, ReachIn G (insert u E0) v u := fun v hv => by
            rcases Finset.mem_insert.mp hv with rfl | hvE
            · exact rIn_refl G _ huE
            · obtain ⟨k, rfl⟩ := hsurj v (Finset.mem_sdiff.mp hvE).1
              have hnot3 := (Finset.mem_sdiff.mp hvE).2
              have hk0 : k.1 ≠ 0 := fun h => hnot3 (by have heq : k = 0 := Fin.ext h; rw [heq]; exact Finset.mem_insert_self _ _)
              have hk2 : k.1 ≠ 2 := fun h => hnot3 (by have heq : k = ⟨2, by dsimp [m] at *; omega⟩ := Fin.ext h; rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              have hkm3 : k.1 ≠ m - 3 := fun h => hnot3 (by have heq : k = ⟨m - 3, by dsimp [m] at *; omega⟩ := Fin.ext h; rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
              by_cases hk1 : k.1 = 1
              · rw [show P.f k = p1 from by congr 1; exact Fin.ext hk1]
                have him4 := path_reach_seg (insert u E0) i.1 (m - 4) hi_m4 (by omega) (fun t ht1 ht2 => hseg2_in t (by omega) ht2)
                exact rIn_trans G _ (rIn_step G _ hp1_in (hseg2_in i.1 hi3 hi_m4) hp1w) (rIn_trans G _ him4 hm4_u)
              · by_cases hk4 : k.1 ≤ m - 4
                · have hkm4 := path_reach_seg (insert u E0) k.1 (m - 4) hk4 (by omega) (fun t ht1 ht2 => hseg2_in t (by omega) ht2)
                  exact rIn_trans G _ hkm4 hm4_u
                · have hk_or : k.1 = m - 2 ∨ k.1 = m - 1 := by dsimp [m] at *; omega
                  rcases hk_or with hkx | hkl
                  · rw [show P.f k = x from by rw [← hx_eq]; congr 1; exact Fin.ext hkx]
                    exact rIn_step G _ hx_in huE hux.symm
                  · rw [show P.f k = last from by congr 1; exact Fin.ext (by simp [Fin.last]; exact hkl)]
                    exact rIn_trans G _ (rIn_step G _ hlast_in hx_in hlast_x) (rIn_step G _ hx_in huE hux.symm)
          refine Or.inl (close_minus3 (P.f 0) (P.f ⟨2, by dsimp [m] at *; omega⟩) (P.f ⟨m - 3, by dsimp [m] at *; omega⟩)
            (hcover _) (hcover _) (hcover _) h02 h0m3 h2m3 ⟨⟨u, huE⟩, fun a ha b hb =>
              rIn_trans G _ (hreach_u a ha) (rIn_symm G _ (hreach_u b hb))⟩ (fun v hv => ?_))
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact ⟨p1, hp1_in, Finset.mem_insert_of_mem
              ((G.mem_neighborFinset (P.f 0) p1).mpr (by convert P.adj ⟨0, by dsimp [m] at *; omega⟩ using 2 <;> exact Fin.ext (by simp)))⟩
          · rcases Finset.mem_insert.mp hv' with rfl | hv''
            · exact ⟨p1, hp1_in, Finset.mem_insert_of_mem
                ((G.mem_neighborFinset _ p1).mpr (by convert (P.adj ⟨1, by dsimp [m] at *; omega⟩).symm using 2 <;> exact Fin.ext (by simp)))⟩
            · rw [Finset.mem_singleton.mp hv'']
              exact ⟨x, hx_in, Finset.mem_insert_of_mem ((G.mem_neighborFinset _ x).mpr (by
                rw [← hx_eq]; convert P.adj ⟨m - 3, by dsimp [m] at *; omega⟩ using 2 <;> exact Fin.ext (by simp; try omega)))⟩

/-- **`c0_dichotomy`**: For `3 ≤ C0.card ≤ 9` (`z ∈ C0`, `G.degree z < 3`),
either `CompCDS_k G C0 u 3` or `(CompCDS_k G C0 u 2 ∧ HasHamPathFromNu G C0 u)`. -/
lemma c0_dichotomy (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (u : V) (huz : u ≠ z) (C0 : Finset V) (hzC0 : z ∈ C0) (huC0 : u ∉ C0)
    (hC0conn : IsConnectedSet G C0) (hC0u : ∃ x ∈ C0, G.Adj u x)
    (hclosed : ∀ v ∈ C0, G.neighborFinset v ⊆ insert u C0)
    (hC0card3 : 3 ≤ C0.card) (hC0card9 : C0.card ≤ 9) :
    CompCDS_k G C0 u 3 ∨ (CompCDS_k G C0 u 2 ∧ HasHamPathFromNu G C0 u) := by
  have hmin_ins : ∀ v ∈ C0, v ≠ z → 3 ≤ (G.neighborFinset v ∩ insert u C0).card := by
    intro v hv hvz
    have hd3 := hrest v hvz
    rw [← G.card_neighborFinset_eq_degree] at hd3
    have hinter : G.neighborFinset v ∩ insert u C0 = G.neighborFinset v := by
      ext w; exact ⟨fun h => (Finset.mem_inter.mp h).1, fun h => Finset.mem_inter.mpr ⟨h, hclosed v hv h⟩⟩
    rwa [hinter]
  have hmin_C0 : ∀ v ∈ C0, v ≠ z → ¬ G.Adj u v → 3 ≤ (G.neighborFinset v ∩ C0).card := by
    intro v hv hvz hnu
    have h3 := hmin_ins v hv hvz
    have hinter : G.neighborFinset v ∩ insert u C0 = G.neighborFinset v ∩ C0 := by
      ext w; simp only [Finset.mem_inter, Finset.mem_insert, G.mem_neighborFinset]
      exact ⟨fun ⟨hvw, hw'⟩ => hw'.elim (fun h => absurd (h ▸ hvw.symm) hnu) (fun hwC => ⟨hvw, hwC⟩),
        fun ⟨hvw, hwC⟩ => ⟨hvw, Or.inr hwC⟩⟩
    rwa [← hinter]
  by_cases hm6 : 6 ≤ C0.card
  · by_cases hC1 : C0 ⊆ insert u (G.neighborFinset u)
    · refine Or.inl ⟨∅, Finset.empty_subset _, by simp; omega, ?_, fun v hv => ?_⟩
      refine ⟨⟨u, Finset.mem_insert_self u _⟩, fun x hx y hy => by
          have hx' : x = u := Finset.mem_singleton.mp (by simpa using hx)
          have hy' : y = u := Finset.mem_singleton.mp (by simpa using hy)
          rw [hx', hy']
          exact rIn_refl G _ (Finset.mem_insert_self u _)⟩
      · refine ⟨u, Finset.mem_insert_self u _, ?_⟩
        rcases Finset.mem_insert.mp (hC1 hv) with rfl | hvN
        · exact absurd hv huC0
        · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr ((G.mem_neighborFinset u v).mp hvN).symm)
    · by_cases hC2 : ∃ x ∈ C0, G.Adj u x ∧ 3 ≤ (G.neighborFinset x ∩ C0).card
      · exact Or.inl (compCDS_k_of_compCDS G (by omega) (comp_cds_le_sub3_case2 C0 u (by omega) huC0 hC0conn hC2))
      · push Not at hC2
        by_cases hC3A : ∃ x ∈ C0, x ≠ z ∧ G.Adj u x
        · obtain ⟨x, hxC0, hxz, hux⟩ := hC3A
          have hx_deg2 : (G.neighborFinset x ∩ C0).card = 2 := by
            have h3 := hmin_ins x hxC0 hxz
            have hsub : G.neighborFinset x ∩ insert u C0 ⊆ insert u (G.neighborFinset x ∩ C0) := fun w hw => by
              rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw).2 with hwu | hwC
              · rw [hwu]; exact Finset.mem_insert_self u _
              · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwC⟩)
            have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
            have hle := hC2 x hxC0 hux
            omega
          obtain ⟨T, hTtree, hTverts, hx_in_T⟩ := case3_step1_tree C0 x hxC0 hC0conn hx_deg2
          have hxE : x ∈ C0 \ leafFinset T := by
            have hxT : x ∈ T.verts := hx_in_T.1
            have hxL : x ∉ leafFinset T := fun h => hx_in_T.2 (Finset.mem_coe.mpr h)
            exact Finset.mem_sdiff.mpr ⟨by rw [← hTverts]; exact Set.mem_toFinset.mpr hxT, hxL⟩
          have hL2 : 2 ≤ (leafFinset T).card := tree_leaf_ge_two T hTtree (by rw [hTverts]; omega)
          by_cases hL3 : 3 ≤ (leafFinset T).card
          · exact Or.inl (compCDS_k_of_compCDS G (by omega) (case3_close_of_three_leaves C0 u x T hTverts hTtree (by omega) hL3 hxE hux))
          · have hL2eq : (leafFinset T).card = 2 := by omega
            obtain ⟨P, hPcover, hPsurj, j, hj1, hjm, hPx⟩ :=
              pathVec_of_tree_two_leaves C0 T x hTverts hTtree (by omega) hL2eq hxE
            have hComp2 : CompCDS_k G C0 u 2 := by
              let E := C0 \ leafFinset T
              have hL_sub : leafFinset T ⊆ C0 := by rw [← hTverts]; exact leafFinset_subset_verts T
              have hcard := Finset.card_sdiff_add_card_eq_card hL_sub
              exact ⟨E, Finset.sdiff_subset, by dsimp [E]; omega,
                isConnectedSet_insert_of_adj G (internal_conn_of_tree T C0 hTverts hTtree ⟨x, hxE⟩) hxE hux,
                fun v hv => by
                  obtain ⟨d, hdE, hdcl⟩ := internal_dom_of_tree C0 T hTverts hTtree (by omega) v hv
                  exact ⟨d, Finset.mem_insert_of_mem hdE, hdcl⟩⟩
            by_cases huP0 : G.Adj u (P.f 0)
            · exact Or.inr ⟨hComp2, ⟨P, hPcover, hPsurj, huP0⟩⟩
            · by_cases huPlast : G.Adj u (P.f (Fin.last (C0.card - 1)))
              · exact Or.inr ⟨hComp2, hasHamPathFromNu_of_end G P hPcover hPsurj huPlast⟩
              · by_cases hcyc : G.Adj (P.f 0) (P.f (Fin.last (C0.card - 1)))
                · let H := G.induce (C0 : Set V)
                  let Ccyc : CycleVec H C0.card :=
                    { hm := by omega
                      f := fun t => ⟨P.f ⟨t.1, by omega⟩, hPcover _⟩
                      inj := fun a b hab => by
                        have h := congrArg Fin.val (P.inj (congrArg Subtype.val hab)); dsimp at h; exact Fin.ext h
                      adj := fun t => by
                        by_cases hlt : t.1 + 1 < C0.card
                        · have hmod : (⟨(t.1 + 1) % C0.card, Nat.mod_lt _ (by omega)⟩ : Fin C0.card) = ⟨t.1 + 1, hlt⟩ :=
                            Fin.ext (Nat.mod_eq_of_lt hlt)
                          rw [hmod]; exact P.adj ⟨t.1, by omega⟩
                        · have hteq : t.1 = C0.card - 1 := by omega
                          have hmod : (⟨(t.1 + 1) % C0.card, Nat.mod_lt _ (by omega)⟩ : Fin C0.card) = ⟨0, by omega⟩ :=
                            Fin.ext (by simp [hteq, show C0.card - 1 + 1 = C0.card by omega])
                          rw [hmod]
                          have hlast : (⟨t.1, by omega⟩ : Fin ((C0.card - 1) + 1)) = Fin.last (C0.card - 1) :=
                            Fin.ext (by simp [Fin.last]; exact hteq)
                          rw [hlast]; exact hcyc.symm }
                  exact Or.inr ⟨hComp2, hasHamPathFromNu_of_cycle G (by omega) Ccyc ⟨x, hxC0, hux⟩⟩
                · by_cases h0z_2j : P.f 0 ≠ z ∧ 2 ≤ j.1
                  · exact Or.inl (compCDS_k_of_compCDS G (by omega) (case3_path_sub3b C0 u x C0.card P rfl huC0 hux
                      hPcover hPsurj j h0z_2j.2 hjm hPx hx_deg2 (hmin_C0 (P.f 0) (hPcover 0) h0z_2j.1 huP0)))
                  · by_cases hlz_rev : P.f (Fin.last (C0.card - 1)) ≠ z ∧ j.1 ≤ C0.card - 3
                    · let P' := P.reverse
                      have hP'cover : ∀ k, P'.f k ∈ C0 := fun k => hPcover k.rev
                      have hP'surj : ∀ v ∈ C0, ∃ k, P'.f k = v := fun v hv => by
                        obtain ⟨k, hk⟩ := hPsurj v hv; exact ⟨k.rev, by simp [P', PathVec.reverse, hk]⟩
                      have hP'0 : P'.f 0 = P.f (Fin.last (C0.card - 1)) := P.reverse_zero
                      have hP'0_deg3 : 3 ≤ (G.neighborFinset (P'.f 0) ∩ C0).card := by
                        rw [hP'0]; exact hmin_C0 _ (hPcover _) hlz_rev.1 huPlast
                      have hPx' : P'.f j.rev = x := by simp [P', PathVec.reverse, hPx]
                      exact Or.inl (compCDS_k_of_compCDS G (by omega) (case3_path_sub3b C0 u x C0.card P' rfl huC0 hux
                        hP'cover hP'surj j.rev (by simp only [Fin.val_rev]; omega) (by simp only [Fin.val_rev]; omega) hPx' hx_deg2 hP'0_deg3))
                    · by_cases h0z : P.f 0 = z
                      · have hj_last : j.1 = C0.card - 2 := by
                          have hne_last : P.f (Fin.last (C0.card - 1)) ≠ z := fun h => by
                            rw [← h0z] at h
                            have := congrArg Fin.val (P.inj h); dsimp [Fin.last] at this; omega
                          by_contra hne; apply hlz_rev; exact ⟨hne_last, by omega⟩
                        have hx_eq : P.f ⟨C0.card - 2, by omega⟩ = x := by
                          rw [← hPx]; congr 1; exact Fin.ext hj_last.symm
                        rcases c0_path_z_end_close G z u x hrest C0 hzC0 huC0 hm6 hclosed P hPcover hPsurj h0z hx_eq hux hx_deg2 huP0 huPlast hcyc with h3 | hHP
                        · exact Or.inl h3
                        · exact Or.inr ⟨hComp2, hHP⟩
                      · have hlastz : P.f (Fin.last (C0.card - 1)) = z := by
                          by_contra hne
                          have hj1eq : j.1 = 1 := by by_contra hne1; exact h0z_2j ⟨h0z, by omega⟩
                          exact hlz_rev ⟨hne, by omega⟩
                        let P' := P.reverse
                        have hP'cover : ∀ k, P'.f k ∈ C0 := fun k => hPcover k.rev
                        have hP'surj : ∀ v ∈ C0, ∃ k, P'.f k = v := fun v hv => by
                          obtain ⟨k, hk⟩ := hPsurj v hv; exact ⟨k.rev, by simp [P', PathVec.reverse, hk]⟩
                        have hP'0z : P'.f 0 = z := P.reverse_zero ▸ hlastz
                        have hx_eq' : P'.f ⟨C0.card - 2, by omega⟩ = x := by
                          have hj1eq : j.1 = 1 := by by_contra hne1; exact h0z_2j ⟨h0z, by omega⟩
                          simp only [P', PathVec.reverse]
                          rw [← hPx]; congr 1; exact Fin.ext (by simp [Fin.rev]; omega)
                        have hnu0' : ¬ G.Adj u (P'.f 0) := P.reverse_zero ▸ huPlast
                        have hnulast' : ¬ G.Adj u (P'.f (Fin.last (C0.card - 1))) := P.reverse_last ▸ huP0
                        have hnocyc' : ¬ G.Adj (P'.f 0) (P'.f (Fin.last (C0.card - 1))) := by
                          rw [P.reverse_zero, P.reverse_last]; exact fun h => hcyc h.symm
                        rcases c0_path_z_end_close G z u x hrest C0 hzC0 huC0 hm6 hclosed P' hP'cover hP'surj hP'0z hx_eq' hux hx_deg2 hnu0' hnulast' hnocyc' with h3 | hHP
                        · exact Or.inl h3
                        · exact Or.inr ⟨hComp2, hHP⟩
        · push Not at hC3A
          obtain ⟨x0, hx0C, hux0⟩ := hC0u
          have hx0z : x0 = z := by by_contra hne; exact hC3A x0 hx0C hne hux0
          have huz : G.Adj u z := hx0z ▸ hux0
          have hz_deg_C0 : 1 ≤ (G.neighborFinset z ∩ C0).card := by
            obtain ⟨y, hyC, w, hwC, hne, hyw⟩ := exists_edge_leaving_set G hC0conn (Finset.singleton_subset_iff.mpr hzC0) ⟨z, Finset.mem_singleton_self z⟩ (by
              intro heq; have h1 := congrArg Finset.card heq; rw [Finset.card_singleton] at h1; omega)
            rw [Finset.mem_singleton.mp hyC] at hyw
            exact Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z w).mpr hyw, hwC⟩⟩
          have hz_deg2 : (G.neighborFinset z ∩ C0).card = 1 := by
            have hsub : insert u (G.neighborFinset z ∩ C0) ⊆ G.neighborFinset z := fun w hw => by
              rcases Finset.mem_insert.mp hw with hwu | hw'
              · rw [hwu]; exact (G.mem_neighborFinset z u).mpr huz.symm
              · exact (Finset.mem_inter.mp hw').1
            have hu_not : u ∉ G.neighborFinset z ∩ C0 := fun h => huC0 (Finset.mem_inter.mp h).2
            have hc := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hu_not, G.card_neighborFinset_eq_degree] at hc
            omega
          obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hz_deg2
          have hw_mem : w ∈ G.neighborFinset z ∩ C0 := hw_eq ▸ Finset.mem_singleton_self w
          have hzw : G.Adj z w := (G.mem_neighborFinset z w).mp (Finset.mem_inter.mp hw_mem).1
          have hwC0 : w ∈ C0 := (Finset.mem_inter.mp hw_mem).2
          have hwz : w ≠ z := hzw.ne.symm
          let C0' := C0.erase z
          have hwC0' : w ∈ C0' := Finset.mem_erase.mpr ⟨hwz, hwC0⟩
          have hC0'conn : IsConnectedSet G C0' := by
            refine ⟨⟨w, hwC0'⟩, fun a ha b hb => ?_⟩
            obtain ⟨p, hp⟩ := hC0conn.2 a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2
            have strip_z : ∀ (n : ℕ) {s t : V} (q : G.Walk s t), q.length = n → s ∈ C0' → t ∈ C0' →
                (∀ y ∈ q.support, y ∈ C0) → ReachIn G C0' s t := by
              intro n
              induction n using Nat.strong_induction_on with
              | h n ih =>
                intro s t q hlen hs ht hsup
                cases q with
                | nil => exact rIn_refl G C0' hs
                | @cons _ s2 _ hadj rest =>
                  have hs2C0 : s2 ∈ C0 := hsup s2 (List.mem_cons_of_mem _ (Walk.start_mem_support rest))
                  by_cases hs2z : s2 = z
                  · subst s2
                    cases rest with
                    | nil => exact absurd rfl (Finset.mem_erase.mp ht).1
                    | @cons _ s4 _ hadj2 rest2 =>
                      have hs_w : s = w := Finset.mem_singleton.mp (hw_eq ▸ Finset.mem_inter.mpr
                        ⟨(G.mem_neighborFinset z s).mpr hadj.symm, (Finset.mem_erase.mp hs).2⟩)
                      have hs4C0 : s4 ∈ C0 := hsup s4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (Walk.start_mem_support rest2)))
                      have hs4_w : s4 = w := Finset.mem_singleton.mp (hw_eq ▸ Finset.mem_inter.mpr
                        ⟨(G.mem_neighborFinset z s4).mpr hadj2, hs4C0⟩)
                      rw [hs_w, ← hs4_w]
                      exact ih rest2.length (by simp only [Walk.length_cons] at hlen; omega) rest2 rfl
                        (hs4_w.symm ▸ hwC0') ht (fun y hy => hsup y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)))
                  · have hs2C0' : s2 ∈ C0' := Finset.mem_erase.mpr ⟨hs2z, hs2C0⟩
                    exact rIn_trans G C0' (rIn_step G C0' hs hs2C0' hadj)
                      (ih rest.length (by simp only [Walk.length_cons] at hlen; omega) rest rfl
                        hs2C0' ht (fun y hy => hsup y (List.mem_cons_of_mem _ hy)))
            exact strip_z p.length p rfl ha hb hp
          let H := G.induce (C0' : Set V)
          have hHconn : H.Connected := induce_connected_of_isConnectedSet hC0'conn
          have hHcard : Fintype.card (C0' : Set V) = C0.card - 1 := by
            simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact Finset.card_erase_of_mem hzC0
          have hHdeg : ∀ v : (C0' : Set V), H.degree v = (G.neighborFinset v.1 ∩ C0').card :=
            induce_degree_eq_card_inter C0'
          have hHdeg_w : 2 ≤ H.degree ⟨w, hwC0'⟩ := by
            rw [hHdeg]
            have h3 := hmin_C0 w hwC0 hwz (hC3A w hwC0 hwz)
            have hsub : G.neighborFinset w ∩ C0 ⊆ insert z (G.neighborFinset w ∩ C0') := fun y hy => by
              by_cases hyz : y = z
              · rw [hyz]; exact Finset.mem_insert_self z _
              · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1,
                  Finset.mem_erase.mpr ⟨hyz, (Finset.mem_inter.mp hy).2⟩⟩)
            have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
            dsimp only at *
            omega
          have hHmin : ∀ v : (C0' : Set V), v ≠ ⟨w, hwC0'⟩ → 3 ≤ H.degree v := fun v hvw => by
            rw [hHdeg]
            have hvz : v.1 ≠ z := (Finset.mem_erase.mp v.2).1
            have hvC0 : v.1 ∈ C0 := (Finset.mem_erase.mp v.2).2
            have h3 := hmin_C0 v.1 hvC0 hvz (hC3A v.1 hvC0 hvz)
            have heq : G.neighborFinset v.1 ∩ C0' = G.neighborFinset v.1 ∩ C0 := by
              ext y; simp only [Finset.mem_inter, C0', Finset.mem_erase, G.mem_neighborFinset]
              refine ⟨fun ⟨h1, _, h3'⟩ => ⟨h1, h3'⟩, fun ⟨h1, h3'⟩ => ⟨h1, ?_, h3'⟩⟩
              intro hyz; rw [hyz] at h1
              have : v.1 ∈ ({w} : Finset V) := hw_eq ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z v.1).mpr h1.symm, hvC0⟩
              exact hvw (Subtype.ext (Finset.mem_singleton.mp this))
            rw [heq]; exact h3
          obtain ⟨D', hwD', hD'card, hD'conn, hD'dom⟩ :=
            comp_cds_save3 H hHconn ⟨w, hwC0'⟩ hHdeg_w hHmin (by omega) (by omega)
          let E0 := insert z (D'.image Subtype.val)
          have hE0sub : E0 ⊆ C0 := fun v hv => by
            rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact hzC0
            · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hv'; exact (Finset.mem_erase.mp y.2).2
          have hE0card : E0.card + 3 ≤ C0.card := by
            have hz_not_img : z ∉ D'.image Subtype.val := fun h => by
              obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h
              exact (Finset.mem_erase.mp y.2).1 hy
            have hc : E0.card = D'.card + 1 := by
              dsimp [E0]
              rw [Finset.card_insert_of_notMem hz_not_img, Finset.card_image_of_injective _ Subtype.val_injective]
            omega
          have hD'conn_G : IsConnectedSet G (D'.image Subtype.val) := by
            refine ⟨⟨w, Finset.mem_image.mpr ⟨⟨w, hwC0'⟩, hwD', rfl⟩⟩, fun a ha b hb => ?_⟩
            obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
            obtain ⟨p, hp⟩ := hD'conn.2 a' ha' b' hb'
            have lift_walk : ∀ {s t : (C0' : Set V)} (q : H.Walk s t),
                (∀ y ∈ q.support, y ∈ D') → ReachIn G (D'.image Subtype.val) s.1 t.1 := by
              intro s t q
              induction q with
              | nil => intro hs; exact rIn_refl G _ (Finset.mem_image.mpr ⟨_, hs _ (Walk.start_mem_support _), rfl⟩)
              | @cons _ s2 _ hadj rest ih =>
                intro hsup
                exact rIn_trans G _ (rIn_step G _ (Finset.mem_image.mpr ⟨_, hsup _ (by simp), rfl⟩)
                  (Finset.mem_image.mpr ⟨s2, hsup s2 (List.mem_cons_of_mem _ (Walk.start_mem_support rest)), rfl⟩) hadj)
                  (ih (fun y hy => hsup y (List.mem_cons_of_mem _ hy)))
            exact lift_walk p hp
          have hw_in_img : w ∈ D'.image Subtype.val := Finset.mem_image.mpr ⟨⟨w, hwC0'⟩, hwD', rfl⟩
          have hE0conn : IsConnectedSet G E0 := isConnectedSet_insert_of_adj G hD'conn_G hw_in_img hzw
          have hzE0 : z ∈ E0 := Finset.mem_insert_self z _
          refine Or.inl ⟨E0, hE0sub, hE0card, isConnectedSet_insert_of_adj G hE0conn hzE0 huz, fun v hvC0 => ?_⟩
          by_cases hvz : v = z
          · exact ⟨z, Finset.mem_insert_of_mem hzE0, by rw [hvz]; exact Finset.mem_insert_self z _⟩
          · obtain ⟨d, hdD', hdcl⟩ := hD'dom ⟨v, Finset.mem_erase.mpr ⟨hvz, hvC0⟩⟩
            refine ⟨d.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, hdD', rfl⟩)), ?_⟩
            rcases Finset.mem_insert.mp hdcl with heq | hnei
            · rw [congrArg Subtype.val heq]; exact Finset.mem_insert_self v _
            · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset v d.1).mpr ((H.mem_neighborFinset ⟨v, _⟩ d).mp hnei))
  · -- 3 ≤ C0.card ≤ 5
    let H := G.induce (C0 : Set V)
    haveI : Nonempty (C0 : Set V) := ⟨⟨z, hzC0⟩⟩
    have hHconn : H.Connected := induce_connected_of_isConnectedSet hC0conn
    have hHcard : Fintype.card (C0 : Set V) = C0.card := by simp only [Finset.coe_sort_coe, Fintype.card_coe]
    haveI : Nontrivial (C0 : Set V) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hHcard]; omega)
    have hHdeg : ∀ v : (C0 : Set V), H.degree v = (G.neighborFinset v.1 ∩ C0).card :=
      induce_degree_eq_card_inter C0
    have hHdeg_ge2_or : ∀ v : (C0 : Set V), v.1 ≠ z → 2 ≤ H.degree v := fun v hvz => by
      rw [hHdeg]
      have h3 := hmin_ins v.1 v.2 hvz
      have hsub : G.neighborFinset v.1 ∩ insert u C0 ⊆ insert u (G.neighborFinset v.1 ∩ C0) := fun w hw => by
        rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw).2 with hwu | hwC
        · rw [hwu]; exact Finset.mem_insert_self u _
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwC⟩)
      have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      omega
    obtain ⟨k, PH, hmaxH⟩ := exists_max_pathVec H
    have hk_le : k + 1 ≤ C0.card := by
      have := Fintype.card_le_of_injective PH.f PH.inj; simp only [Fintype.card_fin, hHcard] at this; omega
    have hk_full : k + 1 = C0.card := by
      by_contra hnotfull
      have hnotfull' : k + 1 ≠ Fintype.card (C0 : Set V) := by rw [hHcard]; exact hnotfull
      obtain ⟨hk2, hsum⟩ := max_path_deg_sum_le H hHconn PH hmaxH hnotfull'
      have hne0k : PH.f 0 ≠ PH.f (Fin.last k) := fun h => by
        have := congrArg Fin.val (PH.inj h); dsimp [Fin.last] at this; omega
      have hpos0 : 1 ≤ H.degree (PH.f 0) := degree_pos_of_connected H hHconn _
      have hposk : 1 ≤ H.degree (PH.f (Fin.last k)) := degree_pos_of_connected H hHconn _
      by_cases hm3 : C0.card = 3
      · omega
      · by_cases hm4 : C0.card = 4
        · have hk2eq : k = 2 := by omega
          have h0z : (PH.f 0).1 = z ∨ (PH.f (Fin.last k)).1 = z := by
            by_contra hnot; push Not at hnot
            have := hHdeg_ge2_or (PH.f 0) hnot.1; have := hHdeg_ge2_or (PH.f (Fin.last k)) hnot.2; omega
          have hnot_both_z : ¬ ((PH.f 0).1 = z ∧ (PH.f (Fin.last k)).1 = z) := fun h =>
            hne0k (Subtype.ext (h.1.trans h.2.symm))
          rcases h0z with h0 | hk
          · have hkz : (PH.f (Fin.last k)).1 ≠ z := fun h => hnot_both_z ⟨h0, h⟩
            have := hHdeg_ge2_or (PH.f (Fin.last k)) hkz; omega
          · have h0z' : (PH.f 0).1 ≠ z := fun h => hnot_both_z ⟨h, hk⟩
            have := hHdeg_ge2_or (PH.f 0) h0z'; omega
        · have hm5 : C0.card = 5 := by omega
          by_cases hk2eq : k = 2
          · have h0z : (PH.f 0).1 = z := by
              by_contra h; have := hHdeg_ge2_or (PH.f 0) h; omega
            have hkz : (PH.f (Fin.last k)).1 = z := by
              by_contra h; have := hHdeg_ge2_or (PH.f (Fin.last k)) h; omega
            exact hne0k (Subtype.ext (h0z.trans hkz.symm))
          · have hk3eq : k = 3 := by omega
            obtain ⟨w, hw_not, hw_uniq⟩ := exists_unique_outside PH (by rw [hHcard, hm5, hk3eq])
            have h0_1 : ¬ H.Adj (PH.f 0) w := fun h => max_path_not_adj_outside_start PH hmaxH hw_not h
            have h3_1 : ¬ H.Adj (PH.f (Fin.last k)) w := fun h => max_path_not_adj_outside_end PH hmaxH hw_not h
            have hw_ne_z : w.1 ≠ z := by
              intro hwz
              have h0z : (PH.f 0).1 ≠ z := fun h => hw_not ⟨0, Subtype.ext (h.trans hwz.symm)⟩
              have h3z : (PH.f (Fin.last k)).1 ≠ z := fun h => hw_not ⟨Fin.last k, Subtype.ext (h.trans hwz.symm)⟩
              have := hHdeg_ge2_or (PH.f 0) h0z; have := hHdeg_ge2_or (PH.f (Fin.last k)) h3z; omega
            have hdw2 : 2 ≤ H.degree w := hHdeg_ge2_or w hw_ne_z
            have hsubw : H.neighborFinset w ⊆ {PH.f ⟨1, by omega⟩, PH.f ⟨2, by omega⟩} := fun y hy => by
              have hwy : H.Adj w y := (H.mem_neighborFinset w y).mp hy
              have hy_in : y ∈ Set.range PH.f := by
                by_contra hnot; exact hwy.ne.symm (hw_uniq y hnot)
              obtain ⟨t, rfl⟩ := hy_in
              have ht0 : t.1 ≠ 0 := fun h0 => by
                have hte : t = 0 := Fin.ext h0
                exact h0_1 (hte ▸ hwy.symm)
              have ht3 : t.1 ≠ 3 := fun h3 => by
                have hte : t = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
                exact h3_1 (hte ▸ hwy.symm)
              have htor : t.1 = 1 ∨ t.1 = 2 := by omega
              rcases htor with h1 | h2
              · rw [show t = ⟨1, by omega⟩ from Fin.ext h1]; simp
              · rw [show t = ⟨2, by omega⟩ from Fin.ext h2]; simp
            have hne12 : PH.f ⟨1, by omega⟩ ≠ PH.f ⟨2, by omega⟩ := fun h => by
              have := congrArg Fin.val (PH.inj h); dsimp at this; omega
            have heqw : H.neighborFinset w = {PH.f ⟨1, by omega⟩, PH.f ⟨2, by omega⟩} :=
              Finset.eq_of_subset_of_card_le hsubw (by rw [← H.card_neighborFinset_eq_degree] at hdw2; rw [Finset.card_pair hne12]; exact hdw2)
            have hw1 : H.Adj (PH.f ⟨1, by omega⟩) w := ((H.mem_neighborFinset w _).mp (heqw ▸ by simp)).symm
            have hw2 : H.Adj w (PH.f ⟨2, by omega⟩) := (H.mem_neighborFinset w _).mp (heqw ▸ by simp)
            let g : Fin 5 → (C0 : Set V) := ![PH.f 0, PH.f ⟨1, by omega⟩, w, PH.f ⟨2, by omega⟩, PH.f ⟨3, by omega⟩]
            have hginj : Function.Injective g := by
              intro a b hab
              fin_cases a <;> fin_cases b <;> dsimp [g] at hab <;>
                first
                | rfl
                | (exfalso; exact hw_not ⟨_, hab⟩)
                | (exfalso; exact hw_not ⟨_, hab.symm⟩)
                | (have h := congrArg Fin.val (PH.inj hab); dsimp at h; omega)
            have hgadj : ∀ t : Fin 4, H.Adj (g t.castSucc) (g t.succ) := fun t => by
              fin_cases t
              · exact PH.adj ⟨0, by omega⟩
              · exact hw1
              · exact hw2
              · exact PH.adj ⟨2, by omega⟩
            have := hmaxH 4 ⟨g, hginj, hgadj⟩
            omega
    let P : PathVec G (C0.card - 1) :=
      { f := fun i => (PH.f ⟨i.1, by omega⟩).1
        inj := fun a b hab => Fin.ext (by
          have h := congrArg Fin.val (PH.inj (Subtype.ext hab)); dsimp at h; exact h)
        adj := fun i => PH.adj ⟨i.1, by omega⟩ }
    have hPcover : ∀ i, P.f i ∈ C0 := fun i => (PH.f ⟨i.1, by omega⟩).2
    have hPsurj : ∀ v ∈ C0, ∃ i, P.f i = v := fun v hv => by
      have hv_range : (⟨v, hv⟩ : (C0 : Set V)) ∈ Set.range PH.f := by
        have heq : Finset.univ.image PH.f = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
            (by rw [Finset.card_image_of_injective _ PH.inj, Finset.card_univ, Finset.card_univ, Fintype.card_fin, hHcard]; omega)
        obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_univ _)
        exact ⟨t, ht⟩
      obtain ⟨t, ht⟩ := hv_range
      exact ⟨⟨t.1, by omega⟩, by simpa [P] using congrArg Subtype.val ht⟩
    by_cases hm3 : C0.card = 3
    · obtain ⟨x, hx_mem⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hzC0, hm3]; omega : 0 < (C0.erase z).card)
      have hxz := (Finset.mem_erase.mp hx_mem).1
      have hxC := (Finset.mem_erase.mp hx_mem).2
      have hx3 := hmin_ins x hxC hxz
      have hsub : G.neighborFinset x ∩ insert u C0 ⊆ (insert u C0).erase x := fun w hw =>
        Finset.mem_erase.mpr ⟨((G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hw).1).ne.symm, (Finset.mem_inter.mp hw).2⟩
      have heq_x : G.neighborFinset x ∩ insert u C0 = (insert u C0).erase x :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hxC), Finset.card_insert_of_notMem huC0, hm3]
          exact hx3)
      have hux : G.Adj u x := ((G.mem_neighborFinset x u).mp (Finset.mem_inter.mp
        (heq_x ▸ Finset.mem_erase.mpr ⟨fun h => huC0 (by rw [h]; exact hxC), Finset.mem_insert_self u _⟩)).1).symm
      have hComp2 : CompCDS_k G C0 u 2 := by
        refine ⟨{x}, Finset.singleton_subset_iff.mpr hxC, by simp [hm3], ?_, fun v hv => ?_⟩
        · have h1 : IsConnectedSet G ({x} : Finset V) := ⟨⟨x, Finset.mem_singleton_self x⟩, fun a ha b hb => by
            rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact rIn_refl G _ (Finset.mem_singleton_self x)⟩
          exact isConnectedSet_insert_of_adj G h1 (Finset.mem_singleton_self x) hux
        · refine ⟨x, by simp, ?_⟩
          by_cases hvx : v = x
          · exact hvx ▸ Finset.mem_insert_self v _
          · have hv_mem : v ∈ (insert u C0).erase x := Finset.mem_erase.mpr ⟨hvx, Finset.mem_insert_of_mem hv⟩
            have hxv := (G.mem_neighborFinset x v).mp (Finset.mem_inter.mp (heq_x ▸ hv_mem)).1
            exact Finset.mem_insert_of_mem ((G.mem_neighborFinset v x).mpr hxv.symm)
      have hHP : HasHamPathFromNu G C0 u := by
        by_cases h0 : G.Adj u (P.f 0)
        · exact ⟨P, hPcover, hPsurj, h0⟩
        · by_cases h2 : G.Adj u (P.f ⟨2, by omega⟩)
          · exact hasHamPathFromNu_of_end G P hPcover hPsurj (by convert h2 using 2; exact Fin.ext (by simp [Fin.last]; omega))
          · exfalso
            by_cases h0z : P.f 0 = z
            · have h2z : P.f ⟨2, by omega⟩ ≠ z := fun h => by
                rw [← h0z] at h; have := congrArg Fin.val (P.inj h); dsimp at this; omega
              have h2_3 := hmin_C0 (P.f ⟨2, by omega⟩) (hPcover _) h2z h2
              have hsub2 : G.neighborFinset (P.f ⟨2, by omega⟩) ∩ C0 ⊆ {P.f 0, P.f 1} := fun w hw => by
                obtain ⟨k, rfl⟩ := hPsurj w (Finset.mem_inter.mp hw).2
                have hne2 : k.1 ≠ 2 := fun hk2 => by
                  have hke : k = ⟨2, by omega⟩ := Fin.ext hk2
                  rw [hke] at hw
                  exact G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1)
                have hkor : k.1 = 0 ∨ k.1 = 1 := by omega
                rcases hkor with hk0 | hk1
                · rw [show k = 0 from Fin.ext hk0]; exact Finset.mem_insert_self _ _
                · rw [show k = ⟨1, by omega⟩ from Fin.ext hk1]
                  exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (congrArg P.f (Fin.ext (by simp [hm3]))))
              have hc := (Finset.card_le_card hsub2).trans (Finset.card_insert_le _ _); rw [Finset.card_singleton] at hc; omega
            · have h0_3 := hmin_C0 (P.f 0) (hPcover _) h0z h0
              have hsub2 : G.neighborFinset (P.f 0) ∩ C0 ⊆ {P.f 1, P.f ⟨2, by omega⟩} := fun w hw => by
                obtain ⟨k, rfl⟩ := hPsurj w (Finset.mem_inter.mp hw).2
                have hne0 : k.1 ≠ 0 := fun hk0 => by
                  have hke : k = 0 := Fin.ext hk0
                  rw [hke] at hw
                  exact G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1)
                have hkor : k.1 = 1 ∨ k.1 = 2 := by omega
                rcases hkor with hk1 | hk2
                · rw [show k = ⟨1, by omega⟩ from Fin.ext hk1]
                  exact Finset.mem_insert.mpr (Or.inl (congrArg P.f (Fin.ext (by simp [hm3]))))
                · rw [show k = ⟨2, by omega⟩ from Fin.ext hk2]; simp
              have hc := (Finset.card_le_card hsub2).trans (Finset.card_insert_le _ _); rw [Finset.card_singleton] at hc; omega
      exact Or.inr ⟨hComp2, hHP⟩
    · by_cases hm4 : C0.card = 4
      · -- C0.card = 4: P3 = [0, 1, 2, 3]. Prove CompCDS_k 2 ∧ HasHamPathFromNu!
        let P3 : PathVec G 3 :=
          { f := fun i => P.f ⟨i.1, by omega⟩
            inj := fun a b hab => Fin.ext (by have h := congrArg Fin.val (P.inj hab); dsimp at h; exact h)
            adj := fun i => P.adj ⟨i.1, by omega⟩ }
        have hP3cov : ∀ i : Fin 4, P3.f i ∈ C0 := fun i => hPcover _
        have hP3surj : ∀ v ∈ C0, ∃ i : Fin 4, P3.f i = v := fun v hv => by
          obtain ⟨k, hk⟩ := hPsurj v hv
          exact ⟨⟨k.1, by omega⟩, hk⟩
        have hp01 : G.Adj (P3.f 0) (P3.f 1) := P3.adj 0
        have hp12 : G.Adj (P3.f 1) (P3.f 2) := P3.adj 1
        have hp23 : G.Adj (P3.f 2) (P3.f 3) := P3.adj 2
        have h_cyc_hp : G.Adj (P3.f 0) (P3.f 3) → HasHamPathFromNu G C0 u := fun hcyc => by
          let Ccyc : CycleVec (G.induce (C0 : Set V)) C0.card :=
            { hm := by omega
              f := fun t => ⟨P3.f ⟨t.1, by omega⟩, hP3cov _⟩
              inj := fun a b hab => Fin.ext (by have h := congrArg Fin.val (P3.inj (congrArg Subtype.val hab)); dsimp at h; exact h)
              adj := fun t => by
                have hcases : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 := by omega
                rcases hcases with ht | ht | ht | ht
                · have h1 : (⟨t.1, by omega⟩ : Fin 4) = 0 := Fin.ext ht
                  have h2 : (⟨(t.1 + 1) % C0.card, hm4 ▸ Nat.mod_lt _ (by omega)⟩ : Fin 4) = 1 := Fin.ext (by simp [ht, hm4])
                  rw [h1, h2]; exact hp01
                · have h1 : (⟨t.1, by omega⟩ : Fin 4) = 1 := Fin.ext ht
                  have h2 : (⟨(t.1 + 1) % C0.card, hm4 ▸ Nat.mod_lt _ (by omega)⟩ : Fin 4) = 2 := Fin.ext (by simp [ht, hm4])
                  rw [h1, h2]; exact hp12
                · have h1 : (⟨t.1, by omega⟩ : Fin 4) = 2 := Fin.ext ht
                  have h2 : (⟨(t.1 + 1) % C0.card, hm4 ▸ Nat.mod_lt _ (by omega)⟩ : Fin 4) = 3 := Fin.ext (by simp [ht, hm4])
                  rw [h1, h2]; exact hp23
                · have h1 : (⟨t.1, by omega⟩ : Fin 4) = 3 := Fin.ext ht
                  have h2 : (⟨(t.1 + 1) % C0.card, hm4 ▸ Nat.mod_lt _ (by omega)⟩ : Fin 4) = 0 := Fin.ext (by simp [ht, hm4])
                  rw [h1, h2]; exact hcyc.symm }
          exact hasHamPathFromNu_of_cycle G (by omega) Ccyc hC0u
        have h_cds2_of_adj : ∀ a b : V, a ∈ C0 → b ∈ C0 → G.Adj u a → G.Adj a b →
            (G.Adj a (P3.f 0) ∨ G.Adj b (P3.f 0)) → (G.Adj a (P3.f 1) ∨ G.Adj b (P3.f 1)) →
            (G.Adj a (P3.f 2) ∨ G.Adj b (P3.f 2)) →
            (G.Adj a (P3.f 3) ∨ G.Adj b (P3.f 3)) → CompCDS_k G C0 u 2 := by
          intro a b haC hbC hua hab d0 d1 d2 d3
          refine ⟨{a, b}, fun w hw => by
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact haC
              · rw [Finset.mem_singleton.mp hw']; exact hbC, ?_,
            isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G hab) (Finset.mem_insert_self a _) hua, fun v hv => ?_⟩
          · have := Finset.card_insert_le a {b}; rw [Finset.card_singleton] at this; omega
          · obtain ⟨k, rfl⟩ := hP3surj v hv
            have hdom_k : ∀ (h : G.Adj a (P3.f k) ∨ G.Adj b (P3.f k)),
                ∃ d ∈ insert u ({a, b} : Finset V), d ∈ closedN G (P3.f k) := fun h => by
              rcases h with ha | hb
              · exact ⟨a, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset _ a).mpr ha.symm)⟩
              · exact ⟨b, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset _ b).mpr hb.symm)⟩
            fin_cases k
            · by_cases h : P3.f 0 = a ∨ P3.f 0 = b
              · rcases h with h | h <;> [exact ⟨a, by simp, h ▸ Finset.mem_insert_self _ _⟩; exact ⟨b, by simp, h ▸ Finset.mem_insert_self _ _⟩]
              · exact hdom_k d0
            · by_cases h : P3.f 1 = a ∨ P3.f 1 = b
              · rcases h with h | h <;> [exact ⟨a, by simp, h ▸ Finset.mem_insert_self _ _⟩; exact ⟨b, by simp, h ▸ Finset.mem_insert_self _ _⟩]
              · exact hdom_k d1
            · by_cases h : P3.f 2 = a ∨ P3.f 2 = b
              · rcases h with h | h <;> [exact ⟨a, by simp, h ▸ Finset.mem_insert_self _ _⟩; exact ⟨b, by simp, h ▸ Finset.mem_insert_self _ _⟩]
              · exact hdom_k d2
            · by_cases h : P3.f 3 = a ∨ P3.f 3 = b
              · rcases h with h | h <;> [exact ⟨a, by simp, h ▸ Finset.mem_insert_self _ _⟩; exact ⟨b, by simp, h ▸ Finset.mem_insert_self _ _⟩]
              · exact hdom_k d3
        have hP3_hp : G.Adj u (P3.f 0) → HasHamPathFromNu G C0 u := fun hu0 =>
          ⟨{ f := fun i => P3.f ⟨i.1, by omega⟩
             inj := fun a b hab => Fin.ext (by have h := congrArg Fin.val (P3.inj hab); dsimp at h; exact h)
             adj := fun i => P3.adj ⟨i.1, by omega⟩ },
           fun i => hP3cov ⟨i.1, by omega⟩,
           fun v hv => by obtain ⟨k, hk⟩ := hP3surj v hv; exact ⟨⟨k.1, by omega⟩, hk⟩, hu0⟩
        have hP3_hp_end : G.Adj u (P3.f 3) → HasHamPathFromNu G C0 u := fun hu3 => by
          let P3r := P3.reverse
          have hr0 : P3r.f 0 = P3.f 3 := by simp [P3r, PathVec.reverse, Fin.rev]
          exact ⟨{ f := fun i => P3r.f ⟨i.1, by omega⟩
                   inj := fun a b hab => Fin.ext (by have h := congrArg Fin.val (P3r.inj hab); dsimp at h; exact h)
                   adj := fun i => P3r.adj ⟨i.1, by omega⟩ },
            fun i => hP3cov _,
            fun v hv => by obtain ⟨k, hk⟩ := hP3surj v hv; exact ⟨⟨3 - k.1, by omega⟩, by
              dsimp [P3r]; convert hk using 1; simp [PathVec.reverse]; congr 1; exact Fin.ext (by simp [Fin.rev]; omega)⟩,
            hr0 ▸ hu3⟩
        by_cases h1 : G.Adj u (P3.f 1)
        · have hComp2 := h_cds2_of_adj (P3.f 1) (P3.f 2) (hP3cov 1) (hP3cov 2) h1 hp12
            (Or.inl hp01.symm) (Or.inr hp12.symm) (Or.inl hp12) (Or.inr hp23)
          by_cases h0 : G.Adj u (P3.f 0)
          · exact Or.inr ⟨hComp2, hP3_hp h0⟩
          · by_cases h3 : G.Adj u (P3.f 3)
            · exact Or.inr ⟨hComp2, hP3_hp_end h3⟩
            · by_cases h03 : G.Adj (P3.f 0) (P3.f 3)
              · exact Or.inr ⟨hComp2, h_cyc_hp h03⟩
              · exfalso
                by_cases h0z : P3.f 0 = z
                · have h3z : P3.f 3 ≠ z := fun h => by
                    rw [← h0z] at h; have := congrArg Fin.val (P3.inj h); dsimp at this; omega
                  have h3_3 := hmin_C0 (P3.f 3) (hP3cov 3) h3z h3
                  have hsub3 : G.neighborFinset (P3.f 3) ∩ C0 ⊆ {P3.f 1, P3.f 2} := fun w hw => by
                    obtain ⟨k, rfl⟩ := hP3surj w (Finset.mem_inter.mp hw).2
                    have hlw := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1
                    fin_cases k
                    · exact absurd hlw.symm h03
                    · simp
                    · simp
                    · exact absurd hlw (G.loopless.irrefl _)
                  have hc := (Finset.card_le_card hsub3).trans (Finset.card_insert_le _ _); rw [Finset.card_singleton] at hc; omega
                · have h0_3 := hmin_C0 (P3.f 0) (hP3cov 0) h0z h0
                  have hsub0 : G.neighborFinset (P3.f 0) ∩ C0 ⊆ {P3.f 1, P3.f 2} := fun w hw => by
                    obtain ⟨k, rfl⟩ := hP3surj w (Finset.mem_inter.mp hw).2
                    have h0w := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1
                    fin_cases k
                    · exact absurd h0w (G.loopless.irrefl _)
                    · simp
                    · simp
                    · exact absurd h0w h03
                  have hc := (Finset.card_le_card hsub0).trans Finset.card_le_two; omega
        · by_cases h2 : G.Adj u (P3.f 2)
          · have hComp2 := h_cds2_of_adj (P3.f 2) (P3.f 1) (hP3cov 2) (hP3cov 1) h2 hp12.symm
              (Or.inr hp01.symm) (Or.inl hp12.symm) (Or.inr hp12) (Or.inl hp23)
            by_cases h0 : G.Adj u (P3.f 0)
            · exact Or.inr ⟨hComp2, hP3_hp h0⟩
            · by_cases h3 : G.Adj u (P3.f 3)
              · exact Or.inr ⟨hComp2, hP3_hp_end h3⟩
              · by_cases h03 : G.Adj (P3.f 0) (P3.f 3)
                · exact Or.inr ⟨hComp2, h_cyc_hp h03⟩
                · exfalso
                  by_cases h0z : P3.f 0 = z
                  · have h3z : P3.f 3 ≠ z := fun h => by
                      rw [← h0z] at h; have := congrArg Fin.val (P3.inj h); dsimp at this; omega
                    have h3_3 := hmin_C0 (P3.f 3) (hP3cov 3) h3z h3
                    have hsub3 : G.neighborFinset (P3.f 3) ∩ C0 ⊆ {P3.f 1, P3.f 2} := fun w hw => by
                      obtain ⟨k, rfl⟩ := hP3surj w (Finset.mem_inter.mp hw).2
                      have hlw := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1
                      fin_cases k
                      · exact absurd hlw.symm h03
                      · simp
                      · simp
                      · exact absurd hlw (G.loopless.irrefl _)
                    have hc := (Finset.card_le_card hsub3).trans (Finset.card_insert_le _ _); rw [Finset.card_singleton] at hc; omega
                  · have h0_3 := hmin_C0 (P3.f 0) (hP3cov 0) h0z h0
                    have hsub0 : G.neighborFinset (P3.f 0) ∩ C0 ⊆ {P3.f 1, P3.f 2} := fun w hw => by
                      obtain ⟨k, rfl⟩ := hP3surj w (Finset.mem_inter.mp hw).2
                      have h0w := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1
                      fin_cases k
                      · exact absurd h0w (G.loopless.irrefl _)
                      · simp
                      · simp
                      · exact absurd h0w h03
                    have hc := (Finset.card_le_card hsub0).trans Finset.card_le_two; omega
          · have h0_or_3 : G.Adj u (P3.f 0) ∨ G.Adj u (P3.f 3) := by
              obtain ⟨x, hxC, hux⟩ := hC0u
              obtain ⟨k, rfl⟩ := hP3surj x hxC
              fin_cases k
              · exact Or.inl hux
              · exact absurd hux h1
              · exact absurd hux h2
              · exact Or.inr hux
            have h1z_or_2z : P3.f 1 ≠ z ∨ P3.f 2 ≠ z := by
              by_contra hnot; push Not at hnot
              have := congrArg Fin.val (P3.inj (hnot.1.trans hnot.2.symm)); dsimp at this; omega
            rcases h0_or_3 with h0 | h3
            · by_cases h02 : G.Adj (P3.f 0) (P3.f 2)
              · exact Or.inr ⟨h_cds2_of_adj (P3.f 0) (P3.f 2) (hP3cov 0) (hP3cov 2) h0 h02
                  (Or.inr h02.symm) (Or.inl hp01) (Or.inl h02) (Or.inr hp23), hP3_hp h0⟩
              · have h1z : P3.f 1 ≠ z := fun h => by
                  have h2z : P3.f 2 ≠ z := fun h' => by
                    have := congrArg Fin.val (P3.inj (h.trans h'.symm)); dsimp at this; omega
                  have h2_3 := hmin_C0 (P3.f 2) (hP3cov 2) h2z h2
                  have hsub2 : G.neighborFinset (P3.f 2) ∩ C0 ⊆ {P3.f 1, P3.f 3} := fun w hw => by
                    obtain ⟨k, rfl⟩ := hP3surj w (Finset.mem_inter.mp hw).2
                    have h2w := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1
                    fin_cases k
                    · exact absurd h2w.symm h02
                    · simp
                    · exact absurd h2w (G.loopless.irrefl _)
                    · simp
                  have hc := (Finset.card_le_card hsub2).trans (Finset.card_insert_le _ _); rw [Finset.card_singleton] at hc; omega
                have h1_3 := hmin_C0 (P3.f 1) (hP3cov 1) h1z h1
                have h13 : G.Adj (P3.f 1) (P3.f 3) := by
                  by_contra hn13
                  have hsub1 : G.neighborFinset (P3.f 1) ∩ C0 ⊆ {P3.f 0, P3.f 2} := fun w hw => by
                    obtain ⟨k, rfl⟩ := hP3surj w (Finset.mem_inter.mp hw).2
                    have h1w := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1
                    fin_cases k
                    · simp
                    · exact absurd h1w (G.loopless.irrefl _)
                    · simp
                    · exact absurd h1w hn13
                  have hc := (Finset.card_le_card hsub1).trans (Finset.card_insert_le _ _); rw [Finset.card_singleton] at hc; omega
                exact Or.inr ⟨h_cds2_of_adj (P3.f 0) (P3.f 1) (hP3cov 0) (hP3cov 1) h0 hp01
                  (Or.inr hp01.symm) (Or.inl hp01) (Or.inr hp12) (Or.inr h13), hP3_hp h0⟩
            · by_cases h13 : G.Adj (P3.f 1) (P3.f 3)
              · exact Or.inr ⟨h_cds2_of_adj (P3.f 3) (P3.f 1) (hP3cov 3) (hP3cov 1) h3 h13.symm
                  (Or.inr hp01.symm) (Or.inl h13.symm) (Or.inr hp12) (Or.inr h13), hP3_hp_end h3⟩
              · have h2z : P3.f 2 ≠ z := fun h => by
                  have h1z : P3.f 1 ≠ z := fun h' => by
                    have := congrArg Fin.val (P3.inj (h.trans h'.symm)); dsimp at this; omega
                  have h1_3 := hmin_C0 (P3.f 1) (hP3cov 1) h1z h1
                  have hsub1 : G.neighborFinset (P3.f 1) ∩ C0 ⊆ {P3.f 0, P3.f 2} := fun w hw => by
                    obtain ⟨k, rfl⟩ := hP3surj w (Finset.mem_inter.mp hw).2
                    have h1w := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1
                    fin_cases k
                    · simp
                    · exact absurd h1w (G.loopless.irrefl _)
                    · simp
                    · exact absurd h1w h13
                  have hc := (Finset.card_le_card hsub1).trans (Finset.card_insert_le _ _); rw [Finset.card_singleton] at hc; omega
                have h2_3 := hmin_C0 (P3.f 2) (hP3cov 2) h2z h2
                have h02 : G.Adj (P3.f 0) (P3.f 2) := by
                  by_contra hn02
                  have hsub2 : G.neighborFinset (P3.f 2) ∩ C0 ⊆ {P3.f 1, P3.f 3} := fun w hw => by
                    obtain ⟨k, rfl⟩ := hP3surj w (Finset.mem_inter.mp hw).2
                    have h2w := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1
                    fin_cases k
                    · exact absurd h2w.symm hn02
                    · simp
                    · exact absurd h2w (G.loopless.irrefl _)
                    · simp
                  have hc := (Finset.card_le_card hsub2).trans (Finset.card_insert_le _ _); rw [Finset.card_singleton] at hc; omega
                exact Or.inr ⟨h_cds2_of_adj (P3.f 3) (P3.f 2) (hP3cov 3) (hP3cov 2) h3 hp23.symm
                  (Or.inr h02.symm) (Or.inr hp12.symm) (Or.inl hp23.symm) (Or.inr hp23), hP3_hp_end h3⟩
      · -- C0.card = 5: P = [0, 1, 2, 3, 4]
        have hm5 : C0.card = 5 := by omega
        have hp01 : G.Adj (P.f 0) (P.f 1) := by convert P.adj ⟨0, by omega⟩ using 2 <;> first | rfl | exact Fin.ext (by simp [hm5])
        have hp12 : G.Adj (P.f 1) (P.f ⟨2, by omega⟩) := by convert P.adj ⟨1, by omega⟩ using 2 <;> first | rfl | exact Fin.ext (by simp [hm5])
        have hp23 : G.Adj (P.f ⟨2, by omega⟩) (P.f ⟨3, by omega⟩) := by convert P.adj ⟨2, by omega⟩ using 2 <;> exact Fin.ext (by simp)
        have hp34 : G.Adj (P.f ⟨3, by omega⟩) (P.f ⟨4, by omega⟩) := by convert P.adj ⟨3, by omega⟩ using 2 <;> exact Fin.ext (by simp)
        have close_5_path : ∀ (Q : PathVec G 4), (∀ i, Q.f i ∈ C0) → (∀ v ∈ C0, ∃ i, Q.f i = v) →
            G.Adj u (Q.f 0) →
            CompCDS_k G C0 u 3 ∨ (CompCDS_k G C0 u 2 ∧ HasHamPathFromNu G C0 u) := by
          intro Q hQcov hQsurj huQ0
          have hq01 : G.Adj (Q.f 0) (Q.f 1) := Q.adj 0
          have hq12 : G.Adj (Q.f 1) (Q.f 2) := Q.adj 1
          have hq23 : G.Adj (Q.f 2) (Q.f 3) := Q.adj 2
          have hq34 : G.Adj (Q.f 3) (Q.f 4) := Q.adj 3
          have hHP : HasHamPathFromNu G C0 u :=
            ⟨{ f := fun i => Q.f ⟨i.1, by omega⟩
               inj := fun a b hab => Fin.ext (by have h := congrArg Fin.val (Q.inj hab); dsimp at h; exact h)
               adj := fun i => Q.adj ⟨i.1, by omega⟩ },
            fun i => hQcov ⟨i.1, by omega⟩, fun v hv => by obtain ⟨k, hk⟩ := hQsurj v hv; exact ⟨⟨k.1, by omega⟩, hk⟩, huQ0⟩
          have cds_triple : ∀ (a b c : V), a ∈ C0 → b ∈ C0 → c ∈ C0 →
              G.Adj u a → G.Adj a b → G.Adj b c →
              (∀ v ∈ C0, v = a ∨ v = b ∨ v = c ∨ G.Adj v a ∨ G.Adj v b ∨ G.Adj v c) →
              CompCDS_k G C0 u 2 := by
            intro a b c haC hbC hcC hua hab hbc hdom
            refine ⟨{a, b, c}, fun w hw => by
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact haC
              · rcases Finset.mem_insert.mp hw' with rfl | hw''
                · exact hbC
                · rw [Finset.mem_singleton.mp hw'']; exact hcC, ?_,
              isConnectedSet_insert_of_adj G (isConnectedSet_triple_of_adj G hab hbc) (Finset.mem_insert_self a _) hua, fun v hv => ?_⟩
            · have := Finset.card_insert_le a {b, c}; have := Finset.card_insert_le b {c}; rw [Finset.card_singleton] at *; omega
            · rcases hdom v hv with hva' | hvb' | hvc' | hva | hvb | hvc
              · rw [hva']; exact ⟨a, by simp, Finset.mem_insert_self _ _⟩
              · rw [hvb']; exact ⟨b, by simp, Finset.mem_insert_self _ _⟩
              · rw [hvc']; exact ⟨c, by simp, Finset.mem_insert_self _ _⟩
              · exact ⟨a, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v a).mpr hva)⟩
              · exact ⟨b, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v b).mpr hvb)⟩
              · exact ⟨c, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v c).mpr hvc)⟩
          have cds_pair : ∀ (a b : V), a ∈ C0 → b ∈ C0 → G.Adj u a → G.Adj a b →
              (∀ v ∈ C0, v = a ∨ v = b ∨ G.Adj v a ∨ G.Adj v b) → CompCDS_k G C0 u 3 := by
            intro a b haC hbC hua hab hdom
            refine ⟨{a, b}, fun w hw => by
                rcases Finset.mem_insert.mp hw with rfl | hw'
                · exact haC
                · exact (Finset.mem_singleton.mp hw') ▸ hbC, ?_,
              isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G hab) (Finset.mem_insert_self a _) hua, fun v hv => ?_⟩
            · have := Finset.card_insert_le a {b}; rw [Finset.card_singleton] at this; omega
            · rcases hdom v hv with hva' | hvb' | hva | hvb
              · rw [hva']; exact ⟨a, by simp, Finset.mem_insert_self _ _⟩
              · rw [hvb']; exact ⟨b, by simp, Finset.mem_insert_self _ _⟩
              · exact ⟨a, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v a).mpr hva)⟩
              · exact ⟨b, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v b).mpr hvb)⟩
          have cds_conn3 : ∀ (a b c : V), a ∈ C0 → b ∈ C0 → c ∈ C0 →
              IsConnectedSet G (insert u {a, b, c}) →
              (∀ v ∈ C0, v = a ∨ v = b ∨ v = c ∨ G.Adj v a ∨ G.Adj v b ∨ G.Adj v c) →
              CompCDS_k G C0 u 2 := by
            intro a b c haC hbC hcC hconn hdom
            refine ⟨{a, b, c}, fun w hw => by
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact haC
              · rcases Finset.mem_insert.mp hw' with rfl | hw''
                · exact hbC
                · rw [Finset.mem_singleton.mp hw'']; exact hcC, ?_, hconn, fun v hv => ?_⟩
            · have := Finset.card_insert_le a {b, c}; have := Finset.card_insert_le b {c}; rw [Finset.card_singleton] at *; omega
            · rcases hdom v hv with hva' | hvb' | hvc' | hva | hvb | hvc
              · rw [hva']; exact ⟨a, by simp, Finset.mem_insert_self _ _⟩
              · rw [hvb']; exact ⟨b, by simp, Finset.mem_insert_self _ _⟩
              · rw [hvc']; exact ⟨c, by simp, Finset.mem_insert_self _ _⟩
              · exact ⟨a, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v a).mpr hva)⟩
              · exact ⟨b, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v b).mpr hvb)⟩
              · exact ⟨c, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v c).mpr hvc)⟩
          have conn_u_a_bc : ∀ a b c : V, G.Adj u a → G.Adj u b → G.Adj b c →
              IsConnectedSet G (insert u {a, b, c}) := fun a b c hua hub hbc => by
            have hu_in : u ∈ insert u ({a, b, c} : Finset V) := Finset.mem_insert_self u _
            have ha_in : a ∈ insert u ({a, b, c} : Finset V) := by simp
            have hb_in : b ∈ insert u ({a, b, c} : Finset V) := by simp
            have hc_in : c ∈ insert u ({a, b, c} : Finset V) := by simp
            refine ⟨⟨u, hu_in⟩, fun x hx y hy => ?_⟩
            have hru : ∀ w ∈ insert u ({a, b, c} : Finset V), ReachIn G (insert u {a, b, c}) w u := fun w hw => by
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact rIn_refl G _ hu_in
              · rcases Finset.mem_insert.mp hw' with rfl | hw''
                · exact rIn_step G _ ha_in hu_in hua.symm
                · rcases Finset.mem_insert.mp hw'' with rfl | hw'''
                  · exact rIn_step G _ hb_in hu_in hub.symm
                  · rw [Finset.mem_singleton.mp hw''']
                    exact rIn_trans G _ (rIn_step G _ hc_in hb_in hbc.symm) (rIn_step G _ hb_in hu_in hub.symm)
            exact rIn_trans G _ (hru x hx) (rIn_symm G _ (hru y hy))
          by_cases h1u : G.Adj u (Q.f 1)
          · exact Or.inr ⟨cds_triple (Q.f 1) (Q.f 2) (Q.f 3) (hQcov 1) (hQcov 2) (hQcov 3) h1u hq12 hq23 (fun v hv => by
              obtain ⟨k, rfl⟩ := hQsurj v hv
              fin_cases k
              · exact Or.inr (Or.inr (Or.inr (Or.inl hq01)))
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq34.symm))))), hHP⟩
          · by_cases h2u : G.Adj u (Q.f 2)
            · exact Or.inr ⟨cds_conn3 (Q.f 0) (Q.f 2) (Q.f 3) (hQcov 0) (hQcov 2) (hQcov 3)
                (conn_u_a_bc (Q.f 0) (Q.f 2) (Q.f 3) huQ0 h2u hq23) (fun v hv => by
                  obtain ⟨k, rfl⟩ := hQsurj v hv
                  fin_cases k
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr (Or.inr (Or.inl hq01.symm)))
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr (Or.inl rfl))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq34.symm))))), hHP⟩
            · by_cases h3u : G.Adj u (Q.f 3)
              · exact Or.inr ⟨cds_conn3 (Q.f 0) (Q.f 3) (Q.f 2) (hQcov 0) (hQcov 3) (hQcov 2)
                  (conn_u_a_bc (Q.f 0) (Q.f 3) (Q.f 2) huQ0 h3u hq23.symm) (fun v hv => by
                    obtain ⟨k, rfl⟩ := hQsurj v hv
                    fin_cases k
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inr (Or.inr (Or.inl hq01.symm)))
                    · exact Or.inr (Or.inr (Or.inl rfl))
                    · exact Or.inr (Or.inl rfl)
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq34.symm))))), hHP⟩
              · by_cases h4u : G.Adj u (Q.f 4)
                · exact Or.inr ⟨cds_conn3 (Q.f 4) (Q.f 0) (Q.f 1) (hQcov 4) (hQcov 0) (hQcov 1)
                    (conn_u_a_bc (Q.f 4) (Q.f 0) (Q.f 1) h4u huQ0 hq01) (fun v hv => by
                      obtain ⟨k, rfl⟩ := hQsurj v hv
                      fin_cases k
                      · exact Or.inr (Or.inl rfl)
                      · exact Or.inr (Or.inr (Or.inl rfl))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq12.symm))))
                      · exact Or.inr (Or.inr (Or.inr (Or.inl hq34)))
                      · exact Or.inl rfl), hHP⟩
                · -- N(u) ∩ C0 = {Q.f 0}
                  by_cases h3z : Q.f 3 ≠ z
                  · have h3_deg := hmin_C0 (Q.f 3) (hQcov 3) h3z h3u
                    have h3_hit : G.Adj (Q.f 3) (Q.f 0) ∨ G.Adj (Q.f 3) (Q.f 1) := by
                      by_contra hnot; push Not at hnot
                      have hsub3 : G.neighborFinset (Q.f 3) ∩ C0 ⊆ {Q.f 2, Q.f 4} := fun w hw => by
                        obtain ⟨k, rfl⟩ := hQsurj w (Finset.mem_inter.mp hw).2
                        have h3w := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1
                        fin_cases k
                        · exact absurd h3w hnot.1
                        · exact absurd h3w hnot.2
                        · simp
                        · exact absurd h3w (G.loopless.irrefl _)
                        · simp
                      have hc := (Finset.card_le_card hsub3).trans (Finset.card_insert_le _ _); rw [Finset.card_singleton] at hc; omega
                    rcases h3_hit with h30 | h31
                    · exact Or.inl (cds_pair (Q.f 0) (Q.f 3) (hQcov 0) (hQcov 3) huQ0 h30.symm (fun v hv => by
                        obtain ⟨k, rfl⟩ := hQsurj v hv
                        fin_cases k
                        · exact Or.inl rfl
                        · exact Or.inr (Or.inr (Or.inl hq01.symm))
                        · exact Or.inr (Or.inr (Or.inr hq23))
                        · exact Or.inr (Or.inl rfl)
                        · exact Or.inr (Or.inr (Or.inr hq34.symm))))
                    · exact Or.inr ⟨cds_triple (Q.f 0) (Q.f 1) (Q.f 3) (hQcov 0) (hQcov 1) (hQcov 3) huQ0 hq01 h31.symm (fun v hv => by
                        obtain ⟨k, rfl⟩ := hQsurj v hv
                        fin_cases k
                        · exact Or.inl rfl
                        · exact Or.inr (Or.inl rfl)
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq12.symm))))
                        · exact Or.inr (Or.inr (Or.inl rfl))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq34.symm))))), hHP⟩
                  · have h3zeq : Q.f 3 = z := not_ne_iff.mp h3z
                    have h4z : Q.f 4 ≠ z := fun h => by
                      rw [← h3zeq] at h; have := congrArg Fin.val (Q.inj h); dsimp at this; omega
                    have h4_deg := hmin_C0 (Q.f 4) (hQcov 4) h4z h4u
                    have h4_hit : G.Adj (Q.f 4) (Q.f 0) ∨ (G.Adj (Q.f 4) (Q.f 1) ∧ G.Adj (Q.f 4) (Q.f 2)) := by
                      by_cases h40 : G.Adj (Q.f 4) (Q.f 0)
                      · exact Or.inl h40
                      · right; by_contra hnot
                        have hsub4 : G.neighborFinset (Q.f 4) ∩ C0 ⊆ {Q.f 3, (if G.Adj (Q.f 4) (Q.f 1) then Q.f 1 else Q.f 2)} := fun w hw => by
                          obtain ⟨k, rfl⟩ := hQsurj w (Finset.mem_inter.mp hw).2
                          have h4w := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1
                          fin_cases k
                          · exact absurd h4w h40
                          · split_ifs with h41
                            · simp
                            · exact absurd h4w h41
                          · split_ifs with h41
                            · exact absurd h4w (fun h42 => hnot ⟨h41, h42⟩)
                            · simp
                          · simp
                          · exact absurd h4w (G.loopless.irrefl _)
                        have hc := (Finset.card_le_card hsub4).trans (Finset.card_insert_le _ _); rw [Finset.card_singleton] at hc; omega
                    rcases h4_hit with h40 | ⟨h41, h42⟩
                    · exact Or.inr ⟨cds_conn3 (Q.f 1) (Q.f 0) (Q.f 4) (hQcov 1) (hQcov 0) (hQcov 4)
                        (by refine isConnectedSet_insert_of_adj G (isConnectedSet_triple_of_adj G hq01.symm h40.symm)
                              (Finset.mem_insert_of_mem (Finset.mem_insert_self (Q.f 0) _)) huQ0)
                        (fun v hv => by
                          obtain ⟨k, rfl⟩ := hQsurj v hv
                          fin_cases k
                          · exact Or.inr (Or.inl rfl)
                          · exact Or.inl rfl
                          · exact Or.inr (Or.inr (Or.inr (Or.inl hq12.symm)))
                          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq34))))
                          · exact Or.inr (Or.inr (Or.inl rfl))), hHP⟩
                    · exact Or.inr ⟨cds_triple (Q.f 0) (Q.f 1) (Q.f 4) (hQcov 0) (hQcov 1) (hQcov 4) huQ0 hq01 h41.symm (fun v hv => by
                        obtain ⟨k, rfl⟩ := hQsurj v hv
                        fin_cases k
                        · exact Or.inl rfl
                        · exact Or.inr (Or.inl rfl)
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h42.symm))))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq34))))
                        · exact Or.inr (Or.inr (Or.inl rfl))), hHP⟩
        -- Apply close_5_path to P, P.reverse, or rotated/rerouted 5-path!
        let P4 : PathVec G 4 :=
          { f := fun i => P.f ⟨i.1, by omega⟩
            inj := fun a b hab => Fin.ext (by have h := congrArg Fin.val (P.inj hab); dsimp at h; exact h)
            adj := fun i => P.adj ⟨i.1, by omega⟩ }
        have hP4cov : ∀ i : Fin 5, P4.f i ∈ C0 := fun i => hPcover _
        have hP4surj : ∀ v ∈ C0, ∃ i : Fin 5, P4.f i = v := fun v hv => by
          obtain ⟨k, hk⟩ := hPsurj v hv; exact ⟨⟨k.1, by omega⟩, hk⟩
        by_cases h0u : G.Adj u (P4.f 0)
        · exact close_5_path P4 hP4cov hP4surj h0u
        · by_cases h4u : G.Adj u (P4.f 4)
          · let P4r := P4.reverse
            have hr0 : P4r.f 0 = P4.f 4 := by simp [P4r, PathVec.reverse, Fin.rev]
            exact close_5_path P4r (fun i => hP4cov _)
              (fun v hv => by obtain ⟨k, hk⟩ := hP4surj v hv; exact ⟨⟨4 - k.1, by omega⟩, by
                dsimp [P4r]; convert hk using 1; simp [PathVec.reverse]; congr 1; exact Fin.ext (by simp [Fin.rev]; omega)⟩)
              (hr0 ▸ h4u)
          · by_cases h04 : G.Adj (P4.f 0) (P4.f 4)
            · -- Hamiltonian cycle on 5 vertices: rotate to x ∈ N(u)!
              obtain ⟨x, hxC, hux⟩ := hC0u
              let Ccyc : CycleVec (G.induce (C0 : Set V)) C0.card :=
                { hm := by omega
                  f := fun t => ⟨P4.f ⟨t.1, by omega⟩, hP4cov _⟩
                  inj := fun a b hab => Fin.ext (by have h := congrArg Fin.val (P4.inj (congrArg Subtype.val hab)); dsimp at h; exact h)
                  adj := fun t => by
                    have hcases : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 := by omega
                    rcases hcases with ht | ht | ht | ht | ht
                    · have h1 : (⟨t.1, by omega⟩ : Fin 5) = 0 := Fin.ext ht
                      have h2 : (⟨(t.1 + 1) % C0.card, hm5 ▸ Nat.mod_lt _ (by omega)⟩ : Fin 5) = 1 := Fin.ext (by simp [ht, hm5])
                      rw [h1, h2]; exact P4.adj 0
                    · have h1 : (⟨t.1, by omega⟩ : Fin 5) = 1 := Fin.ext ht
                      have h2 : (⟨(t.1 + 1) % C0.card, hm5 ▸ Nat.mod_lt _ (by omega)⟩ : Fin 5) = 2 := Fin.ext (by simp [ht, hm5])
                      rw [h1, h2]; exact P4.adj 1
                    · have h1 : (⟨t.1, by omega⟩ : Fin 5) = 2 := Fin.ext ht
                      have h2 : (⟨(t.1 + 1) % C0.card, hm5 ▸ Nat.mod_lt _ (by omega)⟩ : Fin 5) = 3 := Fin.ext (by simp [ht, hm5])
                      rw [h1, h2]; exact P4.adj 2
                    · have h1 : (⟨t.1, by omega⟩ : Fin 5) = 3 := Fin.ext ht
                      have h2 : (⟨(t.1 + 1) % C0.card, hm5 ▸ Nat.mod_lt _ (by omega)⟩ : Fin 5) = 4 := Fin.ext (by simp [ht, hm5])
                      rw [h1, h2]; exact P4.adj 3
                    · have h1 : (⟨t.1, by omega⟩ : Fin 5) = 4 := Fin.ext ht
                      have h2 : (⟨(t.1 + 1) % C0.card, hm5 ▸ Nat.mod_lt _ (by omega)⟩ : Fin 5) = 0 := Fin.ext (by simp [ht, hm5])
                      rw [h1, h2]; exact h04.symm }
              obtain ⟨P', hP'cov, hP'surj, huP'⟩ := hasHamPathFromNu_of_cycle G (by omega) Ccyc ⟨x, hxC, hux⟩
              exact close_5_path
                { f := fun i => P'.f ⟨i.1, by omega⟩
                  inj := fun a b hab => Fin.ext (by have h := congrArg Fin.val (P'.inj hab); dsimp at h; exact h)
                  adj := fun i => P'.adj ⟨i.1, by omega⟩ }
                (fun i => hP'cov ⟨i.1, by omega⟩) (fun v hv => by obtain ⟨k, hk⟩ := hP'surj v hv; exact ⟨⟨k.1, by omega⟩, hk⟩) huP'
            · -- ¬ u ~ P.f 0, ¬ u ~ P.f 4, ¬ P.f 0 ~ P.f 4!
              -- Helper: when Q = [q0, q1, q2, q3, q4], ¬ u ~ q0, ¬ u ~ q4, ¬ q0 ~ q4, q0 ≠ z,
              -- handle q1 ∈ N(u), q2 ∈ N(u), q3 ∈ N(u)!
              have solve_not04_q0nez : ∀ (Q : PathVec G 4), (∀ i, Q.f i ∈ C0) → (∀ v ∈ C0, ∃ i, Q.f i = v) →
                  ¬ G.Adj u (Q.f 0) → ¬ G.Adj u (Q.f 4) → ¬ G.Adj (Q.f 0) (Q.f 4) →
                  Q.f 0 ≠ z → CompCDS_k G C0 u 3 ∨ (CompCDS_k G C0 u 2 ∧ HasHamPathFromNu G C0 u) := by
                intro Q hQcov hQsurj hu0 hu4 h04' hq0z
                have hq01 : G.Adj (Q.f 0) (Q.f 1) := Q.adj 0
                have hq12 : G.Adj (Q.f 1) (Q.f 2) := Q.adj 1
                have hq23 : G.Adj (Q.f 2) (Q.f 3) := Q.adj 2
                have hq34 : G.Adj (Q.f 3) (Q.f 4) := Q.adj 3
                have hq0_deg := hmin_C0 (Q.f 0) (hQcov 0) hq0z hu0
                have hq0_sub : G.neighborFinset (Q.f 0) ∩ C0 ⊆ {Q.f 1, Q.f 2, Q.f 3} := fun w hw => by
                  obtain ⟨k, rfl⟩ := hQsurj w (Finset.mem_inter.mp hw).2
                  have h0w := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1
                  fin_cases k
                  · exact absurd h0w (G.loopless.irrefl _)
                  · simp
                  · simp
                  · simp
                  · exact absurd h0w h04'
                have hq0_eq : G.neighborFinset (Q.f 0) ∩ C0 = {Q.f 1, Q.f 2, Q.f 3} :=
                  Finset.eq_of_subset_of_card_le hq0_sub (by
                    have := Finset.card_insert_le (Q.f 1) {Q.f 2, Q.f 3}; have := Finset.card_insert_le (Q.f 2) {Q.f 3}; rw [Finset.card_singleton] at *; omega)
                have hq02 : G.Adj (Q.f 0) (Q.f 2) := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (by rw [hq0_eq]; simp)).1
                have hq03 : G.Adj (Q.f 0) (Q.f 3) := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (by rw [hq0_eq]; simp)).1
                have build_perm : ∀ (s : Fin 5 → Fin 5), Function.Injective s →
                    (∀ t : Fin 4, G.Adj (Q.f (s t.castSucc)) (Q.f (s t.succ))) →
                    G.Adj u (Q.f (s 0)) →
                    CompCDS_k G C0 u 3 ∨ (CompCDS_k G C0 u 2 ∧ HasHamPathFromNu G C0 u) := by
                  intro s hs_inj hs_adj hs_u
                  let R : PathVec G 4 := ⟨fun t => Q.f (s t), Q.inj.comp hs_inj, hs_adj⟩
                  exact close_5_path R (fun i => hQcov (s i)) (fun v hv => by
                    obtain ⟨k, hk⟩ := hQsurj v hv
                    have hsurj_s : Function.Surjective s := Finite.injective_iff_surjective.mp hs_inj
                    obtain ⟨t, rfl⟩ := hsurj_s k
                    exact ⟨t, hk⟩) hs_u
                by_cases h1u : G.Adj u (Q.f 1)
                · exact build_perm ![1, 0, 2, 3, 4] (by decide) (fun t => by
                    fin_cases t
                    · exact hq01.symm
                    · exact hq02
                    · exact hq23
                    · exact hq34) h1u
                · by_cases h2u : G.Adj u (Q.f 2)
                  · exact build_perm ![2, 1, 0, 3, 4] (by decide) (fun t => by
                      fin_cases t
                      · exact hq12.symm
                      · exact hq01.symm
                      · exact hq03
                      · exact hq34) h2u
                  · have h3u : G.Adj u (Q.f 3) := by
                      obtain ⟨x, hxC, hux⟩ := hC0u
                      obtain ⟨k, rfl⟩ := hQsurj x hxC
                      fin_cases k
                      · exact absurd hux hu0
                      · exact absurd hux h1u
                      · exact absurd hux h2u
                      · exact hux
                      · exact absurd hux hu4
                    by_cases h4z : Q.f 4 = z
                    · refine Or.inl ⟨{Q.f 3, Q.f 0}, fun w hw => by
                          rcases Finset.mem_insert.mp hw with rfl | hw'
                          · exact hQcov 3
                          · rw [Finset.mem_singleton.mp hw']; exact hQcov 0, ?_,
                        isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G hq03.symm) (Finset.mem_insert_self _ _) h3u, fun v hv => ?_⟩
                      · have := Finset.card_insert_le (Q.f 3) {Q.f 0}; rw [Finset.card_singleton] at this; omega
                      · obtain ⟨k, rfl⟩ := hQsurj v hv
                        fin_cases k
                        · exact ⟨Q.f 0, by simp, Finset.mem_insert_self _ _⟩
                        · exact ⟨Q.f 0, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hq01.symm)⟩
                        · exact ⟨Q.f 3, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hq23)⟩
                        · exact ⟨Q.f 3, by simp, Finset.mem_insert_self _ _⟩
                        · exact ⟨Q.f 3, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hq34.symm)⟩
                    · have h4_deg := hmin_C0 (Q.f 4) (hQcov 4) h4z hu4
                      have h4_sub : G.neighborFinset (Q.f 4) ∩ C0 ⊆ {Q.f 1, Q.f 2, Q.f 3} := fun w hw => by
                        obtain ⟨k, rfl⟩ := hQsurj w (Finset.mem_inter.mp hw).2
                        have h4w := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1
                        fin_cases k
                        · exact absurd h4w (fun h => h04' h.symm)
                        · simp
                        · simp
                        · simp
                        · exact absurd h4w (G.loopless.irrefl _)
                      have h4_eq : G.neighborFinset (Q.f 4) ∩ C0 = {Q.f 1, Q.f 2, Q.f 3} :=
                        Finset.eq_of_subset_of_card_le h4_sub (by
                          have := Finset.card_insert_le (Q.f 1) {Q.f 2, Q.f 3}; have := Finset.card_insert_le (Q.f 2) {Q.f 3}; rw [Finset.card_singleton] at *; omega)
                      have h42 : G.Adj (Q.f 4) (Q.f 2) := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (by rw [h4_eq]; simp)).1
                      exact build_perm ![3, 4, 2, 1, 0] (by decide) (fun t => by
                        fin_cases t
                        · exact hq34
                        · exact h42
                        · exact hq12.symm
                        · exact hq01.symm) h3u
              by_cases h0z : P4.f 0 ≠ z
              · exact solve_not04_q0nez P4 hP4cov hP4surj h0u h4u h04 h0z
              · have h0zeq : P4.f 0 = z := not_ne_iff.mp h0z
                have h4z : P4.f 4 ≠ z := fun h => by
                  rw [← h0zeq] at h; have := congrArg Fin.val (P4.inj h); dsimp at this; omega
                let P4r := P4.reverse
                have hr0 : P4r.f 0 = P4.f 4 := by simp [P4r, PathVec.reverse, Fin.rev]
                have hr4 : P4r.f 4 = P4.f 0 := by simp [P4r, PathVec.reverse, Fin.rev]
                exact solve_not04_q0nez P4r (fun i => hP4cov _)
                  (fun v hv => by obtain ⟨k, hk⟩ := hP4surj v hv; exact ⟨⟨4 - k.1, by omega⟩, by
                    dsimp [P4r]; convert hk using 1; simp [PathVec.reverse]; congr 1; exact Fin.ext (by simp [Fin.rev]; omega)⟩)
                  (hr0 ▸ h4u) (hr4 ▸ h0u)
                  (by rw [hr0, hr4]; exact fun h => h04 h.symm)
                  (hr0 ▸ h4z)

/-! ## Section 5: `C1` Dichotomy (`|N(u) ∩ C1| ≥ 2`) and `m0 = 1` 2-Connected Closures -/

private lemma c1_kw3_tree_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (u : V) (huC : u ∉ C1) (hC1conn : IsConnectedSet G C1)
    (hge2 : 2 ≤ (G.neighborFinset u ∩ C1).card)
    (hminC1 : ∀ v ∈ C1, 3 ≤ (G.neighborFinset v ∩ insert u C1).card)
    (hcases : C1.card = 8 ∨ C1.card = 7 ∨ (C1.card = 6 ∧ 3 ≤ (G.neighborFinset u ∩ C1).card) ∨
      (C1.card = 6 ∧ 2 ≤ (G.neighborFinset u ∩ C1).card)) :
    CompCDS_k G C1 u (if C1.card = 8 ∨ C1.card = 7 ∨ (C1.card = 6 ∧ 3 ≤ (G.neighborFinset u ∩ C1).card) then 4 else 3) := by
  have hC1_3 : 3 ≤ C1.card := by rcases hcases with h | h | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hux : ∃ x ∈ C1, G.Adj u x := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u ∩ C1).card)
    exact ⟨x, (Finset.mem_inter.mp hx).2, (G.mem_neighborFinset u x).mp (Finset.mem_inter.mp hx).1⟩
  let U := insert u C1
  let H := G.induce (U : Set V)
  have hUconn : IsConnectedSet G U := isConnectedSet_insert_of_adj G hC1conn hux.choose_spec.1 hux.choose_spec.2
  have hHconn : H.Connected := induce_connected_of_isConnectedSet hUconn
  have hcardW : Fintype.card (U : Set V) = C1.card + 1 := by
    simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact Finset.card_insert_of_notMem huC
  have hHdeg : ∀ v : (U : Set V), H.degree v = (G.neighborFinset v.1 ∩ U).card :=
    induce_degree_eq_card_inter U
  have hHdeg_C1 : ∀ v : (U : Set V), v.1 ∈ C1 → 3 ≤ H.degree v := fun v hv => by
    rw [hHdeg]; exact hminC1 v.1 hv
  have hHdeg_u : H.degree ⟨u, Finset.mem_insert_self u C1⟩ = (G.neighborFinset u ∩ C1).card := by
    rw [hHdeg]; congr 1; ext w
    simp only [Finset.mem_inter, U, Finset.mem_insert, G.mem_neighborFinset]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.resolve_left (fun h => G.loopless.irrefl u (h ▸ h1))⟩,
           fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩⟩
  have hmin_out : ∀ v : (U : Set V), v ≠ ⟨u, Finset.mem_insert_self u C1⟩ → ¬ H.Adj ⟨u, Finset.mem_insert_self u C1⟩ v →
      3 ≤ H.degree v := fun v hne _ =>
    hHdeg_C1 v ((Finset.mem_insert.mp v.2).resolve_left (fun h => hne (Subtype.ext h)))
  by_cases h4 : C1.card = 8 ∨ C1.card = 7 ∨ (C1.card = 6 ∧ 3 ≤ (G.neighborFinset u ∩ C1).card)
  · rw [if_pos h4]
    rcases h4 with h8 | h7 | ⟨h6, h3⟩
    · obtain ⟨Tfin, hsp, htree, hdeg, hbd⟩ :=
        kw3_leaf_bound_root_tree' H hHconn ⟨u, Finset.mem_insert_self u C1⟩ (d := 2) (by omega) (by omega) hmin_out
      have hL4 : 4 ≤ (leafFinset Tfin).card := by
        rcases hbd with h1 | ⟨h2, h3'⟩
        · omega
        · have : 6 ≤ H.degree ⟨u, Finset.mem_insert_self u C1⟩ := by omega
          omega
      exact compCDS_k_of_induce_tree_any G C1 u huC hC1_3 Tfin hsp htree (Or.inl ⟨hdeg, hL4⟩)
    · obtain ⟨Tfin, hsp, htree, hdeg, hbd⟩ :=
        kw3_leaf_bound_root_tree' H hHconn ⟨u, Finset.mem_insert_self u C1⟩ (d := 2) (by omega) (by omega) hmin_out
      have hL4 : 4 ≤ (leafFinset Tfin).card := by
        rcases hbd with h1 | ⟨h2, h3'⟩
        · omega
        · have : 6 ≤ H.degree ⟨u, Finset.mem_insert_self u C1⟩ := by omega
          omega
      exact compCDS_k_of_induce_tree_any G C1 u huC hC1_3 Tfin hsp htree (Or.inl ⟨hdeg, hL4⟩)
    · obtain ⟨Tfin, hsp, htree, hdeg, hbd⟩ :=
        kw3_leaf_bound_root_tree' H hHconn ⟨u, Finset.mem_insert_self u C1⟩ (d := 3) (by omega) (by omega) hmin_out
      have hL4 : 4 ≤ (leafFinset Tfin).card := by
        rcases hbd with h1 | ⟨h2, h3'⟩
        · omega
        · have : 6 ≤ H.degree ⟨u, Finset.mem_insert_self u C1⟩ := by omega
          omega
      exact compCDS_k_of_induce_tree_any G C1 u huC hC1_3 Tfin hsp htree (Or.inl ⟨hdeg, hL4⟩)
  · rw [if_neg h4]
    have h6 : C1.card = 6 := by rcases hcases with h | h | ⟨h, h3'⟩ | ⟨h, _⟩ <;> [exact absurd (Or.inl h) h4; exact absurd (Or.inr (Or.inl h)) h4; exact absurd (Or.inr (Or.inr ⟨h, h3'⟩)) h4; exact h]
    have hHdu2 : 2 ≤ H.degree ⟨u, Finset.mem_insert_self u C1⟩ := by omega
    obtain ⟨Tfin, hsp, htree, hdeg, hbd⟩ :=
      kw3_leaf_bound_root_tree' H hHconn ⟨u, Finset.mem_insert_self u C1⟩ (d := 2) (by omega) hHdu2 hmin_out
    have hL3 : 3 ≤ (leafFinset Tfin).card := by
      rcases hbd with h1 | ⟨h2, h3'⟩
      · omega
      · have : 6 ≤ H.degree ⟨u, Finset.mem_insert_self u C1⟩ := by omega
        omega
    exact compCDS_k_of_induce_tree_any G C1 u huC hC1_3 Tfin hsp htree (Or.inl ⟨hdeg, hL3⟩)

private lemma c1_m3_close (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (u : V) (huC : u ∉ C1) (hC1conn : IsConnectedSet G C1)
    (hge2 : 2 ≤ (G.neighborFinset u ∩ C1).card)
    (hminC1 : ∀ v ∈ C1, 3 ≤ (G.neighborFinset v ∩ insert u C1).card)
    (hm3 : C1.card = 3) :
    CompCDS_k G C1 u 3 ∧ (HasHamPathFromNu G C1 u ∨ CompCDS_k G C1 u 4) := by
  haveI : Nonempty (C1 : Set V) := Finset.Nonempty.to_subtype (Finset.card_pos.mp (by omega : 0 < C1.card))
  have hNu_all : G.neighborFinset u ∩ C1 = C1 := by
    by_contra hne
    have hsub : G.neighborFinset u ∩ C1 ⊂ C1 := _root_.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, hne⟩
    obtain ⟨v, hvC, hvN⟩ := Finset.exists_of_ssubset hsub
    have h3 := hminC1 v hvC
    have hsubv : G.neighborFinset v ∩ insert u C1 ⊆ C1.erase v := fun w hw => by
      have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw).2 with hwu | hwC
      · rw [hwu] at hvw; exact absurd (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr hvw.symm, hvC⟩) hvN
      · exact Finset.mem_erase.mpr ⟨hvw.ne.symm, hwC⟩
    have hc := Finset.card_le_card hsubv
    rw [Finset.card_erase_of_mem hvC, hm3] at hc; omega
  have hCDS3 : CompCDS_k G C1 u 3 :=
    ⟨∅, Finset.empty_subset _, by simp [hm3],
     ⟨⟨u, Finset.mem_insert_self u _⟩, fun a ha b hb => by
       have ha' : a = u := by simpa using ha
       have hb' : b = u := by simpa using hb
       rw [ha', hb']; exact rIn_refl G _ (Finset.mem_insert_self u _)⟩,
     fun v hv => ⟨u, Finset.mem_insert_self u _, Finset.mem_insert_of_mem
       ((G.mem_neighborFinset v u).mpr ((G.mem_neighborFinset u v).mp (Finset.mem_inter.mp (by rw [hNu_all]; exact hv)).1).symm)⟩⟩
  let H := G.induce (C1 : Set V)
  have hHconn : H.Connected := induce_connected_of_isConnectedSet hC1conn
  have hHcard : Fintype.card (C1 : Set V) = 3 := by simp only [Finset.coe_sort_coe, Fintype.card_coe, hm3]
  have hHdeg : ∀ v : (C1 : Set V), 2 ≤ H.degree v := fun v => by
    rw [induce_degree_eq_card_inter C1]
    have h3 := hminC1 v.1 v.2
    have hsub : G.neighborFinset v.1 ∩ insert u C1 ⊆ insert u (G.neighborFinset v.1 ∩ C1) := fun w hw => by
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw).2 with hwu | hwC
      · rw [hwu]; exact Finset.mem_insert_self u _
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwC⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _); omega
  obtain ⟨k, PH, hmaxH⟩ := exists_max_pathVec H
  have hk_le : k ≤ 2 := by
    have := Fintype.card_le_of_injective PH.f PH.inj; simp only [Fintype.card_fin, hHcard] at this; omega
  have hk2 : k = 2 := by
    by_contra hk_ne
    have hnf : k + 1 ≠ Fintype.card (C1 : Set V) := by rw [hHcard]; omega
    obtain ⟨hk2', hsum⟩ := max_path_deg_sum_le H hHconn PH hmaxH hnf
    have := hHdeg (PH.f 0); have := hHdeg (PH.f (Fin.last k)); omega
  let P : PathVec G (C1.card - 1) :=
    { f := fun i => (PH.f ⟨i.1, by omega⟩).1
      inj := fun a b hab => Fin.ext (by have h := congrArg Fin.val (PH.inj (Subtype.ext hab)); dsimp at h; exact h)
      adj := fun i => PH.adj ⟨i.1, by omega⟩ }
  have hPcov : ∀ i, P.f i ∈ C1 := fun i => (PH.f ⟨i.1, by omega⟩).2
  have hPsurj : ∀ v ∈ C1, ∃ i, P.f i = v := fun v hv => by
    have heq : Finset.univ.image PH.f = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_image_of_injective _ PH.inj, Finset.card_univ, Finset.card_univ, Fintype.card_fin, hHcard]; omega)
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_univ (⟨v, hv⟩ : (C1 : Set V)))
    exact ⟨⟨t.1, by omega⟩, by simpa [P] using congrArg Subtype.val ht⟩
  have hu0 : G.Adj u (P.f 0) :=
    (G.mem_neighborFinset u (P.f 0)).mp (Finset.mem_inter.mp (by rw [hNu_all]; exact hPcov 0)).1
  exact ⟨hCDS3, Or.inl ⟨P, hPcov, hPsurj, hu0⟩⟩

private lemma c1_m4_close (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (u : V) (huC : u ∉ C1) (hC1conn : IsConnectedSet G C1)
    (hge2 : 2 ≤ (G.neighborFinset u ∩ C1).card)
    (hminC1 : ∀ v ∈ C1, 3 ≤ (G.neighborFinset v ∩ insert u C1).card)
    (hm4 : C1.card = 4) :
    CompCDS_k G C1 u 3 ∧ (HasHamPathFromNu G C1 u ∨ CompCDS_k G C1 u 4) := by
  haveI : Nonempty (C1 : Set V) := Finset.Nonempty.to_subtype (Finset.card_pos.mp (by omega : 0 < C1.card))
  let H := G.induce (C1 : Set V)
  have hHconn : H.Connected := induce_connected_of_isConnectedSet hC1conn
  have hHcard : Fintype.card (C1 : Set V) = 4 := by simp only [Finset.coe_sort_coe, Fintype.card_coe, hm4]
  have hHdeg : ∀ v : (C1 : Set V), H.degree v = (G.neighborFinset v.1 ∩ C1).card :=
    induce_degree_eq_card_inter C1
  have hHdeg2 : ∀ v : (C1 : Set V), 2 ≤ H.degree v := fun v => by
    rw [hHdeg]
    have h3 := hminC1 v.1 v.2
    have hsub : G.neighborFinset v.1 ∩ insert u C1 ⊆ insert u (G.neighborFinset v.1 ∩ C1) := fun w hw => by
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw).2 with hwu | hwC
      · rw [hwu]; exact Finset.mem_insert_self u _
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwC⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _); omega
  have hHdeg3_of_not_u : ∀ v : (C1 : Set V), ¬ G.Adj u v.1 → 3 ≤ H.degree v := fun v huv => by
    rw [hHdeg]
    have h3 := hminC1 v.1 v.2
    have hsub : G.neighborFinset v.1 ∩ insert u C1 ⊆ G.neighborFinset v.1 ∩ C1 := fun w hw => by
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw).2 with hwu | hwC
      · exact absurd (hwu ▸ ((G.mem_neighborFinset v.1 w).mp (Finset.mem_inter.mp hw).1).symm) huv
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwC⟩
    exact h3.trans (Finset.card_le_card hsub)
  obtain ⟨k, PH, hmaxH⟩ := exists_max_pathVec H
  have hk_le : k ≤ 3 := by
    have := Fintype.card_le_of_injective PH.f PH.inj; simp only [Fintype.card_fin, hHcard] at this; omega
  have hk3 : k = 3 := by
    by_contra hk_ne
    have hnf : k + 1 ≠ Fintype.card (C1 : Set V) := by rw [hHcard]; omega
    obtain ⟨hk2', hsum⟩ := max_path_deg_sum_le H hHconn PH hmaxH hnf
    have := hHdeg2 (PH.f 0); have := hHdeg2 (PH.f (Fin.last k)); omega
  let P3 : PathVec G 3 :=
    { f := fun i => (PH.f ⟨i.1, by omega⟩).1
      inj := fun a b hab => Fin.ext (by have h := congrArg Fin.val (PH.inj (Subtype.ext hab)); dsimp at h; exact h)
      adj := fun i => PH.adj ⟨i.1, by omega⟩ }
  have hP3cov : ∀ i : Fin 4, P3.f i ∈ C1 := fun i => (PH.f ⟨i.1, by omega⟩).2
  have hP3surj : ∀ v ∈ C1, ∃ i : Fin 4, P3.f i = v := fun v hv => by
    have heq : Finset.univ.image PH.f = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_image_of_injective _ PH.inj, Finset.card_univ, Finset.card_univ, Fintype.card_fin, hHcard]; omega)
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_univ (⟨v, hv⟩ : (C1 : Set V)))
    exact ⟨⟨t.1, by omega⟩, by simpa [P3] using congrArg Subtype.val ht⟩
  have hp01 : G.Adj (P3.f 0) (P3.f 1) := P3.adj 0
  have hp12 : G.Adj (P3.f 1) (P3.f 2) := P3.adj 1
  have hp23 : G.Adj (P3.f 2) (P3.f 3) := P3.adj 2
  have hCDS3_of_1 : ∀ x : V, x ∈ C1 → G.Adj u x →
      (∀ v ∈ C1, v = x ∨ G.Adj u v ∨ G.Adj v x) → CompCDS_k G C1 u 3 := fun x hx hua hdom => by
    refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, by simp [hm4],
      isConnectedSet_insert_of_adj G ⟨⟨x, Finset.mem_singleton_self x⟩, fun a ha b hb => by
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact rIn_refl G _ (Finset.mem_singleton_self x)⟩
        (Finset.mem_singleton_self x) hua, fun v hv => ?_⟩
    rcases hdom v hv with hxv | huv | hvx
    · rw [hxv]; exact ⟨x, by simp, Finset.mem_insert_self _ _⟩
    · exact ⟨u, Finset.mem_insert_self u _, Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr huv.symm)⟩
    · exact ⟨x, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x).mpr hvx)⟩
  have hP3_hp : G.Adj u (P3.f 0) → HasHamPathFromNu G C1 u := fun hu0 =>
    ⟨{ f := fun i => P3.f ⟨i.1, by omega⟩
       inj := fun a b hab => Fin.ext (by have h := congrArg Fin.val (P3.inj hab); dsimp at h; exact h)
       adj := fun i => P3.adj ⟨i.1, by omega⟩ },
     fun i => hP3cov ⟨i.1, by omega⟩,
     fun v hv => by obtain ⟨k, hk⟩ := hP3surj v hv; exact ⟨⟨k.1, by omega⟩, hk⟩, hu0⟩
  have hP3_hp_end : G.Adj u (P3.f 3) → HasHamPathFromNu G C1 u := fun hu3 => by
    let P3r := P3.reverse
    have hr0 : P3r.f 0 = P3.f 3 := by simp [P3r, PathVec.reverse, Fin.rev]
    exact ⟨{ f := fun i => P3r.f ⟨i.1, by omega⟩
             inj := fun a b hab => Fin.ext (by have h := congrArg Fin.val (P3r.inj hab); dsimp at h; exact h)
             adj := fun i => P3r.adj ⟨i.1, by omega⟩ },
      fun i => hP3cov _,
      fun v hv => by obtain ⟨k, hk⟩ := hP3surj v hv; exact ⟨⟨3 - k.1, by omega⟩, by
        dsimp [P3r]; convert hk using 1; simp [PathVec.reverse]; congr 1; exact Fin.ext (by simp [Fin.rev]; omega)⟩,
      hr0 ▸ hu3⟩
  have h_cyc_hp : G.Adj (P3.f 0) (P3.f 3) → HasHamPathFromNu G C1 u := fun hcyc => by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u ∩ C1).card)
    have hxC := (Finset.mem_inter.mp hx).2
    have hux := (G.mem_neighborFinset u x).mp (Finset.mem_inter.mp hx).1
    let Ccyc : CycleVec (G.induce (C1 : Set V)) C1.card :=
      { hm := by omega
        f := fun t => ⟨P3.f ⟨t.1, by omega⟩, hP3cov _⟩
        inj := fun a b hab => Fin.ext (by have h := congrArg Fin.val (P3.inj (congrArg Subtype.val hab)); dsimp at h; exact h)
        adj := fun t => by
          have hcases : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 := by omega
          rcases hcases with ht | ht | ht | ht
          · have h1 : (⟨t.1, by omega⟩ : Fin 4) = 0 := Fin.ext ht
            have h2 : (⟨(t.1 + 1) % C1.card, hm4 ▸ Nat.mod_lt _ (by omega)⟩ : Fin 4) = 1 := Fin.ext (by simp [ht, hm4])
            rw [h1, h2]; exact hp01
          · have h1 : (⟨t.1, by omega⟩ : Fin 4) = 1 := Fin.ext ht
            have h2 : (⟨(t.1 + 1) % C1.card, hm4 ▸ Nat.mod_lt _ (by omega)⟩ : Fin 4) = 2 := Fin.ext (by simp [ht, hm4])
            rw [h1, h2]; exact hp12
          · have h1 : (⟨t.1, by omega⟩ : Fin 4) = 2 := Fin.ext ht
            have h2 : (⟨(t.1 + 1) % C1.card, hm4 ▸ Nat.mod_lt _ (by omega)⟩ : Fin 4) = 3 := Fin.ext (by simp [ht, hm4])
            rw [h1, h2]; exact hp23
          · have h1 : (⟨t.1, by omega⟩ : Fin 4) = 3 := Fin.ext ht
            have h2 : (⟨(t.1 + 1) % C1.card, hm4 ▸ Nat.mod_lt _ (by omega)⟩ : Fin 4) = 0 := Fin.ext (by simp [ht, hm4])
            rw [h1, h2]; exact hcyc.symm }
    exact hasHamPathFromNu_of_cycle G (by omega) Ccyc ⟨x, hxC, hux⟩
  have hCDS3 : CompCDS_k G C1 u 3 := by
    by_cases h1 : G.Adj u (P3.f 1)
    · by_cases h3 : G.Adj u (P3.f 3)
      · exact hCDS3_of_1 (P3.f 1) (hP3cov 1) h1 (fun v hv => by
          obtain ⟨k, rfl⟩ := hP3surj v hv
          fin_cases k
          · exact Or.inr (Or.inr hp01)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hp12.symm)
          · exact Or.inr (Or.inl h3))
      · have h3deg := hHdeg3_of_not_u ⟨P3.f 3, hP3cov 3⟩ h3
        rw [hHdeg] at h3deg; dsimp only at h3deg
        have hsub3 : G.neighborFinset (P3.f 3) ∩ C1 ⊆ {P3.f 0, P3.f 1, P3.f 2} := fun w hw => by
          obtain ⟨k, rfl⟩ := hP3surj w (Finset.mem_inter.mp hw).2
          have h3w := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1
          fin_cases k
          · simp
          · simp
          · simp
          · exact absurd h3w (G.loopless.irrefl _)
        have heq3 : G.neighborFinset (P3.f 3) ∩ C1 = {P3.f 0, P3.f 1, P3.f 2} :=
          Finset.eq_of_subset_of_card_le hsub3 (Finset.card_le_three.trans h3deg)
        have h31 : G.Adj (P3.f 3) (P3.f 1) := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (by rw [heq3]; simp)).1
        exact hCDS3_of_1 (P3.f 1) (hP3cov 1) h1 (fun v hv => by
          obtain ⟨k, rfl⟩ := hP3surj v hv
          fin_cases k
          · exact Or.inr (Or.inr hp01)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hp12.symm)
          · exact Or.inr (Or.inr h31))
    · by_cases h2 : G.Adj u (P3.f 2)
      · by_cases h0 : G.Adj u (P3.f 0)
        · exact hCDS3_of_1 (P3.f 2) (hP3cov 2) h2 (fun v hv => by
            obtain ⟨k, rfl⟩ := hP3surj v hv
            fin_cases k
            · exact Or.inr (Or.inl h0)
            · exact Or.inr (Or.inr hp12)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hp23.symm))
        · have h0deg := hHdeg3_of_not_u ⟨P3.f 0, hP3cov 0⟩ h0
          rw [hHdeg] at h0deg; dsimp only at h0deg
          have hsub0 : G.neighborFinset (P3.f 0) ∩ C1 ⊆ {P3.f 1, P3.f 2, P3.f 3} := fun w hw => by
            obtain ⟨k, rfl⟩ := hP3surj w (Finset.mem_inter.mp hw).2
            have h0w := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1
            fin_cases k
            · exact absurd h0w (G.loopless.irrefl _)
            · simp
            · simp
            · simp
          have heq0 : G.neighborFinset (P3.f 0) ∩ C1 = {P3.f 1, P3.f 2, P3.f 3} :=
            Finset.eq_of_subset_of_card_le hsub0 (Finset.card_le_three.trans h0deg)
          have h02 : G.Adj (P3.f 0) (P3.f 2) := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (by rw [heq0]; simp)).1
          exact hCDS3_of_1 (P3.f 2) (hP3cov 2) h2 (fun v hv => by
            obtain ⟨k, rfl⟩ := hP3surj v hv
            fin_cases k
            · exact Or.inr (Or.inr h02)
            · exact Or.inr (Or.inr hp12)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hp23.symm))
      · have h0u : G.Adj u (P3.f 0) := by
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset u ∩ C1).card)
          obtain ⟨ka, hka⟩ := hP3surj a (Finset.mem_inter.mp ha).2
          obtain ⟨kb, hkb⟩ := hP3surj b (Finset.mem_inter.mp hb).2
          have hua := (G.mem_neighborFinset u a).mp (Finset.mem_inter.mp ha).1
          have hub := (G.mem_neighborFinset u b).mp (Finset.mem_inter.mp hb).1
          rw [← hka] at hua; rw [← hkb] at hub
          fin_cases ka <;> fin_cases kb <;>
            first | exact hua | exact hub | exact absurd hua h1 | exact absurd hua h2
                  | exact absurd hub h1 | exact absurd hub h2 | exact absurd (hka.symm.trans hkb) hab
        have h3u : G.Adj u (P3.f 3) := by
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset u ∩ C1).card)
          obtain ⟨ka, hka⟩ := hP3surj a (Finset.mem_inter.mp ha).2
          obtain ⟨kb, hkb⟩ := hP3surj b (Finset.mem_inter.mp hb).2
          have hua := (G.mem_neighborFinset u a).mp (Finset.mem_inter.mp ha).1
          have hub := (G.mem_neighborFinset u b).mp (Finset.mem_inter.mp hb).1
          rw [← hka] at hua; rw [← hkb] at hub
          fin_cases ka <;> fin_cases kb <;>
            first | exact hua | exact hub | exact absurd hua h1 | exact absurd hua h2
                  | exact absurd hub h1 | exact absurd hub h2 | exact absurd (hka.symm.trans hkb) hab
        exact hCDS3_of_1 (P3.f 0) (hP3cov 0) h0u (fun v hv => by
          obtain ⟨k, rfl⟩ := hP3surj v hv
          fin_cases k
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hp01.symm)
          · have h2deg := hHdeg3_of_not_u ⟨P3.f 2, hP3cov 2⟩ h2
            rw [hHdeg] at h2deg; dsimp only at h2deg
            have hsub2 : G.neighborFinset (P3.f 2) ∩ C1 ⊆ {P3.f 0, P3.f 1, P3.f 3} := fun w hw => by
              obtain ⟨k', rfl⟩ := hP3surj w (Finset.mem_inter.mp hw).2
              have h2w := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1
              fin_cases k'
              · simp
              · simp
              · exact absurd h2w (G.loopless.irrefl _)
              · simp
            have heq2 : G.neighborFinset (P3.f 2) ∩ C1 = {P3.f 0, P3.f 1, P3.f 3} :=
              Finset.eq_of_subset_of_card_le hsub2 (Finset.card_le_three.trans h2deg)
            have h20 : G.Adj (P3.f 2) (P3.f 0) := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (by rw [heq2]; simp)).1
            exact Or.inr (Or.inr h20)
          · exact Or.inr (Or.inl h3u))
  have hHP : HasHamPathFromNu G C1 u := by
    by_cases h0u : G.Adj u (P3.f 0)
    · exact hP3_hp h0u
    · by_cases h3u : G.Adj u (P3.f 3)
      · exact hP3_hp_end h3u
      · by_cases h03 : G.Adj (P3.f 0) (P3.f 3)
        · exact h_cyc_hp h03
        · exfalso
          have h0deg := hHdeg3_of_not_u ⟨P3.f 0, hP3cov 0⟩ h0u
          rw [hHdeg] at h0deg; dsimp only at h0deg
          have hsub0 : G.neighborFinset (P3.f 0) ∩ C1 ⊆ {P3.f 1, P3.f 2} := fun w hw => by
            obtain ⟨k, rfl⟩ := hP3surj w (Finset.mem_inter.mp hw).2
            have h0w := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1
            fin_cases k
            · exact absurd h0w (G.loopless.irrefl _)
            · simp
            · simp
            · exact absurd h0w h03
          have hc := (Finset.card_le_card hsub0).trans (Finset.card_insert_le _ _); rw [Finset.card_singleton] at hc; omega
  exact ⟨hCDS3, Or.inl hHP⟩

private lemma c1_m5_close (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (u : V) (huC : u ∉ C1) (hC1conn : IsConnectedSet G C1)
    (hge2 : 2 ≤ (G.neighborFinset u ∩ C1).card)
    (hminC1 : ∀ v ∈ C1, 3 ≤ (G.neighborFinset v ∩ insert u C1).card)
    (hm5 : C1.card = 5) :
    CompCDS_k G C1 u 3 ∧ (HasHamPathFromNu G C1 u ∨ CompCDS_k G C1 u 4) := by
  haveI : Nonempty (C1 : Set V) := Finset.Nonempty.to_subtype (Finset.card_pos.mp (by omega : 0 < C1.card))
  let H := G.induce (C1 : Set V)
  have hHconn : H.Connected := induce_connected_of_isConnectedSet hC1conn
  have hHcard : Fintype.card (C1 : Set V) = 5 := by simp only [Finset.coe_sort_coe, Fintype.card_coe, hm5]
  have hHdeg : ∀ v : (C1 : Set V), H.degree v = (G.neighborFinset v.1 ∩ C1).card :=
    induce_degree_eq_card_inter C1
  have hHdeg2 : ∀ v : (C1 : Set V), 2 ≤ H.degree v := fun v => by
    rw [hHdeg]
    have h3 := hminC1 v.1 v.2
    have hsub : G.neighborFinset v.1 ∩ insert u C1 ⊆ insert u (G.neighborFinset v.1 ∩ C1) := fun w hw => by
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw).2 with hwu | hwC
      · rw [hwu]; exact Finset.mem_insert_self u _
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwC⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _); omega
  have hHdeg3_of_not_u : ∀ v : (C1 : Set V), ¬ G.Adj u v.1 → 3 ≤ H.degree v := fun v huv => by
    rw [hHdeg]
    have h3 := hminC1 v.1 v.2
    have hsub : G.neighborFinset v.1 ∩ insert u C1 ⊆ G.neighborFinset v.1 ∩ C1 := fun w hw => by
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw).2 with hwu | hwC
      · exact absurd (hwu ▸ ((G.mem_neighborFinset v.1 w).mp (Finset.mem_inter.mp hw).1).symm) huv
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwC⟩
    exact h3.trans (Finset.card_le_card hsub)
  obtain ⟨k, PH, hmaxH⟩ := exists_max_pathVec H
  have hk_le : k ≤ 4 := by
    have := Fintype.card_le_of_injective PH.f PH.inj; simp only [Fintype.card_fin, hHcard] at this; omega
  have hk4 : k = 4 := by
    by_contra hk_ne
    have hnf : k + 1 ≠ Fintype.card (C1 : Set V) := by rw [hHcard]; omega
    obtain ⟨hk2', hsum⟩ := max_path_deg_sum_le H hHconn PH hmaxH hnf
    by_cases hk2eq : k = 2
    · have := hHdeg2 (PH.f 0); have := hHdeg2 (PH.f (Fin.last k)); omega
    · have hk3eq : k = 3 := by omega
      obtain ⟨w, hw_not, hw_uniq⟩ := exists_unique_outside PH (by rw [hHcard, hk3eq])
      have h0_1 : ¬ H.Adj (PH.f 0) w := fun h => max_path_not_adj_outside_start PH hmaxH hw_not h
      have h3_1 : ¬ H.Adj (PH.f (Fin.last k)) w := fun h => max_path_not_adj_outside_end PH hmaxH hw_not h
      have hdw2 : 2 ≤ H.degree w := hHdeg2 w
      have hsubw : H.neighborFinset w ⊆ {PH.f ⟨1, by omega⟩, PH.f ⟨2, by omega⟩} := fun y hy => by
        have hwy : H.Adj w y := (H.mem_neighborFinset w y).mp hy
        have hy_in : y ∈ Set.range PH.f := by by_contra hnot; exact hwy.ne.symm (hw_uniq y hnot)
        obtain ⟨t, rfl⟩ := hy_in
        have ht0 : t.1 ≠ 0 := fun h0 => h0_1 ((Fin.ext h0 : t = 0) ▸ hwy.symm)
        have ht3 : t.1 ≠ 3 := fun h3 => h3_1 ((Fin.ext (by simp [Fin.last]; omega) : t = Fin.last k) ▸ hwy.symm)
        have htor : t.1 = 1 ∨ t.1 = 2 := by omega
        rcases htor with h1 | h2
        · rw [show t = ⟨1, by omega⟩ from Fin.ext h1]; simp
        · rw [show t = ⟨2, by omega⟩ from Fin.ext h2]; simp
      have hne12 : PH.f ⟨1, by omega⟩ ≠ PH.f ⟨2, by omega⟩ := fun h => by
        have := congrArg Fin.val (PH.inj h); dsimp at this; omega
      have heqw : H.neighborFinset w = {PH.f ⟨1, by omega⟩, PH.f ⟨2, by omega⟩} :=
        Finset.eq_of_subset_of_card_le hsubw (by rw [← H.card_neighborFinset_eq_degree] at hdw2; rw [Finset.card_pair hne12]; exact hdw2)
      have hw1 : H.Adj (PH.f ⟨1, by omega⟩) w := ((H.mem_neighborFinset w _).mp (heqw ▸ by simp)).symm
      have hw2 : H.Adj w (PH.f ⟨2, by omega⟩) := (H.mem_neighborFinset w _).mp (heqw ▸ by simp)
      let g : Fin 5 → (C1 : Set V) := ![PH.f 0, PH.f ⟨1, by omega⟩, w, PH.f ⟨2, by omega⟩, PH.f ⟨3, by omega⟩]
      have hginj : Function.Injective g := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> dsimp [g] at hab <;>
          first | rfl | (exfalso; exact hw_not ⟨_, hab⟩) | (exfalso; exact hw_not ⟨_, hab.symm⟩) | (have h := congrArg Fin.val (PH.inj hab); dsimp at h; omega)
      have hgadj : ∀ t : Fin 4, H.Adj (g t.castSucc) (g t.succ) := fun t => by
        fin_cases t
        · exact PH.adj ⟨0, by omega⟩
        · exact hw1
        · exact hw2
        · exact PH.adj ⟨2, by omega⟩
      have := hmaxH 4 ⟨g, hginj, hgadj⟩; omega
  let P4 : PathVec G 4 :=
    { f := fun i => (PH.f ⟨i.1, by omega⟩).1
      inj := fun a b hab => Fin.ext (by have h := congrArg Fin.val (PH.inj (Subtype.ext hab)); dsimp at h; exact h)
      adj := fun i => PH.adj ⟨i.1, by omega⟩ }
  have hP4cov : ∀ i : Fin 5, P4.f i ∈ C1 := fun i => (PH.f ⟨i.1, by omega⟩).2
  have hP4surj : ∀ v ∈ C1, ∃ i : Fin 5, P4.f i = v := fun v hv => by
    have heq : Finset.univ.image PH.f = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_image_of_injective _ PH.inj, Finset.card_univ, Finset.card_univ, Fintype.card_fin, hHcard]; omega)
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_univ (⟨v, hv⟩ : (C1 : Set V)))
    exact ⟨⟨t.1, by omega⟩, by simpa [P4] using congrArg Subtype.val ht⟩
  have hp01 : G.Adj (P4.f 0) (P4.f 1) := P4.adj 0
  have hp12 : G.Adj (P4.f 1) (P4.f 2) := P4.adj 1
  have hp23 : G.Adj (P4.f 2) (P4.f 3) := P4.adj 2
  have hp34 : G.Adj (P4.f 3) (P4.f 4) := P4.adj 3
  have hP4_hp : G.Adj u (P4.f 0) → HasHamPathFromNu G C1 u := fun hu0 =>
    ⟨{ f := fun i => P4.f ⟨i.1, by omega⟩
       inj := fun a b hab => Fin.ext (by have h := congrArg Fin.val (P4.inj hab); dsimp at h; exact h)
       adj := fun i => P4.adj ⟨i.1, by omega⟩ },
     fun i => hP4cov ⟨i.1, by omega⟩,
     fun v hv => by obtain ⟨k, hk⟩ := hP4surj v hv; exact ⟨⟨k.1, by omega⟩, hk⟩, hu0⟩
  have hP4_hp_end : G.Adj u (P4.f 4) → HasHamPathFromNu G C1 u := fun hu4 => by
    let P4r := P4.reverse
    have hr0 : P4r.f 0 = P4.f 4 := by simp [P4r, PathVec.reverse, Fin.rev]
    exact ⟨{ f := fun i => P4r.f ⟨i.1, by omega⟩
             inj := fun a b hab => Fin.ext (by have h := congrArg Fin.val (P4r.inj hab); dsimp at h; exact h)
             adj := fun i => P4r.adj ⟨i.1, by omega⟩ },
      fun i => hP4cov _,
      fun v hv => by obtain ⟨k, hk⟩ := hP4surj v hv; exact ⟨⟨4 - k.1, by omega⟩, by
        dsimp [P4r]; convert hk using 1; simp [PathVec.reverse]; congr 1; exact Fin.ext (by simp [Fin.rev]; omega)⟩,
      hr0 ▸ hu4⟩
  have h_cyc_hp : G.Adj (P4.f 0) (P4.f 4) → HasHamPathFromNu G C1 u := fun hcyc => by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u ∩ C1).card)
    have hxC := (Finset.mem_inter.mp hx).2
    have hux := (G.mem_neighborFinset u x).mp (Finset.mem_inter.mp hx).1
    let Ccyc : CycleVec (G.induce (C1 : Set V)) C1.card :=
      { hm := by omega
        f := fun t => ⟨P4.f ⟨t.1, by omega⟩, hP4cov _⟩
        inj := fun a b hab => Fin.ext (by have h := congrArg Fin.val (P4.inj (congrArg Subtype.val hab)); dsimp at h; exact h)
        adj := fun t => by
          have hcases : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 := by omega
          rcases hcases with ht | ht | ht | ht | ht
          · have h1 : (⟨t.1, by omega⟩ : Fin 5) = 0 := Fin.ext ht
            have h2 : (⟨(t.1 + 1) % C1.card, hm5 ▸ Nat.mod_lt _ (by omega)⟩ : Fin 5) = 1 := Fin.ext (by simp [ht, hm5])
            rw [h1, h2]; exact hp01
          · have h1 : (⟨t.1, by omega⟩ : Fin 5) = 1 := Fin.ext ht
            have h2 : (⟨(t.1 + 1) % C1.card, hm5 ▸ Nat.mod_lt _ (by omega)⟩ : Fin 5) = 2 := Fin.ext (by simp [ht, hm5])
            rw [h1, h2]; exact hp12
          · have h1 : (⟨t.1, by omega⟩ : Fin 5) = 2 := Fin.ext ht
            have h2 : (⟨(t.1 + 1) % C1.card, hm5 ▸ Nat.mod_lt _ (by omega)⟩ : Fin 5) = 3 := Fin.ext (by simp [ht, hm5])
            rw [h1, h2]; exact hp23
          · have h1 : (⟨t.1, by omega⟩ : Fin 5) = 3 := Fin.ext ht
            have h2 : (⟨(t.1 + 1) % C1.card, hm5 ▸ Nat.mod_lt _ (by omega)⟩ : Fin 5) = 4 := Fin.ext (by simp [ht, hm5])
            rw [h1, h2]; exact hp34
          · have h1 : (⟨t.1, by omega⟩ : Fin 5) = 4 := Fin.ext ht
            have h2 : (⟨(t.1 + 1) % C1.card, hm5 ▸ Nat.mod_lt _ (by omega)⟩ : Fin 5) = 0 := Fin.ext (by simp [ht, hm5])
            rw [h1, h2]; exact hcyc.symm }
    exact hasHamPathFromNu_of_cycle G (by omega) Ccyc ⟨x, hxC, hux⟩
  have hHP : HasHamPathFromNu G C1 u := by
    by_cases h0u : G.Adj u (P4.f 0)
    · exact hP4_hp h0u
    · by_cases h4u : G.Adj u (P4.f 4)
      · exact hP4_hp_end h4u
      · by_cases h04 : G.Adj (P4.f 0) (P4.f 4)
        · exact h_cyc_hp h04
        · have h0deg := hHdeg3_of_not_u ⟨P4.f 0, hP4cov 0⟩ h0u
          have h4deg := hHdeg3_of_not_u ⟨P4.f 4, hP4cov 4⟩ h4u
          rw [hHdeg] at h0deg h4deg; dsimp only at h0deg h4deg
          have h0sub : G.neighborFinset (P4.f 0) ∩ C1 ⊆ {P4.f 1, P4.f 2, P4.f 3} := fun w hw => by
            obtain ⟨k, rfl⟩ := hP4surj w (Finset.mem_inter.mp hw).2
            have h0w := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1
            fin_cases k
            · exact absurd h0w (G.loopless.irrefl _)
            · simp
            · simp
            · simp
            · exact absurd h0w h04
          have h0eq : G.neighborFinset (P4.f 0) ∩ C1 = {P4.f 1, P4.f 2, P4.f 3} :=
            Finset.eq_of_subset_of_card_le h0sub (Finset.card_le_three.trans h0deg)
          have h4sub : G.neighborFinset (P4.f 4) ∩ C1 ⊆ {P4.f 1, P4.f 2, P4.f 3} := fun w hw => by
            obtain ⟨k, rfl⟩ := hP4surj w (Finset.mem_inter.mp hw).2
            have h4w := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1
            fin_cases k
            · exact absurd h4w (fun h => h04 h.symm)
            · simp
            · simp
            · simp
            · exact absurd h4w (G.loopless.irrefl _)
          have h4eq : G.neighborFinset (P4.f 4) ∩ C1 = {P4.f 1, P4.f 2, P4.f 3} :=
            Finset.eq_of_subset_of_card_le h4sub (Finset.card_le_three.trans h4deg)
          have h02 : G.Adj (P4.f 0) (P4.f 2) := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (by rw [h0eq]; simp)).1
          have h42 : G.Adj (P4.f 4) (P4.f 2) := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (by rw [h4eq]; simp)).1
          have h13_u : G.Adj u (P4.f 1) ∨ G.Adj u (P4.f 3) := by
            obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset u ∩ C1).card)
            obtain ⟨ka, hka⟩ := hP4surj a (Finset.mem_inter.mp ha).2
            obtain ⟨kb, hkb⟩ := hP4surj b (Finset.mem_inter.mp hb).2
            have hua := (G.mem_neighborFinset u a).mp (Finset.mem_inter.mp ha).1
            have hub := (G.mem_neighborFinset u b).mp (Finset.mem_inter.mp hb).1
            rw [← hka] at hua; rw [← hkb] at hub
            fin_cases ka <;> fin_cases kb <;>
              first
              | exact absurd hua h0u | exact absurd hua h4u
              | exact absurd hub h0u | exact absurd hub h4u
              | exact Or.inl hua | exact Or.inl hub
              | exact Or.inr hua | exact Or.inr hub
              | exact absurd (hka.symm.trans hkb) hab
          let build : ∀ (s : Fin 5 → Fin 5), Function.Injective s →
              (∀ t : Fin 4, G.Adj (P4.f (s t.castSucc)) (P4.f (s t.succ))) →
              G.Adj u (P4.f (s 0)) → HasHamPathFromNu G C1 u := fun s hs_inj hs_adj hsu => by
            let Q : PathVec G (C1.card - 1) :=
              { f := fun i => P4.f (s ⟨i.1, by omega⟩)
                inj := fun a b hab => Fin.ext (by have h := congrArg Fin.val (hs_inj (P4.inj hab)); dsimp at h; exact h)
                adj := fun i => hs_adj ⟨i.1, by omega⟩ }
            exact ⟨Q, fun i => hP4cov _, fun v hv => by
              obtain ⟨k, hk⟩ := hP4surj v hv
              obtain ⟨t, rfl⟩ := Finite.injective_iff_surjective.mp hs_inj k
              exact ⟨⟨t.1, by omega⟩, hk⟩, hsu⟩
          rcases h13_u with h1u | h3u
          · exact build ![1, 0, 2, 3, 4] (by decide) (fun t => by
              fin_cases t <;> first | exact hp01.symm | exact h02 | exact hp23 | exact hp34) h1u
          · exact build ![3, 4, 2, 1, 0] (by decide) (fun t => by
              fin_cases t <;> first | exact hp34 | exact h42 | exact hp12.symm | exact hp01.symm) h3u
  have hCDS3 : CompCDS_k G C1 u 3 := by
    obtain ⟨Q_raw, hQrcov, hQrsurj, huQr0⟩ := hHP
    let Q : PathVec G 4 :=
      { f := fun i => Q_raw.f ⟨i.1, by omega⟩
        inj := fun a b hab => Fin.ext (by have h := congrArg Fin.val (Q_raw.inj hab); dsimp at h; exact h)
        adj := fun i => Q_raw.adj ⟨i.1, by omega⟩ }
    have hQcov : ∀ i : Fin 5, Q.f i ∈ C1 := fun i => hQrcov ⟨i.1, by omega⟩
    have hQsurj : ∀ v ∈ C1, ∃ i : Fin 5, Q.f i = v := fun v hv => by
      obtain ⟨k, hk⟩ := hQrsurj v hv; exact ⟨⟨k.1, by omega⟩, hk⟩
    have huQ0 : G.Adj u (Q.f 0) := huQr0
    have hq01 : G.Adj (Q.f 0) (Q.f 1) := Q.adj 0
    have hq12 : G.Adj (Q.f 1) (Q.f 2) := Q.adj 1
    have hq23 : G.Adj (Q.f 2) (Q.f 3) := Q.adj 2
    have hq34 : G.Adj (Q.f 3) (Q.f 4) := Q.adj 3
    have cds_pair : ∀ (a b : V), a ∈ C1 → b ∈ C1 → G.Adj u a → G.Adj a b →
        (∀ v ∈ C1, v = a ∨ v = b ∨ G.Adj u v ∨ G.Adj v a ∨ G.Adj v b) → CompCDS_k G C1 u 3 := by
      intro a b haC hbC hua hab hdom
      refine ⟨{a, b}, fun w hw => by
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact haC
          · exact (Finset.mem_singleton.mp hw') ▸ hbC,
        by have := Finset.card_insert_le a {b}; rw [Finset.card_singleton] at this; omega,
        isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G hab) (Finset.mem_insert_self a _) hua,
        fun v hv => ?_⟩
      rcases hdom v hv with hva | hvb | huv | hvat | hvbt
      · rw [hva]; exact ⟨a, by simp, Finset.mem_insert_self _ _⟩
      · rw [hvb]; exact ⟨b, by simp, Finset.mem_insert_self _ _⟩
      · exact ⟨u, Finset.mem_insert_self u _, Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr huv.symm)⟩
      · exact ⟨a, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v a).mpr hvat)⟩
      · exact ⟨b, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v b).mpr hvbt)⟩
    have cds_u2 : ∀ (a b : V), a ∈ C1 → b ∈ C1 → G.Adj u a → G.Adj u b →
        (∀ v ∈ C1, v = a ∨ v = b ∨ G.Adj u v ∨ G.Adj v a ∨ G.Adj v b) → CompCDS_k G C1 u 3 := by
      intro a b haC hbC hua hub hdom
      have hconn_ua : IsConnectedSet G (insert u {a}) :=
        isConnectedSet_insert_of_adj G ⟨⟨a, Finset.mem_singleton_self a⟩, fun x hx y hy => by
          rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]; exact rIn_refl G _ (Finset.mem_singleton_self a)⟩
          (Finset.mem_singleton_self a) hua
      have hconn_uab : IsConnectedSet G (insert b (insert u {a})) :=
        isConnectedSet_insert_of_adj G hconn_ua (Finset.mem_insert_self u _) hub.symm
      have heq_set : insert b (insert u {a}) = insert u ({a, b} : Finset V) := by
        ext w; simp [or_comm, or_left_comm]
      refine ⟨{a, b}, fun w hw => by
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact haC
          · exact (Finset.mem_singleton.mp hw') ▸ hbC,
        by have := Finset.card_insert_le a {b}; rw [Finset.card_singleton] at this; omega,
        heq_set ▸ hconn_uab, fun v hv => ?_⟩
      rcases hdom v hv with hva | hvb | huv | hvat | hvbt
      · rw [hva]; exact ⟨a, by simp, Finset.mem_insert_self _ _⟩
      · rw [hvb]; exact ⟨b, by simp, Finset.mem_insert_self _ _⟩
      · exact ⟨u, Finset.mem_insert_self u _, Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr huv.symm)⟩
      · exact ⟨a, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v a).mpr hvat)⟩
      · exact ⟨b, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v b).mpr hvbt)⟩
    by_cases h3u : G.Adj u (Q.f 3)
    · exact cds_u2 (Q.f 0) (Q.f 3) (hQcov 0) (hQcov 3) huQ0 h3u (fun v hv => by
        obtain ⟨k, rfl⟩ := hQsurj v hv
        fin_cases k
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl hq01.symm)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hq23)))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr hq34.symm))))
    · by_cases h4u : G.Adj u (Q.f 4)
      · by_cases h2q : G.Adj (Q.f 2) (Q.f 0) ∨ G.Adj (Q.f 2) (Q.f 4)
        · exact cds_u2 (Q.f 0) (Q.f 4) (hQcov 0) (hQcov 4) huQ0 h4u (fun v hv => by
            obtain ⟨k, rfl⟩ := hQsurj v hv
            fin_cases k
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inl hq01.symm)))
            · rcases h2q with h20 | h24
              · exact Or.inr (Or.inr (Or.inr (Or.inl h20)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr h24)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr hq34)))
            · exact Or.inr (Or.inl rfl))
        · push Not at h2q
          by_cases h2u : G.Adj u (Q.f 2)
          · exact cds_u2 (Q.f 2) (Q.f 4) (hQcov 2) (hQcov 4) h2u h4u (fun v hv => by
              obtain ⟨k, rfl⟩ := hQsurj v hv
              fin_cases k
              · exact Or.inr (Or.inr (Or.inl huQ0))
              · exact Or.inr (Or.inr (Or.inr (Or.inl hq12)))
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inr (Or.inl hq23.symm)))
              · exact Or.inr (Or.inl rfl))
          · exfalso
            have h2deg := hHdeg3_of_not_u ⟨Q.f 2, hQcov 2⟩ h2u
            rw [hHdeg] at h2deg; dsimp only at h2deg
            have h2sub : G.neighborFinset (Q.f 2) ∩ C1 ⊆ {Q.f 1, Q.f 3} := fun w hw => by
              obtain ⟨k, rfl⟩ := hQsurj w (Finset.mem_inter.mp hw).2
              have h2w := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1
              fin_cases k
              · exact absurd h2w h2q.1
              · simp
              · exact absurd h2w (G.loopless.irrefl _)
              · simp
              · exact absurd h2w h2q.2
            have hc := (Finset.card_le_card h2sub).trans Finset.card_le_two; omega
      · by_cases h2u : G.Adj u (Q.f 2)
        · by_cases h4q : G.Adj (Q.f 4) (Q.f 0) ∨ G.Adj (Q.f 4) (Q.f 2)
          · exact cds_u2 (Q.f 0) (Q.f 2) (hQcov 0) (hQcov 2) huQ0 h2u (fun v hv => by
              obtain ⟨k, rfl⟩ := hQsurj v hv
              fin_cases k
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inr (Or.inl hq01.symm)))
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inr (Or.inr hq23.symm)))
              · rcases h4q with h40 | h42
                · exact Or.inr (Or.inr (Or.inr (Or.inl h40)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr h42))))
          · exfalso
            push Not at h4q
            have h4deg := hHdeg3_of_not_u ⟨Q.f 4, hQcov 4⟩ h4u
            rw [hHdeg] at h4deg; dsimp only at h4deg
            have h4sub : G.neighborFinset (Q.f 4) ∩ C1 ⊆ {Q.f 1, Q.f 3} := fun w hw => by
              obtain ⟨k, rfl⟩ := hQsurj w (Finset.mem_inter.mp hw).2
              have h4w := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1
              fin_cases k
              · exact absurd h4w h4q.1
              · simp
              · exact absurd h4w h4q.2
              · simp
              · exact absurd h4w (G.loopless.irrefl _)
            have hc := (Finset.card_le_card h4sub).trans Finset.card_le_two; omega
        · have h1u : G.Adj u (Q.f 1) := by
            obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset u ∩ C1).card)
            obtain ⟨ka, hka⟩ := hQsurj a (Finset.mem_inter.mp ha).2
            obtain ⟨kb, hkb⟩ := hQsurj b (Finset.mem_inter.mp hb).2
            have hua := (G.mem_neighborFinset u a).mp (Finset.mem_inter.mp ha).1
            have hub := (G.mem_neighborFinset u b).mp (Finset.mem_inter.mp hb).1
            rw [← hka] at hua; rw [← hkb] at hub
            fin_cases ka <;> fin_cases kb <;>
              first
              | exact hua
              | exact hub
              | exact absurd hua h2u
              | exact absurd hua h3u
              | exact absurd hua h4u
              | exact absurd hub h2u
              | exact absurd hub h3u
              | exact absurd hub h4u
              | exact absurd (hka.symm.trans hkb) hab
          have h4deg := hHdeg3_of_not_u ⟨Q.f 4, hQcov 4⟩ h4u
          rw [hHdeg] at h4deg; dsimp only at h4deg
          have h4_12 : G.Adj (Q.f 4) (Q.f 1) ∨ G.Adj (Q.f 4) (Q.f 2) := by
            by_contra hnot
            push Not at hnot
            have h4sub : G.neighborFinset (Q.f 4) ∩ C1 ⊆ {Q.f 0, Q.f 3} := fun w hw => by
              obtain ⟨k, rfl⟩ := hQsurj w (Finset.mem_inter.mp hw).2
              have h4w := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1
              fin_cases k
              · simp
              · exact absurd h4w hnot.1
              · exact absurd h4w hnot.2
              · simp
              · exact absurd h4w (G.loopless.irrefl _)
            have hc := (Finset.card_le_card h4sub).trans Finset.card_le_two; omega
          exact cds_pair (Q.f 1) (Q.f 2) (hQcov 1) (hQcov 2) h1u hq12 (fun v hv => by
            obtain ⟨k, rfl⟩ := hQsurj v hv
            fin_cases k
            · exact Or.inr (Or.inr (Or.inr (Or.inl hq01)))
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr (Or.inr hq23.symm)))
            · rcases h4_12 with h41 | h42
              · exact Or.inr (Or.inr (Or.inr (Or.inl h41)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr h42))))
  exact ⟨hCDS3, Or.inl hHP⟩

private lemma c1_m6_d2_close (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (u : V) (huC : u ∉ C1) (hC1conn : IsConnectedSet G C1)
    (hd2 : (G.neighborFinset u ∩ C1).card = 2)
    (hminC1 : ∀ v ∈ C1, 3 ≤ (G.neighborFinset v ∩ insert u C1).card)
    (hm6 : C1.card = 6) :
    HasHamPathFromNu G C1 u ∨ CompCDS_k G C1 u 4 := by
  haveI : Nonempty (C1 : Set V) := Finset.Nonempty.to_subtype (Finset.card_pos.mp (by omega : 0 < C1.card))
  let H := G.induce (C1 : Set V)
  have hHconn : H.Connected := induce_connected_of_isConnectedSet hC1conn
  have hHcard : Fintype.card (C1 : Set V) = 6 := by simp only [Finset.coe_sort_coe, Fintype.card_coe, hm6]
  have hHdeg : ∀ v : (C1 : Set V), H.degree v = (G.neighborFinset v.1 ∩ C1).card :=
    induce_degree_eq_card_inter C1
  have hHdeg2 : ∀ v : (C1 : Set V), 2 ≤ H.degree v := fun v => by
    rw [hHdeg]
    have h3 := hminC1 v.1 v.2
    have hsub : G.neighborFinset v.1 ∩ insert u C1 ⊆ insert u (G.neighborFinset v.1 ∩ C1) := fun w hw => by
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw).2 with hwu | hwC
      · rw [hwu]; exact Finset.mem_insert_self u _
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwC⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _); omega
  have hHdeg3_of_not_u : ∀ v : (C1 : Set V), ¬ G.Adj u v.1 → 3 ≤ H.degree v := fun v huv => by
    rw [hHdeg]
    have h3 := hminC1 v.1 v.2
    have hsub : G.neighborFinset v.1 ∩ insert u C1 ⊆ G.neighborFinset v.1 ∩ C1 := fun w hw => by
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw).2 with hwu | hwC
      · exact absurd (hwu ▸ ((G.mem_neighborFinset v.1 w).mp (Finset.mem_inter.mp hw).1).symm) huv
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwC⟩
    exact h3.trans (Finset.card_le_card hsub)
  obtain ⟨k, PH, hmaxH⟩ := exists_max_pathVec H
  have hk_le : k ≤ 5 := by
    have := Fintype.card_le_of_injective PH.f PH.inj; simp only [Fintype.card_fin, hHcard] at this; omega
  have hk5 : k = 5 := by
    by_contra hk_ne
    have hnf : k + 1 ≠ Fintype.card (C1 : Set V) := by rw [hHcard]; omega
    obtain ⟨hk2', hsum⟩ := max_path_deg_sum_le H hHconn PH hmaxH hnf
    by_cases hk4 : k = 4
    · obtain ⟨w, hw_not, hw_uniq⟩ := exists_unique_outside PH (by rw [hHcard, hk4])
      have h0_1 : ¬ H.Adj (PH.f 0) w := fun h => max_path_not_adj_outside_start PH hmaxH hw_not h
      have h4_1 : ¬ H.Adj (PH.f (Fin.last k)) w := fun h => max_path_not_adj_outside_end PH hmaxH hw_not h
      have h0_deg2 : H.degree (PH.f 0) = 2 := by have := hHdeg2 (PH.f 0); have := hHdeg2 (PH.f (Fin.last k)); omega
      have h4_deg2 : H.degree (PH.f (Fin.last k)) = 2 := by have := hHdeg2 (PH.f (Fin.last k)); omega
      have h0u : G.Adj u (PH.f 0).1 := by
        by_contra hnot; have := hHdeg3_of_not_u (PH.f 0) hnot; omega
      have h4u : G.Adj u (PH.f (Fin.last k)).1 := by
        by_contra hnot; have := hHdeg3_of_not_u (PH.f (Fin.last k)) hnot; omega
      have h0_ne_4 : (PH.f 0).1 ≠ (PH.f (Fin.last k)).1 := fun h => by
        have := congrArg Fin.val (PH.inj (Subtype.ext h)); simp [Fin.last] at this; omega
      have hNu_eq : G.neighborFinset u ∩ C1 = {(PH.f 0).1, (PH.f (Fin.last k)).1} :=
        Eq.symm <| Finset.eq_of_subset_of_card_le
          (fun x hx => by
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u _).mpr h0u, (PH.f 0).2⟩
            · rw [Finset.mem_singleton.mp hx']
              exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u _).mpr h4u, (PH.f (Fin.last k)).2⟩)
          (by rw [Finset.card_pair h0_ne_4, hd2])
      have hwu : ¬ G.Adj u w.1 := fun h => by
        have hmem : w.1 ∈ G.neighborFinset u ∩ C1 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u _).mpr h, w.2⟩
        rw [hNu_eq] at hmem
        rcases Finset.mem_insert.mp hmem with hw0 | hw4
        · exact hw_not ⟨0, Subtype.ext hw0.symm⟩
        · exact hw_not ⟨Fin.last k, Subtype.ext (Finset.mem_singleton.mp hw4).symm⟩
      have hdw3 : 3 ≤ H.degree w := hHdeg3_of_not_u w hwu
      have hsubw : H.neighborFinset w ⊆ {PH.f ⟨1, by omega⟩, PH.f ⟨2, by omega⟩, PH.f ⟨3, by omega⟩} := fun y hy => by
        have hwy : H.Adj w y := (H.mem_neighborFinset w y).mp hy
        have hy_in : y ∈ Set.range PH.f := by by_contra hnot; exact hwy.ne.symm (hw_uniq y hnot)
        obtain ⟨t, rfl⟩ := hy_in
        have ht0 : t.1 ≠ 0 := fun h0 => h0_1 ((Fin.ext h0 : t = 0) ▸ hwy.symm)
        have ht4 : t.1 ≠ 4 := fun h4 => h4_1 ((Fin.ext (by simp [Fin.last]; omega) : t = Fin.last k) ▸ hwy.symm)
        have htor : t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 := by omega
        rcases htor with h1 | h2 | h3
        · rw [show t = ⟨1, by omega⟩ from Fin.ext h1]; simp
        · rw [show t = ⟨2, by omega⟩ from Fin.ext h2]; simp
        · rw [show t = ⟨3, by omega⟩ from Fin.ext h3]; simp
      have heqw : H.neighborFinset w = {PH.f ⟨1, by omega⟩, PH.f ⟨2, by omega⟩, PH.f ⟨3, by omega⟩} :=
        Finset.eq_of_subset_of_card_le hsubw (by
          rw [← H.card_neighborFinset_eq_degree] at hdw3
          have := Finset.card_insert_le (PH.f ⟨1, by omega⟩) {PH.f ⟨2, by omega⟩, PH.f ⟨3, by omega⟩}
          have := Finset.card_insert_le (PH.f ⟨2, by omega⟩) {PH.f ⟨3, by omega⟩}
          rw [Finset.card_singleton] at *; omega)
      have hw1 : H.Adj (PH.f ⟨1, by omega⟩) w := ((H.mem_neighborFinset w _).mp (heqw ▸ by simp)).symm
      have hw2 : H.Adj w (PH.f ⟨2, by omega⟩) := (H.mem_neighborFinset w _).mp (heqw ▸ by simp)
      let g : Fin 6 → (C1 : Set V) := ![PH.f 0, PH.f ⟨1, by omega⟩, w, PH.f ⟨2, by omega⟩, PH.f ⟨3, by omega⟩, PH.f ⟨4, by omega⟩]
      have hginj : Function.Injective g := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> dsimp [g] at hab <;>
          first | rfl | (exfalso; exact hw_not ⟨_, hab⟩) | (exfalso; exact hw_not ⟨_, hab.symm⟩) | (have h := congrArg Fin.val (PH.inj hab); dsimp at h; omega)
      have hgadj : ∀ t : Fin 5, H.Adj (g t.castSucc) (g t.succ) := fun t => by
        fin_cases t
        · exact PH.adj ⟨0, by omega⟩
        · exact hw1
        · exact hw2
        · exact PH.adj ⟨2, by omega⟩
        · exact PH.adj ⟨3, by omega⟩
      have := hmaxH 5 ⟨g, hginj, hgadj⟩; omega
    · have := hHdeg2 (PH.f 0); have := hHdeg2 (PH.f (Fin.last k)); omega
  let P5 : PathVec G 5 :=
    { f := fun i => (PH.f ⟨i.1, by omega⟩).1
      inj := fun a b hab => Fin.ext (by have h := congrArg Fin.val (PH.inj (Subtype.ext hab)); dsimp at h; exact h)
      adj := fun i => PH.adj ⟨i.1, by omega⟩ }
  have hP5cov : ∀ i : Fin 6, P5.f i ∈ C1 := fun i => (PH.f ⟨i.1, by omega⟩).2
  have hP5surj : ∀ v ∈ C1, ∃ i : Fin 6, P5.f i = v := fun v hv => by
    have heq : Finset.univ.image PH.f = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_image_of_injective _ PH.inj, Finset.card_univ, Finset.card_univ, Fintype.card_fin, hHcard]; omega)
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_univ (⟨v, hv⟩ : (C1 : Set V)))
    exact ⟨⟨t.1, by omega⟩, by simpa [P5] using congrArg Subtype.val ht⟩
  have close6 : ∀ (Q : PathVec G 5), (∀ i, Q.f i ∈ C1) → (∀ v ∈ C1, ∃ i, Q.f i = v) →
      (HasHamPathFromNu G C1 u ∨ CompCDS_k G C1 u 4) := fun Q hQcov hQsurj => by
    have hq01 : G.Adj (Q.f 0) (Q.f 1) := Q.adj 0
    have hq12 : G.Adj (Q.f 1) (Q.f 2) := Q.adj 1
    have hq23 : G.Adj (Q.f 2) (Q.f 3) := Q.adj 2
    have hq34 : G.Adj (Q.f 3) (Q.f 4) := Q.adj 3
    have hq45 : G.Adj (Q.f 4) (Q.f 5) := Q.adj 4
    have q_hp : G.Adj u (Q.f 0) → HasHamPathFromNu G C1 u := fun hu0 =>
      ⟨{ f := fun i => Q.f ⟨i.1, by omega⟩
         inj := fun a b hab => Fin.ext (by have h := congrArg Fin.val (Q.inj hab); dsimp at h; exact h)
         adj := fun i => Q.adj ⟨i.1, by omega⟩ },
       fun i => hQcov ⟨i.1, by omega⟩,
       fun v hv => by obtain ⟨k, hk⟩ := hQsurj v hv; exact ⟨⟨k.1, by omega⟩, hk⟩, hu0⟩
    by_cases h0u : G.Adj u (Q.f 0)
    · exact Or.inl (q_hp h0u)
    · by_cases h5u : G.Adj u (Q.f 5)
      · let Qr := Q.reverse
        have hr0 : Qr.f 0 = Q.f 5 := by simp [Qr, PathVec.reverse, Fin.rev]
        exact Or.inl ⟨{ f := fun i => Qr.f ⟨i.1, by omega⟩
                        inj := fun a b hab => Fin.ext (by have h := congrArg Fin.val (Qr.inj hab); dsimp at h; exact h)
                        adj := fun i => Qr.adj ⟨i.1, by omega⟩ },
          fun i => hQcov _,
          fun v hv => by obtain ⟨k, hk⟩ := hQsurj v hv; exact ⟨⟨5 - k.1, by omega⟩, by
            dsimp [Qr]; convert hk using 1; simp [PathVec.reverse]; congr 1; exact Fin.ext (by simp [Fin.rev]; omega)⟩,
          hr0 ▸ h5u⟩
      · by_cases h05 : G.Adj (Q.f 0) (Q.f 5)
        · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u ∩ C1).card)
          let Ccyc : CycleVec (G.induce (C1 : Set V)) C1.card :=
            { hm := by omega
              f := fun t => ⟨Q.f ⟨t.1, by omega⟩, hQcov _⟩
              inj := fun a b hab => Fin.ext (by have h := congrArg Fin.val (Q.inj (congrArg Subtype.val hab)); dsimp at h; exact h)
              adj := fun t => by
                have hcases : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 := by omega
                rcases hcases with ht | ht | ht | ht | ht | ht
                · have h1 : (⟨t.1, by omega⟩ : Fin 6) = 0 := Fin.ext ht
                  have h2 : (⟨(t.1 + 1) % C1.card, hm6 ▸ Nat.mod_lt _ (by omega)⟩ : Fin 6) = 1 := Fin.ext (by simp [ht, hm6])
                  rw [h1, h2]; exact hq01
                · have h1 : (⟨t.1, by omega⟩ : Fin 6) = 1 := Fin.ext ht
                  have h2 : (⟨(t.1 + 1) % C1.card, hm6 ▸ Nat.mod_lt _ (by omega)⟩ : Fin 6) = 2 := Fin.ext (by simp [ht, hm6])
                  rw [h1, h2]; exact hq12
                · have h1 : (⟨t.1, by omega⟩ : Fin 6) = 2 := Fin.ext ht
                  have h2 : (⟨(t.1 + 1) % C1.card, hm6 ▸ Nat.mod_lt _ (by omega)⟩ : Fin 6) = 3 := Fin.ext (by simp [ht, hm6])
                  rw [h1, h2]; exact hq23
                · have h1 : (⟨t.1, by omega⟩ : Fin 6) = 3 := Fin.ext ht
                  have h2 : (⟨(t.1 + 1) % C1.card, hm6 ▸ Nat.mod_lt _ (by omega)⟩ : Fin 6) = 4 := Fin.ext (by simp [ht, hm6])
                  rw [h1, h2]; exact hq34
                · have h1 : (⟨t.1, by omega⟩ : Fin 6) = 4 := Fin.ext ht
                  have h2 : (⟨(t.1 + 1) % C1.card, hm6 ▸ Nat.mod_lt _ (by omega)⟩ : Fin 6) = 5 := Fin.ext (by simp [ht, hm6])
                  rw [h1, h2]; exact hq45
                · have h1 : (⟨t.1, by omega⟩ : Fin 6) = 5 := Fin.ext ht
                  have h2 : (⟨(t.1 + 1) % C1.card, hm6 ▸ Nat.mod_lt _ (by omega)⟩ : Fin 6) = 0 := Fin.ext (by simp [ht, hm6])
                  rw [h1, h2]; exact h05.symm }
          exact Or.inl (hasHamPathFromNu_of_cycle G (by omega) Ccyc
            ⟨x, (Finset.mem_inter.mp hx).2, (G.mem_neighborFinset u x).mp (Finset.mem_inter.mp hx).1⟩)
        · have h0deg := hHdeg3_of_not_u ⟨Q.f 0, hQcov 0⟩ h0u
          have h5deg := hHdeg3_of_not_u ⟨Q.f 5, hQcov 5⟩ h5u
          rw [hHdeg] at h0deg h5deg; dsimp only at h0deg h5deg
          have h0sub : G.neighborFinset (Q.f 0) ∩ C1 ⊆ {Q.f 1, Q.f 2, Q.f 3, Q.f 4} := fun w hw => by
            obtain ⟨k, rfl⟩ := hQsurj w (Finset.mem_inter.mp hw).2
            have h0w := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1
            fin_cases k
            · exact absurd h0w (G.loopless.irrefl _)
            · simp
            · simp
            · simp
            · simp
            · exact absurd h0w h05
          have h5sub : G.neighborFinset (Q.f 5) ∩ C1 ⊆ {Q.f 1, Q.f 2, Q.f 3, Q.f 4} := fun w hw => by
            obtain ⟨k, rfl⟩ := hQsurj w (Finset.mem_inter.mp hw).2
            have h5w := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1
            fin_cases k
            · exact absurd h5w (fun h => h05 h.symm)
            · simp
            · simp
            · simp
            · simp
            · exact absurd h5w (G.loopless.irrefl _)
          have build6 : ∀ (s : Fin 6 → Fin 6), Function.Injective s →
              (∀ t : Fin 5, G.Adj (Q.f (s t.castSucc)) (Q.f (s t.succ))) →
              G.Adj u (Q.f (s 0)) → HasHamPathFromNu G C1 u := fun s hs_inj hs_adj hsu => by
            let R : PathVec G (C1.card - 1) :=
              { f := fun i => Q.f (s ⟨i.1, by omega⟩)
                inj := fun a b hab => Fin.ext (by have h := congrArg Fin.val (hs_inj (Q.inj hab)); dsimp at h; exact h)
                adj := fun i => hs_adj ⟨i.1, by omega⟩ }
            exact ⟨R, fun i => hQcov _, fun v hv => by
              obtain ⟨k, hk⟩ := hQsurj v hv
              obtain ⟨t, rfl⟩ := Finite.injective_iff_surjective.mp hs_inj k
              exact ⟨⟨t.1, by omega⟩, hk⟩, hsu⟩
          have cds_u2_6 : ∀ (a b : V), a ∈ C1 → b ∈ C1 → G.Adj u a → G.Adj u b →
              (∀ v ∈ C1, v = a ∨ v = b ∨ G.Adj v a ∨ G.Adj v b) → CompCDS_k G C1 u 4 := fun a b haC hbC hua hub hdom => by
            have hconn_ua : IsConnectedSet G (insert u {a}) :=
              isConnectedSet_insert_of_adj G ⟨⟨a, Finset.mem_singleton_self a⟩, fun x hx y hy => by
                rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]; exact rIn_refl G _ (Finset.mem_singleton_self a)⟩
                (Finset.mem_singleton_self a) hua
            have hconn_uab : IsConnectedSet G (insert b (insert u {a})) :=
              isConnectedSet_insert_of_adj G hconn_ua (Finset.mem_insert_self u _) hub.symm
            have heq_set : insert b (insert u {a}) = insert u ({a, b} : Finset V) := by
              ext w; simp [or_comm, or_left_comm]
            refine ⟨{a, b}, fun w hw => by
                rcases Finset.mem_insert.mp hw with rfl | hw'
                · exact haC
                · exact (Finset.mem_singleton.mp hw') ▸ hbC,
              by have := Finset.card_insert_le a {b}; rw [Finset.card_singleton] at this; omega,
              heq_set ▸ hconn_uab, fun v hv => ?_⟩
            rcases hdom v hv with hva | hvb | hvat | hvbt
            · rw [hva]; exact ⟨a, by simp, Finset.mem_insert_self _ _⟩
            · rw [hvb]; exact ⟨b, by simp, Finset.mem_insert_self _ _⟩
            · exact ⟨a, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v a).mpr hvat)⟩
            · exact ⟨b, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v b).mpr hvbt)⟩
          have handle_1 : G.Adj u (Q.f 1) → HasHamPathFromNu G C1 u ∨ CompCDS_k G C1 u 4 := fun h1u => by
            by_cases h02 : G.Adj (Q.f 0) (Q.f 2)
            · exact Or.inl (build6 ![1, 0, 2, 3, 4, 5] (by decide) (fun t => by
                fin_cases t <;> first | exact hq01.symm | exact h02 | exact hq23 | exact hq34 | exact hq45) h1u)
            · have h03 : G.Adj (Q.f 0) (Q.f 3) := by
                by_contra hnot
                have h0sub' : G.neighborFinset (Q.f 0) ∩ C1 ⊆ {Q.f 1, Q.f 4} := fun w hw => by
                  have hw' := h0sub hw
                  rcases Finset.mem_insert.mp hw' with h1 | hw''
                  · rw [h1]; simp
                  · rcases Finset.mem_insert.mp hw'' with h2 | hw'''
                    · exact absurd ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1 |> fun h => h2 ▸ h) h02
                    · rcases Finset.mem_insert.mp hw''' with h3 | h4
                      · exact absurd ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1 |> fun h => h3 ▸ h) hnot
                      · rw [Finset.mem_singleton.mp h4]; simp
                have hc := (Finset.card_le_card h0sub').trans (Finset.card_insert_le _ _)
                rw [Finset.card_singleton] at hc; omega
              have h04 : G.Adj (Q.f 0) (Q.f 4) := by
                by_contra hnot
                have h0sub' : G.neighborFinset (Q.f 0) ∩ C1 ⊆ {Q.f 1, Q.f 3} := fun w hw => by
                  have hw' := h0sub hw
                  rcases Finset.mem_insert.mp hw' with h1 | hw''
                  · rw [h1]; simp
                  · rcases Finset.mem_insert.mp hw'' with h2 | hw'''
                    · exact absurd ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1 |> fun h => h2 ▸ h) h02
                    · rcases Finset.mem_insert.mp hw''' with h3 | h4
                      · rw [h3]; simp
                      · exact absurd ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1 |> fun h => (Finset.mem_singleton.mp h4) ▸ h) hnot
                have hc := (Finset.card_le_card h0sub').trans (Finset.card_insert_le _ _)
                rw [Finset.card_singleton] at hc; omega
              have h234_u : G.Adj u (Q.f 2) ∨ G.Adj u (Q.f 3) ∨ G.Adj u (Q.f 4) := by
                obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset u ∩ C1).card)
                obtain ⟨ka, hka⟩ := hQsurj a (Finset.mem_inter.mp ha).2
                obtain ⟨kb, hkb⟩ := hQsurj b (Finset.mem_inter.mp hb).2
                have hua := (G.mem_neighborFinset u a).mp (Finset.mem_inter.mp ha).1
                have hub := (G.mem_neighborFinset u b).mp (Finset.mem_inter.mp hb).1
                rw [← hka] at hua; rw [← hkb] at hub
                fin_cases ka <;> fin_cases kb <;>
                  first
                  | exact absurd hua h0u | exact absurd hua h5u
                  | exact absurd hub h0u | exact absurd hub h5u
                  | exact Or.inl hua | exact Or.inl hub
                  | exact Or.inr (Or.inl hua) | exact Or.inr (Or.inl hub)
                  | exact Or.inr (Or.inr hua) | exact Or.inr (Or.inr hub)
                  | exact absurd (hka.symm.trans hkb) hab
              rcases h234_u with h2u | h3u | h4u
              · exact Or.inl (build6 ![2, 1, 0, 3, 4, 5] (by decide) (fun t => by
                  fin_cases t <;> first | exact hq12.symm | exact hq01.symm | exact h03 | exact hq34 | exact hq45) h2u)
              · by_cases h51 : G.Adj (Q.f 5) (Q.f 1)
                · exact Or.inr (cds_u2_6 (Q.f 1) (Q.f 3) (hQcov 1) (hQcov 3) h1u h3u (fun v hv => by
                    obtain ⟨k, rfl⟩ := hQsurj v hv
                    fin_cases k
                    · exact Or.inr (Or.inr (Or.inl hq01))
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inr (Or.inl hq12.symm))
                    · exact Or.inr (Or.inl rfl)
                    · exact Or.inr (Or.inr (Or.inr hq34.symm))
                    · exact Or.inr (Or.inr (Or.inl h51))))
                · have h53 : G.Adj (Q.f 5) (Q.f 3) := by
                    by_contra hnot
                    have h5sub' : G.neighborFinset (Q.f 5) ∩ C1 ⊆ {Q.f 2, Q.f 4} := fun w hw => by
                      have hw' := h5sub hw
                      rcases Finset.mem_insert.mp hw' with h1 | hw''
                      · exact absurd ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1 |> fun h => h1 ▸ h) h51
                      · rcases Finset.mem_insert.mp hw'' with h2 | hw'''
                        · rw [h2]; simp
                        · rcases Finset.mem_insert.mp hw''' with h3 | h4
                          · exact absurd ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1 |> fun h => h3 ▸ h) hnot
                          · rw [Finset.mem_singleton.mp h4]; simp
                    have hc := (Finset.card_le_card h5sub').trans Finset.card_le_two; omega
                  exact Or.inr (cds_u2_6 (Q.f 1) (Q.f 3) (hQcov 1) (hQcov 3) h1u h3u (fun v hv => by
                    obtain ⟨k, rfl⟩ := hQsurj v hv
                    fin_cases k
                    · exact Or.inr (Or.inr (Or.inl hq01))
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inr (Or.inl hq12.symm))
                    · exact Or.inr (Or.inl rfl)
                    · exact Or.inr (Or.inr (Or.inr hq34.symm))
                    · exact Or.inr (Or.inr (Or.inr h53))))
              · by_cases h52 : G.Adj (Q.f 5) (Q.f 2)
                · exact Or.inl (build6 ![4, 3, 0, 1, 2, 5] (by decide) (fun t => by
                    fin_cases t <;> first | exact hq34.symm | exact h03.symm | exact hq01 | exact hq12 | exact h52.symm) h4u)
                · have h51 : G.Adj (Q.f 5) (Q.f 1) := by
                    by_contra hnot
                    have h5sub' : G.neighborFinset (Q.f 5) ∩ C1 ⊆ {Q.f 3, Q.f 4} := fun w hw => by
                      have hw' := h5sub hw
                      rcases Finset.mem_insert.mp hw' with h1 | hw''
                      · exact absurd ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1 |> fun h => h1 ▸ h) hnot
                      · rcases Finset.mem_insert.mp hw'' with h2 | hw'''
                        · exact absurd ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1 |> fun h => h2 ▸ h) h52
                        · rcases Finset.mem_insert.mp hw''' with h3 | h4
                          · rw [h3]; simp
                          · rw [Finset.mem_singleton.mp h4]; simp
                    have hc := (Finset.card_le_card h5sub').trans Finset.card_le_two; omega
                  exact Or.inr (cds_u2_6 (Q.f 1) (Q.f 4) (hQcov 1) (hQcov 4) h1u h4u (fun v hv => by
                    obtain ⟨k, rfl⟩ := hQsurj v hv
                    fin_cases k
                    · exact Or.inr (Or.inr (Or.inl hq01))
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inr (Or.inl hq12.symm))
                    · exact Or.inr (Or.inr (Or.inr hq34))
                    · exact Or.inr (Or.inl rfl)
                    · exact Or.inr (Or.inr (Or.inl h51))))
          by_cases h1u : G.Adj u (Q.f 1)
          · exact handle_1 h1u
          · by_cases h4u : G.Adj u (Q.f 4)
            · -- Symmetric on Q.reverse: Qr.f 1 = Q.f 4!
              let Qr := Q.reverse
              have hr0 : Qr.f 0 = Q.f 5 := by simp [Qr, PathVec.reverse, Fin.rev]
              have hr1 : Qr.f 1 = Q.f 4 := by simp [Qr, PathVec.reverse, Fin.rev]
              have hr2 : Qr.f 2 = Q.f 3 := by simp [Qr, PathVec.reverse, Fin.rev]
              have hr3 : Qr.f 3 = Q.f 2 := by simp [Qr, PathVec.reverse, Fin.rev]
              have hr4 : Qr.f 4 = Q.f 1 := by simp [Qr, PathVec.reverse, Fin.rev]
              have hr5 : Qr.f 5 = Q.f 0 := by simp [Qr, PathVec.reverse, Fin.rev]
              -- Wait: handle_1 is specialized to Q; just prove directly for Q.f 4 using h5u/h0u!
              by_cases h53 : G.Adj (Q.f 5) (Q.f 3)
              · exact Or.inl (build6 ![4, 5, 3, 2, 1, 0] (by decide) (fun t => by
                  fin_cases t <;> first | exact hq45 | exact h53 | exact hq23.symm | exact hq12.symm | exact hq01.symm) h4u)
              · have h52 : G.Adj (Q.f 5) (Q.f 2) := by
                  by_contra hnot
                  have h5sub' : G.neighborFinset (Q.f 5) ∩ C1 ⊆ {Q.f 1, Q.f 4} := fun w hw => by
                    have hw' := h5sub hw
                    rcases Finset.mem_insert.mp hw' with h1 | hw''
                    · rw [h1]; simp
                    · rcases Finset.mem_insert.mp hw'' with h2 | hw'''
                      · exact absurd ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1 |> fun h => h2 ▸ h) hnot
                      · rcases Finset.mem_insert.mp hw''' with h3 | h4
                        · exact absurd ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1 |> fun h => h3 ▸ h) h53
                        · rw [Finset.mem_singleton.mp h4]; simp
                  have hc := (Finset.card_le_card h5sub').trans (Finset.card_insert_le _ _)
                  rw [Finset.card_singleton] at hc; omega
                have h23_u : G.Adj u (Q.f 2) ∨ G.Adj u (Q.f 3) := by
                  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset u ∩ C1).card)
                  obtain ⟨ka, hka⟩ := hQsurj a (Finset.mem_inter.mp ha).2
                  obtain ⟨kb, hkb⟩ := hQsurj b (Finset.mem_inter.mp hb).2
                  have hua := (G.mem_neighborFinset u a).mp (Finset.mem_inter.mp ha).1
                  have hub := (G.mem_neighborFinset u b).mp (Finset.mem_inter.mp hb).1
                  rw [← hka] at hua; rw [← hkb] at hub
                  fin_cases ka <;> fin_cases kb <;>
                    first
                    | exact absurd hua h0u | exact absurd hua h1u | exact absurd hua h5u
                    | exact absurd hub h0u | exact absurd hub h1u | exact absurd hub h5u
                    | exact Or.inl hua | exact Or.inl hub
                    | exact Or.inr hua | exact Or.inr hub
                    | exact absurd (hka.symm.trans hkb) hab
                rcases h23_u with h2u | h3u
                · by_cases h04 : G.Adj (Q.f 0) (Q.f 4)
                  · exact Or.inr (cds_u2_6 (Q.f 2) (Q.f 4) (hQcov 2) (hQcov 4) h2u h4u (fun v hv => by
                      obtain ⟨k, rfl⟩ := hQsurj v hv
                      fin_cases k
                      · exact Or.inr (Or.inr (Or.inr h04))
                      · exact Or.inr (Or.inr (Or.inl hq12))
                      · exact Or.inl rfl
                      · exact Or.inr (Or.inr (Or.inl hq23.symm))
                      · exact Or.inr (Or.inl rfl)
                      · exact Or.inr (Or.inr (Or.inr hq45.symm))))
                  · have h02 : G.Adj (Q.f 0) (Q.f 2) := by
                      by_contra hnot
                      have h0sub' : G.neighborFinset (Q.f 0) ∩ C1 ⊆ {Q.f 1, Q.f 3} := fun w hw => by
                        have hw' := h0sub hw
                        rcases Finset.mem_insert.mp hw' with h1 | hw''
                        · rw [h1]; simp
                        · rcases Finset.mem_insert.mp hw'' with h2 | hw'''
                          · exact absurd ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1 |> fun h => h2 ▸ h) hnot
                          · rcases Finset.mem_insert.mp hw''' with h3 | h4
                            · rw [h3]; simp
                            · exact absurd ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1 |> fun h => (Finset.mem_singleton.mp h4) ▸ h) h04
                      have hc := (Finset.card_le_card h0sub').trans (Finset.card_insert_le _ _)
                      rw [Finset.card_singleton] at hc; omega
                    exact Or.inr (cds_u2_6 (Q.f 2) (Q.f 4) (hQcov 2) (hQcov 4) h2u h4u (fun v hv => by
                      obtain ⟨k, rfl⟩ := hQsurj v hv
                      fin_cases k
                      · exact Or.inr (Or.inr (Or.inl h02))
                      · exact Or.inr (Or.inr (Or.inl hq12))
                      · exact Or.inl rfl
                      · exact Or.inr (Or.inr (Or.inl hq23.symm))
                      · exact Or.inr (Or.inl rfl)
                      · exact Or.inr (Or.inr (Or.inr hq45.symm))))
                · exact Or.inl (build6 ![3, 4, 5, 2, 1, 0] (by decide) (fun t => by
                    fin_cases t <;> first | exact hq34 | exact hq45 | exact h52 | exact hq12.symm | exact hq01.symm) h3u)
            · -- Neither 0, 1, 4, 5 adj to u ⇒ u ~ Q.f 2 and u ~ Q.f 3!
              have h2u : G.Adj u (Q.f 2) := by
                obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset u ∩ C1).card)
                obtain ⟨ka, hka⟩ := hQsurj a (Finset.mem_inter.mp ha).2
                obtain ⟨kb, hkb⟩ := hQsurj b (Finset.mem_inter.mp hb).2
                have hua := (G.mem_neighborFinset u a).mp (Finset.mem_inter.mp ha).1
                have hub := (G.mem_neighborFinset u b).mp (Finset.mem_inter.mp hb).1
                rw [← hka] at hua; rw [← hkb] at hub
                fin_cases ka <;> fin_cases kb <;>
                  first | exact absurd hua h0u | exact absurd hua h1u | exact absurd hua h4u | exact absurd hua h5u
                        | exact absurd hub h0u | exact absurd hub h1u | exact absurd hub h4u | exact absurd hub h5u
                        | exact hua | exact hub | exact absurd (hka.symm.trans hkb) hab
              have h3u : G.Adj u (Q.f 3) := by
                obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset u ∩ C1).card)
                obtain ⟨ka, hka⟩ := hQsurj a (Finset.mem_inter.mp ha).2
                obtain ⟨kb, hkb⟩ := hQsurj b (Finset.mem_inter.mp hb).2
                have hua := (G.mem_neighborFinset u a).mp (Finset.mem_inter.mp ha).1
                have hub := (G.mem_neighborFinset u b).mp (Finset.mem_inter.mp hb).1
                rw [← hka] at hua; rw [← hkb] at hub
                fin_cases ka <;> fin_cases kb <;>
                  first | exact absurd hua h0u | exact absurd hua h1u | exact absurd hua h4u | exact absurd hua h5u
                        | exact absurd hub h0u | exact absurd hub h1u | exact absurd hub h4u | exact absurd hub h5u
                        | exact hua | exact hub | exact absurd (hka.symm.trans hkb) hab
              by_cases h03 : G.Adj (Q.f 0) (Q.f 3)
              · exact Or.inl (build6 ![2, 1, 0, 3, 4, 5] (by decide) (fun t => by
                  fin_cases t <;> first | exact hq12.symm | exact hq01.symm | exact h03 | exact hq34 | exact hq45) h2u)
              · have h02 : G.Adj (Q.f 0) (Q.f 2) := by
                  by_contra hnot
                  have h0sub' : G.neighborFinset (Q.f 0) ∩ C1 ⊆ {Q.f 1, Q.f 4} := fun w hw => by
                    have hw' := h0sub hw
                    rcases Finset.mem_insert.mp hw' with h1 | hw''
                    · rw [h1]; simp
                    · rcases Finset.mem_insert.mp hw'' with h2 | hw'''
                      · exact absurd ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1 |> fun h => h2 ▸ h) hnot
                      · rcases Finset.mem_insert.mp hw''' with h3 | h4
                        · exact absurd ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1 |> fun h => h3 ▸ h) h03
                        · rw [Finset.mem_singleton.mp h4]; simp
                  have hc := (Finset.card_le_card h0sub').trans Finset.card_le_two; omega
                by_cases h52 : G.Adj (Q.f 5) (Q.f 2)
                · exact Or.inl (build6 ![3, 4, 5, 2, 0, 1] (by decide) (fun t => by
                    fin_cases t <;> first | exact hq34 | exact hq45 | exact h52 | exact h02.symm | exact hq01) h3u)
                · have h53 : G.Adj (Q.f 5) (Q.f 3) := by
                    by_contra hnot
                    have h5sub' : G.neighborFinset (Q.f 5) ∩ C1 ⊆ {Q.f 1, Q.f 4} := fun w hw => by
                      have hw' := h5sub hw
                      rcases Finset.mem_insert.mp hw' with h1 | hw''
                      · rw [h1]; simp
                      · rcases Finset.mem_insert.mp hw'' with h2 | hw'''
                        · exact absurd ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1 |> fun h => h2 ▸ h) h52
                        · rcases Finset.mem_insert.mp hw''' with h3 | h4
                          · exact absurd ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1 |> fun h => h3 ▸ h) hnot
                          · rw [Finset.mem_singleton.mp h4]; simp
                    have hc := (Finset.card_le_card h5sub').trans Finset.card_le_two; omega
                  exact Or.inr (cds_u2_6 (Q.f 2) (Q.f 3) (hQcov 2) (hQcov 3) h2u h3u (fun v hv => by
                    obtain ⟨k, rfl⟩ := hQsurj v hv
                    fin_cases k
                    · exact Or.inr (Or.inr (Or.inl h02))
                    · exact Or.inr (Or.inr (Or.inl hq12))
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inl rfl)
                    · exact Or.inr (Or.inr (Or.inr hq34.symm))
                    · exact Or.inr (Or.inr (Or.inr h53))))
  exact close6 P5 hP5cov hP5surj

lemma c1_dichotomy_ge2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (u : V) (huC1 : u ∉ C1) (hC1conn : IsConnectedSet G C1)
    (hge2 : 2 ≤ (G.neighborFinset u ∩ C1).card)
    (hminC1 : ∀ v ∈ C1, 3 ≤ (G.neighborFinset v ∩ insert u C1).card)
    (hC1card3 : 3 ≤ C1.card) (hC1card9 : C1.card ≤ 9) :
    CompCDS_k G C1 u 3 ∧ (HasHamPathFromNu G C1 u ∨ CompCDS_k G C1 u 4) := by
  have hux : ∃ x ∈ C1, G.Adj u x := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u ∩ C1).card)
    exact ⟨x, (Finset.mem_inter.mp hx).2, (G.mem_neighborFinset u x).mp (Finset.mem_inter.mp hx).1⟩
  by_cases hm9 : C1.card = 9
  · have h4 := kw3_Gprime_mono G C1 u huC1 hC1conn hux hminC1 (Or.inl hm9)
    exact ⟨compCDS_k_mono G (by omega) h4, Or.inr h4⟩
  · by_cases hm87 : C1.card = 8 ∨ C1.card = 7
    · have h4 : CompCDS_k G C1 u 4 := by
        have h := c1_kw3_tree_bound G C1 u huC1 hC1conn hge2 hminC1
          (by rcases hm87 with h8 | h7; exact Or.inl h8; exact Or.inr (Or.inl h7))
        rwa [if_pos (by rcases hm87 with h8 | h7; exact Or.inl h8; exact Or.inr (Or.inl h7))] at h
      exact ⟨compCDS_k_mono G (by omega) h4, Or.inr h4⟩
    · by_cases hm6 : C1.card = 6
      · by_cases hd3 : 3 ≤ (G.neighborFinset u ∩ C1).card
        · have h4 : CompCDS_k G C1 u 4 := by
            have h := c1_kw3_tree_bound G C1 u huC1 hC1conn hge2 hminC1 (Or.inr (Or.inr (Or.inl ⟨hm6, hd3⟩)))
            rwa [if_pos (Or.inr (Or.inr ⟨hm6, hd3⟩))] at h
          exact ⟨compCDS_k_mono G (by omega) h4, Or.inr h4⟩
        · have hd2 : (G.neighborFinset u ∩ C1).card = 2 := by omega
          have h3 : CompCDS_k G C1 u 3 := by
            have h := c1_kw3_tree_bound G C1 u huC1 hC1conn hge2 hminC1 (Or.inr (Or.inr (Or.inr ⟨hm6, hge2⟩)))
            rwa [if_neg (by omega)] at h
          exact ⟨h3, c1_m6_d2_close G C1 u huC1 hC1conn hd2 hminC1 hm6⟩
      · by_cases hm5 : C1.card = 5
        · exact c1_m5_close G C1 u huC1 hC1conn hge2 hminC1 hm5
        · by_cases hm4 : C1.card = 4
          · exact c1_m4_close G C1 u huC1 hC1conn hge2 hminC1 hm4
          · have hm3 : C1.card = 3 := by omega
            exact c1_m3_close G C1 u huC1 hC1conn hge2 hminC1 hm3

/-! ### Section 5A2: `|N(u) ∩ C1| = 1` Dichotomy (`c1_dichotomy_le1`) -/

section C1Le1

/-- Close a Hamiltonian path into a cycle using a chord pair
`f 0 ~ f (i+1)` and `f i ~ f k` (copied from the S5 machinery). -/
private def cycleVec_of_path_close_l1 {W : Type*} {H : SimpleGraph W} {k : ℕ}
    (hk : 2 ≤ k) (P : PathVec H k) (i : Fin k)
    (h0i : H.Adj (P.f 0) (P.f i.succ)) (hik : H.Adj (P.f i.castSucc) (P.f (Fin.last k))) :
    CycleVec H (k + 1) := by
  let c : Fin (k + 1) → W := fun t =>
    if h : t.1 ≤ i.1 then P.f ⟨i.1 - t.1, by omega⟩ else P.f t
  have hcinj : Function.Injective c := by
    intro a b hab; dsimp only [c] at hab; split_ifs at hab with ha hb hb
    · have := congrArg Fin.val (P.inj hab); dsimp at this; exact Fin.ext (by omega)
    · have := congrArg Fin.val (P.inj hab); dsimp at this; omega
    · have := congrArg Fin.val (P.inj hab); dsimp at this; omega
    · exact P.inj hab
  have hcadj : ∀ t : Fin (k + 1),
      H.Adj (c t) (c ⟨(t.1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩) := fun t => by
    by_cases ht : t.1 < i.1
    · have hmod : (t.1 + 1) % (k + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
      dsimp only [c]; rw [dif_pos (by omega), dif_pos (by rw [hmod]; omega)]
      have := P.adj ⟨i.1 - (t.1 + 1), by omega⟩
      convert this.symm using 2 <;> (apply Fin.ext; simp [hmod] <;> omega)
    · by_cases hti : t.1 = i.1
      · have hmod : (t.1 + 1) % (k + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
        dsimp only [c]; rw [dif_pos (by omega), dif_neg (by rw [hmod]; omega)]
        have hz : (⟨i.1 - t.1, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by simp <;> omega)
        have hs : (⟨(t.1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = i.succ :=
          Fin.ext (by simp [hmod, hti])
        rw [hz, hs]; exact h0i
      · by_cases htk : t.1 < k
        · have hmod : (t.1 + 1) % (k + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
          dsimp only [c]; rw [dif_neg (by omega), dif_neg (by rw [hmod]; omega)]
          have := P.adj ⟨t.1, htk⟩
          convert this using 2 <;> exact Fin.ext (by simp [hmod])
        · have htk_eq : t.1 = k := by omega
          have hmod : (t.1 + 1) % (k + 1) = 0 := by rw [htk_eq, Nat.mod_self]
          dsimp only [c]; rw [dif_neg (by omega), dif_pos (by rw [hmod]; omega)]
          convert hik.symm using 2 <;> (apply Fin.ext; simp [Fin.last, htk_eq, hmod] <;> omega)
  exact ⟨by omega, c, hcinj, hcadj⟩

/-- A Hamiltonian path with degree sum at the endpoints `≥ k+1` closes to a cycle. -/
private lemma cycleVec_of_hamPath_degsum_l1 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {k : ℕ} (hk : 2 ≤ k)
    (P : PathVec H k) (hcard : k + 1 = Fintype.card W)
    (hdeg : k + 1 ≤ H.degree (P.f 0) + H.degree (P.f (Fin.last k))) :
    Nonempty (CycleVec H (k + 1)) := by
  have hrange : Set.range P.f = Set.univ := by
    have himg : Finset.univ.image P.f = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_image_of_injective _ P.inj, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, hcard]
    apply Set.eq_univ_of_forall
    intro v
    have hmem : v ∈ Finset.univ.image P.f := by rw [himg]; exact Finset.mem_univ v
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    exact ⟨i, hi⟩
  have h0in : ∀ u, H.Adj (P.f 0) u → u ∈ Set.range P.f := fun u _ => by
    rw [hrange]; exact Set.mem_univ u
  have hkin : ∀ u, H.Adj (P.f (Fin.last k)) u → u ∈ Set.range P.f := fun u _ => by
    rw [hrange]; exact Set.mem_univ u
  obtain ⟨i, h1, h2⟩ := ore_pigeonhole_on_path H P h0in hkin hdeg
  exact ⟨cycleVec_of_path_close_l1 hk P i h1 h2⟩

/-- Rotate a spanning cycle to a Hamiltonian path starting at any prescribed vertex. -/
private lemma pathVec_of_cycleVec_l1 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    {m : ℕ} (C : CycleVec H m) (hcard : m = Fintype.card W) (w : W) :
    ∃ P : PathVec H (m - 1), P.f 0 = w ∧ ∀ v : W, ∃ i, P.f i = v := by
  have hm : 3 ≤ m := C.hm
  have hsurj : ∀ v : W, ∃ i : Fin m, C.f i = v := by
    intro v
    have hbij : Function.Bijective C.f := by
      refine ⟨C.inj, ?_⟩
      exact (Fintype.bijective_iff_injective_and_card C.f).mpr
        ⟨C.inj, by rw [Fintype.card_fin, hcard]⟩ |>.2
    exact hbij.2 v
  obtain ⟨r, hr⟩ := hsurj w
  let C' := C.rotate r
  have hC'0 : C'.f ⟨0, by omega⟩ = w := by
    have h0 : C'.f ⟨0, by omega⟩ = C.f r := by
      dsimp [C', CycleVec.rotate]; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt r.2])
    rw [h0, hr]
  let P : PathVec H (m - 1) :=
    { f := fun i => C'.f ⟨i.1, by omega⟩
      inj := fun a b hab => Fin.ext (by
        have h := C'.inj hab
        have h2 := congrArg Fin.val h; dsimp at h2; exact h2)
      adj := fun i => by
        have hadj := C'.adj ⟨i.1, by omega⟩
        have hmod : (⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨i.1 + 1, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hmod] at hadj
        exact hadj }
  refine ⟨P, ?_, fun v => ?_⟩
  · simpa [P] using hC'0
  · obtain ⟨i, hi⟩ := hsurj v
    have hvr : v ∈ Set.range C'.f := by
      rw [CycleVec.rotate_range]; exact ⟨i, hi⟩
    obtain ⟨j, hj⟩ := hvr
    exact ⟨⟨j.1, by omega⟩, by simpa [P] using hj⟩

/-- A six-vertex graph with all degrees `≥ 2` and at most two vertices of degree `< 3`
is connected. -/
private lemma connected_of_six_deg_l1 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 6)
    (hdeg2 : ∀ w : W, 2 ≤ H.degree w)
    (hsmall : ∃ s : Finset W, s.card ≤ 2 ∧ ∀ w : W, w ∉ s → 3 ≤ H.degree w) :
    H.Connected := by
  obtain ⟨s, hs, hdeg3⟩ := hsmall
  haveI : Nonempty W := by rw [← Fintype.card_pos_iff]; omega
  refine SimpleGraph.Connected.mk fun p q => ?_
  by_contra hnr
  let A : Finset W := Finset.univ.filter (fun w => H.Reachable p w)
  have hpA : p ∈ A := by simp [A]
  have hqA : q ∉ A := by simp [A, hnr]
  let B : Finset W := Finset.univ \ A
  have hAnonempty : A.Nonempty := ⟨p, hpA⟩
  have hBnonempty : B.Nonempty := ⟨q, by simp [B, hqA]⟩
  have closed_card : ∀ S : Finset W, S.Nonempty →
      (∀ w ∈ S, ∀ z, H.Adj w z → z ∈ S) → 4 ≤ S.card := by
    intro S hS hclosed
    have deg_le : ∀ z ∈ S, H.degree z ≤ S.card - 1 := by
      intro z hz
      rw [← H.card_neighborFinset_eq_degree]
      have hsub : H.neighborFinset z ⊆ S.erase z := fun y hy =>
        Finset.mem_erase.mpr
          ⟨fun hzy => by
            rw [hzy] at hy
            exact H.loopless.irrefl z ((H.mem_neighborFinset z z).mp hy),
            hclosed z hz y ((H.mem_neighborFinset z y).mp hy)⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hz] at h1
      exact h1
    obtain ⟨w, hw⟩ := hS
    have hw3 : 3 ≤ S.card := by have := hdeg2 w; have := deg_le w hw; omega
    by_contra hlt
    have hS3 : S.card = 3 := by omega
    obtain ⟨z, hzS, hzs⟩ : ∃ z ∈ S, z ∉ s := by
      by_contra hall
      push Not at hall
      have hsub : S ⊆ s := fun z hz => hall z hz
      have h2 := Finset.card_le_card hsub
      omega
    have h1 := hdeg3 z hzs
    have h2 := deg_le z hzS
    omega
  have hAcard : 4 ≤ A.card := closed_card A hAnonempty (by
    intro w hw z hz
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.trans (SimpleGraph.Adj.reachable hz))
  have hBcard : 4 ≤ B.card := closed_card B hBnonempty (by
    intro w hw z hz
    have hwA : ¬ H.Reachable p w := by simpa [B, A] using hw
    simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hzA
    have hzA' : H.Reachable p z := by simpa [A] using hzA
    exact hwA (hzA'.trans (SimpleGraph.Adj.reachable hz.symm)))
  have hsum : A.card + B.card = 6 := by
    have hd : Disjoint A B := Finset.disjoint_sdiff
    rw [← Finset.card_union_of_disjoint hd]
    have hu : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
    rw [hu, Finset.card_univ, hcard]
  omega

/-- Rooted Kleitman–West leaf bound with an extra dead leaf at the root:
the potential gains `+1` (bound `n + 2d + 2 ≤ 4L`). -/
private lemma kw3_leaf_bound_root_tree_dead_l1 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hH : H.Connected)
    (v₀ : W) {d : ℕ} (hd : 2 ≤ d) (hd0 : d ≤ H.degree v₀)
    (hmin_out : ∀ v : W, v ≠ v₀ → ¬ H.Adj v₀ v → 3 ≤ H.degree v)
    (hdead : ∃ z : W, H.Adj v₀ z ∧ H.degree z = 1) :
    ∃ Tfin : Subgraph H, Tfin.IsSpanning ∧ IsTree Tfin.coe ∧ 2 ≤ Tfin.degree v₀ ∧
      (Fintype.card W + (2 * (d : ℤ) + 2) ≤ 4 * ((leafFinset Tfin).card : ℤ) ∨
        (Fintype.card W ≤ H.degree v₀ + 1 ∧ H.degree v₀ ≤ (leafFinset Tfin).card)) := by
  let Tbase : Subgraph H :=
    { verts := {v₀}, Adj := fun _ _ => False, adj_sub := False.elim, edge_vert := False.elim,
      symm := ⟨fun _ _ => False.elim⟩ }
  have hTbase : IsTree Tbase.coe := by
    haveI : Nonempty Tbase.verts := ⟨⟨v₀, rfl⟩⟩
    refine ⟨SimpleGraph.Connected.mk fun a b => ?_, fun _ p hp => ?_⟩
    · rw [Subtype.ext (a.2.trans b.2.symm)]
    · cases p with | nil => exact hp.ne_nil rfl | cons hadj _ => exact False.elim hadj
  set S0 := H.neighborFinset v₀
  have hS0_disj : ∀ w ∈ S0, w ∉ Tbase.verts := fun w hw hm =>
    H.loopless.irrefl v₀ ((H.mem_neighborFinset v₀ w).mp hw |> fun h => hm ▸ h)
  have hS0_adj : ∀ w ∈ S0, H.Adj v₀ w := fun w hw => (H.mem_neighborFinset v₀ w).mp hw
  set T0 := addStarSub Tbase v₀ rfl S0 hS0_adj
  have hT0 : IsTree T0.coe := isTree_addStarSub H Tbase hTbase v₀ rfl S0 hS0_disj hS0_adj
  have hT0_deg : T0.degree v₀ = H.degree v₀ := by
    have hc := addStarSub_degree_center H Tbase v₀ rfl S0 hS0_disj hS0_adj
    have h0 : Tbase.degree v₀ = 0 := by
      change Fintype.card (Tbase.neighborSet v₀) = 0
      rw [Fintype.card_eq_zero_iff]; exact ⟨fun ⟨_, h⟩ => False.elim h⟩
    have hSc : S0.card = H.degree v₀ := H.card_neighborFinset_eq_degree v₀
    have hc' : T0.degree v₀ = Tbase.degree v₀ + S0.card := by convert hc
    omega
  have hV0 : T0.verts.toFinset.card = H.degree v₀ + 1 := by
    have h1 := card_verts_addStarSub H Tbase v₀ rfl S0 hS0_disj hS0_adj
    have htb : (@Set.toFinset W Tbase.verts _).card = 1 := by
      have heq : @Set.toFinset W Tbase.verts _ = {v₀} := by ext x; simp [Tbase]
      rw [heq, Finset.card_singleton]
    have hSc : S0.card = H.degree v₀ := H.card_neighborFinset_eq_degree v₀
    have h1' : T0.verts.toFinset.card = (@Set.toFinset W Tbase.verts _).card + S0.card := by
      convert h1
    omega
  have hL0 : (leafFinset T0).card = H.degree v₀ := by
    have heq : leafFinset T0 = S0 := by
      ext v; simp only [leafFinset, Finset.mem_filter, Set.mem_toFinset]
      constructor
      · rintro ⟨hv | hv, hdeg⟩
        · have hv0 : v = v₀ := hv; rw [hv0] at hdeg
          have hdeg' : T0.degree v₀ = 1 := by convert hdeg
          omega
        · exact hv
      · intro hv; exact ⟨Or.inr hv, addStarSub_degree_new H Tbase v₀ rfl S0 hS0_disj hS0_adj hv⟩
    rw [heq, H.card_neighborFinset_eq_degree]
  by_cases hsp0 : T0.IsSpanning
  · have hn_le : Fintype.card W ≤ H.degree v₀ + 1 := by
      have : T0.verts.toFinset = Finset.univ := by ext v; simp [hsp0 v]
      have hc := congrArg Finset.card this; rw [Finset.card_univ] at hc; omega
    exact ⟨T0, hsp0, hT0, by omega, Or.inr ⟨hn_le, by omega⟩⟩
  · obtain ⟨z, hvz, hzdeg⟩ := hdead
    have hzS0 : z ∈ S0 := (H.mem_neighborFinset v₀ z).mpr hvz
    have hz_leaf : T0.degree z = 1 :=
      addStarSub_degree_new H Tbase v₀ rfl S0 hS0_disj hS0_adj hzS0
    have hz_dead : z ∈ deadLeafFinset T0 := by
      rw [deadLeafFinset, Finset.mem_filter, leafFinset, Finset.mem_filter, Set.mem_toFinset]
      refine ⟨⟨Or.inr hzS0, hz_leaf⟩, fun w hw => ?_⟩
      have hcardz : (H.neighborFinset z).card = 1 := by
        rw [H.card_neighborFinset_eq_degree]; exact hzdeg
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcardz
      have hv0q : v₀ ∈ ({q} : Finset W) := by
        rw [← hq]; exact (H.mem_neighborFinset z v₀).mpr hvz.symm
      have hwN : w ∈ ({q} : Finset W) := by
        rw [← hq]; exact (H.mem_neighborFinset z w).mpr hw
      have hwq : w = v₀ := (Finset.mem_singleton.mp hwN).trans (Finset.mem_singleton.mp hv0q).symm
      rw [hwq]
      exact Or.inl rfl
    have hD0 : 1 ≤ (deadLeafFinset T0).card := Finset.card_pos.mpr ⟨z, hz_dead⟩
    have hPsi0 : (2 * (d : ℤ)) ≤ kwPsi H T0 := by
      unfold kwPsi
      rw [hL0, hV0]
      omega
    have hmin_T0 : ∀ v : W, v ∉ T0.verts → 3 ≤ H.degree v := fun v hv =>
      hmin_out v (fun h => hv (Or.inl h)) (fun h => hv (Or.inr ((H.mem_neighborFinset v₀ v).mpr h)))
    obtain ⟨Tfin, hspfin, hTfin, hdeg_fin, hPsifin⟩ :=
      kw3_mono_from_T0 H hH T0 hT0 (by omega) v₀ (Or.inl rfl) (by omega) hmin_T0
        (2 * (d : ℤ)) hPsi0 hsp0
    exact ⟨Tfin, hspfin, hTfin, hdeg_fin, Or.inl (by omega)⟩

/-- `CompCDS_k` from the rooted `kw3` engine at root `x` (the unique `u`-neighbour). -/
private lemma c1_le1_cds_of_kw3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (u x : V) (huC : u ∉ C1) (hxC : x ∈ C1) (hux : G.Adj u x)
    (hC1conn : IsConnectedSet G C1)
    (hminC1 : ∀ v ∈ C1, 3 ≤ (G.neighborFinset v ∩ insert u C1).card)
    {d k : ℕ} (hd2 : 2 ≤ d) (hdegd : d ≤ 1 + (G.neighborFinset x ∩ C1).card)
    (hcard3 : 3 ≤ C1.card)
    (hineq : 4 * k < (C1.card + 1) + (2 * d + 1)) (hkcard : k + 1 ≤ C1.card) :
    CompCDS_k G C1 u k := by
  let U := insert u C1
  let H := G.induce (U : Set V)
  have hUconn : IsConnectedSet G U := isConnectedSet_insert_of_adj G hC1conn hxC hux
  have hHconn : H.Connected := induce_connected_of_isConnectedSet hUconn
  have hcardW : Fintype.card (U : Set V) = C1.card + 1 := by
    simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact Finset.card_insert_of_notMem huC
  have hHdeg : ∀ v : (U : Set V), H.degree v = (G.neighborFinset v.1 ∩ U).card :=
    induce_degree_eq_card_inter U
  let xU : (U : Set V) := ⟨x, Finset.mem_insert_of_mem hxC⟩
  have hxUdeg : H.degree xU = 1 + (G.neighborFinset x ∩ C1).card := by
    rw [hHdeg]; dsimp only [xU]
    have hNsplit : G.neighborFinset x ∩ U = insert u (G.neighborFinset x ∩ C1) := by
      ext w
      simp only [U, Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hxw, hwu | hwC⟩
        · exact Or.inl hwu
        · exact Or.inr ⟨hxw, hwC⟩
      · rintro (hwu | ⟨hxw, hwC⟩)
        · rw [hwu]; exact ⟨(G.mem_neighborFinset x u).mpr hux.symm, Or.inl rfl⟩
        · exact ⟨hxw, Or.inr hwC⟩
    rw [hNsplit, Finset.card_insert_of_notMem (by intro h; exact huC (Finset.mem_inter.mp h).2)]
    omega
  have hmin_out : ∀ v : (U : Set V), v ≠ xU → ¬ H.Adj xU v → 3 ≤ H.degree v := by
    intro v hvne hvnot
    rcases Finset.mem_insert.mp v.2 with hvu | hvC
    · exfalso; apply hvnot
      have hv_eq : v = ⟨u, Finset.mem_insert_self u C1⟩ := Subtype.ext hvu
      rw [hv_eq]
      exact hux.symm
    · rw [hHdeg]; exact hminC1 v.1 hvC
  obtain ⟨Tfin, hsp, htree, hdegT, hbound⟩ :=
    kw3_leaf_bound_root_tree' H hHconn xU (d := d) hd2 (by rw [hxUdeg]; omega) hmin_out
  have key : k + 1 ≤ (leafFinset Tfin).card := by
    rcases hbound with hb | hb
    · rw [hcardW] at hb
      have hb'' : ((C1.card + 1 + (2 * d + 1) : ℕ) : ℤ) ≤
          4 * ((leafFinset Tfin).card : ℤ) := by
        have hcast : ((C1.card + 1 + (2 * d + 1) : ℕ) : ℤ) =
            ((C1.card + 1 : ℕ) : ℤ) + (2 * (d : ℤ) + 1) := by push_cast; ring
        rw [hcast]; exact hb
      have hineq' : (4 * k : ℤ) < ((C1.card + 1 + (2 * d + 1) : ℕ) : ℤ) := by
        exact_mod_cast hineq
      omega
    · rw [hcardW, hxUdeg] at hb
      omega
  exact compCDS_k_of_induce_tree_any G C1 u huC hcard3 Tfin hsp htree (Or.inr key)

/-- `CompCDS_4` in the eight-vertex, degree-2-at-`x` case via the dead-leaf engine. -/
private lemma c1_le1_cds4_eight (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (u x : V) (huC : u ∉ C1) (hxC : x ∈ C1) (hux : G.Adj u x)
    (hC1conn : IsConnectedSet G C1)
    (hminC1 : ∀ v ∈ C1, 3 ≤ (G.neighborFinset v ∩ insert u C1).card)
    (hcard8 : C1.card = 8)
    (hdegx2 : (G.neighborFinset x ∩ C1).card = 2)
    (hNu1 : (G.neighborFinset u ∩ C1).card = 1) :
    CompCDS_k G C1 u 4 := by
  let U := insert u C1
  let H := G.induce (U : Set V)
  have hUconn : IsConnectedSet G U := isConnectedSet_insert_of_adj G hC1conn hxC hux
  have hHconn : H.Connected := induce_connected_of_isConnectedSet hUconn
  have hcardW : Fintype.card (U : Set V) = C1.card + 1 := by
    simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact Finset.card_insert_of_notMem huC
  have hHdeg : ∀ v : (U : Set V), H.degree v = (G.neighborFinset v.1 ∩ U).card :=
    induce_degree_eq_card_inter U
  let xU : (U : Set V) := ⟨x, Finset.mem_insert_of_mem hxC⟩
  have hxUdeg : H.degree xU = 1 + (G.neighborFinset x ∩ C1).card := by
    rw [hHdeg]; dsimp only [xU]
    have hNsplit : G.neighborFinset x ∩ U = insert u (G.neighborFinset x ∩ C1) := by
      ext w
      simp only [U, Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hxw, hwu | hwC⟩
        · exact Or.inl hwu
        · exact Or.inr ⟨hxw, hwC⟩
      · rintro (hwu | ⟨hxw, hwC⟩)
        · rw [hwu]; exact ⟨(G.mem_neighborFinset x u).mpr hux.symm, Or.inl rfl⟩
        · exact ⟨hxw, Or.inr hwC⟩
    rw [hNsplit, Finset.card_insert_of_notMem (by intro h; exact huC (Finset.mem_inter.mp h).2)]
    omega
  have hmin_out : ∀ v : (U : Set V), v ≠ xU → ¬ H.Adj xU v → 3 ≤ H.degree v := by
    intro v hvne hvnot
    rcases Finset.mem_insert.mp v.2 with hvu | hvC
    · exfalso; apply hvnot
      have hv_eq : v = ⟨u, Finset.mem_insert_self u C1⟩ := Subtype.ext hvu
      rw [hv_eq]
      exact hux.symm
    · rw [hHdeg]; exact hminC1 v.1 hvC
  let uU : (U : Set V) := ⟨u, Finset.mem_insert_self u C1⟩
  have hdead : ∃ z : (U : Set V), H.Adj xU z ∧ H.degree z = 1 := by
    refine ⟨uU, ?_, ?_⟩
    · exact hux.symm
    · rw [hHdeg]; dsimp only [uU]
      have hNsplit : G.neighborFinset u ∩ U = G.neighborFinset u ∩ C1 := by
        ext w
        simp only [U, Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨huw, hwu | hwC⟩
          · rw [hwu] at huw
            exact absurd ((G.mem_neighborFinset u u).mp huw) (G.loopless.irrefl u)
          · exact ⟨huw, hwC⟩
        · rintro ⟨huw, hwC⟩; exact ⟨huw, Or.inr hwC⟩
      rw [hNsplit, hNu1]
  obtain ⟨Tfin, hsp, htree, hdegT, hbound⟩ :=
    kw3_leaf_bound_root_tree_dead_l1 H hHconn xU (d := 3) (by omega)
      (by rw [hxUdeg]; omega) hmin_out hdead
  have key : 5 ≤ (leafFinset Tfin).card := by
    rcases hbound with hb | hb
    · rw [hcardW, hcard8] at hb
      omega
    · rw [hcardW, hcard8, hxUdeg, hdegx2] at hb
      omega
  exact compCDS_k_of_induce_tree_any G C1 u huC (by omega) Tfin hsp htree (Or.inr key)

/-- For `4 ≤ |C1| ≤ 6` under the `|N(u) ∩ C1| = 1` degree profile, `C1` has a
Hamiltonian path starting at the unique `u`-neighbour. -/
private lemma c1_le1_small_hamPath (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (u x : V)
    (hxC : x ∈ C1) (hux : G.Adj u x)
    (hC1conn : IsConnectedSet G C1)
    (hdeg2 : ∀ v ∈ C1, 2 ≤ (G.neighborFinset v ∩ C1).card)
    (hdeg3 : ∀ v ∈ C1, v ≠ x → 3 ≤ (G.neighborFinset v ∩ C1).card)
    (hcard4 : 4 ≤ C1.card) (hcard6 : C1.card ≤ 6) :
    HasHamPathFromNu G C1 u := by
  let H := G.induce (C1 : Set V)
  have hHconn : H.Connected := induce_connected_of_isConnectedSet hC1conn
  haveI : Nonempty (C1 : Set V) :=
    Finset.Nonempty.to_subtype (Finset.card_pos.mp (by omega : 0 < C1.card))
  have hHcard : Fintype.card (C1 : Set V) = C1.card := by simp
  have hdeg2H : ∀ v : (C1 : Set V), 2 ≤ H.degree v := fun v => by
    rw [induce_degree_eq_card_inter C1]; exact hdeg2 v.1 v.2
  have hdeg3H : ∀ v : (C1 : Set V), v.1 ≠ x → 3 ≤ H.degree v := fun v hv => by
    rw [induce_degree_eq_card_inter C1]; exact hdeg3 v.1 v.2 hv
  obtain ⟨k, PH, hmaxH⟩ := exists_max_pathVec H
  have hk_le : k ≤ C1.card - 1 := by
    have h := Fintype.card_le_of_injective PH.f PH.inj
    simp only [Fintype.card_fin, hHcard] at h
    omega
  have hk : k + 1 = C1.card := by
    by_contra hne
    have hnf : k + 1 ≠ Fintype.card (C1 : Set V) := by rw [hHcard]; exact hne
    obtain ⟨hk2, hsum⟩ := max_path_deg_sum_le H hHconn PH hmaxH hnf
    have hd0 := hdeg2H (PH.f 0)
    have hdk := hdeg2H (PH.f (Fin.last k))
    have hk4 : k = 4 := by omega
    have hd0eq : H.degree (PH.f 0) = 2 := by omega
    have hdkeq : H.degree (PH.f (Fin.last k)) = 2 := by omega
    have h0x : (PH.f 0).1 = x := by
      by_contra h0ne
      have h3 := hdeg3H (PH.f 0) h0ne
      omega
    have hkx : (PH.f (Fin.last k)).1 = x := by
      by_contra hkne
      have h3 := hdeg3H (PH.f (Fin.last k)) hkne
      omega
    have heq : PH.f 0 = PH.f (Fin.last k) := Subtype.ext (h0x.trans hkx.symm)
    have hv := congrArg Fin.val (PH.inj heq)
    simp [Fin.last] at hv
    omega
  let PG : PathVec G (C1.card - 1) :=
    { f := fun i => (PH.f ⟨i.1, by omega⟩).1
      inj := fun a b hab => Fin.ext (by
        have h := congrArg Fin.val (PH.inj (Subtype.ext hab)); dsimp at h; exact h)
      adj := fun i => PH.adj ⟨i.1, by omega⟩ }
  have hPGcov : ∀ i, PG.f i ∈ C1 := fun i => (PH.f _).2
  have hPGsurj : ∀ v ∈ C1, ∃ i, PG.f i = v := fun v hv => by
    have heq : Finset.univ.image PH.f = Finset.univ := Finset.eq_of_subset_of_card_le
      (Finset.subset_univ _)
      (by rw [Finset.card_image_of_injective _ PH.inj, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, hHcard]; omega)
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_univ (⟨v, hv⟩ : (C1 : Set V)))
    exact ⟨⟨t.1, by omega⟩, by simpa [PG] using congrArg Subtype.val ht⟩
  have hstart : PG.f 0 = (PH.f 0).1 := by simp [PG]
  have hend : PG.f (Fin.last (C1.card - 1)) = (PH.f (Fin.last k)).1 := by
    have hidx : (⟨(Fin.last (C1.card - 1)).1, by omega⟩ : Fin (k + 1)) = Fin.last k := by
      apply Fin.ext; simp [Fin.last]; omega
    simp only [PG]
    rw [hidx]
  by_cases h0 : PG.f 0 = x
  · exact ⟨PG, hPGcov, hPGsurj, by rw [h0]; exact hux⟩
  by_cases h1 : PG.f (Fin.last (C1.card - 1)) = x
  · exact hasHamPathFromNu_of_end G PG hPGcov hPGsurj (by rw [h1]; exact hux)
  · have hne0 : (PH.f 0).1 ≠ x := by rw [← hstart]; exact h0
    have hnek : (PH.f (Fin.last k)).1 ≠ x := by rw [← hend]; exact h1
    have hdeg0 : 3 ≤ H.degree (PH.f 0) := hdeg3H _ hne0
    have hdegk : 3 ≤ H.degree (PH.f (Fin.last k)) := hdeg3H _ hnek
    have hdegsum : k + 1 ≤ H.degree (PH.f 0) + H.degree (PH.f (Fin.last k)) := by omega
    obtain ⟨Ccyc⟩ := cycleVec_of_hamPath_degsum_l1 H (by omega : 2 ≤ k) PH
      (by rw [hHcard]; exact hk) hdegsum
    have Ccyc' : CycleVec (G.induce (C1 : Set V)) C1.card := hk ▸ Ccyc
    exact hasHamPathFromNu_of_cycle G (by omega : 3 ≤ C1.card) Ccyc' ⟨x, hxC, hux⟩

/-- Seven-vertex case with `deg_{C1}(x) = 2`: `C1` has a Hamiltonian path starting at `x`. -/
private lemma c1_le1_seven_hamPath (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (u x : V)
    (hxC : x ∈ C1) (hux : G.Adj u x)
    (hC1conn : IsConnectedSet G C1)
    (hcard7 : C1.card = 7)
    (hdegx2 : (G.neighborFinset x ∩ C1).card = 2)
    (hdeg2 : ∀ v ∈ C1, 2 ≤ (G.neighborFinset v ∩ C1).card)
    (hdeg3 : ∀ v ∈ C1, v ≠ x → 3 ≤ (G.neighborFinset v ∩ C1).card) :
    HasHamPathFromNu G C1 u := by
  classical
  obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp hdegx2
  have hxa_mem : a ∈ G.neighborFinset x ∩ C1 := by rw [hS]; simp
  have hxb_mem : b ∈ G.neighborFinset x ∩ C1 := by rw [hS]; simp
  have haC : a ∈ C1 := (Finset.mem_inter.mp hxa_mem).2
  have hbC : b ∈ C1 := (Finset.mem_inter.mp hxb_mem).2
  have hxa : G.Adj x a := (G.mem_neighborFinset x a).mp (Finset.mem_inter.mp hxa_mem).1
  have hxb : G.Adj x b := (G.mem_neighborFinset x b).mp (Finset.mem_inter.mp hxb_mem).1
  have hax : a ≠ x := fun h => G.loopless.irrefl x (h ▸ hxa)
  have hbx : b ≠ x := fun h => G.loopless.irrefl x (h ▸ hxb)
  have ha_erase : a ∈ C1.erase x := Finset.mem_erase.mpr ⟨hax, haC⟩
  have hb_erase : b ∈ C1.erase x := Finset.mem_erase.mpr ⟨hbx, hbC⟩
  let S : Finset V := C1.erase x
  let H' := G.induce (S : Set V)
  have hcardS : S.card = 6 := by
    dsimp [S]; rw [Finset.card_erase_of_mem hxC, hcard7]
  have hW'card : Fintype.card (S : Set V) = 6 := by
    simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact hcardS
  have hH'deg : ∀ w : (S : Set V), H'.degree w = (G.neighborFinset w.1 ∩ S).card := by
    intro w
    change (G.induce (S : Set V)).degree w = (G.neighborFinset w.1 ∩ S).card
    exact induce_degree_eq_card_inter S w
  have hdeg3' : ∀ w : (S : Set V), w.1 ≠ a → w.1 ≠ b → 3 ≤ H'.degree w := by
    intro w hwa hwb
    rw [hH'deg]
    have hwC : w.1 ∈ C1 := (Finset.mem_erase.mp w.2).2
    have hwx : w.1 ≠ x := (Finset.mem_erase.mp w.2).1
    have hnotadj : ¬ G.Adj x w.1 := by
      intro hadj
      have hmem : w.1 ∈ G.neighborFinset x ∩ C1 :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x w.1).mpr hadj, hwC⟩
      rw [hS] at hmem
      rcases Finset.mem_insert.mp hmem with h | h
      · exact hwa h
      · exact hwb (Finset.mem_singleton.mp h)
    have hnotadj' : ¬ G.Adj w.1 x := fun h => hnotadj h.symm
    have heq : G.neighborFinset w.1 ∩ S = G.neighborFinset w.1 ∩ C1 := by
      ext z
      simp only [S, Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨hz1, hz2, hz3⟩; exact ⟨hz1, hz3⟩
      · rintro ⟨hz1, hzC⟩
        refine ⟨hz1, ?_, hzC⟩
        intro hzx
        have hadj : G.Adj w.1 z := (G.mem_neighborFinset w.1 z).mp hz1
        rw [hzx] at hadj
        exact hnotadj' hadj
    rw [heq]
    exact hdeg3 w.1 hwC hwx
  have hdeg2' : ∀ w : (S : Set V), 2 ≤ H'.degree w := by
    intro w
    rw [hH'deg]
    by_cases hwa : w.1 = a
    · have hsub : G.neighborFinset a ∩ S ⊆ G.neighborFinset a ∩ C1 := fun z hz =>
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
          (Finset.mem_erase.mp (Finset.mem_inter.mp hz).2).2⟩
      have hsub2 : G.neighborFinset a ∩ C1 ⊆ insert x (G.neighborFinset a ∩ S) := fun z hz => by
        have h1 := Finset.mem_inter.mp hz
        by_cases hzx : z = x
        · exact Finset.mem_insert.mpr (Or.inl hzx)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mpr
            ⟨h1.1, Finset.mem_erase.mpr ⟨hzx, h1.2⟩⟩))
      have hc1 := Finset.card_le_card hsub
      have hc2 := Finset.card_le_card hsub2
      have hc3 : (insert x (G.neighborFinset a ∩ S)).card ≤ (G.neighborFinset a ∩ S).card + 1 :=
        Finset.card_insert_le _ _
      have h3 := hdeg3 a haC hax
      rw [hwa]; omega
    · by_cases hwb : w.1 = b
      · have hsub : G.neighborFinset b ∩ S ⊆ G.neighborFinset b ∩ C1 := fun z hz =>
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
            (Finset.mem_erase.mp (Finset.mem_inter.mp hz).2).2⟩
        have hsub2 : G.neighborFinset b ∩ C1 ⊆ insert x (G.neighborFinset b ∩ S) := fun z hz => by
          have h1 := Finset.mem_inter.mp hz
          by_cases hzx : z = x
          · exact Finset.mem_insert.mpr (Or.inl hzx)
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mpr
              ⟨h1.1, Finset.mem_erase.mpr ⟨hzx, h1.2⟩⟩))
        have hc1 := Finset.card_le_card hsub
        have hc2 := Finset.card_le_card hsub2
        have hc3 : (insert x (G.neighborFinset b ∩ S)).card ≤ (G.neighborFinset b ∩ S).card + 1 :=
          Finset.card_insert_le _ _
        have h3 := hdeg3 b hbC hbx
        rw [hwb]; omega
      · have h := hdeg3' w hwa hwb
        rw [hH'deg] at h
        omega
  have hsmall : ∃ s : Finset (S : Set V), s.card ≤ 2 ∧ ∀ w : (S : Set V), w ∉ s → 3 ≤ H'.degree w := by
    refine ⟨{(⟨a, ha_erase⟩ : (S : Set V)), ⟨b, hb_erase⟩}, ?_, ?_⟩
    · have hc := Finset.card_insert_le (⟨a, ha_erase⟩ : (S : Set V)) {⟨b, hb_erase⟩}
      rw [Finset.card_singleton] at hc
      omega
    · intro w hw
      apply hdeg3'
      · intro h
        apply hw
        rw [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inl (Subtype.ext h)
      · intro h
        apply hw
        rw [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr (Subtype.ext h)
  have hH'conn : H'.Connected := connected_of_six_deg_l1 H' hW'card hdeg2' hsmall
  haveI : Nonempty (S : Set V) := ⟨⟨a, ha_erase⟩⟩
  obtain ⟨k, PH, hmax⟩ := exists_max_pathVec H'
  have hk_le : k ≤ 5 := by
    have h := Fintype.card_le_of_injective PH.f PH.inj
    simp only [Fintype.card_fin, hW'card] at h
    omega
  have hk5 : k = 5 := by
    by_contra hne
    have hnf : k + 1 ≠ Fintype.card (S : Set V) := by rw [hW'card]; omega
    obtain ⟨hk2, hsum⟩ := max_path_deg_sum_le H' hH'conn PH hmax hnf
    have hd0 := hdeg2' (PH.f 0)
    have hdk := hdeg2' (PH.f (Fin.last k))
    have hk4 : k = 4 := by omega
    obtain ⟨w, hw_not, hw_uniq⟩ := exists_unique_outside PH (by rw [hW'card, hk4])
    have h0_1 : ¬ H'.Adj (PH.f 0) w := fun h => max_path_not_adj_outside_start PH hmax hw_not h
    have h4_1 : ¬ H'.Adj (PH.f (Fin.last k)) w := fun h => max_path_not_adj_outside_end PH hmax hw_not h
    have hd0eq : H'.degree (PH.f 0) = 2 := by omega
    have hdkeq : H'.degree (PH.f (Fin.last k)) = 2 := by omega
    have hend_mem : ∀ e : (S : Set V), H'.degree e = 2 → e.1 = a ∨ e.1 = b := by
      intro e he
      by_contra hnot
      push Not at hnot
      have h3 := hdeg3' e hnot.1 hnot.2
      omega
    have hdist : (PH.f 0).1 ≠ (PH.f (Fin.last k)).1 := by
      intro h
      have hv := congrArg Fin.val (PH.inj (Subtype.ext h))
      simp [Fin.last] at hv
      omega
    have hw_ab : w.1 ≠ a ∧ w.1 ≠ b := by
      constructor
      · intro hwa
        have hwe : w = ⟨a, ha_erase⟩ := Subtype.ext hwa
        have hends : PH.f 0 = ⟨a, ha_erase⟩ ∨ PH.f (Fin.last k) = ⟨a, ha_erase⟩ := by
          rcases hend_mem (PH.f 0) hd0eq with h | h
          · exact Or.inl (Subtype.ext h)
          · rcases hend_mem (PH.f (Fin.last k)) hdkeq with h' | h'
            · exact Or.inr (Subtype.ext h')
            · exact absurd (h.trans h'.symm) hdist
        rcases hends with h | h
        · exact hw_not ⟨0, h.trans hwe.symm⟩
        · exact hw_not ⟨Fin.last k, h.trans hwe.symm⟩
      · intro hwb
        have hwe : w = ⟨b, hb_erase⟩ := Subtype.ext hwb
        have hends : PH.f 0 = ⟨b, hb_erase⟩ ∨ PH.f (Fin.last k) = ⟨b, hb_erase⟩ := by
          rcases hend_mem (PH.f 0) hd0eq with h | h
          · rcases hend_mem (PH.f (Fin.last k)) hdkeq with h' | h'
            · exact absurd (h.trans h'.symm) hdist
            · exact Or.inr (Subtype.ext h')
          · exact Or.inl (Subtype.ext h)
        rcases hends with h | h
        · exact hw_not ⟨0, h.trans hwe.symm⟩
        · exact hw_not ⟨Fin.last k, h.trans hwe.symm⟩
    have hdw3 : 3 ≤ H'.degree w := hdeg3' w hw_ab.1 hw_ab.2
    have hsubw : H'.neighborFinset w ⊆
        {PH.f ⟨1, by omega⟩, PH.f ⟨2, by omega⟩, PH.f ⟨3, by omega⟩} := by
      intro y hy
      have hwy : H'.Adj w y := (H'.mem_neighborFinset w y).mp hy
      have hy_in : y ∈ Set.range PH.f := by
        by_contra hnot
        exact hwy.ne.symm (hw_uniq y hnot)
      obtain ⟨t, rfl⟩ := hy_in
      have ht0 : t.1 ≠ 0 := fun h0 => h0_1 ((Fin.ext h0 : t = 0) ▸ hwy.symm)
      have ht4 : t.1 ≠ 4 := fun h4 =>
        h4_1 ((Fin.ext (by simp [Fin.last]; omega) : t = Fin.last k) ▸ hwy.symm)
      have htor : t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 := by omega
      rcases htor with h1 | h2 | h3
      · rw [show t = ⟨1, by omega⟩ from Fin.ext h1]; simp
      · rw [show t = ⟨2, by omega⟩ from Fin.ext h2]; simp
      · rw [show t = ⟨3, by omega⟩ from Fin.ext h3]; simp
    have heqw : H'.neighborFinset w =
        {PH.f ⟨1, by omega⟩, PH.f ⟨2, by omega⟩, PH.f ⟨3, by omega⟩} :=
      Finset.eq_of_subset_of_card_le hsubw (by
        rw [← H'.card_neighborFinset_eq_degree] at hdw3
        have hc1 := Finset.card_insert_le (PH.f ⟨1, by omega⟩)
          {PH.f ⟨2, by omega⟩, PH.f ⟨3, by omega⟩}
        have hc2 := Finset.card_insert_le (PH.f ⟨2, by omega⟩) {PH.f ⟨3, by omega⟩}
        rw [Finset.card_singleton] at *
        omega)
    have hw1 : H'.Adj (PH.f ⟨1, by omega⟩) w :=
      ((H'.mem_neighborFinset w _).mp (heqw ▸ by simp)).symm
    have hw2 : H'.Adj w (PH.f ⟨2, by omega⟩) :=
      (H'.mem_neighborFinset w _).mp (heqw ▸ by simp)
    let g : Fin 6 → (S : Set V) :=
      ![PH.f 0, PH.f ⟨1, by omega⟩, w, PH.f ⟨2, by omega⟩, PH.f ⟨3, by omega⟩,
        PH.f ⟨4, by omega⟩]
    have hginj : Function.Injective g := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> dsimp [g] at hab <;>
        first | rfl | (exfalso; exact hw_not ⟨_, hab⟩)
              | (exfalso; exact hw_not ⟨_, hab.symm⟩)
              | (have h := congrArg Fin.val (PH.inj hab); dsimp at h; omega)
    have hgadj : ∀ t : Fin 5, H'.Adj (g t.castSucc) (g t.succ) := fun t => by
      fin_cases t
      · exact PH.adj ⟨0, by omega⟩
      · exact hw1
      · exact hw2
      · exact PH.adj ⟨2, by omega⟩
      · exact PH.adj ⟨3, by omega⟩
    have hcon := hmax 5 ⟨g, hginj, hgadj⟩
    omega
  subst hk5
  have hPsurj : ∀ v : (S : Set V), ∃ i : Fin 6, PH.f i = v := by
    have himg : Finset.univ.image PH.f = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_image_of_injective _ PH.inj, Finset.card_univ, Finset.card_univ,
          Fintype.card_fin, hW'card])
    intro v
    have hmem : v ∈ Finset.univ.image PH.f := by rw [himg]; exact Finset.mem_univ v
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    exact ⟨i, hi⟩
  have lift : ∀ (Q : PathVec H' 5), (∀ v : (S : Set V), ∃ i : Fin 6, Q.f i = v) →
      (Q.f 0 = ⟨a, ha_erase⟩ ∨ Q.f 0 = ⟨b, hb_erase⟩) → HasHamPathFromNu G C1 u := by
    intro Q hQsurj hQ0
    have hx_nmem : ∀ i : Fin 6, (Q.f i).1 ≠ x := fun i h => (Finset.mem_erase.mp (Q.f i).2).1 h
    have hG0adj : G.Adj x (Q.f 0).1 := by
      rcases hQ0 with h | h
      · have h1 : (Q.f 0).1 = a := by rw [h]
        rw [h1]; exact hxa
      · have h1 : (Q.f 0).1 = b := by rw [h]
        rw [h1]; exact hxb
    let P : PathVec G (C1.card - 1) :=
      { f := fun i => if h : i.1 = 0 then x else (Q.f ⟨i.1 - 1, by omega⟩).1
        inj := by
          intro i j hij
          by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
          · exact Fin.ext (by omega)
          · have h2 : x = (Q.f ⟨j.1 - 1, by omega⟩).1 := by
              simpa [hi, hj] using hij
            exact absurd h2.symm (hx_nmem _)
          · have h2 : (Q.f ⟨i.1 - 1, by omega⟩).1 = x := by
              simpa [hi, hj] using hij
            exact absurd h2 (hx_nmem _)
          · have h2 : (Q.f ⟨i.1 - 1, by omega⟩).1 = (Q.f ⟨j.1 - 1, by omega⟩).1 := by
              simpa [hi, hj] using hij
            have h3 := Q.inj (Subtype.ext h2)
            exact Fin.ext (by have hh := congrArg Fin.val h3; dsimp at hh; omega)
        adj := by
          intro t
          by_cases ht : t.1 = 0
          · have hc : (t.castSucc : Fin ((C1.card - 1) + 1)).1 = 0 := by simp [ht]
            have hs : ¬ ((t.succ : Fin ((C1.card - 1) + 1)).1 = 0) := by simp
            simp only [hc, hs, ↓reduceDIte]
            have hidx : (⟨(t.succ : Fin ((C1.card - 1) + 1)).1 - 1, by omega⟩ : Fin 6) = 0 := by
              apply Fin.ext; simp; omega
            rw [hidx]
            exact hG0adj
          · have hc : ¬ ((t.castSucc : Fin ((C1.card - 1) + 1)).1 = 0) := by simp [ht]
            have hs : ¬ ((t.succ : Fin ((C1.card - 1) + 1)).1 = 0) := by simp
            simp only [hc, hs, ↓reduceDIte]
            have hidx1 : (⟨(t.castSucc : Fin ((C1.card - 1) + 1)).1 - 1, by omega⟩ : Fin 6) =
                ⟨t.1 - 1, by omega⟩ := by apply Fin.ext; simp
            have hidx2 : (⟨(t.succ : Fin ((C1.card - 1) + 1)).1 - 1, by omega⟩ : Fin 6) =
                ⟨t.1 - 1 + 1, by omega⟩ := by apply Fin.ext; simp; omega
            rw [hidx1, hidx2]
            exact Q.adj ⟨t.1 - 1, by omega⟩ }
    refine ⟨P, ?_, ?_, ?_⟩
    · intro i
      dsimp only [P]
      by_cases hi : i.1 = 0
      · rw [dif_pos hi]; exact hxC
      · rw [dif_neg hi]; exact (Finset.mem_erase.mp (Q.f ⟨i.1 - 1, by omega⟩).2).2
    · intro v hv
      by_cases hvx : v = x
      · refine ⟨0, ?_⟩
        have hP0 : P.f 0 = x := by simp [P]
        rw [hP0]; exact hvx.symm
      · have hvS : v ∈ S := Finset.mem_erase.mpr ⟨hvx, hv⟩
        obtain ⟨i, hi⟩ := hQsurj ⟨v, hvS⟩
        refine ⟨⟨i.1 + 1, by omega⟩, ?_⟩
        dsimp only [P]
        have hne : (⟨i.1 + 1, by omega⟩ : Fin ((C1.card - 1) + 1)).1 ≠ 0 := by simp
        rw [dif_neg hne]
        have hidx : (⟨(⟨i.1 + 1, by omega⟩ : Fin ((C1.card - 1) + 1)).1 - 1, by omega⟩ : Fin 6) = i := by
          apply Fin.ext; simp
        rw [hidx]
        exact congrArg Subtype.val hi
    · have hP0 : P.f 0 = x := by simp [P]
      rw [hP0]; exact hux
  by_cases hcase : PH.f 0 = ⟨a, ha_erase⟩ ∨ PH.f 0 = ⟨b, hb_erase⟩
  · exact lift PH hPsurj hcase
  · by_cases hcase2 : PH.f (Fin.last 5) = ⟨a, ha_erase⟩ ∨ PH.f (Fin.last 5) = ⟨b, hb_erase⟩
    · have hrevsurj : ∀ v : (S : Set V), ∃ i : Fin 6, PH.reverse.f i = v := by
        intro v
        obtain ⟨i, hi⟩ := hPsurj v
        exact ⟨i.rev, by simp [PathVec.reverse, hi]⟩
      have hrev0 : PH.reverse.f 0 = PH.f (Fin.last 5) := PathVec.reverse_zero PH
      exact lift PH.reverse hrevsurj (by rw [hrev0]; exact hcase2)
    · have hd0 : 3 ≤ H'.degree (PH.f 0) := by
        apply hdeg3' (PH.f 0)
        · intro h; exact hcase (Or.inl (Subtype.ext h))
        · intro h; exact hcase (Or.inr (Subtype.ext h))
      have hd5 : 3 ≤ H'.degree (PH.f (Fin.last 5)) := by
        apply hdeg3' (PH.f (Fin.last 5))
        · intro h; exact hcase2 (Or.inl (Subtype.ext h))
        · intro h; exact hcase2 (Or.inr (Subtype.ext h))
      have hdegsum : 5 + 1 ≤ H'.degree (PH.f 0) + H'.degree (PH.f (Fin.last 5)) := by omega
      obtain ⟨Ccyc⟩ := cycleVec_of_hamPath_degsum_l1 H' (by omega : 2 ≤ 5) PH
        (by rw [hW'card]) hdegsum
      obtain ⟨Q, hQ0, hQsurj⟩ := pathVec_of_cycleVec_l1 H' Ccyc (by rw [hW'card]) ⟨a, ha_erase⟩
      exact lift Q hQsurj (Or.inl hQ0)

end C1Le1

/-- **`|N(u) ∩ C1| = 1` dichotomy**: for `3 ≤ |C1| ≤ 9`, `C1` connected, `u` with a unique
neighbour `x` in `C1`, and every `v ∈ C1` having `≥ 3` neighbours in `insert u C1`,
either `CompCDS_k G C1 u 3`, and additionally either a Hamiltonian path of `C1` from `u`
or `CompCDS_k G C1 u 4`. -/
lemma c1_dichotomy_le1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (u : V) (huC1 : u ∉ C1) (hC1conn : IsConnectedSet G C1)
    (h1 : (G.neighborFinset u ∩ C1).card = 1)
    (hminC1 : ∀ v ∈ C1, 3 ≤ (G.neighborFinset v ∩ insert u C1).card)
    (hC1card3 : 3 ≤ C1.card) (hC1card9 : C1.card ≤ 9) :
    CompCDS_k G C1 u 3 ∧ (HasHamPathFromNu G C1 u ∨ CompCDS_k G C1 u 4) := by
  classical
  obtain ⟨x, hxeq⟩ := Finset.card_eq_one.mp h1
  have hx_mem : x ∈ G.neighborFinset u ∩ C1 := by rw [hxeq]; exact Finset.mem_singleton_self x
  have hxC : x ∈ C1 := (Finset.mem_inter.mp hx_mem).2
  have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (Finset.mem_inter.mp hx_mem).1
  have hxuniq : ∀ v ∈ C1, G.Adj u v → v = x := by
    intro v hvC huv
    have hmem : v ∈ G.neighborFinset u ∩ C1 :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr huv, hvC⟩
    rw [hxeq] at hmem
    exact Finset.mem_singleton.mp hmem
  have hdeg2 : ∀ v ∈ C1, 2 ≤ (G.neighborFinset v ∩ C1).card := by
    intro v hv
    have h3 := hminC1 v hv
    have hsub : G.neighborFinset v ∩ insert u C1 ⊆ insert u (G.neighborFinset v ∩ C1) := by
      intro w hw
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw).2 with hwu | hwC
      · rw [hwu]; exact Finset.mem_insert_self u _
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwC⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
  have hdeg3 : ∀ v ∈ C1, v ≠ x → 3 ≤ (G.neighborFinset v ∩ C1).card := by
    intro v hv hvx
    have h3 := hminC1 v hv
    have hnotadj : ¬ G.Adj u v := fun h => hvx (hxuniq v hv h)
    have hsub : G.neighborFinset v ∩ insert u C1 ⊆ G.neighborFinset v ∩ C1 := by
      intro w hw
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw).2 with hwu | hwC
      · rw [hwu] at hw
        have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp (Finset.mem_inter.mp hw).1
        exact absurd hvu.symm hnotadj
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwC⟩
    exact h3.trans (Finset.card_le_card hsub)
  have hdegx_ge2 : 2 ≤ (G.neighborFinset x ∩ C1).card := hdeg2 x hxC
  by_cases hm3 : C1.card = 3
  · exfalso
    have hcpos : 0 < (C1.erase x).card := by
      rw [Finset.card_erase_of_mem hxC, hm3]; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hcpos
    have hyC : y ∈ C1 := (Finset.mem_erase.mp hy).2
    have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
    have hyu : ¬ G.Adj u y := fun h => hyx (hxuniq y hyC h)
    have h3 := hminC1 y hyC
    have hsub : G.neighborFinset y ∩ insert u C1 ⊆ C1.erase y := by
      intro w hw
      have h1 := Finset.mem_inter.mp hw
      rcases Finset.mem_insert.mp h1.2 with hwu | hwC
      · rw [hwu] at h1
        have hyu' : G.Adj y u := (G.mem_neighborFinset y u).mp h1.1
        exact absurd hyu'.symm hyu
      · exact Finset.mem_erase.mpr
          ⟨fun h => G.loopless.irrefl y (h ▸ (G.mem_neighborFinset y w).mp h1.1), hwC⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hyC, hm3] at hc
    omega
  have hcard4 : 4 ≤ C1.card := by omega
  have hCDS3 : CompCDS_k G C1 u 3 := by
    by_cases hm4 : C1.card = 4
    · refine ⟨{x}, Finset.singleton_subset_iff.mpr hxC, by rw [Finset.card_singleton]; omega, ?_, ?_⟩
      · refine isConnectedSet_insert_of_adj G ?_ (Finset.mem_singleton_self x) hux
        refine ⟨⟨x, Finset.mem_singleton_self x⟩, fun p hp q hq => ?_⟩
        rw [Finset.mem_singleton.mp hp, Finset.mem_singleton.mp hq]
        exact rIn_refl G _ (Finset.mem_singleton_self x)
      · intro v hv
        by_cases hvx : v = x
        · rw [hvx]
          exact ⟨x, by simp, Finset.mem_insert_self x _⟩
        · have h3 := hdeg3 v hv hvx
          have hsub : G.neighborFinset v ∩ C1 ⊆ C1.erase v := fun w hw =>
            Finset.mem_erase.mpr
              ⟨fun h => G.loopless.irrefl v (h ▸ (G.mem_neighborFinset v w).mp
                (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hv, hm4] at hc
          have heqcard : (G.neighborFinset v ∩ C1).card = 3 := by omega
          have hce : (C1.erase v).card = 3 := by rw [Finset.card_erase_of_mem hv, hm4]
          have heqset : G.neighborFinset v ∩ C1 = C1.erase v :=
            Finset.eq_of_subset_of_card_le hsub (by rw [heqcard, hce])
          have hxset : x ∈ G.neighborFinset v ∩ C1 := by
            rw [heqset]
            exact Finset.mem_erase.mpr ⟨fun h => hvx h.symm, hxC⟩
          have hvx_adj : G.Adj v x :=
            (G.mem_neighborFinset v x).mp (Finset.mem_inter.mp hxset).1
          exact ⟨x, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x).mpr hvx_adj)⟩
    · exact c1_le1_cds_of_kw3 G C1 u x huC1 hxC hux hC1conn hminC1 (d := 3) (k := 3)
        (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases hm4 : C1.card = 4
  · exact ⟨hCDS3, Or.inl (c1_le1_small_hamPath G C1 u x hxC hux hC1conn hdeg2 hdeg3
      (by omega) (by omega))⟩
  by_cases hm5 : C1.card = 5
  · exact ⟨hCDS3, Or.inl (c1_le1_small_hamPath G C1 u x hxC hux hC1conn hdeg2 hdeg3
      (by omega) (by omega))⟩
  by_cases hm6 : C1.card = 6
  · exact ⟨hCDS3, Or.inl (c1_le1_small_hamPath G C1 u x hxC hux hC1conn hdeg2 hdeg3
      (by omega) (by omega))⟩
  by_cases hdx : 3 ≤ (G.neighborFinset x ∩ C1).card
  · have hCDS4 : CompCDS_k G C1 u 4 := by
      by_cases hm9 : C1.card = 9
      · exact c1_le1_cds_of_kw3 G C1 u x huC1 hxC hux hC1conn hminC1 (d := 3) (k := 4)
          (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact c1_le1_cds_of_kw3 G C1 u x huC1 hxC hux hC1conn hminC1 (d := 4) (k := 4)
          (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨hCDS3, Or.inr hCDS4⟩
  · have hdegx2eq : (G.neighborFinset x ∩ C1).card = 2 := by omega
    by_cases hm9 : C1.card = 9
    · exact ⟨hCDS3, Or.inr (c1_le1_cds_of_kw3 G C1 u x huC1 hxC hux hC1conn hminC1
        (d := 3) (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega))⟩
    by_cases hm8 : C1.card = 8
    · exact ⟨hCDS3, Or.inr (c1_le1_cds4_eight G C1 u x huC1 hxC hux hC1conn hminC1
        hm8 hdegx2eq h1)⟩
    · have hm7 : C1.card = 7 := by omega
      exact ⟨hCDS3, Or.inl (c1_le1_seven_hamPath G C1 u x hxC hux hC1conn hm7 hdegx2eq
        hdeg2 hdeg3)⟩



/-! ### Section 5B: `m0 = 1` 2-Connected Closures (`n = 9, 10, 11, 12`) -/

private lemma ls6_of_cds_Gprime (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) (huz : G.Adj u z) (D : Finset V)
    (hDsub : D ⊆ Finset.univ.erase z) (huD : u ∈ D)
    (hDconn : IsConnectedSet G D)
    (hDdom : ∀ v ∈ Finset.univ.erase z, ∃ d ∈ D, d ∈ closedN G v)
    (hDcard : D.card + 6 ≤ Fintype.card V) :
    (6 : ℝ) ≤ Ls G := by
  have hDomAll : ∀ v : V, ∃ d ∈ D, d ∈ closedN G v := fun v => by
    by_cases hvz : v = z
    · exact ⟨u, huD, Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr (hvz ▸ huz.symm))⟩
    · exact hDdom v (Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩)
  have hL : ((Fintype.card V - D.card : ℕ) : ℝ) ≤ Ls G := ls_ge_of_cds G D hDconn hDomAll
  have h6 : (6 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 6 ≤ Fintype.card V - D.card)
  exact h6.trans hL

private lemma traceable_of_hp_Gprime [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) (huz : G.Adj u z)
    (hcard3 : 3 ≤ Fintype.card V)
    (P : PathVec (G.induce ((Finset.univ.erase z : Finset V) : Set V)) (Fintype.card V - 2))
    (hP0 : (P.f 0).1 = u)
    (hPsurj : ∀ v ∈ Finset.univ.erase z, ∃ i, (P.f i).1 = v) :
    IsTraceable G := by
  let C0 : Finset V := {z}
  let C1 : Finset V := (Finset.univ.erase u).erase z
  have hdisj : Disjoint C0 C1 := Finset.disjoint_singleton_left.mpr (fun h => (Finset.mem_erase.mp h).1 rfl)
  have hcover : Finset.univ.erase u = C0 ∪ C1 := by
    ext x; simp only [C0, C1, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hxu; by_cases hxz : x = z; exact Or.inl hxz; exact Or.inr ⟨hxz, hxu⟩
    · rintro (rfl | ⟨_, hxu⟩); exact huz.ne.symm; exact hxu
  have hC0card : C0.card = 1 := Finset.card_singleton z
  have hP0_hp : HasHamPathFromNu G C0 u :=
    ⟨{ f := fun _ => z, inj := fun a b _ => Fin.ext (by have ha := a.2; have hb := b.2; simp only [hC0card] at ha hb; omega),
       adj := fun t => by have ht := t.2; simp only [hC0card] at ht; omega },
     fun _ => Finset.mem_singleton_self z,
     fun v hv => ⟨⟨0, by rw [hC0card]; omega⟩, (Finset.mem_singleton.mp hv).symm⟩, huz⟩
  have hC1card : C1.card = Fintype.card V - 2 := by
    have hu_in : u ∈ Finset.univ.erase z := Finset.mem_erase.mpr ⟨huz.ne, Finset.mem_univ u⟩
    have heq : C1 = (Finset.univ.erase z).erase u := by ext x; simp [C1, and_comm]
    rw [heq, Finset.card_erase_of_mem hu_in, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
    omega
  have hC1pos : 1 ≤ C1.card := by omega
  let P1 : PathVec G (C1.card - 1) :=
    { f := fun i => (P.f ⟨i.1 + 1, by omega⟩).1
      inj := fun a b hab => Fin.ext (by
        have h := congrArg Fin.val (P.inj (Subtype.ext hab)); dsimp at h; omega)
      adj := fun i => by
        have heq : (⟨i.succ.1 + 1, by omega⟩ : Fin (Fintype.card V - 2 + 1)) =
            (⟨i.1 + 1, by omega⟩ : Fin (Fintype.card V - 2)).succ := Fin.ext (by simp)
        change G.Adj (P.f ⟨i.1 + 1, by omega⟩).1 (P.f ⟨i.succ.1 + 1, by omega⟩).1
        rw [heq]; exact P.adj ⟨i.1 + 1, by omega⟩ }
  have hP1cov : ∀ i, P1.f i ∈ C1 := fun i => by
    have h1 : (P.f ⟨i.1 + 1, by omega⟩).1 ∈ Finset.univ.erase z := (P.f ⟨i.1 + 1, by omega⟩).2
    have hne : (P.f ⟨i.1 + 1, by omega⟩).1 ≠ u := fun h => by
      have hinj := congrArg Fin.val (P.inj (Subtype.ext (h.trans hP0.symm)))
      dsimp at hinj; omega
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h1).1, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩⟩
  have hP1surj : ∀ v ∈ C1, ∃ i, P1.f i = v := fun v hv => by
    have hv' : v ∈ Finset.univ.erase z := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1, Finset.mem_univ v⟩
    obtain ⟨j, hj⟩ := hPsurj v hv'
    have hj0 : j.1 ≠ 0 := fun h0 => by
      have hv_ne : v ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
      rw [← hj, show j = 0 from Fin.ext h0, hP0] at hv_ne; exact hv_ne rfl
    refine ⟨⟨j.1 - 1, by omega⟩, ?_⟩
    dsimp [P1]
    have hj_eq : (⟨j.1 - 1 + 1, by omega⟩ : Fin (Fintype.card V - 2 + 1)) = j := Fin.ext (Nat.sub_add_cancel (Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hj0)))
    exact (congrArg (fun t => (P.f t).1) hj_eq).trans hj
  have hP1u : G.Adj u (P1.f 0) := by
    have h := P.adj ⟨0, by omega⟩
    have h0eq : (⟨0, by omega⟩ : Fin (Fintype.card V - 2)).castSucc = 0 := Fin.ext rfl
    have h1eq : (⟨0, by omega⟩ : Fin (Fintype.card V - 2)).succ = ⟨0 + 1, by omega⟩ := Fin.ext rfl
    rw [h0eq, h1eq] at h
    change G.Adj (P.f 0).1 (P1.f 0) at h
    rwa [hP0] at h
  exact traceable_of_hamPath_gluing G u C0 C1 (by simp [C0]) hC1pos hdisj hcover hP0_hp ⟨P1, hP1cov, hP1surj, hP1u⟩

private lemma longest_cycle_ge_6_twoConn {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hTwo : IsTwoConnected H)
    (u0 : W) (hdu2 : 2 ≤ H.degree u0) (hrest : ∀ v : W, v ≠ u0 → 3 ≤ H.degree v)
    (hW8 : 8 ≤ Fintype.card W) {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ')) : 6 ≤ ℓ := by
  by_contra hlt
  have hℓ3 : 3 ≤ ℓ := C.hm
  let R := Finset.univ \ C.verts
  have hRcard : 3 ≤ R.card := by
    have hle : C.verts ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hle, Finset.card_univ, C.card_verts]
    omega
  by_cases hadjR : ∃ x ∈ R, ∃ y ∈ R, H.Adj x y
  · obtain ⟨x, hxR, y, hyR, hxy⟩ := hadjR
    let K := R.filter (fun w => ReachIn H R x w)
    have hxK : x ∈ K := Finset.mem_filter.mpr ⟨hxR, rIn_refl H R hxR⟩
    have hyK : y ∈ K := Finset.mem_filter.mpr ⟨hyR, rIn_step H R hxR hyR hxy⟩
    have hK2 : 2 ≤ K.card := by
      have hsub : ({x, y} : Finset W) ⊆ K := fun w hw => by
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hxK
        · rw [Finset.mem_singleton.mp hw']; exact hyK
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hxy.ne] at this; exact this
    have hA2 := twoConn_attach_card_ge_two hTwo C hxR hK2
    let A := K.filter (fun w => ∃ c ∈ C.verts, H.Adj w c)
    let NC := C.verts.filter (fun c => ∃ w ∈ K, H.Adj w c)
    have hNC2 : 2 ≤ NC.card := by
      by_contra hNC1
      have hNC0 : NC.Nonempty := by
        have hApos : 0 < A.card := lt_of_lt_of_le (by omega) hA2
        obtain ⟨a, haA⟩ := Finset.card_pos.mp hApos
        obtain ⟨c, hcC, hac⟩ := (Finset.mem_filter.mp haA).2
        exact ⟨c, Finset.mem_filter.mpr ⟨hcC, a, (Finset.mem_filter.mp haA).1, hac⟩⟩
      have hNC_eq1 : NC.card = 1 := by have := Finset.card_pos.mpr hNC0; omega
      obtain ⟨c0, hc0_eq⟩ := Finset.card_eq_one.mp hNC_eq1
      have hc0C : c0 ∈ C.verts := (Finset.mem_filter.mp (hc0_eq ▸ Finset.mem_singleton_self c0)).1
      obtain ⟨c1, hc1C, hc1_ne⟩ : ∃ c1 ∈ C.verts, c1 ≠ c0 := by
        have hsub : C.verts.erase c0 ⊂ C.verts := Finset.erase_ssubset hc0C
        have hpos : 0 < (C.verts.erase c0).card := by rw [Finset.card_erase_of_mem hc0C, C.card_verts]; omega
        obtain ⟨c1, hc1⟩ := Finset.card_pos.mp hpos
        exact ⟨c1, (Finset.mem_erase.mp hc1).2, (Finset.mem_erase.mp hc1).1⟩
      have hconn_c0 := hTwo.2 c0
      have hx_e : x ∈ Finset.univ.erase c0 := Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hxR).2 (h ▸ hc0C), Finset.mem_univ _⟩
      have hc1_e : c1 ∈ Finset.univ.erase c0 := Finset.mem_erase.mpr ⟨hc1_ne, Finset.mem_univ _⟩
      obtain ⟨w, hw⟩ := hconn_c0.2 x hx_e c1 hc1_e
      have hK_closed : ∀ v ∈ K, ∀ z : W, z ≠ c0 → H.Adj v z → z ∈ K := fun v hv z hzc0 hvz => by
        by_cases hzC : z ∈ C.verts
        · have hzNC : z ∈ NC := Finset.mem_filter.mpr ⟨hzC, v, hv, hvz⟩
          rw [hc0_eq, Finset.mem_singleton] at hzNC
          exact absurd hzNC hzc0
        · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzC⟩,
            rIn_trans H R (Finset.mem_filter.mp hv).2 (rIn_step H R (Finset.mem_filter.mp hv).1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzC⟩) hvz)⟩
      have hc1_in_K : c1 ∈ K := by
        have hwalk : ∀ {s t : W} (q : H.Walk s t), s ∈ K → (∀ y ∈ q.support, y ∈ Finset.univ.erase c0) → t ∈ K := by
          intro s t q
          induction q with
          | nil => intro hs _; exact hs
          | @cons s1 s2 _ hadj rest ih =>
            intro hs hsup
            have hs2_ne : s2 ≠ c0 := (Finset.mem_erase.mp (hsup s2 (List.mem_cons_of_mem _ (Walk.start_mem_support rest)))).1
            exact ih (hK_closed s1 hs s2 hs2_ne hadj) (fun y hy => hsup y (List.mem_cons_of_mem _ hy))
        exact hwalk w hxK hw
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc1_in_K).1).2 hc1C
    obtain ⟨c1, hc1NC, c2, hc2NC, hc12⟩ := Finset.one_lt_card.mp hNC2
    obtain ⟨a1, ha1K, ha1c1⟩ := (Finset.mem_filter.mp hc1NC).2
    obtain ⟨a2, ha2K, ha2c2⟩ := (Finset.mem_filter.mp hc2NC).2
    have h_pair : ∃ (u1 u2 : W) (d1 d2 : W), u1 ∈ K ∧ u2 ∈ K ∧ u1 ≠ u2 ∧
        d1 ∈ C.verts ∧ d2 ∈ C.verts ∧ d1 ≠ d2 ∧ H.Adj u1 d1 ∧ H.Adj u2 d2 := by
      by_cases ha12 : a1 ≠ a2
      · exact ⟨a1, a2, c1, c2, ha1K, ha2K, ha12, (Finset.mem_filter.mp hc1NC).1, (Finset.mem_filter.mp hc2NC).1, hc12, ha1c1, ha2c2⟩
      · obtain ⟨b1, hb1A, b2, hb2A, hb12⟩ := Finset.one_lt_card.mp hA2
        have hb : ∃ b ∈ A, b ≠ a1 := by
          by_cases h1 : b1 = a1; exact ⟨b2, hb2A, fun h => hb12 (h.trans h1.symm).symm⟩; exact ⟨b1, hb1A, h1⟩
        obtain ⟨b, hbA, hba1⟩ := hb
        obtain ⟨d, hdC, hbd⟩ := (Finset.mem_filter.mp hbA).2
        have hbK : b ∈ K := (Finset.mem_filter.mp hbA).1
        by_cases hdc1 : d ≠ c1
        · exact ⟨b, a1, d, c1, hbK, ha1K, hba1, hdC, (Finset.mem_filter.mp hc1NC).1, hdc1, hbd, ha1c1⟩
        · have hdc1_eq : d = c1 := not_not.mp hdc1
          have hdc2 : d ≠ c2 := fun h => hc12 (hdc1_eq.symm.trans h)
          exact ⟨b, a2, d, c2, hbK, ha2K, fun h => hba1 (h.trans (not_not.mp ha12).symm),
            hdC, (Finset.mem_filter.mp hc2NC).1, hdc2, hbd, ha2c2⟩
    obtain ⟨u1, u2, d1, d2, hu1K, hu2K, hu12, hd1C, hd2C, hd12, hu1d1, hu2d2⟩ := h_pair
    obtain ⟨i1, hi1⟩ := C.mem_verts.mp hd1C
    obtain ⟨i2, hi2⟩ := C.mem_verts.mp hd2C
    have hij : i1 ≠ i2 := fun h => hd12 (hi1.symm.trans (congrArg C.f h |>.trans hi2))
    have hK_walk : ∀ {a b : W} (w : H.Walk a b), a ∈ K → (∀ y ∈ w.support, y ∈ R) →
        ∀ y ∈ w.support, y ∈ K := by
      intro a b w ha hw
      induction w with
      | nil => intro y hy; simp only [Walk.support_nil, List.mem_singleton] at hy; exact hy ▸ ha
      | @cons s1 s2 _ hadj rest ih =>
        intro y hy
        simp only [Walk.support_cons, List.mem_cons] at hy
        rcases hy with rfl | hyr
        · exact ha
        · have hs2R : s2 ∈ R := hw s2 (List.mem_cons_of_mem _ (Walk.start_mem_support rest))
          have hs2K : s2 ∈ K := Finset.mem_filter.mpr ⟨hs2R, rIn_trans H R (Finset.mem_filter.mp ha).2 (rIn_step H R (Finset.mem_filter.mp ha).1 hs2R hadj)⟩
          exact ih hs2K (fun z hz => hw z (List.mem_cons_of_mem _ hz)) y hyr
    have hreach : ReachIn H K u1 u2 := by
      have h1 : ReachIn H K x u1 := by
        obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hu1K).2
        exact ⟨w, hK_walk w hxK hw⟩
      have h2 : ReachIn H K x u2 := by
        obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hu2K).2
        exact ⟨w, hK_walk w hxK hw⟩
      exact rIn_trans H K (rIn_symm H K h1) h2
    obtain ⟨w, hw⟩ := hreach
    let q := w.toPath
    have hq_sub : ∀ y ∈ q.1.support, y ∈ K := fun y hy => hw y (Walk.support_toPath_subset_support _ hy)
    have hq_len : 1 ≤ q.1.length := by
      by_cases h0 : q.1.length = 0
      · exact absurd (Walk.eq_of_length_eq_zero h0) hu12
      · omega
    let P : PathVec H q.1.length :=
      { f := fun t => q.1.getVert t.1
        inj := fun a b hab => by
          have hnd : q.1.support.Nodup := q.2.support_nodup
          have ha : a.1 < q.1.support.length := by rw [Walk.length_support]; exact a.2
          have hb : b.1 < q.1.support.length := by rw [Walk.length_support]; exact b.2
          have hga := (Walk.getVert_eq_support_getElem q.1 (Nat.le_of_lt_succ a.2)).symm
          have hgb := (Walk.getVert_eq_support_getElem q.1 (Nat.le_of_lt_succ b.2)).symm
          exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (hga.trans (hab.trans hgb.symm)))
        adj := fun t => Walk.adj_getVert_succ q.1 t.2 }
    have hPout : ∀ t, P.f t ∉ C.verts := fun t =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hq_sub _ (Walk.getVert_mem_support q.1 t.1))).1).2
    have hP0 : P.f 0 = u1 := Walk.getVert_zero q.1
    have hPlast : P.f (Fin.last q.1.length) = u2 := Walk.getVert_length q.1
    have hdist := longest_cycle_path_dist_ge C hmax P hPout i1 i2 hij
      (by rw [hP0, hi1]; exact hu1d1) (by rw [hPlast, hi2]; exact hu2d2)
    have h2c := two_mul_cycDist_le i1.2 i2.2
    omega
  · push Not at hadjR
    have hRdeg2 : ∀ x ∈ R, (H.neighborFinset x).card ≤ 2 := fun x hxR => by
      have hxC : x ∉ C.verts := (Finset.mem_sdiff.mp hxR).2
      have hsub : H.neighborFinset x ⊆ C.verts := fun y hy => by
        by_contra hyC
        exact hadjR x hxR y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyC⟩) ((H.mem_neighborFinset x y).mp hy)
      by_contra h3
      have h3' : 3 ≤ (H.neighborFinset x).card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (H.neighborFinset x).card)
      obtain ⟨c, hc, hca, hcb⟩ : ∃ c ∈ H.neighborFinset x, c ≠ a ∧ c ≠ b := by
        have hpos : 0 < ((H.neighborFinset x).erase a |>.erase b).card := by
          have := Finset.card_erase_of_mem ha
          have hb' : b ∈ (H.neighborFinset x).erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
          have := Finset.card_erase_of_mem hb'
          omega
        obtain ⟨c, hc'⟩ := Finset.card_pos.mp hpos
        exact ⟨c, (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).2,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).1, (Finset.mem_erase.mp hc').1⟩
      obtain ⟨ia, hia⟩ := C.mem_verts.mp (hsub ha)
      obtain ⟨ib, hib⟩ := C.mem_verts.mp (hsub hb)
      obtain ⟨ic, hic⟩ := C.mem_verts.mp (hsub hc)
      have hiab : ia ≠ ib := fun h => hab (hia.symm.trans (congrArg C.f h |>.trans hib))
      have hiac : ia ≠ ic := fun h => hca.symm (hia.symm.trans (congrArg C.f h |>.trans hic))
      have hibc : ib ≠ ic := fun h => hcb.symm (hib.symm.trans (congrArg C.f h |>.trans hic))
      have dab := longest_cycle_same_out_dist_ge2 C hmax hxC hiab ((H.mem_neighborFinset x a).mp ha |> fun h => hia ▸ h) ((H.mem_neighborFinset x b).mp hb |> fun h => hib ▸ h)
      have dac := longest_cycle_same_out_dist_ge2 C hmax hxC hiac ((H.mem_neighborFinset x a).mp ha |> fun h => hia ▸ h) ((H.mem_neighborFinset x c).mp hc |> fun h => hic ▸ h)
      have dbc := longest_cycle_same_out_dist_ge2 C hmax hxC hibc ((H.mem_neighborFinset x b).mp hb |> fun h => hib ▸ h) ((H.mem_neighborFinset x c).mp hc |> fun h => hic ▸ h)
      have hℓ_cases : ℓ = 3 ∨ ℓ = 4 ∨ ℓ = 5 := by omega
      rcases hℓ_cases with h3l | h4l | h5l
      · subst h3l; have := ia.2; have := ib.2; have := ic.2; unfold cycDistU at dab dac dbc; omega
      · subst h4l; have := ia.2; have := ib.2; have := ic.2; unfold cycDistU at dab dac dbc; omega
      · subst h5l; have := ia.2; have := ib.2; have := ic.2; unfold cycDistU at dab dac dbc; omega
    obtain ⟨x1, hx1R, x2, hx2R, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
    have hne : x1 ≠ u0 ∨ x2 ≠ u0 := by by_cases h1 : x1 = u0; exact Or.inr (fun h2 => hx12 (h1.trans h2.symm)); exact Or.inl h1
    rcases hne with hx1u | hx2u
    · have := hrest x1 hx1u; have := hRdeg2 x1 hx1R; rw [H.card_neighborFinset_eq_degree] at this; omega
    · have := hrest x2 hx2u; have := hRdeg2 x2 hx2R; rw [H.card_neighborFinset_eq_degree] at this; omega

private lemma m0_1_n12_twin_k4
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1' : Finset V) (c d : V) (hcd : c ≠ d) (hcC : c ∈ C1') (hdC : d ∈ C1')
    (hC1'card : C1'.card = 8) (hC1'conn : IsConnectedSet G C1')
    (hmin_C1' : ∀ v ∈ C1', v ≠ c → v ≠ d → 3 ≤ (G.neighborFinset v ∩ C1').card)
    (hc2 : 2 ≤ (G.neighborFinset c ∩ C1').card) (hd2 : 2 ≤ (G.neighborFinset d ∩ C1').card)
    (h_ls6_of_D' : ∀ D' ⊆ C1', D'.card ≤ 4 → (c ∈ D' ∨ d ∈ D') →
      IsConnectedSet G D' → (∀ v ∈ C1', ∃ x ∈ D', x ∈ closedN G v) → (6 : ℝ) ≤ Ls G)
    (h_tr_of_hp : ∀ x₀ ∈ C1', (x₀ = c ∨ x₀ = d) →
      (∃ P : PathVec G 7, (∀ i, P.f i ∈ C1') ∧ (∀ v ∈ C1', ∃ i, P.f i = v) ∧ P.f 0 = x₀) →
      IsTraceable G)
    (hc3 : ¬ 3 ≤ (G.neighborFinset c ∩ C1').card)
    (hd3 : ¬ 3 ≤ (G.neighborFinset d ∩ C1').card)
    (hcd_adj : ¬ G.Adj c d)
    {k : ℕ} (PH : PathVec (G.induce (C1' : Set V)) k)
    (hmaxH : ∀ k', PathVec (G.induce (C1' : Set V)) k' → k' ≤ k)
    (hk4eq : k = 4) : IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
  haveI : Nonempty (C1' : Set V) := Finset.Nonempty.to_subtype (Finset.card_pos.mp (by omega : 0 < C1'.card))
  let H' := G.induce (C1' : Set V)
  have hH'conn : H'.Connected := induce_connected_of_isConnectedSet hC1'conn
  have hH'card : Fintype.card (C1' : Set V) = 8 := by simp only [Finset.coe_sort_coe, Fintype.card_coe, hC1'card]
  have hH'deg : ∀ v : (C1' : Set V), H'.degree v = (G.neighborFinset v.1 ∩ C1').card :=
    induce_degree_eq_card_inter C1'
  have hc_eq2 : H'.degree ⟨c, hcC⟩ = 2 := by rw [hH'deg]; dsimp only; omega
  have hd_eq2 : H'.degree ⟨d, hdC⟩ = 2 := by rw [hH'deg]; dsimp only; omega
  have hH'deg2 : ∀ v : (C1' : Set V), 2 ≤ H'.degree v := fun v => by
    rw [hH'deg]
    by_cases hvc : v.1 = c
    · rw [hvc]; exact hc2
    · by_cases hvd : v.1 = d
      · rw [hvd]; exact hd2
      · exact (hmin_C1' v.1 v.2 hvc hvd).trans' (by omega)
  have h_conn4 : ∀ x0 x1 x2 x3 : V, x0 ∈ C1' → x1 ∈ C1' → x2 ∈ C1' → x3 ∈ C1' →
      (c ∈ ({x0, x1, x2, x3} : Finset V) ∨ d ∈ ({x0, x1, x2, x3} : Finset V)) →
      IsConnectedSet G {x0, x1, x2, x3} →
      (∀ v ∈ C1', v = x0 ∨ v = x1 ∨ v = x2 ∨ v = x3 ∨ G.Adj v x0 ∨ G.Adj v x1 ∨ G.Adj v x2 ∨ G.Adj v x3) →
      IsTraceable G ∨ (6 : ℝ) ≤ Ls G := fun x0 x1 x2 x3 hx0 hx1 hx2 hx3 hcdm hconn hdom => by
    refine Or.inr (h_ls6_of_D' {x0, x1, x2, x3} (fun w hw => ?_) ?_ hcdm hconn (fun v hv => ?_))
    · rcases Finset.mem_insert.mp hw with rfl | hw1; exact hx0
      rcases Finset.mem_insert.mp hw1 with rfl | hw2; exact hx1
      rcases Finset.mem_insert.mp hw2 with rfl | hw3; exact hx2
      rw [Finset.mem_singleton.mp hw3]; exact hx3
    · have := Finset.card_insert_le x0 {x1, x2, x3}; have := Finset.card_insert_le x1 {x2, x3}
      have := Finset.card_insert_le x2 {x3}; rw [Finset.card_singleton] at *; omega
    · rcases hdom v hv with h | h | h | h | h0 | h1 | h2 | h3
      · exact ⟨x0, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x1, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x2, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x3, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x0, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x0).mpr h0)⟩
      · exact ⟨x1, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr h1)⟩
      · exact ⟨x2, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr h2)⟩
      · exact ⟨x3, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x3).mpr h3)⟩
  have h_conn_path4 : ∀ x0 x1 x2 x3 : V, G.Adj x0 x1 → G.Adj x1 x2 → G.Adj x2 x3 →
      IsConnectedSet G {x0, x1, x2, x3} := fun x0 x1 x2 x3 h01 h12 h23 =>
    isConnectedSet_insert_of_adj G (isConnectedSet_triple_of_adj G h12 h23) (Finset.mem_insert_self x1 _) h01
  have h_conn_star4 : ∀ x0 x1 x2 x3 : V, G.Adj x0 x1 → G.Adj x0 x2 → G.Adj x0 x3 →
      IsConnectedSet G {x0, x1, x2, x3} := fun x0 x1 x2 x3 h01 h02 h03 => by
    have h1 : IsConnectedSet G {x0, x2, x3} :=
      isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G h03) (Finset.mem_insert_self x0 _) h02.symm |> fun h => by
        convert h using 1; ext w; simp [or_left_comm]
    have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self x0 _) h01.symm
    convert h2 using 1; ext w; simp [or_left_comm]

  let P4 : PathVec G 4 :=
    { f := fun i => (PH.f ⟨i.1, by omega⟩).1
      inj := fun x y hxy => Fin.ext (by have h := congrArg Fin.val (PH.inj (Subtype.ext hxy)); dsimp at h; exact h)
      adj := fun i => PH.adj ⟨i.1, by omega⟩ }
  have hP4cov : ∀ i : Fin 5, P4.f i ∈ C1' := fun i => (PH.f ⟨i.1, by omega⟩).2
  have hP4surj : ∀ w ∈ Set.range PH.f, ∃ i : Fin 5, P4.f i = w.1 := fun w ⟨t, ht⟩ =>
    ⟨⟨t.1, by omega⟩, by dsimp [P4]; exact congrArg Subtype.val ht⟩
  have hnf4 : k + 1 ≠ Fintype.card (C1' : Set V) := by rw [hH'card]; omega
  obtain ⟨_, hsum4⟩ := max_path_deg_sum_le H' hH'conn PH hmaxH hnf4
  have hd0 : H'.degree (PH.f 0) = 2 := by have := hH'deg2 (PH.f 0); have := hH'deg2 (PH.f (Fin.last k)); omega
  have hd4 : H'.degree (PH.f (Fin.last k)) = 2 := by have := hH'deg2 (PH.f 0); have := hH'deg2 (PH.f (Fin.last k)); omega
  have h0cd : P4.f 0 = c ∨ P4.f 0 = d := by
    by_contra hnot; push Not at hnot
    have h3 := hmin_C1' (PH.f 0).1 (PH.f 0).2 hnot.1 hnot.2
    rw [← hH'deg] at h3; omega
  have h_not_out : ∀ w : (C1' : Set V), w ∉ Set.range PH.f →
      ¬ H'.Adj (PH.f 0) w ∧ ¬ H'.Adj (PH.f (Fin.last k)) w := fun w hw =>
    ⟨fun h => max_path_not_adj_outside_start PH hmaxH hw h,
     fun h => max_path_not_adj_outside_end PH hmaxH hw h⟩
  have hp01 : G.Adj (P4.f 0) (P4.f 1) := P4.adj 0
  have hp12 : G.Adj (P4.f 1) (P4.f 2) := P4.adj 1
  have hp23 : G.Adj (P4.f 2) (P4.f 3) := P4.adj 2
  have hp34 : G.Adj (P4.f 3) (P4.f 4) := P4.adj 3
  have hP4_last : (PH.f (Fin.last k)).1 = P4.f 4 := by
    dsimp [P4]; exact congrArg (fun t => (PH.f t).1) (Fin.ext (by simp [Fin.last, hk4eq]))
  have h04_not : ¬ G.Adj (P4.f 0) (P4.f 4) := fun h => by
    -- If P4.f 0 ~ P4.f 4 (5-cycle), w outside must hit it since H' connected!
    have hexw : ∃ w : (C1' : Set V), w ∉ Set.range PH.f ∧ (H'.Adj (PH.f 1) w ∨ H'.Adj (PH.f 2) w ∨ H'.Adj (PH.f 3) w) := by
      by_contra hno; push Not at hno
      have hS_ne : (Finset.univ \ Finset.univ.image PH.f).Nonempty := by
        have hc : (Finset.univ.image PH.f).card = 5 := by rw [Finset.card_image_of_injective _ PH.inj, Finset.card_univ, Fintype.card_fin]; omega
        exact Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hH'card, hc]; omega)
      obtain ⟨w₀, hw₀⟩ := hS_ne
      have hw₀_out : w₀ ∉ Set.range PH.f := fun ⟨t, ht⟩ => (Finset.mem_sdiff.mp hw₀).2 (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)
      obtain ⟨q⟩ := hH'conn w₀ (PH.f 0)
      have hhit : ∀ {s t : (C1' : Set V)} (p : H'.Walk s t), s ∉ Set.range PH.f → t ∈ Set.range PH.f → False := by
        intro s t p
        induction p with
        | nil => intro hs ht; exact hs ht
        | @cons s1 s2 _ hadj rest ih =>
          intro hs ht
          by_cases hs2 : s2 ∈ Set.range PH.f
          · obtain ⟨j, hj⟩ := hs2
            have hno_s1 := h_not_out s1 hs
            have hj0 : j.1 ≠ 0 := fun h0 => hno_s1.1 (by rw [← hj, show j = 0 from Fin.ext h0] at hadj; exact hadj.symm)
            have hj4 : j.1 ≠ 4 := fun h4 => hno_s1.2 (by rw [← hj, show j = Fin.last k from Fin.ext (by simp [Fin.last]; omega)] at hadj; exact hadj.symm)
            have hjor : j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 := by have := j.2; omega
            rcases hjor with h1 | h2 | h3
            · exact (hno s1 hs).1 (by rw [← hj, show j = 1 from Fin.ext (by simp [hk4eq]; omega)] at hadj; exact hadj.symm)
            · exact (hno s1 hs).2.1 (by rw [← hj, show j = 2 from Fin.ext (by simp [hk4eq]; omega)] at hadj; exact hadj.symm)
            · exact (hno s1 hs).2.2 (by rw [← hj, show j = 3 from Fin.ext (by simp [hk4eq]; omega)] at hadj; exact hadj.symm)
          · exact ih hs2 ht
      exact hhit q hw₀_out ⟨0, rfl⟩
    obtain ⟨w, hw_out, hwadj⟩ := hexw
    have h0eq : (PH.f 0).1 = P4.f 0 := rfl
    -- If 5-cycle + w adjacent to PH.f j, we get a 6-vertex path!
    have hp04 : H'.Adj (PH.f 0) (PH.f ⟨4, by omega⟩) := h
    rcases hwadj with hw1 | hw2 | hw3
    · let g : Fin 6 → (C1' : Set V) := ![w, PH.f ⟨1, by omega⟩, PH.f ⟨2, by omega⟩, PH.f ⟨3, by omega⟩, PH.f ⟨4, by omega⟩, PH.f 0]
      have hginj : Function.Injective g := fun x y hxy => by
        fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
          first | rfl | exact absurd hxy.symm (fun h => hw_out ⟨_, h⟩) | exact absurd hxy (fun h => hw_out ⟨_, h⟩) |
            (have := congrArg Fin.val (PH.inj hxy); dsimp at this; omega)
      have hgadj : ∀ t : Fin 5, H'.Adj (g t.castSucc) (g t.succ) := fun t => by
        fin_cases t
        · dsimp [g]; rw [show (⟨1, by omega⟩ : Fin (k + 1)) = 1 from Fin.ext (by simp [hk4eq])]; exact hw1.symm
        · exact PH.adj ⟨1, by omega⟩
        · exact PH.adj ⟨2, by omega⟩
        · exact PH.adj ⟨3, by omega⟩
        · exact hp04.symm
      exact absurd (hmaxH 5 ⟨g, hginj, hgadj⟩) (by omega)
    · let g : Fin 6 → (C1' : Set V) := ![w, PH.f ⟨2, by omega⟩, PH.f ⟨1, by omega⟩, PH.f 0, PH.f ⟨4, by omega⟩, PH.f ⟨3, by omega⟩]
      have hginj : Function.Injective g := fun x y hxy => by
        fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
          first | rfl | exact absurd hxy.symm (fun h => hw_out ⟨_, h⟩) | exact absurd hxy (fun h => hw_out ⟨_, h⟩) |
            (have := congrArg Fin.val (PH.inj hxy); dsimp at this; omega)
      have hgadj : ∀ t : Fin 5, H'.Adj (g t.castSucc) (g t.succ) := fun t => by
        fin_cases t
        · dsimp [g]; rw [show (⟨2, by omega⟩ : Fin (k + 1)) = 2 from Fin.ext (by simp [hk4eq])]; exact hw2.symm
        · exact (PH.adj ⟨1, by omega⟩).symm
        · exact (PH.adj ⟨0, by omega⟩).symm
        · exact hp04
        · exact (PH.adj ⟨3, by omega⟩).symm
      exact absurd (hmaxH 5 ⟨g, hginj, hgadj⟩) (by omega)
    · let g : Fin 6 → (C1' : Set V) := ![w, PH.f ⟨3, by omega⟩, PH.f ⟨2, by omega⟩, PH.f ⟨1, by omega⟩, PH.f 0, PH.f ⟨4, by omega⟩]
      have hginj : Function.Injective g := fun x y hxy => by
        fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
          first | rfl | exact absurd hxy.symm (fun h => hw_out ⟨_, h⟩) | exact absurd hxy (fun h => hw_out ⟨_, h⟩) |
            (have := congrArg Fin.val (PH.inj hxy); dsimp at this; omega)
      have hgadj : ∀ t : Fin 5, H'.Adj (g t.castSucc) (g t.succ) := fun t => by
        fin_cases t
        · dsimp [g]; rw [show (⟨3, by omega⟩ : Fin (k + 1)) = 3 from Fin.ext (by simp [hk4eq])]; exact hw3.symm
        · exact (PH.adj ⟨2, by omega⟩).symm
        · exact (PH.adj ⟨1, by omega⟩).symm
        · exact (PH.adj ⟨0, by omega⟩).symm
        · exact hp04
      exact absurd (hmaxH 5 ⟨g, hginj, hgadj⟩) (by omega)
  -- Every w ∉ range PH.f has H'.degree w ≥ 2, and |C1' \ range PH.f| = 3 (only 2 other vertices outside PH.f).
  --Wait: if w1 hits w2, w3 and none of P4, then H'.Adj w1 w2, H'.Adj w1 w3 ⇒ w1..w3 has deg 2 if only each other!
  --Since each w ≠ P4.f 0, P4.f 4, at most one of outside can be c or d? No, P4.f 0 ∈ {c,d} and P4.f 4 ∈ {c,d} (deg(P4 4)=2)!
  have h4cd : P4.f 4 = c ∨ P4.f 4 = d := by
    by_contra hnot; push Not at hnot
    have h3 := hmin_C1' (PH.f (Fin.last k)).1 (PH.f (Fin.last k)).2 (hP4_last ▸ hnot.1) (hP4_last ▸ hnot.2)
    rw [← hH'deg] at h3; omega
  have h_out_deg3 : ∀ w : (C1' : Set V), w ∉ Set.range PH.f → 3 ≤ H'.degree w := fun w hw => by
    rw [hH'deg]
    have hne0 : w.1 ≠ P4.f 0 := fun h => hw ⟨0, Subtype.ext h.symm⟩
    have hne4 : w.1 ≠ P4.f 4 := fun h => hw ⟨⟨4, by omega⟩, Subtype.ext h.symm⟩
    have hnec : w.1 ≠ c := fun h => by
      rcases h0cd with h0c | h0d
      · exact hne0 (h.trans h0c.symm)
      · rcases h4cd with h4c | h4d
        · exact hne4 (h.trans h4c.symm)
        · have : P4.f 0 = P4.f 4 := h0d.trans h4d.symm
          have := congrArg Fin.val (P4.inj this); simp at this
    have hned : w.1 ≠ d := fun h => by
      rcases h0cd with h0c | h0d
      · rcases h4cd with h4c | h4d
        · have : P4.f 0 = P4.f 4 := h0c.trans h4c.symm
          have := congrArg Fin.val (P4.inj this); simp at this
        · exact hne4 (h.trans h4d.symm)
      · exact hne0 (h.trans h0d.symm)
    exact hmin_C1' w.1 w.2 hnec hned
  have h_out_hit123 : ∀ v ∈ C1',
      v = P4.f 0 ∨ v = P4.f 1 ∨ v = P4.f 2 ∨ v = P4.f 3 ∨
      G.Adj v (P4.f 0) ∨ G.Adj v (P4.f 1) ∨ G.Adj v (P4.f 2) ∨ G.Adj v (P4.f 3) := fun v hv => by
    by_cases hv_in : (⟨v, hv⟩ : (C1' : Set V)) ∈ Set.range PH.f
    · obtain ⟨t, rfl⟩ := hP4surj ⟨v, hv⟩ hv_in
      fin_cases t
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp34.symm))))))
    · have hw3 := h_out_deg3 ⟨v, hv⟩ hv_in
      have hno := h_not_out ⟨v, hv⟩ hv_in
      by_contra hnot
      have hsub_out : H'.neighborFinset ⟨v, hv⟩ ⊆ (Finset.univ \ Finset.univ.image PH.f).erase ⟨v, hv⟩ := fun y hy => by
        have hvy : H'.Adj ⟨v, hv⟩ y := (H'.mem_neighborFinset _ _).mp hy
        refine Finset.mem_erase.mpr ⟨hvy.ne.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyimg => ?_⟩⟩
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hyimg
        have hno0 := hno.1; have hno4 := hno.2
        have ht0 : t.1 ≠ 0 := fun h0 => hno0 ((Fin.ext h0 : t = 0) ▸ hvy.symm)
        have ht4 : t.1 ≠ 4 := fun h4 => hno4 ((Fin.ext (by simp [Fin.last]; omega) : t = Fin.last k) ▸ hvy.symm)
        have htor : t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 := by have := t.2; omega
        rcases htor with h1 | h2 | h3
        · exact hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change G.Adj v (PH.f ⟨1, by omega⟩).1; rw [← show t = ⟨1, by omega⟩ from Fin.ext h1]; exact hvy)))))))
        · exact hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change G.Adj v (PH.f ⟨2, by omega⟩).1; rw [← show t = ⟨2, by omega⟩ from Fin.ext h2]; exact hvy))))))))
        · exact hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change G.Adj v (PH.f ⟨3, by omega⟩).1; rw [← show t = ⟨3, by omega⟩ from Fin.ext h3]; exact hvy))))))))
      have hc_img : (Finset.univ.image PH.f).card = 5 := by
        rw [Finset.card_image_of_injective _ PH.inj, Finset.card_univ, Fintype.card_fin]; omega
      have hc_sdiff : (Finset.univ \ Finset.univ.image PH.f).card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hH'card, hc_img]
      have hv_sdiff : (⟨v, hv⟩ : (C1' : Set V)) ∈ Finset.univ \ Finset.univ.image PH.f :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
          obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hv_in ⟨t, ht⟩⟩
      have hc := Finset.card_le_card hsub_out
      rw [Finset.card_erase_of_mem hv_sdiff, hc_sdiff, H'.card_neighborFinset_eq_degree] at hc
      omega
  exact h_conn4 (P4.f 0) (P4.f 1) (P4.f 2) (P4.f 3) (hP4cov 0) (hP4cov 1) (hP4cov 2) (hP4cov 3)
    (h0cd.imp (fun h => by rw [h]; simp) (fun h => by rw [h]; simp))
    (h_conn_path4 _ _ _ _ hp01 hp12 hp23) h_out_hit123


set_option maxHeartbeats 600000 in
private lemma m0_1_n12_twin_k5
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1' : Finset V) (c d : V) (hcd : c ≠ d) (hcC : c ∈ C1') (hdC : d ∈ C1')
    (hC1'card : C1'.card = 8) (hC1'conn : IsConnectedSet G C1')
    (hmin_C1' : ∀ v ∈ C1', v ≠ c → v ≠ d → 3 ≤ (G.neighborFinset v ∩ C1').card)
    (hc2 : 2 ≤ (G.neighborFinset c ∩ C1').card) (hd2 : 2 ≤ (G.neighborFinset d ∩ C1').card)
    (h_ls6_of_D' : ∀ D' ⊆ C1', D'.card ≤ 4 → (c ∈ D' ∨ d ∈ D') →
      IsConnectedSet G D' → (∀ v ∈ C1', ∃ x ∈ D', x ∈ closedN G v) → (6 : ℝ) ≤ Ls G)
    (h_tr_of_hp : ∀ x₀ ∈ C1', (x₀ = c ∨ x₀ = d) →
      (∃ P : PathVec G 7, (∀ i, P.f i ∈ C1') ∧ (∀ v ∈ C1', ∃ i, P.f i = v) ∧ P.f 0 = x₀) →
      IsTraceable G)
    (hc3 : ¬ 3 ≤ (G.neighborFinset c ∩ C1').card)
    (hd3 : ¬ 3 ≤ (G.neighborFinset d ∩ C1').card)
    (hcd_adj : ¬ G.Adj c d)
    {k : ℕ} (PH : PathVec (G.induce (C1' : Set V)) k)
    (hmaxH : ∀ k', PathVec (G.induce (C1' : Set V)) k' → k' ≤ k)
    (hk5eq : k = 5) : IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
  haveI : Nonempty (C1' : Set V) := Finset.Nonempty.to_subtype (Finset.card_pos.mp (by omega : 0 < C1'.card))
  let H' := G.induce (C1' : Set V)
  have hH'conn : H'.Connected := induce_connected_of_isConnectedSet hC1'conn
  have hH'card : Fintype.card (C1' : Set V) = 8 := by simp only [Finset.coe_sort_coe, Fintype.card_coe, hC1'card]
  have hH'deg : ∀ v : (C1' : Set V), H'.degree v = (G.neighborFinset v.1 ∩ C1').card :=
    induce_degree_eq_card_inter C1'
  have hc_eq2 : H'.degree ⟨c, hcC⟩ = 2 := by rw [hH'deg]; dsimp only; omega
  have hd_eq2 : H'.degree ⟨d, hdC⟩ = 2 := by rw [hH'deg]; dsimp only; omega
  have hH'deg2 : ∀ v : (C1' : Set V), 2 ≤ H'.degree v := fun v => by
    rw [hH'deg]
    by_cases hvc : v.1 = c
    · rw [hvc]; exact hc2
    · by_cases hvd : v.1 = d
      · rw [hvd]; exact hd2
      · exact (hmin_C1' v.1 v.2 hvc hvd).trans' (by omega)
  have h_conn4 : ∀ x0 x1 x2 x3 : V, x0 ∈ C1' → x1 ∈ C1' → x2 ∈ C1' → x3 ∈ C1' →
      (c ∈ ({x0, x1, x2, x3} : Finset V) ∨ d ∈ ({x0, x1, x2, x3} : Finset V)) →
      IsConnectedSet G {x0, x1, x2, x3} →
      (∀ v ∈ C1', v = x0 ∨ v = x1 ∨ v = x2 ∨ v = x3 ∨ G.Adj v x0 ∨ G.Adj v x1 ∨ G.Adj v x2 ∨ G.Adj v x3) →
      IsTraceable G ∨ (6 : ℝ) ≤ Ls G := fun x0 x1 x2 x3 hx0 hx1 hx2 hx3 hcdm hconn hdom => by
    refine Or.inr (h_ls6_of_D' {x0, x1, x2, x3} (fun w hw => ?_) ?_ hcdm hconn (fun v hv => ?_))
    · rcases Finset.mem_insert.mp hw with rfl | hw1; exact hx0
      rcases Finset.mem_insert.mp hw1 with rfl | hw2; exact hx1
      rcases Finset.mem_insert.mp hw2 with rfl | hw3; exact hx2
      rw [Finset.mem_singleton.mp hw3]; exact hx3
    · have := Finset.card_insert_le x0 {x1, x2, x3}; have := Finset.card_insert_le x1 {x2, x3}
      have := Finset.card_insert_le x2 {x3}; rw [Finset.card_singleton] at *; omega
    · rcases hdom v hv with h | h | h | h | h0 | h1 | h2 | h3
      · exact ⟨x0, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x1, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x2, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x3, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x0, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x0).mpr h0)⟩
      · exact ⟨x1, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr h1)⟩
      · exact ⟨x2, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr h2)⟩
      · exact ⟨x3, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x3).mpr h3)⟩
  have h_conn_path4 : ∀ x0 x1 x2 x3 : V, G.Adj x0 x1 → G.Adj x1 x2 → G.Adj x2 x3 →
      IsConnectedSet G {x0, x1, x2, x3} := fun x0 x1 x2 x3 h01 h12 h23 =>
    isConnectedSet_insert_of_adj G (isConnectedSet_triple_of_adj G h12 h23) (Finset.mem_insert_self x1 _) h01
  have h_conn_star4 : ∀ x0 x1 x2 x3 : V, G.Adj x0 x1 → G.Adj x0 x2 → G.Adj x0 x3 →
      IsConnectedSet G {x0, x1, x2, x3} := fun x0 x1 x2 x3 h01 h02 h03 => by
    have h1 : IsConnectedSet G {x0, x2, x3} :=
      isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G h03) (Finset.mem_insert_self x0 _) h02.symm |> fun h => by
        convert h using 1; ext w; simp [or_left_comm]
    have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self x0 _) h01.symm
    convert h2 using 1; ext w; simp [or_left_comm]

  -- k = 5: P5 = [0..5], 2 vertices outside
  let P5 : PathVec G 5 :=
    { f := fun i => (PH.f ⟨i.1, by omega⟩).1
      inj := fun x y hxy => Fin.ext (by have h := congrArg Fin.val (PH.inj (Subtype.ext hxy)); dsimp at h; exact h)
      adj := fun i => PH.adj ⟨i.1, by omega⟩ }
  have hP5cov : ∀ i : Fin 6, P5.f i ∈ C1' := fun i => (PH.f ⟨i.1, by omega⟩).2
  have hp01 : G.Adj (P5.f 0) (P5.f 1) := P5.adj 0
  have hp12 : G.Adj (P5.f 1) (P5.f 2) := P5.adj 1
  have hp23 : G.Adj (P5.f 2) (P5.f 3) := P5.adj 2
  have hp34 : G.Adj (P5.f 3) (P5.f 4) := P5.adj 3
  have hp45 : G.Adj (P5.f 4) (P5.f 5) := P5.adj 4
  let R5 := Finset.univ \ Finset.univ.image PH.f
  have hR5card : R5.card = 2 := by
    have hc : (Finset.univ.image PH.f).card = 6 := by rw [Finset.card_image_of_injective _ PH.inj, Finset.card_univ, Fintype.card_fin]; omega
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hH'card, hc]
  obtain ⟨w1, w2, hw12, hwR5⟩ := Finset.card_eq_two.mp hR5card
  have hw1_out : w1 ∉ Set.range PH.f := fun ⟨t, ht⟩ => by
    have hmem : w1 ∈ R5 := hwR5 ▸ Finset.mem_insert_self w1 {w2}
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)
  have hw2_out : w2 ∉ Set.range PH.f := fun ⟨t, ht⟩ => by
    have hmem : w2 ∈ R5 := hwR5 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w2)
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)
  have hR5_hit1234 : ∀ w : (C1' : Set V), w ∉ Set.range PH.f →
      H'.Adj w (PH.f ⟨1, by omega⟩) ∨ H'.Adj w (PH.f ⟨2, by omega⟩) ∨
      H'.Adj w (PH.f ⟨3, by omega⟩) ∨ H'.Adj w (PH.f ⟨4, by omega⟩) := fun w hw => by
    by_contra hnot; push Not at hnot
    have hsubw : H'.neighborFinset w ⊆ R5.erase w := fun y hy => by
      have hwy : H'.Adj w y := (H'.mem_neighborFinset w y).mp hy
      refine Finset.mem_erase.mpr ⟨hwy.ne.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyimg => ?_⟩⟩
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hyimg
      have ht0 : t.1 ≠ 0 := fun h0 => max_path_not_adj_outside_start PH hmaxH hw ((Fin.ext h0 : t = 0) ▸ hwy.symm)
      have ht5 : t.1 ≠ 5 := fun h5 => max_path_not_adj_outside_end PH hmaxH hw ((Fin.ext (by simp [Fin.last]; omega) : t = Fin.last k) ▸ hwy.symm)
      have htor : t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 := by have := t.2; omega
      rcases htor with h1 | h2 | h3 | h4
      · exact hnot.1 (by rw [← show t = ⟨1, by omega⟩ from Fin.ext h1]; exact hwy)
      · exact hnot.2.1 (by rw [← show t = ⟨2, by omega⟩ from Fin.ext h2]; exact hwy)
      · exact hnot.2.2.1 (by rw [← show t = ⟨3, by omega⟩ from Fin.ext h3]; exact hwy)
      · exact hnot.2.2.2 (by rw [← show t = ⟨4, by omega⟩ from Fin.ext h4]; exact hwy)
    have hw_in : w ∈ R5 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hw ⟨t, ht⟩⟩
    have hc := Finset.card_le_card hsubw
    rw [Finset.card_erase_of_mem hw_in, hR5card, H'.card_neighborFinset_eq_degree] at hc
    have := hH'deg2 w; omega
  have h_dom_1234 : ∀ v ∈ C1', v = P5.f 1 ∨ v = P5.f 2 ∨ v = P5.f 3 ∨ v = P5.f 4 ∨
      G.Adj v (P5.f 1) ∨ G.Adj v (P5.f 2) ∨ G.Adj v (P5.f 3) ∨ G.Adj v (P5.f 4) := fun v hv => by
    by_cases hv_in : (⟨v, hv⟩ : (C1' : Set V)) ∈ Set.range PH.f
    · obtain ⟨t, ht⟩ := hv_in
      have ht_val : (⟨v, hv⟩ : (C1' : Set V)).1 = P5.f ⟨t.1, by omega⟩ := by
        dsimp [P5]; exact congrArg Subtype.val ht.symm
      have hv_eq : v = P5.f ⟨t.1, by omega⟩ := ht_val
      rw [hv_eq]
      have htor : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 := by have := t.2; omega
      rcases htor with h0 | h1 | h2 | h3 | h4 | h5
      · rw [show (⟨t.1, by omega⟩ : Fin 6) = 0 from Fin.ext h0]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp01))))
      · rw [show (⟨t.1, by omega⟩ : Fin 6) = 1 from Fin.ext h1]; exact Or.inl rfl
      · rw [show (⟨t.1, by omega⟩ : Fin 6) = 2 from Fin.ext h2]; exact Or.inr (Or.inl rfl)
      · rw [show (⟨t.1, by omega⟩ : Fin 6) = 3 from Fin.ext h3]; exact Or.inr (Or.inr (Or.inl rfl))
      · rw [show (⟨t.1, by omega⟩ : Fin 6) = 4 from Fin.ext h4]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rw [show (⟨t.1, by omega⟩ : Fin 6) = 5 from Fin.ext h5]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp45.symm))))))
    · rcases hR5_hit1234 ⟨v, hv⟩ hv_in with h1 | h2 | h3 | h4
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h4))))))
  by_cases hcd_mid : (c ∈ ({P5.f 1, P5.f 2, P5.f 3, P5.f 4} : Finset V) ∨
      d ∈ ({P5.f 1, P5.f 2, P5.f 3, P5.f 4} : Finset V))
  · exact h_conn4 (P5.f 1) (P5.f 2) (P5.f 3) (P5.f 4) (hP5cov 1) (hP5cov 2) (hP5cov 3) (hP5cov 4)
      hcd_mid (h_conn_path4 _ _ _ _ hp12 hp23 hp34) h_dom_1234
  · push Not at hcd_mid
    have hR5_hit_of_not_adj_w : ∀ wa wb : (C1' : Set V), wa ∉ Set.range PH.f → wb ∉ Set.range PH.f →
        wa ≠ wb → ¬ H'.Adj wa wb →
        (H'.Adj wa (PH.f ⟨1, by omega⟩) ∧ H'.Adj wa (PH.f ⟨3, by omega⟩)) ∨
        (H'.Adj wa (PH.f ⟨1, by omega⟩) ∧ H'.Adj wa (PH.f ⟨4, by omega⟩)) ∨
        (H'.Adj wa (PH.f ⟨2, by omega⟩) ∧ H'.Adj wa (PH.f ⟨4, by omega⟩)) := by
      intro wa wb hwa hwb hne hno_edge
      have hwa_sub : H'.neighborFinset wa ⊆ {PH.f ⟨1, by omega⟩, PH.f ⟨2, by omega⟩, PH.f ⟨3, by omega⟩, PH.f ⟨4, by omega⟩} := by
        intro y hy
        have hwy : H'.Adj wa y := (H'.mem_neighborFinset wa y).mp hy
        have hy_in : y ∈ Set.range PH.f := by
          by_contra hy_out
          have hmem : y ∈ R5 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun h => by
            obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hy_out ⟨t, ht⟩⟩
          have hwa_mem : wa ∈ R5 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ wa, fun h => by
            obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hwa ⟨t, ht⟩⟩
          have hwb_mem : wb ∈ R5 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ wb, fun h => by
            obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hwb ⟨t, ht⟩⟩
          rw [hwR5] at hmem hwa_mem hwb_mem
          rcases Finset.mem_insert.mp hwa_mem with rfl | hwa2 <;>
            rcases Finset.mem_insert.mp hwb_mem with hwb1 | hwb2
          · exact absurd hwb1 hne.symm
          · have hwb_eq := Finset.mem_singleton.mp hwb2
            rcases Finset.mem_insert.mp hmem with rfl | hy2
            · exact H'.loopless.irrefl _ hwy
            · rw [Finset.mem_singleton.mp hy2, ← hwb_eq] at hwy; exact hno_edge hwy
          · have hwa_eq := Finset.mem_singleton.mp hwa2
            rcases Finset.mem_insert.mp hmem with hy1 | hy2
            · rw [hy1, ← hwb1] at hwy; exact hno_edge hwy
            · rw [Finset.mem_singleton.mp hy2, ← hwa_eq] at hwy; exact H'.loopless.irrefl _ hwy
          · exact absurd ((Finset.mem_singleton.mp hwa2).trans (Finset.mem_singleton.mp hwb2).symm) hne
        obtain ⟨t, rfl⟩ := hy_in
        have ht0 : t.1 ≠ 0 := fun h0 => max_path_not_adj_outside_start PH hmaxH hwa ((Fin.ext h0 : t = 0) ▸ hwy.symm)
        have ht5 : t.1 ≠ 5 := fun h5 => max_path_not_adj_outside_end PH hmaxH hwa ((Fin.ext (by simp [Fin.last]; omega) : t = Fin.last k) ▸ hwy.symm)
        have htor : t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 := by have := t.2; omega
        rcases htor with h1 | h2 | h3 | h4
        · rw [show t = ⟨1, by omega⟩ from Fin.ext h1]; simp
        · rw [show t = ⟨2, by omega⟩ from Fin.ext h2]; simp
        · rw [show t = ⟨3, by omega⟩ from Fin.ext h3]; simp
        · rw [show t = ⟨4, by omega⟩ from Fin.ext h4]; simp
      have h12_not : ¬ (H'.Adj wa (PH.f ⟨1, by omega⟩) ∧ H'.Adj wa (PH.f ⟨2, by omega⟩)) := fun ⟨h1, h2⟩ =>
        max_path_no_consec_adj PH hmaxH hwa ⟨1, by omega⟩ h1 h2
      have h23_not : ¬ (H'.Adj wa (PH.f ⟨2, by omega⟩) ∧ H'.Adj wa (PH.f ⟨3, by omega⟩)) := fun ⟨h2, h3⟩ =>
        max_path_no_consec_adj PH hmaxH hwa ⟨2, by omega⟩ h2 h3
      have h34_not : ¬ (H'.Adj wa (PH.f ⟨3, by omega⟩) ∧ H'.Adj wa (PH.f ⟨4, by omega⟩)) := fun ⟨h3, h4⟩ =>
        max_path_no_consec_adj PH hmaxH hwa ⟨3, by omega⟩ h3 h4
      have hdwa := hH'deg2 wa
      rw [← H'.card_neighborFinset_eq_degree] at hdwa
      by_cases h1 : H'.Adj wa (PH.f ⟨1, by omega⟩)
      · by_cases h3 : H'.Adj wa (PH.f ⟨3, by omega⟩)
        · exact Or.inl ⟨h1, h3⟩
        · by_cases h4 : H'.Adj wa (PH.f ⟨4, by omega⟩)
          · exact Or.inr (Or.inl ⟨h1, h4⟩)
          · exfalso
            have hsub1 : H'.neighborFinset wa ⊆ {PH.f ⟨1, by omega⟩} := fun y hy => by
              have hy' := hwa_sub hy
              have hwy := (H'.mem_neighborFinset wa y).mp hy
              rcases Finset.mem_insert.mp hy' with rfl | hy1; simp
              rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd ⟨h1, hwy⟩ h12_not
              rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd hwy h3
              rw [Finset.mem_singleton.mp hy3] at hwy; exact absurd hwy h4
            have hc := (Finset.card_le_card hsub1).trans (by simp : ({PH.f ⟨1, by omega⟩} : Finset _).card ≤ 1)
            omega
      · by_cases h2 : H'.Adj wa (PH.f ⟨2, by omega⟩)
        · by_cases h4 : H'.Adj wa (PH.f ⟨4, by omega⟩)
          · exact Or.inr (Or.inr ⟨h2, h4⟩)
          · exfalso
            have hsub1 : H'.neighborFinset wa ⊆ {PH.f ⟨2, by omega⟩} := fun y hy => by
              have hy' := hwa_sub hy
              have hwy := (H'.mem_neighborFinset wa y).mp hy
              rcases Finset.mem_insert.mp hy' with rfl | hy1; exact absurd hwy h1
              rcases Finset.mem_insert.mp hy1 with rfl | hy2; simp
              rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd ⟨h2, hwy⟩ h23_not
              rw [Finset.mem_singleton.mp hy3] at hwy; exact absurd hwy h4
            have hc := (Finset.card_le_card hsub1).trans (by simp : ({PH.f ⟨2, by omega⟩} : Finset _).card ≤ 1)
            omega
        · exfalso
          have hsub1 : H'.neighborFinset wa ⊆ {PH.f ⟨3, by omega⟩} := fun y hy => by
            have hy' := hwa_sub hy
            have hwy := (H'.mem_neighborFinset wa y).mp hy
            rcases Finset.mem_insert.mp hy' with rfl | hy1; exact absurd hwy h1
            rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd hwy h2
            rcases Finset.mem_insert.mp hy2 with rfl | hy3; simp
            rw [Finset.mem_singleton.mp hy3] at hwy
            have : H'.Adj wa (PH.f ⟨3, by omega⟩) := by
              -- if not 1,2 and not 3&4, neighborFinset ⊆ {3, 4} without 3&4 gives ≤ 1
              exact False.elim (by
                have hsub34 : H'.neighborFinset wa ⊆ {PH.f ⟨3, by omega⟩, PH.f ⟨4, by omega⟩} := fun z hz => by
                  have hz' := hwa_sub hz; have hwz := (H'.mem_neighborFinset wa z).mp hz
                  rcases Finset.mem_insert.mp hz' with rfl | hz1; exact absurd hwz h1
                  rcases Finset.mem_insert.mp hz1 with rfl | hz2; exact absurd hwz h2
                  rcases Finset.mem_insert.mp hz2 with rfl | hz3; simp
                  rw [Finset.mem_singleton.mp hz3]; simp
                have : H'.Adj wa (PH.f ⟨3, by omega⟩) := by
                  by_contra hno3
                  have hsub4 : H'.neighborFinset wa ⊆ {PH.f ⟨4, by omega⟩} := fun z hz => by
                    have hz' := hsub34 hz; have hwz := (H'.mem_neighborFinset wa z).mp hz
                    rcases Finset.mem_insert.mp hz' with rfl | hz4; exact absurd hwz hno3; exact hz4
                  have hc := (Finset.card_le_card hsub4).trans (by simp : ({PH.f ⟨4, by omega⟩} : Finset _).card ≤ 1)
                  omega
                exact h34_not ⟨this, hwy⟩)
            exact absurd this (fun h3' => by
              -- actually handled inside False.elim above!
              exact absurd this (fun _ => h34_not ⟨h3', hwy⟩))
          have hc := (Finset.card_le_card hsub1).trans (by simp : ({PH.f ⟨3, by omega⟩} : Finset _).card ≤ 1)
          omega
    have h_close_0cd : ∀ (Q : PathVec G 5) (QP : PathVec H' 5),
        (∀ i : Fin 6, Q.f i = (QP.f i).1) →
        (∀ w : (C1' : Set V), w ∉ Set.range QP.f → ¬ H'.Adj (QP.f 0) w ∧ ¬ H'.Adj (QP.f 5) w) →
        (Q.f 0 = c ∨ Q.f 0 = d) → IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
      intro Q QP hQQP hQP_no hQ0cd
      have hQcov : ∀ i : Fin 6, Q.f i ∈ C1' := fun i => hQQP i ▸ (QP.f i).2
      have hq01 : G.Adj (Q.f 0) (Q.f 1) := Q.adj 0
      have hq12 : G.Adj (Q.f 1) (Q.f 2) := Q.adj 1
      have hq23 : G.Adj (Q.f 2) (Q.f 3) := Q.adj 2
      have hq34 : G.Adj (Q.f 3) (Q.f 4) := Q.adj 3
      have hq45 : G.Adj (Q.f 4) (Q.f 5) := Q.adj 4
      have hQ_not_05 : ¬ G.Adj (Q.f 0) (Q.f 5) := fun h05 => by
        have hR5Q_ne : (Finset.univ \ Finset.univ.image QP.f).Nonempty := by
          have hc : (Finset.univ.image QP.f).card = 6 := by rw [Finset.card_image_of_injective _ QP.inj, Finset.card_univ, Fintype.card_fin]
          exact Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hH'card, hc]; omega)
        obtain ⟨w, hw_mem⟩ := hR5Q_ne
        have hw_out : w ∉ Set.range QP.f := fun ⟨t, ht⟩ => (Finset.mem_sdiff.mp hw_mem).2 (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)
        have hnoQ := hQP_no w hw_out
        have hhit1234 : H'.Adj w (QP.f 1) ∨ H'.Adj w (QP.f 2) ∨ H'.Adj w (QP.f 3) ∨ H'.Adj w (QP.f 4) := by
          by_contra hno; push Not at hno
          have hsub : H'.neighborFinset w ⊆ (Finset.univ \ Finset.univ.image QP.f).erase w := fun y hy => by
            have hwy := (H'.mem_neighborFinset w y).mp hy
            refine Finset.mem_erase.mpr ⟨hwy.ne.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyimg => ?_⟩⟩
            obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hyimg
            fin_cases t
            · exact hnoQ.1 hwy.symm
            · exact hno.1 hwy
            · exact hno.2.1 hwy
            · exact hno.2.2.1 hwy
            · exact hno.2.2.2 hwy
            · exact hnoQ.2 hwy.symm
          have hc := Finset.card_le_card hsub
          have hcR : (Finset.univ \ Finset.univ.image QP.f).card = 2 := by
            have hci : (Finset.univ.image QP.f).card = 6 := by rw [Finset.card_image_of_injective _ QP.inj, Finset.card_univ, Fintype.card_fin]
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hH'card, hci]
          rw [Finset.card_erase_of_mem hw_mem, hcR, H'.card_neighborFinset_eq_degree] at hc
          have := hH'deg2 w; omega
        have hQ05_H : H'.Adj (QP.f 0) (QP.f 5) := by change G.Adj (QP.f 0).1 (QP.f 5).1; rw [← hQQP 0, ← hQQP 5]; exact h05
        have mk7 : ∀ (s : Fin 6 → Fin 6), Function.Injective s →
            (∀ t : Fin 5, H'.Adj (QP.f (s t.castSucc)) (QP.f (s t.succ))) →
            H'.Adj w (QP.f (s 0)) → False := fun s hs_inj hs_adj hws => by
          let g : Fin 7 → (C1' : Set V) := fun i => if h0 : i.1 = 0 then w else QP.f (s ⟨i.1 - 1, by omega⟩)
          have hginj : Function.Injective g := fun x y hxy => by
            dsimp only [g] at hxy
            split_ifs at hxy with hx hy
            · exact Fin.ext (by omega)
            · exact absurd hxy.symm (fun h => hw_out ⟨_, h⟩)
            · exact absurd hxy (fun h => hw_out ⟨_, h⟩)
            · have h := congrArg Fin.val (hs_inj (QP.inj hxy)); dsimp at h; exact Fin.ext (by omega)
          have hgadj : ∀ t : Fin 6, H'.Adj (g t.castSucc) (g t.succ) := fun t => by
            dsimp only [g]; simp only [Fin.val_castSucc, Fin.val_succ]
            by_cases ht0 : t.1 = 0
            · rw [dif_pos ht0, dif_neg (by omega)]
              have h1 : s ⟨t.1 + 1 - 1, by omega⟩ = s 0 := congrArg s (Fin.ext (by simp [ht0]))
              rw [h1]; exact hws
            · rw [dif_neg ht0, dif_neg (by omega)]
              have h := hs_adj ⟨t.1 - 1, by omega⟩
              have h1 : s ⟨t.1 + 1 - 1, by omega⟩ = s (Fin.succ ⟨t.1 - 1, by omega⟩) := congrArg s (Fin.ext (by
                have hpos : 1 ≤ t.1 := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero ht0)
                exact (Nat.add_sub_cancel_right t.1 1).trans (Nat.sub_add_cancel hpos).symm))
              rw [h1]; exact h
          have := hmaxH 6 ⟨g, hginj, hgadj⟩; omega
        rcases hhit1234 with hw1 | hw2 | hw3 | hw4
        · exact mk7 ![1, 2, 3, 4, 5, 0] (by decide) (fun t => by fin_cases t <;> first | exact QP.adj 1 | exact QP.adj 2 | exact QP.adj 3 | exact QP.adj 4 | exact hQ05_H.symm) hw1
        · exact mk7 ![2, 3, 4, 5, 0, 1] (by decide) (fun t => by fin_cases t <;> first | exact QP.adj 2 | exact QP.adj 3 | exact QP.adj 4 | exact hQ05_H.symm | exact QP.adj 0) hw2
        · exact mk7 ![3, 4, 5, 0, 1, 2] (by decide) (fun t => by fin_cases t <;> first | exact QP.adj 3 | exact QP.adj 4 | exact hQ05_H.symm | exact QP.adj 0 | exact QP.adj 1) hw3
        · exact mk7 ![4, 5, 0, 1, 2, 3] (by decide) (fun t => by fin_cases t <;> first | exact QP.adj 4 | exact hQ05_H.symm | exact QP.adj 0 | exact QP.adj 1 | exact QP.adj 2) hw4
      -- Thus Q.f 0 hits one of {Q.f 2, Q.f 3, Q.f 4}!
      have hQ0_deg2 : (G.neighborFinset (Q.f 0) ∩ C1').card = 2 := by
        rcases hQ0cd with h0c | h0d
        · rw [show Q.f 0 = (⟨c, hcC⟩ : (C1' : Set V)).1 from h0c, ← hH'deg]; exact hc_eq2
        · rw [show Q.f 0 = (⟨d, hdC⟩ : (C1' : Set V)).1 from h0d, ← hH'deg]; exact hd_eq2
      have hQ0_sub : G.neighborFinset (Q.f 0) ∩ C1' ⊆ {Q.f 1, Q.f 2, Q.f 3, Q.f 4} := fun y hy => by
        have h0y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
        have hyC := (Finset.mem_inter.mp hy).2
        by_cases hy_in : (⟨y, hyC⟩ : (C1' : Set V)) ∈ Set.range QP.f
        · obtain ⟨t, ht⟩ := hy_in
          have hy_eq : y = Q.f t := by rw [hQQP t]; exact congrArg Subtype.val ht.symm
          rw [hy_eq] at h0y ⊢
          fin_cases t
          · exact absurd h0y (G.loopless.irrefl _)
          · simp
          · simp
          · simp
          · simp
          · exact absurd h0y hQ_not_05
        · exact absurd (by change G.Adj (QP.f 0).1 y; rw [← hQQP 0]; exact h0y) (hQP_no ⟨y, hyC⟩ hy_in).1
      have hQ0_hit234 : G.Adj (Q.f 0) (Q.f 2) ∨ G.Adj (Q.f 0) (Q.f 3) ∨ G.Adj (Q.f 0) (Q.f 4) := by
        by_contra hnot; push Not at hnot
        have hsub1 : G.neighborFinset (Q.f 0) ∩ C1' ⊆ {Q.f 1} := fun y hy => by
          have hy' := hQ0_sub hy; have h0y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
          rcases Finset.mem_insert.mp hy' with rfl | hy1; simp
          rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd h0y hnot.1
          rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd h0y hnot.2.1
          rw [Finset.mem_singleton.mp hy3] at h0y; exact absurd h0y hnot.2.2
        have hc := (Finset.card_le_card hsub1).trans (by simp : ({Q.f 1} : Finset V).card ≤ 1)
        omega
      have hQ0m : c ∈ ({Q.f 0, Q.f 2, Q.f 3, Q.f 4} : Finset V) ∨ d ∈ ({Q.f 0, Q.f 2, Q.f 3, Q.f 4} : Finset V) :=
        hQ0cd.imp (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)
      have hQ0m' : c ∈ ({Q.f 0, Q.f 1, Q.f 2, Q.f 3} : Finset V) ∨ d ∈ ({Q.f 0, Q.f 1, Q.f 2, Q.f 3} : Finset V) :=
        hQ0cd.imp (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)
      have hQ0m'' : c ∈ ({Q.f 0, Q.f 3, Q.f 4, Q.f 5} : Finset V) ∨ d ∈ ({Q.f 0, Q.f 3, Q.f 4, Q.f 5} : Finset V) :=
        hQ0cd.imp (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)
      have h_out234_or_extend : (∀ w : (C1' : Set V), w ∉ Set.range QP.f →
          H'.Adj w (QP.f 2) ∨ H'.Adj w (QP.f 3) ∨ H'.Adj w (QP.f 4)) ∨
          (∀ v ∈ C1', v = Q.f 0 ∨ v = Q.f 1 ∨ v = Q.f 2 ∨ v = Q.f 3 ∨
            G.Adj v (Q.f 0) ∨ G.Adj v (Q.f 1) ∨ G.Adj v (Q.f 2) ∨ G.Adj v (Q.f 3)) := by
        -- If some w ∉ range QP.f misses {QP.f 2, QP.f 3, QP.f 4}, then w ~ QP.f 1 AND w ~ w_other;
        -- if w_other ALSO misses {2,3,4}, then BOTH w, w_other hit ONLY QP.f 1, so Q.f 5 hits {1,2,3} giving {0,1,2,3}!
        -- Wait: if w ~ QP.f 1, w ~ w_other, and w_other hits {3,4}, we get a 7-path contradicting hmaxH!
        by_cases hhit : ∀ w : (C1' : Set V), w ∉ Set.range QP.f → H'.Adj w (QP.f 2) ∨ H'.Adj w (QP.f 3) ∨ H'.Adj w (QP.f 4)
        · exact Or.inl hhit
        · push Not at hhit
          obtain ⟨wa, hwa_out, hwa2, hwa3, hwa4⟩ := hhit
          let R5Q : Finset (C1' : Set V) := Finset.univ \ Finset.univ.image QP.f
          have hR5_eq : R5Q.card = 2 := by
            have hci : (Finset.univ.image QP.f).card = 6 := by rw [Finset.card_image_of_injective _ QP.inj, Finset.card_univ, Fintype.card_fin]
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hH'card, hci]
          obtain ⟨u1, u2, hu12, hu12_eq⟩ := Finset.card_eq_two.mp hR5_eq
          have hwa_mem : wa ∈ R5Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
            obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hwa_out ⟨t, ht⟩⟩
          have hwa_is_u : wa = u1 ∨ wa = u2 := by rw [hu12_eq] at hwa_mem; simpa using hwa_mem
          let wb := if wa = u1 then u2 else u1
          have hwb_mem : wb ∈ R5Q := by
            dsimp [wb]; rw [hu12_eq]; split_ifs <;> simp
          have hwb_out : wb ∉ Set.range QP.f := fun ⟨t, ht⟩ =>
            (Finset.mem_sdiff.mp hwb_mem).2 (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)
          have hwa_ne_wb : wa ≠ wb := by dsimp [wb]; split_ifs with h <;> [exact h ▸ hu12; exact fun h2 => h h2]
          have hwa_sub : H'.neighborFinset wa ⊆ {QP.f 1, wb} := fun y hy => by
            have hwy := (H'.mem_neighborFinset wa y).mp hy
            by_cases hy_in : y ∈ Set.range QP.f
            · obtain ⟨t, rfl⟩ := hy_in
              fin_cases t
              · exact absurd hwy.symm (hQP_no wa hwa_out).1
              · simp
              · exact absurd hwy hwa2
              · exact absurd hwy hwa3
              · exact absurd hwy hwa4
              · exact absurd hwy.symm (hQP_no wa hwa_out).2
            · have hy_mem : y ∈ R5Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
                obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hy_in ⟨t, ht⟩⟩
              have hy_ne : y ≠ wa := hwy.ne.symm
              rw [hu12_eq] at hy_mem
              have hy_u : y = u1 ∨ y = u2 := by simpa using hy_mem
              by_cases hwu1 : wa = u1
              · have hwb_eq : wb = u2 := if_pos hwu1
                rw [hwb_eq]
                rcases hy_u with rfl | rfl
                · exact absurd hwu1.symm hy_ne
                · simp
              · have hwb_eq : wb = u1 := if_neg hwu1
                have hwa_u2 : wa = u2 := hwa_is_u.resolve_left hwu1
                rw [hwb_eq]
                rcases hy_u with rfl | rfl
                · simp
                · exact absurd hwa_u2.symm hy_ne
          have hwa_eq : H'.neighborFinset wa = {QP.f 1, wb} :=
            Finset.eq_of_subset_of_card_le hwa_sub (by
              have hd := hH'deg2 wa
              rw [← H'.card_neighborFinset_eq_degree] at hd
              have hne1 : QP.f 1 ≠ wb := fun h => hwb_out ⟨1, h⟩
              rw [Finset.card_pair hne1]; exact hd)
          have hwa1 : H'.Adj wa (QP.f 1) := (H'.mem_neighborFinset wa _).mp (by rw [hwa_eq]; simp)
          have hwab : H'.Adj wa wb := (H'.mem_neighborFinset wa _).mp (by rw [hwa_eq]; simp)
          have hwb_no3 : ¬ H'.Adj wb (QP.f 3) := fun hwb3 => by
            let g : Fin 7 → (C1' : Set V) := ![QP.f 0, QP.f 1, wa, wb, QP.f 3, QP.f 4, QP.f 5]
            have hginj : Function.Injective g := fun x y hxy => by
              fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                first | rfl | exact absurd hxy hwa_ne_wb | exact absurd hxy.symm hwa_ne_wb |
                  exact absurd hxy (fun h => hwa_out ⟨_, h.symm⟩) | exact absurd hxy.symm (fun h => hwa_out ⟨_, h.symm⟩) |
                  exact absurd hxy (fun h => hwb_out ⟨_, h.symm⟩) | exact absurd hxy.symm (fun h => hwb_out ⟨_, h.symm⟩) |
                  (have := congrArg Fin.val (QP.inj hxy); dsimp at this; omega)
            have hgadj : ∀ t : Fin 6, H'.Adj (g t.castSucc) (g t.succ) := fun t => by
              fin_cases t <;> first | exact QP.adj 0 | exact hwa1.symm | exact hwab | exact hwb3 | exact QP.adj 3 | exact QP.adj 4
            exact absurd (hmaxH 6 ⟨g, hginj, hgadj⟩) (by omega)
          have hwb_no4 : ¬ H'.Adj wb (QP.f 4) := fun hwb4 => by
            let g : Fin 7 → (C1' : Set V) := ![wb, wa, QP.f 1, QP.f 2, QP.f 3, QP.f 4, QP.f 5]
            -- wait: wb ~ QP.f 4 gives [QP.f 0, QP.f 1, wa, wb, QP.f 4, QP.f 5] (6), whereas [wa, wb, QP.f 4, QP.f 3, QP.f 2, QP.f 1, QP.f 0] IS a 7-path!!
            let g' : Fin 7 → (C1' : Set V) := ![wa, wb, QP.f 4, QP.f 3, QP.f 2, QP.f 1, QP.f 0]
            have hginj : Function.Injective g' := fun x y hxy => by
              fin_cases x <;> fin_cases y <;> dsimp [g'] at hxy <;>
                first | rfl | exact absurd hxy hwa_ne_wb | exact absurd hxy.symm hwa_ne_wb |
                  exact absurd hxy (fun h => hwa_out ⟨_, h.symm⟩) | exact absurd hxy.symm (fun h => hwa_out ⟨_, h.symm⟩) |
                  exact absurd hxy (fun h => hwb_out ⟨_, h.symm⟩) | exact absurd hxy.symm (fun h => hwb_out ⟨_, h.symm⟩) |
                  (have := congrArg Fin.val (QP.inj hxy); dsimp at this; omega)
            have hgadj : ∀ t : Fin 6, H'.Adj (g' t.castSucc) (g' t.succ) := fun t => by
              fin_cases t <;> first | exact hwab | exact hwb4 | exact (QP.adj 3).symm | exact (QP.adj 2).symm | exact (QP.adj 1).symm | exact (QP.adj 0).symm
            exact absurd (hmaxH 6 ⟨g', hginj, hgadj⟩) (by omega)
          have hwb_no2 : ¬ H'.Adj wb (QP.f 2) := fun hwb2 => by
            let g' : Fin 7 → (C1' : Set V) := ![QP.f 0, QP.f 1, wa, wb, QP.f 2, QP.f 3, QP.f 4]
            -- 7-path!!
            have hginj : Function.Injective g' := fun x y hxy => by
              fin_cases x <;> fin_cases y <;> dsimp [g'] at hxy <;>
                first | rfl | exact absurd hxy hwa_ne_wb | exact absurd hxy.symm hwa_ne_wb |
                  exact absurd hxy (fun h => hwa_out ⟨_, h.symm⟩) | exact absurd hxy.symm (fun h => hwa_out ⟨_, h.symm⟩) |
                  exact absurd hxy (fun h => hwb_out ⟨_, h.symm⟩) | exact absurd hxy.symm (fun h => hwb_out ⟨_, h.symm⟩) |
                  (have := congrArg Fin.val (QP.inj hxy); dsimp at this; omega)
            have hgadj : ∀ t : Fin 6, H'.Adj (g' t.castSucc) (g' t.succ) := fun t => by
              fin_cases t <;> first | exact QP.adj 0 | exact hwa1.symm | exact hwab | exact hwb2 | exact QP.adj 2 | exact QP.adj 3
            exact absurd (hmaxH 6 ⟨g', hginj, hgadj⟩) (by omega)
          have hwb1 : H'.Adj wb (QP.f 1) := by
            by_contra hno1
            have hsub : H'.neighborFinset wb ⊆ {wa} := fun y hy => by
              have hwy := (H'.mem_neighborFinset wb y).mp hy
              by_cases hy_in : y ∈ Set.range QP.f
              · obtain ⟨t, rfl⟩ := hy_in
                fin_cases t
                · exact absurd hwy.symm (hQP_no wb hwb_out).1
                · exact absurd hwy hno1
                · exact absurd hwy hwb_no2
                · exact absurd hwy hwb_no3
                · exact absurd hwy hwb_no4
                · exact absurd hwy.symm (hQP_no wb hwb_out).2
              · have hy_mem : y ∈ R5Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
                  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hy_in ⟨t, ht⟩⟩
                rw [hu12_eq] at hy_mem
                have hy_u : y = u1 ∨ y = u2 := by simpa using hy_mem
                by_cases hwu1 : wa = u1
                · have hwb_eq : wb = u2 := if_pos hwu1
                  rcases hy_u with rfl | rfl
                  · rw [hwu1]; simp
                  · exact absurd hwb_eq.symm hwy.ne.symm
                · have hwb_eq : wb = u1 := if_neg hwu1
                  have hwa_u2 : wa = u2 := hwa_is_u.resolve_left hwu1
                  rcases hy_u with rfl | rfl
                  · exact absurd hwb_eq.symm hwy.ne.symm
                  · rw [hwa_u2]; simp
            have hc := (Finset.card_le_card hsub).trans (by simp : ({wa} : Finset _).card ≤ 1)
            rw [H'.card_neighborFinset_eq_degree] at hc
            have := hH'deg2 wb; omega
          -- Now both wa and wb are adj to QP.f 1! Also QP.f 5 hits {1, 2, 3} (since ¬ 5 ~ 0, wa, wb)!
          have h5_hit123 : G.Adj (Q.f 5) (Q.f 1) ∨ G.Adj (Q.f 5) (Q.f 2) ∨ G.Adj (Q.f 5) (Q.f 3) := by
            by_contra hno5; push Not at hno5
            have hsub5 : H'.neighborFinset (QP.f 5) ⊆ {QP.f 4} := fun y hy => by
              have h5y := (H'.mem_neighborFinset (QP.f 5) y).mp hy
              by_cases hy_in : y ∈ Set.range QP.f
              · obtain ⟨t, rfl⟩ := hy_in
                fin_cases t
                · exact absurd (by change G.Adj (Q.f 0) (Q.f 5); rw [hQQP 0, hQQP 5]; exact h5y.symm) hQ_not_05
                · exact absurd (by change G.Adj (Q.f 5) (Q.f 1); rw [hQQP 5, hQQP 1]; exact h5y) hno5.1
                · exact absurd (by change G.Adj (Q.f 5) (Q.f 2); rw [hQQP 5, hQQP 2]; exact h5y) hno5.2.1
                · exact absurd (by change G.Adj (Q.f 5) (Q.f 3); rw [hQQP 5, hQQP 3]; exact h5y) hno5.2.2
                · simp
                · exact absurd h5y (H'.loopless.irrefl _)
              · exact absurd h5y (hQP_no y hy_in).2
            have hc := (Finset.card_le_card hsub5).trans (by simp : ({QP.f 4} : Finset _).card ≤ 1)
            rw [H'.card_neighborFinset_eq_degree] at hc
            have := hH'deg2 (QP.f 5); omega
          refine Or.inr (fun v hv => ?_)
          by_cases hv_in : (⟨v, hv⟩ : (C1' : Set V)) ∈ Set.range QP.f
          · obtain ⟨t, ht⟩ := hv_in
            have hvt : v = Q.f t := by rw [hQQP t]; exact congrArg Subtype.val ht.symm
            rw [hvt]
            fin_cases t
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq34.symm))))))
            · rcases h5_hit123 with h51 | h52 | h53
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h51)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h52))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h53))))))
          · have hmem : (⟨v, hv⟩ : (C1' : Set V)) ∈ R5Q :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
                obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hv_in ⟨t, ht⟩⟩
            rw [hu12_eq] at hmem
            have h_adj1 : H'.Adj ⟨v, hv⟩ (QP.f 1) := by
              have hv_ab : (⟨v, hv⟩ : (C1' : Set V)) = wa ∨ (⟨v, hv⟩ : (C1' : Set V)) = wb := by
                have hv_u : (⟨v, hv⟩ : (C1' : Set V)) = u1 ∨ (⟨v, hv⟩ : (C1' : Set V)) = u2 := by simpa using hmem
                by_cases hwu1 : wa = u1
                · have hwb_eq : wb = u2 := if_pos hwu1
                  rcases hv_u with h1 | h2
                  · exact Or.inl (h1.trans hwu1.symm)
                  · exact Or.inr (h2.trans hwb_eq.symm)
                · have hwb_eq : wb = u1 := if_neg hwu1
                  have hwa_u2 : wa = u2 := hwa_is_u.resolve_left hwu1
                  rcases hv_u with h1 | h2
                  · exact Or.inr (h1.trans hwb_eq.symm)
                  · exact Or.inl (h2.trans hwa_u2.symm)
              rcases hv_ab with h_wa | h_wb
              · exact h_wa ▸ hwa1
              · exact h_wb ▸ hwb1
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hQQP 1]; exact h_adj1))))))
      rcases h_out234_or_extend with h234 | hdom0123
      · have h_dom_0234 : ∀ v ∈ C1', v = Q.f 0 ∨ v = Q.f 2 ∨ v = Q.f 3 ∨ v = Q.f 4 ∨
            G.Adj v (Q.f 0) ∨ G.Adj v (Q.f 2) ∨ G.Adj v (Q.f 3) ∨ G.Adj v (Q.f 4) := fun v hv => by
          by_cases hv_in : (⟨v, hv⟩ : (C1' : Set V)) ∈ Set.range QP.f
          · obtain ⟨t, ht⟩ := hv_in
            rw [show v = Q.f t by rw [hQQP t]; exact congrArg Subtype.val ht.symm]
            fin_cases t
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq01.symm))))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq45.symm))))))
          · rcases h234 ⟨v, hv⟩ hv_in with h2 | h3 | h4
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hQQP 2]; exact h2))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hQQP 3]; exact h3)))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hQQP 4]; exact h4)))))))
        rcases hQ0_hit234 with h02 | h03 | h04
        · exact h_conn4 (Q.f 0) (Q.f 2) (Q.f 3) (Q.f 4) (hQcov 0) (hQcov 2) (hQcov 3) (hQcov 4)
            hQ0m (h_conn_path4 _ _ _ _ h02 hq23 hq34) h_dom_0234
        · -- Q.f 0 ~ Q.f 3:
          by_cases h_all123 : ∀ w : (C1' : Set V), w ∉ Set.range QP.f →
              H'.Adj w (QP.f 1) ∨ H'.Adj w (QP.f 2) ∨ H'.Adj w (QP.f 3)
          · have h5_hit123 : G.Adj (Q.f 5) (Q.f 1) ∨ G.Adj (Q.f 5) (Q.f 2) ∨ G.Adj (Q.f 5) (Q.f 3) := by
              by_contra hno5; push Not at hno5
              have hsub5 : H'.neighborFinset (QP.f 5) ⊆ {QP.f 4} := fun y hy => by
                have h5y := (H'.mem_neighborFinset (QP.f 5) y).mp hy
                by_cases hy_in : y ∈ Set.range QP.f
                · obtain ⟨t, rfl⟩ := hy_in
                  fin_cases t
                  · exact absurd (by change G.Adj (Q.f 0) (Q.f 5); rw [hQQP 0, hQQP 5]; exact h5y.symm) hQ_not_05
                  · exact absurd (by change G.Adj (Q.f 5) (Q.f 1); rw [hQQP 5, hQQP 1]; exact h5y) hno5.1
                  · exact absurd (by change G.Adj (Q.f 5) (Q.f 2); rw [hQQP 5, hQQP 2]; exact h5y) hno5.2.1
                  · exact absurd (by change G.Adj (Q.f 5) (Q.f 3); rw [hQQP 5, hQQP 3]; exact h5y) hno5.2.2
                  · simp
                  · exact absurd h5y (H'.loopless.irrefl _)
                · exact absurd h5y (hQP_no y hy_in).2
              have hc := (Finset.card_le_card hsub5).trans (by simp : ({QP.f 4} : Finset _).card ≤ 1)
              rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 (QP.f 5); omega
            exact h_conn4 (Q.f 0) (Q.f 1) (Q.f 2) (Q.f 3) (hQcov 0) (hQcov 1) (hQcov 2) (hQcov 3)
              hQ0m' (h_conn_path4 _ _ _ _ hq01 hq12 hq23) (fun v hv => by
              by_cases hv_in : (⟨v, hv⟩ : (C1' : Set V)) ∈ Set.range QP.f
              · obtain ⟨t, ht⟩ := hv_in
                rw [show v = Q.f t by rw [hQQP t]; exact congrArg Subtype.val ht.symm]
                fin_cases t
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq34.symm))))))
                · rcases h5_hit123 with h51 | h52 | h53
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h51)))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h52))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h53))))))
              · rcases h_all123 ⟨v, hv⟩ hv_in with h1 | h2 | h3
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hQQP 1]; exact h1))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hQQP 2]; exact h2)))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hQQP 3]; exact h3))))))))
          · push Not at h_all123
            obtain ⟨wa, hwa_out, hwa1, hwa2, hwa3⟩ := h_all123
            let R5Q : Finset (C1' : Set V) := Finset.univ \ Finset.univ.image QP.f
            have hR5_eq : R5Q.card = 2 := by
              have hci : (Finset.univ.image QP.f).card = 6 := by rw [Finset.card_image_of_injective _ QP.inj, Finset.card_univ, Fintype.card_fin]
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hH'card, hci]
            obtain ⟨u1, u2, hu12, hu12_eq⟩ := Finset.card_eq_two.mp hR5_eq
            have hwa_mem : wa ∈ R5Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
              obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hwa_out ⟨t, ht⟩⟩
            have hwa_is_u : wa = u1 ∨ wa = u2 := by rw [hu12_eq] at hwa_mem; simpa using hwa_mem
            let wb := if wa = u1 then u2 else u1
            have hwb_mem : wb ∈ R5Q := by
              dsimp [wb]; rw [hu12_eq]; split_ifs <;> simp
            have hwb_out : wb ∉ Set.range QP.f := fun ⟨t, ht⟩ =>
              (Finset.mem_sdiff.mp hwb_mem).2 (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)
            have hwa_ne_wb : wa ≠ wb := by dsimp [wb]; split_ifs with h <;> [exact h ▸ hu12; exact fun h2 => h h2]
            have hwa_sub : H'.neighborFinset wa ⊆ {QP.f 4, wb} := fun y hy => by
              have hwy := (H'.mem_neighborFinset wa y).mp hy
              by_cases hy_in : y ∈ Set.range QP.f
              · obtain ⟨t, rfl⟩ := hy_in
                fin_cases t
                · exact absurd hwy.symm (hQP_no wa hwa_out).1
                · exact absurd hwy hwa1
                · exact absurd hwy hwa2
                · exact absurd hwy hwa3
                · simp
                · exact absurd hwy.symm (hQP_no wa hwa_out).2
              · have hy_mem : y ∈ R5Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
                  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hy_in ⟨t, ht⟩⟩
                rw [hu12_eq] at hy_mem
                have hy_ne : y ≠ wa := hwy.ne.symm
                have hy_u : y = u1 ∨ y = u2 := by simpa using hy_mem
                by_cases hwu1 : wa = u1
                · have hwb_eq : wb = u2 := if_pos hwu1
                  rw [hwb_eq]
                  rcases hy_u with rfl | rfl
                  · exact absurd hwu1.symm hy_ne
                  · simp
                · have hwb_eq : wb = u1 := if_neg hwu1
                  have hwa_u2 : wa = u2 := hwa_is_u.resolve_left hwu1
                  rw [hwb_eq]
                  rcases hy_u with rfl | rfl
                  · simp
                  · exact absurd hwa_u2.symm hy_ne
            have hwa_eq : H'.neighborFinset wa = {QP.f 4, wb} :=
              Finset.eq_of_subset_of_card_le hwa_sub (by
                have hd := hH'deg2 wa; rw [← H'.card_neighborFinset_eq_degree] at hd
                have hne4 : QP.f 4 ≠ wb := fun h => hwb_out ⟨4, h⟩
                rw [Finset.card_pair hne4]; exact hd)
            have hwa4 : H'.Adj wa (QP.f 4) := (H'.mem_neighborFinset wa _).mp (by rw [hwa_eq]; simp)
            have hwab : H'.Adj wa wb := (H'.mem_neighborFinset wa _).mp (by rw [hwa_eq]; simp)
            have hQ03_H : H'.Adj (QP.f 0) (QP.f 3) := by change G.Adj (QP.f 0).1 (QP.f 3).1; rw [← hQQP 0, ← hQQP 3]; exact h03
            have hwb_no1 : ¬ H'.Adj wb (QP.f 1) := fun hwb1 => by
              let g : Fin 8 → (C1' : Set V) := ![QP.f 2, QP.f 3, QP.f 0, QP.f 1, wb, wa, QP.f 4, QP.f 5]
              have hginj : Function.Injective g := fun x y hxy => by
                fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                  first | rfl | exact absurd hxy hwa_ne_wb | exact absurd hxy.symm hwa_ne_wb |
                    exact absurd hxy (fun h => hwa_out ⟨_, h.symm⟩) | exact absurd hxy.symm (fun h => hwa_out ⟨_, h.symm⟩) |
                    exact absurd hxy (fun h => hwb_out ⟨_, h.symm⟩) | exact absurd hxy.symm (fun h => hwb_out ⟨_, h.symm⟩) |
                    (have := congrArg Fin.val (QP.inj hxy); dsimp at this; omega)
              have hgadj : ∀ t : Fin 7, H'.Adj (g t.castSucc) (g t.succ) := fun t => by
                fin_cases t <;> first | exact QP.adj 2 | exact hQ03_H.symm | exact QP.adj 0 | exact hwb1.symm | exact hwab.symm | exact hwa4 | exact QP.adj 4
              exact absurd (hmaxH 7 ⟨g, hginj, hgadj⟩) (by omega)
            have hwb_no2 : ¬ H'.Adj wb (QP.f 2) := fun hwb2 => by
              let g : Fin 7 → (C1' : Set V) := ![QP.f 0, QP.f 1, QP.f 2, wb, wa, QP.f 4, QP.f 5]
              have hginj : Function.Injective g := fun x y hxy => by
                fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                  first | rfl | exact absurd hxy hwa_ne_wb | exact absurd hxy.symm hwa_ne_wb |
                    exact absurd hxy (fun h => hwa_out ⟨_, h.symm⟩) | exact absurd hxy.symm (fun h => hwa_out ⟨_, h.symm⟩) |
                    exact absurd hxy (fun h => hwb_out ⟨_, h.symm⟩) | exact absurd hxy.symm (fun h => hwb_out ⟨_, h.symm⟩) |
                    (have := congrArg Fin.val (QP.inj hxy); dsimp at this; omega)
              have hgadj : ∀ t : Fin 6, H'.Adj (g t.castSucc) (g t.succ) := fun t => by
                fin_cases t <;> first | exact QP.adj 0 | exact QP.adj 1 | exact hwb2.symm | exact hwab.symm | exact hwa4 | exact QP.adj 4
              exact absurd (hmaxH 6 ⟨g, hginj, hgadj⟩) (by omega)
            have hwb_no3 : ¬ H'.Adj wb (QP.f 3) := fun hwb3 => by
              let g : Fin 8 → (C1' : Set V) := ![QP.f 0, QP.f 1, QP.f 2, QP.f 3, wb, wa, QP.f 4, QP.f 5]
              have hginj : Function.Injective g := fun x y hxy => by
                fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                  first | rfl | exact absurd hxy hwa_ne_wb | exact absurd hxy.symm hwa_ne_wb |
                    exact absurd hxy (fun h => hwa_out ⟨_, h.symm⟩) | exact absurd hxy.symm (fun h => hwa_out ⟨_, h.symm⟩) |
                    exact absurd hxy (fun h => hwb_out ⟨_, h.symm⟩) | exact absurd hxy.symm (fun h => hwb_out ⟨_, h.symm⟩) |
                    (have := congrArg Fin.val (QP.inj hxy); dsimp at this; omega)
              have hgadj : ∀ t : Fin 7, H'.Adj (g t.castSucc) (g t.succ) := fun t => by
                fin_cases t <;> first | exact QP.adj 0 | exact QP.adj 1 | exact QP.adj 2 | exact hwb3.symm | exact hwab.symm | exact hwa4 | exact QP.adj 4
              exact absurd (hmaxH 7 ⟨g, hginj, hgadj⟩) (by omega)
            have hwb4 : H'.Adj wb (QP.f 4) := by
              by_contra hno4
              have hsub : H'.neighborFinset wb ⊆ {wa} := fun y hy => by
                have hwy := (H'.mem_neighborFinset wb y).mp hy
                by_cases hy_in : y ∈ Set.range QP.f
                · obtain ⟨t, rfl⟩ := hy_in
                  fin_cases t
                  · exact absurd hwy.symm (hQP_no wb hwb_out).1
                  · exact absurd hwy hwb_no1
                  · exact absurd hwy hwb_no2
                  · exact absurd hwy hwb_no3
                  · exact absurd hwy hno4
                  · exact absurd hwy.symm (hQP_no wb hwb_out).2
                · have hy_mem : y ∈ R5Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
                    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hy_in ⟨t, ht⟩⟩
                  rw [hu12_eq] at hy_mem
                  have hy_u : y = u1 ∨ y = u2 := by simpa using hy_mem
                  by_cases hwu1 : wa = u1
                  · have hwb_eq : wb = u2 := if_pos hwu1
                    rcases hy_u with rfl | rfl
                    · rw [hwu1]; simp
                    · exact absurd hwb_eq.symm hwy.ne.symm
                  · have hwb_eq : wb = u1 := if_neg hwu1
                    have hwa_u2 : wa = u2 := hwa_is_u.resolve_left hwu1
                    rcases hy_u with rfl | rfl
                    · exact absurd hwb_eq.symm hwy.ne.symm
                    · rw [hwa_u2]; simp
              have hc := (Finset.card_le_card hsub).trans (by simp : ({wa} : Finset _).card ≤ 1)
              rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 wb; omega
            exact h_conn4 (Q.f 1) (Q.f 0) (Q.f 3) (Q.f 4) (hQcov 1) (hQcov 0) (hQcov 3) (hQcov 4)
              (hQ0cd.imp (fun h => by rw [h]; simp) (fun h => by rw [h]; simp))
              (h_conn_path4 _ _ _ _ hq01.symm h03 hq34) (fun v hv => by
              by_cases hv_in : (⟨v, hv⟩ : (C1' : Set V)) ∈ Set.range QP.f
              · obtain ⟨t, ht⟩ := hv_in
                rw [show v = Q.f t by rw [hQQP t]; exact congrArg Subtype.val ht.symm]
                fin_cases t
                · exact Or.inr (Or.inl rfl)
                · exact Or.inl rfl
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq12.symm))))
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq45.symm))))))
              · have hmem : (⟨v, hv⟩ : (C1' : Set V)) ∈ R5Q :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
                    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hv_in ⟨t, ht⟩⟩
                rw [hu12_eq] at hmem
                have hadj4 : H'.Adj ⟨v, hv⟩ (QP.f 4) := by
                  have hv_ab : (⟨v, hv⟩ : (C1' : Set V)) = wa ∨ (⟨v, hv⟩ : (C1' : Set V)) = wb := by
                    have hv_u : (⟨v, hv⟩ : (C1' : Set V)) = u1 ∨ (⟨v, hv⟩ : (C1' : Set V)) = u2 := by simpa using hmem
                    by_cases hwu1 : wa = u1
                    · have hwb_eq : wb = u2 := if_pos hwu1
                      rcases hv_u with h1 | h2
                      · exact Or.inl (h1.trans hwu1.symm)
                      · exact Or.inr (h2.trans hwb_eq.symm)
                    · have hwb_eq : wb = u1 := if_neg hwu1
                      have hwa_u2 : wa = u2 := hwa_is_u.resolve_left hwu1
                      rcases hv_u with h1 | h2
                      · exact Or.inr (h1.trans hwb_eq.symm)
                      · exact Or.inl (h2.trans hwa_u2.symm)
                  rcases hv_ab with h_wa | h_wb
                  · exact h_wa ▸ hwa4
                  · exact h_wb ▸ hwb4
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by have h4 : H'.Adj ⟨v, hv⟩ (QP.f 4) := hadj4; rw [hQQP 4]; exact h4))))))))
        · exact h_conn4 (Q.f 0) (Q.f 2) (Q.f 3) (Q.f 4) (hQcov 0) (hQcov 2) (hQcov 3) (hQcov 4)
            hQ0m (by
              have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_triple_of_adj G hq23 hq34)
                (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) h04
              convert h1 using 1) h_dom_0234
      · exact h_conn4 (Q.f 0) (Q.f 1) (Q.f 2) (Q.f 3) (hQcov 0) (hQcov 1) (hQcov 2) (hQcov 3)
          hQ0m' (h_conn_path4 _ _ _ _ hq01 hq12 hq23) hdom0123
    let P5H : PathVec H' 5 :=
      { f := fun i => PH.f ⟨i.1, by omega⟩
        inj := fun x y hxy => Fin.ext (by have h := congrArg Fin.val (PH.inj hxy); dsimp at h; exact h)
        adj := fun i => PH.adj ⟨i.1, by omega⟩ }
    have hP5H_range : Set.range P5H.f = Set.range PH.f := by
      ext x; constructor
      · rintro ⟨t, rfl⟩; exact ⟨⟨t.1, by omega⟩, rfl⟩
      · rintro ⟨t, rfl⟩; exact ⟨⟨t.1, by omega⟩, rfl⟩
    by_cases h0cd : P5.f 0 = c ∨ P5.f 0 = d
    · exact h_close_0cd P5 P5H (fun i => rfl) (fun w hw =>
        ⟨fun h => max_path_not_adj_outside_start PH hmaxH (hP5H_range ▸ hw) h,
         fun h => max_path_not_adj_outside_end PH hmaxH (hP5H_range ▸ hw)
           (by have heq : P5H.f 5 = PH.f (Fin.last k) := by dsimp [P5H]; congr 1; exact Fin.ext (by simp [Fin.last, hk5eq])
               rw [← heq]; exact h)⟩) h0cd
    · by_cases h5cd : P5.f 5 = c ∨ P5.f 5 = d
      · let P5r := P5.reverse
        let P5Hr := P5H.reverse
        have h5r0 : P5r.f 0 = P5.f 5 := by simp [P5r, PathVec.reverse, Fin.rev]
        have hP5Hr_range : Set.range P5Hr.f = Set.range P5H.f := by
          ext x; constructor
          · rintro ⟨t, rfl⟩; exact ⟨t.rev, by simp [P5Hr, PathVec.reverse]⟩
          · rintro ⟨t, rfl⟩; exact ⟨t.rev, by simp [P5Hr, PathVec.reverse]⟩
        exact h_close_0cd P5r P5Hr (fun i => by dsimp [P5r, P5Hr, PathVec.reverse]) (fun w hw => by
          rw [hP5Hr_range, hP5H_range] at hw
          refine ⟨fun h => max_path_not_adj_outside_end PH hmaxH hw ?_, fun h => max_path_not_adj_outside_start PH hmaxH hw ?_⟩
          · have h0eq : P5Hr.f 0 = PH.f (Fin.last k) := by
              simp [P5Hr, PathVec.reverse, P5H, Fin.rev, Fin.last, hk5eq]
            exact h0eq ▸ h
          · have h5eq : P5Hr.f 5 = PH.f 0 := by
              simp [P5Hr, PathVec.reverse, P5H, Fin.rev]
            exact h5eq ▸ h) (h5r0 ▸ h5cd)
      · -- c, d ∉ P5.verts ⇒ {c, d} = {w1.1, w2.1}, so ¬ H'.Adj w1 w2!
        push Not at h0cd h5cd
        have hc_in_R : ⟨c, hcC⟩ = w1 ∨ ⟨c, hcC⟩ = w2 := by
          have hmem : (⟨c, hcC⟩ : (C1' : Set V)) ∈ R5 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
            obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h
            have htc : P5.f ⟨t.1, by omega⟩ = c := congrArg Subtype.val ht
            have htor : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 := by have := t.2; omega
            rcases htor with h0 | h1 | h2 | h3 | h4 | h5
            · exact h0cd.1 (by rw [← htc]; congr 1; exact Fin.ext h0.symm)
            · exact hcd_mid.1 (by rw [← htc, show (⟨t.1, by omega⟩ : Fin 6) = 1 from Fin.ext h1]; simp)
            · exact hcd_mid.1 (by rw [← htc, show (⟨t.1, by omega⟩ : Fin 6) = 2 from Fin.ext h2]; simp)
            · exact hcd_mid.1 (by rw [← htc, show (⟨t.1, by omega⟩ : Fin 6) = 3 from Fin.ext h3]; simp)
            · exact hcd_mid.1 (by rw [← htc, show (⟨t.1, by omega⟩ : Fin 6) = 4 from Fin.ext h4]; simp)
            · exact h5cd.1 (by rw [← htc]; congr 1; exact Fin.ext h5.symm)⟩
          rw [hwR5] at hmem; simpa using hmem
        have hd_in_R : ⟨d, hdC⟩ = w1 ∨ ⟨d, hdC⟩ = w2 := by
          have hmem : (⟨d, hdC⟩ : (C1' : Set V)) ∈ R5 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
            obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h
            have htd : P5.f ⟨t.1, by omega⟩ = d := congrArg Subtype.val ht
            have htor : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 := by have := t.2; omega
            rcases htor with h0 | h1 | h2 | h3 | h4 | h5
            · exact h0cd.2 (by rw [← htd]; congr 1; exact Fin.ext h0.symm)
            · exact hcd_mid.2 (by rw [← htd, show (⟨t.1, by omega⟩ : Fin 6) = 1 from Fin.ext h1]; simp)
            · exact hcd_mid.2 (by rw [← htd, show (⟨t.1, by omega⟩ : Fin 6) = 2 from Fin.ext h2]; simp)
            · exact hcd_mid.2 (by rw [← htd, show (⟨t.1, by omega⟩ : Fin 6) = 3 from Fin.ext h3]; simp)
            · exact hcd_mid.2 (by rw [← htd, show (⟨t.1, by omega⟩ : Fin 6) = 4 from Fin.ext h4]; simp)
            · exact h5cd.2 (by rw [← htd]; congr 1; exact Fin.ext h5.symm)⟩
          rw [hwR5] at hmem; simpa using hmem
        have hno_w12 : ¬ H'.Adj w1 w2 := by
          rcases hc_in_R with hcw1 | hcw2 <;> rcases hd_in_R with hdw1 | hdw2
          · exact absurd (congrArg Subtype.val (hcw1.trans hdw1.symm)) hcd
          · rw [← hcw1, ← hdw2]; exact hcd_adj
          · rw [← hcw2, ← hdw1]; exact fun h => hcd_adj h.symm
          · exact absurd (congrArg Subtype.val (hcw2.trans hdw2.symm)) hcd
        have hw1c_or_d : w1.1 = c ∨ w1.1 = d := by
          rcases hc_in_R with hcw1 | hcw2
          · exact Or.inl (congrArg Subtype.val hcw1.symm)
          · rcases hd_in_R with hdw1 | hdw2
            · exact Or.inr (congrArg Subtype.val hdw1.symm)
            · exact absurd (congrArg Subtype.val (hcw2.trans hdw2.symm)) hcd
        have hw1_hit := hR5_hit_of_not_adj_w w1 w2 hw1_out hw2_out hw12 hno_w12
        have hw2_hit := hR5_hit_of_not_adj_w w2 w1 hw2_out hw1_out hw12.symm (fun h => hno_w12 h.symm)
        have hw1_m : c ∈ ({w1.1, P5.f 1, P5.f 3, P5.f 4} : Finset V) ∨ d ∈ ({w1.1, P5.f 1, P5.f 3, P5.f 4} : Finset V) :=
          hw1c_or_d.imp (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)
        have hw1_m' : c ∈ ({w1.1, P5.f 1, P5.f 2, P5.f 4} : Finset V) ∨ d ∈ ({w1.1, P5.f 1, P5.f 2, P5.f 4} : Finset V) :=
          hw1c_or_d.imp (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)
        rcases hw1_hit with ⟨hw1_1, hw1_3⟩ | ⟨hw1_1, hw1_4⟩ | ⟨hw1_2, hw1_4⟩
        · exact h_conn4 w1.1 (P5.f 1) (P5.f 3) (P5.f 4) w1.2 (hP5cov 1) (hP5cov 3) (hP5cov 4)
            hw1_m (by
              have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G hp34) (Finset.mem_insert_self _ _) hw1_3
              have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self w1.1 _) hw1_1.symm
              convert h2 using 1
              exact (Finset.insert_comm (P5.f 1) w1.1 {P5.f 3, P5.f 4}).symm)
            (fun v hv => by
              by_cases hv_in : (⟨v, hv⟩ : (C1' : Set V)) ∈ Set.range PH.f
              · obtain ⟨t, ht⟩ := hv_in
                have hvt : v = P5.f ⟨t.1, by omega⟩ := congrArg Subtype.val ht.symm
                rw [hvt]
                have htor : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 := by have := t.2; omega
                rcases htor with h0 | h1 | h2 | h3 | h4 | h5
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 0 from Fin.ext h0]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp01)))))
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 1 from Fin.ext h1]; exact Or.inr (Or.inl rfl)
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 2 from Fin.ext h2]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp12.symm)))))
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 3 from Fin.ext h3]; exact Or.inr (Or.inr (Or.inl rfl))
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 4 from Fin.ext h4]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 5 from Fin.ext h5]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp45.symm))))))
              · have hmem : (⟨v, hv⟩ : (C1' : Set V)) ∈ R5 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
                  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hv_in ⟨t, ht⟩⟩
                rw [hwR5] at hmem
                rcases Finset.mem_insert.mp hmem with h_w1 | h_w2
                · exact Or.inl (congrArg Subtype.val h_w1)
                · have hw2_eq : (⟨v, hv⟩ : (C1' : Set V)) = w2 := Finset.mem_singleton.mp h_w2
                  rcases hw2_hit with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h4⟩
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by have hv2 : v = w2.1 := congrArg Subtype.val hw2_eq; rw [hv2]; exact h1))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by have hv2 : v = w2.1 := congrArg Subtype.val hw2_eq; rw [hv2]; exact h1))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by have hv2 : v = w2.1 := congrArg Subtype.val hw2_eq; rw [hv2]; exact h4))))))))
        · exact h_conn4 w1.1 (P5.f 1) (P5.f 2) (P5.f 4) w1.2 (hP5cov 1) (hP5cov 2) (hP5cov 4)
            hw1_m' (by
              have hw1_4G : G.Adj (P5.f 4) w1.1 := hw1_4.symm
              have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G hp12) (Finset.mem_insert_self _ _) hw1_1
              have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self w1.1 _) hw1_4G
              convert h2 using 1; ext w; simp [or_comm, or_left_comm, or_assoc])
            (fun v hv => by
              by_cases hv_in : (⟨v, hv⟩ : (C1' : Set V)) ∈ Set.range PH.f
              · obtain ⟨t, ht⟩ := hv_in
                have hvt : v = P5.f ⟨t.1, by omega⟩ := congrArg Subtype.val ht.symm
                rw [hvt]
                have htor : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 := by have := t.2; omega
                rcases htor with h0 | h1 | h2 | h3 | h4 | h5
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 0 from Fin.ext h0]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp01)))))
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 1 from Fin.ext h1]; exact Or.inr (Or.inl rfl)
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 2 from Fin.ext h2]; exact Or.inr (Or.inr (Or.inl rfl))
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 3 from Fin.ext h3]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp23.symm))))))
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 4 from Fin.ext h4]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 5 from Fin.ext h5]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp45.symm))))))
              · have hmem : (⟨v, hv⟩ : (C1' : Set V)) ∈ R5 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
                  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hv_in ⟨t, ht⟩⟩
                rw [hwR5] at hmem
                rcases Finset.mem_insert.mp hmem with h_w1 | h_w2
                · exact Or.inl (congrArg Subtype.val h_w1)
                · have hw2_eq : (⟨v, hv⟩ : (C1' : Set V)) = w2 := Finset.mem_singleton.mp h_w2
                  rcases hw2_hit with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by have hv2 : v = w2.1 := congrArg Subtype.val hw2_eq; rw [hv2]; exact h1))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by have hv2 : v = w2.1 := congrArg Subtype.val hw2_eq; rw [hv2]; exact h1))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by have hv2 : v = w2.1 := congrArg Subtype.val hw2_eq; rw [hv2]; exact h2))))))))
        · exact h_conn4 w1.1 (P5.f 1) (P5.f 2) (P5.f 4) w1.2 (hP5cov 1) (hP5cov 2) (hP5cov 4)
            hw1_m' (by
              have hw1_4G : G.Adj (P5.f 4) w1.1 := hw1_4.symm
              have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G hp12.symm) (Finset.mem_insert_self _ _) hw1_2
              have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self w1.1 _) hw1_4G
              convert h2 using 1; ext w; simp [or_comm, or_left_comm, or_assoc])
            (fun v hv => by
              by_cases hv_in : (⟨v, hv⟩ : (C1' : Set V)) ∈ Set.range PH.f
              · obtain ⟨t, ht⟩ := hv_in
                have hvt : v = P5.f ⟨t.1, by omega⟩ := congrArg Subtype.val ht.symm
                rw [hvt]
                have htor : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 := by have := t.2; omega
                rcases htor with h0 | h1 | h2 | h3 | h4 | h5
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 0 from Fin.ext h0]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp01)))))
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 1 from Fin.ext h1]; exact Or.inr (Or.inl rfl)
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 2 from Fin.ext h2]; exact Or.inr (Or.inr (Or.inl rfl))
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 3 from Fin.ext h3]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp23.symm))))))
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 4 from Fin.ext h4]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 5 from Fin.ext h5]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp45.symm))))))
              · have hmem : (⟨v, hv⟩ : (C1' : Set V)) ∈ R5 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
                  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hv_in ⟨t, ht⟩⟩
                rw [hwR5] at hmem
                rcases Finset.mem_insert.mp hmem with h_w1 | h_w2
                · exact Or.inl (congrArg Subtype.val h_w1)
                · have hw2_eq : (⟨v, hv⟩ : (C1' : Set V)) = w2 := Finset.mem_singleton.mp h_w2
                  rcases hw2_hit with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by have hv2 : v = w2.1 := congrArg Subtype.val hw2_eq; rw [hv2]; exact h1))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by have hv2 : v = w2.1 := congrArg Subtype.val hw2_eq; rw [hv2]; exact h1))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by have hv2 : v = w2.1 := congrArg Subtype.val hw2_eq; rw [hv2]; exact h2))))))))


set_option maxHeartbeats 1200000 in
private lemma m0_1_n12_twin_k6_cyc7
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1' : Finset V) (c d : V) (hcd : c ≠ d) (hcC : c ∈ C1') (hdC : d ∈ C1')
    (hC1'card : C1'.card = 8) (hC1'conn : IsConnectedSet G C1')
    (hmin_C1' : ∀ v ∈ C1', v ≠ c → v ≠ d → 3 ≤ (G.neighborFinset v ∩ C1').card)
    (hc2 : 2 ≤ (G.neighborFinset c ∩ C1').card) (hd2 : 2 ≤ (G.neighborFinset d ∩ C1').card)
    (h_ls6_of_D' : ∀ D' ⊆ C1', D'.card ≤ 4 → (c ∈ D' ∨ d ∈ D') →
      IsConnectedSet G D' → (∀ v ∈ C1', ∃ x ∈ D', x ∈ closedN G v) → (6 : ℝ) ≤ Ls G)
    (h_tr_of_hp : ∀ x₀ ∈ C1', (x₀ = c ∨ x₀ = d) →
      (∃ P : PathVec G 7, (∀ i, P.f i ∈ C1') ∧ (∀ v ∈ C1', ∃ i, P.f i = v) ∧ P.f 0 = x₀) →
      IsTraceable G)
    (hc3 : ¬ 3 ≤ (G.neighborFinset c ∩ C1').card)
    (hd3 : ¬ 3 ≤ (G.neighborFinset d ∩ C1').card)
    (hcd_adj : ¬ G.Adj c d)
    {k : ℕ} (hmaxH : ∀ k', PathVec (G.induce (C1' : Set V)) k' → k' ≤ k) (hk6eq : k = 6)
    (C7 : CycleVec (G.induce (C1' : Set V)) 7) (hC7cd : (C7.f 0).1 = c ∨ (C7.f 0).1 = d) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
  haveI : Nonempty (C1' : Set V) := Finset.Nonempty.to_subtype (Finset.card_pos.mp (by omega : 0 < C1'.card))
  let H' := G.induce (C1' : Set V)
  have hH'conn : H'.Connected := induce_connected_of_isConnectedSet hC1'conn
  have hH'card : Fintype.card (C1' : Set V) = 8 := by simp only [Finset.coe_sort_coe, Fintype.card_coe, hC1'card]
  have hH'deg : ∀ v : (C1' : Set V), H'.degree v = (G.neighborFinset v.1 ∩ C1').card :=
    induce_degree_eq_card_inter C1'
  have hc_eq2 : H'.degree ⟨c, hcC⟩ = 2 := by rw [hH'deg]; dsimp only; omega
  have hd_eq2 : H'.degree ⟨d, hdC⟩ = 2 := by rw [hH'deg]; dsimp only; omega
  have hH'deg2 : ∀ v : (C1' : Set V), 2 ≤ H'.degree v := fun v => by
    rw [hH'deg]
    by_cases hvc : v.1 = c
    · rw [hvc]; exact hc2
    · by_cases hvd : v.1 = d
      · rw [hvd]; exact hd2
      · exact (hmin_C1' v.1 v.2 hvc hvd).trans' (by omega)
  have h_conn4 : ∀ x0 x1 x2 x3 : V, x0 ∈ C1' → x1 ∈ C1' → x2 ∈ C1' → x3 ∈ C1' →
      (c ∈ ({x0, x1, x2, x3} : Finset V) ∨ d ∈ ({x0, x1, x2, x3} : Finset V)) →
      IsConnectedSet G {x0, x1, x2, x3} →
      (∀ v ∈ C1', v = x0 ∨ v = x1 ∨ v = x2 ∨ v = x3 ∨ G.Adj v x0 ∨ G.Adj v x1 ∨ G.Adj v x2 ∨ G.Adj v x3) →
      IsTraceable G ∨ (6 : ℝ) ≤ Ls G := fun x0 x1 x2 x3 hx0 hx1 hx2 hx3 hcdm hconn hdom => by
    refine Or.inr (h_ls6_of_D' {x0, x1, x2, x3} (fun w hw => ?_) ?_ hcdm hconn (fun v hv => ?_))
    · rcases Finset.mem_insert.mp hw with rfl | hw1; exact hx0
      rcases Finset.mem_insert.mp hw1 with rfl | hw2; exact hx1
      rcases Finset.mem_insert.mp hw2 with rfl | hw3; exact hx2
      rw [Finset.mem_singleton.mp hw3]; exact hx3
    · have := Finset.card_insert_le x0 {x1, x2, x3}; have := Finset.card_insert_le x1 {x2, x3}
      have := Finset.card_insert_le x2 {x3}; rw [Finset.card_singleton] at *; omega
    · rcases hdom v hv with h | h | h | h | h0 | h1 | h2 | h3
      · exact ⟨x0, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x1, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x2, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x3, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x0, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x0).mpr h0)⟩
      · exact ⟨x1, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr h1)⟩
      · exact ⟨x2, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr h2)⟩
      · exact ⟨x3, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x3).mpr h3)⟩
  have h_conn_path4 : ∀ x0 x1 x2 x3 : V, G.Adj x0 x1 → G.Adj x1 x2 → G.Adj x2 x3 →
      IsConnectedSet G {x0, x1, x2, x3} := fun x0 x1 x2 x3 h01 h12 h23 =>
    isConnectedSet_insert_of_adj G (isConnectedSet_triple_of_adj G h12 h23) (Finset.mem_insert_self x1 _) h01
  have h_conn_star4 : ∀ x0 x1 x2 x3 : V, G.Adj x0 x1 → G.Adj x0 x2 → G.Adj x0 x3 →
      IsConnectedSet G {x0, x1, x2, x3} := fun x0 x1 x2 x3 h01 h02 h03 => by
    have h1 : IsConnectedSet G {x0, x2, x3} :=
      isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G h03) (Finset.mem_insert_self x0 _) h02.symm |> fun h => by
        convert h using 1; ext w; simp [or_left_comm]
    have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self x0 _) h01.symm
    convert h2 using 1; ext w; simp [or_left_comm]

  let R7 := Finset.univ \ C7.verts
  have hR7card : R7.card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, C7.card_verts, hH'card]
  obtain ⟨w', hw'_eq⟩ := Finset.card_eq_one.mp hR7card
  have hw'_not : w' ∉ C7.verts := by
    have hmem : w' ∈ R7 := hw'_eq ▸ Finset.mem_singleton_self w'
    exact (Finset.mem_sdiff.mp hmem).2
  have hw'_sub : H'.neighborFinset w' ⊆ C7.verts := fun y hy => by
    by_contra hyC7
    have hwy := (H'.mem_neighborFinset w' y).mp hy
    have hyR : y ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyC7⟩
    rw [hw'_eq, Finset.mem_singleton] at hyR
    exact hwy.ne.symm hyR
  have hmaxC7 : ∀ ℓ', 7 < ℓ' → IsEmpty (CycleVec H' ℓ') := fun ℓ' hlt => ⟨fun C' => by
    have P7 : PathVec H' 7 :=
      { f := fun i => C'.f ⟨i.1, by omega⟩
        inj := fun a b hab => Fin.ext (by have := congrArg Fin.val (C'.inj hab); dsimp at this; exact this)
        adj := fun i => by
          have h := C'.adj ⟨i.1, by omega⟩
          have heq : (⟨(i.1 + 1) % ℓ', Nat.mod_lt _ (by omega)⟩ : Fin ℓ') = ⟨i.succ.1, by omega⟩ :=
            Fin.ext (Nat.mod_eq_of_lt (by omega))
          rwa [heq] at h }
    have := hmaxH 7 P7; omega⟩
  have h_no_consec7 : ∀ i : Fin 7, ¬ (H'.Adj w' (C7.f i) ∧ H'.Adj w' (C7.f (nextIdx i))) := fun i ⟨h1, h2⟩ =>
    max_cycle_no_consec_nbr C7 hmaxC7 hw'_not i h1 h2
  have h_hp_of_perm7 : ∀ (C' : CycleVec H' 7) (s : Fin 7 → Fin 7), Function.Injective s →
      (∀ t : Fin 6, H'.Adj (C'.f (s t.castSucc)) (C'.f (s t.succ))) →
      H'.Adj (C'.f (s 6)) w' → (C'.f (s 0)).1 = c ∨ (C'.f (s 0)).1 = d →
      C'.verts = C7.verts → IsTraceable G := by
    intro C' s hs_inj hs_adj h6w hs0cd hverts_eq
    let g : Fin 8 → V := fun t => if h : t.1 < 7 then (C'.f (s ⟨t.1, h⟩)).1 else w'.1
    have hginj : Function.Injective g := fun x y hxy => by
      dsimp only [g] at hxy
      by_cases hx : x.1 < 7 <;> by_cases hy : y.1 < 7
      · rw [dif_pos hx, dif_pos hy] at hxy
        have h := congrArg Fin.val (hs_inj (C'.inj (Subtype.ext hxy))); dsimp at h; exact Fin.ext (by omega)
      · rw [dif_pos hx, dif_neg hy] at hxy
        exact absurd (hverts_eq ▸ (C'.mem_verts.mpr ⟨s ⟨x.1, hx⟩, Subtype.ext hxy⟩)) hw'_not
      · rw [dif_neg hx, dif_pos hy] at hxy
        exact absurd (hverts_eq ▸ (C'.mem_verts.mpr ⟨s ⟨y.1, hy⟩, Subtype.ext hxy.symm⟩)) hw'_not
      · exact Fin.ext (by omega)
    have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
      dsimp only [g]; simp only [Fin.val_castSucc, Fin.val_succ]
      by_cases ht6 : t.1 < 6
      · rw [dif_pos (by omega), dif_pos (by omega)]
        have h := hs_adj ⟨t.1, ht6⟩
        have heq1 : (⟨t.1, by omega⟩ : Fin 7) = (⟨t.1, ht6⟩ : Fin 6).castSucc := Fin.ext rfl
        have heq2 : (⟨t.1 + 1, by omega⟩ : Fin 7) = (⟨t.1, ht6⟩ : Fin 6).succ := Fin.ext rfl
        rw [heq1, heq2]; exact h
      · have ht6eq : t.1 = 6 := by omega
        rw [dif_pos (by omega), dif_neg (by omega)]
        have h1 : (⟨t.1, by omega⟩ : Fin 7) = 6 := Fin.ext ht6eq
        rw [h1]; exact h6w
    let Q : PathVec G 7 := ⟨g, hginj, hgadj⟩
    exact h_tr_of_hp (Q.f 0) (by dsimp [Q, g]; exact (C'.f (s 0)).2) hs0cd ⟨Q, fun i => by
      dsimp [Q, g]; split_ifs; exact (C'.f _).2; exact w'.2, fun v hv => by
      by_cases hvw : (⟨v, hv⟩ : (C1' : Set V)) = w'
      · exact ⟨7, by dsimp [Q, g]; exact congrArg Subtype.val hvw.symm⟩
      · have hvC7 : (⟨v, hv⟩ : (C1' : Set V)) ∈ C'.verts := by
          rw [hverts_eq]; by_contra hnot
          have hm : (⟨v, hv⟩ : (C1' : Set V)) ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
          rw [hw'_eq, Finset.mem_singleton] at hm; exact hvw hm
        obtain ⟨t, ht⟩ := C'.mem_verts.mp hvC7
        obtain ⟨u_t, hu_t⟩ := Finite.injective_iff_surjective.mp hs_inj t
        refine ⟨⟨u_t.1, by omega⟩, ?_⟩
        dsimp [Q, g]; change (if h : (u_t : Fin 7).1 < 7 then (C'.f (s ⟨u_t.1, h⟩)).1 else w'.1) = v; rw [dif_pos u_t.2]
        have heq : (⟨u_t.1, u_t.2⟩ : Fin 7) = u_t := Fin.ext rfl
        rw [heq, hu_t]; exact congrArg Subtype.val ht,
      rfl⟩
  have hc7_adj : ∀ t : Fin 7, H'.Adj (C7.f t) (C7.f ⟨(t.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩) := fun t => C7.adj t
  have hc01 : H'.Adj (C7.f 0) (C7.f 1) := hc7_adj 0
  have hc12 : H'.Adj (C7.f 1) (C7.f 2) := hc7_adj 1
  have hc23 : H'.Adj (C7.f 2) (C7.f 3) := hc7_adj 2
  have hc34 : H'.Adj (C7.f 3) (C7.f 4) := hc7_adj 3
  have hc45 : H'.Adj (C7.f 4) (C7.f 5) := hc7_adj 4
  have hc56 : H'.Adj (C7.f 5) (C7.f 6) := hc7_adj 5
  have hc60 : H'.Adj (C7.f 6) (C7.f 0) := hc7_adj 6
  have hC7_dom : ∀ x0 x1 x2 x3 : Fin 7,
      IsConnectedSet G {(C7.f x0).1, (C7.f x1).1, (C7.f x2).1, (C7.f x3).1} →
      (x0 = 0 ∨ x1 = 0 ∨ x2 = 0 ∨ x3 = 0) →
      (∀ i : Fin 7, i = x0 ∨ i = x1 ∨ i = x2 ∨ i = x3 ∨
        H'.Adj (C7.f i) (C7.f x0) ∨ H'.Adj (C7.f i) (C7.f x1) ∨
        H'.Adj (C7.f i) (C7.f x2) ∨ H'.Adj (C7.f i) (C7.f x3)) →
      (H'.Adj w' (C7.f x0) ∨ H'.Adj w' (C7.f x1) ∨ H'.Adj w' (C7.f x2) ∨ H'.Adj w' (C7.f x3)) →
      IsTraceable G ∨ (6 : ℝ) ≤ Ls G := fun x0 x1 x2 x3 hconn h0m hdom hwdom => by
    refine h_conn4 _ _ _ _ (C7.f x0).2 (C7.f x1).2 (C7.f x2).2 (C7.f x3).2 ?_ hconn ?_
    · rcases h0m with rfl | rfl | rfl | rfl <;> exact hC7cd.imp (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)
    · intro v hv
      by_cases hvw : (⟨v, hv⟩ : (C1' : Set V)) = w'
      · have hvw' : v = w'.1 := congrArg Subtype.val hvw
        rw [hvw']
        rcases hwdom with h | h | h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
      · have hvC7 : (⟨v, hv⟩ : (C1' : Set V)) ∈ C7.verts := by
          by_contra hnot
          have hm : (⟨v, hv⟩ : (C1' : Set V)) ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
          rw [hw'_eq, Finset.mem_singleton] at hm; exact hvw hm
        obtain ⟨i, hi⟩ := C7.mem_verts.mp hvC7
        rw [show v = (C7.f i).1 from congrArg Subtype.val hi.symm]
        rcases hdom i with rfl | rfl | rfl | rfl | h0 | h1 | h2 | h3
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3))))))
  by_cases hw1 : H'.Adj w' (C7.f 1)
  · exact Or.inl (h_hp_of_perm7 C7 ![0, 6, 5, 4, 3, 2, 1] (by decide) (fun t => by
      fin_cases t <;> first | exact hc60.symm | exact hc56.symm | exact hc45.symm | exact hc34.symm | exact hc23.symm | exact hc12.symm)
      hw1.symm hC7cd rfl)
  · by_cases hw6 : H'.Adj w' (C7.f 6)
    · exact Or.inl (h_hp_of_perm7 C7 ![0, 1, 2, 3, 4, 5, 6] (by decide) (fun t => by
        fin_cases t <;> first | exact hc01 | exact hc12 | exact hc23 | exact hc34 | exact hc45 | exact hc56)
        hw6.symm hC7cd rfl)
    · by_cases hw0 : H'.Adj w' (C7.f 0)
      · by_cases hw3 : H'.Adj w' (C7.f 3)
        · exact h_conn4 (C7.f 0).1 w'.1 (C7.f 3).1 (C7.f 4).1 (C7.f 0).2 w'.2 (C7.f 3).2 (C7.f 4).2
              (hC7cd.imp (fun h => by rw [h]; simp) (fun h => by rw [h]; simp))
              (h_conn_path4 _ _ _ _ hw0.symm hw3 hc34) (fun v hv => by
                by_cases hvw : (⟨v, hv⟩ : (C1' : Set V)) = w'
                · rw [show v = w'.1 from congrArg Subtype.val hvw]; exact Or.inr (Or.inl rfl)
                · have hvC7 : (⟨v, hv⟩ : (C1' : Set V)) ∈ C7.verts := by
                    by_contra hnot
                    have hm : (⟨v, hv⟩ : (C1' : Set V)) ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
                    rw [hw'_eq, Finset.mem_singleton] at hm; exact hvw hm
                  obtain ⟨t, ht⟩ := C7.mem_verts.mp hvC7
                  rw [show v = (C7.f t).1 from congrArg Subtype.val ht.symm]
                  fin_cases t
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc01.symm))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc23))))))
                  · exact Or.inr (Or.inr (Or.inl rfl))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc45.symm))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc60)))))
        · by_cases hw4 : H'.Adj w' (C7.f 4)
          · exact h_conn4 (C7.f 0).1 w'.1 (C7.f 4).1 (C7.f 3).1 (C7.f 0).2 w'.2 (C7.f 4).2 (C7.f 3).2
              (hC7cd.imp (fun h => by rw [h]; simp) (fun h => by rw [h]; simp))
              (h_conn_path4 _ _ _ _ hw0.symm hw4 hc34.symm) (fun v hv => by
                by_cases hvw : (⟨v, hv⟩ : (C1' : Set V)) = w'
                · rw [show v = w'.1 from congrArg Subtype.val hvw]; exact Or.inr (Or.inl rfl)
                · have hvC7 : (⟨v, hv⟩ : (C1' : Set V)) ∈ C7.verts := by
                    by_contra hnot
                    have hm : (⟨v, hv⟩ : (C1' : Set V)) ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
                    rw [hw'_eq, Finset.mem_singleton] at hm; exact hvw hm
                  obtain ⟨t, ht⟩ := C7.mem_verts.mp hvC7
                  rw [show v = (C7.f t).1 from congrArg Subtype.val ht.symm]
                  fin_cases t
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc01.symm))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc23))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                  · exact Or.inr (Or.inr (Or.inl rfl))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc45.symm))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc60)))))
          · -- w' ~ C7.f 0 and ¬ w' ~ 1, 3, 4, 6 ⇒ w' ~ C7.f 2 ∨ w' ~ C7.f 5!
            have hw25 : H'.Adj w' (C7.f 2) ∨ H'.Adj w' (C7.f 5) := by
              by_contra hno; push Not at hno
              have hsub1 : H'.neighborFinset w' ⊆ {C7.f 0} := fun y hy => by
                obtain ⟨t, rfl⟩ := C7.mem_verts.mp (hw'_sub hy)
                have hwy := (H'.mem_neighborFinset w' _).mp hy
                fin_cases t
                · simp
                · exact absurd hwy hw1
                · exact absurd hwy hno.1
                · exact absurd hwy hw3
                · exact absurd hwy hw4
                · exact absurd hwy hno.2
                · exact absurd hwy hw6
              have hc := (Finset.card_le_card hsub1).trans (by simp : ({C7.f 0} : Finset _).card ≤ 1)
              rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 w'; omega
            have handle_w02 : ∀ (C' : CycleVec H' 7), (C'.f 0).1 = c ∨ (C'.f 0).1 = d →
                C'.verts = C7.verts → H'.Adj w' (C'.f 0) → H'.Adj w' (C'.f 2) →
                ¬ H'.Adj w' (C'.f 1) → ¬ H'.Adj w' (C'.f 3) → ¬ H'.Adj w' (C'.f 4) → ¬ H'.Adj w' (C'.f 6) →
                IsTraceable G ∨ (6 : ℝ) ≤ Ls G := fun C' hC'cd hveq hw0' hw2' hw1' hw3' hw4' hw6' => by
              have hc01' : H'.Adj (C'.f 0) (C'.f 1) := C'.adj 0
              have hc12' : H'.Adj (C'.f 1) (C'.f 2) := C'.adj 1
              have hc23' : H'.Adj (C'.f 2) (C'.f 3) := C'.adj 2
              have hc34' : H'.Adj (C'.f 3) (C'.f 4) := C'.adj 3
              have hc45' : H'.Adj (C'.f 4) (C'.f 5) := C'.adj 4
              have hc56' : H'.Adj (C'.f 5) (C'.f 6) := C'.adj 5
              have hc60' : H'.Adj (C'.f 6) (C'.f 0) := C'.adj 6
              have h_dom_C' : ∀ x0 x1 x2 x3 : (C1' : Set V),
                  ((x0).1 = c ∨ (x0).1 = d) → IsConnectedSet G {x0.1, x1.1, x2.1, x3.1} →
                  (x0 = w' ∨ x1 = w' ∨ x2 = w' ∨ x3 = w' ∨ H'.Adj w' x0 ∨ H'.Adj w' x1 ∨ H'.Adj w' x2 ∨ H'.Adj w' x3) →
                  (∀ i : Fin 7, C'.f i = x0 ∨ C'.f i = x1 ∨ C'.f i = x2 ∨ C'.f i = x3 ∨
                    H'.Adj (C'.f i) x0 ∨ H'.Adj (C'.f i) x1 ∨ H'.Adj (C'.f i) x2 ∨ H'.Adj (C'.f i) x3) →
                  IsTraceable G ∨ (6 : ℝ) ≤ Ls G := fun x0 x1 x2 x3 hx0 hconn hwdom hcdom => by
                refine h_conn4 x0.1 x1.1 x2.1 x3.1 x0.2 x1.2 x2.2 x3.2
                  (hx0.imp (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)) hconn (fun v hv => ?_)
                by_cases hvw : (⟨v, hv⟩ : (C1' : Set V)) = w'
                · rw [show v = w'.1 from congrArg Subtype.val hvw]
                  rcases hwdom with h | h | h | h | h | h | h | h
                  · exact Or.inl (congrArg Subtype.val h.symm)
                  · exact Or.inr (Or.inl (congrArg Subtype.val h.symm))
                  · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h.symm)))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h.symm))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
                · have hvC' : (⟨v, hv⟩ : (C1' : Set V)) ∈ C'.verts := by
                    rw [hveq]; by_contra hnot
                    have hm : (⟨v, hv⟩ : (C1' : Set V)) ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
                    rw [hw'_eq, Finset.mem_singleton] at hm; exact hvw hm
                  obtain ⟨t, ht⟩ := C'.mem_verts.mp hvC'
                  rw [show v = (C'.f t).1 from congrArg Subtype.val ht.symm]
                  rcases hcdom t with h | h | h | h | h | h | h | h
                  · exact Or.inl (congrArg Subtype.val h)
                  · exact Or.inr (Or.inl (congrArg Subtype.val h))
                  · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
              by_cases hc13 : H'.Adj (C'.f 1) (C'.f 3)
              · exact Or.inl (h_hp_of_perm7 C' ![0, 6, 5, 4, 3, 1, 2] (by decide) (fun t => by
                  fin_cases t <;> first | exact hc60'.symm | exact hc56'.symm | exact hc45'.symm | exact hc34'.symm | exact hc13.symm | exact hc12') hw2'.symm hC'cd hveq)
              · by_cases hc14 : H'.Adj (C'.f 1) (C'.f 4)
                · exact h_dom_C' (C'.f 0) (C'.f 1) (C'.f 4) (C'.f 5) hC'cd
                    (h_conn_path4 _ _ _ _ hc01' hc14 hc45')
                    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw0'))))) (fun i => by
                      fin_cases i
                      · exact Or.inl rfl
                      · exact Or.inr (Or.inl rfl)
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc12'.symm)))))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc34'))))))
                      · exact Or.inr (Or.inr (Or.inl rfl))
                      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc60')))))
                · by_cases hc15 : H'.Adj (C'.f 1) (C'.f 5)
                  · exact h_dom_C' (C'.f 0) (C'.f 1) (C'.f 5) (C'.f 4) hC'cd
                      (h_conn_path4 _ _ _ _ hc01' hc15 hc45'.symm)
                      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw0'))))) (fun i => by
                        fin_cases i
                        · exact Or.inl rfl
                        · exact Or.inr (Or.inl rfl)
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc12'.symm)))))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc34'))))))
                        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                        · exact Or.inr (Or.inr (Or.inl rfl))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc60')))))
                  · by_cases hc16 : H'.Adj (C'.f 1) (C'.f 6)
                    · exact Or.inl (h_hp_of_perm7 C' ![0, 1, 6, 5, 4, 3, 2] (by decide) (fun t => by
                        fin_cases t <;> first | exact hc01' | exact hc16 | exact hc56'.symm | exact hc45'.symm | exact hc34'.symm | exact hc23'.symm) hw2'.symm hC'cd hveq)
                    · -- C'.f 1 has deg 2 (only 0, 2) ⇒ C'.f 1 ∈ {c, d}, so C'.f 3, C'.f 4 have deg ≥ 3!
                      have h1cd' : (C'.f 1).1 = c ∨ (C'.f 1).1 = d := by
                        by_contra hno; push Not at hno
                        have h3 := hmin_C1' (C'.f 1).1 (C'.f 1).2 hno.1 hno.2
                        rw [← hH'deg] at h3
                        have hsub1 : H'.neighborFinset (C'.f 1) ⊆ {C'.f 0, C'.f 2} := fun y hy => by
                          have h1y := (H'.mem_neighborFinset _ _).mp hy
                          by_cases hyC : y ∈ C'.verts
                          · obtain ⟨t, rfl⟩ := C'.mem_verts.mp hyC
                            fin_cases t
                            · simp
                            · exact absurd h1y (H'.loopless.irrefl _)
                            · simp
                            · exact absurd h1y hc13
                            · exact absurd h1y hc14
                            · exact absurd h1y hc15
                            · exact absurd h1y hc16
                          · have hyR : y ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hveq ▸ hyC⟩
                            rw [hw'_eq, Finset.mem_singleton] at hyR
                            exact absurd (hyR ▸ h1y.symm) hw1'
                        have hc := (Finset.card_le_card hsub1).trans Finset.card_le_two; rw [H'.card_neighborFinset_eq_degree] at hc; omega
                      have h3_ne_1 : (C'.f 3).1 ≠ (C'.f 1).1 := fun h => by
                        have := congrArg Fin.val (C'.inj (Subtype.ext h)); simp at this
                      have h3_ne_0 : (C'.f 3).1 ≠ (C'.f 0).1 := fun h => by
                        have := congrArg Fin.val (C'.inj (Subtype.ext h)); simp at this
                      have h3deg3 : 3 ≤ H'.degree (C'.f 3) := by
                        rw [hH'deg]; apply hmin_C1' _ (C'.f 3).2 <;> intro h
                        · rcases hC'cd with h0c | h0d
                          · exact h3_ne_0 (h.trans h0c.symm)
                          · rcases h1cd' with h1c | h1d
                            · exact h3_ne_1 (h.trans h1c.symm)
                            · exact absurd (h0d.trans h1d.symm) (fun h' => by have := congrArg Fin.val (C'.inj (Subtype.ext h')); simp at this)
                        · rcases hC'cd with h0c | h0d
                          · rcases h1cd' with h1c | h1d
                            · exact absurd (h0c.trans h1c.symm) (fun h' => by have := congrArg Fin.val (C'.inj (Subtype.ext h')); simp at this)
                            · exact h3_ne_1 (h.trans h1d.symm)
                          · exact h3_ne_0 (h.trans h0d.symm)
                      have h3_0_or_6_or_5 : H'.Adj (C'.f 3) (C'.f 0) ∨ H'.Adj (C'.f 3) (C'.f 6) ∨ H'.Adj (C'.f 3) (C'.f 5) := by
                        by_contra hno; push Not at hno
                        have hsub3 : H'.neighborFinset (C'.f 3) ⊆ {C'.f 2, C'.f 4} := fun y hy => by
                          have h3y := (H'.mem_neighborFinset _ _).mp hy
                          by_cases hyC : y ∈ C'.verts
                          · obtain ⟨t, rfl⟩ := C'.mem_verts.mp hyC
                            fin_cases t
                            · exact absurd h3y hno.1
                            · exact absurd h3y.symm hc13
                            · simp
                            · exact absurd h3y (H'.loopless.irrefl _)
                            · simp
                            · exact absurd h3y hno.2.2
                            · exact absurd h3y hno.2.1
                          · have hyR : y ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hveq ▸ hyC⟩
                            rw [hw'_eq, Finset.mem_singleton] at hyR
                            exact absurd (hyR ▸ h3y.symm) hw3'
                        have hc := (Finset.card_le_card hsub3).trans Finset.card_le_two
                        rw [H'.card_neighborFinset_eq_degree] at hc; omega
                      rcases h3_0_or_6_or_5 with hc30 | hc36 | hc35
                      · exact h_dom_C' (C'.f 0) (C'.f 3) (C'.f 5) (C'.f 6) hC'cd
                          (by
                            have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G hc56') (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (hc60'.symm : G.Adj _ _)
                            have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self _ _) hc30
                            convert h2 using 1; ext z0; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp)
                          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw0'))))) (fun i => by
                            fin_cases i
                            · exact Or.inl rfl
                            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc01'.symm))))
                            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc23')))))
                            · exact Or.inr (Or.inl rfl)
                            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc34'.symm)))))
                            · exact Or.inr (Or.inr (Or.inl rfl))
                            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                      · exact h_dom_C' (C'.f 0) (C'.f 6) (C'.f 3) (C'.f 2) hC'cd
                          (h_conn_path4 _ _ _ _ hc60'.symm hc36.symm hc23'.symm)
                          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw0'))))) (fun i => by
                            fin_cases i
                            · exact Or.inl rfl
                            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc01'.symm))))
                            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                            · exact Or.inr (Or.inr (Or.inl rfl))
                            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc34'.symm))))))
                            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc56')))))
                            · exact Or.inr (Or.inl rfl))
                      · have h4_ne_1 : (C'.f 4).1 ≠ (C'.f 1).1 := fun h => by
                          have := congrArg Fin.val (C'.inj (Subtype.ext h)); simp at this
                        have h4_ne_0 : (C'.f 4).1 ≠ (C'.f 0).1 := fun h => by
                          have := congrArg Fin.val (C'.inj (Subtype.ext h)); simp at this
                        have h4deg3 : 3 ≤ H'.degree (C'.f 4) := by
                          rw [hH'deg]; apply hmin_C1' _ (C'.f 4).2 <;> intro h
                          · rcases hC'cd with h0c | h0d
                            · exact h4_ne_0 (h.trans h0c.symm)
                            · rcases h1cd' with h1c | h1d
                              · exact h4_ne_1 (h.trans h1c.symm)
                              · exact absurd (h0d.trans h1d.symm) (fun h' => by have := congrArg Fin.val (C'.inj (Subtype.ext h')); simp at this)
                          · rcases hC'cd with h0c | h0d
                            · rcases h1cd' with h1c | h1d
                              · exact absurd (h0c.trans h1c.symm) (fun h' => by have := congrArg Fin.val (C'.inj (Subtype.ext h')); simp at this)
                              · exact h4_ne_1 (h.trans h1d.symm)
                            · exact h4_ne_0 (h.trans h0d.symm)
                        have h4_0_or_2_or_6 : H'.Adj (C'.f 4) (C'.f 0) ∨ H'.Adj (C'.f 4) (C'.f 2) ∨ H'.Adj (C'.f 4) (C'.f 6) := by
                          by_contra hno; push Not at hno
                          have hsub4 : H'.neighborFinset (C'.f 4) ⊆ {C'.f 3, C'.f 5} := fun y hy => by
                            have h4y := (H'.mem_neighborFinset _ _).mp hy
                            by_cases hyC : y ∈ C'.verts
                            · obtain ⟨t, rfl⟩ := C'.mem_verts.mp hyC
                              fin_cases t
                              · exact absurd h4y hno.1
                              · exact absurd h4y.symm hc14
                              · exact absurd h4y hno.2.1
                              · simp
                              · exact absurd h4y (H'.loopless.irrefl _)
                              · simp
                              · exact absurd h4y hno.2.2
                            · have hyR : y ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hveq ▸ hyC⟩
                              rw [hw'_eq, Finset.mem_singleton] at hyR
                              exact absurd (hyR ▸ h4y.symm) hw4'
                          have hc := (Finset.card_le_card hsub4).trans Finset.card_le_two
                          rw [H'.card_neighborFinset_eq_degree] at hc; omega
                        rcases h4_0_or_2_or_6 with hc40 | hc42 | hc46
                        · exact h_dom_C' (C'.f 0) w' (C'.f 2) (C'.f 4) hC'cd
                            (by
                              have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G hw2') (Finset.mem_insert_self _ _) hw0'.symm
                              have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self _ _) hc40
                              convert h2 using 1; ext z0; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp)
                            (Or.inr (Or.inl rfl)) (fun i => by
                              fin_cases i
                              · exact Or.inl rfl
                              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc01'.symm))))
                              · exact Or.inr (Or.inr (Or.inl rfl))
                              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc23'.symm))))))
                              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc45'.symm))))))
                              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc60')))))
                        · exact h_dom_C' (C'.f 0) (C'.f 1) (C'.f 2) (C'.f 4) hC'cd
                            (h_conn_path4 _ _ _ _ hc01' hc12' hc42.symm)
                            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw0'))))) (fun i => by
                              fin_cases i
                              · exact Or.inl rfl
                              · exact Or.inr (Or.inl rfl)
                              · exact Or.inr (Or.inr (Or.inl rfl))
                              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc23'.symm))))))
                              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc45'.symm))))))
                              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc60')))))
                        · exact h_dom_C' (C'.f 0) (C'.f 6) (C'.f 4) (C'.f 3) hC'cd
                            (h_conn_path4 _ _ _ _ hc60'.symm hc46.symm hc34'.symm)
                            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw0'))))) (fun i => by
                              fin_cases i
                              · exact Or.inl rfl
                              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc01'.symm))))
                              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc23'))))))
                              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                              · exact Or.inr (Or.inr (Or.inl rfl))
                              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc45'.symm))))))
                              · exact Or.inr (Or.inl rfl))
            rcases hw25 with hw2 | hw5
            · exact handle_w02 C7 hC7cd rfl hw0 hw2 hw1 hw3 hw4 hw6
            · -- Reverse C7 (fixing C7.f 0)!
              let C7r : CycleVec H' 7 :=
                { hm := by omega
                  f := fun t => C7.f ⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩
                  inj := fun x y hxy => Fin.ext (by
                    have h := congrArg Fin.val (C7.inj hxy); dsimp at h
                    have hx := x.2; have hy := y.2; omega)
                  adj := fun t => by
                    have hcases : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 ∨ t.1 = 6 := by have := t.2; omega
                    rcases hcases with ht | ht | ht | ht | ht | ht | ht
                    · have h1 : (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 0 := Fin.ext (by simp [ht])
                      have h2 : (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 6 := Fin.ext (by simp [ht])
                      rw [h1, h2]; exact hc60.symm
                    · have h1 : (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 6 := Fin.ext (by simp [ht])
                      have h2 : (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 5 := Fin.ext (by simp [ht])
                      rw [h1, h2]; exact hc56.symm
                    · have h1 : (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 5 := Fin.ext (by simp [ht])
                      have h2 : (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 4 := Fin.ext (by simp [ht])
                      rw [h1, h2]; exact hc45.symm
                    · have h1 : (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 4 := Fin.ext (by simp [ht])
                      have h2 : (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 3 := Fin.ext (by simp [ht])
                      rw [h1, h2]; exact hc34.symm
                    · have h1 : (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 3 := Fin.ext (by simp [ht])
                      have h2 : (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 2 := Fin.ext (by simp [ht])
                      rw [h1, h2]; exact hc23.symm
                    · have h1 : (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 2 := Fin.ext (by simp [ht])
                      have h2 : (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 1 := Fin.ext (by simp [ht])
                      rw [h1, h2]; exact hc12.symm
                    · have h1 : (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 1 := Fin.ext (by simp [ht])
                      have h2 : (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 0 := Fin.ext (by simp [ht])
                      rw [h1, h2]; exact hc01.symm }
              have hC7r_verts : C7r.verts = C7.verts := by
                ext z0; simp only [CycleVec.mem_verts]
                constructor
                · rintro ⟨i, hi⟩; exact ⟨_, hi⟩
                · rintro ⟨i, hi⟩; exact ⟨⟨(7 - i.1) % 7, Nat.mod_lt _ (by omega)⟩, by
                    dsimp [C7r]; have heq : (⟨(7 - (7 - i.1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = i := by fin_cases i <;> rfl
                    rw [heq]; exact hi⟩
              exact handle_w02 C7r (by simpa [C7r] using hC7cd) hC7r_verts (by simpa [C7r] using hw0) (by simpa [C7r] using hw5)
                (by simpa [C7r] using hw6) (by simpa [C7r] using hw4) (by simpa [C7r] using hw3) (by simpa [C7r] using hw1)
      · -- ¬ w' ~ C7.f 0, ¬ w' ~ C7.f 1, ¬ w' ~ C7.f 6 ⇒ N(w') = {2, 4} ∨ {2, 5} ∨ {3, 5}!
        have hw_2345 : (H'.Adj w' (C7.f 2) ∧ H'.Adj w' (C7.f 4)) ∨
            (H'.Adj w' (C7.f 2) ∧ H'.Adj w' (C7.f 5)) ∨
            (H'.Adj w' (C7.f 3) ∧ H'.Adj w' (C7.f 5)) := by
          have hw_sub' : H'.neighborFinset w' ⊆ {C7.f 2, C7.f 3, C7.f 4, C7.f 5} := fun y hy => by
            obtain ⟨t, rfl⟩ := C7.mem_verts.mp (hw'_sub hy)
            have hwy := (H'.mem_neighborFinset w' _).mp hy
            fin_cases t
            · exact absurd hwy hw0
            · exact absurd hwy hw1
            · simp
            · simp
            · simp
            · simp
            · exact absurd hwy hw6
          have h23_not : ¬ (H'.Adj w' (C7.f 2) ∧ H'.Adj w' (C7.f 3)) := fun ⟨h2, h3⟩ => h_no_consec7 2 ⟨h2, h3⟩
          have h34_not : ¬ (H'.Adj w' (C7.f 3) ∧ H'.Adj w' (C7.f 4)) := fun ⟨h3, h4⟩ => h_no_consec7 3 ⟨h3, h4⟩
          have h45_not : ¬ (H'.Adj w' (C7.f 4) ∧ H'.Adj w' (C7.f 5)) := fun ⟨h4, h5⟩ => h_no_consec7 4 ⟨h4, h5⟩
          have hdw := hH'deg2 w'
          rw [← H'.card_neighborFinset_eq_degree] at hdw
          by_cases h2 : H'.Adj w' (C7.f 2)
          · by_cases h4 : H'.Adj w' (C7.f 4)
            · exact Or.inl ⟨h2, h4⟩
            · by_cases h5 : H'.Adj w' (C7.f 5)
              · exact Or.inr (Or.inl ⟨h2, h5⟩)
              · exfalso
                have hsub1 : H'.neighborFinset w' ⊆ {C7.f 2} := fun y hy => by
                  have hy' := hw_sub' hy; have hwy := (H'.mem_neighborFinset w' y).mp hy
                  rcases Finset.mem_insert.mp hy' with rfl | hy1; simp
                  rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd ⟨h2, hwy⟩ h23_not
                  rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd hwy h4
                  rw [Finset.mem_singleton.mp hy3] at hwy; exact absurd hwy h5
                have hc := (Finset.card_le_card hsub1).trans (by simp : ({C7.f 2} : Finset _).card ≤ 1); omega
          · by_cases h3 : H'.Adj w' (C7.f 3)
            · by_cases h5 : H'.Adj w' (C7.f 5)
              · exact Or.inr (Or.inr ⟨h3, h5⟩)
              · exfalso
                have hsub1 : H'.neighborFinset w' ⊆ {C7.f 3} := fun y hy => by
                  have hy' := hw_sub' hy; have hwy := (H'.mem_neighborFinset w' y).mp hy
                  rcases Finset.mem_insert.mp hy' with rfl | hy1; exact absurd hwy h2
                  rcases Finset.mem_insert.mp hy1 with rfl | hy2; simp
                  rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd ⟨h3, hwy⟩ h34_not
                  rw [Finset.mem_singleton.mp hy3] at hwy; exact absurd hwy h5
                have hc := (Finset.card_le_card hsub1).trans (by simp : ({C7.f 3} : Finset _).card ≤ 1); omega
            · exfalso
              have hsub45 : H'.neighborFinset w' ⊆ {C7.f 4, C7.f 5} := fun y hy => by
                have hy' := hw_sub' hy; have hwy := (H'.mem_neighborFinset w' y).mp hy
                rcases Finset.mem_insert.mp hy' with rfl | hy1; exact absurd hwy h2
                rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd hwy h3
                exact hy2
              have h4 : H'.Adj w' (C7.f 4) := by
                by_contra hno4
                have hsub5 : H'.neighborFinset w' ⊆ {C7.f 5} := fun y hy => by
                  have hy' := hsub45 hy; have hwy := (H'.mem_neighborFinset w' y).mp hy
                  rcases Finset.mem_insert.mp hy' with rfl | hy2; exact absurd hwy hno4; exact hy2
                have hc := (Finset.card_le_card hsub5).trans (by simp : ({C7.f 5} : Finset _).card ≤ 1); omega
              have hsub4 : H'.neighborFinset w' ⊆ {C7.f 4} := fun y hy => by
                have hy' := hsub45 hy; have hwy := (H'.mem_neighborFinset w' y).mp hy
                rcases Finset.mem_insert.mp hy' with rfl | hy2; simp
                rw [Finset.mem_singleton.mp hy2] at hwy; exact absurd ⟨h4, hwy⟩ h45_not
              have hc := (Finset.card_le_card hsub4).trans (by simp : ({C7.f 4} : Finset _).card ≤ 1); omega
        have handle_w24 : ∀ (C' : CycleVec H' 7), (C'.f 0).1 = c ∨ (C'.f 0).1 = d →
            C'.verts = C7.verts → H'.Adj w' (C'.f 2) → H'.Adj w' (C'.f 4) →
            ¬ H'.Adj w' (C'.f 0) → ¬ H'.Adj w' (C'.f 1) → ¬ H'.Adj w' (C'.f 3) → ¬ H'.Adj w' (C'.f 5) → ¬ H'.Adj w' (C'.f 6) →
            IsTraceable G ∨ (6 : ℝ) ≤ Ls G := fun C' hC'cd hveq hw2' hw4' hw0' hw1' hw3' hw5' hw6' => by
          have hc01' : H'.Adj (C'.f 0) (C'.f 1) := C'.adj 0
          have hc12' : H'.Adj (C'.f 1) (C'.f 2) := C'.adj 1
          have hc23' : H'.Adj (C'.f 2) (C'.f 3) := C'.adj 2
          have hc34' : H'.Adj (C'.f 3) (C'.f 4) := C'.adj 3
          have hc45' : H'.Adj (C'.f 4) (C'.f 5) := C'.adj 4
          have hc56' : H'.Adj (C'.f 5) (C'.f 6) := C'.adj 5
          have hc60' : H'.Adj (C'.f 6) (C'.f 0) := C'.adj 6
          have h_dom_C' : ∀ x0 x1 x2 x3 : (C1' : Set V),
              ((x0).1 = c ∨ (x0).1 = d) → IsConnectedSet G {x0.1, x1.1, x2.1, x3.1} →
              (H'.Adj w' x0 ∨ H'.Adj w' x1 ∨ H'.Adj w' x2 ∨ H'.Adj w' x3) →
              (∀ i : Fin 7, C'.f i = x0 ∨ C'.f i = x1 ∨ C'.f i = x2 ∨ C'.f i = x3 ∨
                H'.Adj (C'.f i) x0 ∨ H'.Adj (C'.f i) x1 ∨ H'.Adj (C'.f i) x2 ∨ H'.Adj (C'.f i) x3) →
              IsTraceable G ∨ (6 : ℝ) ≤ Ls G := fun x0 x1 x2 x3 hx0 hconn hwdom hcdom => by
            refine h_conn4 x0.1 x1.1 x2.1 x3.1 x0.2 x1.2 x2.2 x3.2
              (hx0.imp (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)) hconn (fun v hv => ?_)
            by_cases hvw : (⟨v, hv⟩ : (C1' : Set V)) = w'
            · rw [show v = w'.1 from congrArg Subtype.val hvw]
              rcases hwdom with h | h | h | h
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
            · have hvC' : (⟨v, hv⟩ : (C1' : Set V)) ∈ C'.verts := by
                rw [hveq]; by_contra hnot
                have hm : (⟨v, hv⟩ : (C1' : Set V)) ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
                rw [hw'_eq, Finset.mem_singleton] at hm; exact hvw hm
              obtain ⟨t, ht⟩ := C'.mem_verts.mp hvC'
              rw [show v = (C'.f t).1 from congrArg Subtype.val ht.symm]
              rcases hcdom t with h | h | h | h | h | h | h | h
              · exact Or.inl (congrArg Subtype.val h)
              · exact Or.inr (Or.inl (congrArg Subtype.val h))
              · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
              · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
          have hc31 : ¬ H'.Adj (C'.f 3) (C'.f 1) := fun h => by
            let g : Fin 8 → (C1' : Set V) := ![C'.f 0, C'.f 1, C'.f 3, C'.f 2, w', C'.f 4, C'.f 5, C'.f 6]
            have hginj : Function.Injective g := fun x y hxy => by
              fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                first | rfl
                      | exact absurd (by subst hxy; rw [← hveq]; exact C'.mem_verts.mpr ⟨_, rfl⟩) hw'_not
                      | (have := congrArg Fin.val (C'.inj hxy); dsimp at this; omega)
            have hgadj : ∀ t : Fin 7, H'.Adj (g t.castSucc) (g t.succ) := fun t => by
              fin_cases t <;> first | exact hc01' | exact h.symm | exact hc23'.symm | exact hw2'.symm | exact hw4' | exact hc45' | exact hc56'
            exact absurd (hmaxH 7 ⟨g, hginj, hgadj⟩) (by omega)
          have hc35 : ¬ H'.Adj (C'.f 3) (C'.f 5) := fun h => by
            let g : Fin 8 → (C1' : Set V) := ![C'.f 0, C'.f 1, C'.f 2, w', C'.f 4, C'.f 3, C'.f 5, C'.f 6]
            have hginj : Function.Injective g := fun x y hxy => by
              fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                first | rfl
                      | exact absurd (by subst hxy; rw [← hveq]; exact C'.mem_verts.mpr ⟨_, rfl⟩) hw'_not
                      | (have := congrArg Fin.val (C'.inj hxy); dsimp at this; omega)
            have hgadj : ∀ t : Fin 7, H'.Adj (g t.castSucc) (g t.succ) := fun t => by
              fin_cases t <;> first | exact hc01' | exact hc12' | exact hw2'.symm | exact hw4' | exact hc34'.symm | exact h | exact hc56'
            exact absurd (hmaxH 7 ⟨g, hginj, hgadj⟩) (by omega)
          by_cases hc30 : H'.Adj (C'.f 3) (C'.f 0)
          · exact h_dom_C' (C'.f 0) (C'.f 3) (C'.f 2) (C'.f 4) hC'cd
              (by
                have hc30G : G.Adj (C'.f 3).1 (C'.f 0).1 := hc30
                have hc23G : G.Adj (C'.f 3).1 (C'.f 2).1 := hc23'.symm
                have hc34G : G.Adj (C'.f 3).1 (C'.f 4).1 := hc34'
                convert h_conn_star4 (C'.f 3).1 (C'.f 0).1 (C'.f 2).1 (C'.f 4).1 hc30G hc23G hc34G using 1
                ext z0; simp [or_comm, or_left_comm, or_assoc])
              (Or.inr (Or.inr (Or.inl hw2'))) (fun i => by
                fin_cases i
                · exact Or.inl rfl
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc01'.symm))))
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc45'.symm))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc60')))))
          · by_cases hc36 : H'.Adj (C'.f 3) (C'.f 6)
            · exact Or.inl (by
                let g : Fin 8 → V := ![ (C'.f 0).1, (C'.f 1).1, (C'.f 2).1, w'.1, (C'.f 4).1, (C'.f 5).1, (C'.f 6).1, (C'.f 3).1 ]
                have hginj : Function.Injective g := fun x y hxy => by
                  fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                    first | rfl
                          | exact absurd (by have hsub := Subtype.ext hxy; subst hsub; rw [← hveq]; exact C'.mem_verts.mpr ⟨_, rfl⟩) hw'_not
                          | (have := congrArg Fin.val (C'.inj (Subtype.ext hxy)); dsimp at this; omega)
                have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
                  fin_cases t <;> first | exact hc01' | exact hc12' | exact hw2'.symm | exact hw4' | exact hc45' | exact hc56' | exact hc36.symm
                let Q : PathVec G 7 := ⟨g, hginj, hgadj⟩
                have hverts : ∀ i : Fin 8, Q.f i ∈ C1' := by
                  intro i; fin_cases i <;> first | exact (C'.f _).2 | exact w'.2
                have hsurj : ∀ v ∈ C1', ∃ i, Q.f i = v := by
                  intro v hv
                  by_cases hvw : (⟨v, hv⟩ : (C1' : Set V)) = w'
                  · exact ⟨3, by dsimp [Q, g]; exact congrArg Subtype.val hvw.symm⟩
                  · have hvC' : (⟨v, hv⟩ : (C1' : Set V)) ∈ C'.verts := by
                      rw [hveq]; by_contra hnot
                      have hm : (⟨v, hv⟩ : (C1' : Set V)) ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
                      rw [hw'_eq, Finset.mem_singleton] at hm; exact hvw hm
                    obtain ⟨t, ht⟩ := C'.mem_verts.mp hvC'
                    have htv : (C'.f t).1 = v := congrArg Subtype.val ht
                    fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨1, htv⟩ | exact ⟨2, htv⟩ | exact ⟨7, htv⟩ | exact ⟨4, htv⟩ | exact ⟨5, htv⟩ | exact ⟨6, htv⟩
                have hstart : Q.f 0 = (C'.f 0).1 := rfl
                exact h_tr_of_hp (C'.f 0).1 (C'.f 0).2 hC'cd ⟨Q, hverts, hsurj, hstart⟩)
            · -- C'.f 3 has deg 2 (only C'.f 2, C'.f 4) ⇒ C'.f 3 ∈ {c, d} (≠ C'.f 0) ⇒ C'.f 1 has deg ≥ 3!
              have h3cd' : (C'.f 3).1 = c ∨ (C'.f 3).1 = d := by
                by_contra hno; push Not at hno
                have h3 := hmin_C1' (C'.f 3).1 (C'.f 3).2 hno.1 hno.2
                rw [← hH'deg] at h3
                have hsub3 : H'.neighborFinset (C'.f 3) ⊆ {C'.f 2, C'.f 4} := fun y hy => by
                  have h3y := (H'.mem_neighborFinset _ _).mp hy
                  by_cases hyC : y ∈ C'.verts
                  · obtain ⟨t, rfl⟩ := C'.mem_verts.mp hyC
                    fin_cases t
                    · exact absurd h3y hc30
                    · exact absurd h3y hc31
                    · simp
                    · exact absurd h3y (H'.loopless.irrefl _)
                    · simp
                    · exact absurd h3y hc35
                    · exact absurd h3y hc36
                  · have hyR : y ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hveq ▸ hyC⟩
                    rw [hw'_eq, Finset.mem_singleton] at hyR; exact absurd (hyR ▸ h3y.symm) hw3'
                have hc := (Finset.card_le_card hsub3).trans Finset.card_le_two
                rw [H'.card_neighborFinset_eq_degree] at hc; omega
              have h1_ne_0 : (C'.f 1).1 ≠ (C'.f 0).1 := fun h => by have := congrArg Fin.val (C'.inj (Subtype.ext h)); simp at this
              have h1_ne_3 : (C'.f 1).1 ≠ (C'.f 3).1 := fun h => by have := congrArg Fin.val (C'.inj (Subtype.ext h)); simp at this
              have h1deg3 : 3 ≤ H'.degree (C'.f 1) := by
                rw [hH'deg]; apply hmin_C1' _ (C'.f 1).2 <;> intro h
                · rcases hC'cd with h0c | h0d
                  · exact h1_ne_0 (h.trans h0c.symm)
                  · rcases h3cd' with h3c | h3d
                    · exact h1_ne_3 (h.trans h3c.symm)
                    · exact absurd (h0d.trans h3d.symm) (fun h' => by have := congrArg Fin.val (C'.inj (Subtype.ext h')); simp at this)
                · rcases hC'cd with h0c | h0d
                  · rcases h3cd' with h3c | h3d
                    · exact absurd (h0c.trans h3c.symm) (fun h' => by have := congrArg Fin.val (C'.inj (Subtype.ext h')); simp at this)
                    · exact h1_ne_3 (h.trans h3d.symm)
                  · exact h1_ne_0 (h.trans h0d.symm)
              have hc16 : ¬ H'.Adj (C'.f 1) (C'.f 6) := fun h => by
                let g : Fin 8 → (C1' : Set V) := ![C'.f 0, C'.f 1, C'.f 6, C'.f 5, C'.f 4, C'.f 3, C'.f 2, w']
                have hginj : Function.Injective g := fun x y hxy => by
                  fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                    first | rfl
                          | exact absurd (by subst hxy; rw [← hveq]; exact C'.mem_verts.mpr ⟨_, rfl⟩) hw'_not
                          | (have := congrArg Fin.val (C'.inj hxy); dsimp at this; omega)
                have hgadj : ∀ t : Fin 7, H'.Adj (g t.castSucc) (g t.succ) := fun t => by
                  fin_cases t <;> first | exact hc01' | exact h | exact hc56'.symm | exact hc45'.symm | exact hc34'.symm | exact hc23'.symm | exact hw2'.symm
                exact absurd (hmaxH 7 ⟨g, hginj, hgadj⟩) (by omega)
              have hc15 : ¬ H'.Adj (C'.f 1) (C'.f 5) := fun h => by
                let g : Fin 8 → (C1' : Set V) := ![C'.f 0, C'.f 6, C'.f 5, C'.f 1, C'.f 2, w', C'.f 4, C'.f 3]
                have hginj : Function.Injective g := fun x y hxy => by
                  fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                    first | rfl
                          | exact absurd (by subst hxy; rw [← hveq]; exact C'.mem_verts.mpr ⟨_, rfl⟩) hw'_not
                          | (have := congrArg Fin.val (C'.inj hxy); dsimp at this; omega)
                have hgadj : ∀ t : Fin 7, H'.Adj (g t.castSucc) (g t.succ) := fun t => by
                  fin_cases t <;> first | exact hc60'.symm | exact hc56'.symm | exact h.symm | exact hc12' | exact hw2'.symm | exact hw4' | exact hc34'.symm
                exact absurd (hmaxH 7 ⟨g, hginj, hgadj⟩) (by omega)
              have hc14 : H'.Adj (C'.f 1) (C'.f 4) := by
                by_contra hno14
                have hsub1 : H'.neighborFinset (C'.f 1) ⊆ {C'.f 0, C'.f 2} := fun y hy => by
                  have h1y := (H'.mem_neighborFinset _ _).mp hy
                  by_cases hyC : y ∈ C'.verts
                  · obtain ⟨t, rfl⟩ := C'.mem_verts.mp hyC
                    fin_cases t
                    · simp
                    · exact absurd h1y (H'.loopless.irrefl _)
                    · simp
                    · exact absurd h1y.symm hc31
                    · exact absurd h1y hno14
                    · exact absurd h1y hc15
                    · exact absurd h1y hc16
                  · have hyR : y ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hveq ▸ hyC⟩
                    rw [hw'_eq, Finset.mem_singleton] at hyR; exact absurd (hyR ▸ h1y.symm) hw1'
                have hc := (Finset.card_le_card hsub1).trans Finset.card_le_two
                rw [H'.card_neighborFinset_eq_degree] at hc; omega
              exact h_dom_C' (C'.f 0) (C'.f 1) (C'.f 2) (C'.f 4) hC'cd
                (by
                  have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G hc12') (Finset.mem_insert_self _ _) hc14.symm
                  have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hc01'
                  convert h2 using 1; ext z0; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp)
                (Or.inr (Or.inr (Or.inl hw2'))) (fun i => by
                  fin_cases i
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr (Or.inl rfl))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc23'.symm))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc45'.symm))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc60')))))
        rcases hw_2345 with ⟨hw2, hw4⟩ | ⟨hw2, hw5⟩ | ⟨hw3, hw5⟩
        · exact handle_w24 C7 hC7cd rfl hw2 hw4 hw0 hw1 (fun h => h_no_consec7 3 ⟨h, hw4⟩) (fun h => h_no_consec7 4 ⟨hw4, h⟩) hw6
        · -- w' ~ C7.f 2, C7.f 5! Look at C7.f 1 vs C7.f 6 (at least one ≠ c, ≠ d ⇒ deg ≥ 3)!
          have h_w25_side : ∀ (C' : CycleVec H' 7), (C'.f 0).1 = c ∨ (C'.f 0).1 = d →
              C'.verts = C7.verts → H'.Adj w' (C'.f 2) → H'.Adj w' (C'.f 5) →
              ¬ H'.Adj w' (C'.f 0) → ¬ H'.Adj w' (C'.f 1) → ¬ H'.Adj w' (C'.f 6) →
              3 ≤ H'.degree (C'.f 1) → IsTraceable G ∨ (6 : ℝ) ≤ Ls G := fun C' hC'cd hveq hw2' hw5' hw0' hw1' hw6' h1d3 => by
            have hc01' : H'.Adj (C'.f 0) (C'.f 1) := C'.adj 0
            have hc12' : H'.Adj (C'.f 1) (C'.f 2) := C'.adj 1
            have hc23' : H'.Adj (C'.f 2) (C'.f 3) := C'.adj 2
            have hc34' : H'.Adj (C'.f 3) (C'.f 4) := C'.adj 3
            have hc45' : H'.Adj (C'.f 4) (C'.f 5) := C'.adj 4
            have hc56' : H'.Adj (C'.f 5) (C'.f 6) := C'.adj 5
            have hc60' : H'.Adj (C'.f 6) (C'.f 0) := C'.adj 6
            by_cases hc13 : H'.Adj (C'.f 1) (C'.f 3)
            · let g : Fin 8 → V := ![ (C'.f 0).1, (C'.f 6).1, (C'.f 5).1, w'.1, (C'.f 2).1, (C'.f 1).1, (C'.f 3).1, (C'.f 4).1 ]
              have hginj : Function.Injective g := fun x y hxy => by
                fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                  first | rfl | exact absurd (by have hsub := Subtype.ext hxy; subst hsub; rw [← hveq]; exact C'.mem_verts.mpr ⟨_, rfl⟩) hw'_not | (have := congrArg Fin.val (C'.inj (Subtype.ext hxy)); dsimp at this; omega)
              have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
                fin_cases t <;> first | exact hc60'.symm | exact hc56'.symm | exact hw5'.symm | exact hw2' | exact hc12'.symm | exact hc13 | exact hc34'
              let Q : PathVec G 7 := ⟨g, hginj, hgadj⟩
              exact Or.inl (h_tr_of_hp (C'.f 0).1 (C'.f 0).2 hC'cd ⟨Q, fun i => by fin_cases i <;> first | exact (C'.f _).2 | exact w'.2, fun v hv => by
                by_cases hvw : (⟨v, hv⟩ : (C1' : Set V)) = w'
                · exact ⟨3, by dsimp [Q, g]; exact congrArg Subtype.val hvw.symm⟩
                · have hvC' : (⟨v, hv⟩ : (C1' : Set V)) ∈ C'.verts := by
                    rw [hveq]; by_contra hnot
                    have hm : (⟨v, hv⟩ : (C1' : Set V)) ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
                    rw [hw'_eq, Finset.mem_singleton] at hm; exact hvw hm
                  obtain ⟨t, ht⟩ := C'.mem_verts.mp hvC'
                  have htv : (C'.f t).1 = v := congrArg Subtype.val ht
                  fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨5, htv⟩ | exact ⟨4, htv⟩ | exact ⟨6, htv⟩ | exact ⟨7, htv⟩ | exact ⟨2, htv⟩ | exact ⟨1, htv⟩, rfl⟩)
            · by_cases hc14 : H'.Adj (C'.f 1) (C'.f 4)
              · let g : Fin 8 → V := ![ (C'.f 0).1, (C'.f 6).1, (C'.f 5).1, w'.1, (C'.f 2).1, (C'.f 3).1, (C'.f 4).1, (C'.f 1).1 ]
                have hginj : Function.Injective g := fun x y hxy => by
                  fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                    first | rfl | exact absurd (by have hsub := Subtype.ext hxy; subst hsub; rw [← hveq]; exact C'.mem_verts.mpr ⟨_, rfl⟩) hw'_not | (have := congrArg Fin.val (C'.inj (Subtype.ext hxy)); dsimp at this; omega)
                have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
                  fin_cases t <;> first | exact hc60'.symm | exact hc56'.symm | exact hw5'.symm | exact hw2' | exact hc23' | exact hc34' | exact hc14.symm
                let Q : PathVec G 7 := ⟨g, hginj, hgadj⟩
                exact Or.inl (h_tr_of_hp (C'.f 0).1 (C'.f 0).2 hC'cd ⟨Q, fun i => by fin_cases i <;> first | exact (C'.f _).2 | exact w'.2, fun v hv => by
                  by_cases hvw : (⟨v, hv⟩ : (C1' : Set V)) = w'
                  · exact ⟨3, by dsimp [Q, g]; exact congrArg Subtype.val hvw.symm⟩
                  · have hvC' : (⟨v, hv⟩ : (C1' : Set V)) ∈ C'.verts := by
                      rw [hveq]; by_contra hnot
                      have hm : (⟨v, hv⟩ : (C1' : Set V)) ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
                      rw [hw'_eq, Finset.mem_singleton] at hm; exact hvw hm
                    obtain ⟨t, ht⟩ := C'.mem_verts.mp hvC'
                    have htv : (C'.f t).1 = v := congrArg Subtype.val ht
                    fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨7, htv⟩ | exact ⟨4, htv⟩ | exact ⟨5, htv⟩ | exact ⟨6, htv⟩ | exact ⟨2, htv⟩ | exact ⟨1, htv⟩, rfl⟩)
              · by_cases hc16 : H'.Adj (C'.f 1) (C'.f 6)
                · let g : Fin 8 → V := ![ (C'.f 0).1, (C'.f 1).1, (C'.f 6).1, (C'.f 5).1, w'.1, (C'.f 2).1, (C'.f 3).1, (C'.f 4).1 ]
                  have hginj : Function.Injective g := fun x y hxy => by
                    fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                      first | rfl | exact absurd (by have hsub := Subtype.ext hxy; subst hsub; rw [← hveq]; exact C'.mem_verts.mpr ⟨_, rfl⟩) hw'_not | (have := congrArg Fin.val (C'.inj (Subtype.ext hxy)); dsimp at this; omega)
                  have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
                    fin_cases t <;> first | exact hc01' | exact hc16 | exact hc56'.symm | exact hw5'.symm | exact hw2' | exact hc23' | exact hc34'
                  let Q : PathVec G 7 := ⟨g, hginj, hgadj⟩
                  exact Or.inl (h_tr_of_hp (C'.f 0).1 (C'.f 0).2 hC'cd ⟨Q, fun i => by fin_cases i <;> first | exact (C'.f _).2 | exact w'.2, fun v hv => by
                    by_cases hvw : (⟨v, hv⟩ : (C1' : Set V)) = w'
                    · exact ⟨4, by dsimp [Q, g]; exact congrArg Subtype.val hvw.symm⟩
                    · have hvC' : (⟨v, hv⟩ : (C1' : Set V)) ∈ C'.verts := by
                        rw [hveq]; by_contra hnot
                        have hm : (⟨v, hv⟩ : (C1' : Set V)) ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
                        rw [hw'_eq, Finset.mem_singleton] at hm; exact hvw hm
                      obtain ⟨t, ht⟩ := C'.mem_verts.mp hvC'
                      have htv : (C'.f t).1 = v := congrArg Subtype.val ht
                      fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨1, htv⟩ | exact ⟨5, htv⟩ | exact ⟨6, htv⟩ | exact ⟨7, htv⟩ | exact ⟨3, htv⟩ | exact ⟨2, htv⟩, rfl⟩)
                · have hc15 : H'.Adj (C'.f 1) (C'.f 5) := by
                    by_contra hno15
                    have hsub1 : H'.neighborFinset (C'.f 1) ⊆ {C'.f 0, C'.f 2} := fun y hy => by
                      have h1y := (H'.mem_neighborFinset _ _).mp hy
                      by_cases hyC : y ∈ C'.verts
                      · obtain ⟨t, rfl⟩ := C'.mem_verts.mp hyC
                        fin_cases t
                        · simp
                        · exact absurd h1y (H'.loopless.irrefl _)
                        · simp
                        · exact absurd h1y hc13
                        · exact absurd h1y hc14
                        · exact absurd h1y hno15
                        · exact absurd h1y hc16
                      · have hyR : y ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hveq ▸ hyC⟩
                        rw [hw'_eq, Finset.mem_singleton] at hyR; exact absurd (hyR ▸ h1y.symm) hw1'
                    have hc := (Finset.card_le_card hsub1).trans Finset.card_le_two
                    rw [H'.card_neighborFinset_eq_degree] at hc; omega
                  refine h_conn4 (C'.f 0).1 (C'.f 1).1 (C'.f 5).1 (C'.f 4).1 (C'.f 0).2 (C'.f 1).2 (C'.f 5).2 (C'.f 4).2
                    (hC'cd.imp (fun h => by rw [h]; simp) (fun h => by rw [h]; simp))
                    (h_conn_path4 _ _ _ _ hc01' hc15 hc45'.symm) (fun v hv => by
                      by_cases hvw : (⟨v, hv⟩ : (C1' : Set V)) = w'
                      · rw [show v = w'.1 from congrArg Subtype.val hvw]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw5'))))))
                      · have hvC' : (⟨v, hv⟩ : (C1' : Set V)) ∈ C'.verts := by
                          rw [hveq]; by_contra hnot
                          have hm : (⟨v, hv⟩ : (C1' : Set V)) ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
                          rw [hw'_eq, Finset.mem_singleton] at hm; exact hvw hm
                        obtain ⟨t, ht⟩ := C'.mem_verts.mp hvC'
                        rw [show v = (C'.f t).1 from congrArg Subtype.val ht.symm]
                        fin_cases t
                        · exact Or.inl rfl
                        · exact Or.inr (Or.inl rfl)
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc12'.symm)))))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc34'))))))
                        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                        · exact Or.inr (Or.inr (Or.inl rfl))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc60')))))
          by_cases h1deg : 3 ≤ H'.degree (C7.f 1)
          · exact h_w25_side C7 hC7cd rfl hw2 hw5 hw0 hw1 hw6 h1deg
          · have h6deg : 3 ≤ H'.degree (C7.f 6) := by
              have h1_eq2 : (C7.f 1).1 = c ∨ (C7.f 1).1 = d := by
                by_contra hno; push Not at hno
                have := hmin_C1' (C7.f 1).1 (C7.f 1).2 hno.1 hno.2; rw [← hH'deg] at this; omega
              have h6_ne_0 : (C7.f 6).1 ≠ (C7.f 0).1 := fun h => by have := congrArg Fin.val (C7.inj (Subtype.ext h)); simp at this
              have h6_ne_1 : (C7.f 6).1 ≠ (C7.f 1).1 := fun h => by have := congrArg Fin.val (C7.inj (Subtype.ext h)); simp at this
              rw [hH'deg]; apply hmin_C1' _ (C7.f 6).2 <;> intro h
              · rcases hC7cd with h0c | h0d
                · exact h6_ne_0 (h.trans h0c.symm)
                · rcases h1_eq2 with h1c | h1d
                  · exact h6_ne_1 (h.trans h1c.symm)
                  · exact absurd (h0d.trans h1d.symm) (fun h' => by have := congrArg Fin.val (C7.inj (Subtype.ext h')); simp at this)
              · rcases hC7cd with h0c | h0d
                · rcases h1_eq2 with h1c | h1d
                  · exact absurd (h0c.trans h1c.symm) (fun h' => by have := congrArg Fin.val (C7.inj (Subtype.ext h')); simp at this)
                  · exact h6_ne_1 (h.trans h1d.symm)
                · exact h6_ne_0 (h.trans h0d.symm)
            let C7r : CycleVec H' 7 :=
              { hm := by omega
                f := fun t => C7.f ⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩
                inj := fun x y hxy => Fin.ext (by
                  have h := congrArg Fin.val (C7.inj hxy); dsimp at h
                  have hx := x.2; have hy := y.2; omega)
                adj := fun t => by
                  have hcases : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 ∨ t.1 = 6 := by have := t.2; omega
                  rcases hcases with ht | ht | ht | ht | ht | ht | ht
                  · rw [show (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 0 from Fin.ext (by simp [ht]),
                        show (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 6 from Fin.ext (by simp [ht])]; exact hc60.symm
                  · rw [show (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 6 from Fin.ext (by simp [ht]),
                        show (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 5 from Fin.ext (by simp [ht])]; exact hc56.symm
                  · rw [show (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 5 from Fin.ext (by simp [ht]),
                        show (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 4 from Fin.ext (by simp [ht])]; exact hc45.symm
                  · rw [show (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 4 from Fin.ext (by simp [ht]),
                        show (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 3 from Fin.ext (by simp [ht])]; exact hc34.symm
                  · rw [show (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 3 from Fin.ext (by simp [ht]),
                        show (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 2 from Fin.ext (by simp [ht])]; exact hc23.symm
                  · rw [show (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 2 from Fin.ext (by simp [ht]),
                        show (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 1 from Fin.ext (by simp [ht])]; exact hc12.symm
                  · rw [show (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 1 from Fin.ext (by simp [ht]),
                        show (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 0 from Fin.ext (by simp [ht])]; exact hc01.symm }
            have hC7r_verts : C7r.verts = C7.verts := by
              ext z0; simp only [CycleVec.mem_verts]
              constructor
              · rintro ⟨i, hi⟩; exact ⟨_, hi⟩
              · rintro ⟨i, hi⟩; exact ⟨⟨(7 - i.1) % 7, Nat.mod_lt _ (by omega)⟩, by
                  dsimp [C7r]; have heq : (⟨(7 - (7 - i.1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = i := by fin_cases i <;> rfl
                  rw [heq]; exact hi⟩
            exact h_w25_side C7r (by simpa [C7r] using hC7cd) hC7r_verts (by simpa [C7r] using hw5) (by simpa [C7r] using hw2)
              (by simpa [C7r] using hw0) (by simpa [C7r] using hw6) (by simpa [C7r] using hw1) (by
                have h16 : C7r.f 1 = C7.f 6 := by simpa [C7r]
                rw [h16]; exact h6deg)
        · -- w' ~ C7.f 3, C7.f 5 ⇒ handle_w24 on C7.reverse!
          let C7r : CycleVec H' 7 :=
            { hm := by omega
              f := fun t => C7.f ⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩
              inj := fun x y hxy => Fin.ext (by
                have h := congrArg Fin.val (C7.inj hxy); dsimp at h
                have hx := x.2; have hy := y.2; omega)
              adj := fun t => by
                have hcases : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 ∨ t.1 = 6 := by have := t.2; omega
                rcases hcases with ht | ht | ht | ht | ht | ht | ht
                · rw [show (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 0 from Fin.ext (by simp [ht]),
                      show (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 6 from Fin.ext (by simp [ht])]; exact hc60.symm
                · rw [show (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 6 from Fin.ext (by simp [ht]),
                      show (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 5 from Fin.ext (by simp [ht])]; exact hc56.symm
                · rw [show (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 5 from Fin.ext (by simp [ht]),
                      show (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 4 from Fin.ext (by simp [ht])]; exact hc45.symm
                · rw [show (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 4 from Fin.ext (by simp [ht]),
                      show (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 3 from Fin.ext (by simp [ht])]; exact hc34.symm
                · rw [show (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 3 from Fin.ext (by simp [ht]),
                      show (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 2 from Fin.ext (by simp [ht])]; exact hc23.symm
                · rw [show (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 2 from Fin.ext (by simp [ht]),
                      show (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 1 from Fin.ext (by simp [ht])]; exact hc12.symm
                · rw [show (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 1 from Fin.ext (by simp [ht]),
                      show (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 0 from Fin.ext (by simp [ht])]; exact hc01.symm }
          have hC7r_verts : C7r.verts = C7.verts := by
            ext z0; simp only [CycleVec.mem_verts]
            constructor
            · rintro ⟨i, hi⟩; exact ⟨_, hi⟩
            · rintro ⟨i, hi⟩; exact ⟨⟨(7 - i.1) % 7, Nat.mod_lt _ (by omega)⟩, by
                dsimp [C7r]; have heq : (⟨(7 - (7 - i.1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = i := by fin_cases i <;> rfl
                rw [heq]; exact hi⟩
          exact handle_w24 C7r (by simpa [C7r] using hC7cd) hC7r_verts (by simpa [C7r] using hw5) (by simpa [C7r] using hw3)
            (by simpa [C7r] using hw0) (by simpa [C7r] using hw6) (fun h => h_no_consec7 3 ⟨hw3, by simpa [C7r, nextIdx] using h⟩)
            (fun h => h_no_consec7 2 ⟨by simpa [C7r, nextIdx] using h, hw3⟩) (by simpa [C7r] using hw1)


set_option maxHeartbeats 1200000 in
private lemma m0_1_n12_twin_k6_noncyc
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1' : Finset V) (c d : V) (hcd : c ≠ d) (hcC : c ∈ C1') (hdC : d ∈ C1')
    (hC1'card : C1'.card = 8) (hC1'conn : IsConnectedSet G C1')
    (hmin_C1' : ∀ v ∈ C1', v ≠ c → v ≠ d → 3 ≤ (G.neighborFinset v ∩ C1').card)
    (hc2 : 2 ≤ (G.neighborFinset c ∩ C1').card) (hd2 : 2 ≤ (G.neighborFinset d ∩ C1').card)
    (h_ls6_of_D' : ∀ D' ⊆ C1', D'.card ≤ 4 → (c ∈ D' ∨ d ∈ D') →
      IsConnectedSet G D' → (∀ v ∈ C1', ∃ x ∈ D', x ∈ closedN G v) → (6 : ℝ) ≤ Ls G)
    (h_tr_of_hp : ∀ x₀ ∈ C1', (x₀ = c ∨ x₀ = d) →
      (∃ P : PathVec G 7, (∀ i, P.f i ∈ C1') ∧ (∀ v ∈ C1', ∃ i, P.f i = v) ∧ P.f 0 = x₀) →
      IsTraceable G)
    (hc3 : ¬ 3 ≤ (G.neighborFinset c ∩ C1').card)
    (hd3 : ¬ 3 ≤ (G.neighborFinset d ∩ C1').card)
    (hcd_adj : ¬ G.Adj c d)
    {k : ℕ} (hmaxH : ∀ k', PathVec (G.induce (C1' : Set V)) k' → k' ≤ k) (hk6eq : k = 6)
    (Q6 : PathVec (G.induce (C1' : Set V)) 6)
    (hQ6_no : ∀ y : (C1' : Set V), y ∉ Set.range Q6.f → ¬ (G.induce (C1' : Set V)).Adj (Q6.f 0) y ∧ ¬ (G.induce (C1' : Set V)).Adj (Q6.f 6) y)
    (h06_not : ¬ (G.induce (C1' : Set V)).Adj (Q6.f 0) (Q6.f 6))
    (hQ0cd : (Q6.f 0).1 = c ∨ (Q6.f 0).1 = d) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
  haveI : Nonempty (C1' : Set V) := Finset.Nonempty.to_subtype (Finset.card_pos.mp (by omega : 0 < C1'.card))
  let H' := G.induce (C1' : Set V)
  have hH'conn : H'.Connected := induce_connected_of_isConnectedSet hC1'conn
  have hH'card : Fintype.card (C1' : Set V) = 8 := by simp only [Finset.coe_sort_coe, Fintype.card_coe, hC1'card]
  have hH'deg : ∀ v : (C1' : Set V), H'.degree v = (G.neighborFinset v.1 ∩ C1').card :=
    induce_degree_eq_card_inter C1'
  have hc_eq2 : H'.degree ⟨c, hcC⟩ = 2 := by rw [hH'deg]; dsimp only; omega
  have hd_eq2 : H'.degree ⟨d, hdC⟩ = 2 := by rw [hH'deg]; dsimp only; omega
  have hH'deg2 : ∀ v : (C1' : Set V), 2 ≤ H'.degree v := fun v => by
    rw [hH'deg]
    by_cases hvc : v.1 = c
    · rw [hvc]; exact hc2
    · by_cases hvd : v.1 = d
      · rw [hvd]; exact hd2
      · exact (hmin_C1' v.1 v.2 hvc hvd).trans' (by omega)
  have h_conn4 : ∀ x0 x1 x2 x3 : V, x0 ∈ C1' → x1 ∈ C1' → x2 ∈ C1' → x3 ∈ C1' →
      (c ∈ ({x0, x1, x2, x3} : Finset V) ∨ d ∈ ({x0, x1, x2, x3} : Finset V)) →
      IsConnectedSet G {x0, x1, x2, x3} →
      (∀ v ∈ C1', v = x0 ∨ v = x1 ∨ v = x2 ∨ v = x3 ∨ G.Adj v x0 ∨ G.Adj v x1 ∨ G.Adj v x2 ∨ G.Adj v x3) →
      IsTraceable G ∨ (6 : ℝ) ≤ Ls G := fun x0 x1 x2 x3 hx0 hx1 hx2 hx3 hcdm hconn hdom => by
    refine Or.inr (h_ls6_of_D' {x0, x1, x2, x3} (fun w hw => ?_) ?_ hcdm hconn (fun v hv => ?_))
    · rcases Finset.mem_insert.mp hw with rfl | hw1; exact hx0
      rcases Finset.mem_insert.mp hw1 with rfl | hw2; exact hx1
      rcases Finset.mem_insert.mp hw2 with rfl | hw3; exact hx2
      rw [Finset.mem_singleton.mp hw3]; exact hx3
    · have := Finset.card_insert_le x0 {x1, x2, x3}; have := Finset.card_insert_le x1 {x2, x3}
      have := Finset.card_insert_le x2 {x3}; rw [Finset.card_singleton] at *; omega
    · rcases hdom v hv with h | h | h | h | h0 | h1 | h2 | h3
      · exact ⟨x0, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x1, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x2, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x3, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x0, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x0).mpr h0)⟩
      · exact ⟨x1, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr h1)⟩
      · exact ⟨x2, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr h2)⟩
      · exact ⟨x3, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x3).mpr h3)⟩
  have h_conn_path4 : ∀ x0 x1 x2 x3 : V, G.Adj x0 x1 → G.Adj x1 x2 → G.Adj x2 x3 →
      IsConnectedSet G {x0, x1, x2, x3} := fun x0 x1 x2 x3 h01 h12 h23 =>
    isConnectedSet_insert_of_adj G (isConnectedSet_triple_of_adj G h12 h23) (Finset.mem_insert_self x1 _) h01
  have h_conn_star4 : ∀ x0 x1 x2 x3 : V, G.Adj x0 x1 → G.Adj x0 x2 → G.Adj x0 x3 →
      IsConnectedSet G {x0, x1, x2, x3} := fun x0 x1 x2 x3 h01 h02 h03 => by
    have h1 : IsConnectedSet G {x0, x2, x3} :=
      isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G h03) (Finset.mem_insert_self x0 _) h02.symm |> fun h => by
        convert h using 1; ext w; simp [or_left_comm]
    have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self x0 _) h01.symm
    convert h2 using 1; ext w; simp [or_left_comm]

  let R6 := Finset.univ \ Finset.univ.image Q6.f
  have hR6card : R6.card = 1 := by
    have hc : (Finset.univ.image Q6.f).card = 7 := by rw [Finset.card_image_of_injective _ Q6.inj, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hH'card, hc]
  obtain ⟨w6, hw6_eq⟩ := Finset.card_eq_one.mp hR6card
  have hw6_not : w6 ∉ Set.range Q6.f := fun ⟨t, ht⟩ => by
    have hm : w6 ∈ R6 := hw6_eq ▸ Finset.mem_singleton_self w6
    exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)
  have hQ6surj : ∀ y : (C1' : Set V), y = w6 ∨ ∃ i : Fin 7, Q6.f i = y := fun y => by
    by_cases hy : y ∈ Set.range Q6.f
    · exact Or.inr hy
    · have hm : y ∈ R6 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
        obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hy ⟨t, ht⟩⟩
      rw [hw6_eq, Finset.mem_singleton] at hm; exact Or.inl hm
  have hq01 : H'.Adj (Q6.f 0) (Q6.f 1) := Q6.adj 0
  have hq12 : H'.Adj (Q6.f 1) (Q6.f 2) := Q6.adj 1
  have hq23 : H'.Adj (Q6.f 2) (Q6.f 3) := Q6.adj 2
  have hq34 : H'.Adj (Q6.f 3) (Q6.f 4) := Q6.adj 3
  have hq45 : H'.Adj (Q6.f 4) (Q6.f 5) := Q6.adj 4
  have hq56 : H'.Adj (Q6.f 5) (Q6.f 6) := Q6.adj 5
  have hQ0_deg2 : H'.degree (Q6.f 0) = 2 := by
    rcases hQ0cd with h0c | h0d
    · rw [show Q6.f 0 = ⟨c, hcC⟩ from Subtype.ext h0c]; exact hc_eq2
    · rw [show Q6.f 0 = ⟨d, hdC⟩ from Subtype.ext h0d]; exact hd_eq2
  have hQ0_sub : H'.neighborFinset (Q6.f 0) ⊆ {Q6.f 1, Q6.f 2, Q6.f 3, Q6.f 4, Q6.f 5} := fun y hy => by
    have h0y := (H'.mem_neighborFinset _ _).mp hy
    rcases hQ6surj y with rfl | ⟨t, rfl⟩
    · exact absurd h0y (hQ6_no y hw6_not).1
    · fin_cases t
      · exact absurd h0y (H'.loopless.irrefl _)
      · simp
      · simp
      · simp
      · simp
      · simp
      · exact absurd h0y h06_not
  have hQ0_hit2345 : H'.Adj (Q6.f 0) (Q6.f 2) ∨ H'.Adj (Q6.f 0) (Q6.f 3) ∨
      H'.Adj (Q6.f 0) (Q6.f 4) ∨ H'.Adj (Q6.f 0) (Q6.f 5) := by
    by_contra hno; push Not at hno
    have hsub1 : H'.neighborFinset (Q6.f 0) ⊆ {Q6.f 1} := fun y hy => by
      have hy' := hQ0_sub hy; have h0y := (H'.mem_neighborFinset _ _).mp hy
      rcases Finset.mem_insert.mp hy' with rfl | hy1; simp
      rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd h0y hno.1
      rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd h0y hno.2.1
      rcases Finset.mem_insert.mp hy3 with rfl | hy4; exact absurd h0y hno.2.2.1
      rw [Finset.mem_singleton.mp hy4] at h0y; exact absurd h0y hno.2.2.2
    have hc := (Finset.card_le_card hsub1).trans (by simp : ({Q6.f 1} : Finset _).card ≤ 1)
    rw [H'.card_neighborFinset_eq_degree] at hc; omega
  have hw6_sub : H'.neighborFinset w6 ⊆ {Q6.f 1, Q6.f 2, Q6.f 3, Q6.f 4, Q6.f 5} := fun y hy => by
    have hwy := (H'.mem_neighborFinset w6 y).mp hy
    rcases hQ6surj y with rfl | ⟨t, rfl⟩
    · exact absurd hwy (H'.loopless.irrefl _)
    · fin_cases t
      · exact absurd hwy.symm (hQ6_no w6 hw6_not).1
      · simp
      · simp
      · simp
      · simp
      · simp
      · exact absurd hwy.symm (hQ6_no w6 hw6_not).2
  have hw6_234 : H'.Adj w6 (Q6.f 2) ∨ H'.Adj w6 (Q6.f 3) ∨ H'.Adj w6 (Q6.f 4) ∨ (H'.Adj w6 (Q6.f 1) ∧ H'.Adj w6 (Q6.f 5)) := by
    by_cases h2 : H'.Adj w6 (Q6.f 2); exact Or.inl h2
    by_cases h3 : H'.Adj w6 (Q6.f 3); exact Or.inr (Or.inl h3)
    by_cases h4 : H'.Adj w6 (Q6.f 4); exact Or.inr (Or.inr (Or.inl h4))
    have hsub15 : H'.neighborFinset w6 ⊆ {Q6.f 1, Q6.f 5} := fun y hy => by
      have hy' := hw6_sub hy; have hwy := (H'.mem_neighborFinset w6 y).mp hy
      rcases Finset.mem_insert.mp hy' with rfl | hy1; simp
      rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd hwy h2
      rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd hwy h3
      rcases Finset.mem_insert.mp hy3 with rfl | hy4; exact absurd hwy h4
      rw [Finset.mem_singleton.mp hy4]; simp
    have h1 : H'.Adj w6 (Q6.f 1) := by
      by_contra hno1
      have hsub5 : H'.neighborFinset w6 ⊆ {Q6.f 5} := fun y hy => by
        have hy' := hsub15 hy; have hwy := (H'.mem_neighborFinset w6 y).mp hy
        rcases Finset.mem_insert.mp hy' with rfl | hy2; exact absurd hwy hno1; exact hy2
      have hc := (Finset.card_le_card hsub5).trans (by simp : ({Q6.f 5} : Finset _).card ≤ 1)
      rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 w6; omega
    have h5 : H'.Adj w6 (Q6.f 5) := by
      by_contra hno5
      have hsub1 : H'.neighborFinset w6 ⊆ {Q6.f 1} := fun y hy => by
        have hy' := hsub15 hy; have hwy := (H'.mem_neighborFinset w6 y).mp hy
        rcases Finset.mem_insert.mp hy' with rfl | hy2; simp
        rw [Finset.mem_singleton.mp hy2] at hwy; exact absurd hwy hno5
      have hc := (Finset.card_le_card hsub1).trans (by simp : ({Q6.f 1} : Finset _).card ≤ 1)
      rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 w6; omega
    exact Or.inr (Or.inr (Or.inr ⟨h1, h5⟩))
  have hw6_345 : H'.Adj w6 (Q6.f 3) ∨ H'.Adj w6 (Q6.f 4) ∨ H'.Adj w6 (Q6.f 5) := by
    by_cases h3 : H'.Adj w6 (Q6.f 3); exact Or.inl h3
    by_cases h4 : H'.Adj w6 (Q6.f 4); exact Or.inr (Or.inl h4)
    by_cases h5 : H'.Adj w6 (Q6.f 5); exact Or.inr (Or.inr h5)
    exfalso
    have hno12 : ¬ (H'.Adj w6 (Q6.f 1) ∧ H'.Adj w6 (Q6.f 2)) := fun ⟨h1, h2⟩ =>
      max_path_no_consec_adj Q6 (fun k' P' => by have := hmaxH k' P'; omega) hw6_not ⟨1, by omega⟩ h1 h2
    have hsub12 : H'.neighborFinset w6 ⊆ {Q6.f 1, Q6.f 2} := fun y hy => by
      have hy' := hw6_sub hy; have hwy := (H'.mem_neighborFinset w6 y).mp hy
      rcases Finset.mem_insert.mp hy' with rfl | hy1; simp
      rcases Finset.mem_insert.mp hy1 with rfl | hy2; simp
      rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd hwy h3
      rcases Finset.mem_insert.mp hy3 with rfl | hy4; exact absurd hwy h4
      rw [Finset.mem_singleton.mp hy4] at hwy; exact absurd hwy h5
    by_cases h1 : H'.Adj w6 (Q6.f 1)
    · have hsub1 : H'.neighborFinset w6 ⊆ {Q6.f 1} := fun y hy => by
        have hy' := hsub12 hy; have hwy := (H'.mem_neighborFinset w6 y).mp hy
        rcases Finset.mem_insert.mp hy' with rfl | hy2; simp
        rw [Finset.mem_singleton.mp hy2] at hwy; exact absurd ⟨h1, hwy⟩ hno12
      have hc := (Finset.card_le_card hsub1).trans (by simp : ({Q6.f 1} : Finset _).card ≤ 1)
      rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 w6; omega
    · have hsub2 : H'.neighborFinset w6 ⊆ {Q6.f 2} := fun y hy => by
        have hy' := hsub12 hy; have hwy := (H'.mem_neighborFinset w6 y).mp hy
        rcases Finset.mem_insert.mp hy' with rfl | hy2; exact absurd hwy h1; exact hy2
      have hc := (Finset.card_le_card hsub2).trans (by simp : ({Q6.f 2} : Finset _).card ≤ 1)
      rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 w6; omega
  have hQ_dom : ∀ x0 x1 x2 x3 : (C1' : Set V),
      ((x0).1 = c ∨ (x0).1 = d) → IsConnectedSet G {x0.1, x1.1, x2.1, x3.1} →
      (H'.Adj w6 x0 ∨ H'.Adj w6 x1 ∨ H'.Adj w6 x2 ∨ H'.Adj w6 x3) →
      (∀ i : Fin 7, Q6.f i = x0 ∨ Q6.f i = x1 ∨ Q6.f i = x2 ∨ Q6.f i = x3 ∨
        H'.Adj (Q6.f i) x0 ∨ H'.Adj (Q6.f i) x1 ∨ H'.Adj (Q6.f i) x2 ∨ H'.Adj (Q6.f i) x3) →
      IsTraceable G ∨ (6 : ℝ) ≤ Ls G := fun x0 x1 x2 x3 hx0 hconn hwdom hqdom => by
    refine h_conn4 x0.1 x1.1 x2.1 x3.1 x0.2 x1.2 x2.2 x3.2
      (hx0.imp (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)) hconn (fun v hv => ?_)
    rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
    · rw [show v = w6.1 from congrArg Subtype.val hvw]
      rcases hwdom with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
    · rw [show v = (Q6.f t).1 from congrArg Subtype.val ht.symm]
      rcases hqdom t with h | h | h | h | h | h | h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (Or.inl (congrArg Subtype.val h))
      · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  rcases hQ0_hit2345 with h02 | h03 | h04 | h05
  · -- Q6.f 0 ~ Q6.f 2 ⇒ try {0, 2, 3, 4} (or 8-path if w6={1,5} ∧ Q6.f 6={1,5})!
    by_cases hw234 : H'.Adj w6 (Q6.f 2) ∨ H'.Adj w6 (Q6.f 3) ∨ H'.Adj w6 (Q6.f 4)
    · by_cases h6_234 : H'.Adj (Q6.f 6) (Q6.f 2) ∨ H'.Adj (Q6.f 6) (Q6.f 3) ∨ H'.Adj (Q6.f 6) (Q6.f 4)
      · exact hQ_dom (Q6.f 0) (Q6.f 2) (Q6.f 3) (Q6.f 4) hQ0cd (h_conn_path4 _ _ _ _ h02 hq23 hq34)
          (Or.inr hw234) (fun i => by
          fin_cases i
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq01.symm))))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq45.symm))))))
          · rcases h6_234 with h62 | h63 | h64
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h62)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h63))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h64)))))))
      · -- ¬ Q6.f 6 ~ {2,3,4}, ¬ Q6.f 6 ~ {0, w6}, deg(6) ≥ 2 ⇒ Q6.f 6 ~ Q6.f 1 (and 5)!
        have h61 : H'.Adj (Q6.f 6) (Q6.f 1) := by
          by_contra hno61; push Not at h6_234
          have hsub6 : H'.neighborFinset (Q6.f 6) ⊆ {Q6.f 5} := fun y hy => by
            have h6y := (H'.mem_neighborFinset _ _).mp hy
            rcases hQ6surj y with hyw | ⟨t, rfl⟩
            · rw [hyw] at h6y; exact absurd h6y (hQ6_no w6 hw6_not).2
            · fin_cases t
              · exact absurd h6y.symm h06_not
              · exact absurd h6y hno61
              · exact absurd h6y h6_234.1
              · exact absurd h6y h6_234.2.1
              · exact absurd h6y h6_234.2.2
              · simp
              · exact absurd h6y (H'.loopless.irrefl _)
          have hc := (Finset.card_le_card hsub6).trans (by simp : ({Q6.f 5} : Finset _).card ≤ 1)
          rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 (Q6.f 6); omega
        -- With Q6.f 6 ~ Q6.f 1 and w6 ~ {2,3,4}: check if {Q6.f 0, Q6.f 1, Q6.f 2, ...}?
        -- Wait: if w6 ~ Q6.f 2: {0, 1, 2, 3} dominates 0, 1, 2, 3, 4, 6(via 1!), w6(via 2!) — ONLY MISSES 5!
        --Wait: if w6 ~ Q6.f 2, {0, 2, 3, 4} missed 6; what about {0, 1, 5, 6}? Not conn unless 1~5 or 6~2!
        -- Wait: {0, 1, 6, 5} (0 ~ 1 ~ 6 ~ 5!) dominates 0, 1, 2(1), 4(5), 5, 6 — ONLY MISSES 3 and w6!
        -- What if w6 ~ 3: {0, 1, 6, 3}? Not conn. What if w6 ~ 4: [0, 2, 3, 4, w6] — wait:
        -- Q6.f 6 ~ Q6.f 1 ALREADY gives [Q6.f 0, Q6.f 2, Q6.f 3, Q6.f 4, Q6.f 5, Q6.f 6, Q6.f 1] (7-path from Q6.f 0)!
        -- And if w6 ~ Q6.f 3 or Q6.f 4 or Q6.f 2:
        -- Wait: if w6 ~ Q6.f 1 (not in hw234, handled below!), what if w6 ~ Q6.f 2, 4? [0, 1, 6, 5, 4, w6, 2, 3]!!
        -- Let's check: w6 ~ Q6.f 2 ⇒ [0, 2, 1, 6, 5, 4, 3] no; w6 ~ Q6.f 1 ⇒ [0, 2, 3, 4, 5, 6, 1, w6] (8-path!!)!
        -- Wait: if ¬ w6 ~ Q6.f 1, then hw234 has w6 ~ {2, 3, 4}, AND w6 has deg ≥ 2 without consec ⇒ w6 ~ {2, 4} OR w6 ~ {3, 5} OR w6 ~ {2, 5}!
        -- Wait: if w6 ~ 5: [w6, 5, 4, 3, 2, 0, 1, 6]? No! [0, 1, 6, 5, w6, ...]:
        -- If w6 ~ 5 ∧ Q6.f 6 ~ 1: [0, 2, 3, 4, 5, w6] no, [0, 1, 6, 5, w6, 2, 3, 4] (if w6 ~ 2 ⇒ 8-path from Q6.f 0!!)!
        -- If w6 ~ 5 ∧ w6 ~ 3: [0, 2, 1, 6, 5, w6, 3, 4] (8-path? Wait 2~1~6~5~w6~3~4: [0, 2, 1, 6, 5, w6, 3, 4] IS AN 8-PATH FROM Q6.f 0!!)!
        -- If w6 ~ 2 ∧ w6 ~ 4: [0, 1, 6, 5, 4, w6, 2, 3] (8-path from Q6.f 0!!)!
        rcases hw6_234 with hw2 | hw3 | hw4 | ⟨hw1, hw5⟩
        · by_cases hw4 : H'.Adj w6 (Q6.f 4)
          · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 1).1, (Q6.f 6).1, (Q6.f 5).1, (Q6.f 4).1, w6.1, (Q6.f 2).1, (Q6.f 3).1]
            have hginj : Function.Injective g := fun x y hxy => by
              fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                  (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
            have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
              fin_cases t <;> first | exact hq01 | exact h61.symm | exact hq56.symm | exact hq45.symm | exact hw4.symm | exact hw2 | exact hq23
            exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
              fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
              fun v hv => by
                rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                · exact ⟨5, congrArg Subtype.val hvw.symm⟩
                · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                  fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨1, htv⟩ | exact ⟨6, htv⟩ | exact ⟨7, htv⟩ | exact ⟨4, htv⟩ | exact ⟨3, htv⟩ | exact ⟨2, htv⟩, rfl⟩)
          · -- ¬ w6 ~ 4, w6 ~ 2 ⇒ w6 ~ 5 (or w6 ~ 1)!
            by_cases hw5 : H'.Adj w6 (Q6.f 5)
            · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 1).1, (Q6.f 6).1, (Q6.f 5).1, w6.1, (Q6.f 2).1, (Q6.f 3).1, (Q6.f 4).1]
              have hginj : Function.Injective g := fun x y hxy => by
                fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                  first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                    (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
              have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
                fin_cases t <;> first | exact hq01 | exact h61.symm | exact hq56.symm | exact hw5.symm | exact hw2 | exact hq23 | exact hq34
              exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
                fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
                fun v hv => by
                  rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                  · exact ⟨4, congrArg Subtype.val hvw.symm⟩
                  · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                    fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨1, htv⟩ | exact ⟨6, htv⟩ | exact ⟨7, htv⟩ | exact ⟨5, htv⟩ | exact ⟨3, htv⟩ | exact ⟨2, htv⟩, rfl⟩)
            · -- ¬ w6 ~ 4, ¬ w6 ~ 5, ¬ w6 ~ 3 (if consec) ⇒ w6 ~ 1!
              by_cases hw1 : H'.Adj w6 (Q6.f 1)
              · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 2).1, (Q6.f 3).1, (Q6.f 4).1, (Q6.f 5).1, (Q6.f 6).1, (Q6.f 1).1, w6.1]
                have hginj : Function.Injective g := fun x y hxy => by
                  fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                    first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                      (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
                have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
                  fin_cases t <;> first | exact h02 | exact hq23 | exact hq34 | exact hq45 | exact hq56 | exact h61 | exact hw1.symm
                exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
                  fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
                  fun v hv => by
                    rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                    · exact ⟨7, congrArg Subtype.val hvw.symm⟩
                    · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                      fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨6, htv⟩ | exact ⟨1, htv⟩ | exact ⟨2, htv⟩ | exact ⟨3, htv⟩ | exact ⟨4, htv⟩ | exact ⟨5, htv⟩, rfl⟩)
              · exfalso
                have hno3 : ¬ H'.Adj w6 (Q6.f 3) := fun h3 => max_path_no_consec_adj Q6 (fun k' P' => by have := hmaxH k' P'; omega) hw6_not ⟨2, by omega⟩ hw2 h3
                have hsub2 : H'.neighborFinset w6 ⊆ {Q6.f 2} := fun y hy => by
                  have hy' := hw6_sub hy; have hwy := (H'.mem_neighborFinset w6 y).mp hy
                  rcases Finset.mem_insert.mp hy' with rfl | hy1; exact absurd hwy hw1
                  rcases Finset.mem_insert.mp hy1 with rfl | hy2; simp
                  rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd hwy hno3
                  rcases Finset.mem_insert.mp hy3 with rfl | hy4; exact absurd hwy hw4
                  rw [Finset.mem_singleton.mp hy4] at hwy; exact absurd hwy hw5
                have hc := (Finset.card_le_card hsub2).trans (by simp : ({Q6.f 2} : Finset _).card ≤ 1)
                rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 w6; omega
        · by_cases hw5 : H'.Adj w6 (Q6.f 5)
          · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 2).1, (Q6.f 1).1, (Q6.f 6).1, (Q6.f 5).1, w6.1, (Q6.f 3).1, (Q6.f 4).1]
            have hginj : Function.Injective g := fun x y hxy => by
              fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                  (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
            have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
              fin_cases t <;> first | exact h02 | exact hq12.symm | exact h61.symm | exact hq56.symm | exact hw5.symm | exact hw3 | exact hq34
            exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
              fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
              fun v hv => by
                rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                · exact ⟨5, congrArg Subtype.val hvw.symm⟩
                · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                  fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨2, htv⟩ | exact ⟨1, htv⟩ | exact ⟨6, htv⟩ | exact ⟨7, htv⟩ | exact ⟨4, htv⟩ | exact ⟨3, htv⟩, rfl⟩)
          · by_cases hw1 : H'.Adj w6 (Q6.f 1)
            · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 2).1, (Q6.f 3).1, (Q6.f 4).1, (Q6.f 5).1, (Q6.f 6).1, (Q6.f 1).1, w6.1]
              have hginj : Function.Injective g := fun x y hxy => by
                fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                  first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                    (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
              have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
                fin_cases t <;> first | exact h02 | exact hq23 | exact hq34 | exact hq45 | exact hq56 | exact h61 | exact hw1.symm
              exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
                fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
                fun v hv => by
                  rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                  · exact ⟨7, congrArg Subtype.val hvw.symm⟩
                  · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                    fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨6, htv⟩ | exact ⟨1, htv⟩ | exact ⟨2, htv⟩ | exact ⟨3, htv⟩ | exact ⟨4, htv⟩ | exact ⟨5, htv⟩, rfl⟩)
            · exfalso
              have hno2 : ¬ H'.Adj w6 (Q6.f 2) := fun h2 => max_path_no_consec_adj Q6 (fun k' P' => by have := hmaxH k' P'; omega) hw6_not ⟨2, by omega⟩ h2 hw3
              have hno4 : ¬ H'.Adj w6 (Q6.f 4) := fun h4 => max_path_no_consec_adj Q6 (fun k' P' => by have := hmaxH k' P'; omega) hw6_not ⟨3, by omega⟩ hw3 h4
              have hsub3 : H'.neighborFinset w6 ⊆ {Q6.f 3} := fun y hy => by
                have hy' := hw6_sub hy; have hwy := (H'.mem_neighborFinset w6 y).mp hy
                rcases Finset.mem_insert.mp hy' with rfl | hy1; exact absurd hwy hw1
                rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd hwy hno2
                rcases Finset.mem_insert.mp hy2 with rfl | hy3; simp
                rcases Finset.mem_insert.mp hy3 with rfl | hy4; exact absurd hwy hno4
                rw [Finset.mem_singleton.mp hy4] at hwy; exact absurd hwy hw5
              have hc := (Finset.card_le_card hsub3).trans (by simp : ({Q6.f 3} : Finset _).card ≤ 1)
              rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 w6; omega
        · -- hw4, and hw6_234 was first match only, wait: if hw4 and ¬ hw1: Q6.f 6 ~ Q6.f 1 gives [0, 1, 6, 5, 4, w6, ...]!
          -- Actually if hw4, we need another neighbor of w6 (in {1, 2}):
          by_cases hw1 : H'.Adj w6 (Q6.f 1)
          · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 2).1, (Q6.f 3).1, (Q6.f 4).1, (Q6.f 5).1, (Q6.f 6).1, (Q6.f 1).1, w6.1]
            have hginj : Function.Injective g := fun x y hxy => by
              fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                  (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
            have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
              fin_cases t <;> first | exact h02 | exact hq23 | exact hq34 | exact hq45 | exact hq56 | exact h61 | exact hw1.symm
            exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
              fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
              fun v hv => by
                rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                · exact ⟨7, congrArg Subtype.val hvw.symm⟩
                · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                  fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨6, htv⟩ | exact ⟨1, htv⟩ | exact ⟨2, htv⟩ | exact ⟨3, htv⟩ | exact ⟨4, htv⟩ | exact ⟨5, htv⟩, rfl⟩)
          · by_cases hw2 : H'.Adj w6 (Q6.f 2)
            · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 1).1, (Q6.f 6).1, (Q6.f 5).1, (Q6.f 4).1, w6.1, (Q6.f 2).1, (Q6.f 3).1]
              have hginj : Function.Injective g := fun x y hxy => by
                fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                  first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                    (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
              have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
                fin_cases t <;> first | exact hq01 | exact h61.symm | exact hq56.symm | exact hq45.symm | exact hw4.symm | exact hw2 | exact hq23
              exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
                fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
                fun v hv => by
                  rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                  · exact ⟨5, congrArg Subtype.val hvw.symm⟩
                  · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                    fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨1, htv⟩ | exact ⟨6, htv⟩ | exact ⟨7, htv⟩ | exact ⟨4, htv⟩ | exact ⟨3, htv⟩ | exact ⟨2, htv⟩, rfl⟩)
            · exfalso
              have hno3 : ¬ H'.Adj w6 (Q6.f 3) := fun h3 => max_path_no_consec_adj Q6 (fun k' P' => by have := hmaxH k' P'; omega) hw6_not ⟨3, by omega⟩ h3 hw4
              have hno5 : ¬ H'.Adj w6 (Q6.f 5) := fun h5 => max_path_no_consec_adj Q6 (fun k' P' => by have := hmaxH k' P'; omega) hw6_not ⟨4, by omega⟩ hw4 h5
              have hsub4 : H'.neighborFinset w6 ⊆ {Q6.f 4} := fun y hy => by
                have hy' := hw6_sub hy; have hwy := (H'.mem_neighborFinset w6 y).mp hy
                rcases Finset.mem_insert.mp hy' with rfl | hy1; exact absurd hwy hw1
                rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd hwy hw2
                rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd hwy hno3
                rcases Finset.mem_insert.mp hy3 with rfl | hy4; simp
                rw [Finset.mem_singleton.mp hy4] at hwy; exact absurd hwy hno5
              have hc := (Finset.card_le_card hsub4).trans (by simp : ({Q6.f 4} : Finset _).card ≤ 1)
              rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 w6; omega
        · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 2).1, (Q6.f 3).1, (Q6.f 4).1, (Q6.f 5).1, (Q6.f 6).1, (Q6.f 1).1, w6.1]
          have hginj : Function.Injective g := fun x y hxy => by
            fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
              first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
          have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
            fin_cases t <;> first | exact h02 | exact hq23 | exact hq34 | exact hq45 | exact hq56 | exact h61 | exact hw1.symm
          exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
            fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
            fun v hv => by
              rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
              · exact ⟨7, congrArg Subtype.val hvw.symm⟩
              · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨6, htv⟩ | exact ⟨1, htv⟩ | exact ⟨2, htv⟩ | exact ⟨3, htv⟩ | exact ⟨4, htv⟩ | exact ⟨5, htv⟩, rfl⟩)
    · -- ¬ w6 ~ {2, 3, 4}, so w6 ~ 1 ∧ w6 ~ 5!
      push Not at hw234
      have hw15 : H'.Adj w6 (Q6.f 1) ∧ H'.Adj w6 (Q6.f 5) := by
        rcases hw6_234 with h | h | h | ⟨h1, h5⟩
        · exact absurd h hw234.1
        · exact absurd h hw234.2.1
        · exact absurd h hw234.2.2
        · exact ⟨h1, h5⟩
      let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 2).1, (Q6.f 3).1, (Q6.f 4).1, (Q6.f 5).1, w6.1, (Q6.f 1).1, (Q6.f 6).1]
      -- Wait: needs 6~1 or {0, 1, 5, 6}? No: if Q6.f 6 hits {1, 2, 3, 4}:
      -- Actually if w6 ~ 1 ∧ w6 ~ 5:
      --   If Q6.f 6 ~ Q6.f 1: 8-path [0, 2, 3, 4, 5, w6, 1, 6]!
      --   If Q6.f 6 ~ Q6.f 2: {0, 2, 3, 5}? No, {0, 2, 1, 5}? Wait {0, 1, 5, 2} (0~2~1, w6~1, 6~2, 5~4, 4~3? No 3 missed)!
      --   Wait: {0, 1, 2, 5}? No! {0, 2, 3, 5}? Not conn! {0, 1, 4, 5}? Not conn!
      --   Look at Q6.f 0 ~ Q6.f 2 ∧ w6 ~ {1, 5}:
      --   If Q6.f 6 ~ Q6.f 1: [0, 2, 3, 4, 5, w6, 1, 6] (8-path from Q6.f 0!!).
      --   If Q6.f 6 ~ Q6.f 3: [0, 2, 1, w6, 5, 4, 3, 6] (8-path from Q6.f 0!!).
      --   If Q6.f 6 ~ Q6.f 4: [0, 2, 1, w6, 5, 6, 4, 3] (8-path from Q6.f 0!!).
      --   If Q6.f 6 ~ Q6.f 2: {0, 1, 2, 5} (0~1~2)? Wait {0, 2, 6, 5} (0 ~ 2 ~ 6 ~ 5) dominates 0, 1(0), 2, 3(2), 4(5), 5, 6, w6(5) = ALL 8 VERTICES!!
      by_cases h61 : H'.Adj (Q6.f 6) (Q6.f 1)
      · let g1 : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 2).1, (Q6.f 3).1, (Q6.f 4).1, (Q6.f 5).1, w6.1, (Q6.f 1).1, (Q6.f 6).1]
        have hginj : Function.Injective g1 := fun x y hxy => by
          fin_cases x <;> fin_cases y <;> dsimp [g1] at hxy <;>
            first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
              (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
        have hgadj : ∀ t : Fin 7, G.Adj (g1 t.castSucc) (g1 t.succ) := fun t => by
          fin_cases t <;> first | exact h02 | exact hq23 | exact hq34 | exact hq45 | exact hw15.2.symm | exact hw15.1 | exact h61.symm
        exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g1, hginj, hgadj⟩,
          fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
          fun v hv => by
            rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
            · exact ⟨5, congrArg Subtype.val hvw.symm⟩
            · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
              fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨6, htv⟩ | exact ⟨1, htv⟩ | exact ⟨2, htv⟩ | exact ⟨3, htv⟩ | exact ⟨4, htv⟩ | exact ⟨7, htv⟩, rfl⟩)
      · by_cases h62 : H'.Adj (Q6.f 6) (Q6.f 2)
        · exact hQ_dom (Q6.f 0) (Q6.f 2) (Q6.f 6) (Q6.f 5) hQ0cd
            (h_conn_path4 _ _ _ _ h02 h62.symm hq56.symm) (Or.inr (Or.inr (Or.inr hw15.2))) (fun i => by
            fin_cases i
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq01.symm))))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq23.symm)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq45))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inl rfl)))
        · by_cases h63 : H'.Adj (Q6.f 6) (Q6.f 3)
          · let g3 : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 2).1, (Q6.f 1).1, w6.1, (Q6.f 5).1, (Q6.f 4).1, (Q6.f 3).1, (Q6.f 6).1]
            have hginj : Function.Injective g3 := fun x y hxy => by
              fin_cases x <;> fin_cases y <;> dsimp [g3] at hxy <;>
                first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                  (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
            have hgadj : ∀ t : Fin 7, G.Adj (g3 t.castSucc) (g3 t.succ) := fun t => by
              fin_cases t <;> first | exact h02 | exact hq12.symm | exact hw15.1.symm | exact hw15.2 | exact hq45.symm | exact hq34.symm | exact h63.symm
            exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g3, hginj, hgadj⟩,
              fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
              fun v hv => by
                rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                · exact ⟨3, congrArg Subtype.val hvw.symm⟩
                · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                  fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨2, htv⟩ | exact ⟨1, htv⟩ | exact ⟨6, htv⟩ | exact ⟨5, htv⟩ | exact ⟨4, htv⟩ | exact ⟨7, htv⟩, rfl⟩)
          · have h64 : H'.Adj (Q6.f 6) (Q6.f 4) := by
              by_contra hno64
              have hsub6 : H'.neighborFinset (Q6.f 6) ⊆ {Q6.f 5} := fun y hy => by
                have h6y := (H'.mem_neighborFinset _ _).mp hy
                rcases hQ6surj y with hyw | ⟨t, rfl⟩
                · rw [hyw] at h6y; exact absurd h6y (hQ6_no w6 hw6_not).2
                · fin_cases t
                  · exact absurd h6y.symm h06_not
                  · exact absurd h6y h61
                  · exact absurd h6y h62
                  · exact absurd h6y h63
                  · exact absurd h6y hno64
                  · simp
                  · exact absurd h6y (H'.loopless.irrefl _)
              have hc := (Finset.card_le_card hsub6).trans (by simp : ({Q6.f 5} : Finset _).card ≤ 1)
              rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 (Q6.f 6); omega
            let g4 : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 2).1, (Q6.f 1).1, w6.1, (Q6.f 5).1, (Q6.f 6).1, (Q6.f 4).1, (Q6.f 3).1]
            have hginj : Function.Injective g4 := fun x y hxy => by
              fin_cases x <;> fin_cases y <;> dsimp [g4] at hxy <;>
                first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                  (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
            have hgadj : ∀ t : Fin 7, G.Adj (g4 t.castSucc) (g4 t.succ) := fun t => by
              fin_cases t <;> first | exact h02 | exact hq12.symm | exact hw15.1.symm | exact hw15.2 | exact hq56 | exact h64 | exact hq34.symm
            exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g4, hginj, hgadj⟩,
              fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
              fun v hv => by
                rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                · exact ⟨3, congrArg Subtype.val hvw.symm⟩
                · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                  fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨2, htv⟩ | exact ⟨1, htv⟩ | exact ⟨6, htv⟩ | exact ⟨7, htv⟩ | exact ⟨4, htv⟩ | exact ⟨5, htv⟩, rfl⟩)
  · -- Q6.f 0 ~ Q6.f 3: try {0, 3, 4, 5} (always doms w6 via hw6_345, only needs Q6.f 1 ~ {3,4,5}!)
    by_cases h1_345 : H'.Adj (Q6.f 1) (Q6.f 3) ∨ H'.Adj (Q6.f 1) (Q6.f 4) ∨ H'.Adj (Q6.f 1) (Q6.f 5)
    · exact hQ_dom (Q6.f 0) (Q6.f 3) (Q6.f 4) (Q6.f 5) hQ0cd (h_conn_path4 _ _ _ _ h03 hq34 hq45)
        (Or.inr hw6_345) (fun i => by
        fin_cases i
        · exact Or.inl rfl
        · rcases h1_345 with h | h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq23)))))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq56.symm)))))))
    · -- ¬ Q6.f 1 ~ {3,4,5}; Q6.f 1 ≠ Q6.f 0, ¬ w6 ~ 1? Wait: if Q6.f 1 ≠ c, d ⇒ 3 ≤ deg(Q6.f 1) ⇒ Q6.f 1 hits {6, w6}!
      -- Actually if Q6.f 1 ~ Q6.f 6: [0, 3, 4, 5, 6, 1, 2] or [0, 1, 6, 5, 4, 3, 2]!
      -- Wait: {0, 1, 2, 3} dominates {0, 1, 2, 3, 4}, only misses 6 and w6!
      -- Even simpler: if ¬ Q6.f 1 ~ {3, 4, 5}, and {0, 3, 4, 5} misses 1, what if Q6.f 1 = d (deg=2, N={0,2})?
      -- Check N(Q6.f 1) ⊆ {0, 2, 6, w6}:
      by_cases h16 : H'.Adj (Q6.f 1) (Q6.f 6)
      · -- Q6.f 0 ~ Q6.f 3 and Q6.f 1 ~ Q6.f 6!
        -- Check w6: w6 hits {3, 4, 5}:
        rcases hw6_345 with hw3 | hw4 | hw5
        · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 1).1, (Q6.f 6).1, (Q6.f 5).1, (Q6.f 4).1, (Q6.f 3).1, w6.1, (Q6.f 2).1]
          -- need w6 ~ 2 for 8-path; if ¬ w6 ~ 2: w6 hits {1, 5}:
          by_cases hw2 : H'.Adj w6 (Q6.f 2)
          · have hginj : Function.Injective g := fun x y hxy => by
              fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                  (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
            have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
              fin_cases t <;> first | exact hq01 | exact h16 | exact hq56.symm | exact hq45.symm | exact hq34.symm | exact hw3.symm | exact hw2
            exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
              fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
              fun v hv => by
                rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                · exact ⟨6, congrArg Subtype.val hvw.symm⟩
                · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                  fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨1, htv⟩ | exact ⟨7, htv⟩ | exact ⟨5, htv⟩ | exact ⟨4, htv⟩ | exact ⟨3, htv⟩ | exact ⟨2, htv⟩, rfl⟩)
          · -- {0, 1, 6, 3} (1 ~ 0 ~ 3, 1 ~ 6)!
            -- Wait: {0, 1, 6, 3} dominates 0, 1, 2(1,3), 3, 4(3), 5(6), 6 — AND w6 if w6 ~ {0, 1, 6, 3} (`hw3` IS IN `{0, 1, 6, 3}`!!)!
            exact hQ_dom (Q6.f 0) (Q6.f 1) (Q6.f 6) (Q6.f 3) hQ0cd (by
              have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G h16) (Finset.mem_insert_self _ _) hq01
              have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self _ _) h03.symm
              convert h2 using 1; ext z0; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp)
              (Or.inr (Or.inr (Or.inr hw3))) (fun i => by
              fin_cases i
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq12.symm)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq34.symm))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq56))))))
              · exact Or.inr (Or.inr (Or.inl rfl)))
        · -- hw4 ∧ h16 ∧ h03: {0, 1, 6, 4} not conn; try [0, 3, 2, 1, 6, 5, 4, w6] (8-path!!)!
          let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 3).1, (Q6.f 2).1, (Q6.f 1).1, (Q6.f 6).1, (Q6.f 5).1, (Q6.f 4).1, w6.1]
          have hginj : Function.Injective g := fun x y hxy => by
            fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
              first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
          have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
            fin_cases t <;> first | exact h03 | exact hq23.symm | exact hq12.symm | exact h16 | exact hq56.symm | exact hq45.symm | exact hw4.symm
          exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
            fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
            fun v hv => by
              rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
              · exact ⟨7, congrArg Subtype.val hvw.symm⟩
              · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨3, htv⟩ | exact ⟨2, htv⟩ | exact ⟨1, htv⟩ | exact ⟨6, htv⟩ | exact ⟨5, htv⟩ | exact ⟨4, htv⟩, rfl⟩)
        · -- hw5 ∧ h16 ∧ h03: [0, 3, 2, 1, 6, 5, w6]? No, {0, 1, 6, 5} (0~1~6~5) dominates 0, 1, 2(1), 4(5), 5, 6, w6(5) — and 3(0~3!!)!
          exact hQ_dom (Q6.f 0) (Q6.f 1) (Q6.f 6) (Q6.f 5) hQ0cd
            (h_conn_path4 _ _ _ _ hq01 h16 hq56.symm)
            (Or.inr (Or.inr (Or.inr hw5))) (fun i => by
            fin_cases i
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq12.symm)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h03.symm))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq45))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inl rfl)))
      · -- ¬ h16, ¬ h1_345 ⇒ Q6.f 1 only hits {0, 2, w6}! Wait: if Q6.f 1 ~ w6:
        by_cases hw1 : H'.Adj w6 (Q6.f 1)
        · -- Q6.f 0 ~ Q6.f 3 AND w6 ~ Q6.f 1!
          -- {0, 1, w6, ...}: if w6 ~ 3 ⇒ {0, 1, w6, 3} dominates 0, 1, 2, 3, 4(3), w6 — misses 5, 6;
          -- Wait: [0, 3, 4, 5, 6] + w6 ~ 1: if w6 ~ 4 ⇒ [0, 1, w6, 4, 5, 6]? No!
          -- Look at {0, 3, 4, 5} vs Q6.f 1 ~ w6: if w6 ~ 5 ⇒ [0, 3, 4, 5, w6, 1, 2] (7); what about {0, 1, w6, 5} (0~1~w6~5) dominates 0, 1, 2(1), 3(0~3!), 4(5), 5, 6(5), w6 = ALL 8 VERTICES!!
          -- If w6 ~ 4 ⇒ {0, 1, w6, 4} (0~1~w6~4) dominates 0, 1, 2(1), 3(0), 4, 5(4), w6 — misses 6 (6 hits {1,2,3,4,5}, if 6~4 OK, if 6~3: {0,1,3,6}?)!
          -- Better: if w6 ~ 3 ⇒ [0, 1, w6, 3, 4, 5, 6] misses 2 -> [2, 1, w6, 3, 4, 5, 6] -> {0, 1, 2, 3}?
          -- Even simpler: [Q6.f 0, Q6.f 3, Q6.f 2, Q6.f 1, w6, ...]:
          rcases hw6_345 with hw3 | hw4 | hw5
          · -- hw1 ∧ hw3 ∧ h03: [Q6.f 2, Q6.f 1, w6, Q6.f 3, Q6.f 4, Q6.f 5, Q6.f 6] misses 0; [0, 1, 2, 3, w6] — wait:
            -- {0, 1, w6, 3} misses 5, 6 -> Q6.f 6 hits {2, 3, 4, 5} (since ¬ 6 ~ 0, w6, 1):
            -- If Q6.f 6 ~ Q6.f 3: {0, 1, 3, 6} (1~0~3~6) dominates 0, 1, 2(1), 3, 4(3), 5(6), 6, w6(1) = ALL 8 VERTICES!!
            -- If Q6.f 6 ~ Q6.f 2: [0, 1, w6, 3, 4, 5, 6, 2] (no, 0~3~4~5~6~2~1~w6 IS AN 8-PATH FROM Q6.f 0!!)!
            -- If Q6.f 6 ~ Q6.f 4: [0, 1, w6, 3, 2] no -> [0, 3, w6, 1, 2, ...]? [0, 1, 2, 3, w6] -> wait Q6.f 5!
            -- If Q6.f 6 ~ Q6.f 4: [w6, 1, 0, 3, 2] no -> [0, 3, 2, 1, w6, 4_no]: if ¬ Q6.f 6 ~ 2, 3: Q6.f 6 has deg ≥ 2, so Q6.f 6 ~ 4 or Q6.f 6 ~ 5 (wait Q6.f 6 ~ 5 ALWAYS!).
            -- Wait: what if N(Q6.f 6) = {5, 4} (Q6.f 6 = d)? Then Q6.f 2 (deg=3) or Q6.f 5 (deg=3)!
            -- Look at [0, 3, 4, 5, 6] when Q6.f 6 ~ 4: {0, 3, 4, w6} misses 1, 6 -> {0, 1, w6, 3} misses 5,6!
            -- WAIT: hw1 AND hw3 CANNOT COEXIST WITH max_path = 6?! No, w6 ~ 1 and w6 ~ 3 has NO consec!
            -- Check Q6.f 6's neighbors if ¬ 6~2 ∧ ¬ 6~3: Q6.f 5 (already) and Q6.f 4!
            -- Actually check {Q6.f 0, Q6.f 3, Q6.f 4, w6}?! Doesn't hit Q6.f 6!
            -- Check {Q6.f 0, Q6.f 1, w6, Q6.f 5}: only if w6 ~ 5!
            -- Check: why can't {Q6.f 0, Q6.f 3, Q6.f 4, Q6.f 5} fail? ONLY because Q6.f 1 didn't hit {3,4,5}!
            -- Wait: IF Q6.f 1 ~ w6 AND w6 ~ Q6.f 3: [Q6.f 0, Q6.f 1, w6, Q6.f 3, Q6.f 4, Q6.f 5, Q6.f 6] IS A 7-PATH, AND Q6.f 0 ~ Q6.f 3, Q6.f 1 ~ Q6.f 2:
            -- Try [0, 1, 2, 3, w6]? No! Try [0, 3, w6, 1, 2]? No!
            -- Wait: Q6.f 4 (≠ Q6.f 0, ≠ w6? Wait Q6.f 6 could be d! Then Q6.f 4 has deg ≥ 3, Q6.f 2 has deg ≥ 3, Q6.f 5 has deg ≥ 3!)
            -- Look: in `0~3, 1~w6, 3~w6`, if Q6.f 2 ~ Q6.f 5 (`2~5`), `[0, 3, w6, 1, 2, 5, 6]` misses 4 (`4~3`)!
            -- Even simpler: **we ALREADY have `h1_345` false and `h16` false and `hw1` true**:
            -- Wait: if `w6 ~ Q6.f 1` AND `w6 ~ Q6.f 3`: `Q6.f 2` CANNOT hit `w6` (`no consec`: `[0, 1, w6, 2, 3, 4, 5, 6]` `8`-path!), so `Q6.f 2` hits ONE of `{0, 4, 5, 6}` (since `Q6.f 2 ≠ Q6.f 0`, and if `Q6.f 2 ≠ c, d` ⇒ `3 ≤ deg(2)`; wait if `Q6.f 2 = d`? Then `Q6.f 4, Q6.f 5, Q6.f 6` ALL have `deg ≥ 3`, AND `Q6.f 6` hits `{3, 4, 5}` (`6 ~ 2` gives `8`-path, `6 ~ 3` gives `{0,1,3,6}`, `6 ~ 4` gives `N(6) = {4, 5}`, **impossible** since `3 ≤ deg(6)` when `Q6.f 2 = d`!!)!
            -- Wait: check ALL 4 targets of `Q6.f 2` or `Q6.f 6`:
            --   - If `Q6.f 6 ~ Q6.f 3`: `{0, 1, 3, 6}` (`1~0~3~6`) dominates ALL 8!
            --   - If `Q6.f 6 ~ Q6.f 2`: `[0, 3, 4, 5, 6, 2, 1, w6]` IS AN **8-PATH FROM `Q6.f 0`** (`0~3~4~5~6~2~1~w6`)!!
            --   - If `¬ Q6.f 6 ~ Q6.f 2` and `¬ Q6.f 6 ~ Q6.f 3`: `N(Q6.f 6) = {Q6.f 4, Q6.f 5}`, so **`Q6.f 6 ∈ {c, d}` (`deg = 2`)**!
            --     Then `Q6.f 2, Q6.f 4, Q6.f 5` ALL have `deg ≥ 3`!
            --     And `Q6.f 2` hits `{Q6.f 0, Q6.f 4, Q6.f 5}`:
            --       - `Q6.f 2 ~ Q6.f 0` (`[1, w6, 3, 4, 5, 6]` -> `{0, 1, 2, 5}` if `2~5`, `{0, 3, 4, 1}` no, wait `Q6.f 2 ~ Q6.f 0` ⇒ `[0, 2, 1, w6, 3, 4, 5, 6]` IS AN **8-PATH FROM `Q6.f 0`**!!)!
            --       - `Q6.f 2 ~ Q6.f 4`: `[0, 1, w6, 3, 2, 4, 5, 6]` (**8-PATH FROM `Q6.f 0`**!!)!
            --       - `Q6.f 2 ~ Q6.f 5`: `[0, 1, w6, 3, 4, 5, 2]` no -> `{0, 1, 2, 5}` (`0~1~2~5`) dominates `0, 1, 2, 3(0,2), 4(5), 5, 6(5), w6(1)` = **ALL 8 VERTICES!!**
            by_cases h63 : H'.Adj (Q6.f 6) (Q6.f 3)
            · exact hQ_dom (Q6.f 0) (Q6.f 1) (Q6.f 3) (Q6.f 6) hQ0cd (by
                have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G h63.symm) (Finset.mem_insert_self _ _) h03
                have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self _ _) hq01.symm
                convert h2 using 1; ext z0; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp)
                (Or.inr (Or.inl hw1)) (fun i => by
                fin_cases i
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq12.symm)))))
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq34.symm))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq56))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            · by_cases h62 : H'.Adj (Q6.f 6) (Q6.f 2)
              · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 3).1, (Q6.f 4).1, (Q6.f 5).1, (Q6.f 6).1, (Q6.f 2).1, (Q6.f 1).1, w6.1]
                have hginj : Function.Injective g := fun x y hxy => by
                  fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                    first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                      (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
                have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
                  fin_cases t <;> first | exact h03 | exact hq34 | exact hq45 | exact hq56 | exact h62 | exact hq12.symm | exact hw1.symm
                exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
                  fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
                  fun v hv => by
                    rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                    · exact ⟨7, congrArg Subtype.val hvw.symm⟩
                    · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                      fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨6, htv⟩ | exact ⟨5, htv⟩ | exact ⟨1, htv⟩ | exact ⟨2, htv⟩ | exact ⟨3, htv⟩ | exact ⟨4, htv⟩, rfl⟩)
              · have h6cd' : (Q6.f 6).1 = c ∨ (Q6.f 6).1 = d := by
                  by_contra hno; push Not at hno
                  have h3 := hmin_C1' (Q6.f 6).1 (Q6.f 6).2 hno.1 hno.2; rw [← hH'deg] at h3
                  have hsub6 : H'.neighborFinset (Q6.f 6) ⊆ {Q6.f 4, Q6.f 5} := fun y hy => by
                    have h6y := (H'.mem_neighborFinset _ _).mp hy
                    rcases hQ6surj y with rfl | ⟨t, rfl⟩
                    · exact absurd h6y (hQ6_no y hw6_not).2
                    · fin_cases t
                      · exact absurd h6y.symm h06_not
                      · exact absurd h6y.symm h16
                      · exact absurd h6y h62
                      · exact absurd h6y h63
                      · simp
                      · simp
                      · exact absurd h6y (H'.loopless.irrefl _)
                  have hc := (Finset.card_le_card hsub6).trans Finset.card_le_two
                  rw [H'.card_neighborFinset_eq_degree] at hc; omega
                have h2_ne_0 : (Q6.f 2).1 ≠ (Q6.f 0).1 := fun h => by have := congrArg Fin.val (Q6.inj (Subtype.ext h)); simp at this
                have h2_ne_6 : (Q6.f 2).1 ≠ (Q6.f 6).1 := fun h => by have := congrArg Fin.val (Q6.inj (Subtype.ext h)); simp at this
                have h2deg3 : 3 ≤ H'.degree (Q6.f 2) := by
                  rw [hH'deg]; apply hmin_C1' _ (Q6.f 2).2 <;> intro h
                  · rcases hQ0cd with h0c | h0d
                    · exact h2_ne_0 (h.trans h0c.symm)
                    · rcases h6cd' with h6c | h6d
                      · exact h2_ne_6 (h.trans h6c.symm)
                      · exact absurd (h0d.trans h6d.symm) (fun h' => by have := congrArg Fin.val (Q6.inj (Subtype.ext h')); simp at this)
                  · rcases hQ0cd with h0c | h0d
                    · rcases h6cd' with h6c | h6d
                      · exact absurd (h0c.trans h6c.symm) (fun h' => by have := congrArg Fin.val (Q6.inj (Subtype.ext h')); simp at this)
                      · exact h2_ne_6 (h.trans h6d.symm)
                    · exact h2_ne_0 (h.trans h0d.symm)
                have h2w_not : ¬ H'.Adj (Q6.f 2) w6 := fun h => by
                  let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 1).1, w6.1, (Q6.f 2).1, (Q6.f 3).1, (Q6.f 4).1, (Q6.f 5).1, (Q6.f 6).1]
                  have hginj : Function.Injective g := fun x y hxy => by
                    fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                      first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                        (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
                  have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
                    fin_cases t <;> first | exact hq01 | exact hw1.symm | exact h.symm | exact hq23 | exact hq34 | exact hq45 | exact hq56
                  exact absurd (hmaxH 7 ⟨fun t => ⟨g t, by fin_cases t <;> first | exact (Q6.f _).2 | exact w6.2⟩,
                    fun x y hxy => hginj (congrArg Subtype.val hxy), fun t => hgadj t⟩) (by omega)
                have h2_045 : H'.Adj (Q6.f 2) (Q6.f 0) ∨ H'.Adj (Q6.f 2) (Q6.f 4) ∨ H'.Adj (Q6.f 2) (Q6.f 5) := by
                  by_contra hno; push Not at hno
                  have hsub2 : H'.neighborFinset (Q6.f 2) ⊆ {Q6.f 1, Q6.f 3} := fun y hy => by
                    have h2y := (H'.mem_neighborFinset _ _).mp hy
                    rcases hQ6surj y with rfl | ⟨t, rfl⟩
                    · exact absurd h2y h2w_not
                    · fin_cases t
                      · exact absurd h2y hno.1
                      · simp
                      · exact absurd h2y (H'.loopless.irrefl _)
                      · simp
                      · exact absurd h2y hno.2.1
                      · exact absurd h2y hno.2.2
                      · exact absurd h2y.symm h62
                  have hc := (Finset.card_le_card hsub2).trans Finset.card_le_two
                  rw [H'.card_neighborFinset_eq_degree] at hc; omega
                rcases h2_045 with h20 | h24 | h25
                · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 2).1, (Q6.f 1).1, w6.1, (Q6.f 3).1, (Q6.f 4).1, (Q6.f 5).1, (Q6.f 6).1]
                  have hginj : Function.Injective g := fun x y hxy => by
                    fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                      first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                        (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
                  have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
                    fin_cases t <;> first | exact h20.symm | exact hq12.symm | exact hw1.symm | exact hw3 | exact hq34 | exact hq45 | exact hq56
                  exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
                    fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
                    fun v hv => by
                      rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                      · exact ⟨3, congrArg Subtype.val hvw.symm⟩
                      · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                        fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨2, htv⟩ | exact ⟨1, htv⟩ | exact ⟨4, htv⟩ | exact ⟨5, htv⟩ | exact ⟨6, htv⟩ | exact ⟨7, htv⟩, rfl⟩)
                · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 1).1, w6.1, (Q6.f 3).1, (Q6.f 2).1, (Q6.f 4).1, (Q6.f 5).1, (Q6.f 6).1]
                  have hginj : Function.Injective g := fun x y hxy => by
                    fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                      first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                        (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
                  have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
                    fin_cases t <;> first | exact hq01 | exact hw1.symm | exact hw3 | exact hq23.symm | exact h24 | exact hq45 | exact hq56
                  exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
                    fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
                    fun v hv => by
                      rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                      · exact ⟨2, congrArg Subtype.val hvw.symm⟩
                      · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                        fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨1, htv⟩ | exact ⟨4, htv⟩ | exact ⟨3, htv⟩ | exact ⟨5, htv⟩ | exact ⟨6, htv⟩ | exact ⟨7, htv⟩, rfl⟩)
                · exact hQ_dom (Q6.f 0) (Q6.f 1) (Q6.f 2) (Q6.f 5) hQ0cd
                    (h_conn_path4 _ _ _ _ hq01 hq12 h25) (Or.inr (Or.inl hw1)) (fun i => by
                    fin_cases i
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inl rfl)
                    · exact Or.inr (Or.inr (Or.inl rfl))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h03.symm))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq45))))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq56.symm)))))))
          · -- hw1 ∧ hw4 ∧ h03: {0, 1, w6, 4} dominates 0, 1, 2(1), 3(0), 4, 5(4), w6 — only misses 6 unless 6~4!
            -- And if ¬ 6~4: 6 hits {2, 3, 5} (always 5!): if 6~2 -> 8-path [0,3,4,w6,1,2,6,5]? No 5~4 -> [0,1,w6,4,5,6,2] misses 3!
            -- Wait: if 6~3: {0,1,3,6}? Wait [0,1,w6,4,5,6,3,2] IS AN 8-PATH FROM Q6.f 0!!
            -- If 6~2: [0, 3, 4, 5, 6, 2, 1, w6] IS AN 8-PATH FROM Q6.f 0!!
            -- If ¬ 6~2 ∧ ¬ 6~3 ∧ ¬ 6~4: deg(6)=1, impossible!
            by_cases h64 : H'.Adj (Q6.f 6) (Q6.f 4)
            · exact hQ_dom (Q6.f 0) (Q6.f 1) w6 (Q6.f 4) hQ0cd
                (h_conn_path4 _ _ _ _ hq01 hw1.symm hw4) (Or.inr (Or.inl hw1)) (fun i => by
                fin_cases i
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq12.symm)))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h03.symm))))
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq45.symm))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h64)))))))
            · by_cases h62 : H'.Adj (Q6.f 6) (Q6.f 2)
              · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 3).1, (Q6.f 4).1, (Q6.f 5).1, (Q6.f 6).1, (Q6.f 2).1, (Q6.f 1).1, w6.1]
                have hginj : Function.Injective g := fun x y hxy => by
                  fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                    first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                      (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
                have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
                  fin_cases t <;> first | exact h03 | exact hq34 | exact hq45 | exact hq56 | exact h62 | exact hq12.symm | exact hw1.symm
                exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
                  fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
                  fun v hv => by
                    rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                    · exact ⟨7, congrArg Subtype.val hvw.symm⟩
                    · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                      fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨6, htv⟩ | exact ⟨5, htv⟩ | exact ⟨1, htv⟩ | exact ⟨2, htv⟩ | exact ⟨3, htv⟩ | exact ⟨4, htv⟩, rfl⟩)
              · have h63 : H'.Adj (Q6.f 6) (Q6.f 3) := by
                  by_contra hno63
                  have hsub6 : H'.neighborFinset (Q6.f 6) ⊆ {Q6.f 5} := fun y hy => by
                    have h6y := (H'.mem_neighborFinset _ _).mp hy
                    rcases hQ6surj y with rfl | ⟨t, rfl⟩
                    · exact absurd h6y (hQ6_no y hw6_not).2
                    · fin_cases t
                      · exact absurd h6y.symm h06_not
                      · exact absurd h6y.symm h16
                      · exact absurd h6y h62
                      · exact absurd h6y hno63
                      · exact absurd h6y h64
                      · simp
                      · exact absurd h6y (H'.loopless.irrefl _)
                  have hc := (Finset.card_le_card hsub6).trans (by simp : ({Q6.f 5} : Finset _).card ≤ 1)
                  rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 (Q6.f 6); omega
                let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 1).1, w6.1, (Q6.f 4).1, (Q6.f 5).1, (Q6.f 6).1, (Q6.f 3).1, (Q6.f 2).1]
                have hginj : Function.Injective g := fun x y hxy => by
                  fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                    first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                      (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
                have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
                  fin_cases t <;> first | exact hq01 | exact hw1.symm | exact hw4 | exact hq45 | exact hq56 | exact h63 | exact hq23.symm
                exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
                  fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
                  fun v hv => by
                    rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                    · exact ⟨2, congrArg Subtype.val hvw.symm⟩
                    · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                      fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨1, htv⟩ | exact ⟨7, htv⟩ | exact ⟨6, htv⟩ | exact ⟨3, htv⟩ | exact ⟨4, htv⟩ | exact ⟨5, htv⟩, rfl⟩)
          · exact hQ_dom (Q6.f 0) (Q6.f 1) w6 (Q6.f 5) hQ0cd
              (h_conn_path4 _ _ _ _ hq01 hw1.symm hw5) (Or.inr (Or.inl hw1)) (fun i => by
              fin_cases i
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq12.symm)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h03.symm))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq45))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq56.symm)))))))
        · -- ¬ hw1, ¬ h16, ¬ h1_345 ⇒ N(Q6.f 1) = {0, 2}, deg(1) = 2 ⇒ Q6.f 1 ∈ {c, d}!!
          -- So Q6.f 2..Q6.f 6 ALL have deg ≥ 3! Wait: Q6.f 0 ~ Q6.f 3, deg(Q6.f 1) = 2:
          -- [Q6.f 1, Q6.f 0, Q6.f 3, Q6.f 4, Q6.f 5, Q6.f 6] misses Q6.f 2 and w6;
          -- Look at Q6.f 0 ~ Q6.f 3: try {Q6.f 1, Q6.f 0, Q6.f 3, Q6.f 5}? No!
          -- {Q6.f 1, Q6.f 0, Q6.f 3, Q6.f 4}? Misses 6!
          -- Wait: Q6.f 2 (deg ≥ 3, ¬ 2~w6? No, 2 CAN hit w6!):
          -- Actually Q6.f 1 ∈ {c, d} AND Q6.f 0 ∈ {c, d} means {c, d} = {Q6.f 0, Q6.f 1}, AND G.Adj (Q6.f 0) (Q6.f 1) CONTRADICTS ¬ G.Adj c d!!
          -- WHOAAAAAAAAAAAAAAAAAAAA!! ¬ G.Adj c d FORCES Q6.f 1 ∉ {c, d}!!
          exfalso
          have h1cd' : (Q6.f 1).1 = c ∨ (Q6.f 1).1 = d := by
            by_contra hno; push Not at hno
            have h3 := hmin_C1' (Q6.f 1).1 (Q6.f 1).2 hno.1 hno.2; rw [← hH'deg] at h3
            have hsub1 : H'.neighborFinset (Q6.f 1) ⊆ {Q6.f 0, Q6.f 2} := fun y hy => by
              have h1y := (H'.mem_neighborFinset _ _).mp hy
              rcases hQ6surj y with rfl | ⟨t, rfl⟩
              · exact absurd h1y.symm hw1
              · fin_cases t
                · simp
                · exact absurd h1y (H'.loopless.irrefl _)
                · simp
                · exact absurd h1y (fun h => h1_345 (Or.inl h))
                · exact absurd h1y (fun h => h1_345 (Or.inr (Or.inl h)))
                · exact absurd h1y (fun h => h1_345 (Or.inr (Or.inr h)))
                · exact absurd h1y h16
            have hc := (Finset.card_le_card hsub1).trans Finset.card_le_two
            rw [H'.card_neighborFinset_eq_degree] at hc; omega
          rcases hQ0cd with h0c | h0d <;> rcases h1cd' with h1c | h1d
          · have := congrArg Fin.val (Q6.inj (Subtype.ext (h0c.trans h1c.symm))); simp at this
          · exact hcd_adj (h0c ▸ h1d ▸ hq01)
          · exact hcd_adj (h0d ▸ h1c ▸ hq01.symm)
          · have := congrArg Fin.val (Q6.inj (Subtype.ext (h0d.trans h1d.symm))); simp at this
  · -- Q6.f 0 ~ Q6.f 4: {0, 4, 3, 2} or {0, 1, 4, 3}? Look: {0, 1, 4, 5} or {0, 4, 5, 6}?
    -- {0, 1, 3, 4} (0 ~ 1, 0 ~ 4 ~ 3): dominates 0, 1, 2(1,3), 3, 4, 5(4)! Only misses w6 (only if w6 ~ 2, 5!) and 6 (if 6~2,5)!
    -- Actually {0, 4, 5, 6} dominates 0, 1(0), 3(4), 4, 5, 6, w6(4,5) — only misses 2!
    -- Wait: if w6 ~ {3, 4, 5} (`hw6_345`):
    -- If Q6.f 2 hits {4, 5, 6}:
    --   If Q6.f 2 ~ Q6.f 4 or Q6.f 5: {0, 4, 5, 6} (0 ~ 4 ~ 5 ~ 6) dominates ALL 8 (unless w6 ~ 3 only, wait w6 ~ 3 and ¬ w6 ~ 4, ¬ w6 ~ 5?! Impossible by hw6_345 if we check w6~4 or 5; if w6~3, then w6~1 or w6~5 or w6~6!)!
    -- Let's just use: Q6.f 0 ~ Q6.f 4:
    --   Case A: {0, 4, 5, 6} (0~4~5~6) works iff 2 hits {0,4,5,6} ∧ w6 hits {0,4,5,6}!
    --   Case B: if ¬ 2 hits {0,4,5,6}, then N(2) ⊆ {1, 3, w6} ⇒ 2 ~ w6!
    --   Actually check {0, 1, 3, 4} (0 ~ 1, 0 ~ 4 ~ 3) works iff 6 hits {1,3,4} ∧ w6 hits {1,3,4}!
    by_cases h_0456 : (H'.Adj (Q6.f 2) (Q6.f 0) ∨ H'.Adj (Q6.f 2) (Q6.f 4) ∨ H'.Adj (Q6.f 2) (Q6.f 5) ∨ H'.Adj (Q6.f 2) (Q6.f 6)) ∧
        (H'.Adj w6 (Q6.f 4) ∨ H'.Adj w6 (Q6.f 5))
    · exact hQ_dom (Q6.f 0) (Q6.f 4) (Q6.f 5) (Q6.f 6) hQ0cd (h_conn_path4 _ _ _ _ h04 hq45 hq56)
        (by rcases h_0456.2 with h4 | h5; exact Or.inr (Or.inl h4); exact Or.inr (Or.inr (Or.inl h5))) (fun i => by
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq01.symm))))
        · rcases h_0456.1 with h20 | h24 | h25 | h26
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h20))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h24)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h25))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h26))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq34)))))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · by_cases h_0134 : (H'.Adj (Q6.f 6) (Q6.f 1) ∨ H'.Adj (Q6.f 6) (Q6.f 3) ∨ H'.Adj (Q6.f 6) (Q6.f 4)) ∧
          (H'.Adj w6 (Q6.f 1) ∨ H'.Adj w6 (Q6.f 3) ∨ H'.Adj w6 (Q6.f 4))
      · exact hQ_dom (Q6.f 0) (Q6.f 1) (Q6.f 3) (Q6.f 4) hQ0cd (by
          have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G hq34) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) h04
          have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self _ _) hq01.symm
          convert h2 using 1; ext z0; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp)
          (by rcases h_0134.2 with h1 | h3 | h4; exact Or.inr (Or.inl h1); exact Or.inr (Or.inr (Or.inl h3)); exact Or.inr (Or.inr (Or.inr h4)))
          (fun i => by
          fin_cases i
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq12.symm)))))
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq45.symm))))))
          · rcases h_0134.1 with h61 | h63 | h64
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h61)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h63))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h64)))))))
      · -- Both {0,4,5,6} and {0,1,3,4} fail!
        -- Notice: since hw6_345 holds, if ¬ (w6~4 ∨ w6~5), then w6 ~ 3 (and ¬ w6~4,5)!
        -- And if (w6~4 ∨ w6~5), then ¬ 2 ~ {0,4,5,6} ⇒ N(2) = {1, 3, w6} ⇒ 2 ~ w6!
        -- Wait: if w6 ~ 2 ∧ w6 ~ 4: what about [0, 1, 2, w6, 4, 5, 6] (missed 3 -> {0, 4, 3, ...})?
        -- If w6 ~ 2 ∧ w6 ~ 5 (¬ 2 ~ 4,5,6,0, ¬ w6 ~ 4):
        --   Then 2 ~ w6 ~ 5 ⇒ [0, 1, 2, w6, 5, 6, ...]? Wait [0, 4, 3, 2, w6, 5, 6] misses 1!
        --   Wait: {Q6.f 0, Q6.f 4, Q6.f 3, Q6.f 2}? No, w6 ~ 5 ⇒ ¬ 6 ~ 2 (`h_0456.1` was false!), so 6 ~ {1, 3, 4, 5}:
        --   If 6 ~ 1: [0, 4, 3, 2, w6, 5, 6, 1] (8-path from Q6.f 0!!)!
        --   If 6 ~ 3: [0, 1, 2, w6, 5, 4, 3, 6] (8-path from Q6.f 0!!)!
        --   If 6 ~ 4: [0, 1, 2, w6, 5, 6, 4, 3] (8-path from Q6.f 0!!)!
        --   If ¬ 6 ~ {1,3,4}: deg(6)=1 (only 5!), impossible!!
        -- And if ¬ (w6~4 ∨ w6~5): w6 ~ 3 AND ¬ w6 ~ 4, 5, so w6 ~ {1, 3} OR w6 ~ {2, 3} (impossible: consec!) OR w6 ~ 3 only (impossible!)!
        -- Wait: if w6 ~ 1 ∧ w6 ~ 3: then `h_0134.2` IS TRUE, so `¬ 6 ~ {1, 3, 4}` ⇒ `N(6) = {5, 2}` (`6 ~ 2`!) ⇒ `[0, 4, 5, 6, 2, 1, w6, 3]` (8-path? No `2~1`! `[0, 1, w6, 3, 4, 5, 6, 2]` **8-PATH FROM Q6.f 0!!**)!
        by_cases hw45 : H'.Adj w6 (Q6.f 4) ∨ H'.Adj w6 (Q6.f 5)
        · have h2_no : ¬ (H'.Adj (Q6.f 2) (Q6.f 0) ∨ H'.Adj (Q6.f 2) (Q6.f 4) ∨ H'.Adj (Q6.f 2) (Q6.f 5) ∨ H'.Adj (Q6.f 2) (Q6.f 6)) :=
            fun h => h_0456 ⟨h, hw45⟩
          push Not at h2_no
          have h6_134 : H'.Adj (Q6.f 6) (Q6.f 1) ∨ H'.Adj (Q6.f 6) (Q6.f 3) ∨ H'.Adj (Q6.f 6) (Q6.f 4) := by
            by_contra hno6; push Not at hno6
            have hsub6 : H'.neighborFinset (Q6.f 6) ⊆ {Q6.f 5} := fun y hy => by
              have h6y := (H'.mem_neighborFinset _ _).mp hy
              rcases hQ6surj y with rfl | ⟨t, rfl⟩
              · exact absurd h6y (hQ6_no y hw6_not).2
              · fin_cases t
                · exact absurd h6y.symm h06_not
                · exact absurd h6y hno6.1
                · exact absurd h6y.symm h2_no.2.2.2
                · exact absurd h6y hno6.2.1
                · exact absurd h6y hno6.2.2
                · simp
                · exact absurd h6y (H'.loopless.irrefl _)
            have hc := (Finset.card_le_card hsub6).trans (by simp : ({Q6.f 5} : Finset _).card ≤ 1)
            rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 (Q6.f 6); omega
          have hw_no134 : ¬ (H'.Adj w6 (Q6.f 1) ∨ H'.Adj w6 (Q6.f 3) ∨ H'.Adj w6 (Q6.f 4)) :=
            fun h => h_0134 ⟨h6_134, h⟩
          push Not at hw_no134
          have hw5 : H'.Adj w6 (Q6.f 5) := hw45.resolve_left hw_no134.2.2
          have hw2 : H'.Adj w6 (Q6.f 2) := by
            by_contra hno2
            have hsub5 : H'.neighborFinset w6 ⊆ {Q6.f 5} := fun y hy => by
              have hy' := hw6_sub hy; have hwy := (H'.mem_neighborFinset w6 y).mp hy
              rcases Finset.mem_insert.mp hy' with rfl | hy1; exact absurd hwy hw_no134.1
              rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd hwy hno2
              rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd hwy hw_no134.2.1
              rcases Finset.mem_insert.mp hy3 with rfl | hy4; exact absurd hwy hw_no134.2.2
              exact hy4
            have hc := (Finset.card_le_card hsub5).trans (by simp : ({Q6.f 5} : Finset _).card ≤ 1)
            rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 w6; omega
          rcases h6_134 with h61 | h63 | h64
          · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 4).1, (Q6.f 3).1, (Q6.f 2).1, w6.1, (Q6.f 5).1, (Q6.f 6).1, (Q6.f 1).1]
            have hginj : Function.Injective g := fun x y hxy => by
              fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                  (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
            have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
              fin_cases t <;> first | exact h04 | exact hq34.symm | exact hq23.symm | exact hw2.symm | exact hw5 | exact hq56 | exact h61
            exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
              fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
              fun v hv => by
                rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                · exact ⟨4, congrArg Subtype.val hvw.symm⟩
                · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                  fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨7, htv⟩ | exact ⟨3, htv⟩ | exact ⟨2, htv⟩ | exact ⟨1, htv⟩ | exact ⟨5, htv⟩ | exact ⟨6, htv⟩, rfl⟩)
          · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 1).1, (Q6.f 2).1, w6.1, (Q6.f 5).1, (Q6.f 4).1, (Q6.f 3).1, (Q6.f 6).1]
            have hginj : Function.Injective g := fun x y hxy => by
              fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                  (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
            have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
              fin_cases t <;> first | exact hq01 | exact hq12 | exact hw2.symm | exact hw5 | exact hq45.symm | exact hq34.symm | exact h63.symm
            exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
              fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
              fun v hv => by
                rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                · exact ⟨3, congrArg Subtype.val hvw.symm⟩
                · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                  fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨1, htv⟩ | exact ⟨2, htv⟩ | exact ⟨6, htv⟩ | exact ⟨5, htv⟩ | exact ⟨4, htv⟩ | exact ⟨7, htv⟩, rfl⟩)
          · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 1).1, (Q6.f 2).1, w6.1, (Q6.f 5).1, (Q6.f 6).1, (Q6.f 4).1, (Q6.f 3).1]
            have hginj : Function.Injective g := fun x y hxy => by
              fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                  (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
            have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
              fin_cases t <;> first | exact hq01 | exact hq12 | exact hw2.symm | exact hw5 | exact hq56 | exact h64 | exact hq34.symm
            exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
              fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
              fun v hv => by
                rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                · exact ⟨3, congrArg Subtype.val hvw.symm⟩
                · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                  fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨1, htv⟩ | exact ⟨2, htv⟩ | exact ⟨7, htv⟩ | exact ⟨6, htv⟩ | exact ⟨4, htv⟩ | exact ⟨5, htv⟩, rfl⟩)
        · push Not at hw45
          have hw3 : H'.Adj w6 (Q6.f 3) := by
            rcases hw6_345 with h3 | h4 | h5
            · exact h3
            · exact absurd h4 hw45.1
            · exact absurd h5 hw45.2
          have hw1 : H'.Adj w6 (Q6.f 1) := by
            by_contra hno1
            have hno2 : ¬ H'.Adj w6 (Q6.f 2) := fun h2 => max_path_no_consec_adj Q6 (fun k' P' => by have := hmaxH k' P'; omega) hw6_not ⟨2, by omega⟩ h2 hw3
            have hsub3 : H'.neighborFinset w6 ⊆ {Q6.f 3} := fun y hy => by
              have hy' := hw6_sub hy; have hwy := (H'.mem_neighborFinset w6 y).mp hy
              rcases Finset.mem_insert.mp hy' with rfl | hy1; exact absurd hwy hno1
              rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd hwy hno2
              rcases Finset.mem_insert.mp hy2 with rfl | hy3; simp
              rcases Finset.mem_insert.mp hy3 with rfl | hy4; exact absurd hwy hw45.1
              rw [Finset.mem_singleton.mp hy4] at hwy; exact absurd hwy hw45.2
            have hc := (Finset.card_le_card hsub3).trans (by simp : ({Q6.f 3} : Finset _).card ≤ 1)
            rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 w6; omega
          have h6_no : ¬ (H'.Adj (Q6.f 6) (Q6.f 1) ∨ H'.Adj (Q6.f 6) (Q6.f 3) ∨ H'.Adj (Q6.f 6) (Q6.f 4)) :=
            fun h => h_0134 ⟨h, Or.inl hw1⟩
          push Not at h6_no
          have h62 : H'.Adj (Q6.f 6) (Q6.f 2) := by
            by_contra hno62
            have hsub6 : H'.neighborFinset (Q6.f 6) ⊆ {Q6.f 5} := fun y hy => by
              have h6y := (H'.mem_neighborFinset _ _).mp hy
              rcases hQ6surj y with rfl | ⟨t, rfl⟩
              · exact absurd h6y (hQ6_no y hw6_not).2
              · fin_cases t
                · exact absurd h6y.symm h06_not
                · exact absurd h6y h6_no.1
                · exact absurd h6y hno62
                · exact absurd h6y h6_no.2.1
                · exact absurd h6y h6_no.2.2
                · simp
                · exact absurd h6y (H'.loopless.irrefl _)
            have hc := (Finset.card_le_card hsub6).trans (by simp : ({Q6.f 5} : Finset _).card ≤ 1)
            rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 (Q6.f 6); omega
          let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 1).1, w6.1, (Q6.f 3).1, (Q6.f 4).1, (Q6.f 5).1, (Q6.f 6).1, (Q6.f 2).1]
          have hginj : Function.Injective g := fun x y hxy => by
            fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
              first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
          have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
            fin_cases t <;> first | exact hq01 | exact hw1.symm | exact hw3 | exact hq34 | exact hq45 | exact hq56 | exact h62
          exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
            fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
            fun v hv => by
              rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
              · exact ⟨2, congrArg Subtype.val hvw.symm⟩
              · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨1, htv⟩ | exact ⟨7, htv⟩ | exact ⟨3, htv⟩ | exact ⟨4, htv⟩ | exact ⟨5, htv⟩ | exact ⟨6, htv⟩, rfl⟩)
  · -- Q6.f 0 ~ Q6.f 5: {0, 5, 4, 3} dominates {0,1,2,3,4,5,6} AND w6 (by hw6_345)!
    exact hQ_dom (Q6.f 0) (Q6.f 5) (Q6.f 4) (Q6.f 3) hQ0cd (h_conn_path4 _ _ _ _ h05 hq45.symm hq34.symm)
      (by rcases hw6_345 with h3 | h4 | h5
          · exact Or.inr (Or.inr (Or.inr h3))
          · exact Or.inr (Or.inr (Or.inl h4))
          · exact Or.inr (Or.inl h5))
      (fun i => by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq01.symm))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq23))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq56.symm))))))


private lemma m0_1_n12_twin_k6
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1' : Finset V) (c d : V) (hcd : c ≠ d) (hcC : c ∈ C1') (hdC : d ∈ C1')
    (hC1'card : C1'.card = 8) (hC1'conn : IsConnectedSet G C1')
    (hmin_C1' : ∀ v ∈ C1', v ≠ c → v ≠ d → 3 ≤ (G.neighborFinset v ∩ C1').card)
    (hc2 : 2 ≤ (G.neighborFinset c ∩ C1').card) (hd2 : 2 ≤ (G.neighborFinset d ∩ C1').card)
    (h_ls6_of_D' : ∀ D' ⊆ C1', D'.card ≤ 4 → (c ∈ D' ∨ d ∈ D') →
      IsConnectedSet G D' → (∀ v ∈ C1', ∃ x ∈ D', x ∈ closedN G v) → (6 : ℝ) ≤ Ls G)
    (h_tr_of_hp : ∀ x₀ ∈ C1', (x₀ = c ∨ x₀ = d) →
      (∃ P : PathVec G 7, (∀ i, P.f i ∈ C1') ∧ (∀ v ∈ C1', ∃ i, P.f i = v) ∧ P.f 0 = x₀) →
      IsTraceable G)
    (hc3 : ¬ 3 ≤ (G.neighborFinset c ∩ C1').card)
    (hd3 : ¬ 3 ≤ (G.neighborFinset d ∩ C1').card)
    (hcd_adj : ¬ G.Adj c d)
    {k : ℕ} (PH : PathVec (G.induce (C1' : Set V)) k)
    (hmaxH : ∀ k', PathVec (G.induce (C1' : Set V)) k' → k' ≤ k)
    (hk6eq : k = 6) : IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
  haveI : Nonempty (C1' : Set V) := Finset.Nonempty.to_subtype (Finset.card_pos.mp (by omega : 0 < C1'.card))
  let H' := G.induce (C1' : Set V)
  have hH'conn : H'.Connected := induce_connected_of_isConnectedSet hC1'conn
  have hH'card : Fintype.card (C1' : Set V) = 8 := by simp only [Finset.coe_sort_coe, Fintype.card_coe, hC1'card]
  have hH'deg : ∀ v : (C1' : Set V), H'.degree v = (G.neighborFinset v.1 ∩ C1').card :=
    induce_degree_eq_card_inter C1'
  have hc_eq2 : H'.degree ⟨c, hcC⟩ = 2 := by rw [hH'deg]; dsimp only; omega
  have hd_eq2 : H'.degree ⟨d, hdC⟩ = 2 := by rw [hH'deg]; dsimp only; omega
  have hH'deg2 : ∀ v : (C1' : Set V), 2 ≤ H'.degree v := fun v => by
    rw [hH'deg]
    by_cases hvc : v.1 = c
    · rw [hvc]; exact hc2
    · by_cases hvd : v.1 = d
      · rw [hvd]; exact hd2
      · exact (hmin_C1' v.1 v.2 hvc hvd).trans' (by omega)
  have h_conn4 : ∀ x0 x1 x2 x3 : V, x0 ∈ C1' → x1 ∈ C1' → x2 ∈ C1' → x3 ∈ C1' →
      (c ∈ ({x0, x1, x2, x3} : Finset V) ∨ d ∈ ({x0, x1, x2, x3} : Finset V)) →
      IsConnectedSet G {x0, x1, x2, x3} →
      (∀ v ∈ C1', v = x0 ∨ v = x1 ∨ v = x2 ∨ v = x3 ∨ G.Adj v x0 ∨ G.Adj v x1 ∨ G.Adj v x2 ∨ G.Adj v x3) →
      IsTraceable G ∨ (6 : ℝ) ≤ Ls G := fun x0 x1 x2 x3 hx0 hx1 hx2 hx3 hcdm hconn hdom => by
    refine Or.inr (h_ls6_of_D' {x0, x1, x2, x3} (fun w hw => ?_) ?_ hcdm hconn (fun v hv => ?_))
    · rcases Finset.mem_insert.mp hw with rfl | hw1; exact hx0
      rcases Finset.mem_insert.mp hw1 with rfl | hw2; exact hx1
      rcases Finset.mem_insert.mp hw2 with rfl | hw3; exact hx2
      rw [Finset.mem_singleton.mp hw3]; exact hx3
    · have := Finset.card_insert_le x0 {x1, x2, x3}; have := Finset.card_insert_le x1 {x2, x3}
      have := Finset.card_insert_le x2 {x3}; rw [Finset.card_singleton] at *; omega
    · rcases hdom v hv with h | h | h | h | h0 | h1 | h2 | h3
      · exact ⟨x0, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x1, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x2, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x3, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x0, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x0).mpr h0)⟩
      · exact ⟨x1, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr h1)⟩
      · exact ⟨x2, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr h2)⟩
      · exact ⟨x3, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x3).mpr h3)⟩
  have h_conn_path4 : ∀ x0 x1 x2 x3 : V, G.Adj x0 x1 → G.Adj x1 x2 → G.Adj x2 x3 →
      IsConnectedSet G {x0, x1, x2, x3} := fun x0 x1 x2 x3 h01 h12 h23 =>
    isConnectedSet_insert_of_adj G (isConnectedSet_triple_of_adj G h12 h23) (Finset.mem_insert_self x1 _) h01
  have h_conn_star4 : ∀ x0 x1 x2 x3 : V, G.Adj x0 x1 → G.Adj x0 x2 → G.Adj x0 x3 →
      IsConnectedSet G {x0, x1, x2, x3} := fun x0 x1 x2 x3 h01 h02 h03 => by
    have h1 : IsConnectedSet G {x0, x2, x3} :=
      isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G h03) (Finset.mem_insert_self x0 _) h02.symm |> fun h => by
        convert h using 1; ext w; simp [or_left_comm]
    have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self x0 _) h01.symm
    convert h2 using 1; ext w; simp [or_left_comm]

  -- k = 6: 7-path + unique outside w
  let P6 : PathVec G 6 :=
    { f := fun i => (PH.f ⟨i.1, by omega⟩).1
      inj := fun x y hxy => Fin.ext (by have h := congrArg Fin.val (PH.inj (Subtype.ext hxy)); dsimp at h; exact h)
      adj := fun i => PH.adj ⟨i.1, by omega⟩ }
  have hP6cov : ∀ i : Fin 7, P6.f i ∈ C1' := fun i => (PH.f ⟨i.1, by omega⟩).2
  let P6H : PathVec H' 6 :=
    { f := fun i => PH.f ⟨i.1, by omega⟩
      inj := fun x y hxy => Fin.ext (by have h := congrArg Fin.val (PH.inj hxy); dsimp at h; exact h)
      adj := fun i => PH.adj ⟨i.1, by omega⟩ }
  obtain ⟨w, hw_not, hw_uniq⟩ := exists_unique_outside PH (by rw [hH'card, hk6eq])
  have h_no0 : ¬ H'.Adj (PH.f 0) w := fun h => max_path_not_adj_outside_start PH hmaxH hw_not h
  have h_no6 : ¬ H'.Adj (PH.f (Fin.last k)) w := fun h => max_path_not_adj_outside_end PH hmaxH hw_not h
  have h_w_sub : H'.neighborFinset w ⊆ {P6H.f 1, P6H.f 2, P6H.f 3, P6H.f 4, P6H.f 5} := fun y hy => by
    have hwy := (H'.mem_neighborFinset w y).mp hy
    have hy_in : y ∈ Set.range PH.f := by by_contra hnot; exact hwy.ne.symm (hw_uniq y hnot)
    obtain ⟨t, rfl⟩ := hy_in
    have ht0 : t.1 ≠ 0 := fun h0 => h_no0 ((Fin.ext h0 : t = 0) ▸ hwy.symm)
    have ht6 : t.1 ≠ 6 := fun h6 => h_no6 ((Fin.ext (by simp [Fin.last]; omega) : t = Fin.last k) ▸ hwy.symm)
    have htor : t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 := by have := t.2; omega
    rcases htor with h1 | h2 | h3 | h4 | h5
    · rw [show PH.f t = P6H.f 1 from congrArg PH.f (Fin.ext h1)]; simp
    · rw [show PH.f t = P6H.f 2 from congrArg PH.f (Fin.ext h2)]; simp
    · rw [show PH.f t = P6H.f 3 from congrArg PH.f (Fin.ext h3)]; simp
    · rw [show PH.f t = P6H.f 4 from congrArg PH.f (Fin.ext h4)]; simp
    · rw [show PH.f t = P6H.f 5 from congrArg PH.f (Fin.ext h5)]; simp
  have h_w_14 : H'.Adj w (P6H.f 1) ∨ H'.Adj w (P6H.f 2) ∨ H'.Adj w (P6H.f 3) ∨ H'.Adj w (P6H.f 4) := by
    by_contra hno; push Not at hno
    have hsub1 : H'.neighborFinset w ⊆ {P6H.f 5} := fun y hy => by
      have hy' := h_w_sub hy; have hwy := (H'.mem_neighborFinset w y).mp hy
      rcases Finset.mem_insert.mp hy' with rfl | hy1; exact absurd hwy hno.1
      rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd hwy hno.2.1
      rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd hwy hno.2.2.1
      rcases Finset.mem_insert.mp hy3 with rfl | hy4; exact absurd hwy hno.2.2.2
      exact hy4
    have hc := (Finset.card_le_card hsub1).trans (by simp : ({P6H.f 5} : Finset _).card ≤ 1)
    rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 w; omega
  have h_w_25 : H'.Adj w (P6H.f 2) ∨ H'.Adj w (P6H.f 3) ∨ H'.Adj w (P6H.f 4) ∨ H'.Adj w (P6H.f 5) := by
    by_contra hno; push Not at hno
    have hsub1 : H'.neighborFinset w ⊆ {P6H.f 1} := fun y hy => by
      have hy' := h_w_sub hy; have hwy := (H'.mem_neighborFinset w y).mp hy
      rcases Finset.mem_insert.mp hy' with rfl | hy1; simp
      rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd hwy hno.1
      rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd hwy hno.2.1
      rcases Finset.mem_insert.mp hy3 with rfl | hy4; exact absurd hwy hno.2.2.1
      rw [Finset.mem_singleton.mp hy4] at hwy; exact absurd hwy hno.2.2.2
    have hc := (Finset.card_le_card hsub1).trans (by simp : ({P6H.f 1} : Finset _).card ≤ 1)
    rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 w; omega

  -- Dispatch k = 6 (`P6H` + `w`):
  have hP6H_range : Set.range P6H.f = Set.range PH.f := by
    ext x; constructor
    · rintro ⟨t, rfl⟩; exact ⟨⟨t.1, by omega⟩, rfl⟩
    · rintro ⟨t, rfl⟩; exact ⟨⟨t.1, by omega⟩, rfl⟩
  have hw_sub_15 : H'.neighborFinset w ⊆ {P6H.f 1, P6H.f 2, P6H.f 3, P6H.f 4, P6H.f 5} := h_w_sub
  have hw_hit14 : H'.Adj w (P6H.f 1) ∨ H'.Adj w (P6H.f 2) ∨ H'.Adj w (P6H.f 3) ∨ H'.Adj w (P6H.f 4) := h_w_14
  have hw_hit25 : H'.Adj w (P6H.f 2) ∨ H'.Adj w (P6H.f 3) ∨ H'.Adj w (P6H.f 4) ∨ H'.Adj w (P6H.f 5) := h_w_25
  have hP6Hsurj : ∀ y : (C1' : Set V), y = w ∨ ∃ i : Fin 7, P6H.f i = y := fun y => by
    by_cases hy : y ∈ Set.range P6H.f
    · exact Or.inr hy
    · exact Or.inl (hw_uniq y (hP6H_range ▸ hy))
  by_cases h06 : H'.Adj (P6H.f 0) (P6H.f 6)
  · let C7 : CycleVec H' 7 :=
      { hm := by omega
        f := P6H.f
        inj := P6H.inj
        adj := fun t => by
          fin_cases t
          · exact P6H.adj 0
          · exact P6H.adj 1
          · exact P6H.adj 2
          · exact P6H.adj 3
          · exact P6H.adj 4
          · exact P6H.adj 5
          · exact h06.symm }
    by_cases hcw : (⟨c, hcC⟩ : (C1' : Set V)) = w
    · obtain ⟨td, htd⟩ := (hP6Hsurj ⟨d, hdC⟩).resolve_left (fun h => hcd (congrArg Subtype.val (hcw.trans h.symm)))
      let C7r := C7.rotate td
      exact m0_1_n12_twin_k6_cyc7 G C1' c d hcd hcC hdC hC1'card hC1'conn hmin_C1' hc2 hd2 h_ls6_of_D' h_tr_of_hp hc3 hd3 hcd_adj hmaxH hk6eq C7r (Or.inr (by
        dsimp [C7r]
        have h0 : (C7.rotate td).f 0 = C7.f td := by
          dsimp [CycleVec.rotate]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt td.2]
        simpa [h0, C7, htd]))
    · obtain ⟨tc, htc⟩ := (hP6Hsurj ⟨c, hcC⟩).resolve_left hcw
      let C7r := C7.rotate tc
      exact m0_1_n12_twin_k6_cyc7 G C1' c d hcd hcC hdC hC1'card hC1'conn hmin_C1' hc2 hd2 h_ls6_of_D' h_tr_of_hp hc3 hd3 hcd_adj hmaxH hk6eq C7r (Or.inl (by
        dsimp [C7r]
        have h0 : (C7.rotate tc).f 0 = C7.f tc := by
          dsimp [CycleVec.rotate]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt tc.2]
        simpa [h0, C7, htc]))
  · have h_no_end : ∀ y : (C1' : Set V), y ∉ Set.range P6H.f → ¬ H'.Adj (P6H.f 0) y ∧ ¬ H'.Adj (P6H.f 6) y :=
      fun y hy => ⟨max_path_not_adj_outside_start PH hmaxH (hP6H_range ▸ hy),
        (by
          have h := max_path_not_adj_outside_end PH hmaxH (hP6H_range ▸ hy)
          rw [show PH.f (Fin.last k) = P6H.f 6 from congrArg PH.f (Fin.ext (by simp [Fin.last, hk6eq]))] at h
          exact h)⟩
    by_cases h0cd : (P6H.f 0).1 = c ∨ (P6H.f 0).1 = d
    · exact m0_1_n12_twin_k6_noncyc G C1' c d hcd hcC hdC hC1'card hC1'conn hmin_C1' hc2 hd2 h_ls6_of_D' h_tr_of_hp hc3 hd3 hcd_adj hmaxH hk6eq P6H h_no_end h06 h0cd
    · by_cases h6cd : (P6H.f 6).1 = c ∨ (P6H.f 6).1 = d
      · let P6Hr := P6H.reverse
        have hP6Hr_range : Set.range P6Hr.f = Set.range P6H.f := by
          ext x; constructor
          · rintro ⟨t, rfl⟩; exact ⟨t.rev, by simp [P6Hr, PathVec.reverse]⟩
          · rintro ⟨t, rfl⟩; exact ⟨t.rev, by simp [P6Hr, PathVec.reverse]⟩
        have hr0 : (P6Hr.f 0).1 = (P6H.f 6).1 := by simp [P6Hr, PathVec.reverse, Fin.rev]
        have hr6 : (P6Hr.f 6).1 = (P6H.f 0).1 := by simp [P6Hr, PathVec.reverse, Fin.rev]
        exact m0_1_n12_twin_k6_noncyc G C1' c d hcd hcC hdC hC1'card hC1'conn hmin_C1' hc2 hd2 h_ls6_of_D' h_tr_of_hp hc3 hd3 hcd_adj hmaxH hk6eq P6Hr (fun y hy => by
          rw [hP6Hr_range] at hy
          have hne := h_no_end y hy
          refine ⟨?_, ?_⟩
          · have : P6Hr.f 0 = P6H.f 6 := by simp [P6Hr, PathVec.reverse, Fin.rev]
            exact this ▸ hne.2
          · have : P6Hr.f 6 = P6H.f 0 := by simp [P6Hr, PathVec.reverse, Fin.rev]
            exact this ▸ hne.1) (by
          have h1 : P6Hr.f 0 = P6H.f 6 := by simp [P6Hr, PathVec.reverse, Fin.rev]
          have h2 : P6Hr.f 6 = P6H.f 0 := by simp [P6Hr, PathVec.reverse, Fin.rev]
          rw [h1, h2]; exact fun h => h06 h.symm) (hr0 ▸ h6cd)
      · push Not at h0cd h6cd
        have h0deg3 : 3 ≤ H'.degree (P6H.f 0) := by
          rw [hH'deg]; exact hmin_C1' _ (P6H.f 0).2 h0cd.1 h0cd.2
        have h6deg3 : 3 ≤ H'.degree (P6H.f 6) := by
          rw [hH'deg]; exact hmin_C1' _ (P6H.f 6).2 h6cd.1 h6cd.2
        have h0_hit25 : H'.Adj (P6H.f 0) (P6H.f 2) ∨ H'.Adj (P6H.f 0) (P6H.f 3) ∨
            H'.Adj (P6H.f 0) (P6H.f 4) ∨ H'.Adj (P6H.f 0) (P6H.f 5) := by
          by_contra hno; push Not at hno
          have hsub1 : H'.neighborFinset (P6H.f 0) ⊆ {P6H.f 1} := fun y hy => by
            have h0y := (H'.mem_neighborFinset _ _).mp hy
            rcases hP6Hsurj y with rfl | ⟨t, rfl⟩
            · exact absurd h0y h_no0
            · fin_cases t
              · exact absurd h0y (H'.loopless.irrefl _)
              · simp
              · exact absurd h0y hno.1
              · exact absurd h0y hno.2.1
              · exact absurd h0y hno.2.2.1
              · exact absurd h0y hno.2.2.2
              · exact absurd h0y h06
          have hc := (Finset.card_le_card hsub1).trans (by simp : ({P6H.f 1} : Finset _).card ≤ 1)
          rw [H'.card_neighborFinset_eq_degree] at hc; omega
        have h6_hit14 : H'.Adj (P6H.f 6) (P6H.f 1) ∨ H'.Adj (P6H.f 6) (P6H.f 2) ∨
            H'.Adj (P6H.f 6) (P6H.f 3) ∨ H'.Adj (P6H.f 6) (P6H.f 4) := by
          by_contra hno; push Not at hno
          have hsub5 : H'.neighborFinset (P6H.f 6) ⊆ {P6H.f 5} := fun y hy => by
            have h6y := (H'.mem_neighborFinset _ _).mp hy
            rcases hP6Hsurj y with hyw | ⟨t, rfl⟩
            · rw [hyw] at h6y; exact absurd h6y (by simpa [P6H, Fin.last, hk6eq] using h_no6)
            · fin_cases t
              · exact absurd h6y.symm h06
              · exact absurd h6y hno.1
              · exact absurd h6y hno.2.1
              · exact absurd h6y hno.2.2.1
              · exact absurd h6y hno.2.2.2
              · simp
              · exact absurd h6y (H'.loopless.irrefl _)
          have hc := (Finset.card_le_card hsub5).trans (by simp : ({P6H.f 5} : Finset _).card ≤ 1)
          rw [H'.card_neighborFinset_eq_degree] at hc; omega
        by_cases h14cd : c ∈ ({(P6H.f 1).1, (P6H.f 2).1, (P6H.f 3).1, (P6H.f 4).1} : Finset V) ∨
            d ∈ ({(P6H.f 1).1, (P6H.f 2).1, (P6H.f 3).1, (P6H.f 4).1} : Finset V)
        · exact h_conn4 (P6H.f 1).1 (P6H.f 2).1 (P6H.f 3).1 (P6H.f 4).1
            (P6H.f 1).2 (P6H.f 2).2 (P6H.f 3).2 (P6H.f 4).2 h14cd
            (h_conn_path4 _ _ _ _ (P6H.adj 1) (P6H.adj 2) (P6H.adj 3)) (fun v hv => by
            rcases hP6Hsurj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
            · rw [show v = w.1 from congrArg Subtype.val hvw]
              rcases hw_hit14 with h | h | h | h
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
            · rw [show v = (P6H.f t).1 from congrArg Subtype.val ht.symm]
              fin_cases t
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (P6H.adj 0)))))
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (P6H.adj 4).symm))))))
              · rcases h6_hit14 with h | h | h | h
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
        · have h25cd : c ∈ ({(P6H.f 2).1, (P6H.f 3).1, (P6H.f 4).1, (P6H.f 5).1} : Finset V) ∨
              d ∈ ({(P6H.f 2).1, (P6H.f 3).1, (P6H.f 4).1, (P6H.f 5).1} : Finset V) := by
            by_cases hcw : (⟨c, hcC⟩ : (C1' : Set V)) = w
            · obtain ⟨td, htd⟩ := (hP6Hsurj ⟨d, hdC⟩).resolve_left (fun h => hcd (congrArg Subtype.val (hcw.trans h.symm)))
              have htd5 : td = 5 := by
                fin_cases td
                · exact absurd (congrArg Subtype.val htd) h0cd.2
                · exfalso; apply h14cd; exact Or.inr (by rw [← show (P6H.f _).1 = d from by simpa using congrArg Subtype.val htd]; simp)
                · exfalso; apply h14cd; exact Or.inr (by rw [← show (P6H.f _).1 = d from by simpa using congrArg Subtype.val htd]; simp)
                · exfalso; apply h14cd; exact Or.inr (by rw [← show (P6H.f _).1 = d from by simpa using congrArg Subtype.val htd]; simp)
                · exfalso; apply h14cd; exact Or.inr (by rw [← show (P6H.f _).1 = d from by simpa using congrArg Subtype.val htd]; simp)
                · rfl
                · exact absurd (congrArg Subtype.val htd) h6cd.2
              exact Or.inr (by rw [← show (P6H.f 5).1 = d from by simpa [htd5] using congrArg Subtype.val htd]; simp)
            · obtain ⟨tc, htc⟩ := (hP6Hsurj ⟨c, hcC⟩).resolve_left hcw
              have htc5 : tc = 5 := by
                fin_cases tc
                · exact absurd (congrArg Subtype.val htc) h0cd.1
                · exfalso; apply h14cd; exact Or.inl (by rw [← show (P6H.f _).1 = c from by simpa using congrArg Subtype.val htc]; simp)
                · exfalso; apply h14cd; exact Or.inl (by rw [← show (P6H.f _).1 = c from by simpa using congrArg Subtype.val htc]; simp)
                · exfalso; apply h14cd; exact Or.inl (by rw [← show (P6H.f _).1 = c from by simpa using congrArg Subtype.val htc]; simp)
                · exfalso; apply h14cd; exact Or.inl (by rw [← show (P6H.f _).1 = c from by simpa using congrArg Subtype.val htc]; simp)
                · rfl
                · exact absurd (congrArg Subtype.val htc) h6cd.1
              exact Or.inl (by rw [← show (P6H.f 5).1 = c from by simpa [htc5] using congrArg Subtype.val htc]; simp)
          exact h_conn4 (P6H.f 2).1 (P6H.f 3).1 (P6H.f 4).1 (P6H.f 5).1
            (P6H.f 2).2 (P6H.f 3).2 (P6H.f 4).2 (P6H.f 5).2 h25cd
            (h_conn_path4 _ _ _ _ (P6H.adj 2) (P6H.adj 3) (P6H.adj 4)) (fun v hv => by
            rcases hP6Hsurj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
            · rw [show v = w.1 from congrArg Subtype.val hvw]
              rcases hw_hit25 with h | h | h | h
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
            · rw [show v = (P6H.f t).1 from congrArg Subtype.val ht.symm]
              fin_cases t
              · rcases h0_hit25 with h | h | h | h
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (P6H.adj 1)))))
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (P6H.adj 5).symm)))))))


private lemma m0_1_n12_twin_k7
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1' : Finset V) (c d : V) (hcd : c ≠ d) (hcC : c ∈ C1') (hdC : d ∈ C1')
    (hC1'card : C1'.card = 8) (hC1'conn : IsConnectedSet G C1')
    (hmin_C1' : ∀ v ∈ C1', v ≠ c → v ≠ d → 3 ≤ (G.neighborFinset v ∩ C1').card)
    (hc2 : 2 ≤ (G.neighborFinset c ∩ C1').card) (hd2 : 2 ≤ (G.neighborFinset d ∩ C1').card)
    (h_ls6_of_D' : ∀ D' ⊆ C1', D'.card ≤ 4 → (c ∈ D' ∨ d ∈ D') →
      IsConnectedSet G D' → (∀ v ∈ C1', ∃ x ∈ D', x ∈ closedN G v) → (6 : ℝ) ≤ Ls G)
    (h_tr_of_hp : ∀ x₀ ∈ C1', (x₀ = c ∨ x₀ = d) →
      (∃ P : PathVec G 7, (∀ i, P.f i ∈ C1') ∧ (∀ v ∈ C1', ∃ i, P.f i = v) ∧ P.f 0 = x₀) →
      IsTraceable G)
    (hc3 : ¬ 3 ≤ (G.neighborFinset c ∩ C1').card)
    (hd3 : ¬ 3 ≤ (G.neighborFinset d ∩ C1').card)
    (hcd_adj : ¬ G.Adj c d)
    {k : ℕ} (PH : PathVec (G.induce (C1' : Set V)) k)
    (hmaxH : ∀ k', PathVec (G.induce (C1' : Set V)) k' → k' ≤ k)
    (hk7eq : k = 7) : IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
  haveI : Nonempty (C1' : Set V) := Finset.Nonempty.to_subtype (Finset.card_pos.mp (by omega : 0 < C1'.card))
  let H' := G.induce (C1' : Set V)
  have hH'conn : H'.Connected := induce_connected_of_isConnectedSet hC1'conn
  have hH'card : Fintype.card (C1' : Set V) = 8 := by simp only [Finset.coe_sort_coe, Fintype.card_coe, hC1'card]
  have hH'deg : ∀ v : (C1' : Set V), H'.degree v = (G.neighborFinset v.1 ∩ C1').card :=
    induce_degree_eq_card_inter C1'
  have hc_eq2 : H'.degree ⟨c, hcC⟩ = 2 := by rw [hH'deg]; dsimp only; omega
  have hd_eq2 : H'.degree ⟨d, hdC⟩ = 2 := by rw [hH'deg]; dsimp only; omega
  have hH'deg2 : ∀ v : (C1' : Set V), 2 ≤ H'.degree v := fun v => by
    rw [hH'deg]
    by_cases hvc : v.1 = c
    · rw [hvc]; exact hc2
    · by_cases hvd : v.1 = d
      · rw [hvd]; exact hd2
      · exact (hmin_C1' v.1 v.2 hvc hvd).trans' (by omega)
  have h_conn4 : ∀ x0 x1 x2 x3 : V, x0 ∈ C1' → x1 ∈ C1' → x2 ∈ C1' → x3 ∈ C1' →
      (c ∈ ({x0, x1, x2, x3} : Finset V) ∨ d ∈ ({x0, x1, x2, x3} : Finset V)) →
      IsConnectedSet G {x0, x1, x2, x3} →
      (∀ v ∈ C1', v = x0 ∨ v = x1 ∨ v = x2 ∨ v = x3 ∨ G.Adj v x0 ∨ G.Adj v x1 ∨ G.Adj v x2 ∨ G.Adj v x3) →
      IsTraceable G ∨ (6 : ℝ) ≤ Ls G := fun x0 x1 x2 x3 hx0 hx1 hx2 hx3 hcdm hconn hdom => by
    refine Or.inr (h_ls6_of_D' {x0, x1, x2, x3} (fun w hw => ?_) ?_ hcdm hconn (fun v hv => ?_))
    · rcases Finset.mem_insert.mp hw with rfl | hw1; exact hx0
      rcases Finset.mem_insert.mp hw1 with rfl | hw2; exact hx1
      rcases Finset.mem_insert.mp hw2 with rfl | hw3; exact hx2
      rw [Finset.mem_singleton.mp hw3]; exact hx3
    · have := Finset.card_insert_le x0 {x1, x2, x3}; have := Finset.card_insert_le x1 {x2, x3}
      have := Finset.card_insert_le x2 {x3}; rw [Finset.card_singleton] at *; omega
    · rcases hdom v hv with h | h | h | h | h0 | h1 | h2 | h3
      · exact ⟨x0, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x1, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x2, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x3, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x0, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x0).mpr h0)⟩
      · exact ⟨x1, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr h1)⟩
      · exact ⟨x2, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr h2)⟩
      · exact ⟨x3, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x3).mpr h3)⟩
  have h_conn_path4 : ∀ x0 x1 x2 x3 : V, G.Adj x0 x1 → G.Adj x1 x2 → G.Adj x2 x3 →
      IsConnectedSet G {x0, x1, x2, x3} := fun x0 x1 x2 x3 h01 h12 h23 =>
    isConnectedSet_insert_of_adj G (isConnectedSet_triple_of_adj G h12 h23) (Finset.mem_insert_self x1 _) h01
  have h_conn_star4 : ∀ x0 x1 x2 x3 : V, G.Adj x0 x1 → G.Adj x0 x2 → G.Adj x0 x3 →
      IsConnectedSet G {x0, x1, x2, x3} := fun x0 x1 x2 x3 h01 h02 h03 => by
    have h1 : IsConnectedSet G {x0, x2, x3} :=
      isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G h03) (Finset.mem_insert_self x0 _) h02.symm |> fun h => by
        convert h using 1; ext w; simp [or_left_comm]
    have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self x0 _) h01.symm
    convert h2 using 1; ext w; simp [or_left_comm]

  let P7 : PathVec G 7 :=
    { f := fun i => (PH.f ⟨i.1, by omega⟩).1
      inj := fun x y hxy => Fin.ext (by have h := congrArg Fin.val (PH.inj (Subtype.ext hxy)); dsimp at h; exact h)
      adj := fun i => PH.adj ⟨i.1, by omega⟩ }
  have hP7cov : ∀ i : Fin 8, P7.f i ∈ C1' := fun i => (PH.f ⟨i.1, by omega⟩).2
  have hP7surj : ∀ v ∈ C1', ∃ i : Fin 8, P7.f i = v := fun v hv => by
    have heq : Finset.univ.image PH.f = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_image_of_injective _ PH.inj, Finset.card_univ, Finset.card_univ, Fintype.card_fin, hH'card]; omega)
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_univ (⟨v, hv⟩ : (C1' : Set V)))
    exact ⟨⟨t.1, by omega⟩, by simpa [P7] using congrArg Subtype.val ht⟩
  by_cases h0cd : P7.f 0 = c ∨ P7.f 0 = d
  · exact Or.inl (h_tr_of_hp (P7.f 0) (hP7cov 0) h0cd ⟨P7, hP7cov, hP7surj, rfl⟩)
  · by_cases h7cd : P7.f 7 = c ∨ P7.f 7 = d
    · let P7r := P7.reverse
      have h7r0 : P7r.f 0 = P7.f 7 := by simp [P7r, PathVec.reverse, Fin.rev]
      exact Or.inl (h_tr_of_hp (P7.f 7) (hP7cov 7) h7cd ⟨P7r, fun i => hP7cov _, fun v hv => by
        obtain ⟨t, ht⟩ := hP7surj v hv
        exact ⟨t.rev, by simpa [P7r, PathVec.reverse] using ht⟩, h7r0⟩)
    · push Not at h0cd h7cd
      have h0deg3 : 3 ≤ (G.neighborFinset (P7.f 0) ∩ C1').card := hmin_C1' (P7.f 0) (hP7cov 0) h0cd.1 h0cd.2
      have h7deg3 : 3 ≤ (G.neighborFinset (P7.f 7) ∩ C1').card := hmin_C1' (P7.f 7) (hP7cov 7) h7cd.1 h7cd.2
      have hp01 : G.Adj (P7.f 0) (P7.f 1) := P7.adj 0
      have hp12 : G.Adj (P7.f 1) (P7.f 2) := P7.adj 1
      have hp23 : G.Adj (P7.f 2) (P7.f 3) := P7.adj 2
      have hp34 : G.Adj (P7.f 3) (P7.f 4) := P7.adj 3
      have hp45 : G.Adj (P7.f 4) (P7.f 5) := P7.adj 4
      have hp56 : G.Adj (P7.f 5) (P7.f 6) := P7.adj 5
      have hp67 : G.Adj (P7.f 6) (P7.f 7) := P7.adj 6
      have h_cyc8_perm : ∀ (p8 : Fin 8 → Fin 8), Function.Injective p8 →
          (∀ t : Fin 7, G.Adj (P7.f (p8 t.castSucc)) (P7.f (p8 t.succ))) →
          G.Adj (P7.f (p8 0)) (P7.f (p8 7)) → IsTraceable G := fun p8 hp8inj hp8adj h07' => by
        let Q0 : PathVec G 7 := ⟨fun t => P7.f (p8 t), P7.inj.comp hp8inj, hp8adj⟩
        let C8' : CycleVec (G.induce (C1' : Set V)) 8 :=
          { hm := by omega, f := fun t => ⟨Q0.f t, hP7cov _⟩,
            inj := fun x y hxy => Q0.inj (Subtype.ext_iff.mp hxy),
            adj := fun t => by
              fin_cases t <;> first | exact Q0.adj 0 | exact Q0.adj 1 | exact Q0.adj 2 | exact Q0.adj 3 | exact Q0.adj 4 | exact Q0.adj 5 | exact Q0.adj 6 | exact h07'.symm }
        obtain ⟨r, hr⟩ := hP7surj c hcC
        obtain ⟨r', hr'⟩ := Finite.injective_iff_surjective.mp hp8inj r
        let C8r := C8'.rotate r'
        let Q : PathVec G 7 := ⟨fun t => (C8r.f t).1, fun x y hxy => C8r.inj (Subtype.ext hxy), fun t => by
          have h := C8r.adj t.castSucc
          have hm : (t.castSucc.1 + 1) % 8 = t.succ.1 := Nat.mod_eq_of_lt t.succ.2
          rwa [show (⟨(t.castSucc.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = t.succ from Fin.ext hm] at h⟩
        exact h_tr_of_hp c hcC (Or.inl rfl) ⟨Q, fun t => (C8r.f t).2, fun v hv => by
          have heq : C8r.verts = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [C8r.card_verts, Finset.card_univ, hH'card])
          obtain ⟨t, ht⟩ := C8r.mem_verts.mp (heq ▸ Finset.mem_univ (⟨v, hv⟩ : (C1' : Set V)))
          exact ⟨t, congrArg Subtype.val ht⟩, by
            dsimp [Q]
            have h0 : C8r.f 0 = C8'.f r' := by
              dsimp [C8r, CycleVec.rotate]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt r'.2]
            rw [h0]
            simpa [C8', Q0, hr', hr]⟩
      by_cases h07 : G.Adj (P7.f 0) (P7.f 7)
      · exact Or.inl (h_cyc8_perm id Function.injective_id (fun t => P7.adj t) h07)
      · by_cases hx1 : G.Adj (P7.f 0) (P7.f 2) ∧ G.Adj (P7.f 7) (P7.f 1)
        · exact Or.inl (h_cyc8_perm ![0, 1, 7, 6, 5, 4, 3, 2] (by decide) (fun t => by
            fin_cases t <;> first | exact hp01 | exact hx1.2.symm | exact hp67.symm | exact hp56.symm | exact hp45.symm | exact hp34.symm | exact hp23.symm) hx1.1)
        · by_cases hx2 : G.Adj (P7.f 0) (P7.f 3) ∧ G.Adj (P7.f 7) (P7.f 2)
          · exact Or.inl (h_cyc8_perm ![0, 1, 2, 7, 6, 5, 4, 3] (by decide) (fun t => by
              fin_cases t <;> first | exact hp01 | exact hp12 | exact hx2.2.symm | exact hp67.symm | exact hp56.symm | exact hp45.symm | exact hp34.symm) hx2.1)
          · by_cases hx3 : G.Adj (P7.f 0) (P7.f 4) ∧ G.Adj (P7.f 7) (P7.f 3)
            · exact Or.inl (h_cyc8_perm ![0, 1, 2, 3, 7, 6, 5, 4] (by decide) (fun t => by
                fin_cases t <;> first | exact hp01 | exact hp12 | exact hp23 | exact hx3.2.symm | exact hp67.symm | exact hp56.symm | exact hp45.symm) hx3.1)
            · by_cases hx4 : G.Adj (P7.f 0) (P7.f 5) ∧ G.Adj (P7.f 7) (P7.f 4)
              · exact Or.inl (h_cyc8_perm ![0, 1, 2, 3, 4, 7, 6, 5] (by decide) (fun t => by
                  fin_cases t <;> first | exact hp01 | exact hp12 | exact hp23 | exact hp34 | exact hx4.2.symm | exact hp67.symm | exact hp56.symm) hx4.1)
              · by_cases hx5 : G.Adj (P7.f 0) (P7.f 6) ∧ G.Adj (P7.f 7) (P7.f 5)
                · exact Or.inl (h_cyc8_perm ![0, 1, 2, 3, 4, 5, 7, 6] (by decide) (fun t => by
                    fin_cases t <;> first | exact hp01 | exact hp12 | exact hp23 | exact hp34 | exact hp45 | exact hx5.2.symm | exact hp67.symm) hx5.1)
                · -- No crossing: show by pigeonhole that N(P7 0) = {1,2,3} and N(P7 7) = {4,5,6} OR {P7 2,3,4,5} dominates!
                  -- Specifically: if c ∈ {2,3,4,5} or d ∈ {2,3,4,5}, check when {2,3,4,5} dominates; else {c,d} = {1,6}!
                  -- Let's show: N(0) ⊆ {1..6} and N(7) ⊆ {1..6}, both card ≥ 3, no i with 0~(i+1) ∧ 7~i.
                  have h0_sub : G.neighborFinset (P7.f 0) ∩ C1' ⊆ {P7.f 1, P7.f 2, P7.f 3, P7.f 4, P7.f 5, P7.f 6} := fun y hy => by
                    obtain ⟨t, rfl⟩ := hP7surj y (Finset.mem_inter.mp hy).2
                    have h0y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
                    fin_cases t
                    · exact absurd h0y (G.loopless.irrefl _)
                    · simp
                    · simp
                    · simp
                    · simp
                    · simp
                    · simp
                    · exact absurd h0y h07
                  have h7_sub : G.neighborFinset (P7.f 7) ∩ C1' ⊆ {P7.f 1, P7.f 2, P7.f 3, P7.f 4, P7.f 5, P7.f 6} := fun y hy => by
                    obtain ⟨t, rfl⟩ := hP7surj y (Finset.mem_inter.mp hy).2
                    have h7y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
                    fin_cases t
                    · exact absurd h7y (fun h => h07 h.symm)
                    · simp
                    · simp
                    · simp
                    · simp
                    · simp
                    · simp
                    · exact absurd h7y (G.loopless.irrefl _)
                  -- Show: ∃ j ∈ {2,3,4,5,6}, G.Adj (P7.f 0) (P7.f j) ∧ ... actually by pigeonhole on {1,2,3,4,5} (5 slots):
                  -- Let A0 = {i ∈ Fin 5 | G.Adj (P7.f 0) (P7.f (i+2))} (size ≥ 2 since 1 is excluded -> at least 2 in {2,3,4,5,6})
                  -- Let A7 = {i ∈ Fin 5 | G.Adj (P7.f 7) (P7.f (i+1))} (size ≥ 2 since 6 is excluded -> at least 2 in {1,2,3,4,5})
                  -- Actually: if 0~6 (i=4 in A0), then ¬7~5! If 0~5 (i=3), ¬7~4! etc.
                  -- If 0 hits ANY of {4,5,6} AND 7 hits ANY of {1,2,3}, wait: could 0~6 and 7~1? Yes!
                  -- Look: {0, 1, 6, 7} vs {2, 3, 4, 5}! If 0 hits {2,3,4,5} AND 7 hits {2,3,4,5}, then {2,3,4,5} dominates ALL 8!
                  -- What if 0 does NOT hit {2,3,4,5}? Then N(0) = {1, 6} (only 2 < 3, IMPOSSIBLE!!)!
                  -- WAIT A SECOND!! |{1, 6}| = 2 < 3!!
                  -- SO P7.f 0 MUST HIT {P7.f 2, P7.f 3, P7.f 4, P7.f 5} AND P7.f 7 MUST HIT {P7.f 2, P7.f 3, P7.f 4, P7.f 5}!!
                  have h0_hit25 : G.Adj (P7.f 0) (P7.f 2) ∨ G.Adj (P7.f 0) (P7.f 3) ∨
                      G.Adj (P7.f 0) (P7.f 4) ∨ G.Adj (P7.f 0) (P7.f 5) := by
                    by_contra hno; push Not at hno
                    have hsub : G.neighborFinset (P7.f 0) ∩ C1' ⊆ {P7.f 1, P7.f 6} := fun y hy => by
                      obtain ⟨t, rfl⟩ := hP7surj y (Finset.mem_inter.mp hy).2
                      have h0y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
                      fin_cases t
                      · exact absurd h0y (G.loopless.irrefl _)
                      · simp
                      · exact absurd h0y hno.1
                      · exact absurd h0y hno.2.1
                      · exact absurd h0y hno.2.2.1
                      · exact absurd h0y hno.2.2.2
                      · simp
                      · exact absurd h0y h07
                    have hc := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
                  have h7_hit25 : G.Adj (P7.f 7) (P7.f 2) ∨ G.Adj (P7.f 7) (P7.f 3) ∨
                      G.Adj (P7.f 7) (P7.f 4) ∨ G.Adj (P7.f 7) (P7.f 5) := by
                    by_contra hno; push Not at hno
                    have hsub : G.neighborFinset (P7.f 7) ∩ C1' ⊆ {P7.f 1, P7.f 6} := fun y hy => by
                      obtain ⟨t, rfl⟩ := hP7surj y (Finset.mem_inter.mp hy).2
                      have h7y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
                      fin_cases t
                      · exact absurd h7y (fun h => h07 h.symm)
                      · simp
                      · exact absurd h7y hno.1
                      · exact absurd h7y hno.2.1
                      · exact absurd h7y hno.2.2.1
                      · exact absurd h7y hno.2.2.2
                      · simp
                      · exact absurd h7y (G.loopless.irrefl _)
                    have hc := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
                  by_cases hcd25 : c ∈ ({P7.f 2, P7.f 3, P7.f 4, P7.f 5} : Finset V) ∨
                      d ∈ ({P7.f 2, P7.f 3, P7.f 4, P7.f 5} : Finset V)
                  · exact h_conn4 (P7.f 2) (P7.f 3) (P7.f 4) (P7.f 5) (hP7cov 2) (hP7cov 3) (hP7cov 4) (hP7cov 5)
                      hcd25 (h_conn_path4 _ _ _ _ hp23 hp34 hp45) (fun v hv => by
                        obtain ⟨t, rfl⟩ := hP7surj v hv
                        fin_cases t
                        · rcases h0_hit25 with h | h | h | h
                          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp12))))
                        · exact Or.inl rfl
                        · exact Or.inr (Or.inl rfl)
                        · exact Or.inr (Or.inr (Or.inl rfl))
                        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp56.symm))))))
                        · rcases h7_hit25 with h | h | h | h
                          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
                  · -- {c, d} = {P7.f 1, P7.f 6}!
                    push Not at hcd25
                    have hcd25' : (c ≠ P7.f 2 ∧ c ≠ P7.f 3 ∧ c ≠ P7.f 4 ∧ c ≠ P7.f 5) ∧
                        (d ≠ P7.f 2 ∧ d ≠ P7.f 3 ∧ d ≠ P7.f 4 ∧ d ≠ P7.f 5) := by
                      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hcd25
                    have h1cd : P7.f 1 = c ∨ P7.f 1 = d := by
                      obtain ⟨t, ht⟩ := hP7surj c hcC
                      have htor : t.1 = 1 ∨ t.1 = 6 := by
                        fin_cases t
                        · exact absurd (by simpa using ht.symm) h0cd.1.symm
                        · exact Or.inl rfl
                        · exact absurd (by simpa using ht.symm) hcd25'.1.1
                        · exact absurd (by simpa using ht.symm) hcd25'.1.2.1
                        · exact absurd (by simpa using ht.symm) hcd25'.1.2.2.1
                        · exact absurd (by simpa using ht.symm) hcd25'.1.2.2.2
                        · exact Or.inr rfl
                        · exact absurd (by simpa using ht.symm) h7cd.1.symm
                      rcases htor with h1 | h6
                      · exact Or.inl (by rw [← ht]; congr 1; exact Fin.ext h1.symm)
                      · have ht6 : P7.f 6 = c := by rw [← ht]; congr 1; exact Fin.ext h6.symm
                        obtain ⟨td, htd⟩ := hP7surj d hdC
                        have htd1 : td.1 = 1 := by
                          fin_cases td
                          · exact absurd (by simpa using htd.symm) h0cd.2.symm
                          · rfl
                          · exact absurd (by simpa using htd.symm) hcd25'.2.1
                          · exact absurd (by simpa using htd.symm) hcd25'.2.2.1
                          · exact absurd (by simpa using htd.symm) hcd25'.2.2.2.1
                          · exact absurd (by simpa using htd.symm) hcd25'.2.2.2.2
                          · exact absurd (ht6.symm.trans (by simpa using htd)) hcd
                          · exact absurd (by simpa using htd.symm) h7cd.2.symm
                        exact Or.inr (by rw [← htd]; congr 1; exact Fin.ext htd1.symm)
                    -- Wait: if P7.f 0 ~ P7.f 2, then [P7.f 1, P7.f 0, P7.f 2, P7.f 3, P7.f 4, P7.f 5, P7.f 6, P7.f 7] is an 8-path from P7.f 1 ∈ {c, d}!!
                    -- And symmetrically if P7.f 7 ~ P7.f 5, [P7.f 6, P7.f 7, P7.f 5, P7.f 4, P7.f 3, P7.f 2, P7.f 1, P7.f 0] is an 8-path from P7.f 6 ∈ {c, d}!!
                    -- And if ¬ 0~2 AND ¬ 7~5: what if 0~3 (or 0~4 or 0~5 or 0~6)?
                    -- Wait: P7.f 1 ∈ {c, d} has degree 2!Wait: 0 ~ 2 ⇒ 8-path from P7.f 1!
                    -- What if ¬ 0 ~ 2? Then N(P7.f 0) ⊆ {1, 3, 4, 5, 6}; if 0 ~ 3, 7 can't hit 2!
                    -- Wait: if 0 ~ 2 gives 8-path from P7.f 1, what about {0, 1, 2, 3, 4, 5, 6, 7} when ¬ 0 ~ 2 and ¬ 7 ~ 5?!
                    -- Look: if ¬ 0 ~ 2 AND ¬ 7 ~ 5, AND P7.f 1 ∈ {c, d} (deg=2, N(1)={0,2}) AND P7.f 6 ∈ {c, d} (deg=2, N(6)={5,7}):
                    -- Wait: then P7.f 0 has deg ≥ 3, P7.f 7 has deg ≥ 3:
                    --   If 0~6: ¬ 7~5 (already assumed!).Wait if 0~6 AND 0~3: [1, 0, 6, 7]? No!
                    --   Check ALL 8-paths or {1, 0, ...}!! Wait: if P7.f 1 has deg = 2 (`0, 2`) and P7.f 6 has deg = 2 (`5, 7`),
                    --   then D' = {P7.f 1, P7.f 0, P7.f 5, P7.f 6}? Only if 0 ~ 5 (`[1, 0, 5, 6]` has 4 vertices:
                    --   `P7.f 1` hits `0, 2`; `P7.f 0` hits `1, 5`; `P7.f 5` hits `4, 6`; `P7.f 6` hits `5, 7` — ONLY `P7.f 3` MISSED, AND `P7.f 0` HAS `deg ≥ 3`, SO IF `P7.f 0 ~ P7.f 3`? No, `{1, 0, 3, 4}` doesn't hit 6,7; `{1, 0, 4, 5}` hits `0, 1, 2, 3, 4, 5, 6` — ONLY MISSES `7` (`0~7` excluded, `4~7` or `5~7` excluded? Wait `7` CAN hit `4`!!)!
                    --   EVEN BETTER: if ¬ 0~2 and ¬ 7~5:
                    --     0 hits ≥ 2 of {3, 4, 5, 6} (AND ¬ 0~2, ¬ 0~7).
                    --     7 hits ≥ 2 of {1, 2, 3, 4} (AND ¬ 7~5, ¬ 7~0).
                    --     AND NO crossing (0~3 ⇒ ¬7~2, 0~4 ⇒ ¬7~3, 0~5 ⇒ ¬7~4, 0~6 ⇒ ¬7~5):
                    --       If 0~3: ¬ 7~2! Then 7 hits 2 of {1, 3, 4}!
                    --         - If 7~4: ¬ 0~5! So 0 hits 2 of {3, 4, 6}!
                    --           - If 0~4: {1, 0, 4, 5} (1~0~4~5) dominates {0,1,2,3,4,5,6} AND 7 (via 4!!)!
                    --           - If 0~6: {1, 0, 6, 5} (1~0~6~5) dominates {0,1,2,4,5,6,7} AND 3 (0~3!!)!
                    --         - If ¬ 7~4: 7 hits {1, 3} (`7~1, 7~3`), so [6, 7, 1, 2, 3, ...]? NO: `[1, 0, 3, 7, 6, 5, 4, 2]`? No `4~2`! `[6, 5, 4, 3, 7, 1, 0, ...]`? No `1~2`! Wait: `7~3` AND `7~1`: `[1, 7, 6, 5, 4, 3, 2, ...]`? `[P7.f 1, P7.f 7, P7.f 6, P7.f 5, P7.f 4, P7.f 3, P7.f 2, ...]` (`P7.f 0` missed)! Wait `{1, 7, 3, 4}`? `1` not in `C1'`? `7~1` IS AN EDGE (`1` ~ `7`, `0` ~ `3`), SO **`[P7.f 1, P7.f 7, P7.f 6, P7.f 5, P7.f 4, P7.f 3, P7.f 0, ...]`**? NO `P7.f 1` HAS `deg = 2` (`N(1) = {0, 2}`)!! SO `¬ 7 ~ 1` IS FORCED (`1 ∈ {c, d}` HAS `deg = 2`, `N(1) = {0, 2}`, AND `6 ∈ {c, d}` HAS `deg = 2`, `N(6) = {5, 7}`)!!
                    --   **WAIT A SECOND!! `P7.f 1 ∈ {c, d}` HAS `deg = 2` (`N(P7.f 1) = {P7.f 0, P7.f 2}`) ⇒ `¬ P7.f 7 ~ P7.f 1` AND `¬ P7.f 0 ~ P7.f 6`!!**
                    --   THAT MEANS `P7.f 0` CAN ONLY HIT `{P7.f 1, P7.f 3, P7.f 4, P7.f 5}` AND `P7.f 7` CAN ONLY HIT `{P7.f 2, P7.f 3, P7.f 4, P7.f 6}` (`|{3,4,5}|=3`, `|{2,3,4}|=3`), SO:
                    --   - `0` MUST HIT `2` OF `{3, 4, 5}`, `7` MUST HIT `2` OF `{2, 3, 4}`!
                    --   - Since `0~4 ⇒ ¬7~3`, `0~5 ⇒ ¬7~4`, `0~3 ⇒ ¬7~2`:
                    --     - If `0~3, 0~4`: `7` can't hit `2` or `3` ⇒ `N(7) = {6, 4}` (`deg(7) = 2 < 3`, **IMPOSSIBLE**!!)!
                    --     - If `0~3, 0~5`: `7` can't hit `2` or `4` ⇒ `N(7) = {6, 3}` (`deg(7) = 2 < 3`, **IMPOSSIBLE**!!)!
                    --     - If `0~4, 0~5`: `7` can't hit `3` or `4` ⇒ `N(7) = {6, 2}` (`deg(7) = 2 < 3`, **IMPOSSIBLE**!!)!
                    --   **WHOAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA!!**
                    --   **WHEN `¬ 0~2` AND `¬ 7~5`, `deg(P7.f 1) = 2` AND `deg(P7.f 6) = 2` MAKES `P7.f 7` HAVE DEGREE `2 < 3`, CONTRADICTION!!**
                    --   **SO EITHER `0 ~ 2` (`8`-PATH FROM `P7.f 1 ∈ {c, d}`!) OR `7 ~ 5` (`8`-PATH FROM `P7.f 6 ∈ {c, d}`!) ALWAYS HOLDS!!**
                    have h6cd : P7.f 6 = c ∨ P7.f 6 = d := by
                      rcases h1cd with h1c | h1d
                      · obtain ⟨td, htd⟩ := hP7surj d hdC
                        fin_cases td
                        · exact absurd (by simpa using htd.symm) h0cd.2.symm
                        · exact absurd ((by simpa using htd : P7.f 1 = d).symm.trans h1c) hcd.symm
                        · exact absurd (by simpa using htd.symm) hcd25'.2.1
                        · exact absurd (by simpa using htd.symm) hcd25'.2.2.1
                        · exact absurd (by simpa using htd.symm) hcd25'.2.2.2.1
                        · exact absurd (by simpa using htd.symm) hcd25'.2.2.2.2
                        · exact Or.inr (by simpa using htd)
                        · exact absurd (by simpa using htd.symm) h7cd.2.symm
                      · obtain ⟨tc, htc⟩ := hP7surj c hcC
                        fin_cases tc
                        · exact absurd (by simpa using htc.symm) h0cd.1.symm
                        · exact absurd ((by simpa using htc : P7.f 1 = c).symm.trans h1d) hcd
                        · exact absurd (by simpa using htc.symm) hcd25'.1.1
                        · exact absurd (by simpa using htc.symm) hcd25'.1.2.1
                        · exact absurd (by simpa using htc.symm) hcd25'.1.2.2.1
                        · exact absurd (by simpa using htc.symm) hcd25'.1.2.2.2
                        · exact Or.inl (by simpa using htc)
                        · exact absurd (by simpa using htc.symm) h7cd.1.symm
                    by_cases h02 : G.Adj (P7.f 0) (P7.f 2)
                    · let perm : Fin 8 → Fin 8 := ![1, 0, 2, 3, 4, 5, 6, 7]
                      have hperm : Function.Injective perm := by decide
                      let Q : PathVec G 7 := ⟨fun t => P7.f (perm t),
                          P7.inj.comp hperm, fun t => by fin_cases t <;> first | exact hp01.symm | exact h02 | exact hp23 | exact hp34 | exact hp45 | exact hp56 | exact hp67⟩
                      exact Or.inl (h_tr_of_hp (P7.f 1) (hP7cov 1) h1cd ⟨Q, fun i => hP7cov _, fun v hv => by
                        obtain ⟨t, ht⟩ := hP7surj v hv
                        obtain ⟨s, hs⟩ := Finite.injective_iff_surjective.mp hperm t
                        exact ⟨s, by dsimp [Q]; rw [hs, ht]⟩, rfl⟩)
                    · by_cases h75 : G.Adj (P7.f 7) (P7.f 5)
                      · let perm : Fin 8 → Fin 8 := ![6, 7, 5, 4, 3, 2, 1, 0]
                        have hperm : Function.Injective perm := by decide
                        let Q : PathVec G 7 := ⟨fun t => P7.f (perm t),
                            P7.inj.comp hperm, fun t => by fin_cases t <;> first | exact hp67 | exact h75 | exact hp45.symm | exact hp34.symm | exact hp23.symm | exact hp12.symm | exact hp01.symm⟩
                        exact Or.inl (h_tr_of_hp (P7.f 6) (hP7cov 6) h6cd ⟨Q, fun i => hP7cov _, fun v hv => by
                          obtain ⟨t, ht⟩ := hP7surj v hv
                          obtain ⟨s, hs⟩ := Finite.injective_iff_surjective.mp hperm t
                          exact ⟨s, by dsimp [Q]; rw [hs, ht]⟩, rfl⟩)
                      · exfalso
                        have h1deg2 : (G.neighborFinset (P7.f 1) ∩ C1').card = 2 := by
                          rcases h1cd with h1c | h1d
                          · rw [← hH'deg ⟨P7.f 1, hP7cov 1⟩, show (⟨P7.f 1, hP7cov 1⟩ : (C1' : Set V)) = ⟨c, hcC⟩ from Subtype.ext h1c]; exact hc_eq2
                          · rw [← hH'deg ⟨P7.f 1, hP7cov 1⟩, show (⟨P7.f 1, hP7cov 1⟩ : (C1' : Set V)) = ⟨d, hdC⟩ from Subtype.ext h1d]; exact hd_eq2
                        have h6deg2 : (G.neighborFinset (P7.f 6) ∩ C1').card = 2 := by
                          rcases h6cd with h6c | h6d
                          · rw [← hH'deg ⟨P7.f 6, hP7cov 6⟩, show (⟨P7.f 6, hP7cov 6⟩ : (C1' : Set V)) = ⟨c, hcC⟩ from Subtype.ext h6c]; exact hc_eq2
                          · rw [← hH'deg ⟨P7.f 6, hP7cov 6⟩, show (⟨P7.f 6, hP7cov 6⟩ : (C1' : Set V)) = ⟨d, hdC⟩ from Subtype.ext h6d]; exact hd_eq2
                        have h1_eq : G.neighborFinset (P7.f 1) ∩ C1' = {P7.f 0, P7.f 2} :=
                          Eq.symm <| Finset.eq_of_subset_of_card_le (fun y hy => by
                            rcases Finset.mem_insert.mp hy with rfl | hy'
                            · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hp01.symm, hP7cov 0⟩
                            · rw [Finset.mem_singleton.mp hy']; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hp12, hP7cov 2⟩)
                            (by rw [Finset.card_pair (fun h => by have := congrArg Fin.val (P7.inj h); simp at this), h1deg2])
                        have h6_eq : G.neighborFinset (P7.f 6) ∩ C1' = {P7.f 5, P7.f 7} :=
                          Eq.symm <| Finset.eq_of_subset_of_card_le (fun y hy => by
                            rcases Finset.mem_insert.mp hy with rfl | hy'
                            · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hp56.symm, hP7cov 5⟩
                            · rw [Finset.mem_singleton.mp hy']; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hp67, hP7cov 7⟩)
                            (by rw [Finset.card_pair (fun h => by have := congrArg Fin.val (P7.inj h); simp at this), h6deg2])
                        have h06_not : ¬ G.Adj (P7.f 0) (P7.f 6) := fun h => by
                          have hmem : P7.f 0 ∈ G.neighborFinset (P7.f 6) ∩ C1' := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm, hP7cov 0⟩
                          rw [h6_eq] at hmem
                          rcases Finset.mem_insert.mp hmem with h05 | h07'
                          · have := congrArg Fin.val (P7.inj h05); simp at this
                          · have := congrArg Fin.val (P7.inj (Finset.mem_singleton.mp h07')); simp at this
                        have h71_not : ¬ G.Adj (P7.f 7) (P7.f 1) := fun h => by
                          have hmem : P7.f 7 ∈ G.neighborFinset (P7.f 1) ∩ C1' := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm, hP7cov 7⟩
                          rw [h1_eq] at hmem
                          rcases Finset.mem_insert.mp hmem with h70 | h72
                          · have := congrArg Fin.val (P7.inj h70); simp at this
                          · have := congrArg Fin.val (P7.inj (Finset.mem_singleton.mp h72)); simp at this
                        have h0_345 : G.neighborFinset (P7.f 0) ∩ C1' ⊆ {P7.f 1, P7.f 3, P7.f 4, P7.f 5} := fun y hy => by
                          have hy' := h0_sub hy; have h0y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
                          rcases Finset.mem_insert.mp hy' with rfl | hy1; simp
                          rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd h0y h02
                          rcases Finset.mem_insert.mp hy2 with rfl | hy3; simp
                          rcases Finset.mem_insert.mp hy3 with rfl | hy4; simp
                          rcases Finset.mem_insert.mp hy4 with rfl | hy5; simp
                          rw [Finset.mem_singleton.mp hy5] at h0y; exact absurd h0y h06_not
                        have h0_3_or_4 : G.Adj (P7.f 0) (P7.f 3) ∨ G.Adj (P7.f 0) (P7.f 4) := by
                          by_contra hno; push Not at hno
                          have hsub : G.neighborFinset (P7.f 0) ∩ C1' ⊆ {P7.f 1, P7.f 5} := fun y hy => by
                            have hy' := h0_345 hy; have h0y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
                            rcases Finset.mem_insert.mp hy' with rfl | hy1; simp
                            rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd h0y hno.1
                            rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd h0y hno.2
                            rw [Finset.mem_singleton.mp hy3]; simp
                          have hc := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
                        have h0_4_or_5 : G.Adj (P7.f 0) (P7.f 4) ∨ G.Adj (P7.f 0) (P7.f 5) := by
                          by_contra hno; push Not at hno
                          have hsub : G.neighborFinset (P7.f 0) ∩ C1' ⊆ {P7.f 1, P7.f 3} := fun y hy => by
                            have hy' := h0_345 hy; have h0y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
                            rcases Finset.mem_insert.mp hy' with rfl | hy1; simp
                            rcases Finset.mem_insert.mp hy1 with rfl | hy2; simp
                            rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd h0y hno.1
                            rw [Finset.mem_singleton.mp hy3] at h0y; exact absurd h0y hno.2
                          have hc := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
                        have h0_3_or_5 : G.Adj (P7.f 0) (P7.f 3) ∨ G.Adj (P7.f 0) (P7.f 5) := by
                          by_contra hno; push Not at hno
                          have hsub : G.neighborFinset (P7.f 0) ∩ C1' ⊆ {P7.f 1, P7.f 4} := fun y hy => by
                            have hy' := h0_345 hy; have h0y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
                            rcases Finset.mem_insert.mp hy' with rfl | hy1; simp
                            rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd h0y hno.1
                            rcases Finset.mem_insert.mp hy2 with rfl | hy3; simp
                            rw [Finset.mem_singleton.mp hy3] at h0y; exact absurd h0y hno.2
                          have hc := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
                        have h7_234 : G.neighborFinset (P7.f 7) ∩ C1' ⊆ {P7.f 2, P7.f 3, P7.f 4, P7.f 6} := fun y hy => by
                          have hy' := h7_sub hy; have h7y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
                          rcases Finset.mem_insert.mp hy' with rfl | hy1; exact absurd h7y h71_not
                          rcases Finset.mem_insert.mp hy1 with rfl | hy2; simp
                          rcases Finset.mem_insert.mp hy2 with rfl | hy3; simp
                          rcases Finset.mem_insert.mp hy3 with rfl | hy4; simp
                          rcases Finset.mem_insert.mp hy4 with rfl | hy5; exact absurd h7y h75
                          rw [Finset.mem_singleton.mp hy5]; simp
                        -- At least two of {0~3, 0~4, 0~5} hold, so at most one of {7~2, 7~3, 7~4} holds!
                        have h7_le2 : (G.neighborFinset (P7.f 7) ∩ C1').card ≤ 2 := by
                          rcases h0_3_or_4 with h03 | h04 <;> rcases h0_4_or_5 with h04' | h05
                          · have h72 : ¬ G.Adj (P7.f 7) (P7.f 2) := fun h => hx2 ⟨h03, h⟩
                            have h73 : ¬ G.Adj (P7.f 7) (P7.f 3) := fun h => hx3 ⟨h04', h⟩
                            have hsub : G.neighborFinset (P7.f 7) ∩ C1' ⊆ {P7.f 4, P7.f 6} := fun y hy => by
                              have hy' := h7_234 hy; have h7y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
                              rcases Finset.mem_insert.mp hy' with rfl | hy1; exact absurd h7y h72
                              rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd h7y h73
                              rcases Finset.mem_insert.mp hy2 with rfl | hy3; simp
                              rw [Finset.mem_singleton.mp hy3]; simp
                            exact (Finset.card_le_card hsub).trans Finset.card_le_two
                          · have h72 : ¬ G.Adj (P7.f 7) (P7.f 2) := fun h => hx2 ⟨h03, h⟩
                            have h74 : ¬ G.Adj (P7.f 7) (P7.f 4) := fun h => hx4 ⟨h05, h⟩
                            have hsub : G.neighborFinset (P7.f 7) ∩ C1' ⊆ {P7.f 3, P7.f 6} := fun y hy => by
                              have hy' := h7_234 hy; have h7y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
                              rcases Finset.mem_insert.mp hy' with rfl | hy1; exact absurd h7y h72
                              rcases Finset.mem_insert.mp hy1 with rfl | hy2; simp
                              rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd h7y h74
                              rw [Finset.mem_singleton.mp hy3]; simp
                            exact (Finset.card_le_card hsub).trans Finset.card_le_two
                          · rcases h0_3_or_5 with h03 | h05
                            · have h72 : ¬ G.Adj (P7.f 7) (P7.f 2) := fun h => hx2 ⟨h03, h⟩
                              have h73 : ¬ G.Adj (P7.f 7) (P7.f 3) := fun h => hx3 ⟨h04, h⟩
                              have hsub : G.neighborFinset (P7.f 7) ∩ C1' ⊆ {P7.f 4, P7.f 6} := fun y hy => by
                                have hy' := h7_234 hy; have h7y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
                                rcases Finset.mem_insert.mp hy' with rfl | hy1; exact absurd h7y h72
                                rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd h7y h73
                                rcases Finset.mem_insert.mp hy2 with rfl | hy3; simp
                                rw [Finset.mem_singleton.mp hy3]; simp
                              exact (Finset.card_le_card hsub).trans Finset.card_le_two
                            · have h73 : ¬ G.Adj (P7.f 7) (P7.f 3) := fun h => hx3 ⟨h04, h⟩
                              have h74 : ¬ G.Adj (P7.f 7) (P7.f 4) := fun h => hx4 ⟨h05, h⟩
                              have hsub : G.neighborFinset (P7.f 7) ∩ C1' ⊆ {P7.f 2, P7.f 6} := fun y hy => by
                                have hy' := h7_234 hy; have h7y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
                                rcases Finset.mem_insert.mp hy' with rfl | hy1; simp
                                rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd h7y h73
                                rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd h7y h74
                                rw [Finset.mem_singleton.mp hy3]; simp
                              exact (Finset.card_le_card hsub).trans Finset.card_le_two
                          · have h73 : ¬ G.Adj (P7.f 7) (P7.f 3) := fun h => hx3 ⟨h04, h⟩
                            have h74 : ¬ G.Adj (P7.f 7) (P7.f 4) := fun h => hx4 ⟨h05, h⟩
                            have hsub : G.neighborFinset (P7.f 7) ∩ C1' ⊆ {P7.f 2, P7.f 6} := fun y hy => by
                              have hy' := h7_234 hy; have h7y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
                              rcases Finset.mem_insert.mp hy' with rfl | hy1; simp
                              rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd h7y h73
                              rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd h7y h74
                              rw [Finset.mem_singleton.mp hy3]; simp
                            exact (Finset.card_le_card hsub).trans Finset.card_le_two
                        omega



private lemma m0_1_n12_twin (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u a b c d : V) (hdz1 : G.degree z = 1)
    (huz : G.Adj u z) (hua : G.Adj u a) (hub : G.Adj u b) (hab : G.Adj a b)
    (hac : G.Adj a c) (hbd : G.Adj b d) (hcd : c ≠ d)
    (C1' : Finset V) (hC1'card : C1'.card = 8) (hC1'conn : IsConnectedSet G C1')
    (hcC : c ∈ C1') (hdC : d ∈ C1')
    (hdisj_z : z ∉ C1') (hdisj_u : u ∉ C1') (hdisj_a : a ∉ C1') (hdisj_b : b ∉ C1')
    (hn12 : Fintype.card V = 12)
    (hcover : Finset.univ.erase u = insert z (insert a (insert b C1')))
    (hmin_C1' : ∀ v ∈ C1', v ≠ c → v ≠ d → 3 ≤ (G.neighborFinset v ∩ C1').card)
    (hc2 : 2 ≤ (G.neighborFinset c ∩ C1').card) (hd2 : 2 ≤ (G.neighborFinset d ∩ C1').card) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
  have hNz_eq : G.neighborFinset z = {u} := by
    rw [← G.card_neighborFinset_eq_degree] at hdz1
    exact Eq.symm (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset z u).mpr huz.symm)) (by rw [Finset.card_singleton]; omega))
  have haz : a ≠ z := fun h => by
    have hbu : b ∈ ({u} : Finset V) := hNz_eq ▸ (G.mem_neighborFinset z b).mpr (h ▸ hab)
    exact hub.ne.symm (Finset.mem_singleton.mp hbu)
  have hbz : b ≠ z := fun h => by
    have hau : a ∈ ({u} : Finset V) := hNz_eq ▸ (G.mem_neighborFinset z a).mpr (h ▸ hab.symm)
    exact hua.ne.symm (Finset.mem_singleton.mp hau)
  have huz_ne : u ≠ z := huz.ne
  have hzu_ne : z ≠ u := huz_ne.symm
  have h_ls6_of_D' : ∀ D' ⊆ C1', D'.card ≤ 4 → (c ∈ D' ∨ d ∈ D') →
      IsConnectedSet G D' → (∀ v ∈ C1', ∃ x ∈ D', x ∈ closedN G v) → (6 : ℝ) ≤ Ls G := by
    intro D' hD'sub hD'card hcd_mem hD'conn hD'dom
    have hD_build : ∀ x₀ : V, x₀ ∈ D' → G.Adj a x₀ ∨ G.Adj b x₀ →
        ∀ D_mid : Finset V, D_mid = {u, a} ∨ D_mid = {u, b} →
        ((D_mid = {u, a} ∧ G.Adj a x₀) ∨ (D_mid = {u, b} ∧ G.Adj b x₀)) → (6 : ℝ) ≤ Ls G := by
      intro x₀ hx₀ _ D_mid _ hspec
      let D := insert u (insert (if D_mid = {u, a} then a else b) D')
      have hDsub : D ⊆ Finset.univ := Finset.subset_univ _
      have hDconn : IsConnectedSet G D := by
        rcases hspec with ⟨hmid, hax⟩ | ⟨hmid, hbx⟩
        · have heq : D = insert u (insert a D') := by simp [D, hmid]
          rw [heq]
          exact isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD'conn hx₀ hax) (Finset.mem_insert_self a _) hua
        · have hne : ¬ (D_mid = {u, a}) := fun h => by
            rw [hmid] at h
            have ha_in : a ∈ ({u, b} : Finset V) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a)
            rcases Finset.mem_insert.mp ha_in with hau | hab'
            · exact hua.ne.symm hau
            · exact hab.ne (Finset.mem_singleton.mp hab')
          have heq : D = insert u (insert b D') := by simp [D, hne]
          rw [heq]
          exact isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD'conn hx₀ hbx) (Finset.mem_insert_self b _) hub
      have hDcard : D.card ≤ 6 := by
        dsimp [D]
        have h1 := Finset.card_insert_le u (insert (if D_mid = {u, a} then a else b) D')
        have h2 := Finset.card_insert_le (if D_mid = {u, a} then a else b) D'
        omega
      have hDdom : ∀ v : V, ∃ y ∈ D, y ∈ closedN G v := fun v => by
        by_cases hvu : v = u
        · exact ⟨u, Finset.mem_insert_self u _, by rw [hvu]; exact Finset.mem_insert_self u _⟩
        · have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩
          rw [hcover] at hv_mem
          rcases Finset.mem_insert.mp hv_mem with rfl | hv1
          · exact ⟨u, Finset.mem_insert_self u _, Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr huz.symm)⟩
          · rcases Finset.mem_insert.mp hv1 with rfl | hv2
            · exact ⟨u, Finset.mem_insert_self u _, Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hua.symm)⟩
            · rcases Finset.mem_insert.mp hv2 with rfl | hvC1'
              · exact ⟨u, Finset.mem_insert_self u _, Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hub.symm)⟩
              · obtain ⟨x, hxD', hxcl⟩ := hD'dom v hvC1'
                exact ⟨x, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxD'), hxcl⟩
      have hL := ls_ge_of_cds G D hDconn hDdom
      have h6 : (6 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 6 ≤ Fintype.card V - D.card)
      exact h6.trans hL
    rcases hcd_mem with hcD' | hdD'
    · exact hD_build c hcD' (Or.inl hac) {u, a} (Or.inl rfl) (Or.inl ⟨rfl, hac⟩)
    · exact hD_build d hdD' (Or.inr hbd) {u, b} (Or.inr rfl) (Or.inr ⟨rfl, hbd⟩)
  have h_tr_of_hp : ∀ x₀ ∈ C1', (x₀ = c ∨ x₀ = d) →
      (∃ P : PathVec G 7, (∀ i, P.f i ∈ C1') ∧ (∀ v ∈ C1', ∃ i, P.f i = v) ∧ P.f 0 = x₀) →
      IsTraceable G := by
    intro x₀ _ hx₀cd ⟨P, hPcov, hPsurj, hP0⟩
    have hfull : (Finset.univ.erase u).card = 11 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hn12]
    have hpre : ∀ y1 y2 : V, y1 ∈ Finset.univ → y2 ∈ Finset.univ →
        y1 ≠ u → y1 ≠ y2 → y1 ∉ C1' → y2 ∉ C1' → G.Adj u y2 → G.Adj y2 y1 → G.Adj y1 x₀ →
        ∀ y3 : V, y3 ∈ Finset.univ → y3 ≠ u → y3 ≠ y1 → y3 ≠ y2 → y3 ∉ C1' → G.Adj u y3 →
        IsTraceable G := by
      intro y1 y2 _ _ hy1u hy12 hy1C hy2C huy2 hy21 hy1x y3 _ hy3u hy31 hy32 hy3C huy3
      let pre : Fin 4 → V := ![y3, u, y2, y1]
      have hpre_inj : Function.Injective pre := fun i j hij => by
        fin_cases i <;> fin_cases j <;> dsimp [pre] at hij <;>
          first | rfl | exact absurd hij hy3u | exact absurd hij hy32 | exact absurd hij hy31 |
            exact absurd hij.symm hy3u | exact absurd hij huy2.ne | exact absurd hij hy1u.symm |
            exact absurd hij.symm hy32 | exact absurd hij.symm huy2.ne | exact absurd hij hy12.symm |
            exact absurd hij.symm hy31 | exact absurd hij hy1u | exact absurd hij hy12
      have hpre_notC : ∀ i : Fin 4, pre i ∉ C1' := fun i => by
        fin_cases i <;> dsimp [pre] <;> first | exact hy3C | exact hdisj_u | exact hy2C | exact hy1C
      let g : Fin 12 → V := fun t => if h : t.1 < 4 then pre ⟨t.1, h⟩ else P.f ⟨t.1 - 4, by omega⟩
      have hginj : Function.Injective g := fun t1 t2 ht => by
        dsimp only [g] at ht
        by_cases h1 : t1.1 < 4 <;> by_cases h2 : t2.1 < 4
        · rw [dif_pos h1, dif_pos h2] at ht
          have := congrArg Fin.val (hpre_inj ht); dsimp at this; exact Fin.ext this
        · rw [dif_pos h1, dif_neg h2] at ht
          exact absurd (ht ▸ hPcov ⟨t2.1 - 4, by omega⟩) (hpre_notC ⟨t1.1, h1⟩)
        · rw [dif_neg h1, dif_pos h2] at ht
          exact absurd (ht.symm ▸ hPcov ⟨t1.1 - 4, by omega⟩) (hpre_notC ⟨t2.1, h2⟩)
        · rw [dif_neg h1, dif_neg h2] at ht
          have := congrArg Fin.val (P.inj ht); dsimp at this; exact Fin.ext (by omega)
      have hgadj : ∀ t : Fin 11, G.Adj (g t.castSucc) (g t.succ) := fun t => by
        dsimp only [g]; simp only [Fin.val_castSucc, Fin.val_succ]
        by_cases ht3 : t.1 < 3
        · rw [dif_pos (by omega), dif_pos (by omega)]
          have ht3_cases : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 := by omega
          rcases ht3_cases with h0 | h1 | h2
          · rw [show (⟨t.1, by omega⟩ : Fin 4) = 0 from Fin.ext h0, show (⟨t.1 + 1, by omega⟩ : Fin 4) = 1 from Fin.ext (by dsimp; omega)]
            exact huy3.symm
          · rw [show (⟨t.1, by omega⟩ : Fin 4) = 1 from Fin.ext h1, show (⟨t.1 + 1, by omega⟩ : Fin 4) = 2 from Fin.ext (by dsimp; omega)]
            exact huy2
          · rw [show (⟨t.1, by omega⟩ : Fin 4) = 2 from Fin.ext h2, show (⟨t.1 + 1, by omega⟩ : Fin 4) = 3 from Fin.ext (by dsimp; omega)]
            exact hy21
        · by_cases ht3eq : t.1 = 3
          · rw [dif_pos (by omega), dif_neg (by omega)]
            rw [show (⟨t.1, by omega⟩ : Fin 4) = 3 from Fin.ext ht3eq,
                show (⟨t.1 + 1 - 4, by omega⟩ : Fin 8) = 0 from Fin.ext (by dsimp; omega), hP0]
            exact hy1x
          · rw [dif_neg (by omega), dif_neg (by omega)]
            have h := P.adj ⟨t.1 - 4, by omega⟩
            have heq : (⟨t.1 + 1 - 4, by omega⟩ : Fin 8) = (⟨t.1 - 4, by omega⟩ : Fin 7).succ := Fin.ext (by dsimp; omega)
            rw [heq]; exact h
      let Pfull : PathVec G 11 := ⟨g, hginj, hgadj⟩
      exact ⟨Pfull.f 0, Pfull.f (Fin.last 11), PathVec.toWalkAux _ Pfull.f Pfull.adj, Pfull.isHamiltonian_of_card_eq (by rw [hn12])⟩
    rcases hx₀cd with rfl | rfl
    · exact hpre a b (Finset.mem_univ _) (Finset.mem_univ _) hua.ne.symm hab.ne hdisj_a hdisj_b hub hab.symm hac
        z (Finset.mem_univ _) huz.ne.symm haz.symm hbz.symm hdisj_z huz
    · exact hpre b a (Finset.mem_univ _) (Finset.mem_univ _) hub.ne.symm hab.ne.symm hdisj_b hdisj_a hua hab hbd
        z (Finset.mem_univ _) huz.ne.symm hbz.symm haz.symm hdisj_z huz
  haveI : Nonempty (C1' : Set V) := Finset.Nonempty.to_subtype (Finset.card_pos.mp (by omega : 0 < C1'.card))
  let H' := G.induce (C1' : Set V)
  have hH'conn : H'.Connected := induce_connected_of_isConnectedSet hC1'conn
  have hH'card : Fintype.card (C1' : Set V) = 8 := by simp only [Finset.coe_sort_coe, Fintype.card_coe, hC1'card]
  have hH'deg : ∀ v : (C1' : Set V), H'.degree v = (G.neighborFinset v.1 ∩ C1').card :=
    induce_degree_eq_card_inter C1'
  have h_kw3_close : ∀ (r₀ : V) (hr₀C : r₀ ∈ C1'), (r₀ = c ∨ r₀ = d) →
      (∀ v : (C1' : Set V), v ≠ ⟨r₀, hr₀C⟩ → ¬ H'.Adj ⟨r₀, hr₀C⟩ v → 3 ≤ H'.degree v) →
      IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
    intro r₀ hr₀C hr₀cd hmin_out
    have hH'r2 : 2 ≤ H'.degree ⟨r₀, hr₀C⟩ := by
      rw [hH'deg]; rcases hr₀cd with rfl | rfl; exact hc2; exact hd2
    obtain ⟨Tfin, hsp, htree, hdeg, hbd⟩ :=
      kw3_leaf_bound_root_tree' H' hH'conn ⟨r₀, hr₀C⟩ (d := 2) (by omega) hH'r2 hmin_out
    have hL4 : 4 ≤ (leafFinset Tfin).card := by
      rcases hbd with h1 | ⟨h2, h3⟩
      · rw [hH'card] at h1; omega
      · rw [hH'card] at h2; omega
    let D' : Finset V := C1' \ (leafFinset Tfin).image Subtype.val
    have hD'sub : D' ⊆ C1' := Finset.sdiff_subset
    have hD'card : D'.card ≤ 4 := by
      have hsub_L : (leafFinset Tfin).image Subtype.val ⊆ C1' := fun x hx => by
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact y.2
      have hc_img : ((leafFinset Tfin).image Subtype.val).card = (leafFinset Tfin).card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      rw [Finset.card_sdiff_of_subset hsub_L, hc_img, hC1'card]; omega
    have hr₀_not_leaf : ⟨r₀, hr₀C⟩ ∉ leafFinset Tfin := fun h => by
      have hdeg1 := (Finset.mem_filter.mp h).2
      have : Tfin.degree ⟨r₀, hr₀C⟩ = 1 := hdeg1
      omega
    have hr₀D' : r₀ ∈ D' := Finset.mem_sdiff.mpr ⟨hr₀C, fun h => by
      obtain ⟨y, hyL, hyval⟩ := Finset.mem_image.mp h
      have hy_eq : y = ⟨r₀, hr₀C⟩ := Subtype.ext hyval
      exact hr₀_not_leaf (hy_eq ▸ hyL)⟩
    have hTverts : Tfin.verts.toFinset = Finset.univ := by ext x; simp [hsp x]
    have hD'conn : IsConnectedSet G D' := by
      have h_int_conn : IsConnectedSet H' (Finset.univ \ leafFinset Tfin) :=
        internal_conn_of_tree Tfin Finset.univ hTverts htree
          ⟨⟨r₀, hr₀C⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr₀_not_leaf⟩⟩
      have h_eq : D' = (Finset.univ \ leafFinset Tfin).image Subtype.val := by
        ext x; simp only [D', Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hxC, hxnot⟩
          exact ⟨⟨x, hxC⟩, fun h => hxnot ⟨⟨x, hxC⟩, h, rfl⟩, rfl⟩
        · rintro ⟨y, hynot, rfl⟩
          exact ⟨y.2, fun ⟨z, hzL, hzval⟩ => hynot ((Subtype.ext hzval : z = y) ▸ hzL)⟩
      rw [h_eq]
      refine ⟨⟨r₀, Finset.mem_image.mpr ⟨⟨r₀, hr₀C⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr₀_not_leaf⟩, rfl⟩⟩,
        fun x hx y hy => ?_⟩
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨w, hw⟩ := h_int_conn.2 x' hx' y' hy'
      have lift_w : ∀ {s t : (C1' : Set V)} (q : H'.Walk s t),
          (∀ z0 ∈ q.support, z0 ∈ Finset.univ \ leafFinset Tfin) →
          ReachIn G ((Finset.univ \ leafFinset Tfin).image Subtype.val) s.1 t.1 := by
        intro s t q
        induction q with
        | nil => intro hs; exact rIn_refl G _ (Finset.mem_image.mpr ⟨_, hs _ (Walk.start_mem_support _), rfl⟩)
        | @cons _ s2 _ hadj rest ih =>
          intro hs
          exact rIn_trans G _ (rIn_step G _ (Finset.mem_image.mpr ⟨_, hs _ (by simp), rfl⟩)
            (Finset.mem_image.mpr ⟨s2, hs s2 (List.mem_cons_of_mem _ (Walk.start_mem_support rest)), rfl⟩) hadj)
            (ih (fun z0 hz0 => hs z0 (List.mem_cons_of_mem _ hz0)))
      exact lift_w w hw
    have hD'dom : ∀ v ∈ C1', ∃ x ∈ D', x ∈ closedN G v := fun v hv => by
      have h_int_dom := internal_dom_of_tree Finset.univ Tfin hTverts htree
        (by rw [Finset.card_univ, hH'card]; omega) ⟨v, hv⟩ (Finset.mem_univ _)
      obtain ⟨y, hy_int, hy_cl⟩ := h_int_dom
      have hyD' : y.1 ∈ D' := Finset.mem_sdiff.mpr ⟨y.2, fun h => by
        obtain ⟨z0, hz0L, hz0val⟩ := Finset.mem_image.mp h
        exact (Finset.mem_sdiff.mp hy_int).2 ((Subtype.ext hz0val : z0 = y) ▸ hz0L)⟩
      refine ⟨y.1, hyD', ?_⟩
      rcases Finset.mem_insert.mp hy_cl with hvy | hvy_adj
      · rw [Subtype.ext_iff.mp hvy]; exact Finset.mem_insert_self v _
      · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset v y.1).mpr ((H'.mem_neighborFinset ⟨v, hv⟩ y).mp hvy_adj))
    exact Or.inr (h_ls6_of_D' D' hD'sub hD'card
      (hr₀cd.imp (fun h => by rw [← h]; exact hr₀D') (fun h => by rw [← h]; exact hr₀D')) hD'conn hD'dom)
  by_cases hcd_adj : G.Adj c d
  · exact h_kw3_close c hcC (Or.inl rfl) (fun v hne hnot => by
      rw [hH'deg]
      by_cases hvc : v.1 = c
      · exact absurd (Subtype.ext hvc) hne
      · by_cases hvd : v.1 = d
        · exfalso; apply hnot; change G.Adj c v.1; rw [hvd]; exact hcd_adj
        · exact hmin_C1' v.1 v.2 hvc hvd)
  · by_cases hc3 : 3 ≤ (G.neighborFinset c ∩ C1').card
    · exact h_kw3_close d hdC (Or.inr rfl) (fun v hne _ => by
        rw [hH'deg]
        by_cases hvc : v.1 = c
        · rw [hvc]; exact hc3
        · by_cases hvd : v.1 = d
          · exact absurd (Subtype.ext hvd) hne
          · exact hmin_C1' v.1 v.2 hvc hvd)
    · by_cases hd3 : 3 ≤ (G.neighborFinset d ∩ C1').card
      · exact h_kw3_close c hcC (Or.inl rfl) (fun v hne _ => by
          rw [hH'deg]
          by_cases hvc : v.1 = c
          · exact absurd (Subtype.ext hvc) hne
          · by_cases hvd : v.1 = d
            · rw [hvd]; exact hd3
            · exact hmin_C1' v.1 v.2 hvc hvd)
      · -- Remaining: deg_{C1'}(c) = 2, deg_{C1'}(d) = 2, ¬ G.Adj c d.
        have hc_eq2 : H'.degree ⟨c, hcC⟩ = 2 := by rw [hH'deg]; dsimp only; omega
        have hd_eq2 : H'.degree ⟨d, hdC⟩ = 2 := by rw [hH'deg]; dsimp only; omega
        have hH'deg2 : ∀ v : (C1' : Set V), 2 ≤ H'.degree v := fun v => by
          rw [hH'deg]
          by_cases hvc : v.1 = c; rw [hvc]; exact hc2
          by_cases hvd : v.1 = d; rw [hvd]; exact hd2
          exact (hmin_C1' v.1 v.2 hvc hvd).trans' (by omega)
        obtain ⟨k, PH, hmaxH⟩ := exists_max_pathVec H'
        have hk_le : k ≤ 7 := by
          have := Fintype.card_le_of_injective PH.f PH.inj; simp only [Fintype.card_fin, hH'card] at this; omega
        have hk4 : 4 ≤ k := by
          by_contra hlt
          have hnf : k + 1 ≠ Fintype.card (C1' : Set V) := by rw [hH'card]; omega
          obtain ⟨hk2', hsum⟩ := max_path_deg_sum_le H' hH'conn PH hmaxH hnf
          have := hH'deg2 (PH.f 0); have := hH'deg2 (PH.f (Fin.last k)); omega
        have h_conn4 : ∀ x0 x1 x2 x3 : V, x0 ∈ C1' → x1 ∈ C1' → x2 ∈ C1' → x3 ∈ C1' →
            (c ∈ ({x0, x1, x2, x3} : Finset V) ∨ d ∈ ({x0, x1, x2, x3} : Finset V)) →
            IsConnectedSet G {x0, x1, x2, x3} →
            (∀ v ∈ C1', v = x0 ∨ v = x1 ∨ v = x2 ∨ v = x3 ∨ G.Adj v x0 ∨ G.Adj v x1 ∨ G.Adj v x2 ∨ G.Adj v x3) →
            IsTraceable G ∨ (6 : ℝ) ≤ Ls G := fun x0 x1 x2 x3 hx0 hx1 hx2 hx3 hcdm hconn hdom => by
          refine Or.inr (h_ls6_of_D' {x0, x1, x2, x3} (fun w hw => ?_) ?_ hcdm hconn (fun v hv => ?_))
          · rcases Finset.mem_insert.mp hw with rfl | hw1; exact hx0
            rcases Finset.mem_insert.mp hw1 with rfl | hw2; exact hx1
            rcases Finset.mem_insert.mp hw2 with rfl | hw3; exact hx2
            rw [Finset.mem_singleton.mp hw3]; exact hx3
          · have := Finset.card_insert_le x0 {x1, x2, x3}; have := Finset.card_insert_le x1 {x2, x3}
            have := Finset.card_insert_le x2 {x3}; rw [Finset.card_singleton] at *; omega
          · rcases hdom v hv with h | h | h | h | h0 | h1 | h2 | h3
            · exact ⟨x0, by simp, h ▸ Finset.mem_insert_self _ _⟩
            · exact ⟨x1, by simp, h ▸ Finset.mem_insert_self _ _⟩
            · exact ⟨x2, by simp, h ▸ Finset.mem_insert_self _ _⟩
            · exact ⟨x3, by simp, h ▸ Finset.mem_insert_self _ _⟩
            · exact ⟨x0, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x0).mpr h0)⟩
            · exact ⟨x1, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr h1)⟩
            · exact ⟨x2, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr h2)⟩
            · exact ⟨x3, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x3).mpr h3)⟩
        have h_conn_path4 : ∀ x0 x1 x2 x3 : V, G.Adj x0 x1 → G.Adj x1 x2 → G.Adj x2 x3 →
            IsConnectedSet G {x0, x1, x2, x3} := fun x0 x1 x2 x3 h01 h12 h23 =>
          isConnectedSet_insert_of_adj G (isConnectedSet_triple_of_adj G h12 h23) (Finset.mem_insert_self x1 _) h01
        have h_conn_star4 : ∀ x0 x1 x2 x3 : V, G.Adj x0 x1 → G.Adj x0 x2 → G.Adj x0 x3 →
            IsConnectedSet G {x0, x1, x2, x3} := fun x0 x1 x2 x3 h01 h02 h03 => by
          have h1 : IsConnectedSet G {x0, x2, x3} :=
            isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G h03) (Finset.mem_insert_self x0 _) h02.symm |> fun h => by
              convert h using 1; ext w; simp [or_comm, or_left_comm]
          have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self x0 _) h01.symm
          convert h2 using 1; ext w; simp [or_comm, or_left_comm]
        by_cases hk4eq : k = 4
        · exact m0_1_n12_twin_k4 G C1' c d hcd hcC hdC hC1'card hC1'conn hmin_C1' hc2 hd2 h_ls6_of_D' h_tr_of_hp hc3 hd3 hcd_adj PH hmaxH hk4eq
        · by_cases hk5eq : k = 5
          · exact m0_1_n12_twin_k5 G C1' c d hcd hcC hdC hC1'card hC1'conn hmin_C1' hc2 hd2 h_ls6_of_D' h_tr_of_hp hc3 hd3 hcd_adj PH hmaxH hk5eq
          · by_cases hk6eq : k = 6
            · exact m0_1_n12_twin_k6 G C1' c d hcd hcC hdC hC1'card hC1'conn hmin_C1' hc2 hd2 h_ls6_of_D' h_tr_of_hp hc3 hd3 hcd_adj PH hmaxH hk6eq
            · have hk7eq : k = 7 := by omega
              exact m0_1_n12_twin_k7 G C1' c d hcd hcC hdC hC1'card hC1'conn hmin_C1' hc2 hd2 h_ls6_of_D' h_tr_of_hp hc3 hd3 hcd_adj PH hmaxH hk7eq

/-! ## Section 6: Exported Cut-Vertex Closure (`delZ_s3_9to13_cut`) -/

/-- **Cut-vertex closure (assembled core of `delZ_s3_9to13_cut`)**:
For a connected `G` with a unique exceptional low-degree vertex `z`
(`G.degree z < 3`, all others `≥ 3`) and `6 ≤ n`, if *either*
* `z` is a cut vertex (`¬ IsConnectedSet G (Finset.univ.erase z)`), or
* some `u ≠ z` is a cut vertex whose `z`-component complement
  `(Finset.univ.erase u) \ delComp G u z` is disconnected and nonempty,
then `IsTraceable G ∨ (6 : ℝ) ≤ Ls G` (in fact the right disjunct holds).

This exports the two fully-assembled cut sub-cases (`delZ_cut_at_z`,
`delZ_cut_multi_comp`). The remaining case for the full `9 ≤ n ≤ 13` closure —
`u ≠ z` with `(Finset.univ.erase u) \ delComp G u z` connected (the "`m0 = 1`"
two-component closure, driven by `c0_dichotomy`, `c1_dichotomy_ge2`,
`kw3_m0_1_n13`, `kw3_m0_1_high_deg_u`, `kw3_m0_1_n11_n12_deg5`,
`kw3_m0_1_n12_k2_reduce`, `m0_1_n12_twin`) — is not yet dispatched here. -/
theorem delZ_s3_9to13_cut [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn6 : 6 ≤ Fintype.card V)
    (hcut : (¬ IsConnectedSet G (Finset.univ.erase z)) ∨
            ∃ u : V, u ≠ z ∧ ¬ IsConnectedSet G ((Finset.univ.erase u) \ delComp G u z) ∧
              ((Finset.univ.erase u) \ delComp G u z).Nonempty) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
  right
  rcases hcut with hcutz | ⟨u, huz, hnc, hne⟩
  · exact delZ_cut_at_z G hConn z hrest hdz hn6 hcutz
  · exact delZ_cut_multi_comp G hConn z hrest u huz hn6 hnc hne

/-- Under `Ls G < 6`, the cut configurations above are impossible, so `G` is traceable. -/
theorem delZ_s3_9to13_cut_traceable_of_ls_lt6 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn6 : 6 ≤ Fintype.card V)
    (hcut : (¬ IsConnectedSet G (Finset.univ.erase z)) ∨
            ∃ u : V, u ≠ z ∧ ¬ IsConnectedSet G ((Finset.univ.erase u) \ delComp G u z) ∧
              ((Finset.univ.erase u) \ delComp G u z).Nonempty)
    (hLs : Ls G < 6) : IsTraceable G := by
  rcases delZ_s3_9to13_cut G hConn z hrest hdz hn6 hcut with hT | h6
  · exact hT
  · linarith

/-- **m0=1, n=12, `deg u = 3` dispatch** (k2-reduction + twin split). Extracts `a, b` from
`N(u) = {z, a, b}`; non-twin → `kw3_m0_1_n12_k2_reduce`; twin (`a ~ b`, both `|N∩C1| = 2`)
extracts `c, d` (`N(a)∩C1 = {b,c}`, `N(b)∩C1 = {a,d}`) and splits:
`c = d` (triangle) → `hTwin_tri`; `c ≠ d` with `C1' := C1\{a,b}` connected → `m0_1_n12_twin`;
`c ≠ d` with `C1'` disconnected → `twin_bridge_ls6`. -/
private lemma m0_1_n12_deg3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz1 : G.degree z = 1) (u : V) (huz : G.Adj u z) (hn12 : Fintype.card V = 12)
    (hdu3 : G.degree u = 3)
    (hTwin_tri : ∀ (a b c : V), G.Adj a b → G.Adj a c → G.Adj b c →
      G.neighborFinset u = {z, a, b} → G.degree z = 1 →
      G.degree a = 3 → G.degree b = 3 → c ≠ u → ¬ IsTraceable G → (6 : ℝ) ≤ Ls G) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
  classical
  have hNu3 : (G.neighborFinset u).card = 3 := by
    rw [G.card_neighborFinset_eq_degree, hdu3]
  have hzNu : z ∈ G.neighborFinset u := (G.mem_neighborFinset u z).mpr huz
  have hNuErase2 : ((G.neighborFinset u).erase z).card = 2 := by
    rw [Finset.card_erase_of_mem hzNu, hNu3]
  obtain ⟨a, b, hab_ne, hNab⟩ := Finset.card_eq_two.mp hNuErase2
  have hua : G.Adj u a := (G.mem_neighborFinset u a).mp
    (Finset.mem_erase.mp (hNab ▸ (by simp : a ∈ ({a, b} : Finset V)))).2
  have hub : G.Adj u b := (G.mem_neighborFinset u b).mp
    (Finset.mem_erase.mp (hNab ▸ (by simp : b ∈ ({a, b} : Finset V)))).2
  have hNu_eq : G.neighborFinset u = {z, a, b} := by
    rw [← Finset.insert_erase hzNu, hNab]
  let C1 := (Finset.univ.erase u).erase z
  have haz : a ≠ z := (Finset.mem_erase.mp (hNab ▸ (by simp : a ∈ ({a, b} : Finset V)))).1
  have hbz : b ≠ z := (Finset.mem_erase.mp (hNab ▸ (by simp : b ∈ ({a, b} : Finset V)))).1
  have haC1 : a ∈ C1 := by
    dsimp [C1]
    exact Finset.mem_erase.mpr ⟨haz, Finset.mem_erase.mpr ⟨hua.ne.symm, Finset.mem_univ a⟩⟩
  have hbC1 : b ∈ C1 := by
    dsimp [C1]
    exact Finset.mem_erase.mpr ⟨hbz, Finset.mem_erase.mpr ⟨hub.ne.symm, Finset.mem_univ b⟩⟩
  by_cases htwin : G.Adj a b ∧ (G.neighborFinset a ∩ C1).card = 2 ∧ (G.neighborFinset b ∩ C1).card = 2
  · have hab : G.Adj a b := htwin.1
    have hNacard2 : (G.neighborFinset a ∩ C1).card = 2 := htwin.2.1
    have hNbcard2 : (G.neighborFinset b ∩ C1).card = 2 := htwin.2.2
    have hbNaC1 : b ∈ G.neighborFinset a ∩ C1 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a b).mpr hab, hbC1⟩
    have hErase1a : ((G.neighborFinset a ∩ C1).erase b).card = 1 := by
      rw [Finset.card_erase_of_mem hbNaC1, hNacard2]
    obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hErase1a
    have hc_mem_erase : c ∈ (G.neighborFinset a ∩ C1).erase b := hc_eq ▸ (by simp : c ∈ ({c} : Finset V))
    have hc_ne_b : c ≠ b := (Finset.mem_erase.mp hc_mem_erase).1
    have hc_mem : c ∈ G.neighborFinset a ∩ C1 := (Finset.mem_erase.mp hc_mem_erase).2
    have hcNa : c ∈ G.neighborFinset a := (Finset.mem_inter.mp hc_mem).1
    have hcC1 : c ∈ C1 := (Finset.mem_inter.mp hc_mem).2
    have hac : G.Adj a c := (G.mem_neighborFinset a c).mp hcNa
    have haNbC1 : a ∈ G.neighborFinset b ∩ C1 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b a).mpr hab.symm, haC1⟩
    have hErase1b : ((G.neighborFinset b ∩ C1).erase a).card = 1 := by
      rw [Finset.card_erase_of_mem haNbC1, hNbcard2]
    obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hErase1b
    have hd_mem_erase : d ∈ (G.neighborFinset b ∩ C1).erase a := hd_eq ▸ (by simp : d ∈ ({d} : Finset V))
    have hd_mem : d ∈ G.neighborFinset b ∩ C1 := (Finset.mem_erase.mp hd_mem_erase).2
    have hdNb : d ∈ G.neighborFinset b := (Finset.mem_inter.mp hd_mem).1
    have hdC1 : d ∈ C1 := (Finset.mem_inter.mp hd_mem).2
    have hbd : G.Adj b d := (G.mem_neighborFinset b d).mp hdNb
    by_cases hcd : c = d
    · by_cases htr : IsTraceable G
      · exact Or.inl htr
      · have hNz : G.neighborFinset z = {u} := by
          rw [← G.card_neighborFinset_eq_degree] at hdz1
          exact Eq.symm (Finset.eq_of_subset_of_card_le
            (Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset z u).mpr huz.symm))
            (by rw [Finset.card_singleton]; omega))
        have hc_ne_u : c ≠ u := by
          dsimp [C1] at hcC1
          have hcU : c ∈ Finset.univ.erase u := (Finset.mem_erase.mp hcC1).2
          exact (Finset.mem_erase.mp hcU).1
        have hda3 : G.degree a = 3 := by
          have hdeg_ge3 : 3 ≤ G.degree a := hrest a haz
          have hsub : G.neighborFinset a ⊆ insert u (G.neighborFinset a ∩ C1) := by
            intro w hw
            by_cases hwu : w = u
            · exact Finset.mem_insert.mpr (Or.inl hwu)
            · have hwz : w ≠ z := by
                intro hwz
                have haz_adj : G.Adj a z := by
                  have hz_Na : z ∈ G.neighborFinset a := by simpa [hwz] using hw
                  exact (G.mem_neighborFinset a z).mp hz_Na
                have ha_u : a = u := Finset.mem_singleton.mp
                  (hNz ▸ (G.mem_neighborFinset z a).mpr haz_adj.symm)
                exact hua.ne ha_u.symm
              have hwC1 : w ∈ C1 := by
                dsimp [C1]
                exact Finset.mem_erase.mpr ⟨hwz, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩
              exact Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mpr ⟨hw, hwC1⟩))
          have hu_notin : u ∉ G.neighborFinset a ∩ C1 := by
            intro h
            have huC1 : u ∈ C1 := (Finset.mem_inter.mp h).2
            dsimp [C1] at huC1
            have huU : u ∈ Finset.univ.erase u := (Finset.mem_erase.mp huC1).2
            exact (Finset.mem_erase.mp huU).1 rfl
          have hdeg_le3 : G.degree a ≤ 3 := by
            have hcard := Finset.card_le_card hsub
            have hcard_ins : (insert u (G.neighborFinset a ∩ C1)).card = 3 := by
              rw [Finset.card_insert_of_notMem hu_notin, hNacard2]
            rw [← G.card_neighborFinset_eq_degree]
            rw [hcard_ins] at hcard
            exact hcard
          omega
        have hdb3 : G.degree b = 3 := by
          have hdeg_ge3 : 3 ≤ G.degree b := hrest b hbz
          have hsub : G.neighborFinset b ⊆ insert u (G.neighborFinset b ∩ C1) := by
            intro w hw
            by_cases hwu : w = u
            · exact Finset.mem_insert.mpr (Or.inl hwu)
            · have hwz : w ≠ z := by
                intro hwz
                have hbz_adj : G.Adj b z := by
                  have hz_Nb : z ∈ G.neighborFinset b := by simpa [hwz] using hw
                  exact (G.mem_neighborFinset b z).mp hz_Nb
                have hb_u : b = u := Finset.mem_singleton.mp
                  (hNz ▸ (G.mem_neighborFinset z b).mpr hbz_adj.symm)
                exact hub.ne hb_u.symm
              have hwC1 : w ∈ C1 := by
                dsimp [C1]
                exact Finset.mem_erase.mpr ⟨hwz, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩
              exact Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mpr ⟨hw, hwC1⟩))
          have hu_notin : u ∉ G.neighborFinset b ∩ C1 := by
            intro h
            have huC1 : u ∈ C1 := (Finset.mem_inter.mp h).2
            dsimp [C1] at huC1
            have huU : u ∈ Finset.univ.erase u := (Finset.mem_erase.mp huC1).2
            exact (Finset.mem_erase.mp huU).1 rfl
          have hdeg_le3 : G.degree b ≤ 3 := by
            have hcard := Finset.card_le_card hsub
            have hcard_ins : (insert u (G.neighborFinset b ∩ C1)).card = 3 := by
              rw [Finset.card_insert_of_notMem hu_notin, hNbcard2]
            rw [← G.card_neighborFinset_eq_degree]
            rw [hcard_ins] at hcard
            exact hcard
          omega
        exact Or.inr (hTwin_tri a b c hab hac (hcd.symm ▸ hbd) hNu_eq hdz1 hda3 hdb3 hc_ne_u htr)
    · let C1' := (C1.erase a).erase b
      have hd_ne_a : d ≠ a := (Finset.mem_erase.mp hd_mem_erase).1
      by_cases hC1'conn : IsConnectedSet G C1'
      · -- C1' connected: derive the m0_1_n12_twin premises and call it.
        have hC1card10 : C1.card = 10 := by
          dsimp [C1]
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huz.ne.symm, Finset.mem_univ z⟩),
            Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hn12]
        have hC1'card : C1'.card = 8 := by
          dsimp [C1']
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab_ne.symm, hbC1⟩),
            Finset.card_erase_of_mem haC1, hC1card10]
        have hcC : c ∈ C1' := by
          dsimp [C1']
          exact Finset.mem_erase.mpr ⟨hc_ne_b, Finset.mem_erase.mpr ⟨hac.ne.symm, hcC1⟩⟩
        have hdC : d ∈ C1' := by
          dsimp [C1']
          exact Finset.mem_erase.mpr ⟨hbd.ne.symm, Finset.mem_erase.mpr ⟨hd_ne_a, hdC1⟩⟩
        have hzC1_not : z ∉ C1 := by
          dsimp [C1]; intro hz; exact (Finset.mem_erase.mp hz).1 rfl
        have huC1_not : u ∉ C1 := by
          dsimp [C1]; intro hu; exact (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1 rfl
        have hdisj_z : z ∉ C1' := fun hz => hzC1_not (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
        have hdisj_u : u ∉ C1' := fun hu => huC1_not (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))
        have hdisj_a : a ∉ C1' := fun ha => (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha)).1 rfl
        have hdisj_b : b ∉ C1' := fun hb => (Finset.mem_erase.mp hb).1 rfl
        have hC1_recover : C1 = insert a (insert b C1') := by
          have hb_in : b ∈ C1.erase a := Finset.mem_erase.mpr ⟨hab_ne.symm, hbC1⟩
          have h1 : insert b C1' = C1.erase a := by
            dsimp [C1']; exact Finset.insert_erase hb_in
          rw [h1]
          exact (Finset.insert_erase haC1).symm
        have hcover : Finset.univ.erase u = insert z (insert a (insert b C1')) := by
          have hzU : z ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huz.ne.symm, Finset.mem_univ z⟩
          have htmp : Finset.univ.erase u = insert z C1 := by
            simpa [C1] using (Finset.insert_erase hzU).symm
          rw [htmp, hC1_recover]
        have hNz_eq : G.neighborFinset z = {u} := by
          rw [← G.card_neighborFinset_eq_degree] at hdz1
          exact Eq.symm (Finset.eq_of_subset_of_card_le
            (Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset z u).mpr huz.symm))
            (by rw [Finset.card_singleton]; omega))
        have hNaC1_eq : G.neighborFinset a ∩ C1 = {b, c} := by
          apply Eq.symm
          refine Finset.eq_of_subset_of_card_le ?subset ?card
          · intro x hx
            rcases Finset.mem_insert.mp hx with hxb | hxc
            · simpa [hxb] using hbNaC1
            · simpa [Finset.mem_singleton.mp hxc] using hc_mem
          · rw [Finset.card_pair hc_ne_b.symm, hNacard2]
        have hNbC1_eq : G.neighborFinset b ∩ C1 = {a, d} := by
          apply Eq.symm
          refine Finset.eq_of_subset_of_card_le ?subset_b ?card_b
          · intro x hx
            rcases Finset.mem_insert.mp hx with hxa | hxd
            · simpa [hxa] using haNbC1
            · simpa [Finset.mem_singleton.mp hxd] using hd_mem
          · rw [Finset.card_pair hd_ne_a.symm, hNbcard2]
        have hNa_sub : G.neighborFinset a ⊆ {u, b, c} := by
          intro w hw
          have haw : G.Adj a w := (G.mem_neighborFinset a w).mp hw
          by_cases hwu : w = u
          · rw [hwu]; simp
          · have hwz : w ≠ z := by
              intro hwz0
              have hz_a : G.Adj z a := hwz0 ▸ haw.symm
              have ha_in : a ∈ ({u} : Finset V) := hNz_eq ▸ (G.mem_neighborFinset z a).mpr hz_a
              exact hua.ne.symm (Finset.mem_singleton.mp ha_in)
            have hwC1 : w ∈ C1 := by
              dsimp [C1]
              exact Finset.mem_erase.mpr ⟨hwz, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩
            have hw_bc : w ∈ ({b, c} : Finset V) := hNaC1_eq ▸ Finset.mem_inter.mpr ⟨hw, hwC1⟩
            rcases Finset.mem_insert.mp hw_bc with hwb | hwc
            · rw [hwb]; simp
            · rw [Finset.mem_singleton.mp hwc]; simp
        have hNb_sub : G.neighborFinset b ⊆ {u, a, d} := by
          intro w hw
          have hbw : G.Adj b w := (G.mem_neighborFinset b w).mp hw
          by_cases hwu : w = u
          · rw [hwu]; simp
          · have hwz : w ≠ z := by
              intro hwz0
              have hz_b : G.Adj z b := hwz0 ▸ hbw.symm
              have hb_in : b ∈ ({u} : Finset V) := hNz_eq ▸ (G.mem_neighborFinset z b).mpr hz_b
              exact hub.ne.symm (Finset.mem_singleton.mp hb_in)
            have hwC1 : w ∈ C1 := by
              dsimp [C1]
              exact Finset.mem_erase.mpr ⟨hwz, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩
            have hw_ad : w ∈ ({a, d} : Finset V) := hNbC1_eq ▸ Finset.mem_inter.mpr ⟨hw, hwC1⟩
            rcases Finset.mem_insert.mp hw_ad with hwa | hwd
            · rw [hwa]; simp
            · rw [Finset.mem_singleton.mp hwd]; simp
        have hmin_C1' : ∀ v ∈ C1', v ≠ c → v ≠ d → 3 ≤ (G.neighborFinset v ∩ C1').card := by
          intro v hvC1' hvc hvd
          have hvC1 : v ∈ C1 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hvC1')
          have hvz : v ≠ z := by dsimp [C1] at hvC1; exact (Finset.mem_erase.mp hvC1).1
          have hvu : v ≠ u := by dsimp [C1] at hvC1; exact (Finset.mem_erase.mp (Finset.mem_erase.mp hvC1).2).1
          have hva : v ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hvC1')).1
          have hvb : v ≠ b := (Finset.mem_erase.mp hvC1').1
          have hNv_sub : G.neighborFinset v ⊆ C1' := by
            intro w hw
            have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
            have hwu : w ≠ u := by
              intro hwu0
              have hvu_adj : G.Adj v u := hwu0 ▸ hvw
              have hvNu : v ∈ ({z, a, b} : Finset V) := hNu_eq ▸ (G.mem_neighborFinset u v).mpr hvu_adj.symm
              rcases Finset.mem_insert.mp hvNu with hvz' | hvab
              · exact hvz hvz'
              · rcases Finset.mem_insert.mp hvab with hva' | hvb'
                · exact hva hva'
                · exact hvb (Finset.mem_singleton.mp hvb')
            have hwz : w ≠ z := by
              intro hwz0
              have hvz_adj : G.Adj v z := hwz0 ▸ hvw
              have hv_in : v ∈ ({u} : Finset V) := hNz_eq ▸ (G.mem_neighborFinset z v).mpr hvz_adj.symm
              exact hvu (Finset.mem_singleton.mp hv_in)
            have hwa : w ≠ a := by
              intro hwa0
              have hva_adj : G.Adj v a := hwa0 ▸ hvw
              have hvNa : v ∈ ({u, b, c} : Finset V) := hNa_sub ((G.mem_neighborFinset a v).mpr hva_adj.symm)
              rcases Finset.mem_insert.mp hvNa with hvu' | hvbc
              · exact hvu hvu'
              · rcases Finset.mem_insert.mp hvbc with hvb' | hvc'
                · exact hvb hvb'
                · exact hvc (Finset.mem_singleton.mp hvc')
            have hwb : w ≠ b := by
              intro hwb0
              have hvb_adj : G.Adj v b := hwb0 ▸ hvw
              have hvNb : v ∈ ({u, a, d} : Finset V) := hNb_sub ((G.mem_neighborFinset b v).mpr hvb_adj.symm)
              rcases Finset.mem_insert.mp hvNb with hvu' | hvad
              · exact hvu hvu'
              · rcases Finset.mem_insert.mp hvad with hva' | hvd'
                · exact hva hva'
                · exact hvd (Finset.mem_singleton.mp hvd')
            dsimp [C1']
            exact Finset.mem_erase.mpr ⟨hwb, Finset.mem_erase.mpr ⟨hwa,
              Finset.mem_erase.mpr ⟨hwz, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩⟩⟩
          have hdeg_card : 3 ≤ (G.neighborFinset v).card := by
            rw [G.card_neighborFinset_eq_degree]
            exact hrest v hvz
          have hNv_eq : G.neighborFinset v ∩ C1' = G.neighborFinset v := Finset.inter_eq_left.mpr hNv_sub
          rwa [hNv_eq]
        have hc2 : 2 ≤ (G.neighborFinset c ∩ C1').card := by
          have hcz : c ≠ z := by dsimp [C1] at hcC1; exact (Finset.mem_erase.mp hcC1).1
          have hcu : c ≠ u := by dsimp [C1] at hcC1; exact (Finset.mem_erase.mp (Finset.mem_erase.mp hcC1).2).1
          have hca : c ≠ a := hac.ne.symm
          have hNc_sub : G.neighborFinset c ⊆ insert a C1' := by
            intro w hw
            have hcw : G.Adj c w := (G.mem_neighborFinset c w).mp hw
            by_cases hwa : w = a
            · rw [hwa]; exact Finset.mem_insert_self a C1'
            · have hwu : w ≠ u := by
                intro hwu0
                have hcu_adj : G.Adj c u := hwu0 ▸ hcw
                have hcNu : c ∈ ({z, a, b} : Finset V) := hNu_eq ▸ (G.mem_neighborFinset u c).mpr hcu_adj.symm
                rcases Finset.mem_insert.mp hcNu with hcz' | hcab
                · exact hcz hcz'
                · rcases Finset.mem_insert.mp hcab with hca' | hcb'
                  · exact hca hca'
                  · exact hc_ne_b (Finset.mem_singleton.mp hcb')
              have hwz : w ≠ z := by
                intro hwz0
                have hcz_adj : G.Adj c z := hwz0 ▸ hcw
                have hc_in : c ∈ ({u} : Finset V) := hNz_eq ▸ (G.mem_neighborFinset z c).mpr hcz_adj.symm
                exact hcu (Finset.mem_singleton.mp hc_in)
              have hwb : w ≠ b := by
                intro hwb0
                have hcb_adj : G.Adj c b := hwb0 ▸ hcw
                have hcNb : c ∈ ({u, a, d} : Finset V) := hNb_sub ((G.mem_neighborFinset b c).mpr hcb_adj.symm)
                rcases Finset.mem_insert.mp hcNb with hcu' | hcad
                · exact hcu hcu'
                · rcases Finset.mem_insert.mp hcad with hca' | hcd'
                  · exact hca hca'
                  · exact hcd (Finset.mem_singleton.mp hcd')
              have hwC1' : w ∈ C1' := by
                dsimp [C1']
                exact Finset.mem_erase.mpr ⟨hwb, Finset.mem_erase.mpr ⟨hwa,
                  Finset.mem_erase.mpr ⟨hwz, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩⟩⟩
              exact Finset.mem_insert_of_mem hwC1'
          have hNc_eq : G.neighborFinset c = insert a (G.neighborFinset c ∩ C1') := by
            ext w; constructor
            · intro hw
              rcases Finset.mem_insert.mp (hNc_sub hw) with hwa | hwC1'
              · rw [hwa]; exact Finset.mem_insert_self a _
              · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hw, hwC1'⟩)
            · intro hw
              rcases Finset.mem_insert.mp hw with hwa | hwinter
              · rw [hwa]; exact (G.mem_neighborFinset c a).mpr hac.symm
              · exact (Finset.mem_inter.mp hwinter).1
          have ha_not_inter : a ∉ G.neighborFinset c ∩ C1' := fun h => hdisj_a (Finset.mem_inter.mp h).2
          have hcardc : (G.neighborFinset c).card = (G.neighborFinset c ∩ C1').card + 1 := by
            have h1 : (G.neighborFinset c).card = (insert a (G.neighborFinset c ∩ C1')).card := congrArg Finset.card hNc_eq
            rw [h1, Finset.card_insert_of_notMem ha_not_inter]
          have hdegc_card : 3 ≤ (G.neighborFinset c).card := by
            rw [G.card_neighborFinset_eq_degree]; exact hrest c hcz
          omega
        have hd2 : 2 ≤ (G.neighborFinset d ∩ C1').card := by
          have hdz_ : d ≠ z := by dsimp [C1] at hdC1; exact (Finset.mem_erase.mp hdC1).1
          have hdu_ : d ≠ u := by dsimp [C1] at hdC1; exact (Finset.mem_erase.mp (Finset.mem_erase.mp hdC1).2).1
          have hdb : d ≠ b := hbd.ne.symm
          have hNd_sub : G.neighborFinset d ⊆ insert b C1' := by
            intro w hw
            have hdw : G.Adj d w := (G.mem_neighborFinset d w).mp hw
            by_cases hwb : w = b
            · rw [hwb]; exact Finset.mem_insert_self b C1'
            · have hwu : w ≠ u := by
                intro hwu0
                have hdu_adj : G.Adj d u := hwu0 ▸ hdw
                have hdNu : d ∈ ({z, a, b} : Finset V) := hNu_eq ▸ (G.mem_neighborFinset u d).mpr hdu_adj.symm
                rcases Finset.mem_insert.mp hdNu with hdz' | hdab
                · exact hdz_ hdz'
                · rcases Finset.mem_insert.mp hdab with hda' | hdb'
                  · exact hd_ne_a hda'
                  · exact hdb (Finset.mem_singleton.mp hdb')
              have hwz : w ≠ z := by
                intro hwz0
                have hdz_adj : G.Adj d z := hwz0 ▸ hdw
                have hd_in : d ∈ ({u} : Finset V) := hNz_eq ▸ (G.mem_neighborFinset z d).mpr hdz_adj.symm
                exact hdu_ (Finset.mem_singleton.mp hd_in)
              have hwa : w ≠ a := by
                intro hwa0
                have hda_adj : G.Adj d a := hwa0 ▸ hdw
                have hdNa : d ∈ ({u, b, c} : Finset V) := hNa_sub ((G.mem_neighborFinset a d).mpr hda_adj.symm)
                rcases Finset.mem_insert.mp hdNa with hdu' | hdbc
                · exact hdu_ hdu'
                · rcases Finset.mem_insert.mp hdbc with hdb' | hdc'
                  · exact hdb hdb'
                  · exact hcd ((Finset.mem_singleton.mp hdc').symm)
              have hwC1' : w ∈ C1' := by
                dsimp [C1']
                exact Finset.mem_erase.mpr ⟨hwb, Finset.mem_erase.mpr ⟨hwa,
                  Finset.mem_erase.mpr ⟨hwz, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩⟩⟩
              exact Finset.mem_insert_of_mem hwC1'
          have hNd_eq : G.neighborFinset d = insert b (G.neighborFinset d ∩ C1') := by
            ext w; constructor
            · intro hw
              rcases Finset.mem_insert.mp (hNd_sub hw) with hwb | hwC1'
              · rw [hwb]; exact Finset.mem_insert_self b _
              · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hw, hwC1'⟩)
            · intro hw
              rcases Finset.mem_insert.mp hw with hwb | hwinter
              · rw [hwb]; exact (G.mem_neighborFinset d b).mpr hbd.symm
              · exact (Finset.mem_inter.mp hwinter).1
          have hb_not_inter : b ∉ G.neighborFinset d ∩ C1' := fun h => hdisj_b (Finset.mem_inter.mp h).2
          have hcardd : (G.neighborFinset d).card = (G.neighborFinset d ∩ C1').card + 1 := by
            have h1 : (G.neighborFinset d).card = (insert b (G.neighborFinset d ∩ C1')).card := congrArg Finset.card hNd_eq
            rw [h1, Finset.card_insert_of_notMem hb_not_inter]
          have hdegd_card : 3 ≤ (G.neighborFinset d).card := by
            rw [G.card_neighborFinset_eq_degree]; exact hrest d hdz_
          omega
        exact m0_1_n12_twin G hConn z u a b c d hdz1 huz hua hub hab hac hbd hcd C1'
          hC1'card hC1'conn hcC hdC hdisj_z hdisj_u hdisj_a hdisj_b hn12 hcover hmin_C1' hc2 hd2
      · exact Or.inr (twin_bridge_ls6 G hConn z hrest hdz1 hn12 u a b c d huz hua hub hab hac hbd hcd
          hc_ne_b hd_ne_a hNu_eq haC1 hbC1 hcC1 hdC1 hNacard2 hNbcard2 C1' (by dsimp [C1', C1]) hC1'conn)
  · exact Or.inr (kw3_m0_1_n12_k2_reduce G hConn z hrest hdz1 u huz hn12 hdu3 a b hab_ne hNu_eq htwin)

/-- **Cell (B) dichotomy glue**: `c0_dichotomy`'s `CompCDS_k C0 3 ∨ (CompCDS_k C0 2 ∧ HamPath C0)`
with `c1_dichotomy_ge2`'s `CompCDS_k C1 3 ∧ (HamPath C1 ∨ CompCDS_k C1 4)` forces either
`6 ≤ Ls G` (`3+3`, `3+4`, `2+4`) or traceability (`HamPath C0 ∧ HamPath C1`). -/
lemma delZ_s3_cellB_glue (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (C0 C1 : Finset V) (hdisj : Disjoint C0 C1)
    (hcover : Finset.univ.erase u = C0 ∪ C1)
    (hC0 : CompCDS_k G C0 u 3 ∨ (CompCDS_k G C0 u 2 ∧ HasHamPathFromNu G C0 u))
    (hC1 : CompCDS_k G C1 u 3 ∧ (HasHamPathFromNu G C1 u ∨ CompCDS_k G C1 u 4)) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
  classical
  rcases hC1 with ⟨hC1_3, hC1_alt⟩
  rcases hC0 with hC0_3 | hC0_2ham
  · exact Or.inr (ls6_of_compCDS_gluing G u C0 C1 hdisj hcover (by omega : 6 ≤ 3 + 3) hC0_3 hC1_3)
  · rcases hC0_2ham with ⟨hC0_2, hP0⟩
    rcases hC1_alt with hP1 | hC1_4
    · left
      have hC0pos : 1 ≤ C0.card := by
        obtain ⟨P, hcov, _, _⟩ := hP0
        exact Finset.card_pos.mpr ⟨P.f 0, hcov 0⟩
      have hC1pos : 1 ≤ C1.card := by
        obtain ⟨P, hcov, _, _⟩ := hP1
        exact Finset.card_pos.mpr ⟨P.f 0, hcov 0⟩
      exact traceable_of_hamPath_gluing G u C0 C1 hC0pos hC1pos hdisj hcover hP0 hP1
    · exact Or.inr (ls6_of_compCDS_gluing G u C0 C1 hdisj hcover (by omega : 6 ≤ 2 + 4) hC0_2 hC1_4)

/-- **Full S3 cut dispatch** (`9 ≤ n ≤ 13`, `¬ IsTwoConnected`), assembling the whole
STATUS_S3_CUT tree. Three plug-in hypotheses remain (to be discharged in later passes):

* `hPosa : ∀ u C1, C1 = (univ.erase u).erase z → G.Adj u z → ¬ HasHamPathFromNu G C1 u →
  6 ≤ Ls G` — cell (A): m0=1, `n ∈ {9,10,11}`, `C1` has no Hamilton path from a neighbour of `u`.
* `hTwin_tri : ∀ u a b c, G.Adj a b → G.Adj a c → G.Adj b c → G.neighborFinset u = {z, a, b} →
  G.degree z = 1 → Fintype.card V = 12 → ¬ IsTraceable G → 6 ≤ Ls G` — m0=1, `n = 12`, `deg u = 3`, the twin branch (n=12 hypothesis added: the only call site is inside the `n = 12` branch)
  triangle `c = d` (traceable case handled inline via `by_cases`; s7plus `R38_S3_TwinTri.lean`);
  the `c ≠ d` sub-cases are discharged inline (`m0_1_n12_twin` connected, `twin_bridge_ls6`
  disconnected), and the non-twin branch by `kw3_m0_1_n12_k2_reduce`.
* `hResidB : ∀ u C0 C1, C0 = delComp G u z → C1 = (univ.erase u)\C0 → IsConnectedSet G C1 →
  3 ≤ C0.card → |N(u)∩C1| ≤ 1 → IsTraceable G ∨ 6 ≤ Ls G` — cell (B) residual (|N(u)∩C1| = 1);
  the `|N(u)∩C1| ≥ 2` case is discharged inline via `c0_dichotomy` / `c1_dichotomy_ge2` /
  `delZ_s3_cellB_glue`.-/
theorem delZ_s3_9to13_cut_full [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn9 : 9 ≤ Fintype.card V) (hn13 : Fintype.card V ≤ 13)
    (hnot2 : ¬ IsTwoConnected G)
    (hPosa : ∀ (u : V) (C1 : Finset V), C1 = (Finset.univ.erase u).erase z →
      G.Adj u z → IsConnectedSet G C1 → G.degree z = 1 → Fintype.card V ≤ 11 →
      ¬ HasHamPathFromNu G C1 u → (6 : ℝ) ≤ Ls G)
    (hTwin_tri : ∀ (u a b c : V), G.Adj a b → G.Adj a c → G.Adj b c →
      G.neighborFinset u = {z, a, b} → G.degree z = 1 →
      G.degree a = 3 → G.degree b = 3 → c ≠ u → Fintype.card V = 12 →
      ¬ IsTraceable G → (6 : ℝ) ≤ Ls G)
    (hResidB : ∀ (u : V) (C0 C1 : Finset V), C0 = delComp G u z →
      C1 = (Finset.univ.erase u) \ C0 → IsConnectedSet G C1 →
      3 ≤ C0.card → (G.neighborFinset u ∩ C1).card ≤ 1 →
      IsTraceable G ∨ (6 : ℝ) ≤ Ls G) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
  classical
  have hnotall : ∃ u : V, ¬ IsConnectedSet G (Finset.univ.erase u) := by
    by_contra h
    push_neg at h
    exact hnot2 ⟨hConn, h⟩
  obtain ⟨u, hdisc⟩ := hnotall
  by_cases huz0 : u = z
  · subst u
    right
    exact delZ_cut_at_z G hConn z hrest hdz (by omega) hdisc
  · let C0 := delComp G u z
    let C1 := (Finset.univ.erase u) \ C0
    have hzu : z ≠ u := fun hzu0 => huz0 hzu0.symm
    have hzC0 : z ∈ C0 := by
      dsimp [C0]
      exact mem_delComp_self G (Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩)
    have hC0conn : IsConnectedSet G C0 := by
      dsimp [C0]
      exact delComp_isConnectedSet G (Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩)
    have huC0 : u ∉ C0 := by
      intro h
      have hu : u ∈ Finset.univ.erase u := delComp_subset G u z (by simpa [C0] using h)
      exact (Finset.mem_erase.mp hu).1 rfl
    have hcover_u : Finset.univ.erase u = C0 ∪ C1 := by
      dsimp [C1]
      exact (Finset.union_sdiff_of_subset (delComp_subset G u z)).symm
    by_cases hC1disc : ¬ IsConnectedSet G C1
    · right
      have hC1ne : C1.Nonempty := by
        by_contra h
        have hC1empty : C1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        have huniv : Finset.univ.erase u = C0 := by
          rw [hcover_u, hC1empty, Finset.union_empty]
        exact hdisc (by simpa [huniv] using hC0conn)
      exact delZ_cut_multi_comp G hConn z hrest u huz0 (by omega) hC1disc hC1ne
    · have hC1conn : IsConnectedSet G C1 := not_not.mp hC1disc
      by_cases hC0card1 : C0.card = 1
      · -- m0 = 1
        have hC0eq : C0 = {z} := by
          ext x
          constructor
          · intro hx
            by_cases hxz : x = z
            · rw [hxz]; exact Finset.mem_singleton_self z
            · exfalso
              have hpair : ({z, x} : Finset V) ⊆ C0 := by
                intro y hy
                rcases Finset.mem_insert.mp hy with hyz | hyx
                · rw [hyz]; exact hzC0
                · rw [Finset.mem_singleton.mp hyx]; exact hx
              have hzx : z ≠ x := fun hzx0 => hxz hzx0.symm
              have hcard : ({z, x} : Finset V).card = 2 := by
                simp [hzx]
              have hle2 : 2 ≤ C0.card := by
                rw [← hcard]
                exact Finset.card_le_card hpair
              omega
          · intro hx
            rw [Finset.mem_singleton.mp hx]; exact hzC0
        have hNsub : G.neighborFinset z ⊆ {u} := by
          intro w hw
          have hsub : G.neighborFinset z ⊆ insert u (delComp G u z) :=
            delComp_neighborFinset_sub (G := G) (u := u) (x := z) z (by simpa [C0] using hzC0)
          have hw_insert : w ∈ insert u C0 := by
            simpa [C0] using hsub hw
          rcases Finset.mem_insert.mp hw_insert with hwu | hwC0
          · rw [hwu]; exact Finset.mem_singleton_self u
          · have hwz : w = z := by rw [hC0eq] at hwC0; exact Finset.mem_singleton.mp hwC0
            have hzz : G.Adj z z := hwz ▸ (G.mem_neighborFinset z w).mp hw
            exact False.elim (hzz.ne rfl)
        have hdegz1 : G.degree z = 1 := by
          have hcard : (G.neighborFinset z).card = 1 := by
            have hpos : 1 ≤ G.degree z := degree_pos_of_connected G hConn z
            have hle : (G.neighborFinset z).card ≤ 1 := by
              simpa using (Finset.card_le_card hNsub)
            have hpos_card : 1 ≤ (G.neighborFinset z).card := by
              rwa [← G.card_neighborFinset_eq_degree] at hpos
            omega
          rwa [← G.card_neighborFinset_eq_degree]
        have huz_adj : G.Adj u z := by
          have hNne : (G.neighborFinset z).Nonempty := Finset.card_pos.mp (by
            rw [G.card_neighborFinset_eq_degree, hdegz1]; omega)
          obtain ⟨w, hw⟩ := hNne
          have hwu : w = u := Finset.mem_singleton.mp (hNsub hw)
          rw [hwu] at hw
          exact ((G.mem_neighborFinset z u).mp hw).symm
        have hC1eq : C1 = (Finset.univ.erase u).erase z := by
          dsimp [C1]
          rw [hC0eq, Finset.sdiff_singleton_eq_erase]
        by_cases hn13eq : Fintype.card V = 13
        · right
          exact kw3_m0_1_n13 G hConn z hrest hdegz1 u huz_adj hn13eq
        · by_cases hn12eq : Fintype.card V = 12
          · by_cases hdu4 : 4 ≤ G.degree u
            · right
              exact kw3_m0_1_high_deg_u G hConn z hrest u huz_adj (Or.inl ⟨by omega, hdu4⟩)
            · have hdu3 : G.degree u = 3 := by
                have hdu_ge3 : 3 ≤ G.degree u := hrest u huz0
                have hdu_le3 : G.degree u ≤ 3 := by omega
                omega
              exact m0_1_n12_deg3 G hConn z hrest hdegz1 u huz_adj hn12eq hdu3
                (fun a b c hab hac hbc hNu hdz1 hda3 hdb3 hc_ne_u htr =>
                  hTwin_tri u a b c hab hac hbc hNu hdz1 hda3 hdb3 hc_ne_u hn12eq htr)
          · -- n ∈ {9,10,11}
            by_cases hHP : HasHamPathFromNu G C1 u
            · left
              have hC1pos : 1 ≤ C1.card := by
                have hlt : 0 < C1.card := Finset.card_pos.mpr hC1conn.1
                omega
              have hdisj0 : Disjoint ({z} : Finset V) C1 := by
                rw [Finset.disjoint_singleton_left]
                intro h
                have hzC1' : z ∉ C1 := by
                  rw [hC1eq]
                  intro hz
                  exact (Finset.mem_erase.mp hz).1 rfl
                exact hzC1' h
              have hcover0 : Finset.univ.erase u = ({z} : Finset V) ∪ C1 := by
                rw [hC1eq]
                ext x
                simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
                constructor
                · intro hxu
                  by_cases hxz : x = z
                  · exact Or.inl hxz
                  · exact Or.inr ⟨hxz, hxu⟩
                · intro h
                  rcases h with hxz | hrest
                  · rw [hxz]
                    exact ⟨hzu, Finset.mem_univ z⟩
                  · exact hrest.2
              have hP0 : HasHamPathFromNu G ({z} : Finset V) u := by
                have hzcard : ({z} : Finset V).card = 1 := by simp
                refine ⟨⟨fun _ => z,
                  fun a b _ => Fin.ext (by
                    have ha : a.val = 0 := Nat.lt_one_iff.mp (by simpa [hzcard] using a.2)
                    have hb : b.val = 0 := Nat.lt_one_iff.mp (by simpa [hzcard] using b.2)
                    omega),
                  fun t => by
                    have ht : t.val < 0 := by simpa [hzcard] using t.2
                    omega⟩, ?_, ?_, ?_⟩
                · intro i; exact Finset.mem_singleton_self z
                · intro v hv; exact ⟨0, (Finset.mem_singleton.mp hv).symm⟩
                · exact huz_adj
              exact traceable_of_hamPath_gluing G u ({z} : Finset V) C1 (by simp) hC1pos hdisj0 hcover0 hP0 hHP
            · right
              have hn11 : Fintype.card V ≤ 11 := by omega
              exact hPosa u C1 hC1eq huz_adj hC1conn hdegz1 hn11 hHP
      · -- 2 ≤ C0.card (cell (B))
        have hC0pos : 1 ≤ C0.card := Finset.card_pos.mpr ⟨z, hzC0⟩
        have hC0ge2' : 2 ≤ C0.card := by omega
        have hC0_ne2 : C0.card ≠ 2 := by
          simpa [C0] using delComp_card_ne_two G z hrest u (by simpa [C0] using hzC0)
        have hC0ge3 : 3 ≤ C0.card := by omega
        have huC1 : u ∉ C1 := by
          dsimp [C1]; intro h; exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
        have hzC1 : z ∉ C1 := by
          dsimp [C1]; intro h; exact (Finset.mem_sdiff.mp h).2 hzC0
        have hC1closed : ∀ v ∈ C1, G.neighborFinset v ⊆ insert u C1 := by
          intro v hv w hw
          have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
          by_cases hwu : w = u
          · rw [hwu]; exact Finset.mem_insert_self u C1
          · have hwU : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩
            have hvC1 : v ∈ (Finset.univ.erase u) \ delComp G u z := by simpa [C1] using hv
            have hvU : v ∈ Finset.univ.erase u := (Finset.mem_sdiff.mp hvC1).1
            by_cases hwC0 : w ∈ delComp G u z
            · have hvC0 : v ∈ delComp G u z := delComp_closed_adj G hwC0 hvU hvw.symm
              exact False.elim ((Finset.mem_sdiff.mp hvC1).2 hvC0)
            · have hwC1 : w ∈ C1 := by
                dsimp [C1]
                exact Finset.mem_sdiff.mpr ⟨hwU, hwC0⟩
              exact Finset.mem_insert_of_mem hwC1
        obtain ⟨hC1card3, hC1min⟩ := comp_deg_ge_three_of_no_z G z hrest u C1 hC1conn.1 huC1 hzC1 hC1closed
        have hdisj_C0C1 : Disjoint C0 C1 := by
          rw [Finset.disjoint_left]
          intro x hxC0 hxC1
          have hxC1' : x ∈ (Finset.univ.erase u) \ C0 := by dsimp [C1] at hxC1; exact hxC1
          exact (Finset.mem_sdiff.mp hxC1').2 hxC0
        have hC0le9 : C0.card ≤ 9 := delComp_card_le_nine u C0 C1 hcover_u hdisj_C0C1 hn13 hC1card3
        have hC1le9 : C1.card ≤ 9 := by
          have hcard : C0.card + C1.card = Fintype.card V - 1 := by
            have h1 := Finset.card_union_of_disjoint hdisj_C0C1
            rw [← hcover_u, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at h1
            omega
          omega
        have hC0u : ∃ x ∈ C0, G.Adj u x := by
          simpa [C0] using delComp_exists_adj_u G hConn (Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩)
        have hclosed0 : ∀ v ∈ C0, G.neighborFinset v ⊆ insert u C0 := by
          intro v hv w hw
          have hsub : G.neighborFinset v ⊆ insert u (delComp G u z) :=
            delComp_neighborFinset_sub (G := G) (u := u) (x := z) v (by simpa [C0] using hv)
          simpa [C0] using hsub hw
        have hc0 := c0_dichotomy G hConn z hrest hdz u huz0 C0 hzC0 huC0 hC0conn hC0u hclosed0 hC0ge3 hC0le9
        by_cases hNuC1_ge2 : 2 ≤ (G.neighborFinset u ∩ C1).card
        · have hc1 := c1_dichotomy_ge2 G C1 u huC1 hC1conn hNuC1_ge2 hC1min hC1card3 hC1le9
          exact delZ_s3_cellB_glue G u C0 C1 hdisj_C0C1 hcover_u hc0 hc1
        · exact hResidB u C0 C1 rfl (by dsimp [C1]) hC1conn hC0ge3
            (by omega : (G.neighborFinset u ∩ C1).card ≤ 1)

end WOWII190

#print axioms WOWII190.c1_dichotomy_le1
