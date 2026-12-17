import WOWII190.Theorem_S3_N9to13_Cut
import WOWII190.R38_S3_CellB
import WOWII190.DelZ_OneTough_Part1

/-!
# `R38_S3_ResidB.lean` — cell (B) residual plug-in `hResidB`

Public re-derivation of the `delComp` facts needed by `hResidB` (they are `private` in
`Theorem_S3_N9to13_Cut.lean`; `delComp` itself is public).  The plug-in theorem
`delZ_s3_residB` matches the cut file's `hResidB` slot:

```
∀ u C0 C1, C0 = delComp G u z → C1 = (univ.erase u) \ C0 → IsConnectedSet G C1 →
  3 ≤ C0.card → (G.neighborFinset u ∩ C1).card ≤ 1 → IsTraceable G ∨ (6 : ℝ) ≤ Ls G
```

0 `sorry`, 0 custom axioms, NO `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma residB_mem_delComp_self (G : SimpleGraph V) {u x : V} (hx : x ∈ Finset.univ.erase u) :
    x ∈ delComp G u x :=
  Finset.mem_filter.mpr ⟨hx, rIn_refl G (Finset.univ.erase u) hx⟩

lemma residB_delComp_subset (G : SimpleGraph V) (u x : V) :
    delComp G u x ⊆ Finset.univ.erase u :=
  Finset.filter_subset _ _

lemma residB_delComp_closed_adj (G : SimpleGraph V) {u x v w : V}
    (hv : v ∈ delComp G u x) (hw : w ∈ Finset.univ.erase u) (hvw : G.Adj v w) :
    w ∈ delComp G u x := by
  have hvU : v ∈ Finset.univ.erase u := (Finset.mem_filter.mp hv).1
  have hxv : ReachIn G (Finset.univ.erase u) x v := (Finset.mem_filter.mp hv).2
  exact Finset.mem_filter.mpr ⟨hw, rIn_trans G _ hxv (rIn_step G _ hvU hw hvw)⟩

lemma residB_walk_support_in_delComp (G : SimpleGraph V) {u x a b : V}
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
      have ha2 : a2 ∈ delComp G u x := residB_delComp_closed_adj G ha ha2U hadj
      exact ih ha2 (fun y hy => hp y (List.mem_cons_of_mem _ hy)) w hwrest

lemma residB_delComp_isConnectedSet (G : SimpleGraph V) {u x : V}
    (hx : x ∈ Finset.univ.erase u) :
    IsConnectedSet G (delComp G u x) := by
  have hxC : x ∈ delComp G u x := residB_mem_delComp_self G hx
  have hreach : ∀ w ∈ delComp G u x, ReachIn G (delComp G u x) x w := by
    intro w hw
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hw).2
    exact ⟨p, residB_walk_support_in_delComp G p hxC hp⟩
  refine ⟨⟨x, hxC⟩, fun a ha b hb => ?_⟩
  exact rIn_trans G _ (rIn_symm G _ (hreach a ha)) (hreach b hb)

lemma residB_delComp_exists_adj_u (G : SimpleGraph V) (hConn : G.Connected)
    {u x : V} (hx : x ∈ Finset.univ.erase u) :
    ∃ y ∈ delComp G u x, G.Adj u y := by
  obtain ⟨p⟩ := hConn x u
  have hstep : ∀ {a b : V} (q : G.Walk a b), b = u → a ∈ delComp G u x →
      ∃ y ∈ delComp G u x, G.Adj u y := by
    intro a b q
    induction q with
    | nil =>
      intro hbu ha
      have haU : u ∈ Finset.univ.erase u := residB_delComp_subset G u x (hbu ▸ ha)
      exact absurd rfl (Finset.mem_erase.mp haU).1
    | @cons a1 a2 _ hadj rest ih =>
      intro ha3u ha1
      by_cases ha2u : a2 = u
      · exact ⟨a1, ha1, ha2u ▸ hadj.symm⟩
      · have ha2U : a2 ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨ha2u, Finset.mem_univ a2⟩
        exact ih ha3u (residB_delComp_closed_adj G ha1 ha2U hadj)
  exact hstep p rfl (residB_mem_delComp_self G hx)

lemma residB_delComp_neighborFinset_sub (G : SimpleGraph V) [DecidableRel G.Adj]
    {u x : V} : ∀ v ∈ delComp G u x, G.neighborFinset v ⊆ insert u (delComp G u x) := by
  intro v hv w hw
  have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
  by_cases hwu : w = u
  · rw [hwu]; exact Finset.mem_insert_self u _
  · have hwU : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩
    exact Finset.mem_insert_of_mem (residB_delComp_closed_adj G hv hwU hvw)

lemma residB_comp_deg_ge_three_of_no_z (G : SimpleGraph V) [DecidableRel G.Adj]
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

lemma residB_delComp_card_ne_two (G : SimpleGraph V) [DecidableRel G.Adj]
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
    residB_delComp_neighborFinset_sub (G := G) (u := u) (x := z) w hwC0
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

lemma residB_delComp_card_le_nine (u : V) (C0 C1 : Finset V)
    (hcover : Finset.univ.erase u = C0 ∪ C1) (hdisj : Disjoint C0 C1)
    (hn13 : Fintype.card V ≤ 13) (hC1card3 : 3 ≤ C1.card) :
    C0.card ≤ 9 := by
  have hcard : C0.card + C1.card = Fintype.card V - 1 := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [← hcover, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at h1
    omega
  omega

/-- If `C` is a nonempty proper "closed" set (`N(v) ⊆ insert u C` for `v ∈ C`, `u ∉ C`)
in a connected graph, then `u` is adjacent to some vertex of `C`. -/
private lemma exists_adj_u_of_closed (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (u : V) (C : Finset V) (huC : u ∉ C) (hCnonempty : C.Nonempty)
    (hCclosed : ∀ v ∈ C, G.neighborFinset v ⊆ insert u C) :
    ∃ y ∈ C, G.Adj u y := by
  obtain ⟨x, hx⟩ := hCnonempty
  have hstep : ∀ {a b : V} (q : G.Walk a b), b = u → a ∈ C → ∃ y ∈ C, G.Adj u y := by
    intro a b q
    induction q with
    | nil => intro hbu ha; exact (huC (hbu ▸ ha)).elim
    | @cons a1 a2 _ hadj rest ih =>
      intro ha3u ha1
      by_cases ha2u : a2 = u
      · exact ⟨a1, ha1, ha2u ▸ hadj.symm⟩
      · have ha2C : a2 ∈ C := by
          have ha2_ins : a2 ∈ insert u C := hCclosed a1 ha1 ((G.mem_neighborFinset a1 a2).mpr hadj)
          rcases Finset.mem_insert.mp ha2_ins with h | h'
          · exact False.elim (ha2u h)
          · exact h'
        exact ih ha3u ha2C
  obtain ⟨p⟩ := hConn x u
  exact hstep p rfl hx

/--
The cell-(B) residual plug-in for the cut's `hResidB` slot:

```
∀ u C0 C1, C0 = delComp G u z → C1 = (univ.erase u) \ C0 → IsConnectedSet G C1 →
  3 ≤ C0.card → (G.neighborFinset u ∩ C1).card ≤ 1 → IsTraceable G ∨ (6 : ℝ) ≤ Ls G
```

Assembled from the public `c0_dichotomy`, `c1_dichotomy_le1`, and `delZ_s3_cellB_glue`.
-/
theorem delZ_s3_residB (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn13 : Fintype.card V ≤ 13)
    (u : V) (C0 C1 : Finset V)
    (hC0 : C0 = delComp G u z) (hC1 : C1 = (Finset.univ.erase u) \ C0)
    (hC1conn : IsConnectedSet G C1) (hC0card3 : 3 ≤ C0.card)
    (hNuC1_le1 : (G.neighborFinset u ∩ C1).card ≤ 1) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
  classical
  have huz0 : u ≠ z := by
    intro h
    have hdel : delComp G u u = ∅ := by
      apply Finset.subset_empty.mp
      intro v hv
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hv).2
      have hu_supp : u ∈ p.support := Walk.start_mem_support p
      have hu_in : u ∈ Finset.univ.erase u := hp u hu_supp
      exact False.elim ((Finset.mem_erase.mp hu_in).1 rfl)
    have hcard0 : C0.card = 0 := by rw [hC0, ← h, hdel]; simp
    omega
  have hzu : z ≠ u := huz0.symm
  have hzU : z ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩
  have hzC0 : z ∈ C0 := by rw [hC0]; exact residB_mem_delComp_self G hzU
  have huC0 : u ∉ C0 := by
    intro h
    have hu : u ∈ Finset.univ.erase u := residB_delComp_subset G u z (by simpa [hC0] using h)
    exact (Finset.mem_erase.mp hu).1 rfl
  have hC0conn : IsConnectedSet G C0 := by rw [hC0]; exact residB_delComp_isConnectedSet G hzU
  have hC0closed : ∀ v ∈ C0, G.neighborFinset v ⊆ insert u C0 := by
    intro v hv
    simpa [hC0] using residB_delComp_neighborFinset_sub (G := G) (u := u) (x := z) v (by simpa [hC0] using hv)
  have hC0u : ∃ x ∈ C0, G.Adj u x := by
    obtain ⟨y, hy, huy⟩ := residB_delComp_exists_adj_u G hConn hzU
    exact ⟨y, by simpa [hC0] using hy, huy⟩
  have hcover_u : Finset.univ.erase u = C0 ∪ C1 := by
    have h := Finset.union_sdiff_of_subset (residB_delComp_subset G u z)
    simpa [hC0, hC1] using h.symm
  have hdisj : Disjoint C0 C1 := by
    rw [Finset.disjoint_left]
    intro x hxC0 hxC1
    have hxC1' : x ∈ (Finset.univ.erase u) \ C0 := by simpa [hC1] using hxC1
    exact (Finset.mem_sdiff.mp hxC1').2 hxC0
  have huC1 : u ∉ C1 := by
    rw [hC1]
    intro h
    exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  have hzC1 : z ∉ C1 := by
    rw [hC1]
    intro h
    exact (Finset.mem_sdiff.mp h).2 hzC0
  have hC1closed : ∀ v ∈ C1, G.neighborFinset v ⊆ insert u C1 := by
    intro v hv w hw
    have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    by_cases hwu : w = u
    · rw [hwu]; exact Finset.mem_insert_self u C1
    · have hwU : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩
      have hvC1' : v ∈ (Finset.univ.erase u) \ C0 := by simpa [hC1] using hv
      have hvU : v ∈ Finset.univ.erase u := (Finset.mem_sdiff.mp hvC1').1
      by_cases hwC0 : w ∈ C0
      · have hwC0' : w ∈ delComp G u z := by simpa [hC0] using hwC0
        have hvC0' : v ∈ delComp G u z := residB_delComp_closed_adj G hwC0' hvU hvw.symm
        have hvC0 : v ∈ C0 := by simpa [hC0] using hvC0'
        exact False.elim ((Finset.mem_sdiff.mp hvC1').2 hvC0)
      · have hwC1 : w ∈ C1 := by
          simpa [hC1] using Finset.mem_sdiff.mpr ⟨hwU, hwC0⟩
        exact Finset.mem_insert_of_mem hwC1
  have hC1ne : C1.Nonempty := hC1conn.1
  have hcomp := residB_comp_deg_ge_three_of_no_z G z hrest u C1 hC1ne huC1 hzC1 hC1closed
  have hC1card3 : 3 ≤ C1.card := hcomp.1
  have hC1min : ∀ v ∈ C1, 3 ≤ (G.neighborFinset v ∩ insert u C1).card := hcomp.2
  have hC0le9 : C0.card ≤ 9 := residB_delComp_card_le_nine u C0 C1 hcover_u hdisj hn13 hC1card3
  have hC1le9 : C1.card ≤ 9 := by
    have hcard : C0.card + C1.card = Fintype.card V - 1 := by
      have h1 := Finset.card_union_of_disjoint hdisj
      rw [← hcover_u, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at h1
      omega
    omega
  have hNuC1_pos : 1 ≤ (G.neighborFinset u ∩ C1).card := by
    obtain ⟨y, hyC, huy⟩ := exists_adj_u_of_closed G hConn u C1 huC1 hC1ne hC1closed
    have hyN : y ∈ G.neighborFinset u ∩ C1 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u y).mpr huy, hyC⟩
    exact Finset.card_pos.mpr ⟨y, hyN⟩
  have hNuC1_eq1 : (G.neighborFinset u ∩ C1).card = 1 := by omega
  have hC0d := c0_dichotomy G hConn z hrest hdz u huz0 C0 hzC0 huC0 hC0conn hC0u hC0closed hC0card3 hC0le9
  have hC1d := c1_dichotomy_le1 G C1 u huC1 hC1conn hNuC1_eq1 hC1min hC1card3 hC1le9
  exact delZ_s3_cellB_glue G u C0 C1 hdisj hcover_u hC0d hC1d

end WOWII190
