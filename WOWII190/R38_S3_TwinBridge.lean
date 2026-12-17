import WOWII190.DelZ_OneTough_Part1
import WOWII190.DeadLeafUnified
import WOWII190.TreeExt

/-!
# `R38_S3_TwinBridge.lean` — S3 cut, m0=1 n=12 twin **bridge** case (task-28)

Standalone module (no cut-file privates). Discharges the twin `c ≠ d` sub-case where
`C1' := C1 \ {a,b}` is **disconnected**: then `C1'` is two disjoint `K4`s, so `c` and `d`
each have exactly 3 neighbours in `C1'`, and a 5-step `addStarSub` double-star subtree has
7 leaves, giving `6 ≤ Ls G`.

0 `sorry`, 0 custom axioms, NO `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Connected-component lemmas for a finset `C` (via `ReachIn`) -/

/-- `x` lies in its own `ReachIn`-component of `C`. -/
lemma comp_self (G : SimpleGraph V) (C : Finset V) {x : V} (hx : x ∈ C) :
    x ∈ C.filter (fun w => ReachIn G C x w) :=
  Finset.mem_filter.mpr ⟨hx, rIn_refl G C hx⟩

/-- A `ReachIn`-component of `C` is closed under adjacency within `C`. -/
lemma comp_closed_adj (G : SimpleGraph V) (C : Finset V) {x v w : V}
    (hv : v ∈ C.filter (fun t => ReachIn G C x t)) (hw : w ∈ C) (hvw : G.Adj v w) :
    w ∈ C.filter (fun t => ReachIn G C x t) := by
  have hvR : ReachIn G C x v := (Finset.mem_filter.mp hv).2
  have hvC : v ∈ C := (Finset.mem_filter.mp hv).1
  exact Finset.mem_filter.mpr ⟨hw, rIn_trans G C hvR (rIn_step G C hvC hw hvw)⟩

/-- Every support vertex of a walk lies in `x`'s component, given the walk starts there
and stays in `C`. -/
lemma walk_support_in_comp (G : SimpleGraph V) (C : Finset V) {x a b : V}
    (p : G.Walk a b) (ha : a ∈ C.filter (fun t => ReachIn G C x t))
    (hp : ∀ w ∈ p.support, w ∈ C) :
    ∀ w ∈ p.support, w ∈ C.filter (fun t => ReachIn G C x t) := by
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
    · have ha2C : a2 ∈ C := hp a2 (List.mem_cons_of_mem _ (Walk.start_mem_support rest))
      have ha2 : a2 ∈ C.filter (fun t => ReachIn G C x t) := comp_closed_adj G C ha ha2C hadj
      exact ih ha2 (fun w' hw' => hp w' (List.mem_cons_of_mem _ hw')) w hwrest

/-- `ReachIn G C x u` refines to reachability inside `x`'s component. -/
lemma rIn_subset_of_reach (G : SimpleGraph V) (C : Finset V) {x u : V}
    (h : ReachIn G C x u) :
    ReachIn G (C.filter (fun t => ReachIn G C x t)) x u := by
  obtain ⟨p, hp⟩ := h
  have hx_start : x ∈ C.filter (fun t => ReachIn G C x t) :=
    comp_self G C (hp x (Walk.start_mem_support p))
  refine ⟨p, walk_support_in_comp G C p hx_start hp⟩

/-- A `ReachIn`-component of `C` is connected. -/
lemma comp_isConnectedSet (G : SimpleGraph V) (C : Finset V) {x : V} (hx : x ∈ C) :
    IsConnectedSet G (C.filter (fun w => ReachIn G C x w)) := by
  refine ⟨⟨x, comp_self G C hx⟩, ?_⟩
  intro u hu v hv
  have huR : ReachIn G C x u := (Finset.mem_filter.mp hu).2
  have hvR : ReachIn G C x v := (Finset.mem_filter.mp hv).2
  have huRc : ReachIn G (C.filter (fun t => ReachIn G C x t)) x u := rIn_subset_of_reach G C huR
  have hvRc : ReachIn G (C.filter (fun t => ReachIn G C x t)) x v := rIn_subset_of_reach G C hvR
  exact rIn_trans G _ (rIn_symm G _ huRc) hvRc

/-- If a component of `x` contains `y`, then `y`'s component equals `x`'s component. -/
lemma comp_eq_of_mem (G : SimpleGraph V) (C : Finset V) {x y : V}
    (hy : y ∈ C.filter (fun t => ReachIn G C x t)) :
    C.filter (fun t => ReachIn G C y t) = C.filter (fun t => ReachIn G C x t) := by
  ext w
  constructor
  · intro hw
    have hwR : ReachIn G C y w := (Finset.mem_filter.mp hw).2
    have hyR : ReachIn G C x y := (Finset.mem_filter.mp hy).2
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, rIn_trans G C hyR hwR⟩
  · intro hw
    have hwR : ReachIn G C x w := (Finset.mem_filter.mp hw).2
    have hyR : ReachIn G C x y := (Finset.mem_filter.mp hy).2
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, rIn_trans G C (rIn_symm G C hyR) hwR⟩

/-- A walk starting in a set closed under adjacency stays in that set. -/
lemma walk_support_in_closed (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {a b : V}
    (p : G.Walk a b) (ha : a ∈ S) (hclosed : ∀ v ∈ S, G.neighborFinset v ⊆ S) :
    ∀ w ∈ p.support, w ∈ S := by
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
    · have ha2 : a2 ∈ S := hclosed a1 ha ((G.mem_neighborFinset a1 a2).mpr hadj)
      exact ih ha2 w hwrest

/-! ## The bridge configuration -/

/-- In the bridge case, every vertex of `C1'` lies in `c`'s component or `d`'s component
(a component missing both `c` and `d` would be isolated from all of `G`, contradicting
connectedness). -/
theorem twin_bridge_no_orphan (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected)
    {z u a b c d : V} (hNu_eq : G.neighborFinset u = {z, a, b})
    (C1' : Finset V) (hC1'eq : C1' = (((Finset.univ.erase u).erase z).erase a).erase b)
    (hcC : c ∈ C1') (hdC : d ∈ C1')
    (hdisj_z : z ∉ C1') (hdisj_u : u ∉ C1') (hdisj_a : a ∉ C1') (hdisj_b : b ∉ C1')
    (hNz_eq : G.neighborFinset z = {u}) (hNa_sub : G.neighborFinset a ⊆ {u, b, c})
    (hNb_sub : G.neighborFinset b ⊆ {u, a, d}) :
    ∀ x ∈ C1', ReachIn G C1' c x ∨ ReachIn G C1' d x := by
  classical
  intro x hxC
  by_contra h
  push_neg at h
  have hx_not_c : ¬ ReachIn G C1' c x := h.1
  have hx_not_d : ¬ ReachIn G C1' d x := h.2
  let Cx : Finset V := C1'.filter (fun t => ReachIn G C1' x t)
  have h_closed : ∀ v ∈ Cx, G.neighborFinset v ⊆ Cx := by
    intro v hv w hw
    have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    have hvC1' : v ∈ C1' := (Finset.mem_filter.mp hv).1
    have hwu : w ≠ u := by
      intro hwu0
      have hvu : G.Adj v u := hwu0.symm ▸ hvw
      have hvNu : v ∈ ({z, a, b} : Finset V) := hNu_eq ▸ ((G.mem_neighborFinset u v).mpr hvu.symm)
      rcases Finset.mem_insert.mp hvNu with hvz | hvab
      · exact hdisj_z (hvz.symm ▸ hvC1')
      · rcases Finset.mem_insert.mp hvab with hva | hvb
        · exact hdisj_a (hva.symm ▸ hvC1')
        · exact hdisj_b ((Finset.mem_singleton.mp hvb).symm ▸ hvC1')
    have hwz : w ≠ z := by
      intro hwz0
      have hvz : G.Adj v z := hwz0.symm ▸ hvw
      have hvNz : v ∈ ({u} : Finset V) := hNz_eq ▸ ((G.mem_neighborFinset z v).mpr hvz.symm)
      exact hdisj_u ((Finset.mem_singleton.mp hvNz).symm ▸ hvC1')
    have hwa : w ≠ a := by
      intro hwa0
      have hva : G.Adj v a := hwa0.symm ▸ hvw
      have hvNa : v ∈ ({u, b, c} : Finset V) := hNa_sub ((G.mem_neighborFinset a v).mpr hva.symm)
      rcases Finset.mem_insert.mp hvNa with hvu | hvbc
      · exact hdisj_u (hvu.symm ▸ hvC1')
      · rcases Finset.mem_insert.mp hvbc with hvb | hvc
        · exact hdisj_b (hvb.symm ▸ hvC1')
        · have hc_Cx : c ∈ Cx := (Finset.mem_singleton.mp hvc).symm ▸ hv
          exact hx_not_c (rIn_symm G C1' (Finset.mem_filter.mp hc_Cx).2)
    have hwb : w ≠ b := by
      intro hwb0
      have hvb : G.Adj v b := hwb0.symm ▸ hvw
      have hvNb : v ∈ ({u, a, d} : Finset V) := hNb_sub ((G.mem_neighborFinset b v).mpr hvb.symm)
      rcases Finset.mem_insert.mp hvNb with hvu | hvad
      · exact hdisj_u (hvu.symm ▸ hvC1')
      · rcases Finset.mem_insert.mp hvad with hva | hvd
        · exact hdisj_a (hva.symm ▸ hvC1')
        · have hd_Cx : d ∈ Cx := (Finset.mem_singleton.mp hvd).symm ▸ hv
          exact hx_not_d (rIn_symm G C1' (Finset.mem_filter.mp hd_Cx).2)
    have hwC1' : w ∈ C1' := by
      rw [hC1'eq]
      exact Finset.mem_erase.mpr ⟨hwb, Finset.mem_erase.mpr ⟨hwa,
        Finset.mem_erase.mpr ⟨hwz, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩⟩⟩
    exact comp_closed_adj G C1' hv hwC1' hvw
  have hx_Cx : x ∈ Cx := comp_self G C1' hxC
  have hc_not_Cx : c ∉ Cx := by
    intro hcCx
    exact hx_not_c (rIn_symm G C1' (Finset.mem_filter.mp hcCx).2)
  obtain ⟨p⟩ := hConn.1 x c
  have hsupp : ∀ w ∈ p.support, w ∈ Cx := walk_support_in_closed G Cx p hx_Cx h_closed
  exact hc_not_Cx (hsupp c p.end_mem_support)

/-- If every vertex is reachable from `c` or `d` and `C1'` is disconnected, then `d` is
not reachable from `c`. -/
theorem twin_bridge_cd_not_reach (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1' : Finset V) {c d : V} (hcC : c ∈ C1')
    (h_no_orphan : ∀ x ∈ C1', ReachIn G C1' c x ∨ ReachIn G C1' d x)
    (hC1'disc : ¬ IsConnectedSet G C1') :
    ¬ ReachIn G C1' c d := by
  intro hcdR
  have hall : ∀ w ∈ C1', ReachIn G C1' c w := by
    intro w hwC
    rcases h_no_orphan w hwC with hcw | hdw
    · exact hcw
    · exact rIn_trans G C1' hcdR hdw
  exact hC1'disc ⟨⟨c, hcC⟩, fun x hx y hy =>
    rIn_trans G C1' (rIn_symm G C1' (hall x hx)) (hall y hy)⟩

/-- A component of `C1'` rooted at `r` (with `r` having ≥ 2 neighbours in `C1'`, the other
non-special vertices having ≥ 3, and `r` not reaching the second special vertex) has ≥ 4
vertices. -/
theorem twin_bridge_comp_ge4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1' : Finset V) {r d' : V} (hrC : r ∈ C1')
    (hmin : ∀ x ∈ C1', x ≠ r → x ≠ d' → 3 ≤ (G.neighborFinset x ∩ C1').card)
    (hr2 : 2 ≤ (G.neighborFinset r ∩ C1').card)
    (hr_not_d' : ¬ ReachIn G C1' r d') :
    4 ≤ (C1'.filter (fun t => ReachIn G C1' r t)).card := by
  classical
  obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset r ∩ C1').card)
  have hw₁Nr : w₁ ∈ G.neighborFinset r ∩ C1' := hw₁
  have hrw₁ : G.Adj r w₁ := (G.mem_neighborFinset r w₁).mp (Finset.mem_inter.mp hw₁Nr).1
  have hw₁C1' : w₁ ∈ C1' := (Finset.mem_inter.mp hw₁Nr).2
  have hw₁_Cr : w₁ ∈ C1'.filter (fun t => ReachIn G C1' r t) :=
    comp_closed_adj G C1' (comp_self G C1' hrC) hw₁C1' hrw₁
  have hw₁_ne_r : w₁ ≠ r := fun h => hrw₁.ne h.symm
  have hw₁_ne_d' : w₁ ≠ d' := by
    intro h
    have hd'C : d' ∈ C1' := h ▸ hw₁C1'
    have hrd' : G.Adj r d' := by simpa [h] using hrw₁
    exact hr_not_d' (rIn_step G C1' hrC hd'C hrd')
  have hdeg3 : 3 ≤ (G.neighborFinset w₁ ∩ C1').card := hmin w₁ hw₁C1' hw₁_ne_r hw₁_ne_d'
  have hNw₁_sub_Cr : G.neighborFinset w₁ ∩ C1' ⊆ C1'.filter (fun t => ReachIn G C1' r t) := by
    intro w hw
    exact comp_closed_adj G C1' hw₁_Cr (Finset.mem_inter.mp hw).2
      ((G.mem_neighborFinset w₁ w).mp (Finset.mem_inter.mp hw).1)
  have hw₁_notN : w₁ ∉ G.neighborFinset w₁ ∩ C1' := by
    intro h
    exact G.loopless.irrefl w₁ ((G.mem_neighborFinset w₁ w₁).mp (Finset.mem_inter.mp h).1)
  have hsub : insert w₁ (G.neighborFinset w₁ ∩ C1') ⊆ C1'.filter (fun t => ReachIn G C1' r t) := by
    intro w hw
    rcases Finset.mem_insert.mp hw with h | h
    · exact h ▸ hw₁_Cr
    · exact hNw₁_sub_Cr h
  have hcard : (insert w₁ (G.neighborFinset w₁ ∩ C1')).card = 1 + (G.neighborFinset w₁ ∩ C1').card := by
    rw [Finset.card_insert_of_notMem hw₁_notN]
    omega
  have h4 : 4 ≤ (insert w₁ (G.neighborFinset w₁ ∩ C1')).card := by omega
  exact (Finset.card_le_card hsub).trans' h4

/-- In a 4-vertex component rooted at `r` (with `r` having ≥ 2 neighbours in `C1'` and the
other non-special vertices having ≥ 3), `r` must have 3 neighbours in `C1'` (a star `K4`). -/
theorem twin_bridge_root_nbr3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1' : Finset V) {r d' : V} (hrC : r ∈ C1')
    (hmin : ∀ x ∈ C1', x ≠ r → x ≠ d' → 3 ≤ (G.neighborFinset x ∩ C1').card)
    (hr2 : 2 ≤ (G.neighborFinset r ∩ C1').card)
    (hr_not_d' : ¬ ReachIn G C1' r d')
    (hcomp_card : (C1'.filter (fun t => ReachIn G C1' r t)).card = 4) :
    3 ≤ (G.neighborFinset r ∩ C1').card := by
  classical
  by_contra h
  have hcard2 : (G.neighborFinset r ∩ C1').card = 2 := by omega
  have hNr_sub : G.neighborFinset r ∩ C1' ⊆ C1'.filter (fun t => ReachIn G C1' r t) := by
    intro w hw
    exact comp_closed_adj G C1' (comp_self G C1' hrC) (Finset.mem_inter.mp hw).2
      ((G.mem_neighborFinset r w).mp (Finset.mem_inter.mp hw).1)
  have hr_notN : r ∉ G.neighborFinset r ∩ C1' := by
    intro hh
    exact G.loopless.irrefl r ((G.mem_neighborFinset r r).mp (Finset.mem_inter.mp hh).1)
  have hsub : insert r (G.neighborFinset r ∩ C1') ⊆ C1'.filter (fun t => ReachIn G C1' r t) := by
    intro w hw
    rcases Finset.mem_insert.mp hw with h | h
    · exact h ▸ (Finset.mem_filter.mpr ⟨hrC, rIn_refl G C1' hrC⟩ :
        r ∈ C1'.filter (fun t => ReachIn G C1' r t))
    · exact hNr_sub h
  have hcard_insert : (insert r (G.neighborFinset r ∩ C1')).card = 3 := by
    rw [Finset.card_insert_of_notMem hr_notN, hcard2]
  have hdiff_nonempty :
      (C1'.filter (fun t => ReachIn G C1' r t) \ insert r (G.neighborFinset r ∩ C1')).Nonempty := by
    have hlt : (insert r (G.neighborFinset r ∩ C1')).card <
        (C1'.filter (fun t => ReachIn G C1' r t)).card := by omega
    have hpos : 0 < (C1'.filter (fun t => ReachIn G C1' r t) \
        insert r (G.neighborFinset r ∩ C1')).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
      omega
    exact Finset.card_pos.mp hpos
  obtain ⟨w₃, hw₃⟩ := hdiff_nonempty
  have hw₃Cr : w₃ ∈ C1'.filter (fun t => ReachIn G C1' r t) := (Finset.mem_sdiff.mp hw₃).1
  have hw₃_not : w₃ ∉ insert r (G.neighborFinset r ∩ C1') := (Finset.mem_sdiff.mp hw₃).2
  have hw₃C1' : w₃ ∈ C1' := (Finset.mem_filter.mp hw₃Cr).1
  have hw₃_ne_r : w₃ ≠ r := fun h => hw₃_not (h.symm ▸ Finset.mem_insert_self r (G.neighborFinset r ∩ C1'))
  have hw₃_notNr : w₃ ∉ G.neighborFinset r ∩ C1' := fun hh =>
    hw₃_not (Finset.mem_insert_of_mem hh)
  have hw₃_ne_d' : w₃ ≠ d' := by
    intro h
    have hd'Cr : d' ∈ C1'.filter (fun t => ReachIn G C1' r t) := h ▸ hw₃Cr
    exact hr_not_d' (Finset.mem_filter.mp hd'Cr).2
  have hdeg3 : 3 ≤ (G.neighborFinset w₃ ∩ C1').card := hmin w₃ hw₃C1' hw₃_ne_r hw₃_ne_d'
  have hr_notNw₃ : r ∉ G.neighborFinset w₃ ∩ C1' := by
    intro hh
    have hw₃Nr : w₃ ∈ G.neighborFinset r := (G.mem_neighborFinset r w₃).mpr
      ((G.mem_neighborFinset w₃ r).mp (Finset.mem_inter.mp hh).1).symm
    exact hw₃_notNr (Finset.mem_inter.mpr ⟨hw₃Nr, hw₃C1'⟩)
  have hNw₃_sub : G.neighborFinset w₃ ∩ C1' ⊆ C1'.filter (fun t => ReachIn G C1' r t) := by
    intro w hw
    exact comp_closed_adj G C1' hw₃Cr (Finset.mem_inter.mp hw).2
      ((G.mem_neighborFinset w₃ w).mp (Finset.mem_inter.mp hw).1)
  have hNw₃_sub_erase : G.neighborFinset w₃ ∩ C1' ⊆
      ((C1'.filter (fun t => ReachIn G C1' r t)).erase r).erase w₃ := by
    intro w hw
    have hwCr : w ∈ C1'.filter (fun t => ReachIn G C1' r t) := hNw₃_sub hw
    have hwC1' : w ∈ C1' := (Finset.mem_inter.mp hw).2
    have hw_ne_r : w ≠ r := fun hwr =>
      hr_notNw₃ (by simpa [hwr] using hw)
    have hw_ne_w₃ : w ≠ w₃ := fun hww =>
      G.loopless.irrefl w₃ (by simpa [hww] using (G.mem_neighborFinset w₃ w).mp (Finset.mem_inter.mp hw).1)
    exact Finset.mem_erase.mpr ⟨hw_ne_w₃, Finset.mem_erase.mpr ⟨hw_ne_r, hwCr⟩⟩
  have hcard_le2 : (G.neighborFinset w₃ ∩ C1').card ≤ 2 := by
    have hr_in_filter : r ∈ C1'.filter (fun t => ReachIn G C1' r t) := comp_self G C1' hrC
    have hw₃_in_erase_r : w₃ ∈ (C1'.filter (fun t => ReachIn G C1' r t)).erase r :=
      Finset.mem_erase.mpr ⟨hw₃_ne_r, hw₃Cr⟩
    have hcard_erase : (((C1'.filter (fun t => ReachIn G C1' r t)).erase r).erase w₃).card = 2 := by
      rw [Finset.card_erase_of_mem hw₃_in_erase_r, Finset.card_erase_of_mem hr_in_filter, hcomp_card]
    exact (Finset.card_le_card hNw₃_sub_erase).trans (by rw [hcard_erase])
  omega

/-- In the twin-bridge configuration, `c` and `d` are in distinct `C1'`-components and each
has 3 neighbours in `C1'` (two disjoint `K4`s). -/
theorem twin_bridge_nbr3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected)
    {z u a b c d : V} (hNu_eq : G.neighborFinset u = {z, a, b})
    (C1' : Finset V) (hC1'eq : C1' = (((Finset.univ.erase u).erase z).erase a).erase b)
    (hcC : c ∈ C1') (hdC : d ∈ C1')
    (hC1'card : C1'.card = 8)
    (hmin_C1' : ∀ v ∈ C1', v ≠ c → v ≠ d → 3 ≤ (G.neighborFinset v ∩ C1').card)
    (hc2 : 2 ≤ (G.neighborFinset c ∩ C1').card) (hd2 : 2 ≤ (G.neighborFinset d ∩ C1').card)
    (hdisj_z : z ∉ C1') (hdisj_u : u ∉ C1') (hdisj_a : a ∉ C1') (hdisj_b : b ∉ C1')
    (hNz_eq : G.neighborFinset z = {u}) (hNa_sub : G.neighborFinset a ⊆ {u, b, c})
    (hNb_sub : G.neighborFinset b ⊆ {u, a, d})
    (hC1'disc : ¬ IsConnectedSet G C1') :
    ¬ ReachIn G C1' c d ∧
    3 ≤ (G.neighborFinset c ∩ C1').card ∧
    3 ≤ (G.neighborFinset d ∩ C1').card ∧
    Disjoint (G.neighborFinset c ∩ C1') (G.neighborFinset d ∩ C1') := by
  classical
  let Cc : Finset V := C1'.filter (fun t => ReachIn G C1' c t)
  let Cd : Finset V := C1'.filter (fun t => ReachIn G C1' d t)
  have h_no_orphan := twin_bridge_no_orphan G hConn hNu_eq C1' hC1'eq hcC hdC
    hdisj_z hdisj_u hdisj_a hdisj_b hNz_eq hNa_sub hNb_sub
  have hcd_not_reach : ¬ ReachIn G C1' c d :=
    twin_bridge_cd_not_reach G C1' hcC h_no_orphan hC1'disc
  have hcd_not_reach_sym : ¬ ReachIn G C1' d c := fun h =>
    hcd_not_reach (rIn_symm G C1' h)
  have hmin_swap : ∀ x ∈ C1', x ≠ d → x ≠ c → 3 ≤ (G.neighborFinset x ∩ C1').card :=
    fun x hx hxd hxc => hmin_C1' x hx hxc hxd
  have hCc_ge4 : 4 ≤ Cc.card := by
    simpa [Cc] using (twin_bridge_comp_ge4 G C1' hcC hmin_C1' hc2 hcd_not_reach)
  have hCd_ge4 : 4 ≤ Cd.card := by
    simpa [Cd] using (twin_bridge_comp_ge4 G C1' hdC hmin_swap hd2 hcd_not_reach_sym)
  have hC1'_eq_union : C1' = Cc ∪ Cd := by
    ext w
    constructor
    · intro hwC
      rcases h_no_orphan w hwC with hcw | hdw
      · exact Finset.mem_union.mpr (Or.inl (by dsimp [Cc]; exact Finset.mem_filter.mpr ⟨hwC, hcw⟩))
      · exact Finset.mem_union.mpr (Or.inr (by dsimp [Cd]; exact Finset.mem_filter.mpr ⟨hwC, hdw⟩))
    · intro hw
      rcases Finset.mem_union.mp hw with hc | hd
      · exact (Finset.mem_filter.mp hc).1
      · exact (Finset.mem_filter.mp hd).1
  have hdisj_CcCd : Disjoint Cc Cd := by
    rw [Finset.disjoint_left]
    intro w hwC hwD
    have hcw : ReachIn G C1' c w := (Finset.mem_filter.mp hwC).2
    have hdw : ReachIn G C1' d w := (Finset.mem_filter.mp hwD).2
    exact hcd_not_reach (rIn_trans G C1' hcw (rIn_symm G C1' hdw))
  have hsum : Cc.card + Cd.card = 8 := by
    have h := Finset.card_union_add_card_inter Cc Cd
    have hint0 : (Cc ∩ Cd).card = 0 := by
      rw [Finset.card_eq_zero]
      exact Finset.disjoint_iff_inter_eq_empty.mp hdisj_CcCd
    rw [hint0] at h
    have hcard_union : (Cc ∪ Cd).card = 8 := by rw [← hC1'_eq_union, hC1'card]
    rw [hcard_union] at h
    omega
  have hCc_card4 : Cc.card = 4 := by omega
  have hCd_card4 : Cd.card = 4 := by omega
  have hCc_card4_filter : (C1'.filter (fun t => ReachIn G C1' c t)).card = 4 := by
    simpa [Cc] using hCc_card4
  have hCd_card4_filter : (C1'.filter (fun t => ReachIn G C1' d t)).card = 4 := by
    simpa [Cd] using hCd_card4
  have hc_nbr3 : 3 ≤ (G.neighborFinset c ∩ C1').card :=
    twin_bridge_root_nbr3 G C1' hcC hmin_C1' hc2 hcd_not_reach hCc_card4_filter
  have hd_nbr3 : 3 ≤ (G.neighborFinset d ∩ C1').card :=
    twin_bridge_root_nbr3 G C1' hdC hmin_swap hd2 hcd_not_reach_sym hCd_card4_filter
  have hdisj : Disjoint (G.neighborFinset c ∩ C1') (G.neighborFinset d ∩ C1') := by
    rw [Finset.disjoint_left]
    intro w hwc hwd
    have hcw : G.Adj c w := (G.mem_neighborFinset c w).mp (Finset.mem_inter.mp hwc).1
    have hwdC : w ∈ C1' := (Finset.mem_inter.mp hwd).2
    have hwdw : G.Adj d w := (G.mem_neighborFinset d w).mp (Finset.mem_inter.mp hwd).1
    have hc_reach_w : ReachIn G C1' c w := rIn_step G C1' hcC hwdC hcw
    have hw_reach_d : ReachIn G C1' w d := rIn_step G C1' hwdC hdC hwdw.symm
    exact hcd_not_reach (rIn_trans G C1' hc_reach_w hw_reach_d)
  exact ⟨hcd_not_reach, hc_nbr3, hd_nbr3, hdisj⟩

/-- A 6-leaf subtree in the bridge configuration: the double-star with centres `c`,`d`
joined by `a-b` (edges `a-b`, `a-c`, `b-d`, `c`-`N(c)∩C1'`, `d`-`N(d)∩C1'`) has the
6 leaves `N(c)∩C1' ∪ N(d)∩C1'`, hence `6 ≤ Ls G`. -/
theorem twin_bridge_double_star (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected)
    {a b c d : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbd : G.Adj b d)
    (hcd : c ≠ d) (hd_ne_a : d ≠ a) (hcd_not_adj : ¬ G.Adj c d)
    (C1' : Finset V) (hdisj_a : a ∉ C1') (hdisj_b : b ∉ C1')
    (hSx_ge3 : 3 ≤ (G.neighborFinset c ∩ C1').card)
    (hSy_ge3 : 3 ≤ (G.neighborFinset d ∩ C1').card)
    (hdisj : Disjoint (G.neighborFinset c ∩ C1') (G.neighborFinset d ∩ C1')) :
    (6 : ℝ) ≤ Ls G := by
  classical
  let Sx : Finset V := G.neighborFinset c ∩ C1'
  let Sy : Finset V := G.neighborFinset d ∩ C1'
  let Tbase : Subgraph G :=
    { verts := {a}, Adj := fun _ _ => False, adj_sub := False.elim, edge_vert := False.elim,
      symm := ⟨fun _ _ => False.elim⟩ }
  have hTbase : IsTree Tbase.coe := by
    haveI : Nonempty Tbase.verts := ⟨⟨a, rfl⟩⟩
    refine ⟨SimpleGraph.Connected.mk fun u v => ?_, fun _ p hp => ?_⟩
    · have hu : u = ⟨a, rfl⟩ := Subtype.ext u.2; have hv : v = ⟨a, rfl⟩ := Subtype.ext v.2; rw [hu, hv]
    · cases p with | nil => exact hp.ne_nil rfl | cons hadj _ => exact False.elim hadj
  let S1 : Finset V := {b, c}
  have hS1_adj : ∀ w ∈ S1, G.Adj a w := by
    intro w hw
    rcases Finset.mem_insert.mp hw with hwb | hwc
    · rw [hwb]; exact hab
    · rw [Finset.mem_singleton.mp hwc]; exact hac
  have hS1_disj : ∀ w ∈ S1, w ∉ Tbase.verts := by
    intro w hw hm
    rcases Finset.mem_insert.mp hw with hwb | hwc
    · have : b = a := by simpa [Tbase] using (hwb ▸ hm)
      exact hab.ne this.symm
    · have : c = a := by simpa [Tbase] using ((Finset.mem_singleton.mp hwc) ▸ hm)
      exact hac.ne this.symm
  let T1 := addStarSub Tbase a rfl S1 hS1_adj
  have hT1 : IsTree T1.coe := isTree_addStarSub G Tbase hTbase a rfl S1 hS1_disj hS1_adj
  have hc_in_T1 : c ∈ T1.verts := Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
  have hSx_adj : ∀ w ∈ Sx, G.Adj c w := fun w hw =>
    (G.mem_neighborFinset c w).mp (Finset.mem_inter.mp hw).1
  have hSx_disj : ∀ w ∈ Sx, w ∉ T1.verts := by
    intro w hw hm
    have hwC1' : w ∈ C1' := (Finset.mem_inter.mp hw).2
    dsimp [T1, addStarSub] at hm
    rcases hm with hwa | hwS1
    · have : w = a := by simpa [Tbase] using hwa
      exact hdisj_a (this ▸ hwC1')
    · rcases Finset.mem_insert.mp hwS1 with hwb | hwc
      · have : w = b := hwb
        exact hdisj_b (this ▸ hwC1')
      · have : w = c := Finset.mem_singleton.mp hwc
        exact G.loopless.irrefl c (this ▸ (G.mem_neighborFinset c w).mp (Finset.mem_inter.mp hw).1)
  let T2 := addStarSub T1 c hc_in_T1 Sx hSx_adj
  have hT2 : IsTree T2.coe := isTree_addStarSub G T1 hT1 c hc_in_T1 Sx hSx_disj hSx_adj
  have hb_in_T2 : b ∈ T2.verts := Or.inl (Or.inr (Finset.mem_insert_self b ({c} : Finset V)))
  have hd_in_T2_not : d ∉ T2.verts := by
    dsimp [T2, addStarSub]
    intro h
    rcases h with hT1d | hSxd
    · dsimp [T1, addStarSub] at hT1d
      rcases hT1d with hda | hdS1
      · have : d = a := by simpa [Tbase] using hda
        exact hd_ne_a this
      · rcases Finset.mem_insert.mp hdS1 with hdb | hdc
        · have : d = b := hdb
          exact hbd.ne this.symm
        · exact hcd (Finset.mem_singleton.mp hdc).symm
    · exact hcd_not_adj ((G.mem_neighborFinset c d).mp (Finset.mem_inter.mp hSxd).1)
  have hSd_adj : ∀ w ∈ ({d} : Finset V), G.Adj b w := fun w hw => by
    rw [Finset.mem_singleton.mp hw]; exact hbd
  have hSd_disj : ∀ w ∈ ({d} : Finset V), w ∉ T2.verts := fun w hw hm =>
    hd_in_T2_not (by simpa [Finset.mem_singleton.mp hw] using hm)
  let T3 := addStarSub T2 b hb_in_T2 ({d} : Finset V) hSd_adj
  have hT3 : IsTree T3.coe := isTree_addStarSub G T2 hT2 b hb_in_T2 ({d} : Finset V) hSd_disj hSd_adj
  have hd_in_T3 : d ∈ T3.verts := Or.inr (Finset.mem_singleton_self d)
  have hSy_adj : ∀ w ∈ Sy, G.Adj d w := fun w hw =>
    (G.mem_neighborFinset d w).mp (Finset.mem_inter.mp hw).1
  have hSy_disj : ∀ w ∈ Sy, w ∉ T3.verts := by
    intro w hw hm
    have hwC1' : w ∈ C1' := (Finset.mem_inter.mp hw).2
    dsimp [T3, addStarSub] at hm
    rcases hm with hT2w | hwd
    · dsimp [T2, addStarSub] at hT2w
      rcases hT2w with hT1w | hSxw
      · dsimp [T1, addStarSub] at hT1w
        rcases hT1w with hwa | hwS1
        · have : w = a := by simpa [Tbase] using hwa
          exact hdisj_a (this ▸ hwC1')
        · rcases Finset.mem_insert.mp hwS1 with hwb | hwc
          · have : w = b := hwb
            exact hdisj_b (this ▸ hwC1')
          · have hwc' : w = c := Finset.mem_singleton.mp hwc
            have hdw : G.Adj d w := (G.mem_neighborFinset d w).mp (Finset.mem_inter.mp hw).1
            exact hcd_not_adj (hwc' ▸ hdw).symm
      · exact (Finset.disjoint_left.mp hdisj) hSxw hw
    · exact G.loopless.irrefl d (Finset.mem_singleton.mp hwd ▸ (G.mem_neighborFinset d w).mp (Finset.mem_inter.mp hw).1)
  let T4 := addStarSub T3 d hd_in_T3 Sy hSy_adj
  have hT4 : IsTree T4.coe := isTree_addStarSub G T3 hT3 d hd_in_T3 Sy hSy_disj hSy_adj
  have hSx_sub_leaf : Sx ⊆ leafFinset T4 := by
    intro x hx
    have hx_in_T2 : x ∈ T2.verts := Or.inr hx
    have hx_deg2 : T2.degree x = 1 := addStarSub_degree_new G T1 c hc_in_T1 Sx hSx_disj hSx_adj hx
    have hx_ne_b : x ≠ b := by
      intro hxb
      have hxC1' : x ∈ C1' := (Finset.mem_inter.mp hx).2
      exact hdisj_b (hxb.symm ▸ hxC1')
    have hx_in_T3 : x ∈ T3.verts := Or.inl hx_in_T2
    have hx_deg3 : T3.degree x = 1 := by
      rw [addStarSub_degree_other G T2 b hb_in_T2 ({d} : Finset V) hSd_disj hSd_adj hx_in_T2 hx_ne_b]
      exact hx_deg2
    have hx_ne_d : x ≠ d := by
      intro hxd
      exact hcd_not_adj ((G.mem_neighborFinset c d).mp (hxd.symm ▸ (Finset.mem_inter.mp hx).1))
    have hx_in_T4 : x ∈ T4.verts := Or.inl hx_in_T3
    have hx_deg4 : T4.degree x = 1 := by
      rw [addStarSub_degree_other G T3 d hd_in_T3 Sy hSy_disj hSy_adj hx_in_T3 hx_ne_d]
      exact hx_deg3
    exact Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hx_in_T4, hx_deg4⟩
  have hSy_sub_leaf : Sy ⊆ leafFinset T4 := by
    intro y hy
    have hy_in_T4 : y ∈ T4.verts := Or.inr hy
    have hy_deg4 : T4.degree y = 1 := addStarSub_degree_new G T3 d hd_in_T3 Sy hSy_disj hSy_adj hy
    exact Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hy_in_T4, hy_deg4⟩
  have hleaf_ge6 : 6 ≤ (leafFinset T4).card := by
    have hSx_ge3' : 3 ≤ Sx.card := by simpa [Sx] using hSx_ge3
    have hSy_ge3' : 3 ≤ Sy.card := by simpa [Sy] using hSy_ge3
    have hcard_union : (Sx ∪ Sy).card = Sx.card + Sy.card := by
      simpa [Sx, Sy] using Finset.card_union_of_disjoint hdisj
    have hsub : Sx ∪ Sy ⊆ leafFinset T4 := by
      intro w hw
      rcases Finset.mem_union.mp hw with hx | hy
      · exact hSx_sub_leaf hx
      · exact hSy_sub_leaf hy
    have h6union : 6 ≤ (Sx ∪ Sy).card := by omega
    exact (Finset.card_le_card hsub).trans' h6union
  have hleaf6r : (6 : ℝ) ≤ ((leafFinset T4).card : ℝ) := by exact_mod_cast hleaf_ge6
  exact hleaf6r.trans (ls_ge_leaves_of_subtree G hConn T4 hT4)

/-- **Twin bridge closure**: `c ≠ d` and disconnected `C1'` force `6 ≤ Ls G`. -/
theorem twin_bridge_ls6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz1 : G.degree z = 1) (hn12 : Fintype.card V = 12)
    (u a b c d : V) (huz : G.Adj u z) (hua : G.Adj u a) (hub : G.Adj u b)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbd : G.Adj b d) (hcd : c ≠ d)
    (hc_ne_b : c ≠ b) (hd_ne_a : d ≠ a)
    (hNu_eq : G.neighborFinset u = {z, a, b})
    (haC1 : a ∈ (Finset.univ.erase u).erase z) (hbC1 : b ∈ (Finset.univ.erase u).erase z)
    (hcC1 : c ∈ (Finset.univ.erase u).erase z) (hdC1 : d ∈ (Finset.univ.erase u).erase z)
    (hNacard2 : (G.neighborFinset a ∩ ((Finset.univ.erase u).erase z)).card = 2)
    (hNbcard2 : (G.neighborFinset b ∩ ((Finset.univ.erase u).erase z)).card = 2)
    (C1' : Finset V) (hC1'eq : C1' = (((Finset.univ.erase u).erase z).erase a).erase b)
    (hC1'disc : ¬ IsConnectedSet G C1') :
    (6 : ℝ) ≤ Ls G := by
  classical
  let C1 := (Finset.univ.erase u).erase z
  have hC1'eqC1 : C1' = (C1.erase a).erase b := by simpa [C1] using hC1'eq
  have hNacard2' : (G.neighborFinset a ∩ C1).card = 2 := by simpa [C1] using hNacard2
  have hNbcard2' : (G.neighborFinset b ∩ C1).card = 2 := by simpa [C1] using hNbcard2
  have hcC : c ∈ C1' := by
    rw [hC1'eqC1]
    exact Finset.mem_erase.mpr ⟨hc_ne_b, Finset.mem_erase.mpr ⟨hac.ne.symm, hcC1⟩⟩
  have hdC : d ∈ C1' := by
    rw [hC1'eqC1]
    exact Finset.mem_erase.mpr ⟨hbd.ne.symm, Finset.mem_erase.mpr ⟨hd_ne_a, hdC1⟩⟩
  have hC1card10 : C1.card = 10 := by
    dsimp [C1]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huz.ne.symm, Finset.mem_univ z⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hn12]
  have hC1'card : C1'.card = 8 := by
    rw [hC1'eqC1]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.ne.symm, hbC1⟩),
      Finset.card_erase_of_mem haC1, hC1card10]
  have hzC1_not : z ∉ C1 := by
    dsimp [C1]; intro hz; exact (Finset.mem_erase.mp hz).1 rfl
  have huC1_not : u ∉ C1 := by
    dsimp [C1]; intro hu; exact (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1 rfl
  have hdisj_z : z ∉ C1' := fun hz => hzC1_not (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hC1'eqC1 ▸ hz)))
  have hdisj_u : u ∉ C1' := fun hu => huC1_not (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hC1'eqC1 ▸ hu)))
  have hdisj_a : a ∉ C1' := fun ha => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hC1'eqC1 ▸ ha))).1 rfl
  have hdisj_b : b ∉ C1' := fun hb => (Finset.mem_erase.mp (hC1'eqC1 ▸ hb)).1 rfl
  have hNz_eq : G.neighborFinset z = {u} := by
    rw [← G.card_neighborFinset_eq_degree] at hdz1
    exact Eq.symm (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset z u).mpr huz.symm))
      (by rw [Finset.card_singleton]; omega))
  have hbNaC1 : b ∈ G.neighborFinset a ∩ C1 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a b).mpr hab, hbC1⟩
  have hc_mem : c ∈ G.neighborFinset a ∩ C1 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a c).mpr hac, hcC1⟩
  have hNaC1_eq : G.neighborFinset a ∩ C1 = {b, c} := by
    apply Eq.symm
    refine Finset.eq_of_subset_of_card_le ?subset ?card
    · intro x hx
      rcases Finset.mem_insert.mp hx with hxb | hxc
      · simpa [hxb] using hbNaC1
      · simpa [Finset.mem_singleton.mp hxc] using hc_mem
    · rw [Finset.card_pair hc_ne_b.symm, hNacard2']
  have haNbC1 : a ∈ G.neighborFinset b ∩ C1 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b a).mpr hab.symm, haC1⟩
  have hd_mem : d ∈ G.neighborFinset b ∩ C1 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b d).mpr hbd, hdC1⟩
  have hNbC1_eq : G.neighborFinset b ∩ C1 = {a, d} := by
    apply Eq.symm
    refine Finset.eq_of_subset_of_card_le ?subset_b ?card_b
    · intro x hx
      rcases Finset.mem_insert.mp hx with hxa | hxd
      · simpa [hxa] using haNbC1
      · simpa [Finset.mem_singleton.mp hxd] using hd_mem
    · rw [Finset.card_pair hd_ne_a.symm, hNbcard2']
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
    have hvC1 : v ∈ C1 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hC1'eqC1 ▸ hvC1'))
    have hvz : v ≠ z := by dsimp [C1] at hvC1; exact (Finset.mem_erase.mp hvC1).1
    have hvu : v ≠ u := by dsimp [C1] at hvC1; exact (Finset.mem_erase.mp (Finset.mem_erase.mp hvC1).2).1
    have hva : v ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hC1'eqC1 ▸ hvC1'))).1
    have hvb : v ≠ b := (Finset.mem_erase.mp (hC1'eqC1 ▸ hvC1')).1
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
      rw [hC1'eqC1]
      exact Finset.mem_erase.mpr ⟨hwb, Finset.mem_erase.mpr ⟨hwa,
        Finset.mem_erase.mpr ⟨hwz, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩⟩⟩
    have hdeg_card : 3 ≤ (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree]
      exact hrest v hvz
    have hNv_eq : G.neighborFinset v ∩ C1' = G.neighborFinset v := Finset.inter_eq_left.mpr hNv_sub
    rwa [hNv_eq]
  have hc2 : 2 ≤ (G.neighborFinset c ∩ C1').card := by
    have hcz : c ≠ z := (Finset.mem_erase.mp hcC1).1
    have hcu : c ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hcC1).2).1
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
          rw [hC1'eqC1]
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
    have hdz_ : d ≠ z := (Finset.mem_erase.mp hdC1).1
    have hdu_ : d ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hdC1).2).1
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
          rw [hC1'eqC1]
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
  obtain ⟨hcd_not_reach, hc_nbr3, hd_nbr3, hdisj⟩ :=
    twin_bridge_nbr3 G hConn hNu_eq C1' hC1'eq hcC hdC hC1'card hmin_C1' hc2 hd2
      hdisj_z hdisj_u hdisj_a hdisj_b hNz_eq hNa_sub hNb_sub hC1'disc
  have hcd_not_adj : ¬ G.Adj c d := by
    intro hcdadj
    exact hcd_not_reach (rIn_step G C1' hcC hdC hcdadj)
  exact twin_bridge_double_star G hConn hab hac hbd hcd hd_ne_a hcd_not_adj C1'
    hdisj_a hdisj_b hc_nbr3 hd_nbr3 hdisj

end WOWII190
