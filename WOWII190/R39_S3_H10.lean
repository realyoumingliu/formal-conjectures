import WOWII190.R38_S3_PosaResid18

/-!
# R39_S3_H10.lean — Local residual form and `H10L` / `IsOneTough` infrastructure

1. Defines `RuleC_loc`, `RuleB_loc`, `H10L`, `H11L` and proves equivalence with
   `RuleC` / `RuleB` (`ruleC_iff_loc`, `ruleB_iff_loc`) and `delZ_s3_9to13_of_H10L_H11L`.
2. Proves the `IsOneTough` + `bmsv_theorem5` + `hoa_theorem1` bridge for small
   graphs (`m ∈ {7, 8, 9}`), completely closing the `IsOneTough H` branch of `H10L`
   and `H11L`.
3. Proves the `¬ IsOneTough H ∧ ¬ RuleC_loc` part of `H10L` (`m = 8`), yielding `h10L`.

0 `sorry`, 0 `native_decide`, standard axioms only.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. Local `(H, A)` forms of `RuleC` / `RuleB` and basic helpers -/

/-- Local form of `RuleC`: `{u, x, y}` covers at least `7` vertices of `C1`. -/
def RuleC_loc (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (C1 : Finset V) : Prop :=
  ∃ x ∈ C1, ∃ y ∈ C1, G.Adj u x ∧ G.Adj x y ∧
    7 ≤ ((G.neighborFinset u ∩ C1) ∪ (G.neighborFinset x ∩ C1) ∪
          (G.neighborFinset y ∩ C1)).card

/-- Local form of `RuleB`: `{x, y, w}` in `C1` covers at least `9` vertices of
`C1 ∪ {u}` (equivalently `|(N x ∪ N y ∪ N w) ∩ C1| + [hits A] ≥ 9`). -/
def RuleB_loc (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (C1 : Finset V) : Prop :=
  ∃ x ∈ C1, ∃ y ∈ C1, ∃ w ∈ C1,
    G.Adj x y ∧ G.Adj y w ∧ x ≠ w ∧
    9 ≤ ((G.neighborFinset x ∩ C1) ∪ (G.neighborFinset y ∩ C1) ∪
          (G.neighborFinset w ∩ C1)).card +
        (if G.Adj u x ∨ G.Adj u y ∨ G.Adj u w then 1 else 0)

/-- Local `n = 10` (`|C1| = 8`) residual obligation. -/
def H10L (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) : Prop :=
  ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → Fintype.card V = 10 →
    ¬ HasHamPathFromNuCellA G C1 u → RuleC_loc G u C1

/-- Local `n = 11` (`|C1| = 9`) residual obligation. -/
def H11L (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) : Prop :=
  ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → Fintype.card V = 11 →
    ¬ HasHamPathFromNuCellA G C1 u → RuleB_loc G u C1 ∨ RuleC_loc G u C1

lemma mem_C1_union_inter {G : SimpleGraph V} [DecidableRel G.Adj]
    (u z : V) (C1 : Finset V) (hC1eq : C1 = (Finset.univ.erase u).erase z)
    (huz : G.Adj u z) (hdz1 : G.degree z = 1)
    {x y : V} (hx : x ∈ C1) (hy : y ∈ C1) (hux : G.Adj u x) :
    (G.neighborFinset u ∪ G.neighborFinset x ∪ G.neighborFinset y).card =
      ((G.neighborFinset u ∩ C1) ∪ (G.neighborFinset x ∩ C1) ∪
        (G.neighborFinset y ∩ C1)).card + 2 := by
  set S : Finset V := G.neighborFinset u ∪ G.neighborFinset x ∪ G.neighborFinset y
  set R : Finset V :=
    (G.neighborFinset u ∩ C1) ∪ (G.neighborFinset x ∩ C1) ∪ (G.neighborFinset y ∩ C1)
  have huS : u ∈ S := Finset.mem_union_left _ (Finset.mem_union_right _
    ((G.mem_neighborFinset x u).mpr hux.symm))
  have hzS : z ∈ S := Finset.mem_union_left _ (Finset.mem_union_left _
    ((G.mem_neighborFinset u z).mpr huz))
  have huzne : u ≠ z := huz.ne
  have huC : u ∉ C1 := u_not_mem_C1 G u z C1 hC1eq
  have hzC : z ∉ C1 := z_not_mem_C1 G u z C1 hC1eq
  have hNu : G.neighborFinset u ⊆ insert z C1 := by
    intro v hv
    have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv
    by_cases hvz : v = z
    · rw [hvz]; exact Finset.mem_insert_self z C1
    · exact Finset.mem_insert_of_mem (mem_C1_of_ne G u z C1 hC1eq huv.ne.symm hvz)
  have hNx := neighbor_subset_cellA G u z C1 hC1eq huz hdz1 hx
  have hNy := neighbor_subset_cellA G u z C1 hC1eq huz hdz1 hy
  have hSeq : S = insert u (insert z R) := by
    ext v
    simp only [Finset.mem_insert, S, R, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hv
      rcases hv with (hv | hv) | hv
      · rcases Finset.mem_insert.mp (hNu hv) with rfl | hvC
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨hv, hvC⟩)))
      · rcases Finset.mem_insert.mp (hNx hv) with rfl | hvC
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨hv, hvC⟩)))
      · rcases Finset.mem_insert.mp (hNy hv) with rfl | hvC
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr ⟨hv, hvC⟩))
    · rintro (hvu | hvz | ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩))
      · rw [hvu]; exact Or.inl (Or.inr ((G.mem_neighborFinset x u).mpr hux.symm))
      · rw [hvz]; exact Or.inl (Or.inl ((G.mem_neighborFinset u z).mpr huz))
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  have hRC : R ⊆ C1 := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · rcases Finset.mem_union.mp h with h1 | h1 <;> exact (Finset.mem_inter.mp h1).2
    · exact (Finset.mem_inter.mp h).2
  have huR : u ∉ R := fun h => huC (hRC h)
  have hzR : z ∉ R := fun h => hzC (hRC h)
  have hu_ins : u ∉ insert z R := by simp [huzne, huR]
  rw [hSeq, Finset.card_insert_of_notMem hu_ins, Finset.card_insert_of_notMem hzR]

theorem ruleC_iff_loc (G : SimpleGraph V) [DecidableRel G.Adj] {z u : V} {C1 : Finset V}
    (hres : ResidHyps G z u C1) :
    RuleC G C1 u ↔ RuleC_loc G u C1 := by
  rcases hres with ⟨hC1eq, huz, -, hdz1, -⟩
  constructor
  · rintro ⟨x, hx, y, hy, hux, hxy, h9⟩
    refine ⟨x, hx, y, hy, hux, hxy, ?_⟩
    have heq := mem_C1_union_inter u z C1 hC1eq huz hdz1 hx hy hux
    omega
  · rintro ⟨x, hx, y, hy, hux, hxy, h7⟩
    refine ⟨x, hx, y, hy, hux, hxy, ?_⟩
    have heq := mem_C1_union_inter u z C1 hC1eq huz hdz1 hx hy hux
    omega

theorem ruleB_iff_loc (G : SimpleGraph V) [DecidableRel G.Adj] {z u : V} {C1 : Finset V}
    (hres : ResidHyps G z u C1) :
    RuleB G C1 ↔ RuleB_loc G u C1 := by
  rcases hres with ⟨hC1eq, huz, -, hdz1, -⟩
  have heq_card : ∀ {x y w : V}, x ∈ C1 → y ∈ C1 → w ∈ C1 →
      (G.neighborFinset x ∪ G.neighborFinset y ∪ G.neighborFinset w).card =
        ((G.neighborFinset x ∩ C1) ∪ (G.neighborFinset y ∩ C1) ∪
          (G.neighborFinset w ∩ C1)).card +
          (if G.Adj u x ∨ G.Adj u y ∨ G.Adj u w then 1 else 0) := by
    intro x y w hx hy hw
    set S : Finset V := G.neighborFinset x ∪ G.neighborFinset y ∪ G.neighborFinset w
    set R : Finset V :=
      (G.neighborFinset x ∩ C1) ∪ (G.neighborFinset y ∩ C1) ∪ (G.neighborFinset w ∩ C1)
    have hNx := neighbor_subset_cellA G u z C1 hC1eq huz hdz1 hx
    have hNy := neighbor_subset_cellA G u z C1 hC1eq huz hdz1 hy
    have hNw := neighbor_subset_cellA G u z C1 hC1eq huz hdz1 hw
    have huC : u ∉ C1 := u_not_mem_C1 G u z C1 hC1eq
    have hRC : R ⊆ C1 := by
      intro v hv
      rcases Finset.mem_union.mp hv with h | h
      · rcases Finset.mem_union.mp h with h1 | h1 <;> exact (Finset.mem_inter.mp h1).2
      · exact (Finset.mem_inter.mp h).2
    have huR : u ∉ R := fun h => huC (hRC h)
    have huS_iff : u ∈ S ↔ G.Adj u x ∨ G.Adj u y ∨ G.Adj u w := by
      simp only [S, Finset.mem_union, G.mem_neighborFinset]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h.symm
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr h.symm)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h.symm)
        · exact Or.inl (Or.inr h.symm)
        · exact Or.inr h.symm
    by_cases hadj : G.Adj u x ∨ G.Adj u y ∨ G.Adj u w
    · rw [if_pos hadj]
      have hSeq : S = insert u R := by
        ext v
        simp only [Finset.mem_insert, S, R, Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hv
          rcases hv with (hv | hv) | hv
          · rcases Finset.mem_insert.mp (hNx hv) with rfl | hvC
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (Or.inl ⟨hv, hvC⟩))
          · rcases Finset.mem_insert.mp (hNy hv) with rfl | hvC
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (Or.inr ⟨hv, hvC⟩))
          · rcases Finset.mem_insert.mp (hNw hv) with rfl | hvC
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨hv, hvC⟩)
        · rintro (hvu | (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩)
          · rw [hvu]
            rw [Finset.mem_union, Finset.mem_union] at huS_iff
            rcases (huS_iff.mpr hadj) with (h1 | h2) | h3
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr h2)
            · exact Or.inr h3
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
      rw [hSeq, Finset.card_insert_of_notMem huR]
    · rw [if_neg hadj, add_zero]
      have huS : u ∉ S := fun h => hadj (huS_iff.mp h)
      have hSeq : S = R := by
        ext v
        simp only [S, R, Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hv
          rcases hv with (hv | hv) | hv
          · rcases Finset.mem_insert.mp (hNx hv) with rfl | hvC
            · exact absurd (Finset.mem_union_left _ (Finset.mem_union_left _ hv)) huS
            · exact Or.inl (Or.inl ⟨hv, hvC⟩)
          · rcases Finset.mem_insert.mp (hNy hv) with rfl | hvC
            · exact absurd (Finset.mem_union_left _ (Finset.mem_union_right _ hv)) huS
            · exact Or.inl (Or.inr ⟨hv, hvC⟩)
          · rcases Finset.mem_insert.mp (hNw hv) with rfl | hvC
            · exact absurd (Finset.mem_union_right _ hv) huS
            · exact Or.inr ⟨hv, hvC⟩
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
      rw [hSeq]
  constructor
  · rintro ⟨x, hx, y, hy, w, hw, hxy, hyw, hxw, h9⟩
    refine ⟨x, hx, y, hy, w, hw, hxy, hyw, hxw, ?_⟩
    rw [← heq_card hx hy hw]; exact h9
  · rintro ⟨x, hx, y, hy, w, hw, hxy, hyw, hxw, h9⟩
    refine ⟨x, hx, y, hy, w, hw, hxy, hyw, hxw, ?_⟩
    rw [heq_card hx hy hw]; exact h9

theorem delZ_s3_9to13_of_H10L_H11L [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn9 : 9 ≤ Fintype.card V) (hn13 : Fintype.card V ≤ 13)
    (hnot2 : ¬ IsTwoConnected G) (h10 : H10L G z) (h11 : H11L G z) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
  refine delZ_s3_9to13_of_n10_n11 G hConn z hrest hdz hn9 hn13 hnot2 ?_ ?_
  · intro u C1 hres hn10 hHP
    exact (ruleC_iff_loc G hres).mpr (h10 u C1 hres hn10 hHP)
  · intro u C1 hres hn11 hHP
    rcases h11 u C1 hres hn11 hHP with hB | hC
    · exact Or.inl ((ruleB_iff_loc G hres).mpr hB)
    · exact Or.inr ((ruleC_iff_loc G hres).mpr hC)

/-! ### Residual degree & `¬ RuleC_loc` facts -/

lemma resid_C1_card {G : SimpleGraph V} [DecidableRel G.Adj] {z u : V} {C1 : Finset V}
    (hres : ResidHyps G z u C1) : C1.card = Fintype.card V - 2 := by
  rcases hres with ⟨hC1eq, huz, -⟩
  have huz_ne : u ≠ z := huz.ne
  have hu_mem : u ∈ Finset.univ := Finset.mem_univ u
  have hz_mem : z ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huz_ne.symm, Finset.mem_univ z⟩
  rw [hC1eq, Finset.card_erase_of_mem hz_mem, Finset.card_erase_of_mem hu_mem, Finset.card_univ]
  omega

lemma resid_degC_eq {G : SimpleGraph V} [DecidableRel G.Adj] {z u : V} {C1 : Finset V}
    (hres : ResidHyps G z u C1) {v : V} (hv : v ∈ C1) :
    degC G C1 v + (if G.Adj u v then 1 else 0) = G.degree v := by
  rcases hres with ⟨hC1eq, huz, -, hdz1, -⟩
  have hsub := neighbor_subset_cellA G u z C1 hC1eq huz hdz1 hv
  have huC : u ∉ C1 := u_not_mem_C1 G u z C1 hC1eq
  by_cases huv : G.Adj u v
  · rw [if_pos huv]
    have heq : G.neighborFinset v = insert u (G.neighborFinset v ∩ C1) := by
      ext w
      simp only [Finset.mem_insert, Finset.mem_inter]
      constructor
      · intro hw
        rcases Finset.mem_insert.mp (hsub hw) with hwu | hwC
        · exact Or.inl hwu
        · exact Or.inr ⟨hw, hwC⟩
      · rintro (hwu | ⟨hw, _⟩)
        · rw [hwu]; exact (G.mem_neighborFinset v u).mpr huv.symm
        · exact hw
    have hunot : u ∉ G.neighborFinset v ∩ C1 := fun h => huC (Finset.mem_inter.mp h).2
    rw [← G.card_neighborFinset_eq_degree, heq, Finset.card_insert_of_notMem hunot, degC]
  · rw [if_neg huv, add_zero]
    have heq : G.neighborFinset v = G.neighborFinset v ∩ C1 := by
      ext w
      simp only [Finset.mem_inter]
      constructor
      · intro hw
        rcases Finset.mem_insert.mp (hsub hw) with hwu | hwC
        · rw [hwu] at hw; exact absurd ((G.mem_neighborFinset v u).mp hw).symm huv
        · exact ⟨hw, hwC⟩
      · exact fun ⟨hw, _⟩ => hw
    rw [← G.card_neighborFinset_eq_degree, heq, degC]

lemma resid_degC_bounds {G : SimpleGraph V} [DecidableRel G.Adj] {z u : V} {C1 : Finset V}
    (hres : ResidHyps G z u C1) {v : V} (hv : v ∈ C1) :
    2 ≤ degC G C1 v ∧ degC G C1 v ≤ 5 ∧
      (v ∉ G.neighborFinset u ∩ C1 → 3 ≤ degC G C1 v) ∧
      (v ∈ G.neighborFinset u ∩ C1 → degC G C1 v ≤ 4) := by
  have hd := resid_degC_eq hres hv
  rcases hres with ⟨hC1eq, -, -, -, hrest, -, -, hle5, -⟩
  have hvz : v ≠ z := fun h => z_not_mem_C1 G u z C1 hC1eq (h ▸ hv)
  have h3 := hrest v hvz
  have h5 := hle5 v
  have hmemA : v ∈ G.neighborFinset u ∩ C1 ↔ G.Adj u v := by
    simp [hv, G.mem_neighborFinset]
  by_cases huv : G.Adj u v
  · rw [if_pos huv] at hd
    refine ⟨by omega, by omega, fun h => absurd (hmemA.mpr huv) h, fun _ => by omega⟩
  · rw [if_neg huv] at hd
    refine ⟨by omega, by omega, fun _ => by omega, fun h => absurd (hmemA.mp h) huv⟩

lemma not_ruleC_loc_le6 {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} {C1 : Finset V}
    (hRC : ¬ RuleC_loc G u C1) {x y : V} (hx : x ∈ G.neighborFinset u ∩ C1)
    (hy : y ∈ C1) (hxy : G.Adj x y) :
    ((G.neighborFinset u ∩ C1) ∪ (G.neighborFinset x ∩ C1) ∪
      (G.neighborFinset y ∩ C1)).card ≤ 6 := by
  by_contra hgt
  obtain ⟨hxN, hxC⟩ := Finset.mem_inter.mp hx
  exact hRC ⟨x, hxC, y, hy, (G.mem_neighborFinset u x).mp hxN, hxy, by omega⟩

lemma hasHamPathFromNuCellA_of_hamStart {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : V} {C1 : Finset V} {a : V}
    (haA : a ∈ G.neighborFinset u ∩ C1) (hH : HamFromStart G C1 a) :
    HasHamPathFromNuCellA G C1 u := by
  obtain ⟨P, hPcov, hPsurj, hP0⟩ := hH
  refine ⟨P, hPcov, hPsurj, ?_⟩
  rw [hP0]
  exact (G.mem_neighborFinset u a).mp (Finset.mem_inter.mp haA).1

lemma hasHamPathFromNuCellA_of_cycleVec_induce {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : V} {C1 : Finset V} {a : V}
    (haA : a ∈ G.neighborFinset u ∩ C1)
    (C : CycleVec (G.induce (C1 : Set V)) C1.card) :
    HasHamPathFromNuCellA G C1 u := by
  have haC : a ∈ C1 := (Finset.mem_inter.mp haA).2
  have hua : G.Adj u a := (G.mem_neighborFinset u a).mp (Finset.mem_inter.mp haA).1
  have hVcard : Fintype.card (C1 : Set V) = C1.card := Fintype.card_coe C1
  have hCverts : C.verts = Finset.univ :=
    Finset.eq_univ_of_card C.verts (by rw [C.card_verts, hVcard])
  obtain ⟨r, hr⟩ := C.mem_verts.mp (hCverts ▸ Finset.mem_univ (⟨a, haC⟩ : (C1 : Set V)))
  let Cr := C.rotate r
  have hCr0 : Cr.f ⟨0, by have := C.hm; omega⟩ = ⟨a, haC⟩ := by
    dsimp [Cr, CycleVec.rotate]
    rw [← hr]; congr 1; exact Fin.ext (by dsimp; exact Nat.mod_eq_of_lt r.2)
  have hm := C.hm
  let P : PathVec G (C1.card - 1) :=
    { f := fun i => (Cr.f ⟨i.1, by omega⟩).1
      inj := fun i j hij => by
        have := congrArg Fin.val (Cr.inj (Subtype.ext hij))
        dsimp at this; exact Fin.ext this
      adj := fun i => by
        have hadj := Cr.adj ⟨i.1, by omega⟩
        have hmod : (i.1 + 1) % C1.card = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have heq : (⟨(i.1 + 1) % C1.card, by omega⟩ : Fin C1.card) = ⟨i.succ.1, by omega⟩ :=
          Fin.ext (by simp [hmod])
        rw [heq] at hadj
        exact (SimpleGraph.induce_adj).mp hadj }
  refine ⟨P, fun i => (Cr.f ⟨i.1, by omega⟩).2, fun v hv => ?_, ?_⟩
  · have hCverts_r : Cr.verts = Finset.univ :=
      Finset.eq_univ_of_card Cr.verts (by rw [Cr.card_verts, hVcard])
    obtain ⟨j, hj⟩ := Cr.mem_verts.mp (hCverts_r ▸ Finset.mem_univ (⟨v, hv⟩ : (C1 : Set V)))
    refine ⟨⟨j.1, by omega⟩, ?_⟩
    exact congrArg Subtype.val hj
  · show G.Adj u (Cr.f ⟨0, by omega⟩).1
    rw [hCr0]; exact hua

/-! ## 2. `IsOneTough` + `bmsv_theorem5` + `hoa_theorem1` bridge (`m ∈ {7, 8, 9}`) -/

/-- Local copy of `TheoremC_SmallN_OneTough.not_exists_oneTough_indep_tight`. -/
private lemma not_oneTough_indep_tight {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (htough : IsOneTough H)
    (I : Finset W) (hI_indep : ∀ x ∈ I, ∀ y ∈ I, ¬ H.Adj x y)
    (hN_ne : (Finset.univ.filter (fun z : W => ∃ x ∈ I, H.Adj x z)).Nonempty)
    (hlt : (Finset.univ.filter (fun z : W => ∃ x ∈ I, H.Adj x z)).card < I.card) :
    False := by
  set N : Finset W := Finset.univ.filter (fun z : W => ∃ x ∈ I, H.Adj x z)
  have hI_disj_N : Disjoint I N := Finset.disjoint_left.mpr fun x hxI hxN => by
    obtain ⟨y, hyI, hyx⟩ := (Finset.mem_filter.mp hxN).2; exact hI_indep y hyI x hxI hyx
  obtain ⟨I₀, hI₀_sub, hI₀_card⟩ := Finset.exists_subset_card_eq (show N.card + 1 ≤ I.card by omega)
  have hI₀_not_N : ∀ x ∈ I₀, x ∉ N := fun x hx => Finset.disjoint_left.mp hI_disj_N (hI₀_sub hx)
  let e : I₀ ≃ Fin (N.card + 1) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hI₀_card])
  let f : {w : W // w ∉ N} → Fin (N.card + 1) := fun w =>
    if h : w.1 ∈ I₀ then e ⟨w.1, h⟩ else ⟨0, Nat.succ_pos _⟩
  have hf_surj : Function.Surjective f := fun k => by
    let x := e.symm k; refine ⟨⟨x.1, hI₀_not_N x.1 x.2⟩, ?_⟩
    dsimp only [f]; rw [dif_pos x.2]; exact e.apply_symm_apply k
  obtain ⟨u, v, huv, hfne⟩ := htough N hN_ne f hf_surj
  by_cases hu : u.1 ∈ I₀
  · exact v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v.1, u.1, hI₀_sub hu, huv⟩)
  · by_cases hv : v.1 ∈ I₀
    · exact u.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, v.1, hI₀_sub hv, huv.symm⟩)
    · exact hfne (by dsimp only [f]; rw [dif_neg hu, dif_neg hv])

lemma isOneTough_addEdge {W : Type*} [Fintype W] {H : SimpleGraph W}
    (htough : IsOneTough H) (a b : W) (hab : a ≠ b) :
    IsOneTough
      { Adj := fun u v => H.Adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a)
        symm := ⟨fun _ _ h => by
          rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr ⟨h2, h1⟩)
          · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
        loopless := ⟨fun _ h => by
          rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact H.loopless.irrefl _ h
          · exact hab (h1.symm.trans h2)
          · exact hab (h2.symm.trans h1)⟩ } := by
  intro S hS f hf
  obtain ⟨u, v, huv, hfne⟩ := htough S hS f hf
  exact ⟨u, v, Or.inl huv, hfne⟩

lemma deg_ge_of_addEdge {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (a b : W) (hab : a ≠ b) (hnab : ¬ H.Adj a b) :
    let Hstar : SimpleGraph W :=
      { Adj := fun u v => H.Adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a)
        symm := ⟨fun _ _ h => by
          rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr ⟨h2, h1⟩)
          · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
        loopless := ⟨fun _ h => by
          rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact H.loopless.irrefl _ h
          · exact hab (h1.symm.trans h2)
          · exact hab (h2.symm.trans h1)⟩ }
    (∀ v, H.degree v ≤ Hstar.degree v) ∧
      H.degree a + 1 ≤ Hstar.degree a ∧ H.degree b + 1 ≤ Hstar.degree b := by
  intro Hstar
  refine ⟨fun v => ?_, ?_, ?_⟩
  · have hsub : H.neighborFinset v ⊆ Hstar.neighborFinset v := fun w hw =>
      (Hstar.mem_neighborFinset v w).mpr (Or.inl ((H.mem_neighborFinset v w).mp hw))
    have hc := Finset.card_le_card hsub
    rwa [H.card_neighborFinset_eq_degree, Hstar.card_neighborFinset_eq_degree] at hc
  · have hsub : insert b (H.neighborFinset a) ⊆ Hstar.neighborFinset a := fun w hw => by
      rw [Hstar.mem_neighborFinset]
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl ((H.mem_neighborFinset a w).mp hw')
    have hb_not : b ∉ H.neighborFinset a := fun h => hnab ((H.mem_neighborFinset a b).mp h)
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_insert_of_notMem hb_not, H.card_neighborFinset_eq_degree,
      Hstar.card_neighborFinset_eq_degree] at hc
  · have hsub : insert a (H.neighborFinset b) ⊆ Hstar.neighborFinset b := fun w hw => by
      rw [Hstar.mem_neighborFinset]
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl ((H.mem_neighborFinset b w).mp hw')
    have ha_not : a ∉ H.neighborFinset b := fun h => hnab ((H.mem_neighborFinset b a).mp h).symm
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_insert_of_notMem ha_not, H.card_neighborFinset_eq_degree,
      Hstar.card_neighborFinset_eq_degree] at hc

/-- Any 1-tough graph on `7 ≤ m ≤ 9` vertices with `δ ≥ 3` has a Hamilton cycle. -/
theorem hamCycle_of_oneTough_min3 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (htough : IsOneTough H) (hm7 : 7 ≤ Fintype.card W) (hm9 : Fintype.card W ≤ 9)
    (hmin : ∀ v : W, 3 ≤ H.degree v) :
    Nonempty (CycleVec H (Fintype.card W)) := by
  haveI : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨ℓ, C₀, hmax⟩ := exists_max_cycleVec H
    (exists_cycle_of_minDeg_ge2 H (fun v => by have := hmin v; omega))
  have hℓ_le : ℓ ≤ Fintype.card W := by
    have hc := Finset.card_le_card (Finset.subset_univ C₀.verts)
    rwa [C₀.card_verts, Finset.card_univ] at hc
  by_cases hℓ_eq : ℓ = Fintype.card W
  · exact ⟨hℓ_eq ▸ C₀⟩
  · exfalso
    have hℓ_lt : ℓ < Fintype.card W := by omega
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : W, v₀ ∉ C₀.verts := by
      by_contra hall; push Not at hall
      have hc := congrArg Finset.card (Finset.eq_univ_iff_forall.mpr hall)
      rw [C₀.card_verts, Finset.card_univ] at hc; omega
    have hsigma3 : ∀ x y w : W, x ≠ y → x ≠ w → y ≠ w →
        ¬ H.Adj x y → ¬ H.Adj x w → ¬ H.Adj y w →
        9 ≤ H.degree x + H.degree y + H.degree w := fun x y w _ _ _ _ _ _ => by
      have := hmin x; have := hmin y; have := hmin w; omega
    have hsigma3_n : ∀ x y w : W, x ≠ y → x ≠ w → y ≠ w →
        ¬ H.Adj x y → ¬ H.Adj x w → ¬ H.Adj y w →
        Fintype.card W ≤ H.degree x + H.degree y + H.degree w := fun x y w h1 h2 h3 h4 h5 h6 => by
      have := hsigma3 x y w h1 h2 h3 h4 h5 h6; omega
    have hdom_all : ∀ C : CycleVec H ℓ, ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ H.Adj x y := fun _C x hx y hy =>
      bmsv_theorem5 H htough hsigma3_n _C hmax x y hx hy
    obtain ⟨I, hI_indep, hI_card, hNI_card⟩ :=
      hoa_theorem1 H htough hmax hdom_all hℓ_lt (by omega) hsigma3 ⟨C₀, v₀, hv₀, by
        have := hmin v₀; omega⟩
    have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₀, hx₀I⟩ := hIne
    have hN_ne : (Finset.univ.filter (fun w : W => ∃ x ∈ I, H.Adj x w)).Nonempty := by
      have hd : 0 < H.degree x₀ := by have := hmin x₀; omega
      rw [← H.card_neighborFinset_eq_degree] at hd
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hd
      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, x₀, hx₀I, (H.mem_neighborFinset x₀ y).mp hy⟩⟩
    exact not_oneTough_indep_tight H htough I hI_indep hN_ne (by omega)

/-- Any 1-tough graph on `7 ≤ m ≤ 8` vertices with `δ ≥ 2`, `σ₃ ≥ 8`, and no two
non-adjacent vertices both of degree `2`, either has a Hamilton cycle or has a cycle
of length `m - 1` missing only a vertex of degree `2`. -/
theorem hamCycle_or_missDeg2_of_oneTough_sigma8 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (htough : IsOneTough H) (hm7 : 7 ≤ Fintype.card W) (hm8 : Fintype.card W ≤ 8)
    (hmin2 : ∀ v : W, 2 ≤ H.degree v)
    (hno22 : ∀ x y : W, x ≠ y → ¬ H.Adj x y → 3 ≤ H.degree x ∨ 3 ≤ H.degree y)
    (hsigma3 : ∀ x y w : W, x ≠ y → x ≠ w → y ≠ w →
      ¬ H.Adj x y → ¬ H.Adj x w → ¬ H.Adj y w →
      8 ≤ H.degree x + H.degree y + H.degree w) :
    Nonempty (CycleVec H (Fintype.card W)) ∨
      (∃ C : CycleVec H (Fintype.card W - 1), ∀ v : W, v ∉ C.verts → H.degree v = 2) := by
  haveI : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨ℓ, C₀, hmax⟩ := exists_max_cycleVec H
    (exists_cycle_of_minDeg_ge2 H (fun v => by have := hmin2 v; omega))
  have hℓ_le : ℓ ≤ Fintype.card W := by
    have hc := Finset.card_le_card (Finset.subset_univ C₀.verts)
    rwa [C₀.card_verts, Finset.card_univ] at hc
  by_cases hℓ_eq : ℓ = Fintype.card W
  · exact Or.inl ⟨hℓ_eq ▸ C₀⟩
  · have hℓ_lt : ℓ < Fintype.card W := by omega
    by_cases hmiss2 : ℓ = Fintype.card W - 1 ∧ ∀ v : W, v ∉ C₀.verts → H.degree v = 2
    · rcases hmiss2 with ⟨hℓ1, hdeg2⟩
      subst hℓ1
      exact Or.inr ⟨C₀, hdeg2⟩
    · exfalso
      have hsigma3_n : ∀ x y w : W, x ≠ y → x ≠ w → y ≠ w →
          ¬ H.Adj x y → ¬ H.Adj x w → ¬ H.Adj y w →
          Fintype.card W ≤ H.degree x + H.degree y + H.degree w := fun x y w h1 h2 h3 h4 h5 h6 => by
        have := hsigma3 x y w h1 h2 h3 h4 h5 h6; omega
      have hdom_all : ∀ C : CycleVec H ℓ, ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ H.Adj x y := fun C x hx y hy =>
        bmsv_theorem5 H htough hsigma3_n C hmax x y hx hy
      have hseed : ∃ (C : CycleVec H ℓ) (v₀ : W), v₀ ∉ C.verts ∧ 8 ≤ 3 * H.degree v₀ := by
        by_cases hex3 : ∃ v₀ : W, v₀ ∉ C₀.verts ∧ 3 ≤ H.degree v₀
        · obtain ⟨v₀, hv₀, hd3⟩ := hex3
          exact ⟨C₀, v₀, hv₀, by omega⟩
        · push Not at hex3
          have hℓ_le2 : ℓ ≤ Fintype.card W - 2 := by
            by_contra hgt
            have hℓ1 : ℓ = Fintype.card W - 1 := by omega
            apply hmiss2
            refine ⟨hℓ1, fun v hv => ?_⟩
            have := hmin2 v
            have := hex3 v hv
            omega
          have hcard_out : 2 ≤ (Finset.univ \ C₀.verts).card := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, C₀.card_verts]
            omega
          obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ C₀.verts).card)
          have hxout : x ∉ C₀.verts := (Finset.mem_sdiff.mp hx).2
          have hyout : y ∉ C₀.verts := (Finset.mem_sdiff.mp hy).2
          have hnx : ¬ H.Adj x y := hdom_all C₀ x hxout y hyout
          have hdx2 := hex3 x hxout
          have hdy2 := hex3 y hyout
          rcases hno22 x y hxy hnx with hx3 | hy3 <;> omega
      obtain ⟨C₁, v₀, hv₀, hv₀deg⟩ := hseed
      obtain ⟨I, hI_indep, hI_card, hNI_card⟩ :=
        hoa_theorem1 H htough hmax hdom_all hℓ_lt (by omega) hsigma3 ⟨C₁, v₀, hv₀, hv₀deg⟩
      have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x₀, hx₀I⟩ := hIne
      have hN_ne : (Finset.univ.filter (fun w : W => ∃ x ∈ I, H.Adj x w)).Nonempty := by
        have hd : 0 < H.degree x₀ := by have := hmin2 x₀; omega
        rw [← H.card_neighborFinset_eq_degree] at hd
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hd
        exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, x₀, hx₀I, (H.mem_neighborFinset x₀ y).mp hy⟩⟩
      exact not_oneTough_indep_tight H htough I hI_indep hN_ne (by omega)

/-! ### Cycle-to-`HamFromStart` / `HasHamPathFromNuCellA` helpers and `IsOneTough` closure -/

/-- Add one edge `x — y` to `H`. -/
def addEdgeGraph {W : Type*} (H : SimpleGraph W) (x y : W) (hxy : x ≠ y) : SimpleGraph W where
  Adj a b := H.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)
  symm := ⟨fun _ _ h => by
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun _ h => by
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact H.loopless.irrefl _ h
    · exact hxy (h1.symm.trans h2)
    · exact hxy (h2.symm.trans h1)⟩

lemma isOneTough_addEdgeGraph {W : Type*} [Fintype W] {H : SimpleGraph W}
    (htough : IsOneTough H) (a b : W) (hab : a ≠ b) :
    IsOneTough (addEdgeGraph H a b hab) := by
  intro S hS f hf
  obtain ⟨u, v, huv, hfne⟩ := htough S hS f hf
  exact ⟨u, v, Or.inl huv, hfne⟩

lemma deg_ge_of_addEdgeGraph {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (a b : W) (hab : a ≠ b) (hnab : ¬ H.Adj a b) :
    (∀ v, H.degree v ≤ (addEdgeGraph H a b hab).degree v) ∧
      H.degree a + 1 ≤ (addEdgeGraph H a b hab).degree a ∧
      H.degree b + 1 ≤ (addEdgeGraph H a b hab).degree b := by
  let Hstar := addEdgeGraph H a b hab
  refine ⟨fun v => ?_, ?_, ?_⟩
  · have hsub : H.neighborFinset v ⊆ Hstar.neighborFinset v := fun w hw =>
      (Hstar.mem_neighborFinset v w).mpr (Or.inl ((H.mem_neighborFinset v w).mp hw))
    have hc := Finset.card_le_card hsub
    rwa [H.card_neighborFinset_eq_degree, Hstar.card_neighborFinset_eq_degree] at hc
  · have hsub : insert b (H.neighborFinset a) ⊆ Hstar.neighborFinset a := fun w hw => by
      rw [Hstar.mem_neighborFinset]
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl ((H.mem_neighborFinset a w).mp hw')
    have hb_not : b ∉ H.neighborFinset a := fun h => hnab ((H.mem_neighborFinset a b).mp h)
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_insert_of_notMem hb_not, H.card_neighborFinset_eq_degree,
      Hstar.card_neighborFinset_eq_degree] at hc
  · have hsub : insert a (H.neighborFinset b) ⊆ Hstar.neighborFinset b := fun w hw => by
      rw [Hstar.mem_neighborFinset]
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl ((H.mem_neighborFinset b w).mp hw')
    have ha_not : a ∉ H.neighborFinset b := fun h => hnab ((H.mem_neighborFinset b a).mp h).symm
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_insert_of_notMem ha_not, H.card_neighborFinset_eq_degree,
      Hstar.card_neighborFinset_eq_degree] at hc

omit [Fintype V] in
lemma hamFromStart_of_cycleVec_induce {G : SimpleGraph V} [DecidableRel G.Adj]
    {C1 : Finset V} {a : V} (haC : a ∈ C1)
    (C : CycleVec (G.induce (C1 : Set V)) C1.card) :
    HamFromStart G C1 a := by
  have hVcard : Fintype.card (C1 : Set V) = C1.card := Fintype.card_coe C1
  have hCverts : C.verts = Finset.univ :=
    Finset.eq_univ_of_card C.verts (by rw [C.card_verts, hVcard])
  obtain ⟨r, hr⟩ := C.mem_verts.mp (hCverts ▸ Finset.mem_univ (⟨a, haC⟩ : (C1 : Set V)))
  let Cr := C.rotate r
  have hCr0 : Cr.f ⟨0, by have := C.hm; omega⟩ = ⟨a, haC⟩ := by
    dsimp [Cr, CycleVec.rotate]
    rw [← hr]; congr 1; exact Fin.ext (by dsimp; exact Nat.mod_eq_of_lt r.2)
  have hm := C.hm
  let P : PathVec G (C1.card - 1) :=
    { f := fun i => (Cr.f ⟨i.1, by omega⟩).1
      inj := fun i j hij => by
        have := congrArg Fin.val (Cr.inj (Subtype.ext hij))
        dsimp at this; exact Fin.ext this
      adj := fun i => by
        have hadj := Cr.adj ⟨i.1, by omega⟩
        have hmod : (i.1 + 1) % C1.card = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have heq : (⟨(i.1 + 1) % C1.card, by omega⟩ : Fin C1.card) = ⟨i.succ.1, by omega⟩ :=
          Fin.ext (by simp [hmod])
        rw [heq] at hadj
        exact (SimpleGraph.induce_adj).mp hadj }
  refine ⟨P, fun i => (Cr.f ⟨i.1, by omega⟩).2, fun v hv => ?_, ?_⟩
  · have hCverts_r : Cr.verts = Finset.univ :=
      Finset.eq_univ_of_card Cr.verts (by rw [Cr.card_verts, hVcard])
    obtain ⟨j, hj⟩ := Cr.mem_verts.mp (hCverts_r ▸ Finset.mem_univ (⟨v, hv⟩ : (C1 : Set V)))
    exact ⟨⟨j.1, by omega⟩, congrArg Subtype.val hj⟩
  · show (Cr.f ⟨0, by omega⟩).1 = a
    rw [hCr0]

omit [Fintype V] in
lemma hamFromStart_of_addEdge_cycleVec {G : SimpleGraph V} [DecidableRel G.Adj]
    {C1 : Finset V} {x y : V} (hxC : x ∈ C1) (hyC : y ∈ C1) (hxy : x ≠ y)
    (C : CycleVec (addEdgeGraph (G.induce (C1 : Set V)) ⟨x, hxC⟩ ⟨y, hyC⟩
      (fun h => hxy (congrArg Subtype.val h))) C1.card) :
    HamFromStart G C1 x := by
  let H := G.induce (C1 : Set V)
  let hxy' : (⟨x, hxC⟩ : (C1 : Set V)) ≠ ⟨y, hyC⟩ := fun h => hxy (congrArg Subtype.val h)
  let Hstar := addEdgeGraph H ⟨x, hxC⟩ ⟨y, hyC⟩ hxy'
  have hm := C.hm
  have hVcard : Fintype.card (C1 : Set V) = C1.card := Fintype.card_coe C1
  by_cases hall : ∀ i : Fin C1.card, H.Adj (C.f i) (C.f (nextIdx i))
  · exact hamFromStart_of_cycleVec_induce hxC { hm := hm, f := C.f, inj := C.inj, adj := hall }
  · push Not at hall
    obtain ⟨r, hr⟩ := hall
    have hxy_r : (C.f r = ⟨x, hxC⟩ ∧ C.f (nextIdx r) = ⟨y, hyC⟩) ∨
        (C.f r = ⟨y, hyC⟩ ∧ C.f (nextIdx r) = ⟨x, hxC⟩) := by
      rcases C.adj r with h | h
      · exact absurd h hr
      · exact h
    let Cr := C.rotate (nextIdx r)
    have hCr_last : Cr.f ⟨C1.card - 1, by omega⟩ = C.f r := by
      dsimp [Cr, CycleVec.rotate, nextIdx]
      congr 1; apply Fin.ext; dsimp
      rw [Nat.mod_add_mod]
      have : r.1 + 1 + (C1.card - 1) = r.1 + C1.card := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
    have hCr_zero : Cr.f ⟨0, by omega⟩ = C.f (nextIdx r) := by
      dsimp [Cr, CycleVec.rotate]
      congr 1; apply Fin.ext; dsimp
      exact Nat.mod_eq_of_lt (nextIdx r).2
    have hCr_step : ∀ i : Fin (C1.card - 1),
        H.Adj (Cr.f ⟨i.1, by omega⟩) (Cr.f ⟨i.1 + 1, by omega⟩) := by
      intro i
      have hi_lt : i.1 < C1.card - 1 := i.isLt
      have hadj_Cr := Cr.adj ⟨i.1, by omega⟩
      have hmod : (i.1 + 1) % C1.card = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hnxt2 : (⟨((⟨i.1, by omega⟩ : Fin C1.card).1 + 1) % C1.card, Nat.mod_lt _ (by omega)⟩ : Fin C1.card) =
          ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp; exact hmod)
      change Hstar.Adj (Cr.f ⟨i.1, by omega⟩) (Cr.f ⟨((⟨i.1, by omega⟩ : Fin C1.card).1 + 1) % C1.card, _⟩) at hadj_Cr
      rw [hnxt2] at hadj_Cr
      rcases hadj_Cr with h | (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h
      · exfalso
        rcases hxy_r with ⟨hr1, _⟩ | ⟨hr1, hr2⟩
        · have ha : Cr.f ⟨i.1, by omega⟩ = C.f r := h1.trans hr1.symm
          have hL : i.1 = C1.card - 1 := congrArg Fin.val (Cr.inj (ha.trans hCr_last.symm))
          omega
        · have h0 : i.1 = 0 := congrArg Fin.val (Cr.inj ((h1.trans hr2.symm).trans hCr_zero.symm))
          have hL : i.1 + 1 = C1.card - 1 := congrArg Fin.val (Cr.inj ((h2.trans hr1.symm).trans hCr_last.symm))
          omega
      · exfalso
        rcases hxy_r with ⟨hr1, hr2⟩ | ⟨hr1, _⟩
        · have h0 : i.1 = 0 := congrArg Fin.val (Cr.inj ((h1.trans hr2.symm).trans hCr_zero.symm))
          have hL : i.1 + 1 = C1.card - 1 := congrArg Fin.val (Cr.inj ((h2.trans hr1.symm).trans hCr_last.symm))
          omega
        · have hL : i.1 = C1.card - 1 := congrArg Fin.val (Cr.inj ((h1.trans hr1.symm).trans hCr_last.symm))
          omega
    have hCr_verts : Cr.verts = Finset.univ :=
      Finset.eq_univ_of_card Cr.verts (by rw [Cr.card_verts, hVcard])
    rcases hxy_r with ⟨hr1, _⟩ | ⟨_, hr2⟩
    · let P : PathVec G (C1.card - 1) :=
        { f := fun i => (Cr.f ⟨C1.card - 1 - i.1, by omega⟩).1
          inj := fun i j hij => by
            have h := congrArg Fin.val (Cr.inj (Subtype.ext hij))
            dsimp at h; exact Fin.ext (by omega)
          adj := fun i => by
            have hadj := hCr_step ⟨C1.card - 2 - i.1, by omega⟩
            have h1 : (⟨C1.card - 2 - i.1, by omega⟩ : Fin C1.card) =
                ⟨C1.card - 1 - i.succ.1, by omega⟩ := Fin.ext (by dsimp; omega)
            have h2 : (⟨C1.card - 2 - i.1 + 1, by omega⟩ : Fin C1.card) =
                ⟨C1.card - 1 - i.1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h1, h2] at hadj
            exact ((SimpleGraph.induce_adj).mp hadj).symm }
      refine ⟨P, fun i => (Cr.f ⟨C1.card - 1 - i.1, by omega⟩).2, fun v hv => ?_, ?_⟩
      · obtain ⟨j, hj⟩ := Cr.mem_verts.mp (hCr_verts ▸ Finset.mem_univ (⟨v, hv⟩ : (C1 : Set V)))
        refine ⟨⟨C1.card - 1 - j.1, by omega⟩, ?_⟩
        have hidx : (⟨C1.card - 1 - (C1.card - 1 - j.1), by omega⟩ : Fin C1.card) = j :=
          Fin.ext (by dsimp; omega)
        show (Cr.f _).1 = v
        rw [hidx]; exact congrArg Subtype.val hj
      · show (Cr.f ⟨C1.card - 1 - 0, by omega⟩).1 = x
        have hidx : (⟨C1.card - 1 - 0, by omega⟩ : Fin C1.card) = ⟨C1.card - 1, by omega⟩ := rfl
        rw [hidx, hCr_last, hr1]
    · let P : PathVec G (C1.card - 1) :=
        { f := fun i => (Cr.f ⟨i.1, by omega⟩).1
          inj := fun i j hij => by
            have h := congrArg Fin.val (Cr.inj (Subtype.ext hij))
            dsimp at h; exact Fin.ext h
          adj := fun i => by
            have hadj := hCr_step i
            have h1 : (⟨i.1 + 1, by omega⟩ : Fin C1.card) = ⟨i.succ.1, by omega⟩ := Fin.ext rfl
            rw [h1] at hadj
            exact (SimpleGraph.induce_adj).mp hadj }
      refine ⟨P, fun i => (Cr.f ⟨i.1, by omega⟩).2, fun v hv => ?_, ?_⟩
      · obtain ⟨j, hj⟩ := Cr.mem_verts.mp (hCr_verts ▸ Finset.mem_univ (⟨v, hv⟩ : (C1 : Set V)))
        exact ⟨⟨j.1, by omega⟩, congrArg Subtype.val hj⟩
      · show (Cr.f ⟨0, by omega⟩).1 = x
        rw [hCr_zero, hr2]

lemma hamFromStart_of_miss_one_cycle {G : SimpleGraph V} [DecidableRel G.Adj]
    {C1 : Finset V} {w : V} (hwC : w ∈ C1) (hdeg2 : 2 ≤ degC G C1 w)
    {k : ℕ} (hk : k = C1.card - 1)
    (C : CycleVec (G.induce (C1 : Set V)) k)
    (hwout : (⟨w, hwC⟩ : (C1 : Set V)) ∉ C.verts) :
    HamFromStart G C1 w := by
  subst hk
  have hm := C.hm
  have hcard_pos : 0 < (G.neighborFinset w ∩ C1).card := by
    rw [← degC]; omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard_pos
  obtain ⟨hvN, hvC⟩ := Finset.mem_inter.mp hv
  have hwv : G.Adj w v := (G.mem_neighborFinset w v).mp hvN
  have hne : (⟨v, hvC⟩ : (C1 : Set V)) ≠ ⟨w, hwC⟩ := fun h =>
    hwv.ne (congrArg Subtype.val h).symm
  have hv_in : (⟨v, hvC⟩ : (C1 : Set V)) ∈ C.verts := by
    by_contra hvout
    have hsub : insert (⟨w, hwC⟩ : (C1 : Set V)) (insert ⟨v, hvC⟩ C.verts) ⊆ Finset.univ :=
      Finset.subset_univ _
    have h1 : (⟨w, hwC⟩ : (C1 : Set V)) ∉ insert ⟨v, hvC⟩ C.verts := by
      simp [hne.symm, hwout]
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem hvout, C.card_verts] at hc
    have hc2 : Fintype.card (C1 : Set V) = C1.card := Fintype.card_coe C1
    rw [Finset.card_univ, hc2] at hc
    omega
  obtain ⟨r, hr⟩ := C.mem_verts.mp hv_in
  let Cr := C.rotate r
  have hCr0 : Cr.f ⟨0, by omega⟩ = ⟨v, hvC⟩ := by
    dsimp [Cr, CycleVec.rotate]
    rw [← hr]; congr 1; exact Fin.ext (by dsimp; exact Nat.mod_eq_of_lt r.2)
  let Q : PathVec G (C1.card - 2) :=
    { f := fun i => (Cr.f ⟨i.1, by omega⟩).1
      inj := fun i j hij => by
        have := congrArg Fin.val (Cr.inj (Subtype.ext hij))
        dsimp at this; exact Fin.ext this
      adj := fun i => by
        have hadj := Cr.adj ⟨i.1, by omega⟩
        have hmod : (i.1 + 1) % (C1.card - 1) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have heq : (⟨(i.1 + 1) % (C1.card - 1), by omega⟩ : Fin (C1.card - 1)) =
            ⟨i.succ.1, by omega⟩ := Fin.ext (by simp [hmod])
        rw [heq] at hadj
        exact (SimpleGraph.induce_adj).mp hadj }
  have hQmem : ∀ i, Q.f i ∈ C1 := fun i => (Cr.f ⟨i.1, by omega⟩).2
  have hw_not_Q : w ∉ Set.range Q.f := by
    rintro ⟨i, hi⟩
    apply hwout
    have hmem : (⟨w, hwC⟩ : (C1 : Set V)) ∈ Set.range (C.rotate r).f :=
      ⟨⟨i.1, by omega⟩, Subtype.ext hi⟩
    rw [C.rotate_range r] at hmem
    obtain ⟨j, hj⟩ := hmem
    exact C.mem_verts.mpr ⟨j, hj⟩
  have hQ0 : G.Adj w (Q.f 0) := by
    show G.Adj w (Cr.f ⟨0, by omega⟩).1
    rw [hCr0]; exact hwv
  obtain ⟨P, hP0, hPrange⟩ := pathVec_prepend Q hw_not_Q hQ0
  have hPcov : ∀ i, P.f i ∈ C1 := fun i => by
    have hi : P.f i ∈ Set.range P.f := ⟨i, rfl⟩
    rw [hPrange] at hi
    rcases hi with rfl | ⟨j, hj⟩
    · exact hwC
    · rw [← hj]; exact hQmem j
  have hPsurj : ∀ y ∈ C1, ∃ i, P.f i = y := fun y hy => by
    by_cases hyw : y = w
    · subst hyw; exact ⟨0, hP0⟩
    · have hy_in : (⟨y, hy⟩ : (C1 : Set V)) ∈ C.verts := by
        by_contra hyout
        have hne_yw : (⟨y, hy⟩ : (C1 : Set V)) ≠ ⟨w, hwC⟩ := fun h => hyw (congrArg Subtype.val h)
        have hsub : insert (⟨w, hwC⟩ : (C1 : Set V)) (insert ⟨y, hy⟩ C.verts) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hne_yw.symm, hwout]),
          Finset.card_insert_of_notMem hyout, C.card_verts] at hc
        have hc2 : Fintype.card (C1 : Set V) = C1.card := Fintype.card_coe C1
        rw [Finset.card_univ, hc2] at hc
        omega
      have hy_r : (⟨y, hy⟩ : (C1 : Set V)) ∈ Cr.verts := by
        obtain ⟨j, hj⟩ := C.mem_verts.mp hy_in
        have hmem : (⟨y, hy⟩ : (C1 : Set V)) ∈ Set.range (C.rotate r).f := by
          rw [C.rotate_range r]; exact ⟨j, hj⟩
        obtain ⟨j', hj'⟩ := hmem
        exact Cr.mem_verts.mpr ⟨j', hj'⟩
      obtain ⟨j, hj⟩ := Cr.mem_verts.mp hy_r
      have hyQ : y ∈ Set.range Q.f := ⟨⟨j.1, by omega⟩, congrArg Subtype.val hj⟩
      change y ∈ Set.range P.f
      rw [hPrange]; exact Or.inr hyQ
  refine ⟨pathVecCongr (by omega) P, fun i => hPcov _, fun y hy => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hPsurj y hy
    exact ⟨⟨i.1, by omega⟩, hi⟩
  · simpa [pathVecCongr] using hP0

omit [Fintype V] in
lemma isOneTough_erase_two_addEdge {G : SimpleGraph V} [DecidableRel G.Adj]
    {C1 : Finset V} {a b x y : V} (_haC : a ∈ C1) (_hbC : b ∈ C1) (hab : a ≠ b)
    (hxC2 : x ∈ (C1.erase a).erase b) (hyC2 : y ∈ (C1.erase a).erase b) (hxy : x ≠ y)
    (htough : IsOneTough (G.induce (C1 : Set V)))
    (ha_nbr : ∀ w ∈ C1, G.Adj a w → w = b ∨ w = x)
    (hb_nbr : ∀ w ∈ C1, G.Adj b w → w = a ∨ w = y) :
    IsOneTough (addEdgeGraph (G.induce (((C1.erase a).erase b : Finset V) : Set V))
      ⟨x, hxC2⟩ ⟨y, hyC2⟩ (fun h => hxy (congrArg Subtype.val h))) := by
  let C2 := (C1.erase a).erase b
  let H := G.induce (C1 : Set V)
  let H2 := G.induce (C2 : Set V)
  have hC2_sub : C2 ⊆ C1 := fun v hv =>
    (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2
  have ha_not_C2 : a ∉ C2 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hb_not_C2 : b ∉ C2 := fun h => (Finset.mem_erase.mp h).1 rfl
  have hxC1 : x ∈ C1 := hC2_sub hxC2
  have hyC1 : y ∈ C1 := hC2_sub hyC2
  intro S' hS'ne f hf
  let lift : ↥(C2 : Set V) → ↥(C1 : Set V) := fun w => ⟨w.1, hC2_sub w.2⟩
  have hlift_inj : Function.Injective lift := by
    intro u v h; exact Subtype.ext (congrArg (fun t : ↥(C1 : Set V) => t.1) h)
  let S : Finset ↥(C1 : Set V) := S'.image lift
  have hScard : S.card = S'.card := Finset.card_image_of_injective S' hlift_inj
  have hSne : S.Nonempty := hS'ne.image lift
  have hmemS : ∀ {w : V} (hw2 : w ∈ C2), (⟨w, hC2_sub hw2⟩ : (C1 : Set V)) ∈ S ↔ ⟨w, hw2⟩ ∈ S' := by
    intro w hw2
    simp only [S, Finset.mem_image]
    constructor
    · rintro ⟨u, hu, huw⟩
      have : u = ⟨w, hw2⟩ := hlift_inj huw
      rwa [← this]
    · intro h
      exact ⟨⟨w, hw2⟩, h, rfl⟩
  let f0 : ↥(C2 : Set V) → Fin (S'.card + 1) := fun w =>
    if hwS' : w ∈ S' then ⟨0, Nat.succ_pos _⟩ else f ⟨w, hwS'⟩
  let toF0 : ↥(C1 : Set V) → Fin (S'.card + 1) := fun w =>
    if hw2 : w.1 ∈ C2 then f0 ⟨w.1, hw2⟩
    else if (⟨x, hxC2⟩ : (C2 : Set V)) ∉ S' then
      if (⟨y, hyC2⟩ : (C2 : Set V)) ∉ S' then
        if w.1 = a then f0 ⟨x, hxC2⟩ else f0 ⟨y, hyC2⟩
      else f0 ⟨x, hxC2⟩
    else if (⟨y, hyC2⟩ : (C2 : Set V)) ∉ S' then f0 ⟨y, hyC2⟩
    else ⟨0, Nat.succ_pos _⟩
  let toF : {w : (C1 : Set V) // w ∉ S} → Fin (S.card + 1) := fun w =>
    Fin.cast (by omega : S'.card + 1 = S.card + 1) (toF0 w.1)
  have hf0_not : ∀ {w : ↥(C2 : Set V)} (hwS' : w ∉ S'), f0 w = f ⟨w, hwS'⟩ := fun hwS' => by
    dsimp [f0]; rw [dif_neg hwS']
  have hsurj : Function.Surjective toF := by
    intro k
    obtain ⟨⟨u, huS'⟩, hu⟩ := hf ⟨k.1, by omega⟩
    have hu_notS : lift u ∉ S := fun h => huS' ((hmemS u.2).mp h)
    refine ⟨⟨lift u, hu_notS⟩, ?_⟩
    apply Fin.ext; dsimp [toF, toF0]
    have hlu : (lift u).1 ∈ C2 := u.2
    rw [dif_pos hlu]
    have heq : (⟨(lift u).1, hlu⟩ : ↥(C2 : Set V)) = u := Subtype.ext rfl
    rw [heq, hf0_not huS', hu]
  obtain ⟨u, v, huv, hfne⟩ := htough S hSne toF hsurj
  have hfne0 : toF0 u.1 ≠ toF0 v.1 := fun h => hfne (by dsimp [toF]; rw [h])
  have htoF0_not2 : ∀ w : ↥(C1 : Set V), w.1 ∉ C2 → w.1 = a ∨ w.1 = b := fun w hw => by
    have hwC1 := w.2
    by_contra hnot; push Not at hnot
    exact hw (Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, hwC1⟩⟩)
  by_cases hu2 : u.1.1 ∈ C2
  · by_cases hv2 : v.1.1 ∈ C2
    · have huS' : (⟨u.1.1, hu2⟩ : (C2 : Set V)) ∉ S' := fun h => u.2 ((hmemS hu2).mpr h)
      have hvS' : (⟨v.1.1, hv2⟩ : (C2 : Set V)) ∉ S' := fun h => v.2 ((hmemS hv2).mpr h)
      refine ⟨⟨⟨u.1.1, hu2⟩, huS'⟩, ⟨⟨v.1.1, hv2⟩, hvS'⟩, Or.inl huv, ?_⟩
      intro hEq; apply hfne0
      dsimp only [toF0]; rw [dif_pos hu2, dif_pos hv2, hf0_not huS', hf0_not hvS']
      exact hEq
    · exfalso
      rcases htoF0_not2 v.1 hv2 with hva | hvb
      · have hax : u.1.1 = b ∨ u.1.1 = x := ha_nbr u.1.1 u.1.2 (by rw [← hva]; exact huv.symm)
        rcases hax with hub | hux
        · rw [hub] at hu2; exact hb_not_C2 hu2
        · have hxS' : (⟨x, hxC2⟩ : (C2 : Set V)) ∉ S' := fun h => by
            have heq : (⟨u.1.1, hu2⟩ : ↥(C2 : Set V)) = ⟨x, hxC2⟩ := Subtype.ext hux
            rw [← heq] at h; exact u.2 ((hmemS hu2).mpr h)
          apply hfne0; dsimp only [toF0]
          rw [dif_pos hu2, dif_neg hv2]
          simp only [if_pos hxS', hva, if_true]
          have hu_eq : (⟨u.1.1, hu2⟩ : ↥(C2 : Set V)) = ⟨x, hxC2⟩ := Subtype.ext hux
          rw [hu_eq]
          by_cases hyS' : (⟨y, hyC2⟩ : (C2 : Set V)) ∉ S' <;> simp [hyS']
      · have hby : u.1.1 = a ∨ u.1.1 = y := hb_nbr u.1.1 u.1.2 (by rw [← hvb]; exact huv.symm)
        rcases hby with hua | huy
        · rw [hua] at hu2; exact ha_not_C2 hu2
        · have hyS' : (⟨y, hyC2⟩ : (C2 : Set V)) ∉ S' := fun h => by
            have heq : (⟨u.1.1, hu2⟩ : ↥(C2 : Set V)) = ⟨y, hyC2⟩ := Subtype.ext huy
            rw [← heq] at h; exact u.2 ((hmemS hu2).mpr h)
          apply hfne0; dsimp only [toF0]
          have hva_ne : v.1.1 ≠ a := by rw [hvb]; exact hab.symm
          rw [dif_pos hu2, dif_neg hv2]
          simp only [if_pos hyS', hva_ne, if_false]
          have hu_eq : (⟨u.1.1, hu2⟩ : ↥(C2 : Set V)) = ⟨y, hyC2⟩ := Subtype.ext huy
          rw [hu_eq]
          by_cases hxS' : (⟨x, hxC2⟩ : (C2 : Set V)) ∉ S' <;> simp [hxS']
  · by_cases hv2 : v.1.1 ∈ C2
    · exfalso
      rcases htoF0_not2 u.1 hu2 with hua | hub
      · have hax : v.1.1 = b ∨ v.1.1 = x := ha_nbr v.1.1 v.1.2 (by rw [← hua]; exact huv)
        rcases hax with hvb | hvx
        · rw [hvb] at hv2; exact hb_not_C2 hv2
        · have hxS' : (⟨x, hxC2⟩ : (C2 : Set V)) ∉ S' := fun h => by
            have heq : (⟨v.1.1, hv2⟩ : ↥(C2 : Set V)) = ⟨x, hxC2⟩ := Subtype.ext hvx
            rw [← heq] at h; exact v.2 ((hmemS hv2).mpr h)
          apply hfne0; dsimp only [toF0]
          rw [dif_neg hu2, dif_pos hv2]
          simp only [if_pos hxS', hua, if_true]
          have hv_eq : (⟨v.1.1, hv2⟩ : ↥(C2 : Set V)) = ⟨x, hxC2⟩ := Subtype.ext hvx
          rw [hv_eq]
          by_cases hyS' : (⟨y, hyC2⟩ : (C2 : Set V)) ∉ S' <;> simp [hyS']
      · have hby : v.1.1 = a ∨ v.1.1 = y := hb_nbr v.1.1 v.1.2 (by rw [← hub]; exact huv)
        rcases hby with hva | hvy
        · rw [hva] at hv2; exact ha_not_C2 hv2
        · have hyS' : (⟨y, hyC2⟩ : (C2 : Set V)) ∉ S' := fun h => by
            have heq : (⟨v.1.1, hv2⟩ : ↥(C2 : Set V)) = ⟨y, hyC2⟩ := Subtype.ext hvy
            rw [← heq] at h; exact v.2 ((hmemS hv2).mpr h)
          apply hfne0; dsimp only [toF0]
          have hua_ne : u.1.1 ≠ a := by rw [hub]; exact hab.symm
          rw [dif_neg hu2, dif_pos hv2]
          simp only [if_pos hyS', hua_ne, if_false]
          have hv_eq : (⟨v.1.1, hv2⟩ : ↥(C2 : Set V)) = ⟨y, hyC2⟩ := Subtype.ext hvy
          rw [hv_eq]
          by_cases hxS' : (⟨x, hxC2⟩ : (C2 : Set V)) ∉ S' <;> simp [hxS']
    · by_cases hxS' : (⟨x, hxC2⟩ : (C2 : Set V)) ∉ S'
      · by_cases hyS' : (⟨y, hyC2⟩ : (C2 : Set V)) ∉ S'
        · refine ⟨⟨⟨x, hxC2⟩, hxS'⟩, ⟨⟨y, hyC2⟩, hyS'⟩, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
          intro hEq; apply hfne0; dsimp only [toF0]
          have hfxy : f0 ⟨x, hxC2⟩ = f0 ⟨y, hyC2⟩ := by
            rw [hf0_not hxS', hf0_not hyS']; exact hEq
          simp only [dif_neg hu2, dif_neg hv2, hxS', hyS', ite_true, not_false_eq_true]
          split_ifs <;> simp [hfxy]
        · exfalso; apply hfne0; dsimp only [toF0]
          simp [dif_neg hu2, dif_neg hv2, hxS', hyS']
      · by_cases hyS' : (⟨y, hyC2⟩ : (C2 : Set V)) ∉ S'
        · exfalso; apply hfne0; dsimp only [toF0]
          simp [dif_neg hu2, dif_neg hv2, hxS', hyS']
        · exfalso; apply hfne0; dsimp only [toF0]
          simp [dif_neg hu2, dif_neg hv2, hxS', hyS']

/-- `IsOneTough` closure for `n = 11` (`|C1| = 9`). -/
theorem h11L_of_oneTough {G : SimpleGraph V} [DecidableRel G.Adj] {z u : V} {C1 : Finset V}
    (hres : ResidHyps G z u C1) (hn11 : Fintype.card V = 11)
    (htough : IsOneTough (G.induce (C1 : Set V))) :
    HasHamPathFromNuCellA G C1 u := by
  have hC1card : C1.card = 9 := by have := resid_C1_card hres; omega
  have hFC1 : Fintype.card (C1 : Set V) = C1.card := Fintype.card_coe C1
  have hVcard : Fintype.card (C1 : Set V) = 9 := by simp [hC1card]
  let A := G.neighborFinset u ∩ C1
  have hA2 : A.card = 2 := by
    rcases hres with ⟨-, -, -, -, -, -, -, -, hA23, h14⟩
    rcases hA23 with h | h
    · exact h
    · exfalso; change C1.card + 2 * (G.neighborFinset u ∩ C1).card ≤ 14 at h14; omega
  obtain ⟨a, b, hab, hAeq⟩ := Finset.card_eq_two.mp hA2
  have haA : a ∈ A := by rw [hAeq]; simp
  have hbA : b ∈ A := by rw [hAeq]; simp
  have haC : a ∈ C1 := (Finset.mem_inter.mp haA).2
  have hbC : b ∈ C1 := (Finset.mem_inter.mp hbA).2
  let H := G.induce (C1 : Set V)
  have hdeg_eq : ∀ v : (C1 : Set V), H.degree v = degC G C1 v.1 := fun v =>
    induce_degree_eq_degC C1 v
  have hmin2 : ∀ v : (C1 : Set V), 2 ≤ H.degree v := fun v => by
    rw [hdeg_eq]; exact (resid_degC_bounds hres v.2).1
  have h3_out : ∀ v : (C1 : Set V), v.1 ≠ a → v.1 ≠ b → 3 ≤ H.degree v := fun v hva hvb => by
    rw [hdeg_eq]
    apply (resid_degC_bounds hres v.2).2.2.1
    intro hvA; change v.1 ∈ A at hvA; rw [hAeq] at hvA; simp [hva, hvb] at hvA
  by_cases hnab : ¬ G.Adj a b
  · let hab' : (⟨a, haC⟩ : (C1 : Set V)) ≠ ⟨b, hbC⟩ := fun h => hab (congrArg Subtype.val h)
    let Hstar := addEdgeGraph H ⟨a, haC⟩ ⟨b, hbC⟩ hab'
    have htough_star := isOneTough_addEdgeGraph htough ⟨a, haC⟩ ⟨b, hbC⟩ hab'
    have hdeg_star := deg_ge_of_addEdgeGraph H ⟨a, haC⟩ ⟨b, hbC⟩ hab' hnab
    have hmin3 : ∀ v : (C1 : Set V), 3 ≤ Hstar.degree v := fun v => by
      by_cases hva : v.1 = a
      · have hv_eq : v = ⟨a, haC⟩ := Subtype.ext hva
        have h1 := hmin2 ⟨a, haC⟩
        have h2 := hdeg_star.2.1
        change H.degree ⟨a, haC⟩ + 1 ≤ Hstar.degree ⟨a, haC⟩ at h2
        rw [hv_eq]; omega
      · by_cases hvb : v.1 = b
        · have hv_eq : v = ⟨b, hbC⟩ := Subtype.ext hvb
          have h1 := hmin2 ⟨b, hbC⟩
          have h2 := hdeg_star.2.2
          change H.degree ⟨b, hbC⟩ + 1 ≤ Hstar.degree ⟨b, hbC⟩ at h2
          rw [hv_eq]; omega
        · exact (h3_out v hva hvb).trans (hdeg_star.1 v)
    obtain ⟨C⟩ := hamCycle_of_oneTough_min3 Hstar htough_star (by omega) (by omega) hmin3
    exact hasHamPathFromNuCellA_of_hamStart haA
      (hamFromStart_of_addEdge_cycleVec haC hbC hab (hFC1 ▸ C))
  · push Not at hnab
    by_cases hda : 3 ≤ H.degree ⟨a, haC⟩
    · by_cases hdb : 3 ≤ H.degree ⟨b, hbC⟩
      · have hmin3 : ∀ v : (C1 : Set V), 3 ≤ H.degree v := fun v => by
          by_cases hva : v.1 = a
          · have hv_eq : v = ⟨a, haC⟩ := Subtype.ext hva; rwa [hv_eq]
          · by_cases hvb : v.1 = b
            · have hv_eq : v = ⟨b, hbC⟩ := Subtype.ext hvb; rwa [hv_eq]
            · exact h3_out v hva hvb
        obtain ⟨C⟩ := hamCycle_of_oneTough_min3 H htough (by omega) (by omega) hmin3
        exact hasHamPathFromNuCellA_of_hamStart haA
          (hamFromStart_of_cycleVec_induce haC (hFC1 ▸ C))
      · -- `deg_H b = 2`, `3 ≤ deg_H a`
        have hdb2 : H.degree ⟨b, hbC⟩ = 2 := by have := hmin2 ⟨b, hbC⟩; omega
        have hex_v : ∃ v : (C1 : Set V), v.1 ≠ b ∧ ¬ G.Adj b v.1 := by
          by_contra hno; push Not at hno
          have hsub : Finset.univ.erase (⟨b, hbC⟩ : (C1 : Set V)) ⊆ H.neighborFinset ⟨b, hbC⟩ := by
            intro w hw
            rw [H.mem_neighborFinset]
            exact hno w (fun h => (Finset.mem_erase.mp hw).1 (Subtype.ext h))
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            H.card_neighborFinset_eq_degree, hVcard, hdb2] at hc
          omega
        obtain ⟨v, hvb, hnbv⟩ := hex_v
        let hbv' : (⟨b, hbC⟩ : (C1 : Set V)) ≠ v := fun h => hvb (congrArg Subtype.val h).symm
        let Hstar := addEdgeGraph H ⟨b, hbC⟩ v hbv'
        have htough_star := isOneTough_addEdgeGraph htough ⟨b, hbC⟩ v hbv'
        have hdeg_star := deg_ge_of_addEdgeGraph H ⟨b, hbC⟩ v hbv' hnbv
        have hmin3 : ∀ w : (C1 : Set V), 3 ≤ Hstar.degree w := fun w => by
          by_cases hwa : w.1 = a
          · have hw_eq : w = ⟨a, haC⟩ := Subtype.ext hwa
            exact (by rw [hw_eq]; exact hda : 3 ≤ H.degree w).trans (hdeg_star.1 w)
          · by_cases hwb : w.1 = b
            · have hw_eq : w = ⟨b, hbC⟩ := Subtype.ext hwb
              have h1 := hmin2 ⟨b, hbC⟩
              have h2 := hdeg_star.2.1
              change H.degree ⟨b, hbC⟩ + 1 ≤ Hstar.degree ⟨b, hbC⟩ at h2
              rw [hw_eq]; omega
            · exact (h3_out w hwa hwb).trans (hdeg_star.1 w)
        obtain ⟨C⟩ := hamCycle_of_oneTough_min3 Hstar htough_star (by omega) (by omega) hmin3
        exact hasHamPathFromNuCellA_of_hamStart hbA
          (hamFromStart_of_addEdge_cycleVec hbC v.2 hvb.symm (hFC1 ▸ C))
    · by_cases hdb : 3 ≤ H.degree ⟨b, hbC⟩
      · -- `deg_H a = 2`, `3 ≤ deg_H b`
        have hda2 : H.degree ⟨a, haC⟩ = 2 := by have := hmin2 ⟨a, haC⟩; omega
        have hex_v : ∃ v : (C1 : Set V), v.1 ≠ a ∧ ¬ G.Adj a v.1 := by
          by_contra hno; push Not at hno
          have hsub : Finset.univ.erase (⟨a, haC⟩ : (C1 : Set V)) ⊆ H.neighborFinset ⟨a, haC⟩ := by
            intro w hw
            rw [H.mem_neighborFinset]
            exact hno w (fun h => (Finset.mem_erase.mp hw).1 (Subtype.ext h))
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            H.card_neighborFinset_eq_degree, hVcard, hda2] at hc
          omega
        obtain ⟨v, hva, hnav⟩ := hex_v
        let hav' : (⟨a, haC⟩ : (C1 : Set V)) ≠ v := fun h => hva (congrArg Subtype.val h).symm
        let Hstar := addEdgeGraph H ⟨a, haC⟩ v hav'
        have htough_star := isOneTough_addEdgeGraph htough ⟨a, haC⟩ v hav'
        have hdeg_star := deg_ge_of_addEdgeGraph H ⟨a, haC⟩ v hav' hnav
        have hmin3 : ∀ w : (C1 : Set V), 3 ≤ Hstar.degree w := fun w => by
          by_cases hwb : w.1 = b
          · have hw_eq : w = ⟨b, hbC⟩ := Subtype.ext hwb
            exact (by rw [hw_eq]; exact hdb : 3 ≤ H.degree w).trans (hdeg_star.1 w)
          · by_cases hwa : w.1 = a
            · have hw_eq : w = ⟨a, haC⟩ := Subtype.ext hwa
              have h1 := hmin2 ⟨a, haC⟩
              have h2 := hdeg_star.2.1
              change H.degree ⟨a, haC⟩ + 1 ≤ Hstar.degree ⟨a, haC⟩ at h2
              rw [hw_eq]; omega
            · exact (h3_out w hwa hwb).trans (hdeg_star.1 w)
        obtain ⟨C⟩ := hamCycle_of_oneTough_min3 Hstar htough_star (by omega) (by omega) hmin3
        exact hasHamPathFromNuCellA_of_hamStart haA
          (hamFromStart_of_addEdge_cycleVec haC v.2 hva.symm (hFC1 ▸ C))
      · -- Both `deg_H a = 2` and `deg_H b = 2`, with `G.Adj a b`
        have hda2 : degC G C1 a = 2 := by
          have h1 := hdeg_eq ⟨a, haC⟩; have h2 := hmin2 ⟨a, haC⟩; rw [← h1]; omega
        have hdb2 : degC G C1 b = 2 := by
          have h1 := hdeg_eq ⟨b, hbC⟩; have h2 := hmin2 ⟨b, hbC⟩; rw [← h1]; omega
        have hb_mem_Na : b ∈ G.neighborFinset a ∩ C1 :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a b).mpr hnab, hbC⟩
        have ha_mem_Nb : a ∈ G.neighborFinset b ∩ C1 :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b a).mpr hnab.symm, haC⟩
        have hex_x : ((G.neighborFinset a ∩ C1).erase b).card = 1 := by
          rw [Finset.card_erase_of_mem hb_mem_Na]; change degC G C1 a - 1 = 1; omega
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hex_x
        have hx_mem : x ∈ (G.neighborFinset a ∩ C1).erase b := by rw [hx_eq]; simp
        obtain ⟨hxb, hx_inter⟩ := Finset.mem_erase.mp hx_mem
        obtain ⟨hxNa, hxC⟩ := Finset.mem_inter.mp hx_inter
        have hax : G.Adj a x := (G.mem_neighborFinset a x).mp hxNa
        have hxa : x ≠ a := hax.ne.symm
        have hex_y : ((G.neighborFinset b ∩ C1).erase a).card = 1 := by
          rw [Finset.card_erase_of_mem ha_mem_Nb]; change degC G C1 b - 1 = 1; omega
        obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hex_y
        have hy_mem : y ∈ (G.neighborFinset b ∩ C1).erase a := by rw [hy_eq]; simp
        obtain ⟨hya, hy_inter⟩ := Finset.mem_erase.mp hy_mem
        obtain ⟨hyNb, hyC⟩ := Finset.mem_inter.mp hy_inter
        have hby : G.Adj b y := (G.mem_neighborFinset b y).mp hyNb
        have hyb : y ≠ b := hby.ne.symm
        have ha_nbr : ∀ w ∈ C1, G.Adj a w → w = b ∨ w = x := fun w hwC haw => by
          by_cases hwb : w = b
          · exact Or.inl hwb
          · right
            have hw_mem : w ∈ (G.neighborFinset a ∩ C1).erase b :=
              Finset.mem_erase.mpr ⟨hwb, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a w).mpr haw, hwC⟩⟩
            rw [hx_eq] at hw_mem; simpa using hw_mem
        have hb_nbr : ∀ w ∈ C1, G.Adj b w → w = a ∨ w = y := fun w hwC hbw => by
          by_cases hwa : w = a
          · exact Or.inl hwa
          · right
            have hw_mem : w ∈ (G.neighborFinset b ∩ C1).erase a :=
              Finset.mem_erase.mpr ⟨hwa, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b w).mpr hbw, hwC⟩⟩
            rw [hy_eq] at hw_mem; simpa using hw_mem
        -- `x ≠ y` by `twoConnected_of_oneTough` on `⟨x, hxC⟩`
        have hxy : x ≠ y := by
          rintro rfl
          have hconn_minus_x := twoConnected_of_oneTough H htough (by omega) ⟨x, hxC⟩
          have hax_ne : (⟨a, haC⟩ : (C1 : Set V)) ≠ ⟨x, hxC⟩ := fun h => hxa (congrArg Subtype.val h).symm
          have hneq_C1 : ∃ w ∈ C1, w ≠ a ∧ w ≠ b ∧ w ≠ x := by
            by_contra hno; push Not at hno
            have hsub : C1 ⊆ {a, b, x} := fun w hw => by
              simp only [Finset.mem_insert, Finset.mem_singleton]
              by_cases hwa : w = a
              · exact Or.inl hwa
              · by_cases hwb : w = b
                · exact Or.inr (Or.inl hwb)
                · exact Or.inr (Or.inr (hno w hw hwa hwb))
            have hc := Finset.card_le_card hsub
            have hc3 : ({a, b, x} : Finset V).card ≤ 3 :=
              (Finset.card_insert_le _ _).trans (by exact Nat.succ_le_succ (Finset.card_insert_le _ _))
            omega
          obtain ⟨w, hwC, hwa, hwb, hwx⟩ := hneq_C1
          have hw_ne : (⟨w, hwC⟩ : (C1 : Set V)) ≠ ⟨x, hxC⟩ := fun h => hwx (congrArg Subtype.val h)
          obtain ⟨p⟩ := hconn_minus_x ⟨⟨a, haC⟩, hax_ne⟩ ⟨⟨w, hwC⟩, hw_ne⟩
          -- `a` can only reach `{a, b}` in `H - {x}`, contradicting reaching `w ∉ {a, b}`!
          have hinv : ∀ {u1 u2 : {v : (C1 : Set V) | v ≠ ⟨x, hxC⟩}},
              (u1.1.1 = a ∨ u1.1.1 = b) →
              (H.induce {v : (C1 : Set V) | v ≠ ⟨x, hxC⟩}).Walk u1 u2 →
              u2.1.1 = a ∨ u2.1.1 = b := by
            intro u1 u2 hu1 q
            induction q with
            | nil => exact hu1
            | @cons v1 v2 v3 hadj _ ih =>
              apply ih
              have hGadj : G.Adj v1.1.1 v2.1.1 := hadj
              have hv2x : v2.1.1 ≠ x := fun h => v2.2 (Subtype.ext h)
              rcases hu1 with h1 | h1
              · rw [h1] at hGadj
                rcases ha_nbr v2.1.1 v2.1.2 hGadj with h2 | h2
                · exact Or.inr h2
                · exact absurd h2 hv2x
              · rw [h1] at hGadj
                rcases hb_nbr v2.1.1 v2.1.2 hGadj with h2 | h2
                · exact Or.inl h2
                · exact absurd h2 hv2x
          rcases hinv (Or.inl rfl) p with h | h
          · exact hwa h
          · exact hwb h
        -- Now pass to `C2 = (C1.erase a).erase b` (7 vertices)!
        let C2 := (C1.erase a).erase b
        have hxC2 : x ∈ C2 := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hxC⟩⟩
        have hyC2 : y ∈ C2 := Finset.mem_erase.mpr ⟨hyb, Finset.mem_erase.mpr ⟨hya, hyC⟩⟩
        have hC2card : C2.card = 7 := by
          have hb_er : b ∈ C1.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbC⟩
          rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem haC, hC1card]
        have hFC2 : Fintype.card (C2 : Set V) = C2.card := Fintype.card_coe C2
        have hV2card : Fintype.card (C2 : Set V) = 7 := by simp [hC2card]
        let H2 := G.induce (C2 : Set V)
        have hC2_sub : C2 ⊆ C1 := fun v hv => (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2
        have hdeg2_ge : ∀ v : (C2 : Set V), 2 ≤ H2.degree v := fun v => by
          rw [induce_degree_eq_degC]
          have hvC1 := hC2_sub v.2
          have hv3 : 3 ≤ degC G C1 v.1 := by
            apply (resid_degC_bounds hres hvC1).2.2.1
            intro hvA; change v.1 ∈ A at hvA; rw [hAeq] at hvA
            rcases Finset.mem_insert.mp hvA with h | hvB
            · exact (Finset.mem_erase.mp (Finset.mem_erase.mp v.2).2).1 h
            · exact (Finset.mem_erase.mp v.2).1 (Finset.mem_singleton.mp hvB)
          have hnot_both : ¬ (G.Adj a v.1 ∧ G.Adj b v.1) := by
            rintro ⟨hav, hbv⟩
            rcases ha_nbr v.1 hvC1 hav with h | h
            · exact (Finset.mem_erase.mp v.2).1 h
            · rcases hb_nbr v.1 hvC1 hbv with hxa' | hxy'
              · exact (Finset.mem_erase.mp (Finset.mem_erase.mp v.2).2).1 hxa'
              · exact hxy (h.symm.trans hxy')
          have hsub1 : (G.neighborFinset v.1 ∩ C1).card ≤ (G.neighborFinset v.1 ∩ C2).card + 1 := by
            by_cases hva : G.Adj a v.1
            · have hnbv : ¬ G.Adj b v.1 := fun h => hnot_both ⟨hva, h⟩
              have heq : G.neighborFinset v.1 ∩ C1 ⊆ insert a (G.neighborFinset v.1 ∩ C2) := by
                intro t ht
                rcases Finset.mem_inter.mp ht with ⟨htN, htC⟩
                by_cases hta : t = a
                · rw [hta]; exact Finset.mem_insert_self a _
                · refine Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨htN, ?_⟩)
                  have htb : t ≠ b := fun h => hnbv (by rw [← h]; exact ((G.mem_neighborFinset v.1 t).mp htN).symm)
                  exact Finset.mem_erase.mpr ⟨htb, Finset.mem_erase.mpr ⟨hta, htC⟩⟩
              have hc := Finset.card_le_card heq
              have := (Finset.card_insert_le a (G.neighborFinset v.1 ∩ C2))
              omega
            · have heq : G.neighborFinset v.1 ∩ C1 ⊆ insert b (G.neighborFinset v.1 ∩ C2) := by
                intro t ht
                rcases Finset.mem_inter.mp ht with ⟨htN, htC⟩
                by_cases htb : t = b
                · rw [htb]; exact Finset.mem_insert_self b _
                · refine Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨htN, ?_⟩)
                  have hta : t ≠ a := fun h => hva (by rw [← h]; exact ((G.mem_neighborFinset v.1 t).mp htN).symm)
                  exact Finset.mem_erase.mpr ⟨htb, Finset.mem_erase.mpr ⟨hta, htC⟩⟩
              have hc := Finset.card_le_card heq
              have := (Finset.card_insert_le b (G.neighborFinset v.1 ∩ C2))
              omega
          change (G.neighborFinset v.1 ∩ C1).card ≤ _ + 1 at hsub1
          change 3 ≤ (G.neighborFinset v.1 ∩ C1).card at hv3
          change 2 ≤ (G.neighborFinset v.1 ∩ C2).card
          omega
        have hdeg2_other : ∀ v : (C2 : Set V), v.1 ≠ x → v.1 ≠ y → 3 ≤ H2.degree v := fun v hvx hvy => by
          rw [induce_degree_eq_degC]
          have hvC1 := hC2_sub v.2
          have hv3 : 3 ≤ degC G C1 v.1 := by
            apply (resid_degC_bounds hres hvC1).2.2.1
            intro hvA; change v.1 ∈ A at hvA; rw [hAeq] at hvA
            rcases Finset.mem_insert.mp hvA with h | hvB
            · exact (Finset.mem_erase.mp (Finset.mem_erase.mp v.2).2).1 h
            · exact (Finset.mem_erase.mp v.2).1 (Finset.mem_singleton.mp hvB)
          have hsub : G.neighborFinset v.1 ∩ C1 ⊆ G.neighborFinset v.1 ∩ C2 := by
            intro t ht
            rcases Finset.mem_inter.mp ht with ⟨htN, htC⟩
            have hvt := (G.mem_neighborFinset v.1 t).mp htN
            refine Finset.mem_inter.mpr ⟨htN, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, htC⟩⟩⟩
            · rintro rfl
              rcases hb_nbr v.1 hvC1 hvt.symm with h | h
              · exact (Finset.mem_erase.mp (Finset.mem_erase.mp v.2).2).1 h
              · exact hvy h
            · rintro rfl
              rcases ha_nbr v.1 hvC1 hvt.symm with h | h
              · exact (Finset.mem_erase.mp v.2).1 h
              · exact hvx h
          exact hv3.trans (Finset.card_le_card hsub)
        have htough2 := isOneTough_erase_two_addEdge haC hbC hab hxC2 hyC2 hxy htough ha_nbr hb_nbr
        -- Get `HamFromStart G C2 x ∨ HamFromStart G C2 y`!
        have hC2_ham : HamFromStart G C2 x ∨ HamFromStart G C2 y := by
          by_cases hnxy : ¬ G.Adj x y
          · let hxy' : (⟨x, hxC2⟩ : (C2 : Set V)) ≠ ⟨y, hyC2⟩ := fun h => hxy (congrArg Subtype.val h)
            let H2star := addEdgeGraph H2 ⟨x, hxC2⟩ ⟨y, hyC2⟩ hxy'
            have hdeg_s := deg_ge_of_addEdgeGraph H2 ⟨x, hxC2⟩ ⟨y, hyC2⟩ hxy' hnxy
            have hmin3 : ∀ v : (C2 : Set V), 3 ≤ H2star.degree v := fun v => by
              by_cases hvx : v.1 = x
              · have hv_eq : v = ⟨x, hxC2⟩ := Subtype.ext hvx
                have h1 := hdeg2_ge ⟨x, hxC2⟩; have h2 := hdeg_s.2.1
                change H2.degree ⟨x, hxC2⟩ + 1 ≤ H2star.degree ⟨x, hxC2⟩ at h2
                rw [hv_eq]; omega
              · by_cases hvy : v.1 = y
                · have hv_eq : v = ⟨y, hyC2⟩ := Subtype.ext hvy
                  have h1 := hdeg2_ge ⟨y, hyC2⟩; have h2 := hdeg_s.2.2
                  change H2.degree ⟨y, hyC2⟩ + 1 ≤ H2star.degree ⟨y, hyC2⟩ at h2
                  rw [hv_eq]; omega
                · exact (hdeg2_other v hvx hvy).trans (hdeg_s.1 v)
            obtain ⟨C⟩ := hamCycle_of_oneTough_min3 H2star htough2 (by omega) (by omega) hmin3
            exact Or.inl (hamFromStart_of_addEdge_cycleVec hxC2 hyC2 hxy (hFC2 ▸ C))
          · push Not at hnxy
            have htough_H2 : IsOneTough H2 := by
              -- `H2` has the exact same edges as `H2star` since `G.Adj x y`!
              intro S' hS'ne f hf
              obtain ⟨u', v', huv', hne'⟩ := htough2 S' hS'ne f hf
              rcases huv' with h | (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact ⟨u', v', h, hne'⟩
              · exact ⟨u', v', by show G.Adj u'.1.1 v'.1.1; rw [congrArg Subtype.val h1, congrArg Subtype.val h2]; exact hnxy, hne'⟩
              · exact ⟨u', v', by show G.Adj u'.1.1 v'.1.1; rw [congrArg Subtype.val h1, congrArg Subtype.val h2]; exact hnxy.symm, hne'⟩
            have hno22 : ∀ p q : (C2 : Set V), p ≠ q → ¬ H2.Adj p q → 3 ≤ H2.degree p ∨ 3 ≤ H2.degree q := by
              intro p q hpq hnpq
              by_cases hpx : p.1 = x
              · by_cases hqy : q.1 = y
                · exfalso; apply hnpq; show G.Adj p.1 q.1; rw [hpx, hqy]; exact hnxy
                · right; exact hdeg2_other q (fun h => hpq (Subtype.ext (hpx.trans h.symm))) hqy
              · by_cases hpy : p.1 = y
                · by_cases hqx : q.1 = x
                  · exfalso; apply hnpq; show G.Adj p.1 q.1; rw [hpy, hqx]; exact hnxy.symm
                  · right; exact hdeg2_other q hqx (fun h => hpq (Subtype.ext (hpy.trans h.symm)))
                · left; exact hdeg2_other p hpx hpy
            have hsigma3 : ∀ p q r : (C2 : Set V), p ≠ q → p ≠ r → q ≠ r →
                ¬ H2.Adj p q → ¬ H2.Adj p r → ¬ H2.Adj q r →
                8 ≤ H2.degree p + H2.degree q + H2.degree r := by
              intro p q r hpq hpr hqr hnpq hnpr hnqr
              have h1 := hdeg2_ge p; have h2 := hdeg2_ge q; have h3 := hdeg2_ge r
              rcases hno22 p q hpq hnpq with hp3 | hq3
              · rcases hno22 p r hpr hnpr with _ | hr3
                · rcases hno22 q r hqr hnqr with hq3 | hr3 <;> omega
                · omega
              · rcases hno22 p r hpr hnpr with hp3 | hr3 <;> omega
            rcases hamCycle_or_missDeg2_of_oneTough_sigma8 H2 htough_H2 (by omega) (by omega) hdeg2_ge hno22 hsigma3 with
              ⟨⟨C⟩⟩ | ⟨C, hmiss⟩
            · exact Or.inl (hamFromStart_of_cycleVec_induce hxC2 (hFC2 ▸ C))
            · have hx_or_y : ∃ w : (C2 : Set V), w ∉ C.verts ∧ (w.1 = x ∨ w.1 = y) := by
                have hex_w : ∃ w : (C2 : Set V), w ∉ C.verts := by
                  by_contra hall; push Not at hall
                  have hc := congrArg Finset.card (Finset.eq_univ_iff_forall.mpr hall)
                  rw [C.card_verts, Finset.card_univ, hV2card] at hc; omega
                obtain ⟨w, hw⟩ := hex_w
                have hw2 := hmiss w hw
                by_cases hwx : w.1 = x
                · exact ⟨w, hw, Or.inl hwx⟩
                · by_cases hwy : w.1 = y
                  · exact ⟨w, hw, Or.inr hwy⟩
                  · have := hdeg2_other w hwx hwy; omega
              obtain ⟨w, hwout, hwx | hwy⟩ := hx_or_y
              · have hdegw : 2 ≤ degC G C2 w.1 := by rw [← induce_degree_eq_degC]; exact hdeg2_ge w
                have hFC2_1 : Fintype.card (C2 : Set V) - 1 = C2.card - 1 := by rw [hFC2]
                have hw_ham := hamFromStart_of_miss_one_cycle w.2 hdegw hFC2_1 C hwout
                rw [hwx] at hw_ham; exact Or.inl hw_ham
              · have hdegw : 2 ≤ degC G C2 w.1 := by rw [← induce_degree_eq_degC]; exact hdeg2_ge w
                have hFC2_1 : Fintype.card (C2 : Set V) - 1 = C2.card - 1 := by rw [hFC2]
                have hw_ham := hamFromStart_of_miss_one_cycle w.2 hdegw hFC2_1 C hwout
                rw [hwy] at hw_ham; exact Or.inr hw_ham
        rcases hC2_ham with hHx | hHy
        · -- Prepend `a` then `b`: `b - a - x - ...`
          have ha_er : a ∈ C1.erase b := Finset.mem_erase.mpr ⟨hab, haC⟩
          have hC1b_card : 2 ≤ (C1.erase b).card := by
            rw [Finset.card_erase_of_mem hbC, hC1card]; omega
          have h_er_eq : (C1.erase b).erase a = C2 := by
            ext v; simp only [C2, Finset.mem_erase]; tauto
          have hHx' : HamFromStart G ((C1.erase b).erase a) x := by
            rw [h_er_eq]; exact hHx
          have hHa : HamFromStart G (C1.erase b) a :=
            hamFromStart_prepend_gen (C1.erase b) a x hC1b_card ha_er hax hHx'
          have hHb : HamFromStart G C1 b :=
            hamFromStart_prepend_gen C1 b a (by omega) hbC hnab.symm hHa
          exact hasHamPathFromNuCellA_of_hamStart hbA hHb
        · -- Prepend `b` then `a`: `a - b - y - ...`
          have hb_er : b ∈ C1.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbC⟩
          have hC1a_card : 2 ≤ (C1.erase a).card := by
            rw [Finset.card_erase_of_mem haC, hC1card]; omega
          have hHb : HamFromStart G (C1.erase a) b :=
            hamFromStart_prepend_gen (C1.erase a) b y hC1a_card hb_er hby hHy
          have hHa : HamFromStart G C1 a :=
            hamFromStart_prepend_gen C1 a b (by omega) haC hnab hHb
          exact hasHamPathFromNuCellA_of_hamStart haA hHa

/-! ## 6. `H10L` (`n = 10`, `|C1| = 8`): `IsOneTough` branch -/

omit [Fintype V] in
lemma not_oneTough_of_two_isolated {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (u₁ u₂ u₃ : W) (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (S : Finset W) (hScard : S.card = 2)
    (hu₁ : u₁ ∉ S) (hu₂ : u₂ ∉ S) (hu₃ : u₃ ∉ S)
    (hN₁ : ∀ w : W, H.Adj u₁ w → w ∈ S)
    (hN₂ : ∀ w : W, H.Adj u₂ w → w ∈ S) :
    ¬ IsOneTough H := by
  intro htough
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  let f : {w : W // w ∉ S} → Fin (S.card + 1) := fun w =>
    if w.1 = u₁ then ⟨0, by omega⟩
    else if w.1 = u₂ then ⟨1, by omega⟩
    else ⟨2, by omega⟩
  have hsurj : Function.Surjective f := fun k => by
    have hk := k.2
    rcases (by omega : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2) with h | h | h
    · exact ⟨⟨u₁, hu₁⟩, Fin.ext (by simp [f, h])⟩
    · exact ⟨⟨u₂, hu₂⟩, Fin.ext (by simp [f, h12.symm, h])⟩
    · exact ⟨⟨u₃, hu₃⟩, Fin.ext (by simp [f, h13.symm, h23.symm, h])⟩
  obtain ⟨x, y, hxy, hfne⟩ := htough S hSne f hsurj
  by_cases hx1 : x.1 = u₁
  · have hyS := hN₁ y.1 (hx1 ▸ hxy)
    exact y.2 hyS
  · by_cases hx2 : x.1 = u₂
    · have hyS := hN₂ y.1 (hx2 ▸ hxy)
      exact y.2 hyS
    · by_cases hy1 : y.1 = u₁
      · have hxS := hN₁ x.1 (hy1 ▸ hxy.symm)
        exact x.2 hxS
      · by_cases hy2 : y.1 = u₂
        · have hxS := hN₂ x.1 (hy2 ▸ hxy.symm)
          exact x.2 hxS
        · apply hfne; apply Fin.ext; simp [f, hx1, hx2, hy1, hy2]

omit [Fintype V] in
lemma not_oneTough_of_three_isolated {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (u₁ u₂ u₃ u₄ : W)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h14 : u₁ ≠ u₄)
    (h23 : u₂ ≠ u₃) (h24 : u₂ ≠ u₄) (h34 : u₃ ≠ u₄)
    (S : Finset W) (hScard : S.card = 3)
    (hu₁ : u₁ ∉ S) (hu₂ : u₂ ∉ S) (hu₃ : u₃ ∉ S) (hu₄ : u₄ ∉ S)
    (hN₁ : ∀ w : W, H.Adj u₁ w → w ∈ S)
    (hN₂ : ∀ w : W, H.Adj u₂ w → w ∈ S)
    (hN₃ : ∀ w : W, H.Adj u₃ w → w ∈ S) :
    ¬ IsOneTough H := by
  intro htough
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  let f : {w : W // w ∉ S} → Fin (S.card + 1) := fun w =>
    if w.1 = u₁ then ⟨0, by omega⟩
    else if w.1 = u₂ then ⟨1, by omega⟩
    else if w.1 = u₃ then ⟨2, by omega⟩
    else ⟨3, by omega⟩
  have hsurj : Function.Surjective f := fun k => by
    have hk := k.2
    rcases (by omega : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3) with h | h | h | h
    · exact ⟨⟨u₁, hu₁⟩, Fin.ext (by simp [f, h])⟩
    · exact ⟨⟨u₂, hu₂⟩, Fin.ext (by simp [f, h12.symm, h])⟩
    · exact ⟨⟨u₃, hu₃⟩, Fin.ext (by simp [f, h13.symm, h23.symm, h])⟩
    · exact ⟨⟨u₄, hu₄⟩, Fin.ext (by simp [f, h14.symm, h24.symm, h34.symm, h])⟩
  obtain ⟨x, y, hxy, hfne⟩ := htough S hSne f hsurj
  by_cases hx1 : x.1 = u₁
  · exact y.2 (hN₁ y.1 (hx1 ▸ hxy))
  · by_cases hx2 : x.1 = u₂
    · exact y.2 (hN₂ y.1 (hx2 ▸ hxy))
    · by_cases hx3 : x.1 = u₃
      · exact y.2 (hN₃ y.1 (hx3 ▸ hxy))
      · by_cases hy1 : y.1 = u₁
        · exact x.2 (hN₁ x.1 (hy1 ▸ hxy.symm))
        · by_cases hy2 : y.1 = u₂
          · exact x.2 (hN₂ x.1 (hy2 ▸ hxy.symm))
          · by_cases hy3 : y.1 = u₃
            · exact x.2 (hN₃ x.1 (hy3 ▸ hxy.symm))
            · apply hfne; apply Fin.ext; simp [f, hx1, hx2, hx3, hy1, hy2, hy3]

lemma hamStart_or_path_of_addEdge_miss_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {C1 : Finset V} {x y c : V} (hxC : x ∈ C1) (hyC : y ∈ C1) (hcC : c ∈ C1)
    (hxy : x ≠ y) (_hxc : x ≠ c) (_hyc : y ≠ c) (hdegc : 2 ≤ degC G C1 c)
    {k : ℕ} (hk : k = C1.card - 1) (hk3 : 3 ≤ k)
    (C : CycleVec (addEdgeGraph (G.induce (C1 : Set V)) ⟨x, hxC⟩ ⟨y, hyC⟩
      (fun h => hxy (congrArg Subtype.val h))) k)
    (hcout : (⟨c, hcC⟩ : (C1 : Set V)) ∉ C.verts) :
    HamFromStart G C1 c ∨
      ∃ P : PathVec G (k - 1), P.f 0 = x ∧ P.f ⟨k - 1, by omega⟩ = y ∧
        (∀ i, P.f i ∈ C1.erase c) ∧ (∀ v ∈ C1.erase c, ∃ i, P.f i = v) := by
  let H := G.induce (C1 : Set V)
  let hxy' : (⟨x, hxC⟩ : (C1 : Set V)) ≠ ⟨y, hyC⟩ := fun h => hxy (congrArg Subtype.val h)
  let Hstar := addEdgeGraph H ⟨x, hxC⟩ ⟨y, hyC⟩ hxy'
  by_cases hall : ∀ i : Fin k, H.Adj (C.f i) (C.f (nextIdx i))
  · left
    exact hamFromStart_of_miss_one_cycle hcC hdegc hk { hm := C.hm, f := C.f, inj := C.inj, adj := hall } hcout
  · right
    push Not at hall
    obtain ⟨r, hr⟩ := hall
    have hxy_r : (C.f r = ⟨x, hxC⟩ ∧ C.f (nextIdx r) = ⟨y, hyC⟩) ∨
        (C.f r = ⟨y, hyC⟩ ∧ C.f (nextIdx r) = ⟨x, hxC⟩) := by
      rcases C.adj r with h | h
      · exact absurd h hr
      · exact h
    let Cr := C.rotate (nextIdx r)
    have hCr_last : Cr.f ⟨k - 1, by omega⟩ = C.f r := by
      dsimp [Cr, CycleVec.rotate, nextIdx]
      congr 1; apply Fin.ext; dsimp
      rw [Nat.mod_add_mod]
      have : r.1 + 1 + (k - 1) = r.1 + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
    have hCr_zero : Cr.f ⟨0, by omega⟩ = C.f (nextIdx r) := by
      dsimp [Cr, CycleVec.rotate]
      congr 1; apply Fin.ext; dsimp
      exact Nat.mod_eq_of_lt (nextIdx r).2
    have hCr_step : ∀ i : Fin (k - 1),
        H.Adj (Cr.f ⟨i.1, by omega⟩) (Cr.f ⟨i.1 + 1, by omega⟩) := by
      intro i
      have hi_lt : i.1 < k - 1 := i.isLt
      have hadj_Cr := Cr.adj ⟨i.1, by omega⟩
      have hmod : (i.1 + 1) % k = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hnxt2 : (⟨((⟨i.1, by omega⟩ : Fin k).1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
          ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp; exact hmod)
      change Hstar.Adj (Cr.f ⟨i.1, by omega⟩) (Cr.f ⟨((⟨i.1, by omega⟩ : Fin k).1 + 1) % k, _⟩) at hadj_Cr
      rw [hnxt2] at hadj_Cr
      rcases hadj_Cr with h | (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h
      · exfalso
        rcases hxy_r with ⟨hr1, _⟩ | ⟨hr1, hr2⟩
        · have ha : Cr.f ⟨i.1, by omega⟩ = C.f r := h1.trans hr1.symm
          have hL : i.1 = k - 1 := congrArg Fin.val (Cr.inj (ha.trans hCr_last.symm))
          omega
        · have h0 : i.1 = 0 := congrArg Fin.val (Cr.inj ((h1.trans hr2.symm).trans hCr_zero.symm))
          have hL : i.1 + 1 = k - 1 := congrArg Fin.val (Cr.inj ((h2.trans hr1.symm).trans hCr_last.symm))
          omega
      · exfalso
        rcases hxy_r with ⟨hr1, hr2⟩ | ⟨hr1, _⟩
        · have h0 : i.1 = 0 := congrArg Fin.val (Cr.inj ((h1.trans hr2.symm).trans hCr_zero.symm))
          have hL : i.1 + 1 = k - 1 := congrArg Fin.val (Cr.inj ((h2.trans hr1.symm).trans hCr_last.symm))
          omega
        · have hL : i.1 = k - 1 := congrArg Fin.val (Cr.inj ((h1.trans hr1.symm).trans hCr_last.symm))
          omega
    have hCr_verts : Cr.verts = (Finset.univ.erase (⟨c, hcC⟩ : (C1 : Set V))) := by
      have hsub : Cr.verts ⊆ Finset.univ.erase (⟨c, hcC⟩ : (C1 : Set V)) := by
        intro v hv
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ v⟩
        intro hvc
        apply hcout
        have hv1 : v ∈ Set.range Cr.f := Cr.mem_verts.mp hv
        rw [C.rotate_range (nextIdx r)] at hv1
        rw [← hvc]
        exact C.mem_verts.mpr hv1
      have hFC : Fintype.card (C1 : Set V) = C1.card := Fintype.card_coe C1
      have hcard_eq : Cr.verts.card = (Finset.univ.erase (⟨c, hcC⟩ : (C1 : Set V))).card := by
        rw [Cr.card_verts, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hFC, hk]
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq])
    have hCr_mem_erase : ∀ j : Fin k, (Cr.f j).1 ∈ C1.erase c := fun j => by
      have h1 : Cr.f j ∈ Cr.verts := Cr.mem_verts.mpr ⟨j, rfl⟩
      rw [hCr_verts] at h1
      exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp h1).1 (Subtype.ext h), (Cr.f j).2⟩
    rcases hxy_r with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
    · let P : PathVec G (k - 1) :=
        { f := fun i => (Cr.f ⟨k - 1 - i.1, by omega⟩).1
          inj := fun i j hij => by
            have h := congrArg Fin.val (Cr.inj (Subtype.ext hij))
            dsimp at h; exact Fin.ext (by omega)
          adj := fun i => by
            have hadj := hCr_step ⟨k - 2 - i.1, by omega⟩
            have h1 : (⟨k - 2 - i.1, by omega⟩ : Fin k) = ⟨k - 1 - i.succ.1, by omega⟩ := Fin.ext (by dsimp; omega)
            have h2 : (⟨k - 2 - i.1 + 1, by omega⟩ : Fin k) = ⟨k - 1 - i.1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h1, h2] at hadj
            exact ((SimpleGraph.induce_adj).mp hadj).symm }
      refine ⟨P, ?_, ?_, fun i => hCr_mem_erase _, fun v hv => ?_⟩
      · show (Cr.f ⟨k - 1 - 0, by omega⟩).1 = x
        have hidx : (⟨k - 1 - 0, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := rfl
        rw [hidx, hCr_last, hr1]
      · show (Cr.f ⟨k - 1 - (k - 1), by omega⟩).1 = y
        have hidx : (⟨k - 1 - (k - 1), by omega⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx, hCr_zero, hr2]
      · obtain ⟨hvc, hvC⟩ := Finset.mem_erase.mp hv
        have hv_mem : (⟨v, hvC⟩ : (C1 : Set V)) ∈ Cr.verts := by
          rw [hCr_verts]; exact Finset.mem_erase.mpr ⟨fun h => hvc (congrArg Subtype.val h), Finset.mem_univ _⟩
        obtain ⟨j, hj⟩ := Cr.mem_verts.mp hv_mem
        refine ⟨⟨k - 1 - j.1, by omega⟩, ?_⟩
        have hidx : (⟨k - 1 - (k - 1 - j.1), by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
        show (Cr.f _).1 = v; rw [hidx]; exact congrArg Subtype.val hj
    · let P : PathVec G (k - 1) :=
        { f := fun i => (Cr.f ⟨i.1, by omega⟩).1
          inj := fun i j hij => by
            have h := congrArg Fin.val (Cr.inj (Subtype.ext hij))
            dsimp at h; exact Fin.ext h
          adj := fun i => by
            have hadj := hCr_step i
            have h1 : (⟨i.1 + 1, by omega⟩ : Fin k) = ⟨i.succ.1, by omega⟩ := Fin.ext rfl
            rw [h1] at hadj
            exact (SimpleGraph.induce_adj).mp hadj }
      refine ⟨P, ?_, ?_, fun i => hCr_mem_erase _, fun v hv => ?_⟩
      · show (Cr.f ⟨0, by omega⟩).1 = x; rw [hCr_zero, hr2]
      · show (Cr.f ⟨k - 1, by omega⟩).1 = y; rw [hCr_last, hr1]
      · obtain ⟨hvc, hvC⟩ := Finset.mem_erase.mp hv
        have hv_mem : (⟨v, hvC⟩ : (C1 : Set V)) ∈ Cr.verts := by
          rw [hCr_verts]; exact Finset.mem_erase.mpr ⟨fun h => hvc (congrArg Subtype.val h), Finset.mem_univ _⟩
        obtain ⟨j, hj⟩ := Cr.mem_verts.mp hv_mem
        exact ⟨⟨j.1, by omega⟩, congrArg Subtype.val hj⟩

private def skelAdjBool (i j kx ky : Fin 7) (u v : Fin 8) : Bool :=
  (u.1 < 7 && v.1 < 7 && (u.1 + 1 == v.1 || v.1 + 1 == u.1)) ||
  (u.1 == 0 && v.1 == kx.1) || (v.1 == 0 && u.1 == kx.1) ||
  (u.1 == 6 && v.1 == ky.1) || (v.1 == 6 && u.1 == ky.1) ||
  (u.1 == 7 && (v.1 == i.1 || v.1 == j.1)) ||
  (v.1 == 7 && (u.1 == i.1 || u.1 == j.1))

private def canonPaths8 : List (List (Fin 8)) :=
  [ [0, 1, 2, 3, 4, 6, 5, 7],
    [6, 5, 4, 3, 2, 0, 1, 7],
    [0, 1, 6, 5, 4, 3, 2, 7],
    [0, 1, 2, 3, 6, 5, 4, 7],
    [0, 1, 2, 6, 5, 4, 3, 7],
    [6, 5, 0, 1, 2, 3, 4, 7],
    [6, 5, 4, 0, 1, 2, 3, 7],
    [0, 1, 2, 7, 5, 4, 3, 6],
    [0, 1, 7, 5, 4, 3, 2, 6],
    [0, 3, 2, 1, 7, 4, 5, 6],
    [6, 5, 4, 3, 0, 1, 2, 7],
    [0, 4, 3, 2, 1, 7, 5, 6],
    [0, 1, 7, 4, 3, 2, 6, 5],
    [0, 2, 1, 6, 5, 4, 3, 7],
    [0, 5, 6, 4, 3, 2, 1, 7],
    [6, 5, 7, 2, 1, 0, 4, 3] ]

private def validSkelPath (i j kx ky : Fin 7) (p : List (Fin 8)) : Bool :=
  p.length == 8 && p.Nodup && (p.headD 0 == 0 || p.headD 0 == 6) &&
  (List.finRange 7).all (fun t => skelAdjBool i j kx ky (p[t.1]!) (p[t.1 + 1]!))

private def isSkelCut2 (i j kx ky : Fin 7) (s1 s2 : Nat) : Bool :=
  let hit0 := (1 == s1 || 1 == s2) && (kx.1 == s1 || kx.1 == s2)
  let hit6 := (5 == s1 || 5 == s2) && (ky.1 == s1 || ky.1 == s2)
  let hit7 := (i.1 == s1 || i.1 == s2) && (j.1 == s1 || j.1 == s2)
  (hit0 && hit6) || (hit0 && hit7) || (hit6 && hit7)

private def isSkelCut3 (i j kx ky : Fin 7) : Bool :=
  (kx.1 == 1 || kx.1 == 3 || kx.1 == 5) &&
  (ky.1 == 1 || ky.1 == 3 || ky.1 == 5) &&
  (i.1 == 1 || i.1 == 3 || i.1 == 5) &&
  (j.1 == 1 || j.1 == 3 || j.1 == 5)

private def checkSkel96 (i j kx ky : Fin 7) : Bool :=
  !(1 ≤ i.1 && i.1 + 2 ≤ j.1 && j.1 ≤ 5 && 2 ≤ kx.1 && kx.1 ≤ 5 && 1 ≤ ky.1 && ky.1 ≤ 4) ||
  canonPaths8.any (validSkelPath i j kx ky) ||
  (i.1 == 2 && j.1 == 4 && (kx.1 == 2 || kx.1 == 4) && (ky.1 == 2 || ky.1 == 4)) ||
  [(1, 3), (1, 4), (1, 5), (2, 5), (3, 5)].any (fun (s1, s2) => isSkelCut2 i j kx ky s1 s2) ||
  isSkelCut3 i j kx ky

private lemma checkSkel96_all : ∀ i j kx ky : Fin 7, checkSkel96 i j kx ky = true := by
  decide

private lemma checkSkel96_spec (i j kx ky : Fin 7)
    (hi1 : 1 ≤ i.1) (hij2 : i.1 + 2 ≤ j.1) (hj5 : j.1 ≤ 5)
    (hkx2 : 2 ≤ kx.1) (hkx5 : kx.1 ≤ 5) (hky1 : 1 ≤ ky.1) (hky4 : ky.1 ≤ 4) :
    (∃ p ∈ canonPaths8, validSkelPath i j kx ky p = true) ∨
    (i.1 = 2 ∧ j.1 = 4 ∧ (kx.1 = 2 ∨ kx.1 = 4) ∧ (ky.1 = 2 ∨ ky.1 = 4)) ∨
    (∃ pair ∈ [(1, 3), (1, 4), (1, 5), (2, 5), (3, 5)], isSkelCut2 i j kx ky pair.1 pair.2 = true) ∨
    isSkelCut3 i j kx ky = true := by
  have hcov := checkSkel96_all i j kx ky
  dsimp [checkSkel96] at hcov
  have hcond : (1 ≤ i.1 && i.1 + 2 ≤ j.1 && j.1 ≤ 5 && 2 ≤ kx.1 && kx.1 ≤ 5 && 1 ≤ ky.1 && ky.1 ≤ 4) = true := by
    simp [hi1, hij2, hj5, hkx2, hkx5, hky1, hky4]
  rw [hcond] at hcov
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at hcov
  rcases hcov with ((h1 | h2) | h3) | h4
  · exact Or.inl (List.any_eq_true.mp h1)
  · exact Or.inr (Or.inl ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩)
  · rcases h3 with h | h | h | h | h | h
    · exact Or.inr (Or.inr (Or.inl ⟨(1, 3), by simp, h⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨(1, 4), by simp, h⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨(1, 5), by simp, h⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨(2, 5), by simp, h⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨(3, 5), by simp, h⟩))
    · exact absurd h (by decide)
  · exact Or.inr (Or.inr (Or.inr h4))

private lemma canonPaths8_good :
    ∀ p ∈ canonPaths8, p.length = 8 ∧ p.Nodup ∧ (p.headD 0 = 0 ∨ p.headD 0 = 6) := by
  decide

lemma h10_eight_threeDeg2_of_path {G : SimpleGraph V} [DecidableRel G.Adj]
    {C1 : Finset V} {u x y c : V}
    (hxA : x ∈ G.neighborFinset u ∩ C1) (hyA : y ∈ G.neighborFinset u ∩ C1)
    (hcA : c ∈ G.neighborFinset u ∩ C1)
    (hxC : x ∈ C1) (hyC : y ∈ C1) (hcC : c ∈ C1)
    (hxy : x ≠ y) (hxc : x ≠ c) (hyc : y ≠ c) (hC1card : C1.card = 8)
    (htough : IsOneTough (G.induce (C1 : Set V)))
    (hdex : degC G C1 x = 2) (hdey : degC G C1 y = 2) (hdec : degC G C1 c = 2)
    (hother : ∀ v ∈ C1, v ≠ x → v ≠ y → v ≠ c → 3 ≤ degC G C1 v)
    (P : PathVec G 6) (hP0 : P.f 0 = x) (hP6 : P.f 6 = y)
    (hPsub : ∀ i : Fin 7, P.f i ∈ C1.erase c)
    (hPsurj : ∀ v ∈ C1.erase c, ∃ i : Fin 7, P.f i = v) :
    HasHamPathFromNuCellA G C1 u := by
  have hc_notP : c ∉ Set.range P.f := by
    rintro ⟨i, hi⟩
    have := hPsub i
    rw [hi] at this
    exact (Finset.mem_erase.mp this).1 rfl
  -- Check if `c` is adjacent to `x` or `y`:
  by_cases hcx : G.Adj c x
  · obtain ⟨Q, hQ0, hQrange⟩ := pathVec_prepend P hc_notP (hP0 ▸ hcx)
    refine hasHamPathFromNuCellA_of_hamStart hcA ⟨pathVecCongr (by omega) Q, fun t => ?_, fun v hv => ?_, ?_⟩
    · show Q.f ⟨t.1, by omega⟩ ∈ C1
      have hm : Q.f ⟨t.1, by omega⟩ ∈ Set.range Q.f := ⟨⟨t.1, by omega⟩, rfl⟩
      rw [hQrange] at hm
      rcases Set.mem_insert_iff.mp hm with h | ⟨j, hj⟩
      · rwa [h]
      · rw [← hj]; exact (Finset.mem_erase.mp (hPsub j)).2
    · by_cases hvc : v = c
      · have hm : v ∈ Set.range Q.f := by rw [hQrange, hvc]; exact Set.mem_insert _ _
        obtain ⟨j, hj⟩ := hm; exact ⟨⟨j.1, by omega⟩, hj⟩
      · obtain ⟨j, hj⟩ := hPsurj v (Finset.mem_erase.mpr ⟨hvc, hv⟩)
        have hm : v ∈ Set.range Q.f := by rw [hQrange]; exact Set.mem_insert_of_mem _ ⟨j, hj⟩
        obtain ⟨t, ht⟩ := hm; exact ⟨⟨t.1, by omega⟩, ht⟩
    · simpa [pathVecCongr] using hQ0
  · by_cases hcy : G.Adj c y
    · have hc_notPrev : c ∉ Set.range P.reverse.f := by
        intro ⟨i, hi⟩; apply hc_notP; exact ⟨i.rev, by simpa [PathVec.reverse] using hi⟩
      obtain ⟨Q, hQ0, hQrange⟩ := pathVec_prepend P.reverse hc_notPrev
        (by simpa [PathVec.reverse] using hP6 ▸ hcy)
      refine hasHamPathFromNuCellA_of_hamStart hcA ⟨pathVecCongr (by omega) Q, fun t => ?_, fun v hv => ?_, ?_⟩
      · show Q.f ⟨t.1, by omega⟩ ∈ C1
        have hm : Q.f ⟨t.1, by omega⟩ ∈ Set.range Q.f := ⟨⟨t.1, by omega⟩, rfl⟩
        rw [hQrange] at hm
        rcases Set.mem_insert_iff.mp hm with h | ⟨j, hj⟩
        · rwa [h]
        · rw [← hj]; exact (Finset.mem_erase.mp (hPsub j.rev)).2
      · by_cases hvc : v = c
        · have hm : v ∈ Set.range Q.f := by rw [hQrange, hvc]; exact Set.mem_insert _ _
          obtain ⟨j, hj⟩ := hm; exact ⟨⟨j.1, by omega⟩, hj⟩
        · obtain ⟨j, hj⟩ := hPsurj v (Finset.mem_erase.mpr ⟨hvc, hv⟩)
          have hm : v ∈ Set.range Q.f := by
            rw [hQrange]; exact Set.mem_insert_of_mem _ ⟨j.rev, by simpa [PathVec.reverse] using hj⟩
          obtain ⟨t, ht⟩ := hm; exact ⟨⟨t.1, by omega⟩, ht⟩
      · simpa [pathVecCongr] using hQ0
    · -- All neighbors of `c` in `C1` lie in `{P.f 1, ..., P.f 5}`:
      have hNc_sub : G.neighborFinset c ∩ C1 ⊆ (Finset.univ.filter (fun t : Fin 7 => 1 ≤ t.1 ∧ t.1 ≤ 5 ∧ G.Adj c (P.f t))).image P.f := by
        intro w hw
        obtain ⟨hwN, hwC⟩ := Finset.mem_inter.mp hw
        have hwc : w ≠ c := ((G.mem_neighborFinset c w).mp hwN).ne.symm
        obtain ⟨t, rfl⟩ := hPsurj w (Finset.mem_erase.mpr ⟨hwc, hwC⟩)
        refine Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, (G.mem_neighborFinset c _).mp hwN⟩, rfl⟩
        · by_contra h0; have : t = 0 := Fin.ext (by omega)
          rw [this, hP0] at hwN; exact hcx ((G.mem_neighborFinset c x).mp hwN)
        · by_contra h6; have : t = 6 := Fin.ext (by omega)
          rw [this, hP6] at hwN; exact hcy ((G.mem_neighborFinset c y).mp hwN)
      have hNc_card2 : 2 ≤ (Finset.univ.filter (fun t : Fin 7 => 1 ≤ t.1 ∧ t.1 ≤ 5 ∧ G.Adj c (P.f t))).card := by
        have hc1 := Finset.card_le_card hNc_sub
        have hc2 := Finset.card_image_of_injective
          (Finset.univ.filter (fun t : Fin 7 => 1 ≤ t.1 ∧ t.1 ≤ 5 ∧ G.Adj c (P.f t))) P.inj
        change degC G C1 c ≤ _ at hc1
        omega
      obtain ⟨i₀, hi₀, j₀, hj₀, hij_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter (fun t : Fin 7 => 1 ≤ t.1 ∧ t.1 ≤ 5 ∧ G.Adj c (P.f t))).card)
      rcases Finset.mem_filter.mp hi₀ with ⟨_, hi₀1, hi₀5, hci₀⟩
      rcases Finset.mem_filter.mp hj₀ with ⟨_, hj₀1, hj₀5, hcj₀⟩
      have hex_ord : ∃ i j : Fin 7, 1 ≤ i.1 ∧ i.1 < j.1 ∧ j.1 ≤ 5 ∧ G.Adj c (P.f i) ∧ G.Adj c (P.f j) := by
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with h | h
        · exact ⟨i₀, j₀, hi₀1, h, hj₀5, hci₀, hcj₀⟩
        · exact ⟨j₀, i₀, hj₀1, h, hi₀5, hcj₀, hci₀⟩
      obtain ⟨i, j, hi1, hij_lt, hj5, hci, hcj⟩ := hex_ord
      have hij_ne : i ≠ j := Fin.ne_of_val_ne (by omega)
      have hi5 : i.1 ≤ 5 := by omega
      have hj1 : 1 ≤ j.1 := by omega
      -- If `j.1 = i.1 + 1`, splice `c` between `P.f i` and `P.f j`!
      by_cases hij_consec : j.1 = i.1 + 1
      · let g : Fin 8 → V := fun t =>
          if ht1 : t.1 ≤ i.1 then P.f ⟨t.1, by omega⟩
          else if ht2 : t.1 = i.1 + 1 then c
          else P.f ⟨t.1 - 1, by omega⟩
        have hginj : Function.Injective g := fun a b hab => by
          dsimp [g] at hab
          split_ifs at hab with ha1 hb1 hb2 ha2 hb3 hb4
          · have h1 := congrArg Fin.val (P.inj hab); dsimp at h1; exact Fin.ext h1
          · exact absurd hab (fun h => hc_notP ⟨_, h⟩)
          · have h1 := congrArg Fin.val (P.inj hab); dsimp at h1; omega
          · exact absurd hab.symm (fun h => hc_notP ⟨_, h⟩)
          · exact Fin.ext (by omega)
          · exact absurd hab.symm (fun h => hc_notP ⟨_, h⟩)
          · have h1 := congrArg Fin.val (P.inj hab); dsimp at h1; omega
          · exact absurd hab (fun h => hc_notP ⟨_, h⟩)
          · have h1 := congrArg Fin.val (P.inj hab); dsimp at h1; omega
        have hg_lt : ∀ (t : Fin 8) (_ht : t.1 ≤ i.1), g t = P.f ⟨t.1, by omega⟩ := fun t ht => by
          dsimp [g]; exact dif_pos ht
        have hg_eq : ∀ (t : Fin 8) (_ht : t.1 = i.1 + 1), g t = c := fun t ht => by
          dsimp [g]; rw [dif_neg (by omega), if_pos ht]
        have hg_gt : ∀ (t : Fin 8) (_ht : i.1 + 1 < t.1), g t = P.f ⟨t.1 - 1, by omega⟩ := fun t ht => by
          dsimp [g]; rw [dif_neg (by omega), if_neg (by omega)]
        have hgadj : ∀ t : Fin 7, G.Adj (g ⟨t.1, by omega⟩) (g ⟨t.1 + 1, by omega⟩) := fun t => by
          by_cases hti : t.1 < i.1
          · rw [hg_lt ⟨t.1, by omega⟩ (by dsimp; omega), hg_lt ⟨t.1 + 1, by omega⟩ (by dsimp; omega)]
            convert P.adj ⟨t.1, by omega⟩ using 2 <;> apply Fin.ext <;> dsimp <;> omega
          · by_cases hteq : t.1 = i.1
            · rw [hg_lt ⟨t.1, by omega⟩ (by dsimp; omega), hg_eq ⟨t.1 + 1, by omega⟩ (by dsimp; omega)]
              have hti' : (⟨t.1, by omega⟩ : Fin 7) = i := Fin.ext hteq
              rw [hti']; exact hci.symm
            · by_cases hti1 : t.1 = i.1 + 1
              · rw [hg_eq ⟨t.1, by omega⟩ (by dsimp; omega), hg_gt ⟨t.1 + 1, by omega⟩ (by dsimp; omega)]
                have htj : (⟨t.1 + 1 - 1, by omega⟩ : Fin 7) = j := Fin.ext (by dsimp; omega)
                rw [htj]; exact hcj
              · rw [hg_gt ⟨t.1, by omega⟩ (by dsimp; omega), hg_gt ⟨t.1 + 1, by omega⟩ (by dsimp; omega)]
                convert P.adj ⟨t.1 - 1, by omega⟩ using 2 <;> apply Fin.ext <;> dsimp <;> omega
        let Q : PathVec G 7 := ⟨g, hginj, hgadj⟩
        have hQmem : ∀ t : Fin 8, Q.f t ∈ C1 := fun t => by
          dsimp [Q, g]; split_ifs
          · exact (Finset.mem_erase.mp (hPsub _)).2
          · exact hcC
          · exact (Finset.mem_erase.mp (hPsub _)).2
        refine hasHamPathFromNuCellA_of_hamStart hxA ⟨pathVecCongr (by omega) Q, fun t => hQmem _, fun v hv => ?_, ?_⟩
        · by_cases hvc : v = c
          · refine ⟨⟨i.1 + 1, by omega⟩, ?_⟩
            show g ⟨i.1 + 1, by omega⟩ = v
            simp [g, show ¬ (i.1 + 1 ≤ i.1) by omega, hvc]
          · obtain ⟨t, rfl⟩ := hPsurj v (Finset.mem_erase.mpr ⟨hvc, hv⟩)
            by_cases hti : t.1 ≤ i.1
            · refine ⟨⟨t.1, by omega⟩, ?_⟩
              show g ⟨t.1, by omega⟩ = P.f t
              simp [g, hti]
            · refine ⟨⟨t.1 + 1, by omega⟩, ?_⟩
              show g ⟨t.1 + 1, by omega⟩ = P.f t
              rw [hg_gt ⟨t.1 + 1, by omega⟩ (by dsimp; omega)]
              congr 1
        · show (pathVecCongr (by omega) Q).f 0 = x
          show g ⟨0, by omega⟩ = x
          simp [g, show 0 ≤ i.1 by omega]; exact hP0
      · -- `i.1 + 2 ≤ j.1 ≤ 5`. Also find `kx ∈ {2..5}` with `x ~ P.f kx` and `ky ∈ {1..4}` with `y ~ P.f ky`!
        have hij2 : i.1 + 2 ≤ j.1 := by omega
        -- For `x`: `P.f 1` is a neighbor, `degC G C1 x = 2`, so `∃ kx ≠ 1, G.Adj x (P.f kx)` with `kx ∈ {2..5}` (Wait: could `x ~ y`? NO, if `x ~ y` then `P` itself + `x ~ y` is a 7-cycle missing `c`!)
        by_cases hxy_adj : G.Adj x y
        · let C7 : CycleVec (G.induce (C1 : Set V)) 7 :=
            { hm := by omega
              f := fun t => ⟨P.f t, (Finset.mem_erase.mp (hPsub t)).2⟩
              inj := fun a b hab => P.inj (congrArg Subtype.val hab)
              adj := fun t => by
                change G.Adj (P.f t) (P.f (nextIdx t))
                by_cases ht6 : t.1 = 6
                · have ht_eq : t = 6 := Fin.ext ht6
                  have hnxt : nextIdx t = 0 := Fin.ext (by dsimp [nextIdx]; rw [ht6])
                  rw [hnxt, ht_eq, hP6, hP0]; exact hxy_adj.symm
                · have hnxt : nextIdx t = ⟨t.1 + 1, by omega⟩ := Fin.ext (by dsimp [nextIdx]; exact Nat.mod_eq_of_lt (by omega))
                  rw [hnxt]
                  have hadj := P.adj ⟨t.1, by omega⟩
                  have ha1 : (⟨t.1, by omega⟩ : Fin 6).castSucc = t := Fin.ext rfl
                  have ha2 : (⟨t.1, by omega⟩ : Fin 6).succ = ⟨t.1 + 1, by omega⟩ := Fin.ext rfl
                  rwa [ha1, ha2] at hadj }
          have hcout : (⟨c, hcC⟩ : (C1 : Set V)) ∉ C7.verts := by
            intro hmem
            obtain ⟨t, ht⟩ := C7.mem_verts.mp hmem
            exact hc_notP ⟨t, congrArg Subtype.val ht⟩
          exact hasHamPathFromNuCellA_of_hamStart hcA
            (hamFromStart_of_miss_one_cycle hcC (by omega) (by rw [hC1card]) C7 hcout)
        · have hp1_mem : P.f 1 ∈ G.neighborFinset x ∩ C1 :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x _).mpr (hP0 ▸ P.adj 0), (Finset.mem_erase.mp (hPsub 1)).2⟩
          have hex_kx : ((G.neighborFinset x ∩ C1).erase (P.f 1)).card = 1 := by
            rw [Finset.card_erase_of_mem hp1_mem]; change degC G C1 x - 1 = 1; omega
          obtain ⟨vx, hvx_eq⟩ := Finset.card_eq_one.mp hex_kx
          have hvx_mem : vx ∈ (G.neighborFinset x ∩ C1).erase (P.f 1) := by rw [hvx_eq]; simp
          obtain ⟨hvx1, hvx_inter⟩ := Finset.mem_erase.mp hvx_mem
          obtain ⟨hvxN, hvxC⟩ := Finset.mem_inter.mp hvx_inter
          have hax_vx : G.Adj x vx := (G.mem_neighborFinset x vx).mp hvxN
          have hvx_ne_c : vx ≠ c := fun h => hcx (h ▸ hax_vx.symm)
          obtain ⟨kx, hkx_eq⟩ := hPsurj vx (Finset.mem_erase.mpr ⟨hvx_ne_c, hvxC⟩)
          have hkx_adj : G.Adj x (P.f kx) := hkx_eq ▸ hax_vx
          have hkx_ge2 : 2 ≤ kx.1 := by
            by_contra hlt
            rcases (by omega : kx.1 = 0 ∨ kx.1 = 1) with h0 | h1
            · have : kx = 0 := Fin.ext h0
              rw [this, hP0] at hkx_adj; exact G.loopless.irrefl x hkx_adj
            · have : kx = 1 := Fin.ext h1
              rw [this] at hkx_eq; exact hvx1 hkx_eq.symm
          have hkx_le5 : kx.1 ≤ 5 := by
            by_contra hgt
            have : kx = 6 := Fin.ext (by omega)
            rw [this, hP6] at hkx_adj; exact hxy_adj hkx_adj
          have hp5_mem : P.f 5 ∈ G.neighborFinset y ∩ C1 :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y _).mpr (hP6 ▸ (P.adj 5).symm), (Finset.mem_erase.mp (hPsub 5)).2⟩
          have hex_ky : ((G.neighborFinset y ∩ C1).erase (P.f 5)).card = 1 := by
            rw [Finset.card_erase_of_mem hp5_mem]; change degC G C1 y - 1 = 1; omega
          obtain ⟨vy, hvy_eq⟩ := Finset.card_eq_one.mp hex_ky
          have hvy_mem : vy ∈ (G.neighborFinset y ∩ C1).erase (P.f 5) := by rw [hvy_eq]; simp
          obtain ⟨hvy5, hvy_inter⟩ := Finset.mem_erase.mp hvy_mem
          obtain ⟨hvyN, hvyC⟩ := Finset.mem_inter.mp hvy_inter
          have hay_vy : G.Adj y vy := (G.mem_neighborFinset y vy).mp hvyN
          have hvy_ne_c : vy ≠ c := fun h => hcy (h ▸ hay_vy.symm)
          obtain ⟨ky, hky_eq⟩ := hPsurj vy (Finset.mem_erase.mpr ⟨hvy_ne_c, hvyC⟩)
          have hky_adj : G.Adj y (P.f ky) := hky_eq ▸ hay_vy
          have hky_ge1 : 1 ≤ ky.1 := by
            by_contra h0
            have : ky = 0 := Fin.ext (by omega)
            rw [this, hP0] at hky_adj; exact hxy_adj hky_adj.symm
          have hky_le4 : ky.1 ≤ 4 := by
            by_contra hgt
            rcases (by omega : ky.1 = 5 ∨ ky.1 = 6) with h5 | h6
            · have : ky = 5 := Fin.ext h5
              rw [this] at hky_eq; exact hvy5 hky_eq.symm
            · have : ky = 6 := Fin.ext h6
              rw [this, hP6] at hky_adj; exact G.loopless.irrefl y hky_adj
          let embed : Fin 8 → V := fun t => if h7 : t.1 < 7 then P.f ⟨t.1, h7⟩ else c
          have hembed_inj : Function.Injective embed := fun a b hab => by
            dsimp [embed] at hab
            split_ifs at hab with ha hb
            · have h1 := congrArg Fin.val (P.inj hab); dsimp at h1; exact Fin.ext h1
            · exact absurd hab (fun h => hc_notP ⟨_, h⟩)
            · exact absurd hab.symm (fun h => hc_notP ⟨_, h⟩)
            · exact Fin.ext (by omega)
          have hembed_mem : ∀ t : Fin 8, embed t ∈ C1 := fun t => by
            dsimp [embed]; split_ifs
            · exact (Finset.mem_erase.mp (hPsub _)).2
            · exact hcC
          have hembed_adj : ∀ a b : Fin 8, skelAdjBool i j kx ky a b = true → G.Adj (embed a) (embed b) := by
            intro a b hsk
            have hsym : ∀ u v : Fin 8, u.1 < 7 → v.1 < 7 → u.1 + 1 = v.1 → G.Adj (embed u) (embed v) := by
              intro u v hu hv huv
              dsimp [embed]; rw [dif_pos hu, dif_pos hv]
              have hadj := P.adj ⟨u.1, by omega⟩
              have ha1 : (⟨u.1, by omega⟩ : Fin 6).castSucc = ⟨u.1, hu⟩ := Fin.ext rfl
              have ha2 : (⟨u.1, by omega⟩ : Fin 6).succ = ⟨v.1, hv⟩ := Fin.ext (by dsimp; omega)
              rwa [ha1, ha2] at hadj
            simp only [skelAdjBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsk
            rcases hsk with (((((⟨⟨ha7, hb7⟩, hab1 | hba1⟩ | ⟨ha0, hbkx⟩) | ⟨hb0, hakx⟩) | ⟨ha6, hbky⟩) | ⟨hb6, haky⟩) | ⟨ha7, hbi | hbj⟩) | ⟨hb7, hai | haj⟩
            · exact hsym a b ha7 hb7 hab1
            · exact (hsym b a hb7 ha7 hba1).symm
            · dsimp [embed]; rw [dif_pos (by omega), dif_pos (by omega)]
              rw [show (⟨a.1, _⟩ : Fin 7) = 0 from Fin.ext ha0, show (⟨b.1, _⟩ : Fin 7) = kx from Fin.ext hbkx, hP0]
              exact hkx_adj
            · dsimp [embed]; rw [dif_pos (by omega), dif_pos (by omega)]
              rw [show (⟨b.1, _⟩ : Fin 7) = 0 from Fin.ext hb0, show (⟨a.1, _⟩ : Fin 7) = kx from Fin.ext hakx, hP0]
              exact hkx_adj.symm
            · dsimp [embed]; rw [dif_pos (by omega), dif_pos (by omega)]
              rw [show (⟨a.1, _⟩ : Fin 7) = 6 from Fin.ext ha6, show (⟨b.1, _⟩ : Fin 7) = ky from Fin.ext hbky, hP6]
              exact hky_adj
            · dsimp [embed]; rw [dif_pos (by omega), dif_pos (by omega)]
              rw [show (⟨b.1, _⟩ : Fin 7) = 6 from Fin.ext hb6, show (⟨a.1, _⟩ : Fin 7) = ky from Fin.ext haky, hP6]
              exact hky_adj.symm
            · dsimp [embed]; rw [dif_neg (by omega), dif_pos (by omega)]
              rw [show (⟨b.1, _⟩ : Fin 7) = i from Fin.ext hbi]; exact hci
            · dsimp [embed]; rw [dif_neg (by omega), dif_pos (by omega)]
              rw [show (⟨b.1, _⟩ : Fin 7) = j from Fin.ext hbj]; exact hcj
            · dsimp [embed]; rw [dif_pos (by omega), dif_neg (by omega)]
              rw [show (⟨a.1, _⟩ : Fin 7) = i from Fin.ext hai]; exact hci.symm
            · dsimp [embed]; rw [dif_pos (by omega), dif_neg (by omega)]
              rw [show (⟨a.1, _⟩ : Fin 7) = j from Fin.ext haj]; exact hcj.symm
          have hcov_prop := checkSkel96_spec i j kx ky hi1 hij2 hj5 hkx_ge2 hkx_le5 hky_ge1 hky_le4
          rcases hcov_prop with ⟨p, hp_mem, hvp⟩ | ⟨hi2, hj4, hkx24, hky24⟩ | ⟨pair, hs_mem, hcut2⟩ | hcut3
          · obtain ⟨hlen, hnodup, hhead⟩ := canonPaths8_good p hp_mem
            let Q : PathVec G 7 :=
              { f := fun t => embed (p[t.1]'(by omega))
                inj := fun a b hab => by
                  have hpeq := hembed_inj hab
                  have hinj := List.nodup_iff_injective_getElem.mp hnodup
                  have hfin : (⟨a.1, by omega⟩ : Fin p.length) = ⟨b.1, by omega⟩ := hinj hpeq
                  exact Fin.ext (by simpa using congrArg Fin.val hfin)
                adj := fun t => by
                  simp only [validSkelPath, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
                    forall_true_left] at hvp
                  have hstep := hvp.2 ⟨t.1, by omega⟩
                  change skelAdjBool i j kx ky (p[t.1]!) (p[t.1 + 1]!) = true at hstep
                  rw [getElem!_pos p t.1 (by omega), getElem!_pos p (t.1 + 1) (by omega)] at hstep
                  exact hembed_adj _ _ hstep }
            have hQ_cov : ∀ v ∈ C1, ∃ t : Fin (C1.card - 1 + 1), (pathVecCongr (by omega) Q).f t = v := fun v hv => by
              have hex_u : ∃ u : Fin 8, embed u = v := by
                by_cases hvc : v = c
                · exact ⟨7, by simp [embed, hvc]⟩
                · obtain ⟨t, rfl⟩ := hPsurj v (Finset.mem_erase.mpr ⟨hvc, hv⟩)
                  exact ⟨⟨t.1, by omega⟩, by simp [embed, t.2]⟩
              obtain ⟨u, rfl⟩ := hex_u
              have hu_mem : u ∈ p := by
                have hinj_set : (p.toFinset).card = 8 := by rw [List.toFinset_card_of_nodup hnodup, hlen]
                have hfull : p.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by simp [hinj_set])
                exact List.mem_toFinset.mp (hfull ▸ Finset.mem_univ u)
              obtain ⟨idx, hidx_lt, hidx⟩ := List.mem_iff_getElem.mp hu_mem
              exact ⟨⟨idx, by omega⟩, congrArg embed hidx⟩
            have hQ0 : Q.f 0 = x ∨ Q.f 0 = y := by
              have hp0 : p[0]'(by omega) = p.headD 0 := by cases p with | nil => simp at hlen | cons a t => rfl
              show embed (p[0]'(by omega)) = x ∨ embed (p[0]'(by omega)) = y
              rw [hp0]
              rcases hhead with h0 | h6
              · left; rw [h0]; simp [embed, hP0]
              · right; rw [h6]; simp [embed, hP6]
            rcases hQ0 with hQ0x | hQ0y
            · exact hasHamPathFromNuCellA_of_hamStart hxA ⟨pathVecCongr (by omega) Q, fun _ => hembed_mem _, hQ_cov, hQ0x⟩
            · exact hasHamPathFromNuCellA_of_hamStart hyA ⟨pathVecCongr (by omega) Q, fun _ => hembed_mem _, hQ_cov, hQ0y⟩
          · -- `(i, j) = (2, 4)` with `kx ∈ {2, 4}`, `ky ∈ {2, 4}`
            have hi_eq : i = 2 := Fin.ext hi2
            have hj_eq : j = 4 := Fin.ext hj4
            have hci' : G.Adj c (P.f 2) := hi_eq ▸ hci
            have hcj' : G.Adj c (P.f 4) := hj_eq ▸ hcj
            have hp3C : P.f 3 ∈ C1 := (Finset.mem_erase.mp (hPsub 3)).2
            have hp3x : P.f 3 ≠ x := by rw [← hP0]; exact P.inj.ne (by decide)
            have hp3y : P.f 3 ≠ y := by rw [← hP6]; exact P.inj.ne (by decide)
            have hp3c : P.f 3 ≠ c := fun h => hc_notP ⟨3, h⟩
            have hdeg3 : 3 ≤ degC G C1 (P.f 3) := hother (P.f 3) hp3C hp3x hp3y hp3c
            have hnot0 : ¬ G.Adj (P.f 3) (P.f 0) := fun h => by
              have h3eq : P.f 3 = vx := by
                have hm : P.f 3 ∈ (G.neighborFinset x ∩ C1).erase (P.f 1) :=
                  Finset.mem_erase.mpr ⟨P.inj.ne (by decide), Finset.mem_inter.mpr
                    ⟨(G.mem_neighborFinset x _).mpr (hP0 ▸ h.symm), hp3C⟩⟩
                rw [hvx_eq] at hm; exact Finset.mem_singleton.mp hm
              have hkeq := congrArg Fin.val (P.inj (h3eq.trans hkx_eq.symm))
              dsimp at hkeq; rcases hkx24 with h | h <;> omega
            have hnot6 : ¬ G.Adj (P.f 3) (P.f 6) := fun h => by
              have h3eq : P.f 3 = vy := by
                have hm : P.f 3 ∈ (G.neighborFinset y ∩ C1).erase (P.f 5) :=
                  Finset.mem_erase.mpr ⟨P.inj.ne (by decide), Finset.mem_inter.mpr
                    ⟨(G.mem_neighborFinset y _).mpr (hP6 ▸ h.symm), hp3C⟩⟩
                rw [hvy_eq] at hm; exact Finset.mem_singleton.mp hm
              have hkeq := congrArg Fin.val (P.inj (h3eq.trans hky_eq.symm))
              dsimp at hkeq; rcases hky24 with h | h <;> omega
            have hnotc : ¬ G.Adj (P.f 3) c := fun h => by
              have hsub : {P.f 2, P.f 4, P.f 3} ⊆ G.neighborFinset c ∩ C1 := fun w hw => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl | rfl
                · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c _).mpr hci', (Finset.mem_erase.mp (hPsub 2)).2⟩
                · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c _).mpr hcj', (Finset.mem_erase.mp (hPsub 4)).2⟩
                · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c _).mpr h.symm, hp3C⟩
              have hc3 : ({P.f 2, P.f 4, P.f 3} : Finset V).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
                · simp only [Finset.mem_singleton]; exact P.inj.ne (by decide)
                · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨P.inj.ne (by decide), P.inj.ne (by decide)⟩
              have := Finset.card_le_card hsub
              change _ ≤ degC G C1 c at this
              omega
            have h1_or_5 : G.Adj (P.f 3) (P.f 1) ∨ G.Adj (P.f 3) (P.f 5) := by
              by_contra hno; push Not at hno
              have hsub : G.neighborFinset (P.f 3) ∩ C1 ⊆ {P.f 2, P.f 4} := fun w hw => by
                obtain ⟨hwN, hwC⟩ := Finset.mem_inter.mp hw
                have hadj := (G.mem_neighborFinset (P.f 3) w).mp hwN
                have hwc : w ≠ c := fun h => hnotc (h ▸ hadj)
                obtain ⟨t, rfl⟩ := hPsurj w (Finset.mem_erase.mpr ⟨hwc, hwC⟩)
                have hne0 : t ≠ 0 := fun h => hnot0 (h ▸ hadj)
                have hne1 : t ≠ 1 := fun h => hno.1 (h ▸ hadj)
                have hne3 : t ≠ 3 := fun h => G.loopless.irrefl _ (h ▸ hadj)
                have hne5 : t ≠ 5 := fun h => hno.2 (h ▸ hadj)
                have hne6 : t ≠ 6 := fun h => hnot6 (h ▸ hadj)
                have ht24 : t = 2 ∨ t = 4 := by
                  rcases (by omega : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 ∨ t.1 = 6) with
                    h | h | h | h | h | h | h
                  · exact absurd (Fin.ext h) hne0
                  · exact absurd (Fin.ext h) hne1
                  · exact Or.inl (Fin.ext h)
                  · exact absurd (Fin.ext h) hne3
                  · exact Or.inr (Fin.ext h)
                  · exact absurd (Fin.ext h) hne5
                  · exact absurd (Fin.ext h) hne6
                rcases ht24 with rfl | rfl <;> simp
              have hc2 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
              simp only [Finset.card_singleton] at hc2
              change degC G C1 (P.f 3) ≤ _ at hc2
              omega
            rcases h1_or_5 with h31 | h35
            · -- `y - 5 - 4 - c - 2 - 3 - 1 - x`
              let p : List (Fin 8) := [6, 5, 4, 7, 2, 3, 1, 0]
              have hnodup : p.Nodup := by decide
              have hlen : p.length = 8 := rfl
              let Q : PathVec G 7 :=
                { f := fun t => embed (p[t.1]'(by omega))
                  inj := fun a b hab => by
                    have hpeq := hembed_inj hab
                    have hinj := List.nodup_iff_injective_getElem.mp hnodup
                    have hfin : (⟨a.1, by omega⟩ : Fin p.length) = ⟨b.1, by omega⟩ := hinj hpeq
                    exact Fin.ext (congrArg Fin.val hfin)
                  adj := fun t => by
                    fin_cases t <;> simp [p, embed]
                    · exact (P.adj 5).symm
                    · exact (P.adj 4).symm
                    · exact hcj'.symm
                    · exact hci'
                    · exact P.adj 2
                    · exact h31
                    · exact (P.adj 0).symm }
              refine hasHamPathFromNuCellA_of_hamStart hyA ⟨pathVecCongr (by omega) Q, fun _ => hembed_mem _, fun v hv => ?_, ?_⟩
              · have hex_u : ∃ u : Fin 8, embed u = v := by
                  by_cases hvc : v = c
                  · exact ⟨7, by simp [embed, hvc]⟩
                  · obtain ⟨t, rfl⟩ := hPsurj v (Finset.mem_erase.mpr ⟨hvc, hv⟩)
                    exact ⟨⟨t.1, by omega⟩, by simp [embed, t.2]⟩
                obtain ⟨u, rfl⟩ := hex_u
                have hu_mem : u ∈ p := by
                  have hfull : p.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by simp [List.toFinset_card_of_nodup hnodup, hlen])
                  exact List.mem_toFinset.mp (hfull ▸ Finset.mem_univ u)
                obtain ⟨idx, hidx_lt, hidx⟩ := List.mem_iff_getElem.mp hu_mem
                exact ⟨⟨idx, by omega⟩, congrArg embed hidx⟩
              · show embed 6 = y; simp [embed, hP6]
            · -- `x - 1 - 2 - c - 4 - 3 - 5 - y`
              let p : List (Fin 8) := [0, 1, 2, 7, 4, 3, 5, 6]
              have hnodup : p.Nodup := by decide
              have hlen : p.length = 8 := rfl
              let Q : PathVec G 7 :=
                { f := fun t => embed (p[t.1]'(by omega))
                  inj := fun a b hab => by
                    have hpeq := hembed_inj hab
                    have hinj := List.nodup_iff_injective_getElem.mp hnodup
                    have hfin : (⟨a.1, by omega⟩ : Fin p.length) = ⟨b.1, by omega⟩ := hinj hpeq
                    exact Fin.ext (congrArg Fin.val hfin)
                  adj := fun t => by
                    fin_cases t <;> simp [p, embed]
                    · exact P.adj 0
                    · exact P.adj 1
                    · exact hci'.symm
                    · exact hcj'
                    · exact (P.adj 3).symm
                    · exact h35
                    · exact P.adj 5 }
              refine hasHamPathFromNuCellA_of_hamStart hxA ⟨pathVecCongr (by omega) Q, fun _ => hembed_mem _, fun v hv => ?_, ?_⟩
              · have hex_u : ∃ u : Fin 8, embed u = v := by
                  by_cases hvc : v = c
                  · exact ⟨7, by simp [embed, hvc]⟩
                  · obtain ⟨t, rfl⟩ := hPsurj v (Finset.mem_erase.mpr ⟨hvc, hv⟩)
                    exact ⟨⟨t.1, by omega⟩, by simp [embed, t.2]⟩
                obtain ⟨u, rfl⟩ := hex_u
                have hu_mem : u ∈ p := by
                  have hfull : p.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by simp [List.toFinset_card_of_nodup hnodup, hlen])
                  exact List.mem_toFinset.mp (hfull ▸ Finset.mem_univ u)
                obtain ⟨idx, hidx_lt, hidx⟩ := List.mem_iff_getElem.mp hu_mem
                exact ⟨⟨idx, by omega⟩, congrArg embed hidx⟩
              · show embed 0 = x; simp [embed, hP0]
          · -- `isSkelCut2`: `S = {P.f s1, P.f s2}`
            exfalso
            rcases pair with ⟨s1, s2⟩
            have hs_bounds : 1 ≤ s1 ∧ s1 < s2 ∧ s2 ≤ 5 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hs_mem
              rcases hs_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
            let ps1 : (C1 : Set V) := ⟨P.f ⟨s1, by omega⟩, (Finset.mem_erase.mp (hPsub _)).2⟩
            let ps2 : (C1 : Set V) := ⟨P.f ⟨s2, by omega⟩, (Finset.mem_erase.mp (hPsub _)).2⟩
            have hps12 : ps1 ≠ ps2 := fun h => by
              have := congrArg Fin.val (P.inj (congrArg Subtype.val h)); dsimp at this; omega
            let S : Finset (C1 : Set V) := {ps1, ps2}
            have hScard : S.card = 2 := Finset.card_pair hps12
            have hx_notS : (⟨x, hxC⟩ : (C1 : Set V)) ∉ S := fun h => by
              simp only [S, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, ps1, ps2] at h
              rw [← hP0] at h
              rcases h with h | h <;> have := congrArg Fin.val (P.inj h) <;> dsimp at this <;> omega
            have hy_notS : (⟨y, hyC⟩ : (C1 : Set V)) ∉ S := fun h => by
              simp only [S, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, ps1, ps2] at h
              rw [← hP6] at h
              rcases h with h | h <;> have := congrArg Fin.val (P.inj h) <;> dsimp at this <;> omega
            have hc_notS : (⟨c, hcC⟩ : (C1 : Set V)) ∉ S := fun h => by
              simp only [S, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, ps1, ps2] at h
              rcases h with h | h <;> exact hc_notP ⟨_, h.symm⟩
            have hNx_only : ∀ w : (C1 : Set V), (G.induce (C1 : Set V)).Adj ⟨x, hxC⟩ w →
                w.1 = P.f 1 ∨ w.1 = P.f kx := fun w hw => by
              by_cases h1 : w.1 = P.f 1
              · exact Or.inl h1
              · right
                have hm : w.1 ∈ (G.neighborFinset x ∩ C1).erase (P.f 1) :=
                  Finset.mem_erase.mpr ⟨h1, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x _).mpr hw, w.2⟩⟩
                rw [hvx_eq, Finset.mem_singleton] at hm
                exact hm.trans hkx_eq.symm
            have hNy_only : ∀ w : (C1 : Set V), (G.induce (C1 : Set V)).Adj ⟨y, hyC⟩ w →
                w.1 = P.f 5 ∨ w.1 = P.f ky := fun w hw => by
              by_cases h5 : w.1 = P.f 5
              · exact Or.inl h5
              · right
                have hm : w.1 ∈ (G.neighborFinset y ∩ C1).erase (P.f 5) :=
                  Finset.mem_erase.mpr ⟨h5, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y _).mpr hw, w.2⟩⟩
                rw [hvy_eq, Finset.mem_singleton] at hm
                exact hm.trans hky_eq.symm
            have hNc_only : ∀ w : (C1 : Set V), (G.induce (C1 : Set V)).Adj ⟨c, hcC⟩ w →
                w.1 = P.f i ∨ w.1 = P.f j := fun w hw => by
              by_contra hnot; push Not at hnot
              have hsub : {P.f i, P.f j, w.1} ⊆ G.neighborFinset c ∩ C1 := fun z hz => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl
                · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c _).mpr hci, (Finset.mem_erase.mp (hPsub i)).2⟩
                · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c _).mpr hcj, (Finset.mem_erase.mp (hPsub j)).2⟩
                · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c _).mpr hw, w.2⟩
              have hc3 : ({P.f i, P.f j, w.1} : Finset V).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
                · simp only [Finset.mem_singleton]; exact fun h => hnot.2 h.symm
                · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨P.inj.ne hij_ne, fun h => hnot.1 h.symm⟩
              have := Finset.card_le_card hsub; change _ ≤ degC G C1 c at this; omega
            have hS_of : ∀ (t : Fin 7) (w : (C1 : Set V)), (t.1 = s1 ∨ t.1 = s2) → w.1 = P.f t → w ∈ S :=
              fun t w ht hw => by
                simp only [S, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, ps1, ps2]
                rcases ht with h | h
                · left; exact hw.trans (congrArg P.f (Fin.ext h))
                · right; exact hw.trans (congrArg P.f (Fin.ext h))
            dsimp [isSkelCut2] at hcut2
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcut2
            have hNxS : ((1 = s1 ∨ 1 = s2) ∧ (kx.1 = s1 ∨ kx.1 = s2)) →
                ∀ w : (C1 : Set V), (G.induce (C1 : Set V)).Adj ⟨x, hxC⟩ w → w ∈ S := fun ⟨h1, hkx⟩ w hw => by
              rcases hNx_only w hw with h | h
              · exact hS_of 1 w h1 h
              · exact hS_of kx w hkx h
            have hNyS : ((5 = s1 ∨ 5 = s2) ∧ (ky.1 = s1 ∨ ky.1 = s2)) →
                ∀ w : (C1 : Set V), (G.induce (C1 : Set V)).Adj ⟨y, hyC⟩ w → w ∈ S := fun ⟨h5, hky⟩ w hw => by
              rcases hNy_only w hw with h | h
              · exact hS_of 5 w h5 h
              · exact hS_of ky w hky h
            have hNcS : ((i.1 = s1 ∨ i.1 = s2) ∧ (j.1 = s1 ∨ j.1 = s2)) →
                ∀ w : (C1 : Set V), (G.induce (C1 : Set V)).Adj ⟨c, hcC⟩ w → w ∈ S := fun ⟨hi', hj'⟩ w hw => by
              rcases hNc_only w hw with h | h
              · exact hS_of i w hi' h
              · exact hS_of j w hj' h
            have hxy' : (⟨x, hxC⟩ : (C1 : Set V)) ≠ ⟨y, hyC⟩ := fun h => hxy (congrArg Subtype.val h)
            have hxc' : (⟨x, hxC⟩ : (C1 : Set V)) ≠ ⟨c, hcC⟩ := fun h => hxc (congrArg Subtype.val h)
            have hyc' : (⟨y, hyC⟩ : (C1 : Set V)) ≠ ⟨c, hcC⟩ := fun h => hyc (congrArg Subtype.val h)
            rcases hcut2 with (⟨h0, h6⟩ | ⟨h0, h7⟩) | ⟨h6, h7⟩
            · exact not_oneTough_of_two_isolated ⟨x, hxC⟩ ⟨y, hyC⟩ ⟨c, hcC⟩ hxy' hxc' hyc'
                S hScard hx_notS hy_notS hc_notS (hNxS h0) (hNyS h6) htough
            · exact not_oneTough_of_two_isolated ⟨x, hxC⟩ ⟨c, hcC⟩ ⟨y, hyC⟩ hxc' hxy' hyc'.symm
                S hScard hx_notS hc_notS hy_notS (hNxS h0) (hNcS h7) htough
            · exact not_oneTough_of_two_isolated ⟨y, hyC⟩ ⟨c, hcC⟩ ⟨x, hxC⟩ hyc' hxy'.symm hxc'.symm
                S hScard hy_notS hc_notS hx_notS (hNyS h6) (hNcS h7) htough
          · -- `isSkelCut3`: `S = {P.f 1, P.f 3, P.f 5}`
            exfalso
            let p1 : (C1 : Set V) := ⟨P.f 1, (Finset.mem_erase.mp (hPsub 1)).2⟩
            let p3 : (C1 : Set V) := ⟨P.f 3, (Finset.mem_erase.mp (hPsub 3)).2⟩
            let p5 : (C1 : Set V) := ⟨P.f 5, (Finset.mem_erase.mp (hPsub 5)).2⟩
            let S : Finset (C1 : Set V) := {p1, p3, p5}
            have hp13 : p1 ≠ p3 := fun h => by have := P.inj (congrArg Subtype.val h); exact absurd (congrArg Fin.val this) (by decide)
            have hp15 : p1 ≠ p5 := fun h => by have := P.inj (congrArg Subtype.val h); exact absurd (congrArg Fin.val this) (by decide)
            have hp35 : p3 ≠ p5 := fun h => by have := P.inj (congrArg Subtype.val h); exact absurd (congrArg Fin.val this) (by decide)
            have hScard : S.card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [hp35]
              · simp [hp13, hp15]
            have h_notS : ∀ t : Fin 7, t.1 ≠ 1 → t.1 ≠ 3 → t.1 ≠ 5 →
                (⟨P.f t, (Finset.mem_erase.mp (hPsub t)).2⟩ : (C1 : Set V)) ∉ S := fun t h1 h3 h5 hmem => by
              simp only [S, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, p1, p3, p5] at hmem
              rcases hmem with h | h | h
              · exact h1 (congrArg Fin.val (P.inj h))
              · exact h3 (congrArg Fin.val (P.inj h))
              · exact h5 (congrArg Fin.val (P.inj h))
            have hx_notS : (⟨x, hxC⟩ : (C1 : Set V)) ∉ S := fun hm =>
              h_notS 0 (by decide) (by decide) (by decide) (by convert hm using 1; exact Subtype.ext hP0)
            have hy_notS : (⟨y, hyC⟩ : (C1 : Set V)) ∉ S := fun hm =>
              h_notS 6 (by decide) (by decide) (by decide) (by convert hm using 1; exact Subtype.ext hP6)
            have hp2_notS : (⟨P.f 2, (Finset.mem_erase.mp (hPsub 2)).2⟩ : (C1 : Set V)) ∉ S :=
              h_notS 2 (by decide) (by decide) (by decide)
            have hc_notS : (⟨c, hcC⟩ : (C1 : Set V)) ∉ S := fun h => by
              simp only [S, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, p1, p3, p5] at h
              rcases h with h | h | h <;> exact hc_notP ⟨_, h.symm⟩
            have hS_of : ∀ (t : Fin 7) (w : (C1 : Set V)), ((t.1 = 1 ∨ t.1 = 3) ∨ t.1 = 5) → w.1 = P.f t → w ∈ S :=
              fun t w ht hw => by
                simp only [S, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, p1, p3, p5]
                rcases ht with (h | h) | h
                · left; exact hw.trans (congrArg P.f (Fin.ext h))
                · right; left; exact hw.trans (congrArg P.f (Fin.ext h))
                · right; right; exact hw.trans (congrArg P.f (Fin.ext h))
            dsimp [isSkelCut3] at hcut3
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcut3
            rcases hcut3 with ⟨⟨⟨hkx', hky'⟩, hi'⟩, hj'⟩
            have hNx_only : ∀ w : (C1 : Set V), (G.induce (C1 : Set V)).Adj ⟨x, hxC⟩ w →
                w.1 = P.f 1 ∨ w.1 = P.f kx := fun w hw => by
              by_cases h1 : w.1 = P.f 1
              · exact Or.inl h1
              · right
                have hm : w.1 ∈ (G.neighborFinset x ∩ C1).erase (P.f 1) :=
                  Finset.mem_erase.mpr ⟨h1, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x _).mpr hw, w.2⟩⟩
                rw [hvx_eq, Finset.mem_singleton] at hm
                exact hm.trans hkx_eq.symm
            have hNy_only : ∀ w : (C1 : Set V), (G.induce (C1 : Set V)).Adj ⟨y, hyC⟩ w →
                w.1 = P.f 5 ∨ w.1 = P.f ky := fun w hw => by
              by_cases h5 : w.1 = P.f 5
              · exact Or.inl h5
              · right
                have hm : w.1 ∈ (G.neighborFinset y ∩ C1).erase (P.f 5) :=
                  Finset.mem_erase.mpr ⟨h5, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y _).mpr hw, w.2⟩⟩
                rw [hvy_eq, Finset.mem_singleton] at hm
                exact hm.trans hky_eq.symm
            have hNc_only : ∀ w : (C1 : Set V), (G.induce (C1 : Set V)).Adj ⟨c, hcC⟩ w →
                w.1 = P.f i ∨ w.1 = P.f j := fun w hw => by
              by_contra hnot; push Not at hnot
              have hsub : {P.f i, P.f j, w.1} ⊆ G.neighborFinset c ∩ C1 := fun z hz => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl
                · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c _).mpr hci, (Finset.mem_erase.mp (hPsub i)).2⟩
                · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c _).mpr hcj, (Finset.mem_erase.mp (hPsub j)).2⟩
                · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c _).mpr hw, w.2⟩
              have hc3 : ({P.f i, P.f j, w.1} : Finset V).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
                · simp only [Finset.mem_singleton]; exact fun h => hnot.2 h.symm
                · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨P.inj.ne hij_ne, fun h => hnot.1 h.symm⟩
              have := Finset.card_le_card hsub; change _ ≤ degC G C1 c at this; omega
            have hNxS : ∀ w : (C1 : Set V), (G.induce (C1 : Set V)).Adj ⟨x, hxC⟩ w → w ∈ S := fun w hw => by
              rcases hNx_only w hw with h | h
              · exact hS_of 1 w (Or.inl (Or.inl rfl)) h
              · exact hS_of kx w hkx' h
            have hNyS : ∀ w : (C1 : Set V), (G.induce (C1 : Set V)).Adj ⟨y, hyC⟩ w → w ∈ S := fun w hw => by
              rcases hNy_only w hw with h | h
              · exact hS_of 5 w (Or.inr rfl) h
              · exact hS_of ky w hky' h
            have hNcS : ∀ w : (C1 : Set V), (G.induce (C1 : Set V)).Adj ⟨c, hcC⟩ w → w ∈ S := fun w hw => by
              rcases hNc_only w hw with h | h
              · exact hS_of i w hi' h
              · exact hS_of j w hj' h
            let vx_c : (C1 : Set V) := ⟨x, hxC⟩
            let vy_c : (C1 : Set V) := ⟨y, hyC⟩
            let vc_c : (C1 : Set V) := ⟨c, hcC⟩
            let vp2_c : (C1 : Set V) := ⟨P.f 2, (Finset.mem_erase.mp (hPsub 2)).2⟩
            exact not_oneTough_of_three_isolated vx_c vy_c vc_c vp2_c
              (fun h => hxy (congrArg Subtype.val h))
              (fun h => hxc (congrArg Subtype.val h))
              (fun h => absurd (P.inj (hP0.trans (congrArg Subtype.val h))) (by decide))
              (fun h => hyc (congrArg Subtype.val h))
              (fun h => absurd (P.inj (hP6.trans (congrArg Subtype.val h))) (by decide))
              (fun h => hc_notP ⟨2, (congrArg Subtype.val h).symm⟩)
              S hScard hx_notS hy_notS hc_notS hp2_notS hNxS hNyS hNcS htough

/-- `IsOneTough` closure for `n = 10` (`|C1| = 8`). -/
theorem h10L_of_oneTough {G : SimpleGraph V} [DecidableRel G.Adj] {z u : V} {C1 : Finset V}
    (hres : ResidHyps G z u C1) (hn10 : Fintype.card V = 10)
    (htough : IsOneTough (G.induce (C1 : Set V))) :
    HasHamPathFromNuCellA G C1 u := by
  have hC1card : C1.card = 8 := by have := resid_C1_card hres; omega
  have hFC1 : Fintype.card (C1 : Set V) = C1.card := Fintype.card_coe C1
  have hVcard : Fintype.card (C1 : Set V) = 8 := by simp [hC1card]
  let A := G.neighborFinset u ∩ C1
  have hA23 : A.card = 2 ∨ A.card = 3 := by
    rcases hres with ⟨-, -, -, -, -, -, -, -, hA23, -⟩; exact hA23
  let H := G.induce (C1 : Set V)
  have hdeg_eq : ∀ v : (C1 : Set V), H.degree v = degC G C1 v.1 := fun v => induce_degree_eq_degC C1 v
  have hmin2 : ∀ v : (C1 : Set V), 2 ≤ H.degree v := fun v => by
    rw [hdeg_eq]; exact (resid_degC_bounds hres v.2).1
  have h3_out : ∀ v : (C1 : Set V), v.1 ∉ A → 3 ≤ H.degree v := fun v hvA => by
    rw [hdeg_eq]; exact (resid_degC_bounds hres v.2).2.2.1 hvA
  by_cases hno22 : ∀ p q : (C1 : Set V), p ≠ q → ¬ H.Adj p q → 3 ≤ H.degree p ∨ 3 ≤ H.degree q
  · have hsigma3 : ∀ p q r : (C1 : Set V), p ≠ q → p ≠ r → q ≠ r →
        ¬ H.Adj p q → ¬ H.Adj p r → ¬ H.Adj q r →
        8 ≤ H.degree p + H.degree q + H.degree r := by
      intro p q r hpq hpr hqr hnpq hnpr hnqr
      have h1 := hmin2 p; have h2 := hmin2 q; have h3 := hmin2 r
      rcases hno22 p q hpq hnpq with hp3 | hq3
      · rcases hno22 p r hpr hnpr with _ | hr3
        · rcases hno22 q r hqr hnqr with hq3 | hr3 <;> omega
        · omega
      · rcases hno22 p r hpr hnpr with hp3 | hr3 <;> omega
    rcases hamCycle_or_missDeg2_of_oneTough_sigma8 H htough (by omega) (by omega) hmin2 hno22 hsigma3 with
      ⟨⟨C⟩⟩ | ⟨C, hmiss⟩
    · obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      exact hasHamPathFromNuCellA_of_hamStart haA
        (hamFromStart_of_cycleVec_induce (Finset.mem_inter.mp haA).2 (hFC1 ▸ C))
    · have hex_w : ∃ w : (C1 : Set V), w ∉ C.verts := by
        by_contra hall; push Not at hall
        have hc := congrArg Finset.card (Finset.eq_univ_iff_forall.mpr hall)
        rw [C.card_verts, Finset.card_univ, hVcard] at hc; omega
      obtain ⟨w, hw⟩ := hex_w
      have hw2 := hmiss w hw
      have hwA : w.1 ∈ A := by
        by_contra hnot
        have := h3_out w hnot; omega
      have hdegw : 2 ≤ degC G C1 w.1 := by rw [← hdeg_eq]; exact hmin2 w
      have hFC1_1 : Fintype.card (C1 : Set V) - 1 = C1.card - 1 := by rw [hFC1]
      exact hasHamPathFromNuCellA_of_hamStart hwA
        (hamFromStart_of_miss_one_cycle w.2 hdegw hFC1_1 C hw)
  · push Not at hno22
    obtain ⟨x, y, hxy_sub, hnxy, hdx_lt, hdy_lt⟩ := hno22
    have hxy : x.1 ≠ y.1 := fun h => hxy_sub (Subtype.ext h)
    have hdx2 : H.degree x = 2 := by have := hmin2 x; omega
    have hdy2 : H.degree y = 2 := by have := hmin2 y; omega
    have hxA : x.1 ∈ A := by by_contra h; have := h3_out x h; omega
    have hyA : y.1 ∈ A := by by_contra h; have := h3_out y h; omega
    let Hstar := addEdgeGraph H x y hxy_sub
    have htough_star := isOneTough_addEdgeGraph htough x y hxy_sub
    have hdeg_star := deg_ge_of_addEdgeGraph H x y hxy_sub hnxy
    rcases hA23 with hA2 | hA3
    · have hAeq : A = {x.1, y.1} := by
        symm
        refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hxy, hA2])
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> assumption
      have hmin3 : ∀ w : (C1 : Set V), 3 ≤ Hstar.degree w := fun w => by
        by_cases hwx : w = x
        · have h1 := hdeg_star.2.1; change H.degree x + 1 ≤ Hstar.degree x at h1; rw [hwx]; omega
        · by_cases hwy : w = y
          · have h1 := hdeg_star.2.2; change H.degree y + 1 ≤ Hstar.degree y at h1; rw [hwy]; omega
          · have hwA : w.1 ∉ A := by
              rw [hAeq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => hwx (Subtype.ext h), fun h => hwy (Subtype.ext h)⟩
            exact (h3_out w hwA).trans (hdeg_star.1 w)
      obtain ⟨C⟩ := hamCycle_of_oneTough_min3 Hstar htough_star (by omega) (by omega) hmin3
      have hC' : CycleVec (addEdgeGraph (G.induce (C1 : Set V)) ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
          (fun h => hxy (congrArg Subtype.val h))) C1.card := hFC1 ▸ C
      exact hasHamPathFromNuCellA_of_hamStart hxA
        (hamFromStart_of_addEdge_cycleVec x.2 y.2 hxy hC')
    · -- `A.card = 3`: `A = {x.1, y.1, c}`
      have hex_c : ∃ c ∈ A, c ≠ x.1 ∧ c ≠ y.1 := by
        have hsub : ((A.erase x.1).erase y.1).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyA⟩),
              Finset.card_erase_of_mem hxA, hA3]
        obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hsub
        have hcm : c ∈ (A.erase x.1).erase y.1 := by rw [hc]; simp
        obtain ⟨hcy, hc1⟩ := Finset.mem_erase.mp hcm
        obtain ⟨hcx, hcA⟩ := Finset.mem_erase.mp hc1
        exact ⟨c, hcA, hcx, hcy⟩
      obtain ⟨c, hcA, hcx, hcy⟩ := hex_c
      have hcC : c ∈ C1 := (Finset.mem_inter.mp hcA).2
      have hAeq : A = {x.1, y.1, c} := by
        symm
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> assumption
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton, hA3]
          · simp [hcy.symm]
          · simp [hcx.symm, hxy]
      have hmin2_star : ∀ w : (C1 : Set V), 2 ≤ Hstar.degree w := fun w =>
        (hmin2 w).trans (hdeg_star.1 w)
      have h3_star : ∀ w : (C1 : Set V), w.1 ≠ c → 3 ≤ Hstar.degree w := fun w hwc => by
        by_cases hwx : w = x
        · have h1 := hdeg_star.2.1; change H.degree x + 1 ≤ Hstar.degree x at h1; rw [hwx]; omega
        · by_cases hwy : w = y
          · have h1 := hdeg_star.2.2; change H.degree y + 1 ≤ Hstar.degree y at h1; rw [hwy]; omega
          · have hwA : w.1 ∉ A := by
              rw [hAeq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => hwx (Subtype.ext h), fun h => hwy (Subtype.ext h), hwc⟩
            exact (h3_out w hwA).trans (hdeg_star.1 w)
      have hno22_star : ∀ p q : (C1 : Set V), p ≠ q → ¬ Hstar.Adj p q →
          3 ≤ Hstar.degree p ∨ 3 ≤ Hstar.degree q := fun p q hpq _ => by
        by_cases hpc : p.1 = c
        · right; exact h3_star q (fun hqc => hpq (Subtype.ext (hpc.trans hqc.symm)))
        · left; exact h3_star p hpc
      have hsigma3_star : ∀ p q r : (C1 : Set V), p ≠ q → p ≠ r → q ≠ r →
          ¬ Hstar.Adj p q → ¬ Hstar.Adj p r → ¬ Hstar.Adj q r →
          8 ≤ Hstar.degree p + Hstar.degree q + Hstar.degree r := fun p q r hpq hpr hqr h1 h2 h3 => by
        have d1 := hmin2_star p; have d2 := hmin2_star q; have d3 := hmin2_star r
        rcases hno22_star p q hpq h1 with hp3 | hq3
        · rcases hno22_star p r hpr h2 with _ | hr3
          · rcases hno22_star q r hqr h3 with hq3 | hr3 <;> omega
          · omega
        · rcases hno22_star p r hpr h2 with hp3 | hr3 <;> omega
      rcases hamCycle_or_missDeg2_of_oneTough_sigma8 Hstar htough_star (by omega) (by omega)
          hmin2_star hno22_star hsigma3_star with ⟨⟨C⟩⟩ | ⟨C, hmiss⟩
      · have hC' : CycleVec (addEdgeGraph (G.induce (C1 : Set V)) ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
            (fun h => hxy (congrArg Subtype.val h))) C1.card := hFC1 ▸ C
        exact hasHamPathFromNuCellA_of_hamStart hxA
          (hamFromStart_of_addEdge_cycleVec x.2 y.2 hxy hC')
      · have hex_w : ∃ w : (C1 : Set V), w ∉ C.verts := by
          by_contra hall; push Not at hall
          have hc := congrArg Finset.card (Finset.eq_univ_iff_forall.mpr hall)
          rw [C.card_verts, Finset.card_univ, hVcard] at hc; omega
        obtain ⟨w, hwout⟩ := hex_w
        have hw2 := hmiss w hwout
        have hwc : w.1 = c := by by_contra h; have := h3_star w h; omega
        have hw_eq : w = ⟨c, hcC⟩ := Subtype.ext hwc
        have hcout : (⟨c, hcC⟩ : (C1 : Set V)) ∉ C.verts := hw_eq ▸ hwout
        have hdegc : 2 ≤ degC G C1 c := by rw [← hdeg_eq ⟨c, hcC⟩]; exact hmin2 ⟨c, hcC⟩
        have hFC1_1 : Fintype.card (C1 : Set V) - 1 = C1.card - 1 := by rw [hFC1]
        rcases hamStart_or_path_of_addEdge_miss_one x.2 y.2 hcC hxy hcx.symm hcy.symm hdegc
            hFC1_1 (by omega) C hcout with hHc | ⟨P, hP0, hP6, hPsub, hPsurj⟩
        · exact hasHamPathFromNuCellA_of_hamStart hcA hHc
        · have hdec2 : degC G C1 c = 2 := by
            have h1 := hdeg_star.1 ⟨c, hcC⟩
            have hc_eq : (⟨c, hcC⟩ : (C1 : Set V)) = w := hw_eq.symm
            have h3 : H.degree w = degC G C1 c := by rw [hw_eq]; exact hdeg_eq ⟨c, hcC⟩
            rw [← h3]
            have h4 : H.degree w ≤ 2 := by rw [hc_eq, hw2] at h1; exact h1
            have h5 := hmin2 w
            omega
          have hdex : degC G C1 x.1 = 2 := by rw [← hdeg_eq x]; exact hdx2
          have hdey : degC G C1 y.1 = 2 := by rw [← hdeg_eq y]; exact hdy2
          have hother : ∀ v ∈ C1, v ≠ x.1 → v ≠ y.1 → v ≠ c → 3 ≤ degC G C1 v := fun v hv hvx hvy hvc => by
            apply (resid_degC_bounds hres hv).2.2.1
            change v ∉ A; rw [hAeq]; simp [hvx, hvy, hvc]
          let P6 : PathVec G 6 := pathVecCongr (by omega) P
          have hP6_0 : P6.f 0 = x.1 := by simpa [P6, pathVecCongr] using hP0
          have hP6_6 : P6.f 6 = y.1 := by
            show P.f ⟨6, by rw [hVcard]; omega⟩ = y.1
            convert hP6; rw [hVcard]
          exact h10_eight_threeDeg2_of_path hxA hyA hcA x.2 y.2 hcC hxy hcx.symm hcy.symm hC1card
            htough hdex hdey hdec2 hother P6 hP6_0 hP6_6 (fun i => hPsub ⟨i.1, by omega⟩) (fun v hv => by
              obtain ⟨i, hi⟩ := hPsurj v hv; exact ⟨⟨i.1, by omega⟩, hi⟩)

end WOWII190
