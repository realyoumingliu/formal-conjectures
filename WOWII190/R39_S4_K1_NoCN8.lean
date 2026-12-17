import WOWII190.R39_S4_K1_NoCN7

/-!
# `R39_S4_K1_NoCN8.lean` — Unconditional closure of `{4,7}` + disconnected-fibre elimination for `{5,8},{5,9},{6,8}`

Main results (0 sorry, no `native_decide`, axioms ⊆ `{propext, Classical.choice, Quot.sound}`):

1. `nc8_traceable_47` — Unconditional closure of the `(4, 7)` cell under `Ls G < 8`.
2. `nc8_connected_of_hLs_58_59_68` — In the `{5, 8}`, `{5, 9}`, `{6, 8}` cells under `Ls G < 8`,
   the larger (`8`- or `9`-vertex) fibre `Y` MUST induce a connected graph (otherwise `Y = Y₁ ⊔ Y₂`
   with `(|Y₁|, |Y₂|) ∈ {(4,4), (4,5)}` yields a CDS of `G` of size `≤ n - 8`, contradicting `Ls G < 8`).
3. `delZ_s4_k1_noCN8_reduced` — Residual reduction of `hE1_notuz_rest` to only **6** remaining
   unordered cells: `{4,8},{4,9},{4,10},{5,8},{5,9},{6,8}` (with `(G.induce Y).Connected` guaranteed
   for `{5,8},{5,9},{6,8}`).
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma isDomSet_of_mem_or_adj_nc8 (G : SimpleGraph V) [DecidableRel G.Adj] {D : Finset V}
    (h : ∀ v : V, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) : IsDomSet G D := fun v => by
  rcases h v with hv | ⟨d, hd, hadj⟩
  · exact ⟨v, hv, Finset.mem_insert_self v _⟩
  · exact ⟨d, hd, Finset.mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hadj.symm)⟩

omit [Fintype V] [DecidableEq V] in
private lemma isConnectedSet_singleton_nc8 (G : SimpleGraph V) (x : V) :
    IsConnectedSet G {x} :=
  ⟨⟨x, Finset.mem_singleton_self x⟩, fun a ha b hb => by
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
    exact ⟨SimpleGraph.Walk.nil, fun w hw => by simpa using hw⟩⟩

/-! ## Part 1 — Unconditional closure of the `(4, 7)` cell -/

omit [Fintype V] [DecidableEq V] in
/-- A `4`-vertex fibre with internal `δ ≥ 2` and a Hamiltonian `4`-cycle has a spanning path
between any two cycle-adjacent vertices. -/
private lemma nc8_path4_of_cyc_adj (G : SimpleGraph V) (X : Finset V)
    (D : CycleVec (G.induce (X : Set V)) 4) :
    ∃ P : PathVec G 3, P.f 0 = (D.f 0).1 ∧ P.f (Fin.last 3) = (D.f 1).1 ∧ ∀ i, P.f i ∈ X := by
  have cadj : ∀ a b : Fin 4, (a.1 + 1) % 4 = b.1 → G.Adj (D.f a).1 (D.f b).1 := by
    intro a b h
    have hadj := D.adj a
    have hidx : (⟨(a.1 + 1) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = b := Fin.ext h
    rw [hidx] at hadj
    exact SimpleGraph.induce_adj.mp hadj
  let p : Fin 4 → Fin 4 := ![0, 3, 2, 1]
  have hp : Function.Injective p := by decide
  refine ⟨⟨fun i => (D.f (p i)).1, fun _ _ h => hp (D.inj (Subtype.ext h)), fun i => by
    fin_cases i <;> simp [p, Matrix.cons_val_zero]
    · exact (cadj 3 0 (by decide)).symm
    · exact (cadj 2 3 (by decide)).symm
    · exact (cadj 1 2 (by decide)).symm⟩, rfl,
    congrArg (fun k => (D.f (p k)).1) (Fin.ext rfl), fun i => (D.f (p i)).2⟩

omit [Fintype V] in
/-- In a `4`-vertex clique `X`, any two distinct vertices `a, b ∈ X` are connected by a spanning
path of `X`. -/
private lemma nc8_path4_of_clique (G : SimpleGraph V) (X : Finset V) (hX4 : X.card = 4)
    (hclique : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.Adj x y)
    (a b : V) (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) :
    ∃ P : PathVec G 3, P.f 0 = a ∧ P.f (Fin.last 3) = b ∧ ∀ i, P.f i ∈ X := by
  have hrem : ((X.erase a).erase b).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
        Finset.card_erase_of_mem ha, hX4]
  obtain ⟨w1, w2, hw12, hreq⟩ := Finset.card_eq_two.mp hrem
  have hw1m : w1 ∈ (X.erase a).erase b := hreq ▸ Finset.mem_insert_self w1 {w2}
  have hw2m : w2 ∈ (X.erase a).erase b := hreq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w2)
  have hw1b : w1 ≠ b := (Finset.mem_erase.mp hw1m).1
  have hw1a : w1 ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hw1m).2).1
  have hw1X : w1 ∈ X := (Finset.mem_erase.mp (Finset.mem_erase.mp hw1m).2).2
  have hw2b : w2 ≠ b := (Finset.mem_erase.mp hw2m).1
  have hw2a : w2 ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hw2m).2).1
  have hw2X : w2 ∈ X := (Finset.mem_erase.mp (Finset.mem_erase.mp hw2m).2).2
  let q : Fin 4 → V := ![a, w1, w2, b]
  have hqinj : Function.Injective q := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [q] at hij ⊢
    all_goals first | exact absurd hij hw1a.symm | exact absurd hij hw2a.symm | exact absurd hij hab
                    | exact absurd hij hw1a | exact absurd hij hw12 | exact absurd hij hw1b
                    | exact absurd hij hw2a | exact absurd hij hw12.symm | exact absurd hij hw2b
                    | exact absurd hij hab.symm | exact absurd hij hw1b.symm | exact absurd hij hw2b.symm
  refine ⟨⟨q, hqinj, fun i => by
    fin_cases i <;> simp [q]
    · exact hclique a ha w1 hw1X hw1a.symm
    · exact hclique w1 hw1X w2 hw2X hw12
    · exact hclique w2 hw2X b hb hw2b⟩, rfl, rfl, fun i => by
    fin_cases i <;> simp [q] <;> assumption⟩

/-- **Unconditional closure of the `(4, 7)` cell under `Ls G < 8`.** -/
theorem nc8_traceable_47 (G : SimpleGraph V) [DecidableRel G.Adj]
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
    (h0eq : (delZ_s4_cutFiber z S f (0 : Fin 2)).card = 4)
    (h1eq : (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 7) :
    IsTraceable G := by
  classical
  let X := delZ_s4_cutFiber z S f (0 : Fin 2)
  let Y := delZ_s4_cutFiber z S f (1 : Fin 2)
  change X.card = 4 at h0eq
  change Y.card = 7 at h1eq
  obtain ⟨u, huz_ne, hSu, hzX, hzY, huX, huY, hdisj, hpart, hcard, hnoXY, _, _,
    hXmin2, hYmin2⟩ := delZ_s4_k1_setup G z hrest S hzS hS1 f hf hno
  change X.card + Y.card + 2 = Fintype.card V at hcard
  have hnotuz' : ¬ G.Adj u z := hnotuz u hSu
  have hX_nez : ∀ v ∈ X, v ≠ z := fun v hv h => by have : z ∈ X := h ▸ hv; exact hzX this
  have hY_nez : ∀ v ∈ Y, v ≠ z := fun v hv h => by have : z ∈ Y := h ▸ hv; exact hzY this
  change ∀ v ∈ X, 2 ≤ (G.neighborFinset v ∩ X).card at hXmin2
  -- `Y` has no common neighbor of `u` and `z` (since `|Y| = 7 ≥ 5` and `|X| = 4 ≥ 4`).
  have hnoCNY : ∀ v ∈ Y, ¬ (G.Adj v u ∧ G.Adj v z) :=
    delZ_s4_k1_noCN_fibre1 G z u S hSu f hnocn (by change 5 ≤ Y.card; omega) (by change 4 ≤ X.card; omega)
  obtain ⟨_, _, hspX, hspY, _, _, _, _, _, _, _, _⟩ :=
    delZ_s4_k1_struct G z u huz_ne X Y hzX hzY huX huY hdisj hpart hnoXY hrest hdz hXmin2 hYmin2
  -- Internal degree of `Y` is ≥ 3, and two-anchor sum holds on `Y`.
  have hYint : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card := by
    intro v hv
    have h1 := hspY v hv
    have h2 := hrest v (hY_nez v hv)
    have hle1 : (G.neighborFinset v ∩ ({u, z} : Finset V)).card ≤ 1 := by
      by_contra hcon
      have hsub : G.neighborFinset v ∩ ({u, z} : Finset V) ⊆ {u, z} := Finset.inter_subset_right
      have hpair : ({u, z} : Finset V).card = 2 := Finset.card_pair huz_ne
      have heq : G.neighborFinset v ∩ ({u, z} : Finset V) = {u, z} :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hu_m : u ∈ G.neighborFinset v ∩ ({u, z} : Finset V) := by rw [heq]; simp
      have hz_m : z ∈ G.neighborFinset v ∩ ({u, z} : Finset V) := by rw [heq]; simp
      exact hnoCNY v hv ⟨(G.mem_neighborFinset v u).mp (Finset.mem_inter.mp hu_m).1,
        (G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hz_m).1⟩
    omega
  have hYsum : ∀ v ∈ Y, 4 ≤ (G.neighborFinset v ∩ Y).card
      + (if v ∈ G.neighborFinset u ∩ Y then 1 else 0)
      + (if v ∈ G.neighborFinset z ∩ Y then 1 else 0) := fun v hv =>
    nc3_degsum_of_ext G Y u z v hv (hrest v (hY_nez v hv)) (hspY v hv) (hnoCNY v hv)
  -- Every vertex of `X` is an anchor (`u`-neighbor or `z`-neighbor), since `|N(v) ∩ X| ≤ 3`.
  have hXanc : ∀ v ∈ X, G.Adj v u ∨ G.Adj v z := by
    intro v hv
    have h1 := hspX v hv
    have h2 := hrest v (hX_nez v hv)
    have hle3 : (G.neighborFinset v ∩ X).card ≤ 3 := by
      have hsub : G.neighborFinset v ∩ X ⊆ X.erase v := fun w hw =>
        Finset.mem_erase.mpr ⟨fun heq => G.loopless.irrefl v (heq ▸ (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1),
          (Finset.mem_inter.mp hw).2⟩
      have h3 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hv, h0eq] at h3; exact h3
    have hpos : 0 < (G.neighborFinset v ∩ ({u, z} : Finset V)).card := by omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    obtain ⟨hvw, hwuz⟩ := Finset.mem_inter.mp hw
    have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hvw
    rcases Finset.mem_insert.mp hwuz with rfl | h'
    · exact Or.inl hadj
    · rw [Finset.mem_singleton.mp h'] at hadj; exact Or.inr hadj
  -- `X` carries a Hamiltonian 4-cycle (by Ore: `2 + 2 = 4`).
  obtain ⟨CycX0⟩ := nc2_hamCycle_of_ore_finset G X (by omega) fun a ha b hb _ _ => by
    have := hXmin2 a ha; have := hXmin2 b hb; omega
  have CycX : CycleVec (G.induce (X : Set V)) 4 := h0eq ▸ CycX0
  obtain ⟨_, hanchorY, hrich⟩ :=
    nc3_rich_or G hConn z u huz_ne hnotuz' X Y hzX hzY huX huY hpart hnoXY
      (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
  -- Helper: from a mixed spanning path of `X`, close via `nc4_P7` on `Y`.
  have hclose_from_Xmix : (∃ xz xu : V, xz ∈ X ∧ G.Adj z xz ∧ G.Adj xu u ∧
      ∃ PX : PathVec G 3, PX.f 0 = xz ∧ PX.f (Fin.last 3) = xu ∧ ∀ i, PX.f i ∈ X) →
      IsTraceable G := by
    rintro ⟨xz, xu, hxzX, hzxz, hxuu, PX, hPX0, hPXl, hPXm⟩
    let AY : Finset V := (G.neighborFinset u ∩ Y) ∪ (G.neighborFinset z ∩ Y)
    have hAYY : AY ⊆ Y := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hAYne : AY.Nonempty := by
      rcases hanchorY with ⟨v, hv, hadj⟩ | ⟨v, hv, hadj⟩
      · exact ⟨v, Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr hadj, hv⟩)⟩
      · exact ⟨v, Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr hadj, hv⟩)⟩
    have hAYsum : ∀ v ∈ Y, 4 ≤ (G.neighborFinset v ∩ Y).card + (if v ∈ AY then 1 else 0) := by
      intro v hv
      have h := hYsum v hv
      by_cases hmem : v ∈ AY
      · rw [if_pos hmem]
        have hle1 : (if v ∈ G.neighborFinset u ∩ Y then 1 else 0) +
            (if v ∈ G.neighborFinset z ∩ Y then 1 else 0) ≤ 1 := by
          by_cases hu' : v ∈ G.neighborFinset u ∩ Y
          · have hz' : v ∉ G.neighborFinset z ∩ Y := fun hz'' =>
              hnoCNY v hv ⟨((G.mem_neighborFinset u v).mp (Finset.mem_inter.mp hu').1).symm,
                           ((G.mem_neighborFinset z v).mp (Finset.mem_inter.mp hz'').1).symm⟩
            rw [if_pos hu', if_neg hz']
          · rw [if_neg hu']; split_ifs <;> omega
        omega
      · rw [if_neg hmem]
        have hu' : v ∉ G.neighborFinset u ∩ Y := fun h' => hmem (Finset.mem_union_left _ h')
        have hz' : v ∉ G.neighborFinset z ∩ Y := fun h' => hmem (Finset.mem_union_right _ h')
        rw [if_neg hu', if_neg hz'] at h; exact h
    obtain ⟨ay, hayA, PY0, hPY0head, hPY0m⟩ := nc4_P7 G Y h1eq hYint AY hAYY hAYne hAYsum
    have hkX : (3 : ℕ) = X.card - 1 := by omega
    have hkY : (6 : ℕ) = Y.card - 1 := by omega
    rcases Finset.mem_union.mp hayA with hau | haz
    · refine delZ_s4_k1_rich_splice_path G u z huz_ne X Y hzX huX hzY huY hdisj
        (by omega) (by omega) hcard xz xu hxzX hzxz hxuu
        (nc3_pathCast hkX PX) (by rw [nc3_pathCast_zero hkX PX, hPX0])
        (by rw [nc3_pathCast_last hkX PX, hPXl]) (fun i => nc3_pathCast_mem hkX PX hPXm i)
        (nc3_pathCast hkY PY0) (fun i => nc3_pathCast_mem hkY PY0 hPY0m i) (Or.inl ?_)
      rw [nc3_pathCast_zero hkY PY0, hPY0head]
      exact (G.mem_neighborFinset u ay).mp (Finset.mem_inter.mp hau).1
    · refine delZ_s4_k1_rich_splice_path G u z huz_ne X Y hzX huX hzY huY hdisj
        (by omega) (by omega) hcard xz xu hxzX hzxz hxuu
        (nc3_pathCast hkX PX) (by rw [nc3_pathCast_zero hkX PX, hPX0])
        (by rw [nc3_pathCast_last hkX PX, hPXl]) (fun i => nc3_pathCast_mem hkX PX hPXm i)
        (nc3_pathCast hkY PY0).reverse (fun i => nc3_pathCast_mem hkY PY0 hPY0m i.rev) (Or.inr ?_)
      rw [PathVec.reverse_last, nc3_pathCast_zero hkY PY0, hPY0head]
      exact (G.mem_neighborFinset z ay).mp (Finset.mem_inter.mp haz).1
  -- Branch 1: `X` has a common neighbor `a` of `u` and `z` ⇒ mixed spanning path of `X`.
  by_cases hcnX : ∃ a ∈ X, G.Adj a u ∧ G.Adj a z
  · obtain ⟨a, haX, hau, haz⟩ := hcnX
    have hcardX : Fintype.card (X : Set V) = 4 := (Fintype.card_coe X).trans h0eq
    have hbij : Function.Bijective CycX.f :=
      (Fintype.bijective_iff_injective_and_card CycX.f).mpr ⟨CycX.inj, by rw [Fintype.card_fin, hcardX]⟩
    obtain ⟨r, hr⟩ := hbij.2 ⟨a, haX⟩
    let D := CycX.rotate r
    have hD0 : (D.f 0).1 = a := by
      have h0 : (⟨r.1 % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = r := Fin.ext (Nat.mod_eq_of_lt r.2)
      dsimp [D, CycleVec.rotate]; rw [h0]; exact congrArg Subtype.val hr
    obtain ⟨P, hP0, hPl, hPm⟩ := nc8_path4_of_cyc_adj G X D
    rw [hD0] at hP0
    rcases hXanc (D.f 1).1 (D.f 1).2 with hbu | hbz
    · exact hclose_from_Xmix ⟨a, (D.f 1).1, haX, haz.symm, hbu, P, hP0, hPl, hPm⟩
    · exact hclose_from_Xmix ⟨(D.f 1).1, a, (D.f 1).2, hbz.symm, hau, P.reverse,
        by rw [PathVec.reverse_zero, hPl], by rw [PathVec.reverse_last, hP0], fun i => hPm i.rev⟩
  · -- Branch 2: `X` has NO common neighbor of `u, z` ⇒ `X` is a clique `K₄`!
    push Not at hcnX
    have hXclique : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.Adj x y := by
      intro x hx y hy hxy
      have h1 := hspX x hx
      have h2 := hrest x (hX_nez x hx)
      have hle1 : (G.neighborFinset x ∩ ({u, z} : Finset V)).card ≤ 1 := by
        by_contra hcon
        have hsub : G.neighborFinset x ∩ ({u, z} : Finset V) ⊆ {u, z} := Finset.inter_subset_right
        have hpair : ({u, z} : Finset V).card = 2 := Finset.card_pair huz_ne
        have heq : G.neighborFinset x ∩ ({u, z} : Finset V) = {u, z} :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        have hu_m : u ∈ G.neighborFinset x ∩ ({u, z} : Finset V) := by rw [heq]; simp
        have hz_m : z ∈ G.neighborFinset x ∩ ({u, z} : Finset V) := by rw [heq]; simp
        exact hcnX x hx ((G.mem_neighborFinset x u).mp (Finset.mem_inter.mp hu_m).1)
          ((G.mem_neighborFinset x z).mp (Finset.mem_inter.mp hz_m).1)
      have hsub : G.neighborFinset x ∩ X ⊆ X.erase x := fun w hw =>
        Finset.mem_erase.mpr ⟨fun heq => G.loopless.irrefl x (heq ▸ (G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hw).1),
          (Finset.mem_inter.mp hw).2⟩
      have heq : G.neighborFinset x ∩ X = X.erase x :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hx, h0eq]; omega)
      have hy_m : y ∈ G.neighborFinset x ∩ X := by rw [heq]; exact Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
      exact (G.mem_neighborFinset x y).mp (Finset.mem_inter.mp hy_m).1
    by_cases hXrich : (∃ xz ∈ X, G.Adj xz z) ∧ (∃ xu ∈ X, G.Adj xu u)
    · obtain ⟨⟨xz, hxzX, hxzz⟩, ⟨xu, hxuX, hxuu⟩⟩ := hXrich
      have hne : xz ≠ xu := fun h => hcnX xz hxzX (h ▸ hxuu) hxzz
      obtain ⟨P, hP0, hPl, hPm⟩ := nc8_path4_of_clique G X h0eq hXclique xz xu hxzX hxuX hne
      exact hclose_from_Xmix ⟨xz, xu, hxzX, hxzz.symm, hxuu, P, hP0, hPl, hPm⟩
    · -- `X = K₄` is NOT rich; cannot be all `z`-neighbors (`deg z < 4 = |X|`), so ALL vertices of `X` are `u`-neighbors!
      have hXnoZ : ∀ v ∈ X, ¬ G.Adj v z := by
        intro v hv hvz
        have hnoU : ∀ w ∈ X, ¬ G.Adj w u := fun w hw hwu => hXrich ⟨⟨v, hv, hvz⟩, ⟨w, hw, hwu⟩⟩
        have hsub : X ⊆ G.neighborFinset z := fun w hw =>
          (G.mem_neighborFinset z w).mpr ((hXanc w hw).resolve_left (hnoU w hw)).symm
        have h1 := Finset.card_le_card hsub
        rw [G.card_neighborFinset_eq_degree, h0eq] at h1; omega
      have hXallU : ∀ v ∈ X, G.Adj v u := fun v hv => (hXanc v hv).resolve_right (hXnoZ v hv)
      -- Thus `Y` MUST be rich!
      have hYrich : (∃ yu ∈ Y, G.Adj u yu) ∧ (∃ yz ∈ Y, G.Adj z yz) := by
        rcases hrich with ⟨_, ⟨xz, hxzX, hzxz⟩⟩ | hY
        · exact absurd hzxz.symm (hXnoZ xz hxzX)
        · exact hY
      obtain ⟨⟨yu0, hyu0Y, huyu0⟩, ⟨yz0, hyz0Y, hzyz0⟩⟩ := hYrich
      obtain ⟨x0, hx0X⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
      have hx0u : G.Adj x0 u := hXallU x0 hx0X
      -- `Y` MUST have a 7-cycle (else `nc7_noCycle_cds2` + `{x0}` dominating `X = K₄` gives a 5-vertex CDS!).
      have hCycY : Nonempty (CycleVec (G.induce (Y : Set V)) 7) := by
        by_contra hnocyc
        obtain ⟨a, b, haY, hbY, hab, hdega3, hdomY⟩ := nc7_noCycle_cds2 G Y h1eq hYint hnocyc
        have ha_uz : G.Adj a u ∨ G.Adj a z := by
          have h := hYsum a haY
          rw [hdega3] at h
          by_contra hno; push Not at hno
          have hu' : a ∉ G.neighborFinset u ∩ Y := fun hm =>
            hno.1 ((G.mem_neighborFinset u a).mp (Finset.mem_inter.mp hm).1).symm
          have hz' : a ∉ G.neighborFinset z ∩ Y := fun hm =>
            hno.2 ((G.mem_neighborFinset z a).mp (Finset.mem_inter.mp hm).1).symm
          rw [if_neg hu', if_neg hz'] at h; omega
        have hdomX : ∀ v ∈ X, v = x0 ∨ G.Adj x0 v := fun v hv => by
          by_cases h : v = x0
          · exact Or.inl h
          · exact Or.inr (hXclique x0 hx0X v hv (Ne.symm h))
        rcases ha_uz with hau | haz
        · -- `D = {yz0, b, a, u, x0}` (size ≤ 5 = 13 - 8)
          let D0 : Finset V := insert b (insert a (insert u {x0}))
          have hD0_conn : IsConnectedSet G D0 :=
            isConnectedSet_insert_of_adj G
              (isConnectedSet_insert_of_adj G
                (isConnectedSet_insert_of_adj G (isConnectedSet_singleton_nc8 G x0)
                  (Finset.mem_singleton_self _) hx0u.symm)
                (Finset.mem_insert_self _ _) hau)
              (Finset.mem_insert_self _ _) hab.symm
          have hD0_card : D0.card ≤ 4 := by
            dsimp only [D0]
            have h1 := Finset.card_insert_le b (insert a (insert u {x0}))
            have h2 := Finset.card_insert_le a (insert u {x0})
            have h3 := Finset.card_insert_le u {x0}
            rw [Finset.card_singleton] at h3; omega
          let D : Finset V := insert yz0 D0
          have hD_conn : IsConnectedSet G D := by
            rcases hdomY yz0 hyz0Y with rfl | rfl | hayz | hbyz
            · have : D = D0 := Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              rw [this]; exact hD0_conn
            · have : D = D0 := Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)
              rw [this]; exact hD0_conn
            · exact isConnectedSet_insert_of_adj G hD0_conn
                (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hayz.symm
            · exact isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_insert_self _ _) hbyz.symm
          have hD_card : D.card ≤ 5 := by dsimp only [D]; have := Finset.card_insert_le yz0 D0; omega
          refine delZ_s4_cds_contra G hLs (by omega) D (by omega) hD_conn
            (isDomSet_of_mem_or_adj_nc8 G fun v => ?_)
          by_cases hvz : v = z
          · exact Or.inr ⟨yz0, Finset.mem_insert_self _ _, hvz ▸ hzyz0.symm⟩
          · by_cases hvu : v = u
            · rw [hvu]; exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
            · rcases hpart v hvz hvu with hvX | hvY
              · rcases hdomX v hvX with rfl | hxv
                · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
                · exact Or.inr ⟨x0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))), hxv⟩
              · rcases hdomY v hvY with rfl | rfl | hav | hbv
                · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
                · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                · exact Or.inr ⟨a, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), hav⟩
                · exact Or.inr ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hbv⟩
        · -- `D = {a, b, yu0, u, x0}` (size ≤ 5 = 13 - 8)
          let D1 : Finset V := insert yu0 (insert u {x0})
          have hD1_conn : IsConnectedSet G D1 :=
            isConnectedSet_insert_of_adj G
              (isConnectedSet_insert_of_adj G (isConnectedSet_singleton_nc8 G x0)
                (Finset.mem_singleton_self _) hx0u.symm)
              (Finset.mem_insert_self _ _) huyu0.symm
          let D : Finset V := insert a (insert b D1)
          have hD_conn : IsConnectedSet G D := by
            rcases hdomY yu0 hyu0Y with rfl | rfl | hayu | hbyu
            · have h1 := isConnectedSet_insert_of_adj G hD1_conn (Finset.mem_insert_self _ _) hab.symm
              have heq : D = insert b D1 :=
                Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              rw [heq]; exact h1
            · have h1 := isConnectedSet_insert_of_adj G hD1_conn (Finset.mem_insert_self _ _) hab
              have heq : D = insert a D1 := by
                dsimp [D]; rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
              rw [heq]; exact h1
            · have h1 := isConnectedSet_insert_of_adj G hD1_conn (Finset.mem_insert_self _ _) hayu
              have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self _ _) hab.symm
              rwa [Finset.insert_comm b a D1] at h2
            · have h1 := isConnectedSet_insert_of_adj G hD1_conn (Finset.mem_insert_self _ _) hbyu
              exact isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self _ _) hab
          have hD_card : D.card ≤ 5 := by
            dsimp only [D, D1]
            have h1 := Finset.card_insert_le a (insert b (insert yu0 (insert u {x0})))
            have h2 := Finset.card_insert_le b (insert yu0 (insert u {x0}))
            have h3 := Finset.card_insert_le yu0 (insert u {x0})
            have h4 := Finset.card_insert_le u {x0}
            rw [Finset.card_singleton] at h4; omega
          refine delZ_s4_cds_contra G hLs (by omega) D (by omega) hD_conn
            (isDomSet_of_mem_or_adj_nc8 G fun v => ?_)
          by_cases hvz : v = z
          · exact Or.inr ⟨a, Finset.mem_insert_self _ _, hvz ▸ haz⟩
          · by_cases hvu : v = u
            · rw [hvu]; exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
            · rcases hpart v hvz hvu with hvX | hvY
              · rcases hdomX v hvX with rfl | hxv
                · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
                · exact Or.inr ⟨x0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))), hxv⟩
              · rcases hdomY v hvY with rfl | rfl | hav | hbv
                · exact Or.inl (Finset.mem_insert_self _ _)
                · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                · exact Or.inr ⟨a, Finset.mem_insert_self _ _, hav⟩
                · exact Or.inr ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hbv⟩
      -- Now `Y` has a 7-cycle `CycY` ⇒ `nc7_P7_ham` gives a mixed path of `Y`, splice with `X`!
      obtain ⟨CycY⟩ := hCycY
      have hdisjAY : Disjoint (G.neighborFinset u ∩ Y) (G.neighborFinset z ∩ Y) := by
        rw [Finset.disjoint_left]; intro v hvu hvz
        exact hnoCNY v (Finset.mem_inter.mp hvu).2
          ⟨((G.mem_neighborFinset u v).mp (Finset.mem_inter.mp hvu).1).symm,
           ((G.mem_neighborFinset z v).mp (Finset.mem_inter.mp hvz).1).symm⟩
      obtain ⟨yz, hyz, yu, hyu, PY0, hPY0_0, hPY0_l, hPY0_m⟩ := nc7_P7_ham G Y h1eq CycY
        (G.neighborFinset u ∩ Y) (G.neighborFinset z ∩ Y)
        Finset.inter_subset_right Finset.inter_subset_right hdisjAY
        ⟨yu0, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u yu0).mpr huyu0, hyu0Y⟩⟩
        ⟨yz0, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z yz0).mpr hzyz0, hyz0Y⟩⟩
        hYsum
      obtain ⟨PX, hPX0, hPXm⟩ := nc2_hamPath_start G X CycX0 (by omega) x0 hx0X
      have hkY : (6 : ℕ) = Y.card - 1 := by omega
      exact delZ_s4_k1_rich_splice_path G u z huz_ne Y X hzY huY hzX huX hdisj.symm
        (by omega) (by omega) (by omega) yz yu (Finset.mem_inter.mp hyz).2
        ((G.mem_neighborFinset z yz).mp (Finset.mem_inter.mp hyz).1)
        ((G.mem_neighborFinset u yu).mp (Finset.mem_inter.mp hyu).1).symm
        (nc3_pathCast hkY PY0) (by rw [nc3_pathCast_zero hkY PY0, hPY0_0])
        (by rw [nc3_pathCast_last hkY PY0, hPY0_l]) (fun i => nc3_pathCast_mem hkY PY0 hPY0_m i)
        PX hPXm (Or.inl (hPX0.symm ▸ hx0u.symm))

/-! ## Part 2 — Disconnected `8`/`9`-fibre elimination in `{5,8}`, `{5,9}`, `{6,8}` -/

/-- Any `δ ≥ 3` fibre `B` of size `4`, `5`, or `6` has:
- for any single `x0 ∈ B`, a CDS `D ⊆ B` with `x0 ∈ D` and `D.card ≤ (if B.card = 4 then 1 else 2)`;
- for any two `x1, x2 ∈ B`, a CDS `D ⊆ B` with `x1, x2 ∈ D` and `D.card ≤ (if B.card = 4 then 2 else 3)`. -/
private lemma nc8_block_cds1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (hB4 : 4 ≤ B.card) (hB6 : B.card ≤ 6)
    (hdeg : ∀ v ∈ B, 3 ≤ (G.neighborFinset v ∩ B).card)
    (x0 : V) (hx0 : x0 ∈ B) :
    ∃ D : Finset V, D ⊆ B ∧ x0 ∈ D ∧ D.card ≤ (if B.card = 4 then 1 else 2) ∧
      IsConnectedSet G D ∧ ∀ v ∈ B, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
  by_cases h4 : B.card = 4
  · refine ⟨{x0}, Finset.singleton_subset_iff.mpr hx0, Finset.mem_singleton_self _,
      by rw [if_pos h4, Finset.card_singleton], isConnectedSet_singleton_nc8 G x0, fun v hv => ?_⟩
    by_cases hvx : v = x0
    · exact Or.inl (Finset.mem_singleton.mpr hvx)
    · have hsub : G.neighborFinset x0 ∩ B ⊆ B.erase x0 := fun w hw =>
        Finset.mem_erase.mpr ⟨fun heq => by
          have hadj : G.Adj x0 w := (G.mem_neighborFinset x0 w).mp (Finset.mem_inter.mp hw).1
          exact G.loopless.irrefl x0 (heq ▸ hadj),
          (Finset.mem_inter.mp hw).2⟩
      have heq : G.neighborFinset x0 ∩ B = B.erase x0 :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hx0, h4]; exact hdeg x0 hx0)
      have hvm : v ∈ G.neighborFinset x0 ∩ B := by rw [heq]; exact Finset.mem_erase.mpr ⟨hvx, hv⟩
      exact Or.inr ⟨x0, Finset.mem_singleton_self _, (G.mem_neighborFinset x0 v).mp (Finset.mem_inter.mp hvm).1⟩
  · obtain ⟨D, hsub, hx0D, hDc, hconn, hdom⟩ := nc7_cds_of_size567 G B (by omega) (by omega) hdeg x0 hx0
    rw [if_pos (by omega)] at hDc
    exact ⟨D, hsub, hx0D, by rw [if_neg h4]; exact hDc, hconn, hdom⟩

private lemma nc8_block_cds2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (hB4 : 4 ≤ B.card) (hB6 : B.card ≤ 6)
    (hdeg : ∀ v ∈ B, 3 ≤ (G.neighborFinset v ∩ B).card)
    (x1 x2 : V) (hx1 : x1 ∈ B) (hx2 : x2 ∈ B) :
    ∃ D : Finset V, D ⊆ B ∧ x1 ∈ D ∧ x2 ∈ D ∧ D.card ≤ (if B.card = 4 then 2 else 3) ∧
      IsConnectedSet G D ∧ ∀ v ∈ B, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
  obtain ⟨D0, hsub0, hx1D0, hD0c, hconn0, hdom0⟩ := nc8_block_cds1 G B hB4 hB6 hdeg x1 hx1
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

/-- **Three-block CDS contradiction**: if `V \ {u, z}` splits into three mutually non-adjacent
`δ ≥ 3` blocks `B0, B1, B2` of sizes in `{4, 5, 6}` with `(B0, B1, B2)` having sizes
`(5, 4, 4)`, `(6, 4, 4)`, or `(5, 4, 5)` (i.e., `{5,8}`, `{6,8}`, `{5,9}` with disconnected `Y`),
then `G` has a CDS of size `≤ n - 8`, contradicting `Ls G < 8`. -/
private lemma nc8_three_block_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (u z : V) (huz : u ≠ z) (hnotuz : ¬ G.Adj u z)
    (B0 B1 B2 : Finset V)
    (huz0 : u ∉ B0 ∧ z ∉ B0) (huz1 : u ∉ B1 ∧ z ∉ B1) (huz2 : u ∉ B2 ∧ z ∉ B2)
    (hpart : ∀ w : V, w ≠ z → w ≠ u → w ∈ B0 ∨ w ∈ B1 ∨ w ∈ B2)
    (hno01 : ∀ a ∈ B0, ∀ b ∈ B1, ¬ G.Adj a b)
    (hno02 : ∀ a ∈ B0, ∀ b ∈ B2, ¬ G.Adj a b)
    (hno12 : ∀ a ∈ B1, ∀ b ∈ B2, ¬ G.Adj a b)
    (hlo0 : 4 ≤ B0.card) (hhi0 : B0.card ≤ 6)
    (hlo1 : 4 ≤ B1.card) (hhi1 : B1.card ≤ 6)
    (hlo2 : 4 ≤ B2.card) (hhi2 : B2.card ≤ 6)
    (hdeg0 : ∀ v ∈ B0, 3 ≤ (G.neighborFinset v ∩ B0).card)
    (hdeg1 : ∀ v ∈ B1, 3 ≤ (G.neighborFinset v ∩ B1).card)
    (hdeg2 : ∀ v ∈ B2, 3 ≤ (G.neighborFinset v ∩ B2).card)
    (hbud : (if B0.card = 4 then 1 else 2) + (if B1.card = 4 then 1 else 2) +
            (if B2.card = 4 then 1 else 2) + 3 ≤ Fintype.card V - 8)
    (hn11 : 11 ≤ Fintype.card V)
    (hLs : Ls G < 8) : False := by
  classical
  -- Helper: from a rich block `R` and two other blocks `A, C` (each anchored to `{u, z}`), build a CDS.
  have hof_rich : ∀ (R A C : Finset V),
      4 ≤ R.card → R.card ≤ 6 → 4 ≤ A.card → A.card ≤ 6 → 4 ≤ C.card → C.card ≤ 6 →
      (∀ v ∈ R, 3 ≤ (G.neighborFinset v ∩ R).card) →
      (∀ v ∈ A, 3 ≤ (G.neighborFinset v ∩ A).card) →
      (∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card) →
      (∀ w : V, w ≠ z → w ≠ u → w ∈ R ∨ w ∈ A ∨ w ∈ C) →
      (∃ ru ∈ R, G.Adj u ru) → (∃ rz ∈ R, G.Adj z rz) →
      (∃ a ∈ A, G.Adj u a ∨ G.Adj z a) →
      (∃ c ∈ C, G.Adj u c ∨ G.Adj z c) →
      (if R.card = 4 then 1 else 2) + (if A.card = 4 then 1 else 2) +
      (if C.card = 4 then 1 else 2) + 3 ≤ Fintype.card V - 8 →
      False := by
    intro R A C hR4 hR6 hA4 hA6 hC4 hC6 hdR hdA hdC hpt ⟨ru, hruR, huru⟩ ⟨rz, hrzR, hzrz⟩
      ⟨a, haA, hauz⟩ ⟨c, hcC, hcuz⟩ hb
    obtain ⟨DR, _, hruDR, hrzDR, hDRc, hDRconn, hDRdom⟩ := nc8_block_cds2 G R hR4 hR6 hdR ru rz hruR hrzR
    obtain ⟨DA, _, haDA, hDAc, hDAconn, hDAdom⟩ := nc8_block_cds1 G A hA4 hA6 hdA a haA
    obtain ⟨DC, _, hcDC, hDCc, hDCconn, hDCdom⟩ := nc8_block_cds1 G C hC4 hC6 hdC c hcC
    let D0 : Finset V := insert z (insert u DR)
    have hD0_conn : IsConnectedSet G D0 :=
      isConnectedSet_insert_of_adj G
        (isConnectedSet_insert_of_adj G hDRconn hruDR huru)
        (Finset.mem_insert_of_mem hrzDR) hzrz
    have huD0 : u ∈ D0 := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hzD0 : z ∈ D0 := Finset.mem_insert_self _ _
    have hunion_conn : ∀ (D1 D2 : Finset V), IsConnectedSet G D1 → IsConnectedSet G D2 →
        (∃ x ∈ D1, ∃ y ∈ D2, G.Adj x y) → IsConnectedSet G (D1 ∪ D2) := by
      intro D1 D2 h1 h2 ⟨x, hx, y, hy, hxy⟩
      refine ⟨⟨x, Finset.mem_union_left _ hx⟩, fun p hp q hq => ?_⟩
      have hto_x : ∀ t ∈ D1 ∪ D2, ReachIn G (D1 ∪ D2) t x := fun t ht => by
        rcases Finset.mem_union.mp ht with ht1 | ht2
        · obtain ⟨W, hW⟩ := h1.2 t ht1 x hx
          exact ⟨W, fun w hw => Finset.mem_union_left _ (hW w hw)⟩
        · obtain ⟨W, hW⟩ := h2.2 t ht2 y hy
          exact rIn_trans G _ ⟨W, fun w hw => Finset.mem_union_right _ (hW w hw)⟩
            (rIn_step G _ (Finset.mem_union_right _ hy) (Finset.mem_union_left _ hx) hxy.symm)
      exact rIn_trans G _ (hto_x p hp) (rIn_symm G _ (hto_x q hq))
    have hD0A_conn : IsConnectedSet G (D0 ∪ DA) := hunion_conn D0 DA hD0_conn hDAconn (by
      rcases hauz with h | h
      · exact ⟨u, huD0, a, haDA, h⟩
      · exact ⟨z, hzD0, a, haDA, h⟩)
    let D : Finset V := (D0 ∪ DA) ∪ DC
    have hD_conn : IsConnectedSet G D := hunion_conn (D0 ∪ DA) DC hD0A_conn hDCconn (by
      rcases hcuz with h | h
      · exact ⟨u, Finset.mem_union_left _ huD0, c, hcDC, h⟩
      · exact ⟨z, Finset.mem_union_left _ hzD0, c, hcDC, h⟩)
    have hD_card : D.card ≤ Fintype.card V - 8 := by
      dsimp only [D, D0]
      have h1 := Finset.card_union_le (insert z (insert u DR) ∪ DA) DC
      have h2 := Finset.card_union_le (insert z (insert u DR)) DA
      have h3 := Finset.card_insert_le z (insert u DR)
      have h4 := Finset.card_insert_le u DR
      split_ifs at hDRc hDAc hDCc hb <;> omega
    refine delZ_s4_cds_contra G hLs hn11 D hD_card hD_conn (isDomSet_of_mem_or_adj_nc8 G fun v => ?_)
    by_cases hvz : v = z
    · exact Or.inl (hvz ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hzD0))
    · by_cases hvu : v = u
      · exact Or.inl (hvu ▸ Finset.mem_union_left _ (Finset.mem_union_left _ huD0))
      · rcases hpt v hvz hvu with hvR | hvA | hvC
        · rcases hDRdom v hvR with h | ⟨d, hd, hadj⟩
          · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))))
          · exact Or.inr ⟨d, Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd))), hadj⟩
        · rcases hDAdom v hvA with h | ⟨d, hd, hadj⟩
          · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          · exact Or.inr ⟨d, Finset.mem_union_left _ (Finset.mem_union_right _ hd), hadj⟩
        · rcases hDCdom v hvC with h | ⟨d, hd, hadj⟩
          · exact Or.inl (Finset.mem_union_right _ h)
          · exact Or.inr ⟨d, Finset.mem_union_right _ hd, hadj⟩
  -- Helper: every block has an anchor to `{u, z}`, and at least one of `B0, B1, B2` is rich (by connectivity of `G`).
  have hex_leave : ∀ (L : Finset V) (a b : V), a ∈ L → b ∉ L → ∃ x ∈ L, ∃ t ∉ L, G.Adj x t := by
    intro L a b ha hb
    obtain ⟨Wwalk⟩ := hConn a b
    have aux : ∀ {x y : V} (W : G.Walk x y), x ∈ L → y ∉ L → ∃ p ∈ L, ∃ q ∉ L, G.Adj p q := by
      intro x y W; induction W with
      | nil => intro hx hy; exact absurd hx hy
      | @cons u1 v1 w1 hadj _ ih =>
        intro hu1 hw1
        by_cases hv1 : v1 ∈ L
        · exact ih hv1 hw1
        · exact ⟨u1, hu1, v1, hv1, hadj⟩
    exact aux Wwalk ha hb
  have hanc_blk : ∀ (B O1 O2 : Finset V), B.Nonempty → u ∉ B → z ∉ B →
      (∀ w : V, w ≠ z → w ≠ u → w ∈ B ∨ w ∈ O1 ∨ w ∈ O2) →
      (∀ a ∈ B, ∀ b ∈ O1, ¬ G.Adj a b) → (∀ a ∈ B, ∀ b ∈ O2, ¬ G.Adj a b) →
      ∃ b ∈ B, G.Adj u b ∨ G.Adj z b := by
    intro B O1 O2 ⟨b0, hb0⟩ huB hzB hpt hno1 hno2
    obtain ⟨x, hxB, t, htB, hxt⟩ := hex_leave B b0 u hb0 huB
    by_cases htu : t = u
    · exact ⟨x, hxB, Or.inl (htu ▸ hxt).symm⟩
    · by_cases htz : t = z
      · exact ⟨x, hxB, Or.inr (htz ▸ hxt).symm⟩
      · exfalso
        rcases hpt t htz htu with htB' | ht1 | ht2
        · exact htB htB'
        · exact hno1 x hxB t ht1 hxt
        · exact hno2 x hxB t ht2 hxt
  have ha0 := hanc_blk B0 B1 B2 (Finset.card_pos.mp (by omega)) huz0.1 huz0.2 hpart hno01 hno02
  have ha1 := hanc_blk B1 B0 B2 (Finset.card_pos.mp (by omega)) huz1.1 huz1.2
    (fun w hz hu => by rcases hpart w hz hu with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h))
    (fun a ha b hb h => hno01 b hb a ha h.symm) hno12
  have ha2 := hanc_blk B2 B0 B1 (Finset.card_pos.mp (by omega)) huz2.1 huz2.2
    (fun w hz hu => by rcases hpart w hz hu with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h)
    (fun a ha b hb h => hno02 b hb a ha h.symm) (fun a ha b hb h => hno12 b hb a ha h.symm)
  -- At least one of `B0, B1, B2` is rich (otherwise `u`-side and `z`-side are disconnected!).
  by_cases hr0 : (∃ x ∈ B0, G.Adj u x) ∧ (∃ x ∈ B0, G.Adj z x)
  · exact hof_rich B0 B1 B2 hlo0 hhi0 hlo1 hhi1 hlo2 hhi2 hdeg0 hdeg1 hdeg2 hpart hr0.1 hr0.2 ha1 ha2 hbud
  · by_cases hr1 : (∃ x ∈ B1, G.Adj u x) ∧ (∃ x ∈ B1, G.Adj z x)
    · exact hof_rich B1 B0 B2 hlo1 hhi1 hlo0 hhi0 hlo2 hhi2 hdeg1 hdeg0 hdeg2
        (fun w hz hu => by rcases hpart w hz hu with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h))
        hr1.1 hr1.2 ha0 ha2 (by omega)
    · by_cases hr2 : (∃ x ∈ B2, G.Adj u x) ∧ (∃ x ∈ B2, G.Adj z x)
      · exact hof_rich B2 B0 B1 hlo2 hhi2 hlo0 hhi0 hlo1 hhi1 hdeg2 hdeg0 hdeg1
          (fun w hz hu => by rcases hpart w hz hu with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h)
          hr2.1 hr2.2 ha0 ha1 (by omega)
      · -- None of `B0, B1, B2` is rich ⇒ `{u} ∪ (u-blocks)` has no edge leaving it to `z`!
        let Lu : Finset V := insert u
          ((if ∃ x ∈ B0, G.Adj u x then B0 else ∅) ∪
           (if ∃ x ∈ B1, G.Adj u x then B1 else ∅) ∪
           (if ∃ x ∈ B2, G.Adj u x then B2 else ∅))
        have huLu : u ∈ Lu := Finset.mem_insert_self _ _
        have hzLu : z ∉ Lu := by
          intro hm
          rcases Finset.mem_insert.mp hm with hzu | hm'
          · exact huz.symm hzu
          · rcases Finset.mem_union.mp hm' with hm'' | h2
            · rcases Finset.mem_union.mp hm'' with h0 | h1
              · split_ifs at h0; exact huz0.2 h0; exact Finset.notMem_empty z h0
              · split_ifs at h1; exact huz1.2 h1; exact Finset.notMem_empty z h1
            · split_ifs at h2; exact huz2.2 h2; exact Finset.notMem_empty z h2
        obtain ⟨x, hxLu, t, htLu, hxt⟩ := hex_leave Lu u z huLu hzLu
        have htu : t ≠ u := fun h => htLu (h ▸ huLu)
        have hmem_if : ∀ (B : Finset V) (hB : ∃ y ∈ B, G.Adj u y) (v : V), v ∈ B →
            (B = B0 ∨ B = B1 ∨ B = B2) → v ∈ Lu := by
          intro B hB v hv hwhich
          apply Finset.mem_insert_of_mem
          rcases hwhich with rfl | rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by rw [if_pos hB]; exact hv))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by rw [if_pos hB]; exact hv))
          · exact Finset.mem_union_right _ (by rw [if_pos hB]; exact hv)
        rcases Finset.mem_insert.mp hxLu with rfl | hxB
        · have htz : t ≠ z := fun h => hnotuz (h ▸ hxt)
          rcases hpart t htz htu with ht0 | ht1 | ht2
          · exact htLu (hmem_if B0 ⟨t, ht0, hxt⟩ t ht0 (Or.inl rfl))
          · exact htLu (hmem_if B1 ⟨t, ht1, hxt⟩ t ht1 (Or.inr (Or.inl rfl)))
          · exact htLu (hmem_if B2 ⟨t, ht2, hxt⟩ t ht2 (Or.inr (Or.inr rfl)))
        · -- `x` is in some `u`-anchored block `Bi`; since `Bi` is NOT rich, `t ≠ z` and `t ∈ Bi`!
          have hblk_step : ∀ (B O1 O2 : Finset V), (∃ y ∈ B, G.Adj u y) →
              ¬ ((∃ y ∈ B, G.Adj u y) ∧ (∃ y ∈ B, G.Adj z y)) →
              (∀ w : V, w ≠ z → w ≠ u → w ∈ B ∨ w ∈ O1 ∨ w ∈ O2) →
              (∀ a ∈ B, ∀ b ∈ O1, ¬ G.Adj a b) → (∀ a ∈ B, ∀ b ∈ O2, ¬ G.Adj a b) →
              (B = B0 ∨ B = B1 ∨ B = B2) → x ∈ B → False := by
            intro B O1 O2 hBu hBnr hpt hno1 hno2 hwhich hxB'
            have htz : t ≠ z := fun h => hBnr ⟨hBu, ⟨x, hxB', (h ▸ hxt).symm⟩⟩
            rcases hpt t htz htu with htB | ht1 | ht2
            · exact htLu (hmem_if B hBu t htB hwhich)
            · exact hno1 x hxB' t ht1 hxt
            · exact hno2 x hxB' t ht2 hxt
          rcases Finset.mem_union.mp hxB with hx01 | hx2
          · rcases Finset.mem_union.mp hx01 with hx0 | hx1
            · by_cases h0 : ∃ y ∈ B0, G.Adj u y
              · rw [if_pos h0] at hx0
                exact hblk_step B0 B1 B2 h0 hr0 hpart hno01 hno02 (Or.inl rfl) hx0
              · rw [if_neg h0] at hx0; exact Finset.notMem_empty x hx0
            · by_cases h1 : ∃ y ∈ B1, G.Adj u y
              · rw [if_pos h1] at hx1
                exact hblk_step B1 B0 B2 h1 hr1
                  (fun w hz hu => by rcases hpart w hz hu with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h))
                  (fun a ha b hb h => hno01 b hb a ha h.symm) hno12 (Or.inr (Or.inl rfl)) hx1
              · rw [if_neg h1] at hx1; exact Finset.notMem_empty x hx1
          · by_cases h2 : ∃ y ∈ B2, G.Adj u y
            · rw [if_pos h2] at hx2
              exact hblk_step B2 B0 B1 h2 hr2
                (fun w hz hu => by rcases hpart w hz hu with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h)
                (fun a ha b hb h => hno02 b hb a ha h.symm) (fun a ha b hb h => hno12 b hb a ha h.symm)
                (Or.inr (Or.inr rfl)) hx2
            · rw [if_neg h2] at hx2; exact Finset.notMem_empty x hx2

/-- **Disconnected `8`/`9`-fibre elimination**: in `{5,8}`, `{5,9}`, `{6,8}` under `Ls G < 8`,
the larger fibre `Y` (`|Y| ∈ {8, 9}`) MUST induce a connected graph. -/
theorem nc8_connected_of_hLs_58_59_68 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (u z : V) (huz : u ≠ z) (hnotuz : ¬ G.Adj u z)
    (X Y : Finset V)
    (hzX : z ∉ X) (huX : u ∉ X) (hzY : z ∉ Y) (huY : u ∉ Y)
    (hpart : ∀ w : V, w ≠ z → w ≠ u → w ∈ X ∨ w ∈ Y)
    (hnoXY : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y)
    (hcardV : X.card + Y.card + 2 = Fintype.card V)
    (hsz : (X.card = 5 ∧ Y.card = 8) ∨ (X.card = 5 ∧ Y.card = 9) ∨ (X.card = 6 ∧ Y.card = 8))
    (hXint : ∀ v ∈ X, 3 ≤ (G.neighborFinset v ∩ X).card)
    (hYint : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card)
    (hLs : Ls G < 8) :
    (G.induce (Y : Set V)).Connected := by
  classical
  haveI : Nonempty (Y : Set V) := by
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rcases hsz with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega : 0 < Y.card)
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
    have hadj : (G.induce (Y : Set V)).Adj ⟨a, haY⟩ ⟨b, hb⟩ := hab
    exact hadj.reachable
  have hY2_cl : ∀ a ∈ Y2, ∀ b ∈ Y, G.Adj a b → b ∈ Y2 := by
    intro a ha b hb hab
    refine Finset.mem_sdiff.mpr ⟨hb, fun hb1 => ?_⟩
    exact (Finset.mem_sdiff.mp ha).2 (hY1_cl b hb1 a (Finset.mem_sdiff.mp ha).1 hab.symm)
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
  exact nc8_three_block_contra G hConn u z huz hnotuz X Y1 Y2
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
    hnoY12
    (by rcases hsz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega)
    (by rcases hsz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega)
    hY1_4 (by rcases hsz with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
    hY2_4 (by rcases hsz with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
    hXint hY1_int hY2_int
    (by rcases hsz with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> split_ifs <;> omega)
    (by rcases hsz with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> omega)
    hLs

/-! ## Part 3 — Residual reduction with only 6 remaining unordered cells -/

/-- **Residual reduction with only 6 unordered cells** (`{4,7}` unconditionally discharged on top
of `{5,7},{6,7},{7,7}`): remaining unordered cells are `{4,8},{4,9},{4,10},{5,8},{5,9},{6,8}`. -/
theorem delZ_s4_k1_noCN8_reduced (G : SimpleGraph V) [DecidableRel G.Adj]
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
    (hLs : Ls G < 8)
    (hcell : ∀ (f' : {w : V // w ≠ z ∧ w ∉ S} → Fin 2), Function.Surjective f' →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f' u = f' v) →
      (¬ (∀ u : V, S = {u} → ∃ (a : V) (ha : a ≠ z ∧ a ∉ S), G.Adj a u ∧ G.Adj a z ∧
        5 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S,
            f' ⟨w, h⟩ = f' ⟨a, ha⟩)).card ∧
        4 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S,
            f' ⟨w, h⟩ ≠ f' ⟨a, ha⟩)).card)) →
      ∀ (a b : ℕ),
        (a = 4 ∧ b = 8) ∨ (a = 4 ∧ b = 9) ∨ (a = 4 ∧ b = 10) ∨
        (a = 5 ∧ b = 8) ∨ (a = 5 ∧ b = 9) ∨ (a = 6 ∧ b = 8) →
        (delZ_s4_cutFiber z S f' (0 : Fin 2)).card = a →
        (delZ_s4_cutFiber z S f' (1 : Fin 2)).card = b → IsTraceable G) :
    IsTraceable G := by
  refine delZ_s4_k1_noCN7_reduced G hConn z hrest hdz hn S hzS hS1 hnotuz f hf hno hnocn
    h36 h63 h45 h54 h46 h64 h37 h73 h38 h83 h39 h93 h310 h103 h311 h113 hLs ?_
  intro f' hf' hno' hnocn' a b hab e0 e1
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact nc8_traceable_47 G hConn z hrest hdz hn S hzS hS1 hnotuz f' hf' hno' hnocn' hLs e0 e1
  · exact hcell f' hf' hno' hnocn' 4 8 (by decide) e0 e1
  · exact hcell f' hf' hno' hnocn' 4 9 (by decide) e0 e1
  · exact hcell f' hf' hno' hnocn' 4 10 (by decide) e0 e1
  · exact hcell f' hf' hno' hnocn' 5 8 (by decide) e0 e1
  · exact hcell f' hf' hno' hnocn' 5 9 (by decide) e0 e1
  · exact hcell f' hf' hno' hnocn' 6 8 (by decide) e0 e1

#print axioms WOWII190.nc8_traceable_47
#print axioms WOWII190.nc8_connected_of_hLs_58_59_68
#print axioms WOWII190.delZ_s4_k1_noCN8_reduced

end WOWII190
