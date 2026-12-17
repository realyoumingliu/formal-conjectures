import WOWII190.R39_S4_K1_NoCN8

/-!
# `R39_S4_K1_NoCN9.lean` — Unconditional closure of `{5,8}` and `{6,8}` in `hE1_notuz_rest`

Main results (0 sorry, no `native_decide`, axioms ⊆ `{propext, Classical.choice, Quot.sound}`):

1. `nc9_noCDS3_of_hLs` — In `{5,8}` (`n = 15`) or `{6,8}` (`n = 16`) under `Ls G < 8`, no
   connected dominating set `DY ⊆ Y` of size `≤ 3` can contain any anchor `a ∈ Y` adjacent to
   `u` or `z`.
2. `nc9_hamCycle_of_noCDS3` — Every connected `8`-vertex `δ ≥ 3` fibre `Y` with no `≤ 3`-vertex
   CDS containing a degree-3 vertex carries a Hamiltonian `8`-cycle.
3. `nc9_P8_ham` — Every Hamiltonian `8`-vertex `δ ≥ 3` fibre `Y` with disjoint nonempty
   `Au, Az ⊆ Y`, `D3(Y) ⊆ Au ∪ Az`, and no `≤ 3`-vertex CDS containing a vertex of `Au ∪ Az`
   carries a spanning path from `Az` to `Au` (`d = 1` trivial; `d = 2, 3, 4` proved cleanly).
4. `nc9_traceable_58_68` — Unconditional closure of `{5,8}` and `{6,8}` under `Ls G < 8`.
5. `delZ_s4_k1_noCN9_reduced` — Residual reduction of `hE1_notuz_rest` to only **4** remaining
   unordered cells: `{4,8}`, `{4,9}`, `{4,10}`, and `{5,9}`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Part 0 — Small helpers -/

private lemma induce_deg_eq_inter_nc9 (G : SimpleGraph V) [DecidableRel G.Adj]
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
private lemma exists_edge_leaving_nc9 (G : SimpleGraph V) (hConn : G.Connected)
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

private lemma isDomSet_of_mem_or_adj_nc9 (G : SimpleGraph V) [DecidableRel G.Adj] {D : Finset V}
    (h : ∀ v : V, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) : IsDomSet G D := fun v => by
  rcases h v with hv | ⟨d, hd, hadj⟩
  · exact ⟨v, hv, Finset.mem_insert_self v _⟩
  · exact ⟨d, hd, Finset.mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hadj.symm)⟩

omit [Fintype V] in
private lemma isConnectedSet_union_via_nc9 (G : SimpleGraph V) {A B : Finset V}
    (hA : IsConnectedSet G A) (hB : IsConnectedSet G B) {p a b : V}
    (ha : a ∈ A) (hb : b ∈ B) (hpa : G.Adj p a) (hpb : G.Adj p b) :
    IsConnectedSet G (insert p (A ∪ B)) := by
  have hsubA : A ⊆ insert p (A ∪ B) := fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
  have hsubB : B ⊆ insert p (A ∪ B) := fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
  have hpM : p ∈ insert p (A ∪ B) := Finset.mem_insert_self _ _
  have hto : ∀ x ∈ insert p (A ∪ B), ReachIn G (insert p (A ∪ B)) x p := fun x hx => by
    rcases Finset.mem_insert.mp hx with rfl | hxAB
    · exact ⟨SimpleGraph.Walk.nil, fun w hw => by simp at hw; rw [hw]; exact hpM⟩
    · rcases Finset.mem_union.mp hxAB with hxA | hxB
      · obtain ⟨W, hW⟩ := hA.2 x hxA a ha
        exact rIn_trans G _ ⟨W, fun w hw => hsubA (hW w hw)⟩ (rIn_step G _ (hsubA ha) hpM hpa.symm)
      · obtain ⟨W, hW⟩ := hB.2 x hxB b hb
        exact rIn_trans G _ ⟨W, fun w hw => hsubB (hW w hw)⟩ (rIn_step G _ (hsubB hb) hpM hpb.symm)
  exact ⟨⟨p, hpM⟩, fun x hx y hy => rIn_trans G _ (hto x hx) (rIn_symm G _ (hto y hy))⟩

omit [Fintype V] in
/-- A 2-element connected dominating set `{v a, v b}` of `Y` contradicts `hnoCDS3` at `(v a).1`. -/
private lemma cds2_contra_nc9 {G : SimpleGraph V} [DecidableRel G.Adj] {Y : Finset V}
    (v : Fin 8 → (Y : Set V)) (hsurj : Function.Surjective v)
    (a b : Fin 8)
    (hnoCDS3 : ∀ D : Finset V, D ⊆ Y → D.card ≤ 3 → IsConnectedSet G D →
      (∀ w ∈ Y, w ∈ D ∨ ∃ d ∈ D, G.Adj d w) → (v a).1 ∈ D → False)
    (hab : (G.induce (Y : Set V)).Adj (v a) (v b))
    (hdom : ∀ j : Fin 8, j = a ∨ j = b ∨
      (G.induce (Y : Set V)).Adj (v a) (v j) ∨ (G.induce (Y : Set V)).Adj (v b) (v j)) :
    False := by
  let D : Finset V := insert (v a).1 {(v b).1}
  have hDsub : D ⊆ Y := Finset.insert_subset (v a).2 (Finset.singleton_subset_iff.mpr (v b).2)
  have hDcard : D.card ≤ 3 := by
    dsimp only [D]; have := Finset.card_insert_le (v a).1 {(v b).1}; rw [Finset.card_singleton] at this; omega
  have hDconn : IsConnectedSet G D :=
    isConnectedSet_insert_of_adj G
      ⟨⟨(v b).1, Finset.mem_singleton_self _⟩, fun x hx y hy => by
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
        exact ⟨SimpleGraph.Walk.nil, fun w hw => by simpa using hw⟩⟩
      (Finset.mem_singleton_self _) hab
  have haD : (v a).1 ∈ D := Finset.mem_insert_self _ _
  have hbD : (v b).1 ∈ D := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  refine hnoCDS3 D hDsub hDcard hDconn (fun w hw => ?_) haD
  obtain ⟨j, hj⟩ := hsurj ⟨w, hw⟩
  have hwj : (v j).1 = w := congrArg Subtype.val hj
  rw [← hwj]
  rcases hdom j with rfl | rfl | h1 | h2
  · exact Or.inl haD
  · exact Or.inl hbD
  · exact Or.inr ⟨(v a).1, haD, h1⟩
  · exact Or.inr ⟨(v b).1, hbD, h2⟩

omit [Fintype V] in
/-- A 3-element connected dominating set `{v a, v b, v c}` of `Y` (with `v a ~ v b` and `v b ~ v c`)
contradicts `hnoCDS3` at `(v r).1` (`r ∈ {a, b, c}`). -/
private lemma cds3_contra_nc9 {G : SimpleGraph V} [DecidableRel G.Adj] {Y : Finset V}
    (v : Fin 8 → (Y : Set V)) (hsurj : Function.Surjective v)
    (r a b c : Fin 8) (hr : r = a ∨ r = b ∨ r = c)
    (hnoCDS3 : ∀ D : Finset V, D ⊆ Y → D.card ≤ 3 → IsConnectedSet G D →
      (∀ w ∈ Y, w ∈ D ∨ ∃ d ∈ D, G.Adj d w) → (v r).1 ∈ D → False)
    (hab : (G.induce (Y : Set V)).Adj (v a) (v b))
    (hbc : (G.induce (Y : Set V)).Adj (v b) (v c))
    (hdom : ∀ j : Fin 8, j = a ∨ j = b ∨ j = c ∨
      (G.induce (Y : Set V)).Adj (v a) (v j) ∨
      (G.induce (Y : Set V)).Adj (v b) (v j) ∨
      (G.induce (Y : Set V)).Adj (v c) (v j)) :
    False := by
  let D : Finset V := insert (v a).1 (insert (v b).1 {(v c).1})
  have hDsub : D ⊆ Y :=
    Finset.insert_subset (v a).2 (Finset.insert_subset (v b).2 (Finset.singleton_subset_iff.mpr (v c).2))
  have hDcard : D.card ≤ 3 := by
    dsimp only [D]
    have h1 := Finset.card_insert_le (v a).1 (insert (v b).1 {(v c).1})
    have h2 := Finset.card_insert_le (v b).1 {(v c).1}
    rw [Finset.card_singleton] at h2; omega
  have hDconn : IsConnectedSet G D :=
    isConnectedSet_insert_of_adj G
      (isConnectedSet_insert_of_adj G
        ⟨⟨(v c).1, Finset.mem_singleton_self _⟩, fun x hx y hy => by
          rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
          exact ⟨SimpleGraph.Walk.nil, fun w hw => by simpa using hw⟩⟩
        (Finset.mem_singleton_self _) hbc)
      (Finset.mem_insert_self _ _) hab
  have haD : (v a).1 ∈ D := Finset.mem_insert_self _ _
  have hbD : (v b).1 ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hcD : (v c).1 ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hrD : (v r).1 ∈ D := by rcases hr with rfl | rfl | rfl; exacts [haD, hbD, hcD]
  refine hnoCDS3 D hDsub hDcard hDconn (fun w hw => ?_) hrD
  obtain ⟨j, hj⟩ := hsurj ⟨w, hw⟩
  have hwj : (v j).1 = w := congrArg Subtype.val hj
  rw [← hwj]
  rcases hdom j with rfl | rfl | rfl | h1 | h2 | h3
  · exact Or.inl haD
  · exact Or.inl hbD
  · exact Or.inl hcD
  · exact Or.inr ⟨(v a).1, haD, h1⟩
  · exact Or.inr ⟨(v b).1, hbD, h2⟩
  · exact Or.inr ⟨(v c).1, hcD, h3⟩

/-- Degree contradiction on a `Fin 8`-indexed vertex `v k`. -/
private lemma deg_contra_fin8_nc9 {X : Type*} [Fintype X] [DecidableEq X]
    (H : SimpleGraph X) [DecidableRel H.Adj]
    (v : Fin 8 → X) (hinj : Function.Injective v) (hsurj : Function.Surjective v)
    (k : Fin 8) (S : Finset (Fin 8)) (hdeg : S.card < H.degree (v k))
    (hsub : ∀ j : Fin 8, H.Adj (v k) (v j) → j ∈ S) : False := by
  have h1 : H.neighborFinset (v k) ⊆ S.image v := by
    intro x hx
    obtain ⟨j, rfl⟩ := hsurj x
    exact Finset.mem_image.mpr ⟨j, hsub j ((H.mem_neighborFinset (v k) (v j)).mp hx), rfl⟩
  have h2 := Finset.card_le_card h1
  rw [H.card_neighborFinset_eq_degree, Finset.card_image_of_injective _ hinj] at h2
  omega

/-- Force an adjacency `H.Adj (v k) (v t)` when `N(v k) ⊆ S` and `|S| ≤ deg(v k)`. -/
private lemma force_adj_fin8_nc9 {X : Type*} [Fintype X] [DecidableEq X]
    (H : SimpleGraph X) [DecidableRel H.Adj]
    (v : Fin 8 → X) (hinj : Function.Injective v) (hsurj : Function.Surjective v)
    (k t : Fin 8) (S : Finset (Fin 8)) (htS : t ∈ S) (hdeg : S.card ≤ H.degree (v k))
    (hsub : ∀ j : Fin 8, H.Adj (v k) (v j) → j ∈ S) : H.Adj (v k) (v t) := by
  by_contra hnt
  refine deg_contra_fin8_nc9 H v hinj hsurj k (S.erase t) ?_ ?_
  · rw [Finset.card_erase_of_mem htS]
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨t, htS⟩
    omega
  · intro j hj
    exact Finset.mem_erase.mpr ⟨fun h => hnt (h ▸ hj), hsub j hj⟩

/-! ## Part 1 — `nc9_noCDS3_of_hLs`: no `≤ 3`-vertex anchored CDS of `Y` in `{5,8}` / `{6,8}` -/

/-- In `{5,8}` (`n = 15`) or `{6,8}` (`n = 16`) under `Ls G < 8`, no connected dominating set
`DY ⊆ Y` of size `≤ 3` can contain a vertex `a ∈ Y` adjacent to `u` or `z`. -/
theorem nc9_noCDS3_of_hLs (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (u z : V) (huz : u ≠ z) (hnotuz : ¬ G.Adj u z)
    (X Y : Finset V)
    (hzX : z ∉ X) (huX : u ∉ X) (hzY : z ∉ Y) (huY : u ∉ Y) (hdisj : Disjoint X Y)
    (hpart : ∀ w : V, w ≠ z → w ≠ u → w ∈ X ∨ w ∈ Y)
    (hnoXY : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y)
    (hcardV : X.card + Y.card + 2 = Fintype.card V)
    (hXlo : 5 ≤ X.card) (hXhi : X.card ≤ 6) (hY8 : Y.card = 8)
    (hXint : ∀ v ∈ X, 3 ≤ (G.neighborFinset v ∩ X).card)
    (hLs : Ls G < 8)
    (DY : Finset V) (_hDYsub : DY ⊆ Y) (hDYcard : DY.card ≤ 3)
    (hDYconn : IsConnectedSet G DY)
    (hDYdom : ∀ y ∈ Y, y ∈ DY ∨ ∃ d ∈ DY, G.Adj d y)
    (a : V) (haDY : a ∈ DY) (ha_anc : G.Adj a u ∨ G.Adj a z) : False := by
  classical
  have hcontra_pq : ∀ (p q : V), p ≠ q → ¬ G.Adj p q →
      (∀ w : V, w ≠ p → w ≠ q → w ∈ X ∨ w ∈ Y) →
      p ∉ X → q ∉ X → p ∉ Y → q ∉ Y → G.Adj a p → False := by
    intro p q hpq hnotpq hpart' hpX _hqX _hpY _hqY hap
    have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
    by_cases hpX_nbr : ∃ x0 ∈ X, G.Adj p x0
    · obtain ⟨x0, hx0X, hpx0⟩ := hpX_nbr
      obtain ⟨DX, _hDXsub, hx0DX, hDXc, hDXconn, hDXdom⟩ :=
        nc7_cds_of_size567 G X hXlo (by omega) hXint x0 hx0X
      have hDX2 : DX.card ≤ 2 := by rw [if_pos hXhi] at hDXc; exact hDXc
      let D0 : Finset V := insert p (DX ∪ DY)
      have hD0_conn : IsConnectedSet G D0 :=
        isConnectedSet_union_via_nc9 G hDXconn hDYconn hx0DX haDY hpx0 hap.symm
      have hD0_card : D0.card ≤ 6 := by
        dsimp only [D0]
        have h1 := Finset.card_insert_le p (DX ∪ DY)
        have h2 := Finset.card_union_le DX DY; omega
      have hD0_dom_XY : ∀ v : V, v ≠ q → v ∈ D0 ∨ ∃ d ∈ D0, G.Adj d v := by
        intro v hvq
        by_cases hvp : v = p
        · exact Or.inl (hvp ▸ Finset.mem_insert_self _ _)
        · rcases hpart' v hvp hvq with hvX | hvY
          · rcases hDXdom v hvX with hvDX | ⟨d, hdDX, hdv⟩
            · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_left _ hvDX))
            · exact Or.inr ⟨d, Finset.mem_insert_of_mem (Finset.mem_union_left _ hdDX), hdv⟩
          · rcases hDYdom v hvY with hvDY | ⟨d, hdDY, hdv⟩
            · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_right _ hvDY))
            · exact Or.inr ⟨d, Finset.mem_insert_of_mem (Finset.mem_union_right _ hdDY), hdv⟩
      by_cases hqD0 : ∃ d ∈ D0, G.Adj d q
      · obtain ⟨dq, hdqD0, hdqq⟩ := hqD0
        refine delZ_s4_cds_contra G hLs (by omega) D0 (by omega) hD0_conn
          (isDomSet_of_mem_or_adj_nc9 G fun v => ?_)
        by_cases hvq : v = q
        · exact Or.inr ⟨dq, hdqD0, hvq ▸ hdqq⟩
        · exact hD0_dom_XY v hvq
      · obtain ⟨_, hq_m, w, hw_notq, hqw⟩ :=
          exists_edge_leaving_nc9 G hConn ({q} : Finset V) (Finset.mem_singleton_self q)
            (Finset.notMem_singleton.mpr hpq)
        have hqw' : G.Adj q w := (Finset.mem_singleton.mp hq_m) ▸ hqw
        have hw_neq : w ≠ q := Finset.notMem_singleton.mp hw_notq
        have hwD0_adj : ∃ d ∈ D0, G.Adj d w := by
          rcases hD0_dom_XY w hw_neq with hwD0 | h
          · exact absurd ⟨w, hwD0, hqw'.symm⟩ hqD0
          · exact h
        obtain ⟨dw, hdwD0, hdww⟩ := hwD0_adj
        let D : Finset V := insert w D0
        have hD_conn : IsConnectedSet G D := isConnectedSet_insert_of_adj G hD0_conn hdwD0 hdww.symm
        have hD_card : D.card ≤ 7 := by dsimp only [D]; have := Finset.card_insert_le w D0; omega
        refine delZ_s4_cds_contra G hLs (by omega) D (by omega) hD_conn
          (isDomSet_of_mem_or_adj_nc9 G fun v => ?_)
        by_cases hvq : v = q
        · exact Or.inr ⟨w, Finset.mem_insert_self _ _, hvq ▸ hqw'.symm⟩
        · rcases hD0_dom_XY v hvq with hv0 | ⟨d, hd0, hdv⟩
          · exact Or.inl (Finset.mem_insert_of_mem hv0)
          · exact Or.inr ⟨d, Finset.mem_insert_of_mem hd0, hdv⟩
    · -- `p` has NO neighbor in `X`: connectivity gives `q ~ x0 ∈ X` and `q ~ sy ∈ Y`!
      push Not at hpX_nbr
      obtain ⟨x_any, hx_any⟩ := hXne
      obtain ⟨x0, hx0X, tx, htx_notX, hx0tx⟩ := exists_edge_leaving_nc9 G hConn X hx_any hpX
      have htx_eq : tx = q := by
        by_contra hne
        have htx_nep : tx ≠ p := fun h => hpX_nbr x0 hx0X (h ▸ hx0tx).symm
        rcases hpart' tx htx_nep hne with hX | hY
        · exact htx_notX hX
        · exact hnoXY x0 hx0X tx hY hx0tx
      have hqx0 : G.Adj q x0 := htx_eq ▸ hx0tx.symm
      have hx0_notpY : x0 ∉ insert p Y := fun h => by
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact hpX (h1 ▸ hx0X)
        · exact Finset.disjoint_left.mp hdisj hx0X h2
      obtain ⟨sy, hsy_pY, ty, hty_notpY, hsyty⟩ :=
        exists_edge_leaving_nc9 G hConn (insert p Y) (Finset.mem_insert_self p Y) hx0_notpY
      have hty_nep : ty ≠ p := fun h => hty_notpY (h ▸ Finset.mem_insert_self _ _)
      have hty_notY : ty ∉ Y := fun h => hty_notpY (Finset.mem_insert_of_mem h)
      have hsy_Y : sy ∈ Y := by
        rcases Finset.mem_insert.mp hsy_pY with rfl | hY
        · exfalso
          have hty_neq : ty ≠ q := fun h => hnotpq (h ▸ hsyty)
          rcases hpart' ty hty_nep hty_neq with hX | hY
          · exact hpX_nbr ty hX hsyty
          · exact hty_notY hY
        · exact hY
      have hty_eq : ty = q := by
        by_contra hne
        rcases hpart' ty hty_nep hne with hX | hY
        · exact hnoXY ty hX sy hsy_Y hsyty.symm
        · exact hty_notY hY
      have hqsy : G.Adj q sy := hty_eq ▸ hsyty.symm
      obtain ⟨DX, _hDXsub, hx0DX, hDXc, hDXconn, hDXdom⟩ :=
        nc7_cds_of_size567 G X hXlo (by omega) hXint x0 hx0X
      have hDX2 : DX.card ≤ 2 := by rw [if_pos hXhi] at hDXc; exact hDXc
      have hDY'_ex : ∃ DY' : Finset V, DY ⊆ DY' ∧ sy ∈ DY' ∧ DY'.card ≤ 4 ∧ IsConnectedSet G DY' := by
        rcases hDYdom sy hsy_Y with hsyDY | ⟨dy, hdyDY, hdysy⟩
        · exact ⟨DY, Subset.rfl, hsyDY, by omega, hDYconn⟩
        · exact ⟨insert sy DY, Finset.subset_insert _ _, Finset.mem_insert_self _ _,
            by have := Finset.card_insert_le sy DY; omega,
            isConnectedSet_insert_of_adj G hDYconn hdyDY hdysy.symm⟩
      obtain ⟨DY', hDY_sub', hsyDY', hDY'_card, hDY'_conn⟩ := hDY'_ex
      let D : Finset V := insert q (DX ∪ DY')
      have hD_conn : IsConnectedSet G D :=
        isConnectedSet_union_via_nc9 G hDXconn hDY'_conn hx0DX hsyDY' hqx0 hqsy
      have hD_card : D.card ≤ 7 := by
        dsimp only [D]
        have h1 := Finset.card_insert_le q (DX ∪ DY')
        have h2 := Finset.card_union_le DX DY'; omega
      refine delZ_s4_cds_contra G hLs (by omega) D (by omega) hD_conn
        (isDomSet_of_mem_or_adj_nc9 G fun v => ?_)
      by_cases hvq : v = q
      · exact Or.inl (hvq ▸ Finset.mem_insert_self _ _)
      · by_cases hvp : v = p
        · exact Or.inr ⟨a, Finset.mem_insert_of_mem (Finset.mem_union_right _ (hDY_sub' haDY)), hvp ▸ hap⟩
        · rcases hpart' v hvp hvq with hvX | hvY
          · rcases hDXdom v hvX with hvDX | ⟨d, hdDX, hdv⟩
            · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_left _ hvDX))
            · exact Or.inr ⟨d, Finset.mem_insert_of_mem (Finset.mem_union_left _ hdDX), hdv⟩
          · rcases hDYdom v hvY with hvDY | ⟨d, hdDY, hdv⟩
            · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_right _ (hDY_sub' hvDY)))
            · exact Or.inr ⟨d, Finset.mem_insert_of_mem (Finset.mem_union_right _ (hDY_sub' hdDY)), hdv⟩
  rcases ha_anc with hau | haz
  · exact hcontra_pq u z huz hnotuz (fun w hwu hwz => hpart w hwz hwu) huX hzX huY hzY hau
  · exact hcontra_pq z u huz.symm (fun h => hnotuz h.symm) hpart hzX huX hzY huY haz

/-! ## Part 2 — `nc9_hamCycle_of_noCDS3`: 8-vertex connected `δ ≥ 3` fibre without deg-3 CDS≤3 is Hamiltonian -/

private lemma max_path_len_ge6_of_deg3_nc9 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC8 : C.card = 8) (hCconn : (G.induce (C : Set V)).Connected)
    (hdegC : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    {k : ℕ} (P : PathVec (G.induce (C : Set V)) k)
    (hmax : ∀ k', PathVec (G.induce (C : Set V)) k' → k' ≤ k) : 6 ≤ k := by
  let H := G.induce (C : Set V)
  have hcardC : Fintype.card (C : Set V) = C.card := Fintype.card_coe C
  have hH_min : ∀ u : (C : Set V), 3 ≤ H.degree u := fun u => by
    rw [induce_deg_eq_inter_nc9]; exact hdegC u.1 u.2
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

set_option maxHeartbeats 800000 in
/-- Helper for `k = 7` spanning path `P` on `8` vertices with `deg(P.f 0) = 3`, no 8-cycle,
and no `≤ 3`-vertex CDS containing `P.f 0`: derives `False` across the 10 `N(0)` triples. -/
private lemma nc9_P8_noCycle_deg0 (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (hY8 : Y.card = 8)
    (hYint : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card)
    (P : PathVec (G.induce (Y : Set V)) 7)
    (hdeg0 : (G.induce (Y : Set V)).degree (P.f 0) = 3)
    (hnocyc : ¬ Nonempty (CycleVec (G.induce (Y : Set V)) 8))
    (hnoCDS0 : ∀ D : Finset V, D ⊆ Y → D.card ≤ 3 → IsConnectedSet G D →
      (∀ w ∈ Y, w ∈ D ∨ ∃ d ∈ D, G.Adj d w) → (P.f 0).1 ∈ D → False) : False := by
  classical
  let H := G.induce (Y : Set V)
  let v : Fin 8 → (Y : Set V) := P.f
  have hcardY : Fintype.card (Y : Set V) = 8 := (Fintype.card_coe Y).trans hY8
  have hvinj : Function.Injective v := P.inj
  have hvsurj : Function.Surjective v :=
    ((Fintype.bijective_iff_injective_and_card v).mpr ⟨hvinj, by rw [Fintype.card_fin, hcardY]⟩).2
  have hdeg : ∀ j : Fin 8, 3 ≤ H.degree (v j) := fun j => by
    rw [induce_deg_eq_inter_nc9]; exact hYint (v j).1 (v j).2
  have e01 : H.Adj (v 0) (v 1) := P.adj 0
  have e12 : H.Adj (v 1) (v 2) := P.adj 1
  have e23 : H.Adj (v 2) (v 3) := P.adj 2
  have e34 : H.Adj (v 3) (v 4) := P.adj 3
  have e45 : H.Adj (v 4) (v 5) := P.adj 4
  have e56 : H.Adj (v 5) (v 6) := P.adj 5
  have e67 : H.Adj (v 6) (v 7) := P.adj 6
  have hno_cyc : ∀ (perm : Fin 8 → Fin 8), Function.Injective perm →
      (∀ i : Fin 8, H.Adj (v (perm i)) (v (perm (nextIdx i)))) → False := fun perm hp ha =>
    hnocyc ⟨⟨by omega, fun i => v (perm i), hvinj.comp hp, ha⟩⟩
  have hn07 : ¬ H.Adj (v 0) (v 7) := fun h => hno_cyc ![0,1,2,3,4,5,6,7] (by decide) fun i => by
    fin_cases i <;> dsimp only [nextIdx] <;>
      first | exact e01 | exact e12 | exact e23 | exact e34 | exact e45 | exact e56 | exact e67 | exact h.symm
  -- Find the 2 extra neighbors `a < b` of `v 0` in `{2, 3, 4, 5, 6}`!
  let N0 : Finset (Fin 8) := Finset.univ.filter (fun j : Fin 8 => H.Adj (v 0) (v j))
  have hN0_card : N0.card = 3 := by
    have hbij : N0.card = (H.neighborFinset (v 0)).card := by
      refine Finset.card_bij (fun j _ => v j) ?_ ?_ ?_
      · intro j hj; exact (H.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hj).2
      · intro i _ j _ h; exact hvinj h
      · intro w hw; obtain ⟨j, rfl⟩ := hvsurj w
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.mem_neighborFinset _ _).mp hw⟩, rfl⟩
    rw [hbij, H.card_neighborFinset_eq_degree, hdeg0]
  have h1N0 : (1 : Fin 8) ∈ N0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e01⟩
  have hN0e_card : (N0.erase 1).card = 2 := by rw [Finset.card_erase_of_mem h1N0, hN0_card]
  obtain ⟨a, b, hab_ne, hN0e_eq⟩ := Finset.card_eq_two.mp hN0e_card
  have ha_mem : a ∈ N0.erase 1 := hN0e_eq ▸ Finset.mem_insert_self _ _
  have hb_mem : b ∈ N0.erase 1 := hN0e_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have ha0 : H.Adj (v 0) (v a) := (Finset.mem_filter.mp (Finset.mem_erase.mp ha_mem).2).2
  have hb0 : H.Adj (v 0) (v b) := (Finset.mem_filter.mp (Finset.mem_erase.mp hb_mem).2).2
  have hN0_only : ∀ j : Fin 8, H.Adj (v 0) (v j) → j = 1 ∨ j = a ∨ j = b := fun j hj => by
    by_cases hj1 : j = 1
    · exact Or.inl hj1
    · have hm : j ∈ N0.erase 1 := Finset.mem_erase.mpr ⟨hj1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      rw [hN0e_eq, Finset.mem_insert, Finset.mem_singleton] at hm
      exact Or.inr hm
  -- Ordered version `(a0, b0)` with `2 ≤ a0 < b0 ≤ 6`.
  have ha_rng : a ≠ 0 ∧ a ≠ 1 ∧ a ≠ 7 :=
    ⟨fun h => H.loopless.irrefl _ (h ▸ ha0), (Finset.mem_erase.mp ha_mem).1, fun h => hn07 (h ▸ ha0)⟩
  have hb_rng : b ≠ 0 ∧ b ≠ 1 ∧ b ≠ 7 :=
    ⟨fun h => H.loopless.irrefl _ (h ▸ hb0), (Finset.mem_erase.mp hb_mem).1, fun h => hn07 (h ▸ hb0)⟩
  have hmain : ∀ (x y : Fin 8), x.val < y.val → x ≠ 0 → x ≠ 1 → x ≠ 7 → y ≠ 0 → y ≠ 1 → y ≠ 7 →
      H.Adj (v 0) (v x) → H.Adj (v 0) (v y) →
      (∀ j : Fin 8, H.Adj (v 0) (v j) → j = 1 ∨ j = x ∨ j = y) → False := by
    intro x y hxy hx0 hx1 hx7 hy0 hy1 hy7 e0x e0y h0only
    -- Helper macro-like tactic via explicit fin_cases on `(x, y)` (only 10 reachable pairs!).
    fin_cases x <;> fin_cases y
    all_goals try (exfalso; dsimp at hxy; omega)
    all_goals try (exfalso; exact hx0 rfl)
    all_goals try (exfalso; exact hx1 rfl)
    all_goals try (exfalso; exact hx7 rfl)
    all_goals try (exfalso; exact hy0 rfl)
    all_goals try (exfalso; exact hy1 rfl)
    all_goals try (exfalso; exact hy7 rfl)
    · -- Case 1: `(x, y) = (2, 3)` (`N(0) = {1, 2, 3}`)
      have hn17 : ¬ H.Adj (v 1) (v 7) := fun h => hno_cyc ![0,1,7,6,5,4,3,2] (by decide) fun i => by
        fin_cases i <;> first | exact e01 | exact h | exact e67.symm | exact e56.symm | exact e45.symm | exact e34.symm | exact e23.symm | exact e0x.symm
      have hn27 : ¬ H.Adj (v 2) (v 7) := fun h => hno_cyc ![0,1,2,7,6,5,4,3] (by decide) fun i => by
        fin_cases i <;> first | exact e01 | exact e12 | exact h | exact e67.symm | exact e56.symm | exact e45.symm | exact e34.symm | exact e0y.symm
      by_cases e37 : H.Adj (v 3) (v 7)
      · have hn14 : ¬ H.Adj (v 1) (v 4) := fun h => hno_cyc ![0,1,4,5,6,7,3,2] (by decide) fun i => by
          fin_cases i <;> first | exact e01 | exact h | exact e45 | exact e56 | exact e67 | exact e37.symm | exact e23.symm | exact e0x.symm
        have hn24 : ¬ H.Adj (v 2) (v 4) := fun h => hno_cyc ![0,1,2,4,5,6,7,3] (by decide) fun i => by
          fin_cases i <;> first | exact e01 | exact e12 | exact h | exact e45 | exact e56 | exact e67 | exact e37.symm | exact e0y.symm
        by_cases e47 : H.Adj (v 4) (v 7)
        · have hn15 : ¬ H.Adj (v 1) (v 5) := fun h => hno_cyc ![0,1,5,6,7,4,3,2] (by decide) fun i => by
            fin_cases i <;> first | exact e01 | exact h | exact e56 | exact e67 | exact e47.symm | exact e34.symm | exact e23.symm | exact e0x.symm
          have hn25 : ¬ H.Adj (v 2) (v 5) := fun h => hno_cyc ![0,1,2,5,6,7,4,3] (by decide) fun i => by
            fin_cases i <;> first | exact e01 | exact e12 | exact h | exact e56 | exact e67 | exact e47.symm | exact e34.symm | exact e0y.symm
          by_cases e57 : H.Adj (v 5) (v 7)
          · -- CDS3 `(0, 3, 7)`
            exact cds3_contra_nc9 v hvsurj 0 0 3 7 (Or.inl rfl) hnoCDS0 e0y e37 fun j => by
              fin_cases j
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inr (Or.inl e01)))
              · exact Or.inr (Or.inr (Or.inr (Or.inl e0x)))
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e34))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e57.symm))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e67.symm))))
              · exact Or.inr (Or.inr (Or.inl rfl))
          · have e35 : H.Adj (v 5) (v 3) := force_adj_fin8_nc9 H v hvinj hvsurj 5 3 {3, 4, 6} (by simp)
              (by have := hdeg 5; simp; omega) fun j hj => by
                have hn05 : ¬ H.Adj (v 0) (v 5) := fun h => by rcases h0only 5 h with h | h | h <;> simp at h
                fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
            -- CDS3 `(0, 3, 5)`
            exact cds3_contra_nc9 v hvsurj 0 0 3 5 (Or.inl rfl) hnoCDS0 e0y e35.symm fun j => by
              fin_cases j
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inr (Or.inl e01)))
              · exact Or.inr (Or.inr (Or.inr (Or.inl e0x)))
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e34))))
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e56))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e37))))
        · have e46 : H.Adj (v 4) (v 6) := force_adj_fin8_nc9 H v hvinj hvsurj 4 6 {3, 5, 6} (by simp)
            (by have := hdeg 4; simp; omega) fun j hj => by
              have hn04 : ¬ H.Adj (v 0) (v 4) := fun h => by rcases h0only 4 h with h | h | h <;> simp at h
              fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
          -- CDS3 `(0, 3, 4)`
          exact cds3_contra_nc9 v hvsurj 0 0 3 4 (Or.inl rfl) hnoCDS0 e0y e34 fun j => by
            fin_cases j
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inl e01)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl e0x)))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e45))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e46))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e37))))
      · -- `¬ (3, 7)` ⇒ `deg(7) ≥ 3` forces `(4, 7)` and `(5, 7)`!
        have e47 : H.Adj (v 7) (v 4) := force_adj_fin8_nc9 H v hvinj hvsurj 7 4 {4, 5, 6} (by simp)
          (by have := hdeg 7; simp; omega) fun j hj => by
            fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
        have e57 : H.Adj (v 7) (v 5) := force_adj_fin8_nc9 H v hvinj hvsurj 7 5 {4, 5, 6} (by simp)
          (by have := hdeg 7; simp; omega) fun j hj => by
            fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
        have hn16 : ¬ H.Adj (v 1) (v 6) := fun h => hno_cyc ![0,1,6,7,5,4,3,2] (by decide) fun i => by
          fin_cases i <;> first | exact e01 | exact h | exact e67 | exact e57 | exact e45.symm | exact e34.symm | exact e23.symm | exact e0x.symm
        have hn26 : ¬ H.Adj (v 2) (v 6) := fun h => hno_cyc ![0,1,2,6,7,5,4,3] (by decide) fun i => by
          fin_cases i <;> first | exact e01 | exact e12 | exact h | exact e67 | exact e57 | exact e45.symm | exact e34.symm | exact e0y.symm
        have h6_34 : H.Adj (v 3) (v 6) ∨ H.Adj (v 4) (v 6) := by
          by_contra hno; push Not at hno; obtain ⟨hn36, hn46⟩ := hno
          have hn06 : ¬ H.Adj (v 0) (v 6) := fun h => by rcases h0only 6 h with h | h | h <;> simp at h
          exact deg_contra_fin8_nc9 H v hvinj hvsurj 6 {5, 7} (by have := hdeg 6; simp; omega) fun j hj => by
            fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
        -- CDS3 `(0, 3, 4)` dominates all 8 vertices!
        exact cds3_contra_nc9 v hvsurj 0 0 3 4 (Or.inl rfl) hnoCDS0 e0y e34 fun j => by
          fin_cases j
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inl e01)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl e0x)))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e45))))
          · rcases h6_34 with h36 | h46
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h36))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h46))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e47.symm))))
    · -- Case 2: `(x, y) = (2, 4)` (`N(0) = {1, 2, 4}`)
      have hn17 : ¬ H.Adj (v 1) (v 7) := fun h => hno_cyc ![0,1,7,6,5,4,3,2] (by decide) fun i => by
        fin_cases i <;> first | exact e01 | exact h | exact e67.symm | exact e56.symm | exact e45.symm | exact e34.symm | exact e23.symm | exact e0x.symm
      have hn37 : ¬ H.Adj (v 3) (v 7) := fun h => hno_cyc ![0,1,2,3,7,6,5,4] (by decide) fun i => by
        fin_cases i <;> first | exact e01 | exact e12 | exact e23 | exact h | exact e67.symm | exact e56.symm | exact e45.symm | exact e0y.symm
      by_cases e27 : H.Adj (v 2) (v 7)
      · have hn13 : ¬ H.Adj (v 1) (v 3) := fun h => hno_cyc ![0,1,3,4,5,6,7,2] (by decide) fun i => by
          fin_cases i <;> first | exact e01 | exact h | exact e34 | exact e45 | exact e56 | exact e67 | exact e27.symm | exact e0x.symm
        have hn35 : ¬ H.Adj (v 3) (v 5) := fun h => hno_cyc ![0,1,2,7,6,5,3,4] (by decide) fun i => by
          fin_cases i <;> first | exact e01 | exact e12 | exact e27 | exact e67.symm | exact e56.symm | exact h.symm | exact e34 | exact e0y.symm
        have e36 : H.Adj (v 3) (v 6) := force_adj_fin8_nc9 H v hvinj hvsurj 3 6 {2, 4, 6} (by simp)
          (by have := hdeg 3; simp; omega) fun j hj => by
            have hn03 : ¬ H.Adj (v 0) (v 3) := fun h => by rcases h0only 3 h with h | h | h <;> simp at h
            fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
        have hn57 : ¬ H.Adj (v 5) (v 7) := fun h => hno_cyc ![0,1,2,3,6,7,5,4] (by decide) fun i => by
          fin_cases i <;> first | exact e01 | exact e12 | exact e23 | exact e36 | exact e67 | exact h.symm | exact e45.symm | exact e0y.symm
        have hn15 : ¬ H.Adj (v 1) (v 5) := fun h => hno_cyc ![0,1,5,6,7,2,3,4] (by decide) fun i => by
          fin_cases i <;> first | exact e01 | exact h | exact e56 | exact e67 | exact e27.symm | exact e23 | exact e34 | exact e0y.symm
        have e25 : H.Adj (v 5) (v 2) := force_adj_fin8_nc9 H v hvinj hvsurj 5 2 {2, 4, 6} (by simp)
          (by have := hdeg 5; simp; omega) fun j hj => by
            have hn05 : ¬ H.Adj (v 0) (v 5) := fun h => by rcases h0only 5 h with h | h | h <;> simp at h
            fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
        -- CDS3 `(0, 2, 3)`
        exact cds3_contra_nc9 v hvsurj 0 0 2 3 (Or.inl rfl) hnoCDS0 e0x e23 fun j => by
          fin_cases j
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inl e01)))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl e0y)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e25.symm))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e36))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e27))))
      · have e47 : H.Adj (v 7) (v 4) := force_adj_fin8_nc9 H v hvinj hvsurj 7 4 {4, 5, 6} (by simp)
          (by have := hdeg 7; simp; omega) fun j hj => by
            fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
        -- CDS3 `(0, 4, 5)` (`0 ~ 1,2,4`, `4 ~ 3,5,7`, `5 ~ 6`)
        exact cds3_contra_nc9 v hvsurj 0 0 4 5 (Or.inl rfl) hnoCDS0 e0y e45 fun j => by
          fin_cases j
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inl e01)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl e0x)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e34.symm))))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e56))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e47.symm))))
    · -- Case 3: `(x, y) = (2, 5)` (`N(0) = {1, 2, 5}`)
      have hn17 : ¬ H.Adj (v 1) (v 7) := fun h => hno_cyc ![0,1,7,6,5,4,3,2] (by decide) fun i => by
        fin_cases i <;> first | exact e01 | exact h | exact e67.symm | exact e56.symm | exact e45.symm | exact e34.symm | exact e23.symm | exact e0x.symm
      have hn47 : ¬ H.Adj (v 4) (v 7) := fun h => hno_cyc ![0,1,2,3,4,7,6,5] (by decide) fun i => by
        fin_cases i <;> first | exact e01 | exact e12 | exact e23 | exact e34 | exact h | exact e67.symm | exact e56.symm | exact e0y.symm
      have h7_25 : H.Adj (v 2) (v 7) ∨ H.Adj (v 5) (v 7) := by
        by_cases e27 : H.Adj (v 2) (v 7)
        · exact Or.inl e27
        · exact Or.inr (force_adj_fin8_nc9 H v hvinj hvsurj 7 5 {3, 5, 6} (by simp)
            (by have := hdeg 7; simp; omega) fun j hj => by
              fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide).symm
      -- CDS3 `(2, 0, 5)` (`2 ~ 3`, `0 ~ 1,2,5`, `5 ~ 4,6`, and `7 ~ 2 ∨ 7 ~ 5`)!
      exact cds3_contra_nc9 v hvsurj 0 2 0 5 (Or.inr (Or.inl rfl)) hnoCDS0 e0x.symm e0y fun j => by
        fin_cases j
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e01))))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl e23)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e45.symm))))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e56))))
        · rcases h7_25 with h27 | h57
          · exact Or.inr (Or.inr (Or.inr (Or.inl h27)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h57))))
    · -- Case 4: `(x, y) = (2, 6)` (`N(0) = {1, 2, 6}`)
      have hn17 : ¬ H.Adj (v 1) (v 7) := fun h => hno_cyc ![0,1,7,6,5,4,3,2] (by decide) fun i => by
        fin_cases i <;> first | exact e01 | exact h | exact e67.symm | exact e56.symm | exact e45.symm | exact e34.symm | exact e23.symm | exact e0x.symm
      have hn57 : ¬ H.Adj (v 5) (v 7) := fun h => hno_cyc ![0,1,2,3,4,5,7,6] (by decide) fun i => by
        fin_cases i <;> first | exact e01 | exact e12 | exact e23 | exact e34 | exact e45 | exact h | exact e67.symm | exact e0y.symm
      by_cases e27 : H.Adj (v 2) (v 7)
      · have hn13 : ¬ H.Adj (v 1) (v 3) := fun h => hno_cyc ![0,1,3,4,5,6,7,2] (by decide) fun i => by
          fin_cases i <;> first | exact e01 | exact h | exact e34 | exact e45 | exact e56 | exact e67 | exact e27.symm | exact e0x.symm
        have hn37 : ¬ H.Adj (v 3) (v 7) := fun h => hno_cyc ![0,1,2,7,3,4,5,6] (by decide) fun i => by
          fin_cases i <;> first | exact e01 | exact e12 | exact e27 | exact h.symm | exact e34 | exact e45 | exact e56 | exact e0y.symm
        have e47 : H.Adj (v 7) (v 4) := force_adj_fin8_nc9 H v hvinj hvsurj 7 4 {2, 4, 6} (by simp)
          (by have := hdeg 7; simp; omega) fun j hj => by
            fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
        have hn35 : ¬ H.Adj (v 3) (v 5) := fun h => hno_cyc ![0,1,2,3,5,4,7,6] (by decide) fun i => by
          fin_cases i <;> first | exact e01 | exact e12 | exact e23 | exact h | exact e45.symm | exact e47.symm | exact e67.symm | exact e0y.symm
        have e36 : H.Adj (v 3) (v 6) := force_adj_fin8_nc9 H v hvinj hvsurj 3 6 {2, 4, 6} (by simp)
          (by have := hdeg 3; simp; omega) fun j hj => by
            have hn03 : ¬ H.Adj (v 0) (v 3) := fun h => by rcases h0only 3 h with h | h | h <;> simp at h
            fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
        -- CDS3 `(0, 6, 3)` (`0 ~ 1,2,6`, `6 ~ 3,5,7`, `3 ~ 4`)!
        exact cds3_contra_nc9 v hvsurj 0 0 6 3 (Or.inl rfl) hnoCDS0 e0y e36.symm fun j => by
          fin_cases j
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inl e01)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl e0x)))
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e34))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e56.symm))))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e67))))
      · have e37 : H.Adj (v 7) (v 3) := force_adj_fin8_nc9 H v hvinj hvsurj 7 3 {3, 4, 6} (by simp)
          (by have := hdeg 7; simp; omega) fun j hj => by
            fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
        have e47 : H.Adj (v 7) (v 4) := force_adj_fin8_nc9 H v hvinj hvsurj 7 4 {3, 4, 6} (by simp)
          (by have := hdeg 7; simp; omega) fun j hj => by
            fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
        exact hno_cyc ![0,1,2,3,7,4,5,6] (by decide) fun i => by
          fin_cases i <;> first | exact e01 | exact e12 | exact e23 | exact e37.symm | exact e47 | exact e45 | exact e56 | exact e0y.symm
    · -- Case 5: `(x, y) = (3, 4)` (`N(0) = {1, 3, 4}`)
      have hn27 : ¬ H.Adj (v 2) (v 7) := fun h => hno_cyc ![0,1,2,7,6,5,4,3] (by decide) fun i => by
        fin_cases i <;> first | exact e01 | exact e12 | exact h | exact e67.symm | exact e56.symm | exact e45.symm | exact e34.symm | exact e0x.symm
      have hn37 : ¬ H.Adj (v 3) (v 7) := fun h => hno_cyc ![0,1,2,3,7,6,5,4] (by decide) fun i => by
        fin_cases i <;> first | exact e01 | exact e12 | exact e23 | exact h | exact e67.symm | exact e56.symm | exact e45.symm | exact e0y.symm
      have hn17 : ¬ H.Adj (v 1) (v 7) := fun h => hno_cyc ![0,3,2,1,7,6,5,4] (by decide) fun i => by
        fin_cases i <;> first | exact e0x | exact e23.symm | exact e12.symm | exact h | exact e67.symm | exact e56.symm | exact e45.symm | exact e0y.symm
      have e47 : H.Adj (v 7) (v 4) := force_adj_fin8_nc9 H v hvinj hvsurj 7 4 {4, 5, 6} (by simp)
        (by have := hdeg 7; simp; omega) fun j hj => by
          fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
      have e57 : H.Adj (v 7) (v 5) := force_adj_fin8_nc9 H v hvinj hvsurj 7 5 {4, 5, 6} (by simp)
        (by have := hdeg 7; simp; omega) fun j hj => by
          fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
      have hn25 : ¬ H.Adj (v 2) (v 5) := fun h => hno_cyc ![0,1,2,5,6,7,4,3] (by decide) fun i => by
        fin_cases i <;> first | exact e01 | exact e12 | exact h | exact e56 | exact e67 | exact e47 | exact e34.symm | exact e0x.symm
      have hn26 : ¬ H.Adj (v 2) (v 6) := fun h => hno_cyc ![0,1,2,6,7,5,4,3] (by decide) fun i => by
        fin_cases i <;> first | exact e01 | exact e12 | exact h | exact e67 | exact e57 | exact e45.symm | exact e34.symm | exact e0x.symm
      have e24 : H.Adj (v 2) (v 4) := force_adj_fin8_nc9 H v hvinj hvsurj 2 4 {1, 3, 4} (by simp)
        (by have := hdeg 2; simp; omega) fun j hj => by
          have hn02 : ¬ H.Adj (v 0) (v 2) := fun h => by rcases h0only 2 h with h | h | h <;> simp at h
          fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
      -- CDS3 `(0, 4, 5)` (`0 ~ 1,3,4`, `4 ~ 2,5,7`, `5 ~ 6`)!
      exact cds3_contra_nc9 v hvsurj 0 0 4 5 (Or.inl rfl) hnoCDS0 e0y e45 fun j => by
        fin_cases j
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl e01)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e24.symm))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl e0x)))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e56))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e47.symm))))
    · -- Case 6: `(x, y) = (3, 5)` (`N(0) = {1, 3, 5}`)
      have hn27 : ¬ H.Adj (v 2) (v 7) := fun h => hno_cyc ![0,1,2,7,6,5,4,3] (by decide) fun i => by
        fin_cases i <;> first | exact e01 | exact e12 | exact h | exact e67.symm | exact e56.symm | exact e45.symm | exact e34.symm | exact e0x.symm
      have hn47 : ¬ H.Adj (v 4) (v 7) := fun h => hno_cyc ![0,1,2,3,4,7,6,5] (by decide) fun i => by
        fin_cases i <;> first | exact e01 | exact e12 | exact e23 | exact e34 | exact h | exact e67.symm | exact e56.symm | exact e0y.symm
      have h7_15 : H.Adj (v 1) (v 7) ∨ H.Adj (v 5) (v 7) := by
        by_cases e17 : H.Adj (v 1) (v 7)
        · exact Or.inl e17
        · exact Or.inr (force_adj_fin8_nc9 H v hvinj hvsurj 7 5 {3, 5, 6} (by simp)
            (by have := hdeg 7; simp; omega) fun j hj => by
              fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide).symm
      -- CDS3 `(1, 0, 5)` (`1 ~ 2`, `0 ~ 1,3,5`, `5 ~ 4,6`, and `7 ~ 1 ∨ 7 ~ 5`)!
      exact cds3_contra_nc9 v hvsurj 0 1 0 5 (Or.inr (Or.inl rfl)) hnoCDS0 e01.symm e0y fun j => by
        fin_cases j
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl e12)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e0x))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e45.symm))))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e56))))
        · rcases h7_15 with h17 | h57
          · exact Or.inr (Or.inr (Or.inr (Or.inl h17)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h57))))
    · -- Case 7: `(x, y) = (3, 6)` (`N(0) = {1, 3, 6}`) — instant CDS3 `(3, 0, 6)`!
      exact cds3_contra_nc9 v hvsurj 0 3 0 6 (Or.inr (Or.inl rfl)) hnoCDS0 e0x.symm e0y fun j => by
        fin_cases j
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e01))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl e23.symm)))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl e34)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e56.symm))))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e67))))
    · -- Case 8: `(x, y) = (4, 5)` (`N(0) = {1, 4, 5}`) — forces `deg(1) < 3`!
      have hn37 : ¬ H.Adj (v 3) (v 7) := fun h => hno_cyc ![0,1,2,3,7,6,5,4] (by decide) fun i => by
        fin_cases i <;> first | exact e01 | exact e12 | exact e23 | exact h | exact e67.symm | exact e56.symm | exact e45.symm | exact e0x.symm
      have hn47 : ¬ H.Adj (v 4) (v 7) := fun h => hno_cyc ![0,1,2,3,4,7,6,5] (by decide) fun i => by
        fin_cases i <;> first | exact e01 | exact e12 | exact e23 | exact e34 | exact h | exact e67.symm | exact e56.symm | exact e0y.symm
      have hn17 : ¬ H.Adj (v 1) (v 7) := fun h => hno_cyc ![0,4,3,2,1,7,6,5] (by decide) fun i => by
        fin_cases i <;> first | exact e0x | exact e34.symm | exact e23.symm | exact e12.symm | exact h | exact e67.symm | exact e56.symm | exact e0y.symm
      have e27 : H.Adj (v 7) (v 2) := force_adj_fin8_nc9 H v hvinj hvsurj 7 2 {2, 5, 6} (by simp)
        (by have := hdeg 7; simp; omega) fun j hj => by
          fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
      have hn13 : ¬ H.Adj (v 1) (v 3) := fun h => hno_cyc ![0,1,3,2,7,6,5,4] (by decide) fun i => by
        fin_cases i <;> first | exact e01 | exact h | exact e23.symm | exact e27.symm | exact e67.symm | exact e56.symm | exact e45.symm | exact e0x.symm
      have hn14 : ¬ H.Adj (v 1) (v 4) := fun h => hno_cyc ![0,1,4,3,2,7,6,5] (by decide) fun i => by
        fin_cases i <;> first | exact e01 | exact h | exact e34.symm | exact e23.symm | exact e27.symm | exact e67.symm | exact e56.symm | exact e0y.symm
      have hn15 : ¬ H.Adj (v 1) (v 5) := fun h => hno_cyc ![0,1,5,6,7,2,3,4] (by decide) fun i => by
        fin_cases i <;> first | exact e01 | exact h | exact e56 | exact e67 | exact e27 | exact e23 | exact e34 | exact e0x.symm
      have hn16 : ¬ H.Adj (v 1) (v 6) := fun h => hno_cyc ![0,1,6,7,2,3,4,5] (by decide) fun i => by
        fin_cases i <;> first | exact e01 | exact h | exact e67 | exact e27 | exact e23 | exact e34 | exact e45 | exact e0y.symm
      exact deg_contra_fin8_nc9 H v hvinj hvsurj 1 {0, 2} (by have := hdeg 1; simp; omega) fun j hj => by
        fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
    · -- Case 9: `(x, y) = (4, 6)` (`N(0) = {1, 4, 6}`)
      have hn37 : ¬ H.Adj (v 3) (v 7) := fun h => hno_cyc ![0,1,2,3,7,6,5,4] (by decide) fun i => by
        fin_cases i <;> first | exact e01 | exact e12 | exact e23 | exact h | exact e67.symm | exact e56.symm | exact e45.symm | exact e0x.symm
      have hn57 : ¬ H.Adj (v 5) (v 7) := fun h => hno_cyc ![0,1,2,3,4,5,7,6] (by decide) fun i => by
        fin_cases i <;> first | exact e01 | exact e12 | exact e23 | exact e34 | exact e45 | exact h | exact e67.symm | exact e0y.symm
      have h7_14 : H.Adj (v 1) (v 7) ∨ H.Adj (v 4) (v 7) := by
        by_cases e17 : H.Adj (v 1) (v 7)
        · exact Or.inl e17
        · exact Or.inr (force_adj_fin8_nc9 H v hvinj hvsurj 7 4 {2, 4, 6} (by simp)
            (by have := hdeg 7; simp; omega) fun j hj => by
              fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide).symm
      -- CDS3 `(1, 0, 4)` (`1 ~ 2`, `0 ~ 1,4,6`, `4 ~ 3,5`, and `7 ~ 1 ∨ 7 ~ 4`)!
      exact cds3_contra_nc9 v hvsurj 0 1 0 4 (Or.inr (Or.inl rfl)) hnoCDS0 e01.symm e0x fun j => by
        fin_cases j
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl e12)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e34.symm))))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e45))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e0y))))
        · rcases h7_14 with h17 | h47
          · exact Or.inr (Or.inr (Or.inr (Or.inl h17)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h47))))
    · -- Case 10: `(x, y) = (5, 6)` (`N(0) = {1, 5, 6}`) — forces 8-cycle!
      have hn47 : ¬ H.Adj (v 4) (v 7) := fun h => hno_cyc ![0,1,2,3,4,7,6,5] (by decide) fun i => by
        fin_cases i <;> first | exact e01 | exact e12 | exact e23 | exact e34 | exact h | exact e67.symm | exact e56.symm | exact e0x.symm
      have hn57 : ¬ H.Adj (v 5) (v 7) := fun h => hno_cyc ![0,1,2,3,4,5,7,6] (by decide) fun i => by
        fin_cases i <;> first | exact e01 | exact e12 | exact e23 | exact e34 | exact e45 | exact h | exact e67.symm | exact e0y.symm
      have hn17 : ¬ H.Adj (v 1) (v 7) := fun h => hno_cyc ![0,5,4,3,2,1,7,6] (by decide) fun i => by
        fin_cases i <;> first | exact e0x | exact e45.symm | exact e34.symm | exact e23.symm | exact e12.symm | exact h | exact e67.symm | exact e0y.symm
      have e27 : H.Adj (v 7) (v 2) := force_adj_fin8_nc9 H v hvinj hvsurj 7 2 {2, 3, 6} (by simp)
        (by have := hdeg 7; simp; omega) fun j hj => by
          fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
      have e37 : H.Adj (v 7) (v 3) := force_adj_fin8_nc9 H v hvinj hvsurj 7 3 {2, 3, 6} (by simp)
        (by have := hdeg 7; simp; omega) fun j hj => by
          fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
      exact hno_cyc ![0,1,2,7,3,4,5,6] (by decide) fun i => by
        fin_cases i <;> first | exact e01 | exact e12 | exact e27.symm | exact e37 | exact e34 | exact e45 | exact e56 | exact e0y.symm
  rcases lt_or_gt_of_ne hab_ne with hlt | hgt
  · exact hmain a b hlt ha_rng.1 ha_rng.2.1 ha_rng.2.2 hb_rng.1 hb_rng.2.1 hb_rng.2.2 ha0 hb0 hN0_only
  · exact hmain b a hgt hb_rng.1 hb_rng.2.1 hb_rng.2.2 ha_rng.1 ha_rng.2.1 ha_rng.2.2 hb0 ha0
      fun j hj => by rcases hN0_only j hj with h | h | h; exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h)]

/-- Every connected `8`-vertex `δ ≥ 3` fibre `Y` with no `≤ 3`-vertex CDS containing a degree-3
vertex carries a Hamiltonian `8`-cycle. -/
theorem nc9_hamCycle_of_noCDS3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (hY8 : Y.card = 8) (hYconn : (G.induce (Y : Set V)).Connected)
    (hYint : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card)
    (hnoCDS3 : ∀ D : Finset V, D ⊆ Y → D.card ≤ 3 → IsConnectedSet G D →
      (∀ w ∈ Y, w ∈ D ∨ ∃ d ∈ D, G.Adj d w) →
      ∀ a ∈ D, (G.neighborFinset a ∩ Y).card = 3 → False) :
    Nonempty (CycleVec (G.induce (Y : Set V)) 8) := by
  classical
  let H := G.induce (Y : Set V)
  have hcardY : Fintype.card (Y : Set V) = 8 := (Fintype.card_coe Y).trans hY8
  have hdegH : ∀ u : (Y : Set V), 3 ≤ H.degree u := fun u => by
    rw [induce_deg_eq_inter_nc9]; exact hYint u.1 u.2
  by_contra hnocyc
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
  have hk_ge6 : 6 ≤ k := max_path_len_ge6_of_deg3_nc9 G Y hY8 hYconn hYint P hmax
  have hk_le7 : k ≤ 7 := by
    have hle := Fintype.card_le_of_injective P.f P.inj
    rw [Fintype.card_fin, hcardY] at hle; omega
  rcases (by omega : k = 6 ∨ k = 7) with rfl | rfl
  · -- Case `k = 6`: 7-vertex max path `P` + 1 outside vertex `w` ⇒ `K_{3,5}` + 2-vertex CDS `{w, P.f 1}`!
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
      · simp only [v, dif_pos hi, dif_neg hj] at hij
        exact absurd ⟨⟨i.val, hi⟩, hij⟩ hwP
      · simp only [v, dif_neg hi, dif_pos hj] at hij
        exact absurd ⟨⟨j.val, hj⟩, hij.symm⟩ hwP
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
        exact deg_contra_fin8_nc9 H v hvinj hvsurj 7 {2, 4} (by have := hdegH (v 7); simp; omega)
          fun j hj => by fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
      · exact deg_contra_fin8_nc9 H v hvinj hvsurj 7 {2, 5} (by have := hdegH (v 7); simp; omega)
          fun j hj => by fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
    have hw4 : ¬ H.Adj (v 7) (v 4) := fun h4 => by
      have h3 : ¬ H.Adj (v 7) (v 3) := fun h => hw34 ⟨h, h4⟩
      have h5 : ¬ H.Adj (v 7) (v 5) := fun h => hw45 ⟨h4, h⟩
      exact deg_contra_fin8_nc9 H v hvinj hvsurj 7 {1, 4} (by have := hdegH (v 7); simp; omega)
        fun j hj => by fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
    have hw_sub : ∀ j : Fin 8, H.Adj (v 7) (v j) → j ∈ ({1, 3, 5} : Finset (Fin 8)) := fun j hj => by
      fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
    have hw1 : H.Adj (v 7) (v 1) := force_adj_fin8_nc9 H v hvinj hvsurj 7 1 {1, 3, 5} (by simp)
      (by have := hdegH (v 7); simp; omega) hw_sub
    have hw3 : H.Adj (v 7) (v 3) := force_adj_fin8_nc9 H v hvinj hvsurj 7 3 {1, 3, 5} (by simp)
      (by have := hdegH (v 7); simp; omega) hw_sub
    have hw5 : H.Adj (v 7) (v 5) := force_adj_fin8_nc9 H v hvinj hvsurj 7 5 {1, 3, 5} (by simp)
      (by have := hdegH (v 7); simp; omega) hw_sub
    have hw_deg3 : (G.neighborFinset (v 7).1 ∩ Y).card = 3 := by
      rw [← induce_deg_eq_inter_nc9]
      change H.degree (v 7) = 3
      have hle : H.degree (v 7) ≤ 3 := by
        by_contra hgt
        exact deg_contra_fin8_nc9 H v hvinj hvsurj 7 {1, 3, 5} (by simp; omega) hw_sub
      have hge := hdegH (v 7); omega
    have h04 : ¬ H.Adj (v 0) (v 4) := fun h => hno_p8 ![7,3,2,1,0,4,5,6] (by decide) fun j => by
      fin_cases j <;> first | exact hw3 | exact e23.symm | exact e12.symm | exact e01.symm | exact h | exact e45 | exact e56
    have h24 : ¬ H.Adj (v 2) (v 4) := fun h => hno_p8 ![0,1,7,3,2,4,5,6] (by decide) fun j => by
      fin_cases j <;> first | exact e01 | exact hw1.symm | exact hw3 | exact e23.symm | exact h | exact e45 | exact e56
    have h46 : ¬ H.Adj (v 4) (v 6) := fun h => hno_p8 ![0,1,2,3,7,5,6,4] (by decide) fun j => by
      fin_cases j <;> first | exact e01 | exact e12 | exact e23 | exact hw3.symm | exact hw5 | exact e56 | exact h.symm
    have h41 : H.Adj (v 4) (v 1) := force_adj_fin8_nc9 H v hvinj hvsurj 4 1 {1, 3, 5} (by simp)
      (by have := hdegH (v 4); simp; omega) fun j hj => by
        fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
    have h06 : ¬ H.Adj (v 0) (v 6) := fun h => hno_p8 ![7,1,2,3,4,5,6,0] (by decide) fun j => by
      fin_cases j <;> first | exact hw1 | exact e12 | exact e23 | exact e34 | exact e45 | exact e56 | exact h.symm
    have h26 : ¬ H.Adj (v 2) (v 6) := fun h => hno_p8 ![0,1,7,5,4,3,2,6] (by decide) fun j => by
      fin_cases j <;> first | exact e01 | exact hw1.symm | exact hw5 | exact e45.symm | exact e34.symm | exact e23.symm | exact h
    have h61 : H.Adj (v 6) (v 1) := force_adj_fin8_nc9 H v hvinj hvsurj 6 1 {1, 3, 5} (by simp)
      (by have := hdegH (v 6); simp; omega) fun j hj => by
        fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
    exact cds2_contra_nc9 v hvsurj 7 1
      (fun D hDsub hDcard hDconn hDdom hwD => hnoCDS3 D hDsub hDcard hDconn hDdom (v 7).1 hwD hw_deg3)
      hw1 fun j => by
        fin_cases j
        · exact Or.inr (Or.inr (Or.inr e01.symm))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr e12))
        · exact Or.inr (Or.inr (Or.inl hw3))
        · exact Or.inr (Or.inr (Or.inr h41.symm))
        · exact Or.inr (Or.inr (Or.inl hw5))
        · exact Or.inr (Or.inr (Or.inr h61.symm))
        · exact Or.inl rfl
  · -- Case `k = 7`: spanning path `P` on 8 vertices, no 8-cycle ⇒ Ore gives `deg(0) = 3 ∨ deg(7) = 3`!
    have hsum_le7 : H.degree (P.f 0) + H.degree (P.f (Fin.last 7)) ≤ 7 := by
      by_contra hgt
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
        have hle : (A ∪ M).card ≤ 7 := by
          calc (A ∪ M).card ≤ (Finset.univ : Finset (Fin 7)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = 7 := by simp
        omega
      obtain ⟨m, hm⟩ := hAM_ne
      have hmA : H.Adj (P.f 0) (P.f m.succ) := (Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).2
      have hmM : H.Adj (P.f m.castSucc) (P.f (Fin.last 7)) := (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2
      refine hnocyc ⟨⟨by omega, fun i =>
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
    have h0ge := hdegH (P.f 0); have h7ge := hdegH (P.f (Fin.last 7))
    rcases (by omega : H.degree (P.f 0) = 3 ∨ H.degree (P.f (Fin.last 7)) = 3) with hd0 | hd7
    · refine nc9_P8_noCycle_deg0 G Y hY8 hYint P hd0 hnocyc fun D hDs hDc hDcn hDdm h0D =>
        hnoCDS3 D hDs hDc hDcn hDdm (P.f 0).1 h0D (by rw [← induce_deg_eq_inter_nc9]; exact hd0)
    · let Q := P.reverse
      have hQ0 : Q.f 0 = P.f (Fin.last 7) := P.reverse_zero
      have hQd0 : H.degree (Q.f 0) = 3 := by rw [hQ0]; exact hd7
      refine nc9_P8_noCycle_deg0 G Y hY8 hYint Q hQd0 hnocyc fun D hDs hDc hDcn hDdm h0D =>
        hnoCDS3 D hDs hDc hDcn hDdm (Q.f 0).1 h0D (by rw [← induce_deg_eq_inter_nc9]; exact hQd0)

/-! ## Part 3 — `nc9_P8_ham`: Hamiltonian 8-fibre without anchored CDS≤3 has an `Az → Au` spanning path -/

omit [Fintype V] in
private lemma nc9_ham02 (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (hY8 : Y.card = 8)
    (Cyc : CycleVec (G.induce (Y : Set V)) 8)
    (hdeg1 : 4 ≤ (G.induce (Y : Set V)).degree (Cyc.f 1))
    (hnoCDS0 : ∀ D : Finset V, D ⊆ Y → D.card ≤ 3 → IsConnectedSet G D →
      (∀ w ∈ Y, w ∈ D ∨ ∃ d ∈ D, G.Adj d w) → (Cyc.f 0).1 ∈ D → False) :
    ∃ P : PathVec (G.induce (Y : Set V)) 7, P.f 0 = Cyc.f 0 ∧ P.f (Fin.last 7) = Cyc.f 2 := by
  classical
  let H := G.induce (Y : Set V)
  let v := Cyc.f
  change 4 ≤ H.degree (v 1) at hdeg1
  have hcardY : Fintype.card (Y : Set V) = 8 := (Fintype.card_coe Y).trans hY8
  have hvinj : Function.Injective v := Cyc.inj
  have hvsurj : Function.Surjective v :=
    ((Fintype.bijective_iff_injective_and_card v).mpr ⟨hvinj, by rw [Fintype.card_fin, hcardY]⟩).2
  have e01 : H.Adj (v 0) (v 1) := Cyc.adj 0
  have e12 : H.Adj (v 1) (v 2) := Cyc.adj 1
  have e23 : H.Adj (v 2) (v 3) := Cyc.adj 2
  have e34 : H.Adj (v 3) (v 4) := Cyc.adj 3
  have e45 : H.Adj (v 4) (v 5) := Cyc.adj 4
  have e56 : H.Adj (v 5) (v 6) := Cyc.adj 5
  have e67 : H.Adj (v 6) (v 7) := Cyc.adj 6
  have e70 : H.Adj (v 7) (v 0) := Cyc.adj 7
  by_contra hno
  have hnoP : ∀ (perm : Fin 8 → Fin 8), Function.Injective perm → perm 0 = 0 → perm (Fin.last 7) = 2 →
      (∀ i : Fin 7, H.Adj (v (perm i.castSucc)) (v (perm i.succ))) → False :=
    fun perm hp h0 hl hs => hno ⟨⟨fun i => v (perm i), hvinj.comp hp, hs⟩, by dsimp [v]; exact congrArg Cyc.f h0, by dsimp [v]; exact congrArg Cyc.f hl⟩
  have hn13 : ¬ H.Adj (v 1) (v 3) := fun h => hnoP ![0,7,6,5,4,3,1,2] (by decide) rfl rfl fun i => by
    fin_cases i <;> first | exact e70.symm | exact e67.symm | exact e56.symm | exact e45.symm | exact e34.symm | exact h.symm | exact e12
  have hn17 : ¬ H.Adj (v 1) (v 7) := fun h => hnoP ![0,1,7,6,5,4,3,2] (by decide) rfl rfl fun i => by
    fin_cases i <;> first | exact e01 | exact h | exact e67.symm | exact e56.symm | exact e45.symm | exact e34.symm | exact e23.symm
  by_cases e15 : H.Adj (v 1) (v 5)
  · have hn14 : ¬ H.Adj (v 1) (v 4) := fun h => hnoP ![0,7,6,5,1,4,3,2] (by decide) rfl rfl fun i => by
      fin_cases i <;> first | exact e70.symm | exact e67.symm | exact e56.symm | exact e15.symm | exact h | exact e34.symm | exact e23.symm
    have hn16 : ¬ H.Adj (v 1) (v 6) := fun h => hnoP ![0,7,6,1,5,4,3,2] (by decide) rfl rfl fun i => by
      fin_cases i <;> first | exact e70.symm | exact e67.symm | exact h.symm | exact e15 | exact e45.symm | exact e34.symm | exact e23.symm
    exact deg_contra_fin8_nc9 H v hvinj hvsurj 1 {0, 2, 5} (by simp; omega) fun j hj => by
      fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
  · have e14 : H.Adj (v 1) (v 4) := force_adj_fin8_nc9 H v hvinj hvsurj 1 4 {0, 2, 4, 6} (by simp)
      (by simp; omega) fun j hj => by fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
    have e16 : H.Adj (v 1) (v 6) := force_adj_fin8_nc9 H v hvinj hvsurj 1 6 {0, 2, 4, 6} (by simp)
      (by simp; omega) fun j hj => by fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
    -- CDS3 `(0, 1, 4)` (`0 ~ 7,1`, `1 ~ 2,4,6`, `4 ~ 3,5`)!
    exact cds3_contra_nc9 v hvsurj 0 0 1 4 (Or.inl rfl) hnoCDS0 e01 e14 fun j => by
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e12))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e34.symm))))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e45))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e16))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl e70.symm)))

omit [Fintype V] in
private lemma nc9_ham03 (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (hY8 : Y.card = 8)
    (Cyc : CycleVec (G.induce (Y : Set V)) 8)
    (hdeg1 : 4 ≤ (G.induce (Y : Set V)).degree (Cyc.f 1))
    (hdeg2 : 4 ≤ (G.induce (Y : Set V)).degree (Cyc.f 2))
    (hnoCDS0 : ∀ D : Finset V, D ⊆ Y → D.card ≤ 3 → IsConnectedSet G D →
      (∀ w ∈ Y, w ∈ D ∨ ∃ d ∈ D, G.Adj d w) → (Cyc.f 0).1 ∈ D → False)
    (hnoCDS3 : ∀ D : Finset V, D ⊆ Y → D.card ≤ 3 → IsConnectedSet G D →
      (∀ w ∈ Y, w ∈ D ∨ ∃ d ∈ D, G.Adj d w) → (Cyc.f 3).1 ∈ D → False) :
    ∃ P : PathVec (G.induce (Y : Set V)) 7, P.f 0 = Cyc.f 0 ∧ P.f (Fin.last 7) = Cyc.f 3 := by
  classical
  let H := G.induce (Y : Set V)
  let v := Cyc.f
  change 4 ≤ H.degree (v 1) at hdeg1
  have hcardY : Fintype.card (Y : Set V) = 8 := (Fintype.card_coe Y).trans hY8
  have hvinj : Function.Injective v := Cyc.inj
  have hvsurj : Function.Surjective v :=
    ((Fintype.bijective_iff_injective_and_card v).mpr ⟨hvinj, by rw [Fintype.card_fin, hcardY]⟩).2
  have e01 : H.Adj (v 0) (v 1) := Cyc.adj 0
  have e12 : H.Adj (v 1) (v 2) := Cyc.adj 1
  have e23 : H.Adj (v 2) (v 3) := Cyc.adj 2
  have e34 : H.Adj (v 3) (v 4) := Cyc.adj 3
  have e45 : H.Adj (v 4) (v 5) := Cyc.adj 4
  have e56 : H.Adj (v 5) (v 6) := Cyc.adj 5
  have e67 : H.Adj (v 6) (v 7) := Cyc.adj 6
  have e70 : H.Adj (v 7) (v 0) := Cyc.adj 7
  by_contra hno
  have hnoP : ∀ (perm : Fin 8 → Fin 8), Function.Injective perm → perm 0 = 0 → perm (Fin.last 7) = 3 →
      (∀ i : Fin 7, H.Adj (v (perm i.castSucc)) (v (perm i.succ))) → False :=
    fun perm hp h0 hl hs => hno ⟨⟨fun i => v (perm i), hvinj.comp hp, hs⟩, by dsimp [v]; exact congrArg Cyc.f h0, by dsimp [v]; exact congrArg Cyc.f hl⟩
  change 4 ≤ H.degree (v 2) at hdeg2
  have hn14 : ¬ H.Adj (v 1) (v 4) := fun h => hnoP ![0,7,6,5,4,1,2,3] (by decide) rfl rfl fun i => by
    fin_cases i <;> first | exact e70.symm | exact e67.symm | exact e56.symm | exact e45.symm | exact h.symm | exact e12 | exact e23
  have hn27 : ¬ H.Adj (v 2) (v 7) := fun h => hnoP ![0,1,2,7,6,5,4,3] (by decide) rfl rfl fun i => by
    fin_cases i <;> first | exact e01 | exact e12 | exact h | exact e67.symm | exact e56.symm | exact e45.symm | exact e34.symm
  by_cases e17 : H.Adj (v 1) (v 7)
  · have hn02 : ¬ H.Adj (v 0) (v 2) := fun h => hnoP ![0,2,1,7,6,5,4,3] (by decide) rfl rfl fun i => by
      fin_cases i <;> first | exact h | exact e12.symm | exact e17 | exact e67.symm | exact e56.symm | exact e45.symm | exact e34.symm
    have hn24 : ¬ H.Adj (v 2) (v 4) := fun h => hnoP ![0,1,7,6,5,4,2,3] (by decide) rfl rfl fun i => by
      fin_cases i <;> first | exact e01 | exact e17 | exact e67.symm | exact e56.symm | exact e45.symm | exact h.symm | exact e23
    have hn26 : ¬ H.Adj (v 2) (v 6) := fun h => hnoP ![0,7,1,2,6,5,4,3] (by decide) rfl rfl fun i => by
      fin_cases i <;> first | exact e70.symm | exact e17.symm | exact e12 | exact h | exact e56.symm | exact e45.symm | exact e34.symm
    exact deg_contra_fin8_nc9 H v hvinj hvsurj 2 {1, 3, 5} (by simp; omega) fun j hj => by
      fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
  · by_cases e15 : H.Adj (v 1) (v 5)
    · have hn24 : ¬ H.Adj (v 2) (v 4) := fun h => hnoP ![0,7,6,5,1,2,4,3] (by decide) rfl rfl fun i => by
        fin_cases i <;> first | exact e70.symm | exact e67.symm | exact e56.symm | exact e15.symm | exact e12 | exact h | exact e34.symm
      have hn26 : ¬ H.Adj (v 2) (v 6) := fun h => hnoP ![0,7,6,2,1,5,4,3] (by decide) rfl rfl fun i => by
        fin_cases i <;> first | exact e70.symm | exact e67.symm | exact h.symm | exact e12.symm | exact e15 | exact e45.symm | exact e34.symm
      have e02 : H.Adj (v 2) (v 0) := force_adj_fin8_nc9 H v hvinj hvsurj 2 0 {0, 1, 3, 5} (by simp)
        (by simp; omega) fun j hj => by fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
      have e25 : H.Adj (v 2) (v 5) := force_adj_fin8_nc9 H v hvinj hvsurj 2 5 {0, 1, 3, 5} (by simp)
        (by simp; omega) fun j hj => by fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
      -- CDS3 `(0, 2, 5)` (`0 ~ 1,2,7`, `2 ~ 3,5`, `5 ~ 4,6`)!
      exact cds3_contra_nc9 v hvsurj 0 0 2 5 (Or.inl rfl) hnoCDS0 e02.symm e25 fun j => by
        fin_cases j
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl e01)))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e23))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e45.symm))))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e56))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl e70.symm)))
    · have e13 : H.Adj (v 1) (v 3) := force_adj_fin8_nc9 H v hvinj hvsurj 1 3 {0, 2, 3, 6} (by simp)
        (by simp; omega) fun j hj => by fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
      have e16 : H.Adj (v 1) (v 6) := force_adj_fin8_nc9 H v hvinj hvsurj 1 6 {0, 2, 3, 6} (by simp)
        (by simp; omega) fun j hj => by fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
      -- CDS3 `(3, 1, 6)` containing `3` (`3 ~ 1,2,4`, `1 ~ 0,6`, `6 ~ 5,7`)!
      exact cds3_contra_nc9 v hvsurj 3 3 1 6 (Or.inl rfl) hnoCDS3 e13.symm e16 fun j => by
        fin_cases j
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e01.symm))))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inl e23.symm)))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl e34)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e56.symm))))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e67))))

omit [Fintype V] in
private lemma nc9_ham04 (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (hY8 : Y.card = 8)
    (Cyc : CycleVec (G.induce (Y : Set V)) 8)
    (hdeg1 : 4 ≤ (G.induce (Y : Set V)).degree (Cyc.f 1))
    (hdeg2 : 4 ≤ (G.induce (Y : Set V)).degree (Cyc.f 2))
    (hdeg3 : 4 ≤ (G.induce (Y : Set V)).degree (Cyc.f 3))
    (hdeg7 : 4 ≤ (G.induce (Y : Set V)).degree (Cyc.f 7))
    (hnoCDS0 : ∀ D : Finset V, D ⊆ Y → D.card ≤ 3 → IsConnectedSet G D →
      (∀ w ∈ Y, w ∈ D ∨ ∃ d ∈ D, G.Adj d w) → (Cyc.f 0).1 ∈ D → False) :
    ∃ P : PathVec (G.induce (Y : Set V)) 7, P.f 0 = Cyc.f 0 ∧ P.f (Fin.last 7) = Cyc.f 4 := by
  classical
  let H := G.induce (Y : Set V)
  let v := Cyc.f
  change 4 ≤ H.degree (v 1) at hdeg1
  have hcardY : Fintype.card (Y : Set V) = 8 := (Fintype.card_coe Y).trans hY8
  have hvinj : Function.Injective v := Cyc.inj
  have hvsurj : Function.Surjective v :=
    ((Fintype.bijective_iff_injective_and_card v).mpr ⟨hvinj, by rw [Fintype.card_fin, hcardY]⟩).2
  have e01 : H.Adj (v 0) (v 1) := Cyc.adj 0
  have e12 : H.Adj (v 1) (v 2) := Cyc.adj 1
  have e23 : H.Adj (v 2) (v 3) := Cyc.adj 2
  have e34 : H.Adj (v 3) (v 4) := Cyc.adj 3
  have e45 : H.Adj (v 4) (v 5) := Cyc.adj 4
  have e56 : H.Adj (v 5) (v 6) := Cyc.adj 5
  have e67 : H.Adj (v 6) (v 7) := Cyc.adj 6
  have e70 : H.Adj (v 7) (v 0) := Cyc.adj 7
  by_contra hno
  have hnoP : ∀ (perm : Fin 8 → Fin 8), Function.Injective perm → perm 0 = 0 → perm (Fin.last 7) = 4 →
      (∀ i : Fin 7, H.Adj (v (perm i.castSucc)) (v (perm i.succ))) → False :=
    fun perm hp h0 hl hs => hno ⟨⟨fun i => v (perm i), hvinj.comp hp, hs⟩, by dsimp [v]; exact congrArg Cyc.f h0, by dsimp [v]; exact congrArg Cyc.f hl⟩
  change 4 ≤ H.degree (v 2) at hdeg2
  change 4 ≤ H.degree (v 3) at hdeg3
  change 4 ≤ H.degree (v 7) at hdeg7
  have hn15 : ¬ H.Adj (v 1) (v 5) := fun h => hnoP ![0,7,6,5,1,2,3,4] (by decide) rfl rfl fun i => by
    fin_cases i <;> first | exact e70.symm | exact e67.symm | exact e56.symm | exact h.symm | exact e12 | exact e23 | exact e34
  have hn37 : ¬ H.Adj (v 3) (v 7) := fun h => hnoP ![0,1,2,3,7,6,5,4] (by decide) rfl rfl fun i => by
    fin_cases i <;> first | exact e01 | exact e12 | exact e23 | exact h | exact e67.symm | exact e56.symm | exact e45.symm
  by_cases e17 : H.Adj (v 1) (v 7)
  · have hn03 : ¬ H.Adj (v 0) (v 3) := fun h => hnoP ![0,3,2,1,7,6,5,4] (by decide) rfl rfl fun i => by
      fin_cases i <;> first | exact h | exact e23.symm | exact e12.symm | exact e17 | exact e67.symm | exact e56.symm | exact e45.symm
    have hn25 : ¬ H.Adj (v 2) (v 5) := fun h => hnoP ![0,1,7,6,5,2,3,4] (by decide) rfl rfl fun i => by
      fin_cases i <;> first | exact e01 | exact e17 | exact e67.symm | exact e56.symm | exact h.symm | exact e23 | exact e34
    have hn36 : ¬ H.Adj (v 3) (v 6) := fun h => hnoP ![0,7,1,2,3,6,5,4] (by decide) rfl rfl fun i => by
      fin_cases i <;> first | exact e70.symm | exact e17.symm | exact e12 | exact e23 | exact h | exact e56.symm | exact e45.symm
    have e13 : H.Adj (v 3) (v 1) := force_adj_fin8_nc9 H v hvinj hvsurj 3 1 {1, 2, 4, 5} (by simp)
      (by simp; omega) fun j hj => by fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
    have hn27 : ¬ H.Adj (v 2) (v 7) := fun h => hnoP ![0,1,3,2,7,6,5,4] (by decide) rfl rfl fun i => by
      fin_cases i <;> first | exact e01 | exact e13.symm | exact e23.symm | exact h | exact e67.symm | exact e56.symm | exact e45.symm
    have hn02 : ¬ H.Adj (v 0) (v 2) := fun h => hnoP ![0,2,3,1,7,6,5,4] (by decide) rfl rfl fun i => by
      fin_cases i <;> first | exact h | exact e23 | exact e13 | exact e17 | exact e67.symm | exact e56.symm | exact e45.symm
    have hn26 : ¬ H.Adj (v 2) (v 6) := fun h => hnoP ![0,7,1,3,2,6,5,4] (by decide) rfl rfl fun i => by
      fin_cases i <;> first | exact e70.symm | exact e17.symm | exact e13.symm | exact e23.symm | exact h | exact e56.symm | exact e45.symm
    exact deg_contra_fin8_nc9 H v hvinj hvsurj 2 {1, 3, 4} (by simp; omega) fun j hj => by
      fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
  · by_cases e13 : H.Adj (v 1) (v 3)
    · have hn27 : ¬ H.Adj (v 2) (v 7) := fun h => hnoP ![0,1,3,2,7,6,5,4] (by decide) rfl rfl fun i => by
        fin_cases i <;> first | exact e01 | exact e13 | exact e23.symm | exact h | exact e67.symm | exact e56.symm | exact e45.symm
      have e47 : H.Adj (v 7) (v 4) := force_adj_fin8_nc9 H v hvinj hvsurj 7 4 {0, 4, 5, 6} (by simp)
        (by simp; omega) fun j hj => by fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
      have e57 : H.Adj (v 7) (v 5) := force_adj_fin8_nc9 H v hvinj hvsurj 7 5 {0, 4, 5, 6} (by simp)
        (by simp; omega) fun j hj => by fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
      -- CDS3 `(1, 0, 7)` (`1 ~ 2,3`, `0 ~ 1,7`, `7 ~ 4,5,6`)!
      exact cds3_contra_nc9 v hvsurj 0 1 0 7 (Or.inr (Or.inl rfl)) hnoCDS0 e01.symm e70.symm fun j => by
        fin_cases j
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl e12)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl e13)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e47))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e57))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e67.symm))))
        · exact Or.inr (Or.inr (Or.inl rfl))
    · have e14 : H.Adj (v 1) (v 4) := force_adj_fin8_nc9 H v hvinj hvsurj 1 4 {0, 2, 4, 6} (by simp)
        (by simp; omega) fun j hj => by fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
      have e16 : H.Adj (v 1) (v 6) := force_adj_fin8_nc9 H v hvinj hvsurj 1 6 {0, 2, 4, 6} (by simp)
        (by simp; omega) fun j hj => by fin_cases j <;> first | exact absurd hj (H.loopless.irrefl _) | exact absurd hj (by assumption) | exact absurd hj.symm (by assumption) | decide
      -- CDS3 `(0, 1, 4)` (`0 ~ 1,7`, `1 ~ 2,4,6`, `4 ~ 3,5`)!
      exact cds3_contra_nc9 v hvsurj 0 0 1 4 (Or.inl rfl) hnoCDS0 e01 e14 fun j => by
        fin_cases j
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e12))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e34.symm))))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e45))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e16))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl e70.symm)))

/-- Every Hamiltonian `8`-vertex `δ ≥ 3` fibre `Y` with disjoint nonempty `Au, Az ⊆ Y`,
`D3(Y) ⊆ Au ∪ Az`, and no `≤ 3`-vertex CDS containing a vertex of `Au ∪ Az` carries a spanning
path from `Az` to `Au`. -/
theorem nc9_P8_ham (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (hY8 : Y.card = 8)
    (Cyc : CycleVec (G.induce (Y : Set V)) 8)
    (Au Az : Finset V) (_hAuSub : Au ⊆ Y) (_hAzSub : Az ⊆ Y)
    (hdisj : Disjoint Au Az) (hAuNe : Au.Nonempty) (hAzNe : Az.Nonempty)
    (hdeg4 : ∀ v ∈ Y, v ∉ Au → v ∉ Az → 4 ≤ (G.neighborFinset v ∩ Y).card)
    (hnoCDS3 : ∀ D : Finset V, D ⊆ Y → D.card ≤ 3 → IsConnectedSet G D →
      (∀ w ∈ Y, w ∈ D ∨ ∃ d ∈ D, G.Adj d w) →
      ∀ a ∈ D, a ∈ Au ∨ a ∈ Az → False) :
    ∃ (xz xu : V), xz ∈ Az ∧ xu ∈ Au ∧
      ∃ P : PathVec G 7, P.f 0 = xz ∧ P.f (Fin.last 7) = xu ∧ ∀ i, P.f i ∈ Y := by
  classical
  let H := G.induce (Y : Set V)
  have hcardY : Fintype.card (Y : Set V) = 8 := (Fintype.card_coe Y).trans hY8
  -- Lift an induced `PathVec H 7` to `PathVec G 7`.
  have liftP : ∀ (P : PathVec H 7), (P.f 0).1 ∈ Az → (P.f (Fin.last 7)).1 ∈ Au →
      ∃ (xz xu : V), xz ∈ Az ∧ xu ∈ Au ∧
        ∃ Q : PathVec G 7, Q.f 0 = xz ∧ Q.f (Fin.last 7) = xu ∧ ∀ i, Q.f i ∈ Y := fun P h0 hl =>
    ⟨(P.f 0).1, (P.f (Fin.last 7)).1, h0, hl,
      ⟨fun i => (P.f i).1, fun i j hij => P.inj (Subtype.ext hij), fun i => P.adj i⟩,
      rfl, rfl, fun i => (P.f i).2⟩
  -- Cyclic distance on `Fin 8` (in `{0, 1, 2, 3, 4}`).
  let cdist : Fin 8 → Fin 8 → ℕ := fun i j =>
    min ((j.val + 8 - i.val) % 8) ((i.val + 8 - j.val) % 8)
  -- Pick a pair `(i0, j0)` minimizing `cdist i j` over `Cyc.f i ∈ Az, Cyc.f j ∈ Au`!
  have hsurj : Function.Surjective Cyc.f :=
    ((Fintype.bijective_iff_injective_and_card Cyc.f).mpr ⟨Cyc.inj, by rw [Fintype.card_fin, hcardY]⟩).2
  let Pairs : Finset (Fin 8 × Fin 8) :=
    Finset.univ.filter (fun p : Fin 8 × Fin 8 => (Cyc.f p.1).1 ∈ Az ∧ (Cyc.f p.2).1 ∈ Au)
  have hPairs_ne : Pairs.Nonempty := by
    obtain ⟨z0, hz0⟩ := hAzNe; obtain ⟨u0, hu0⟩ := hAuNe
    obtain ⟨iz, hiz⟩ := hsurj ⟨z0, _hAzSub hz0⟩
    obtain ⟨iu, hiu⟩ := hsurj ⟨u0, _hAuSub hu0⟩
    exact ⟨(iz, iu), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hiz]; exact hz0, by rw [hiu]; exact hu0⟩⟩
  obtain ⟨⟨i0, j0⟩, hP0, hmin⟩ := Finset.exists_min_image Pairs (fun p => cdist p.1 p.2) hPairs_ne
  have hi0_Az : (Cyc.f i0).1 ∈ Az := (Finset.mem_filter.mp hP0).2.1
  have hj0_Au : (Cyc.f j0).1 ∈ Au := (Finset.mem_filter.mp hP0).2.2
  have hi0j0 : i0 ≠ j0 := fun h => Finset.disjoint_left.mp hdisj hj0_Au (h ▸ hi0_Az)
  let d := cdist i0 j0
  have hd_pos : 1 ≤ d := by
    dsimp [d, cdist]; have : i0.val ≠ j0.val := fun h => hi0j0 (Fin.ext h); omega
  have hd_le4 : d ≤ 4 := by dsimp [d, cdist]; omega
  -- Align `Cyc` to `C'` with `C'.f 0 = Cyc.f i0`, `C'.f d = Cyc.f j0`, preserving `cdist` minimality!
  have halign : ∃ C' : CycleVec H 8,
      (C'.f 0).1 ∈ Az ∧ (C'.f ⟨d, by omega⟩).1 ∈ Au ∧
      ∀ a b : Fin 8, (C'.f a).1 ∈ Az → (C'.f b).1 ∈ Au → d ≤ cdist a b := by
    let d1 := (j0.val + 8 - i0.val) % 8
    let d2 := (i0.val + 8 - j0.val) % 8
    by_cases hle : d1 ≤ d2
    · refine ⟨Cyc.rotate i0, ?_, ?_, ?_⟩
      · have h0 : (Cyc.rotate i0).f 0 = Cyc.f i0 := congrArg Cyc.f (Fin.ext (by dsimp [CycleVec.rotate]; omega))
        rw [h0]; exact hi0_Az
      · have hd_eq : d = d1 := min_eq_left hle
        have h1 : (Cyc.rotate i0).f ⟨d, by omega⟩ = Cyc.f j0 :=
          congrArg Cyc.f (Fin.ext (by dsimp [CycleVec.rotate]; rw [hd_eq]; dsimp [d1]; omega))
        rw [h1]; exact hj0_Au
      · intro a b ha hb
        let a' : Fin 8 := ⟨(i0.val + a.val) % 8, Nat.mod_lt _ (by omega)⟩
        let b' : Fin 8 := ⟨(i0.val + b.val) % 8, Nat.mod_lt _ (by omega)⟩
        have hmem : (a', b') ∈ Pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb⟩
        have hge : d ≤ cdist a' b' := hmin (a', b') hmem
        have heq : cdist a' b' = cdist a b := by dsimp [cdist, a', b']; omega
        omega
    · refine ⟨(Cyc.rotate (nextIdx i0)).reverse, ?_, ?_, ?_⟩
      · have h0 : (Cyc.rotate (nextIdx i0)).reverse.f 0 = Cyc.f i0 :=
          congrArg Cyc.f (Fin.ext (by dsimp [CycleVec.reverse, CycleVec.rotate, revIdx, nextIdx]; omega))
        rw [h0]; exact hi0_Az
      · have hd_eq : d = d2 := min_eq_right (by omega : d2 ≤ d1)
        have h1 : (Cyc.rotate (nextIdx i0)).reverse.f ⟨d, by omega⟩ = Cyc.f j0 :=
          congrArg Cyc.f (Fin.ext (by dsimp [CycleVec.reverse, CycleVec.rotate, revIdx, nextIdx]; rw [hd_eq]; dsimp [d2]; omega))
        rw [h1]; exact hj0_Au
      · intro a b ha hb
        let a' : Fin 8 := ⟨((nextIdx i0).val + (revIdx a).val) % 8, Nat.mod_lt _ (by omega)⟩
        let b' : Fin 8 := ⟨((nextIdx i0).val + (revIdx b).val) % 8, Nat.mod_lt _ (by omega)⟩
        have hmem : (a', b') ∈ Pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb⟩
        have hge : d ≤ cdist a' b' := hmin (a', b') hmem
        have heq : cdist a' b' = cdist a b := by dsimp [cdist, a', b', revIdx, nextIdx]; omega
        omega
  obtain ⟨C', hC'0_Az, hC'd_Au, hC'min⟩ := halign
  have hnoCDS_at : ∀ r : Fin 8, (C'.f r).1 ∈ Au ∨ (C'.f r).1 ∈ Az →
      ∀ D : Finset V, D ⊆ Y → D.card ≤ 3 → IsConnectedSet G D →
      (∀ w ∈ Y, w ∈ D ∨ ∃ d ∈ D, G.Adj d w) → (C'.f r).1 ∈ D → False :=
    fun r hr D hDs hDc hDcn hDdm hrD => hnoCDS3 D hDs hDc hDcn hDdm (C'.f r).1 hrD hr
  have hdeg4_of : ∀ k : Fin 8, cdist k ⟨d, by omega⟩ < d → cdist 0 k < d → 4 ≤ H.degree (C'.f k) := by
    intro k hkd h0k
    rw [induce_deg_eq_inter_nc9]
    refine hdeg4 (C'.f k).1 (C'.f k).2 ?_ ?_
    · intro hkAu; have := hC'min 0 k hC'0_Az hkAu; omega
    · intro hkAz; have := hC'min k ⟨d, by omega⟩ hkAz hC'd_Au; omega
  rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) with hd1 | hd2 | hd3 | hd4
  · -- `d = 1`: trivial cycle-path `0 → 7 → 6 → 5 → 4 → 3 → 2 → 1`!
    have hC'1_Au : (C'.f 1).1 ∈ Au := by convert hC'd_Au using 2; ext; simp [hd1]
    let P1 : PathVec H 7 := {
      f := fun i => C'.f ⟨(8 - i.val) % 8, Nat.mod_lt _ (by omega)⟩
      inj := C'.inj.comp fun i j hij => by
        have hv := congrArg Fin.val hij; dsimp at hv; ext; omega
      adj := fun i => by
        have h := C'.adj ⟨(8 - i.succ.val) % 8, Nat.mod_lt _ (by omega)⟩
        convert h.symm using 2
        ext; dsimp; omega }
    refine liftP P1 ?_ ?_
    · have h0 : P1.f 0 = C'.f 0 := congrArg C'.f (Fin.ext (by simp))
      rw [h0]; exact hC'0_Az
    · have hl : P1.f (Fin.last 7) = C'.f 1 := congrArg C'.f (Fin.ext (by simp))
      rw [hl]; exact hC'1_Au
  · -- `d = 2`: `nc9_ham02` (`deg(1) ≥ 4`)!
    have hC'2_Au : (C'.f 2).1 ∈ Au := by convert hC'd_Au using 2; ext; simp [hd2]
    have hdeg1 : 4 ≤ H.degree (C'.f 1) := hdeg4_of 1 (by dsimp [cdist]; omega) (by dsimp [cdist]; omega)
    obtain ⟨P, hP0, hPl⟩ := nc9_ham02 G Y hY8 C' hdeg1 (hnoCDS_at 0 (Or.inr hC'0_Az))
    exact liftP P (hP0 ▸ hC'0_Az) (hPl ▸ hC'2_Au)
  · -- `d = 3`: `nc9_ham03` (`deg(1), deg(2) ≥ 4`)!
    have hC'3_Au : (C'.f 3).1 ∈ Au := by convert hC'd_Au using 2; ext; simp [hd3]
    have hdeg1 : 4 ≤ H.degree (C'.f 1) := hdeg4_of 1 (by dsimp [cdist]; omega) (by dsimp [cdist]; omega)
    have hdeg2 : 4 ≤ H.degree (C'.f 2) := hdeg4_of 2 (by dsimp [cdist]; omega) (by dsimp [cdist]; omega)
    obtain ⟨P, hP0, hPl⟩ := nc9_ham03 G Y hY8 C' hdeg1 hdeg2
      (hnoCDS_at 0 (Or.inr hC'0_Az)) (hnoCDS_at 3 (Or.inl hC'3_Au))
    exact liftP P (hP0 ▸ hC'0_Az) (hPl ▸ hC'3_Au)
  · -- `d = 4`: `nc9_ham04` (`deg(1), deg(2), deg(3), deg(7) ≥ 4`)!
    have hC'4_Au : (C'.f 4).1 ∈ Au := by convert hC'd_Au using 2; ext; simp [hd4]
    have hdeg1 : 4 ≤ H.degree (C'.f 1) := hdeg4_of 1 (by dsimp [cdist]; omega) (by dsimp [cdist]; omega)
    have hdeg2 : 4 ≤ H.degree (C'.f 2) := hdeg4_of 2 (by dsimp [cdist]; omega) (by dsimp [cdist]; omega)
    have hdeg3 : 4 ≤ H.degree (C'.f 3) := hdeg4_of 3 (by dsimp [cdist]; omega) (by dsimp [cdist]; omega)
    have hdeg7 : 4 ≤ H.degree (C'.f 7) := hdeg4_of 7 (by dsimp [cdist]; omega) (by dsimp [cdist]; omega)
    obtain ⟨P, hP0, hPl⟩ := nc9_ham04 G Y hY8 C' hdeg1 hdeg2 hdeg3 hdeg7 (hnoCDS_at 0 (Or.inr hC'0_Az))
    exact liftP P (hP0 ▸ hC'0_Az) (hPl ▸ hC'4_Au)

/-! ## Part 4 — Unconditional closure of `{5,8}` and `{6,8}` & 4-cell residual reduction -/

/-- **Unconditional closure of `{5,8}` and `{6,8}`** (both orientations) under `Ls G < 8`. -/
theorem nc9_traceable_58_68 (G : SimpleGraph V) [DecidableRel G.Adj]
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
    (hXlo : 5 ≤ (delZ_s4_cutFiber z S f (0 : Fin 2)).card)
    (hXhi : (delZ_s4_cutFiber z S f (0 : Fin 2)).card ≤ 6)
    (hY8 : (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 8) :
    IsTraceable G := by
  classical
  let X := delZ_s4_cutFiber z S f (0 : Fin 2)
  let Y := delZ_s4_cutFiber z S f (1 : Fin 2)
  change 5 ≤ X.card at hXlo
  change X.card ≤ 6 at hXhi
  change Y.card = 8 at hY8
  obtain ⟨u, huz_ne, hSu, hzX, hzY, huX, huY, hdisj, hpart, hcard, hnoXY, hX3, hY3, hXmin, hYmin⟩ :=
    delZ_s4_k1_setup G z hrest S hzS hS1 f hf hno
  change X.card + Y.card + 2 = Fintype.card V at hcard
  have hnotuz' : ¬ G.Adj u z := hnotuz u hSu
  have hnoCNX : ∀ v ∈ X, ¬ (G.Adj v u ∧ G.Adj v z) :=
    delZ_s4_k1_noCN_fibre0 G z u S hSu f hnocn hXlo (by change 4 ≤ Y.card; omega)
  have hnoCNY : ∀ v ∈ Y, ¬ (G.Adj v u ∧ G.Adj v z) :=
    delZ_s4_k1_noCN_fibre1 G z u S hSu f hnocn (by change 5 ≤ Y.card; omega) (by change 4 ≤ X.card; omega)
  obtain ⟨_, _, hspX, hspY, _, _, _, _, _, _, _, _⟩ :=
    delZ_s4_k1_struct G z u huz_ne X Y hzX hzY huX huY hdisj hpart hnoXY hrest hdz hXmin hYmin
  have hXnez : ∀ v ∈ X, v ≠ z := fun v hv h => by have : z ∈ X := h ▸ hv; exact hzX this
  have hYnez : ∀ v ∈ Y, v ≠ z := fun v hv h => by have : z ∈ Y := h ▸ hv; exact hzY this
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
  -- `Y` is connected (`nc8_connected_of_hLs_58_59_68`)!
  have hYconn : (G.induce (Y : Set V)).Connected :=
    nc8_connected_of_hLs_58_59_68 G hConn u z huz_ne hnotuz' X Y hzX huX hzY huY hpart hnoXY
      hcard (by rcases (by omega : X.card = 5 ∨ X.card = 6) with h5 | h6; exacts [Or.inl ⟨h5, hY8⟩, Or.inr (Or.inr ⟨h6, hY8⟩)])
      hXint hYint hLs
  -- `Y` has NO `≤ 3`-vertex CDS containing any anchor (`u`- or `z`-neighbor)!
  have hnoCDS_anc : ∀ D : Finset V, D ⊆ Y → D.card ≤ 3 → IsConnectedSet G D →
      (∀ w ∈ Y, w ∈ D ∨ ∃ d ∈ D, G.Adj d w) →
      ∀ a ∈ D, G.Adj a u ∨ G.Adj a z → False :=
    fun D hDs hDc hDcn hDdm a haD hanc =>
      nc9_noCDS3_of_hLs G hConn u z huz_ne hnotuz' X Y hzX huX hzY huY hdisj hpart hnoXY
        hcard hXlo hXhi hY8 hXint hLs D hDs hDc hDcn hDdm a haD hanc
  -- Every degree-3 vertex of `Y` is adjacent to `u` or `z`!
  have hdeg3_anc : ∀ a ∈ Y, (G.neighborFinset a ∩ Y).card = 3 → G.Adj a u ∨ G.Adj a z := by
    intro a haY ha3
    have hsp := hspY a haY; have hd4 := hrest a (hYnez a haY)
    have hpos : 0 < (G.neighborFinset a ∩ ({u, z} : Finset V)).card := by omega
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
    have hat : G.Adj a t := (G.mem_neighborFinset a t).mp (Finset.mem_inter.mp ht).1
    rcases Finset.mem_insert.mp (Finset.mem_inter.mp ht).2 with rfl | htz
    · exact Or.inl hat
    · exact Or.inr ((Finset.mem_singleton.mp htz) ▸ hat)
  -- `Y` carries a Hamiltonian `8`-cycle (`nc9_hamCycle_of_noCDS3`)!
  have hCycY : Nonempty (CycleVec (G.induce (Y : Set V)) 8) :=
    nc9_hamCycle_of_noCDS3 G Y hY8 hYconn hYint fun D hDs hDc hDcn hDdm a haD ha3 =>
      hnoCDS_anc D hDs hDc hDcn hDdm a haD (hdeg3_anc a (hDs haD) ha3)
  -- `X` carries a Hamiltonian cycle (Ore on 5 or 6 vertices: `3 + 3 ≥ 6 ≥ |X|`)!
  have hCycX : Nonempty (CycleVec (G.induce (X : Set V)) X.card) :=
    nc2_hamCycle_of_ore_finset G X (by omega) fun a ha b hb _ _ => by
      have := hXint a ha; have := hXint b hb; omega
  -- Helper: either `X` or `Y` has both `u`- and `z`-neighbors (`nc3_rich_or`).
  have hanc_of : ∀ (A B : Finset V), z ∉ A → u ∉ A → Disjoint A B →
      (∀ w, w ≠ z → w ≠ u → w ∈ A ∨ w ∈ B) → (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) →
      A.Nonempty → (G.neighborFinset u ∩ A).Nonempty ∨ (G.neighborFinset z ∩ A).Nonempty := by
    intro A B hzA huA hAB hpt hnoAB hAne
    obtain ⟨a0, ha0⟩ := hAne
    obtain ⟨x, hxA, t, ht_notA, hxt⟩ := exists_edge_leaving_nc9 G hConn A ha0 hzA
    by_cases htu : t = u
    · exact Or.inl ⟨x, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u x).mpr (htu ▸ hxt.symm), hxA⟩⟩
    · by_cases htz : t = z
      · exact Or.inr ⟨x, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z x).mpr (htz ▸ hxt.symm), hxA⟩⟩
      · rcases hpt t htz htu with hA | hB
        · exact absurd hA ht_notA
        · exact absurd hxt (hnoAB x hxA t hB)
  have hXanc : (G.neighborFinset u ∩ X).Nonempty ∨ (G.neighborFinset z ∩ X).Nonempty :=
    hanc_of X Y hzX huX hdisj hpart hnoXY (Finset.card_pos.mp (by omega))
  have hYanc : (G.neighborFinset u ∩ Y).Nonempty ∨ (G.neighborFinset z ∩ Y).Nonempty :=
    hanc_of Y X hzY huY hdisj.symm (fun w h1 h2 => (hpart w h1 h2).symm)
      (fun a ha b hb h => hnoXY b hb a ha h.symm) (Finset.card_pos.mp (by omega))
  have hXsum : ∀ v ∈ X, 4 ≤ (G.neighborFinset v ∩ X).card +
      (if v ∈ G.neighborFinset u ∩ X then 1 else 0) + (if v ∈ G.neighborFinset z ∩ X then 1 else 0) := by
    intro v hv
    have hsp := hspX v hv; have hd4 := hrest v (hXnez v hv)
    by_cases hvu : G.Adj v u <;> by_cases hvz : G.Adj v z
    · exact absurd ⟨hvu, hvz⟩ (hnoCNX v hv)
    · have hsub1 : G.neighborFinset v ∩ ({u, z} : Finset V) ⊆ {u} := fun w hw => by
        rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw).2 with hwu | hwz
        · exact Finset.mem_singleton.mpr hwu
        · exact absurd ((Finset.mem_singleton.mp hwz) ▸ (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1) hvz
      have hle : (G.neighborFinset v ∩ ({u, z} : Finset V)).card ≤ 1 :=
        (Finset.card_le_card hsub1).trans (by simp)
      have hmu : v ∈ G.neighborFinset u ∩ X := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr hvu.symm, hv⟩
      rw [if_pos hmu]; omega
    · have hsub1 : G.neighborFinset v ∩ ({u, z} : Finset V) ⊆ {z} := fun w hw => by
        rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw).2 with hwu | hwz
        · exact absurd (hwu ▸ (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1) hvu
        · exact hwz
      have hle : (G.neighborFinset v ∩ ({u, z} : Finset V)).card ≤ 1 :=
        (Finset.card_le_card hsub1).trans (by simp)
      have hmz : v ∈ G.neighborFinset z ∩ X := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr hvz.symm, hv⟩
      rw [if_pos hmz]; omega
    · have heq0 : (G.neighborFinset v ∩ ({u, z} : Finset V)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro w hw
        rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw).2 with hwu | hwz
        · exact hvu (hwu ▸ (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1)
        · exact hvz ((Finset.mem_singleton.mp hwz) ▸ (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1)
      omega
  obtain ⟨_hancX, _hancY, hrich⟩ :=
    nc3_rich_or G hConn z u huz_ne hnotuz' X Y hzX hzY huX huY hpart hnoXY
      (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
  have hrich' : ((G.neighborFinset u ∩ X).Nonempty ∧ (G.neighborFinset z ∩ X).Nonempty) ∨
      ((G.neighborFinset u ∩ Y).Nonempty ∧ (G.neighborFinset z ∩ Y).Nonempty) := by
    rcases hrich with ⟨⟨xu, hxuX, huxu⟩, ⟨xz, hxzX, hzxz⟩⟩ | ⟨⟨yu, hyuY, huyu⟩, ⟨yz, hyzY, hzyz⟩⟩
    · exact Or.inl ⟨⟨xu, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u xu).mpr huxu, hxuX⟩⟩,
        ⟨xz, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z xz).mpr hzxz, hxzX⟩⟩⟩
    · exact Or.inr ⟨⟨yu, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u yu).mpr huyu, hyuY⟩⟩,
        ⟨yz, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z yz).mpr hzyz, hyzY⟩⟩⟩
  rcases hrich' with hXrich | hYrich
  · -- Branch 1: `X` (`|X| ∈ {5, 6}`) is rich! `nc7_splice_rich567` works verbatim? Wait: `Y.card = 8`!
    -- Build `PX` on `X` (`|X| = 5` Ore / `|X| = 6` `nc3_P6`), and `PY` on `Y` from `hCycY`!
    have hPXd : ∃ (xz xu : V), xz ∈ X ∧ G.Adj z xz ∧ G.Adj xu u ∧
        ∃ PX : PathVec G (X.card - 1), PX.f 0 = xz ∧ PX.f (Fin.last (X.card - 1)) = xu ∧
          ∀ i, PX.f i ∈ X := by
      rcases (by omega : X.card = 5 ∨ X.card = 6) with h5 | h6
      · obtain ⟨xu, hxu⟩ := hXrich.1; obtain ⟨xz, hxz⟩ := hXrich.2
        have hxuX : xu ∈ X := (Finset.mem_inter.mp hxu).2
        have hxzX : xz ∈ X := (Finset.mem_inter.mp hxz).2
        have huxu : G.Adj u xu := (G.mem_neighborFinset u xu).mp (Finset.mem_inter.mp hxu).1
        have hzxz : G.Adj z xz := (G.mem_neighborFinset z xz).mp (Finset.mem_inter.mp hxz).1
        have hne : xz ≠ xu := fun h => hnoCNX xz hxzX ⟨(h ▸ huxu).symm, hzxz.symm⟩
        obtain ⟨P, hP0, hPl, hPm⟩ := hamPath_in_finset_of_ore G X (by omega)
          (fun a ha b hb _ _ => by have := hXint a ha; have := hXint b hb; omega) hxzX hxuX hne
        exact ⟨xz, xu, hxzX, hzxz, huxu.symm, P, hP0, hPl, hPm⟩
      · have hdisj_uz : Disjoint (G.neighborFinset u ∩ X) (G.neighborFinset z ∩ X) := by
          rw [Finset.disjoint_left]; intro v hvu hvz
          exact hnoCNX v (Finset.mem_inter.mp hvu).2
            ⟨((G.mem_neighborFinset u v).mp (Finset.mem_inter.mp hvu).1).symm,
             ((G.mem_neighborFinset z v).mp (Finset.mem_inter.mp hvz).1).symm⟩
        obtain ⟨xu, hxu, xz, hxz, P, hP0, hPl, hPm⟩ :=
          nc3_P6 G X h6 hXint (G.neighborFinset u ∩ X) (G.neighborFinset z ∩ X)
            Finset.inter_subset_right Finset.inter_subset_right hdisj_uz hXrich.1 hXrich.2 hXsum
        have hk : 5 = X.card - 1 := by omega
        let Prev := P.reverse
        refine ⟨xz, xu, (Finset.mem_inter.mp hxz).2,
          (G.mem_neighborFinset z xz).mp (Finset.mem_inter.mp hxz).1,
          ((G.mem_neighborFinset u xu).mp (Finset.mem_inter.mp hxu).1).symm,
          nc3_pathCast hk Prev, ?_, ?_, ?_⟩
        · rw [nc3_pathCast_zero hk Prev, PathVec.reverse_zero, hPl]
        · rw [nc3_pathCast_last hk Prev, PathVec.reverse_last, hP0]
        · intro i; exact nc3_pathCast_mem hk Prev (fun j => hPm (Fin.rev j)) i
    obtain ⟨xz, xu, hxzX, hzxz, hxuu, PX, hPX0, hPXl, hPXm⟩ := hPXd
    obtain ⟨CycY⟩ := hCycY
    rcases hYanc with ⟨yu, hyu⟩ | ⟨yz, hyz⟩
    · have hyuY : yu ∈ Y := (Finset.mem_inter.mp hyu).2
      have huyu : G.Adj u yu := (G.mem_neighborFinset u yu).mp (Finset.mem_inter.mp hyu).1
      obtain ⟨PY, hPY0, hPYm⟩ := nc2_hamPath_start G Y (hY8 ▸ CycY) (by omega) yu hyuY
      exact delZ_s4_k1_rich_splice_path G u z huz_ne X Y hzX huX hzY huY hdisj
        (by omega) (by omega) hcard xz xu hxzX hzxz hxuu PX hPX0 hPXl hPXm
        PY hPYm (Or.inl (hPY0.symm ▸ huyu))
    · have hyzY : yz ∈ Y := (Finset.mem_inter.mp hyz).2
      have hzyz : G.Adj z yz := (G.mem_neighborFinset z yz).mp (Finset.mem_inter.mp hyz).1
      obtain ⟨PY, hPYl, hPYm⟩ := nc2_hamPath_end G Y (hY8 ▸ CycY) (by omega) yz hyzY
      exact delZ_s4_k1_rich_splice_path G u z huz_ne X Y hzX huX hzY huY hdisj
        (by omega) (by omega) hcard xz xu hxzX hzxz hxuu PX hPX0 hPXl hPXm
        PY hPYm (Or.inr (hPYl.symm ▸ hzyz))
  · -- Branch 2: `Y` (`|Y| = 8`) is rich! `nc9_P8_ham` gives `yz → yu` spanning path on `Y`!
    obtain ⟨CycY⟩ := hCycY
    have hdisjY : Disjoint (G.neighborFinset u ∩ Y) (G.neighborFinset z ∩ Y) := by
      rw [Finset.disjoint_left]; intro v hvu hvz
      exact hnoCNY v (Finset.mem_inter.mp hvu).2
        ⟨((G.mem_neighborFinset u v).mp (Finset.mem_inter.mp hvu).1).symm,
         ((G.mem_neighborFinset z v).mp (Finset.mem_inter.mp hvz).1).symm⟩
    have hYdeg4 : ∀ v ∈ Y, v ∉ G.neighborFinset u ∩ Y → v ∉ G.neighborFinset z ∩ Y →
        4 ≤ (G.neighborFinset v ∩ Y).card := by
      intro v hv hvu hvz
      have hge3 := hYint v hv
      by_contra hlt
      have hv3 : (G.neighborFinset v ∩ Y).card = 3 := by omega
      rcases hdeg3_anc v hv hv3 with hau | haz
      · exact hvu (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr hau.symm, hv⟩)
      · exact hvz (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr haz.symm, hv⟩)
    obtain ⟨yz, yu, hyz, hyu, PY0, hPY0_0, hPY0_l, hPY0_m⟩ :=
      nc9_P8_ham G Y hY8 CycY (G.neighborFinset u ∩ Y) (G.neighborFinset z ∩ Y)
        Finset.inter_subset_right Finset.inter_subset_right hdisjY hYrich.1 hYrich.2 hYdeg4
        fun D hDs hDc hDcn hDdm a haD hanc => by
          refine hnoCDS_anc D hDs hDc hDcn hDdm a haD ?_
          rcases hanc with hau | haz
          · exact Or.inl ((G.mem_neighborFinset u a).mp (Finset.mem_inter.mp hau).1).symm
          · exact Or.inr ((G.mem_neighborFinset z a).mp (Finset.mem_inter.mp haz).1).symm
    have hkY : 7 = Y.card - 1 := by omega
    let PY := nc3_pathCast hkY PY0
    have hPY0 : PY.f 0 = yz := by rw [nc3_pathCast_zero hkY PY0, hPY0_0]
    have hPYl : PY.f (Fin.last (Y.card - 1)) = yu := by rw [nc3_pathCast_last hkY PY0, hPY0_l]
    have hPYm : ∀ i, PY.f i ∈ Y := nc3_pathCast_mem hkY PY0 hPY0_m
    obtain ⟨CycX⟩ := hCycX
    have hcard_sw : Y.card + X.card + 2 = Fintype.card V := by omega
    rcases hXanc with ⟨xu, hxu⟩ | ⟨xz, hxz⟩
    · have hxuX : xu ∈ X := (Finset.mem_inter.mp hxu).2
      have huxu : G.Adj u xu := (G.mem_neighborFinset u xu).mp (Finset.mem_inter.mp hxu).1
      obtain ⟨PX, hPX0, hPXm⟩ := nc2_hamPath_start G X CycX (by omega) xu hxuX
      exact delZ_s4_k1_rich_splice_path G u z huz_ne Y X hzY huY hzX huX hdisj.symm
        (by omega) (by omega) hcard_sw yz yu (Finset.mem_inter.mp hyz).2
        ((G.mem_neighborFinset z yz).mp (Finset.mem_inter.mp hyz).1)
        ((G.mem_neighborFinset u yu).mp (Finset.mem_inter.mp hyu).1).symm
        PY hPY0 hPYl hPYm PX hPXm (Or.inl (hPX0.symm ▸ huxu))
    · have hxzX : xz ∈ X := (Finset.mem_inter.mp hxz).2
      have hzxz : G.Adj z xz := (G.mem_neighborFinset z xz).mp (Finset.mem_inter.mp hxz).1
      obtain ⟨PX, hPXl, hPXm⟩ := nc2_hamPath_end G X CycX (by omega) xz hxzX
      exact delZ_s4_k1_rich_splice_path G u z huz_ne Y X hzY huY hzX huX hdisj.symm
        (by omega) (by omega) hcard_sw yz yu (Finset.mem_inter.mp hyz).2
        ((G.mem_neighborFinset z yz).mp (Finset.mem_inter.mp hyz).1)
        ((G.mem_neighborFinset u yu).mp (Finset.mem_inter.mp hyu).1).symm
        PY hPY0 hPYl hPYm PX hPXm (Or.inr (hPXl.symm ▸ hzxz))

/-- **Residual reduction with only 4 remaining unordered cells**: `{5,8}` and `{6,8}` unconditionally
discharged on top of `R39_S4_K1_NoCN8`; remaining cells are `{4,8}`, `{4,9}`, `{4,10}`, `{5,9}`. -/
theorem delZ_s4_k1_noCN9_reduced (G : SimpleGraph V) [DecidableRel G.Adj]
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
        (a = 4 ∧ b = 8) ∨ (a = 4 ∧ b = 9) ∨ (a = 4 ∧ b = 10) ∨ (a = 5 ∧ b = 9) →
        (delZ_s4_cutFiber z S f' (0 : Fin 2)).card = a →
        (delZ_s4_cutFiber z S f' (1 : Fin 2)).card = b → IsTraceable G) :
    IsTraceable G := by
  refine delZ_s4_k1_noCN8_reduced G hConn z hrest hdz hn S hzS hS1 hnotuz f hf hno hnocn
    h36 h63 h45 h54 h46 h64 h37 h73 h38 h83 h39 h93 h310 h103 h311 h113 hLs ?_
  intro f' hf' hno' hnocn' a b hab e0 e1
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hcell f' hf' hno' hnocn' 4 8 (Or.inl ⟨rfl, rfl⟩) e0 e1
  · exact hcell f' hf' hno' hnocn' 4 9 (Or.inr (Or.inl ⟨rfl, rfl⟩)) e0 e1
  · exact hcell f' hf' hno' hnocn' 4 10 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) e0 e1
  · exact nc9_traceable_58_68 G hConn z hrest hdz hn S hzS hS1 hnotuz f' hf' hno' hnocn' hLs
      (by omega) (by omega) e1
  · exact hcell f' hf' hno' hnocn' 5 9 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) e0 e1
  · exact nc9_traceable_58_68 G hConn z hrest hdz hn S hzS hS1 hnotuz f' hf' hno' hnocn' hLs
      (by omega) (by omega) e1

#print axioms WOWII190.nc9_noCDS3_of_hLs
#print axioms WOWII190.nc9_hamCycle_of_noCDS3
#print axioms WOWII190.nc9_P8_ham
#print axioms WOWII190.nc9_traceable_58_68
#print axioms WOWII190.delZ_s4_k1_noCN9_reduced

end WOWII190
