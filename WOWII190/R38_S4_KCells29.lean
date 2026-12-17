/-
R38_S4_KCells29 -- closing **L1** for `n = 12`, `|S| = 4` (s4 k>=3 hTdisc finishing, session 13).

Goal of this file: remove the last inputs `hL1w` / `hL1z` of `R38_S4_KCells28.lean`.
`L2` is already proved there (`s4w28_L2`).  Here we prove

  * `s4w29_L1`     : under the socket hypotheses + `S4W19NoStar3 G`,
                        `deg w = 4` for all `w in W`  and  `|N_W(z)| = 3`;
  * `s4w29_L1_socket` : the socket-level packaging of the same;
  * `s4w29_noStar3_false_n12_k4`  : `n = 12, |S| = 4` is contradictory under `S4W19NoStar3`;
  * `s4w29_hstar3_n12_k4`        : the 3-star witness for `n = 12, |S| = 4`.

The mathematical content is the R1/R3 exclusion of Milestone 27:

* With L2, `28 <= E + d_z + sum_S d <= 4 + 3 + 20 = 27` kills `E <= 4`, so `E = 6`
  and `tri_structure` holds (`tri` = 3-fibre triangle, `K = W \ tri` four singletons).
* Then `22 <= sum_T d <= 23` and `sum_W deg = 6 + sum_T d in {28,29}`.
  The two bad cases are `(d_z, sum_S d) = (2,20)` (R1) and `(3,20)` (R3); in both
  `d_s = 5` for all `s in S` and `sum_W deg <= 29`.
* **Core squeeze** (`s4w29_core`): if all `d_s = 5`, `deg >= 4` on `W` with
  `sum_W deg <= 29`, and the tri/K structure holds, then `S4W19NoStar3` fails.
  Proof: for every `s in S`, let `a_s = |N(s) cap tri|`.
  - `a_s = 1` is impossible: pick `w in N_W(s) cap K`; the exact 3-star formula at the
    `S`-centre `s` with leaves `v in tri` and `w in K` has `e_v = 2`, `e_w = 0`,
    `|N_W(s)| = 5` and `|N_T(w)| >= 4`, giving `11 <= 10`.
  - hence `a_s >= 2` for all four `s in S`, so `sum_S a_s >= 8`;
  - on the other hand `sum_S a_s = sum_{v in tri} |N(v) cap S| <= sum_{v in tri} tau_v`
    `= sum_{v in tri} (deg v - 2) <= 13 - 6 = 7` (all `deg v in {4,5}`, at most one `5`).
-/

import WOWII190.R38_S4_KCells28

set_option maxHeartbeats 1000000

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 0. Small helpers -/

/-- Double counting between two `Finset`s. -/
private lemma s4w29_dc2 (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  classical
  have hcard : ∀ (a : Finset V) (x : V),
      (G.neighborFinset x ∩ a).card = ∑ y ∈ a, (if G.Adj x y then 1 else 0) := by
    intro a x
    rw [← Finset.card_filter]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_inter, G.mem_neighborFinset]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  calc ∑ a ∈ A, (G.neighborFinset a ∩ B).card
      = ∑ a ∈ A, ∑ b ∈ B, (if G.Adj a b then 1 else 0) :=
        Finset.sum_congr rfl fun a _ => hcard B a
    _ = ∑ b ∈ B, ∑ a ∈ A, (if G.Adj a b then 1 else 0) := Finset.sum_comm
    _ = ∑ b ∈ B, ∑ a ∈ A, (if G.Adj b a then 1 else 0) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by simp only [G.adj_comm]
    _ = ∑ b ∈ B, (G.neighborFinset b ∩ A).card :=
        Finset.sum_congr rfl fun b _ => (hcard A b).symm

/-- On a 7-set of vertices of degree `>= 4`, one vertex of degree `>= k` forces
`sum deg >= k + 24`. -/
private lemma s4w29_sum_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (hW7 : W.card = 7) (h4 : ∀ w ∈ W, 4 ≤ G.degree w)
    {a : V} (ha : a ∈ W) (k : ℕ) (hda : k ≤ G.degree a) :
    k + 24 ≤ ∑ w ∈ W, G.degree w := by
  have hsp := Finset.add_sum_erase W (fun w => G.degree w) ha
  have hcard : (W.erase a).card = 6 := by rw [Finset.card_erase_of_mem ha, hW7]
  have hrest : (4 : ℕ) * (W.erase a).card ≤ ∑ w ∈ W.erase a, G.degree w := by
    calc (4 : ℕ) * (W.erase a).card = ∑ _w ∈ W.erase a, (4 : ℕ) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ w ∈ W.erase a, G.degree w :=
          Finset.sum_le_sum fun w hw => h4 w (Finset.mem_of_mem_erase hw)
  omega

/-- On a 7-set of vertices of degree `>= 4`, total degree `<= 28` forces all `= 4`. -/
private lemma s4w29_all_four (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (hW7 : W.card = 7) (h4 : ∀ w ∈ W, 4 ≤ G.degree w)
    (hle : ∑ w ∈ W, G.degree w ≤ 28) :
    ∀ w ∈ W, G.degree w = 4 := by
  intro w hw
  by_contra hne
  have h5 : 5 ≤ G.degree w := by have := h4 w hw; omega
  have h := s4w29_sum_ge G W hW7 h4 hw 5 h5
  omega

/-- On a 7-set of vertices of degree `>= 4`, total degree `<= 29` forces all `<= 5`. -/
private lemma s4w29_deg_le5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (hW7 : W.card = 7) (h4 : ∀ w ∈ W, 4 ≤ G.degree w)
    (htot : ∑ w ∈ W, G.degree w ≤ 29) {a : V} (ha : a ∈ W) :
    G.degree a ≤ 5 := by
  by_contra hne
  have h6 : 6 ≤ G.degree a := by omega
  have h := s4w29_sum_ge G W hW7 h4 ha 6 h6
  omega

/-- On a 7-set of vertices of degree `>= 4`, total degree `<= 29` forbids two vertices of
degree `>= 5`. -/
private lemma s4w29_two_five (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (hW7 : W.card = 7) (h4 : ∀ w ∈ W, 4 ≤ G.degree w)
    (htot : ∑ w ∈ W, G.degree w ≤ 29)
    {a b : V} (ha : a ∈ W) (hb : b ∈ W) (hab : a ≠ b)
    (hda : 5 ≤ G.degree a) (hdb : 5 ≤ G.degree b) : False := by
  have h1 := Finset.add_sum_erase W (fun w => G.degree w) ha
  have hb' : b ∈ W.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have h2 := Finset.add_sum_erase (W.erase a) (fun w => G.degree w) hb'
  have hcard : ((W.erase a).erase b).card = 5 := by
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha, hW7]
  have hrest : (4 : ℕ) * ((W.erase a).erase b).card
      ≤ ∑ w ∈ (W.erase a).erase b, G.degree w := by
    calc (4 : ℕ) * ((W.erase a).erase b).card
        = ∑ _w ∈ (W.erase a).erase b, (4 : ℕ) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ w ∈ (W.erase a).erase b, G.degree w :=
          Finset.sum_le_sum fun w hw =>
            h4 w (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))
  omega

/-! ### 1. The core squeeze: `d_s = 5` for all `s in S`, `deg >= 4` on `W`,
`sum_W deg <= 29`, tri/K structure  =>  `False` -/

private lemma s4w29_core (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12) (hno3 : S4W19NoStar3 G)
    (i0 : Fin (S.card + 1))
    (htri3 : (delZ_s4_cutFiber z S f i0).card = 3)
    (hsing : ∀ j : Fin (S.card + 1), j ≠ i0 → (delZ_s4_cutFiber z S f j).card = 1)
    (htrisig : ∀ v ∈ delZ_s4_cutFiber z S f i0,
        (G.neighborFinset v ∩ delZ_s4_cutFiber z S f i0).card = 2)
    (hds5 : ∀ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card = 5)
    (htot : ∑ w ∈ Finset.univ \ (S ∪ {z}), G.degree w ≤ 29) : False := by
  classical
  set W : Finset V := Finset.univ \ (S ∪ {z}) with hW
  set tri : Finset V := delZ_s4_cutFiber z S f i0 with htri
  have hW7 : W.card = 7 := by rw [hW]; exact s4w28_Wcard z S hzS hS4 hr
  have hWmem : ∀ w : V, w ∈ W ↔ w ≠ z ∧ w ∉ S := fun w => by
    rw [hW]; exact s4w28_Wmem z S w
  have htriSub : tri ⊆ W := by
    intro v hv
    obtain ⟨hpair, -⟩ := s4w28_fibmem (f := f) (z := z) (S := S) hv
    exact (hWmem v).mpr hpair
  have h4W : ∀ w ∈ W, 4 ≤ G.degree w := fun w hw => hrest w ((hWmem w).mp hw).1
  -- fibre of a tri vertex is tri; fibre of a K vertex is a singleton
  have hfibTri : ∀ v ∈ tri, s4w28_fibOf z S f v = tri := by
    intro v hv
    obtain ⟨hpair, hfi⟩ := s4w28_fibmem (f := f) (z := z) (S := S) hv
    rw [s4w28_fibOf_eq (f := f) hpair, hfi]
  have hfibK : ∀ w ∈ W, w ∉ tri → (s4w28_fibOf z S f w).card = 1 := by
    intro w hw hwn
    obtain ⟨hwz, hwS⟩ := (hWmem w).mp hw
    rw [s4w28_fibOf_eq (f := f) ⟨hwz, hwS⟩]
    apply hsing
    intro hfi
    exact hwn (by rw [htri]; exact s4w28_mem_delZ ⟨hwz, hwS⟩ hfi)
  have hsig_tri : ∀ v ∈ tri, s4w28_sig G z S f v = 2 := by
    intro v hv
    rw [s4w28_sig, hfibTri v hv]
    exact htrisig v hv
  have hsig_K : ∀ w ∈ W, w ∉ tri → s4w28_sig G z S f w = 0 := by
    intro w hw hwn
    obtain ⟨hwz, hwS⟩ := (hWmem w).mp hw
    have hc := hfibK w hw hwn
    have hmem : w ∈ s4w28_fibOf z S f w := s4w28_self_mem_fibOf ⟨hwz, hwS⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
    have hwa : w = a := by rw [ha] at hmem; exact Finset.mem_singleton.mp hmem
    have hset : s4w28_fibOf z S f w = {w} := by rw [ha, hwa]
    rw [s4w28_sig, hset]
    have hempty : G.neighborFinset w ∩ ({w} : Finset V) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
      rw [Finset.mem_singleton] at h2
      rw [h2] at h1
      exact G.loopless.irrefl w ((G.mem_neighborFinset w w).mp h1)
    rw [hempty, Finset.card_empty]
  -- `N_W(w) = empty` for `w` in a singleton fibre
  have hNW_K : ∀ w ∈ W, w ∉ tri → G.neighborFinset w ∩ W = ∅ := by
    intro w hw hwn
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hxN, hxW⟩ := Finset.mem_inter.mp hx
    obtain ⟨hwz, hwS⟩ := (hWmem w).mp hw
    obtain ⟨hxz, hxS⟩ := (hWmem x).mp hxW
    have hwF : w ∈ s4w28_fibOf z S f w := s4w28_self_mem_fibOf ⟨hwz, hwS⟩
    have hcw : w ∈ delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩) := by
      rw [s4w28_fibOf_eq (f := f) ⟨hwz, hwS⟩] at hwF
      exact hwF
    have hclosed := delZ_s4_cutFiber_closed G z S f hno (f ⟨w, hwz, hwS⟩) w hcw x
      ((G.mem_neighborFinset w x).mp hxN)
    have hxF : x ∈ s4w28_fibOf z S f w := by
      rw [s4w28_fibOf_eq (f := f) ⟨hwz, hwS⟩]
      rcases hclosed with h | h | h
      · exact h
      · exact absurd h hxS
      · exact absurd h hxz
    have hsigpos : 0 < s4w28_sig G z S f w :=
      Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxN, hxF⟩⟩
    rw [hsig_K w hw hwn] at hsigpos
    omega
  have hKcard : (W \ tri).card = 4 := by
    have h := Finset.card_sdiff_add_card_inter W tri
    have h2 : W ∩ tri = tri := Finset.inter_eq_right.mpr htriSub
    rw [h2, hW7, htri3] at h
    omega
  -- (i) every centre has at least two `tri`-neighbours
  have ha2 : ∀ s ∈ S, 2 ≤ (G.neighborFinset s ∩ tri).card := by
    intro s hs
    by_contra hlt
    have hle1 : (G.neighborFinset s ∩ tri).card ≤ 1 := by omega
    have hAs5 : (G.neighborFinset s ∩ W).card = 5 := hds5 s hs
    have hinter : (G.neighborFinset s ∩ W) ∩ tri = G.neighborFinset s ∩ tri := by
      ext x
      simp only [Finset.mem_inter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, htriSub h.2⟩, h.2⟩⟩
    have hAsdiff : 4 ≤ ((G.neighborFinset s ∩ W) \ tri).card := by
      have h := Finset.card_sdiff_add_card_inter (G.neighborFinset s ∩ W) tri
      rw [hinter, hAs5] at h
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset s ∩ W) \ tri).card)
    obtain ⟨hwA, hwK⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨hwN, hwW⟩ := Finset.mem_inter.mp hwA
    have hsw : G.Adj s w := (G.mem_neighborFinset s w).mp hwN
    obtain ⟨hwz, hwS⟩ := (hWmem w).mp hwW
    -- `a_s = 0` is impossible
    have hapos : (G.neighborFinset s ∩ tri).card ≠ 0 := by
      intro h0
      have hsub : G.neighborFinset s ∩ W ⊆ W \ tri := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
        refine Finset.mem_sdiff.mpr ⟨hx2, ?_⟩
        intro hxt
        have hxmem : x ∈ G.neighborFinset s ∩ tri := Finset.mem_inter.mpr ⟨hx1, hxt⟩
        have hempty := Finset.card_eq_zero.mp h0
        rw [hempty] at hxmem
        exact Finset.notMem_empty x hxmem
      have hc := Finset.card_le_card hsub
      omega
    have ha1 : (G.neighborFinset s ∩ tri).card = 1 := by omega
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp ha1
    have hvA : v ∈ G.neighborFinset s ∩ tri := by
      rw [hv_eq]; exact Finset.mem_singleton_self v
    obtain ⟨hvN, hvtri⟩ := Finset.mem_inter.mp hvA
    have hsv : G.Adj s v := (G.mem_neighborFinset s v).mp hvN
    obtain ⟨hvz, hvS⟩ := (hWmem v).mp (htriSub hvtri)
    have hfv : f ⟨v, hvz, hvS⟩ = i0 := by
      obtain ⟨hpair, hfi⟩ := s4w28_fibmem (f := f) (z := z) (S := S) hvtri
      exact (rfl : f ⟨v, hvz, hvS⟩ = f ⟨v, hpair.1, hpair.2⟩).trans hfi
    have hfw : f ⟨w, hwz, hwS⟩ ≠ i0 := by
      intro hfi
      exact hwK (by rw [htri]; exact s4w28_mem_delZ ⟨hwz, hwS⟩ hfi)
    have hij : f ⟨v, hvz, hvS⟩ ≠ f ⟨w, hwz, hwS⟩ := by
      intro h; exact hfw (h.symm.trans hfv)
    have hform := s4w19_noStar3_S_formula_le G z S hzS f hno hno3 s hs v hvz hvS hsv
      w hwz hwS hsw hij
    -- term 2 = 5
    have h2 : (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card = 5 := by
      rw [← hW]; exact hds5 s hs
    -- term 3 = 2
    have hTv : delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩) = tri := by rw [hfv, htri]
    have hdisj3 : (G.neighborFinset v ∩ tri)
        ∩ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
      obtain ⟨hxv, hxtri⟩ := Finset.mem_inter.mp hx1
      obtain ⟨hxs, -⟩ := Finset.mem_inter.mp hx2
      have hxmem : x ∈ G.neighborFinset s ∩ tri := Finset.mem_inter.mpr ⟨hxs, hxtri⟩
      rw [hv_eq] at hxmem
      have hxv_eq : x = v := Finset.mem_singleton.mp hxmem
      rw [hxv_eq] at hxv
      exact G.loopless.irrefl v ((G.mem_neighborFinset v v).mp hxv)
    have hT3 : ((G.neighborFinset v ∩ delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩))
        \ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})))).card = 2 := by
      rw [hTv]
      have heq : (G.neighborFinset v ∩ tri)
          \ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))) = G.neighborFinset v ∩ tri := by
        ext x
        constructor
        · intro hx; exact (Finset.mem_sdiff.mp hx).1
        · intro hx
          refine Finset.mem_sdiff.mpr ⟨hx, ?_⟩
          intro hx'
          have : x ∈ (G.neighborFinset v ∩ tri)
              ∩ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))) :=
            Finset.mem_inter.mpr ⟨hx, hx'⟩
          rw [hdisj3] at this
          exact Finset.notMem_empty x this
      rw [heq]
      exact htrisig v hvtri
    -- term 4 = 0
    have hT4 : ((G.neighborFinset w ∩ delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩))
        \ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})))).card = 0 := by
      have h0 : G.neighborFinset w ∩ delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩) = ∅ := by
        have hfwF : delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩) = s4w28_fibOf z S f w := by
          rw [s4w28_fibOf_eq (f := f) ⟨hwz, hwS⟩]
        rw [hfwF]
        have h := hsig_K w hwW hwK
        rw [s4w28_sig] at h
        exact Finset.card_eq_zero.mp h
      rw [h0, Finset.empty_sdiff, Finset.card_empty]
    -- term 1 >= 4
    have htw : (G.neighborFinset w ∩ (S ∪ {z})).card = G.degree w := by
      have hNW0 : G.neighborFinset w ∩ (Finset.univ \ (S ∪ {z})) = ∅ := by
        rw [← hW]; exact hNW_K w hwW hwK
      have hunion : G.neighborFinset w ∩ (S ∪ {z})
          ∪ G.neighborFinset w ∩ (Finset.univ \ (S ∪ {z})) = G.neighborFinset w := by
        rw [← Finset.inter_union_distrib_left]
        have hcov : S ∪ {z} ∪ (Finset.univ \ (S ∪ {z})) = (Finset.univ : Finset V) := by
          ext x
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ]
          tauto
        rw [hcov, Finset.inter_univ]
      have hdisj : Disjoint (G.neighborFinset w ∩ (S ∪ {z}))
          (G.neighborFinset w ∩ (Finset.univ \ (S ∪ {z}))) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨_, hxT⟩ := Finset.mem_inter.mp hx1
        obtain ⟨_, hxW2⟩ := Finset.mem_inter.mp hx2
        exact (Finset.mem_sdiff.mp hxW2).2 hxT
      have hc := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, hNW0, Finset.card_empty, add_zero,
        G.card_neighborFinset_eq_degree] at hc
      exact hc
    have hT1 : 4 ≤ ((G.neighborFinset s ∩ (S ∪ {z})) ∪ (G.neighborFinset v ∩ (S ∪ {z}))
        ∪ (G.neighborFinset w ∩ (S ∪ {z}))).card := by
      have hsub : G.neighborFinset w ∩ (S ∪ {z})
          ⊆ (G.neighborFinset s ∩ (S ∪ {z})) ∪ (G.neighborFinset v ∩ (S ∪ {z}))
            ∪ (G.neighborFinset w ∩ (S ∪ {z})) := by
        intro x hx
        exact Finset.mem_union_right _ hx
      calc 4 ≤ G.degree w := hrest w hwz
        _ = (G.neighborFinset w ∩ (S ∪ {z})).card := htw.symm
        _ ≤ _ := Finset.card_le_card hsub
    rw [h2, hT3, hT4] at hform
    omega
  -- (ii) double count: sum_S a_s <= 7
  have hdc : ∑ s ∈ S, (G.neighborFinset s ∩ tri).card
      = ∑ v ∈ tri, (G.neighborFinset v ∩ S).card := s4w29_dc2 G S tri
  have htau_sub : ∀ v ∈ tri, (G.neighborFinset v ∩ S).card ≤ s4w28_tau G z S v := by
    intro v hv
    simp only [s4w28_tau]
    have hsub : G.neighborFinset v ∩ S ⊆ G.neighborFinset v ∩ (S ∪ {z}) := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_inter.mpr ⟨hx1, Finset.mem_union_left _ hx2⟩
    exact Finset.card_le_card hsub
  have htau_sum : ∑ v ∈ tri, s4w28_tau G z S v ≤ 7 := by
    have hsum : ∑ v ∈ tri, (s4w28_tau G z S v + 2) = ∑ v ∈ tri, G.degree v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      obtain ⟨hvz, hvS⟩ := (hWmem v).mp (htriSub hv)
      have hsp := s4w28_split G z S f hno v hvz hvS
      have hs2 := hsig_tri v hv
      omega
    have hsplit : ∑ v ∈ tri, (s4w28_tau G z S v + 2)
        = ∑ v ∈ tri, s4w28_tau G z S v + 2 * tri.card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
    have htrideg : ∑ v ∈ tri, G.degree v ≤ 13 := by
      by_cases hex : ∃ a ∈ tri, 5 ≤ G.degree a
      · obtain ⟨a, ha, hda⟩ := hex
        have haW : a ∈ W := htriSub ha
        have hsp := Finset.add_sum_erase tri (fun v => G.degree v) ha
        have hc2 : (tri.erase a).card = 2 := by
          rw [Finset.card_erase_of_mem ha, htri3]
        have hle4 : ∀ v ∈ tri.erase a, G.degree v ≤ 4 := by
          intro v hv
          have hv' : v ∈ tri := Finset.mem_of_mem_erase hv
          have hvne : v ≠ a := (Finset.mem_erase.mp hv).1
          by_contra hgt
          have hdv5 : 5 ≤ G.degree v := by omega
          exact s4w29_two_five G W hW7 h4W htot haW (htriSub hv') (fun h => hvne h.symm) hda hdv5
        have hrest2 : ∑ v ∈ tri.erase a, G.degree v ≤ 8 := by
          calc ∑ v ∈ tri.erase a, G.degree v
              ≤ ∑ _v ∈ tri.erase a, (4 : ℕ) := Finset.sum_le_sum hle4
            _ = 4 * (tri.erase a).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ = 8 := by rw [hc2]
        have hda5 : G.degree a ≤ 5 := s4w29_deg_le5 G W hW7 h4W htot haW
        omega
      · have hle4 : ∀ v ∈ tri, G.degree v ≤ 4 := by
          intro v hv
          by_contra hgt
          exact hex ⟨v, hv, by omega⟩
        have h := calc ∑ v ∈ tri, G.degree v ≤ ∑ _v ∈ tri, (4 : ℕ) := Finset.sum_le_sum hle4
          _ = 4 * tri.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ = 12 := by rw [htri3]
        omega
    omega
  have hS_le7 : ∑ s ∈ S, (G.neighborFinset s ∩ tri).card ≤ 7 := by
    rw [hdc]
    calc ∑ v ∈ tri, (G.neighborFinset v ∩ S).card
        ≤ ∑ v ∈ tri, s4w28_tau G z S v := Finset.sum_le_sum fun v hv => htau_sub v hv
      _ ≤ 7 := htau_sum
  have hS_ge8 : 8 ≤ ∑ s ∈ S, (G.neighborFinset s ∩ tri).card := by
    have h8 : (8 : ℕ) = ∑ _s ∈ S, (2 : ℕ) := by
      rw [Finset.sum_const, smul_eq_mul, hS4]
    rw [h8]
    exact Finset.sum_le_sum fun s hs => ha2 s hs
  omega


/-! ### 2. L1: the socket-level result -/

/-- **L1** at `n = 12`, `|S| = 4`: under the socket hypotheses and `S4W19NoStar3 G`,
every `w in W` has degree `4` and `|N_W(z)| = 3`. -/
theorem s4w29_L1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v) (hdz : G.degree z < 4)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12) (hno3 : S4W19NoStar3 G) :
    (∀ w : V, w ≠ z → w ∉ S → G.degree w = 4) ∧
    (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card = 3 := by
  classical
  have hL2 := s4w28_L2 G z hrest hdz S hzS hS4 f hf hno hr hno3
  set W : Finset V := Finset.univ \ (S ∪ {z}) with hW
  have hW7 : W.card = 7 := by rw [hW]; exact s4w28_Wcard z S hzS hS4 hr
  have hWmem : ∀ w : V, w ∈ W ↔ w ≠ z ∧ w ∉ S := fun w => by
    rw [hW]; exact s4w28_Wmem z S w
  have h4W : ∀ w ∈ W, 4 ≤ G.degree w := fun w hw => hrest w ((hWmem w).mp hw).1
  have hdzle3 : (G.neighborFinset z ∩ W).card ≤ 3 := by
    have h1 : (G.neighborFinset z ∩ W).card ≤ (G.neighborFinset z).card :=
      Finset.card_le_card Finset.inter_subset_left
    have h2 : (G.neighborFinset z).card = G.degree z := G.card_neighborFinset_eq_degree z
    omega
  have hSle20 : ∑ s ∈ S, (G.neighborFinset s ∩ W).card ≤ 20 := by
    calc ∑ s ∈ S, (G.neighborFinset s ∩ W).card ≤ ∑ _s ∈ S, (5 : ℕ) :=
          Finset.sum_le_sum fun s hs => hL2 s hs
      _ = 5 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = 20 := by rw [hS4]
  have hTsum : ∑ t ∈ S ∪ {z}, (G.neighborFinset t ∩ W).card
      = (∑ s ∈ S, (G.neighborFinset s ∩ W).card) + (G.neighborFinset z ∩ W).card := by
    rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr hzS), Finset.sum_singleton]
  -- E = 6
  have hE6 : ∑ w ∈ W, (G.neighborFinset w ∩ W).card = 6 := by
    have h28 := s4w28_degsum28 G z hrest S hzS hS4 f hf hno hr
    rw [← hW] at h28
    have hsigW : ∑ w ∈ W, s4w28_sig G z S f w = ∑ w ∈ W, (G.neighborFinset w ∩ W).card :=
      Finset.sum_congr rfl fun w hw => by
        obtain ⟨hwz, hwS⟩ := (hWmem w).mp hw
        exact s4w28_sig_eq_W G z S f hno w hwz hwS
    rw [hsigW] at h28
    rcases s4w28_sig_cases G z S hzS hS4 f hf hno hr with h4 | h6
    · exfalso
      rw [← hW] at h4
      omega
    · rw [← hW] at h6
      exact h6
  obtain ⟨i0, htri3, hsing, htrisig⟩ :=
    s4w28_tri_structure G z S hzS hS4 f hf hno hr (by rw [← hW]; exact hE6)
  -- degree sum identity and bounds
  have hdegEq : ∑ w ∈ W, G.degree w
      = 6 + ∑ t ∈ S ∪ {z}, (G.neighborFinset t ∩ W).card := by
    have h := s4w28_deg_eq G z S f hno
    rw [← hW] at h
    have hsig6 : ∑ w ∈ W, s4w28_sig G z S f w = 6 := by
      rw [Finset.sum_congr rfl fun w hw => by
        obtain ⟨hwz, hwS⟩ := (hWmem w).mp hw
        exact s4w28_sig_eq_W G z S f hno w hwz hwS]
      exact hE6
    rw [h, hsig6]
  have hWge : 28 ≤ ∑ w ∈ W, G.degree w := by
    have h := s4w28_Wdeg_ge G z hrest S hzS hS4 hr
    rwa [← hW] at h
  have htot_le : ∑ w ∈ W, G.degree w ≤ 29 := by
    have h : ∑ t ∈ S ∪ {z}, (G.neighborFinset t ∩ W).card ≤ 23 := by omega
    omega
  have hall5 : ∑ s ∈ S, (G.neighborFinset s ∩ W).card = 20 →
      ∀ s ∈ S, (G.neighborFinset s ∩ W).card = 5 := by
    intro hsum s hs
    have hsp := Finset.add_sum_erase S (fun t => (G.neighborFinset t ∩ W).card) hs
    have hc3 : (S.erase s).card = 3 := by rw [Finset.card_erase_of_mem hs, hS4]
    have hrest5 : ∑ t ∈ S.erase s, (G.neighborFinset t ∩ W).card ≤ 15 := by
      calc ∑ t ∈ S.erase s, (G.neighborFinset t ∩ W).card
          ≤ ∑ _t ∈ S.erase s, (5 : ℕ) :=
            Finset.sum_le_sum fun t ht => hL2 t (Finset.mem_of_mem_erase ht)
        _ = 5 * (S.erase s).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = 15 := by rw [hc3]
    have hle := hL2 s hs
    omega
  -- (key 1) `d_z = 3` forces all `deg w = 4`
  have key1 : (G.neighborFinset z ∩ W).card = 3 → ∀ w ∈ W, G.degree w = 4 := by
    intro hdz3
    have hle : ∑ w ∈ W, G.degree w ≤ 28 := by
      by_contra hgt
      push_neg at hgt
      have hTeq : ∑ t ∈ S ∪ {z}, (G.neighborFinset t ∩ W).card = 23 := by omega
      have hsumS : ∑ s ∈ S, (G.neighborFinset s ∩ W).card = 20 := by omega
      have hds5 := hall5 hsumS
      exact s4w29_core G z hrest S hzS hS4 f hf hno hr hno3 i0 htri3 hsing htrisig
        (fun s hs => by rw [← hW]; exact hds5 s hs) (by rw [← hW]; exact htot_le)
    exact s4w29_all_four G W hW7 h4W hle
  -- (key 2) `d_z != 3` is impossible
  have key2 : (G.neighborFinset z ∩ W).card ≠ 3 → False := by
    intro hne
    have hdzle2 : (G.neighborFinset z ∩ W).card ≤ 2 := by omega
    have hsumS : ∑ s ∈ S, (G.neighborFinset s ∩ W).card = 20 := by omega
    have hds5 := hall5 hsumS
    exact s4w29_core G z hrest S hzS hS4 f hf hno hr hno3 i0 htri3 hsing htrisig
      (fun s hs => by rw [← hW]; exact hds5 s hs) (by rw [← hW]; exact htot_le)
  have hL1z : (G.neighborFinset z ∩ W).card = 3 := by
    by_contra hne
    exact key2 hne
  have hL1w := key1 hL1z
  refine ⟨fun w hwz hwS => hL1w w ((hWmem w).mpr ⟨hwz, hwS⟩), ?_⟩
  rw [hW] at hL1z
  exact hL1z

/-- **L1** in socket-level form (matching the `hL1w` / `hL1z` binders of `s4w28_hstar3_of_L1`). -/
theorem s4w29_L1_socket (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v) (hdz : G.degree z < 4) :
    (∀ (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
      (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      Fintype.card V = 12 → S4W19NoStar3 G →
      ∀ w : V, w ≠ z → w ∉ S → G.degree w = 4) ∧
    (∀ (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
      (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      Fintype.card V = 12 → S4W19NoStar3 G →
      (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card = 3) :=
  ⟨fun S hzS hS4 f hf hno hr hno3 =>
      (s4w29_L1 G z hrest hdz S hzS hS4 f hf hno hr hno3).1,
   fun S hzS hS4 f hf hno hr hno3 =>
      (s4w29_L1 G z hrest hdz S hzS hS4 f hf hno hr hno3).2⟩

/-- **`n = 12`, `|S| = 4` is contradictory** (no `L1` input left). -/
theorem s4w29_noStar3_false_n12_k4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v) (hdz : G.degree z < 4) :
    ∀ (S : Finset V), z ∉ S → S.card = 4 →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      Fintype.card V = 12 → ¬ S4W19NoStar3 G := by
  intro S hzS hS4 f hf hno hr hno3
  exact s4w28_noStar3_false_of_L1 G z hrest hdz (s4w29_L1_socket G z hrest hdz).1
    (s4w29_L1_socket G z hrest hdz).2 S hzS hS4 f hf hno hr hno3

/-- **`hstar3` for `n = 12`, `|S| = 4`** (the witness form, no `L1` input left). -/
theorem s4w29_hstar3_n12_k4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v) (hdz : G.degree z < 4) :
    ∀ (S : Finset V), z ∉ S → S.card = 4 →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V = 12 →
      ∃ (u v w : V), G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
        11 ≤ ((insert u (insert v ({w} : Finset V))).biUnion (fun x => closedN G x)).card := by
  intro S hzS hS4 f hf hno hconn hr
  exact s4w28_hstar3_of_L1 G z hrest hdz (s4w29_L1_socket G z hrest hdz).1
    (s4w29_L1_socket G z hrest hdz).2 S hzS hS4 f hf hno hconn hr

-- audits
#print axioms WOWII190.s4w29_L1
#print axioms WOWII190.s4w29_L1_socket
#print axioms WOWII190.s4w29_noStar3_false_n12_k4
#print axioms WOWII190.s4w29_hstar3_n12_k4

end WOWII190
