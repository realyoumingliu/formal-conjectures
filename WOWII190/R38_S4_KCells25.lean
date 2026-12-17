import WOWII190.R38_S4_KCells24

/-!
# R38_S4_KCells25.lean — s = 4, k >= 3, hTdisc: the 
 = 12, |S| = 4 cell closes
**modulo L1 + L2**

Session 9 (R38, s = 4, window 11 <= n <= 16).  Target: hstar3 at 
 = 12, |S| = 4
(the unique 
 = 12 cell with |S| = 4, i.e. k = 4).

## What is proved here

* s4w25_contra_of_struct — **the reduction**: at 
 = 12, |S| = 4, the local hypotheses
  (fibre partition / surjectivity / edge-constancy / deg >= 4 off z) together with
  S4W19NoStar3 G and the two structural inputs
  * **L1**: ∀ w ∉ S ∪ {z}, deg w = 4 and |N(z) ∩ W| = 3,
  * **L2**: ∀ s ∈ S, |N(s) ∩ W| <= 5,
  are contradictory (False).
* s4w25_noStar3_false_n12_k4 — the same with L1/L2 lifted to socket-level hypotheses
  (each quantifying over the socket instance), yielding ¬ S4W19NoStar3 G for every
  
 = 12, |S| = 4 socket instance.
* s4w25_hstar3_n12_k4 — the hstar3 conclusion (∃ u v w, u ~ v ∧ u ~ w ∧ v ≠ w ∧
  |N[{u,v,w}]| >= 11) for every 
 = 12, |S| = 4 socket instance.

## Proof outline (all machine-checked here)

Write T = S ∪ {z} (|T| = 5), W = V ∖ T (|W| = 7), sig w = |N(w) ∩ F_w|,
	au w = |N(w) ∩ T|.  Under L1 every w ∈ W has sig w + tau w = 4.

1. 28 = ∑_W deg w = ∑_W sig + ∑_T |N(t) ∩ W| <= ∑_W sig + (4·5 + 3), so
   ∑_W sig >= 5; on the other hand ∑_W sig <= ∑_i |F_i|(|F_i| - 1).
2. The 
 = 12 fibre pattern (s4w23_n12_k4_pattern) is (3,1,1,1,1) or (2,2,1,1,1);
   the latter gives ∑_i |F_i|(|F_i|-1) = 4 < 5, so the pattern is (3,1,1,1,1) and
   5 <= ∑_W sig <= 6.
3. On the 3-fibre 	ri: at least two vertices have sig = 2, hence (in a 3-set, a
   vertex with sig = 2 is adjacent to both others) **all three** have sig = 2,
   	au = 2, and ∑_W sig = 6.  On K = W ∖ tri (4 singleton fibres): sig = 0,
   	au = 4.
4. Double counting (s4w25_dc): ∑_T |N(t) ∩ K| = 16, ∑_T |N(t) ∩ tri| = 6, hence
   ∑_T |N(t) ∩ W| = 22, ∑_S |N_W(s)| = 19; with L2 (<= 5 each) every s ∈ S has
   |N_W(s)| ∈ {4,5}.
5. **Key lemma** s4w25_key: if |N(s) ∩ K| = 4 (all four singleton-fibre vertices are
   adjacent to s) and |N(s) ∩ tri| >= 1, the exact formula
   s4w19_noStar3_S_formula_le gives |U| + |N_W(s)| + e_u + e_v <= 10 with
   |U| >= 4, e_u = 0, e_v = 3 - |N(s) ∩ tri|, |N_W(s)| = 4 + |N(s) ∩ tri|:
   11 <= 10, a contradiction.  Hence |N(s) ∩ K| = 4 => |N(s) ∩ tri| = 0.
6. Counting with D = {s ∈ S | |N_W(s)| = 5}: |D| = 3, ∑_S (4 - |N(s) ∩ K|) = |N(z) ∩ K|,
   and each s ∈ D has 4 - |N(s) ∩ K| >= 1, so |N(z) ∩ K| = 3, each s ∈ D has
   |N(s) ∩ K| = 3, |N(s) ∩ tri| = 2, and the unique s0 ∈ S ∖ D has
   |N(s0) ∩ K| = 4, |N(s0) ∩ tri| = 0.
7. Final contradiction: pick s1 ∈ S, s1 ≠ s0, and  ∈ tri ∩ N(s1).  For any
   x ∈ T ∖ {s0, s1} we have |N(x) ∩ K| = 3 < 4 = |K|, so some u ∈ K is **not**
   adjacent to x; then N(u) ∩ T = T ∖ {x}, so u ~ s1, and the exact formula at centre
   s1 with leaves u, v is tight: x ∉ U, whence ¬ v ~ x.  Also ¬ v ~ s0 (as
   |N(s0) ∩ tri| = 0).  So N(v) ∩ T ⊆ {s1}, contradicting 	au v = 2.

No sorry, no 
ative_decide, no new axioms.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma s4w25_fibmem {z : V} {S : Finset V} {k : ℕ}
    {f : {w : V // w ≠ z ∧ w ∉ S} → Fin k} {i : Fin k} {v : V}
    (hv : v ∈ delZ_s4_cutFiber z S f i) :
    ∃ h : v ≠ z ∧ v ∉ S, f ⟨v, h.1, h.2⟩ = i := by
  simp only [delZ_s4_cutFiber, Finset.mem_filter] at hv
  exact hv.2

private lemma s4w25_dc (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  classical
  have hcard : ∀ (a : Finset V) (x : V),
      (G.neighborFinset x ∩ a).card = ∑ y ∈ a, (if G.Adj x y then 1 else 0) := by
    intro a x
    rw [← Finset.card_filter]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_inter, G.mem_neighborFinset]
    constructor <;> intro h <;> exact ⟨h.2, h.1⟩
  calc ∑ a ∈ A, (G.neighborFinset a ∩ B).card
      = ∑ a ∈ A, ∑ b ∈ B, (if G.Adj a b then 1 else 0) :=
        Finset.sum_congr rfl fun a _ => hcard B a
    _ = ∑ b ∈ B, ∑ a ∈ A, (if G.Adj a b then 1 else 0) := Finset.sum_comm
    _ = ∑ b ∈ B, ∑ a ∈ A, (if G.Adj b a then 1 else 0) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
          (by simp only [G.adj_comm] : (if G.Adj a b then (1 : ℕ) else 0)
            = (if G.Adj b a then (1 : ℕ) else 0))
    _ = ∑ b ∈ B, (G.neighborFinset b ∩ A).card :=
        Finset.sum_congr rfl fun b _ => (hcard A b).symm

private lemma s4w25_fiber_sig_le (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (S : Finset V)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)) (i : Fin (S.card + 1)) :
    ∑ w ∈ delZ_s4_cutFiber z S f i,
        (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card
      ≤ (delZ_s4_cutFiber z S f i).card * ((delZ_s4_cutFiber z S f i).card - 1) := by
  classical
  set F : Finset V := delZ_s4_cutFiber z S f i with hF
  have h1 : ∀ w ∈ F, (G.neighborFinset w ∩ F).card ≤ F.card - 1 := by
    intro w hw
    have hsub : G.neighborFinset w ∩ F ⊆ F.erase w := by
      intro x hx
      obtain ⟨hxN, hxF⟩ := Finset.mem_inter.mp hx
      have hxw : x ≠ w := by
        intro h
        rw [h] at hxN
        exact G.loopless.irrefl w ((G.mem_neighborFinset w w).mp hxN)
      exact Finset.mem_erase.mpr ⟨hxw, hxF⟩
    calc (G.neighborFinset w ∩ F).card ≤ (F.erase w).card := Finset.card_le_card hsub
      _ = F.card - 1 := Finset.card_erase_of_mem hw
  calc ∑ w ∈ F, (G.neighborFinset w ∩ F).card ≤ ∑ _w ∈ F, (F.card - 1) :=
        Finset.sum_le_sum h1
    _ = F.card * (F.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

/-- **Key lemma**: at `n = 12`, `|S| = 4`, with `(3,1,1,1,1)` fibres whose `3`-fibre `tri`
has `|N(v) ∩ tri| = 2` for all `v ∈ tri`, an `S`-vertex `s` that is adjacent to **all** four
`K = W \ tri` vertices and to at least one `tri` vertex violates `S4W19NoStar3 G`. -/
private lemma s4w25_key (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hno3 : S4W19NoStar3 G)
    (hr : Fintype.card V = 12)
    (i0 : Fin (S.card + 1)) (htri3 : (delZ_s4_cutFiber z S f i0).card = 3)
    (hsingle : ∀ j : Fin (S.card + 1), j ≠ i0 → (delZ_s4_cutFiber z S f j).card = 1)
    (hσ2 : ∀ v ∈ delZ_s4_cutFiber z S f i0,
      (G.neighborFinset v ∩ delZ_s4_cutFiber z S f i0).card = 2)
    (s : V) (hs : s ∈ S)
    (hAs : (G.neighborFinset s ∩ ((Finset.univ \ (S ∪ {z})) \ delZ_s4_cutFiber z S f i0)).card
      = 4)
    (hBs : 1 ≤ (G.neighborFinset s ∩ delZ_s4_cutFiber z S f i0).card) : False := by
  classical
  set T : Finset V := S ∪ {z} with hTdef
  set W : Finset V := Finset.univ \ T with hWdef
  set tri : Finset V := delZ_s4_cutFiber z S f i0 with htridef
  set K : Finset V := W \ tri with hKdef
  have hW' : W = Finset.univ \ (S ∪ {z}) := by rw [hWdef, hTdef]
  have hTcard : T.card = 5 := by
    rw [hTdef, Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem hzS, hS4]
  have htriW : tri ⊆ W := by
    intro x hx
    rw [htridef] at hx
    obtain ⟨hxpair, _⟩ := s4w25_fibmem (f := f) hx
    rw [hWdef, hTdef]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton]
    rintro (hS | hz)
    · exact hxpair.2 hS
    · exact hxpair.1 hz
  have hWcard : W.card = 7 := by
    have h2 : W.card = (Finset.univ : Finset V).card - T.card := by
      rw [hWdef, Finset.card_sdiff, Finset.inter_univ]
    rw [h2, Finset.card_univ, hTcard, hr]
  have hKcard : K.card = 4 := by
    have h1 : K.card = W.card - tri.card := by
      rw [hKdef, Finset.card_sdiff, Finset.inter_comm, Finset.inter_eq_right.mpr htriW]
    have htri_card : tri.card = 3 := htri3
    omega
  have hAs' : (G.neighborFinset s ∩ K).card = 4 := by
    rw [hKdef, hWdef, hTdef, htridef]
    exact hAs
  have hKadj : ∀ u ∈ K, G.Adj s u := by
    intro u hu
    have heq : G.neighborFinset s ∩ K = K := by
      refine Finset.eq_of_subset_of_card_le (Finset.inter_subset_right) ?_
      omega
    have hu' : u ∈ G.neighborFinset s ∩ K := by rw [heq]; exact hu
    exact (G.mem_neighborFinset s u).mp (Finset.mem_inter.mp hu').1
  -- pick `u ∈ K`
  obtain ⟨u, huK⟩ : K.Nonempty := Finset.card_pos.mp (by omega)
  have huW : u ∈ W := (Finset.mem_sdiff.mp huK).1
  have hutri : u ∉ tri := (Finset.mem_sdiff.mp huK).2
  have hsu : G.Adj s u := hKadj u huK
  have hupair : u ≠ z ∧ u ∉ S := by
    rw [hWdef, hTdef] at huW
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton] at huW
    exact ⟨fun hz => huW (Or.inr hz), fun hS => huW (Or.inl hS)⟩
  have huFmem : u ∈ delZ_s4_cutFiber z S f (f ⟨u, hupair.1, hupair.2⟩) := by
    simp only [delZ_s4_cutFiber, Finset.mem_filter]
    exact ⟨Finset.mem_univ u, ⟨hupair.1, hupair.2⟩, trivial⟩
  have hfu_ne : f ⟨u, hupair.1, hupair.2⟩ ≠ i0 := by
    intro h
    apply hutri
    rw [htridef, ← h]
    exact huFmem
  have huF1 : delZ_s4_cutFiber z S f (f ⟨u, hupair.1, hupair.2⟩) = {u} := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hsingle _ hfu_ne)
    have hmem : u ∈ ({a} : Finset V) := by rw [← ha]; exact huFmem
    rw [Finset.mem_singleton] at hmem
    rw [ha, hmem]
  -- pick `v ∈ tri ∩ N s`
  obtain ⟨v, hv⟩ : (G.neighborFinset s ∩ tri).Nonempty := Finset.card_pos.mp (by omega)
  have hvtri : v ∈ tri := (Finset.mem_inter.mp hv).2
  have hsv : G.Adj s v := (G.mem_neighborFinset s v).mp (Finset.mem_inter.mp hv).1
  have hvpair : v ≠ z ∧ v ∉ S := by
    have hvW : v ∈ W := htriW hvtri
    rw [hWdef, hTdef] at hvW
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton] at hvW
    exact ⟨fun hz => hvW (Or.inr hz), fun hS => hvW (Or.inl hS)⟩
  have hfv : f ⟨v, hvpair.1, hvpair.2⟩ = i0 := by
    obtain ⟨h, hfi⟩ := s4w25_fibmem (f := f) (i := i0) (v := v) (by rw [← htridef]; exact hvtri)
    exact hfi
  have hfibne : f ⟨u, hupair.1, hupair.2⟩ ≠ f ⟨v, hvpair.1, hvpair.2⟩ := by
    rw [hfv]; exact hfu_ne
  have hform := s4w19_noStar3_S_formula_le G z S hzS f hno hno3 s hs u hupair.1 hupair.2 hsu
    v hvpair.1 hvpair.2 hsv hfibne
  -- term 3 vanishes (singleton fibre)
  have hT3 : ((G.neighborFinset u ∩ delZ_s4_cutFiber z S f (f ⟨u, hupair.1, hupair.2⟩))
      \ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})))).card = 0 := by
    have hempty : G.neighborFinset u ∩ delZ_s4_cutFiber z S f (f ⟨u, hupair.1, hupair.2⟩)
        = ∅ := by
      rw [huF1, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨hxN, hxF⟩ := Finset.mem_inter.mp hx
      rw [Finset.mem_singleton] at hxF
      rw [hxF] at hxN
      exact G.loopless.irrefl u ((G.mem_neighborFinset u u).mp hxN)
    rw [hempty]; simp
  -- term 1 is at least `4` (`|N(u) ∩ T| >= 4` for the singleton-fibre vertex `u`)
  have hT1 : 4 ≤ ((G.neighborFinset s ∩ (S ∪ {z})) ∪ (G.neighborFinset u ∩ (S ∪ {z}))
      ∪ (G.neighborFinset v ∩ (S ∪ {z}))).card := by
    have h4 : 4 ≤ (G.neighborFinset u ∩ (S ∪ {z})).card :=
      s4w22_singleton_T_ge4 G z hrest S hzS f hno _ (hsingle _ hfu_ne) u huFmem
    have hsub : G.neighborFinset u ∩ (S ∪ {z})
        ⊆ (G.neighborFinset s ∩ (S ∪ {z})) ∪ (G.neighborFinset u ∩ (S ∪ {z}))
          ∪ (G.neighborFinset v ∩ (S ∪ {z})) := by
      intro x hx
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
    exact le_trans h4 (Finset.card_le_card hsub)
  -- term 2: `|N_W(s)| = 4 + |N(s) ∩ tri|`
  have hT2 : (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card
      = 4 + (G.neighborFinset s ∩ tri).card := by
    have hWsplit : (Finset.univ \ (S ∪ {z}) : Finset V) = K ∪ tri := by
      have h1 : W = K ∪ tri := by rw [hKdef]; exact (Finset.sdiff_union_of_subset htriW).symm
      rw [← hW', h1]
    rw [hWsplit, Finset.inter_union_distrib_left]
    have hdisj : Disjoint (G.neighborFinset s ∩ K) (G.neighborFinset s ∩ tri) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hxK := (Finset.mem_inter.mp hx1).2
      have hxt := (Finset.mem_inter.mp hx2).2
      rw [hKdef, Finset.mem_sdiff] at hxK
      exact hxK.2 hxt
    rw [Finset.card_union_of_disjoint hdisj, hAs']
  -- term 4: `|(N(v) ∩ tri) \ N_W(s)| = 3 - |N(s) ∩ tri|`
  have hT4 : ((G.neighborFinset v ∩ delZ_s4_cutFiber z S f (f ⟨v, hvpair.1, hvpair.2⟩))
      \ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})))).card
      = 3 - (G.neighborFinset s ∩ tri).card := by
    have hFv : delZ_s4_cutFiber z S f (f ⟨v, hvpair.1, hvpair.2⟩) = tri := by
      rw [hfv, htridef]
    rw [hFv]
    have hWsub : tri ⊆ Finset.univ \ (S ∪ {z}) := by rw [← hW']; exact htriW
    have hvN : G.neighborFinset v ∩ tri = tri.erase v := by
      have hsub : G.neighborFinset v ∩ tri ⊆ tri.erase v := by
        intro x hx
        obtain ⟨hxN, hxt⟩ := Finset.mem_inter.mp hx
        have hxv : x ≠ v := by
          intro h
          rw [h] at hxN
          exact G.loopless.irrefl v ((G.mem_neighborFinset v v).mp hxN)
        exact Finset.mem_erase.mpr ⟨hxv, hxt⟩
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_erase_of_mem hvtri, htri3]
      have h2 : (G.neighborFinset v ∩ tri).card = 2 := hσ2 v hvtri
      omega
    have hinter : (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})))
        ∩ (G.neighborFinset v ∩ tri) = (G.neighborFinset s ∩ tri).erase v := by
      rw [hvN]
      ext x
      simp only [Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hxs, hxW⟩, hxv, hxt⟩
        exact ⟨hxv, hxs, hxt⟩
      · rintro ⟨hxv, hxs, hxt⟩
        exact ⟨⟨hxs, hWsub hxt⟩, hxv, hxt⟩
    have hvmem : v ∈ G.neighborFinset s ∩ tri :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s v).mpr hsv, hvtri⟩
    rw [Finset.card_sdiff, hinter, Finset.card_erase_of_mem hvmem, hvN,
      Finset.card_erase_of_mem hvtri, htri3]
    have hX1 : 1 ≤ (G.neighborFinset s ∩ tri).card := hBs
    have hX3 : (G.neighborFinset s ∩ tri).card ≤ 3 := by
      calc (G.neighborFinset s ∩ tri).card ≤ tri.card :=
            Finset.card_le_card Finset.inter_subset_right
        _ = 3 := htri3
    omega
  omega

/-- **Main reduction (`n = 12`, `|S| = 4`).**  Under the structural inputs `L1` (`deg w = 4`
for all `w ∈ W`, `|N_W(z)| = 3`) and `L2` (`|N_W(s)| ≤ 5` for all `s ∈ S`),
`S4W19NoStar3 G` is impossible. -/
theorem s4w25_contra_of_struct (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12)
    (hno3 : S4W19NoStar3 G)
    (hL1w : ∀ w : V, w ≠ z → w ∉ S → G.degree w = 4)
    (hL1z : (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card = 3)
    (hL2 : ∀ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 5) : False := by
  classical
  set T : Finset V := S ∪ {z} with hTdef
  set W : Finset V := Finset.univ \ T with hWdef
  have hW' : W = Finset.univ \ (S ∪ {z}) := by rw [hWdef, hTdef]
  have hTcard : T.card = 5 := by
    rw [hTdef, Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem hzS, hS4]
  have hWcard : W.card = 7 := by
    have h2 : W.card = (Finset.univ : Finset V).card - T.card := by
      rw [hWdef, Finset.card_sdiff, Finset.inter_univ]
    rw [h2, Finset.card_univ, hTcard, hr]
  have hTm : ∀ x : V, x ∈ T ↔ x ∈ S ∨ x = z := by
    intro x; rw [hTdef]; simp only [Finset.mem_union, Finset.mem_singleton]
  have hTins : T = insert z S := by rw [hTdef, Finset.union_comm, Finset.singleton_union]
  have hWm : ∀ w : V, w ∈ W ↔ w ≠ z ∧ w ∉ S := by
    intro x
    rw [hWdef, hTdef]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton]
    constructor
    · intro h
      exact ⟨fun hz => h (Or.inr hz), fun hS => h (Or.inl hS)⟩
    · rintro ⟨hz, hS⟩ h
      rcases h with h | h
      · exact hS h
      · exact hz h
  -- the fibre of `w`
  set fibOf : V → Finset V := fun w => if h : w ≠ z ∧ w ∉ S then
      delZ_s4_cutFiber z S f (f ⟨w, h.1, h.2⟩) else ∅ with hfibOfdef
  have hfibOf : ∀ (w : V) (h : w ≠ z ∧ w ∉ S),
      fibOf w = delZ_s4_cutFiber z S f (f ⟨w, h.1, h.2⟩) := by
    intro w h
    rw [hfibOfdef]
    exact dif_pos h
  set sig : V → ℕ := fun w => (G.neighborFinset w ∩ fibOf w).card with hsigdef
  set tau : V → ℕ := fun w => (G.neighborFinset w ∩ T).card with htaudef
  -- degree split: `sig w + tau w = 4`
  have hdegsplit : ∀ w ∈ W, sig w + tau w = 4 := by
    intro w hw
    obtain ⟨hwz, hwS⟩ := (hWm w).mp hw
    have h := s4w20_deg_split G z S f hno w hwz hwS
    rw [← hTdef] at h
    rw [hL1w w hwz hwS] at h
    show (G.neighborFinset w ∩ fibOf w).card + (G.neighborFinset w ∩ T).card = 4
    rw [hfibOf w ⟨hwz, hwS⟩]
    exact h
  -- (A) `sum_W sig >= 5`
  have hdegsum : ∑ w ∈ W, G.degree w = 28 := by
    have h1 : ∀ w ∈ W, G.degree w = 4 := fun w hw =>
      hL1w w ((hWm w).mp hw).1 ((hWm w).mp hw).2
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, hWcard]
  have hsigsum : ∑ w ∈ W, sig w + ∑ w ∈ W, tau w = 28 := by
    rw [← Finset.sum_add_distrib, ← hdegsum]
    exact Finset.sum_congr rfl fun w hw =>
      (hdegsplit w hw).trans (hL1w w ((hWm w).mp hw).1 ((hWm w).mp hw).2).symm
  have htaueq : ∑ w ∈ W, tau w = ∑ t ∈ T, (G.neighborFinset t ∩ W).card := by
    have h := s4w16_double_count G z S
    rw [← hTdef, ← hWdef] at h
    rw [htaudef]
    exact h
  have hTbound : ∑ t ∈ T, (G.neighborFinset t ∩ W).card ≤ 23 := by
    rw [hTins, Finset.sum_insert hzS]
    have hz3 : (G.neighborFinset z ∩ W).card = 3 := by rw [hW']; exact hL1z
    have hS20 : ∑ s ∈ S, (G.neighborFinset s ∩ W).card ≤ 20 := by
      have h := Finset.sum_le_sum (s := S) (f := fun s => (G.neighborFinset s ∩ W).card)
        (g := fun _ => 5) (fun s hs => by rw [hW']; exact hL2 s hs)
      have h5 : ∑ _s ∈ S, (5 : ℕ) = 5 * S.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [h5, hS4] at h
      exact h
    omega
  have hsig5 : 5 ≤ ∑ w ∈ W, sig w := by omega
  -- (B) fibre-sum identity
  have hsigfib : ∑ w ∈ W, sig w
      = ∑ i : Fin (S.card + 1), ∑ w ∈ delZ_s4_cutFiber z S f i,
          (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card := by
    have h := s4w16_sum_fibers z S hzS f (fun w : V => (G.neighborFinset w ∩ fibOf w).card)
    rw [← hW'] at h
    change ∑ w ∈ W, (G.neighborFinset w ∩ fibOf w).card
      = ∑ i : Fin (S.card + 1), ∑ w ∈ delZ_s4_cutFiber z S f i,
          (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w hw => ?_
    congr 1
    obtain ⟨hpair, hfi⟩ := s4w25_fibmem (f := f) hw
    rw [hfibOf w hpair, hfi]
  have hsig_le : ∑ w ∈ W, sig w
      ≤ ∑ i : Fin (S.card + 1),
          (delZ_s4_cutFiber z S f i).card * ((delZ_s4_cutFiber z S f i).card - 1) := by
    rw [hsigfib]
    exact Finset.sum_le_sum fun i _ => s4w25_fiber_sig_le G z S f i
  have hpat := s4w23_n12_k4_pattern z S hzS hS4 f hf hr
  have hcaseI : ∃ i0 : Fin (S.card + 1), (delZ_s4_cutFiber z S f i0).card = 3 ∧
      ∀ j : Fin (S.card + 1), j ≠ i0 → (delZ_s4_cutFiber z S f j).card = 1 := by
    rcases hpat with hI | ⟨i, i', hne, h2i, h2i', h1⟩
    · exact hI
    · exfalso
      -- `(2,2,1,1,1)` gives `sum_W sig <= 4 < 5`
      set g : Fin (S.card + 1) → ℕ := fun j =>
        (delZ_s4_cutFiber z S f j).card * ((delZ_s4_cutFiber z S f j).card - 1) with hgdef
      have hgi : g i = 2 := by rw [hgdef]; simp only []; rw [h2i]
      have hgi' : g i' = 2 := by rw [hgdef]; simp only []; rw [h2i']
      have h1' := (Finset.add_sum_erase (Finset.univ : Finset (Fin (S.card + 1))) g
        (Finset.mem_univ i)).symm
      have hi'mem : i' ∈ (Finset.univ : Finset (Fin (S.card + 1))).erase i :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i'⟩
      have h2' := (Finset.add_sum_erase
        ((Finset.univ : Finset (Fin (S.card + 1))).erase i) g hi'mem).symm
      have hrest0 : ∑ j ∈ ((Finset.univ : Finset (Fin (S.card + 1))).erase i).erase i', g j
          = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj1 : j ≠ i' := (Finset.mem_erase.mp hj).1
        have hj2 : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        rw [hgdef]
        simp only []
        rw [h1 j hj2 hj1]
        simp
      rw [h1', h2', hrest0, hgi, hgi'] at hsig_le
      omega
  obtain ⟨i0, htri3, hsingle⟩ := hcaseI
  set tri : Finset V := delZ_s4_cutFiber z S f i0 with htridef
  have htriW : tri ⊆ W := by
    intro x hx
    rw [htridef] at hx
    obtain ⟨hxpair, _⟩ := s4w25_fibmem (f := f) hx
    rw [hWm]
    exact ⟨hxpair.1, hxpair.2⟩
  set K : Finset V := W \ tri with hKdef
  have hKcard : K.card = 4 := by
    have h1 : K.card = W.card - tri.card := by
      rw [hKdef, Finset.card_sdiff, Finset.inter_comm, Finset.inter_eq_right.mpr htriW]
    omega
  have hWsplit : W = K ∪ tri := by
    rw [hKdef]; exact (Finset.sdiff_union_of_subset htriW).symm
  have hKdisj : Disjoint K tri := by
    rw [hKdef]; exact Finset.sdiff_disjoint
  -- (C) `sum_W sig <= 6`
  have hsig_le6 : ∑ w ∈ W, sig w ≤ 6 := by
    have h1' := (Finset.add_sum_erase (Finset.univ : Finset (Fin (S.card + 1)))
      (fun j : Fin (S.card + 1) => (delZ_s4_cutFiber z S f j).card
        * ((delZ_s4_cutFiber z S f j).card - 1)) (Finset.mem_univ i0)).symm
    have hrest0 : ∑ j ∈ (Finset.univ : Finset (Fin (S.card + 1))).erase i0,
        (delZ_s4_cutFiber z S f j).card * ((delZ_s4_cutFiber z S f j).card - 1) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjne : j ≠ i0 := (Finset.mem_erase.mp hj).1
      rw [hsingle j hjne]
      simp
    have hval : (delZ_s4_cutFiber z S f i0).card * ((delZ_s4_cutFiber z S f i0).card - 1)
        = 6 := by rw [htri3]
    rw [h1', hrest0, hval] at hsig_le
    omega
  -- (D) structure on `tri`
  have htri_sig : ∀ v ∈ tri, sig v = (G.neighborFinset v ∩ tri).card := by
    intro v hv
    have hpair : v ≠ z ∧ v ∉ S := (hWm v).mp (htriW hv)
    show (G.neighborFinset v ∩ fibOf v).card = (G.neighborFinset v ∩ tri).card
    rw [hfibOf v hpair]
    obtain ⟨h, hfi⟩ := s4w25_fibmem (f := f) hv
    rw [show f ⟨v, hpair.1, hpair.2⟩ = i0 from hfi]
  have hzero_j : ∀ j : Fin (S.card + 1), j ≠ i0 →
      ∑ w ∈ delZ_s4_cutFiber z S f j,
        (G.neighborFinset w ∩ delZ_s4_cutFiber z S f j).card = 0 := by
    intro j hj
    refine Finset.sum_eq_zero fun w hw => ?_
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hsingle j hj)
    have hw' : w ∈ ({a} : Finset V) := by rw [← ha]; exact hw
    rw [Finset.mem_singleton] at hw'
    rw [ha, hw', Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hxN, hxF⟩ := Finset.mem_inter.mp hx
    rw [Finset.mem_singleton] at hxF
    rw [hxF] at hxN
    exact G.loopless.irrefl a ((G.mem_neighborFinset a a).mp hxN)
  have hsig_eq_tri : ∑ w ∈ W, sig w = ∑ v ∈ tri, (G.neighborFinset v ∩ tri).card := by
    rw [hsigfib, Finset.sum_eq_single i0 (fun j _ hj => hzero_j j hj)
      (fun h => absurd (Finset.mem_univ i0) h)]
  have hσle : ∀ v ∈ tri, (G.neighborFinset v ∩ tri).card ≤ 2 := by
    intro v hv
    have hsub : G.neighborFinset v ∩ tri ⊆ tri.erase v := by
      intro x hx
      obtain ⟨hxN, hxt⟩ := Finset.mem_inter.mp hx
      have hxv : x ≠ v := by
        intro h
        rw [h] at hxN
        exact G.loopless.irrefl v ((G.mem_neighborFinset v v).mp hxN)
      exact Finset.mem_erase.mpr ⟨hxv, hxt⟩
    calc (G.neighborFinset v ∩ tri).card ≤ (tri.erase v).card := Finset.card_le_card hsub
      _ = tri.card - 1 := Finset.card_erase_of_mem hv
      _ = 2 := by rw [htri3]
  set B : Finset V := tri.filter (fun v => (G.neighborFinset v ∩ tri).card = 2) with hBdef
  have hBcard : 2 ≤ B.card := by
    have hpt : ∀ v ∈ tri, (G.neighborFinset v ∩ tri).card ≤ 1 + (if v ∈ B then 1 else 0) := by
      intro v hv
      have h2 := hσle v hv
      by_cases hc : v ∈ B
      · rw [if_pos hc]; omega
      · rw [if_neg hc]
        have hne : (G.neighborFinset v ∩ tri).card ≠ 2 := by
          intro hEq
          exact hc (Finset.mem_filter.mpr ⟨hv, hEq⟩)
        omega
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib] at hsum
    have hconst : ∑ _v ∈ tri, (1 : ℕ) = 3 := by
      rw [Finset.sum_const, smul_eq_mul, htri3]
    have hif : ∑ v ∈ tri, (if v ∈ B then 1 else 0) = B.card := by
      rw [hBdef, Finset.card_filter]
      refine Finset.sum_congr rfl fun v hv => ?_
      simp only [Finset.mem_filter, hv, true_and]
    rw [hconst, hif] at hsum
    have h5 : 5 ≤ ∑ v ∈ tri, (G.neighborFinset v ∩ tri).card := by
      rw [← hsig_eq_tri]; exact hsig5
    omega
  obtain ⟨x, hxB, y, hyB, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
  have hxB' : x ∈ tri ∧ (G.neighborFinset x ∩ tri).card = 2 := by
    rw [hBdef, Finset.mem_filter] at hxB; exact hxB
  have hyB' : y ∈ tri ∧ (G.neighborFinset y ∩ tri).card = 2 := by
    rw [hBdef, Finset.mem_filter] at hyB; exact hyB
  have hadj_of_two : ∀ v ∈ tri, (G.neighborFinset v ∩ tri).card = 2 →
      ∀ w ∈ tri, w ≠ v → G.Adj v w := by
    intro v hv hv2 w hw hwv
    have hsub : G.neighborFinset v ∩ tri ⊆ tri.erase v := by
      intro z hz
      obtain ⟨hzN, hzt⟩ := Finset.mem_inter.mp hz
      have hzv : z ≠ v := by
        intro h
        rw [h] at hzN
        exact G.loopless.irrefl v ((G.mem_neighborFinset v v).mp hzN)
      exact Finset.mem_erase.mpr ⟨hzv, hzt⟩
    have heq : G.neighborFinset v ∩ tri = tri.erase v := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_erase_of_mem hv, htri3, hv2]
    have hmem : w ∈ G.neighborFinset v ∩ tri := by
      rw [heq]; exact Finset.mem_erase.mpr ⟨hwv, hw⟩
    exact (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hmem).1
  have hσ2t : ∀ v ∈ tri, (G.neighborFinset v ∩ tri).card = 2 := by
    intro v hv
    rcases eq_or_ne v x with h | h
    · rw [h]; exact hxB'.2
    · rcases eq_or_ne v y with h2 | h2
      · rw [h2]; exact hyB'.2
      · have h1 : G.Adj v x := (hadj_of_two x hxB'.1 hxB'.2 v hv h).symm
        have h2' : G.Adj v y := (hadj_of_two y hyB'.1 hyB'.2 v hv h2).symm
        have hpair : ({x, y} : Finset V) ⊆ G.neighborFinset v ∩ tri := by
          intro w hw
          rw [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hwx | hwx
          · rw [hwx]
            exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v x).mpr h1, hxB'.1⟩
          · rw [hwx]
            exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v y).mpr h2', hyB'.1⟩
        have hc : 2 ≤ (G.neighborFinset v ∩ tri).card := by
          calc 2 = ({x, y} : Finset V).card := (Finset.card_pair hxy).symm
            _ ≤ _ := Finset.card_le_card hpair
        have hle := hσle v hv
        omega
  have hsig6 : ∑ w ∈ W, sig w = 6 := by
    rw [hsig_eq_tri, Finset.sum_congr rfl hσ2t, Finset.sum_const, smul_eq_mul, htri3]
  have htri_tau : ∀ v ∈ tri, tau v = 2 := by
    intro v hv
    have hds : sig v + (G.neighborFinset v ∩ T).card = 4 := hdegsplit v (htriW hv)
    have hsv : sig v = 2 := by rw [htri_sig v hv]; exact hσ2t v hv
    have hgoal : (G.neighborFinset v ∩ T).card = 2 := by omega
    exact hgoal
  -- (E) `K`-vertices: singleton fibres, `tau = 4`
  have hKtau4 : ∀ u ∈ K, tau u = 4 := by
    intro u hu
    have huW : u ∈ W := (Finset.mem_sdiff.mp hu).1
    have hpair : u ≠ z ∧ u ∉ S := (hWm u).mp huW
    have hne : f ⟨u, hpair.1, hpair.2⟩ ≠ i0 := by
      intro h
      apply (Finset.mem_sdiff.mp hu).2
      rw [htridef, ← h]
      simp only [delZ_s4_cutFiber, Finset.mem_filter]
      exact ⟨Finset.mem_univ u, ⟨hpair.1, hpair.2⟩, trivial⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hsingle _ hne)
    have hmem : u ∈ delZ_s4_cutFiber z S f (f ⟨u, hpair.1, hpair.2⟩) := by
      simp only [delZ_s4_cutFiber, Finset.mem_filter]
      exact ⟨Finset.mem_univ u, ⟨hpair.1, hpair.2⟩, trivial⟩
    have hmem' : u ∈ ({a} : Finset V) := by rw [← ha]; exact hmem
    rw [Finset.mem_singleton] at hmem'
    have hsig0 : sig u = 0 := by
      show (G.neighborFinset u ∩ fibOf u).card = 0
      rw [hfibOf u hpair, ha, hmem', Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      obtain ⟨hzN, hzF⟩ := Finset.mem_inter.mp hz
      rw [Finset.mem_singleton] at hzF
      rw [hzF] at hzN
      exact G.loopless.irrefl a ((G.mem_neighborFinset a a).mp hzN)
    have hds : sig u + tau u = 4 := hdegsplit u huW
    omega
  -- (F) the `A`/`B` machinery on `T` (all unfolded for `omega`)
  have hdf_add' : ∀ t ∈ T, (G.neighborFinset t ∩ W).card
      = (G.neighborFinset t ∩ K).card + (G.neighborFinset t ∩ tri).card := by
    intro t _
    rw [hWsplit, Finset.inter_union_distrib_left]
    have hdisj : Disjoint (G.neighborFinset t ∩ K) (G.neighborFinset t ∩ tri) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact (Finset.disjoint_left.mp hKdisj) (Finset.mem_inter.mp hz1).2
        (Finset.mem_inter.mp hz2).2
    rw [Finset.card_union_of_disjoint hdisj]
  have hAfsum : ∑ t ∈ T, (G.neighborFinset t ∩ K).card = 16 := by
    calc ∑ t ∈ T, (G.neighborFinset t ∩ K).card
        = ∑ u ∈ K, (G.neighborFinset u ∩ T).card := s4w25_dc G T K
      _ = ∑ _u ∈ K, (4 : ℕ) := Finset.sum_congr rfl (fun u hu => hKtau4 u hu)
      _ = 16 := by rw [Finset.sum_const, smul_eq_mul, hKcard]
  have hBfsum : ∑ t ∈ T, (G.neighborFinset t ∩ tri).card = 6 := by
    calc ∑ t ∈ T, (G.neighborFinset t ∩ tri).card
        = ∑ v ∈ tri, (G.neighborFinset v ∩ T).card := s4w25_dc G T tri
      _ = ∑ _v ∈ tri, (2 : ℕ) := Finset.sum_congr rfl (fun v hv => htri_tau v hv)
      _ = 6 := by rw [Finset.sum_const, smul_eq_mul, htri3]
  have hdT : ∑ t ∈ T, (G.neighborFinset t ∩ W).card = 22 := by
    rw [Finset.sum_congr rfl hdf_add', Finset.sum_add_distrib, hAfsum, hBfsum]
  have hdfz3 : (G.neighborFinset z ∩ W).card = 3 := by rw [hW']; exact hL1z
  have hdSsum : ∑ s ∈ S, (G.neighborFinset s ∩ W).card = 19 := by
    rw [hTins, Finset.sum_insert hzS] at hdT
    omega
  have hAfz16 : (G.neighborFinset z ∩ K).card + ∑ s ∈ S, (G.neighborFinset s ∩ K).card
      = 16 := by
    rw [hTins, Finset.sum_insert hzS] at hAfsum
    exact hAfsum
  have hBfz6 : (G.neighborFinset z ∩ tri).card
      + ∑ s ∈ S, (G.neighborFinset s ∩ tri).card = 6 := by
    rw [hTins, Finset.sum_insert hzS] at hBfsum
    exact hBfsum
  have hLB : ∀ s ∈ S, (G.neighborFinset s ∩ W).card ≤ 5 := fun s hs => by
    rw [hW']; exact hL2 s hs
  have hdge4 : ∀ s ∈ S, 4 ≤ (G.neighborFinset s ∩ W).card := by
    intro s hs
    have hsplit := (Finset.add_sum_erase S (fun t => (G.neighborFinset t ∩ W).card) hs).symm
    have hle : ∑ x ∈ S.erase s, (G.neighborFinset x ∩ W).card ≤ 15 := by
      have h' := Finset.sum_le_sum (s := S.erase s)
        (f := fun x => (G.neighborFinset x ∩ W).card) (g := fun _ => 5)
        (fun x hx => hLB x (Finset.mem_of_mem_erase hx))
      have h5 : ∑ _x ∈ S.erase s, (5 : ℕ) = 5 * (S.erase s).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [h5, Finset.card_erase_of_mem hs, hS4] at h'
      omega
    omega
  have hAle : ∀ s ∈ S, (G.neighborFinset s ∩ K).card ≤ 4 := by
    intro s _
    calc (G.neighborFinset s ∩ K).card ≤ K.card :=
          Finset.card_le_card Finset.inter_subset_right
      _ = 4 := hKcard
  have hBfle : ∀ s ∈ S, (G.neighborFinset s ∩ tri).card ≤ 3 := by
    intro s _
    calc (G.neighborFinset s ∩ tri).card ≤ tri.card :=
          Finset.card_le_card Finset.inter_subset_right
      _ = 3 := htri3
  have hAfz_le3 : (G.neighborFinset z ∩ K).card ≤ 3 := by
    have h := hdf_add' z (by rw [hTm]; exact Or.inr rfl)
    omega
  -- (G) key lemma consequence: `|N(s) ∩ K| = 4 => |N(s) ∩ tri| = 0`
  have hkey : ∀ s ∈ S, (G.neighborFinset s ∩ K).card = 4 →
      (G.neighborFinset s ∩ tri).card = 0 := by
    intro s hs h4
    by_contra hne
    have hB1 : 1 ≤ (G.neighborFinset s ∩ tri).card := by omega
    have hAsform : (G.neighborFinset s ∩
        ((Finset.univ \ (S ∪ {z})) \ delZ_s4_cutFiber z S f i0)).card = 4 := by
      have hKeq : (Finset.univ \ (S ∪ {z})) \ delZ_s4_cutFiber z S f i0 = K := by
        rw [hKdef, hWdef, hTdef, htridef]
      rw [hKeq]; exact h4
    have hσ2form : ∀ v ∈ delZ_s4_cutFiber z S f i0,
        (G.neighborFinset v ∩ delZ_s4_cutFiber z S f i0).card = 2 := by
      intro v hv
      rw [← htridef] at hv ⊢
      exact hσ2t v hv
    have hBform : (G.neighborFinset s ∩ delZ_s4_cutFiber z S f i0).card
        = (G.neighborFinset s ∩ tri).card := by rw [htridef]
    have hB2 : 1 ≤ (G.neighborFinset s ∩ delZ_s4_cutFiber z S f i0).card := by
      rw [hBform]; exact hB1
    exact s4w25_key G z hrest S hzS hS4 f hno hno3 hr i0 htri3 hsingle hσ2form s hs hAsform hB2
  -- (H) counting
  have hAn : ∑ s ∈ S, (4 - (G.neighborFinset s ∩ K).card)
      + ∑ s ∈ S, (G.neighborFinset s ∩ K).card = 16 := by
    have h1 : ∑ s ∈ S, ((4 - (G.neighborFinset s ∩ K).card)
        + (G.neighborFinset s ∩ K).card) = ∑ _s ∈ S, (4 : ℕ) :=
      Finset.sum_congr rfl fun s hs => by have := hAle s hs; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hS4] at h1
    exact h1
  have hsum_n : ∑ s ∈ S, (4 - (G.neighborFinset s ∩ K).card)
      = (G.neighborFinset z ∩ K).card := by omega
  set D : Finset V := S.filter (fun s => (G.neighborFinset s ∩ W).card = 5) with hDdef
  have hDsub : D ⊆ S := Finset.filter_subset _ _
  have hd45 : ∀ s ∈ S, (G.neighborFinset s ∩ W).card = 4
      ∨ (G.neighborFinset s ∩ W).card = 5 := fun s hs => by
    have h1 := hdge4 s hs
    have h2 := hLB s hs
    omega
  have hsumBf : ∑ s ∈ S, (G.neighborFinset s ∩ tri).card
      = 3 + (G.neighborFinset z ∩ K).card := by
    have hzB : (G.neighborFinset z ∩ tri).card = 3 - (G.neighborFinset z ∩ K).card := by
      have h := hdf_add' z (by rw [hTm]; exact Or.inr rfl)
      omega
    omega
  have hD3 : D.card = 3 := by
    have hpt : ∀ s ∈ S, (G.neighborFinset s ∩ tri).card
        = (4 - (G.neighborFinset s ∩ K).card) + (if s ∈ D then 1 else 0) := by
      intro s hs
      have hd := hdf_add' s (by rw [hTm]; exact Or.inl hs)
      have hAle' := hAle s hs
      by_cases hc : s ∈ D
      · rw [if_pos hc]
        have h5 : (G.neighborFinset s ∩ W).card = 5 := (Finset.mem_filter.mp hc).2
        omega
      · rw [if_neg hc]
        have hne : (G.neighborFinset s ∩ W).card ≠ 5 :=
          fun h5 => hc (Finset.mem_filter.mpr ⟨hs, h5⟩)
        have h1 := hdge4 s hs
        have h2 := hLB s hs
        omega
    have hsum := Finset.sum_congr rfl hpt
    rw [Finset.sum_add_distrib] at hsum
    have hif : ∑ s ∈ S, (if s ∈ D then 1 else 0) = D.card := by
      rw [hDdef, Finset.card_filter]
      refine Finset.sum_congr rfl fun v hv => ?_
      simp only [Finset.mem_filter, hv, true_and]
    rw [hif] at hsum
    omega
  have hDn : ∀ s ∈ D, 1 ≤ 4 - (G.neighborFinset s ∩ K).card := by
    intro s hsD
    obtain ⟨hsS, hds5⟩ := Finset.mem_filter.mp hsD
    have hd := hdf_add' s (by rw [hTm]; exact Or.inl hsS)
    have hAle' := hAle s hsS
    have hB3 := hBfle s hsS
    have hAne : (G.neighborFinset s ∩ K).card ≠ 4 := by
      intro hA4
      have h := hkey s hsS hA4
      omega
    omega
  have hpart : ∑ s ∈ S, (4 - (G.neighborFinset s ∩ K).card)
      = ∑ s ∈ D, (4 - (G.neighborFinset s ∩ K).card)
        + ∑ s ∈ S \ D, (4 - (G.neighborFinset s ∩ K).card) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff)]
    congr 1
    exact (Finset.union_sdiff_of_subset hDsub).symm
  have hsumD3 : ∑ s ∈ D, (4 - (G.neighborFinset s ∩ K).card) = 3 := by
    have hge : 3 ≤ ∑ s ∈ D, (4 - (G.neighborFinset s ∩ K).card) := by
      calc 3 = ∑ _s ∈ D, (1 : ℕ) := by
            rw [Finset.sum_const, smul_eq_mul, mul_one, hD3]
        _ ≤ ∑ s ∈ D, (4 - (G.neighborFinset s ∩ K).card) :=
            Finset.sum_le_sum (fun s hs => hDn s hs)
    have h0 : 0 ≤ ∑ s ∈ S \ D, (4 - (G.neighborFinset s ∩ K).card) := Nat.zero_le _
    omega
  have hAzK3 : (G.neighborFinset z ∩ K).card = 3 := by omega
  have hzero_rest : ∀ s ∈ S \ D, 4 - (G.neighborFinset s ∩ K).card = 0 := by
    intro s hs
    have hsum0 : ∑ t ∈ S \ D, (4 - (G.neighborFinset t ∩ K).card) = 0 := by omega
    have hle : (4 - (G.neighborFinset s ∩ K).card)
        ≤ ∑ t ∈ S \ D, (4 - (G.neighborFinset t ∩ K).card) :=
      Finset.single_le_sum (f := fun t => 4 - (G.neighborFinset t ∩ K).card)
        (fun t _ => Nat.zero_le _) hs
    omega
  have hDn1 : ∀ s ∈ D, 4 - (G.neighborFinset s ∩ K).card = 1 := by
    intro s hsD
    have hsplit := (Finset.add_sum_erase D
      (fun t => 4 - (G.neighborFinset t ∩ K).card) hsD).symm
    have hcard2 : (D.erase s).card = 2 := by
      rw [Finset.card_erase_of_mem hsD, hD3]
    have hge2 : 2 ≤ ∑ t ∈ D.erase s, (4 - (G.neighborFinset t ∩ K).card) := by
      calc 2 = ∑ _t ∈ D.erase s, (1 : ℕ) := by
            rw [Finset.sum_const, smul_eq_mul, mul_one, hcard2]
        _ ≤ ∑ t ∈ D.erase s, (4 - (G.neighborFinset t ∩ K).card) :=
            Finset.sum_le_sum (fun t ht => hDn t (Finset.mem_of_mem_erase ht))
    have hge := hDn s hsD
    omega
  have hScard1 : (S \ D).card = 1 := by
    have h1 : (S \ D).card = S.card - D.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hDsub]
    omega
  obtain ⟨s0, hs0eq⟩ := Finset.card_eq_one.mp hScard1
  have hs0mem : s0 ∈ S \ D := by rw [hs0eq]; exact Finset.mem_singleton_self s0
  have hs0S : s0 ∈ S := (Finset.mem_sdiff.mp hs0mem).1
  have hAs0 : (G.neighborFinset s0 ∩ K).card = 4 := by
    have h0 := hzero_rest s0 hs0mem
    have hle := hAle s0 hs0S
    omega
  have hBs0 : (G.neighborFinset s0 ∩ tri).card = 0 := hkey s0 hs0S hAs0
  -- (I) final contradiction
  obtain ⟨s1, hs1S, hs1ne⟩ : ∃ s1 ∈ S, s1 ≠ s0 := by
    have h2 : 1 < S.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
    rcases eq_or_ne a s0 with h | h
    · exact ⟨b, hb, fun hb' => hab (h.trans hb'.symm)⟩
    · exact ⟨a, ha, h⟩
  have hs1D : s1 ∈ D := by
    by_contra h
    have hmem : s1 ∈ S \ D := Finset.mem_sdiff.mpr ⟨hs1S, h⟩
    rw [hs0eq, Finset.mem_singleton] at hmem
    exact hs1ne hmem
  have hAs1 : (G.neighborFinset s1 ∩ K).card = 3 := by
    have h1 := hDn1 s1 hs1D
    have h2 := hAle s1 hs1S
    omega
  have hBs1 : (G.neighborFinset s1 ∩ tri).card = 2 := by
    have hd := hdf_add' s1 (by rw [hTm]; exact Or.inl hs1S)
    have h5 : (G.neighborFinset s1 ∩ W).card = 5 := (Finset.mem_filter.mp hs1D).2
    omega
  obtain ⟨v, hvB⟩ : (G.neighborFinset s1 ∩ tri).Nonempty :=
    Finset.card_pos.mp (by omega)
  have hvtri : v ∈ tri := (Finset.mem_inter.mp hvB).2
  have hsv : G.Adj s1 v := (G.mem_neighborFinset s1 v).mp (Finset.mem_inter.mp hvB).1
  have hvpair : v ≠ z ∧ v ∉ S := (hWm v).mp (htriW hvtri)
  have hσv : (G.neighborFinset v ∩ tri).card = 2 := hσ2t v hvtri
  have htauv : (G.neighborFinset v ∩ T).card = 2 := htri_tau v hvtri
  have hfv : f ⟨v, hvpair.1, hvpair.2⟩ = i0 := by
    obtain ⟨h, hfi⟩ := s4w25_fibmem (f := f) (i := i0) (v := v) (by rw [← htridef]; exact hvtri)
    exact hfi
  -- `e_v = 1`
  have hev : ((G.neighborFinset v ∩ tri)
      \ (G.neighborFinset s1 ∩ (Finset.univ \ (S ∪ {z})))).card = 1 := by
    have hWsub : tri ⊆ Finset.univ \ (S ∪ {z}) := by rw [← hW']; exact htriW
    have hvN : G.neighborFinset v ∩ tri = tri.erase v := by
      have hsub : G.neighborFinset v ∩ tri ⊆ tri.erase v := by
        intro z hz
        obtain ⟨hzN, hzt⟩ := Finset.mem_inter.mp hz
        have hzv : z ≠ v := by
          intro h
          rw [h] at hzN
          exact G.loopless.irrefl v ((G.mem_neighborFinset v v).mp hzN)
        exact Finset.mem_erase.mpr ⟨hzv, hzt⟩
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_erase_of_mem hvtri, htri3, hσv]
    have hinter : (G.neighborFinset s1 ∩ (Finset.univ \ (S ∪ {z})))
        ∩ (G.neighborFinset v ∩ tri) = (G.neighborFinset s1 ∩ tri).erase v := by
      rw [hvN]
      ext z
      simp only [Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hzs, _⟩, hzv, hzt⟩
        exact ⟨hzv, hzs, hzt⟩
      · rintro ⟨hzv, hzs, hzt⟩
        exact ⟨⟨hzs, hWsub hzt⟩, hzv, hzt⟩
    have hvmem : v ∈ G.neighborFinset s1 ∩ tri :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s1 v).mpr hsv, hvtri⟩
    rw [Finset.card_sdiff, hinter, Finset.card_erase_of_mem hvmem, hvN,
      Finset.card_erase_of_mem hvtri, htri3, hBs1]
  -- every `x ∈ T \ {s0, s1}` is missed by `v`
  have hv_miss : ∀ x ∈ T, x ≠ s0 → x ≠ s1 → ¬ G.Adj v x := by
    intro x hxT hx0 hx1
    have hAx : (G.neighborFinset x ∩ K).card = 3 := by
      by_cases hxz : x = z
      · rw [hxz]; exact hAzK3
      · have hxS : x ∈ S := by
          rcases (hTm x).mp hxT with h | h
          · exact h
          · exact absurd h hxz
        have hxD : x ∈ D := by
          by_contra h
          have hmem : x ∈ S \ D := Finset.mem_sdiff.mpr ⟨hxS, h⟩
          rw [hs0eq, Finset.mem_singleton] at hmem
          exact hx0 hmem
        have h1 := hDn1 x hxD
        have h2 := hAle x hxS
        omega
    obtain ⟨u, huK, hux⟩ : ∃ u ∈ K, ¬ G.Adj u x := by
      by_contra hall
      push_neg at hall
      have hsub : K ⊆ G.neighborFinset x ∩ K := by
        intro z hz
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x z).mpr (hall z hz).symm, hz⟩
      have hc := Finset.card_le_card hsub
      rw [hKcard] at hc
      omega
    have huT : (G.neighborFinset u ∩ T).card = 4 := hKtau4 u huK
    have huTsub : G.neighborFinset u ∩ T ⊆ T.erase x := by
      intro z hz
      obtain ⟨hzN, hzT⟩ := Finset.mem_inter.mp hz
      have hzx : z ≠ x := by
        intro h
        rw [h] at hzN
        exact hux ((G.mem_neighborFinset u x).mp hzN)
      exact Finset.mem_erase.mpr ⟨hzx, hzT⟩
    have huTeq : G.neighborFinset u ∩ T = T.erase x := by
      refine Finset.eq_of_subset_of_card_le huTsub ?_
      rw [Finset.card_erase_of_mem hxT, hTcard, huT]
    have hus1 : G.Adj u s1 := by
      have hmem : s1 ∈ G.neighborFinset u ∩ T := by
        rw [huTeq]
        exact Finset.mem_erase.mpr ⟨Ne.symm hx1, (hTm s1).mpr (Or.inl hs1S)⟩
      exact (G.mem_neighborFinset u s1).mp (Finset.mem_inter.mp hmem).1
    have huW : u ∈ W := (Finset.mem_sdiff.mp huK).1
    have hupair : u ≠ z ∧ u ∉ S := (hWm u).mp huW
    have hfu_ne : f ⟨u, hupair.1, hupair.2⟩ ≠ i0 := by
      intro h
      apply (Finset.mem_sdiff.mp huK).2
      rw [htridef, ← h]
      simp only [delZ_s4_cutFiber, Finset.mem_filter]
      exact ⟨Finset.mem_univ u, ⟨hupair.1, hupair.2⟩, trivial⟩
    have hfibne : f ⟨u, hupair.1, hupair.2⟩ ≠ f ⟨v, hvpair.1, hvpair.2⟩ := by
      rw [hfv]; exact hfu_ne
    have hform := s4w19_noStar3_S_formula_le G z S hzS f hno hno3 s1 hs1S u hupair.1 hupair.2
      hus1.symm v hvpair.1 hvpair.2 hsv hfibne
    have heu : ((G.neighborFinset u ∩ delZ_s4_cutFiber z S f (f ⟨u, hupair.1, hupair.2⟩))
        \ (G.neighborFinset s1 ∩ (Finset.univ \ (S ∪ {z})))).card = 0 := by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hsingle _ hfu_ne)
      have hmem : u ∈ delZ_s4_cutFiber z S f (f ⟨u, hupair.1, hupair.2⟩) := by
        simp only [delZ_s4_cutFiber, Finset.mem_filter]
        exact ⟨Finset.mem_univ u, ⟨hupair.1, hupair.2⟩, trivial⟩
      have hmem' : u ∈ ({a} : Finset V) := by rw [← ha]; exact hmem
      rw [Finset.mem_singleton] at hmem'
      have hempty : G.neighborFinset u ∩ delZ_s4_cutFiber z S f (f ⟨u, hupair.1, hupair.2⟩)
          = ∅ := by
        rw [ha, hmem', Finset.eq_empty_iff_forall_notMem]
        intro z hz
        obtain ⟨hzN, hzF⟩ := Finset.mem_inter.mp hz
        rw [Finset.mem_singleton] at hzF
        rw [hzF] at hzN
        exact G.loopless.irrefl a ((G.mem_neighborFinset a a).mp hzN)
      rw [hempty]; simp
    set U : Finset V := (G.neighborFinset s1 ∩ (S ∪ {z})) ∪ (G.neighborFinset u ∩ (S ∪ {z}))
      ∪ (G.neighborFinset v ∩ (S ∪ {z})) with hUdef
    have hUsub : U ⊆ T := by
      intro z hz
      simp only [hUdef, Finset.mem_union] at hz
      rcases hz with (h | h) | h
      · exact (Finset.mem_inter.mp h).2
      · exact (Finset.mem_inter.mp h).2
      · exact (Finset.mem_inter.mp h).2
    have hU4 : 4 ≤ U.card := by
      have hsub : G.neighborFinset u ∩ (S ∪ {z}) ⊆ U := by
        intro z hz
        exact Finset.mem_union_left _ (Finset.mem_union_right _ hz)
      have h4 : 4 ≤ (G.neighborFinset u ∩ (S ∪ {z})).card := by
        rw [← hTdef]; exact le_of_eq huT.symm
      exact le_trans h4 (Finset.card_le_card hsub)
    have hUform : U.card + (G.neighborFinset s1 ∩ (Finset.univ \ (S ∪ {z}))).card
        + ((G.neighborFinset u ∩ delZ_s4_cutFiber z S f (f ⟨u, hupair.1, hupair.2⟩))
            \ (G.neighborFinset s1 ∩ (Finset.univ \ (S ∪ {z})))).card
        + ((G.neighborFinset v ∩ delZ_s4_cutFiber z S f (f ⟨v, hvpair.1, hvpair.2⟩))
            \ (G.neighborFinset s1 ∩ (Finset.univ \ (S ∪ {z})))).card ≤ 10 := hform
    have hd5 : (G.neighborFinset s1 ∩ (Finset.univ \ (S ∪ {z}))).card = 5 := by
      rw [← hW']; exact (Finset.mem_filter.mp hs1D).2
    have hT4' : ((G.neighborFinset v ∩ delZ_s4_cutFiber z S f (f ⟨v, hvpair.1, hvpair.2⟩))
        \ (G.neighborFinset s1 ∩ (Finset.univ \ (S ∪ {z})))).card = 1 := by
      rw [hfv]
      rw [← htridef]
      exact hev
    rw [hd5, heu, hT4'] at hUform
    have hUcard : U.card = 4 := by omega
    have hxTU : x ∈ T \ U := by
      have hcard1 : (T \ U).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_comm, Finset.inter_eq_right.mpr hUsub, hTcard,
          hUcard]
      have hsub : T \ U ⊆ {x} := by
        intro w hw
        obtain ⟨hwT, hwU⟩ := Finset.mem_sdiff.mp hw
        rw [Finset.mem_singleton]
        by_contra hwx
        have hwNu : w ∈ G.neighborFinset u ∩ T := by
          rw [huTeq]
          exact Finset.mem_erase.mpr ⟨hwx, hwT⟩
        refine hwU ?_
        have hwNu' : w ∈ G.neighborFinset u ∩ (S ∪ {z}) := by
          rw [← hTdef]; exact hwNu
        exact Finset.mem_union_left _ (Finset.mem_union_right _ hwNu')
      have hne : (T \ U).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨w, hw⟩ := hne
      have hwx : w = x := Finset.mem_singleton.mp (hsub hw)
      rw [← hwx]; exact hw
    have hxNotU : x ∉ U := (Finset.mem_sdiff.mp hxTU).2
    have hxT' : x ∈ S ∪ {z} := by rw [hTdef] at hxT; exact hxT
    have hxNv : x ∉ G.neighborFinset v := by
      intro h
      apply hxNotU
      have hmem : x ∈ G.neighborFinset v ∩ (S ∪ {z}) :=
        Finset.mem_inter.mpr ⟨h, hxT'⟩
      exact Finset.mem_union_right _ hmem
    intro hvx
    exact hxNv ((G.mem_neighborFinset v x).mpr hvx)
  -- `v` is not adjacent to `s0` either
  have hv_s0 : ¬ G.Adj v s0 := by
    intro h
    have hmem : v ∈ G.neighborFinset s0 ∩ tri :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr h.symm, hvtri⟩
    have hc : 0 < (G.neighborFinset s0 ∩ tri).card := Finset.card_pos.mpr ⟨v, hmem⟩
    omega
  have hsub : G.neighborFinset v ∩ T ⊆ {s1} := by
    intro z hz
    obtain ⟨hzN, hzT⟩ := Finset.mem_inter.mp hz
    have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp hzN
    rw [Finset.mem_singleton]
    by_contra hzne
    rcases eq_or_ne z s0 with h | h
    · exact hv_s0 (h ▸ hvz)
    · exact hv_miss z hzT h hzne hvz
  have hle1 : (G.neighborFinset v ∩ T).card ≤ 1 := by
    calc (G.neighborFinset v ∩ T).card ≤ ({s1} : Finset V).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton s1
  omega

/-- **¬ S4W19NoStar3 G at 
 = 12, |S| = 4**, with L1/L2 as socket-level inputs. -/
theorem s4w25_noStar3_false_n12_k4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hL1w : ∀ (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
      (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      Fintype.card V = 12 → S4W19NoStar3 G →
      ∀ w : V, w ≠ z → w ∉ S → G.degree w = 4)
    (hL1z : ∀ (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
      (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      Fintype.card V = 12 → S4W19NoStar3 G →
      (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card = 3)
    (hL2 : ∀ (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
      (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      Fintype.card V = 12 → S4W19NoStar3 G →
      ∀ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 5) :
    ∀ (S : Finset V), z ∉ S → S.card = 4 →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      Fintype.card V = 12 → ¬ S4W19NoStar3 G := by
  intro S hzS hS4 f hf hno hr hno3
  exact s4w25_contra_of_struct G z hrest S hzS hS4 f hf hno hr hno3
    (hL1w S hzS hS4 f hf hno hr hno3) (hL1z S hzS hS4 f hf hno hr hno3)
    (hL2 S hzS hS4 f hf hno hr hno3)

/-- **hstar3 conclusion for every 
 = 12, |S| = 4 socket instance** (the 3-star witness
of s4w18_socket_of_hstar3): ∃ u v w, u ~ v ∧ u ~ w ∧ v ≠ w ∧ |N[{u,v,w}]| >= 11. -/
theorem s4w25_hstar3_n12_k4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hL1w : ∀ (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
      (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      Fintype.card V = 12 → S4W19NoStar3 G →
      ∀ w : V, w ≠ z → w ∉ S → G.degree w = 4)
    (hL1z : ∀ (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
      (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      Fintype.card V = 12 → S4W19NoStar3 G →
      (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card = 3)
    (hL2 : ∀ (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
      (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      Fintype.card V = 12 → S4W19NoStar3 G →
      ∀ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 5) :
    ∀ (S : Finset V), z ∉ S → S.card = 4 →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V = 12 →
      ∃ (u v w : V), G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
        11 ≤ ((insert u (insert v ({w} : Finset V))).biUnion
          (fun x => closedN G x)).card := by
  intro S hzS hS4 f hf hno _hT hr
  have hns := s4w25_noStar3_false_n12_k4 G z hrest hL1w hL1z hL2 S hzS hS4 f hf hno hr
  unfold S4W19NoStar3 at hns
  push_neg at hns
  obtain ⟨u, v, w, huv, huw, hvw, hgt⟩ := hns
  exact ⟨u, v, w, huv, huw, hvw, by omega⟩

/-- **L2 must fail, and it fails at the maximum**: under L1 + S4W19NoStar3 G some
s ∈ S has |N_W(s)| = 6 exactly (combining the reduction with s4w24_d_le6). -/
theorem s4w25_exists_d_eq6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12)
    (hno3 : S4W19NoStar3 G)
    (hL1w : ∀ w : V, w ≠ z → w ∉ S → G.degree w = 4)
    (hL1z : (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card = 3) :
    ∃ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card = 6 := by
  by_contra h
  push_neg at h
  refine s4w25_contra_of_struct G z hrest S hzS hS4 f hf hno hr hno3 hL1w hL1z ?_
  intro s hs
  have hle6 := s4w24_d_le6 G z hrest S hzS hS4 f hf hno hr hno3 s hs
  have hne6 : (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card ≠ 6 := h s hs
  omega

/-- **L1 must fail**: under L2 + S4W19NoStar3 G, |N_W(z)| ≠ 3 (given deg w = 4 on
W).  Contrapositive form of the reduction, isolating the d_z half of L1. -/
theorem s4w25_L1z_ne3_of_ns (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12)
    (hno3 : S4W19NoStar3 G)
    (hL1w : ∀ w : V, w ≠ z → w ∉ S → G.degree w = 4)
    (hL2 : ∀ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 5) :
    (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card ≠ 3 := by
  intro h3
  exact s4w25_contra_of_struct G z hrest S hzS hS4 f hf hno hr hno3 hL1w h3 hL2

#check @WOWII190.s4w25_contra_of_struct
#print axioms WOWII190.s4w25_contra_of_struct

#check @WOWII190.s4w25_noStar3_false_n12_k4
#print axioms WOWII190.s4w25_noStar3_false_n12_k4

#check @WOWII190.s4w25_hstar3_n12_k4
#print axioms WOWII190.s4w25_hstar3_n12_k4

#check @WOWII190.s4w25_exists_d_eq6
#print axioms WOWII190.s4w25_exists_d_eq6

#check @WOWII190.s4w25_L1z_ne3_of_ns
#print axioms WOWII190.s4w25_L1z_ne3_of_ns

end WOWII190
