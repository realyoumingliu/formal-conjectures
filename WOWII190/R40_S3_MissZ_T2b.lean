import WOWII190.R40_S3_MissZ_T2

/-!
# `R40_S3_MissZ_T2b.lean` — the `(2,4)` component case of the `n = 9` miss-Z socket

In the branch `t = 2` of the `n = 9` miss-Z socket, `G - {a, b}` has two components
`K₁` (size `2`) and `K₂` (size `4`) besides the isolated vertex `z`.  This file:

* proves `|F ∩ K₂| ≤ 1` where `F = {v ∈ K₂ : v ≁ a ∧ v ≁ b}` by feeding the
  `K₄`-pattern traceability witness `isTraceable_of_pattern` into `¬ IsTraceable G`;
* produces a common neighbour `v ∈ K₂` of `a, b` adjacent to the unique `F`-vertex
  (when `F = {w}`), again by a `isTraceable_of_pattern` contradiction;
* assembles a `MissZCds` certificate `D = {a, b, v}` for the `(2,4)` case.

0 `sorry`, 0 custom axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two distinct vertices of a `2`-element `compOf` are adjacent. -/
private lemma adj_of_compOf_card_two {G : SimpleGraph V} {C : Finset V} {x y : V}
    (hy : y ∈ compOf G C x) (hcard : (compOf G C x).card = 2) (hne : y ≠ x) :
    G.Adj x y := by
  classical
  obtain ⟨p0, hp0⟩ := (Finset.mem_filter.mp hy).2
  have hxC : x ∈ C := hp0 x (SimpleGraph.Walk.start_mem_support p0)
  have hx : x ∈ compOf G C x :=
    Finset.mem_filter.mpr ⟨hxC, reachIn_refl hxC⟩
  have hKeq : compOf G C x = {x, y} := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot
      push Not at hnot
      -- `K` has at most two elements, contradiction with `x, y, w`
      have hsub : ({x, y, w} : Finset V) ⊆ compOf G C x := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact hx
        · exact hy
        · exact hw
      have hxy : x ≠ y := Ne.symm hne
      have hxw : x ≠ w := Ne.symm hnot.left
      have hyw : y ≠ w := Ne.symm hnot.right
      have hcard3 : ({x, y, w} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxw]),
          Finset.card_insert_of_notMem (by simp [hyw]), Finset.card_singleton]
      have := Finset.card_le_card hsub
      omega
    · rw [hcard, Finset.card_pair]
      intro h
      exact hne h.symm
  have hreach : ReachIn G C x y := (Finset.mem_filter.mp hy).2
  obtain ⟨p, hp⟩ := hreach
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ w _ hadj rest =>
    have hwC : w ∈ C := hp w (by simp)
    have hreachw : ReachIn G C x w := by
      refine ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, ?_⟩
      intro t ht
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact (Finset.mem_filter.mp hx).1
      · exact hwC
    have hwK : w ∈ compOf G C x := Finset.mem_filter.mpr ⟨hwC, hreachw⟩
    have hwx : w ≠ x := hadj.ne.symm
    have hwmem : w ∈ ({x, y} : Finset V) := by rw [← hKeq]; exact hwK
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwmem
    rcases hwmem with hwx' | hwy
    · exact absurd hwx' hwx
    · rw [hwy] at hadj
      exact hadj

/-- Every vertex of a `4`-element component lacking `a`- and `b`-neighbours is
universal in that component. -/
private lemma universal_in_four_of_F {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b z x w : V}
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hxC : x ∈ Finset.univ \ ({a, b} : Finset V))
    (hxz : ¬ ReachIn G (Finset.univ \ ({a, b} : Finset V)) x z)
    (hK4 : (compOf G (Finset.univ \ ({a, b} : Finset V)) x).card = 4)
    (hwK : w ∈ compOf G (Finset.univ \ ({a, b} : Finset V)) x)
    (hwa : ¬ G.Adj w a) (hwb : ¬ G.Adj w b) :
    ∀ y ∈ compOf G (Finset.univ \ ({a, b} : Finset V)) x, y ≠ w → G.Adj w y := by
  classical
  set C : Finset V := Finset.univ \ ({a, b} : Finset V) with hCdef
  set K : Finset V := compOf G C x with hKdef
  have hNsub : G.neighborFinset w ⊆ K.erase w := by
    intro t ht
    have hadj : G.Adj w t := (G.mem_neighborFinset w t).mp ht
    have htw : t ≠ w := hadj.ne.symm
    refine Finset.mem_erase.mpr ⟨htw, ?_⟩
    rcases compOf_delZ_neighbor_sub hwK hadj with h | h | h
    · exact h
    · exact absurd (h ▸ hadj) hwa
    · exact absurd (h ▸ hadj) hwb
  have hw_deg : 3 ≤ G.degree w := by
    have hwz : w ≠ z := by
      intro h
      exact hxz (h ▸ (Finset.mem_filter.mp hwK).2)
    exact hrest w hwz
  have hcard_erase : (K.erase w).card = 3 := by
    rw [Finset.card_erase_of_mem hwK, hKdef, hK4]
  have hcardN : 3 ≤ (G.neighborFinset w).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hw_deg
  have heq : G.neighborFinset w = K.erase w := by
    apply Finset.eq_of_subset_of_card_le hNsub
    rw [hcard_erase]; omega
  intro y hy hyw
  have hy' : y ∈ K.erase w := Finset.mem_erase.mpr ⟨hyw, hy⟩
  rw [← heq] at hy'
  exact (G.mem_neighborFinset w y).mp hy'

/-- **No two `F`-vertices in the `4`-component**: otherwise the `K₄`-pattern
`z-a-x-y-b-p-u₁-u₂-q` is a spanning path. -/
theorem not_two_F_in_four {G : SimpleGraph V} [DecidableRel G.Adj]
    {z a b x1 x2 : V}
    (hcard : Fintype.card V = 9)
    (h2a : ∀ u : V, IsConnectedSet G (Finset.univ.erase u))
    (hza : G.Adj z a) (hzb : G.Adj z b)
    (hzN : ∀ w : V, G.Adj z w → w = a ∨ w = b)
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hntr : ¬ IsTraceable G)
    (hx1C : x1 ∈ Finset.univ \ ({a, b} : Finset V))
    (hx1z : ¬ ReachIn G (Finset.univ \ ({a, b} : Finset V)) x1 z)
    (hx2C : x2 ∈ Finset.univ \ ({a, b} : Finset V))
    (hx2z : ¬ ReachIn G (Finset.univ \ ({a, b} : Finset V)) x2 z)
    (hK1card : (compOf G (Finset.univ \ ({a, b} : Finset V)) x1).card = 2)
    (hK2card : (compOf G (Finset.univ \ ({a, b} : Finset V)) x2).card = 4)
    (hdisj : Disjoint (compOf G (Finset.univ \ ({a, b} : Finset V)) x1)
      (compOf G (Finset.univ \ ({a, b} : Finset V)) x2))
    (hcov : ∀ v ∈ Finset.univ \ ({a, b} : Finset V),
      v = z ∨ v ∈ compOf G (Finset.univ \ ({a, b} : Finset V)) x1 ∨
        v ∈ compOf G (Finset.univ \ ({a, b} : Finset V)) x2) :
    ((compOf G (Finset.univ \ ({a, b} : Finset V)) x2).filter
      (fun v => ¬ G.Adj v a ∧ ¬ G.Adj v b)).card ≤ 1 := by
  classical
  set C : Finset V := Finset.univ \ ({a, b} : Finset V) with hCdef
  set K1 : Finset V := compOf G C x1 with hK1def
  set K2 : Finset V := compOf G C x2 with hK2def
  set F2 : Finset V := K2.filter (fun v => ¬ G.Adj v a ∧ ¬ G.Adj v b) with hF2def
  by_contra hle
  push Not at hle
  obtain ⟨u1, hu1F, u2, hu2F, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < F2.card)
  have hu1K : u1 ∈ K2 := (Finset.mem_filter.mp hu1F).1
  have hu2K : u2 ∈ K2 := (Finset.mem_filter.mp hu2F).1
  have hu1F' : ¬ G.Adj u1 a ∧ ¬ G.Adj u1 b := (Finset.mem_filter.mp hu1F).2
  have hu2F' : ¬ G.Adj u2 a ∧ ¬ G.Adj u2 b := (Finset.mem_filter.mp hu2F).2
  -- pair adjacency in `K1`
  obtain ⟨xA, xB, hABne, hK1eq⟩ := Finset.card_eq_two.mp hK1card
  have hxA_K1 : xA ∈ K1 := by rw [hK1eq]; simp
  have hxB_K1 : xB ∈ K1 := by rw [hK1eq]; simp
  have hpair1 := compOf_delZ_pair_adj_ab (G := G) (a := a) (b := b) (z := z) (x := x1)
    hrest hx1C hx1z hK1card
  have hxA_a : G.Adj xA a := (hpair1 xA hxA_K1).1
  have hxB_b : G.Adj xB b := (hpair1 xB hxB_K1).2
  have hcompA_eq : compOf G C xA = K1 :=
    (compOf_eq_of_reachIn (Finset.mem_filter.mp hxA_K1).2).symm
  have hcompA_B : xB ∈ compOf G C xA := by rw [hcompA_eq]; exact hxB_K1
  have hcardA : (compOf G C xA).card = 2 := by rw [hcompA_eq]; exact hK1card
  have hAB_adj : G.Adj xA xB :=
    adj_of_compOf_card_two hcompA_B hcardA (Ne.symm hABne)
  -- universal `F`-vertices in `K2`
  have hu1_univ : ∀ y ∈ K2, y ≠ u1 → G.Adj u1 y :=
    universal_in_four_of_F (a := a) (b := b) (z := z) (x := x2) (w := u1)
      hrest hx2C hx2z hK2card hu1K hu1F'.1 hu1F'.2
  have hu2_univ : ∀ y ∈ K2, y ≠ u2 → G.Adj u2 y :=
    universal_in_four_of_F (a := a) (b := b) (z := z) (x := x2) (w := u2)
      hrest hx2C hx2z hK2card hu2K hu2F'.1 hu2F'.2
  -- a `b`-neighbour in `K2`
  obtain ⟨p, hpK, hpb⟩ :=
    compOf_delZ_hits_b h2a hza hzb hzN hx2C hx2z
  have hpu1 : p ≠ u1 := by
    intro h; rw [h] at hpb; exact hu1F'.2 hpb
  have hpu2 : p ≠ u2 := by
    intro h; rw [h] at hpb; exact hu2F'.2 hpb
  -- the fourth vertex `q` of `K2`
  have hK2e1 : (K2.erase p).card = 3 := by
    rw [Finset.card_erase_of_mem hpK, hK2card]
  have hu1_mem : u1 ∈ K2.erase p := Finset.mem_erase.mpr ⟨Ne.symm hpu1, hu1K⟩
  have hK2e2 : ((K2.erase p).erase u1).card = 2 := by
    rw [Finset.card_erase_of_mem hu1_mem, hK2e1]
  have hu2_mem : u2 ∈ (K2.erase p).erase u1 :=
    Finset.mem_erase.mpr ⟨hu12.symm, Finset.mem_erase.mpr ⟨Ne.symm hpu2, hu2K⟩⟩
  have hK2e3 : (((K2.erase p).erase u1).erase u2).card = 1 := by
    rw [Finset.card_erase_of_mem hu2_mem, hK2e2]
  obtain ⟨q, hqeq⟩ := Finset.card_eq_one.mp hK2e3
  have hq_mem : q ∈ (((K2.erase p).erase u1).erase u2) := by rw [hqeq]; simp
  have hqK : q ∈ K2 := by
    rcases Finset.mem_erase.mp hq_mem with ⟨hq_u2, hq_in1⟩
    rcases Finset.mem_erase.mp hq_in1 with ⟨hq_u1, hq_in2⟩
    rcases Finset.mem_erase.mp hq_in2 with ⟨hq_p, hqK⟩
    exact hqK
  have hq_u2 : q ≠ u2 := (Finset.mem_erase.mp hq_mem).1
  have hq_u1 : q ≠ u1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq_mem).2).1
  have hq_p : q ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hq_mem).2).2).1
  -- pattern chain
  have hax : G.Adj a xA := hxA_a.symm
  have hbp : G.Adj b p := hpb.symm
  have hpu1_adj : G.Adj p u1 := (hu1_univ p hpK hpu1).symm
  have hu1u2_adj : G.Adj u1 u2 := hu1_univ u2 hu2K (Ne.symm hu12)
  have hu2q_adj : G.Adj u2 q := hu2_univ q hqK hq_u2
  have huniv : ∀ v : V, v = z ∨ v = a ∨ v = b ∨ v = xA ∨ v = xB ∨ v = p ∨ v = u1 ∨
      v = u2 ∨ v = q := by
    intro v
    by_cases hvz : v = z
    · exact Or.inl hvz
    by_cases hva : v = a
    · exact Or.inr (Or.inl hva)
    by_cases hvb : v = b
    · exact Or.inr (Or.inr (Or.inl hvb))
    have hvC : v ∈ C := by
      rw [hCdef, Finset.mem_sdiff]
      exact ⟨Finset.mem_univ v, by simp [hva, hvb]⟩
    rcases hcov v hvC with hz | hK1 | hK2
    · exact absurd hz hvz
    · have hv' : v ∈ ({xA, xB} : Finset V) := by
        have := hK1; rw [hK1eq] at this; exact this
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
      rcases hv' with rfl | rfl
      · simp
      · simp
    · by_cases hvp : v = p
      · rw [hvp]; simp
      by_cases hvu1 : v = u1
      · rw [hvu1]; simp
      by_cases hvu2 : v = u2
      · rw [hvu2]; simp
      have hvin : v ∈ (((K2.erase p).erase u1).erase u2) :=
        Finset.mem_erase.mpr ⟨hvu2, Finset.mem_erase.mpr ⟨hvu1,
          Finset.mem_erase.mpr ⟨hvp, hK2⟩⟩⟩
      rw [hqeq] at hvin
      have hvq : v = q := by simpa using hvin
      rw [hvq]; simp
  exact hntr (isTraceable_of_pattern hcard huniv hza hax hAB_adj hxB_b hbp hpu1_adj
    hu1u2_adj hu2q_adj)

/-- A triple `{a, b, v}` with `v` adjacent to both `a` and `b` is connected. -/
private lemma isConnectedSet_triple_of_adj {G : SimpleGraph V} {a b v : V}
    (hva : G.Adj v a) (hvb : G.Adj v b) :
    IsConnectedSet G ({a, b, v} : Finset V) := by
  classical
  set D : Finset V := {a, b, v} with hDdef
  have hvaD : G.Adj a v := hva.symm
  have hvbD : G.Adj b v := hvb.symm
  have hto : ∀ x ∈ D, ReachIn G D x v := by
    intro x hx
    simp only [hDdef, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · -- `a` to `v`
      refine ⟨SimpleGraph.Walk.cons hvaD SimpleGraph.Walk.nil, ?_⟩
      intro t ht
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> simp [hDdef]
    · refine ⟨SimpleGraph.Walk.cons hvbD SimpleGraph.Walk.nil, ?_⟩
      intro t ht
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> simp [hDdef]
    · exact reachIn_refl (by simp [hDdef])
  refine ⟨⟨v, by simp [hDdef]⟩, ?_⟩
  intro x hx y hy
  exact reachIn_trans (hto x hx) (reachIn_symm (hto y hy))

/-- **The `(2,4)` case of the `n = 9` miss-Z socket**: if `G - {a,b}` has components
`{z}`, `K₁` (size `2`) and `K₂` (size `4`), then `{a, b, v}` is a `MissZCds` for an
appropriate `v`. -/
theorem missZ_cds_of_two_four {G : SimpleGraph V} [DecidableRel G.Adj]
    {z a b x1 x2 : V}
    (hcard : Fintype.card V = 9)
    (h2a : ∀ u : V, IsConnectedSet G (Finset.univ.erase u))
    (hza : G.Adj z a) (hzb : G.Adj z b)
    (hzN : ∀ w : V, G.Adj z w → w = a ∨ w = b)
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hntr : ¬ IsTraceable G)
    (hab : a ≠ b)
    (hx1C : x1 ∈ Finset.univ \ ({a, b} : Finset V))
    (hx1z : ¬ ReachIn G (Finset.univ \ ({a, b} : Finset V)) x1 z)
    (hx2C : x2 ∈ Finset.univ \ ({a, b} : Finset V))
    (hx2z : ¬ ReachIn G (Finset.univ \ ({a, b} : Finset V)) x2 z)
    (hK1card : (compOf G (Finset.univ \ ({a, b} : Finset V)) x1).card = 2)
    (hK2card : (compOf G (Finset.univ \ ({a, b} : Finset V)) x2).card = 4)
    (hdisj : Disjoint (compOf G (Finset.univ \ ({a, b} : Finset V)) x1)
      (compOf G (Finset.univ \ ({a, b} : Finset V)) x2))
    (hcov : ∀ v ∈ Finset.univ \ ({a, b} : Finset V),
      v = z ∨ v ∈ compOf G (Finset.univ \ ({a, b} : Finset V)) x1 ∨
        v ∈ compOf G (Finset.univ \ ({a, b} : Finset V)) x2) :
    ∃ D : Finset V, MissZCds G z D := by
  classical
  set C : Finset V := Finset.univ \ ({a, b} : Finset V) with hCdef
  set K1 : Finset V := compOf G C x1 with hK1def
  set K2 : Finset V := compOf G C x2 with hK2def
  set F2 : Finset V := K2.filter (fun v => ¬ G.Adj v a ∧ ¬ G.Adj v b) with hF2def
  obtain ⟨xA, xB, hABne, hK1eq⟩ := Finset.card_eq_two.mp hK1card
  have hxA_K1 : xA ∈ K1 := by rw [hK1eq]; simp
  have hxB_K1 : xB ∈ K1 := by rw [hK1eq]; simp
  have hxA_C : xA ∈ C := (Finset.mem_filter.mp hxA_K1).1
  have hxA_ne_ab : xA ≠ a ∧ xA ≠ b := by
    rw [hCdef, Finset.mem_sdiff] at hxA_C
    simpa using hxA_C.2
  have hpair1 := compOf_delZ_pair_adj_ab (G := G) (a := a) (b := b) (z := z) (x := x1)
    hrest hx1C hx1z hK1card
  have hxA_a : G.Adj xA a := (hpair1 xA hxA_K1).1
  have hxA_b : G.Adj xA b := (hpair1 xA hxA_K1).2
  have hz_not_a : z ≠ a := G.ne_of_adj hza
  have hz_not_b : z ≠ b := G.ne_of_adj hzb
  have hz_not_K1 : z ∉ K1 := by
    intro hzK
    exact hx1z (Finset.mem_filter.mp hzK).2
  have hz_not_K2 : z ∉ K2 := by
    intro hzK
    exact hx2z (Finset.mem_filter.mp hzK).2
  have hFle := not_two_F_in_four (G := G) (z := z) (a := a) (b := b) (x1 := x1) (x2 := x2)
    hcard h2a hza hzb hzN hrest hntr hx1C hx1z hx2C hx2z hK1card hK2card hdisj hcov
  have hAB_adj : G.Adj xA xB := by
    have hcompA_eq : compOf G C xA = K1 :=
      (compOf_eq_of_reachIn (Finset.mem_filter.mp hxA_K1).2).symm
    exact adj_of_compOf_card_two (by rw [hcompA_eq]; exact hxB_K1)
      (by rw [hcompA_eq]; exact hK1card) (Ne.symm hABne)
  -- helper to finish with `D = {a, b, v}`
  have finish : ∀ v : V, v ∈ C → v ≠ z → G.Adj v a → G.Adj v b →
      (∀ w0 ∈ K2, w0 ∈ F2 → G.Adj w0 v) → ∃ D : Finset V, MissZCds G z D := by
    intro v hvC hvz hva hvb hdomF
    refine ⟨{a, b, v}, ?_, ?_, ?_, ?_, ?_⟩
    · -- `z ∉ D`
      intro hzD
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzD
      rcases hzD with h | h | h
      · exact hz_not_a h
      · exact hz_not_b h
      · exact hvz h.symm
    · exact isConnectedSet_triple_of_adj hva hvb
    · -- domination off `z`
      intro w0 hw0z
      by_cases hwa : w0 = a
      · exact ⟨a, by simp, Or.inl hwa⟩
      by_cases hwb : w0 = b
      · exact ⟨b, by simp, Or.inl hwb⟩
      have hw0C : w0 ∈ C := by
        rw [hCdef, Finset.mem_sdiff]
        exact ⟨Finset.mem_univ w0, by simp [hwa, hwb]⟩
      rcases hcov w0 hw0C with hz | hK1 | hK2
      · exact absurd hz hw0z
      · exact ⟨a, by simp, Or.inr ((hpair1 w0 hK1).1)⟩
      · by_cases hw0F : w0 ∈ F2
        · exact ⟨v, by simp, Or.inr (hdomF w0 hK2 hw0F)⟩
        · by_cases h0a : G.Adj w0 a
          · exact ⟨a, by simp, Or.inr h0a⟩
          · have h0b : G.Adj w0 b := by
              by_contra h0b
              exact hw0F (Finset.mem_filter.mpr ⟨hK2, ⟨h0a, h0b⟩⟩)
            exact ⟨b, by simp, Or.inr h0b⟩
    · exact ⟨a, by simp, hza.symm⟩
    · -- cardinality
      have hv_ne_ab : v ≠ a ∧ v ≠ b := by
        have h := hvC
        rw [hCdef, Finset.mem_sdiff] at h
        simpa using h.2
      have hcardD : ({a, b, v} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, Ne.symm hv_ne_ab.1]),
          Finset.card_insert_of_notMem (by simp [Ne.symm hv_ne_ab.2]),
          Finset.card_singleton]
      omega
  by_cases hF0 : F2 = ∅
  · -- `F = ∅`: use the `K₁`-vertex `xA` (adjacent to both `a` and `b`)
    have hxzA : xA ≠ z := by
      intro h
      exact hz_not_K1 (h ▸ hxA_K1)
    refine finish xA hxA_C hxzA hxA_a hxA_b ?_
    intro w0 hw0K hw0F
    rw [hF0] at hw0F
    exact absurd hw0F (Finset.notMem_empty w0)
  · -- `F = {w}`: find a common neighbour `v ∈ K₂`
    have hFpos : 0 < F2.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hF0)
    have hFle2 : F2.card ≤ 1 := by rw [hF2def]; exact hFle
    have hFcard1 : F2.card = 1 := by omega
    obtain ⟨w, hFeq⟩ := Finset.card_eq_one.mp hFcard1
    have hwF : w ∈ F2 := by rw [hFeq]; simp
    have hwK : w ∈ K2 := (Finset.mem_filter.mp hwF).1
    have hwF' : ¬ G.Adj w a ∧ ¬ G.Adj w b := (Finset.mem_filter.mp hwF).2
    have hw_univ : ∀ y ∈ K2, y ≠ w → G.Adj w y :=
      universal_in_four_of_F (a := a) (b := b) (z := z) (x := x2) (w := w)
        hrest hx2C hx2z hK2card hwK hwF'.1 hwF'.2
    -- a `b`-neighbour `p ∈ K₂`
    obtain ⟨p, hpK, hpb⟩ := compOf_delZ_hits_b h2a hza hzb hzN hx2C hx2z
    have hp_ne_w : p ≠ w := by
      intro h; rw [h] at hpb; exact hwF'.2 hpb
    have hex_common : ∃ v, v ∈ K2 ∧ v ≠ w ∧ G.Adj v a ∧ G.Adj v b := by
      by_contra hno
      -- `p` is not adjacent to `a`
      have hp_not_a : ¬ G.Adj p a := by
        intro hpa
        exact hno ⟨p, hpK, hp_ne_w, hpa, hpb⟩
      -- `p` has an internal neighbour `t ≠ w`
      have hex_t : ∃ t, t ∈ K2 ∧ t ≠ p ∧ t ≠ w ∧ G.Adj p t := by
        by_contra hno2
        have hNsub : G.neighborFinset p ⊆ ({b, w} : Finset V) := by
          intro y hy
          have hadj : G.Adj p y := (G.mem_neighborFinset p y).mp hy
          rcases compOf_delZ_neighbor_sub hpK hadj with hyK | hya | hyb
          · have hyp : y ≠ p := hadj.ne.symm
            by_cases hyw : y = w
            · simp [hyw]
            · exfalso
              exact hno2 ⟨y, hyK, hyp, hyw, hadj⟩
          · exact absurd (hya ▸ hadj) hp_not_a
          · simp [hyb]
        have hp_ne_z : p ≠ z := by
          intro hz
          exact hz_not_K2 (hz ▸ hpK)
        have hpdeg : 3 ≤ G.degree p := hrest p hp_ne_z
        have hNcard : (G.neighborFinset p).card ≤ 2 := by
          calc (G.neighborFinset p).card ≤ ({b, w} : Finset V).card := Finset.card_le_card hNsub
            _ ≤ 2 := by
              calc ({b, w} : Finset V).card ≤ 1 + 1 := Finset.card_insert_le b {w}
                _ = 2 := rfl
        rw [G.card_neighborFinset_eq_degree] at hNcard
        omega
      obtain ⟨t, htK, htp, htw, hpt⟩ := hex_t
      -- the fourth vertex `q`
      have hK2e1 : (K2.erase p).card = 3 := by
        rw [Finset.card_erase_of_mem hpK, hK2card]
      have hw_mem : w ∈ K2.erase p := Finset.mem_erase.mpr ⟨Ne.symm hp_ne_w, hwK⟩
      have hK2e2 : ((K2.erase p).erase w).card = 2 := by
        rw [Finset.card_erase_of_mem hw_mem, hK2e1]
      have ht_mem : t ∈ (K2.erase p).erase w :=
        Finset.mem_erase.mpr ⟨htw, Finset.mem_erase.mpr ⟨htp, htK⟩⟩
      have hK2e3 : (((K2.erase p).erase w).erase t).card = 1 := by
        rw [Finset.card_erase_of_mem ht_mem, hK2e2]
      obtain ⟨q, hqeq⟩ := Finset.card_eq_one.mp hK2e3
      have hq_mem : q ∈ (((K2.erase p).erase w).erase t) := by rw [hqeq]; simp
      have hqK : q ∈ K2 := by
        rcases Finset.mem_erase.mp hq_mem with ⟨-, h1⟩
        rcases Finset.mem_erase.mp h1 with ⟨-, h2⟩
        exact (Finset.mem_erase.mp h2).2
      have hq_t : q ≠ t := (Finset.mem_erase.mp hq_mem).1
      have hq_w : q ≠ w := (Finset.mem_erase.mp (Finset.mem_erase.mp hq_mem).2).1
      have hq_p : q ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hq_mem).2).2).1
      -- pattern chain `z - a - xA - xB - b - p - t - w - q`
      have hax : G.Adj a xA := hxA_a.symm
      have hxB_b : G.Adj xB b := (hpair1 xB hxB_K1).2
      have hbp : G.Adj b p := hpb.symm
      have hpt_adj : G.Adj p t := hpt
      have htw_adj : G.Adj t w := (hw_univ t htK htw).symm
      have hwq_adj : G.Adj w q := hw_univ q hqK hq_w
      have huniv : ∀ v : V, v = z ∨ v = a ∨ v = b ∨ v = xA ∨ v = xB ∨ v = p ∨ v = t ∨
          v = w ∨ v = q := by
        intro v
        by_cases hvz : v = z
        · exact Or.inl hvz
        by_cases hva : v = a
        · exact Or.inr (Or.inl hva)
        by_cases hvb : v = b
        · exact Or.inr (Or.inr (Or.inl hvb))
        have hvC : v ∈ C := by
          rw [hCdef, Finset.mem_sdiff]
          exact ⟨Finset.mem_univ v, by simp [hva, hvb]⟩
        rcases hcov v hvC with hz | hK1 | hK2
        · exact absurd hz hvz
        · have hv' : v ∈ ({xA, xB} : Finset V) := by
            have := hK1; rw [hK1eq] at this; exact this
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
          rcases hv' with rfl | rfl
          · simp
          · simp
        · by_cases hvp : v = p
          · rw [hvp]; simp
          by_cases hvt : v = t
          · rw [hvt]; simp
          by_cases hvw : v = w
          · rw [hvw]; simp
          have hvin : v ∈ (((K2.erase p).erase w).erase t) :=
            Finset.mem_erase.mpr ⟨hvt, Finset.mem_erase.mpr ⟨hvw,
              Finset.mem_erase.mpr ⟨hvp, hK2⟩⟩⟩
          rw [hqeq] at hvin
          have hvq : v = q := by simpa using hvin
          rw [hvq]; simp
      exact absurd (isTraceable_of_pattern hcard huniv hza hax hAB_adj hxB_b hbp hpt_adj
        htw_adj hwq_adj) hntr
    obtain ⟨v, hvK, hv_ne_w, hva, hvb⟩ := hex_common
    have hvC : v ∈ C := (Finset.mem_filter.mp hvK).1
    have hvz : v ≠ z := by
      intro h
      exact hz_not_K2 (h ▸ hvK)
    refine finish v hvC hvz hva hvb ?_
    intro w0 hw0K hw0F
    have hw0w : w0 = w := by
      have : w0 ∈ ({w} : Finset V) := by
        have := hw0F; rw [hFeq] at this; exact this
      simpa using this
    rw [hw0w]
    exact hw_univ v hvK hv_ne_w

end WOWII190
