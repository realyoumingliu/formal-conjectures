import WOWII190.R38_S3_PosaResid15

/-!
# R38_S3_PosaResid16.lean — s3 wrap-up (session 15)

Proves the 6-vertex lemma `L6A''` of ROUND 18 and reduces `SevenB_e01` to the single structural
existence statement `SevenB_S`.

* `degC_split`, `degC_eq_sum`, `degC_swap`, `sum_four` — counting helpers.
* `nodup6_distinct`, `ham6_of` — list helpers.
* `pat_K2`, `pat_hub`, `pat_2K2_same`, `pat_2K2_cross`, `pat_P3` — the five Hamilton-path patterns.
* `six_deg2_four` — 6 vertices, `min deg ≥ 2`, four vertices of degree 2 with an edge between two
  of them: every degree-2 vertex starts a Hamilton path (the `#deg2 = 4` branch of `L6A''`).
* `six_deg2_L6A` — `L6A''` itself (combines with `hamFromStart_of_card_six_deg2`).
* `SevenB_S` — the structural existence statement (S) of ROUND 18.
* `sevenB_e01_of_S` — `SevenB_S G → SevenB_e01 G`.
* `h9_of_S`, `posaResidualMin_of_S`, `delZ_s3_9to13_of_S` — interfaces.

0 sorry, 0 native_decide, no new axioms.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. Counting helpers -/

/-- Splitting the `C`-degree of a vertex into the `A`-part and the `C \ A`-part. -/
lemma degC_split {G : SimpleGraph V} [DecidableRel G.Adj] {C A : Finset V} (hAsub : A ⊆ C)
    (a : V) :
    degC G C a = degC G A a + degC G (C \ A) a := by
  classical
  unfold degC
  have h1 : G.neighborFinset a ∩ C = (G.neighborFinset a ∩ A) ∪ (G.neighborFinset a ∩ (C \ A)) := by
    ext xx
    constructor
    · intro hx
      obtain ⟨hN, hC⟩ := Finset.mem_inter.mp hx
      by_cases hxA : xx ∈ A
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hN, hxA⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hN, Finset.mem_sdiff.mpr ⟨hC, hxA⟩⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with h | h
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).1, hAsub (Finset.mem_inter.mp h).2⟩
      · exact Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp h).1, (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).1⟩
  have hdisj : Disjoint (G.neighborFinset a ∩ A) (G.neighborFinset a ∩ (C \ A)) := by
    rw [Finset.disjoint_left]
    intro xx hx1 hx2
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).2
  rw [h1, Finset.card_union_of_disjoint hdisj]

/-- `degC` as a sum of adjacency indicators. -/
lemma degC_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (x : V) :
    degC G T x = ∑ y ∈ T, if G.Adj x y then (1 : ℕ) else 0 := by
  classical
  have h : G.neighborFinset x ∩ T = T.filter (fun y => G.Adj x y) := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    constructor
    · intro h; exact ⟨h.2, h.1⟩
    · intro h; exact ⟨h.2, h.1⟩
  rw [degC, h, Finset.card_filter]

/-- Double counting across a cut: the `B`-degrees in `A` and the `A`-degrees in `B` agree. -/
lemma degC_swap (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ a ∈ A, degC G B a = ∑ b ∈ B, degC G A b := by
  classical
  simp only [degC_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro b hb
  refine Finset.sum_congr rfl ?_
  intro a ha
  simp [SimpleGraph.adj_comm]

/-- Expanding a sum over an explicit four-element set. -/
lemma sum_four (f : V → ℕ) {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∑ x ∈ ({a, b, c, d} : Finset V), f x = f a + f b + f c + f d := by
  have h1 : ({a, b, c, d} : Finset V) = insert a (insert b (insert c {d})) := rfl
  rw [h1, Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
    Finset.sum_insert (by simp [hcd]), Finset.sum_singleton]
  ring

/-! ## 2. List helpers -/

/-- Pairwise distinctness of a `6`-list. -/
lemma nodup6_distinct {a b c d e f : V}
    (h : ([a, b, c, d, e, f] : List V).Nodup) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧
      c ≠ d ∧ c ≠ e ∧ c ≠ f ∧ d ≠ e ∧ d ≠ f ∧ e ≠ f := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    and_true, not_or] at h
  tauto

/-- A 6-tuple of vertices of a 6-element `C` that forms an adjacency chain starts a Hamilton path. -/
lemma ham6_of (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (hcard : C.card = 6)
    (v1 v2 v3 v4 v5 v6 : V) (hnd : ([v1, v2, v3, v4, v5, v6] : List V).Nodup)
    (hmem : ∀ z ∈ ([v1, v2, v3, v4, v5, v6] : List V), z ∈ C)
    (h1 : G.Adj v1 v2) (h2 : G.Adj v2 v3) (h3 : G.Adj v3 v4) (h4 : G.Adj v4 v5)
    (h5 : G.Adj v5 v6) : HamFromStart G C v1 :=
  hamFromStart_of_list G C [v1, v2, v3, v4, v5, v6] hnd (chain6 h1 h2 h3 h4 h5) hmem
    (by simp [hcard]) rfl

/-- Cardinality of an explicit three-element literal. -/
lemma card_three_eq {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset V).card = 3 := by
  have h1 : a ∉ ({b, c} : Finset V) := by simp [hab, hac]
  have h2 : b ∉ ({c} : Finset V) := by simp [hbc]
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]

/-- Pairwise distinctness from a `4`-element literal. -/
lemma card_four_distinct {a b c d : V} (h : ({a, b, c, d} : Finset V).card = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have key : ∀ x y z w : V, ({x, y, z, w} : Finset V).card = 4 → x ∉ ({y, z, w} : Finset V) := by
    intro x y z w hx hmem
    have h1 : ({x, y, z, w} : Finset V) = ({y, z, w} : Finset V) := Finset.insert_eq_of_mem hmem
    rw [h1] at hx
    have h3 : ({y, z, w} : Finset V).card ≤ 3 := by
      have ha := Finset.card_insert_le y ({z, w} : Finset V)
      have hb := Finset.card_insert_le z ({w} : Finset V)
      simp only [Finset.card_singleton] at hb
      omega
    omega
  have e1 : ({a, b, c, d} : Finset V) = ({b, a, c, d} : Finset V) := Finset.insert_comm a b {c, d}
  have e2 : ({a, b, c, d} : Finset V) = ({c, a, b, d} : Finset V) := by
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> intro h <;> rcases h with (h | h | h | h) <;> simp [h]
  have e3 : ({a, b, c, d} : Finset V) = ({d, a, b, c} : Finset V) := by
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> intro h <;> rcases h with (h | h | h | h) <;> simp [h]
  have ha1 : a ∉ ({b, c, d} : Finset V) := key a b c d h
  have hb1 : b ∉ ({a, c, d} : Finset V) := key b a c d (by rw [← e1]; exact h)
  have hc1 : c ∉ ({a, b, d} : Finset V) := key c a b d (by rw [← e2]; exact h)
  have hd1 : d ∉ ({a, b, c} : Finset V) := key d a b c (by rw [← e3]; exact h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro he; exact ha1 (by simp [he])
  · intro he; exact ha1 (by simp [he])
  · intro he; exact ha1 (by simp [he])
  · intro he; exact hb1 (by simp [he])
  · intro he; exact hb1 (by simp [he])
  · intro he; exact hc1 (by simp [he])

/-- A vertex of `S`-degree exactly `1` has a unique `S`-neighbour. -/
lemma exists_adj_of_degC_one {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {a : V}
    (h : degC G S a = 1) :
    ∃ b ∈ S, G.Adj a b ∧ ∀ z ∈ S, G.Adj a z → z = b := by
  classical
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (h : (G.neighborFinset a ∩ S).card = 1)
  have hbm : b ∈ G.neighborFinset a ∩ S := by rw [hb]; simp
  obtain ⟨hbN, hbS⟩ := Finset.mem_inter.mp hbm
  refine ⟨b, hbS, (G.mem_neighborFinset a b).mp hbN, ?_⟩
  intro z hzS haz
  have hz : z ∈ G.neighborFinset a ∩ S :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a z).mpr haz, hzS⟩
  rw [hb, Finset.mem_singleton] at hz
  exact hz

/-- A vertex of `S`-degree `|S|` is adjacent to all of `S`. -/
lemma adj_all_of_degC_eq {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {a : V}
    (h : degC G S a = S.card) : ∀ z ∈ S, G.Adj a z := by
  classical
  intro z hz
  by_contra hna
  have hsub : G.neighborFinset a ∩ S ⊆ S.erase z := by
    intro t ht
    obtain ⟨htN, htS⟩ := Finset.mem_inter.mp ht
    have htz : t ≠ z := by
      intro he
      rw [he] at htN
      exact hna ((G.mem_neighborFinset a z).mp htN)
    exact Finset.mem_erase.mpr ⟨htz, htS⟩
  have hc := Finset.card_le_card hsub
  have hh : (G.neighborFinset a ∩ S).card = S.card := h
  rw [hh, Finset.card_erase_of_mem hz] at hc
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨z, hz⟩
  omega

/-- All members of a `6`-list lie in `C`, from their individual memberships. -/
lemma mem_of_list_six {C : Finset V} {v1 v2 v3 v4 v5 v6 : V} (h1 : v1 ∈ C) (h2 : v2 ∈ C)
    (h3 : v3 ∈ C) (h4 : v4 ∈ C) (h5 : v5 ∈ C) (h6 : v6 ∈ C) :
    ∀ z ∈ ([v1, v2, v3, v4, v5, v6] : List V), z ∈ C := by
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with h | h | h | h | h | h <;> (rw [h]; assumption)

/-- `Nodup` for `[a1, a2, a3, a4, b1, b2]` where the `a`-vertices lie in `A` (pairwise distinct)
and the `b`-vertices avoid `A`. -/
lemma nodup6_of_mem {A : Finset V} {a1 a2 a3 a4 b1 b2 : V} (ha1 : a1 ∈ A) (ha2 : a2 ∈ A)
    (ha3 : a3 ∈ A) (ha4 : a4 ∈ A) (hb1 : b1 ∉ A) (hb2 : b2 ∉ A)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4) (h23 : a2 ≠ a3)
    (h24 : a2 ≠ a4) (h34 : a3 ≠ a4) (hb : b1 ≠ b2) :
    ([a1, a2, a3, a4, b1, b2] : List V).Nodup :=
  nodup6 h12 h13 h14 (fun h => hb1 (h ▸ ha1)) (fun h => hb2 (h ▸ ha1))
    h23 h24 (fun h => hb1 (h ▸ ha2)) (fun h => hb2 (h ▸ ha2))
    h34 (fun h => hb1 (h ▸ ha3)) (fun h => hb2 (h ▸ ha3))
    (fun h => hb1 (h ▸ ha4)) (fun h => hb2 (h ▸ ha4)) hb

/-- Cardinality of an explicit four-element literal. -/
lemma card_four_eq {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset V).card = 4 := by
  have h1 : a ∉ ({b, c, d} : Finset V) := by simp [hab, hac, had]
  have h2 : b ∉ ({c, d} : Finset V) := by simp [hbc, hbd]
  have h3 : c ∉ ({d} : Finset V) := by simp [hcd]
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_singleton]

/-- Case `e(A) = 1`: `z1 ~ z2`, `y1, y2` adjacent to both `b1, b2`, `b1 != b2`. -/
lemma pat_K2 (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (hcard : C.card = 6)
    (z1 z2 y1 y2 b1 b2 : V) (hnd : ([z1, z2, y1, y2, b1, b2] : List V).Nodup)
    (hmem : ∀ z ∈ ([z1, z2, y1, y2, b1, b2] : List V), z ∈ C)
    (h12 : G.Adj z1 z2)
    (h1b1 : G.Adj z1 b1)
    (h2b2 : G.Adj z2 b2)
    (hy1b1 : G.Adj y1 b1)
    (hy1b2 : G.Adj y1 b2)
    (hy2b1 : G.Adj y2 b1)
    (hy2b2 : G.Adj y2 b2)
    :
    ∀ x ∈ ({z1, z2, y1, y2} : Finset V), HamFromStart G C x := by
  obtain ⟨d01, d02, d03, d04, d05, d12, d13, d14, d15, d23, d24, d25, d34, d35, d45⟩ :=
    nodup6_distinct hnd
  have hz1C : z1 ∈ C := hmem z1 (by simp)
  have hz2C : z2 ∈ C := hmem z2 (by simp)
  have hy1C : y1 ∈ C := hmem y1 (by simp)
  have hy2C : y2 ∈ C := hmem y2 (by simp)
  have hb1C : b1 ∈ C := hmem b1 (by simp)
  have hb2C : b2 ∈ C := hmem b2 (by simp)
  intro x hx
  simp at hx
  rcases hx with hx0 | hx1 | hx2 | hx3
  · rw [hx0]
    have hnd' : ([z1, z2, b2, y1, b1, y2] : List V).Nodup := nodup6
      d01 d05 d02 d04 d03 d15 d12 d14 d13 d25.symm d45.symm d35.symm d24 d23 d34.symm
    have hmem' : ∀ z ∈ ([z1, z2, b2, y1, b1, y2] : List V), z ∈ C :=
      mem_of_list_six hz1C hz2C hb2C hy1C hb1C hy2C
    exact ham6_of G C hcard z1 z2 b2 y1 b1 y2 hnd' hmem' h12 h2b2 hy1b2.symm hy1b1 hy2b1.symm
  · rw [hx1]
    have hnd' : ([z2, z1, b1, y1, b2, y2] : List V).Nodup := nodup6
      d01.symm d14 d12 d15 d13 d04 d02 d05 d03 d24.symm d45 d34.symm d25 d23 d35.symm
    have hmem' : ∀ z ∈ ([z2, z1, b1, y1, b2, y2] : List V), z ∈ C :=
      mem_of_list_six hz2C hz1C hb1C hy1C hb2C hy2C
    exact ham6_of G C hcard z2 z1 b1 y1 b2 y2 hnd' hmem' h12.symm h1b1 hy1b1.symm hy1b2 hy2b2.symm
  · rw [hx2]
    have hnd' : ([y1, b1, z1, z2, b2, y2] : List V).Nodup := nodup6
      d24 d02.symm d12.symm d25 d23 d04.symm d14.symm d45 d34.symm d01 d05 d03 d15 d13 d35.symm
    have hmem' : ∀ z ∈ ([y1, b1, z1, z2, b2, y2] : List V), z ∈ C :=
      mem_of_list_six hy1C hb1C hz1C hz2C hb2C hy2C
    exact ham6_of G C hcard y1 b1 z1 z2 b2 y2 hnd' hmem' hy1b1 h1b1.symm h12 h2b2 hy2b2.symm
  · rw [hx3]
    have hnd' : ([y2, b1, z1, z2, b2, y1] : List V).Nodup := nodup6
      d34 d03.symm d13.symm d35 d23.symm d04.symm d14.symm d45 d24.symm d01 d05 d02 d15 d12 d25.symm
    have hmem' : ∀ z ∈ ([y2, b1, z1, z2, b2, y1] : List V), z ∈ C :=
      mem_of_list_six hy2C hb1C hz1C hz2C hb2C hy1C
    exact ham6_of G C hcard y2 b1 z1 z2 b2 y1 hnd' hmem' hy2b1 h1b1.symm h12 h2b2 hy1b2.symm

/-- Case `e(A) = 1` with a common `B`-neighbour `b` of `z1, z2`: `b` adjacent to all of `A`, `b'` to `y1, y2`. -/
lemma pat_hub (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (hcard : C.card = 6)
    (z1 z2 y1 y2 b b' : V) (hnd : ([z1, z2, y1, y2, b, b'] : List V).Nodup)
    (hmem : ∀ z ∈ ([z1, z2, y1, y2, b, b'] : List V), z ∈ C)
    (h12 : G.Adj z1 z2)
    (hbz1 : G.Adj b z1)
    (hbz2 : G.Adj b z2)
    (hby1 : G.Adj b y1)
    (hby2 : G.Adj b y2)
    (hb'y1 : G.Adj b' y1)
    (hb'y2 : G.Adj b' y2)
    :
    ∀ x ∈ ({z1, z2, y1, y2} : Finset V), HamFromStart G C x := by
  obtain ⟨d01, d02, d03, d04, d05, d12, d13, d14, d15, d23, d24, d25, d34, d35, d45⟩ :=
    nodup6_distinct hnd
  have hz1C : z1 ∈ C := hmem z1 (by simp)
  have hz2C : z2 ∈ C := hmem z2 (by simp)
  have hy1C : y1 ∈ C := hmem y1 (by simp)
  have hy2C : y2 ∈ C := hmem y2 (by simp)
  have hbC : b ∈ C := hmem b (by simp)
  have hb_C : b' ∈ C := hmem b' (by simp)
  intro x hx
  simp at hx
  rcases hx with hx0 | hx1 | hx2 | hx3
  · rw [hx0]
    have hnd' : ([z1, z2, b, y1, b', y2] : List V).Nodup := nodup6
      d01 d04 d02 d05 d03 d14 d12 d15 d13 d24.symm d45 d34.symm d25 d23 d35.symm
    have hmem' : ∀ z ∈ ([z1, z2, b, y1, b', y2] : List V), z ∈ C :=
      mem_of_list_six hz1C hz2C hbC hy1C hb_C hy2C
    exact ham6_of G C hcard z1 z2 b y1 b' y2 hnd' hmem' h12 hbz2.symm hby1 hb'y1.symm hb'y2
  · rw [hx1]
    have hnd' : ([z2, z1, b, y1, b', y2] : List V).Nodup := nodup6
      d01.symm d14 d12 d15 d13 d04 d02 d05 d03 d24.symm d45 d34.symm d25 d23 d35.symm
    have hmem' : ∀ z ∈ ([z2, z1, b, y1, b', y2] : List V), z ∈ C :=
      mem_of_list_six hz2C hz1C hbC hy1C hb_C hy2C
    exact ham6_of G C hcard z2 z1 b y1 b' y2 hnd' hmem' h12.symm hbz1.symm hby1 hb'y1.symm hb'y2
  · rw [hx2]
    have hnd' : ([y1, b', y2, b, z1, z2] : List V).Nodup := nodup6
      d25 d23 d24 d02.symm d12.symm d35.symm d45.symm d05.symm d15.symm d34 d03.symm d13.symm d04.symm d14.symm d01
    have hmem' : ∀ z ∈ ([y1, b', y2, b, z1, z2] : List V), z ∈ C :=
      mem_of_list_six hy1C hb_C hy2C hbC hz1C hz2C
    exact ham6_of G C hcard y1 b' y2 b z1 z2 hnd' hmem' hb'y1.symm hb'y2 hby2.symm hbz1 h12
  · rw [hx3]
    have hnd' : ([y2, b', y1, b, z1, z2] : List V).Nodup := nodup6
      d35 d23.symm d34 d03.symm d13.symm d25.symm d45.symm d05.symm d15.symm d24 d02.symm d12.symm d04.symm d14.symm d01
    have hmem' : ∀ z ∈ ([y2, b', y1, b, z1, z2] : List V), z ∈ C :=
      mem_of_list_six hy2C hb_C hy1C hbC hz1C hz2C
    exact ham6_of G C hcard y2 b' y1 b z1 z2 hnd' hmem' hb'y2.symm hb'y1 hby1.symm hbz1 h12

/-- Case `e(A) = 2`, `A = 2K2`, both edges attached to the same `b` (and `b ~ b'`). -/
lemma pat_2K2_same (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (hcard : C.card = 6)
    (z1 z2 y1 y2 b b' : V) (hnd : ([z1, z2, y1, y2, b, b'] : List V).Nodup)
    (hmem : ∀ z ∈ ([z1, z2, y1, y2, b, b'] : List V), z ∈ C)
    (h12 : G.Adj z1 z2)
    (hyy : G.Adj y1 y2)
    (h1b : G.Adj z1 b)
    (h2b : G.Adj z2 b)
    (h1b' : G.Adj y1 b')
    (h2b' : G.Adj y2 b')
    (hbb : G.Adj b b')
    :
    ∀ x ∈ ({z1, z2, y1, y2} : Finset V), HamFromStart G C x := by
  obtain ⟨d01, d02, d03, d04, d05, d12, d13, d14, d15, d23, d24, d25, d34, d35, d45⟩ :=
    nodup6_distinct hnd
  have hz1C : z1 ∈ C := hmem z1 (by simp)
  have hz2C : z2 ∈ C := hmem z2 (by simp)
  have hy1C : y1 ∈ C := hmem y1 (by simp)
  have hy2C : y2 ∈ C := hmem y2 (by simp)
  have hbC : b ∈ C := hmem b (by simp)
  have hb_C : b' ∈ C := hmem b' (by simp)
  intro x hx
  simp at hx
  rcases hx with hx0 | hx1 | hx2 | hx3
  · rw [hx0]
    have hnd' : ([z1, z2, b, b', y1, y2] : List V).Nodup := nodup6
      d01 d04 d05 d02 d03 d14 d15 d12 d13 d45 d24.symm d34.symm d25.symm d35.symm d23
    have hmem' : ∀ z ∈ ([z1, z2, b, b', y1, y2] : List V), z ∈ C :=
      mem_of_list_six hz1C hz2C hbC hb_C hy1C hy2C
    exact ham6_of G C hcard z1 z2 b b' y1 y2 hnd' hmem' h12 h2b hbb h1b'.symm hyy
  · rw [hx1]
    have hnd' : ([z2, z1, b, b', y1, y2] : List V).Nodup := nodup6
      d01.symm d14 d15 d12 d13 d04 d05 d02 d03 d45 d24.symm d34.symm d25.symm d35.symm d23
    have hmem' : ∀ z ∈ ([z2, z1, b, b', y1, y2] : List V), z ∈ C :=
      mem_of_list_six hz2C hz1C hbC hb_C hy1C hy2C
    exact ham6_of G C hcard z2 z1 b b' y1 y2 hnd' hmem' h12.symm h1b hbb h1b'.symm hyy
  · rw [hx2]
    have hnd' : ([y1, y2, b', b, z1, z2] : List V).Nodup := nodup6
      d23 d25 d24 d02.symm d12.symm d35 d34 d03.symm d13.symm d45.symm d05.symm d15.symm d04.symm d14.symm d01
    have hmem' : ∀ z ∈ ([y1, y2, b', b, z1, z2] : List V), z ∈ C :=
      mem_of_list_six hy1C hy2C hb_C hbC hz1C hz2C
    exact ham6_of G C hcard y1 y2 b' b z1 z2 hnd' hmem' hyy h2b' hbb.symm h1b.symm h12
  · rw [hx3]
    have hnd' : ([y2, y1, b', b, z1, z2] : List V).Nodup := nodup6
      d23.symm d35 d34 d03.symm d13.symm d25 d24 d02.symm d12.symm d45.symm d05.symm d15.symm d04.symm d14.symm d01
    have hmem' : ∀ z ∈ ([y2, y1, b', b, z1, z2] : List V), z ∈ C :=
      mem_of_list_six hy2C hy1C hb_C hbC hz1C hz2C
    exact ham6_of G C hcard y2 y1 b' b z1 z2 hnd' hmem' hyy.symm h1b' hbb.symm h1b.symm h12

/-- Case `e(A) = 2`, `A = 2K2`, crossing attachment (`z1, y1 -> b`, `z2, y2 -> b'`). -/
lemma pat_2K2_cross (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (hcard : C.card = 6)
    (z1 z2 y1 y2 b b' : V) (hnd : ([z1, z2, y1, y2, b, b'] : List V).Nodup)
    (hmem : ∀ z ∈ ([z1, z2, y1, y2, b, b'] : List V), z ∈ C)
    (h12 : G.Adj z1 z2)
    (hyy : G.Adj y1 y2)
    (h1b : G.Adj z1 b)
    (h1'b : G.Adj y1 b)
    (h2b' : G.Adj z2 b')
    (h2'b' : G.Adj y2 b')
    :
    ∀ x ∈ ({z1, z2, y1, y2} : Finset V), HamFromStart G C x := by
  obtain ⟨d01, d02, d03, d04, d05, d12, d13, d14, d15, d23, d24, d25, d34, d35, d45⟩ :=
    nodup6_distinct hnd
  have hz1C : z1 ∈ C := hmem z1 (by simp)
  have hz2C : z2 ∈ C := hmem z2 (by simp)
  have hy1C : y1 ∈ C := hmem y1 (by simp)
  have hy2C : y2 ∈ C := hmem y2 (by simp)
  have hbC : b ∈ C := hmem b (by simp)
  have hb_C : b' ∈ C := hmem b' (by simp)
  intro x hx
  simp at hx
  rcases hx with hx0 | hx1 | hx2 | hx3
  · rw [hx0]
    have hnd' : ([z1, z2, b', y2, y1, b] : List V).Nodup := nodup6
      d01 d05 d03 d02 d04 d15 d13 d12 d14 d35.symm d25.symm d45.symm d23.symm d34 d24
    have hmem' : ∀ z ∈ ([z1, z2, b', y2, y1, b] : List V), z ∈ C :=
      mem_of_list_six hz1C hz2C hb_C hy2C hy1C hbC
    exact ham6_of G C hcard z1 z2 b' y2 y1 b hnd' hmem' h12 h2b' h2'b'.symm hyy.symm h1'b
  · rw [hx1]
    have hnd' : ([z2, z1, b, y1, y2, b'] : List V).Nodup := nodup6
      d01.symm d14 d12 d13 d15 d04 d02 d03 d05 d24.symm d34.symm d45 d23 d25 d35
    have hmem' : ∀ z ∈ ([z2, z1, b, y1, y2, b'] : List V), z ∈ C :=
      mem_of_list_six hz2C hz1C hbC hy1C hy2C hb_C
    exact ham6_of G C hcard z2 z1 b y1 y2 b' hnd' hmem' h12.symm h1b h1'b.symm hyy h2'b'
  · rw [hx2]
    have hnd' : ([y1, y2, b', z2, z1, b] : List V).Nodup := nodup6
      d23 d25 d12.symm d02.symm d24 d35 d13.symm d03.symm d34 d15.symm d05.symm d45.symm d01.symm d14 d04
    have hmem' : ∀ z ∈ ([y1, y2, b', z2, z1, b] : List V), z ∈ C :=
      mem_of_list_six hy1C hy2C hb_C hz2C hz1C hbC
    exact ham6_of G C hcard y1 y2 b' z2 z1 b hnd' hmem' hyy h2'b' h2b'.symm h12.symm h1b
  · rw [hx3]
    have hnd' : ([y2, y1, b, z1, z2, b'] : List V).Nodup := nodup6
      d23.symm d34 d03.symm d13.symm d35 d24 d02.symm d12.symm d25 d04.symm d14.symm d45 d01 d05 d15
    have hmem' : ∀ z ∈ ([y2, y1, b, z1, z2, b'] : List V), z ∈ C :=
      mem_of_list_six hy2C hy1C hbC hz1C hz2C hb_C
    exact ham6_of G C hcard y2 y1 b z1 z2 b' hnd' hmem' hyy.symm h1'b h1b.symm h12 h2b'

/-- Case `e(A) = 2`, `A = P3` (`p - m - q`) plus an isolated `w`; `w` adjacent to both `b, b'`. -/
lemma pat_P3 (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (hcard : C.card = 6)
    (p m q w b b' : V) (hnd : ([p, m, q, w, b, b'] : List V).Nodup)
    (hmem : ∀ z ∈ ([p, m, q, w, b, b'] : List V), z ∈ C)
    (hpm : G.Adj p m)
    (hmq : G.Adj m q)
    (hpb : G.Adj p b)
    (hqb' : G.Adj q b')
    (hwb : G.Adj w b)
    (hwb' : G.Adj w b')
    :
    ∀ x ∈ ({p, m, q, w} : Finset V), HamFromStart G C x := by
  obtain ⟨d01, d02, d03, d04, d05, d12, d13, d14, d15, d23, d24, d25, d34, d35, d45⟩ :=
    nodup6_distinct hnd
  have hpC : p ∈ C := hmem p (by simp)
  have hmC : m ∈ C := hmem m (by simp)
  have hqC : q ∈ C := hmem q (by simp)
  have hwC : w ∈ C := hmem w (by simp)
  have hbC : b ∈ C := hmem b (by simp)
  have hb_C : b' ∈ C := hmem b' (by simp)
  intro x hx
  simp at hx
  rcases hx with hx0 | hx1 | hx2 | hx3
  · rw [hx0]
    have hnd' : ([p, m, q, b', w, b] : List V).Nodup := nodup6
      d01 d02 d05 d03 d04 d12 d15 d13 d14 d25 d23 d24 d35.symm d45.symm d34
    have hmem' : ∀ z ∈ ([p, m, q, b', w, b] : List V), z ∈ C :=
      mem_of_list_six hpC hmC hqC hb_C hwC hbC
    exact ham6_of G C hcard p m q b' w b hnd' hmem' hpm hmq hqb' hwb'.symm hwb
  · rw [hx1]
    have hnd' : ([m, p, b, w, b', q] : List V).Nodup := nodup6
      d01.symm d14 d13 d15 d12 d04 d03 d05 d02 d34.symm d45 d24.symm d35 d23.symm d25.symm
    have hmem' : ∀ z ∈ ([m, p, b, w, b', q] : List V), z ∈ C :=
      mem_of_list_six hmC hpC hbC hwC hb_C hqC
    exact ham6_of G C hcard m p b w b' q hnd' hmem' hpm.symm hpb hwb.symm hwb' hqb'.symm
  · rw [hx2]
    have hnd' : ([q, m, p, b, w, b'] : List V).Nodup := nodup6
      d12.symm d02.symm d24 d23 d25 d01.symm d14 d13 d15 d04 d03 d05 d34.symm d45 d35
    have hmem' : ∀ z ∈ ([q, m, p, b, w, b'] : List V), z ∈ C :=
      mem_of_list_six hqC hmC hpC hbC hwC hb_C
    exact ham6_of G C hcard q m p b w b' hnd' hmem' hmq.symm hpm.symm hpb hwb.symm hwb'
  · rw [hx3]
    have hnd' : ([w, b, p, m, q, b'] : List V).Nodup := nodup6
      d34 d03.symm d13.symm d23.symm d35 d04.symm d14.symm d24.symm d45 d01 d02 d05 d12 d15 d25
    have hmem' : ∀ z ∈ ([w, b, p, m, q, b'] : List V), z ∈ C :=
      mem_of_list_six hwC hbC hpC hmC hqC hb_C
    exact ham6_of G C hcard w b p m q b' hnd' hmem' hwb hpb.symm hpm hmq hqb'

/-! ## 4. The structured cases -/

/-- `C = A ∪ (C \ A)` for `A ⊆ C`. -/
lemma eq_union_sdiff {C A : Finset V} (hAsub : A ⊆ C) : C = A ∪ (C \ A) := by
  ext t
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · intro ht
    by_cases h : t ∈ A
    · exact Or.inl h
    · exact Or.inr ⟨ht, h⟩
  · intro h
    rcases h with h | h
    · exact hAsub h
    · exact h.1

/-- A `C \ A`-degree of at most `1` when `|C \ A| = 2`. -/
lemma degC_B_le_one {G : SimpleGraph V} [DecidableRel G.Adj] {C A : Finset V}
    (hBcard : (C \ A).card = 2) {b : V} (hb : b ∈ C \ A) :
    degC G (C \ A) b ≤ 1 := by
  classical
  have hsub : G.neighborFinset b ∩ (C \ A) ⊆ (C \ A).erase b := by
    intro z hz
    obtain ⟨hzN, hzB⟩ := Finset.mem_inter.mp hz
    have hzb : z ≠ b := ((G.mem_neighborFinset b z).mp hzN).ne.symm
    exact Finset.mem_erase.mpr ⟨hzb, hzB⟩
  have hcl := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hb, hBcard] at hcl
  exact hcl

/-- **Case `|e(A)| = 1`**: `A = {z1, z2, y1, y2}`, `z1 ~ z2`, `z1, z2` each have a unique
`C \ A`-neighbour, `y1, y2` are adjacent to all of `C \ A`. -/
theorem six_case_I (G : SimpleGraph V) [DecidableRel G.Adj] (C A : Finset V)
    (hcard : C.card = 6) (hAsub : A ⊆ C) (hAcard : A.card = 4)
    (z1 z2 y1 y2 : V) (hAeq : A = {z1, z2, y1, y2}) (h12 : G.Adj z1 z2)
    (hd1 : degC G (C \ A) z1 = 1) (hd2 : degC G (C \ A) z2 = 1)
    (hy1 : degC G (C \ A) y1 = 2) (hy2 : degC G (C \ A) y2 = 2) :
    ∀ x ∈ A, HamFromStart G C x := by
  classical
  obtain ⟨hz1z2, hz1y1, hz1y2, hz2y1, hz2y2, hy12⟩ :=
    card_four_distinct (a := z1) (b := z2) (c := y1) (d := y2) (by rw [← hAeq]; exact hAcard)
  have hBcard : (C \ A).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAsub, hcard, hAcard]
  have hz1A : z1 ∈ A := by rw [hAeq]; simp
  have hz2A : z2 ∈ A := by rw [hAeq]; simp
  have hy1A : y1 ∈ A := by rw [hAeq]; simp
  have hy2A : y2 ∈ A := by rw [hAeq]; simp
  have hz1C : z1 ∈ C := hAsub hz1A
  have hz2C : z2 ∈ C := hAsub hz2A
  have hy1C : y1 ∈ C := hAsub hy1A
  have hy2C : y2 ∈ C := hAsub hy2A
  obtain ⟨β1, hβ1B, hβ1adj, -⟩ := exists_adj_of_degC_one (S := C \ A) (a := z1) hd1
  obtain ⟨β2, hβ2B, hβ2adj, -⟩ := exists_adj_of_degC_one (S := C \ A) (a := z2) hd2
  have hy1all : ∀ b ∈ C \ A, G.Adj y1 b := by
    have h : degC G (C \ A) y1 = (C \ A).card := by rw [hy1, hBcard]
    exact adj_all_of_degC_eq h
  have hy2all : ∀ b ∈ C \ A, G.Adj y2 b := by
    have h : degC G (C \ A) y2 = (C \ A).card := by rw [hy2, hBcard]
    exact adj_all_of_degC_eq h
  have hndK : ∀ b b' : V, b ∈ C \ A → b' ∈ C \ A → b ≠ b' →
      ([z1, z2, y1, y2, b, b'] : List V).Nodup := by
    intro b b' hb hb' hne
    exact nodup6_of_mem hz1A hz2A hy1A hy2A (Finset.mem_sdiff.mp hb).2
      (Finset.mem_sdiff.mp hb').2 hz1z2 hz1y1 hz1y2 hz2y1 hz2y2 hy12 hne
  have hmemK : ∀ b b' : V, b ∈ C \ A → b' ∈ C \ A →
      ∀ z ∈ ([z1, z2, y1, y2, b, b'] : List V), z ∈ C := by
    intro b b' hb hb'
    exact mem_of_list_six hz1C hz2C hy1C hy2C (Finset.mem_sdiff.mp hb).1
      (Finset.mem_sdiff.mp hb').1
  obtain ⟨b1, b2, hb12, hBeq⟩ := Finset.card_eq_two.mp hBcard
  have hb1B : b1 ∈ C \ A := by rw [hBeq]; simp
  have hb2B : b2 ∈ C \ A := by rw [hBeq]; simp
  have hβ1Bb : β1 = b1 ∨ β1 = b2 := by
    have h := hβ1B
    rw [hBeq] at h
    simpa using h
  intro x hx
  rw [hAeq] at hx
  by_cases hβ : β1 = β2
  · rcases hβ1Bb with h1 | h1
    · refine pat_hub G C hcard z1 z2 y1 y2 b1 b2 (hndK b1 b2 hb1B hb2B hb12)
        (hmemK b1 b2 hb1B hb2B) h12 ?_ ?_ ?_ ?_ ?_ ?_ x hx
      · rw [← h1]; exact hβ1adj.symm
      · rw [← hβ.symm.trans h1]; exact hβ2adj.symm
      · exact (hy1all b1 hb1B).symm
      · exact (hy2all b1 hb1B).symm
      · exact (hy1all b2 hb2B).symm
      · exact (hy2all b2 hb2B).symm
    · refine pat_hub G C hcard z1 z2 y1 y2 b2 b1 (hndK b2 b1 hb2B hb1B hb12.symm)
        (hmemK b2 b1 hb2B hb1B) h12 ?_ ?_ ?_ ?_ ?_ ?_ x hx
      · rw [← h1]; exact hβ1adj.symm
      · rw [← hβ.symm.trans h1]; exact hβ2adj.symm
      · exact (hy1all b2 hb2B).symm
      · exact (hy2all b2 hb2B).symm
      · exact (hy1all b1 hb1B).symm
      · exact (hy2all b1 hb1B).symm
  · refine pat_K2 G C hcard z1 z2 y1 y2 β1 β2 (hndK β1 β2 hβ1B hβ2B hβ)
      (hmemK β1 β2 hβ1B hβ2B) h12 hβ1adj hβ2adj (hy1all β1 hβ1B) (hy1all β2 hβ2B)
      (hy2all β1 hβ1B) (hy2all β2 hβ2B) x hx

/-- **Case `|e(A)| = 2` with `A = 2K2`**: the four `A`-vertices each have a unique
`C \ A`-neighbour and each `C \ A`-vertex has exactly two `A`-neighbours (hence the two
`C \ A`-vertices are adjacent). -/
theorem six_case_IIa (G : SimpleGraph V) [DecidableRel G.Adj] (C A : Finset V)
    (hcard : C.card = 6) (hAsub : A ⊆ C) (hAcard : A.card = 4)
    (hbd : ∀ b ∈ C, b ∉ A → 3 ≤ degC G C b)
    (z1 z2 y1 y2 : V) (hAeq : A = {z1, z2, y1, y2}) (h12 : G.Adj z1 z2) (hyy : G.Adj y1 y2)
    (hd1 : degC G (C \ A) z1 = 1) (hd2 : degC G (C \ A) z2 = 1)
    (hd3 : degC G (C \ A) y1 = 1) (hd4 : degC G (C \ A) y2 = 1) :
    ∀ x ∈ A, HamFromStart G C x := by
  classical
  obtain ⟨hz1z2, hz1y1, hz1y2, hz2y1, hz2y2, hy12⟩ :=
    card_four_distinct (a := z1) (b := z2) (c := y1) (d := y2) (by rw [← hAeq]; exact hAcard)
  have hBcard : (C \ A).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAsub, hcard, hAcard]
  obtain ⟨b1, b2, hb12, hBeq⟩ := Finset.card_eq_two.mp hBcard
  have hz1A : z1 ∈ A := by rw [hAeq]; simp
  have hz2A : z2 ∈ A := by rw [hAeq]; simp
  have hy1A : y1 ∈ A := by rw [hAeq]; simp
  have hy2A : y2 ∈ A := by rw [hAeq]; simp
  have hz1C : z1 ∈ C := hAsub hz1A
  have hz2C : z2 ∈ C := hAsub hz2A
  have hy1C : y1 ∈ C := hAsub hy1A
  have hy2C : y2 ∈ C := hAsub hy2A
  have hb1B : b1 ∈ C \ A := by rw [hBeq]; simp
  have hb2B : b2 ∈ C \ A := by rw [hBeq]; simp
  have hsumB4 : ∑ b ∈ (C \ A), degC G A b = 4 := by
    have h := degC_swap G A (C \ A)
    have h3 : ∑ a ∈ ({z1, z2, y1, y2} : Finset V), degC G (C \ A) a
        = degC G (C \ A) z1 + degC G (C \ A) z2 + degC G (C \ A) y1
          + degC G (C \ A) y2 :=
      sum_four (f := fun a => degC G (C \ A) a) hz1z2 hz1y1 hz1y2 hz2y1 hz2y2 hy12
    rw [← hAeq] at h3
    omega
  have hs1 := degC_split (G := G) (C := C) (A := A) hAsub b1
  have hs2 := degC_split (G := G) (C := C) (A := A) hAsub b2
  have hle1 := degC_B_le_one (G := G) hBcard hb1B
  have hle2 := degC_B_le_one (G := G) hBcard hb2B
  have hbd1 := hbd b1 (Finset.mem_sdiff.mp hb1B).1 (Finset.mem_sdiff.mp hb1B).2
  have hbd2 := hbd b2 (Finset.mem_sdiff.mp hb2B).1 (Finset.mem_sdiff.mp hb2B).2
  have hsum2 : degC G A b1 + degC G A b2 = 4 := by
    have hs := hsumB4
    rwa [hBeq, Finset.sum_pair hb12] at hs
  have hdegA1 : degC G A b1 = 2 := by omega
  have hdegA2 : degC G A b2 = 2 := by omega
  have hdegB1 : degC G (C \ A) b1 = 1 := by omega
  have hdegB2 : degC G (C \ A) b2 = 1 := by omega
  have hdegA : ∀ b : V, b ∈ C \ A → degC G A b = 2 := by
    intro b hb
    have hb' : b = b1 ∨ b = b2 := by
      have h := hb
      rw [hBeq] at h
      simpa using h
    rcases hb' with h | h
    · rw [h]; exact hdegA1
    · rw [h]; exact hdegA2
  have hbb : G.Adj b1 b2 := by
    obtain ⟨z, hzS, hzadj, -⟩ := exists_adj_of_degC_one (S := C \ A) (a := b1) hdegB1
    have hzB : z ∈ ({b1, b2} : Finset V) := by rwa [hBeq] at hzS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzB
    rcases hzB with h | h
    · exact absurd (h ▸ hzadj) (G.loopless.irrefl b1)
    · rw [← h]; exact hzadj
  obtain ⟨β1, hβ1B, hβ1adj, -⟩ := exists_adj_of_degC_one (S := C \ A) (a := z1) hd1
  obtain ⟨β2, hβ2B, hβ2adj, -⟩ := exists_adj_of_degC_one (S := C \ A) (a := z2) hd2
  obtain ⟨β3, hβ3B, hβ3adj, -⟩ := exists_adj_of_degC_one (S := C \ A) (a := y1) hd3
  obtain ⟨β4, hβ4B, hβ4adj, -⟩ := exists_adj_of_degC_one (S := C \ A) (a := y2) hd4
  have hndK : ∀ b b' : V, b ∈ C \ A → b' ∈ C \ A → b ≠ b' →
      ([z1, z2, y1, y2, b, b'] : List V).Nodup := by
    intro b b' hb hb' hne
    exact nodup6_of_mem hz1A hz2A hy1A hy2A (Finset.mem_sdiff.mp hb).2
      (Finset.mem_sdiff.mp hb').2 hz1z2 hz1y1 hz1y2 hz2y1 hz2y2 hy12 hne
  have hmemK : ∀ b b' : V, b ∈ C \ A → b' ∈ C \ A →
      ∀ z ∈ ([z1, z2, y1, y2, b, b'] : List V), z ∈ C := by
    intro b b' hb hb'
    exact mem_of_list_six hz1C hz2C hy1C hy2C (Finset.mem_sdiff.mp hb).1
      (Finset.mem_sdiff.mp hb').1
  have hndK' : ∀ b b' : V, b ∈ C \ A → b' ∈ C \ A → b ≠ b' →
      ([z1, z2, y2, y1, b, b'] : List V).Nodup := by
    intro b b' hb hb' hne
    exact nodup6_of_mem hz1A hz2A hy2A hy1A (Finset.mem_sdiff.mp hb).2
      (Finset.mem_sdiff.mp hb').2 hz1z2 hz1y2 hz1y1 hz2y2 hz2y1 hy12.symm hne
  have hmemK' : ∀ b b' : V, b ∈ C \ A → b' ∈ C \ A →
      ∀ z ∈ ([z1, z2, y2, y1, b, b'] : List V), z ∈ C := by
    intro b b' hb hb'
    exact mem_of_list_six hz1C hz2C hy2C hy1C (Finset.mem_sdiff.mp hb).1
      (Finset.mem_sdiff.mp hb').1
  -- a `B`-vertex of `A`-degree `2` has no third `A`-neighbour
  have no_third : ∀ b : V, b ∈ C \ A → ∀ w1 w2 w3 : V, w1 ∈ A → w2 ∈ A → w3 ∈ A →
      w1 ≠ w2 → w1 ≠ w3 → w2 ≠ w3 → G.Adj b w1 → G.Adj b w2 → ¬ G.Adj b w3 := by
    intro b hb w1 w2 w3 h1 h2 h3 hne12 hne13 hne23 ha1 ha2 ha3contra
    have hdb : degC G A b = 2 := hdegA b hb
    have hsub : ({w1, w2, w3} : Finset V) ⊆ G.neighborFinset b ∩ A := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with hz | hz | hz
      · rw [hz]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b w1).mpr ha1, h1⟩
      · rw [hz]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b w2).mpr ha2, h2⟩
      · rw [hz]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b w3).mpr ha3contra, h3⟩
    have hc := Finset.card_le_card hsub
    have hc3 : ({w1, w2, w3} : Finset V).card = 3 := card_three_eq hne12 hne13 hne23
    rw [degC] at hdb
    omega
  have hβ1Bb : β1 = b1 ∨ β1 = b2 := by
    have h := hβ1B
    rw [hBeq] at h
    simpa using h
  have hβ3Bb : β3 = b1 ∨ β3 = b2 := by
    have h := hβ3B
    rw [hBeq] at h
    simpa using h
  have hβ4Bb : β4 = b1 ∨ β4 = b2 := by
    have h := hβ4B
    rw [hBeq] at h
    simpa using h
  intro x hx
  rw [hAeq] at hx
  by_cases hβ12 : β1 = β2
  · -- `z1, z2` share their `B`-neighbour, so `y1, y2` share the other one
    have hno1 : ¬ G.Adj β1 y1 :=
      no_third β1 hβ1B z1 z2 y1 hz1A hz2A hy1A hz1z2 hz1y1 hz2y1 hβ1adj.symm
        (by rw [hβ12]; exact hβ2adj.symm)
    have hno2 : ¬ G.Adj β1 y2 :=
      no_third β1 hβ1B z1 z2 y2 hz1A hz2A hy2A hz1z2 hz1y2 hz2y2 hβ1adj.symm
        (by rw [hβ12]; exact hβ2adj.symm)
    have hβ3ne : β3 ≠ β1 := by
      intro h
      exact hno1 (by rw [← h]; exact hβ3adj.symm)
    have hβ4ne : β4 ≠ β1 := by
      intro h
      exact hno2 (by rw [← h]; exact hβ4adj.symm)
    rcases hβ1Bb with h1 | h1
    · have h3 : β3 = b2 := by
        rcases hβ3Bb with h | h
        · exact absurd (h.trans h1.symm) hβ3ne
        · exact h
      have h4 : β4 = b2 := by
        rcases hβ4Bb with h | h
        · exact absurd (h.trans h1.symm) hβ4ne
        · exact h
      refine pat_2K2_same G C hcard z1 z2 y1 y2 b1 b2 (hndK b1 b2 hb1B hb2B hb12)
        (hmemK b1 b2 hb1B hb2B) h12 hyy ?_ ?_ ?_ ?_ hbb x hx
      · rw [← h1]; exact hβ1adj
      · rw [← hβ12.symm.trans h1]; exact hβ2adj
      · rw [← h3]; exact hβ3adj
      · rw [← h4]; exact hβ4adj
    · have h3 : β3 = b1 := by
        rcases hβ3Bb with h | h
        · exact h
        · exact absurd (h.trans h1.symm) hβ3ne
      have h4 : β4 = b1 := by
        rcases hβ4Bb with h | h
        · exact h
        · exact absurd (h.trans h1.symm) hβ4ne
      refine pat_2K2_same G C hcard z1 z2 y1 y2 b2 b1 (hndK b2 b1 hb2B hb1B hb12.symm)
        (hmemK b2 b1 hb2B hb1B) h12 hyy ?_ ?_ ?_ ?_ hbb.symm x hx
      · rw [← h1]; exact hβ1adj
      · rw [← hβ12.symm.trans h1]; exact hβ2adj
      · rw [← h3]; exact hβ3adj
      · rw [← h4]; exact hβ4adj
  · -- `z1, z2` have distinct `B`-neighbours
    have hpair : ({β1, β2} : Finset V) = C \ A := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> assumption
      · rw [Finset.card_pair hβ12, hBcard]
    have hβ3bb : β3 = β1 ∨ β3 = β2 := by
      have h := hβ3B
      rw [← hpair] at h
      simpa using h
    have hβ4bb : β4 = β1 ∨ β4 = β2 := by
      have h := hβ4B
      rw [← hpair] at h
      simpa using h
    by_cases h3 : β3 = β1
    · have hno2 : ¬ G.Adj β1 y2 :=
        no_third β1 hβ1B z1 y1 y2 hz1A hy1A hy2A hz1y1 hz1y2 hy12 hβ1adj.symm
          (by rw [← h3]; exact hβ3adj.symm)
      have h4 : β4 = β2 := by
        rcases hβ4bb with h | h
        · exact absurd (by rw [h] at hβ4adj; exact hβ4adj.symm) hno2
        · exact h
      refine pat_2K2_cross G C hcard z1 z2 y1 y2 β1 β2 (hndK β1 β2 hβ1B hβ2B hβ12)
        (hmemK β1 β2 hβ1B hβ2B) h12 hyy hβ1adj (by rw [← h3]; exact hβ3adj) hβ2adj
        (by rw [← h4]; exact hβ4adj) x hx
    · have h3' : β3 = β2 := by
        rcases hβ3bb with h | h
        · exact absurd h h3
        · exact h
      have hno1 : ¬ G.Adj β2 y2 :=
        no_third β2 hβ2B z2 y1 y2 hz2A hy1A hy2A hz2y1 hz2y2 hy12 hβ2adj.symm
          (by rw [← h3']; exact hβ3adj.symm)
      have h4 : β4 = β1 := by
        rcases hβ4bb with h | h
        · exact h
        · exact absurd (by rw [h] at hβ4adj; exact hβ4adj.symm) hno1
      have hx' : x ∈ ({z1, z2, y2, y1} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with h | h | h | h <;> simp [h]
      refine pat_2K2_cross G C hcard z1 z2 y2 y1 β1 β2 (hndK' β1 β2 hβ1B hβ2B hβ12)
        (hmemK' β1 β2 hβ1B hβ2B) h12 hyy.symm hβ1adj
        (by rw [← h4]; exact hβ4adj) hβ2adj (by rw [← h3']; exact hβ3adj) x hx'

/-! ## 5. The `P3` case and the main 6-vertex theorem -/

/-- **Case `|e(A)| = 2` with `A = P3 ⊔ isolated`**: `A = {p, m, q, w}` with `p ~ m ~ q`,
`p` and `q` each having a unique `C \ A`-neighbour, `w` adjacent to all of `C \ A`, `m` to none. -/
theorem six_case_P3 (G : SimpleGraph V) [DecidableRel G.Adj] (C A : Finset V)
    (hcard : C.card = 6) (hAsub : A ⊆ C) (hAcard : A.card = 4)
    (hbd : ∀ b ∈ C, b ∉ A → 3 ≤ degC G C b)
    (p m q w : V) (hAeq : A = {p, m, q, w})
    (hpm : G.Adj p m) (hmq : G.Adj m q)
    (hdp : degC G (C \ A) p = 1) (hdq : degC G (C \ A) q = 1)
    (hdw : degC G (C \ A) w = 2) (hdm : degC G (C \ A) m = 0) :
    ∀ x ∈ A, HamFromStart G C x := by
  classical
  obtain ⟨hpmne, hpqne, hpwne, hmqne, hmwne, hqwne⟩ :=
    card_four_distinct (a := p) (b := m) (c := q) (d := w) (by rw [← hAeq]; exact hAcard)
  have hBcard : (C \ A).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAsub, hcard, hAcard]
  obtain ⟨b1, b2, hb12, hBeq⟩ := Finset.card_eq_two.mp hBcard
  have hpmem : p ∈ A := by rw [hAeq]; simp
  have hmmem : m ∈ A := by rw [hAeq]; simp
  have hqmem : q ∈ A := by rw [hAeq]; simp
  have hwmem : w ∈ A := by rw [hAeq]; simp
  have hb1B : b1 ∈ C \ A := by rw [hBeq]; simp
  have hb2B : b2 ∈ C \ A := by rw [hBeq]; simp
  have hndK : ∀ b b' : V, b ∈ C \ A → b' ∈ C \ A → b ≠ b' →
      ([p, m, q, w, b, b'] : List V).Nodup := by
    intro b b' hb hb' hne
    exact nodup6_of_mem hpmem hmmem hqmem hwmem (Finset.mem_sdiff.mp hb).2
      (Finset.mem_sdiff.mp hb').2 hpmne hpqne hpwne hmqne hmwne hqwne hne
  have hmemK : ∀ b b' : V, b ∈ C \ A → b' ∈ C \ A →
      ∀ z ∈ ([p, m, q, w, b, b'] : List V), z ∈ C := by
    intro b b' hb hb'
    exact mem_of_list_six (hAsub hpmem) (hAsub hmmem) (hAsub hqmem) (hAsub hwmem)
      (Finset.mem_sdiff.mp hb).1 (Finset.mem_sdiff.mp hb').1
  obtain ⟨βp, hβpB, hβpadj, -⟩ := exists_adj_of_degC_one (S := C \ A) (a := p) hdp
  obtain ⟨βq, hβqB, hβqadj, -⟩ := exists_adj_of_degC_one (S := C \ A) (a := q) hdq
  have hβpBb : βp = b1 ∨ βp = b2 := by
    have h := hβpB
    rw [hBeq] at h
    simpa using h
  have hβqBb : βq = b1 ∨ βq = b2 := by
    have h := hβqB
    rw [hBeq] at h
    simpa using h
  have hwall : ∀ b ∈ C \ A, G.Adj w b := by
    have h : degC G (C \ A) w = (C \ A).card := by rw [hdw, hBcard]
    exact adj_all_of_degC_eq h
  have hsumB4 : ∑ b ∈ (C \ A), degC G A b = 4 := by
    have h := degC_swap G A (C \ A)
    have h3 : ∑ a ∈ ({p, m, q, w} : Finset V), degC G (C \ A) a
        = degC G (C \ A) p + degC G (C \ A) m + degC G (C \ A) q
          + degC G (C \ A) w :=
      sum_four (f := fun a => degC G (C \ A) a) hpmne hpqne hpwne hmqne hmwne hqwne
    rw [← hAeq] at h3
    omega
  -- if one `B`-vertex is adjacent to `p`, `q` and `w` then the other one has degree `≤ 2`
  have contr : ∀ b b' : V, b ∈ C \ A → b' ∈ C \ A → b ≠ b' → G.Adj p b → G.Adj q b →
      G.Adj w b → False := by
    intro b b' hb hb' hne hpb hqb hwb
    have hsub : ({p, q, w} : Finset V) ⊆ G.neighborFinset b ∩ A := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with hz | hz | hz
      · rw [hz]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b p).mpr hpb.symm, hpmem⟩
      · rw [hz]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b q).mpr hqb.symm, hqmem⟩
      · rw [hz]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b w).mpr hwb.symm, hwmem⟩
    have h3 : 3 ≤ degC G A b := by
      have hc := Finset.card_le_card hsub
      have hc3 : ({p, q, w} : Finset V).card = 3 := card_three_eq hpqne hpwne hqwne
      rw [degC]
      omega
    have hpair : ({b, b'} : Finset V) = C \ A := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> assumption
      · rw [Finset.card_pair hne, hBcard]
    have hsum2 : degC G A b + degC G A b' = 4 := by
      have hs := hsumB4
      rw [← hpair, Finset.sum_pair hne] at hs
      exact hs
    have hle1 : degC G A b' ≤ 1 := by omega
    have hle2 := degC_B_le_one (G := G) hBcard hb'
    have hsp := degC_split (G := G) (C := C) (A := A) hAsub b'
    have hbd' := hbd b' (Finset.mem_sdiff.mp hb').1 (Finset.mem_sdiff.mp hb').2
    omega
  intro x hx
  rw [hAeq] at hx
  rcases hβpBb with hp1 | hp2 <;> rcases hβqBb with hq1 | hq2
  · exfalso
    exact contr b1 b2 hb1B hb2B hb12 (by rw [← hp1]; exact hβpadj)
      (by rw [← hq1]; exact hβqadj) (hwall b1 hb1B)
  · exact pat_P3 G C hcard p m q w b1 b2 (hndK b1 b2 hb1B hb2B hb12)
      (hmemK b1 b2 hb1B hb2B) hpm hmq (by rw [← hp1]; exact hβpadj)
      (by rw [← hq2]; exact hβqadj) (hwall b1 hb1B) (hwall b2 hb2B) x hx
  · exact pat_P3 G C hcard p m q w b2 b1 (hndK b2 b1 hb2B hb1B hb12.symm)
      (hmemK b2 b1 hb2B hb1B) hpm hmq (by rw [← hp2]; exact hβpadj)
      (by rw [← hq1]; exact hβqadj) (hwall b2 hb2B) (hwall b1 hb1B) x hx
  · exfalso
    exact contr b2 b1 hb2B hb1B hb12.symm (by rw [← hp2]; exact hβpadj)
      (by rw [← hq2]; exact hβqadj) (hwall b2 hb2B)

/-! ## 6. The main 6-vertex theorem: four degree-2 vertices with an internal edge -/

/-- **`|deg-2 set| = 4` branch of `L6A''`**: `C` has `6` vertices, `A ⊆ C` is a `4`-set of
vertices of `degC = 2` that contains an edge, and every vertex of `C \ A` has `degC ≥ 3`.
Then every vertex of `A` starts a Hamilton path of `C`. -/
theorem six_deg2_four (G : SimpleGraph V) [DecidableRel G.Adj] (C A : Finset V)
    (hcard : C.card = 6) (hconn : IsConnectedSet G C)
    (hAsub : A ⊆ C) (hAcard : A.card = 4)
    (hdA : ∀ a ∈ A, degC G C a = 2)
    (hdB : ∀ b ∈ C, b ∉ A → 3 ≤ degC G C b)
    (hedge : ∃ z1 ∈ A, ∃ z2 ∈ A, G.Adj z1 z2)
    (x : V) (hxA : x ∈ A) : HamFromStart G C x := by
  classical
  obtain ⟨z1, hz1A, z2, hz2A, hz12⟩ := hedge
  have hz1ne : z1 ≠ z2 := hz12.ne
  have hA'card : ((A.erase z1).erase z2).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz1ne.symm, hz2A⟩),
      Finset.card_erase_of_mem hz1A, hAcard]
  obtain ⟨y1, y2, hy12, hA'eq⟩ := Finset.card_eq_two.mp hA'card
  have hy1m : y1 ∈ (A.erase z1).erase z2 := by rw [hA'eq]; simp
  have hy2m : y2 ∈ (A.erase z1).erase z2 := by rw [hA'eq]; simp
  have hy1A : y1 ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hy1m).2).2
  have hy2A : y2 ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hy2m).2).2
  have hy1z1 : y1 ≠ z1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy1m).2).1
  have hy1z2 : y1 ≠ z2 := (Finset.mem_erase.mp hy1m).1
  have hy2z1 : y2 ≠ z1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy2m).2).1
  have hy2z2 : y2 ≠ z2 := (Finset.mem_erase.mp hy2m).1
  have hAeq : A = {z1, z2, y1, y2} := by
    have hsub : A ⊆ ({z1, z2, y1, y2} : Finset V) := by
      intro t ht
      by_cases h1 : t = z1
      · simp [h1]
      · by_cases h2 : t = z2
        · simp [h2]
        · have htm : t ∈ (A.erase z1).erase z2 :=
            Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, ht⟩⟩
          rw [hA'eq, Finset.mem_insert, Finset.mem_singleton] at htm
          rcases htm with h | h <;> simp [h]
    have hcard4 : ({z1, z2, y1, y2} : Finset V).card = 4 :=
      card_four_eq hz1ne hy1z1.symm hy2z1.symm hy1z2.symm hy2z2.symm hy12
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard4, hAcard])
  -- the five indicator values
  have hzz1 : ¬ G.Adj z1 z1 := G.loopless.irrefl z1
  have hzz2 : ¬ G.Adj z2 z2 := G.loopless.irrefl z2
  have hzzy1 : ¬ G.Adj y1 y1 := G.loopless.irrefl y1
  have hzzy2 : ¬ G.Adj y2 y2 := G.loopless.irrefl y2
  set e11 : ℕ := if G.Adj z1 y1 then 1 else 0 with he11
  set e12 : ℕ := if G.Adj z1 y2 then 1 else 0 with he12
  set e21 : ℕ := if G.Adj z2 y1 then 1 else 0 with he21
  set e22 : ℕ := if G.Adj z2 y2 then 1 else 0 with he22
  set ew : ℕ := if G.Adj y1 y2 then 1 else 0 with hew
  have c11 : (if G.Adj y1 z1 then (1 : ℕ) else 0) = e11 := by
    rw [he11]
    by_cases h : G.Adj z1 y1
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun hh => h hh.symm)]
  have c21 : (if G.Adj y1 z2 then (1 : ℕ) else 0) = e21 := by
    rw [he21]
    by_cases h : G.Adj z2 y1
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun hh => h hh.symm)]
  have c12 : (if G.Adj y2 z1 then (1 : ℕ) else 0) = e12 := by
    rw [he12]
    by_cases h : G.Adj z1 y2
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun hh => h hh.symm)]
  have c22 : (if G.Adj y2 z2 then (1 : ℕ) else 0) = e22 := by
    rw [he22]
    by_cases h : G.Adj z2 y2
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun hh => h hh.symm)]
  have cw : (if G.Adj y2 y1 then (1 : ℕ) else 0) = ew := by
    rw [hew]
    by_cases h : G.Adj y1 y2
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun hh => h hh.symm)]
  -- the `A`-degrees of `z1, z2, y1, y2` in terms of the indicators
  have hdA1 : degC G A z1 = 1 + e11 + e12 := by
    rw [degC_eq_sum, hAeq,
      sum_four (f := fun y => if G.Adj z1 y then (1 : ℕ) else 0) hz1ne hy1z1.symm
        hy2z1.symm hy1z2.symm hy2z2.symm hy12, he11, he12]
    simp [hzz1, hz12]
  have hdA2 : degC G A z2 = 1 + e21 + e22 := by
    rw [degC_eq_sum, hAeq,
      sum_four (f := fun y => if G.Adj z2 y then (1 : ℕ) else 0) hz1ne hy1z1.symm
        hy2z1.symm hy1z2.symm hy2z2.symm hy12, he21, he22]
    simp [hzz2, hz12.symm]
  have hdA3 : degC G A y1 = e11 + e21 + ew := by
    rw [degC_eq_sum, hAeq,
      sum_four (f := fun y => if G.Adj y1 y then (1 : ℕ) else 0) hz1ne hy1z1.symm
        hy2z1.symm hy1z2.symm hy2z2.symm hy12, c11, c21, hew]
    simp [hzzy1]
  have hdA4 : degC G A y2 = e12 + e22 + ew := by
    rw [degC_eq_sum, hAeq,
      sum_four (f := fun y => if G.Adj y2 y then (1 : ℕ) else 0) hz1ne hy1z1.symm
        hy2z1.symm hy1z2.symm hy2z2.symm hy12, c12, c22, cw]
    simp [hzzy2]
  -- splitting the `C`-degrees
  have hsplit2 : ∀ a ∈ A, degC G A a + degC G (C \ A) a = 2 := by
    intro a ha
    have h := degC_split (G := G) (C := C) (A := A) hAsub a
    have h2 := hdA a ha
    omega
  have hsumA : ∑ a ∈ A, degC G A a
      = degC G A z1 + degC G A z2 + degC G A y1 + degC G A y2 := by
    have h := sum_four (f := fun a => degC G A a) hz1ne hy1z1.symm hy2z1.symm hy1z2.symm
      hy2z2.symm hy12
    rw [← hAeq] at h
    exact h
  have hsumB : ∑ a ∈ A, degC G (C \ A) a
      = 8 - (degC G A z1 + degC G A z2 + degC G A y1 + degC G A y2) := by
    have h1 : ∑ a ∈ A, (degC G A a + degC G (C \ A) a) = 8 := by
      have h2 : ∑ a ∈ A, (degC G A a + degC G (C \ A) a) = ∑ a ∈ A, (2 : ℕ) :=
        Finset.sum_congr rfl (fun a ha => hsplit2 a ha)
      rw [h2, Finset.sum_const, smul_eq_mul, hAcard]
    rw [Finset.sum_add_distrib] at h1
    omega
  have hBcard : (C \ A).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAsub, hcard, hAcard]
  have hsumC6 : 6 ≤ ∑ b ∈ (C \ A), degC G C b := by
    have h1 : ∀ b ∈ (C \ A), 3 ≤ degC G C b := by
      intro b hb
      exact hdB b (Finset.mem_sdiff.mp hb).1 (Finset.mem_sdiff.mp hb).2
    calc 6 = (C \ A).card * 3 := by rw [hBcard]
      _ = ∑ b ∈ (C \ A), (3 : ℕ) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ b ∈ (C \ A), degC G C b := Finset.sum_le_sum h1
  have hsplitB : ∑ b ∈ (C \ A), degC G C b
      = (∑ b ∈ (C \ A), degC G A b) + (∑ b ∈ (C \ A), degC G (C \ A) b) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun b hb => degC_split (G := G) (C := C) (A := A) hAsub b)
  have hleB : ∑ b ∈ (C \ A), degC G (C \ A) b ≤ 2 := by
    have hB2 : ∀ b ∈ C \ A, degC G (C \ A) b ≤ 1 := fun b hb => degC_B_le_one (G := G) hBcard hb
    calc ∑ b ∈ (C \ A), degC G (C \ A) b ≤ ∑ b ∈ (C \ A), (1 : ℕ) :=
          Finset.sum_le_sum hB2
      _ = (C \ A).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ = 2 := hBcard
  have hswap : ∑ b ∈ (C \ A), degC G A b = ∑ a ∈ A, degC G (C \ A) a :=
    (degC_swap G A (C \ A)).symm
  have hbound : ∑ a ∈ A, degC G A a ≤ 4 := by omega
  have hfive : e11 + e12 + e21 + e22 + ew ≤ 1 := by
    have h := hbound
    rw [hsumA, hdA1, hdA2, hdA3, hdA4] at h
    omega
  -- case analysis on the five possible edges of `A`
  by_cases h11 : G.Adj z1 y1
  · have he11v : e11 = 1 := by rw [he11]; exact if_pos h11
    have he12v : e12 = 0 := by omega
    have he21v : e21 = 0 := by omega
    have he22v : e22 = 0 := by omega
    have hewv : ew = 0 := by omega
    have hdp : degC G (C \ A) y1 = 1 := by
      have h := hsplit2 y1 hy1A
      rw [hdA3] at h
      omega
    have hdm : degC G (C \ A) z1 = 0 := by
      have h := hsplit2 z1 hz1A
      rw [hdA1] at h
      omega
    have hdq : degC G (C \ A) z2 = 1 := by
      have h := hsplit2 z2 hz2A
      rw [hdA2] at h
      omega
    have hdw : degC G (C \ A) y2 = 2 := by
      have h := hsplit2 y2 hy2A
      rw [hdA4] at h
      omega
    have eA : A = {y1, z1, z2, y2} := by
      rw [hAeq]
      ext t
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> intro h <;> rcases h with (h | h | h | h) <;> simp [h]
    exact six_case_P3 G C A hcard hAsub hAcard hdB y1 z1 z2 y2 eA h11.symm hz12
      hdp hdq hdw hdm x hxA
  · by_cases h12' : G.Adj z1 y2
    · have he11v : e11 = 0 := by rw [he11]; exact if_neg h11
      have he12v : e12 = 1 := by rw [he12]; exact if_pos h12'
      have he21v : e21 = 0 := by omega
      have he22v : e22 = 0 := by omega
      have hewv : ew = 0 := by omega
      have hdp : degC G (C \ A) y2 = 1 := by
        have h := hsplit2 y2 hy2A
        rw [hdA4] at h
        omega
      have hdm : degC G (C \ A) z1 = 0 := by
        have h := hsplit2 z1 hz1A
        rw [hdA1] at h
        omega
      have hdq : degC G (C \ A) z2 = 1 := by
        have h := hsplit2 z2 hz2A
        rw [hdA2] at h
        omega
      have hdw : degC G (C \ A) y1 = 2 := by
        have h := hsplit2 y1 hy1A
        rw [hdA3] at h
        omega
      have eA : A = {y2, z1, z2, y1} := by
        rw [hAeq]
        ext t
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> intro h <;> rcases h with (h | h | h | h) <;> simp [h]
      exact six_case_P3 G C A hcard hAsub hAcard hdB y2 z1 z2 y1 eA h12'.symm hz12
        hdp hdq hdw hdm x hxA
    · by_cases h21 : G.Adj z2 y1
      · have he11v : e11 = 0 := by rw [he11]; exact if_neg h11
        have he12v : e12 = 0 := by rw [he12]; exact if_neg h12'
        have he21v : e21 = 1 := by rw [he21]; exact if_pos h21
        have he22v : e22 = 0 := by omega
        have hewv : ew = 0 := by omega
        have hdp : degC G (C \ A) y1 = 1 := by
          have h := hsplit2 y1 hy1A
          rw [hdA3] at h
          omega
        have hdm : degC G (C \ A) z2 = 0 := by
          have h := hsplit2 z2 hz2A
          rw [hdA2] at h
          omega
        have hdq : degC G (C \ A) z1 = 1 := by
          have h := hsplit2 z1 hz1A
          rw [hdA1] at h
          omega
        have hdw : degC G (C \ A) y2 = 2 := by
          have h := hsplit2 y2 hy2A
          rw [hdA4] at h
          omega
        have eA : A = {y1, z2, z1, y2} := by
          rw [hAeq]
          ext t
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> intro h <;> rcases h with (h | h | h | h) <;> simp [h]
        exact six_case_P3 G C A hcard hAsub hAcard hdB y1 z2 z1 y2 eA h21.symm hz12.symm
          hdp hdq hdw hdm x hxA
      · by_cases h22 : G.Adj z2 y2
        · have he11v : e11 = 0 := by rw [he11]; exact if_neg h11
          have he12v : e12 = 0 := by rw [he12]; exact if_neg h12'
          have he21v : e21 = 0 := by rw [he21]; exact if_neg h21
          have he22v : e22 = 1 := by rw [he22]; exact if_pos h22
          have hewv : ew = 0 := by omega
          have hdp : degC G (C \ A) y2 = 1 := by
            have h := hsplit2 y2 hy2A
            rw [hdA4] at h
            omega
          have hdm : degC G (C \ A) z2 = 0 := by
            have h := hsplit2 z2 hz2A
            rw [hdA2] at h
            omega
          have hdq : degC G (C \ A) z1 = 1 := by
            have h := hsplit2 z1 hz1A
            rw [hdA1] at h
            omega
          have hdw : degC G (C \ A) y1 = 2 := by
            have h := hsplit2 y1 hy1A
            rw [hdA3] at h
            omega
          have eA : A = {y2, z2, z1, y1} := by
            rw [hAeq]
            ext t
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> intro h <;> rcases h with (h | h | h | h) <;> simp [h]
          exact six_case_P3 G C A hcard hAsub hAcard hdB y2 z2 z1 y1 eA h22.symm hz12.symm
            hdp hdq hdw hdm x hxA
        · by_cases hw : G.Adj y1 y2
          · have he11v : e11 = 0 := by rw [he11]; exact if_neg h11
            have he12v : e12 = 0 := by rw [he12]; exact if_neg h12'
            have he21v : e21 = 0 := by rw [he21]; exact if_neg h21
            have he22v : e22 = 0 := by rw [he22]; exact if_neg h22
            have hewv : ew = 1 := by rw [hew]; exact if_pos hw
            have hd1 : degC G (C \ A) z1 = 1 := by
              have h := hsplit2 z1 hz1A
              rw [hdA1] at h
              omega
            have hd2 : degC G (C \ A) z2 = 1 := by
              have h := hsplit2 z2 hz2A
              rw [hdA2] at h
              omega
            have hd3 : degC G (C \ A) y1 = 1 := by
              have h := hsplit2 y1 hy1A
              rw [hdA3] at h
              omega
            have hd4 : degC G (C \ A) y2 = 1 := by
              have h := hsplit2 y2 hy2A
              rw [hdA4] at h
              omega
            exact six_case_IIa G C A hcard hAsub hAcard hdB z1 z2 y1 y2 hAeq hz12 hw
              hd1 hd2 hd3 hd4 x hxA
          · have he11v : e11 = 0 := by rw [he11]; exact if_neg h11
            have he12v : e12 = 0 := by rw [he12]; exact if_neg h12'
            have he21v : e21 = 0 := by rw [he21]; exact if_neg h21
            have he22v : e22 = 0 := by rw [he22]; exact if_neg h22
            have hewv : ew = 0 := by rw [hew]; exact if_neg hw
            have hd1 : degC G (C \ A) z1 = 1 := by
              have h := hsplit2 z1 hz1A
              rw [hdA1] at h
              omega
            have hd2 : degC G (C \ A) z2 = 1 := by
              have h := hsplit2 z2 hz2A
              rw [hdA2] at h
              omega
            have hd3 : degC G (C \ A) y1 = 2 := by
              have h := hsplit2 y1 hy1A
              rw [hdA3] at h
              omega
            have hd4 : degC G (C \ A) y2 = 2 := by
              have h := hsplit2 y2 hy2A
              rw [hdA4] at h
              omega
            exact six_case_I G C A hcard hAsub hAcard z1 z2 y1 y2 hAeq hz12 hd1 hd2 hd3 hd4
              x hxA

/-! ## 7. `L6A''` — the 6-vertex lemma of ROUND 18 -/

/-- **`L6A''`**: `K` has `6` vertices and is connected, `min degC ≥ 2`, `x ∈ K` has
`degC x = 2`, at most four vertices of `K` have `degC = 2`, and if there are four of them
then two of them are adjacent. Then `x` starts a Hamilton path of `K`. -/
theorem six_deg2_L6A (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset V)
    (hcard : K.card = 6) (hconn : IsConnectedSet G K)
    (hmin : ∀ z ∈ K, 2 ≤ degC G K z)
    (x : V) (hxK : x ∈ K) (hx2 : degC G K x = 2)
    (hDle : (Finset.univ.filter (fun z : V => z ∈ K ∧ degC G K z = 2)).card ≤ 4)
    (hedge : (Finset.univ.filter (fun z : V => z ∈ K ∧ degC G K z = 2)).card = 4 →
      ∃ z1 z2, z1 ∈ K ∧ z2 ∈ K ∧ degC G K z1 = 2 ∧ degC G K z2 = 2 ∧ G.Adj z1 z2) :
    HamFromStart G K x := by
  classical
  set D : Finset V := Finset.univ.filter (fun z : V => z ∈ K ∧ degC G K z = 2) with hDdef
  by_cases hD3 : D.card ≤ 3
  · exact hamFromStart_of_card_six_deg2 G K hcard hconn hmin x hxK hx2 hD3
  · have hD4 : D.card = 4 := by omega
    obtain ⟨z1, z2, hz1K, hz2K, hz1d, hz2d, hadj⟩ := hedge hD4
    have hDsub : D ⊆ K := by
      intro z hz
      rw [hDdef] at hz
      exact (Finset.mem_filter.mp hz).2.1
    have hD2 : ∀ a ∈ D, degC G K a = 2 := by
      intro a ha
      rw [hDdef] at ha
      exact (Finset.mem_filter.mp ha).2.2
    have hD3' : ∀ b ∈ K, b ∉ D → 3 ≤ degC G K b := by
      intro b hbK hbD
      have h2 := hmin b hbK
      have hne : degC G K b ≠ 2 := by
        intro h
        exact hbD (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbK, h⟩)
      omega
    have hz1D : z1 ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ z1, hz1K, hz1d⟩
    have hz2D : z2 ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ z2, hz2K, hz2d⟩
    have hxD : x ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxK, hx2⟩
    exact six_deg2_four G K D hcard hconn hDsub hD4 hD2 hD3' ⟨z1, hz1D, z2, hz2D, hadj⟩ x hxD

/-! ## 8. The structural statement (S) and `SevenB_e01` -/

/-- **(S)**: in the residual 7-vertex configuration (`A` has an isolated vertex), there is a
vertex `a ∈ A` whose two neighbours lie in `B = C1 \ A`, such that `C1.erase a` is connected,
some `C`-neighbour `x` of `a` has `degC = 3`, and `C1.erase a` has at most four degree-2
vertices, with an edge between two of them in the case of exactly four. -/
def SevenB_S (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ C1 : Finset V, C1.card = 7 → IsConnectedSet G C1 →
    ∀ A : Finset V, A ⊆ C1 → A.card = 3 →
      (∀ a ∈ A, degC G C1 a = 2) →
      (∀ b ∈ C1, b ∉ A → 3 ≤ degC G C1 b) →
      (∀ x ∈ A, ∀ y ∈ C1, G.Adj x y →
        ∃ b ∈ C1, b ∉ A ∧ ¬ G.Adj x b ∧ ¬ G.Adj y b) →
      (∃ a ∈ A, ∀ b ∈ A, b ≠ a → ¬ G.Adj a b) →
      ∃ a ∈ A,
        (∀ w ∈ C1, w ≠ a → G.Adj a w → w ∈ C1 \ A) ∧
        IsConnectedSet G (C1.erase a) ∧
        (∃ x ∈ C1.erase a, G.Adj a x ∧ degC G C1 x = 3) ∧
        (Finset.univ.filter (fun z : V => z ∈ C1.erase a ∧
            degC G (C1.erase a) z = 2)).card ≤ 4 ∧
        ((Finset.univ.filter (fun z : V => z ∈ C1.erase a ∧
            degC G (C1.erase a) z = 2)).card = 4 →
          ∃ z1 z2, z1 ∈ C1.erase a ∧ z2 ∈ C1.erase a ∧
            degC G (C1.erase a) z1 = 2 ∧ degC G (C1.erase a) z2 = 2 ∧ G.Adj z1 z2)

/-- **`SevenB_e01` from (S)**, via `L6A''`. -/
theorem sevenB_e01_of_S (G : SimpleGraph V) [DecidableRel G.Adj] (h : SevenB_S G) :
    SevenB_e01 G := by
  classical
  intro C1 hcard7 hconn A hAsub hA3 hd2A hd3B hnd hiso
  obtain ⟨a, haA, hnb, hconnK, ⟨x, hxK, hax, hx3⟩, hDle, hDedge⟩ :=
    h C1 hcard7 hconn A hAsub hA3 hd2A hd3B hnd hiso
  have haC : a ∈ C1 := hAsub haA
  have hcardK : (C1.erase a).card = 6 := by
    rw [Finset.card_erase_of_mem haC, hcard7]
  have hnoA : ∀ z ∈ A, z ≠ a → ¬ G.Adj a z := by
    intro z hzA hza hadj
    exact (Finset.mem_sdiff.mp (hnb z (hAsub hzA) hza hadj)).2 hzA
  have hmin : ∀ z ∈ C1.erase a, 2 ≤ degC G (C1.erase a) z := by
    intro z hzK
    obtain ⟨hza, hzC⟩ := Finset.mem_erase.mp hzK
    by_cases hzA : z ∈ A
    · rw [degC_erase_eq (C1 := C1) (a := a) (z := z) (G := G)
        (fun hh => hnoA z hzA hza hh.symm)]
      rw [hd2A z hzA]
    · by_cases hadj : G.Adj z a
      · rw [degC_erase_eq_sub (C1 := C1) haC hadj]
        have h3 := hd3B z hzC hzA
        omega
      · rw [degC_erase_eq (C1 := C1) (a := a) (z := z) (G := G) hadj]
        have h3 := hd3B z hzC hzA
        omega
  have hx2 : degC G (C1.erase a) x = 2 := by
    rw [degC_erase_eq_sub (C1 := C1) (a := a) (z := x) haC hax.symm]
    omega
  have hgood : HamFromStart G (C1.erase a) x :=
    six_deg2_L6A G (C1.erase a) hcardK hconnK hmin x hxK hx2 hDle hDedge
  exact ⟨a, haA, hamFromStart_prepend_gen C1 a x (by omega) haC hax hgood⟩

/-! ## 9. Interfaces -/

/-- **`h9` from (S)** (`SevenP3`, `SixEndpoint`, `SevenB`'s `e(A) = 2` case and `L6A''` are
unconditional). -/
theorem h9_of_S (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (hB : SevenB_S G) :
    ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → Fintype.card V ≤ 9 →
      ¬ RuleC G C1 u → HasHamPathFromNuCellA G C1 u :=
  h9_of_e01 G z (sevenB_e01_of_S G hB)

/-- **`PosaResidualMin` from (S), `hbig` and `StepLowPath`.** -/
theorem posaResidualMin_of_S (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (hB : SevenB_S G)
    (hbig : ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → 10 ≤ Fintype.card V →
      ¬ HasHamPathFromNuCellA G C1 u →
      (∃ w ∈ C1, PathCoversMissing G C1 u w) → RuleC G C1 u)
    (hLow : StepLowPath G z) : PosaResidualMin G z :=
  posaResidualMin_of_e01 G z (sevenB_e01_of_S G hB) hbig hLow

/-- **s3 window closure from (S), `hbig` and `StepLowPath`.** -/
theorem delZ_s3_9to13_of_S [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn9 : 9 ≤ Fintype.card V) (hn13 : Fintype.card V ≤ 13)
    (hnot2 : ¬ IsTwoConnected G)
    (hB : SevenB_S G)
    (hbig : ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → 10 ≤ Fintype.card V →
      ¬ HasHamPathFromNuCellA G C1 u →
      (∃ w ∈ C1, PathCoversMissing G C1 u w) → RuleC G C1 u)
    (hLow : StepLowPath G z) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G :=
  delZ_s3_9to13_of_e01 G hConn z hrest hdz hn9 hn13 hnot2 (sevenB_e01_of_S G hB) hbig hLow

end WOWII190
