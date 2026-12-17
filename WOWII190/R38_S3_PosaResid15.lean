import WOWII190.R38_S3_PosaResid14

/-!
# R38_S3_PosaResid15.lean — s3 wrap-up (session 14)

Partial progress on `SevenB` (`R38_S3_PosaResid7`).

* `sixLeaf_good` — a 6-vertex lemma: if `x` and `y` are leaves of `C` (`degC = 1`) with
  distinct `C`-neighbours and every other vertex of `C` has `degC ≥ 3`, then `x` starts a
  Hamilton path of `C`.
* `walk_mem_closed` / `not_closed_of_connected` — a nonempty proper closed subset of a
  connected `C1` is impossible (used to rule out `A` being a triangle).
* `sevenB_case_two` — `SevenB` holds whenever `A` spans two edges (a path `a1 - a2 - a3`).
* `SevenB_e01` — the remaining case (`A` has an isolated vertex, i.e. `A` spans ≤ 1 edge).
* `sevenB_all_of_e01` — `∀ C1, SevenB G C1` from `SevenB_e01 G`.
* `h9_of_e01`, `posaResidualMin_of_e01`, `delZ_s3_9to13_of_e01` — the `R38_S3_PosaResid11`
  interfaces with `SevenB` replaced by the single remaining obligation `SevenB_e01`
  (`SevenP3` and `SevenMin3` are unconditional).

0 sorry, 0 native_decide, no new axioms.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. List helpers -/

lemma chain6 {G : SimpleGraph V} {a b c d e f : V} (h1 : G.Adj a b) (h2 : G.Adj b c)
    (h3 : G.Adj c d) (h4 : G.Adj d e) (h5 : G.Adj e f) :
    ([a, b, c, d, e, f] : List V).IsChain G.Adj := by
  simp [List.isChain_cons_cons, h1, h2, h3, h4, h5]

lemma nodup6 {a b c d e f : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : a ≠ e)
    (h5 : a ≠ f) (h6 : b ≠ c) (h7 : b ≠ d) (h8 : b ≠ e) (h9 : b ≠ f)
    (h10 : c ≠ d) (h11 : c ≠ e) (h12 : c ≠ f) (h13 : d ≠ e) (h14 : d ≠ f) (h15 : e ≠ f) :
    ([a, b, c, d, e, f] : List V).Nodup := by
  simp [List.nodup_cons, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

/-! ## 2. Six vertices: two leaves with distinct neighbours -/

/-- Six vertices: `x` and `y` are leaves of `C` (`degC = 1`) with distinct `C`-neighbours
`p ≠ q`, every other vertex of `C` has `degC ≥ 3`; then `x` starts a Hamilton path of `C`. -/
theorem sixLeaf_good (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (hcard : C.card = 6)
    (x y p q : V) (hxC : x ∈ C) (hyC : y ∈ C) (hpC : p ∈ C) (hqC : q ∈ C)
    (hxp : G.Adj x p) (hyq : G.Adj y q)
    (hxy : x ≠ y) (hxpne : x ≠ p) (hxq : x ≠ q) (hyp : y ≠ p) (hyqne : y ≠ q) (hpq : p ≠ q)
    (hdx : degC G C x = 1) (hdy : degC G C y = 1)
    (hrest : ∀ z ∈ C, z ≠ x → z ≠ y → 3 ≤ degC G C z) :
    HamFromStart G C x := by
  classical
  -- the unique `C`-neighbour of `x` is `p`
  have hNx : G.neighborFinset x ∩ C = {p} := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (show (G.neighborFinset x ∩ C).card = 1 from hdx)
    have hpw : p ∈ G.neighborFinset x ∩ C :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x p).mpr hxp, hpC⟩
    rw [hw, Finset.mem_singleton] at hpw
    rw [← hpw] at hw
    exact hw
  have hNy : G.neighborFinset y ∩ C = {q} := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (show (G.neighborFinset y ∩ C).card = 1 from hdy)
    have hqw : q ∈ G.neighborFinset y ∩ C :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y q).mpr hyq, hqC⟩
    rw [hw, Finset.mem_singleton] at hqw
    rw [← hqw] at hw
    exact hw
  -- the four-set `{x, y, p, q}` has card 4
  have hSsub : ({x, y, p, q} : Finset V) ⊆ C := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h | h | h
    · rw [h]; exact hxC
    · rw [h]; exact hyC
    · rw [h]; exact hpC
    · rw [h]; exact hqC
  have hS4 : ({x, y, p, q} : Finset V).card = 4 := by
    have h1 : x ∉ ({y, p, q} : Finset V) := by simp [hxy, hxpne, hxq]
    have h2 : y ∉ ({p, q} : Finset V) := by simp [hyp, hyqne]
    have h3 : p ∉ ({q} : Finset V) := by simp [hpq]
    rw [show ({x, y, p, q} : Finset V) = insert x (insert y (insert p {q})) from rfl,
      Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_singleton]
  -- the remaining two vertices
  set D : Finset V := C \ {x, y, p, q} with hDdef
  have hDcard : D.card = 2 := by
    rw [hDdef, Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, hcard, hS4]
  obtain ⟨u, v, huv, hDeq⟩ := Finset.card_eq_two.mp hDcard
  have huD : u ∈ D := by rw [hDeq]; simp
  have hvD : v ∈ D := by rw [hDeq]; simp
  have huC : u ∈ C := (Finset.mem_sdiff.mp huD).1
  have hvC : v ∈ C := (Finset.mem_sdiff.mp hvD).1
  have hus : u ∉ ({x, y, p, q} : Finset V) := (Finset.mem_sdiff.mp huD).2
  have hvs : v ∉ ({x, y, p, q} : Finset V) := (Finset.mem_sdiff.mp hvD).2
  have hux : u ≠ x := fun h => hus (by simp [h])
  have huy : u ≠ y := fun h => hus (by simp [h])
  have hupne : u ≠ p := fun h => hus (by simp [h])
  have huq : u ≠ q := fun h => hus (by simp [h])
  have hvx : v ≠ x := fun h => hvs (by simp [h])
  have hvy : v ≠ y := fun h => hvs (by simp [h])
  have hvp : v ≠ p := fun h => hvs (by simp [h])
  have hvq : v ≠ q := fun h => hvs (by simp [h])
  -- `C = {x, y, p, q} ∪ {u, v}`
  have hCeq : C = ({x, y, p, q} : Finset V) ∪ {u, v} := by
    rw [← hDeq, hDdef]
    exact (Finset.union_sdiff_of_subset hSsub).symm
  have hmemC : ∀ z ∈ C, z = x ∨ z = y ∨ z = p ∨ z = q ∨ z = u ∨ z = v := by
    intro z hz
    rw [hCeq] at hz
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    tauto
  -- `N(u) ∩ C ⊆ {p, q, v}`
  have hNu_sub : G.neighborFinset u ∩ C ⊆ ({p, q, v} : Finset V) := by
    intro z hz
    obtain ⟨hzN, hzC⟩ := Finset.mem_inter.mp hz
    have huz : G.Adj u z := (G.mem_neighborFinset u z).mp hzN
    have hzu : z ≠ u := huz.ne.symm
    rcases hmemC z hzC with h | h | h | h | h | h
    · exfalso
      rw [h] at huz
      have hmem : u ∈ G.neighborFinset x ∩ C :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x u).mpr huz.symm, huC⟩
      rw [hNx, Finset.mem_singleton] at hmem
      exact hupne hmem
    · exfalso
      rw [h] at huz
      have hmem : u ∈ G.neighborFinset y ∩ C :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y u).mpr huz.symm, huC⟩
      rw [hNy, Finset.mem_singleton] at hmem
      exact huq hmem
    · rw [h]; simp
    · rw [h]; simp
    · exact (hzu h).elim
    · rw [h]; simp
  have hpqv3 : ({p, q, v} : Finset V).card = 3 := by
    have h1 : p ∉ ({q, v} : Finset V) := by simp [hpq, hvp.symm]
    have h2 : q ∉ ({v} : Finset V) := by simp [hvq.symm]
    rw [show ({p, q, v} : Finset V) = insert p (insert q {v}) from rfl,
      Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
  have hNu_eq : G.neighborFinset u ∩ C = {p, q, v} :=
    Finset.eq_of_subset_of_card_le hNu_sub
      (by rw [hpqv3]; exact hrest u huC hux huy)
  have hUp : G.Adj u p := by
    have h : p ∈ G.neighborFinset u ∩ C := by rw [hNu_eq]; simp
    exact (G.mem_neighborFinset u p).mp (Finset.mem_inter.mp h).1
  have hUv : G.Adj u v := by
    have h : v ∈ G.neighborFinset u ∩ C := by rw [hNu_eq]; simp
    exact (G.mem_neighborFinset u v).mp (Finset.mem_inter.mp h).1
  -- `N(v) ∩ C ⊆ {p, q, u}`
  have hNv_sub : G.neighborFinset v ∩ C ⊆ ({p, q, u} : Finset V) := by
    intro z hz
    obtain ⟨hzN, hzC⟩ := Finset.mem_inter.mp hz
    have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp hzN
    have hzv : z ≠ v := hvz.ne.symm
    rcases hmemC z hzC with h | h | h | h | h | h
    · exfalso
      rw [h] at hvz
      have hmem : v ∈ G.neighborFinset x ∩ C :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x v).mpr hvz.symm, hvC⟩
      rw [hNx, Finset.mem_singleton] at hmem
      exact hvp hmem
    · exfalso
      rw [h] at hvz
      have hmem : v ∈ G.neighborFinset y ∩ C :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y v).mpr hvz.symm, hvC⟩
      rw [hNy, Finset.mem_singleton] at hmem
      exact hvq hmem
    · rw [h]; simp
    · rw [h]; simp
    · rw [h]; simp
    · exact (hzv h).elim
  have hpqu3 : ({p, q, u} : Finset V).card = 3 := by
    have h1 : p ∉ ({q, u} : Finset V) := by simp [hpq, hupne.symm]
    have h2 : q ∉ ({u} : Finset V) := by simp [huq.symm]
    rw [show ({p, q, u} : Finset V) = insert p (insert q {u}) from rfl,
      Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
  have hNv_eq : G.neighborFinset v ∩ C = {p, q, u} :=
    Finset.eq_of_subset_of_card_le hNv_sub
      (by rw [hpqu3]; exact hrest v hvC hvx hvy)
  have hVq : G.Adj v q := by
    have h : q ∈ G.neighborFinset v ∩ C := by rw [hNv_eq]; simp
    exact (G.mem_neighborFinset v q).mp (Finset.mem_inter.mp h).1
  -- assemble the list `[x, p, u, v, q, y]`
  have hchain : ([x, p, u, v, q, y] : List V).IsChain G.Adj :=
    chain6 hxp hUp.symm hUv hVq hyq.symm
  have hnodup : ([x, p, u, v, q, y] : List V).Nodup :=
    nodup6 hxpne hux.symm hvx.symm hxq hxy hupne.symm hvp.symm hpq hyp.symm
      huv huq huy hvq hvy hyqne.symm
  have hsub : ∀ z ∈ ([x, p, u, v, q, y] : List V), z ∈ C := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with h | h | h | h | h | h
    · rw [h]; exact hxC
    · rw [h]; exact hpC
    · rw [h]; exact huC
    · rw [h]; exact hvC
    · rw [h]; exact hqC
    · rw [h]; exact hyC
  have hlen : ([x, p, u, v, q, y] : List V).length = C.card := by
    simp [hcard]
  exact hamFromStart_of_list G C [x, p, u, v, q, y] hnodup hchain hsub hlen rfl

/-! ## 3. A proper closed subset of a connected `C1` is impossible -/

lemma walk_mem_closed (G : SimpleGraph V) (A C1 : Finset V)
    (hclosed : ∀ a ∈ A, ∀ w : V, G.Adj a w → w ∈ C1 → w ∈ A) :
    ∀ {u v : V} (p : G.Walk u v), u ∈ A → (∀ w ∈ p.support, w ∈ C1) → v ∈ A
  | _, _, .nil, hu, _ => hu
  | u, _, .cons (v := v) hadj rest, hu, hsupp =>
      have hvC : v ∈ C1 :=
        hsupp v (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))
      walk_mem_closed G A C1 hclosed rest (hclosed u hu v hadj hvC)
        (fun z hz => hsupp z (List.mem_cons_of_mem _ hz))

/-- A nonempty proper subset of a connected set that is closed under `C1`-adjacency cannot
exist. -/
lemma not_closed_of_connected (G : SimpleGraph V) [DecidableRel G.Adj] (C1 A : Finset V)
    (hconn : IsConnectedSet G C1) (hAsub : A ⊆ C1) (hAne : A ≠ C1) (hApos : A.Nonempty)
    (hclosed : ∀ a ∈ A, ∀ w : V, G.Adj a w → w ∈ C1 → w ∈ A) : False := by
  classical
  have hx : ∃ x, x ∈ C1 ∧ x ∉ A := by
    by_contra hcon
    push_neg at hcon
    exact hAne (Finset.Subset.antisymm hAsub hcon)
  obtain ⟨x, hxC, hxA⟩ := hx
  obtain ⟨a, haA⟩ := hApos
  obtain ⟨p, hpsupp⟩ := hconn.2 a (hAsub haA) x hxC
  exact hxA (walk_mem_closed G A C1 hclosed p haA hpsupp)

/-! ## 4. `SevenB` in the case that `A` spans two edges -/

/-- `SevenB` when `A = {a1, a2, a3}` with `a1 ~ a2 ~ a3`: then `a2` starts a Hamilton path. -/
theorem sevenB_case_two (G : SimpleGraph V) [DecidableRel G.Adj] (C1 A : Finset V)
    (hcard7 : C1.card = 7) (hconn : IsConnectedSet G C1)
    (hAsub : A ⊆ C1) (hA3 : A.card = 3)
    (hd2A : ∀ a ∈ A, degC G C1 a = 2)
    (hd3B : ∀ b ∈ C1, b ∉ A → 3 ≤ degC G C1 b)
    (hnd : ∀ x ∈ A, ∀ y ∈ C1, G.Adj x y → ∃ b ∈ C1, b ∉ A ∧ ¬ G.Adj x b ∧ ¬ G.Adj y b)
    (a1 a2 a3 : V) (ha1A : a1 ∈ A) (ha2A : a2 ∈ A) (ha3A : a3 ∈ A)
    (hAeq : A = {a1, a2, a3})
    (h12 : G.Adj a1 a2) (h23 : G.Adj a2 a3)
    (h12ne : a1 ≠ a2) (h23ne : a2 ≠ a3) (h13ne : a1 ≠ a3) :
    ∃ a ∈ A, HamFromStart G C1 a := by
  classical
  have ha1C : a1 ∈ C1 := hAsub ha1A
  have ha2C : a2 ∈ C1 := hAsub ha2A
  have ha3C : a3 ∈ C1 := hAsub ha3A
  -- `N(a2) ∩ C1 = {a1, a3}`
  have hN2sub : ({a1, a3} : Finset V) ⊆ G.neighborFinset a2 ∩ C1 := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h
    · rw [h]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a2 a1).mpr h12.symm, ha1C⟩
    · rw [h]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a2 a3).mpr h23, ha3C⟩
  have hN2eq : G.neighborFinset a2 ∩ C1 = {a1, a3} := by
    symm
    refine Finset.eq_of_subset_of_card_le hN2sub ?_
    rw [show (G.neighborFinset a2 ∩ C1).card = 2 from hd2A a2 ha2A, Finset.card_pair h13ne]
  have ha2_not : ∀ z ∈ C1, z ≠ a1 → z ≠ a3 → ¬ G.Adj a2 z := by
    intro z hz hz1 hz3 hadj
    have hmem : z ∈ G.neighborFinset a2 ∩ C1 :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a2 z).mpr hadj, hz⟩
    rw [hN2eq, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact hz1 h
    · exact hz3 h
  -- `A` is not a triangle: otherwise `A` is closed in `C1`
  have hna13 : ¬ G.Adj a1 a3 := by
    intro hadj13
    have hN1 : G.neighborFinset a1 ∩ C1 = {a2, a3} := by
      have hsub : ({a2, a3} : Finset V) ⊆ G.neighborFinset a1 ∩ C1 := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h
        · rw [h]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a1 a2).mpr h12, ha2C⟩
        · rw [h]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a1 a3).mpr hadj13, ha3C⟩
      symm
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [show (G.neighborFinset a1 ∩ C1).card = 2 from hd2A a1 ha1A, Finset.card_pair h23ne]
    have hN3 : G.neighborFinset a3 ∩ C1 = {a2, a1} := by
      have hsub : ({a2, a1} : Finset V) ⊆ G.neighborFinset a3 ∩ C1 := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h
        · rw [h]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a3 a2).mpr h23.symm, ha2C⟩
        · rw [h]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a3 a1).mpr hadj13.symm, ha1C⟩
      symm
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [show (G.neighborFinset a3 ∩ C1).card = 2 from hd2A a3 ha3A,
        Finset.card_pair h12ne.symm]
    have hcl : ∀ a ∈ A, ∀ w : V, G.Adj a w → w ∈ C1 → w ∈ A := by
      intro a ha w haw hwC
      have ha' : a ∈ ({a1, a2, a3} : Finset V) := by rwa [hAeq] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
      rcases ha' with h | h | h
      · rw [h] at haw
        have hmem : w ∈ G.neighborFinset a1 ∩ C1 :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a1 w).mpr haw, hwC⟩
        rw [hN1, Finset.mem_insert, Finset.mem_singleton] at hmem
        rw [hAeq]
        rcases hmem with h2 | h2 <;> simp [h2]
      · rw [h] at haw
        have hmem : w ∈ G.neighborFinset a2 ∩ C1 :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a2 w).mpr haw, hwC⟩
        rw [hN2eq, Finset.mem_insert, Finset.mem_singleton] at hmem
        rw [hAeq]
        rcases hmem with h2 | h2 <;> simp [h2]
      · rw [h] at haw
        have hmem : w ∈ G.neighborFinset a3 ∩ C1 :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a3 w).mpr haw, hwC⟩
        rw [hN3, Finset.mem_insert, Finset.mem_singleton] at hmem
        rw [hAeq]
        rcases hmem with h2 | h2 <;> simp [h2]
    have hAne : A ≠ C1 := by
      intro h
      have hc : A.card = C1.card := by rw [h]
      omega
    have hApos : A.Nonempty := by
      rw [← Finset.card_pos]; omega
    exact not_closed_of_connected G C1 A hconn hAsub hAne hApos hcl
  -- second `C1`-neighbours `p` of `a1` and `q` of `a3`
  have hN1card : (G.neighborFinset a1 ∩ C1).card = 2 := hd2A a1 ha1A
  have hex_p : ∃ p, p ∈ G.neighborFinset a1 ∩ C1 ∧ p ≠ a2 := by
    by_contra hcon
    push_neg at hcon
    have hsub : G.neighborFinset a1 ∩ C1 ⊆ {a2} := by
      intro z hz
      exact Finset.mem_singleton.mpr (hcon z hz)
    have hle := Finset.card_le_card hsub
    rw [hN1card, Finset.card_singleton] at hle
    omega
  obtain ⟨p, hpN, hpne2⟩ := hex_p
  have hpC : p ∈ C1 := (Finset.mem_inter.mp hpN).2
  have hpa1 : G.Adj a1 p := (G.mem_neighborFinset a1 p).mp (Finset.mem_inter.mp hpN).1
  have hN3card : (G.neighborFinset a3 ∩ C1).card = 2 := hd2A a3 ha3A
  have hex_q : ∃ q, q ∈ G.neighborFinset a3 ∩ C1 ∧ q ≠ a2 := by
    by_contra hcon
    push_neg at hcon
    have hsub : G.neighborFinset a3 ∩ C1 ⊆ {a2} := by
      intro z hz
      exact Finset.mem_singleton.mpr (hcon z hz)
    have hle := Finset.card_le_card hsub
    rw [hN3card, Finset.card_singleton] at hle
    omega
  obtain ⟨q, hqN, hqne2⟩ := hex_q
  have hqC : q ∈ C1 := (Finset.mem_inter.mp hqN).2
  have hqa3 : G.Adj a3 q := (G.mem_neighborFinset a3 q).mp (Finset.mem_inter.mp hqN).1
  -- `p, q ∉ A`
  have hpnA : p ∉ A := by
    intro hpA
    have hp3 : p = a3 := by
      have hmem : p ∈ ({a1, a2, a3} : Finset V) := by rw [← hAeq]; exact hpA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · exact absurd h.symm hpa1.ne
      · exact absurd h hpne2
      · exact h
    exact hna13 (hp3 ▸ hpa1)
  have hqnA : q ∉ A := by
    intro hqA
    have hq1 : q = a1 := by
      have hmem : q ∈ ({a1, a2, a3} : Finset V) := by rw [← hAeq]; exact hqA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · exact h
      · exact absurd h hqne2
      · exact absurd h.symm hqa3.ne
    exact hna13 (hq1 ▸ hqa3.symm)
  -- `p ≠ q`
  have hpq : p ≠ q := by
    intro hpqe
    obtain ⟨b, hbC, hbA, hba1, hbp⟩ := hnd a1 ha1A p hpC hpa1
    have hbne2 : b ≠ a2 := by
      intro h
      exact hba1 (by rw [h]; exact h12)
    have hbnep : b ≠ p := by
      intro h; exact hba1 (by rw [h]; exact hpa1)
    have hN3eq : G.neighborFinset a3 ∩ C1 = {a2, p} := by
      have hsub : ({a2, p} : Finset V) ⊆ G.neighborFinset a3 ∩ C1 := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h
        · rw [h]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a3 a2).mpr h23.symm, ha2C⟩
        · rw [h, hpqe]; exact hqN
      symm
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [show (G.neighborFinset a3 ∩ C1).card = 2 from hd2A a3 ha3A,
        Finset.card_pair hpne2.symm]
    have hNb_sub : G.neighborFinset b ∩ C1 ⊆ C1 \ A := by
      intro z hz
      obtain ⟨hzN, hzC⟩ := Finset.mem_inter.mp hz
      have hbz : G.Adj b z := (G.mem_neighborFinset b z).mp hzN
      refine Finset.mem_sdiff.mpr ⟨hzC, ?_⟩
      intro hzA
      have hzA' : z ∈ ({a1, a2, a3} : Finset V) := by rw [← hAeq]; exact hzA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzA'
      rcases hzA' with h | h | h
      · rw [h] at hbz; exact hba1 hbz.symm
      · rw [h] at hbz
        have hmem : b ∈ G.neighborFinset a2 ∩ C1 :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a2 b).mpr hbz.symm, hbC⟩
        rw [hN2eq, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h2 | h2
        · exact hbA (h2 ▸ ha1A)
        · exact hbA (h2 ▸ ha3A)
      · rw [h] at hbz
        have hmem : b ∈ G.neighborFinset a3 ∩ C1 :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a3 b).mpr hbz.symm, hbC⟩
        rw [hN3eq, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h2 | h2
        · exact hbne2 h2
        · exact hbnep h2
    have hcardB : (C1 \ A).card = 4 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAsub, hcard7, hA3]
    have hNb_erase : G.neighborFinset b ∩ C1 ⊆ (C1 \ A).erase b := by
      intro z hz
      obtain ⟨hzN, -⟩ := Finset.mem_inter.mp hz
      have hzb : z ≠ b := ((G.mem_neighborFinset b z).mp hzN).ne.symm
      exact Finset.mem_erase.mpr ⟨hzb, hNb_sub hz⟩
    have hbB : b ∈ C1 \ A := Finset.mem_sdiff.mpr ⟨hbC, hbA⟩
    have herase_card : ((C1 \ A).erase b).card = 3 := by
      rw [Finset.card_erase_of_mem hbB, hcardB]
    have heq : G.neighborFinset b ∩ C1 = (C1 \ A).erase b :=
      Finset.eq_of_subset_of_card_le hNb_erase
        (by rw [herase_card]; exact hd3B b hbC hbA)
    have hp_mem : p ∈ (C1 \ A).erase b :=
      Finset.mem_erase.mpr ⟨fun h => hbnep h.symm, Finset.mem_sdiff.mpr ⟨hpC, hpnA⟩⟩
    have hpN2 : p ∈ G.neighborFinset b ∩ C1 := by rw [heq]; exact hp_mem
    exact hbp ((G.mem_neighborFinset b p).mp (Finset.mem_inter.mp hpN2).1).symm
  -- apply `sixLeaf_good` to `K = C1.erase a2`
  have hKcard : (C1.erase a2).card = 6 := by
    rw [Finset.card_erase_of_mem ha2C, hcard7]
  have hdxK : degC G (C1.erase a2) a1 = 1 := by
    rw [degC_erase_eq_sub C1 ha2C h12]
    have h := hd2A a1 ha1A
    omega
  have hdyK : degC G (C1.erase a2) a3 = 1 := by
    rw [degC_erase_eq_sub C1 ha2C h23.symm]
    have h := hd2A a3 ha3A
    omega
  have hrestK : ∀ z ∈ C1.erase a2, z ≠ a1 → z ≠ a3 → 3 ≤ degC G (C1.erase a2) z := by
    intro z hzK hz1 hz3
    rw [Finset.mem_erase] at hzK
    obtain ⟨hza2, hzC⟩ := hzK
    have hzB : z ∉ A := by
      intro hzA
      have hzA' : z ∈ ({a1, a2, a3} : Finset V) := by rw [← hAeq]; exact hzA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzA'
      rcases hzA' with h | h | h
      · exact hz1 h
      · exact hza2 h
      · exact hz3 h
    have hna : ¬ G.Adj z a2 := fun h => ha2_not z hzC hz1 hz3 h.symm
    rw [degC_erase_eq C1 hna]
    exact hd3B z hzC hzB
  have hmemK1 : a1 ∈ C1.erase a2 := Finset.mem_erase.mpr ⟨h12ne, ha1C⟩
  have hmemK3 : a3 ∈ C1.erase a2 := Finset.mem_erase.mpr ⟨h23ne.symm, ha3C⟩
  have hmemKp : p ∈ C1.erase a2 := Finset.mem_erase.mpr ⟨hpne2, hpC⟩
  have hmemKq : q ∈ C1.erase a2 := Finset.mem_erase.mpr ⟨hqne2, hqC⟩
  have h1p : a1 ≠ p := fun h => hpnA (h ▸ ha1A)
  have h1q : a1 ≠ q := fun h => hqnA (h ▸ ha1A)
  have h3p : a3 ≠ p := fun h => hpnA (h ▸ ha3A)
  have h3q : a3 ≠ q := fun h => hqnA (h ▸ ha3A)
  have hgood := sixLeaf_good G (C1.erase a2) hKcard a1 a3 p q hmemK1 hmemK3 hmemKp hmemKq
    hpa1 hqa3 h13ne h1p h1q h3p h3q hpq hdxK hdyK hrestK
  exact ⟨a2, ha2A, hamFromStart_prepend_gen C1 a2 a1 (by omega) ha2C h12.symm hgood⟩

/-! ## 5. The remaining case `SevenB_e01` and the reduction -/

/-- The remaining case of `SevenB`: `A` has an isolated vertex (`A` spans at most one edge). -/
def SevenB_e01 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ C1 : Finset V, C1.card = 7 → IsConnectedSet G C1 →
    ∀ A : Finset V, A ⊆ C1 → A.card = 3 →
      (∀ a ∈ A, degC G C1 a = 2) →
      (∀ b ∈ C1, b ∉ A → 3 ≤ degC G C1 b) →
      (∀ x ∈ A, ∀ y ∈ C1, G.Adj x y →
        ∃ b ∈ C1, b ∉ A ∧ ¬ G.Adj x b ∧ ¬ G.Adj y b) →
      (∃ a ∈ A, ∀ b ∈ A, b ≠ a → ¬ G.Adj a b) →
      ∃ a ∈ A, HamFromStart G C1 a

/-- **`SevenB` from the remaining case `SevenB_e01`** (the `A`-path case is `sevenB_case_two`). -/
theorem sevenB_all_of_e01 (G : SimpleGraph V) [DecidableRel G.Adj] (h : SevenB_e01 G) :
    ∀ C1 : Finset V, SevenB G C1 := by
  intro C1 hcard7 hconn A hAsub hA3 hd2A hd3B hnd
  by_cases hiso : ∃ a ∈ A, ∀ b ∈ A, b ≠ a → ¬ G.Adj a b
  · exact h C1 hcard7 hconn A hAsub hA3 hd2A hd3B hnd hiso
  · push_neg at hiso
    obtain ⟨a2, ha2A⟩ : ∃ a2, a2 ∈ A := by
      have hp : 0 < A.card := by omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hp
      exact ⟨z, hz⟩
    obtain ⟨a1, ha1A, ha1ne2, ha2a1⟩ := hiso a2 ha2A
    have hpairsub : ({a1, a2} : Finset V) ⊆ A := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ha1A
      · exact ha2A
    have hdiff : (A \ {a1, a2}).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hpairsub, hA3,
        Finset.card_pair ha1ne2]
    obtain ⟨a3, ha3eq⟩ := Finset.card_eq_one.mp hdiff
    have ha3mem : a3 ∈ A \ {a1, a2} := by rw [ha3eq]; simp
    have ha3A : a3 ∈ A := (Finset.mem_sdiff.mp ha3mem).1
    have ha3ne12 : a3 ∉ ({a1, a2} : Finset V) := (Finset.mem_sdiff.mp ha3mem).2
    have ha3ne1 : a3 ≠ a1 := by
      intro h; exact ha3ne12 (by simp [h])
    have ha3ne2 : a3 ≠ a2 := by
      intro h; exact ha3ne12 (by simp [h])
    have hAeq : A = {a1, a2, a3} := by
      ext z
      constructor
      · intro hz
        by_cases h12 : z ∈ ({a1, a2} : Finset V)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h12
          rcases h12 with rfl | rfl <;> simp
        · have hz' : z ∈ A \ {a1, a2} := Finset.mem_sdiff.mpr ⟨hz, h12⟩
          rw [ha3eq, Finset.mem_singleton] at hz'
          rw [hz']
          simp
      · intro hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact ha1A
        · exact ha2A
        · exact ha3A
    by_cases ha23 : G.Adj a2 a3
    · exact sevenB_case_two G C1 A hcard7 hconn hAsub hA3 hd2A hd3B hnd
        a1 a2 a3 ha1A ha2A ha3A hAeq ha2a1.symm ha23 ha1ne2 ha3ne2.symm ha3ne1.symm
    · obtain ⟨b, hbA, hbne3, ha3b⟩ := hiso a3 ha3A
      have hb1 : b = a1 := by
        have hmem : b ∈ ({a1, a2, a3} : Finset V) := by rw [← hAeq]; exact hbA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact h
        · exact absurd (h ▸ ha3b).symm ha23
        · exact absurd h hbne3
      have hAeq' : A = {a3, a1, a2} := by
        rw [hAeq]
        ext z
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      exact sevenB_case_two G C1 A hcard7 hconn hAsub hA3 hd2A hd3B hnd
        a3 a1 a2 ha3A ha1A ha2A hAeq' (hb1 ▸ ha3b) ha2a1.symm
        ha3ne1 ha1ne2 ha3ne2

/-! ## 6. The `R38_S3_PosaResid11` interfaces with `hB := sevenB_all_of_e01` -/

/-- **`h9` from `SevenB_e01`** (`SevenP3` and `SixEndpoint` are unconditional). -/
theorem h9_of_e01 (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (hB : SevenB_e01 G) :
    ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → Fintype.card V ≤ 9 →
      ¬ RuleC G C1 u → HasHamPathFromNuCellA G C1 u :=
  h9_of_sixEndpoint G z (sixEndpoint_all G) (sevenB_all_of_e01 G hB)

/-- **`PosaResidualMin` from `SevenB_e01`, `hbig` and `StepLowPath`.** -/
theorem posaResidualMin_of_e01 (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (hB : SevenB_e01 G)
    (hbig : ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → 10 ≤ Fintype.card V →
      ¬ HasHamPathFromNuCellA G C1 u →
      (∃ w ∈ C1, PathCoversMissing G C1 u w) → RuleC G C1 u)
    (hLow : StepLowPath G z) : PosaResidualMin G z :=
  posaResidualMin_of_sixEndpoint G z (sixEndpoint_all G) (sevenB_all_of_e01 G hB) hbig hLow

/-- **s3 window closure from `SevenB_e01`, `hbig` and `StepLowPath`.** -/
theorem delZ_s3_9to13_of_e01 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn9 : 9 ≤ Fintype.card V) (hn13 : Fintype.card V ≤ 13)
    (hnot2 : ¬ IsTwoConnected G)
    (hB : SevenB_e01 G)
    (hbig : ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → 10 ≤ Fintype.card V →
      ¬ HasHamPathFromNuCellA G C1 u →
      (∃ w ∈ C1, PathCoversMissing G C1 u w) → RuleC G C1 u)
    (hLow : StepLowPath G z) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G :=
  delZ_s3_9to13_of_sixEndpoint G hConn z hrest hdz hn9 hn13 hnot2
    (sixEndpoint_all G) (sevenB_all_of_e01 G hB) hbig hLow

end WOWII190
