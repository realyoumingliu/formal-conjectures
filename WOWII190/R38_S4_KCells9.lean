import WOWII190.R38_S4_KCells7

/-!
# `R38_S4_KCells9.lean` — `s = 4`, `k ≥ 3`: the `|F| ≥ 6` unique deep fibre (`hUniq6`)

Proves the socket `hUniq6` of `R38_S4_KCells7` (`delZ_s4_kge3_Tconn_big_of_uniq6`): the
unique-deep-fibre configuration with `6 ≤ |F_{i0}|` is contradictory
(`delZ_s4_kge3_uniq6_contra`), hence traceable (`delZ_s4_kge3_uniq6`).

Two structural facts drive the proof:

* **`Σ' ≥ 4`**: the total size `Σ' = ∑_{j ≠ i0} |F_j|` of the other fibres satisfies
  `Σ' ≥ k ≥ 3`; if `Σ' = 3` then `k = 3` and all three other fibres are singletons, each
  of whose vertices is adjacent to *all* of `T = S ∪ {z}` (degree `≥ 4 = |T|`), forcing
  `deg z ≥ 3 + 1 = 4`, contradicting `deg z < 4`.
  Consequently `δ := 8 - Σ' ≤ 4` and the budget `q := Σ - 8 = |F| - δ` satisfies
  `|F| - 4 ≤ q`.
* **the `4`-pruning lemma** (`exists_prune4`): writing `Z` for the set of *deep* vertices of
  `F` (no neighbour in `T`) and `G0` for those deep vertices adjacent to `U := F ∖ Z`,
  every `x ∈ Z` reaches `G0` inside `Z` (connectivity of `G`).  Hence there is `Y ⊆ Z` of
  size exactly `4` such that every `x ∈ Z ∖ Y` still reaches `G0` inside `Z ∖ Y`.

Then `D := T ∪ U ∪ (Z ∖ Y)` is a connected dominating set of size
`|T| + |F| - 4 = S.card + 1 + |F| - 4 ≤ n - 8` (because `δ ≤ 4`), contradicting
`Ls G < 8` (`delZ_s4_cds_contra`).  The cases `|Z| ≤ 3` are closed by a tiny hitting-set
argument: every deep vertex has `≥ 5 - |Z| ≥ 2` neighbours in `U`, and three such sets
inside `U` (with `|U| ≤ 5`) are hit by `≤ 2` vertices; then `D := T ∪ X` works.

0 sorry, no custom axioms, no `native_decide`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Private helpers -/

private lemma s4_fiber_ne_z (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (i : Fin k) {x : V}
    (hx : x ∈ delZ_s4_cutFiber z S f i) : x ≠ z :=
  (Finset.mem_filter.mp hx).2.choose.1

private lemma s4_fiber_notS (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (i : Fin k) {x : V}
    (hx : x ∈ delZ_s4_cutFiber z S f i) : x ∉ S :=
  (Finset.mem_filter.mp hx).2.choose.2

private lemma s4_reachIn_refl (G : SimpleGraph V) {C : Finset V} {u : V} (hu : u ∈ C) :
    ReachIn G C u u :=
  ⟨SimpleGraph.Walk.nil, by
    intro w hw
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    exact hw ▸ hu⟩

private lemma s4_reachIn_symm (G : SimpleGraph V) {C : Finset V} {u v : V}
    (h : ReachIn G C u v) : ReachIn G C v u := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.reverse, ?_⟩
  intro w hw
  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
  exact hp w hw

private lemma s4_reachIn_trans (G : SimpleGraph V) {C : Finset V} {u v w : V}
    (h1 : ReachIn G C u v) (h2 : ReachIn G C v w) : ReachIn G C u w := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  refine ⟨p.append q, ?_⟩
  intro x hx
  rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
  rcases hx with hx | hx
  · exact hp x hx
  · exact hq x (List.mem_of_mem_tail hx)

private lemma s4_reachIn_mono (G : SimpleGraph V) {C C' : Finset V} (hsub : C ⊆ C')
    {u v : V} (h : ReachIn G C u v) : ReachIn G C' u v := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun w hw => hsub (hp w hw)⟩

private lemma s4_reachIn_of_adj (G : SimpleGraph V) {C : Finset V} {a b : V}
    (ha : a ∈ C) (hb : b ∈ C) (hab : G.Adj a b) : ReachIn G C a b := by
  refine ⟨SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil, ?_⟩
  intro w hw
  rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
    List.mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact ha
  · exact hb

/-- A singleton fibre vertex is adjacent to all of `S ∪ {z}`. -/
private lemma s4_nbr_eq_T_of_single_fibre (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hT4 : (S ∪ {z} : Finset V).card = 4)
    (j : Fin (S.card + 1)) (hj : (delZ_s4_cutFiber z S f j).card = 1)
    {b : V} (hb : b ∈ delZ_s4_cutFiber z S f j) :
    G.neighborFinset b = S ∪ {z} := by
  classical
  have hbz : b ≠ z := s4_fiber_ne_z z S f j hb
  have hdeg : 4 ≤ (G.neighborFinset b).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest b hbz
  have hsub : G.neighborFinset b ⊆ S ∪ {z} := by
    intro w hw
    have hadj : G.Adj b w := (G.mem_neighborFinset b w).mp hw
    rcases delZ_s4_cutFiber_closed G z S f hno j b hb w hadj with hwF | hwS | hwz
    · have hwb : w = b := Finset.card_le_one.mp (by rw [hj]) w hwF b hb
      exact absurd (hwb ▸ hadj) (G.loopless.irrefl b)
    · exact Finset.mem_union_left _ hwS
    · exact Finset.mem_union_right _ (by rw [hwz]; exact Finset.mem_singleton_self z)
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hT4]; exact hdeg)

/-- **Top-`4` pruning lemma.**  If every vertex of `Z` reaches `G0 ⊆ Z` inside `Z`, and
`4 ≤ |Z|`, then there is `Y ⊆ Z` with `|Y| = 4` such that every `x ∈ Z ∖ Y` still reaches
`G0` inside `Z ∖ Y`. -/
private lemma exists_prune4 (G : SimpleGraph V) (Z G0 : Finset V) (hG0 : G0 ⊆ Z)
    (hgood : ∀ x ∈ Z, ∃ y ∈ Z ∩ G0, ReachIn G Z x y) (hZ4 : 4 ≤ Z.card) :
    ∃ Y ⊆ Z, Y.card = 4 ∧
      ∀ x ∈ Z \ Y, ∃ y ∈ Z \ Y, y ∈ G0 ∧ ReachIn G (Z \ Y) x y := by
  classical
  by_cases hc : (Z \ G0).card ≤ 3
  · have hcardZ : (Z \ G0).card + G0.card = Z.card :=
      Finset.card_sdiff_add_card_eq_card hG0
    have hG0ge : 4 - (Z \ G0).card ≤ G0.card := by omega
    obtain ⟨E, hEG0, hEcard⟩ :=
      Finset.exists_subset_card_eq (s := G0) (n := 4 - (Z \ G0).card) hG0ge
    refine ⟨(Z \ G0) ∪ E, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx' | hx'
      · exact (Finset.mem_sdiff.mp hx').1
      · exact hG0 (hEG0 hx')
    · have hdisj : Disjoint (Z \ G0) E := by
        rw [Finset.disjoint_left]
        intro a ha hE
        exact (Finset.mem_sdiff.mp ha).2 (hEG0 hE)
      rw [Finset.card_union_of_disjoint hdisj, hEcard]
      omega
    · intro x hx
      have hxZ : x ∈ Z := (Finset.mem_sdiff.mp hx).1
      have hxnY : x ∉ (Z \ G0) ∪ E := (Finset.mem_sdiff.mp hx).2
      have hxG0 : x ∈ G0 := by
        by_contra hcon
        exact hxnY (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxZ, hcon⟩))
      exact ⟨x, Finset.mem_sdiff.mpr ⟨hxZ, hxnY⟩, hxG0,
        s4_reachIn_refl G (Finset.mem_sdiff.mpr ⟨hxZ, hxnY⟩)⟩
  · have hc4 : 4 ≤ (Z \ G0).card := by omega
    let P : V → ℕ → Prop := fun x k =>
      ∃ y ∈ Z ∩ G0, ∃ p : G.Walk x y, p.length = k ∧ ∀ w ∈ p.support, w ∈ Z
    let d : V → ℕ := fun x => if h : ∃ k, P x k then Nat.find h else 0
    have hP_ex : ∀ x ∈ Z, ∃ k, P x k := by
      intro x hx
      obtain ⟨y, hy, p, hp⟩ := hgood x hx
      exact ⟨p.length, y, hy, p, rfl, hp⟩
    have hd_spec : ∀ x ∈ Z, P x (d x) := by
      intro x hx
      have hex := hP_ex x hx
      have hval : d x = Nat.find hex := by
        dsimp only [d]
        exact dif_pos hex
      rw [hval]
      exact Nat.find_spec hex
    have hd_le : ∀ {x : V} {k : ℕ}, P x k → d x ≤ k := by
      intro x k hk
      have hex : ∃ k', P x k' := ⟨k, hk⟩
      have hval : d x = Nat.find hex := by
        dsimp only [d]
        exact dif_pos hex
      rw [hval]
      exact Nat.find_min' hex hk
    have hd_zero_iff : ∀ x ∈ Z, d x = 0 ↔ x ∈ G0 := by
      intro x hx
      constructor
      · intro h0
        obtain ⟨y, hy, p, hlen, _⟩ := hd_spec x hx
        have hxy : x = y := by
          cases p with
          | nil => rfl
          | cons hadj rest =>
              have h1 : 1 ≤ (SimpleGraph.Walk.cons hadj rest).length := by
                rw [SimpleGraph.Walk.length_cons]; omega
              omega
        exact hxy ▸ (Finset.mem_inter.mp hy).2
      · intro hxG
        have hP0 : P x 0 := ⟨x, Finset.mem_inter.mpr ⟨hx, hxG⟩, SimpleGraph.Walk.nil, rfl, by
          intro w hw
          rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
          exact hw ▸ hx⟩
        exact le_antisymm (hd_le hP0) (Nat.zero_le _)
    have hd_step : ∀ x ∈ Z, x ∉ G0 → ∃ x' ∈ Z, G.Adj x x' ∧ d x' = d x - 1 := by
      intro x hx hxG
      obtain ⟨y, hy, p, hlen, hsup⟩ := hd_spec x hx
      have hdx0 : d x ≠ 0 := fun h => hxG ((hd_zero_iff x hx).mp h)
      cases p with
      | nil =>
          simp only [SimpleGraph.Walk.length_nil] at hlen
          exact (hdx0 hlen.symm).elim
      | cons hadj rest =>
          rename_i x'
          have hvZ : x' ∈ Z := hsup x' (by
            rw [SimpleGraph.Walk.support_cons]
            exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))
          refine ⟨x', hvZ, hadj, ?_⟩
          have hPv : P x' rest.length := ⟨y, hy, rest, rfl, fun w hw => hsup w (by
            rw [SimpleGraph.Walk.support_cons]
            exact List.mem_cons_of_mem _ hw)⟩
          have hle : d x' ≤ rest.length := hd_le hPv
          have hrestlen : rest.length + 1 = d x := by
            rw [← hlen, SimpleGraph.Walk.length_cons]
          have hge : rest.length ≤ d x' := by
            by_contra hlt
            push_neg at hlt
            obtain ⟨y', hy', q, hqlen, hqsup⟩ := hd_spec x' hvZ
            have hPx : P x (d x' + 1) := ⟨y', hy',
              SimpleGraph.Walk.cons hadj q,
              by rw [SimpleGraph.Walk.length_cons, hqlen],
              fun w hw => by
                rw [SimpleGraph.Walk.support_cons] at hw
                rcases List.mem_cons.mp hw with rfl | hw'
                · exact hx
                · exact hqsup w hw'⟩
            have := hd_le hPx
            omega
          omega
    set W : Finset V := Z \ G0 with hW
    have hWne : W.Nonempty := Finset.card_pos.mp (by omega : 0 < W.card)
    obtain ⟨y1, hy1, hmax1⟩ := Finset.exists_max_image W d hWne
    have hW1ne : (W.erase y1).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hy1]; omega)
    obtain ⟨y2, hy2, hmax2⟩ := Finset.exists_max_image (W.erase y1) d hW1ne
    have hW2ne : ((W.erase y1).erase y2).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hy2, Finset.card_erase_of_mem hy1]; omega)
    obtain ⟨y3, hy3, hmax3⟩ := Finset.exists_max_image ((W.erase y1).erase y2) d hW2ne
    have hW3ne : (((W.erase y1).erase y2).erase y3).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hy3, Finset.card_erase_of_mem hy2,
        Finset.card_erase_of_mem hy1]; omega)
    obtain ⟨y4, hy4, hmax4⟩ := Finset.exists_max_image (((W.erase y1).erase y2).erase y3) d hW3ne
    have h12 : y1 ≠ y2 := (Finset.mem_erase.mp hy2).1.symm
    have h13 : y1 ≠ y3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy3).2).1.symm
    have h23 : y2 ≠ y3 := (Finset.mem_erase.mp hy3).1.symm
    have h14 : y1 ≠ y4 :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy4).2).2).1.symm
    have h24 : y2 ≠ y4 :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp hy4).2).1.symm
    have h34 : y3 ≠ y4 := (Finset.mem_erase.mp hy4).1.symm
    have hy2W : y2 ∈ W := (Finset.mem_erase.mp hy2).2
    have hy3W : y3 ∈ W := (Finset.mem_erase.mp (Finset.mem_erase.mp hy3).2).2
    have hy4W : y4 ∈ W :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy4).2).2).2
    let Y : Finset V := {y1, y2, y3, y4}
    have hYcard : Y.card = 4 := by
      have hn1 : y1 ∉ ({y2, y3, y4} : Finset V) := by
        intro h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h
        · exact h12 h
        · exact h13 h
        · exact h14 h
      have hn2 : y2 ∉ ({y3, y4} : Finset V) := by
        intro h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h
        · exact h23 h
        · exact h24 h
      have hn3 : y3 ∉ ({y4} : Finset V) := by
        intro h
        exact h34 (Finset.mem_singleton.mp h)
      dsimp only [Y]
      rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
        Finset.card_insert_of_notMem hn3, Finset.card_singleton]
    refine ⟨Y, ?_, hYcard, ?_⟩
    · intro y hy
      simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact (Finset.mem_sdiff.mp hy1).1
      · exact (Finset.mem_sdiff.mp hy2W).1
      · exact (Finset.mem_sdiff.mp hy3W).1
      · exact (Finset.mem_sdiff.mp hy4W).1
    · intro x hx
      have hxZ : x ∈ Z := (Finset.mem_sdiff.mp hx).1
      have hxnY : x ∉ Y := (Finset.mem_sdiff.mp hx).2
      have hprop : ∀ u ∈ (Z \ G0) \ Y, ∀ y ∈ Y, d u ≤ d y := by
        intro u hu y hy
        have huW : u ∈ W := (Finset.mem_sdiff.mp hu).1
        have hunY : u ∉ Y := (Finset.mem_sdiff.mp hu).2
        have hu1 : u ≠ y1 := fun h => hunY (by rw [h]; simp [Y])
        have hu2 : u ≠ y2 := fun h => hunY (by rw [h]; simp [Y])
        have hu3 : u ≠ y3 := fun h => hunY (by rw [h]; simp [Y])
        have hu4 : u ≠ y4 := fun h => hunY (by rw [h]; simp [Y])
        have hm1 : u ∈ W.erase y1 := Finset.mem_erase.mpr ⟨hu1, huW⟩
        have hm2 : u ∈ (W.erase y1).erase y2 := Finset.mem_erase.mpr ⟨hu2, hm1⟩
        have hm3 : u ∈ ((W.erase y1).erase y2).erase y3 := Finset.mem_erase.mpr ⟨hu3, hm2⟩
        simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact hmax1 u huW
        · exact hmax2 u hm1
        · exact hmax3 u hm2
        · exact hmax4 u hm3
      by_cases hxG : x ∈ G0
      · exact ⟨x, Finset.mem_sdiff.mpr ⟨hxZ, hxnY⟩, hxG,
          s4_reachIn_refl G (Finset.mem_sdiff.mpr ⟨hxZ, hxnY⟩)⟩
      · have claim : ∀ n : ℕ, ∀ u ∈ Z \ Y, u ∉ G0 → d u ≤ n →
            ∃ y ∈ Z \ Y, y ∈ G0 ∧ ReachIn G (Z \ Y) u y := by
          intro n
          induction n with
          | zero =>
              intro u hu huG hdu
              exact absurd ((hd_zero_iff u (Finset.mem_sdiff.mp hu).1).mp
                (Nat.le_zero.mp hdu)) huG
          | succ n ih =>
              intro u hu huG hdu
              obtain ⟨u', hu'Z, hadj, hdu'⟩ := hd_step u (Finset.mem_sdiff.mp hu).1 huG
              have hdu_pos : 1 ≤ d u := by
                by_contra h
                exact huG ((hd_zero_iff u (Finset.mem_sdiff.mp hu).1).mp
                  (by omega : d u = 0))
              have huWY : u ∈ (Z \ G0) \ Y :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
                  ⟨(Finset.mem_sdiff.mp hu).1, huG⟩, (Finset.mem_sdiff.mp hu).2⟩
              have hu'notY : u' ∉ Y := by
                intro hmem
                have hle := hprop u huWY u' hmem
                omega
              have hu'ZY : u' ∈ Z \ Y := Finset.mem_sdiff.mpr ⟨hu'Z, hu'notY⟩
              by_cases hu'G : u' ∈ G0
              · exact ⟨u', hu'ZY, hu'G, s4_reachIn_of_adj G hu hu'ZY hadj⟩
              · obtain ⟨y, hyZY, hyG, hreach⟩ := ih u' hu'ZY hu'G (by omega)
                exact ⟨y, hyZY, hyG,
                  s4_reachIn_trans G (s4_reachIn_of_adj G hu hu'ZY hadj) hreach⟩
        exact claim (d x) x hx hxG (le_refl _)

/-- **Hitting lemma**: three subsets of a `≤ 5`-element set, each of size `≥ 2`, admit a
hitting set of size `≤ 2` inside the set. -/
private lemma s4_exists_hit2 (U A1 A2 A3 : Finset V)
    (h1U : A1 ⊆ U) (h2U : A2 ⊆ U) (h3U : A3 ⊆ U)
    (h1 : 2 ≤ A1.card) (h2 : 2 ≤ A2.card) (h3 : 2 ≤ A3.card) (hU : U.card ≤ 5) :
    ∃ X ⊆ U, X.card ≤ 2 ∧ (A1 ∩ X).Nonempty ∧ (A2 ∩ X).Nonempty ∧ (A3 ∩ X).Nonempty := by
  classical
  have hfin : ∀ (A B C : Finset V), A ⊆ U → C ⊆ U → 2 ≤ A.card → 2 ≤ C.card →
      (A ∩ B).Nonempty → ∃ X ⊆ U, X.card ≤ 2 ∧ (A ∩ X).Nonempty ∧ (B ∩ X).Nonempty ∧
        (C ∩ X).Nonempty := by
    intro A B C hAU hCU hA hC hAB
    obtain ⟨x, hx⟩ := hAB
    have hxA : x ∈ A := (Finset.mem_inter.mp hx).1
    have hxB : x ∈ B := (Finset.mem_inter.mp hx).2
    have hxU : x ∈ U := hAU hxA
    obtain ⟨y, hyC⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    have hyU : y ∈ U := hCU hyC
    refine ⟨{x, y}, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hxU
      · exact hyU
    · calc ({x, y} : Finset V).card ≤ ({y} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    · exact ⟨x, Finset.mem_inter.mpr ⟨hxA, by simp⟩⟩
    · exact ⟨x, Finset.mem_inter.mpr ⟨hxB, by simp⟩⟩
    · exact ⟨y, Finset.mem_inter.mpr ⟨hyC, by simp⟩⟩
  by_cases h12 : (A1 ∩ A2).Nonempty
  · exact hfin A1 A2 A3 h1U h3U h1 h3 h12
  · by_cases h13 : (A1 ∩ A3).Nonempty
    · obtain ⟨X, hXU, hXc, ha1, ha3, ha2⟩ := hfin A1 A3 A2 h1U h2U h1 h2 h13
      exact ⟨X, hXU, hXc, ha1, ha2, ha3⟩
    · by_cases h23 : (A2 ∩ A3).Nonempty
      · obtain ⟨X, hXU, hXc, ha2, ha3, ha1⟩ := hfin A2 A3 A1 h2U h1U h2 h1 h23
        exact ⟨X, hXU, hXc, ha1, ha2, ha3⟩
      · exfalso
        have e12 : A1 ∩ A2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp h12
        have e13 : A1 ∩ A3 = ∅ := Finset.not_nonempty_iff_eq_empty.mp h13
        have e23 : A2 ∩ A3 = ∅ := Finset.not_nonempty_iff_eq_empty.mp h23
        have hunion : (A1 ∪ A2 ∪ A3) ⊆ U := by
          intro a ha
          rcases Finset.mem_union.mp ha with ha' | ha'
          · rcases Finset.mem_union.mp ha' with ha1 | ha2
            · exact h1U ha1
            · exact h2U ha2
          · exact h3U ha'
        have hc := Finset.card_le_card hunion
        have hc12 : Disjoint A1 A2 := Finset.disjoint_iff_inter_eq_empty.mpr e12
        have hc13 : Disjoint A1 A3 := Finset.disjoint_iff_inter_eq_empty.mpr e13
        have hc23 : Disjoint A2 A3 := Finset.disjoint_iff_inter_eq_empty.mpr e23
        have hcard : (A1 ∪ A2 ∪ A3).card = A1.card + A2.card + A3.card := by
          rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hc12]
          exact Finset.disjoint_union_left.mpr ⟨hc13, hc23⟩
        omega

/-! ### The main contradiction -/

/-- **The `|F| ≥ 6` unique-deep-fibre cell is contradictory.** -/
theorem delZ_s4_kge3_uniq6_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 16)
    (hLs : Ls G < 8)
    (S : Finset V) (hzS : z ∉ S) (hS3 : 3 ≤ S.card)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hTc : IsConnectedSet G (S ∪ {z}))
    (i0 : Fin (S.card + 1)) (v : V) (hv : v ∈ delZ_s4_cutFiber z S f i0)
    (hdeep : ∀ t ∈ S ∪ {z}, ¬ G.Adj v t)
    (hnotdeep : ∀ w : V, w ∉ S ∪ {z} → w ∉ delZ_s4_cutFiber z S f i0 →
        ∃ t ∈ S ∪ {z}, G.Adj t w)
    (hm6 : 6 ≤ (delZ_s4_cutFiber z S f i0).card) : False := by
  classical
  let T : Finset V := S ∪ {z}
  let F : Finset V := delZ_s4_cutFiber z S f i0
  have hTcard : T.card = S.card + 1 := by
    have hdisj : Disjoint S ({z} : Finset V) :=
      Finset.disjoint_left.mpr (fun x hx hxz => hzS (Finset.mem_singleton.mp hxz ▸ hx))
    dsimp only [T]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
  have hzT : z ∈ T := Finset.mem_union_right _ (Finset.mem_singleton_self z)
  have hFz : z ∉ F := delZ_s4_cutFiber_not_mem_z z S f i0
  have hFT : ∀ x ∈ F, x ∉ T := by
    intro x hx hxT
    rcases Finset.mem_union.mp hxT with hS | hzz
    · exact s4_fiber_notS z S f i0 hx hS
    · exact s4_fiber_ne_z z S f i0 hx (Finset.mem_singleton.mp hzz)
  have hm : 6 ≤ F.card := hm6
  have hclosed : ∀ x ∈ F, ∀ y, G.Adj x y → y ∈ F ∨ y ∈ S ∨ y = z :=
    fun x hx => delZ_s4_cutFiber_closed G z S f hno i0 x hx
  have hfib_ge1 : ∀ i : Fin (S.card + 1), 1 ≤ (delZ_s4_cutFiber z S f i).card := fun i =>
    Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
  have hsum := delZ_s4_cutFiber_sum_card z S f hzS
  let Sig : ℕ := ∑ i ∈ Finset.univ.erase i0, (delZ_s4_cutFiber z S f i).card
  have hsum_split : (∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card) =
      F.card + Sig := by
    have h := (Finset.add_sum_erase (s := (Finset.univ : Finset (Fin (S.card + 1))))
      (f := fun i => (delZ_s4_cutFiber z S f i).card) (Finset.mem_univ i0)).symm
    simpa [Sig, F] using h
  have hneq : Fintype.card V = Sig + F.card + S.card + 1 := by
    have hunion := delZ_s4_cutFiber_union z S f hzS
    have hdisj := delZ_s4_cutFiber_disjoint z S f
    have hdisjz := delZ_s4_cutFiber_disjoint_zS z S f hzS
    have h := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisjz, Finset.card_biUnion hdisj,
      Finset.card_insert_of_notMem hzS, Finset.card_univ] at h
    rw [hsum_split] at h
    omega
  have hSig_lb : S.card ≤ Sig := by
    have hcardE : (Finset.univ.erase i0 : Finset (Fin (S.card + 1))).card = S.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
      omega
    calc S.card = (Finset.univ.erase i0 : Finset (Fin (S.card + 1))).card := hcardE.symm
      _ = ∑ i ∈ Finset.univ.erase i0, (1 : ℕ) := by simp
      _ ≤ ∑ i ∈ Finset.univ.erase i0, (delZ_s4_cutFiber z S f i).card :=
          Finset.sum_le_sum fun i _ => hfib_ge1 i
  -- `Σ' ≥ 4`
  have hSig4 : 4 ≤ Sig := by
    by_contra hcon
    push_neg at hcon
    have hSig3 : Sig = 3 := by omega
    have hk3 : S.card = 3 := by omega
    have hT4 : T.card = 4 := by omega
    have hT4' : (S ∪ {z} : Finset V).card = 4 := hT4
    have hother1 : ∀ j : Fin (S.card + 1), j ≠ i0 →
        (delZ_s4_cutFiber z S f j).card = 1 := by
      intro j hj
      have hmemj : j ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
      have hsplit := (Finset.add_sum_erase (s := Finset.univ.erase i0)
        (f := fun i => (delZ_s4_cutFiber z S f i).card) hmemj).symm
      have hcardErase : ((Finset.univ.erase i0).erase j : Finset (Fin (S.card + 1))).card = 2 := by
        rw [Finset.card_erase_of_mem hmemj, Finset.card_erase_of_mem (Finset.mem_univ i0),
          Finset.card_univ, Fintype.card_fin]
        omega
      have hge2 : 2 ≤ ∑ i ∈ (Finset.univ.erase i0).erase j,
          (delZ_s4_cutFiber z S f i).card := by
        calc 2 = ((Finset.univ.erase i0).erase j : Finset (Fin (S.card + 1))).card :=
              hcardErase.symm
          _ = ∑ i ∈ (Finset.univ.erase i0).erase j, (1 : ℕ) := by simp
          _ ≤ _ := Finset.sum_le_sum fun i _ => hfib_ge1 i
      have hj1 := hfib_ge1 j
      have hsplit' : Sig = (delZ_s4_cutFiber z S f j).card +
          ∑ i ∈ (Finset.univ.erase i0).erase j,
            (delZ_s4_cutFiber z S f i).card := by
        rw [show Sig = (∑ i ∈ Finset.univ.erase i0,
          (delZ_s4_cutFiber z S f i).card) from rfl]
        exact hsplit
      rw [hSig3] at hsplit'
      omega
    have hcardE3 : (Finset.univ.erase i0 : Finset (Fin (S.card + 1))).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin,
        hk3]
    have hsingle : ∀ j : Fin (S.card + 1), j ≠ i0 →
        ∃ w ∈ delZ_s4_cutFiber z S f j, G.neighborFinset w = S ∪ {z} := by
      intro j hj
      have hj1 := hother1 j hj
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (delZ_s4_cutFiber z S f j).card)
      exact ⟨w, hw, s4_nbr_eq_T_of_single_fibre G z hrest S hzS f hno hT4' j hj1 hw⟩
    obtain ⟨j1, j2, j3, hj12, hj13, hj23, hEeq⟩ := Finset.card_eq_three.mp hcardE3
    have hj1E : j1 ∈ Finset.univ.erase i0 := by
      rw [hEeq]; exact Finset.mem_insert_self _ _
    have hj2E : j2 ∈ Finset.univ.erase i0 := by
      rw [hEeq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hj3E : j3 ∈ Finset.univ.erase i0 := by
      rw [hEeq]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hj1i : j1 ≠ i0 := (Finset.mem_erase.mp hj1E).1
    have hj2i : j2 ≠ i0 := (Finset.mem_erase.mp hj2E).1
    have hj3i : j3 ≠ i0 := (Finset.mem_erase.mp hj3E).1
    obtain ⟨w1, hw1, hN1⟩ := hsingle j1 hj1i
    obtain ⟨w2, hw2, hN2⟩ := hsingle j2 hj2i
    obtain ⟨w3, hw3, hN3⟩ := hsingle j3 hj3i
    have hdisj : ∀ a b : Fin (S.card + 1), a ≠ b →
        Disjoint (delZ_s4_cutFiber z S f a) (delZ_s4_cutFiber z S f b) :=
      fun a b hab => delZ_s4_cutFiber_disjoint z S f (Finset.mem_univ a) (Finset.mem_univ b)
        hab
    have hw12 : w1 ≠ w2 := by
      intro h
      exact Finset.disjoint_left.mp (hdisj j1 j2 hj12) hw1 (h ▸ hw2)
    have hw13 : w1 ≠ w3 := by
      intro h
      exact Finset.disjoint_left.mp (hdisj j1 j3 hj13) hw1 (h ▸ hw3)
    have hw23 : w2 ≠ w3 := by
      intro h
      exact Finset.disjoint_left.mp (hdisj j2 j3 hj23) hw2 (h ▸ hw3)
    have hwz : ∀ j : Fin (S.card + 1), ∀ w ∈ delZ_s4_cutFiber z S f j, w ≠ z :=
      fun j w hw => s4_fiber_ne_z z S f j hw
    have hwnS : ∀ j : Fin (S.card + 1), ∀ w ∈ delZ_s4_cutFiber z S f j, w ∉ S :=
      fun j w hw => s4_fiber_notS z S f j hw
    have hzi : ∀ {w : V}, G.neighborFinset w = S ∪ {z} → G.Adj z w := by
      intro w hN
      exact ((G.mem_neighborFinset w z).mp (hN.symm ▸
        Finset.mem_union_right _ (Finset.mem_singleton_self z))).symm
    have ha1 : G.Adj z w1 := hzi hN1
    have ha2 : G.Adj z w2 := hzi hN2
    have ha3 : G.Adj z w3 := hzi hN3
    have hzneigh : ∃ t ∈ T, t ≠ z ∧ G.Adj z t := by
      obtain ⟨a, haT, b, hbT, hab⟩ := Finset.one_lt_card.mp (by
        rw [hT4]; norm_num : 1 < T.card)
      have ht0 : ∃ t0 ∈ T, t0 ≠ z := by
        by_cases haz : a = z
        · exact ⟨b, hbT, by intro h; exact hab (haz.trans h.symm)⟩
        · exact ⟨a, haT, haz⟩
      obtain ⟨t0, ht0T, ht0z⟩ := ht0
      obtain ⟨p, hp⟩ := hTc.2 z hzT t0 ht0T
      cases p with
      | nil => exact absurd rfl ht0z
      | cons hadj rest =>
          have hwT : _ ∈ T := hp _ (by
            rw [SimpleGraph.Walk.support_cons]
            exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))
          exact ⟨_, hwT, hadj.ne.symm, hadj⟩
    obtain ⟨t, htT, htz, hzt⟩ := hzneigh
    have hwT : ∀ {w : V}, w ≠ z → w ∉ S → w ∉ T := by
      intro w hwz hwS hwT'
      rcases Finset.mem_union.mp hwT' with h | h
      · exact hwS h
      · exact hwz (Finset.mem_singleton.mp h)
    have hw1t : w1 ≠ t := fun h =>
      hwT (hwz j1 w1 hw1) (hwnS j1 w1 hw1) (h ▸ htT)
    have hw2t : w2 ≠ t := fun h =>
      hwT (hwz j2 w2 hw2) (hwnS j2 w2 hw2) (h ▸ htT)
    have hw3t : w3 ≠ t := fun h =>
      hwT (hwz j3 w3 hw3) (hwnS j3 w3 hw3) (h ▸ htT)
    have hsub4 : ({w1, w2, w3, t} : Finset V) ⊆ G.neighborFinset z := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h | h
      · rw [h]; exact (G.mem_neighborFinset z w1).mpr ha1
      · rw [h]; exact (G.mem_neighborFinset z w2).mpr ha2
      · rw [h]; exact (G.mem_neighborFinset z w3).mpr ha3
      · rw [h]; exact (G.mem_neighborFinset z t).mpr hzt
    have hcard4 : ({w1, w2, w3, t} : Finset V).card = 4 := by
      have n1 : w1 ∉ ({w2, w3, t} : Finset V) := by
        intro h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h
        · exact hw12 h
        · exact hw13 h
        · exact hw1t h
      have n2 : w2 ∉ ({w3, t} : Finset V) := by
        intro h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h
        · exact hw23 h
        · exact hw2t h
      have n3 : w3 ∉ ({t} : Finset V) := by
        intro h
        exact hw3t (Finset.mem_singleton.mp h)
      rw [Finset.card_insert_of_notMem n1, Finset.card_insert_of_notMem n2,
        Finset.card_insert_of_notMem n3, Finset.card_singleton]
    have hle := Finset.card_le_card hsub4
    rw [hcard4, G.card_neighborFinset_eq_degree] at hle
    omega
  -- now `Z` (deep vertices of `F`) and `U` (the rest)
  let Z : Finset V := F.filter (fun x => ∀ t ∈ T, ¬ G.Adj x t)
  let U : Finset V := F.filter (fun x => ∃ t ∈ T, G.Adj x t)
  have hZU_union : Z ∪ U = F := by
    apply Finset.ext
    intro x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
    · intro hx
      by_cases h : ∃ t ∈ T, G.Adj x t
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h⟩)
      · push_neg at h
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
  have hZU_disj : Disjoint Z U := by
    rw [Finset.disjoint_left]
    intro x hxZ hxU
    have h1 : ∀ t ∈ T, ¬ G.Adj x t := (Finset.mem_filter.mp hxZ).2
    obtain ⟨t, ht, hxadj⟩ := (Finset.mem_filter.mp hxU).2
    exact h1 t ht hxadj
  have hcardZU : Z.card + U.card = F.card := by
    rw [← Finset.card_union_of_disjoint hZU_disj, hZU_union]
  have hZF : Z ⊆ F := Finset.filter_subset _ _
  have hUF : U ⊆ F := Finset.filter_subset _ _
  have hZ_facts : ∀ x ∈ Z, x ∉ T ∧ (∀ y, G.Adj x y → y ∈ F) ∧
      4 ≤ (G.neighborFinset x).card := by
    intro x hx
    have hxF : x ∈ F := hZF hx
    have hxT : x ∉ T := hFT x hxF
    have hdeepx : ∀ t ∈ T, ¬ G.Adj x t := (Finset.mem_filter.mp hx).2
    have hNsub : ∀ y, G.Adj x y → y ∈ F := by
      intro y hxy
      rcases hclosed x hxF y hxy with hyF | hyS | hyz
      · exact hyF
      · exact absurd hxy (hdeepx y (Finset.mem_union_left _ hyS))
      · have hmemT : y ∈ T := by
          rw [show y = z from hyz]
          exact Finset.mem_union_right _ (Finset.mem_singleton_self z)
        exact absurd hxy (hdeepx y hmemT)
    have hxz : x ≠ z := s4_fiber_ne_z z S f i0 hxF
    have hdegx : 4 ≤ (G.neighborFinset x).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest x hxz
    exact ⟨hxT, hNsub, hdegx⟩
  let G0 : Finset V := Z.filter (fun x => ∃ u ∈ U, G.Adj x u)
  have hG0Z : G0 ⊆ Z := Finset.filter_subset _ _
  have hreachZ : ∀ x ∈ Z, ∃ y ∈ Z ∩ G0, ReachIn G Z x y := by
    intro x hx
    let A : Finset V := Z.filter (fun w => ReachIn G Z x w)
    have hxA : x ∈ A := Finset.mem_filter.mpr ⟨hx, s4_reachIn_refl G hx⟩
    by_contra hno
    push_neg at hno
    have hA_noG0 : ∀ a ∈ A, a ∉ G0 := by
      intro a ha hG0a
      exact hno a (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).1, hG0a⟩)
        (Finset.mem_filter.mp ha).2
    have hclosedA : ∀ a ∈ A, ∀ b, G.Adj a b → b ∈ A := by
      intro a ha b hab
      have haZ : a ∈ Z := (Finset.mem_filter.mp ha).1
      obtain ⟨_, haN, _⟩ := hZ_facts a haZ
      have hbF : b ∈ F := haN b hab
      rcases Finset.mem_union.mp (hZU_union.symm ▸ hbF) with hbZ | hbU
      · have hreach : ReachIn G Z x b := by
          obtain ⟨p, hp⟩ := (Finset.mem_filter.mp ha).2
          refine ⟨p.append (SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil), ?_⟩
          intro w hw
          rw [SimpleGraph.Walk.support_append, List.mem_append] at hw
          rcases hw with hw | hw
          · exact hp w hw
          · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.tail_cons, List.mem_singleton] at hw
            exact hw ▸ hbZ
        exact Finset.mem_filter.mpr ⟨hbZ, hreach⟩
      · have haG0 : a ∈ G0 := Finset.mem_filter.mpr ⟨haZ, ⟨b, hbU, hab⟩⟩
        exact absurd haG0 (hA_noG0 a ha)
    have hAall : ∀ w : V, w ∈ A := by
      intro w
      obtain ⟨p⟩ := hConn x w
      have hwalk : ∀ {u v : V}, G.Walk u v → u ∈ A → v ∈ A := by
        intro u v q
        induction q with
        | nil => intro h; exact h
        | cons hadj rest ih =>
            intro hu
            exact ih (hclosedA _ hu _ hadj)
      exact hwalk p hxA
    exact hFz (hZF (Finset.mem_filter.mp (hAall z)).1)
  -- main case split
  by_cases hb4 : 4 ≤ Z.card
  · obtain ⟨Y, hYZ, hYcard, hYreach⟩ := exists_prune4 G Z G0 hG0Z hreachZ hb4
    let D : Finset V := T ∪ (U ∪ (Z \ Y))
    have hXsubF : U ∪ (Z \ Y) ⊆ F := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact hUF h
      · exact hZF (Finset.mem_sdiff.mp h).1
    have hDT : Disjoint T (U ∪ (Z \ Y)) := by
      rw [Finset.disjoint_left]
      intro x hxT hxX
      exact hFT x (hXsubF hxX) hxT
    have hZY_card : (Z \ Y).card = Z.card - 4 := by
      rw [Finset.card_sdiff_of_subset hYZ, hYcard]
    have hXcard : (U ∪ (Z \ Y)).card = F.card - 4 := by
      have hdisj : Disjoint U (Z \ Y) := by
        rw [Finset.disjoint_left]
        intro x hxU hxZY
        exact Finset.disjoint_left.mp hZU_disj (Finset.mem_sdiff.mp hxZY).1 hxU
      rw [Finset.card_union_of_disjoint hdisj, hZY_card]
      omega
    have hDcard : D.card ≤ Fintype.card V - 8 := by
      have hDcard' : D.card = T.card + (U ∪ (Z \ Y)).card :=
        Finset.card_union_of_disjoint hDT
      rw [hDcard', hTcard, hXcard, hneq]
      omega
    have hDdom : IsDomSet G D := by
      intro w
      by_cases hwT : w ∈ T
      · exact ⟨w, Finset.mem_union_left _ hwT, Finset.mem_insert_self w (G.neighborFinset w)⟩
      · by_cases hwF : w ∈ F
        · rcases Finset.mem_union.mp (hZU_union.symm ▸ hwF) with hwZ | hwU
          · by_cases hwY : w ∈ Y
            · obtain ⟨_, hNsub, hdegw⟩ := hZ_facts w hwZ
              have hne : ∃ a ∈ G.neighborFinset w, a ∉ Y := by
                by_contra hcon
                push_neg at hcon
                have hsub : G.neighborFinset w ⊆ Y.erase w := by
                  intro a ha
                  exact Finset.mem_erase.mpr
                    ⟨fun haw => G.loopless.irrefl w (haw ▸ (G.mem_neighborFinset w a).mp ha),
                      hcon a ha⟩
                have hc := Finset.card_le_card hsub
                rw [Finset.card_erase_of_mem hwY, hYcard] at hc
                omega
              obtain ⟨a, haN, haY⟩ := hne
              have hadj : G.Adj w a := (G.mem_neighborFinset w a).mp haN
              have haF : a ∈ F := hNsub a hadj
              have haX : a ∈ U ∪ (Z \ Y) := by
                rcases Finset.mem_union.mp (hZU_union.symm ▸ haF) with haZ | haU
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨haZ, haY⟩)
                · exact Finset.mem_union_left _ haU
              exact ⟨a, Finset.mem_union_right _ haX,
                Finset.mem_insert_of_mem ((G.mem_neighborFinset w a).mpr hadj)⟩
            · exact ⟨w, Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_sdiff.mpr ⟨hwZ, hwY⟩)), Finset.mem_insert_self w _⟩
          · exact ⟨w, Finset.mem_union_right _ (Finset.mem_union_left _ hwU),
              Finset.mem_insert_self w _⟩
        · obtain ⟨t, htT, hwt⟩ := hnotdeep w hwT hwF
          exact ⟨t, Finset.mem_union_left _ htT,
            Finset.mem_insert_of_mem ((G.mem_neighborFinset w t).mpr hwt.symm)⟩
    have hDconn : IsConnectedSet G D := by
      have hzD : z ∈ D := Finset.mem_union_left _ hzT
      have hTsubD : ∀ t ∈ T, t ∈ D := fun t ht => Finset.mem_union_left _ ht
      have hreachD : ∀ a ∈ D, ReachIn G D a z := by
        intro a ha
        rcases Finset.mem_union.mp ha with haT | haX
        · obtain ⟨p, hp⟩ := hTc.2 a haT z hzT
          exact ⟨p, fun w hw => hTsubD w (hp w hw)⟩
        · rcases Finset.mem_union.mp haX with haU | haZY
          · obtain ⟨t, htT, hat⟩ := (Finset.mem_filter.mp haU).2
            have h1 : ReachIn G D a t := s4_reachIn_of_adj G
              (Finset.mem_union_right _ (Finset.mem_union_left _ haU)) (hTsubD t htT) hat
            obtain ⟨p, hp⟩ := hTc.2 t htT z hzT
            exact s4_reachIn_trans G h1 ⟨p, fun w hw => hTsubD w (hp w hw)⟩
          · obtain ⟨y, hyZY, hyG0, hreach⟩ := hYreach a haZY
            have h1 : ReachIn G D a y := s4_reachIn_mono G
              (fun w hw => Finset.mem_union_right _ (Finset.mem_union_right _ hw)) hreach
            obtain ⟨u, huU, hyu⟩ := (Finset.mem_filter.mp hyG0).2
            have hyD : y ∈ D := Finset.mem_union_right _
              (Finset.mem_union_right _ hyZY)
            have huD : u ∈ D := Finset.mem_union_right _ (Finset.mem_union_left _ huU)
            have h2 : ReachIn G D y u := s4_reachIn_of_adj G hyD huD hyu
            obtain ⟨t, htT, hut⟩ := (Finset.mem_filter.mp huU).2
            have h3 : ReachIn G D u t := s4_reachIn_of_adj G huD (hTsubD t htT) hut
            obtain ⟨p, hp⟩ := hTc.2 t htT z hzT
            have h4 : ReachIn G D t z := ⟨p, fun w hw => hTsubD w (hp w hw)⟩
            exact s4_reachIn_trans G (s4_reachIn_trans G (s4_reachIn_trans G h1 h2) h3) h4
      refine ⟨⟨z, hzD⟩, ?_⟩
      intro a ha b hb
      exact s4_reachIn_trans G (hreachD a ha) (s4_reachIn_symm G (hreachD b hb))
    exact (delZ_s4_cds_contra G hLs hn1 D hDcard hDconn hDdom).elim
  · -- `|Z| ≤ 3`
    have hFle8 : F.card ≤ 8 := by omega
    have hA2 : ∀ zz ∈ Z, 2 ≤ (G.neighborFinset zz ∩ U).card := by
      intro zz hzz
      obtain ⟨_, hNsub, hdeg⟩ := hZ_facts zz hzz
      have hsub : G.neighborFinset zz ⊆ (G.neighborFinset zz ∩ U) ∪ (Z.erase zz) := by
        intro a ha
        have hadj : G.Adj zz a := (G.mem_neighborFinset zz a).mp ha
        have haF : a ∈ F := hNsub a hadj
        rcases Finset.mem_union.mp (hZU_union.symm ▸ haF) with haZ | haU
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hadj.ne.symm, haZ⟩)
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ha, haU⟩)
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hzc : (Z.erase zz).card ≤ 2 := by
        rw [Finset.card_erase_of_mem hzz]; omega
      omega
    have hclose : ∀ X : Finset V, X ⊆ U → X.card ≤ 2 →
        (∀ zz ∈ Z, ∃ x ∈ X, G.Adj zz x) → False := by
      intro X hXU hXcard hXhit
      let D : Finset V := T ∪ X
      have hXT : Disjoint T X := by
        rw [Finset.disjoint_left]
        intro a haT haX
        exact hFT a (hUF (hXU haX)) haT
      have hDcard : D.card ≤ Fintype.card V - 8 := by
        have hDc : D.card = T.card + X.card := Finset.card_union_of_disjoint hXT
        rw [hDc, hTcard, hneq]
        omega
      have hDdom : IsDomSet G D := by
        intro w
        by_cases hwT : w ∈ T
        · exact ⟨w, Finset.mem_union_left _ hwT, Finset.mem_insert_self w (G.neighborFinset w)⟩
        · by_cases hwF : w ∈ F
          · rcases Finset.mem_union.mp (hZU_union.symm ▸ hwF) with hwZ | hwU
            · obtain ⟨x, hxX, hwx⟩ := hXhit w hwZ
              exact ⟨x, Finset.mem_union_right _ hxX,
                Finset.mem_insert_of_mem ((G.mem_neighborFinset w x).mpr hwx)⟩
            · obtain ⟨t, htT, hwt⟩ := (Finset.mem_filter.mp hwU).2
              exact ⟨t, Finset.mem_union_left _ htT,
                Finset.mem_insert_of_mem ((G.mem_neighborFinset w t).mpr hwt)⟩
          · obtain ⟨t, htT, hwt⟩ := hnotdeep w hwT hwF
            exact ⟨t, Finset.mem_union_left _ htT,
              Finset.mem_insert_of_mem ((G.mem_neighborFinset w t).mpr hwt.symm)⟩
      have hDconn : IsConnectedSet G D := by
        have hzD : z ∈ D := Finset.mem_union_left _ hzT
        have hTsubD : ∀ t ∈ T, t ∈ D := fun t ht => Finset.mem_union_left _ ht
        have hreachD : ∀ a ∈ D, ReachIn G D a z := by
          intro a ha
          rcases Finset.mem_union.mp ha with haT | haX
          · obtain ⟨p, hp⟩ := hTc.2 a haT z hzT
            exact ⟨p, fun w hw => hTsubD w (hp w hw)⟩
          · obtain ⟨t, htT, hat⟩ := (Finset.mem_filter.mp (hXU haX)).2
            have h1 : ReachIn G D a t := s4_reachIn_of_adj G
              (Finset.mem_union_right _ haX) (hTsubD t htT) hat
            obtain ⟨p, hp⟩ := hTc.2 t htT z hzT
            exact s4_reachIn_trans G h1 ⟨p, fun w hw => hTsubD w (hp w hw)⟩
        refine ⟨⟨z, hzD⟩, ?_⟩
        intro a ha b hb
        exact s4_reachIn_trans G (hreachD a ha) (s4_reachIn_symm G (hreachD b hb))
      exact (delZ_s4_cds_contra G hLs hn1 D hDcard hDconn hDdom).elim
    have hvZ : v ∈ Z := Finset.mem_filter.mpr ⟨show v ∈ F from hv, fun t ht => hdeep t ht⟩
    by_cases hb1 : Z.card = 1
    · obtain ⟨z0, hZeq⟩ := Finset.card_eq_one.mp hb1
      have hz0Z : z0 ∈ Z := by rw [hZeq]; exact Finset.mem_singleton_self z0
      have hcard2 := hA2 z0 hz0Z
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset z0 ∩ U).card)
      have huU : u ∈ U := (Finset.mem_inter.mp hu).2
      have hadj : G.Adj z0 u := (G.mem_neighborFinset z0 u).mp (Finset.mem_inter.mp hu).1
      refine hclose {u} (by
        intro a ha
        rw [Finset.mem_singleton.mp ha]
        exact huU) (by simp) ?_
      intro zz hzz
      have hzz0 : zz = z0 := by rw [hZeq] at hzz; exact Finset.mem_singleton.mp hzz
      exact ⟨u, Finset.mem_singleton_self u, by rw [hzz0]; exact hadj⟩
    · by_cases hb2 : Z.card = 2
      · obtain ⟨z0, z1, hz01, hZeq⟩ := Finset.card_eq_two.mp hb2
        have hz0Z : z0 ∈ Z := by rw [hZeq]; exact Finset.mem_insert_self _ _
        have hz1Z : z1 ∈ Z := by
          rw [hZeq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by
          have := hA2 z0 hz0Z; omega : 0 < (G.neighborFinset z0 ∩ U).card)
        obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (by
          have := hA2 z1 hz1Z; omega : 0 < (G.neighborFinset z1 ∩ U).card)
        have hu0U : u0 ∈ U := (Finset.mem_inter.mp hu0).2
        have hu1U : u1 ∈ U := (Finset.mem_inter.mp hu1).2
        have hadj0 : G.Adj z0 u0 := (G.mem_neighborFinset z0 u0).mp (Finset.mem_inter.mp hu0).1
        have hadj1 : G.Adj z1 u1 := (G.mem_neighborFinset z1 u1).mp (Finset.mem_inter.mp hu1).1
        refine hclose {u0, u1} ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact hu0U
          · exact hu1U
        · calc ({u0, u1} : Finset V).card ≤ ({u1} : Finset V).card + 1 :=
              Finset.card_insert_le _ _
            _ = 2 := by simp
        · intro zz hzz
          rw [hZeq] at hzz
          rcases Finset.mem_insert.mp hzz with h | h
          · exact ⟨u0, by simp, by rw [h]; exact hadj0⟩
          · exact ⟨u1, by simp, by rw [Finset.mem_singleton.mp h]; exact hadj1⟩
      · have hZpos : 1 ≤ Z.card := Finset.card_pos.mpr ⟨v, hvZ⟩
        have hb3 : Z.card = 3 := by omega
        obtain ⟨z1, z2, z3, h12, h13, h23, hZeq⟩ := Finset.card_eq_three.mp hb3
        have hz1Z : z1 ∈ Z := by rw [hZeq]; exact Finset.mem_insert_self _ _
        have hz2Z : z2 ∈ Z := by
          rw [hZeq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        have hz3Z : z3 ∈ Z := by
          rw [hZeq]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hA1 := hA2 z1 hz1Z
        have hA2' := hA2 z2 hz2Z
        have hA3 := hA2 z3 hz3Z
        have hU5 : U.card ≤ 5 := by omega
        obtain ⟨X, hXU, hXc, hh1, hh2, hh3⟩ :=
          s4_exists_hit2 U (G.neighborFinset z1 ∩ U) (G.neighborFinset z2 ∩ U)
            (G.neighborFinset z3 ∩ U) Finset.inter_subset_right Finset.inter_subset_right
            Finset.inter_subset_right hA1 hA2' hA3 hU5
        refine hclose X hXU hXc ?_
        intro zz hzz
        rw [hZeq] at hzz
        rcases Finset.mem_insert.mp hzz with h | h
        · obtain ⟨x, hx⟩ := hh1
          rw [h]
          exact ⟨x, (Finset.mem_inter.mp hx).2,
            (G.mem_neighborFinset z1 x).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1⟩
        · rcases Finset.mem_insert.mp h with h | h
          · obtain ⟨x, hx⟩ := hh2
            rw [h]
            exact ⟨x, (Finset.mem_inter.mp hx).2,
              (G.mem_neighborFinset z2 x).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1⟩
          · obtain ⟨x, hx⟩ := hh3
            rw [Finset.mem_singleton.mp h]
            exact ⟨x, (Finset.mem_inter.mp hx).2,
              (G.mem_neighborFinset z3 x).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1⟩

/-- **`hUniq6` as a genuine theorem**: the unique-deep-fibre socket of
`R38_S4_KCells7` with `6 ≤ |F_{i0}|` holds unconditionally (the configuration is
contradictory, hence traceable). -/
theorem delZ_s4_kge3_uniq6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 16)
    (hLs : Ls G < 8) :
    ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ∀ (i0 : Fin (S.card + 1)) (v : V), v ∈ delZ_s4_cutFiber z S f i0 →
      (∀ t ∈ S ∪ {z}, ¬ G.Adj v t) →
      (∀ w : V, w ∉ S ∪ {z} → w ∉ delZ_s4_cutFiber z S f i0 →
        ∃ t ∈ S ∪ {z}, G.Adj t w) →
      6 ≤ (delZ_s4_cutFiber z S f i0).card →
      IsConnectedSet G (S ∪ {z}) → IsTraceable G := by
  intro S hzS hS3 f hf hno i0 v hv hdeep hnotdeep hm hTc
  exact (delZ_s4_kge3_uniq6_contra G hConn z hrest hdz hn1 hn2 hLs S hzS hS3 f hf hno hTc
    i0 v hv hdeep hnotdeep hm).elim

#print axioms WOWII190.delZ_s4_kge3_uniq6_contra
#print axioms WOWII190.delZ_s4_kge3_uniq6

end WOWII190
