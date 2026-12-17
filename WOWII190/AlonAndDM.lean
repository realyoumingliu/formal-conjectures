import WOWII190.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace WOWII190

open SimpleGraph Finset BigOperators Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Connectivity Helper Lemmas -/

omit [Fintype V] [DecidableEq V] in
lemma reachIn_refl {G : SimpleGraph V} {C : Finset V} {u : V} (hu : u ∈ C) :
    ReachIn G C u u :=
  ⟨.nil, by simp [hu]⟩

omit [Fintype V] [DecidableEq V] in
lemma reachIn_symm {G : SimpleGraph V} {C : Finset V} {u v : V} (h : ReachIn G C u v) :
    ReachIn G C v u := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.reverse, ?_⟩
  intro w hw
  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
  exact hp w hw

omit [Fintype V] [DecidableEq V] in
lemma reachIn_trans {G : SimpleGraph V} {C : Finset V} {u v w : V}
    (h1 : ReachIn G C u v) (h2 : ReachIn G C v w) : ReachIn G C u w := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  refine ⟨p.append q, ?_⟩
  intro x hx
  rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
  rcases hx with hx | hx
  · exact hp x hx
  · exact hq x (List.mem_of_mem_tail hx)

omit [Fintype V] [DecidableEq V] in
lemma reachIn_mono {G : SimpleGraph V} {C C' : Finset V} (hsub : C ⊆ C')
    {u v : V} (h : ReachIn G C u v) : ReachIn G C' u v := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun w hw => hsub (hp w hw)⟩

omit [Fintype V] in
lemma isConnectedSet_insert {G : SimpleGraph V} {C : Finset V} {u d : V}
    (hC : IsConnectedSet G C) (hd : d ∈ C) (hadj : G.Adj u d) :
    IsConnectedSet G (insert u C) := by
  have hsub : C ⊆ insert u C := Finset.subset_insert u C
  refine ⟨⟨u, Finset.mem_insert_self u C⟩, ?_⟩
  intro x hx y hy
  have h_to_d : ∀ z ∈ insert u C, ReachIn G (insert u C) z d := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzC
    · refine ⟨.cons hadj .nil, ?_⟩
      intro w hw
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_insert_self w C
      · exact hsub hd
    · exact reachIn_mono hsub (hC.2 z hzC d hd)
  exact reachIn_trans (h_to_d x hx) (reachIn_symm (h_to_d y hy))

/-! ## Universal Absorption Lemma -/

/-- Any connected nonempty set `D0` in a connected graph extends to a connected
    dominating set `D` with `|D| ≤ |D0| + |undom G D0|`. -/
theorem universal_absorption (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (D0 : Finset V) (hConn : IsConnectedSet G D0) :
    ∃ D : Finset V, D0 ⊆ D ∧ IsConnectedSet G D ∧ IsDomSet G D ∧
      D.card ≤ D0.card + (undom G D0).card := by
  suffices h : ∀ k : ℕ, ∀ D0 : Finset V, IsConnectedSet G D0 → (undom G D0).card = k →
      ∃ D : Finset V, D0 ⊆ D ∧ IsConnectedSet G D ∧ IsDomSet G D ∧ D.card ≤ D0.card + k from
    h (undom G D0).card D0 hConn rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro D0 hConn hk
    by_cases hEmpty : (undom G D0) = ∅
    · refine ⟨D0, Subset.rfl, hConn, ?_, by omega⟩
      intro v
      by_contra hnot
      push Not at hnot
      have hv : v ∈ undom G D0 := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hnot⟩
      rw [hEmpty] at hv
      exact Finset.notMem_empty v hv
    · have hRne : (undom G D0).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
      let P (ℓ : ℕ) : Prop := ∃ d ∈ D0, ∃ r ∈ undom G D0, ∃ p : G.Walk d r, p.length = ℓ
      have hPex : ∃ ℓ, P ℓ := by
        obtain ⟨d, hd⟩ := hConn.1
        obtain ⟨r, hr⟩ := hRne
        obtain ⟨p⟩ := hG d r
        exact ⟨p.length, d, hd, r, hr, p, rfl⟩
      let ℓ := Nat.find hPex
      obtain ⟨d, hd, r, hr, p, hplen⟩ := Nat.find_spec hPex
      have hmin : ∀ ℓ' < ℓ, ¬ P ℓ' := fun ℓ' hlt => Nat.find_min hPex hlt
      have hℓ_ge2 : 2 ≤ ℓ := by
        by_contra hlt
        have hle1 : p.length ≤ 1 := by omega
        cases p with
        | nil =>
          have := (Finset.mem_filter.mp hr).2 d hd
          exact this (Finset.mem_insert_self d _)
        | @cons _ u _ hadj q =>
          cases q with
          | nil =>
            have := (Finset.mem_filter.mp hr).2 d hd
            exact this (Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hadj.symm))
          | cons _ _ => simp at hle1
      cases p with
      | nil => simp at hplen; omega
      | @cons _ u _ hadj1 q =>
        cases q with
        | nil => simp at hplen; omega
        | @cons _ w _ hadj2 q2 =>
          have hw_undom : w ∈ undom G D0 := by
            by_contra hnot
            rw [undom, Finset.mem_filter] at hnot
            push Not at hnot
            obtain ⟨d', hd', hd'N⟩ := hnot (Finset.mem_univ w)
            rw [closedN, Finset.mem_insert] at hd'N
            rcases hd'N with rfl | hd'adj
            · exact hmin q2.length (by simp at hplen; omega) ⟨d', hd', r, hr, q2, rfl⟩
            · rw [G.mem_neighborFinset] at hd'adj
              exact hmin (q2.length + 1) (by simp at hplen; omega)
                ⟨d', hd', r, hr, .cons hd'adj.symm q2, by simp⟩
          let D1 := insert u D0
          have hConn1 : IsConnectedSet G D1 := isConnectedSet_insert hConn hd hadj1.symm
          have hsub_undom : undom G D1 ⊆ (undom G D0).erase w := by
            intro v hv
            rw [Finset.mem_erase]
            rw [undom, Finset.mem_filter] at hv
            refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ v,
              fun x hx => hv.2 x (Finset.mem_insert_of_mem hx)⟩⟩
            intro hvw
            subst hvw
            exact hv.2 u (Finset.mem_insert_self u D0)
              (Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hadj2.symm))
          have hk1_lt : (undom G D1).card < k := by
            calc (undom G D1).card ≤ ((undom G D0).erase w).card := Finset.card_le_card hsub_undom
              _ = (undom G D0).card - 1 := Finset.card_erase_of_mem hw_undom
              _ < k := by
                have hpos : 0 < (undom G D0).card := Finset.card_pos.mpr hRne
                omega
          obtain ⟨D, hDsub, hDConn, hDDom, hDcard⟩ := ih (undom G D1).card hk1_lt D1 hConn1 rfl
          refine ⟨D, (Finset.subset_insert u D0).trans hDsub, hDConn, hDDom, ?_⟩
          have hD1card : D1.card ≤ D0.card + 1 := Finset.card_insert_le u D0
          omega

/-! ## Duchet–Meyniel Theorem (`γ_c ≤ 3γ - 2`) -/

noncomputable def compOf (G : SimpleGraph V) (C : Finset V) (u : V) : Finset V :=
  C.filter (fun v => ReachIn G C u v)

noncomputable def compSet (G : SimpleGraph V) (C : Finset V) : Finset (Finset V) :=
  C.image (compOf G C)

omit [Fintype V] [DecidableEq V] in
lemma compOf_eq_of_reachIn {G : SimpleGraph V} {C : Finset V} {u v : V}
    (h : ReachIn G C u v) : compOf G C u = compOf G C v := by
  ext w
  simp only [compOf, Finset.mem_filter]
  exact ⟨fun ⟨hw, huw⟩ => ⟨hw, reachIn_trans (reachIn_symm h) huw⟩,
         fun ⟨hw, hvw⟩ => ⟨hw, reachIn_trans h hvw⟩⟩

omit [Fintype V] in
lemma card_compSet_le (G : SimpleGraph V) (C : Finset V) :
    (compSet G C).card ≤ C.card :=
  Finset.card_image_le

omit [Fintype V] in
lemma isConnectedSet_of_card_compSet_le_one {G : SimpleGraph V} {C : Finset V}
    (hC : C.Nonempty) (h1 : (compSet G C).card ≤ 1) : IsConnectedSet G C := by
  refine ⟨hC, ?_⟩
  intro u hu v hv
  have hmemU : compOf G C u ∈ compSet G C := Finset.mem_image_of_mem _ hu
  have hmemV : compOf G C v ∈ compSet G C := Finset.mem_image_of_mem _ hv
  have heq : compOf G C u = compOf G C v :=
    Finset.card_le_one.mp h1 (compOf G C u) hmemU (compOf G C v) hmemV
  have hv_in : v ∈ compOf G C v := Finset.mem_filter.mpr ⟨hv, reachIn_refl hv⟩
  rw [← heq] at hv_in
  exact (Finset.mem_filter.mp hv_in).2

lemma merge_step_duchet_meyniel (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (C : Finset V) (hDom : IsDomSet G C)
    (h2 : 2 ≤ (compSet G C).card) :
    ∃ C' : Finset V, C ⊆ C' ∧ IsDomSet G C' ∧
      C'.card ≤ C.card + 2 ∧ (compSet G C').card < (compSet G C).card := by
  obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp (by omega : 1 < (compSet G C).card)
  obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨v0, hv0, rfl⟩ := Finset.mem_image.mp hB
  let Aset := compOf G C u0
  let Bset := C \ Aset
  have hu0A : u0 ∈ Aset := Finset.mem_filter.mpr ⟨hu0, reachIn_refl hu0⟩
  have hv0B : v0 ∈ Bset := by
    rw [Finset.mem_sdiff]
    refine ⟨hv0, fun hmem => hAB ?_⟩
    exact compOf_eq_of_reachIn (Finset.mem_filter.mp hmem).2
  let P (ℓ : ℕ) : Prop := ∃ a ∈ Aset, ∃ b ∈ Bset, ∃ p : G.Walk a b, p.length = ℓ
  have hPex : ∃ ℓ, P ℓ := by
    obtain ⟨p⟩ := hG u0 v0
    exact ⟨p.length, u0, hu0A, v0, hv0B, p, rfl⟩
  let ℓ := Nat.find hPex
  obtain ⟨a, haA, b, hbB, p, hplen⟩ := Nat.find_spec hPex
  have hmin : ∀ ℓ' < ℓ, ¬ P ℓ' := fun ℓ' hlt => Nat.find_min hPex hlt
  have haC : a ∈ C := (Finset.mem_filter.mp haA).1
  have hbC : b ∈ C := (Finset.mem_sdiff.mp hbB).1
  have hℓ_le3 : p.length ≤ 3 := by
    by_contra hgt
    have hge4 : 4 ≤ p.length := by omega
    cases p with
    | nil => simp at hge4
    | @cons _ x1 _ hadj1 q1 =>
      cases q1 with
      | nil => simp at hge4
      | @cons _ x2 _ hadj2 q2 =>
        obtain ⟨c, hcC, hcN⟩ := hDom x2
        have hq2len : 2 ≤ q2.length := by simp at hge4; omega
        by_cases hcA : c ∈ Aset
        · rw [closedN, Finset.mem_insert] at hcN
          rcases hcN with rfl | hcadj
          · exact hmin q2.length (by simp at hplen; omega) ⟨c, hcA, b, hbB, q2, rfl⟩
          · rw [G.mem_neighborFinset] at hcadj
            exact hmin (q2.length + 1) (by simp at hplen; omega)
              ⟨c, hcA, b, hbB, .cons hcadj.symm q2, by simp⟩
        · have hcB : c ∈ Bset := Finset.mem_sdiff.mpr ⟨hcC, hcA⟩
          rw [closedN, Finset.mem_insert] at hcN
          rcases hcN with rfl | hcadj
          · exact hmin 2 (by omega) ⟨a, haA, c, hcB, .cons hadj1 (.cons hadj2 .nil), rfl⟩
          · rw [G.mem_neighborFinset] at hcadj
            exact hmin 3 (by omega)
              ⟨a, haA, c, hcB, .cons hadj1 (.cons hadj2 (.cons hcadj .nil)), rfl⟩
  let C' := C ∪ p.support.toFinset
  have hsub : C ⊆ C' := Finset.subset_union_left
  have hDom' : IsDomSet G C' := fun v => by
    obtain ⟨u, huC, huN⟩ := hDom v
    exact ⟨u, hsub huC, huN⟩
  have hcard' : C'.card ≤ C.card + 2 := by
    have h1 : C' = C ∪ (p.support.toFinset \ {a, b}) := by
      ext x
      simp only [C', Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (hx | hx)
        · exact Or.inl hx
        · by_cases hxa : x = a
          · exact Or.inl (hxa ▸ haC)
          · by_cases hxb : x = b
            · exact Or.inl (hxb ▸ hbC)
            · exact Or.inr ⟨hx, by tauto⟩
      · rintro (hx | ⟨hx, _⟩)
        · exact Or.inl hx
        · exact Or.inr hx
    rw [h1]
    have hab_ne : a ≠ b := by
      intro hab; subst hab
      exact (Finset.mem_sdiff.mp hbB).2 haA
    have hab_sub : ({a, b} : Finset V) ⊆ p.support.toFinset := by
      intro x hx
      rw [List.mem_toFinset]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact SimpleGraph.Walk.start_mem_support p
      · rw [Finset.mem_singleton.mp hx]
        exact SimpleGraph.Walk.end_mem_support p
    have hsdiff : (p.support.toFinset \ {a, b}).card ≤ 2 := by
      have hlen : p.support.toFinset.card ≤ p.length + 1 := by
        calc p.support.toFinset.card ≤ p.support.length := List.toFinset_card_le _
          _ = p.length + 1 := SimpleGraph.Walk.length_support p
      have h2ab : ({a, b} : Finset V).card = 2 := Finset.card_pair hab_ne
      have hadd := Finset.card_sdiff_add_card_eq_card hab_sub
      omega
    calc (C ∪ (p.support.toFinset \ {a, b})).card
        ≤ C.card + (p.support.toFinset \ {a, b}).card := Finset.card_union_le _ _
      _ ≤ C.card + 2 := by omega
  have hcomp_eq : compSet G C' = C.image (compOf G C') := by
    apply Finset.Subset.antisymm
    · intro X hX
      obtain ⟨w, hwC', rfl⟩ := Finset.mem_image.mp hX
      rcases Finset.mem_union.mp hwC' with hwC | hwp
      · exact Finset.mem_image_of_mem _ hwC
      · rw [List.mem_toFinset] at hwp
        have hwa : ReachIn G C' w a := by
          refine ⟨(p.takeUntil w hwp).reverse, ?_⟩
          intro z hz
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
          exact Finset.mem_union_right C (List.mem_toFinset.mpr
            (SimpleGraph.Walk.support_takeUntil_subset_support p hwp hz))
        rw [compOf_eq_of_reachIn hwa]
        exact Finset.mem_image_of_mem _ haC
    · exact Finset.image_subset_image hsub
  have hcard_lt : (compSet G C').card < (compSet G C).card := by
    let f : Finset V → Finset V := fun X =>
      if h : X.Nonempty then compOf G C' (Classical.choose h) else ∅
    have hf_val : ∀ x ∈ C, f (compOf G C x) = compOf G C' x := by
      intro x hx
      have hne : (compOf G C x).Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, reachIn_refl hx⟩⟩
      simp only [f, dif_pos hne]
      have hch := Classical.choose_spec hne
      have hrx : ReachIn G C x (Classical.choose hne) := (Finset.mem_filter.mp hch).2
      exact compOf_eq_of_reachIn (reachIn_symm (reachIn_mono hsub hrx))
    have hsurj : compSet G C' ⊆ (compSet G C).image f := by
      rw [hcomp_eq]
      intro Y hY
      obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp hY
      rw [← hf_val x hxC]
      exact Finset.mem_image_of_mem f (Finset.mem_image_of_mem _ hxC)
    have hca_mem : compOf G C a ∈ compSet G C := Finset.mem_image_of_mem _ haC
    have hcb_mem : compOf G C b ∈ compSet G C := Finset.mem_image_of_mem _ hbC
    have hcab_ne : compOf G C a ≠ compOf G C b := by
      intro heq
      have hba : ReachIn G C a b := by
        have : b ∈ compOf G C b := Finset.mem_filter.mpr ⟨hbC, reachIn_refl hbC⟩
        rw [← heq] at this
        exact (Finset.mem_filter.mp this).2
      have hbu0 : ReachIn G C u0 b := reachIn_trans (Finset.mem_filter.mp haA).2 hba
      exact (Finset.mem_sdiff.mp hbB).2 (Finset.mem_filter.mpr ⟨hbC, hbu0⟩)
    have hfab_eq : f (compOf G C a) = f (compOf G C b) := by
      rw [hf_val a haC, hf_val b hbC]
      apply compOf_eq_of_reachIn
      exact ⟨p, fun w hw => Finset.mem_union_right C (List.mem_toFinset.mpr hw)⟩
    have hsub_erase : (compSet G C).image f ⊆ ((compSet G C).erase (compOf G C b)).image f := by
      intro Y hY
      obtain ⟨X, hXC, rfl⟩ := Finset.mem_image.mp hY
      by_cases hXb : X = compOf G C b
      · subst hXb
        rw [← hfab_eq]
        exact Finset.mem_image_of_mem f (Finset.mem_erase.mpr ⟨hcab_ne, hca_mem⟩)
      · exact Finset.mem_image_of_mem f (Finset.mem_erase.mpr ⟨hXb, hXC⟩)
    calc (compSet G C').card ≤ ((compSet G C).image f).card := Finset.card_le_card hsurj
      _ ≤ (((compSet G C).erase (compOf G C b)).image f).card := Finset.card_le_card hsub_erase
      _ ≤ ((compSet G C).erase (compOf G C b)).card := Finset.card_image_le
      _ = (compSet G C).card - 1 := Finset.card_erase_of_mem hcb_mem
      _ < (compSet G C).card := by omega
  exact ⟨C', hsub, hDom', hcard', hcard_lt⟩

theorem duchet_meyniel (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (D : Finset V) (hDne : D.Nonempty) (hDom : IsDomSet G D) :
    ∃ C : Finset V, D ⊆ C ∧ IsConnectedSet G C ∧ IsDomSet G C ∧ C.card ≤ 3 * D.card - 2 := by
  suffices h : ∀ m : ℕ, ∀ C0 : Finset V, C0.Nonempty → IsDomSet G C0 →
      (compSet G C0).card ≤ m + 1 →
      ∃ C : Finset V, C0 ⊆ C ∧ IsConnectedSet G C ∧ IsDomSet G C ∧ C.card ≤ C0.card + 2 * m by
    have hDpos : 1 ≤ D.card := Finset.card_pos.mpr hDne
    have hcomp : (compSet G D).card ≤ (D.card - 1) + 1 := by
      have := card_compSet_le G D; omega
    obtain ⟨C, hsub, hConn, hDomC, hcard⟩ := h (D.card - 1) D hDne hDom hcomp
    refine ⟨C, hsub, hConn, hDomC, ?_⟩; omega
  intro m
  induction m with
  | zero =>
    intro C0 hne hDom0 hle
    exact ⟨C0, Subset.rfl, isConnectedSet_of_card_compSet_le_one hne hle, hDom0, by omega⟩
  | succ m ih =>
    intro C0 hne hDom0 hle
    by_cases h1 : (compSet G C0).card ≤ 1
    · exact ⟨C0, Subset.rfl, isConnectedSet_of_card_compSet_le_one hne h1, hDom0, by omega⟩
    · obtain ⟨C1, hsub1, hDom1, hcard1, hlt1⟩ :=
        merge_step_duchet_meyniel G hG C0 hDom0 (by omega)
      have hne1 : C1.Nonempty := hne.mono hsub1
      obtain ⟨C, hsub2, hConn, hDomC, hcard2⟩ := ih C1 hne1 hDom1 (by omega)
      exact ⟨C, hsub1.trans hsub2, hConn, hDomC, by omega⟩

/-! ## Alon (1990) Probabilistic Domination Bound -/

lemma card_closedN (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (closedN G v).card = G.degree v + 1 := by
  unfold closedN
  rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v), G.card_neighborFinset_eq_degree]

omit [Fintype V] in
lemma sum_powerset_bern (S : Finset V) (p : ℝ) :
    ∑ X ∈ S.powerset, p ^ X.card * (1 - p) ^ (S.card - X.card) = 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
      rw [hcard]
      have h1 : ∑ X ∈ s.powerset, p ^ X.card * (1 - p) ^ (s.card + 1 - X.card) =
          (1 - p) * ∑ X ∈ s.powerset, p ^ X.card * (1 - p) ^ (s.card - X.card) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro X hX
        have hle : X.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hX)
        have hsub : s.card + 1 - X.card = (s.card - X.card) + 1 := by omega
        rw [hsub, pow_succ]; ring
      have h2 : ∑ X ∈ s.powerset.image (insert a), p ^ X.card * (1 - p) ^ (s.card + 1 - X.card) =
          p * ∑ X ∈ s.powerset, p ^ X.card * (1 - p) ^ (s.card - X.card) := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro X hX
          have haX : a ∉ X := fun h => ha (Finset.mem_powerset.mp hX h)
          rw [Finset.card_insert_of_notMem haX, pow_succ]
          have hsub : s.card + 1 - (X.card + 1) = s.card - X.card := by omega
          rw [hsub]; ring
        · intro X hX Y hY hXY
          have haX : a ∉ X := fun h => ha (Finset.mem_powerset.mp hX h)
          have haY : a ∉ Y := fun h => ha (Finset.mem_powerset.mp hY h)
          have := congrArg (fun T => T.erase a) hXY
          simpa [Finset.erase_insert haX, Finset.erase_insert haY] using this
      rw [h1, h2, ih]; ring
    · rw [Finset.disjoint_left]
      intro X hX hX2
      rw [Finset.mem_image] at hX2
      obtain ⟨Y, _, rfl⟩ := hX2
      exact ha (Finset.mem_powerset.mp hX (Finset.mem_insert_self a Y))

lemma sum_powerset_bern_mem (v : V) (p : ℝ) :
    ∑ X ∈ (Finset.univ : Finset V).powerset.filter (fun X => v ∈ X),
      p ^ X.card * (1 - p) ^ (Fintype.card V - X.card) = p := by
  let s := (Finset.univ : Finset V).erase v
  have hv : v ∉ s := Finset.notMem_erase v Finset.univ
  have hfilt : (Finset.univ : Finset V).powerset.filter (fun X => v ∈ X) =
      s.powerset.image (insert v) := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image, s]
    constructor
    · intro ⟨_, hvX⟩
      refine ⟨X.erase v, ?_, Finset.insert_erase hvX⟩
      intro x hx
      rw [Finset.mem_erase] at hx ⊢
      exact ⟨hx.1, Finset.mem_univ x⟩
    · rintro ⟨Y, _, rfl⟩
      exact ⟨Finset.subset_univ _, Finset.mem_insert_self v Y⟩
  rw [hfilt, Finset.sum_image]
  · have hcard : Fintype.card V = s.card + 1 := by
      have := Finset.card_erase_add_one (Finset.mem_univ v)
      simpa [s] using this.symm
    rw [hcard]
    have hpull : ∑ Y ∈ s.powerset,
        p ^ (insert v Y).card * (1 - p) ^ (s.card + 1 - (insert v Y).card) =
        p * ∑ Y ∈ s.powerset, p ^ Y.card * (1 - p) ^ (s.card - Y.card) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro Y hY
      have hvY : v ∉ Y := fun h => hv (Finset.mem_powerset.mp hY h)
      rw [Finset.card_insert_of_notMem hvY, pow_succ]
      have hsub : s.card + 1 - (Y.card + 1) = s.card - Y.card := by omega
      rw [hsub]; ring
    rw [hpull, sum_powerset_bern s p, mul_one]
  · intro X hX Y hY hXY
    have hvX : v ∉ X := fun h => hv (Finset.mem_powerset.mp hX h)
    have hvY : v ∉ Y := fun h => hv (Finset.mem_powerset.mp hY h)
    have := congrArg (fun T => T.erase v) hXY
    simpa [Finset.erase_insert hvX, Finset.erase_insert hvY] using this

lemma sum_powerset_bern_disjoint (A : Finset V) (p : ℝ) :
    ∑ X ∈ (Finset.univ : Finset V).powerset.filter (fun X => Disjoint A X),
      p ^ X.card * (1 - p) ^ (Fintype.card V - X.card) = (1 - p) ^ A.card := by
  let s := (Finset.univ : Finset V) \ A
  have hfilt : (Finset.univ : Finset V).powerset.filter (fun X => Disjoint A X) = s.powerset := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_powerset, s, Finset.subset_sdiff]
    exact ⟨fun h => ⟨Finset.subset_univ _, h.2.symm⟩, fun h => ⟨Finset.subset_univ _, h.2.symm⟩⟩
  rw [hfilt]
  have hcard : Fintype.card V = s.card + A.card := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    simpa [s] using this.symm
  rw [hcard]
  have hpull : ∑ X ∈ s.powerset,
      p ^ X.card * (1 - p) ^ (s.card + A.card - X.card) =
      (1 - p) ^ A.card * ∑ X ∈ s.powerset, p ^ X.card * (1 - p) ^ (s.card - X.card) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro X hX
    have hle : X.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hX)
    have hsub : s.card + A.card - X.card = (s.card - X.card) + A.card := by omega
    rw [hsub, pow_add]; ring
  rw [hpull, sum_powerset_bern s p, mul_one]

theorem alon_domination_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (hd_pos : 1 ≤ d) (hdeg : ∀ v : V, d ≤ G.degree v) :
    ∃ D : Finset V, IsDomSet G D ∧
      (D.card : ℝ) ≤ (Fintype.card V : ℝ) * (1 + Real.log ((d : ℝ) + 1)) / ((d : ℝ) + 1) := by
  let p : ℝ := Real.log ((d : ℝ) + 1) / ((d : ℝ) + 1)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hd1_gt1 : (1 : ℝ) < (d : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    linarith
  have hlog_pos : 0 < Real.log ((d : ℝ) + 1) := Real.log_pos hd1_gt1
  have hlog_le : Real.log ((d : ℝ) + 1) ≤ (d : ℝ) := by
    have := Real.log_le_sub_one_of_pos hd1_pos
    linarith
  have hp_pos : 0 < p := div_pos hlog_pos hd1_pos
  have hp_lt1 : p < 1 := by rw [div_lt_one hd1_pos]; linarith
  have h1mp_pos : 0 < 1 - p := by linarith
  let undomX (X : Finset V) : Finset V := Finset.univ.filter (fun v => Disjoint (closedN G v) X)
  let w (X : Finset V) : ℝ := p ^ X.card * (1 - p) ^ (Fintype.card V - X.card)
  have hw_nonneg : ∀ X ∈ (Finset.univ : Finset V).powerset, 0 ≤ w X := fun X _ => by
    unfold w; positivity
  have hw_sum : ∑ X ∈ (Finset.univ : Finset V).powerset, w X = 1 := by
    simpa [w] using sum_powerset_bern (Finset.univ : Finset V) p
  have hE_card : ∑ X ∈ (Finset.univ : Finset V).powerset, w X * (X.card : ℝ) =
      (Fintype.card V : ℝ) * p := by
    have hrewrite : ∀ X : Finset V,
        w X * (X.card : ℝ) = ∑ v : V, if v ∈ X then w X else 0 := by
      intro X
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    have hinner : ∀ v : V,
        ∑ X ∈ (Finset.univ : Finset V).powerset, (if v ∈ X then w X else 0) = p := by
      intro v
      rw [← Finset.sum_filter]
      exact sum_powerset_bern_mem v p
    simp_rw [hinner]
    simp
  have hE_undom : ∑ X ∈ (Finset.univ : Finset V).powerset, w X * ((undomX X).card : ℝ) ≤
      (Fintype.card V : ℝ) * (1 - p) ^ (d + 1) := by
    have hrewrite : ∀ X : Finset V,
        w X * ((undomX X).card : ℝ) = ∑ v : V, if Disjoint (closedN G v) X then w X else 0 := by
      intro X
      have hcard : ((undomX X).card : ℝ) = ∑ v : V, if Disjoint (closedN G v) X then (1 : ℝ) else 0 := by
        simp [undomX]
      rw [hcard, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      split_ifs <;> ring
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    have hinner : ∀ v : V,
        ∑ X ∈ (Finset.univ : Finset V).powerset,
          (if Disjoint (closedN G v) X then w X else 0) ≤ (1 - p) ^ (d + 1) := by
      intro v
      rw [← Finset.sum_filter, sum_powerset_bern_disjoint (closedN G v) p, card_closedN]
      exact pow_le_pow_of_le_one (le_of_lt h1mp_pos) (by linarith) (Nat.add_le_add_right (hdeg v) 1)
    calc ∑ v : V, ∑ X ∈ (Finset.univ : Finset V).powerset,
            (if Disjoint (closedN G v) X then w X else 0)
        ≤ ∑ _v : V, (1 - p) ^ (d + 1) := Finset.sum_le_sum (fun v _ => hinner v)
      _ = (Fintype.card V : ℝ) * (1 - p) ^ (d + 1) := by simp
  have hpow_le : (1 - p) ^ (d + 1) ≤ 1 / ((d : ℝ) + 1) := by
    have h1 : 1 - p ≤ Real.exp (-p) := by
      have := Real.add_one_le_exp (-p); linarith
    calc (1 - p) ^ (d + 1) ≤ (Real.exp (-p)) ^ (d + 1) :=
          pow_le_pow_left₀ (le_of_lt h1mp_pos) h1 (d + 1)
      _ = Real.exp (-((d : ℝ) + 1) * p) := by
          rw [← Real.exp_nat_mul]; push_cast; ring_nf
      _ = Real.exp (-Real.log ((d : ℝ) + 1)) := by
          congr 1; dsimp [p]; field_simp
      _ = 1 / ((d : ℝ) + 1) := by
          rw [Real.exp_neg, Real.exp_log hd1_pos, one_div]
  let B : ℝ := (Fintype.card V : ℝ) * (1 + Real.log ((d : ℝ) + 1)) / ((d : ℝ) + 1)
  have hsum_le : ∑ X ∈ (Finset.univ : Finset V).powerset,
      w X * (((X ∪ undomX X).card : ℝ)) ≤ B := by
    have hstep : ∑ X ∈ (Finset.univ : Finset V).powerset, w X * (((X ∪ undomX X).card : ℝ)) ≤
        ∑ X ∈ (Finset.univ : Finset V).powerset, w X * ((X.card : ℝ) + ((undomX X).card : ℝ)) := by
      apply Finset.sum_le_sum
      intro X hX
      have hu : ((X ∪ undomX X).card : ℝ) ≤ (X.card : ℝ) + ((undomX X).card : ℝ) := by
        exact_mod_cast Finset.card_union_le X (undomX X)
      exact mul_le_mul_of_nonneg_left hu (hw_nonneg X hX)
    have hadd : ∑ X ∈ (Finset.univ : Finset V).powerset, w X * ((X.card : ℝ) + ((undomX X).card : ℝ)) =
        (∑ X ∈ (Finset.univ : Finset V).powerset, w X * (X.card : ℝ)) +
        (∑ X ∈ (Finset.univ : Finset V).powerset, w X * ((undomX X).card : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro X _; ring
    have hB : (Fintype.card V : ℝ) * p + (Fintype.card V : ℝ) * (1 / ((d : ℝ) + 1)) = B := by
      dsimp [p, B]; ring
    calc ∑ X ∈ (Finset.univ : Finset V).powerset, w X * (((X ∪ undomX X).card : ℝ))
        ≤ (Fintype.card V : ℝ) * p + (Fintype.card V : ℝ) * (1 - p) ^ (d + 1) := by linarith
      _ ≤ (Fintype.card V : ℝ) * p + (Fintype.card V : ℝ) * (1 / ((d : ℝ) + 1)) := by
          have hn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := by positivity
          nlinarith
      _ = B := hB
  by_contra h_none
  push Not at h_none
  have hstrict : ∀ X ∈ (Finset.univ : Finset V).powerset,
      B < ((X ∪ undomX X).card : ℝ) := by
    intro X _
    apply h_none (X ∪ undomX X)
    intro v
    by_cases hdisj : Disjoint (closedN G v) X
    · exact ⟨v, Finset.mem_union_right X (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hdisj⟩),
        Finset.mem_insert_self v _⟩
    · rw [Finset.not_disjoint_iff] at hdisj
      obtain ⟨u, huN, huX⟩ := hdisj
      exact ⟨u, Finset.mem_union_left _ huX, huN⟩
  have hgt : ∑ X ∈ (Finset.univ : Finset V).powerset, w X * B <
      ∑ X ∈ (Finset.univ : Finset V).powerset, w X * (((X ∪ undomX X).card : ℝ)) := by
    apply Finset.sum_lt_sum
    · intro X hX
      exact mul_le_mul_of_nonneg_left (le_of_lt (hstrict X hX)) (hw_nonneg X hX)
    · refine ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
      have hw0 : 0 < w ∅ := by unfold w; positivity
      exact mul_lt_mul_of_pos_left (hstrict ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))) hw0
  rw [← Finset.sum_mul, hw_sum, one_mul] at hgt
  linarith

/-! ## Combined Alon (1990) + Duchet–Meyniel Leaf Lower Bound -/

/-- **Combined Alon + Duchet–Meyniel Bound (`Ls G ≥ n - (3n(1+log(d+1))/(d+1) - 2)`)**:
    100% self-contained, 0 sorry, 0 custom axioms. -/
theorem alon_dm_ls_bound [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (d : ℕ) (hd_pos : 1 ≤ d) (hdeg : ∀ v : V, d ≤ G.degree v) :
    (Fintype.card V : ℝ) -
      (3 * ((Fintype.card V : ℝ) * (1 + Real.log ((d : ℝ) + 1)) / ((d : ℝ) + 1)) - 2) ≤ Ls G := by
  obtain ⟨D, hDom, hDcard⟩ := alon_domination_bound G d hd_pos hdeg
  have hDne : D.Nonempty := by
    obtain ⟨v0⟩ := ‹Nonempty V›
    obtain ⟨u, huD, _⟩ := hDom v0
    exact ⟨u, huD⟩
  obtain ⟨C, _, hCConn, hCDom, hCcard⟩ := duchet_meyniel G hG D hDne hDom
  have hLs := ls_ge_of_cds G C hCConn hCDom
  have hCleN : C.card ≤ Fintype.card V := Finset.card_le_univ C
  have hDge1 : 1 ≤ D.card := Finset.card_pos.mpr hDne
  have hCcardR : (C.card : ℝ) ≤ 3 * (D.card : ℝ) - 2 := by
    have h1 : (C.card : ℝ) ≤ ((3 * D.card - 2 : ℕ) : ℝ) := by exact_mod_cast hCcard
    have h2 : ((3 * D.card - 2 : ℕ) : ℝ) = 3 * (D.card : ℝ) - 2 := by
      have : 2 ≤ 3 * D.card := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    linarith
  have hsubR : ((Fintype.card V - C.card : ℕ) : ℝ) = (Fintype.card V : ℝ) - (C.card : ℝ) := by
    rw [Nat.cast_sub hCleN]
  rw [hsubR] at hLs
  linarith

end WOWII190
