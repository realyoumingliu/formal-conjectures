import WOWII190.LongestCycle

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Corollary of `cds_absorption`**: For any connected graph `G` and any nonempty connected
finset `D₀ ⊆ V`, the external neighborhood `N_G(D₀) \ D₀` has size at most `Ls G`. -/
theorem ls_ge_external_nbrs (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (D₀ : Finset V) (hD₀_ne : D₀.Nonempty)
    (hD₀_conn : (G.induce (D₀ : Set V)).Connected) :
    ((Finset.univ.filter (fun v : V => v ∉ D₀ ∧ ∃ u ∈ D₀, G.Adj u v)).card : ℝ) ≤ Ls G := by
  let L₀ : Finset V := Finset.univ.filter (fun v : V => v ∉ D₀ ∧ ∃ u ∈ D₀, G.Adj u v)
  let R : Finset V := (Finset.univ \ D₀).filter (fun v : V => ∀ u ∈ D₀, ¬ G.Adj u v)
  have habs : ((Fintype.card V - D₀.card - R.card : ℕ) : ℝ) ≤ Ls G :=
    cds_absorption G hConn D₀ hD₀_ne hD₀_conn
  have hpart : D₀.card + L₀.card + R.card = Fintype.card V := by
    have hdisj1 : Disjoint D₀ L₀ := Finset.disjoint_left.mpr fun v hvD hvL =>
      (Finset.mem_filter.mp hvL).2.1 hvD
    have hdisj2 : Disjoint (D₀ ∪ L₀) R := Finset.disjoint_left.mpr fun v hvDL hvR => by
      have ⟨hvSD, hno⟩ := Finset.mem_filter.mp hvR
      have hvnotD : v ∉ D₀ := (Finset.mem_sdiff.mp hvSD).2
      rcases Finset.mem_union.mp hvDL with hD | hL
      · exact hvnotD hD
      · obtain ⟨u, huD, hadj⟩ := (Finset.mem_filter.mp hL).2.2
        exact hno u huD hadj
    have hunion : (D₀ ∪ L₀) ∪ R = Finset.univ := by
      ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hD : v ∈ D₀
      · exact Or.inl (Or.inl hD)
      · by_cases hE : ∃ u ∈ D₀, G.Adj u v
        · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hD, hE⟩))
        · push Not at hE
          exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hD⟩, hE⟩)
    calc D₀.card + L₀.card + R.card
        = (D₀ ∪ L₀).card + R.card := by rw [Finset.card_union_of_disjoint hdisj1]
      _ = ((D₀ ∪ L₀) ∪ R).card := (Finset.card_union_of_disjoint hdisj2).symm
      _ = Fintype.card V := by rw [hunion, Finset.card_univ]
  have hEq : L₀.card = Fintype.card V - D₀.card - R.card := by omega
  rw [hEq]; exact habs

omit [Fintype V] [DecidableEq V] in
/-- **Averaging lemma on `powersetCard r A`**. -/
lemma exists_powersetCard_lt_of_sum_lt {A : Finset V} {r B : ℕ}
    (f : Finset V → ℕ)
    (hsum : ∑ X ∈ A.powersetCard r, f X < B * A.card.choose r) :
    ∃ X ∈ A.powersetCard r, f X < B := by
  by_contra hno
  push Not at hno
  have hge : B * A.card.choose r ≤ ∑ X ∈ A.powersetCard r, f X := by
    calc B * A.card.choose r
        = ∑ _X ∈ A.powersetCard r, B := by
          rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, mul_comm]
      _ ≤ ∑ X ∈ A.powersetCard r, f X := Finset.sum_le_sum fun X hX => hno X hX
  omega

/-- **Double counting uncovered vertices over `powersetCard r A`**. -/
lemma sum_uncovered_powersetCard (G : SimpleGraph V) [DecidableRel G.Adj]
    (A W₁ : Finset V) (r : ℕ) :
    ∑ X ∈ A.powersetCard r, (W₁.filter (fun w => ∀ x ∈ X, ¬ G.Adj w x)).card =
      ∑ w ∈ W₁, (A.filter (fun x => ¬ G.Adj w x)).card.choose r := by
  calc ∑ X ∈ A.powersetCard r, (W₁.filter (fun w => ∀ x ∈ X, ¬ G.Adj w x)).card
      = ∑ X ∈ A.powersetCard r, ∑ w ∈ W₁, (if ∀ x ∈ X, ¬ G.Adj w x then 1 else 0) := by
        refine Finset.sum_congr rfl fun X _ => ?_
        rw [Finset.card_filter]
    _ = ∑ w ∈ W₁, ∑ X ∈ A.powersetCard r, (if ∀ x ∈ X, ¬ G.Adj w x then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ w ∈ W₁, (A.filter (fun x => ¬ G.Adj w x)).card.choose r := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Finset.card_filter]
        have hEq : (A.powersetCard r).filter (fun X => ∀ x ∈ X, ¬ G.Adj w x) =
            (A.filter (fun x => ¬ G.Adj w x)).powersetCard r := by
          ext X
          simp only [Finset.mem_filter, Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨hXA, hcard⟩, hno⟩
            exact ⟨fun x hx => Finset.mem_filter.mpr ⟨hXA hx, hno x hx⟩, hcard⟩
          · rintro ⟨hsub, hcard⟩
            exact ⟨⟨fun x hx => (Finset.mem_filter.mp (hsub hx)).1, hcard⟩,
              fun x hx => (Finset.mem_filter.mp (hsub hx)).2⟩
        rw [hEq, Finset.card_powersetCard]

omit [Fintype V] in
/-- **Connectedness of star + attached 2-step leaves**. -/
lemma connected_star_plus_branches (G : SimpleGraph V) (p₀ : V) (A' U : Finset V)
    (hstar : ∀ x ∈ A', G.Adj p₀ x)
    (hU : ∀ u ∈ U, ∃ y ∈ A', G.Adj y u) :
    (G.induce ((insert p₀ A' ∪ U : Finset V) : Set V)).Connected := by
  let D : Finset V := insert p₀ A' ∪ U
  have hp₀D : p₀ ∈ D := Finset.mem_union_left _ (Finset.mem_insert_self p₀ A')
  have hreach_p₀ : ∀ v : (D : Set V), (G.induce (D : Set V)).Reachable ⟨p₀, hp₀D⟩ v := by
    rintro ⟨v, hvD⟩
    have hv' : v ∈ D := hvD
    rcases Finset.mem_union.mp hv' with hv1 | hvU
    · rcases Finset.mem_insert.mp hv1 with rfl | hvA
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (show (G.induce (D : Set V)).Adj ⟨p₀, hp₀D⟩ ⟨v, hvD⟩ from hstar v hvA)
    · obtain ⟨y, hyA, hyu⟩ := hU v hvU
      have hyD : y ∈ D := Finset.mem_union_left _ (Finset.mem_insert_of_mem hyA)
      exact (SimpleGraph.Adj.reachable (show (G.induce (D : Set V)).Adj ⟨p₀, hp₀D⟩ ⟨y, hyD⟩ from hstar y hyA)).trans
        (SimpleGraph.Adj.reachable (show (G.induce (D : Set V)).Adj ⟨y, hyD⟩ ⟨v, hvD⟩ from hyu))
  exact { preconnected := fun u v => (hreach_p₀ u).symm.trans (hreach_p₀ v), nonempty := ⟨⟨p₀, hp₀D⟩⟩ }

/-- **Pure arithmetic strict inequality for `r = 2` averaging** (fast zero-`nlinarith` proof). -/
lemma nonOneTough_r2_arith {s d a q1m q2 q3a : ℕ}
    (hs : 3 ≤ s) (hd_le : 2 * d ≤ s) (ha : s ≤ a)
    (hdm : 1 ≤ d + q2)
    (hub : q1m + 2 * q2 + 3 * q3a + d ≤ 2 * s + 1)
    (h3a : 3 * q3a ≤ 2 * s) :
    q1m * d.choose 2 + (2 * q2 + q3a) * (d + 1).choose 2 < (d + q2) * a.choose 2 := by
  have hchoose2 : ∀ m : ℕ, 2 * m.choose 2 = m * (m - 1) := by
    intro m; rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
  have hA2 : s.choose 2 ≤ a.choose 2 := Nat.choose_le_choose 2 ha
  have hkey : 2 * (q1m * d.choose 2 + (2 * q2 + q3a) * (d + 1).choose 2) <
      2 * ((d + q2) * s.choose 2) := by
    have hL1 : 2 * (q1m * d.choose 2) = q1m * (d * (d - 1)) := by
      rw [← mul_assoc, mul_comm 2 q1m, mul_assoc, hchoose2 d]
    have hL2 : 2 * ((2 * q2 + q3a) * (d + 1).choose 2) = (2 * q2 + q3a) * ((d + 1) * d) := by
      rw [← mul_assoc, mul_comm 2 (2 * q2 + q3a), mul_assoc, hchoose2 (d + 1)]; simp
    have hR : 2 * ((d + q2) * s.choose 2) = (d + q2) * (s * (s - 1)) := by
      rw [← mul_assoc, mul_comm 2 (d + q2), mul_assoc, hchoose2 s]
    rw [mul_add, hL1, hL2, hR]
    have hss_ge_2s : 2 * s ≤ s * (s - 1) := by
      have : 2 ≤ s - 1 := by omega
      calc 2 * s = s * 2 := mul_comm 2 s
        _ ≤ s * (s - 1) := Nat.mul_le_mul_left s this
    by_cases hd0 : d = 0
    · rw [hd0]; simp only [zero_mul, mul_zero, zero_add]
      have hMpos : 1 ≤ q2 := by omega
      exact Nat.mul_pos hMpos (Nat.mul_pos (by omega) (by omega))
    · by_cases hd1_eq : d = 1
      · rw [hd1_eq]; simp only [Nat.sub_self, mul_zero, zero_add]
        have h1 : 2 * q3a < s * (s - 1) := by omega
        have h2 : 4 * q2 ≤ q2 * (s * (s - 1)) := by
          calc 4 * q2 = q2 * 4 := mul_comm 4 q2
            _ ≤ q2 * (s * (s - 1)) := Nat.mul_le_mul_left q2 (by omega)
        have h3 : (2 * q2 + q3a) * ((1 + 1) * 1) = 4 * q2 + 2 * q3a := by ring
        have h4 : (1 + q2) * (s * (s - 1)) = s * (s - 1) + q2 * (s * (s - 1)) := by ring
        omega
      · have hd2 : 2 ≤ d := by omega
        have hd1 : 1 ≤ d := by omega
        have hs1 : 1 ≤ s := by omega
        have h4d_le : 4 * d ≤ s * (s - 1) := by omega
        have h3a_le : q3a * ((d + 1) * d) ≤ 3 * q3a * (d * (d - 1)) := by
          have hsub : (d + 1) * d ≤ 3 * (d * (d - 1)) := by
            have : d + 1 ≤ 3 * (d - 1) := by omega
            calc (d + 1) * d ≤ (3 * (d - 1)) * d := Nat.mul_le_mul_right d this
              _ = 3 * (d * (d - 1)) := by ring
          calc q3a * ((d + 1) * d) ≤ q3a * (3 * (d * (d - 1))) := Nat.mul_le_mul_left q3a hsub
            _ = 3 * q3a * (d * (d - 1)) := by ring
        have hq2_id : 2 * q2 * ((d + 1) * d) = 2 * q2 * (d * (d - 1)) + 4 * q2 * d := by
          have : (d + 1) * d = d * (d - 1) + 2 * d := by
            zify [hd1]; ring
          rw [this]; ring
        have hcombine : q1m * (d * (d - 1)) + (2 * q2 + q3a) * ((d + 1) * d) ≤
            (q1m + 2 * q2 + 3 * q3a) * (d * (d - 1)) + 4 * q2 * d := by
          have hdist : (2 * q2 + q3a) * ((d + 1) * d) = 2 * q2 * ((d + 1) * d) + q3a * ((d + 1) * d) := by ring
          have hdist2 : (q1m + 2 * q2 + 3 * q3a) * (d * (d - 1)) =
              q1m * (d * (d - 1)) + 2 * q2 * (d * (d - 1)) + 3 * q3a * (d * (d - 1)) := by ring
          omega
        have hstep1 : (q1m + 2 * q2 + 3 * q3a) * (d * (d - 1)) ≤ (2 * s + 1 - d) * (d * (d - 1)) :=
          Nat.mul_le_mul_right _ (by omega)
        have hstep2 : (2 * s + 1 - d) * (d - 1) < s * (s - 1) := by
          let x := s - 2 * d
          have hsx : s = 2 * d + x := by omega
          zify [hd1, hs1, show d ≤ 2 * s + 1 by omega]
          have hsxz : (s : ℤ) = 2 * (d : ℤ) + (x : ℤ) := by exact_mod_cast hsx
          rw [hsxz]
          have hd_pos : (0 : ℤ) ≤ d := Int.natCast_nonneg d
          have hx_pos : (0 : ℤ) ≤ x := Int.natCast_nonneg x
          have hdiff : (2 * (d : ℤ) + (x : ℤ)) * (2 * (d : ℤ) + (x : ℤ) - 1) -
              (2 * (2 * (d : ℤ) + (x : ℤ)) + 1 - (d : ℤ)) * ((d : ℤ) - 1) =
              (d : ℤ) * (d : ℤ) + 2 * (d : ℤ) * (x : ℤ) + (x : ℤ) * (x : ℤ) + (x : ℤ) + 1 := by ring
          have h1 : (0 : ℤ) ≤ (d : ℤ) * (d : ℤ) := mul_nonneg hd_pos hd_pos
          have h2 : (0 : ℤ) ≤ 2 * (d : ℤ) * (x : ℤ) := mul_nonneg (by linarith) hx_pos
          have h3 : (0 : ℤ) ≤ (x : ℤ) * (x : ℤ) := mul_nonneg hx_pos hx_pos
          linarith
        have hstep2' : (2 * s + 1 - d) * (d * (d - 1)) < d * (s * (s - 1)) := by
          calc (2 * s + 1 - d) * (d * (d - 1)) = d * ((2 * s + 1 - d) * (d - 1)) := by ring
            _ < d * (s * (s - 1)) := Nat.mul_lt_mul_of_pos_left hstep2 (by omega)
        have hstep3 : 4 * q2 * d ≤ q2 * (s * (s - 1)) := by
          calc 4 * q2 * d = q2 * (4 * d) := by ring
            _ ≤ q2 * (s * (s - 1)) := Nat.mul_le_mul_left q2 h4d_le
        have hRsplit : (d + q2) * (s * (s - 1)) = d * (s * (s - 1)) + q2 * (s * (s - 1)) := by ring
        omega
  have hmono : (d + q2) * s.choose 2 ≤ (d + q2) * a.choose 2 := Nat.mul_le_mul_left _ hA2
  omega

/-- **Unified Non-1-Tough `t ≥ s` Theorem (ALL `s ≥ 3`, ALL `t ≥ s`, ALL `M₂ ≥ 0`, ALL `M₃ ≥ 0`)**:
Let `G` be connected on `V` (`n = |V| ≤ 3s + 2`), `δ(G) ≥ s ≥ 3`, and let `S ⊆ V` have `|S| = t ≥ s`
such that `G - S` has `c ≥ t + 2` connected components. Then `(2 * s : ℝ) ≤ Ls G`. -/
theorem nonOneTough_t_ge_s_ls_ge_two_s (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) {s : ℕ} (hs : 3 ≤ s)
    (hmin : ∀ v : V, s ≤ G.degree v)
    (hn : Fintype.card V ≤ 3 * s + 2)
    (S : Finset V) (ht : s ≤ S.card)
    (hc : S.card + 2 ≤ Fintype.card (G.induce ((Sᶜ : Finset V) : Set V)).ConnectedComponent) :
    (2 * s : ℝ) ≤ Ls G := by
  let t := S.card
  let d := t - s
  let Hsub := G.induce ((Sᶜ : Finset V) : Set V)
  let CType := Hsub.ConnectedComponent
  have hc' : t + 2 ≤ Fintype.card CType := hc
  let compVerts (q : CType) : Finset V :=
    Finset.univ.filter (fun v : V => ∃ hv : v ∈ (Sᶜ : Finset V), Hsub.connectedComponentMk ⟨v, hv⟩ = q)
  have hcomp_disj_S : ∀ q : CType, Disjoint (compVerts q) S := fun q =>
    Finset.disjoint_left.mpr fun v hv hvS => by
      obtain ⟨hvSc, _⟩ := (Finset.mem_filter.mp hv).2
      exact (Finset.mem_compl.mp hvSc) hvS
  have hcomp_pairwise : Set.PairwiseDisjoint (Finset.univ : Finset CType) compVerts := by
    intro q₁ _ q₂ _ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => hne ?_
    obtain ⟨hv1, hq1⟩ := (Finset.mem_filter.mp hv₁).2
    obtain ⟨hv2, hq2⟩ := (Finset.mem_filter.mp hv₂).2
    rw [← hq1, ← hq2]
  have hcomp_nonempty : ∀ q : CType, (compVerts q).Nonempty := fun q => by
    obtain ⟨⟨v, hv⟩, rfl⟩ := q.exists_rep
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, rfl⟩⟩
  have hcomp_biUnion : Finset.univ.biUnion compVerts = Sᶜ := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, compVerts, Finset.mem_filter]
    constructor
    · rintro ⟨_, hv, _⟩; exact hv
    · intro hv; exact ⟨Hsub.connectedComponentMk ⟨v, hv⟩, hv, rfl⟩
  have hcomp_no_cross : ∀ q : CType, ∀ u ∈ compVerts q, ∀ v : V,
      G.Adj u v → v ∉ S → v ∈ compVerts q := by
    intro q u hu v huv hvS
    obtain ⟨huSc, hqu⟩ := (Finset.mem_filter.mp hu).2
    have hvSc : v ∈ (Sᶜ : Finset V) := Finset.mem_compl.mpr hvS
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvSc, ?_⟩
    rw [← hqu]
    exact (SimpleGraph.ConnectedComponent.eq.mpr
      (SimpleGraph.Adj.reachable (show Hsub.Adj ⟨u, huSc⟩ ⟨v, hvSc⟩ from huv))).symm
  let Q1 : Finset CType := Finset.univ.filter (fun q => (compVerts q).card = 1)
  let Q2 : Finset CType := Finset.univ.filter (fun q => (compVerts q).card = 2)
  let Q3 : Finset CType := Finset.univ.filter (fun q => 3 ≤ (compVerts q).card)
  have hQ_disj12 : Disjoint Q1 Q2 := Finset.disjoint_left.mpr fun q h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hQ_disj13 : Disjoint Q1 Q3 := Finset.disjoint_left.mpr fun q h1 h3 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h3).2; omega
  have hQ_disj23 : Disjoint Q2 Q3 := Finset.disjoint_left.mpr fun q h2 h3 => by
    have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h3).2; omega
  have hQ_union : Q1 ∪ Q2 ∪ Q3 = Finset.univ := by
    ext q; simp only [Q1, Q2, Q3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hpos : 1 ≤ (compVerts q).card := Finset.card_pos.mpr (hcomp_nonempty q)
    omega
  have hc_sum : Fintype.card CType = Q1.card + Q2.card + Q3.card := by
    have hd1 : Disjoint (Q1 ∪ Q2) Q3 := Finset.disjoint_union_left.mpr ⟨hQ_disj13, hQ_disj23⟩
    calc Fintype.card CType = (Q1 ∪ Q2 ∪ Q3).card := by rw [hQ_union, Finset.card_univ]
      _ = (Q1 ∪ Q2).card + Q3.card := Finset.card_union_of_disjoint hd1
      _ = Q1.card + Q2.card + Q3.card := by rw [Finset.card_union_of_disjoint hQ_disj12]
  let P_3A (q : CType) : Prop := ∃ u ∈ compVerts q, ((G.neighborFinset u) ∩ compVerts q).card ≤ 1
  let Q3A : Finset CType := Q3.filter P_3A
  let Q3B : Finset CType := Q3.filter (fun q => ¬ P_3A q)
  have hQ3_card : Q3.card = Q3A.card + Q3B.card :=
    (Finset.card_filter_add_card_filter_not (s := Q3) (p := P_3A)).symm
  have hSc_card : (Sᶜ : Finset V).card = ∑ q : CType, (compVerts q).card :=
    calc (Sᶜ : Finset V).card = (Finset.univ.biUnion compVerts).card := congrArg Finset.card hcomp_biUnion.symm
      _ = ∑ q : CType, (compVerts q).card := Finset.card_biUnion hcomp_pairwise
  have hn_ge_sum : t + Q1.card + 2 * Q2.card + 3 * Q3.card ≤ Fintype.card V := by
    have hsum_split : ∑ q : CType, (compVerts q).card =
        (∑ q ∈ Q1, (compVerts q).card) + (∑ q ∈ Q2, (compVerts q).card) + (∑ q ∈ Q3, (compVerts q).card) := by
      have hd1 : Disjoint (Q1 ∪ Q2) Q3 := Finset.disjoint_union_left.mpr ⟨hQ_disj13, hQ_disj23⟩
      calc ∑ q : CType, (compVerts q).card
          = ∑ q ∈ Q1 ∪ Q2 ∪ Q3, (compVerts q).card := by rw [hQ_union]
        _ = (∑ q ∈ Q1 ∪ Q2, (compVerts q).card) + ∑ q ∈ Q3, (compVerts q).card := Finset.sum_union hd1
        _ = (∑ q ∈ Q1, (compVerts q).card) + (∑ q ∈ Q2, (compVerts q).card) + ∑ q ∈ Q3, (compVerts q).card := by
          rw [Finset.sum_union hQ_disj12]
    have h1 : ∑ q ∈ Q1, (compVerts q).card = Q1.card := by
      calc ∑ q ∈ Q1, (compVerts q).card = ∑ _q ∈ Q1, 1 := Finset.sum_congr rfl fun q hq => (Finset.mem_filter.mp hq).2
        _ = Q1.card := by simp
    have h2 : ∑ q ∈ Q2, (compVerts q).card = 2 * Q2.card := by
      calc ∑ q ∈ Q2, (compVerts q).card = ∑ _q ∈ Q2, 2 := Finset.sum_congr rfl fun q hq => (Finset.mem_filter.mp hq).2
        _ = 2 * Q2.card := by simp [mul_comm]
    have h3 : 3 * Q3.card ≤ ∑ q ∈ Q3, (compVerts q).card := by
      calc 3 * Q3.card = ∑ _q ∈ Q3, 3 := by simp [mul_comm]
        _ ≤ ∑ q ∈ Q3, (compVerts q).card := Finset.sum_le_sum fun q hq => (Finset.mem_filter.mp hq).2
    have hcompl : t + (Sᶜ : Finset V).card = Fintype.card V := by
      dsimp [t]; rw [Finset.card_compl]; have := Finset.card_le_univ S; omega
    omega
  have hc_ge : t + 2 ≤ Q1.card + Q2.card + Q3.card := by omega
  have hd_le : 2 * d ≤ s := by omega
  have hQ1_ge : 3 * d + 2 + Q3.card ≤ Q1.card := by omega
  have hQ1_ne : Q1.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨q₀, hq₀Q1⟩ := hQ1_ne
  have hq₀_card : (compVerts q₀).card = 1 := (Finset.mem_filter.mp hq₀Q1).2
  obtain ⟨p₀, hp₀_eq⟩ := Finset.card_eq_one.mp hq₀_card
  have hp₀_mem : p₀ ∈ compVerts q₀ := by rw [hp₀_eq]; exact Finset.mem_singleton_self p₀
  have hp₀_not_S : p₀ ∉ S := Finset.disjoint_left.mp (hcomp_disj_S q₀) hp₀_mem
  let A : Finset V := G.neighborFinset p₀
  have hA_sub_S : A ⊆ S := by
    intro v hv
    by_contra hvS
    have hvq : v ∈ compVerts q₀ := hcomp_no_cross q₀ p₀ hp₀_mem v ((G.mem_neighborFinset p₀ v).mp hv) hvS
    rw [hp₀_eq, Finset.mem_singleton] at hvq
    exact G.loopless.irrefl p₀ (hvq ▸ (G.mem_neighborFinset p₀ v).mp hv)
  have hA_ge_s : s ≤ A.card := by
    change s ≤ (G.neighborFinset p₀).card
    rw [G.card_neighborFinset_eq_degree]; exact hmin p₀
  have hp₀_not_A : p₀ ∉ A := fun h => hp₀_not_S (hA_sub_S h)
  have hmiss_of_int : ∀ q : CType, ∀ w ∈ compVerts q, ∀ b : ℕ,
      ((G.neighborFinset w) ∩ compVerts q).card ≤ b →
      (A.filter (fun x => ¬ G.Adj w x)).card ≤ d + b := by
    intro q w hw b hb
    have hdeg : s ≤ (G.neighborFinset w).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hmin w
    have hsub_ext : (G.neighborFinset w) \ S ⊆ (G.neighborFinset w) ∩ compVerts q := by
      intro v hv
      have ⟨hvw, hvS⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_inter.mpr ⟨hvw, hcomp_no_cross q w hw v ((G.mem_neighborFinset w v).mp hvw) hvS⟩
    have hsplit : (G.neighborFinset w).card =
        ((G.neighborFinset w) ∩ S).card + ((G.neighborFinset w) \ S).card :=
      (Finset.card_inter_add_card_sdiff (G.neighborFinset w) S).symm
    have hext_le : ((G.neighborFinset w) \ S).card ≤ b := le_trans (Finset.card_le_card hsub_ext) hb
    have hdegS : s - b ≤ ((G.neighborFinset w) ∩ S).card := by omega
    have hmiss_eq : A.filter (fun x => ¬ G.Adj w x) = A \ ((G.neighborFinset w) ∩ S) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter, G.mem_neighborFinset]
      constructor
      · rintro ⟨hxA, hna⟩; exact ⟨hxA, fun ⟨ha, _⟩ => hna ha⟩
      · rintro ⟨hxA, hna⟩; exact ⟨hxA, fun ha => hna ⟨ha, hA_sub_S hxA⟩⟩
    rw [hmiss_eq]
    have hsub2 : A \ ((G.neighborFinset w) ∩ S) ⊆ S \ ((G.neighborFinset w) ∩ S) :=
      Finset.sdiff_subset_sdiff hA_sub_S Subset.rfl
    have hle1 := Finset.card_le_card hsub2
    have hle2 : (S \ ((G.neighborFinset w) ∩ S)).card = S.card - ((G.neighborFinset w) ∩ S).card :=
      Finset.card_sdiff_of_subset Finset.inter_subset_right
    omega
  have hQ3B_attach : ∀ q ∈ Q3B, ∃ u ∈ compVerts q, ∃ y ∈ A, G.Adj y u ∧
      2 ≤ ((G.neighborFinset u) ∩ compVerts q).card := by
    intro q hq
    have hq3 : q ∈ Q3 := (Finset.mem_filter.mp hq).1
    have hqdeg : ∀ u ∈ compVerts q, 2 ≤ ((G.neighborFinset u) ∩ compVerts q).card := by
      intro u hu
      have hno : ¬ P_3A q := (Finset.mem_filter.mp hq).2
      dsimp only [P_3A] at hno; push Not at hno
      exact Nat.succ_le_of_lt (hno u hu)
    have hq_size_le : (compVerts q).card ≤ s + 1 - 2 * d := by
      have hrest : Fintype.card CType - 1 ≤ ∑ q' ∈ Finset.univ.erase q, (compVerts q').card := by
        calc Fintype.card CType - 1
            = (Finset.univ.erase q).card := by rw [Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ]
          _ = ∑ _q' ∈ Finset.univ.erase q, 1 := by simp
          _ ≤ ∑ q' ∈ Finset.univ.erase q, (compVerts q').card :=
            Finset.sum_le_sum fun q' _ => Finset.card_pos.mpr (hcomp_nonempty q')
      have htot := Finset.add_sum_erase Finset.univ (fun q' => (compVerts q').card) (Finset.mem_univ q)
      have hcompl : t + (Sᶜ : Finset V).card = Fintype.card V := by
        dsimp [t]; rw [Finset.card_compl]; have := Finset.card_le_univ S; omega
      omega
    by_cases hd0 : d = 0
    · have hAS : A = S := Finset.eq_of_subset_of_card_le hA_sub_S (by omega)
      obtain ⟨u₀, hu₀⟩ := hcomp_nonempty q
      obtain ⟨p⟩ := hConn u₀ p₀
      have hp₀_not_q : p₀ ∉ compVerts q := by
        have hqne : q ≠ q₀ := fun h => by
          subst h; have := (Finset.mem_filter.mp hq3).2; omega
        exact fun hm => Finset.disjoint_left.mp (hcomp_pairwise (Finset.mem_univ q) (Finset.mem_univ q₀) hqne) hm hp₀_mem
      have hwalk_exit : ∀ {a c : V}, G.Walk a c → a ∈ compVerts q → c ∉ compVerts q →
          ∃ u ∈ compVerts q, ∃ y ∈ S, G.Adj y u := by
        intro a c w ha hc_not
        induction w with
        | nil => exact absurd ha hc_not
        | @cons x y z hxy w' ih =>
          by_cases hy : y ∈ compVerts q
          · exact ih hy hc_not
          · by_cases hyS : y ∈ S
            · exact ⟨x, ha, y, hyS, hxy.symm⟩
            · exact absurd (hcomp_no_cross q x ha y hxy hyS) hy
      obtain ⟨u, hu, y, hyS, hyu⟩ := hwalk_exit p hu₀ hp₀_not_q
      exact ⟨u, hu, y, hAS ▸ hyS, hyu, hqdeg u hu⟩
    · obtain ⟨u, hu⟩ := hcomp_nonempty q
      have hint_le : ((G.neighborFinset u) ∩ compVerts q).card ≤ (compVerts q).card - 1 := by
        have hsub : (G.neighborFinset u) ∩ compVerts q ⊆ (compVerts q).erase u := by
          intro v hv
          have ⟨hvu, hvq⟩ := Finset.mem_inter.mp hv
          exact Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl u (h ▸ (G.mem_neighborFinset u v).mp hvu), hvq⟩
        calc ((G.neighborFinset u) ∩ compVerts q).card
            ≤ ((compVerts q).erase u).card := Finset.card_le_card hsub
          _ = (compVerts q).card - 1 := Finset.card_erase_of_mem hu
      have hmiss := hmiss_of_int q u hu ((compVerts q).card - 1) hint_le
      have hhit_pos : 0 < (A.filter (fun x => G.Adj u x)).card := by
        have hsum := Finset.card_filter_add_card_filter_not (s := A) (p := fun x => G.Adj u x)
        omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hhit_pos
      have ⟨hyA, huy⟩ := Finset.mem_filter.mp hy
      exact ⟨u, hu, y, hyA, huy.symm, hqdeg u hu⟩
  let Q1' : Finset CType := Q1.erase q₀
  let I' : Finset V := Q1'.biUnion compVerts
  let P₂ : Finset V := Q2.biUnion compVerts
  let rep3A (q : CType) : V := if h : P_3A q then Classical.choose h else p₀
  have hrep3A_mem : ∀ q ∈ Q3A, rep3A q ∈ compVerts q ∧
      ((G.neighborFinset (rep3A q)) ∩ compVerts q).card ≤ 1 := by
    intro q hq
    have hex : P_3A q := (Finset.mem_filter.mp hq).2
    have hrep_eq : rep3A q = Classical.choose hex := dif_pos hex
    rw [hrep_eq]
    exact Classical.choose_spec hex
  have hrep3A_inj : Set.InjOn rep3A (Q3A : Set CType) := by
    intro q₁ hq₁ q₂ hq₂ heq
    by_contra hne
    have hm1 := (hrep3A_mem q₁ hq₁).1
    have hm2 := (hrep3A_mem q₂ hq₂).1
    rw [heq] at hm1
    exact Finset.disjoint_left.mp (hcomp_pairwise (Finset.mem_univ q₁) (Finset.mem_univ q₂) hne) hm1 hm2
  let WA : Finset V := Q3A.image rep3A
  have hWA_card : WA.card = Q3A.card := Finset.card_image_of_injOn hrep3A_inj
  have hI'_card : I'.card = Q1.card - 1 := by
    rw [Finset.card_biUnion (hcomp_pairwise.subset (Finset.subset_univ _))]
    calc ∑ q ∈ Q1', (compVerts q).card
        = ∑ _q ∈ Q1', 1 := Finset.sum_congr rfl fun q hq => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2
      _ = Q1'.card := by simp
      _ = Q1.card - 1 := Finset.card_erase_of_mem hq₀Q1
  have hP₂_card : P₂.card = 2 * Q2.card := by
    rw [Finset.card_biUnion (hcomp_pairwise.subset (Finset.subset_univ _))]
    calc ∑ q ∈ Q2, (compVerts q).card
        = ∑ _q ∈ Q2, 2 := Finset.sum_congr rfl fun q hq => (Finset.mem_filter.mp hq).2
      _ = 2 * Q2.card := by simp [mul_comm]
  have hdisj_I'P₂ : Disjoint I' P₂ := Finset.disjoint_left.mpr fun v h1 h2 => by
    obtain ⟨q₁, hq₁, hv₁⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨q₂, hq₂, hv₂⟩ := Finset.mem_biUnion.mp h2
    have hne : q₁ ≠ q₂ := fun h => Finset.disjoint_left.mp hQ_disj12 (Finset.mem_of_mem_erase hq₁) (h ▸ hq₂)
    exact Finset.disjoint_left.mp (hcomp_pairwise (Finset.mem_univ q₁) (Finset.mem_univ q₂) hne) hv₁ hv₂
  have hdisj_I'WA : Disjoint I' WA := Finset.disjoint_left.mpr fun v h1 h2 => by
    obtain ⟨q₁, hq₁, hv₁⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp h2
    have hne : q₁ ≠ q₂ := fun h => Finset.disjoint_left.mp hQ_disj13 (Finset.mem_of_mem_erase hq₁)
      (h ▸ (Finset.mem_filter.mp hq₂).1)
    exact Finset.disjoint_left.mp (hcomp_pairwise (Finset.mem_univ q₁) (Finset.mem_univ q₂) hne) hv₁ (hrep3A_mem q₂ hq₂).1
  have hdisj_P₂WA : Disjoint P₂ WA := Finset.disjoint_left.mpr fun v h1 h2 => by
    obtain ⟨q₁, hq₁, hv₁⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp h2
    have hne : q₁ ≠ q₂ := fun h => Finset.disjoint_left.mp hQ_disj23 hq₁ (h ▸ (Finset.mem_filter.mp hq₂).1)
    exact Finset.disjoint_left.mp (hcomp_pairwise (Finset.mem_univ q₁) (Finset.mem_univ q₂) hne) hv₁ (hrep3A_mem q₂ hq₂).1
  let W₁ : Finset V := I' ∪ (P₂ ∪ WA)
  have hdisj_W₁_inner : Disjoint I' (P₂ ∪ WA) := Finset.disjoint_union_right.mpr ⟨hdisj_I'P₂, hdisj_I'WA⟩
  have hW₁_card : W₁.card = Q1.card - 1 + 2 * Q2.card + Q3A.card := by
    rw [Finset.card_union_of_disjoint hdisj_W₁_inner, Finset.card_union_of_disjoint hdisj_P₂WA,
        hI'_card, hP₂_card, hWA_card]; omega
  have hmaster_bound : ∀ X : Finset V, X ⊆ A →
      ((A.card - X.card + (W₁.filter (fun w => ∃ x ∈ X, G.Adj w x)).card + Q3B.card : ℕ) : ℝ) ≤ Ls G := by
    intro X hXA
    let P_att (q : CType) : Prop :=
      ∃ u ∈ compVerts q, ∃ y ∈ A, G.Adj y u ∧ 2 ≤ ((G.neighborFinset u) ∩ compVerts q).card
    let uB (q : CType) : V := if h : P_att q then Classical.choose h else p₀
    let yB (q : CType) : V := if h : P_att q then Classical.choose (Classical.choose_spec h).2 else p₀
    have hB_spec : ∀ q ∈ Q3B, uB q ∈ compVerts q ∧ yB q ∈ A ∧ G.Adj (yB q) (uB q) ∧
        2 ≤ ((G.neighborFinset (uB q)) ∩ compVerts q).card := by
      intro q hq
      have hex : P_att q := hQ3B_attach q hq
      have hu_eq : uB q = Classical.choose hex := dif_pos hex
      have hy_eq : yB q = Classical.choose (Classical.choose_spec hex).2 := dif_pos hex
      rw [hu_eq, hy_eq]
      have h1 := Classical.choose_spec hex
      have h2 := Classical.choose_spec h1.2
      exact ⟨h1.1, h2.1, h2.2.1, h2.2.2⟩
    let Q3B_hit : Finset CType := Q3B.filter (fun q => yB q ∈ X)
    let Q3B_miss : Finset CType := Q3B.filter (fun q => yB q ∉ X)
    have hQ3B_split : Q3B_hit.card + Q3B_miss.card = Q3B.card :=
      Finset.card_filter_add_card_filter_not (s := Q3B) (p := fun q => yB q ∈ X)
    let Y_add : Finset V := Q3B_miss.image yB
    let U_add : Finset V := Q3B_miss.image uB
    have hY_sub_A : Y_add ⊆ A := fun y hy => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
      exact (hB_spec q (Finset.mem_filter.mp hq).1).2.1
    have hY_disj_X : Disjoint Y_add X := Finset.disjoint_left.mpr fun y hy hyX => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hq).2 hyX
    let A' : Finset V := X ∪ Y_add
    have hA'_sub_A : A' ⊆ A := Finset.union_subset hXA hY_sub_A
    let D₀ : Finset V := insert p₀ A' ∪ U_add
    have hD₀_ne : D₀.Nonempty := ⟨p₀, Finset.mem_union_left _ (Finset.mem_insert_self p₀ A')⟩
    have hD₀_conn : (G.induce (D₀ : Set V)).Connected := by
      refine connected_star_plus_branches G p₀ A' U_add
        (fun x hx => (G.mem_neighborFinset p₀ x).mp (hA'_sub_A hx)) ?_
      intro u hu
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
      exact ⟨yB q, Finset.mem_union_right X (Finset.mem_image_of_mem yB hq),
        (hB_spec q (Finset.mem_filter.mp hq).1).2.2.1⟩
    have hL := ls_ge_external_nbrs G hConn D₀ hD₀_ne hD₀_conn
    let L₀ := Finset.univ.filter (fun v : V => v ∉ D₀ ∧ ∃ u ∈ D₀, G.Adj u v)
    let L_A : Finset V := A \ A'
    let L_W : Finset V := W₁.filter (fun w => ∃ x ∈ X, G.Adj w x)
    let L_hit : Finset V := Q3B_hit.image uB
    let L_miss : Finset V := Q3B_miss.biUnion (fun q => (G.neighborFinset (uB q)) ∩ compVerts q)
    have hU_in_Q3B : ∀ u ∈ U_add, ∃ q ∈ Q3B_miss, u = uB q ∧ u ∈ compVerts q := by
      intro u hu
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
      exact ⟨q, hq, rfl, (hB_spec q (Finset.mem_filter.mp hq).1).1⟩
    have hW₁_in_other : ∀ w ∈ W₁, ∃ q : CType, q ∉ Q3B ∧ q ≠ q₀ ∧ w ∈ compVerts q := by
      intro w hw
      rcases Finset.mem_union.mp hw with h1 | h23
      · obtain ⟨q, hq, hwq⟩ := Finset.mem_biUnion.mp h1
        have hq1 := Finset.mem_of_mem_erase hq
        exact ⟨q, fun h => Finset.disjoint_left.mp hQ_disj13 hq1 (Finset.mem_filter.mp h).1,
          (Finset.mem_erase.mp hq).1, hwq⟩
      · rcases Finset.mem_union.mp h23 with h2 | h3
        · obtain ⟨q, hq, hwq⟩ := Finset.mem_biUnion.mp h2
          exact ⟨q, fun h => Finset.disjoint_left.mp hQ_disj23 hq (Finset.mem_filter.mp h).1,
            fun h => Finset.disjoint_left.mp hQ_disj12 hq₀Q1 (h ▸ hq), hwq⟩
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h3
          exact ⟨q, fun h => (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp hq).2,
            fun h => Finset.disjoint_left.mp hQ_disj13 hq₀Q1 (h ▸ (Finset.mem_filter.mp hq).1),
            (hrep3A_mem q hq).1⟩
    have hsub_LA : L_A ⊆ L₀ := by
      intro v hv
      have ⟨hvA, hvA'⟩ := Finset.mem_sdiff.mp hv
      have hv_not_U : v ∉ U_add := fun hvU => by
        obtain ⟨q, hq, _, hvq⟩ := hU_in_Q3B v hvU
        exact Finset.disjoint_left.mp (hcomp_disj_S q) hvq (hA_sub_S hvA)
      have hv_ne_p₀ : v ≠ p₀ := fun h => hp₀_not_A (h ▸ hvA)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_, p₀,
        Finset.mem_union_left _ (Finset.mem_insert_self p₀ A'), (G.mem_neighborFinset p₀ v).mp hvA⟩
      simp [D₀, hv_ne_p₀, hvA', hv_not_U]
    have hsub_LW : L_W ⊆ L₀ := by
      intro w hw
      have ⟨hwW₁, x, hxX, hadj⟩ := Finset.mem_filter.mp hw
      obtain ⟨q, hq_not_3B, hq_ne_q₀, hwq⟩ := hW₁_in_other w hwW₁
      have hw_not_S : w ∉ S := Finset.disjoint_left.mp (hcomp_disj_S q) hwq
      have hw_ne_p₀ : w ≠ p₀ := fun h =>
        Finset.disjoint_left.mp (hcomp_pairwise (Finset.mem_univ q) (Finset.mem_univ q₀) hq_ne_q₀)
          hwq (h ▸ hp₀_mem)
      have hw_not_U : w ∉ U_add := fun hwU => by
        obtain ⟨q', hq', _, hwq'⟩ := hU_in_Q3B w hwU
        have hne : q ≠ q' := fun h => hq_not_3B (h ▸ (Finset.mem_filter.mp hq').1)
        exact Finset.disjoint_left.mp (hcomp_pairwise (Finset.mem_univ q) (Finset.mem_univ q') hne) hwq hwq'
      have hw_not_D₀ : w ∉ D₀ := by
        simp only [D₀, Finset.mem_union, Finset.mem_insert, not_or]
        exact ⟨⟨hw_ne_p₀, fun hwA' => hw_not_S (hA_sub_S (hA'_sub_A hwA'))⟩, hw_not_U⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_not_D₀, x,
        Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_union_left Y_add hxX)), hadj.symm⟩
    have hsub_Lhit : L_hit ⊆ L₀ := by
      intro v hv
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
      have hq3B : q ∈ Q3B := (Finset.mem_filter.mp hq).1
      have hyX : yB q ∈ X := (Finset.mem_filter.mp hq).2
      have hspec := hB_spec q hq3B
      have hv_not_S : uB q ∉ S := Finset.disjoint_left.mp (hcomp_disj_S q) hspec.1
      have hq_ne_q₀ : q ≠ q₀ := fun h =>
        Finset.disjoint_left.mp hQ_disj13 hq₀Q1 (h ▸ (Finset.mem_filter.mp hq3B).1)
      have hv_ne_p₀ : uB q ≠ p₀ := fun h =>
        Finset.disjoint_left.mp (hcomp_pairwise (Finset.mem_univ q) (Finset.mem_univ q₀) hq_ne_q₀)
          hspec.1 (h ▸ hp₀_mem)
      have hv_not_U : uB q ∉ U_add := fun hvU => by
        obtain ⟨q', hq', _, hvq'⟩ := hU_in_Q3B (uB q) hvU
        have hne : q ≠ q' := fun h => (Finset.mem_filter.mp hq').2 (h ▸ hyX)
        exact Finset.disjoint_left.mp (hcomp_pairwise (Finset.mem_univ q) (Finset.mem_univ q') hne) hspec.1 hvq'
      have hv_not_D₀ : uB q ∉ D₀ := by
        simp only [D₀, Finset.mem_union, Finset.mem_insert, not_or]
        exact ⟨⟨hv_ne_p₀, fun hA' => hv_not_S (hA_sub_S (hA'_sub_A hA'))⟩, hv_not_U⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_not_D₀, yB q,
        Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_union_left Y_add hyX)), hspec.2.2.1⟩
    have hsub_Lmiss : L_miss ⊆ L₀ := by
      intro v hv
      obtain ⟨q, hq, hvmem⟩ := Finset.mem_biUnion.mp hv
      have hq3B : q ∈ Q3B := (Finset.mem_filter.mp hq).1
      have ⟨hvnbr, hvq⟩ := Finset.mem_inter.mp hvmem
      have hadj : G.Adj (uB q) v := (G.mem_neighborFinset (uB q) v).mp hvnbr
      have hv_ne_u : v ≠ uB q := fun h => G.loopless.irrefl (uB q) (h ▸ hadj)
      have hv_not_S : v ∉ S := Finset.disjoint_left.mp (hcomp_disj_S q) hvq
      have hq_ne_q₀ : q ≠ q₀ := fun h =>
        Finset.disjoint_left.mp hQ_disj13 hq₀Q1 (h ▸ (Finset.mem_filter.mp hq3B).1)
      have hv_ne_p₀ : v ≠ p₀ := fun h =>
        Finset.disjoint_left.mp (hcomp_pairwise (Finset.mem_univ q) (Finset.mem_univ q₀) hq_ne_q₀)
          hvq (h ▸ hp₀_mem)
      have hv_not_U : v ∉ U_add := fun hvU => by
        obtain ⟨q', hq', heq, hvq'⟩ := hU_in_Q3B v hvU
        by_cases hqq' : q = q'
        · subst hqq'; exact hv_ne_u heq
        · exact Finset.disjoint_left.mp (hcomp_pairwise (Finset.mem_univ q) (Finset.mem_univ q') hqq') hvq hvq'
      have hv_not_D₀ : v ∉ D₀ := by
        simp only [D₀, Finset.mem_union, Finset.mem_insert, not_or]
        exact ⟨⟨hv_ne_p₀, fun hA' => hv_not_S (hA_sub_S (hA'_sub_A hA'))⟩, hv_not_U⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_not_D₀, uB q,
        Finset.mem_union_right _ (Finset.mem_image_of_mem uB hq), hadj⟩
    have hd_AW : Disjoint L_A L_W := Finset.disjoint_left.mpr fun v hvA hvW => by
      obtain ⟨q, _, _, hvq⟩ := hW₁_in_other v (Finset.mem_filter.mp hvW).1
      exact Finset.disjoint_left.mp (hcomp_disj_S q) hvq (hA_sub_S (Finset.mem_sdiff.mp hvA).1)
    have hd_Ahit : Disjoint L_A L_hit := Finset.disjoint_left.mpr fun v hvA hvH => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hvH
      exact Finset.disjoint_left.mp (hcomp_disj_S q) (hB_spec q (Finset.mem_filter.mp hq).1).1
        (hA_sub_S (Finset.mem_sdiff.mp hvA).1)
    have hd_Amiss : Disjoint L_A L_miss := Finset.disjoint_left.mpr fun v hvA hvM => by
      obtain ⟨q, _, hvmem⟩ := Finset.mem_biUnion.mp hvM
      exact Finset.disjoint_left.mp (hcomp_disj_S q) (Finset.mem_inter.mp hvmem).2
        (hA_sub_S (Finset.mem_sdiff.mp hvA).1)
    have hd_Whit : Disjoint L_W L_hit := Finset.disjoint_left.mpr fun v hvW hvH => by
      obtain ⟨q₁, hq₁, _, hv₁⟩ := hW₁_in_other v (Finset.mem_filter.mp hvW).1
      obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp hvH
      have hne : q₁ ≠ q₂ := fun h => hq₁ (h ▸ (Finset.mem_filter.mp hq₂).1)
      exact Finset.disjoint_left.mp (hcomp_pairwise (Finset.mem_univ q₁) (Finset.mem_univ q₂) hne)
        hv₁ (hB_spec q₂ (Finset.mem_filter.mp hq₂).1).1
    have hd_Wmiss : Disjoint L_W L_miss := Finset.disjoint_left.mpr fun v hvW hvM => by
      obtain ⟨q₁, hq₁, _, hv₁⟩ := hW₁_in_other v (Finset.mem_filter.mp hvW).1
      obtain ⟨q₂, hq₂, hvmem⟩ := Finset.mem_biUnion.mp hvM
      have hne : q₁ ≠ q₂ := fun h => hq₁ (h ▸ (Finset.mem_filter.mp hq₂).1)
      exact Finset.disjoint_left.mp (hcomp_pairwise (Finset.mem_univ q₁) (Finset.mem_univ q₂) hne)
        hv₁ (Finset.mem_inter.mp hvmem).2
    have hd_hitmiss : Disjoint L_hit L_miss := Finset.disjoint_left.mpr fun v hvH hvM => by
      obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hvH
      obtain ⟨q₂, hq₂, hvmem⟩ := Finset.mem_biUnion.mp hvM
      have hne : q₁ ≠ q₂ := fun h => (Finset.mem_filter.mp hq₂).2 (h ▸ (Finset.mem_filter.mp hq₁).2)
      exact Finset.disjoint_left.mp (hcomp_pairwise (Finset.mem_univ q₁) (Finset.mem_univ q₂) hne)
        (hB_spec q₁ (Finset.mem_filter.mp hq₁).1).1 (Finset.mem_inter.mp hvmem).2
    have hLA_ge : A.card - X.card - Q3B_miss.card ≤ L_A.card := by
      have hcardA' : A'.card = X.card + Y_add.card := Finset.card_union_of_disjoint hY_disj_X.symm
      have hYle : Y_add.card ≤ Q3B_miss.card := Finset.card_image_le
      have hLAeq : L_A.card = A.card - A'.card := Finset.card_sdiff_of_subset hA'_sub_A
      omega
    have hLhit_eq : L_hit.card = Q3B_hit.card := by
      refine Finset.card_image_of_injOn fun q₁ hq₁ q₂ hq₂ heq => ?_
      by_contra hne
      have h1 := (hB_spec q₁ (Finset.mem_filter.mp hq₁).1).1
      have h2 := (hB_spec q₂ (Finset.mem_filter.mp hq₂).1).1
      rw [heq] at h1
      exact Finset.disjoint_left.mp (hcomp_pairwise (Finset.mem_univ q₁) (Finset.mem_univ q₂) hne) h1 h2
    have hLmiss_ge : 2 * Q3B_miss.card ≤ L_miss.card := by
      have hpw : Set.PairwiseDisjoint (Q3B_miss : Set CType)
          (fun q => (G.neighborFinset (uB q)) ∩ compVerts q) := fun q₁ _ q₂ _ hne =>
        Finset.disjoint_of_subset_left Finset.inter_subset_right
          (Finset.disjoint_of_subset_right Finset.inter_subset_right
            (hcomp_pairwise (Finset.mem_univ q₁) (Finset.mem_univ q₂) hne))
      rw [Finset.card_biUnion hpw]
      calc 2 * Q3B_miss.card = ∑ _q ∈ Q3B_miss, 2 := by simp [mul_comm]
        _ ≤ ∑ q ∈ Q3B_miss, ((G.neighborFinset (uB q)) ∩ compVerts q).card :=
          Finset.sum_le_sum fun q hq => (hB_spec q (Finset.mem_filter.mp hq).1).2.2.2
    have hUsub : ((L_A ∪ L_W) ∪ L_hit) ∪ L_miss ⊆ L₀ :=
      Finset.union_subset (Finset.union_subset (Finset.union_subset hsub_LA hsub_LW) hsub_Lhit) hsub_Lmiss
    have hcard_comb : L_A.card + L_W.card + L_hit.card + L_miss.card ≤ L₀.card := by
      have h1 := Finset.card_le_card hUsub
      have hd12 : Disjoint (L_A ∪ L_W) L_hit := Finset.disjoint_union_left.mpr ⟨hd_Ahit, hd_Whit⟩
      have hd123 : Disjoint ((L_A ∪ L_W) ∪ L_hit) L_miss :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd_Amiss, hd_Wmiss⟩, hd_hitmiss⟩
      rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
          Finset.card_union_of_disjoint hd_AW] at h1
      exact h1
    have hnat : A.card - X.card + L_W.card + Q3B.card ≤ L₀.card := by omega
    exact le_trans (by exact_mod_cast hnat) hL
  by_cases h00 : d = 0 ∧ Q2.card = 0
  · obtain ⟨hd0, hM20⟩ := h00
    have hWA_lt_A : WA.card < A.card := by omega
    have hsum1 : ∑ X ∈ A.powersetCard 1, (W₁.filter (fun w => ∀ x ∈ X, ¬ G.Adj w x)).card <
        1 * A.card.choose 1 := by
      rw [sum_uncovered_powersetCard G A W₁ 1, Nat.choose_one_right, one_mul]
      rw [Finset.sum_union hdisj_W₁_inner, Finset.sum_union hdisj_P₂WA]
      have h1 : ∑ w ∈ I', (A.filter (fun x => ¬ G.Adj w x)).card.choose 1 = 0 := by
        refine Finset.sum_eq_zero fun w hw => ?_
        obtain ⟨q, hq, hwq⟩ := Finset.mem_biUnion.mp hw
        have hq1 : (compVerts q).card = 1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2
        have hint0 : ((G.neighborFinset w) ∩ compVerts q).card ≤ 0 := by
          have hsub : (G.neighborFinset w) ∩ compVerts q ⊆ (compVerts q).erase w := fun v hv =>
            Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl w (h ▸ (G.mem_neighborFinset w v).mp (Finset.mem_inter.mp hv).1),
              (Finset.mem_inter.mp hv).2⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hwq, hq1] at this; exact this
        have hm := hmiss_of_int q w hwq 0 hint0
        rw [Nat.choose_one_right]; omega
      have h2 : ∑ w ∈ P₂, (A.filter (fun x => ¬ G.Adj w x)).card.choose 1 = 0 := by
        have hP2e : P₂ = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hP2e, Finset.sum_empty]
      have h3 : ∑ w ∈ WA, (A.filter (fun x => ¬ G.Adj w x)).card.choose 1 ≤ WA.card := by
        calc ∑ w ∈ WA, (A.filter (fun x => ¬ G.Adj w x)).card.choose 1
            ≤ ∑ _w ∈ WA, 1 := Finset.sum_le_sum fun w hw => by
              obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hw
              have ⟨hmem, hint⟩ := hrep3A_mem q hq
              have hm := hmiss_of_int q (rep3A q) hmem 1 hint
              rw [Nat.choose_one_right]; omega
          _ = WA.card := by simp
      omega
    obtain ⟨X, hXmem, hXlt⟩ := exists_powersetCard_lt_of_sum_lt _ hsum1
    have ⟨hXA, hXcard⟩ := Finset.mem_powersetCard.mp hXmem
    have hbound := hmaster_bound X hXA
    have hcov_split : (W₁.filter (fun w => ∃ x ∈ X, G.Adj w x)).card +
        (W₁.filter (fun w => ∀ x ∈ X, ¬ G.Adj w x)).card = W₁.card := by
      have hcompl : W₁.filter (fun w => ∀ x ∈ X, ¬ G.Adj w x) =
          W₁.filter (fun w => ¬ ∃ x ∈ X, G.Adj w x) := by
        ext w; simp only [Finset.mem_filter, not_exists, not_and]
      rw [hcompl, Finset.card_filter_add_card_filter_not]
    have h2s_le : 2 * s ≤ A.card - X.card + (W₁.filter (fun w => ∃ x ∈ X, G.Adj w x)).card + Q3B.card := by
      have hW1_eq : W₁.card = Q1.card - 1 + Q3A.card := by omega
      have hcov_eq : (W₁.filter (fun w => ∃ x ∈ X, G.Adj w x)).card = W₁.card := by omega
      have hA_sub : s - 1 ≤ A.card - X.card := by omega
      omega
    calc (2 * s : ℝ) = ((2 * s : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((A.card - X.card + (W₁.filter (fun w => ∃ x ∈ X, G.Adj w x)).card + Q3B.card : ℕ) : ℝ) := by
        exact_mod_cast h2s_le
      _ ≤ Ls G := hbound
  · have hsum_le : ∑ X ∈ A.powersetCard 2, (W₁.filter (fun w => ∀ x ∈ X, ¬ G.Adj w x)).card ≤
        (Q1.card - 1) * d.choose 2 + (2 * Q2.card + Q3A.card) * (d + 1).choose 2 := by
      rw [sum_uncovered_powersetCard G A W₁ 2, Finset.sum_union hdisj_W₁_inner, Finset.sum_union hdisj_P₂WA]
      have h1 : ∑ w ∈ I', (A.filter (fun x => ¬ G.Adj w x)).card.choose 2 ≤
          (Q1.card - 1) * d.choose 2 := by
        calc ∑ w ∈ I', (A.filter (fun x => ¬ G.Adj w x)).card.choose 2
            ≤ ∑ _w ∈ I', d.choose 2 := Finset.sum_le_sum fun w hw => by
              obtain ⟨q, hq, hwq⟩ := Finset.mem_biUnion.mp hw
              have hq1 : (compVerts q).card = 1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2
              have hint0 : ((G.neighborFinset w) ∩ compVerts q).card ≤ 0 := by
                have hsub : (G.neighborFinset w) ∩ compVerts q ⊆ (compVerts q).erase w := fun v hv =>
                  Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl w (h ▸ (G.mem_neighborFinset w v).mp (Finset.mem_inter.mp hv).1),
                    (Finset.mem_inter.mp hv).2⟩
                have := Finset.card_le_card hsub
                rw [Finset.card_erase_of_mem hwq, hq1] at this; exact this
              exact Nat.choose_le_choose 2 (by have := hmiss_of_int q w hwq 0 hint0; omega)
          _ = I'.card * d.choose 2 := by rw [Finset.sum_const, smul_eq_mul]
          _ = (Q1.card - 1) * d.choose 2 := by rw [hI'_card]
      have h2 : ∑ w ∈ P₂, (A.filter (fun x => ¬ G.Adj w x)).card.choose 2 ≤
          (2 * Q2.card) * (d + 1).choose 2 := by
        calc ∑ w ∈ P₂, (A.filter (fun x => ¬ G.Adj w x)).card.choose 2
            ≤ ∑ _w ∈ P₂, (d + 1).choose 2 := Finset.sum_le_sum fun w hw => by
              obtain ⟨q, hq, hwq⟩ := Finset.mem_biUnion.mp hw
              have hq2 : (compVerts q).card = 2 := (Finset.mem_filter.mp hq).2
              have hint1 : ((G.neighborFinset w) ∩ compVerts q).card ≤ 1 := by
                have hsub : (G.neighborFinset w) ∩ compVerts q ⊆ (compVerts q).erase w := fun v hv =>
                  Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl w (h ▸ (G.mem_neighborFinset w v).mp (Finset.mem_inter.mp hv).1),
                    (Finset.mem_inter.mp hv).2⟩
                have := Finset.card_le_card hsub
                rw [Finset.card_erase_of_mem hwq, hq2] at this; exact this
              exact Nat.choose_le_choose 2 (hmiss_of_int q w hwq 1 hint1)
          _ = P₂.card * (d + 1).choose 2 := by rw [Finset.sum_const, smul_eq_mul]
          _ = (2 * Q2.card) * (d + 1).choose 2 := by rw [hP₂_card]
      have h3 : ∑ w ∈ WA, (A.filter (fun x => ¬ G.Adj w x)).card.choose 2 ≤
          Q3A.card * (d + 1).choose 2 := by
        calc ∑ w ∈ WA, (A.filter (fun x => ¬ G.Adj w x)).card.choose 2
            ≤ ∑ _w ∈ WA, (d + 1).choose 2 := Finset.sum_le_sum fun w hw => by
              obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hw
              have ⟨hmem, hint⟩ := hrep3A_mem q hq
              exact Nat.choose_le_choose 2 (hmiss_of_int q (rep3A q) hmem 1 hint)
          _ = WA.card * (d + 1).choose 2 := by rw [Finset.sum_const, smul_eq_mul]
          _ = Q3A.card * (d + 1).choose 2 := by rw [hWA_card]
      nlinarith
    have hstrict : (Q1.card - 1) * d.choose 2 + (2 * Q2.card + Q3A.card) * (d + 1).choose 2 <
        (d + Q2.card) * A.card.choose 2 :=
      nonOneTough_r2_arith hs hd_le hA_ge_s (by omega) (by omega) (by omega)
    have hsum_strict : ∑ X ∈ A.powersetCard 2, (W₁.filter (fun w => ∀ x ∈ X, ¬ G.Adj w x)).card <
        (d + Q2.card) * A.card.choose 2 := lt_of_le_of_lt hsum_le hstrict
    obtain ⟨X, hXmem, hXlt⟩ := exists_powersetCard_lt_of_sum_lt _ hsum_strict
    have ⟨hXA, hXcard⟩ := Finset.mem_powersetCard.mp hXmem
    have hbound := hmaster_bound X hXA
    have hcov_split : (W₁.filter (fun w => ∃ x ∈ X, G.Adj w x)).card +
        (W₁.filter (fun w => ∀ x ∈ X, ¬ G.Adj w x)).card = W₁.card := by
      have hcompl : W₁.filter (fun w => ∀ x ∈ X, ¬ G.Adj w x) =
          W₁.filter (fun w => ¬ ∃ x ∈ X, G.Adj w x) := by
        ext w; simp only [Finset.mem_filter, not_exists, not_and]
      rw [hcompl, Finset.card_filter_add_card_filter_not]
    have h2s_le : 2 * s ≤ A.card - X.card + (W₁.filter (fun w => ∃ x ∈ X, G.Adj w x)).card + Q3B.card := by
      have hA_sub : s - 2 ≤ A.card - X.card := by omega
      have hcov_ge : W₁.card + 1 - (d + Q2.card) ≤ (W₁.filter (fun w => ∃ x ∈ X, G.Adj w x)).card := by omega
      omega
    calc (2 * s : ℝ) = ((2 * s : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((A.card - X.card + (W₁.filter (fun w => ∃ x ∈ X, G.Adj w x)).card + Q3B.card : ℕ) : ℝ) := by
        exact_mod_cast h2s_le
      _ ≤ Ls G := hbound

end WOWII190
