import WOWII190.ToughMaster

/-! # `TheoremA_S4_N1516.lean` — Branch B (`¬ IsOneTough (JoinK1 G)`) for `s = 4, n ∈ {15, 16}` (0 sorry)
Proves `nonOneTough_s4_n1516`: if `G` is connected on `15` or `16` vertices with `δ(G) ≥ 4` and
`¬ IsOneTough (JoinK1 G)`, then `(8 : ℝ) ≤ Ls G`. -/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For any connected graph `G` and vertex `v₀`, `(G.degree v₀ : ℝ) ≤ Ls G`. -/
private lemma ls_ge_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (v₀ : V) : (G.degree v₀ : ℝ) ≤ Ls G := by
  have hne : ({v₀} : Finset V).Nonempty := Finset.singleton_nonempty v₀
  have hconn : (G.induce (({v₀} : Finset V) : Set V)).Connected := by
    refine { preconnected := fun a b => ?_, nonempty := ⟨⟨v₀, Finset.mem_singleton_self v₀⟩⟩ }
    have ha : a = ⟨v₀, Finset.mem_singleton_self v₀⟩ := Subtype.ext (Finset.mem_singleton.mp a.2)
    have hb : b = ⟨v₀, Finset.mem_singleton_self v₀⟩ := Subtype.ext (Finset.mem_singleton.mp b.2)
    rw [ha, hb]
  have hL := ls_ge_external_nbrs G hG {v₀} hne hconn
  have hEq : Finset.univ.filter (fun v : V => v ∉ ({v₀} : Finset V) ∧ ∃ u ∈ ({v₀} : Finset V), G.Adj u v) =
      G.neighborFinset v₀ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      exists_eq_left, G.mem_neighborFinset]
    exact ⟨fun h => h.2, fun h => ⟨fun heq => G.loopless.irrefl v₀ (heq ▸ h), h⟩⟩
  rw [hEq, G.card_neighborFinset_eq_degree] at hL
  exact hL

/-- Double-counting edges between `T` and `S`: `∑ u ∈ T, |N(u) ∩ S| ≤ ∑ v ∈ S, deg(v)`. -/
private lemma sum_deg_ge_of_edges_from (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) :
    ∑ u ∈ T, ((G.neighborFinset u) ∩ S).card ≤ ∑ v ∈ S, G.degree v := by
  calc ∑ u ∈ T, ((G.neighborFinset u) ∩ S).card
      = ∑ u ∈ T, ∑ v ∈ S, (if G.Adj u v then 1 else 0) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.card_filter]
          congr 1; ext v
          simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_filter]
          exact and_comm
    _ = ∑ v ∈ S, ∑ u ∈ T, (if G.Adj v u then 1 else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
          simp only [G.adj_comm]
    _ ≤ ∑ v ∈ S, G.degree v := Finset.sum_le_sum fun v _ => by
          rw [← G.card_neighborFinset_eq_degree, ← Finset.card_filter]
          exact Finset.card_le_card fun u hu => (G.mem_neighborFinset v u).mpr (Finset.mem_filter.mp hu).2

/-- Pigeonhole on `S`: if `7 * |S| < ∑_{v ∈ S} deg(v)`, then `∃ v₀ ∈ S, deg(v₀) ≥ 8`, so `8 ≤ Ls G`. -/
private lemma ls_ge_eight_of_sum_deg_gt (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (S : Finset V) (hsum : 7 * S.card < ∑ v ∈ S, G.degree v) :
    (8 : ℝ) ≤ Ls G := by
  have hex : ∃ v₀ ∈ S, 8 ≤ G.degree v₀ := by
    by_contra hno
    push Not at hno
    have hle : ∑ v ∈ S, G.degree v ≤ 7 * S.card := by
      calc ∑ v ∈ S, G.degree v ≤ ∑ _v ∈ S, 7 := Finset.sum_le_sum fun v hv => by have := hno v hv; omega
        _ = 7 * S.card := by simp [mul_comm]
    omega
  obtain ⟨v₀, _, hdeg⟩ := hex
  exact (show (8 : ℝ) ≤ (G.degree v₀ : ℝ) by exact_mod_cast hdeg).trans (ls_ge_degree G hG v₀)

/-- Every vertex `u` in fiber `cutFiber S f i` has `5 ≤ |N(u) ∩ S| + |cutFiber S f i|` when `δ(G) ≥ 4`. -/
private lemma cutFiber_degS_add_card_ge5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {q : ℕ} (f : {v : V // v ∉ S} → Fin q)
    (hconst : ∀ u v : {v : V // v ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hmin : ∀ v : V, 4 ≤ G.degree v) (i : Fin q) {u : V} (hu : u ∈ cutFiber S f i) :
    5 ≤ ((G.neighborFinset u) ∩ S).card + (cutFiber S f i).card := by
  obtain ⟨huS, hfu⟩ := (Finset.mem_filter.mp hu).2
  have hsub : (G.neighborFinset u) \ S ⊆ (cutFiber S f i).erase u := by
    intro w hw
    have ⟨hwn, hwS⟩ := Finset.mem_sdiff.mp hw
    have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hwn
    exact Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_filter.mpr
      ⟨Finset.mem_univ w, hwS, (hconst ⟨u, huS⟩ ⟨w, hwS⟩ hadj).symm.trans hfu⟩⟩
  have hsplit := (Finset.card_inter_add_card_sdiff (G.neighborFinset u) S).symm
  rw [G.card_neighborFinset_eq_degree] at hsplit
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hu] at hle
  have hpos : 1 ≤ (cutFiber S f i).card := Finset.card_pos.mpr ⟨u, hu⟩
  have hdu := hmin u
  omega

/-- Cases `k = 2` and `k = 3` for `s = 4, n ≤ 16`: linear edge lower bound + Pigeonhole on `S`. -/
private theorem nonOneTough_s4_k23_n1516 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hmin : ∀ v : V, 4 ≤ G.degree v) (hcard : Fintype.card V ≤ 16)
    (S : Finset V) (hk : S.card = 2 ∨ S.card = 3)
    (f : {v : V // v ∉ S} → Fin (S.card + 2)) (hsurj : Function.Surjective f)
    (hconst : ∀ u v : {v : V // v ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    (8 : ℝ) ≤ Ls G := by
  have hpw : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (S.card + 2))) (fun i => cutFiber S f i) :=
    fun i _ j _ hij => cutFiber_disjoint S f hij
  have hbiUnion : Finset.univ.biUnion (fun i => cutFiber S f i) = Sᶜ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cutFiber, Finset.mem_filter, Finset.mem_compl]
    exact ⟨fun ⟨_, hv, _⟩ => hv, fun hv => ⟨f ⟨v, hv⟩, hv, rfl⟩⟩
  have hsum_edges : ∑ u ∈ Sᶜ, ((G.neighborFinset u) ∩ S).card =
      ∑ i : Fin (S.card + 2), ∑ u ∈ cutFiber S f i, ((G.neighborFinset u) ∩ S).card := by
    rw [← hbiUnion, Finset.sum_biUnion hpw]
  have hsum_card := sum_cutFiber_card_add_S S f
  have hdeg_ge : ∑ i : Fin (S.card + 2), ∑ u ∈ cutFiber S f i, ((G.neighborFinset u) ∩ S).card ≤
      ∑ v ∈ S, G.degree v := by
    rw [← hsum_edges]; exact sum_deg_ge_of_edges_from G S Sᶜ
  rcases hk with hk2 | hk3
  · have hfib : ∀ i : Fin (S.card + 2),
        15 - 3 * ((cutFiber S f i).card : ℤ) ≤
          ((∑ u ∈ cutFiber S f i, ((G.neighborFinset u) ∩ S).card : ℕ) : ℤ) := by
      intro i
      obtain ⟨u₀, hu₀⟩ := cutFiber_nonempty S f hsurj i
      have hge3 : 3 ≤ (cutFiber S f i).card := by
        have := cutFiber_card_lower G S f hconst hmin i hu₀; omega
      by_cases h5 : 5 ≤ (cutFiber S f i).card
      · have : (0 : ℤ) ≤ ((∑ u ∈ cutFiber S f i, ((G.neighborFinset u) ∩ S).card : ℕ) : ℤ) :=
          Int.natCast_nonneg _
        omega
      · have hle4 : (cutFiber S f i).card ≤ 4 := by omega
        have he : (cutFiber S f i).card * (5 - (cutFiber S f i).card) ≤
            ∑ u ∈ cutFiber S f i, ((G.neighborFinset u) ∩ S).card := by
          calc (cutFiber S f i).card * (5 - (cutFiber S f i).card)
              = ∑ _u ∈ cutFiber S f i, (5 - (cutFiber S f i).card) := by simp
            _ ≤ ∑ u ∈ cutFiber S f i, ((G.neighborFinset u) ∩ S).card :=
                Finset.sum_le_sum fun u hu => by
                  have := cutFiber_degS_add_card_ge5 G S f hconst hmin i hu; omega
        set m := (cutFiber S f i).card
        have hm : 15 - 3 * (m : ℤ) ≤ ((m * (5 - m) : ℕ) : ℤ) := by
          interval_cases m <;> decide
        have heZ : ((m * (5 - m) : ℕ) : ℤ) ≤
            ((∑ u ∈ cutFiber S f i, ((G.neighborFinset u) ∩ S).card : ℕ) : ℤ) := by exact_mod_cast he
        omega
    have htotZ : ∑ i : Fin (S.card + 2), (15 - 3 * ((cutFiber S f i).card : ℤ)) ≤
        ∑ i : Fin (S.card + 2), ((∑ u ∈ cutFiber S f i, ((G.neighborFinset u) ∩ S).card : ℕ) : ℤ) :=
      Finset.sum_le_sum fun i _ => hfib i
    have hlhs : ∑ i : Fin (S.card + 2), (15 - 3 * ((cutFiber S f i).card : ℤ)) =
        ((S.card + 2 : ℕ) : ℤ) * 15 - 3 * ((∑ i : Fin (S.card + 2), (cutFiber S f i).card : ℕ) : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]; push_cast; rfl
    have hrhs : ∑ i : Fin (S.card + 2), ((∑ u ∈ cutFiber S f i, ((G.neighborFinset u) ∩ S).card : ℕ) : ℤ) =
        ((∑ i : Fin (S.card + 2), ∑ u ∈ cutFiber S f i, ((G.neighborFinset u) ∩ S).card : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hlhs, hrhs] at htotZ
    have hgt : 7 * S.card < ∑ v ∈ S, G.degree v := by omega
    exact ls_ge_eight_of_sum_deg_gt G hG S hgt
  · have hfib : ∀ i : Fin (S.card + 2),
        10 - 2 * ((cutFiber S f i).card : ℤ) ≤
          ((∑ u ∈ cutFiber S f i, ((G.neighborFinset u) ∩ S).card : ℕ) : ℤ) := by
      intro i
      obtain ⟨u₀, hu₀⟩ := cutFiber_nonempty S f hsurj i
      have hge2 : 2 ≤ (cutFiber S f i).card := by
        have := cutFiber_card_lower G S f hconst hmin i hu₀; omega
      by_cases h5 : 5 ≤ (cutFiber S f i).card
      · have : (0 : ℤ) ≤ ((∑ u ∈ cutFiber S f i, ((G.neighborFinset u) ∩ S).card : ℕ) : ℤ) :=
          Int.natCast_nonneg _
        omega
      · have hle4 : (cutFiber S f i).card ≤ 4 := by omega
        have he : (cutFiber S f i).card * (5 - (cutFiber S f i).card) ≤
            ∑ u ∈ cutFiber S f i, ((G.neighborFinset u) ∩ S).card := by
          calc (cutFiber S f i).card * (5 - (cutFiber S f i).card)
              = ∑ _u ∈ cutFiber S f i, (5 - (cutFiber S f i).card) := by simp
            _ ≤ ∑ u ∈ cutFiber S f i, ((G.neighborFinset u) ∩ S).card :=
                Finset.sum_le_sum fun u hu => by
                  have := cutFiber_degS_add_card_ge5 G S f hconst hmin i hu; omega
        set m := (cutFiber S f i).card
        have hm : 10 - 2 * (m : ℤ) ≤ ((m * (5 - m) : ℕ) : ℤ) := by
          interval_cases m <;> decide
        have heZ : ((m * (5 - m) : ℕ) : ℤ) ≤
            ((∑ u ∈ cutFiber S f i, ((G.neighborFinset u) ∩ S).card : ℕ) : ℤ) := by exact_mod_cast he
        omega
    have htotZ : ∑ i : Fin (S.card + 2), (10 - 2 * ((cutFiber S f i).card : ℤ)) ≤
        ∑ i : Fin (S.card + 2), ((∑ u ∈ cutFiber S f i, ((G.neighborFinset u) ∩ S).card : ℕ) : ℤ) :=
      Finset.sum_le_sum fun i _ => hfib i
    have hlhs : ∑ i : Fin (S.card + 2), (10 - 2 * ((cutFiber S f i).card : ℤ)) =
        ((S.card + 2 : ℕ) : ℤ) * 10 - 2 * ((∑ i : Fin (S.card + 2), (cutFiber S f i).card : ℕ) : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]; push_cast; rfl
    have hrhs : ∑ i : Fin (S.card + 2), ((∑ u ∈ cutFiber S f i, ((G.neighborFinset u) ∩ S).card : ℕ) : ℤ) =
        ((∑ i : Fin (S.card + 2), ∑ u ∈ cutFiber S f i, ((G.neighborFinset u) ∩ S).card : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hlhs, hrhs] at htotZ
    have hgt : 7 * S.card < ∑ v ∈ S, G.degree v := by omega
    exact ls_ge_eight_of_sum_deg_gt G hG S hgt

/-- Cases `k ≥ 4` for `s = 4, n ∈ {15, 16}`: component partition + `ls_ge_external_nbrs` / Pigeonhole. -/
private theorem nonOneTough_s4_k_ge4_n1516 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hmin : ∀ v : V, 4 ≤ G.degree v)
    (hcard : Fintype.card V = 15 ∨ Fintype.card V = 16)
    (S : Finset V) (ht : 4 ≤ S.card)
    (hc : S.card + 2 ≤ Fintype.card (G.induce ((Sᶜ : Finset V) : Set V)).ConnectedComponent) :
    (8 : ℝ) ≤ Ls G := by
  let t := S.card
  let d := t - 4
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
    obtain ⟨_, hq1⟩ := (Finset.mem_filter.mp hv₁).2
    obtain ⟨_, hq2⟩ := (Finset.mem_filter.mp hv₂).2
    rw [← hq1, ← hq2]
  have hcomp_nonempty : ∀ q : CType, (compVerts q).Nonempty := fun q => by
    obtain ⟨⟨v, hv⟩, rfl⟩ := q.exists_rep
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, rfl⟩⟩
  have hcomp_biUnion : Finset.univ.biUnion compVerts = Sᶜ := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, compVerts, Finset.mem_filter]
    exact ⟨fun ⟨_, hv, _⟩ => hv, fun hv => ⟨Hsub.connectedComponentMk ⟨v, hv⟩, hv, rfl⟩⟩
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
  have hcompl : t + (Sᶜ : Finset V).card = Fintype.card V := by
    dsimp [t]; rw [Finset.card_compl]; have := Finset.card_le_univ S; omega
  have hsum_split : ∑ q : CType, (compVerts q).card =
      Q1.card + 2 * Q2.card + ∑ q ∈ Q3, (compVerts q).card := by
    have hd1 : Disjoint (Q1 ∪ Q2) Q3 := Finset.disjoint_union_left.mpr ⟨hQ_disj13, hQ_disj23⟩
    have h1 : ∑ q ∈ Q1, (compVerts q).card = Q1.card := by
      calc ∑ q ∈ Q1, (compVerts q).card = ∑ _q ∈ Q1, 1 := Finset.sum_congr rfl fun q hq => (Finset.mem_filter.mp hq).2
        _ = Q1.card := by simp
    have h2 : ∑ q ∈ Q2, (compVerts q).card = 2 * Q2.card := by
      calc ∑ q ∈ Q2, (compVerts q).card = ∑ _q ∈ Q2, 2 := Finset.sum_congr rfl fun q hq => (Finset.mem_filter.mp hq).2
        _ = 2 * Q2.card := by simp [mul_comm]
    calc ∑ q : CType, (compVerts q).card
        = ∑ q ∈ Q1 ∪ Q2 ∪ Q3, (compVerts q).card := by rw [hQ_union]
      _ = (∑ q ∈ Q1 ∪ Q2, (compVerts q).card) + ∑ q ∈ Q3, (compVerts q).card := Finset.sum_union hd1
      _ = (∑ q ∈ Q1, (compVerts q).card) + (∑ q ∈ Q2, (compVerts q).card) + ∑ q ∈ Q3, (compVerts q).card := by
        rw [Finset.sum_union hQ_disj12]
      _ = Q1.card + 2 * Q2.card + ∑ q ∈ Q3, (compVerts q).card := by rw [h1, h2]
  have hQ3_sum_ge : 3 * Q3.card ≤ ∑ q ∈ Q3, (compVerts q).card := by
    calc 3 * Q3.card = ∑ _q ∈ Q3, 3 := by simp [mul_comm]
      _ ≤ ∑ q ∈ Q3, (compVerts q).card := Finset.sum_le_sum fun q hq => (Finset.mem_filter.mp hq).2
  have hn_ge_sum : t + Q1.card + 2 * Q2.card + 3 * Q3.card ≤ Fintype.card V := by omega
  have hc_ge : t + 2 ≤ Q1.card + Q2.card + Q3.card := by omega
  have hd_le3 : d ≤ 3 := by omega
  have hQ1_ge : 3 * d + Q3.card ≤ Q1.card := by omega
  -- Subcase Q1 = ∅: forced to t = 4, Q3 = ∅, Q2 = 6, n = 16 -> 36 edges into S -> deg ≥ 9 ≥ 8
  by_cases hQ1_empty : Q1.card = 0
  · have hd0 : d = 0 := by omega
    have hQ30 : Q3.card = 0 := by omega
    have ht4 : S.card = 4 := by omega
    have hSc12 : (Sᶜ : Finset V).card = 12 := by omega
    have hdegS : ∀ u ∈ (Sᶜ : Finset V), 3 ≤ ((G.neighborFinset u) ∩ S).card := by
      intro u huSc
      let q := Hsub.connectedComponentMk ⟨u, huSc⟩
      have huq : u ∈ compVerts q := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huSc, rfl⟩
      have hq2 : (compVerts q).card = 2 := by
        have hqmem : q ∈ Q1 ∪ Q2 ∪ Q3 := hQ_union.symm ▸ Finset.mem_univ q
        rcases Finset.mem_union.mp hqmem with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact absurd (Finset.card_pos.mpr ⟨q, h1⟩) (by omega)
          · exact (Finset.mem_filter.mp h2).2
        · exact absurd (Finset.card_pos.mpr ⟨q, h3⟩) (by omega)
      have hsub : (G.neighborFinset u) \ S ⊆ (compVerts q).erase u := by
        intro w hw
        have ⟨hwn, hwS⟩ := Finset.mem_sdiff.mp hw
        have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hwn
        exact Finset.mem_erase.mpr ⟨hadj.ne.symm, hcomp_no_cross q u huq w hadj hwS⟩
      have hsplit := (Finset.card_inter_add_card_sdiff (G.neighborFinset u) S).symm
      rw [G.card_neighborFinset_eq_degree] at hsplit
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem huq, hq2] at hle
      have := hmin u; omega
    have htot : 36 ≤ ∑ u ∈ (Sᶜ : Finset V), ((G.neighborFinset u) ∩ S).card := by
      calc 36 = ∑ _u ∈ (Sᶜ : Finset V), 3 := by simp [hSc12]
        _ ≤ ∑ u ∈ (Sᶜ : Finset V), ((G.neighborFinset u) ∩ S).card := Finset.sum_le_sum hdegS
    have hge := sum_deg_ge_of_edges_from G S Sᶜ
    exact ls_ge_eight_of_sum_deg_gt G hConn S (by omega)
  -- Now Q1.Nonempty!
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
  have hA_ge4 : 4 ≤ A.card := by
    change 4 ≤ (G.neighborFinset p₀).card
    rw [G.card_neighborFinset_eq_degree]; exact hmin p₀
  have hA_le_t : A.card ≤ t := Finset.card_le_card hA_sub_S
  have hp₀_not_A : p₀ ∉ A := fun h => hp₀_not_S (hA_sub_S h)
  have hmiss_of_int : ∀ q : CType, ∀ w ∈ compVerts q, ∀ b : ℕ,
      ((G.neighborFinset w) ∩ compVerts q).card ≤ b →
      (A.filter (fun x => ¬ G.Adj w x)).card ≤ d + b := by
    intro q w hw b hb
    have hdeg : 4 ≤ (G.neighborFinset w).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hmin w
    have hsub_ext : (G.neighborFinset w) \ S ⊆ (G.neighborFinset w) ∩ compVerts q := by
      intro v hv
      have ⟨hvw, hvS⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_inter.mpr ⟨hvw, hcomp_no_cross q w hw v ((G.mem_neighborFinset w v).mp hvw) hvS⟩
    have hsplit : (G.neighborFinset w).card =
        ((G.neighborFinset w) ∩ S).card + ((G.neighborFinset w) \ S).card :=
      (Finset.card_inter_add_card_sdiff (G.neighborFinset w) S).symm
    have hext_le : ((G.neighborFinset w) \ S).card ≤ b := le_trans (Finset.card_le_card hsub_ext) hb
    have hdegS : 4 - b ≤ ((G.neighborFinset w) ∩ S).card := by omega
    have hmiss_eq : A.filter (fun x => ¬ G.Adj w x) = A \ ((G.neighborFinset w) ∩ S) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter, G.mem_neighborFinset]
      exact ⟨fun ⟨hxA, hna⟩ => ⟨hxA, fun ⟨ha, _⟩ => hna ha⟩,
             fun ⟨hxA, hna⟩ => ⟨hxA, fun ha => hna ⟨ha, hA_sub_S hxA⟩⟩⟩
    rw [hmiss_eq]
    have hle1 := Finset.card_le_card (Finset.sdiff_subset_sdiff hA_sub_S Subset.rfl :
      A \ ((G.neighborFinset w) ∩ S) ⊆ S \ ((G.neighborFinset w) ∩ S))
    have hle2 : (S \ ((G.neighborFinset w) ∩ S)).card = S.card - ((G.neighborFinset w) ∩ S).card :=
      Finset.card_sdiff_of_subset Finset.inter_subset_right
    omega
  -- Walk exit helper for any component q
  have hwalk_exit_comp : ∀ q : CType, q ≠ q₀ → ∃ u ∈ compVerts q, ∃ y ∈ S, G.Adj y u := by
    intro q hqne
    obtain ⟨u₀, hu₀⟩ := hcomp_nonempty q
    obtain ⟨p⟩ := hConn u₀ p₀
    have hp₀_not_q : p₀ ∉ compVerts q := fun hm =>
      Finset.disjoint_left.mp (hcomp_pairwise (Finset.mem_univ q) (Finset.mem_univ q₀) hqne) hm hp₀_mem
    have hstep : ∀ {a c : V}, G.Walk a c → a ∈ compVerts q → c ∉ compVerts q →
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
    exact hstep p hu₀ hp₀_not_q
  -- If A = S, then every q ∈ Q3B attaches to A
  have hattach_of_A_eq_S : A = S →
      ∀ q ∈ Q3B, ∃ u ∈ compVerts q, ∃ y ∈ A, G.Adj y u ∧ 2 ≤ ((G.neighborFinset u) ∩ compVerts q).card := by
    intro hAS q hq
    have hq3 : q ∈ Q3 := (Finset.mem_filter.mp hq).1
    have hqne : q ≠ q₀ := fun h => Finset.disjoint_left.mp hQ_disj13 hq₀Q1 (h ▸ hq3)
    obtain ⟨u, hu, y, hyS, hyu⟩ := hwalk_exit_comp q hqne
    have hqdeg : 2 ≤ ((G.neighborFinset u) ∩ compVerts q).card := by
      have hno : ¬ P_3A q := (Finset.mem_filter.mp hq).2
      dsimp only [P_3A] at hno; push Not at hno
      exact Nat.succ_le_of_lt (hno u hu)
    exact ⟨u, hu, y, hAS ▸ hyS, hyu, hqdeg⟩
  -- Build I', P₂, WA, W₁
  let Q1' : Finset CType := Q1.erase q₀
  let I' : Finset V := Q1'.biUnion compVerts
  let P₂ : Finset V := Q2.biUnion compVerts
  let rep3A (q : CType) : V := if h : P_3A q then Classical.choose h else p₀
  have hrep3A_mem : ∀ q ∈ Q3A, rep3A q ∈ compVerts q ∧
      ((G.neighborFinset (rep3A q)) ∩ compVerts q).card ≤ 1 := by
    intro q hq
    have hex : P_3A q := (Finset.mem_filter.mp hq).2
    have hrep_eq : rep3A q = Classical.choose hex := dif_pos hex
    rw [hrep_eq]; exact Classical.choose_spec hex
  have hrep3A_inj : Set.InjOn rep3A (Q3A : Set CType) := by
    intro q₁ hq₁ q₂ hq₂ heq
    by_contra hne
    have hm1 := (hrep3A_mem q₁ hq₁).1; rw [heq] at hm1
    exact Finset.disjoint_left.mp (hcomp_pairwise (Finset.mem_univ q₁) (Finset.mem_univ q₂) hne)
      hm1 (hrep3A_mem q₂ hq₂).1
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
  -- Simple star bound: D₀ = insert p₀ X gives |L₀| ≥ (|A| - |X|) + |U| for any U disjoint from insert p₀ A covered by X
  have hstar_bound : ∀ (X U : Finset V), X ⊆ A → Disjoint U (insert p₀ A) →
      (∀ w ∈ U, ∃ x ∈ X, G.Adj w x) →
      ((A.card - X.card + U.card : ℕ) : ℝ) ≤ Ls G := by
    intro X U hXA hUdisj hUcov
    let D₀ : Finset V := insert p₀ X
    have hD₀_ne : D₀.Nonempty := ⟨p₀, Finset.mem_insert_self p₀ X⟩
    have hD₀_conn : (G.induce (D₀ : Set V)).Connected := by
      have hEq : (D₀ : Finset V) = insert p₀ X ∪ ∅ := by simp [D₀]
      rw [hEq]
      exact connected_star_plus_branches G p₀ X ∅
        (fun x hx => (G.mem_neighborFinset p₀ x).mp (hXA hx)) (fun _ h => False.elim (Finset.notMem_empty _ h))
    have hL := ls_ge_external_nbrs G hConn D₀ hD₀_ne hD₀_conn
    let L₀ := Finset.univ.filter (fun v : V => v ∉ D₀ ∧ ∃ u ∈ D₀, G.Adj u v)
    have hsub1 : A \ X ⊆ L₀ := fun v hv => by
      have ⟨hvA, hvX⟩ := Finset.mem_sdiff.mp hv
      have hne : v ≠ p₀ := fun h => hp₀_not_A (h ▸ hvA)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp [D₀, hne, hvX],
        p₀, Finset.mem_insert_self p₀ X, (G.mem_neighborFinset p₀ v).mp hvA⟩
    have hsub2 : U ⊆ L₀ := fun w hw => by
      obtain ⟨x, hxX, hwx⟩ := hUcov w hw
      have hw_not : w ∉ D₀ := fun h =>
        Finset.disjoint_left.mp hUdisj hw (Finset.insert_subset_insert p₀ hXA h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_not, x, Finset.mem_insert_of_mem hxX, hwx.symm⟩
    have hdisj : Disjoint (A \ X) U := Finset.disjoint_left.mpr fun v hv1 hv2 =>
      Finset.disjoint_left.mp hUdisj hv2 (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hv1).1)
    have hcard_le : (A \ X).card + U.card ≤ L₀.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset hsub1 hsub2)
    rw [Finset.card_sdiff_of_subset hXA] at hcard_le
    exact le_trans (by exact_mod_cast hcard_le) hL
  -- Master bound parameterized by hQ3B_attach
  have hmaster_bound :
      (∀ q ∈ Q3B, ∃ u ∈ compVerts q, ∃ y ∈ A, G.Adj y u ∧ 2 ≤ ((G.neighborFinset u) ∩ compVerts q).card) →
      ∀ X : Finset V, X ⊆ A →
      ((A.card - X.card + (W₁.filter (fun w => ∃ x ∈ X, G.Adj w x)).card + Q3B.card : ℕ) : ℝ) ≤ Ls G := by
    intro hQ3B_attach X hXA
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
      intro u hu; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
      exact ⟨q, hq, rfl, (hB_spec q (Finset.mem_filter.mp hq).1).1⟩
    have hW₁_in_other : ∀ w ∈ W₁, ∃ q : CType, q ∉ Q3B ∧ q ≠ q₀ ∧ w ∈ compVerts q := by
      intro w hw
      rcases Finset.mem_union.mp hw with h1 | h23
      · obtain ⟨q, hq, hwq⟩ := Finset.mem_biUnion.mp h1
        exact ⟨q, fun h => Finset.disjoint_left.mp hQ_disj13 (Finset.mem_of_mem_erase hq) (Finset.mem_filter.mp h).1,
          (Finset.mem_erase.mp hq).1, hwq⟩
      · rcases Finset.mem_union.mp h23 with h2 | h3
        · obtain ⟨q, hq, hwq⟩ := Finset.mem_biUnion.mp h2
          exact ⟨q, fun h => Finset.disjoint_left.mp hQ_disj23 hq (Finset.mem_filter.mp h).1,
            fun h => Finset.disjoint_left.mp hQ_disj12 hq₀Q1 (h ▸ hq), hwq⟩
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h3
          exact ⟨q, fun h => (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp hq).2,
            fun h => Finset.disjoint_left.mp hQ_disj13 hq₀Q1 (h ▸ (Finset.mem_filter.mp hq).1),
            (hrep3A_mem q hq).1⟩
    have hsub_LA : L_A ⊆ L₀ := fun v hv => by
      have ⟨hvA, hvA'⟩ := Finset.mem_sdiff.mp hv
      have hv_not_U : v ∉ U_add := fun hvU => by
        obtain ⟨q, _, _, hvq⟩ := hU_in_Q3B v hvU
        exact Finset.disjoint_left.mp (hcomp_disj_S q) hvq (hA_sub_S hvA)
      have hv_ne_p₀ : v ≠ p₀ := fun h => hp₀_not_A (h ▸ hvA)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_, p₀,
        Finset.mem_union_left _ (Finset.mem_insert_self p₀ A'), (G.mem_neighborFinset p₀ v).mp hvA⟩
      simp [D₀, hv_ne_p₀, hvA', hv_not_U]
    have hsub_LW : L_W ⊆ L₀ := fun w hw => by
      have ⟨hwW₁, x, hxX, hadj⟩ := Finset.mem_filter.mp hw
      obtain ⟨q, hq_not_3B, hq_ne_q₀, hwq⟩ := hW₁_in_other w hwW₁
      have hw_not_S : w ∉ S := Finset.disjoint_left.mp (hcomp_disj_S q) hwq
      have hw_ne_p₀ : w ≠ p₀ := fun h =>
        Finset.disjoint_left.mp (hcomp_pairwise (Finset.mem_univ q) (Finset.mem_univ q₀) hq_ne_q₀) hwq (h ▸ hp₀_mem)
      have hw_not_U : w ∉ U_add := fun hwU => by
        obtain ⟨q', hq', _, hwq'⟩ := hU_in_Q3B w hwU
        have hne : q ≠ q' := fun h => hq_not_3B (h ▸ (Finset.mem_filter.mp hq').1)
        exact Finset.disjoint_left.mp (hcomp_pairwise (Finset.mem_univ q) (Finset.mem_univ q') hne) hwq hwq'
      have hw_not_D₀ : w ∉ D₀ := by
        simp only [D₀, Finset.mem_union, Finset.mem_insert, not_or]
        exact ⟨⟨hw_ne_p₀, fun hwA' => hw_not_S (hA_sub_S (hA'_sub_A hwA'))⟩, hw_not_U⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_not_D₀, x,
        Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_union_left Y_add hxX)), hadj.symm⟩
    have hsub_Lhit : L_hit ⊆ L₀ := fun v hv => by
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
    have hsub_Lmiss : L_miss ⊆ L₀ := fun v hv => by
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
      have h1 := (hB_spec q₁ (Finset.mem_filter.mp hq₁).1).1; rw [heq] at h1
      exact Finset.disjoint_left.mp (hcomp_pairwise (Finset.mem_univ q₁) (Finset.mem_univ q₂) hne)
        h1 (hB_spec q₂ (Finset.mem_filter.mp hq₂).1).1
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
    have hcard_comb : L_A.card + L_W.card + L_hit.card + L_miss.card ≤ L₀.card := by
      have h1 := Finset.card_le_card (Finset.union_subset (Finset.union_subset (Finset.union_subset
        hsub_LA hsub_LW) hsub_Lhit) hsub_Lmiss)
      have hd12 : Disjoint (L_A ∪ L_W) L_hit := Finset.disjoint_union_left.mpr ⟨hd_Ahit, hd_Whit⟩
      have hd123 : Disjoint ((L_A ∪ L_W) ∪ L_hit) L_miss :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd_Amiss, hd_Wmiss⟩, hd_hitmiss⟩
      rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
          Finset.card_union_of_disjoint hd_AW] at h1
      exact h1
    have hnat : A.card - X.card + L_W.card + Q3B.card ≤ L₀.card := by omega
    exact le_trans (by exact_mod_cast hnat) hL
  -- Miss-count bounds for I', P₂, WA
  have hmiss_I' : ∀ w ∈ I', (A.filter (fun x => ¬ G.Adj w x)).card ≤ d := by
    intro w hw
    obtain ⟨q, hq, hwq⟩ := Finset.mem_biUnion.mp hw
    have hq1 : (compVerts q).card = 1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2
    have hint0 : ((G.neighborFinset w) ∩ compVerts q).card ≤ 0 := by
      have hsub : (G.neighborFinset w) ∩ compVerts q ⊆ (compVerts q).erase w := fun v hv =>
        Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl w (h ▸ (G.mem_neighborFinset w v).mp (Finset.mem_inter.mp hv).1),
          (Finset.mem_inter.mp hv).2⟩
      have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hwq, hq1] at this; exact this
    have := hmiss_of_int q w hwq 0 hint0; omega
  have hmiss_P₂ : ∀ w ∈ P₂, (A.filter (fun x => ¬ G.Adj w x)).card ≤ d + 1 := by
    intro w hw
    obtain ⟨q, hq, hwq⟩ := Finset.mem_biUnion.mp hw
    have hq2 : (compVerts q).card = 2 := (Finset.mem_filter.mp hq).2
    have hint1 : ((G.neighborFinset w) ∩ compVerts q).card ≤ 1 := by
      have hsub : (G.neighborFinset w) ∩ compVerts q ⊆ (compVerts q).erase w := fun v hv =>
        Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl w (h ▸ (G.mem_neighborFinset w v).mp (Finset.mem_inter.mp hv).1),
          (Finset.mem_inter.mp hv).2⟩
      have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hwq, hq2] at this; exact this
    exact hmiss_of_int q w hwq 1 hint1
  have hmiss_WA : ∀ w ∈ WA, (A.filter (fun x => ¬ G.Adj w x)).card ≤ d + 1 := by
    intro w hw
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hw
    exact hmiss_of_int q (rep3A q) (hrep3A_mem q hq).1 1 (hrep3A_mem q hq).2
  have hdisj_I'_base : Disjoint I' (insert p₀ A) := Finset.disjoint_left.mpr fun w hw h2 => by
    obtain ⟨q, hq, hwq⟩ := Finset.mem_biUnion.mp hw
    rcases Finset.mem_insert.mp h2 with rfl | hwA
    · exact Finset.disjoint_left.mp (hcomp_pairwise (Finset.mem_univ q) (Finset.mem_univ q₀)
        (Finset.mem_erase.mp hq).1) hwq hp₀_mem
    · exact Finset.disjoint_left.mp (hcomp_disj_S q) hwq (hA_sub_S hwA)
  have hdisj_P₂_base : Disjoint P₂ (insert p₀ A) := Finset.disjoint_left.mpr fun w hw h2 => by
    obtain ⟨q, hq, hwq⟩ := Finset.mem_biUnion.mp hw
    rcases Finset.mem_insert.mp h2 with rfl | hwA
    · exact Finset.disjoint_left.mp (hcomp_pairwise (Finset.mem_univ q) (Finset.mem_univ q₀)
        (fun h => Finset.disjoint_left.mp hQ_disj12 hq₀Q1 (h ▸ hq))) hwq hp₀_mem
    · exact Finset.disjoint_left.mp (hcomp_disj_S q) hwq (hA_sub_S hwA)
  -- Case split on d ∈ {0, 1, 2, 3}
  by_cases hd0 : d = 0
  · -- d = 0 (t = 4): A = S, hQ3B_attach holds
    have hAS : A = S := Finset.eq_of_subset_of_card_le hA_sub_S (by omega)
    have hA4 : A.card = 4 := by omega
    have hatt := hattach_of_A_eq_S hAS
    by_cases hQ20 : Q2.card = 0
    · have hQ3A_le3 : Q3A.card ≤ 3 := by omega
      have hsum1 : ∑ X ∈ A.powersetCard 1, (W₁.filter (fun w => ∀ x ∈ X, ¬ G.Adj w x)).card <
          1 * A.card.choose 1 := by
        rw [sum_uncovered_powersetCard G A W₁ 1, Finset.sum_union hdisj_W₁_inner, Finset.sum_union hdisj_P₂WA]
        have h1 : ∑ w ∈ I', (A.filter (fun x => ¬ G.Adj w x)).card.choose 1 = 0 :=
          Finset.sum_eq_zero fun w hw => by rw [Nat.choose_one_right]; have := hmiss_I' w hw; omega
        have h2 : ∑ w ∈ P₂, (A.filter (fun x => ¬ G.Adj w x)).card.choose 1 = 0 := by
          have : P₂ = ∅ := Finset.card_eq_zero.mp (by omega); rw [this, Finset.sum_empty]
        have h3 : ∑ w ∈ WA, (A.filter (fun x => ¬ G.Adj w x)).card.choose 1 ≤ WA.card := by
          calc ∑ w ∈ WA, (A.filter (fun x => ¬ G.Adj w x)).card.choose 1
              ≤ ∑ _w ∈ WA, 1 := Finset.sum_le_sum fun w hw => by
                  rw [Nat.choose_one_right]; have := hmiss_WA w hw; omega
            _ = WA.card := by simp
        have hc4 : (4 : ℕ).choose 1 = 4 := by decide
        rw [hA4, hc4]; omega
      obtain ⟨X, hXmem, hXlt⟩ := exists_powersetCard_lt_of_sum_lt _ hsum1
      have ⟨hXA, hXcard⟩ := Finset.mem_powersetCard.mp hXmem
      have hcov_split : (W₁.filter (fun w => ∃ x ∈ X, G.Adj w x)).card +
          (W₁.filter (fun w => ∀ x ∈ X, ¬ G.Adj w x)).card = W₁.card := by
        have hEq : W₁.filter (fun w => ∀ x ∈ X, ¬ G.Adj w x) = W₁.filter (fun w => ¬ ∃ x ∈ X, G.Adj w x) := by
          ext w; simp only [Finset.mem_filter, not_exists, not_and]
        rw [hEq, Finset.card_filter_add_card_filter_not]
      have h8 : 8 ≤ A.card - X.card + (W₁.filter (fun w => ∃ x ∈ X, G.Adj w x)).card + Q3B.card := by omega
      exact (show (8 : ℝ) ≤ _ by exact_mod_cast h8).trans (hmaster_bound hatt X hXA)
    · -- d = 0, Q2.card ≥ 1: any X ⊆ A of size 2 covers all of W₁!
      have hexX : (A.powersetCard 2).Nonempty := Finset.card_pos.mp (by rw [Finset.card_powersetCard, hA4]; decide)
      obtain ⟨X, hXmem⟩ := hexX
      have ⟨hXA, hXcard⟩ := Finset.mem_powersetCard.mp hXmem
      have hcov : W₁.filter (fun w => ∃ x ∈ X, G.Adj w x) = W₁ := by
        refine Finset.filter_true_of_mem fun w hw => ?_
        have hmiss1 : (A.filter (fun x => ¬ G.Adj w x)).card ≤ 1 := by
          rcases Finset.mem_union.mp hw with h1 | h23
          · have := hmiss_I' w h1; omega
          · rcases Finset.mem_union.mp h23 with h2 | h3
            · have := hmiss_P₂ w h2; omega
            · have := hmiss_WA w h3; omega
        by_contra hno; push Not at hno
        have hsub : X ⊆ A.filter (fun x => ¬ G.Adj w x) := fun x hx =>
          Finset.mem_filter.mpr ⟨hXA hx, hno x hx⟩
        have := Finset.card_le_card hsub; omega
      have h8 : 8 ≤ A.card - X.card + (W₁.filter (fun w => ∃ x ∈ X, G.Adj w x)).card + Q3B.card := by
        rw [hcov]; omega
      exact (show (8 : ℝ) ≤ _ by exact_mod_cast h8).trans (hmaster_bound hatt X hXA)
  · by_cases hd1 : d = 1
    · -- d = 1 (t = 5)
      by_cases hA5 : A.card = 5
      · -- A = S, r = 2 gives uncovered = 0
        have hAS : A = S := Finset.eq_of_subset_of_card_le hA_sub_S (by omega)
        have hatt := hattach_of_A_eq_S hAS
        have hsum2 : ∑ X ∈ A.powersetCard 2, (W₁.filter (fun w => ∀ x ∈ X, ¬ G.Adj w x)).card <
            1 * A.card.choose 2 := by
          rw [sum_uncovered_powersetCard G A W₁ 2, Finset.sum_union hdisj_W₁_inner, Finset.sum_union hdisj_P₂WA]
          have h1 : ∑ w ∈ I', (A.filter (fun x => ¬ G.Adj w x)).card.choose 2 = 0 :=
            Finset.sum_eq_zero fun w hw => by
              have := hmiss_I' w hw; exact Nat.choose_eq_zero_of_lt (by omega)
          have h2 : ∑ w ∈ P₂, (A.filter (fun x => ¬ G.Adj w x)).card.choose 2 ≤ P₂.card := by
            calc ∑ w ∈ P₂, (A.filter (fun x => ¬ G.Adj w x)).card.choose 2
                ≤ ∑ _w ∈ P₂, 1 := Finset.sum_le_sum fun w hw => by
                    have h := Nat.choose_le_choose 2 (show (A.filter (fun x => ¬ G.Adj w x)).card ≤ 2 by
                      have := hmiss_P₂ w hw; omega)
                    simpa using h
              _ = P₂.card := by simp
          have h3 : ∑ w ∈ WA, (A.filter (fun x => ¬ G.Adj w x)).card.choose 2 ≤ WA.card := by
            calc ∑ w ∈ WA, (A.filter (fun x => ¬ G.Adj w x)).card.choose 2
                ≤ ∑ _w ∈ WA, 1 := Finset.sum_le_sum fun w hw => by
                    have h := Nat.choose_le_choose 2 (show (A.filter (fun x => ¬ G.Adj w x)).card ≤ 2 by
                      have := hmiss_WA w hw; omega)
                    simpa using h
              _ = WA.card := by simp
          have hc5 : (5 : ℕ).choose 2 = 10 := by decide
          rw [hA5, hc5]; omega
        obtain ⟨X, hXmem, hXlt⟩ := exists_powersetCard_lt_of_sum_lt _ hsum2
        have ⟨hXA, hXcard⟩ := Finset.mem_powersetCard.mp hXmem
        have hcov_split : (W₁.filter (fun w => ∃ x ∈ X, G.Adj w x)).card +
            (W₁.filter (fun w => ∀ x ∈ X, ¬ G.Adj w x)).card = W₁.card := by
          have hEq : W₁.filter (fun w => ∀ x ∈ X, ¬ G.Adj w x) = W₁.filter (fun w => ¬ ∃ x ∈ X, G.Adj w x) := by
            ext w; simp only [Finset.mem_filter, not_exists, not_and]
          rw [hEq, Finset.card_filter_add_card_filter_not]
        have h8 : 8 ≤ A.card - X.card + (W₁.filter (fun w => ∃ x ∈ X, G.Adj w x)).card + Q3B.card := by omega
        exact (show (8 : ℝ) ≤ _ by exact_mod_cast h8).trans (hmaster_bound hatt X hXA)
      · -- d = 1, A.card = 4, S \ A = {s₁}
        have hA4 : A.card = 4 := by omega
        by_cases hatt : ∀ q ∈ Q3B, ∃ u ∈ compVerts q, ∃ y ∈ A, G.Adj y u ∧
            2 ≤ ((G.neighborFinset u) ∩ compVerts q).card
        · -- Case 1a: all Q3B attach to A -> r = 2 averaging
          have hsum2 : ∑ X ∈ A.powersetCard 2, (W₁.filter (fun w => ∀ x ∈ X, ¬ G.Adj w x)).card <
              (Q2.card + 1) * A.card.choose 2 := by
            rw [sum_uncovered_powersetCard G A W₁ 2, Finset.sum_union hdisj_W₁_inner, Finset.sum_union hdisj_P₂WA]
            have h1 : ∑ w ∈ I', (A.filter (fun x => ¬ G.Adj w x)).card.choose 2 = 0 :=
              Finset.sum_eq_zero fun w hw => Nat.choose_eq_zero_of_lt (by have := hmiss_I' w hw; omega)
            have h2 : ∑ w ∈ P₂, (A.filter (fun x => ¬ G.Adj w x)).card.choose 2 ≤ P₂.card := by
              calc ∑ w ∈ P₂, (A.filter (fun x => ¬ G.Adj w x)).card.choose 2
                  ≤ ∑ _w ∈ P₂, 1 := Finset.sum_le_sum fun w hw => by
                      have h := Nat.choose_le_choose 2 (show (A.filter (fun x => ¬ G.Adj w x)).card ≤ 2 by
                        have := hmiss_P₂ w hw; omega)
                      simpa using h
                _ = P₂.card := by simp
            have h3 : ∑ w ∈ WA, (A.filter (fun x => ¬ G.Adj w x)).card.choose 2 ≤ WA.card := by
              calc ∑ w ∈ WA, (A.filter (fun x => ¬ G.Adj w x)).card.choose 2
                  ≤ ∑ _w ∈ WA, 1 := Finset.sum_le_sum fun w hw => by
                      have h := Nat.choose_le_choose 2 (show (A.filter (fun x => ¬ G.Adj w x)).card ≤ 2 by
                        have := hmiss_WA w hw; omega)
                      simpa using h
                _ = WA.card := by simp
            have hc4 : (4 : ℕ).choose 2 = 6 := by decide
            rw [hA4, hc4]; omega
          obtain ⟨X, hXmem, hXlt⟩ := exists_powersetCard_lt_of_sum_lt _ hsum2
          have ⟨hXA, hXcard⟩ := Finset.mem_powersetCard.mp hXmem
          have hcov_split : (W₁.filter (fun w => ∃ x ∈ X, G.Adj w x)).card +
              (W₁.filter (fun w => ∀ x ∈ X, ¬ G.Adj w x)).card = W₁.card := by
            have hEq : W₁.filter (fun w => ∀ x ∈ X, ¬ G.Adj w x) = W₁.filter (fun w => ¬ ∃ x ∈ X, G.Adj w x) := by
              ext w; simp only [Finset.mem_filter, not_exists, not_and]
            rw [hEq, Finset.card_filter_add_card_filter_not]
          have h8 : 8 ≤ A.card - X.card + (W₁.filter (fun w => ∃ x ∈ X, G.Adj w x)).card + Q3B.card := by omega
          exact (show (8 : ℝ) ≤ _ by exact_mod_cast h8).trans (hmaster_bound hatt X hXA)
        · -- Case 1b: some q* ∈ Q3B has NO edge to A
          push Not at hatt
          obtain ⟨qstar, hqstar_3B, hqstar_no⟩ := hatt
          have hqstar_3 : qstar ∈ Q3 := (Finset.mem_filter.mp hqstar_3B).1
          have hqstar_noA : ∀ u ∈ compVerts qstar, ∀ y ∈ A, ¬ G.Adj y u := by
            intro u hu y hy hadj
            have hnoP : ¬ P_3A qstar := (Finset.mem_filter.mp hqstar_3B).2
            dsimp only [P_3A] at hnoP; push Not at hnoP
            exact (hqstar_no u hu y hy hadj).not_ge (Nat.succ_le_of_lt (hnoP u hu))
          have hSA_card : (S \ A).card = 1 := by rw [Finset.card_sdiff_of_subset hA_sub_S]; omega
          obtain ⟨s₁, hs₁_eq⟩ := Finset.card_eq_one.mp hSA_card
          have hs₁S : s₁ ∈ S := (Finset.mem_sdiff.mp (hs₁_eq ▸ Finset.mem_singleton_self s₁)).1
          have hs₁_notA : s₁ ∉ A := (Finset.mem_sdiff.mp (hs₁_eq ▸ Finset.mem_singleton_self s₁)).2
          have hqstar_ge4 : 4 ≤ (compVerts qstar).card := by
            obtain ⟨u, hu⟩ := hcomp_nonempty qstar
            have hsub : G.neighborFinset u ⊆ (compVerts qstar).erase u ∪ (S \ A) := by
              intro w hw
              have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
              by_cases hwS : w ∈ S
              · by_cases hwA : w ∈ A
                · exact absurd hadj.symm (hqstar_noA u hu w hwA)
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwS, hwA⟩)
              · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hadj.ne.symm, hcomp_no_cross qstar u hu w hadj hwS⟩)
            have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hu, hSA_card] at hle
            have := hmin u; omega
          have hq3pos : 1 ≤ Q3.card := Finset.card_pos.mpr ⟨qstar, hqstar_3⟩
          have hQ3_sum_ge4 : 3 * Q3.card + 1 ≤ ∑ q ∈ Q3, (compVerts q).card := by
            rw [← Finset.add_sum_erase _ _ hqstar_3]
            have hrest : 3 * (Q3.erase qstar).card ≤ ∑ q ∈ Q3.erase qstar, (compVerts q).card :=
              (by simp [mul_comm] : 3 * (Q3.erase qstar).card = ∑ _q ∈ Q3.erase qstar, 3).trans_le
                (Finset.sum_le_sum fun q hq => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2)
            rw [Finset.card_erase_of_mem hqstar_3] at hrest
            omega
          have hQ3_eq1 : Q3.card = 1 := by omega
          have hQ2_le1 : Q2.card ≤ 1 := by omega
          by_cases hQ21 : Q2.card = 1
          · -- Q2.card = 1: |I' ∪ P₂| = 6, r = 2 covers all of I' ∪ P₂
            let U := I' ∪ P₂
            have hU_card : 6 ≤ U.card := by
              rw [Finset.card_union_of_disjoint hdisj_I'P₂, hI'_card, hP₂_card]; omega
            have hsum2 : ∑ X ∈ A.powersetCard 2, (U.filter (fun w => ∀ x ∈ X, ¬ G.Adj w x)).card <
                1 * A.card.choose 2 := by
              rw [sum_uncovered_powersetCard G A U 2, Finset.sum_union hdisj_I'P₂]
              have h1 : ∑ w ∈ I', (A.filter (fun x => ¬ G.Adj w x)).card.choose 2 = 0 :=
                Finset.sum_eq_zero fun w hw => Nat.choose_eq_zero_of_lt (by have := hmiss_I' w hw; omega)
              have h2 : ∑ w ∈ P₂, (A.filter (fun x => ¬ G.Adj w x)).card.choose 2 ≤ P₂.card := by
                calc ∑ w ∈ P₂, (A.filter (fun x => ¬ G.Adj w x)).card.choose 2
                    ≤ ∑ _w ∈ P₂, 1 := Finset.sum_le_sum fun w hw => by
                        have h := Nat.choose_le_choose 2 (show (A.filter (fun x => ¬ G.Adj w x)).card ≤ 2 by
                          have := hmiss_P₂ w hw; omega)
                        simpa using h
                  _ = P₂.card := by simp
              have hc4 : (4 : ℕ).choose 2 = 6 := by decide
              rw [hA4, hc4]; omega
            obtain ⟨X, hXmem, hXlt⟩ := exists_powersetCard_lt_of_sum_lt _ hsum2
            have ⟨hXA, hXcard⟩ := Finset.mem_powersetCard.mp hXmem
            have hUcov : ∀ w ∈ U, ∃ x ∈ X, G.Adj w x := by
              intro w hw
              by_contra hno; push Not at hno
              have hpos : 0 < (U.filter (fun w => ∀ x ∈ X, ¬ G.Adj w x)).card :=
                Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hno⟩⟩
              omega
            have h8 : 8 ≤ A.card - X.card + U.card := by omega
            exact (show (8 : ℝ) ≤ _ by exact_mod_cast h8).trans
              (hstar_bound X U hXA (Finset.disjoint_union_left.mpr ⟨hdisj_I'_base, hdisj_P₂_base⟩) hUcov)
          · -- Q2.card = 0, Q3 = {qstar}, Q1.card ≥ 6 (|I'| ≥ 5)
            have hQ20 : Q2.card = 0 := by omega
            have hI'_ge5 : 5 ≤ I'.card := by omega
            have hQ3_eq : Q3 = {qstar} := by
              obtain ⟨q', hq'⟩ := Finset.card_eq_one.mp hQ3_eq1
              have : qstar = q' := Finset.mem_singleton.mp (hq' ▸ hqstar_3)
              rwa [this]
            -- Step 1: get ustar ∈ compVerts qstar adjacent to s₁ with ≥ 2 neighbors in compVerts qstar
            have hqstar_ne : qstar ≠ q₀ := fun h => Finset.disjoint_left.mp hQ_disj13 hq₀Q1 (h ▸ hqstar_3)
            obtain ⟨ustar, hustar_mem, y0, hy0S, hy0u⟩ := hwalk_exit_comp qstar hqstar_ne
            have hy0_eq : y0 = s₁ := by
              have hy0_notA : y0 ∉ A := fun hyA => hqstar_noA ustar hustar_mem y0 hyA hy0u
              exact Finset.mem_singleton.mp (hs₁_eq ▸ Finset.mem_sdiff.mpr ⟨hy0S, hy0_notA⟩)
            rw [hy0_eq] at hy0u
            have hustar_int2 : 2 ≤ ((G.neighborFinset ustar) ∩ compVerts qstar).card := by
              have hnoP : ¬ P_3A qstar := (Finset.mem_filter.mp hqstar_3B).2
              dsimp only [P_3A] at hnoP; push Not at hnoP
              exact Nat.succ_le_of_lt (hnoP ustar hustar_mem)
            -- Step 2: walk from s₁ to p₀ exits B := insert s₁ (compVerts qstar) at s₁ into z ∈ A ∪ I'
            let B : Finset V := insert s₁ (compVerts qstar)
            have hp₀_notB : p₀ ∉ B := by
              simp only [B, Finset.mem_insert, not_or]
              exact ⟨fun h => hp₀_not_S (h ▸ hs₁S),
                fun h => Finset.disjoint_left.mp (hcomp_pairwise (Finset.mem_univ qstar) (Finset.mem_univ q₀) hqstar_ne) h hp₀_mem⟩
            obtain ⟨p⟩ := hConn s₁ p₀
            have hex_exit : ∀ {a c : V}, G.Walk a c → a ∈ B → c ∉ B → ∃ a' ∈ B, ∃ z ∉ B, G.Adj a' z := by
              intro a c w ha hc_not
              induction w with
              | nil => exact absurd ha hc_not
              | @cons x y _ hxy w' ih =>
                by_cases hy : y ∈ B
                · exact ih hy hc_not
                · exact ⟨x, ha, y, hy, hxy⟩
            obtain ⟨a', ha'B, z, hz_notB, ha'z⟩ := hex_exit p (Finset.mem_insert_self s₁ _) hp₀_notB
            have ha'_eq : a' = s₁ := by
              rcases Finset.mem_insert.mp ha'B with rfl | ha'q
              · rfl
              · exfalso
                by_cases hzS : z ∈ S
                · have hz_nes₁ : z ≠ s₁ := fun h => hz_notB (h ▸ Finset.mem_insert_self s₁ _)
                  have hzA : z ∈ A := by
                    by_contra hznotA
                    exact hz_nes₁ (Finset.mem_singleton.mp (hs₁_eq ▸ Finset.mem_sdiff.mpr ⟨hzS, hznotA⟩))
                  exact hqstar_noA a' ha'q z hzA ha'z.symm
                · exact hz_notB (Finset.mem_insert_of_mem (hcomp_no_cross qstar a' ha'q z ha'z hzS))
            rw [ha'_eq] at ha'z
            have hz_AI' : z ∈ A ∨ z ∈ I' := by
              by_cases hzS : z ∈ S
              · left
                have hz_nes₁ : z ≠ s₁ := fun h => hz_notB (h ▸ Finset.mem_insert_self s₁ _)
                by_contra hznotA
                exact hz_nes₁ (Finset.mem_singleton.mp (hs₁_eq ▸ Finset.mem_sdiff.mpr ⟨hzS, hznotA⟩))
              · right
                have hzSc : z ∈ (Sᶜ : Finset V) := Finset.mem_compl.mpr hzS
                let qz := Hsub.connectedComponentMk ⟨z, hzSc⟩
                have hzqz : z ∈ compVerts qz := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzSc, rfl⟩
                have hqz_ne_qstar : qz ≠ qstar := fun h => hz_notB (Finset.mem_insert_of_mem (h ▸ hzqz))
                have hqz_ne_q₀ : qz ≠ q₀ := fun h => by
                  have hzp₀ : z = p₀ := Finset.mem_singleton.mp (hp₀_eq ▸ (h ▸ hzqz))
                  exact hs₁_notA ((G.mem_neighborFinset p₀ s₁).mpr (hzp₀ ▸ ha'z.symm))
                have hqz_Q1 : qz ∈ Q1 := by
                  have hm : qz ∈ Q1 ∪ Q2 ∪ Q3 := hQ_union.symm ▸ Finset.mem_univ qz
                  rcases Finset.mem_union.mp hm with h12 | h3
                  · rcases Finset.mem_union.mp h12 with h1 | h2
                    · exact h1
                    · exact absurd (Finset.card_pos.mpr ⟨qz, h2⟩) (by omega)
                  · exact absurd (Finset.mem_singleton.mp (hQ3_eq ▸ h3)) hqz_ne_qstar
                exact Finset.mem_biUnion.mpr ⟨qz, Finset.mem_erase.mpr ⟨hqz_ne_q₀, hqz_Q1⟩, hzqz⟩
            -- Helper: every w ∈ I' is covered by any 2-subset X ⊆ A (since |A \ N(w)| ≤ 1)
            have hI'_cov2 : ∀ X : Finset V, X ⊆ A → X.card = 2 → ∀ w ∈ I', ∃ x ∈ X, G.Adj w x := by
              intro X hXA hXc w hw
              by_contra hno; push Not at hno
              have hsub : X ⊆ A.filter (fun x => ¬ G.Adj w x) := fun x hx =>
                Finset.mem_filter.mpr ⟨hXA hx, hno x hx⟩
              have := Finset.card_le_card hsub; have := hmiss_I' w hw; omega
            let Nstar : Finset V := (G.neighborFinset ustar) ∩ compVerts qstar
            have hNstar_ge2 : 2 ≤ Nstar.card := hustar_int2
            have hNstar_disj_base : Disjoint Nstar (insert p₀ A) := Finset.disjoint_left.mpr fun v hv h2 => by
              have hvq := (Finset.mem_inter.mp hv).2
              rcases Finset.mem_insert.mp h2 with rfl | hvA
              · exact Finset.disjoint_left.mp (hcomp_pairwise (Finset.mem_univ qstar) (Finset.mem_univ q₀) hqstar_ne) hvq hp₀_mem
              · exact Finset.disjoint_left.mp (hcomp_disj_S qstar) hvq (hA_sub_S hvA)
            have hNstar_disj_I' : Disjoint Nstar I' := Finset.disjoint_left.mpr fun v hv hvI => by
              obtain ⟨q, hq, hvq⟩ := Finset.mem_biUnion.mp hvI
              have hne : qstar ≠ q := fun h => Finset.disjoint_left.mp hQ_disj13 (Finset.mem_of_mem_erase hq) (h ▸ hqstar_3)
              exact Finset.disjoint_left.mp (hcomp_pairwise (Finset.mem_univ qstar) (Finset.mem_univ q) hne)
                (Finset.mem_inter.mp hv).2 hvq
            rcases hz_AI' with hzA | hzI'
            · -- z ∈ A: D₀ = insert p₀ X ∪ {s₁, ustar} with z ∈ X ⊆ A, |X| = 2
              obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hzA]; omega : 0 < (A.erase z).card)
              have hx₂A : x₂ ∈ A := Finset.mem_of_mem_erase hx₂
              have hx₂_nez : x₂ ≠ z := (Finset.mem_erase.mp hx₂).1
              let X : Finset V := {z, x₂}
              have hXA : X ⊆ A := by intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2; exact hzA; rw [Finset.mem_singleton.mp hx2]; exact hx₂A
              have hXcard : X.card = 2 := Finset.card_pair hx₂_nez.symm
              let D₀ : Finset V := insert p₀ X ∪ {s₁, ustar}
              have hp₀D : p₀ ∈ D₀ := Finset.mem_union_left _ (Finset.mem_insert_self p₀ X)
              have hD₀_conn : (G.induce (D₀ : Set V)).Connected := by
                have hreach : ∀ v : (D₀ : Set V), (G.induce (D₀ : Set V)).Reachable ⟨p₀, hp₀D⟩ v := by
                  rintro ⟨v, hvD⟩
                  have hzD : z ∈ D₀ := Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self z _))
                  have hs₁D : s₁ ∈ D₀ := Finset.mem_union_right _ (Finset.mem_insert_self s₁ _)
                  rcases Finset.mem_union.mp hvD with hv1 | hv2
                  · rcases Finset.mem_insert.mp hv1 with rfl | hvX
                    · exact SimpleGraph.Reachable.refl _
                    · exact SimpleGraph.Adj.reachable (show (G.induce (D₀ : Set V)).Adj ⟨p₀, hp₀D⟩ ⟨v, hvD⟩ from
                        (G.mem_neighborFinset p₀ v).mp (hXA hvX))
                  · rcases Finset.mem_insert.mp hv2 with rfl | hvu
                    · exact (SimpleGraph.Adj.reachable (show (G.induce (D₀ : Set V)).Adj ⟨p₀, hp₀D⟩ ⟨z, hzD⟩ from
                          (G.mem_neighborFinset p₀ z).mp hzA)).trans
                        (SimpleGraph.Adj.reachable (show (G.induce (D₀ : Set V)).Adj ⟨z, hzD⟩ ⟨v, hvD⟩ from ha'z.symm))
                    · have rfl_v : v = ustar := Finset.mem_singleton.mp hvu
                      subst rfl_v
                      exact (SimpleGraph.Adj.reachable (show (G.induce (D₀ : Set V)).Adj ⟨p₀, hp₀D⟩ ⟨z, hzD⟩ from
                          (G.mem_neighborFinset p₀ z).mp hzA)).trans
                        ((SimpleGraph.Adj.reachable (show (G.induce (D₀ : Set V)).Adj ⟨z, hzD⟩ ⟨s₁, hs₁D⟩ from ha'z.symm)).trans
                          (SimpleGraph.Adj.reachable (show (G.induce (D₀ : Set V)).Adj ⟨s₁, hs₁D⟩ ⟨v, hvD⟩ from hy0u)))
                exact { preconnected := fun a b => (hreach a).symm.trans (hreach b), nonempty := ⟨⟨p₀, hp₀D⟩⟩ }
              have hL := ls_ge_external_nbrs G hConn D₀ ⟨p₀, hp₀D⟩ hD₀_conn
              let L₀ := Finset.univ.filter (fun v : V => v ∉ D₀ ∧ ∃ u ∈ D₀, G.Adj u v)
              have hsub1 : A \ X ⊆ L₀ := fun v hv => by
                have ⟨hvA, hvX⟩ := Finset.mem_sdiff.mp hv
                have hv_notD : v ∉ D₀ := by
                  simp only [D₀, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨⟨fun h => hp₀_not_A (h ▸ hvA), hvX⟩,
                    fun h => hs₁_notA (h ▸ hvA),
                    fun h => Finset.disjoint_left.mp (hcomp_disj_S qstar) (h ▸ hustar_mem) (hA_sub_S hvA)⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_notD, p₀, hp₀D, (G.mem_neighborFinset p₀ v).mp hvA⟩
              have hsub2 : I' ⊆ L₀ := fun w hw => by
                obtain ⟨x, hxX, hwx⟩ := hI'_cov2 X hXA hXcard w hw
                have hw_notD : w ∉ D₀ := by
                  simp only [D₀, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
                  refine ⟨⟨fun h => Finset.disjoint_left.mp hdisj_I'_base hw (h ▸ Finset.mem_insert_self p₀ A),
                    fun h => Finset.disjoint_left.mp hdisj_I'_base hw (Finset.mem_insert_of_mem (hXA h))⟩, ?_, ?_⟩
                  · intro h; obtain ⟨q, _, hwq⟩ := Finset.mem_biUnion.mp hw
                    exact Finset.disjoint_left.mp (hcomp_disj_S q) hwq (h ▸ hs₁S)
                  · intro h; obtain ⟨q, hq, hwq⟩ := Finset.mem_biUnion.mp hw
                    have hne : q ≠ qstar := fun he => Finset.disjoint_left.mp hQ_disj13 (Finset.mem_of_mem_erase hq) (he ▸ hqstar_3)
                    exact Finset.disjoint_left.mp (hcomp_pairwise (Finset.mem_univ q) (Finset.mem_univ qstar) hne) hwq (h ▸ hustar_mem)
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_notD, x,
                  Finset.mem_union_left _ (Finset.mem_insert_of_mem hxX), hwx.symm⟩
              have hsub3 : Nstar ⊆ L₀ := fun v hv => by
                have ⟨hvn, hvq⟩ := Finset.mem_inter.mp hv
                have hadj : G.Adj ustar v := (G.mem_neighborFinset ustar v).mp hvn
                have hv_notD : v ∉ D₀ := by
                  simp only [D₀, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨⟨fun h => Finset.disjoint_left.mp hNstar_disj_base hv (h ▸ Finset.mem_insert_self p₀ A),
                    fun h => Finset.disjoint_left.mp hNstar_disj_base hv (Finset.mem_insert_of_mem (hXA h))⟩,
                    fun h => Finset.disjoint_left.mp (hcomp_disj_S qstar) hvq (h ▸ hs₁S),
                    fun h => G.loopless.irrefl ustar (h ▸ hadj)⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_notD, ustar,
                  Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self ustar)), hadj⟩
              have hd12 : Disjoint (A \ X) I' := Finset.disjoint_left.mpr fun v h1 h2 =>
                Finset.disjoint_left.mp hdisj_I'_base h2 (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp h1).1)
              have hd13 : Disjoint (A \ X) Nstar := Finset.disjoint_left.mpr fun v h1 h3 =>
                Finset.disjoint_left.mp hNstar_disj_base h3 (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp h1).1)
              have hcomb : (A \ X).card + I'.card + Nstar.card ≤ L₀.card := by
                have hle := Finset.card_le_card (Finset.union_subset (Finset.union_subset hsub1 hsub2) hsub3)
                rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hNstar_disj_I'.symm⟩),
                    Finset.card_union_of_disjoint hd12] at hle
                exact hle
              rw [Finset.card_sdiff_of_subset hXA] at hcomb
              have h8 : 8 ≤ L₀.card := by omega
              exact (show (8 : ℝ) ≤ (L₀.card : ℝ) by exact_mod_cast h8).trans hL
            · -- z ∈ I': pick any X ⊆ A of size 2, D₀ = insert p₀ X ∪ {z, s₁, ustar}
              have hexX : (A.powersetCard 2).Nonempty :=
                Finset.card_pos.mp (by rw [Finset.card_powersetCard, hA4]; decide)
              obtain ⟨X, hXmem⟩ := hexX
              have ⟨hXA, hXcard⟩ := Finset.mem_powersetCard.mp hXmem
              obtain ⟨xz, hxzX, hzxz⟩ := hI'_cov2 X hXA hXcard z hzI'
              let D₀ : Finset V := insert p₀ X ∪ {z, s₁, ustar}
              have hp₀D : p₀ ∈ D₀ := Finset.mem_union_left _ (Finset.mem_insert_self p₀ X)
              have hD₀_conn : (G.induce (D₀ : Set V)).Connected := by
                have hreach : ∀ v : (D₀ : Set V), (G.induce (D₀ : Set V)).Reachable ⟨p₀, hp₀D⟩ v := by
                  rintro ⟨v, hvD⟩
                  have hxzD : xz ∈ D₀ := Finset.mem_union_left _ (Finset.mem_insert_of_mem hxzX)
                  have hzD : z ∈ D₀ := Finset.mem_union_right _ (Finset.mem_insert_self z _)
                  have hs₁D : s₁ ∈ D₀ := Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self s₁ _))
                  have hr_z : (G.induce (D₀ : Set V)).Reachable ⟨p₀, hp₀D⟩ ⟨z, hzD⟩ :=
                    (SimpleGraph.Adj.reachable (show (G.induce (D₀ : Set V)).Adj ⟨p₀, hp₀D⟩ ⟨xz, hxzD⟩ from
                        (G.mem_neighborFinset p₀ xz).mp (hXA hxzX))).trans
                      (SimpleGraph.Adj.reachable (show (G.induce (D₀ : Set V)).Adj ⟨xz, hxzD⟩ ⟨z, hzD⟩ from hzxz.symm))
                  rcases Finset.mem_union.mp hvD with hv1 | hv2
                  · rcases Finset.mem_insert.mp hv1 with rfl | hvX
                    · exact SimpleGraph.Reachable.refl _
                    · exact SimpleGraph.Adj.reachable (show (G.induce (D₀ : Set V)).Adj ⟨p₀, hp₀D⟩ ⟨v, hvD⟩ from
                        (G.mem_neighborFinset p₀ v).mp (hXA hvX))
                  · rcases Finset.mem_insert.mp hv2 with rfl | hv3
                    · exact hr_z
                    · rcases Finset.mem_insert.mp hv3 with rfl | hvu
                      · exact hr_z.trans (SimpleGraph.Adj.reachable (show (G.induce (D₀ : Set V)).Adj ⟨z, hzD⟩ ⟨v, hvD⟩ from ha'z.symm))
                      · have rfl_v : v = ustar := Finset.mem_singleton.mp hvu
                        subst rfl_v
                        exact hr_z.trans
                          ((SimpleGraph.Adj.reachable (show (G.induce (D₀ : Set V)).Adj ⟨z, hzD⟩ ⟨s₁, hs₁D⟩ from ha'z.symm)).trans
                            (SimpleGraph.Adj.reachable (show (G.induce (D₀ : Set V)).Adj ⟨s₁, hs₁D⟩ ⟨v, hvD⟩ from hy0u)))
                exact { preconnected := fun a b => (hreach a).symm.trans (hreach b), nonempty := ⟨⟨p₀, hp₀D⟩⟩ }
              have hL := ls_ge_external_nbrs G hConn D₀ ⟨p₀, hp₀D⟩ hD₀_conn
              let L₀ := Finset.univ.filter (fun v : V => v ∉ D₀ ∧ ∃ u ∈ D₀, G.Adj u v)
              have hsub1 : A \ X ⊆ L₀ := fun v hv => by
                have ⟨hvA, hvX⟩ := Finset.mem_sdiff.mp hv
                have hv_notD : v ∉ D₀ := by
                  simp only [D₀, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨⟨fun h => hp₀_not_A (h ▸ hvA), hvX⟩,
                    fun h => Finset.disjoint_left.mp hdisj_I'_base (h ▸ hzI') (Finset.mem_insert_of_mem hvA),
                    fun h => hs₁_notA (h ▸ hvA),
                    fun h => Finset.disjoint_left.mp (hcomp_disj_S qstar) (h ▸ hustar_mem) (hA_sub_S hvA)⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_notD, p₀, hp₀D, (G.mem_neighborFinset p₀ v).mp hvA⟩
              have hsub2 : I'.erase z ⊆ L₀ := fun w hw => by
                have hw_nez : w ≠ z := (Finset.mem_erase.mp hw).1
                have hwI : w ∈ I' := Finset.mem_of_mem_erase hw
                obtain ⟨x, hxX, hwx⟩ := hI'_cov2 X hXA hXcard w hwI
                have hw_notD : w ∉ D₀ := by
                  simp only [D₀, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
                  refine ⟨⟨fun h => Finset.disjoint_left.mp hdisj_I'_base hwI (h ▸ Finset.mem_insert_self p₀ A),
                    fun h => Finset.disjoint_left.mp hdisj_I'_base hwI (Finset.mem_insert_of_mem (hXA h))⟩,
                    hw_nez, ?_, ?_⟩
                  · intro h; obtain ⟨q, _, hwq⟩ := Finset.mem_biUnion.mp hwI
                    exact Finset.disjoint_left.mp (hcomp_disj_S q) hwq (h ▸ hs₁S)
                  · intro h; obtain ⟨q, hq, hwq⟩ := Finset.mem_biUnion.mp hwI
                    have hne : q ≠ qstar := fun he => Finset.disjoint_left.mp hQ_disj13 (Finset.mem_of_mem_erase hq) (he ▸ hqstar_3)
                    exact Finset.disjoint_left.mp (hcomp_pairwise (Finset.mem_univ q) (Finset.mem_univ qstar) hne) hwq (h ▸ hustar_mem)
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_notD, x,
                  Finset.mem_union_left _ (Finset.mem_insert_of_mem hxX), hwx.symm⟩
              have hsub3 : Nstar ⊆ L₀ := fun v hv => by
                have ⟨hvn, hvq⟩ := Finset.mem_inter.mp hv
                have hadj : G.Adj ustar v := (G.mem_neighborFinset ustar v).mp hvn
                have hv_notD : v ∉ D₀ := by
                  simp only [D₀, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨⟨fun h => Finset.disjoint_left.mp hNstar_disj_base hv (h ▸ Finset.mem_insert_self p₀ A),
                    fun h => Finset.disjoint_left.mp hNstar_disj_base hv (Finset.mem_insert_of_mem (hXA h))⟩,
                    fun h => Finset.disjoint_left.mp hNstar_disj_I' hv (h ▸ hzI'),
                    fun h => Finset.disjoint_left.mp (hcomp_disj_S qstar) hvq (h ▸ hs₁S),
                    fun h => G.loopless.irrefl ustar (h ▸ hadj)⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_notD, ustar,
                  Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self ustar))), hadj⟩
              have hd12 : Disjoint (A \ X) (I'.erase z) := Finset.disjoint_left.mpr fun v h1 h2 =>
                Finset.disjoint_left.mp hdisj_I'_base (Finset.mem_of_mem_erase h2) (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp h1).1)
              have hd13 : Disjoint (A \ X) Nstar := Finset.disjoint_left.mpr fun v h1 h3 =>
                Finset.disjoint_left.mp hNstar_disj_base h3 (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp h1).1)
              have hd23 : Disjoint (I'.erase z) Nstar :=
                Finset.disjoint_of_subset_left (Finset.erase_subset z I') hNstar_disj_I'.symm
              have hcomb : (A \ X).card + (I'.erase z).card + Nstar.card ≤ L₀.card := by
                have hle := Finset.card_le_card (Finset.union_subset (Finset.union_subset hsub1 hsub2) hsub3)
                rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
                    Finset.card_union_of_disjoint hd12] at hle
                exact hle
              rw [Finset.card_sdiff_of_subset hXA, Finset.card_erase_of_mem hzI'] at hcomb
              have h8 : 8 ≤ L₀.card := by omega
              exact (show (8 : ℝ) ≤ (L₀.card : ℝ) by exact_mod_cast h8).trans hL
    · by_cases hd2 : d = 2
      · -- d = 2 (t = 6)
        by_cases hQ30 : Q3.card = 0
        · -- Q3 = ∅: D₀ = insert p₀ A covers all of I' ∪ P₂, |I' ∪ P₂| = |Sᶜ| - 1 ≥ 8
          let U := I' ∪ P₂
          have hQ3_sum0 : ∑ q ∈ Q3, (compVerts q).card = 0 := by
            have : Q3 = ∅ := Finset.card_eq_zero.mp hQ30; rw [this, Finset.sum_empty]
          have hU_card : 8 ≤ U.card := by
            rw [Finset.card_union_of_disjoint hdisj_I'P₂, hI'_card, hP₂_card]; omega
          have hUcov : ∀ w ∈ U, ∃ x ∈ A, G.Adj w x := by
            intro w hw
            have hmiss_le3 : (A.filter (fun x => ¬ G.Adj w x)).card ≤ 3 := by
              rcases Finset.mem_union.mp hw with h1 | h2
              · have := hmiss_I' w h1; omega
              · have := hmiss_P₂ w h2; omega
            have hpos : 0 < (A.filter (fun x => G.Adj w x)).card := by
              have := Finset.card_filter_add_card_filter_not (s := A) (p := fun x => G.Adj w x); omega
            obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
            exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
          have h8 : 8 ≤ A.card - A.card + U.card := by omega
          exact (show (8 : ℝ) ≤ _ by exact_mod_cast h8).trans
            (hstar_bound A U Subset.rfl (Finset.disjoint_union_left.mpr ⟨hdisj_I'_base, hdisj_P₂_base⟩) hUcov)
        · -- Q3.card = 1, Q2.card = 0, n = 16, Q1.card = 7 (|I'| = 6), |compVerts qstar| = 3
          have hQ3_eq1 : Q3.card = 1 := by omega
          have hQ20 : Q2.card = 0 := by omega
          obtain ⟨qstar, hQ3_eq⟩ := Finset.card_eq_one.mp hQ3_eq1
          have hqstar_3 : qstar ∈ Q3 := by rw [hQ3_eq]; exact Finset.mem_singleton_self qstar
          have hqstar_card : (compVerts qstar).card = 3 := by
            have hsum3 : ∑ q ∈ Q3, (compVerts q).card = (compVerts qstar).card := by
              rw [hQ3_eq, Finset.sum_singleton]
            have hge3 : 3 ≤ (compVerts qstar).card := (Finset.mem_filter.mp hqstar_3).2
            omega
          by_cases hA5 : 5 ≤ A.card
          · -- A.card ≥ 5: |S \ A| ≤ 1, so D₀ = insert p₀ A covers all of I' ∪ compVerts qstar (size 9 ≥ 8)
            let U := I' ∪ compVerts qstar
            have hdisj_Iq : Disjoint I' (compVerts qstar) := Finset.disjoint_left.mpr fun v h1 h2 => by
              obtain ⟨q, hq, hvq⟩ := Finset.mem_biUnion.mp h1
              have hne : q ≠ qstar := fun h => Finset.disjoint_left.mp hQ_disj13 (Finset.mem_of_mem_erase hq) (h ▸ hqstar_3)
              exact Finset.disjoint_left.mp (hcomp_pairwise (Finset.mem_univ q) (Finset.mem_univ qstar) hne) hvq h2
            have hdisj_q_base : Disjoint (compVerts qstar) (insert p₀ A) := Finset.disjoint_left.mpr fun v hv h2 => by
              rcases Finset.mem_insert.mp h2 with rfl | hvA
              · have hne : qstar ≠ q₀ := fun h => Finset.disjoint_left.mp hQ_disj13 hq₀Q1 (h ▸ hqstar_3)
                exact Finset.disjoint_left.mp (hcomp_pairwise (Finset.mem_univ qstar) (Finset.mem_univ q₀) hne) hv hp₀_mem
              · exact Finset.disjoint_left.mp (hcomp_disj_S qstar) hv (hA_sub_S hvA)
            have hUcov : ∀ w ∈ U, ∃ x ∈ A, G.Adj w x := by
              intro w hw
              have hmiss_le4 : (A.filter (fun x => ¬ G.Adj w x)).card ≤ 4 := by
                rcases Finset.mem_union.mp hw with h1 | h2
                · have := hmiss_I' w h1; omega
                · have hint2 : ((G.neighborFinset w) ∩ compVerts qstar).card ≤ 2 := by
                    have hsub : (G.neighborFinset w) ∩ compVerts qstar ⊆ (compVerts qstar).erase w := fun v hv =>
                      Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl w (h ▸ (G.mem_neighborFinset w v).mp (Finset.mem_inter.mp hv).1),
                        (Finset.mem_inter.mp hv).2⟩
                    have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem h2, hqstar_card] at this; exact this
                  have := hmiss_of_int qstar w h2 2 hint2; omega
              have hpos : 0 < (A.filter (fun x => G.Adj w x)).card := by
                have := Finset.card_filter_add_card_filter_not (s := A) (p := fun x => G.Adj w x); omega
              obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
              exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
            have h8 : 8 ≤ A.card - A.card + U.card := by
              rw [Finset.card_union_of_disjoint hdisj_Iq, hI'_card, hqstar_card]; omega
            exact (show (8 : ℝ) ≤ _ by exact_mod_cast h8).trans
              (hstar_bound A U Subset.rfl (Finset.disjoint_union_left.mpr ⟨hdisj_I'_base, hdisj_q_base⟩) hUcov)
          · -- d = 2, Q3 = {qstar}, A.card = 4
            have hA4 : A.card = 4 := by omega
            by_cases hatt : ∀ q ∈ Q3B, ∃ u ∈ compVerts q, ∃ y ∈ A, G.Adj y u ∧
                2 ≤ ((G.neighborFinset u) ∩ compVerts q).card
            · -- Unified r = 2 averaging (covers both Q3A = {qstar} and Q3B = {qstar})
              have hsum2 : ∑ X ∈ A.powersetCard 2, (W₁.filter (fun w => ∀ x ∈ X, ¬ G.Adj w x)).card <
                  2 * A.card.choose 2 := by
                rw [sum_uncovered_powersetCard G A W₁ 2, Finset.sum_union hdisj_W₁_inner, Finset.sum_union hdisj_P₂WA]
                have h1 : ∑ w ∈ I', (A.filter (fun x => ¬ G.Adj w x)).card.choose 2 ≤ I'.card := by
                  calc ∑ w ∈ I', (A.filter (fun x => ¬ G.Adj w x)).card.choose 2
                      ≤ ∑ _w ∈ I', 1 := Finset.sum_le_sum fun w hw => by
                          have h := Nat.choose_le_choose 2 (show (A.filter (fun x => ¬ G.Adj w x)).card ≤ 2 by
                            have := hmiss_I' w hw; omega)
                          simpa using h
                    _ = I'.card := by simp
                have h2 : ∑ w ∈ P₂, (A.filter (fun x => ¬ G.Adj w x)).card.choose 2 = 0 := by
                  have : P₂ = ∅ := Finset.card_eq_zero.mp (by omega); rw [this, Finset.sum_empty]
                have h3 : ∑ w ∈ WA, (A.filter (fun x => ¬ G.Adj w x)).card.choose 2 ≤ 3 * WA.card := by
                  calc ∑ w ∈ WA, (A.filter (fun x => ¬ G.Adj w x)).card.choose 2
                      ≤ ∑ _w ∈ WA, 3 := Finset.sum_le_sum fun w hw => by
                          have h := Nat.choose_le_choose 2 (show (A.filter (fun x => ¬ G.Adj w x)).card ≤ 3 by
                            have := hmiss_WA w hw; omega)
                          simpa using h
                    _ = 3 * WA.card := by simp [mul_comm]
                have hc4 : (4 : ℕ).choose 2 = 6 := by decide
                rw [hA4, hc4]; omega
              obtain ⟨X, hXmem, hXlt⟩ := exists_powersetCard_lt_of_sum_lt _ hsum2
              have ⟨hXA, hXcard⟩ := Finset.mem_powersetCard.mp hXmem
              have hcov_split : (W₁.filter (fun w => ∃ x ∈ X, G.Adj w x)).card +
                  (W₁.filter (fun w => ∀ x ∈ X, ¬ G.Adj w x)).card = W₁.card := by
                have hEq : W₁.filter (fun w => ∀ x ∈ X, ¬ G.Adj w x) = W₁.filter (fun w => ¬ ∃ x ∈ X, G.Adj w x) := by
                  ext w; simp only [Finset.mem_filter, not_exists, not_and]
                rw [hEq, Finset.card_filter_add_card_filter_not]
              have h8 : 8 ≤ A.card - X.card + (W₁.filter (fun w => ∃ x ∈ X, G.Adj w x)).card + Q3B.card := by omega
              exact (show (8 : ℝ) ≤ _ by exact_mod_cast h8).trans (hmaster_bound hatt X hXA)
            · -- qstar ∈ Q3B has NO edge to A: split on ∑_{w ∈ I'} |A \ N(w)| ≤ 8 vs ≥ 9
              push Not at hatt
              obtain ⟨q', hq'3B, hq'no⟩ := hatt
              have hq'_eq : q' = qstar := Finset.mem_singleton.mp (hQ3_eq ▸ (Finset.mem_filter.mp hq'3B).1)
              rw [hq'_eq] at hq'3B hq'no
              have hqstar_noA : ∀ u ∈ compVerts qstar, ∀ y ∈ A, ¬ G.Adj y u := by
                intro u hu y hy hadj
                have hnoP : ¬ P_3A qstar := (Finset.mem_filter.mp hq'3B).2
                dsimp only [P_3A] at hnoP; push Not at hnoP
                exact (hq'no u hu y hy hadj).not_ge (Nat.succ_le_of_lt (hnoP u hu))
              by_cases hsum_le8 : ∑ w ∈ I', (A.filter (fun x => ¬ G.Adj w x)).card ≤ 8
              · -- r = 2 averaging on I' gives uncovered = 0 -> D₀ = insert p₀ X gives 2 + 6 = 8
                have h2c : 2 * ∑ w ∈ I', (A.filter (fun x => ¬ G.Adj w x)).card.choose 2 ≤
                    ∑ w ∈ I', (A.filter (fun x => ¬ G.Adj w x)).card := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_le_sum fun w hw => ?_
                  set m := (A.filter (fun x => ¬ G.Adj w x)).card
                  have hm : m ≤ 2 := by have := hmiss_I' w hw; omega
                  interval_cases m <;> decide
                have hsum2 : ∑ X ∈ A.powersetCard 2, (I'.filter (fun w => ∀ x ∈ X, ¬ G.Adj w x)).card <
                    1 * A.card.choose 2 := by
                  have hc4 : (4 : ℕ).choose 2 = 6 := by decide
                  rw [sum_uncovered_powersetCard G A I' 2, hA4, hc4]; omega
                obtain ⟨X, hXmem, hXlt⟩ := exists_powersetCard_lt_of_sum_lt _ hsum2
                have ⟨hXA, hXcard⟩ := Finset.mem_powersetCard.mp hXmem
                have hI'cov : ∀ w ∈ I', ∃ x ∈ X, G.Adj w x := by
                  intro w hw
                  by_contra hno; push Not at hno
                  have hpos : 0 < (I'.filter (fun w => ∀ x ∈ X, ¬ G.Adj w x)).card :=
                    Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hno⟩⟩
                  omega
                have h8 : 8 ≤ A.card - X.card + I'.card := by omega
                exact (show (8 : ℝ) ≤ _ by exact_mod_cast h8).trans
                  (hstar_bound X I' hXA hdisj_I'_base hI'cov)
              · -- ≥ 9 edges from I' to S \ A + ≥ 6 edges from compVerts qstar to S \ A = ≥ 15 > 14 -> deg ≥ 8 in S \ A
                have hI'_SA : ∀ w ∈ I', (A.filter (fun x => ¬ G.Adj w x)).card ≤
                    ((G.neighborFinset w) ∩ (S \ A)).card := by
                  intro w hw
                  obtain ⟨q, hq, hwq⟩ := Finset.mem_biUnion.mp hw
                  have hq1 : (compVerts q).card = 1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2
                  have hNwS : G.neighborFinset w ⊆ S := by
                    intro v hv
                    by_contra hvS
                    have hvq := hcomp_no_cross q w hwq v ((G.mem_neighborFinset w v).mp hv) hvS
                    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hq1
                    have hvw : v = w := (Finset.mem_singleton.mp (hu ▸ hvq)).trans (Finset.mem_singleton.mp (hu ▸ hwq)).symm
                    exact G.loopless.irrefl w (hvw ▸ (G.mem_neighborFinset w v).mp hv)
                  have hpart : (G.neighborFinset w).card =
                      ((G.neighborFinset w) ∩ A).card + ((G.neighborFinset w) ∩ (S \ A)).card := by
                    have hdisj : Disjoint ((G.neighborFinset w) ∩ A) ((G.neighborFinset w) ∩ (S \ A)) :=
                      Finset.disjoint_left.mpr fun v h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
                    rw [← Finset.card_union_of_disjoint hdisj]
                    congr 1; ext v
                    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
                    constructor
                    · intro hv
                      by_cases hvA : v ∈ A
                      · exact Or.inl ⟨hv, hvA⟩
                      · exact Or.inr ⟨hv, hNwS hv, hvA⟩
                    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
                  have hfil : (A.filter (fun x => ¬ G.Adj w x)).card + ((G.neighborFinset w) ∩ A).card = A.card := by
                    have hEq : A.filter (fun x => G.Adj w x) = (G.neighborFinset w) ∩ A := by
                      ext x; simp [G.mem_neighborFinset, and_comm]
                    rw [← hEq, add_comm]
                    exact Finset.card_filter_add_card_filter_not (s := A) (p := fun x => G.Adj w x)
                  rw [G.card_neighborFinset_eq_degree] at hpart
                  have := hmin w; omega
                have hqstar_SA : ∀ u ∈ compVerts qstar, 2 ≤ ((G.neighborFinset u) ∩ (S \ A)).card := by
                  intro u hu
                  have hsub : G.neighborFinset u \ (S \ A) ⊆ (compVerts qstar).erase u := by
                    intro w hw
                    have ⟨hwn, hwSA⟩ := Finset.mem_sdiff.mp hw
                    have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hwn
                    by_cases hwS : w ∈ S
                    · have hwA : w ∈ A := by by_contra h; exact hwSA (Finset.mem_sdiff.mpr ⟨hwS, h⟩)
                      exact absurd hadj.symm (hqstar_noA u hu w hwA)
                    · exact Finset.mem_erase.mpr ⟨hadj.ne.symm, hcomp_no_cross qstar u hu w hadj hwS⟩
                  have hsplit := (Finset.card_inter_add_card_sdiff (G.neighborFinset u) (S \ A)).symm
                  rw [G.card_neighborFinset_eq_degree] at hsplit
                  have hle := Finset.card_le_card hsub
                  rw [Finset.card_erase_of_mem hu, hqstar_card] at hle
                  have := hmin u; omega
                have hdisj_Iq : Disjoint I' (compVerts qstar) := Finset.disjoint_left.mpr fun v h1 h2 => by
                  obtain ⟨q, hq, hvq⟩ := Finset.mem_biUnion.mp h1
                  have hne : q ≠ qstar := fun h => Finset.disjoint_left.mp hQ_disj13 (Finset.mem_of_mem_erase hq) (h ▸ hqstar_3)
                  exact Finset.disjoint_left.mp (hcomp_pairwise (Finset.mem_univ q) (Finset.mem_univ qstar) hne) hvq h2
                have htot_SA : 15 ≤ ∑ u ∈ I' ∪ compVerts qstar, ((G.neighborFinset u) ∩ (S \ A)).card := by
                  rw [Finset.sum_union hdisj_Iq]
                  have h1 : 9 ≤ ∑ w ∈ I', ((G.neighborFinset w) ∩ (S \ A)).card :=
                    (by omega : 9 ≤ ∑ w ∈ I', (A.filter (fun x => ¬ G.Adj w x)).card).trans (Finset.sum_le_sum hI'_SA)
                  have h2 : 6 ≤ ∑ u ∈ compVerts qstar, ((G.neighborFinset u) ∩ (S \ A)).card := by
                    calc 6 = ∑ _u ∈ compVerts qstar, 2 := by simp [hqstar_card]
                      _ ≤ ∑ u ∈ compVerts qstar, ((G.neighborFinset u) ∩ (S \ A)).card := Finset.sum_le_sum hqstar_SA
                  omega
                have hge := sum_deg_ge_of_edges_from G (S \ A) (I' ∪ compVerts qstar)
                have hSA_card : (S \ A).card = 2 := by rw [Finset.card_sdiff_of_subset hA_sub_S]; omega
                exact ls_ge_eight_of_sum_deg_gt G hConn (S \ A) (by omega)
      · -- d = 3 (t = 7, n = 16): Q2 = Q3 = ∅, Q1.card = 9, |I'| = 8; D₀ = insert p₀ A covers all of I'
        have hd3 : d = 3 := by omega
        have hI'cov : ∀ w ∈ I', ∃ x ∈ A, G.Adj w x := by
          intro w hw
          have hm : (A.filter (fun x => ¬ G.Adj w x)).card ≤ 3 := by have := hmiss_I' w hw; omega
          have hpos : 0 < (A.filter (fun x => G.Adj w x)).card := by
            have := Finset.card_filter_add_card_filter_not (s := A) (p := fun x => G.Adj w x); omega
          obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
          exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
        have h8 : 8 ≤ A.card - A.card + I'.card := by omega
        exact (show (8 : ℝ) ≤ _ by exact_mod_cast h8).trans
          (hstar_bound A I' Subset.rfl hdisj_I'_base hI'cov)

/-- **Branch B for `s = 4, n ∈ {15, 16}`**: if `G` is connected on `15` or `16` vertices with
`δ(G) ≥ 4` and `¬ IsOneTough (JoinK1 G)`, then `(8 : ℝ) ≤ Ls G`. -/
theorem nonOneTough_s4_n1516 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hmin : ∀ v : V, 4 ≤ G.degree v)
    (hcard : Fintype.card V = 15 ∨ Fintype.card V = 16)
    (hnT : ¬ IsOneTough (JoinK1 G)) : (8 : ℝ) ≤ Ls G := by
  obtain ⟨S, hSne, f, hsurj, hconst⟩ := exists_cut_of_not_oneTough_joinK1 G hG hnT
  have hScard_pos : 1 ≤ S.card := Finset.card_pos.mpr hSne
  by_cases h1 : S.card = 1
  · obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp h1
    have h := nonOneTough_k1 G hG (s := 4) (by omega) hmin v₀ f hsurj hconst
    norm_num at h; exact h
  · by_cases h23 : S.card = 2 ∨ S.card = 3
    · exact nonOneTough_s4_k23_n1516 G hG hmin (by omega) S h23 f hsurj hconst
    · exact nonOneTough_s4_k_ge4_n1516 G hG hmin hcard S (by omega)
        (card_connectedComponent_ge_of_surj_cut G S f hsurj hconst)

end WOWII190
