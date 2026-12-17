import WOWII190.DeadLeaf3TierPart1

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 3-Tier Dead-Leaf Potential Engine — Part 2 (`DeadLeaf3Tier.lean`, 0 sorry)
Terminal structure analysis, full greedy iteration, explicit `point3Weights` certificate
valid for all `s ≥ 9`, and the resulting `Ls G ≥ 2s` lower bound. -/

/-- Exact terminal vertex upper bound `nv3(s, W)` for a 3-tier weight vector `W`
when `|L(T)| ≤ 2s - 1`. -/
def nv3Bound (s : ℕ) (W : DL3Weights s) : ℚ :=
  let L : ℚ := 2 * (s : ℚ) - 1
  let t1 : ℚ := (L + 1) + W.al * (L - (s : ℚ))
    + (W.b1 + 2 * W.b2 + 3 * W.b3) * L - 2 * (W.b1 + 2 * W.b2 + 3 * W.b3)
  let t2 : ℚ := (L + 1) + 1 + W.al * (L - (s : ℚ))
    + W.b1 * (L - (s : ℚ)) + W.b2 * (2 * L - (s : ℚ)) + W.b3 * (3 * L - (s : ℚ))
  let t3 : ℚ := (L + 2) + 1 + W.al * (L - (s : ℚ))
    + W.b1 * (L - 2 * ((s : ℚ) - 1)) + W.b2 * (2 * L - 2 * ((s : ℚ) - 1))
    + W.b3 * (3 * L - 2 * ((s : ℚ) - 1))
  max t1 (max t2 t3)

/-- Explicit 3-tier LP feasible point `point3(s)` valid for EVERY `s ≥ 9` (0 sorry). -/
def point3Weights (s : ℕ) (hs : 9 ≤ s) : DL3Weights s := by
  have hsQ : (9 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs
  set t : ℚ := (s : ℚ) - 7
  have ht2 : (2 : ℚ) ≤ t := by linarith
  have ht_pos : (0 : ℚ) < t := by linarith
  have hs3_pos : (0 : ℚ) < (s : ℚ) - 3 := by linarith
  let al : ℚ := 1 / 3
  let b3 : ℚ := 1 / (9 * t)
  let b2 : ℚ := (4 * t + 1) / (18 * t ^ 2)
  let b1 : ℚ := (24 * t ^ 2 - 17 * t - 3) / (18 * t ^ 2 * (t + 4))
  have hb3_nn : 0 ≤ b3 := by dsimp only [b3]; positivity
  have hb2_nn : 0 ≤ b2 := by dsimp only [b2]; positivity
  have hb1_nn : 0 ≤ b1 := by
    dsimp only [b1]
    apply div_nonneg
    · nlinarith
    · positivity
  have hsum_le_al : b1 + b2 + b3 ≤ al := by
    dsimp only [al, b1, b2, b3]
    rw [show (1 : ℚ) / 3 = (6 * t ^ 2 * (t + 4)) / (18 * t ^ 2 * (t + 4)) by field_simp; ring]
    rw [show (4 * t + 1) / (18 * t ^ 2) = ((4 * t + 1) * (t + 4)) / (18 * t ^ 2 * (t + 4)) by field_simp]
    rw [show 1 / (9 * t) = (2 * t * (t + 4)) / (18 * t ^ 2 * (t + 4)) by field_simp; ring]
    have hden : (0 : ℚ) < 18 * t ^ 2 * (t + 4) := by positivity
    rw [← add_div, ← add_div, div_le_div_iff_of_pos_right hden]
    nlinarith [sq_nonneg (t - 2)]
  have hf2 : al + ((s : ℚ) - 3) * b1 + ((s : ℚ) - 4) * b2 + ((s : ℚ) - 5) * b3 = 2 := by
    have hs_eq : (s : ℚ) = t + 7 := by linarith
    rw [hs_eq]
    dsimp only [al, b1, b2, b3]
    field_simp
    ring
  refine {
    al := al, b1 := b1, b2 := b2, b3 := b3,
    hal := by norm_num [al],
    hb1 := hb1_nn, hb2 := hb2_nn, hb3 := hb3_nn,
    hr1 := by norm_num [al],
    hr2 := by
      dsimp only [al, b3]
      have : (s : ℚ) - 7 = t := rfl
      rw [this]; field_simp; linarith,
    hr3 := by
      dsimp only [al, b2, b3]
      have : (s : ℚ) - 7 = t := rfl
      rw [this]; field_simp; ring_nf; linarith,
    hr4 := by
      intro r hr2 _
      have hr2q : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr2
      have hdiff : ((r : ℚ) - 1) * al + ((s : ℚ) - r - 1) * b1
          + ((s : ℚ) - r - 2) * b2 + ((s : ℚ) - r - 3) * b3
          = (al + ((s : ℚ) - 3) * b1 + ((s : ℚ) - 4) * b2 + ((s : ℚ) - 5) * b3)
            + ((r : ℚ) - 2) * (al - (b1 + b2 + b3)) := by ring
      rw [hdiff, hf2]
      nlinarith,
    hr4_7 := by
      dsimp only [b1, b3]
      rw [show 1 / (9 * t) = (2 * t * (t + 4)) / (18 * t ^ 2 * (t + 4)) by field_simp; ring]
      have hden : (0 : ℚ) < 18 * t ^ 2 * (t + 4) := by positivity
      rw [div_le_div_iff_of_pos_right hden]
      nlinarith,
    hr4_8 := by
      dsimp only [al, b2, b3]
      rw [show (1 : ℚ) / 3 = (6 * t ^ 2) / (18 * t ^ 2) by field_simp; ring]
      rw [show 2 * (1 / (9 * t)) = (4 * t) / (18 * t ^ 2) by field_simp; ring]
      have hden : (0 : ℚ) < 18 * t ^ 2 := by positivity
      rw [← add_div, div_le_div_iff_of_pos_right hden]
      nlinarith,
    hr5_hi := by
      have hdiff : ((s : ℚ) - 2) * al + ((s : ℚ) - 2) * b1 + ((s : ℚ) - 3) * b2 + ((s : ℚ) - 4) * b3
          = (al + ((s : ℚ) - 3) * b1 + ((s : ℚ) - 4) * b2 + ((s : ℚ) - 5) * b3)
            + ((s : ℚ) - 3) * al + b1 + b2 + b3 := by ring
      rw [hdiff, hf2]
      have : (1 : ℚ) ≤ ((s : ℚ) - 3) * al := by dsimp only [al]; linarith
      linarith,
    hr5_lo := by
      have hs_eq : (s : ℚ) = t + 7 := by linarith
      rw [hs_eq]
      dsimp only [b1, b2, b3]
      have hden : (0 : ℚ) < 18 * t ^ 2 * (t + 4) := by positivity
      have hlhs : (2 * (t + 7) - 4) * ((24 * t ^ 2 - 17 * t - 3) / (18 * t ^ 2 * (t + 4)))
          + (2 * (t + 7) - 5) * ((4 * t + 1) / (18 * t ^ 2))
          + (2 * (t + 7) - 6) * (1 / (9 * t))
          - (((24 * t ^ 2 - 17 * t - 3) / (18 * t ^ 2 * (t + 4)))
            + 2 * ((4 * t + 1) / (18 * t ^ 2))
            + 3 * (1 / (9 * t))) - 3
          = (6 * t ^ 3 + 54 * t ^ 2 + 8 * t + 1) / (18 * t ^ 2 * (t + 4)) := by
        field_simp; ring
      have hpos : (0 : ℚ) ≤ (6 * t ^ 3 + 54 * t ^ 2 + 8 * t + 1) / (18 * t ^ 2 * (t + 4)) := by positivity
      linarith }

/-- Any path from `T.verts` to `b ∉ T.verts` has a tail starting in `T.verts` whose
remaining vertices all lie outside `T.verts`. -/
private lemma exists_outside_tail {G : SimpleGraph V} {T : Subgraph G} :
    ∀ (n : ℕ) {a b : V} (p : G.Walk a b), p.length = n → p.IsPath → a ∈ T.verts → b ∉ T.verts →
      ∃ u : V, u ∈ T.verts ∧ ∃ q : G.Walk u b, q.IsPath ∧
        (∀ z ∈ q.support.tail, z ∉ T.verts) ∧ 1 ≤ q.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b p hlen hp ha hb
    cases p with
    | nil => exact False.elim (hb ha)
    | @cons _ d _ hadj rest =>
      by_cases hall : ∀ z ∈ rest.support, z ∉ T.verts
      · exact ⟨a, ha, SimpleGraph.Walk.cons hadj rest, hp, by simpa using hall, by simp⟩
      · push Not at hall
        obtain ⟨z, hz_mem, hzT⟩ := hall
        let r := rest.dropUntil z hz_mem
        have hr_path : r.IsPath := hp.of_cons.dropUntil hz_mem
        have hr_len : r.length < n := by
          have h1 : r.length ≤ rest.length := SimpleGraph.Walk.length_dropUntil_le_length rest hz_mem
          simp only [SimpleGraph.Walk.length_cons] at hlen; omega
        exact ih r.length hr_len r rfl hr_path hzT hb

/-- Terminal bound: if `T` is a good tree admitting no Priority 1–5 move and `|L(T)| ≤ 2s - 1`,
then `|V| ≤ nv3Bound s W`. -/
lemma deadLeaf3_terminal {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {s : ℕ} (hs : 9 ≤ s) {T : Subgraph G}
    (hmin : ∀ v : V, v ∉ T.verts → s ≤ G.degree v)
    (W : DL3Weights s) (hT : IsGoodTree G T)
    (hphi : phi3 G W.al W.b1 W.b2 W.b3 T +
      (if T.verts.toFinset = Finset.univ then 2 * (W.b1 + 2 * W.b2 + 3 * W.b3) else 0) ≤
      1 - W.al * (s : ℚ))
    (hL_le : (leafFinset T).card ≤ 2 * s - 1)
    (hno13 : ∀ u ∈ leafFinset T, extDeg G T u ≤ 1)
    (hno4 : ∀ u ∈ leafFinset T, ∀ w : V, G.Adj u w → w ∉ T.verts → extDeg G T w ≤ 1)
    (hno5 : ∀ u ∈ leafFinset T, ∀ w y : V, G.Adj u w → w ∉ T.verts → G.Adj w y → y ∉ T.verts →
      (G.neighborFinset y \ T.verts.toFinset).card ≤ 1) :
    (Fintype.card V : ℚ) ≤ nv3Bound s W := by
  set U := Finset.univ \ T.verts.toFinset
  have hU_add : U.card + T.verts.toFinset.card = Fintype.card V := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T.verts.toFinset)
    simpa [U] using this
  have hIL : (intFinset T).card + (leafFinset T).card = T.verts.toFinset.card := card_int_add_leaf T
  have hT_ne : T.verts.toFinset.Nonempty := Finset.card_pos.mp (by have := hT.card_ge2; omega)
  obtain ⟨v₀, hv₀_mem⟩ := hT_ne
  have hv₀T : v₀ ∈ T.verts := Set.mem_toFinset.mp hv₀_mem
  have hU_ext_le1 : ∀ x ∈ U, extDeg G T x ≤ 1 := by
    intro x hxU
    have hxT : x ∉ T.verts := fun h => (Finset.mem_sdiff.mp hxU).2 (Set.mem_toFinset.mpr h)
    obtain ⟨walk⟩ := hG v₀ x
    let p := walk.toPath
    obtain ⟨u, huT, q, hq_path, hq_out, hq_len⟩ :=
      exists_outside_tail p.val.length p.val rfl p.property hv₀T hxT
    cases q with
    | nil => simp at hq_len
    | @cons _ w _ huw r1 =>
      have hwT : w ∉ T.verts := hq_out w (by simp)
      have huL : u ∈ leafFinset T := mem_leaf_of_adj_out hT huT hwT huw
      cases r1 with
      | nil => exact hno4 u huL x huw hwT
      | @cons _ y _ hwy r2 =>
        have hyT : y ∉ T.verts := hq_out y (by simp)
        cases r2 with
        | nil => exact hno5 u huL w x huw hwT hwy hyT
        | @cons _ z _ hyz r3 =>
          have hzT : z ∉ T.verts := hq_out z (by simp)
          have hwz : w ≠ z := by
            have hnodup := hq_path.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnodup
            intro heq
            exact hnodup.2.1.2 (heq ▸ SimpleGraph.Walk.start_mem_support r3)
          have hw_in : w ∈ G.neighborFinset y \ T.verts.toFinset :=
            Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset y w).mpr hwy.symm, fun h => hwT (Set.mem_toFinset.mp h)⟩
          have hz_in : z ∈ G.neighborFinset y \ T.verts.toFinset :=
            Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset y z).mpr hyz, fun h => hzT (Set.mem_toFinset.mp h)⟩
          have hge2 : 1 < (G.neighborFinset y \ T.verts.toFinset).card :=
            Finset.one_lt_card.mpr ⟨w, hw_in, z, hz_in, hwz⟩
          have hle1 := hno5 u huL w y huw hwT hwy hyT
          omega
  set E := ∑ v ∈ leafFinset T, extDeg G T v
  have hE_eq : E = ∑ x ∈ U, (G.neighborFinset x ∩ leafFinset T).card := by
    have h1 : ∀ v, extDeg G T v = ∑ x ∈ U, if G.Adj v x then 1 else 0 := by
      intro v; unfold extDeg; rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext x; simp [U, SimpleGraph.mem_neighborFinset, and_comm]
    have h2 : ∀ x, (G.neighborFinset x ∩ leafFinset T).card = ∑ v ∈ leafFinset T, if G.Adj v x then 1 else 0 := by
      intro x; rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext v; simp [SimpleGraph.mem_neighborFinset, adj_comm, and_comm]
    simp_rw [E, h1, h2]; exact Finset.sum_comm
  have hE_le_L : E ≤ (leafFinset T).card := by
    calc E = ∑ v ∈ leafFinset T, extDeg G T v := rfl
      _ ≤ ∑ _v ∈ leafFinset T, 1 := Finset.sum_le_sum (fun v hv => hno13 v hv)
      _ = (leafFinset T).card := by simp
  have hU_deg : ∀ x ∈ U, s - extDeg G T x ≤ (G.neighborFinset x ∩ leafFinset T).card := by
    intro x hxU
    have hxT : x ∉ T.verts := fun h => (Finset.mem_sdiff.mp hxU).2 (Set.mem_toFinset.mpr h)
    have hsub : G.neighborFinset x ⊆ (G.neighborFinset x ∩ leafFinset T) ∪ (G.neighborFinset x \ T.verts.toFinset) := by
      intro y hy; rw [Finset.mem_union]
      by_cases hyT : y ∈ T.verts
      · exact Or.inl (Finset.mem_inter.mpr ⟨hy, mem_leaf_of_adj_out hT hyT hxT ((G.mem_neighborFinset x y).mp hy).symm⟩)
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨hy, fun h => hyT (Set.mem_toFinset.mp h)⟩)
    have hle := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree] at hle
    have h2 := Finset.card_union_le (G.neighborFinset x ∩ leafFinset T) (G.neighborFinset x \ T.verts.toFinset)
    have hmx := hmin x hxT
    change G.degree x ≤ ((G.neighborFinset x ∩ leafFinset T) ∪ (G.neighborFinset x \ T.verts.toFinset)).card at hle
    unfold extDeg; omega
  have htier_eq : ∀ k : ℕ, 1 ≤ k → tierS G T k + E = k * (leafFinset T).card := by
    intro k hk; unfold tierS; rw [← Finset.sum_add_distrib]
    have hcongr : ∀ v ∈ leafFinset T, (k - min (extDeg G T v) k) + extDeg G T v = k := by
      intro v hv; have h1 := hno13 v hv; omega
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  have hS1_q : (tierS G T 1 : ℚ) = ((leafFinset T).card : ℚ) - (E : ℚ) := by
    have h := htier_eq 1 (by omega)
    have hq : ((tierS G T 1 + E : ℕ) : ℚ) = ((1 * (leafFinset T).card : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at hq; linarith
  have hS2_q : (tierS G T 2 : ℚ) = 2 * ((leafFinset T).card : ℚ) - (E : ℚ) := by
    have h := htier_eq 2 (by omega)
    have hq : ((tierS G T 2 + E : ℕ) : ℚ) = ((2 * (leafFinset T).card : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at hq; linarith
  have hS3_q : (tierS G T 3 : ℚ) = 3 * ((leafFinset T).card : ℚ) - (E : ℚ) := by
    have h := htier_eq 3 (by omega)
    have hq : ((tierS G T 3 + E : ℕ) : ℚ) = ((3 * (leafFinset T).card : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at hq; linarith
  have hU_card_le2 : U.card ≤ 2 := by
    have hsum_lb : U.card * (s - 1) ≤ E := by
      rw [hE_eq]
      calc U.card * (s - 1) = ∑ _x ∈ U, (s - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ U, (G.neighborFinset x ∩ leafFinset T).card :=
          Finset.sum_le_sum (fun x hx => le_trans (by have := hU_ext_le1 x hx; omega) (hU_deg x hx))
    by_contra hgt
    have h3 : 3 ≤ U.card := by omega
    have hmul : 3 * (s - 1) ≤ U.card * (s - 1) := Nat.mul_le_mul_right (s - 1) h3
    omega
  have hL_q : ((leafFinset T).card : ℚ) ≤ 2 * (s : ℚ) - 1 := by
    have hq : ((leafFinset T).card : ℚ) ≤ ((2 * s - 1 : ℕ) : ℚ) := by exact_mod_cast hL_le
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * s)] at hq; push_cast at hq; exact hq
  have hV_q : (Fintype.card V : ℚ) = (U.card : ℚ) + ((intFinset T).card : ℚ) + ((leafFinset T).card : ℚ) := by
    have : Fintype.card V = U.card + (intFinset T).card + (leafFinset T).card := by omega
    exact_mod_cast this
  unfold phi3 at hphi
  rw [hS1_q, hS2_q, hS3_q] at hphi
  have hU_cases : U.card = 0 ∨ U.card = 1 ∨ U.card = 2 := by omega
  rcases hU_cases with hU0 | hU1 | hU2
  · have huniv : T.verts.toFinset = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ]; omega)
    rw [if_pos huniv] at hphi
    have hE0 : (0 : ℚ) ≤ (E : ℚ) := Nat.cast_nonneg E
    have hU0q : (U.card : ℚ) = 0 := by exact_mod_cast hU0
    unfold nv3Bound
    refine le_trans ?_ (le_max_left _ _)
    have hL_coeff : (1 + W.al + (W.b1 + 2 * W.b2 + 3 * W.b3)) * ((leafFinset T).card : ℚ) ≤
        (1 + W.al + (W.b1 + 2 * W.b2 + 3 * W.b3)) * (2 * (s : ℚ) - 1) :=
      mul_le_mul_of_nonneg_left hL_q (by linarith [W.hal, W.hb1, W.hb2, W.hb3])
    have hE_nn : (0 : ℚ) ≤ (W.b1 + W.b2 + W.b3) * (E : ℚ) :=
      mul_nonneg (by linarith [W.hb1, W.hb2, W.hb3]) hE0
    linarith
  · obtain ⟨w, hUeq⟩ := Finset.card_eq_one.mp hU1
    have hw_ext0 : extDeg G T w = 0 := by
      unfold extDeg; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.mp hz
      have hzU : z ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz2⟩
      rw [hUeq, Finset.mem_singleton] at hzU; subst hzU
      exact G.loopless.irrefl z ((G.mem_neighborFinset z z).mp hz1)
    have hE_ge_s : s ≤ E := by
      rw [hE_eq, hUeq, Finset.sum_singleton]
      have := hU_deg w (by rw [hUeq]; exact Finset.mem_singleton_self w)
      omega
    have hEq_s : (s : ℚ) ≤ (E : ℚ) := by exact_mod_cast hE_ge_s
    have hif_nn : (0 : ℚ) ≤ (if T.verts.toFinset = Finset.univ then 2 * (W.b1 + 2 * W.b2 + 3 * W.b3) else 0) := by
      split_ifs <;> linarith [W.hb1, W.hb2, W.hb3]
    have hU1q : (U.card : ℚ) = 1 := by exact_mod_cast hU1
    unfold nv3Bound
    refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
    have hL_coeff : (1 + W.al + W.b1 + 2 * W.b2 + 3 * W.b3) * ((leafFinset T).card : ℚ) ≤
        (1 + W.al + W.b1 + 2 * W.b2 + 3 * W.b3) * (2 * (s : ℚ) - 1) :=
      mul_le_mul_of_nonneg_left hL_q (by linarith [W.hal, W.hb1, W.hb2, W.hb3])
    have hE_coeff : (W.b1 + W.b2 + W.b3) * (s : ℚ) ≤ (W.b1 + W.b2 + W.b3) * (E : ℚ) :=
      mul_le_mul_of_nonneg_left hEq_s (by linarith [W.hb1, W.hb2, W.hb3])
    linarith
  · have hE_ge : 2 * (s - 1) ≤ E := by
      rw [hE_eq]
      calc 2 * (s - 1) = ∑ _x ∈ U, (s - 1) := by rw [Finset.sum_const, hU2, smul_eq_mul]
        _ ≤ ∑ x ∈ U, (G.neighborFinset x ∩ leafFinset T).card :=
          Finset.sum_le_sum (fun x hx => le_trans (by have := hU_ext_le1 x hx; omega) (hU_deg x hx))
    have hEq_2s : 2 * ((s : ℚ) - 1) ≤ (E : ℚ) := by
      have hq : ((2 * (s - 1) : ℕ) : ℚ) ≤ (E : ℚ) := by exact_mod_cast hE_ge
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ s)] at hq; push_cast at hq; exact hq
    have hif_nn : (0 : ℚ) ≤ (if T.verts.toFinset = Finset.univ then 2 * (W.b1 + 2 * W.b2 + 3 * W.b3) else 0) := by
      split_ifs <;> linarith [W.hb1, W.hb2, W.hb3]
    have hU2q : (U.card : ℚ) = 2 := by exact_mod_cast hU2
    unfold nv3Bound
    refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
    have hL_coeff : (1 + W.al + W.b1 + 2 * W.b2 + 3 * W.b3) * ((leafFinset T).card : ℚ) ≤
        (1 + W.al + W.b1 + 2 * W.b2 + 3 * W.b3) * (2 * (s : ℚ) - 1) :=
      mul_le_mul_of_nonneg_left hL_q (by linarith [W.hal, W.hb1, W.hb2, W.hb3])
    have hE_coeff : (W.b1 + W.b2 + W.b3) * (2 * ((s : ℚ) - 1)) ≤ (W.b1 + W.b2 + W.b3) * (E : ℚ) :=
      mul_le_mul_of_nonneg_left hEq_2s (by linarith [W.hb1, W.hb2, W.hb3])
    linarith

/-- **3-Tier Dead-Leaf Core (arbitrary root `v₀`)**:
If `deg(v₀) ≥ s ≥ 9`, every vertex outside `{v₀} ∪ N(v₀)` has degree `≥ s`, and `nv3Bound s W < |V|`,
then `2s ≤ Ls G`. Works simultaneously for `δ(G) ≥ s` and `δ(G) < s` (rooting at a neighbor of `z`)! -/
theorem deadLeaf3_ls_ge_two_s_of_root (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {s : ℕ} (hs : 9 ≤ s) (v₀ : V) (hv₀ : s ≤ G.degree v₀)
    (hmin_out : ∀ v : V, v ≠ v₀ → ¬ G.Adj v₀ v → s ≤ G.degree v)
    (W : DL3Weights s) (hcard : nv3Bound s W < (Fintype.card V : ℚ)) :
    (2 * s : ℝ) ≤ Ls G := by
  by_contra hlt
  push Not at hlt
  have hleaf_lt : ∀ T : Subgraph G, IsTree T.coe → (leafFinset T).card ≤ 2 * s - 1 := by
    intro T hT
    have hle : ((leafFinset T).card : ℝ) ≤ Ls G := ls_ge_leaves_of_subtree G hG T hT
    have hnat : (leafFinset T).card < 2 * s := by
      exact_mod_cast (lt_of_le_of_lt hle hlt)
    omega
  obtain ⟨T₀, hT₀, ⟨hv₀_in, hN₀_in⟩, hint₀, hleaf₀, hphi₀⟩ :=
    initStar_isGoodTree (G := G) (v₀ := v₀) (by omega) (al := W.al) W.hb1 W.hb2 W.hb3
  have hdeg₀_le : G.degree v₀ ≤ 2 * s - 1 := hleaf₀ ▸ hleaf_lt T₀ hT₀.isTree
  have hT₀_ne_univ : T₀.verts.toFinset ≠ Finset.univ := by
    intro huniv
    have hcard_T₀ : T₀.verts.toFinset.card = Fintype.card V := by rw [huniv, Finset.card_univ]
    have hIL₀ := card_int_add_leaf T₀
    have hV_le : Fintype.card V ≤ 2 * s := by omega
    have hnv_ge : (2 * (s : ℚ)) ≤ nv3Bound s W := by
      unfold nv3Bound
      refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
      have hs9 : (9 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs
      have hal := W.hal; have hb1 := W.hb1; have hb2 := W.hb2; have hb3 := W.hb3
      nlinarith
    have hV_q : (Fintype.card V : ℚ) ≤ 2 * (s : ℚ) := by exact_mod_cast hV_le
    linarith
  have hinv₀ : phi3 G W.al W.b1 W.b2 W.b3 T₀ +
      (if T₀.verts.toFinset = Finset.univ then 2 * (W.b1 + 2 * W.b2 + 3 * W.b3) else 0) ≤
      1 - W.al * (s : ℚ) := by
    rw [if_neg hT₀_ne_univ, add_zero]
    have hs_le : (s : ℚ) ≤ (G.degree v₀ : ℚ) := by exact_mod_cast hv₀
    have hmul := mul_le_mul_of_nonneg_left hs_le W.hal
    linarith
  have hmin_of_sub : ∀ T : Subgraph G, T₀.verts ⊆ T.verts →
      ∀ v : V, v ∉ T.verts → s ≤ G.degree v := by
    intro T hsub v hvT
    exact hmin_out v (fun heq => hvT (hsub (heq ▸ hv₀_in))) (fun hadj => hvT (hsub (hN₀_in v hadj)))
  have hrun : ∀ k : ℕ, ∀ T : Subgraph G, IsGoodTree G T → T₀.verts ⊆ T.verts →
      Fintype.card V - T.verts.toFinset.card ≤ k →
      phi3 G W.al W.b1 W.b2 W.b3 T +
        (if T.verts.toFinset = Finset.univ then 2 * (W.b1 + 2 * W.b2 + 3 * W.b3) else 0) ≤
        1 - W.al * (s : ℚ) →
      False := by
    intro k
    induction k with
    | zero =>
      intro T hT hsub hk hinv
      have huniv : T.verts.toFinset = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ]; omega)
      have hterm := deadLeaf3_terminal hG hs (hmin_of_sub T hsub) W hT hinv (hleaf_lt T hT.isTree)
        (fun u _ => by rw [extDeg, huniv, Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _), Finset.card_empty]; omega)
        (fun _ _ w _ hw => False.elim (hw (Set.mem_toFinset.mp (huniv ▸ Finset.mem_univ w))))
        (fun _ _ w _ _ hw _ _ => False.elim (hw (Set.mem_toFinset.mp (huniv ▸ Finset.mem_univ w))))
      linarith
    | succ k ih =>
      intro T hT hsub hk hinv
      by_cases hmove : (∃ u ∈ leafFinset T, 2 ≤ extDeg G T u) ∨
        (∃ u ∈ leafFinset T, ∃ w : V, G.Adj u w ∧ w ∉ T.verts ∧ 2 ≤ extDeg G T w) ∨
        (∃ u ∈ leafFinset T, ∃ w y : V, G.Adj u w ∧ w ∉ T.verts ∧ G.Adj w y ∧ y ∉ T.verts ∧
          2 ≤ (G.neighborFinset y \ T.verts.toFinset).card)
      · obtain ⟨T', hT', hsub', hlt_card, hstep⟩ := deadLeaf3_step hs (hmin_of_sub T hsub) W hT hmove
        have hT_ne : T.verts.toFinset ≠ Finset.univ := by
          intro hu; have hle : T'.verts.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
          rw [hu, Finset.card_univ] at hlt_card; omega
        rw [if_neg hT_ne, add_zero] at hinv
        exact ih T' hT' (hsub.trans hsub') (by omega) (hstep.trans hinv)
      · push Not at hmove
        obtain ⟨hno13, hno4, hno5⟩ := hmove
        have hterm := deadLeaf3_terminal hG hs (hmin_of_sub T hsub) W hT hinv (hleaf_lt T hT.isTree)
          (fun u hu => Nat.lt_succ_iff.mp (hno13 u hu))
          (fun u hu w huw hw => Nat.lt_succ_iff.mp (hno4 u hu w huw hw))
          (fun u hu w y huw hw hwy hy => Nat.lt_succ_iff.mp (hno5 u hu w y huw hw hwy hy))
        linarith
  exact hrun (Fintype.card V) T₀ hT₀ (Set.Subset.refl _) (Nat.sub_le _ _) hinv₀

/-- **3-Tier Dead-Leaf Master Theorem (general weights `W : DL3Weights s`)**:
For any connected graph `G` with `δ(G) ≥ s ≥ 9`, if `nv3Bound s W < |V|`, then `2s ≤ Ls G`. -/
theorem deadLeaf3_ls_ge_two_s_of_weights [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {s : ℕ} (hs : 9 ≤ s) (hmin : ∀ v : V, s ≤ G.degree v)
    (W : DL3Weights s) (hcard : nv3Bound s W < (Fintype.card V : ℚ)) :
    (2 * s : ℝ) ≤ Ls G :=
  deadLeaf3_ls_ge_two_s_of_root G hG hs (Classical.arbitrary V) (hmin _) (fun v _ _ => hmin v) W hcard

/-- **3-Tier Dead-Leaf Master Theorem (explicit `point3` weights, ALL `s ≥ 9`)**:
If `G` is connected with `δ(G) ≥ s ≥ 9` and `nv3Bound s (point3Weights s hs) < |V|`,
then `2s ≤ Ls G`. -/
theorem deadLeaf3_ls_ge_two_s [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {s : ℕ} (hs : 9 ≤ s) (hmin : ∀ v : V, s ≤ G.degree v)
    (hcard : nv3Bound s (point3Weights s hs) < (Fintype.card V : ℚ)) :
    (2 * s : ℝ) ≤ Ls G :=
  deadLeaf3_ls_ge_two_s_of_weights G hG hs hmin (point3Weights s hs) hcard

/-- **3-Tier Dead-Leaf Master Theorem for `δ(G) < s` (`∀ v ≠ z, s ≤ G.degree v`, ZERO PENALTY!)**:
Starting the tree at a neighbor `v₀` of `z` puts `z ∈ T₀.verts ⊆ T.verts` at every step,
giving the EXACT same `nv3Bound s W` threshold as `δ(G) ≥ s`! -/
theorem deadLeaf3_ls_ge_two_s_delZ_of_weights [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {s : ℕ} (hs : 9 ≤ s) (z : V) (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (W : DL3Weights s) (hcard : nv3Bound s W < (Fintype.card V : ℚ)) :
    (2 * s : ℝ) ≤ Ls G := by
  obtain ⟨y, hyz⟩ := exists_ne z
  obtain ⟨p⟩ := hG z y
  have hex_adj : ∃ v₀ : V, G.Adj v₀ z := by
    cases p with
    | nil => exact absurd rfl hyz
    | @cons _ w _ hadj _ => exact ⟨w, hadj.symm⟩
  obtain ⟨v₀, hv₀z⟩ := hex_adj
  have hv₀_ne : v₀ ≠ z := fun h => G.loopless.irrefl z (h ▸ hv₀z)
  exact deadLeaf3_ls_ge_two_s_of_root G hG hs v₀ (hrest v₀ hv₀_ne)
    (fun v _ hnot => hrest v (fun heq => hnot (heq ▸ hv₀z))) W hcard

theorem deadLeaf3_ls_ge_two_s_delZ [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {s : ℕ} (hs : 9 ≤ s) (z : V) (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hcard : nv3Bound s (point3Weights s hs) < (Fintype.card V : ℚ)) :
    (2 * s : ℝ) ≤ Ls G :=
  deadLeaf3_ls_ge_two_s_delZ_of_weights G hG hs z hrest (point3Weights s hs) hcard

end WOWII190
