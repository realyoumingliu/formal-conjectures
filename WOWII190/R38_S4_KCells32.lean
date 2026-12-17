import WOWII190.R38_S4_KCells31

set_option maxHeartbeats 1000000

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Basic helpers for the `n = 12`, `|S| = 5` core (`hcontra`) -/

private lemma s4w32_Tcard (z : V) (S : Finset V) (hzS : z ∉ S) (hS5 : S.card = 5) :
    (S ∪ {z}).card = 6 := by
  rw [Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem hzS, hS5]

private lemma s4w32_Wcard (z : V) (S : Finset V) (hzS : z ∉ S) (hS5 : S.card = 5)
    (hr : Fintype.card V = 12) :
    (Finset.univ \ (S ∪ {z})).card = 6 := by
  classical
  have h2 : (Finset.univ \ (S ∪ {z})).card
      = (Finset.univ : Finset V).card - (S ∪ {z}).card := by
    rw [Finset.card_sdiff, Finset.inter_univ]
  rw [h2, Finset.card_univ, hr, s4w32_Tcard z S hzS hS5]

/-- `B_w = T \ M_w`. -/
private lemma s4w32_B_eq (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (S : Finset V) (w : V) :
    G.neighborFinset w ∩ (S ∪ {z}) = (S ∪ {z}) \ s4w30_M G z S w := by
  ext q
  simp only [s4w30_M, Finset.mem_sdiff, Finset.mem_inter]
  tauto

/-- `B_v ∪ B_w = T \ (M_v ∩ M_w)`. -/
private lemma s4w32_B_union (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (S : Finset V)
    (v w : V) :
    (G.neighborFinset v ∩ (S ∪ {z})) ∪ (G.neighborFinset w ∩ (S ∪ {z}))
      = (S ∪ {z}) \ (s4w30_M G z S v ∩ s4w30_M G z S w) := by
  rw [s4w32_B_eq G z S v, s4w32_B_eq G z S w]
  ext q
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  tauto

/-- `|M_w| + |B_w| = 6` for every `w`. -/
private lemma s4w32_M_card (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (S : Finset V)
    (hzS : z ∉ S) (hS5 : S.card = 5) (w : V) :
    (s4w30_M G z S w).card + (G.neighborFinset w ∩ (S ∪ {z})).card = 6 := by
  classical
  have hdisj : Disjoint (s4w30_M G z S w) (G.neighborFinset w ∩ (S ∪ {z})) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    exact (Finset.mem_sdiff.mp hq1).2 (Finset.mem_inter.mp hq2).1
  have hunion : s4w30_M G z S w ∪ (G.neighborFinset w ∩ (S ∪ {z})) = S ∪ {z} := by
    ext q
    simp only [s4w30_M, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact h.2
    · intro hq
      by_cases h : q ∈ G.neighborFinset w
      · exact Or.inr ⟨h, hq⟩
      · exact Or.inl ⟨hq, h⟩
  have hc := Finset.card_union_of_disjoint hdisj
  rw [hunion, s4w32_Tcard z S hzS hS5] at hc
  omega

/-- For `w ∈ W`: `|M_w| = 6 - deg w`. -/
private lemma s4w32_M_card_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) (hzS : z ∉ S) (hS5 : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12)
    (w : V) (hw : w ∈ Finset.univ \ (S ∪ {z})) :
    (s4w30_M G z S w).card = 6 - G.degree w := by
  have h1 := s4w32_M_card G z S hzS hS5 w
  have h2 := s4w30_k5_deg_eq_T G z S hzS hS5 f hf hno hr w hw
  omega

/-- For `t ∈ T`, `w ∈ W`: `t ∉ M_w ↔ t ~ w`. -/
private lemma s4w32_adj_iff_not_mem_M (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (S : Finset V) (t w : V) (ht : t ∈ S ∪ {z})
    (hw : w ∈ Finset.univ \ (S ∪ {z})) :
    G.Adj t w ↔ t ∉ s4w30_M G z S w := by
  constructor
  · intro h hmem
    exact (Finset.mem_sdiff.mp hmem).2 ((G.mem_neighborFinset w t).mpr h.symm)
  · intro hn
    have hmem : t ∈ G.neighborFinset w := by
      by_contra hcon
      exact hn (Finset.mem_sdiff.mpr ⟨ht, hcon⟩)
    exact (G.mem_neighborFinset w t).mp hmem |>.symm

/-- `w ∈ A_t ↔ t ~ w` for `w ∈ W`. -/
private lemma s4w32_mem_A_iff (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (S : Finset V)
    (t w : V) (hw : w ∈ Finset.univ \ (S ∪ {z})) :
    w ∈ s4w30_A G z S t ↔ G.Adj t w := by
  simp only [s4w30_A, Finset.mem_inter, G.mem_neighborFinset]
  constructor
  · intro h; exact h.1
  · intro h; exact ⟨h, hw⟩

/-- Double counting. -/
private lemma s4w32_dc (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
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

/-- **Incidence count**: `#{w ∈ W : t ∈ M_w} + d_t = 6` for `t ∈ T`. -/
private lemma s4w32_ct_eq (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (S : Finset V)
    (hzS : z ∉ S) (hS5 : S.card = 5) (hr : Fintype.card V = 12)
    (t : V) (ht : t ∈ S ∪ {z}) :
    (Finset.univ.filter (fun w => w ∈ Finset.univ \ (S ∪ {z}) ∧ t ∈ s4w30_M G z S w)).card
      + (G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z}))).card = 6 := by
  classical
  have hdisj : Disjoint
      (Finset.univ.filter (fun w => w ∈ Finset.univ \ (S ∪ {z}) ∧ t ∈ s4w30_M G z S w))
      (G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z}))) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have hqW : q ∈ Finset.univ \ (S ∪ {z}) := (Finset.mem_inter.mp hq2).2
    have hmem : t ∈ s4w30_M G z S q := (Finset.mem_filter.mp hq1).2.2
    have hadj : G.Adj t q := (G.mem_neighborFinset t q).mp (Finset.mem_inter.mp hq2).1
    exact (s4w32_adj_iff_not_mem_M G z S t q ht hqW).mp hadj hmem
  have hpart :
      (Finset.univ.filter (fun w => w ∈ Finset.univ \ (S ∪ {z}) ∧ t ∈ s4w30_M G z S w))
        ∪ (G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z})))
        = Finset.univ \ (S ∪ {z}) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hq, _⟩ | ⟨_, hq⟩)
      · exact hq
      · exact hq
    · intro hq
      by_cases h : t ∈ s4w30_M G z S q
      · exact Or.inl ⟨hq, h⟩
      · have hadj : G.Adj t q := (s4w32_adj_iff_not_mem_M G z S t q ht hq).mpr h
        exact Or.inr ⟨(G.mem_neighborFinset t q).mpr hadj, hq⟩
  have hc := Finset.card_union_of_disjoint hdisj
  rw [hpart, s4w32_Wcard z S hzS hS5 hr] at hc
  omega

/-- If six terms are `≥ 4` and sum to `24`, all are `4`. -/
private lemma s4w32_all_four (W : Finset V) (hW : W.card = 6) (f : V → ℕ)
    (h4 : ∀ w ∈ W, 4 ≤ f w) (hsum : ∑ w ∈ W, f w = 24) :
    ∀ w ∈ W, f w = 4 := by
  intro w hw
  have hsplit := Finset.add_sum_erase W f hw
  rw [hsum] at hsplit
  have hrest : 20 ≤ ∑ y ∈ W.erase w, f y := by
    calc 20 = 4 * (W.erase w).card := by
          rw [Finset.card_erase_of_mem hw, hW]
      _ = ∑ _y ∈ W.erase w, (4 : ℕ) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ W.erase w, f y :=
          Finset.sum_le_sum fun y hy => h4 y (Finset.mem_of_mem_erase hy)
  have := h4 w hw
  omega

/-- **Star contradiction**: for a big `s ∈ S` (`d_s = 5`), two distinct `W`-neighbours
whose `M`-sets are disjoint give `False`. -/
private lemma s4w32_star_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) (hzS : z ∉ S) (hS5 : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12)
    (hno3 : S4W19NoStar3 G)
    (s : V) (hs : s ∈ S)
    (hds : (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card = 5)
    (v w : V) (hv : v ∈ Finset.univ \ (S ∪ {z})) (hw : w ∈ Finset.univ \ (S ∪ {z}))
    (hsv : G.Adj s v) (hsw : G.Adj s w) (hvw : v ≠ w)
    (hdisj : s4w30_M G z S v ∩ s4w30_M G z S w = ∅) : False := by
  classical
  have hst := s4w30_k5_S_star G z S hzS hS5 f hf hno hr hno3 s hs v hv hsv w hw hsw hvw
  rw [hds] at hst
  have hsub : S ∪ {z} ⊆ (G.neighborFinset s ∩ (S ∪ {z}))
      ∪ (G.neighborFinset v ∩ (S ∪ {z})) ∪ (G.neighborFinset w ∩ (S ∪ {z})) := by
    intro q hq
    have h1 : q ∈ (G.neighborFinset v ∩ (S ∪ {z})) ∪ (G.neighborFinset w ∩ (S ∪ {z})) := by
      rw [s4w32_B_union G z S v w, hdisj, Finset.sdiff_empty]
      exact hq
    rcases Finset.mem_union.mp h1 with hb | hc
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hb)
    · exact Finset.mem_union_right _ hc
  have hcard : 6 ≤ ((G.neighborFinset s ∩ (S ∪ {z}))
      ∪ (G.neighborFinset v ∩ (S ∪ {z})) ∪ (G.neighborFinset w ∩ (S ∪ {z}))).card := by
    have h2 := Finset.card_le_card hsub
    rwa [s4w32_Tcard z S hzS hS5] at h2
  omega

/-- `N(w) ⊆ T` for `w ∈ W`. -/
private lemma s4w32_N_sub_T (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) (hzS : z ∉ S) (hS5 : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12)
    (w : V) (hw : w ∈ Finset.univ \ (S ∪ {z})) :
    G.neighborFinset w ⊆ S ∪ {z} := by
  classical
  have hdeg := s4w30_k5_deg_eq_T G z S hzS hS5 f hf hno hr w hw
  have hsub : G.neighborFinset w ∩ (S ∪ {z}) ⊆ G.neighborFinset w := Finset.inter_subset_left
  have hcard : (G.neighborFinset w ∩ (S ∪ {z})).card = (G.neighborFinset w).card := by
    rw [← hdeg, G.card_neighborFinset_eq_degree]
  have heq : G.neighborFinset w ∩ (S ∪ {z}) = G.neighborFinset w :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  intro q hq
  have h2 : q ∈ G.neighborFinset w ∩ (S ∪ {z}) := by rw [heq]; exact hq
  exact (Finset.mem_inter.mp h2).2

/-- If every term is `≤ B` and the sum equals `|s| * B`, all terms equal `B`. -/
private lemma s4w32_eq_of_sum_le (s : Finset V) (f : V → ℕ) (B : ℕ)
    (hle : ∀ x ∈ s, f x ≤ B) (hsum : ∑ x ∈ s, f x = s.card * B) :
    ∀ x ∈ s, f x = B := by
  intro x hx
  have hsplit := Finset.add_sum_erase s f hx
  rw [hsum] at hsplit
  have hrest : ∑ y ∈ s.erase x, f y ≤ (s.card - 1) * B := by
    calc ∑ y ∈ s.erase x, f y ≤ ∑ _y ∈ s.erase x, B :=
          Finset.sum_le_sum fun y hy => hle y (Finset.mem_of_mem_erase hy)
      _ = (s.erase x).card * B := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (s.card - 1) * B := by rw [Finset.card_erase_of_mem hx]
  have hxle := hle x hx
  have hcard : 1 ≤ s.card := Finset.card_pos.mpr ⟨x, hx⟩
  have hid : (s.card - 1) * B + B = s.card * B := by
    conv_rhs => rw [← Nat.sub_add_cancel hcard]
    rw [add_mul, one_mul]
  omega

/-- In the `d_z ≤ 1` situation (`Σ_S d_s ≥ 23`), there is a big `s ∉ M_{w0}`. -/
private lemma s4w32_exists_big_notin (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) (hzS : z ∉ S) (hS5 : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12)
    (hno3 : S4W19NoStar3 G)
    (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v) (hdz : G.degree z < 4)
    (hConn : G.Connected)
    (w0 : V) (hw0 : w0 ∈ Finset.univ \ (S ∪ {z}))
    (hge23 : 23 ≤ ∑ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card) :
    ∃ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card = 5 ∧
      s ∉ s4w30_M G z S w0 := by
  classical
  have hdle5 : ∀ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 5 :=
    fun s hs => s4w30_k5_d_le5 G z hrest hdz hConn S hzS hS5 f hf hno hr hno3 s hs
  have hMle2 : (s4w30_M G z S w0).card ≤ 2 := by
    have h1 := s4w32_M_card_eq G z S hzS hS5 f hf hno hr w0 hw0
    have h2 : 4 ≤ G.degree w0 := hrest w0 ((s4w28_Wmem z S w0).mp hw0).1
    omega
  by_contra hcon
  push_neg at hcon
  have hbound : ∀ s ∈ S,
      (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card
        ≤ (if s ∈ s4w30_M G z S w0 then 5 else 4) := by
    intro s hs
    split_ifs with hmem
    · exact hdle5 s hs
    · have hne : (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card ≠ 5 :=
        fun h => hmem (hcon s hs h)
      have := hdle5 s hs
      omega
  have hsum_le := Finset.sum_le_sum hbound
  have hbridge : ∀ s ∈ S, (if s ∈ s4w30_M G z S w0 then (5 : ℕ) else 4)
      = 4 + (if s ∈ s4w30_M G z S w0 then 1 else 0) := by
    intro s _; split_ifs <;> omega
  rw [Finset.sum_congr rfl hbridge, Finset.sum_add_distrib] at hsum_le
  have hsum4 : ∑ _s ∈ S, (4 : ℕ) = 20 := by
    rw [Finset.sum_const, smul_eq_mul, hS5]
  have hsumite : ∑ s ∈ S, (if s ∈ s4w30_M G z S w0 then (1 : ℕ) else 0)
      = (S.filter (fun s => s ∈ s4w30_M G z S w0)).card := by
    rw [Finset.card_filter]
  rw [hsum4, hsumite] at hsum_le
  have hfilt : (S.filter (fun s => s ∈ s4w30_M G z S w0)).card ≤ 2 := by
    have hsub : S.filter (fun s => s ∈ s4w30_M G z S w0) ⊆ s4w30_M G z S w0 := by
      intro q hq; exact (Finset.mem_filter.mp hq).2
    calc (S.filter (fun s => s ∈ s4w30_M G z S w0)).card
        ≤ (s4w30_M G z S w0).card := Finset.card_le_card hsub
      _ ≤ 2 := hMle2
  omega

/-- `W`-star consequence: if `x ≠ y ∈ S` are both adjacent to `w ∈ W`, `A_x ∪ A_y = W`
and `|N(w)| = 4`, then `B_x ∪ B_y ⊆ N(w)`. -/
private lemma s4w32_Wstar_sub (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) (hzS : z ∉ S) (hS5 : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12)
    (hno3 : S4W19NoStar3 G)
    (w : V) (hw : w ∈ Finset.univ \ (S ∪ {z}))
    (x y : V) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (hwx : G.Adj w x) (hwy : G.Adj w y)
    (hAeq : (G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z})))
        ∪ (G.neighborFinset y ∩ (Finset.univ \ (S ∪ {z})))
        = Finset.univ \ (S ∪ {z}))
    (hNw4 : (G.neighborFinset w).card = 4) :
    (G.neighborFinset x ∩ (S ∪ {z})) ∪ (G.neighborFinset y ∩ (S ∪ {z}))
      ⊆ G.neighborFinset w := by
  classical
  have hNwT := s4w32_N_sub_T G z S hzS hS5 f hf hno hr w hw
  have hst := s4w30_k5_W_star G z S w hw x y hx hy hxy hwx hwy hNwT hno3
  have hA6 : ((G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z})))
      ∪ (G.neighborFinset y ∩ (Finset.univ \ (S ∪ {z})))).card = 6 := by
    rw [hAeq, s4w32_Wcard z S hzS hS5 hr]
  have hle4 : (G.neighborFinset w ∪ (G.neighborFinset x ∩ (S ∪ {z}))
      ∪ (G.neighborFinset y ∩ (S ∪ {z}))).card ≤ 4 := by omega
  have hsub : G.neighborFinset w ⊆ G.neighborFinset w ∪ (G.neighborFinset x ∩ (S ∪ {z}))
      ∪ (G.neighborFinset y ∩ (S ∪ {z})) := fun q hq =>
    Finset.mem_union_left _ (Finset.mem_union_left _ hq)
  have heq : G.neighborFinset w = G.neighborFinset w ∪ (G.neighborFinset x ∩ (S ∪ {z}))
      ∪ (G.neighborFinset y ∩ (S ∪ {z})) := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hNw4]; exact hle4
  intro q hq
  rw [heq]
  rcases Finset.mem_union.mp hq with h | h
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
  · exact Finset.mem_union_right _ h


private lemma s4w32_A_to_W (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (S : Finset V)
    (a w : V) (hw : w ∈ s4w30_A G z S a) :
    w ∈ Finset.univ \ (S ∪ {z}) := by
  exact (Finset.mem_inter.mp hw).2

private lemma s4w32_A_to_adj (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (S : Finset V)
    (a w : V) (hw : w ∈ s4w30_A G z S a) :
    G.Adj a w := by
  exact (G.mem_neighborFinset a w).mp (Finset.mem_inter.mp hw).1

/-- Connectivity gives `deg z >= 1` at `n = 12`. -/
private lemma s4w32_degz_pos (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected)
    (z : V) (hr : Fintype.card V = 12) : 1 ≤ G.degree z := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : V, v ≠ z := by
    by_contra h
    push_neg at h
    have hsub : (Finset.univ : Finset V) ⊆ {z} := fun x _ => Finset.mem_singleton.mpr (h x)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_univ, hr, Finset.card_singleton] at hc
    omega
  obtain ⟨p⟩ := hConn z v
  cases p with
  | nil => exact (hv rfl).elim
  | @cons a0 b0 c0 hadj rest =>
      have hmem : b0 ∈ G.neighborFinset z := (G.mem_neighborFinset z b0).mpr hadj
      have hpos : 0 < (G.neighborFinset z).card := Finset.card_pos.mpr ⟨b0, hmem⟩
      rw [G.card_neighborFinset_eq_degree] at hpos
      omega

/-- The `n = 12`, `|S| = 5` core contradiction (`hcontra`), conditional on
connectivity (used only for `d_s <= 5` and `deg z >= 1`). -/
theorem s4w32_k5_core_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4)
    (S : Finset V) (hzS : z ∉ S) (hS5 : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12)
    (hno3 : S4W19NoStar3 G) : False := by
  classical
  let d : V → ℕ := fun t => (G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z}))).card
  have hT6 : (S ∪ {z}).card = 6 := s4w32_Tcard z S hzS hS5
  have hW6 : (Finset.univ \ (S ∪ {z})).card = 6 := s4w32_Wcard z S hzS hS5 hr
  have hzT : z ∈ S ∪ {z} := Finset.mem_union_right _ (Finset.mem_singleton_self z)
  have hdegW : ∀ w ∈ Finset.univ \ (S ∪ {z}), 4 ≤ G.degree w := by
    intro w hw; exact hrest w ((s4w28_Wmem z S w).mp hw).1
  have hMle2 : ∀ w ∈ Finset.univ \ (S ∪ {z}), (s4w30_M G z S w).card ≤ 2 := by
    intro w hw
    have h1 := s4w32_M_card_eq G z S hzS hS5 f hf hno hr w hw
    have h2 := hdegW w hw
    omega
  have hdle5 : ∀ s ∈ S, d s ≤ 5 :=
    fun s hs => s4w30_k5_d_le5 G z hrest hdz hConn S hzS hS5 f hf hno hr hno3 s hs
  obtain ⟨a, ha, hda⟩ := s4w30_k5_exists_big G z hrest hdz hConn S hzS hS5 f hf hno hr hno3
  have hAcard : (s4w30_A G z S a).card = 5 := hda
  have hdiff_card : ((Finset.univ \ (S ∪ {z})) \ s4w30_A G z S a).card = 1 := by
    have hAsub : s4w30_A G z S a ⊆ Finset.univ \ (S ∪ {z}) := Finset.inter_subset_right
    have h := Finset.card_sdiff_add_card_inter (Finset.univ \ (S ∪ {z})) (s4w30_A G z S a)
    rw [Finset.inter_eq_right.mpr hAsub, hW6, hAcard] at h
    omega
  obtain ⟨wst, hwsteq⟩ := Finset.card_eq_one.mp hdiff_card
  have hwstWdiff : wst ∈ (Finset.univ \ (S ∪ {z})) \ s4w30_A G z S a := by
    rw [hwsteq]; exact Finset.mem_singleton_self wst
  have hwstW : wst ∈ Finset.univ \ (S ∪ {z}) := (Finset.mem_sdiff.mp hwstWdiff).1
  have hwstnotA : wst ∉ s4w30_A G z S a := (Finset.mem_sdiff.mp hwstWdiff).2
  have hAmem : ∀ w ∈ Finset.univ \ (S ∪ {z}), (w ∈ s4w30_A G z S a ↔ w ≠ wst) := by
    intro w hw
    constructor
    · intro h hwe; rw [hwe] at h; exact hwstnotA h
    · intro hne
      by_contra hnotA
      have hmem : w ∈ (Finset.univ \ (S ∪ {z})) \ s4w30_A G z S a :=
        Finset.mem_sdiff.mpr ⟨hw, hnotA⟩
      rw [hwsteq] at hmem
      exact hne (Finset.mem_singleton.mp hmem)
  -- apply star or triangle to the five `M_w` (w in A_a)
  have hne_st : ∀ w ∈ s4w30_A G z S a, (s4w30_M G z S w).Nonempty := by
    intro w hw
    have hwW : w ∈ Finset.univ \ (S ∪ {z}) := s4w32_A_to_W G z S a w hw
    have hadj : G.Adj a w := s4w32_A_to_adj G z S a w hw
    have he := s4w30_k5_big_e_le5 G z S hzS hS5 f hf hno hr hno3 a ha hda w hwW hadj
    have hdeg := s4w30_k5_deg_eq_T G z S hzS hS5 f hf hno hr w hwW
    have hm := s4w32_M_card_eq G z S hzS hS5 f hf hno hr w hwW
    have hpos : 0 < (s4w30_M G z S w).card := by omega
    exact Finset.card_pos.mp hpos
  have hint_st : ∀ w ∈ s4w30_A G z S a, ∀ w' ∈ s4w30_A G z S a, w ≠ w' →
      (s4w30_M G z S w ∩ s4w30_M G z S w').Nonempty := by
    intro w hw w' hw' hne
    have hwW : w ∈ Finset.univ \ (S ∪ {z}) := s4w32_A_to_W G z S a w hw
    have hw'W : w' ∈ Finset.univ \ (S ∪ {z}) := s4w32_A_to_W G z S a w' hw'
    have hadj : G.Adj a w := s4w32_A_to_adj G z S a w hw
    have hadj' : G.Adj a w' := s4w32_A_to_adj G z S a w' hw'
    exact s4w30_k5_big_M_inter G z S hzS hS5 f hf hno hr hno3 a ha hda w hwW hadj
      w' hw'W hadj' hne
  rcases s4w31_star_or_tri (S ∪ {z}) (fun w => s4w30_M G z S w) (s4w30_A G z S a) hAcard
    (fun w _ => Finset.sdiff_subset)
    hne_st (fun w hw => hMle2 w (s4w32_A_to_W G z S a w hw)) hint_st with
    ⟨p, hpT, hpM⟩ | ⟨p, hpT, q, hqT, r, hrT, hpq, hpr, hqr, hsubtri⟩
  · -- ================= STAR BRANCH =================
    rcases Finset.mem_union.mp hpT with hpS | hpz
    · -- ---------- p in S ----------
      have hpa : p ≠ a := by
        intro hpaeq
        obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by rw [hAcard]; omega)
        have hw0T : a ∈ S ∪ {z} := Finset.mem_union_left _ ha
        have hw0W : w0 ∈ Finset.univ \ (S ∪ {z}) := s4w32_A_to_W G z S a w0 hw0
        have hadj : G.Adj a w0 := s4w32_A_to_adj G z S a w0 hw0
        have hnot : a ∉ s4w30_M G z S w0 := (s4w32_adj_iff_not_mem_M G z S a w0 hw0T hw0W).mp hadj
        exact hnot (hpaeq ▸ hpM w0 hw0)
      have hdp_le1 : d p ≤ 1 := by
        have hsub : G.neighborFinset p ∩ (Finset.univ \ (S ∪ {z})) ⊆ {wst} := by
          intro w hw
          have hwW : w ∈ Finset.univ \ (S ∪ {z}) := (Finset.mem_inter.mp hw).2
          have hadj : G.Adj p w := (G.mem_neighborFinset p w).mp (Finset.mem_inter.mp hw).1
          have hpT' : p ∈ S ∪ {z} := Finset.mem_union_left _ hpS
          have hnotM : p ∉ s4w30_M G z S w := (s4w32_adj_iff_not_mem_M G z S p w hpT' hwW).mp hadj
          have hwA : w ∉ s4w30_A G z S a := fun h => hnotM (hpM w h)
          by_contra hne
          have hmemW : w ≠ wst := fun h => hne (Finset.mem_singleton.mpr h)
          exact hwA ((hAmem w hwW).mpr hmemW)
        calc d p ≤ ({wst} : Finset V).card := Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton wst
      have hsum_ge : 24 ≤ ∑ t ∈ S ∪ {z}, d t := s4w30_k5_sum_ge G z hrest S hzS hS5 f hf hno hr
      have hsplitT : ∑ t ∈ S ∪ {z}, d t = (∑ s ∈ S, d s) + d z := by
        rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr hzS), Finset.sum_singleton]
      rw [hsplitT] at hsum_ge
      have hdzle3 : d z ≤ 3 := s4w30_k5_dz_le3 G z S hdz
      have hsplitp := Finset.add_sum_erase S d hpS
      have hcard_ep : (S.erase p).card = 4 := by
        rw [Finset.card_erase_of_mem hpS, hS5]
      have hrest_sum : ∑ s ∈ S.erase p, d s ≤ 20 := by
        have h1 : ∑ s ∈ S.erase p, d s ≤ ∑ _s ∈ S.erase p, (5 : ℕ) :=
          Finset.sum_le_sum fun s hs => hdle5 s (Finset.mem_of_mem_erase hs)
        have h2 : ∑ _s ∈ S.erase p, (5 : ℕ) = 20 := by
          rw [Finset.sum_const, smul_eq_mul, hcard_ep]
        omega
      have hdp1 : d p = 1 := by omega
      have hdz3 : d z = 3 := by omega
      have hrest_sum20 : ∑ s ∈ S.erase p, d s = 20 := by omega
      have hSsum : ∑ s ∈ S, d s = 21 := by omega
      have hd5 : ∀ s ∈ S.erase p, d s = 5 := by
        intro s hs
        refine s4w32_eq_of_sum_le (S.erase p) d 5 ?_ ?_ s hs
        · intro t ht; exact hdle5 t (Finset.mem_of_mem_erase ht)
        · rw [hrest_sum20, hcard_ep]
      -- all `e_w = 4`
      have hsumW : ∑ w ∈ Finset.univ \ (S ∪ {z}), (G.neighborFinset w ∩ (S ∪ {z})).card = 24 := by
        rw [s4w32_dc G (Finset.univ \ (S ∪ {z})) (S ∪ {z})]
        rw [hsplitT]
        omega
      have hwe : ∀ w ∈ Finset.univ \ (S ∪ {z}),
          (G.neighborFinset w ∩ (S ∪ {z})).card = 4 :=
        s4w32_all_four (Finset.univ \ (S ∪ {z})) hW6
          (fun w => (G.neighborFinset w ∩ (S ∪ {z})).card)
          (fun w hw => by
            have hd := s4w30_k5_deg_eq_T G z S hzS hS5 f hf hno hr w hw
            have h2 := hdegW w hw
            omega) hsumW
      have hM2 : ∀ w ∈ Finset.univ \ (S ∪ {z}), (s4w30_M G z S w).card = 2 := by
        intro w hw
        have h1 := s4w32_M_card_eq G z S hzS hS5 f hf hno hr w hw
        have h2 := hwe w hw
        have h3 := s4w30_k5_deg_eq_T G z S hzS hS5 f hf hno hr w hw
        omega
      -- p not in M_{wst}
      have hpT' : p ∈ S ∪ {z} := Finset.mem_union_left _ hpS
      have hFeq : Finset.univ.filter (fun w => w ∈ Finset.univ \ (S ∪ {z}) ∧ p ∈ s4w30_M G z S w)
          = s4w30_A G z S a := by
        have hct : (Finset.univ.filter (fun w => w ∈ Finset.univ \ (S ∪ {z}) ∧ p ∈ s4w30_M G z S w)).card + d p = 6 :=
          s4w32_ct_eq G z S hzS hS5 hr p hpT'
        have hsubF : s4w30_A G z S a ⊆
            Finset.univ.filter (fun w => w ∈ Finset.univ \ (S ∪ {z}) ∧ p ∈ s4w30_M G z S w) := by
          intro w hw
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ w, s4w32_A_to_W G z S a w hw, hpM w hw⟩
        have hcardF : (Finset.univ.filter (fun w => w ∈ Finset.univ \ (S ∪ {z}) ∧ p ∈ s4w30_M G z S w)).card = 5 := by omega
        exact (Finset.eq_of_subset_of_card_le hsubF (by rw [hcardF, hAcard])).symm
      have hp_notM : p ∉ s4w30_M G z S wst := by
        intro hmem
        have h1 : wst ∈ Finset.univ.filter (fun w => w ∈ Finset.univ \ (S ∪ {z}) ∧ p ∈ s4w30_M G z S w) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ wst, hwstW, hmem⟩
        rw [hFeq] at h1
        exact hwstnotA h1
      -- at least two bigs not in M_{wst}
      have hB'card : 2 ≤ ((S.erase p) \ s4w30_M G z S wst).card := by
        have h := Finset.card_sdiff_add_card_inter (S.erase p) (s4w30_M G z S wst)
        rw [hcard_ep] at h
        have hinter : ((S.erase p) ∩ s4w30_M G z S wst).card ≤ 2 :=
          le_trans (Finset.card_le_card Finset.inter_subset_right) (le_of_eq (hM2 wst hwstW))
        omega
      obtain ⟨b, hbB, b', hb'B, hbb'⟩ :
          ∃ b ∈ (S.erase p) \ s4w30_M G z S wst, ∃ b' ∈ (S.erase p) \ s4w30_M G z S wst, b ≠ b' := by
        have hpos : 1 < ((S.erase p) \ s4w30_M G z S wst).card := by omega
        exact Finset.one_lt_card.mp hpos
      have hbS : b ∈ S := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hbB).1
      have hbp : b ≠ p := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hbB).1).1
      have hb_notM : b ∉ s4w30_M G z S wst := (Finset.mem_sdiff.mp hbB).2
      have hb'S : b' ∈ S := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hb'B).1
      have hb'p : b' ≠ p := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hb'B).1).1
      have hb'_notM : b' ∉ s4w30_M G z S wst := (Finset.mem_sdiff.mp hb'B).2
      have hbT : b ∈ S ∪ {z} := Finset.mem_union_left _ hbS
      have hb'T : b' ∈ S ∪ {z} := Finset.mem_union_left _ hb'S
      -- the unique `M`-witness of b'
      have hctb' : (Finset.univ.filter (fun w => w ∈ Finset.univ \ (S ∪ {z}) ∧ b' ∈ s4w30_M G z S w)).card + d b' = 6 :=
        s4w32_ct_eq G z S hzS hS5 hr b' hb'T
      have hdb'5 : d b' = 5 := hd5 b' (Finset.mem_sdiff.mp hb'B).1
      have hFb'card : (Finset.univ.filter (fun w => w ∈ Finset.univ \ (S ∪ {z}) ∧ b' ∈ s4w30_M G z S w)).card = 1 := by omega
      obtain ⟨w', hw'F⟩ := Finset.card_pos.mp (by rw [hFb'card]; norm_num)
      have hw'W : w' ∈ Finset.univ \ (S ∪ {z}) := (Finset.mem_filter.mp hw'F).2.1
      have hb'M : b' ∈ s4w30_M G z S w' := (Finset.mem_filter.mp hw'F).2.2
      have hw'ne : w' ≠ wst := by rintro rfl; exact hb'_notM hb'M
      have hw'A : w' ∈ s4w30_A G z S a := (hAmem w' hw'W).mpr hw'ne
      have hpMw' : p ∈ s4w30_M G z S w' := hpM w' hw'A
      have hpb' : p ≠ b' := Ne.symm hb'p
      have hMw'eq : s4w30_M G z S w' = {p, b'} := by
        have hsub2 : ({p, b'} : Finset V) ⊆ s4w30_M G z S w' := by
          intro q hq
          rcases Finset.mem_insert.mp hq with h | h
          · rw [h]; exact hpMw'
          · rw [Finset.mem_singleton.mp h]; exact hb'M
        have hc2 : ({p, b'} : Finset V).card = 2 := Finset.card_pair hpb'
        have h := Finset.eq_of_subset_of_card_le hsub2 (by rw [hc2, hM2 w' hw'W])
        exact h.symm
      have hdisj : ¬ (s4w30_M G z S wst ∩ s4w30_M G z S w').Nonempty := by
        rintro ⟨q, hq⟩
        have hq1 := (Finset.mem_inter.mp hq).1
        have hq2 := (Finset.mem_inter.mp hq).2
        rw [hMw'eq] at hq2
        rcases Finset.mem_insert.mp hq2 with h | h
        · rw [h] at hq1; exact hp_notM hq1
        · rw [Finset.mem_singleton.mp h] at hq1; exact hb'_notM hq1
      have hadj_bwst : G.Adj b wst := (s4w32_adj_iff_not_mem_M G z S b wst hbT hwstW).mpr hb_notM
      have hb_notM' : b ∉ s4w30_M G z S w' := by
        rw [hMw'eq]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hbp, hbb'⟩
      have hadj_bw' : G.Adj b w' := (s4w32_adj_iff_not_mem_M G z S b w' hbT hw'W).mpr hb_notM'
      have hw'ne' : wst ≠ w' := Ne.symm hw'ne
      exact s4w32_star_contra G z S hzS hS5 f hf hno hr hno3 b hbS
        (hd5 b (Finset.mem_sdiff.mp hbB).1) wst w' hwstW hw'W hadj_bwst hadj_bw' hw'ne'
        (Finset.not_nonempty_iff_eq_empty.mp hdisj)
    · -- ---------- p = z ----------
      have hpz' : p = z := Finset.mem_singleton.mp hpz
      subst p
      have hZsub : G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z})) ⊆ {wst} := by
        intro w hw
        have hwW : w ∈ Finset.univ \ (S ∪ {z}) := (Finset.mem_inter.mp hw).2
        have hadj : G.Adj z w := (G.mem_neighborFinset z w).mp (Finset.mem_inter.mp hw).1
        have hnotM : z ∉ s4w30_M G z S w := (s4w32_adj_iff_not_mem_M G z S z w hzT hwW).mp hadj
        have hwA : w ∉ s4w30_A G z S a := fun h => hnotM (hpM w h)
        by_contra hne
        have hmemW : w ≠ wst := fun h => hne (Finset.mem_singleton.mpr h)
        exact hwA ((hAmem w hwW).mpr hmemW)
      have hZle1 : d z ≤ 1 := by
        calc d z ≤ ({wst} : Finset V).card := Finset.card_le_card hZsub
          _ = 1 := Finset.card_singleton wst
      have hZcase : d z = 0 ∨ d z = 1 := by omega
      rcases hZcase with hZ0 | hZ1
      · -- ---------- d_z = 0 ----------
        have hZ0' : (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card = 0 := hZ0
        have hzM : ∀ w ∈ Finset.univ \ (S ∪ {z}), z ∈ s4w30_M G z S w := by
          intro w hw
          have hnz : w ∉ G.neighborFinset z := by
            intro h
            have hmem : w ∈ G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z})) :=
              Finset.mem_inter.mpr ⟨h, hw⟩
            have hpos : 0 < (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card :=
              Finset.card_pos.mpr ⟨w, hmem⟩
            omega
          have hnotadj : ¬ G.Adj z w := fun h => hnz ((G.mem_neighborFinset z w).mpr h)
          have hzn : z ∉ G.neighborFinset w := by
            intro h
            exact hnotadj ((G.mem_neighborFinset w z).mp h).symm
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_singleton_self z), hzn⟩
        have haMstar : a ∈ s4w30_M G z S wst := by
          by_contra h
          have hadj : G.Adj a wst := (s4w32_adj_iff_not_mem_M G z S a wst (Finset.mem_union_left _ ha) hwstW).mpr h
          exact hwstnotA ((s4w32_mem_A_iff G z S a wst hwstW).mpr hadj)
        have haz : a ≠ z := fun h => hzS (h ▸ ha)
        have hMstareq : s4w30_M G z S wst = {a, z} := by
          have hsub2 : ({a, z} : Finset V) ⊆ s4w30_M G z S wst := by
            intro q hq
            rcases Finset.mem_insert.mp hq with h | h
            · rw [h]; exact haMstar
            · rw [Finset.mem_singleton.mp h]; exact hzM wst hwstW
          have hc2 : ({a, z} : Finset V).card = 2 := Finset.card_pair haz
          have hge2 : 2 ≤ (s4w30_M G z S wst).card := by
            have hcl := Finset.card_le_card hsub2
            rwa [hc2] at hcl
          have hle2 := hMle2 wst hwstW
          have hMc : (s4w30_M G z S wst).card = 2 := by omega
          exact (Finset.eq_of_subset_of_card_le hsub2 (by rw [hc2, hMc])).symm
        have hNwsteq : G.neighborFinset wst = (S ∪ {z}) \ s4w30_M G z S wst := by
          have hN := s4w32_N_sub_T G z S hzS hS5 f hf hno hr wst hwstW
          rw [← Finset.inter_eq_left.mpr hN]
          exact s4w32_B_eq G z S wst
        have hNwst4 : (G.neighborFinset wst).card = 4 := by
          rw [hNwsteq]
          have h := Finset.card_sdiff_add_card_inter (S ∪ {z}) (s4w30_M G z S wst)
          have hinter : (S ∪ {z}) ∩ s4w30_M G z S wst = s4w30_M G z S wst :=
            Finset.inter_eq_right.mpr (fun q hq => (Finset.mem_sdiff.mp hq).1)
          rw [hinter, hT6] at h
          have hMc : (s4w30_M G z S wst).card = 2 := by
            rw [hMstareq]; exact Finset.card_pair haz
          omega
        -- all x in S \ {a} are non-adjacent to z
        have hNo_a_z : ∀ x ∈ S, x ≠ a → ¬ G.Adj x z := by
          intro x hx hxa2 hadj_xz
          obtain ⟨y, hy, hyx⟩ : ∃ y ∈ S.erase a, y ≠ x := by
            by_contra hcon
            push_neg at hcon
            have hsub : S.erase a ⊆ {x} := fun q hq =>
              Finset.mem_singleton.mpr (hcon q hq)
            have := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem ha, hS5, Finset.card_singleton] at this
            omega
          have hyS : y ∈ S := Finset.mem_of_mem_erase hy
          have hya2 : y ≠ a := (Finset.mem_erase.mp hy).1
          have hx_ne_z : x ≠ z := fun h => hzS (h ▸ hx)
          have hy_ne_z : y ≠ z := fun h => hzS (h ▸ hyS)
          have hx_notM : x ∉ s4w30_M G z S wst := by
            rw [hMstareq]
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hxa2, hx_ne_z⟩
          have hy_notM : y ∉ s4w30_M G z S wst := by
            rw [hMstareq]
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hya2, hy_ne_z⟩
          have hadj_wx : G.Adj wst x :=
            ((s4w32_adj_iff_not_mem_M G z S x wst (Finset.mem_union_left _ hx) hwstW).mpr hx_notM).symm
          have hadj_wy : G.Adj wst y :=
            ((s4w32_adj_iff_not_mem_M G z S y wst (Finset.mem_union_left _ hyS) hwstW).mpr hy_notM).symm
          have hAeq : (G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z})))
              ∪ (G.neighborFinset y ∩ (Finset.univ \ (S ∪ {z})))
              = Finset.univ \ (S ∪ {z}) := by
            apply Finset.Subset.antisymm
            · intro q hq
              rcases Finset.mem_union.mp hq with h | h
              · exact (Finset.mem_inter.mp h).2
              · exact (Finset.mem_inter.mp h).2
            · intro w hw
              by_contra hcon
              have hxw : w ∉ G.neighborFinset x := fun h =>
                hcon (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, hw⟩))
              have hyw : w ∉ G.neighborFinset y := fun h =>
                hcon (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, hw⟩))
              have hxT : x ∈ S ∪ {z} := Finset.mem_union_left _ hx
              have hyT : y ∈ S ∪ {z} := Finset.mem_union_left _ hyS
              have hxM : x ∈ s4w30_M G z S w := by
                refine Finset.mem_sdiff.mpr ⟨hxT, ?_⟩
                intro hxNw
                exact hxw ((G.mem_neighborFinset x w).mpr ((G.mem_neighborFinset w x).mp hxNw).symm)
              have hyM : y ∈ s4w30_M G z S w := by
                refine Finset.mem_sdiff.mpr ⟨hyT, ?_⟩
                intro hyNw
                exact hyw ((G.mem_neighborFinset y w).mpr ((G.mem_neighborFinset w y).mp hyNw).symm)
              have hzMw := hzM w hw
              have hsub2 : ({x, y} : Finset V) ⊆ (s4w30_M G z S w).erase z := by
                intro q hq
                rcases Finset.mem_insert.mp hq with h | h
                · rw [h]; exact Finset.mem_erase.mpr ⟨hx_ne_z, hxM⟩
                · rw [Finset.mem_singleton.mp h]; exact Finset.mem_erase.mpr ⟨hy_ne_z, hyM⟩
              have h2 : 2 ≤ ((s4w30_M G z S w).erase z).card := by
                have hcl := Finset.card_le_card hsub2
                rwa [Finset.card_pair (show x ≠ y from fun h => hyx h.symm)] at hcl
              have hce := Finset.card_erase_of_mem hzMw
              have hle := hMle2 w hw
              omega
          have hBsub := s4w32_Wstar_sub G z S hzS hS5 f hf hno hr hno3 wst hwstW x y hx hyS
            (show x ≠ y from fun h => hyx h.symm) hadj_wx hadj_wy hAeq hNwst4
          have hz_notNw : z ∉ G.neighborFinset wst := by
            intro h
            have hadj : G.Adj wst z := (G.mem_neighborFinset wst z).mp h
            have hzMstar : z ∈ s4w30_M G z S wst := hzM wst hwstW
            exact ((s4w32_adj_iff_not_mem_M G z S z wst hzT hwstW).mp hadj.symm) hzMstar
          have hz_notNx : z ∉ G.neighborFinset x := by
            intro h
            have hzB : z ∈ (G.neighborFinset x ∩ (S ∪ {z}))
                ∪ (G.neighborFinset y ∩ (S ∪ {z})) :=
              Finset.mem_union_left _
                (Finset.mem_inter.mpr ⟨h, Finset.mem_union_right _ (Finset.mem_singleton_self z)⟩)
            exact hz_notNw (hBsub hzB)
          exact hz_notNx ((G.mem_neighborFinset x z).mpr hadj_xz)
        -- a is non-adjacent to z
        have ha_not_z : ¬ G.Adj a z := by
          have hexist : ∃ v ∈ s4w30_A G z S a, ∃ v' ∈ s4w30_A G z S a,
              v ≠ v' ∧ s4w30_M G z S v ∩ s4w30_M G z S v' = {z} := by
            by_contra hcon
            push_neg at hcon
            have hAtoM : ∀ v ∈ s4w30_A G z S a, z ∈ s4w30_M G z S v :=
              fun v hv => hzM v (s4w32_A_to_W G z S a v hv)
            have hAnota : ∀ v ∈ s4w30_A G z S a, a ∉ s4w30_M G z S v := by
              intro v hv
              have hadj := s4w32_A_to_adj G z S a v hv
              exact (s4w32_adj_iff_not_mem_M G z S a v (Finset.mem_union_left _ ha)
                (s4w32_A_to_W G z S a v hv)).mp hadj
            by_cases hsing : ∃ v ∈ s4w30_A G z S a, (s4w30_M G z S v).card = 1
            · obtain ⟨v, hv, hvc⟩ := hsing
              have hMvz : s4w30_M G z S v = {z} := by
                obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hvc
                have hz_in : z ∈ s4w30_M G z S v := hAtoM v hv
                rw [ht] at hz_in
                have hzt : z = t := Finset.mem_singleton.mp hz_in
                rw [ht, ← hzt]
              have hv'ex : ∃ v' ∈ s4w30_A G z S a, v' ≠ v := by
                by_contra hcon2
                push_neg at hcon2
                have hsub : s4w30_A G z S a ⊆ {v} := fun q hq =>
                  Finset.mem_singleton.mpr (hcon2 q hq)
                have hcl := Finset.card_le_card hsub
                rw [hAcard, Finset.card_singleton] at hcl
                omega
              obtain ⟨v', hv', hvv'⟩ := hv'ex
              have hinter : s4w30_M G z S v ∩ s4w30_M G z S v' = {z} := by
                rw [hMvz]
                apply Finset.Subset.antisymm
                · intro q hq
                  rw [Finset.mem_singleton]
                  exact Finset.mem_singleton.mp (Finset.mem_inter.mp hq).1
                · intro q hq
                  rw [Finset.mem_singleton] at hq
                  rw [hq]
                  exact Finset.mem_inter.mpr ⟨Finset.mem_singleton_self z, hAtoM v' hv'⟩
              exact hcon v hv v' hv' (Ne.symm hvv') hinter
            · push_neg at hsing
              have hMv2 : ∀ v ∈ s4w30_A G z S a, (s4w30_M G z S v).card = 2 := by
                intro v hv
                have hle := hMle2 v (s4w32_A_to_W G z S a v hv)
                have hne1 := hsing v hv
                have hpos := Finset.card_pos.mpr ⟨z, hAtoM v hv⟩
                omega
              obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by rw [hAcard]; omega)
              have hall : ∀ v ∈ s4w30_A G z S a, s4w30_M G z S v = s4w30_M G z S v0 := by
                intro v hv
                by_cases hv0' : v = v0
                · rw [hv0']
                · have hz_in : z ∈ s4w30_M G z S v ∩ s4w30_M G z S v0 :=
                    Finset.mem_inter.mpr ⟨hAtoM v hv, hAtoM v0 hv0⟩
                  have hne_int : s4w30_M G z S v ∩ s4w30_M G z S v0 ≠ {z} :=
                    hcon v hv v0 hv0 hv0'
                  have hcard2 : (s4w30_M G z S v ∩ s4w30_M G z S v0).card = 2 := by
                    by_contra hcard2
                    have hc1 : (s4w30_M G z S v ∩ s4w30_M G z S v0).card = 1 := by
                      have hpos := Finset.card_pos.mpr ⟨z, hz_in⟩
                      have hle := Finset.card_le_card
                        (Finset.inter_subset_left : s4w30_M G z S v ∩ s4w30_M G z S v0 ⊆ s4w30_M G z S v)
                      rw [hMv2 v hv] at hle
                      omega
                    obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hc1
                    have hzt : z = t := by
                      have : z ∈ ({t} : Finset V) := by rw [← ht]; exact hz_in
                      exact Finset.mem_singleton.mp this
                    exact hne_int (by rw [ht, ← hzt])
                  have heq1 : s4w30_M G z S v ⊆ s4w30_M G z S v0 := by
                    have hsubeq : s4w30_M G z S v = s4w30_M G z S v ∩ s4w30_M G z S v0 := by
                      have h := Finset.eq_of_subset_of_card_le
                        (Finset.inter_subset_left : s4w30_M G z S v ∩ s4w30_M G z S v0 ⊆ s4w30_M G z S v)
                        (by rw [hcard2, hMv2 v hv])
                      exact h.symm
                    intro q hq
                    have hq2 : q ∈ s4w30_M G z S v ∩ s4w30_M G z S v0 := by rw [← hsubeq]; exact hq
                    exact (Finset.mem_inter.mp hq2).2
                  exact Finset.eq_of_subset_of_card_le heq1 (by rw [hMv2 v0 hv0, hMv2 v hv])
              obtain ⟨t1, t2, ht12, hMv0eq⟩ := Finset.card_eq_two.mp (hMv2 v0 hv0)
              have hzcase : z = t1 ∨ z = t2 := by
                have hz2 : z ∈ s4w30_M G z S v0 := hAtoM v0 hv0
                rw [hMv0eq] at hz2
                rcases Finset.mem_insert.mp hz2 with h | h
                · exact Or.inl h
                · exact Or.inr (Finset.mem_singleton.mp h)
              obtain ⟨c, hcM, hcne, hMv0c⟩ : ∃ c, c ∈ s4w30_M G z S v0 ∧ c ≠ z ∧
                  s4w30_M G z S v0 = {z, c} := by
                rcases hzcase with h | h
                · refine ⟨t2, ?_, ?_, ?_⟩
                  · rw [hMv0eq]; simp
                  · rw [h]; exact Ne.symm ht12
                  · rw [hMv0eq, ← h]
                · refine ⟨t1, ?_, ?_, ?_⟩
                  · rw [hMv0eq]; simp
                  · rw [h]; exact ht12
                  · rw [hMv0eq, ← h, Finset.pair_comm]
              have hcS : c ∈ S := by
                have hcT : c ∈ S ∪ {z} := Finset.sdiff_subset hcM
                rcases Finset.mem_union.mp hcT with h | h
                · exact h
                · exact absurd (Finset.mem_singleton.mp h) hcne
              have hcAll : ∀ v ∈ s4w30_A G z S a, c ∈ s4w30_M G z S v := by
                intro v hv
                rw [hall v hv, hMv0c]
                simp
              have hFsub : s4w30_A G z S a ⊆
                  Finset.univ.filter (fun w => w ∈ Finset.univ \ (S ∪ {z}) ∧ c ∈ s4w30_M G z S w) := by
                intro v hv
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_univ v, s4w32_A_to_W G z S a v hv, hcAll v hv⟩
              have hFcard5 : 5 ≤ (Finset.univ.filter (fun w => w ∈ Finset.univ \ (S ∪ {z}) ∧ c ∈ s4w30_M G z S w)).card := by
                have hcl := Finset.card_le_card hFsub
                rwa [hAcard] at hcl
              have hctc : (Finset.univ.filter (fun w => w ∈ Finset.univ \ (S ∪ {z}) ∧ c ∈ s4w30_M G z S w)).card + d c = 6 :=
                s4w32_ct_eq G z S hzS hS5 hr c (Finset.mem_union_left _ hcS)
              have hdc_le : d c ≤ 1 := by omega
              have hsum_ge : 24 ≤ ∑ t ∈ S ∪ {z}, d t := s4w30_k5_sum_ge G z hrest S hzS hS5 f hf hno hr
              have hsplitT : ∑ t ∈ S ∪ {z}, d t = (∑ s ∈ S, d s) + d z := by
                rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr hzS), Finset.sum_singleton]
              rw [hsplitT] at hsum_ge
              have hdelta_le : ∑ s ∈ S, (5 - d s) ≤ 1 := by
                have hsum15 : ∑ s ∈ S, ((5 - d s) + d s) = 25 := by
                  calc ∑ s ∈ S, ((5 - d s) + d s) = ∑ _s ∈ S, (5 : ℕ) :=
                        Finset.sum_congr rfl fun s hs => by
                          have := hdle5 s hs; omega
                    _ = 25 := by rw [Finset.sum_const, smul_eq_mul, hS5]
                rw [Finset.sum_add_distrib] at hsum15
                omega
              have hsingle : 5 - d c ≤ ∑ s ∈ S, (5 - d s) :=
                Finset.single_le_sum (f := fun s => 5 - d s) (fun s _ => Nat.zero_le _) hcS
              omega
          obtain ⟨v, hv, v', hv', hvv', hinter⟩ := hexist
          have hst := s4w30_k5_S_star G z S hzS hS5 f hf hno hr hno3 a ha v
            (s4w32_A_to_W G z S a v hv) (s4w32_A_to_adj G z S a v hv)
            v' (s4w32_A_to_W G z S a v' hv') (s4w32_A_to_adj G z S a v' hv') hvv'
          rw [hda] at hst
          have hBv := s4w32_B_union G z S v v'
          rw [hinter] at hBv
          have hz_notBa : z ∉ G.neighborFinset a ∩ (S ∪ {z}) := by
            intro hzB
            have hsubT : S ∪ {z} ⊆ (G.neighborFinset a ∩ (S ∪ {z}))
                ∪ (G.neighborFinset v ∩ (S ∪ {z})) ∪ (G.neighborFinset v' ∩ (S ∪ {z})) := by
              intro q' hq'
              by_cases hqz : q' = z
              · rw [hqz]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hzB)
              · have hq'' : q' ∈ (S ∪ {z}) \ ({z} : Finset V) :=
                  Finset.mem_sdiff.mpr ⟨hq', by simp [hqz]⟩
                have hq2 : q' ∈ (G.neighborFinset v ∩ (S ∪ {z})) ∪ (G.neighborFinset v' ∩ (S ∪ {z})) := by
                  rw [hBv]; exact hq''
                rcases Finset.mem_union.mp hq2 with h | h
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
                · exact Finset.mem_union_right _ h
            have hcard := Finset.card_le_card hsubT
            rw [hT6] at hcard
            omega
          intro hadj
          exact hz_notBa (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a z).mpr hadj,
            Finset.mem_union_right _ (Finset.mem_singleton_self z)⟩)
        -- conclude `deg z = 0`, contradicting connectivity
        have hAllNotAdj : ∀ s ∈ S, ¬ G.Adj s z := by
          intro s hs
          by_cases hsa : s = a
          · rw [hsa]; exact ha_not_z
          · exact hNo_a_z s hs hsa
        have hNz : G.neighborFinset z = ∅ := by
          rw [← Finset.not_nonempty_iff_eq_empty]
          rintro ⟨q', hq⟩
          have hqadj : G.Adj z q' := (G.mem_neighborFinset z q').mp hq
          by_cases hqW : q' ∈ Finset.univ \ (S ∪ {z})
          · have hmem : q' ∈ G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z})) :=
              Finset.mem_inter.mpr ⟨hq, hqW⟩
            have hpos : 0 < (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card :=
              Finset.card_pos.mpr ⟨q', hmem⟩
            omega
          · have hqT : q' ∈ S ∪ {z} := by
              by_contra hnot
              exact hqW (Finset.mem_sdiff.mpr ⟨Finset.mem_univ q', hnot⟩)
            rcases Finset.mem_union.mp hqT with hqS | hqz
            · exact hAllNotAdj q' hqS hqadj.symm
            · have hqq : q' = z := Finset.mem_singleton.mp hqz
              rw [hqq] at hqadj
              exact G.loopless.irrefl z hqadj
        have hdegz0 : G.degree z = 0 := by
          rw [← G.card_neighborFinset_eq_degree, hNz, Finset.card_empty]
        have hpos := s4w32_degz_pos G hConn z hr
        omega
      · -- ---------- d_z = 1 ----------
        have hZ1' : (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card = 1 := hZ1
        have hNzw_eq : G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z})) = {wst} :=
          Finset.eq_of_subset_of_card_le hZsub (by rw [Finset.card_singleton, hZ1'])
        have hzwst : G.Adj z wst := by
          have h1 : wst ∈ G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z})) := by
            rw [hNzw_eq]; exact Finset.mem_singleton_self wst
          exact (G.mem_neighborFinset z wst).mp (Finset.mem_inter.mp h1).1
        have hz_notMstar : z ∉ s4w30_M G z S wst :=
          (s4w32_adj_iff_not_mem_M G z S z wst hzT hwstW).mp hzwst
        have hsum_ge : 24 ≤ ∑ t ∈ S ∪ {z}, d t := s4w30_k5_sum_ge G z hrest S hzS hS5 f hf hno hr
        have hsplitT : ∑ t ∈ S ∪ {z}, d t = (∑ s ∈ S, d s) + d z := by
          rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr hzS), Finset.sum_singleton]
        rw [hsplitT] at hsum_ge
        have hge23 : 23 ≤ ∑ s ∈ S, d s := by omega
        obtain ⟨s, hs, hds5, hsnotM⟩ :=
          s4w32_exists_big_notin G z S hzS hS5 f hf hno hr hno3 hrest hdz hConn wst hwstW hge23
        have hsA : wst ∈ s4w30_A G z S s := by
          have hadj : G.Adj s wst :=
            (s4w32_adj_iff_not_mem_M G z S s wst (Finset.mem_union_left _ hs) hwstW).mpr hsnotM
          exact (s4w32_mem_A_iff G z S s wst hwstW).mpr hadj
        have hAscard : (s4w30_A G z S s).card = 5 := hds5
        let Vs : Finset V := (s4w30_A G z S s).erase wst
        have hVcard : Vs.card = 4 := by
          show ((s4w30_A G z S s).erase wst).card = 4
          rw [Finset.card_erase_of_mem hsA, hAscard]
        have hVA : ∀ v ∈ Vs, v ∈ s4w30_A G z S a := by
          intro v hv
          have hv1 : v ∈ s4w30_A G z S s := (Finset.mem_erase.mp hv).2
          have hvne : v ≠ wst := (Finset.mem_erase.mp hv).1
          exact (hAmem v (s4w32_A_to_W G z S s v hv1)).mpr hvne
        have haMstar : a ∈ s4w30_M G z S wst := by
          by_contra h
          have hadj : G.Adj a wst :=
            (s4w32_adj_iff_not_mem_M G z S a wst (Finset.mem_union_left _ ha) hwstW).mpr h
          exact hwstnotA ((s4w32_mem_A_iff G z S a wst hwstW).mpr hadj)
        have hpair : ∃ v ∈ Vs, ¬ (s4w30_M G z S v ∩ s4w30_M G z S wst).Nonempty := by
          by_contra hcon
          push_neg at hcon
          have hAtoM : ∀ v ∈ s4w30_A G z S a, z ∈ s4w30_M G z S v :=
            fun v hv => hpM v hv
          have hAnota : ∀ v ∈ s4w30_A G z S a, a ∉ s4w30_M G z S v := by
            intro v hv
            have hadj := s4w32_A_to_adj G z S a v hv
            exact (s4w32_adj_iff_not_mem_M G z S a v (Finset.mem_union_left _ ha)
              (s4w32_A_to_W G z S a v hv)).mp hadj
          have hVpos : 0 < Vs.card := by rw [hVcard]; norm_num
          obtain ⟨v0, hv0⟩ := Finset.card_pos.mp hVpos
          obtain ⟨x0, hx0⟩ := hcon v0 hv0
          have hx0a : x0 ∈ s4w30_M G z S v0 := (Finset.mem_inter.mp hx0).1
          have hx0b : x0 ∈ s4w30_M G z S wst := (Finset.mem_inter.mp hx0).2
          have hax0 : a ≠ x0 := by
            intro h; exact hAnota v0 (hVA v0 hv0) (by rw [h]; exact hx0a)
          have hsame : ∀ v ∈ Vs, ∀ x, x ∈ s4w30_M G z S v →
              x ∈ s4w30_M G z S wst → x = x0 := by
            intro v hv x hxv hxw
            have ha_notMv : a ∉ s4w30_M G z S v := hAnota v (hVA v hv)
            have hxz : x ≠ z := fun h => hz_notMstar (h ▸ hxw)
            have hxa : x ≠ a := fun h => ha_notMv (h ▸ hxv)
            by_contra hne
            have h3 : 3 ≤ (s4w30_M G z S wst).card := by
              have hsub3 : ({a, x0, x} : Finset V) ⊆ s4w30_M G z S wst := by
                intro q hq
                simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl
                · exact haMstar
                · exact hx0b
                · exact hxw
              have hcard3 : ({a, x0, x} : Finset V).card = 3 := by
                have h1 : a ∉ insert x0 ({x} : Finset V) := by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨hax0, Ne.symm hxa⟩
                have h2 : x0 ∉ ({x} : Finset V) := by
                  simp only [Finset.mem_singleton]
                  exact fun h => hne h.symm
                rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
                  Finset.card_singleton]
              have hcl := Finset.card_le_card hsub3
              rwa [hcard3] at hcl
            have hle2 := hMle2 wst hwstW
            omega
          have hx0inV : ∀ v ∈ Vs, x0 ∈ s4w30_M G z S v := by
            intro v hv
            obtain ⟨x, hx⟩ := hcon v hv
            have hx1 := (Finset.mem_inter.mp hx).1
            have hx2 := (Finset.mem_inter.mp hx).2
            have hxe := hsame v hv x hx1 hx2
            rw [← hxe]
            exact hx1
          have h5le : 5 ≤ (Finset.univ.filter (fun w => w ∈ Finset.univ \ (S ∪ {z}) ∧ x0 ∈ s4w30_M G z S w)).card := by
            have hsubF : insert wst Vs ⊆
                Finset.univ.filter (fun w => w ∈ Finset.univ \ (S ∪ {z}) ∧ x0 ∈ s4w30_M G z S w) := by
              intro q hq
              rcases Finset.mem_insert.mp hq with hq1 | hqV
              · rw [hq1]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ wst, hwstW, hx0b⟩
              · have hqW : q ∈ Finset.univ \ (S ∪ {z}) :=
                  s4w32_A_to_W G z S s q (Finset.mem_erase.mp hqV).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqW, hx0inV q hqV⟩
            have hcard5 : (insert wst Vs).card = 5 := by
              have hwnotV : wst ∉ Vs := by
                show wst ∉ (s4w30_A G z S s).erase wst
                simp
              rw [Finset.card_insert_of_notMem hwnotV, hVcard]
            have hcl := Finset.card_le_card hsubF
            rwa [hcard5] at hcl
          have hx0S : x0 ∈ S := by
            have hx0T : x0 ∈ S ∪ {z} := Finset.sdiff_subset hx0b
            have hx0ne : x0 ≠ z := fun h => hz_notMstar (h ▸ hx0b)
            rcases Finset.mem_union.mp hx0T with h | h
            · exact h
            · exact absurd (Finset.mem_singleton.mp h) hx0ne
          have hctx : (Finset.univ.filter (fun w => w ∈ Finset.univ \ (S ∪ {z}) ∧ x0 ∈ s4w30_M G z S w)).card + d x0 = 6 :=
            s4w32_ct_eq G z S hzS hS5 hr x0 (Finset.mem_union_left _ hx0S)
          have hdx_le : d x0 ≤ 1 := by omega
          have hdelta_le1 : ∑ s' ∈ S, (5 - d s') ≤ 2 := by
            have hsum15 : ∑ s' ∈ S, ((5 - d s') + d s') = 25 := by
              calc ∑ s' ∈ S, ((5 - d s') + d s') = ∑ _s' ∈ S, (5 : ℕ) :=
                    Finset.sum_congr rfl fun s' hs' => by
                      have := hdle5 s' hs'; omega
                _ = 25 := by rw [Finset.sum_const, smul_eq_mul, hS5]
            rw [Finset.sum_add_distrib] at hsum15
            omega
          have hsingle1 : 5 - d x0 ≤ ∑ s' ∈ S, (5 - d s') :=
            Finset.single_le_sum (f := fun s' => 5 - d s') (fun s' _ => Nat.zero_le _) hx0S
          omega
        obtain ⟨v, hv, hvdisj⟩ := hpair
        have hv1 : v ∈ s4w30_A G z S s := (Finset.mem_erase.mp hv).2
        have hvW : v ∈ Finset.univ \ (S ∪ {z}) := s4w32_A_to_W G z S s v hv1
        have hvne : v ≠ wst := (Finset.mem_erase.mp hv).1
        have hadj_swst : G.Adj s wst :=
          (s4w32_adj_iff_not_mem_M G z S s wst (Finset.mem_union_left _ hs) hwstW).mpr hsnotM
        have hadj_sv : G.Adj s v := s4w32_A_to_adj G z S s v hv1
        exact s4w32_star_contra G z S hzS hS5 f hf hno hr hno3 s hs hds5
          wst v hwstW hvW hadj_swst hadj_sv (Ne.symm hvne)
          (by rw [Finset.inter_comm]; exact Finset.not_nonempty_iff_eq_empty.mp hvdisj)
  · -- ================= TRIANGLE BRANCH =================
    by_cases hz_in : z ∈ ({p, q, r} : Finset V)
    · -- z in the triple
      let U : Finset V := (S ∪ {z}) \ insert a ({p, q, r} : Finset V)
      have h3 : ({p, q, r} : Finset V).card = 3 := by
        have hp1 : p ∉ insert q ({r} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hpq, hpr⟩
        have hq1 : q ∉ ({r} : Finset V) := by simp [hqr]
        rw [Finset.card_insert_of_notMem hp1, Finset.card_insert_of_notMem hq1,
          Finset.card_singleton]
      have hUcard : 2 ≤ U.card := by
        show 2 ≤ ((S ∪ {z}) \ insert a ({p, q, r} : Finset V)).card
        have h3T : ({p, q, r} : Finset V) ⊆ S ∪ {z} := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · exact hpT
          · exact hqT
          · exact hrT
        have hsub : insert a ({p, q, r} : Finset V) ⊆ S ∪ {z} := by
          intro q' hq'
          rcases Finset.mem_insert.mp hq' with h | h
          · rw [h]; exact Finset.mem_union_left _ ha
          · exact h3T h
        have hsplit := Finset.card_sdiff_add_card_inter (S ∪ {z}) (insert a ({p, q, r} : Finset V))
        rw [Finset.inter_eq_right.mpr hsub, hT6] at hsplit
        have hcardins : (insert a ({p, q, r} : Finset V)).card ≤ 4 := by
          have := Finset.card_insert_le a ({p, q, r} : Finset V)
          rw [h3] at this
          omega
        omega
      obtain ⟨x, hxU, y, hyU, hxy⟩ : ∃ x ∈ U, ∃ y ∈ U, x ≠ y := by
        have hpos : 1 < U.card := by omega
        exact Finset.one_lt_card.mp hpos
      have hxS : x ∈ S := by
        have hxT := (Finset.mem_sdiff.mp hxU).1
        have hxnot := (Finset.mem_sdiff.mp hxU).2
        have hxz : x ∉ ({z} : Finset V) := by
          intro h; exact hxnot (by rw [Finset.mem_singleton.mp h]; exact Finset.mem_insert_of_mem hz_in)
        rcases Finset.mem_union.mp hxT with h | h
        · exact h
        · exact absurd h hxz
      have hxa : x ≠ a := by
        intro h; exact (Finset.mem_sdiff.mp hxU).2 (by rw [h]; exact Finset.mem_insert_self _ _)
      have hxnotpqr : x ∉ ({p, q, r} : Finset V) := by
        intro h; exact (Finset.mem_sdiff.mp hxU).2 (Finset.mem_insert_of_mem h)
      have hyS : y ∈ S := by
        have hyT := (Finset.mem_sdiff.mp hyU).1
        have hynot := (Finset.mem_sdiff.mp hyU).2
        have hyz : y ∉ ({z} : Finset V) := by
          intro h; exact hynot (by rw [Finset.mem_singleton.mp h]; exact Finset.mem_insert_of_mem hz_in)
        rcases Finset.mem_union.mp hyT with h | h
        · exact h
        · exact absurd h hyz
      have hya : y ≠ a := by
        intro h; exact (Finset.mem_sdiff.mp hyU).2 (by rw [h]; exact Finset.mem_insert_self _ _)
      have hynotpqr : y ∉ ({p, q, r} : Finset V) := by
        intro h; exact (Finset.mem_sdiff.mp hyU).2 (Finset.mem_insert_of_mem h)
      have hxadj : ∀ w ∈ s4w30_A G z S a, G.Adj x w := by
        intro w hw
        have hwW := s4w32_A_to_W G z S a w hw
        have hx_notM : x ∉ s4w30_M G z S w := fun h => hxnotpqr (hsubtri w hw h)
        exact (s4w32_adj_iff_not_mem_M G z S x w (Finset.mem_union_left _ hxS) hwW).mpr hx_notM
      have hyadj : ∀ w ∈ s4w30_A G z S a, G.Adj y w := by
        intro w hw
        have hwW := s4w32_A_to_W G z S a w hw
        have hy_notM : y ∉ s4w30_M G z S w := fun h => hynotpqr (hsubtri w hw h)
        exact (s4w32_adj_iff_not_mem_M G z S y w (Finset.mem_union_left _ hyS) hwW).mpr hy_notM
      have hxA_sub : s4w30_A G z S a ⊆ s4w30_A G z S x := by
        intro w hw
        exact (s4w32_mem_A_iff G z S x w (s4w32_A_to_W G z S a w hw)).mpr (hxadj w hw)
      have hdx_le : (s4w30_A G z S x).card ≤ 5 := hdle5 x hxS
      have hxA_card : 5 ≤ (s4w30_A G z S x).card := by
        have hcl := Finset.card_le_card hxA_sub
        rwa [hAcard] at hcl
      have hxA_eq : s4w30_A G z S x = s4w30_A G z S a := by
        have hcardx : (s4w30_A G z S x).card = 5 := by omega
        exact (Finset.eq_of_subset_of_card_le hxA_sub (by omega)).symm
      have hxMstar : x ∈ s4w30_M G z S wst := by
        by_contra hnot
        have hadj : G.Adj x wst :=
          (s4w32_adj_iff_not_mem_M G z S x wst (Finset.mem_union_left _ hxS) hwstW).mpr hnot
        have hmemA : wst ∈ s4w30_A G z S x := (s4w32_mem_A_iff G z S x wst hwstW).mpr hadj
        rw [hxA_eq] at hmemA
        exact hwstnotA hmemA
      have hyA_sub : s4w30_A G z S a ⊆ s4w30_A G z S y := by
        intro w hw
        exact (s4w32_mem_A_iff G z S y w (s4w32_A_to_W G z S a w hw)).mpr (hyadj w hw)
      have hdy_le : (s4w30_A G z S y).card ≤ 5 := hdle5 y hyS
      have hyA_card : 5 ≤ (s4w30_A G z S y).card := by
        have hcl := Finset.card_le_card hyA_sub
        rwa [hAcard] at hcl
      have hyA_eq : s4w30_A G z S y = s4w30_A G z S a := by
        have hcardy : (s4w30_A G z S y).card = 5 := by omega
        exact (Finset.eq_of_subset_of_card_le hyA_sub (by omega)).symm
      have hyMstar : y ∈ s4w30_M G z S wst := by
        by_contra hnot
        have hadj : G.Adj y wst :=
          (s4w32_adj_iff_not_mem_M G z S y wst (Finset.mem_union_left _ hyS) hwstW).mpr hnot
        have hmemA : wst ∈ s4w30_A G z S y := (s4w32_mem_A_iff G z S y wst hwstW).mpr hadj
        rw [hyA_eq] at hmemA
        exact hwstnotA hmemA
      have haMstar : a ∈ s4w30_M G z S wst := by
        by_contra h
        have hadj : G.Adj a wst :=
          (s4w32_adj_iff_not_mem_M G z S a wst (Finset.mem_union_left _ ha) hwstW).mpr h
        exact hwstnotA ((s4w32_mem_A_iff G z S a wst hwstW).mpr hadj)
      have hsub3 : ({a, x, y} : Finset V) ⊆ s4w30_M G z S wst := by
        intro q' hq'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
        rcases hq' with rfl | rfl | rfl
        · exact haMstar
        · exact hxMstar
        · exact hyMstar
      have hcard3 : ({a, x, y} : Finset V).card = 3 := by
        have h1 : a ∉ insert x ({y} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨Ne.symm hxa, Ne.symm hya⟩
        have h2 : x ∉ ({y} : Finset V) := by simp [hxy]
        rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
          Finset.card_singleton]
      have hcl := Finset.card_le_card hsub3
      rw [hcard3] at hcl
      have hle2 := hMle2 wst hwstW
      omega
    · -- z outside the triple: every w in A_a is adjacent to z
      have hdzle3 : d z ≤ 3 := s4w30_k5_dz_le3 G z S hdz
      have hsubA : s4w30_A G z S a ⊆ G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z})) := by
        intro w hw
        have hwW := s4w32_A_to_W G z S a w hw
        have hz_notMem : z ∉ s4w30_M G z S w := fun h => hz_in (hsubtri w hw h)
        have hadj : G.Adj z w := (s4w32_adj_iff_not_mem_M G z S z w hzT hwW).mpr hz_notMem
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z w).mpr hadj, hwW⟩
      have h5le : 5 ≤ d z := by
        have hcl := Finset.card_le_card hsubA
        rwa [hAcard] at hcl
      omega

/-- **`hstar3` witness for `n = 12`, `|S| = 5`** — the socket-level form, with the
connectivity / degree hypotheses of the assembly available. -/
theorem s4w32_k5_hstar3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) :
    ∀ (S : Finset V), z ∉ S → S.card = 5 →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V = 12 →
      ∃ (u v w : V), G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
        11 ≤ ((insert u (insert v ({w} : Finset V))).biUnion (fun x => closedN G x)).card := by
  intro S hzS hS5 f hf hno hnc hr
  exact s4w30_k5_hstar3_of_contra G z
    (fun S hzS hS5 f hf hno hnc hr hno3 =>
      s4w32_k5_core_contra G hConn z hrest hdz S hzS hS5 f hf hno hr hno3)
    S hzS hS5 f hf hno hnc hr

/-- `¬ S4W19NoStar3 G` form of the `n = 12`, `|S| = 5` cell. -/
theorem s4w32_k5_noStar3_false (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) :
    ∀ (S : Finset V), z ∉ S → S.card = 5 →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V = 12 → ¬ S4W19NoStar3 G := by
  intro S hzS hS5 f hf hno hnc hr hno3
  exact s4w32_k5_core_contra G hConn z hrest hdz S hzS hS5 f hf hno hr hno3

#print axioms WOWII190.s4w32_k5_core_contra
#print axioms WOWII190.s4w32_k5_hstar3
#print axioms WOWII190.s4w32_k5_noStar3_false

end WOWII190
