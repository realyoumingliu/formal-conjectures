/-
R38_S4_KCells30 -- the `n = 12`, `|S| = 5` cell structural layer of `hstar3`
(s4 k>=3 hTdisc finishing, session 14).
-/

import WOWII190.R38_S4_KCells29

set_option maxHeartbeats 1000000

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 0. Small helpers and notation -/

/-- Double counting. -/
private lemma s4w30_dc (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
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

/-- `W = univ \ (S ∪ {z})`-neighbourhood of `x`. -/
def s4w30_A (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (S : Finset V) (x : V) : Finset V :=
  G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z}))

/-- `T = S ∪ {z}`-neighbourhood of `x`. -/
def s4w30_B (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (S : Finset V) (x : V) : Finset V :=
  G.neighborFinset x ∩ (S ∪ {z})

/-- `T`-vertices missed by `w`. -/
def s4w30_M (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (S : Finset V) (w : V) : Finset V :=
  (S ∪ {z}) \ G.neighborFinset w

/-- `W`-vertices missed by `x`. -/
def s4w30_C (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (S : Finset V) (x : V) : Finset V :=
  (Finset.univ \ (S ∪ {z})) \ G.neighborFinset x

private lemma s4w30_Tcard5 (z : V) (S : Finset V) (hzS : z ∉ S) (hS5 : S.card = 5) :
    (S ∪ {z}).card = 6 := by
  rw [Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem hzS, hS5]

private lemma s4w30_Wcard5 (z : V) (S : Finset V) (hzS : z ∉ S) (hS5 : S.card = 5)
    (hr : Fintype.card V = 12) :
    (Finset.univ \ (S ∪ {z})).card = 6 := by
  classical
  have h2 : (Finset.univ \ (S ∪ {z})).card
      = (Finset.univ : Finset V).card - (S ∪ {z}).card := by
    rw [Finset.card_sdiff, Finset.inter_univ]
  rw [h2, Finset.card_univ, hr, s4w30_Tcard5 z S hzS hS5]

/-! ### 1. `W` is independent at `n = 12`, `|S| = 5` -/

/-- **`W` is independent**: all fibres are singletons, so two distinct vertices of `W`
(which are in distinct fibres) are non-adjacent. -/
theorem s4w30_k5_no_WW (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) (hzS : z ∉ S) (hS5 : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12)
    (a b : V) (ha : a ∈ Finset.univ \ (S ∪ {z})) (hb : b ∈ Finset.univ \ (S ∪ {z}))
    (hab : a ≠ b) : ¬ G.Adj a b := by
  intro hadj
  obtain ⟨haz, haS⟩ := (s4w28_Wmem z S a).mp ha
  obtain ⟨hbz, hbS⟩ := (s4w28_Wmem z S b).mp hb
  have ha' : a ≠ z ∧ a ∉ S := ⟨haz, haS⟩
  have hb' : b ≠ z ∧ b ∉ S := ⟨hbz, hbS⟩
  have hfeq : f ⟨a, ha'⟩ = f ⟨b, hb'⟩ := hno ⟨a, ha'⟩ ⟨b, hb'⟩ hadj
  have hcard := s4w22_n12_k5_all_singleton z S hzS hS5 f hf hr (f ⟨a, ha'⟩)
  have hamem : a ∈ delZ_s4_cutFiber z S f (f ⟨a, ha'⟩) := s4w28_mem_delZ ha' rfl
  have hbmem : b ∈ delZ_s4_cutFiber z S f (f ⟨a, ha'⟩) := by
    rw [hfeq]
    exact s4w28_mem_delZ hb' rfl
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  rw [hx, Finset.mem_singleton] at hamem hbmem
  exact hab (by rw [hamem, hbmem])

/-- Distinct vertices of `W` have distinct fibres. -/
private lemma s4w30_k5_fib_ne (z : V) (S : Finset V) (hzS : z ∉ S) (hS5 : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f) (hr : Fintype.card V = 12)
    {a b : V} (ha : a ≠ z ∧ a ∉ S) (hb : b ≠ z ∧ b ∉ S) (hab : a ≠ b) :
    f ⟨a, ha⟩ ≠ f ⟨b, hb⟩ := by
  intro h
  have hcard := s4w22_n12_k5_all_singleton z S hzS hS5 f hf hr (f ⟨a, ha⟩)
  have hamem : a ∈ delZ_s4_cutFiber z S f (f ⟨a, ha⟩) := s4w28_mem_delZ ha rfl
  have hbmem : b ∈ delZ_s4_cutFiber z S f (f ⟨a, ha⟩) := by
    rw [h]
    exact s4w28_mem_delZ hb rfl
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  rw [hx, Finset.mem_singleton] at hamem hbmem
  exact hab (by rw [hamem, hbmem])

/-- The fibre of `v ∈ W` is `{v}`, so `N(v) ∩ F_v = ∅`. -/
private lemma s4w30_k5_fibre_inter_empty (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) (hzS : z ∉ S) (hS5 : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f) (hr : Fintype.card V = 12)
    (v : V) (hv : v ≠ z ∧ v ∉ S) :
    G.neighborFinset v ∩ delZ_s4_cutFiber z S f (f ⟨v, hv.1, hv.2⟩) = ∅ := by
  classical
  have hcard := s4w22_n12_k5_all_singleton z S hzS hS5 f hf hr (f ⟨v, hv.1, hv.2⟩)
  have hvmem : v ∈ delZ_s4_cutFiber z S f (f ⟨v, hv.1, hv.2⟩) := s4w28_mem_delZ hv rfl
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  have hvx : v = x := by
    rw [hx, Finset.mem_singleton] at hvmem
    exact hvmem
  have hset : delZ_s4_cutFiber z S f (f ⟨v, hv.1, hv.2⟩) = {v} := by rw [hx, hvx]
  rw [hset, Finset.eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨hyN, hyv⟩ := Finset.mem_inter.mp hy
  rw [Finset.mem_singleton] at hyv
  rw [hyv] at hyN
  exact G.loopless.irrefl v ((G.mem_neighborFinset v v).mp hyN)

/-- For `w ∈ W`: all neighbours of `w` lie in `T = S ∪ {z}`. -/
private lemma s4w30_k5_N_sub_T (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) (hzS : z ∉ S) (hS5 : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12)
    (w : V) (hw : w ∈ Finset.univ \ (S ∪ {z})) :
    G.neighborFinset w ⊆ S ∪ {z} := by
  intro x hx
  by_contra hxT
  have hxW : x ∈ Finset.univ \ (S ∪ {z}) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxT⟩
  have hxw : x ≠ w := by
    intro h
    rw [h] at hx
    exact G.loopless.irrefl w ((G.mem_neighborFinset w w).mp hx)
  exact s4w30_k5_no_WW G z S hzS hS5 f hf hno hr x w hxW hw hxw
    ((G.mem_neighborFinset w x).mp hx).symm

/-! ### 2. Degree identities, `E = sum_{w ∈ W} deg w ≥ 24` -/

/-- **`deg w = |N(w) ∩ T|`** for `w ∈ W` (as `W` is independent). -/
theorem s4w30_k5_deg_eq_T (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) (hzS : z ∉ S) (hS5 : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12)
    (w : V) (hw : w ∈ Finset.univ \ (S ∪ {z})) :
    G.degree w = (G.neighborFinset w ∩ (S ∪ {z})).card := by
  classical
  have hsub := s4w30_k5_N_sub_T G z S hzS hS5 f hf hno hr w hw
  rw [Finset.inter_eq_left.mpr hsub, G.card_neighborFinset_eq_degree]

/-- **`Σ_{t ∈ T} |N(t) ∩ W| ≥ 24`** (double counting from `deg w ≥ 4`, `|W| = 6`). -/
theorem s4w30_k5_sum_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS5 : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12) :
    24 ≤ ∑ t ∈ S ∪ {z}, (G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z}))).card := by
  classical
  have hdeg : ∀ w ∈ Finset.univ \ (S ∪ {z}),
      4 ≤ (G.neighborFinset w ∩ (S ∪ {z})).card := by
    intro w hw
    obtain ⟨hwz, -⟩ := (s4w28_Wmem z S w).mp hw
    rw [← s4w30_k5_deg_eq_T G z S hzS hS5 f hf hno hr w hw]
    exact hrest w hwz
  have hge : 24 ≤ ∑ w ∈ Finset.univ \ (S ∪ {z}),
      (G.neighborFinset w ∩ (S ∪ {z})).card := by
    calc 24 = 4 * (Finset.univ \ (S ∪ {z})).card := by
          rw [s4w30_Wcard5 z S hzS hS5 hr]
      _ = ∑ _w ∈ Finset.univ \ (S ∪ {z}), (4 : ℕ) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ w ∈ Finset.univ \ (S ∪ {z}),
            (G.neighborFinset w ∩ (S ∪ {z})).card :=
          Finset.sum_le_sum hdeg
  rw [s4w30_dc G (Finset.univ \ (S ∪ {z})) (S ∪ {z})] at hge
  exact hge

/-! ### 3. The two star formulas -/

/-- **`S`-centred star formula** (leaves `v, w ∈ W`), under `S4W19NoStar3`:
`|B_s ∪ N(v) ∪ N(w)| + |N(s) ∩ W| <= 10` (the fibre terms vanish because the fibres
are singletons). -/
theorem s4w30_k5_S_star (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) (hzS : z ∉ S) (hS5 : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12)
    (hno3 : S4W19NoStar3 G)
    (s : V) (hs : s ∈ S)
    (v : V) (hv : v ∈ Finset.univ \ (S ∪ {z})) (hsv : G.Adj s v)
    (w : V) (hw : w ∈ Finset.univ \ (S ∪ {z})) (hsw : G.Adj s w)
    (hvw : v ≠ w) :
    ((G.neighborFinset s ∩ (S ∪ {z})) ∪ (G.neighborFinset v ∩ (S ∪ {z}))
          ∪ (G.neighborFinset w ∩ (S ∪ {z}))).card
        + (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 10 := by
  classical
  obtain ⟨hvz, hvS⟩ := (s4w28_Wmem z S v).mp hv
  obtain ⟨hwz, hwS⟩ := (s4w28_Wmem z S w).mp hw
  have hv' : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
  have hw' : w ≠ z ∧ w ∉ S := ⟨hwz, hwS⟩
  have hij : f ⟨v, hv'⟩ ≠ f ⟨w, hw'⟩ := s4w30_k5_fib_ne z S hzS hS5 f hf hr hv' hw' hvw
  have hform := s4w19_noStar3_S_formula_le G z S hzS f hno hno3 s hs v hvz hvS hsv
    w hwz hwS hsw hij
  have h1 : (G.neighborFinset v ∩ delZ_s4_cutFiber z S f (f ⟨v, hv'⟩))
      \ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))) = ∅ := by
    rw [s4w30_k5_fibre_inter_empty G z S hzS hS5 f hf hr v hv']
    exact Finset.empty_sdiff _
  have h2 : (G.neighborFinset w ∩ delZ_s4_cutFiber z S f (f ⟨w, hw'⟩))
      \ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))) = ∅ := by
    rw [s4w30_k5_fibre_inter_empty G z S hzS hS5 f hf hr w hw']
    exact Finset.empty_sdiff _
  rw [h1, h2, Finset.card_empty] at hform
  simp only [add_zero] at hform
  have hTv : G.neighborFinset v ∩ (S ∪ {z}) = G.neighborFinset v :=
    Finset.inter_eq_left.mpr (s4w30_k5_N_sub_T G z S hzS hS5 f hf hno hr v hv)
  have hTw : G.neighborFinset w ∩ (S ∪ {z}) = G.neighborFinset w :=
    Finset.inter_eq_left.mpr (s4w30_k5_N_sub_T G z S hzS hS5 f hf hno hr w hw)
  rw [hTv, hTw] at hform
  rw [hTv, hTw]
  exact hform

/-- **`W`-centred star formula** (leaves `x, y ∈ S`): under `S4W19NoStar3`,
`|A_x ∪ A_y| + |N(w) ∪ B_x ∪ B_y| <= 10`. -/
theorem s4w30_k5_W_star (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V)
    (w : V) (hw : w ∈ Finset.univ \ (S ∪ {z}))
    (x y : V) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (hwx : G.Adj w x) (hwy : G.Adj w y)
    (hNwT : G.neighborFinset w ⊆ S ∪ {z})
    (hno3 : S4W19NoStar3 G) :
    ((G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z})))
        ∪ (G.neighborFinset y ∩ (Finset.univ \ (S ∪ {z})))).card
      + (G.neighborFinset w ∪ (G.neighborFinset x ∩ (S ∪ {z}))
          ∪ (G.neighborFinset y ∩ (S ∪ {z}))).card ≤ 10 := by
  classical
  have hle := s4w19_noStar3_union_le G hno3 hwx hwy hxy
  have hdisj : Disjoint
      ((G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z})))
        ∪ (G.neighborFinset y ∩ (Finset.univ \ (S ∪ {z}))))
      (G.neighborFinset w ∪ (G.neighborFinset x ∩ (S ∪ {z}))
          ∪ (G.neighborFinset y ∩ (S ∪ {z}))) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have hqW : q ∈ Finset.univ \ (S ∪ {z}) := by
      rcases Finset.mem_union.mp hq1 with h | h
      · exact (Finset.mem_inter.mp h).2
      · exact (Finset.mem_inter.mp h).2
    have hqnotT : q ∉ S ∪ {z} := (Finset.mem_sdiff.mp hqW).2
    rcases Finset.mem_union.mp hq2 with h | h
    · rcases Finset.mem_union.mp h with h' | h'
      · exact hqnotT (hNwT h')
      · exact hqnotT (Finset.mem_inter.mp h').2
    · exact hqnotT (Finset.mem_inter.mp h).2
  have hsub_w : closedN G w ⊆ ((G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z})))
      ∪ (G.neighborFinset y ∩ (Finset.univ \ (S ∪ {z}))))
      ∪ (G.neighborFinset w ∪ (G.neighborFinset x ∩ (S ∪ {z}))
          ∪ (G.neighborFinset y ∩ (S ∪ {z}))) := by
    intro q hq
    rcases (show q = w ∨ q ∈ G.neighborFinset w from by simpa [closedN] using hq)
      with hqw | hq
    · rw [hqw]
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x w).mpr hwx.symm, hw⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_union_left _ hq))
  have hsub_x : closedN G x ⊆ ((G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z})))
      ∪ (G.neighborFinset y ∩ (Finset.univ \ (S ∪ {z}))))
      ∪ (G.neighborFinset w ∪ (G.neighborFinset x ∩ (S ∪ {z}))
          ∪ (G.neighborFinset y ∩ (S ∪ {z}))) := by
    intro q hq
    rcases (show q = x ∨ q ∈ G.neighborFinset x from by simpa [closedN] using hq)
      with hqx | hq
    · rw [hqx]
      exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_union_left _ ((G.mem_neighborFinset w x).mpr hwx)))
    · by_cases hqT : q ∈ S ∪ {z}
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hq, hqT⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨hq, Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hqT⟩⟩))
  have hsub_y : closedN G y ⊆ ((G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z})))
      ∪ (G.neighborFinset y ∩ (Finset.univ \ (S ∪ {z}))))
      ∪ (G.neighborFinset w ∪ (G.neighborFinset x ∩ (S ∪ {z}))
          ∪ (G.neighborFinset y ∩ (S ∪ {z}))) := by
    intro q hq
    rcases (show q = y ∨ q ∈ G.neighborFinset y from by simpa [closedN] using hq)
      with hqy | hq
    · rw [hqy]
      exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_union_left _ ((G.mem_neighborFinset w y).mpr hwy)))
    · by_cases hqT : q ∈ S ∪ {z}
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hq, hqT⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hq, Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hqT⟩⟩))
  have hback : ((G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z})))
        ∪ (G.neighborFinset y ∩ (Finset.univ \ (S ∪ {z}))))
      ∪ (G.neighborFinset w ∪ (G.neighborFinset x ∩ (S ∪ {z}))
          ∪ (G.neighborFinset y ∩ (S ∪ {z})))
      ⊆ closedN G w ∪ closedN G x ∪ closedN G y := by
    intro q hq
    rcases Finset.mem_union.mp hq with h | h
    · rcases Finset.mem_union.mp h with hx' | hy'
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_insert_of_mem (Finset.mem_inter.mp hx').1))
      · exact Finset.mem_union_right _
          (Finset.mem_insert_of_mem (Finset.mem_inter.mp hy').1)
    · rcases Finset.mem_union.mp h with hw' | hy''
      · rcases Finset.mem_union.mp hw' with hwN | hxB
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_insert_of_mem hwN))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_insert_of_mem (Finset.mem_inter.mp hxB).1))
      · exact Finset.mem_union_right _
          (Finset.mem_insert_of_mem (Finset.mem_inter.mp hy'').1)
  have heq : closedN G w ∪ closedN G x ∪ closedN G y
      = ((G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z})))
          ∪ (G.neighborFinset y ∩ (Finset.univ \ (S ∪ {z}))))
        ∪ (G.neighborFinset w ∪ (G.neighborFinset x ∩ (S ∪ {z}))
            ∪ (G.neighborFinset y ∩ (S ∪ {z}))) := by
    apply Finset.Subset.antisymm
    · intro q hq
      rcases Finset.mem_union.mp hq with h12 | hy
      · rcases Finset.mem_union.mp h12 with hw' | hx'
        · exact hsub_w hw'
        · exact hsub_x hx'
      · exact hsub_y hy
    · exact hback
  rw [heq, Finset.card_union_of_disjoint hdisj] at hle
  exact hle

/-! ### 4. Complement forms of the star bounds -/

/-- **Complement form of the `S`-star bound**: with `M_w = T \ N(w)`,
`d_s <= 4 + |(M_v ∩ M_w) \ B_s|`. -/
theorem s4w30_k5_S_compl (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) (hzS : z ∉ S) (hS5 : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12)
    (hno3 : S4W19NoStar3 G)
    (s : V) (hs : s ∈ S)
    (v : V) (hv : v ∈ Finset.univ \ (S ∪ {z})) (hsv : G.Adj s v)
    (w : V) (hw : w ∈ Finset.univ \ (S ∪ {z})) (hsw : G.Adj s w) (hvw : v ≠ w) :
    (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card
      ≤ 4 + ((s4w30_M G z S v ∩ s4w30_M G z S w)
          \ (G.neighborFinset s ∩ (S ∪ {z}))).card := by
  classical
  have hstar := s4w30_k5_S_star G z S hzS hS5 f hf hno hr hno3 s hs v hv hsv w hw hsw hvw
  have hXsub : ((G.neighborFinset s ∩ (S ∪ {z})) ∪ (G.neighborFinset v ∩ (S ∪ {z}))
        ∪ (G.neighborFinset w ∩ (S ∪ {z}))) ⊆ S ∪ {z} := by
    intro q hq
    rcases Finset.mem_union.mp hq with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact (Finset.mem_inter.mp h1).2
      · exact (Finset.mem_inter.mp h2).2
    · exact (Finset.mem_inter.mp h3).2
  have hcomp : (S ∪ {z}) \ ((G.neighborFinset s ∩ (S ∪ {z}))
        ∪ (G.neighborFinset v ∩ (S ∪ {z})) ∪ (G.neighborFinset w ∩ (S ∪ {z})))
      = (s4w30_M G z S v ∩ s4w30_M G z S w)
          \ (G.neighborFinset s ∩ (S ∪ {z})) := by
    ext q
    simp only [s4w30_M, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
    tauto
  have hcard := Finset.card_sdiff_add_card_inter (S ∪ {z})
    ((G.neighborFinset s ∩ (S ∪ {z})) ∪ (G.neighborFinset v ∩ (S ∪ {z}))
      ∪ (G.neighborFinset w ∩ (S ∪ {z})))
  rw [Finset.inter_eq_right.mpr hXsub, s4w30_Tcard5 z S hzS hS5] at hcard
  rw [hcomp] at hcard
  omega

/-- **Complement form of the `W`-star bound**: with `C_x = W \ N(x)` and `M_w = T \ N(w)`,
`|C_x ∩ C_y| + |M_w \ (B_x ∪ B_y)| >= 2`. -/
theorem s4w30_k5_W_compl (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) (hzS : z ∉ S) (hS5 : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12)
    (hno3 : S4W19NoStar3 G)
    (w : V) (hw : w ∈ Finset.univ \ (S ∪ {z}))
    (x y : V) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (hwx : G.Adj w x) (hwy : G.Adj w y) :
    2 ≤ (s4w30_C G z S x ∩ s4w30_C G z S y).card
      + (s4w30_M G z S w \ ((G.neighborFinset x ∩ (S ∪ {z}))
          ∪ (G.neighborFinset y ∩ (S ∪ {z})))).card := by
  classical
  have hstar := s4w30_k5_W_star G z S w hw x y hx hy hxy hwx hwy
    (s4w30_k5_N_sub_T G z S hzS hS5 f hf hno hr w hw) hno3
  have hWcard := s4w30_Wcard5 z S hzS hS5 hr
  have hTcard := s4w30_Tcard5 z S hzS hS5
  have hAeq2 : (G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z})))
      ∪ (G.neighborFinset y ∩ (Finset.univ \ (S ∪ {z})))
      = (Finset.univ \ (S ∪ {z})) \ (s4w30_C G z S x ∩ s4w30_C G z S y) := by
    ext q
    simp only [s4w30_C, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hAsub : s4w30_C G z S x ∩ s4w30_C G z S y ⊆ Finset.univ \ (S ∪ {z}) := by
    intro q hq
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hq).1).1
  have hAcard : ((G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z})))
      ∪ (G.neighborFinset y ∩ (Finset.univ \ (S ∪ {z})))).card
      = 6 - (s4w30_C G z S x ∩ s4w30_C G z S y).card := by
    rw [hAeq2]
    have h := Finset.card_sdiff_add_card_inter (Finset.univ \ (S ∪ {z}))
      (s4w30_C G z S x ∩ s4w30_C G z S y)
    rw [Finset.inter_eq_right.mpr hAsub, hWcard] at h
    omega
  have hMeq : s4w30_M G z S w \ ((G.neighborFinset x ∩ (S ∪ {z}))
        ∪ (G.neighborFinset y ∩ (S ∪ {z})))
      = (S ∪ {z}) \ (G.neighborFinset w ∪ (G.neighborFinset x ∩ (S ∪ {z}))
          ∪ (G.neighborFinset y ∩ (S ∪ {z}))) := by
    apply Finset.Subset.antisymm
    · intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_sdiff.mp hq
      rw [s4w30_M] at hq1
      obtain ⟨hqT, hqnw⟩ := Finset.mem_sdiff.mp hq1
      refine Finset.mem_sdiff.mpr ⟨hqT, fun hX => ?_⟩
      rcases Finset.mem_union.mp hX with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact hqnw h1
        · exact hq2 (Finset.mem_union.mpr (Or.inl h2))
      · exact hq2 (Finset.mem_union.mpr (Or.inr h3))
    · intro q hq
      obtain ⟨hqT, hqX⟩ := Finset.mem_sdiff.mp hq
      have h1 : q ∈ s4w30_M G z S w := Finset.mem_sdiff.mpr
        ⟨hqT, fun h => hqX (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h))))⟩
      have h2 : q ∉ (G.neighborFinset x ∩ (S ∪ {z}))
          ∪ (G.neighborFinset y ∩ (S ∪ {z})) := by
        intro h
        rcases Finset.mem_union.mp h with h' | h'
        · exact hqX (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr h'))))
        · exact hqX (Finset.mem_union.mpr (Or.inr h'))
      exact Finset.mem_sdiff.mpr ⟨h1, h2⟩
  have hXsub : (G.neighborFinset w ∪ (G.neighborFinset x ∩ (S ∪ {z}))
      ∪ (G.neighborFinset y ∩ (S ∪ {z}))) ⊆ S ∪ {z} := by
    intro q hq
    rw [Finset.mem_union] at hq
    rcases hq with h12 | h3
    · rw [Finset.mem_union] at h12
      rcases h12 with h1 | h2
      · exact s4w30_k5_N_sub_T G z S hzS hS5 f hf hno hr w hw h1
      · exact (Finset.mem_inter.mp h2).2
    · exact (Finset.mem_inter.mp h3).2
  have hTeq : G.neighborFinset w ∪ (G.neighborFinset x ∩ (S ∪ {z}))
        ∪ (G.neighborFinset y ∩ (S ∪ {z}))
      = (S ∪ {z}) \ (s4w30_M G z S w \ ((G.neighborFinset x ∩ (S ∪ {z}))
          ∪ (G.neighborFinset y ∩ (S ∪ {z})))) := by
    rw [hMeq]
    apply Finset.Subset.antisymm
    · intro q hq
      exact Finset.mem_sdiff.mpr ⟨hXsub hq, fun h => (Finset.mem_sdiff.mp h).2 hq⟩
    · intro q hq
      obtain ⟨hqT, hqnot⟩ := Finset.mem_sdiff.mp hq
      by_contra hqX
      exact hqnot (Finset.mem_sdiff.mpr ⟨hqT, hqX⟩)
  have hMsub : s4w30_M G z S w \ ((G.neighborFinset x ∩ (S ∪ {z}))
      ∪ (G.neighborFinset y ∩ (S ∪ {z}))) ⊆ S ∪ {z} := by
    intro q hq
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hq).1).1
  have hTcard2 : (G.neighborFinset w ∪ (G.neighborFinset x ∩ (S ∪ {z}))
        ∪ (G.neighborFinset y ∩ (S ∪ {z}))).card
      = 6 - (s4w30_M G z S w \ ((G.neighborFinset x ∩ (S ∪ {z}))
          ∪ (G.neighborFinset y ∩ (S ∪ {z})))).card := by
    rw [hTeq]
    have h := Finset.card_sdiff_add_card_inter (S ∪ {z})
      (s4w30_M G z S w \ ((G.neighborFinset x ∩ (S ∪ {z}))
          ∪ (G.neighborFinset y ∩ (S ∪ {z}))))
    rw [Finset.inter_eq_right.mpr hMsub, hTcard] at h
    omega
  omega

/-! ### 5. Degree bounds for `z` and for `s ∈ S` -/

/-- `d_z = |N(z) ∩ W| <= 3`. -/
theorem s4w30_k5_dz_le3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) (hdz : G.degree z < 4) :
    (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 3 := by
  calc (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card
      ≤ (G.neighborFinset z).card := Finset.card_le_card Finset.inter_subset_left
    _ = G.degree z := G.card_neighborFinset_eq_degree z
    _ ≤ 3 := by omega

/-- **`|N(s) ∩ W| <= 5` for `s ∈ S`** (the `n = 12`, `|S| = 5` cell needs connectivity
only to exclude `d_s = 6`, which forces `G` to be disconnected). -/
theorem s4w30_k5_d_le5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v) (hdz : G.degree z < 4)
    (hConn : G.Connected)
    (S : Finset V) (hzS : z ∉ S) (hS5 : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12)
    (hno3 : S4W19NoStar3 G)
    (s : V) (hs : s ∈ S) :
    (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 5 := by
  classical
  by_contra hgt
  push_neg at hgt
  have hW6 : (Finset.univ \ (S ∪ {z})).card = 6 := s4w30_Wcard5 z S hzS hS5 hr
  have hT6 : (S ∪ {z}).card = 6 := s4w30_Tcard5 z S hzS hS5
  -- (1) `N(s) ∩ W = W`
  have hAle : (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card
      ≤ (Finset.univ \ (S ∪ {z})).card := Finset.card_le_card Finset.inter_subset_right
  have hA6 : (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card = 6 := by omega
  have hAeq : G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})) = Finset.univ \ (S ∪ {z}) :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  have hsW : ∀ q ∈ Finset.univ \ (S ∪ {z}), G.Adj s q := by
    intro q hq
    have h1 : q ∈ G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})) := by
      rw [hAeq]; exact hq
    exact (G.mem_neighborFinset s q).mp (Finset.mem_inter.mp h1).1
  obtain ⟨w0, hw0⟩ : (Finset.univ \ (S ∪ {z})).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.card_empty] at hW6
    omega
  have hsecond : ∃ w1 ∈ Finset.univ \ (S ∪ {z}), w1 ≠ w0 := by
    by_contra hcon
    push_neg at hcon
    have hsub : Finset.univ \ (S ∪ {z}) ⊆ {w0} := by
      intro q hq
      rw [Finset.mem_singleton]
      exact hcon q hq
    have hc := Finset.card_le_card hsub
    rw [hW6, Finset.card_singleton] at hc
    omega
  -- (2) the `S`-star at leaves `w0, w` gives `|B_s ∪ N(w0) ∪ N(w)| ≤ 4`
  have hstar4 : ∀ w ∈ Finset.univ \ (S ∪ {z}), w ≠ w0 →
      ((G.neighborFinset s ∩ (S ∪ {z})) ∪ (G.neighborFinset w0 ∩ (S ∪ {z}))
        ∪ (G.neighborFinset w ∩ (S ∪ {z}))).card ≤ 4 := by
    intro w hw hne
    have hst := s4w30_k5_S_star G z S hzS hS5 f hf hno hr hno3 s hs w0 hw0
      (hsW w0 hw0) w hw (hsW w hw) hne.symm
    omega
  have hN0card : (G.neighborFinset w0).card = 4 := by
    obtain ⟨w1, hw1, hw1ne⟩ := hsecond
    have h4 := hstar4 w1 hw1 hw1ne
    have hN0sub : G.neighborFinset w0 ⊆ (G.neighborFinset s ∩ (S ∪ {z}))
        ∪ (G.neighborFinset w0 ∩ (S ∪ {z})) ∪ (G.neighborFinset w1 ∩ (S ∪ {z})) := by
      intro q hq
      have hqT := s4w30_k5_N_sub_T G z S hzS hS5 f hf hno hr w0 hw0 hq
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨hq, hqT⟩))
    have h4' : 4 ≤ (G.neighborFinset w0).card := by
      rw [G.card_neighborFinset_eq_degree]
      exact hrest w0 ((s4w28_Wmem z S w0).mp hw0).1
    have hle := Finset.card_le_card hN0sub
    omega
  have hNw : ∀ w ∈ Finset.univ \ (S ∪ {z}), G.neighborFinset w = G.neighborFinset w0 := by
    intro w hw
    by_cases hweq : w = w0
    · rw [hweq]
    · have h4 := hstar4 w hw hweq
      have hNsub : G.neighborFinset w0 ∪ G.neighborFinset w ⊆
          (G.neighborFinset s ∩ (S ∪ {z})) ∪ (G.neighborFinset w0 ∩ (S ∪ {z}))
            ∪ (G.neighborFinset w ∩ (S ∪ {z})) := by
        intro q hq
        rcases Finset.mem_union.mp hq with h1 | h1
        · have hqT := s4w30_k5_N_sub_T G z S hzS hS5 f hf hno hr w0 hw0 h1
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨h1, hqT⟩))
        · have hqT := s4w30_k5_N_sub_T G z S hzS hS5 f hf hno hr w hw h1
          exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h1, hqT⟩)
      have hunion4 : (G.neighborFinset w0 ∪ G.neighborFinset w).card ≤ 4 :=
        le_trans (Finset.card_le_card hNsub) h4
      have hNwsub : G.neighborFinset w ⊆ G.neighborFinset w0 := by
        have heq : G.neighborFinset w0 = G.neighborFinset w0 ∪ G.neighborFinset w :=
          Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
        intro q hq
        rw [heq]
        exact Finset.mem_union_right _ hq
      have hW4 : 4 ≤ (G.neighborFinset w).card := by
        rw [G.card_neighborFinset_eq_degree]
        exact hrest w ((s4w28_Wmem z S w).mp hw).1
      exact Finset.eq_of_subset_of_card_le hNwsub (by omega)
  have hBsN0 : G.neighborFinset s ∩ (S ∪ {z}) ⊆ G.neighborFinset w0 := by
    obtain ⟨w1, hw1, hw1ne⟩ := hsecond
    have h4 := hstar4 w1 hw1 hw1ne
    have hN0sub : G.neighborFinset w0 ⊆ (G.neighborFinset s ∩ (S ∪ {z}))
        ∪ (G.neighborFinset w0 ∩ (S ∪ {z})) ∪ (G.neighborFinset w1 ∩ (S ∪ {z})) := by
      intro q hq
      have hqT := s4w30_k5_N_sub_T G z S hzS hS5 f hf hno hr w0 hw0 hq
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨hq, hqT⟩))
    have heq : G.neighborFinset w0 = (G.neighborFinset s ∩ (S ∪ {z}))
        ∪ (G.neighborFinset w0 ∩ (S ∪ {z})) ∪ (G.neighborFinset w1 ∩ (S ∪ {z})) := by
      have hle := Finset.card_le_card hN0sub
      exact Finset.eq_of_subset_of_card_le hN0sub (by omega)
    intro q hq
    rw [heq]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hq)
  -- (3) `z ∉ N(w0)`
  have hzN0 : z ∉ G.neighborFinset w0 := by
    intro hz
    have hzmem : ∀ w ∈ Finset.univ \ (S ∪ {z}), w ∈ G.neighborFinset z := by
      intro w hw
      rw [G.mem_neighborFinset]
      have hz' : G.Adj w0 z := (G.mem_neighborFinset w0 z).mp hz
      by_cases hweq : w = w0
      · rw [hweq]; exact hz'.symm
      · have hh : G.neighborFinset w = G.neighborFinset w0 := hNw w hw
        have hzw : G.Adj w z :=
          (G.mem_neighborFinset w z).mp (by rw [hh]; exact hz)
        exact hzw.symm
    have hsub : Finset.univ \ (S ∪ {z}) ⊆ G.neighborFinset z :=
      fun w hw => hzmem w hw
    have hc := Finset.card_le_card hsub
    rw [hW6, G.card_neighborFinset_eq_degree] at hc
    omega
  -- (4) `N(w0) ⊆ S`
  have hN0S : G.neighborFinset w0 ⊆ S := by
    intro q hq
    have hqT := s4w30_k5_N_sub_T G z S hzS hS5 f hf hno hr w0 hw0 hq
    rcases Finset.mem_union.mp hqT with h | h
    · exact h
    · rw [Finset.mem_singleton] at h
      exact absurd (h ▸ hq) hzN0
  -- (5) for `u ∈ N(w0)`: `N(u) ∩ T ⊆ N(w0)`
  have hBN0 : ∀ u ∈ G.neighborFinset w0,
      G.neighborFinset u ∩ (S ∪ {z}) ⊆ G.neighborFinset w0 := by
    intro u hu
    by_cases hus : u = s
    · rw [hus]; exact hBsN0
    · have huS : u ∈ S := hN0S hu
      have hws0 : G.Adj w0 s := (hsW w0 hw0).symm
      have huw0 : G.Adj w0 u := (G.mem_neighborFinset w0 u).mp hu
      have hst := s4w30_k5_W_star G z S w0 hw0 s u hs huS
        (fun h => hus h.symm) hws0 huw0
        (s4w30_k5_N_sub_T G z S hzS hS5 f hf hno hr w0 hw0) hno3
      have hAs : (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})))
          ∪ (G.neighborFinset u ∩ (Finset.univ \ (S ∪ {z})))
          = Finset.univ \ (S ∪ {z}) := by
        rw [hAeq]
        exact Finset.union_eq_left.mpr Finset.inter_subset_right
      have hcard6 : ((G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})))
          ∪ (G.neighborFinset u ∩ (Finset.univ \ (S ∪ {z})))).card = 6 := by
        rw [hAs, hW6]
      have hle4 : (G.neighborFinset w0 ∪ (G.neighborFinset s ∩ (S ∪ {z}))
          ∪ (G.neighborFinset u ∩ (S ∪ {z}))).card ≤ 4 := by omega
      have hN0sub : G.neighborFinset w0 ⊆ G.neighborFinset w0
          ∪ (G.neighborFinset s ∩ (S ∪ {z})) ∪ (G.neighborFinset u ∩ (S ∪ {z})) := by
        intro q hq
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hq)
      have hunion : G.neighborFinset w0 = (G.neighborFinset w0
          ∪ (G.neighborFinset s ∩ (S ∪ {z})) ∪ (G.neighborFinset u ∩ (S ∪ {z}))) := by
        have hle := Finset.card_le_card hN0sub
        exact Finset.eq_of_subset_of_card_le hN0sub (by omega)
      intro q hq
      rw [hunion]
      exact Finset.mem_union_right _ hq
  -- (6) `G` is disconnected: no edge leaves `U = W ∪ N(w0)`
  have hstep : ∀ a b : V, (a ∈ Finset.univ \ (S ∪ {z}) ∨ a ∈ G.neighborFinset w0) →
      G.Adj a b → (b ∈ Finset.univ \ (S ∪ {z}) ∨ b ∈ G.neighborFinset w0) := by
    intro a b ha hab
    rcases ha with haW | haN
    · have hbN : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hab
      have hNa : G.neighborFinset a = G.neighborFinset w0 := hNw a haW
      rw [hNa] at hbN
      exact Or.inr hbN
    · by_cases hbW : b ∈ Finset.univ \ (S ∪ {z})
      · exact Or.inl hbW
      · have hbT : b ∈ S ∪ {z} := by
          by_contra h
          exact hbW (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, h⟩)
        exact Or.inr (hBN0 a haN (Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset a b).mpr hab, hbT⟩))
  have hclosed : ∀ (a b : V) (p : G.Walk a b),
      (a ∈ Finset.univ \ (S ∪ {z}) ∨ a ∈ G.neighborFinset w0) →
      (b ∈ Finset.univ \ (S ∪ {z}) ∨ b ∈ G.neighborFinset w0) := by
    intro a b p
    induction p with
    | nil => intro h; exact h
    | @cons a b c hadj rest ih =>
        intro ha
        exact ih (hstep a b ha hadj)
  have hnonempty : ∃ b0, b0 ∉ Finset.univ \ (S ∪ {z}) ∧ b0 ∉ G.neighborFinset w0 := by
    by_contra hcon
    have hcover : (Finset.univ : Finset V) ⊆
        (Finset.univ \ (S ∪ {z})) ∪ G.neighborFinset w0 := by
      intro q _
      by_contra hq
      simp only [Finset.mem_union, not_or] at hq
      exact hcon ⟨q, hq.1, hq.2⟩
    have hc := Finset.card_le_card hcover
    rw [Finset.card_univ, hr] at hc
    have h2 := Finset.card_union_le (Finset.univ \ (S ∪ {z})) (G.neighborFinset w0)
    rw [hW6, hN0card] at h2
    omega
  obtain ⟨b0, hb0W, hb0N⟩ := hnonempty
  obtain ⟨p⟩ := hConn w0 b0
  rcases hclosed w0 b0 p (Or.inl hw0) with h | h
  · exact hb0W h
  · exact hb0N h

/-! ### 6. A big vertex `a ∈ S` with `d_a = 5`, and its pairwise-intersecting `M_w` -/

/-- **Some `s ∈ S` has `d_s = 5`** (since `Σ_S d_s ≥ 21` and all `d_s ≤ 5`). -/
theorem s4w30_k5_exists_big (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v) (hdz : G.degree z < 4)
    (hConn : G.Connected)
    (S : Finset V) (hzS : z ∉ S) (hS5 : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12)
    (hno3 : S4W19NoStar3 G) :
    ∃ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card = 5 := by
  classical
  have hsum := s4w30_k5_sum_ge G z hrest S hzS hS5 f hf hno hr
  have hdz3 := s4w30_k5_dz_le3 G z S hdz
  have hsplit : ∑ t ∈ S ∪ {z}, (G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z}))).card
      = (∑ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card)
        + (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card := by
    rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr hzS), Finset.sum_singleton]
  rw [hsplit] at hsum
  have hle5 : ∀ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 5 :=
    fun s hs => s4w30_k5_d_le5 G z hrest hdz hConn S hzS hS5 f hf hno hr hno3 s hs
  by_contra hcon
  push_neg at hcon
  have hle4 : ∀ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 4 := by
    intro s hs
    have h1 := hle5 s hs
    have h2 : (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card ≠ 5 := hcon s hs
    omega
  have hSsum : ∑ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 20 := by
    calc ∑ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card
        ≤ ∑ _s ∈ S, (4 : ℕ) := Finset.sum_le_sum hle4
      _ = 4 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = 20 := by rw [hS5]
  omega

/-- For a big `a` (`d_a = 5`): the `M_w` of two distinct `W`-neighbours of `a` intersect. -/
theorem s4w30_k5_big_M_inter (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) (hzS : z ∉ S) (hS5 : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12)
    (hno3 : S4W19NoStar3 G)
    (a : V) (ha : a ∈ S)
    (hda : (G.neighborFinset a ∩ (Finset.univ \ (S ∪ {z}))).card = 5)
    (v : V) (hv : v ∈ Finset.univ \ (S ∪ {z})) (hav : G.Adj a v)
    (w : V) (hw : w ∈ Finset.univ \ (S ∪ {z})) (haw : G.Adj a w) (hvw : v ≠ w) :
    (s4w30_M G z S v ∩ s4w30_M G z S w).Nonempty := by
  classical
  have h := s4w30_k5_S_compl G z S hzS hS5 f hf hno hr hno3 a ha v hv hav w hw haw hvw
  rw [hda] at h
  have hpos : 0 < ((s4w30_M G z S v ∩ s4w30_M G z S w)
      \ (G.neighborFinset a ∩ (S ∪ {z}))).card := by omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
  exact ⟨t, (Finset.mem_sdiff.mp ht).1⟩

/-- For a big `a` (`d_a = 5`) and `w ∈ N(a) ∩ W`: `|N(w) ∩ T| <= 5`. -/
theorem s4w30_k5_big_e_le5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) (hzS : z ∉ S) (hS5 : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12)
    (hno3 : S4W19NoStar3 G)
    (a : V) (ha : a ∈ S)
    (hda : (G.neighborFinset a ∩ (Finset.univ \ (S ∪ {z}))).card = 5)
    (w : V) (hw : w ∈ Finset.univ \ (S ∪ {z})) (haw : G.Adj a w) :
    (G.neighborFinset w ∩ (S ∪ {z})).card ≤ 5 := by
  classical
  have hW6 := s4w30_Wcard5 z S hzS hS5 hr
  have hT6 := s4w30_Tcard5 z S hzS hS5
  have hAsub : G.neighborFinset a ∩ (Finset.univ \ (S ∪ {z}))
      ⊆ Finset.univ \ (S ∪ {z}) := Finset.inter_subset_right
  have hcarddiff : ((Finset.univ \ (S ∪ {z}))
      \ (G.neighborFinset a ∩ (Finset.univ \ (S ∪ {z})))).card = 1 := by
    have h := Finset.card_sdiff_add_card_inter (Finset.univ \ (S ∪ {z}))
      (G.neighborFinset a ∩ (Finset.univ \ (S ∪ {z})))
    rw [Finset.inter_eq_right.mpr hAsub, hW6, hda] at h
    omega
  obtain ⟨w0, hw0eq⟩ := Finset.card_eq_one.mp hcarddiff
  have hw0mem : w0 ∈ (Finset.univ \ (S ∪ {z}))
      \ (G.neighborFinset a ∩ (Finset.univ \ (S ∪ {z}))) := by
    rw [hw0eq]; exact Finset.mem_singleton_self w0
  have hother : ∀ q ∈ G.neighborFinset a ∩ (Finset.univ \ (S ∪ {z})), q ≠ w0 := by
    intro q hq hqe
    rw [hqe] at hq
    exact (Finset.mem_sdiff.mp hw0mem).2 hq
  have hwA : w ∈ G.neighborFinset a ∩ (Finset.univ \ (S ∪ {z})) :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a w).mpr haw, hw⟩
  have hcard2 : 2 ≤ (G.neighborFinset a ∩ (Finset.univ \ (S ∪ {z}))).card := by omega
  obtain ⟨v, hvA, hvw⟩ : ∃ v ∈ G.neighborFinset a ∩ (Finset.univ \ (S ∪ {z})), v ≠ w := by
    by_contra hcon
    push_neg at hcon
    have hsub : G.neighborFinset a ∩ (Finset.univ \ (S ∪ {z})) ⊆ {w} := by
      intro q hq; rw [Finset.mem_singleton]; exact hcon q hq
    have hc := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hc
    omega
  have hvW : v ∈ Finset.univ \ (S ∪ {z}) := (Finset.mem_inter.mp hvA).2
  have hav : G.Adj a v := (G.mem_neighborFinset a v).mp (Finset.mem_inter.mp hvA).1
  have hne := s4w30_k5_big_M_inter G z S hzS hS5 f hf hno hr hno3 a ha hda
    v hvW hav w hw haw hvw
  obtain ⟨t, ht⟩ := hne
  have htT : t ∈ S ∪ {z} := (Finset.mem_sdiff.mp (Finset.mem_inter.mp ht).2).1
  have htn : t ∉ G.neighborFinset w := (Finset.mem_sdiff.mp (Finset.mem_inter.mp ht).2).2
  have hsub : G.neighborFinset w ∩ (S ∪ {z}) ⊆ (S ∪ {z}).erase t := by
    intro q hq
    rw [Finset.mem_erase]
    exact ⟨fun hqe => by
      have h1 := (Finset.mem_inter.mp hq).1
      rw [hqe] at h1
      exact htn h1, (Finset.mem_inter.mp hq).2⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem htT, hT6] at hc
  omega

/-! ### 7. The `hstar3` interface for the `n = 12`, `|S| = 5` cell -/

/-- **`hstar3` witness for `n = 12`, `|S| = 5`** from the remaining core contradiction
`hcontra` (which takes the socket hypotheses + `S4W19NoStar3 G` to `False`). -/
theorem s4w30_k5_witness_of_contra (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (hcontra : ∀ (S : Finset V), z ∉ S → S.card = 5 →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      Fintype.card V = 12 → S4W19NoStar3 G → False) :
    ∀ (S : Finset V), z ∉ S → S.card = 5 →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      Fintype.card V = 12 →
      ∃ (u v w : V), G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
        11 ≤ ((insert u (insert v ({w} : Finset V))).biUnion (fun x => closedN G x)).card := by
  intro S hzS hS5 f hf hno hr
  by_contra hcon
  apply hcontra S hzS hS5 f hf hno hr
  intro u v w huv huw hvw
  by_contra hgt
  push_neg at hgt
  exact hcon ⟨u, v, w, huv, huw, hvw, by omega⟩

theorem s4w30_k5_hstar3_of_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V)
    (hcontra : ∀ (S : Finset V), z ∉ S → S.card = 5 →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V = 12 → S4W19NoStar3 G → False) :
    ∀ (S : Finset V), z ∉ S → S.card = 5 →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V = 12 →
      ∃ (u v w : V), G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
        11 ≤ ((insert u (insert v ({w} : Finset V))).biUnion (fun x => closedN G x)).card := by
  intro S hzS hS5 f hf hno hconn hr
  by_contra hcon
  apply hcontra S hzS hS5 f hf hno hconn hr
  intro u v w huv huw hvw
  by_contra hgt
  push_neg at hgt
  exact hcon ⟨u, v, w, huv, huw, hvw, by omega⟩

/-- `¬ S4W19NoStar3 G` form of the `n = 12`, `|S| = 5` cell, from `hcontra`. -/
theorem s4w30_k5_noStar3_false_of_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V)
    (hcontra : ∀ (S : Finset V), z ∉ S → S.card = 5 →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V = 12 → S4W19NoStar3 G → False) :
    ∀ (S : Finset V), z ∉ S → S.card = 5 →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V = 12 → ¬ S4W19NoStar3 G :=
  fun S hzS hS5 f hf hno hconn hr hno3 => hcontra S hzS hS5 f hf hno hconn hr hno3

#print axioms WOWII190.s4w30_k5_no_WW
#print axioms WOWII190.s4w30_k5_deg_eq_T
#print axioms WOWII190.s4w30_k5_sum_ge
#print axioms WOWII190.s4w30_k5_S_star
#print axioms WOWII190.s4w30_k5_W_star
#print axioms WOWII190.s4w30_k5_S_compl
#print axioms WOWII190.s4w30_k5_W_compl
#print axioms WOWII190.s4w30_k5_dz_le3
#print axioms WOWII190.s4w30_k5_d_le5
#print axioms WOWII190.s4w30_k5_exists_big
#print axioms WOWII190.s4w30_k5_big_M_inter
#print axioms WOWII190.s4w30_k5_big_e_le5
#print axioms WOWII190.s4w30_k5_witness_of_contra
#print axioms WOWII190.s4w30_k5_hstar3_of_contra
#print axioms WOWII190.s4w30_k5_noStar3_false_of_contra

end WOWII190
