import WOWII190.DelZ_SmallDelta_A1

/-!
# DelZ_SmallDelta.lean

Completes `2s + 1 ≤ n ≤ 2s + 4` (`Δ ∈ {1, 2, 3, 4}`, `s ≥ 19`) for non-1-tough `G - z`
and proves the UNCONDITIONAL master theorem `delZ_close_ge19` (ALL `s ≥ 19`, ALL `n`, NO `IsOneTough`!).
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If at most one vertex has degree `< t`, then `t ≤ secondSmallestDegree G`. -/
theorem le_secondSmallestDegree_of_card_le_one [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ}
    (h : (Finset.univ.filter fun v : V => G.degree v < t).card ≤ 1) :
    t ≤ secondSmallestDegree G := by
  by_contra hcon
  push Not at hcon
  let ds := degreeSequence G
  have hlen : 2 ≤ ds.length := by
    simpa [ds, degreeSequence] using Nat.succ_le_of_lt (Fintype.one_lt_card (α := V))
  obtain ⟨a, b, tail, hds⟩ : ∃ a b tail, ds = a :: b :: tail := by
    cases hh : ds with
    | nil => simp [hh] at hlen
    | cons a rest =>
      cases hrest : rest with
      | nil => simp [hh, hrest] at hlen
      | cons b tail => exact ⟨a, b, tail, rfl⟩
  have hb : secondSmallestDegree G = b := by simp [secondSmallestDegree, ds, hds]
  rw [hb] at hcon
  have hsorted : ds.Pairwise (· ≤ ·) := by simp [ds, degreeSequence]
  rw [hds] at hsorted
  have hab : a ≤ b := (List.pairwise_cons.mp hsorted).1 b (by simp)
  have hfilt : (Finset.univ.filter fun v : V => G.degree v < t).card =
      (ds.filter (· < t)).length := by
    have h1 : (Finset.univ.filter fun v : V => G.degree v < t).card =
        Multiset.card ((Finset.univ.val.map fun v : V => G.degree v).filter (· < t)) := by
      rw [← Finset.card_val, Finset.filter_val, Multiset.filter_map, Multiset.card_map]; rfl
    have hcoe : (↑ds : Multiset ℕ) = Finset.univ.val.map (fun v : V => G.degree v) := by
      simp [ds, degreeSequence]
    rw [h1, ← hcoe]; simp
  have hcount : 2 ≤ (ds.filter (· < t)).length := by
    have ha : a < t := by omega
    have hb' : b < t := hcon
    rw [hds]
    have hstep : (a :: b :: tail).filter (· < t) = a :: b :: (tail.filter (· < t)) := by
      simp [ha, hb']
    rw [hstep]; simp only [List.length_cons]; omega
  omega

lemma delZ_smallDelta_k_mid_absurd (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) {s Δ : ℕ} (hs : 8 ≤ s) (hΔ4 : Δ ≤ 4)
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hlo : 2 ≤ S.card) (hhi : S.card ≤ s - 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    False := by
  classical
  let k := S.card
  let fib : Fin (k + 1) → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (k + 1))) fib := by
    intro i _ j _ hij; change Disjoint (fib i) (fib j); rw [Finset.disjoint_left]
    intro w hw1 hw2; simp only [fib, mem_filter, mem_univ, true_and] at hw1 hw2
    exact hij (hw1.choose_spec.symm.trans hw2.choose_spec)
  have hfib_lb : ∀ i : Fin (k + 1), s - k ≤ (fib i).card := fun i => by
    obtain ⟨u, hu⟩ := hf i
    have hui : u.1 ∈ fib i := mem_filter.mpr ⟨mem_univ u.1, u.2, hu⟩
    have hsub : G.neighborFinset u.1 ⊆ (fib i).erase u.1 ∪ insert z S := fun x hx => by
      have hadj := (G.mem_neighborFinset u.1 x).mp hx
      by_cases hxz : x = z
      · rw [hxz]; exact mem_union_right _ (mem_insert_self z S)
      · by_cases hxS : x ∈ S
        · exact mem_union_right _ (mem_insert_of_mem hxS)
        · refine mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, ?_⟩)
          exact mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno u ⟨x, hxz, hxS⟩ hadj).symm.trans hu⟩
    have h1 := card_le_card hsub
    have h2 := card_union_le ((fib i).erase u.1) (insert z S)
    rw [card_erase_of_mem hui, card_insert_of_notMem hzS] at h2
    have hdeg := hrest u.1 u.2.1; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hkc : k = S.card := rfl; omega
  have hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    simp only [mem_biUnion, mem_univ, true_and, fib, mem_filter] at hw1
    obtain ⟨_, ⟨hwz, hwS⟩, _⟩ := hw1
    rcases mem_insert.mp hw2 with hweq | hwS'
    · exact hwz hweq
    · exact hwS hwS'
  have hunion_eq : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
    ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hwz : w = z
    · exact Or.inr (Or.inl hwz)
    · by_cases hwS : w ∈ S
      · exact Or.inr (Or.inr hwS)
      · exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
  have hsum : ∑ i : Fin (k + 1), (fib i).card = 2 * s + Δ - 1 - k := by
    have h := congrArg Finset.card hunion_eq
    rw [card_union_of_disjoint hdisj_zS, card_biUnion hfib_disj, card_insert_of_notMem hzS, card_univ] at h
    have hkc : k = S.card := rfl; omega
  have hmul : (k + 1) * (s - k) ≤ 2 * s + Δ - 1 - k := by
    calc (k + 1) * (s - k) = ∑ _i : Fin (k + 1), (s - k) := by
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ i : Fin (k + 1), (fib i).card := Finset.sum_le_sum fun i _ => hfib_lb i
      _ = 2 * s + Δ - 1 - k := hsum
  have hkc : k = S.card := rfl
  obtain ⟨a, ha⟩ : ∃ a, k = a + 2 := ⟨k - 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, s = a + b + 4 := ⟨s - k - 2, by omega⟩
  have hsk : s - k = b + 2 := by omega
  have hab : 4 ≤ a + b := by omega
  rw [hsk, hb, ha] at hmul
  have h3 : a + 2 + 1 = a + 3 := by omega
  rw [h3] at hmul
  have hstep : 2 * (a + b + 4) + Δ - 1 - (a + 2) ≤ a + 2 * b + 9 := by omega
  have hmul2 : (a + 3) * (b + 2) ≤ a + 2 * b + 9 := by omega
  nlinarith [hmul2, hab, Nat.zero_le a, Nat.zero_le b]

lemma delZ_smallDelta_a2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ}
    (hs : 8 ≤ s) (hn : Fintype.card V = 2 * s + 4)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (hLs : Ls G < 2 * (s : ℝ))
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = s + 1)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (s + 2))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    IsTraceable G := by
  classical
  let fib : Fin (s + 2) → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (s + 2))) fib := by
    intro i _ j _ hij; change Disjoint (fib i) (fib j); rw [Finset.disjoint_left]
    intro w hw1 hw2; simp only [fib, mem_filter, mem_univ, true_and] at hw1 hw2
    exact hij (hw1.choose_spec.symm.trans hw2.choose_spec)
  have hfib_ne : ∀ i : Fin (s + 2), 1 ≤ (fib i).card := fun i => by
    obtain ⟨u, hu⟩ := hf i; exact card_pos.mpr ⟨u.1, mem_filter.mpr ⟨mem_univ u.1, u.2, hu⟩⟩
  let W1 : Finset V := Finset.univ.biUnion fib
  have hunion_eq : W1 ∪ insert z S = Finset.univ := by
    ext w; simp only [W1, mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hwz : w = z
    · exact Or.inr (Or.inl hwz)
    · by_cases hwS : w ∈ S
      · exact Or.inr (Or.inr hwS)
      · exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
  have hdisj_zS : Disjoint W1 (insert z S) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    simp only [W1, mem_biUnion, mem_univ, true_and, fib, mem_filter] at hw1
    obtain ⟨_, ⟨hwz, hwS⟩, _⟩ := hw1
    rcases mem_insert.mp hw2 with hweq | hwS'
    · exact hwz hweq
    · exact hwS hwS'
  have hW1c : W1.card = s + 2 := by
    have h := congrArg Finset.card hunion_eq
    rw [card_union_of_disjoint hdisj_zS, card_insert_of_notMem hzS, card_univ] at h; omega
  have hfib_one : ∀ i : Fin (s + 2), (fib i).card = 1 := fun i => by
    have hsum : ∑ j : Fin (s + 2), (fib j).card = s + 2 := by
      rw [← card_biUnion hfib_disj]; exact hW1c
    have hother : s + 1 ≤ ∑ j ∈ Finset.univ.erase i, (fib j).card := by
      calc s + 1 = ∑ _j ∈ Finset.univ.erase i, 1 := by
            rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, smul_eq_mul, mul_one]; simp
        _ ≤ _ := Finset.sum_le_sum fun j _ => hfib_ne j
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i)
    have htot : (fib i).card + ∑ j ∈ Finset.univ.erase i, (fib j).card = s + 2 := by rw [hsplit]; exact hsum
    have h1 := hfib_ne i; omega
  have hzW1 : z ∉ W1 := fun h => (Finset.disjoint_left.mp hdisj_zS) h (mem_insert_self z S)
  have hdisjSW1 : Disjoint S W1 := by
    rw [Finset.disjoint_left]; intro x hxS hxW
    exact (Finset.disjoint_left.mp hdisj_zS) hxW (mem_insert_of_mem hxS)
  have hpart : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W1 := fun v => by
    have := hunion_eq ▸ mem_univ v
    rcases mem_union.mp this with hW | hzS'
    · exact Or.inr (Or.inr hW)
    · rcases mem_insert.mp hzS' with hveq | hS
      · exact Or.inl hveq
      · exact Or.inr (Or.inl hS)
  have hW1_nbr : ∀ w ∈ W1, G.neighborFinset w ⊆ insert z S := fun w hw => by
    obtain ⟨i, _, hwi⟩ := mem_biUnion.mp hw
    obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hwi).2
    intro x hx; have hadj := (G.mem_neighborFinset w x).mp hx
    by_cases hxz : x = z
    · rw [hxz]; exact mem_insert_self z S
    · by_cases hxS : x ∈ S
      · exact mem_insert_of_mem hxS
      · exfalso
        have hxi : x ∈ fib i := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩
        have hpair : ({w, x} : Finset V) ⊆ fib i := fun y hy => by
          rcases mem_insert.mp hy with hyeq | hy'
          · rw [hyeq]; exact hwi
          · rw [mem_singleton.mp hy']; exact hxi
        have := card_le_card hpair; rw [card_pair hadj.ne, hfib_one i] at this; omega
  have hW1_degS : ∀ w ∈ W1, s - 1 ≤ (G.neighborFinset w ∩ S).card := fun w hw => by
    have hsub : G.neighborFinset w ⊆ insert z (G.neighborFinset w ∩ S) := fun x hx => by
      rcases mem_insert.mp (hW1_nbr w hw hx) with hxz | hxS
      · rw [hxz]; exact mem_insert_self z _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩)
    have h1 := card_le_card hsub; have h2 := card_insert_le (a := z) (s := G.neighborFinset w ∩ S)
    have hdeg := hrest w (fun h => hzW1 (by rw [← h]; exact hw)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hW1_degS_nz : ∀ w ∈ W1, ¬ G.Adj z w → s ≤ (G.neighborFinset w ∩ S).card := fun w hw hnz => by
    have hsub : G.neighborFinset w ⊆ G.neighborFinset w ∩ S := fun x hx => by
      rcases mem_insert.mp (hW1_nbr w hw hx) with hxz | hxS
      · exact absurd (by rw [← hxz]; exact ((G.mem_neighborFinset w x).mp hx).symm) hnz
      · exact mem_inter.mpr ⟨hx, hxS⟩
    have h1 := card_le_card hsub
    have hdeg := hrest w (fun h => hzW1 (by rw [← h]; exact hw)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hW1_miss_nz : ∀ w ∈ W1, ¬ G.Adj z w → (S.filter (fun x => ¬ G.Adj x w)).card ≤ 1 := fun w hw hnz => by
    have h1 := hW1_degS_nz w hw hnz
    have h2 : S.filter (fun x => G.Adj x w) = G.neighborFinset w ∩ S := by
      ext x; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
    have h3 := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => G.Adj x w)
    rw [h2] at h3; omega
  have hW1_miss_z : ∀ w ∈ W1, (S.filter (fun x => ¬ G.Adj x w)).card ≤ 2 := fun w hw => by
    have h1 := hW1_degS w hw
    have h2 : S.filter (fun x => G.Adj x w) = G.neighborFinset w ∩ S := by
      ext x; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
    have h3 := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => G.Adj x w)
    rw [h2] at h3; omega
  by_cases hNzW : ∃ z1 ∈ W1, G.Adj z z1
  · obtain ⟨z1, hz1W, hzz1⟩ := hNzW
    let W' := W1.erase z1
    have hW'c : W'.card = s + 1 := by rw [card_erase_of_mem hz1W]; omega
    have hdisjSW' : Disjoint S W' := Disjoint.mono_right (erase_subset z1 W1) hdisjSW1
    by_cases hS3 : ∀ x ∈ S, 3 ≤ (G.neighborFinset x ∩ W').card
    · have hore : ∀ x ∈ S, ∀ y ∈ W', ¬ G.Adj x y → (s + 1) + 1 ≤ (G.neighborFinset x ∩ W').card + (G.neighborFinset y ∩ S).card :=
        fun x hx y hy _ => by have h1 := hS3 x hx; have h2 := hW1_degS y (mem_erase.mp hy).2; omega
      obtain ⟨fx, fy, hfx_inj, hfy_inj, hfx_S, hfy_W', hs1, hs2⟩ :=
        bipartite_hamCycle_of_ore G S W' hdisjSW' (k := s + 1) (by omega) hScard hW'c hore
      have hfx_surj : ∀ y ∈ S, ∃ i : Fin (s + 1), fx i = y := fun y hy => by
        have hsub : Finset.univ.image fx ⊆ S := fun x hx => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hfx_S i
        have heq : Finset.univ.image fx = S :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hfx_inj, Finset.card_univ, Fintype.card_fin, hScard])
        have hmem : y ∈ Finset.univ.image fx := by rw [heq]; exact hy
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
        exact ⟨i, hi⟩
      obtain ⟨x0, hx0⟩ := card_pos.mp (by have := hW1_degS z1 hz1W; omega : 0 < (G.neighborFinset z1 ∩ S).card)
      obtain ⟨r, hfxr⟩ := hfx_surj x0 (mem_inter.mp hx0).2
      have hadj_z1r : G.Adj z1 (fx r) := hfxr ▸ (G.mem_neighborFinset z1 x0).mp (mem_inter.mp hx0).1
      obtain ⟨P, hP0, _, hPSW'⟩ := bipartiteCycle_path_xy G S W' hdisjSW' (by omega) fx fy hfx_inj hfy_inj hfx_S hfy_W' hs1 hs2 r
      have hz1_not : ∀ i, P.f i ≠ z1 := fun i h => by
        rcases mem_union.mp (h ▸ hPSW' i) with hS | hW'
        · exact (Finset.disjoint_left.mp hdisjSW1) hS hz1W
        · exact (mem_erase.mp hW').1 rfl
      let Q1 := P.consHead z1 hz1_not (hP0 ▸ hadj_z1r)
      have hz_not : ∀ i, Q1.f i ≠ z := fun i h => by
        dsimp only [Q1, PathVec.consHead] at h
        split_ifs at h
        · exact hzW1 (h ▸ hz1W)
        · rcases mem_union.mp (h ▸ hPSW' _) with hS | hW'
          · exact hzS hS
          · exact hzW1 (mem_erase.mp hW').2
      let Q2 := Q1.consHead z hz_not (by simp [Q1, PathVec.consHead]; exact hzz1)
      exact isTraceable_of_pathVec_card G Q2 (by omega)
    · exfalso; push Not at hS3
      obtain ⟨x0, hx0S, hx0_le2⟩ := hS3
      have hWnZ_c : 3 ≤ (W' \ G.neighborFinset z).card := by
        have h1 : (G.neighborFinset z ∩ W').card ≤ s - 2 := by
          have hs' : G.neighborFinset z ∩ W' ⊆ (G.neighborFinset z).erase z1 := fun w hw =>
            mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hw).2).1, (mem_inter.mp hw).1⟩
          have hc := card_le_card hs'
          rw [card_erase_of_mem ((G.mem_neighborFinset z z1).mpr hzz1), G.card_neighborFinset_eq_degree] at hc; omega
        have hsd : (W' \ G.neighborFinset z).card = W'.card - (G.neighborFinset z ∩ W').card := by
          have : W' \ G.neighborFinset z = W' \ (G.neighborFinset z ∩ W') := by ext y; simp
          rw [this, Finset.card_sdiff_of_subset inter_subset_right]
        omega
      have hb1_ex : 0 < ((W' \ G.neighborFinset z) \ (G.neighborFinset x0 ∩ W')).card := by
        have hsub : (W' \ G.neighborFinset z) ∩ (G.neighborFinset x0 ∩ W') ⊆ G.neighborFinset x0 ∩ W' := inter_subset_right
        have h1 := card_le_card hsub
        have hsd : ((W' \ G.neighborFinset z) \ (G.neighborFinset x0 ∩ W')).card =
            (W' \ G.neighborFinset z).card - ((W' \ G.neighborFinset z) ∩ (G.neighborFinset x0 ∩ W')).card := by
          have : (W' \ G.neighborFinset z) \ (G.neighborFinset x0 ∩ W') =
              (W' \ G.neighborFinset z) \ ((W' \ G.neighborFinset z) ∩ (G.neighborFinset x0 ∩ W')) := by ext y; simp
          rw [this, Finset.card_sdiff_of_subset inter_subset_left]
        omega
      obtain ⟨b1, hb1⟩ := card_pos.mp hb1_ex
      have hb1W' : b1 ∈ W' := (mem_sdiff.mp (mem_sdiff.mp hb1).1).1
      have hb1W : b1 ∈ W1 := (mem_erase.mp hb1W').2
      have hb1nz : ¬ G.Adj z b1 := fun h => (mem_sdiff.mp (mem_sdiff.mp hb1).1).2 ((G.mem_neighborFinset z b1).mpr h)
      have hb1nx0 : ¬ G.Adj x0 b1 := fun h => (mem_sdiff.mp hb1).2 (mem_inter.mpr ⟨(G.mem_neighborFinset x0 b1).mpr h, hb1W'⟩)
      let Nb1 := G.neighborFinset b1 ∩ S
      have hNb1_eq : Nb1 = S.erase x0 := by
        have hsub : Nb1 ⊆ S.erase x0 := fun x hx =>
          mem_erase.mpr ⟨fun h => hb1nx0 (by rw [← h]; exact ((G.mem_neighborFinset b1 x).mp (mem_inter.mp hx).1).symm), (mem_inter.mp hx).2⟩
        have h1 := hW1_degS_nz b1 hb1W hb1nz
        have hNb1c : Nb1.card = (G.neighborFinset b1 ∩ S).card := rfl
        exact Finset.eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hx0S]; omega)
      have hNb1c : Nb1.card = s := by rw [hNb1_eq, card_erase_of_mem hx0S]; omega
      let T0 := Nb1 ∩ G.neighborFinset x0
      have hT0c : s - 4 ≤ T0.card := by
        have hT0eq : T0.card = (Nb1 ∩ G.neighborFinset x0).card := rfl
        have hsub : G.neighborFinset x0 ⊆ insert z (insert z1 ((G.neighborFinset x0 ∩ W') ∪ T0)) := fun y hy => by
          have hadj := (G.mem_neighborFinset x0 y).mp hy
          rcases hpart y with hyeq | hyS | hyW
          · rw [hyeq]; exact mem_insert_self z _
          · refine mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨?_, hy⟩)))
            rw [hNb1_eq]; exact mem_erase.mpr ⟨hadj.ne.symm, hyS⟩
          · by_cases hyz1 : y = z1
            · rw [hyz1]; exact mem_insert_of_mem (mem_insert_self z1 _)
            · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨hy, mem_erase.mpr ⟨hyz1, hyW⟩⟩)))
        have h1 := card_le_card hsub
        have h2 := card_insert_le (a := z) (s := insert z1 ((G.neighborFinset x0 ∩ W') ∪ T0))
        have h3 := card_insert_le (a := z1) (s := (G.neighborFinset x0 ∩ W') ∪ T0)
        have h4 := card_union_le (G.neighborFinset x0 ∩ W') T0
        have hdeg := hrest x0 (fun h => hzS (by rw [← h]; exact hx0S)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
      let Bz := W1.filter (fun w => G.Adj z w)
      have hBzc : Bz.card ≤ s - 1 := by
        have hBz_eq : Bz.card = (W1.filter (fun w => G.Adj z w)).card := rfl
        have hsub : Bz ⊆ G.neighborFinset z := fun w hw => (G.mem_neighborFinset z w).mpr (mem_filter.mp hw).2
        have h1 := card_le_card hsub; rw [G.card_neighborFinset_eq_degree] at h1; omega
      have hBz_miss : ∀ w ∈ Bz, (Nb1.filter (fun x => ¬ G.Adj x w)).card ≤ 2 := fun w hw =>
        le_trans (card_le_card (Finset.filter_subset_filter _ inter_subset_right)) (hW1_miss_z w (mem_filter.mp hw).1)
      obtain ⟨x1, hx1T0, x2, hx2N, hx12, hM0⟩ := exists_ordered_pair_avg G T0 Nb1 Bz inter_subset_left (r := 2) (m := 0) hBz_miss (by
        have h1 : Bz.card * 2 ≤ (s - 1) * 2 := Nat.mul_le_mul_right 2 hBzc
        have h2 : 4 * (s - 1) ≤ T0.card * (Nb1.card - 1) := Nat.mul_le_mul (by omega) (by omega)
        omega)
      have hx1N : x1 ∈ Nb1 := (mem_inter.mp hx1T0).1
      have hx1x0 : G.Adj x0 x1 := (G.mem_neighborFinset x0 x1).mp (mem_inter.mp hx1T0).2
      have hx1S : x1 ∈ S := (mem_inter.mp hx1N).2
      have hx2S : x2 ∈ S := (mem_inter.mp hx2N).2
      have hx1b1 : G.Adj b1 x1 := (G.mem_neighborFinset b1 x1).mp (mem_inter.mp hx1N).1
      have hx2b1 : G.Adj b1 x2 := (G.mem_neighborFinset b1 x2).mp (mem_inter.mp hx2N).1
      have hW1_dom : ∀ w ∈ W1, G.Adj x1 w ∨ G.Adj x2 w := fun w hw => by
        by_cases hwz : G.Adj z w
        · have hwB : w ∈ Bz := mem_filter.mpr ⟨hw, hwz⟩
          by_contra h; push Not at h
          have hpos : 0 < (Bz.filter (fun b => ¬ G.Adj x1 b ∧ ¬ G.Adj x2 b)).card :=
            card_pos.mpr ⟨w, mem_filter.mpr ⟨hwB, h⟩⟩
          omega
        · by_contra h; push Not at h
          have hsub : ({x1, x2} : Finset V) ⊆ S.filter (fun x => ¬ G.Adj x w) := fun y hy => by
            rcases mem_insert.mp hy with hyeq | hy'
            · rw [hyeq]; exact mem_filter.mpr ⟨hx1S, h.1⟩
            · rw [mem_singleton.mp hy']; exact mem_filter.mpr ⟨hx2S, h.2⟩
          have hc := card_le_card hsub; rw [card_pair hx12] at hc; have hm := hW1_miss_nz w hw hwz; omega
      let D : Finset V := insert z1 (insert x2 (insert x1 ({b1} : Finset V)))
      have hD_card : D.card ≤ 4 := by
        have h1 := card_insert_le (a := z1) (s := insert x2 (insert x1 ({b1} : Finset V)))
        have h2 := card_insert_le (a := x2) (s := insert x1 ({b1} : Finset V))
        have h3 := card_insert_le (a := x1) (s := ({b1} : Finset V))
        rw [card_singleton] at h3; dsimp only [D]; omega
      have hD_conn : IsConnectedSet G D := by
        have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1) hx1b1.symm
        have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self b1)) hx2b1.symm
        rcases hW1_dom z1 hz1W with ha1 | ha2
        · exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_self x1 _)) ha1.symm
        · exact isConnectedSet_insert_of_adj G h2 (mem_insert_self x2 _) ha2.symm
      have hD_dom : IsDomSet G D := by
        intro v
        rcases hpart v with hveq | hvS | hvW
        · exact ⟨z1, mem_insert_self z1 _, by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z z1).mpr hzz1)⟩
        · by_cases hvx0 : v = x0
          · exact ⟨x1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self x1 _)),
              by rw [hvx0]; exact mem_insert_of_mem ((G.mem_neighborFinset x0 x1).mpr hx1x0)⟩
          · have hvN : v ∈ Nb1 := by rw [hNb1_eq]; exact mem_erase.mpr ⟨hvx0, hvS⟩
            exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1))),
              mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr ((G.mem_neighborFinset b1 v).mp (mem_inter.mp hvN).1).symm)⟩
        · rcases hW1_dom v hvW with ha1 | ha2
          · exact ⟨x1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self x1 _)), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr ha1.symm)⟩
          · exact ⟨x2, mem_insert_of_mem (mem_insert_self x2 _), mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr ha2.symm)⟩
      have hls := ls_ge_of_cds G D hD_conn hD_dom
      have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
      linarith
  · exfalso; push Not at hNzW
    obtain ⟨b1, hb1W⟩ := card_pos.mp (by omega : 0 < W1.card)
    have hz_ne : (G.neighborFinset z).Nonempty := by
      obtain ⟨p⟩ := hConn z b1
      cases p with
      | nil => exact absurd hb1W hzW1
      | cons hzw _ => exact ⟨_, (G.mem_neighborFinset z _).mpr hzw⟩
    obtain ⟨vz, hvzN⟩ := hz_ne
    have hvz_adj : G.Adj z vz := (G.mem_neighborFinset z vz).mp hvzN
    have hvzS : vz ∈ S := by
      rcases hpart vz with hveq | hS | hW
      · exact absurd (hveq ▸ hvz_adj) G.irrefl
      · exact hS
      · exact absurd hvz_adj (hNzW vz hW)
    have hpair_dom_W1 : ∀ x1 ∈ S, ∀ x2 ∈ S, x1 ≠ x2 → ∀ w ∈ W1, G.Adj x1 w ∨ G.Adj x2 w := fun x1 hx1 x2 hx2 hne w hw => by
      by_contra h; push Not at h
      have hsub : ({x1, x2} : Finset V) ⊆ S.filter (fun x => ¬ G.Adj x w) := fun y hy => by
        rcases mem_insert.mp hy with hyeq | hy'
        · rw [hyeq]; exact mem_filter.mpr ⟨hx1, h.1⟩
        · rw [mem_singleton.mp hy']; exact mem_filter.mpr ⟨hx2, h.2⟩
      have hc := card_le_card hsub; rw [card_pair hne] at hc; have hm := hW1_miss_nz w hw (hNzW w hw); omega
    let Nb1 := G.neighborFinset b1 ∩ S
    have hNb1c : s ≤ Nb1.card := hW1_degS_nz b1 hb1W (hNzW b1 hb1W)
    by_cases hvzN' : vz ∈ Nb1
    · obtain ⟨x2, hx2⟩ := card_pos.mp (by rw [card_erase_of_mem hvzN']; omega : 0 < (Nb1.erase vz).card)
      have hx2N : x2 ∈ Nb1 := (mem_erase.mp hx2).2; have hx2ne : x2 ≠ vz := (mem_erase.mp hx2).1
      have hx2S : x2 ∈ S := (mem_inter.mp hx2N).2
      have h1_conn : IsConnectedSet G (insert x2 (insert vz ({b1} : Finset V))) := by
        have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1)
          ((G.mem_neighborFinset b1 vz).mp (mem_inter.mp hvzN').1).symm
        exact isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self b1))
          ((G.mem_neighborFinset b1 x2).mp (mem_inter.mp hx2N).1).symm
      by_cases hSN : S ⊆ Nb1
      · let D : Finset V := insert x2 (insert vz ({b1} : Finset V))
        have hD_card : D.card ≤ 4 := by
          have h1 := card_insert_le (a := x2) (s := insert vz ({b1} : Finset V))
          have h2 := card_insert_le (a := vz) (s := ({b1} : Finset V))
          rw [card_singleton] at h2; dsimp only [D]; omega
        have hD_dom : IsDomSet G D := by
          intro v
          rcases hpart v with hveq | hvS | hvW
          · exact ⟨vz, mem_insert_of_mem (mem_insert_self vz _), by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z vz).mpr hvz_adj)⟩
          · exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1)),
              mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr ((G.mem_neighborFinset b1 v).mp (mem_inter.mp (hSN hvS)).1).symm)⟩
          · rcases hpair_dom_W1 x2 hx2S vz hvzS hx2ne v hvW with ha1 | ha2
            · exact ⟨x2, mem_insert_self x2 _, mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr ha1.symm)⟩
            · exact ⟨vz, mem_insert_of_mem (mem_insert_self vz _), mem_insert_of_mem ((G.mem_neighborFinset v vz).mpr ha2.symm)⟩
        have hls := ls_ge_of_cds G D h1_conn hD_dom
        have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
        linarith
      · obtain ⟨s0, hs0S, hs0nN⟩ := Finset.not_subset.mp hSN
        have hs0_uniq : ∀ x ∈ S, x ≠ s0 → x ∈ Nb1 := fun x hx hne => by
          by_contra hxn
          have hsub : ({x, s0} : Finset V) ⊆ S \ Nb1 := fun y hy => by
            rcases mem_insert.mp hy with hyeq | hy'
            · rw [hyeq]; exact mem_sdiff.mpr ⟨hx, hxn⟩
            · rw [mem_singleton.mp hy']; exact mem_sdiff.mpr ⟨hs0S, hs0nN⟩
          have h1 := card_le_card hsub
          rw [card_pair hne] at h1
          have hsub2 : Nb1 ⊆ S := fun y hy => (mem_inter.mp hy).2
          have h2 : (S \ Nb1).card ≤ 1 := by
            rw [Finset.card_sdiff_of_subset hsub2, hScard]; omega
          omega
        have hy_ex : ∃ y, y ≠ z ∧ G.Adj s0 y := by
          have hsub : G.neighborFinset s0 ⊆ insert z ((G.neighborFinset s0).erase z) := fun y hy => by
            by_cases hyz : y = z; rw [hyz]; exact mem_insert_self z _
            exact mem_insert_of_mem (mem_erase.mpr ⟨hyz, hy⟩)
          have h1 := card_le_card hsub; have h2 := card_insert_le (a := z) (s := (G.neighborFinset s0).erase z)
          have hdeg := hrest s0 (fun h => hzS (by rw [← h]; exact hs0S)); rw [← G.card_neighborFinset_eq_degree] at hdeg
          obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < ((G.neighborFinset s0).erase z).card)
          exact ⟨y, (mem_erase.mp hy).1, (G.mem_neighborFinset s0 y).mp (mem_erase.mp hy).2⟩
        obtain ⟨y, hyz, hs0y⟩ := hy_ex
        let D : Finset V := insert y (insert x2 (insert vz ({b1} : Finset V)))
        have hD_card : D.card ≤ 4 := by
          have h1 := card_insert_le (a := y) (s := insert x2 (insert vz ({b1} : Finset V)))
          have h2 := card_insert_le (a := x2) (s := insert vz ({b1} : Finset V))
          have h3 := card_insert_le (a := vz) (s := ({b1} : Finset V))
          rw [card_singleton] at h3; dsimp only [D]; omega
        have hD_conn : IsConnectedSet G D := by
          rcases hpart y with hyeq | hyS | hyW
          · exact absurd hyeq hyz
          · have hyN := hs0_uniq y hyS hs0y.ne.symm
            exact isConnectedSet_insert_of_adj G h1_conn (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1)))
              ((G.mem_neighborFinset b1 y).mp (mem_inter.mp hyN).1).symm
          · rcases hpair_dom_W1 x2 hx2S vz hvzS hx2ne y hyW with ha1 | ha2
            · exact isConnectedSet_insert_of_adj G h1_conn (mem_insert_self x2 _) ha1.symm
            · exact isConnectedSet_insert_of_adj G h1_conn (mem_insert_of_mem (mem_insert_self vz _)) ha2.symm
        have hD_dom : IsDomSet G D := by
          intro v
          rcases hpart v with hveq | hvS | hvW
          · exact ⟨vz, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self vz _)),
              by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z vz).mpr hvz_adj)⟩
          · by_cases hvs0 : v = s0
            · exact ⟨y, mem_insert_self y _, by rw [hvs0]; exact mem_insert_of_mem ((G.mem_neighborFinset s0 y).mpr hs0y)⟩
            · exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1))),
                mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr ((G.mem_neighborFinset b1 v).mp (mem_inter.mp (hs0_uniq v hvS hvs0)).1).symm)⟩
          · rcases hpair_dom_W1 x2 hx2S vz hvzS hx2ne v hvW with ha1 | ha2
            · exact ⟨x2, mem_insert_of_mem (mem_insert_self x2 _), mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr ha1.symm)⟩
            · exact ⟨vz, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self vz _)), mem_insert_of_mem ((G.mem_neighborFinset v vz).mpr ha2.symm)⟩
        have hls := ls_ge_of_cds G D hD_conn hD_dom
        have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
        linarith
    · have hNb1_eq : Nb1 = S.erase vz := by
        have hsub : Nb1 ⊆ S.erase vz := fun x hx => mem_erase.mpr ⟨fun h => hvzN' (by rw [← h]; exact hx), (mem_inter.mp hx).2⟩
        exact Finset.eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hvzS]; omega)
      by_cases hN_adj : ∃ x1 ∈ Nb1, G.Adj vz x1
      · obtain ⟨x1, hx1N, hvzx1⟩ := hN_adj
        have hx1S : x1 ∈ S := (mem_inter.mp hx1N).2
        have hx1ne : x1 ≠ vz := hvzx1.ne.symm
        let D : Finset V := insert vz (insert x1 ({b1} : Finset V))
        have hD_card : D.card ≤ 4 := by
          have h1 := card_insert_le (a := vz) (s := insert x1 ({b1} : Finset V))
          have h2 := card_insert_le (a := x1) (s := ({b1} : Finset V))
          rw [card_singleton] at h2; dsimp only [D]; omega
        have hD_conn : IsConnectedSet G D := by
          have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1)
            ((G.mem_neighborFinset b1 x1).mp (mem_inter.mp hx1N).1).symm
          exact isConnectedSet_insert_of_adj G h1 (mem_insert_self x1 _) hvzx1
        have hD_dom : IsDomSet G D := by
          intro v
          rcases hpart v with hveq | hvS | hvW
          · exact ⟨vz, mem_insert_self vz _, by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z vz).mpr hvz_adj)⟩
          · by_cases hvvz : v = vz
            · exact ⟨vz, mem_insert_self vz _, by rw [hvvz]; exact mem_insert_self vz _⟩
            · have hvN : v ∈ Nb1 := by rw [hNb1_eq]; exact mem_erase.mpr ⟨hvvz, hvS⟩
              exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1)),
                mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr ((G.mem_neighborFinset b1 v).mp (mem_inter.mp hvN).1).symm)⟩
          · rcases hpair_dom_W1 x1 hx1S vz hvzS hx1ne v hvW with ha1 | ha2
            · exact ⟨x1, mem_insert_of_mem (mem_insert_self x1 _), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr ha1.symm)⟩
            · exact ⟨vz, mem_insert_self vz _, mem_insert_of_mem ((G.mem_neighborFinset v vz).mpr ha2.symm)⟩
        have hls := ls_ge_of_cds G D hD_conn hD_dom
        have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
        linarith
      · push Not at hN_adj
        have hsub : G.neighborFinset vz ⊆ insert z (G.neighborFinset vz ∩ W1) := fun y hy => by
          have hadj := (G.mem_neighborFinset vz y).mp hy
          rcases hpart y with hyeq | hyS | hyW
          · rw [hyeq]; exact mem_insert_self z _
          · have hyN : y ∈ Nb1 := by rw [hNb1_eq]; exact mem_erase.mpr ⟨hadj.ne.symm, hyS⟩
            exact absurd hadj (hN_adj y hyN)
          · exact mem_insert_of_mem (mem_inter.mpr ⟨hy, hyW⟩)
        have h1 := card_le_card hsub; have h2 := card_insert_le (a := z) (s := G.neighborFinset vz ∩ W1)
        have hdeg := hrest vz (fun h => hzS (by rw [← h]; exact hvzS)); rw [← G.card_neighborFinset_eq_degree] at hdeg
        obtain ⟨b2, hb2⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset vz ∩ W1).card)
        have hb2W : b2 ∈ W1 := (mem_inter.mp hb2).2
        have hvzb2 : G.Adj vz b2 := (G.mem_neighborFinset vz b2).mp (mem_inter.mp hb2).1
        have hx1_ex : 0 < (Nb1 ∩ G.neighborFinset b2).card := by
          have hsub2 : G.neighborFinset b2 ∩ S ⊆ insert vz (Nb1 ∩ G.neighborFinset b2) := fun y hy => by
            by_cases hyv : y = vz
            · rw [hyv]; exact mem_insert_self vz _
            · refine mem_insert_of_mem (mem_inter.mpr ⟨?_, (mem_inter.mp hy).1⟩)
              rw [hNb1_eq]; exact mem_erase.mpr ⟨hyv, (mem_inter.mp hy).2⟩
          have h3 := card_le_card hsub2; have h4 := card_insert_le (a := vz) (s := Nb1 ∩ G.neighborFinset b2)
          have h5 := hW1_degS_nz b2 hb2W (hNzW b2 hb2W); omega
        obtain ⟨x1, hx1⟩ := card_pos.mp hx1_ex
        have hx1N : x1 ∈ Nb1 := (mem_inter.mp hx1).1
        have hx1S : x1 ∈ S := (mem_inter.mp hx1N).2
        have hx1ne : x1 ≠ vz := fun h => hvzN' (by rw [← h]; exact hx1N)
        have hb2x1 : G.Adj b2 x1 := (G.mem_neighborFinset b2 x1).mp (mem_inter.mp hx1).2
        let D : Finset V := insert vz (insert b2 (insert x1 ({b1} : Finset V)))
        have hD_card : D.card ≤ 4 := by
          have h1' := card_insert_le (a := vz) (s := insert b2 (insert x1 ({b1} : Finset V)))
          have h2' := card_insert_le (a := b2) (s := insert x1 ({b1} : Finset V))
          have h3' := card_insert_le (a := x1) (s := ({b1} : Finset V))
          rw [card_singleton] at h3'; dsimp only [D]; omega
        have hD_conn : IsConnectedSet G D := by
          have h1' := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1)
            ((G.mem_neighborFinset b1 x1).mp (mem_inter.mp hx1N).1).symm
          have h2' := isConnectedSet_insert_of_adj G h1' (mem_insert_self x1 _) hb2x1
          exact isConnectedSet_insert_of_adj G h2' (mem_insert_self b2 _) hvzb2
        have hD_dom : IsDomSet G D := by
          intro v
          rcases hpart v with hveq | hvS | hvW
          · exact ⟨vz, mem_insert_self vz _, by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z vz).mpr hvz_adj)⟩
          · by_cases hvvz : v = vz
            · exact ⟨vz, mem_insert_self vz _, by rw [hvvz]; exact mem_insert_self vz _⟩
            · have hvN : v ∈ Nb1 := by rw [hNb1_eq]; exact mem_erase.mpr ⟨hvvz, hvS⟩
              exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1))),
                mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr ((G.mem_neighborFinset b1 v).mp (mem_inter.mp hvN).1).symm)⟩
          · rcases hpair_dom_W1 x1 hx1S vz hvzS hx1ne v hvW with ha1 | ha2
            · exact ⟨x1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self x1 _)), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr ha1.symm)⟩
            · exact ⟨vz, mem_insert_self vz _, mem_insert_of_mem ((G.mem_neighborFinset v vz).mpr ha2.symm)⟩
        have hls := ls_ge_of_cds G D hD_conn hD_dom
        have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
        linarith

theorem delZ_close_ge19 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ} (hs : 19 ≤ s)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (hLs : Ls G < 2 * (s : ℝ)) :
    IsTraceable G := by
  by_cases hn2s : Fintype.card V ≤ 2 * s
  · have hcard1 : (Finset.univ.filter fun v : V => G.degree v < s).card ≤ 1 := by
      have hsub : (Finset.univ.filter fun v : V => G.degree v < s) ⊆ ({z} : Finset V) := by
        intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv
        rw [mem_singleton]
        by_contra hne
        have := hrest v hne
        omega
      calc (Finset.univ.filter fun v : V => G.degree v < s).card ≤ ({z} : Finset V).card := card_le_card hsub
        _ = 1 := card_singleton z
    have hs_le : s ≤ secondSmallestDegree G := le_secondSmallestDegree_of_card_le_one G hcard1
    exact isTraceable_of_card_le_two_s G hConn rfl (by omega)
  · by_cases hn5 : 2 * s + 5 ≤ Fintype.card V
    · exact delZ_close_ge19_of_card_ge_2s5 G hConn z hs hrest hdz hn5 hLs
    · by_cases htough : IsOneTough (G.induce {v : V | v ≠ z})
      · exact delZ_close_2s1_to_2s4 G hConn z (by omega) hrest hdz (by omega) (by omega) htough hLs
      · set Δ := Fintype.card V - 2 * s with hΔ_def
        have hΔ1 : 1 ≤ Δ := by omega
        have hΔ4 : Δ ≤ 4 := by omega
        have hn_eq : Fintype.card V = 2 * s + Δ := by omega
        unfold IsOneTough at htough; push Not at htough
        obtain ⟨S', hS'_ne, f', hf', hno'⟩ := htough
        let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
        have hzS : z ∉ S := fun h => by
          obtain ⟨⟨x, hx⟩, _, hxeq⟩ := mem_map.mp h; exact hx hxeq
        have hScard_eq : S.card = S'.card := card_map _
        have hS_ne : S.Nonempty := ⟨hS'_ne.choose.1, mem_map.mpr ⟨hS'_ne.choose, hS'_ne.choose_spec, rfl⟩⟩
        have hmem_S : ∀ w : V, (hw : w ≠ z) → (w ∈ S ↔ (⟨w, hw⟩ : {v : V | v ≠ z}) ∈ S') := fun w hw => by
          simp only [S, mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
          exact ⟨fun ⟨a, ha, hmem, heq⟩ => by subst heq; exact hmem, fun h => ⟨w, hw, h, rfl⟩⟩
        let f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1) := fun w =>
          Fin.cast (by omega : S'.card + 1 = S.card + 1)
            (f' ⟨⟨w.1, w.2.1⟩, fun hm => w.2.2 ((hmem_S w.1 w.2.1).mpr hm)⟩)
        have hf : Function.Surjective f := fun i => by
          obtain ⟨⟨⟨v, hv⟩, hvS'⟩, hfv⟩ := hf' (Fin.cast (by omega : S.card + 1 = S'.card + 1) i)
          refine ⟨⟨v, hv, fun hm => hvS' ((hmem_S v hv).mp hm)⟩, ?_⟩
          dsimp only [f]; rw [hfv]; exact Fin.ext (by simp)
        have hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v := fun u v huv => by
          have heq := hno' ⟨⟨u.1, u.2.1⟩, fun hm => u.2.2 ((hmem_S u.1 u.2.1).mpr hm)⟩
            ⟨⟨v.1, v.2.1⟩, fun hm => v.2.2 ((hmem_S v.1 v.2.1).mpr hm)⟩ huv
          dsimp only [f]; rw [heq]
        have hS_ub : S.card ≤ s + 1 := by
          have hsurj_le : S.card + 1 ≤ Fintype.card V - 1 - S.card := by
            have hcard_dom : Fintype.card {w : V // w ≠ z ∧ w ∉ S} = Fintype.card V - 1 - S.card := by
              rw [Fintype.card_subtype]
              have heq : (Finset.univ.filter (fun w : V => w ≠ z ∧ w ∉ S)) = Finset.univ \ insert z S := by
                ext w; simp [mem_sdiff, mem_insert, not_or]
              rw [heq, Finset.card_sdiff_of_subset (subset_univ _), card_univ, card_insert_of_notMem hzS]; omega
            have hle := Fintype.card_le_of_surjective f hf
            rw [Fintype.card_fin, hcard_dom] at hle; exact hle
          omega
        by_cases hk1 : S.card = 1
        · let f2 : {w : V // w ≠ z ∧ w ∉ S} → Fin 2 := fun w => Fin.cast (by omega : S.card + 1 = 2) (f w)
          have hf2 : Function.Surjective f2 := fun i => by
            obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : 2 = S.card + 1) i)
            exact ⟨w, by dsimp only [f2]; rw [hw]; exact Fin.ext (by simp)⟩
          have hno2 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f2 u = f2 v := fun u v huv => by
            dsimp only [f2]; rw [hno u v huv]
          exact delZ_smallDelta_k1 G hConn z (by omega) hΔ1 hΔ4 hn_eq hrest hLs S hzS hk1 f2 hf2 hno2
        · by_cases hmid : S.card ≤ s - 2
          · exfalso
            exact delZ_smallDelta_k_mid_absurd G z (by omega) hΔ4 hn_eq hrest S hzS (by have h := Finset.card_pos.mpr hS_ne; omega) hmid f hf hno
          · by_cases ha0 : S.card = s - 1
            · let f0 : {w : V // w ≠ z ∧ w ∉ S} → Fin s := fun w => Fin.cast (by omega : S.card + 1 = s) (f w)
              have hf0 : Function.Surjective f0 := fun i => by
                obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : s = S.card + 1) i)
                exact ⟨w, by dsimp only [f0]; rw [hw]; exact Fin.ext (by simp)⟩
              have hno0 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f0 u = f0 v := fun u v huv => by
                dsimp only [f0]; rw [hno u v huv]
              exact delZ_smallDelta_a0 G z (by omega) hΔ1 hΔ4 hn_eq hrest hdz hLs S hzS ha0 f0 hf0 hno0
            · by_cases ha1 : S.card = s
              · let f1 : {w : V // w ≠ z ∧ w ∉ S} → Fin (s + 1) := fun w => Fin.cast (by omega : S.card + 1 = s + 1) (f w)
                have hf1 : Function.Surjective f1 := fun i => by
                  obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : s + 1 = S.card + 1) i)
                  exact ⟨w, by dsimp only [f1]; rw [hw]; exact Fin.ext (by simp)⟩
                have hno1 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f1 u = f1 v := fun u v huv => by
                  dsimp only [f1]; rw [hno u v huv]
                exact delZ_smallDelta_a1 G hConn z (by omega) hΔ1 hΔ4 hn_eq hrest hdz hLs S hzS ha1 f1 hf1 hno1
              · have ha2 : S.card = s + 1 := by omega
                have hΔeq4 : Δ = 4 := by
                  have hsurj_le : S.card + 1 ≤ Fintype.card V - 1 - S.card := by
                    have hcard_dom : Fintype.card {w : V // w ≠ z ∧ w ∉ S} = Fintype.card V - 1 - S.card := by
                      rw [Fintype.card_subtype]
                      have heq : (Finset.univ.filter (fun w : V => w ≠ z ∧ w ∉ S)) = Finset.univ \ insert z S := by
                        ext w; simp [mem_sdiff, mem_insert, not_or]
                      rw [heq, Finset.card_sdiff_of_subset (subset_univ _), card_univ, card_insert_of_notMem hzS]; omega
                    have hle := Fintype.card_le_of_surjective f hf
                    rw [Fintype.card_fin, hcard_dom] at hle; exact hle
                  omega
                let f2 : {w : V // w ≠ z ∧ w ∉ S} → Fin (s + 2) := fun w => Fin.cast (by omega : S.card + 1 = s + 2) (f w)
                have hf2 : Function.Surjective f2 := fun i => by
                  obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : s + 2 = S.card + 1) i)
                  exact ⟨w, by dsimp only [f2]; rw [hw]; exact Fin.ext (by simp)⟩
                have hno2 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f2 u = f2 v := fun u v huv => by
                  dsimp only [f2]; rw [hno u v huv]
                exact delZ_smallDelta_a2 G hConn z (by omega) (by omega) hrest hdz hLs S hzS ha2 f2 hf2 hno2


/-- **UNCONDITIONAL closure of `2s + 1 ≤ n ≤ 2s + 4` for `δ(G) < s`** (`s ≥ 14`, NO `IsOneTough`):
if `G` is 1-tough after deleting `z` use `delZ_close_2s1_to_2s4` (`10 ≤ s`);
otherwise the four `DelZ_SmallDelta` engines (`k1`/`k_mid`/`a0`/`a1`/`a2`, all `s ≥ 8`, `a0` needs `14`) close it. -/
theorem delZ_close_2s1_to_2s4_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ} (hs : 14 ≤ s)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (hn_lo : 2 * s + 1 ≤ Fintype.card V)
    (hn_hi : Fintype.card V ≤ 2 * s + 4)
    (hLs : Ls G < 2 * (s : ℝ)) :
    IsTraceable G := by
  by_cases htough : IsOneTough (G.induce {v : V | v ≠ z})
  · exact delZ_close_2s1_to_2s4 G hConn z (by omega) hrest hdz hn_lo hn_hi htough hLs
  · set Δ := Fintype.card V - 2 * s with hΔ_def
    have hΔ1 : 1 ≤ Δ := by omega
    have hΔ4 : Δ ≤ 4 := by omega
    have hn_eq : Fintype.card V = 2 * s + Δ := by omega
    unfold IsOneTough at htough; push Not at htough
    obtain ⟨S', hS'_ne, f', hf', hno'⟩ := htough
    let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hzS : z ∉ S := fun h => by
      obtain ⟨⟨x, hx⟩, _, hxeq⟩ := mem_map.mp h; exact hx hxeq
    have hScard_eq : S.card = S'.card := card_map _
    have hS_ne : S.Nonempty := ⟨hS'_ne.choose.1, mem_map.mpr ⟨hS'_ne.choose, hS'_ne.choose_spec, rfl⟩⟩
    have hmem_S : ∀ w : V, (hw : w ≠ z) → (w ∈ S ↔ (⟨w, hw⟩ : {v : V | v ≠ z}) ∈ S') := fun w hw => by
      simp only [S, mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
      exact ⟨fun ⟨a, ha, hmem, heq⟩ => by subst heq; exact hmem, fun h => ⟨w, hw, h, rfl⟩⟩
    let f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1) := fun w =>
      Fin.cast (by omega : S'.card + 1 = S.card + 1)
        (f' ⟨⟨w.1, w.2.1⟩, fun hm => w.2.2 ((hmem_S w.1 w.2.1).mpr hm)⟩)
    have hf : Function.Surjective f := fun i => by
      obtain ⟨⟨⟨v, hv⟩, hvS'⟩, hfv⟩ := hf' (Fin.cast (by omega : S.card + 1 = S'.card + 1) i)
      refine ⟨⟨v, hv, fun hm => hvS' ((hmem_S v hv).mp hm)⟩, ?_⟩
      dsimp only [f]; rw [hfv]; exact Fin.ext (by simp)
    have hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v := fun u v huv => by
      have heq := hno' ⟨⟨u.1, u.2.1⟩, fun hm => u.2.2 ((hmem_S u.1 u.2.1).mpr hm)⟩
        ⟨⟨v.1, v.2.1⟩, fun hm => v.2.2 ((hmem_S v.1 v.2.1).mpr hm)⟩ huv
      dsimp only [f]; rw [heq]
    have hS_ub : S.card ≤ s + 1 := by
      have hsurj_le : S.card + 1 ≤ Fintype.card V - 1 - S.card := by
        have hcard_dom : Fintype.card {w : V // w ≠ z ∧ w ∉ S} = Fintype.card V - 1 - S.card := by
          rw [Fintype.card_subtype]
          have heq : (Finset.univ.filter (fun w : V => w ≠ z ∧ w ∉ S)) = Finset.univ \ insert z S := by
            ext w; simp [mem_sdiff, mem_insert, not_or]
          rw [heq, Finset.card_sdiff_of_subset (subset_univ _), card_univ, card_insert_of_notMem hzS]; omega
        have hle := Fintype.card_le_of_surjective f hf
        rw [Fintype.card_fin, hcard_dom] at hle; exact hle
      omega
    by_cases hk1 : S.card = 1
    · let f2 : {w : V // w ≠ z ∧ w ∉ S} → Fin 2 := fun w => Fin.cast (by omega : S.card + 1 = 2) (f w)
      have hf2 : Function.Surjective f2 := fun i => by
        obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : 2 = S.card + 1) i)
        exact ⟨w, by dsimp only [f2]; rw [hw]; exact Fin.ext (by simp)⟩
      have hno2 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f2 u = f2 v := fun u v huv => by
        dsimp only [f2]; rw [hno u v huv]
      exact delZ_smallDelta_k1 G hConn z (by omega) hΔ1 hΔ4 hn_eq hrest hLs S hzS hk1 f2 hf2 hno2
    · by_cases hmid : S.card ≤ s - 2
      · exfalso
        exact delZ_smallDelta_k_mid_absurd G z (by omega) hΔ4 hn_eq hrest S hzS (by have h := Finset.card_pos.mpr hS_ne; omega) hmid f hf hno
      · by_cases ha0 : S.card = s - 1
        · let f0 : {w : V // w ≠ z ∧ w ∉ S} → Fin s := fun w => Fin.cast (by omega : S.card + 1 = s) (f w)
          have hf0 : Function.Surjective f0 := fun i => by
            obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : s = S.card + 1) i)
            exact ⟨w, by dsimp only [f0]; rw [hw]; exact Fin.ext (by simp)⟩
          have hno0 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f0 u = f0 v := fun u v huv => by
            dsimp only [f0]; rw [hno u v huv]
          exact delZ_smallDelta_a0 G z (by omega) hΔ1 hΔ4 hn_eq hrest hdz hLs S hzS ha0 f0 hf0 hno0
        · by_cases ha1 : S.card = s
          · let f1 : {w : V // w ≠ z ∧ w ∉ S} → Fin (s + 1) := fun w => Fin.cast (by omega : S.card + 1 = s + 1) (f w)
            have hf1 : Function.Surjective f1 := fun i => by
              obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : s + 1 = S.card + 1) i)
              exact ⟨w, by dsimp only [f1]; rw [hw]; exact Fin.ext (by simp)⟩
            have hno1 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f1 u = f1 v := fun u v huv => by
              dsimp only [f1]; rw [hno u v huv]
            exact delZ_smallDelta_a1 G hConn z (by omega) hΔ1 hΔ4 hn_eq hrest hdz hLs S hzS ha1 f1 hf1 hno1
          · have ha2 : S.card = s + 1 := by omega
            have hΔeq4 : Δ = 4 := by
              have hsurj_le : S.card + 1 ≤ Fintype.card V - 1 - S.card := by
                have hcard_dom : Fintype.card {w : V // w ≠ z ∧ w ∉ S} = Fintype.card V - 1 - S.card := by
                  rw [Fintype.card_subtype]
                  have heq : (Finset.univ.filter (fun w : V => w ≠ z ∧ w ∉ S)) = Finset.univ \ insert z S := by
                    ext w; simp [mem_sdiff, mem_insert, not_or]
                  rw [heq, Finset.card_sdiff_of_subset (subset_univ _), card_univ, card_insert_of_notMem hzS]; omega
                have hle := Fintype.card_le_of_surjective f hf
                rw [Fintype.card_fin, hcard_dom] at hle; exact hle
              omega
            let f2 : {w : V // w ≠ z ∧ w ∉ S} → Fin (s + 2) := fun w => Fin.cast (by omega : S.card + 1 = s + 2) (f w)
            have hf2 : Function.Surjective f2 := fun i => by
              obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : s + 2 = S.card + 1) i)
              exact ⟨w, by dsimp only [f2]; rw [hw]; exact Fin.ext (by simp)⟩
            have hno2 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f2 u = f2 v := fun u v huv => by
              dsimp only [f2]; rw [hno u v huv]
            exact delZ_smallDelta_a2 G hConn z (by omega) (by omega) hrest hdz hLs S hzS ha2 f2 hf2 hno2

end WOWII190
