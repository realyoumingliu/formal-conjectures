import WOWII190.LongestCycle
import WOWII190.JoinTough
import WOWII190.OreTraceable

/-!
# `TheoremA_S3_N12.lean` — `s = 3, δ ≥ 3, n = 12` (cubic) pure proof (0 sorry)

Part 1 building blocks:
1. `no_consecutive_nbr_of_longest`   — wrapper of `max_cycle_no_consec_nbr`
2. `independent_on_cycle_bound`      — `2 * |I| ≤ ℓ` for an independent set in a cycle
3. `isTraceable_of_cycle_and_path_compl` — splice: cycle + complement path → Hamilton path
4. `cubic12_joinK1_oneTough`         — `IsOneTough (JoinK1 G)` for cubic 12-vertex `G`
5. `nontraceable_no_cycle_ge_10`     — cubic 12 non-traceable ⟹ no cycle of length ≥ 10
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. No consecutive neighbors on a longest cycle -/

lemma no_consecutive_nbr_of_longest {G : SimpleGraph V} [DecidableRel G.Adj]
    {ℓ : ℕ} (C : CycleVec G ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec G ℓ'))
    {x : V} (hx : x ∉ C.verts) (i : Fin ℓ) :
    ¬ (G.Adj x (C.f i) ∧ G.Adj x (C.f (nextIdx i))) := by
  intro h
  exact max_cycle_no_consec_nbr C hmax hx i h.1 h.2

/-! ## 2. Independent set in a cycle has size at most `ℓ / 2` -/

private lemma nextIdx_injective {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : Function.Injective (nextIdx : Fin ℓ → Fin ℓ) := by
  intro i j h
  have hval : (i.1 + 1) % ℓ = (j.1 + 1) % ℓ := congrArg Fin.val h
  have hi : i.1 < ℓ := i.2
  have hj : j.1 < ℓ := j.2
  by_cases hi_eq : i.1 + 1 = ℓ
  · rw [hi_eq, Nat.mod_self] at hval
    have hj_eq : j.1 + 1 = ℓ := by
      by_contra hnot
      have hlt : j.1 + 1 < ℓ := by omega
      rw [Nat.mod_eq_of_lt hlt] at hval
      omega
    apply Fin.ext; omega
  · have hilt : i.1 + 1 < ℓ := by omega
    rw [Nat.mod_eq_of_lt hilt] at hval
    by_cases hj_eq : j.1 + 1 = ℓ
    · rw [hj_eq, Nat.mod_self] at hval
      omega
    · have hjlt : j.1 + 1 < ℓ := by omega
      rw [Nat.mod_eq_of_lt hjlt] at hval
      apply Fin.ext; omega

private lemma nextIdx_ne_self {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (i : Fin ℓ) : nextIdx i ≠ i := by
  intro h
  have hval : (i.1 + 1) % ℓ = i.1 := congrArg Fin.val h
  have hi : i.1 < ℓ := i.2
  by_cases hi_eq : i.1 + 1 = ℓ
  · rw [hi_eq, Nat.mod_self] at hval
    omega
  · have hlt : i.1 + 1 < ℓ := by omega
    rw [Nat.mod_eq_of_lt hlt] at hval
    omega

lemma independent_on_cycle_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    {ℓ : ℕ} (C : CycleVec G ℓ) (I : Finset V)
    (hI_sub : I ⊆ C.verts)
    (hI_indep : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y) :
    2 * I.card ≤ ℓ := by
  have hℓ : 3 ≤ ℓ := C.hm
  have hℓ2 : 2 ≤ ℓ := by omega
  let J : Finset (Fin ℓ) := Finset.univ.filter (fun i => C.f i ∈ I)
  have hJ_card : J.card = I.card := by
    have himg : J.image C.f = I := by
      ext v
      constructor
      · intro hv
        obtain ⟨i, hiJ, hi_eq⟩ := Finset.mem_image.mp hv
        rw [← hi_eq]
        exact (Finset.mem_filter.mp hiJ).2
      · intro hv
        have hvC : v ∈ C.verts := hI_sub hv
        obtain ⟨i, hi⟩ := (CycleVec.mem_verts C).mp hvC
        refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi ▸ hv⟩, hi⟩
    have h := Finset.card_image_of_injective J C.inj
    rw [himg] at h
    exact h.symm
  have hsucc_mem : ∀ i ∈ J, nextIdx i ∉ J := by
    intro i hi hni
    have hiI : C.f i ∈ I := (Finset.mem_filter.mp hi).2
    have hniI : C.f (nextIdx i) ∈ I := (Finset.mem_filter.mp hni).2
    have hne : C.f i ≠ C.f (nextIdx i) := fun h => nextIdx_ne_self hℓ2 i (C.inj h).symm
    have hadj : G.Adj (C.f i) (C.f (nextIdx i)) := C.adj i
    exact hI_indep (C.f i) hiI (C.f (nextIdx i)) hniI hne hadj
  have hsucc_sub : J.image nextIdx ⊆ Finset.univ \ J := by
    intro j hj
    obtain ⟨i, hiJ, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ (nextIdx i), hsucc_mem i hiJ⟩
  have hle_card : (J.image nextIdx).card ≤ (Finset.univ \ J).card := Finset.card_le_card hsucc_sub
  have hcard_img : (J.image nextIdx).card = J.card :=
    Finset.card_image_of_injective J (nextIdx_injective hℓ2)
  have hcompl_card : (Finset.univ \ J).card = ℓ - J.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [hcard_img, hcompl_card] at hle_card
  rw [← hJ_card]
  omega

/-! ## 3. Splice: cycle + complement path + one endpoint adjacent to cycle → traceable -/

lemma isTraceable_of_cycle_and_path_compl [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ℓ k : ℕ} (C : CycleVec G ℓ) (P : PathVec G k)
    (hcover : ∀ v : V, v ∈ Set.range P.f ↔ v ∉ C.verts)
    (r : Fin ℓ) (hx1c : G.Adj (P.f 0) (C.f r))
    (hcard : k + 1 + ℓ = Fintype.card V) :
    IsTraceable G := by
  let Cr := C.rotate r
  let n := k + ℓ
  have hn_card : n + 1 = Fintype.card V := by dsimp [n]; omega
  let Qf : Fin (n + 1) → V := fun t => if h : t.1 ≤ k then P.f ⟨k - t.1, by omega⟩
      else Cr.f ⟨t.1 - (k + 1), by omega⟩
  have hQf_inj : Function.Injective Qf := by
    intro a b hab
    dsimp [Qf] at hab
    by_cases ha : a.1 ≤ k <;> by_cases hb : b.1 ≤ k
    · rw [dif_pos ha, dif_pos hb] at hab
      exact Fin.ext (by
        have h : k - a.1 = k - b.1 := congrArg Fin.val (P.inj hab)
        omega)
    · rw [dif_pos ha, dif_neg hb] at hab
      have hmemP : P.f ⟨k - a.1, by omega⟩ ∈ Set.range P.f := ⟨⟨k - a.1, by omega⟩, rfl⟩
      have hnotC : P.f ⟨k - a.1, by omega⟩ ∉ C.verts := (hcover _).mp hmemP
      have hmemC : Cr.f ⟨b.1 - (k + 1), by omega⟩ ∈ C.verts := by
        rw [CycleVec.mem_verts]
        refine ⟨⟨(r.1 + (b.1 - (k + 1))) % ℓ, Nat.mod_lt _ (by have := C.hm; omega)⟩, ?_⟩
        simpa [Cr, CycleVec.rotate]
      exact absurd (hab ▸ hmemC) hnotC
    · rw [dif_neg ha, dif_pos hb] at hab
      have hmemP : P.f ⟨k - b.1, by omega⟩ ∈ Set.range P.f := ⟨⟨k - b.1, by omega⟩, rfl⟩
      have hnotC : P.f ⟨k - b.1, by omega⟩ ∉ C.verts := (hcover _).mp hmemP
      have hmemC : Cr.f ⟨a.1 - (k + 1), by omega⟩ ∈ C.verts := by
        rw [CycleVec.mem_verts]
        refine ⟨⟨(r.1 + (a.1 - (k + 1))) % ℓ, Nat.mod_lt _ (by have := C.hm; omega)⟩, ?_⟩
        simpa [Cr, CycleVec.rotate]
      exact absurd (hab.symm ▸ hmemC) hnotC
    · rw [dif_neg ha, dif_neg hb] at hab
      exact Fin.ext (by
        have h : a.1 - (k + 1) = b.1 - (k + 1) := congrArg Fin.val (Cr.inj hab)
        omega)
  have hQf_adj : ∀ t : Fin n, G.Adj (Qf t.castSucc) (Qf t.succ) := by
    intro t
    by_cases ht_le : t.1 + 1 ≤ k
    · have ha : (t.castSucc).1 ≤ k := by simpa using (by omega : t.1 ≤ k)
      have hb : (t.succ).1 ≤ k := by simpa using ht_le
      simp only [Qf, dif_pos ha, dif_pos hb]
      have hadj := (P.adj ⟨k - (t.1 + 1), by omega⟩).symm
      have hk : k - t.1 = k - (t.1 + 1) + 1 := by omega
      simpa [hk] using hadj
    · by_cases ht_eq : t.1 = k
      · have ha : (t.castSucc).1 ≤ k := by simpa using (by omega : t.1 ≤ k)
        have hb : ¬ (t.succ).1 ≤ k := by simpa using (by omega : ¬ t.1 + 1 ≤ k)
        simp only [Qf, dif_pos ha, dif_neg hb]
        have hcast0 : (⟨k - (t.castSucc).1, by omega⟩ : Fin (k + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        have hsucc0 : (⟨(t.succ).1 - (k + 1), by omega⟩ : Fin ℓ) = ⟨0, by have := C.hm; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hcast0, hsucc0]
        have hCr0 : Cr.f ⟨0, by have := C.hm; omega⟩ = C.f r := by
          dsimp [Cr, CycleVec.rotate]
          congr 1
          exact Fin.ext (by simp [Nat.mod_eq_of_lt r.2])
        rw [hCr0]
        exact hx1c
      · have ha : ¬ (t.castSucc).1 ≤ k := by simpa using (by omega : ¬ t.1 ≤ k)
        have hb : ¬ (t.succ).1 ≤ k := by simpa using (by omega : ¬ t.1 + 1 ≤ k)
        simp only [Qf, dif_neg ha, dif_neg hb]
        let i : Fin ℓ := ⟨t.1 - (k + 1), by omega⟩
        have hadj := Cr.adj i
        have hcast : (⟨(t.castSucc).1 - (k + 1), by omega⟩ : Fin ℓ) = i := by
          apply Fin.ext; simpa [i, Fin.castSucc]
        have hilt : i.1 + 1 < ℓ := by
          dsimp [i]
          have htlt : t.1 < k + ℓ := by simpa [n] using t.2
          omega
        have hsucc : (⟨(t.succ).1 - (k + 1), by omega⟩ : Fin ℓ) = ⟨(i.1 + 1) % ℓ, Nat.mod_lt (i.1 + 1) (by have := C.hm; omega)⟩ := by
          apply Fin.ext; dsimp [i]
          rw [Nat.mod_eq_of_lt hilt]
          have hts : (t.succ).1 = t.1 + 1 := rfl
          have hta : ¬ t.1 ≤ k := fun h => ha (by simpa [Fin.castSucc] using h)
          have hta' : k + 1 ≤ t.1 := by omega
          rw [show (t.1 + 1) - (k + 1) = t.1 - k by omega]
          rw [show t.1 - (k + 1) + 1 = t.1 - k by omega]
        rw [hcast, hsucc]
        exact hadj
  let Q : PathVec G n := { f := Qf, inj := hQf_inj, adj := hQf_adj }
  exact ⟨Q.f 0, Q.f (Fin.last n), PathVec.toWalkAux n Q.f Q.adj, Q.isHamiltonian_of_card_eq hn_card⟩

/-! ## 4. `JoinK1 G` is 1-tough for cubic 12-vertex `G` -/

private noncomputable def fiberSdeg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {q : ℕ}
    (f : {v : V // v ∉ S} → Fin q) (i : Fin q) : ℕ :=
  ∑ v ∈ cutFiber S f i, (G.neighborFinset v ∩ S).card

private lemma exists_adj_mem_not_mem {W : Type*} {H : SimpleGraph W}
    (C : Finset W) {u v : W} (p : H.Walk u v) (hu : u ∈ C) (hv : v ∉ C) :
    ∃ a b : W, H.Adj a b ∧ a ∈ C ∧ b ∉ C := by
  induction p with
  | nil => exact absurd (by simpa using hu) hv
  | @cons x y z hadj rest ih =>
      by_cases hy : y ∈ C
      · exact ih hy hv
      · exact ⟨x, y, hadj, hu, hy⟩

private lemma fiberSdeg_ge_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (S : Finset V) (hSne : S.Nonempty) {q : ℕ}
    (f : {v : V // v ∉ S} → Fin q) (hsurj : Function.Surjective f)
    (hconst : ∀ u v : {v : V // v ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (i : Fin q) :
    1 ≤ fiberSdeg G S f i := by
  by_contra hzero
  have hzero' : fiberSdeg G S f i = 0 := by omega
  dsimp [fiberSdeg] at hzero'
  rw [Finset.sum_eq_zero_iff_of_nonneg] at hzero'
  · have hclosed : ∀ v ∈ cutFiber S f i, ∀ w : V, G.Adj v w → w ∈ cutFiber S f i := by
      intro v hv w hw
      by_cases hwS : w ∈ S
      · have h0 := hzero' v hv
        have hcard0 : (G.neighborFinset v ∩ S).card = 0 := h0
        have hns : G.neighborFinset v ∩ S = ∅ := Finset.card_eq_zero.mp hcard0
        exact absurd (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v w).mpr hw, hwS⟩) (by simpa [hns])
      · have hconst_eq : f ⟨v, (Finset.mem_filter.mp hv).2.1⟩ = f ⟨w, hwS⟩ := hconst ⟨v, _⟩ ⟨w, hwS⟩ hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwS, hconst_eq.symm.trans (Finset.mem_filter.mp hv).2.2⟩
    obtain ⟨u, huS⟩ := hSne
    obtain ⟨v0, hv0⟩ := cutFiber_nonempty S f hsurj i
    obtain ⟨p⟩ := hConn v0 u
    have hu_not : u ∉ cutFiber S f i := by
      intro h; obtain ⟨huS', _⟩ := (Finset.mem_filter.mp h).2; exact huS' huS
    obtain ⟨a, b, hab, ha_in, hb_not⟩ := exists_adj_mem_not_mem (cutFiber S f i) p hv0 hu_not
    exact hb_not (hclosed a ha_in b hab)
  · intro v hv
    exact Nat.zero_le _

private lemma fiberSdeg_ge_excess (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : ∀ v : V, G.degree v = 3)
    (S : Finset V) {q : ℕ} (f : {v : V // v ∉ S} → Fin q)
    (hconst : ∀ u v : {v : V // v ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (i : Fin q) :
    (cutFiber S f i).card * (4 - (cutFiber S f i).card) ≤ fiberSdeg G S f i := by
  let C := cutFiber S f i
  have hper : ∀ v ∈ C, 4 - C.card ≤ (G.neighborFinset v ∩ S).card := by
    intro v hv
    obtain ⟨hvS, hfv⟩ := (Finset.mem_filter.mp hv).2
    have hsub : G.neighborFinset v ⊆ (C.erase v) ∪ S := by
      intro w hw
      rw [G.mem_neighborFinset] at hw
      rw [Finset.mem_union, Finset.mem_erase]
      by_cases hwS : w ∈ S
      · exact Or.inr hwS
      · left
        exact ⟨hw.ne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwS,
          (hconst ⟨v, hvS⟩ ⟨w, hwS⟩ hw).symm.trans hfv⟩⟩
    have hsub' : G.neighborFinset v \ S ⊆ C.erase v := by
      intro w hw
      have hwN : w ∈ G.neighborFinset v := (Finset.mem_sdiff.mp hw).1
      have hwS : w ∉ S := (Finset.mem_sdiff.mp hw).2
      rcases Finset.mem_union.mp (hsub hwN) with hcerase | hwS'
      · exact hcerase
      · exact absurd hwS' hwS
    have hle : (G.neighborFinset v \ S).card ≤ C.card - 1 := by
      have h1 := Finset.card_le_card hsub'
      rwa [Finset.card_erase_of_mem hv] at h1
    have hdeg3 : (G.neighborFinset v).card = 3 := by
      rw [G.card_neighborFinset_eq_degree]; exact hcubic v
    have hsd : (G.neighborFinset v \ S).card = (G.neighborFinset v).card - (G.neighborFinset v ∩ S).card := by
      rw [Finset.card_sdiff, Finset.inter_comm]
    have hC1 : 1 ≤ C.card := Finset.card_pos.mpr ⟨v, hv⟩
    omega
  dsimp [fiberSdeg]
  by_cases hC4 : C.card ≤ 4
  · have hsum : ∑ _v ∈ C, (4 - C.card) ≤ ∑ v ∈ C, (G.neighborFinset v ∩ S).card :=
      Finset.sum_le_sum fun v hv => hper v hv
    rwa [Finset.sum_const, smul_eq_mul] at hsum
  · have hgt : 4 < C.card := by omega
    have hz : 4 - C.card = 0 := by omega
    rw [hz, mul_zero]; exact Nat.zero_le _

private lemma fiberSdeg_sum_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : ∀ v : V, G.degree v = 3) (S : Finset V) {q : ℕ}
    (f : {v : V // v ∉ S} → Fin q) :
    ∑ i : Fin q, fiberSdeg G S f i ≤ 3 * S.card := by
  have h_partition : ∑ i : Fin q, fiberSdeg G S f i = ∑ v ∈ Finset.univ \ S, (G.neighborFinset v ∩ S).card := by
    dsimp [fiberSdeg]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin q)) (fun i => cutFiber S f i) :=
      fun i _ j _ hij => cutFiber_disjoint S f hij
    rw [← Finset.sum_biUnion hdisj]
    congr 1
    ext v
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨i, _, hv⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2.1⟩
    · intro hv'
      have hvS : v ∉ S := (Finset.mem_sdiff.mp hv').2
      exact ⟨f ⟨v, hvS⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨hvS, rfl⟩⟩⟩
  have h_le_univ : ∑ v ∈ Finset.univ \ S, (G.neighborFinset v ∩ S).card ≤ ∑ v : V, (G.neighborFinset v ∩ S).card := by
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun v _ _ => Nat.zero_le _)
  have h_swap : ∑ v : V, (G.neighborFinset v ∩ S).card = ∑ w ∈ S, G.degree w := by
    have h1 : ∀ v, (G.neighborFinset v ∩ S).card = ∑ w ∈ S, if G.Adj v w then 1 else 0 := by
      intro v; rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext w; simp [SimpleGraph.mem_neighborFinset, and_comm]
    have h2 : ∀ w, (G.neighborFinset w).card = ∑ v : V, if G.Adj v w then 1 else 0 := by
      intro w; rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext v; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← h2 w, G.card_neighborFinset_eq_degree]
  have hdeg : ∑ w ∈ S, G.degree w = 3 * S.card := by
    rw [Finset.sum_congr rfl (fun w _ => hcubic w), Finset.sum_const, smul_eq_mul, mul_comm]
  calc ∑ i : Fin q, fiberSdeg G S f i
      = ∑ v ∈ Finset.univ \ S, (G.neighborFinset v ∩ S).card := h_partition
    _ ≤ ∑ v : V, (G.neighborFinset v ∩ S).card := h_le_univ
    _ = ∑ w ∈ S, G.degree w := h_swap
    _ = 3 * S.card := hdeg

set_option maxHeartbeats 600000 in
lemma cubic12_joinK1_oneTough [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hcubic : ∀ v : V, G.degree v = 3) (hn : Fintype.card V = 12) :
    IsOneTough (JoinK1 G) := by
  by_contra hnot
  obtain ⟨S, hSne, f, hsurj, hconst⟩ := exists_cut_of_not_oneTough_joinK1 G hConn hnot
  -- φ(c) := c + max 1 (c * (4 - c)); per-fiber lower bound
  let φ (c : ℕ) : ℕ := c + max 1 (c * (4 - c))
  have hφ_le : ∀ i : Fin (S.card + 2),
      φ (cutFiber S f i).card ≤ (cutFiber S f i).card + fiberSdeg G S f i := by
    intro i
    have h1 := fiberSdeg_ge_one G hConn S hSne f hsurj hconst i
    have h2 := fiberSdeg_ge_excess G hcubic S f hconst i
    have hmax : max 1 ((cutFiber S f i).card * (4 - (cutFiber S f i).card)) ≤ fiberSdeg G S f i := max_le h1 h2
    dsimp [φ]; omega
  have hφ_sum_le : ∑ i : Fin (S.card + 2), φ (cutFiber S f i).card ≤ 12 + 2 * S.card := by
    have hsum : S.card + ∑ i : Fin (S.card + 2), (cutFiber S f i).card = Fintype.card V := sum_cutFiber_card_add_S S f
    have hφle : ∑ i : Fin (S.card + 2), φ (cutFiber S f i).card ≤
        ∑ i : Fin (S.card + 2), ((cutFiber S f i).card + fiberSdeg G S f i) := Finset.sum_le_sum (fun i _ => hφ_le i)
    have hsdeg := fiberSdeg_sum_le G hcubic S f
    calc ∑ i : Fin (S.card + 2), φ (cutFiber S f i).card
        ≤ ∑ i : Fin (S.card + 2), ((cutFiber S f i).card + fiberSdeg G S f i) := hφle
      _ = (∑ i : Fin (S.card + 2), (cutFiber S f i).card) +
            ∑ i : Fin (S.card + 2), fiberSdeg G S f i := by rw [Finset.sum_add_distrib]
      _ ≤ (12 - S.card) + 3 * S.card := by
        have hsum' : ∑ i : Fin (S.card + 2), (cutFiber S f i).card = 12 - S.card := by omega
        rw [hsum']
        exact Nat.add_le_add_left hsdeg (12 - S.card)
      _ = 12 + 2 * S.card := by omega
  have hφ_ge : ∀ c : ℕ, 1 ≤ c → c + 1 ≤ φ c := by
    intro c hc; dsimp [φ]
    exact Nat.add_le_add_left (le_max_left 1 (c * (4 - c))) c
  have hφ_ge3 : ∀ c : ℕ, 1 ≤ c → c ≤ 3 → c + 3 ≤ φ c := by
    intro c hc1 hc; dsimp [φ]
    have h3 : 3 ≤ c * (4 - c) := by interval_cases c <;> norm_num
    exact Nat.add_le_add_left (le_max_of_le_right h3) c
  let small := Finset.univ.filter (fun i : Fin (S.card + 2) => (cutFiber S f i).card ≤ 3)
  have hsmall_ge : S.card ≤ small.card := by
    by_contra hlt
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
    have hbig_min4 : ∀ i ∈ Finset.univ \ small, 4 ≤ (cutFiber S f i).card := by
      intro i hi
      have hni : i ∉ small := (Finset.mem_sdiff.mp hi).2
      have hnot : ¬ (cutFiber S f i).card ≤ 3 := fun h => hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      have hpos : 1 ≤ (cutFiber S f i).card := by
        exact Finset.card_pos.mpr (cutFiber_nonempty S f hsurj i)
      omega
    have hsmall_min1 : ∀ i ∈ small, 1 ≤ (cutFiber S f i).card := fun i _ =>
      Finset.card_pos.mpr (cutFiber_nonempty S f hsurj i)
    have hsum := sum_cutFiber_card_add_S S f
    have hsum12 : S.card + ∑ i : Fin (S.card + 2), (cutFiber S f i).card = 12 := by omega
    have hlb : 4 * (Finset.univ \ small).card ≤ ∑ i ∈ Finset.univ \ small, (cutFiber S f i).card := by
      calc 4 * (Finset.univ \ small).card
          = ∑ _i ∈ Finset.univ \ small, 4 := by simp [mul_comm]
        _ ≤ ∑ i ∈ Finset.univ \ small, (cutFiber S f i).card := Finset.sum_le_sum hbig_min4
    have hslb : small.card ≤ ∑ i ∈ small, (cutFiber S f i).card := by
      calc small.card = ∑ _i ∈ small, 1 := by simp
        _ ≤ ∑ i ∈ small, (cutFiber S f i).card := Finset.sum_le_sum hsmall_min1
    have hcarddiff : (Finset.univ \ small).card = (S.card + 2) - small.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hdisj : Disjoint small (Finset.univ \ small) :=
      Finset.disjoint_left.mpr (fun i hi hine => (Finset.mem_sdiff.mp hine).2 hi)
    have hsum_decomp : ∑ i : Fin (S.card + 2), (cutFiber S f i).card =
        ∑ i ∈ small, (cutFiber S f i).card + ∑ i ∈ Finset.univ \ small, (cutFiber S f i).card := by
      rw [← Finset.sum_union hdisj]
      rw [Finset.union_comm, Finset.sdiff_union_of_subset (Finset.subset_univ small)]
    omega
  have hφ_sum_ge : 14 + 2 * S.card ≤ ∑ i : Fin (S.card + 2), φ (cutFiber S f i).card := by
    have hbase : ∑ i : Fin (S.card + 2), ((cutFiber S f i).card + 1) ≤
        ∑ i : Fin (S.card + 2), φ (cutFiber S f i).card :=
      Finset.sum_le_sum fun i _ => hφ_ge (cutFiber S f i).card (Finset.card_pos.mpr (cutFiber_nonempty S f hsurj i))
    have hsum := sum_cutFiber_card_add_S S f
    have hsum14 : ∑ i : Fin (S.card + 2), ((cutFiber S f i).card + 1) = 14 := by
      rw [Finset.sum_add_distrib]
      have hcardsum : ∑ i : Fin (S.card + 2), 1 = S.card + 2 := by simp
      omega
    have hbonus : 2 * small.card ≤
        ∑ i ∈ small, (φ (cutFiber S f i).card - ((cutFiber S f i).card + 1)) := by
      have hle3 : ∀ i ∈ small, 2 ≤ φ (cutFiber S f i).card - ((cutFiber S f i).card + 1) := by
        intro i hi
        have hc := (Finset.mem_filter.mp hi).2
        have hpos : 1 ≤ (cutFiber S f i).card := Finset.card_pos.mpr (cutFiber_nonempty S f hsurj i)
        have := hφ_ge3 (cutFiber S f i).card hpos hc
        omega
      calc 2 * small.card
          = ∑ _i ∈ small, 2 := by simp [mul_comm]
        _ ≤ ∑ i ∈ small, (φ (cutFiber S f i).card - ((cutFiber S f i).card + 1)) :=
          Finset.sum_le_sum hle3
    have hdisj : Disjoint small (Finset.univ \ small) :=
      Finset.disjoint_left.mpr (fun i hi hine => (Finset.mem_sdiff.mp hine).2 hi)
    have hφ_decomp : ∑ i : Fin (S.card + 2), φ (cutFiber S f i).card =
        ∑ i ∈ small, φ (cutFiber S f i).card + ∑ i ∈ Finset.univ \ small, φ (cutFiber S f i).card := by
      rw [← Finset.sum_union hdisj]
      rw [Finset.union_comm, Finset.sdiff_union_of_subset (Finset.subset_univ small)]
    have hbig_φ : ∑ i ∈ Finset.univ \ small, ((cutFiber S f i).card + 1) ≤
        ∑ i ∈ Finset.univ \ small, φ (cutFiber S f i).card :=
      Finset.sum_le_sum fun i _ => hφ_ge (cutFiber S f i).card (Finset.card_pos.mpr (cutFiber_nonempty S f hsurj i))
    have hcard_decomp : ∑ i : Fin (S.card + 2), ((cutFiber S f i).card + 1) =
        ∑ i ∈ small, ((cutFiber S f i).card + 1) + ∑ i ∈ Finset.univ \ small, ((cutFiber S f i).card + 1) := by
      rw [← Finset.sum_union hdisj]
      rw [Finset.union_comm, Finset.sdiff_union_of_subset (Finset.subset_univ small)]
    have hsmall_φ : ∑ i ∈ small, φ (cutFiber S f i).card =
        ∑ i ∈ small, (φ (cutFiber S f i).card - ((cutFiber S f i).card + 1)) +
        ∑ i ∈ small, ((cutFiber S f i).card + 1) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i hi
      have hpos : 1 ≤ (cutFiber S f i).card := Finset.card_pos.mpr (cutFiber_nonempty S f hsurj i)
      have hle := hφ_ge (cutFiber S f i).card hpos
      omega
    omega
  have hsum := sum_cutFiber_card_add_S S f
  have hbad : (14 + 2 * S.card : ℕ) ≤ 12 + 2 * S.card := by
    exact hφ_sum_ge.trans hφ_sum_le
  omega

/-! ## 5. No cycle of length ≥ 10 in a cubic 12-vertex non-traceable graph -/

lemma isTraceable_of_hamCycle (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : CycleVec G (Fintype.card V)) : IsTraceable G := by
  let k := Fintype.card V - 1
  have hk : k + 1 = Fintype.card V := by
    have hpos : 1 ≤ Fintype.card V := by have := C.hm; omega
    omega
  have hpos : 0 < Fintype.card V := by have := C.hm; omega
  let P : PathVec G k :=
    { f := fun t => C.f ⟨t.1, by omega⟩
      inj := fun a b h => Fin.ext (by have hh := congrArg Fin.val (C.inj h); dsimp at hh; exact hh)
      adj := fun t => by
        have hadj := C.adj ⟨t.1, by omega⟩
        convert hadj using 1
        · rfl
        · exact congrArg C.f (Fin.ext (by
            dsimp
            rw [Nat.mod_eq_of_lt (by omega)])) }
  exact ⟨P.f 0, P.f (Fin.last k), PathVec.toWalkAux k P.f P.adj, P.isHamiltonian_of_card_eq hk⟩

/-! ## 5b. Cycle surgery helpers for the `s = 3, n = 12` pigeonhole case -/

lemma nextIdx_prevIdx_n12 {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (i : Fin ℓ) : nextIdx (prevIdx i) = i := by
  apply Fin.ext; dsimp only [nextIdx, prevIdx]
  by_cases hi : i.1 = 0
  · rw [hi, zero_add, Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ),
        show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self]
  · rw [show i.1 + (ℓ - 1) = (i.1 - 1) + ℓ by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : i.1 - 1 < ℓ),
        show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]

private lemma prevIdx_ne_nextIdx10 (i : Fin 10) : prevIdx i ≠ nextIdx i := by
  intro h
  have hval : (i.1 + 9) % 10 = (i.1 + 1) % 10 := by
    dsimp only [prevIdx, nextIdx] at h
    exact congrArg Fin.val h
  have hi : i.1 < 10 := i.2
  interval_cases i.1 <;> norm_num at hval

private lemma rotate_nextIdx_f0 {G : SimpleGraph V} (C : CycleVec G 10) (j : Fin 10) :
    (C.rotate (nextIdx j)).f ⟨0, by norm_num⟩ = C.f (nextIdx j) := by
  dsimp [CycleVec.rotate]
  exact congrArg C.f (Fin.ext (by
    dsimp only
    rw [Nat.mod_eq_of_lt (nextIdx j).2]))

private lemma rotate_nextIdx_f9 {G : SimpleGraph V} (C : CycleVec G 10) (j : Fin 10) :
    (C.rotate (nextIdx j)).f ⟨9, by norm_num⟩ = C.f j := by
  dsimp [CycleVec.rotate]
  exact congrArg C.f (Fin.ext (by
    dsimp only [nextIdx]
    have hj : j.1 < 10 := j.2
    interval_cases j.1 <;> norm_num))

/-- Insert `u` (adjacent to `C.f i` and `C.f (nextIdx i)`) into the cycle edge
`(C.f i, C.f (nextIdx i))`, obtaining a cycle of length 11. -/
private def insertIntoCycle11 {G : SimpleGraph V} (C : CycleVec G 10) (u : V)
    (hu : u ∉ C.verts) (i : Fin 10)
    (h1 : G.Adj u (C.f i)) (h2 : G.Adj u (C.f (nextIdx i))) :
    CycleVec G 11 := by
  let C' := C.rotate i
  have hu' : u ∉ C'.verts := by
    intro h; rw [CycleVec.mem_verts] at h
    have : u ∈ Set.range C'.f := h
    rw [C.rotate_range i] at this
    exact hu ((CycleVec.mem_verts C).mpr this)
  have h0' : G.Adj u (C'.f ⟨0, by have := C.hm; omega⟩) := by
    dsimp [C', CycleVec.rotate]
    have : (⟨i.1 % 10, Nat.mod_lt _ (by have := C.hm; omega)⟩ : Fin 10) = i :=
      Fin.ext (Nat.mod_eq_of_lt i.2)
    rwa [this]
  have h1' : G.Adj u (C'.f ⟨1, by have := C.hm; omega⟩) := by
    dsimp [C', CycleVec.rotate]; exact h2
  let g : Fin 11 → V := fun t =>
    if h0 : t.1 = 0 then C'.f ⟨0, by have := C.hm; omega⟩
    else if h1 : t.1 = 1 then u
    else C'.f ⟨t.1 - 1, by have := C.hm; omega⟩
  have hg0 : ∀ (t : Fin 11), t.1 = 0 → g t = C'.f ⟨0, by have := C.hm; omega⟩ := fun t ht => by
    dsimp only [g]; rw [dif_pos ht]
  have hg1 : ∀ (t : Fin 11), t.1 = 1 → g t = u := fun t ht => by
    dsimp only [g]; rw [dif_neg (by omega), dif_pos ht]
  have hg2 : ∀ (t : Fin 11) (ht : 2 ≤ t.1), g t = C'.f ⟨t.1 - 1, by have := C.hm; omega⟩ := fun t ht => by
    dsimp only [g]; rw [dif_neg (by omega), dif_neg (by omega)]
  have hginj : Function.Injective g := by
    intro a b hab
    dsimp only [g] at hab
    split_ifs at hab with ha0 ha1 hb0 hb1 hb0' hb1' hb0'' hb1''
    · exact Fin.ext (by omega)
    · exact absurd ((CycleVec.mem_verts C').mpr ⟨_, hab⟩) hu'
    · have := congrArg Fin.val (C'.inj hab); dsimp at this; omega
    · exact absurd ((CycleVec.mem_verts C').mpr ⟨_, hab.symm⟩) hu'
    · exact Fin.ext (by omega)
    · exact absurd ((CycleVec.mem_verts C').mpr ⟨_, hab.symm⟩) hu'
    · have := congrArg Fin.val (C'.inj hab); dsimp at this; omega
    · exact absurd ((CycleVec.mem_verts C').mpr ⟨_, hab⟩) hu'
    · have := congrArg Fin.val (C'.inj hab); dsimp at this; omega
  have hgadj : ∀ t : Fin 11, G.Adj (g t) (g ⟨(t.1 + 1) % 11, Nat.mod_lt _ (by norm_num)⟩) := by
    intro t
    by_cases ht0 : t.1 = 0
    · have hgt : g t = C'.f ⟨0, by have := C.hm; omega⟩ := hg0 t ht0
      have hcond : (t.1 + 1) % 11 = 1 := by rw [ht0]
      have hgn : g ⟨(t.1 + 1) % 11, Nat.mod_lt _ (by norm_num)⟩ = u := hg1 ⟨(t.1 + 1) % 11, Nat.mod_lt _ (by norm_num)⟩ hcond
      rw [hgt, hgn]
      exact h0'.symm
    · by_cases ht1 : t.1 = 1
      · have hmod : (t.1 + 1) % 11 = 2 := by rw [ht1]
        rw [hg1 t ht1, hg2 _ (by dsimp; rw [hmod])]
        have hidx : (⟨(t.1 + 1) % 11 - 1, by have := C.hm; omega⟩ : Fin 10) = ⟨1, by have := C.hm; omega⟩ :=
          Fin.ext (by dsimp; rw [hmod])
        rw [hidx]; exact h1'
      · by_cases htlast : t.1 = 10
        · rw [hg2 t (by omega), hg0 _ (by dsimp; rw [htlast, Nat.mod_self])]
          have hadj := C'.adj ⟨9, by have := C.hm; omega⟩
          have hwrap : (⟨(9 + 1) % 10, Nat.mod_lt _ (by have := C.hm; omega)⟩ : Fin 10) =
              ⟨0, by have := C.hm; omega⟩ := Fin.ext (by simp [show 9 + 1 = 10 by norm_num])
          have hprev : (⟨t.1 - 1, by have := C.hm; omega⟩ : Fin 10) = ⟨9, by have := C.hm; omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hwrap] at hadj; rw [hprev]; exact hadj
        · have hmod : (t.1 + 1) % 11 = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hg2 t (by omega), hg2 _ (by dsimp; rw [hmod]; omega)]
          have hadj := C'.adj ⟨t.1 - 1, by have := C.hm; omega⟩
          have hstep : (⟨(t.1 - 1 + 1) % 10, Nat.mod_lt _ (by have := C.hm; omega)⟩ : Fin 10) =
              ⟨(t.1 + 1) % 11 - 1, by have := C.hm; omega⟩ :=
            Fin.ext (by dsimp; rw [hmod, show t.1 - 1 + 1 = t.1 by omega, Nat.mod_eq_of_lt (by omega)]; omega)
          rwa [hstep] at hadj
  exact { hm := by norm_num, f := g, inj := hginj, adj := hgadj }

private lemma insertIntoCycle11_verts {G : SimpleGraph V} (C : CycleVec G 10) (u : V)
    (hu : u ∉ C.verts) (i : Fin 10)
    (h1 : G.Adj u (C.f i)) (h2 : G.Adj u (C.f (nextIdx i))) :
    (insertIntoCycle11 C u hu i h1 h2).verts = insert u C.verts := by
  let C11 := insertIntoCycle11 C u hu i h1 h2
  have hsub : C11.verts ⊆ insert u C.verts := by
    intro v hv
    rw [CycleVec.mem_verts] at hv
    obtain ⟨t, rfl⟩ := hv
    dsimp [C11, insertIntoCycle11]
    rw [Finset.mem_insert]
    by_cases ht0 : t.1 = 0
    · right
      simp [ht0]
      rw [show (C.rotate i).f 0 = C.f i by
        dsimp [CycleVec.rotate]
        congr 1
        apply Fin.ext
        change (i.1 + 0) % 10 = i.1
        rw [Nat.add_zero, Nat.mod_eq_of_lt i.2]]
      exact (CycleVec.mem_verts C).mpr ⟨i, rfl⟩
    · by_cases ht1 : t.1 = 1
      · left
        simp [ht0, ht1]
      · right
        simp [ht0, ht1]
        rw [CycleVec.mem_verts]
        refine ⟨⟨(i.1 + (t.1 - 1)) % 10, by have := C.hm; omega⟩, ?_⟩
        simpa [CycleVec.rotate]
  have hcard_C11 : C11.verts.card = 11 := C11.card_verts
  have hcard_ins : (insert u C.verts).card = 11 := by
    rw [Finset.card_insert_of_notMem hu, C.card_verts]
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_ins, hcard_C11])

/-- Break the cycle edge `(C.f i, C.f (nextIdx i))` and attach `v` (adjacent to
`C.f (nextIdx i)`) at the start and `u` (adjacent to `C.f i`) at the end, giving a
Hamiltonian path `v - C.f (nextIdx i) - … - C.f i - u` on 12 vertices. -/
private def breakCycleIntoPath {G : SimpleGraph V} (C : CycleVec G 10) (i : Fin 10)
    (v u : V) (hu : u ∉ C.verts) (hv : v ∉ C.verts) (huv : u ≠ v)
    (h1 : G.Adj u (C.f i)) (h2 : G.Adj v (C.f (nextIdx i))) :
    PathVec G 11 := by
  let Cr := C.rotate (nextIdx i)
  let f : Fin 12 → V := fun t =>
    if h0 : t.1 = 0 then v
    else if h11 : t.1 = 11 then u
    else Cr.f ⟨t.1 - 1, by omega⟩
  have hv' : v ∉ Cr.verts := by
    intro h; rw [CycleVec.mem_verts] at h
    have : v ∈ Set.range Cr.f := h
    rw [C.rotate_range (nextIdx i)] at this
    exact hv ((CycleVec.mem_verts C).mpr this)
  have hu' : u ∉ Cr.verts := by
    intro h; rw [CycleVec.mem_verts] at h
    have : u ∈ Set.range Cr.f := h
    rw [C.rotate_range (nextIdx i)] at this
    exact hu ((CycleVec.mem_verts C).mpr this)
  have hfinj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    split_ifs at hab with ha0 ha11 hb0 hb11 hb0' hb11' hb0'' hb11''
    · exact Fin.ext (by omega)
    · exact absurd hab.symm huv
    · exact absurd ((CycleVec.mem_verts Cr).mpr ⟨_, hab.symm⟩) hv'
    · exact absurd hab huv
    · exact Fin.ext (by omega)
    · exact absurd ((CycleVec.mem_verts Cr).mpr ⟨_, hab.symm⟩) hu'
    · exact absurd ((CycleVec.mem_verts Cr).mpr ⟨_, hab⟩) hv'
    · exact absurd ((CycleVec.mem_verts Cr).mpr ⟨_, hab⟩) hu'
    · have := congrArg Fin.val (Cr.inj hab); dsimp at this; omega
  have hfadj : ∀ t : Fin 11, G.Adj (f t.castSucc) (f t.succ) := by
    intro t
    have ht : t.1 < 11 := t.2
    by_cases ht0 : t.1 = 0
    · have hf_cast : f t.castSucc = v := by
        dsimp only [f]; rw [dif_pos (by dsimp; exact ht0)]
      have hf_succ : f t.succ = Cr.f ⟨0, by norm_num⟩ := by
        dsimp only [f]
        rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]
        congr 1
        apply Fin.ext; dsimp; rw [ht0]
      rw [hf_cast, hf_succ, rotate_nextIdx_f0 C i]
      exact h2
    · by_cases ht10 : t.1 = 10
      · have hf_cast : f t.castSucc = Cr.f ⟨9, by norm_num⟩ := by
          dsimp only [f]
          rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]
          congr 1
          apply Fin.ext; dsimp; rw [ht10]
        have hf_succ : f t.succ = u := by
          dsimp only [f]
          rw [dif_neg (by dsimp; omega), dif_pos (by dsimp; omega)]
        rw [hf_cast, hf_succ, rotate_nextIdx_f9 C i]
        exact h1.symm
      · have hf_cast : f t.castSucc = Cr.f ⟨t.1 - 1, by omega⟩ := by
          dsimp only [f]
          rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]
          rfl
        have hf_succ : f t.succ = Cr.f ⟨t.1, by omega⟩ := by
          dsimp only [f]
          rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]
          congr 1
        rw [hf_cast, hf_succ]
        have hadj0 := Cr.adj ⟨t.1 - 1, by omega⟩
        have hidx : (⟨((t.1 - 1) + 1) % 10, by have := C.hm; omega⟩ : Fin 10) = ⟨t.1, by omega⟩ := by
          apply Fin.ext; dsimp only
          rw [show t.1 - 1 + 1 = t.1 by omega, Nat.mod_eq_of_lt (by omega)]
        exact hidx ▸ hadj0
  exact { f := f, inj := hfinj, adj := hfadj }

set_option maxHeartbeats 600000 in
lemma nontraceable_no_cycle_ge_10 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hcubic : ∀ v : V, G.degree v = 3) (hn : Fintype.card V = 12)
    (hnotT : ¬ IsTraceable G) :
    ¬ ∃ ℓ : ℕ, 10 ≤ ℓ ∧ Nonempty (CycleVec G ℓ) := by
  rintro ⟨ℓ, hℓ10, ⟨C⟩⟩
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hℓle : ℓ ≤ 12 := by
    have h := Fintype.card_le_of_injective C.f C.inj
    simpa [hn] using h
  have hℓcases : ℓ = 12 ∨ ℓ = 11 ∨ ℓ = 10 := by omega
  rcases hℓcases with rfl | rfl | rfl
  · -- ℓ = 12: Hamilton cycle
    exact hnotT (isTraceable_of_hamCycle G (hn.symm ▸ C))
  · -- ℓ = 11: one vertex outside the cycle, adjacent to the cycle → splice
    -- complement is a single vertex x
    have hcard_verts : C.verts.card = 11 := by rw [C.card_verts]
    obtain ⟨x, hx_not⟩ : ∃ x : V, x ∉ C.verts := by
      have hcard_compl : 0 < (Finset.univ \ C.verts).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn, hcard_verts]
        norm_num
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard_compl
      exact ⟨x, (Finset.mem_sdiff.mp hx).2⟩
    have hcompl_singleton : ∀ v : V, v ∉ C.verts → v = x := by
      intro v hv
      have hcard : (Finset.univ \ C.verts).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
      have hx_mem : x ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_not⟩
      have hax : a = x := by
        have hxa : x ∈ ({a} : Finset V) := by rwa [← ha]
        exact (Finset.mem_singleton.mp hxa).symm
      have hv_mem : v ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      have hva : v ∈ ({a} : Finset V) := by rwa [← ha]
      exact (Finset.mem_singleton.mp hva).trans hax
    have hcover_eq : ∀ v : V, v ∈ Set.range (fun _ : Fin 1 => x) ↔ v ∉ C.verts := by
      intro v
      constructor
      · rintro ⟨_, rfl⟩; exact hx_not
      · intro hv
        refine ⟨⟨0, by norm_num⟩, ?_⟩
        exact (hcompl_singleton v hv).symm
    have hex_adj : ∃ c : V, c ∈ C.verts ∧ G.Adj x c := by
      -- x has degree 3 and only x is outside C, so all neighbors are in C
      have hneigh : G.neighborFinset x ⊆ C.verts := by
        intro w hw
        rw [G.mem_neighborFinset] at hw
        by_contra hwc
        have hw_eq : w = x := hcompl_singleton w hwc
        exact G.loopless.irrefl x (hw_eq ▸ hw)
      have hdeg3 : (G.neighborFinset x).card = 3 := by
        rw [G.card_neighborFinset_eq_degree, hcubic x]
      have hnon : G.neighborFinset x ≠ ∅ := by
        intro he; rw [he] at hdeg3; norm_num at hdeg3
      obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hnon
      exact ⟨c, hneigh hc, (G.mem_neighborFinset x c).mp hc⟩
    obtain ⟨c, hcC, hxc⟩ := hex_adj
    obtain ⟨r, hr⟩ := (CycleVec.mem_verts C).mp hcC
    let P : PathVec G 0 :=
      { f := fun _ => x
        inj := fun a b _ => Fin.ext (by omega)
        adj := fun i => Fin.elim0 i }
    have hx1c : G.Adj (P.f 0) (C.f r) := by
      dsimp [P]
      exact hr.symm ▸ hxc
    have hcard : 0 + 1 + 11 = Fintype.card V := by omega
    exact hnotT (isTraceable_of_cycle_and_path_compl G C P hcover_eq r hx1c hcard)
  · -- ℓ = 10: two outside vertices x, y
    have hcard10 : C.verts.card = 10 := C.card_verts
    have hcard_compl : (Finset.univ \ C.verts).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn, hcard10]
    obtain ⟨x, hx_not⟩ : ∃ x : V, x ∉ C.verts := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hcard_compl]; norm_num)
      exact ⟨x, (Finset.mem_sdiff.mp hx).2⟩
    obtain ⟨y, hy_not, hy_ne⟩ : ∃ y : V, y ∉ C.verts ∧ y ≠ x := by
      have hx_mem : x ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_not⟩
      have herase_ne : ((Finset.univ \ C.verts).erase x).Nonempty := by
        have hcard_erase : ((Finset.univ \ C.verts).erase x).card = 1 := by
          rw [Finset.card_erase_of_mem hx_mem, hcard_compl]
        exact Finset.card_pos.mp (by rw [hcard_erase]; norm_num)
      obtain ⟨y, hy⟩ := herase_ne
      have hy_mem : y ∈ Finset.univ \ C.verts := (Finset.mem_erase.mp hy).2
      exact ⟨y, (Finset.mem_sdiff.mp hy_mem).2, (Finset.mem_erase.mp hy).1⟩
    -- each of x, y has all 3 neighbors in C ∪ {other}
    have hNx_sub : G.neighborFinset x ⊆ C.verts ∪ {y} := by
      intro w hw
      rw [G.mem_neighborFinset] at hw
      rw [Finset.mem_union]
      by_contra hnot
      rw [not_or] at hnot
      have hwc : w ∉ C.verts := hnot.1
      have hwy : w ≠ y := by simpa using hnot.2
      -- w is a third outside vertex: contradiction with |V \ C| = 2
      have hcard_compl2 : (Finset.univ \ C.verts).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        omega
      have hw_mem : w ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwc⟩
      have hx_mem : x ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_not⟩
      have hy_mem : y ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy_not⟩
      have hne_wx : w ≠ x := by intro hwx; exact G.loopless.irrefl x (hwx ▸ hw)
      have hne_wy : w ≠ y := hwy
      have hne_xy : x ≠ y := hy_ne.symm
      have hcard_le : 3 ≤ (Finset.univ \ C.verts).card := by
        have hsub : ({w, x, y} : Finset V) ⊆ Finset.univ \ C.verts := by
          intro z hz
          rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hzw | hzx | hzy
          · exact hzw ▸ hw_mem
          · exact hzx ▸ hx_mem
          · exact hzy ▸ hy_mem
        have hcard3 : ({w, x, y} : Finset V).card = 3 := by
          simp [Finset.card_insert_of_notMem, hne_wx, hne_wy, hne_xy]
        exact hcard3.symm.trans_le (Finset.card_le_card hsub)
      rw [hcard_compl2] at hcard_le
      omega
    by_cases hxy : G.Adj x y
    · -- path x-y covers {x,y}; y has a neighbor on C → splice
      have hNy_sub : G.neighborFinset y ⊆ C.verts ∪ {x} := by
        intro w hw
        rw [G.mem_neighborFinset] at hw
        rw [Finset.mem_union]
        by_contra hnot
        rw [not_or] at hnot
        have hwc : w ∉ C.verts := hnot.1
        have hwx : w ≠ x := by simpa using hnot.2
        -- same third-outside contradiction as above (with roles swapped)
        have hcard_compl2 : (Finset.univ \ C.verts).card = 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
          omega
        have hw_mem : w ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwc⟩
        have hx_mem : x ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_not⟩
        have hy_mem : y ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy_not⟩
        have hne_wx : w ≠ x := hwx
        have hne_wy : w ≠ y := by intro hwy; exact G.loopless.irrefl y (hwy ▸ hw)
        have hne_xy : x ≠ y := hy_ne.symm
        have hsub : ({w, x, y} : Finset V) ⊆ Finset.univ \ C.verts := by
          intro z hz
          rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hzw | hzx | hzy
          · exact hzw ▸ hw_mem
          · exact hzx ▸ hx_mem
          · exact hzy ▸ hy_mem
        have hcard3 : ({w, x, y} : Finset V).card = 3 := by
          simp [Finset.card_insert_of_notMem, hne_wx, hne_wy, hne_xy]
        have hcard_le : 3 ≤ (Finset.univ \ C.verts).card := hcard3.symm.trans_le (Finset.card_le_card hsub)
        rw [hcard_compl2] at hcard_le
        omega
      have hy_neigh_C : ∃ c : V, c ∈ C.verts ∧ G.Adj y c := by
        have hdeg3 : G.degree y = 3 := hcubic y
        rw [← G.card_neighborFinset_eq_degree] at hdeg3
        by_cases hx_mem : x ∈ G.neighborFinset y
        · -- y ~ x, so y has 2 more neighbors, all in C (or x; but only x in complement)
          have hsub : G.neighborFinset y ⊆ C.verts ∪ {x} := hNy_sub
          obtain ⟨c, hc⟩ : ∃ c, c ∈ G.neighborFinset y ∧ c ≠ x := by
            have hcard : 2 ≤ (G.neighborFinset y).card := by omega
            by_contra hno; push_neg at hno
            have hsub' : G.neighborFinset y ⊆ {x} := by
              intro w hw; rw [Finset.mem_singleton]; by_contra hwx; exact hwx (hno w hw)
            have := Finset.card_le_card hsub'
            rw [Finset.card_singleton] at this; omega
          refine ⟨c, ⟨(Finset.mem_union.mp (hsub hc.1)).elim id (fun h => ?_), (G.mem_neighborFinset y c).mp hc.1⟩⟩
          exact absurd (Finset.mem_singleton.mp h) hc.2
        · -- x not adjacent to y: contradiction with hxy
          exact False.elim (absurd ((G.mem_neighborFinset y x).mpr hxy.symm) hx_mem)
      obtain ⟨c, hcC, hyc⟩ := hy_neigh_C
      obtain ⟨r, hr⟩ := (CycleVec.mem_verts C).mp hcC
      -- path x-y covers complement {x,y}, endpoint y adjacent to C.f r
      let P : PathVec G 1 :=
        { f := fun t => if t.1 = 0 then y else x
          inj := fun a b h => Fin.ext (by
            dsimp only at h
            by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
            · omega
            · rw [if_pos ha, if_neg hb] at h; exact absurd h hy_ne
            · rw [if_neg ha, if_pos hb] at h; exact absurd h.symm hy_ne
            · omega)
          adj := fun i => by
            have hcast : (i.castSucc).1 = 0 := by
              simp only [Fin.val_castSucc]
              have := i.isLt; omega
            have hsucc1 : (i.succ).1 = 1 := by
              simp only [Fin.val_succ]
              have := i.isLt; omega
            rw [if_pos hcast, if_neg (by omega : ¬ (i.succ).1 = 0)]
            exact hxy.symm }
      have hcover2 : ∀ v : V, v ∈ Set.range P.f ↔ v ∉ C.verts := by
        intro v
        constructor
        · rintro ⟨j, hj⟩
          dsimp only [P] at hj
          by_cases hj0 : j.1 = 0
          · rw [if_pos hj0] at hj; exact hj ▸ hy_not
          · rw [if_neg hj0] at hj; exact hj ▸ hx_not
        · intro hv
          have hv_xy : v = x ∨ v = y := by
            have hcard_compl2 : (Finset.univ \ C.verts).card = 2 := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
              omega
            have hx_mem : x ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_not⟩
            have hy_mem : y ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy_not⟩
            have hv_mem : v ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
            have hsub : ({x, y} : Finset V) ⊆ Finset.univ \ C.verts := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hx_mem
              · rw [Finset.mem_singleton.mp hz']; exact hy_mem
            have hcard2 : ({x, y} : Finset V).card = 2 := by
              rw [Finset.card_insert_of_notMem, Finset.card_singleton]
              intro h; exact hy_ne (Finset.mem_singleton.mp h).symm
            have hle : 2 ≤ (Finset.univ \ C.verts).card := hcard2.symm.trans_le (Finset.card_le_card hsub)
            rw [hcard_compl2] at hle
            -- both sides = 2, so {x,y} = univ \ C.verts, hence v = x or y
            have heq : {x, y} = Finset.univ \ C.verts := by
              exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_compl2, hcard2])
            have hv' : v ∈ ({x, y} : Finset V) := by rwa [heq]
            rcases Finset.mem_insert.mp hv' with rfl | hv''
            · exact Or.inl rfl
            · exact Or.inr (Finset.mem_singleton.mp hv'')
          rcases hv_xy with hx_eq | hy_eq
          · refine ⟨⟨1, by norm_num⟩, ?_⟩; dsimp only [P]; rw [if_neg (by norm_num)]; exact hx_eq.symm
          · refine ⟨⟨0, by norm_num⟩, ?_⟩; dsimp only [P]; rw [if_pos rfl]; exact hy_eq.symm
      have hcard2 : 1 + 1 + 10 = Fintype.card V := by omega
      exact hnotT (isTraceable_of_cycle_and_path_compl G C P hcover2 r (by simpa [P] using (hr ▸ hyc)) hcard2)
    · -- x ≁ y: pigeonhole — N(x) ∪ N(y) on C₁₀ has ≥ 6 independent points
      have hNy_sub : G.neighborFinset y ⊆ C.verts ∪ {x} := by
        intro w hw
        rw [G.mem_neighborFinset] at hw
        rw [Finset.mem_union]
        by_contra hnot
        rw [not_or] at hnot
        have hwc : w ∉ C.verts := hnot.1
        have hwx : w ≠ x := by simpa using hnot.2
        have hcard_compl2 : (Finset.univ \ C.verts).card = 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
          omega
        have hw_mem : w ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwc⟩
        have hx_mem : x ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_not⟩
        have hy_mem : y ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy_not⟩
        have hne_wx : w ≠ x := hwx
        have hne_wy : w ≠ y := by intro hwy; exact G.loopless.irrefl y (hwy ▸ hw)
        have hne_xy : x ≠ y := hy_ne.symm
        have hsub : ({w, x, y} : Finset V) ⊆ Finset.univ \ C.verts := by
          intro z hz
          rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hzw | hzx | hzy
          · exact hzw ▸ hw_mem
          · exact hzx ▸ hx_mem
          · exact hzy ▸ hy_mem
        have hcard3 : ({w, x, y} : Finset V).card = 3 := by
          simp [Finset.card_insert_of_notMem, hne_wx, hne_wy, hne_xy]
        have hcard_le : 3 ≤ (Finset.univ \ C.verts).card := hcard3.symm.trans_le (Finset.card_le_card hsub)
        rw [hcard_compl2] at hcard_le
        omega
      have hNx_C : G.neighborFinset x ⊆ C.verts := by
        intro w hw
        have hw' : w ∈ C.verts ∪ {y} := hNx_sub hw
        rcases Finset.mem_union.mp hw' with hwC | hwy
        · exact hwC
        · have hwy' : w = y := Finset.mem_singleton.mp hwy
          exact absurd (hwy' ▸ (G.mem_neighborFinset x w).mp hw) hxy
      have hNy_C : G.neighborFinset y ⊆ C.verts := by
        intro w hw
        have hw' : w ∈ C.verts ∪ {x} := hNy_sub hw
        rcases Finset.mem_union.mp hw' with hwC | hwx
        · exact hwC
        · have hwx' : w = x := Finset.mem_singleton.mp hwx
          have hyx : G.Adj y x := hwx' ▸ (G.mem_neighborFinset y w).mp hw
          exact absurd hyx.symm hxy
      let Ix : Finset (Fin 10) := Finset.univ.filter (fun i : Fin 10 => G.Adj x (C.f i))
      let Iy : Finset (Fin 10) := Finset.univ.filter (fun i : Fin 10 => G.Adj y (C.f i))
      have hIx_image : Ix.image C.f = G.neighborFinset x := by
        ext v; constructor
        · intro hv
          obtain ⟨i, hi, hvi⟩ := Finset.mem_image.mp hv
          rw [← hvi]
          exact (G.mem_neighborFinset x (C.f i)).mpr (Finset.mem_filter.mp hi).2
        · intro hv
          have hvC : v ∈ C.verts := hNx_C hv
          obtain ⟨i, hi⟩ := (CycleVec.mem_verts C).mp hvC
          refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
            hi.symm ▸ (G.mem_neighborFinset x v).mp hv⟩, hi⟩
      have hIx_card : Ix.card = 3 := by
        have h := Finset.card_image_of_injective Ix C.inj
        rw [hIx_image] at h
        rw [← h, G.card_neighborFinset_eq_degree, hcubic x]
      have hIy_image : Iy.image C.f = G.neighborFinset y := by
        ext v; constructor
        · intro hv
          obtain ⟨i, hi, hvi⟩ := Finset.mem_image.mp hv
          rw [← hvi]
          exact (G.mem_neighborFinset y (C.f i)).mpr (Finset.mem_filter.mp hi).2
        · intro hv
          have hvC : v ∈ C.verts := hNy_C hv
          obtain ⟨i, hi⟩ := (CycleVec.mem_verts C).mp hvC
          refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
            hi.symm ▸ (G.mem_neighborFinset y v).mp hv⟩, hi⟩
      have hIy_card : Iy.card = 3 := by
        have h := Finset.card_image_of_injective Iy C.inj
        rw [hIy_image] at h
        rw [← h, G.card_neighborFinset_eq_degree, hcubic y]
      have hdisj : Disjoint Ix Iy := by
        rw [Finset.disjoint_iff_inter_eq_empty, Finset.eq_empty_iff_forall_notMem]
        intro i hi
        have hiIx : i ∈ Ix := (Finset.mem_inter.mp hi).1
        have hiIy : i ∈ Iy := (Finset.mem_inter.mp hi).2
        have hx_i : G.Adj x (C.f i) := (Finset.mem_filter.mp hiIx).2
        have hy_i : G.Adj y (C.f i) := (Finset.mem_filter.mp hiIy).2
        have hni_mem : C.f (nextIdx i) ∈ G.neighborFinset (C.f i) :=
          (G.mem_neighborFinset (C.f i) (C.f (nextIdx i))).mpr (C.adj i)
        have hpi_mem : C.f (prevIdx i) ∈ G.neighborFinset (C.f i) := by
          have hadj := C.adj (prevIdx i)
          have hnp : nextIdx (prevIdx i) = i := nextIdx_prevIdx_n12 (by norm_num) i
          dsimp [nextIdx] at hnp
          rw [hnp] at hadj
          exact (G.mem_neighborFinset (C.f i) (C.f (prevIdx i))).mpr hadj.symm
        have hx_mem : x ∈ G.neighborFinset (C.f i) := (G.mem_neighborFinset (C.f i) x).mpr hx_i.symm
        have hy_mem : y ∈ G.neighborFinset (C.f i) := (G.mem_neighborFinset (C.f i) y).mpr hy_i.symm
        have hx_ne_pi : x ≠ C.f (prevIdx i) := by
          intro h; exact hx_not ((CycleVec.mem_verts C).mpr ⟨prevIdx i, h.symm⟩)
        have hx_ne_ni : x ≠ C.f (nextIdx i) := by
          intro h; exact hx_not ((CycleVec.mem_verts C).mpr ⟨nextIdx i, h.symm⟩)
        have hy_ne_pi : y ≠ C.f (prevIdx i) := by
          intro h; exact hy_not ((CycleVec.mem_verts C).mpr ⟨prevIdx i, h.symm⟩)
        have hy_ne_ni : y ≠ C.f (nextIdx i) := by
          intro h; exact hy_not ((CycleVec.mem_verts C).mpr ⟨nextIdx i, h.symm⟩)
        have hpi_ne_ni : C.f (prevIdx i) ≠ C.f (nextIdx i) := fun h => prevIdx_ne_nextIdx10 i (C.inj h)
        have h4sub : ({x, y, C.f (prevIdx i), C.f (nextIdx i)} : Finset V) ⊆ G.neighborFinset (C.f i) := by
          intro z hz
          rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact hx_mem
          · exact hy_mem
          · exact hpi_mem
          · exact hni_mem
        have h1 : x ∉ ({y, C.f (prevIdx i), C.f (nextIdx i)} : Finset V) := by
          intro hx'
          rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx'
          rcases hx' with hxy' | hxpi | hxni
          · exact hy_ne hxy'.symm
          · exact hx_ne_pi hxpi
          · exact hx_ne_ni hxni
        have h2 : y ∉ ({C.f (prevIdx i), C.f (nextIdx i)} : Finset V) := by
          intro hy'
          rw [Finset.mem_insert, Finset.mem_singleton] at hy'
          rcases hy' with hypi | hyni
          · exact hy_ne_pi hypi
          · exact hy_ne_ni hyni
        have h3 : C.f (prevIdx i) ∉ ({C.f (nextIdx i)} : Finset V) := by
          intro hpi'
          rw [Finset.mem_singleton] at hpi'
          exact hpi_ne_ni hpi'
        have hcard4 : ({x, y, C.f (prevIdx i), C.f (nextIdx i)} : Finset V).card = 4 := by
          rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
              Finset.card_insert_of_notMem h3, Finset.card_singleton]
        have hdeg_le : 4 ≤ (G.neighborFinset (C.f i)).card :=
          hcard4.symm.trans_le (Finset.card_le_card h4sub)
        have hdeg_eq3 : (G.neighborFinset (C.f i)).card = 3 := by
          rw [G.card_neighborFinset_eq_degree, hcubic (C.f i)]
        omega
      let I := Ix ∪ Iy
      have hI_card : I.card = 6 := by
        dsimp [I]
        rw [Finset.card_union_of_disjoint hdisj, hIx_card, hIy_card]
      have hImg_card : (I.image nextIdx).card = 6 := by
        rw [Finset.card_image_of_injective I (nextIdx_injective (by norm_num : 2 ≤ 10))]
        exact hI_card
      have hInter : (I ∩ I.image nextIdx).Nonempty := by
        have hU := Finset.card_union_add_card_inter I (I.image nextIdx)
        have hUnion_le : (I ∪ I.image nextIdx).card ≤ 10 := by
          simpa [Finset.card_univ, Fintype.card_fin] using (Finset.card_le_univ (I ∪ I.image nextIdx))
        rw [hI_card, hImg_card] at hU
        have hInterCard : 0 < (I ∩ I.image nextIdx).card := by omega
        exact Finset.card_pos.mp hInterCard
      obtain ⟨j, hj_inter⟩ := hInter
      have hjI : j ∈ I := (Finset.mem_inter.mp hj_inter).1
      have hjImg : j ∈ I.image nextIdx := (Finset.mem_inter.mp hj_inter).2
      obtain ⟨k, hkI, hk_eq⟩ := Finset.mem_image.mp hjImg
      have hnjI : nextIdx k ∈ I := by
        rw [hk_eq]; exact hjI
      have hkIx_or : k ∈ Ix ∨ k ∈ Iy := by
        rw [Finset.mem_union] at hkI; exact hkI
      have hnkIx_or : nextIdx k ∈ Ix ∨ nextIdx k ∈ Iy := by
        rw [Finset.mem_union] at hnjI; exact hnjI
      rcases hkIx_or with hkIx | hkIy
      · rcases hnkIx_or with hnkIx | hnkIy
        · -- k ∈ Ix, nextIdx k ∈ Ix: insert x into the cycle
          have hx_k : G.Adj x (C.f k) := (Finset.mem_filter.mp hkIx).2
          have hx_nk : G.Adj x (C.f (nextIdx k)) := (Finset.mem_filter.mp hnkIx).2
          let C11 := insertIntoCycle11 C x hx_not k hx_k hx_nk
          have hC11_verts : C11.verts = insert x C.verts := insertIntoCycle11_verts C x hx_not k hx_k hx_nk
          have hy_not_C11 : y ∉ C11.verts := by
            rw [hC11_verts, Finset.mem_insert]
            intro h
            rcases h with hyx | hyC
            · exact hy_ne hyx
            · exact hy_not hyC
          have hy_neigh_C11 : ∃ c : V, c ∈ C11.verts ∧ G.Adj y c := by
            have hdeg3 : G.degree y = 3 := hcubic y
            rw [← G.card_neighborFinset_eq_degree] at hdeg3
            have hnon : G.neighborFinset y ≠ ∅ := by
              intro he; rw [he] at hdeg3; norm_num at hdeg3
            obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hnon
            have hcC : c ∈ C.verts := hNy_C hc
            have hcC11 : c ∈ C11.verts := by
              rw [hC11_verts, Finset.mem_insert]
              exact Or.inr hcC
            exact ⟨c, hcC11, (G.mem_neighborFinset y c).mp hc⟩
          obtain ⟨c, hcC11, hyc⟩ := hy_neigh_C11
          obtain ⟨r, hr⟩ := (CycleVec.mem_verts C11).mp hcC11
          have hcompl_singleton : ∀ v : V, v ∉ C11.verts → v = y := by
            intro v hv
            have hcompl_card : (Finset.univ \ C11.verts).card = 1 := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn, C11.card_verts]
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcompl_card
            have hy_mem' : y ∈ Finset.univ \ C11.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy_not_C11⟩
            have hay : a = y := by
              have hya : y ∈ ({a} : Finset V) := by rwa [← ha]
              exact (Finset.mem_singleton.mp hya).symm
            have hv_mem : v ∈ Finset.univ \ C11.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
            have hva : v ∈ ({a} : Finset V) := by rwa [← ha]
            exact (Finset.mem_singleton.mp hva).trans hay
          let P : PathVec G 0 :=
            { f := fun _ => y
              inj := fun a b _ => Fin.ext (by omega)
              adj := fun i => Fin.elim0 i }
          have hcover : ∀ v : V, v ∈ Set.range P.f ↔ v ∉ C11.verts := by
            intro v
            constructor
            · rintro ⟨_, rfl⟩; exact hy_not_C11
            · intro hv
              refine ⟨⟨0, by norm_num⟩, ?_⟩
              dsimp only [P]
              exact (hcompl_singleton v hv).symm
          have hcard : 0 + 1 + 11 = Fintype.card V := by omega
          exact hnotT (isTraceable_of_cycle_and_path_compl G C11 P hcover r (by simpa [P] using (hr ▸ hyc)) hcard)
        · -- k ∈ Ix, nextIdx k ∈ Iy: crossing, direct Hamiltonian path
          have hx_k : G.Adj x (C.f k) := (Finset.mem_filter.mp hkIx).2
          have hy_nk : G.Adj y (C.f (nextIdx k)) := (Finset.mem_filter.mp hnkIy).2
          let Q := breakCycleIntoPath C k y x hx_not hy_not hy_ne.symm hx_k hy_nk
          have hcardQ : 11 + 1 = Fintype.card V := by omega
          exact hnotT ⟨Q.f 0, Q.f (Fin.last 11), PathVec.toWalkAux 11 Q.f Q.adj, Q.isHamiltonian_of_card_eq hcardQ⟩
      · rcases hnkIx_or with hnkIx | hnkIy
        · -- k ∈ Iy, nextIdx k ∈ Ix: crossing, direct Hamiltonian path (swap)
          have hy_k : G.Adj y (C.f k) := (Finset.mem_filter.mp hkIy).2
          have hx_nk : G.Adj x (C.f (nextIdx k)) := (Finset.mem_filter.mp hnkIx).2
          let Q := breakCycleIntoPath C k x y hy_not hx_not hy_ne hy_k hx_nk
          have hcardQ : 11 + 1 = Fintype.card V := by omega
          exact hnotT ⟨Q.f 0, Q.f (Fin.last 11), PathVec.toWalkAux 11 Q.f Q.adj, Q.isHamiltonian_of_card_eq hcardQ⟩
        · -- k ∈ Iy, nextIdx k ∈ Iy: insert y into the cycle
          have hy_k : G.Adj y (C.f k) := (Finset.mem_filter.mp hkIy).2
          have hy_nk : G.Adj y (C.f (nextIdx k)) := (Finset.mem_filter.mp hnkIy).2
          let C11 := insertIntoCycle11 C y hy_not k hy_k hy_nk
          have hC11_verts : C11.verts = insert y C.verts := insertIntoCycle11_verts C y hy_not k hy_k hy_nk
          have hx_not_C11 : x ∉ C11.verts := by
            rw [hC11_verts, Finset.mem_insert]
            intro h
            rcases h with hxy' | hxC
            · exact hy_ne.symm hxy'
            · exact hx_not hxC
          have hx_neigh_C11 : ∃ c : V, c ∈ C11.verts ∧ G.Adj x c := by
            have hdeg3 : G.degree x = 3 := hcubic x
            rw [← G.card_neighborFinset_eq_degree] at hdeg3
            have hnon : G.neighborFinset x ≠ ∅ := by
              intro he; rw [he] at hdeg3; norm_num at hdeg3
            obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hnon
            have hcC : c ∈ C.verts := hNx_C hc
            have hcC11 : c ∈ C11.verts := by
              rw [hC11_verts, Finset.mem_insert]
              exact Or.inr hcC
            exact ⟨c, hcC11, (G.mem_neighborFinset x c).mp hc⟩
          obtain ⟨c, hcC11, hxc⟩ := hx_neigh_C11
          obtain ⟨r, hr⟩ := (CycleVec.mem_verts C11).mp hcC11
          have hcompl_singleton : ∀ v : V, v ∉ C11.verts → v = x := by
            intro v hv
            have hcompl_card : (Finset.univ \ C11.verts).card = 1 := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn, C11.card_verts]
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcompl_card
            have hx_mem' : x ∈ Finset.univ \ C11.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_not_C11⟩
            have hax : a = x := by
              have hxa : x ∈ ({a} : Finset V) := by rwa [← ha]
              exact (Finset.mem_singleton.mp hxa).symm
            have hv_mem : v ∈ Finset.univ \ C11.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
            have hva : v ∈ ({a} : Finset V) := by rwa [← ha]
            exact (Finset.mem_singleton.mp hva).trans hax
          let P : PathVec G 0 :=
            { f := fun _ => x
              inj := fun a b _ => Fin.ext (by omega)
              adj := fun i => Fin.elim0 i }
          have hcover : ∀ v : V, v ∈ Set.range P.f ↔ v ∉ C11.verts := by
            intro v
            constructor
            · rintro ⟨_, rfl⟩; exact hx_not_C11
            · intro hv
              refine ⟨⟨0, by norm_num⟩, ?_⟩
              dsimp only [P]
              exact (hcompl_singleton v hv).symm
          have hcard : 0 + 1 + 11 = Fintype.card V := by omega
          exact hnotT (isTraceable_of_cycle_and_path_compl G C11 P hcover r (by simpa [P] using (hr ▸ hxc)) hcard)
