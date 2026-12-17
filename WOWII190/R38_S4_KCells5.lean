import WOWII190.R38_S4_KCells3
import WOWII190.R38_S4_KCells4

/-!
# `R38_S4_KCells5.lean` — `s = 4`, `k ≥ 3`: the two-deep-fibre cell and the unique-deep-fibre reduction

Continues `R38_S4_KCells4.lean`.

* `delZ_s4_kge3_cds_two_deep_contra` — **two deep fibres force the single cell `(5,5,1,1)`**
  (`k = 3`, `n = 16`, two fibres of size 5 each holding a deep vertex, two singleton fibres)
  and that cell dies: `D := T ∪ {v₀, u₀, v₁, u₁}` (deep vertex + a fibre vertex meeting `T`,
  for each of the two fibres) is a CDS of size `≤ |T| + 4 = 8 = n - 8`.
  Indeed `Σ |F_i| ≥ 5 + 5 + (k-1)` gives `n ≥ 2k + 10`, so `k = 3`, `n = 16`, `Σ = 12`,
  and the two deep fibres have size exactly 5 while the other two are singletons.
* `delZ_s4_kge3_Tconn_big_of_unique` — replaces the socket `hBig5deep` by the socket
  `hUniqDeep` (a *unique* deep fibre: a deep vertex `v ∈ F_{i0}` together with
  "`T` dominates everything outside `T ∪ F_{i0}`").  The hypothesis `∃ i, 5 ≤ |F_i|` of
  `hBig5deep` is implied by the existence of a deep vertex.

0 sorry, no custom axioms, no `native_decide`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma fiber_mem_ne_z (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (i : Fin k) {x : V}
    (hx : x ∈ delZ_s4_cutFiber z S f i) : x ≠ z :=
  (Finset.mem_filter.mp hx).2.choose.1

private lemma fiber_mem_notS (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (i : Fin k) {x : V}
    (hx : x ∈ delZ_s4_cutFiber z S f i) : x ∉ S :=
  (Finset.mem_filter.mp hx).2.choose.2

private lemma fiber_has_T_edge (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (i : Fin (S.card + 1)) {x : V} (hx : x ∈ delZ_s4_cutFiber z S f i) :
    ∃ a ∈ delZ_s4_cutFiber z S f i, ∃ t ∈ S ∪ {z}, G.Adj a t := by
  obtain ⟨a, ha, b, hb, hadj⟩ :=
    delZ_s4_exists_edge_leaving G hConn (delZ_s4_cutFiber z S f i) hx
      (delZ_s4_cutFiber_not_mem_z z S f i)
  refine ⟨a, ha, ?_⟩
  rcases delZ_s4_cutFiber_closed G z S f hno i a ha b hadj with h | h | h
  · exact absurd h hb
  · exact ⟨b, Finset.mem_union_left _ h, hadj⟩
  · exact ⟨b, by rw [h]; exact Finset.mem_union_right _ (Finset.mem_singleton_self z), hadj⟩

private lemma nbr_eq_T_of_single_fibre (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hT4 : (S ∪ {z} : Finset V).card = 4)
    (j : Fin (S.card + 1)) (hj : (delZ_s4_cutFiber z S f j).card = 1)
    {b : V} (hb : b ∈ delZ_s4_cutFiber z S f j) :
    G.neighborFinset b = S ∪ {z} := by
  classical
  have hbz : b ≠ z := fiber_mem_ne_z z S f j hb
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

/-- A deep vertex forces its fibre to have size `≥ 5`. -/
private lemma card_ge5_of_deep (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (i : Fin (S.card + 1)) {v : V} (hv : v ∈ delZ_s4_cutFiber z S f i)
    (hdeep : ∀ t ∈ S ∪ {z}, ¬ G.Adj v t) :
    5 ≤ (delZ_s4_cutFiber z S f i).card := by
  classical
  have hvz : v ≠ z := fiber_mem_ne_z z S f i hv
  have hdeg : 4 ≤ (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest v hvz
  have hsub : insert v (G.neighborFinset v) ⊆ delZ_s4_cutFiber z S f i := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hwN
    · exact hv
    · have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hwN
      rcases delZ_s4_cutFiber_closed G z S f hno i v hv w hvw with h | h | h
      · exact h
      · exact absurd hvw (hdeep w (Finset.mem_union_left _ h))
      · exact absurd hvw (hdeep w (by rw [h]; exact Finset.mem_union_right _ (Finset.mem_singleton_self z)))
  have hv_notN : v ∉ G.neighborFinset v := by
    simp only [G.mem_neighborFinset]; exact G.loopless.irrefl v
  have h1 := Finset.card_le_card hsub
  have h2 : (insert v (G.neighborFinset v)).card = (G.neighborFinset v).card + 1 :=
    Finset.card_insert_of_notMem hv_notN
  omega

/-- **The `(5,5,1,1)` cell**: two deep fibres cannot coexist. -/
theorem delZ_s4_kge3_cds_two_deep_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hLs : Ls G < 8) (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 16)
    (S : Finset V) (hzS : z ∉ S) (hS3 : 3 ≤ S.card)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hTc : IsConnectedSet G (S ∪ {z}))
    (i0 i1 : Fin (S.card + 1)) (h01 : i0 ≠ i1)
    (hdeep0 : ∃ v ∈ delZ_s4_cutFiber z S f i0, ∀ t ∈ S ∪ {z}, ¬ G.Adj v t)
    (hdeep1 : ∃ v ∈ delZ_s4_cutFiber z S f i1, ∀ t ∈ S ∪ {z}, ¬ G.Adj v t) : False := by
  classical
  obtain ⟨v0, hv0, hd0⟩ := hdeep0
  obtain ⟨v1, hv1, hd1⟩ := hdeep1
  have hsum := delZ_s4_cutFiber_sum_card z S f hzS
  have hfib_ge1 : ∀ i : Fin (S.card + 1), 1 ≤ (delZ_s4_cutFiber z S f i).card := fun i =>
    Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
  have hm0 : 5 ≤ (delZ_s4_cutFiber z S f i0).card := card_ge5_of_deep G z hrest S f hno i0 hv0 hd0
  have hm1 : 5 ≤ (delZ_s4_cutFiber z S f i1).card := card_ge5_of_deep G z hrest S f hno i1 hv1 hd1
  -- split the sum
  have hA : (∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card) =
      (delZ_s4_cutFiber z S f i0).card +
        ∑ i ∈ Finset.univ.erase i0, (delZ_s4_cutFiber z S f i).card :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
  have hB : (∑ i ∈ Finset.univ.erase i0, (delZ_s4_cutFiber z S f i).card) =
      (delZ_s4_cutFiber z S f i1).card +
        ∑ i ∈ (Finset.univ.erase i0).erase i1, (delZ_s4_cutFiber z S f i).card :=
    (Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨Ne.symm h01, Finset.mem_univ i1⟩)).symm
  have hcard_others : ((Finset.univ.erase i0).erase i1 : Finset (Fin (S.card + 1))).card + 1 =
      S.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm h01, Finset.mem_univ i1⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
    omega
  have hge_others : ((Finset.univ.erase i0).erase i1 : Finset (Fin (S.card + 1))).card ≤
      ∑ i ∈ (Finset.univ.erase i0).erase i1, (delZ_s4_cutFiber z S f i).card := by
    calc ((Finset.univ.erase i0).erase i1 : Finset (Fin (S.card + 1))).card
        = ∑ i ∈ (Finset.univ.erase i0).erase i1, (1 : ℕ) := by simp
      _ ≤ ∑ i ∈ (Finset.univ.erase i0).erase i1, (delZ_s4_cutFiber z S f i).card :=
          Finset.sum_le_sum fun i _ => hfib_ge1 i
  have hle : S.card + 9 ≤ ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card := by
    rw [hA, hB]
    omega
  have hsum_ge : S.card + 9 ≤ Fintype.card V - 1 - S.card := by
    rw [← hsum]; exact hle
  have hn_lb : 2 * S.card + 10 ≤ Fintype.card V := by omega
  have hk : S.card = 3 := by omega
  have hn : Fintype.card V = 16 := by omega
  have hSig : ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card = 12 := by
    rw [hsum, hn, hk]
  rw [hA, hB] at hSig
  have hF0card : (delZ_s4_cutFiber z S f i0).card = 5 := by omega
  have hF1card : (delZ_s4_cutFiber z S f i1).card = 5 := by omega
  -- the two other fibres are singletons
  have hOther : ∀ j : Fin (S.card + 1), j ≠ i0 → j ≠ i1 →
      (delZ_s4_cutFiber z S f j).card = 1 := by
    intro j hj0 hj1
    have hmemj : j ∈ (Finset.univ.erase i0).erase i1 :=
      Finset.mem_erase.mpr ⟨hj1, Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩⟩
    have hsplitj := (Finset.add_sum_erase (s := (Finset.univ.erase i0).erase i1)
      (f := fun i => (delZ_s4_cutFiber z S f i).card) hmemj).symm
    have hcard2 : ((((Finset.univ.erase i0).erase i1).erase j :
        Finset (Fin (S.card + 1))).card) + 2 = S.card := by
      rw [Finset.card_erase_of_mem hmemj]
      omega
    have hge2 : (((Finset.univ.erase i0).erase i1).erase j :
        Finset (Fin (S.card + 1))).card ≤
        ∑ i ∈ ((Finset.univ.erase i0).erase i1).erase j,
          (delZ_s4_cutFiber z S f i).card := by
      calc (((Finset.univ.erase i0).erase i1).erase j :
            Finset (Fin (S.card + 1))).card
          = ∑ i ∈ ((Finset.univ.erase i0).erase i1).erase j, (1 : ℕ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => hfib_ge1 i
    have hjge1 := hfib_ge1 j
    -- rewrite the total sum through the j-split
    have htot : (delZ_s4_cutFiber z S f i0).card +
        ((delZ_s4_cutFiber z S f i1).card +
          ((delZ_s4_cutFiber z S f j).card +
            ∑ i ∈ ((Finset.univ.erase i0).erase i1).erase j,
              (delZ_s4_cutFiber z S f i).card)) = 12 := by
      rw [← hsplitj]
      exact hSig
    omega
  -- `T` has 4 elements
  have hT4 : (S ∪ {z} : Finset V).card = 4 := by
    have hdisj : Disjoint S ({z} : Finset V) :=
      Finset.disjoint_left.mpr (fun x hx hxz => hzS (Finset.mem_singleton.mp hxz ▸ hx))
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
    omega
  -- deep vertices are universal in their fibre
  have huniv0 : ∀ y ∈ (delZ_s4_cutFiber z S f i0).erase v0, G.Adj v0 y := by
    intro y hy
    have hNsub : ∀ w, G.Adj v0 w → w ∈ delZ_s4_cutFiber z S f i0 := by
      intro w hvw
      rcases delZ_s4_cutFiber_closed G z S f hno i0 v0 hv0 w hvw with h | h | h
      · exact h
      · exact absurd hvw (hd0 w (Finset.mem_union_left _ h))
      · exact absurd hvw (hd0 w (by rw [h]; exact Finset.mem_union_right _ (Finset.mem_singleton_self z)))
    have hsubN : G.neighborFinset v0 ⊆ (delZ_s4_cutFiber z S f i0).erase v0 := by
      intro w hw
      have hvw : G.Adj v0 w := (G.mem_neighborFinset v0 w).mp hw
      exact Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl v0 (h ▸ hvw), hNsub w hvw⟩
    have hdegv : 4 ≤ (G.neighborFinset v0).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest v0 (fiber_mem_ne_z z S f i0 hv0)
    have herase : ((delZ_s4_cutFiber z S f i0).erase v0).card = 4 := by
      rw [Finset.card_erase_of_mem hv0, hF0card]
    have heq : G.neighborFinset v0 = (delZ_s4_cutFiber z S f i0).erase v0 :=
      Finset.eq_of_subset_of_card_le hsubN (by rw [herase]; exact hdegv)
    exact (G.mem_neighborFinset v0 y).mp (heq.symm ▸ hy)
  have huniv1 : ∀ y ∈ (delZ_s4_cutFiber z S f i1).erase v1, G.Adj v1 y := by
    intro y hy
    have hNsub : ∀ w, G.Adj v1 w → w ∈ delZ_s4_cutFiber z S f i1 := by
      intro w hvw
      rcases delZ_s4_cutFiber_closed G z S f hno i1 v1 hv1 w hvw with h | h | h
      · exact h
      · exact absurd hvw (hd1 w (Finset.mem_union_left _ h))
      · exact absurd hvw (hd1 w (by rw [h]; exact Finset.mem_union_right _ (Finset.mem_singleton_self z)))
    have hsubN : G.neighborFinset v1 ⊆ (delZ_s4_cutFiber z S f i1).erase v1 := by
      intro w hw
      have hvw : G.Adj v1 w := (G.mem_neighborFinset v1 w).mp hw
      exact Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl v1 (h ▸ hvw), hNsub w hvw⟩
    have hdegv : 4 ≤ (G.neighborFinset v1).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest v1 (fiber_mem_ne_z z S f i1 hv1)
    have herase : ((delZ_s4_cutFiber z S f i1).erase v1).card = 4 := by
      rw [Finset.card_erase_of_mem hv1, hF1card]
    have heq : G.neighborFinset v1 = (delZ_s4_cutFiber z S f i1).erase v1 :=
      Finset.eq_of_subset_of_card_le hsubN (by rw [herase]; exact hdegv)
    exact (G.mem_neighborFinset v1 y).mp (heq.symm ▸ hy)
  -- vertices of the two deep fibres meeting `T`
  obtain ⟨u0, hu0, t0, ht0, hut0⟩ := fiber_has_T_edge G hConn z S hzS f hno i0 hv0
  obtain ⟨u1, hu1, t1, ht1, hut1⟩ := fiber_has_T_edge G hConn z S hzS f hno i1 hv1
  have hu0v0 : u0 ≠ v0 := by
    intro h; rw [h] at hut0; exact hd0 t0 ht0 hut0
  have hu1v1 : u1 ≠ v1 := by
    intro h; rw [h] at hut1; exact hd1 t1 ht1 hut1
  -- the connected dominating set
  let D : Finset V := insert v0 (insert u0 (insert v1 (insert u1 (S ∪ {z}))))
  have hstep1 : IsConnectedSet G (insert u1 (S ∪ {z})) :=
    isConnectedSet_insert_of_adj G hTc ht1 hut1
  have hstep2 : IsConnectedSet G (insert v1 (insert u1 (S ∪ {z}))) :=
    isConnectedSet_insert_of_adj G hstep1 (Finset.mem_insert_self u1 _)
      (huniv1 u1 (Finset.mem_erase.mpr ⟨hu1v1, hu1⟩))
  have hstep3 : IsConnectedSet G (insert u0 (insert v1 (insert u1 (S ∪ {z})))) :=
    isConnectedSet_insert_of_adj G hstep2
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht0)) hut0
  have hstep4 : IsConnectedSet G (insert v0 (insert u0 (insert v1 (insert u1 (S ∪ {z}))))) :=
    isConnectedSet_insert_of_adj G hstep3 (Finset.mem_insert_self u0 _)
      (huniv0 u0 (Finset.mem_erase.mpr ⟨hu0v0, hu0⟩))
  have hDconn : IsConnectedSet G D := hstep4
  have hmemT : ∀ t ∈ (S ∪ {z} : Finset V), t ∈ D := fun t ht =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem ht)))
  have hv0D : v0 ∈ D := Finset.mem_insert_self v0 _
  have hv1D : v1 ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_insert_self v1 _))
  have hu0D : u0 ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_self u0 _)
  have hu1D : u1 ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_insert_self u1 _)))
  have hzT : z ∈ S ∪ {z} := Finset.mem_union_right _ (Finset.mem_singleton_self z)
  have hDdom : IsDomSet G D := by
    intro w
    by_cases hwT : w ∈ S ∪ {z}
    · exact ⟨w, hmemT w hwT, Finset.mem_insert_self w (G.neighborFinset w)⟩
    · -- `w` lies in a fibre
      have hmem : w ∈ Finset.univ.biUnion (delZ_s4_cutFiber z S f) := by
        have hun := delZ_s4_cutFiber_union z S f hzS
        have hwmem : w ∈ (Finset.univ.biUnion (delZ_s4_cutFiber z S f)) ∪ insert z S := by
          rw [hun]; exact Finset.mem_univ w
        rcases Finset.mem_union.mp hwmem with h | h
        · exact h
        · exfalso
          rcases Finset.mem_insert.mp h with hz | hS
          · exact hwT (by rw [hz]; exact Finset.mem_union_right _ (Finset.mem_singleton_self z))
          · exact hwT (Finset.mem_union_left _ hS)
      obtain ⟨j, _, hwj⟩ := Finset.mem_biUnion.mp hmem
      by_cases hj0 : j = i0
      · rw [hj0] at hwj
        by_cases hwv : w = v0
        · refine ⟨v0, hv0D, ?_⟩
          rw [← hwv]; exact Finset.mem_insert_self w (G.neighborFinset w)
        · refine ⟨v0, hv0D, Finset.mem_insert_of_mem ?_⟩
          exact (G.mem_neighborFinset w v0).mpr
            (huniv0 w (Finset.mem_erase.mpr ⟨hwv, hwj⟩)).symm
      · by_cases hj1 : j = i1
        · rw [hj1] at hwj
          by_cases hwv : w = v1
          · refine ⟨v1, hv1D, ?_⟩
            rw [← hwv]; exact Finset.mem_insert_self w (G.neighborFinset w)
          · refine ⟨v1, hv1D, Finset.mem_insert_of_mem ?_⟩
            exact (G.mem_neighborFinset w v1).mpr
              (huniv1 w (Finset.mem_erase.mpr ⟨hwv, hwj⟩)).symm
        · have hjcard : (delZ_s4_cutFiber z S f j).card = 1 := hOther j hj0 hj1
          have hNw : G.neighborFinset w = S ∪ {z} :=
            nbr_eq_T_of_single_fibre G z hrest S hzS f hno hT4 j hjcard hwj
          have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp (hNw.symm ▸ hzT)
          exact ⟨z, hmemT z hzT, Finset.mem_insert_of_mem ((G.mem_neighborFinset w z).mpr hwz)⟩
  have hDcard : D.card ≤ Fintype.card V - 8 := by
    have h1 : D.card ≤ (insert u0 (insert v1 (insert u1 (S ∪ {z} : Finset V)))).card + 1 :=
      Finset.card_insert_le v0 _
    have h2 : (insert u0 (insert v1 (insert u1 (S ∪ {z} : Finset V)))).card ≤
        (insert v1 (insert u1 (S ∪ {z} : Finset V))).card + 1 :=
      Finset.card_insert_le u0 _
    have h3 : (insert v1 (insert u1 (S ∪ {z} : Finset V))).card ≤
        (insert u1 (S ∪ {z} : Finset V)).card + 1 :=
      Finset.card_insert_le v1 _
    have h4 : (insert u1 (S ∪ {z} : Finset V)).card ≤
        (S ∪ {z} : Finset V).card + 1 :=
      Finset.card_insert_le u1 _
    rw [hn]
    omega
  exact delZ_s4_cds_contra G hLs hn1 D hDcard hDconn hDdom

/-- **Reduction of `hBig5deep` to the unique-deep-fibre socket `hUniqDeep`.** -/
theorem delZ_s4_kge3_Tconn_big_of_unique (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 16)
    (hLs : Ls G < 8)
    (hUniqDeep : ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ∀ (i0 : Fin (S.card + 1)) (v : V), v ∈ delZ_s4_cutFiber z S f i0 →
      (∀ t ∈ S ∪ {z}, ¬ G.Adj v t) →
      (∀ w : V, w ∉ S ∪ {z} → w ∉ delZ_s4_cutFiber z S f i0 →
        ∃ t ∈ S ∪ {z}, G.Adj t w) →
      IsConnectedSet G (S ∪ {z}) → IsTraceable G) :
    ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      (∃ i : Fin (S.card + 1), 5 ≤ (delZ_s4_cutFiber z S f i).card) →
      (∃ v : V, v ∉ S ∪ {z} ∧ ∀ t ∈ S ∪ {z}, ¬ G.Adj v t) →
      IsConnectedSet G (S ∪ {z}) → IsTraceable G := by
  classical
  intro S hzS hS3 f hf hno hBig5 hdeep hTc
  obtain ⟨v, hvT, hdeepv⟩ := hdeep
  obtain ⟨i0, hvi0, hcard5, hNsub, u, hu, t, htT, hut⟩ :=
    delZ_s4_deep_vertex_fibre G hConn z hrest S hzS f hno hvT hdeepv
  by_cases hex : ∃ j : Fin (S.card + 1), j ≠ i0 ∧
      ∃ w ∈ delZ_s4_cutFiber z S f j, ∀ t' ∈ S ∪ {z}, ¬ G.Adj w t'
  · obtain ⟨j, hji0, hdeepj⟩ := hex
    exact (delZ_s4_kge3_cds_two_deep_contra G hConn z hrest hLs hn1 hn2 S hzS hS3 f hf
      hno hTc i0 j (Ne.symm hji0) ⟨v, hvi0, hdeepv⟩ hdeepj).elim
  · -- `T` dominates everything outside `T ∪ F_{i0}`
    have hnotdeep : ∀ w : V, w ∉ S ∪ {z} → w ∉ delZ_s4_cutFiber z S f i0 →
        ∃ t' ∈ S ∪ {z}, G.Adj t' w := by
      intro w hwT hwF
      by_contra hcon
      push_neg at hcon
      have hw : w ∈ Finset.univ.biUnion (delZ_s4_cutFiber z S f) := by
        have hun := delZ_s4_cutFiber_union z S f hzS
        have hwmem : w ∈ (Finset.univ.biUnion (delZ_s4_cutFiber z S f)) ∪ insert z S := by
          rw [hun]; exact Finset.mem_univ w
        rcases Finset.mem_union.mp hwmem with h | h
        · exact h
        · exfalso
          rcases Finset.mem_insert.mp h with hz | hS
          · exact hwT (by rw [hz]; exact Finset.mem_union_right _ (Finset.mem_singleton_self z))
          · exact hwT (Finset.mem_union_left _ hS)
      obtain ⟨j, _, hwj⟩ := Finset.mem_biUnion.mp hw
      have hji0 : j ≠ i0 := by
        intro h
        rw [h] at hwj
        exact hwF hwj
      exact hex ⟨j, hji0, w, hwj, fun t' ht' hadj => hcon t' ht' hadj.symm⟩
    exact hUniqDeep S hzS hS3 f hf hno i0 v hvi0 hdeepv hnotdeep hTc

#print axioms WOWII190.delZ_s4_kge3_cds_two_deep_contra
#print axioms WOWII190.delZ_s4_kge3_Tconn_big_of_unique

end WOWII190
