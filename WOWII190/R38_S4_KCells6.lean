import WOWII190.R38_S4_KCells3
import WOWII190.R38_S4_KCells4
import WOWII190.R38_S4_KCells5

/-!
# `R38_S4_KCells6.lean` — `s = 4`, `k ≥ 3`: the `(5,1,1,1)` cell

Closes the last `|F| = 5` deep-fibre cell: `k = 3`, `n = 12`, fibres `(5,1,1,1)`.

`delZ_s4_kge3_cds_Tconn_deep_m5_4111_contra`: the deep vertex `v` of the size-5 fibre `F` is
universal in `F`; take `u ∈ F ∖ {v}` with a `T`-neighbour `t`, and a vertex `a` of one of the
three singleton fibres (its neighbourhood is all of `T`).  Then

  `D := {v, u, a, t}`

is a connected dominating set of size `4 = n - 8`:
`a` dominates all of `T`, `v` dominates `F ∖ {v}`, the remaining singletons are dominated by
`t ∈ T`, and connectivity is `t — a`, `t — u`, `u — v`.

Combined with `delZ_s4_kge3_cds_Tconn_deep_m5_contra` (KCells4) this exhausts `|F| = 5`.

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

/-- **The `(5,1,1,1)` cell**: `k = 3`, `n = 12`, deep vertex in a size-5 fibre. -/
theorem delZ_s4_kge3_cds_Tconn_deep_m5_4111_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hLs : Ls G < 8) (hn1 : 11 ≤ Fintype.card V)
    (S : Finset V) (hzS : z ∉ S) (hS3 : S.card = 3)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hTc : IsConnectedSet G (S ∪ {z}))
    (hn2 : Fintype.card V ≤ 12)
    (i0 : Fin (S.card + 1)) (hm5 : (delZ_s4_cutFiber z S f i0).card = 5)
    (hdeepF : ∃ v ∈ delZ_s4_cutFiber z S f i0, ∀ t ∈ S ∪ {z}, ¬ G.Adj v t) : False := by
  classical
  obtain ⟨v, hvF, hdeep⟩ := hdeepF
  have hsum := delZ_s4_cutFiber_sum_card z S f hzS
  have hfib_ge1 : ∀ i : Fin (S.card + 1), 1 ≤ (delZ_s4_cutFiber z S f i).card := fun i =>
    Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
  -- the `i0` split of the sum
  have hsplit : (∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card) =
      (delZ_s4_cutFiber z S f i0).card +
        ∑ i ∈ Finset.univ.erase i0, (delZ_s4_cutFiber z S f i).card :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
  have hcard_erase : (Finset.univ.erase i0 : Finset (Fin (S.card + 1))).card = S.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
    omega
  have hge_erase : S.card ≤ ∑ i ∈ Finset.univ.erase i0,
      (delZ_s4_cutFiber z S f i).card := by
    calc S.card = (Finset.univ.erase i0 : Finset (Fin (S.card + 1))).card := hcard_erase.symm
      _ = ∑ i ∈ Finset.univ.erase i0, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hfib_ge1 i
  have hsum_ge : S.card + 5 ≤ ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card := by
    rw [hsplit]; omega
  have hn_ge : 2 * S.card + 6 ≤ Fintype.card V := by
    have h := hsum_ge
    rw [hsum] at h
    omega
  have hn_le : Fintype.card V ≤ S.card + 9 := by omega
  have hk : S.card = 3 := hS3
  have hn : Fintype.card V = 12 := by omega
  -- every other fibre is a singleton
  have hOther : ∀ j : Fin (S.card + 1), j ≠ i0 →
      (delZ_s4_cutFiber z S f j).card = 1 := by
    intro j hj
    have hmemj : j ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    have hsplit2 : (∑ i ∈ Finset.univ.erase i0, (delZ_s4_cutFiber z S f i).card) =
        (delZ_s4_cutFiber z S f j).card +
          ∑ i ∈ (Finset.univ.erase i0).erase j, (delZ_s4_cutFiber z S f i).card :=
      (Finset.add_sum_erase (s := Finset.univ.erase i0)
        (f := fun i => (delZ_s4_cutFiber z S f i).card) hmemj).symm
    have hcard2 : ((Finset.univ.erase i0).erase j : Finset (Fin (S.card + 1))).card = 2 := by
      rw [Finset.card_erase_of_mem hmemj, hcard_erase, hk]
    have hge2 : 2 ≤ ∑ i ∈ (Finset.univ.erase i0).erase j,
        (delZ_s4_cutFiber z S f i).card := by
      calc 2 = ((Finset.univ.erase i0).erase j : Finset (Fin (S.card + 1))).card := hcard2.symm
        _ = ∑ i ∈ (Finset.univ.erase i0).erase j, (1 : ℕ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => hfib_ge1 i
    have hj1 := hfib_ge1 j
    have htot : ∑ i ∈ Finset.univ.erase i0, (delZ_s4_cutFiber z S f i).card = 3 := by
      have hsum12 : (∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card) = 8 := by
        rw [hsum, hn, hk]
      omega
    omega
  -- a singleton fibre
  have hne_univ : (Finset.univ.erase i0 : Finset (Fin (S.card + 1))).Nonempty :=
    Finset.card_pos.mp (by rw [hcard_erase]; omega)
  obtain ⟨j1, hj1⟩ := hne_univ
  have hj1ne : j1 ≠ i0 := (Finset.mem_erase.mp hj1).1
  have hcardj1 : (delZ_s4_cutFiber z S f j1).card = 1 := hOther j1 hj1ne
  obtain ⟨a, ha⟩ : (delZ_s4_cutFiber z S f j1).Nonempty :=
    Finset.card_pos.mp (by rw [hcardj1]; omega)
  have hT4 : (S ∪ {z} : Finset V).card = 4 := by
    have hdisj : Disjoint S ({z} : Finset V) :=
      Finset.disjoint_left.mpr (fun x hx hxz => hzS (Finset.mem_singleton.mp hxz ▸ hx))
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
    omega
  have haT : G.neighborFinset a = S ∪ {z} :=
    nbr_eq_T_of_single_fibre G z hrest S hzS f hno hT4 j1 hcardj1 ha
  have hmemT : ∀ t ∈ S ∪ {z}, G.Adj a t := fun t ht =>
    (G.mem_neighborFinset a t).mp (haT.symm ▸ ht)
  -- the deep vertex `v` is universal in `F`
  have hNsub : ∀ w, G.Adj v w → w ∈ delZ_s4_cutFiber z S f i0 := by
    intro w hvw
    rcases delZ_s4_cutFiber_closed G z S f hno i0 v hvF w hvw with h | h | h
    · exact h
    · exact absurd hvw (hdeep w (Finset.mem_union_left _ h))
    · exact absurd hvw (hdeep w (by rw [h]; exact Finset.mem_union_right _ (Finset.mem_singleton_self z)))
  have hv_univ : ∀ y ∈ (delZ_s4_cutFiber z S f i0).erase v, G.Adj v y := by
    intro y hy
    have hsubN : G.neighborFinset v ⊆ (delZ_s4_cutFiber z S f i0).erase v := by
      intro w hw
      have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      exact Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl v (h ▸ hvw), hNsub w hvw⟩
    have hdegv : 4 ≤ (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest v (fiber_mem_ne_z z S f i0 hvF)
    have herase : ((delZ_s4_cutFiber z S f i0).erase v).card = 4 := by
      rw [Finset.card_erase_of_mem hvF, hm5]
    have heq : G.neighborFinset v = (delZ_s4_cutFiber z S f i0).erase v :=
      Finset.eq_of_subset_of_card_le hsubN (by rw [herase]; exact hdegv)
    exact (G.mem_neighborFinset v y).mp (heq.symm ▸ hy)
  -- `u ∈ F ∖ {v}` with a `T`-neighbour `t`
  obtain ⟨u, huF, t, htT, hut⟩ := fiber_has_T_edge G hConn z S hzS f hno i0 hvF
  have huv : u ≠ v := by
    intro h; rw [h] at hut; exact hdeep t htT hut
  -- the CDS `D = {v, u, a, t}`
  let D : Finset V := insert v (insert u (insert a {t}))
  have hstep1 : IsConnectedSet G ({t} : Finset V) := isConnectedSet_singleton G t
  have hstep2 : IsConnectedSet G (insert a {t}) :=
    isConnectedSet_insert_of_adj G hstep1 (Finset.mem_singleton_self t) (hmemT t htT)
  have hstep3 : IsConnectedSet G (insert u (insert a {t})) :=
    isConnectedSet_insert_of_adj G hstep2
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self t)) hut
  have hstep4 : IsConnectedSet G (insert v (insert u (insert a {t}))) :=
    isConnectedSet_insert_of_adj G hstep3 (Finset.mem_insert_self u _)
      (hv_univ u (Finset.mem_erase.mpr ⟨huv, huF⟩))
  have hDconn : IsConnectedSet G D := hstep4
  have hvD : v ∈ D := Finset.mem_insert_self v _
  have huD : u ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_self u _)
  have haD : a ∈ D :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self a _))
  have htD : t ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self t)))
  have hDdom : IsDomSet G D := by
    intro w
    by_cases hwT : w ∈ S ∪ {z}
    · exact ⟨a, haD, Finset.mem_insert_of_mem ((G.mem_neighborFinset w a).mpr (hmemT w hwT).symm)⟩
    · have hmem : w ∈ Finset.univ.biUnion (delZ_s4_cutFiber z S f) := by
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
        by_cases hwv : w = v
        · refine ⟨v, hvD, ?_⟩
          rw [← hwv]; exact Finset.mem_insert_self w (G.neighborFinset w)
        · refine ⟨v, hvD, Finset.mem_insert_of_mem ?_⟩
          exact (G.mem_neighborFinset w v).mpr
            (hv_univ w (Finset.mem_erase.mpr ⟨hwv, hwj⟩)).symm
      · by_cases hj1j : j = j1
        · rw [hj1j] at hwj
          have hwa : w = a := Finset.card_le_one.mp (by rw [hcardj1]) w hwj a ha
          refine ⟨a, haD, ?_⟩
          rw [← hwa]; exact Finset.mem_insert_self w (G.neighborFinset w)
        · have hNj : (delZ_s4_cutFiber z S f j).card = 1 := hOther j hj0
          have hNw : G.neighborFinset w = S ∪ {z} :=
            nbr_eq_T_of_single_fibre G z hrest S hzS f hno hT4 j hNj hwj
          have hwt : G.Adj w t := (G.mem_neighborFinset w t).mp (hNw.symm ▸ htT)
          exact ⟨t, htD, Finset.mem_insert_of_mem ((G.mem_neighborFinset w t).mpr hwt)⟩
  have hDcard : D.card ≤ Fintype.card V - 8 := by
    have h1 : D.card ≤ (insert u (insert a ({t} : Finset V))).card + 1 :=
      Finset.card_insert_le v _
    have h2 : (insert u (insert a ({t} : Finset V))).card ≤
        (insert a ({t} : Finset V)).card + 1 := Finset.card_insert_le u _
    have h3 : (insert a ({t} : Finset V)).card ≤ 2 := by
      have h3a := Finset.card_insert_le a ({t} : Finset V)
      rw [Finset.card_singleton] at h3a
      omega
    rw [hn]
    omega
  exact delZ_s4_cds_contra G hLs hn1 D hDcard hDconn hDdom

#print axioms WOWII190.delZ_s4_kge3_cds_Tconn_deep_m5_4111_contra

end WOWII190
