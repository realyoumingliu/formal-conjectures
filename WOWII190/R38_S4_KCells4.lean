import WOWII190.R38_S4_KCells2
import WOWII190.R38_S4_KCells2_ext

/-!
# `R38_S4_KCells4.lean` — `s = 4`, `k ≥ 3`: deep-vertex fibre structure and the `m = 5` cell

Continues `R38_S4_KCells3.lean` (`hBigTc` ⇐ `hBig5deep`: `T` connected, fibre `≥ 5`, deep vertex).

* `delZ_s4_deep_vertex_fibre` — a *deep* vertex `v` (no neighbour in `T = S ∪ {z}`) lies in a
  fibre `F` with `|F| ≥ 5`, `N(v) ⊆ F` (so `F` is closed about `v`), and `F` carries an edge
  into `T`.
* `delZ_s4_kge3_cds_Tconn_deep_m5_contra` — if moreover `|F| = 5`, every vertex outside
  `T ∪ F` is `T`-dominated, and `S.card + 2 ≤ n - 8`, then `D := T ∪ {u}` (`u ∈ F` with a
  `T`-neighbour) is a connected dominating set of size `S.card + 2 ≤ n - 8`: contradiction.
  This closes all `|F| = 5` deep-fibre cells except the budget-tight `(5,1,1,1)` (`k = 3`,
  `n = 12`, `S.card + 2 = 5 > 4 = n - 8`).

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

/-- Every fibre has an edge into `T = S ∪ {z}`. -/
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

/-- Structure of a deep vertex: it sits in a fibre of size `≥ 5` containing all its neighbours,
and that fibre has an edge into `T`. -/
theorem delZ_s4_deep_vertex_fibre (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    {v : V} (hvT : v ∉ S ∪ {z})
    (hdeep : ∀ t ∈ S ∪ {z}, ¬ G.Adj v t) :
    ∃ i0 : Fin (S.card + 1), v ∈ delZ_s4_cutFiber z S f i0 ∧
      5 ≤ (delZ_s4_cutFiber z S f i0).card ∧
      (∀ w, G.Adj v w → w ∈ delZ_s4_cutFiber z S f i0) ∧
      (∃ u ∈ delZ_s4_cutFiber z S f i0, ∃ t ∈ S ∪ {z}, G.Adj u t) := by
  classical
  have hvz : v ≠ z := fun h =>
    hvT (by rw [h]; exact Finset.mem_union_right _ (Finset.mem_singleton_self z))
  have hmem : v ∈ Finset.univ.biUnion (delZ_s4_cutFiber z S f) := by
    have hun := delZ_s4_cutFiber_union z S f hzS
    have hvmem : v ∈ (Finset.univ.biUnion (delZ_s4_cutFiber z S f)) ∪ insert z S := by
      rw [hun]; exact Finset.mem_univ v
    rcases Finset.mem_union.mp hvmem with h | h
    · exact h
    · exfalso
      rcases Finset.mem_insert.mp h with hz | hS
      · exact hvT (by rw [hz]; exact Finset.mem_union_right _ (Finset.mem_singleton_self z))
      · exact hvT (Finset.mem_union_left _ hS)
  obtain ⟨i0, _, hvi0⟩ := Finset.mem_biUnion.mp hmem
  have hNsub : ∀ w, G.Adj v w → w ∈ delZ_s4_cutFiber z S f i0 := by
    intro w hvw
    rcases delZ_s4_cutFiber_closed G z S f hno i0 v hvi0 w hvw with h | h | h
    · exact h
    · exact absurd hvw (hdeep w (Finset.mem_union_left _ h))
    · exact absurd hvw (hdeep w (by rw [h]; exact Finset.mem_union_right _ (Finset.mem_singleton_self z)))
  have hdeg : 4 ≤ (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest v hvz
  have hv_notN : v ∉ G.neighborFinset v := by
    simp only [G.mem_neighborFinset]; exact G.loopless.irrefl v
  have hsub : insert v (G.neighborFinset v) ⊆ delZ_s4_cutFiber z S f i0 := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hwN
    · exact hvi0
    · exact hNsub w ((G.mem_neighborFinset v w).mp hwN)
  have hcard5 : 5 ≤ (delZ_s4_cutFiber z S f i0).card := by
    have h1 := Finset.card_le_card hsub
    have h2 : (insert v (G.neighborFinset v)).card = (G.neighborFinset v).card + 1 :=
      Finset.card_insert_of_notMem hv_notN
    omega
  obtain ⟨u, hu, t, htT, hut⟩ :=
    fiber_has_T_edge G hConn z S hzS f hno i0 hvi0
  exact ⟨i0, hvi0, hcard5, hNsub, u, hu, t, htT, hut⟩

/-- **The `|F| = 5` deep-fibre cell** (all vertices outside `T ∪ F` are `T`-dominated):
`D := T ∪ {u}` is a CDS of size `S.card + 2 ≤ n - 8`. -/
theorem delZ_s4_kge3_cds_Tconn_deep_m5_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hLs : Ls G < 8) (hn1 : 11 ≤ Fintype.card V)
    (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hTc : IsConnectedSet G (S ∪ {z}))
    (i0 : Fin (S.card + 1)) (hm5 : (delZ_s4_cutFiber z S f i0).card = 5)
    (hdeepF : ∃ v ∈ delZ_s4_cutFiber z S f i0, ∀ t ∈ S ∪ {z}, ¬ G.Adj v t)
    (hnotdeep : ∀ w : V, w ∉ S ∪ {z} → w ∉ delZ_s4_cutFiber z S f i0 →
      ∃ t ∈ S ∪ {z}, G.Adj t w)
    (hbudget : S.card + 2 ≤ Fintype.card V - 8) : False := by
  classical
  let F : Finset V := delZ_s4_cutFiber z S f i0
  have hm5F : F.card = 5 := hm5
  obtain ⟨v, hvF, hdeep⟩ := hdeepF
  have hvz : v ≠ z := fiber_mem_ne_z z S f i0 hvF
  have hNsub : ∀ w, G.Adj v w → w ∈ F := by
    intro w hvw
    rcases delZ_s4_cutFiber_closed G z S f hno i0 v hvF w hvw with h | h | h
    · exact h
    · exact absurd hvw (hdeep w (Finset.mem_union_left _ h))
    · exact absurd hvw (hdeep w (by rw [h]; exact Finset.mem_union_right _ (Finset.mem_singleton_self z)))
  have hdegv : 4 ≤ (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest v hvz
  -- `v` is adjacent to every other vertex of `F`
  have hv_univ : ∀ y ∈ F.erase v, G.Adj v y := by
    intro y hy
    have hyv : y ≠ v := (Finset.mem_erase.mp hy).1
    have hsubN : G.neighborFinset v ⊆ F.erase v := by
      intro w hw
      have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      exact Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl v (h ▸ hvw), hNsub w hvw⟩
    have herase : (F.erase v).card = 4 := by
      rw [Finset.card_erase_of_mem hvF]; omega
    have heq : G.neighborFinset v = F.erase v :=
      Finset.eq_of_subset_of_card_le hsubN (by rw [herase]; exact hdegv)
    exact (G.mem_neighborFinset v y).mp (heq.symm ▸ hy)
  -- a vertex `u ∈ F` with a `T`-neighbour (necessarily `u ≠ v`)
  obtain ⟨u, huF, t, htT, hut⟩ := fiber_has_T_edge G hConn z S hzS f hno i0 hvF
  have huv : u ≠ v := by
    intro h
    rw [h] at hut
    exact hdeep t htT hut
  have hu_notT : u ∉ S ∪ {z} := by
    intro h
    rcases Finset.mem_union.mp h with hS | hz
    · exact fiber_mem_notS z S f i0 huF hS
    · exact fiber_mem_ne_z z S f i0 huF (Finset.mem_singleton.mp hz)
  have hTcard : (S ∪ {z} : Finset V).card = S.card + 1 := by
    have hdisj : Disjoint S ({z} : Finset V) :=
      Finset.disjoint_left.mpr (fun x hx hxz => hzS (Finset.mem_singleton.mp hxz ▸ hx))
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
  have hDconn : IsConnectedSet G (insert u (S ∪ {z})) :=
    isConnectedSet_insert_of_adj G hTc htT hut
  have hDdom : IsDomSet G (insert u (S ∪ {z})) := by
    intro w
    by_cases hwT : w ∈ S ∪ {z}
    · exact ⟨w, Finset.mem_insert_of_mem hwT, Finset.mem_insert_self w (G.neighborFinset w)⟩
    · by_cases hwF : w ∈ F
      · by_cases hwu : w = u
        · exact ⟨u, Finset.mem_insert_self u _,
            by rw [← hwu]; exact Finset.mem_insert_self w (G.neighborFinset w)⟩
        · by_cases hwv : w = v
          · refine ⟨u, Finset.mem_insert_self u _, Finset.mem_insert_of_mem ?_⟩
            refine (G.mem_neighborFinset w u).mpr ?_
            rw [hwv]
            exact hv_univ u (Finset.mem_erase.mpr ⟨huv, huF⟩)
          · by_cases hTw : ∃ t' ∈ S ∪ {z}, G.Adj w t'
            · obtain ⟨t', ht', hwt⟩ := hTw
              exact ⟨t', Finset.mem_insert_of_mem ht',
                Finset.mem_insert_of_mem ((G.mem_neighborFinset w t').mpr hwt)⟩
            · -- `w` is deep too: it is adjacent to `u`
              have hdeepw : ∀ t' ∈ S ∪ {z}, ¬ G.Adj w t' := by
                intro t' ht' hadj
                exact hTw ⟨t', ht', hadj⟩
              have hwz : w ≠ z := fiber_mem_ne_z z S f i0 hwF
              have hdegw : 4 ≤ (G.neighborFinset w).card := by
                rw [G.card_neighborFinset_eq_degree]; exact hrest w hwz
              have hNwsub : ∀ y, G.Adj w y → y ∈ F := by
                intro y hwy
                rcases delZ_s4_cutFiber_closed G z S f hno i0 w hwF y hwy with h | h | h
                · exact h
                · exact absurd hwy (hdeepw y (Finset.mem_union_left _ h))
                · exact absurd hwy (hdeepw y (by rw [h]; exact Finset.mem_union_right _ (Finset.mem_singleton_self z)))
              have hsubNw : G.neighborFinset w ⊆ F.erase w := by
                intro y hy
                have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp hy
                exact Finset.mem_erase.mpr
                  ⟨fun h => G.loopless.irrefl w (h ▸ hwy), hNwsub y hwy⟩
              have herasew : (F.erase w).card = 4 := by
                rw [Finset.card_erase_of_mem hwF]; omega
              have heqw : G.neighborFinset w = F.erase w :=
                Finset.eq_of_subset_of_card_le hsubNw (by rw [herasew]; exact hdegw)
              have hwu_adj : G.Adj w u :=
                (G.mem_neighborFinset w u).mp (heqw.symm ▸ Finset.mem_erase.mpr ⟨Ne.symm hwu, huF⟩)
              exact ⟨u, Finset.mem_insert_self u _,
                Finset.mem_insert_of_mem ((G.mem_neighborFinset w u).mpr hwu_adj)⟩
      · obtain ⟨t', ht', hwt⟩ := hnotdeep w hwT hwF
        exact ⟨t', Finset.mem_insert_of_mem ht',
          Finset.mem_insert_of_mem ((G.mem_neighborFinset w t').mpr hwt.symm)⟩
  have hDcard : (insert u (S ∪ {z})).card ≤ Fintype.card V - 8 := by
    rw [Finset.card_insert_of_notMem hu_notT, hTcard]
    exact hbudget
  exact delZ_s4_cds_contra G hLs hn1 (insert u (S ∪ {z})) hDcard hDconn hDdom

#print axioms WOWII190.delZ_s4_deep_vertex_fibre
#print axioms WOWII190.delZ_s4_kge3_cds_Tconn_deep_m5_contra

end WOWII190
