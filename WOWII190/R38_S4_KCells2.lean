import WOWII190.R38_S4_KCells
import WOWII190.R38_S4_FiberDelta

/-!
# `R38_S4_KCells2.lean` — `s = 4` k≥3 CDS engine: `m ≤ 4`/`m = 5` fibre lemmas (R38 batch 9)

Extends `R38_S4_KCells` (L1) with the clean big-fibre domination blocks for the
`s = 4` `δ < 4` window (`11 ≤ n ≤ 16`, non-1-tough `G - z`, `k = |S| ≥ 3`):

1. `delZ_s4_fibers_le4_external` — a fibre of size `≤ 4` has every vertex with `≥ 1`
   neighbour in `S ∪ {z}` (the `e(v) ≥ 5 - m_i ≥ 1` bound), generalising
   `delZ_s4_fibers_le3_e2`.
2. `delZ_s4_kge3_cds_Tconn_fibers_le4_contra` — if all fibres have size `≤ 4`,
   `S ∪ {z}` is connected, and `S.card + 1 ≤ n - 8`, then `D := S ∪ {z}` is a CDS of
   size `≤ n - 8`, contradicting `Ls G < 8`.
3. `delZ_s4_fiber5_deep_universal` — a *deep* vertex of a size-5 fibre (adjacent to no
   vertex of `S ∪ {z}`) is adjacent to **every** other vertex of the fibre (its `deg ≥ 4`
   neighbours are all internal).

These feed the `m ≤ 5` dispatch of the total `delZ_s4_kge3_contra` engine (the `m ≥ 6`
and `S ∪ {z}`-disconnected cells are documented in `_w/out/R38_190/s4/STATUS_S4_KCells.md`).
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every vertex outside `S ∪ {z}` of a fibre of size `≤ 4` has `≥ 1` neighbour in
`S ∪ {z}`. -/
lemma delZ_s4_fibers_le4_external (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hfib_le4 : ∀ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card ≤ 4) :
    ∀ v : V, v ≠ z → v ∉ S → 1 ≤ (G.neighborFinset v ∩ (S ∪ {z})).card := by
  classical
  intro v hvz hvS
  let i : Fin (S.card + 1) := f ⟨v, hvz, hvS⟩
  let F : Finset V := delZ_s4_cutFiber z S f i
  have hvF : v ∈ F := by
    dsimp only [F, i, delZ_s4_cutFiber]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨⟨hvz, hvS⟩, rfl⟩⟩
  have hclosed := delZ_s4_cutFiber_closed G z S f hno i
  have hsub : G.neighborFinset v ⊆ (G.neighborFinset v ∩ (S ∪ {z})) ∪ F.erase v := by
    intro w hw
    have hadj := (G.mem_neighborFinset v w).mp hw
    have hc := hclosed v hvF w hadj
    rcases hc with hwF | hwS | hwz
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hadj.ne.symm, hwF⟩)
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, Finset.mem_union_left _ hwS⟩)
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, Finset.mem_union_right S (by simp [hwz])⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have herase : (F.erase v).card ≤ 3 := by
    rw [Finset.card_erase_of_mem hvF]
    have hF4 : F.card ≤ 4 := hfib_le4 i
    omega
  have hdeg : 4 ≤ (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest v hvz
  omega

/-- **`m ≤ 4`, `S ∪ {z}` connected CDS.**  If all fibres have size `≤ 4`, `S ∪ {z}` is
connected, and `S.card + 1 ≤ n - 8`, then `D := S ∪ {z}` is a CDS of size `≤ n - 8`. -/
theorem delZ_s4_kge3_cds_Tconn_fibers_le4_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hLs : Ls G < 8) (hn11 : 11 ≤ Fintype.card V)
    (S : Finset V) (hzS : z ∉ S) (hS3 : 3 ≤ S.card)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hTc : IsConnectedSet G (S ∪ {z}))
    (hfib_le4 : ∀ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card ≤ 4)
    (hsize : S.card + 1 ≤ Fintype.card V - 8) : False := by
  classical
  let D : Finset V := S ∪ {z}
  have hdisj : Disjoint S ({z} : Finset V) := Finset.disjoint_left.mpr (by
    intro x hx hxz
    exact hzS (Finset.mem_singleton.mp hxz ▸ hx))
  have hDcard : D.card ≤ Fintype.card V - 8 := by
    dsimp only [D]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
    exact hsize
  have hDconn : IsConnectedSet G D := by simpa [D] using hTc
  have hDdom : IsDomSet G D := by
    intro v
    by_cases hvD : v ∈ D
    · exact ⟨v, hvD, Finset.mem_insert_self v (G.neighborFinset v)⟩
    · have hvS : v ∉ S := by
        intro h; exact hvD (by dsimp only [D]; exact Finset.mem_union_left _ h)
      have hvz : v ≠ z := by
        intro h; exact hvD (by dsimp only [D]; exact Finset.mem_union_right S (by simp [h]))
      have h1 := delZ_s4_fibers_le4_external G z hrest S hzS f hno hfib_le4 v hvz hvS
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ (S ∪ {z})).card)
      have huD : u ∈ D := by
        dsimp only [D]
        exact (Finset.mem_inter.mp hu).2
      have huv : G.Adj v u := (G.mem_neighborFinset v u).mp (Finset.mem_inter.mp hu).1
      exact ⟨u, huD, Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr huv)⟩
  exact delZ_s4_cds_contra G hLs hn11 D hDcard hDconn hDdom

/-- A *deep* vertex of a size-5 fibre is adjacent to every other vertex of the fibre. -/
lemma delZ_s4_fiber5_deep_universal (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S)
    (F : Finset V) (hF5 : F.card = 5) (hzF : z ∉ F)
    (hclosed : ∀ v ∈ F, ∀ w, G.Adj v w → w ∈ F ∨ w ∈ S ∨ w = z)
    (v : V) (hv : v ∈ F)
    (hdeep : ∀ u ∈ S, ¬ G.Adj v u) (hdeepz : ¬ G.Adj v z) :
    ∀ w ∈ F, w ≠ v → G.Adj v w := by
  classical
  intro w hw hwv
  have hvz : v ≠ z := fun h => hzF (h ▸ hv)
  have hsub : G.neighborFinset v ⊆ F.erase v := fun x hx => by
    have hadj := (G.mem_neighborFinset v x).mp hx
    have hc := hclosed v hv x hadj
    rcases hc with hxF | hxS | hxz
    · exact Finset.mem_erase.mpr ⟨hadj.ne.symm, hxF⟩
    · exact False.elim (hdeep x hxS hadj)
    · exact False.elim (hdeepz (hxz ▸ hadj))
  have heq : G.neighborFinset v = F.erase v := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_erase_of_mem hv]
    have hdeg : 4 ≤ (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest v hvz
    rw [hF5]; omega
  exact (G.mem_neighborFinset v w).mp (heq.symm ▸ (Finset.mem_erase.mpr ⟨hwv, hw⟩))

#print axioms WOWII190.delZ_s4_kge3_cds_Tconn_fibers_le4_contra
#print axioms WOWII190.delZ_s4_fiber5_deep_universal

end WOWII190
