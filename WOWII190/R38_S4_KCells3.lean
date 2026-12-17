import WOWII190.R38_S4_KCells2
import WOWII190.R38_S4_KCells2_ext

/-!
# `R38_S4_KCells3.lean` — `s = 4`, `k ≥ 3`: eliminating the no-deep-vertex big-fibre cells

Continues `R38_S4_KCells2_ext.lean`.

* `delZ_s4_cds_Tconn_Tdom_contra` — if `T := S ∪ {z}` is connected, `S.card + 1 ≤ n - 8`, and
  every vertex outside `T` has a neighbour in `T`, then `T` itself is a connected dominating
  set of size `S.card + 1 ≤ n - 8`, contradicting `Ls G < 8`.
* `delZ_s4_kge3_Tconn_big_of_big5deep` — further reduction of the `hBigTc` socket: it now
  suffices to close "`T` connected, some fibre has size `≥ 5`, **and** some vertex has no
  neighbour in `T`" (a *deep* vertex).  Indeed, a fibre of size `≥ 5` forces
  `S.card + 1 ≤ n - 8` (since `Σ |F_i| ≥ 5 + S.card`), so either `T` already dominates all
  of `V \ T` (`delZ_s4_cds_Tconn_Tdom_contra`) or a deep vertex exists.

0 sorry, no custom axioms, no `native_decide`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `T = S ∪ {z}` is connected, is within budget (`S.card + 1 ≤ n - 8`), and dominates
every vertex outside `T`, then `T` is a connected dominating set: contradiction. -/
theorem delZ_s4_cds_Tconn_Tdom_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hLs : Ls G < 8) (hn1 : 11 ≤ Fintype.card V)
    (S : Finset V) (hzS : z ∉ S)
    (hTc : IsConnectedSet G (S ∪ {z}))
    (hTdom : ∀ v : V, v ∉ S ∪ {z} → ∃ t ∈ S ∪ {z}, G.Adj t v)
    (hbudget : S.card + 1 ≤ Fintype.card V - 8) : False := by
  classical
  have hcard : (S ∪ {z} : Finset V).card ≤ Fintype.card V - 8 := by
    have hdisj : Disjoint S ({z} : Finset V) :=
      Finset.disjoint_left.mpr (fun x hx hxz => hzS (Finset.mem_singleton.mp hxz ▸ hx))
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
    exact hbudget
  have hdom : IsDomSet G (S ∪ {z}) := by
    intro v
    by_cases hv : v ∈ S ∪ {z}
    · exact ⟨v, hv, Finset.mem_insert_self v (G.neighborFinset v)⟩
    · obtain ⟨t, htT, hadj⟩ := hTdom v hv
      exact ⟨t, htT, Finset.mem_insert_of_mem ((G.mem_neighborFinset v t).mpr hadj.symm)⟩
  exact delZ_s4_cds_contra G hLs hn1 (S ∪ {z}) hcard hTc hdom

/-- **Reduction of `hBigTc` to "fibre `≥ 5` + deep vertex".** -/
theorem delZ_s4_kge3_Tconn_big_of_big5deep (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 16)
    (hLs : Ls G < 8)
    (hBig5deep : ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      (∃ i : Fin (S.card + 1), 5 ≤ (delZ_s4_cutFiber z S f i).card) →
      (∃ v : V, v ∉ S ∪ {z} ∧ ∀ t ∈ S ∪ {z}, ¬ G.Adj v t) →
      IsConnectedSet G (S ∪ {z}) → IsTraceable G) :
    ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      (∃ i : Fin (S.card + 1), 4 ≤ (delZ_s4_cutFiber z S f i).card) →
      IsConnectedSet G (S ∪ {z}) → IsTraceable G := by
  classical
  intro S hzS hS3 f hf hno hsome4 hTc
  by_cases h5 : ∃ i : Fin (S.card + 1), 5 ≤ (delZ_s4_cutFiber z S f i).card
  · -- some fibre has size `≥ 5`: first show `S.card + 1 ≤ n - 8`
    obtain ⟨i0, hi0⟩ := h5
    have hfib_ge1 : ∀ i : Fin (S.card + 1), 1 ≤ (delZ_s4_cutFiber z S f i).card := fun i =>
      Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
    have hsum := delZ_s4_cutFiber_sum_card z S f hzS
    have hsum_ge : 5 + S.card ≤ ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card := by
      have hsplit : ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card =
          (delZ_s4_cutFiber z S f i0).card +
            ∑ i ∈ Finset.univ.erase i0, (delZ_s4_cutFiber z S f i).card :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
      have hrest' : S.card ≤ ∑ i ∈ Finset.univ.erase i0,
          (delZ_s4_cutFiber z S f i).card := by
        calc S.card = (Finset.univ.erase i0 : Finset (Fin (S.card + 1))).card := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ,
                Fintype.card_fin]
              omega
          _ = ∑ i ∈ Finset.univ.erase i0, (1 : ℕ) := by simp
          _ ≤ ∑ i ∈ Finset.univ.erase i0, (delZ_s4_cutFiber z S f i).card :=
              Finset.sum_le_sum fun i _ => hfib_ge1 i
      rw [hsplit]
      omega
    have hn_ge : 2 * S.card + 6 ≤ Fintype.card V := by
      rw [hsum] at hsum_ge
      omega
    have hb : S.card + 1 ≤ Fintype.card V - 8 := by omega
    by_cases hdeep : ∃ v : V, v ∉ S ∪ {z} ∧ ∀ t ∈ S ∪ {z}, ¬ G.Adj v t
    · exact hBig5deep S hzS hS3 f hf hno ⟨i0, hi0⟩ hdeep hTc
    · -- `T` dominates everything outside it
      have hTdom : ∀ v : V, v ∉ S ∪ {z} → ∃ t ∈ S ∪ {z}, G.Adj t v := by
        intro v hv
        by_contra hcon
        push_neg at hcon
        exact hdeep ⟨v, hv, fun t ht hadj => hcon t ht hadj.symm⟩
      exact (delZ_s4_cds_Tconn_Tdom_contra G z hLs hn1 S hzS hTc hTdom hb).elim
  · -- all fibres have size `≤ 4`: KCells2 or the `(4,1,1,1)` cell
    push_neg at h5
    have hle4 : ∀ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card ≤ 4 :=
      fun i => by have := h5 i; omega
    by_cases hb : S.card + 1 ≤ Fintype.card V - 8
    · exact (delZ_s4_kge3_cds_Tconn_fibers_le4_contra G z hrest hLs hn1 S hzS hS3 f hno
        hTc hle4 hb).elim
    · exact (delZ_s4_kge3_cds_Tconn_4111_contra G z hrest hLs hn1 hn2 S hzS hS3 f hf hno
        hTc hsome4 hle4 hb).elim

#print axioms WOWII190.delZ_s4_cds_Tconn_Tdom_contra
#print axioms WOWII190.delZ_s4_kge3_Tconn_big_of_big5deep

end WOWII190
