import WOWII190.R38_S4_KCells
import WOWII190.R38_S4_KCells2
import WOWII190.R38_S4_EraseTwo

/-!
# `R38_S4_KCells_dispatch.lean` — total `k ≥ 3` engine (skeleton, R38 batch 9)

`delZ_s4_kge3_contra` is the **`hEge3` socket** for `R38_S4_Assembly`.  It dispatches the
`k = |S| ≥ 3` non-1-tough `G - z` cells of the `s = 4` window (`11 ≤ n ≤ 16`) as follows
(`T := S ∪ {z}`, fibres `F_i = delZ_s4_cutFiber z S f i`):

* `T` connected + all fibres `≤ 2` → `delZ_s4_kge3_smallfibers_erase2_contra`
  (closes the `budget < k` cells `k = 4, n = 11` and `k = 5, n = 12`);
* `T` connected + all fibres `≤ 3` → `delZ_s4_kge3_cds_e2_contra` (L1);
* `T` connected + all fibres `≤ 4` + `S.card + 1 ≤ n - 8` →
  `delZ_s4_kge3_cds_Tconn_fibers_le4_contra`;
* **remaining `T`-connected big-fibre cells** (some fibre `≥ 4` not covered above,
  i.e. `(4,1,1,1)` at `k = 3, n = 11`, and every `m = 5` / `m ≥ 6` cell) → socket `hBigTc`;
* **`T` disconnected** (all `k`) → socket `hTdisc` (L2).

The two sockets are explicit hypotheses so the skeleton compiles green now; closing them
(m = 5 / m ≥ 6 `conn_dom_deg3` and L2) makes `delZ_s4_kge3_contra` unconditional.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Total `k ≥ 3` engine** for the `s = 4` window, with two still-open sockets:
`hBigTc` (big-fibre `T`-connected cells) and `hTdisc` (L2, `T` disconnected). -/
theorem delZ_s4_kge3_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 16)
    (hLs : Ls G < 8)
    (S : Finset V) (hzS : z ∉ S) (hS3 : 3 ≤ S.card)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hBigTc : ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      (∃ i : Fin (S.card + 1), 4 ≤ (delZ_s4_cutFiber z S f i).card) →
      IsConnectedSet G (S ∪ {z}) → IsTraceable G)
    (hTdisc : ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → IsTraceable G) :
    IsTraceable G := by
  classical
  let fib : Fin (S.card + 1) → Finset V := delZ_s4_cutFiber z S f
  have hsum : ∑ i : Fin (S.card + 1), (fib i).card = Fintype.card V - 1 - S.card :=
    delZ_s4_cutFiber_sum_card z S f hzS
  have hfib_ge1 : ∀ i : Fin (S.card + 1), 1 ≤ (fib i).card := fun i =>
    Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
  have hn_lb : 2 * S.card + 2 ≤ Fintype.card V := by
    have hle1 : S.card + 1 ≤ ∑ i : Fin (S.card + 1), (fib i).card := by
      calc S.card + 1 = (Finset.univ : Finset (Fin (S.card + 1))).card := by simp
        _ = ∑ i : Fin (S.card + 1), (1 : ℕ) := by simp
        _ ≤ ∑ i : Fin (S.card + 1), (fib i).card := Finset.sum_le_sum fun i _ => hfib_ge1 i
    rw [hsum] at hle1
    omega
  by_cases hTc : IsConnectedSet G (S ∪ {z})
  · by_cases hle2 : ∀ i : Fin (S.card + 1), (fib i).card ≤ 2
    · have hbudget2 : S.card ≤ Fintype.card V - 7 := by omega
      exact (delZ_s4_kge3_smallfibers_erase2_contra G z hrest hLs hn1 S hzS hS3 f hf hno
        hle2 hTc hbudget2).elim
    · by_cases hle3 : ∀ i : Fin (S.card + 1), (fib i).card ≤ 3
      · have he2 := delZ_s4_fibers_le3_e2 G z hrest S hzS f hno hle3
        have hsome3 : ∃ i : Fin (S.card + 1), 3 ≤ (fib i).card := by
          by_contra hc; push_neg at hc
          exact hle2 (fun i => by have := hc i; omega)
        have hbudget3 : S.card ≤ Fintype.card V - 8 := by
          obtain ⟨i0, hi0⟩ := hsome3
          have hsplit : ∑ i : Fin (S.card + 1), (fib i).card =
              (fib i0).card + ∑ i ∈ Finset.univ.erase i0, (fib i).card :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
          have hrest_sum : S.card ≤ ∑ i ∈ Finset.univ.erase i0, (fib i).card := by
            calc S.card = (Finset.univ.erase i0 : Finset (Fin (S.card + 1))).card := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
                  omega
              _ = ∑ i ∈ Finset.univ.erase i0, (1 : ℕ) := by simp
              _ ≤ ∑ i ∈ Finset.univ.erase i0, (fib i).card :=
                  Finset.sum_le_sum fun i _ => hfib_ge1 i
          have hsum_lb : S.card + 3 ≤ ∑ i : Fin (S.card + 1), (fib i).card := by
            rw [hsplit]
            omega
          have hn_lb' : 2 * S.card + 4 ≤ Fintype.card V := by
            rw [hsum] at hsum_lb
            omega
          have hSle7 : S.card ≤ 7 := by omega
          interval_cases S.card <;> omega
        exact (delZ_s4_kge3_cds_e2_contra G z hLs hn1 S hzS hS3 he2 hTc hbudget3).elim
      · have hsome4 : ∃ i : Fin (S.card + 1), 4 ≤ (fib i).card := by
          by_contra hc; push_neg at hc
          exact hle3 (fun i => by have := hc i; omega)
        by_cases hle4 : ∀ i : Fin (S.card + 1), (fib i).card ≤ 4
        · by_cases hb4 : S.card + 1 ≤ Fintype.card V - 8
          · exact (delZ_s4_kge3_cds_Tconn_fibers_le4_contra G z hrest hLs hn1 S hzS hS3 f hno
              hTc hle4 hb4).elim
          · exact hBigTc S hzS hS3 f hf hno hsome4 hTc
        · exact hBigTc S hzS hS3 f hf hno hsome4 hTc
  · exact hTdisc S hzS hS3 f hf hno hTc

#print axioms WOWII190.delZ_s4_kge3_contra

end WOWII190
