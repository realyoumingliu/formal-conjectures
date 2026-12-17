import WOWII190.R38_S4_KCells21

/-!
# `R38_S4_KCells22.lean` — `s = 4`, `k >= 3`, `hTdisc`: `n = 12` cell lemmas (session 6)

This file collects **reusable `n = 12` cell (fibre-partition) lemmas** and the
**bridge-set CDS reduction** for the remaining `hstar3` block of
`s4w18_socket_of_hstar3`.

## Context / outcome of the session

* The `TARGET-BRIDGE-SURPLUS` probe (`s4/_h22_bridge_probe.py`) is **dead**: across all
  bridging fibres of the 4 known no-`star3`-witness instances `(14,3),(14,4),(15,3),(14,3)'`
  the bridge-set surplus `|N[D]| - |D|` is always `<= 7` (never `>= 8`), so
  `s4w21_hstar3_of_bridge_surplus` cannot be fed.
* `hstar3` on `12 <= n <= 16` is **still open**.  Fresh CP-SAT evidence (documented in
  `STATUS_S4_KCells.md` Milestone 21) sharpens the `n = 12` target:
  every socket instance on `n = 12` with the `hLs`-derived bounds `Delta <= 7`,
  `|N[u] u N[v]| <= 9` already admits a **CDS of size `<= 4 = n - 8`** (no `noStar3`
  needed); and the `|S| = 4` cell is contradictory *locally* (no connectivity, no edge
  bound, no `Delta <= 7`: only `noStar3` at the four `s in S` centres with `W`-leaves).
* This file formalizes the arithmetic part of the `n = 12` cell split and the CDS
  reduction; it does **not** close `hstar3`.

## Exported API (namespace `WOWII190`)

1. `s4w22_fiber_card_upper` — general fibre size bound
   `|F_i| <= n - 1 - 2 * |S|`.
2. `s4w22_n12_k5_all_singleton` — at `n = 12`, `|S| = 5`: **every** fibre is a singleton.
3. `s4w22_n12_k4_fiber_le3` — at `n = 12`, `|S| = 4`: every fibre has size `<= 3`.
4. `s4w22_n12_k4_singletons_ge3` — at `n = 12`, `|S| = 4`: **at least 3** fibres are
   singletons.
5. `s4w22_n12_k3_fiber_le5` — at `n = 12`, `|S| = 3`: every fibre has size `<= 5`.
6. `s4w22_singleton_T_ge4` — a vertex of a **singleton** fibre has `>= 4` `T`-neighbours.
7. `s4w22_bridge_cds_contra` — a bridging fibre whose bridge set `D`
   (`s4w21_bridge_set_*`) has `|D| <= n - 8` and **dominates** contradicts `Ls G < 8`.

No `sorry`, no `native_decide`, no new axioms.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 1. General fibre size upper bound -/

/-- **Fibre size upper bound**: for any surjective fibre map `f : W -> Fin (|S| + 1)` the
fibre `F_i = delZ_s4_cutFiber z S f i` has at most `n - 1 - 2*|S|` vertices.
(From `sum_i |F_i| = n - 1 - |S|` and `|F_j| >= 1` for all `|S|` other fibres.) -/
theorem s4w22_fiber_card_upper (z : V) (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f) (i : Fin (S.card + 1)) :
    (delZ_s4_cutFiber z S f i).card ≤ Fintype.card V - 1 - 2 * S.card := by
  classical
  have hsum := delZ_s4_cutFiber_sum_card (z := z) (S := S) (f := f) hzS
  have hne : ∀ j : Fin (S.card + 1), 1 ≤ (delZ_s4_cutFiber z S f j).card :=
    fun j => Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf j)
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (S.card + 1)))
    (fun j => (delZ_s4_cutFiber z S f j).card) (Finset.mem_univ i)
  have hge : S.card ≤ ∑ j ∈ (Finset.univ : Finset (Fin (S.card + 1))).erase i,
      (delZ_s4_cutFiber z S f j).card := by
    calc S.card = ((Finset.univ : Finset (Fin (S.card + 1))).erase i).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega
      _ = ∑ _j ∈ (Finset.univ : Finset (Fin (S.card + 1))).erase i, (1 : ℕ) := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin (S.card + 1))).erase i,
            (delZ_s4_cutFiber z S f j).card :=
          Finset.sum_le_sum (fun j _ => hne j)
  omega

/-! ### 2. `n = 12` fibre-partition cells -/

/-- **`n = 12`, `|S| = 5`**: all `6` fibres are singletons. -/
theorem s4w22_n12_k5_all_singleton (z : V) (S : Finset V) (hzS : z ∉ S)
    (hS5 : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f) (hr : Fintype.card V = 12) :
    ∀ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card = 1 := by
  intro i
  have hup := s4w22_fiber_card_upper z S hzS f hf i
  have hlow : 1 ≤ (delZ_s4_cutFiber z S f i).card :=
    Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
  omega

/-- **`n = 12`, `|S| = 4`**: every fibre has size at most `3`. -/
theorem s4w22_n12_k4_fiber_le3 (z : V) (S : Finset V) (hzS : z ∉ S)
    (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f) (hr : Fintype.card V = 12) :
    ∀ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card ≤ 3 := by
  intro i
  have hup := s4w22_fiber_card_upper z S hzS f hf i
  omega

/-- **`n = 12`, `|S| = 3`**: every fibre has size at most `5`. -/
theorem s4w22_n12_k3_fiber_le5 (z : V) (S : Finset V) (hzS : z ∉ S)
    (hS3 : S.card = 3)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f) (hr : Fintype.card V = 12) :
    ∀ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card ≤ 5 := by
  intro i
  have hup := s4w22_fiber_card_upper z S hzS f hf i
  omega

/-- Pure counting lemma: if `g : Fin m -> N` is `>= 1` everywhere and `sum g = m + 2`,
then at least `m - 2` values equal `1`. -/
private lemma s4w22_count_singletons {m : ℕ} (g : Fin m → ℕ)
    (h1 : ∀ i, 1 ≤ g i) (hsum : ∑ i, g i = m + 2) :
    m - 2 ≤ (Finset.univ.filter (fun i : Fin m => g i = 1)).card := by
  classical
  set B : Finset (Fin m) := Finset.univ.filter (fun i => g i ≠ 1) with hB
  have hAB : (Finset.univ.filter (fun i : Fin m => g i = 1)).card + B.card = m := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m))) (p := fun i : Fin m => g i = 1)
    have hB' : B = Finset.univ.filter (fun i : Fin m => ¬ (g i = 1)) := by
      ext i; simp [hB]
    rw [hB']
    rw [h, Finset.card_univ, Fintype.card_fin]
  have hpoint : ∀ i : Fin m, 1 + (if i ∈ B then 1 else 0) ≤ g i := by
    intro i
    by_cases hi : i ∈ B
    · rw [if_pos hi]
      have hne : g i ≠ 1 := by
        rw [hB] at hi; simpa using (Finset.mem_filter.mp hi).2
      have := h1 i
      omega
    · rw [if_neg hi]
      have := h1 i
      omega
  have hle : ∑ i : Fin m, (1 + (if i ∈ B then 1 else 0)) ≤ ∑ i : Fin m, g i :=
    Finset.sum_le_sum (fun i _ => hpoint i)
  rw [hsum] at hle
  have hBc : ∑ i : Fin m, (if i ∈ B then (1 : ℕ) else 0) = B.card := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
  have hLHS : ∑ i : Fin m, (1 + (if i ∈ B then 1 else 0)) = m + B.card := by
    rw [Finset.sum_add_distrib]
    have hone : ∑ i : Fin m, (1 : ℕ) = m := by simp
    rw [hone, hBc]
  have hBle : B.card ≤ 2 := by omega
  omega

/-- **`n = 12`, `|S| = 4`**: at least `3` of the `5` fibres are singletons. -/
theorem s4w22_n12_k4_singletons_ge3 (z : V) (S : Finset V) (hzS : z ∉ S)
    (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f) (hr : Fintype.card V = 12) :
    3 ≤ (Finset.univ.filter (fun i : Fin (S.card + 1) =>
        (delZ_s4_cutFiber z S f i).card = 1)).card := by
  classical
  have h1 : ∀ i : Fin (S.card + 1), 1 ≤ (delZ_s4_cutFiber z S f i).card :=
    fun i => Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
  have hsum : ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card
      = (S.card + 1) + 2 := by
    rw [delZ_s4_cutFiber_sum_card (z := z) (S := S) (f := f) hzS, hr]
    omega
  have hcount := s4w22_count_singletons
    (fun i : Fin (S.card + 1) => (delZ_s4_cutFiber z S f i).card) h1 hsum
  omega

/-! ### 3. Singleton fibres: `T`-neighbour lower bound -/

/-- **Singleton-fibre `T`-degree**: a vertex `v` of a singleton fibre has all its
neighbours inside `T = S u {z}`, hence `|N(v) ∩ T| = deg v >= 4`. -/
theorem s4w22_singleton_T_ge4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (i : Fin (S.card + 1)) (hi : (delZ_s4_cutFiber z S f i).card = 1)
    (v : V) (hv : v ∈ delZ_s4_cutFiber z S f i) :
    4 ≤ (G.neighborFinset v ∩ (S ∪ {z})).card := by
  have hdeg := s4w16_singleton_deg_eq G z S hzS f hno i hi v hv
  have hvz : v ≠ z := by
    simp only [delZ_s4_cutFiber, Finset.mem_filter] at hv
    exact hv.2.choose.1
  have := hrest v hvz
  omega

/-! ### 4. Bridge-set CDS reduction -/

/-- **Bridge-set CDS contradiction**: if a bridging fibre yields the bridge data
`a, b, x, y, q` (`s4w21_bridging_fibre_of_not_reach`) and the bridge set
`D = insert a (insert b q.support.toFinset)` has size `<= n - 8` and is dominating, then
`Ls G < 8` is contradicted (`delZ_s4_cds_contra`), because `D` is automatically connected
(`s4w21_bridge_set_connected`). -/
theorem s4w22_bridge_cds_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hLs : Ls G < 8) (hn1 : 11 ≤ Fintype.card V)
    (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (i : Fin k)
    {a b x y : V} (q : G.Walk x y)
    (ha : a ∈ S ∪ {z}) (hb : b ∈ S ∪ {z})
    (hax : G.Adj a x) (hby : G.Adj b y)
    (hq : ∀ w ∈ q.support, w ∈ delZ_s4_cutFiber z S f i)
    (hcard : (insert a (insert b q.support.toFinset)).card ≤ Fintype.card V - 8)
    (hdom : IsDomSet G (insert a (insert b q.support.toFinset))) : False := by
  have hconn : IsConnectedSet G (insert a (insert b q.support.toFinset)) :=
    s4w21_bridge_set_connected G q hax hby
  exact delZ_s4_cds_contra G hLs hn1 _ hcard hconn hdom

#check @WOWII190.s4w22_fiber_card_upper
#check @WOWII190.s4w22_n12_k5_all_singleton
#check @WOWII190.s4w22_n12_k4_fiber_le3
#check @WOWII190.s4w22_n12_k3_fiber_le5
#check @WOWII190.s4w22_n12_k4_singletons_ge3
#check @WOWII190.s4w22_singleton_T_ge4
#check @WOWII190.s4w22_bridge_cds_contra

#print axioms WOWII190.s4w22_fiber_card_upper
#print axioms WOWII190.s4w22_n12_k5_all_singleton
#print axioms WOWII190.s4w22_n12_k4_fiber_le3
#print axioms WOWII190.s4w22_n12_k3_fiber_le5
#print axioms WOWII190.s4w22_n12_k4_singletons_ge3
#print axioms WOWII190.s4w22_singleton_T_ge4
#print axioms WOWII190.s4w22_bridge_cds_contra

end WOWII190
