import WOWII190.DelZ_S4_11to16_NonTough
import WOWII190.R38_S4_K2_11to15
import WOWII190.R38_S4_K2n16
import WOWII190.R38_S4_KCells_dispatch
import WOWII190.R38_S4_KCells3
import WOWII190.R38_S4_KCells5
import WOWII190.R38_S4_KCells7
import WOWII190.R38_S4_KCells9
import WOWII190.R38_S4_K2n16_dispatch
import WOWII190.R38_S4_K1
import WOWII190.R38_S4_K1_NotUZ
import WOWII190.R38_S4_K1_NotUZ4
import WOWII190.R38_S4_K1_NotUZ6
import WOWII190.R38_S4_K1_NotUZ12
import WOWII190.R38_S4_K1_NotUZ7
import WOWII190.R38_S4_K1_NotUZ5
import WOWII190.R38_S4_K1_NotUZ3
import WOWII190.R38_S4_K1_NotUZ2

/-!
# `R38_S4_Assembly.lean` — assembly of the `s = 4` window (`11 ≤ n ≤ 16`)

`delZ_nonOneTough_s4_11to16_of_sockets`: for a connected graph `G` on `11 ≤ |V| ≤ 16`
vertices, with `z` of degree `< 4`, all other vertices of degree `≥ 4`, `G - z` non-1-tough
and `Ls G < 8`, `G` is traceable — *given* the three still-open engines as hypotheses:

* `hE1`    : `k = 1` engine (`S.card = 1`, `f : ... → Fin 2`, returns `IsTraceable G`);
* `hE2_16` : `k = 2`, `n = 16` engine (`S.card = 2`, `f : ... → Fin 3`, returns `IsTraceable G`;
  supplied by `delZ_s4_k2_n16_dispatch_of_high` once the multisets `(4,4,5)`, `(3,4,6)`,
  `(3,3,7)` are closed);
* `hEge3`  : `k ≥ 3` engine (`3 ≤ S.card`, `f : ... → Fin (S.card + 1)`, returns `IsTraceable G`).

The `k = 2`, `11 ≤ n ≤ 15` branch is already unconditional here
(`delZ_s4_k2_11to15_contra`).

Casts `delZ_s4_recastF*` re-index the fibre map `f : {w // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)`
to `Fin 2` / `Fin 3` on the `S.card = 1` / `S.card = 2` branches.

0 sorry, no custom axioms, no `native_decide`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Re-indexing the fibre map -/

/-- Recast the fibre map to `Fin k` when `S.card + 1 = k`. -/
def delZ_s4_recastF {k : ℕ} (z : V) (S : Finset V) (h : S.card + 1 = k)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)) :
    {w : V // w ≠ z ∧ w ∉ S} → Fin k :=
  fun w => Fin.cast h (f w)

/-- Surjectivity is preserved by re-indexing. -/
lemma delZ_s4_recastF_surj {k : ℕ} (z : V) (S : Finset V) (h : S.card + 1 = k)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f) :
    Function.Surjective (delZ_s4_recastF z S h f) := by
  intro i
  obtain ⟨w, hw⟩ := hf (Fin.cast h.symm i)
  refine ⟨w, ?_⟩
  apply Fin.ext
  simp only [delZ_s4_recastF, Fin.val_cast]
  rw [hw]
  simp

/-- Constancy on `G`-adjacent vertices is preserved by re-indexing. -/
lemma delZ_s4_recastF_const {k : ℕ} (G : SimpleGraph V) (z : V) (S : Finset V)
    (h : S.card + 1 = k)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 →
      delZ_s4_recastF z S h f u = delZ_s4_recastF z S h f v := by
  intro u v huv
  simp only [delZ_s4_recastF]
  rw [hno u v huv]

/-! ### Assembly with sockets -/

/-- **`s = 4` window assembly (`11 ≤ n ≤ 16`) with three sockets.**

The extraction `delZ_nonOneTough_s4_11to16_extract` splits on `k = |S| ∈ {1, …, 7}`:

* `k = 1` → `hE1`;
* `k = 2` → `n ≤ 15` is unconditional (`delZ_s4_k2_11to15_contra`, contradiction),
  `n = 16` → `hE2_16`;
* `k ≥ 3` → `hEge3`. -/
theorem delZ_nonOneTough_s4_11to16_of_sockets [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 16)
    (hnotTough : ¬ IsOneTough (G.induce {v : V | v ≠ z})) (hLs : Ls G < 8)
    (hE1 : ∀ (S : Finset V), z ∉ S → S.card = 1 →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) → IsTraceable G)
    (hE2_16 : ∀ (S : Finset V), z ∉ S → S.card = 2 →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) → IsTraceable G)
    (hEge3 : ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) → IsTraceable G) :
    IsTraceable G := by
  classical
  obtain ⟨S, f, hzS, hSne, hf, hno, _hsurj, _hS7⟩ :=
    delZ_nonOneTough_s4_11to16_extract G z hn1 hn2 hnotTough
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
  by_cases hS1 : S.card = 1
  · have hc : S.card + 1 = 2 := by omega
    exact hE1 S hzS hS1 (delZ_s4_recastF z S hc f)
      (delZ_s4_recastF_surj z S hc f hf) (delZ_s4_recastF_const G z S hc f hno)
  · by_cases hS2 : S.card = 2
    · have hc : S.card + 1 = 3 := by omega
      have hf3 := delZ_s4_recastF_surj z S hc f hf
      have hno3 := delZ_s4_recastF_const G z S hc f hno
      by_cases h16 : Fintype.card V = 16
      · exact hE2_16 S hzS hS2 (delZ_s4_recastF z S hc f) hf3 hno3
      · exact (delZ_s4_k2_11to15_contra G hConn z hrest hdz hLs ⟨hn1, by omega⟩ S hzS hS2
          (delZ_s4_recastF z S hc f) hf3 hno3).elim
    · have hS3 : 3 ≤ S.card := by omega
      exact hEge3 S hzS hS3 f hf hno

/-! ### Wiring the `k ≥ 3` engine (`R38_S4_KCells_dispatch`) into the assembly -/

/-- **`s = 4` window assembly with two sockets only** (`k = 1` and `k = 2, n = 16`):
the `k ≥ 3` branch is discharged by `delZ_s4_kge3_contra`, whose own two sockets
(`hBigTc` big-fibre `T`-connected cells, `hTdisc` = L2) are passed through. -/
theorem delZ_nonOneTough_s4_11to16_of_sockets2 [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 16)
    (hnotTough : ¬ IsOneTough (G.induce {v : V | v ≠ z})) (hLs : Ls G < 8)
    (hE1 : ∀ (S : Finset V), z ∉ S → S.card = 1 →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) → IsTraceable G)
    (hE2_16 : ∀ (S : Finset V), z ∉ S → S.card = 2 →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) → IsTraceable G)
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
  exact delZ_nonOneTough_s4_11to16_of_sockets G hConn z hrest hdz hn1 hn2 hnotTough hLs
    hE1 hE2_16
    (fun S hzS hS3 f hf hno =>
      delZ_s4_kge3_contra G hConn z hrest hdz hn1 hn2 hLs S hzS hS3 f hf hno hBigTc hTdisc)

/-! ### `n = 16` `(3,4,6)` cell wired (`R38_S4_K2n16_dispatch`): sockets `h445`, `h337` -/

/-- **`s = 4` window assembly with five sockets**: `hE1` (`k = 1`), `h445`/`h337`
(the two remaining `n = 16, k = 2` cells; `(3,4,6)` is discharged by
`delZ_s4_k2_n16_346_contra`), `hBigTc`, `hTdisc` (`k ≥ 3`). -/
theorem delZ_nonOneTough_s4_11to16_of_sockets3 [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 16)
    (hnotTough : ¬ IsOneTough (G.induce {v : V | v ≠ z})) (hLs : Ls G < 8)
    (hE1 : ∀ (S : Finset V), z ∉ S → S.card = 1 →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) → IsTraceable G)
    (h445 : ∀ (S : Finset V), z ∉ S → S.card = 2 →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ∀ (ia ib ic : Fin 3), ia ≠ ib → ia ≠ ic → ib ≠ ic →
      (delZ_s4_cutFiber z S f ia).card = 4 → (delZ_s4_cutFiber z S f ib).card = 4 →
      (delZ_s4_cutFiber z S f ic).card = 5 → False)
    (h337 : ∀ (S : Finset V), z ∉ S → S.card = 2 →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ∀ (ia ib ic : Fin 3), ia ≠ ib → ia ≠ ic → ib ≠ ic →
      (delZ_s4_cutFiber z S f ia).card = 3 → (delZ_s4_cutFiber z S f ib).card = 3 →
      (delZ_s4_cutFiber z S f ic).card = 7 → False)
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
  obtain ⟨S, f, hzS, hSne, hf, hno, _hsurj, _hS7⟩ :=
    delZ_nonOneTough_s4_11to16_extract G z hn1 hn2 hnotTough
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
  by_cases hS1 : S.card = 1
  · have hc : S.card + 1 = 2 := by omega
    exact hE1 S hzS hS1 (delZ_s4_recastF z S hc f) (delZ_s4_recastF_surj z S hc f hf)
      (delZ_s4_recastF_const G z S hc f hno)
  · by_cases hS2 : S.card = 2
    · have hc : S.card + 1 = 3 := by omega
      have hf3 := delZ_s4_recastF_surj z S hc f hf
      have hno3 := delZ_s4_recastF_const G z S hc f hno
      by_cases h16 : Fintype.card V = 16
      · exact (delZ_s4_k2_n16_contra G hConn z hrest hdz hLs h16 S hzS hS2
          (delZ_s4_recastF z S hc f) hf3 hno3
          (h445 S hzS hS2 (delZ_s4_recastF z S hc f) hf3 hno3)
          (h337 S hzS hS2 (delZ_s4_recastF z S hc f) hf3 hno3)).elim
      · exact (delZ_s4_k2_11to15_contra G hConn z hrest hdz hLs ⟨hn1, by omega⟩ S hzS hS2
          (delZ_s4_recastF z S hc f) hf3 hno3).elim
    · have hS3 : 3 ≤ S.card := by omega
      exact delZ_s4_kge3_contra G hConn z hrest hdz hn1 hn2 hLs S hzS hS3 f hf hno hBigTc hTdisc

/-! ### `k = 1`, `u ≁ z` with a common neighbour (`R38_S4_K1_NotUZ`): socket `hE1_notuz_rest` -/

/-- **`s = 4` window assembly with `(3,9)` cells wired** (`R38_S4_K1_NotUZ7/12`, `K9Kernel_proved`): sockets `hE1_notuz_rest` (m≥10 `(3,m)` and no-common-neighbour; carries `hLs`), `hTdisc`. -/
theorem delZ_nonOneTough_s4_11to16_of_sockets14 [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 16)
    (hnotTough : ¬ IsOneTough (G.induce {v : V | v ≠ z})) (hLs : Ls G < 8)
    (hE1_notuz_rest : ∀ (S : Finset V), z ∉ S → S.card = 1 →
      (∀ u : V, S = {u} → ¬ G.Adj u z) →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ (∀ u : V, S = {u} → ∃ (a : V) (ha : a ≠ z ∧ a ∉ S), G.Adj a u ∧ G.Adj a z ∧
        5 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = f ⟨a, ha⟩)).card ∧
        4 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ ≠ f ⟨a, ha⟩)).card) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 6) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 6 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 4 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 5) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 5 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 4) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 4 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 6) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 6 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 4) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 7) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 7 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 8) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 8 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 9) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 9 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3) →
      (hLs : Ls G < 8) →
      IsTraceable G)
    (hTdisc : ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → IsTraceable G) :
    IsTraceable G := by
  classical
  obtain ⟨S, f, hzS, hSne, hf, hno, _hsurj, _hS7⟩ :=
    delZ_nonOneTough_s4_11to16_extract G z hn1 hn2 hnotTough
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
  by_cases hS1 : S.card = 1
  · have hc : S.card + 1 = 2 := by omega
    let f2 := delZ_s4_recastF z S hc f
    have hf2 : Function.Surjective f2 := delZ_s4_recastF_surj z S hc f hf
    have hno2 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f2 u = f2 v :=
      delZ_s4_recastF_const G z S hc f hno
    by_cases huz : ∀ u : V, S = {u} → G.Adj u z
    · exact delZ_s4_k1_contra_of_uz_socket G hConn z hrest hdz hLs ⟨hn1, hn2⟩ S hzS hS1 huz
        f2 hf2 hno2
    · have hnotuz' : ∀ u : V, S = {u} → ¬ G.Adj u z := by
        intro u hu huA
        apply huz
        intro u' hu'
        have hu'S : u' ∈ S := hu' ▸ Finset.mem_singleton_self u'
        have hu'u : u' ∈ ({u} : Finset V) := hu ▸ hu'S
        have huv : u' = u := Finset.mem_singleton.mp hu'u
        rw [huv]; exact huA
      by_cases hcn : ∀ u : V, S = {u} → ∃ (a : V) (ha : a ≠ z ∧ a ∉ S),
          G.Adj a u ∧ G.Adj a z ∧
          5 ≤ (Finset.univ.filter (fun w : V =>
            ∃ h : w ≠ z ∧ w ∉ S, f2 ⟨w, h⟩ = f2 ⟨a, ha⟩)).card ∧
          4 ≤ (Finset.univ.filter (fun w : V =>
            ∃ h : w ≠ z ∧ w ∉ S, f2 ⟨w, h⟩ ≠ f2 ⟨a, ha⟩)).card
      · exact delZ_s4_k1_contra_of_notuz_cnbr G hConn z hrest hdz hLs ⟨hn1, hn2⟩ S hzS hS1
          hnotuz' f2 hf2 hno2 hcn
      · -- common-neighbour-free cells of `k = 1, u ≠ z`
        by_cases h36 : (delZ_s4_cutFiber z S f2 (0 : Fin 2)).card = 3 ∧
            (delZ_s4_cutFiber z S f2 (1 : Fin 2)).card = 6
        · exact delZ_s4_k1_traceable_36 G hConn z hrest hdz ⟨hn1, hn2⟩ S hzS hS1 hnotuz' f2 hf2 hno2
            h36.1 h36.2
        · by_cases h63 : (delZ_s4_cutFiber z S f2 (0 : Fin 2)).card = 6 ∧
              (delZ_s4_cutFiber z S f2 (1 : Fin 2)).card = 3
          · exact delZ_s4_k1_traceable_63 G hConn z hrest hdz ⟨hn1, hn2⟩ S hzS hS1 hnotuz' f2 hf2 hno2
              h63.2 h63.1
          · by_cases h45 : (delZ_s4_cutFiber z S f2 (0 : Fin 2)).card = 4 ∧
                (delZ_s4_cutFiber z S f2 (1 : Fin 2)).card = 5
            · exact delZ_s4_k1_traceable_45 G hConn z hrest hdz ⟨hn1, hn2⟩ S hzS hS1 hnotuz' f2 hf2 hno2
                hcn h45.1 h45.2
            · by_cases h54 : (delZ_s4_cutFiber z S f2 (0 : Fin 2)).card = 5 ∧
                  (delZ_s4_cutFiber z S f2 (1 : Fin 2)).card = 4
              · exact delZ_s4_k1_traceable_54 G hConn z hrest hdz ⟨hn1, hn2⟩ S hzS hS1 hnotuz' f2 hf2 hno2
                  hcn h54.2 h54.1
              · by_cases h46 : (delZ_s4_cutFiber z S f2 (0 : Fin 2)).card = 4 ∧
                    (delZ_s4_cutFiber z S f2 (1 : Fin 2)).card = 6
                · exact delZ_s4_k1_traceable_46 G hConn z hrest hdz ⟨hn1, hn2⟩ S hzS hS1 hnotuz' f2 hf2 hno2
                    hcn h46.1 h46.2
                · by_cases h64 : (delZ_s4_cutFiber z S f2 (0 : Fin 2)).card = 6 ∧
                      (delZ_s4_cutFiber z S f2 (1 : Fin 2)).card = 4
                  · exact delZ_s4_k1_traceable_64 G hConn z hrest hdz ⟨hn1, hn2⟩ S hzS hS1 hnotuz' f2 hf2 hno2
                      hcn h64.2 h64.1
                  · by_cases h37 : (delZ_s4_cutFiber z S f2 (0 : Fin 2)).card = 3 ∧
                        (delZ_s4_cutFiber z S f2 (1 : Fin 2)).card = 7
                    · exact delZ_s4_k1_traceable_37 G hConn z hrest hdz ⟨hn1, hn2⟩ S hzS hS1 hnotuz' f2 hf2 hno2
                        hcn h37.1 h37.2
                    · by_cases h73 : (delZ_s4_cutFiber z S f2 (0 : Fin 2)).card = 7 ∧
                          (delZ_s4_cutFiber z S f2 (1 : Fin 2)).card = 3
                      · exact delZ_s4_k1_traceable_73 G hConn z hrest hdz ⟨hn1, hn2⟩ S hzS hS1 hnotuz' f2 hf2 hno2
                          hcn h73.1 h73.2
                      · by_cases h38 : (delZ_s4_cutFiber z S f2 (0 : Fin 2)).card = 3 ∧
                            (delZ_s4_cutFiber z S f2 (1 : Fin 2)).card = 8
                        · exact delZ_s4_k1_traceable_38 G hConn z hrest hdz ⟨hn1, hn2⟩ S hzS hS1 hnotuz' f2 hf2 hno2
                            hcn hLs h38.1 h38.2
                        · by_cases h83 : (delZ_s4_cutFiber z S f2 (0 : Fin 2)).card = 8 ∧
                              (delZ_s4_cutFiber z S f2 (1 : Fin 2)).card = 3
                          · exact delZ_s4_k1_traceable_83 G hConn z hrest hdz ⟨hn1, hn2⟩ S hzS hS1 hnotuz' f2 hf2 hno2
                              hcn hLs h83.1 h83.2
                          · by_cases h39 : (delZ_s4_cutFiber z S f2 (0 : Fin 2)).card = 3 ∧
                                (delZ_s4_cutFiber z S f2 (1 : Fin 2)).card = 9
                            · exact delZ_s4_k1_traceable_39 G hConn z hrest hdz ⟨hn1, hn2⟩ S hzS hS1 hnotuz' f2 hf2 hno2
                                hcn hLs K9Kernel_proved h39.1 h39.2
                            · by_cases h93 : (delZ_s4_cutFiber z S f2 (0 : Fin 2)).card = 9 ∧
                                  (delZ_s4_cutFiber z S f2 (1 : Fin 2)).card = 3
                              · exact delZ_s4_k1_traceable_93 G hConn z hrest hdz ⟨hn1, hn2⟩ S hzS hS1 hnotuz' f2 hf2 hno2
                                  hcn hLs K9Kernel_proved h93.1 h93.2
                              · exact hE1_notuz_rest S hzS hS1 hnotuz' f2 hf2 hno2 hcn h36 h63 h45 h54 h46 h64
                                  h37 h73 h38 h83 h39 h93 hLs
  · by_cases hS2 : S.card = 2
    · have hc : S.card + 1 = 3 := by omega
      have hf3 := delZ_s4_recastF_surj z S hc f hf
      have hno3 := delZ_s4_recastF_const G z S hc f hno
      by_cases h16 : Fintype.card V = 16
      · exact (delZ_s4_k2_n16_contra_uncond G hConn z hrest hdz hLs h16 S hzS hS2
          (delZ_s4_recastF z S hc f) hf3 hno3).elim
      · exact (delZ_s4_k2_11to15_contra G hConn z hrest hdz hLs ⟨hn1, by omega⟩ S hzS hS2
          (delZ_s4_recastF z S hc f) hf3 hno3).elim
    · have hS3 : 3 ≤ S.card := by omega
      exact delZ_s4_kge3_contra G hConn z hrest hdz hn1 hn2 hLs S hzS hS3 f hf hno
        (delZ_s4_kge3_Tconn_big_of_big5deep G hConn z hrest hdz hn1 hn2 hLs
          (delZ_s4_kge3_Tconn_big_of_unique G hConn z hrest hdz hn1 hn2 hLs
            (delZ_s4_kge3_Tconn_big_of_uniq6 G hConn z hrest hdz hn1 hn2 hLs
              (delZ_s4_kge3_uniq6 G hConn z hrest hdz hn1 hn2 hLs)))) hTdisc

/-! ### `k = 1`, `u ~ z` branch wired (`R38_S4_K1`): socket `hE1_notuz` (`u ≁ z`) -/

/-- **`s = 4` window assembly with five sockets, `k = 1` split by `u ~ z`**:
the `u ~ z` sub-branch of `k = 1` is discharged by `delZ_s4_k1_contra_of_uz_socket`; the
remaining sockets are `hE1_notuz` (the `u ≁ z` sub-branch of `k = 1`), `h445`, `h337`,
`hBigTc`, `hTdisc`. -/
theorem delZ_nonOneTough_s4_11to16_of_sockets4 [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 16)
    (hnotTough : ¬ IsOneTough (G.induce {v : V | v ≠ z})) (hLs : Ls G < 8)
    (hE1_notuz : ∀ (S : Finset V), z ∉ S → S.card = 1 →
      (∀ u : V, S = {u} → ¬ G.Adj u z) →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) → IsTraceable G)
    (h445 : ∀ (S : Finset V), z ∉ S → S.card = 2 →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ∀ (ia ib ic : Fin 3), ia ≠ ib → ia ≠ ic → ib ≠ ic →
      (delZ_s4_cutFiber z S f ia).card = 4 → (delZ_s4_cutFiber z S f ib).card = 4 →
      (delZ_s4_cutFiber z S f ic).card = 5 → False)
    (h337 : ∀ (S : Finset V), z ∉ S → S.card = 2 →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ∀ (ia ib ic : Fin 3), ia ≠ ib → ia ≠ ic → ib ≠ ic →
      (delZ_s4_cutFiber z S f ia).card = 3 → (delZ_s4_cutFiber z S f ib).card = 3 →
      (delZ_s4_cutFiber z S f ic).card = 7 → False)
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
  obtain ⟨S, f, hzS, hSne, hf, hno, _hsurj, _hS7⟩ :=
    delZ_nonOneTough_s4_11to16_extract G z hn1 hn2 hnotTough
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
  by_cases hS1 : S.card = 1
  · have hc : S.card + 1 = 2 := by omega
    have hf2 := delZ_s4_recastF_surj z S hc f hf
    have hno2 := delZ_s4_recastF_const G z S hc f hno
    by_cases huz : ∀ u : V, S = {u} → G.Adj u z
    · exact delZ_s4_k1_contra_of_uz_socket G hConn z hrest hdz hLs ⟨hn1, hn2⟩ S hzS hS1 huz
        (delZ_s4_recastF z S hc f) hf2 hno2
    · have huz' : ∀ u : V, S = {u} → ¬ G.Adj u z := by
        intro u hu huA
        apply huz
        intro u' hu'
        have hu'S : u' ∈ S := hu' ▸ Finset.mem_singleton_self u'
        have hu'u : u' ∈ ({u} : Finset V) := hu ▸ hu'S
        have huv : u' = u := Finset.mem_singleton.mp hu'u
        rw [huv]; exact huA
      exact hE1_notuz S hzS hS1 huz' (delZ_s4_recastF z S hc f) hf2 hno2
  · by_cases hS2 : S.card = 2
    · have hc : S.card + 1 = 3 := by omega
      have hf3 := delZ_s4_recastF_surj z S hc f hf
      have hno3 := delZ_s4_recastF_const G z S hc f hno
      by_cases h16 : Fintype.card V = 16
      · exact (delZ_s4_k2_n16_contra G hConn z hrest hdz hLs h16 S hzS hS2
          (delZ_s4_recastF z S hc f) hf3 hno3
          (h445 S hzS hS2 (delZ_s4_recastF z S hc f) hf3 hno3)
          (h337 S hzS hS2 (delZ_s4_recastF z S hc f) hf3 hno3)).elim
      · exact (delZ_s4_k2_11to15_contra G hConn z hrest hdz hLs ⟨hn1, by omega⟩ S hzS hS2
          (delZ_s4_recastF z S hc f) hf3 hno3).elim
    · have hS3 : 3 ≤ S.card := by omega
      exact delZ_s4_kge3_contra G hConn z hrest hdz hn1 hn2 hLs S hzS hS3 f hf hno hBigTc hTdisc

#print axioms WOWII190.delZ_nonOneTough_s4_11to16_of_sockets
#print axioms WOWII190.delZ_nonOneTough_s4_11to16_of_sockets2
#print axioms WOWII190.delZ_nonOneTough_s4_11to16_of_sockets3
#print axioms WOWII190.delZ_nonOneTough_s4_11to16_of_sockets4
#print axioms WOWII190.delZ_nonOneTough_s4_11to16_of_sockets14

end WOWII190
