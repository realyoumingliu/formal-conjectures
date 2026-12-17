import WOWII190.DelZ_S4_11to16_NonTough
import WOWII190.R38_S4_K2n14_dispatch
import WOWII190.R38_S4_K2n15_dispatch

/-!
# `R38_S4_K2_11to15.lean` — `s4`, `k = 2`, `11 ≤ n ≤ 15` window dispatcher

Wires the `k = 2` engines for `n = 11, 12, 13` (`DelZ_S4_11to16_NonTough`),
`n = 14` (`R38_S4_K2n14_dispatch`) and `n = 15` (`R38_S4_K2n15_dispatch`) into one
window theorem.  `n = 16` is the remaining case (see `R38_S4_K2n16.lean`).

0 sorry, no custom axioms, no `native_decide`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`k = 2` window theorem, `11 ≤ n ≤ 15`**: with `S = {s₁, s₂}` a 2-cut, `z` the unique
low-degree vertex, the three fibers of `f` give `Ls G < 8` contradiction. -/
theorem delZ_s4_k2_11to15_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn : 11 ≤ Fintype.card V ∧ Fintype.card V ≤ 15)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) : False := by
  have hn11 : 11 ≤ Fintype.card V := hn.1
  have hn15 : Fintype.card V ≤ 15 := hn.2
  by_cases h11 : Fintype.card V = 11
  · exact delZ_s4_k2_n11_contra G z hrest hdz hLs hn11 h11.le S hzS hS2 f hf hno
  · by_cases h12 : Fintype.card V = 12
    · exact delZ_s4_k2_n12_contra G hConn z hrest hdz hLs h12 S hzS hS2 f hf hno
    · by_cases h13 : Fintype.card V = 13
      · exact delZ_s4_k2_n13_contra G hConn z hrest hdz hLs h13 S hzS hS2 f hf hno
      · by_cases h14 : Fintype.card V = 14
        · exact delZ_s4_k2_n14_dispatch G hConn z hrest hdz hLs h14 S hzS hS2 f hf hno
        · have h15 : Fintype.card V = 15 := by omega
          exact delZ_s4_k2_n15_dispatch G hConn z hrest hdz hLs h15 S hzS hS2 f hf hno

end WOWII190
