import WOWII190.R38_S4_K2n16
import WOWII190.R38_S4_K2n16_346
import WOWII190.R38_S4_K2n16_337
import WOWII190.R38_S4_K2n16_445

/-!
# `R38_S4_K2n16_dispatch.lean` — `n = 16`, `k = 2` dispatch with `(3,4,6)` instantiated

`delZ_s4_k2_n16_dispatch_of_high` (in `R38_S4_K2n16.lean`) reduces the whole `n = 16`, `k = 2`
case to the three multisets `(4,4,5)`, `(3,4,6)`, `(3,3,7)`.  `(3,4,6)` is now closed
(`R38_S4_K2n16_346_contra`), so `delZ_s4_k2_n16_contra` only needs the remaining two sockets
`h445`, `h337`.

0 sorry, no custom axioms, no `native_decide`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`n = 16`, `k = 2` dispatch, two sockets left**: `(4,4,5)` and `(3,3,7)`
(the `(3,4,6)` cell is supplied by `delZ_s4_k2_n16_346_contra`). -/
theorem delZ_s4_k2_n16_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8) (hn16 : Fintype.card V = 16)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (h445 : ∀ (ia ib ic : Fin 3), ia ≠ ib → ia ≠ ic → ib ≠ ic →
      (delZ_s4_cutFiber z S f ia).card = 4 → (delZ_s4_cutFiber z S f ib).card = 4 →
      (delZ_s4_cutFiber z S f ic).card = 5 → False)
    (h337 : ∀ (ia ib ic : Fin 3), ia ≠ ib → ia ≠ ic → ib ≠ ic →
      (delZ_s4_cutFiber z S f ia).card = 3 → (delZ_s4_cutFiber z S f ib).card = 3 →
      (delZ_s4_cutFiber z S f ic).card = 7 → False) :
    False :=
  delZ_s4_k2_n16_dispatch_of_high G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno
    h445 (delZ_s4_k2_n16_346_contra G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno) h337

/-- **`n = 16`, `k = 2` dispatch with only the `(4,4,5)` socket left**: `(3,4,6)` and
`(3,3,7)` are discharged by `delZ_s4_k2_n16_346_contra` and `delZ_s4_k2_n16_337_contra`. -/
theorem delZ_s4_k2_n16_contra_of_445 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8) (hn16 : Fintype.card V = 16)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (h445 : ∀ (ia ib ic : Fin 3), ia ≠ ib → ia ≠ ic → ib ≠ ic →
      (delZ_s4_cutFiber z S f ia).card = 4 → (delZ_s4_cutFiber z S f ib).card = 4 →
      (delZ_s4_cutFiber z S f ic).card = 5 → False) :
    False :=
  delZ_s4_k2_n16_dispatch_of_high G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno
    h445 (delZ_s4_k2_n16_346_contra G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno)
    (delZ_s4_k2_n16_337_contra G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno)

/-- **`n = 16`, `k = 2` fully discharged**: `(4,4,5)` is supplied by `delZ_s4_k2_n16_445_contra`. -/
theorem delZ_s4_k2_n16_contra_uncond (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8) (hn16 : Fintype.card V = 16)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    False :=
  delZ_s4_k2_n16_dispatch_of_high G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno
    (fun ia ib ic h1 h2 h3 c1 c2 c3 =>
      delZ_s4_k2_n16_445_contra G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno
        ia ib ic h1 h2 h3 c1 c2 c3)
    (delZ_s4_k2_n16_346_contra G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno)
    (delZ_s4_k2_n16_337_contra G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno)

#print axioms WOWII190.delZ_s4_k2_n16_contra
#print axioms WOWII190.delZ_s4_k2_n16_contra_uncond
#print axioms WOWII190.delZ_s4_k2_n16_contra_of_445

end WOWII190
