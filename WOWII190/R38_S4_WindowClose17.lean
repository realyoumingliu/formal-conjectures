import WOWII190.R38_S4_Assembly17

/-!
# `R38_S4_WindowClose17.lean` — final `s = 4` window interface, **sockets17**

`delZ_s4_11to16_of_sockets17` is the sockets16 closure
(`delZ_s4_11to16_of_sockets16`, `R38_S4_WindowClose16.lean`, untouched) with the `hTdisc`
socket **restricted to `Fintype.card V ≠ 12`**: at `n = 12` the socket is discharged
unconditionally by `s4w35_hTdisc_n12` (`R38_S4_KCells35.lean`, from `s4w34_hstar3_n12`).

Sockets: `hE1_notuz_rest` (strengthened: refutes `(3,11)` and `(11,3)` as well; carries `hLs`),
`hTdisc` (`n ≠ 12` only), `hOneTough`.

0 sorry, no `native_decide`, no new axioms.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`s = 4` window closure, sockets17**: sockets
`hE1_notuz_rest` (no-common-neighbour; carries `hLs`), `hTdisc` (only `n ≠ 12`),
`hOneTough`. -/
theorem delZ_s4_11to16_of_sockets17 [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8) (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 16)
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
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 10) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 10 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 11) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 11 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3) →
      (hLs : Ls G < 8) →
      IsTraceable G)
    (hTdisc : ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V ≠ 12 → IsTraceable G)
    (hOneTough : IsOneTough (G.induce {v : V | v ≠ z}) → IsTraceable G) :
    IsTraceable G := by
  classical
  by_cases hT : IsOneTough (G.induce {v : V | v ≠ z})
  · exact hOneTough hT
  · exact delZ_nonOneTough_s4_11to16_of_sockets17 G hConn z hrest hdz hn1 hn2 hT hLs
      hE1_notuz_rest hTdisc

#print axioms WOWII190.delZ_s4_11to16_of_sockets17

end WOWII190
