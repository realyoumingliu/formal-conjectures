import WOWII190.R38_S4_KCells34

/-!
# `R38_S4_KCells35.lean` — wiring the `n = 12` `hstar3` into the `hTdisc` socket (sockets17)

`R38_S4_KCells34.lean` (untouched, `bb1dd350d2f3...`) proves `s4w34_hstar3_n12`: for
`Fintype.card V = 12`, every `hcore` socket instance (`3 <= S.card`, `z ∉ S`, every `s ∈ S`
has a fibre neighbour, `¬ IsConnectedSet G (S ∪ {z})`) admits a 3-star `{u, v, w}` with
`|N[{u, v, w}]| >= 11` (`|S| ∈ {3, 4, 5}` all closed).

This file removes `n = 12` from the `hstar3` socket of `s4w18_socket_of_hstar3`
(`R38_S4_KCells18.lean`, untouched):

* `s4w35_hstar3_of_hstar3_n12` — **binder-level**: the restricted `hstar3` (assumed only for
  `Fintype.card V ≠ 11 ∧ Fintype.card V ≠ 12`, i.e. `n ∈ {13, …, 16}`) together with the
  `n = 12` witness `s4w34_hstar3_n12` gives the full `hstar3` binder of
  `s4w18_socket_of_hstar3` (`Fintype.card V ≠ 11` only);
* `s4w35_socket_of_hstar3_n12` — the `hTdisc` socket (no `hfib` binder: exactly the shape
  consumed by `delZ_s4_kge3_contra`, `R38_S4_KCells_dispatch.lean`) from the restricted
  `hstar3`, via `s4w18_socket_of_hstar3` (so the `n = 11` core and the star absorption stay
  untouched);
* `s4w35_socket_of_contra_n12` — `s4w19_socket_of_contra`'s `hcontra` wrapper with the
  extra `Fintype.card V ≠ 12` hypothesis;
* `s4w35_hTdisc_n12` — the `hTdisc` socket **unconditionally at `Fintype.card V = 12`**
  (no `hstar3` input at all: `s4w34_hstar3_n12` discharges every `n = 12` instance).

No `sorry`, no `native_decide`, no new axioms.  Only new names; no old file is touched.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`hstar3` binder from the restricted (`n ≠ 11 ∧ n ≠ 12`) `hstar3`**:
`s4w18_socket_of_hstar3`'s `hstar3` (which only excludes `n = 11`) follows from the same
statement assumed only for `Fintype.card V ≠ 11 ∧ Fintype.card V ≠ 12`, because the
`n = 12` case is `s4w34_hstar3_n12` (`R38_S4_KCells34.lean`). -/
theorem s4w35_hstar3_of_hstar3_n12 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4)
    (hstar3 : ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      (∀ s ∈ S, ∃ w : V, w ≠ z ∧ w ∉ S ∧ G.Adj s w) →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V ≠ 11 → Fintype.card V ≠ 12 →
      ∃ (u v w : V), G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
        11 ≤ ((insert u (insert v ({w} : Finset V))).biUnion
          (fun x => closedN G x)).card) :
    ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      (∀ s ∈ S, ∃ w : V, w ≠ z ∧ w ∉ S ∧ G.Adj s w) →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V ≠ 11 →
      ∃ (u v w : V), G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
        11 ≤ ((insert u (insert v ({w} : Finset V))).biUnion
          (fun x => closedN G x)).card := by
  intro S hzS hS3 hfib f hf hno hnc h11
  by_cases h12 : Fintype.card V = 12
  · exact s4w34_hstar3_n12 G hConn z hrest hdz S hzS hS3 hfib f hf hno hnc h12
  · exact hstar3 S hzS hS3 hfib f hf hno hnc h11 h12

/-- **`hTdisc` socket from the restricted `hstar3`**: exactly the socket shape consumed by
`delZ_s4_kge3_contra` (`R38_S4_KCells_dispatch.lean`), with the `3-star` input `hstar3`
needed only for `Fintype.card V ≠ 11 ∧ Fintype.card V ≠ 12`.

The `n = 11` half is `s4w18_hcore_n11` and the `n = 12` half is `s4w34_hstar3_n12`
(both inside `s4w18_socket_of_hstar3` / `s4w35_hstar3_of_hstar3_n12`). -/
theorem s4w35_socket_of_hstar3_n12 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 16)
    (hLs : Ls G < 8)
    (hstar3 : ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      (∀ s ∈ S, ∃ w : V, w ≠ z ∧ w ∉ S ∧ G.Adj s w) →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V ≠ 11 → Fintype.card V ≠ 12 →
      ∃ (u v w : V), G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
        11 ≤ ((insert u (insert v ({w} : Finset V))).biUnion
          (fun x => closedN G x)).card) :
    ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → IsTraceable G :=
  s4w18_socket_of_hstar3 G hConn z hrest hdz hn1 hn2 hLs
    (s4w35_hstar3_of_hstar3_n12 G hConn z hrest hdz hstar3)

/-- **`hTdisc` socket from a `hcontra` restricted to `n ≠ 11 ∧ n ≠ 12`**:
`s4w19_socket_of_contra` (`R38_S4_KCells19.lean`) with the `n = 12` case removed from the
`hcontra` socket (that case is closed by `s4w34_hstar3_n12`). -/
theorem s4w35_socket_of_contra_n12 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 16)
    (hLs : Ls G < 8)
    (hcontra : ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      (∀ s ∈ S, ∃ w : V, w ≠ z ∧ w ∉ S ∧ G.Adj s w) →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V ≠ 11 → Fintype.card V ≠ 12 → False) :
    ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → IsTraceable G :=
  s4w35_socket_of_hstar3_n12 G hConn z hrest hdz hn1 hn2 hLs
    (fun S hzS hS3 hfib f hf hno hnc h11 h12 =>
      (hcontra S hzS hS3 hfib f hf hno hnc h11 h12).elim)

/-- **`hTdisc` socket at `Fintype.card V = 12`, unconditionally**: no `hstar3` input —
every `n = 12` `hcore` instance is discharged by `s4w34_hstar3_n12`. -/
theorem s4w35_hTdisc_n12 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 16)
    (hLs : Ls G < 8) (h12 : Fintype.card V = 12) :
    ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → IsTraceable G :=
  s4w18_socket_of_hstar3 G hConn z hrest hdz hn1 hn2 hLs
    (fun S hzS hS3 hfib f hf hno hnc _h11 =>
      s4w34_hstar3_n12 G hConn z hrest hdz S hzS hS3 hfib f hf hno hnc h12)

#print axioms WOWII190.s4w35_hstar3_of_hstar3_n12
#print axioms WOWII190.s4w35_socket_of_hstar3_n12
#print axioms WOWII190.s4w35_socket_of_contra_n12
#print axioms WOWII190.s4w35_hTdisc_n12

end WOWII190
