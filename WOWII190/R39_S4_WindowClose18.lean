import WOWII190.R38_S4_WindowClose17
import WOWII190.R39_S4_OneTough_11_12
import WOWII190.R39_S4_K1_NoCN8
import WOWII190.R39_S4_KCells41_n13

/-!
# `R39_S4_WindowClose18.lean` — `s = 4` window closure, **sockets18** (ALL THREE R38 sockets shrunk; `n = 11, 12` 100% unconditional!)

Built strictly on top of untouched `R38_S4_WindowClose17.lean`, wiring all three R39 fronts:

1. **`hOneTough` shrunk to `13 ≤ n`** (`R39_S4_OneTough_11_12.lean`):
   `n = 11` (`|G - z| = 10`, Petersen-free via `hamiltonian_of_oneTough_D3_clique`) and
   `n = 12` (`|G - z| = 11`) are unconditionally discharged by `delZ_s4_oneTough_n11_n12`.
2. **`hE1_notuz_rest` shrunk to 6 unordered cells `{4,8},{4,9},{4,10},{5,8},{5,9},{6,8}`**
   (`R39_S4_K1_NoCN7.lean` + `R39_S4_K1_NoCN8.lean`):
   `{4,7}`, `{5,7}`, `{6,7}`, `{7,7}` are unconditionally discharged (all 6 remaining cells have
   `n = a + b + 2 ≥ 14`, and for `{5,8},{5,9},{6,8}` the larger fibre is proved connected by
   `nc8_connected_of_hLs_58_59_68`).
3. **`hTdisc` shrunk to `14 ≤ n`** (`R39_S4_KCells40.lean` + `R39_S4_KCells41_n13.lean`):
   `n = 11` (`s4w18_hcore_n11`), `n = 12` (`s4w35_hTdisc_n12`), and **`n = 13`**
   (`s4w41_hTdisc_n13` = `k = 3` 5-vertex CDS + `k = 4` `S4W38K4CountW` + `k = 5` `s4w36_gap5`)
   are all unconditionally discharged!

## Zero-socket unconditional corollaries exported here
* `delZ_s4_n11_unconditional` — **`n = 11` (`s = 4`) is 100% closed (0 sockets)**!
* `delZ_s4_n12_unconditional` — **`n = 12` (`s = 4`) is 100% closed (0 sockets)**!
* `delZ_s4_nonOneTough_n11to13_unconditional` — **`11 ≤ n ≤ 13` non-1-tough `G - z` is 100% closed (0 sockets)**!
* `delZ_s4_11to16_of_sockets18` — full `11 ≤ n ≤ 16` window theorem with shrunk sockets18.

0 sorry, no `native_decide`, axioms ⊆ `{propext, Classical.choice, Quot.sound}`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`s = 4` window closure, sockets18**:
- `hE1_notuz_6cells`: only the 6 unordered cells `{4,8},{4,9},{4,10},{5,8},{5,9},{6,8}` (all have `14 ≤ n`);
- `hTdisc_14to16`: only `14 ≤ Fintype.card V` (`n = 11, 12, 13` unconditionally discharged);
- `hOneTough_13to16`: only `13 ≤ Fintype.card V` (`n = 11, 12` unconditionally discharged). -/
theorem delZ_s4_11to16_of_sockets18 [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8) (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 16)
    (hE1_notuz_6cells : ∀ (S : Finset V), z ∉ S → S.card = 1 →
      (∀ u : V, S = {u} → ¬ G.Adj u z) →
      ∀ (f' : {w : V // w ≠ z ∧ w ∉ S} → Fin 2), Function.Surjective f' →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f' u = f' v) →
      (¬ (∀ u : V, S = {u} → ∃ (a : V) (ha : a ≠ z ∧ a ∉ S), G.Adj a u ∧ G.Adj a z ∧
        5 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S,
            f' ⟨w, h⟩ = f' ⟨a, ha⟩)).card ∧
        4 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S,
            f' ⟨w, h⟩ ≠ f' ⟨a, ha⟩)).card)) →
      ∀ (a b : ℕ),
        (a = 4 ∧ b = 8) ∨ (a = 4 ∧ b = 9) ∨ (a = 4 ∧ b = 10) ∨
        (a = 5 ∧ b = 8) ∨ (a = 5 ∧ b = 9) ∨ (a = 6 ∧ b = 8) →
        (delZ_s4_cutFiber z S f' (0 : Fin 2)).card = a →
        (delZ_s4_cutFiber z S f' (1 : Fin 2)).card = b → IsTraceable G)
    (hTdisc_14to16 : ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → 14 ≤ Fintype.card V → IsTraceable G)
    (hOneTough_13to16 : IsOneTough (G.induce {v : V | v ≠ z}) → 13 ≤ Fintype.card V → IsTraceable G) :
    IsTraceable G := by
  refine delZ_s4_11to16_of_sockets17 G hConn z hrest hdz hLs hn1 hn2 ?_ ?_ ?_
  · intro S hzS hS1 hnotuz f hf hno hnocn h36 h63 h45 h54 h46 h64 h37 h73 h38 h83 h39 h93
      h310 h103 h311 h113 hLs'
    exact delZ_s4_k1_noCN8_reduced G hConn z hrest hdz ⟨hn1, hn2⟩ S hzS hS1 hnotuz f hf hno hnocn
      h36 h63 h45 h54 h46 h64 h37 h73 h38 h83 h39 h93 h310 h103 h311 h113 hLs'
      (hE1_notuz_6cells S hzS hS1 hnotuz)
  · intro S hzS hS3 f hf hno hnc hne12
    by_cases h11 : Fintype.card V = 11
    · exact s4w18_socket_of_hstar3 G hConn z hrest hdz hn1 hn2 hLs
        (fun _ _ _ _ _ _ _ _ hne11 => absurd h11 hne11) S hzS hS3 f hf hno hnc
    · by_cases h13 : Fintype.card V = 13
      · exact s4w41_hTdisc_n13 G hConn z hrest hdz hn1 hn2 hLs h13 S hzS hS3 f hf hno hnc
      · exact hTdisc_14to16 S hzS hS3 f hf hno hnc (by omega)
  · intro htough
    exact delZ_s4_oneTough_11to16_of_13to16 G hConn z hrest hdz hn1 hn2 htough (hOneTough_13to16 htough)

/-- **Zero-socket unconditional closure for `11 ≤ n ≤ 13` when `G - z` is NOT 1-tough**:
both `hE1_notuz_6cells` (needs `n ≥ 14`) and `hTdisc_14to16` (needs `n ≥ 14`) are vacuous! -/
theorem delZ_s4_nonOneTough_n11to13_unconditional [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 13)
    (hnotTough : ¬ IsOneTough (G.induce {v : V | v ≠ z})) :
    IsTraceable G := by
  refine delZ_s4_11to16_of_sockets18 G hConn z hrest hdz hLs hn1 (by omega) ?_ ?_ ?_
  · intro S hzS hS1 _ f' hf' hno' _ a b hab e0 e1
    exfalso
    have hsum := delZ_s4_k1_setup G z hrest S hzS hS1 f' hf' hno'
    obtain ⟨_, _, _, _, _, _, _, _, _, hcard, _, _, _, _, _⟩ := hsum
    change (delZ_s4_cutFiber z S f' (0 : Fin 2)).card +
           (delZ_s4_cutFiber z S f' (1 : Fin 2)).card + 2 = Fintype.card V at hcard
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · intro _ _ _ _ _ _ _ h14; omega
  · intro htough _; exact absurd htough hnotTough

/-- **Zero-socket unconditional closure at `n = 11` (`s = 4`)**! -/
theorem delZ_s4_n11_unconditional [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8) (h11 : Fintype.card V = 11) :
    IsTraceable G := by
  by_cases hT : IsOneTough (G.induce {v : V | v ≠ z})
  · exact delZ_s4_oneTough_n11_n12 G hConn z hrest hdz (Or.inl h11) hT
  · exact delZ_s4_nonOneTough_n11to13_unconditional G hConn z hrest hdz hLs (by omega) (by omega) hT

/-- **Zero-socket unconditional closure at `n = 12` (`s = 4`)**! -/
theorem delZ_s4_n12_unconditional [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8) (h12 : Fintype.card V = 12) :
    IsTraceable G := by
  by_cases hT : IsOneTough (G.induce {v : V | v ≠ z})
  · exact delZ_s4_oneTough_n11_n12 G hConn z hrest hdz (Or.inr h12) hT
  · exact delZ_s4_nonOneTough_n11to13_unconditional G hConn z hrest hdz hLs (by omega) (by omega) hT

#print axioms WOWII190.delZ_s4_11to16_of_sockets18
#print axioms WOWII190.delZ_s4_nonOneTough_n11to13_unconditional
#print axioms WOWII190.delZ_s4_n11_unconditional
#print axioms WOWII190.delZ_s4_n12_unconditional

end WOWII190
