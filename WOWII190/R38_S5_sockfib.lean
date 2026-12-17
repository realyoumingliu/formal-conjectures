import WOWII190.R38_S5_fix1
import WOWII190.R38_S5_allbad6red

set_option maxHeartbeats 1000000

/-!
# R38_S5_sockfib.lean — strengthened sockets (with `hno_fib`) + derivation of `hno_fib`

For the two fibre-bundle sockets `S5_k5_sock_d7` and `S5_k5_sock_nobig_allbad6_red2`
(`R38_S5_fix1` / `R38_S5_allbad6red`), the abstract `fib` in the `∀`-bundle does not
satisfy "no edges between distinct fibres" as a hypothesis — `hno` (adjacent ⇒ same
`f`-value) cannot be used inside the bundle because `fib` is an arbitrary partition.

At the call sites (`R38_S5_fix1`, `fib = k5_fib z S f`), `hno` *does* imply it:

* `k5_fib_pub_no_cross` : `hno` ⇒ `hno_fib` for the canonical fibre `k5_fib_pub`.

This file exports the canonical fibre publicly (`k5_fib_pub`, definitionally equal to
the `private def k5_fib` of `R38_S5_fix1`), the derivation lemma, and the two
strengthened sockets `S5_k5_sock_d7_fib` / `S5_k5_sock_nobig_allbad6_red2_fib`
(each = original `∀`-bundle + one extra hypothesis `hno_fib`).
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical fibre partition of `V \ ({z} ∪ S)` induced by `f`
(public copy of the `private def k5_fib` of `R38_S5_fix1`). -/
def k5_fib_pub (z : V) (S : Finset V)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6) (i : Fin 6) : Finset V :=
  Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)

/-- **`hno` ⇒ no edges between distinct fibres** for the canonical fibre partition. -/
lemma k5_fib_pub_no_cross (G : SimpleGraph V) (z : V) (S : Finset V)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    ∀ i j : Fin 6, i ≠ j → ∀ x ∈ k5_fib_pub z S f i, ∀ y ∈ k5_fib_pub z S f j,
      ¬ G.Adj x y := by
  intro i j hij x hx y hy hadj
  simp only [k5_fib_pub, mem_filter, mem_univ, true_and] at hx hy
  obtain ⟨hx', hfx⟩ := hx
  obtain ⟨hy', hfy⟩ := hy
  have hEq : f ⟨x, hx'⟩ = f ⟨y, hy'⟩ := hno ⟨x, hx'⟩ ⟨y, hy'⟩ hadj
  exact hij (by rw [← hfx, hEq, hfy])

/-- Reusable packaging of `cds_absorption`: when `|V| = 10 + Δ` and `Ls G < 10`,
any nonempty connected `D` with `|D| + |R(D)| ≤ Δ` is a contradiction, where
`R(D) = (univ \\ D).filter (∀ u ∈ D, ¬ Adj u ·)` is the uncovered set. -/
lemma cds_absurd_of_uncov (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected)
    (Δ : ℕ) (hn : Fintype.card V = 10 + Δ) (hLs : Ls G < 10)
    (D : Finset V) (hDne : D.Nonempty) (hDconn : (G.induce (D : Set V)).Connected)
    (hDc : D.card + ((Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)).card ≤ Δ) :
    False := by
  have habs := cds_absorption G hConn D hDne hDconn
  have h10 : 10 ≤ Fintype.card V - D.card -
      ((Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)).card := by omega
  have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card -
      ((Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)).card : ℕ) : ℝ) := by
    exact_mod_cast h10
  linarith

/-- `S5_k5_sock_d7` strengthened with `hno_fib` (no edges between distinct fibres). -/
def S5_k5_sock_d7_fib (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected) (z : V) (Δ : ℕ) (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7) (hn : Fintype.card V = 10 + Δ) (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v) (hdz : G.degree z < 5) (hLs : Ls G < 10) (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 5) (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6) (hf : Function.Surjective f) (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    Prop :=
  ∀
    (fib : Fin 6 → Finset V)
    (hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 6)) fib)
    (hunion_eq : Finset.univ.biUnion fib ∪ insert z S = Finset.univ)
    (hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S))
    (hsum_fib : ∑ i, (fib i).card = 4 + Δ)
    (hpart : ∀ (v : V), v = z ∨ v ∈ S ∨ ∃ i, v ∈ fib i)
    (hfib_pos : ∀ (i : Fin 6), 1 ≤ (fib i).card)
    (hno_fib : ∀ i j : Fin 6, i ≠ j → ∀ x ∈ fib i, ∀ y ∈ fib j, ¬ G.Adj x y)
    (hdegS_lb : ∀ (i : Fin 6), ∀ v ∈ fib i, 5 - (fib i).card ≤ (G.neighborFinset v ∩ S).card ∧ (¬G.Adj z v → 6 - (fib i).card ≤ (G.neighborFinset v ∩ S).card))
    (hfull_of_S5 : ∀ (v : V), (G.neighborFinset v ∩ S).card = 5 → ∀ s ∈ S, G.Adj v s)
    (hS_sub_cov : ∀ S' ⊆ S, ∀ (v : V), 6 ≤ S'.card + (G.neighborFinset v ∩ S).card → ∃ s ∈ S', G.Adj s v)
    (hex_i1 : ∃ i₁, (fib i₁).card = 1)
    (i_big : Fin 6)
    (hfib_big : 5 ≤ (fib i_big).card)
    (hΔ67 : 6 ≤ Δ)
    (S1 : Finset (Fin 6))
    (hS1_ge4 : 4 ≤ S1.card)
    (hoth_le2 : ∀ (j : Fin 6), j ≠ i_big → (fib j).card ≤ 2)
    (hex_2 : ∀ (j₂ : Fin 6), j₂ ≠ i_big → (fib j₂).card ≠ 2)
    (hall1 : ∀ (j : Fin 6), j ≠ i_big → (fib j).card = 1)
    (hfib_eq : (fib i_big).card = Δ - 1)
    (j : Fin 6)
    (hj : j ≠ i_big)
    (w : V)
    (hw : w ∈ fib j)
    (s : V)
    (hs : s ∈ S)
    (hwz : w ≠ z)
    (hwS : w ∉ S)
    (hfw : ∃ hw0 : w ≠ z ∧ w ∉ S, f ⟨w, hw0⟩ = j)
    (hj1 : (fib j).card = 1)
    (hwz_adj : G.Adj z w)
    (hfib_j_eq : fib j = {w})
    (hNw_sub : G.neighborFinset w ⊆ insert z S)
    (hNw_eq : G.neighborFinset w = insert z (G.neighborFinset w ∩ S))
    (hz_nint : z ∉ G.neighborFinset w ∩ S)
    (hcard_int : (G.neighborFinset w ∩ S).card = G.degree w - 1)
    (hdegw : 5 ≤ G.degree w)
    (hS_int_bounds : 4 ≤ (G.neighborFinset w ∩ S).card ∧ (G.neighborFinset w ∩ S).card ≤ 5)
    (hne5 : ¬(G.neighborFinset w ∩ S).card = 5)
    (hS_int4 : (G.neighborFinset w ∩ S).card = 4)
    (hsdiff : 0 < (S \ (G.neighborFinset w ∩ S)).card)
    (s_star : V)
    (hs_star : s_star ∈ S \ (G.neighborFinset w ∩ S))
    (hs_starS : s_star ∈ S)
    (hs_star_nw : s_star ∉ G.neighborFinset w)
    (U : Finset V)
    (hU_card : U.card = 4)
    (hNw_int_eq : G.neighborFinset w ∩ S = U)
    (hNw_eq2 : G.neighborFinset w = insert z U)
    (hwU : ∀ u ∈ U, G.Adj w u)
    (hwz_adj' : G.Adj w z)
    (hS_fib_disj : Disjoint S (fib i_big))
    (close_cds : ∀ (D : Finset V), D.Nonempty → D.card ≤ Δ → (induce (↑D) G).Connected → (∀ (v : V), v ∈ D ∨ ∃ d ∈ D, G.Adj d v) → False)
    (A : Finset V)
    (hzA : z ∈ A)
    (hwA : w ∈ A)
    (hU_sub_A : U ⊆ A)
    (hA_conn : (induce (↑A) G).Connected)
    (hΔ7eq : Δ = 7)
  , False

/-- `S5_k5_sock_nobig_allbad6_red2` strengthened with `hno_fib`. -/
def S5_k5_sock_nobig_allbad6_red2_fib (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (Δ : ℕ) (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7)
    (hn : Fintype.card V = 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    Prop :=
  ∀
    (hΔ7' : Δ ≤ 7)
    (fib : Fin 6 → Finset V)
    (hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 6)) fib)
    (hunion_eq : Finset.univ.biUnion fib ∪ insert z S = Finset.univ)
    (hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S))
    (hsum_fib : ∑ i, (fib i).card = 4 + Δ)
    (hpart : ∀ (v : V), v = z ∨ v ∈ S ∨ ∃ i, v ∈ fib i)
    (hfib_pos : ∀ (i : Fin 6), 1 ≤ (fib i).card)
    (hno_fib : ∀ i j : Fin 6, i ≠ j → ∀ x ∈ fib i, ∀ y ∈ fib j, ¬ G.Adj x y)
    (hdegS_lb : ∀ (i : Fin 6), ∀ v ∈ fib i, 5 - (fib i).card ≤ (G.neighborFinset v ∩ S).card ∧ (¬G.Adj z v → 6 - (fib i).card ≤ (G.neighborFinset v ∩ S).card))
    (hfull_of_S5 : ∀ (v : V), (G.neighborFinset v ∩ S).card = 5 → ∀ s ∈ S, G.Adj v s)
    (hS_sub_cov : ∀ S' ⊆ S, ∀ (v : V), 6 ≤ S'.card + (G.neighborFinset v ∩ S).card → ∃ s ∈ S', G.Adj s v)
    (hbig : ∀ (i : Fin 6), (fib i).card ≤ 4)
    (hzw_pos : ∃ j : Fin 6, (fib j).card = 1 ∧ ∃ w ∈ fib j, G.Adj z w)
    (hnohub : ¬ ∃ j₁ : Fin 6, (fib j₁).card = 1 ∧ ∃ w₁ ∈ fib j₁,
        (∀ s ∈ S, G.Adj w₁ s) ∧ G.Adj z w₁)
    (hΔ6 : Δ ≤ 6)
    (hnot1 : ¬ (Δ = 6 ∧ ∀ i : Fin 6, (fib i).card ≤ 3))
    (hnot2b : ¬ (Δ = 5 ∧ ∀ i : Fin 6, (fib i).card ≤ 3))
    (hnot3 : ¬ (Δ = 6 ∧ S5_k5_sxCovered G z S fib))
  , False

end WOWII190
