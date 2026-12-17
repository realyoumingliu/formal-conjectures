import WOWII190.R38_S5_red2_d4
import WOWII190.R38_S5_red2_d6
import WOWII190.R38_S5_red2_d5

set_option maxHeartbeats 1000000

/-!
# `R38_S5_red2_close.lean` — the `red2` socket modulo **one** smaller socket

`S5_k5_sock_nobig_allbad6_red2` (`R38_S5_allbad6red.lean`) is proved for

* `Δ = 4` (`S5_k5_sock_nobig_allbad6_red2_of_delta4`, `R38_S5_red2_d4.lean`),
* `Δ = 6` (`S5_k5_sock_nobig_allbad6_red2_of_delta6`, `R38_S5_red2_d6.lean`),
* `Δ = 5` **when** `∃ s ∈ S, 7 ≤ |N(s) ∩ M|` with `M = ⋃ fib`
  (`S5_k5_sock_nobig_allbad6_red2_d5_proved`, `R38_S5_red2_d5.lean`).

Hence `red2` follows from the single remaining socket `S5_k5_red2_d5hard`:

> `Δ = 5` **and** `∀ s ∈ S, |N(s) ∩ M| ≤ 6` ⟹ `False` (same bundle),

i.e. `S5_k5_sock_nobig_allbad6_red2_of_d5hard`.

No `sorry` / `native_decide` / new axioms.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The single remaining `red2` sub-socket: `Δ = 5` with `|N(s) ∩ M| ≤ 6` for every `s ∈ S`
(`M = ⋃ fib`). -/
def S5_k5_red2_d5hard (G : SimpleGraph V) [DecidableRel G.Adj]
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
    (hΔeq5 : Δ = 5)
    (hle6 : ∀ s ∈ S, (G.neighborFinset s ∩ (Finset.univ.biUnion fib)).card ≤ 6)
  , False

/-- **`red2` modulo the single smaller socket `S5_k5_red2_d5hard`.** -/
theorem S5_k5_sock_nobig_allbad6_red2_of_d5hard (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (Δ : ℕ) (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7)
    (hn : Fintype.card V = 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (sock_d5hard : S5_k5_red2_d5hard G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno) :
    S5_k5_sock_nobig_allbad6_red2 G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno := by
  classical
  intro hΔ7' fib hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb hfull_of_S5
    hS_sub_cov hbig hzw_pos hnohub hΔ6 hnot1 hnot2b hnot3
  by_cases h4 : Δ = 4
  · exact S5_k5_sock_nobig_allbad6_red2_of_delta4 G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS
      hScard f hf hno h4 hΔ7' fib hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos
      hdegS_lb hfull_of_S5 hS_sub_cov hbig hzw_pos hnohub hΔ6 hnot1 hnot2b hnot3
  · by_cases h6 : Δ = 6
    · exact S5_k5_sock_nobig_allbad6_red2_of_delta6 G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS
        hScard f hf hno h6 hΔ7' fib hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos
        hdegS_lb hfull_of_S5 hS_sub_cov hbig hzw_pos hnohub hΔ6 hnot1 hnot2b hnot3
    · have h5 : Δ = 5 := by omega
      by_cases hDM : ∃ s ∈ S, 7 ≤ (G.neighborFinset s ∩ (Finset.univ.biUnion fib)).card
      · exact S5_k5_sock_nobig_allbad6_red2_d5_proved G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S
          hzS hScard f hf hno hΔ7' fib hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos
          hdegS_lb hfull_of_S5 hS_sub_cov hbig hzw_pos hnohub hΔ6 hnot1 hnot2b hnot3 hDM h5
      · exact sock_d5hard hΔ7' fib hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos
          hdegS_lb hfull_of_S5 hS_sub_cov hbig hzw_pos hnohub hΔ6 hnot1 hnot2b hnot3 h5
          (by
            intro s hs
            by_contra hcon
            exact hDM ⟨s, hs, by omega⟩)

end WOWII190
