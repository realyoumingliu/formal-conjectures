import WOWII190.Defs

/-!
# `R40_S3_MissZ.lean` — miss-Z branch: reduction to a small-CDS certificate

`Theorem_S3_N9to13_TwoConn.lean` line 3815 is the only `sorry` of the s = 3 two-connected
`n ∈ {9, 10}` closure (`delZ_s3_9_10_twoConn`): the branch where the longest cycle `C₀` of
`J = JoinK1 G` has length `n = |V|` and misses exactly the vertex `some z`
(`Option V \ C₀.verts = {some z}`).  What remains of that branch is precisely the
**miss-Z lemma**

> `IsTwoConnected G`, `deg_G z = 2`, `∀ v ≠ z, 3 ≤ deg_G v`, `IsTraceable (G - z)`,
> `Ls G < 6`  ⟹  `False`  (equivalently `IsTraceable G`),

which was verified exhaustively (nauty-geng, n = 9: 90 117 `(H,p,q)` tasks, n = 10:
3 583 860 tasks; 68 / 3 170 nontraceable instances, all with `6 ≤ Ls G`).

This file isolates the **combinatorial core** of the miss-Z lemma as a connected-dominating-set
certificate and proves the easy half of the equivalence:

* `MissZCds G z D` — `D` avoids `z`, is connected, dominates `G ∖ {z}`, meets `N(z)` and is
  small (`D.card + 6 ≤ |V|`).  Then `D` is a CDS of `G`, so `Defs.ls_ge_of_cds` gives
  `6 ≤ Ls G`.
* `missZ_false_of_ls_lt_six` — the miss-Z branch is contradictory once the socket
  `MissZSocket` (certificate existence) is fed in.

Machine evidence (Vast 61868266, `_w/out/R40_190/s3/{probe_missz,probe_cds,classify_missz}.py`)
that the socket is **true** for `n ∈ {9, 10}`:

* every nontraceable miss-Z `G` (n = 9: 68 instances / 50 iso classes; n = 10: 3 170 instances)
  has a CDS `D` of `H = G - z` with `D ∩ N(z) ≠ ∅` and `|D| ≤ n - 6`
  (n = 9: `|D| ∈ {1,2,3}`;  n = 10: `|D| ∈ {1,2,3,4}`;  0 exceptions).

0 `sorry`, 0 custom axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Miss-Z certificate**: a connected dominating set of `G` that avoids `z`, dominates
everything except `z`, touches `N(z)` (hence also dominates `z`) and has size at most
`|V| - 6`. -/
def MissZCds (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (D : Finset V) : Prop :=
  z ∉ D ∧ IsConnectedSet G D ∧
    (∀ v : V, v ≠ z → ∃ u ∈ D, v = u ∨ G.Adj v u) ∧
    (∃ d ∈ D, G.Adj d z) ∧ D.card + 6 ≤ Fintype.card V

/-- A `MissZCds` certificate is a dominating set of the whole graph `G`. -/
theorem isDomSet_of_missZCds {G : SimpleGraph V} [DecidableRel G.Adj] {z : V} {D : Finset V}
    (hD : MissZCds G z D) : IsDomSet G D := by
  obtain ⟨-, -, hdom_off, hhit, -⟩ := hD
  intro v
  by_cases hvz : v = z
  · obtain ⟨d, hdD, hdz⟩ := hhit
    refine ⟨d, hdD, ?_⟩
    rw [closedN, Finset.mem_insert]
    exact Or.inr ((G.mem_neighborFinset v d).mpr (by rw [hvz]; exact hdz.symm))
  · obtain ⟨u, huD, hvu | hadj⟩ := hdom_off v hvz
    · refine ⟨u, huD, ?_⟩
      rw [closedN, ← hvu]
      exact Finset.mem_insert_self _ _
    · exact ⟨u, huD, Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hadj)⟩

/-- **The easy half of the miss-Z lemma**: a `MissZCds` certificate forces `6 ≤ Ls G`
(via `Defs.ls_ge_of_cds`). -/
theorem ls_ge_six_of_missZCds {G : SimpleGraph V} [DecidableRel G.Adj] {z : V} {D : Finset V}
    (hD : MissZCds G z D) : (6 : ℝ) ≤ Ls G := by
  have hD' := hD
  obtain ⟨-, hconn, -, -, hcard⟩ := hD
  have hDom := isDomSet_of_missZCds hD'
  have hle := ls_ge_of_cds G D hconn hDom
  have h6 : ((6 : ℕ) : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
    exact_mod_cast (show 6 ≤ Fintype.card V - D.card by omega)
  exact h6.trans hle

/-- **The miss-Z socket** (the remaining combinatorial obligation of the branch
`Option V \ C₀.verts = {some z}` of `delZ_s3_9_10_twoConn`): `traceability of G - z`
**together with non-traceability of `G`** (which the branch supplies: `C₀` is a longest
cycle of `JoinK1 G` of length `n < n + 1 = |Option V|`, so `JoinK1 G` is not Hamiltonian)
must produce a `MissZCds` certificate.

The `¬ IsTraceable G` premise is **necessary**: `G = C_9 + chords (0,4),(1,5),(2,6),(3,7)`
with `z = 8` is 2-connected, has `deg z = 2`, `deg = 3` on all other vertices, `G` and
`G - z` traceable, yet `γ_c(G) = 4 > 3 = n - 6`, so no `MissZCds` exists.
Verified exhaustively (nauty-geng) that the socket holds for all `nontraceable` `n ∈ {9,10}`
instances (68 / 3170 instances, 0 exceptions). -/
def MissZSocket (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) : Prop :=
  IsTraceable (G.induce {v : V | v ≠ z}) → ¬ IsTraceable G →
    ∃ D : Finset V, MissZCds G z D

/-- **Miss-Z branch closed modulo the socket**: if `G - z` is traceable, `G` is not, and
`Ls G < 6`, the socket yields `6 ≤ Ls G`, a contradiction. -/
theorem missZ_false_of_ls_lt_six (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (htr : IsTraceable (G.induce {v : V | v ≠ z})) (hntr : ¬ IsTraceable G)
    (hLs : Ls G < 6) (hSock : MissZSocket G z) : False := by
  obtain ⟨D, hD⟩ := hSock htr hntr
  have h6 := ls_ge_six_of_missZCds hD
  linarith

/-- Miss-Z branch, `IsTraceable G` form. -/
theorem missZ_isTraceable_of_socket (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (htr : IsTraceable (G.induce {v : V | v ≠ z})) (hntr : ¬ IsTraceable G)
    (hLs : Ls G < 6) (hSock : MissZSocket G z) : IsTraceable G :=
  (missZ_false_of_ls_lt_six G z htr hntr hLs hSock).elim

end WOWII190
