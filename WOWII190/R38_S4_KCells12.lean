import WOWII190.R38_S4_KCells11
import WOWII190.R38_S4_KCells_dispatch
import WOWII190.R38_S4_KCells3
import WOWII190.R38_S4_KCells5
import WOWII190.R38_S4_KCells7
import WOWII190.R38_S4_KCells9
import WOWII190.DelZ_OneTough_Part1

/-!
# `R38_S4_KCells12.lean` — `s = 4`, `k ≥ 3`: reduction of the `hTdisc` socket

Milestone 12 (see `_w/out/R38_190/s4/STATUS_S4_KCells.md`).

The `hTdisc` socket of `delZ_s4_kge3_contra` (`T = S ∪ {z}` disconnected) is **reduced**:

1. `s4_connected_surplus_contra` — **absorption contradiction**: any *connected* set `D₀`
   with `|N[D₀]| ≥ |D₀| + 8` contradicts `Ls G < 8` (generalises `s4_star_contra` of
   `R38_S4_KCells10` from stars to arbitrary connected sets).
2. `s4_kge3_Tconn` — the **`T`-connected `k ≥ 3` engine with `hBigTc` discharged**: for a
   `T`-connected socket the graph is traceable unconditionally (`hBigTc` is supplied by the
   chain `KCells3 → KCells5 → KCells7 → KCells9`; this re-derives the `hTc` branch of
   `delZ_s4_kge3_contra` without the `hTdisc` socket).
3. `s4_tdisc_drop_internal` — **internal-vertex drop**: if some `s ∈ S` has *no* neighbour
   outside `T` (`N(s) ⊆ S ∪ {z}`), the socket at `(S, f)` reduces to the socket at
   `(S.erase s, g ∘ f)` with `|S|` decreased by one (`g : Fin (k+1) → Fin k` a surjection).
   The reduced socket either has `T' = (S.erase s) ∪ {z}` connected (→ `s4_kge3_Tconn`) or
   falls back to the recursively assumed `T`-disconnected statement.
4. `s4_tdisc_card3_fiber_nbr` — for `|S| = 3` **every** `s ∈ S` has a neighbour outside `T`
   (otherwise `N(s) ⊆ T ∖ {s}` has `≤ 3` elements, contradicting `4 ≤ deg s`).
5. **`s4_tdisc_socket_of_core`** — the main deliverable: the full `hTdisc` socket follows
   from the **core socket**

   ```
   hcore : ∀ S z∉S, 3 ≤ S.card → (∀ s ∈ S, ∃ w, w ≠ z ∧ w ∉ S ∧ G.Adj s w) →
             ∀ f hf hno, ¬ IsConnectedSet G (S ∪ {z}) → IsTraceable G
   ```

   (strong induction on `S.card`: `k = 3` is core by (4); for `k ≥ 4` either some `s ∈ S`
   is `T`-internal and (3) drops it, or all `s ∈ S` have fibre neighbours and we are in the
   core).  So the residual input is exactly the socket restricted to instances in which
   **every vertex of `S` has a fibre neighbour**.
6. `s4_tdisc_singleton_univ` — structural: for `|S| = 3` a singleton fibre `F_i = {w}` is
   adjacent to **all** of `T = S ∪ {z}` (`N(w) ⊆ T`, `|T| = 4 ≤ deg w`).

0 sorry, no `native_decide`, axioms ⊆ {propext, Classical.choice, Quot.sound}.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 0. `closedN` membership is symmetric -/

private lemma s4x_mem_closedN_comm (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    x ∈ closedN G y ↔ y ∈ closedN G x := by
  simp only [closedN, Finset.mem_insert, G.mem_neighborFinset]
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr h.symm
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr h.symm

/-! ### 1. Absorption contradiction for an arbitrary connected set -/

/-- **Absorption contradiction**: a connected set `D₀` whose closed neighbourhood has at
least `|D₀| + 8` vertices contradicts `Ls G < 8` (via `universal_absorption` +
`delZ_s4_cds_contra`).  This generalises `s4_star_contra` (`R38_S4_KCells10`) from stars
`{u} ∪ A` to arbitrary connected sets. -/
theorem s4_connected_surplus_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hLs : Ls G < 8) (hn11 : 11 ≤ Fintype.card V)
    (D0 : Finset V) (hD0conn : IsConnectedSet G D0)
    (hN : D0.card + 8 ≤ (D0.biUnion (fun v => closedN G v)).card) : False := by
  classical
  obtain ⟨D, hD0sub, hDconn, hDdom, hDcard⟩ := universal_absorption G hConn D0 hD0conn
  have hundom : (undom G D0).card
      = Fintype.card V - (D0.biUnion (fun v => closedN G v)).card := by
    have heq : undom G D0 = Finset.univ \ (D0.biUnion (fun v => closedN G v)) := by
      ext x
      constructor
      · intro hx
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Finset.mem_biUnion]
        rintro ⟨y, hy, hxy⟩
        exact (Finset.mem_filter.mp hx).2 y hy ((s4x_mem_closedN_comm G x y).mp hxy)
      · intro hx
        rw [undom, Finset.mem_filter]
        refine ⟨Finset.mem_univ x, fun y hy hyx => ?_⟩
        have hmem := (Finset.mem_sdiff.mp hx).2
        rw [Finset.mem_biUnion] at hmem
        exact hmem ⟨y, hy, (s4x_mem_closedN_comm G x y).mpr hyx⟩
    rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hXle : (D0.biUnion (fun v => closedN G v)).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  have hDcard' : D.card ≤ Fintype.card V - 8 := by omega
  exact delZ_s4_cds_contra G hLs hn11 D hDcard' hDconn hDdom

/-! ### 2. The `T`-connected `k ≥ 3` engine with `hBigTc` discharged -/

/-- **`T`-connected `k ≥ 3` socket**: `IsTraceable G` unconditionally (the `hBigTc` socket is
discharged by `KCells3 → KCells5 → KCells7 → KCells9`).  This is the `hTc` branch of
`delZ_s4_kge3_contra` without the `hTdisc` socket. -/
theorem s4_kge3_Tconn (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 16)
    (hLs : Ls G < 8)
    (S : Finset V) (hzS : z ∉ S) (hS3 : 3 ≤ S.card)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hTc : IsConnectedSet G (S ∪ {z})) : IsTraceable G := by
  classical
  let fib : Fin (S.card + 1) → Finset V := delZ_s4_cutFiber z S f
  have hsum : ∑ i : Fin (S.card + 1), (fib i).card = Fintype.card V - 1 - S.card :=
    delZ_s4_cutFiber_sum_card z S f hzS
  have hfib_ge1 : ∀ i : Fin (S.card + 1), 1 ≤ (fib i).card := fun i =>
    Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
  have hn_lb : 2 * S.card + 2 ≤ Fintype.card V := by
    have hle1 : S.card + 1 ≤ ∑ i : Fin (S.card + 1), (fib i).card := by
      calc S.card + 1 = (Finset.univ : Finset (Fin (S.card + 1))).card := by simp
        _ = ∑ i : Fin (S.card + 1), (1 : ℕ) := by simp
        _ ≤ ∑ i : Fin (S.card + 1), (fib i).card := Finset.sum_le_sum fun i _ => hfib_ge1 i
    rw [hsum] at hle1
    omega
  have hBigTc : ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      (∃ i : Fin (S.card + 1), 4 ≤ (delZ_s4_cutFiber z S f i).card) →
      IsConnectedSet G (S ∪ {z}) → IsTraceable G :=
    delZ_s4_kge3_Tconn_big_of_big5deep G hConn z hrest hdz hn1 hn2 hLs
      (delZ_s4_kge3_Tconn_big_of_unique G hConn z hrest hdz hn1 hn2 hLs
        (delZ_s4_kge3_Tconn_big_of_uniq6 G hConn z hrest hdz hn1 hn2 hLs
          (delZ_s4_kge3_uniq6 G hConn z hrest hdz hn1 hn2 hLs)))
  by_cases hle2 : ∀ i : Fin (S.card + 1), (fib i).card ≤ 2
  · have hbudget2 : S.card ≤ Fintype.card V - 7 := by omega
    exact (delZ_s4_kge3_smallfibers_erase2_contra G z hrest hLs hn1 S hzS hS3 f hf hno
      hle2 hTc hbudget2).elim
  · by_cases hle3 : ∀ i : Fin (S.card + 1), (fib i).card ≤ 3
    · have he2 := delZ_s4_fibers_le3_e2 G z hrest S hzS f hno hle3
      have hsome3 : ∃ i : Fin (S.card + 1), 3 ≤ (fib i).card := by
        by_contra hc; push_neg at hc
        exact hle2 (fun i => by have := hc i; omega)
      have hbudget3 : S.card ≤ Fintype.card V - 8 := by
        obtain ⟨i0, hi0⟩ := hsome3
        have hsplit : ∑ i : Fin (S.card + 1), (fib i).card =
            (fib i0).card + ∑ i ∈ Finset.univ.erase i0, (fib i).card :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
        have hrest_sum : S.card ≤ ∑ i ∈ Finset.univ.erase i0, (fib i).card := by
          calc S.card = (Finset.univ.erase i0 : Finset (Fin (S.card + 1))).card := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
                omega
            _ = ∑ i ∈ Finset.univ.erase i0, (1 : ℕ) := by simp
            _ ≤ ∑ i ∈ Finset.univ.erase i0, (fib i).card :=
                Finset.sum_le_sum fun i _ => hfib_ge1 i
        have hsum_lb : S.card + 3 ≤ ∑ i : Fin (S.card + 1), (fib i).card := by
          rw [hsplit]
          omega
        have hn_lb' : 2 * S.card + 4 ≤ Fintype.card V := by
          rw [hsum] at hsum_lb
          omega
        have hSle7 : S.card ≤ 7 := by omega
        interval_cases S.card <;> omega
      exact (delZ_s4_kge3_cds_e2_contra G z hLs hn1 S hzS hS3 he2 hTc hbudget3).elim
    · have hsome4 : ∃ i : Fin (S.card + 1), 4 ≤ (fib i).card := by
        by_contra hc; push_neg at hc
        exact hle3 (fun i => by have := hc i; omega)
      by_cases hle4 : ∀ i : Fin (S.card + 1), (fib i).card ≤ 4
      · by_cases hb4 : S.card + 1 ≤ Fintype.card V - 8
        · exact (delZ_s4_kge3_cds_Tconn_fibers_le4_contra G z hrest hLs hn1 S hzS hS3 f hno
            hTc hle4 hb4).elim
        · exact hBigTc S hzS hS3 f hf hno hsome4 hTc
      · exact hBigTc S hzS hS3 f hf hno hsome4 hTc

/-! ### 3. Internal-vertex drop -/

/-- **Internal-vertex drop**: if `s ∈ S` has no neighbour outside `T = S ∪ {z}`, the socket at
`(S, f)` reduces to the socket at `(S.erase s, f')`, where `f'` is `f` composed with a
surjection `Fin (S.card + 1) → Fin (S.card)` (and `s` mapped to `0`).  The reduced socket is
either `T'`-connected (handled by `s4_kge3_Tconn`) or passed to the recursion hypothesis
`hrec` (with `|S'| = |S| - 1`). -/
theorem s4_tdisc_drop_internal (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 16)
    (hLs : Ls G < 8)
    (S : Finset V) (hzS : z ∉ S) (hS4 : 4 ≤ S.card)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (s : V) (hsS : s ∈ S) (hNs : ∀ w : V, G.Adj s w → w ∈ S ∪ {z})
    (hrec : ∀ (S' : Finset V), z ∉ S' → 3 ≤ S'.card → S'.card < S.card →
      ∀ (f' : {w : V // w ≠ z ∧ w ∉ S'} → Fin (S'.card + 1)), Function.Surjective f' →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S'}, G.Adj u.1 v.1 → f' u = f' v) →
      ¬ IsConnectedSet G (S' ∪ {z}) → IsTraceable G) :
    IsTraceable G := by
  classical
  set S' : Finset V := S.erase s with hS'def
  have hS'card : S'.card + 1 = S.card := by
    have h1 : S'.card = S.card - 1 := Finset.card_erase_of_mem hsS
    omega
  have hS'sub : S' ⊆ S := Finset.erase_subset s S
  have hzS' : z ∉ S' := fun h => hzS (hS'sub h)
  have hS'3 : 3 ≤ S'.card := by omega
  have hS'lt : S'.card < S.card := by omega
  let g : Fin (S.card + 1) → Fin (S'.card + 1) := fun j =>
    if h : (j : ℕ) ≤ S'.card then ⟨j.1, by omega⟩ else ⟨0, by omega⟩
  let f' : {w : V // w ≠ z ∧ w ∉ S'} → Fin (S'.card + 1) := fun w =>
    if h : w.1 = s then ⟨0, by omega⟩
    else g (f ⟨w.1, w.2.1, fun hm => w.2.2 (Finset.mem_erase.mpr ⟨h, hm⟩)⟩)
  have hf' : Function.Surjective f' := by
    intro i
    have hj : (i : ℕ) < S.card + 1 := by omega
    obtain ⟨w, hw⟩ := hf ⟨i.1, hj⟩
    have hws : w.1 ≠ s := fun h => w.2.2 (h ▸ hsS)
    have hwS' : w.1 ∉ S' := fun hm => w.2.2 (hS'sub hm)
    refine ⟨⟨w.1, w.2.1, hwS'⟩, ?_⟩
    have hdif : ¬ ((⟨w.1, w.2.1, hwS'⟩ : {w : V // w ≠ z ∧ w ∉ S'}).1 = s) := hws
    have hww : (⟨w.1, w.2.1, fun hm => hwS' (Finset.mem_erase.mpr ⟨hws, hm⟩)⟩ :
        {w : V // w ≠ z ∧ w ∉ S}) = w := Subtype.ext rfl
    show (if h : (⟨w.1, w.2.1, hwS'⟩ : {w : V // w ≠ z ∧ w ∉ S'}).1 = s then
        (⟨0, by omega⟩ : Fin (S'.card + 1))
      else g (f ⟨w.1, w.2.1, fun hm => hwS' (Finset.mem_erase.mpr ⟨h, hm⟩)⟩)) = i
    rw [dif_neg hdif, hww, hw]
    show (if h : (i : ℕ) ≤ S'.card then (⟨i.1, by omega⟩ : Fin (S'.card + 1))
      else ⟨0, by omega⟩) = i
    have hfin : (⟨i.1, by omega⟩ : Fin (S'.card + 1)) = i := Fin.ext rfl
    rw [dif_pos (by omega : (i : ℕ) ≤ S'.card), hfin]
  have hno' : ∀ u v : {w : V // w ≠ z ∧ w ∉ S'}, G.Adj u.1 v.1 → f' u = f' v := by
    intro u v huv
    by_cases hu : u.1 = s
    · exfalso
      have hvT : v.1 ∈ S ∪ {z} := hNs v.1 (hu ▸ huv)
      rcases Finset.mem_union.mp hvT with hvS | hvz
      · have hveq : v.1 = s := by
          by_contra hne
          exact v.2.2 (Finset.mem_erase.mpr ⟨hne, hvS⟩)
        have h1 : u.1 = v.1 := by rw [hu, hveq]
        have huv' : G.Adj u.1 u.1 := h1.symm ▸ huv
        exact G.loopless.irrefl u.1 huv'
      · exact v.2.1 (Finset.mem_singleton.mp hvz)
    · by_cases hv : v.1 = s
      · exfalso
        have huT : u.1 ∈ S ∪ {z} := hNs u.1 (by rw [hv] at huv; exact huv.symm)
        rcases Finset.mem_union.mp huT with huS | huz
        · have hueq : u.1 = s := by
            by_contra hne
            exact u.2.2 (Finset.mem_erase.mpr ⟨hne, huS⟩)
          exact hu hueq
        · exact u.2.1 (Finset.mem_singleton.mp huz)
      · have hstep := hno ⟨u.1, u.2.1, fun hm => u.2.2 (Finset.mem_erase.mpr ⟨hu, hm⟩)⟩
          ⟨v.1, v.2.1, fun hm => v.2.2 (Finset.mem_erase.mpr ⟨hv, hm⟩)⟩ huv
        show (if h : u.1 = s then (⟨0, by omega⟩ : Fin (S'.card + 1))
            else g (f ⟨u.1, u.2.1, fun hm => u.2.2 (Finset.mem_erase.mpr ⟨h, hm⟩)⟩))
          = (if h : v.1 = s then (⟨0, by omega⟩ : Fin (S'.card + 1))
            else g (f ⟨v.1, v.2.1, fun hm => v.2.2 (Finset.mem_erase.mpr ⟨h, hm⟩)⟩))
        rw [dif_neg hu, dif_neg hv, hstep]
  by_cases hTc : IsConnectedSet G (S' ∪ {z})
  · exact s4_kge3_Tconn G hConn z hrest hdz hn1 hn2 hLs S' hzS' hS'3 f' hf' hno' hTc
  · exact hrec S' hzS' hS'3 hS'lt f' hf' hno' hTc

/-! ### 4. `|S| = 3`: every vertex of `S` has a fibre neighbour -/

/-- For `|S| = 3` every `s ∈ S` has a neighbour outside `T = S ∪ {z}` (otherwise
`N(s) ⊆ T ∖ {s}` has at most `3` elements, contradicting `4 ≤ deg s`). -/
theorem s4_tdisc_card3_fiber_nbr (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS3 : S.card = 3)
    {s : V} (hsS : s ∈ S) :
    ∃ w : V, w ≠ z ∧ w ∉ S ∧ G.Adj s w := by
  classical
  by_contra hc
  push_neg at hc
  have hsz : s ≠ z := fun h => hzS (h ▸ hsS)
  have hsub : G.neighborFinset s ⊆ S ∪ {z} := by
    intro w hw
    have hadj : G.Adj s w := (G.mem_neighborFinset s w).mp hw
    by_cases hwz : w = z
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hwz)
    · by_cases hwS : w ∈ S
      · exact Finset.mem_union_left _ hwS
      · exact absurd hadj (hc w hwz hwS)
  have hTcard : (S ∪ {z} : Finset V).card = 4 := by
    have hdisj : Disjoint S ({z} : Finset V) :=
      Finset.disjoint_left.mpr (fun x hx hxz => hzS (Finset.mem_singleton.mp hxz ▸ hx))
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, hS3]
  have hdeg : 4 ≤ (G.neighborFinset s).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest s hsz
  have heq : G.neighborFinset s = S ∪ {z} :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hTcard]; exact hdeg)
  have hsT : s ∈ S ∪ {z} := Finset.mem_union_left _ hsS
  have hmem : s ∈ G.neighborFinset s := heq ▸ hsT
  exact G.loopless.irrefl s ((G.mem_neighborFinset s s).mp hmem)

/-! ### 5. The socket reduces to its *core* -/

/-- **`hTdisc` socket reduced to the core**: if the `T`-disconnected socket holds for every
instance in which **every `s ∈ S` has a fibre neighbour**, then it holds for all instances.

Proof: strong induction on `S.card`.  `|S| = 3` is core by `s4_tdisc_card3_fiber_nbr`;
for `|S| ≥ 4` either some `s ∈ S` has all neighbours inside `T` and
`s4_tdisc_drop_internal` drops it (recursion on `|S| - 1`, or `s4_kge3_Tconn` when the
reduced `T'` is connected), or all members of `S` have fibre neighbours and we apply
`hcore`. -/
theorem s4_tdisc_socket_of_core (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 16)
    (hLs : Ls G < 8)
    (hcore : ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      (∀ s ∈ S, ∃ w : V, w ≠ z ∧ w ∉ S ∧ G.Adj s w) →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → IsTraceable G) :
    ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → IsTraceable G := by
  classical
  have main : ∀ k : ℕ, ∀ (S : Finset V), S.card = k → z ∉ S → 3 ≤ S.card →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → IsTraceable G := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro S hSk hzS hS3 f hf hno hTdisc
      by_cases hcard3 : S.card = 3
      · have hfib : ∀ s ∈ S, ∃ w : V, w ≠ z ∧ w ∉ S ∧ G.Adj s w := fun s hs =>
          s4_tdisc_card3_fiber_nbr G z hrest S hzS hcard3 hs
        exact hcore S hzS hS3 hfib f hf hno hTdisc
      · have hS4 : 4 ≤ S.card := by omega
        by_cases hint : ∃ s ∈ S, ∀ w : V, G.Adj s w → w ∈ S ∪ {z}
        · obtain ⟨s, hsS, hNs⟩ := hint
          refine s4_tdisc_drop_internal G hConn z hrest hdz hn1 hn2 hLs S hzS hS4 f hf hno
            s hsS hNs ?_
          intro S' hzS' hS'3 hlt f' hf' hno' hTdisc'
          exact ih S'.card (by omega) S' rfl hzS' hS'3 f' hf' hno' hTdisc'
        · have hfib : ∀ s ∈ S, ∃ w : V, w ≠ z ∧ w ∉ S ∧ G.Adj s w := by
            intro s hs
            by_contra hc
            apply hint
            refine ⟨s, hs, ?_⟩
            intro w hw
            by_cases hwz : w = z
            · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hwz)
            · by_cases hwS : w ∈ S
              · exact Finset.mem_union_left _ hwS
              · exact absurd ⟨w, hwz, hwS, hw⟩ hc
          exact hcore S hzS hS3 hfib f hf hno hTdisc
  intro S hzS hS3 f hf hno hTdisc
  exact main S.card S rfl hzS hS3 f hf hno hTdisc

/-! ### 6. Structural: singleton fibres at `|S| = 3` are adjacent to all of `T` -/

/-- **Singleton fibre at `|S| = 3`**: if `F_i = {w}` then `w` is adjacent to **every** vertex
of `T = S ∪ {z}` (because `N(w) ⊆ T`, `|T| = 4` and `deg w ≥ 4`). -/
theorem s4_tdisc_singleton_univ (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (i : Fin (S.card + 1)) (w : V)
    (hF : delZ_s4_cutFiber z S f i = {w}) (hS3 : S.card = 3) :
    ∀ t ∈ S ∪ {z}, G.Adj w t := by
  classical
  have hwF : w ∈ delZ_s4_cutFiber z S f i := by rw [hF]; exact Finset.mem_singleton_self w
  have hwz : w ≠ z := fun h => delZ_s4_cutFiber_not_mem_z z S f i (h ▸ hwF)
  have hNsub : G.neighborFinset w ⊆ S ∪ {z} := by
    intro u hu
    have hadj : G.Adj w u := (G.mem_neighborFinset w u).mp hu
    rcases delZ_s4_cutFiber_closed G z S f hno i w hwF u hadj with h | h | h
    · rw [hF] at h
      exact absurd (Finset.mem_singleton.mp h)
        (fun hwu => G.loopless.irrefl w (hwu ▸ hadj))
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr h)
  have hTcard : (S ∪ {z} : Finset V).card = 4 := by
    have hdisj : Disjoint S ({z} : Finset V) :=
      Finset.disjoint_left.mpr (fun x hx hxz => hzS (Finset.mem_singleton.mp hxz ▸ hx))
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, hS3]
  have hdeg : 4 ≤ (G.neighborFinset w).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest w hwz
  have heq : G.neighborFinset w = S ∪ {z} :=
    Finset.eq_of_subset_of_card_le hNsub (by rw [hTcard]; exact hdeg)
  intro t ht
  have hmem : t ∈ G.neighborFinset w := heq ▸ ht
  exact (G.mem_neighborFinset w t).mp hmem

/-! ### 7. Checks -/

#check @WOWII190.s4_connected_surplus_contra
#check @WOWII190.s4_kge3_Tconn
#check @WOWII190.s4_tdisc_drop_internal
#check @WOWII190.s4_tdisc_card3_fiber_nbr
#check @WOWII190.s4_tdisc_socket_of_core
#check @WOWII190.s4_tdisc_singleton_univ

#print axioms WOWII190.s4_connected_surplus_contra
#print axioms WOWII190.s4_kge3_Tconn
#print axioms WOWII190.s4_tdisc_drop_internal
#print axioms WOWII190.s4_tdisc_card3_fiber_nbr
#print axioms WOWII190.s4_tdisc_socket_of_core
#print axioms WOWII190.s4_tdisc_singleton_univ

end WOWII190
