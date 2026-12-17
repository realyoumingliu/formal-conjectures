import WOWII190.R38_S4_KCells20

/-!
# `R38_S4_KCells21.lean` — `s = 4`, `k >= 3`, `hTdisc`: the bridging-fibre lemma (session 4)

This file formalizes the **bridging-fibre lemma** announced in `STATUS_S4_KCells.md`
(Milestone 19, section 6), together with the two corollaries that turn it into a usable
target shape.

## Main results

1. `s4w21_walk_support_connected` — the vertex set `q.support.toFinset` of any walk is a
   connected set (`IsConnectedSet G q.support.toFinset`).
2. `s4w21_bridging_fibre_of_not_reach` — **bridging-fibre lemma (general form)**: for any
   two `T`-vertices `a0, b0` (`T = S ∪ {z}`) that are **not reachable inside `T`**
   (`¬ ReachIn G T a0 b0`), if `G` is connected then there is a fibre
   `F_i = delZ_s4_cutFiber z S f i` and vertices `a, b, x, y` and a walk
   `q : G.Walk x y` such that
   * `a, b ∈ T`, `¬ ReachIn G T a b`,
   * `a ~ x`, `b ~ y`,
   * `x, y ∈ F_i` and **the whole support of `q` lies in `F_i`**
   (so `x` and `y` are connected *inside the fibre*).
3. `s4w21_bridging_fibre_path` / `s4w21_bridging_fibre` — the same with the non-reachable
   pair extracted from `¬ IsConnectedSet G (S ∪ {z})`; the second one is the set-valued
   form stated in Milestone 19.
4. `s4w21_bridge_set_connected` — the *bridge set*
   `D = insert a (insert b q.support.toFinset)` is connected whenever `a ~ x`, `b ~ y`.
5. `s4w21_bridge_set_subset` — `D ⊆ T ∪ F_i` (so `|D| ≤ |T| + |F_i|`).
6. `s4w21_hstar3_of_bridge_surplus` — **reduction of `hstar3`**: if every socket instance
   admits a bridging fibre whose bridge set is a *connected surplus-8 set*
   (`|D| + 8 ≤ |N[D]|`), then the `hstar3` binder of `s4w18_socket_of_hstar3` holds
   (via `s4w19_hstar3_of_surplus`).

## Proof of the bridging-fibre lemma (no `ReachIn` bookkeeping inside the walk)

Let `A = {x ∈ T | ReachIn G T a0 x}` and `B = T \ A`.  Then `a0 ∈ A`, `b0 ∈ B`, `B ⊆ T`
and there is **no edge between `A` and `B`**: an edge `x ~ y` with `x ∈ A`, `y ∈ B` would
give `ReachIn G T a0 y` via `rIn_step` + `rIn_trans`, contradicting `y ∉ A`.

Take a walk `p : G.Walk u v` of **minimal length** `n` with `u ∈ A`, `v ∈ B`
(`Nat.find` on the set of such lengths; nonempty by connectivity).  Minimality forces
every interior vertex `p.getVert j` (`1 ≤ j < n`) out of `T`:
* if `p.getVert j ∈ B`, then `p.take j` is a walk of length `j < n` from `u ∈ A` to
  `p.getVert j ∈ B`;
* if `p.getVert j ∈ A`, then `p.drop j` is a walk of length `n - j < n` from
  `p.getVert j ∈ A` to `v ∈ B`.

Since `T = A ∪ B`, this gives `p.getVert j ∉ T` for `1 ≤ j < n`.  Also `n ≥ 2`: `n = 0`
would force `u = v`, and `n = 1` would give an edge `u ~ v` between `A` and `B`.

Now `x := p.getVert 1 ∉ T` lies in some fibre `F_i` (`i = f ⟨x, _⟩`).  By induction on `j`
and fibre closure (`delZ_s4_cutFiber_closed`), every `p.getVert j` with `1 ≤ j ≤ n - 1`
lies in `F_i` (it is adjacent to `p.getVert (j-1)` and cannot be in `S` or equal to `z`).
The sub-walk `(p.drop 1).take (n - 2)` goes from `x` to `p.getVert (n - 1)` and has its
whole support in `F_i` (via `Walk.support_take` + `Walk.drop_getVert`).  Finally
`u ~ x` and `v ~ p.getVert (n - 1)` and `¬ ReachIn G T u v` (as `u ∈ A`, `v ∈ B`).

No `sorry`, no `native_decide`, no new axioms.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 0. A list helper -/

private lemma s4w21_mem_of_mem_take : ∀ {l : List V} {n : ℕ} {w : V},
    w ∈ l.take n → w ∈ l
  | [], _, _, hw => by simp at hw
  | _ :: _, 0, _, hw => by simp at hw
  | a :: l, n + 1, w, hw => by
      simp only [List.take_succ_cons, List.mem_cons] at hw ⊢
      rcases hw with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (s4w21_mem_of_mem_take h)

/-! ### 1. Walk supports are connected -/

/-- **The vertex set of a walk is connected**: `IsConnectedSet G q.support.toFinset`. -/
theorem s4w21_walk_support_connected (G : SimpleGraph V) {x y : V} (q : G.Walk x y) :
    IsConnectedSet G q.support.toFinset := by
  classical
  refine ⟨⟨x, List.mem_toFinset.mpr (Walk.start_mem_support q)⟩, ?_⟩
  intro u hu v hv
  rw [List.mem_toFinset] at hu hv
  obtain ⟨j, rfl, hj⟩ := (Walk.mem_support_iff_exists_getVert).mp hu
  obtain ⟨k, rfl, hk⟩ := (Walk.mem_support_iff_exists_getVert).mp hv
  have hreach : ∀ t : ℕ, t ≤ q.length →
      ReachIn G q.support.toFinset x (q.getVert t) := by
    intro t ht
    refine ⟨q.take t, ?_⟩
    intro w hw
    rw [Walk.support_take] at hw
    exact List.mem_toFinset.mpr (s4w21_mem_of_mem_take hw)
  exact rIn_trans G _ (rIn_symm G _ (hreach j hj)) (hreach k hk)

/-! ### 2. The bridging-fibre lemma -/

/-- **Bridging-fibre lemma (general form)**: if two `T`-vertices `a0, b0`
(`T = S ∪ {z}`) are not reachable from each other inside `T`, then some fibre `F_i`
carries a walk `q : G.Walk x y` inside `F_i` whose endpoints `x, y` are attached to two
`T`-vertices `a, b` that are themselves non-reachable inside `T`. -/
theorem s4w21_bridging_fibre_of_not_reach (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (a0 b0 : V) (ha0T : a0 ∈ S ∪ {z}) (hb0T : b0 ∈ S ∪ {z})
    (hna : ¬ ReachIn G (S ∪ {z}) a0 b0) :
    ∃ (i : Fin (S.card + 1)) (a b x y : V) (q : G.Walk x y),
      a ∈ S ∪ {z} ∧ b ∈ S ∪ {z} ∧ ¬ ReachIn G (S ∪ {z}) a b ∧
      G.Adj a x ∧ G.Adj b y ∧
      x ∈ delZ_s4_cutFiber z S f i ∧ y ∈ delZ_s4_cutFiber z S f i ∧
      ∀ w ∈ q.support, w ∈ delZ_s4_cutFiber z S f i := by
  classical
  set T : Finset V := S ∪ {z} with hT
  -- `A` = reachable-within-`T` set of `a0`, `B = T \ A`
  set A : Finset V := T.filter (fun x => ReachIn G T a0 x) with hA
  set B : Finset V := T \ A with hB
  have ha0A : a0 ∈ A := Finset.mem_filter.mpr ⟨ha0T, rIn_refl G T ha0T⟩
  have hb0B : b0 ∈ B := by
    refine Finset.mem_sdiff.mpr ⟨hb0T, fun h => hna ?_⟩
    exact (Finset.mem_filter.mp h).2
  -- no edge between `A` and `B`
  have hAB : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y := by
    intro x hxA y hyB hadj
    have hxT : x ∈ T := (Finset.mem_filter.mp hxA).1
    have hyT : y ∈ T := (Finset.mem_sdiff.mp hyB).1
    refine (Finset.mem_sdiff.mp hyB).2 ?_
    exact Finset.mem_filter.mpr
      ⟨hyT, rIn_trans G T (Finset.mem_filter.mp hxA).2 (rIn_step G T hxT hyT hadj)⟩
  -- minimal walk from `A` to `B`
  let P : ℕ → Prop := fun n => ∃ u ∈ A, ∃ v ∈ B, ∃ p : G.Walk u v, p.length = n
  have hPex : ∃ n, P n := by
    obtain ⟨p⟩ := hConn a0 b0
    exact ⟨p.length, a0, ha0A, b0, hb0B, p, rfl⟩
  have hmin : ∀ m < Nat.find hPex, ¬ P m := fun m hm => Nat.find_min hPex hm
  set n : ℕ := Nat.find hPex with hn
  obtain ⟨u, huA, v, hvB, p, hp_len⟩ := Nat.find_spec hPex
  have hp_len' : p.length = n := hp_len.trans hn.symm
  have huT : u ∈ T := (Finset.mem_filter.mp huA).1
  have hvT : v ∈ T := (Finset.mem_sdiff.mp hvB).1
  have hunv : u ≠ v := by
    intro huv
    exact (Finset.mem_sdiff.mp hvB).2 (huv ▸ huA)
  -- every interior vertex of `p` is outside `T`
  have hnotT : ∀ j, 1 ≤ j → j < n → p.getVert j ∉ T := by
    intro j hj1 hjn hjT
    by_cases hjA : p.getVert j ∈ A
    · -- suffix `p.drop j` is a shorter `A → B` walk
      have hlen : (p.drop j).length = n - j := by
        rw [Walk.drop_length, hp_len]
      exact hmin (n - j) (by omega) ⟨p.getVert j, hjA, v, hvB, p.drop j, hlen⟩
    · -- prefix `p.take j` is a shorter `A → B` walk
      have hlen : (p.take j).length = j := by
        rw [Walk.take_length, Nat.min_eq_left (by omega)]
      exact hmin j hjn
        ⟨u, huA, p.getVert j, Finset.mem_sdiff.mpr ⟨hjT, hjA⟩, p.take j, hlen⟩
  -- `n ≥ 2`
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hcases : n = 0 ∨ n = 1 := by omega
    rcases hcases with h0 | h1
    · have hv : p.getVert 0 = v := by
        have h := Walk.getVert_length p
        rw [hp_len', h0] at h
        exact h
      rw [Walk.getVert_zero] at hv
      exact hunv hv
    · have hadj : G.Adj (p.getVert 0) (p.getVert 1) := by
        have h := Walk.adj_getVert_succ p (i := 0) (by omega : 0 < p.length)
        simpa using h
      have hv : p.getVert 1 = v := by
        have h := Walk.getVert_length p
        rw [hp_len', h1] at h
        exact h
      rw [Walk.getVert_zero, hv] at hadj
      exact hAB u huA v hvB hadj
  -- the fibre of `x1 = p.getVert 1`
  set x1 : V := p.getVert 1 with hx1def
  have hx1notT : x1 ∉ T := hnotT 1 le_rfl (by omega)
  have hx1split : x1 ≠ z ∧ x1 ∉ S := by
    have h := hx1notT
    rw [hT] at h
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at h
    exact ⟨h.2, h.1⟩
  set i : Fin (S.card + 1) := f ⟨x1, hx1split.1, hx1split.2⟩ with hidef
  have hx1F : x1 ∈ delZ_s4_cutFiber z S f i :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ x1, ⟨hx1split.1, hx1split.2⟩, rfl⟩
  -- all interior vertices lie in the fibre `i`
  have hfib_mem : ∀ j, 1 ≤ j → j ≤ n - 1 → p.getVert j ∈ delZ_s4_cutFiber z S f i := by
    intro j
    induction j with
    | zero => intro h1; omega
    | succ j' ih =>
      intro hj1 hjle
      rcases Nat.eq_zero_or_pos j' with h0 | hpos
      · subst h0
        exact hx1F
      · have hadj : G.Adj (p.getVert j') (p.getVert (j' + 1)) :=
          Walk.adj_getVert_succ p (i := j') (by omega : j' < p.length)
        have hmem : p.getVert j' ∈ delZ_s4_cutFiber z S f i := ih (by omega) (by omega)
        have hnot : p.getVert (j' + 1) ∉ T := hnotT (j' + 1) (by omega) (by omega)
        rcases delZ_s4_cutFiber_closed G z S f hno i (p.getVert j') hmem
            (p.getVert (j' + 1)) hadj with h | h | h
        · exact h
        · exact absurd (Finset.mem_union_left _ h) hnot
        · exact absurd (Finset.mem_union_right _ (Finset.mem_singleton.mpr h)) hnot
  -- the two bridging edges
  have hux1 : G.Adj u x1 := by
    have hadj : G.Adj (p.getVert 0) (p.getVert (0 + 1)) :=
      Walk.adj_getVert_succ p (i := 0) (by omega : 0 < p.length)
    rw [Walk.getVert_zero] at hadj
    simpa [hx1def] using hadj
  have hyadj : G.Adj v (p.getVert (n - 1)) := by
    have hadj : G.Adj (p.getVert (n - 1)) (p.getVert (n - 1 + 1)) :=
      Walk.adj_getVert_succ p (i := n - 1) (by omega : n - 1 < p.length)
    have hlast : p.getVert (n - 1 + 1) = v := by
      have hsub : n - 1 + 1 = p.length := by omega
      rw [hsub, Walk.getVert_length]
    rw [hlast] at hadj
    exact hadj.symm
  -- the sub-walk inside the fibre
  have hend : (p.drop 1).getVert (n - 2) = p.getVert (n - 1) := by
    rw [Walk.drop_getVert]
    have h1' : 1 + (n - 2) = n - 1 := by omega
    rw [h1']
  have hqstart : p.getVert 1 = x1 := rfl
  refine ⟨i, u, v, x1, p.getVert (n - 1),
    ((p.drop 1).take (n - 2)).copy hqstart hend, ?_, ?_, ?_, hux1, hyadj,
    hx1F, hfib_mem (n - 1) (by omega) (by omega), ?_⟩
  · rw [hT]; exact huT
  · rw [hT]; exact hvT
  · intro hreach
    exact (Finset.mem_sdiff.mp hvB).2
      (Finset.mem_filter.mpr ⟨hvT, rIn_trans G T (Finset.mem_filter.mp huA).2 hreach⟩)
  · -- support of `(p.drop 1).take (n - 2)` lies in the fibre
    intro w hw
    rw [Walk.support_copy] at hw
    obtain ⟨j, hj, hjle⟩ := (Walk.mem_support_iff_exists_getVert).mp hw
    have hqlen : ((p.drop 1).take (n - 2)).length = n - 2 := by
      rw [Walk.take_length, Walk.drop_length, hp_len]; omega
    have hjle' : j ≤ n - 2 := by omega
    have hmin' : (n - 2) ⊓ j = j := Nat.min_eq_right hjle'
    have hw' : w = p.getVert (1 + j) := by
      rw [← hj, Walk.take_getVert, Walk.drop_getVert, hmin']
    rw [hw']
    exact hfib_mem (1 + j) (by omega) (by omega)

/-- **Bridging-fibre lemma (path form)**: `T = S ∪ {z}` disconnected + `G` connected gives a
single fibre `F_i` containing an `x–y` walk `q` with `a ~ x`, `b ~ y` for two `T`-vertices
`a, b` that are non-reachable inside `T`. -/
theorem s4w21_bridging_fibre_path (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hTdisc : ¬ IsConnectedSet G (S ∪ {z})) :
    ∃ (i : Fin (S.card + 1)) (a b x y : V) (q : G.Walk x y),
      a ∈ S ∪ {z} ∧ b ∈ S ∪ {z} ∧ ¬ ReachIn G (S ∪ {z}) a b ∧
      G.Adj a x ∧ G.Adj b y ∧
      x ∈ delZ_s4_cutFiber z S f i ∧ y ∈ delZ_s4_cutFiber z S f i ∧
      ∀ w ∈ q.support, w ∈ delZ_s4_cutFiber z S f i := by
  classical
  set T : Finset V := S ∪ {z} with hT
  have hTne : T.Nonempty :=
    ⟨z, by rw [hT]; exact Finset.mem_union_right _ (Finset.mem_singleton_self z)⟩
  have hex : ∃ a0 ∈ T, ∃ b0 ∈ T, ¬ ReachIn G T a0 b0 := by
    by_contra hc
    push_neg at hc
    exact hTdisc ⟨hTne, fun u hu v hv => hc u hu v hv⟩
  obtain ⟨a0, ha0T, b0, hb0T, hna0b0⟩ := hex
  exact s4w21_bridging_fibre_of_not_reach G hConn z S hzS f hno a0 b0 ha0T hb0T hna0b0

/-- **Bridging-fibre lemma (set-valued form)**: `T = S ∪ {z}` disconnected + `G` connected
gives a fibre `F_i` touching two `T`-vertices `a, b` that are non-reachable inside `T`. -/
theorem s4w21_bridging_fibre (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hTdisc : ¬ IsConnectedSet G (S ∪ {z})) :
    ∃ i : Fin (S.card + 1), ∃ a b : V,
      a ∈ S ∪ {z} ∧ b ∈ S ∪ {z} ∧ ¬ ReachIn G (S ∪ {z}) a b ∧
      (∃ x ∈ delZ_s4_cutFiber z S f i, G.Adj a x) ∧
      (∃ y ∈ delZ_s4_cutFiber z S f i, G.Adj b y) := by
  obtain ⟨i, a, b, x, y, q, haT, hbT, hnreach, hax, hby, hxF, hyF, hq⟩ :=
    s4w21_bridging_fibre_path G hConn z S hzS f hno hTdisc
  exact ⟨i, a, b, haT, hbT, hnreach, ⟨x, hxF, hax⟩, ⟨y, hyF, hby⟩⟩

/-! ### 3. The bridge set `D = {a, b} ∪ support(q)` -/

/-- **The bridge set is connected**: if `q : G.Walk x y` and `a ~ x`, `b ~ y`, then
`insert a (insert b q.support.toFinset)` is connected. -/
theorem s4w21_bridge_set_connected (G : SimpleGraph V) {x y a b : V} (q : G.Walk x y)
    (hax : G.Adj a x) (hby : G.Adj b y) :
    IsConnectedSet G (insert a (insert b q.support.toFinset)) := by
  classical
  have hS : IsConnectedSet G q.support.toFinset := s4w21_walk_support_connected G q
  have hy : y ∈ q.support.toFinset := List.mem_toFinset.mpr (Walk.end_mem_support q)
  have h1 : IsConnectedSet G (insert b q.support.toFinset) :=
    isConnectedSet_insert_of_adj G hS hy hby
  have hx : x ∈ insert b q.support.toFinset :=
    Finset.mem_insert_of_mem (List.mem_toFinset.mpr (Walk.start_mem_support q))
  exact isConnectedSet_insert_of_adj G h1 hx hax

/-- **The bridge set lies in `T ∪ F_i`**: `{a, b} ∪ support(q) ⊆ (S ∪ {z}) ∪ F_i`. -/
theorem s4w21_bridge_set_subset (G : SimpleGraph V) (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (i : Fin k)
    {a b x y : V} (q : G.Walk x y)
    (ha : a ∈ S ∪ {z}) (hb : b ∈ S ∪ {z})
    (hq : ∀ w ∈ q.support, w ∈ delZ_s4_cutFiber z S f i) :
    insert a (insert b q.support.toFinset) ⊆ S ∪ {z} ∪ delZ_s4_cutFiber z S f i := by
  intro w hw
  simp only [Finset.mem_insert, List.mem_toFinset] at hw
  rw [Finset.mem_union]
  rcases hw with rfl | rfl | hw
  · exact Or.inl ha
  · exact Or.inl hb
  · exact Or.inr (hq w hw)

/-! ### 4. `hstar3` from bridging fibres with a surplus-8 bridge set -/

/-- **`hstar3` from bridging surplus-8 sets**: if every socket instance (with `n != 11`)
admits a bridging fibre whose bridge set `D = {a, b} ∪ support(q)` satisfies
`|D| + 8 ≤ |N[D]|`, then the `hstar3` binder of `s4w18_socket_of_hstar3` holds
(via `s4w19_hstar3_of_surplus`). -/
theorem s4w21_hstar3_of_bridge_surplus (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hLs : Ls G < 8) (hn1 : 11 ≤ Fintype.card V)
    (hbr : ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      (∀ s ∈ S, ∃ w : V, w ≠ z ∧ w ∉ S ∧ G.Adj s w) →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V ≠ 11 →
      ∃ (i : Fin (S.card + 1)) (a b x y : V) (q : G.Walk x y),
        a ∈ S ∪ {z} ∧ b ∈ S ∪ {z} ∧ ¬ ReachIn G (S ∪ {z}) a b ∧
        G.Adj a x ∧ G.Adj b y ∧
        x ∈ delZ_s4_cutFiber z S f i ∧ y ∈ delZ_s4_cutFiber z S f i ∧
        (∀ w ∈ q.support, w ∈ delZ_s4_cutFiber z S f i) ∧
        (insert a (insert b q.support.toFinset)).card + 8
          ≤ ((insert a (insert b q.support.toFinset)).biUnion
              (fun v => closedN G v)).card) :
    ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      (∀ s ∈ S, ∃ w : V, w ≠ z ∧ w ∉ S ∧ G.Adj s w) →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V ≠ 11 →
      ∃ (u v w : V), G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
        11 ≤ ((insert u (insert v ({w} : Finset V))).biUnion
          (fun x => closedN G x)).card := by
  refine s4w19_hstar3_of_surplus G hConn z hLs hn1 ?_
  intro S hzS hS3 hfib f hf hno hTdisc h11
  obtain ⟨i, a, b, x, y, q, ha, hb, hna, hax, hby, hxF, hyF, hq, hsurp⟩ :=
    hbr S hzS hS3 hfib f hf hno hTdisc h11
  exact ⟨insert a (insert b q.support.toFinset),
    s4w21_bridge_set_connected G q hax hby, hsurp⟩

#check @WOWII190.s4w21_walk_support_connected
#check @WOWII190.s4w21_bridging_fibre_of_not_reach
#check @WOWII190.s4w21_bridging_fibre_path
#check @WOWII190.s4w21_bridging_fibre
#check @WOWII190.s4w21_bridge_set_connected
#check @WOWII190.s4w21_bridge_set_subset
#check @WOWII190.s4w21_hstar3_of_bridge_surplus

#print axioms WOWII190.s4w21_walk_support_connected
#print axioms WOWII190.s4w21_bridging_fibre_of_not_reach
#print axioms WOWII190.s4w21_bridging_fibre_path
#print axioms WOWII190.s4w21_bridging_fibre
#print axioms WOWII190.s4w21_bridge_set_connected
#print axioms WOWII190.s4w21_bridge_set_subset
#print axioms WOWII190.s4w21_hstar3_of_bridge_surplus

end WOWII190
