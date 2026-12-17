import WOWII190.S3_CutVertex_Case3
import WOWII190.ChvatalErdos_Main

/-!
# `S3_CutVertex_Case3_Path.lean` — Case 3 `|L(T)| = 2` branch (0 sorry / 0 axiom)

When the Step-1 spanning tree `T` of `G[C]` has exactly two leaves, `T` is a Hamiltonian
path `P : PathVec G (m - 1)` of `C` (`m = C.card ≥ 4`) with `x` internal (`x = P.f j`,
`2 ≤ j < m - 1`).  This file closes the path subcases.

Landed so far (all 0-sorry):

1. `case3_shortcut_singleton` — **Shortcut**: if every vertex of `C \ N(u)` is `x` itself or
   adjacent to `x`, then `E = {x}` is a connected dominating set (`|E| = 1 ≤ m - 3`), so
   `CompCDS G C u`.
2. `sub3a_tree` — the **3a tree**: remove edge `(P.f 0, P.f 1)` and add `(P.f 0, P.f i)`
   (where `i` is a second neighbour of `P.f 0`, `2 ≤ i.1 < m - 1`); leaves become exactly
   `{P.f 0, P.f 1, P.f (m - 1)}`.
3. `sub3a_tree_verts` — `sub3a_tree` spans `C`.

TODO (next pass, no `sorry` shipped): `sub3a_tree_isTree` (connected + acyclic), the three
leaf-degree lemmas, and the `case3_path_sub3a` assembly (via `internal_cds_of_tree`).
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Shortcut**: if `C \ N(u) ⊆ {x} ∪ N(x)`, then `{x}` alone is a CDS of `C` for `u`. -/
lemma case3_shortcut_singleton {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : Finset V) (u x : V) (hCcard : 4 ≤ C.card) (huC : u ∉ C)
    (hux : G.Adj u x) (hxC : x ∈ C)
    (hcover : ∀ v ∈ C, v ∉ G.neighborFinset u → v = x ∨ G.Adj x v) :
    CompCDS G C u := by
  let E : Finset V := {x}
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hzx : z = x := by simpa [E] using hz
    rw [hzx]; exact hxC
  · simp [E]; omega
  · have hsing : IsConnectedSet G ({x} : Finset V) := by
      refine ⟨⟨x, by simp⟩, ?_⟩
      intro a ha b hb
      have ha' : a = x := by simpa using ha
      have hb' : b = x := by simpa using hb
      rw [ha', hb']
      exact rIn_refl G ({x} : Finset V) (by simp)
    exact isConnectedSet_insert_of_adj G hsing (by simp [E]) hux
  · intro v hvC
    by_cases hvN : v ∈ G.neighborFinset u
    · refine ⟨u, by simp [E], ?_⟩
      dsimp [closedN]
      exact Finset.mem_insert_of_mem
        ((G.mem_neighborFinset v u).mpr ((G.mem_neighborFinset u v).mp hvN).symm)
    · rcases hcover v hvC hvN with h | hxv
      · subst v
        refine ⟨x, by simp [E], ?_⟩
        dsimp [closedN]
        exact Finset.mem_insert_self x (G.neighborFinset x)
      · refine ⟨x, by simp [E], ?_⟩
        dsimp [closedN]
        exact Finset.mem_insert_of_mem ((G.mem_neighborFinset v x).mpr hxv.symm)

/-- Single-vertex edgeless subgraph at `v`. -/
@[simp] noncomputable def pathFromBase (G : SimpleGraph V) (v : V) : Subgraph G where
  verts := ({v} : Set V)
  Adj := fun _ _ => False
  adj_sub := by intro a b h; cases h
  edge_vert := by intro a b h; cases h
  symm := ⟨by intro a b h; cases h⟩

/-! ## 3a via `addStarSub` (no hand-proven acyclicity) -/

noncomputable section

/-- Build the path segment `P.f s … P.f (s + n)` together with a proof that its
last vertex is present.  Single structural recursion on `n` (no `mutual`). -/
def pathFromWithMem {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (P : PathVec G (m - 1)) (s : ℕ) : ∀ n : ℕ, ∀ (h : s + n < (m - 1) + 1),
      Σ' T : Subgraph G, P.f ⟨s + n, h⟩ ∈ T.verts
  | 0, h =>
      ⟨pathFromBase G (P.f ⟨s, h⟩), by simp⟩
  | n + 1, h =>
      let prev := pathFromWithMem P s n (by omega)
      let Tn : Subgraph G := prev.1
      have hn : P.f ⟨s + n, by omega⟩ ∈ Tn.verts := prev.2
      let T : Subgraph G := addStarSub Tn (P.f ⟨s + n, by omega⟩) hn
        ({P.f ⟨s + n + 1, by omega⟩} : Finset V)
        (fun w hw => by
          rw [Finset.mem_singleton.mp hw]
          have h' := P.adj ⟨s + n, by omega⟩
          convert h' using 2 <;> exact Fin.ext (by simp))
      ⟨T, by
        dsimp only [T, addStarSub]
        exact Or.inr (by
          rw [Finset.mem_coe, Finset.mem_singleton]
          exact congrArg P.f (Fin.ext (by simp only [Fin.val_mk]; omega)))⟩

/-- The path segment graph. -/
def pathFrom {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (P : PathVec G (m - 1)) (s n : ℕ) (h : s + n < (m - 1) + 1) : Subgraph G :=
  (pathFromWithMem P s n h).1

/-- The last vertex of `pathFrom` is always present. -/
def pathFrom_end_mem {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (P : PathVec G (m - 1)) (s n : ℕ) (h : s + n < (m - 1) + 1) :
    P.f ⟨s + n, h⟩ ∈ (pathFrom P s n h).verts :=
  (pathFromWithMem P s n h).2

/-- `pathFrom` singleton base case. -/
@[simp] theorem pathFrom_zero {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (P : PathVec G (m - 1)) (s : ℕ) (h : s + 0 < (m - 1) + 1) :
    pathFrom P s 0 h = pathFromBase G (P.f ⟨s, h⟩) := rfl

/-- `pathFrom` step case. -/
@[simp] theorem pathFrom_succ {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (P : PathVec G (m - 1)) (s n : ℕ) (h : s + (n + 1) < (m - 1) + 1) :
    pathFrom P s (n + 1) h = addStarSub (pathFrom P s n (by omega))
      (P.f ⟨s + n, by omega⟩) (pathFrom_end_mem P s n (by omega))
      ({P.f ⟨s + n + 1, by omega⟩} : Finset V)
      (fun w hw => by
        rw [Finset.mem_singleton.mp hw]
        have h' := P.adj ⟨s + n, by omega⟩
        convert h' using 2 <;> exact Fin.ext (by simp)) := rfl

end

/-- Converse of `pathFrom_verts_mem`: every `P.f k` with `s ≤ k.1 ≤ s + n` lies in `pathFrom`. -/
lemma pathFrom_verts_contains {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (P : PathVec G (m - 1)) (s n : ℕ) (h : s + n < (m - 1) + 1) {k : Fin ((m - 1) + 1)}
    (hks : s ≤ k.1) (hkn : k.1 ≤ s + n) :
    P.f k ∈ (pathFrom P s n h).verts := by
  induction n with
  | zero =>
      have hk : k = ⟨s, h⟩ := by
        apply Fin.ext
        change k.1 = s
        omega
      rw [hk]; simp [pathFrom_zero]
  | succ n ih =>
      by_cases hkn' : k.1 ≤ s + n
      · have hm := ih (by omega) hkn'
        simpa [pathFrom_succ, addStarSub] using
          Set.mem_union_left ({P.f ⟨s + n + 1, by omega⟩} : Set V) hm
      · have hk : k = ⟨s + n + 1, by omega⟩ := by
          apply Fin.ext
          change k.1 = s + n + 1
          omega
        rw [hk]
        simpa [pathFrom_succ, addStarSub] using
          (Set.mem_union_right (pathFrom P s n (by omega)).verts
            (by simp : P.f ⟨s + n + 1, by omega⟩ ∈ ({P.f ⟨s + n + 1, by omega⟩} : Set V)))

/-- The start vertex of `pathFrom` is always in its vertex set. -/
lemma pathFrom_start_mem {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (P : PathVec G (m - 1)) (s n : ℕ) (h : s + n < (m - 1) + 1) :
    P.f ⟨s, by omega⟩ ∈ (pathFrom P s n h).verts := by
  exact pathFrom_verts_contains P s n h (by simp) (by simp)

/-- Every vertex of `pathFrom` is some `P.f k` with `s ≤ k.1 ≤ s + n`. -/
lemma pathFrom_verts_mem {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (P : PathVec G (m - 1)) (s n : ℕ) (h : s + n < (m - 1) + 1) {v : V} :
    v ∈ (pathFrom P s n h).verts → ∃ k : Fin ((m - 1) + 1), s ≤ k.1 ∧ k.1 ≤ s + n ∧ P.f k = v := by
  induction n with
  | zero =>
      intro hv
      exact ⟨⟨s, by omega⟩, by simp, by simp, by simpa [pathFrom_zero] using hv.symm⟩
  | succ n ih =>
      intro hv
      have hv' : v = P.f ⟨s + n + 1, by omega⟩ ∨ v ∈ (pathFrom P s n (by omega)).verts := by
        simpa [pathFrom_succ, addStarSub] using hv
      rcases hv' with hvS | hv0
      · exact ⟨⟨s + n + 1, by omega⟩, by simp only [Fin.val_mk]; omega,
          by simp only [Fin.val_mk]; omega, hvS.symm⟩
      · rcases ih (by omega) hv0 with ⟨k, hk1, hk2, hk⟩
        exact ⟨k, hk1, by omega, hk⟩

/-- `pathFrom` is a tree (single vertex, or `addStarSub` of a smaller tree). -/
lemma pathFrom_isTree {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (P : PathVec G (m - 1)) (s n : ℕ) (h : s + n < (m - 1) + 1) :
    IsTree (pathFrom P s n h).coe := by
  induction n with
  | zero =>
      let T := pathFrom P s 0 h
      haveI : Nonempty T.verts := ⟨⟨P.f ⟨s, h⟩, by simpa [T, pathFrom_zero]⟩⟩
      refine ⟨?_, ?_⟩
      · refine SimpleGraph.Connected.mk ?_
        rintro ⟨u, hu⟩ ⟨v, hv⟩
        have hu' : u = P.f ⟨s, h⟩ := by simpa [T, pathFrom_zero] using hu
        have hv' : v = P.f ⟨s, h⟩ := by simpa [T, pathFrom_zero] using hv
        have e : (⟨u, hu⟩ : (pathFrom P s 0 h).verts) = ⟨v, hv⟩ := by
          apply Subtype.ext
          exact hu'.trans hv'.symm
        rw [show (⟨v, hv⟩ : (pathFrom P s 0 h).verts) = ⟨u, hu⟩ from e.symm]
      · intro ⟨v, hv⟩ p hp
        cases p with
        | nil => exact hp.not_of_nil
        | @cons _ _ _ hadj rest => cases hadj
  | succ n ih =>
      have hdisj : ∀ w ∈ ({P.f ⟨s + n + 1, by omega⟩} : Finset V), w ∉ (pathFrom P s n (by omega)).verts := by
        intro w hw hwT
        have hw' : w = P.f ⟨s + n + 1, by omega⟩ := Finset.mem_singleton.mp hw
        rw [hw'] at hwT
        rcases pathFrom_verts_mem P s n (by omega) hwT with ⟨k, hk1, hk2, hk⟩
        have hkne : k ≠ ⟨s + n + 1, by omega⟩ := by
          intro hke
          have : k.1 = s + n + 1 := congrArg Fin.val hke
          omega
        exact hkne (P.inj hk)
      have hadj : ∀ w ∈ ({P.f ⟨s + n + 1, by omega⟩} : Finset V), G.Adj (P.f ⟨s + n, by omega⟩) w := by
        intro w hw
        rw [Finset.mem_singleton.mp hw]
        have h' := P.adj ⟨s + n, by omega⟩
        convert h' using 2 <;> exact Fin.ext (by simp)
      have hstep := isTree_addStarSub G (pathFrom P s n (by omega)) (ih (by omega))
        (P.f ⟨s + n, by omega⟩) (pathFrom_end_mem P s n (by omega))
        ({P.f ⟨s + n + 1, by omega⟩} : Finset V) hdisj hadj
      simpa [pathFrom_zero, pathFrom_succ] using hstep

/-- The edge `(P.f t, P.f (t+1))` is present in `pathFrom` for `s ≤ t < s + n`. -/
lemma pathFrom_adj_succ {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (P : PathVec G (m - 1)) (s n t : ℕ) (h : s + n < (m - 1) + 1) (ht : s ≤ t) (htn : t < s + n) :
    (pathFrom P s n h).Adj (P.f ⟨t, by omega⟩) (P.f ⟨t + 1, by omega⟩) := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases htn' : t < s + n
      · have hadj := ih (by omega) htn'
        -- edge persists into the larger tree
        simpa [pathFrom_succ] using
          (show (addStarSub (pathFrom P s n (by omega)) (P.f ⟨s + n, by omega⟩)
            (pathFrom_end_mem P s n (by omega)) ({P.f ⟨s + n + 1, by omega⟩} : Finset V) _).Adj
            (P.f ⟨t, by omega⟩) (P.f ⟨t + 1, by omega⟩) from Or.inl hadj)
      · have ht_eq : t = s + n := by omega
        subst t
        -- edge added at this step: center = P.f (s+n), new vertex = P.f (s+n+1)
        simp [pathFrom_zero, pathFrom_succ]
        exact Or.inr (Or.inl ⟨rfl, by simp⟩)

/-- In `pathFrom` with `1 ≤ n`, the start vertex is a leaf (degree 1). -/
lemma pathFrom_start_degree {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (P : PathVec G (m - 1)) (s n : ℕ) (h : s + n < (m - 1) + 1) (hn : 1 ≤ n) :
    (pathFrom P s n h).degree (P.f ⟨s, by omega⟩) = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hn0 : n = 0
      · subst n
        -- pathFrom s 1 = addStarSub (single s) s {s+1}; center = P.f s
        have hc := addStarSub_degree_center G (pathFrom P s 0 (by omega))
          (P.f ⟨s, by omega⟩) (by simp [pathFrom_zero, pathFrom_succ]) ({P.f ⟨s + 1, by omega⟩} : Finset V)
          (by
            intro w hw hwT
            have hw' : w = P.f ⟨s + 1, by omega⟩ := Finset.mem_singleton.mp hw
            have heq : P.f ⟨s + 1, by omega⟩ = P.f ⟨s, by omega⟩ := by
              simpa [pathFrom_zero, hw'] using hwT
            have hfin : (⟨s + 1, by omega⟩ : Fin ((m - 1) + 1)) = ⟨s, by omega⟩ := P.inj heq
            have : s + 1 = s := congrArg Fin.val hfin
            omega)
          (fun w hw => by rw [Finset.mem_singleton.mp hw]; have h' := P.adj ⟨s, by omega⟩; convert h' using 2 <;> exact Fin.ext (by simp))
        have h0 : (pathFrom P s 0 (by omega)).degree (P.f ⟨s, by omega⟩) = 0 := by
          change Fintype.card ((pathFrom P s 0 (by omega)).neighborSet (P.f ⟨s, by omega⟩)) = 0
          rw [Fintype.card_eq_zero_iff]
          exact ⟨fun ⟨w, hw⟩ => by simp [pathFrom_zero] at hw⟩
        rw [pathFrom_succ]
        simp only [Nat.add_zero]
        rw [hc]
        rw [h0]
        simp
      · have hc := addStarSub_degree_other G (pathFrom P s n (by omega))
          (P.f ⟨s + n, by omega⟩) (pathFrom_end_mem P s n (by omega))
          ({P.f ⟨s + n + 1, by omega⟩} : Finset V)
          (by
            intro w hw hwT
            have hw' : w = P.f ⟨s + n + 1, by omega⟩ := Finset.mem_singleton.mp hw
            have hmem : P.f ⟨s + n + 1, by omega⟩ ∈ (pathFrom P s n (by omega)).verts := by
              simpa [hw'] using hwT
            rcases pathFrom_verts_mem P s n (by omega) hmem with ⟨k, hk1, hk2, hk⟩
            have hk' : k = ⟨s + n + 1, by omega⟩ := P.inj hk
            have : k.1 = s + n + 1 := congrArg Fin.val hk'
            omega)
          (fun w hw => by rw [Finset.mem_singleton.mp hw]; have h' := P.adj ⟨s + n, by omega⟩; convert h' using 2 <;> exact Fin.ext (by simp))
          (v := P.f ⟨s, by omega⟩) (pathFrom_start_mem P s n (by omega))
          (by
            intro h
            have hfin : (⟨s, by omega⟩ : Fin ((m - 1) + 1)) = ⟨s + n, by omega⟩ := P.inj h
            have : s = s + n := congrArg Fin.val hfin
            omega)
        have ih' := ih (by omega) (by omega)
        rw [pathFrom_succ]
        rw [hc]
        rw [ih']

/-- In `pathFrom` with `1 ≤ n`, the end vertex is a leaf (degree 1). -/
lemma pathFrom_end_degree {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (P : PathVec G (m - 1)) (s n : ℕ) (h : s + n < (m - 1) + 1) (hn : 1 ≤ n) :
    (pathFrom P s n h).degree (P.f ⟨s + n, h⟩) = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hn0 : n = 0
      · subst n
        -- pathFrom s 1; end = P.f (s+1), the new vertex
        have hd := addStarSub_degree_new G (pathFrom P s 0 (by omega))
          (P.f ⟨s, by omega⟩) (by simp [pathFrom_zero, pathFrom_succ]) ({P.f ⟨s + 1, by omega⟩} : Finset V)
          (by
            intro w hw hwT
            have hw' : w = P.f ⟨s + 1, by omega⟩ := Finset.mem_singleton.mp hw
            have heq : P.f ⟨s + 1, by omega⟩ = P.f ⟨s, by omega⟩ := by
              simpa [pathFrom_zero, hw'] using hwT
            have hfin : (⟨s + 1, by omega⟩ : Fin ((m - 1) + 1)) = ⟨s, by omega⟩ := P.inj heq
            have : s + 1 = s := congrArg Fin.val hfin
            omega)
          (fun w hw => by rw [Finset.mem_singleton.mp hw]; have h' := P.adj ⟨s, by omega⟩; convert h' using 2 <;> exact Fin.ext (by simp))
          (w := P.f ⟨s + 1, by omega⟩) (by simp)
        rw [pathFrom_succ]
        simp only [Nat.add_zero]
        convert hd using 2
      · have hd := addStarSub_degree_new G (pathFrom P s n (by omega))
          (P.f ⟨s + n, by omega⟩) (pathFrom_end_mem P s n (by omega))
          ({P.f ⟨s + n + 1, by omega⟩} : Finset V)
          (by
            intro w hw hwT
            have hw' : w = P.f ⟨s + n + 1, by omega⟩ := Finset.mem_singleton.mp hw
            have hmem : P.f ⟨s + n + 1, by omega⟩ ∈ (pathFrom P s n (by omega)).verts := by
              simpa [hw'] using hwT
            rcases pathFrom_verts_mem P s n (by omega) hmem with ⟨k, hk1, hk2, hk⟩
            have hk' : k = ⟨s + n + 1, by omega⟩ := P.inj hk
            have : k.1 = s + n + 1 := congrArg Fin.val hk'
            omega)
          (fun w hw => by rw [Finset.mem_singleton.mp hw]; have h' := P.adj ⟨s + n, by omega⟩; convert h' using 2 <;> exact Fin.ext (by simp))
          (w := P.f ⟨s + n + 1, by omega⟩) (by simp)
        have hfn : (⟨s + (n + 1), h⟩ : Fin ((m - 1) + 1)) = ⟨s + n + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfn, pathFrom_succ]
        convert hd using 2

/-- An internal vertex of `pathFrom` (`s < k.1 < s + n`) has degree at least 2. -/
lemma pathFrom_internal_deg_ge_two {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (P : PathVec G (m - 1)) (s n : ℕ) (h : s + n < (m - 1) + 1) {k : Fin ((m - 1) + 1)}
    (hks : s < k.1) (hkn : k.1 < s + n) :
    2 ≤ (pathFrom P s n h).degree (P.f k) := by
  have h1 : (pathFrom P s n h).Adj (P.f k) (P.f ⟨k.1 - 1, by omega⟩) := by
    have hadj := pathFrom_adj_succ P s n (k.1 - 1) h (by omega) (by omega)
    have hk' : k = ⟨k.1 - 1 + 1, by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_mk]
      omega
    have hprev : P.f ⟨k.1 - 1 + 1, by omega⟩ = P.f k := congrArg P.f hk'.symm
    rw [hprev] at hadj
    exact (pathFrom P s n h).adj_symm hadj
  have h2 : (pathFrom P s n h).Adj (P.f k) (P.f ⟨k.1 + 1, by omega⟩) := by
    have hadj := pathFrom_adj_succ P s n k.1 h (by omega) (by omega)
    have hk' : k = ⟨k.1, by omega⟩ := by apply Fin.ext; rfl
    rw [← hk'] at hadj
    exact hadj
  have hne : P.f ⟨k.1 - 1, by omega⟩ ≠ P.f ⟨k.1 + 1, by omega⟩ := by
    intro h'
    have : (⟨k.1 - 1, by omega⟩ : Fin ((m - 1) + 1)) = ⟨k.1 + 1, by omega⟩ := P.inj h'
    have : k.1 - 1 = k.1 + 1 := congrArg Fin.val this
    omega
  have hsub : ({P.f ⟨k.1 - 1, by omega⟩, P.f ⟨k.1 + 1, by omega⟩} : Finset V) ⊆
      ((pathFrom P s n h).neighborSet (P.f k)).toFinset := by
    intro u hu
    simp at hu
    rcases hu with rfl | rfl
    · rw [Set.mem_toFinset]; exact h1
    · rw [Set.mem_toFinset]; exact h2
  have hcard2 : ({P.f ⟨k.1 - 1, by omega⟩, P.f ⟨k.1 + 1, by omega⟩} : Finset V).card = 2 := by
    simp [hne]
  have hge2 : 2 ≤ ((pathFrom P s n h).neighborSet (P.f k)).toFinset.card := by
    rw [← hcard2]; exact Finset.card_le_card hsub
  change 2 ≤ Fintype.card ((pathFrom P s n h).neighborSet (P.f k))
  rw [← Set.toFinset_card]
  exact hge2

/-- **3a**: `P.f 0` has a second neighbour `P.f i`; build the 3-leaf tree and close. -/
lemma case3_path_sub3a {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : Finset V) (u x : V) (m : ℕ) (P : PathVec G (m - 1))
    (hCcard : m = C.card) (huC : u ∉ C) (hux : G.Adj u x)
    (hcover : ∀ k : Fin ((m - 1) + 1), P.f k ∈ C) (hsurj : ∀ v ∈ C, ∃ k, P.f k = v)
    (j i : Fin ((m - 1) + 1)) (hj2 : 2 ≤ j.1) (hjm : j.1 < m - 1) (hxj : P.f j = x)
    (hi2 : 2 ≤ i.1) (him : i.1 < m - 1) (hij : i ≠ j)
    (h0i : G.Adj (P.f 0) (P.f i)) :
    CompCDS G C u := by
  have hcard : 3 ≤ C.card := by rw [← hCcard]; omega
  have hm4 : 4 ≤ m := by omega
  -- tail path Q = P.f 1 … P.f (m-1)
  let Q := pathFrom P 1 (m - 2) (by omega)
  have hQtree : IsTree Q.coe := pathFrom_isTree P 1 (m - 2) (by omega)
  have hi_mem : P.f i ∈ Q.verts :=
    pathFrom_verts_contains P 1 (m - 2) (by omega) (by omega : 1 ≤ i.1)
      (by omega : i.1 ≤ 1 + (m - 2))
  have hdisj : ∀ w ∈ ({P.f 0} : Finset V), w ∉ Q.verts := by
    intro w hw hwQ
    have hw' : w = P.f 0 := Finset.mem_singleton.mp hw
    rw [hw'] at hwQ
    rcases pathFrom_verts_mem P 1 (m - 2) (by omega) hwQ with ⟨k, hk1, _, hk⟩
    have hk0 : k = ⟨0, by omega⟩ := P.inj hk
    have : k.1 = 0 := congrArg Fin.val hk0
    omega
  have hS_adj : ∀ w ∈ ({P.f 0} : Finset V), G.Adj (P.f i) w := by
    intro w hw
    rw [Finset.mem_singleton.mp hw]
    exact h0i.symm
  let T₁ := addStarSub Q (P.f i) hi_mem ({P.f 0} : Finset V) hS_adj
  have hT₁tree : IsTree T₁.coe :=
    isTree_addStarSub G Q hQtree (P.f i) hi_mem ({P.f 0} : Finset V) hdisj hS_adj
  have hverts : T₁.verts.toFinset = C := by
    ext v; constructor
    · intro hv
      have hv' : v ∈ Q.verts ∨ v = P.f 0 := by
        rw [Set.mem_toFinset] at hv
        dsimp only [T₁] at hv
        simp only [addStarSub, Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_singleton] at hv
        exact hv
      rcases hv' with hvQ | hv0
      · rcases pathFrom_verts_mem P 1 (m - 2) (by omega) hvQ with ⟨k, _, _, hk⟩
        rw [← hk]; exact hcover k
      · rw [hv0]; exact hcover ⟨0, by omega⟩
    · intro hvC
      obtain ⟨k, hk⟩ := hsurj v hvC
      rw [Set.mem_toFinset]
      simp only [T₁, addStarSub, Set.mem_union, Set.mem_singleton_iff]
      by_cases hk0 : k.1 = 0
      · right
        rw [Finset.mem_coe, Finset.mem_singleton, ← hk]
        congr 1
        exact Fin.ext hk0
      · left
        rw [← hk]
        exact pathFrom_verts_contains P 1 (m - 2) (by omega) (by omega : 1 ≤ k.1)
          (by omega : k.1 ≤ 1 + (m - 2))
  -- three distinct leaves: P.f 0, P.f 1, P.f (m-1)
  have h01 : P.f 0 ≠ P.f ⟨1, by omega⟩ := by
    intro h
    have h2 : (⟨0, by omega⟩ : Fin ((m - 1) + 1)) = ⟨1, by omega⟩ := P.inj h
    have h3 : 0 = 1 := congrArg Fin.val h2
    omega
  have h0m : P.f 0 ≠ P.f ⟨m - 1, by omega⟩ := by
    intro h
    have h2 : (⟨0, by omega⟩ : Fin ((m - 1) + 1)) = ⟨m - 1, by omega⟩ := P.inj h
    have h3 : 0 = m - 1 := congrArg Fin.val h2
    omega
  have h1m : P.f ⟨1, by omega⟩ ≠ P.f ⟨m - 1, by omega⟩ := by
    intro h
    have h2 : (⟨1, by omega⟩ : Fin ((m - 1) + 1)) = ⟨m - 1, by omega⟩ := P.inj h
    have h3 : 1 = m - 1 := congrArg Fin.val h2
    omega
  have h0leaf : P.f 0 ∈ leafFinset T₁ := by
    rw [leafFinset, Finset.mem_filter]
    refine ⟨Set.mem_toFinset.mpr (by
      dsimp only [T₁]
      simp only [addStarSub, Set.mem_union, Set.mem_singleton_iff]
      exact Or.inr (by simp)), ?_⟩
    exact addStarSub_degree_new G Q (P.f i) hi_mem ({P.f 0} : Finset V) hdisj hS_adj (w := P.f 0) (by simp)
  have h1_mem : P.f ⟨1, by omega⟩ ∈ Q.verts :=
    pathFrom_verts_contains P 1 (m - 2) (by omega)
      (k := ⟨1, by omega⟩) le_rfl (Nat.le_add_right 1 _)
  have hm_mem : P.f ⟨m - 1, by omega⟩ ∈ Q.verts :=
    pathFrom_verts_contains P 1 (m - 2) (by omega)
      (k := ⟨m - 1, by omega⟩)
      (show 1 ≤ ((⟨m - 1, by omega⟩ : Fin ((m - 1) + 1))).1 from by simp only [Fin.val_mk]; omega)
      (show ((⟨m - 1, by omega⟩ : Fin ((m - 1) + 1))).1 ≤ 1 + (m - 2) from by simp only [Fin.val_mk]; omega)
  have h1leaf : P.f ⟨1, by omega⟩ ∈ leafFinset T₁ := by
    rw [leafFinset, Finset.mem_filter]
    refine ⟨Set.mem_toFinset.mpr (by
      dsimp only [T₁]
      simp only [addStarSub, Set.mem_union, Set.mem_singleton_iff]
      exact Or.inl h1_mem), ?_⟩
    have hdQ : Q.degree (P.f ⟨1, by omega⟩) = 1 :=
      pathFrom_start_degree P 1 (m - 2) (by omega) (by omega)
    have hdT : T₁.degree (P.f ⟨1, by omega⟩) = Q.degree (P.f ⟨1, by omega⟩) :=
      addStarSub_degree_other G Q (P.f i) hi_mem ({P.f 0} : Finset V) hdisj hS_adj
        h1_mem
        (by
          intro h
          have hi := i.isLt
          have h2 : (⟨1, by omega⟩ : Fin ((m - 1) + 1)) = i := P.inj h
          have h3 : 1 = i.1 := congrArg Fin.val h2
          omega)
    rw [hdT, hdQ]
  have hendleaf : P.f ⟨m - 1, by omega⟩ ∈ leafFinset T₁ := by
    rw [leafFinset, Finset.mem_filter]
    refine ⟨Set.mem_toFinset.mpr (by
      dsimp only [T₁]
      simp only [addStarSub, Set.mem_union, Set.mem_singleton_iff]
      exact Or.inl hm_mem), ?_⟩
    have hdQ : Q.degree (P.f ⟨m - 1, by omega⟩) = 1 := by
      have he := pathFrom_end_degree P 1 (m - 2) (by omega) (by omega)
      have hidx : (⟨1 + (m - 2), by omega⟩ : Fin ((m - 1) + 1)) = ⟨m - 1, by omega⟩ := by
        apply Fin.ext
        simp only [Fin.val_mk]
        omega
      rw [hidx] at he
      exact he
    have hdT : T₁.degree (P.f ⟨m - 1, by omega⟩) = Q.degree (P.f ⟨m - 1, by omega⟩) :=
      addStarSub_degree_other G Q (P.f i) hi_mem ({P.f 0} : Finset V) hdisj hS_adj
        hm_mem
        (by
          intro h
          have hi := i.isLt
          have h2 : (⟨m - 1, by omega⟩ : Fin ((m - 1) + 1)) = i := P.inj h
          have h3 : m - 1 = i.1 := congrArg Fin.val h2
          omega)
    rw [hdT, hdQ]
  have hleaf : 3 ≤ (leafFinset T₁).card := by
    have hsub : ({P.f 0, P.f ⟨1, by omega⟩, P.f ⟨m - 1, by omega⟩} : Finset V) ⊆ leafFinset T₁ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact h0leaf
      · exact h1leaf
      · exact hendleaf
    have hcard3 : ({P.f 0, P.f ⟨1, by omega⟩, P.f ⟨m - 1, by omega⟩} : Finset V).card = 3 := by
      simp [h01, h0m, h1m]
    rw [← hcard3]; exact Finset.card_le_card hsub
  -- x = P.f j is internal (degree ≥ 2), hence not a leaf of T₁
  have hx_nonleaf : P.f j ∉ leafFinset T₁ := by
    intro hxjL
    rw [leafFinset, Finset.mem_filter] at hxjL
    obtain ⟨_, hdeg⟩ := hxjL
    have hdQ : 2 ≤ Q.degree (P.f j) :=
      pathFrom_internal_deg_ge_two P 1 (m - 2) (by omega) (by omega : 1 < j.1)
        (by omega : j.1 < 1 + (m - 2))
    have hdT : T₁.degree (P.f j) = Q.degree (P.f j) :=
      addStarSub_degree_other G Q (P.f i) hi_mem ({P.f 0} : Finset V) hdisj hS_adj
        (pathFrom_verts_contains P 1 (m - 2) (by omega) (by omega : 1 ≤ j.1)
          (by omega : j.1 ≤ 1 + (m - 2)))
        (by intro h; have : j = i := P.inj h; exact hij this.symm)
    rw [hdT] at hdeg
    omega
  have hx_mem : P.f j ∈ C \ leafFinset T₁ := Finset.mem_sdiff.mpr ⟨hcover j, hx_nonleaf⟩
  have hx' : ∃ x' ∈ C \ leafFinset T₁, G.Adj u x' := by
    refine ⟨P.f j, hx_mem, ?_⟩
    rw [hxj]; exact hux
  exact internal_cds_of_tree C u T₁ hverts hT₁tree hcard hleaf hx'

end WOWII190
