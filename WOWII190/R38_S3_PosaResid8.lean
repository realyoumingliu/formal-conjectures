import WOWII190.R38_S3_PosaResid7
import WOWII190.OreTraceable
import WOWII190.Theorem_S3_N7N8

/-!
# `R38_S3_PosaResid8.lean` — s3 wrap-up (session 8)

The three 7-vertex statements `SevenP3` / `SevenB` / `SevenMin3` (R38_S3_PosaResid7) are
still open.  This file supplies the **route through Pósa rotations** for them:

* `exists_idx_of_covers`      — a covering `PathVec` hits every vertex of `C1`.
* `hamFromStart_of_rotReachable` / `..._rev` — a rotation-reachable end of a *Hamilton
  path* of `C1` is a `HamFromStart` start.
* `hamFromStart_of_cyclic`    — a Hamilton path of `C1` with adjacent ends (a Hamilton
  cycle) gives `HamFromStart` at *every* vertex.
* `pathVec_covers_of_isTraceable_induce` — traceability of `G[C1]` yields a covering
  `PathVec` of `G`.
* `covers_of_sevenMin3` / `covers_of_sevenP3` — the traceability inputs of `SevenMin3` /
  `SevenP3`, from `isTraceable_of_minDeg_and_card_le` / `traceable_of_seven_lowdeg_two`.

0 `sorry`, 0 new axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. Covering paths, rotation-reachable starts, cyclic paths -/

/-- If every vertex of `P : PathVec G k` lies in `C1` and `k + 1 = |C1|`, then `P` hits
every vertex of `C1`. -/
lemma exists_idx_of_covers {G : SimpleGraph V} [DecidableRel G.Adj] (C1 : Finset V) {k : ℕ}
    (P : PathVec G k) (hsub : ∀ i, P.f i ∈ C1) (hcard : k + 1 = C1.card)
    {v : V} (hv : v ∈ C1) : ∃ i, P.f i = v := by
  have himg : Finset.univ.image P.f ⊆ C1 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
    exact hsub i
  have hcardimg : (Finset.univ.image P.f).card = C1.card := by
    rw [Finset.card_image_of_injective _ P.inj, Finset.card_univ, Fintype.card_fin, hcard]
  have heq : Finset.univ.image P.f = C1 :=
    Finset.eq_of_subset_of_card_le himg (by omega)
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (heq ▸ hv)
  exact ⟨i, hi⟩

/-- A rotation-reachable start of a covering path is a `HamFromStart` start. -/
lemma hamFromStart_of_rotReachable {G : SimpleGraph V} [DecidableRel G.Adj] (C1 : Finset V)
    (hpos : 0 < C1.card) (P : PathVec G (C1.card - 1))
    (hsub : ∀ i, P.f i ∈ C1) {w : V} (hw : RotReachable P w) :
    HamFromStart G C1 w := by
  obtain ⟨Q, hQ, hQ0⟩ := hw
  have hrange : Set.range Q.f = Set.range P.f := posaRotPath_range P hQ
  have hsubQ : ∀ i, Q.f i ∈ C1 := by
    intro i
    have hmem : Q.f i ∈ Set.range P.f := by
      rw [← hrange]; exact ⟨i, rfl⟩
    rcases hmem with ⟨j, hj⟩
    rw [← hj]; exact hsub j
  refine ⟨Q, hsubQ, fun v hv => ?_, hQ0⟩
  exact exists_idx_of_covers C1 Q hsubQ (by omega) hv

/-- The same for `P.reverse` (rotation from the other end of the Hamilton path). -/
lemma hamFromStart_of_rotReachable_rev {G : SimpleGraph V} [DecidableRel G.Adj] (C1 : Finset V)
    (hpos : 0 < C1.card) (P : PathVec G (C1.card - 1))
    (hsub : ∀ i, P.f i ∈ C1) {w : V} (hw : RotReachable P.reverse w) :
    HamFromStart G C1 w := by
  refine hamFromStart_of_rotReachable C1 hpos P.reverse ?_ hw
  intro i
  have hmem : P.reverse.f i ∈ Set.range P.f := by
    have h1 : P.reverse.f i ∈ Set.range P.reverse.f := ⟨i, rfl⟩
    rwa [range_reverse_f] at h1
  rcases hmem with ⟨j, hj⟩
  rw [← hj]; exact hsub j

/-- A **cyclic** covering path (Hamilton path of `C1` whose ends are adjacent) gives
`HamFromStart` at *every* vertex of `C1`: cut the cycle at `a`. -/
theorem hamFromStart_of_cyclic {G : SimpleGraph V} [DecidableRel G.Adj] (C1 : Finset V)
    (hcard7 : C1.card = 7) (P : PathVec G (C1.card - 1))
    (hsub : ∀ i, P.f i ∈ C1)
    (hclose : G.Adj (P.f 0) (P.f (Fin.last (C1.card - 1))))
    (a : V) (ha : a ∈ C1) : HamFromStart G C1 a := by
  have hk : C1.card - 1 = 6 := by omega
  let P6 : PathVec G 6 := pathVecCongr hk P
  have hsub6 : ∀ i : Fin 7, P6.f i ∈ C1 := by
    intro i
    dsimp only [P6, pathVecCongr]
    exact hsub ⟨i.1, by omega⟩
  have hclose6 : G.Adj (P6.f 0) (P6.f (Fin.last 6)) := by
    have e0 : (⟨(0 : Fin 7).1, by omega⟩ : Fin ((C1.card - 1) + 1)) = 0 := by
      apply Fin.ext; simp
    have e6 : (⟨(Fin.last 6).1, by omega⟩ : Fin ((C1.card - 1) + 1)) =
        Fin.last (C1.card - 1) := by
      apply Fin.ext; simp [Fin.last]; omega
    have h1 : P6.f 0 = P.f 0 := by
      dsimp only [P6, pathVecCongr]; rw [e0]
    have h2 : P6.f (Fin.last 6) = P.f (Fin.last (C1.card - 1)) := by
      dsimp only [P6, pathVecCongr]; rw [e6]
    rw [h1, h2]; exact hclose
  obtain ⟨j, hj⟩ := exists_idx_of_covers C1 P6 hsub6 (by omega) ha
  -- the cyclic shift `g t = P6.f ((t + j) mod 7)`
  let g : Fin 7 → V := fun t =>
    if h : t.1 + j.1 < 7 then P6.f ⟨t.1 + j.1, h⟩
    else P6.f ⟨t.1 + j.1 - 7, by omega⟩
  have hginj : Function.Injective g := by
    intro t1 t2 h
    dsimp only [g] at h
    by_cases h1 : t1.1 + j.1 < 7 <;> by_cases h2 : t2.1 + j.1 < 7
    · rw [dif_pos h1, dif_pos h2] at h
      have hv := congrArg Fin.val (P6.inj h); dsimp only at hv
      exact Fin.ext (by omega)
    · rw [dif_pos h1, dif_neg h2] at h
      have hv := congrArg Fin.val (P6.inj h); dsimp only at hv; omega
    · rw [dif_neg h1, dif_pos h2] at h
      have hv := congrArg Fin.val (P6.inj h); dsimp only at hv; omega
    · rw [dif_neg h1, dif_neg h2] at h
      have hv := congrArg Fin.val (P6.inj h); dsimp only at hv
      exact Fin.ext (by omega)
  have hgadj : ∀ t : Fin 6, G.Adj (g t.castSucc) (g t.succ) := by
    intro t
    dsimp only [g]
    simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases h7 : t.1 + 1 + j.1 < 7
    · have h1 : t.1 + j.1 < 7 := by omega
      rw [dif_pos h1, dif_pos h7]
      have h := P6.adj (⟨t.1 + j.1, by omega⟩ : Fin 6)
      have f1 : (⟨t.1 + j.1, by omega⟩ : Fin 7) =
          (⟨t.1 + j.1, by omega⟩ : Fin 6).castSucc := by
        apply Fin.ext; simp
      have f2 : (⟨t.1 + 1 + j.1, by omega⟩ : Fin 7) =
          (⟨t.1 + j.1, by omega⟩ : Fin 6).succ := by
        apply Fin.ext; simp; omega
      rw [f1, f2]; exact h
    · by_cases heq : t.1 + 1 + j.1 = 7
      · have h1 : t.1 + j.1 < 7 := by omega
        rw [dif_pos h1, dif_neg (by omega : ¬ t.1 + 1 + j.1 < 7)]
        have e1 : (⟨t.1 + j.1, by omega⟩ : Fin 7) = Fin.last 6 := by
          apply Fin.ext; simp [Fin.last]; omega
        have e2 : (⟨t.1 + 1 + j.1 - 7, by omega⟩ : Fin 7) = 0 := by
          apply Fin.ext
          show t.1 + 1 + j.1 - 7 = (0 : Fin 7).1
          rw [Fin.val_zero]
          omega
        rw [e1, e2]; exact hclose6.symm
      · have h1 : ¬ t.1 + j.1 < 7 := by omega
        rw [dif_neg h1, dif_neg (by omega : ¬ t.1 + 1 + j.1 < 7)]
        have h := P6.adj (⟨t.1 + j.1 - 7, by omega⟩ : Fin 6)
        have f1 : (⟨t.1 + j.1 - 7, by omega⟩ : Fin 7) =
            (⟨t.1 + j.1 - 7, by omega⟩ : Fin 6).castSucc := by
          apply Fin.ext; simp
        have f2 : (⟨t.1 + 1 + j.1 - 7, by omega⟩ : Fin 7) =
            (⟨t.1 + j.1 - 7, by omega⟩ : Fin 6).succ := by
          apply Fin.ext; simp; omega
        rw [f1, f2]; exact h
  let Q6 : PathVec G 6 := ⟨g, hginj, hgadj⟩
  have hsub6Q : ∀ i : Fin 7, Q6.f i ∈ C1 := by
    intro i
    dsimp only [Q6, g]
    by_cases h : i.1 + j.1 < 7
    · rw [dif_pos h]; exact hsub6 ⟨i.1 + j.1, h⟩
    · rw [dif_neg h]; exact hsub6 ⟨i.1 + j.1 - 7, by omega⟩
  have hQ0 : Q6.f 0 = a := by
    have h0 : (0 : Fin 7).1 + j.1 < 7 := by simp
    have hstep : Q6.f 0 = P6.f j := by
      have e : (⟨(0 : Fin 7).1 + j.1, h0⟩ : Fin 7) = j := by
        apply Fin.ext
        show (0 : Fin 7).1 + j.1 = j.1
        rw [Fin.val_zero, zero_add]
      dsimp only [Q6, g]
      rw [dif_pos h0, e]
    rw [hstep, hj]
  let Q : PathVec G (C1.card - 1) := pathVecCongr hk.symm Q6
  have hsubQ : ∀ i : Fin ((C1.card - 1) + 1), Q.f i ∈ C1 := by
    intro i
    dsimp only [Q, pathVecCongr]
    exact hsub6Q ⟨i.1, by omega⟩
  refine ⟨Q, hsubQ, fun v hv => exists_idx_of_covers C1 Q hsubQ (by omega) hv, ?_⟩
  dsimp only [Q, pathVecCongr]
  have e : (⟨(0 : Fin ((C1.card - 1) + 1)).1, by omega⟩ : Fin 7) = 0 := by
    apply Fin.ext; simp
  rw [e]
  exact hQ0

/-! ## 2. Traceability of `G[C1]` gives a covering `PathVec` of `G` -/

/-- Induced-graph walk from a walk whose support lies in `C`. -/
def induce_walk_of_support {G : SimpleGraph V} {C : Finset V} :
    ∀ {a b : V} (p : G.Walk a b), (ha : a ∈ C) → (hb : b ∈ C) →
    (∀ z ∈ p.support, z ∈ C) → (G.induce (C : Set V)).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons hadj rest, ha, hb, hp =>
    have hy : _ ∈ C := hp _ (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))
    have hrest : ∀ w ∈ rest.support, w ∈ C := fun w hw => hp w (List.mem_cons_of_mem _ hw)
    .cons (show (G.induce (C : Set V)).Adj ⟨_, ha⟩ ⟨_, hy⟩ from hadj)
      (induce_walk_of_support rest hy hb hrest)

omit [Fintype V] [DecidableEq V] in
/-- `IsConnectedSet` ⇒ the induced subgraph on `C` is connected. -/
lemma connected_induce_of_isConnectedSet {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Finset V} (hC : IsConnectedSet G C) : (G.induce (C : Set V)).Connected := by
  obtain ⟨⟨x0, hx0⟩, hreach⟩ := hC
  haveI : Nonempty (C : Set V) := ⟨⟨x0, hx0⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  obtain ⟨p, hp⟩ := hreach a.1 a.2 b.1 b.2
  exact ⟨induce_walk_of_support p a.2 b.2 hp⟩

/-- Degrees in the induced subgraph are the `C1`-internal degrees `degC`. -/
lemma induce_degree_eq_degC {G : SimpleGraph V} [DecidableRel G.Adj] (C1 : Finset V)
    (x : (C1 : Set V)) :
    (G.induce (C1 : Set V)).degree x = degC G C1 x.1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hadj : G.Adj x.1 w.1 := (SimpleGraph.induce_adj).mp hw
    exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x.1 w.1).mpr hadj, w.2⟩
  · intro w1 _ w2 _ h; exact Subtype.ext h
  · intro y hy
    obtain ⟨hyN, hyC⟩ := Finset.mem_inter.mp hy
    refine ⟨⟨y, hyC⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact (SimpleGraph.induce_adj).mpr ((G.mem_neighborFinset x.1 y).mp hyN)

/-- `List.count = 1` (in the `DecidableEq`-derived `BEq`) implies `Nodup`.  Stated over a
generic `α` so that the `BEq` instance is `instBEqOfDecidableEq` on both sides. -/
lemma nodup_of_count_eq_one {α : Type*} [DecidableEq α] {l : List α}
    (h : ∀ a : α, List.count a l = 1) : l.Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro x
  have hx := h x
  omega

/-- `List.count = 1` implies membership. -/
lemma mem_of_count_eq_one {α : Type*} [DecidableEq α] {l : List α} {a : α}
    (h : List.count a l = 1) : a ∈ l := by
  rw [← List.count_pos_iff]
  omega

/-- Traceability of `G[C1]` yields a covering `PathVec` of `G`. -/
lemma pathVec_covers_of_isTraceable_induce (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (h : IsTraceable (G.induce (C1 : Set V))) :
    ∃ P : PathVec G (C1.card - 1), ∀ i : Fin ((C1.card - 1) + 1), P.f i ∈ C1 := by
  obtain ⟨a, b, p, hp⟩ := h
  have hnd : p.support.Nodup := nodup_of_count_eq_one (fun x => hp x)
  have hpath : p.IsPath := (SimpleGraph.Walk.isPath_def p).mpr hnd
  let Q : PathVec (G.induce (C1 : Set V)) p.length := PathVec.ofIsPath p hpath
  have hsupp : p.support.length = C1.card := by
    have h1 : p.support.toFinset.card = p.support.length := List.toFinset_card_of_nodup hnd
    have hcard : Fintype.card (C1 : Set V) = C1.card := Fintype.card_coe C1
    have hge : C1.card ≤ p.support.length := by
      have hsub : (Finset.univ : Finset (C1 : Set V)) ⊆ p.support.toFinset := by
        intro x _
        rw [List.mem_toFinset]
        exact mem_of_count_eq_one (hp x)
      calc C1.card = Fintype.card (C1 : Set V) := hcard.symm
        _ = (Finset.univ : Finset (C1 : Set V)).card := by simp
        _ ≤ p.support.toFinset.card := Finset.card_le_card hsub
        _ = p.support.length := h1
    have hle : p.support.length ≤ C1.card := by
      have h2 := Finset.card_le_univ p.support.toFinset
      rw [hcard] at h2
      omega
    omega
  have hlen : p.length + 1 = C1.card := by
    have h1 := SimpleGraph.Walk.length_support p
    omega
  have hlen' : p.length = C1.card - 1 := by omega
  let QG : PathVec G p.length :=
    { f := fun i => (Q.f i).1
      inj := fun i j hij => Q.inj (Subtype.ext hij)
      adj := fun i => (SimpleGraph.induce_adj).mp (Q.adj i) }
  refine ⟨pathVecCongr hlen' QG, ?_⟩
  intro i
  dsimp only [pathVecCongr]
  exact (Q.f ⟨i.1, by omega⟩).2

/-! ## 3. The traceability inputs of `SevenMin3` and `SevenP3` -/

/-- `SevenMin3` input: 7 vertices, connected, `δ_{C1} ≥ 3` ⇒ covering `PathVec`. -/
lemma covers_of_sevenMin3 (G : SimpleGraph V) [DecidableRel G.Adj] (C1 : Finset V)
    (hcard7 : C1.card = 7) (hconn : IsConnectedSet G C1)
    (hmin : ∀ x ∈ C1, 3 ≤ degC G C1 x) :
    ∃ P : PathVec G (C1.card - 1), ∀ i : Fin ((C1.card - 1) + 1), P.f i ∈ C1 := by
  have hconn' : (G.induce (C1 : Set V)).Connected := connected_induce_of_isConnectedSet hconn
  haveI : Nonempty (C1 : Set V) := ⟨⟨hconn.1.choose, hconn.1.choose_spec⟩⟩
  have hmin' : ∀ x : (C1 : Set V), 3 ≤ (G.induce (C1 : Set V)).degree x := by
    intro x
    rw [induce_degree_eq_degC]
    exact hmin x.1 x.2
  have hcard : Fintype.card (C1 : Set V) ≤ 2 * 3 + 1 := by
    have hcard' : Fintype.card (C1 : Set V) = C1.card := Fintype.card_coe C1
    omega
  exact pathVec_covers_of_isTraceable_induce G C1
    (isTraceable_of_minDeg_and_card_le (G.induce (C1 : Set V)) hconn' hmin' hcard)

/-- `SevenP3` input: 7 vertices, connected, `δ_{C1} ≥ 2`, at most two `degC = 2` vertices
⇒ covering `PathVec`. -/
lemma covers_of_sevenP3 (G : SimpleGraph V) [DecidableRel G.Adj] (C1 : Finset V)
    (hcard7 : C1.card = 7) (hconn : IsConnectedSet G C1)
    (hmin : ∀ x ∈ C1, 2 ≤ degC G C1 x)
    (hlow : (Finset.univ.filter (fun x : V => x ∈ C1 ∧ degC G C1 x = 2)).card ≤ 2) :
    ∃ P : PathVec G (C1.card - 1), ∀ i : Fin ((C1.card - 1) + 1), P.f i ∈ C1 := by
  have hconn' : (G.induce (C1 : Set V)).Connected := connected_induce_of_isConnectedSet hconn
  haveI : Nontrivial (C1 : Set V) := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < C1.card)
    exact ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, fun h => hxy (congrArg Subtype.val h)⟩⟩
  have hmin' : ∀ x : (C1 : Set V), 2 ≤ (G.induce (C1 : Set V)).degree x := by
    intro x
    rw [induce_degree_eq_degC]
    exact hmin x.1 x.2
  have hlow' : (Finset.univ.filter (fun x : (C1 : Set V) =>
      (G.induce (C1 : Set V)).degree x = 2)).card ≤ 2 := by
    have himg : (Finset.univ.filter (fun x : (C1 : Set V) =>
        (G.induce (C1 : Set V)).degree x = 2)).image Subtype.val ⊆
        (Finset.univ.filter (fun x : V => x ∈ C1 ∧ degC G C1 x = 2)) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, x.2, ?_⟩
      rw [← induce_degree_eq_degC]
      exact hx.2
    have h1 := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at h1
    exact le_trans h1 hlow
  have hcard : Fintype.card (C1 : Set V) = 7 := by
    have hcard' : Fintype.card (C1 : Set V) = C1.card := Fintype.card_coe C1
    omega
  exact pathVec_covers_of_isTraceable_induce G C1
    (traceable_of_seven_lowdeg_two (G.induce (C1 : Set V)) hconn' hmin' hlow' hcard)

/-! ## 4. The closure forms and the reductions -/

/-- `ClosureHit G C1 A`: for **every** Hamilton `PathVec` of `C1`, some vertex of `A` is a
left- or right-rotation reachable start.  Computationally verified (for *every* Hamilton
path): `SevenP3` 351/351, `SevenMin3` 276/276 (`s3/s8_probe7.py`). -/
def ClosureHit (G : SimpleGraph V) [DecidableRel G.Adj] (C1 A : Finset V) : Prop :=
  ∀ P : PathVec G (C1.card - 1), (∀ i, P.f i ∈ C1) →
    ∃ a ∈ A, RotReachable P a ∨ RotReachable P.reverse a

/-- Closure form of `SevenP3`. -/
def ClosureP3 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ C1 : Finset V, C1.card = 7 → IsConnectedSet G C1 →
    (∀ x ∈ C1, 2 ≤ degC G C1 x) →
    (Finset.univ.filter (fun x : V => x ∈ C1 ∧ degC G C1 x = 2)).card ≤ 2 →
    ∀ a ∈ C1, degC G C1 a = 2 → ClosureHit G C1 {a}

/-- Closure form of `SevenB`. -/
def ClosureB (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ C1 : Finset V, C1.card = 7 → IsConnectedSet G C1 →
    ∀ A : Finset V, A ⊆ C1 → A.card = 3 →
      (∀ a ∈ A, degC G C1 a = 2) →
      (∀ b ∈ C1, b ∉ A → 3 ≤ degC G C1 b) →
      (∀ x ∈ A, ∀ y ∈ C1, G.Adj x y →
        ∃ b ∈ C1, b ∉ A ∧ ¬ G.Adj x b ∧ ¬ G.Adj y b) →
      ClosureHit G C1 A

/-- Closure form of `SevenMin3`. -/
def ClosureMin3 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ C1 : Finset V, C1.card = 7 → IsConnectedSet G C1 →
    (∀ x ∈ C1, 3 ≤ degC G C1 x) →
    ∀ A : Finset V, A ⊆ C1 → (A.card = 2 ∨ A.card = 3) →
      (∀ x ∈ A, ∀ y ∈ C1, G.Adj x y →
        ∃ v ∈ C1, v ≠ x ∧ v ≠ y ∧ ¬ G.Adj x v ∧ ¬ G.Adj y v) →
      ClosureHit G C1 A

/-- Covering-path input of `SevenB` (traceability of the 7-vertex instance). -/
def CoversSevenB (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ C1 : Finset V, C1.card = 7 → IsConnectedSet G C1 →
    ∀ A : Finset V, A ⊆ C1 → A.card = 3 →
      (∀ a ∈ A, degC G C1 a = 2) →
      (∀ b ∈ C1, b ∉ A → 3 ≤ degC G C1 b) →
      (∀ x ∈ A, ∀ y ∈ C1, G.Adj x y →
        ∃ b ∈ C1, b ∉ A ∧ ¬ G.Adj x b ∧ ¬ G.Adj y b) →
      ∃ P : PathVec G (C1.card - 1), ∀ i, P.f i ∈ C1

/-- `SevenP3` from its closure form. -/
theorem sevenP3_of_closureP3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ClosureP3 G) : ∀ C1 : Finset V, SevenP3 G C1 := by
  intro C1 hcard7 hconn hmin hlow a ha ha2
  obtain ⟨P, hP⟩ := covers_of_sevenP3 G C1 hcard7 hconn hmin hlow
  obtain ⟨b, hb, hrot⟩ := h C1 hcard7 hconn hmin hlow a ha ha2 P hP
  rw [Finset.mem_singleton] at hb
  subst hb
  rcases hrot with h1 | h2
  · exact hamFromStart_of_rotReachable C1 (by omega) P hP h1
  · exact hamFromStart_of_rotReachable_rev C1 (by omega) P hP h2

/-- `SevenMin3` from its closure form. -/
theorem sevenMin3_of_closureMin3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ClosureMin3 G) : ∀ C1 : Finset V, SevenMin3 G C1 := by
  intro C1 hcard7 hconn hmin A hAsub hA23 hnd
  obtain ⟨P, hP⟩ := covers_of_sevenMin3 G C1 hcard7 hconn hmin
  obtain ⟨a, haA, hrot⟩ := h C1 hcard7 hconn hmin A hAsub hA23 hnd P hP
  rcases hrot with h1 | h2
  · exact ⟨a, haA, hamFromStart_of_rotReachable C1 (by omega) P hP h1⟩
  · exact ⟨a, haA, hamFromStart_of_rotReachable_rev C1 (by omega) P hP h2⟩

/-- `SevenB` from its closure form + covering-path input. -/
theorem sevenB_of_closureB (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ClosureB G) (hcov : CoversSevenB G) : ∀ C1 : Finset V, SevenB G C1 := by
  intro C1 hcard7 hconn A hAsub hA3 hd2A hd3B hnd
  obtain ⟨P, hP⟩ := hcov C1 hcard7 hconn A hAsub hA3 hd2A hd3B hnd
  obtain ⟨a, haA, hrot⟩ := h C1 hcard7 hconn A hAsub hA3 hd2A hd3B hnd P hP
  rcases hrot with h1 | h2
  · exact ⟨a, haA, hamFromStart_of_rotReachable C1 (by omega) P hP h1⟩
  · exact ⟨a, haA, hamFromStart_of_rotReachable_rev C1 (by omega) P hP h2⟩

/-! ### Cyclic (`hamFromStart_of_cyclic`) forms -/

/-- Cyclic form of `SevenMin3`: every admissible instance has a covering path whose ends are
adjacent (a Hamilton cycle).  Computationally: **276/276** (`s3/s8_probe.py`). -/
def CyclicMin3 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ C1 : Finset V, C1.card = 7 → IsConnectedSet G C1 →
    (∀ x ∈ C1, 3 ≤ degC G C1 x) →
    ∀ A : Finset V, A ⊆ C1 → (A.card = 2 ∨ A.card = 3) →
      (∀ x ∈ A, ∀ y ∈ C1, G.Adj x y →
        ∃ v ∈ C1, v ≠ x ∧ v ≠ y ∧ ¬ G.Adj x v ∧ ¬ G.Adj y v) →
      ∃ P : PathVec G (C1.card - 1), (∀ i, P.f i ∈ C1) ∧
        G.Adj (P.f 0) (P.f (Fin.last (C1.card - 1)))

/-- `SevenMin3` from its cyclic form. -/
theorem sevenMin3_of_cyclicMin3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : CyclicMin3 G) : ∀ C1 : Finset V, SevenMin3 G C1 := by
  intro C1 hcard7 hconn hmin A hAsub hA23 hnd
  obtain ⟨P, hP, hclose⟩ := h C1 hcard7 hconn hmin A hAsub hA23 hnd
  have hAne : A.Nonempty := by
    rcases hA23 with h | h <;> (rw [← Finset.card_pos]; omega)
  obtain ⟨a, haA⟩ := hAne
  exact ⟨a, haA, hamFromStart_of_cyclic C1 hcard7 P hP hclose a (hAsub haA)⟩

/-- Cyclic form of `SevenB`. -/
def CyclicB (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ C1 : Finset V, C1.card = 7 → IsConnectedSet G C1 →
    ∀ A : Finset V, A ⊆ C1 → A.card = 3 →
      (∀ a ∈ A, degC G C1 a = 2) →
      (∀ b ∈ C1, b ∉ A → 3 ≤ degC G C1 b) →
      (∀ x ∈ A, ∀ y ∈ C1, G.Adj x y →
        ∃ b ∈ C1, b ∉ A ∧ ¬ G.Adj x b ∧ ¬ G.Adj y b) →
      ∃ P : PathVec G (C1.card - 1), (∀ i, P.f i ∈ C1) ∧
        G.Adj (P.f 0) (P.f (Fin.last (C1.card - 1)))

/-- `SevenB` from its cyclic form. -/
theorem sevenB_of_cyclicB (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : CyclicB G) : ∀ C1 : Finset V, SevenB G C1 := by
  intro C1 hcard7 hconn A hAsub hA3 hd2A hd3B hnd
  obtain ⟨P, hP, hclose⟩ := h C1 hcard7 hconn A hAsub hA3 hd2A hd3B hnd
  have hAne : A.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨a, haA⟩ := hAne
  exact ⟨a, haA, hamFromStart_of_cyclic C1 hcard7 P hP hclose a (hAsub haA)⟩

/-! ### Assembly: `h9` and the s3 window from the closure forms -/

/-- **`h9` from the three closure forms** (`h9_of_seven` applied). -/
theorem h9_of_closure (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (hP3 : ClosureP3 G) (hB : ClosureB G) (hBcov : CoversSevenB G)
    (hM3 : ClosureMin3 G) :
    ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → Fintype.card V ≤ 9 →
      ¬ RuleC G C1 u → HasHamPathFromNuCellA G C1 u :=
  h9_of_seven G z (sevenP3_of_closureP3 G hP3) (sevenB_of_closureB G hB hBcov)
    (sevenMin3_of_closureMin3 G hM3)

/-- `PosaResidualMin` from the three closure forms + `hbig` + `StepLowPath`. -/
theorem posaResidualMin_of_closure (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (hP3 : ClosureP3 G) (hB : ClosureB G) (hBcov : CoversSevenB G)
    (hM3 : ClosureMin3 G)
    (hbig : ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → 10 ≤ Fintype.card V →
      ¬ HasHamPathFromNuCellA G C1 u →
      (∃ w ∈ C1, PathCoversMissing G C1 u w) → RuleC G C1 u)
    (hLow : StepLowPath G z) : PosaResidualMin G z :=
  posaResidualMin_of_splitSeven G z (sevenP3_of_closureP3 G hP3)
    (sevenB_of_closureB G hB hBcov) (sevenMin3_of_closureMin3 G hM3) hbig hLow

/-- s3 window closure from the three closure forms + `hbig` + `StepLowPath`. -/
theorem delZ_s3_9to13_of_closure [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn9 : 9 ≤ Fintype.card V) (hn13 : Fintype.card V ≤ 13)
    (hnot2 : ¬ IsTwoConnected G)
    (hP3 : ClosureP3 G) (hB : ClosureB G) (hBcov : CoversSevenB G)
    (hM3 : ClosureMin3 G)
    (hbig : ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → 10 ≤ Fintype.card V →
      ¬ HasHamPathFromNuCellA G C1 u →
      (∃ w ∈ C1, PathCoversMissing G C1 u w) → RuleC G C1 u)
    (hLow : StepLowPath G z) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G :=
  delZ_s3_9to13_of_splitSeven G hConn z hrest hdz hn9 hn13 hnot2
    (sevenP3_of_closureP3 G hP3) (sevenB_of_closureB G hB hBcov)
    (sevenMin3_of_closureMin3 G hM3) hbig hLow

end WOWII190
