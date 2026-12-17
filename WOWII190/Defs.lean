import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Data.Multiset.Sort
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Exact Verbatim Definitions from `google-deepmind/formal-conjectures` -/

noncomputable def Ls (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  letI spanningTrees := { T : Subgraph G | T.IsSpanning ∧ IsTree T.coe }
  letI leaves (T : Subgraph G) := T.verts.toFinset.filter (fun v => T.degree v = 1)
  letI num_leaves (T : Subgraph G) := (leaves T).card
  sSup (Set.image (fun T => (num_leaves T : ℝ)) spanningTrees)

noncomputable def degreeSequence (G : SimpleGraph V) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : V => G.degree v).sort (· ≤ ·)

noncomputable def secondSmallestDegree (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (degreeSequence G).getD 1 0

def IsTraceable (G : SimpleGraph V) : Prop :=
  ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-! ## Domination & Connectivity Primitives -/

def closedN (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  insert v (G.neighborFinset v)

def IsDomSet (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : Prop :=
  ∀ v : V, ∃ u ∈ D, u ∈ closedN G v

def undom (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : Finset V :=
  Finset.univ.filter (fun v => ∀ u ∈ D, u ∉ closedN G v)

def ReachIn (G : SimpleGraph V) (C : Finset V) (u v : V) : Prop :=
  ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∈ C

def IsConnectedSet (G : SimpleGraph V) (C : Finset V) : Prop :=
  C.Nonempty ∧ ∀ u ∈ C, ∀ v ∈ C, ReachIn G C u v

/-! ## Golden Bridge: Spanning Trees & Connected Dominating Sets -/

omit [DecidableEq V] in
lemma ls_ge_card_leaves (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Subgraph G) (hSpan : T.IsSpanning) (hTree : IsTree T.coe) :
    ((T.verts.toFinset.filter (fun v => T.degree v = 1)).card : ℝ) ≤ Ls G := by
  unfold Ls
  apply le_csSup
  · refine ⟨(Fintype.card V : ℝ), ?_⟩
    rintro x ⟨T', _, rfl⟩
    dsimp only
    exact_mod_cast (Finset.card_le_univ _)
  · exact ⟨T, ⟨hSpan, hTree⟩, rfl⟩

lemma exists_adj_edge_mem_of_ne_nil {W : Type*} {H : SimpleGraph W}
    {a u : W} (r : H.Walk a u) (hr : ¬ r.Nil) :
    ∃ x : W, H.Adj x u ∧ s(x, u) ∈ r.edges := by
  induction r with
  | nil => exact absurd SimpleGraph.Walk.Nil.nil hr
  | @cons a b u hadj rest ih =>
    cases rest with
    | nil => exact ⟨a, hadj, by simp⟩
    | @cons b c u hadj2 rest2 =>
      obtain ⟨x, hxu, hmem⟩ := ih (by simp)
      exact ⟨x, hxu, List.mem_cons_of_mem _ hmem⟩

lemma not_mem_support_of_isCycle_of_unique_adj {W : Type*} {H : SimpleGraph W}
    {v : W} (p : H.Walk v v) (hc : p.IsCycle) (u : W)
    (huniq : ∀ x y, H.Adj u x → H.Adj u y → x = y) :
    u ∉ p.support := by
  intro hu
  let q := p.rotate u hu
  have hqc : q.IsCycle := hc.rotate hu
  cases hq : q with
  | nil => exact hqc.ne_nil hq
  | @cons _ w _ hadj1 rest =>
    have hrest_ne : ¬ rest.Nil := by
      intro hnil
      cases rest with
      | nil => exact hadj1.ne rfl
      | cons _ _ => exact SimpleGraph.Walk.not_nil_cons hnil
    obtain ⟨x, hxu, hmem⟩ := exists_adj_edge_mem_of_ne_nil rest hrest_ne
    have hxw : x = w := huniq x w hxu.symm hadj1
    subst hxw
    have hnodup : (s(u, x) :: rest.edges).Nodup := by
      have := hqc.edges_nodup
      rw [hq] at this
      exact this
    rw [List.nodup_cons] at hnodup
    rw [Sym2.eq_swap] at hmem
    exact hnodup.1 hmem

def liftWalkToTD {G : SimpleGraph V} {D : Finset V} {T : Subgraph G}
    {TD : SimpleGraph (D : Set V)}
    (hstep : ∀ {x y : T.verts}, (hx : x.1 ∈ D) → (hy : y.1 ∈ D) →
      T.coe.Adj x y → TD.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩) :
    ∀ {x y : T.verts} (q : T.coe.Walk x y) (hq : ∀ w ∈ q.support, w.1 ∈ D),
      TD.Walk ⟨x.1, hq x (SimpleGraph.Walk.start_mem_support q)⟩
              ⟨y.1, hq y (SimpleGraph.Walk.end_mem_support q)⟩
  | _, _, .nil, _ => .nil
  | x, _, .cons h rest, hq =>
    have hx : x.1 ∈ D := hq x (by simp)
    have hrest : ∀ w ∈ rest.support, w.1 ∈ D := fun w hw => hq w (by simp [hw])
    .cons (hstep hx (hrest _ (SimpleGraph.Walk.start_mem_support rest)) h)
          (liftWalkToTD hstep rest hrest)

omit [Fintype V] [DecidableEq V] in
lemma support_liftWalkToTD {G : SimpleGraph V} {D : Finset V} {T : Subgraph G}
    {TD : SimpleGraph (D : Set V)}
    (hstep : ∀ {x y : T.verts}, (hx : x.1 ∈ D) → (hy : y.1 ∈ D) →
      T.coe.Adj x y → TD.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩)
    {x y : T.verts} (q : T.coe.Walk x y) (hq : ∀ w ∈ q.support, w.1 ∈ D) :
    (liftWalkToTD hstep q hq).support.map Subtype.val = q.support.map Subtype.val := by
  induction q with
  | nil => rfl
  | cons h rest ih => simp [liftWalkToTD, ih]

omit [Fintype V] [DecidableEq V] in
lemma edges_liftWalkToTD {G : SimpleGraph V} {D : Finset V} {T : Subgraph G}
    {TD : SimpleGraph (D : Set V)}
    (hstep : ∀ {x y : T.verts}, (hx : x.1 ∈ D) → (hy : y.1 ∈ D) →
      T.coe.Adj x y → TD.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩)
    {x y : T.verts} (q : T.coe.Walk x y) (hq : ∀ w ∈ q.support, w.1 ∈ D) :
    (liftWalkToTD hstep q hq).edges.map (Sym2.map Subtype.val) =
      q.edges.map (Sym2.map Subtype.val) := by
  induction q with
  | nil => rfl
  | cons h rest ih => simp [liftWalkToTD, ih]

omit [Fintype V] [DecidableEq V] in
lemma length_liftWalkToTD {G : SimpleGraph V} {D : Finset V} {T : Subgraph G}
    {TD : SimpleGraph (D : Set V)}
    (hstep : ∀ {x y : T.verts}, (hx : x.1 ∈ D) → (hy : y.1 ∈ D) →
      T.coe.Adj x y → TD.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩)
    {x y : T.verts} (q : T.coe.Walk x y) (hq : ∀ w ∈ q.support, w.1 ∈ D) :
    (liftWalkToTD hstep q hq).length = q.length := by
  induction q with
  | nil => rfl
  | cons h rest ih => simp [liftWalkToTD, ih]

lemma exists_spanningTree_of_cds (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) (hConn : IsConnectedSet G D) (hDom : IsDomSet G D) :
    ∃ T : Subgraph G, T.IsSpanning ∧ IsTree T.coe ∧
      ∀ v : V, v ∉ D → ∀ [Fintype (T.neighborSet v)], T.degree v = 1 := by
  haveI hDne : Nonempty (D : Set V) := let ⟨d, hd⟩ := hConn.1; ⟨⟨d, hd⟩⟩
  have hIndConn : (G.induce (D : Set V)).Connected :=
    SimpleGraph.Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => by
      obtain ⟨p, hp⟩ := hConn.2 x hx y hy
      exact ⟨p.induce (D : Set V) (fun w hw => hp w hw)⟩
  obtain ⟨TD, hTDle, hTDtree⟩ := hIndConn.exists_isTree_le
  have hpar_ex : ∀ v : V, v ∉ D → ∃ u ∈ D, G.Adj v u := by
    intro v hv
    obtain ⟨u, huD, huN⟩ := hDom v
    rw [closedN, Finset.mem_insert] at huN
    rcases huN with rfl | huAdj
    · exact absurd huD hv
    · exact ⟨u, huD, (G.mem_neighborFinset v u).mp huAdj⟩
  let parent (v : V) (hv : v ∉ D) : V := Classical.choose (hpar_ex v hv)
  have hparent_mem : ∀ v (hv : v ∉ D), parent v hv ∈ D :=
    fun v hv => (Classical.choose_spec (hpar_ex v hv)).1
  have hparent_adj : ∀ v (hv : v ∉ D), G.Adj v (parent v hv) :=
    fun v hv => (Classical.choose_spec (hpar_ex v hv)).2
  let T : Subgraph G :=
    { verts := Set.univ
      Adj := fun x y =>
        (∃ (hx : x ∈ D) (hy : y ∈ D), TD.Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨
        (∃ (hx : x ∉ D), y = parent x hx) ∨
        (∃ (hy : y ∉ D), x = parent y hy)
      adj_sub := by
        intro x y h
        rcases h with ⟨hx, hy, hTD⟩ | ⟨hx, rfl⟩ | ⟨hy, rfl⟩
        · exact hTDle hTD
        · exact hparent_adj x hx
        · exact (hparent_adj y hy).symm
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun x y h => by
        rcases h with ⟨hx, hy, hTD⟩ | ⟨hx, rfl⟩ | ⟨hy, rfl⟩
        · exact Or.inl ⟨hy, hx, hTD.symm⟩
        · exact Or.inr (Or.inr ⟨hx, rfl⟩)
        · exact Or.inr (Or.inl ⟨hy, rfl⟩)⟩ }
  have hSpan : T.IsSpanning := fun v => Set.mem_univ v
  have h_out_adj : ∀ v (hv : v ∉ D) (y : V), T.Adj v y ↔ y = parent v hv := by
    intro v hv y
    constructor
    · intro h
      rcases h with ⟨hvD, _, _⟩ | ⟨_, rfl⟩ | ⟨hy, rfl⟩
      · exact absurd hvD hv
      · rfl
      · exact absurd (hparent_mem y hy) hv
    · rintro rfl
      exact Or.inr (Or.inl ⟨hv, rfl⟩)
  have hTConn : T.coe.Connected := by
    obtain ⟨d0, hd0⟩ := hConn.1
    haveI : Nonempty T.verts := ⟨⟨d0, Set.mem_univ d0⟩⟩
    have hD_reach : ∀ (x : V) (hx : x ∈ D) (y : V) (hy : y ∈ D),
        T.coe.Reachable ⟨x, Set.mem_univ x⟩ ⟨y, Set.mem_univ y⟩ := by
      intro x hx y hy
      obtain ⟨p⟩ := hTDtree.connected ⟨x, hx⟩ ⟨y, hy⟩
      let f : TD →g T.coe :=
        ⟨fun a => ⟨a.1, Set.mem_univ a.1⟩, fun {a b} h => Or.inl ⟨a.2, b.2, h⟩⟩
      exact ⟨p.map f⟩
    have h_to_d0 : ∀ x : T.verts, T.coe.Reachable x ⟨d0, Set.mem_univ d0⟩ := by
      rintro ⟨x, _⟩
      by_cases hx : x ∈ D
      · exact hD_reach x hx d0 hd0
      · have h1 : T.coe.Adj ⟨x, Set.mem_univ x⟩ ⟨parent x hx, Set.mem_univ _⟩ :=
          Or.inr (Or.inl ⟨hx, rfl⟩)
        exact (SimpleGraph.Adj.reachable h1).trans (hD_reach (parent x hx) (hparent_mem x hx) d0 hd0)
    exact SimpleGraph.Connected.mk fun x y => (h_to_d0 x).trans (h_to_d0 y).symm
  have hTAcyc : T.coe.IsAcyclic := by
    intro ⟨v, _⟩ p hp
    have hallD : ∀ w ∈ p.support, w.1 ∈ D := by
      intro ⟨w, _⟩ hw
      by_contra hwD
      have huniq : ∀ x y : T.verts, T.coe.Adj ⟨w, Set.mem_univ w⟩ x →
          T.coe.Adj ⟨w, Set.mem_univ w⟩ y → x = y := by
        intro ⟨x, _⟩ ⟨y, _⟩ hx hy
        have hx' : x = parent w hwD := (h_out_adj w hwD x).mp hx
        have hy' : y = parent w hwD := (h_out_adj w hwD y).mp hy
        exact Subtype.ext (hx'.trans hy'.symm)
      exact not_mem_support_of_isCycle_of_unique_adj p hp ⟨w, Set.mem_univ w⟩ huniq hw
    have hstep : ∀ {x y : T.verts}, (hx : x.1 ∈ D) → (hy : y.1 ∈ D) →
        T.coe.Adj x y → TD.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
      intro x y hx hy h
      rcases h with ⟨_, _, hTD⟩ | ⟨hnx, _⟩ | ⟨hny, _⟩
      · exact hTD
      · exact absurd hx hnx
      · exact absurd hy hny
    let pTD := liftWalkToTD hstep p hallD
    have hpTD_cyc : pTD.IsCycle := by
      have hlen : 3 ≤ pTD.length := by
        rw [length_liftWalkToTD]; exact hp.three_le_length
      have hne_nil : pTD ≠ .nil := by
        intro hnil; rw [hnil] at hlen; simp at hlen
      have hedges : pTD.edges.Nodup := by
        have h1 : pTD.edges.map (Sym2.map Subtype.val) = p.edges.map (Sym2.map Subtype.val) :=
          edges_liftWalkToTD hstep p hallD
        have hnodup_p : (p.edges.map (Sym2.map Subtype.val)).Nodup :=
          hp.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
        rw [← h1] at hnodup_p
        exact List.Nodup.of_map (Sym2.map Subtype.val) hnodup_p
      have htail : pTD.support.tail.Nodup := by
        have h1 : pTD.support.tail.map Subtype.val = p.support.tail.map Subtype.val := by
          rw [List.map_tail, List.map_tail, support_liftWalkToTD]
        have hnodup_p : (p.support.tail.map Subtype.val).Nodup :=
          hp.support_nodup.map Subtype.val_injective
        rw [← h1] at hnodup_p
        exact List.Nodup.of_map Subtype.val hnodup_p
      exact ⟨⟨⟨hedges⟩, hne_nil⟩, htail⟩
    exact hTDtree.isAcyclic pTD hpTD_cyc
  have hdeg1 : ∀ v : V, v ∉ D → ∀ [Fintype (T.neighborSet v)], T.degree v = 1 := by
    intro v hv _
    have hns : T.neighborSet v = {parent v hv} := by
      ext y
      simp only [Subgraph.mem_neighborSet, Set.mem_singleton_iff]
      exact h_out_adj v hv y
    unfold Subgraph.degree
    have heq : Fintype.card (T.neighborSet v) = Fintype.card ({parent v hv} : Set V) :=
      Fintype.card_congr (Equiv.setCongr hns)
    rw [heq]
    exact Fintype.card_unique
  exact ⟨T, hSpan, ⟨hTConn, hTAcyc⟩, hdeg1⟩

theorem ls_ge_of_cds (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) (hConn : IsConnectedSet G D) (hDom : IsDomSet G D) :
    ((Fintype.card V - D.card : ℕ) : ℝ) ≤ Ls G := by
  obtain ⟨T, hSpan, hTree, hdeg1⟩ := exists_spanningTree_of_cds G D hConn hDom
  have hsub : (Finset.univ \ D) ⊆ T.verts.toFinset.filter (fun v => T.degree v = 1) := by
    intro v hv
    rw [Finset.mem_sdiff] at hv
    rw [Finset.mem_filter, Set.mem_toFinset]
    exact ⟨hSpan v, hdeg1 v hv.2⟩
  have hcard : Fintype.card V - D.card ≤
      (T.verts.toFinset.filter (fun v => T.degree v = 1)).card := by
    calc Fintype.card V - D.card = (Finset.univ \ D).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ]
      _ ≤ (T.verts.toFinset.filter (fun v => T.degree v = 1)).card := Finset.card_le_card hsub
  exact (Nat.cast_le.mpr hcard).trans (ls_ge_card_leaves G T hSpan hTree)

/-! ## Second-Smallest Degree Branch Split -/

omit [DecidableEq V] in
theorem card_lt_secondSmallestDegree_le_one [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Finset.univ.filter fun v : V => G.degree v < secondSmallestDegree G).card ≤ 1 := by
  let ds := degreeSequence G
  have hlen : 2 ≤ ds.length := by
    simpa [ds, degreeSequence] using Nat.succ_le_of_lt (Fintype.one_lt_card (α := V))
  obtain ⟨a, b, tail, hds⟩ : ∃ a b tail, ds = a :: b :: tail := by
    cases h : ds with
    | nil => simp [h] at hlen
    | cons a rest =>
      cases hrest : rest with
      | nil => simp [h, hrest] at hlen
      | cons b tail => exact ⟨a, b, tail, rfl⟩
  have hb : secondSmallestDegree G = b := by
    simp [secondSmallestDegree, ds, hds]
  rw [hb]
  have hsorted : ds.Pairwise (· ≤ ·) := by simp [ds, degreeSequence]
  rw [hds] at hsorted
  have htail_ge : ∀ x ∈ tail, b ≤ x := (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1
  have hcount_tail : (tail.filter (· < b)).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro x hx
    have := htail_ge x hx
    simp only [decide_eq_true_eq]; omega
  have hcount_ds : (ds.filter (· < b)).length ≤ 1 := by
    rw [hds]
    simp only [List.filter_cons, lt_self_iff_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp [hcount_tail]
  have hcoe : (↑ds : Multiset ℕ) = Finset.univ.val.map (fun v : V => G.degree v) := by
    simp [ds, degreeSequence]
  have hfilt : (Finset.univ.filter fun v : V => G.degree v < b).card =
      (ds.filter (· < b)).length := by
    have h1 : (Finset.univ.filter fun v : V => G.degree v < b).card =
        Multiset.card ((Finset.univ.val.map fun v : V => G.degree v).filter (· < b)) := by
      rw [← Finset.card_val, Finset.filter_val, Multiset.filter_map, Multiset.card_map]; rfl
    rw [h1, ← hcoe]; simp
  omega

theorem branch_split_of_secondSmallestDegree [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ v : V, secondSmallestDegree G ≤ G.degree v) ∨
    (∃ z : V, G.degree z < secondSmallestDegree G ∧
      ∀ v : V, v ≠ z → secondSmallestDegree G ≤ G.degree v) := by
  let S := Finset.univ.filter fun v : V => G.degree v < secondSmallestDegree G
  have hle : S.card ≤ 1 := card_lt_secondSmallestDegree_le_one G
  by_cases hEmpty : S = ∅
  · left
    intro v
    by_contra hlt
    push Not at hlt
    have hv : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt⟩
    rw [hEmpty] at hv
    exact Finset.notMem_empty v hv
  · right
    obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
    refine ⟨z, (Finset.mem_filter.mp hz).2, ?_⟩
    intro v hvz
    by_contra hlt
    push Not at hlt
    have hv : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt⟩
    exact hvz (Finset.card_le_one.mp hle v hv z hz)

/-! ## Every Tree on `n ≥ 2` Vertices Has ≥ 2 Leaves (`conjecture190` for `s ≤ 1`!) -/

lemma one_le_length_of_ne {W : Type*} {H : SimpleGraph W} {u v : W}
    (q : H.Walk u v) (huv : u ≠ v) : 1 ≤ q.length := by
  cases q with
  | nil => exact absurd rfl huv
  | cons _ _ => simp

lemma unique_adj_start_of_max_path {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (hTree : H.IsTree)
    {a b : W} (p : H.Walk a b) (hp : p.IsPath) (hlen : 1 ≤ p.length)
    (hmax : ∀ (u v : W) (q : H.Walk u v), q.IsPath → q.length ≤ p.length) :
    ∃ w : W, ∀ x : W, H.Adj a x ↔ x = w := by
  cases p with
  | nil => simp at hlen
  | @cons _ w _ hadj rest =>
    refine ⟨w, fun x => ⟨fun hax => ?_, fun hxw => hxw ▸ hadj⟩⟩
    by_contra hxw
    by_cases hx_mem : x ∈ (Walk.cons hadj rest).support
    · have hxa : x ≠ a := hax.ne.symm
      have hx_rest : x ∈ rest.support := by simpa [Walk.support_cons, hxa] using hx_mem
      have hnod_p := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnod_p
      have ha_not_rest : a ∉ rest.support := hnod_p.1
      have hrest_path : rest.IsPath := by rw [Walk.isPath_def]; exact hnod_p.2
      let q_rest := rest.takeUntil x hx_rest
      have hq_rest_path : q_rest.IsPath := hrest_path.takeUntil hx_rest
      have ha_not_qrest : a ∉ q_rest.support := fun h =>
        ha_not_rest (Walk.support_takeUntil_subset_support rest hx_rest h)
      let q : H.Walk a x := Walk.cons hadj q_rest
      have hq_path : q.IsPath := by
        rw [Walk.isPath_def]
        exact List.nodup_cons.mpr ⟨ha_not_qrest, hq_rest_path.support_nodup⟩
      let cyc : H.Walk x x := Walk.cons hax.symm q
      have hcyc : cyc.IsCycle := by
        have hne_nil : cyc ≠ .nil := by simp [cyc]
        have htail : cyc.support.tail.Nodup := by
          simp only [cyc, Walk.support_cons, List.tail_cons]
          exact hq_path.support_nodup
        have hedges : cyc.edges.Nodup := by
          simp only [cyc, Walk.edges_cons, List.nodup_cons]
          refine ⟨?_, hq_path.edges_nodup⟩
          intro hmem
          simp only [q, Walk.edges_cons, List.mem_cons] at hmem
          rcases hmem with heq | hmem_rest
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨hx_a, _⟩ | ⟨hx_w, _⟩
            · exact hxa hx_a
            · exact hxw hx_w
          · have ha_mem : a ∈ q_rest.support :=
              Walk.mem_support_of_mem_edges hmem_rest (by simp)
            exact ha_not_qrest ha_mem
        exact ⟨⟨⟨hedges⟩, hne_nil⟩, htail⟩
      exact hTree.isAcyclic cyc hcyc
    · let q : H.Walk x b := Walk.cons hax.symm (Walk.cons hadj rest)
      have hq_path : q.IsPath := by
        rw [Walk.isPath_def]
        change (x :: (Walk.cons hadj rest).support).Nodup
        exact List.nodup_cons.mpr ⟨hx_mem, hp.support_nodup⟩
      have hle := hmax x b q hq_path
      simp [q] at hle

theorem two_le_leaves_of_isTree [Nontrivial V] {G : SimpleGraph V}
    (T : Subgraph G) (hSpan : T.IsSpanning) (hTree : IsTree T.coe) :
    2 ≤ (T.verts.toFinset.filter (fun v => T.degree v = 1)).card := by
  have h1lt : 1 < Fintype.card V := Fintype.one_lt_card
  obtain ⟨x0, y0, hxy0⟩ := Fintype.exists_pair_of_one_lt_card h1lt
  let lens : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
    (fun k => ∃ (a b : T.verts) (p : T.coe.Walk a b), p.IsPath ∧ p.length = k)
  have hpath_le : ∀ {a b : T.verts} (p : T.coe.Walk a b), p.IsPath → p.length < Fintype.card V := by
    intro a b p hp
    have h1 : p.support.length ≤ Fintype.card T.verts := hp.support_nodup.length_le_card
    have h2 : p.support.length = p.length + 1 := Walk.length_support p
    have h3 : Fintype.card T.verts ≤ Fintype.card V := Fintype.card_subtype_le _
    omega
  have hlens_ne : lens.Nonempty := by
    obtain ⟨w⟩ := hTree.connected ⟨x0, hSpan x0⟩ ⟨y0, hSpan y0⟩
    let q := w.toPath
    refine ⟨q.1.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
      ⟨x0, hSpan x0⟩, ⟨y0, hSpan y0⟩, q.1, q.2, rfl⟩⟩
    have := hpath_le q.1 q.2; omega
  let kmax := lens.max' hlens_ne
  have hkmax_mem : kmax ∈ lens := Finset.max'_mem lens hlens_ne
  obtain ⟨a, b, p, hp, hplen⟩ := (Finset.mem_filter.mp hkmax_mem).2
  have hkmax_ge1 : 1 ≤ kmax := by
    obtain ⟨w⟩ := hTree.connected ⟨x0, hSpan x0⟩ ⟨y0, hSpan y0⟩
    let q := w.toPath
    have hne : (⟨x0, hSpan x0⟩ : T.verts) ≠ ⟨y0, hSpan y0⟩ := fun h => hxy0 (congrArg Subtype.val h)
    have hq_ge1 : 1 ≤ q.1.length := one_le_length_of_ne q.1 hne
    have hq_in : q.1.length ∈ lens := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hpath_le q.1 q.2; omega),
       ⟨x0, hSpan x0⟩, ⟨y0, hSpan y0⟩, q.1, q.2, rfl⟩
    exact hq_ge1.trans (Finset.le_max' lens _ hq_in)
  have hmax : ∀ (u v : T.verts) (q : T.coe.Walk u v), q.IsPath → q.length ≤ p.length := by
    intro u v q hq
    have hq_in : q.length ∈ lens := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hpath_le q hq; omega), u, v, q, hq, rfl⟩
    rw [hplen]
    exact Finset.le_max' lens _ hq_in
  have hdeg_of_uniq : ∀ (u : T.verts), (∃ w : T.verts, ∀ x : T.verts, T.coe.Adj u x ↔ x = w) →
      ∀ (inst : Fintype (T.neighborSet u.1)), @Subgraph.degree V G T u.1 inst = 1 := by
    rintro u ⟨w, hw⟩ inst
    have hns : T.neighborSet u.1 = {w.1} := by
      ext y
      simp only [Subgraph.mem_neighborSet, Set.mem_singleton_iff]
      constructor
      · intro hy
        exact congrArg Subtype.val ((hw ⟨y, hSpan y⟩).mp hy)
      · rintro rfl
        exact (hw w).mpr rfl
    change @Fintype.card (T.neighborSet u.1) inst = 1
    have heq : @Fintype.card (T.neighborSet u.1) inst = Fintype.card ({w.1} : Set V) :=
      @Fintype.card_congr _ _ inst _ (Equiv.setCongr hns)
    rw [heq]
    exact Fintype.card_unique
  have ha_deg : ∀ (inst : Fintype (T.neighborSet a.1)), @Subgraph.degree V G T a.1 inst = 1 :=
    hdeg_of_uniq a (unique_adj_start_of_max_path hTree p hp (by omega) hmax)
  have hb_deg : ∀ (inst : Fintype (T.neighborSet b.1)), @Subgraph.degree V G T b.1 inst = 1 := by
    apply hdeg_of_uniq b
    apply unique_adj_start_of_max_path hTree p.reverse hp.reverse (by simp; omega)
    intro u v q hq
    rw [Walk.length_reverse]
    exact hmax u v q hq
  have hab_ne : a.1 ≠ b.1 := by
    intro heq
    have hab : a = b := Subtype.ext heq
    subst hab
    have hnod := hp.support_nodup
    cases p with
    | nil => simp at hplen; omega
    | cons _ rest =>
      rw [Walk.support_cons, List.nodup_cons] at hnod
      exact hnod.1 (Walk.end_mem_support rest)
  have hsub : ({a.1, b.1} : Finset V) ⊆ T.verts.toFinset.filter (fun v => T.degree v = 1) := by
    intro x hx
    rw [Finset.mem_filter, Set.mem_toFinset]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨hSpan a.1, ha_deg _⟩
    · rw [Finset.mem_singleton.mp hx]
      exact ⟨hSpan b.1, hb_deg _⟩
  calc 2 = ({a.1, b.1} : Finset V).card := (Finset.card_pair hab_ne).symm
    _ ≤ (T.verts.toFinset.filter (fun v => T.degree v = 1)).card := Finset.card_le_card hsub

/-- Every connected nontrivial graph satisfies `2 ≤ Ls G`. -/
theorem two_le_Ls [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    (2 : ℝ) ≤ Ls G := by
  obtain ⟨v0⟩ := hG.nonempty
  obtain ⟨T0, hT0le, hT0tree⟩ := hG.exists_isTree_le
  let T : Subgraph G :=
    { verts := Set.univ
      Adj := T0.Adj
      adj_sub := fun h => hT0le h
      edge_vert := fun _ => Set.mem_univ _
      symm := T0.symm }
  have hSpan : T.IsSpanning := fun _ => Set.mem_univ _
  have hTree : IsTree T.coe := by
    let e : T0 ≃g T.coe :=
      { toFun := fun v => ⟨v, Set.mem_univ v⟩
        invFun := fun v => v.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    refine ⟨?_, ?_⟩
    · haveI : Nonempty T.verts := ⟨⟨v0, Set.mem_univ v0⟩⟩
      exact SimpleGraph.Connected.mk fun x y => by
        obtain ⟨p⟩ := hT0tree.connected x.1 y.1
        exact ⟨p.map e.toHom⟩
    · intro x p hp
      have hcy : (p.map e.symm.toHom).IsCycle := by
        have hne : p.map e.symm.toHom ≠ .nil := by
          intro h
          have : (p.map e.symm.toHom).length = 0 := by rw [h]; rfl
          rw [Walk.length_map] at this
          have := hp.three_le_length; omega
        have hedges : (p.map e.symm.toHom).edges.Nodup := by
          rw [Walk.edges_map]
          exact hp.edges_nodup.map (Sym2.map.injective e.symm.injective)
        have htail : (p.map e.symm.toHom).support.tail.Nodup := by
          rw [Walk.support_map, ← List.map_tail]
          exact hp.support_nodup.map e.symm.injective
        exact ⟨⟨⟨hedges⟩, hne⟩, htail⟩
      exact hT0tree.isAcyclic (p.map e.symm.toHom) hcy
  have h2 := two_le_leaves_of_isTree T hSpan hTree
  exact (Nat.cast_le.mpr h2).trans (ls_ge_card_leaves G T hSpan hTree)

/-- **WOWII #190 for `secondSmallestDegree G ≤ 1`** (vacuously true since `Ls G ≥ 2`!). -/
theorem conjecture190_of_s_le_one [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hLs : (Ls G + 1) / 2 ≤ secondSmallestDegree G)
    (hs : secondSmallestDegree G ≤ 1) :
    IsTraceable G := by
  have h2 : (2 : ℝ) ≤ Ls G := two_le_Ls G hG
  have hsR : (secondSmallestDegree G : ℝ) ≤ 1 := by exact_mod_cast hs
  linarith

end WOWII190
