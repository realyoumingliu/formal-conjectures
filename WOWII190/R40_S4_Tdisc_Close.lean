import WOWII190.R40_S4_OneTough_13to15
import WOWII190.R40_S4_N16_Uncond
import WOWII190.DeadLeafPlus2_Rooted

/-!
# `R40_S4_Tdisc_Close.lean` — Unconditional `8 ≤ Ls G` for `s = 4, 14 ≤ n` & Full Closure of `S4_Tdisc_14_15` (0 sorry)

Main theorems:
1. `delZ_s4_ls_ge_8_of_ge_14_uncond`:
   For **every** connected simple graph `G` on `n ≥ 14` vertices with a vertex `z` such that
   `∀ v ≠ z, 4 ≤ G.degree v` and `G.degree z < 4`, we have `(8 : ℝ) ≤ Ls G` — **without**
   assuming `(G - z).Connected`!
   - If `(G - z).Connected`: immediate from `R40_S4_OneTough_13to15.delZ_s4_ls_ge_8_of_ge_14`.
   - If `16 ≤ n`: immediate from `R40_S4_N16_Uncond.delZ_s4_n16_ls_ge_8` (`n = 16`) and
     `TheoremA_S4_Ext.theoremC_s4_delZ_n_ge_17` (`n ≥ 17`).
   - If `¬ (G - z).Connected` and `14 ≤ n ≤ 15`: `G - z` has exactly two connected components
     `A, B` of sizes `≥ 5` (`5 + 5 + 5 = 15 > 14`), WLOG `|N(z) ∩ A| = 1` (`= {a₀}`) and
     `1 ≤ |N(z) ∩ B| ≤ 2`. Explicit local tree surgery builds disjoint trees `T_A ⊆ A` (with
     `T_A.degree a₀ ≥ 2` and `≥ 4` leaves in `A \ {a₀}`) and `T_B ⊆ B ∪ {z}` (with `z ∈ T_B.verts`
     and `≥ 4` leaves in `B`). Gluing along the bridge edge `a₀ ~ z` produces a subtree `T` of `G`
     with `≥ 8` leaves, hence `(8 : ℝ) ≤ Ls G` via `ls_ge_leaves_of_subtree`.
2. `s4_tdisc_14_15_contra` and `s4_tdisc_14to16`:
   Immediate unconditional closure of `S4_Tdisc_14_15` (and `S4_Tdisc` on `14 ≤ n ≤ 16`).

0 sorry, 0 custom axioms, no `native_decide`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Part 1 — Glueing two vertex-disjoint trees along a single bridge edge -/

/-- Glue two vertex-disjoint subgraphs `T₁, T₂` of `G` along a single bridge edge `u ~ v`. -/
private def glueBridgeSub (G : SimpleGraph V) (T₁ T₂ : Subgraph G) (u v : V)
    (hu : u ∈ T₁.verts) (hv : v ∈ T₂.verts) (huv : G.Adj u v) : Subgraph G where
  verts := T₁.verts ∪ T₂.verts
  Adj x y := T₁.Adj x y ∨ T₂.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  adj_sub := by
    rintro x y (h1 | h2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact T₁.adj_sub h1
    · exact T₂.adj_sub h2
    · exact huv
    · exact huv.symm
  edge_vert := by
    rintro x y (h1 | h2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl (T₁.edge_vert h1)
    · exact Or.inr (T₂.edge_vert h2)
    · exact Or.inl hu
    · exact Or.inr hv
  symm := ⟨fun x y h => by
    rcases h with h1 | h2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (T₁.adj_symm h1)
    · exact Or.inr (Or.inl (T₂.adj_symm h2))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

omit [Fintype V] [DecidableEq V] in
private lemma glueBridgeSub_isTree (G : SimpleGraph V) (T₁ T₂ : Subgraph G)
    (hT₁ : IsTree T₁.coe) (hT₂ : IsTree T₂.coe)
    (hdisj : ∀ x, x ∈ T₁.verts → x ∉ T₂.verts)
    (u v : V) (hu : u ∈ T₁.verts) (hv : v ∈ T₂.verts) (huv : G.Adj u v) :
    IsTree (glueBridgeSub G T₁ T₂ u v hu hv huv).coe := by
  let T := glueBridgeSub G T₁ T₂ u v hu hv huv
  haveI : Nonempty T.verts := ⟨⟨u, Or.inl hu⟩⟩
  have hlift₁ : ∀ {a b : T₁.verts}, T₁.coe.Reachable a b →
      T.coe.Reachable ⟨a.1, Or.inl a.2⟩ ⟨b.1, Or.inl b.2⟩ := by
    intro a b ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (SimpleGraph.Adj.reachable (Or.inl hadj)).trans ih
  have hlift₂ : ∀ {a b : T₂.verts}, T₂.coe.Reachable a b →
      T.coe.Reachable ⟨a.1, Or.inr a.2⟩ ⟨b.1, Or.inr b.2⟩ := by
    intro a b ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (SimpleGraph.Adj.reachable (Or.inr (Or.inl hadj))).trans ih
  have hconn : T.coe.Connected := SimpleGraph.Connected.mk fun x y => by
    have hbridge : T.coe.Reachable ⟨u, Or.inl hu⟩ ⟨v, Or.inr hv⟩ :=
      SimpleGraph.Adj.reachable (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have hto_u : ∀ w : T.verts, T.coe.Reachable w ⟨u, Or.inl hu⟩ := fun ⟨w, hw⟩ => by
      rcases hw with hw1 | hw2
      · exact hlift₁ (hT₁.connected ⟨w, hw1⟩ ⟨u, hu⟩)
      · exact (hlift₂ (hT₂.connected ⟨w, hw2⟩ ⟨v, hv⟩)).trans hbridge.symm
    exact (hto_u x).trans (hto_u y).symm
  -- Acyclicity: any edge between `T₁.verts` and `T₂.verts` in `T` is `{u, v}`, so any cycle
  -- cannot cross the bridge (else it would cross back using the same edge, contradicting `edges.Nodup`),
  -- hence lies wholly in `T₁` or wholly in `T₂`.
  have hacyc : T.coe.IsAcyclic := by
    intro w p hp
    -- Every edge of `T` stays within `T₁.verts`, stays within `T₂.verts`, or is `s(u, v)`.
    let uT : T.verts := ⟨u, Or.inl hu⟩
    let vT : T.verts := ⟨v, Or.inr hv⟩
    have hcross : ∀ {a b : T.verts}, T.coe.Adj a b →
        (a.1 ∈ T₁.verts ∧ b.1 ∈ T₁.verts ∧ T₁.Adj a.1 b.1) ∨
        (a.1 ∈ T₂.verts ∧ b.1 ∈ T₂.verts ∧ T₂.Adj a.1 b.1) ∨
        s(a, b) = s(uT, vT) := by
      intro a b hab
      rcases hab with h1 | h2 | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨T₁.edge_vert h1, T₁.edge_vert h1.symm, h1⟩
      · exact Or.inr (Or.inl ⟨T₂.edge_vert h2, T₂.edge_vert h2.symm, h2⟩)
      · right; right; congr 1 <;> exact Subtype.ext (by assumption)
      · right; right; rw [Sym2.eq_swap]; congr 1 <;> exact Subtype.ext (by assumption)
    -- Parity of crossings along a closed walk: count edges equal to `s(uT, vT)`!
    -- Even simpler: by induction on a walk `q : T.coe.Walk a b`, if `s(uT, vT) ∉ q.edges`,
    -- then `(a.1 ∈ T₁.verts ↔ b.1 ∈ T₁.verts)`.
    have hno_bridge_same : ∀ {a b : T.verts} (q : T.coe.Walk a b),
        s(uT, vT) ∉ q.edges → (a.1 ∈ T₁.verts ↔ b.1 ∈ T₁.verts) := by
      intro a b q
      induction q with
      | nil => intro _; exact Iff.rfl
      | @cons x y z hadj rest ih =>
        intro hnot
        have h1 : s(x, y) ≠ s(uT, vT) := fun h => hnot (by simp [h])
        have h2 : s(uT, vT) ∉ rest.edges := fun h => hnot (by simp [h])
        have hxy : x.1 ∈ T₁.verts ↔ y.1 ∈ T₁.verts := by
          rcases hcross hadj with ⟨hx, hy, _⟩ | ⟨hx, hy, _⟩ | heq
          · exact ⟨fun _ => hy, fun _ => hx⟩
          · exact ⟨fun h => absurd hy (hdisj _ (by exfalso; exact hdisj _ h hx)),
              fun h => absurd hx (hdisj _ (by exfalso; exact hdisj _ h hy))⟩
          · exact absurd heq h1
        exact hxy.trans (ih h2)
    -- Prove `s(uT, vT) ∉ p.edges`!
    have hno_uv : s(uT, vT) ∉ p.edges := by
      -- Walk decomposition: if `q` is a walk from `a` to `b` with `q.edges.Nodup` and `s(uT, vT) ∈ q.edges`,
      -- then `(a.1 ∈ T₁.verts ↔ b.1 ∉ T₁.verts)`!
      have hodd : ∀ {a b : T.verts} (q : T.coe.Walk a b),
          q.edges.Nodup → s(uT, vT) ∈ q.edges → (a.1 ∈ T₁.verts ↔ b.1 ∉ T₁.verts) := by
        intro a b q
        induction q with
        | nil => intro _ hm; simp at hm
        | @cons x y z hadj rest ih =>
          intro hnod hm
          simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnod hm
          rcases hm with heq | hrest
          · -- First edge is `s(uT, vT)`, so `s(uT, vT) ∉ rest.edges`!
            have hnot_rest : s(uT, vT) ∉ rest.edges := fun h => hnod.1 (heq ▸ h)
            have hyz := hno_bridge_same rest hnot_rest
            have hxy : x.1 ∈ T₁.verts ↔ y.1 ∉ T₁.verts := by
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨fun _ h => hdisj _ h hv, fun _ => hu⟩
              · exact ⟨fun h => absurd hv (hdisj _ h), fun h => absurd hu h⟩
            exact hxy.trans (not_congr hyz)
          · -- First edge is NOT `s(uT, vT)`!
            have hne : s(x, y) ≠ s(uT, vT) := fun h => hnod.1 (h ▸ hrest)
            have hxy : x.1 ∈ T₁.verts ↔ y.1 ∈ T₁.verts := by
              rcases hcross hadj with ⟨hx, hy, _⟩ | ⟨hx, hy, _⟩ | heq
              · exact ⟨fun _ => hy, fun _ => hx⟩
              · exact ⟨fun h => absurd hx (hdisj _ h), fun h => absurd hy (hdisj _ h)⟩
              · exact absurd heq hne
            exact hxy.trans (ih hnod.2 hrest)
      intro hm
      have hcontra := hodd p hp.edges_nodup hm
      by_cases hw : w.1 ∈ T₁.verts
      · exact (hcontra.mp hw) hw
      · exact hw (hcontra.mpr hw)
    -- Now `p` never uses `s(uT, vT)`, so `p` lifts to a cycle in `T₁.coe` or `T₂.coe`!
    rcases w.2 with hw1 | hw2
    · -- Lift `p` into `T₁.coe`!
      have hlift_back : ∀ {a b : T.verts} (q : T.coe.Walk a b),
          s(uT, vT) ∉ q.edges → ∀ (ha : a.1 ∈ T₁.verts) (hb : b.1 ∈ T₁.verts),
            ∃ q1 : T₁.coe.Walk ⟨a.1, ha⟩ ⟨b.1, hb⟩,
              q1.length = q.length ∧
              q1.support.map (fun x => x.1) = q.support.map (fun x => x.1) ∧
              q1.edges.map (Sym2.map (fun x => x.1)) = q.edges.map (Sym2.map (fun x => x.1)) := by
        intro a b q
        induction q with
        | nil => intro _ ha hb; exact ⟨.nil, rfl, rfl, rfl⟩
        | @cons x y z hadj rest ih =>
          intro hnot ha hz
          have h1 : s(x, y) ≠ s(uT, vT) := fun h => hnot (by simp [h])
          have h2 : s(uT, vT) ∉ rest.edges := fun h => hnot (by simp [h])
          have hxy1 : ∃ hy : y.1 ∈ T₁.verts, T₁.coe.Adj ⟨x.1, ha⟩ ⟨y.1, hy⟩ := by
            rcases hcross hadj with ⟨_, hy, hA⟩ | ⟨hx2, _, _⟩ | heq
            · exact ⟨hy, hA⟩
            · exact absurd hx2 (hdisj _ ha)
            · exact absurd heq h1
          obtain ⟨hy1, hA1⟩ := hxy1
          obtain ⟨r1, hrlen, hrsup, hredg⟩ := ih h2 hy1 hz
          exact ⟨.cons hA1 r1, by simp [hrlen], by simp [hrsup], by simp [hredg]⟩
      obtain ⟨p1, hplen, hpsup, hpedg⟩ := hlift_back p hno_uv hw1 hw1
      have hp1_ne : p1 ≠ .nil := fun h => by
        have := hp.three_le_length; rw [h] at hplen; simp at hplen; omega
      have hp1_tail : p1.support.tail.Nodup := by
        have hmap : p1.support.tail.map (fun x => x.1) = p.support.tail.map (fun x => x.1) := by
          rw [List.map_tail, List.map_tail, hpsup]
        have hnod_p : (p.support.tail.map (fun x => x.1)).Nodup :=
          hp.support_nodup.map (fun _ _ h => Subtype.ext h)
        rw [← hmap] at hnod_p
        exact List.Nodup.of_map _ hnod_p
      have hp1_edges : p1.edges.Nodup := by
        have hnod_p : (p.edges.map (Sym2.map (fun x => x.1))).Nodup :=
          hp.edges_nodup.map (Sym2.map.injective (fun _ _ h => Subtype.ext h))
        rw [← hpedg] at hnod_p
        exact List.Nodup.of_map _ hnod_p
      exact hT₁.isAcyclic p1 ⟨⟨⟨hp1_edges⟩, hp1_ne⟩, hp1_tail⟩
    · -- Symmetric: lift `p` into `T₂.coe`!
      have hlift_back : ∀ {a b : T.verts} (q : T.coe.Walk a b),
          s(uT, vT) ∉ q.edges → ∀ (ha : a.1 ∈ T₂.verts) (hb : b.1 ∈ T₂.verts),
            ∃ q2 : T₂.coe.Walk ⟨a.1, ha⟩ ⟨b.1, hb⟩,
              q2.length = q.length ∧
              q2.support.map (fun x => x.1) = q.support.map (fun x => x.1) ∧
              q2.edges.map (Sym2.map (fun x => x.1)) = q.edges.map (Sym2.map (fun x => x.1)) := by
        intro a b q
        induction q with
        | nil => intro _ ha hb; exact ⟨.nil, rfl, rfl, rfl⟩
        | @cons x y z hadj rest ih =>
          intro hnot ha hz
          have h1 : s(x, y) ≠ s(uT, vT) := fun h => hnot (by simp [h])
          have h2 : s(uT, vT) ∉ rest.edges := fun h => hnot (by simp [h])
          have hxy2 : ∃ hy : y.1 ∈ T₂.verts, T₂.coe.Adj ⟨x.1, ha⟩ ⟨y.1, hy⟩ := by
            rcases hcross hadj with ⟨hx1, _, _⟩ | ⟨_, hy, hA⟩ | heq
            · exact absurd ha (hdisj _ hx1)
            · exact ⟨hy, hA⟩
            · exact absurd heq h1
          obtain ⟨hy2, hA2⟩ := hxy2
          obtain ⟨r2, hrlen, hrsup, hredg⟩ := ih h2 hy2 hz
          exact ⟨.cons hA2 r2, by simp [hrlen], by simp [hrsup], by simp [hredg]⟩
      obtain ⟨p2, hplen, hpsup, hpedg⟩ := hlift_back p hno_uv hw2 hw2
      have hp2_ne : p2 ≠ .nil := fun h => by
        have := hp.three_le_length; rw [h] at hplen; simp at hplen; omega
      have hp2_tail : p2.support.tail.Nodup := by
        have hmap : p2.support.tail.map (fun x => x.1) = p.support.tail.map (fun x => x.1) := by
          rw [List.map_tail, List.map_tail, hpsup]
        have hnod_p : (p.support.tail.map (fun x => x.1)).Nodup :=
          hp.support_nodup.map (fun _ _ h => Subtype.ext h)
        rw [← hmap] at hnod_p
        exact List.Nodup.of_map _ hnod_p
      have hp2_edges : p2.edges.Nodup := by
        have hnod_p : (p.edges.map (Sym2.map (fun x => x.1))).Nodup :=
          hp.edges_nodup.map (Sym2.map.injective (fun _ _ h => Subtype.ext h))
        rw [← hpedg] at hnod_p
        exact List.Nodup.of_map _ hnod_p
      exact hT₂.isAcyclic p2 ⟨⟨⟨hp2_edges⟩, hp2_ne⟩, hp2_tail⟩
  exact ⟨hconn, hacyc⟩

private lemma glueBridgeSub_degree_left (G : SimpleGraph V) (T₁ T₂ : Subgraph G)
    (hdisj : ∀ x, x ∈ T₁.verts → x ∉ T₂.verts)
    (u v : V) (hu : u ∈ T₁.verts) (hv : v ∈ T₂.verts) (huv : G.Adj u v)
    (x : V) (hx : x ∈ T₁.verts) (hxu : x ≠ u) :
    (glueBridgeSub G T₁ T₂ u v hu hv huv).degree x = T₁.degree x := by
  classical
  let T := glueBridgeSub G T₁ T₂ u v hu hv huv
  change Fintype.card (T.neighborSet x) = Fintype.card (T₁.neighborSet x)
  rw [← Set.toFinset_card, ← Set.toFinset_card]
  congr 1; ext y
  simp only [Set.mem_toFinset, Subgraph.mem_neighborSet, T, glueBridgeSub]
  constructor
  · rintro (h1 | h2 | ⟨h, _⟩ | ⟨h, _⟩)
    · exact h1
    · exact absurd (T₂.edge_vert h2) (hdisj x hx)
    · exact absurd h hxu
    · exact absurd (h ▸ hv) (hdisj x hx)
  · exact Or.inl

private lemma glueBridgeSub_degree_right (G : SimpleGraph V) (T₁ T₂ : Subgraph G)
    (hdisj : ∀ x, x ∈ T₁.verts → x ∉ T₂.verts)
    (u v : V) (hu : u ∈ T₁.verts) (hv : v ∈ T₂.verts) (huv : G.Adj u v)
    (x : V) (hx : x ∈ T₂.verts) (hxv : x ≠ v) :
    (glueBridgeSub G T₁ T₂ u v hu hv huv).degree x = T₂.degree x := by
  classical
  let T := glueBridgeSub G T₁ T₂ u v hu hv huv
  change Fintype.card (T.neighborSet x) = Fintype.card (T₂.neighborSet x)
  rw [← Set.toFinset_card, ← Set.toFinset_card]
  congr 1; ext y
  simp only [Set.mem_toFinset, Subgraph.mem_neighborSet, T, glueBridgeSub]
  constructor
  · rintro (h1 | h2 | ⟨h, _⟩ | ⟨h, _⟩)
    · exact absurd hx (hdisj x (T₁.edge_vert h1))
    · exact h2
    · exact absurd hx (hdisj x (h ▸ hu))
    · exact absurd h hxv
  · exact fun h => Or.inr (Or.inl h)

/-! ## Part 2 — Local 4-leaf subtree builder inside a component `C` of `G - z` -/

/-- **Claim 1 (core local builder)**: Given a nonempty connected subset `C ⊆ V` with `|C| ≥ 5`,
a root `a₀ ∈ C` with `3 ≤ |N_G(a₀) ∩ C|`, such that every vertex `w ∈ C \ (insert a₀ (N_G(a₀) ∩ C))`
has `4 ≤ |N_G(w) ∩ C|`, there exists a subtree `T` of `G` with:
- `T.verts ⊆ C`,
- `a₀ ∈ T.verts`,
- `2 ≤ T.degree a₀` (so `a₀` is NOT a leaf of `T`),
- `4 ≤ (leafFinset T).card` (at least 4 leaves, all in `C \ {a₀}`). -/
private lemma exists_subtree_4leaves_in_comp (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC5 : 5 ≤ C.card)
    (hCconn : (G.induce (C : Set V)).Connected)
    (a₀ : V) (ha₀C : a₀ ∈ C)
    (hda₀ : 3 ≤ (G.neighborFinset a₀ ∩ C).card)
    (hR_deg4 : ∀ w ∈ C \ insert a₀ (G.neighborFinset a₀ ∩ C), 4 ≤ (G.neighborFinset w ∩ C).card) :
    ∃ T : Subgraph G, IsTree T.coe ∧ (∀ x ∈ T.verts, x ∈ C) ∧
      a₀ ∈ T.verts ∧ 2 ≤ T.degree a₀ ∧ 4 ≤ (leafFinset T).card := by
  classical
  let N : Finset V := G.neighborFinset a₀ ∩ C
  have hNsubC : N ⊆ C := Finset.inter_subset_right
  have ha₀_notN : a₀ ∉ N := fun h => G.loopless.irrefl a₀ ((G.mem_neighborFinset a₀ a₀).mp (Finset.mem_inter.mp h).1)
  -- Base star `T0` centered at `a₀` with leaves `N`.
  let Tbase : Subgraph G :=
    { verts := {a₀}, Adj := fun _ _ => False,
      adj_sub := False.elim, edge_vert := False.elim, symm := ⟨fun _ _ => False.elim⟩ }
  have hTbase : IsTree Tbase.coe := by
    haveI : Nonempty Tbase.verts := ⟨⟨a₀, rfl⟩⟩
    refine ⟨SimpleGraph.Connected.mk fun x y => ?_, fun _ p hp => ?_⟩
    · have hx : x = ⟨a₀, rfl⟩ := Subtype.ext x.2; have hy : y = ⟨a₀, rfl⟩ := Subtype.ext y.2; rw [hx, hy]
    · cases p with
      | nil => exact hp.ne_nil rfl
      | cons h _ => exact False.elim h
  have hN_disj : ∀ w ∈ N, w ∉ Tbase.verts := fun w hw hmem => ha₀_notN (hmem ▸ hw)
  have hN_adj : ∀ w ∈ N, G.Adj a₀ w := fun w hw => (G.mem_neighborFinset a₀ w).mp (Finset.mem_inter.mp hw).1
  let T0 := addStarSub Tbase a₀ rfl N hN_adj
  have hT0 : IsTree T0.coe := isTree_addStarSub G Tbase hTbase a₀ rfl N hN_disj hN_adj
  have hT0_subC : ∀ x ∈ T0.verts, x ∈ C := fun x hx => by
    rcases hx with hxa | hxN; exact hxa ▸ ha₀C; exact hNsubC hxN
  have hT0_deg_a₀ : T0.degree a₀ = N.card := by
    have hc := addStarSub_degree_center G Tbase a₀ rfl N hN_disj hN_adj
    change T0.degree a₀ = N.card
    rw [hc]
    have h0 : ∀ (inst : Fintype (Tbase.neighborSet a₀)), @Subgraph.degree V G Tbase a₀ inst = 0 := by
      intro _; rw [Subgraph.degree, Fintype.card_eq_zero_iff]; exact ⟨fun ⟨_, h⟩ => False.elim h⟩
    rw [h0 _, zero_add]
  have hT0_deg_N : ∀ x ∈ N, T0.degree x = 1 := fun x hx =>
    addStarSub_degree_new G Tbase a₀ rfl N hN_disj hN_adj hx
  by_cases hN4 : 4 ≤ N.card
  · -- Subcase 1: `|N| ≥ 4` ⇒ `T0` already has `≥ 4` leaves!
    refine ⟨T0, hT0, hT0_subC, Or.inl rfl, by omega, ?_⟩
    have hsub : N ⊆ leafFinset T0 := fun x hx =>
      Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (Or.inr hx), hT0_deg_N x hx⟩
    exact hN4.trans (Finset.card_le_card hsub)
  · -- Subcase 2: `|N| = 3`.
    have hN3 : N.card = 3 := by dsimp only [N] at hN4 ⊢; omega
    let R : Finset V := C \ insert a₀ N
    have hRcard : R.card = C.card - 4 := by
      dsimp [R]
      rw [Finset.card_sdiff_of_subset (Finset.insert_subset_iff.mpr ⟨ha₀C, hNsubC⟩),
          Finset.card_insert_of_notMem ha₀_notN, hN3]
    have hR_pos : 1 ≤ R.card := by omega
    have hR_notT0 : ∀ x ∈ R, x ∉ T0.verts := fun x hx hx0 => by
      have hnot := (Finset.mem_sdiff.mp hx).2
      rcases hx0 with hxa | hxN
      · exact hnot (hxa ▸ Finset.mem_insert_self _ _)
      · exact hnot (Finset.mem_insert_of_mem hxN)
    -- Every `w ∈ R` is NOT adjacent to `a₀`, so `N_G(w) ∩ C ⊆ N ∪ R.erase w`!
    have hR_nbr_sub : ∀ w ∈ R, G.neighborFinset w ∩ C ⊆ N ∪ R.erase w := fun w hw y hy => by
      have hyC := (Finset.mem_inter.mp hy).2
      have hwy := (G.mem_neighborFinset w y).mp (Finset.mem_inter.mp hy).1
      by_cases hyN : y ∈ N
      · exact Finset.mem_union_left _ hyN
      · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwy.ne.symm, Finset.mem_sdiff.mpr ⟨hyC, fun h => ?_⟩⟩)
        rcases Finset.mem_insert.mp h with hya | hyN'
        · exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem
            (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a₀ w).mpr (hya ▸ hwy).symm, (Finset.mem_sdiff.mp hw).1⟩))
        · exact hyN hyN'
    -- Subcase 2a: `∃ b ∈ N, 2 ≤ (G.neighborFinset b ∩ R).card`.
    by_cases hex2 : ∃ b ∈ N, 2 ≤ (G.neighborFinset b ∩ R).card
    · obtain ⟨b, hbN, hb2⟩ := hex2
      let Sb := G.neighborFinset b ∩ R
      have hSb_disj : ∀ x ∈ Sb, x ∉ T0.verts := fun x hx => hR_notT0 x (Finset.mem_inter.mp hx).2
      have hSb_adj : ∀ x ∈ Sb, G.Adj b x := fun x hx => (G.mem_neighborFinset b x).mp (Finset.mem_inter.mp hx).1
      let T1 := addStarSub T0 b (Or.inr hbN) Sb hSb_adj
      have hT1 : IsTree T1.coe := isTree_addStarSub G T0 hT0 b (Or.inr hbN) Sb hSb_disj hSb_adj
      have hT1_subC : ∀ x ∈ T1.verts, x ∈ C := fun x hx => by
        rcases hx with hx0 | hxS; exact hT0_subC x hx0; exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hxS).2).1
      have hT1_deg_a₀ : T1.degree a₀ = 3 := by
        have h := addStarSub_degree_other G T0 b (Or.inr hbN) Sb hSb_disj hSb_adj (Or.inl rfl)
          (fun heq => ha₀_notN (heq ▸ hbN))
        change T1.degree a₀ = 3; rw [h, hT0_deg_a₀, hN3]
      refine ⟨T1, hT1, hT1_subC, Or.inl (Or.inl rfl), by omega, ?_⟩
      have hsub : (N.erase b) ∪ Sb ⊆ leafFinset T1 := fun x hx => by
        rcases Finset.mem_union.mp hx with hxN | hxS
        · have hx_neb := (Finset.mem_erase.mp hxN).1
          have hxN' := (Finset.mem_erase.mp hxN).2
          refine Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (Or.inl (Or.inr hxN')), ?_⟩
          have h := addStarSub_degree_other G T0 b (Or.inr hbN) Sb hSb_disj hSb_adj (Or.inr hxN') hx_neb
          change T1.degree x = 1; rw [h, hT0_deg_N x hxN']
        · exact Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (Or.inr hxS),
            addStarSub_degree_new G T0 b (Or.inr hbN) Sb hSb_disj hSb_adj hxS⟩
      have hd : Disjoint (N.erase b) Sb := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact hR_notT0 x (Finset.mem_inter.mp hx2).2 (Or.inr (Finset.mem_erase.mp hx1).2)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem hbN, hN3] at hle
      dsimp only [Sb] at hle; omega
    · -- Subcase 2b: `∀ b ∈ N, (G.neighborFinset b ∩ R).card ≤ 1`.
      push Not at hex2
      have hN_R_le1 : ∀ b ∈ N, (G.neighborFinset b ∩ R).card ≤ 1 := fun b hb => by have := hex2 b hb; omega
      -- By connectivity of `G[C]`, some edge crosses from `insert a₀ N` to `R`; must start at `b ∈ N`.
      obtain ⟨w_init, hw_init⟩ := Finset.card_pos.mp hR_pos
      have hex_bw : ∃ b ∈ N, ∃ w ∈ R, G.Adj b w := by
        obtain ⟨p⟩ := hCconn ⟨a₀, ha₀C⟩ ⟨w_init, (Finset.mem_sdiff.mp hw_init).1⟩
        have aux : ∀ {x y : (C : Set V)} (q : (G.induce (C : Set V)).Walk x y),
            x.1 ∈ insert a₀ N → y.1 ∈ R → ∃ b ∈ N, ∃ w ∈ R, G.Adj b w := by
          intro x y q
          induction q with
          | nil => intro hx hy; exact absurd hx (Finset.mem_sdiff.mp hy).2
          | @cons x1 y1 _ hadj _ ih =>
            intro hx1 hz1
            by_cases hy1 : y1.1 ∈ insert a₀ N
            · exact ih hy1 hz1
            · have hy1R : y1.1 ∈ R := Finset.mem_sdiff.mpr ⟨y1.2, hy1⟩
              rcases Finset.mem_insert.mp hx1 with hxa | hxN
              · exfalso; exact hy1 (Finset.mem_insert_of_mem
                  (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a₀ y1.1).mpr (hxa ▸ hadj), y1.2⟩))
              · exact ⟨x1.1, hxN, y1.1, hy1R, hadj⟩
        exact aux p (Finset.mem_insert_self _ _) hw_init
      obtain ⟨b, hbN, w, hwR, hbw⟩ := hex_bw
      -- Attach `w` to `b`: `T1 = addStarSub T0 b {w}`.
      have hw_disj : ∀ x ∈ ({w} : Finset V), x ∉ T0.verts := fun x hx =>
        hR_notT0 x ((Finset.mem_singleton.mp hx) ▸ hwR)
      have hw_adj : ∀ x ∈ ({w} : Finset V), G.Adj b x := fun x hx =>
        (Finset.mem_singleton.mp hx).symm ▸ hbw
      let T1 := addStarSub T0 b (Or.inr hbN) {w} hw_adj
      have hT1 : IsTree T1.coe := isTree_addStarSub G T0 hT0 b (Or.inr hbN) {w} hw_disj hw_adj
      have hT1_subC : ∀ x ∈ T1.verts, x ∈ C := fun x hx => by
        rcases hx with hx0 | hxw
        · exact hT0_subC x hx0
        · exact (Finset.mem_sdiff.mp ((Finset.mem_singleton.mp hxw) ▸ hwR)).1
      have hT1_deg_a₀ : T1.degree a₀ = 3 := by
        have h := addStarSub_degree_other G T0 b (Or.inr hbN) {w} hw_disj hw_adj (Or.inl rfl)
          (fun heq => ha₀_notN (heq ▸ hbN))
        change T1.degree a₀ = 3; rw [h, hT0_deg_a₀, hN3]
      have hT1_deg_Nother : ∀ x ∈ N.erase b, T1.degree x = 1 := fun x hx => by
        have h := addStarSub_degree_other G T0 b (Or.inr hbN) {w} hw_disj hw_adj
          (Or.inr (Finset.mem_erase.mp hx).2) (Finset.mem_erase.mp hx).1
        change T1.degree x = 1; rw [h, hT0_deg_N x (Finset.mem_erase.mp hx).2]
      have hw_in_T1 : w ∈ T1.verts := Or.inr (Finset.mem_singleton_self w)
      have hw_deg4 : 4 ≤ (G.neighborFinset w ∩ C).card := hR_deg4 w hwR
      -- Split on `2 ≤ (G.neighborFinset w ∩ R.erase w).card` vs `= 1`!
      by_cases hw2 : 2 ≤ (G.neighborFinset w ∩ R.erase w).card
      · let Sw := G.neighborFinset w ∩ R.erase w
        have hSw_disj : ∀ x ∈ Sw, x ∉ T1.verts := fun x hx hx1 => by
          have hxR := (Finset.mem_erase.mp (Finset.mem_inter.mp hx).2).2
          have hx_new := (Finset.mem_erase.mp (Finset.mem_inter.mp hx).2).1
          rcases hx1 with hx0 | hxw'
          · exact hR_notT0 x hxR hx0
          · exact hx_new (Finset.mem_singleton.mp hxw')
        have hSw_adj : ∀ x ∈ Sw, G.Adj w x := fun x hx => (G.mem_neighborFinset w x).mp (Finset.mem_inter.mp hx).1
        let T2 := addStarSub T1 w hw_in_T1 Sw hSw_adj
        have hT2 : IsTree T2.coe := isTree_addStarSub G T1 hT1 w hw_in_T1 Sw hSw_disj hSw_adj
        have hT2_subC : ∀ x ∈ T2.verts, x ∈ C := fun x hx => by
          rcases hx with hx1 | hxS
          · exact hT1_subC x hx1
          · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_inter.mp hxS).2).2).1
        have hT2_deg_a₀ : T2.degree a₀ = 3 := by
          have h := addStarSub_degree_other G T1 w hw_in_T1 Sw hSw_disj hSw_adj (Or.inl (Or.inl rfl))
            (fun heq => hR_notT0 w hwR (heq ▸ Or.inl rfl))
          change T2.degree a₀ = 3; rw [h, hT1_deg_a₀]
        refine ⟨T2, hT2, hT2_subC, Or.inl (Or.inl (Or.inl rfl)), by omega, ?_⟩
        have hsub : (N.erase b) ∪ Sw ⊆ leafFinset T2 := fun x hx => by
          rcases Finset.mem_union.mp hx with hxN | hxS
          · have hx_new : x ≠ w := fun h => hR_notT0 w hwR (h ▸ Or.inr (Finset.mem_erase.mp hxN).2)
            refine Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (Or.inl (Or.inl (Or.inr (Finset.mem_erase.mp hxN).2))), ?_⟩
            have h := addStarSub_degree_other G T1 w hw_in_T1 Sw hSw_disj hSw_adj
              (Or.inl (Or.inr (Finset.mem_erase.mp hxN).2)) hx_new
            change T2.degree x = 1; rw [h, hT1_deg_Nother x hxN]
          · exact Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (Or.inr hxS),
              addStarSub_degree_new G T1 w hw_in_T1 Sw hSw_disj hSw_adj hxS⟩
        have hd : Disjoint (N.erase b) Sw := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          exact hR_notT0 x (Finset.mem_erase.mp (Finset.mem_inter.mp hx2).2).2 (Or.inr (Finset.mem_erase.mp hx1).2)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem hbN, hN3] at hle
        dsimp only [Sw] at hle; omega
      · -- `(G.neighborFinset w ∩ R.erase w).card ≤ 1`: forces `N ⊆ N(w)` AND `∃ w' ∈ R.erase w, G.Adj w w'`!
        have hw_N_sub : G.neighborFinset w ∩ C ⊆ (G.neighborFinset w ∩ N) ∪ (G.neighborFinset w ∩ R.erase w) := fun y hy => by
          rcases Finset.mem_union.mp (hR_nbr_sub w hwR hy) with hyN | hyR
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1, hyN⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1, hyR⟩)
        have hw_sum := (Finset.card_le_card hw_N_sub).trans (Finset.card_union_le _ _)
        have hw_N_le3 : (G.neighborFinset w ∩ N).card ≤ 3 :=
          (Finset.card_le_card Finset.inter_subset_right).trans (le_of_eq hN3)
        have hw_R1 : (G.neighborFinset w ∩ R.erase w).card = 1 := by omega
        have hw_N3 : (G.neighborFinset w ∩ N).card = 3 := by omega
        have hNsubNw : N ⊆ G.neighborFinset w := by
          have heq : G.neighborFinset w ∩ N = N := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          exact heq ▸ Finset.inter_subset_left
        obtain ⟨w', hw'_eq⟩ := Finset.card_eq_one.mp hw_R1
        have hw'R_er : w' ∈ R.erase w := (Finset.mem_inter.mp (hw'_eq ▸ Finset.mem_singleton_self w')).2
        have hw'R : w' ∈ R := (Finset.mem_erase.mp hw'R_er).2
        have hw'_new : w' ≠ w := (Finset.mem_erase.mp hw'R_er).1
        have hww' : G.Adj w w' := (G.mem_neighborFinset w w').mp (Finset.mem_inter.mp (hw'_eq ▸ Finset.mem_singleton_self w')).1
        -- `w'` has NO neighbor in `N` (since every `x ∈ N` already hits `w ∈ R` and `|N(x) ∩ R| ≤ 1`)!
        have hw'_noN : ∀ x ∈ N, ¬ G.Adj w' x := fun x hxN hwx => by
          have h1 := hN_R_le1 x hxN
          have hpair : ({w, w'} : Finset V) ⊆ G.neighborFinset x ∩ R := fun y hy => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with hyw | hyw'
            · rw [hyw]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x w).mpr ((G.mem_neighborFinset w x).mp (hNsubNw hxN)).symm, hwR⟩
            · rw [hyw']; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x w').mpr hwx.symm, hw'R⟩
          have h2 := Finset.card_le_card hpair
          rw [Finset.card_pair hw'_new.symm] at h2; omega
        -- Therefore `Sw' := G.neighborFinset w' ∩ (R.erase w).erase w'` has size `≥ 3`!
        let Sw' : Finset V := G.neighborFinset w' ∩ (R.erase w).erase w'
        have hSw'_ge3 : 3 ≤ Sw'.card := by
          have hsub : G.neighborFinset w' ∩ C ⊆ insert w Sw' := fun y hy => by
            have hyN' : y ∉ N := fun hyN => hw'_noN y hyN ((G.mem_neighborFinset w' y).mp (Finset.mem_inter.mp hy).1)
            have hyR : y ∈ R.erase w' := (Finset.mem_union.mp (hR_nbr_sub w' hw'R hy)).resolve_left hyN'
            by_cases hyw : y = w
            · exact hyw ▸ Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1,
                Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hyR).1,
                  Finset.mem_erase.mpr ⟨hyw, (Finset.mem_erase.mp hyR).2⟩⟩⟩)
          have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          have h4 := hR_deg4 w' hw'R; omega
        -- Attach `w'` to `w` (`T2`), then `Sw'` to `w'` (`T3`)!
        have hw'_disj : ∀ x ∈ ({w'} : Finset V), x ∉ T1.verts := fun x hx hx1 => by
          rw [Finset.mem_singleton.mp hx] at hx1
          rcases hx1 with hx0 | hxw'
          · exact hR_notT0 w' hw'R hx0
          · exact hw'_new (Finset.mem_singleton.mp hxw')
        have hw'_adj : ∀ x ∈ ({w'} : Finset V), G.Adj w x := fun x hx => (Finset.mem_singleton.mp hx).symm ▸ hww'
        let T2 := addStarSub T1 w hw_in_T1 {w'} hw'_adj
        have hT2 : IsTree T2.coe := isTree_addStarSub G T1 hT1 w hw_in_T1 {w'} hw'_disj hw'_adj
        have hT2_subC : ∀ x ∈ T2.verts, x ∈ C := fun x hx => by
          rcases hx with hx1 | hxw'
          · exact hT1_subC x hx1
          · exact (Finset.mem_sdiff.mp ((Finset.mem_singleton.mp hxw') ▸ hw'R)).1
        have hw'_in_T2 : w' ∈ T2.verts := Or.inr (Finset.mem_singleton_self w')
        have hSw'_disj : ∀ x ∈ Sw', x ∉ T2.verts := fun x hx hx2 => by
          have hxR := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_inter.mp hx).2).2).2
          have hx_new := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_inter.mp hx).2).2).1
          have hx_new' := (Finset.mem_erase.mp (Finset.mem_inter.mp hx).2).1
          rcases hx2 with (hx0 | hxw1) | hxw2
          · exact hR_notT0 x hxR hx0
          · exact hx_new (Finset.mem_singleton.mp hxw1)
          · exact hx_new' (Finset.mem_singleton.mp hxw2)
        have hSw'_adj : ∀ x ∈ Sw', G.Adj w' x := fun x hx => (G.mem_neighborFinset w' x).mp (Finset.mem_inter.mp hx).1
        let T3 := addStarSub T2 w' hw'_in_T2 Sw' hSw'_adj
        have hT3 : IsTree T3.coe := isTree_addStarSub G T2 hT2 w' hw'_in_T2 Sw' hSw'_disj hSw'_adj
        have hT3_subC : ∀ x ∈ T3.verts, x ∈ C := fun x hx => by
          rcases hx with hx2 | hxS
          · exact hT2_subC x hx2
          · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_inter.mp hxS).2).2).2).1
        have hT3_deg_a₀ : T3.degree a₀ = 3 := by
          have h2 := addStarSub_degree_other G T1 w hw_in_T1 {w'} hw'_disj hw'_adj (Or.inl (Or.inl rfl))
            (fun heq => hR_notT0 w hwR (heq ▸ Or.inl rfl))
          have h3 := addStarSub_degree_other G T2 w' hw'_in_T2 Sw' hSw'_disj hSw'_adj (Or.inl (Or.inl (Or.inl rfl)))
            (fun heq => hR_notT0 w' hw'R (heq ▸ Or.inl rfl))
          change T3.degree a₀ = 3; rw [h3, h2, hT1_deg_a₀]
        refine ⟨T3, hT3, hT3_subC, Or.inl (Or.inl (Or.inl (Or.inl rfl))), by omega, ?_⟩
        have hsub : (N.erase b) ∪ Sw' ⊆ leafFinset T3 := fun x hx => by
          rcases Finset.mem_union.mp hx with hxN | hxS
          · have hx_new : x ≠ w := fun h => hR_notT0 w hwR (h ▸ Or.inr (Finset.mem_erase.mp hxN).2)
            have hx_new' : x ≠ w' := fun h => hR_notT0 w' hw'R (h ▸ Or.inr (Finset.mem_erase.mp hxN).2)
            refine Finset.mem_filter.mpr
              ⟨Set.mem_toFinset.mpr (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_erase.mp hxN).2)))), ?_⟩
            have h2 := addStarSub_degree_other G T1 w hw_in_T1 {w'} hw'_disj hw'_adj
              (Or.inl (Or.inr (Finset.mem_erase.mp hxN).2)) hx_new
            have h3 := addStarSub_degree_other G T2 w' hw'_in_T2 Sw' hSw'_disj hSw'_adj
              (Or.inl (Or.inl (Or.inr (Finset.mem_erase.mp hxN).2))) hx_new'
            change T3.degree x = 1; rw [h3, h2, hT1_deg_Nother x hxN]
          · exact Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (Or.inr hxS),
              addStarSub_degree_new G T2 w' hw'_in_T2 Sw' hSw'_disj hSw'_adj hxS⟩
        have hd : Disjoint (N.erase b) Sw' := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          exact hR_notT0 x (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_inter.mp hx2).2).2).2
            (Or.inr (Finset.mem_erase.mp hx1).2)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem hbN, hN3] at hle
        omega

/-! ## Part 3 — Unconditional `(8 : ℝ) ≤ Ls G` when `G - z` is disconnected (`14 ≤ n ≤ 15`) -/

private lemma delZ_s4_ls_ge_8_of_delZ_disconnected_14_15 [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn1 : 14 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 15)
    (hdisc : ¬ (G.induce {v : V | v ≠ z}).Connected) :
    (8 : ℝ) ≤ Ls G := by
  classical
  let W := {v : V | v ≠ z}
  let G' := G.induce W
  have hWcard : Fintype.card W = Fintype.card V - 1 := by
    dsimp [W]
    rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
  haveI : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x0⟩ := ‹Nonempty W›
  -- Let `A` be the connected component of `x0` in `G'`, and `B = (univ \ {z}) \ A`.
  let A : Finset V := Finset.univ.filter (fun v : V => ∃ hv : v ≠ z, G'.Reachable x0 ⟨v, hv⟩)
  let B : Finset V := (Finset.univ.erase z) \ A
  have hz_notA : z ∉ A := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have hz_notB : z ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  have hdisjAB : Disjoint A B := Finset.disjoint_sdiff
  have hAsubW : A ⊆ Finset.univ.erase z := fun v hv =>
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hv).2.1, Finset.mem_univ v⟩
  have hAB_sum : A.card + B.card = Fintype.card V - 1 := by
    dsimp [B]
    rw [add_comm, Finset.card_sdiff_add_card_eq_card hAsubW,
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
  have hA_ne : A.Nonempty := ⟨x0.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x0.2, SimpleGraph.Reachable.refl _⟩⟩
  have hB_ne : B.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hdisc
    refine SimpleGraph.Connected.mk fun u v => ?_
    have hmem : ∀ w : W, w.1 ∈ A := fun w => by
      by_contra hnot
      have hwB : w.1 ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩, hnot⟩
      rw [hempty] at hwB; exact Finset.notMem_empty _ hwB
    have hu := (Finset.mem_filter.mp (hmem u)).2.2
    have hv := (Finset.mem_filter.mp (hmem v)).2.2
    exact hu.symm.trans hv
  -- Helper: any nonempty union of components of `G'` (no edges leaving to `V \ (S ∪ {z})`) has size `≥ 5`!
  have hcomp_ge5 : ∀ S : Finset V, S.Nonempty → z ∉ S →
      (∀ u ∈ S, ∀ v : V, G.Adj u v → v ∈ S ∨ v = z) → 5 ≤ S.card := by
    intro S hSne hzS hclosed
    by_contra hlt
    have hle4 : S.card ≤ 4 := by omega
    have hS4 : S.card = 4 := by
      obtain ⟨u, huS⟩ := hSne
      have hu_nez : u ≠ z := fun h => hzS (h ▸ huS)
      have hsub : G.neighborFinset u ⊆ insert z (S.erase u) := fun v hv => by
        have huv := (G.mem_neighborFinset u v).mp hv
        rcases hclosed u huS v huv with hvS | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv.ne.symm, hvS⟩)
        · exact Finset.mem_insert_self _ _
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem huS] at h1
      have h4 := hrest u hu_nez; omega
    -- Every `u ∈ S` must be adjacent to `z` (else `N_G(u) ⊆ S.erase u`, size `3 < 4`)!
    have hall_z : S ⊆ G.neighborFinset z := fun u huS => by
      rw [G.mem_neighborFinset]
      by_contra hna
      have hsub : G.neighborFinset u ⊆ S.erase u := fun v hv => by
        have huv := (G.mem_neighborFinset u v).mp hv
        rcases hclosed u huS v huv with hvS | rfl
        · exact Finset.mem_erase.mpr ⟨huv.ne.symm, hvS⟩
        · exact absurd huv.symm hna
      have h1 := Finset.card_le_card hsub
      rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem huS, hS4] at h1
      have h4 := hrest u (fun h => hzS (h ▸ huS)); omega
    have h4le := Finset.card_le_card hall_z
    rw [hS4, G.card_neighborFinset_eq_degree] at h4le; omega
  have hA_closed : ∀ u ∈ A, ∀ v : V, G.Adj u v → v ∈ A ∨ v = z := fun u hu v huv => by
    by_cases hvz : v = z
    · exact Or.inr hvz
    · left
      have hu' := (Finset.mem_filter.mp hu).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvz, hu'.2.trans (SimpleGraph.Adj.reachable huv)⟩
  have hB_closed : ∀ u ∈ B, ∀ v : V, G.Adj u v → v ∈ B ∨ v = z := fun u hu v huv => by
    by_cases hvz : v = z
    · exact Or.inr hvz
    · left
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩, fun hvA => ?_⟩
      rcases hA_closed v hvA u huv.symm with huA | huz
      · exact (Finset.mem_sdiff.mp hu).2 huA
      · exact hz_notB (huz ▸ hu)
  have hA5 : 5 ≤ A.card := hcomp_ge5 A hA_ne hz_notA hA_closed
  have hB5 : 5 ≤ B.card := hcomp_ge5 B hB_ne hz_notB hB_closed
  -- `A` is connected in `G[A]`.
  have hA_conn : (G.induce (A : Set V)).Connected := by
    haveI : Nonempty (A : Set V) := ⟨⟨x0.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x0.2, SimpleGraph.Reachable.refl _⟩⟩⟩
    have hreachA : ∀ {s t : W} (q : G'.Walk s t) (hs : G'.Reachable x0 s),
        (G.induce (A : Set V)).Reachable
          ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2, hs⟩⟩
          ⟨t.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2, hs.trans ⟨q⟩⟩⟩ := by
      intro s t q
      induction q with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons s1 s2 t1 h1 r1 ihr =>
        intro hs1
        have hstep : (G.induce (A : Set V)).Adj
            ⟨s1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s1.2, hs1⟩⟩
            ⟨s2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s2.2, hs1.trans (SimpleGraph.Adj.reachable h1)⟩⟩ := h1
        exact (SimpleGraph.Adj.reachable hstep).trans (ihr (hs1.trans (SimpleGraph.Adj.reachable h1)))
    refine SimpleGraph.Connected.mk fun u v => ?_
    obtain ⟨hu_nez, ⟨pu⟩⟩ := (Finset.mem_filter.mp u.2).2
    obtain ⟨hv_nez, ⟨pv⟩⟩ := (Finset.mem_filter.mp v.2).2
    have h1 := hreachA pu (SimpleGraph.Reachable.refl x0)
    have h2 := hreachA pv (SimpleGraph.Reachable.refl x0)
    exact h1.symm.trans h2
  -- `B` is ALSO connected in `G[B]` (since `n - 1 ≤ 14 < 15 = 5 + 5 + 5`, `B` cannot split into two components!).
  have hB_conn : (G.induce (B : Set V)).Connected := by
    obtain ⟨y0_val, hy0B⟩ := hB_ne
    have hy0_nez : y0_val ≠ z := fun h => hz_notB (h ▸ hy0B)
    let y0 : W := ⟨y0_val, hy0_nez⟩
    let B1 : Finset V := B.filter (fun v => ∃ hv : v ≠ z, G'.Reachable y0 ⟨v, hv⟩)
    let B2 : Finset V := B \ B1
    have hB1_ne : B1.Nonempty := ⟨y0_val, Finset.mem_filter.mpr ⟨hy0B, hy0_nez, SimpleGraph.Reachable.refl _⟩⟩
    have hB1_closed : ∀ u ∈ B1, ∀ v : V, G.Adj u v → v ∈ B1 ∨ v = z := fun u hu v huv => by
      rcases hB_closed u (Finset.mem_filter.mp hu).1 v huv with hvB | rfl
      · left; have hvz : v ≠ z := fun h => hz_notB (h ▸ hvB)
        exact Finset.mem_filter.mpr ⟨hvB, hvz, (Finset.mem_filter.mp hu).2.2.trans (SimpleGraph.Adj.reachable huv)⟩
      · exact Or.inr rfl
    have hB2_closed : ∀ u ∈ B2, ∀ v : V, G.Adj u v → v ∈ B2 ∨ v = z := fun u hu v huv => by
      rcases hB_closed u (Finset.mem_sdiff.mp hu).1 v huv with hvB | rfl
      · left; refine Finset.mem_sdiff.mpr ⟨hvB, fun hv1 => ?_⟩
        rcases hB1_closed v hv1 u huv.symm with hu1 | rfl
        · exact (Finset.mem_sdiff.mp hu).2 hu1
        · exact hz_notB (Finset.mem_sdiff.mp hu).1
      · exact Or.inr rfl
    have hB1_5 : 5 ≤ B1.card := hcomp_ge5 B1 hB1_ne (fun h => hz_notB (Finset.mem_filter.mp h).1) hB1_closed
    have hB2_empty : B2 = ∅ := by
      by_contra hne
      have hB2_5 : 5 ≤ B2.card := hcomp_ge5 B2 (Finset.nonempty_iff_ne_empty.mpr hne)
        (fun h => hz_notB (Finset.mem_sdiff.mp h).1) hB2_closed
      have hsum : B2.card + B1.card = B.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
      omega
    have hB1_eq : B1 = B := Finset.Subset.antisymm (Finset.filter_subset _ _)
      (Finset.sdiff_eq_empty_iff_subset.mp hB2_empty)
    haveI : Nonempty (B : Set V) := ⟨⟨y0_val, hy0B⟩⟩
    have hreachB : ∀ {s t : W} (q : G'.Walk s t) (hs : s.1 ∈ B),
        (G.induce (B : Set V)).Reachable ⟨s.1, hs⟩ ⟨t.1, by
          have : G'.Reachable y0 t := by
            have hs1 : s.1 ∈ B1 := hB1_eq.symm ▸ hs
            exact (Finset.mem_filter.mp hs1).2.2.trans ⟨q⟩
          have htB : t.1 ∈ B := by
            by_contra hnot
            have htA : t.1 ∈ A := by
              have htW : t.1 ∈ Finset.univ.erase z := Finset.mem_erase.mpr ⟨t.2, Finset.mem_univ _⟩
              by_contra htA; exact hnot (Finset.mem_sdiff.mpr ⟨htW, htA⟩)
            have hy0A : y0.1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y0.2,
              (Finset.mem_filter.mp htA).2.2.trans this.symm⟩
            exact (Finset.mem_sdiff.mp hy0B).2 hy0A
          exact htB⟩ := by
      intro s t q
      induction q with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons s1 s2 t1 h1 r1 ihr =>
        intro hs1
        have hs2 : s2.1 ∈ B := (hB_closed s1.1 hs1 s2.1 h1).resolve_right s2.2
        have hstep : (G.induce (B : Set V)).Adj ⟨s1.1, hs1⟩ ⟨s2.1, hs2⟩ := h1
        exact (SimpleGraph.Adj.reachable hstep).trans (ihr hs2)
    refine SimpleGraph.Connected.mk fun u v => ?_
    have hu1 : u.1 ∈ B1 := hB1_eq.symm ▸ u.2
    have hv1 : v.1 ∈ B1 := hB1_eq.symm ▸ v.2
    obtain ⟨hu_nez, ⟨pu⟩⟩ := (Finset.mem_filter.mp hu1).2
    obtain ⟨hv_nez, ⟨pv⟩⟩ := (Finset.mem_filter.mp hv1).2
    exact (hreachB pu hy0B).symm.trans (hreachB pv hy0B)
  -- `z` has at least one neighbor in `A` and at least one neighbor in `B`!
  have hz_hits : ∀ S : Finset V, S.Nonempty → z ∉ S →
      (∀ u ∈ S, ∀ v : V, G.Adj u v → v ∈ S ∨ v = z) → 1 ≤ (G.neighborFinset z ∩ S).card := by
    intro S ⟨u0, hu0⟩ hzS hcl
    obtain ⟨p⟩ := hConn u0 z
    have aux : ∀ {a b : V} (q : G.Walk a b), a ∈ S → b = z → ∃ x ∈ S, G.Adj x z := by
      intro a b q; induction q with
      | nil => intro ha hb; exact absurd (hb ▸ ha) hzS
      | @cons x1 y1 _ hadj _ ih =>
        intro hx1 hbz
        rcases hcl x1 hx1 y1 hadj with hyS | rfl
        · exact ih hyS hbz
        · exact ⟨x1, hx1, hadj⟩
    obtain ⟨x, hxS, hxz⟩ := aux p hu0 rfl
    exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z x).mpr hxz.symm, hxS⟩⟩
  have hzA_pos : 1 ≤ (G.neighborFinset z ∩ A).card := hz_hits A hA_ne hz_notA hA_closed
  have hzB_pos : 1 ≤ (G.neighborFinset z ∩ B).card := hz_hits B hB_ne hz_notB hB_closed
  have hz_sum_le3 : (G.neighborFinset z ∩ A).card + (G.neighborFinset z ∩ B).card ≤ 3 := by
    have hd : Disjoint (G.neighborFinset z ∩ A) (G.neighborFinset z ∩ B) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisjAB
    have hsub : (G.neighborFinset z ∩ A) ∪ (G.neighborFinset z ∩ B) ⊆ G.neighborFinset z :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, G.card_neighborFinset_eq_degree] at hle; omega
  -- Helper: given two disjoint connected components `X, Y` of `G - z` of sizes `≥ 5` with
  -- `|N(z) ∩ X| = 1` and `1 ≤ |N(z) ∩ Y| ≤ 2`, build an 8-leaf subtree of `G` ⇒ `8 ≤ Ls G`!
  have hbuild : ∀ X Y : Finset V, Disjoint X Y → z ∉ X → z ∉ Y →
      5 ≤ X.card → 5 ≤ Y.card →
      (G.induce (X : Set V)).Connected → (G.induce (Y : Set V)).Connected →
      (∀ u ∈ X, ∀ v : V, G.Adj u v → v ∈ X ∨ v = z) →
      (∀ u ∈ Y, ∀ v : V, G.Adj u v → v ∈ Y ∨ v = z) →
      (G.neighborFinset z ∩ X).card = 1 →
      1 ≤ (G.neighborFinset z ∩ Y).card → (G.neighborFinset z ∩ Y).card ≤ 2 →
      (8 : ℝ) ≤ Ls G := by
    intro X Y hXY hzX hzY hX5 hY5 hXconn hYconn hXcl hYcl hzX1 hzY1 hzY2
    obtain ⟨a0, ha0_eq⟩ := Finset.card_eq_one.mp hzX1
    have ha0X : a0 ∈ X := (Finset.mem_inter.mp (ha0_eq ▸ Finset.mem_singleton_self a0)).2
    have hza0 : G.Adj z a0 := (G.mem_neighborFinset z a0).mp (Finset.mem_inter.mp (ha0_eq ▸ Finset.mem_singleton_self a0)).1
    have hX_deg : ∀ v ∈ X, (G.neighborFinset v ∩ X).card + (if G.Adj z v then 1 else 0) = G.degree v := fun v hvX => by
      rw [← G.card_neighborFinset_eq_degree]
      by_cases hzv : G.Adj z v
      · rw [if_pos hzv]
        have heq : insert z (G.neighborFinset v ∩ X) = G.neighborFinset v := by
          ext y; simp only [Finset.mem_insert, Finset.mem_inter, G.mem_neighborFinset]
          exact ⟨fun h => by rcases h with rfl | ⟨h1, _⟩; exact hzv.symm; exact h1,
            fun h => by rcases hXcl v hvX y h with hyX | rfl; exact Or.inr ⟨h, hyX⟩; exact Or.inl rfl⟩
        have hz_not : z ∉ G.neighborFinset v ∩ X := fun h => hzX (Finset.mem_inter.mp h).2
        have hcard := congrArg Finset.card heq
        rw [Finset.card_insert_of_notMem hz_not] at hcard; exact hcard
      · rw [if_neg hzv, add_zero]
        congr 1; ext y; simp only [Finset.mem_inter, G.mem_neighborFinset, and_iff_left_iff_imp]
        intro hvy; exact (hXcl v hvX y hvy).resolve_right (fun hyz => hzv (hyz ▸ hvy.symm))
    have hY_deg : ∀ v ∈ Y, (G.neighborFinset v ∩ Y).card + (if G.Adj z v then 1 else 0) = G.degree v := fun v hvY => by
      rw [← G.card_neighborFinset_eq_degree]
      by_cases hzv : G.Adj z v
      · rw [if_pos hzv]
        have heq : insert z (G.neighborFinset v ∩ Y) = G.neighborFinset v := by
          ext y; simp only [Finset.mem_insert, Finset.mem_inter, G.mem_neighborFinset]
          exact ⟨fun h => by rcases h with rfl | ⟨h1, _⟩; exact hzv.symm; exact h1,
            fun h => by rcases hYcl v hvY y h with hyY | rfl; exact Or.inr ⟨h, hyY⟩; exact Or.inl rfl⟩
        have hz_not : z ∉ G.neighborFinset v ∩ Y := fun h => hzY (Finset.mem_inter.mp h).2
        have hcard := congrArg Finset.card heq
        rw [Finset.card_insert_of_notMem hz_not] at hcard; exact hcard
      · rw [if_neg hzv, add_zero]
        congr 1; ext y; simp only [Finset.mem_inter, G.mem_neighborFinset, and_iff_left_iff_imp]
        intro hvy; exact (hYcl v hvY y hvy).resolve_right (fun hyz => hzv (hyz ▸ hvy.symm))
    -- Step 1: Build `T_X` inside `X` with `a0 ∈ T_X.verts`, `2 ≤ T_X.degree a0`, `4 ≤ (leafFinset T_X).card`!
    obtain ⟨TX, hTX_tree, hTX_sub, ha0_in_TX, hTX_dega0, hTX_L4⟩ :=
      exists_subtree_4leaves_in_comp G X hX5 hXconn a0 ha0X
        (by have hd := hX_deg a0 ha0X; have h4 := hrest a0 (fun h => hzX (h ▸ ha0X)); rw [if_pos hza0] at hd; omega)
        (fun w hw => by
          have hwX := (Finset.mem_sdiff.mp hw).1
          have hw_nea0 : w ≠ a0 := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ Finset.mem_insert_self _ _)
          have hna : ¬ G.Adj z w := fun hzw => by
            have : w ∈ G.neighborFinset z ∩ X := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z w).mpr hzw, hwX⟩
            rw [ha0_eq, Finset.mem_singleton] at this; exact hw_nea0 this
          have := hX_deg w hwX; rw [if_neg hna, add_zero] at this
          have := hrest w (fun h => hzX (h ▸ hwX)); omega)
    -- Step 2: Build `T_Y` inside `insert z Y` with `z ∈ T_Y.verts` and `4 ≤ ((leafFinset T_Y).erase z).card`!
    have hex_TY : ∃ TY : Subgraph G, IsTree TY.coe ∧ (∀ x ∈ TY.verts, x = z ∨ x ∈ Y) ∧
        z ∈ TY.verts ∧ 4 ≤ ((leafFinset TY).erase z).card := by
      -- Helper: lift a `4`-leaf tree `TY0 ⊆ Y` (with `2 ≤ TY0.degree b0`) to `TY = addStarSub TY0 b0 {z}`!
      have hattach_z : ∀ (b0 : V), G.Adj z b0 →
          (∃ TY0 : Subgraph G, IsTree TY0.coe ∧ (∀ x ∈ TY0.verts, x ∈ Y) ∧
            b0 ∈ TY0.verts ∧ 2 ≤ TY0.degree b0 ∧ 4 ≤ (leafFinset TY0).card) →
          ∃ TY : Subgraph G, IsTree TY.coe ∧ (∀ x ∈ TY.verts, x = z ∨ x ∈ Y) ∧
            z ∈ TY.verts ∧ 4 ≤ ((leafFinset TY).erase z).card := by
        rintro b0 hzb0 ⟨TY0, hTY0, hTY0_sub, hb0_in, hdegb0, hL4⟩
        have hz_disj : ∀ x ∈ ({z} : Finset V), x ∉ TY0.verts := fun x hx hmem =>
          hzY ((Finset.mem_singleton.mp hx) ▸ hTY0_sub x hmem)
        have hz_adj : ∀ x ∈ ({z} : Finset V), G.Adj b0 x := fun x hx =>
          (Finset.mem_singleton.mp hx).symm ▸ hzb0.symm
        let TY := addStarSub TY0 b0 hb0_in {z} hz_adj
        refine ⟨TY, isTree_addStarSub G TY0 hTY0 b0 hb0_in {z} hz_disj hz_adj,
          fun x hx => by rcases hx with h1 | h2; exact Or.inr (hTY0_sub x h1); exact Or.inl (Finset.mem_singleton.mp h2),
          Or.inr (Finset.mem_singleton_self z), ?_⟩
        have hsub : leafFinset TY0 ⊆ (leafFinset TY).erase z := fun x hx => by
          have hx_in : x ∈ TY0.verts := Set.mem_toFinset.mp (Finset.mem_filter.mp hx).1
          have hx_deg : TY0.degree x = 1 := (Finset.mem_filter.mp hx).2
          have hxz : x ≠ z := fun h => hzY (h ▸ hTY0_sub x hx_in)
          have hxb0 : x ≠ b0 := fun h => by rw [h] at hx_deg; omega
          refine Finset.mem_erase.mpr ⟨hxz, Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (Or.inl hx_in), ?_⟩⟩
          have h := addStarSub_degree_other G TY0 b0 hb0_in {z} hz_disj hz_adj hx_in hxb0
          change TY.degree x = 1; rw [h, hx_deg]
        exact hL4.trans (Finset.card_le_card hsub)
      rcases (by omega : (G.neighborFinset z ∩ Y).card = 1 ∨ (G.neighborFinset z ∩ Y).card = 2) with h1 | h2
      · obtain ⟨b0, hb0_eq⟩ := Finset.card_eq_one.mp h1
        have hb0Y : b0 ∈ Y := (Finset.mem_inter.mp (hb0_eq ▸ Finset.mem_singleton_self b0)).2
        have hzb0 : G.Adj z b0 := (G.mem_neighborFinset z b0).mp (Finset.mem_inter.mp (hb0_eq ▸ Finset.mem_singleton_self b0)).1
        exact hattach_z b0 hzb0 (exists_subtree_4leaves_in_comp G Y hY5 hYconn b0 hb0Y
          (by have hd := hY_deg b0 hb0Y; have h4 := hrest b0 (fun h => hzY (h ▸ hb0Y)); rw [if_pos hzb0] at hd; omega)
          (fun w hw => by
            have hwY := (Finset.mem_sdiff.mp hw).1
            have hw_neb : w ≠ b0 := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ Finset.mem_insert_self _ _)
            have hna : ¬ G.Adj z w := fun hzw => by
              have : w ∈ G.neighborFinset z ∩ Y := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z w).mpr hzw, hwY⟩
              rw [hb0_eq, Finset.mem_singleton] at this; exact hw_neb this
            have := hY_deg w hwY; rw [if_neg hna, add_zero] at this
            have := hrest w (fun h => hzY (h ▸ hwY)); omega))
      · obtain ⟨b1, b2, hb12, hb_eq⟩ := Finset.card_eq_two.mp h2
        have hb1Y : b1 ∈ Y := (Finset.mem_inter.mp (hb_eq ▸ Finset.mem_insert_self _ _)).2
        have hzb1 : G.Adj z b1 := (G.mem_neighborFinset z b1).mp (Finset.mem_inter.mp (hb_eq ▸ Finset.mem_insert_self _ _)).1
        have hb2Y : b2 ∈ Y := (Finset.mem_inter.mp (hb_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
        have hzb2 : G.Adj z b2 := (G.mem_neighborFinset z b2).mp
          (Finset.mem_inter.mp (hb_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
        have hdb1_ge3 : 3 ≤ (G.neighborFinset b1 ∩ Y).card := by
          have hd := hY_deg b1 hb1Y; have h4 := hrest b1 (fun h => hzY (h ▸ hb1Y)); rw [if_pos hzb1] at hd; omega
        by_cases hb2_in_R : b2 ∈ Y \ insert b1 (G.neighborFinset b1 ∩ Y)
        · -- `b2 ∉ insert b1 (N_Y(b1))`: star at `b1` (`≥ 3` leaves) + edge `b1 ~ z` + leaf `z ~ b2` (`≥ 4` leaves in `Y`)!
          let NY := G.neighborFinset b1 ∩ Y
          let Tb : Subgraph G :=
            { verts := {b1}, Adj := fun _ _ => False,
              adj_sub := False.elim, edge_vert := False.elim, symm := ⟨fun _ _ => False.elim⟩ }
          have hTb : IsTree Tb.coe := by
            haveI : Nonempty Tb.verts := ⟨⟨b1, rfl⟩⟩
            refine ⟨SimpleGraph.Connected.mk fun x y => ?_, fun _ p hp => ?_⟩
            · have hx : x = ⟨b1, rfl⟩ := Subtype.ext x.2; have hy : y = ⟨b1, rfl⟩ := Subtype.ext y.2; rw [hx, hy]
            · cases p with
              | nil => exact hp.ne_nil rfl
              | cons h _ => exact False.elim h
          have hNY_disj : ∀ x ∈ NY, x ∉ Tb.verts := fun x hx hmem =>
            G.loopless.irrefl b1 (hmem ▸ (G.mem_neighborFinset b1 x).mp (Finset.mem_inter.mp hx).1)
          have hNY_adj : ∀ x ∈ NY, G.Adj b1 x := fun x hx => (G.mem_neighborFinset b1 x).mp (Finset.mem_inter.mp hx).1
          let T0 := addStarSub Tb b1 rfl NY hNY_adj
          have hT0 : IsTree T0.coe := isTree_addStarSub G Tb hTb b1 rfl NY hNY_disj hNY_adj
          have hz_disj : ∀ x ∈ ({z} : Finset V), x ∉ T0.verts := fun x hx hx0 => by
            rw [Finset.mem_singleton.mp hx] at hx0
            rcases hx0 with h | h; exact hzY (h ▸ hb1Y); exact hzY (Finset.mem_inter.mp h).2
          have hz_adj : ∀ x ∈ ({z} : Finset V), G.Adj b1 x := fun x hx => (Finset.mem_singleton.mp hx).symm ▸ hzb1.symm
          let T1 := addStarSub T0 b1 (Or.inl rfl) {z} hz_adj
          have hT1 : IsTree T1.coe := isTree_addStarSub G T0 hT0 b1 (Or.inl rfl) {z} hz_disj hz_adj
          have hb2_disj : ∀ x ∈ ({b2} : Finset V), x ∉ T1.verts := fun x hx hx1 => by
            rw [Finset.mem_singleton.mp hx] at hx1
            rcases hx1 with (h1 | h2) | h3
            · exact (Finset.mem_sdiff.mp hb2_in_R).2 (h1 ▸ Finset.mem_insert_self _ _)
            · exact (Finset.mem_sdiff.mp hb2_in_R).2 (Finset.mem_insert_of_mem h2)
            · exact hzY ((Finset.mem_singleton.mp h3) ▸ hb2Y)
          have hb2_adj : ∀ x ∈ ({b2} : Finset V), G.Adj z x := fun x hx => (Finset.mem_singleton.mp hx).symm ▸ hzb2
          let TY := addStarSub T1 z (Or.inr (Finset.mem_singleton_self z)) {b2} hb2_adj
          refine ⟨TY, isTree_addStarSub G T1 hT1 z (Or.inr (Finset.mem_singleton_self z)) {b2} hb2_disj hb2_adj,
            fun x hx => by
              rcases hx with ((h1 | h2) | h3) | h4
              · exact Or.inr (h1 ▸ hb1Y)
              · exact Or.inr (Finset.mem_inter.mp h2).2
              · exact Or.inl (Finset.mem_singleton.mp h3)
              · exact Or.inr ((Finset.mem_singleton.mp h4) ▸ hb2Y),
            Or.inl (Or.inr (Finset.mem_singleton_self z)), ?_⟩
          have hsub : insert b2 NY ⊆ (leafFinset TY).erase z := fun x hx => by
            rcases Finset.mem_insert.mp hx with hxb | hxNY
            · rw [hxb]
              refine Finset.mem_erase.mpr ⟨fun h => hzY (h ▸ hb2Y),
                Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (Or.inr (Finset.mem_singleton_self b2)),
                  addStarSub_degree_new G T1 z (Or.inr (Finset.mem_singleton_self z)) {b2} hb2_disj hb2_adj
                    (Finset.mem_singleton_self b2)⟩⟩
            · have hxz : x ≠ z := fun h => hzY (h ▸ (Finset.mem_inter.mp hxNY).2)
              have hxb1 : x ≠ b1 := fun h => G.loopless.irrefl b1 (h ▸ (G.mem_neighborFinset b1 x).mp (Finset.mem_inter.mp hxNY).1)
              refine Finset.mem_erase.mpr ⟨hxz,
                Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (Or.inl (Or.inl (Or.inr hxNY))), ?_⟩⟩
              have hd0 := addStarSub_degree_new G Tb b1 rfl NY hNY_disj hNY_adj hxNY
              have hd1 := addStarSub_degree_other G T0 b1 (Or.inl rfl) {z} hz_disj hz_adj (Or.inr hxNY) hxb1
              have hd2 := addStarSub_degree_other G T1 z (Or.inr (Finset.mem_singleton_self z)) {b2} hb2_disj hb2_adj
                (Or.inl (Or.inr hxNY)) hxz
              change TY.degree x = 1; rw [hd2, hd1, hd0]
          have hb2_notNY : b2 ∉ NY := fun h => (Finset.mem_sdiff.mp hb2_in_R).2 (Finset.mem_insert_of_mem h)
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hb2_notNY] at hle; dsimp only [NY] at hle; omega
        · -- `b2 ∉ Y \ insert b1 N_Y(b1)`: every `w ∈ Y \ insert b1 N_Y(b1)` is `≠ b1, b2`, so has `deg_Y(w) ≥ 4` ⇒ Claim 1!
          exact hattach_z b1 hzb1 (exists_subtree_4leaves_in_comp G Y hY5 hYconn b1 hb1Y hdb1_ge3
            (fun w hw => by
              have hwY := (Finset.mem_sdiff.mp hw).1
              have hw_neb1 : w ≠ b1 := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ Finset.mem_insert_self _ _)
              have hw_neb2 : w ≠ b2 := fun h => hb2_in_R (h ▸ hw)
              have hna : ¬ G.Adj z w := fun hzw => by
                have : w ∈ G.neighborFinset z ∩ Y := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z w).mpr hzw, hwY⟩
                rw [hb_eq, Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with h | h; exact hw_neb1 h; exact hw_neb2 h
              have := hY_deg w hwY; rw [if_neg hna, add_zero] at this
              have := hrest w (fun h => hzY (h ▸ hwY)); omega))
    obtain ⟨TY, hTY_tree, hTY_sub, hz_in_TY, hTY_L4⟩ := hex_TY
    -- Step 3: Glue `TX` and `TY` along bridge `a0 ~ z`!
    have hdisj_T : ∀ x, x ∈ TX.verts → x ∉ TY.verts := fun x hx1 hx2 => by
      have hxX := hTX_sub x hx1
      rcases hTY_sub x hx2 with rfl | hxY
      · exact hzX hxX
      · exact Finset.disjoint_left.mp hXY hxX hxY
    let T := glueBridgeSub G TX TY a0 z ha0_in_TX hz_in_TY hza0.symm
    have hT_tree : IsTree T.coe :=
      glueBridgeSub_isTree G TX TY hTX_tree hTY_tree hdisj_T a0 z ha0_in_TX hz_in_TY hza0.symm
    have hLsub : leafFinset TX ∪ (leafFinset TY).erase z ⊆ leafFinset T := fun x hx => by
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · have hx_in : x ∈ TX.verts := Set.mem_toFinset.mp (Finset.mem_filter.mp hx1).1
        have hx_deg : TX.degree x = 1 := (Finset.mem_filter.mp hx1).2
        have hxa0 : x ≠ a0 := fun h => by rw [h] at hx_deg; omega
        refine Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (Or.inl hx_in), ?_⟩
        rw [glueBridgeSub_degree_left G TX TY hdisj_T a0 z ha0_in_TX hz_in_TY hza0.symm x hx_in hxa0, hx_deg]
      · have hxz : x ≠ z := (Finset.mem_erase.mp hx2).1
        have hxL := (Finset.mem_erase.mp hx2).2
        have hx_in : x ∈ TY.verts := Set.mem_toFinset.mp (Finset.mem_filter.mp hxL).1
        have hx_deg : TY.degree x = 1 := (Finset.mem_filter.mp hxL).2
        refine Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (Or.inr hx_in), ?_⟩
        rw [glueBridgeSub_degree_right G TX TY hdisj_T a0 z ha0_in_TX hz_in_TY hza0.symm x hx_in hxz, hx_deg]
    have hdisj_L : Disjoint (leafFinset TX) ((leafFinset TY).erase z) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact hdisj_T x (Set.mem_toFinset.mp (Finset.mem_filter.mp hx1).1)
        (Set.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hx2).2).1)
    have hL8 : 8 ≤ (leafFinset T).card := by
      have hle := Finset.card_le_card hLsub
      rw [Finset.card_union_of_disjoint hdisj_L] at hle; omega
    exact (show (8 : ℝ) ≤ ((leafFinset T).card : ℝ) by exact_mod_cast hL8).trans
      (ls_ge_leaves_of_subtree G hConn T hT_tree)
  -- Either `|N(z) ∩ A| = 1` or `|N(z) ∩ B| = 1`!
  by_cases hzA1 : (G.neighborFinset z ∩ A).card = 1
  · exact hbuild A B hdisjAB hz_notA hz_notB hA5 hB5 hA_conn hB_conn hA_closed hB_closed hzA1 hzB_pos (by omega)
  · exact hbuild B A hdisjAB.symm hz_notB hz_notA hB5 hA5 hB_conn hA_conn hB_closed hA_closed
      (by omega) hzA_pos (by omega)

/-! ## Part 4 — Unconditional `8 ≤ Ls G` for `s = 4, n ≥ 14` & Closure of `S4_Tdisc_14_15` -/

/-- **Unconditional `s = 4, n ≥ 14, δ < 4` leaf lower bound (0 sorry)**:
Every connected simple graph `G` on `n ≥ 14` vertices with `∀ v ≠ z, 4 ≤ G.degree v` and
`G.degree z < 4` satisfies `(8 : ℝ) ≤ Ls G` (whether or not `G - z` is connected). -/
theorem delZ_s4_ls_ge_8_of_ge_14_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn14 : 14 ≤ Fintype.card V) :
    (8 : ℝ) ≤ Ls G := by
  by_cases h16 : 16 ≤ Fintype.card V
  · by_cases heq16 : Fintype.card V = 16
    · exact delZ_s4_n16_ls_ge_8 G hConn z hrest hdz heq16
    · exact theoremC_s4_delZ_n_ge_17 G hConn z hrest (by omega)
  · by_cases hG'conn : (G.induce {v : V | v ≠ z}).Connected
    · exact delZ_s4_ls_ge_8_of_ge_14 G hConn z hG'conn hrest hn14
    · exact delZ_s4_ls_ge_8_of_delZ_disconnected_14_15 G hConn z hrest hdz hn14 (by omega) hG'conn

/-- **Unconditional contradiction eliminating `S4_Tdisc_14_15` (0 sorry)**:
Under `14 ≤ |V| ≤ 15` (in fact any `14 ≤ |V|`), `G.Connected`, `∀ v ≠ z, 4 ≤ G.degree v`,
`G.degree z < 4`, and `Ls G < 8`, `False` follows unconditionally! -/
theorem s4_tdisc_14_15_contra [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn14 : 14 ≤ Fintype.card V) (hLs : Ls G < 8) :
    False := by
  have h8 := delZ_s4_ls_ge_8_of_ge_14_uncond G hConn z hrest hdz hn14
  linarith

/-- **Full `hTdisc_14to16` socket closure (0 sorry)**:
Matches `R39_S4_WindowClose18.delZ_s4_11to16_of_sockets18`'s exact `hTdisc_14to16` signature. -/
theorem s4_tdisc_14to16 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8) :
    ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → 14 ≤ Fintype.card V → IsTraceable G := by
  intro _ _ _ _ _ _ _ hn14
  exact (s4_tdisc_14_15_contra G hConn z hrest hdz hn14 hLs).elim

#print axioms WOWII190.delZ_s4_ls_ge_8_of_ge_14_uncond
#print axioms WOWII190.s4_tdisc_14_15_contra
#print axioms WOWII190.s4_tdisc_14to16

end WOWII190
