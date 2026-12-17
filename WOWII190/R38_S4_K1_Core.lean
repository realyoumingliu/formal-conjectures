import WOWII190.R38_S4_K1_Struct
import WOWII190.R38_S4_KCells

/-!
# `R38_S4_K1_Core.lean` — fibre peeling and the `u ~ z` branch of the `k = 1` engine

This module develops the fibre machinery for the `k = 1` (`S.card = 1`) engine of the
`s = 4` window `11 ≤ n ≤ 16`:

* `delZ_s4_k1_peel` — **peeling lemma**: a fibre `C` with internal min degree `≥ 2` whose
  every `C`-component meets an anchor set `Q` admits a subset `D ⊆ C` of size `|C| - 4`
  whose every component meets `Q ∩ D`.
* `delZ_s4_k1_fiber` — **fibre lemma**: with the degree facts (`4 ≤ deg`, closedness, anchors
  `Q = C ∩ (N(u) ∪ N(z))`), the peeled set `D` also dominates all buried vertices.
* `delZ_s4_k1_cds_of_uz` — when `u ~ z`, the two fibre sets assemble into a connected
  dominating set of size `≤ n - 8` (all cells, including the `(3, m)` cells, which are
  handled by leaving `z` out of `D`).
* `delZ_s4_k1_contra_of_uz` — the resulting contradiction with `Ls G < 8`.

0 sorry, no custom axioms, no `native_decide`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Induced connectivity bridge -/

omit [DecidableEq V] in
private def induce_walk_k1 {G : SimpleGraph V} {C : Finset V} :
    ∀ {a b : V} (p : G.Walk a b), (ha : a ∈ C) → (hb : b ∈ C) →
    (∀ z ∈ p.support, z ∈ C) → (G.induce (C : Set V)).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons hadj rest, ha, hb, hp =>
    have hy : _ ∈ C := hp _ (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))
    have hrest : ∀ w ∈ rest.support, w ∈ C := fun w hw => hp w (List.mem_cons_of_mem _ hw)
    .cons (show (G.induce (C : Set V)).Adj ⟨_, ha⟩ ⟨_, hy⟩ from hadj)
      (induce_walk_k1 rest hy hb hrest)

omit [Fintype V] [DecidableEq V] in
private lemma induce_connected_k1 {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Finset V} (hC : IsConnectedSet G C) : (G.induce (C : Set V)).Connected := by
  obtain ⟨⟨x0, hx0⟩, hreach⟩ := hC
  haveI : Nonempty (C : Set V) := ⟨⟨x0, hx0⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  obtain ⟨p, hp⟩ := hreach a.1 a.2 b.1 b.2
  exact ⟨induce_walk_k1 p a.2 b.2 hp⟩

/-! ### Prefix reachability along a walk -/

omit [Fintype V] [DecidableEq V] in
private lemma exists_prefix_walk {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b), ∀ w ∈ p.support,
      ∃ q : G.Walk a w, ∀ z ∈ q.support, z ∈ p.support := by
  intro a b p
  induction p with
  | nil =>
    intro w hw
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    subst hw
    exact ⟨SimpleGraph.Walk.nil, fun z hz => by
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      rw [hz]; simp⟩
  | @cons a x b hadj rest ih =>
    intro w hw
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with hwx | hw
    · subst hwx
      exact ⟨SimpleGraph.Walk.nil, fun z hz => by
        rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        rw [hz, SimpleGraph.Walk.support_cons]
        exact List.mem_cons_self⟩
    · obtain ⟨q, hq⟩ := ih w hw
      refine ⟨SimpleGraph.Walk.cons hadj q, fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rw [SimpleGraph.Walk.support_cons]
      rcases hz with hz' | hz'
      · rw [hz']; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hq z hz')

/-! ### The peeling lemma -/

/-- **Peeling lemma (core induction).** -/
private lemma peel_core (G : SimpleGraph V) [DecidableRel G.Adj] (C Q : Finset V)
    (h5 : 5 ≤ C.card)
    (hδ : ∀ v ∈ C, 2 ≤ (G.neighborFinset v ∩ C).card) :
    ∀ n, ∀ D : Finset V, D.card = n → D ⊆ C →
      (∀ v ∈ D, ∃ q ∈ D ∩ Q, ReachIn G D v q) →
      (∀ v ∈ C, ∀ x ∈ D, ∀ y ∈ D, ReachIn G C v x → ReachIn G C v y →
        ReachIn G D x y) →
      (∀ w ∈ C, ∃ x ∈ D, ReachIn G C w x) →
      C.card - 4 ≤ D.card →
      ∃ D' ⊆ C, D'.card = C.card - 4 ∧ (∀ v ∈ D', ∃ q ∈ D' ∩ Q, ReachIn G D' v q) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D hDn hDC hP hconn hmeet hle
    by_cases hfin : D.card = C.card - 4
    · exact ⟨D, hDC, hfin, hP⟩
    have hgt : C.card - 4 < D.card := by omega
    -- Step 1: two distinct `C`-connected vertices of `D`
    have hfind : ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧ ReachIn G C x y := by
      by_contra hno
      push Not at hno
      have hD2 : 2 ≤ D.card := by
        by_contra hlt
        omega
      have h3 : 3 * D.card ≤ C.card := by
        let K : V → Finset V := fun x => C.filter (fun w => ReachIn G C x w)
        have hKmem : ∀ x w, w ∈ K x ↔ w ∈ C ∧ ReachIn G C x w := by
          intro x w; simp only [K, Finset.mem_filter]
        have hK3 : ∀ x ∈ D, 3 ≤ (K x).card := by
          intro x hxD
          have hxC : x ∈ C := hDC hxD
          have hsub : insert x (G.neighborFinset x ∩ C) ⊆ K x := by
            intro w hw
            rcases Finset.mem_insert.mp hw with hwx | hw'
            · rw [hwx]; exact (hKmem x x).mpr ⟨hxC, reachIn_refl hxC⟩
            · have hwC : w ∈ C := (Finset.mem_inter.mp hw').2
              have hadj : G.Adj x w := (G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hw').1
              refine (hKmem x w).mpr ⟨hwC, ?_⟩
              refine ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, fun z hz => ?_⟩
              rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] at hz
              simp at hz
              rcases hz with h1 | h1
              · rw [h1]; exact hxC
              · rw [h1]; exact hwC
          have hxnot : x ∉ G.neighborFinset x ∩ C := by
            intro h
            exact G.loopless.irrefl x ((G.mem_neighborFinset x x).mp (Finset.mem_inter.mp h).1)
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hxnot] at h1
          have h2 := hδ x hxC
          omega
        have hdisjK : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → Disjoint (K x) (K y) := by
          intro x hx y hy hxy'
          rw [Finset.disjoint_left]
          intro w hwx hwy
          exact hno x hx y hy hxy'
            (reachIn_trans ((hKmem x w).mp hwx).2 (reachIn_symm ((hKmem y w).mp hwy).2))
        have hsum : ∑ x ∈ D, (K x).card ≤ C.card := by
          have hsubU : D.biUnion K ⊆ C := by
            intro w hw
            rcases Finset.mem_biUnion.mp hw with ⟨x, _, hwx⟩
            exact ((hKmem x w).mp hwx).1
          have hc := Finset.card_le_card hsubU
          rw [Finset.card_biUnion hdisjK] at hc
          exact hc
        have hsum3 : 3 * D.card ≤ ∑ x ∈ D, (K x).card := by
          calc 3 * D.card = ∑ _x ∈ D, 3 := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ x ∈ D, (K x).card := Finset.sum_le_sum hK3
        omega
      omega
    obtain ⟨x, hxD, y, hyD, hxy, hreachxy⟩ := hfind
    -- Step 2: the `C`-component `K` of `x` and `DK = D ∩ K`
    let K : Finset V := C.filter (fun w => ReachIn G C x w)
    have hKmem : ∀ w, w ∈ K ↔ w ∈ C ∧ ReachIn G C x w := by
      intro w; simp only [K, Finset.mem_filter]
    have hxK : x ∈ K := (hKmem x).mpr ⟨hDC hxD, reachIn_refl (hDC hxD)⟩
    have hyK : y ∈ K := (hKmem y).mpr ⟨hDC hyD, hreachxy⟩
    let DK : Finset V := D ∩ K
    have hDKsubD : DK ⊆ D := Finset.inter_subset_left
    have hxDK : x ∈ DK := Finset.mem_inter.mpr ⟨hxD, hxK⟩
    have hyDK : y ∈ DK := Finset.mem_inter.mpr ⟨hyD, hyK⟩
    have hDKne : DK.Nonempty := ⟨x, hxDK⟩
    have hDKcard2 : 2 ≤ DK.card := by
      have hsub : ({x, y} : Finset V) ⊆ DK := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hxDK
        · rw [Finset.mem_singleton.mp hw']; exact hyDK
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_pair hxy] at h1
      exact h1
    have hDKconn : IsConnectedSet G DK := by
      refine ⟨hDKne, fun a ha b hb => ?_⟩
      have haD : a ∈ D := (Finset.mem_inter.mp ha).1
      have hbD : b ∈ D := (Finset.mem_inter.mp hb).1
      have haK : a ∈ K := (Finset.mem_inter.mp ha).2
      have hbK : b ∈ K := (Finset.mem_inter.mp hb).2
      have hreachD : ReachIn G D a b :=
        hconn x (hDC hxD) a haD b hbD ((hKmem a).mp haK).2 ((hKmem b).mp hbK).2
      obtain ⟨p, hp⟩ := hreachD
      refine ⟨p, fun w hw => ?_⟩
      obtain ⟨q, hq⟩ := exists_prefix_walk p w hw
      have hDw : w ∈ D := hp w hw
      have hCw : w ∈ C := hDC hDw
      have hreach : ReachIn G C a w := ⟨q, fun z hz => hDC (hp z (hq z hz))⟩
      exact Finset.mem_inter.mpr
        ⟨hDw, (hKmem w).mpr ⟨hCw, reachIn_trans ((hKmem a).mp haK).2 hreach⟩⟩
    obtain ⟨Tsp, hTree, hverts⟩ :=
      exists_spanning_tree_of_connected_finset G DK hDKne (induce_connected_k1 hDKconn)
    have hT2 : 2 ≤ Tsp.verts.toFinset.card := by
      have h1 : Tsp.verts.toFinset.card = DK.card := by rw [hverts]; simp
      omega
    obtain ⟨a, b, hab, huniq_a, huniq_b⟩ := tree_two_endpoints_unique_nbr G Tsp hTree hT2
    have hmemDK : ∀ v : Tsp.verts, v.1 ∈ DK := fun v => by
      have hv : v.1 ∈ (DK : Set V) := by rw [← hverts]; exact v.2
      exact hv
    obtain ⟨q, hqDQ, hqx⟩ := hP x hxD
    have hqD : q ∈ D := (Finset.mem_inter.mp hqDQ).1
    have hqQ : q ∈ Q := (Finset.mem_inter.mp hqDQ).2
    have hqxC : ReachIn G C x q := by
      obtain ⟨p, hp⟩ := hqx
      exact ⟨p, fun z hz => hDC (hp z hz)⟩
    have hqK : q ∈ K := (hKmem q).mpr ⟨hDC hqD, hqxC⟩
    have hqDK : q ∈ DK := Finset.mem_inter.mpr ⟨hqD, hqK⟩
    -- Step 3: choose the leaf `ℓ ≠ q`
    have hleaf : ∃ (l : Tsp.verts) (w : Tsp.verts),
        (∀ x' : Tsp.verts, Tsp.coe.Adj l x' ↔ x' = w) ∧ l.1 ≠ q := by
      by_cases haq : a.1 = q
      · refine ⟨b, huniq_b.choose, huniq_b.choose_spec, ?_⟩
        intro hbq
        exact hab (Subtype.ext (haq.trans hbq.symm))
      · exact ⟨a, huniq_a.choose, huniq_a.choose_spec, haq⟩
    obtain ⟨l, w0, hluniq, hlq⟩ := hleaf
    have hlDK : l.1 ∈ DK := hmemDK l
    have hlD : l.1 ∈ D := hDKsubD hlDK
    have hlK : l.1 ∈ K := (Finset.mem_inter.mp hlDK).2
    have herase_conn : ∀ u' ∈ DK.erase l.1, ∀ v' ∈ DK.erase l.1,
        ReachIn G (DK.erase l.1) u' v' :=
      reachIn_erase_leaf G DK Tsp hverts hTree l w0 hluniq
    -- Step 4: show the invariants for `D.erase l.1`
    set e : V := l.1 with he
    have hP' : ∀ v ∈ D.erase e, ∃ q' ∈ (D.erase e) ∩ Q, ReachIn G (D.erase e) v q' := by
      intro v hv
      have hvD : v ∈ D := (Finset.mem_erase.mp hv).2
      have hve : v ≠ e := (Finset.mem_erase.mp hv).1
      by_cases hvK : v ∈ K
      · have hvDK : v ∈ DK := Finset.mem_inter.mpr ⟨hvD, hvK⟩
        have hv_er : v ∈ DK.erase e := Finset.mem_erase.mpr ⟨hve, hvDK⟩
        have hq_er : q ∈ DK.erase e := Finset.mem_erase.mpr ⟨hlq.symm, hqDK⟩
        have hreach : ReachIn G (DK.erase e) v q := herase_conn v hv_er q hq_er
        have hsub : DK.erase e ⊆ D.erase e := by
          intro u' hu'
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu').1,
            hDKsubD (Finset.mem_erase.mp hu').2⟩
        refine ⟨q, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hlq.symm, hqD⟩, hqQ⟩, ?_⟩
        exact reachIn_mono hsub hreach
      · obtain ⟨q', hq'DQ, hq'v⟩ := hP v hvD
        have hq'D : q' ∈ D := (Finset.mem_inter.mp hq'DQ).1
        have hq'Q : q' ∈ Q := (Finset.mem_inter.mp hq'DQ).2
        have hq'ne : q' ≠ e := by
          intro h
          have hq'K : q' ∈ K := by rw [h]; exact hlK
          have hre : ReachIn G C x q' := ((hKmem q').mp hq'K).2
          obtain ⟨p, hp⟩ := hq'v
          have hCv : ReachIn G C v q' := ⟨p, fun z hz => hDC (hp z hz)⟩
          exact hvK ((hKmem v).mpr ⟨hDC hvD, reachIn_trans hre (reachIn_symm hCv)⟩)
        obtain ⟨p, hp⟩ := hq'v
        have he_not : e ∉ p.support := by
          intro hmem
          obtain ⟨q1, hq1⟩ := exists_prefix_walk p e hmem
          have hre : ReachIn G D v e := ⟨q1, fun z hz => hp z (hq1 z hz)⟩
          have hCe : ReachIn G C v e := ⟨q1, fun z hz => hDC (hp z (hq1 z hz))⟩
          exact hvK ((hKmem v).mpr ⟨hDC hvD, reachIn_trans ((hKmem e).mp hlK).2
            (reachIn_symm hCe)⟩)
        refine ⟨q', Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hq'ne, hq'D⟩, hq'Q⟩, ?_⟩
        exact ⟨p, fun z hz => Finset.mem_erase.mpr ⟨fun hz' => he_not (hz' ▸ hz), hp z hz⟩⟩
    have hconn' : ∀ v ∈ C, ∀ x' ∈ D.erase e, ∀ y' ∈ D.erase e,
        ReachIn G C v x' → ReachIn G C v y' → ReachIn G (D.erase e) x' y' := by
      intro v hvC x' hx' y' hy' hx'y' hxy'
      have hx'D : x' ∈ D := (Finset.mem_erase.mp hx').2
      have hy'D : y' ∈ D := (Finset.mem_erase.mp hy').2
      have hx'e : x' ≠ e := (Finset.mem_erase.mp hx').1
      have hy'e : y' ≠ e := (Finset.mem_erase.mp hy').1
      have hreachD : ReachIn G D x' y' := hconn v hvC x' hx'D y' hy'D hx'y' hxy'
      by_cases hxK : x' ∈ K
      · by_cases hyK : y' ∈ K
        · have hx'er : x' ∈ DK.erase e := Finset.mem_erase.mpr ⟨hx'e, Finset.mem_inter.mpr ⟨hx'D, hxK⟩⟩
          have hy'er : y' ∈ DK.erase e := Finset.mem_erase.mpr ⟨hy'e, Finset.mem_inter.mpr ⟨hy'D, hyK⟩⟩
          have hsub : DK.erase e ⊆ D.erase e := by
            intro u' hu'
            exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu').1,
              hDKsubD (Finset.mem_erase.mp hu').2⟩
          exact reachIn_mono hsub (herase_conn x' hx'er y' hy'er)
        · -- impossible: `x' ∈ K` and `v` reachable from both
          have hxv : ReachIn G C x v := by
            have h1 : ReachIn G C x x' := ((hKmem x').mp hxK).2
            exact reachIn_trans h1 (reachIn_symm hx'y')
          have hxy'' : ReachIn G C x y' := reachIn_trans hxv hxy'
          exact absurd ((hKmem y').mpr ⟨hDC hy'D, hxy''⟩) hyK
      · obtain ⟨p, hp⟩ := hreachD
        have he_not : e ∉ p.support := by
          intro hmem
          obtain ⟨q1, hq1⟩ := exists_prefix_walk p e hmem
          have hCe : ReachIn G C x' e := ⟨q1, fun z hz => hDC (hp z (hq1 z hz))⟩
          have hre : ReachIn G C x e := ((hKmem e).mp hlK).2
          exact hxK ((hKmem x').mpr ⟨hDC hx'D, reachIn_trans hre (reachIn_symm hCe)⟩)
        exact ⟨p, fun z hz => Finset.mem_erase.mpr ⟨fun hz' => he_not (hz' ▸ hz), hp z hz⟩⟩
    have hmeet' : ∀ w : V, w ∈ C → ∃ x' ∈ D.erase e, ReachIn G C w x' := by
      intro w hwC
      obtain ⟨x0, hx0D, hx0w⟩ := hmeet w hwC
      by_cases hx0e : x0 = e
      · subst hx0e
        have hxe_ : ReachIn G C x e := ((hKmem e).mp hlK).2
        have hwxe : ReachIn G C w e := hx0w
        have hwx : ReachIn G C w x := reachIn_trans hwxe (reachIn_symm hxe_)
        by_cases hxe : x = e
        · refine ⟨y, Finset.mem_erase.mpr ⟨?_, hyD⟩, reachIn_trans hwx hreachxy⟩
          intro hye; exact hxy (hxe.trans hye.symm)
        · exact ⟨x, Finset.mem_erase.mpr ⟨hxe, hxD⟩, hwx⟩
      · exact ⟨x0, Finset.mem_erase.mpr ⟨hx0e, hx0D⟩, hx0w⟩
    -- Step 5: recurse
    have hDcard : (D.erase e).card = D.card - 1 := by
      rw [Finset.card_erase_of_mem hlD]
    have hD'n : (D.erase e).card < n := by omega
    have hsub' : D.erase e ⊆ C := fun u' hu' => hDC (Finset.mem_erase.mp hu').2
    have hle' : C.card - 4 ≤ (D.erase e).card := by omega
    exact ih (D.erase e).card hD'n (D.erase e) rfl hsub' hP' hconn' hmeet' hle'

/-- **Peeling lemma.**  A fibre `C` (internal min degree `≥ 2`) whose every `C`-component
meets the anchor set `Q` has a subset `D` of size `|C| - 4` such that every component of
`G[D]` meets `Q ∩ D`. -/
lemma delZ_s4_k1_peel (G : SimpleGraph V) [DecidableRel G.Adj] (C Q : Finset V)
    (h5 : 5 ≤ C.card)
    (hδ : ∀ v ∈ C, 2 ≤ (G.neighborFinset v ∩ C).card)
    (hQ : ∀ v ∈ C, ∃ q ∈ C ∩ Q, ReachIn G C v q) :
    ∃ D ⊆ C, D.card = C.card - 4 ∧ (∀ v ∈ D, ∃ q ∈ D ∩ Q, ReachIn G D v q) := by
  refine peel_core G C Q h5 hδ C.card C rfl (Finset.Subset.refl C) hQ ?_ ?_ (by omega)
  · intro v _ x hx y hy h1 h2
    exact reachIn_trans (reachIn_symm h1) h2
  · intro w hw
    exact ⟨w, hw, reachIn_refl hw⟩


/-! ### ReachIn of a single edge inside a set -/

private lemma reachIn_adj_D {G : SimpleGraph V} {D : Finset V} {a b : V}
    (ha : a ∈ D) (hb : b ∈ D) (hab : G.Adj a b) : ReachIn G D a b := by
  refine ⟨SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil, fun w hw => ?_⟩
  rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] at hw
  simp at hw
  rcases hw with rfl | rfl
  · exact ha
  · exact hb

/-! ### The fibre lemma -/

/-- **Fibre lemma.**  Let `C` be a fibre (`z, u ∉ C`, closed, internal min degree `≥ 2`, every
vertex of `C` has `deg ≥ 4`) and let `Q` be the anchor set `C ∩ (N(u) ∪ N(z))`.  If every
`C`-component meets `Q`, then there is `D ⊆ C` with `|D| ≤ |C| - 4` such that every component
of `G[D]` meets `Q ∩ D` and every vertex of `C \ D` is an anchor or adjacent to `D`. -/
lemma delZ_s4_k1_fiber (G : SimpleGraph V) [DecidableRel G.Adj]
    (u z : V) (C Q : Finset V)
    (h3 : 3 ≤ C.card)
    (hzC : z ∉ C) (huC : u ∉ C)
    (hclosed : ∀ v ∈ C, ∀ w : V, G.Adj v w → w ∈ C ∨ w = u ∨ w = z)
    (hmin : ∀ v ∈ C, 2 ≤ (G.neighborFinset v ∩ C).card)
    (hdeg : ∀ v ∈ C, 4 ≤ G.degree v)
    (hQeq : Q = C.filter (fun w => G.Adj w u ∨ G.Adj w z))
    (hQ : ∀ v ∈ C, ∃ q ∈ C ∩ Q, ReachIn G C v q) :
    ∃ D ⊆ C, D.card ≤ C.card - 4 ∧
      (∀ v ∈ D, ∃ q ∈ D ∩ Q, ReachIn G D v q) ∧
      (∀ v ∈ C, v ∉ D → (G.Adj v u ∨ G.Adj v z) ∨ ∃ w ∈ D, G.Adj v w) := by
  classical
  -- buried vertices have `≥ 4` internal neighbours
  have hburied : ∀ v ∈ C, ¬ G.Adj v u → ¬ G.Adj v z →
      4 ≤ (G.neighborFinset v ∩ C).card := by
    intro v hv hvu hvz
    have hvz' : v ≠ z := fun h => hzC (h ▸ hv)
    have hsub : G.neighborFinset v ⊆ G.neighborFinset v ∩ C := by
      intro w hw
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      rcases hclosed v hv w hadj with hwC | hwu | hwz
      · exact Finset.mem_inter.mpr ⟨hw, hwC⟩
      · exact absurd (hwu ▸ hadj) hvu
      · exact absurd (hwz ▸ hadj) hvz
    have hle := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree] at hle
    have hd := hdeg v hv
    omega
  have heras : ∀ v ∈ C, (G.neighborFinset v ∩ C) ⊆ C.erase v := by
    intro v hv w hw
    exact Finset.mem_erase.mpr
      ⟨((G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1).ne.symm,
        (Finset.mem_inter.mp hw).2⟩
  by_cases h5 : 5 ≤ C.card
  · obtain ⟨D, hDC, hDcard, hP⟩ := delZ_s4_k1_peel G C Q h5 hmin hQ
    refine ⟨D, hDC, by omega, hP, ?_⟩
    intro v hvC hvD
    by_cases hvu : G.Adj v u
    · exact Or.inl (Or.inl hvu)
    by_cases hvz : G.Adj v z
    · exact Or.inl (Or.inr hvz)
    right
    have h4 := hburied v hvC hvu hvz
    by_contra hno
    push Not at hno
    have hsub : D ⊆ (C.erase v) \ (G.neighborFinset v ∩ C) := by
      intro w hw
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hvD (h ▸ hw), hDC hw⟩, ?_⟩
      intro hmem
      exact hno w hw ((G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hmem).1)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (heras v hvC), Finset.card_erase_of_mem hvC, hDcard] at hcard
    omega
  · have hle4 : C.card ≤ 4 := by omega
    refine ⟨∅, Finset.empty_subset C, by simp, by simp, ?_⟩
    intro v hvC _
    by_cases hvu : G.Adj v u
    · exact Or.inl (Or.inl hvu)
    by_cases hvz : G.Adj v z
    · exact Or.inl (Or.inr hvz)
    exfalso
    have h4 := hburied v hvC hvu hvz
    have hle := Finset.card_le_card (heras v hvC)
    rw [Finset.card_erase_of_mem hvC] at hle
    omega

/-! ### Anchor existence from connectivity -/

/-- In a connected graph, every component of a fibre meets `N(u) ∪ N(z)`. -/
lemma delZ_s4_k1_comp_anchor (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (u z : V) (C D : Finset V)
    (hzC : z ∉ C) (huC : u ∉ C)
    (hpart : ∀ v : V, v ≠ z → v ≠ u → v ∈ C ∨ v ∈ D)
    (hnoCD : ∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b)
    (v : V) (hv : v ∈ C) :
    ∃ q ∈ C, ReachIn G C v q ∧ (G.Adj q u ∨ G.Adj q z) := by
  classical
  obtain ⟨p⟩ := hConn v z
  have key : ∀ {a b : V} (w : G.Walk a b), a ∈ C → b ∉ C →
      ∃ x ∈ C, ∃ y : V, y ∉ C ∧ G.Adj x y ∧ ReachIn G C a x := by
    intro a b w
    induction w with
    | nil => intro ha hb; exact absurd ha hb
    | @cons a x b hadj rest ih =>
      intro ha hb
      by_cases hxC : x ∈ C
      · obtain ⟨x', hx'C, y, hy, hadj', hreach'⟩ := ih hxC hb
        refine ⟨x', hx'C, y, hy, hadj', ?_⟩
        have h1 : ReachIn G C a x := reachIn_adj_D ha hxC hadj
        exact reachIn_trans h1 hreach'
      · exact ⟨a, ha, x, hxC, hadj, reachIn_refl ha⟩
  obtain ⟨x, hxC, y, hyC, hadj, hreach⟩ := key p hv hzC
  by_cases hyz : y = z
  · exact ⟨x, hxC, hreach, Or.inr (hyz ▸ hadj)⟩
  by_cases hyu : y = u
  · exact ⟨x, hxC, hreach, Or.inl (hyu ▸ hadj)⟩
  rcases hpart y hyz hyu with hyD | hyD
  · exact absurd hyD hyC
  · exact absurd hadj (hnoCD x hxC y hyD)

/-! ### Fibre closedness -/

private lemma fiber_closed (G : SimpleGraph V) (u z : V) (C D : Finset V)
    (hpart : ∀ v : V, v ≠ z → v ≠ u → v ∈ C ∨ v ∈ D)
    (hnoCD : ∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b) :
    ∀ v ∈ C, ∀ w : V, G.Adj v w → w ∈ C ∨ w = u ∨ w = z := by
  intro v hv w hadj
  by_cases hwz : w = z
  · exact Or.inr (Or.inr hwz)
  by_cases hwu : w = u
  · exact Or.inr (Or.inl hwu)
  rcases hpart w hwz hwu with hwC | hwD
  · exact Or.inl hwC
  · exact absurd hadj (hnoCD v hv w hwD)

/-! ### Assembly: the `u ~ z` CDS -/

/-- **`u ~ z` CDS assembly.**  When `u ~ z`, the two fibre sets assemble into a connected
dominating set of size `≤ n - 8`. -/
theorem delZ_s4_k1_cds_of_uz (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz_ne : u ≠ z) (huz : G.Adj u z)
    (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hn11 : 11 ≤ Fintype.card V)
    (C0 C1 : Finset V)
    (hz0 : z ∉ C0) (hz1 : z ∉ C1) (hu0 : u ∉ C0) (hu1 : u ∉ C1)
    (hdisj : Disjoint C0 C1)
    (hpart : ∀ v : V, v ≠ z → v ≠ u → v ∈ C0 ∨ v ∈ C1)
    (hno01 : ∀ a ∈ C0, ∀ b ∈ C1, ¬ G.Adj a b)
    (hcard : C0.card + C1.card + 2 = Fintype.card V)
    (hC0_3 : 3 ≤ C0.card) (hC1_3 : 3 ≤ C1.card)
    (hC0_min : ∀ v ∈ C0, 2 ≤ (G.neighborFinset v ∩ C0).card)
    (hC1_min : ∀ v ∈ C1, 2 ≤ (G.neighborFinset v ∩ C1).card)
    (hK3_0 : C0.card = 3 → ∀ v ∈ C0, G.Adj v u ∧ G.Adj v z)
    (hK3_1 : C1.card = 3 → ∀ v ∈ C1, G.Adj v u ∧ G.Adj v z)
    (hZex_0 : C0.card = 3 → ∀ v ∈ C1, ¬ G.Adj v z)
    (hZex_1 : C1.card = 3 → ∀ v ∈ C0, ¬ G.Adj v z) :
    ∃ D : Finset V, D.card ≤ Fintype.card V - 8 ∧ IsConnectedSet G D ∧ IsDomSet G D := by
  classical
  have hcl0 := fiber_closed G u z C0 C1 hpart hno01
  have hcl1 : ∀ v ∈ C1, ∀ w : V, G.Adj v w → w ∈ C1 ∨ w = u ∨ w = z :=
    fiber_closed G u z C1 C0 (fun v h1 h2 => (hpart v h1 h2).symm)
      (fun a ha b hb h => hno01 b hb a ha h.symm)
  have hpart1 : ∀ v : V, v ≠ z → v ≠ u → v ∈ C1 ∨ v ∈ C0 :=
    fun v h1 h2 => (hpart v h1 h2).symm
  have hno10 : ∀ a ∈ C1, ∀ b ∈ C0, ¬ G.Adj a b :=
    fun a ha b hb h => hno01 b hb a ha h.symm
  have hQ0 : ∀ v ∈ C0, ∃ q ∈ C0 ∩ (C0.filter (fun w => G.Adj w u ∨ G.Adj w z)),
      ReachIn G C0 v q := by
    intro v hv
    obtain ⟨q, hqC, hr, hqadj⟩ :=
      delZ_s4_k1_comp_anchor G hConn u z C0 C1 hz0 hu0 hpart hno01 v hv
    exact ⟨q, Finset.mem_inter.mpr ⟨hqC, Finset.mem_filter.mpr ⟨hqC, hqadj⟩⟩, hr⟩
  have hQ1 : ∀ v ∈ C1, ∃ q ∈ C1 ∩ (C1.filter (fun w => G.Adj w u ∨ G.Adj w z)),
      ReachIn G C1 v q := by
    intro v hv
    obtain ⟨q, hqC, hr, hqadj⟩ :=
      delZ_s4_k1_comp_anchor G hConn u z C1 C0 hz1 hu1 hpart1 hno10 v hv
    exact ⟨q, Finset.mem_inter.mpr ⟨hqC, Finset.mem_filter.mpr ⟨hqC, hqadj⟩⟩, hr⟩
  have hdeg0 : ∀ v ∈ C0, 4 ≤ G.degree v := fun v hv => hrest v (fun h => hz0 (h ▸ hv))
  have hdeg1 : ∀ v ∈ C1, 4 ≤ G.degree v := fun v hv => hrest v (fun h => hz1 (h ▸ hv))
  -- the `K₃` fibre gives a `z`-free dominating path through `u`; brand it here
  have hstep_adj : ∀ {D : Finset V} {a b : V}, a ∈ D → b ∈ D → G.Adj a b →
      ReachIn G D a b := fun ha hb hab => reachIn_adj_D ha hb hab
  by_cases hc0 : C0.card = 3
  · -- `C₀ = K₃`
    have hC0u : ∀ v ∈ C0, G.Adj v u := fun v hv => (hK3_0 hc0 v hv).1
    have hZ1none : ∀ v ∈ C1, ¬ G.Adj v z := hZex_0 hc0
    have hQ1' : ∀ v ∈ C1, ∃ q ∈ C1 ∩ (C1.filter (fun w => G.Adj w u ∨ G.Adj w z)),
        ReachIn G C1 v q := hQ1
    have hm1 : 5 ≤ C1.card := by omega
    obtain ⟨D1, hD1C, hD1card, hD1P, hD1dom⟩ :=
      delZ_s4_k1_fiber G u z C1 (C1.filter (fun w => G.Adj w u ∨ G.Adj w z))
        hC1_3 hz1 hu1 hcl1 hC1_min hdeg1 rfl hQ1'
    set D : Finset V := insert u D1 with hD_def
    have huD : u ∈ D := Finset.mem_insert_self u D1
    have hD1D : D1 ⊆ D := Finset.subset_insert u D1
    have hDcard : D.card ≤ Fintype.card V - 8 := by
      have hun : u ∉ D1 := fun h => hu1 (hD1C h)
      have hc : D.card = D1.card + 1 := by
        rw [hD_def]; exact Finset.card_insert_of_notMem hun
      omega
    refine ⟨D, hDcard, ?_, ?_⟩
    · -- connected
      refine ⟨⟨u, huD⟩, fun a ha b hb => ?_⟩
      have hto : ∀ x ∈ D, ReachIn G D x u := by
        intro x hx
        rcases Finset.mem_insert.mp hx with hxu | hxD1
        · rw [hxu]; exact reachIn_refl huD
        · obtain ⟨q, hqDQ, hreach⟩ := hD1P x hxD1
          have hqD1 : q ∈ D1 := (Finset.mem_inter.mp hqDQ).1
          have hqQ : q ∈ C1.filter (fun w => G.Adj w u ∨ G.Adj w z) :=
            (Finset.mem_inter.mp hqDQ).2
          have hqadj : G.Adj q u ∨ G.Adj q z := (Finset.mem_filter.mp hqQ).2
          have hqul : G.Adj q u := by
            rcases hqadj with h | h
            · exact h
            · exact absurd h (hZ1none q (hD1C hqD1))
          have h1 : ReachIn G D x q := reachIn_mono hD1D hreach
          have h2 : ReachIn G D q u := hstep_adj (hD1D hqD1) huD hqul
          exact reachIn_trans h1 h2
      exact reachIn_trans (hto a ha) (reachIn_symm (hto b hb))
    · -- dominating
      intro v
      by_cases hvz : v = z
      · refine ⟨u, huD, ?_⟩
        rw [hvz]
        exact Finset.mem_insert_of_mem ((G.mem_neighborFinset z u).mpr huz.symm)
      by_cases hvu : v = u
      · refine ⟨u, huD, ?_⟩
        rw [hvu]
        exact Finset.mem_insert_self u _
      rcases hpart v hvz hvu with hv0 | hv1
      · exact ⟨u, huD, Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr (hC0u v hv0))⟩
      · by_cases hvD1 : v ∈ D1
        · exact ⟨v, hD1D hvD1, Finset.mem_insert_self v _⟩
        · rcases hD1dom v hv1 hvD1 with hadj | ⟨w, hwD1, hadj⟩
          · rcases hadj with hvu' | hvz'
            · exact ⟨u, huD, Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hvu')⟩
            · exact absurd hvz' (hZ1none v hv1)
          · exact ⟨w, hD1D hwD1, Finset.mem_insert_of_mem ((G.mem_neighborFinset v w).mpr hadj)⟩
  · by_cases hc1 : C1.card = 3
    · -- `C₁ = K₃`
      have hC1u : ∀ v ∈ C1, G.Adj v u := fun v hv => (hK3_1 hc1 v hv).1
      have hZ0none : ∀ v ∈ C0, ¬ G.Adj v z := hZex_1 hc1
      have hm0 : 5 ≤ C0.card := by omega
      obtain ⟨D0, hD0C, hD0card, hD0P, hD0dom⟩ :=
        delZ_s4_k1_fiber G u z C0 (C0.filter (fun w => G.Adj w u ∨ G.Adj w z))
          hC0_3 hz0 hu0 hcl0 hC0_min hdeg0 rfl hQ0
      set D : Finset V := insert u D0 with hD_def
      have huD : u ∈ D := Finset.mem_insert_self u D0
      have hD0D : D0 ⊆ D := Finset.subset_insert u D0
      have hDcard : D.card ≤ Fintype.card V - 8 := by
        have hun : u ∉ D0 := fun h => hu0 (hD0C h)
        have hc : D.card = D0.card + 1 := by
          rw [hD_def]; exact Finset.card_insert_of_notMem hun
        omega
      refine ⟨D, hDcard, ?_, ?_⟩
      · refine ⟨⟨u, huD⟩, fun a ha b hb => ?_⟩
        have hto : ∀ x ∈ D, ReachIn G D x u := by
          intro x hx
          rcases Finset.mem_insert.mp hx with hxu | hxD0
          · rw [hxu]; exact reachIn_refl huD
          · obtain ⟨q, hqDQ, hreach⟩ := hD0P x hxD0
            have hqD0 : q ∈ D0 := (Finset.mem_inter.mp hqDQ).1
            have hqQ : q ∈ C0.filter (fun w => G.Adj w u ∨ G.Adj w z) :=
              (Finset.mem_inter.mp hqDQ).2
            have hqadj : G.Adj q u ∨ G.Adj q z := (Finset.mem_filter.mp hqQ).2
            have hqul : G.Adj q u := by
              rcases hqadj with h | h
              · exact h
              · exact absurd h (hZ0none q (hD0C hqD0))
            have h1 : ReachIn G D x q := reachIn_mono hD0D hreach
            have h2 : ReachIn G D q u := hstep_adj (hD0D hqD0) huD hqul
            exact reachIn_trans h1 h2
        exact reachIn_trans (hto a ha) (reachIn_symm (hto b hb))
      · intro v
        by_cases hvz : v = z
        · refine ⟨u, huD, ?_⟩
          rw [hvz]
          exact Finset.mem_insert_of_mem ((G.mem_neighborFinset z u).mpr huz.symm)
        by_cases hvu : v = u
        · refine ⟨u, huD, ?_⟩
          rw [hvu]
          exact Finset.mem_insert_self u _
        rcases hpart v hvz hvu with hv0 | hv1
        · by_cases hvD0 : v ∈ D0
          · exact ⟨v, hD0D hvD0, Finset.mem_insert_self v _⟩
          · rcases hD0dom v hv0 hvD0 with hadj | ⟨w, hwD0, hadj⟩
            · rcases hadj with hvu' | hvz'
              · exact ⟨u, huD, Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hvu')⟩
              · exact absurd hvz' (hZ0none v hv0)
            · exact ⟨w, hD0D hwD0, Finset.mem_insert_of_mem ((G.mem_neighborFinset v w).mpr hadj)⟩
        · exact ⟨u, huD, Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr (hC1u v hv1))⟩
    · -- both fibres have size `≥ 4`
      have hm0 : 4 ≤ C0.card := by omega
      have hm1 : 4 ≤ C1.card := by omega
      obtain ⟨D0, hD0C, hD0card, hD0P, hD0dom⟩ :=
        delZ_s4_k1_fiber G u z C0 (C0.filter (fun w => G.Adj w u ∨ G.Adj w z))
          hC0_3 hz0 hu0 hcl0 hC0_min hdeg0 rfl hQ0
      obtain ⟨D1, hD1C, hD1card, hD1P, hD1dom⟩ :=
        delZ_s4_k1_fiber G u z C1 (C1.filter (fun w => G.Adj w u ∨ G.Adj w z))
          hC1_3 hz1 hu1 hcl1 hC1_min hdeg1 rfl hQ1
      set D : Finset V := {u, z} ∪ (D0 ∪ D1) with hD_def
      have huD : u ∈ D := by simp [hD_def]
      have hzD : z ∈ D := by simp [hD_def]
      have hD0D : D0 ⊆ D := fun x hx => by simp [hD_def, hx]
      have hD1D : D1 ⊆ D := fun x hx => by simp [hD_def, hx]
      have huZ : Disjoint ({u, z} : Finset V) (D0 ∪ D1) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        rcases Finset.mem_insert.mp hx with rfl | hx''
        · rcases Finset.mem_union.mp hx' with h | h
          · exact hu0 (hD0C h)
          · exact hu1 (hD1C h)
        · have hxz : x = z := Finset.mem_singleton.mp hx''
          rcases Finset.mem_union.mp hx' with h | h
          · exact hz0 (hxz ▸ hD0C h)
          · exact hz1 (hxz ▸ hD1C h)
      have hD01 : Disjoint D0 D1 := by
        rw [Finset.disjoint_left]
        intro x hx hy
        exact Finset.disjoint_left.mp hdisj (hD0C hx) (hD1C hy)
      have hDcard : D.card ≤ Fintype.card V - 8 := by
        have hc1 := Finset.card_union_of_disjoint hD01
        have hc2 := Finset.card_union_of_disjoint huZ
        have hpair : ({u, z} : Finset V).card = 2 := Finset.card_pair huz_ne
        rw [hD_def]
        omega
      refine ⟨D, hDcard, ?_, ?_⟩
      · -- connected
        have hto : ∀ x ∈ D, ReachIn G D x u := by
          intro x hx
          simp only [hD_def, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with (hxu | hxz) | (hxD0 | hxD1)
          · rw [hxu]; exact reachIn_refl huD
          · rw [hxz]
            exact hstep_adj hzD huD huz.symm
          · obtain ⟨q, hqDQ, hreach⟩ := hD0P x hxD0
            have hqD0 : q ∈ D0 := (Finset.mem_inter.mp hqDQ).1
            have hqQ : q ∈ C0.filter (fun w => G.Adj w u ∨ G.Adj w z) :=
              (Finset.mem_inter.mp hqDQ).2
            have hqadj : G.Adj q u ∨ G.Adj q z := (Finset.mem_filter.mp hqQ).2
            have h1 : ReachIn G D x q := reachIn_mono hD0D hreach
            rcases hqadj with hqu | hqz
            · exact reachIn_trans h1 (hstep_adj (hD0D hqD0) huD hqu)
            · have h2 : ReachIn G D q z := hstep_adj (hD0D hqD0) hzD hqz
              exact reachIn_trans h1 (reachIn_trans h2 (hstep_adj hzD huD huz.symm))
          · obtain ⟨q, hqDQ, hreach⟩ := hD1P x hxD1
            have hqD1 : q ∈ D1 := (Finset.mem_inter.mp hqDQ).1
            have hqQ : q ∈ C1.filter (fun w => G.Adj w u ∨ G.Adj w z) :=
              (Finset.mem_inter.mp hqDQ).2
            have hqadj : G.Adj q u ∨ G.Adj q z := (Finset.mem_filter.mp hqQ).2
            have h1 : ReachIn G D x q := reachIn_mono hD1D hreach
            rcases hqadj with hqu | hqz
            · exact reachIn_trans h1 (hstep_adj (hD1D hqD1) huD hqu)
            · have h2 : ReachIn G D q z := hstep_adj (hD1D hqD1) hzD hqz
              exact reachIn_trans h1 (reachIn_trans h2 (hstep_adj hzD huD huz.symm))
        exact ⟨⟨u, huD⟩, fun a ha b hb => reachIn_trans (hto a ha) (reachIn_symm (hto b hb))⟩
      · -- dominating
        intro v
        by_cases hvz : v = z
        · refine ⟨u, huD, ?_⟩
          rw [hvz]
          exact Finset.mem_insert_of_mem ((G.mem_neighborFinset z u).mpr huz.symm)
        by_cases hvu : v = u
        · refine ⟨u, huD, ?_⟩
          rw [hvu]
          exact Finset.mem_insert_self u _
        rcases hpart v hvz hvu with hv0 | hv1
        · by_cases hvD0 : v ∈ D0
          · exact ⟨v, hD0D hvD0, Finset.mem_insert_self v _⟩
          · rcases hD0dom v hv0 hvD0 with hadj | ⟨w, hwD0, hadj⟩
            · rcases hadj with hvu' | hvz'
              · exact ⟨u, huD, Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hvu')⟩
              · exact ⟨z, hzD, Finset.mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
            · exact ⟨w, hD0D hwD0, Finset.mem_insert_of_mem ((G.mem_neighborFinset v w).mpr hadj)⟩
        · by_cases hvD1 : v ∈ D1
          · exact ⟨v, hD1D hvD1, Finset.mem_insert_self v _⟩
          · rcases hD1dom v hv1 hvD1 with hadj | ⟨w, hwD1, hadj⟩
            · rcases hadj with hvu' | hvz'
              · exact ⟨u, huD, Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hvu')⟩
              · exact ⟨z, hzD, Finset.mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
            · exact ⟨w, hD1D hwD1, Finset.mem_insert_of_mem ((G.mem_neighborFinset v w).mpr hadj)⟩


/-! ### The `u ~ z` branch of the `k = 1` engine -/

/-- **`k = 1` engine, `u ~ z` branch.**  Under the `s = 4` window hypotheses
(`11 ≤ n ≤ 16`, `deg z < 4`, all other degrees `≥ 4`, `Ls G < 8`) and a `k = 1` cut with
`u ~ z`, the graph is traceable. -/
theorem delZ_s4_k1_contra_of_uz (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn : 11 ≤ Fintype.card V ∧ Fintype.card V ≤ 16)
    (S : Finset V) (hzS : z ∉ S) (hS1 : S.card = 1)
    (huz : ∀ u : V, S = {u} → G.Adj u z)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    IsTraceable G := by
  classical
  let C0 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = 0)
  let C1 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = 1)
  obtain ⟨u, huz_ne, hSu, hz0, hz1, hu0, hu1, hdisj, hpart, hcard, hno01, hC0_3, hC1_3,
    hC0_min, hC1_min⟩ :=
    delZ_s4_k1_setup G z hrest S hzS hS1 f hf hno
  obtain ⟨_, _, _, _, _, _, _, _, hK3_0, hK3_1, hZex_0, hZex_1⟩ :=
    delZ_s4_k1_struct G z u huz_ne C0 C1 hz0 hz1 hu0 hu1 hdisj hpart hno01 hrest hdz
      hC0_min hC1_min
  have huzadj : G.Adj u z := huz u hSu
  obtain ⟨D, hDcard, hDconn, hDdom⟩ :=
    delZ_s4_k1_cds_of_uz G hConn z u huz_ne huzadj hrest hn.1 C0 C1 hz0 hz1 hu0 hu1 hdisj
      hpart hno01 hcard hC0_3 hC1_3 hC0_min hC1_min hK3_0 hK3_1 hZex_0 hZex_1
  exact (delZ_s4_cds_contra G hLs hn.1 D hDcard hDconn hDdom).elim

#print axioms WOWII190.delZ_s4_k1_peel
#print axioms WOWII190.delZ_s4_k1_fiber
#print axioms WOWII190.delZ_s4_k1_cds_of_uz
#print axioms WOWII190.delZ_s4_k1_contra_of_uz

end WOWII190
