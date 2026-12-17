import WOWII190.R38_S4_K1_Core

/-!
# `R38_S4_K1_NotUZ.lean` — the `u ≁ z` branch of the `k = 1` engine: common-neighbour case

## What is proved here (0 sorry, no custom axioms, no `native_decide`)

* `delZ_s4_k1_peel_at` — **prescribed-anchor peeling**: if `r ∈ C ∩ Q`, the peeled set `D`
  of `delZ_s4_k1_peel` can be chosen to contain `r`.
* `delZ_s4_k1_fiber_at` — **prescribed-anchor fibre lemma**: the fibre lemma with `a ∈ D`
  and `|D| ≤ max (|C| - 4) 1`.
* `delZ_s4_k1_cds_of_notuz_cn` — **`u ≁ z` with a common neighbour in a fibre of size `≥ 5`**:
  if `a ∈ X` is adjacent to both `u` and `z`, `|X| ≥ 5` and `|Y| ≥ 4`, then `G` has a
  connected dominating set of size `≤ |V| - 8`; with `Ls G < 8` this is a contradiction.
* `delZ_s4_k1_contra_of_notuz_cnbr` — the socket-shaped statement (`k = 1` socket
  `hE1_notuz` of the `s = 4` window) in the case `∀ u, S = {u} → ¬ G.Adj u z` where some
  common neighbour of `u` and `z` lies in a fibre of size `≥ 5` whose partner fibre has
  size `≥ 4`.

## Not proved here (open)

The remaining `u ≁ z` configurations (measured in `_w/out/R38_190/s4/_k1_dich.py`,
4040 sampled `u ≁ z` configurations of the `11 ≤ n ≤ 16` window):

* no common neighbour of `u` and `z` (130 / 4040); in all 130 sampled cases an
  `N(u)`-`N(z)` edge exists inside a fibre, so the `u`-`z` connection then costs two
  vertices of one fibre, which needs a saving in the other fibre;
* a common neighbour only inside a fibre of size `4` (954 / 4040);
* the `(3, m)` cells with `u ≁ z`: here `z ∉ D` is forced and one needs
  `D = {u, a} ∪ D₁` with `|D₁| ≤ |C₁| - 5`, which fails for 9% of the `(3, 6)`
  configurations (`n = 11`); those exceptions are traceable, not CDS-contradictable.

**Counterexamples to the pure CDS route** (`_k1_embed.py`, `_k1_embed2.py`): for `n = 12`
cell `(3, 7)` and `n = 16` cell `(7, 7)` there exist configurations with `u ≁ z` whose
*minimum* connected dominating set has size `n - 7 > n - 8` yet which are traceable.  So
the `u ≁ z` branch genuinely needs the traceability route in some cases.

0 sorry, no custom axioms, no `native_decide`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Private bridges (copies of the helpers of `R38_S4_K1_Core`) -/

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

private lemma peel_core_at (G : SimpleGraph V) [DecidableRel G.Adj] (C Q : Finset V)
    (r : V) (hrQ : r ∈ Q)
    (h5 : 5 ≤ C.card)
    (hδ : ∀ v ∈ C, 2 ≤ (G.neighborFinset v ∩ C).card) :
    ∀ n, ∀ D : Finset V, D.card = n → D ⊆ C → r ∈ D →
      (∀ v ∈ D, ∃ q ∈ D ∩ Q, ReachIn G D v q) →
      (∀ v ∈ C, ∀ x ∈ D, ∀ y ∈ D, ReachIn G C v x → ReachIn G C v y →
        ReachIn G D x y) →
      (∀ w ∈ C, ∃ x ∈ D, ReachIn G C w x) →
      C.card - 4 ≤ D.card →
      ∃ D' ⊆ C, r ∈ D' ∧ D'.card = C.card - 4 ∧
        (∀ v ∈ D', ∃ q ∈ D' ∩ Q, ReachIn G D' v q) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D hDn hDC hrD hP hconn hmeet hle
    by_cases hfin : D.card = C.card - 4
    · exact ⟨D, hDC, hrD, hfin, hP⟩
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
        (∀ x' : Tsp.verts, Tsp.coe.Adj l x' ↔ x' = w) ∧
          l.1 ≠ (if r ∈ K then r else q) := by
      by_cases haq : a.1 = (if r ∈ K then r else q)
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
      · have hsub : DK.erase e ⊆ D.erase e := by
          intro u' hu'
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu').1,
            hDKsubD (Finset.mem_erase.mp hu').2⟩
        have hvDK : v ∈ DK := Finset.mem_inter.mpr ⟨hvD, hvK⟩
        have hv_er : v ∈ DK.erase e := Finset.mem_erase.mpr ⟨hve, hvDK⟩
        by_cases hrK : r ∈ K
        · have hre : r ≠ e := by
            intro hre
            refine hlq ?_
            rw [if_pos hrK]
            exact he.symm.trans hre.symm
          have hr_er : r ∈ DK.erase e :=
            Finset.mem_erase.mpr ⟨hre, Finset.mem_inter.mpr ⟨hrD, hrK⟩⟩
          refine ⟨r, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hre, hrD⟩, hrQ⟩, ?_⟩
          exact reachIn_mono hsub (herase_conn v hv_er r hr_er)
        · have hlqq : l.1 ≠ q := by
            intro hlqq
            refine hlq ?_
            rw [if_neg hrK]
            exact hlqq
          have hq_er : q ∈ DK.erase e := Finset.mem_erase.mpr ⟨hlqq.symm, hqDK⟩
          refine ⟨q, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hlqq.symm, hqD⟩, hqQ⟩, ?_⟩
          exact reachIn_mono hsub (herase_conn v hv_er q hq_er)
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
    have hrD' : r ∈ D.erase e := by
      refine Finset.mem_erase.mpr ⟨?_, hrD⟩
      intro hre
      have hfr : r ∈ K := by rw [hre]; exact hlK
      refine hlq ?_
      rw [if_pos hfr]
      exact he.symm.trans hre.symm
    exact ih (D.erase e).card hD'n (D.erase e) rfl hsub' hrD' hP' hconn' hmeet' hle'


/-- **Prescribed-anchor peeling lemma.**  If `r ∈ C ∩ Q`, the peeled set of
`delZ_s4_k1_peel` can be chosen to contain `r`. -/
lemma delZ_s4_k1_peel_at (G : SimpleGraph V) [DecidableRel G.Adj] (C Q : Finset V) (r : V)
    (hrC : r ∈ C) (hrQ : r ∈ Q)
    (h5 : 5 ≤ C.card)
    (hδ : ∀ v ∈ C, 2 ≤ (G.neighborFinset v ∩ C).card)
    (hQ : ∀ v ∈ C, ∃ q ∈ C ∩ Q, ReachIn G C v q) :
    ∃ D ⊆ C, r ∈ D ∧ D.card = C.card - 4 ∧ (∀ v ∈ D, ∃ q ∈ D ∩ Q, ReachIn G D v q) := by
  refine peel_core_at G C Q r hrQ h5 hδ C.card C rfl (Finset.Subset.refl C) hrC hQ ?_ ?_ (by omega)
  · intro v _ x hx y hy h1 h2
    exact reachIn_trans (reachIn_symm h1) h2
  · intro w hw
    exact ⟨w, hw, reachIn_refl hw⟩

/-! ### The prescribed-anchor fibre lemma -/

/-- **Fibre lemma with a prescribed anchor.**  Same as `delZ_s4_k1_fiber`, but the peeled
set is required to contain `a ∈ C ∩ Q`, and its size bound becomes `≤ max (|C| - 4) 1`. -/
lemma delZ_s4_k1_fiber_at (G : SimpleGraph V) [DecidableRel G.Adj]
    (u z : V) (C Q : Finset V) (a : V) (haC : a ∈ C) (haQ : a ∈ Q)
    (h3 : 3 ≤ C.card)
    (hzC : z ∉ C) (huC : u ∉ C)
    (hclosed : ∀ v ∈ C, ∀ w : V, G.Adj v w → w ∈ C ∨ w = u ∨ w = z)
    (hmin : ∀ v ∈ C, 2 ≤ (G.neighborFinset v ∩ C).card)
    (hdeg : ∀ v ∈ C, 4 ≤ G.degree v)
    (hQ : ∀ v ∈ C, ∃ q ∈ C ∩ Q, ReachIn G C v q) :
    ∃ D ⊆ C, a ∈ D ∧ D.card ≤ max (C.card - 4) 1 ∧
      (∀ v ∈ D, ∃ q ∈ D ∩ Q, ReachIn G D v q) ∧
      (∀ v ∈ C, v ∉ D → (G.Adj v u ∨ G.Adj v z) ∨ ∃ w ∈ D, G.Adj v w) := by
  classical
  have hburied : ∀ v ∈ C, ¬ G.Adj v u → ¬ G.Adj v z →
      4 ≤ (G.neighborFinset v ∩ C).card := by
    intro v hv hvu hvz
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
  · obtain ⟨D, hDC, haD, hDcard, hP⟩ := delZ_s4_k1_peel_at G C Q a haC haQ h5 hmin hQ
    refine ⟨D, hDC, haD, by omega, hP, ?_⟩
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
    refine ⟨{a}, ?_, Finset.mem_singleton_self a, by simp, ?_, ?_⟩
    · intro w hw
      rw [Finset.mem_singleton] at hw
      rw [hw]
      exact haC
    · intro v hv
      rw [Finset.mem_singleton] at hv
      rw [hv]
      exact ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self a, haQ⟩,
        reachIn_refl (Finset.mem_singleton_self a)⟩
    · intro v hvC hvD
      have hvne : v ≠ a := fun h => hvD (h ▸ Finset.mem_singleton_self a)
      by_cases hvu : G.Adj v u
      · exact Or.inl (Or.inl hvu)
      by_cases hvz : G.Adj v z
      · exact Or.inl (Or.inr hvz)
      exfalso
      have h4 := hburied v hvC hvu hvz
      have hle := Finset.card_le_card (heras v hvC)
      rw [Finset.card_erase_of_mem hvC] at hle
      omega

/-! ### A single-edge `ReachIn` helper -/

private lemma k1_reach_adj {G : SimpleGraph V} {E : Finset V} {x y : V}
    (hx : x ∈ E) (hy : y ∈ E) (hadj : G.Adj x y) : ReachIn G E x y := by
  refine ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, fun w hw => ?_⟩
  rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] at hw
  simp at hw
  rcases hw with rfl | rfl
  · exact hx
  · exact hy

/-! ### The `u ≁ z` branch with a common neighbour in a large fibre -/

/-- **`u ≁ z` with a common neighbour in a fibre of size `≥ 5`.**  If `a ∈ X` is adjacent
to both `u` and `z`, `|X| ≥ 5` and `|Y| ≥ 4`, then `G` admits a connected dominating set
of size `≤ |V| - 8`. -/
theorem delZ_s4_k1_cds_of_notuz_cn (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz_ne : u ≠ z) (hnotuz : ¬ G.Adj u z)
    (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (X Y : Finset V)
    (hzX : z ∉ X) (hzY : z ∉ Y) (huX : u ∉ X) (huY : u ∉ Y)
    (hdisj : Disjoint X Y)
    (hpart : ∀ v : V, v ≠ z → v ≠ u → v ∈ X ∨ v ∈ Y)
    (hnoXY : ∀ a' ∈ X, ∀ b' ∈ Y, ¬ G.Adj a' b')
    (hcard : X.card + Y.card + 2 = Fintype.card V)
    (hX3 : 3 ≤ X.card) (hY3 : 3 ≤ Y.card)
    (hXmin : ∀ v ∈ X, 2 ≤ (G.neighborFinset v ∩ X).card)
    (hYmin : ∀ v ∈ Y, 2 ≤ (G.neighborFinset v ∩ Y).card)
    (a : V) (haX : a ∈ X) (hau : G.Adj a u) (haz : G.Adj a z)
    (hX5 : 5 ≤ X.card) (hY4 : 4 ≤ Y.card) :
    ∃ D : Finset V, D.card ≤ Fintype.card V - 8 ∧ IsConnectedSet G D ∧ IsDomSet G D := by
  classical
  have hclosedX : ∀ v ∈ X, ∀ w : V, G.Adj v w → w ∈ X ∨ w = u ∨ w = z := by
    intro v hv w hvw
    by_cases hwz : w = z
    · exact Or.inr (Or.inr hwz)
    by_cases hwu : w = u
    · exact Or.inr (Or.inl hwu)
    rcases hpart w hwz hwu with hwX | hwY
    · exact Or.inl hwX
    · exfalso
      rcases hpart v (fun h => hzX (h ▸ hv)) (fun h => huX (h ▸ hv)) with hvX | hvY
      · exact hnoXY v hvX w hwY hvw
      · exact Finset.disjoint_left.mp hdisj hv hvY
  have hclosedY : ∀ v ∈ Y, ∀ w : V, G.Adj v w → w ∈ Y ∨ w = u ∨ w = z := by
    intro v hv w hvw
    by_cases hwz : w = z
    · exact Or.inr (Or.inr hwz)
    by_cases hwu : w = u
    · exact Or.inr (Or.inl hwu)
    rcases hpart w hwz hwu with hwX | hwY
    · exfalso
      rcases hpart v (fun h => hzY (h ▸ hv)) (fun h => huY (h ▸ hv)) with hvX | hvY
      · exact Finset.disjoint_left.mp hdisj hvX hv
      · exact hnoXY w hwX v hvY hvw.symm
    · exact Or.inl hwY
  have hpart' : ∀ v : V, v ≠ z → v ≠ u → v ∈ Y ∨ v ∈ X := by
    intro v h1 h2
    rcases hpart v h1 h2 with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hno' : ∀ a' ∈ Y, ∀ b' ∈ X, ¬ G.Adj a' b' := by
    intro a' ha' b' hb' hadj
    exact hnoXY b' hb' a' ha' hadj.symm
  have hQX : ∀ v ∈ X, ∃ q ∈ X ∩ X.filter (fun w => G.Adj w u ∨ G.Adj w z), ReachIn G X v q := by
    intro v hv
    obtain ⟨q, hqX, hreach, hqadj⟩ :=
      delZ_s4_k1_comp_anchor G hConn u z X Y hzX huX hpart hnoXY v hv
    exact ⟨q, Finset.mem_inter.mpr ⟨hqX, Finset.mem_filter.mpr ⟨hqX, hqadj⟩⟩, hreach⟩
  have hQY : ∀ v ∈ Y, ∃ q ∈ Y ∩ Y.filter (fun w => G.Adj w u ∨ G.Adj w z), ReachIn G Y v q := by
    intro v hv
    obtain ⟨q, hqY, hreach, hqadj⟩ :=
      delZ_s4_k1_comp_anchor G hConn u z Y X hzY huY hpart' hno' v hv
    exact ⟨q, Finset.mem_inter.mpr ⟨hqY, Finset.mem_filter.mpr ⟨hqY, hqadj⟩⟩, hreach⟩
  have hdegX : ∀ v ∈ X, 4 ≤ G.degree v := fun v hv => hrest v (fun h => hzX (h ▸ hv))
  have hdegY : ∀ v ∈ Y, 4 ≤ G.degree v := fun v hv => hrest v (fun h => hzY (h ▸ hv))
  obtain ⟨D0, hD0X, haD0, hD0card, hD0P, hD0dom⟩ :=
    delZ_s4_k1_fiber_at G u z X (X.filter (fun w => G.Adj w u ∨ G.Adj w z)) a haX
      (Finset.mem_filter.mpr ⟨haX, Or.inl hau⟩) hX3 hzX huX hclosedX hXmin hdegX hQX
  obtain ⟨D1, hD1Y, hD1card, hD1P, hD1dom⟩ :=
    delZ_s4_k1_fiber G u z Y (Y.filter (fun w => G.Adj w u ∨ G.Adj w z))
      hY3 hzY huY hclosedY hYmin hdegY rfl hQY
  have hD0c : D0.card ≤ X.card - 4 := by
    have h := hD0card
    rw [max_eq_left (by omega : 1 ≤ X.card - 4)] at h
    exact h
  have hD1c : D1.card ≤ Y.card - 4 := hD1card
  set D : Finset V := {u, z} ∪ (D0 ∪ D1) with hDdef
  have huD : u ∈ D := by simp [hDdef]
  have hzD : z ∈ D := by simp [hDdef]
  have haD : a ∈ D := by
    rw [hDdef]
    exact Finset.mem_union_right _ (Finset.mem_union_left _ haD0)
  have hD0D : D0 ⊆ D := fun x hx => by
    rw [hDdef]
    exact Finset.mem_union_right _ (Finset.mem_union_left _ hx)
  have hD1D : D1 ⊆ D := fun x hx => by
    rw [hDdef]
    exact Finset.mem_union_right _ (Finset.mem_union_right _ hx)
  have huZ : Disjoint ({u, z} : Finset V) (D0 ∪ D1) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rcases Finset.mem_insert.mp hx with rfl | hx''
    · rcases Finset.mem_union.mp hx' with h | h
      · exact huX (hD0X h)
      · exact huY (hD1Y h)
    · have hxz : x = z := Finset.mem_singleton.mp hx''
      rcases Finset.mem_union.mp hx' with h | h
      · exact hzX (hxz ▸ hD0X h)
      · exact hzY (hxz ▸ hD1Y h)
  have hD01 : Disjoint D0 D1 := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact Finset.disjoint_left.mp hdisj (hD0X hx) (hD1Y hy)
  have hDcard : D.card ≤ Fintype.card V - 8 := by
    have hc1 := Finset.card_union_of_disjoint hD01
    have hc2 := Finset.card_union_of_disjoint huZ
    have hpair : ({u, z} : Finset V).card = 2 := Finset.card_pair huz_ne
    rw [hDdef]
    omega
  have hzu : ReachIn G D z u :=
    reachIn_trans (k1_reach_adj hzD haD haz.symm) (k1_reach_adj haD huD hau)
  have hDconn : IsConnectedSet G D := by
    have hto : ∀ x ∈ D, ReachIn G D x u := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h12
      · rcases Finset.mem_insert.mp h1 with hxu | hxz
        · rw [hxu]; exact reachIn_refl huD
        · have hxz' : x = z := Finset.mem_singleton.mp hxz
          rw [hxz']; exact hzu
      · rcases Finset.mem_union.mp h12 with hx0 | hx1
        · obtain ⟨q, hqDQ, hreach⟩ := hD0P x hx0
          have hqD0 : q ∈ D0 := (Finset.mem_inter.mp hqDQ).1
          have hqQ : q ∈ X.filter (fun w => G.Adj w u ∨ G.Adj w z) :=
            (Finset.mem_inter.mp hqDQ).2
          have hqadj : G.Adj q u ∨ G.Adj q z := (Finset.mem_filter.mp hqQ).2
          have hqD : q ∈ D := hD0D hqD0
          have h1 : ReachIn G D x q := reachIn_mono hD0D hreach
          rcases hqadj with hqu | hqz
          · exact reachIn_trans h1 (k1_reach_adj hqD huD hqu)
          · exact reachIn_trans h1 (reachIn_trans (k1_reach_adj hqD hzD hqz) hzu)
        · obtain ⟨q, hqDQ, hreach⟩ := hD1P x hx1
          have hqD1 : q ∈ D1 := (Finset.mem_inter.mp hqDQ).1
          have hqQ : q ∈ Y.filter (fun w => G.Adj w u ∨ G.Adj w z) :=
            (Finset.mem_inter.mp hqDQ).2
          have hqadj : G.Adj q u ∨ G.Adj q z := (Finset.mem_filter.mp hqQ).2
          have hqD : q ∈ D := hD1D hqD1
          have h1 : ReachIn G D x q := reachIn_mono hD1D hreach
          rcases hqadj with hqu | hqz
          · exact reachIn_trans h1 (k1_reach_adj hqD huD hqu)
          · exact reachIn_trans h1 (reachIn_trans (k1_reach_adj hqD hzD hqz) hzu)
    exact ⟨⟨u, huD⟩, fun x hx y hy => reachIn_trans (hto x hx) (reachIn_symm (hto y hy))⟩
  have hDdom : IsDomSet G D := by
    intro v
    by_cases hvD : v ∈ D
    · exact ⟨v, hvD, Finset.mem_insert_self v _⟩
    · have hvz : v ≠ z := fun h => hvD (h ▸ hzD)
      have hvu : v ≠ u := fun h => hvD (h ▸ huD)
      rcases hpart v hvz hvu with hvX | hvY
      · have hv0 : v ∉ D0 := fun h => hvD (hD0D h)
        rcases hD0dom v hvX hv0 with hadj | ⟨w, hw0, hadj⟩
        · rcases hadj with hvu' | hvz'
          · exact ⟨u, huD, Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hvu')⟩
          · exact ⟨z, hzD, Finset.mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
        · exact ⟨w, hD0D hw0, Finset.mem_insert_of_mem ((G.mem_neighborFinset v w).mpr hadj)⟩
      · have hv1 : v ∉ D1 := fun h => hvD (hD1D h)
        rcases hD1dom v hvY hv1 with hadj | ⟨w, hw1, hadj⟩
        · rcases hadj with hvu' | hvz'
          · exact ⟨u, huD, Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hvu')⟩
          · exact ⟨z, hzD, Finset.mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
        · exact ⟨w, hD1D hw1, Finset.mem_insert_of_mem ((G.mem_neighborFinset v w).mpr hadj)⟩
  exact ⟨D, hDcard, hDconn, hDdom⟩

/-! ### The socket-shaped statement -/

/-- **`k = 1` socket `hE1_notuz`, common-neighbour case.**  Under the `s = 4` window
hypotheses, if the cut vertex `u` (the unique element of `S`) is **not** adjacent to `z`,
and some common neighbour `a` of `u` and `z` lies in a fibre of size `≥ 5` whose partner
fibre has size `≥ 4`, then `G` is traceable. -/
theorem delZ_s4_k1_contra_of_notuz_cnbr (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn : 11 ≤ Fintype.card V ∧ Fintype.card V ≤ 16)
    (S : Finset V) (hzS : z ∉ S) (hS1 : S.card = 1)
    (hnotuz : ∀ u : V, S = {u} → ¬ G.Adj u z)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hcn : ∀ u : V, S = {u} → ∃ (a : V) (ha : a ≠ z ∧ a ∉ S),
      G.Adj a u ∧ G.Adj a z ∧
      5 ≤ (Finset.univ.filter (fun w : V =>
        ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = f ⟨a, ha⟩)).card ∧
      4 ≤ (Finset.univ.filter (fun w : V =>
        ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ ≠ f ⟨a, ha⟩)).card) :
    IsTraceable G := by
  classical
  let C0 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = 0)
  let C1 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = 1)
  obtain ⟨u, huz_ne, hSu, hz0, hz1, hu0, hu1, hdisj, hpart, hcard, hno01, hC0_3, hC1_3,
    hC0_min, hC1_min⟩ :=
    delZ_s4_k1_setup G z hrest S hzS hS1 f hf hno
  obtain ⟨a, ha, hau, haz, hbig, hother⟩ := hcn u hSu
  have hau_ne : a ≠ u := by
    intro h
    exact G.loopless.irrefl u (h ▸ hau)
  have hfab : ∀ t : Fin 2, t = 0 ∨ t = 1 := by decide
  have hiff : ∀ t c d : Fin 2, c ≠ d → (t ≠ c ↔ t = d) := by decide
  have hfilt : ∀ c d : Fin 2, c ≠ d →
      (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ ≠ c)) =
      (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = d)) := by
    intro c d hcd
    congr 1
    funext w
    exact propext ⟨fun ⟨h, hh⟩ => ⟨h, (hiff _ c d hcd).mp hh⟩,
      fun ⟨h, hh⟩ => ⟨h, (hiff _ c d hcd).mpr hh⟩⟩
  rcases hfab (f ⟨a, ha⟩) with hfa | hfa
  · -- `a` lies in fibre `C0`
    have hfeq : (Finset.univ.filter (fun w : V =>
        ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = f ⟨a, ha⟩)) = C0 := by
      simp only [C0, hfa]
    have hfne : (Finset.univ.filter (fun w : V =>
        ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ ≠ f ⟨a, ha⟩)) = C1 := by
      rw [hfilt (f ⟨a, ha⟩) 1 (by rw [hfa]; decide)]
    have hX5 : 5 ≤ C0.card := by rw [← hfeq]; exact hbig
    have hY4 : 4 ≤ C1.card := by rw [← hfne]; exact hother
    have haC0 : a ∈ C0 := by
      simp only [C0, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ha, hfa⟩
    obtain ⟨D, hDcard, hDconn, hDdom⟩ :=
      delZ_s4_k1_cds_of_notuz_cn G hConn z u huz_ne (hnotuz u hSu) hrest C0 C1
        hz0 hz1 hu0 hu1 hdisj hpart hno01 hcard hC0_3 hC1_3 hC0_min hC1_min
        a haC0 hau haz hX5 hY4
    exact (delZ_s4_cds_contra G hLs hn.1 D hDcard hDconn hDdom).elim
  · -- `a` lies in fibre `C1`
    have hfeq : (Finset.univ.filter (fun w : V =>
        ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = f ⟨a, ha⟩)) = C1 := by
      simp only [C1, hfa]
    have hfne : (Finset.univ.filter (fun w : V =>
        ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ ≠ f ⟨a, ha⟩)) = C0 := by
      rw [hfilt (f ⟨a, ha⟩) 0 (by rw [hfa]; decide)]
    have hX5 : 5 ≤ C1.card := by rw [← hfeq]; exact hbig
    have hY4 : 4 ≤ C0.card := by rw [← hfne]; exact hother
    have haC1 : a ∈ C1 := by
      simp only [C1, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ha, hfa⟩
    have hpart' : ∀ v : V, v ≠ z → v ≠ u → v ∈ C1 ∨ v ∈ C0 := by
      intro v h1 h2
      rcases hpart v h1 h2 with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hno01' : ∀ a' ∈ C1, ∀ b' ∈ C0, ¬ G.Adj a' b' := by
      intro a' ha' b' hb' hadj
      exact hno01 b' hb' a' ha' hadj.symm
    have hcard' : C1.card + C0.card + 2 = Fintype.card V := by
      rw [add_comm C1.card C0.card]; exact hcard
    obtain ⟨D, hDcard, hDconn, hDdom⟩ :=
      delZ_s4_k1_cds_of_notuz_cn G hConn z u huz_ne (hnotuz u hSu) hrest C1 C0
        hz1 hz0 hu1 hu0 hdisj.symm hpart' hno01' hcard' hC1_3 hC0_3 hC1_min hC0_min
        a haC1 hau haz hX5 hY4
    exact (delZ_s4_cds_contra G hLs hn.1 D hDcard hDconn hDdom).elim

#print axioms WOWII190.delZ_s4_k1_peel_at
#print axioms WOWII190.delZ_s4_k1_fiber_at
#print axioms WOWII190.delZ_s4_k1_cds_of_notuz_cn
#print axioms WOWII190.delZ_s4_k1_contra_of_notuz_cnbr

end WOWII190
