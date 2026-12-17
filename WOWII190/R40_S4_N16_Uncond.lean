import WOWII190.DeadLeafPlus2_Rooted
import WOWII190.TheoremA_S4_N15_Final

/-!
# `R40_S4_N16_Uncond.lean` — Unconditional `8 ≤ Ls G` for `s = 4, n = 16, δ < 4` (0 sorry)

Proves `delZ_s4_n16_ls_ge_8`:
For **every** connected simple graph `G` on `16` vertices with a vertex `z` such that
`∀ v ≠ z, 4 ≤ G.degree v` and `G.degree z < 4`, we have `(8 : ℝ) ≤ Ls G`.

This unconditionally closes ALL `n = 16` cases of `s = 4` (`S4_Tdisc`, `IsOneTough (G - z)`,
and `S4_E1_6Cells`) in one stroke!

Proof (two short cases):
1. **Closed-neighborhood dominance** (`∃ a ∈ N(z), N(z) ⊆ N[a]`):
   Start `DeadLeafPlus2` (`s = 4`) at the star `T0 = starAt G a`. Then `z ∈ deadLeafFinset T0`,
   giving `deadLeafPsi 4 ∅ T0 ≥ G.degree a ≥ 4`; running `deadLeaf_step_plus2` to a spanning
   tree `Tfin` gives `3 * |L(Tfin)| - 16 ≥ 4 + 2 = 6`, so `|L(Tfin)| ≥ 8`.
2. **Isolated neighbor in `N(z)`** (`∃ a ∈ N(z), ∀ w ∈ N(z), w ≠ a → ¬ G.Adj a w`):
   Contract the edge `z ~ a` to a connected `15`-vertex graph `H = G / za` on `{v // v ≠ z}`
   with `δ(H) ≥ 4` and `Ls H ≤ Ls G` (uncontracting any spanning tree of `H` along `z ~ a`
   never decreases the leaf count). By `TheoremA_S4_N15_Final.s4_n15_twoConn_oneTough_ls_ge_8`,
   `8 ≤ Ls H ≤ Ls G`.

0 sorry, 0 custom axioms, no `native_decide`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Part 1 — Case 1: `∃ a ∈ N(z)` with `N(z) ⊆ N[a]` (dead-leaf star at `a`) -/

private lemma deadLeaf_ls_ge_8_of_delZ_deadLeaf_n16 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (z a : V)
    (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hza : G.Adj z a) (hNsub : ∀ w : V, G.Adj z w → w = a ∨ G.Adj a w)
    (hn16 : Fintype.card V = 16) : (8 : ℝ) ≤ Ls G := by
  classical
  have haz : a ≠ z := (G.ne_of_adj hza).symm
  have hda4 : 4 ≤ G.degree a := hrest a haz
  let Tbase : Subgraph G :=
    { verts := {a}, Adj := fun _ _ => False,
      adj_sub := fun h => False.elim h, edge_vert := fun h => False.elim h,
      symm := ⟨fun _ _ h => False.elim h⟩ }
  have hTbase : IsTree Tbase.coe := by
    haveI : Nonempty Tbase.verts := ⟨⟨a, rfl⟩⟩
    refine ⟨SimpleGraph.Connected.mk fun u v => ?_, fun _ p hp => ?_⟩
    · have hu : u = ⟨a, rfl⟩ := Subtype.ext u.2
      have hv : v = ⟨a, rfl⟩ := Subtype.ext v.2
      rw [hu, hv]
    · cases p with
      | nil => exact hp.ne_nil rfl
      | cons hadj _ => exact False.elim hadj
  let S0 := G.neighborFinset a
  have hS0_disj : ∀ w ∈ S0, w ∉ Tbase.verts := fun w hw hmem =>
    G.loopless.irrefl a ((G.mem_neighborFinset a w).mp hw |> fun h => hmem ▸ h)
  have hS0_adj : ∀ w ∈ S0, G.Adj a w := fun w hw => (G.mem_neighborFinset a w).mp hw
  let T0 := addStarSub Tbase a rfl S0 hS0_adj
  have hT0 : IsTree T0.coe := isTree_addStarSub G Tbase hTbase a rfl S0 hS0_disj hS0_adj
  have hz_S0 : z ∈ S0 := (G.mem_neighborFinset a z).mpr hza.symm
  have hz_in0 : z ∈ T0.verts := Or.inr hz_S0
  have hdeg0_a : T0.degree a = G.degree a := by
    have hc := addStarSub_degree_center G Tbase a rfl S0 hS0_disj hS0_adj
    have h0 : Tbase.degree a = 0 := by
      change Fintype.card (Tbase.neighborSet a) = 0
      rw [Fintype.card_eq_zero_iff]; exact ⟨fun ⟨_, h⟩ => False.elim h⟩
    have hS0c : S0.card = G.degree a := G.card_neighborFinset_eq_degree a
    have hc' : T0.degree a = Tbase.degree a + S0.card := by convert hc
    rw [hc', h0, hS0c, zero_add]
  have hV0 : T0.verts.toFinset.card = G.degree a + 1 := by
    have hT0eq : T0.verts.toFinset = insert a S0 := by ext u; simp [T0, addStarSub, Tbase]
    have ha_not : a ∉ S0 := fun h => G.loopless.irrefl a ((G.mem_neighborFinset a a).mp h)
    rw [hT0eq, Finset.card_insert_of_notMem ha_not, G.card_neighborFinset_eq_degree]
  have hL0_eq : leafFinset T0 = S0 := by
    ext v; simp only [leafFinset, Finset.mem_filter, Set.mem_toFinset]
    constructor
    · rintro ⟨hv | hv, hdeg_v⟩
      · have hva : v = a := hv; rw [hva] at hdeg_v
        change T0.degree a = 1 at hdeg_v; omega
      · exact hv
    · intro hv; exact ⟨Or.inr hv, addStarSub_degree_new G Tbase a rfl S0 hS0_disj hS0_adj hv⟩
  have hL0 : (leafFinset T0).card = G.degree a := by
    rw [hL0_eq, G.card_neighborFinset_eq_degree]
  by_cases hbig : 8 ≤ G.degree a
  · have hle : (8 : ℝ) ≤ ((leafFinset T0).card : ℝ) := by rw [hL0]; exact_mod_cast hbig
    exact hle.trans (ls_ge_leaves_of_subtree G hG T0 hT0)
  · have hT0_notsp : ¬ T0.IsSpanning := by
      intro hsp
      have heq : T0.verts.toFinset = Finset.univ := by ext u; simp [hsp u]
      have hVc : T0.verts.toFinset.card = Fintype.card V := by rw [heq, Finset.card_univ]
      omega
    have hz_dead : z ∈ deadLeafFinset T0 := by
      rw [deadLeafFinset, Finset.mem_filter]
      refine ⟨hL0_eq.symm ▸ hz_S0, fun w hzw => ?_⟩
      rcases hNsub w hzw with rfl | haw
      · exact Or.inl rfl
      · exact Or.inr ((G.mem_neighborFinset a w).mpr haw)
    have hD0_ge1 : 1 ≤ (deadLeafFinset T0).card := Finset.card_pos.mpr ⟨z, hz_dead⟩
    have hPsi0 : (4 : ℤ) ≤ deadLeafPsi 4 ∅ T0 := by
      unfold deadLeafPsi
      simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
      have hV0Z : (T0.verts.toFinset.card : ℤ) = (G.degree a : ℤ) + 1 := by exact_mod_cast hV0
      have hL0Z : ((leafFinset T0).card : ℤ) = (G.degree a : ℤ) := by exact_mod_cast hL0
      have hD0Z : (1 : ℤ) ≤ ((deadLeafFinset T0).card : ℤ) := by exact_mod_cast hD0_ge1
      have hdaZ : (4 : ℤ) ≤ (G.degree a : ℤ) := by exact_mod_cast hda4
      change (4 : ℤ) ≤ (2 * (4 : ℤ) - 6) * ((leafFinset T0).card : ℤ) + ((deadLeafFinset T0).card : ℤ) - ((4 : ℤ) - 3) * (T0.verts.toFinset.card : ℤ)
      linarith
    have hmin_of_sub : ∀ T : Subgraph G, T0.verts ⊆ T.verts →
        ∀ v : V, v ∉ T.verts → 4 ≤ G.degree v := fun T hsub v hv =>
      hrest v (fun h => hv (hsub (h ▸ hz_in0)))
    have hrun : ∀ (k : ℕ) (T : Subgraph G), IsTree T.coe → T0.verts ⊆ T.verts →
        2 ≤ T.verts.toFinset.card → ¬ T.IsSpanning →
        Fintype.card V - T.verts.toFinset.card ≤ k →
        ∃ Tfin : Subgraph G, Tfin.IsSpanning ∧ IsTree Tfin.coe ∧
          deadLeafPsi 4 ∅ T + 2 ≤ deadLeafPsi 4 ∅ Tfin := by
      intro k
      induction k with
      | zero =>
        intro T _ _ _ hnotsp hk
        exfalso; apply hnotsp; intro w; by_contra hw
        have hss : T.verts.toFinset ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h =>
            hw (Set.mem_toFinset.mp (h ▸ Finset.mem_univ w))⟩
        have hlt : T.verts.toFinset.card < Fintype.card V := by simpa using Finset.card_lt_card hss
        omega
      | succ k ih =>
        intro T hT hsub hcard2 hnotsp hk
        obtain ⟨T', hT', hsub', _, hgt, hpsi⟩ :=
          deadLeaf_step_plus2 G hG (s := 4) (by omega) T (hmin_of_sub T hsub) hT hcard2 hnotsp
        by_cases hsp' : T'.IsSpanning
        · rw [if_pos hsp'] at hpsi; exact ⟨T', hsp', hT', hpsi⟩
        · rw [if_neg hsp', add_zero] at hpsi
          obtain ⟨Tfin, hspfin, hTfin, hpsifin⟩ :=
            ih T' hT' (hsub.trans hsub') (by omega) hsp' (by omega)
          exact ⟨Tfin, hspfin, hTfin, by linarith⟩
    obtain ⟨Tfin, hspfin, hTfin, hpsifin⟩ :=
      hrun (Fintype.card V) T0 hT0 (Set.Subset.refl _) (by omega) hT0_notsp (Nat.sub_le _ _)
    have hVfin : Tfin.verts.toFinset.card = 16 := by
      have : Tfin.verts.toFinset = Finset.univ := by ext u; simp [hspfin u]
      rw [this, Finset.card_univ, hn16]
    have hDfin : deadLeafFinset Tfin = leafFinset Tfin := by
      ext u; simp only [deadLeafFinset, Finset.mem_filter, and_iff_left_iff_imp]
      intro _ w _; exact hspfin w
    have htot : (6 : ℤ) ≤ deadLeafPsi 4 ∅ Tfin := by linarith
    unfold deadLeafPsi at htot
    simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at htot
    rw [hDfin, hVfin] at htot
    have hL8 : 8 ≤ (leafFinset Tfin).card := by omega
    exact (show (8 : ℝ) ≤ ((leafFinset Tfin).card : ℝ) by exact_mod_cast hL8).trans
      (ls_ge_leaves_of_subtree G hG Tfin hTfin)

/-! ## Part 2 — Edge contraction `G / za` and `Ls (G / za) ≤ Ls G` -/

/-- Contract edge `z ~ a` onto `a` inside `W = {v : V // v ≠ z}`. -/
def contractZA (G : SimpleGraph V) (z a : V) : SimpleGraph {v : V // v ≠ z} where
  Adj u v := G.Adj u.1 v.1 ∨
    (u.1 = a ∧ G.Adj z v.1 ∧ v.1 ≠ a) ∨
    (v.1 = a ∧ G.Adj z u.1 ∧ u.1 ≠ a)
  symm := ⟨fun u v h => by
    rcases h with h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)⟩
  loopless := ⟨fun u h => by
    rcases h with h | ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
    · exact G.loopless.irrefl u.1 h
    · exact h3 h1
    · exact h3 h1⟩

omit [Fintype V] in
private lemma contractZA_connected (G : SimpleGraph V) (hG : G.Connected)
    (z a : V) (hza : G.Adj z a) : (contractZA G z a).Connected := by
  have haz : a ≠ z := (G.ne_of_adj hza).symm
  let H := contractZA G z a
  haveI : Nonempty {v : V // v ≠ z} := ⟨⟨a, haz⟩⟩
  let φ : V → {v : V // v ≠ z} := fun v => if hv : v = z then ⟨a, haz⟩ else ⟨v, hv⟩
  have hstep : ∀ x y : V, G.Adj x y → H.Reachable (φ x) (φ y) := by
    intro x y hxy
    by_cases hxz : x = z
    · subst hxz
      have hyz : y ≠ x := (G.ne_of_adj hxy).symm
      dsimp only [φ]; rw [dif_pos rfl, dif_neg hyz]
      by_cases hya : y = a
      · subst hya; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨rfl, hxy, hya⟩))
    · by_cases hyz : y = z
      · subst hyz
        dsimp only [φ]; rw [dif_neg hxz, dif_pos rfl]
        by_cases hxa : x = a
        · subst hxa; exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable (Or.inr (Or.inr ⟨rfl, hxy.symm, hxa⟩))
      · dsimp only [φ]; rw [dif_neg hxz, dif_neg hyz]
        exact SimpleGraph.Adj.reachable (Or.inl hxy)
  have hwalk : ∀ {x y : V} (p : G.Walk x y), H.Reachable (φ x) (φ y) := by
    intro x y p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (hstep _ _ hadj).trans ih
  refine SimpleGraph.Connected.mk fun u v => ?_
  obtain ⟨p⟩ := hG u.1 v.1
  have hr := hwalk p
  have hu : φ u.1 = u := by dsimp [φ]; rw [dif_neg u.2]
  have hv : φ v.1 = v := by dsimp [φ]; rw [dif_neg v.2]
  rwa [hu, hv] at hr

private lemma walk_split_idx {W : Type*} {H : SimpleGraph W} :
    ∀ {x y : W} (q : H.Walk x y) (k : ℕ), k ≤ q.length →
      ∃ (q1 : H.Walk x (q.getVert k)) (q2 : H.Walk (q.getVert k) y),
        q1.length = k ∧ q2.length = q.length - k ∧ q.edges = q1.edges ++ q2.edges ∧
        ∀ t : ℕ, q2.getVert t = q.getVert (k + t) := by
  intro x y q
  induction q with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; exact ⟨.nil, .nil, rfl, rfl, rfl, fun t => by simp⟩
  | @cons u w z hadj rest ihq =>
    intro k hk
    cases k with
    | zero => exact ⟨.nil, .cons hadj rest, rfl, by simp, rfl, fun t => congrArg (SimpleGraph.Walk.cons hadj rest).getVert (Nat.zero_add t).symm⟩
    | succ k' =>
      simp only [SimpleGraph.Walk.length_cons] at hk
      obtain ⟨r1, r2, hr1, hr2, hedges, hget⟩ := ihq k' (by omega)
      refine ⟨.cons hadj r1, r2, by simp [hr1], by simp [hr2], by simp [hedges], fun t => ?_⟩
      rw [show k' + 1 + t = (k' + t) + 1 by omega]
      exact hget t

private lemma mem_edges_exists_adj {W : Type*} {H : SimpleGraph W} :
    ∀ {u v : W} (p : H.Walk u v) {e : Sym2 W}, e ∈ p.edges → ∃ x y, H.Adj x y ∧ e = s(x, y)
  | _, _, .nil, _, h => absurd h (List.not_mem_nil)
  | _, _, .cons hadj rest, e, h => by
    rcases List.mem_cons.mp h with rfl | hrest
    · exact ⟨_, _, hadj, rfl⟩
    · exact mem_edges_exists_adj rest hrest

private lemma no_nonempty_closed_trail_of_isAcyclic {W : Type*} {H : SimpleGraph W}
    (hAcyc : H.IsAcyclic) :
    ∀ (n : ℕ) {v : W} (p : H.Walk v v), p.length = n → p ≠ .nil → p.edges.Nodup → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v p hlen hne hnod
    by_cases htail : p.support.tail.Nodup
    · exact hAcyc p ⟨⟨⟨hnod⟩, hne⟩, htail⟩
    · rw [List.nodup_iff_injective_get] at htail
      have hex : ∃ i j : Fin p.support.tail.length, p.support.tail.get i = p.support.tail.get j ∧ i ≠ j := by
        by_contra h; push Not at h; exact htail (fun i j heq => h i j heq)
      obtain ⟨i, j, hij_eq, hij_ne⟩ := hex
      have hlen_tail : p.support.tail.length = p.length := by
        rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
      have hget : ∀ k : Fin p.support.tail.length,
          p.support.tail.get k = p.getVert (k.1 + 1) := by
        intro k
        rw [SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]
        simp only [List.get_eq_getElem, List.getElem_tail]
      let a : ℕ := min i.1 j.1 + 1
      let b : ℕ := max i.1 j.1 + 1
      have ha_pos : 0 < a := by dsimp [a]; omega
      have hab_lt : a < b := by
        have : i.1 ≠ j.1 := fun h => hij_ne (Fin.ext h)
        dsimp [a, b]; omega
      have hb_le : b ≤ p.length := by
        have hi := i.2; have hj := j.2; dsimp [b]; omega
      have hab_eq : p.getVert a = p.getVert b := by
        have hi' := hget i; have hj' := hget j
        dsimp [a, b]
        by_cases hle : i.1 ≤ j.1
        · rw [min_eq_left hle, max_eq_right hle, ← hi', ← hj']; exact hij_eq
        · rw [min_eq_right (by omega), max_eq_left (by omega), ← hi', ← hj']; exact hij_eq.symm
      obtain ⟨q1, q2, hq1_len, hq2_len, hq12_edges, hget_q2⟩ := walk_split_idx p a (by omega)
      obtain ⟨r1, r2, hr1_len, hr2_len, hr12_edges, _⟩ := walk_split_idx q2 (b - a) (by omega)
      have hmid_eq : q2.getVert (b - a) = p.getVert a := by
        rw [hget_q2 (b - a), show a + (b - a) = b by omega, hab_eq.symm]
      let r1' : H.Walk (p.getVert a) (p.getVert a) := r1.copy rfl hmid_eq
      have hr1'_len : r1'.length = b - a := by simp [r1', hr1_len]
      have hr1'_ne : r1' ≠ .nil := fun h => by
        have : r1'.length = 0 := by rw [h]; rfl
        omega
      have hr1'_nodup : r1'.edges.Nodup := by
        have h1 : p.edges = q1.edges ++ (r1.edges ++ r2.edges) := by rw [hq12_edges, hr12_edges]
        rw [h1] at hnod
        have h2 : (r1.edges ++ r2.edges).Nodup := (List.nodup_append.mp hnod).2.1
        have h3 : r1.edges.Nodup := (List.nodup_append.mp h2).1
        simpa [r1'] using h3
      exact ih (b - a) (by omega) r1' hr1'_len hr1'_ne hr1'_nodup

set_option maxHeartbeats 1600000 in
/-- Uncontracting a spanning tree of `contractZA G z a` yields a spanning tree of `G` with
at least as many leaves, hence `Ls (contractZA G z a) ≤ Ls G` whenever `0 < Ls (contractZA G z a)`. -/
private lemma ls_contractZA_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (z a : V) (hza : G.Adj z a)
    (hH_pos : (0 : ℝ) < Ls (contractZA G z a)) :
    Ls (contractZA G z a) ≤ Ls G := by
  classical
  have haz : a ≠ z := (G.ne_of_adj hza).symm
  let W := {v : V // v ≠ z}
  let H := contractZA G z a
  let a' : W := ⟨a, haz⟩
  let φ : V → W := fun v => if hv : v = z then a' else ⟨v, hv⟩
  -- Nonempty set of spanning trees of `H` (since `0 < Ls H`).
  let ST := { T : Subgraph H | T.IsSpanning ∧ IsTree T.coe }
  have hST_ne : ST.Nonempty := by
    by_contra hempty
    have heq : ST = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
    have h0 : Ls H = 0 := by unfold Ls; change sSup ((fun T : Subgraph H => _) '' ST) = 0; rw [heq, Set.image_empty, Real.sSup_empty]
    linarith
  change sSup ((fun T : Subgraph H => ((T.verts.toFinset.filter (fun v => T.degree v = 1)).card : ℝ)) '' ST) ≤ Ls G
  refine csSup_le (hST_ne.image _) ?_
  rintro x ⟨TH, ⟨hTH_span, hTH_tree⟩, rfl⟩
  dsimp only
  -- Define uncontracted spanning subgraph `TG` of `G`.
  let TG : Subgraph G := {
    verts := Set.univ
    Adj := fun u v =>
      (u = z ∧ v = a) ∨ (u = a ∧ v = z) ∨
      (∃ (hu : u ≠ z) (hv : v ≠ z), TH.Adj ⟨u, hu⟩ ⟨v, hv⟩ ∧ G.Adj u v) ∨
      (u = z ∧ ∃ (hv : v ≠ z), TH.Adj a' ⟨v, hv⟩ ∧ ¬ G.Adj a v) ∨
      (v = z ∧ ∃ (hu : u ≠ z), TH.Adj ⟨u, hu⟩ a' ∧ ¬ G.Adj u a)
    adj_sub := by
      intro u v h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu, hv, _, hG⟩ | ⟨rfl, hv, hTH, hna⟩ | ⟨rfl, hu, hTH, hna⟩
      · exact hza
      · exact hza.symm
      · exact hG
      · rcases TH.adj_sub hTH with hG | ⟨_, hzv, _⟩ | ⟨_, _, h3⟩
        · exact absurd hG hna
        · exact hzv
        · exact absurd rfl h3
      · rcases TH.adj_sub hTH with hG | ⟨_, _, h3⟩ | ⟨_, hzu, _⟩
        · exact absurd hG hna
        · exact absurd rfl h3
        · exact hzu.symm
    edge_vert := fun _ => Set.mem_univ _
    symm := ⟨fun u v h => by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu, hv, hTH, hG⟩ | ⟨rfl, hv, hTH, hna⟩ | ⟨rfl, hu, hTH, hna⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hv, hu, TH.adj_symm hTH, hG.symm⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hv, TH.adj_symm hTH, fun h => hna h.symm⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hu, TH.adj_symm hTH, fun h => hna h.symm⟩)))⟩
  }
  have hTG_span : TG.IsSpanning := fun _ => Set.mem_univ _
  -- Step A: `TG.coe` is connected.
  have hTG_conn : TG.coe.Connected := by
    haveI : Nonempty TG.verts := ⟨⟨z, Set.mem_univ z⟩⟩
    have hza_TG : TG.coe.Adj ⟨z, Set.mem_univ z⟩ ⟨a, Set.mem_univ a⟩ := Or.inl ⟨rfl, rfl⟩
    have hstep_TH : ∀ u v : W, TH.Adj u v →
        TG.coe.Reachable ⟨u.1, Set.mem_univ _⟩ ⟨v.1, Set.mem_univ _⟩ := by
      intro u v hTH
      by_cases hG : G.Adj u.1 v.1
      · exact SimpleGraph.Adj.reachable (Or.inr (Or.inr (Or.inl ⟨u.2, v.2, hTH, hG⟩)))
      · rcases TH.adj_sub hTH with hG' | ⟨hua, hzv, hva⟩ | ⟨hva, hzu, hua⟩
        · exact absurd hG' hG
        · have hu_eq : u = a' := Subtype.ext hua
          have hzv_TG : TG.coe.Adj ⟨z, Set.mem_univ _⟩ ⟨v.1, Set.mem_univ _⟩ :=
            Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, v.2, hu_eq ▸ hTH, fun h => hG (hua ▸ h)⟩)))
          have h1 : TG.coe.Reachable ⟨u.1, Set.mem_univ _⟩ ⟨z, Set.mem_univ _⟩ := by
            rw [show (⟨u.1, Set.mem_univ _⟩ : TG.verts) = ⟨a, Set.mem_univ _⟩ from Subtype.ext hua]
            exact SimpleGraph.Adj.reachable hza_TG.symm
          exact h1.trans (SimpleGraph.Adj.reachable hzv_TG)
        · have hv_eq : v = a' := Subtype.ext hva
          have huz_TG : TG.coe.Adj ⟨u.1, Set.mem_univ _⟩ ⟨z, Set.mem_univ _⟩ :=
            Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, u.2, hv_eq ▸ hTH, fun h => hG (hva ▸ h)⟩)))
          have h2 : TG.coe.Reachable ⟨z, Set.mem_univ _⟩ ⟨v.1, Set.mem_univ _⟩ := by
            rw [show (⟨v.1, Set.mem_univ _⟩ : TG.verts) = ⟨a, Set.mem_univ _⟩ from Subtype.ext hva]
            exact SimpleGraph.Adj.reachable hza_TG
          exact (SimpleGraph.Adj.reachable huz_TG).trans h2
    have hwalk_TH : ∀ {u v : TH.verts} (p : TH.coe.Walk u v),
        TG.coe.Reachable ⟨u.1.1, Set.mem_univ _⟩ ⟨v.1.1, Set.mem_univ _⟩ := by
      intro u v p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons hadj _ ih => exact (hstep_TH _ _ hadj).trans ih
    have hreach_to_a : ∀ x : TG.verts, TG.coe.Reachable x ⟨a, Set.mem_univ _⟩ := by
      rintro ⟨x, _⟩
      by_cases hxz : x = z
      · subst hxz; exact SimpleGraph.Adj.reachable hza_TG
      · obtain ⟨p⟩ := hTH_tree.connected ⟨⟨x, hxz⟩, hTH_span _⟩ ⟨a', hTH_span _⟩
        exact hwalk_TH p
    exact SimpleGraph.Connected.mk fun x y => (hreach_to_a x).trans (hreach_to_a y).symm
  -- Step B: `TG.coe` is acyclic (contract walks along `z ~ a` to `TH.coe`!).
  have hTG_acyc : TG.coe.IsAcyclic := by
    let ψ : TG.verts → TH.verts := fun v => ⟨φ v.1, hTH_span _⟩
    -- Every edge of `TG.coe` either is `s(z, a)` or maps to an edge of `TH.coe`!
    have hedge_map : ∀ {u v : TG.verts}, TG.coe.Adj u v →
        (ψ u = ψ v ∧ ((u.1 = z ∧ v.1 = a) ∨ (u.1 = a ∧ v.1 = z))) ∨
        TH.coe.Adj (ψ u) (ψ v) := by
      intro u v h
      rcases h with ⟨huz, hva⟩ | ⟨hua, hvz⟩ | ⟨hu, hv, hTH, _⟩ | ⟨huz, hv, hTH, _⟩ | ⟨hvz, hu, hTH, _⟩
      · left; refine ⟨Subtype.ext ?_, Or.inl ⟨huz, hva⟩⟩
        dsimp [ψ, φ]; rw [dif_pos huz, dif_neg (hva ▸ haz)]; exact Subtype.ext hva.symm
      · left; refine ⟨Subtype.ext ?_, Or.inr ⟨hua, hvz⟩⟩
        dsimp [ψ, φ]; rw [dif_neg (hua ▸ haz), dif_pos hvz]; exact Subtype.ext hua
      · right
        have h1 : ψ u = ⟨⟨u.1, hu⟩, hTH_span _⟩ := Subtype.ext (by dsimp [ψ, φ]; rw [dif_neg hu])
        have h2 : ψ v = ⟨⟨v.1, hv⟩, hTH_span _⟩ := Subtype.ext (by dsimp [ψ, φ]; rw [dif_neg hv])
        rw [h1, h2]; exact hTH
      · right
        have h1 : ψ u = ⟨a', hTH_span _⟩ := Subtype.ext (by dsimp [ψ, φ]; rw [dif_pos huz])
        have h2 : ψ v = ⟨⟨v.1, hv⟩, hTH_span _⟩ := Subtype.ext (by dsimp [ψ, φ]; rw [dif_neg hv])
        rw [h1, h2]; exact hTH
      · right
        have h1 : ψ u = ⟨⟨u.1, hu⟩, hTH_span _⟩ := Subtype.ext (by dsimp [ψ, φ]; rw [dif_neg hu])
        have h2 : ψ v = ⟨a', hTH_span _⟩ := Subtype.ext (by dsimp [ψ, φ]; rw [dif_pos hvz])
        rw [h1, h2]; exact hTH
    -- Map any walk `p` in `TG.coe` to a walk `q` in `TH.coe` whose edges are the non-`za` edges mapped by `ψ`.
    have hmap_walk : ∀ {u v : TG.verts} (p : TG.coe.Walk u v),
        ∃ q : TH.coe.Walk (ψ u) (ψ v),
          q.edges = (p.edges.filter (fun e => e ≠ s(⟨z, Set.mem_univ _⟩, ⟨a, Set.mem_univ _⟩))).map (Sym2.map ψ) := by
      intro u v p
      induction p with
      | nil => exact ⟨.nil, rfl⟩
      | @cons x y w hadj rest ih =>
        obtain ⟨q', hq'⟩ := ih
        rcases hedge_map hadj with ⟨heq, hza_xy⟩ | hTH_xy
        · refine ⟨q'.copy heq.symm rfl, ?_⟩
          simp only [SimpleGraph.Walk.edges_copy, hq', SimpleGraph.Walk.edges_cons, List.filter_cons]
          have hseq : s(x, y) = s(⟨z, Set.mem_univ _⟩, ⟨a, Set.mem_univ _⟩) := by
            rcases hza_xy with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · congr 1 <;> exact Subtype.ext (by assumption)
            · rw [Sym2.eq_swap]; congr 1 <;> exact Subtype.ext (by assumption)
          simp [hseq]
        · refine ⟨.cons hTH_xy q', ?_⟩
          simp only [SimpleGraph.Walk.edges_cons, List.filter_cons, hq']
          have hne_za : s(x, y) ≠ s(⟨z, Set.mem_univ _⟩, ⟨a, Set.mem_univ _⟩) := by
            intro hseq
            have : ψ x = ψ y := by
              rw [Sym2.eq_iff] at hseq
              rcases hseq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                exact Subtype.ext (by dsimp [ψ, φ, a']; simp [haz])
            exact TH.coe.loopless.irrefl (ψ x) (this ▸ hTH_xy)
          simp [hne_za]
    -- Key: `Sym2.map ψ` is injective on `TG.coe` edges ≠ `s(z, a)`!
    have hψ_edge_inj : ∀ {e1 e2 : Sym2 TG.verts},
        (∃ x y, TG.coe.Adj x y ∧ e1 = s(x, y)) →
        (∃ x y, TG.coe.Adj x y ∧ e2 = s(x, y)) →
        e1 ≠ s(⟨z, Set.mem_univ _⟩, ⟨a, Set.mem_univ _⟩) →
        e2 ≠ s(⟨z, Set.mem_univ _⟩, ⟨a, Set.mem_univ _⟩) →
        Sym2.map ψ e1 = Sym2.map ψ e2 → e1 = e2 := by
      -- For any `x ~ y` in `TG` with `s(x,y) ≠ s(z,a)`, `e` is uniquely determined by `Sym2.map ψ e`:
      -- if neither endpoint maps to `a'`, both endpoints are determined; if one maps to `a'` and the other is `w ≠ a, z`,
      -- then `x` or `y` is `a` iff `G.Adj a w` and is `z` iff `¬ G.Adj a w`!
      have huniq : ∀ {u1 v1 u2 v2 : TG.verts}, TG.coe.Adj u1 v1 → TG.coe.Adj u2 v2 →
          s(u1, v1) ≠ s(⟨z, Set.mem_univ _⟩, ⟨a, Set.mem_univ _⟩) →
          s(u2, v2) ≠ s(⟨z, Set.mem_univ _⟩, ⟨a, Set.mem_univ _⟩) →
          ψ u1 = ψ u2 → ψ v1 = ψ v2 → u1 = u2 ∧ v1 = v2 := by
        have hside : ∀ {x1 y1 x2 y2 : TG.verts}, TG.coe.Adj x1 y1 → TG.coe.Adj x2 y2 →
            s(x1, y1) ≠ s(⟨z, Set.mem_univ _⟩, ⟨a, Set.mem_univ _⟩) →
            s(x2, y2) ≠ s(⟨z, Set.mem_univ _⟩, ⟨a, Set.mem_univ _⟩) →
            ψ x1 = ψ x2 → ψ y1 = ψ y2 → x1 = x2 := by
          intro x1 y1 x2 y2 h1 h2 hne1 hne2 hx hy
          have hφx : φ x1.1 = φ x2.1 := congrArg Subtype.val hx
          have hφy : φ y1.1 = φ y2.1 := congrArg Subtype.val hy
          by_cases hx1z : x1.1 = z
          · by_cases hx2z : x2.1 = z
            · exact Subtype.ext (hx1z.trans hx2z.symm)
            · exfalso
              have hx2a : x2.1 = a := by
                dsimp [φ] at hφx; rw [dif_pos hx1z, dif_neg hx2z] at hφx
                exact (congrArg Subtype.val hφx).symm
              -- `y1` cannot be `a` or `z`, and `y2` cannot be `z` or `a`, so `y1 = y2`!
              have hy1a : y1.1 ≠ a := fun h => hne1 (by congr 1 <;> exact Subtype.ext (by assumption))
              have hy1z : y1.1 ≠ z := fun h => TG.coe.loopless.irrefl x1 (by convert h1; exact Subtype.ext (hx1z.trans h.symm))
              have hy2z : y2.1 ≠ z := fun h => hne2 (by rw [Sym2.eq_swap]; congr 1 <;> exact Subtype.ext (by assumption))
              have hy2a : y2.1 ≠ a := fun h => TG.coe.loopless.irrefl x2 (by convert h2; exact Subtype.ext (hx2a.trans h.symm))
              have hy_eq : y1.1 = y2.1 := by
                dsimp [φ] at hφy; rw [dif_neg hy1z, dif_neg hy2z] at hφy
                exact congrArg (Subtype.val : W → V) hφy
              -- From `h1` with `x1 = z, y1 ≠ a`, we get `¬ G.Adj a y1.1`!
              have hna : ¬ G.Adj a y1.1 := by
                rcases h1 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨hu, _, _, _⟩ | ⟨_, _, _, hna⟩ | ⟨h, _, _, _⟩
                · exact absurd h hy1a
                · exact absurd (hx1z.symm.trans h) haz.symm
                · exact absurd hx1z hu
                · exact hna
                · exact absurd h hy1z
              -- From `h2` with `x2 = a, y2 ≠ z`, we get `G.Adj a y2.1`!
              have hadj : G.Adj a y2.1 := by
                rcases h2 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, _, hG⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩
                · exact absurd (hx2a.symm.trans h) haz
                · exact absurd h hy2z
                · exact hx2a ▸ hG
                · exact absurd (hx2a.symm.trans h) haz
                · exact absurd h hy2z
              exact hna (hy_eq ▸ hadj)
          · by_cases hx2z : x2.1 = z
            · exfalso
              have hx1a : x1.1 = a := by
                dsimp [φ] at hφx; rw [dif_neg hx1z, dif_pos hx2z] at hφx
                exact congrArg (Subtype.val : W → V) hφx
              have hy2a : y2.1 ≠ a := fun h => hne2 (by congr 1 <;> exact Subtype.ext (by assumption))
              have hy2z : y2.1 ≠ z := fun h => TG.coe.loopless.irrefl x2 (by convert h2; exact Subtype.ext (hx2z.trans h.symm))
              have hy1z : y1.1 ≠ z := fun h => hne1 (by rw [Sym2.eq_swap]; congr 1 <;> exact Subtype.ext (by assumption))
              have hy_eq : y1.1 = y2.1 := by
                dsimp [φ] at hφy; rw [dif_neg hy1z, dif_neg hy2z] at hφy
                exact congrArg (Subtype.val : W → V) hφy
              have hna : ¬ G.Adj a y2.1 := by
                rcases h2 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨hu, _, _, _⟩ | ⟨_, _, _, hna⟩ | ⟨h, _, _, _⟩
                · exact absurd h hy2a
                · exact absurd (hx2z.symm.trans h) haz.symm
                · exact absurd hx2z hu
                · exact hna
                · exact absurd h hy2z
              have hadj : G.Adj a y1.1 := by
                rcases h1 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, _, hG⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩
                · exact absurd (hx1a.symm.trans h) haz
                · exact absurd h hy1z
                · exact hx1a ▸ hG
                · exact absurd (hx1a.symm.trans h) haz
                · exact absurd h hy1z
              exact hna (hy_eq.symm ▸ hadj)
            · dsimp [φ] at hφx; rw [dif_neg hx1z, dif_neg hx2z] at hφx
              exact Subtype.ext (congrArg (Subtype.val : W → V) hφx)
        intro u1 v1 u2 v2 h1 h2 hne1 hne2 hu hv
        exact ⟨hside h1 h2 hne1 hne2 hu hv,
          hside h1.symm h2.symm (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap]) hv hu⟩
      rintro e1 e2 ⟨x1, y1, h1, rfl⟩ ⟨x2, y2, h2, rfl⟩ hne1 hne2 hmap
      simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
      rcases hmap with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · obtain ⟨rfl, rfl⟩ := huniq h1 h2 hne1 hne2 h1' h2'; rfl
      · obtain ⟨rfl, rfl⟩ := huniq h1 h2.symm hne1 (by rwa [Sym2.eq_swap]) h1' h2'
        exact Sym2.eq_swap
    intro v p hp
    obtain ⟨q, hq_edges⟩ := hmap_walk p
    have hq_nodup : q.edges.Nodup := by
      rw [hq_edges]
      refine List.Nodup.map_on ?_ (hp.edges_nodup.filter _)
      intro e1 he1 e2 he2 hmap
      rw [List.mem_filter] at he1 he2
      have h1 : ∃ x y, TG.coe.Adj x y ∧ e1 = s(x, y) := mem_edges_exists_adj p he1.1
      have h2 : ∃ x y, TG.coe.Adj x y ∧ e2 = s(x, y) := mem_edges_exists_adj p he2.1
      exact hψ_edge_inj h1 h2 (by simpa using he1.2) (by simpa using he2.2) hmap
    have hq_ne : q ≠ .nil := by
      intro hnil
      have hlen0 : q.edges.length = 0 := by rw [hnil]; rfl
      rw [hq_edges, List.length_map] at hlen0
      have hfil_empty : p.edges.filter (fun e => e ≠ s(⟨z, Set.mem_univ _⟩, ⟨a, Set.mem_univ _⟩)) = [] :=
        List.eq_nil_of_length_eq_zero hlen0
      have hall_za : ∀ e ∈ p.edges, e = s(⟨z, Set.mem_univ _⟩, ⟨a, Set.mem_univ _⟩) := by
        intro e he
        by_contra hne
        have : e ∈ p.edges.filter (fun e => e ≠ s(⟨z, Set.mem_univ _⟩, ⟨a, Set.mem_univ _⟩)) :=
          List.mem_filter.mpr ⟨he, by simpa using hne⟩
        rw [hfil_empty] at this; exact List.not_mem_nil this
      -- Since `p.edges.Nodup` and every edge equals `s(z, a)`, `p.edges.length ≤ 1`, contradicting `3 ≤ p.length`!
      have hle1 : p.edges.length ≤ 1 := by
        cases hpe : p.edges with
        | nil => simp
        | cons e1 tl =>
          cases tl with
          | nil => simp
          | cons e2 tl2 =>
            exfalso
            have hn := hp.edges_nodup; rw [hpe] at hn
            have he1 : e1 = s(⟨z, Set.mem_univ _⟩, ⟨a, Set.mem_univ _⟩) := hall_za e1 (by rw [hpe]; simp)
            have he2 : e2 = s(⟨z, Set.mem_univ _⟩, ⟨a, Set.mem_univ _⟩) := hall_za e2 (by rw [hpe]; simp)
            exact (List.nodup_cons.mp hn).1 (by rw [he1, ← he2]; simp)
      have h3 := hp.three_le_length
      rw [SimpleGraph.Walk.length_edges] at hle1
      omega
    exact no_nonempty_closed_trail_of_isAcyclic hTH_tree.isAcyclic q.length q rfl hq_ne hq_nodup
  -- Step C: Compare leaf counts `(leaves TH).card ≤ (leaves TG).card`.
  have hTG_tree : IsTree TG.coe := ⟨hTG_conn, hTG_acyc⟩
  -- For any `v ≠ a, v ≠ z`, `TG.degree v = TH.degree ⟨v, hv⟩`.
  have hdeg_other : ∀ (v : V) (hvz : v ≠ z) (hva : v ≠ a),
      TG.degree v = TH.degree ⟨v, hvz⟩ := by
    intro v hvz hva
    change Fintype.card (TG.neighborSet v) = Fintype.card (TH.neighborSet ⟨v, hvz⟩)
    rw [← Set.toFinset_card, ← Set.toFinset_card]
    refine Finset.card_bij (fun w _ => φ w) ?_ ?_ ?_
    · intro w hw
      have hw' : TG.Adj v w := (Set.mem_toFinset (s := TG.neighborSet v)).mp hw
      rw [Set.mem_toFinset]
      rcases hw' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hwz, hTH, _⟩ | ⟨h, _, _, _⟩ | ⟨hwz, _, hTH, _⟩
      · exact absurd h hvz
      · exact absurd h hva
      · dsimp [φ]; rw [dif_neg hwz]; exact hTH
      · exact absurd h hvz
      · dsimp [φ]; rw [dif_pos hwz]; exact hTH
    · intro w1 hw1 w2 hw2 hφeq
      have h1 : TG.Adj v w1 := (Set.mem_toFinset (s := TG.neighborSet v)).mp hw1
      have h2 : TG.Adj v w2 := (Set.mem_toFinset (s := TG.neighborSet v)).mp hw2
      by_cases h1z : w1 = z
      · by_cases h2z : w2 = z
        · exact h1z.trans h2z.symm
        · exfalso
          dsimp [φ] at hφeq; rw [dif_pos h1z, dif_neg h2z] at hφeq
          have h2a : w2 = a := (congrArg (Subtype.val : W → V) hφeq).symm
          have hna : ¬ G.Adj v a := by
            rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _, _⟩ | ⟨h, _, _, _⟩ | ⟨_, _, _, hna⟩
            · exact absurd h hvz
            · exact absurd h hva
            · exact absurd h1z h
            · exact absurd h hvz
            · exact hna
          have hadj : G.Adj v a := by
            rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, hG⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩
            · exact absurd h hvz
            · exact absurd h hva
            · exact h2a ▸ hG
            · exact absurd h hvz
            · exact absurd h h2z
          exact hna hadj
      · by_cases h2z : w2 = z
        · exfalso
          dsimp [φ] at hφeq; rw [dif_neg h1z, dif_pos h2z] at hφeq
          have h1a : w1 = a := congrArg (Subtype.val : W → V) hφeq
          have hna : ¬ G.Adj v a := by
            rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _, _⟩ | ⟨h, _, _, _⟩ | ⟨_, _, _, hna⟩
            · exact absurd h hvz
            · exact absurd h hva
            · exact absurd h2z h
            · exact absurd h hvz
            · exact hna
          have hadj : G.Adj v a := by
            rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, hG⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩
            · exact absurd h hvz
            · exact absurd h hva
            · exact h1a ▸ hG
            · exact absurd h hvz
            · exact absurd h h1z
          exact hna hadj
        · dsimp [φ] at hφeq; rw [dif_neg h1z, dif_neg h2z] at hφeq
          exact congrArg (Subtype.val : W → V) hφeq
    · intro u hu
      have hu' : TH.Adj ⟨v, hvz⟩ u := (Set.mem_toFinset (s := TH.neighborSet ⟨v, hvz⟩)).mp hu
      by_cases hua : u = a'
      · by_cases hGa : G.Adj v a
        · refine ⟨a, Set.mem_toFinset.mpr (Or.inr (Or.inr (Or.inl ⟨hvz, haz, show TH.Adj ⟨v, hvz⟩ a' from hua ▸ hu', hGa⟩))), ?_⟩
          dsimp [φ]; rw [dif_neg haz]; exact hua.symm
        · refine ⟨z, Set.mem_toFinset.mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hvz, show TH.Adj ⟨v, hvz⟩ a' from hua ▸ hu', hGa⟩)))), ?_⟩
          dsimp [φ]; rw [dif_pos rfl]; exact hua.symm
      · have hGu : G.Adj v u.1 := by
          rcases TH.adj_sub hu' with hG | ⟨h, _, _⟩ | ⟨h, _, _⟩
          · exact hG
          · exact absurd h hva
          · exact absurd (Subtype.ext h) hua
        refine ⟨u.1, Set.mem_toFinset.mpr (Or.inr (Or.inr (Or.inl ⟨hvz, u.2, hu', hGu⟩))), ?_⟩
        dsimp [φ]; rw [dif_neg u.2]
  -- Degree sum of `a` and `z` in `TG`: `TG.degree a + TG.degree z = TH.degree a' + 2`, both `≥ 1`.
  have hdeg_az_sum : TG.degree a + TG.degree z = TH.degree a' + 2 ∧ 1 ≤ TG.degree a ∧ 1 ≤ TG.degree z := by
    have hza_in_a : z ∈ TG.neighborSet a := Or.inr (Or.inl ⟨rfl, rfl⟩)
    have haz_in_z : a ∈ TG.neighborSet z := Or.inl ⟨rfl, rfl⟩
    have hda1 : 1 ≤ TG.degree a := by
      change 1 ≤ Fintype.card (TG.neighborSet a)
      exact Fintype.card_pos_iff.mpr ⟨⟨z, hza_in_a⟩⟩
    have hdz1 : 1 ≤ TG.degree z := by
      change 1 ≤ Fintype.card (TG.neighborSet z)
      exact Fintype.card_pos_iff.mpr ⟨⟨a, haz_in_z⟩⟩
    -- Bijection between `(TG.neighborSet a \ {z}) ⊕ (TG.neighborSet z \ {a})` and `TH.neighborSet a'`.
    let Sa : Finset V := (TG.neighborSet a).toFinset.erase z
    let Sz : Finset V := (TG.neighborSet z).toFinset.erase a
    have hSa_c : Sa.card + 1 = TG.degree a := by
      have hm : z ∈ (TG.neighborSet a).toFinset := Set.mem_toFinset.mpr hza_in_a
      rw [Finset.card_erase_add_one hm, Set.toFinset_card]; rfl
    have hSz_c : Sz.card + 1 = TG.degree z := by
      have hm : a ∈ (TG.neighborSet z).toFinset := Set.mem_toFinset.mpr haz_in_z
      rw [Finset.card_erase_add_one hm, Set.toFinset_card]; rfl
    have hdisj : Disjoint Sa Sz := by
      rw [Finset.disjoint_left]
      intro w hwa hwz
      have hwa' := Finset.mem_erase.mp hwa
      have hwz' := Finset.mem_erase.mp hwz
      have ha_adj : TG.Adj a w := (Set.mem_toFinset (s := TG.neighborSet a)).mp hwa'.2
      have hz_adj : TG.Adj z w := (Set.mem_toFinset (s := TG.neighborSet z)).mp hwz'.2
      have hGaw : G.Adj a w := by
        rcases ha_adj with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, _, hG⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩
        · exact absurd h haz
        · exact absurd h hwa'.1
        · exact hG
        · exact absurd h haz
        · exact absurd h hwa'.1
      have hna : ¬ G.Adj a w := by
        rcases hz_adj with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _, _, _⟩ | ⟨_, _, _, hna⟩ | ⟨h, hu, _, _⟩
        · exact absurd h hwz'.1
        · exact absurd h haz.symm
        · exact absurd rfl h
        · exact hna
        · exact absurd rfl hu
      exact hna hGaw
    have hunion_eq : (Sa ∪ Sz).card = TH.degree a' := by
      change (Sa ∪ Sz).card = Fintype.card (TH.neighborSet a')
      rw [← Set.toFinset_card]
      refine Finset.card_bij (fun w hw => ⟨w, ?_⟩) ?_ ?_ ?_
      · intro h
        rcases Finset.mem_union.mp hw with hwa | hwz
        · exact (Finset.mem_erase.mp hwa).1 h
        · have hz_adj : TG.Adj z w := (Set.mem_toFinset (s := TG.neighborSet z)).mp (Finset.mem_erase.mp hwz).2
          exact TG.loopless.irrefl z (h ▸ hz_adj)
      · intro w hw
        rw [Set.mem_toFinset]
        rcases Finset.mem_union.mp hw with hwa | hwz
        · have h1 := Finset.mem_erase.mp hwa
          have ha_adj : TG.Adj a w := (Set.mem_toFinset (s := TG.neighborSet a)).mp h1.2
          rcases ha_adj with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, hTH, _⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩
          · exact absurd h haz
          · exact absurd h h1.1
          · exact hTH
          · exact absurd h haz
          · exact absurd h h1.1
        · have h1 := Finset.mem_erase.mp hwz
          have hz_adj : TG.Adj z w := (Set.mem_toFinset (s := TG.neighborSet z)).mp h1.2
          rcases hz_adj with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _, _, _⟩ | ⟨_, _, hTH, _⟩ | ⟨_, hu, _, _⟩
          · exact absurd h h1.1
          · exact absurd h haz.symm
          · exact absurd rfl h
          · exact hTH
          · exact absurd rfl hu
      · intro w1 _ w2 _ h; exact congrArg (Subtype.val : W → V) h
      · intro u hu
        rw [Set.mem_toFinset] at hu
        have hua : u.1 ≠ a := fun h => TH.loopless.irrefl a' (by
          have : u = a' := Subtype.ext h
          exact this ▸ hu)
        by_cases hG : G.Adj a u.1
        · refine ⟨u.1, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨u.2, Set.mem_toFinset.mpr ?_⟩), Subtype.ext rfl⟩
          exact Or.inr (Or.inr (Or.inl ⟨haz, u.2, hu, hG⟩))
        · refine ⟨u.1, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hua, Set.mem_toFinset.mpr ?_⟩), Subtype.ext rfl⟩
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, u.2, hu, hG⟩)))
    rw [Finset.card_union_of_disjoint hdisj] at hunion_eq
    exact ⟨by omega, hda1, hdz1⟩
  -- Leaf count comparison: map `leaves TH` into `leaves TG` injectively!
  let LTH := TH.verts.toFinset.filter (fun v => TH.degree v = 1)
  let LTG := TG.verts.toFinset.filter (fun v => TG.degree v = 1)
  have hTG_deg_eq : ∀ x y : V, x = y → TG.degree x = TG.degree y := fun x y h => by subst h; rfl
  have hleaves_le : LTH.card ≤ LTG.card := by
    let f_leaf : W → V := fun v =>
      if v = a' then (if TG.degree a = 1 then a else z) else v.1
    refine Finset.card_le_card_of_injOn f_leaf ?_ ?_
    · intro v hv
      have hv_deg : TH.degree v = 1 := (Finset.mem_filter.mp hv).2
      rw [Finset.mem_coe]
      refine Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (Set.mem_univ _), ?_⟩
      by_cases hva : v = a'
      · have h1 : TH.degree a' = 1 := hva ▸ hv_deg
        by_cases hda1 : TG.degree a = 1
        · have hf : f_leaf v = a := by dsimp [f_leaf]; rw [if_pos hva, if_pos hda1]
          exact (hTG_deg_eq _ _ hf).trans hda1
        · have hf : f_leaf v = z := by dsimp [f_leaf]; rw [if_pos hva, if_neg hda1]
          exact (hTG_deg_eq _ _ hf).trans (by omega)
      · have hf : f_leaf v = v.1 := by dsimp [f_leaf]; rw [if_neg hva]
        have hv_nea : v.1 ≠ a := fun h => hva (Subtype.ext h)
        exact (hTG_deg_eq _ _ hf).trans ((hdeg_other v.1 v.2 hv_nea).trans hv_deg)
    · intro u _ v _ heq
      dsimp only [f_leaf] at heq
      by_cases hua : u = a' <;> by_cases hva : v = a'
      · exact hua.trans hva.symm
      · exfalso
        rw [if_pos hua, if_neg hva] at heq
        split_ifs at heq with h
        · exact hva (Subtype.ext heq.symm)
        · exact v.2 heq.symm
      · exfalso
        rw [if_neg hua, if_pos hva] at heq
        split_ifs at heq with h
        · exact hua (Subtype.ext heq)
        · exact u.2 heq
      · rw [if_neg hua, if_neg hva] at heq
        exact Subtype.ext heq
  have hTG_le : (LTG.card : ℝ) ≤ Ls G := by
    convert ls_ge_card_leaves G TG hTG_span hTG_tree
  have hTH_eq : ((TH.verts.toFinset.filter (fun v => TH.degree v = 1)).card : ℝ) = (LTH.card : ℝ) := by
    congr 2
  rw [hTH_eq]
  exact (Nat.cast_le.mpr hleaves_le).trans hTG_le

/-! ## Part 3 — Unconditional `8 ≤ Ls G` for `s = 4, n = 16, δ < 4` -/

/-- **Unconditional `s = 4, n = 16, δ < 4` theorem (0 sorry)**:
Every connected graph on `16` vertices with `∀ v ≠ z, 4 ≤ G.degree v` and `G.degree z < 4`
satisfies `(8 : ℝ) ≤ Ls G`. -/
theorem delZ_s4_n16_ls_ge_8 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn16 : Fintype.card V = 16) :
    (8 : ℝ) ≤ Ls G := by
  classical
  -- `z` has at least one neighbor by connectivity.
  obtain ⟨y0, hy0⟩ := exists_ne z
  have hdz_pos : 1 ≤ G.degree z := by
    obtain ⟨p⟩ := hConn z y0
    cases p with
    | nil => exact absurd rfl hy0
    | @cons _ w _ hadj _ =>
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset z w).mpr hadj⟩
  -- Case split: does some `a ∈ N(z)` dominate all of `N(z)`?
  by_cases hdom : ∃ a : V, G.Adj z a ∧ ∀ w : V, G.Adj z w → w = a ∨ G.Adj a w
  · obtain ⟨a, hza, hNsub⟩ := hdom
    exact deadLeaf_ls_ge_8_of_delZ_deadLeaf_n16 G hConn z a hrest hza hNsub hn16
  · push Not at hdom
    -- Then there exists `a ∈ N(z)` non-adjacent to every other neighbor of `z`!
    have hex_iso : ∃ a : V, G.Adj z a ∧ ∀ w : V, G.Adj z w → w ≠ a → ¬ G.Adj a w := by
      have hdeg23 : G.degree z = 2 ∨ G.degree z = 3 := by
        by_contra h
        have h1 : G.degree z = 1 := by omega
        rw [← G.card_neighborFinset_eq_degree] at h1
        obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
        have hza : G.Adj z a := (G.mem_neighborFinset z a).mp (ha_eq ▸ Finset.mem_singleton_self a)
        obtain ⟨w, hzw, hwa, _⟩ := hdom a hza
        have hw_mem : w ∈ G.neighborFinset z := (G.mem_neighborFinset z w).mpr hzw
        rw [ha_eq, Finset.mem_singleton] at hw_mem
        exact hwa hw_mem
      rcases hdeg23 with h2 | h3
      · rw [← G.card_neighborFinset_eq_degree] at h2
        obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp h2
        have hza : G.Adj z a := (G.mem_neighborFinset z a).mp (heq ▸ Finset.mem_insert_self _ _)
        obtain ⟨w, hzw, hwa, hnaw⟩ := hdom a hza
        have hw_mem : w ∈ G.neighborFinset z := (G.mem_neighborFinset z w).mpr hzw
        rw [heq, Finset.mem_insert, Finset.mem_singleton] at hw_mem
        have hwb : w = b := hw_mem.resolve_left hwa
        refine ⟨a, hza, fun x hzx hxa => ?_⟩
        have hx_mem : x ∈ G.neighborFinset z := (G.mem_neighborFinset z x).mpr hzx
        rw [heq, Finset.mem_insert, Finset.mem_singleton] at hx_mem
        have hxb : x = b := hx_mem.resolve_left hxa
        exact hxb ▸ hwb ▸ hnaw
      · rw [← G.card_neighborFinset_eq_degree] at h3
        obtain ⟨a, b, c, hab, hac, hbc, heq⟩ := Finset.card_eq_three.mp h3
        have hza : G.Adj z a := (G.mem_neighborFinset z a).mp (heq ▸ Finset.mem_insert_self _ _)
        have hzb : G.Adj z b := (G.mem_neighborFinset z b).mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        have hzc : G.Adj z c := (G.mem_neighborFinset z c).mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        have hmem3 : ∀ x, G.Adj z x → x = a ∨ x = b ∨ x = c := fun x hzx => by
          have hx := (G.mem_neighborFinset z x).mpr hzx
          rw [heq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx; exact hx
        -- By `hdom`, none of `a, b, c` is adjacent to both others.
        have ha_no : ¬ (G.Adj a b ∧ G.Adj a c) := fun ⟨h1, h2⟩ => by
          obtain ⟨w, hzw, hwa, hna⟩ := hdom a hza
          rcases hmem3 w hzw with rfl | rfl | rfl
          · exact hwa rfl
          · exact hna h1
          · exact hna h2
        have hb_no : ¬ (G.Adj b a ∧ G.Adj b c) := fun ⟨h1, h2⟩ => by
          obtain ⟨w, hzw, hwb, hnb⟩ := hdom b hzb
          rcases hmem3 w hzw with rfl | rfl | rfl
          · exact hnb h1
          · exact hwb rfl
          · exact hnb h2
        have hc_no : ¬ (G.Adj c a ∧ G.Adj c b) := fun ⟨h1, h2⟩ => by
          obtain ⟨w, hzw, hwc, hnc⟩ := hdom c hzc
          rcases hmem3 w hzw with rfl | rfl | rfl
          · exact hnc h1
          · exact hnc h2
          · exact hwc rfl
        by_cases h1 : G.Adj a b
        · have h2 : ¬ G.Adj a c := fun h => ha_no ⟨h1, h⟩
          have h3' : ¬ G.Adj b c := fun h => hb_no ⟨h1.symm, h⟩
          refine ⟨c, hzc, fun x hzx hxc => ?_⟩
          rcases hmem3 x hzx with rfl | rfl | rfl
          · exact fun h => h2 h.symm
          · exact fun h => h3' h.symm
          · exact absurd rfl hxc
        · by_cases h2 : G.Adj a c
          · have h3' : ¬ G.Adj b c := fun h => hc_no ⟨h2.symm, h.symm⟩
            refine ⟨b, hzb, fun x hzx hxb => ?_⟩
            rcases hmem3 x hzx with rfl | rfl | rfl
            · exact fun h => h1 h.symm
            · exact absurd rfl hxb
            · exact h3'
          · refine ⟨a, hza, fun x hzx hxa => ?_⟩
            rcases hmem3 x hzx with rfl | rfl | rfl
            · exact absurd rfl hxa
            · exact h1
            · exact h2
    obtain ⟨a, hza, hiso⟩ := hex_iso
    have haz : a ≠ z := (G.ne_of_adj hza).symm
    let W := {v : V // v ≠ z}
    let H := contractZA G z a
    have hW15 : Fintype.card W = 15 := by
      dsimp [W]
      rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp),
          Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, hn16]
    haveI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hH_conn : H.Connected := contractZA_connected G hConn z a hza
    -- Every vertex of `H` has degree `≥ 4`.
    have hH_min : ∀ v : W, 4 ≤ H.degree v := by
      intro v
      have hv4 : 4 ≤ G.degree v.1 := hrest v.1 v.2
      rw [← H.card_neighborFinset_eq_degree]
      by_cases hva : v.1 = a
      · -- `(N_G(a) \ {z}) ∪ (N_G(z) \ {a})` injects into `H.neighborFinset v`!
        let B1 := (G.neighborFinset a).erase z
        let B2 := (G.neighborFinset z).erase a
        have hdisj : Disjoint B1 B2 := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact hiso x ((G.mem_neighborFinset z x).mp (Finset.mem_erase.mp hx2).2)
            (Finset.mem_erase.mp hx2).1 ((G.mem_neighborFinset a x).mp (Finset.mem_erase.mp hx1).2)
        have hne_z : ∀ x ∈ B1 ∪ B2, x ≠ z := fun x hx => by
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · exact (Finset.mem_erase.mp hx1).1
          · exact (G.ne_of_adj ((G.mem_neighborFinset z x).mp (Finset.mem_erase.mp hx2).2)).symm
        have hle : (B1 ∪ B2).card ≤ (H.neighborFinset v).card := by
          refine Finset.card_le_card_of_injOn (fun x => if hx : x = z then ⟨a, haz⟩ else ⟨x, hx⟩) ?_ ?_
          · intro x hx
            have hxz : x ≠ z := hne_z x hx
            rw [Finset.mem_coe]; dsimp only; rw [dif_neg hxz, H.mem_neighborFinset]
            rcases Finset.mem_union.mp hx with hx1 | hx2
            · exact Or.inl (hva.symm ▸ (G.mem_neighborFinset a x).mp (Finset.mem_erase.mp hx1).2)
            · exact Or.inr (Or.inl ⟨hva, (G.mem_neighborFinset z x).mp (Finset.mem_erase.mp hx2).2,
                (Finset.mem_erase.mp hx2).1⟩)
          · intro x hx y hy hxy
            have hxz := hne_z x hx; have hyz := hne_z y hy
            dsimp only at hxy; rw [dif_neg hxz, dif_neg hyz] at hxy
            exact congrArg (Subtype.val : W → V) hxy
        rw [Finset.card_union_of_disjoint hdisj] at hle
        have hB1 : B1.card = G.degree a - 1 := by
          dsimp [B1]; rw [Finset.card_erase_of_mem ((G.mem_neighborFinset a z).mpr hza.symm),
            G.card_neighborFinset_eq_degree]
        have hB2 : B2.card = G.degree z - 1 := by
          dsimp [B2]; rw [Finset.card_erase_of_mem ((G.mem_neighborFinset z a).mpr hza),
            G.card_neighborFinset_eq_degree]
        have hdz2 : 2 ≤ G.degree z := by
          obtain ⟨w, hzw, hwa, _⟩ := hdom a hza
          have hpair : ({a, w} : Finset V) ⊆ G.neighborFinset z := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hxa | hxw
            · exact hxa ▸ (G.mem_neighborFinset z a).mpr hza
            · exact hxw ▸ (G.mem_neighborFinset z w).mpr hzw
          have hle2 := Finset.card_le_card hpair
          rw [Finset.card_pair (Ne.symm hwa), G.card_neighborFinset_eq_degree] at hle2; exact hle2
        have hda4 : 4 ≤ G.degree a := hrest a haz
        omega
      · by_cases hzv : G.Adj z v.1
        · have hnav : ¬ G.Adj a v.1 := hiso v.1 hzv hva
          let B := insert a ((G.neighborFinset v.1).erase z)
          have ha_not : a ∉ (G.neighborFinset v.1).erase z := fun h =>
            hnav ((G.mem_neighborFinset v.1 a).mp (Finset.mem_erase.mp h).2).symm
          have hne_z : ∀ x ∈ B, x ≠ z := fun x hx => by
            rcases Finset.mem_insert.mp hx with rfl | hx1
            · exact haz
            · exact (Finset.mem_erase.mp hx1).1
          have hle : B.card ≤ (H.neighborFinset v).card := by
            refine Finset.card_le_card_of_injOn (fun x => if hx : x = z then ⟨a, haz⟩ else ⟨x, hx⟩) ?_ ?_
            · intro x hx
              have hxz := hne_z x hx
              rw [Finset.mem_coe]; dsimp only; rw [dif_neg hxz, H.mem_neighborFinset]
              rcases Finset.mem_insert.mp hx with rfl | hx1
              · exact Or.inr (Or.inr ⟨rfl, hzv, hva⟩)
              · exact Or.inl ((G.mem_neighborFinset v.1 x).mp (Finset.mem_erase.mp hx1).2)
            · intro x hx y hy hxy
              have hxz := hne_z x hx; have hyz := hne_z y hy
              dsimp only at hxy; rw [dif_neg hxz, dif_neg hyz] at hxy
              exact congrArg (Subtype.val : W → V) hxy
          have hBc : B.card = G.degree v.1 := by
            dsimp [B]
            rw [Finset.card_insert_of_notMem ha_not,
                Finset.card_erase_of_mem ((G.mem_neighborFinset v.1 z).mpr hzv.symm),
                G.card_neighborFinset_eq_degree]
            omega
          omega
        · have hne_z : ∀ x ∈ G.neighborFinset v.1, x ≠ z := fun x hx h =>
            hzv (by have hadj := (G.mem_neighborFinset v.1 x).mp hx; rw [h] at hadj; exact hadj.symm)
          have hle : (G.neighborFinset v.1).card ≤ (H.neighborFinset v).card := by
            refine Finset.card_le_card_of_injOn (fun x => if hx : x = z then ⟨a, haz⟩ else ⟨x, hx⟩) ?_ ?_
            · intro x hx
              have hxz := hne_z x hx
              rw [Finset.mem_coe]; dsimp only; rw [dif_neg hxz, H.mem_neighborFinset]
              exact Or.inl ((G.mem_neighborFinset v.1 x).mp hx)
            · intro x hx y hy hxy
              have hxz := hne_z x hx; have hyz := hne_z y hy
              dsimp only at hxy; rw [dif_neg hxz, dif_neg hyz] at hxy
              exact congrArg (Subtype.val : W → V) hxy
          rw [G.card_neighborFinset_eq_degree] at hle
          omega
    have h8H : (8 : ℝ) ≤ Ls H := s4_n15_twoConn_oneTough_ls_ge_8 H hH_conn hH_min hW15
    exact h8H.trans (ls_contractZA_le G z a hza (by linarith))

#print axioms WOWII190.delZ_s4_n16_ls_ge_8

end WOWII190
