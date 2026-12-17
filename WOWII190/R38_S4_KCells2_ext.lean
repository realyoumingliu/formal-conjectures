import WOWII190.R38_S4_KCells2
import WOWII190.DelZ_OneTough_Part1
import WOWII190.DelZ_SmallDelta_A1

/-!
# `R38_S4_KCells2_ext.lean` — `s = 4`, `k ≥ 3`: the `(4,1,1,1)` cell and the `hBigTc` reduction

This module makes progress on the two sockets left in `R38_S4_KCells_dispatch`:

* `delZ_s4_kge3_cds_Tconn_4111_contra` — closes the unique `T`-connected cell with all
  fibres `≤ 4` and budget one short: `k = 3`, `n = 11`, fibres `(4,1,1,1)`
  (`T := S ∪ {z}` connected, `|T| = 4`).  The three singleton-fibre vertices are adjacent to
  *all* of `T`; the size-4 fibre `F` gives an explicit 3-vertex CDS `D`:
  - if some `x ∈ F` has a unique `T`-neighbour `t`, then `x` is universal in `F`
    (`deg x ≥ 4`, `e(x) = 1`, `|F| = 4`) and `D := {t, a, x}` is a CDS;
  - otherwise every `x ∈ F` has `≥ 2` `T`-neighbours, and two elements `u, v ∈ T` hit all
    the `T`-neighbourhoods (`exists_hitting_pair`), so `D := {u, a, v}` is a CDS.
  Both give `|D| ≤ 3 = n - 8`, contradicting `Ls G < 8`.

* `delZ_s4_kge3_Tconn_big_of_big5` — reduces the `hBigTc` socket of
  `R38_S4_KCells_dispatch.delZ_s4_kge3_contra` to a single socket `hBig5`
  ("`T` connected and some fibre has size `≥ 5` ⇒ traceable"): if no fibre has size `≥ 5`,
  then either `S.card + 1 ≤ n - 8` (KCells2, `delZ_s4_kge3_cds_Tconn_fibers_le4_contra`)
  or the cell is `(4,1,1,1)` (`delZ_s4_kge3_cds_Tconn_4111_contra`).

0 sorry, no custom axioms, no `native_decide`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma isDomSet_of_self_or_adj (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (h : ∀ v : V, ∃ u ∈ D, u = v ∨ G.Adj v u) : IsDomSet G D := by
  intro v
  obtain ⟨u, huD, huv⟩ := h v
  rcases huv with rfl | hadj
  · exact ⟨u, huD, Finset.mem_insert_self u (G.neighborFinset u)⟩
  · exact ⟨u, huD, Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hadj)⟩

/-- Every element of a fibre is different from z. -/
private lemma fib_ne_z_of_mem (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (i : Fin k) {x : V}
    (hx : x ∈ delZ_s4_cutFiber z S f i) : x ≠ z :=
  (Finset.mem_filter.mp hx).2.choose.1

/-- A vertex in a singleton fibre of size `1` is adjacent to all of `S ∪ {z}`. -/
private lemma nbr_eq_T_of_single_fibre (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hT4 : (S ∪ {z} : Finset V).card = 4)
    (j : Fin (S.card + 1)) (hj : (delZ_s4_cutFiber z S f j).card = 1)
    {b : V} (hb : b ∈ delZ_s4_cutFiber z S f j) :
    G.neighborFinset b = S ∪ {z} := by
  classical
  have hbz : b ≠ z := fib_ne_z_of_mem z S f j hb
  have hdeg : 4 ≤ (G.neighborFinset b).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest b hbz
  have hsub : G.neighborFinset b ⊆ S ∪ {z} := by
    intro w hw
    have hadj : G.Adj b w := (G.mem_neighborFinset b w).mp hw
    rcases delZ_s4_cutFiber_closed G z S f hno j b hb w hadj with hwF | hwS | hwz
    · have hwb : w = b := Finset.card_le_one.mp (by rw [hj]) w hwF b hb
      exact absurd (hwb ▸ hadj) (G.loopless.irrefl b)
    · exact Finset.mem_union_left _ hwS
    · exact Finset.mem_union_right _ (by rw [hwz]; exact Finset.mem_singleton_self z)
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hT4]; exact hdeg)

/-- **Hitting pair**: four nonempty subsets of a 4-set, each of size `≥ 2`, are hit by some
2-element subset. -/
private lemma exists_hitting_pair (T F : Finset V) (A : V → Finset V)
    (hT4 : T.card = 4) (hF4 : F.card = 4)
    (hsub : ∀ x ∈ F, A x ⊆ T) (h2 : ∀ x ∈ F, 2 ≤ (A x).card) :
    ∃ u v : V, u ∈ T ∧ v ∈ T ∧ u ≠ v ∧ ∀ x ∈ F, u ∈ A x ∨ v ∈ A x := by
  classical
  obtain ⟨x1, hx1F⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  have hc1 : 1 < (A x1).card := by have := h2 x1 hx1F; omega
  obtain ⟨u, huA1, v, hvA1, huv⟩ := Finset.one_lt_card.mp hc1
  have huT : u ∈ T := hsub x1 hx1F huA1
  have hvT : v ∈ T := hsub x1 hx1F hvA1
  by_cases h1 : ∀ x ∈ F, u ∈ A x ∨ v ∈ A x
  · exact ⟨u, v, huT, hvT, huv, h1⟩
  · push_neg at h1
    obtain ⟨y, hyF, huy, hvy⟩ := h1
    have hAy : A y = (T.erase u).erase v := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        exact Finset.mem_erase.mpr ⟨fun h => hvy (h ▸ hw),
          Finset.mem_erase.mpr ⟨fun h => huy (h ▸ hw), hsub y hyF hw⟩⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hvT⟩),
          Finset.card_erase_of_mem huT, hT4]
        have := h2 y hyF
        omega
    have hc2 : 1 < (A y).card := by have := h2 y hyF; omega
    obtain ⟨p, hpAy, q, hqAy, hpq⟩ := Finset.one_lt_card.mp hc2
    have hpT : p ∈ T := hsub y hyF hpAy
    have hqT : q ∈ T := hsub y hyF hqAy
    have hpu : p ≠ u := fun h => huy (h ▸ hpAy)
    have hpv : p ≠ v := fun h => hvy (h ▸ hpAy)
    have hqu : q ≠ u := fun h => huy (h ▸ hqAy)
    have hqv : q ≠ v := fun h => hvy (h ▸ hqAy)
    by_cases h2' : ∀ x ∈ F, u ∈ A x ∨ p ∈ A x
    · exact ⟨u, p, huT, hpT, fun h => hpu h.symm, h2'⟩
    · push_neg at h2'
      obtain ⟨z1, hz1F, huz1, hpz1⟩ := h2'
      have hAz1 : A z1 = (T.erase u).erase p := by
        apply Finset.eq_of_subset_of_card_le
        · intro w hw
          exact Finset.mem_erase.mpr ⟨fun h => hpz1 (h ▸ hw),
            Finset.mem_erase.mpr ⟨fun h => huz1 (h ▸ hw), hsub z1 hz1F hw⟩⟩
        · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpu, hpT⟩),
            Finset.card_erase_of_mem huT, hT4]
          have := h2 z1 hz1F
          omega
      have hvAz1 : v ∈ A z1 := by
        rw [hAz1]
        exact Finset.mem_erase.mpr ⟨fun h => hpv h.symm,
          Finset.mem_erase.mpr ⟨huv.symm, hvT⟩⟩
      have hqAz1 : q ∈ A z1 := by
        rw [hAz1]
        exact Finset.mem_erase.mpr ⟨fun h => hpq h.symm,
          Finset.mem_erase.mpr ⟨hqu, hqT⟩⟩
      by_cases h3' : ∀ x ∈ F, v ∈ A x ∨ p ∈ A x
      · exact ⟨v, p, hvT, hpT, fun h => hpv h.symm, h3'⟩
      · push_neg at h3'
        obtain ⟨w1, hw1F, hvw1, hpw1⟩ := h3'
        have hAw1 : A w1 = (T.erase v).erase p := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            exact Finset.mem_erase.mpr ⟨fun h => hpw1 (h ▸ hx),
              Finset.mem_erase.mpr ⟨fun h => hvw1 (h ▸ hx), hsub w1 hw1F hx⟩⟩
          · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun h => hpv h, hpT⟩),
              Finset.card_erase_of_mem hvT, hT4]
            have := h2 w1 hw1F
            omega
        have hx1w1 : x1 ≠ w1 := fun h => hvw1 (h ▸ hvA1)
        have hyw1 : y ≠ w1 := fun h => hpw1 (h ▸ hpAy)
        have hz1w1 : z1 ≠ w1 := fun h => hvw1 (h ▸ hvAz1)
        have hx1y : x1 ≠ y := fun h => huy (h ▸ huA1)
        have hx1z1 : x1 ≠ z1 := fun h => huz1 (h ▸ huA1)
        have hyz1 : y ≠ z1 := fun h => hpz1 (h ▸ hpAy)
        have hsub4 : ({x1, y, z1, w1} : Finset V) ⊆ F := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact hx1F
          · exact hyF
          · exact hz1F
          · exact hw1F
        have ha4 : x1 ∉ ({y, z1, w1} : Finset V) := by
          intro hmem
          have h' : x1 ∈ ({y, z1, w1} : Finset V) := hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at h'
          rcases h' with h | h | h
          · exact hx1y h
          · exact hx1z1 h
          · exact hx1w1 h
        have hb4 : y ∉ ({z1, w1} : Finset V) := by
          intro hmem
          have h' : y ∈ ({z1, w1} : Finset V) := hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at h'
          rcases h' with h | h
          · exact hyz1 h
          · exact hyw1 h
        have hc4 : z1 ∉ ({w1} : Finset V) := fun hmem =>
          hz1w1 (Finset.mem_singleton.mp hmem)
        have hcard4 : ({x1, y, z1, w1} : Finset V).card = 4 := by
          rw [Finset.card_insert_of_notMem ha4, Finset.card_insert_of_notMem hb4,
            Finset.card_insert_of_notMem hc4, Finset.card_singleton]
        have hFeq : F = ({x1, y, z1, w1} : Finset V) :=
          (Finset.eq_of_subset_of_card_le hsub4 (by rw [hF4, hcard4])).symm
        have h4'' : ∀ x ∈ F, q ∈ A x ∨ v ∈ A x := by
          intro x hx
          have hx' : x ∈ ({x1, y, z1, w1} : Finset V) := hFeq ▸ hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
          rcases hx' with rfl | rfl | rfl | rfl
          · exact Or.inr hvA1
          · exact Or.inl hqAy
          · exact Or.inl hqAz1
          · exact Or.inl (by
              rw [hAw1]
              exact Finset.mem_erase.mpr ⟨fun h => hpq h.symm,
                Finset.mem_erase.mpr ⟨hqv, hqT⟩⟩)
        exact ⟨q, v, hqT, hvT, hqv, h4''⟩

/-- **The `(4,1,1,1)` cell** (`k = 3`, `n = 11`, `T = S ∪ {z}` connected, fibres `(4,1,1,1)`):
the three singleton fibres are full onto `T`, and the size-4 fibre yields a 3-vertex CDS. -/
theorem delZ_s4_kge3_cds_Tconn_4111_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hLs : Ls G < 8) (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 16)
    (S : Finset V) (hzS : z ∉ S) (hS3 : 3 ≤ S.card)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hTc : IsConnectedSet G (S ∪ {z}))
    (hsome4 : ∃ i : Fin (S.card + 1), 4 ≤ (delZ_s4_cutFiber z S f i).card)
    (hle4 : ∀ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card ≤ 4)
    (hbudget : ¬ (S.card + 1 ≤ Fintype.card V - 8)) : False := by
  classical
  let fib : Fin (S.card + 1) → Finset V := delZ_s4_cutFiber z S f
  have hsum : ∑ i : Fin (S.card + 1), (fib i).card = Fintype.card V - 1 - S.card :=
    delZ_s4_cutFiber_sum_card z S f hzS
  have hfib_ge1 : ∀ i : Fin (S.card + 1), 1 ≤ (fib i).card := fun i =>
    Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
  obtain ⟨i0, hi0⟩ := hsome4
  have hi0card : (fib i0).card = 4 := by
    have h1 : 4 ≤ (fib i0).card := hi0
    have h2 : (fib i0).card ≤ 4 := hle4 i0
    omega
  have hsum_ge : S.card + 4 ≤ ∑ i : Fin (S.card + 1), (fib i).card := by
    have hsplit : ∑ i : Fin (S.card + 1), (fib i).card =
        (fib i0).card + ∑ i ∈ Finset.univ.erase i0, (fib i).card :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
    have hrest' : S.card ≤ ∑ i ∈ Finset.univ.erase i0, (fib i).card := by
      calc S.card = (Finset.univ.erase i0 : Finset (Fin (S.card + 1))).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ,
              Fintype.card_fin]
            omega
        _ = ∑ i ∈ Finset.univ.erase i0, (1 : ℕ) := by simp
        _ ≤ ∑ i ∈ Finset.univ.erase i0, (fib i).card :=
            Finset.sum_le_sum fun i _ => hfib_ge1 i
    rw [hsplit, hi0card]
    omega
  have hsum_ge' : S.card + 4 ≤ Fintype.card V - 1 - S.card := by
    rw [← hsum]; exact hsum_ge
  have hn_lb : 2 * S.card + 5 ≤ Fintype.card V := by omega
  have hn_ub : Fintype.card V ≤ S.card + 8 := by omega
  have hk : S.card = 3 := by omega
  have hn : Fintype.card V = 11 := by omega
  let T : Finset V := S ∪ {z}
  have hTcard : T.card = 4 := by
    have hdisj : Disjoint S ({z} : Finset V) :=
      Finset.disjoint_left.mpr (fun x hx hxz => hzS (Finset.mem_singleton.mp hxz ▸ hx))
    dsimp only [T]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
    omega
  have hT4 : (S ∪ {z} : Finset V).card = 4 := by simpa [T] using hTcard
  -- all fibres other than `i0` are singletons
  have hother : ∀ j : Fin (S.card + 1), j ≠ i0 → (fib j).card = 1 := by
    intro j hj
    have hsplit_i0 : ∑ i : Fin (S.card + 1), (fib i).card =
        (fib i0).card + ∑ i ∈ Finset.univ.erase i0, (fib i).card :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
    have hsplit2 : ∑ i ∈ Finset.univ.erase i0, (fib i).card =
        (fib j).card + ∑ i ∈ (Finset.univ.erase i0).erase j, (fib i).card :=
      (Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).symm
    have hcard2 : ((Finset.univ.erase i0).erase j : Finset (Fin (S.card + 1))).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
      omega
    have hge2 : 2 ≤ ∑ i ∈ (Finset.univ.erase i0).erase j, (fib i).card := by
      calc 2 = ((Finset.univ.erase i0).erase j : Finset (Fin (S.card + 1))).card := hcard2.symm
        _ = ∑ i ∈ (Finset.univ.erase i0).erase j, (1 : ℕ) := by simp
        _ ≤ ∑ i ∈ (Finset.univ.erase i0).erase j, (fib i).card :=
            Finset.sum_le_sum fun i _ => hfib_ge1 i
    have hj1' := hfib_ge1 j
    have hsum7 : ∑ i : Fin (S.card + 1), (fib i).card = 7 := by
      rw [hsum, hn, hk]
    have htot : ∑ i ∈ Finset.univ.erase i0, (fib i).card = 3 := by
      omega
    omega
  have hne_univ : (Finset.univ.erase i0 : Finset (Fin (S.card + 1))).Nonempty :=
    Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
      omega)
  obtain ⟨j1, hj1⟩ := hne_univ
  have hj1ne : j1 ≠ i0 := (Finset.mem_erase.mp hj1).1
  obtain ⟨a, ha⟩ : (fib j1).Nonempty :=
    Finset.card_pos.mp (by have := hfib_ge1 j1; omega)
  have ha_card : (fib j1).card = 1 := hother j1 hj1ne
  have haT : G.neighborFinset a = T := by
    have h := nbr_eq_T_of_single_fibre G z hrest S hzS f hno hT4 j1 ha_card ha
    simpa [T] using h
  have hmemT : ∀ t ∈ T, G.Adj a t := fun t ht => (G.mem_neighborFinset a t).mp (haT.symm ▸ ht)
  -- every vertex of the size-4 fibre has at least one `T`-neighbour
  have he1 : ∀ x ∈ fib i0, 1 ≤ (G.neighborFinset x ∩ T).card := by
    intro x hx
    have hxz : x ≠ z := fib_ne_z_of_mem z S f i0 hx
    have hdeg : 4 ≤ (G.neighborFinset x).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest x hxz
    have hsub : G.neighborFinset x ⊆ (G.neighborFinset x ∩ T) ∪ (fib i0).erase x := by
      intro w hw
      have hadj : G.Adj x w := (G.mem_neighborFinset x w).mp hw
      rcases delZ_s4_cutFiber_closed G z S f hno i0 x hx w hadj with hwF | hwS | hwz
      · by_cases hwx : w = x
        · exact absurd (hwx ▸ hadj) (G.loopless.irrefl x)
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwx, hwF⟩)
      · refine Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, ?_⟩)
        exact Finset.mem_union_left _ hwS
      · refine Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, ?_⟩)
        rw [hwz]
        exact Finset.mem_union_right _ (Finset.mem_singleton_self z)
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have herase : ((fib i0).erase x).card = 3 := by
      rw [Finset.card_erase_of_mem hx, hi0card]
    omega
  -- fibre membership of any vertex outside `T`
  have hcover : ∀ v : V, v ∉ T → ∃ j : Fin (S.card + 1), v ∈ fib j := by
    intro v hvT
    have hun := delZ_s4_cutFiber_union z S f hzS
    have hvmem : v ∈ (Finset.univ.biUnion (delZ_s4_cutFiber z S f)) ∪ insert z S := by
      rw [hun]; exact Finset.mem_univ v
    rcases Finset.mem_union.mp hvmem with h | h
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h
      exact ⟨j, hj⟩
    · exfalso
      rcases Finset.mem_insert.mp h with hz | hS
      · exact hvT (by dsimp only [T]; rw [hz]; exact Finset.mem_union_right _ (Finset.mem_singleton_self z))
      · exact hvT (by dsimp only [T]; exact Finset.mem_union_left _ hS)
  by_cases hcase1 : ∃ x ∈ fib i0, (G.neighborFinset x ∩ T).card = 1
  · -- Case A: a fibre vertex with a unique `T`-neighbour
    obtain ⟨x, hxF, hex1⟩ := hcase1
    obtain ⟨t, hAt⟩ := Finset.card_eq_one.mp hex1
    have htA : t ∈ G.neighborFinset x ∩ T := by rw [hAt]; exact Finset.mem_singleton_self t
    have hxt : G.Adj x t := (G.mem_neighborFinset x t).mp (Finset.mem_inter.mp htA).1
    have htT : t ∈ T := (Finset.mem_inter.mp htA).2
    have hx_nz : x ≠ z := fib_ne_z_of_mem z S f i0 hxF
    have hdegx : 4 ≤ (G.neighborFinset x).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest x hx_nz
    have hxuniv : ∀ y ∈ (fib i0).erase x, G.Adj x y := by
      intro y hy
      have hyF : y ∈ fib i0 := (Finset.mem_erase.mp hy).2
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      have hsubN : G.neighborFinset x ⊆ insert t ((fib i0).erase x) := by
        intro w hw
        have hadj : G.Adj x w := (G.mem_neighborFinset x w).mp hw
        by_cases hwT : w ∈ T
        · have hwA : w ∈ G.neighborFinset x ∩ T := Finset.mem_inter.mpr ⟨hw, hwT⟩
          rw [hAt] at hwA
          rw [Finset.mem_singleton.mp hwA]
          exact Finset.mem_insert_self t _
        · have hwF : w ∈ fib i0 := by
            rcases delZ_s4_cutFiber_closed G z S f hno i0 x hxF w hadj with h | h | h
            · exact h
            · exact absurd (Finset.mem_union_left (s := S) (t := ({z} : Finset V)) h) hwT
            · exact absurd (by rw [h]; exact Finset.mem_union_right _ (Finset.mem_singleton_self z)) hwT
          have hwx : w ≠ x := fun h => G.loopless.irrefl x (h ▸ hadj)
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwx, hwF⟩)
      have hcard_ins : (insert t ((fib i0).erase x)).card ≤ 4 := by
        have h1 := Finset.card_insert_le t ((fib i0).erase x)
        have h2 : ((fib i0).erase x).card = 3 := by
          rw [Finset.card_erase_of_mem hxF, hi0card]
        omega
      have hNeq : G.neighborFinset x = insert t ((fib i0).erase x) :=
        Finset.eq_of_subset_of_card_le hsubN (by omega)
      exact (G.mem_neighborFinset x y).mp (hNeq.symm ▸
        (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyx, hyF⟩)))
    let D : Finset V := insert x (insert a {t})
    have hDconn : IsConnectedSet G D := by
      have h0 : IsConnectedSet G ({t} : Finset V) := isConnectedSet_singleton G t
      have h1 : IsConnectedSet G (insert a {t}) :=
        isConnectedSet_insert_of_adj G h0 (Finset.mem_singleton_self t) (hmemT t htT)
      exact isConnectedSet_insert_of_adj G h1
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self t)) hxt
    have hDdom : IsDomSet G D := isDomSet_of_self_or_adj G D (by
      intro w
      by_cases hwT : w ∈ T
      · exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_insert_self a {t}),
          Or.inr (hmemT w hwT).symm⟩
      · obtain ⟨j, hwj⟩ := hcover w hwT
        by_cases hji : j = i0
        · rw [hji] at hwj
          by_cases hwx : w = x
          · exact ⟨x, Finset.mem_insert_self x _, Or.inl hwx.symm⟩
          · exact ⟨x, Finset.mem_insert_self x _,
              Or.inr (hxuniv w (Finset.mem_erase.mpr ⟨hwx, hwj⟩)).symm⟩
        · have hjcard : (fib j).card = 1 := hother j hji
          by_cases hj1j : j = j1
          · rw [hj1j] at hwj
            have hwa : w = a := Finset.card_le_one.mp (by rw [ha_card]) w hwj a ha
            exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_insert_self a {t}), Or.inl hwa.symm⟩
          · have hNw : G.neighborFinset w = T := by
              have h := nbr_eq_T_of_single_fibre G z hrest S hzS f hno hT4 j hjcard hwj
              simpa [T] using h
            have hwt : G.Adj w t := (G.mem_neighborFinset w t).mp (hNw.symm ▸ htT)
            exact ⟨t, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self t)),
              Or.inr hwt⟩)
    have hDcard : D.card ≤ Fintype.card V - 8 := by
      have h1 : D.card ≤ (insert a ({t} : Finset V)).card + 1 :=
        Finset.card_insert_le x _
      have h2 : (insert a ({t} : Finset V)).card ≤ 2 := by
        have h3 := Finset.card_insert_le a ({t} : Finset V)
        rw [Finset.card_singleton] at h3
        omega
      rw [hn]
      omega
    exact delZ_s4_cds_contra G hLs hn1 D hDcard hDconn hDdom
  · -- Case B: every vertex of the size-4 fibre has `≥ 2` `T`-neighbours
    push_neg at hcase1
    have h2 : ∀ x ∈ fib i0, 2 ≤ (G.neighborFinset x ∩ T).card := by
      intro x hx
      have h1 := he1 x hx
      have h3 := hcase1 x hx
      omega
    obtain ⟨u, v, huT, hvT, huv, hhit⟩ :=
      exists_hitting_pair T (fib i0) (fun x => G.neighborFinset x ∩ T) hTcard hi0card
        (fun x _ => Finset.inter_subset_right) h2
    let D : Finset V := insert v (insert a {u})
    have hDconn : IsConnectedSet G D := by
      have h0 : IsConnectedSet G ({u} : Finset V) := isConnectedSet_singleton G u
      have h1 : IsConnectedSet G (insert a {u}) :=
        isConnectedSet_insert_of_adj G h0 (Finset.mem_singleton_self u) (hmemT u huT)
      exact isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self a {u})
        (hmemT v hvT).symm
    have hDdom : IsDomSet G D := isDomSet_of_self_or_adj G D (by
      intro w
      by_cases hwT : w ∈ T
      · exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_insert_self a {u}),
          Or.inr (hmemT w hwT).symm⟩
      · obtain ⟨j, hwj⟩ := hcover w hwT
        by_cases hji : j = i0
        · rw [hji] at hwj
          rcases hhit w hwj with h | h
          · have hwu : G.Adj w u := (G.mem_neighborFinset w u).mp (Finset.mem_inter.mp h).1
            exact ⟨u, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)),
              Or.inr hwu⟩
          · have hwv : G.Adj w v := (G.mem_neighborFinset w v).mp (Finset.mem_inter.mp h).1
            exact ⟨v, Finset.mem_insert_self v _, Or.inr hwv⟩
        · have hjcard : (fib j).card = 1 := hother j hji
          by_cases hj1j : j = j1
          · rw [hj1j] at hwj
            have hwa : w = a := Finset.card_le_one.mp (by rw [ha_card]) w hwj a ha
            exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_insert_self a {u}), Or.inl hwa.symm⟩
          · have hNw : G.neighborFinset w = T := by
              have h := nbr_eq_T_of_single_fibre G z hrest S hzS f hno hT4 j hjcard hwj
              simpa [T] using h
            have hwu : G.Adj w u := (G.mem_neighborFinset w u).mp (hNw.symm ▸ huT)
            exact ⟨u, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)),
              Or.inr hwu⟩)
    have hDcard : D.card ≤ Fintype.card V - 8 := by
      have h1 : D.card ≤ (insert a ({u} : Finset V)).card + 1 :=
        Finset.card_insert_le v _
      have h2 : (insert a ({u} : Finset V)).card ≤ 2 := by
        have h3 := Finset.card_insert_le a ({u} : Finset V)
        rw [Finset.card_singleton] at h3
        omega
      rw [hn]
      omega
    exact delZ_s4_cds_contra G hLs hn1 D hDcard hDconn hDdom

/-- **Reduction of the `hBigTc` socket to the single socket `∃ i, |F_i| ≥ 5`.** -/
theorem delZ_s4_kge3_Tconn_big_of_big5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 16)
    (hLs : Ls G < 8)
    (hBig5 : ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      (∃ i : Fin (S.card + 1), 5 ≤ (delZ_s4_cutFiber z S f i).card) →
      IsConnectedSet G (S ∪ {z}) → IsTraceable G) :
    ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      (∃ i : Fin (S.card + 1), 4 ≤ (delZ_s4_cutFiber z S f i).card) →
      IsConnectedSet G (S ∪ {z}) → IsTraceable G := by
  classical
  intro S hzS hS3 f hf hno hsome4 hTc
  by_cases h5 : ∃ i : Fin (S.card + 1), 5 ≤ (delZ_s4_cutFiber z S f i).card
  · exact hBig5 S hzS hS3 f hf hno h5 hTc
  · push_neg at h5
    have hle4 : ∀ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card ≤ 4 :=
      fun i => by have := h5 i; omega
    by_cases hb : S.card + 1 ≤ Fintype.card V - 8
    · exact (delZ_s4_kge3_cds_Tconn_fibers_le4_contra G z hrest hLs hn1 S hzS hS3 f hno
        hTc hle4 hb).elim
    · exact (delZ_s4_kge3_cds_Tconn_4111_contra G z hrest hLs hn1 hn2 S hzS hS3 f hf hno
        hTc hsome4 hle4 hb).elim

#print axioms WOWII190.delZ_s4_kge3_cds_Tconn_4111_contra
#print axioms WOWII190.delZ_s4_kge3_Tconn_big_of_big5

end WOWII190
