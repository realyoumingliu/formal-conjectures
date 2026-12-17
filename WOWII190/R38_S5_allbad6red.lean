import WOWII190.R38_S5_allbad6

/-!
# `R38_S5_allbad6red.lean` — reduction of `S5_k5_sock_nobig_allbad6_red` (subcase `Δ = 5` fib3 sx-uncovered)

Subcase 3 of `s5/STATUS_S5_FIX4.md` §5 is closed here:

* `S5_k5_sxUncov` — `sx` of a bad singleton is *uncovered*:
  no vertex of `{z, v₁} ∪ (S \ {sx})` is adjacent to `sx`.
* `S5_k5_red_allbad5_fib3_sxunc` : `Δ = 5`, every fiber `≤ 3`, and `sx` uncovered ⟹ `False`.
    Take `v₁` a bad singleton, `sx` its unique non-neighbour in `S`.  For any 2-subset
    `S' ⊆ S \ {sx}` the set `D = {z, v₁} ∪ S'` is connected with `|D| ≤ 4` and
    `Uncov ⊆ {sx} ∪ X(S')`, where `X(S') = {x ∈ ⋃fib : ¬x~z ∧ ¬x~v₁ ∧ N(x) ∩ S = S \ S'}`.
    Any `x ∈ X(S')` lies in a fiber of size exactly 3 (so in the *unique* 3-fiber) and
    `x ↦ N(x) ∩ S = S \ S'` is injective; with `|P2| = C(4,2) = 6 > 3 = |fib i₀|`
    some `S'` has `X(S') = ∅`, giving `|D| + |Uncov| ≤ 4 + 1 = 5 = Δ` ⟹ contradiction.
* `S5_k5_red_allbad5_fib3_sxCovered` : under the same `Δ = 5`, fib3 hypotheses, `sx` **is** covered.
* `S5_k5_sock_nobig_allbad6_red2` — the residual socket with `hnot2` strengthened to
  `hnot2b : ¬ (Δ = 5 ∧ ∀ i, (fib i).card ≤ 3)`; `S5_k5_nobig_allbad6_red_of_red2` derives the
  old socket `S5_k5_sock_nobig_allbad6_red` from it.
-/

set_option maxHeartbeats 2000000

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `sx` of a bad singleton is *uncovered*: no vertex of `{z, v₁} ∪ (S \ {sx})` is adjacent
to `sx`.  (Negation of `S5_k5_sxCovered` at a fixed bad singleton.) -/
def S5_k5_sxUncov (G : SimpleGraph V) (z : V) (S : Finset V)
    (fib : Fin 6 → Finset V) : Prop :=
  ∃ (j₁ : Fin 6) (v₁ sx : V),
    (fib j₁).card = 1 ∧ v₁ ∈ fib j₁ ∧ G.Adj z v₁ ∧
    ¬ (∀ s ∈ S, G.Adj v₁ s) ∧ sx ∈ S ∧ ¬ G.Adj v₁ sx ∧
    ∀ d ∈ insert z (insert v₁ (S.erase sx)), ¬ G.Adj d sx

/-- `Δ = 5`, every fiber `≤ 3`, and `sx` uncovered ⟹ `False`
(choice of `S' ⊆ S \ {sx}`, `|S'| = 2`, avoiding the `≤ 3` 3-fiber points). -/
theorem S5_k5_red_allbad5_fib3_sxunc (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (Δ : ℕ) (hn : Fintype.card V = 10 + Δ)
    (hLs : Ls G < 10) (S : Finset V) (hScard : S.card = 5)
    (fib : Fin 6 → Finset V)
    (hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S))
    (hsum_fib : ∑ i, (fib i).card = 4 + Δ)
    (hpart : ∀ (v : V), v = z ∨ v ∈ S ∨ ∃ i, v ∈ fib i)
    (hfib_pos : ∀ (i : Fin 6), 1 ≤ (fib i).card)
    (hdegS_lb : ∀ (i : Fin 6), ∀ v ∈ fib i, 5 - (fib i).card ≤ (G.neighborFinset v ∩ S).card ∧ (¬G.Adj z v → 6 - (fib i).card ≤ (G.neighborFinset v ∩ S).card))
    (hΔ5eq : Δ = 5)
    (hfib3 : ∀ (i : Fin 6), (fib i).card ≤ 3)
    (hunc : S5_k5_sxUncov G z S fib) :
    False := by
  obtain ⟨j₁, v₁, sx, hj₁_1, hv₁, hv₁z, hnotfull, hsxS, hsx_nv, huncov⟩ := hunc
  have hv₁_bi : v₁ ∈ (Finset.univ : Finset (Fin 6)).biUnion fib :=
    Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ j₁, hv₁⟩
  have hNint_sub : G.neighborFinset v₁ ∩ S ⊆ S.erase sx := fun x hx =>
    mem_erase.mpr ⟨fun h => hsx_nv (h ▸ (G.mem_neighborFinset v₁ x).mp (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
  have hlow : 4 ≤ (G.neighborFinset v₁ ∩ S).card := by
    have h := (hdegS_lb j₁ v₁ hv₁).1; rw [hj₁_1] at h; omega
  have hSse_card : (S.erase sx).card = 4 := by rw [card_erase_of_mem hsxS, hScard]
  have hcard_le : (G.neighborFinset v₁ ∩ S).card ≤ 4 := by
    have h := card_le_card hNint_sub; rw [hSse_card] at h; exact h
  have hcard_eq : (G.neighborFinset v₁ ∩ S).card = 4 := le_antisymm hcard_le hlow
  have hNint_eq : G.neighborFinset v₁ ∩ S = S.erase sx :=
    eq_of_subset_of_card_le hNint_sub (by rw [hcard_eq, hSse_card])
  have hv₁_erase : ∀ s ∈ S.erase sx, G.Adj v₁ s := fun s hs => by
    have hmem : s ∈ G.neighborFinset v₁ ∩ S := hNint_eq ▸ hs
    exact (G.mem_neighborFinset v₁ s).mp (mem_inter.mp hmem).1
  -- the 6 candidate 2-subsets of `S \ {sx}`
  let P2 : Finset (Finset V) := (S.erase sx).powersetCard 2
  have hP2_card : P2.card = 6 := by
    rw [Finset.card_powersetCard, hSse_card]; decide
  have hP2_sub : ∀ S' ∈ P2, S' ⊆ S := fun S' hS' =>
    (Finset.mem_powersetCard.mp hS').1.trans (erase_subset _ _)
  have hP2_card' : ∀ S' ∈ P2, S'.card = 2 := fun S' hS' => (Finset.mem_powersetCard.mp hS').2
  have hSc : ∀ S' ∈ P2, (S \ S').card = 3 := fun S' hS' => by
    rw [Finset.card_sdiff, Finset.inter_comm, Finset.inter_eq_right.mpr (hP2_sub S' hS'),
      hScard, hP2_card' S' hS']
  -- the "spoiling" fiber points for `S'`
  let X : Finset V → Finset V := fun S' =>
    (Finset.univ.biUnion fib).filter
      (fun x => ¬ G.Adj z x ∧ ¬ G.Adj v₁ x ∧ G.neighborFinset x ∩ S = S \ S')
  -- step A: if `X S' = ∅` then `D = {z, v₁} ∪ S'` has `|D| ≤ 4`, `|Uncov| ≤ 1`
  have stepA : ∀ S' ∈ P2, X S' = ∅ → False := by
    intro S' hS' hX
    have hS'sub : S' ⊆ S.erase sx := (Finset.mem_powersetCard.mp hS').1
    let D : Finset V := insert z (insert v₁ S')
    have hD_card : D.card ≤ 4 := by
      dsimp only [D]
      have h1 := card_insert_le z (insert v₁ S')
      have h2 := card_insert_le v₁ S'
      have h3 : S'.card = 2 := hP2_card' S' hS'
      omega
    have hD0_conn : (G.induce ((insert v₁ S' : Finset V) : Set V)).Connected :=
      connected_insert_star G v₁ S' (fun u hu => hv₁_erase u (hS'sub hu))
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_of_adj G (insert v₁ S') hD0_conn z v₁ (mem_insert_self v₁ S') hv₁z.symm
    have hDne : D.Nonempty :=
      ⟨v₁, by dsimp only [D]; exact mem_insert_of_mem (mem_insert_self v₁ S')⟩
    let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
    have hUncov_sub : Uncov ⊆ {sx} := fun x hx => by
      have hxnotD : x ∉ D := (mem_sdiff.mp (mem_filter.mp hx).1).2
      have hxno : ∀ d ∈ D, ¬ G.Adj d x := (mem_filter.mp hx).2
      rcases hpart x with rfl | hxS | ⟨j, hxj⟩
      · exact absurd (mem_insert_self _ _) hxnotD
      · by_cases hxs : x = sx
        · rw [mem_singleton]; exact hxs
        · exfalso
          exact hxno v₁ (mem_insert_of_mem (mem_insert_self v₁ S'))
            (hv₁_erase x (mem_erase.mpr ⟨hxs, hxS⟩))
      · exfalso
        have hnz : ¬ G.Adj z x := fun h => hxno z (mem_insert_self _ _) h
        have hnv1 : ¬ G.Adj v₁ x := fun h => hxno v₁ (mem_insert_of_mem (mem_insert_self v₁ S')) h
        have hNsub : G.neighborFinset x ∩ S ⊆ S \ S' := by
          intro s hs
          refine mem_sdiff.mpr ⟨(mem_inter.mp hs).2, fun hs' => hxno s (mem_insert_of_mem (mem_insert_of_mem hs')) ?_⟩
          exact ((G.mem_neighborFinset x s).mp (mem_inter.mp hs).1).symm
        have hle3 : (G.neighborFinset x ∩ S).card ≤ 3 := by
          have h1 := card_le_card hNsub
          rw [hSc S' hS'] at h1; exact h1
        have hge := (hdegS_lb j x hxj).2 hnz
        have hbj := hfib3 j
        have hcard3 : (G.neighborFinset x ∩ S).card = 3 := by omega
        have hEq : G.neighborFinset x ∩ S = S \ S' :=
          eq_of_subset_of_card_le hNsub (by rw [hcard3, hSc S' hS'])
        have hxX : x ∈ X S' := mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hxj⟩, hnz, hnv1, hEq⟩
        rw [hX] at hxX
        exact notMem_empty x hxX
    have hUncov_le : Uncov.card ≤ 1 := (card_le_card hUncov_sub).trans (by rw [card_singleton])
    have habs := cds_absorption G hConn D hDne hD_conn
    have hV : Fintype.card V = 15 := by omega
    have hge10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
    have hge10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast hge10
    have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
    linarith
  -- step B: all `X S'` nonempty ⟹ pigeonhole into the unique 3-fiber
  have hne : ∀ S' ∈ P2, (X S').Nonempty := by
    intro S' hS'
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact stepA S' hS' h
  obtain ⟨S'₀, hS'₀⟩ : P2.Nonempty := by
    rw [← Finset.card_pos, hP2_card]; norm_num
  obtain ⟨x₀, hx₀⟩ := hne S'₀ hS'₀
  have hx₀' := mem_filter.mp hx₀
  obtain ⟨i₀, -, hx₀fib⟩ := Finset.mem_biUnion.mp hx₀'.1
  have hx₀_nz : ¬ G.Adj z x₀ := hx₀'.2.1
  have hx₀_eq : G.neighborFinset x₀ ∩ S = S \ S'₀ := hx₀'.2.2.2
  have hi₀_card : (fib i₀).card = 3 := by
    have hge := (hdegS_lb i₀ x₀ hx₀fib).2 hx₀_nz
    have hcard : (G.neighborFinset x₀ ∩ S).card = 3 := by rw [hx₀_eq]; exact hSc S'₀ hS'₀
    have hb := hfib3 i₀
    omega
  have huniq : ∀ j : Fin 6, (fib j).card = 3 → j = i₀ := by
    intro j hj
    by_contra hneji
    have hne' : i₀ ≠ j := Ne.symm hneji
    have hd : Disjoint ({i₀, j} : Finset (Fin 6)) (Finset.univ \ {i₀, j}) := Finset.disjoint_sdiff
    have hu : ({i₀, j} : Finset (Fin 6)) ∪ (Finset.univ \ {i₀, j}) = Finset.univ := by
      rw [Finset.union_comm]
      exact Finset.sdiff_union_of_subset (Finset.subset_univ _)
    have hsplit : ∑ k ∈ ({i₀, j} : Finset (Fin 6)) ∪ (Finset.univ \ {i₀, j}), (fib k).card =
        ∑ k ∈ ({i₀, j} : Finset (Fin 6)), (fib k).card +
          ∑ k ∈ (Finset.univ \ {i₀, j} : Finset (Fin 6)), (fib k).card := Finset.sum_union hd
    rw [hu] at hsplit
    have hpair : ∑ k ∈ ({i₀, j} : Finset (Fin 6)), (fib k).card = (fib i₀).card + (fib j).card :=
      Finset.sum_pair hne'
    rw [hpair] at hsplit
    have hcard4 : (Finset.univ \ {i₀, j} : Finset (Fin 6)).card = 4 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hne']
    have hrest : 4 ≤ ∑ k ∈ (Finset.univ \ {i₀, j} : Finset (Fin 6)), (fib k).card := by
      calc 4 = ∑ _k ∈ (Finset.univ \ {i₀, j} : Finset (Fin 6)), 1 := by
              rw [Finset.sum_const, hcard4]; simp
        _ ≤ ∑ k ∈ (Finset.univ \ {i₀, j} : Finset (Fin 6)), (fib k).card :=
              Finset.sum_le_sum (fun k _ => hfib_pos k)
    have hsum9 : ∑ i : Fin 6, (fib i).card = 9 := by rw [hsum_fib, hΔ5eq]
    omega
  have hXsub : ∀ S' ∈ P2, X S' ⊆ fib i₀ := by
    intro S' hS' x hx
    have hx' := mem_filter.mp hx
    obtain ⟨j, -, hxj⟩ := Finset.mem_biUnion.mp hx'.1
    have hjnz : ¬ G.Adj z x := hx'.2.1
    have hxeq : G.neighborFinset x ∩ S = S \ S' := hx'.2.2.2
    have hj3 : (fib j).card = 3 := by
      have hge := (hdegS_lb j x hxj).2 hjnz
      have hcard : (G.neighborFinset x ∩ S).card = 3 := by rw [hxeq]; exact hSc S' hS'
      have hb := hfib3 j
      omega
    have hji := huniq j hj3
    rwa [hji] at hxj
  have hdisjX : Set.PairwiseDisjoint (P2 : Set (Finset V)) X := by
    intro S₁ hS₁ S₂ hS₂ hne12
    change Disjoint (X S₁) (X S₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    apply hne12
    have h1 : G.neighborFinset x ∩ S = S \ S₁ := (mem_filter.mp hx₁).2.2.2
    have h2 : G.neighborFinset x ∩ S = S \ S₂ := (mem_filter.mp hx₂).2.2.2
    have heq : S \ S₁ = S \ S₂ := by rw [← h1, h2]
    ext a
    constructor
    · intro ha
      by_contra ha2
      have hamem : a ∈ S \ S₂ := mem_sdiff.mpr ⟨hP2_sub S₁ hS₁ ha, ha2⟩
      rw [← heq] at hamem
      exact (mem_sdiff.mp hamem).2 ha
    · intro ha
      by_contra ha1
      have hamem : a ∈ S \ S₁ := mem_sdiff.mpr ⟨hP2_sub S₂ hS₂ ha, ha1⟩
      rw [heq] at hamem
      exact (mem_sdiff.mp hamem).2 ha
  have hsumX : 6 ≤ ∑ S' ∈ P2, (X S').card := by
    calc 6 = ∑ _S' ∈ P2, 1 := by rw [Finset.sum_const, hP2_card]; simp
      _ ≤ ∑ S' ∈ P2, (X S').card :=
            Finset.sum_le_sum (fun S' hS' => Finset.card_pos.mpr (hne S' hS'))
  have hbi : (P2.biUnion X).card = ∑ S' ∈ P2, (X S').card := Finset.card_biUnion hdisjX
  have hle3 : (P2.biUnion X).card ≤ 3 := by
    have hsub : P2.biUnion X ⊆ fib i₀ := by
      intro x hx
      obtain ⟨S', hS', hx'⟩ := Finset.mem_biUnion.mp hx
      exact hXsub S' hS' hx'
    have h := card_le_card hsub
    rw [hi₀_card] at h
    exact h
  omega

/-- Under `Δ = 5` and `∀ i, |fib i| ≤ 3`, `sx` of a bad singleton **is** covered. -/
theorem S5_k5_red_allbad5_fib3_sxCovered (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (Δ : ℕ) (hn : Fintype.card V = 10 + Δ)
    (hLs : Ls G < 10) (S : Finset V) (hScard : S.card = 5)
    (fib : Fin 6 → Finset V)
    (hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S))
    (hsum_fib : ∑ i, (fib i).card = 4 + Δ)
    (hpart : ∀ (v : V), v = z ∨ v ∈ S ∨ ∃ i, v ∈ fib i)
    (hfib_pos : ∀ (i : Fin 6), 1 ≤ (fib i).card)
    (hdegS_lb : ∀ (i : Fin 6), ∀ v ∈ fib i, 5 - (fib i).card ≤ (G.neighborFinset v ∩ S).card ∧ (¬G.Adj z v → 6 - (fib i).card ≤ (G.neighborFinset v ∩ S).card))
    (hΔ5eq : Δ = 5)
    (hfib3 : ∀ (i : Fin 6), (fib i).card ≤ 3)
    (hzw_pos : ∃ j : Fin 6, (fib j).card = 1 ∧ ∃ w ∈ fib j, G.Adj z w)
    (hnohub : ¬ ∃ j₁ : Fin 6, (fib j₁).card = 1 ∧ ∃ w₁ ∈ fib j₁,
        (∀ s ∈ S, G.Adj w₁ s) ∧ G.Adj z w₁) :
    S5_k5_sxCovered G z S fib := by
  by_contra hc
  obtain ⟨j₁, hj₁_1, v₁, hv₁, hv₁z⟩ := hzw_pos
  have hnotfull : ¬ (∀ s ∈ S, G.Adj v₁ s) :=
    fun hall => hnohub ⟨j₁, hj₁_1, v₁, hv₁, hall, hv₁z⟩
  obtain ⟨sx, hsxS, hsx_nv⟩ : ∃ sx ∈ S, ¬ G.Adj v₁ sx := by
    by_contra h; push Not at h; exact hnotfull h
  have huncov : ∀ d ∈ insert z (insert v₁ (S.erase sx)), ¬ G.Adj d sx := by
    intro d hd
    by_contra hadj
    exact hc ⟨j₁, v₁, sx, hj₁_1, hv₁, hv₁z, hnotfull, hsxS, hsx_nv, d, hd, hadj⟩
  exact S5_k5_red_allbad5_fib3_sxunc G hConn z Δ hn hLs S hScard fib hdisj_zS hsum_fib
    hpart hfib_pos hdegS_lb hΔ5eq hfib3
    ⟨j₁, v₁, sx, hj₁_1, hv₁, hv₁z, hnotfull, hsxS, hsx_nv, huncov⟩

/-- `Δ = 4`, every fiber `≤ 2`, and `sx` covered ⟹ `False`
(`D = {z, v₁} ∪ S'`, `S' ⊆ S \ {sx}` a 2-subset containing the cover element `d`). -/
theorem S5_k5_red_allbad4_fib2_sx (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (Δ : ℕ) (hn : Fintype.card V = 10 + Δ)
    (hLs : Ls G < 10) (S : Finset V) (hScard : S.card = 5)
    (fib : Fin 6 → Finset V)
    (hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S))
    (hpart : ∀ (v : V), v = z ∨ v ∈ S ∨ ∃ i, v ∈ fib i)
    (hdegS_lb : ∀ (i : Fin 6), ∀ v ∈ fib i, 5 - (fib i).card ≤ (G.neighborFinset v ∩ S).card ∧ (¬G.Adj z v → 6 - (fib i).card ≤ (G.neighborFinset v ∩ S).card))
    (hΔ4eq : Δ = 4)
    (hfib2 : ∀ (i : Fin 6), (fib i).card ≤ 2)
    (hcov : S5_k5_sxCovered G z S fib) :
    False := by
  obtain ⟨j₁, v₁, sx, hj₁, hv₁, hv₁z, hnotfull, hsxS, hsx_nv, d, hdD6, hdsx⟩ := hcov
  have hv₁_bi : v₁ ∈ (Finset.univ : Finset (Fin 6)).biUnion fib :=
    Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ j₁, hv₁⟩
  have hNint_sub : G.neighborFinset v₁ ∩ S ⊆ S.erase sx := fun x hx =>
    mem_erase.mpr ⟨fun h => hsx_nv (h ▸ (G.mem_neighborFinset v₁ x).mp (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
  have hlow : 4 ≤ (G.neighborFinset v₁ ∩ S).card := by
    have h := (hdegS_lb j₁ v₁ hv₁).1; rw [hj₁] at h; omega
  have hSse_card : (S.erase sx).card = 4 := by rw [card_erase_of_mem hsxS, hScard]
  have hcard_le : (G.neighborFinset v₁ ∩ S).card ≤ 4 := by
    have h := card_le_card hNint_sub; rw [hSse_card] at h; exact h
  have hcard_eq : (G.neighborFinset v₁ ∩ S).card = 4 := le_antisymm hcard_le hlow
  have hNint_eq : G.neighborFinset v₁ ∩ S = S.erase sx :=
    eq_of_subset_of_card_le hNint_sub (by rw [hcard_eq, hSse_card])
  have hv₁_erase : ∀ s ∈ S.erase sx, G.Adj v₁ s := fun s hs => by
    have hmem : s ∈ G.neighborFinset v₁ ∩ S := hNint_eq ▸ hs
    exact (G.mem_neighborFinset v₁ s).mp (mem_inter.mp hmem).1
  obtain ⟨s₀, hs₀⟩ : (S.erase sx).Nonempty := by
    rw [← Finset.card_pos, hSse_card]; norm_num
  have hd_cases : d = z ∨ d ∈ S.erase sx := by
    rcases mem_insert.mp hdD6 with h1 | h2
    · exact Or.inl h1
    · rcases mem_insert.mp h2 with h2' | h3
      · exfalso; rw [h2'] at hdsx; exact hsx_nv hdsx
      · exact Or.inr h3
  obtain ⟨S', hS'erase, hS'card, hdS'⟩ :
      ∃ S' : Finset V, S' ⊆ S.erase sx ∧ S'.card = 2 ∧ (d = z ∨ d ∈ S') := by
    rcases hd_cases with hdz | hdS
    · have hpos : 0 < ((S.erase sx).erase s₀).card := by
        rw [card_erase_of_mem hs₀, hSse_card]; norm_num
      obtain ⟨s₁, hs₁⟩ := Finset.card_pos.mp hpos
      have hs₁er : s₁ ∈ S.erase sx := (mem_erase.mp hs₁).2
      have hs₁ne : s₁ ≠ s₀ := (mem_erase.mp hs₁).1
      refine ⟨insert s₀ {s₁}, ?_, ?_, Or.inl hdz⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact hs₀
        · rw [mem_singleton.mp hx']; exact hs₁er
      · rw [card_insert_of_notMem (by simpa using hs₁ne.symm), card_singleton]
    · have hpos : 0 < ((S.erase sx).erase d).card := by
        rw [card_erase_of_mem hdS, hSse_card]; norm_num
      obtain ⟨s₁, hs₁⟩ := Finset.card_pos.mp hpos
      have hs₁er : s₁ ∈ S.erase sx := (mem_erase.mp hs₁).2
      have hs₁ne : s₁ ≠ d := (mem_erase.mp hs₁).1
      refine ⟨insert d {s₁}, ?_, ?_, Or.inr (mem_insert_self d {s₁})⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact hdS
        · rw [mem_singleton.mp hx']; exact hs₁er
      · rw [card_insert_of_notMem (by simpa using hs₁ne.symm), card_singleton]
  have hS'S : S' ⊆ S := hS'erase.trans (erase_subset _ _)
  have hSc3 : (S \ S').card = 3 := by
    rw [Finset.card_sdiff, Finset.inter_comm, Finset.inter_eq_right.mpr hS'S, hScard, hS'card]
  let D : Finset V := insert z (insert v₁ S')
  have hD_card : D.card ≤ 4 := by
    dsimp only [D]
    have h1 := card_insert_le z (insert v₁ S')
    have h2 := card_insert_le v₁ S'
    have h3 : S'.card = 2 := hS'card
    omega
  have hD0_conn : (G.induce ((insert v₁ S' : Finset V) : Set V)).Connected :=
    connected_insert_star G v₁ S' (fun u hu => hv₁_erase u (hS'erase hu))
  have hD_conn : (G.induce (D : Set V)).Connected :=
    connected_insert_of_adj G (insert v₁ S') hD0_conn z v₁ (mem_insert_self v₁ S') hv₁z.symm
  have hDne : D.Nonempty :=
    ⟨v₁, by dsimp only [D]; exact mem_insert_of_mem (mem_insert_self v₁ S')⟩
  let Uncov := (Finset.univ \ D).filter (fun v => ∀ d' ∈ D, ¬ G.Adj d' v)
  have hdD : d ∈ D := by
    rcases hdS' with h | h
    · rw [h]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_insert_of_mem h)
  have hUncov_sub : Uncov ⊆ {sx} := fun x hx => by
    have hxnotD : x ∉ D := (mem_sdiff.mp (mem_filter.mp hx).1).2
    have hxno : ∀ d' ∈ D, ¬ G.Adj d' x := (mem_filter.mp hx).2
    rcases hpart x with rfl | hxS | ⟨j, hxj⟩
    · exact absurd (mem_insert_self _ _) hxnotD
    · by_cases hxs : x = sx
      · rw [mem_singleton]; exact hxs
      · exfalso
        exact hxno v₁ (mem_insert_of_mem (mem_insert_self v₁ S'))
          (hv₁_erase x (mem_erase.mpr ⟨hxs, hxS⟩))
    · exfalso
      have hnz : ¬ G.Adj z x := fun h => hxno z (mem_insert_self _ _) h
      have hNsub : G.neighborFinset x ∩ S ⊆ S \ S' := by
        intro s hs
        refine mem_sdiff.mpr ⟨(mem_inter.mp hs).2, fun hs' =>
          hxno s (mem_insert_of_mem (mem_insert_of_mem hs')) ?_⟩
        exact ((G.mem_neighborFinset x s).mp (mem_inter.mp hs).1).symm
      have hle3 : (G.neighborFinset x ∩ S).card ≤ 3 := by
        have h1 := card_le_card hNsub
        rw [hSc3] at h1; exact h1
      have hge := (hdegS_lb j x hxj).2 hnz
      have hbj := hfib2 j
      omega
  have hsx_notmem : sx ∉ Uncov := by
    intro hmem
    exact (mem_filter.mp hmem).2 d hdD hdsx
  have hUncov_empty : Uncov = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h1 := hUncov_sub hx
    rw [mem_singleton] at h1
    exact hsx_notmem (h1 ▸ hx)
  have habs := cds_absorption G hConn D hDne hD_conn
  have hV : Fintype.card V = 14 := by omega
  have hUncov0 : Uncov.card = 0 := by rw [hUncov_empty, card_empty]
  have hge10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
  have hge10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast hge10
  have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
  linarith

/-- Residual `allbad6` socket with `hnot2` strengthened to `¬ (Δ = 5 ∧ ∀ i, |fib i| ≤ 3)`
(the `Δ = 5`, fib3, `sx`-uncovered subcase is closed by `S5_k5_red_allbad5_fib3_sxunc`). -/
def S5_k5_sock_nobig_allbad6_red2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (Δ : ℕ) (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7)
    (hn : Fintype.card V = 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    Prop :=
  ∀
    (hΔ7' : Δ ≤ 7)
    (fib : Fin 6 → Finset V)
    (hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 6)) fib)
    (hunion_eq : Finset.univ.biUnion fib ∪ insert z S = Finset.univ)
    (hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S))
    (hsum_fib : ∑ i, (fib i).card = 4 + Δ)
    (hpart : ∀ (v : V), v = z ∨ v ∈ S ∨ ∃ i, v ∈ fib i)
    (hfib_pos : ∀ (i : Fin 6), 1 ≤ (fib i).card)
    (hdegS_lb : ∀ (i : Fin 6), ∀ v ∈ fib i, 5 - (fib i).card ≤ (G.neighborFinset v ∩ S).card ∧ (¬G.Adj z v → 6 - (fib i).card ≤ (G.neighborFinset v ∩ S).card))
    (hfull_of_S5 : ∀ (v : V), (G.neighborFinset v ∩ S).card = 5 → ∀ s ∈ S, G.Adj v s)
    (hS_sub_cov : ∀ S' ⊆ S, ∀ (v : V), 6 ≤ S'.card + (G.neighborFinset v ∩ S).card → ∃ s ∈ S', G.Adj s v)
    (hbig : ∀ (i : Fin 6), (fib i).card ≤ 4)
    (hzw_pos : ∃ j : Fin 6, (fib j).card = 1 ∧ ∃ w ∈ fib j, G.Adj z w)
    (hnohub : ¬ ∃ j₁ : Fin 6, (fib j₁).card = 1 ∧ ∃ w₁ ∈ fib j₁,
        (∀ s ∈ S, G.Adj w₁ s) ∧ G.Adj z w₁)
    (hΔ6 : Δ ≤ 6)
    (hnot1 : ¬ (Δ = 6 ∧ ∀ i : Fin 6, (fib i).card ≤ 3))
    (hnot2b : ¬ (Δ = 5 ∧ ∀ i : Fin 6, (fib i).card ≤ 3))
    (hnot3 : ¬ (Δ = 6 ∧ S5_k5_sxCovered G z S fib))
  , False

/-- The reduced socket `allbad6_red` follows from `allbad6_red2`. -/
theorem S5_k5_nobig_allbad6_red_of_red2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (Δ : ℕ) (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7)
    (hn : Fintype.card V = 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    S5_k5_sock_nobig_allbad6_red2 G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno →
    S5_k5_sock_nobig_allbad6_red G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno := by
  intro hred2 hΔ7' fib hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb
    hfull_of_S5 hS_sub_cov hbig hzw_pos hnohub hΔ6 hnot1 hnot2 hnot3
  by_cases h53 : Δ = 5 ∧ ∀ i : Fin 6, (fib i).card ≤ 3
  · exact absurd
      (S5_k5_red_allbad5_fib3_sxCovered G hConn z Δ hn hLs S hScard fib hdisj_zS hsum_fib
        hpart hfib_pos hdegS_lb h53.1 h53.2 hzw_pos hnohub)
      (fun hcov => hnot2 ⟨h53.1, h53.2, hcov⟩)
  · exact hred2 hΔ7' fib hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb
      hfull_of_S5 hS_sub_cov hbig hzw_pos hnohub hΔ6 hnot1 h53 hnot3

end WOWII190
