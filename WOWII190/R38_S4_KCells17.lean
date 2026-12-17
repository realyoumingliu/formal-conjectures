import WOWII190.R38_S4_KCells16

/-!
# `R38_S4_KCells17.lean` — `s = 4`, `k >= 3`, `hTdisc`: the `n = 11`, `|S| = 4` cell (part 1)

Structural layer for the `n = 11`, `|S| = 4` cell of the `hTdisc` socket
(see `STATUS_S4_KCells.md`, milestones 15/16):

* `s4w17_singleton_nt_le4` — a vertex of a **singleton** fibre has `<= 4` neighbours in
  `T = S ∪ {z}` (otherwise `{v, t1, t2}` is a connected dominating `3`-set);
* `s4w17_singleton_miss` — hence it misses a **unique** `μ ∈ T`:
  `G.Adj v t ↔ t ≠ μ` for `t ∈ T`, and `G.degree v = 4`;
* `s4w17_pair_nt_ge3` — a vertex of the **double** fibre has `>= 3` neighbours in `T`.

No `sorry`, no `native_decide`, no new axioms.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 0. Helpers -/

private lemma s4y_mem_closedN_comm (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    x ∈ closedN G y ↔ y ∈ closedN G x := by
  simp only [closedN, mem_insert, G.mem_neighborFinset]
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr h.symm
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr h.symm

private lemma s4y_conn_singleton (G : SimpleGraph V) (x : V) :
    IsConnectedSet G ({x} : Finset V) := by
  refine ⟨⟨x, Finset.mem_singleton_self x⟩, ?_⟩
  intro u hu v hv
  rw [Finset.mem_singleton] at hu hv
  subst hu
  subst hv
  exact ⟨SimpleGraph.Walk.nil, by simp⟩

private lemma s4y_conn_triple (G : SimpleGraph V) {w t1 t2 : V}
    (h1 : G.Adj w t1) (h2 : G.Adj w t2) :
    IsConnectedSet G ({w, t1, t2} : Finset V) := by
  have hset : ({w, t1, t2} : Finset V) = insert t2 (insert t1 {w}) := by
    ext x
    simp only [mem_insert, mem_singleton]
    tauto
  rw [hset]
  have h0 : IsConnectedSet G ({w} : Finset V) := s4y_conn_singleton G w
  have h1' : IsConnectedSet G (insert t1 {w}) :=
    isConnectedSet_insert_of_adj G h0 (Finset.mem_singleton_self w) h1.symm
  exact isConnectedSet_insert_of_adj G h1'
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)) h2.symm

private lemma s4y_triple_card {w t1 t2 : V} (hw1 : w ≠ t1) (hw2 : w ≠ t2) (h12 : t1 ≠ t2) :
    ({w, t1, t2} : Finset V).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hw1, hw2]),
    Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]

private lemma s4y_fiber_mem (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (i : Fin k) (v : V)
    (hv : v ∈ delZ_s4_cutFiber z S f i) :
    ∃ h : v ≠ z ∧ v ∉ S, f ⟨v, h⟩ = i := by
  simpa [delZ_s4_cutFiber] using hv

private lemma s4y_fiber_notT (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (i : Fin k) (v : V)
    (hv : v ∈ delZ_s4_cutFiber z S f i) : v ≠ z ∧ v ∉ S := by
  obtain ⟨h, _⟩ := s4y_fiber_mem z S f i v hv
  exact h

private lemma s4y_mem_fiber (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (i : Fin k) (v : V)
    (h : v ≠ z ∧ v ∉ S) (hf : f ⟨v, h⟩ = i) : v ∈ delZ_s4_cutFiber z S f i := by
  simp only [delZ_s4_cutFiber, mem_filter]
  exact ⟨Finset.mem_univ v, h, hf⟩

/-! ### 1. `(A)`: singleton fibres have exactly `4` `T`-neighbours -/

theorem s4w17_singleton_nt_le4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hLs : Ls G < 8) (hn : Fintype.card V = 11)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (v : V) (hvz : v ≠ z) (hvS : v ∉ S)
    (hi : (delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩)).card = 1) :
    (G.neighborFinset v ∩ (S ∪ {z})).card ≤ 4 := by
  classical
  by_contra hcon
  push_neg at hcon
  have hge : 4 ≤ (G.neighborFinset v ∩ (S ∪ {z})).card :=
    s4w16_singleton_nT G z hrest S hzS f hno v hvz hvS hi
  have hle : (G.neighborFinset v ∩ (S ∪ {z})).card ≤ 5 := s4w16_nT_le5 G z S hzS hS4 v
  have hcard5 : (G.neighborFinset v ∩ (S ∪ {z})).card = 5 := by omega
  have hNsub : G.neighborFinset v ∩ (S ∪ {z}) ⊆ S ∪ {z} := Finset.inter_subset_right
  have hT5 : (S ∪ {z} : Finset V).card = 5 := s4w_T_card z S hzS hS4
  have hNeq : G.neighborFinset v ∩ (S ∪ {z}) = S ∪ {z} :=
    Finset.eq_of_subset_of_card_le hNsub (by rw [hT5]; exact le_of_eq hcard5.symm)
  have hvT : ∀ t ∈ (S ∪ {z} : Finset V), G.Adj v t := by
    intro t ht
    have htN : t ∈ G.neighborFinset v ∩ (S ∪ {z}) := hNeq.symm ▸ ht
    exact (G.mem_neighborFinset v t).mp (Finset.mem_inter.mp htN).1
  obtain ⟨i0, hi0card, hi0one⟩ := s4w16_fiber_multiset G z hrest S hzS hS4 f hf hno hn
  have hvi0 : f ⟨v, hvz, hvS⟩ ≠ i0 := by
    intro h
    have h1 : (delZ_s4_cutFiber z S f i0).card = 1 := by
      rw [← h]; exact hi
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (delZ_s4_cutFiber z S f i0).card)
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_erase_of_mem hp, hi0card])
  have hFpq : delZ_s4_cutFiber z S f i0 = insert p {q} := by
    rw [← Finset.insert_erase hp, hq]
  have hqT : q ≠ z ∧ q ∉ S := by
    have hqmem : q ∈ delZ_s4_cutFiber z S f i0 := by
      rw [hFpq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
    exact s4y_fiber_notT z S f i0 q hqmem
  have hpT : p ≠ z ∧ p ∉ S := s4y_fiber_notT z S f i0 p hp
  set P : Finset V := G.neighborFinset p ∩ (S ∪ {z}) with hPdef
  set Q : Finset V := G.neighborFinset q ∩ (S ∪ {z}) with hQdef
  set T : Finset V := S ∪ {z} with hTdef
  have hPsub : P ⊆ T := Finset.inter_subset_right
  have hQsub : Q ⊆ T := Finset.inter_subset_right
  have hPge : 3 ≤ P.card := by
    obtain ⟨hh, hfp⟩ := s4y_fiber_mem z S f i0 p hp
    have hfib : delZ_s4_cutFiber z S f (f ⟨p, hh⟩) = delZ_s4_cutFiber z S f i0 := by rw [hfp]
    have h1 := s4w16_fiber_nT_ge G z hrest S hzS f hno p hh.1 hh.2
    rw [hfib, hi0card] at h1
    exact h1
  have hQge : 3 ≤ Q.card := by
    have hqmem : q ∈ delZ_s4_cutFiber z S f i0 := by
      rw [hFpq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
    obtain ⟨hh, hfq⟩ := s4y_fiber_mem z S f i0 q hqmem
    have hfib : delZ_s4_cutFiber z S f (f ⟨q, hh⟩) = delZ_s4_cutFiber z S f i0 := by rw [hfq]
    have h1 := s4w16_fiber_nT_ge G z hrest S hzS f hno q hh.1 hh.2
    rw [hfib, hi0card] at h1
    exact h1
  have hinter : (P ∩ Q).Nonempty := by
    have hcard : 1 ≤ (P ∩ Q).card := by
      have h := Finset.card_union_add_card_inter P Q
      have h2 : (P ∪ Q).card ≤ T.card := Finset.card_le_card (Finset.union_subset hPsub hQsub)
      rw [hT5] at h2
      omega
    exact Finset.card_pos.mp hcard
  obtain ⟨t1, ht1⟩ := hinter
  have ht1P : t1 ∈ P := (Finset.mem_inter.mp ht1).1
  have ht1Q : t1 ∈ Q := (Finset.mem_inter.mp ht1).2
  have ht1T : t1 ∈ T := hPsub ht1P
  have ht1p : G.Adj p t1 := (G.mem_neighborFinset p t1).mp (Finset.mem_inter.mp ht1P).1
  have ht1q : G.Adj q t1 := (G.mem_neighborFinset q t1).mp (Finset.mem_inter.mp ht1Q).1
  have hQtwo : ∃ t2 ∈ Q, t2 ≠ t1 := by
    by_contra hc
    push_neg at hc
    have hsub : Q ⊆ {t1} := by
      intro x hx
      rw [Finset.mem_singleton]
      exact hc x hx
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega
  obtain ⟨t2, ht2Q, ht2ne⟩ := hQtwo
  have ht2T : t2 ∈ T := hQsub ht2Q
  have ht2q : G.Adj q t2 := (G.mem_neighborFinset q t2).mp (Finset.mem_inter.mp ht2Q).1
  have hv1 : G.Adj v t1 := hvT t1 ht1T
  have hv2 : G.Adj v t2 := hvT t2 ht2T
  have hvT_not : v ∉ S ∪ {z} := by
    intro h
    rcases Finset.mem_union.mp h with h1 | h1
    · exact hvS h1
    · exact hvz (Finset.mem_singleton.mp h1)
  have hv1ne : v ≠ t1 := fun h => hvT_not (h ▸ ht1T)
  have hv2ne : v ≠ t2 := fun h => hvT_not (h ▸ ht2T)
  have hdom : IsDomSet G ({v, t1, t2} : Finset V) := by
    intro x
    by_cases hxT : x ∈ S ∪ {z}
    · exact ⟨v, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem ((G.mem_neighborFinset x v).mpr (hvT x hxT).symm)⟩
    · have hxz : x ≠ z := fun h => hxT (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
      have hxS : x ∉ S := fun h => hxT (Finset.mem_union_left _ h)
      by_cases hxv : x = v
      · exact ⟨v, Finset.mem_insert_self _ _, by rw [← hxv]; exact Finset.mem_insert_self x _⟩
      · by_cases hxf : f ⟨x, hxz, hxS⟩ = i0
        · have hxmem : x ∈ delZ_s4_cutFiber z S f i0 := s4y_mem_fiber z S f i0 x ⟨hxz, hxS⟩ hxf
          rw [hFpq] at hxmem
          rcases Finset.mem_insert.mp hxmem with hxp | hxq
          · subst hxp
            exact ⟨t1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
              Finset.mem_insert_of_mem ((G.mem_neighborFinset x t1).mpr ht1p)⟩
          · rw [Finset.mem_singleton] at hxq
            subst hxq
            exact ⟨t2, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
              Finset.mem_insert_of_mem ((G.mem_neighborFinset x t2).mpr ht2q)⟩
        · have hi1 : (delZ_s4_cutFiber z S f (f ⟨x, hxz, hxS⟩)).card = 1 := hi0one _ hxf
          have hx4 : 4 ≤ (G.neighborFinset x ∩ (S ∪ {z})).card :=
            s4w16_singleton_nT G z hrest S hzS f hno x hxz hxS hi1
          have hhit : t1 ∈ G.neighborFinset x ∩ (S ∪ {z}) ∨ t2 ∈ G.neighborFinset x ∩ (S ∪ {z}) := by
            by_contra hc
            push_neg at hc
            obtain ⟨hc1, hc2⟩ := hc
            have hsub2 : G.neighborFinset x ∩ (S ∪ {z}) ⊆ ((S ∪ {z}).erase t1).erase t2 := by
              intro w hw
              have hwT : w ∈ S ∪ {z} := (Finset.mem_inter.mp hw).2
              rw [Finset.mem_erase]
              refine ⟨?_, ?_⟩
              · intro hwt2
                exact hc2 (hwt2 ▸ hw)
              · rw [Finset.mem_erase]
                exact ⟨fun hwt1 => hc1 (hwt1 ▸ hw), hwT⟩
            have ht2mem : t2 ∈ (S ∪ {z}).erase t1 := Finset.mem_erase.mpr ⟨ht2ne, ht2T⟩
            have hcard : (((S ∪ {z}).erase t1).erase t2).card = 3 := by
              rw [Finset.card_erase_of_mem ht2mem, Finset.card_erase_of_mem ht1T, hT5]
            have := Finset.card_le_card hsub2
            omega
          rcases hhit with h | h
          · exact ⟨t1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
              Finset.mem_insert_of_mem (Finset.mem_inter.mp h).1⟩
          · exact ⟨t2, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
              Finset.mem_insert_of_mem (Finset.mem_inter.mp h).1⟩
  have hD3 : ({v, t1, t2} : Finset V).card = 3 := s4y_triple_card hv1ne hv2ne (Ne.symm ht2ne)
  exact s4w16_cds3_contra G hLs hn ({v, t1, t2} : Finset V) (by rw [hD3]) (s4y_conn_triple G hv1 hv2) hdom

/-! ### 2. `(A')`: the unique miss `μ` of a singleton fibre vertex -/

theorem s4w17_singleton_miss (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hLs : Ls G < 8) (hn : Fintype.card V = 11)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (v : V) (hvz : v ≠ z) (hvS : v ∉ S)
    (hi : (delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩)).card = 1) :
    ∃ μ : V, μ ∈ S ∪ {z} ∧ (∀ t ∈ (S ∪ {z} : Finset V), G.Adj v t ↔ t ≠ μ)
      ∧ G.degree v = 4 := by
  classical
  set N : Finset V := G.neighborFinset v ∩ (S ∪ {z}) with hNdef
  have hNsub : N ⊆ S ∪ {z} := Finset.inter_subset_right
  have hT5 : (S ∪ {z} : Finset V).card = 5 := s4w_T_card z S hzS hS4
  have hN4 : N.card = 4 := by
    have h0 : N.card = (G.neighborFinset v ∩ (S ∪ {z})).card := rfl
    have h1 := s4w16_singleton_nT G z hrest S hzS f hno v hvz hvS hi
    have h2 := s4w17_singleton_nt_le4 G z hrest hLs hn S hzS hS4 f hf hno v hvz hvS hi
    omega
  have hssub : N ⊂ S ∪ {z} := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hNsub, ?_⟩
    intro hEq
    rw [hEq, hT5] at hN4
    omega
  obtain ⟨μ, hμT, hμN⟩ := Finset.exists_of_ssubset hssub
  refine ⟨μ, hμT, ?_, ?_⟩
  · intro t ht
    constructor
    · intro hadj hEq
      exact hμN (by
        rw [hNdef, Finset.mem_inter]
        exact ⟨(G.mem_neighborFinset v μ).mpr (hEq ▸ hadj), hμT⟩)
    · intro hne
      by_contra hna
      have htN : t ∉ N := fun h => hna ((G.mem_neighborFinset v t).mp (Finset.mem_inter.mp h).1)
      have hsub2 : insert μ (insert t N) ⊆ S ∪ {z} := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hμT
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ht
        · exact hNsub hx
      have hcard2 : (insert μ (insert t N)).card = 6 := by
        have h1 : μ ∉ insert t N := by
          intro h
          rcases Finset.mem_insert.mp h with hmt | hmN
          · exact hne hmt.symm
          · exact hμN hmN
        have h2 : t ∉ N := htN
        rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, hN4]
      have := Finset.card_le_card hsub2
      rw [hcard2, hT5] at this
      omega
  · have hvmem : v ∈ delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩) :=
      s4y_mem_fiber z S f (f ⟨v, hvz, hvS⟩) v ⟨hvz, hvS⟩ rfl
    have hdeg := s4w16_singleton_deg_eq G z S hzS f hno (f ⟨v, hvz, hvS⟩) hi v hvmem
    rw [hdeg]; exact hN4

/-! ### 3. The double fibre: `T`-neighbourhood of size `>= 3` -/

theorem s4w17_pair_nt_ge3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (i0 : Fin (S.card + 1)) (p : V)
    (hpcard : (delZ_s4_cutFiber z S f i0).card = 2)
    (hp : p ∈ delZ_s4_cutFiber z S f i0) :
    3 ≤ (G.neighborFinset p ∩ (S ∪ {z})).card := by
  obtain ⟨h, hfp⟩ := s4y_fiber_mem z S f i0 p hp
  have hfib : delZ_s4_cutFiber z S f (f ⟨p, h⟩) = delZ_s4_cutFiber z S f i0 := by rw [hfp]
  have h1 := s4w16_fiber_nT_ge G z hrest S hzS f hno p h.1 h.2
  rw [hfib, hpcard] at h1
  omega

#print axioms WOWII190.s4w17_singleton_nt_le4
#print axioms WOWII190.s4w17_singleton_miss
#print axioms WOWII190.s4w17_pair_nt_ge3

end WOWII190
