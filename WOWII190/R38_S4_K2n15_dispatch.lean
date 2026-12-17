import WOWII190.R38_S4_K2n15
import WOWII190.R38_S4_K2n15_345
import WOWII190.R38_S4_K2n15_extra

/-!
# `R38_S4_K2n15_dispatch.lean` — `k = 2`, `n = 15` final dispatcher

The three fibers are `≥ 2` and sum to `12`, so the multiset is one of
`(2,2,8)`, `(2,3,7)`, `(2,4,6)`, `(2,5,5)`, `(3,3,6)`, `(3,4,5)`, `(4,4,4)`.
Each case is closed by its `contra` theorem in `R38_S4_K2n15` (or in
`R38_S4_K2n15_345` for `(3,4,5)` with `s₁ ≁ s₂`), and the `(4,4,4)` `z`-near
`(s₁ ~ s₂)` sub-case by `R38_S4_K2n15_extra`.

0 sorry, no custom axioms, no `native_decide`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `k = 2`, `n = 15` dispatcher. The three fibers are `≥ 2` and sum to `12`, so the multiset is
`(2,2,8)`, `(2,3,7)`, `(2,4,6)`, `(2,5,5)`, `(3,3,6)`, `(3,4,5)` or `(4,4,4)`; each case reduces to
the corresponding `contra` theorem (with the `s₁ ~ s₂`, `z`-goodness, and double-vertex splits). -/
theorem delZ_s4_k2_n15_dispatch (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn15 : Fintype.card V = 15)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) : False := by
  classical
  obtain ⟨s1, s2, hs12_ne, hS_eq⟩ := Finset.card_eq_two.mp hS2
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hsum : ∑ i : Fin 3, (fib i).card = 12 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h12 : Fintype.card V - 1 - S.card = 12 := by omega
    simpa [fib] using h.trans h12
  have hge2 : ∀ i : Fin 3, 2 ≤ (fib i).card := fun i => by
    have hlb := delZ_s4_cutFiber_lb_s4 G z S hrest hzS f hf hno hS2 i
    omega
  have hsum_erase : ∀ i : Fin 3, ∑ t ∈ Finset.univ.erase i, (fib t).card = 12 - (fib i).card := fun i => by
    have h1 := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i)
    rw [hsum] at h1
    omega
  have hothers : ∀ i : Fin 3, ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ (fib j).card + (fib k).card = 12 - (fib i).card := fun i => by
    have herase_card : (Finset.univ.erase i).card = 2 := by
      rw [Finset.card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    obtain ⟨j, k, hjk, herase_eq⟩ := Finset.card_eq_two.mp herase_card
    have hj_er : j ∈ Finset.univ.erase i := by rw [herase_eq]; exact mem_insert_self _ _
    have hk_er : k ∈ Finset.univ.erase i := by rw [herase_eq]; exact mem_insert_of_mem (mem_singleton_self _)
    have hji : j ≠ i := (Finset.mem_erase.mp hj_er).1
    have hki : k ≠ i := (Finset.mem_erase.mp hk_er).1
    refine ⟨j, k, hji, hki, hjk, ?_⟩
    have hs := hsum_erase i
    rw [herase_eq] at hs
    have h2 : ∑ t ∈ ({j, k} : Finset (Fin 3)), (fib t).card = (fib j).card + (fib k).card := by
      rw [Finset.sum_insert (by intro h; exact hjk (Finset.mem_singleton.mp h))]
      simp
    rw [h2] at hs
    omega
  by_cases h8 : ∃ i : Fin 3, (fib i).card = 8
  · -- (2,2,8)
    obtain ⟨i, hi8⟩ := h8
    obtain ⟨j, k, hji, hki, hjk, hsum_jk⟩ := hothers i
    have hj2 : (fib j).card = 2 := by have := hge2 j; have := hge2 k; omega
    have hk2 : (fib k).card = 2 := by have := hge2 j; have := hge2 k; omega
    exact delZ_s4_k2_n15_228_contra G hConn z hrest hdz hLs hn15 S hzS hS2 f hf hno
      ⟨j, hj2⟩ ⟨i, hi8⟩
  · by_cases h7 : ∃ i : Fin 3, (fib i).card = 7
    · -- (2,3,7)
      obtain ⟨i, hi7⟩ := h7
      obtain ⟨j, k, hji, hki, hjk, hsum_jk⟩ := hothers i
      have hj2 := hge2 j; have hk2 := hge2 k
      have hjk_cards : ((fib j).card = 2 ∧ (fib k).card = 3) ∨ ((fib j).card = 3 ∧ (fib k).card = 2) := by omega
      rcases hjk_cards with ⟨hj2', hk3'⟩ | ⟨hj3', hk2'⟩
      · exact delZ_s4_k2_n15_237_contra G hConn z hrest hdz hLs hn15 S hzS hS2 f hf hno
          ⟨j, hj2'⟩ ⟨k, hk3'⟩ ⟨i, hi7⟩
      · exact delZ_s4_k2_n15_237_contra G hConn z hrest hdz hLs hn15 S hzS hS2 f hf hno
          ⟨k, hk2'⟩ ⟨j, hj3'⟩ ⟨i, hi7⟩
    · by_cases h6 : ∃ i : Fin 3, (fib i).card = 6
      · by_cases hs2 : ∃ i : Fin 3, (fib i).card = 2
        · -- (2,4,6)
          exact delZ_s4_k2_n15_246_contra G hConn z hrest hdz hLs hn15 S hzS hS2 f hf hno hs2 h6
        · -- (3,3,6)
          have hge3 : ∀ i : Fin 3, 3 ≤ (fib i).card := fun i => by
            have h := hge2 i
            have hne : (fib i).card ≠ 2 := fun h2 => hs2 ⟨i, h2⟩
            omega
          by_cases hs12 : G.Adj s1 s2
          · by_cases hz_good : ∃ w : V, G.Adj z w ∧ (G.Adj w s1 ∨ G.Adj w s2)
            · exact delZ_s4_k2_n15_336_s12good_contra G hConn z hrest hdz hLs hn15 S hzS hS2 f hf hno
                hge3 h6 s1 s2 hS_eq hs12 hz_good
            · have hz_nogood : ∀ w : V, G.Adj z w → ¬ (G.Adj w s1 ∨ G.Adj w s2) := by
                intro w hzw hws; exact hz_good ⟨w, hzw, hws⟩
              have hz_notS : ¬ (G.Adj z s1 ∨ G.Adj z s2) := by
                intro h
                rcases h with h1 | h2
                · exact hz_nogood s1 h1 (Or.inr hs12)
                · exact hz_nogood s2 h2 (Or.inl hs12.symm)
              exact delZ_s4_k2_n15_336_s12_nogood_contra G hConn z hrest hdz hLs hn15 S hzS hS2 f hf hno
                hge3 h6 s1 s2 hS_eq hs12 hz_notS hz_nogood
          · have hns12 : ¬ G.Adj s1 s2 := hs12
            obtain ⟨d, hd1, hd2⟩ := delZ_s4_k2_n15_336_double_vertex G z hrest hdz hn15 S hzS hS2 f hf hno
              hge3 h6 s1 s2 hS_eq hns12
            by_cases hz_near : G.Adj z d ∨ G.Adj z s1 ∨ G.Adj z s2 ∨ (∃ w : V, G.Adj z w ∧ (G.Adj w s1 ∨ G.Adj w s2))
            · exact delZ_s4_k2_n15_336_nots12_zconn_contra G hConn z hrest hdz hLs hn15 S hzS hS2 f hf hno
                hge3 h6 s1 s2 hS_eq d hd1 hd2 hz_near
            · have hz_far : ¬ G.Adj z d ∧ ¬ G.Adj z s1 ∧ ¬ G.Adj z s2 := by
                constructor
                · intro h; exact hz_near (Or.inl h)
                constructor
                · intro h; exact hz_near (Or.inr (Or.inl h))
                · intro h; exact hz_near (Or.inr (Or.inr (Or.inl h)))
              have hz_nogood : ∀ w : V, G.Adj z w → ¬ (G.Adj w s1 ∨ G.Adj w s2) := by
                intro w hzw hws; exact hz_near (Or.inr (Or.inr (Or.inr ⟨w, hzw, hws⟩)))
              exact delZ_s4_k2_n15_336_nots12_nogood_contra G hConn z hrest hdz hLs hn15 S hzS hS2 f hf hno
                hge3 h6 s1 s2 hS_eq d hd1 hd2 hz_far hz_nogood
      · -- no fiber of size 6,7,8
        have hle5 : ∀ i : Fin 3, (fib i).card ≤ 5 := fun i => by
          obtain ⟨j, k, hji, hki, hjk, hsum_jk⟩ := hothers i
          have := hge2 j; have := hge2 k
          have hno6 : (fib i).card ≠ 6 := fun h => h6 ⟨i, h⟩
          have hno7 : (fib i).card ≠ 7 := fun h => h7 ⟨i, h⟩
          have hno8 : (fib i).card ≠ 8 := fun h => h8 ⟨i, h⟩
          omega
        by_cases hs2 : ∃ i : Fin 3, (fib i).card = 2
        · -- (2,5,5)
          exact delZ_s4_k2_n15_255_contra G hConn z hrest hdz hLs hn15 S hzS hS2 f hf hno hs2 hle5
        · have hge3 : ∀ i : Fin 3, 3 ≤ (fib i).card := fun i => by
            have h := hge2 i
            have hne : (fib i).card ≠ 2 := fun h2 => hs2 ⟨i, h2⟩
            omega
          by_cases h5 : ∃ i : Fin 3, (fib i).card = 5
          · -- (3,4,5)
            by_cases hs12 : G.Adj s1 s2
            · by_cases hz_good : ∃ w : V, G.Adj z w ∧ (G.Adj w s1 ∨ G.Adj w s2)
              · exact delZ_s4_k2_n15_345_s12good_contra G hConn z hrest hdz hLs hn15 S hzS hS2 f hf hno
                  hge3 h5 hle5 s1 s2 hS_eq hs12 hz_good
              · have hz_nogood : ∀ w : V, G.Adj z w → ¬ (G.Adj w s1 ∨ G.Adj w s2) := by
                  intro w hzw hws; exact hz_good ⟨w, hzw, hws⟩
                have hz_notS : ¬ (G.Adj z s1 ∨ G.Adj z s2) := by
                  intro h
                  rcases h with h1 | h2
                  · exact hz_nogood s1 h1 (Or.inr hs12)
                  · exact hz_nogood s2 h2 (Or.inl hs12.symm)
                exact delZ_s4_k2_n15_345_s12_nogood_contra G hConn z hrest hdz hLs hn15 S hzS hS2 f hf hno
                  hge3 h5 hle5 s1 s2 hS_eq hs12 hz_notS hz_nogood
            · exact delZ_s4_k2_n15_345_nots12_contra G hConn z hrest hdz hLs hn15 S hzS hS2 f hf hno
                hge3 h5 hle5 s1 s2 hS_eq hs12
          · -- (4,4,4)
            have hno5 : ¬ ∃ i : Fin 3, (fib i).card = 5 := h5
            by_cases hs12 : G.Adj s1 s2
            · by_cases hz_near : G.Adj z s1 ∨ G.Adj z s2
              · exact delZ_s4_k2_n15_444_s12_znear_contra G hConn z hrest hdz hLs hn15 S hzS hS2 f hf hno
                  hge3 hno5 hle5 s1 s2 hS_eq hs12 hz_near
              · exact delZ_s4_k2_n15_444_contra G hConn z hrest hdz hLs hn15 S hzS hS2 f hf hno
                  hge3 hno5 hle5 s1 s2 hS_eq hs12 hz_near
            · exact delZ_s4_k2_n15_444_nots12_contra G hConn z hrest hdz hLs hn15 S hzS hS2 f hf hno
                hge3 hno5 hle5 s1 s2 hS_eq hs12

end WOWII190
