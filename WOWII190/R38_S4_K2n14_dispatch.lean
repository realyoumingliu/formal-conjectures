import WOWII190.DelZ_S4_11to16_NonTough
import WOWII190.R38_S4_FiberDelta
import WOWII190.R38_S4_K2n14
import WOWII190.R38_S4_K2n14_size6

/- Scratch dispatcher: `k = 2`, `n = 14`, all five fiber multisets. -/

noncomputable section
namespace WOWII190
open SimpleGraph Finset Classical
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `k = 2`, `n = 14` dispatcher. The three fibers are `≥ 2` and sum to `11`, so the multiset is
`(2,2,7)`, `(2,3,6)`, `(2,4,5)`, `(3,3,5)` or `(3,4,4)`; each case reduces to the corresponding
contra theorem (with the `s₁~s₂` split for the last two). -/
theorem delZ_s4_k2_n14_dispatch (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn14 : Fintype.card V = 14)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) : False := by
  classical
  obtain ⟨s1, s2, hs12_ne, hS_eq⟩ := Finset.card_eq_two.mp hS2
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hsum : ∑ i : Fin 3, (fib i).card = 11 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h11 : Fintype.card V - 1 - S.card = 11 := by omega
    simpa [fib] using h.trans h11
  have hge2 : ∀ i : Fin 3, 2 ≤ (fib i).card := fun i => by
    have hlb := delZ_s4_cutFiber_lb_s4 G z S hrest hzS f hf hno hS2 i
    omega
  have hsum_erase : ∀ i : Fin 3, ∑ t ∈ Finset.univ.erase i, (fib t).card = 11 - (fib i).card := fun i => by
    have h1 := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i)
    rw [hsum] at h1
    omega
  have hothers : ∀ i : Fin 3, ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ (fib j).card + (fib k).card = 11 - (fib i).card := fun i => by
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
  by_cases hsmall : ∃ i : Fin 3, (fib i).card = 2
  · -- some size-2 fiber exists
    by_cases htwo2 : ∃ i j : Fin 3, i ≠ j ∧ (fib i).card = 2 ∧ (fib j).card = 2
    · exact delZ_s4_k2_n14_227_contra G hConn z hrest hdz hLs hn14 S hzS hS2 f hf hno htwo2
    · -- exactly one size-2 fiber
      by_cases hbig6 : ∃ i : Fin 3, (fib i).card = 6
      · exact delZ_s4_k2_n14_236_contra G hConn z hrest hdz hLs hn14 S hzS hS2 f hf hno hsmall hbig6
      · -- (2,4,5)
        have hle5 : ∀ i : Fin 3, (fib i).card ≤ 5 := fun i => by
          by_contra h; push_neg at h
          have hcard_ge6 : 6 ≤ (fib i).card := by omega
          obtain ⟨j, k, hji, hki, hjk, hsum_jk⟩ := hothers i
          have hj2 := hge2 j; have hk2 := hge2 k
          have h4 : 4 ≤ (fib j).card + (fib k).card := by omega
          rw [hsum_jk] at h4
          have hcard_le7 : (fib i).card ≤ 7 := by omega
          by_cases hcard6 : (fib i).card = 6
          · exact hbig6 ⟨i, hcard6⟩
          · have hcard7 : (fib i).card = 7 := by omega
            have hsum_jk4 : (fib j).card + (fib k).card = 4 := by omega
            have hj2' : (fib j).card = 2 := by omega
            have hk2' : (fib k).card = 2 := by omega
            exact htwo2 ⟨j, k, hjk, hj2', hk2'⟩
        exact delZ_s4_k2_n14_245_contra G hConn z hrest hdz hLs hn14 S hzS hS2 f hf hno hsmall hle5
  · -- no size-2 fiber: all ≥ 3
    have hge3 : ∀ i : Fin 3, 3 ≤ (fib i).card := fun i => by
      have hge := hge2 i
      have hne : (fib i).card ≠ 2 := fun h => hsmall ⟨i, h⟩
      omega
    by_cases hi5 : ∃ i : Fin 3, (fib i).card = 5
    · -- (3,3,5)
      by_cases hs12 : G.Adj s1 s2
      · by_cases hz_good : ∃ w : V, G.Adj z w ∧ (G.Adj w s1 ∨ G.Adj w s2)
        · exact delZ_s4_k2_n14_335_s12good_contra G hConn z hrest hdz hLs hn14 S hzS hS2 f hf hno hge3 hi5 s1 s2 hS_eq hs12 hz_good
        · have hz_nogood : ∀ w : V, G.Adj z w → ¬ (G.Adj w s1 ∨ G.Adj w s2) := by
            intro w hzw hws; exact hz_good ⟨w, hzw, hws⟩
          have hz_notS : ¬ (G.Adj z s1 ∨ G.Adj z s2) := by
            intro h
            rcases h with hzs1 | hzs2
            · exact hz_good ⟨s1, hzs1, Or.inr hs12⟩
            · exact hz_good ⟨s2, hzs2, Or.inl hs12.symm⟩
          exact delZ_s4_k2_n14_335_s12_nogood_contra G hConn z hrest hdz hLs hn14 S hzS hS2 f hf hno hge3 hi5 s1 s2 hS_eq hs12 hz_notS hz_nogood
      · have hns12 : ¬ G.Adj s1 s2 := hs12
        obtain ⟨d, hdfib, hd1, hd2⟩ := delZ_s4_k2_n14_335_double_vertex G z hrest hdz hn14 S hzS hS2 f hf hno hge3 hi5 s1 s2 hS_eq hns12
        by_cases hz_near : G.Adj z d ∨ G.Adj z s1 ∨ G.Adj z s2 ∨ (∃ w : V, G.Adj z w ∧ (G.Adj w s1 ∨ G.Adj w s2))
        · exact delZ_s4_k2_n14_335_nots12_zconn_contra G hConn z hrest hdz hLs hn14 S hzS hS2 f hf hno hge3 hi5 s1 s2 hS_eq d hd1 hd2 hz_near
        · have hz_far : ¬ G.Adj z d ∧ ¬ G.Adj z s1 ∧ ¬ G.Adj z s2 := by
            constructor
            · intro h; exact hz_near (Or.inl h)
            constructor
            · intro h; exact hz_near (Or.inr (Or.inl h))
            · intro h; exact hz_near (Or.inr (Or.inr (Or.inl h)))
          have hz_nogood : ∀ w : V, G.Adj z w → ¬ (G.Adj w s1 ∨ G.Adj w s2) := by
            intro w hzw hws; exact hz_near (Or.inr (Or.inr (Or.inr ⟨w, hzw, hws⟩)))
          exact delZ_s4_k2_n14_335_nots12_nogood_contra G hConn z hrest hdz hLs hn14 S hzS hS2 f hf hno hge3 hi5 s1 s2 hS_eq d hd1 hd2 hz_far hz_nogood
    · -- (3,4,4)
      have hle4 : ∀ i : Fin 3, (fib i).card ≤ 4 := fun i => by
        by_contra h; push_neg at h
        have hcard_ge5 : 5 ≤ (fib i).card := by omega
        obtain ⟨j, k, hji, hki, hjk, hsum_jk⟩ := hothers i
        have hj3 := hge3 j; have hk3 := hge3 k
        have h6 : 6 ≤ (fib j).card + (fib k).card := by omega
        rw [hsum_jk] at h6
        have hcard5 : (fib i).card = 5 := by omega
        exact hi5 ⟨i, hcard5⟩
      by_cases hs12 : G.Adj s1 s2
      · by_cases hz_good : ∃ w : V, G.Adj z w ∧ (G.Adj w s1 ∨ G.Adj w s2)
        · exact delZ_s4_k2_n14_344_s12good_contra G hConn z hrest hdz hLs hn14 S hzS hS2 f hf hno hge3 hle4 s1 s2 hS_eq hs12 hz_good
        · have hz_nogood : ∀ w : V, G.Adj z w → ¬ (G.Adj w s1 ∨ G.Adj w s2) := by
            intro w hzw hws; exact hz_good ⟨w, hzw, hws⟩
          exact delZ_s4_k2_n14_344_s12_nogood_contra G hConn z hrest hdz hLs hn14 S hzS hS2 f hf hno hge3 hle4 s1 s2 hS_eq hs12 hz_nogood
      · have hns12 : ¬ G.Adj s1 s2 := hs12
        by_cases hz_near : G.Adj z s1 ∨ G.Adj z s2 ∨ (∃ w : V, G.Adj z w ∧ (G.Adj w s1 ∨ G.Adj w s2))
        · exact delZ_s4_k2_n14_344_nots12_zconn_contra G hConn z hrest hdz hLs hn14 S hzS hS2 f hf hno hge3 hle4 s1 s2 hS_eq hns12 hz_near
        · have hz_far : ¬ G.Adj z s1 ∧ ¬ G.Adj z s2 := by
            constructor
            · intro h; exact hz_near (Or.inl h)
            · intro h; exact hz_near (Or.inr (Or.inl h))
          have hz_nogood : ∀ w : V, G.Adj z w → ¬ (G.Adj w s1 ∨ G.Adj w s2) := by
            intro w hzw hws; exact hz_near (Or.inr (Or.inr ⟨w, hzw, hws⟩))
          exact delZ_s4_k2_n14_344_nots12_nogood_contra G hConn z hrest hdz hLs hn14 S hzS hS2 f hf hno hge3 hle4 s1 s2 hS_eq hns12 hz_far hz_nogood

end WOWII190
