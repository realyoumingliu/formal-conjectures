import WOWII190.R38_S5_fix1

set_option maxHeartbeats 1000000

/-!
# R38_S5_d6b.lean — `S5_k5_sock_d6b` is **closed** (no socket hypothesis left)

The k = 5 socket `S5_k5_sock_d6b` (`R38_S5_fix1.lean`) hands us, among the fibre
data, a vertex `v` of a non-big fibre together with two distinct vertices
`s₁, s₂ ∈ U` adjacent to `v` and two distinct vertices `r₁, r₂ ∈ U`
non-adjacent to `v`, plus `hsing_U3 : ∀ v ∈ fib i (i ≠ i_big), 3 ≤ |N(v) ∩ U|`.

Since `|U| = 4` and `s₁, s₂, r₁, r₂` are pairwise distinct (non-adjacency to
`r₁, r₂` vs adjacency to `s₁, s₂` forces `sⱼ ≠ rⱼ`), we get `U = {s₁, s₂, r₁, r₂}`,
hence `N(v) ∩ U ⊆ {s₁, s₂}`, i.e. `|N(v) ∩ U| ≤ 2 < 3`.  Contradiction.

No `sorry` / `native_decide` / new axioms.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem S5_k5_sock_d6b_proved (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected) (z : V)
    (Δ : ℕ) (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7) (hn : Fintype.card V = 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v) (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    S5_k5_sock_d6b G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno := by
  intro fib hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb hfull_of_S5 hS_sub_cov
    hex_i1 i_big hfib_big hΔ67 S1 hS1_ge4 hoth_le2 hex_2 hall1 hfib_eq j hj w hw s hs hwz hwS
    hfw hj1 hwz_adj hfib_j_eq hNw_sub hNw_eq hz_nint hcard_int hdegw hS_int_bounds hne5 hS_int4
    hsdiff s_star hs_star hs_starS U hU_card hNw_int_eq hNw_eq2 hwU hwz_adj' hS_fib_disj
    close_cds A hzA hwA hU_sub_A hA_conn hΔ7ne hfib6 hfib5 hS_eq hU_sub_S hfib_hit hsing_U3
    hsing_U_drop1 hsing_U_drop2 hstar_A hs_star_nz hs_star_nw hs_star_nU v hsv hv_nbig jv hvjv
    hjv_ne hvs hv_U_ge2 hNvU_pos s₁ hs₁ hs₁U hvs₁ hNvU_er s₂ hs₂ hs₂U hvs₂ hs₁s₂ hsing_U2 hw12
    hB hZ hsing_Uset2 huniv hF_ge2 r₁ hr₁U r₂ hr₂U hr₁r₂ htr hvr

  -- ### Step 1: `s₁, s₂, r₁, r₂` are four distinct vertices of `U`, so `U = {s₁, s₂, r₁, r₂}`
  have hvr1 : ¬ G.Adj v r₁ := fun h => hvr (Or.inl h)
  have hvr2 : ¬ G.Adj v r₂ := fun h => hvr (Or.inr h)
  have hsr1 : s₁ ≠ r₁ := fun h => hvr1 (h ▸ hvs₁)
  have hsr2 : s₁ ≠ r₂ := fun h => hvr2 (h ▸ hvs₁)
  have hsr1' : s₂ ≠ r₁ := fun h => hvr1 (h ▸ hvs₂)
  have hsr2' : s₂ ≠ r₂ := fun h => hvr2 (h ▸ hvs₂)
  have hsubU : ({s₁, s₂, r₁, r₂} : Finset V) ⊆ U := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with h | h | h | h
    · rw [h]; exact hs₁U
    · rw [h]; exact hs₂U
    · rw [h]; exact hr₁U
    · rw [h]; exact hr₂U
  have hcard4 : ({s₁, s₂, r₁, r₂} : Finset V).card = 4 := by
    rw [card_insert_of_notMem (by simp [hs₁s₂, hsr1, hsr2]),
        card_insert_of_notMem (by simp [hsr1', hsr2']),
        card_insert_of_notMem (by simp [hr₁r₂]), card_singleton]
  have hU_eq : U = ({s₁, s₂, r₁, r₂} : Finset V) :=
    (eq_of_subset_of_card_le hsubU (by rw [hcard4]; omega)).symm

  -- ### Step 2: `N(v) ∩ U ⊆ {s₁, s₂}`
  have hcard2 : ({s₁, s₂} : Finset V).card = 2 := by
    rw [card_insert_of_notMem (by simp [hs₁s₂]), card_singleton]
  have hNvU_sub : G.neighborFinset v ∩ U ⊆ ({s₁, s₂} : Finset V) := by
    intro x hx
    obtain ⟨hxN, hxU⟩ := mem_inter.mp hx
    have hadj : G.Adj v x := (G.mem_neighborFinset v x).mp hxN
    have hxU' : x ∈ ({s₁, s₂, r₁, r₂} : Finset V) := by
      rw [← hU_eq]; exact hxU
    simp only [mem_insert, mem_singleton] at hxU'
    rcases hxU' with h | h | h | h
    · rw [h]; exact mem_insert_self _ _
    · rw [h]; exact mem_insert_of_mem (mem_singleton_self _)
    · rw [h] at hadj; exact absurd hadj hvr1
    · rw [h] at hadj; exact absurd hadj hvr2

  -- ### Step 3: `hsing_U3` gives `3 ≤ |N(v) ∩ U|`; combined with Step 2, contradiction
  have h3 : 3 ≤ (G.neighborFinset v ∩ U).card := hsing_U3 (i := jv) hjv_ne v hvjv
  have hle2 : (G.neighborFinset v ∩ U).card ≤ 2 := by
    have h := card_le_card hNvU_sub
    rw [hcard2] at h
    exact h
  omega

end WOWII190
