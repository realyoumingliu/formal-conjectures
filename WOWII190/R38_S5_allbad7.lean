import WOWII190.R38_S5_nobig2

/-!
# `R38_S5_allbad7.lean` — the `Δ = 7` case of the residual socket `allbad`

`S5_k5_nobig_allbad7` closes the `allbad` configuration for `Δ = 7` with the CDS
`D = {z, v₁} ∪ (S \ {s*})` (`|D| ≤ 6`, `Uncov ⊆ {s*}`).

`S5_k5_sock_nobig_allbad6` is the refined socket (`Δ ≤ 6`), and
`S5_k5_nobig2_proved6` re-derives the whole `¬hex_big` branch from it.
-/

set_option maxHeartbeats 2000000

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]


theorem S5_k5_nobig_allbad7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (Δ : ℕ) (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7)
    (hn : Fintype.card V = 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    let fib : Fin 6 → Finset V := fun i : Fin 6 =>
      Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
    ∀
      (hΔ7' : Δ ≤ 7)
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
      (hΔ7eq : Δ = 7),
      False := by
  intro fib hΔ7' hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb hfull_of_S5
    hS_sub_cov hbig hzw_pos hnohub hΔ7eq
  obtain ⟨j₁, hj₁_1, v₁, hv₁, hv₁z⟩ := hzw_pos
  obtain ⟨⟨hv₁ne, hv₁nS⟩, hf₁⟩ := (mem_filter.mp hv₁).2
  have hnotfull : ¬ (∀ s ∈ S, G.Adj v₁ s) := fun hall => hnohub ⟨j₁, hj₁_1, v₁, hv₁, hall, hv₁z⟩
  -- `N(v₁) ⊆ insert z S`
  have hfib_eq : fib j₁ = {v₁} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hv₁) (by rw [hj₁_1, card_singleton])).symm
  have hNsub : G.neighborFinset v₁ ⊆ insert z S := fun x hx => by
    have hadj := (G.mem_neighborFinset v₁ x).mp hx
    by_cases hxz : x = z
    · exact hxz ▸ mem_insert_self _ _
    by_cases hxS : x ∈ S
    · exact mem_insert_of_mem hxS
    exfalso
    have hxi : x ∈ fib j₁ := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
      (hno ⟨v₁, hv₁ne, hv₁nS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hf₁⟩
    rw [hfib_eq, mem_singleton] at hxi
    exact hadj.ne hxi.symm
  -- a non-neighbour `sx ∈ S` of `v₁`
  obtain ⟨sx, hsxS, hsx_nv⟩ : ∃ s ∈ S, ¬ G.Adj v₁ s := by
    by_contra h; push Not at h; exact hnotfull h
  have hNint_sub : G.neighborFinset v₁ ∩ S ⊆ S.erase sx := fun x hx =>
    mem_erase.mpr ⟨fun h => hsx_nv (h ▸ (G.mem_neighborFinset v₁ x).mp (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
  have hlow : 4 ≤ (G.neighborFinset v₁ ∩ S).card := by
    have := (hdegS_lb j₁ v₁ hv₁).1; omega
  have hcard_int : (G.neighborFinset v₁ ∩ S).card = 4 := by
    have hle := card_le_card hNint_sub
    rw [card_erase_of_mem hsxS, hScard] at hle
    omega
  have hSse : (S.erase sx).card = 4 := by rw [card_erase_of_mem hsxS, hScard]
  have hNint_eq : G.neighborFinset v₁ ∩ S = S.erase sx :=
    eq_of_subset_of_card_le hNint_sub (by rw [hcard_int, hSse])
  have hv₁_erase : ∀ s ∈ S.erase sx, G.Adj v₁ s := fun s hs => by
    have hmem : s ∈ G.neighborFinset v₁ ∩ S := hNint_eq ▸ hs
    exact (G.mem_neighborFinset v₁ s).mp (mem_inter.mp hmem).1
  -- the CDS `D = {z, v₁} ∪ (S \ {sx})`
  let D := insert z (insert v₁ (S.erase sx))
  have hD_c : D.card ≤ 6 := by
    dsimp only [D]
    have h1 := card_insert_le z (insert v₁ (S.erase sx))
    have h2 := card_insert_le v₁ (S.erase sx)
    omega
  have hD_conn : (G.induce (D : Set V)).Connected :=
    connected_insert_of_adj G (insert v₁ (S.erase sx))
      (connected_insert_star G v₁ (S.erase sx) (fun u hu => hv₁_erase u hu))
      z v₁ (mem_insert_self _ _) hv₁z.symm
  let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
  have hUncov_sub : Uncov ⊆ {sx} := fun x hx => by
    have hxnotD := (mem_sdiff.mp (mem_filter.mp hx).1).2
    have hxno := (mem_filter.mp hx).2
    rcases hpart x with rfl | hxS | ⟨j, hxj⟩
    · exact absurd (mem_insert_self _ _) hxnotD
    · by_cases hxs : x = sx
      · rw [mem_singleton]; exact hxs
      · exact absurd (hv₁_erase x (mem_erase.mpr ⟨hxs, hxS⟩)) (hxno v₁ (mem_insert_of_mem (mem_insert_self _ _)))
    · exfalso
      have hnz : ¬ G.Adj z x := fun h => hxno z (mem_insert_self _ _) h
      have hge := (hdegS_lb j x hxj).2 hnz
      have hbj : (fib j).card ≤ 4 := hbig j
      obtain ⟨s, hs, hsv⟩ := hS_sub_cov (S.erase sx) (erase_subset _ _) x (by rw [hSse]; omega)
      exact hxno s (mem_insert_of_mem (mem_insert_of_mem hs)) hsv
  have hUncov_le : Uncov.card ≤ 1 := (card_le_card hUncov_sub).trans (by rw [card_singleton])
  have habs := cds_absorption G hConn D ⟨v₁, mem_insert_of_mem (mem_insert_self _ _)⟩ hD_conn
  have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by
    have hV : Fintype.card V = 17 := by rw [hn, hΔ7eq]
    omega
  have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
  push_cast at h10r
  have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
  linarith


/-- Refined residual socket: `allbad` restricted to `Δ ≤ 6` (the `Δ = 7` case is proved in
`S5_k5_nobig_allbad7`). -/
def S5_k5_sock_nobig_allbad6 (G : SimpleGraph V) [DecidableRel G.Adj]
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
  , False

/-- `¬hex_big` branch of `delZ_k5_s5_14to17`, modulo the refined socket `allbad6`. -/
theorem S5_k5_nobig2_proved6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (Δ : ℕ) (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7)
    (hn : Fintype.card V = 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    let fib : Fin 6 → Finset V := fun i : Fin 6 =>
      Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
    ∀
      (hΔ7' : Δ ≤ 7)
      (hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 6)) fib)
      (hunion_eq : Finset.univ.biUnion fib ∪ insert z S = Finset.univ)
      (hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S))
      (hsum_fib : ∑ i, (fib i).card = 4 + Δ)
      (hpart : ∀ (v : V), v = z ∨ v ∈ S ∨ ∃ i, v ∈ fib i)
      (hfib_pos : ∀ (i : Fin 6), 1 ≤ (fib i).card)
      (hdegS_lb : ∀ (i : Fin 6), ∀ v ∈ fib i, 5 - (fib i).card ≤ (G.neighborFinset v ∩ S).card ∧ (¬G.Adj z v → 6 - (fib i).card ≤ (G.neighborFinset v ∩ S).card))
      (hfull_of_S5 : ∀ (v : V), (G.neighborFinset v ∩ S).card = 5 → ∀ s ∈ S, G.Adj v s)
      (hS_sub_cov : ∀ S' ⊆ S, ∀ (v : V), 6 ≤ S'.card + (G.neighborFinset v ∩ S).card → ∃ s ∈ S', G.Adj s v)
      (hbig : ∀ (i : Fin 6), (fib i).card ≤ 4),
      S5_k5_sock_nobig_allbad6 G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno → False := by
  intro fib hΔ7' hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb hfull_of_S5
    hS_sub_cov hbig h6
  by_cases hzw : ∃ j : Fin 6, (fib j).card = 1 ∧ ∃ w ∈ fib j, G.Adj z w
  · by_cases hhub : ∃ j₁ : Fin 6, (fib j₁).card = 1 ∧ ∃ w₁ ∈ fib j₁,
        (∀ s ∈ S, G.Adj w₁ s) ∧ G.Adj z w₁
    · exact S5_k5_nobig_pos G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno
        hΔ7' hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb hfull_of_S5
        hS_sub_cov hbig hzw hhub
    · by_cases hle6 : Δ ≤ 6
      · exact h6 hΔ7' fib hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb
          hfull_of_S5 hS_sub_cov hbig hzw hhub hle6
      · have hΔ7eq : Δ = 7 := by omega
        exact S5_k5_nobig_allbad7 G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno
          hΔ7' hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb hfull_of_S5
          hS_sub_cov hbig hzw hhub hΔ7eq
  · exact S5_k5_nobig_neg G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno
      hΔ7' hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb hfull_of_S5
      hS_sub_cov hbig hzw


end WOWII190
