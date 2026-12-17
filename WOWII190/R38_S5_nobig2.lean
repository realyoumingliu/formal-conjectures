import WOWII190.R38_S5_fix1

/-!
# `R38_S5_nobig2.lean` — the `¬hex_big` branch of `delZ_k5_s5_14to17`, GAP-S5-1 removed

* `S5_k5_nobig_pos`: `¬hex_big` + a `z`-adjacent full singleton `w₁` ⟹ `False` (work 5983–6213).
* `S5_k5_nobig_neg`: `¬hex_big` + no singleton adjacent to `z` ⟹ `False` (work 6214–7131).
* `S5_k5_sock_nobig_allbad`: **residual socket** — `¬hex_big` + some `z`-adjacent singleton
  but *no* `z`-adjacent full singleton ⟹ `False`.
* `S5_k5_nobig2_proved`: `¬hex_big` + `allbad` ⟹ `False`.

See `s5/STATUS_S5_FIX3.md` for the GAP-S5-1 analysis.
-/

set_option maxHeartbeats 2000000

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Local copies of private helpers / new double-counting helper -/

private lemma isConnectedSet_pair_s5 (G : SimpleGraph V) {a b : V} (hab : G.Adj a b) :
    IsConnectedSet G ({a, b} : Finset V) :=
  isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b) (mem_singleton_self b) hab


private lemma isConnectedSet_to_induce_s5 (G : SimpleGraph V) {D : Finset V}
    (hD : IsConnectedSet G D) : (G.induce (D : Set V)).Connected := by
  obtain ⟨⟨r, hr⟩, hreach⟩ := hD
  haveI : Nonempty (D : Set V) := ⟨⟨r, hr⟩⟩
  refine SimpleGraph.Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_
  obtain ⟨w, hw⟩ := hreach x hx y hy
  clear hreach hr r
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hadj p ih =>
    have hb : b ∈ D := hw b (by simp)
    have hrest : ∀ u ∈ p.support, u ∈ D := fun u hu => hw u (by simp [hu])
    exact (SimpleGraph.Adj.reachable (show (G.induce (D : Set V)).Adj ⟨a, hx⟩ ⟨b, hb⟩ from hadj)).trans
      (ih hb hy hrest)


/-- `|N(v) ∩ T| = ∑_{s ∈ T} [v ~ s]`. -/
private lemma card_inter_sum_s5 (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (T : Finset V) :
    (G.neighborFinset v ∩ T).card = ∑ s ∈ T, if G.Adj v s then 1 else 0 := by
  have hX : G.neighborFinset v ∩ T = T.filter (fun s => s ∈ G.neighborFinset v) := by
    rw [filter_mem_eq_inter, inter_comm]
  rw [hX, card_eq_sum_ones, sum_filter]
  exact sum_congr rfl fun s _ => by simp only [mem_neighborFinset]

/-- Double counting: `∑_{v ∈ F} |N(v) ∩ S| = ∑_{s ∈ S} |N(s) ∩ F|`. -/
private lemma sum_degS_swap_s5 (G : SimpleGraph V) [DecidableRel G.Adj] (S F : Finset V) :
    ∑ v ∈ F, (G.neighborFinset v ∩ S).card = ∑ s ∈ S, (G.neighborFinset s ∩ F).card := by
  simp only [card_inter_sum_s5]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun v _ => ?_
  by_cases h : G.Adj v s <;> simp [h, adj_comm]

/-- `¬hex_big` branch, `hzw_ex` sub-branch (a `z`-adjacent singleton exists and is full):
work 5983–6213. -/
theorem S5_k5_nobig_pos (G : SimpleGraph V) [DecidableRel G.Adj]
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
      (hub : ∃ j₁ : Fin 6, (fib j₁).card = 1 ∧ ∃ w₁ ∈ fib j₁,
        (∀ s ∈ S, G.Adj w₁ s) ∧ G.Adj z w₁),
      False := by
  intro fib hΔ7' hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb hfull_of_S5
    hS_sub_cov hbig hzw_pos hub
  obtain ⟨j₁, hj₁_1, w₁, hw₁, hw₁_S, hw₁_z⟩ := hub
  by_cases hΔ6 : 6 ≤ Δ
  · let D := insert w₁ S
    have hD_c : D.card = 6 := by rw [card_insert_of_notMem (mem_filter.mp hw₁).2.1.2, hScard]
    have hD_conn : (G.induce (D : Set V)).Connected := connected_insert_star G w₁ S hw₁_S
    let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
    have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
      have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
      rcases hpart v with rfl | hvS | ⟨j, hvj⟩
      · exact hvno w₁ (mem_insert_self _ _) hw₁_z.symm
      · exact hvnotD (mem_insert_of_mem hvS)
      · have hj4 : (fib j).card ≤ 4 := by have := hbig j; omega
        have hpos : 0 < (G.neighborFinset v ∩ S).card := by have := (hdegS_lb j v hvj).1; have hu := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S); omega
        obtain ⟨s, hs⟩ := card_pos.mp hpos
        exact hvno s (mem_insert_of_mem (mem_inter.mp hs).2) ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm
    have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
    have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
    have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
    push_cast at h10r
    have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
    linarith
  · by_cases hΔ5 : Δ = 5
    · -- `∑ fib = 9`! Either `∀ j, (fib j).card ≤ 3` (`S'` of size `4` works), OR `(1,1,1,1,1,4)` (`i₄` of size 4)!
      by_cases hex_4 : ∃ i₄ : Fin 6, (fib i₄).card = 4
      · obtain ⟨i₄, hi₄_4⟩ := hex_4
        have hoth1 : ∀ j ≠ i₄, (fib j).card = 1 := fun j hj => by
          have hj_er : j ∈ Finset.univ.erase i₄ := mem_erase.mpr ⟨hj, mem_univ _⟩
          have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i₄)
          have hsp2 := add_sum_erase (Finset.univ.erase i₄) (fun t => (fib t).card) hj_er
          have hge4 : 4 ≤ ∑ t ∈ (Finset.univ.erase i₄).erase j, (fib t).card := by
            calc 4 = ∑ _t ∈ (Finset.univ.erase i₄).erase j, 1 := by
                  rw [sum_const, card_erase_of_mem hj_er, card_erase_of_mem (mem_univ i₄), card_univ, Fintype.card_fin]; norm_num
              _ ≤ _ := sum_le_sum fun t _ => hfib_pos t
          have := hfib_pos j; omega
        by_cases hex_s3 : ∃ s₀ ∈ S, 3 ≤ (G.neighborFinset s₀ ∩ fib i₄).card
        · obtain ⟨s₀, hs₀S, h3⟩ := hex_s3
          let D := insert z ({w₁, s₀} : Finset V)
          have hD_c : D.card ≤ 3 :=
            (card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)
          have hD_conn : (G.induce (D : Set V)).Connected :=
            connected_insert_of_adj G ({w₁, s₀} : Finset V)
              (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G (hw₁_S s₀ hs₀S)))
              z w₁ (mem_insert_self _ _) hw₁_z.symm
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_sub : Uncov ⊆ fib i₄ \ G.neighborFinset s₀ := fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            rcases hpart v with rfl | hvS | ⟨j, hvj⟩
            · exact absurd (by simp [D]) hvnotD
            · exact absurd (hw₁_S v hvS) (hvno w₁ (by simp [D]))
            · by_cases hji : j = i₄
              · exact mem_sdiff.mpr ⟨hji ▸ hvj, fun h => hvno s₀ (by simp [D]) ((G.mem_neighborFinset s₀ v).mp h)⟩
              · have hj1 := hoth1 j hji
                have hnz : ¬ G.Adj z v := hvno z (by simp [D])
                exact absurd (hfull_of_S5 v (by have := (hdegS_lb j v hvj).2 hnz; have hu := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S); omega) s₀ hs₀S).symm (hvno s₀ (by simp [D]))
          have hUncov_le : Uncov.card ≤ 1 := by
            have h1 := card_le_card hUncov_sub
            have h2 : (fib i₄ \ G.neighborFinset s₀).card = (fib i₄).card - (G.neighborFinset s₀ ∩ fib i₄).card := by
              rw [card_sdiff, inter_comm]
            omega
          have habs := cds_absorption G hConn D ⟨w₁, by simp [D]⟩ hD_conn
          have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
          have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
          push_cast at h10r
          have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
          linarith
        · push Not at hex_s3
          have hsum_S_le10 : ∑ v ∈ fib i₄, (G.neighborFinset v ∩ S).card ≤ 10 := by
            have hswap : ∑ v ∈ fib i₄, (G.neighborFinset v ∩ S).card =
                ∑ s ∈ S, (G.neighborFinset s ∩ fib i₄).card :=
              sum_degS_swap_s5 G S (fib i₄)
            rw [hswap]
            calc ∑ s ∈ S, (G.neighborFinset s ∩ fib i₄).card ≤ ∑ _s ∈ S, 2 := sum_le_sum fun s hs => by have := hex_s3 s hs; omega
              _ = 10 := by rw [sum_const, hScard, smul_eq_mul]
          -- Since `∑_{v ∈ fib i₄} (deg_F(v) + deg_S(v) + 1) ≥ 20`, if `deg_F(v) ≤ 2` for all `v`, `∑ deg_F ≤ 8`, `8 + 10 + 4 = 22`! Wait:
          -- Better: `z` can hit at most 3 vertices of `fib i₄` (since `w₁ ~ z` takes 1!), wait `sum(deg_z) ≤ 3` ⇒ `∑_{v ∈ fib i₄} deg_F(v) ≥ 20 - 10 - 3 = 7` (`∃ v₀ ∈ fib i₄` with `deg_F(v₀) ≥ 2`? No, `2` leaves `1`, wait `7 ≤ 4*2 = 8` gives `2`! Wait if `∑ deg_F = 7` or `8` with `deg_F ≤ 2`, `v₀` only hits `2` of `fib i₄`, leaving `1`, `3 + 1 = 4 < 5`!!)!
          -- WHOA!! `3 + 1 = 4 ≤ 5 = Δ`!! WE ONLY NEED `deg_F(v₀) ≥ 2` (`|Uncov| ≤ 1`)!!
          have hex_v2 : ∃ v₀ ∈ fib i₄, 2 ≤ (G.neighborFinset v₀ ∩ fib i₄).card := by
            by_contra hno2; push Not at hno2
            have hsum_F_le4 : ∑ v ∈ fib i₄, (G.neighborFinset v ∩ fib i₄).card ≤ 4 := by
              calc ∑ v ∈ fib i₄, (G.neighborFinset v ∩ fib i₄).card ≤ ∑ _v ∈ fib i₄, 1 := sum_le_sum fun v hv => by have := hno2 v hv; omega
                _ = 4 := by rw [sum_const, hi₄_4, smul_eq_mul, mul_one]
            have hsum_ge20 : 20 ≤ ∑ v ∈ fib i₄, ((G.neighborFinset v ∩ fib i₄).card + (G.neighborFinset v ∩ S).card + 1) := by
              calc 20 = ∑ _v ∈ fib i₄, 5 := by rw [sum_const, hi₄_4, smul_eq_mul]
                _ ≤ _ := sum_le_sum fun v hv => by
                    obtain ⟨⟨hvz, hvnS⟩, hfv⟩ := (mem_filter.mp hv).2
                    have hsub : G.neighborFinset v ⊆ insert z ((G.neighborFinset v ∩ fib i₄) ∪ (G.neighborFinset v ∩ S)) := fun x hx => by
                      have hvx := (G.mem_neighborFinset v x).mp hx
                      by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
                      by_cases hxS : x ∈ S; exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨hx, hxS⟩))
                      exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
                        (hno ⟨v, hvz, hvnS⟩ ⟨x, hxz, hxS⟩ hvx).symm.trans hfv⟩⟩))
                    have h1 := (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ (card_union_le _ _)))
                    have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
            rw [sum_add_distrib, sum_add_distrib, sum_const, hi₄_4, smul_eq_mul, mul_one] at hsum_ge20; omega
          obtain ⟨v₀, hv₀F, hv₀_2⟩ := hex_v2
          have hpos : 0 < (G.neighborFinset v₀ ∩ S).card := by have := (hdegS_lb i₄ v₀ hv₀F).1; have hu := card_le_card (inter_subset_right : G.neighborFinset v₀ ∩ S ⊆ S); omega
          obtain ⟨s₀, hs₀⟩ := card_pos.mp hpos
          have hs₀S := (mem_inter.mp hs₀).2
          have hv₀s₀ := (G.mem_neighborFinset v₀ s₀).mp (mem_inter.mp hs₀).1
          let D := insert z (insert v₀ ({w₁, s₀} : Finset V))
          have hD_c : D.card ≤ 4 :=
            (card_insert_le z _).trans (Nat.succ_le_succ ((card_insert_le v₀ _).trans (Nat.succ_le_succ card_le_two)))
          have hD_conn : (G.induce (D : Set V)).Connected :=
            connected_insert_of_adj G (insert v₀ ({w₁, s₀} : Finset V))
              (connected_insert_of_adj G ({w₁, s₀} : Finset V)
                (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G (hw₁_S s₀ hs₀S)))
                v₀ s₀ (mem_insert_of_mem (mem_singleton_self _)) hv₀s₀.symm)
              z w₁ (mem_insert_of_mem (mem_insert_self _ _)) hw₁_z.symm
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_sub : Uncov ⊆ (fib i₄).erase v₀ \ G.neighborFinset v₀ := fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            rcases hpart v with rfl | hvS | ⟨j, hvj⟩
            · exact absurd (by simp [D]) hvnotD
            · exact absurd (hw₁_S v hvS) (hvno w₁ (by simp [D]))
            · by_cases hji : j = i₄
              · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hvnotD (h ▸ (by simp [D])), hji ▸ hvj⟩,
                  fun h => hvno v₀ (by simp [D]) ((G.mem_neighborFinset v₀ v).mp h)⟩
              · have hj1 := hoth1 j hji
                have hnz : ¬ G.Adj z v := hvno z (by simp [D])
                exact absurd (hfull_of_S5 v (by have := (hdegS_lb j v hvj).2 hnz; have hu := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S); omega) s₀ hs₀S).symm (hvno s₀ (by simp [D]))
          have hUncov_le : Uncov.card ≤ 1 := by
            have h1 := card_le_card hUncov_sub
            rw [card_sdiff, card_erase_of_mem hv₀F] at h1
            have h3 : G.neighborFinset v₀ ∩ (fib i₄).erase v₀ = G.neighborFinset v₀ ∩ fib i₄ := by
              ext x
              constructor
              · intro hx
                obtain ⟨hadj, hx'⟩ := mem_inter.mp hx
                obtain ⟨-, hxf⟩ := mem_erase.mp hx'
                exact mem_inter.mpr ⟨hadj, hxf⟩
              · intro hx
                obtain ⟨hadj, hxf⟩ := mem_inter.mp hx
                exact mem_inter.mpr ⟨hadj, mem_erase.mpr ⟨((G.mem_neighborFinset v₀ x).mp hadj).ne.symm, hxf⟩⟩
            rw [h3] at h1
            omega
          have habs := cds_absorption G hConn D ⟨w₁, by simp [D]⟩ hD_conn
          have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
          have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
          push_cast at h10r
          have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
          linarith
      · push Not at hex_4
        have hle3 : ∀ j : Fin 6, (fib j).card ≤ 3 := fun j => by have := hbig j; have := hex_4 j; omega
        obtain ⟨s_drop, hs_drop⟩ := card_pos.mp (by omega : 0 < S.card)
        let S' := S.erase s_drop
        have hS'c : S'.card = 4 := by rw [card_erase_of_mem hs_drop, hScard]
        let D := insert w₁ S'
        have hD_c : D.card ≤ 5 := (card_insert_le _ _).trans (by omega)
        have hD_conn : (G.induce (D : Set V)).Connected :=
          connected_insert_star G w₁ S' fun s hs => hw₁_S s (erase_subset _ _ hs)
        let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
        have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
          have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
          rcases hpart v with rfl | hvS | ⟨j, hvj⟩
          · exact hvno w₁ (mem_insert_self _ _) hw₁_z.symm
          · by_cases hvs : v = s_drop; exact hvno w₁ (mem_insert_self _ _) (hw₁_S v hvS)
            exact hvnotD (mem_insert_of_mem (mem_erase.mpr ⟨hvs, hvS⟩))
          · have := (hdegS_lb j v hvj).1; have := hle3 j
            obtain ⟨s, hsS', hsv⟩ := hS_sub_cov S' (erase_subset _ _) v (by omega)
            exact hvno s (mem_insert_of_mem hsS') hsv
        have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
        have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
        have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
        push_cast at h10r
        have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
        linarith
    · -- `Δ = 4`: `∑ fib = 8` (`6` fibers of size ≥ 1), so max fiber ≤ 3 (`at most one size-3 fiber`)!
      have hΔ4_eq : Δ = 4 := by omega
      have hle3 : ∀ j : Fin 6, (fib j).card ≤ 3 := fun j => by
        have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ j)
        have hge5 : 5 ≤ ∑ t ∈ Finset.univ.erase j, (fib t).card := by
          calc 5 = ∑ _t ∈ Finset.univ.erase j, 1 := by
                rw [sum_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]; norm_num
            _ ≤ _ := sum_le_sum fun t _ => hfib_pos t
        omega
      by_cases hex_3 : ∃ i₃ : Fin 6, (fib i₃).card = 3
      · obtain ⟨i₃, hi₃_3⟩ := hex_3
        have hoth1 : ∀ j ≠ i₃, (fib j).card = 1 := fun j hj => by
          have hj_er : j ∈ Finset.univ.erase i₃ := mem_erase.mpr ⟨hj, mem_univ _⟩
          have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i₃)
          have hsp2 := add_sum_erase (Finset.univ.erase i₃) (fun t => (fib t).card) hj_er
          have hge4 : 4 ≤ ∑ t ∈ (Finset.univ.erase i₃).erase j, (fib t).card := by
            calc 4 = ∑ _t ∈ (Finset.univ.erase i₃).erase j, 1 := by
                  rw [sum_const, card_erase_of_mem hj_er, card_erase_of_mem (mem_univ i₃), card_univ, Fintype.card_fin]; norm_num
              _ ≤ _ := sum_le_sum fun t _ => hfib_pos t
          have := hfib_pos j; omega
        have hsum_ge6 : 6 ≤ ∑ v ∈ fib i₃, (G.neighborFinset v ∩ S).card := by
          calc 6 = ∑ _v ∈ fib i₃, 2 := by rw [sum_const, hi₃_3, smul_eq_mul]
            _ ≤ _ := sum_le_sum fun v hv => by have := (hdegS_lb i₃ v hv).1; have hu := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S); omega
        have hex_s2 : ∃ s₀ ∈ S, 2 ≤ (G.neighborFinset s₀ ∩ fib i₃).card := by
          by_contra hno2; push Not at hno2
          have hswap : ∑ v ∈ fib i₃, (G.neighborFinset v ∩ S).card =
              ∑ s ∈ S, (G.neighborFinset s ∩ fib i₃).card :=
            sum_degS_swap_s5 G S (fib i₃)
          have hle5 : ∑ s ∈ S, (G.neighborFinset s ∩ fib i₃).card ≤ 5 := by
            calc ∑ s ∈ S, (G.neighborFinset s ∩ fib i₃).card ≤ ∑ _s ∈ S, 1 := sum_le_sum fun s hs => by have := hno2 s hs; omega
              _ = 5 := by rw [sum_const, hScard, smul_eq_mul, mul_one]
          omega
        obtain ⟨s₀, hs₀S, h2⟩ := hex_s2
        let D := insert z ({w₁, s₀} : Finset V)
        have hD_c : D.card ≤ 3 :=
          (card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)
        have hD_conn : (G.induce (D : Set V)).Connected :=
          connected_insert_of_adj G ({w₁, s₀} : Finset V)
            (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G (hw₁_S s₀ hs₀S)))
            z w₁ (mem_insert_self _ _) hw₁_z.symm
        let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
        have hUncov_sub : Uncov ⊆ fib i₃ \ G.neighborFinset s₀ := fun v hv => by
          have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
          rcases hpart v with rfl | hvS | ⟨j, hvj⟩
          · exact absurd (by simp [D]) hvnotD
          · exact absurd (hw₁_S v hvS) (hvno w₁ (by simp [D]))
          · by_cases hji : j = i₃
            · exact mem_sdiff.mpr ⟨hji ▸ hvj, fun h => hvno s₀ (by simp [D]) ((G.mem_neighborFinset s₀ v).mp h)⟩
            · have hj1 := hoth1 j hji
              have hnz : ¬ G.Adj z v := hvno z (by simp [D])
              exact absurd (hfull_of_S5 v (by have := (hdegS_lb j v hvj).2 hnz; have hu := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S); omega) s₀ hs₀S).symm (hvno s₀ (by simp [D]))
        have hUncov_le : Uncov.card ≤ 1 := by
          have h1 := card_le_card hUncov_sub
          have h2 : (fib i₃ \ G.neighborFinset s₀).card = (fib i₃).card - (G.neighborFinset s₀ ∩ fib i₃).card := by
            rw [card_sdiff, inter_comm]
          omega
        have habs := cds_absorption G hConn D ⟨w₁, by simp [D]⟩ hD_conn
        have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
        have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
        push_cast at h10r
        have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
        linarith
      · push Not at hex_3
        have hle2 : ∀ j : Fin 6, (fib j).card ≤ 2 := fun j => by have := hle3 j; have := hex_3 j; omega
        obtain ⟨S', hS'sub, hS'c⟩ := Finset.exists_subset_card_eq (by rw [hScard]; omega : 3 ≤ S.card)
        let D := insert w₁ S'
        have hD_c : D.card ≤ 4 := (card_insert_le _ _).trans (by omega)
        have hD_conn : (G.induce (D : Set V)).Connected :=
          connected_insert_star G w₁ S' fun s hs => hw₁_S s (hS'sub hs)
        let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
        have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
          have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
          rcases hpart v with rfl | hvS | ⟨j, hvj⟩
          · exact hvno w₁ (mem_insert_self _ _) hw₁_z.symm
          · by_cases hvS' : v ∈ S'; exact hvnotD (mem_insert_of_mem hvS')
            exact hvno w₁ (mem_insert_self _ _) (hw₁_S v hvS)
          · have := (hdegS_lb j v hvj).1; have := hle2 j
            obtain ⟨s, hsS', hsv⟩ := hS_sub_cov S' hS'sub v (by omega)
            exact hvno s (mem_insert_of_mem hsS') hsv
        have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
        have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
        have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
        push_cast at h10r
        have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
        linarith

/-- `¬hex_big` branch, `¬hzw_ex` sub-branch (no singleton adjacent to `z`): work 6214–7131. -/
theorem S5_k5_nobig_neg (G : SimpleGraph V) [DecidableRel G.Adj]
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
      (hzw_none : ¬ ∃ j : Fin 6, (fib j).card = 1 ∧ ∃ w ∈ fib j, G.Adj z w),
      False := by
  intro fib hΔ7' hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb hfull_of_S5
    hS_sub_cov hbig hzw_none
  have hzw_ex : ∀ j : Fin 6, (fib j).card = 1 → ∀ w ∈ fib j, ¬ G.Adj z w := by
    intro j hj w hw hadj; exact hzw_none ⟨j, hj, w, hw, hadj⟩
  clear hzw_none
  have hex_i1 : ∃ i₁ : Fin 6, (fib i₁).card = 1 := by
    by_contra hno1; push Not at hno1
    have hge12 : 12 ≤ ∑ i : Fin 6, (fib i).card := by
      calc 12 = ∑ _i : Fin 6, 2 := by rw [sum_const, card_univ, Fintype.card_fin]; norm_num
        _ ≤ _ := sum_le_sum fun i _ => by have := hfib_pos i; have := hno1 i; omega
    omega
  obtain ⟨j₁, hj₁_1⟩ := hex_i1
  obtain ⟨w₁, hw₁⟩ := card_pos.mp (by omega : 0 < (fib j₁).card)
  have hw₁_S : ∀ s ∈ S, G.Adj w₁ s := fun s hs => hfull_of_S5 w₁ (by
    have hnz : ¬ G.Adj z w₁ := hzw_ex j₁ hj₁_1 w₁ hw₁
    have := (hdegS_lb j₁ w₁ hw₁).2 hnz
    have hu := card_le_card (inter_subset_right : G.neighborFinset w₁ ∩ S ⊆ S)
    omega) s hs
  obtain ⟨u, hu_z⟩ := card_pos.mp (by
    by_contra h0
    obtain ⟨s₀, hs₀S⟩ := card_pos.mp (by omega : 0 < S.card)
    obtain ⟨wk⟩ := hConn z s₀
    cases wk with
    | nil => exact hzS hs₀S
    | @cons _ y _ hadj _ => exact h0 (card_pos.mpr ⟨y, (G.mem_neighborFinset z y).mpr hadj⟩) :
    0 < (G.neighborFinset z).card)
  have hzu : G.Adj z u := (G.mem_neighborFinset z u).mp hu_z
  rcases hpart u with rfl | huS | ⟨j₀, huj₀⟩
  · exact absurd hzu (G.irrefl)
  · -- `u ∈ S` (`G.Adj z u`):
    by_cases hΔ6 : 6 ≤ Δ
    · let D := insert w₁ S
      have hD_c : D.card = 6 := by rw [card_insert_of_notMem (mem_filter.mp hw₁).2.1.2, hScard]
      have hD_conn : (G.induce (D : Set V)).Connected := connected_insert_star G w₁ S hw₁_S
      let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
      have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
        have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
        rcases hpart v with rfl | hvS | ⟨j, hvj⟩
        · exact hvno u (mem_insert_of_mem huS) hzu.symm
        · exact hvnotD (mem_insert_of_mem hvS)
        · have := (hdegS_lb j v hvj).1; have := hbig j
          obtain ⟨s, hs⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ S).card)
          exact hvno s (mem_insert_of_mem (mem_inter.mp hs).2) ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm
      have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
      have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
      have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
      push_cast at h10r
      have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
      linarith
    · by_cases hΔ5 : Δ = 5
      · by_cases hex_4 : ∃ i₄ : Fin 6, (fib i₄).card = 4
        · obtain ⟨i₄, hi₄_4⟩ := hex_4
          have hoth1 : ∀ j ≠ i₄, (fib j).card = 1 := fun j hj => by
            have hj_er : j ∈ Finset.univ.erase i₄ := mem_erase.mpr ⟨hj, mem_univ _⟩
            have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i₄)
            have hsp2 := add_sum_erase (Finset.univ.erase i₄) (fun t => (fib t).card) hj_er
            have hge4 : 4 ≤ ∑ t ∈ (Finset.univ.erase i₄).erase j, (fib t).card := by
              calc 4 = ∑ _t ∈ (Finset.univ.erase i₄).erase j, 1 := by
                    rw [sum_const, card_erase_of_mem hj_er, card_erase_of_mem (mem_univ i₄), card_univ, Fintype.card_fin]; norm_num
                _ ≤ _ := sum_le_sum fun t _ => hfib_pos t
            have := hfib_pos j; omega
          by_cases hex_s3 : ∃ s₀ ∈ S, 3 ≤ (G.neighborFinset s₀ ∩ fib i₄).card
          · obtain ⟨s₀, hs₀S, h3⟩ := hex_s3
            let D := ({w₁, u, s₀} : Finset V)
            have hD_c : D.card ≤ 3 :=
              (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))
            have hD_conn : (G.induce (D : Set V)).Connected := by
              have heq : ({s₀, w₁, u} : Finset V) = D := by ext x; simp [D]; tauto
              rw [← heq]
              exact connected_insert_of_adj G ({w₁, u} : Finset V)
                (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G (hw₁_S u huS)))
                s₀ w₁ (mem_insert_self _ _) (hw₁_S s₀ hs₀S)
            let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
            have hUncov_sub : Uncov ⊆ fib i₄ \ G.neighborFinset s₀ := fun v hv => by
              have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
              rcases hpart v with rfl | hvS | ⟨j, hvj⟩
              · exact absurd hzu.symm (hvno u (mem_insert_of_mem (mem_insert_self _ _)))
              · exact absurd (hw₁_S v hvS) (hvno w₁ (mem_insert_self _ _))
              · by_cases hji : j = i₄
                · exact mem_sdiff.mpr ⟨hji ▸ hvj, fun h => hvno s₀ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) ((G.mem_neighborFinset s₀ v).mp h)⟩
                · have hj1 := hoth1 j hji
                  exact absurd (hfull_of_S5 v (by have hnz : ¬ G.Adj z v := hzw_ex j hj1 v hvj; have := (hdegS_lb j v hvj).2 hnz; have hu := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S); omega) s₀ hs₀S).symm (hvno s₀ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
            have hUncov_le : Uncov.card ≤ 1 := by
              have h1 := card_le_card hUncov_sub
              have h2 : (fib i₄ \ G.neighborFinset s₀).card = (fib i₄).card - (G.neighborFinset s₀ ∩ fib i₄).card := by
                rw [card_sdiff, inter_comm]
              omega
            have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
            have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
            have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
            push_cast at h10r
            have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
            linarith
          · push Not at hex_s3
            have hsum_S_le10 : ∑ v ∈ fib i₄, (G.neighborFinset v ∩ S).card ≤ 10 := by
              have hswap : ∑ v ∈ fib i₄, (G.neighborFinset v ∩ S).card =
                  ∑ s ∈ S, (G.neighborFinset s ∩ fib i₄).card :=
                sum_degS_swap_s5 G S (fib i₄)
              rw [hswap]
              calc ∑ s ∈ S, (G.neighborFinset s ∩ fib i₄).card ≤ ∑ _s ∈ S, 2 := sum_le_sum fun s hs => by have := hex_s3 s hs; omega
                _ = 10 := by rw [sum_const, hScard, smul_eq_mul]
            have hex_v2 : ∃ v₀ ∈ fib i₄, 2 ≤ (G.neighborFinset v₀ ∩ fib i₄).card := by
              by_contra hno2; push Not at hno2
              have hsum_F_le4 : ∑ v ∈ fib i₄, (G.neighborFinset v ∩ fib i₄).card ≤ 4 := by
                calc ∑ v ∈ fib i₄, (G.neighborFinset v ∩ fib i₄).card ≤ ∑ _v ∈ fib i₄, 1 := sum_le_sum fun v hv => by have := hno2 v hv; omega
                  _ = 4 := by rw [sum_const, hi₄_4, smul_eq_mul, mul_one]
              have hsum_ge20 : 20 ≤ ∑ v ∈ fib i₄, ((G.neighborFinset v ∩ fib i₄).card + (G.neighborFinset v ∩ S).card + 1) := by
                calc 20 = ∑ _v ∈ fib i₄, 5 := by rw [sum_const, hi₄_4, smul_eq_mul]
                  _ ≤ _ := sum_le_sum fun v hv => by
                      obtain ⟨⟨hvz, hvnS⟩, hfv⟩ := (mem_filter.mp hv).2
                      have hsub : G.neighborFinset v ⊆ insert z ((G.neighborFinset v ∩ fib i₄) ∪ (G.neighborFinset v ∩ S)) := fun x hx => by
                        have hvx := (G.mem_neighborFinset v x).mp hx
                        by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
                        by_cases hxS : x ∈ S; exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨hx, hxS⟩))
                        exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
                          (hno ⟨v, hvz, hvnS⟩ ⟨x, hxz, hxS⟩ hvx).symm.trans hfv⟩⟩))
                      have h1 := (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ (card_union_le _ _)))
                      have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
              rw [sum_add_distrib, sum_add_distrib, sum_const, hi₄_4, smul_eq_mul, mul_one] at hsum_ge20; omega
            obtain ⟨v₀, hv₀F, hv₀_2⟩ := hex_v2
            have hpos : 0 < (G.neighborFinset v₀ ∩ S).card := by have := (hdegS_lb i₄ v₀ hv₀F).1; have hu := card_le_card (inter_subset_right : G.neighborFinset v₀ ∩ S ⊆ S); omega
            obtain ⟨s₀, hs₀⟩ := card_pos.mp hpos
            have hs₀S := (mem_inter.mp hs₀).2
            have hv₀s₀ := (G.mem_neighborFinset v₀ s₀).mp (mem_inter.mp hs₀).1
            let D := ({w₁, u, s₀, v₀} : Finset V)
            have hD_c : D.card ≤ 4 :=
              (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))))
            have hD_conn : (G.induce (D : Set V)).Connected := by
              have h1 : (G.induce (({w₁, u, s₀} : Finset V) : Set V)).Connected := by
                have heq : ({s₀, w₁, u} : Finset V) = ({w₁, u, s₀} : Finset V) := by ext x; simp; tauto
                rw [← heq]
                exact connected_insert_of_adj G ({w₁, u} : Finset V)
                  (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G (hw₁_S u huS)))
                  s₀ w₁ (mem_insert_self _ _) (hw₁_S s₀ hs₀S)
              have heq2 : ({v₀, w₁, u, s₀} : Finset V) = D := by ext x; simp [D]; tauto
              rw [← heq2]
              exact connected_insert_of_adj G ({w₁, u, s₀} : Finset V) h1
                v₀ s₀ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) hv₀s₀.symm
            let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
            have hUncov_sub : Uncov ⊆ (fib i₄).erase v₀ \ G.neighborFinset v₀ := fun v hv => by
              have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
              rcases hpart v with rfl | hvS | ⟨j, hvj⟩
              · exact absurd hzu.symm (hvno u (mem_insert_of_mem (mem_insert_self _ _)))
              · exact absurd (hw₁_S v hvS) (hvno w₁ (mem_insert_self _ _))
              · by_cases hji : j = i₄
                · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hvnotD (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))), hji ▸ hvj⟩,
                    fun h => hvno v₀ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))) ((G.mem_neighborFinset v₀ v).mp h)⟩
                · have hj1 := hoth1 j hji
                  exact absurd (hfull_of_S5 v (by have hnz : ¬ G.Adj z v := hzw_ex j hj1 v hvj; have := (hdegS_lb j v hvj).2 hnz; have hu := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S); omega) s₀ hs₀S).symm (hvno s₀ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
            have hUncov_le : Uncov.card ≤ 1 := by
              have h1 := card_le_card hUncov_sub
              rw [card_sdiff, card_erase_of_mem hv₀F] at h1
              have h3 : G.neighborFinset v₀ ∩ (fib i₄).erase v₀ = G.neighborFinset v₀ ∩ fib i₄ := by
                ext x
                constructor
                · intro hx
                  obtain ⟨hadj, hx'⟩ := mem_inter.mp hx
                  obtain ⟨-, hxf⟩ := mem_erase.mp hx'
                  exact mem_inter.mpr ⟨hadj, hxf⟩
                · intro hx
                  obtain ⟨hadj, hxf⟩ := mem_inter.mp hx
                  exact mem_inter.mpr ⟨hadj, mem_erase.mpr ⟨((G.mem_neighborFinset v₀ x).mp hadj).ne.symm, hxf⟩⟩
              rw [h3] at h1
              omega
            have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
            have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
            have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
            push_cast at h10r
            have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
            linarith
        · push Not at hex_4
          have hle3 : ∀ j : Fin 6, (fib j).card ≤ 3 := fun j => by have := hbig j; have := hex_4 j; omega
          obtain ⟨S_rem, hS_rem_sub, hS_rem_c⟩ := Finset.exists_subset_card_eq (by rw [card_erase_of_mem huS, hScard]; omega : 3 ≤ (S.erase u).card)
          let S' := insert u S_rem
          have hS'sub : S' ⊆ S := insert_subset huS (hS_rem_sub.trans (erase_subset _ _))
          have hS'c : S'.card = 4 := by rw [card_insert_of_notMem (fun h => (mem_erase.mp (hS_rem_sub h)).1 rfl), hS_rem_c]
          let D := insert w₁ S'
          have hD_c : D.card ≤ 5 := (card_insert_le _ _).trans (by omega)
          have hD_conn : (G.induce (D : Set V)).Connected :=
            connected_insert_star G w₁ S' fun s hs => hw₁_S s (hS'sub hs)
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            rcases hpart v with rfl | hvS | ⟨j, hvj⟩
            · exact hvno u (mem_insert_of_mem (mem_insert_self _ _)) hzu.symm
            · by_cases hvS' : v ∈ S'; exact hvnotD (mem_insert_of_mem hvS')
              exact hvno w₁ (mem_insert_self _ _) (hw₁_S v hvS)
            · have := (hdegS_lb j v hvj).1; have := hle3 j
              obtain ⟨s, hsS', hsv⟩ := hS_sub_cov S' hS'sub v (by omega)
              exact hvno s (mem_insert_of_mem hsS') hsv
          have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
          have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
          have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
          push_cast at h10r
          have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
          linarith
      · -- `Δ = 4, u ∈ S`:
        have hΔ4_eq : Δ = 4 := by omega
        have hle3 : ∀ j : Fin 6, (fib j).card ≤ 3 := fun j => by
          have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ j)
          have hge5 : 5 ≤ ∑ t ∈ Finset.univ.erase j, (fib t).card := by
            calc 5 = ∑ _t ∈ Finset.univ.erase j, 1 := by
                  rw [sum_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]; norm_num
              _ ≤ _ := sum_le_sum fun t _ => hfib_pos t
          omega
        by_cases hex_3 : ∃ i₃ : Fin 6, (fib i₃).card = 3
        · obtain ⟨i₃, hi₃_3⟩ := hex_3
          have hoth1 : ∀ j ≠ i₃, (fib j).card = 1 := fun j hj => by
            have hj_er : j ∈ Finset.univ.erase i₃ := mem_erase.mpr ⟨hj, mem_univ _⟩
            have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i₃)
            have hsp2 := add_sum_erase (Finset.univ.erase i₃) (fun t => (fib t).card) hj_er
            have hge4 : 4 ≤ ∑ t ∈ (Finset.univ.erase i₃).erase j, (fib t).card := by
              calc 4 = ∑ _t ∈ (Finset.univ.erase i₃).erase j, 1 := by
                    rw [sum_const, card_erase_of_mem hj_er, card_erase_of_mem (mem_univ i₃), card_univ, Fintype.card_fin]; norm_num
                _ ≤ _ := sum_le_sum fun t _ => hfib_pos t
            have := hfib_pos j; omega
          have hsum_ge6 : 6 ≤ ∑ v ∈ fib i₃, (G.neighborFinset v ∩ S).card := by
            calc 6 = ∑ _v ∈ fib i₃, 2 := by rw [sum_const, hi₃_3, smul_eq_mul]
              _ ≤ _ := sum_le_sum fun v hv => by have := (hdegS_lb i₃ v hv).1; have hu := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S); omega
          have hex_s2 : ∃ s₀ ∈ S, 2 ≤ (G.neighborFinset s₀ ∩ fib i₃).card := by
            by_contra hno2; push Not at hno2
            have hswap : ∑ v ∈ fib i₃, (G.neighborFinset v ∩ S).card =
                ∑ s ∈ S, (G.neighborFinset s ∩ fib i₃).card :=
              sum_degS_swap_s5 G S (fib i₃)
            have hle5 : ∑ s ∈ S, (G.neighborFinset s ∩ fib i₃).card ≤ 5 := by
              calc ∑ s ∈ S, (G.neighborFinset s ∩ fib i₃).card ≤ ∑ _s ∈ S, 1 := sum_le_sum fun s hs => by have := hno2 s hs; omega
                _ = 5 := by rw [sum_const, hScard, smul_eq_mul, mul_one]
            omega
          obtain ⟨s₀, hs₀S, h2⟩ := hex_s2
          let D := ({w₁, u, s₀} : Finset V)
          have hD_c : D.card ≤ 3 :=
            (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))
          have hD_conn : (G.induce (D : Set V)).Connected := by
            have heq : ({s₀, w₁, u} : Finset V) = D := by ext x; simp [D]; tauto
            rw [← heq]
            exact connected_insert_of_adj G ({w₁, u} : Finset V)
              (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G (hw₁_S u huS)))
              s₀ w₁ (mem_insert_self _ _) (hw₁_S s₀ hs₀S)
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_sub : Uncov ⊆ fib i₃ \ G.neighborFinset s₀ := fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            rcases hpart v with rfl | hvS | ⟨j, hvj⟩
            · exact absurd hzu.symm (hvno u (mem_insert_of_mem (mem_insert_self _ _)))
            · exact absurd (hw₁_S v hvS) (hvno w₁ (mem_insert_self _ _))
            · by_cases hji : j = i₃
              · exact mem_sdiff.mpr ⟨hji ▸ hvj, fun h => hvno s₀ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) ((G.mem_neighborFinset s₀ v).mp h)⟩
              · have hj1 := hoth1 j hji
                exact absurd (hfull_of_S5 v (by have hnz : ¬ G.Adj z v := hzw_ex j hj1 v hvj; have := (hdegS_lb j v hvj).2 hnz; have hu := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S); omega) s₀ hs₀S).symm (hvno s₀ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
          have hUncov_le : Uncov.card ≤ 1 := by
            have h1 := card_le_card hUncov_sub
            have h2 : (fib i₃ \ G.neighborFinset s₀).card = (fib i₃).card - (G.neighborFinset s₀ ∩ fib i₃).card := by
              rw [card_sdiff, inter_comm]
            omega
          have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
          have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
          have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
          push_cast at h10r
          have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
          linarith
        · push Not at hex_3
          have hle2 : ∀ j : Fin 6, (fib j).card ≤ 2 := fun j => by have := hle3 j; have := hex_3 j; omega
          obtain ⟨S_rem, hS_rem_sub, hS_rem_c⟩ := Finset.exists_subset_card_eq (by rw [card_erase_of_mem huS, hScard]; omega : 2 ≤ (S.erase u).card)
          let S' := insert u S_rem
          have hS'sub : S' ⊆ S := insert_subset huS (hS_rem_sub.trans (erase_subset _ _))
          have hS'c : S'.card = 3 := by rw [card_insert_of_notMem (fun h => (mem_erase.mp (hS_rem_sub h)).1 rfl), hS_rem_c]
          let D := insert w₁ S'
          have hD_c : D.card ≤ 4 := (card_insert_le _ _).trans (by omega)
          have hD_conn : (G.induce (D : Set V)).Connected :=
            connected_insert_star G w₁ S' fun s hs => hw₁_S s (hS'sub hs)
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            rcases hpart v with rfl | hvS | ⟨j, hvj⟩
            · exact hvno u (mem_insert_of_mem (mem_insert_self _ _)) hzu.symm
            · by_cases hvS' : v ∈ S'; exact hvnotD (mem_insert_of_mem hvS')
              exact hvno w₁ (mem_insert_self _ _) (hw₁_S v hvS)
            · have := (hdegS_lb j v hvj).1; have := hle2 j
              obtain ⟨s, hsS', hsv⟩ := hS_sub_cov S' hS'sub v (by omega)
              exact hvno s (mem_insert_of_mem hsS') hsv
          have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
          have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
          have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
          push_cast at h10r
          have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
          linarith
  · -- `u ∈ fib j₀` (`2 ≤ (fib j₀).card ≤ 4`):
    have hj0_ge2 : 2 ≤ (fib j₀).card := by
      by_contra hlt; have := hfib_pos j₀; exact hzw_ex j₀ (by omega) u huj₀ hzu
    have hj0_le4 : (fib j₀).card ≤ 4 := by have := hbig j₀; omega
    have hu_S_pos : 0 < (G.neighborFinset u ∩ S).card := by have := (hdegS_lb j₀ u huj₀).1; have hu := card_le_card (inter_subset_right : G.neighborFinset u ∩ S ⊆ S); omega
    obtain ⟨s₀, hs₀⟩ := card_pos.mp hu_S_pos
    have hs₀S := (mem_inter.mp hs₀).2
    have hus₀ := (G.mem_neighborFinset u s₀).mp (mem_inter.mp hs₀).1
    by_cases hΔ7 : Δ = 7
    · let D := insert u (insert w₁ S)
      have hD_c : D.card ≤ 7 := (card_insert_le _ _).trans (Nat.succ_le_succ (by rw [card_insert_of_notMem (mem_filter.mp hw₁).2.1.2, hScard]))
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_of_adj G (insert w₁ S) (connected_insert_star G w₁ S hw₁_S) u s₀ (mem_insert_of_mem hs₀S) hus₀.symm
      let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
      have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
        have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
        rcases hpart v with rfl | hvS | ⟨j, hvj⟩
        · exact hvno u (mem_insert_self _ _) hzu.symm
        · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem hvS))
        · have := (hdegS_lb j v hvj).1; have := hbig j
          obtain ⟨s, hs⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ S).card)
          exact hvno s (mem_insert_of_mem (mem_insert_of_mem (mem_inter.mp hs).2)) ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm
      have habs := cds_absorption G hConn D ⟨w₁, mem_insert_of_mem (mem_insert_self _ _)⟩ hD_conn
      have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
      have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
      push_cast at h10r
      have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
      linarith
    · by_cases hΔ6 : Δ = 6
      · -- `∑ fib = 10` (`Δ = 6`), `u ∈ fib j₀`:
        -- Any `v` with `(G.neighborFinset v ∩ S).card = 1` must be in a size-4 fiber `i₄` AND hit `z`!
        -- Note if `u ∈ fib i₄` (`j₀ = i₄`, `|fib i₄| = 4`): `D = {w₁, u, ...}` with `S' = S.erase s_drop` (`s_drop ≠ s₀`, wait: any `v ∈ fib i₄` with `deg_S(v) = 1` has `deg_F(v) = 3` so `v ~ u`!!)!
        -- And if `u ∉ fib i₄`: `|(G.neighborFinset z ∩ fib i₄)| ≤ 3`, so at most 3 vertices in `fib i₄` have `deg_S = 1`, their `S`-neighbors cover ≤ 3 vertices of `S`, leaving `s_drop` (`|S'| = 4`)!
        --Wait: we also need `S'` to hit `u` (`(G.neighborFinset u ∩ S').Nonempty`)!
        -- Notice: if `∃ i₄` with `(fib i₄).card = 4`: `4 + 2 + 1+1+1+1 = 10`, so `j₀ ≠ i₄` implies `(fib j₀).card = 2`, hence `|N(u) ∩ S| ≥ 3`, so `N(u) ∩ S'` has `≥ 2` vertices for ANY `4`-element `S'`!
        let bad1 := Finset.univ.filter (fun v => v ≠ u ∧ ¬ G.Adj u v ∧ ∃ i : Fin 6, v ∈ fib i ∧ (G.neighborFinset v ∩ S).card = 1)
        have hex_drop : ∃ s_drop ∈ S, (G.neighborFinset u ∩ S.erase s_drop).Nonempty ∧
            ∀ v ∈ bad1, ¬ G.Adj s_drop v := by
          by_cases hbad_e : bad1 = ∅
          · obtain ⟨s_drop, hs_drop⟩ := card_pos.mp (by rw [card_erase_of_mem hs₀S, hScard]; omega : 0 < (S.erase s₀).card)
            refine ⟨s_drop, (mem_erase.mp hs_drop).2, ⟨s₀, mem_inter.mpr ⟨(mem_inter.mp hs₀).1, mem_erase.mpr ⟨(mem_erase.mp hs_drop).1.symm, hs₀S⟩⟩⟩,
              fun v hv => absurd hv (hbad_e ▸ notMem_empty v)⟩
          · obtain ⟨v_b, hv_b⟩ := nonempty_iff_ne_empty.mpr hbad_e
            have hi₄_ex : ∃ i₄ : Fin 6, (fib i₄).card = 4 ∧ v_b ∈ fib i₄ := by
              obtain ⟨_, _, i₄, hvi₄, h1⟩ := (mem_filter.mp hv_b).2
              have := (hdegS_lb i₄ v_b hvi₄).1; have := hbig i₄
              exact ⟨i₄, by omega, hvi₄⟩
            obtain ⟨i₄, hi₄_4, _⟩ := hi₄_ex
            have hj0_ne : j₀ ≠ i₄ := fun h => by
              obtain ⟨hv_ne', hnuv', i', hvi', h1'⟩ := (mem_filter.mp hv_b).2
              have hi'4 : (fib i').card = 4 := by
                have hb := (hdegS_lb i' v_b hvi').1; have := hbig i'; omega
              have hij : i' = i₄ := by
                by_contra hne
                have hmem : i₄ ∈ Finset.univ.erase i' := mem_erase.mpr ⟨fun hh => hne hh.symm, mem_univ _⟩
                have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i')
                have hsp2 := add_sum_erase (Finset.univ.erase i') (fun t => (fib t).card) hmem
                have hge4 : 4 ≤ ∑ t ∈ (Finset.univ.erase i').erase i₄, (fib t).card := by
                  calc 4 = ∑ _t ∈ (Finset.univ.erase i').erase i₄, 1 := by
                        rw [sum_const, card_erase_of_mem hmem, card_erase_of_mem (mem_univ i'),
                          card_univ, Fintype.card_fin]; norm_num
                    _ ≤ _ := sum_le_sum fun t _ => hfib_pos t
                have hi4c := hi₄_4
                omega
              rw [hij] at hvi'
              have hvbz : G.Adj z v_b := by
                by_contra hnz
                have hb := (hdegS_lb i₄ v_b hvi').2 hnz
                have := hbig i₄
                omega
              obtain ⟨⟨hvbz', hvbnS⟩, hfvb⟩ := (mem_filter.mp hvi').2
              have hsub : G.neighborFinset v_b ⊆ insert z ((fib i₄).erase v_b ∪ (G.neighborFinset v_b ∩ S)) := fun x hx => by
                have hvx := (G.mem_neighborFinset v_b x).mp hx
                by_cases hxz : x = z
                · exact hxz ▸ mem_insert_self _ _
                by_cases hxS : x ∈ S
                · exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨hx, hxS⟩))
                · exact mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨hvx.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
                    (hno ⟨v_b, hvbz', hvbnS⟩ ⟨x, hxz, hxS⟩ hvx).symm.trans hfvb⟩⟩))
              have hdisj : Disjoint ((fib i₄).erase v_b) (G.neighborFinset v_b ∩ S) := Finset.disjoint_left.mpr fun x h1' h2 =>
                (mem_filter.mp (mem_of_mem_erase h1')).2.1.2 (mem_inter.mp h2).2
              have hzc : z ∉ ((fib i₄).erase v_b ∪ (G.neighborFinset v_b ∩ S)) := fun h' => by
                rcases mem_union.mp h' with h1' | h2
                · exact (mem_filter.mp (mem_of_mem_erase h1')).2.1.1 rfl
                · exact hzS (mem_inter.mp h2).2
              have hcu : (insert z ((fib i₄).erase v_b ∪ (G.neighborFinset v_b ∩ S))).card ≤ 5 := by
                rw [card_insert_of_notMem hzc, card_union_of_disjoint hdisj, card_erase_of_mem hvi']
                have := hbig i₄
                omega
              have hdeg := hrest v_b hvbz'
              rw [← G.card_neighborFinset_eq_degree] at hdeg
              have heq := eq_of_subset_of_card_le hsub (by omega)
              have hu_in : u ∈ insert z ((fib i₄).erase v_b ∪ (G.neighborFinset v_b ∩ S)) :=
                mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨hv_ne'.symm, h ▸ huj₀⟩))
              exact hnuv' ((G.mem_neighborFinset v_b u).mp (heq ▸ hu_in)).symm
            -- So `j₀ ≠ i₄`: `(fib j₀).card = 2`, hence `|N(u) ∩ S| ≥ 3`, AND `bad1 ⊆ G.neighborFinset z \ {u}` (`|bad1| ≤ 3`)!
            have hj0_2 : (fib j₀).card = 2 := by
              have hj0_er : j₀ ∈ Finset.univ.erase i₄ := mem_erase.mpr ⟨hj0_ne, mem_univ _⟩
              have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i₄)
              have hsp2 := add_sum_erase (Finset.univ.erase i₄) (fun t => (fib t).card) hj0_er
              have hge4 : 4 ≤ ∑ t ∈ (Finset.univ.erase i₄).erase j₀, (fib t).card := by
                calc 4 = ∑ _t ∈ (Finset.univ.erase i₄).erase j₀, 1 := by
                      rw [sum_const, card_erase_of_mem hj0_er, card_erase_of_mem (mem_univ i₄), card_univ, Fintype.card_fin]; norm_num
                  _ ≤ _ := sum_le_sum fun t _ => hfib_pos t
              omega
            have hbad_le3 : bad1.card ≤ 3 := by
              have hsub : insert u bad1 ⊆ G.neighborFinset z := fun x hx => by
                rcases mem_insert.mp hx with rfl | hxb
                · exact hu_z
                · obtain ⟨_, _, i', hxi', h1'⟩ := (mem_filter.mp hxb).2
                  by_contra hnz
                  have := (hdegS_lb i' x hxi').2 (fun h => hnz ((G.mem_neighborFinset z x).mpr h))
                  have := hbig i'; omega
              have h1 := card_le_card hsub
              rw [card_insert_of_notMem (fun h => (mem_filter.mp h).2.1 rfl), G.card_neighborFinset_eq_degree] at h1; omega
            let badS := bad1.biUnion (fun v => G.neighborFinset v ∩ S)
            have hbadS_le3 : badS.card ≤ 3 := by
              have h1 : badS.card ≤ ∑ v ∈ bad1, (G.neighborFinset v ∩ S).card := card_biUnion_le
              have h2 : ∑ v ∈ bad1, (G.neighborFinset v ∩ S).card ≤ bad1.card := by
                calc ∑ v ∈ bad1, (G.neighborFinset v ∩ S).card ≤ ∑ _v ∈ bad1, 1 := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2.2.2.choose_spec.2; omega
                  _ = bad1.card := by rw [sum_const, smul_eq_mul, mul_one]
              omega
            obtain ⟨s_drop, hs_drop⟩ := card_pos.mp (by
              have h1 : (badS ∩ S).card ≤ badS.card := card_le_card inter_subset_left
              rw [card_sdiff]
              omega : 0 < (S \ badS).card)
            have hs_dropS : s_drop ∈ S := (mem_sdiff.mp hs_drop).1
            have huS4 : 3 ≤ (G.neighborFinset u ∩ S).card := by have := (hdegS_lb j₀ u huj₀).1; have hu := card_le_card (inter_subset_right : G.neighborFinset u ∩ S ⊆ S); omega
            have hs_u_pos : 0 < (G.neighborFinset u ∩ S.erase s_drop).card := by
              have hsub : (G.neighborFinset u ∩ S).erase s_drop ⊆ G.neighborFinset u ∩ S.erase s_drop := fun s hs =>
                mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hs).2).1, mem_erase.mpr ⟨(mem_erase.mp hs).1, (mem_inter.mp (mem_erase.mp hs).2).2⟩⟩
              have h1 := card_le_card hsub
              by_cases hm : s_drop ∈ G.neighborFinset u ∩ S
              · rw [card_erase_of_mem hm] at h1; omega
              · rw [erase_eq_of_notMem hm] at h1; omega
            refine ⟨s_drop, hs_dropS, card_pos.mp hs_u_pos, fun v hv hsv => ?_⟩
            exact (mem_sdiff.mp hs_drop).2 (mem_biUnion.mpr ⟨v, hv, mem_inter.mpr ⟨(G.mem_neighborFinset v s_drop).mpr hsv.symm, hs_dropS⟩⟩)
        obtain ⟨s_drop, hs_dropS, ⟨s_u, hs_u⟩, hno_bad⟩ := hex_drop
        have hs_uS' : s_u ∈ S.erase s_drop := (mem_inter.mp hs_u).2
        have hus_u : G.Adj u s_u := (G.mem_neighborFinset u s_u).mp (mem_inter.mp hs_u).1
        let S' := S.erase s_drop
        have hS'c : S'.card = 4 := by rw [card_erase_of_mem hs_dropS, hScard]
        let D := insert u (insert w₁ S')
        have hD_c : D.card ≤ 6 := (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by omega)))
        have hD_conn : (G.induce (D : Set V)).Connected :=
          connected_insert_of_adj G (insert w₁ S')
            (connected_insert_star G w₁ S' fun s hs => hw₁_S s (erase_subset _ _ hs))
            u s_u (mem_insert_of_mem hs_uS') hus_u.symm
        let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
        have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
          have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
          rcases hpart v with rfl | hvS | ⟨j, hvj⟩
          · exact hvno u (mem_insert_self _ _) hzu.symm
          · by_cases hvs : v = s_drop
            · exact hvno w₁ (mem_insert_of_mem (mem_insert_self _ _)) (hw₁_S v hvS)
            · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hvs, hvS⟩)))
          · have := (hdegS_lb j v hvj).1; have := hbig j
            by_cases h1 : (G.neighborFinset v ∩ S).card = 1
            · by_cases huv : v = u; exact hvnotD (huv ▸ mem_insert_self _ _)
              by_cases hadj_uv : G.Adj u v; exact hvno u (mem_insert_self _ _) hadj_uv
              have hv_bad : v ∈ bad1 := mem_filter.mpr ⟨mem_univ v, huv, hadj_uv, j, hvj, h1⟩
              obtain ⟨s, hs⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ S).card)
              have hsS := (mem_inter.mp hs).2
              have hsv := ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm
              have hne : s ≠ s_drop := fun h => hno_bad v hv_bad (h ▸ hsv)
              exact hvno s (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hne, hsS⟩))) hsv
            · obtain ⟨s, hsS', hsv⟩ := hS_sub_cov S' (erase_subset _ _) v (by omega)
              exact hvno s (mem_insert_of_mem (mem_insert_of_mem hsS')) hsv
        have habs := cds_absorption G hConn D ⟨w₁, mem_insert_of_mem (mem_insert_self _ _)⟩ hD_conn
        have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
        have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
        push_cast at h10r
        have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
        linarith
      · -- `Δ ≤ 5, u ∈ fib j₀`:
        by_cases hΔ5 : Δ = 5
        · by_cases hex_4 : ∃ i₄ : Fin 6, (fib i₄).card = 4
          · obtain ⟨i₄, hi₄_4⟩ := hex_4
            have hoth1 : ∀ j ≠ i₄, (fib j).card = 1 := fun j hj => by
              have hj_er : j ∈ Finset.univ.erase i₄ := mem_erase.mpr ⟨hj, mem_univ _⟩
              have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i₄)
              have hsp2 := add_sum_erase (Finset.univ.erase i₄) (fun t => (fib t).card) hj_er
              have hge4 : 4 ≤ ∑ t ∈ (Finset.univ.erase i₄).erase j, (fib t).card := by
                calc 4 = ∑ _t ∈ (Finset.univ.erase i₄).erase j, 1 := by
                      rw [sum_const, card_erase_of_mem hj_er, card_erase_of_mem (mem_univ i₄), card_univ, Fintype.card_fin]; norm_num
                  _ ≤ _ := sum_le_sum fun t _ => hfib_pos t
              have := hfib_pos j; omega
            have hj0_eq : j₀ = i₄ := by by_contra hne; have := hoth1 j₀ hne; omega
            subst hj0_eq
            by_cases hex_s2 : ∃ s ∈ G.neighborFinset u ∩ S, 2 ≤ (G.neighborFinset s ∩ fib j₀).card
            · obtain ⟨s₀', hs₀', h2⟩ := hex_s2
              have hs₀'S := (mem_inter.mp hs₀').2
              have hus₀' := (G.mem_neighborFinset u s₀').mp (mem_inter.mp hs₀').1
              let D := ({w₁, s₀', u} : Finset V)
              have hD_c : D.card ≤ 3 :=
                (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))
              have hD_conn : (G.induce (D : Set V)).Connected :=
                connected_insert_of_adj G ({s₀', u} : Finset V)
                  (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G hus₀'.symm))
                  w₁ s₀' (mem_insert_self _ _) (hw₁_S s₀' hs₀'S).symm
              let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
              have hUncov_sub : Uncov ⊆ fib j₀ \ G.neighborFinset s₀' := fun v hv => by
                have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                rcases hpart v with rfl | hvS | ⟨j, hvj⟩
                · exact absurd hzu.symm (hvno u (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
                · exact absurd (hw₁_S v hvS) (hvno w₁ (mem_insert_self _ _))
                · by_cases hji : j = j₀
                  · exact mem_sdiff.mpr ⟨hji ▸ hvj, fun h => hvno s₀' (mem_insert_of_mem (mem_insert_self _ _)) ((G.mem_neighborFinset s₀' v).mp h)⟩
                  · have hj1 := hoth1 j hji
                    exact absurd (hfull_of_S5 v (by have hnz : ¬ G.Adj z v := hzw_ex j hj1 v hvj; have := (hdegS_lb j v hvj).2 hnz; have hu := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S); omega) s₀' hs₀'S).symm (hvno s₀' (mem_insert_of_mem (mem_insert_self _ _)))
              have hUncov_le : Uncov.card ≤ 2 := by
                have h1 := card_le_card hUncov_sub
                have h2 : (fib j₀ \ G.neighborFinset s₀').card = (fib j₀).card - (G.neighborFinset s₀' ∩ fib j₀).card := by
                  rw [card_sdiff, inter_comm]
                omega
              have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
              have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
              have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
              push_cast at h10r
              have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
              linarith
            · push Not at hex_s2
              by_cases hu_S2 : (G.neighborFinset u ∩ S).card ≤ 2
              · have hu_F2 : 2 ≤ (G.neighborFinset u ∩ fib j₀).card := by
                  obtain ⟨⟨huz, hunS⟩, hfu⟩ := (mem_filter.mp huj₀).2
                  have hsub : G.neighborFinset u ⊆ insert z ((G.neighborFinset u ∩ fib j₀) ∪ (G.neighborFinset u ∩ S)) := fun x hx => by
                    have hux := (G.mem_neighborFinset u x).mp hx
                    by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
                    by_cases hxS : x ∈ S; exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨hx, hxS⟩))
                    exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
                      (hno ⟨u, huz, hunS⟩ ⟨x, hxz, hxS⟩ hux).symm.trans hfu⟩⟩))
                  have h1 := (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ (card_union_le _ _)))
                  have hdeg := hrest u huz; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
                let D := ({w₁, s₀, u} : Finset V)
                have hD_c : D.card ≤ 3 :=
                  (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))
                have hD_conn : (G.induce (D : Set V)).Connected :=
                  connected_insert_of_adj G ({s₀, u} : Finset V)
                    (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G hus₀.symm))
                    w₁ s₀ (mem_insert_self _ _) (hw₁_S s₀ hs₀S).symm
                let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                have hUncov_sub : Uncov ⊆ (fib j₀).erase u \ G.neighborFinset u := fun v hv => by
                  have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                  rcases hpart v with rfl | hvS | ⟨j, hvj⟩
                  · exact absurd hzu.symm (hvno u (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
                  · exact absurd (hw₁_S v hvS) (hvno w₁ (mem_insert_self _ _))
                  · by_cases hji : j = j₀
                    · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hvnotD (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))), hji ▸ hvj⟩,
                        fun h => hvno u (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) ((G.mem_neighborFinset u v).mp h)⟩
                    · have hj1 := hoth1 j hji
                      exact absurd (hfull_of_S5 v (by have hnz : ¬ G.Adj z v := hzw_ex j hj1 v hvj; have := (hdegS_lb j v hvj).2 hnz; have hu := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S); omega) s₀ hs₀S).symm (hvno s₀ (mem_insert_of_mem (mem_insert_self _ _)))
                have hUncov_le : Uncov.card ≤ 1 := by
                  have h1 := card_le_card hUncov_sub
                  rw [card_sdiff, card_erase_of_mem huj₀] at h1
                  have h3 : G.neighborFinset u ∩ (fib j₀).erase u = G.neighborFinset u ∩ fib j₀ := by
                    ext x
                    constructor
                    · intro hx
                      obtain ⟨hadj, hx'⟩ := mem_inter.mp hx
                      obtain ⟨-, hxf⟩ := mem_erase.mp hx'
                      exact mem_inter.mpr ⟨hadj, hxf⟩
                    · intro hx
                      obtain ⟨hadj, hxf⟩ := mem_inter.mp hx
                      exact mem_inter.mpr ⟨hadj, mem_erase.mpr ⟨((G.mem_neighborFinset u x).mp hadj).ne.symm, hxf⟩⟩
                  rw [h3] at h1
                  omega
                have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
                have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
                have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
                push_cast at h10r
                have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
                linarith
              · -- `3 ≤ |N(u) ∩ S|` and every `s ∈ N(u) ∩ S` hits ONLY `u` in `fib j₀`!
                have hu_S3 : 3 ≤ (G.neighborFinset u ∩ S).card := by omega
                have hno_uS_oth : ∀ v' ∈ (fib j₀).erase u, ∀ s ∈ G.neighborFinset u ∩ S, ¬ G.Adj s v' := fun v' hv' s hs hsv => by
                  have hsub : {u, v'} ⊆ G.neighborFinset s ∩ fib j₀ := fun x hx => by
                    rcases mem_insert.mp hx with h1 | h1
                    · rw [h1]; exact mem_inter.mpr ⟨(G.mem_neighborFinset s u).mpr ((G.mem_neighborFinset u s).mp (mem_inter.mp hs).1).symm, huj₀⟩
                    · rw [mem_singleton.mp h1]; exact mem_inter.mpr ⟨(G.mem_neighborFinset s v').mpr hsv, erase_subset _ _ hv'⟩
                  have h1 := card_le_card hsub; rw [card_pair (mem_erase.mp hv').1.symm] at h1
                  have := hex_s2 s hs; omega
                obtain ⟨v', hv'⟩ := card_pos.mp (by rw [card_erase_of_mem huj₀, hi₄_4]; omega : 0 < ((fib j₀).erase u).card)
                have hv'F : v' ∈ fib j₀ := erase_subset _ _ hv'
                have hv'_S_le2 : (G.neighborFinset v' ∩ S).card ≤ 2 := by
                  have hsub : G.neighborFinset v' ∩ S ⊆ S \ (G.neighborFinset u ∩ S) := fun s hs =>
                    mem_sdiff.mpr ⟨(mem_inter.mp hs).2, fun h => hno_uS_oth v' hv' s h ((G.mem_neighborFinset v' s).mp (mem_inter.mp hs).1).symm⟩
                  have h1 := card_le_card hsub; rw [card_sdiff_of_subset inter_subset_right] at h1; omega
                have hv'_F2 : 2 ≤ (G.neighborFinset v' ∩ fib j₀).card := by
                  obtain ⟨⟨hv'z, hv'nS⟩, hfv'⟩ := (mem_filter.mp hv'F).2
                  have hsub : G.neighborFinset v' ⊆ insert z ((G.neighborFinset v' ∩ fib j₀) ∪ (G.neighborFinset v' ∩ S)) := fun x hx => by
                    have hvx := (G.mem_neighborFinset v' x).mp hx
                    by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
                    by_cases hxS : x ∈ S; exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨hx, hxS⟩))
                    exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
                      (hno ⟨v', hv'z, hv'nS⟩ ⟨x, hxz, hxS⟩ hvx).symm.trans hfv'⟩⟩))
                  have h1 := (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ (card_union_le _ _)))
                  have hdeg := hrest v' hv'z; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
                by_cases huv' : G.Adj u v'
                · let D := ({w₁, s₀, u, v'} : Finset V)
                  have hD_c : D.card ≤ 4 :=
                    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))))
                  have hD_conn : (G.induce (D : Set V)).Connected := by
                    have h1 : (G.induce (({w₁, s₀, u} : Finset V) : Set V)).Connected :=
                      connected_insert_of_adj G ({s₀, u} : Finset V)
                        (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G hus₀.symm))
                        w₁ s₀ (mem_insert_self _ _) (hw₁_S s₀ hs₀S).symm
                    have heq : ({v', w₁, s₀, u} : Finset V) = D := by ext x; simp [D]; tauto
                    rw [← heq]
                    exact connected_insert_of_adj G ({w₁, s₀, u} : Finset V) h1 v' u
                      (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) huv' 
                  let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                  have hUncov_sub : Uncov ⊆ ((fib j₀).erase u).erase v' \ G.neighborFinset v' := fun v hv => by
                    have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                    rcases hpart v with rfl | hvS | ⟨j, hvj⟩
                    · exact absurd hzu.symm (hvno u (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
                    · exact absurd (hw₁_S v hvS) (hvno w₁ (mem_insert_self _ _))
                    · by_cases hji : j = j₀
                      · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hvnotD (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))),
                          mem_erase.mpr ⟨fun h => hvnotD (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))), hji ▸ hvj⟩⟩,
                          fun h => hvno v' (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))) ((G.mem_neighborFinset v' v).mp h)⟩
                      · have hj1 := hoth1 j hji
                        exact absurd (hfull_of_S5 v (by have hnz : ¬ G.Adj z v := hzw_ex j hj1 v hvj; have := (hdegS_lb j v hvj).2 hnz; have hu := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S); omega) s₀ hs₀S).symm (hvno s₀ (mem_insert_of_mem (mem_insert_self _ _)))
                  have hUncov_le : Uncov.card ≤ 1 := by
                    have h1 := card_le_card hUncov_sub
                    rw [card_sdiff, card_erase_of_mem hv', card_erase_of_mem huj₀] at h1
                    have hu_mem : u ∈ G.neighborFinset v' ∩ fib j₀ :=
                      mem_inter.mpr ⟨(G.mem_neighborFinset v' u).mpr huv'.symm, huj₀⟩
                    have hsub2 : (G.neighborFinset v' ∩ fib j₀).erase u ⊆ G.neighborFinset v' ∩ ((fib j₀).erase u).erase v' := by
                      intro x hx
                      obtain ⟨hxne, hxint⟩ := mem_erase.mp hx
                      obtain ⟨hadj, hxf⟩ := mem_inter.mp hxint
                      exact mem_inter.mpr ⟨hadj, mem_erase.mpr ⟨((G.mem_neighborFinset v' x).mp hadj).ne.symm,
                        mem_erase.mpr ⟨hxne, hxf⟩⟩⟩
                    have h2 := card_le_card hsub2
                    rw [card_erase_of_mem hu_mem] at h2
                    omega
                  have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
                  have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
                  have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
                  push_cast at h10r
                  have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
                  linarith
                · -- `¬ G.Adj u v'`, so `G.neighborFinset v' ∩ ((fib j₀).erase u).erase v'` has size `= 2` (dominates ALL of `(fib j₀).erase u`)!
                  have hv'_S_pos : 0 < (G.neighborFinset v' ∩ S).card := by have := (hdegS_lb j₀ v' hv'F).1; have hu := card_le_card (inter_subset_right : G.neighborFinset v' ∩ S ⊆ S); omega
                  obtain ⟨s₁, hs₁⟩ := card_pos.mp hv'_S_pos
                  have hs₁S := (mem_inter.mp hs₁).2
                  have hv's₁ := (G.mem_neighborFinset v' s₁).mp (mem_inter.mp hs₁).1
                  have hv'_dom_oth : ∀ x ∈ (fib j₀).erase u, x = v' ∨ G.Adj v' x := fun x hx => by
                    have hsub : G.neighborFinset v' ∩ fib j₀ ⊆ ((fib j₀).erase u).erase v' := fun y hy =>
                      mem_erase.mpr ⟨((G.mem_neighborFinset v' y).mp (mem_inter.mp hy).1).ne.symm,
                        mem_erase.mpr ⟨fun h => huv' (h ▸ (G.mem_neighborFinset v' y).mp (mem_inter.mp hy).1).symm, (mem_inter.mp hy).2⟩⟩
                    have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hv', card_erase_of_mem huj₀, hi₄_4]; omega)
                    by_cases hxv : x = v'; exact Or.inl hxv
                    exact Or.inr ((G.mem_neighborFinset v' x).mp (mem_inter.mp (heq ▸ mem_erase.mpr ⟨hxv, hx⟩)).1)
                  let D := ({w₁, s₀, s₁, v', u} : Finset V)
                  have hD_c : D.card ≤ 5 :=
                    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ
                      ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))))))
                  have hD_conn : (G.induce (D : Set V)).Connected := by
                    have h0 : (G.induce (({w₁, s₀} : Finset V) : Set V)).Connected :=
                      isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G (hw₁_S s₀ hs₀S))
                    have h1 : (G.induce (({w₁, s₀, s₁} : Finset V) : Set V)).Connected := by
                      have heq : ({s₁, w₁, s₀} : Finset V) = ({w₁, s₀, s₁} : Finset V) := by ext x; simp; tauto
                      rw [← heq]
                      exact connected_insert_of_adj G ({w₁, s₀} : Finset V) h0 s₁ w₁ (mem_insert_self _ _) (hw₁_S s₁ hs₁S)
                    have h2 : (G.induce (({w₁, s₀, s₁, v'} : Finset V) : Set V)).Connected := by
                      have heq : ({v', w₁, s₀, s₁} : Finset V) = ({w₁, s₀, s₁, v'} : Finset V) := by ext x; simp; tauto
                      rw [← heq]
                      exact connected_insert_of_adj G ({w₁, s₀, s₁} : Finset V) h1 v' s₁
                        (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) hv's₁.symm
                    have heq3 : ({u, w₁, s₀, s₁, v'} : Finset V) = D := by ext x; simp [D]; tauto
                    rw [← heq3]
                    exact connected_insert_of_adj G ({w₁, s₀, s₁, v'} : Finset V) h2 u s₀
                      (mem_insert_of_mem (mem_insert_self _ _)) hus₀.symm
                  let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                  have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
                    have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                    rcases hpart v with rfl | hvS | ⟨j, hvj⟩
                    · exact hvno u (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))) hzu.symm
                    · exact hvno w₁ (mem_insert_self _ _) (hw₁_S v hvS)
                    · by_cases hji : j = j₀
                      · by_cases hvu : v = u; exact hvnotD (hvu ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))
                        rcases hv'_dom_oth v (mem_erase.mpr ⟨hvu, hji ▸ hvj⟩) with rfl | hvv
                        · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
                        · exact hvno v' (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) hvv
                      · have hj1 := hoth1 j hji
                        exact hvno s₀ (mem_insert_of_mem (mem_insert_self _ _)) (hfull_of_S5 v (by have hnz : ¬ G.Adj z v := hzw_ex j hj1 v hvj; have := (hdegS_lb j v hvj).2 hnz; have hu := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S); omega) s₀ hs₀S).symm
                  have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
                  have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
                  have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
                  push_cast at h10r
                  have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
                  linarith
          · push Not at hex_4
            have hle3 : ∀ j : Fin 6, (fib j).card ≤ 3 := fun j => by have := hbig j; have := hex_4 j; omega
            -- Pick `S' ⊆ S` of size 3 containing `s₀` and covering ALL vertices of `V \ (insert z S ∪ {u})`!
            have hex_S' : ∃ S' : Finset V, S' ⊆ S ∧ S'.card = 3 ∧ s₀ ∈ S' ∧
                ∀ j : Fin 6, ∀ v ∈ fib j, v ≠ u → ∃ s ∈ S', G.Adj s v := by
              by_cases hex_3 : ∃ i₃ : Fin 6, (fib i₃).card = 3
              · obtain ⟨i₃, hi₃_3⟩ := hex_3
                have hoth2 : ∀ j ≠ i₃, (fib j).card ≤ 2 := fun j hj => by
                  have hj_er : j ∈ Finset.univ.erase i₃ := mem_erase.mpr ⟨hj, mem_univ _⟩
                  have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i₃)
                  have hsp2 := add_sum_erase (Finset.univ.erase i₃) (fun t => (fib t).card) hj_er
                  have hge4 : 4 ≤ ∑ t ∈ (Finset.univ.erase i₃).erase j, (fib t).card := by
                    calc 4 = ∑ _t ∈ (Finset.univ.erase i₃).erase j, 1 := by
                          rw [sum_const, card_erase_of_mem hj_er, card_erase_of_mem (mem_univ i₃), card_univ, Fintype.card_fin]; norm_num
                      _ ≤ _ := sum_le_sum fun t _ => hfib_pos t
                  omega
                have hsum_ge6 : 6 ≤ ∑ v ∈ fib i₃, (G.neighborFinset v ∩ S).card := by
                  calc 6 = ∑ _v ∈ fib i₃, 2 := by rw [sum_const, hi₃_3, smul_eq_mul]
                    _ ≤ _ := sum_le_sum fun v hv => by have := (hdegS_lb i₃ v hv).1; have hu := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S); omega
                have hex_s2 : ∃ s_hit ∈ S, 2 ≤ (G.neighborFinset s_hit ∩ fib i₃).card := by
                  by_contra hno2; push Not at hno2
                  have hswap : ∑ v ∈ fib i₃, (G.neighborFinset v ∩ S).card =
                      ∑ s ∈ S, (G.neighborFinset s ∩ fib i₃).card :=
                    sum_degS_swap_s5 G S (fib i₃)
                  have hle5 : ∑ s ∈ S, (G.neighborFinset s ∩ fib i₃).card ≤ 5 := by
                    calc ∑ s ∈ S, (G.neighborFinset s ∩ fib i₃).card ≤ ∑ _s ∈ S, 1 := sum_le_sum fun s hs => by have := hno2 s hs; omega
                      _ = 5 := by rw [sum_const, hScard, smul_eq_mul, mul_one]
                  omega
                obtain ⟨s_hit, hs_hitS, hs_hit2⟩ := hex_s2
                -- `fib i₃ \ (insert u (G.neighborFinset s_hit))` has size ≤ 1!
                let F_rem := (fib i₃).erase u \ G.neighborFinset s_hit
                have hF_rem_le1 : F_rem.card ≤ 1 := by
                  by_cases hji : j₀ = i₃
                  · subst hji; by_cases hus : G.Adj s_hit u
                    · have hsub : (G.neighborFinset s_hit ∩ fib j₀).erase u ⊆ G.neighborFinset s_hit ∩ (fib j₀).erase u := fun x hx =>
                        mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hx).2).1, mem_erase.mpr ⟨(mem_erase.mp hx).1, (mem_inter.mp (mem_erase.mp hx).2).2⟩⟩
                      have h1 := card_le_card hsub
                      rw [card_erase_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset s_hit u).mpr hus, huj₀⟩)] at h1
                      have h2 : F_rem.card = (fib j₀).card - 1 - (G.neighborFinset s_hit ∩ (fib j₀).erase u).card := by
                        dsimp only [F_rem]; rw [card_sdiff, card_erase_of_mem huj₀, inter_comm]
                      omega
                    · have hsub : G.neighborFinset s_hit ∩ fib j₀ ⊆ G.neighborFinset s_hit ∩ (fib j₀).erase u := fun x hx =>
                        mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h => hus (h ▸ (G.mem_neighborFinset s_hit x).mp (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩
                      have h1 := card_le_card hsub
                      have h2 : F_rem.card = (fib j₀).card - 1 - (G.neighborFinset s_hit ∩ (fib j₀).erase u).card := by
                        dsimp only [F_rem]; rw [card_sdiff, card_erase_of_mem huj₀, inter_comm]
                      omega
                  · have hdisj : ∀ x, x ∈ fib j₀ → x ∉ fib i₃ := fun x hx hy =>
                      (Finset.disjoint_left.mp (hfib_disj (mem_univ j₀) (mem_univ i₃) hji)) hx hy
                    have h2 : F_rem.card = (fib i₃).card - (G.neighborFinset s_hit ∩ fib i₃).card := by
                      dsimp only [F_rem]; rw [erase_eq_of_notMem (fun h => hdisj u huj₀ h), card_sdiff, inter_comm]
                    omega
                -- Pick `s_rem ∈ S`: if `F_rem` has a vertex `v_rem`, pick `s_rem ∈ N(v_rem) ∩ S`, else `s₀`!
                have hex_srem : ∃ s_rem ∈ S, ∀ v ∈ F_rem, G.Adj s_rem v := by
                  by_cases hFe : F_rem = ∅
                  · exact ⟨s₀, hs₀S, fun v hv => absurd hv (hFe ▸ notMem_empty v)⟩
                  · obtain ⟨v_rem, hv_rem⟩ := nonempty_iff_ne_empty.mpr hFe
                    have hv_F : v_rem ∈ fib i₃ := erase_subset _ _ (mem_sdiff.mp hv_rem).1
                    have hpos : 0 < (G.neighborFinset v_rem ∩ S).card := by have := (hdegS_lb i₃ v_rem hv_F).1; have hu := card_le_card (inter_subset_right : G.neighborFinset v_rem ∩ S ⊆ S); omega
                    obtain ⟨s_rem, hs_rem⟩ := card_pos.mp hpos
                    have heq : F_rem = {v_rem} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hv_rem) hF_rem_le1).symm
                    exact ⟨s_rem, (mem_inter.mp hs_rem).2, fun v hv => by
                      rw [heq] at hv; rw [mem_singleton.mp hv]; exact ((G.mem_neighborFinset v_rem s_rem).mp (mem_inter.mp hs_rem).1).symm⟩
                obtain ⟨s_rem, hs_remS, hs_rem_cov⟩ := hex_srem
                let S0 : Finset V := {s₀, s_hit, s_rem}
                have hS0_sub : S0 ⊆ S := insert_subset hs₀S (insert_subset hs_hitS (singleton_subset_iff.mpr hs_remS))
                have hS0_c : S0.card ≤ 3 :=
                  (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))
                obtain ⟨S_ext, hS_ext_sub, hS_ext_c⟩ := Finset.exists_subset_card_eq (by rw [card_sdiff, inter_comm, inter_eq_right.mpr hS0_sub, hScard]; omega : 3 - S0.card ≤ (S \ S0).card)
                refine ⟨S0 ∪ S_ext, union_subset hS0_sub (hS_ext_sub.trans sdiff_subset), ?_, mem_union_left _ (mem_insert_self _ _), fun j v hv hvu => ?_⟩
                · rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (hS_ext_sub h2)).2 h1), hS_ext_c]; omega
                · by_cases hji : j = i₃
                  · by_cases hvs : G.Adj s_hit v
                    · exact ⟨s_hit, mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _)), hvs⟩
                    · have hvF : v ∈ F_rem := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvu, hji ▸ hv⟩, fun h => hvs ((G.mem_neighborFinset s_hit v).mp h)⟩
                      exact ⟨s_rem, mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))), hs_rem_cov v hvF⟩
                  · have hj2 := hoth2 j hji
                    have := (hdegS_lb j v hv).1
                    have hSc3 : (S0 ∪ S_ext).card = 3 := by
                      rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (hS_ext_sub h2)).2 h1), hS_ext_c]; omega
                    exact hS_sub_cov (S0 ∪ S_ext) (union_subset hS0_sub (hS_ext_sub.trans sdiff_subset)) v (by omega)
              · push Not at hex_3
                have hle2 : ∀ j : Fin 6, (fib j).card ≤ 2 := fun j => by have := hle3 j; have := hex_3 j; omega
                obtain ⟨S_rem, hS_rem_sub, hS_rem_c⟩ := Finset.exists_subset_card_eq (by rw [card_erase_of_mem hs₀S, hScard]; omega : 2 ≤ (S.erase s₀).card)
                let S' := insert s₀ S_rem
                have hS'sub : S' ⊆ S := insert_subset hs₀S (hS_rem_sub.trans (erase_subset _ _))
                have hS'c : S'.card = 3 := by rw [card_insert_of_notMem (fun h => (mem_erase.mp (hS_rem_sub h)).1 rfl), hS_rem_c]
                refine ⟨S', hS'sub, hS'c, mem_insert_self _ _, fun j v hv _ => ?_⟩
                have := (hdegS_lb j v hv).1; have := hle2 j
                exact hS_sub_cov S' hS'sub v (by omega)
            obtain ⟨S', hS'sub, hS'c, hs₀S', hS'cov⟩ := hex_S'
            let D := insert u (insert w₁ S')
            have hD_c : D.card ≤ 5 := (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by omega)))
            have hD_conn : (G.induce (D : Set V)).Connected :=
              connected_insert_of_adj G (insert w₁ S')
                (connected_insert_star G w₁ S' fun s hs => hw₁_S s (hS'sub hs))
                u s₀ (mem_insert_of_mem hs₀S') hus₀.symm
            let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
            have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
              have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
              rcases hpart v with rfl | hvS | ⟨j, hvj⟩
              · exact hvno u (mem_insert_self _ _) hzu.symm
              · by_cases hvS' : v ∈ S'; exact hvnotD (mem_insert_of_mem (mem_insert_of_mem hvS'))
                exact hvno w₁ (mem_insert_of_mem (mem_insert_self _ _)) (hw₁_S v hvS)
              · by_cases hvu : v = u; exact hvnotD (hvu ▸ mem_insert_self _ _)
                obtain ⟨s, hsS', hsv⟩ := hS'cov j v hvj hvu
                exact hvno s (mem_insert_of_mem (mem_insert_of_mem hsS')) hsv
            have habs := cds_absorption G hConn D ⟨w₁, mem_insert_of_mem (mem_insert_self _ _)⟩ hD_conn
            have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
            have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
            push_cast at h10r
            have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
            linarith
        · -- `Δ = 4, u ∈ fib j₀`:
          have hΔ4_eq : Δ = 4 := by omega
          have hle3 : ∀ j : Fin 6, (fib j).card ≤ 3 := fun j => by
            have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ j)
            have hge5 : 5 ≤ ∑ t ∈ Finset.univ.erase j, (fib t).card := by
              calc 5 = ∑ _t ∈ Finset.univ.erase j, 1 := by
                    rw [sum_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]; norm_num
                _ ≤ _ := sum_le_sum fun t _ => hfib_pos t
            omega
          by_cases hex_3 : ∃ i₃ : Fin 6, (fib i₃).card = 3
          · obtain ⟨i₃, hi₃_3⟩ := hex_3
            have hoth1 : ∀ j ≠ i₃, (fib j).card = 1 := fun j hj => by
              have hj_er : j ∈ Finset.univ.erase i₃ := mem_erase.mpr ⟨hj, mem_univ _⟩
              have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i₃)
              have hsp2 := add_sum_erase (Finset.univ.erase i₃) (fun t => (fib t).card) hj_er
              have hge4 : 4 ≤ ∑ t ∈ (Finset.univ.erase i₃).erase j, (fib t).card := by
                calc 4 = ∑ _t ∈ (Finset.univ.erase i₃).erase j, 1 := by
                      rw [sum_const, card_erase_of_mem hj_er, card_erase_of_mem (mem_univ i₃), card_univ, Fintype.card_fin]; norm_num
                  _ ≤ _ := sum_le_sum fun t _ => hfib_pos t
              have := hfib_pos j; omega
            have hj0_eq : j₀ = i₃ := by by_contra hne; have := hoth1 j₀ hne; omega
            subst hj0_eq
            have hsum_ge6 : 6 ≤ ∑ v ∈ fib j₀, (G.neighborFinset v ∩ S).card := by
              calc 6 = ∑ _v ∈ fib j₀, 2 := by rw [sum_const, hi₃_3, smul_eq_mul]
                _ ≤ _ := sum_le_sum fun v hv => by have := (hdegS_lb j₀ v hv).1; have hu := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S); omega
            have hex_s2 : ∃ s_hit ∈ S, 2 ≤ (G.neighborFinset s_hit ∩ fib j₀).card := by
              by_contra hno2; push Not at hno2
              have hswap : ∑ v ∈ fib j₀, (G.neighborFinset v ∩ S).card =
                  ∑ s ∈ S, (G.neighborFinset s ∩ fib j₀).card :=
                sum_degS_swap_s5 G S (fib j₀)
              have hle5 : ∑ s ∈ S, (G.neighborFinset s ∩ fib j₀).card ≤ 5 := by
                calc ∑ s ∈ S, (G.neighborFinset s ∩ fib j₀).card ≤ ∑ _s ∈ S, 1 := sum_le_sum fun s hs => by have := hno2 s hs; omega
                  _ = 5 := by rw [sum_const, hScard, smul_eq_mul, mul_one]
              omega
            obtain ⟨s_hit, hs_hitS, hs_hit2⟩ := hex_s2
            by_cases hus : G.Adj u s_hit
            · let D := ({w₁, s_hit, u} : Finset V)
              have hD_c : D.card ≤ 3 :=
                (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))
              have hD_conn : (G.induce (D : Set V)).Connected :=
                connected_insert_of_adj G ({s_hit, u} : Finset V)
                  (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G hus.symm))
                  w₁ s_hit (mem_insert_self _ _) (hw₁_S s_hit hs_hitS).symm
              let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
              have hUncov_sub : Uncov ⊆ fib j₀ \ G.neighborFinset s_hit := fun v hv => by
                have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                rcases hpart v with rfl | hvS | ⟨j, hvj⟩
                · exact absurd hzu.symm (hvno u (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
                · exact absurd (hw₁_S v hvS) (hvno w₁ (mem_insert_self _ _))
                · by_cases hji : j = j₀
                  · exact mem_sdiff.mpr ⟨hji ▸ hvj, fun h => hvno s_hit (mem_insert_of_mem (mem_insert_self _ _)) ((G.mem_neighborFinset s_hit v).mp h)⟩
                  · have hj1 := hoth1 j hji
                    exact absurd (hfull_of_S5 v (by have hnz : ¬ G.Adj z v := hzw_ex j hj1 v hvj; have := (hdegS_lb j v hvj).2 hnz; have hu := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S); omega) s_hit hs_hitS).symm (hvno s_hit (mem_insert_of_mem (mem_insert_self _ _)))
              have hUncov_le : Uncov.card ≤ 1 := by
                have h1 := card_le_card hUncov_sub
                have h2 : (fib j₀ \ G.neighborFinset s_hit).card = (fib j₀).card - (G.neighborFinset s_hit ∩ fib j₀).card := by
                  rw [card_sdiff, inter_comm]
                omega
              have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
              have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
              have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
              push_cast at h10r
              have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
              linarith
            · -- `¬ G.Adj u s_hit`: `s_hit` hits BOTH other vertices of `fib j₀`, so `D = {w₁, s₀, s_hit, u}` (`|D| ≤ 4`, `Uncov = ∅`)!
              have hs_hit_oth : ∀ v ∈ (fib j₀).erase u, G.Adj s_hit v := fun v hv => by
                have hsub : G.neighborFinset s_hit ∩ fib j₀ ⊆ (fib j₀).erase u := fun x hx =>
                  mem_erase.mpr ⟨fun h => hus (h ▸ (G.mem_neighborFinset s_hit x).mp (mem_inter.mp hx).1).symm, (mem_inter.mp hx).2⟩
                have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem huj₀, hi₃_3]; omega)
                exact (G.mem_neighborFinset s_hit v).mp (mem_inter.mp (heq ▸ hv)).1
              let D := ({w₁, s₀, s_hit, u} : Finset V)
              have hD_c : D.card ≤ 4 :=
                (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))))
              have hD_conn : (G.induce (D : Set V)).Connected := by
                have h1 : (G.induce (({w₁, s₀, s_hit} : Finset V) : Set V)).Connected := by
                  have heq : ({s_hit, w₁, s₀} : Finset V) = ({w₁, s₀, s_hit} : Finset V) := by ext x; simp; tauto
                  rw [← heq]
                  exact connected_insert_of_adj G ({w₁, s₀} : Finset V)
                    (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G (hw₁_S s₀ hs₀S)))
                    s_hit w₁ (mem_insert_self _ _) (hw₁_S s_hit hs_hitS)
                have heq2 : ({u, w₁, s₀, s_hit} : Finset V) = D := by ext x; simp [D]; tauto
                rw [← heq2]
                exact connected_insert_of_adj G ({w₁, s₀, s_hit} : Finset V) h1 u s₀
                  (mem_insert_of_mem (mem_insert_self _ _)) hus₀.symm
              let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
              have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
                have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                rcases hpart v with rfl | hvS | ⟨j, hvj⟩
                · exact hvno u (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))) hzu.symm
                · exact hvno w₁ (mem_insert_self _ _) (hw₁_S v hvS)
                · by_cases hji : j = j₀
                  · by_cases hvu : v = u; exact hvnotD (hvu ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
                    exact hvno s_hit (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) (hs_hit_oth v (mem_erase.mpr ⟨hvu, hji ▸ hvj⟩))
                  · have hj1 := hoth1 j hji
                    exact hvno s₀ (mem_insert_of_mem (mem_insert_self _ _)) (hfull_of_S5 v (by have hnz : ¬ G.Adj z v := hzw_ex j hj1 v hvj; have := (hdegS_lb j v hvj).2 hnz; have hu := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S); omega) s₀ hs₀S).symm
              have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
              have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
              have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
              push_cast at h10r
              have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
              linarith
          · push Not at hex_3
            have hle2 : ∀ j : Fin 6, (fib j).card ≤ 2 := fun j => by have := hle3 j; have := hex_3 j; omega
            -- `(1, 1, 1, 1, 2, 2)`: at most one other fiber `j₂ ≠ j₀` has size 2!
            have hS'_ex : ∃ s_a ∈ G.neighborFinset u ∩ S, ∃ s_b ∈ G.neighborFinset u ∩ S, s_a ≠ s_b ∧
                ∀ j : Fin 6, j ≠ j₀ → ∀ v ∈ fib j, G.Adj s_a v ∨ G.Adj s_b v := by
              have huS3 : 3 ≤ (G.neighborFinset u ∩ S).card := by have := (hdegS_lb j₀ u huj₀).1; have := hle2 j₀; omega
              by_cases hex_j2 : ∃ j₂ : Fin 6, j₂ ≠ j₀ ∧ (fib j₂).card = 2
              · obtain ⟨j₂, hj₂_ne, hj₂_2⟩ := hex_j2
                have hoth1 : ∀ j ≠ j₀, j ≠ j₂ → (fib j).card = 1 := fun j hj1 hj2 => by
                  have hj_er : j ∈ Finset.univ.erase j₀ := mem_erase.mpr ⟨hj1, mem_univ _⟩
                  have hj₂_er : j₂ ∈ Finset.univ.erase j₀ := mem_erase.mpr ⟨hj₂_ne, mem_univ _⟩
                  have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ j₀)
                  have hsp2 := add_sum_erase (Finset.univ.erase j₀) (fun t => (fib t).card) hj₂_er
                  have hsp3 := add_sum_erase ((Finset.univ.erase j₀).erase j₂) (fun t => (fib t).card) (mem_erase.mpr ⟨hj2, hj_er⟩)
                  have hge3 : 3 ≤ ∑ t ∈ ((Finset.univ.erase j₀).erase j₂).erase j, (fib t).card := by
                    calc 3 = ∑ _t ∈ ((Finset.univ.erase j₀).erase j₂).erase j, 1 := by
                          rw [sum_const, card_erase_of_mem (mem_erase.mpr ⟨hj2, hj_er⟩), card_erase_of_mem hj₂_er,
                            card_erase_of_mem (mem_univ j₀), card_univ, Fintype.card_fin]; norm_num
                      _ ≤ _ := sum_le_sum fun t _ => hfib_pos t
                  have := hfib_pos j; have := hfib_pos j₀; omega
                obtain ⟨v1, v2, h12, heq_j2⟩ := Finset.card_eq_two.mp hj₂_2
                have h1_S3 : 3 ≤ (G.neighborFinset v1 ∩ S).card := by have := (hdegS_lb j₂ v1 (heq_j2 ▸ mem_insert_self _ _)).1; omega
                have h2_S3 : 3 ≤ (G.neighborFinset v2 ∩ S).card := by have := (hdegS_lb j₂ v2 (heq_j2 ▸ mem_insert_of_mem (mem_singleton_self _))).1; omega
                have hex_sa : ((G.neighborFinset u ∩ S) ∩ (G.neighborFinset v1 ∩ S)).Nonempty := by
                  by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
                  have h1 := card_le_card (union_subset (inter_subset_right : G.neighborFinset u ∩ S ⊆ S) (inter_subset_right : G.neighborFinset v1 ∩ S ⊆ S))
                  rw [card_union_of_disjoint (disjoint_iff_inter_eq_empty.mpr h0)] at h1; omega
                have hex_sb : ((G.neighborFinset u ∩ S) ∩ (G.neighborFinset v2 ∩ S)).Nonempty := by
                  by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
                  have h1 := card_le_card (union_subset (inter_subset_right : G.neighborFinset u ∩ S ⊆ S) (inter_subset_right : G.neighborFinset v2 ∩ S ⊆ S))
                  rw [card_union_of_disjoint (disjoint_iff_inter_eq_empty.mpr h0)] at h1; omega
                obtain ⟨s_a, hsa⟩ := hex_sa
                obtain ⟨s_b, hsb⟩ := hex_sb
                have hsa_u := (mem_inter.mp hsa).1; have hsa_1 := (mem_inter.mp hsa).2
                have hsb_u := (mem_inter.mp hsb).1; have hsb_2 := (mem_inter.mp hsb).2
                have h_cov : ∀ s1 s2 : V, s1 ∈ S → s2 ∈ S → (G.Adj s1 v1 ∨ G.Adj s2 v1) → (G.Adj s1 v2 ∨ G.Adj s2 v2) →
                    ∀ j ≠ j₀, ∀ v ∈ fib j, G.Adj s1 v ∨ G.Adj s2 v := fun s1 s2 hs1 hs2 hc1 hc2 j hj v hv => by
                  by_cases hj2 : j = j₂
                  · rw [hj2, heq_j2] at hv; rcases mem_insert.mp hv with rfl | h'
                    · exact hc1
                    · rw [mem_singleton.mp h']; exact hc2
                  · have hj1 := hoth1 j hj hj2
                    exact Or.inl (hfull_of_S5 v (by have hnz : ¬ G.Adj z v := hzw_ex j hj1 v hv; have := (hdegS_lb j v hv).2 hnz; have hu := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S); omega) s1 hs1).symm
                by_cases hab : s_a = s_b
                · obtain ⟨s_c, hsc⟩ := card_pos.mp (by rw [card_erase_of_mem hsa_u]; omega : 0 < ((G.neighborFinset u ∩ S).erase s_a).card)
                  refine ⟨s_a, hsa_u, s_c, (mem_erase.mp hsc).2, (mem_erase.mp hsc).1.symm,
                    h_cov s_a s_c (mem_inter.mp hsa_u).2 (mem_inter.mp (mem_erase.mp hsc).2).2
                      (Or.inl ((G.mem_neighborFinset v1 s_a).mp (mem_inter.mp hsa_1).1).symm)
                      (Or.inl (hab ▸ ((G.mem_neighborFinset v2 s_b).mp (mem_inter.mp hsb_2).1).symm))⟩
                · exact ⟨s_a, hsa_u, s_b, hsb_u, hab,
                    h_cov s_a s_b (mem_inter.mp hsa_u).2 (mem_inter.mp hsb_u).2
                      (Or.inl ((G.mem_neighborFinset v1 s_a).mp (mem_inter.mp hsa_1).1).symm)
                      (Or.inr ((G.mem_neighborFinset v2 s_b).mp (mem_inter.mp hsb_2).1).symm)⟩
              · push Not at hex_j2
                obtain ⟨s_a, hsa⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset u ∩ S).card)
                obtain ⟨s_b, hsb⟩ := card_pos.mp (by rw [card_erase_of_mem hsa]; omega : 0 < ((G.neighborFinset u ∩ S).erase s_a).card)
                refine ⟨s_a, hsa, s_b, (mem_erase.mp hsb).2, (mem_erase.mp hsb).1.symm, fun j hj v hv => ?_⟩
                have hj1 : (fib j).card = 1 := by have := hfib_pos j; have := hle2 j; have := hex_j2 j hj; omega
                exact Or.inl (hfull_of_S5 v (by have hnz : ¬ G.Adj z v := hzw_ex j hj1 v hv; have := (hdegS_lb j v hv).2 hnz; have hu := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S); omega) s_a (mem_inter.mp hsa).2).symm
            obtain ⟨s_a, hsa, s_b, hsb, hab, hcov_oth⟩ := hS'_ex
            have hsaS := (mem_inter.mp hsa).2; have husa := (G.mem_neighborFinset u s_a).mp (mem_inter.mp hsa).1
            have hsbS := (mem_inter.mp hsb).2; have husb := (G.mem_neighborFinset u s_b).mp (mem_inter.mp hsb).1
            let D := ({w₁, s_a, s_b, u} : Finset V)
            have hD_c : D.card ≤ 4 :=
              (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))))
            have hD_conn : (G.induce (D : Set V)).Connected := by
              have h1 : (G.induce (({w₁, s_a, s_b} : Finset V) : Set V)).Connected := by
                have heq : ({s_b, w₁, s_a} : Finset V) = ({w₁, s_a, s_b} : Finset V) := by ext x; simp; tauto
                rw [← heq]
                exact connected_insert_of_adj G ({w₁, s_a} : Finset V)
                  (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G (hw₁_S s_a hsaS)))
                  s_b w₁ (mem_insert_self _ _) (hw₁_S s_b hsbS)
              have heq2 : ({u, w₁, s_a, s_b} : Finset V) = D := by ext x; simp [D]; tauto
              rw [← heq2]
              exact connected_insert_of_adj G ({w₁, s_a, s_b} : Finset V) h1 u s_a
                (mem_insert_of_mem (mem_insert_self _ _)) husa.symm
            -- Check if `u'` (the other vertex of `fib j₀`) is missed by `D`: ONLY if `¬ G.Adj u u'` AND `¬ G.Adj s_a u'` AND `¬ G.Adj s_b u'`!
            -- Wait: if `¬ G.Adj u u'`, `|N(u') ∩ S| ≥ 4` (since `|(fib j₀).erase u'.erase u| = 0`), so `{s_a, s_b}` (`2` verts!) covers `u'` (`2 + 4 = 6 > 5`)!
            let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
            have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
              have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
              rcases hpart v with rfl | hvS | ⟨j, hvj⟩
              · exact hvno u (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))) hzu.symm
              · exact hvno w₁ (mem_insert_self _ _) (hw₁_S v hvS)
              · by_cases hj : j = j₀
                · by_cases hvu : v = u
                  · exact hvnotD (hvu ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
                  · have hnuu : ¬ G.Adj u v := fun h => hvno u (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))) h
                    have hvS4 : 4 ≤ (G.neighborFinset v ∩ S).card := by
                      obtain ⟨⟨hvz, hvnS⟩, hfv⟩ := (mem_filter.mp hvj).2
                      have heq_f : fib j₀ = {u, v} := by
                        have := hle2 j₀
                        exact (eq_of_subset_of_card_le (insert_subset huj₀ (singleton_subset_iff.mpr (hj ▸ hvj)))
                          (by rw [card_pair (Ne.symm hvu)]; omega)).symm
                      have hsub : G.neighborFinset v ⊆ insert z (G.neighborFinset v ∩ S) := fun x hx => by
                        have hvx := (G.mem_neighborFinset v x).mp hx
                        by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
                        by_cases hxS : x ∈ S; exact mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩)
                        exfalso
                        have hxf : x ∈ fib j₀ := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
                          (hno ⟨v, hvz, hvnS⟩ ⟨x, hxz, hxS⟩ hvx).symm.trans ((hj ▸ (mem_filter.mp hvj).2.2))⟩
                        rw [heq_f] at hxf; rcases mem_insert.mp hxf with rfl | h'
                        · exact hnuu hvx.symm
                        · rw [mem_singleton.mp h'] at hvx; exact G.irrefl hvx
                      have h1 := (card_le_card hsub).trans (card_insert_le _ _)
                      have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
                    obtain ⟨s, hs, hsv⟩ := hS_sub_cov {s_a, s_b} (insert_subset hsaS (singleton_subset_iff.mpr hsbS)) v (by rw [card_pair hab]; omega)
                    rcases mem_insert.mp hs with h1' | hs'
                    · rw [h1'] at hsv; exact hvno s_a (mem_insert_of_mem (mem_insert_self _ _)) hsv
                    · rw [mem_singleton.mp hs'] at hsv; exact hvno s_b (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) hsv
                · rcases hcov_oth j hj v hvj with h1 | h2
                  · exact hvno s_a (mem_insert_of_mem (mem_insert_self _ _)) h1
                  · exact hvno s_b (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) h2
            have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
            have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
            have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
            push_cast at h10r
            have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
            linarith

/-- **Residual socket `allbad`**: `¬hex_big`, a `z`-adjacent singleton exists, but there is
*no* `z`-adjacent full singleton (equivalently: every `z`-adjacent singleton misses one
element of `S`).  This is the leftover of GAP-S5-1. -/
def S5_k5_sock_nobig_allbad (G : SimpleGraph V) [DecidableRel G.Adj]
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
  , False

/-- `¬hex_big` branch of `delZ_k5_s5_14to17` (work 5969–7131) `⟸` the `allbad` socket. -/
theorem S5_k5_nobig2_proved (G : SimpleGraph V) [DecidableRel G.Adj]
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
      S5_k5_sock_nobig_allbad G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno → False := by
  intro fib hΔ7' hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb hfull_of_S5
    hS_sub_cov hbig hbad
  by_cases hzw : ∃ j : Fin 6, (fib j).card = 1 ∧ ∃ w ∈ fib j, G.Adj z w
  · by_cases hhub : ∃ j₁ : Fin 6, (fib j₁).card = 1 ∧ ∃ w₁ ∈ fib j₁,
        (∀ s ∈ S, G.Adj w₁ s) ∧ G.Adj z w₁
    · exact S5_k5_nobig_pos G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno
        hΔ7' hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb hfull_of_S5
        hS_sub_cov hbig hzw hhub
    · exact hbad hΔ7' fib hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb
        hfull_of_S5 hS_sub_cov hbig hzw hhub
  · exact S5_k5_nobig_neg G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno
      hΔ7' hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb hfull_of_S5
      hS_sub_cov hbig hzw

end WOWII190
