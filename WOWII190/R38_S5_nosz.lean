import WOWII190.R38_S5_fix1

/-!
# `R38_S5_nosz.lean` — the `¬hzw_ex` branch of `delZ_k5_s5_14to17` (work 5334–5968)

Standalone file: `import WOWII190.R38_S5_fix1` for the library, plus local copies of the
(private) helpers, plus the branch body extracted from `R38_S5_work.lean` with
`fib` a local let-definition (as in the original proof).
-/

set_option maxHeartbeats 1000000

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Local copies of `R38_S5_fix1` private helpers -/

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

/-- Lift a `ReachIn` witness from the induced subgraph back to `ReachIn G D`. -/

private lemma reachIn_of_induce {G : SimpleGraph V} {D : Finset V}
    (hD : (G.induce (D : Set V)).Connected) {x y : V} (hx : x ∈ D) (hy : y ∈ D) :
    ReachIn G D x y := by
  obtain ⟨w⟩ := hD ⟨x, hx⟩ ⟨y, hy⟩
  let f : G.induce (D : Set V) →g G := ⟨fun v => v.1, fun h => h⟩
  refine ⟨w.map f, ?_⟩
  intro u hu
  rw [SimpleGraph.Walk.support_map] at hu
  simp only [List.mem_map] at hu
  rcases hu with ⟨v, hv, rfl⟩
  exact v.2


private lemma exists_edge_leaving_k1 (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected)
    (A : Finset V) (hAne : A.Nonempty) (hBne : (Finset.univ \ A).Nonempty) :
    ∃ a ∈ A, ∃ b ∉ A, G.Adj a b := by
  obtain ⟨a₀, ha₀⟩ := hAne; obtain ⟨b₀, hb₀⟩ := hBne
  obtain ⟨p⟩ := hConn a₀ b₀
  have hwalk : ∀ {x y : V} (q : G.Walk x y), x ∈ A → y ∉ A → ∃ a ∈ A, ∃ b ∉ A, G.Adj a b := by
    intro x y q
    induction q with
    | nil => intro hx hnx; exact absurd hx hnx
    | @cons x w y hadj rest ih =>
      intro hx hny
      by_cases hw : w ∈ A
      · exact ih hw hny
      · exact ⟨x, hx, w, hw, hadj⟩
  exact hwalk p ha₀ (mem_sdiff.mp hb₀).2


private def k5_fib (z : V) (S : Finset V) (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6) (i : Fin 6) : Finset V :=
  Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)


private lemma hex_D5_s5_witness (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) (w₁ s₀ v_z v' : V)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6)
    (i_big : Fin 6)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hw₁_S : ∀ s ∈ S, G.Adj w₁ s)
    (hs₀S : s₀ ∈ S)
    (hvzs₀ : G.Adj v_z s₀)
    (hzv_z : G.Adj z v_z)
    (hv_zF : v_z ∈ k5_fib z S f i_big)
    (hv'F : v' ∈ k5_fib z S f i_big)
    (hv'er : v' ∈ (k5_fib z S f i_big).erase v_z)
    (hnv'_vz : ¬ G.Adj v_z v')
    (hfib_le : (k5_fib z S f i_big).card ≤ 6) :
    ∃ D : Finset V, D.card ≤ 5 ∧ (G.induce (D : Set V)).Connected ∧ w₁ ∈ D ∧
      (z ∈ D ∨ G.Adj v_z z) ∧ (∃ s ∈ S, s ∈ D) ∧ v_z ∈ D ∧ v' ∈ D := by
  let fib : Fin 6 → Finset V := k5_fib z S f
  have hv_zF' : v_z ∈ fib i_big := by simpa [fib] using hv_zF
  have hv'F' : v' ∈ fib i_big := by simpa [fib] using hv'F
  have hv'er' : v' ∈ (fib i_big).erase v_z := by simpa [fib] using hv'er
  have hfib_le' : (fib i_big).card ≤ 6 := by simpa [fib] using hfib_le
  by_cases hv'S : (G.neighborFinset v' ∩ S).Nonempty
  · obtain ⟨s₁, hs₁⟩ := hv'S
    have hs₁S := (mem_inter.mp hs₁).2
    have hv's₁ := (G.mem_neighborFinset v' s₁).mp (mem_inter.mp hs₁).1
    refine ⟨{w₁, s₀, s₁, v', v_z}, ?_, ?_, mem_insert_self _ _, Or.inr hzv_z.symm,
      ⟨s₀, hs₀S, mem_insert_of_mem (mem_insert_self _ _)⟩,
      mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))),
      mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))⟩
    · have := card_insert_le w₁ {s₀, s₁, v', v_z}; have := card_insert_le s₀ {s₁, v', v_z}
      have := card_insert_le s₁ {v', v_z}; have := card_insert_le v' ({v_z} : Finset V); rw [card_singleton] at *; omega
    · have h1 : (G.induce (({s₁, w₁, s₀} : Finset V) : Set V)).Connected :=
        connected_insert_of_adj G ({w₁, s₀} : Finset V)
          (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G (hw₁_S s₀ hs₀S)))
          s₁ w₁ (mem_insert_self w₁ ({s₀} : Finset V)) (hw₁_S s₁ hs₁S)
      have h2 : (G.induce (({s₁, w₁, s₀, v'} : Finset V) : Set V)).Connected := by
        have h2' := connected_insert_of_adj G ({s₁, w₁, s₀} : Finset V) h1 v' s₁
          (mem_insert_self s₁ ({w₁, s₀} : Finset V)) hv's₁.symm
        have heq2 : ({v', s₁, w₁, s₀} : Finset V) = ({s₁, w₁, s₀, v'} : Finset V) := by
          ext x; simp; tauto
        rw [← heq2]; exact h2'
      have heq : ({w₁, s₀, s₁, v', v_z} : Finset V) = insert v_z ({s₁, w₁, s₀, v'} : Finset V) := by
        ext x; simp; tauto
      rw [heq]
      exact connected_insert_of_adj G ({s₁, w₁, s₀, v'} : Finset V) h2 v_z s₀
        (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) hvzs₀.symm
  · have hv'z : G.Adj z v' := by
      by_contra hnz
      obtain ⟨⟨hv'z', hv'nS⟩, hfv'⟩ := (mem_filter.mp hv'F').2
      have hsub : G.neighborFinset v' ⊆ ((fib i_big).erase v_z).erase v' := fun x hx => by
        have hvx := (G.mem_neighborFinset v' x).mp hx
        by_cases hxz : x = z; exact absurd (hxz ▸ hvx.symm) hnz
        by_cases hxS : x ∈ S; exact absurd (mem_inter.mpr ⟨hx, hxS⟩) (fun h => hv'S ⟨x, h⟩)
        have hxvz : x ≠ v_z := fun h => hnv'_vz (h ▸ hvx).symm
        exact mem_erase.mpr ⟨hvx.ne.symm, mem_erase.mpr ⟨hxvz,
          mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨v', hv'z', hv'nS⟩ ⟨x, hxz, hxS⟩ hvx).symm.trans hfv'⟩⟩⟩
      have h1 := card_le_card hsub; rw [card_erase_of_mem (mem_erase.mpr ⟨(mem_erase.mp hv'er').1, hv'F'⟩), card_erase_of_mem hv_zF'] at h1
      have hdeg := hrest v' hv'z'; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
    refine ⟨{w₁, s₀, v_z, z, v'}, ?_, ?_, mem_insert_self _ _, Or.inl (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))),
      ⟨s₀, hs₀S, mem_insert_of_mem (mem_insert_self _ _)⟩,
      mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)),
      mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))⟩
    · have := card_insert_le w₁ {s₀, v_z, z, v'}; have := card_insert_le s₀ {v_z, z, v'}
      have := card_insert_le v_z {z, v'}; have := card_insert_le z ({v'} : Finset V); rw [card_singleton] at *; omega
    · have h1 : (G.induce (({v_z, w₁, s₀} : Finset V) : Set V)).Connected :=
        connected_insert_of_adj G ({w₁, s₀} : Finset V)
          (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G (hw₁_S s₀ hs₀S)))
          v_z s₀ (mem_insert_of_mem (mem_singleton_self _)) hvzs₀.symm
      have h2 : (G.induce (({v_z, w₁, s₀, z} : Finset V) : Set V)).Connected := by
        have h2' := connected_insert_of_adj G ({v_z, w₁, s₀} : Finset V) h1 z v_z
          (mem_insert_self v_z ({w₁, s₀} : Finset V)) hzv_z.symm
        have heq2 : ({z, v_z, w₁, s₀} : Finset V) = ({v_z, w₁, s₀, z} : Finset V) := by
          ext x; simp; tauto
        rw [← heq2]; exact h2'
      have heq : ({w₁, s₀, v_z, z, v'} : Finset V) = insert v' ({v_z, w₁, s₀, z} : Finset V) := by
        ext x; simp; tauto
      rw [heq]
      exact connected_insert_of_adj G ({v_z, w₁, s₀, z} : Finset V) h2 v' z
        (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))) hv'z


/-- Case `hex_vz` (∃ v_z ∈ fib i_big, G.Adj z v_z) of the `¬hzw_ex` branch (work 5336–5805). -/
theorem S5_k5_nosz_pos (G : SimpleGraph V) [DecidableRel G.Adj]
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
      (hex_i1 : ∃ i₁, (fib i₁).card = 1)
      (i_big : Fin 6)
      (hfib_big : 5 ≤ (fib i_big).card)
      (hΔ67 : 6 ≤ Δ)
      (S1 : Finset (Fin 6))
      (hS1_ge4 : 4 ≤ S1.card)
      (hoth_le2 : ∀ (j : Fin 6), j ≠ i_big → (fib j).card ≤ 2)
      (hex_2 : ∀ (j₂ : Fin 6), j₂ ≠ i_big → (fib j₂).card ≠ 2)
      (hall1 : ∀ (j : Fin 6), j ≠ i_big → (fib j).card = 1)
      (hfib_eq : (fib i_big).card = Δ - 1)
      (hsing_S' : ∀ (j : Fin 6), j ≠ i_big → ∀ w ∈ fib j, ∀ s ∈ S, G.Adj w s)
      (j₁ : Fin 6)
      (hj₁_ne : j₁ ≠ i_big)
      (w₁ : V)
      (hw₁ : w₁ ∈ fib j₁)
      (hw₁_S : ∀ s ∈ S, G.Adj w₁ s)
      (hw₁_z_if : (∃ j, j ≠ i_big ∧ ∃ w ∈ fib j, G.Adj z w) → G.Adj z w₁)
      (hzw_ex : ¬∃ j, j ≠ i_big ∧ ∃ w ∈ fib j, G.Adj z w)
      (hex_vz : ∃ v_z ∈ fib i_big, G.Adj z v_z),
      False := by
  intro fib hΔ7' hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb hfull_of_S5
    hS_sub_cov hex_i1 i_big hfib_big hΔ67 S1 hS1_ge4 hoth_le2 hex_2 hall1 hfib_eq hsing_S'
    j₁ hj₁_ne w₁ hw₁ hw₁_S hw₁_z_if hzw_ex hex_vz
  push Not at hzw_ex
  obtain ⟨v_z, hv_zF, hzv_z⟩ := hex_vz
  by_cases hvz_S : (G.neighborFinset v_z ∩ S).Nonempty
  · obtain ⟨s₀, hs₀⟩ := hvz_S
    have hs₀S := (mem_inter.mp hs₀).2
    have hvzs₀ := (G.mem_neighborFinset v_z s₀).mp (mem_inter.mp hs₀).1
    by_cases hdeg_F : Δ - 5 ≤ (G.neighborFinset v_z ∩ fib i_big).card
    · let D := ({w₁, s₀, v_z} : Finset V)
      have hD_c : D.card ≤ 3 := by
        dsimp only [D]
        have h1 := card_insert_le w₁ ({s₀, v_z} : Finset V)
        have h2 := card_insert_le s₀ ({v_z} : Finset V)
        have h2' : ({s₀, v_z} : Finset V).card ≤ 2 := by simpa using h2
        omega
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_of_adj G ({s₀, v_z} : Finset V)
          (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G hvzs₀.symm))
          w₁ s₀ (mem_insert_self _ _) (hw₁_S s₀ hs₀S).symm
      let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
      have hUncov_sub : Uncov ⊆ (fib i_big).erase v_z \ G.neighborFinset v_z := fun v hv => by
        have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
        rcases hpart v with rfl | hvS | ⟨j, hvj⟩
        · exact absurd hzv_z.symm (hvno v_z (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
        · exact absurd (hw₁_S v hvS) (hvno w₁ (mem_insert_self _ _))
        · by_cases hji : j = i_big
          · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hvnotD (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))), hji ▸ hvj⟩,
              fun h => hvno v_z (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) ((G.mem_neighborFinset v_z v).mp h)⟩
          · exact absurd (hsing_S' j hji v hvj s₀ hs₀S).symm (hvno s₀ (mem_insert_of_mem (mem_insert_self _ _)))
      have hUncov_le : Uncov.card ≤ Δ - 3 := by
        have h1 := card_le_card hUncov_sub
        have h3 : G.neighborFinset v_z ∩ (fib i_big).erase v_z = G.neighborFinset v_z ∩ fib i_big := by
          ext x; simp only [mem_inter, mem_erase, G.mem_neighborFinset]
          exact ⟨fun ⟨h, _, hx⟩ => ⟨h, hx⟩, fun ⟨h, hx⟩ => ⟨h, h.ne.symm, hx⟩⟩
        rw [card_sdiff, card_erase_of_mem hv_zF, h3] at h1
        rw [hfib_eq] at h1
        omega
      have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
      have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
      have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
      push_cast at h10r
      have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
      linarith
    · -- `(G.neighborFinset v_z ∩ fib i_big).card < Δ - 5` (`≤ 0` at `Δ = 6`, `≤ 1` at `Δ = 7`)!
      -- If `∃ s ∈ N(v_z) ∩ S` hitting `≥ 2` of `(fib i_big).erase v_z` (at `Δ = 7`) or `≥ 1` (at `Δ = 6`): `D = {w₁, s, v_z}` (`3` verts)!
      -- Wait: check how many neighbors `v_z` has in `S`: `≥ 5 - 1 - (Δ - 6) = 10 - Δ` (`4` at `Δ = 6`, `3` at `Δ = 7`)!
      have hv_z_S_ge : 10 - Δ ≤ (G.neighborFinset v_z ∩ S).card := by
        have h1 := (hdegS_lb i_big v_z hv_zF).1
        obtain ⟨⟨hvzz, hvznS⟩, hfvz⟩ := (mem_filter.mp hv_zF).2
        have hsub : G.neighborFinset v_z ⊆ insert z ((G.neighborFinset v_z ∩ fib i_big) ∪ (G.neighborFinset v_z ∩ S)) := fun x hx => by
          have hvx := (G.mem_neighborFinset v_z x).mp hx
          by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
          by_cases hxS : x ∈ S; exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨hx, hxS⟩))
          exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
            (hno ⟨v_z, hvzz, hvznS⟩ ⟨x, hxz, hxS⟩ hvx).symm.trans hfvz⟩⟩))
        have h2 := (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ (card_union_le _ _)))
        have hdeg := hrest v_z hvzz; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
      by_cases hex_s_hit : ∃ s ∈ G.neighborFinset v_z ∩ S,
          (Δ - 5) ≤ ((G.neighborFinset v_z ∪ G.neighborFinset s) ∩ (fib i_big).erase v_z).card
      · obtain ⟨s, hs, hcov⟩ := hex_s_hit
        have hsS := (mem_inter.mp hs).2
        have hvzs := (G.mem_neighborFinset v_z s).mp (mem_inter.mp hs).1
        let D := ({w₁, s, v_z} : Finset V)
        have hD_c : D.card ≤ 3 := by
          dsimp only [D]
          have h1 := card_insert_le w₁ ({s, v_z} : Finset V)
          have h2 := card_insert_le s ({v_z} : Finset V)
          have h2' : ({s, v_z} : Finset V).card ≤ 2 := by simpa using h2
          omega
        have hD_conn : (G.induce (D : Set V)).Connected :=
          connected_insert_of_adj G ({s, v_z} : Finset V)
            (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G hvzs.symm))
            w₁ s (mem_insert_self _ _) (hw₁_S s hsS).symm
        let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
        have hUncov_sub : Uncov ⊆ (fib i_big).erase v_z \ ((G.neighborFinset v_z ∪ G.neighborFinset s) ∩ (fib i_big).erase v_z) := fun v hv => by
          have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
          rcases hpart v with rfl | hvS | ⟨j, hvj⟩
          · exact absurd hzv_z.symm (hvno v_z (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
          · exact absurd (hw₁_S v hvS) (hvno w₁ (mem_insert_self _ _))
          · by_cases hji : j = i_big
            · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hvnotD (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))), hji ▸ hvj⟩,
                fun h => by
                  rcases mem_union.mp (mem_inter.mp h).1 with h1 | h2
                  · exact hvno v_z (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) ((G.mem_neighborFinset v_z v).mp h1)
                  · exact hvno s (mem_insert_of_mem (mem_insert_self _ _)) ((G.mem_neighborFinset s v).mp h2)⟩
            · exact absurd (hsing_S' j hji v hvj s hsS).symm (hvno s (mem_insert_of_mem (mem_insert_self _ _)))
        have hUncov_le : Uncov.card ≤ Δ - 3 := by
          have h1 := card_le_card hUncov_sub
          have hXsub : (G.neighborFinset v_z ∪ G.neighborFinset s) ∩ (fib i_big).erase v_z ⊆ (fib i_big).erase v_z :=
            inter_subset_right
          have hsd : ((fib i_big).erase v_z \ ((G.neighborFinset v_z ∪ G.neighborFinset s) ∩ (fib i_big).erase v_z)).card
              = (fib i_big).card - 1 - ((G.neighborFinset v_z ∪ G.neighborFinset s) ∩ (fib i_big).erase v_z).card := by
            rw [card_sdiff_of_subset hXsub, card_erase_of_mem hv_zF]
          rw [hsd, hfib_eq] at h1
          omega
        have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
        have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
        have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
        push_cast at h10r
        have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
        linarith
      · -- Wait: for EVERY `s ∈ N(v_z) ∩ S`, `|N(s) ∩ ((fib i_big).erase v_z \ N(v_z))| < Δ - 5 - |N(v_z) ∩ fib|`!
        -- Since `Δ = 6` gives `< 1` (`= 0`) and `Δ = 7` gives `< 2` (`≤ 1`):
        -- In fact, pick `v' ∈ (fib i_big).erase v_z \ G.neighborFinset v_z`!
        -- Wait: `(fib i_big).erase v_z \ G.neighborFinset v_z` has size ≥ 4 (at `Δ=6,7`)!
        -- Every `v' ∈ (fib i_big).erase v_z \ N(v_z)` has `v' ≁ v_z`, so `|N(v') ∩ fib_rem| ≤ |fib_rem| - 1`!
        -- Actually wait: if `Δ = 6`, EVERY `s ∈ N(v_z) ∩ S` (`≥ 4` verts in `S`!) has `ZERO` edges to `fib_5.erase v_z`!
        -- So EVERY `v' ∈ fib_5.erase v_z` (`4` verts) can only hit `≤ 1` vertex of `S` (the single vertex in `S \ N(v_z)`) AND `z` (`≤ 1`) AND `≤ 3` in `fib_5.erase v_z` (`1 + 1 + 3 = 5`),
        -- forcing `v'` to hit ALL `3` other vertices of `fib_5.erase v_z` (`v'` dominates `fib_5.erase v_z`)!!
        -- And if `v'` hits `s_o ∈ S`: `D = {w₁, s_o, v', z, v_z}` (`5` verts, `Uncov = ∅`, `5 < 6`); if `v'` misses `S` (`v' ~ z`): `D = {w₁, s₀, z, v_z, v'}` (`5` verts, `Uncov = ∅`, `5 < 6`)!!
        -- And at `Δ = 7` (`fib_6`): `|(G.neighborFinset v_z ∩ fib_6)| ≤ 1`, `|(N(v_z) ∩ S)| ≥ 3`, AND for EVERY `s ∈ N(v_z) ∩ S`, `|(N(v_z) ∪ N(s)) ∩ fib_6.erase v_z| ≤ 1` (`deg_S_in_v_z_neighbors(v') ≤ ...`):
        -- Wait: if `|N(v_z) ∩ fib_6| = 1`, THEN NO `s ∈ N(v_z) ∩ S` HITS ANY VERTEX IN `fib_6.erase v_z \ N(v_z)` (`4` verts)!
        -- And if `|N(v_z) ∩ fib_6| = 0`, `|N(v_z) ∩ S| ≥ 4`, and each `s ∈ N(v_z) ∩ S` hits `≤ 1` of `fib_6.erase v_z` (`5` verts)!
        -- IN BOTH CASES, `∑_{v' ∈ fib_6.erase v_z \ N(v_z)} |(N(v') ∩ (N(v_z) ∩ S))| ≤ 4` (if `= 0` hits ≤ 1 each for 4 s's => avg ≤ 4/5 < 1, so `∃ v'` hitting `0` of `N(v_z) ∩ S` AND `≤ 1` of `S`!!)!
        -- SO `∃ v' ∈ fib_6.erase v_z \ N(v_z)` WITH `deg_{fib}(v') ≥ 3` (`v' ~ z` or `deg_S ≤ 1`!), SO `D = {w₁, s_o (or s₀), z, v_z, v'}` (`5` verts) LEAVES **`≤ 2` (`= 1` at `Δ=7` when `deg_F(v') ≥ 3`? Wait `5 - 1 - 3 = 1`, `5 + 1 = 6 < 7`!!)**!!
        push Not at hex_s_hit
        let F_rem := (fib i_big).erase v_z \ G.neighborFinset v_z
        have hF_rem_ge4 : 4 ≤ F_rem.card := by
          have hsub : G.neighborFinset v_z ∩ (fib i_big).erase v_z ⊆ G.neighborFinset v_z ∩ fib i_big := by
            intro x hx
            exact mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_of_mem_erase (mem_inter.mp hx).2)⟩
          have h1 := card_le_card hsub
          dsimp only [F_rem]; rw [card_sdiff, card_erase_of_mem hv_zF]; omega
        -- Every `s ∈ N(v_z) ∩ S` hits `≤ 1` (if `Δ = 7 ∧ |N(v_z)∩F| = 0`) or `0` of `F_rem`!
        have hsum_Frem_le : ∑ v' ∈ F_rem, (G.neighborFinset v' ∩ (G.neighborFinset v_z ∩ S)).card ≤
            (if Δ = 7 ∧ (G.neighborFinset v_z ∩ fib i_big).card = 0 then (G.neighborFinset v_z ∩ S).card else 0) := by
          have hswap : ∑ v' ∈ F_rem, (G.neighborFinset v' ∩ (G.neighborFinset v_z ∩ S)).card =
              ∑ s ∈ G.neighborFinset v_z ∩ S, (G.neighborFinset s ∩ F_rem).card := by
            calc
              ∑ v' ∈ F_rem, (G.neighborFinset v' ∩ (G.neighborFinset v_z ∩ S)).card
                  = ∑ v' ∈ F_rem, ∑ s ∈ G.neighborFinset v_z ∩ S, (if G.Adj v' s then 1 else 0) := by
                      refine Finset.sum_congr rfl fun v' hv' => ?_
                      have heq : G.neighborFinset v' ∩ (G.neighborFinset v_z ∩ S) = (G.neighborFinset v_z ∩ S).filter (fun s => G.Adj v' s) := by
                        ext s; simp only [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset]; exact and_comm
                      rw [heq, Finset.card_eq_sum_ones, ← Finset.sum_filter]
              _   = ∑ s ∈ G.neighborFinset v_z ∩ S, ∑ v' ∈ F_rem, (if G.Adj v' s then 1 else 0) := by
                      rw [Finset.sum_comm]
              _   = ∑ s ∈ G.neighborFinset v_z ∩ S, (G.neighborFinset s ∩ F_rem).card := by
                      refine Finset.sum_congr rfl fun s hs => ?_
                      have heq : F_rem.filter (fun v' => G.Adj v' s) = G.neighborFinset s ∩ F_rem := by
                        ext v'; simp only [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset, adj_comm]; exact and_comm
                      rw [← Finset.sum_filter, Finset.card_eq_sum_ones, heq]
          rw [hswap]
          have hbd : ∀ s ∈ G.neighborFinset v_z ∩ S, (G.neighborFinset s ∩ F_rem).card ≤
              (if Δ = 7 ∧ (G.neighborFinset v_z ∩ fib i_big).card = 0 then 1 else 0) := fun s hs => by
            have hlt := hex_s_hit s hs
            have hdj : Disjoint (G.neighborFinset v_z ∩ (fib i_big).erase v_z) (G.neighborFinset s ∩ F_rem) :=
              Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).1
            have hsub_u : (G.neighborFinset v_z ∩ (fib i_big).erase v_z) ∪ (G.neighborFinset s ∩ F_rem) ⊆
                (G.neighborFinset v_z ∪ G.neighborFinset s) ∩ (fib i_big).erase v_z := fun x hx => by
              rcases mem_union.mp hx with h1 | h2
              · exact mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp h1).1, (mem_inter.mp h1).2⟩
              · exact mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp h2).1, (mem_sdiff.mp (mem_inter.mp h2).2).1⟩
            have hc_eq : (G.neighborFinset v_z ∩ (fib i_big).erase v_z).card = (G.neighborFinset v_z ∩ fib i_big).card := by
              congr 1; ext x; simp only [mem_inter, mem_erase, G.mem_neighborFinset]
              exact ⟨fun ⟨h, _, hx⟩ => ⟨h, hx⟩, fun ⟨h, hx⟩ => ⟨h, h.ne.symm, hx⟩⟩
            have h1 := (card_le_card hsub_u); rw [card_union_of_disjoint hdj, hc_eq] at h1
            split_ifs with h70
            · omega
            · omega
          calc ∑ s ∈ G.neighborFinset v_z ∩ S, (G.neighborFinset s ∩ F_rem).card
              ≤ ∑ _s ∈ G.neighborFinset v_z ∩ S, (if Δ = 7 ∧ (G.neighborFinset v_z ∩ fib i_big).card = 0 then 1 else 0) :=
                  sum_le_sum hbd
            _ = (G.neighborFinset v_z ∩ S).card * (if Δ = 7 ∧ (G.neighborFinset v_z ∩ fib i_big).card = 0 then 1 else 0) := by
                  rw [sum_const, smul_eq_mul]
            _ = _ := by split_ifs <;> simp
        --Wait: if `Δ = 7 ∧ |N(v_z)∩F| = 0`, `|F_rem| = 5` and `|N(v_z)∩S| ≤ 5`, wait: if `|N(v_z)∩S| = 5` then `sum ≤ 5`, could EVERY `v' ∈ F_rem` hit `1` of `S`?
        -- EVEN BETTER: if `∃ v' ∈ F_rem, (G.neighborFinset v' ∩ (G.neighborFinset v_z ∩ S)).card = 0`:
        --   `v'` hits `≤ 1` of `S` (since `|N(v_z)∩S| ≥ 4` when `|N(v_z)∩F| = 0`, or `≤ 2` of `S` when `|N(v_z)∩F| = 1`), so `deg_F(v') ≥ 3`!
        -- AND if NO `v' ∈ F_rem` has `= 0`: then `Δ = 7, |N(v_z)∩F| = 0, |F_rem| = 5, |N(v_z)∩S| = 5`, AND every `v' ∈ F_rem` hits `1` of `S` (and `≤ 1` of `{z}`), so `deg_F(v') ≥ 3`, AND **`v'` hits `s' ∈ N(v_z) ∩ S`, SO `D = {w₁, s', v', v_z}` (`4` VERTICES!!)** COVERS `z` (`v_z`), `S` (`w₁`), singletons (`s'`), `v_z`, AND `≥ 4` OF `F_rem ∪ {v_z}` (`v'` covers itself + `≥ 3` = `≥ 4` of `fib_6`), LEAVING **`≤ 2` (`4 + 2 = 6 < 7`!!)**!!
        -- WAIT A SECOND!! CHECK `D = {w₁, s', v', z, v_z}` (OR `{w₁, s', v', v_z}`)!!
        -- Look: `F_rem` has size `≥ 4`, `v' ∈ F_rem` has `(G.neighborFinset v' ∩ (G.neighborFinset v_z ∩ S)).card ≤ 1` ALWAYS (by pigeonhole: if all `5` hit `≥ 2`, sum ≥ 10 > 5; in fact `sum ≤ |N(v_z)∩S| ≤ 5` AND `|F_rem| ≥ 4`, wait: if `|F_rem| = 4` then `|N(v_z)∩F| = 1` so `sum = 0`; if `|F_rem| = 5` then `sum ≤ 5`, so `∃ v' ∈ F_rem` with `|(N(v') ∩ (N(v_z) ∩ S))| ≤ 1`!)!!
        have hex_v' : ∃ v' ∈ F_rem, (G.neighborFinset v' ∩ (G.neighborFinset v_z ∩ S)).card ≤ 1 := by
          by_contra hno2; push Not at hno2
          have hge : 2 * F_rem.card ≤ ∑ v' ∈ F_rem, (G.neighborFinset v' ∩ (G.neighborFinset v_z ∩ S)).card := by
            calc 2 * F_rem.card = ∑ _v' ∈ F_rem, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ _ := sum_le_sum fun v' hv' => hno2 v' hv'
          have hle5 : (G.neighborFinset v_z ∩ S).card ≤ 5 := (card_le_card inter_subset_right).trans (by omega)
          split_ifs at hsum_Frem_le <;> omega
        obtain ⟨v', hv'Frem, hv'le1⟩ := hex_v'
        have hv'F : v' ∈ fib i_big := erase_subset _ _ (mem_sdiff.mp hv'Frem).1
        have hnv'_vz : ¬ G.Adj v_z v' := fun h => (mem_sdiff.mp hv'Frem).2 ((G.mem_neighborFinset v_z v').mpr h)
        -- Count `|N(v') ∩ fib i_big|`:
        -- `|N(v') ∩ S| ≤ |N(v') ∩ (N(v_z) ∩ S)| + |S \ (N(v_z) ∩ S)| ≤ 1 + (5 - (10 - Δ)) = Δ - 4`!
        -- Wait: at `Δ = 6`: `|N(v') ∩ (N(v_z) ∩ S)| = 0` (`hsum_Frem_le = 0`!) and `|N(v_z) ∩ S| ≥ 4`, so `|N(v') ∩ S| ≤ 1`, hence `deg_F(v') ≥ 5 - 1 - 1 = 3`!
        -- At `Δ = 7`: if `|N(v_z) ∩ F| = 1`, `|N(v') ∩ (N(v_z) ∩ S)| = 0` and `|N(v_z) ∩ S| ≥ 3`, so `|N(v') ∩ S| ≤ 2`, hence `deg_F(v') ≥ 5 - 1 - 2 = 2`!
        -- And if `Δ = 7, |N(v_z) ∩ F| = 0`: `|N(v_z) ∩ S| ≥ 4`, `|N(v') ∩ S| ≤ 1 + 1 = 2`, hence `deg_F(v') ≥ 5 - 1 - 2 = 2`!
        -- SO `|N(v') ∩ fib i_big| ≥ 9 - Δ` (`≥ 3` at `Δ = 6`, `≥ 2` at `Δ = 7`)!
        have hv'_S_ub : (G.neighborFinset v' ∩ S).card ≤ Δ - 5 := by
          have hsub : G.neighborFinset v' ∩ S ⊆ (G.neighborFinset v' ∩ (G.neighborFinset v_z ∩ S)) ∪ (S \ (G.neighborFinset v_z ∩ S)) := fun s hs => by
            by_cases hsz : s ∈ G.neighborFinset v_z ∩ S
            · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hs).1, hsz⟩)
            · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hs).2, hsz⟩)
          have h1 := (card_le_card hsub).trans (card_union_le _ _)
          have hsd : (S \ (G.neighborFinset v_z ∩ S)).card = S.card - (G.neighborFinset v_z ∩ S).card := by
            rw [card_sdiff_of_subset (fun x hx => (mem_inter.mp hx).2)]
          rw [hsd] at h1
          by_cases h70 : Δ = 7 ∧ (G.neighborFinset v_z ∩ fib i_big).card = 0
          · have h4 : 4 ≤ (G.neighborFinset v_z ∩ S).card := by
              have := (hdegS_lb i_big v_z hv_zF).1
              obtain ⟨⟨hvzz, hvznS⟩, hfvz⟩ := (mem_filter.mp hv_zF).2
              have hsub2 : G.neighborFinset v_z ⊆ insert z ((G.neighborFinset v_z ∩ fib i_big) ∪ (G.neighborFinset v_z ∩ S)) := fun x hx => by
                have hvx := (G.mem_neighborFinset v_z x).mp hx
                by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
                by_cases hxS : x ∈ S; exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨hx, hxS⟩))
                exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
                  (hno ⟨v_z, hvzz, hvznS⟩ ⟨x, hxz, hxS⟩ hvx).symm.trans hfvz⟩⟩))
              have h2 := (card_le_card hsub2).trans ((card_insert_le _ _).trans (Nat.succ_le_succ (card_union_le _ _)))
              have hdeg := hrest v_z hvzz; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
            omega
          · have hv'0 : (G.neighborFinset v' ∩ (G.neighborFinset v_z ∩ S)).card = 0 := by
              rw [if_neg h70] at hsum_Frem_le
              have := single_le_sum (fun x _ => Nat.zero_le ((G.neighborFinset x ∩ (G.neighborFinset v_z ∩ S)).card)) hv'Frem
              omega
            omega
        have hv'_F_lb : 9 - Δ ≤ (G.neighborFinset v' ∩ (fib i_big).erase v_z).card := by
          obtain ⟨⟨hv'z, hv'nS⟩, hfv'⟩ := (mem_filter.mp hv'F).2
          have hsub : G.neighborFinset v' ⊆ insert z ((G.neighborFinset v' ∩ (fib i_big).erase v_z) ∪ (G.neighborFinset v' ∩ S)) := fun x hx => by
            have hvx := (G.mem_neighborFinset v' x).mp hx
            by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
            by_cases hxS : x ∈ S; exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨hx, hxS⟩))
            have hxvz : x ≠ v_z := fun h => hnv'_vz (h ▸ hvx).symm
            exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨hx, mem_erase.mpr ⟨hxvz,
              mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨v', hv'z, hv'nS⟩ ⟨x, hxz, hxS⟩ hvx).symm.trans hfv'⟩⟩⟩))
          have h1 := (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ (card_union_le _ _)))
          have hdeg := hrest v' hv'z; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
        -- If `v'` hits `s₁ ∈ S` (or `v' ~ z`): `D = {w₁, s₁ (or s₀), (z if needed), v', v_z}` (`|D| ≤ 5`, `Uncov ⊆ (fib i_big).erase v_z \ ({v'} ∪ N(v'))`)!
        -- Wait: if `v'` misses ALL of `S`, `deg_F(v') ≥ 4` (if `v' ~ z`, `D = {w₁, s₀, z, v_z, v'}`, `5 + 1 = 6 ≤ Δ`),
        -- and if `v'` hits `s₁ ∈ S`: `D = {w₁, s₁, z, v_z, v'}` (`5` verts, `Uncov.card ≤ (Δ - 2) - (1 + (9 - Δ)) = 2Δ - 12`, at `Δ=6` is `0`, at `Δ=7` is `2` -> `5 + 2 = 7`!!)!
        -- CHECK THAT ARITHMETIC!! `5 + ((Δ - 2) - (1 + (9 - Δ)))` at `Δ = 6`: `5 + 0 = 5 < 6`; at `Δ = 7`: `5 + 2 = 7 = 7`!!
        -- AND `v' ∈ fib i_big` IS IN `D` AND COVERS `1 + (9 - Δ)` OF `(fib i_big).erase v_z`, SO `(fib i_big).erase v_z \ insert v' (N(v'))` HAS SIZE **`≤ (Δ - 2) - (1 + (9 - Δ))`**, WHICH GIVES **`5 + Uncov ≤ 7` AT `Δ = 7` AND `5 + 0 = 5` AT `Δ = 6`!!**
        have hex_D5 := hex_D5_s5_witness G z S w₁ s₀ v_z v' f i_big hno hrest hw₁_S hs₀S hvzs₀ hzv_z hv_zF hv'F (mem_sdiff.mp hv'Frem).1 hnv'_vz (by change (fib i_big).card ≤ 6; rw [hfib_eq]; omega)
        obtain ⟨D, hD_c, hD_conn, hw₁D, hDz, ⟨s_cov, hs_covS, hs_covD⟩, hvzD, hv'D⟩ := hex_D5
        let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
        have hUncov_sub : Uncov ⊆ ((fib i_big).erase v_z).erase v' \ G.neighborFinset v' := fun v hv => by
          have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
          rcases hpart v with rfl | hvS | ⟨j, hvj⟩
          · rcases hDz with h | h; exact absurd h hvnotD; exact absurd h (hvno v_z hvzD)
          · exact absurd (hw₁_S v hvS) (hvno w₁ hw₁D)
          · by_cases hji : j = i_big
            · have hne_vz : v ≠ v_z := fun h => hvnotD (h ▸ hvzD)
              have hne_v' : v ≠ v' := fun h => hvnotD (h ▸ hv'D)
              exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne_v', mem_erase.mpr ⟨hne_vz, hji ▸ hvj⟩⟩,
                fun h => hvno v' hv'D ((G.mem_neighborFinset v' v).mp h)⟩
            · exact absurd (hsing_S' j hji v hvj s_cov hs_covS).symm (hvno s_cov hs_covD)
        have hUncov_le : Uncov.card ≤ Δ - 5 := by
          have h1 := card_le_card hUncov_sub
          have hv'_er : v' ∈ (fib i_big).erase v_z := (mem_sdiff.mp hv'Frem).1
          rw [card_sdiff, card_erase_of_mem hv'_er, card_erase_of_mem hv_zF] at h1
          have hsub : G.neighborFinset v' ∩ ((fib i_big).erase v_z).erase v' = G.neighborFinset v' ∩ (fib i_big).erase v_z := by
            ext x; simp only [mem_inter, mem_erase, G.mem_neighborFinset]
            exact ⟨fun ⟨h, _, hx⟩ => ⟨h, hx⟩, fun ⟨h, hx⟩ => ⟨h, h.ne.symm, hx⟩⟩
          rw [hsub] at h1; omega
        have habs := cds_absorption G hConn D ⟨w₁, hw₁D⟩ hD_conn
        have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
        have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
        push_cast at h10r
        have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
        linarith
  · -- `v_z` misses `S`: `v_z` dominates `≥ 4` of `(fib i_big).erase v_z`!
    have hvz_S0 : G.neighborFinset v_z ∩ S = ∅ := eq_empty_iff_forall_notMem.mpr fun s hs => hvz_S ⟨s, hs⟩
    obtain ⟨⟨hvzz, hvznS⟩, hfvz⟩ := (mem_filter.mp hv_zF).2
    have hvz_F4 : 4 ≤ (G.neighborFinset v_z ∩ (fib i_big).erase v_z).card := by
      have hsub : G.neighborFinset v_z ⊆ insert z (G.neighborFinset v_z ∩ (fib i_big).erase v_z) := fun x hx => by
        have hvx := (G.mem_neighborFinset v_z x).mp hx
        by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
        by_cases hxS : x ∈ S
        · exfalso; have : x ∈ G.neighborFinset v_z ∩ S := mem_inter.mpr ⟨hx, hxS⟩; rw [hvz_S0] at this; exact notMem_empty x this
        exact mem_insert_of_mem (mem_inter.mpr ⟨hx, mem_erase.mpr ⟨hvx.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
          (hno ⟨v_z, hvzz, hvznS⟩ ⟨x, hxz, hxS⟩ hvx).symm.trans hfvz⟩⟩⟩)
      have h1 := (card_le_card hsub).trans (card_insert_le _ _)
      have hdeg := hrest v_z hvzz; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
    have hmiss_vz : ((fib i_big).erase v_z \ G.neighborFinset v_z).card ≤ Δ - 6 := by
      rw [card_sdiff, card_erase_of_mem hv_zF]; omega
    have hex_y_nz : ∃ y ∈ G.neighborFinset v_z ∩ (fib i_big).erase v_z, ¬ G.Adj z y := by
      by_contra hno_nz; push Not at hno_nz
      have hsub : insert v_z (G.neighborFinset v_z ∩ (fib i_big).erase v_z) ⊆ G.neighborFinset z := fun x hx => by
        rcases mem_insert.mp hx with hxvz | hx1
        · rw [hxvz]; exact (G.mem_neighborFinset z v_z).mpr hzv_z
        · exact (G.mem_neighborFinset z x).mpr (hno_nz x hx1)
      have h1 := card_le_card hsub
      rw [card_insert_of_notMem (fun h => (mem_erase.mp (mem_inter.mp h).2).1 rfl), G.card_neighborFinset_eq_degree] at h1
      omega
    obtain ⟨y, hy_int, hny_z⟩ := hex_y_nz
    have hvzy : G.Adj v_z y := (G.mem_neighborFinset v_z y).mp (mem_inter.mp hy_int).1
    have hyF : y ∈ fib i_big := erase_subset _ _ (mem_inter.mp hy_int).2
    by_cases hy_S : (G.neighborFinset y ∩ S).Nonempty
    · obtain ⟨s₁, hs₁⟩ := hy_S
      have hs₁S := (mem_inter.mp hs₁).2
      have hys₁ := (G.mem_neighborFinset y s₁).mp (mem_inter.mp hs₁).1
      let D := ({w₁, s₁, y, v_z} : Finset V)
      have hD_c : D.card ≤ 4 := by
        dsimp only [D]
        have h1 := card_insert_le w₁ ({s₁, y, v_z} : Finset V)
        have h2 := card_insert_le s₁ ({y, v_z} : Finset V)
        have h3 := card_insert_le y ({v_z} : Finset V)
        have h3' : ({y, v_z} : Finset V).card ≤ 2 := by simpa using h3
        omega
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_of_adj G ({s₁, y, v_z} : Finset V)
          (connected_insert_of_adj G ({y, v_z} : Finset V)
            (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G hvzy.symm))
            s₁ y (mem_insert_self _ _) hys₁)
          w₁ s₁ (mem_insert_self _ _) (hw₁_S s₁ hs₁S).symm
      let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
      have hUncov_sub : Uncov ⊆ (fib i_big).erase v_z \ G.neighborFinset v_z := fun v hv => by
        have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
        rcases hpart v with rfl | hvS | ⟨j, hvj⟩
        · exact absurd hzv_z.symm (hvno v_z (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))
        · exact absurd (hw₁_S v hvS) (hvno w₁ (mem_insert_self _ _))
        · by_cases hji : j = i_big
          · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hvnotD (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))), hji ▸ hvj⟩,
              fun h => hvno v_z (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))) ((G.mem_neighborFinset v_z v).mp h)⟩
          · exact absurd (hsing_S' j hji v hvj s₁ hs₁S).symm (hvno s₁ (mem_insert_of_mem (mem_insert_self _ _)))
      have hUncov_le : Uncov.card ≤ Δ - 6 := (card_le_card hUncov_sub).trans hmiss_vz
      have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
      have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
      have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
      push_cast at h10r
      have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
      linarith
    · -- `y` misses `S` AND `y ≁ z`: `y` dominates ALL of `fib i_big` (`Δ = 7, (fib i_big).card = 6`)!
      have hy_S0 : G.neighborFinset y ∩ S = ∅ := eq_empty_iff_forall_notMem.mpr fun s hs => hy_S ⟨s, hs⟩
      have hy_dom : ∀ v ∈ fib i_big, v = y ∨ G.Adj y v := fun v hv => by
        obtain ⟨⟨hyz, hynS⟩, hfy⟩ := (mem_filter.mp hyF).2
        have hsub : G.neighborFinset y ⊆ (fib i_big).erase y := fun x hx => by
          have hyx := (G.mem_neighborFinset y x).mp hx
          by_cases hxz : x = z; exact absurd (hxz ▸ hyx.symm) hny_z
          by_cases hxS : x ∈ S
          · exfalso; have : x ∈ G.neighborFinset y ∩ S := mem_inter.mpr ⟨hx, hxS⟩; rw [hy_S0] at this; exact notMem_empty x this
          exact mem_erase.mpr ⟨hyx.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
            (hno ⟨y, hyz, hynS⟩ ⟨x, hxz, hxS⟩ hyx).symm.trans hfy⟩⟩
        have hdeg := hrest y hyz; rw [← G.card_neighborFinset_eq_degree] at hdeg
        have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hyF]; omega)
        by_cases hvy : v = y; exact Or.inl hvy
        exact Or.inr ((G.mem_neighborFinset y v).mp (heq ▸ mem_erase.mpr ⟨hvy, hv⟩))
      by_cases hex_edge_SF : ∃ s₀ ∈ S, ∃ v₀ ∈ fib i_big, G.Adj s₀ v₀
      · obtain ⟨s₀, hs₀S, v₀, hv₀F, hs₀v₀⟩ := hex_edge_SF
        let D := ({w₁, s₀, v₀, y, v_z} : Finset V)
        have hD_c : D.card ≤ 5 := by
          dsimp only [D]
          have h1 := card_insert_le w₁ ({s₀, v₀, y, v_z} : Finset V)
          have h2 := card_insert_le s₀ ({v₀, y, v_z} : Finset V)
          have h3 := card_insert_le v₀ ({y, v_z} : Finset V)
          have h4 := card_insert_le y ({v_z} : Finset V)
          have h4' : ({y, v_z} : Finset V).card ≤ 2 := by simpa using h4
          omega
        have hD_conn : (G.induce (D : Set V)).Connected := by
          have h1 : (G.induce (({w₁, s₀, v₀} : Finset V) : Set V)).Connected := by
            have h1' : (G.induce (({v₀, w₁, s₀} : Finset V) : Set V)).Connected :=
              connected_insert_of_adj G ({w₁, s₀} : Finset V)
                (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G (hw₁_S s₀ hs₀S)))
                v₀ s₀ (mem_insert_of_mem (mem_singleton_self _)) hs₀v₀
            have heq : ({v₀, w₁, s₀} : Finset V) = ({w₁, s₀, v₀} : Finset V) := by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
            rw [← heq]; exact h1'
          have hsubD1 : ({w₁, s₀, v₀} : Finset V) ⊆ D := by
            intro t ht
            simp only [mem_insert, mem_singleton] at ht ⊢
            rcases ht with rfl | rfl | rfl <;> simp [D]
          have h_to_y : ∀ x ∈ D, ReachIn G D x y := fun x hx => by
            have hv0D : v₀ ∈ D := mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
            have hyD : y ∈ D := mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
            have hvzD : v_z ∈ D := mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
            have h_v0_y : ReachIn G D v₀ y := by
              rcases hy_dom v₀ hv₀F with rfl | hy0; exact reachIn_refl hyD
              exact ⟨SimpleGraph.Walk.cons hy0.symm SimpleGraph.Walk.nil, fun t ht => by simp at ht; rcases ht with rfl | rfl; exact hv0D; exact hyD⟩
            rcases mem_insert.mp hx with rfl | hx1
            · exact reachIn_trans (reachIn_mono hsubD1
                (reachIn_of_induce h1 (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))) h_v0_y
            rcases mem_insert.mp hx1 with rfl | hx2
            · exact reachIn_trans (reachIn_mono hsubD1
                (reachIn_of_induce h1 (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))) h_v0_y
            rcases mem_insert.mp hx2 with rfl | hx3; exact h_v0_y
            rcases mem_insert.mp hx3 with rfl | hx4; exact reachIn_refl hyD
            rw [mem_singleton.mp hx4]
            exact ⟨SimpleGraph.Walk.cons hvzy SimpleGraph.Walk.nil, fun t ht => by simp at ht; rcases ht with rfl | rfl; exact hvzD; exact hyD⟩
          exact isConnectedSet_to_induce_s5 G ⟨⟨y, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))⟩,
            fun x hx y' hy' => reachIn_trans (h_to_y x hx) (reachIn_symm (h_to_y y' hy'))⟩
        let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
        have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
          have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
          rcases hpart v with rfl | hvS | ⟨j, hvj⟩
          · exact hvno v_z (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))) hzv_z.symm
          · exact hvno w₁ (mem_insert_self _ _) (hw₁_S v hvS)
          · by_cases hji : j = i_big
            · rcases hy_dom v (hji ▸ hvj) with rfl | hyv
              · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
              · exact hvno y (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) hyv
            · exact hvno s₀ (mem_insert_of_mem (mem_insert_self _ _)) (hsing_S' j hji v hvj s₀ hs₀S).symm
        have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
        have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
        have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
        push_cast at h10r
        have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
        linarith
      · push Not at hex_edge_SF
        -- `K := insert z (fib i_big)` has NO edges to `fib j` (`j ≠ i_big`) and NO edges from `fib i_big` to `S`,
        -- so `exists_edge_leaving_k1` from `K` to `w₁` MUST leave at `a₀ = z` to `b₀ ∈ S` (`s_z ∈ S`)!
        let K := insert z (fib i_big)
        have hK_conn : (G.induce (K : Set V)).Connected := by
          have h_to_y : ∀ x ∈ K, ReachIn G K x y := fun x hx => by
            have hyK : y ∈ K := mem_insert_of_mem hyF
            have hvzK : v_z ∈ K := mem_insert_of_mem hv_zF
            have hzK : z ∈ K := mem_insert_self _ _
            rcases mem_insert.mp hx with rfl | hxF
            · exact reachIn_trans ⟨SimpleGraph.Walk.cons hzv_z SimpleGraph.Walk.nil,
                fun t ht => by simp at ht; rcases ht with rfl | rfl; exact hzK; exact hvzK⟩
                ⟨SimpleGraph.Walk.cons hvzy SimpleGraph.Walk.nil,
                  fun t ht => by simp at ht; rcases ht with rfl | rfl; exact hvzK; exact hyK⟩
            · rcases hy_dom x hxF with rfl | hyx; exact reachIn_refl hyK
              exact ⟨SimpleGraph.Walk.cons hyx.symm SimpleGraph.Walk.nil,
                fun t ht => by simp at ht; rcases ht with rfl | rfl; exact mem_insert_of_mem hxF; exact hyK⟩
          exact isConnectedSet_to_induce_s5 G ⟨⟨y, mem_insert_of_mem hyF⟩,
            fun x hx y' hy' => reachIn_trans (h_to_y x hx) (reachIn_symm (h_to_y y' hy'))⟩
        have hw₁_nK : w₁ ∉ K := fun h => by
          rcases mem_insert.mp h with h1 | h2
          · exact (mem_filter.mp hw₁).2.1.1 h1
          · exact (Finset.disjoint_left.mp (hfib_disj (mem_univ j₁) (mem_univ i_big) hj₁_ne)) hw₁ h2
        obtain ⟨a₀, ha₀K, b₀, hb₀K, ha₀b₀⟩ :=
          exists_edge_leaving_k1 G hConn K ⟨y, mem_insert_of_mem hyF⟩ ⟨w₁, mem_sdiff.mpr ⟨mem_univ w₁, hw₁_nK⟩⟩
        have ha₀_z : a₀ = z := by
          rcases mem_insert.mp ha₀K with rfl | ha₀F; rfl
          exfalso
          rcases hpart b₀ with rfl | hb₀S | ⟨j, hb₀j⟩
          · exact hb₀K (mem_insert_self _ _)
          · exact hex_edge_SF b₀ hb₀S a₀ ha₀F ha₀b₀.symm
          · by_cases hji : j = i_big
            · exact hb₀K (mem_insert_of_mem (hji ▸ hb₀j))
            · obtain ⟨⟨haz, haS⟩, hfa⟩ := (mem_filter.mp ha₀F).2
              obtain ⟨⟨hbz, hbS⟩, hfb⟩ := (mem_filter.mp hb₀j).2
              exact hji (hfb.symm.trans ((hno ⟨a₀, haz, haS⟩ ⟨b₀, hbz, hbS⟩ ha₀b₀).symm.trans hfa))
        have hb₀_S : b₀ ∈ S := by
          rcases hpart b₀ with rfl | hb₀S | ⟨j, hb₀j⟩
          · exact absurd (mem_insert_self _ _) hb₀K
          · exact hb₀S
          · exfalso
            by_cases hji : j = i_big
            · exact hb₀K (mem_insert_of_mem (hji ▸ hb₀j))
            · exact hzw_ex j hji b₀ hb₀j (ha₀_z ▸ ha₀b₀)
        have hzb₀ : G.Adj z b₀ := ha₀_z ▸ ha₀b₀
        let D := ({w₁, b₀, z, v_z, y} : Finset V)
        have hD_c : D.card ≤ 5 :=
          (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ
            ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))))))
        have hD_conn : (G.induce (D : Set V)).Connected := by
          have h1 : (G.induce (({z, w₁, b₀} : Finset V) : Set V)).Connected :=
            connected_insert_of_adj G ({w₁, b₀} : Finset V)
              (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G (hw₁_S b₀ hb₀_S)))
              z b₀ (mem_insert_of_mem (mem_singleton_self _)) hzb₀.symm
          have h2 : (G.induce (({z, w₁, b₀, v_z} : Finset V) : Set V)).Connected := by
            have h0 := connected_insert_of_adj G ({z, w₁, b₀} : Finset V) h1
              v_z z (mem_insert_self _ _) hzv_z
            have heq : ({v_z, z, w₁, b₀} : Finset V) = ({z, w₁, b₀, v_z} : Finset V) := by
              ext x; simp only [mem_insert, mem_singleton]; tauto
            rwa [heq] at h0
          have heq : D = insert y ({z, w₁, b₀, v_z} : Finset V) := by
            ext x; simp only [D, mem_insert, mem_singleton]; tauto
          rw [heq]
          exact connected_insert_of_adj G ({z, w₁, b₀, v_z} : Finset V) h2 y v_z
            (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))) hvzy
        let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
        have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
          have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
          rcases hpart v with rfl | hvS | ⟨j, hvj⟩
          · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
          · exact hvno w₁ (mem_insert_self _ _) (hw₁_S v hvS)
          · by_cases hji : j = i_big
            · rcases hy_dom v (hji ▸ hvj) with rfl | hyv
              · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))
              · exact hvno y (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))) hyv
            · exact hvno b₀ (mem_insert_of_mem (mem_insert_self _ _)) (hsing_S' j hji v hvj b₀ hb₀_S).symm
        have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
        have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
        have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
        push_cast at h10r
        have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
        linarith

/-- Case `¬hex_vz` of the `¬hzw_ex` branch (work 5808–5968). -/
theorem S5_k5_nosz_neg (G : SimpleGraph V) [DecidableRel G.Adj]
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
      (hex_i1 : ∃ i₁, (fib i₁).card = 1)
      (i_big : Fin 6)
      (hfib_big : 5 ≤ (fib i_big).card)
      (hΔ67 : 6 ≤ Δ)
      (S1 : Finset (Fin 6))
      (hS1_ge4 : 4 ≤ S1.card)
      (hoth_le2 : ∀ (j : Fin 6), j ≠ i_big → (fib j).card ≤ 2)
      (hex_2 : ∀ (j₂ : Fin 6), j₂ ≠ i_big → (fib j₂).card ≠ 2)
      (hall1 : ∀ (j : Fin 6), j ≠ i_big → (fib j).card = 1)
      (hfib_eq : (fib i_big).card = Δ - 1)
      (hsing_S' : ∀ (j : Fin 6), j ≠ i_big → ∀ w ∈ fib j, ∀ s ∈ S, G.Adj w s)
      (j₁ : Fin 6)
      (hj₁_ne : j₁ ≠ i_big)
      (w₁ : V)
      (hw₁ : w₁ ∈ fib j₁)
      (hw₁_S : ∀ s ∈ S, G.Adj w₁ s)
      (hw₁_z_if : (∃ j, j ≠ i_big ∧ ∃ w ∈ fib j, G.Adj z w) → G.Adj z w₁)
      (hzw_ex : ¬∃ j, j ≠ i_big ∧ ∃ w ∈ fib j, G.Adj z w)
      (hex_vz : ¬∃ v_z ∈ fib i_big, G.Adj z v_z),
      False := by
  intro fib hΔ7' hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb hfull_of_S5
    hS_sub_cov hex_i1 i_big hfib_big hΔ67 S1 hS1_ge4 hoth_le2 hex_2 hall1 hfib_eq hsing_S'
    j₁ hj₁_ne w₁ hw₁ hw₁_S hw₁_z_if hzw_ex hex_vz
  push Not at hzw_ex
  push Not at hex_vz
  obtain ⟨s_z, hs_z⟩ := card_pos.mp (by
    by_contra h0
    obtain ⟨s₀, hs₀S⟩ := card_pos.mp (by omega : 0 < S.card)
    obtain ⟨wk⟩ := hConn z s₀
    cases wk with
    | nil => exact hzS hs₀S
    | @cons _ y _ hadj _ => exact h0 (card_pos.mpr ⟨y, (G.mem_neighborFinset z y).mpr hadj⟩) :
    0 < (G.neighborFinset z).card)
  have hzs_z : G.Adj z s_z := (G.mem_neighborFinset z s_z).mp hs_z
  have hs_zS : s_z ∈ S := by
    rcases hpart s_z with rfl | hsS | ⟨j, hsj⟩
    · exact absurd hzs_z (G.irrefl)
    · exact hsS
    · exfalso; by_cases hji : j = i_big
      · exact hex_vz s_z (hji ▸ hsj) hzs_z
      · exact hzw_ex j hji s_z hsj hzs_z
  by_cases hex_s2 : ∃ s₀ ∈ S, 2 ≤ (G.neighborFinset s₀ ∩ fib i_big).card
  · obtain ⟨s₀, hs₀S, hs₀2⟩ := hex_s2
    let D := ({w₁, s_z, s₀} : Finset V)
    have hD_c : D.card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))
    have hD_conn : (G.induce (D : Set V)).Connected := by
      have h0 := connected_insert_of_adj G ({w₁, s_z} : Finset V)
        (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G (hw₁_S s_z hs_zS)))
        s₀ w₁ (mem_insert_self _ _) (hw₁_S s₀ hs₀S)
      have heq : ({s₀, w₁, s_z} : Finset V) = D := by
        ext x; simp only [D, mem_insert, mem_singleton]; tauto
      rwa [heq] at h0
    let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
    have hUncov_sub : Uncov ⊆ fib i_big \ G.neighborFinset s₀ := fun v hv => by
      have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
      rcases hpart v with rfl | hvS | ⟨j, hvj⟩
      · exact absurd hzs_z.symm (hvno s_z (mem_insert_of_mem (mem_insert_self _ _)))
      · exact absurd (hw₁_S v hvS) (hvno w₁ (mem_insert_self _ _))
      · by_cases hji : j = i_big
        · exact mem_sdiff.mpr ⟨hji ▸ hvj, fun h => hvno s₀ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) ((G.mem_neighborFinset s₀ v).mp h)⟩
        · exact absurd (hsing_S' j hji v hvj s_z hs_zS).symm (hvno s_z (mem_insert_of_mem (mem_insert_self _ _)))
    have hUncov_le : Uncov.card ≤ Δ - 3 := by
      have h1 := card_le_card hUncov_sub
      have h2 : (fib i_big \ G.neighborFinset s₀).card =
          (fib i_big).card - (G.neighborFinset s₀ ∩ fib i_big).card := by
        rw [card_sdiff, inter_comm]
      rw [h2, hfib_eq] at h1; omega
    have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
    have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
    have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
    push_cast at h10r
    have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
    linarith
  · push Not at hex_s2
    -- `∀ s ∈ S, |N(s) ∩ fib i_big| ≤ 1`, so `∑_{v ∈ fib i_big} deg_S(v) ≤ 5`!
    have hsum_F_le5 : ∑ v ∈ fib i_big, (G.neighborFinset v ∩ S).card ≤ 5 := by
      have hswap : ∑ v ∈ fib i_big, (G.neighborFinset v ∩ S).card =
          ∑ s ∈ S, (G.neighborFinset s ∩ fib i_big).card := by
        have hL : ∑ v ∈ fib i_big, (G.neighborFinset v ∩ S).card =
            ∑ v ∈ fib i_big, ∑ s ∈ S, (if G.Adj v s then 1 else 0) := by
          refine sum_congr rfl fun v _ => ?_
          have heq : G.neighborFinset v ∩ S = S.filter (fun s => G.Adj v s) := by
            ext s; simp only [mem_inter, mem_filter, G.mem_neighborFinset]; exact and_comm
          rw [heq, card_eq_sum_ones, Finset.sum_filter]
        have hR : ∑ s ∈ S, (G.neighborFinset s ∩ fib i_big).card =
            ∑ s ∈ S, ∑ v ∈ fib i_big, (if G.Adj v s then 1 else 0) := by
          refine sum_congr rfl fun s _ => ?_
          have heq : G.neighborFinset s ∩ fib i_big = (fib i_big).filter (fun v => G.Adj v s) := by
            ext v; simp only [mem_inter, mem_filter, G.mem_neighborFinset, adj_comm]; exact and_comm
          rw [heq, card_eq_sum_ones, Finset.sum_filter]
        rw [hL, hR, sum_comm]
      rw [hswap]
      calc ∑ s ∈ S, (G.neighborFinset s ∩ fib i_big).card ≤ ∑ _s ∈ S, 1 := sum_le_sum fun s hs => by have := hex_s2 s hs; omega
        _ = 5 := by rw [sum_const, hScard, smul_eq_mul, mul_one]
    -- Since `(fib i_big).card = Δ - 1 ∈ {5, 6}`:
    -- By `hConn`, `∃ s₀ ∈ S, ∃ v₀ ∈ fib i_big, G.Adj s₀ v₀`!
    obtain ⟨v_init, hv_init⟩ := card_pos.mp (by omega : 0 < (fib i_big).card)
    obtain ⟨a₀, ha₀F, b₀, hb₀F, ha₀b₀⟩ :=
      exists_edge_leaving_k1 G hConn (fib i_big) ⟨v_init, hv_init⟩ ⟨w₁, mem_sdiff.mpr ⟨mem_univ w₁, fun h =>
        (Finset.disjoint_left.mp (hfib_disj (mem_univ i_big) (mem_univ j₁) hj₁_ne.symm)) h hw₁⟩⟩
    have hb₀_S : b₀ ∈ S := by
      rcases hpart b₀ with rfl | hb₀S | ⟨j, hb₀j⟩
      · exact absurd ha₀b₀.symm (hex_vz a₀ ha₀F)
      · exact hb₀S
      · exfalso
        by_cases hji : j = i_big
        · exact hb₀F (hji ▸ hb₀j)
        · obtain ⟨⟨haz, haS⟩, hfa⟩ := (mem_filter.mp ha₀F).2
          obtain ⟨⟨hbz, hbS⟩, hfb⟩ := (mem_filter.mp hb₀j).2
          exact hji (hfb.symm.trans ((hno ⟨a₀, haz, haS⟩ ⟨b₀, hbz, hbS⟩ ha₀b₀).symm.trans hfa))
    -- Check if `∃ v_dom ∈ fib i_big` dominating `fib i_big` (at `Δ = 6` EVERY `v` with `deg_S ≤ 1` dominates `fib_5` because `v ≁ z`!; at `Δ = 7`, `sum ≤ 5 < 6` gives `v_dom` with `deg_S = 0` so `deg_F = 5`, dominating `fib_6`!!):
    have hex_vdom : ∃ v_dom ∈ fib i_big, ∀ v ∈ fib i_big, v = v_dom ∨ G.Adj v_dom v := by
      by_cases hΔ6 : Δ = 6
      · have hfib5 : (fib i_big).card = 5 := by omega
        have hex_1 : ∃ v ∈ fib i_big, (G.neighborFinset v ∩ S).card ≤ 1 := by
          by_contra hno2; push Not at hno2
          have hge10 : 10 ≤ ∑ v ∈ fib i_big, (G.neighborFinset v ∩ S).card := by
            calc 10 = ∑ _v ∈ fib i_big, 2 := by rw [sum_const, hfib5, smul_eq_mul]
              _ ≤ _ := sum_le_sum fun v hv => hno2 v hv
          omega
        obtain ⟨v, hvF, hv1⟩ := hex_1
        refine ⟨v, hvF, fun u hu => ?_⟩
        obtain ⟨⟨hvz, hvnS⟩, hfv⟩ := (mem_filter.mp hvF).2
        have hsub : G.neighborFinset v ⊆ (fib i_big).erase v ∪ (G.neighborFinset v ∩ S) := fun x hx => by
          have hvx := (G.mem_neighborFinset v x).mp hx
          by_cases hxz : x = z; exact absurd (hxz ▸ hvx.symm) (hex_vz v hvF)
          by_cases hxS : x ∈ S; exact mem_union_right _ (mem_inter.mpr ⟨hx, hxS⟩)
          exact mem_union_left _ (mem_erase.mpr ⟨hvx.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
            (hno ⟨v, hvz, hvnS⟩ ⟨x, hxz, hxS⟩ hvx).symm.trans hfv⟩⟩)
        have hdisj : Disjoint ((fib i_big).erase v) (G.neighborFinset v ∩ S) := Finset.disjoint_left.mpr fun x h1 h2 =>
          (mem_filter.mp (mem_of_mem_erase h1)).2.1.2 (mem_inter.mp h2).2
        have hc : (((fib i_big).erase v) ∪ (G.neighborFinset v ∩ S)).card ≤ 5 := by
          rw [card_union_of_disjoint hdisj, card_erase_of_mem hvF, hfib5]; omega
        have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
        have heq := eq_of_subset_of_card_le hsub (by omega)
        by_cases huv : u = v; exact Or.inl huv
        exact Or.inr ((G.mem_neighborFinset v u).mp (heq ▸ mem_union_left _ (mem_erase.mpr ⟨huv, hu⟩)))
      · have hΔ7_eq : Δ = 7 := by omega
        have hfib6 : (fib i_big).card = 6 := by omega
        have hex_0 : ∃ v ∈ fib i_big, (G.neighborFinset v ∩ S).card = 0 := by
          by_contra hno0; push Not at hno0
          have hge6 : 6 ≤ ∑ v ∈ fib i_big, (G.neighborFinset v ∩ S).card := by
            calc 6 = ∑ _v ∈ fib i_big, 1 := by rw [sum_const, hfib6, smul_eq_mul, mul_one]
              _ ≤ _ := sum_le_sum fun v hv => Nat.pos_of_ne_zero (hno0 v hv)
          omega
        obtain ⟨v, hvF, hv0⟩ := hex_0
        refine ⟨v, hvF, fun u hu => ?_⟩
        obtain ⟨⟨hvz, hvnS⟩, hfv⟩ := (mem_filter.mp hvF).2
        have hsub : G.neighborFinset v ⊆ (fib i_big).erase v := fun x hx => by
          have hvx := (G.mem_neighborFinset v x).mp hx
          by_cases hxz : x = z; exact absurd (hxz ▸ hvx.symm) (hex_vz v hvF)
          by_cases hxS : x ∈ S
          · exfalso; have : x ∈ G.neighborFinset v ∩ S := mem_inter.mpr ⟨hx, hxS⟩; rw [card_eq_zero.mp hv0] at this; exact notMem_empty x this
          exact mem_erase.mpr ⟨hvx.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
            (hno ⟨v, hvz, hvnS⟩ ⟨x, hxz, hxS⟩ hvx).symm.trans hfv⟩⟩
        have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
        have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hvF, hfib6]; omega)
        by_cases huv : u = v; exact Or.inl huv
        exact Or.inr ((G.mem_neighborFinset v u).mp (heq ▸ mem_erase.mpr ⟨huv, hu⟩))
    obtain ⟨v_dom, hv_domF, hv_dom⟩ := hex_vdom
    let D := ({w₁, s_z, b₀, a₀, v_dom} : Finset V)
    have hD_c : D.card ≤ 5 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))))))
    have hD_conn : (G.induce (D : Set V)).Connected := by
      have h1 : (G.induce (({w₁, s_z, b₀} : Finset V) : Set V)).Connected := by
        have h0 := connected_insert_of_adj G ({w₁, s_z} : Finset V)
          (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G (hw₁_S s_z hs_zS)))
          b₀ w₁ (mem_insert_self _ _) (hw₁_S b₀ hb₀_S)
        have heq : ({b₀, w₁, s_z} : Finset V) = ({w₁, s_z, b₀} : Finset V) := by
          ext x; simp only [mem_insert, mem_singleton]; tauto
        rwa [heq] at h0
      have h2 : (G.induce (({b₀, w₁, s_z, a₀} : Finset V) : Set V)).Connected := by
        have h0 := connected_insert_of_adj G ({b₀, w₁, s_z} : Finset V)
          (by have heq : ({b₀, w₁, s_z} : Finset V) = ({w₁, s_z, b₀} : Finset V) := by
                ext x; simp only [mem_insert, mem_singleton]; tauto
              rw [heq]; exact h1)
          a₀ b₀ (mem_insert_self _ _) ha₀b₀.symm
        have heq : ({a₀, b₀, w₁, s_z} : Finset V) = ({b₀, w₁, s_z, a₀} : Finset V) := by
          ext x; simp only [mem_insert, mem_singleton]; tauto
        rwa [heq] at h0
      have h3 : (G.induce (({a₀, b₀, w₁, s_z, v_dom} : Finset V) : Set V)).Connected := by
        rcases hv_dom a₀ ha₀F with hzero | hadom
        · rw [hzero] at h2 ⊢
          have heq : ({v_dom, b₀, w₁, s_z, v_dom} : Finset V) = ({b₀, w₁, s_z, v_dom} : Finset V) := by
            ext x; simp only [mem_insert, mem_singleton]; tauto
          rw [heq]; exact h2
        · have h0 := connected_insert_of_adj G ({b₀, w₁, s_z, a₀} : Finset V) h2 v_dom a₀
            (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))) hadom.symm
          have heq : ({v_dom, b₀, w₁, s_z, a₀} : Finset V) = ({a₀, b₀, w₁, s_z, v_dom} : Finset V) := by
            ext x; simp only [mem_insert, mem_singleton]; tauto
          rwa [heq] at h0
      have heq : D = ({a₀, b₀, w₁, s_z, v_dom} : Finset V) := by
        ext x; simp only [D, mem_insert, mem_singleton]; tauto
      rw [heq]; exact h3
    let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
    have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
      have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
      rcases hpart v with rfl | hvS | ⟨j, hvj⟩
      · exact hvno s_z (mem_insert_of_mem (mem_insert_self _ _)) hzs_z.symm
      · exact hvno w₁ (mem_insert_self _ _) (hw₁_S v hvS)
      · by_cases hji : j = i_big
        · rcases hv_dom v (hji ▸ hvj) with rfl | hdv
          · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))
          · exact hvno v_dom (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))) hdv
        · exact hvno s_z (mem_insert_of_mem (mem_insert_self _ _)) (hsing_S' j hji v hvj s_z hs_zS).symm
    have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
    have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
    have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
    push_cast at h10r
    have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
    linarith

/-- The `¬hzw_ex` branch of `delZ_k5_s5_14to17` (work 5334–5968), over the exact socket context. -/
theorem S5_k5_sock_nosz_proved (G : SimpleGraph V) [DecidableRel G.Adj]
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
      (hex_i1 : ∃ i₁, (fib i₁).card = 1)
      (i_big : Fin 6)
      (hfib_big : 5 ≤ (fib i_big).card)
      (hΔ67 : 6 ≤ Δ)
      (S1 : Finset (Fin 6))
      (hS1_ge4 : 4 ≤ S1.card)
      (hoth_le2 : ∀ (j : Fin 6), j ≠ i_big → (fib j).card ≤ 2)
      (hex_2 : ∀ (j₂ : Fin 6), j₂ ≠ i_big → (fib j₂).card ≠ 2)
      (hall1 : ∀ (j : Fin 6), j ≠ i_big → (fib j).card = 1)
      (hfib_eq : (fib i_big).card = Δ - 1)
      (hsing_S' : ∀ (j : Fin 6), j ≠ i_big → ∀ w ∈ fib j, ∀ s ∈ S, G.Adj w s)
      (j₁ : Fin 6)
      (hj₁_ne : j₁ ≠ i_big)
      (w₁ : V)
      (hw₁ : w₁ ∈ fib j₁)
      (hw₁_S : ∀ s ∈ S, G.Adj w₁ s)
      (hw₁_z_if : (∃ j, j ≠ i_big ∧ ∃ w ∈ fib j, G.Adj z w) → G.Adj z w₁)
      (hzw_ex : ¬∃ j, j ≠ i_big ∧ ∃ w ∈ fib j, G.Adj z w),
      False := by
  intro fib hΔ7' hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb hfull_of_S5
    hS_sub_cov hex_i1 i_big hfib_big hΔ67 S1 hS1_ge4 hoth_le2 hex_2 hall1 hfib_eq hsing_S'
    j₁ hj₁_ne w₁ hw₁ hw₁_S hw₁_z_if hzw_ex
  by_cases hex_vz : ∃ v_z ∈ fib i_big, G.Adj z v_z
  · exact S5_k5_nosz_pos G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno
      hΔ7' hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb hfull_of_S5
      hS_sub_cov hex_i1 i_big hfib_big hΔ67 S1 hS1_ge4 hoth_le2 hex_2 hall1 hfib_eq hsing_S'
      j₁ hj₁_ne w₁ hw₁ hw₁_S hw₁_z_if hzw_ex hex_vz
  · exact S5_k5_nosz_neg G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno
      hΔ7' hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb hfull_of_S5
      hS_sub_cov hex_i1 i_big hfib_big hΔ67 S1 hS1_ge4 hoth_le2 hex_2 hall1 hfib_eq hsing_S'
      j₁ hj₁_ne w₁ hw₁ hw₁_S hw₁_z_if hzw_ex hex_vz

end WOWII190
