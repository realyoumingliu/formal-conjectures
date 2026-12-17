import WOWII190.HoaTheorem1
import WOWII190.ToughMaster
import WOWII190.Absorption

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Seed lemma for `JoinK1 G` (eliminates BMSV Theorem 9 completely for `δ(G) ≥ s`!)**:
If `V` is nonempty and `∀ v : V, s ≤ G.degree v`, then EVERY vertex `w : Option V` of `JoinK1 G`
satisfies `s + 1 ≤ (JoinK1 G).degree w`. -/
lemma joinK1_degree_ge_succ [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : ℕ} (hmin : ∀ v : V, s ≤ G.degree v) (w : Option V) :
    s + 1 ≤ (JoinK1 G).degree w := by
  cases w with
  | none =>
    have hcard : (JoinK1 G).degree (none : Option V) = Fintype.card V := by
      rw [← (JoinK1 G).card_neighborFinset_eq_degree]
      have heq : (JoinK1 G).neighborFinset (none : Option V) = Finset.univ.image some := by
        ext x
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
        cases x with
        | none => simp [JoinK1]
        | some v => simp [JoinK1]
      rw [heq, Finset.card_image_of_injective _ (Option.some_injective V), Finset.card_univ]
    rw [hcard]
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hlt := G.degree_lt_card_verts v₀
    have := hmin v₀; omega
  | some v =>
    have hsub : insert (none : Option V) ((G.neighborFinset v).image some) ⊆ (JoinK1 G).neighborFinset (some v) := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simp [JoinK1]
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx'
        simp [JoinK1, (G.mem_neighborFinset v u).mp hu]
    have hnone_not : (none : Option V) ∉ (G.neighborFinset v).image some := by
      intro hm; obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hm; cases hu
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnone_not,
        Finset.card_image_of_injective _ (Option.some_injective V),
        G.card_neighborFinset_eq_degree, (JoinK1 G).card_neighborFinset_eq_degree] at hle
    have := hmin v; omega

omit [Fintype V] [DecidableEq V] in
/-- Any connected graph on `|V| ≥ 2` vertices has an edge, hence `JoinK1 G` has a 3-cycle. -/
lemma joinK1_exists_cycle3 [Nontrivial V] (G : SimpleGraph V) (hConn : G.Connected) :
    ∃ ℓ : ℕ, 3 ≤ ℓ ∧ Nonempty (CycleVec (JoinK1 G) ℓ) := by
  obtain ⟨u, v, huv_ne⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hConn u v
  cases p with
  | nil => exact False.elim (huv_ne rfl)
  | @cons _ w _ hadj _ =>
    refine ⟨3, le_refl 3, ⟨{
      hm := le_refl 3
      f := fun i => match i.1 with
        | 0 => none
        | 1 => some u
        | _ => some w
      inj := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> dsimp only at hab
        · rfl
        · cases hab
        · cases hab
        · cases hab
        · rfl
        · exact False.elim (G.ne_of_adj hadj (Option.some.inj hab))
        · cases hab
        · exact False.elim (G.ne_of_adj hadj (Option.some.inj hab).symm)
        · rfl
      adj := by
        intro i
        fin_cases i
        · show (JoinK1 G).Adj none (some u); simp [JoinK1]
        · show (JoinK1 G).Adj (some u) (some w); simp [JoinK1, hadj]
        · show (JoinK1 G).Adj (some w) none; simp [JoinK1]
    }⟩⟩

/-- **Hoa Theorem 1 applied to `H = JoinK1 G`**:
Given `G` connected, `∀ v, s ≤ G.degree v`, `|V| ≤ 3s + 2`, `IsOneTough (JoinK1 G)`,
non-traceable `G`, and BMSV Theorem 5 (dominating longest cycle for `JoinK1 G`),
produces an independent set `I : Finset (Option V)` in `JoinK1 G` with:
  1. `3s + 7 ≤ |V| + |I|`,
  2. `2 * |N_{JoinK1 G}(I)| + 2 ≤ |V|`. -/
theorem joinK1_hoa_indep_of_not_traceable [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) {s : ℕ}
    (hmin : ∀ v : V, s ≤ G.degree v)
    (hn : Fintype.card V ≤ 3 * s + 2)
    (htough : IsOneTough (JoinK1 G))
    (hnot_tr : ¬ IsTraceable G)
    (hdom_bmsv : ∀ (ℓ : ℕ), (∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec (JoinK1 G) ℓ')) →
      ∀ C₀ : CycleVec (JoinK1 G) ℓ, ∀ x ∉ C₀.verts, ∀ y ∉ C₀.verts, ¬ (JoinK1 G).Adj x y) :
    ∃ I : Finset (Option V),
      (∀ x ∈ I, ∀ y ∈ I, ¬ (JoinK1 G).Adj x y) ∧
      3 * s + 7 ≤ Fintype.card V + I.card ∧
      2 * (Finset.univ.filter (fun z : Option V => ∃ x ∈ I, (JoinK1 G).Adj x z)).card + 2 ≤ Fintype.card V := by
  obtain ⟨ℓ, C₀, hmax⟩ := exists_max_cycleVec (JoinK1 G) (joinK1_exists_cycle3 G hConn)
  have hcard_opt : Fintype.card (Option V) = Fintype.card V + 1 := Fintype.card_option
  have hℓ_le : ℓ ≤ Fintype.card (Option V) := by
    have hsub : C₀.verts ⊆ Finset.univ := Finset.subset_univ _
    have hc := Finset.card_le_card hsub
    rwa [C₀.card_verts, Finset.card_univ] at hc
  have hℓ_lt : ℓ < Fintype.card (Option V) := by
    by_contra hge
    have hℓ_eq : ℓ = Fintype.card (Option V) := by omega
    exact hnot_tr (isTraceable_of_hamCycle_joinK1 G (hℓ_eq ▸ C₀))
  have hv₀_ex : ∃ v₀ : Option V, v₀ ∉ C₀.verts := by
    by_contra hall; push Not at hall
    have heq : C₀.verts = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    have hc := congrArg Finset.card heq
    rw [C₀.card_verts, Finset.card_univ] at hc; omega
  obtain ⟨v₀, hv₀⟩ := hv₀_ex
  have hseed : ∃ (C : CycleVec (JoinK1 G) ℓ) (v : Option V),
      v ∉ C.verts ∧ 3 * s + 3 ≤ 3 * (JoinK1 G).degree v :=
    ⟨C₀, v₀, hv₀, by have := joinK1_degree_ge_succ G hmin v₀; omega⟩
  have hsigma3 : ∀ x y z : Option V, x ≠ y → x ≠ z → y ≠ z →
      ¬ (JoinK1 G).Adj x y → ¬ (JoinK1 G).Adj x z → ¬ (JoinK1 G).Adj y z →
      3 * s + 3 ≤ (JoinK1 G).degree x + (JoinK1 G).degree y + (JoinK1 G).degree z :=
    fun x y z hxy hxz hyz h1 h2 h3 => joinK1_sigma3_ge G hmin h1 h2 h3 hxy hxz hyz
  obtain ⟨I, hI_indep, hI_card, hNI_le⟩ :=
    hoa_theorem1 (JoinK1 G) htough hmax (hdom_bmsv ℓ hmax) hℓ_lt (by omega) hsigma3 hseed
  refine ⟨I, hI_indep, by omega, by omega⟩

/-- **Immediate Closure of `δ ≥ s ≥ 5`, `n ≤ 2s + 5`, `Ls < 2s` (modulo BMSV Thm 5)**:
Combines `joinK1_isOneTough_of_ls_lt_two_s`, `joinK1_hoa_indep_of_not_traceable`,
and `not_exists_hoa_indep_of_n_le_2s5`! -/
theorem isTraceable_of_minDeg_le_2s5 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) {s : ℕ} (hs : 5 ≤ s)
    (hmin : ∀ v : V, s ≤ G.degree v)
    (hn : Fintype.card V ≤ 2 * s + 5)
    (hLs : Ls G < 2 * (s : ℝ))
    (hdom_bmsv : ∀ (ℓ : ℕ), (∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec (JoinK1 G) ℓ')) →
      ∀ C₀ : CycleVec (JoinK1 G) ℓ, ∀ x ∉ C₀.verts, ∀ y ∉ C₀.verts, ¬ (JoinK1 G).Adj x y) :
    IsTraceable G := by
  by_contra hnot_tr
  have htough : IsOneTough (JoinK1 G) :=
    joinK1_isOneTough_of_ls_lt_two_s G hConn hs hmin (by omega) hLs
  obtain ⟨I, hI_indep, hI_card, hN_bound⟩ :=
    joinK1_hoa_indep_of_not_traceable G hConn hmin (by omega) htough hnot_tr hdom_bmsv
  exact not_exists_hoa_indep_of_n_le_2s5 G (by omega) hn htough I hI_indep hI_card hN_bound

/-- **Window Extractor for `δ ≥ s`, `n = 2s + Δ` (`Δ ≤ s + 2`)**:
Converts the `JoinK1 G` Hoa independent set `I` into a nonempty independent set `W ⊆ V`
and its neighborhood `S_W = N_G(W)` satisfying ALL structural hypotheses of
`hoa_e_cancellation_ls_ge_two_s`! -/
theorem joinK1_hoa_window_extract [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) {s Δ : ℕ} (hΔ_hi : Δ ≤ s + 2)
    (hmin : ∀ v : V, s ≤ G.degree v)
    (hn : Fintype.card V = 2 * s + Δ)
    (htough : IsOneTough (JoinK1 G))
    (hnot_tr : ¬ IsTraceable G)
    (hdom_bmsv : ∀ (ℓ : ℕ), (∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec (JoinK1 G) ℓ')) →
      ∀ C₀ : CycleVec (JoinK1 G) ℓ, ∀ x ∉ C₀.verts, ∀ y ∉ C₀.verts, ¬ (JoinK1 G).Adj x y) :
    ∃ (W S_W : Finset V),
      W.Nonempty ∧
      Disjoint W S_W ∧
      (∀ w ∈ W, G.neighborFinset w ⊆ S_W) ∧
      s + 7 ≤ W.card + Δ ∧
      2 * S_W.card + 4 ≤ 2 * s + Δ := by
  obtain ⟨I, hI_indep, hI_card, hN_bound⟩ :=
    joinK1_hoa_indep_of_not_traceable G hConn hmin (by omega) htough hnot_tr hdom_bmsv
  have hI_ge2 : 2 ≤ I.card := by omega
  have hnone_not : (none : Option V) ∉ I := by
    intro hmem
    obtain ⟨x, hxI, y, hyI, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
    have hex : ∃ v : V, (some v : Option V) ∈ I := by
      cases x with
      | some v => exact ⟨v, hxI⟩
      | none =>
        cases y with
        | none => exact False.elim (hxy rfl)
        | some v => exact ⟨v, hyI⟩
    obtain ⟨v, hvI⟩ := hex
    exact hI_indep none hmem (some v) hvI (by simp [JoinK1])
  let W : Finset V := Finset.univ.filter (fun v : V => (some v : Option V) ∈ I)
  have hI_eq : I = W.image some := by
    ext x
    cases x with
    | none =>
      simp only [Finset.mem_image, W, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => False.elim (hnone_not h), fun ⟨_, _, h⟩ => by cases h⟩
    | some v =>
      simp only [Finset.mem_image, W, Finset.mem_filter, Finset.mem_univ, true_and, Option.some.injEq,
        exists_eq_right]
  have hW_card : W.card = I.card := by
    rw [hI_eq, Finset.card_image_of_injective _ (Option.some_injective V)]
  have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
  let S_W : Finset V := Finset.univ.filter (fun u : V => ∃ w ∈ W, G.Adj w u)
  have hWSW_disj : Disjoint W S_W := by
    rw [Finset.disjoint_left]
    intro u huW huS
    obtain ⟨w, hwW, hwu⟩ := (Finset.mem_filter.mp huS).2
    have hwI : (some w : Option V) ∈ I := (Finset.mem_filter.mp hwW).2
    have huI : (some u : Option V) ∈ I := (Finset.mem_filter.mp huW).2
    exact hI_indep (some w) hwI (some u) huI (by simp [JoinK1, hwu])
  have hW_nbr : ∀ w ∈ W, G.neighborFinset w ⊆ S_W := by
    intro w hw u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw, (G.mem_neighborFinset w u).mp hu⟩
  have hN_sub : insert (none : Option V) (S_W.image some) ⊆
      Finset.univ.filter (fun z : Option V => ∃ x ∈ I, (JoinK1 G).Adj x z) := by
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · obtain ⟨w, hwW⟩ := hWne
      exact ⟨some w, (Finset.mem_filter.mp hwW).2, by simp [JoinK1]⟩
    · obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hz'
      obtain ⟨w, hwW, hwu⟩ := (Finset.mem_filter.mp huS).2
      exact ⟨some w, (Finset.mem_filter.mp hwW).2, by simp [JoinK1, hwu]⟩
  have hnone_not_S : (none : Option V) ∉ S_W.image some := by
    intro hm; obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hm; cases hu
  have hS_le := Finset.card_le_card hN_sub
  rw [Finset.card_insert_of_notMem hnone_not_S,
      Finset.card_image_of_injective _ (Option.some_injective V)] at hS_le
  exact ⟨W, S_W, hWne, hWSW_disj, hW_nbr, by omega, by omega⟩

end WOWII190
