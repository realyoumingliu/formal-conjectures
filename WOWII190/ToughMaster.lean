import WOWII190.NonOneTough

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Master 1-Toughness & `σ₃` Reduction for `H = JoinK1 G` (0 sorry)
Combines `JoinTough.lean` (`k = 1`, `2 ≤ k ≤ s - 2`, `k = s - 1`) and
`NonOneTough.lean` (`k ≥ s`) to prove:
1. `card_connectedComponent_ge_of_surj_cut`: Any surjective edge-constant coloring
   `f : {v // v ∉ S} → Fin q` gives `q ≤ Fintype.card (G.induce ↑Sᶜ).ConnectedComponent`.
2. `joinK1_isOneTough_of_ls_lt_two_s`: For ALL `s ≥ 5`, connected `G` with `δ(G) ≥ s`,
   `n ≤ 3s + 2`, and `Ls G < 2s`, `JoinK1 G` is 1-tough.
3. `joinK1_sigma3_ge`: Every independent triple `{u, v, w}` in `JoinK1 G` satisfies
   `3 * s + 3 ≤ deg_H u + deg_H v + deg_H w` (hence `≥ m = n + 1` whenever `n ≤ 3s + 2`).
4. `not_exists_hoa_indep_of_n_le_2s5`: For ANY `n ≤ 2s + 5`, a 1-tough `JoinK1 G`
   CANNOT have an independent set `I` of size `≥ 3s - n + 7` with `2 * |N_H(I)| + 2 ≤ n`.
   (Completely subsumes Jung 1978 for `n ≤ 2s + 5`!)
-/

/-- Any surjective function `f : {v // v ∉ S} → Fin q` constant along edges of `G`
factors through `(G.induce ↑Sᶜ).ConnectedComponent`, hence `q ≤ #components`. -/
lemma card_connectedComponent_ge_of_surj_cut (G : SimpleGraph V)
    (S : Finset V) {q : ℕ}
    (f : {v : V // v ∉ S} → Fin q)
    (hsurj : Function.Surjective f)
    (hconst : ∀ u v : {v : V // v ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    q ≤ Fintype.card (G.induce ((Sᶜ : Finset V) : Set V)).ConnectedComponent := by
  let Hsub := G.induce ((Sᶜ : Finset V) : Set V)
  let g : ((Sᶜ : Finset V) : Set V) → Fin q := fun x => f ⟨x.1, Finset.mem_compl.mp x.2⟩
  have hg_walk : ∀ u v : ((Sᶜ : Finset V) : Set V), Hsub.Walk u v → g u = g v := by
    intro u v p
    induction p with
    | nil => rfl
    | @cons a b c hab _ ih =>
      exact (hconst ⟨a.1, Finset.mem_compl.mp a.2⟩ ⟨b.1, Finset.mem_compl.mp b.2⟩ hab).trans ih
  let F : Hsub.ConnectedComponent → Fin q :=
    SimpleGraph.ConnectedComponent.lift g (fun u v p _ => hg_walk u v p)
  have hF_surj : Function.Surjective F := by
    intro y
    obtain ⟨⟨v, hv⟩, rfl⟩ := hsurj y
    exact ⟨Hsub.connectedComponentMk ⟨v, Finset.mem_compl.mpr hv⟩, rfl⟩
  have hle := Fintype.card_le_of_surjective F hF_surj
  simpa using hle

/-- **Master Non-1-Tough Theorem (ALL `s ≥ 5`, ALL `k ≥ 1`)**:
If `G` is connected on `V` with `δ(G) ≥ s ≥ 5`, `n ≤ 3s + 2`, and `Ls G < 2s`,
then `JoinK1 G` is 1-tough. -/
theorem joinK1_isOneTough_of_ls_lt_two_s (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) {s : ℕ} (hs : 5 ≤ s)
    (hmin : ∀ v : V, s ≤ G.degree v)
    (hn : Fintype.card V ≤ 3 * s + 2)
    (hLs : Ls G < 2 * (s : ℝ)) :
    IsOneTough (JoinK1 G) := by
  by_contra hnot
  obtain ⟨S, hSne, f, hsurj, hconst⟩ := exists_cut_of_not_oneTough_joinK1 G hConn hnot
  have hScard_pos : 1 ≤ S.card := Finset.card_pos.mpr hSne
  have h2s_le : (2 * s : ℝ) ≤ Ls G := by
    by_cases h1 : S.card = 1
    · obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp h1
      exact nonOneTough_k1 G hConn (by omega) hmin v₀ f hsurj hconst
    · by_cases hmid : S.card ≤ s - 2
      · exact False.elim (nonOneTough_k_mid_impossible G hs hmin hn S (by omega) hmid f hsurj hconst)
      · by_cases hpred : S.card = s - 1
        · exact nonOneTough_k_pred G hConn hs hmin hn S hpred f hsurj hconst
        · have hs_le : s ≤ S.card := by omega
          have hc : S.card + 2 ≤ Fintype.card (G.induce ((Sᶜ : Finset V) : Set V)).ConnectedComponent :=
            card_connectedComponent_ge_of_surj_cut G S f hsurj hconst
          exact nonOneTough_t_ge_s_ls_ge_two_s G hConn (by omega) hmin hn S hs_le hc
  linarith

/-- Every independent triple `{u, v, w}` in `JoinK1 G` avoids the apex `none`,
so its degree sum in `JoinK1 G` is at least `3 * s + 3`. -/
theorem joinK1_sigma3_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : ℕ} (hmin : ∀ v : V, s ≤ G.degree v)
    {u v w : Option V}
    (huv : ¬ (JoinK1 G).Adj u v) (huw : ¬ (JoinK1 G).Adj u w) (_hvw : ¬ (JoinK1 G).Adj v w)
    (huv_ne : u ≠ v) (huw_ne : u ≠ w) (_hvw_ne : v ≠ w) :
    3 * s + 3 ≤ (JoinK1 G).degree u + (JoinK1 G).degree v + (JoinK1 G).degree w := by
  have hne_none : ∀ x y : Option V, x ≠ y → ¬ (JoinK1 G).Adj x y → x ≠ none := by
    intro x y hne hadj hx
    subst hx
    cases y with
    | none => exact hne rfl
    | some b => exact hadj (by simp [JoinK1])
  cases hu : u with
  | none => exact False.elim (hne_none u v huv_ne huv hu)
  | some a =>
    cases hv : v with
    | none => exact False.elim (hne_none v u huv_ne.symm (fun h => huv h.symm) hv)
    | some b =>
      cases hw : w with
      | none => exact False.elim (hne_none w u huw_ne.symm (fun h => huw h.symm) hw)
      | some c =>
        have ha : (JoinK1 G).degree (some a) = G.degree a + 1 := degree_joinK1_some G a
        have hb : (JoinK1 G).degree (some b) = G.degree b + 1 := degree_joinK1_some G b
        have hc : (JoinK1 G).degree (some c) = G.degree c + 1 := degree_joinK1_some G c
        have h1 := hmin a; have h2 := hmin b; have h3 := hmin c
        omega

/-- **Direct 1-tough contradiction for `n ≤ 2s + 5` from Hoa's independent set**:
If `JoinK1 G` is 1-tough, `n ≤ 2s + 5`, and `I : Finset (Option V)` is an independent set of
`JoinK1 G` of size `|I| ≥ 3s - n + 7` whose open neighborhood `N = N_{JoinK1 G}(I)` satisfies
`2 * |N| + 2 ≤ n`, then `False`! (Completely subsumes Jung 1978 for `H = JoinK1 G`.) -/
theorem not_exists_hoa_indep_of_n_le_2s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : ℕ} (hs : 1 ≤ s) (hn_hi : Fintype.card V ≤ 2 * s + 5)
    (htough : IsOneTough (JoinK1 G))
    (I : Finset (Option V))
    (hI_indep : ∀ x ∈ I, ∀ y ∈ I, ¬ (JoinK1 G).Adj x y)
    (hI_card : 3 * s + 7 ≤ Fintype.card V + I.card)
    (hN_bound : 2 * (Finset.univ.filter (fun z : Option V => ∃ x ∈ I, (JoinK1 G).Adj x z)).card + 2 ≤
      Fintype.card V) :
    False := by
  let H := JoinK1 G
  let N : Finset (Option V) := Finset.univ.filter (fun z : Option V => ∃ x ∈ I, H.Adj x z)
  have hN_bound' : 2 * N.card + 2 ≤ Fintype.card V := hN_bound
  have hI_ge_2 : 2 ≤ I.card := by omega
  have hN_le_I : N.card + 1 ≤ I.card := by omega
  have hnone_not_I : (none : Option V) ∉ I := by
    intro hnone
    have hgt : 1 < I.card := by omega
    obtain ⟨x, hxI, y, hyI, hxy⟩ := Finset.one_lt_card.mp hgt
    by_cases hx : x = none
    · cases hy : y with
      | none => exact hxy (hx.trans hy.symm)
      | some a => exact hI_indep none hnone (some a) (hy ▸ hyI) (by simp [JoinK1])
    · cases hx' : x with
      | none => exact hx hx'
      | some a => exact hI_indep none hnone (some a) (hx' ▸ hxI) (by simp [JoinK1])
  have hnone_in_N : (none : Option V) ∈ N := by
    obtain ⟨x, hxI⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ none, x, hxI, ?_⟩
    cases x with
    | none => exact absurd hxI hnone_not_I
    | some a => simp [H, JoinK1]
  have hN_ne : N.Nonempty := ⟨none, hnone_in_N⟩
  have hI_disj_N : Disjoint I N := Finset.disjoint_left.mpr fun x hxI hxN => by
    obtain ⟨y, hyI, hyx⟩ := (Finset.mem_filter.mp hxN).2
    exact hI_indep y hyI x hxI hyx
  obtain ⟨I₀, hI₀_sub, hI₀_card⟩ := Finset.exists_subset_card_eq hN_le_I
  have hI₀_not_N : ∀ x ∈ I₀, x ∉ N := fun x hx => Finset.disjoint_left.mp hI_disj_N (hI₀_sub hx)
  let e : I₀ ≃ Fin (N.card + 1) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hI₀_card])
  let f : {w : Option V // w ∉ N} → Fin (N.card + 1) := fun w =>
    if h : w.1 ∈ I₀ then e ⟨w.1, h⟩ else ⟨0, Nat.succ_pos _⟩
  have hf_surj : Function.Surjective f := by
    intro k
    let x := e.symm k
    refine ⟨⟨x.1, hI₀_not_N x.1 x.2⟩, ?_⟩
    dsimp only [f]
    rw [dif_pos x.2]
    exact e.apply_symm_apply k
  obtain ⟨u, v, huv, hfne⟩ := htough N hN_ne f hf_surj
  by_cases hu : u.1 ∈ I₀
  · have hvN : v.1 ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ v.1, u.1, hI₀_sub hu, huv⟩
    exact v.2 hvN
  · by_cases hv : v.1 ∈ I₀
    · have huN : u.1 ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, v.1, hI₀_sub hv, huv.symm⟩
      exact u.2 huN
    · apply hfne
      dsimp only [f]
      rw [dif_neg hu, dif_neg hv]

end WOWII190
