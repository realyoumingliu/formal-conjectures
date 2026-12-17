import WOWII190.DelZ_OneTough_Part1

/-!
# `DelZ_Odd2a1_Star.lean` — Universal Star CDS closure for `(s, Δ = 2a + 1, a)` (0 sorry)
Closes the odd `I5` boundary `Δ = 2a + 1, |S| = s - 1 + a` (`t = s + a` fibers in `s + a + 1` vertices
⇒ 1 doubleton `{p, q}` + `s + a - 1` singletons `X`) whenever:
- `2 ≤ a`, `a + 3 ≤ s`,
- `s - 1 + a < a * (s - a - 2)` and `s - 1 + a < (a - 1) * (s - a - 1)`.
Covers `(11, 7, 3)`, `(11, 9, 4)`, `(10, 9, 4)` (ALL `I5` gaps at `s = 11` and `s = 10, Δ = 9`) in ONE shot!
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma delZ_odd_2a1_star_close (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s a : ℕ}
    (ha2 : 2 ≤ a) (hsa : a + 3 ≤ s)
    (hI_adj : s - 1 + a < a * (s - a - 2))
    (hI_noadj : s - 1 + a < (a - 1) * (s - a - 1))
    (hn : Fintype.card V = 2 * s + (2 * a + 1))
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hSc : S.card = s - 1 + a)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (s + a)) (hf : Function.Surjective f)
    (hno : ∀ x y : {w : V // w ≠ z ∧ w ∉ S}, G.Adj x.1 y.1 → f x = f y) :
    (2 * s : ℝ) ≤ Ls G := by
  classical
  let fib : Fin (s + a) → Finset V := fun i =>
    Finset.univ.filter (fun v => ∃ h : v ≠ z ∧ v ∉ S, f ⟨v, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (s + a))) fib := fun i _ j _ hij =>
    Finset.disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨_, e1⟩ := (mem_filter.mp h1).2; obtain ⟨_, e2⟩ := (mem_filter.mp h2).2
      exact hij (e1.symm.trans e2)
  have hfib_ne : ∀ i : Fin (s + a), 1 ≤ (fib i).card := fun i => by
    obtain ⟨⟨v, hvz, hvS⟩, hfv⟩ := hf i
    exact card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, hfv⟩⟩
  have hfib_un : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
    ext v; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hvz : v = z
    · exact Or.inr (Or.inl hvz)
    · by_cases hvS : v ∈ S
      · exact Or.inr (Or.inr hvS)
      · exact Or.inl ⟨f ⟨v, hvz, hvS⟩, mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩⟩
  have hfib_disj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S) :=
    Finset.disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨_, _, hvf⟩ := mem_biUnion.mp h1; obtain ⟨⟨hvz, hvS⟩, _⟩ := (mem_filter.mp hvf).2
      rcases mem_insert.mp h2 with rfl | hS; exact hvz rfl; exact hvS hS
  have hfib_sum : ∑ i : Fin (s + a), (fib i).card = s + a + 1 := by
    have h := congrArg Finset.card hfib_un
    rw [card_union_of_disjoint hfib_disj_zS, card_biUnion hfib_disj, card_insert_of_notMem hzS, card_univ] at h
    omega
  have hex_sum : ∑ i : Fin (s + a), ((fib i).card - 1) = 1 := by
    have h2 : ∑ i : Fin (s + a), ((fib i).card - 1 + 1) = ∑ i : Fin (s + a), (fib i).card :=
      sum_congr rfl fun i _ => Nat.sub_add_cancel (hfib_ne i)
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
    omega
  obtain ⟨j₀, _, hj₀_pos⟩ : ∃ j ∈ (Finset.univ : Finset (Fin (s + a))), 0 < (fib j).card - 1 := by
    by_contra hall; push Not at hall
    have : ∑ i : Fin (s + a), ((fib i).card - 1) = 0 := sum_eq_zero fun i hi => by have := hall i hi; omega
    omega
  have hj₀_eq2 : (fib j₀).card = 2 := by
    have hsplit := add_sum_erase Finset.univ (fun i : Fin (s + a) => (fib i).card - 1) (mem_univ j₀)
    omega
  have hother_eq1 : ∀ i : Fin (s + a), i ≠ j₀ → (fib i).card = 1 := fun i hi => by
    have hsplit := add_sum_erase Finset.univ (fun k : Fin (s + a) => (fib k).card - 1) (mem_univ j₀)
    have hrest0 : ∑ k ∈ Finset.univ.erase j₀, ((fib k).card - 1) = 0 := by omega
    have hki : ((fib i).card - 1) = 0 := (sum_eq_zero_iff.mp hrest0) i (mem_erase.mpr ⟨hi, mem_univ i⟩)
    have := hfib_ne i; omega
  obtain ⟨p, q, hpq, hfibj₀_eq⟩ := card_eq_two.mp hj₀_eq2
  let X : Finset V := (Finset.univ.erase j₀).biUnion fib
  have hX_card : X.card = s - 1 + a := by
    dsimp only [X]
    rw [card_biUnion (fun i _ j _ hij => hfib_disj (mem_univ i) (mem_univ j) hij)]
    calc ∑ i ∈ Finset.univ.erase j₀, (fib i).card
        = ∑ _i ∈ Finset.univ.erase j₀, 1 := sum_congr rfl fun i hi => hother_eq1 i (mem_erase.mp hi).1
      _ = (Finset.univ.erase j₀).card := by simp
      _ = s - 1 + a := by rw [card_erase_of_mem (mem_univ j₀), card_univ, Fintype.card_fin]; omega
  have hX_prop : ∀ x ∈ X, x ≠ z ∧ x ∉ S ∧ x ∉ fib j₀ ∧ G.neighborFinset x ⊆ insert z S := fun x hx => by
    obtain ⟨i, hi, hxf⟩ := mem_biUnion.mp hx
    have hij : i ≠ j₀ := (mem_erase.mp hi).1
    obtain ⟨⟨hxz, hxS⟩, hfx⟩ := (mem_filter.mp hxf).2
    refine ⟨hxz, hxS, fun hxj => hij (hfx.symm.trans (mem_filter.mp hxj).2.2), fun y hy => ?_⟩
    have hadj := (G.mem_neighborFinset x y).mp hy
    by_cases hyz : y = z
    · exact hyz ▸ mem_insert_self z S
    · by_cases hyS : y ∈ S
      · exact mem_insert_of_mem hyS
      · have hyf : y ∈ fib i := mem_filter.mpr ⟨mem_univ y, ⟨hyz, hyS⟩, (hno ⟨x, hxz, hxS⟩ ⟨y, hyz, hyS⟩ hadj).symm.trans hfx⟩
        have h1 := hother_eq1 i hij
        have hxy : y = x := by
          by_contra hne
          have := (card_pair (Ne.symm hne)).symm.trans_le (card_le_card (insert_subset hxf (singleton_subset_iff.mpr hyf)))
          omega
        exact absurd hxy hadj.ne.symm
  have hX_degS : ∀ x ∈ X, s - 1 ≤ (G.neighborFinset x ∩ S).card ∧
      (¬ G.Adj x z → s ≤ (G.neighborFinset x ∩ S).card) := fun x hx => by
    obtain ⟨hxz, _, _, hsub⟩ := hX_prop x hx
    have hdeg := hrest x hxz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hsub1 : G.neighborFinset x ⊆ insert z (G.neighborFinset x ∩ S) := fun y hy => by
      rcases mem_insert.mp (hsub hy) with rfl | hyS
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hy, hyS⟩)
    refine ⟨by have := (card_le_card hsub1).trans (card_insert_le _ _); omega, fun hnxz => ?_⟩
    have hsub2 : G.neighborFinset x ⊆ G.neighborFinset x ∩ S := fun y hy => by
      rcases mem_insert.mp (hsub hy) with hyz | hyS
      · rw [hyz] at hy; exact absurd ((G.mem_neighborFinset x z).mp hy) hnxz
      · exact mem_inter.mpr ⟨hy, hyS⟩
    exact hdeg.trans (card_le_card hsub2)
  have hpq_degS : ∀ w ∈ fib j₀, s - 2 ≤ (G.neighborFinset w ∩ S).card := fun w hw => by
    obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hw).2
    have hsub : G.neighborFinset w ⊆ (fib j₀).erase w ∪ insert z (G.neighborFinset w ∩ S) := fun y hy => by
      have hadj := (G.mem_neighborFinset w y).mp hy
      by_cases hyz : y = z
      · exact mem_union_right _ (hyz ▸ mem_insert_self _ _)
      · by_cases hyS : y ∈ S
        · exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hy, hyS⟩))
        · exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ y, ⟨hyz, hyS⟩,
            (hno ⟨w, hwz, hwS⟩ ⟨y, hyz, hyS⟩ hadj).symm.trans hfw⟩⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := card_insert_le z (G.neighborFinset w ∩ S)
    rw [card_erase_of_mem hw, hj₀_eq2] at h1
    have hdeg := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hp_mem : p ∈ fib j₀ := hfibj₀_eq ▸ mem_insert_self p {q}
  have hq_mem : q ∈ fib j₀ := hfibj₀_eq ▸ mem_insert_of_mem (mem_singleton_self q)
  obtain ⟨x₀, hx₀X⟩ := card_pos.mp (by omega : 0 < X.card)
  let Nx := G.neighborFinset x₀ ∩ S
  let Mx := S \ Nx
  have hNx_sub : Nx ⊆ S := inter_subset_right
  have hNx_ge : s - 1 ≤ Nx.card := (hX_degS x₀ hx₀X).1
  have hMx_card : Mx.card = S.card - Nx.card := by dsimp only [Mx]; rw [card_sdiff, inter_eq_left.mpr hNx_sub]
  have hNx_le : Nx.card ≤ S.card := card_le_card hNx_sub
  have hex_up : ∃ u_p ∈ Nx, G.Adj u_p p := by
    have h1 : 0 < (Nx ∩ (G.neighborFinset p ∩ S)).card := by
      have hun : Nx ∪ (G.neighborFinset p ∩ S) ⊆ S := union_subset hNx_sub inter_subset_right
      have hcu := card_le_card hun; have hci := card_union_add_card_inter Nx (G.neighborFinset p ∩ S)
      have hp := hpq_degS p hp_mem; omega
    obtain ⟨u_p, hu_p⟩ := card_pos.mp h1
    exact ⟨u_p, (mem_inter.mp hu_p).1, ((G.mem_neighborFinset p u_p).mp (mem_inter.mp (mem_inter.mp hu_p).2).1).symm⟩
  have hex_uq : ∃ u_q ∈ Nx, G.Adj u_q q := by
    have h1 : 0 < (Nx ∩ (G.neighborFinset q ∩ S)).card := by
      have hun : Nx ∪ (G.neighborFinset q ∩ S) ⊆ S := union_subset hNx_sub inter_subset_right
      have hcu := card_le_card hun; have hci := card_union_add_card_inter Nx (G.neighborFinset q ∩ S)
      have hq := hpq_degS q hq_mem; omega
    obtain ⟨u_q, hu_q⟩ := card_pos.mp h1
    exact ⟨u_q, (mem_inter.mp hu_q).1, ((G.mem_neighborFinset q u_q).mp (mem_inter.mp (mem_inter.mp hu_q).2).1).symm⟩
  obtain ⟨u_p, hu_pNx, hup_p⟩ := hex_up
  obtain ⟨u_q, hu_qNx, huq_q⟩ := hex_uq
  have hU_dom_X : ∀ U : Finset V, U ⊆ S → a + 1 ≤ U.card → ∀ x ∈ X, ∃ u ∈ U, G.Adj u x := fun U hUsub hUc x hxX => by
    have hmiss : (S \ G.neighborFinset x).card ≤ a := by
      have := (hX_degS x hxX).1
      have hleS : (G.neighborFinset x ∩ S).card ≤ S.card := card_le_card inter_subset_right
      rw [card_sdiff]; omega
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (U \ (S \ G.neighborFinset x)).card by
      have hle : (U ∩ (S \ G.neighborFinset x)).card ≤ (S \ G.neighborFinset x).card := card_le_card inter_subset_right
      rw [card_sdiff, inter_comm]; omega)
    have huU := (mem_sdiff.mp hu).1
    refine ⟨u, huU, ?_⟩
    by_contra hno
    exact (mem_sdiff.mp hu).2 (mem_sdiff.mpr ⟨hUsub huU, fun h => hno ((G.mem_neighborFinset x u).mp h).symm⟩)
  have hExtU : ∀ U₀ : Finset V, U₀ ⊆ Nx → U₀.card ≤ a + 1 →
      ∃ U : Finset V, U₀ ⊆ U ∧ U ⊆ Nx ∧ U.card = a + 1 := fun U₀ hU₀sub hU₀c => by
    have hrem : a + 1 - U₀.card ≤ (Nx \ U₀).card := by rw [card_sdiff, inter_eq_left.mpr hU₀sub]; omega
    obtain ⟨E, hEsub, hEc⟩ := exists_subset_card_eq hrem
    have hdj : Disjoint U₀ E := disjoint_sdiff_self_right.mono_right hEsub
    refine ⟨U₀ ∪ E, subset_union_left, union_subset hU₀sub (hEsub.trans sdiff_subset), ?_⟩
    rw [card_union_of_disjoint hdj, hEc]; omega
  let R0 : Finset V := if G.Adj x₀ z then Mx else insert z Mx
  have hR0_le : R0.card ≤ a := by
    dsimp only [R0]
    split_ifs with hxz
    · omega
    · have hxs : s ≤ Nx.card := (hX_degS x₀ hx₀X).2 hxz
      have := card_insert_le z Mx; omega
  have hDom_sub_R0 : ∀ (U : Finset V), U ⊆ Nx → u_p ∈ U → u_q ∈ U → U.card = a + 1 →
      ∀ v : V, v ∉ insert x₀ U → (∀ d ∈ insert x₀ U, ¬ G.Adj d v) → v ∈ R0 := fun U hUsub hupU huqU hUc v hvnotD hvno => by
    by_cases hvz : v = z
    · dsimp only [R0]
      split_ifs with hxz
      · exact absurd (hvz ▸ hxz) (hvno x₀ (mem_insert_self _ _))
      · exact hvz ▸ mem_insert_self _ _
    · by_cases hvS : v ∈ S
      · have hvnotNx : v ∉ Nx := fun h => hvno x₀ (mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp h).1)
        have hvMx : v ∈ Mx := mem_sdiff.mpr ⟨hvS, hvnotNx⟩
        dsimp only [R0]; split_ifs; exact hvMx; exact mem_insert_of_mem hvMx
      · exfalso
        by_cases hvj : v ∈ fib j₀
        · rw [hfibj₀_eq] at hvj
          rcases mem_insert.mp hvj with hvp | hvq
          · exact hvno u_p (mem_insert_of_mem hupU) (hvp ▸ hup_p)
          · exact hvno u_q (mem_insert_of_mem huqU) (mem_singleton.mp hvq ▸ huq_q)
        · have hvX : v ∈ X := by
            let i := f ⟨v, hvz, hvS⟩
            have hi : i ≠ j₀ := fun h => hvj (mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, h⟩)
            exact mem_biUnion.mpr ⟨i, mem_erase.mpr ⟨hi, mem_univ i⟩, mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩⟩
          obtain ⟨u, huU, huv⟩ := hU_dom_X U (hUsub.trans hNx_sub) (by omega) v hvX
          exact hvno u (mem_insert_of_mem huU) huv
  by_cases hcross : ∃ u ∈ Nx, ∃ v ∈ R0, G.Adj u v
  · obtain ⟨u, huNx, v, hvR0, huv⟩ := hcross
    let U₀ : Finset V := {u_p, u_q, u}
    have hU₀sub : U₀ ⊆ Nx := insert_subset hu_pNx (insert_subset hu_qNx (singleton_subset_iff.mpr huNx))
    have hU₀c : U₀.card ≤ a + 1 := by
      dsimp only [U₀]; have h1 := card_insert_le u_p ({u_q, u} : Finset V); have h2 := card_insert_le u_q ({u} : Finset V); simp at h2; omega
    obtain ⟨U, hU₀U, hUNx, hUc⟩ := hExtU U₀ hU₀sub hU₀c
    have hupU : u_p ∈ U := hU₀U (mem_insert_self _ _)
    have huqU : u_q ∈ U := hU₀U (mem_insert_of_mem (mem_insert_self _ _))
    have huU : u ∈ U := hU₀U (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    let D := insert x₀ U
    have hD_card : D.card ≤ a + 2 := by dsimp only [D]; have := card_insert_le x₀ U; omega
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_star G x₀ U fun y hy => (G.mem_neighborFinset x₀ y).mp (mem_inter.mp (hUNx hy)).1
    let R := (Finset.univ \ D).filter (fun w => ∀ d ∈ D, ¬ G.Adj d w)
    have hR_sub : R ⊆ R0.erase v := fun w hw => by
      have hwnotD := (mem_sdiff.mp (mem_filter.mp hw).1).2
      have hwno := (mem_filter.mp hw).2
      refine mem_erase.mpr ⟨fun h => hwno u (mem_insert_of_mem huU) (h ▸ huv), hDom_sub_R0 U hUNx hupU huqU hUc w hwnotD hwno⟩
    have hR_le : R.card ≤ a - 1 := by have h1 := card_le_card hR_sub; rw [card_erase_of_mem hvR0] at h1; omega
    have habs := cds_absorption G hConn D ⟨x₀, mem_insert_self _ _⟩ hD_conn
    have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
    exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs
  · push Not at hcross
    let U₀ : Finset V := {u_p, u_q}
    have hU₀sub : U₀ ⊆ Nx := insert_subset hu_pNx (singleton_subset_iff.mpr hu_qNx)
    have hU₀c : U₀.card ≤ a + 1 := by dsimp only [U₀]; have h1 := card_insert_le u_p ({u_q} : Finset V); simp at h1; omega
    obtain ⟨U, hU₀U, hUNx, hUc⟩ := hExtU U₀ hU₀sub hU₀c
    have hupU : u_p ∈ U := hU₀U (mem_insert_self _ _)
    have huqU : u_q ∈ U := hU₀U (mem_insert_of_mem (mem_singleton_self _))
    by_cases hR0_lt : R0.card ≤ a - 1
    · let D := insert x₀ U
      have hD_card : D.card ≤ a + 2 := by dsimp only [D]; have := card_insert_le x₀ U; omega
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_star G x₀ U fun y hy => (G.mem_neighborFinset x₀ y).mp (mem_inter.mp (hUNx hy)).1
      let R := (Finset.univ \ D).filter (fun w => ∀ d ∈ D, ¬ G.Adj d w)
      have hR_sub : R ⊆ R0 := fun w hw => hDom_sub_R0 U hUNx hupU huqU hUc w (mem_sdiff.mp (mem_filter.mp hw).1).2 (mem_filter.mp hw).2
      have hR_le : R.card ≤ a - 1 := (card_le_card hR_sub).trans hR0_lt
      have habs := cds_absorption G hConn D ⟨x₀, mem_insert_self _ _⟩ hD_conn
      have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs
    · have hR0_eq : R0.card = a := by omega
      have hMx_sub_R0 : Mx ⊆ R0 := by dsimp only [R0]; split_ifs; exact Subset.refl _; exact subset_insert z Mx
      have hMx_degX : ∀ v ∈ Mx, s - Mx.card - 2 ≤ (G.neighborFinset v ∩ X).card := fun v hvMx => by
        have hvS : v ∈ S := (mem_sdiff.mp hvMx).1
        have hvz : v ≠ z := fun h => hzS (h ▸ hvS)
        have hsub : G.neighborFinset v ⊆ (Mx.erase v ∪ {z, p, q}) ∪ (G.neighborFinset v ∩ X) := fun w hw => by
          have hvw := (G.mem_neighborFinset v w).mp hw
          by_cases hwz : w = z
          · exact mem_union_left _ (mem_union_right _ (hwz ▸ mem_insert_self _ _))
          · by_cases hwS : w ∈ S
            · by_cases hwNx : w ∈ Nx
              · exact absurd hvw.symm (hcross w hwNx v (hMx_sub_R0 hvMx))
              · exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hvw.ne.symm, mem_sdiff.mpr ⟨hwS, hwNx⟩⟩))
            · by_cases hwj : w ∈ fib j₀
              · rw [hfibj₀_eq] at hwj
                rcases mem_insert.mp hwj with hwp | hwq
                · exact mem_union_left _ (mem_union_right _ (mem_insert_of_mem (hwp ▸ mem_insert_self _ _)))
                · exact mem_union_left _ (mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem hwq)))
              · refine mem_union_right _ (mem_inter.mpr ⟨hw, ?_⟩)
                let i := f ⟨w, hwz, hwS⟩
                have hi : i ≠ j₀ := fun h => hwj (mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, h⟩)
                exact mem_biUnion.mpr ⟨i, mem_erase.mpr ⟨hi, mem_univ i⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
        have h1 := card_le_card hsub
        have h1a := card_union_le (Mx.erase v ∪ {z, p, q}) (G.neighborFinset v ∩ X)
        have h1b := card_union_le (Mx.erase v) ({z, p, q} : Finset V)
        have h2 : ({z, p, q} : Finset V).card ≤ 3 := by
          have ha := card_insert_le z ({p, q} : Finset V); have hb := card_insert_le p ({q} : Finset V); simp at hb; omega
        have h3 : (Mx.erase v).card = Mx.card - 1 := card_erase_of_mem hvMx
        have hpos : 1 ≤ Mx.card := card_pos.mpr ⟨v, hvMx⟩
        have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
      have hMx_prod : X.card < Mx.card * (s - Mx.card - 2) := by
        by_cases hxz : G.Adj x₀ z
        · have hMxeq : Mx.card = a := by dsimp only [R0] at hR0_eq; rw [if_pos hxz] at hR0_eq; exact hR0_eq
          rw [hX_card, hMxeq]; exact hI_adj
        · have hMx_le : Mx.card ≤ a - 1 := by have hxs : s ≤ Nx.card := (hX_degS x₀ hx₀X).2 hxz; omega
          have hMxeq : Mx.card = a - 1 := by
            dsimp only [R0] at hR0_eq; rw [if_neg hxz] at hR0_eq
            have := card_insert_le z Mx; omega
          rw [hX_card, hMxeq, show s - (a - 1) - 2 = s - a - 1 by omega]; exact hI_noadj
      have hex_x1 : ∃ x₁ ∈ X, 2 ≤ (G.neighborFinset x₁ ∩ Mx).card := by
        have hsum : ∑ x ∈ X, (G.neighborFinset x ∩ Mx).card = ∑ v ∈ Mx, (G.neighborFinset v ∩ X).card := by
          have h1 : ∀ x ∈ X, (G.neighborFinset x ∩ Mx).card = ∑ v ∈ Mx, if G.Adj x v then 1 else 0 := fun x _ => by
            rw [show G.neighborFinset x ∩ Mx = Mx.filter (fun v => G.Adj x v) by ext v; simp [mem_inter, mem_filter, G.mem_neighborFinset, and_comm], card_filter]
          have h2 : ∀ v ∈ Mx, (G.neighborFinset v ∩ X).card = ∑ x ∈ X, if G.Adj x v then 1 else 0 := fun v _ => by
            rw [show G.neighborFinset v ∩ X = X.filter (fun x => G.Adj x v) by ext x; simp [mem_inter, mem_filter, G.mem_neighborFinset, adj_comm, and_comm], card_filter]
          rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2]
        have hlb : Mx.card * (s - Mx.card - 2) ≤ ∑ x ∈ X, (G.neighborFinset x ∩ Mx).card := by
          rw [hsum]
          calc Mx.card * (s - Mx.card - 2) = ∑ _v ∈ Mx, (s - Mx.card - 2) := by simp
            _ ≤ ∑ v ∈ Mx, (G.neighborFinset v ∩ X).card := sum_le_sum hMx_degX
        by_contra hall; push Not at hall
        have hub : ∑ x ∈ X, (G.neighborFinset x ∩ Mx).card ≤ X.card := by
          calc ∑ x ∈ X, (G.neighborFinset x ∩ Mx).card ≤ ∑ _x ∈ X, 1 := sum_le_sum fun x hx => by have := hall x hx; omega
            _ = X.card := by simp
        omega
      obtain ⟨x₁, hx₁X, hx₁_hit2⟩ := hex_x1
      obtain ⟨u₁, hu₁U, hu₁x₁⟩ := hU_dom_X U (hUNx.trans hNx_sub) (by omega) x₁ hx₁X
      let D := insert x₁ (insert x₀ U)
      have hD_card : D.card ≤ a + 3 := by dsimp only [D]; have h1 := card_insert_le x₁ (insert x₀ U); have h2 := card_insert_le x₀ U; omega
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_of_adj G (insert x₀ U)
          (connected_insert_star G x₀ U fun y hy => (G.mem_neighborFinset x₀ y).mp (mem_inter.mp (hUNx hy)).1)
          x₁ u₁ (mem_insert_of_mem hu₁U) hu₁x₁
      let R := (Finset.univ \ D).filter (fun w => ∀ d ∈ D, ¬ G.Adj d w)
      have hR_sub : R ⊆ R0 \ (G.neighborFinset x₁ ∩ Mx) := fun w hw => by
        have hwnotD := (mem_sdiff.mp (mem_filter.mp hw).1).2
        have hwno := (mem_filter.mp hw).2
        refine mem_sdiff.mpr ⟨hDom_sub_R0 U hUNx hupU huqU hUc w (fun h => hwnotD (mem_insert_of_mem h)) (fun d hd => hwno d (mem_insert_of_mem hd)), fun h => ?_⟩
        exact hwno x₁ (mem_insert_self _ _) ((G.mem_neighborFinset x₁ w).mp (mem_inter.mp h).1)
      have hR_le : R.card ≤ a - 2 := by
        have hsub_inter : G.neighborFinset x₁ ∩ Mx ⊆ R0 := inter_subset_right.trans hMx_sub_R0
        have h1 := card_le_card hR_sub; rw [card_sdiff, inter_eq_left.mpr hsub_inter] at h1; omega
      have habs := cds_absorption G hConn D ⟨x₁, mem_insert_self _ _⟩ hD_conn
      have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs

lemma delZ_s11_d7_a3_close (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hn : Fintype.card V = 29)
    (hrest : ∀ v : V, v ≠ z → 11 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hSc : S.card = 13)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 14) (hf : Function.Surjective f)
    (hno : ∀ x y : {w : V // w ≠ z ∧ w ∉ S}, G.Adj x.1 y.1 → f x = f y) :
    (22 : ℝ) ≤ Ls G := by
  have h := delZ_odd_2a1_star_close G hConn z (s := 11) (a := 3) (by omega) (by omega) (by omega) (by omega) (by omega) hrest S hzS hSc f hf hno
  norm_num at h; exact h

lemma delZ_s11_d9_a4_close (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hn : Fintype.card V = 31)
    (hrest : ∀ v : V, v ≠ z → 11 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hSc : S.card = 14)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 15) (hf : Function.Surjective f)
    (hno : ∀ x y : {w : V // w ≠ z ∧ w ∉ S}, G.Adj x.1 y.1 → f x = f y) :
    (22 : ℝ) ≤ Ls G := by
  have h := delZ_odd_2a1_star_close G hConn z (s := 11) (a := 4) (by omega) (by omega) (by omega) (by omega) (by omega) hrest S hzS hSc f hf hno
  norm_num at h; exact h

lemma delZ_s10_d9_a4_close (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hn : Fintype.card V = 29)
    (hrest : ∀ v : V, v ≠ z → 10 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hSc : S.card = 13)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 14) (hf : Function.Surjective f)
    (hno : ∀ x y : {w : V // w ≠ z ∧ w ∉ S}, G.Adj x.1 y.1 → f x = f y) :
    (20 : ℝ) ≤ Ls G := by
  have h := delZ_odd_2a1_star_close G hConn z (s := 10) (a := 4) (by omega) (by omega) (by omega) (by omega) (by omega) hrest S hzS hSc f hf hno
  norm_num at h; exact h

end WOWII190
