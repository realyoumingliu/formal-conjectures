import WOWII190.DeadLeaf3TierPart1
import WOWII190.R39_S5_Close

set_option maxHeartbeats 1200000

/-!
# `R40_S5_OneTough_16_17.lean` — Universal Two-Round `|L| - |I|` Engine (`s ≥ 5, n ≥ 3s + 1`) & Unconditional `s = 5` Closure (0 sorry)

Proves:
1. `connected_of_isOneTough`: any 1-tough graph on `≥ 3` vertices is connected.
2. `delZ_ls_ge_two_s_of_ge_3s_add_1`: for EVERY `s ≥ 5`, `n ≥ 3s + 1`, `G.Connected`,
   `(G.induce {v | v ≠ z}).Connected`, and `∀ v ≠ z, s ≤ G.degree v`, we have `(2 * s : ℝ) ≤ Ls G`!
   (Pure integer potential `Ψ(T) = |L(T)| - |I(T)|` + 3 elementary greedy moves + 2-round
    double-star bootstrapping — ZERO weights, ZERO LP, ZERO case explosion!)
3. `conjecture190_s5_uncond`: **100% unconditional WOWII #190 for `secondSmallestDegree G = 5`**
   (eliminates `Residual190_s5` completely!).

0 sorry, 0 custom axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Any 1-tough graph on `≥ 3` vertices is connected. -/
theorem connected_of_isOneTough {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hT : IsOneTough H) (hcard3 : 3 ≤ Fintype.card W) :
    H.Connected := by
  haveI : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  refine SimpleGraph.Connected.mk fun a b => ?_
  by_cases hab : a = b
  · subst hab; exact SimpleGraph.Reachable.refl a
  · have hne : (Finset.univ \ ({a, b} : Finset W)).Nonempty := by
      apply Finset.card_pos.mp
      have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({a, b} : Finset W))
      rw [Finset.card_univ] at hadd
      have h2 : ({a, b} : Finset W).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨c, hc⟩ := hne
    have hca : c ≠ a := fun h => (Finset.mem_sdiff.mp hc).2 (by simp [h])
    have hcb : c ≠ b := fun h => (Finset.mem_sdiff.mp hc).2 (by simp [h])
    have hconn := twoConnected_of_oneTough H hT hcard3 c
    obtain ⟨p⟩ := hconn ⟨a, hca.symm⟩ ⟨b, hcb.symm⟩
    exact ⟨p.map (SimpleGraph.Embedding.induce {w : W | w ≠ c}).toHom⟩

/-! ### Section 1: Pure Integer Potential `Ψ(T) = (leafFinset T).card - (intFinset T).card` -/

private noncomputable def psiLI {G : SimpleGraph V} (T : Subgraph G) : ℤ :=
  ((leafFinset T).card : ℤ) - ((intFinset T).card : ℤ)

/-- Expanding a leaf `u ∈ L(T)` by `S = N(u) \ T` changes `psiLI` by `S.card - 2`. -/
private lemma expandLeaf_psiLI {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Subgraph G} (hT : IsGoodTree G T) {u : V} (huL : u ∈ leafFinset T)
    (hS_ne : (G.neighborFinset u \ T.verts.toFinset).Nonempty) :
    let S := G.neighborFinset u \ T.verts.toFinset
    have hu : u ∈ T.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T huL)
    have hS_adj : ∀ w ∈ S, G.Adj u w := fun w hw => (G.mem_neighborFinset u w).mp (Finset.mem_sdiff.mp hw).1
    let T' := addStarSub T u hu S hS_adj
    psiLI T' = psiLI T + ((S.card : ℤ) - 2) := by
  intro S hu hS_adj T'
  obtain ⟨_, hleaf', hint', hu_not_int, hdisj⟩ := expandLeaf_isGoodTree hT huL hS_ne
  unfold psiLI
  rw [hleaf', hint', Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem huL,
      Finset.card_insert_of_notMem hu_not_int]
  have h1 : 1 ≤ (leafFinset T).card := Finset.card_pos.mpr ⟨u, huL⟩
  rw [Nat.cast_add, Nat.cast_sub h1, Nat.cast_add]; push_cast; ring

/-- Any path from `a ∈ T.verts` to `b ∉ T.verts` avoiding `z` has an outside tail starting in `T.verts`
    whose vertices after the start all lie outside `T.verts` and are `≠ z`. -/
private lemma exists_outside_tail_avoidZ {G : SimpleGraph V} {T : Subgraph G} {z : V} :
    ∀ (n : ℕ) {a b : V} (p : G.Walk a b), p.length = n → p.IsPath →
      (∀ v ∈ p.support, v ≠ z) → a ∈ T.verts → b ∉ T.verts →
      ∃ u : V, u ∈ T.verts ∧ ∃ q : G.Walk u b, q.IsPath ∧
        (∀ x ∈ q.support.tail, x ∉ T.verts ∧ x ≠ z) ∧ 1 ≤ q.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b p hlen hp hnz ha hb
    cases p with
    | nil => exact False.elim (hb ha)
    | @cons _ d _ hadj rest =>
      by_cases hall : ∀ x ∈ rest.support, x ∉ T.verts
      · refine ⟨a, ha, SimpleGraph.Walk.cons hadj rest, hp, ?_, by simp⟩
        intro x hx
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hx
        exact ⟨hall x hx, hnz x (List.mem_cons_of_mem a hx)⟩
      · push Not at hall
        obtain ⟨x, hx_mem, hxT⟩ := hall
        let r := rest.dropUntil x hx_mem
        have hr_path : r.IsPath := hp.of_cons.dropUntil hx_mem
        have hr_nz : ∀ v ∈ r.support, v ≠ z := fun v hv =>
          hnz v (List.mem_cons_of_mem a (SimpleGraph.Walk.support_dropUntil_subset_support rest hx_mem hv))
        have hr_len : r.length < n := by
          have h1 : r.length ≤ rest.length := SimpleGraph.Walk.length_dropUntil_le_length rest hx_mem
          simp only [SimpleGraph.Walk.length_cons] at hlen; omega
        exact ih r.length hr_len r rfl hr_path hr_nz hxT hb

/-- If `q : G.Walk u b` has `u ∈ T.verts`, all vertices of `q.support.tail` outside `T.verts` and `≠ z`,
    `1 ≤ q.length`, and `b` has NO neighbor in `L(T)`, then along `q.support.tail` there exist adjacent
    vertices `w ~ y` (`w, y ∉ T.verts`, `y ≠ z`) with `w` adjacent to some `u' ∈ L(T)` and `y` having
    NO neighbor in `T.verts`. -/
private lemma exists_bridge_to_nonNbr {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Subgraph G} (hT : IsGoodTree G T) {z : V} :
    ∀ (n : ℕ) {w b : V} (q : G.Walk w b), q.length = n →
      (∀ x ∈ q.support, x ∉ T.verts ∧ x ≠ z) →
      (∃ u ∈ leafFinset T, G.Adj u w) →
      (∀ v ∈ T.verts, ¬ G.Adj b v) →
      ∃ u' ∈ leafFinset T, ∃ a y : V, a ∉ T.verts ∧ y ∉ T.verts ∧ y ≠ z ∧
        G.Adj u' a ∧ G.Adj a y ∧ (∀ v ∈ T.verts, ¬ G.Adj y v) := by
  intro n
  induction n with
  | zero =>
    intro w b q hlen _ ⟨u, huL, huw⟩ hb_no
    cases q with
    | nil => exact False.elim (hb_no u (Set.mem_toFinset.mp (leafFinset_subset_verts T huL)) huw.symm)
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro w b q hlen hout ⟨u, huL, huw⟩ hb_no
    cases q with
    | nil => simp at hlen
    | @cons _ d _ hwd rest =>
      have hw_out : w ∉ T.verts := (hout w (by simp)).1
      have hd_out : d ∉ T.verts ∧ d ≠ z := hout d (by simp)
      by_cases hd_adj : ∃ v ∈ T.verts, G.Adj d v
      · obtain ⟨v, hvT, hdv⟩ := hd_adj
        have hvL : v ∈ leafFinset T := mem_leaf_of_adj_out hT hvT hd_out.1 hdv.symm
        exact ih rest (by simp at hlen; exact hlen)
          (fun x hx => hout x (List.mem_cons_of_mem w hx)) ⟨v, hvL, hdv.symm⟩ hb_no
      · push Not at hd_adj
        exact ⟨u, huL, w, d, hw_out, hd_out.1, hd_out.2, huw, hwd, hd_adj⟩

/-- **Greedy Terminal Lemma for `Ψ(T) = |L(T)| - |I(T)|` (`s ≥ 5`)**:
    Starting from ANY good tree `T₀` containing at least one vertex `v_base ≠ z`,
    if `Ls G < 2s` and `(G - z).Connected`, there is a terminal good tree `T ⊇ T₀` with:
    - `psiLI T₀ ≤ psiLI T`,
    - `(leafFinset T).card ≤ 2s - 1`,
    - `∀ v ∈ leafFinset T, extDeg G T v ≤ 1`,
    - `∀ x ∉ T.verts, x ≠ z → (∃ u ∈ leafFinset T, G.Adj u x) ∧ extDeg G T x ≤ 2`,
    - if `(leafFinset T).card = 2s - 1`, then `∀ x ∉ T.verts, x ≠ z → extDeg G T x ≤ 1`. -/
private lemma psiLI_greedy_terminal (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {s : ℕ} (hs5 : 5 ≤ s) (z : V)
    (hConnZ : (G.induce {v : V | v ≠ z}).Connected)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hLs_lt : Ls G < (2 * s : ℝ))
    (T₀ : Subgraph G) (hT₀ : IsGoodTree G T₀)
    (v_base : V) (hv_base_in : v_base ∈ T₀.verts) (hv_base_ne : v_base ≠ z) :
    ∃ T : Subgraph G, IsGoodTree G T ∧ T₀.verts ⊆ T.verts ∧
      psiLI T₀ ≤ psiLI T ∧ (leafFinset T).card ≤ 2 * s - 1 ∧
      (∀ v ∈ leafFinset T, extDeg G T v ≤ 1) ∧
      (∀ x : V, x ∉ T.verts → x ≠ z → extDeg G T x ≤ 2) ∧
      (∀ x : V, x ∉ T.verts → x ≠ z → (leafFinset T).card = 2 * s - 1 → extDeg G T x ≤ 1) := by
  have hleaf_lt : ∀ T : Subgraph G, IsTree T.coe → (leafFinset T).card ≤ 2 * s - 1 := fun T hT => by
    have hle : ((leafFinset T).card : ℝ) ≤ Ls G := ls_ge_leaves_of_subtree G hG T hT
    have hnat : (leafFinset T).card < 2 * s := by exact_mod_cast (lt_of_le_of_lt hle hLs_lt)
    omega
  -- One greedy step (Moves 1, 2, 3): preserves `psiLI` and strictly increases `|T.verts|`!
  have hstep : ∀ T : Subgraph G, IsGoodTree G T → T₀.verts ⊆ T.verts →
      ((∃ u ∈ leafFinset T, 2 ≤ extDeg G T u) ∨
       (∃ u ∈ leafFinset T, ∃ w : V, G.Adj u w ∧ w ∉ T.verts ∧ 3 ≤ extDeg G T w) ∨
       (∃ u ∈ leafFinset T, ∃ w y : V, w ∉ T.verts ∧ y ∉ T.verts ∧ y ≠ z ∧
         G.Adj u w ∧ G.Adj w y ∧ (∀ v ∈ T.verts, ¬ G.Adj y v))) →
      ∃ T' : Subgraph G, IsGoodTree G T' ∧ T.verts ⊆ T'.verts ∧
        T.verts.toFinset.card < T'.verts.toFinset.card ∧ psiLI T ≤ psiLI T' := by
    intro T hT _ hmove
    -- Priority 1: `∃ u ∈ L(T), 2 ≤ extDeg G T u`
    by_cases h1 : ∃ u ∈ leafFinset T, 2 ≤ extDeg G T u
    · obtain ⟨u, huL, h2⟩ := h1
      set S := G.neighborFinset u \ T.verts.toFinset
      have hS2 : 2 ≤ S.card := h2
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hu : u ∈ T.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T huL)
      have hS_adj : ∀ w ∈ S, G.Adj u w := fun w hw => (G.mem_neighborFinset u w).mp (Finset.mem_sdiff.mp hw).1
      have hS_disj : ∀ w ∈ S, w ∉ T.verts := fun w hw hwT => (Finset.mem_sdiff.mp hw).2 (Set.mem_toFinset.mpr hwT)
      set T' := addStarSub T u hu S hS_adj
      have hpsi := expandLeaf_psiLI hT huL hS_ne
      change psiLI T' = psiLI T + ((S.card : ℤ) - 2) at hpsi
      exact ⟨T', (expandLeaf_isGoodTree hT huL hS_ne).1, fun _ h => Or.inl h,
        expandLeaf_card_lt T u hu S hS_ne hS_disj hS_adj, by omega⟩
    · push Not at h1
      have hall_le1 : ∀ v ∈ leafFinset T, extDeg G T v ≤ 1 := fun v hv => Nat.lt_succ_iff.mp (h1 v hv)
      -- Priority 2: `∃ u ∈ L(T), w ∉ T, u ~ w, 3 ≤ extDeg G T w`
      by_cases h2 : ∃ u ∈ leafFinset T, ∃ w : V, G.Adj u w ∧ w ∉ T.verts ∧ 3 ≤ extDeg G T w
      · obtain ⟨u, huL, w, huw, hwT, hw3⟩ := h2
        set S1 := G.neighborFinset u \ T.verts.toFinset
        have hwS1 : w ∈ S1 := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u w).mpr huw, fun h => hwT (Set.mem_toFinset.mp h)⟩
        have hS1_card : S1.card = 1 := by
          have h1 := hall_le1 u huL; have hpos := Finset.card_pos.mpr ⟨w, hwS1⟩; change S1.card ≤ 1 at h1; omega
        have hS1_eq : S1 = {w} := Finset.card_eq_one.mp hS1_card |>.elim fun a ha => by
          rw [ha, Finset.mem_singleton] at hwS1; subst hwS1; exact ha
        have hS1_ne : S1.Nonempty := ⟨w, hwS1⟩
        have hu : u ∈ T.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T huL)
        have hS1_adj : ∀ a ∈ S1, G.Adj u a := fun a ha => (G.mem_neighborFinset u a).mp (Finset.mem_sdiff.mp ha).1
        have hS1_disj : ∀ a ∈ S1, a ∉ T.verts := fun a ha haT => (Finset.mem_sdiff.mp ha).2 (Set.mem_toFinset.mpr haT)
        set T1 := addStarSub T u hu S1 hS1_adj
        obtain ⟨hT1, hleaf1, _, _, _⟩ := expandLeaf_isGoodTree hT huL hS1_ne
        change IsGoodTree G T1 at hT1
        change leafFinset T1 = (leafFinset T).erase u ∪ S1 at hleaf1
        have hwL1 : w ∈ leafFinset T1 := by rw [hleaf1]; exact Finset.mem_union_right _ hwS1
        have hw1 : w ∈ T1.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T1 hwL1)
        set S2 := G.neighborFinset w \ T1.verts.toFinset
        have hS2_eq : S2.card = extDeg G T w := by
          have heq := expandLeaf_extDeg_eq T u hu S1 hS1_disj hS1_adj w
          have h0 : (G.neighborFinset w ∩ S1).card = 0 := by
            rw [hS1_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro a ha; obtain ⟨ha1, ha2⟩ := Finset.mem_inter.mp ha
            rw [Finset.mem_singleton] at ha2; subst ha2
            exact G.loopless.irrefl a ((G.mem_neighborFinset a a).mp ha1)
          change S2.card + (G.neighborFinset w ∩ S1).card = extDeg G T w at heq; omega
        have hS2_ge3 : 3 ≤ S2.card := by omega
        have hS2_ne : S2.Nonempty := Finset.card_pos.mp (by omega)
        have hS2_adj : ∀ a ∈ S2, G.Adj w a := fun a ha => (G.mem_neighborFinset w a).mp (Finset.mem_sdiff.mp ha).1
        have hS2_disj : ∀ a ∈ S2, a ∉ T1.verts := fun a ha haT => (Finset.mem_sdiff.mp ha).2 (Set.mem_toFinset.mpr haT)
        set T2 := addStarSub T1 w hw1 S2 hS2_adj
        have hpsi1 := expandLeaf_psiLI hT huL hS1_ne
        have hpsi2 := expandLeaf_psiLI hT1 hwL1 hS2_ne
        change psiLI T1 = psiLI T + ((S1.card : ℤ) - 2) at hpsi1
        change psiLI T2 = psiLI T1 + ((S2.card : ℤ) - 2) at hpsi2
        exact ⟨T2, (expandLeaf_isGoodTree hT1 hwL1 hS2_ne).1, fun _ h => Or.inl (Or.inl h),
          lt_trans (expandLeaf_card_lt T u hu S1 hS1_ne hS1_disj hS1_adj)
            (expandLeaf_card_lt T1 w hw1 S2 hS2_ne hS2_disj hS2_adj), by omega⟩
      · push Not at h2
        -- Priority 3: `u ∈ L(T), w ∉ T, y ∉ T, y ≠ z, u ~ w ~ y, N(y) ∩ T = ∅`
        rcases hmove with ⟨u, huL, hu2⟩ | ⟨u, huL, w, huw, hwT, hw3⟩ | ⟨u, huL, w, y, hwT, hyT, hyz, huw, hwy, hy_noT⟩
        · exact absurd hu2 (not_le.mpr (h1 u huL))
        · exact absurd hw3 (not_le.mpr (h2 u huL w huw hwT))
        · have hw_le2 : extDeg G T w ≤ 2 := Nat.lt_succ_iff.mp (h2 u huL w huw hwT)
          set S1 := G.neighborFinset u \ T.verts.toFinset
          have hwS1 : w ∈ S1 := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u w).mpr huw, fun h => hwT (Set.mem_toFinset.mp h)⟩
          have hS1_card : S1.card = 1 := by
            have h1 := hall_le1 u huL; have hpos := Finset.card_pos.mpr ⟨w, hwS1⟩; change S1.card ≤ 1 at h1; omega
          have hS1_eq : S1 = {w} := Finset.card_eq_one.mp hS1_card |>.elim fun a ha => by
            rw [ha, Finset.mem_singleton] at hwS1; subst hwS1; exact ha
          have hS1_ne : S1.Nonempty := ⟨w, hwS1⟩
          have hu : u ∈ T.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T huL)
          have hS1_adj : ∀ a ∈ S1, G.Adj u a := fun a ha => (G.mem_neighborFinset u a).mp (Finset.mem_sdiff.mp ha).1
          have hS1_disj : ∀ a ∈ S1, a ∉ T.verts := fun a ha haT => (Finset.mem_sdiff.mp ha).2 (Set.mem_toFinset.mpr haT)
          set T1 := addStarSub T u hu S1 hS1_adj
          obtain ⟨hT1, hleaf1, _, _, _⟩ := expandLeaf_isGoodTree hT huL hS1_ne
          change IsGoodTree G T1 at hT1
          change leafFinset T1 = (leafFinset T).erase u ∪ S1 at hleaf1
          have hwL1 : w ∈ leafFinset T1 := by rw [hleaf1]; exact Finset.mem_union_right _ hwS1
          have hw1 : w ∈ T1.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T1 hwL1)
          have hwy_ne : w ≠ y := G.ne_of_adj hwy
          have hyT1 : y ∉ T1.verts := fun h => by
            rcases h with h | h; exact hyT h
            rw [Finset.mem_coe, hS1_eq, Finset.mem_singleton] at h; exact hwy_ne h.symm
          set S2 := G.neighborFinset w \ T1.verts.toFinset
          have hyS2 : y ∈ S2 := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset w y).mpr hwy, fun h => hyT1 (Set.mem_toFinset.mp h)⟩
          have hS2_ne : S2.Nonempty := ⟨y, hyS2⟩
          have hS2_le2 : S2.card ≤ 2 := by
            have heq := expandLeaf_extDeg_eq T u hu S1 hS1_disj hS1_adj w
            change S2.card + (G.neighborFinset w ∩ S1).card = extDeg G T w at heq; omega
          have hS2_adj : ∀ a ∈ S2, G.Adj w a := fun a ha => (G.mem_neighborFinset w a).mp (Finset.mem_sdiff.mp ha).1
          have hS2_disj : ∀ a ∈ S2, a ∉ T1.verts := fun a ha haT => (Finset.mem_sdiff.mp ha).2 (Set.mem_toFinset.mpr haT)
          set T2 := addStarSub T1 w hw1 S2 hS2_adj
          obtain ⟨hT2, hleaf2, _, _, _⟩ := expandLeaf_isGoodTree hT1 hwL1 hS2_ne
          change IsGoodTree G T2 at hT2
          change leafFinset T2 = (leafFinset T1).erase w ∪ S2 at hleaf2
          have hyL2 : y ∈ leafFinset T2 := by rw [hleaf2]; exact Finset.mem_union_right _ hyS2
          have hy2v : y ∈ T2.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T2 hyL2)
          set S3 := G.neighborFinset y \ T2.verts.toFinset
          -- Bound `S3.card`: `N(y) ⊆ {w} ∪ (S2.erase y) ∪ S3` since `N(y) ∩ T = ∅`!
          have hS3_lb : s ≤ S2.card + S3.card := by
            have hT2v : T2.verts.toFinset = T.verts.toFinset ∪ S1 ∪ S2 := by
              have h1 := expandLeaf_verts T u hu S1 hS1_adj
              have h2 := expandLeaf_verts T1 w hw1 S2 hS2_adj
              change T1.verts.toFinset = T.verts.toFinset ∪ S1 at h1
              change T2.verts.toFinset = T1.verts.toFinset ∪ S2 at h2
              rw [h2, h1]
            have hsub : G.neighborFinset y ⊆ insert w ((S2.erase y) ∪ S3) := fun a ha => by
              have hya : G.Adj y a := (G.mem_neighborFinset y a).mp ha
              by_cases haw : a = w
              · exact haw ▸ Finset.mem_insert_self _ _
              · apply Finset.mem_insert_of_mem; rw [Finset.mem_union]
                by_cases haS2 : a ∈ S2
                · exact Or.inl (Finset.mem_erase.mpr ⟨G.ne_of_adj hya.symm, haS2⟩)
                · refine Or.inr (Finset.mem_sdiff.mpr ⟨ha, fun haT2 => ?_⟩)
                  rw [hT2v] at haT2
                  rcases Finset.mem_union.mp haT2 with h12 | h3
                  · rcases Finset.mem_union.mp h12 with hT' | hS1'
                    · exact hy_noT a (Set.mem_toFinset.mp hT') hya
                    · rw [hS1_eq, Finset.mem_singleton] at hS1'; exact haw hS1'
                  · exact haS2 h3
            have hle := (Finset.card_le_card hsub).trans
              ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) 1))
            rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hyS2] at hle
            have hdeg := hrest y hyz
            have hS2_pos : 1 ≤ S2.card := Finset.card_pos.mpr hS2_ne
            omega
          have hS3_pos : 1 ≤ S3.card := by omega
          have hS3_ne : S3.Nonempty := Finset.card_pos.mp hS3_pos
          have hS3_adj : ∀ a ∈ S3, G.Adj y a := fun a ha => (G.mem_neighborFinset y a).mp (Finset.mem_sdiff.mp ha).1
          have hS3_disj : ∀ a ∈ S3, a ∉ T2.verts := fun a ha haT => (Finset.mem_sdiff.mp ha).2 (Set.mem_toFinset.mpr haT)
          set T3 := addStarSub T2 y hy2v S3 hS3_adj
          have hpsi1 := expandLeaf_psiLI hT huL hS1_ne
          have hpsi2 := expandLeaf_psiLI hT1 hwL1 hS2_ne
          have hpsi3 := expandLeaf_psiLI hT2 hyL2 hS3_ne
          change psiLI T1 = psiLI T + ((S1.card : ℤ) - 2) at hpsi1
          change psiLI T2 = psiLI T1 + ((S2.card : ℤ) - 2) at hpsi2
          change psiLI T3 = psiLI T2 + ((S3.card : ℤ) - 2) at hpsi3
          exact ⟨T3, (expandLeaf_isGoodTree hT2 hyL2 hS3_ne).1, fun _ h => Or.inl (Or.inl (Or.inl h)),
            lt_trans (lt_trans (expandLeaf_card_lt T u hu S1 hS1_ne hS1_disj hS1_adj)
              (expandLeaf_card_lt T1 w hw1 S2 hS2_ne hS2_disj hS2_adj))
              (expandLeaf_card_lt T2 y hy2v S3 hS3_ne hS3_disj hS3_adj), by omega⟩
  -- Strong induction on remaining vertices `Fintype.card V - T.verts.toFinset.card`
  have hrun : ∀ k : ℕ, ∀ T : Subgraph G, IsGoodTree G T → T₀.verts ⊆ T.verts →
      psiLI T₀ ≤ psiLI T → Fintype.card V - T.verts.toFinset.card ≤ k →
      ∃ T' : Subgraph G, IsGoodTree G T' ∧ T₀.verts ⊆ T'.verts ∧
        psiLI T₀ ≤ psiLI T' ∧ (leafFinset T').card ≤ 2 * s - 1 ∧
        (∀ v ∈ leafFinset T', extDeg G T' v ≤ 1) ∧
        (∀ x : V, x ∉ T'.verts → x ≠ z → extDeg G T' x ≤ 2) ∧
        (∀ x : V, x ∉ T'.verts → x ≠ z → (leafFinset T').card = 2 * s - 1 → extDeg G T' x ≤ 1) := by
    intro k
    induction k with
    | zero =>
      intro T hT hsub hpsi hk
      have huniv : T.verts.toFinset = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ]; omega)
      refine ⟨T, hT, hsub, hpsi, hleaf_lt T hT.isTree, ?_, ?_, ?_⟩
      · intro v _; rw [extDeg, huniv, Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _), Finset.card_empty]; omega
      · intro x hx _; exact False.elim (hx (Set.mem_toFinset.mp (huniv ▸ Finset.mem_univ x)))
      · intro x hx _ _; exact False.elim (hx (Set.mem_toFinset.mp (huniv ▸ Finset.mem_univ x)))
    | succ k ih =>
      intro T hT hsub hpsi hk
      by_cases hmove : (∃ u ∈ leafFinset T, 2 ≤ extDeg G T u) ∨
        (∃ u ∈ leafFinset T, ∃ w : V, G.Adj u w ∧ w ∉ T.verts ∧ 3 ≤ extDeg G T w) ∨
        (∃ u ∈ leafFinset T, ∃ w y : V, w ∉ T.verts ∧ y ∉ T.verts ∧ y ≠ z ∧
          G.Adj u w ∧ G.Adj w y ∧ (∀ v ∈ T.verts, ¬ G.Adj y v))
      · obtain ⟨T', hT', hsub', hlt, hpsi'⟩ := hstep T hT hsub hmove
        exact ih T' hT' (hsub.trans hsub') (hpsi.trans hpsi') (by omega)
      · push Not at hmove
        obtain ⟨hno1, hno2, hno3⟩ := hmove
        have hall_le1 : ∀ v ∈ leafFinset T, extDeg G T v ≤ 1 := fun v hv => Nat.lt_succ_iff.mp (hno1 v hv)
        -- Every `x ∉ T.verts` with `x ≠ z` MUST be adjacent to some `u ∈ leafFinset T`!
        have hex_leaf_adj : ∀ x : V, x ∉ T.verts → x ≠ z → ∃ u ∈ leafFinset T, G.Adj u x := by
          intro x hxT hxz
          by_contra hno_adj; push Not at hno_adj
          have hx_noT : ∀ v ∈ T.verts, ¬ G.Adj x v := fun v hvT hxv =>
            hno_adj v (mem_leaf_of_adj_out hT hvT hxT hxv.symm) hxv.symm
          obtain ⟨walk⟩ := hConnZ ⟨v_base, hv_base_ne⟩ ⟨x, hxz⟩
          let pZ := walk.toPath
          let p := pZ.val.map (SimpleGraph.Embedding.induce {v : V | v ≠ z}).toHom
          have hp_path : p.IsPath := pZ.property.map Subtype.val_injective
          have hp_nz : ∀ v ∈ p.support, v ≠ z := by
            intro v hv
            rw [SimpleGraph.Walk.support_map, List.mem_map] at hv
            obtain ⟨⟨w, hw⟩, _, rfl⟩ := hv; exact hw
          obtain ⟨u, huT, q, hq_path, hq_out, hq_len⟩ :=
            exists_outside_tail_avoidZ p.length p rfl hp_path hp_nz (hsub hv_base_in) hxT
          cases q with
          | nil => simp at hq_len
          | @cons _ w _ huw rest =>
            have hw_out : w ∉ T.verts := (hq_out w (by simp)).1
            have huL : u ∈ leafFinset T := mem_leaf_of_adj_out hT huT hw_out huw
            obtain ⟨u', hu'L, a, y, haT, hyT, hyz, hu'a, hay, hy_noT⟩ :=
              exists_bridge_to_nonNbr hT rest.length rest rfl
                (fun v hv => hq_out v (by simpa using hv)) ⟨u, huL, huw⟩ hx_noT
            obtain ⟨v, hvT, hyv⟩ := hno3 u' hu'L a y haT hyT hyz hu'a hay
            exact hy_noT v hvT hyv
        refine ⟨T, hT, hsub, hpsi, hleaf_lt T hT.isTree, hall_le1, ?_, ?_⟩
        · intro x hxT hxz
          obtain ⟨u, huL, hux⟩ := hex_leaf_adj x hxT hxz
          exact Nat.lt_succ_iff.mp (hno2 u huL x hux hxT)
        · -- Move 4 kill: if `(leafFinset T).card = 2s - 1` and `2 ≤ extDeg G T x`, expanding `u → x` gives `≥ 2s` leaves!
          intro x hxT hxz hLmax
          by_contra hgt; push Not at hgt
          obtain ⟨u, huL, hux⟩ := hex_leaf_adj x hxT hxz
          set S1 := G.neighborFinset u \ T.verts.toFinset
          have hxS1 : x ∈ S1 := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u x).mpr hux, fun h => hxT (Set.mem_toFinset.mp h)⟩
          have hS1_card : S1.card = 1 := by
            have h1 := hall_le1 u huL; have hpos := Finset.card_pos.mpr ⟨x, hxS1⟩; change S1.card ≤ 1 at h1; omega
          have hS1_eq : S1 = {x} := Finset.card_eq_one.mp hS1_card |>.elim fun a ha => by
            rw [ha, Finset.mem_singleton] at hxS1; subst hxS1; exact ha
          have hS1_ne : S1.Nonempty := ⟨x, hxS1⟩
          have hu : u ∈ T.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T huL)
          have hS1_adj : ∀ a ∈ S1, G.Adj u a := fun a ha => (G.mem_neighborFinset u a).mp (Finset.mem_sdiff.mp ha).1
          have hS1_disj : ∀ a ∈ S1, a ∉ T.verts := fun a ha haT => (Finset.mem_sdiff.mp ha).2 (Set.mem_toFinset.mpr haT)
          set T1 := addStarSub T u hu S1 hS1_adj
          obtain ⟨hT1, hleaf1, _, _, hdisj1⟩ := expandLeaf_isGoodTree hT huL hS1_ne
          change IsGoodTree G T1 at hT1
          change leafFinset T1 = (leafFinset T).erase u ∪ S1 at hleaf1
          have hxL1 : x ∈ leafFinset T1 := by rw [hleaf1]; exact Finset.mem_union_right _ hxS1
          have hx1 : x ∈ T1.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T1 hxL1)
          set S2 := G.neighborFinset x \ T1.verts.toFinset
          have hS2_eq : S2.card = extDeg G T x := by
            have heq := expandLeaf_extDeg_eq T u hu S1 hS1_disj hS1_adj x
            have h0 : (G.neighborFinset x ∩ S1).card = 0 := by
              rw [hS1_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro a ha; obtain ⟨ha1, ha2⟩ := Finset.mem_inter.mp ha
              rw [Finset.mem_singleton] at ha2; subst ha2
              exact G.loopless.irrefl a ((G.mem_neighborFinset a a).mp ha1)
            change S2.card + (G.neighborFinset x ∩ S1).card = extDeg G T x at heq; omega
          have hS2_ge2 : 2 ≤ S2.card := by omega
          have hS2_ne : S2.Nonempty := Finset.card_pos.mp (by omega)
          have hS2_adj : ∀ a ∈ S2, G.Adj x a := fun a ha => (G.mem_neighborFinset x a).mp (Finset.mem_sdiff.mp ha).1
          set T2 := addStarSub T1 x hx1 S2 hS2_adj
          obtain ⟨hT2, hleaf2, _, _, hdisj2⟩ := expandLeaf_isGoodTree hT1 hxL1 hS2_ne
          change IsGoodTree G T2 at hT2
          change leafFinset T2 = (leafFinset T1).erase x ∪ S2 at hleaf2
          have hL1_card : (leafFinset T1).card = 2 * s - 1 := by
            rw [hleaf1, Finset.card_union_of_disjoint hdisj1, Finset.card_erase_of_mem huL, hS1_card]; omega
          have hL2_card : (leafFinset T2).card = (leafFinset T1).card - 1 + S2.card := by
            rw [hleaf2, Finset.card_union_of_disjoint hdisj2, Finset.card_erase_of_mem hxL1]
          have hL2_le := hleaf_lt T2 hT2.isTree
          omega
  exact hrun (Fintype.card V) T₀ hT₀ (Set.Subset.refl _) (le_refl _) (Nat.sub_le _ _)

/-- Helper: in any terminal tree `T` with `∀ v ∈ L(T), extDeg G T v ≤ 1`,
    `∑ x ∈ U', (G.neighborFinset x ∩ leafFinset T).card ≤ (leafFinset T).card` for any `U' ⊆ univ \ T.verts`. -/
private lemma sum_nbr_in_leaves_le_card {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Subgraph G} (hall_le1 : ∀ v ∈ leafFinset T, extDeg G T v ≤ 1)
    (U' : Finset V) (hU'_out : ∀ x ∈ U', x ∉ T.verts) :
    ∑ x ∈ U', (G.neighborFinset x ∩ leafFinset T).card ≤ (leafFinset T).card := by
  have h1 : ∀ x, (G.neighborFinset x ∩ leafFinset T).card = ∑ v ∈ leafFinset T, if G.Adj v x then 1 else 0 := by
    intro x; rw [Finset.sum_boole, Nat.cast_id]
    congr 1; ext v; simp [SimpleGraph.mem_neighborFinset, adj_comm, and_comm]
  simp_rw [h1]
  rw [Finset.sum_comm]
  calc ∑ v ∈ leafFinset T, ∑ x ∈ U', (if G.Adj v x then 1 else 0)
      ≤ ∑ v ∈ leafFinset T, extDeg G T v := Finset.sum_le_sum fun v _ => by
        rw [Finset.sum_boole, Nat.cast_id]
        apply Finset.card_le_card; intro x hx
        obtain ⟨hxU, hvx⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v x).mpr hvx, fun h => hU'_out x hxU (Set.mem_toFinset.mp h)⟩
    _ ≤ ∑ _v ∈ leafFinset T, 1 := Finset.sum_le_sum fun v hv => hall_le1 v hv
    _ = (leafFinset T).card := by simp

/-- Helper: for `x ∉ T.verts` in a good tree `T`, `G.degree x ≤ |N(x) ∩ L(T)| + extDeg G T x`. -/
private lemma deg_le_nbr_leaves_add_extDeg {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Subgraph G} (hT : IsGoodTree G T) {x : V} (hxT : x ∉ T.verts) :
    G.degree x ≤ (G.neighborFinset x ∩ leafFinset T).card + extDeg G T x := by
  have hsub : G.neighborFinset x ⊆ (G.neighborFinset x ∩ leafFinset T) ∪ (G.neighborFinset x \ T.verts.toFinset) := by
    intro v hv
    rw [Finset.mem_union]
    by_cases hvT : v ∈ T.verts
    · exact Or.inl (Finset.mem_inter.mpr ⟨hv, mem_leaf_of_adj_out hT hvT hxT ((G.mem_neighborFinset x v).mp hv).symm⟩)
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨hv, fun h => hvT (Set.mem_toFinset.mp h)⟩)
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rwa [G.card_neighborFinset_eq_degree] at hle

/-! ### Section 2: Universal Two-Round Theorem (`s ≥ 5, n ≥ 3s + 1`) & Unconditional `s = 5` -/

/-- **Universal Two-Round `|L| - |I|` Theorem (`s ≥ 5, n ≥ 3s + 1`)** (0 sorry):
    For EVERY `s ≥ 5`, every connected graph `G` on `n ≥ 3s + 1` vertices with `(G - z).Connected`
    and `∀ v ≠ z, s ≤ G.degree v`, we have `(2 * s : ℝ) ≤ Ls G`. -/
theorem delZ_ls_ge_two_s_of_ge_3s_add_1 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {s : ℕ} (hs5 : 5 ≤ s) (z : V)
    (hConnZ : (G.induce {v : V | v ≠ z}).Connected)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hcard : 3 * s + 1 ≤ Fintype.card V) :
    (2 * s : ℝ) ≤ Ls G := by
  by_contra hlt; push Not at hlt
  -- === ROUND 1: Star `T₀` centered at `v₀ ~ z` (`z ∈ T₀.verts`, `psiLI T₀ ≥ s - 1`) ===
  obtain ⟨y0, hy0z⟩ := exists_ne z
  obtain ⟨p0⟩ := hG z y0
  have hex_v0 : ∃ v₀ : V, G.Adj v₀ z := by
    cases p0 with
    | nil => exact absurd rfl hy0z
    | @cons _ w _ hadj _ => exact ⟨w, hadj.symm⟩
  obtain ⟨v₀, hv₀z⟩ := hex_v0
  have hv₀_ne : v₀ ≠ z := fun h => G.loopless.irrefl z (h ▸ hv₀z)
  obtain ⟨T₀, hT₀, ⟨hv₀_in, hN₀_in⟩, hI₀, hL₀, _⟩ :=
    initStar_isGoodTree (G := G) (v₀ := v₀) (by have := hrest v₀ hv₀_ne; omega)
      (al := 0) (b1 := 0) (b2 := 0) (b3 := 0) (le_refl _) (le_refl _) (le_refl _)
  have hpsi₀ : (s : ℤ) - 1 ≤ psiLI T₀ := by
    unfold psiLI; have := hrest v₀ hv₀_ne; omega
  obtain ⟨T, hT, hsub, hpsiT, hL_le, hall_le1, hext_le2, hext_le1_max⟩ :=
    psiLI_greedy_terminal G hG hs5 z hConnZ hrest hlt T₀ hT₀ v₀ hv₀_in hv₀_ne
  have hzT : z ∈ T.verts := hsub (hN₀_in z hv₀z)
  set U := Finset.univ \ T.verts.toFinset
  have hU_out : ∀ x ∈ U, x ∉ T.verts := fun x hx hxT => (Finset.mem_sdiff.mp hx).2 (Set.mem_toFinset.mpr hxT)
  have hU_nez : ∀ x ∈ U, x ≠ z := fun x hx hxz => hU_out x hx (hxz ▸ hzT)
  have hU_add : U.card + T.verts.toFinset.card = Fintype.card V := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T.verts.toFinset)
    simpa [U] using this
  have hIL : (intFinset T).card + (leafFinset T).card = T.verts.toFinset.card := card_int_add_leaf T
  have hV_le : T.verts.toFinset.card + (s - 1) ≤ 2 * (leafFinset T).card := by
    have hpsi_ge : (s : ℤ) - 1 ≤ psiLI T := hpsi₀.trans hpsiT
    unfold psiLI at hpsi_ge; omega
  have hsum_U := sum_nbr_in_leaves_le_card hall_le1 U hU_out
  -- Case 1a: `(leafFinset T).card ≤ 2s - 2` ⇒ `U.card ≥ 4` ⇒ `4(s - 2) ≤ 2s - 2`, impossible for `s ≥ 5`!
  have hL_eq : (leafFinset T).card = 2 * s - 1 := by
    by_contra hne
    have hL_le2 : (leafFinset T).card ≤ 2 * s - 2 := by omega
    have hU_ge4 : 4 ≤ U.card := by omega
    have hlb : U.card * (s - 2) ≤ ∑ x ∈ U, (G.neighborFinset x ∩ leafFinset T).card := by
      calc U.card * (s - 2) = ∑ _x ∈ U, (s - 2) := by simp
        _ ≤ ∑ x ∈ U, (G.neighborFinset x ∩ leafFinset T).card := Finset.sum_le_sum fun x hx => by
          have h1 := deg_le_nbr_leaves_add_extDeg hT (hU_out x hx)
          have h2 := hrest x (hU_nez x hx)
          have h3 := hext_le2 x (hU_out x hx) (hU_nez x hx)
          omega
    have h4 : 4 * (s - 2) ≤ U.card * (s - 2) := Nat.mul_le_mul_right (s - 2) hU_ge4
    omega
  -- Case 1b: `(leafFinset T).card = 2s - 1` ⇒ `U.card = 2`, `U = {w1, w2}`, `w1 ~ w2`, `N(w1) ∩ N(w2) = ∅`!
  have hU_ge2 : 2 ≤ U.card := by omega
  have hlb_max : U.card * (s - 1) ≤ ∑ x ∈ U, (G.neighborFinset x ∩ leafFinset T).card := by
    calc U.card * (s - 1) = ∑ _x ∈ U, (s - 1) := by simp
      _ ≤ ∑ x ∈ U, (G.neighborFinset x ∩ leafFinset T).card := Finset.sum_le_sum fun x hx => by
        have h1 := deg_le_nbr_leaves_add_extDeg hT (hU_out x hx)
        have h2 := hrest x (hU_nez x hx)
        have h3 := hext_le1_max x (hU_out x hx) (hU_nez x hx) hL_eq
        omega
  have hU_eq2 : U.card = 2 := by
    by_contra hne
    have hge3 : 3 ≤ U.card := by omega
    have h3 : 3 * (s - 1) ≤ U.card * (s - 1) := Nat.mul_le_mul_right (s - 1) hge3
    omega
  obtain ⟨w1, w2, hw12, hUeq⟩ := Finset.card_eq_two.mp hU_eq2
  have hw1U : w1 ∈ U := by rw [hUeq]; simp
  have hw2U : w2 ∈ U := by rw [hUeq]; simp
  have hw1T : w1 ∉ T.verts := hU_out w1 hw1U
  have hw2T : w2 ∉ T.verts := hU_out w2 hw2U
  have hw1z : w1 ≠ z := hU_nez w1 hw1U
  have hw2z : w2 ≠ z := hU_nez w2 hw2U
  have hw1w2 : G.Adj w1 w2 := by
    by_contra hnot
    have hext0 : ∀ x ∈ U, extDeg G T x = 0 := fun x hx => by
      unfold extDeg; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro a ha
      have haU : a ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, (Finset.mem_sdiff.mp ha).2⟩
      have hxa : G.Adj x a := (G.mem_neighborFinset x a).mp (Finset.mem_sdiff.mp ha).1
      rw [hUeq, Finset.mem_insert, Finset.mem_singleton] at hx haU
      rcases hx with rfl | rfl <;> rcases haU with rfl | rfl
      · exact G.loopless.irrefl _ hxa
      · exact hnot hxa
      · exact hnot hxa.symm
      · exact G.loopless.irrefl _ hxa
    have h1 := deg_le_nbr_leaves_add_extDeg hT hw1T
    have h2 := deg_le_nbr_leaves_add_extDeg hT hw2T
    have hd1 := hrest w1 hw1z; have hd2 := hrest w2 hw2z
    have h01 := hext0 w1 hw1U; have h02 := hext0 w2 hw2U
    rw [hUeq, Finset.sum_pair hw12] at hsum_U
    omega
  -- Prove `N(w1) ∩ N(w2) = ∅`:
  have hdisj_N : Disjoint (G.neighborFinset w1) (G.neighborFinset w2) := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    have h1 : G.Adj w1 v := (G.mem_neighborFinset w1 v).mp hv1
    have h2 : G.Adj w2 v := (G.mem_neighborFinset w2 v).mp hv2
    by_cases hvT : v ∈ T.verts
    · have hvL : v ∈ leafFinset T := mem_leaf_of_adj_out hT hvT hw1T h1.symm
      have hw1_in : w1 ∈ G.neighborFinset v \ T.verts.toFinset :=
        Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v w1).mpr h1.symm, fun h => hw1T (Set.mem_toFinset.mp h)⟩
      have hw2_in : w2 ∈ G.neighborFinset v \ T.verts.toFinset :=
        Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v w2).mpr h2.symm, fun h => hw2T (Set.mem_toFinset.mp h)⟩
      have hge2 : 1 < extDeg G T v := Finset.one_lt_card.mpr ⟨w1, hw1_in, w2, hw2_in, hw12⟩
      have hle1 := hall_le1 v hvL; omega
    · have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h => hvT (Set.mem_toFinset.mp h)⟩
      rw [hUeq, Finset.mem_insert, Finset.mem_singleton] at hvU
      rcases hvU with rfl | rfl
      · exact G.loopless.irrefl _ h1
      · exact G.loopless.irrefl _ h2
  -- === ROUND 2: Double star `T0'` on `w1 ~ w2` (`psiLI T0' ≥ 2s - 4`) ===
  obtain ⟨T1', hT1', ⟨hw1_in1, hN1_in⟩, hI1', hL1', _⟩ :=
    initStar_isGoodTree (G := G) (v₀ := w1) (by have := hrest w1 hw1z; omega)
      (al := 0) (b1 := 0) (b2 := 0) (b3 := 0) (le_refl _) (le_refl _) (le_refl _)
  have hV1 : T1'.verts.toFinset = insert w1 (G.neighborFinset w1) := by
    have hsub1 : insert w1 (G.neighborFinset w1) ⊆ T1'.verts.toFinset := by
      intro x hx; rw [Set.mem_toFinset]
      rcases Finset.mem_insert.mp hx with rfl | hxN
      · exact hw1_in1
      · exact hN1_in x ((G.mem_neighborFinset w1 x).mp hxN)
    have hc : (insert w1 (G.neighborFinset w1)).card = T1'.verts.toFinset.card := by
      have hIL1 := card_int_add_leaf T1'
      rw [Finset.card_insert_of_notMem (fun h => G.loopless.irrefl w1 ((G.mem_neighborFinset w1 w1).mp h)),
          G.card_neighborFinset_eq_degree]; omega
    exact (Finset.eq_of_subset_of_card_le hsub1 (by omega)).symm
  have hw2_in1 : w2 ∈ T1'.verts := hN1_in w2 hw1w2
  set S2' := G.neighborFinset w2 \ T1'.verts.toFinset
  have hS2'_eq : S2' = (G.neighborFinset w2).erase w1 := by
    ext x; simp only [S2', Finset.mem_sdiff, Finset.mem_erase, hV1, Finset.mem_insert, not_or]
    constructor
    · rintro ⟨hx2, hxw1, _⟩; exact ⟨hxw1, hx2⟩
    · rintro ⟨hxw1, hx2⟩; exact ⟨hx2, hxw1, Finset.disjoint_right.mp hdisj_N hx2⟩
  have hS2'_card : S2'.card = G.degree w2 - 1 := by
    rw [hS2'_eq, Finset.card_erase_of_mem ((G.mem_neighborFinset w2 w1).mpr hw1w2.symm),
        G.card_neighborFinset_eq_degree]
  have hS2'_ge : s - 1 ≤ S2'.card := by have := hrest w2 hw2z; omega
  have hS2'_ne : S2'.Nonempty := Finset.card_pos.mp (by omega)
  have ⟨y2, hy2S⟩ := hS2'_ne
  have hy2T1' : y2 ∉ T1'.verts := fun h => (Finset.mem_sdiff.mp hy2S).2 (Set.mem_toFinset.mpr h)
  have hw2y2 : G.Adj w2 y2 := (G.mem_neighborFinset w2 y2).mp (Finset.mem_sdiff.mp hy2S).1
  have hw2L1' : w2 ∈ leafFinset T1' := mem_leaf_of_adj_out hT1' hw2_in1 hy2T1' hw2y2
  have hS2'_adj : ∀ a ∈ S2', G.Adj w2 a := fun a ha => (G.mem_neighborFinset w2 a).mp (Finset.mem_sdiff.mp ha).1
  set T0' := addStarSub T1' w2 hw2_in1 S2' hS2'_adj
  have hT0' : IsGoodTree G T0' := (expandLeaf_isGoodTree hT1' hw2L1' hS2'_ne).1
  have hw1_in0' : w1 ∈ T0'.verts := Or.inl hw1_in1
  have hpsi0' : (2 * (s : ℤ) - 4) ≤ psiLI T0' := by
    have hstep := expandLeaf_psiLI hT1' hw2L1' hS2'_ne
    change psiLI T0' = psiLI T1' + ((S2'.card : ℤ) - 2) at hstep
    have hpsi1' : (s : ℤ) - 1 ≤ psiLI T1' := by
      unfold psiLI; have := hrest w1 hw1z; omega
    omega
  obtain ⟨T', hT', _, hpsiT', hL'_le, hall'_le1, hext'_le2, hext'_le1_max⟩ :=
    psiLI_greedy_terminal G hG hs5 z hConnZ hrest hlt T0' hT0' w1 hw1_in0' hw1z
  set U' := (Finset.univ \ T'.verts.toFinset).erase z
  have hU'_out : ∀ x ∈ U', x ∉ T'.verts := fun x hx hxT =>
    (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx)).2 (Set.mem_toFinset.mpr hxT)
  have hU'_nez : ∀ x ∈ U', x ≠ z := fun x hx => (Finset.mem_erase.mp hx).1
  have hU'_card : Fintype.card V - T'.verts.toFinset.card - 1 ≤ U'.card := by
    have hadd : (Finset.univ \ T'.verts.toFinset).card + T'.verts.toFinset.card = Fintype.card V := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T'.verts.toFinset)
      simpa using this
    have her : (Finset.univ \ T'.verts.toFinset).card - 1 ≤ U'.card := Finset.pred_card_le_card_erase
    omega
  have hIL' : (intFinset T').card + (leafFinset T').card = T'.verts.toFinset.card := card_int_add_leaf T'
  have hV'_le : T'.verts.toFinset.card + (2 * s - 4) ≤ 2 * (leafFinset T').card := by
    have hpsi_ge : 2 * (s : ℤ) - 4 ≤ psiLI T' := hpsi0'.trans hpsiT'
    unfold psiLI at hpsi_ge; omega
  have hsum_U' := sum_nbr_in_leaves_le_card hall'_le1 U' hU'_out
  by_cases hL'max : (leafFinset T').card = 2 * s - 1
  · -- `|L(T')| = 2s - 1` ⇒ `|U'| ≥ s - 2 ≥ 3`, each has `≥ s - 1` neighbors ⇒ `(s - 2)(s - 1) ≤ 2s - 1`, impossible for `s ≥ 5`!
    have hU'_ge : s - 2 ≤ U'.card := by omega
    have hlb : U'.card * (s - 1) ≤ ∑ x ∈ U', (G.neighborFinset x ∩ leafFinset T').card := by
      calc U'.card * (s - 1) = ∑ _x ∈ U', (s - 1) := by simp
        _ ≤ ∑ x ∈ U', (G.neighborFinset x ∩ leafFinset T').card := Finset.sum_le_sum fun x hx => by
          have h1 := deg_le_nbr_leaves_add_extDeg hT' (hU'_out x hx)
          have h2 := hrest x (hU'_nez x hx)
          have h3 := hext'_le1_max x (hU'_out x hx) (hU'_nez x hx) hL'max
          omega
    have hmul : (s - 2) * (s - 1) ≤ U'.card * (s - 1) := Nat.mul_le_mul_right (s - 1) hU'_ge
    have hge3 : 3 * (s - 1) ≤ (s - 2) * (s - 1) := Nat.mul_le_mul_right (s - 1) (by omega)
    omega
  · -- `|L(T')| ≤ 2s - 2` ⇒ `|U'| ≥ s ≥ 5`, each has `≥ s - 2` neighbors ⇒ `s(s - 2) ≤ 2s - 2`, impossible for `s ≥ 5`!
    have hL'_le2 : (leafFinset T').card ≤ 2 * s - 2 := by omega
    have hU'_ge : s ≤ U'.card := by omega
    have hlb : U'.card * (s - 2) ≤ ∑ x ∈ U', (G.neighborFinset x ∩ leafFinset T').card := by
      calc U'.card * (s - 2) = ∑ _x ∈ U', (s - 2) := by simp
        _ ≤ ∑ x ∈ U', (G.neighborFinset x ∩ leafFinset T').card := Finset.sum_le_sum fun x hx => by
          have h1 := deg_le_nbr_leaves_add_extDeg hT' (hU'_out x hx)
          have h2 := hrest x (hU'_nez x hx)
          have h3 := hext'_le2 x (hU'_out x hx) (hU'_nez x hx)
          omega
    have hmul : s * (s - 2) ≤ U'.card * (s - 2) := Nat.mul_le_mul_right (s - 2) hU'_ge
    have hge5 : 5 * (s - 2) ≤ s * (s - 2) := Nat.mul_le_mul_right (s - 2) hs5
    omega

/-- **Unconditional WOWII #190 for `secondSmallestDegree G = 5`** (0 sorry, ZERO residual!!). -/
theorem conjecture190_s5_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs5 : secondSmallestDegree G = 5)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) :
    IsTraceable G := by
  exact conjecture190_s5_r39 G hConn hs5 hG (fun h => by
    rcases h with ⟨z, _, hrest, htough, h1617⟩
    have hcard : 16 ≤ Fintype.card V := by omega
    have hcard' : 3 ≤ Fintype.card ({v : V | v ≠ z} : Set V) := by
      have hcard_eq : Fintype.card ({v : V | v ≠ z} : Set V) = Fintype.card V - 1 := by
        rw [Fintype.card_of_subtype (Finset.univ.erase z) (fun x => by simp),
            Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
      omega
    have hConnZ : (G.induce {v : V | v ≠ z}).Connected :=
      connected_of_isOneTough (G.induce {v : V | v ≠ z}) htough hcard'
    have h10 : (10 : ℝ) ≤ Ls G := by
      have h := delZ_ls_ge_two_s_of_ge_3s_add_1 G hConn (s := 5) (by omega) z hConnZ hrest (by omega)
      norm_num at h; exact h
    have hG5 : (Ls G + 1) / 2 ≤ (5 : ℝ) := by simpa [hs5] using hG
    linarith)

#print axioms WOWII190.connected_of_isOneTough
#print axioms WOWII190.delZ_ls_ge_two_s_of_ge_3s_add_1
#print axioms WOWII190.conjecture190_s5_uncond

end WOWII190
