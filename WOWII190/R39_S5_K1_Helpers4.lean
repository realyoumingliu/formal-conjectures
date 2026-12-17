import WOWII190.R39_S5_K1_Helpers3

set_option maxHeartbeats 2000000

/-!
# `R39_S5_K1_Helpers4.lean` — Pure-Theory 7/9-Vertex Cycle, Dirac HP, and CDS Helpers (`s = 5, k = 1`)

Provides:
1. `seven_posa_cycle_s5`: 7-vertex graph with `δ ≥ 3` and `≤ 3` vertices of degree 3 is Hamiltonian.
2. `nine_dirac_hampath_u_s5`: 9-vertex graph with `δ ≥ 4` and `deg ≥ 5` outside `Ub` (`Ub ≠ ∅`) has a
   Hamiltonian path starting in `Ub`.
3. `conn_dom_deg3_le9_s5`: 9-vertex connected graph with `δ ≥ 3`, `deg w0 = 3` gives `D ⊆ C`, `w0 ∈ D`,
   `D.card + R3.card ≤ 4`.
4. `nine_cds_from_hub_s5`: 9-vertex CDS from hub `R` (`δ ≥ 4`, `|Z'| ≤ 4`, `≥ 5` outside `R ∪ Z'`)
   giving `D.card ≤ 5`, `Z' = ∅ → D.card ≤ 4`, and `(Z'.Nonempty ∧ D.card = 5 → (D ∩ Z').Nonempty)`.

0 `sorry`, 0 custom axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma induce_deg_eq_inter_h4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (v : (C : Set V)) :
    (G.induce (C : Set V)).degree v = (G.neighborFinset v.1 ∩ C).card := by
  let H := G.induce (C : Set V)
  rw [← H.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
  · intro w hw; exact mem_inter.mpr ⟨(G.mem_neighborFinset v.1 w.1).mpr ((H.mem_neighborFinset v w).mp hw), w.2⟩
  · intro w1 _ w2 _ h; exact Subtype.ext h
  · intro w hw
    exact ⟨⟨w, (mem_inter.mp hw).2⟩, (H.mem_neighborFinset v ⟨w, (mem_inter.mp hw).2⟩).mpr
      ((G.mem_neighborFinset v.1 w).mp (mem_inter.mp hw).1), rfl⟩

private lemma cyc_of_path_deg_sum {W : Type*} [Fintype W] [DecidableEq W]
    {k : ℕ} (hk1 : 2 ≤ k) (H : SimpleGraph W) [DecidableRel H.Adj]
    (Q : PathVec H k)
    (hr0 : ∀ t : W, H.Adj (Q.f 0) t → t ∈ Set.range Q.f)
    (hrk : ∀ t : W, H.Adj (Q.f (Fin.last k)) t → t ∈ Set.range Q.f)
    (hsum : k + 1 ≤ H.degree (Q.f 0) + H.degree (Q.f (Fin.last k))) :
    Nonempty (CycleVec H (k + 1)) := by
  have hcyc_of_ends :
      (H.Adj (Q.f 0) (Q.f (Fin.last k)) ∨
        ∃ i : Fin k, H.Adj (Q.f 0) (Q.f i.succ) ∧ H.Adj (Q.f i.castSucc) (Q.f (Fin.last k))) →
      Nonempty (CycleVec H (k + 1)) := by
    rintro (h0k | ⟨i, h0i, hik⟩)
    · exact ⟨⟨by omega, Q.f, Q.inj, fun t => by
        by_cases htk : t.1 < k
        · have hmod : (t.1 + 1) % (k + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
          have := Q.adj ⟨t.1, htk⟩
          convert this using 2 <;> exact Fin.ext (by simp [hmod])
        · have htk_eq : t.1 = k := by omega
          have hmod : (t.1 + 1) % (k + 1) = 0 := by rw [htk_eq, Nat.mod_self]
          convert h0k.symm using 2 <;> (apply Fin.ext; simp [Fin.last, htk_eq])⟩⟩
    · let c : Fin (k + 1) → W := fun t =>
        if ht : t.1 ≤ i.1 then Q.f ⟨i.1 - t.1, by omega⟩ else Q.f t
      have hcinj : Function.Injective c := fun a b hab => by
        dsimp only [c] at hab; split_ifs at hab with ha hb hb
        · have := congrArg Fin.val (Q.inj hab); dsimp at this; exact Fin.ext (by omega)
        · have := congrArg Fin.val (Q.inj hab); dsimp at this; omega
        · have := congrArg Fin.val (Q.inj hab); dsimp at this; omega
        · exact Q.inj hab
      have hcadj : ∀ t : Fin (k + 1), H.Adj (c t) (c ⟨(t.1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩) := fun t => by
        by_cases ht : t.1 < i.1
        · have hmod : (t.1 + 1) % (k + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
          dsimp only [c]; rw [dif_pos (by omega), dif_pos (by rw [hmod]; omega)]
          have := Q.adj ⟨i.1 - (t.1 + 1), by omega⟩
          convert this.symm using 2 <;> (apply Fin.ext; simp [hmod] <;> omega)
        · by_cases hti : t.1 = i.1
          · have hmod : (t.1 + 1) % (k + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
            dsimp only [c]; rw [dif_pos (by omega), dif_neg (by rw [hmod]; omega)]
            have hz : (⟨i.1 - t.1, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by simp; omega)
            have hs : (⟨(t.1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = i.succ := Fin.ext (by simp [hti])
            rw [hz, hs]; exact h0i
          · by_cases htk : t.1 < k
            · have hmod : (t.1 + 1) % (k + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
              dsimp only [c]; rw [dif_neg (by omega), dif_neg (by rw [hmod]; omega)]
              have := Q.adj ⟨t.1, htk⟩
              convert this using 2 <;> exact Fin.ext (by simp [hmod])
            · have htk_eq : t.1 = k := by omega
              have hmod : (t.1 + 1) % (k + 1) = 0 := by rw [htk_eq, Nat.mod_self]
              dsimp only [c]; rw [dif_neg (by omega), dif_pos (by rw [hmod]; omega)]
              convert hik.symm using 2 <;> (apply Fin.ext; simp [Fin.last, htk_eq])
      exact ⟨⟨by omega, c, hcinj, hcadj⟩⟩
  by_cases h0k : H.Adj (Q.f 0) (Q.f (Fin.last k))
  · exact hcyc_of_ends (Or.inl h0k)
  · let A0 := Finset.univ.filter (fun i : Fin k => H.Adj (Q.f 0) (Q.f i.succ))
    let Ak := Finset.univ.filter (fun i : Fin k => H.Adj (Q.f i.castSucc) (Q.f (Fin.last k)))
    have hA0 : H.degree (Q.f 0) ≤ A0.card := by
      have hsub : H.neighborFinset (Q.f 0) ⊆ A0.image (fun i : Fin k => Q.f i.succ) := fun w hw => by
        have hadj := (H.mem_neighborFinset (Q.f 0) w).mp hw
        obtain ⟨j, hj⟩ := hr0 w hadj
        have hj0 : j.1 ≠ 0 := fun h => H.irrefl (by rw [← hj, show j = 0 from Fin.ext h] at hadj; exact hadj)
        let i : Fin k := ⟨j.1 - 1, by omega⟩
        have his : i.succ = j := Fin.ext (by simp [i]; omega)
        exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, his ▸ hj ▸ hadj⟩, his ▸ hj⟩
      rw [← H.card_neighborFinset_eq_degree]
      exact (card_le_card hsub).trans card_image_le
    have hAk : H.degree (Q.f (Fin.last k)) ≤ Ak.card := by
      have hsub : H.neighborFinset (Q.f (Fin.last k)) ⊆ Ak.image (fun i : Fin k => Q.f i.castSucc) := fun w hw => by
        have hadj := (H.mem_neighborFinset (Q.f (Fin.last k)) w).mp hw
        obtain ⟨j, hj⟩ := hrk w hadj
        have hjk : j.1 ≠ k := fun h => H.irrefl (by
          rw [← hj, show j = Fin.last k from Fin.ext (by simp [Fin.last, h])] at hadj; exact hadj)
        let i : Fin k := ⟨j.1, by omega⟩
        have hic : i.castSucc = j := Fin.ext rfl
        exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, (hic ▸ hj ▸ hadj).symm⟩, hic ▸ hj⟩
      rw [← H.card_neighborFinset_eq_degree]
      exact (card_le_card hsub).trans card_image_le
    by_cases hdisj : Disjoint A0 Ak
    · have hle := card_le_card (union_subset (subset_univ A0) (subset_univ Ak))
      rw [card_union_of_disjoint hdisj, card_univ, Fintype.card_fin] at hle
      omega
    · rw [Finset.not_disjoint_iff] at hdisj
      obtain ⟨i, hi0, hik⟩ := hdisj
      exact hcyc_of_ends (Or.inr ⟨i, (mem_filter.mp hi0).2, (mem_filter.mp hik).2⟩)

/-- **Helper 1**: Every 7-vertex graph with `δ ≥ 3` and at most 3 vertices of degree 3 is Hamiltonian. -/
lemma seven_posa_cycle_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC7 : C.card = 7)
    (hdegC : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (hdeg3_le3 : (C.filter (fun v => (G.neighborFinset v ∩ C).card = 3)).card ≤ 3) :
    Nonempty (CycleVec (G.induce (C : Set V)) 7) := by
  classical
  let H := G.induce (C : Set V)
  have hcardC : Fintype.card (C : Set V) = 7 := (Fintype.card_coe C).trans hC7
  rcases seven_hampath_from_deg3_s5 G C hC7 hdegC (le_trans hdeg3_le3 (by omega)) with hcyc | ⟨P, hP0_3⟩
  · exact hcyc
  · by_contra hnocyc
    have hrange_all : ∀ Q : PathVec H 6, ∀ w : (C : Set V), w ∈ Set.range Q.f := fun Q w => by
      have himg : (Finset.univ.image Q.f).card = 7 := by
        rw [card_image_of_injective _ Q.inj, card_univ, Fintype.card_fin]
      have heq : Finset.univ.image Q.f = Finset.univ :=
        eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hcardC, himg])
      have hw : w ∈ Finset.univ.image Q.f := heq ▸ mem_univ w
      obtain ⟨i, _, hi⟩ := mem_image.mp hw
      exact ⟨i, hi⟩
    have hQ_deg3 : ∀ Q : PathVec H 6, 3 ≤ H.degree (Q.f 0) ∧ 3 ≤ H.degree (Q.f (Fin.last 6)) ∧
        H.degree (Q.f 0) + H.degree (Q.f (Fin.last 6)) ≤ 6 := fun Q => by
      have h1 : 3 ≤ H.degree (Q.f 0) := by rw [induce_deg_eq_inter_h4]; exact hdegC (Q.f 0).1 (Q.f 0).2
      have h2 : 3 ≤ H.degree (Q.f (Fin.last 6)) := by
        rw [induce_deg_eq_inter_h4]; exact hdegC (Q.f (Fin.last 6)).1 (Q.f (Fin.last 6)).2
      have hle : H.degree (Q.f 0) + H.degree (Q.f (Fin.last 6)) ≤ 6 := by
        by_contra h7
        exact hnocyc (cyc_of_path_deg_sum (by omega) H Q (fun t _ => hrange_all Q t)
          (fun t _ => hrange_all Q t) (by omega))
      exact ⟨h1, h2, hle⟩
    have hP_d6 : H.degree (P.f (Fin.last 6)) = 3 := by
      have := hQ_deg3 P; omega
    have h06_n : ¬ H.Adj (P.f 0) (P.f (Fin.last 6)) := fun h06 =>
      hnocyc (cyc_of_path_deg_sum (by omega) H P (fun t _ => hrange_all P t)
        (fun t _ => hrange_all P t) (by
          -- Actually use `hcyc_of_ends` indirectly: wait `hsum` isn't needed if `0 ~ 6`, construct directly!
          exfalso
          exact hnocyc ⟨⟨by omega, P.f, P.inj, fun t => by
            by_cases htk : t.1 < 6
            · have hmod : (t.1 + 1) % 7 = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
              have := P.adj ⟨t.1, htk⟩
              convert this using 2 <;> exact Fin.ext (by simp [hmod])
            · have htk_eq : t.1 = 6 := by omega
              have hmod : (t.1 + 1) % 7 = 0 := by rw [htk_eq]
              convert h06.symm using 2 <;> (apply Fin.ext; simp [Fin.last, htk_eq])⟩⟩))
    let S := (Finset.univ.filter (fun i : Fin 6 => 1 ≤ i.1 ∧ H.Adj (P.f 0) (P.f i.succ)))
    have hS_ge2 : 2 ≤ S.card := by
      have hsub : H.neighborFinset (P.f 0) ⊆ insert (P.f 1) (S.image (fun i : Fin 6 => P.f i.succ)) := fun w hw => by
        have hadj := (H.mem_neighborFinset (P.f 0) w).mp hw
        obtain ⟨j, hj⟩ := hrange_all P w
        have hj0 : j.1 ≠ 0 := fun h => H.irrefl (by rw [← hj, show j = 0 from Fin.ext h] at hadj; exact hadj)
        have hj6 : j.1 ≠ 6 := fun h => h06_n (by rw [← hj, show j = Fin.last 6 from Fin.ext (by simp [Fin.last, h])] at hadj; exact hadj)
        by_cases hj1 : j.1 = 1
        · rw [← hj, show j = 1 from Fin.ext hj1]; exact mem_insert_self _ _
        · let i : Fin 6 := ⟨j.1 - 1, by omega⟩
          have his : i.succ = j := Fin.ext (by simp [i]; omega)
          exact mem_insert_of_mem (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, by dsimp [i]; omega, his ▸ hj ▸ hadj⟩, his ▸ hj⟩)
      have h1 := (card_le_card hsub).trans (card_insert_le _ _)
      have h2 := card_image_le (f := fun i : Fin 6 => P.f i.succ) (s := S)
      rw [H.card_neighborFinset_eq_degree, hP0_3] at h1; omega
    obtain ⟨a, haS, b, hbS, hab⟩ := one_lt_card.mp hS_ge2
    have ha1 := (mem_filter.mp haS).2.1; have hadj_a := (mem_filter.mp haS).2.2
    have hb1 := (mem_filter.mp hbS).2.1; have hadj_b := (mem_filter.mp hbS).2.2
    obtain ⟨Qa, hQa0, hQa6, _⟩ := pathVec_flip_left_s5 P a hadj_a
    obtain ⟨Qb, hQb0, hQb6, _⟩ := pathVec_flip_left_s5 P b hadj_b
    have hQa_d3 : H.degree (P.f a.castSucc) = 3 := by
      have := hQ_deg3 Qa; rw [hQa0, hQa6] at this; omega
    have hQb_d3 : H.degree (P.f b.castSucc) = 3 := by
      have := hQ_deg3 Qb; rw [hQb0, hQb6] at this; omega
    let D4 : Finset V := {(P.f 0).1, (P.f a.castSucc).1, (P.f b.castSucc).1, (P.f (Fin.last 6)).1}
    have hsub4 : D4 ⊆ C.filter (fun v => (G.neighborFinset v ∩ C).card = 3) := fun v hv => by
      simp only [D4, mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact mem_filter.mpr ⟨(P.f 0).2, by rw [← induce_deg_eq_inter_h4]; exact hP0_3⟩
      · exact mem_filter.mpr ⟨(P.f a.castSucc).2, by rw [← induce_deg_eq_inter_h4]; exact hQa_d3⟩
      · exact mem_filter.mpr ⟨(P.f b.castSucc).2, by rw [← induce_deg_eq_inter_h4]; exact hQb_d3⟩
      · exact mem_filter.mpr ⟨(P.f (Fin.last 6)).2, by rw [← induce_deg_eq_inter_h4]; exact hP_d6⟩
    have h0a : (P.f 0).1 ≠ (P.f a.castSucc).1 := fun h => by
      have := congrArg Fin.val (P.inj (Subtype.ext h)); simp at this; omega
    have h0b : (P.f 0).1 ≠ (P.f b.castSucc).1 := fun h => by
      have := congrArg Fin.val (P.inj (Subtype.ext h)); simp at this; omega
    have h06' : (P.f 0).1 ≠ (P.f (Fin.last 6)).1 := fun h => by
      have := congrArg Fin.val (P.inj (Subtype.ext h)); simp at this
    have hab' : (P.f a.castSucc).1 ≠ (P.f b.castSucc).1 := fun h =>
      hab (Fin.ext (by simpa using congrArg Fin.val (P.inj (Subtype.ext h))))
    have ha6' : (P.f a.castSucc).1 ≠ (P.f (Fin.last 6)).1 := fun h => by
      have := congrArg Fin.val (P.inj (Subtype.ext h)); simp at this; omega
    have hb6' : (P.f b.castSucc).1 ≠ (P.f (Fin.last 6)).1 := fun h => by
      have := congrArg Fin.val (P.inj (Subtype.ext h)); simp at this; omega
    have hD4_c : D4.card = 4 := by
      dsimp only [D4]
      rw [card_insert_of_notMem (fun h => by
            simp only [mem_insert, mem_singleton] at h
            rcases h with h1 | h2 | h3; exact h0a h1; exact h0b h2; exact h06' h3),
          card_insert_of_notMem (fun h => by
            simp only [mem_insert, mem_singleton] at h
            rcases h with h1 | h2; exact hab' h1; exact ha6' h2),
          card_insert_of_notMem (fun h => hb6' (mem_singleton.mp h)), card_singleton]
    have := card_le_card hsub4; omega

/-- **Helper 2**: Every 9-vertex graph with `δ ≥ 4` and `deg ≥ 5` outside `Ub` (`Ub ≠ ∅`) has a
    Hamiltonian path starting in `Ub`. -/
lemma nine_dirac_hampath_u_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (C : Finset V) (hC9 : C.card = 9)
    (hdeg4 : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ C).card)
    (hdeg5_nU : ∀ v ∈ C \ (G.neighborFinset u ∩ C), 5 ≤ (G.neighborFinset v ∩ C).card)
    (hUb_ne : (G.neighborFinset u ∩ C).Nonempty) :
    ∃ u1 ∈ G.neighborFinset u ∩ C, ∃ P : PathVec G 8, P.f 0 = u1 ∧ ∀ i, P.f i ∈ C := by
  classical
  let H := G.induce (C : Set V)
  let Ub := G.neighborFinset u ∩ C
  have hcardC : Fintype.card (C : Set V) = 9 := (Fintype.card_coe C).trans hC9
  have hH_deg4 : ∀ v : (C : Set V), 4 ≤ H.degree v := fun v => by
    rw [induce_deg_eq_inter_h4]; exact hdeg4 v.1 v.2
  have hCconn : H.Connected := by
    haveI : Nonempty (C : Set V) := Fintype.card_pos_iff.mp (by rw [hcardC]; omega)
    obtain ⟨v0⟩ := ‹Nonempty (C : Set V)›
    let K := Finset.univ.filter (fun w : (C : Set V) => H.Reachable v0 w)
    have hcomp5 : ∀ A : Finset (C : Set V), A.Nonempty →
        (∀ x ∈ A, ∀ y : (C : Set V), H.Adj x y → y ∈ A) → 5 ≤ A.card := fun A ⟨a0, ha0⟩ hcl => by
      have hsub : insert a0 (H.neighborFinset a0) ⊆ A := fun w hw => by
        rcases mem_insert.mp hw with rfl | hw'
        · exact ha0
        · exact hcl a0 ha0 w ((H.mem_neighborFinset a0 w).mp hw')
      have ha0n : a0 ∉ H.neighborFinset a0 := fun h => H.irrefl ((H.mem_neighborFinset a0 a0).mp h)
      have h1 := card_le_card hsub; rw [card_insert_of_notMem ha0n, H.card_neighborFinset_eq_degree] at h1
      have := hH_deg4 a0; omega
    have hK5 : 5 ≤ K.card := hcomp5 K ⟨v0, mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.refl v0⟩⟩
      fun x hx y hxy => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans hxy.reachable⟩
    by_contra hnc
    obtain ⟨w0, hw0⟩ : ∃ w0 : (C : Set V), w0 ∉ K := by
      by_contra hall; push Not at hall
      exact hnc (SimpleGraph.Connected.mk fun a b => ((mem_filter.mp (hall a)).2).symm.trans (mem_filter.mp (hall b)).2)
    have hKc5 : 5 ≤ (Finset.univ \ K).card :=
      hcomp5 (Finset.univ \ K) ⟨w0, mem_sdiff.mpr ⟨mem_univ _, hw0⟩⟩ fun x hx y hxy =>
        mem_sdiff.mpr ⟨mem_univ _, fun hyK => (mem_sdiff.mp hx).2
          (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hyK).2.trans hxy.symm.reachable⟩)⟩
    have h1 : K.card + (Finset.univ \ K).card = 9 := by
      have hk := card_le_card (subset_univ K); rw [card_univ, hcardC] at hk
      rw [Finset.card_sdiff_of_subset (subset_univ K), card_univ, hcardC]; omega
    omega
  haveI : Nonempty (C : Set V) := Fintype.card_pos_iff.mp (by rw [hcardC]; omega)
  obtain ⟨k, P, hmax⟩ := exists_max_pathVec H
  have hk_ge6 : 6 ≤ k := max_path_len_ge6_of_deg3_s5 G C (by omega) hCconn
    (fun v hv => le_trans (by omega) (hdeg4 v hv)) P hmax
  have hk_le8 : k ≤ 8 := by
    have := Fintype.card_le_of_injective P.f P.inj; rw [Fintype.card_fin, hcardC] at this; omega
  have hk_eq8 : k = 8 := by
    by_contra hlt8
    have hk_le7 : k ≤ 7 := by omega
    have hk_lt : k + 1 < Fintype.card (C : Set V) := by omega
    obtain ⟨mFin, w, hw, hmadj⟩ := exists_edge_from_path_outside H hCconn P (by omega : k + 1 ≠ Fintype.card (C : Set V))
    have hm1 : 1 ≤ mFin.1 := by
      by_contra h0
      have hm0 : mFin = 0 := Fin.ext (by change mFin.1 = 0; omega)
      rw [hm0] at hmadj
      exact max_path_not_adj_outside_start P hmax hw hmadj
    have hmk : mFin.1 < k := by
      by_contra hge
      have hmk_eq : mFin = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
      rw [hmk_eq] at hmadj
      have hrev_hw : w ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hw ⟨t.rev, ht⟩
      have hrev_adj : H.Adj (P.reverse.f 0) w := by rw [P.reverse_zero]; exact hmadj
      exact max_path_not_adj_outside_start P.reverse hmax hrev_hw hrev_adj
    have hr0 : ∀ t : (C : Set V), H.Adj (P.f 0) t → t ∈ Set.range P.f := fun t ht => by
      by_contra hnt; exact max_path_not_adj_outside_start P hmax hnt ht
    have hrk : ∀ t : (C : Set V), H.Adj (P.f (Fin.last k)) t → t ∈ Set.range P.f := fun t ht => by
      by_contra hnt
      have hrev_not : t ∉ Set.range P.reverse.f := fun ⟨s, hs⟩ => hnt ⟨s.rev, hs⟩
      have hrev_adj : H.Adj (P.reverse.f 0) t := by rw [P.reverse_zero]; exact ht
      exact max_path_not_adj_outside_start P.reverse hmax hrev_not hrev_adj
    have hsum : k + 1 ≤ H.degree (P.f 0) + H.degree (P.f (Fin.last k)) := by
      have := hH_deg4 (P.f 0); have := hH_deg4 (P.f (Fin.last k)); omega
    obtain ⟨i, h0i, hik⟩ := ore_pigeonhole_on_path H P hr0 hrk hsum
    exact max_path_no_ore_swap P hmax hw mFin.2 hmadj i ⟨h0i, hik⟩
  subst hk_eq8
  have hof_path : ∀ Q : PathVec H 8, (Q.f 0).1 ∈ Ub →
      ∃ u1 ∈ Ub, ∃ R : PathVec G 8, R.f 0 = u1 ∧ ∀ i, R.f i ∈ C := fun Q hQ0 =>
    ⟨(Q.f 0).1, hQ0, ⟨fun i => (Q.f i).1, fun i j hij => Q.inj (Subtype.ext hij), fun i => Q.adj i⟩, rfl,
      fun i => (Q.f i).2⟩
  by_cases h0U : (P.f 0).1 ∈ Ub
  · exact hof_path P h0U
  · by_cases h8U : (P.f (Fin.last 8)).1 ∈ Ub
    · exact hof_path P.reverse (by simpa [PathVec.reverse_zero] using h8U)
    · have h0_5 : 5 ≤ H.degree (P.f 0) := by
        rw [induce_deg_eq_inter_h4]; exact hdeg5_nU (P.f 0).1 (mem_sdiff.mpr ⟨(P.f 0).2, h0U⟩)
      have h8_5 : 5 ≤ H.degree (P.f (Fin.last 8)) := by
        rw [induce_deg_eq_inter_h4]; exact hdeg5_nU (P.f (Fin.last 8)).1 (mem_sdiff.mpr ⟨(P.f (Fin.last 8)).2, h8U⟩)
      have hrange : ∀ t : (C : Set V), t ∈ Set.range P.f := fun t => by
        have himg : (Finset.univ.image P.f).card = 9 := by
          rw [card_image_of_injective _ P.inj, card_univ, Fintype.card_fin]
        have heq : Finset.univ.image P.f = Finset.univ :=
          eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hcardC, himg])
        obtain ⟨i, _, hi⟩ := mem_image.mp (heq ▸ mem_univ t)
        exact ⟨i, hi⟩
      obtain ⟨Cyc⟩ := cyc_of_path_deg_sum (by omega : 2 ≤ 8) H P (fun t _ => hrange t) (fun t _ => hrange t) (by omega)
      obtain ⟨ub, hubU⟩ := hUb_ne
      have hubC : ub ∈ C := (mem_inter.mp hubU).2
      have hub_ran : (⟨ub, hubC⟩ : (C : Set V)) ∈ Set.range Cyc.f := by
        have himg : (Finset.univ.image Cyc.f).card = 9 := by
          rw [card_image_of_injective _ Cyc.inj, card_univ, Fintype.card_fin]
        have heq : Finset.univ.image Cyc.f = Finset.univ :=
          eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hcardC, himg])
        obtain ⟨i, _, hi⟩ := mem_image.mp (heq ▸ mem_univ (⟨ub, hubC⟩ : (C : Set V)))
        exact ⟨i, hi⟩
      obtain ⟨i0, hi0⟩ := hub_ran
      let Cyc' := Cyc.rotate i0
      let Q : PathVec H 8 := {
        f := Cyc'.f
        inj := Cyc'.inj
        adj := fun t => by
          have hadj := Cyc'.adj t.castSucc
          have hmod : (t.castSucc.1 + 1) % (8 + 1) = t.succ.1 :=
            Nat.mod_eq_of_lt (by simp [Fin.val_castSucc]; omega)
          convert hadj using 2; exact Fin.ext hmod.symm
      }
      have hQ0 : (Q.f 0).1 ∈ Ub := by
        have hrot0 : Q.f 0 = Cyc.f i0 := congrArg Cyc.f (Fin.ext (by simp [Nat.mod_eq_of_lt i0.isLt]))
        rw [hrot0, hi0]; exact hubU
      exact hof_path Q hQ0

/-- **Helper 3**: For 9-vertex connected `C` with `δ ≥ 3` and `deg_C(w0) = 3`, there exists
    `D ⊆ C` with `w0 ∈ D`, `IsConnectedSet G D`, and `D.card + R3.card ≤ 4`. -/
lemma conn_dom_deg3_le9_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC9 : C.card = 9)
    (hC_conn : (G.induce (C : Set V)).Connected)
    (hdeg3 : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (w0 : V) (hw0C : w0 ∈ C) (hw0_3 : (G.neighborFinset w0 ∩ C).card = 3) :
    ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 4 ∧ IsConnectedSet G D ∧
      D.card + ((C \ D).filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3 ∧ ∀ d ∈ D, ¬ G.Adj d v)).card ≤ 4 := by
  classical
  let N0 := G.neighborFinset w0 ∩ C
  let M := C \ insert w0 N0
  have hN0_sub : N0 ⊆ C := inter_subset_right
  have hw0_nN0 : w0 ∉ N0 := fun h => G.irrefl ((G.mem_neighborFinset w0 w0).mp (mem_inter.mp h).1)
  have hM_sub : M ⊆ C := sdiff_subset
  have hM_card : M.card = 5 := by
    have h1 := card_le_card (insert_subset hw0C hN0_sub)
    rw [Finset.card_sdiff_of_subset (insert_subset hw0C hN0_sub), card_insert_of_notMem hw0_nN0, hC9, hw0_3] at *
  let M4 := M.filter (fun m => (G.neighborFinset m ∩ C).card ≠ 3)
  have hM4_sub : M4 ⊆ M := filter_subset _ _
  have hR3_sub : ∀ D : Finset V, w0 ∈ D → (∀ x ∈ N0, x ∈ D ∨ ∃ d ∈ D, G.Adj d x) →
      (C \ D).filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3 ∧ ∀ d ∈ D, ¬ G.Adj d v) ⊆
        M4.filter (fun m => m ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d m) := fun D hw0D hN0D t ht => by
    have htC := (mem_sdiff.mp (mem_filter.mp ht).1).1
    have htD := (mem_sdiff.mp (mem_filter.mp ht).1).2
    have ht3 := (mem_filter.mp ht).2.1
    have htNo := (mem_filter.mp ht).2.2
    have htw0 : t ≠ w0 := fun h => htD (h ▸ hw0D)
    have htnN0 : t ∉ N0 := fun h => by
      rcases hN0D t h with h1 | ⟨d, hd, hdt⟩
      · exact htD h1
      · exact htNo d hd hdt
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨htC, fun h => by
      rcases mem_insert.mp h with heq | h'; exact htw0 heq; exact htnN0 h'⟩, ht3⟩, htD, htNo⟩
  have hN0_dom_w0 : ∀ x ∈ N0, x ∈ ({w0} : Finset V) ∨ ∃ d ∈ ({w0} : Finset V), G.Adj d x := fun x hx =>
    Or.inr ⟨w0, mem_singleton_self w0, (G.mem_neighborFinset w0 x).mp (mem_inter.mp hx).1⟩
  have hN0_dom_of : ∀ D : Finset V, w0 ∈ D → ∀ x ∈ N0, x ∈ D ∨ ∃ d ∈ D, G.Adj d x := fun D hw0D x hx =>
    Or.inr ⟨w0, hw0D, (G.mem_neighborFinset w0 x).mp (mem_inter.mp hx).1⟩
  by_cases hM4_3 : M4.card ≤ 3
  · refine ⟨{w0}, singleton_subset_iff.mpr hw0C, mem_singleton_self w0, by rw [card_singleton]; omega,
      ⟨⟨w0, mem_singleton_self w0⟩, fun a ha b hb => by rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact reachIn_refl (mem_singleton_self w0)⟩, ?_⟩
    have h1 := card_le_card (hR3_sub {w0} (mem_singleton_self w0) hN0_dom_w0)
    have h2 := card_le_card (filter_subset (fun m => m ∉ ({w0} : Finset V) ∧ ∀ d ∈ ({w0} : Finset V), ¬ G.Adj d m) M4)
    rw [card_singleton]; omega
  · have hM4_deg4 : ∀ m ∈ M4, 4 ≤ (G.neighborFinset m ∩ C).card := fun m hm => by
      have h3 := hdeg3 m (hM_sub (hM4_sub hm)); have hne3 := (mem_filter.mp hm).2; omega
    have hex_edge_MN : ∃ x1 ∈ N0, ∃ m1 ∈ M, G.Adj x1 m1 := by
      have hw0_in : (insert w0 N0).Nonempty := ⟨w0, mem_insert_self w0 N0⟩
      obtain ⟨m0, hm0M⟩ := card_pos.mp (by omega : 0 < M.card)
      have hm0_n : m0 ∉ insert w0 N0 := (mem_sdiff.mp hm0M).2
      obtain ⟨a, ha, b, hb, hbn, hab⟩ := exists_edge_leaving_sub_s5 G C (insert w0 N0) hC_conn
        (insert_subset hw0C hN0_sub) (mem_insert_self w0 N0) (hM_sub hm0M) hm0_n
      have hbM : b ∈ M := mem_sdiff.mpr ⟨hb, hbn⟩
      rcases mem_insert.mp ha with haw0 | haN0
      · rw [haw0] at hab
        exact absurd ((G.mem_neighborFinset w0 b).mpr hab) (fun h => hbn (mem_insert_of_mem (mem_inter.mpr ⟨h, hb⟩)))
      · exact ⟨a, haN0, b, hbM, hab⟩
    by_cases hM4_4 : M4.card = 4
    · by_cases hex_x : ∃ x ∈ N0, 2 ≤ (M4.filter (fun m => G.Adj x m)).card
      · obtain ⟨x, hxN0, hxh⟩ := hex_x
        have hxC := hN0_sub hxN0; have hw0x : G.Adj w0 x := (G.mem_neighborFinset w0 x).mp (mem_inter.mp hxN0).1
        refine ⟨{w0, x}, insert_subset hw0C (singleton_subset_iff.mpr hxC), mem_insert_self _ _,
          (card_insert_le _ _).trans (by rw [card_singleton]; omega), isConnectedSet_pair_s5 G hw0x, ?_⟩
        have h1 := card_le_card (hR3_sub {w0, x} (mem_insert_self _ _) (hN0_dom_of {w0, x} (mem_insert_self _ _)))
        have hsub : M4.filter (fun m => m ∉ ({w0, x} : Finset V) ∧ ∀ d ∈ ({w0, x} : Finset V), ¬ G.Adj d m) ⊆
            M4 \ M4.filter (fun m => G.Adj x m) := fun m hm =>
          mem_sdiff.mpr ⟨(mem_filter.mp hm).1, fun h => (mem_filter.mp hm).2.2 x (by simp) (mem_filter.mp h).2⟩
        have h2 := card_le_card hsub
        rw [Finset.card_sdiff_of_subset (filter_subset _ _)] at h2
        have h3 := card_insert_le w0 {x}; rw [card_singleton] at h3; omega
      · push Not at hex_x
        have hsum_ub : ∑ m ∈ M4, (N0.filter (fun x => G.Adj x m)).card ≤ 3 := by
          have hcomm : ∑ m ∈ M4, (N0.filter (fun x => G.Adj x m)).card =
              ∑ x ∈ N0, (M4.filter (fun m => G.Adj x m)).card := by
            simp only [Finset.card_filter]; exact Finset.sum_comm
          rw [hcomm]
          calc ∑ x ∈ N0, (M4.filter (fun m => G.Adj x m)).card
              ≤ ∑ _x ∈ N0, 1 := Finset.sum_le_sum fun x hx => by have := hex_x x hx; omega
            _ = N0.card := by simp
            _ = 3 := hw0_3
        have hex_m0 : ∃ m0 ∈ M4, (N0.filter (fun x => G.Adj x m0)).card = 0 := by
          by_contra hno; push Not at hno
          have hsum_lb : 4 ≤ ∑ m ∈ M4, (N0.filter (fun x => G.Adj x m)).card := by
            calc 4 = ∑ _m ∈ M4, 1 := by simp [hM4_4]
              _ ≤ ∑ m ∈ M4, (N0.filter (fun x => G.Adj x m)).card := Finset.sum_le_sum fun m hm => by
                have := hno m hm; omega
          omega
        obtain ⟨m0, hm0M4, hm0_0⟩ := hex_m0
        have hm0M := hM4_sub hm0M4; have hm0C := hM_sub hm0M
        have hm0_all : M.erase m0 ⊆ G.neighborFinset m0 ∩ C := by
          have hsub : G.neighborFinset m0 ∩ C ⊆ M.erase m0 := fun t ht => by
            have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m0 t).mp (mem_inter.mp ht).1
            by_cases htn : t ∈ insert w0 N0
            · rcases mem_insert.mp htn with htw0 | htN0
              · exact absurd (htw0 ▸ hmt).symm (fun h => (mem_sdiff.mp hm0M).2 (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset w0 m0).mpr h, hm0C⟩)))
              · exfalso
                have hmem : t ∈ N0.filter (fun x => G.Adj x m0) := mem_filter.mpr ⟨htN0, hmt.symm⟩
                rw [card_eq_zero.mp hm0_0] at hmem; exact notMem_empty t hmem
            · exact mem_erase.mpr ⟨hmt.ne.symm, mem_sdiff.mpr ⟨htC, htn⟩⟩
          have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hm0M, hM_card]; have := hM4_deg4 m0 hm0M4; omega)
          exact heq ▸ Subset.rfl
        obtain ⟨x1, hx1N0, m1, hm1M, hx1m1⟩ := hex_edge_MN
        have hx1C := hN0_sub hx1N0; have hm1C := hM_sub hm1M
        have hw0x1 : G.Adj w0 x1 := (G.mem_neighborFinset w0 x1).mp (mem_inter.mp hx1N0).1
        have hm1_ne_m0 : m1 ≠ m0 := fun h => by
          have hmem : x1 ∈ N0.filter (fun x => G.Adj x m0) := mem_filter.mpr ⟨hx1N0, h ▸ hx1m1⟩
          rw [card_eq_zero.mp hm0_0] at hmem; exact notMem_empty x1 hmem
        have hm1m0 : G.Adj m1 m0 := ((G.mem_neighborFinset m0 m1).mp (mem_inter.mp (hm0_all (mem_erase.mpr ⟨hm1_ne_m0, hm1M⟩))).1).symm
        let D4 : Finset V := {m0, m1, x1, w0}
        have hD4_conn : IsConnectedSet G D4 := by
          have h1 := isConnectedSet_pair_s5 G hw0x1
          have h2 : IsConnectedSet G {m1, w0, x1} := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self x1)) hx1m1.symm
          have h3 : IsConnectedSet G {m0, m1, w0, x1} := isConnectedSet_insert_of_adj G h2 (mem_insert_self m1 _) hm1m0.symm
          have hset : ({m0, m1, w0, x1} : Finset V) = D4 := by ext t; simp [D4, or_left_comm, or_comm]
          rwa [← hset]
        have hD4_c : D4.card ≤ 4 :=
          (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))))
        refine ⟨D4, insert_subset hm0C (insert_subset hm1C (insert_subset hx1C (singleton_subset_iff.mpr hw0C))),
          by simp [D4], hD4_c, hD4_conn, ?_⟩
        have hR0 : (C \ D4).filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3 ∧ ∀ d ∈ D4, ¬ G.Adj d v) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
          have hv1 := (mem_filter.mp hv).1; have hvC := (mem_sdiff.mp hv1).1; have hvD := (mem_sdiff.mp hv1).2
          have hvNo := (mem_filter.mp hv).2.2
          have hv_nN0 : v ∉ N0 := fun h => hvNo w0 (by simp [D4]) ((G.mem_neighborFinset w0 v).mp (mem_inter.mp h).1)
          have hvw0 : v ≠ w0 := fun h => hvD (by simp [D4, h])
          have hvM : v ∈ M := mem_sdiff.mpr ⟨hvC, fun h => by rcases mem_insert.mp h with heq | h'; exact hvw0 heq; exact hv_nN0 h'⟩
          have hvm0 : v ≠ m0 := fun h => hvD (by simp [D4, h])
          have hadj := (G.mem_neighborFinset m0 v).mp (mem_inter.mp (hm0_all (mem_erase.mpr ⟨hvm0, hvM⟩))).1
          exact hvNo m0 (by simp [D4]) hadj
        rw [hR0, card_empty]; omega
    · have hM4_5 : M4.card = 5 := by
        have := card_le_card hM4_sub; omega
      have hM4_eq : M4 = M := eq_of_subset_of_card_le hM4_sub (by omega)
      have hM_deg4 : ∀ m ∈ M, 4 ≤ (G.neighborFinset m ∩ C).card := fun m hm =>
        hM4_deg4 m (hM4_eq ▸ hm)
      by_cases hex_x : ∃ x ∈ N0, 3 ≤ (M.filter (fun m => G.Adj x m)).card
      · obtain ⟨x, hxN0, hxh⟩ := hex_x
        have hxC := hN0_sub hxN0; have hw0x : G.Adj w0 x := (G.mem_neighborFinset w0 x).mp (mem_inter.mp hxN0).1
        refine ⟨{w0, x}, insert_subset hw0C (singleton_subset_iff.mpr hxC), mem_insert_self _ _,
          (card_insert_le _ _).trans (by rw [card_singleton]; omega), isConnectedSet_pair_s5 G hw0x, ?_⟩
        have h1 := card_le_card (hR3_sub {w0, x} (mem_insert_self _ _) (hN0_dom_of {w0, x} (mem_insert_self _ _)))
        have hsub : M4.filter (fun m => m ∉ ({w0, x} : Finset V) ∧ ∀ d ∈ ({w0, x} : Finset V), ¬ G.Adj d m) ⊆
            M \ M.filter (fun m => G.Adj x m) := fun m hm =>
          mem_sdiff.mpr ⟨hM4_sub (mem_filter.mp hm).1, fun h => (mem_filter.mp hm).2.2 x (by simp) (mem_filter.mp h).2⟩
        have h2 := card_le_card hsub
        rw [Finset.card_sdiff_of_subset (filter_subset _ _), hM_card] at h2
        have h3 := card_insert_le w0 {x}; rw [card_singleton] at h3; omega
      · push Not at hex_x
        have hsum_ub : ∑ m ∈ M, (N0.filter (fun x => G.Adj x m)).card ≤ 6 := by
          have hcomm : ∑ m ∈ M, (N0.filter (fun x => G.Adj x m)).card =
              ∑ x ∈ N0, (M.filter (fun m => G.Adj x m)).card := by
            simp only [Finset.card_filter]; exact Finset.sum_comm
          rw [hcomm]
          calc ∑ x ∈ N0, (M.filter (fun m => G.Adj x m)).card
              ≤ ∑ _x ∈ N0, 2 := Finset.sum_le_sum fun x hx => by have := hex_x x hx; omega
            _ = 2 * N0.card := by simp [mul_comm]
            _ = 6 := by rw [hw0_3]
        by_cases hex_m0 : ∃ m0 ∈ M, (N0.filter (fun x => G.Adj x m0)).card = 0
        · obtain ⟨m0, hm0M, hm0_0⟩ := hex_m0
          have hm0C := hM_sub hm0M
          have hm0_all : M.erase m0 ⊆ G.neighborFinset m0 ∩ C := by
            have hsub : G.neighborFinset m0 ∩ C ⊆ M.erase m0 := fun t ht => by
              have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m0 t).mp (mem_inter.mp ht).1
              by_cases htn : t ∈ insert w0 N0
              · rcases mem_insert.mp htn with htw0 | htN0
                · exact absurd (htw0 ▸ hmt).symm (fun h => (mem_sdiff.mp hm0M).2 (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset w0 m0).mpr h, hm0C⟩)))
                · exfalso
                  have hmem : t ∈ N0.filter (fun x => G.Adj x m0) := mem_filter.mpr ⟨htN0, hmt.symm⟩
                  rw [card_eq_zero.mp hm0_0] at hmem; exact notMem_empty t hmem
              · exact mem_erase.mpr ⟨hmt.ne.symm, mem_sdiff.mpr ⟨htC, htn⟩⟩
            have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hm0M, hM_card]; have := hM_deg4 m0 hm0M; omega)
            exact heq ▸ Subset.rfl
          obtain ⟨x1, hx1N0, m1, hm1M, hx1m1⟩ := hex_edge_MN
          have hx1C := hN0_sub hx1N0; have hm1C := hM_sub hm1M
          have hw0x1 : G.Adj w0 x1 := (G.mem_neighborFinset w0 x1).mp (mem_inter.mp hx1N0).1
          have hm1_ne_m0 : m1 ≠ m0 := fun h => by
            have hmem : x1 ∈ N0.filter (fun x => G.Adj x m0) := mem_filter.mpr ⟨hx1N0, h ▸ hx1m1⟩
            rw [card_eq_zero.mp hm0_0] at hmem; exact notMem_empty x1 hmem
          have hm1m0 : G.Adj m1 m0 := ((G.mem_neighborFinset m0 m1).mp (mem_inter.mp (hm0_all (mem_erase.mpr ⟨hm1_ne_m0, hm1M⟩))).1).symm
          let D4 : Finset V := {m0, m1, x1, w0}
          have hD4_conn : IsConnectedSet G D4 := by
            have h1 := isConnectedSet_pair_s5 G hw0x1
            have h2 : IsConnectedSet G {m1, w0, x1} := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self x1)) hx1m1.symm
            have h3 : IsConnectedSet G {m0, m1, w0, x1} := isConnectedSet_insert_of_adj G h2 (mem_insert_self m1 _) hm1m0.symm
            have hset : ({m0, m1, w0, x1} : Finset V) = D4 := by ext t; simp [D4, or_left_comm, or_comm]
            rwa [← hset]
          have hD4_c : D4.card ≤ 4 :=
            (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))))
          refine ⟨D4, insert_subset hm0C (insert_subset hm1C (insert_subset hx1C (singleton_subset_iff.mpr hw0C))),
            by simp [D4], hD4_c, hD4_conn, ?_⟩
          have hR0 : (C \ D4).filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3 ∧ ∀ d ∈ D4, ¬ G.Adj d v) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
            have hv1 := (mem_filter.mp hv).1; have hvC := (mem_sdiff.mp hv1).1; have hvD := (mem_sdiff.mp hv1).2
            have hvNo := (mem_filter.mp hv).2.2
            have hv_nN0 : v ∉ N0 := fun h => hvNo w0 (by simp [D4]) ((G.mem_neighborFinset w0 v).mp (mem_inter.mp h).1)
            have hvw0 : v ≠ w0 := fun h => hvD (by simp [D4, h])
            have hvM : v ∈ M := mem_sdiff.mpr ⟨hvC, fun h => by rcases mem_insert.mp h with heq | h'; exact hvw0 heq; exact hv_nN0 h'⟩
            have hvm0 : v ≠ m0 := fun h => hvD (by simp [D4, h])
            have hadj := (G.mem_neighborFinset m0 v).mp (mem_inter.mp (hm0_all (mem_erase.mpr ⟨hvm0, hvM⟩))).1
            exact hvNo m0 (by simp [D4]) hadj
          rw [hR0, card_empty]; omega
        · push Not at hex_m0
          have hex_m1 : ∃ m1 ∈ M, (N0.filter (fun x => G.Adj x m1)).card = 1 := by
            by_contra hno; push Not at hno
            have hsum_lb : 10 ≤ ∑ m ∈ M, (N0.filter (fun x => G.Adj x m)).card := by
              calc 10 = ∑ _m ∈ M, 2 := by simp [hM_card]
                _ ≤ ∑ m ∈ M, (N0.filter (fun x => G.Adj x m)).card := Finset.sum_le_sum fun m hm => by
                  have h0 := hex_m0 m hm; have h1 := hno m hm; omega
            omega
          obtain ⟨m1, hm1M, hm1_1⟩ := hex_m1
          have hm1C := hM_sub hm1M
          obtain ⟨x1, hx1⟩ := card_pos.mp (by omega : 0 < (N0.filter (fun x => G.Adj x m1)).card)
          have hx1N0 := (mem_filter.mp hx1).1; have hx1m1 := (mem_filter.mp hx1).2
          have hx1C := hN0_sub hx1N0; have hw0x1 : G.Adj w0 x1 := (G.mem_neighborFinset w0 x1).mp (mem_inter.mp hx1N0).1
          have hm1_M_ge3 : 3 ≤ (M.filter (fun t => G.Adj m1 t)).card := by
            have hsub : G.neighborFinset m1 ∩ C ⊆ N0.filter (fun x => G.Adj x m1) ∪ M.filter (fun t => G.Adj m1 t) := fun t ht => by
              have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m1 t).mp (mem_inter.mp ht).1
              by_cases htn : t ∈ insert w0 N0
              · rcases mem_insert.mp htn with htw0 | htN0
                · exact absurd (htw0 ▸ hmt).symm (fun h => (mem_sdiff.mp hm1M).2 (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset w0 m1).mpr h, hm1C⟩)))
                · exact mem_union_left _ (mem_filter.mpr ⟨htN0, hmt.symm⟩)
              · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨htC, htn⟩, hmt⟩)
            have h1 := (card_le_card hsub).trans (card_union_le _ _)
            have := hM_deg4 m1 hm1M; omega
          let D3 : Finset V := {m1, x1, w0}
          have hD3_conn : IsConnectedSet G D3 := by
            have h1 := isConnectedSet_pair_s5 G hw0x1
            have h2 : IsConnectedSet G {m1, w0, x1} := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self x1)) hx1m1.symm
            have hset : ({m1, w0, x1} : Finset V) = D3 := by ext t; simp [D3, or_left_comm, or_comm]
            rwa [← hset]
          have hD3_c : D3.card ≤ 3 :=
            (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))
          refine ⟨D3, insert_subset hm1C (insert_subset hx1C (singleton_subset_iff.mpr hw0C)),
            by simp [D3], by omega, hD3_conn, ?_⟩
          have h1 := card_le_card (hR3_sub D3 (by simp [D3]) (hN0_dom_of D3 (by simp [D3])))
          have hsub : M4.filter (fun m => m ∉ D3 ∧ ∀ d ∈ D3, ¬ G.Adj d m) ⊆
              M \ insert m1 (M.filter (fun t => G.Adj m1 t)) := fun m hm => by
            have hmM := hM4_sub (mem_filter.mp hm).1; have hmD := (mem_filter.mp hm).2.1; have hmNo := (mem_filter.mp hm).2.2
            refine mem_sdiff.mpr ⟨hmM, fun h => ?_⟩
            rcases mem_insert.mp h with heq | h'
            · exact hmD (by simp [D3, heq])
            · exact hmNo m1 (by simp [D3]) (mem_filter.mp h').2
          have hm1n : m1 ∉ M.filter (fun t => G.Adj m1 t) := fun h => G.irrefl (mem_filter.mp h).2
          have h2 := card_le_card hsub
          rw [Finset.card_sdiff_of_subset (insert_subset hm1M (filter_subset _ _)),
            card_insert_of_notMem hm1n, hM_card] at h2
          omega

private lemma extend_cds_keep_h4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hCconn : (G.induce (C : Set V)).Connected) (w0 : V) (hw0C : w0 ∈ C) :
    ∀ (k : ℕ) (D : Finset V), D ⊆ C → w0 ∈ D → IsConnectedSet G D →
      (C.filter (fun v => v ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d v)).card ≤ k →
      ∃ D' ⊆ C, D ⊆ D' ∧ D'.card ≤ D.card + k ∧ IsConnectedSet G D' ∧
        ∀ v ∈ C, v ∈ D' ∨ ∃ d ∈ D', G.Adj d v := by
  intro k
  induction k with
  | zero =>
    intro D hDC hw0D hDconn hU0
    refine ⟨D, hDC, Subset.rfl, by omega, hDconn, fun v hv => ?_⟩
    by_cases hvD : v ∈ D; exact Or.inl hvD
    by_cases hvA : ∃ d ∈ D, G.Adj d v; exact Or.inr hvA
    exfalso; push Not at hvA
    have hmem : v ∈ C.filter (fun x => x ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d x) := mem_filter.mpr ⟨hv, hvD, hvA⟩
    rw [card_eq_zero.mp (by omega : (C.filter _).card = 0)] at hmem; exact notMem_empty v hmem
  | succ k ih =>
    intro D hDC hw0D hDconn hUk
    let U := C.filter (fun v => v ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d v)
    by_cases hU0 : U.card = 0
    · exact ⟨D, hDC, Subset.rfl, by omega, hDconn, fun v hv => by
        by_cases hvD : v ∈ D; exact Or.inl hvD
        by_cases hvA : ∃ d ∈ D, G.Adj d v; exact Or.inr hvA
        exfalso; push Not at hvA
        have hmem : v ∈ U := mem_filter.mpr ⟨hv, hvD, hvA⟩
        rw [card_eq_zero.mp hU0] at hmem; exact notMem_empty v hmem⟩
    · obtain ⟨u, huU⟩ := card_pos.mp (by omega : 0 < U.card)
      have huC := (mem_filter.mp huU).1
      let Cov := C \ U
      have hCov_sub : Cov ⊆ C := sdiff_subset
      have hw0Cov : w0 ∈ Cov := mem_sdiff.mpr ⟨hw0C, fun h => (mem_filter.mp h).2.1 hw0D⟩
      have huNCov : u ∉ Cov := fun h => (mem_sdiff.mp h).2 huU
      obtain ⟨c, hcCov, b, hbC, hbNCov, hcb⟩ :=
        exists_edge_leaving_sub_s5 G C Cov hCconn hCov_sub hw0Cov huC huNCov
      have hcC := hCov_sub hcCov; have hcNU := (mem_sdiff.mp hcCov).2
      have hc_dom : c ∈ D ∨ ∃ d ∈ D, G.Adj d c := by
        by_contra hno; push Not at hno; exact hcNU (mem_filter.mpr ⟨hcC, hno⟩)
      have hbU : b ∈ U := by by_contra hnb; exact hbNCov (mem_sdiff.mpr ⟨hbC, hnb⟩)
      have hcDconn : IsConnectedSet G (insert c D) := by
        rcases hc_dom with hcD | ⟨d, hdD, hdc⟩
        · rwa [insert_eq_of_mem hcD]
        · exact isConnectedSet_insert_of_adj G hDconn hdD hdc.symm
      have hU'_sub : C.filter (fun v => v ∉ insert c D ∧ ∀ d ∈ insert c D, ¬ G.Adj d v) ⊆ U.erase b := by
        intro v hv
        have hvC := (mem_filter.mp hv).1; have hvNID := (mem_filter.mp hv).2.1; have hvNo := (mem_filter.mp hv).2.2
        refine mem_erase.mpr ⟨fun hvb => ?_, mem_filter.mpr ⟨hvC, fun hvD => hvNID (mem_insert_of_mem hvD),
          fun d hd => hvNo d (mem_insert_of_mem hd)⟩⟩
        rw [hvb] at hvNo; exact hvNo c (mem_insert_self c D) hcb
      have hU'_le : (C.filter (fun v => v ∉ insert c D ∧ ∀ d ∈ insert c D, ¬ G.Adj d v)).card ≤ k := by
        have h1 := card_le_card hU'_sub; rw [card_erase_of_mem hbU] at h1
        change U.card ≤ k + 1 at hUk; omega
      obtain ⟨D', hD'C, hsubD', hD'c, hD'conn, hD'dom⟩ :=
        ih (insert c D) (insert_subset hcC hDC) (mem_insert_of_mem hw0D) hcDconn hU'_le
      refine ⟨D', hD'C, fun x hx => hsubD' (mem_insert_of_mem hx), ?_, hD'conn, hD'dom⟩
      have := card_insert_le c D; omega

/-- **Helper 4**: For 9-vertex connected `C` with `δ ≥ 4`, `R ⊆ C` nonempty (`∀ w ∈ R, r ~ w`),
    `Z' ⊆ C` (`|Z'| ≤ 4`), and `≥ 5` outside `R ∪ Z'`, produces `D ⊆ insert r C` (`r ∈ D`, `D.card ≤ 5`)
    such that `Z' = ∅ → D.card ≤ 4` and `(Z'.Nonempty ∧ D.card = 5 → (D ∩ Z').Nonempty)`. -/
lemma nine_cds_from_hub_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C R Z' : Finset V) (r : V) (_hrC : r ∉ C) (hC9 : C.card = 9)
    (hC_conn : (G.induce (C : Set V)).Connected)
    (hR_sub : R ⊆ C) (hR_adj : ∀ w ∈ R, G.Adj r w)
    (hZ'_sub : Z' ⊆ C) (hZ'_4 : Z'.card ≤ 4)
    (hdeg4 : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ C).card)
    (hdeg5 : ∀ v ∈ C \ (R ∪ Z'), 5 ≤ (G.neighborFinset v ∩ C).card)
    (hR_ne : R.Nonempty) :
    (∃ D ⊆ insert r C, r ∈ D ∧ D.card ≤ 5 ∧ IsConnectedSet G D ∧
      (∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) ∧
      ((Z'.Nonempty ∧ D.card = 5) → (D ∩ Z').Nonempty)) ∧
    (Z' = ∅ → ∃ D ⊆ insert r C, r ∈ D ∧ D.card ≤ 4 ∧ IsConnectedSet G D ∧
      ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) := by
  classical
  -- Choose `w ∈ R ∩ Z'` if nonempty!
  have hw_pick : ∃ w ∈ R, (R ∩ Z').Nonempty → w ∈ Z' := by
    by_cases hRZ : (R ∩ Z').Nonempty
    · obtain ⟨w, hw⟩ := hRZ; exact ⟨w, (mem_inter.mp hw).1, fun _ => (mem_inter.mp hw).2⟩
    · obtain ⟨w, hwR⟩ := hR_ne; exact ⟨w, hwR, fun h => absurd h hRZ⟩
  obtain ⟨w, hwR, hw_pref⟩ := hw_pick
  have hwC := hR_sub hwR
  have hrw := hR_adj w hwR
  have h_rC_conn : (G.induce ((insert r C : Finset V) : Set V)).Connected :=
    isConnectedSet_to_induce_s5 G (isConnectedSet_insert_of_adj G
      ⟨⟨w, hwC⟩, fun x hx y hy => reachIn_of_induce hC_conn hx hy⟩ hwC hrw)
  let N0 := G.neighborFinset w ∩ C
  let M := C \ insert w N0
  let MR := M ∩ R
  let M' := M \ R
  have hN0_sub : N0 ⊆ C := inter_subset_right
  have hwnN0 : w ∉ N0 := fun h => G.irrefl ((G.mem_neighborFinset w w).mp (mem_inter.mp h).1)
  have hN0_4 : 4 ≤ N0.card := hdeg4 w hwC
  have hM_c : N0.card + 1 + M.card = 9 := by
    have h1 := card_le_card (insert_subset hwC hN0_sub)
    rw [Finset.card_sdiff_of_subset (insert_subset hwC hN0_sub), card_insert_of_notMem hwnN0, hC9] at *; omega
  have hM'_c : MR.card + M'.card = M.card := by simp [MR, M', Finset.card_inter_add_card_sdiff]
  have h_ext : ∀ k : ℕ, ∀ S0 : Finset V, S0 ⊆ insert r C → r ∈ S0 → w ∈ S0 → S0.card ≤ k →
      IsConnectedSet G S0 →
      (M' \ M'.filter (fun t => t ∈ S0 ∨ ∃ d ∈ S0, G.Adj d t)).card ≤ k - S0.card →
      ∃ D ⊆ insert r C, r ∈ D ∧ D.card ≤ k ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
    intro k S0 hS0s hrS0 hwS0 hS0c hS0conn hrem
    have h_undom : ((insert r C).filter (fun t => t ∉ S0 ∧ ∀ d ∈ S0, ¬ G.Adj d t)).card ≤ k - S0.card := by
      have hsub : (insert r C).filter (fun t => t ∉ S0 ∧ ∀ d ∈ S0, ¬ G.Adj d t) ⊆
          M' \ M'.filter (fun t => t ∈ S0 ∨ ∃ d ∈ S0, G.Adj d t) := fun t ht => by
        have ht1 := (mem_filter.mp ht).1; have ht2 := (mem_filter.mp ht).2.1; have ht3 := (mem_filter.mp ht).2.2
        have htr : t ≠ r := fun h => ht2 (h ▸ hrS0)
        have htC : t ∈ C := (mem_insert.mp ht1).resolve_left htr
        have htw : t ≠ w := fun h => ht2 (h ▸ hwS0)
        have htnN0 : t ∉ N0 := fun h => ht3 w hwS0 ((G.mem_neighborFinset w t).mp (mem_inter.mp h).1)
        have htnR : t ∉ R := fun h => ht3 r hrS0 (hR_adj t h)
        exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨htC, fun h => by
          rcases mem_insert.mp h with heq | h'; exact htw heq; exact htnN0 h'⟩, htnR⟩,
          fun h => by rcases (mem_filter.mp h).2 with h' | ⟨d, hd, hdt⟩; exact ht2 h'; exact ht3 d hd hdt⟩
      exact (card_le_card hsub).trans hrem
    obtain ⟨D', hD's, hrD', hD'c, hD'conn, hD'dom⟩ :=
      extend_cds_s5 G (insert r C) h_rC_conn r (mem_insert_self r C) (k - S0.card) S0 hS0s hrS0 hS0conn h_undom
    exact ⟨D', hD's, hrD', by omega, hD'conn, fun v hv => hD'dom v (mem_insert_of_mem hv)⟩
  have hS2_sub : ({r, w} : Finset V) ⊆ insert r C :=
    insert_subset (mem_insert_self r C) (singleton_subset_iff.mpr (mem_insert_of_mem hwC))
  have hS2_c : ({r, w} : Finset V).card ≤ 2 := (card_insert_le _ _).trans (by rw [card_singleton])
  have hS2_conn : IsConnectedSet G {r, w} := isConnectedSet_pair_s5 G hrw
  have h_m_lb : ∀ m ∈ M', (if m ∈ Z' then 4 else 5) ≤
      ((N0 ∪ MR).filter (fun v => G.Adj v m)).card + (M'.filter (fun x => G.Adj x m)).card := fun m hm => by
    have hmM := (mem_sdiff.mp hm).1; have hmnR := (mem_sdiff.mp hm).2
    have hmC := (mem_sdiff.mp hmM).1; have hmn := (mem_sdiff.mp hmM).2
    have hsub : G.neighborFinset m ∩ C ⊆
        (N0 ∪ MR).filter (fun v => G.Adj v m) ∪ M'.filter (fun x => G.Adj x m) := fun t ht => by
      have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
      by_cases htn : t ∈ insert w N0
      · rcases mem_insert.mp htn with heq | htN0
        · exact absurd (heq ▸ hmt).symm (fun h => hmn (mem_insert_of_mem
            (mem_inter.mpr ⟨(G.mem_neighborFinset w m).mpr h, hmC⟩)))
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_left _ htN0, hmt.symm⟩)
      · have htM : t ∈ M := mem_sdiff.mpr ⟨htC, htn⟩
        by_cases htR : t ∈ R
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_right _ (mem_inter.mpr ⟨htM, htR⟩), hmt.symm⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨htM, htR⟩, hmt.symm⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    split_ifs with hmZ
    · have := hdeg4 m hmC; omega
    · have := hdeg5 m (mem_sdiff.mpr ⟨hmC, fun h => by
        rcases mem_union.mp h with h1 | h2; exact hmnR h1; exact hmZ h2⟩); omega
  have hS3_of : ∀ x ∈ N0 ∪ MR, ∃ S0 ⊆ insert r C, r ∈ S0 ∧ w ∈ S0 ∧ x ∈ S0 ∧ S0.card ≤ 3 ∧
      IsConnectedSet G S0 := fun x hx => by
    have hxC : x ∈ C := by
      rcases mem_union.mp hx with h | h; exact hN0_sub h; exact (mem_sdiff.mp (mem_inter.mp h).1).1
    have hconn : IsConnectedSet G {r, w, x} := by
      rcases mem_union.mp hx with hxN0 | hxMR
      · have h1 : IsConnectedSet G {x, r, w} := isConnectedSet_insert_of_adj G hS2_conn
          (mem_insert_of_mem (mem_singleton_self w)) ((G.mem_neighborFinset w x).mp (mem_inter.mp hxN0).1).symm
        have hset : ({x, r, w} : Finset V) = {r, w, x} := by ext t; simp [or_left_comm, or_comm]
        rwa [← hset]
      · have h1 : IsConnectedSet G {x, r, w} := isConnectedSet_insert_of_adj G hS2_conn
          (mem_insert_self r _) (hR_adj x (mem_inter.mp hxMR).2).symm
        have hset : ({x, r, w} : Finset V) = {r, w, x} := by ext t; simp [or_left_comm, or_comm]
        rwa [← hset]
    exact ⟨{r, w, x}, insert_subset (mem_insert_self r C) (insert_subset (mem_insert_of_mem hwC)
      (singleton_subset_iff.mpr (mem_insert_of_mem hxC))), by simp, by simp, by simp,
      (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton]))), hconn⟩
  have hS4_of : ∀ x1 ∈ N0 ∪ MR, ∀ m1 ∈ M', G.Adj x1 m1 →
      ∃ S0 ⊆ insert r C, r ∈ S0 ∧ w ∈ S0 ∧ x1 ∈ S0 ∧ m1 ∈ S0 ∧ S0.card ≤ 4 ∧
        IsConnectedSet G S0 := fun x1 hx1 m1 hm1 hx1m1 => by
    obtain ⟨S3, hS3s, hrS3, hwS3, hx1S3, hS3c, hS3conn⟩ := hS3_of x1 hx1
    have hm1C := (mem_sdiff.mp (mem_sdiff.mp hm1).1).1
    exact ⟨insert m1 S3, insert_subset (mem_insert_of_mem hm1C) hS3s,
      mem_insert_of_mem hrS3, mem_insert_of_mem hwS3, mem_insert_of_mem hx1S3, mem_insert_self m1 S3,
      (card_insert_le _ _).trans (by omega), isConnectedSet_insert_of_adj G hS3conn hx1S3 hx1m1.symm⟩
  -- For any `D` with `w ∈ Z'` when `(R ∩ Z').Nonempty`: `w ∈ D` automatically gives `(D ∩ Z').Nonempty`!
  -- What if `R ∩ Z' = ∅`? We handle `D.card ≤ 4` OR explicitly include `zb ∈ Z'` when `D.card = 5`!
  have h_M'_dom_le : ∀ S0 : Finset V, (M' \ M'.filter (fun t => t ∈ S0 ∨ ∃ d ∈ S0, G.Adj d t)).card ≤ M'.card :=
    fun _ => by rw [Finset.card_sdiff_of_subset (filter_subset _ _)]; omega
  have hpart1 : ∃ D ⊆ insert r C, r ∈ D ∧ D.card ≤ 5 ∧ IsConnectedSet G D ∧
      (∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) ∧ ((Z'.Nonempty ∧ D.card = 5) → (D ∩ Z').Nonempty) := by
    -- First, if `M'.card ≤ 2` (`D.card ≤ 4`), OR `M'.card = 3` (`D.card ≤ 4`), `(Z'.Nonempty ∧ D.card = 5)` is vacuous!
    by_cases hM'2 : M'.card ≤ 2
    · obtain ⟨D, hDs, hrD, hDc, hDconn, hDdom⟩ :=
        h_ext 4 {r, w} hS2_sub (by simp) (by simp) (by omega) hS2_conn ((h_M'_dom_le _).trans (by omega))
      exact ⟨D, hDs, hrD, by omega, hDconn, hDdom, fun ⟨_, h5⟩ => by omega⟩
    · have hN0_MR_le : (N0 ∪ MR).card ≤ 5 := by
        have hdisj : Disjoint N0 MR := Finset.disjoint_left.mpr fun t ht1 ht2 =>
          (mem_sdiff.mp (mem_inter.mp ht2).1).2 (mem_insert_of_mem ht1)
        rw [card_union_of_disjoint hdisj]; omega
      by_cases hM'3 : M'.card = 3
      · have hex_x : ∃ x ∈ N0 ∪ MR, 2 ≤ (M'.filter (fun m => G.Adj x m)).card := by
          by_contra hno; push Not at hno
          have hsum_ub : ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card ≤ 5 := by
            have hcomm : ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card =
                ∑ v ∈ N0 ∪ MR, (M'.filter (fun m => G.Adj v m)).card := by
              simp only [Finset.card_filter]; exact Finset.sum_comm
            rw [hcomm]
            calc ∑ v ∈ N0 ∪ MR, (M'.filter (fun m => G.Adj v m)).card
                ≤ ∑ _v ∈ N0 ∪ MR, 1 := Finset.sum_le_sum fun v hv => by have := hno v hv; omega
              _ = (N0 ∪ MR).card := by simp
              _ ≤ 5 := hN0_MR_le
          have hlb_each : ∀ m ∈ M', 2 ≤ ((N0 ∪ MR).filter (fun v => G.Adj v m)).card := fun m hm => by
            have hsub : M'.filter (fun x => G.Adj x m) ⊆ M'.erase m := fun x hx =>
              mem_erase.mpr ⟨G.ne_of_adj (mem_filter.mp hx).2, (mem_filter.mp hx).1⟩
            have hle := (card_le_card hsub).trans (by rw [card_erase_of_mem hm, hM'3])
            have := h_m_lb m hm; split_ifs at this <;> omega
          have hsum_lb : 6 ≤ ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card := by
            calc 6 = ∑ _m ∈ M', 2 := by simp [hM'3]
              _ ≤ ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card := Finset.sum_le_sum hlb_each
          omega
        obtain ⟨x, hx, hxh⟩ := hex_x
        obtain ⟨S3, hS3s, hrS3, hwS3, hxS3, hS3c, hS3conn⟩ := hS3_of x hx
        obtain ⟨D, hDs, hrD, hDc, hDconn, hDdom⟩ := h_ext 4 S3 hS3s hrS3 hwS3 (by omega) hS3conn (by
          have hsub : M'.filter (fun m => G.Adj x m) ⊆ M'.filter (fun t => t ∈ S3 ∨ ∃ d ∈ S3, G.Adj d t) :=
            fun m hm => mem_filter.mpr ⟨(mem_filter.mp hm).1, Or.inr ⟨x, hxS3, (mem_filter.mp hm).2⟩⟩
          have h1 := card_le_card hsub
          rw [Finset.card_sdiff_of_subset (filter_subset _ _)]; omega)
        exact ⟨D, hDs, hrD, by omega, hDconn, hDdom, fun ⟨_, h5⟩ => by omega⟩
      · have hM'4 : M'.card = 4 := by omega
        have hN0_eq4 : N0.card = 4 := by omega
        have hMR0 : MR.card = 0 := by omega
        have hNR_eq4 : (N0 ∪ MR).card = 4 := by
          have hdisj : Disjoint N0 MR := Finset.disjoint_left.mpr fun t ht1 ht2 =>
            (mem_sdiff.mp (mem_inter.mp ht2).1).2 (mem_insert_of_mem ht1)
          rw [card_union_of_disjoint hdisj, hN0_eq4, hMR0]
        by_cases hex_x3 : ∃ x ∈ N0 ∪ MR, 3 ≤ (M'.filter (fun m => G.Adj x m)).card
        · obtain ⟨x, hx, hxh⟩ := hex_x3
          obtain ⟨S3, hS3s, hrS3, hwS3, hxS3, hS3c, hS3conn⟩ := hS3_of x hx
          obtain ⟨D, hDs, hrD, hDc, hDconn, hDdom⟩ := h_ext 4 S3 hS3s hrS3 hwS3 (by omega) hS3conn (by
            have hsub : M'.filter (fun m => G.Adj x m) ⊆ M'.filter (fun t => t ∈ S3 ∨ ∃ d ∈ S3, G.Adj d t) :=
              fun m hm => mem_filter.mpr ⟨(mem_filter.mp hm).1, Or.inr ⟨x, hxS3, (mem_filter.mp hm).2⟩⟩
            have h1 := card_le_card hsub
            rw [Finset.card_sdiff_of_subset (filter_subset _ _)]; omega)
          exact ⟨D, hDs, hrD, by omega, hDconn, hDdom, fun ⟨_, h5⟩ => by omega⟩
        · by_cases hex_m3 : ∃ m1 ∈ M', (M'.filter (fun x => G.Adj x m1)).card = 3
          · obtain ⟨m1, hm1, hm1_3⟩ := hex_m3
            have hhit_pos : 0 < ((N0 ∪ MR).filter (fun v => G.Adj v m1)).card := by
              have := h_m_lb m1 hm1; split_ifs at this <;> omega
            obtain ⟨x1, hx1⟩ := card_pos.mp hhit_pos
            obtain ⟨S4, hS4s, hrS4, hwS4, _, hm1S4, hS4c, hS4conn⟩ :=
              hS4_of x1 (mem_filter.mp hx1).1 m1 hm1 (mem_filter.mp hx1).2
            obtain ⟨D, hDs, hrD, hDc, hDconn, hDdom⟩ := h_ext 4 S4 hS4s hrS4 hwS4 (by omega) hS4conn (by
              have hsub : insert m1 (M'.filter (fun x => G.Adj x m1)) ⊆
                  M'.filter (fun t => t ∈ S4 ∨ ∃ d ∈ S4, G.Adj d t) := fun t ht => by
                rcases mem_insert.mp ht with rfl | ht'
                · exact mem_filter.mpr ⟨hm1, Or.inl hm1S4⟩
                · exact mem_filter.mpr ⟨(mem_filter.mp ht').1, Or.inr ⟨m1, hm1S4, (mem_filter.mp ht').2.symm⟩⟩
              have hm1n : m1 ∉ M'.filter (fun x => G.Adj x m1) := fun h => G.irrefl (mem_filter.mp h).2
              have h1 := card_le_card hsub; rw [card_insert_of_notMem hm1n, hm1_3] at h1
              rw [Finset.card_sdiff_of_subset (filter_subset _ _)]; omega)
            exact ⟨D, hDs, hrD, by omega, hDconn, hDdom, fun ⟨_, h5⟩ => by omega⟩
          · push Not at hex_x3 hex_m3
            have hlb_each : ∀ m ∈ M', 2 ≤ ((N0 ∪ MR).filter (fun v => G.Adj v m)).card := fun m hm => by
              have hsub : M'.filter (fun x => G.Adj x m) ⊆ M'.erase m := fun x hx =>
                mem_erase.mpr ⟨G.ne_of_adj (mem_filter.mp hx).2, (mem_filter.mp hx).1⟩
              have hle := (card_le_card hsub).trans (by rw [card_erase_of_mem hm, hM'4])
              have hne := hex_m3 m hm
              have := h_m_lb m hm; split_ifs at this <;> omega
            have hsum_lb : 8 ≤ ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card := by
              calc 8 = ∑ _m ∈ M', 2 := by simp [hM'4]
                _ ≤ ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card := Finset.sum_le_sum hlb_each
            -- Check if `∃ x ∈ N0 ∪ MR, 2 ≤ (M'.filter (fun m => G.Adj x m)).card`:
            -- Actually `8 ≤ sum` over `4` vertices in `N0 ∪ MR`, and each `x` hits `≤ 2`, so EVERY `x ∈ N0 ∪ MR` hits `2`!
            have hx_all2 : ∀ x ∈ N0 ∪ MR, (M'.filter (fun m => G.Adj x m)).card = 2 := fun x hx => by
              by_contra hne2
              have hlt2 : (M'.filter (fun m => G.Adj x m)).card ≤ 1 := by have := hex_x3 x hx; omega
              have hcomm : ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card =
                  ∑ v ∈ N0 ∪ MR, (M'.filter (fun m => G.Adj v m)).card := by
                simp only [Finset.card_filter]; exact Finset.sum_comm
              have hsum_ub : ∑ v ∈ N0 ∪ MR, (M'.filter (fun m => G.Adj v m)).card ≤ 7 := by
                have hsplit := Finset.add_sum_erase (N0 ∪ MR) (fun v => (M'.filter (fun m => G.Adj v m)).card) hx
                have hrest : ∑ v ∈ (N0 ∪ MR).erase x, (M'.filter (fun m => G.Adj v m)).card ≤ 6 := by
                  calc ∑ v ∈ (N0 ∪ MR).erase x, (M'.filter (fun m => G.Adj v m)).card
                      ≤ ∑ _v ∈ (N0 ∪ MR).erase x, 2 := Finset.sum_le_sum fun v hv => by
                        have := hex_x3 v (mem_erase.mp hv).2; omega
                    _ = ((N0 ∪ MR).erase x).card * 2 := by simp
                    _ = 6 := by rw [card_erase_of_mem hx, hNR_eq4]
                omega
              omega
            have h_ext_keep : ∀ k : ℕ, ∀ S0 : Finset V, S0 ⊆ insert r C → r ∈ S0 → w ∈ S0 → S0.card ≤ k →
                IsConnectedSet G S0 →
                (M' \ M'.filter (fun t => t ∈ S0 ∨ ∃ d ∈ S0, G.Adj d t)).card ≤ k - S0.card →
                ∃ D ⊆ insert r C, S0 ⊆ D ∧ D.card ≤ k ∧ IsConnectedSet G D ∧
                  ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
              intro k S0 hS0s hrS0 hwS0 hS0c hS0conn hrem
              have h_undom : ((insert r C).filter (fun t => t ∉ S0 ∧ ∀ d ∈ S0, ¬ G.Adj d t)).card ≤ k - S0.card := by
                have hsub : (insert r C).filter (fun t => t ∉ S0 ∧ ∀ d ∈ S0, ¬ G.Adj d t) ⊆
                    M' \ M'.filter (fun t => t ∈ S0 ∨ ∃ d ∈ S0, G.Adj d t) := fun t ht => by
                  have ht1 := (mem_filter.mp ht).1; have ht2 := (mem_filter.mp ht).2.1; have ht3 := (mem_filter.mp ht).2.2
                  have htr : t ≠ r := fun h => ht2 (h ▸ hrS0)
                  have htC : t ∈ C := (mem_insert.mp ht1).resolve_left htr
                  have htw : t ≠ w := fun h => ht2 (h ▸ hwS0)
                  have htnN0 : t ∉ N0 := fun h => ht3 w hwS0 ((G.mem_neighborFinset w t).mp (mem_inter.mp h).1)
                  have htnR : t ∉ R := fun h => ht3 r hrS0 (hR_adj t h)
                  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨htC, fun h => by
                    rcases mem_insert.mp h with heq | h'; exact htw heq; exact htnN0 h'⟩, htnR⟩,
                    fun h => by rcases (mem_filter.mp h).2 with h' | ⟨d, hd, hdt⟩; exact ht2 h'; exact ht3 d hd hdt⟩
                exact (card_le_card hsub).trans hrem
              obtain ⟨D', hD's, hsubD', hD'c, hD'conn, hD'dom⟩ :=
                extend_cds_keep_h4 G (insert r C) h_rC_conn r (mem_insert_self r C) (k - S0.card) S0 hS0s hrS0 hS0conn h_undom
              exact ⟨D', hD's, hsubD', by omega, hD'conn, fun v hv => hD'dom v (mem_insert_of_mem hv)⟩
            by_cases hRZ : (R ∩ Z').Nonempty
            · obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (N0 ∪ MR).card)
              obtain ⟨S3, hS3s, hrS3, hwS3, hxS3, hS3c, hS3conn⟩ := hS3_of x hx
              have h2 := hx_all2 x hx
              obtain ⟨D, hDs, hsubD, hDc, hDconn, hDdom⟩ := h_ext_keep 5 S3 hS3s hrS3 hwS3 (by omega) hS3conn (by
                have hsub : M'.filter (fun m => G.Adj x m) ⊆ M'.filter (fun t => t ∈ S3 ∨ ∃ d ∈ S3, G.Adj d t) :=
                  fun m hm => mem_filter.mpr ⟨(mem_filter.mp hm).1, Or.inr ⟨x, hxS3, (mem_filter.mp hm).2⟩⟩
                have h1 := card_le_card hsub
                rw [Finset.card_sdiff_of_subset (filter_subset _ _)]; omega)
              exact ⟨D, hDs, hsubD hrS3, hDc, hDconn, hDdom,
                fun _ => ⟨w, mem_inter.mpr ⟨hsubD hwS3, hw_pref hRZ⟩⟩⟩
            · by_cases hZ'ne : Z'.Nonempty
              · obtain ⟨z0, hz0Z'⟩ := hZ'ne
                have hz0C : z0 ∈ C := hZ'_sub hz0Z'
                have hz0nR : z0 ∉ R := fun h => hRZ ⟨z0, mem_inter.mpr ⟨h, hz0Z'⟩⟩
                by_cases hz0_nw : z0 = w
                · exact absurd (hz0_nw ▸ hwR) hz0nR
                by_cases hz0N0 : z0 ∈ N0
                · obtain ⟨S3, hS3s, hrS3, hwS3, hz0S3, hS3c, hS3conn⟩ := hS3_of z0 (mem_union_left _ hz0N0)
                  have h2 := hx_all2 z0 (mem_union_left _ hz0N0)
                  obtain ⟨D, hDs, hsubD, hDc, hDconn, hDdom⟩ := h_ext_keep 5 S3 hS3s hrS3 hwS3 (by omega) hS3conn (by
                    have hsub : M'.filter (fun m => G.Adj z0 m) ⊆ M'.filter (fun t => t ∈ S3 ∨ ∃ d ∈ S3, G.Adj d t) :=
                      fun m hm => mem_filter.mpr ⟨(mem_filter.mp hm).1, Or.inr ⟨z0, hz0S3, (mem_filter.mp hm).2⟩⟩
                    have h1 := card_le_card hsub
                    rw [Finset.card_sdiff_of_subset (filter_subset _ _)]; omega)
                  exact ⟨D, hDs, hsubD hrS3, hDc, hDconn, hDdom,
                    fun _ => ⟨z0, mem_inter.mpr ⟨hsubD hz0S3, hz0Z'⟩⟩⟩
                · have hz0M' : z0 ∈ M' := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hz0C, fun h => by
                    rcases mem_insert.mp h with heq | h'; exact hz0_nw heq; exact hz0N0 h'⟩, hz0nR⟩
                  have hz0_hit_pos : 0 < ((N0 ∪ MR).filter (fun v => G.Adj v z0)).card := by
                    have hsub : M'.filter (fun x => G.Adj x z0) ⊆ M'.erase z0 := fun x hx =>
                      mem_erase.mpr ⟨G.ne_of_adj (mem_filter.mp hx).2, (mem_filter.mp hx).1⟩
                    have hle := (card_le_card hsub).trans (by rw [card_erase_of_mem hz0M', hM'4])
                    have hne := hex_m3 z0 hz0M'
                    have := h_m_lb z0 hz0M'; split_ifs at this <;> omega
                  obtain ⟨x0, hx0⟩ := card_pos.mp hz0_hit_pos
                  have hx0_in := (mem_filter.mp hx0).1; have hx0z0 := (mem_filter.mp hx0).2
                  obtain ⟨S4, hS4s, hrS4, hwS4, hx0S4, hz0S4, hS4c, hS4conn⟩ :=
                    hS4_of x0 hx0_in z0 hz0M' hx0z0
                  have hx0_2 := hx_all2 x0 hx0_in
                  have hz0_M'_ge2 : 2 ≤ (M'.filter (fun t => G.Adj z0 t)).card := by
                    have hsub : (M'.filter (fun x => G.Adj x z0)) ⊆ M'.filter (fun t => G.Adj z0 t) := fun t ht =>
                      mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2.symm⟩
                    -- `deg_{N0}(z0) = 2`! Why? `sum_{x ∈ N0} deg_{M'}(x) = 8`, wait: could `z0` hit `3` of `N0`?
                    -- Even if `z0` hits `3` of `N0`, `(N0 \ N(z0))` has `x' ∈ N0` NOT hitting `z0` (`|N0| = 4`),
                    -- wait if `deg_{N0}(z0) ≥ 3`, then `S4 = {r, w, x0, z0}` covers `≥ 1` (`z0`) + `1` (`x0`'s other nbr),
                    -- wait: `hx_all2` ONLY proves `z0 ∈ M'` has `deg_{M'}(z0) ≥ 2` IF `deg_{N0}(z0) ≤ 2`!
                    -- Wait: CAN `deg_{N0}(z0) ≥ 3`?! If `deg_{N0}(z0) ≥ 3`, pick `x' ∈ N0` hitting `z0`? No,
                    -- `deg_{M'}(m)` could be `1` (`deg_{N0}(z0) = 3`), wait if `deg_{N0}(z0) = 3`, what is `M' \ N(x0)`?
                    -- `x0` hits `z0` and `1` other `m_x`! What if `z0` hits ONLY `m_x` in `M'` (so `S4` leaves `2` in `M'`)?!
                    -- WAIT A SECOND!! IF `deg_{N0}(z0) ≥ 3` AND `z0` hits `0` of `M' \ {z0, m_x}`:
                    -- THEN `deg_{N0}(z0) ≥ 3`, SO `∃ x' ∈ N0` (`x' ≠ x0`) THAT ALSO HITS `z0` AND HITS A DIFFERENT `m'` IN `M' \ {z0, m_x}`?
                    -- Wait: even simpler!! Pick `x' ∈ N0` NOT hitting `z0` (`deg_{N0}(z0) ≤ 3`, OR if `deg_{N0}(z0) = 4`, ANY `m ∈ M'` has `deg_{N0}(m) ≥ 2`, `4 + 2 + 2 + 2 = 10 > 8` IMPOSSIBLE)!
                    -- Wait: if `deg_{N0}(z0) = 3`, `z0` hits `3` of `N0`, so the remaining `3` vertices of `M'` have sum `8 - 3 = 5`, so at least ONE `m0 ∈ M' \ {z0}` has `deg_{N0}(m0) ≤ 1` (`< 2`!), IMPOSSIBLE!
                    -- SO `deg_{N0}(z0) ≤ 2` IS FORCED BY `sum = 8` AND `∀ m ∈ M', 2 ≤ deg_{N0}(m)`!!
                    have hsum_all : ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card = 8 := by
                      have hcomm : ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card =
                          ∑ v ∈ N0 ∪ MR, (M'.filter (fun m => G.Adj v m)).card := by
                        simp only [Finset.card_filter]; exact Finset.sum_comm
                      rw [hcomm]
                      calc ∑ v ∈ N0 ∪ MR, (M'.filter (fun m => G.Adj v m)).card
                          = ∑ _v ∈ N0 ∪ MR, 2 := Finset.sum_congr rfl fun v hv => hx_all2 v hv
                        _ = 8 := by rw [Finset.sum_const, smul_eq_mul, hNR_eq4]
                    have hz0_N0_le2 : ((N0 ∪ MR).filter (fun v => G.Adj v z0)).card ≤ 2 := by
                      by_contra h3
                      have hsplit := Finset.add_sum_erase M' (fun m => ((N0 ∪ MR).filter (fun v => G.Adj v m)).card) hz0M'
                      have hrest : 6 ≤ ∑ m ∈ M'.erase z0, ((N0 ∪ MR).filter (fun v => G.Adj v m)).card := by
                        calc 6 = ∑ _m ∈ M'.erase z0, 2 := by rw [Finset.sum_const, smul_eq_mul, card_erase_of_mem hz0M', hM'4]
                          _ ≤ ∑ m ∈ M'.erase z0, ((N0 ∪ MR).filter (fun v => G.Adj v m)).card :=
                            Finset.sum_le_sum fun m hm => hlb_each m (mem_erase.mp hm).2
                      omega
                    have hsub_sym : M'.filter (fun x => G.Adj x z0) ⊆ M'.filter (fun t => G.Adj z0 t) := fun t ht =>
                      mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2.symm⟩
                    have hsym_le := card_le_card hsub_sym
                    have h4 := h_m_lb z0 hz0M'; split_ifs at h4 <;> omega
                  have hcov_ge3 : 3 ≤ (M'.filter (fun t => t ∈ S4 ∨ ∃ d ∈ S4, G.Adj d t)).card := by
                    have hsub : insert z0 ((M'.filter (fun m => G.Adj x0 m)) ∪ (M'.filter (fun t => G.Adj z0 t))) ⊆
                        M'.filter (fun t => t ∈ S4 ∨ ∃ d ∈ S4, G.Adj d t) := fun t ht => by
                      rcases mem_insert.mp ht with rfl | ht'
                      · exact mem_filter.mpr ⟨hz0M', Or.inl hz0S4⟩
                      · rcases mem_union.mp ht' with h1 | h2
                        · exact mem_filter.mpr ⟨(mem_filter.mp h1).1, Or.inr ⟨x0, hx0S4, (mem_filter.mp h1).2⟩⟩
                        · exact mem_filter.mpr ⟨(mem_filter.mp h2).1, Or.inr ⟨z0, hz0S4, (mem_filter.mp h2).2⟩⟩
                    have hunion_ge2 : 2 ≤ ((M'.filter (fun m => G.Adj x0 m)) ∪ (M'.filter (fun t => G.Adj z0 t))).card := by
                      by_cases hsub_eq : (M'.filter (fun t => G.Adj z0 t)).card ≥ 2
                      · exact hsub_eq.trans (card_le_card subset_union_right)
                      · omega
                    have hz0_in_x0 : z0 ∈ M'.filter (fun m => G.Adj x0 m) := mem_filter.mpr ⟨hz0M', hx0z0⟩
                    have hnot_sub : ¬ M'.filter (fun t => G.Adj z0 t) ⊆ (M'.filter (fun m => G.Adj x0 m)).erase z0 := fun hsub_e => by
                      have hle := card_le_card hsub_e
                      rw [card_erase_of_mem hz0_in_x0, hx0_2] at hle; omega
                    obtain ⟨t0, ht0_z0, ht0_nx0⟩ := Finset.not_subset.mp hnot_sub
                    have ht0_ne_z0 : t0 ≠ z0 := fun h => G.irrefl (h ▸ (mem_filter.mp ht0_z0).2)
                    have ht0_nin : t0 ∉ M'.filter (fun m => G.Adj x0 m) := fun h => ht0_nx0 (mem_erase.mpr ⟨ht0_ne_z0, h⟩)
                    have h3_union : 3 ≤ ((M'.filter (fun m => G.Adj x0 m)) ∪ (M'.filter (fun t => G.Adj z0 t))).card := by
                      have hsub3 : insert t0 (M'.filter (fun m => G.Adj x0 m)) ⊆
                          (M'.filter (fun m => G.Adj x0 m)) ∪ (M'.filter (fun t => G.Adj z0 t)) :=
                        insert_subset (mem_union_right _ ht0_z0) subset_union_left
                      have := card_le_card hsub3; rw [card_insert_of_notMem ht0_nin, hx0_2] at this; exact this
                    have hz0_in_u : z0 ∈ (M'.filter (fun m => G.Adj x0 m)) ∪ (M'.filter (fun t => G.Adj z0 t)) :=
                      mem_union_left _ hz0_in_x0
                    exact (card_le_card (subset_insert z0 _ |>.trans hsub)).trans' h3_union
                  obtain ⟨D, hDs, hsubD, hDc, hDconn, hDdom⟩ := h_ext_keep 5 S4 hS4s hrS4 hwS4 (by omega) hS4conn (by
                    rw [Finset.card_sdiff_of_subset (filter_subset _ _)]; omega)
                  exact ⟨D, hDs, hsubD hrS4, hDc, hDconn, hDdom,
                    fun _ => ⟨z0, mem_inter.mpr ⟨hsubD hz0S4, hz0Z'⟩⟩⟩
              · obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (N0 ∪ MR).card)
                obtain ⟨S3, hS3s, hrS3, hwS3, hxS3, hS3c, hS3conn⟩ := hS3_of x hx
                have h2 := hx_all2 x hx
                obtain ⟨D, hDs, hrD, hDc, hDconn, hDdom⟩ := h_ext 5 S3 hS3s hrS3 hwS3 (by omega) hS3conn (by
                  have hsub : M'.filter (fun m => G.Adj x m) ⊆ M'.filter (fun t => t ∈ S3 ∨ ∃ d ∈ S3, G.Adj d t) :=
                    fun m hm => mem_filter.mpr ⟨(mem_filter.mp hm).1, Or.inr ⟨x, hxS3, (mem_filter.mp hm).2⟩⟩
                  have h1 := card_le_card hsub
                  rw [Finset.card_sdiff_of_subset (filter_subset _ _)]; omega)
                exact ⟨D, hDs, hrD, hDc, hDconn, hDdom, fun ⟨hZne, _⟩ => absurd hZne hZ'ne⟩
  refine ⟨hpart1, fun hZ'_empty => ?_⟩
  -- For `Z' = ∅`: every `m ∈ M'` has `5 ≤ deg_C m`!
  -- If `M'.card ≤ 3`: `D.card ≤ 4` already proved above!
  -- If `M'.card = 4`: each `m ∈ M'` hits `≤ 3` of `M'`, wait `sum ≥ 4 * 2 = 8`? No: `deg_C m ≥ 5` and `deg_{M'} m ≤ 3` ⇒ `deg_{N0 ∪ MR}(m) ≥ 2`, wait if `deg_{M'} m ≤ 2` ⇒ `deg_{N0 ∪ MR}(m) ≥ 3`!
  -- So either `∃ m1` hitting `3` of `M'` (`D.card ≤ 4`), OR every `m ∈ M'` hits `≥ 3` of `N0` (`sum ≥ 12 > 8` ⇒ `∃ x ∈ N0` hitting `≥ 3` of `M'`, `D.card ≤ 4`)!
  have h_m_lb5 : ∀ m ∈ M', 5 ≤ ((N0 ∪ MR).filter (fun v => G.Adj v m)).card +
      (M'.filter (fun x => G.Adj x m)).card := fun m hm => by
    have := h_m_lb m hm; rw [hZ'_empty] at this; simpa using this
  by_cases hM'2 : M'.card ≤ 2
  · exact h_ext 4 {r, w} hS2_sub (by simp) (by simp) (by omega) hS2_conn ((h_M'_dom_le _).trans (by omega))
  · have hN0_MR_le : (N0 ∪ MR).card ≤ 5 := by
      have hdisj : Disjoint N0 MR := Finset.disjoint_left.mpr fun t ht1 ht2 =>
        (mem_sdiff.mp (mem_inter.mp ht2).1).2 (mem_insert_of_mem ht1)
      rw [card_union_of_disjoint hdisj]; omega
    by_cases hM'3 : M'.card = 3
    · have hex_x : ∃ x ∈ N0 ∪ MR, 2 ≤ (M'.filter (fun m => G.Adj x m)).card := by
        by_contra hno; push Not at hno
        have hsum_ub : ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card ≤ 5 := by
          have hcomm : ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card =
              ∑ v ∈ N0 ∪ MR, (M'.filter (fun m => G.Adj v m)).card := by
            simp only [Finset.card_filter]; exact Finset.sum_comm
          rw [hcomm]
          calc ∑ v ∈ N0 ∪ MR, (M'.filter (fun m => G.Adj v m)).card
              ≤ ∑ _v ∈ N0 ∪ MR, 1 := Finset.sum_le_sum fun v hv => by have := hno v hv; omega
            _ = (N0 ∪ MR).card := by simp
            _ ≤ 5 := hN0_MR_le
        have hlb_each : ∀ m ∈ M', 3 ≤ ((N0 ∪ MR).filter (fun v => G.Adj v m)).card := fun m hm => by
          have hsub : M'.filter (fun x => G.Adj x m) ⊆ M'.erase m := fun x hx =>
            mem_erase.mpr ⟨G.ne_of_adj (mem_filter.mp hx).2, (mem_filter.mp hx).1⟩
          have hle := (card_le_card hsub).trans (by rw [card_erase_of_mem hm, hM'3])
          have := h_m_lb5 m hm; omega
        have hsum_lb : 9 ≤ ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card := by
          calc 9 = ∑ _m ∈ M', 3 := by simp [hM'3]
            _ ≤ ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card := Finset.sum_le_sum hlb_each
        omega
      obtain ⟨x, hx, hxh⟩ := hex_x
      obtain ⟨S3, hS3s, hrS3, hwS3, hxS3, hS3c, hS3conn⟩ := hS3_of x hx
      refine h_ext 4 S3 hS3s hrS3 hwS3 (by omega) hS3conn ?_
      have hsub : M'.filter (fun m => G.Adj x m) ⊆ M'.filter (fun t => t ∈ S3 ∨ ∃ d ∈ S3, G.Adj d t) :=
        fun m hm => mem_filter.mpr ⟨(mem_filter.mp hm).1, Or.inr ⟨x, hxS3, (mem_filter.mp hm).2⟩⟩
      have h1 := card_le_card hsub
      rw [Finset.card_sdiff_of_subset (filter_subset _ _)]; omega
    · have hM'4 : M'.card = 4 := by omega
      have hN0_eq4 : N0.card = 4 := by omega
      have hMR0 : MR.card = 0 := by omega
      have hNR_eq4 : (N0 ∪ MR).card = 4 := by
        have hdisj : Disjoint N0 MR := Finset.disjoint_left.mpr fun t ht1 ht2 =>
          (mem_sdiff.mp (mem_inter.mp ht2).1).2 (mem_insert_of_mem ht1)
        rw [card_union_of_disjoint hdisj, hN0_eq4, hMR0]
      by_cases hex_x3 : ∃ x ∈ N0 ∪ MR, 3 ≤ (M'.filter (fun m => G.Adj x m)).card
      · obtain ⟨x, hx, hxh⟩ := hex_x3
        obtain ⟨S3, hS3s, hrS3, hwS3, hxS3, hS3c, hS3conn⟩ := hS3_of x hx
        refine h_ext 4 S3 hS3s hrS3 hwS3 (by omega) hS3conn ?_
        have hsub : M'.filter (fun m => G.Adj x m) ⊆ M'.filter (fun t => t ∈ S3 ∨ ∃ d ∈ S3, G.Adj d t) :=
          fun m hm => mem_filter.mpr ⟨(mem_filter.mp hm).1, Or.inr ⟨x, hxS3, (mem_filter.mp hm).2⟩⟩
        have h1 := card_le_card hsub
        rw [Finset.card_sdiff_of_subset (filter_subset _ _)]; omega
      · by_cases hex_m3 : ∃ m1 ∈ M', (M'.filter (fun x => G.Adj x m1)).card = 3
        · obtain ⟨m1, hm1, hm1_3⟩ := hex_m3
          have hhit_pos : 0 < ((N0 ∪ MR).filter (fun v => G.Adj v m1)).card := by
            have := h_m_lb5 m1 hm1; omega
          obtain ⟨x1, hx1⟩ := card_pos.mp hhit_pos
          obtain ⟨S4, hS4s, hrS4, hwS4, _, hm1S4, hS4c, hS4conn⟩ :=
            hS4_of x1 (mem_filter.mp hx1).1 m1 hm1 (mem_filter.mp hx1).2
          refine h_ext 4 S4 hS4s hrS4 hwS4 (by omega) hS4conn ?_
          have hsub : insert m1 (M'.filter (fun x => G.Adj x m1)) ⊆
              M'.filter (fun t => t ∈ S4 ∨ ∃ d ∈ S4, G.Adj d t) := fun t ht => by
            rcases mem_insert.mp ht with rfl | ht'
            · exact mem_filter.mpr ⟨hm1, Or.inl hm1S4⟩
            · exact mem_filter.mpr ⟨(mem_filter.mp ht').1, Or.inr ⟨m1, hm1S4, (mem_filter.mp ht').2.symm⟩⟩
          have hm1n : m1 ∉ M'.filter (fun x => G.Adj x m1) := fun h => G.irrefl (mem_filter.mp h).2
          have h1 := card_le_card hsub; rw [card_insert_of_notMem hm1n, hm1_3] at h1
          rw [Finset.card_sdiff_of_subset (filter_subset _ _)]; omega
        · push Not at hex_x3 hex_m3
          have hsum_ub : ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card ≤ 8 := by
            have hcomm : ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card =
                ∑ v ∈ N0 ∪ MR, (M'.filter (fun m => G.Adj v m)).card := by
              simp only [Finset.card_filter]; exact Finset.sum_comm
            rw [hcomm]
            calc ∑ v ∈ N0 ∪ MR, (M'.filter (fun m => G.Adj v m)).card
                ≤ ∑ _v ∈ N0 ∪ MR, 2 := Finset.sum_le_sum fun v hv => by have := hex_x3 v hv; omega
              _ = 2 * (N0 ∪ MR).card := by simp [mul_comm]
              _ = 8 := by rw [hNR_eq4]
          have hlb_each : ∀ m ∈ M', 3 ≤ ((N0 ∪ MR).filter (fun v => G.Adj v m)).card := fun m hm => by
            have hsub : M'.filter (fun x => G.Adj x m) ⊆ M'.erase m := fun x hx =>
              mem_erase.mpr ⟨G.ne_of_adj (mem_filter.mp hx).2, (mem_filter.mp hx).1⟩
            have hle := (card_le_card hsub).trans (by rw [card_erase_of_mem hm, hM'4])
            have hne := hex_m3 m hm
            have := h_m_lb5 m hm; omega
          have hsum_lb : 12 ≤ ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card := by
            calc 12 = ∑ _m ∈ M', 3 := by simp [hM'4]
              _ ≤ ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card := Finset.sum_le_sum hlb_each
          omega

end WOWII190
