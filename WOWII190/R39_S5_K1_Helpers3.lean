import WOWII190.R39_S5_K1_Helpers
import WOWII190.R39_S5_K1_Helpers2

set_option maxHeartbeats 4000000

/-!
# `R39_S5_K1_Helpers3.lean` — Remaining Helpers for `s = 5, k = 1, 14 ≤ n ≤ 17`

Provides:
1. `k1_nonOre7_path_s5`: any 7-vertex non-Ore fibre has a `PathVec G 6` from a `z`-nbr
   to a distinct `u`-nbr.
2. `k1_eight_path_or_cycle_s5`: any 8-vertex fibre with `|(Zb ∪ Ub)| ≥ 2` has either
   a 8-cycle or a `PathVec G 7` from `Zb` to `Ub` (distinct endpoints).
3. `cds_of_no_z_nbr_s5`: any `5..10`-vertex fibre `C` with `N(z) ∩ C = ∅` has
   `D ⊆ C` (`D.card ≤ C.card - 5`) with `IsConnectedSet G (insert u D)` dominating `C`.
4. `k1_ten_cds_s5`: closes `(Ca.card = 5, Cb.card = 10, Δ = 7)` via `Ls G < 10`.

0 `sorry`, 0 custom axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma induce_deg_eq_inter_k3 (G : SimpleGraph V) [DecidableRel G.Adj]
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

/-- **Helper 1**: Any 7-vertex non-Ore fibre has a `PathVec G 6` from a `z`-nbr to a distinct `u`-nbr. -/
lemma k1_nonOre7_path_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5)
    (Ca Cb : Finset V) (hza : z ∉ Ca) (hua : u ∉ Ca)
    (hp : ∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb)
    (hnab : ∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b)
    (hCa7 : Ca.card = 7)
    (hCa_min : ∀ v ∈ Ca, 3 ≤ (G.neighborFinset v ∩ Ca).card)
    (x y : V) (hxC : x ∈ Ca) (hyC : y ∈ Ca) (hxy : x ≠ y) (_hnxy : ¬ G.Adj x y)
    (hsum_lt : (G.neighborFinset x ∩ Ca).card + (G.neighborFinset y ∩ Ca).card < Ca.card + 1) :
    ∃ (za ua : V) (Pa : PathVec G 6),
      za ∈ Ca ∧ ua ∈ Ca ∧ za ≠ ua ∧ G.Adj z za ∧ G.Adj u ua ∧
      Pa.f 0 = za ∧ Pa.f (Fin.last 6) = ua ∧ ∀ i, Pa.f i ∈ Ca := by
  classical
  let H := G.induce (Ca : Set V)
  have hcardH : Fintype.card (Ca : Set V) = 7 := (Fintype.card_coe Ca).trans hCa7
  have hdegH : ∀ v : (Ca : Set V), H.degree v = (G.neighborFinset v.1 ∩ Ca).card :=
    induce_deg_eq_inter_k3 G Ca
  have hdeg3_zu : ∀ v ∈ Ca, (G.neighborFinset v ∩ Ca).card = 3 → G.Adj z v ∧ G.Adj u v := fun v hv h3 => by
    constructor
    · by_contra hnz
      have hsub : G.neighborFinset v ⊆ insert u (G.neighborFinset v ∩ Ca) := fun t ht => by
        have hadj := (G.mem_neighborFinset v t).mp ht
        by_cases htz : t = z; exact absurd (htz ▸ hadj).symm hnz
        by_cases htu : t = u; rw [htu]; exact mem_insert_self u _
        rcases hp t htz htu with hta | htb
        · exact mem_insert_of_mem (mem_inter.mpr ⟨ht, hta⟩)
        · exact absurd hadj (hnab v hv t htb)
      have h1 := (card_le_card hsub).trans (card_insert_le u _)
      have hdeg := hrest v (fun h => hza (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
    · by_contra hnu
      have hsub : G.neighborFinset v ⊆ insert z (G.neighborFinset v ∩ Ca) := fun t ht => by
        have hadj := (G.mem_neighborFinset v t).mp ht
        by_cases htz : t = z; rw [htz]; exact mem_insert_self z _
        by_cases htu : t = u; exact absurd (htu ▸ hadj).symm hnu
        rcases hp t htz htu with hta | htb
        · exact mem_insert_of_mem (mem_inter.mpr ⟨ht, hta⟩)
        · exact absurd hadj (hnab v hv t htb)
      have h1 := (card_le_card hsub).trans (card_insert_le z _)
      have hdeg := hrest v (fun h => hza (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hdeg4_zu : ∀ v ∈ Ca, (G.neighborFinset v ∩ Ca).card ≤ 4 → G.Adj z v ∨ G.Adj u v := fun v hv h4 => by
    by_contra hno; push Not at hno
    have hsub : G.neighborFinset v ⊆ G.neighborFinset v ∩ Ca := fun t ht => by
      have hadj := (G.mem_neighborFinset v t).mp ht
      by_cases htz : t = z; exact absurd (htz ▸ hadj).symm hno.1
      by_cases htu : t = u; exact absurd (htu ▸ hadj).symm hno.2
      rcases hp t htz htu with hta | htb
      · exact mem_inter.mpr ⟨ht, hta⟩
      · exact absurd hadj (hnab v hv t htb)
    have h1 := card_le_card hsub
    have hdeg := hrest v (fun h => hza (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hdeg3_le4 : (Ca.filter (fun v => (G.neighborFinset v ∩ Ca).card = 3)).card ≤ 4 := by
    have hsub : Ca.filter (fun v => (G.neighborFinset v ∩ Ca).card = 3) ⊆ G.neighborFinset z := fun v hv =>
      (G.mem_neighborFinset z v).mpr (hdeg3_zu v (mem_filter.mp hv).1 (mem_filter.mp hv).2).1
    have h1 := card_le_card hsub; rw [G.card_neighborFinset_eq_degree] at h1; omega
  -- Swap `x, y` if needed so `deg_{Ca} x = 3` and `deg_{Ca} y ≤ 4`.
  have hx3 := hCa_min x hxC; have hy3 := hCa_min y hyC
  have hex_xy : ∃ x' y' : V, x' ∈ Ca ∧ y' ∈ Ca ∧ x' ≠ y' ∧ ¬ G.Adj x' y' ∧
      (G.neighborFinset x' ∩ Ca).card = 3 ∧ (G.neighborFinset y' ∩ Ca).card ≤ 4 := by
    by_cases hx_eq3 : (G.neighborFinset x ∩ Ca).card = 3
    · exact ⟨x, y, hxC, hyC, hxy, _hnxy, hx_eq3, by omega⟩
    · exact ⟨y, x, hyC, hxC, hxy.symm, fun h => _hnxy h.symm, by omega, by omega⟩
  obtain ⟨x0, y0, hx0C, hy0C, hxy0, hxy0_na, hx0_3, hy0_4⟩ := hex_xy
  -- Helper: given a `CycleVec H 7`, build the desired `PathVec G 6`!
  have hfrom_cyc : CycleVec H 7 →
      ∃ (za ua : V) (Pa : PathVec G 6),
        za ∈ Ca ∧ ua ∈ Ca ∧ za ≠ ua ∧ G.Adj z za ∧ G.Adj u ua ∧
        Pa.f 0 = za ∧ Pa.f (Fin.last 6) = ua ∧ ∀ i, Pa.f i ∈ Ca := fun C0 => by
    have hC0_bij : Function.Bijective C0.f := ⟨C0.inj, fun w =>
      ((Fintype.bijective_iff_injective_and_card C0.f).mpr ⟨C0.inj, by rw [Fintype.card_fin, hcardH]⟩).2 w⟩
    obtain ⟨rx, hrx⟩ := hC0_bij.2 ⟨x0, hx0C⟩
    let C : CycleVec H 7 := C0.rotate rx
    have hC0x : (C.f 0).1 = x0 := by
      dsimp only [C, CycleVec.rotate]
      have hidx : (⟨(rx.1 + (0 : Fin 7).1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = rx :=
        Fin.ext (by simp [Nat.mod_eq_of_lt rx.2])
      rw [hidx]; exact congrArg Subtype.val hrx
    have hC_bij : Function.Bijective C.f := ⟨C.inj, fun w =>
      ((Fintype.bijective_iff_injective_and_card C.f).mpr ⟨C.inj, by rw [Fintype.card_fin, hcardH]⟩).2 w⟩
    -- Helper to lift an explicit injective adj vector `Fin 7 → (Ca : Set V)` to `PathVec G 6` from `C.f 0` to `C.f t`.
    have hbuild : ∀ (a b : V), a ∈ Ca → b ∈ Ca → a ≠ b → (G.Adj z a ∧ G.Adj u a) → (G.Adj z b ∨ G.Adj u b) →
        ∀ (g : Fin 7 → (Ca : Set V)), Function.Injective g →
          (∀ t : Fin 6, H.Adj (g t.castSucc) (g t.succ)) →
          (g 0).1 = a → (g (Fin.last 6)).1 = b →
        ∃ (za ua : V) (Pa : PathVec G 6),
          za ∈ Ca ∧ ua ∈ Ca ∧ za ≠ ua ∧ G.Adj z za ∧ G.Adj u ua ∧
          Pa.f 0 = za ∧ Pa.f (Fin.last 6) = ua ∧ ∀ i, Pa.f i ∈ Ca := by
      intro a b haC hbC hab ⟨hzaa, huaa⟩ hzb_ub g ginj gadj hg0 hg6
      let P : PathVec G 6 := {
        f := fun i => (g i).1
        inj := fun i j hij => ginj (Subtype.ext hij)
        adj := fun t => gadj t
      }
      rcases hzb_ub with hzb' | hub'
      · exact ⟨b, a, P.reverse, hbC, haC, hab.symm, hzb', huaa,
          (PathVec.reverse_zero P).trans hg6, (PathVec.reverse_last P).trans hg0, fun i => (g _).2⟩
      · exact ⟨a, b, P, haC, hbC, hab, hzaa, hub', hg0, hg6, fun i => (g i).2⟩
    -- Helper to solve `C'` where `C'.f 0` has deg 3 (`∈ Z ∩ U`), `C'.f k` (`k ∈ {1, 2, 3}`) is `∈ Z ∪ U`,
    -- AND if `k = 3`, `¬ H.Adj (C'.f 0) (C'.f 3)`:
    have hk3_solve : ∀ (C' : CycleVec H 7), (G.neighborFinset (C'.f 0).1 ∩ Ca).card = 3 →
        (G.neighborFinset (C'.f 3).1 ∩ Ca).card ≤ 4 → ¬ H.Adj (C'.f 0) (C'.f 3) →
        ∃ (za ua : V) (Pa : PathVec G 6),
          za ∈ Ca ∧ ua ∈ Ca ∧ za ≠ ua ∧ G.Adj z za ∧ G.Adj u ua ∧
          Pa.f 0 = za ∧ Pa.f (Fin.last 6) = ua ∧ ∀ i, Pa.f i ∈ Ca := fun C' hC'0_3 hC'3_4 h03_na => by
      have h0zu := hdeg3_zu (C'.f 0).1 (C'.f 0).2 hC'0_3
      have h01 : H.Adj (C'.f 0) (C'.f 1) := C'.adj 0
      have h12 : H.Adj (C'.f 1) (C'.f 2) := C'.adj 1
      have h23 : H.Adj (C'.f 2) (C'.f 3) := C'.adj 2
      have h34 : H.Adj (C'.f 3) (C'.f 4) := C'.adj 3
      have h45 : H.Adj (C'.f 4) (C'.f 5) := C'.adj 4
      have h56 : H.Adj (C'.f 5) (C'.f 6) := C'.adj 5
      have h60 : H.Adj (C'.f 6) (C'.f 0) := C'.adj 6
      have hC'_bij : Function.Bijective C'.f := ⟨C'.inj, fun w =>
        ((Fintype.bijective_iff_injective_and_card C'.f).mpr ⟨C'.inj, by rw [Fintype.card_fin, hcardH]⟩).2 w⟩
      have h_hit5 : ∀ a b : Fin 7, a ≠ b → 5 ≤ H.degree (C'.f a) →
          ¬ H.Adj (C'.f a) (C'.f b) → ∀ c : Fin 7, c ≠ a → c ≠ b → H.Adj (C'.f a) (C'.f c) := by
        intro a b hab hdeg5 hnab c hca hcb
        by_contra hnac
        have hsub : H.neighborFinset (C'.f a) ⊆
            (((Finset.univ.image C'.f).erase (C'.f a)).erase (C'.f b)).erase (C'.f c) := fun w hw => by
          have hadj := (H.mem_neighborFinset _ _).mp hw
          obtain ⟨t, rfl⟩ := hC'_bij.2 w
          have hta : t ≠ a := fun h => H.irrefl (h ▸ hadj)
          have htb : t ≠ b := fun h => hnab (h ▸ hadj)
          have htc : t ≠ c := fun h => hnac (h ▸ hadj)
          exact mem_erase.mpr ⟨fun h => htc (C'.inj h), mem_erase.mpr ⟨fun h => htb (C'.inj h),
            mem_erase.mpr ⟨fun h => hta (C'.inj h), mem_image.mpr ⟨t, mem_univ t, rfl⟩⟩⟩⟩
        have hle := card_le_card hsub
        have h1 : ((((Finset.univ.image C'.f).erase (C'.f a)).erase (C'.f b)).erase (C'.f c)).card = 4 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨fun h => hcb (C'.inj h),
                mem_erase.mpr ⟨fun h => hca (C'.inj h), mem_image.mpr ⟨c, mem_univ c, rfl⟩⟩⟩),
              card_erase_of_mem (mem_erase.mpr ⟨fun h => hab (C'.inj h).symm, mem_image.mpr ⟨b, mem_univ b, rfl⟩⟩),
              card_erase_of_mem (mem_image.mpr ⟨a, mem_univ a, rfl⟩),
              card_image_of_injective _ C'.inj, card_univ, Fintype.card_fin]
        rw [h1, H.card_neighborFinset_eq_degree] at hle; omega
      by_cases h1zu : (G.neighborFinset (C'.f 1).1 ∩ Ca).card ≤ 4
      · refine hbuild (C'.f 0).1 (C'.f 1).1 (C'.f 0).2 (C'.f 1).2 (fun h => by
          have := congrArg Fin.val (C'.inj (Subtype.ext h)); simp at this)
          h0zu (hdeg4_zu _ (C'.f 1).2 h1zu) ![C'.f 0, C'.f 6, C'.f 5, C'.f 4, C'.f 3, C'.f 2, C'.f 1]
          (fun a b hab => by fin_cases a <;> fin_cases b <;> dsimp at hab <;> first | rfl | (exfalso; have := congrArg Fin.val (C'.inj hab); simp at this))
          (fun t => by fin_cases t <;> simp <;> first | exact h60.symm | exact h56.symm | exact h45.symm | exact h34.symm | exact h23.symm | exact h12.symm)
          rfl rfl
      · by_cases h6zu : (G.neighborFinset (C'.f 6).1 ∩ Ca).card ≤ 4
        · refine hbuild (C'.f 0).1 (C'.f 6).1 (C'.f 0).2 (C'.f 6).2 (fun h => by
            have := congrArg Fin.val (C'.inj (Subtype.ext h)); simp at this)
            h0zu (hdeg4_zu _ (C'.f 6).2 h6zu) ![C'.f 0, C'.f 1, C'.f 2, C'.f 3, C'.f 4, C'.f 5, C'.f 6]
            (fun a b hab => by fin_cases a <;> fin_cases b <;> dsimp at hab <;> first | rfl | (exfalso; have := congrArg Fin.val (C'.inj hab); simp at this))
            (fun t => by fin_cases t <;> simp <;> first | exact h01 | exact h12 | exact h23 | exact h34 | exact h45 | exact h56)
            rfl rfl
        · have hdeg1_5 : 5 ≤ H.degree (C'.f 1) := by rw [hdegH]; omega
          have hdeg6_5 : 5 ≤ H.degree (C'.f 6) := by rw [hdegH]; omega
          have h03ne : (C'.f 0).1 ≠ (C'.f 3).1 := fun h => by
            have := congrArg Fin.val (C'.inj (Subtype.ext h)); simp at this
          have h3zu := hdeg4_zu _ (C'.f 3).2 hC'3_4
          by_cases h14 : H.Adj (C'.f 1) (C'.f 4)
          · refine hbuild (C'.f 0).1 (C'.f 3).1 (C'.f 0).2 (C'.f 3).2 h03ne h0zu h3zu
              ![C'.f 0, C'.f 6, C'.f 5, C'.f 4, C'.f 1, C'.f 2, C'.f 3]
              (fun a b hab => by fin_cases a <;> fin_cases b <;> dsimp at hab <;> first | rfl | (exfalso; have := congrArg Fin.val (C'.inj hab); simp at this))
              (fun t => by fin_cases t <;> simp <;> first | exact h60.symm | exact h56.symm | exact h45.symm | exact h14.symm | exact h12 | exact h23)
              rfl rfl
          · have h16 : H.Adj (C'.f 1) (C'.f 6) := h_hit5 1 4 (by decide) hdeg1_5 h14 6 (by decide) (by decide)
            have hex0 : ∃ w : Fin 7, (w = 2 ∨ w = 4 ∨ w = 5) ∧ H.Adj (C'.f 0) (C'.f w) := by
              by_contra hno; push Not at hno
              have hsub : H.neighborFinset (C'.f 0) ⊆ {C'.f 1, C'.f 6} := fun u hu => by
                have hadj := (H.mem_neighborFinset _ _).mp hu
                obtain ⟨j, rfl⟩ := hC'_bij.2 u
                fin_cases j
                · exact absurd hadj H.irrefl
                · simp
                · exact absurd hadj (hno 2 (Or.inl rfl))
                · exact absurd hadj h03_na
                · exact absurd hadj (hno 4 (Or.inr (Or.inl rfl)))
                · exact absurd hadj (hno 5 (Or.inr (Or.inr rfl)))
                · simp
              have h1 := (card_le_card hsub).trans (card_le_two)
              rw [H.card_neighborFinset_eq_degree, hdegH, hC'0_3] at h1; omega
            rcases hex0 with ⟨w, rfl | rfl | rfl, h0w⟩
            · refine hbuild (C'.f 0).1 (C'.f 3).1 (C'.f 0).2 (C'.f 3).2 h03ne h0zu h3zu
                ![C'.f 0, C'.f 2, C'.f 1, C'.f 6, C'.f 5, C'.f 4, C'.f 3]
                (fun a b hab => by fin_cases a <;> fin_cases b <;> dsimp at hab <;> first | rfl | (exfalso; have := congrArg Fin.val (C'.inj hab); simp at this))
                (fun t => by fin_cases t <;> simp <;> first | exact h0w | exact h12.symm | exact h16 | exact h56.symm | exact h45.symm | exact h34.symm)
                rfl rfl
            · refine hbuild (C'.f 0).1 (C'.f 3).1 (C'.f 0).2 (C'.f 3).2 h03ne h0zu h3zu
                ![C'.f 0, C'.f 4, C'.f 5, C'.f 6, C'.f 1, C'.f 2, C'.f 3]
                (fun a b hab => by fin_cases a <;> fin_cases b <;> dsimp at hab <;> first | rfl | (exfalso; have := congrArg Fin.val (C'.inj hab); simp at this))
                (fun t => by fin_cases t <;> simp <;> first | exact h0w | exact h45 | exact h56 | exact h16.symm | exact h12 | exact h23)
                rfl rfl
            · by_cases h64 : H.Adj (C'.f 6) (C'.f 4)
              · refine hbuild (C'.f 0).1 (C'.f 3).1 (C'.f 0).2 (C'.f 3).2 h03ne h0zu h3zu
                  ![C'.f 0, C'.f 5, C'.f 4, C'.f 6, C'.f 1, C'.f 2, C'.f 3]
                  (fun a b hab => by fin_cases a <;> fin_cases b <;> dsimp at hab <;> first | rfl | (exfalso; have := congrArg Fin.val (C'.inj hab); simp at this))
                  (fun t => by fin_cases t <;> simp <;> first | exact h0w | exact h45.symm | exact h64.symm | exact h16.symm | exact h12 | exact h23)
                  rfl rfl
              · have h62 : H.Adj (C'.f 6) (C'.f 2) := h_hit5 6 4 (by decide) hdeg6_5 h64 2 (by decide) (by decide)
                refine hbuild (C'.f 0).1 (C'.f 3).1 (C'.f 0).2 (C'.f 3).2 h03ne h0zu h3zu
                  ![C'.f 0, C'.f 1, C'.f 2, C'.f 6, C'.f 5, C'.f 4, C'.f 3]
                  (fun a b hab => by fin_cases a <;> fin_cases b <;> dsimp at hab <;> first | rfl | (exfalso; have := congrArg Fin.val (C'.inj hab); simp at this))
                  (fun t => by fin_cases t <;> simp <;> first | exact h01 | exact h12 | exact h62.symm | exact h56.symm | exact h45.symm | exact h34.symm)
                  rfl rfl
    have hk123_solve : ∀ (C' : CycleVec H 7), (G.neighborFinset (C'.f 0).1 ∩ Ca).card = 3 →
        ∀ (k : Fin 7), k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 →
        (G.neighborFinset (C'.f k).1 ∩ Ca).card ≤ 4 → ¬ H.Adj (C'.f 0) (C'.f k) ∨ k.1 = 1 →
        ∃ (za ua : V) (Pa : PathVec G 6),
          za ∈ Ca ∧ ua ∈ Ca ∧ za ≠ ua ∧ G.Adj z za ∧ G.Adj u ua ∧
          Pa.f 0 = za ∧ Pa.f (Fin.last 6) = ua ∧ ∀ i, Pa.f i ∈ Ca := by
      intro C' hC'0_3 k hk_range hC'k_4 hna
      have h0zu := hdeg3_zu (C'.f 0).1 (C'.f 0).2 hC'0_3
      have h01 : H.Adj (C'.f 0) (C'.f 1) := C'.adj 0
      have h12 : H.Adj (C'.f 1) (C'.f 2) := C'.adj 1
      have h23 : H.Adj (C'.f 2) (C'.f 3) := C'.adj 2
      have h34 : H.Adj (C'.f 3) (C'.f 4) := C'.adj 3
      have h45 : H.Adj (C'.f 4) (C'.f 5) := C'.adj 4
      have h56 : H.Adj (C'.f 5) (C'.f 6) := C'.adj 5
      have h60 : H.Adj (C'.f 6) (C'.f 0) := C'.adj 6
      have hC'_bij : Function.Bijective C'.f := ⟨C'.inj, fun w =>
        ((Fintype.bijective_iff_injective_and_card C'.f).mpr ⟨C'.inj, by rw [Fintype.card_fin, hcardH]⟩).2 w⟩
      have h_hit5 : ∀ a b : Fin 7, a ≠ b → 5 ≤ H.degree (C'.f a) →
          ¬ H.Adj (C'.f a) (C'.f b) → ∀ c : Fin 7, c ≠ a → c ≠ b → H.Adj (C'.f a) (C'.f c) := by
        intro a b hab hdeg5 hnab c hca hcb
        by_contra hnac
        have hsub : H.neighborFinset (C'.f a) ⊆
            (((Finset.univ.image C'.f).erase (C'.f a)).erase (C'.f b)).erase (C'.f c) := fun w hw => by
          have hadj := (H.mem_neighborFinset _ _).mp hw
          obtain ⟨t, rfl⟩ := hC'_bij.2 w
          exact mem_erase.mpr ⟨fun h => hnac ((C'.inj h) ▸ hadj), mem_erase.mpr ⟨fun h => hnab ((C'.inj h) ▸ hadj),
            mem_erase.mpr ⟨fun h => H.irrefl ((C'.inj h) ▸ hadj), mem_image.mpr ⟨t, mem_univ t, rfl⟩⟩⟩⟩
        have hle := card_le_card hsub
        have h1 : ((((Finset.univ.image C'.f).erase (C'.f a)).erase (C'.f b)).erase (C'.f c)).card = 4 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨fun h => hcb (C'.inj h),
                mem_erase.mpr ⟨fun h => hca (C'.inj h), mem_image.mpr ⟨c, mem_univ c, rfl⟩⟩⟩),
              card_erase_of_mem (mem_erase.mpr ⟨fun h => hab (C'.inj h).symm, mem_image.mpr ⟨b, mem_univ b, rfl⟩⟩),
              card_erase_of_mem (mem_image.mpr ⟨a, mem_univ a, rfl⟩),
              card_image_of_injective _ C'.inj, card_univ, Fintype.card_fin]
        rw [h1, H.card_neighborFinset_eq_degree] at hle; omega
      rcases hk_range with hk1 | hk2 | hk3
      · have hk_eq : k = 1 := Fin.ext hk1
        subst hk_eq
        refine hbuild (C'.f 0).1 (C'.f 1).1 (C'.f 0).2 (C'.f 1).2 (fun h => by
          have := congrArg Fin.val (C'.inj (Subtype.ext h)); simp at this)
          h0zu (hdeg4_zu _ (C'.f 1).2 hC'k_4) ![C'.f 0, C'.f 6, C'.f 5, C'.f 4, C'.f 3, C'.f 2, C'.f 1]
          (fun a b hab => by fin_cases a <;> fin_cases b <;> dsimp at hab <;> first | rfl | (exfalso; have := congrArg Fin.val (C'.inj hab); simp at this))
          (fun t => by fin_cases t <;> simp <;> first | exact h60.symm | exact h56.symm | exact h45.symm | exact h34.symm | exact h23.symm | exact h12.symm)
          rfl rfl
      · have hk_eq : k = 2 := Fin.ext hk2
        subst hk_eq
        have h02na : ¬ H.Adj (C'.f 0) (C'.f 2) := hna.resolve_right (by decide)
        by_cases h1zu : (G.neighborFinset (C'.f 1).1 ∩ Ca).card ≤ 4
        · refine hbuild (C'.f 0).1 (C'.f 1).1 (C'.f 0).2 (C'.f 1).2 (fun h => by
            have := congrArg Fin.val (C'.inj (Subtype.ext h)); simp at this)
            h0zu (hdeg4_zu _ (C'.f 1).2 h1zu) ![C'.f 0, C'.f 6, C'.f 5, C'.f 4, C'.f 3, C'.f 2, C'.f 1]
            (fun a b hab => by fin_cases a <;> fin_cases b <;> dsimp at hab <;> first | rfl | (exfalso; have := congrArg Fin.val (C'.inj hab); simp at this))
            (fun t => by fin_cases t <;> simp <;> first | exact h60.symm | exact h56.symm | exact h45.symm | exact h34.symm | exact h23.symm | exact h12.symm)
            rfl rfl
        · by_cases h6zu : (G.neighborFinset (C'.f 6).1 ∩ Ca).card ≤ 4
          · refine hbuild (C'.f 0).1 (C'.f 6).1 (C'.f 0).2 (C'.f 6).2 (fun h => by
              have := congrArg Fin.val (C'.inj (Subtype.ext h)); simp at this)
              h0zu (hdeg4_zu _ (C'.f 6).2 h6zu) ![C'.f 0, C'.f 1, C'.f 2, C'.f 3, C'.f 4, C'.f 5, C'.f 6]
              (fun a b hab => by fin_cases a <;> fin_cases b <;> dsimp at hab <;> first | rfl | (exfalso; have := congrArg Fin.val (C'.inj hab); simp at this))
              (fun t => by fin_cases t <;> simp <;> first | exact h01 | exact h12 | exact h23 | exact h34 | exact h45 | exact h56)
              rfl rfl
          · have hdeg1_5 : 5 ≤ H.degree (C'.f 1) := by rw [hdegH]; omega
            have h02ne : (C'.f 0).1 ≠ (C'.f 2).1 := fun h => by
              have := congrArg Fin.val (C'.inj (Subtype.ext h)); simp at this
            have h2zu := hdeg4_zu _ (C'.f 2).2 hC'k_4
            by_cases h13 : H.Adj (C'.f 1) (C'.f 3)
            · refine hbuild (C'.f 0).1 (C'.f 2).1 (C'.f 0).2 (C'.f 2).2 h02ne h0zu h2zu
                ![C'.f 0, C'.f 6, C'.f 5, C'.f 4, C'.f 3, C'.f 1, C'.f 2]
                (fun a b hab => by fin_cases a <;> fin_cases b <;> dsimp at hab <;> first | rfl | (exfalso; have := congrArg Fin.val (C'.inj hab); simp at this))
                (fun t => by fin_cases t <;> simp <;> first | exact h60.symm | exact h56.symm | exact h45.symm | exact h34.symm | exact h13.symm | exact h12)
                rfl rfl
            · have h16 : H.Adj (C'.f 1) (C'.f 6) := h_hit5 1 3 (by decide) hdeg1_5 h13 6 (by decide) (by decide)
              by_cases h03 : H.Adj (C'.f 0) (C'.f 3)
              · refine hbuild (C'.f 0).1 (C'.f 2).1 (C'.f 0).2 (C'.f 2).2 h02ne h0zu h2zu
                  ![C'.f 0, C'.f 3, C'.f 4, C'.f 5, C'.f 6, C'.f 1, C'.f 2]
                  (fun a b hab => by fin_cases a <;> fin_cases b <;> dsimp at hab <;> first | rfl | (exfalso; have := congrArg Fin.val (C'.inj hab); simp at this))
                  (fun t => by fin_cases t <;> simp <;> first | exact h03 | exact h34 | exact h45 | exact h56 | exact h16.symm | exact h12)
                  rfl rfl
              · by_cases h3zu : (G.neighborFinset (C'.f 3).1 ∩ Ca).card ≤ 4
                · exact hk3_solve C' hC'0_3 h3zu h03
                · have hdeg3_5 : 5 ≤ H.degree (C'.f 3) := by rw [hdegH]; omega
                  have h30 : H.Adj (C'.f 3) (C'.f 0) := h_hit5 3 1 (by decide) hdeg3_5 (fun h => h13 h.symm) 0 (by decide) (by decide)
                  exact absurd h30.symm h03
      · have hk_eq : k = 3 := Fin.ext hk3
        subst hk_eq
        exact hk3_solve C' hC'0_3 hC'k_4 (hna.resolve_right (by decide))
    -- Find `y0` (if `0 < k ≤ 3`, use `C`; if `4 ≤ k ≤ 6`, use `Crev`!)
    -- Actually `C.f 0 = x0` and we also need `¬ H.Adj x0 y0`: wait `y0` might be adjacent to `x0` ONLY if `(x, y)` wasn't `x0, y0`?
    -- No! `_hnxy : ¬ G.Adj x y`, and `(x0, y0)` is either `(x, y)` or `(y, x)`, so ALWAYS `¬ G.Adj x0 y0`!!
    obtain ⟨ry, hry⟩ := hC_bij.2 ⟨y0, hy0C⟩
    have hry0 : ry ≠ 0 := fun h => hxy0 (by rw [← hC0x, ← h, congrArg Subtype.val hry])
    have hna_0y : ¬ H.Adj (C.f 0) (C.f ry) := fun h => hxy0_na (by
      have h1 : (C.f 0).1 = x0 := hC0x
      have h2 : (C.f ry).1 = y0 := congrArg Subtype.val hry
      change G.Adj (C.f 0).1 (C.f ry).1 at h
      rwa [h1, h2] at h)
    have hC0_3' : (G.neighborFinset (C.f 0).1 ∩ Ca).card = 3 := hC0x ▸ hx0_3
    have hry_4 : (G.neighborFinset (C.f ry).1 ∩ Ca).card ≤ 4 := (congrArg Subtype.val hry) ▸ hy0_4
    by_cases hry3 : ry.1 ≤ 3
    · exact hk123_solve C hC0_3' ry (by omega) hry_4 (Or.inl hna_0y)
    · let Crev : CycleVec H 7 := {
        hm := C.hm
        f := fun i => C.f ⟨(7 - i.1) % 7, Nat.mod_lt _ (by omega)⟩
        inj := fun a b hab => by
          have := congrArg Fin.val (C.inj hab); dsimp at this; exact Fin.ext (by omega)
        adj := fun i => by
          have h1 := C.adj ⟨(6 - i.1) % 7, Nat.mod_lt _ (by omega)⟩
          have ha : (⟨(7 - i.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) =
              ⟨((6 - i.1) % 7 + 1) % 7, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; omega)
          have hb : (⟨(7 - (i.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) =
              ⟨(6 - i.1) % 7, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; omega)
          rw [ha, hb]; exact h1.symm
      }
      have hCrev0 : Crev.f 0 = C.f 0 := by
        dsimp only [Crev]; exact congrArg C.f (Fin.ext (by simp))
      let ry' : Fin 7 := ⟨7 - ry.1, by omega⟩
      have hCrev_y : Crev.f ry' = C.f ry := by
        dsimp only [Crev, ry']; exact congrArg C.f (Fin.ext (by dsimp; omega))
      exact hk123_solve Crev (hCrev0 ▸ hC0_3') ry' (by dsimp [ry']; omega) (hCrev_y ▸ hry_4)
        (Or.inl (hCrev0 ▸ hCrev_y ▸ hna_0y))
  -- Now apply `seven_vert_deg3_dichotomy_s5` (`hC7`, `hCa_min`, `hdeg3_le4`):
  by_cases hcyc : Nonempty (CycleVec H 7)
  · obtain ⟨C0⟩ := hcyc; exact hfrom_cyc C0
  · haveI : Nonempty (Ca : Set V) := ⟨⟨x0, hx0C⟩⟩
    obtain ⟨k, P, hmax⟩ := exists_max_pathVec H
    have hCconn : H.Connected := induce_connected_of_le8_deg3_s5 G Ca (by omega) (by omega) hCa_min hdeg3_le4
    have hk_ge6 : 6 ≤ k := max_path_len_ge6_of_deg3_s5 G Ca (by omega) hCconn hCa_min P hmax
    have hk_le6 : k ≤ 6 := by
      have h1 := Fintype.card_le_of_injective P.f P.inj; rw [Fintype.card_fin, hcardH] at h1; omega
    have hk_eq6 : k = 6 := by omega
    subst hk_eq6
    have hforced := seven_path_forced_n0_s5 G Ca (by omega) hCa_min hdeg3_le4 hcyc P hmax
    have h0_deg3 : (G.neighborFinset (P.f 0).1 ∩ Ca).card = 3 := by rw [← hdegH]; exact hforced.1
    have hP0zu := hdeg3_zu (P.f 0).1 (P.f 0).2 h0_deg3
    have hP_bij : Function.Bijective P.f := ⟨P.inj, fun w =>
      ((Fintype.bijective_iff_injective_and_card P.f).mpr ⟨P.inj, by rw [Fintype.card_fin, hcardH]⟩).2 w⟩
    -- Pick `y1 ∈ {x0, y0}` with `y1 ≠ (P.f 0).1`:
    have hex_y1 : ∃ y1 ∈ Ca, y1 ≠ (P.f 0).1 ∧ (G.neighborFinset y1 ∩ Ca).card ≤ 4 := by
      by_cases h1 : x0 = (P.f 0).1
      · exact ⟨y0, hy0C, fun h => hxy0 (h1.trans h.symm), hy0_4⟩
      · exact ⟨x0, hx0C, h1, by omega⟩
    obtain ⟨y1, hy1C, hy1_ne, hy1_4⟩ := hex_y1
    obtain ⟨j, hj⟩ := hP_bij.2 ⟨y1, hy1C⟩
    have hj_pos : 0 < j.1 := by
      by_contra h0
      have hj0 : j = 0 := Fin.ext (by dsimp; omega)
      rw [hj0] at hj; exact hy1_ne (congrArg Subtype.val hj).symm
    by_cases hj6 : j.1 = 6
    · have hj_last : j = Fin.last 6 := Fin.ext hj6
      let Pa : PathVec G 6 := {
        f := fun i => (P.f i).1
        inj := fun a b hab => P.inj (Subtype.ext hab)
        adj := fun t => P.adj t
      }
      rcases hdeg4_zu y1 hy1C hy1_4 with hzy1 | huy1
      · exact ⟨y1, (P.f 0).1, Pa.reverse, hy1C, (P.f 0).2, hy1_ne, hzy1, hP0zu.2,
          by rw [PathVec.reverse_zero]; exact (hj_last ▸ congrArg Subtype.val hj),
          PathVec.reverse_last Pa, fun i => (P.f _).2⟩
      · exact ⟨(P.f 0).1, y1, Pa, (P.f 0).2, hy1C, hy1_ne.symm, hP0zu.1, huy1,
          rfl, hj_last ▸ congrArg Subtype.val hj, fun i => (P.f i).2⟩
    · by_cases hP6_zu : (G.neighborFinset (P.f (Fin.last 6)).1 ∩ Ca).card ≤ 4
      · let Pa : PathVec G 6 := {
          f := fun i => (P.f i).1
          inj := fun a b hab => P.inj (Subtype.ext hab)
          adj := fun t => P.adj t
        }
        have h06ne : (P.f 0).1 ≠ (P.f (Fin.last 6)).1 := fun h => by
          have := congrArg Fin.val (P.inj (Subtype.ext h)); simp [Fin.last] at this
        rcases hdeg4_zu (P.f (Fin.last 6)).1 (P.f (Fin.last 6)).2 hP6_zu with hz6 | hu6
        · exact ⟨(P.f (Fin.last 6)).1, (P.f 0).1, Pa.reverse, (P.f (Fin.last 6)).2, (P.f 0).2,
            h06ne.symm, hz6, hP0zu.2, PathVec.reverse_zero Pa, PathVec.reverse_last Pa, fun i => (P.f _).2⟩
        · exact ⟨(P.f 0).1, (P.f (Fin.last 6)).1, Pa, (P.f 0).2, (P.f (Fin.last 6)).2,
            h06ne, hP0zu.1, hu6, rfl, rfl, fun i => (P.f i).2⟩
      · have hP6_deg5 : 5 ≤ H.degree (P.f (Fin.last 6)) := by rw [hdegH]; omega
        by_cases hj1 : j.1 = 1
        · have hj_eq1 : j = 1 := Fin.ext hj1
          by_cases h06 : H.Adj (P.f 0) (P.f (Fin.last 6))
          · let C0 : CycleVec H 7 := {
              hm := by omega
              f := P.f
              inj := P.inj
              adj := fun t => by
                by_cases ht6 : t.1 < 6
                · have hmod : (t.1 + 1) % 7 = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
                  convert P.adj ⟨t.1, ht6⟩ using 2 <;> (apply Fin.ext; simp [hmod, Fin.succ])
                · have ht6_eq : t.1 = 6 := by omega
                  convert h06.symm using 2 <;> (apply Fin.ext; simp [Fin.last, ht6_eq])
            }
            exact hfrom_cyc C0
          · -- `¬ H.Adj (P.f 0) (P.f (Fin.last 6))` and `5 ≤ deg(P.f 6)` ⇒ `H.Adj (P.f 2) (P.f (Fin.last 6))`!
            have h26 : H.Adj (P.f 2) (P.f (Fin.last 6)) := by
              by_contra hno26
              have hsub : H.neighborFinset (P.f (Fin.last 6)) ⊆
                  (((Finset.univ.image P.f).erase (P.f (Fin.last 6))).erase (P.f 0)).erase (P.f 2) := fun w hw => by
                have hadj := (H.mem_neighborFinset _ _).mp hw
                obtain ⟨t, rfl⟩ := hP_bij.2 w
                exact mem_erase.mpr ⟨fun h => hno26 ((P.inj h) ▸ hadj.symm),
                  mem_erase.mpr ⟨fun h => h06 ((P.inj h) ▸ hadj.symm),
                  mem_erase.mpr ⟨fun h => H.irrefl ((P.inj h) ▸ hadj), mem_image.mpr ⟨t, mem_univ t, rfl⟩⟩⟩⟩
              have hle := card_le_card hsub
              have h1 : ((((Finset.univ.image P.f).erase (P.f (Fin.last 6))).erase (P.f 0)).erase (P.f 2)).card = 4 := by
                rw [card_erase_of_mem (mem_erase.mpr ⟨fun h => by have := congrArg Fin.val (P.inj h); simp at this,
                      mem_erase.mpr ⟨fun h => by have := congrArg Fin.val (P.inj h); simp [Fin.last] at this,
                        mem_image.mpr ⟨2, mem_univ _, rfl⟩⟩⟩),
                    card_erase_of_mem (mem_erase.mpr ⟨fun h => by have := congrArg Fin.val (P.inj h); simp [Fin.last] at this,
                      mem_image.mpr ⟨0, mem_univ _, rfl⟩⟩),
                    card_erase_of_mem (mem_image.mpr ⟨Fin.last 6, mem_univ _, rfl⟩),
                    card_image_of_injective _ P.inj, card_univ, Fintype.card_fin]
              rw [h1, H.card_neighborFinset_eq_degree] at hle; omega
            have h03 : H.Adj (P.f 0) (P.f 3) := (hforced.2.2.1 2).mpr (Or.inr (Or.inl rfl))
            let Qvec : Fin 7 → (Ca : Set V) := ![P.f 0, P.f 3, P.f 4, P.f 5, P.f 6, P.f 2, P.f 1]
            have hQinj : Function.Injective Qvec := fun a b hab => by
              fin_cases a <;> fin_cases b <;> dsimp [Qvec] at hab <;>
                first | rfl | (exfalso; have := congrArg Fin.val (P.inj hab); simp at this)
            have hQadj : ∀ t : Fin 6, H.Adj (Qvec t.castSucc) (Qvec t.succ) := fun t => by
              fin_cases t <;> simp [Qvec]
              · exact h03
              · exact P.adj 3
              · exact P.adj 4
              · exact P.adj 5
              · exact h26.symm
              · exact (P.adj 1).symm
            let Pa : PathVec G 6 := {
              f := fun i => (Qvec i).1
              inj := fun a b hab => hQinj (Subtype.ext hab)
              adj := fun t => hQadj t
            }
            have hPa6 : Pa.f (Fin.last 6) = y1 := by
              dsimp only [Pa, Qvec]; rw [← hj_eq1]; exact congrArg Subtype.val hj
            rcases hdeg4_zu y1 hy1C hy1_4 with hzy1 | huy1
            · exact ⟨y1, (P.f 0).1, Pa.reverse, hy1C, (P.f 0).2, hy1_ne, hzy1, hP0zu.2,
                (PathVec.reverse_zero Pa).trans hPa6, PathVec.reverse_last Pa, fun i => (Qvec _).2⟩
            · exact ⟨(P.f 0).1, y1, Pa, (P.f 0).2, hy1C, hy1_ne.symm, hP0zu.1, huy1,
                rfl, hPa6, fun i => (Qvec i).2⟩
        · let b' : Fin 6 := ⟨j.1 - 1, by omega⟩
          have hb's : b'.succ = j := Fin.ext (by simp [b']; omega)
          by_cases hadj_b' : H.Adj (P.f b'.castSucc) (P.f (Fin.last 6))
          · obtain ⟨Q, hQ0, hQ6, _⟩ := pathVec_flip_right_s5 P b' hadj_b'
            let Pa : PathVec G 6 := {
              f := fun i => (Q.f i).1
              inj := fun a b hab => Q.inj (Subtype.ext hab)
              adj := fun t => Q.adj t
            }
            have hQ0' : (Q.f 0).1 = (P.f 0).1 := congrArg Subtype.val hQ0
            have hQ6' : (Q.f (Fin.last 6)).1 = y1 := by
              rw [hQ6, hb's]; exact congrArg Subtype.val hj
            rcases hdeg4_zu y1 hy1C hy1_4 with hzy1 | huy1
            · exact ⟨y1, (P.f 0).1, Pa.reverse, hy1C, (P.f 0).2, hy1_ne, hzy1, hP0zu.2,
                (PathVec.reverse_zero Pa).trans hQ6', (PathVec.reverse_last Pa).trans hQ0', fun i => (Q.f _).2⟩
            · exact ⟨(P.f 0).1, y1, Pa, (P.f 0).2, hy1C, hy1_ne.symm, hP0zu.1, huy1,
                hQ0', hQ6', fun i => (Q.f i).2⟩
          · have h06 : H.Adj (P.f 0) (P.f (Fin.last 6)) := by
              by_contra hno06
              have hb'0 : b'.castSucc ≠ 0 := fun h => by
                have := congrArg Fin.val h; simp [b'] at this; omega
              have hsub : H.neighborFinset (P.f (Fin.last 6)) ⊆
                  (((Finset.univ.image P.f).erase (P.f (Fin.last 6))).erase (P.f 0)).erase (P.f b'.castSucc) := fun w hw => by
                have hadj := (H.mem_neighborFinset _ _).mp hw
                obtain ⟨t, rfl⟩ := hP_bij.2 w
                have ht6 : t ≠ Fin.last 6 := fun h => H.irrefl (h ▸ hadj)
                have ht0 : t ≠ 0 := fun h => hno06 (h ▸ hadj.symm)
                have htb' : t ≠ b'.castSucc := fun h => hadj_b' (h ▸ hadj.symm)
                exact mem_erase.mpr ⟨fun h => htb' (P.inj h), mem_erase.mpr ⟨fun h => ht0 (P.inj h),
                  mem_erase.mpr ⟨fun h => ht6 (P.inj h), mem_image.mpr ⟨t, mem_univ t, rfl⟩⟩⟩⟩
              have hle := card_le_card hsub
              have hb'6 : b'.castSucc ≠ Fin.last 6 := fun h => by
                have := congrArg Fin.val h; simp [b', Fin.last] at this; omega
              have h06' : (0 : Fin 7) ≠ Fin.last 6 := fun h => by
                have := congrArg Fin.val h; simp [Fin.last] at this
              have h1 : ((((Finset.univ.image P.f).erase (P.f (Fin.last 6))).erase (P.f 0)).erase (P.f b'.castSucc)).card = 4 := by
                rw [card_erase_of_mem (mem_erase.mpr ⟨fun h => hb'0 (P.inj h),
                      mem_erase.mpr ⟨fun h => hb'6 (P.inj h), mem_image.mpr ⟨b'.castSucc, mem_univ _, rfl⟩⟩⟩),
                    card_erase_of_mem (mem_erase.mpr ⟨fun h => h06' (P.inj h), mem_image.mpr ⟨0, mem_univ _, rfl⟩⟩),
                    card_erase_of_mem (mem_image.mpr ⟨Fin.last 6, mem_univ _, rfl⟩),
                    card_image_of_injective _ P.inj, card_univ, Fintype.card_fin]
              rw [h1, H.card_neighborFinset_eq_degree] at hle; omega
            let C0 : CycleVec H 7 := {
              hm := by omega
              f := P.f
              inj := P.inj
              adj := fun t => by
                by_cases ht6 : t.1 < 6
                · have hmod : (t.1 + 1) % 7 = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
                  convert P.adj ⟨t.1, ht6⟩ using 2 <;> (apply Fin.ext; simp [hmod, Fin.succ])
                · have ht6_eq : t.1 = 6 := by omega
                  convert h06.symm using 2 <;> (apply Fin.ext; simp [Fin.last, ht6_eq])
            }
            exact hfrom_cyc C0

/-- **Helper 2**: Any 8-vertex fibre either has an 8-cycle, OR a `PathVec G 7` from `Zb` to `Ub`. -/
lemma k1_eight_path_or_cycle_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5)
    (Ca Cb : Finset V) (hzb : z ∉ Cb) (hub : u ∉ Cb)
    (hp : ∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb)
    (hnab : ∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b)
    (hCb8 : Cb.card = 8)
    (hCb_min : ∀ v ∈ Cb, 3 ≤ (G.neighborFinset v ∩ Cb).card) :
    Nonempty (CycleVec (G.induce (Cb : Set V)) 8) ∨
    ∃ (zb ub : V) (Pb : PathVec G 7),
      zb ∈ Cb ∧ ub ∈ Cb ∧ zb ≠ ub ∧ G.Adj z zb ∧ G.Adj u ub ∧
      Pb.f 0 = zb ∧ Pb.f (Fin.last 7) = ub ∧ ∀ i, Pb.f i ∈ Cb := by
  classical
  have hdeg3_zu : ∀ v ∈ Cb, (G.neighborFinset v ∩ Cb).card = 3 → G.Adj z v ∧ G.Adj u v := fun v hv h3 => by
    constructor
    · by_contra hnz
      have hsub : G.neighborFinset v ⊆ insert u (G.neighborFinset v ∩ Cb) := fun t ht => by
        have hadj := (G.mem_neighborFinset v t).mp ht
        by_cases htz : t = z; exact absurd (htz ▸ hadj).symm hnz
        by_cases htu : t = u; rw [htu]; exact mem_insert_self u _
        rcases hp t htz htu with hta | htb
        · exact absurd hadj.symm (hnab t hta v hv)
        · exact mem_insert_of_mem (mem_inter.mpr ⟨ht, htb⟩)
      have h1 := (card_le_card hsub).trans (card_insert_le u _)
      have hdeg := hrest v (fun h => hzb (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
    · by_contra hnu
      have hsub : G.neighborFinset v ⊆ insert z (G.neighborFinset v ∩ Cb) := fun t ht => by
        have hadj := (G.mem_neighborFinset v t).mp ht
        by_cases htz : t = z; rw [htz]; exact mem_insert_self z _
        by_cases htu : t = u; exact absurd (htu ▸ hadj).symm hnu
        rcases hp t htz htu with hta | htb
        · exact absurd hadj.symm (hnab t hta v hv)
        · exact mem_insert_of_mem (mem_inter.mpr ⟨ht, htb⟩)
      have h1 := (card_le_card hsub).trans (card_insert_le z _)
      have hdeg := hrest v (fun h => hzb (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hdeg4_zu : ∀ v ∈ Cb, (G.neighborFinset v ∩ Cb).card ≤ 4 → G.Adj z v ∨ G.Adj u v := fun v hv h4 => by
    by_contra hno; push Not at hno
    have hsub : G.neighborFinset v ⊆ G.neighborFinset v ∩ Cb := fun t ht => by
      have hadj := (G.mem_neighborFinset v t).mp ht
      by_cases htz : t = z; exact absurd (htz ▸ hadj).symm hno.1
      by_cases htu : t = u; exact absurd (htu ▸ hadj).symm hno.2
      rcases hp t htz htu with hta | htb
      · exact absurd hadj.symm (hnab t hta v hv)
      · exact mem_inter.mpr ⟨ht, htb⟩
    have h1 := card_le_card hsub
    have hdeg := hrest v (fun h => hzb (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hdeg3_le4 : (Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card = 3)).card ≤ 4 := by
    have hsub : Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card = 3) ⊆ G.neighborFinset z := fun v hv =>
      (G.mem_neighborFinset z v).mpr (hdeg3_zu v (mem_filter.mp hv).1 (mem_filter.mp hv).2).1
    have h1 := card_le_card hsub; rw [G.card_neighborFinset_eq_degree] at h1; omega
  rcases eight_vert_deg3_dichotomy_s5 G Cb hCb8 hCb_min hdeg3_le4 with hcyc | ⟨P, hP0_3, hP7_4⟩
  · exact Or.inl hcyc
  · right
    rw [induce_deg_eq_inter_k3] at hP0_3 hP7_4
    obtain ⟨hz0, hu0⟩ := hdeg3_zu (P.f 0).1 (P.f 0).2 hP0_3
    have h07ne : (P.f 0).1 ≠ (P.f (Fin.last 7)).1 := fun h => by
      have := congrArg Fin.val (P.inj (Subtype.ext h)); simp [Fin.last] at this
    let Pb : PathVec G 7 := {
      f := fun i => (P.f i).1
      inj := fun a b hab => P.inj (Subtype.ext hab)
      adj := fun t => P.adj t
    }
    rcases hdeg4_zu (P.f (Fin.last 7)).1 (P.f (Fin.last 7)).2 hP7_4 with hz7 | hu7
    · exact ⟨(P.f (Fin.last 7)).1, (P.f 0).1, Pb.reverse, (P.f (Fin.last 7)).2, (P.f 0).2,
        h07ne.symm, hz7, hu0, PathVec.reverse_zero Pb, PathVec.reverse_last Pb, fun i => (P.f _).2⟩
    · exact ⟨(P.f 0).1, (P.f (Fin.last 7)).1, Pb, (P.f 0).2, (P.f (Fin.last 7)).2,
        h07ne, hz0, hu7, rfl, rfl, fun i => (P.f i).2⟩

private lemma extend_cds_keep_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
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
      have huC := (mem_filter.mp huU).1; have huND := (mem_filter.mp huU).2.1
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

/-- **Helper 3**: Any `5..10`-vertex fibre `C` with `N(z) ∩ C = ∅` has `D ⊆ C` (`D.card ≤ C.card - 5`)
    with `IsConnectedSet G (insert u D)` dominating `C`. -/
lemma cds_of_no_z_nbr_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (Ca Cb : Finset V) (hza : z ∉ Ca) (_hua : u ∉ Ca)
    (hp : ∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb)
    (hnab : ∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b)
    (_hCa5 : 5 ≤ Ca.card) (hCa10 : Ca.card ≤ 10)
    (hCa_no_z : ∀ v ∈ Ca, ¬ G.Adj z v)
    (hUa_ne : (G.neighborFinset u ∩ Ca).Nonempty) :
    ∃ Da ⊆ Ca, Da.card ≤ Ca.card - 5 ∧ IsConnectedSet G (insert u Da) ∧
      ∀ v ∈ Ca, v ∈ insert u Da ∨ ∃ d ∈ insert u Da, G.Adj d v := by
  classical
  let Ua := G.neighborFinset u ∩ Ca
  have hUa_sub : Ua ⊆ Ca := inter_subset_right
  have hCa_deg4 : ∀ v ∈ Ca, 4 ≤ (G.neighborFinset v ∩ Ca).card := fun v hv => by
    have hsub : G.neighborFinset v ⊆ insert u (G.neighborFinset v ∩ Ca) := fun t ht => by
      have hadj := (G.mem_neighborFinset v t).mp ht
      by_cases htz : t = z; exact absurd (htz ▸ hadj).symm (hCa_no_z v hv)
      by_cases htu : t = u; rw [htu]; exact mem_insert_self u _
      rcases hp t htz htu with hta | htb
      · exact mem_insert_of_mem (mem_inter.mpr ⟨ht, hta⟩)
      · exact absurd hadj (hnab v hv t htb)
    have h1 := (card_le_card hsub).trans (card_insert_le u _)
    have hdeg := hrest v (fun h => hza (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hCa_deg5_nU : ∀ v ∈ Ca \ Ua, 5 ≤ (G.neighborFinset v ∩ Ca).card := fun v hv => by
    have hvC := (mem_sdiff.mp hv).1; have hvnU := (mem_sdiff.mp hv).2
    have hnu : ¬ G.Adj u v := fun h => hvnU (mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr h, hvC⟩)
    have hsub : G.neighborFinset v ⊆ G.neighborFinset v ∩ Ca := fun t ht => by
      have hadj := (G.mem_neighborFinset v t).mp ht
      by_cases htz : t = z; exact absurd (htz ▸ hadj).symm (hCa_no_z v hvC)
      by_cases htu : t = u; exact absurd (htu ▸ hadj).symm hnu
      rcases hp t htz htu with hta | htb
      · exact mem_inter.mpr ⟨ht, hta⟩
      · exact absurd hadj (hnab v hvC t htb)
    have hdeg := hrest v (fun h => hza (h ▸ hvC)); rw [← G.card_neighborFinset_eq_degree] at hdeg
    exact hdeg.trans (card_le_card hsub)
  have h_from_D' : ∀ D' : Finset V, D' ⊆ insert u Ca → u ∈ D' → D'.card ≤ Ca.card - 4 →
      IsConnectedSet G D' → (∀ v ∈ insert u Ca, v ∈ D' ∨ ∃ d ∈ D', G.Adj d v) →
      ∃ Da ⊆ Ca, Da.card ≤ Ca.card - 5 ∧ IsConnectedSet G (insert u Da) ∧
        ∀ v ∈ Ca, v ∈ insert u Da ∨ ∃ d ∈ insert u Da, G.Adj d v := by
    intro D' hD's huD' hD'c hD'conn hD'dom
    refine ⟨D'.erase u, fun x hx => (mem_insert.mp (hD's (erase_subset _ _ hx))).resolve_left (mem_erase.mp hx).1, ?_, ?_, ?_⟩
    · rw [card_erase_of_mem huD']; omega
    · rwa [insert_erase huD']
    · intro v hv; rw [insert_erase huD']; exact hD'dom v (mem_insert_of_mem hv)
  by_cases hCaU_empty : Ca \ Ua = ∅
  · refine ⟨∅, empty_subset _, by simp, ⟨⟨u, mem_singleton_self u⟩, fun a ha b hb => by
      rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact reachIn_refl (mem_singleton_self u)⟩, fun v hv => ?_⟩
    have hvU : v ∈ Ua := by
      by_contra hvn
      have : v ∈ Ca \ Ua := mem_sdiff.mpr ⟨hv, hvn⟩
      rw [hCaU_empty] at this; exact notMem_empty v this
    exact Or.inr ⟨u, mem_singleton_self u, (G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1⟩
  have hCa6 : 6 ≤ Ca.card := by
    obtain ⟨v0, hv0⟩ := Finset.nonempty_iff_ne_empty.mpr hCaU_empty
    have hv0C := (mem_sdiff.mp hv0).1
    have hsub : G.neighborFinset v0 ∩ Ca ⊆ Ca.erase v0 := fun t ht =>
      mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v0 t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩
    have h1 := card_le_card hsub; rw [card_erase_of_mem hv0C] at h1
    have := hCa_deg5_nU v0 hv0; omega
  have hCa_conn : (G.induce (Ca : Set V)).Connected := by
    obtain ⟨w0, hw0C⟩ := hUa_ne
    have hw0 := hUa_sub hw0C
    haveI : Nonempty (Ca : Set V) := ⟨⟨w0, hw0⟩⟩
    let K := Ca.filter (fun v => ∃ hv : v ∈ Ca, (G.induce (Ca : Set V)).Reachable ⟨w0, hw0⟩ ⟨v, hv⟩)
    have hK_sub : K ⊆ Ca := filter_subset _ _
    have hw0K : w0 ∈ K := mem_filter.mpr ⟨hw0, hw0, SimpleGraph.Reachable.refl _⟩
    have hK_closed : ∀ a ∈ K, ∀ b ∈ Ca, G.Adj a b → b ∈ K := fun a ha b hb hab =>
      mem_filter.mpr ⟨hb, hb, (mem_filter.mp ha).2.choose_spec.trans
        (SimpleGraph.Adj.reachable (show (G.induce (Ca : Set V)).Adj ⟨a, hK_sub ha⟩ ⟨b, hb⟩ from hab))⟩
    have hK_ge5 : 5 ≤ K.card := by
      have hsub : insert w0 (G.neighborFinset w0 ∩ Ca) ⊆ K := fun y hy => by
        rcases mem_insert.mp hy with heq | hy'
        · exact heq ▸ hw0K
        · exact hK_closed w0 hw0K y (mem_inter.mp hy').2 ((G.mem_neighborFinset w0 y).mp (mem_inter.mp hy').1)
      have hw0n : w0 ∉ G.neighborFinset w0 ∩ Ca := fun h => G.irrefl ((G.mem_neighborFinset w0 w0).mp (mem_inter.mp h).1)
      have := card_le_card hsub; rw [card_insert_of_notMem hw0n] at this
      have := hCa_deg4 w0 hw0; omega
    by_contra hnc
    have hCaK_ne : (Ca \ K).Nonempty := by
      by_contra he; rw [not_nonempty_iff_eq_empty] at he
      have hKeq : K = Ca := Subset.antisymm hK_sub (fun v hv => by
        by_contra hnv; have : v ∈ Ca \ K := mem_sdiff.mpr ⟨hv, hnv⟩; rw [he] at this; exact notMem_empty v this)
      exact hnc (SimpleGraph.Connected.mk fun ⟨a, ha⟩ ⟨b, hb⟩ => by
        have haK : a ∈ K := hKeq ▸ ha; have hbK : b ∈ K := hKeq ▸ hb
        exact ((mem_filter.mp haK).2.choose_spec).symm.trans (mem_filter.mp hbK).2.choose_spec)
    obtain ⟨y0, hy0⟩ := hCaK_ne
    have hy0C := (mem_sdiff.mp hy0).1; have hy0nK := (mem_sdiff.mp hy0).2
    have hCaK_ge5 : 5 ≤ (Ca \ K).card := by
      have hsub : insert y0 (G.neighborFinset y0 ∩ Ca) ⊆ Ca \ K := fun t ht => by
        rcases mem_insert.mp ht with heq | ht'
        · exact heq ▸ hy0
        · have htC := (mem_inter.mp ht').2; have hyt := (G.mem_neighborFinset y0 t).mp (mem_inter.mp ht').1
          exact mem_sdiff.mpr ⟨htC, fun htK => hy0nK (hK_closed t htK y0 hy0C hyt.symm)⟩
      have hy0n : y0 ∉ G.neighborFinset y0 ∩ Ca := fun h => G.irrefl ((G.mem_neighborFinset y0 y0).mp (mem_inter.mp h).1)
      have := card_le_card hsub; rw [card_insert_of_notMem hy0n] at this
      have := hCa_deg4 y0 hy0C; omega
    have hK5 : K.card = 5 := by
      have := card_le_card hK_sub
      have h1 : (Ca \ K).card + K.card = Ca.card := by rw [Finset.card_sdiff_of_subset hK_sub]; omega
      omega
    have hCaK5 : (Ca \ K).card = 5 := by
      have := card_le_card hK_sub
      have h1 : (Ca \ K).card + K.card = Ca.card := by rw [Finset.card_sdiff_of_subset hK_sub]; omega
      omega
    obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hCaU_empty
    have hx0C := (mem_sdiff.mp hx0).1
    by_cases hx0K : x0 ∈ K
    · have hsub : insert x0 (G.neighborFinset x0 ∩ Ca) ⊆ K := fun t ht => by
        rcases mem_insert.mp ht with heq | ht'
        · exact heq ▸ hx0K
        · exact hK_closed x0 hx0K t (mem_inter.mp ht').2 ((G.mem_neighborFinset x0 t).mp (mem_inter.mp ht').1)
      have hx0n : x0 ∉ G.neighborFinset x0 ∩ Ca := fun h => G.irrefl ((G.mem_neighborFinset x0 x0).mp (mem_inter.mp h).1)
      have := card_le_card hsub; rw [card_insert_of_notMem hx0n] at this
      have := hCa_deg5_nU x0 hx0; omega
    · have hsub : insert x0 (G.neighborFinset x0 ∩ Ca) ⊆ Ca \ K := fun t ht => by
        rcases mem_insert.mp ht with heq | ht'
        · exact heq ▸ mem_sdiff.mpr ⟨hx0C, hx0K⟩
        · have htC := (mem_inter.mp ht').2; have hxt := (G.mem_neighborFinset x0 t).mp (mem_inter.mp ht').1
          exact mem_sdiff.mpr ⟨htC, fun htK => hx0K (hK_closed t htK x0 hx0C hxt.symm)⟩
      have hx0n : x0 ∉ G.neighborFinset x0 ∩ Ca := fun h => G.irrefl ((G.mem_neighborFinset x0 x0).mp (mem_inter.mp h).1)
      have := card_le_card hsub; rw [card_insert_of_notMem hx0n] at this
      have := hCa_deg5_nU x0 hx0; omega
  obtain ⟨w, hwUa⟩ := hUa_ne
  have hwC := hUa_sub hwUa
  have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (mem_inter.mp hwUa).1
  have h_uCa_conn : (G.induce ((insert u Ca : Finset V) : Set V)).Connected :=
    isConnectedSet_to_induce_s5 G (isConnectedSet_insert_of_adj G
      ⟨⟨w, hwC⟩, fun x hx y hy => reachIn_of_induce hCa_conn hx hy⟩ hwC huw)
  let N0 := G.neighborFinset w ∩ Ca
  let M := Ca \ insert w N0
  let MU := M ∩ Ua
  let M' := M \ Ua
  have hN0_sub : N0 ⊆ Ca := inter_subset_right
  have hwnN0 : w ∉ N0 := fun h => G.irrefl ((G.mem_neighborFinset w w).mp (mem_inter.mp h).1)
  have hN0_4 : 4 ≤ N0.card := hCa_deg4 w hwC
  have hM_c : (insert w N0).card + M.card = Ca.card := by
    rw [Finset.card_sdiff_of_subset (insert_subset hwC hN0_sub)]
    have := card_le_card (insert_subset hwC hN0_sub); omega
  rw [card_insert_of_notMem hwnN0] at hM_c
  have hM'_c : MU.card + M'.card = M.card := by
    simp [MU, M', Finset.card_inter_add_card_sdiff]
  by_cases hM'6 : M'.card ≤ Ca.card - 6
  · have h_undom : ((insert u Ca).filter (fun t => t ∉ ({u, w} : Finset V) ∧
        ∀ d ∈ ({u, w} : Finset V), ¬ G.Adj d t)).card ≤ Ca.card - 6 := by
      have hsub : (insert u Ca).filter (fun t => t ∉ ({u, w} : Finset V) ∧
          ∀ d ∈ ({u, w} : Finset V), ¬ G.Adj d t) ⊆ M' := fun t ht => by
        have ht1 := (mem_filter.mp ht).1; have ht2 := (mem_filter.mp ht).2.1; have ht3 := (mem_filter.mp ht).2.2
        have htne_u : t ≠ u := fun h => ht2 (by rw [h]; exact mem_insert_self u _)
        have htC : t ∈ Ca := (mem_insert.mp ht1).resolve_left htne_u
        have htne_w : t ≠ w := fun h => ht2 (by rw [h]; simp)
        have htnN0 : t ∉ N0 := fun h => ht3 w (by simp) ((G.mem_neighborFinset w t).mp (mem_inter.mp h).1)
        have htU : t ∉ Ua := fun h => ht3 u (by simp) ((G.mem_neighborFinset u t).mp (mem_inter.mp h).1)
        exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨htC, fun h => by
          rcases mem_insert.mp h with heq | h'; exact htne_w heq; exact htnN0 h'⟩, htU⟩
      exact (card_le_card hsub).trans hM'6
    obtain ⟨D', hD's, huD', hD'c, hD'conn, hD'dom⟩ :=
      extend_cds_s5 G (insert u Ca) h_uCa_conn u (mem_insert_self u Ca)
        (Ca.card - 6) {u, w}
        (insert_subset (mem_insert_self u Ca) (singleton_subset_iff.mpr (mem_insert_of_mem hwC)))
        (mem_insert_self u _) (isConnectedSet_pair_s5 G huw) h_undom
    have h2c : ({u, w} : Finset V).card ≤ 2 := (card_insert_le u {w}).trans (by rw [card_singleton])
    exact h_from_D' D' hD's huD' (by omega) hD'conn hD'dom
  · have hN0_eq4 : N0.card = 4 := by omega
    have hM'_eq : M'.card = Ca.card - 5 := by omega
    have hMU0 : MU.card = 0 := by omega
    have hM'5_deg : ∀ m ∈ M', 5 ≤ (G.neighborFinset m ∩ Ca).card := fun m hm =>
      hCa_deg5_nU m (mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hm).1).1, (mem_sdiff.mp hm).2⟩)
    -- If `Ca.card = 6` (`M'.card = 1`), `m ∈ M'` has `deg_{Ca}(m) ≤ 4 < 5` (contradiction)!
    have hCa7 : 7 ≤ Ca.card := by
      by_contra hlt6
      have hCa6_eq : Ca.card = 6 := by omega
      have hM'1 : M'.card = 1 := by omega
      obtain ⟨m0, hm0⟩ := card_pos.mp (by omega : 0 < M'.card)
      have hm0C := (mem_sdiff.mp (mem_sdiff.mp hm0).1).1
      have hsub : G.neighborFinset m0 ∩ Ca ⊆ (Ca.erase m0).erase w := fun t ht => by
        have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m0 t).mp (mem_inter.mp ht).1
        refine mem_erase.mpr ⟨fun h => ?_, mem_erase.mpr ⟨hmt.ne.symm, htC⟩⟩
        rw [h] at hmt
        exact (mem_sdiff.mp (mem_sdiff.mp hm0).1).2
          (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset w m0).mpr hmt.symm, hm0C⟩))
      have h1 := card_le_card hsub
      have hw_ne_m0 : w ≠ m0 := fun h => (mem_sdiff.mp (mem_sdiff.mp hm0).1).2 (h ▸ mem_insert_self w N0)
      rw [card_erase_of_mem (mem_erase.mpr ⟨hw_ne_m0, hwC⟩), card_erase_of_mem hm0C, hCa6_eq] at h1
      have := hM'5_deg m0 hm0; omega
    by_cases hCa7_eq : Ca.card = 7
    · have hM'2 : M'.card = 2 := by omega
      have hlb2 : ∀ m ∈ M', 4 ≤ (N0.filter (fun v => G.Adj v m)).card := fun m hm => by
        have hmC := (mem_sdiff.mp (mem_sdiff.mp hm).1).1
        have hsub : G.neighborFinset m ∩ Ca ⊆ N0.filter (fun v => G.Adj v m) ∪ M'.erase m := fun t ht => by
          have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
          by_cases htn : t ∈ insert w N0
          · rcases mem_insert.mp htn with heq | htN0
            · exact absurd (heq ▸ hmt).symm (fun h => (mem_sdiff.mp (mem_sdiff.mp hm).1).2
                (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset w m).mpr h, hmC⟩)))
            · exact mem_union_left _ (mem_filter.mpr ⟨htN0, hmt.symm⟩)
          · have htM : t ∈ M := mem_sdiff.mpr ⟨htC, htn⟩
            have htU : t ∉ Ua := fun hU => by
              have : t ∈ MU := mem_inter.mpr ⟨htM, hU⟩
              have hcard := card_le_card (singleton_subset_iff.mpr this); rw [card_singleton] at hcard; omega
            exact mem_union_right _ (mem_erase.mpr ⟨hmt.ne.symm, mem_sdiff.mpr ⟨htM, htU⟩⟩)
        have h1 := (card_le_card hsub).trans (card_union_le _ _)
        rw [card_erase_of_mem hm, hM'2] at h1
        have := hM'5_deg m hm; omega
      have hex_hit2 : ∃ x ∈ N0, 2 ≤ (M'.filter (fun m => G.Adj x m)).card := by
        by_contra hno; push Not at hno
        have hsum_ub : ∑ m ∈ M', (N0.filter (fun v => G.Adj v m)).card ≤ 4 := by
          have hcomm : ∑ m ∈ M', (N0.filter (fun v => G.Adj v m)).card =
              ∑ v ∈ N0, (M'.filter (fun m => G.Adj v m)).card := by
            simp only [Finset.card_filter]; exact Finset.sum_comm
          rw [hcomm]
          calc ∑ v ∈ N0, (M'.filter (fun m => G.Adj v m)).card
              ≤ ∑ _v ∈ N0, 1 := Finset.sum_le_sum fun v hv => by have := hno v hv; omega
            _ = N0.card := by simp
            _ = 4 := hN0_eq4
        have hsum_lb : 8 ≤ ∑ m ∈ M', (N0.filter (fun v => G.Adj v m)).card := by
          calc 8 = ∑ _m ∈ M', 4 := by simp [hM'2]
            _ ≤ ∑ m ∈ M', (N0.filter (fun v => G.Adj v m)).card := Finset.sum_le_sum hlb2
        omega
      obtain ⟨x, hxN0, hxhit⟩ := hex_hit2
      have hxC := hN0_sub hxN0
      have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (mem_inter.mp hxN0).1
      have hconn3 : IsConnectedSet G {u, w, x} := by
        have h1 : IsConnectedSet G {x, u, w} := isConnectedSet_insert_of_adj G
          (isConnectedSet_pair_s5 G huw) (mem_insert_of_mem (mem_singleton_self w)) hwx.symm
        have hset : ({x, u, w} : Finset V) = {u, w, x} := by ext t; simp [or_left_comm, or_comm]
        rwa [← hset]
      have h_undom : ((insert u Ca).filter (fun t => t ∉ ({u, w, x} : Finset V) ∧
          ∀ d ∈ ({u, w, x} : Finset V), ¬ G.Adj d t)).card ≤ 0 := by
        have hsub : (insert u Ca).filter (fun t => t ∉ ({u, w, x} : Finset V) ∧
            ∀ d ∈ ({u, w, x} : Finset V), ¬ G.Adj d t) ⊆ M' \ M'.filter (fun m => G.Adj x m) := fun t ht => by
          have ht1 := (mem_filter.mp ht).1; have ht2 := (mem_filter.mp ht).2.1; have ht3 := (mem_filter.mp ht).2.2
          have htne_u : t ≠ u := fun h => ht2 (by rw [h]; exact mem_insert_self u _)
          have htC : t ∈ Ca := (mem_insert.mp ht1).resolve_left htne_u
          have htne_w : t ≠ w := fun h => ht2 (by rw [h]; simp)
          have htnN0 : t ∉ N0 := fun h => ht3 w (by simp) ((G.mem_neighborFinset w t).mp (mem_inter.mp h).1)
          have htU : t ∉ Ua := fun h => ht3 u (by simp) ((G.mem_neighborFinset u t).mp (mem_inter.mp h).1)
          exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨htC, fun h => by
            rcases mem_insert.mp h with heq | h'; exact htne_w heq; exact htnN0 h'⟩, htU⟩,
            fun h => ht3 x (by simp) (mem_filter.mp h).2⟩
        have h1 := card_le_card hsub
        rw [Finset.card_sdiff_of_subset (filter_subset _ _)] at h1; omega
      obtain ⟨D', hD's, huD', hD'c, hD'conn, hD'dom⟩ :=
        extend_cds_s5 G (insert u Ca) h_uCa_conn u (mem_insert_self u Ca) 0 {u, w, x}
          (insert_subset (mem_insert_self u Ca) (insert_subset (mem_insert_of_mem hwC)
            (singleton_subset_iff.mpr (mem_insert_of_mem hxC))))
          (mem_insert_self u _) hconn3 h_undom
      have h3c : ({u, w, x} : Finset V).card ≤ 3 :=
        (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))
      exact h_from_D' D' hD's huD' (by omega) hD'conn hD'dom
    · have hCa8 : 8 ≤ Ca.card := by omega
      by_cases hex_univM : ∃ m1 ∈ M', (M'.filter (fun x => G.Adj x m1)).card = M'.card - 1
      · obtain ⟨m1, hm1M', hm1_all⟩ := hex_univM
        have hm1C := (mem_sdiff.mp (mem_sdiff.mp hm1M').1).1
        have hhit_pos : 0 < (N0.filter (fun v => G.Adj v m1)).card := by
          have hsub : G.neighborFinset m1 ∩ Ca ⊆ N0.filter (fun v => G.Adj v m1) ∪ M'.erase m1 := fun t ht => by
            have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m1 t).mp (mem_inter.mp ht).1
            by_cases htn : t ∈ insert w N0
            · rcases mem_insert.mp htn with heq | htN0
              · exact absurd (heq ▸ hmt).symm (fun h => (mem_sdiff.mp (mem_sdiff.mp hm1M').1).2
                  (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset w m1).mpr h, hm1C⟩)))
              · exact mem_union_left _ (mem_filter.mpr ⟨htN0, hmt.symm⟩)
            · have htM : t ∈ M := mem_sdiff.mpr ⟨htC, htn⟩
              have htU : t ∉ Ua := fun hU => by
                have : t ∈ MU := mem_inter.mpr ⟨htM, hU⟩
                have hcard := card_le_card (singleton_subset_iff.mpr this); rw [card_singleton] at hcard; omega
              exact mem_union_right _ (mem_erase.mpr ⟨hmt.ne.symm, mem_sdiff.mpr ⟨htM, htU⟩⟩)
          have h1 := (card_le_card hsub).trans (card_union_le _ _)
          rw [card_erase_of_mem hm1M'] at h1
          have := hM'5_deg m1 hm1M'; omega
        obtain ⟨x1, hx1⟩ := card_pos.mp hhit_pos
        have hx1N0 := (mem_filter.mp hx1).1; have hx1m1 := (mem_filter.mp hx1).2
        have hx1C := hN0_sub hx1N0
        have hwx1 : G.Adj w x1 := (G.mem_neighborFinset w x1).mp (mem_inter.mp hx1N0).1
        have hconn4 : IsConnectedSet G {u, w, x1, m1} := by
          have hconn3 : IsConnectedSet G {u, w, x1} := by
            have h1 : IsConnectedSet G {x1, u, w} := isConnectedSet_insert_of_adj G
              (isConnectedSet_pair_s5 G huw) (mem_insert_of_mem (mem_singleton_self w)) hwx1.symm
            have hset : ({x1, u, w} : Finset V) = {u, w, x1} := by ext t; simp [or_left_comm, or_comm]
            rwa [← hset]
          have h1 : IsConnectedSet G {m1, u, w, x1} := isConnectedSet_insert_of_adj G hconn3
            (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self x1))) hx1m1.symm
          have hset : ({m1, u, w, x1} : Finset V) = {u, w, x1, m1} := by ext t; simp [or_left_comm, or_comm]
          rwa [← hset]
        have h4c0 : ({u, w, x1, m1} : Finset V).card ≤ 4 :=
          (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
            (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))))
        have h4c : ({u, w, x1, m1} : Finset V).card ≤ Ca.card - 4 := by omega
        have hsub_all : M'.filter (fun x => G.Adj x m1) ⊆ M'.erase m1 := fun x hx =>
          mem_erase.mpr ⟨G.ne_of_adj (mem_filter.mp hx).2, (mem_filter.mp hx).1⟩
        have heq_m1 := eq_of_subset_of_card_le hsub_all (by rw [card_erase_of_mem hm1M', hm1_all])
        refine h_from_D' {u, w, x1, m1}
          (insert_subset (mem_insert_self u Ca) (insert_subset (mem_insert_of_mem hwC)
            (insert_subset (mem_insert_of_mem hx1C) (singleton_subset_iff.mpr (mem_insert_of_mem hm1C)))))
          (mem_insert_self u _) h4c hconn4 (fun t ht => ?_)
        rcases mem_insert.mp ht with rfl | htC
        · exact Or.inl (mem_insert_self _ _)
        · by_cases htw : t = w; exact Or.inl (by simp [htw])
          by_cases htN0 : t ∈ N0
          · exact Or.inr ⟨w, by simp, (G.mem_neighborFinset w t).mp (mem_inter.mp htN0).1⟩
          · have htM : t ∈ M := mem_sdiff.mpr ⟨htC, fun h => by
              rcases mem_insert.mp h with heq | h'; exact htw heq; exact htN0 h'⟩
            have htU : t ∉ Ua := fun hU => by
              have : t ∈ MU := mem_inter.mpr ⟨htM, hU⟩
              have hcard := card_le_card (singleton_subset_iff.mpr this); rw [card_singleton] at hcard; omega
            have htM' : t ∈ M' := mem_sdiff.mpr ⟨htM, htU⟩
            by_cases htm1 : t = m1; exact Or.inl (by simp [htm1])
            have hmem : t ∈ M'.filter (fun x => G.Adj x m1) := heq_m1 ▸ mem_erase.mpr ⟨htm1, htM'⟩
            exact Or.inr ⟨m1, by simp, (mem_filter.mp hmem).2.symm⟩
      · push Not at hex_univM
        have hlb_each : ∀ m ∈ M', 7 - M'.card ≤ (N0.filter (fun v => G.Adj v m)).card := fun m hm => by
          have hmC := (mem_sdiff.mp (mem_sdiff.mp hm).1).1
          have hsub : G.neighborFinset m ∩ Ca ⊆ N0.filter (fun v => G.Adj v m) ∪ M'.filter (fun x => G.Adj x m) := fun t ht => by
            have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
            by_cases htn : t ∈ insert w N0
            · rcases mem_insert.mp htn with heq | htN0
              · exact absurd (heq ▸ hmt).symm (fun h => (mem_sdiff.mp (mem_sdiff.mp hm).1).2
                  (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset w m).mpr h, hmC⟩)))
              · exact mem_union_left _ (mem_filter.mpr ⟨htN0, hmt.symm⟩)
            · have htM : t ∈ M := mem_sdiff.mpr ⟨htC, htn⟩
              have htU : t ∉ Ua := fun hU => by
                have : t ∈ MU := mem_inter.mpr ⟨htM, hU⟩
                have hcard := card_le_card (singleton_subset_iff.mpr this); rw [card_singleton] at hcard; omega
              exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨htM, htU⟩, hmt.symm⟩)
          have h1 := (card_le_card hsub).trans (card_union_le _ _)
          have hsub_all : M'.filter (fun x => G.Adj x m) ⊆ M'.erase m := fun x hx =>
            mem_erase.mpr ⟨G.ne_of_adj (mem_filter.mp hx).2, (mem_filter.mp hx).1⟩
          have hlt : (M'.filter (fun x => G.Adj x m)).card < M'.card - 1 := by
            have hle := (card_le_card hsub_all).trans (by rw [card_erase_of_mem hm])
            have hne := hex_univM m hm; omega
          have := hM'5_deg m hm; omega
        have hsum_lb : M'.card * (7 - M'.card) ≤ ∑ m ∈ M', (N0.filter (fun v => G.Adj v m)).card := by
          calc M'.card * (7 - M'.card) = ∑ _m ∈ M', (7 - M'.card) := by simp
            _ ≤ ∑ m ∈ M', (N0.filter (fun v => G.Adj v m)).card := Finset.sum_le_sum hlb_each
        have hex_hit : ∃ x ∈ N0, 3 ≤ (M'.filter (fun m => G.Adj x m)).card := by
          by_contra hno; push Not at hno
          have hsum_ub : ∑ m ∈ M', (N0.filter (fun v => G.Adj v m)).card ≤ 8 := by
            have hcomm : ∑ m ∈ M', (N0.filter (fun v => G.Adj v m)).card =
                ∑ v ∈ N0, (M'.filter (fun m => G.Adj v m)).card := by
              simp only [Finset.card_filter]; exact Finset.sum_comm
            rw [hcomm]
            calc ∑ v ∈ N0, (M'.filter (fun m => G.Adj v m)).card
                ≤ ∑ _v ∈ N0, 2 := Finset.sum_le_sum fun v hv => by have := hno v hv; omega
              _ = 2 * N0.card := by simp [mul_comm]
              _ = 8 := by rw [hN0_eq4]
          rcases (show Ca.card = 8 ∨ Ca.card = 9 ∨ Ca.card = 10 by omega) with hc8 | hc9 | hc10
          · have hM'3 : M'.card = 3 := by omega
            rw [hM'3] at hsum_lb; simp only [Nat.reduceSub, Nat.reduceMul] at hsum_lb; omega
          · have hM'4 : M'.card = 4 := by omega
            rw [hM'4] at hsum_lb; simp only [Nat.reduceSub, Nat.reduceMul] at hsum_lb; omega
          · have hM'5 : M'.card = 5 := by omega
            rw [hM'5] at hsum_lb; simp only [Nat.reduceSub, Nat.reduceMul] at hsum_lb; omega
        obtain ⟨x, hxN0, hxhit⟩ := hex_hit
        have hxC := hN0_sub hxN0
        have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (mem_inter.mp hxN0).1
        have hconn3 : IsConnectedSet G {u, w, x} := by
          have h1 : IsConnectedSet G {x, u, w} := isConnectedSet_insert_of_adj G
            (isConnectedSet_pair_s5 G huw) (mem_insert_of_mem (mem_singleton_self w)) hwx.symm
          have hset : ({x, u, w} : Finset V) = {u, w, x} := by ext t; simp [or_left_comm, or_comm]
          rwa [← hset]
        have h_undom : ((insert u Ca).filter (fun t => t ∉ ({u, w, x} : Finset V) ∧
            ∀ d ∈ ({u, w, x} : Finset V), ¬ G.Adj d t)).card ≤ Ca.card - 8 := by
          have hsub : (insert u Ca).filter (fun t => t ∉ ({u, w, x} : Finset V) ∧
              ∀ d ∈ ({u, w, x} : Finset V), ¬ G.Adj d t) ⊆ M' \ M'.filter (fun m => G.Adj x m) := fun t ht => by
            have ht1 := (mem_filter.mp ht).1; have ht2 := (mem_filter.mp ht).2.1; have ht3 := (mem_filter.mp ht).2.2
            have htne_u : t ≠ u := fun h => ht2 (by rw [h]; exact mem_insert_self u _)
            have htC : t ∈ Ca := (mem_insert.mp ht1).resolve_left htne_u
            have htne_w : t ≠ w := fun h => ht2 (by rw [h]; simp)
            have htnN0 : t ∉ N0 := fun h => ht3 w (by simp) ((G.mem_neighborFinset w t).mp (mem_inter.mp h).1)
            have htU : t ∉ Ua := fun h => ht3 u (by simp) ((G.mem_neighborFinset u t).mp (mem_inter.mp h).1)
            exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨htC, fun h => by
              rcases mem_insert.mp h with heq | h'; exact htne_w heq; exact htnN0 h'⟩, htU⟩,
              fun h => ht3 x (by simp) (mem_filter.mp h).2⟩
          have h1 := card_le_card hsub
          rw [Finset.card_sdiff_of_subset (filter_subset _ _)] at h1; omega
        obtain ⟨D', hD's, huD', hD'c, hD'conn, hD'dom⟩ :=
          extend_cds_s5 G (insert u Ca) h_uCa_conn u (mem_insert_self u Ca)
            (Ca.card - 8) {u, w, x}
            (insert_subset (mem_insert_self u Ca) (insert_subset (mem_insert_of_mem hwC)
              (singleton_subset_iff.mpr (mem_insert_of_mem hxC))))
            (mem_insert_self u _) hconn3 h_undom
        have h3c : ({u, w, x} : Finset V).card ≤ 3 :=
          (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))
        exact h_from_D' D' hD's huD' (by omega) hD'conn hD'dom

/-- **Helper 4a**: CDS on a connected 10-vertex fibre `C` with `δ ≥ 4` and hub `r` (`R ⊆ N(r) ∩ C`, `|Z'| ≤ 4`):
    gives `D ⊆ insert r C` (`r ∈ D, D.card ≤ 5`, and `D.card ≤ 4` when `Z' = ∅`). -/
private lemma ten_cds_from_hub_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C R Z' : Finset V) (r : V) (hrC : r ∉ C)
    (hC10 : C.card = 10) (hC_conn : (G.induce (C : Set V)).Connected)
    (hR_sub : R ⊆ C) (hR_adj : ∀ w ∈ R, G.Adj r w)
    (hZ'_4 : Z'.card ≤ 4)
    (hdeg4 : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ C).card)
    (hdeg5 : ∀ v ∈ C \ (R ∪ Z'), 5 ≤ (G.neighborFinset v ∩ C).card)
    (hR_ne : R.Nonempty) :
    (∃ D ⊆ insert r C, r ∈ D ∧ D.card ≤ 5 ∧ IsConnectedSet G D ∧
      ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) ∧
    (Z' = ∅ → ∃ D ⊆ insert r C, r ∈ D ∧ D.card ≤ 4 ∧ IsConnectedSet G D ∧
      ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) := by
  classical
  obtain ⟨w, hwR⟩ := hR_ne
  have hwC := hR_sub hwR
  have hrw : G.Adj r w := hR_adj w hwR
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
  have hM_c : (insert w N0).card + M.card = C.card := by
    rw [Finset.card_sdiff_of_subset (insert_subset hwC hN0_sub)]
    have := card_le_card (insert_subset hwC hN0_sub); omega
  rw [card_insert_of_notMem hwnN0, hC10] at hM_c
  have hM'_c : MR.card + M'.card = M.card := by
    simp [MR, M', Finset.card_inter_add_card_sdiff]
  have h_ext : ∀ k : ℕ, ∀ S0 : Finset V, S0 ⊆ insert r C → r ∈ S0 → w ∈ S0 → S0.card ≤ k →
      IsConnectedSet G S0 →
      (M' \ M'.filter (fun t => t ∈ S0 ∨ ∃ d ∈ S0, G.Adj d t)).card ≤ k - S0.card →
      ∃ D ⊆ insert r C, r ∈ D ∧ D.card ≤ k ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
    intro k S0 hS0s hrS0 hwS0 _hS0c hS0conn hrem
    let rem := M' \ M'.filter (fun t => t ∈ S0 ∨ ∃ d ∈ S0, G.Adj d t)
    have h_undom : ((insert r C).filter (fun t => t ∉ S0 ∧ ∀ d ∈ S0, ¬ G.Adj d t)).card ≤ k - S0.card := by
      have hsub : (insert r C).filter (fun t => t ∉ S0 ∧ ∀ d ∈ S0, ¬ G.Adj d t) ⊆ rem := fun t ht => by
        have ht1 := (mem_filter.mp ht).1; have ht2 := (mem_filter.mp ht).2.1; have ht3 := (mem_filter.mp ht).2.2
        have htr : t ≠ r := fun h => ht2 (h ▸ hrS0)
        have htC : t ∈ C := (mem_insert.mp ht1).resolve_left htr
        have htw : t ≠ w := fun h => ht2 (h ▸ hwS0)
        have htnN0 : t ∉ N0 := fun h => ht3 w hwS0 ((G.mem_neighborFinset w t).mp (mem_inter.mp h).1)
        have htR : t ∉ R := fun h => ht3 r hrS0 (hR_adj t h)
        have htM' : t ∈ M' := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨htC, fun h => by
          rcases mem_insert.mp h with heq | h'; exact htw heq; exact htnN0 h'⟩, htR⟩
        exact mem_sdiff.mpr ⟨htM', fun h => by
          rcases (mem_filter.mp h).2 with h1 | ⟨d, hd, hdt⟩
          · exact ht2 h1
          · exact ht3 d hd hdt⟩
      exact (card_le_card hsub).trans hrem
    obtain ⟨D, hDs, hrD, hDc, hDconn, hDdom⟩ :=
      extend_cds_s5 G (insert r C) h_rC_conn r (mem_insert_self r C) (k - S0.card) S0 hS0s hrS0 hS0conn h_undom
    exact ⟨D, hDs, hrD, by omega, hDconn, fun v hv => hDdom v (mem_insert_of_mem hv)⟩
  have hS2_sub : ({r, w} : Finset V) ⊆ insert r C :=
    insert_subset (mem_insert_self r C) (singleton_subset_iff.mpr (mem_insert_of_mem hwC))
  have hS2_c : ({r, w} : Finset V).card ≤ 2 := (card_insert_le _ _).trans (by rw [card_singleton])
  have hS2_conn : IsConnectedSet G {r, w} := isConnectedSet_pair_s5 G hrw
  have h_M'_dom_le : ∀ S0 : Finset V,
      (M' \ M'.filter (fun t => t ∈ S0 ∨ ∃ d ∈ S0, G.Adj d t)).card ≤ M'.card := fun S0 =>
    card_le_card sdiff_subset
  -- Helper: `hit(m)` and `deg_{M'}(m)` relation for any `m ∈ M'`:
  have h_m_lb : ∀ m ∈ M',
      (if m ∈ Z' then 4 else 5) ≤ ((N0 ∪ MR).filter (fun v => G.Adj v m)).card +
        (M'.filter (fun x => G.Adj x m)).card := fun m hm => by
    have hmC := (mem_sdiff.mp (mem_sdiff.mp hm).1).1
    have hmR : m ∉ R := (mem_sdiff.mp hm).2
    have hsub : G.neighborFinset m ∩ C ⊆
        (N0 ∪ MR).filter (fun v => G.Adj v m) ∪ M'.filter (fun x => G.Adj x m) := fun t ht => by
      have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
      by_cases htn : t ∈ insert w N0
      · rcases mem_insert.mp htn with heq | htN0
        · exact absurd (heq ▸ hmt).symm (fun h => (mem_sdiff.mp (mem_sdiff.mp hm).1).2
            (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset w m).mpr h, hmC⟩)))
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_left _ htN0, hmt.symm⟩)
      · have htM : t ∈ M := mem_sdiff.mpr ⟨htC, htn⟩
        by_cases htR : t ∈ R
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_right _ (mem_inter.mpr ⟨htM, htR⟩), hmt.symm⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨htM, htR⟩, hmt.symm⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    by_cases hmZ : m ∈ Z'
    · rw [if_pos hmZ]; exact (hdeg4 m hmC).trans h1
    · rw [if_neg hmZ]; exact (hdeg5 m (mem_sdiff.mpr ⟨hmC, fun h => (mem_union.mp h).elim hmR hmZ⟩)).trans h1
  -- Helper: from `x ∈ N0 ∪ MR`, build `{r, w, x}`!
  have hS3_of : ∀ x ∈ N0 ∪ MR, ∃ S0 : Finset V, S0 ⊆ insert r C ∧ r ∈ S0 ∧ w ∈ S0 ∧ x ∈ S0 ∧
      S0.card ≤ 3 ∧ IsConnectedSet G S0 := fun x hx => by
    rcases mem_union.mp hx with hxN0 | hxMR
    · have hxC := hN0_sub hxN0; have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (mem_inter.mp hxN0).1
      refine ⟨{r, w, x}, insert_subset (mem_insert_self r C) (insert_subset (mem_insert_of_mem hwC)
        (singleton_subset_iff.mpr (mem_insert_of_mem hxC))), by simp, by simp, by simp,
        (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton]))), ?_⟩
      have h1 : IsConnectedSet G {x, r, w} := isConnectedSet_insert_of_adj G hS2_conn
        (mem_insert_of_mem (mem_singleton_self w)) hwx.symm
      have hset : ({x, r, w} : Finset V) = {r, w, x} := by ext t; simp [or_left_comm, or_comm]
      rwa [← hset]
    · have hxC := (mem_sdiff.mp (mem_inter.mp hxMR).1).1
      have hrx : G.Adj r x := hR_adj x (mem_inter.mp hxMR).2
      refine ⟨{r, w, x}, insert_subset (mem_insert_self r C) (insert_subset (mem_insert_of_mem hwC)
        (singleton_subset_iff.mpr (mem_insert_of_mem hxC))), by simp, by simp, by simp,
        (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton]))), ?_⟩
      have h1 : IsConnectedSet G {x, r, w} := isConnectedSet_insert_of_adj G hS2_conn (mem_insert_self r _) hrx.symm
      have hset : ({x, r, w} : Finset V) = {r, w, x} := by ext t; simp [or_left_comm, or_comm]
      rwa [← hset]
  -- Helper: from `x1 ∈ N0 ∪ MR`, `m1 ∈ M'` with `G.Adj x1 m1`, build `{r, w, x1, m1}`!
  have hS4_of : ∀ x1 ∈ N0 ∪ MR, ∀ m1 ∈ M', G.Adj x1 m1 →
      ∃ S0 : Finset V, S0 ⊆ insert r C ∧ r ∈ S0 ∧ w ∈ S0 ∧ x1 ∈ S0 ∧ m1 ∈ S0 ∧
        S0.card ≤ 4 ∧ IsConnectedSet G S0 := fun x1 hx1 m1 hm1 hx1m1 => by
    obtain ⟨S3, hS3s, hrS3, hwS3, hx1S3, hS3c, hS3conn⟩ := hS3_of x1 hx1
    have hm1C := (mem_sdiff.mp (mem_sdiff.mp hm1).1).1
    refine ⟨insert m1 S3, insert_subset (mem_insert_of_mem hm1C) hS3s,
      mem_insert_of_mem hrS3, mem_insert_of_mem hwS3, mem_insert_of_mem hx1S3, mem_insert_self m1 S3,
      (card_insert_le _ _).trans (by omega),
      isConnectedSet_insert_of_adj G hS3conn hx1S3 hx1m1.symm⟩
  -- Part 1: `D.card ≤ 5` (always)
  have hpart1 : ∃ D ⊆ insert r C, r ∈ D ∧ D.card ≤ 5 ∧ IsConnectedSet G D ∧
      ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
    by_cases hM'3 : M'.card ≤ 3
    · exact h_ext 5 {r, w} hS2_sub (by simp) (by simp) (by omega) hS2_conn ((h_M'_dom_le _).trans (by omega))
    · have hN0_MR_le : (N0 ∪ MR).card ≤ 5 := by
        have hdisj : Disjoint N0 MR := Finset.disjoint_left.mpr fun t ht1 ht2 =>
          (mem_sdiff.mp (mem_inter.mp ht2).1).2 (mem_insert_of_mem ht1)
        rw [card_union_of_disjoint hdisj]; omega
      by_cases hM'4 : M'.card = 4
      · by_cases hex_x : ∃ x ∈ N0 ∪ MR, 2 ≤ (M'.filter (fun m => G.Adj x m)).card
        · obtain ⟨x, hx, hxh⟩ := hex_x
          obtain ⟨S3, hS3s, hrS3, hwS3, hxS3, hS3c, hS3conn⟩ := hS3_of x hx
          refine h_ext 5 S3 hS3s hrS3 hwS3 (by omega) hS3conn ?_
          have hsub : M'.filter (fun m => G.Adj x m) ⊆ M'.filter (fun t => t ∈ S3 ∨ ∃ d ∈ S3, G.Adj d t) :=
            fun m hm => mem_filter.mpr ⟨(mem_filter.mp hm).1, Or.inr ⟨x, hxS3, (mem_filter.mp hm).2⟩⟩
          have h1 := card_le_card hsub
          rw [Finset.card_sdiff_of_subset (filter_subset _ _)]; omega
        · push Not at hex_x
          have hsum_ub : ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card ≤ 5 := by
            have hcomm : ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card =
                ∑ v ∈ N0 ∪ MR, (M'.filter (fun m => G.Adj v m)).card := by
              simp only [Finset.card_filter]; exact Finset.sum_comm
            rw [hcomm]
            calc ∑ v ∈ N0 ∪ MR, (M'.filter (fun m => G.Adj v m)).card
                ≤ ∑ _v ∈ N0 ∪ MR, 1 := Finset.sum_le_sum fun v hv => by have := hex_x v hv; omega
              _ = (N0 ∪ MR).card := by simp
              _ ≤ 5 := hN0_MR_le
          by_cases hex_m : ∃ m1 ∈ M', (M'.filter (fun x => G.Adj x m1)).card = 3
          · obtain ⟨m1, hm1, hm1_3⟩ := hex_m
            have hhit_pos : 0 < ((N0 ∪ MR).filter (fun v => G.Adj v m1)).card := by
              have := h_m_lb m1 hm1; split_ifs at this <;> omega
            obtain ⟨x1, hx1⟩ := card_pos.mp hhit_pos
            obtain ⟨S4, hS4s, hrS4, hwS4, _, hm1S4, hS4c, hS4conn⟩ :=
              hS4_of x1 (mem_filter.mp hx1).1 m1 hm1 (mem_filter.mp hx1).2
            refine h_ext 5 S4 hS4s hrS4 hwS4 (by omega) hS4conn ?_
            have hsub : insert m1 (M'.filter (fun x => G.Adj x m1)) ⊆
                M'.filter (fun t => t ∈ S4 ∨ ∃ d ∈ S4, G.Adj d t) := fun t ht => by
              rcases mem_insert.mp ht with rfl | ht'
              · exact mem_filter.mpr ⟨hm1, Or.inl hm1S4⟩
              · exact mem_filter.mpr ⟨(mem_filter.mp ht').1, Or.inr ⟨m1, hm1S4, (mem_filter.mp ht').2.symm⟩⟩
            have hm1n : m1 ∉ M'.filter (fun x => G.Adj x m1) := fun h => G.irrefl (mem_filter.mp h).2
            have h1 := card_le_card hsub; rw [card_insert_of_notMem hm1n, hm1_3] at h1
            rw [Finset.card_sdiff_of_subset (filter_subset _ _)]; omega
          · push Not at hex_m
            have hlb_each : ∀ m ∈ M', 2 ≤ ((N0 ∪ MR).filter (fun v => G.Adj v m)).card := fun m hm => by
              have hsub : M'.filter (fun x => G.Adj x m) ⊆ M'.erase m := fun x hx =>
                mem_erase.mpr ⟨G.ne_of_adj (mem_filter.mp hx).2, (mem_filter.mp hx).1⟩
              have hle := (card_le_card hsub).trans (by rw [card_erase_of_mem hm, hM'4])
              have hne := hex_m m hm
              have := h_m_lb m hm; split_ifs at this <;> omega
            have hsum_lb : 8 ≤ ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card := by
              calc 8 = ∑ _m ∈ M', 2 := by simp [hM'4]
                _ ≤ ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card := Finset.sum_le_sum hlb_each
            omega
      · have hM'5 : M'.card = 5 := by omega
        have hN0_eq4 : N0.card = 4 := by omega
        have hMR0 : MR.card = 0 := by omega
        have hNR_eq4 : (N0 ∪ MR).card = 4 := by
          have hdisj : Disjoint N0 MR := Finset.disjoint_left.mpr fun t ht1 ht2 =>
            (mem_sdiff.mp (mem_inter.mp ht2).1).2 (mem_insert_of_mem ht1)
          rw [card_union_of_disjoint hdisj, hN0_eq4, hMR0]
        by_cases hex_x : ∃ x ∈ N0 ∪ MR, 3 ≤ (M'.filter (fun m => G.Adj x m)).card
        · obtain ⟨x, hx, hxh⟩ := hex_x
          obtain ⟨S3, hS3s, hrS3, hwS3, hxS3, hS3c, hS3conn⟩ := hS3_of x hx
          refine h_ext 5 S3 hS3s hrS3 hwS3 (by omega) hS3conn ?_
          have hsub : M'.filter (fun m => G.Adj x m) ⊆ M'.filter (fun t => t ∈ S3 ∨ ∃ d ∈ S3, G.Adj d t) :=
            fun m hm => mem_filter.mpr ⟨(mem_filter.mp hm).1, Or.inr ⟨x, hxS3, (mem_filter.mp hm).2⟩⟩
          have h1 := card_le_card hsub
          rw [Finset.card_sdiff_of_subset (filter_subset _ _)]; omega
        · push Not at hex_x
          have hsum_ub : ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card ≤ 8 := by
            have hcomm : ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card =
                ∑ v ∈ N0 ∪ MR, (M'.filter (fun m => G.Adj v m)).card := by
              simp only [Finset.card_filter]; exact Finset.sum_comm
            rw [hcomm]
            calc ∑ v ∈ N0 ∪ MR, (M'.filter (fun m => G.Adj v m)).card
                ≤ ∑ _v ∈ N0 ∪ MR, 2 := Finset.sum_le_sum fun v hv => by have := hex_x v hv; omega
              _ = 2 * (N0 ∪ MR).card := by simp [mul_comm]
              _ = 8 := by rw [hNR_eq4]
          by_cases hex_m0 : ∃ m0 ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m0)).card = 0
          · obtain ⟨m0, hm0, hm0_0⟩ := hex_m0
            have hm0_all : (M'.filter (fun x => G.Adj x m0)).card = 4 := by
              have hsub : M'.filter (fun x => G.Adj x m0) ⊆ M'.erase m0 := fun x hx =>
                mem_erase.mpr ⟨G.ne_of_adj (mem_filter.mp hx).2, (mem_filter.mp hx).1⟩
              have hle := (card_le_card hsub).trans (by rw [card_erase_of_mem hm0, hM'5])
              have := h_m_lb m0 hm0; split_ifs at this <;> omega
            have hm0_eq : M'.filter (fun x => G.Adj x m0) = M'.erase m0 :=
              eq_of_subset_of_card_le (fun x hx => mem_erase.mpr ⟨G.ne_of_adj (mem_filter.mp hx).2, (mem_filter.mp hx).1⟩)
                (by rw [card_erase_of_mem hm0, hM'5, hm0_all])
            have hex_m1 : ∃ m1 ∈ M'.erase m0, 0 < ((N0 ∪ MR).filter (fun v => G.Adj v m1)).card := by
              by_contra hno; push Not at hno
              have hsubZ : M' ⊆ Z' := fun m hm => by
                by_cases hmm0 : m = m0
                · subst hmm0
                  by_contra hm0nZ
                  have hlb := h_m_lb m hm0; simp only [hm0nZ, ite_false, hm0_0] at hlb
                  have hle : (M'.filter (fun x => G.Adj x m)).card ≤ 4 := by rw [hm0_all]
                  omega
                · have hmm0' : m ∈ M'.erase m0 := mem_erase.mpr ⟨hmm0, hm⟩
                  have hm_0 : ((N0 ∪ MR).filter (fun v => G.Adj v m)).card = 0 := Nat.eq_zero_of_le_zero (hno m hmm0')
                  by_contra hmnZ
                  have hlb := h_m_lb m hm; simp only [hmnZ, ite_false, hm_0] at hlb
                  have hsub : M'.filter (fun x => G.Adj x m) ⊆ M'.erase m := fun x hx =>
                    mem_erase.mpr ⟨G.ne_of_adj (mem_filter.mp hx).2, (mem_filter.mp hx).1⟩
                  have hle := (card_le_card hsub).trans (by rw [card_erase_of_mem hm, hM'5])
                  omega
              have hle := (card_le_card hsubZ).trans hZ'_4; omega
            obtain ⟨m1, hm1_e, hm1_pos⟩ := hex_m1
            have hm1 := (mem_erase.mp hm1_e).2
            obtain ⟨x1, hx1⟩ := card_pos.mp hm1_pos
            obtain ⟨S4, hS4s, hrS4, hwS4, _, hm1S4, hS4c, hS4conn⟩ :=
              hS4_of x1 (mem_filter.mp hx1).1 m1 hm1 (mem_filter.mp hx1).2
            have hm1m0 : G.Adj m1 m0 := by
              have hmem : m1 ∈ M'.filter (fun x => G.Adj x m0) := hm0_eq ▸ hm1_e
              exact (mem_filter.mp hmem).2
            have hm0C := (mem_sdiff.mp (mem_sdiff.mp hm0).1).1
            have heq_rem : M' \ M'.filter (fun t => t ∈ insert m0 S4 ∨ ∃ d ∈ insert m0 S4, G.Adj d t) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro t ht
              have htM' := (mem_sdiff.mp ht).1
              have hno := (mem_sdiff.mp ht).2
              by_cases htm0 : t = m0
              · exact hno (mem_filter.mpr ⟨htM', Or.inl (htm0 ▸ mem_insert_self m0 S4)⟩)
              · have hmem : t ∈ M'.filter (fun x => G.Adj x m0) := hm0_eq ▸ mem_erase.mpr ⟨htm0, htM'⟩
                exact hno (mem_filter.mpr ⟨htM', Or.inr ⟨m0, mem_insert_self m0 S4, (mem_filter.mp hmem).2.symm⟩⟩)
            have hm0_le5 : (insert m0 S4).card ≤ 5 := (card_insert_le m0 S4).trans (by omega)
            refine h_ext 5 (insert m0 S4) (insert_subset (mem_insert_of_mem hm0C) hS4s)
              (mem_insert_of_mem hrS4) (mem_insert_of_mem hwS4) hm0_le5
              (isConnectedSet_insert_of_adj G hS4conn hm1S4 hm1m0.symm) ?_
            rw [heq_rem, card_empty]; omega
          · push Not at hex_m0
            by_cases hex_m : ∃ m1 ∈ M', 3 ≤ (M'.filter (fun x => G.Adj x m1)).card
            · obtain ⟨m1, hm1, hm1_3⟩ := hex_m
              have hm1_pos : 0 < ((N0 ∪ MR).filter (fun v => G.Adj v m1)).card := Nat.pos_of_ne_zero (hex_m0 m1 hm1)
              obtain ⟨x1, hx1⟩ := card_pos.mp hm1_pos
              obtain ⟨S4, hS4s, hrS4, hwS4, _, hm1S4, hS4c, hS4conn⟩ :=
                hS4_of x1 (mem_filter.mp hx1).1 m1 hm1 (mem_filter.mp hx1).2
              refine h_ext 5 S4 hS4s hrS4 hwS4 (by omega) hS4conn ?_
              have hsub : insert m1 (M'.filter (fun x => G.Adj x m1)) ⊆
                  M'.filter (fun t => t ∈ S4 ∨ ∃ d ∈ S4, G.Adj d t) := fun t ht => by
                rcases mem_insert.mp ht with rfl | ht'
                · exact mem_filter.mpr ⟨hm1, Or.inl hm1S4⟩
                · exact mem_filter.mpr ⟨(mem_filter.mp ht').1, Or.inr ⟨m1, hm1S4, (mem_filter.mp ht').2.symm⟩⟩
              have hm1n : m1 ∉ M'.filter (fun x => G.Adj x m1) := fun h => G.irrefl (mem_filter.mp h).2
              have h1 := card_le_card hsub; rw [card_insert_of_notMem hm1n] at h1
              rw [Finset.card_sdiff_of_subset (filter_subset _ _)]; omega
            · push Not at hex_m
              have hlb_each : ∀ m ∈ M', 2 ≤ ((N0 ∪ MR).filter (fun v => G.Adj v m)).card := fun m hm => by
                have hlt := hex_m m hm
                have := h_m_lb m hm; split_ifs at this <;> omega
              have hsum_lb : 10 ≤ ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card := by
                calc 10 = ∑ _m ∈ M', 2 := by simp [hM'5]
                  _ ≤ ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card := Finset.sum_le_sum hlb_each
              omega
  refine ⟨hpart1, fun hZ'_empty => ?_⟩
  have hM'_5_all : ∀ m ∈ M', 5 ≤ (G.neighborFinset m ∩ C).card := fun m hm =>
    hdeg5 m (mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hm).1).1, fun h => by
      rcases mem_union.mp h with hR | hZ
      · exact (mem_sdiff.mp hm).2 hR
      · rw [hZ'_empty] at hZ; exact notMem_empty m hZ⟩)
  have h_m_lb5 : ∀ m ∈ M', 5 ≤ ((N0 ∪ MR).filter (fun v => G.Adj v m)).card +
      (M'.filter (fun x => G.Adj x m)).card := fun m hm => by
    have := h_m_lb m hm; rw [hZ'_empty] at this; simpa using this
  by_cases hM'2 : M'.card ≤ 2
  · exact h_ext 4 {r, w} hS2_sub (by simp) (by simp) (by omega) hS2_conn ((h_M'_dom_le _).trans (by omega))
  · have hN0_MR_le : (N0 ∪ MR).card ≤ 6 := by
      have hdisj : Disjoint N0 MR := Finset.disjoint_left.mpr fun t ht1 ht2 =>
        (mem_sdiff.mp (mem_inter.mp ht2).1).2 (mem_insert_of_mem ht1)
      rw [card_union_of_disjoint hdisj]; omega
    by_cases hM'3 : M'.card = 3
    · have hex_x : ∃ x ∈ N0 ∪ MR, 2 ≤ (M'.filter (fun m => G.Adj x m)).card := by
        by_contra hno; push Not at hno
        have hsum_ub : ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card ≤ 6 := by
          have hcomm : ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card =
              ∑ v ∈ N0 ∪ MR, (M'.filter (fun m => G.Adj v m)).card := by
            simp only [Finset.card_filter]; exact Finset.sum_comm
          rw [hcomm]
          calc ∑ v ∈ N0 ∪ MR, (M'.filter (fun m => G.Adj v m)).card
              ≤ ∑ _v ∈ N0 ∪ MR, 1 := Finset.sum_le_sum fun v hv => by have := hno v hv; omega
            _ = (N0 ∪ MR).card := by simp
            _ ≤ 6 := hN0_MR_le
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
    · by_cases hM'4 : M'.card = 4
      · have hNR5 : (N0 ∪ MR).card = 5 := by
          have hdisj : Disjoint N0 MR := Finset.disjoint_left.mpr fun t ht1 ht2 =>
            (mem_sdiff.mp (mem_inter.mp ht2).1).2 (mem_insert_of_mem ht1)
          rw [card_union_of_disjoint hdisj]; omega
        by_cases hex_x : ∃ x ∈ N0 ∪ MR, 3 ≤ (M'.filter (fun m => G.Adj x m)).card
        · obtain ⟨x, hx, hxh⟩ := hex_x
          obtain ⟨S3, hS3s, hrS3, hwS3, hxS3, hS3c, hS3conn⟩ := hS3_of x hx
          refine h_ext 4 S3 hS3s hrS3 hwS3 (by omega) hS3conn ?_
          have hsub : M'.filter (fun m => G.Adj x m) ⊆ M'.filter (fun t => t ∈ S3 ∨ ∃ d ∈ S3, G.Adj d t) :=
            fun m hm => mem_filter.mpr ⟨(mem_filter.mp hm).1, Or.inr ⟨x, hxS3, (mem_filter.mp hm).2⟩⟩
          have h1 := card_le_card hsub
          rw [Finset.card_sdiff_of_subset (filter_subset _ _)]; omega
        · push Not at hex_x
          have hsum_ub : ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card ≤ 10 := by
            have hcomm : ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card =
                ∑ v ∈ N0 ∪ MR, (M'.filter (fun m => G.Adj v m)).card := by
              simp only [Finset.card_filter]; exact Finset.sum_comm
            rw [hcomm]
            calc ∑ v ∈ N0 ∪ MR, (M'.filter (fun m => G.Adj v m)).card
                ≤ ∑ _v ∈ N0 ∪ MR, 2 := Finset.sum_le_sum fun v hv => by have := hex_x v hv; omega
              _ = 2 * (N0 ∪ MR).card := by simp [mul_comm]
              _ = 10 := by rw [hNR5]
          by_cases hex_m : ∃ m1 ∈ M', (M'.filter (fun x => G.Adj x m1)).card = 3
          · obtain ⟨m1, hm1, hm1_3⟩ := hex_m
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
          · push Not at hex_m
            have hlb_each : ∀ m ∈ M', 3 ≤ ((N0 ∪ MR).filter (fun v => G.Adj v m)).card := fun m hm => by
              have hsub : M'.filter (fun x => G.Adj x m) ⊆ M'.erase m := fun x hx =>
                mem_erase.mpr ⟨G.ne_of_adj (mem_filter.mp hx).2, (mem_filter.mp hx).1⟩
              have hle := (card_le_card hsub).trans (by rw [card_erase_of_mem hm, hM'4])
              have hne := hex_m m hm
              have := h_m_lb5 m hm; omega
            have hsum_lb : 12 ≤ ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card := by
              calc 12 = ∑ _m ∈ M', 3 := by simp [hM'4]
                _ ≤ ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card := Finset.sum_le_sum hlb_each
            omega
      · have hM'5 : M'.card = 5 := by omega
        have hN0_eq4 : N0.card = 4 := by omega
        have hMR0 : MR.card = 0 := by omega
        have hNR_eq4 : (N0 ∪ MR).card = 4 := by
          have hdisj : Disjoint N0 MR := Finset.disjoint_left.mpr fun t ht1 ht2 =>
            (mem_sdiff.mp (mem_inter.mp ht2).1).2 (mem_insert_of_mem ht1)
          rw [card_union_of_disjoint hdisj, hN0_eq4, hMR0]
        by_cases hex_x4 : ∃ x ∈ N0 ∪ MR, 4 ≤ (M'.filter (fun m => G.Adj x m)).card
        · obtain ⟨x, hx, hxh⟩ := hex_x4
          obtain ⟨S3, hS3s, hrS3, hwS3, hxS3, hS3c, hS3conn⟩ := hS3_of x hx
          refine h_ext 4 S3 hS3s hrS3 hwS3 (by omega) hS3conn ?_
          have hsub : M'.filter (fun m => G.Adj x m) ⊆ M'.filter (fun t => t ∈ S3 ∨ ∃ d ∈ S3, G.Adj d t) :=
            fun m hm => mem_filter.mpr ⟨(mem_filter.mp hm).1, Or.inr ⟨x, hxS3, (mem_filter.mp hm).2⟩⟩
          have h1 := card_le_card hsub
          rw [Finset.card_sdiff_of_subset (filter_subset _ _)]; omega
        · by_cases hex_m4 : ∃ m1 ∈ M', (M'.filter (fun x => G.Adj x m1)).card = 4
          · obtain ⟨m1, hm1, hm1_4⟩ := hex_m4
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
            have h1 := card_le_card hsub; rw [card_insert_of_notMem hm1n, hm1_4] at h1
            rw [Finset.card_sdiff_of_subset (filter_subset _ _)]; omega
          · by_cases hex_pair : ∃ x1 ∈ N0 ∪ MR, ∃ x2 ∈ N0 ∪ MR,
                M'.filter (fun m => G.Adj x1 m) ∪ M'.filter (fun m => G.Adj x2 m) = M'
            · obtain ⟨x1, hx1, x2, hx2, hcov⟩ := hex_pair
              obtain ⟨S3, hS3s, hrS3, hwS3, hx1S3, hS3c, hS3conn⟩ := hS3_of x1 hx1
              have hx2C : x2 ∈ C := by
                rcases mem_union.mp hx2 with h | h; exact hN0_sub h; exact (mem_sdiff.mp (mem_inter.mp h).1).1
              have hS4_conn : IsConnectedSet G (insert x2 S3) := by
                rcases mem_union.mp hx2 with hx2N0 | hx2MR
                · exact isConnectedSet_insert_of_adj G hS3conn hwS3
                    ((G.mem_neighborFinset w x2).mp (mem_inter.mp hx2N0).1).symm
                · exact isConnectedSet_insert_of_adj G hS3conn hrS3
                    (hR_adj x2 (mem_inter.mp hx2MR).2).symm
              refine h_ext 4 (insert x2 S3) (insert_subset (mem_insert_of_mem hx2C) hS3s)
                (mem_insert_of_mem hrS3) (mem_insert_of_mem hwS3)
                (by have := card_insert_le x2 S3; omega) hS4_conn ?_
              have hrem0 : M' \ M'.filter (fun t => t ∈ insert x2 S3 ∨ ∃ d ∈ insert x2 S3, G.Adj d t) = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]; intro t ht
                have htM' := (mem_sdiff.mp ht).1
                have hno := (mem_sdiff.mp ht).2
                have ht' : t ∈ M'.filter (fun m => G.Adj x1 m) ∪ M'.filter (fun m => G.Adj x2 m) := by
                  rw [hcov]; exact htM'
                rcases mem_union.mp ht' with h1 | h2
                · exact hno (mem_filter.mpr ⟨htM', Or.inr ⟨x1, mem_insert_of_mem hx1S3, (mem_filter.mp h1).2⟩⟩)
                · exact hno (mem_filter.mpr ⟨htM', Or.inr ⟨x2, mem_insert_self x2 S3, (mem_filter.mp h2).2⟩⟩)
              rw [hrem0, card_empty]; omega
            · push Not at hex_x4 hex_m4 hex_pair
              by_cases hex_x3 : ∃ x1 ∈ N0 ∪ MR, 3 ≤ (M'.filter (fun m => G.Adj x1 m)).card
              · obtain ⟨x1, hx1, hxh1⟩ := hex_x3
                have hmiss1_le2 : (M' \ M'.filter (fun m => G.Adj x1 m)).card ≤ 2 := by
                  rw [Finset.card_sdiff_of_subset (filter_subset _ _)]; omega
                have hmiss1_eq2 : (M' \ M'.filter (fun m => G.Adj x1 m)).card = 2 := by
                  have hlt := hex_x4 x1 hx1
                  rw [Finset.card_sdiff_of_subset (filter_subset _ _)]; omega
                obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp hmiss1_eq2
                have h_ab : ∀ x ∈ (N0 ∪ MR).erase x1, ¬ G.Adj x a ∨ ¬ G.Adj x b := fun x hx => by
                  by_contra hboth; push Not at hboth
                  have hcov : M'.filter (fun m => G.Adj x1 m) ∪ M'.filter (fun m => G.Adj x m) = M' := by
                    refine eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _)) ?_
                    have hsub : M' ⊆ M'.filter (fun m => G.Adj x1 m) ∪ M'.filter (fun m => G.Adj x m) := fun m hm => by
                      by_cases hm1 : G.Adj x1 m
                      · exact mem_union_left _ (mem_filter.mpr ⟨hm, hm1⟩)
                      · have hmm : m ∈ M' \ M'.filter (fun m => G.Adj x1 m) := mem_sdiff.mpr ⟨hm, fun h => hm1 (mem_filter.mp h).2⟩
                        rw [hab_eq] at hmm
                        rcases mem_insert.mp hmm with hma | hmb
                        · exact mem_union_right _ (mem_filter.mpr ⟨hm, hma ▸ hboth.1⟩)
                        · exact mem_union_right _ (mem_filter.mpr ⟨hm, (mem_singleton.mp hmb) ▸ hboth.2⟩)
                    exact card_le_card hsub
                  exact hex_pair x1 hx1 x (mem_erase.mp hx).2 hcov
                let E1 := ((N0 ∪ MR).erase x1).filter (fun x => ¬ G.Adj x a)
                let E2 := ((N0 ∪ MR).erase x1).filter (fun x => ¬ G.Adj x b)
                have hE_eq : E1 ∪ E2 = (N0 ∪ MR).erase x1 := by
                  ext x; simp only [E1, E2, mem_union, mem_filter]
                  exact ⟨fun h => h.elim (fun h1 => h1.1) (fun h2 => h2.1),
                    fun h => (h_ab x h).elim (fun ha => Or.inl ⟨h, ha⟩) (fun hb => Or.inr ⟨h, hb⟩)⟩
                have hE_sum : 3 ≤ E1.card + E2.card := by
                  have h1 : ((N0 ∪ MR).erase x1).card = 3 := by rw [card_erase_of_mem hx1, hNR_eq4]
                  have h2 := (card_le_card (subset_of_eq hE_eq.symm)).trans (card_union_le E1 E2)
                  omega
                have h_le1_hits : ∀ m ∈ M', m ∈ M' \ M'.filter (fun t => G.Adj x1 t) →
                    2 ≤ (((N0 ∪ MR).erase x1).filter (fun x => ¬ G.Adj x m)).card → False := fun m hm hmm h2 => by
                  have hm_no_x1 : ¬ G.Adj x1 m := fun h => (mem_sdiff.mp hmm).2 (mem_filter.mpr ⟨hm, h⟩)
                  have hsub_hit : (N0 ∪ MR).filter (fun v => G.Adj v m) ⊆
                      (N0 ∪ MR) \ insert x1 (((N0 ∪ MR).erase x1).filter (fun x => ¬ G.Adj x m)) := fun v hv => by
                    have hv1 := (mem_filter.mp hv).1; have hvm := (mem_filter.mp hv).2
                    refine mem_sdiff.mpr ⟨hv1, fun h => ?_⟩
                    rcases mem_insert.mp h with rfl | h'
                    · exact hm_no_x1 hvm
                    · exact (mem_filter.mp h').2 hvm
                  have hx1n : x1 ∉ ((N0 ∪ MR).erase x1).filter (fun x => ¬ G.Adj x m) := fun h =>
                    (mem_erase.mp (mem_filter.mp h).1).1 rfl
                  have hsub_ins : insert x1 (((N0 ∪ MR).erase x1).filter (fun x => ¬ G.Adj x m)) ⊆ N0 ∪ MR :=
                    insert_subset hx1 (fun x hx => (mem_erase.mp (mem_filter.mp hx).1).2)
                  have h1 := card_le_card hsub_hit
                  rw [Finset.card_sdiff_of_subset hsub_ins, card_insert_of_notMem hx1n, hNR_eq4] at h1
                  have hlt4 : (M'.filter (fun x => G.Adj x m)).card < 4 := by
                    have hsub : M'.filter (fun x => G.Adj x m) ⊆ M'.erase m := fun x hx =>
                      mem_erase.mpr ⟨G.ne_of_adj (mem_filter.mp hx).2, (mem_filter.mp hx).1⟩
                    have hle := (card_le_card hsub).trans (by rw [card_erase_of_mem hm, hM'5])
                    have hne := hex_m4 m hm; omega
                  have := h_m_lb5 m hm; omega
                have haM : a ∈ M' := (mem_sdiff.mp (hab_eq ▸ mem_insert_self a {b})).1
                have hbM : b ∈ M' := (mem_sdiff.mp (hab_eq ▸ mem_insert_of_mem (mem_singleton_self b))).1
                by_cases hE1 : 2 ≤ E1.card
                · exfalso; exact h_le1_hits a haM (hab_eq ▸ mem_insert_self a {b}) hE1
                · have hE2 : 2 ≤ (((N0 ∪ MR).erase x1).filter (fun x => ¬ G.Adj x b)).card := by
                    change 2 ≤ E2.card; omega
                  exfalso; exact h_le1_hits b hbM (hab_eq ▸ mem_insert_of_mem (mem_singleton_self b)) hE2
              · push Not at hex_x3
                have hsum_ub : ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card ≤ 8 := by
                  have hcomm : ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card =
                      ∑ v ∈ N0 ∪ MR, (M'.filter (fun m => G.Adj v m)).card := by
                    simp only [Finset.card_filter]; exact Finset.sum_comm
                  rw [hcomm]
                  calc ∑ v ∈ N0 ∪ MR, (M'.filter (fun m => G.Adj v m)).card
                      ≤ ∑ _v ∈ N0 ∪ MR, 2 := Finset.sum_le_sum fun v hv => by have := hex_x3 v hv; omega
                    _ = 2 * (N0 ∪ MR).card := by simp [mul_comm]
                    _ = 8 := by rw [hNR_eq4]
                have hlb_each : ∀ m ∈ M', 2 ≤ ((N0 ∪ MR).filter (fun v => G.Adj v m)).card := fun m hm => by
                  have hsub : M'.filter (fun x => G.Adj x m) ⊆ M'.erase m := fun x hx =>
                    mem_erase.mpr ⟨G.ne_of_adj (mem_filter.mp hx).2, (mem_filter.mp hx).1⟩
                  have hle := (card_le_card hsub).trans (by rw [card_erase_of_mem hm, hM'5])
                  have hne := hex_m4 m hm
                  have := h_m_lb5 m hm; omega
                have hsum_lb : 10 ≤ ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card := by
                  calc 10 = ∑ _m ∈ M', 2 := by simp [hM'5]
                    _ ≤ ∑ m ∈ M', ((N0 ∪ MR).filter (fun v => G.Adj v m)).card := Finset.sum_le_sum hlb_each
                omega

/-- **Helper 4**: Closes `(Ca.card = 5, Cb.card = 10, Δ = 7)` via `Ls G < 10`. -/
lemma k1_ten_cds_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : u ≠ z) (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    {Δ : ℕ} (_hΔ7 : Δ = 7) (_hn : Fintype.card V = 10 + Δ)
    (Ca Cb : Finset V) (hza : z ∉ Ca) (hzb : z ∉ Cb) (_hua : u ∉ Ca) (hub : u ∉ Cb)
    (hdj : Disjoint Ca Cb) (hp : ∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb)
    (hnab : ∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b)
    (hCa5 : Ca.card = 5) (hCb10 : Cb.card = 10)
    (_hCa_min : ∀ v ∈ Ca, 3 ≤ (G.neighborFinset v ∩ Ca).card)
    (hCb_min : ∀ v ∈ Cb, 3 ≤ (G.neighborFinset v ∩ Cb).card) : False := by
  classical
  have hLs_cds : ∀ D : Finset V, D.card ≤ 7 → IsConnectedSet G D → IsDomSet G D → False := fun D hDc hDconn hDdom => by
    have hls := ls_ge_of_cds G D hDconn hDdom
    have h10 : (10 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by exact_mod_cast (show 10 ≤ Fintype.card V - D.card by omega)
    linarith [h10.trans hls]
  let Za := G.neighborFinset z ∩ Ca
  let Ua := G.neighborFinset u ∩ Ca
  let Zb := G.neighborFinset z ∩ Cb
  let Ub := G.neighborFinset u ∩ Cb
  have hZa_sub : Za ⊆ Ca := inter_subset_right
  have hUa_sub : Ua ⊆ Ca := inter_subset_right
  have hZb_sub : Zb ⊆ Cb := inter_subset_right
  have hUb_sub : Ub ⊆ Cb := inter_subset_right
  have hCa_sub_ZU : Ca ⊆ Za ∪ Ua := fun v hv => by
    by_contra hno
    have hnz : ¬ G.Adj z v := fun h => hno (mem_union_left _ (mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr h, hv⟩))
    have hnu : ¬ G.Adj u v := fun h => hno (mem_union_right _ (mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr h, hv⟩))
    have hsub : G.neighborFinset v ⊆ Ca.erase v := fun t ht => by
      have hadj := (G.mem_neighborFinset v t).mp ht
      by_cases htz : t = z; exact absurd (htz ▸ hadj).symm hnz
      by_cases htu : t = u; exact absurd (htu ▸ hadj).symm hnu
      rcases hp t htz htu with hta | htb
      · exact mem_erase.mpr ⟨hadj.ne.symm, hta⟩
      · exact absurd hadj (hnab v hv t htb)
    have h1 := card_le_card hsub; rw [card_erase_of_mem hv, hCa5] at h1
    have hdeg := hrest v (fun h => hza (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hZ_sum4 : Za.card + Zb.card ≤ 4 := by
    have hdisj : Disjoint Za Zb := Finset.disjoint_left.mpr fun t ht1 ht2 =>
      (Finset.disjoint_left.mp hdj) (hZa_sub ht1) (hZb_sub ht2)
    have hsub : Za ∪ Zb ⊆ G.neighborFinset z := fun t ht => by
      rcases mem_union.mp ht with h | h; exact (mem_inter.mp h).1; exact (mem_inter.mp h).1
    have h1 := card_le_card hsub; rw [card_union_of_disjoint hdisj, G.card_neighborFinset_eq_degree] at h1; omega
  have hCb_deg3_zu : ∀ v ∈ Cb, (G.neighborFinset v ∩ Cb).card = 3 → v ∈ Zb ∧ v ∈ Ub := fun v hv h3 => by
    have hzv : G.Adj z v := by
      by_contra hnz
      have hsub : G.neighborFinset v ⊆ insert u (G.neighborFinset v ∩ Cb) := fun t ht => by
        have hadj := (G.mem_neighborFinset v t).mp ht
        by_cases htz : t = z; exact absurd (htz ▸ hadj).symm hnz
        by_cases htu : t = u; rw [htu]; exact mem_insert_self u _
        rcases hp t htz htu with hta | htb
        · exact absurd hadj.symm (hnab t hta v hv)
        · exact mem_insert_of_mem (mem_inter.mpr ⟨ht, htb⟩)
      have h1 := (card_le_card hsub).trans (card_insert_le u _)
      have hdeg := hrest v (fun h => hzb (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
    have huv : G.Adj u v := by
      by_contra hnu
      have hsub : G.neighborFinset v ⊆ insert z (G.neighborFinset v ∩ Cb) := fun t ht => by
        have hadj := (G.mem_neighborFinset v t).mp ht
        by_cases htz : t = z; rw [htz]; exact mem_insert_self z _
        by_cases htu : t = u; exact absurd (htu ▸ hadj).symm hnu
        rcases hp t htz htu with hta | htb
        · exact absurd hadj.symm (hnab t hta v hv)
        · exact mem_insert_of_mem (mem_inter.mpr ⟨ht, htb⟩)
      have h1 := (card_le_card hsub).trans (card_insert_le z _)
      have hdeg := hrest v (fun h => hzb (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
    exact ⟨mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr hzv, hv⟩, mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr huv, hv⟩⟩
  have hCb_deg5 : ∀ v ∈ Cb \ (Zb ∪ Ub), 5 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv => by
    have hvC := (mem_sdiff.mp hv).1; have hno := (mem_sdiff.mp hv).2
    have hnz : ¬ G.Adj z v := fun h => hno (mem_union_left _ (mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr h, hvC⟩))
    have hnu : ¬ G.Adj u v := fun h => hno (mem_union_right _ (mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr h, hvC⟩))
    have hsub : G.neighborFinset v ⊆ G.neighborFinset v ∩ Cb := fun t ht => by
      have hadj := (G.mem_neighborFinset v t).mp ht
      by_cases htz : t = z; exact absurd (htz ▸ hadj).symm hnz
      by_cases htu : t = u; exact absurd (htu ▸ hadj).symm hnu
      rcases hp t htz htu with hta | htb
      · exact absurd hadj.symm (hnab t hta v hvC)
      · exact mem_inter.mpr ⟨ht, htb⟩
    have hdeg := hrest v (fun h => hzb (h ▸ hvC)); rw [← G.card_neighborFinset_eq_degree] at hdeg
    exact hdeg.trans (card_le_card hsub)
  have hV_eq : ∀ v : V, v = z ∨ v = u ∨ v ∈ Ca ∨ v ∈ Cb := fun v => by
    by_cases hvz : v = z; exact Or.inl hvz
    by_cases hvu : v = u; exact Or.inr (Or.inl hvu)
    rcases hp v hvz hvu with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))
  have h_dom_all : ∀ D : Finset V, z ∈ D → u ∈ D → (∀ v ∈ Cb, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) →
      IsDomSet G D := fun D hzD huD hCb_dom v => by
    rcases hV_eq v with h | h | hvCa | hvCb
    · rw [h]; exact ⟨z, hzD, mem_insert_self z _⟩
    · rw [h]; exact ⟨u, huD, mem_insert_self u _⟩
    · rcases mem_union.mp (hCa_sub_ZU hvCa) with hzv | huv
      · exact ⟨z, hzD, mem_insert_of_mem ((G.mem_neighborFinset v z).mpr ((G.mem_neighborFinset z v).mp (mem_inter.mp hzv).1).symm)⟩
      · exact ⟨u, huD, mem_insert_of_mem ((G.mem_neighborFinset v u).mpr ((G.mem_neighborFinset u v).mp (mem_inter.mp huv).1).symm)⟩
    · rcases hCb_dom v hvCb with hvD | ⟨d, hdD, hdv⟩
      · exact ⟨v, hvD, mem_insert_self v _⟩
      · exact ⟨d, hdD, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
  by_cases hCb_conn : (G.induce (Cb : Set V)).Connected
  · let D3 := Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card = 3)
    have hD3_le4 : D3.card ≤ 4 := by
      have hsub : D3 ⊆ Zb := fun v hv => (hCb_deg3_zu v (mem_filter.mp hv).1 (mem_filter.mp hv).2).1
      exact (card_le_card hsub).trans (by omega)
    by_cases hD3_ne : D3.Nonempty
    · obtain ⟨w0, hw0⟩ := hD3_ne
      have hw0C := (mem_filter.mp hw0).1
      have hw0zu := hCb_deg3_zu w0 hw0C (mem_filter.mp hw0).2
      have hzw0 : G.Adj z w0 := (G.mem_neighborFinset z w0).mp (mem_inter.mp hw0zu.1).1
      have huw0 : G.Adj u w0 := (G.mem_neighborFinset u w0).mp (mem_inter.mp hw0zu.2).1
      obtain ⟨D, hDs, hw0D, hDc, hDconn, hDsum⟩ :=
        conn_dom_deg3_le10_s5 G Cb (by omega) hCb_conn hCb_min hD3_le4 w0 hw0C (mem_filter.mp hw0).2
      let R3 := (Cb \ D).filter (fun v => (G.neighborFinset v ∩ Cb).card ≠ 3 ∧ ∀ d ∈ D, ¬ G.Adj d v)
      have h_R3_sum : D.card + R3.card ≤ 5 := hDsum
      have h_uCb_conn : (G.induce ((insert u Cb : Finset V) : Set V)).Connected :=
        isConnectedSet_to_induce_s5 G (isConnectedSet_insert_of_adj G
          ⟨⟨w0, hw0C⟩, fun x hx y hy => reachIn_of_induce hCb_conn hx hy⟩ hw0C huw0)
      have h_undom : ((insert u Cb).filter (fun t => t ∉ insert u D ∧
          ∀ d ∈ insert u D, ¬ G.Adj d t)).card ≤ R3.card := by
        have hsub : (insert u Cb).filter (fun t => t ∉ insert u D ∧ ∀ d ∈ insert u D, ¬ G.Adj d t) ⊆ R3 := fun t ht => by
          have ht1 := (mem_filter.mp ht).1; have ht2 := (mem_filter.mp ht).2.1; have ht3 := (mem_filter.mp ht).2.2
          have htu : t ≠ u := fun h => ht2 (h ▸ mem_insert_self u D)
          have htC : t ∈ Cb := (mem_insert.mp ht1).resolve_left htu
          have htD : t ∉ D := fun h => ht2 (mem_insert_of_mem h)
          have ht3n : (G.neighborFinset t ∩ Cb).card ≠ 3 := fun h3 => by
            have htu' := (hCb_deg3_zu t htC h3).2
            exact ht3 u (mem_insert_self u D) ((G.mem_neighborFinset u t).mp (mem_inter.mp htu').1)
          exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨htC, htD⟩, ht3n, fun d hd => ht3 d (mem_insert_of_mem hd)⟩
        exact card_le_card hsub
      obtain ⟨Db, hDbs, hsubDb, hDbc, hDbconn, hDbdom⟩ :=
        extend_cds_keep_s5 G (insert u Cb) h_uCb_conn u (mem_insert_self u Cb) R3.card (insert u D)
          (insert_subset (mem_insert_self u Cb) (fun x hx => mem_insert_of_mem (hDs hx)))
          (mem_insert_self u D)
          (isConnectedSet_insert_of_adj G hDconn hw0D huw0) h_undom
      have huD : u ∉ D := fun h => hub (hDs h)
      have huDb : u ∈ Db := hsubDb (mem_insert_self u D)
      have hw0Db : w0 ∈ Db := hsubDb (mem_insert_of_mem hw0D)
      have hDb_le6 : Db.card ≤ 6 := by
        have h1 : (insert u D).card = D.card + 1 := card_insert_of_notMem huD
        omega
      refine hLs_cds (insert z Db) ((card_insert_le z Db).trans (by omega))
        (isConnectedSet_insert_of_adj G hDbconn hw0Db hzw0)
        (h_dom_all (insert z Db) (mem_insert_self z Db) (mem_insert_of_mem huDb)
          (fun v hv => (hDbdom v (mem_insert_of_mem hv)).elim
            (fun h => Or.inl (mem_insert_of_mem h))
            (fun ⟨d, hd, hdv⟩ => Or.inr ⟨d, mem_insert_of_mem hd, hdv⟩)))
    · have hCb_deg4 : ∀ v ∈ Cb, 4 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv => by
        have hmin := hCb_min v hv
        have hne3 : (G.neighborFinset v ∩ Cb).card ≠ 3 := fun h3 => by
          have hmem : v ∈ D3 := mem_filter.mpr ⟨hv, h3⟩
          exact hD3_ne ⟨v, hmem⟩
        omega
      by_cases hUb_ne : Ub.Nonempty
      · have hCb_deg5' : ∀ v ∈ Cb \ (Ub ∪ Zb), 5 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv =>
          hCb_deg5 v (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun h => (mem_sdiff.mp hv).2 (mem_union.mpr (mem_union.mp h).symm)⟩)
        obtain ⟨⟨Db, hDbs, huDb, hDbc, hDbconn, hDbdom⟩, hZb_empty_db⟩ :=
          ten_cds_from_hub_s5 G Cb Ub Zb u hub hCb10 hCb_conn hUb_sub
            (fun w hw => (G.mem_neighborFinset u w).mp (mem_inter.mp hw).1)
            (by omega) hCb_deg4 hCb_deg5' hUb_ne
        by_cases hzu : G.Adj z u
        · refine hLs_cds (insert z Db) ((card_insert_le z Db).trans (by omega))
            (isConnectedSet_insert_of_adj G hDbconn huDb hzu)
            (h_dom_all (insert z Db) (mem_insert_self z Db) (mem_insert_of_mem huDb)
              (fun v hv => (hDbdom v hv).elim (fun h => Or.inl (mem_insert_of_mem h))
                (fun ⟨d, hd, hdv⟩ => Or.inr ⟨d, mem_insert_of_mem hd, hdv⟩)))
        · by_cases hZb_ne : Zb.Nonempty
          · obtain ⟨zb, hzb_m⟩ := hZb_ne
            have hzbC := hZb_sub hzb_m
            have hzzb : G.Adj z zb := (G.mem_neighborFinset z zb).mp (mem_inter.mp hzb_m).1
            have hconn1 : IsConnectedSet G (insert zb Db) := by
              rcases hDbdom zb hzbC with h1 | ⟨d, hd, hdzb⟩
              · rwa [insert_eq_of_mem h1]
              · exact isConnectedSet_insert_of_adj G hDbconn hd hdzb.symm
            have h1c : (insert z (insert zb Db)).card ≤ 7 :=
              (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by omega)))
            refine hLs_cds (insert z (insert zb Db)) h1c
              (isConnectedSet_insert_of_adj G hconn1 (mem_insert_self zb Db) hzzb)
              (h_dom_all (insert z (insert zb Db)) (mem_insert_self z _) (mem_insert_of_mem (mem_insert_of_mem huDb))
                (fun v hv => (hDbdom v hv).elim (fun h => Or.inl (mem_insert_of_mem (mem_insert_of_mem h)))
                  (fun ⟨d, hd, hdv⟩ => Or.inr ⟨d, mem_insert_of_mem (mem_insert_of_mem hd), hdv⟩)))
          · have hZb_e : Zb = ∅ := not_nonempty_iff_eq_empty.mp hZb_ne
            obtain ⟨Db4, _, huDb4, hDb4c, hDb4conn, hDb4dom⟩ := hZb_empty_db hZb_e
            have hZa_ne : Za.Nonempty := by
              by_contra hZae; rw [not_nonempty_iff_eq_empty] at hZae
              have hcomp : (Finset.univ \ ({z} : Finset V)).Nonempty := ⟨u, mem_sdiff.mpr ⟨mem_univ u, by simp [huz]⟩⟩
              obtain ⟨a, ha, b, hb, hab⟩ := exists_edge_leaving_k1 G hConn {z} ⟨z, mem_singleton_self z⟩ hcomp
              rw [mem_singleton.mp ha] at hab
              have hbz : b ≠ z := fun h => hb (h ▸ mem_singleton_self z)
              have hbu : b ≠ u := fun h => hzu (h ▸ hab)
              rcases hp b hbz hbu with hbCa | hbCb
              · have : b ∈ Za := mem_inter.mpr ⟨(G.mem_neighborFinset z b).mpr hab, hbCa⟩
                rw [hZae] at this; exact notMem_empty b this
              · have : b ∈ Zb := mem_inter.mpr ⟨(G.mem_neighborFinset z b).mpr hab, hbCb⟩
                rw [hZb_e] at this; exact notMem_empty b this
            have hUa_ne : Ua.Nonempty := by
              by_contra hUae; rw [not_nonempty_iff_eq_empty] at hUae
              obtain ⟨a, ha, b, hb, hab⟩ := exists_edge_leaving_k1 G hConn (insert u Cb) ⟨u, mem_insert_self u Cb⟩
                ⟨z, mem_sdiff.mpr ⟨mem_univ z, by simp [huz.symm, hzb]⟩⟩
              rcases mem_insert.mp ha with hau | haCb
              · rw [hau] at hab
                by_cases hbz : b = z; exact hzu (hbz ▸ hab).symm
                have hbu : b ≠ u := fun h => hb (h ▸ mem_insert_self u Cb)
                rcases hp b hbz hbu with hbCa | hbCb
                · have : b ∈ Ua := mem_inter.mpr ⟨(G.mem_neighborFinset u b).mpr hab, hbCa⟩
                  rw [hUae] at this; exact notMem_empty b this
                · exact hb (mem_insert_of_mem hbCb)
              · have hbz : b ≠ z := fun h => by
                  have : a ∈ Zb := mem_inter.mpr ⟨(G.mem_neighborFinset z a).mpr (h ▸ hab).symm, haCb⟩
                  rw [hZb_e] at this; exact notMem_empty a this
                have hbu : b ≠ u := fun h => hb (h ▸ mem_insert_self u Cb)
                rcases hp b hbz hbu with hbCa | hbCb
                · exact hnab b hbCa a haCb hab.symm
                · exact hb (mem_insert_of_mem hbCb)
            -- In `Ca` (`5` vertices, `∀ v, 3 ≤ deg_{Ca} v`): either `∃ w ∈ Za ∩ Ua` OR `∃ za ∈ Za, ua ∈ Ua, G.Adj za ua`!
            have hex_path_zu : ∃ za ∈ Za, ∃ ua ∈ Ua, (za = ua ∨ G.Adj za ua) := by
              by_cases hcap : (Za ∩ Ua).Nonempty
              · obtain ⟨w, hw⟩ := hcap; exact ⟨w, (mem_inter.mp hw).1, w, (mem_inter.mp hw).2, Or.inl rfl⟩
              · obtain ⟨za, hza_m⟩ := hZa_ne
                have hzaC := hZa_sub hza_m
                have hza_nU : za ∉ Ua := fun hU => hcap ⟨za, mem_inter.mpr ⟨hza_m, hU⟩⟩
                have hza_3 : 3 ≤ (G.neighborFinset za ∩ Ca).card := _hCa_min za hzaC
                by_contra hno; push Not at hno
                have hsub : insert za (G.neighborFinset za ∩ Ca) ⊆ Ca \ Ua := fun t ht => by
                  rcases mem_insert.mp ht with rfl | ht'
                  · exact mem_sdiff.mpr ⟨hzaC, hza_nU⟩
                  · have htC := (mem_inter.mp ht').2; have hzt := (G.mem_neighborFinset za t).mp (mem_inter.mp ht').1
                    exact mem_sdiff.mpr ⟨htC, fun htU => (hno za hza_m t htU).2 hzt⟩
                have hzan : za ∉ G.neighborFinset za ∩ Ca := fun h => G.irrefl ((G.mem_neighborFinset za za).mp (mem_inter.mp h).1)
                have h1 := card_le_card hsub; rw [card_insert_of_notMem hzan] at h1
                have h2 : (Ca \ Ua).card + Ua.card = 5 := by
                  have hle := card_le_card hUa_sub; rw [Finset.card_sdiff_of_subset hUa_sub, hCa5] at *; omega
                obtain ⟨ua, hua_m⟩ := hUa_ne
                have huaC := hUa_sub hua_m
                have hsub_u : insert ua (G.neighborFinset ua ∩ Ca) ⊆ Ua := fun t ht => by
                  rcases mem_insert.mp ht with rfl | ht'
                  · exact hua_m
                  · have htC := (mem_inter.mp ht').2; have hut := (G.mem_neighborFinset ua t).mp (mem_inter.mp ht').1
                    by_contra ht_nU
                    have htZ : t ∈ Za := (mem_union.mp (hCa_sub_ZU htC)).resolve_right ht_nU
                    exact (hno t htZ ua hua_m).2 hut.symm
                have huan : ua ∉ G.neighborFinset ua ∩ Ca := fun h => G.irrefl ((G.mem_neighborFinset ua ua).mp (mem_inter.mp h).1)
                have h3 := card_le_card hsub_u; rw [card_insert_of_notMem huan] at h3
                have hua_3 : 3 ≤ (G.neighborFinset ua ∩ Ca).card := _hCa_min ua huaC
                omega
            obtain ⟨za, hza_m, ua, hua_m, hza_ua⟩ := hex_path_zu
            have hzza : G.Adj z za := (G.mem_neighborFinset z za).mp (mem_inter.mp hza_m).1
            have huua : G.Adj u ua := (G.mem_neighborFinset u ua).mp (mem_inter.mp hua_m).1
            rcases hza_ua with rfl | h_adj
            · have hconn1 : IsConnectedSet G (insert za Db4) :=
                isConnectedSet_insert_of_adj G hDb4conn huDb4 huua.symm
              have h2c : (insert z (insert za Db4)).card ≤ 6 :=
                (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by omega)))
              refine hLs_cds (insert z (insert za Db4)) (by omega)
                (isConnectedSet_insert_of_adj G hconn1 (mem_insert_self za Db4) hzza)
                (h_dom_all _ (mem_insert_self z _) (mem_insert_of_mem (mem_insert_of_mem huDb4))
                  (fun v hv => (hDb4dom v hv).elim (fun h => Or.inl (mem_insert_of_mem (mem_insert_of_mem h)))
                    (fun ⟨d, hd, hdv⟩ => Or.inr ⟨d, mem_insert_of_mem (mem_insert_of_mem hd), hdv⟩)))
            · have hconn1 : IsConnectedSet G (insert ua Db4) :=
                isConnectedSet_insert_of_adj G hDb4conn huDb4 huua.symm
              have hconn2 : IsConnectedSet G (insert za (insert ua Db4)) :=
                isConnectedSet_insert_of_adj G hconn1 (mem_insert_self ua Db4) h_adj
              have h3c : (insert z (insert za (insert ua Db4))).card ≤ 7 :=
                (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
                  (Nat.succ_le_succ ((card_insert_le _ _).trans (by omega)))))
              refine hLs_cds (insert z (insert za (insert ua Db4))) h3c
                (isConnectedSet_insert_of_adj G hconn2 (mem_insert_self za _) hzza)
                (h_dom_all _ (mem_insert_self z _) (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem huDb4)))
                  (fun v hv => (hDb4dom v hv).elim (fun h => Or.inl (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem h))))
                    (fun ⟨d, hd, hdv⟩ => Or.inr ⟨d, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd)), hdv⟩)))
      · have hUb_e : Ub = ∅ := not_nonempty_iff_eq_empty.mp hUb_ne
        have hZb_ne : Zb.Nonempty := by
          by_contra hZbe; rw [not_nonempty_iff_eq_empty] at hZbe
          obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < Cb.card)
          obtain ⟨a, ha, b, hb, hab⟩ := exists_edge_leaving_k1 G hConn Cb ⟨v0, hv0⟩
            ⟨z, mem_sdiff.mpr ⟨mem_univ z, hzb⟩⟩
          by_cases hbz : b = z
          · have : a ∈ Zb := mem_inter.mpr ⟨(G.mem_neighborFinset z a).mpr (hbz ▸ hab).symm, ha⟩
            rw [hZbe] at this; exact notMem_empty a this
          · by_cases hbu : b = u
            · have : a ∈ Ub := mem_inter.mpr ⟨(G.mem_neighborFinset u a).mpr (hbu ▸ hab).symm, ha⟩
              rw [hUb_e] at this; exact notMem_empty a this
            · rcases hp b hbz hbu with hbCa | hbCb'
              · exact hnab b hbCa a ha hab.symm
              · exact hb hbCb'
        have hCb_deg5' : ∀ v ∈ Cb \ (Zb ∪ Ub), 5 ≤ (G.neighborFinset v ∩ Cb).card := hCb_deg5
        obtain ⟨⟨Dz, hDzs, hzDz, hDzc, hDzconn, hDzdom⟩, _⟩ :=
          ten_cds_from_hub_s5 G Cb Zb Ub z hzb hCb10 hCb_conn hZb_sub
            (fun w hw => (G.mem_neighborFinset z w).mp (mem_inter.mp hw).1)
            (by rw [hUb_e]; simp) hCb_deg4 hCb_deg5' hZb_ne
        -- `Ub = ∅` + `5 ≤ G.degree u` + `Ca.card = 5` ⇒ either `G.Adj z u` (so `insert u Dz` has size ≤ 6)
        -- OR `¬ G.Adj z u` (`Ua = Ca` has size 5, and `Za.Nonempty`, so `za ∈ Za ∩ Ua` gives `insert u (insert za Dz)` of size ≤ 7)!
        by_cases hzu : G.Adj z u
        · refine hLs_cds (insert u Dz) ((card_insert_le u Dz).trans (by omega))
            (isConnectedSet_insert_of_adj G hDzconn hzDz hzu.symm)
            (h_dom_all (insert u Dz) (mem_insert_of_mem hzDz) (mem_insert_self u Dz)
              (fun v hv => (hDzdom v hv).elim (fun h => Or.inl (mem_insert_of_mem h))
                (fun ⟨d, hd, hdv⟩ => Or.inr ⟨d, mem_insert_of_mem hd, hdv⟩)))
        · have hUa_eq : Ua = Ca := by
            refine eq_of_subset_of_card_le hUa_sub ?_
            have hsub : G.neighborFinset u ⊆ Ua := fun t ht => by
              have hadj := (G.mem_neighborFinset u t).mp ht
              by_cases htz : t = z; exact absurd (htz ▸ hadj).symm hzu
              have htu : t ≠ u := hadj.ne.symm
              rcases hp t htz htu with htCa | htCb
              · exact mem_inter.mpr ⟨ht, htCa⟩
              · exfalso
                have : t ∈ Ub := mem_inter.mpr ⟨ht, htCb⟩
                rw [hUb_e] at this; exact notMem_empty t this
            have h1 := card_le_card hsub; rw [G.card_neighborFinset_eq_degree] at h1
            have hdeg := hrest u huz; omega
          have hZa_ne : Za.Nonempty := by
            by_contra hZae; rw [not_nonempty_iff_eq_empty] at hZae
            obtain ⟨a, ha, b, hb, hab⟩ := exists_edge_leaving_k1 G hConn (insert z Cb) ⟨z, mem_insert_self z Cb⟩
              ⟨u, mem_sdiff.mpr ⟨mem_univ u, by simp [huz, hub]⟩⟩
            rcases mem_insert.mp ha with haz | haCb
            · rw [haz] at hab
              by_cases hbu : b = u; exact hzu (hbu ▸ hab)
              have hbz : b ≠ z := fun h => hb (h ▸ mem_insert_self z Cb)
              rcases hp b hbz hbu with hbCa | hbCb
              · have : b ∈ Za := mem_inter.mpr ⟨(G.mem_neighborFinset z b).mpr hab, hbCa⟩
                rw [hZae] at this; exact notMem_empty b this
              · exact hb (mem_insert_of_mem hbCb)
            · have hbu : b ≠ u := fun h => by
                have : a ∈ Ub := mem_inter.mpr ⟨(G.mem_neighborFinset u a).mpr (h ▸ hab).symm, haCb⟩
                rw [hUb_e] at this; exact notMem_empty a this
              have hbz : b ≠ z := fun h => hb (h ▸ mem_insert_self z Cb)
              rcases hp b hbz hbu with hbCa | hbCb
              · exact hnab b hbCa a haCb hab.symm
              · exact hb (mem_insert_of_mem hbCb)
          obtain ⟨za, hza_m⟩ := hZa_ne
          have hzza : G.Adj z za := (G.mem_neighborFinset z za).mp (mem_inter.mp hza_m).1
          have hzaUa : za ∈ Ua := hUa_eq ▸ hZa_sub hza_m
          have huza : G.Adj u za := (G.mem_neighborFinset u za).mp (mem_inter.mp hzaUa).1
          have hconn1 : IsConnectedSet G (insert za Dz) :=
            isConnectedSet_insert_of_adj G hDzconn hzDz hzza.symm
          have h2c : (insert u (insert za Dz)).card ≤ 7 :=
            (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by omega)))
          refine hLs_cds (insert u (insert za Dz)) h2c
            (isConnectedSet_insert_of_adj G hconn1 (mem_insert_self za Dz) huza)
            (h_dom_all _ (mem_insert_of_mem (mem_insert_of_mem hzDz)) (mem_insert_self u _)
              (fun v hv => (hDzdom v hv).elim (fun h => Or.inl (mem_insert_of_mem (mem_insert_of_mem h)))
                (fun ⟨d, hd, hdv⟩ => Or.inr ⟨d, mem_insert_of_mem (mem_insert_of_mem hd), hdv⟩)))
  · -- `Cb` disconnected: every component has size `4` or `5`!
    obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < Cb.card)
    haveI : Nonempty (Cb : Set V) := ⟨⟨v0, hv0⟩⟩
    let K := Cb.filter (fun v => ∃ hv : v ∈ Cb, (G.induce (Cb : Set V)).Reachable ⟨v0, hv0⟩ ⟨v, hv⟩)
    have hK_sub : K ⊆ Cb := filter_subset _ _
    have hv0K : v0 ∈ K := mem_filter.mpr ⟨hv0, hv0, SimpleGraph.Reachable.refl _⟩
    have hK_closed : ∀ a ∈ K, ∀ b ∈ Cb, G.Adj a b → b ∈ K := fun a ha b hb hab =>
      mem_filter.mpr ⟨hb, hb, (mem_filter.mp ha).2.choose_spec.trans
        (SimpleGraph.Adj.reachable (show (G.induce (Cb : Set V)).Adj ⟨a, hK_sub ha⟩ ⟨b, hb⟩ from hab))⟩
    have hK_ge4 : 4 ≤ K.card := by
      have hsub : insert v0 (G.neighborFinset v0 ∩ Cb) ⊆ K := fun y hy => by
        rcases mem_insert.mp hy with heq | hy'
        · exact heq ▸ hv0K
        · exact hK_closed v0 hv0K y (mem_inter.mp hy').2 ((G.mem_neighborFinset v0 y).mp (mem_inter.mp hy').1)
      have hv0n : v0 ∉ G.neighborFinset v0 ∩ Cb := fun h => G.irrefl ((G.mem_neighborFinset v0 v0).mp (mem_inter.mp h).1)
      have := card_le_card hsub; rw [card_insert_of_notMem hv0n] at this
      have := hCb_min v0 hv0; omega
    have hKc_ne : (Cb \ K).Nonempty := by
      by_contra he; rw [not_nonempty_iff_eq_empty] at he
      have hKeq : K = Cb := Subset.antisymm hK_sub (fun v hv => by
        by_contra hnv; have : v ∈ Cb \ K := mem_sdiff.mpr ⟨hv, hnv⟩; rw [he] at this; exact notMem_empty v this)
      exact hCb_conn (SimpleGraph.Connected.mk fun ⟨a, ha⟩ ⟨b, hb⟩ => by
        have haK : a ∈ K := hKeq ▸ ha; have hbK : b ∈ K := hKeq ▸ hb
        exact ((mem_filter.mp haK).2.choose_spec).symm.trans (mem_filter.mp hbK).2.choose_spec)
    obtain ⟨y0, hy0⟩ := hKc_ne
    have hy0C := (mem_sdiff.mp hy0).1; have hy0nK := (mem_sdiff.mp hy0).2
    have hKc_ge4 : 4 ≤ (Cb \ K).card := by
      have hsub : insert y0 (G.neighborFinset y0 ∩ Cb) ⊆ Cb \ K := fun t ht => by
        rcases mem_insert.mp ht with heq | ht'
        · exact heq ▸ hy0
        · have htC := (mem_inter.mp ht').2; have hyt := (G.mem_neighborFinset y0 t).mp (mem_inter.mp ht').1
          exact mem_sdiff.mpr ⟨htC, fun htK => hy0nK (hK_closed t htK y0 hy0C hyt.symm)⟩
      have hy0n : y0 ∉ G.neighborFinset y0 ∩ Cb := fun h => G.irrefl ((G.mem_neighborFinset y0 y0).mp (mem_inter.mp h).1)
      have := card_le_card hsub; rw [card_insert_of_notMem hy0n] at this
      have := hCb_min y0 hy0C; omega
    have hK_split : K.card + (Cb \ K).card = 10 := by
      have := card_le_card hK_sub; rw [Finset.card_sdiff_of_subset hK_sub, hCb10] at *; omega
    -- Symmetrize `4`-element vs `5+5` components:
    have h4_solve : ∀ A : Finset V, A ⊆ Cb → A.card = 4 →
        (∀ a ∈ A, ∀ b ∈ Cb \ A, ¬ G.Adj a b) → False := fun A hAs hA4 hAno => by
      have hA_sub_zu : A ⊆ Zb ∩ Ub := fun v hv => by
        have hsub : G.neighborFinset v ∩ Cb ⊆ A.erase v := fun t ht => by
          have htC := (mem_inter.mp ht).2; have hvt := (G.mem_neighborFinset v t).mp (mem_inter.mp ht).1
          by_cases htA : t ∈ A; exact mem_erase.mpr ⟨hvt.ne.symm, htA⟩
          exact absurd hvt (hAno v hv t (mem_sdiff.mpr ⟨htC, htA⟩))
        have h1 := card_le_card hsub; rw [card_erase_of_mem hv, hA4] at h1
        have h3 := hCb_min v (hAs hv)
        have heq3 : (G.neighborFinset v ∩ Cb).card = 3 := by omega
        exact mem_inter.mpr (hCb_deg3_zu v (hAs hv) heq3)
      have hA_sub_Z : A ⊆ Zb := fun v hv => (mem_inter.mp (hA_sub_zu hv)).1
      have hZb_eq : A = Zb := eq_of_subset_of_card_le hA_sub_Z (by omega)
      have hRest_no_z : ∀ v ∈ Cb \ A, ¬ G.Adj z v := fun v hv hzv => by
        have hvZ : v ∈ Zb := mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr hzv, (mem_sdiff.mp hv).1⟩
        rw [← hZb_eq] at hvZ; exact (mem_sdiff.mp hv).2 hvZ
      have hRest_card : (Cb \ A).card = 6 := by rw [Finset.card_sdiff_of_subset hAs, hCb10, hA4]
      obtain ⟨w0, hw0A⟩ := card_pos.mp (by omega : 0 < A.card)
      have hw0zu := hA_sub_zu hw0A
      have hzw0 : G.Adj z w0 := (G.mem_neighborFinset z w0).mp (mem_inter.mp (mem_inter.mp hw0zu).1).1
      have huw0 : G.Adj u w0 := (G.mem_neighborFinset u w0).mp (mem_inter.mp (mem_inter.mp hw0zu).2).1
      have hconn_zwu : IsConnectedSet G {z, w0, u} := by
        have h1 : IsConnectedSet G {u, z, w0} := isConnectedSet_insert_of_adj G
          (isConnectedSet_pair_s5 G hzw0) (mem_insert_of_mem (mem_singleton_self w0)) huw0
        have hset : ({u, z, w0} : Finset V) = {z, w0, u} := by ext t; simp [or_left_comm, or_comm]
        rwa [← hset]
      have hRest_Ub_ne : ((Cb \ A) ∩ Ub).Nonempty := by
        by_contra he; rw [not_nonempty_iff_eq_empty] at he
        obtain ⟨y1, hy1⟩ := card_pos.mp (by omega : 0 < (Cb \ A).card)
        obtain ⟨a, ha, b, hb, hab⟩ := exists_edge_leaving_k1 G hConn (Cb \ A) ⟨y1, hy1⟩
          ⟨z, mem_sdiff.mpr ⟨mem_univ z, fun h => hzb (mem_sdiff.mp h).1⟩⟩
        have haCb := (mem_sdiff.mp ha).1
        by_cases hbz : b = z; exact hRest_no_z a ha (hbz ▸ hab).symm
        by_cases hbu : b = u
        · have : a ∈ (Cb \ A) ∩ Ub := mem_inter.mpr ⟨ha, mem_inter.mpr ⟨(G.mem_neighborFinset u a).mpr (hbu ▸ hab).symm, haCb⟩⟩
          rw [he] at this; exact notMem_empty a this
        · rcases hp b hbz hbu with hbCa | hbCb
          · exact hnab b hbCa a haCb hab.symm
          · have hbA : b ∈ A := by
              by_contra hbnA; exact hb (mem_sdiff.mpr ⟨hbCb, hbnA⟩)
            exact hAno b hbA a ha hab.symm
      obtain ⟨ub2, hub2⟩ := hRest_Ub_ne
      have hub2R := (mem_inter.mp hub2).1; have hub2Ub := (mem_inter.mp hub2).2
      have hub2Cb := (mem_sdiff.mp hub2R).1
      have huub2 : G.Adj u ub2 := (G.mem_neighborFinset u ub2).mp (mem_inter.mp hub2Ub).1
      by_cases hRest_all_Ub : ∀ v ∈ Cb \ A, v ∈ Ub
      · refine hLs_cds {z, w0, u} ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton]; omega))))
          hconn_zwu (h_dom_all {z, w0, u} (by simp) (by simp) (fun v hv => ?_))
        by_cases hvA : v ∈ A
        · exact Or.inr ⟨u, by simp, (G.mem_neighborFinset u v).mp (mem_inter.mp (mem_inter.mp (hA_sub_zu hvA)).2).1⟩
        · exact Or.inr ⟨u, by simp, (G.mem_neighborFinset u v).mp (mem_inter.mp (hRest_all_Ub v (mem_sdiff.mpr ⟨hv, hvA⟩))).1⟩
      · push Not at hRest_all_Ub
        obtain ⟨v0, hv0R, hv0nU⟩ := hRest_all_Ub
        have hv0Cb := (mem_sdiff.mp hv0R).1
        have hsub_v0 : G.neighborFinset v0 ⊆ (Cb \ A).erase v0 := fun t ht => by
          have hadj := (G.mem_neighborFinset v0 t).mp ht
          by_cases htz : t = z; exact absurd (htz ▸ hadj).symm (hRest_no_z v0 hv0R)
          by_cases htu : t = u; exact absurd (htu ▸ hadj).symm (fun h => hv0nU (mem_inter.mpr ⟨(G.mem_neighborFinset u v0).mpr h, hv0Cb⟩))
          rcases hp t htz htu with htCa | htCb
          · exact absurd hadj.symm (hnab t htCa v0 hv0Cb)
          · by_cases htA : t ∈ A
            · exact absurd hadj.symm (hAno t htA v0 hv0R)
            · exact mem_erase.mpr ⟨hadj.ne.symm, mem_sdiff.mpr ⟨htCb, htA⟩⟩
        have heq_v0 : G.neighborFinset v0 = (Cb \ A).erase v0 := eq_of_subset_of_card_le hsub_v0 (by
          rw [card_erase_of_mem hv0R, hRest_card, G.card_neighborFinset_eq_degree]
          exact hrest v0 (fun h => hzb (h ▸ hv0Cb)))
        have hv0ub2 : G.Adj v0 ub2 := by
          have hub2_ne : ub2 ≠ v0 := fun h => hv0nU (h ▸ hub2Ub)
          have hmem : ub2 ∈ G.neighborFinset v0 := heq_v0 ▸ mem_erase.mpr ⟨hub2_ne, hub2R⟩
          exact (G.mem_neighborFinset v0 ub2).mp hmem
        have hconn4 : IsConnectedSet G {ub2, z, w0, u} :=
          isConnectedSet_insert_of_adj G hconn_zwu (by simp) huub2.symm
        have hconn5 : IsConnectedSet G {v0, ub2, z, w0, u} :=
          isConnectedSet_insert_of_adj G hconn4 (mem_insert_self ub2 _) hv0ub2
        have h5c : ({v0, ub2, z, w0, u} : Finset V).card ≤ 7 :=
          (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ
            ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton]; omega)))))))
        refine hLs_cds {v0, ub2, z, w0, u} h5c hconn5 (h_dom_all _ (by simp) (by simp) (fun v hv => ?_))
        by_cases hvA : v ∈ A
        · exact Or.inr ⟨u, by simp, (G.mem_neighborFinset u v).mp (mem_inter.mp (mem_inter.mp (hA_sub_zu hvA)).2).1⟩
        · by_cases hvv0 : v = v0
          · exact Or.inl (by simp [hvv0])
          · have hmem : v ∈ G.neighborFinset v0 := heq_v0 ▸ mem_erase.mpr ⟨hvv0, mem_sdiff.mpr ⟨hv, hvA⟩⟩
            exact Or.inr ⟨v0, by simp, (G.mem_neighborFinset v0 v).mp hmem⟩
    by_cases hK4 : K.card = 4
    · exact h4_solve K hK_sub hK4 (fun a ha b hb hab => (mem_sdiff.mp hb).2 (hK_closed a ha b (mem_sdiff.mp hb).1 hab))
    · by_cases hKc4 : (Cb \ K).card = 4
      · exact h4_solve (Cb \ K) sdiff_subset hKc4 (fun a ha b hb hab => by
          have hbK : b ∈ K := by
            by_contra hbnK; exact (mem_sdiff.mp hb).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hb).1, hbnK⟩)
          exact (mem_sdiff.mp ha).2 (hK_closed b hbK a (mem_sdiff.mp ha).1 hab.symm))
      · have hK5 : K.card = 5 := by omega
        have hKc5 : (Cb \ K).card = 5 := by omega
        have hCb_sub_ZU : Cb ⊆ Zb ∪ Ub := fun v hv => by
          by_contra hno
          have h5 := hCb_deg5 v (mem_sdiff.mpr ⟨hv, hno⟩)
          by_cases hvK : v ∈ K
          · have hsub : G.neighborFinset v ∩ Cb ⊆ K.erase v := fun t ht =>
              mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)).symm,
                hK_closed v hvK t (mem_inter.mp ht).2 ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)⟩
            have h1 := card_le_card hsub; rw [card_erase_of_mem hvK, hK5] at h1; omega
          · have hsub : G.neighborFinset v ∩ Cb ⊆ (Cb \ K).erase v := fun t ht => by
              have htC := (mem_inter.mp ht).2; have hvt := (G.mem_neighborFinset v t).mp (mem_inter.mp ht).1
              refine mem_erase.mpr ⟨hvt.ne.symm, mem_sdiff.mpr ⟨htC, fun htK => hvK (hK_closed t htK v hv hvt.symm)⟩⟩
            have h1 := card_le_card hsub; rw [card_erase_of_mem (mem_sdiff.mpr ⟨hv, hvK⟩), hKc5] at h1; omega
        have h_dom_zu : ∀ D : Finset V, z ∈ D → u ∈ D → IsDomSet G D := fun D hzD huD =>
          h_dom_all D hzD huD (fun v hv => by
            rcases mem_union.mp (hCb_sub_ZU hv) with hzv | huv
            · exact Or.inr ⟨z, hzD, (G.mem_neighborFinset z v).mp (mem_inter.mp hzv).1⟩
            · exact Or.inr ⟨u, huD, (G.mem_neighborFinset u v).mp (mem_inter.mp huv).1⟩)
        by_cases hzu : G.Adj z u
        · exact hLs_cds {z, u} ((card_insert_le _ _).trans (by rw [card_singleton]; omega))
            (isConnectedSet_pair_s5 G hzu) (h_dom_zu {z, u} (by simp) (by simp))
        · by_cases hZb_ne : Zb.Nonempty
          · obtain ⟨zb, hzb_m⟩ := hZb_ne
            have hzbC := hZb_sub hzb_m
            have hzzb : G.Adj z zb := (G.mem_neighborFinset z zb).mp (mem_inter.mp hzb_m).1
            have hC5 : ∃ C5 : Finset V, C5 ⊆ Cb ∧ C5.card = 5 ∧ zb ∈ C5 ∧
                (∀ v ∈ C5, 3 ≤ (G.neighborFinset v ∩ C5).card) ∧ (C5 ∩ Ub).Nonempty := by
              by_cases hzbK : zb ∈ K
              · have hdegK : ∀ v ∈ K, 3 ≤ (G.neighborFinset v ∩ K).card := fun v hv => by
                  have hsub : G.neighborFinset v ∩ Cb ⊆ G.neighborFinset v ∩ K := fun t ht =>
                    mem_inter.mpr ⟨(mem_inter.mp ht).1, hK_closed v hv t (mem_inter.mp ht).2
                      ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)⟩
                  exact (hCb_min v (hK_sub hv)).trans (card_le_card hsub)
                have hKU_ne : (K ∩ Ub).Nonempty := by
                  by_contra he; rw [not_nonempty_iff_eq_empty] at he
                  have hsubZ : K ⊆ Zb := fun v hv => by
                    rcases mem_union.mp (hCb_sub_ZU (hK_sub hv)) with h1 | h2; exact h1
                    exfalso; have : v ∈ K ∩ Ub := mem_inter.mpr ⟨hv, h2⟩; rw [he] at this; exact notMem_empty v this
                  have := (card_le_card hsubZ).trans (by omega : Zb.card ≤ 4); omega
                exact ⟨K, hK_sub, hK5, hzbK, hdegK, hKU_ne⟩
              · have hdegKc : ∀ v ∈ Cb \ K, 3 ≤ (G.neighborFinset v ∩ (Cb \ K)).card := fun v hv => by
                  have hvC := (mem_sdiff.mp hv).1; have hvnK := (mem_sdiff.mp hv).2
                  have hsub : G.neighborFinset v ∩ Cb ⊆ G.neighborFinset v ∩ (Cb \ K) := fun t ht => by
                    have htC := (mem_inter.mp ht).2; have hvt := (G.mem_neighborFinset v t).mp (mem_inter.mp ht).1
                    exact mem_inter.mpr ⟨(mem_inter.mp ht).1, mem_sdiff.mpr ⟨htC, fun htK => hvnK (hK_closed t htK v hvC hvt.symm)⟩⟩
                  exact (hCb_min v hvC).trans (card_le_card hsub)
                have hKcU_ne : ((Cb \ K) ∩ Ub).Nonempty := by
                  by_contra he; rw [not_nonempty_iff_eq_empty] at he
                  have hsubZ : Cb \ K ⊆ Zb := fun v hv => by
                    rcases mem_union.mp (hCb_sub_ZU (mem_sdiff.mp hv).1) with h1 | h2; exact h1
                    exfalso; have : v ∈ (Cb \ K) ∩ Ub := mem_inter.mpr ⟨hv, h2⟩; rw [he] at this; exact notMem_empty v this
                  have := (card_le_card hsubZ).trans (by omega : Zb.card ≤ 4); omega
                exact ⟨Cb \ K, sdiff_subset, hKc5, mem_sdiff.mpr ⟨hzbC, hzbK⟩, hdegKc, hKcU_ne⟩
            obtain ⟨C5, hC5s, hC5c, hzb5, hC5deg3, ub5, hub5⟩ := hC5
            have hub5C := (mem_inter.mp hub5).1; have hub5Ub := (mem_inter.mp hub5).2
            have huub5 : G.Adj u ub5 := (G.mem_neighborFinset u ub5).mp (mem_inter.mp hub5Ub).1
            by_cases heq_zu : zb = ub5
            · exact hLs_cds {z, zb, u} ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton]; omega))))
                (by
                  have h1 : IsConnectedSet G {u, z, zb} := isConnectedSet_insert_of_adj G
                    (isConnectedSet_pair_s5 G hzzb) (mem_insert_of_mem (mem_singleton_self zb)) (heq_zu ▸ huub5)
                  have hset : ({u, z, zb} : Finset V) = {z, zb, u} := by ext t; simp [or_left_comm, or_comm]
                  rwa [← hset])
                (h_dom_zu {z, zb, u} (by simp) (by simp))
            · by_cases hadj_zu : G.Adj zb ub5
              · have h1 : IsConnectedSet G {ub5, z, zb} := isConnectedSet_insert_of_adj G
                  (isConnectedSet_pair_s5 G hzzb) (mem_insert_of_mem (mem_singleton_self zb)) hadj_zu.symm
                have h2 : IsConnectedSet G {u, ub5, z, zb} :=
                  isConnectedSet_insert_of_adj G h1 (mem_insert_self ub5 _) huub5
                have h4c : ({u, ub5, z, zb} : Finset V).card ≤ 7 :=
                  (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ
                    ((card_insert_le _ _).trans (by rw [card_singleton]; omega)))))
                exact hLs_cds {u, ub5, z, zb} h4c h2 (h_dom_zu _ (by simp) (by simp))
              · have hcommon : ((G.neighborFinset zb ∩ C5) ∩ (G.neighborFinset ub5 ∩ C5)).Nonempty := by
                  by_contra hdisj; rw [not_nonempty_iff_eq_empty] at hdisj
                  have hdisj' : Disjoint (G.neighborFinset zb ∩ C5) (G.neighborFinset ub5 ∩ C5) :=
                    Finset.disjoint_iff_inter_eq_empty.mpr hdisj
                  have hsub : (G.neighborFinset zb ∩ C5) ∪ (G.neighborFinset ub5 ∩ C5) ⊆ (C5.erase zb).erase ub5 := fun t ht => by
                    rcases mem_union.mp ht with h1 | h2
                    · have htC := (mem_inter.mp h1).2; have hzt := (G.mem_neighborFinset zb t).mp (mem_inter.mp h1).1
                      exact mem_erase.mpr ⟨fun h => hadj_zu (h ▸ hzt), mem_erase.mpr ⟨hzt.ne.symm, htC⟩⟩
                    · have htC := (mem_inter.mp h2).2; have hut := (G.mem_neighborFinset ub5 t).mp (mem_inter.mp h2).1
                      exact mem_erase.mpr ⟨hut.ne.symm, mem_erase.mpr ⟨fun h => hadj_zu (h ▸ hut).symm, htC⟩⟩
                  have h1 := card_le_card hsub
                  rw [card_union_of_disjoint hdisj', card_erase_of_mem (mem_erase.mpr ⟨Ne.symm heq_zu, hub5C⟩),
                    card_erase_of_mem hzb5, hC5c] at h1
                  have h2 := hC5deg3 zb hzb5; have h3 := hC5deg3 ub5 hub5C; omega
                obtain ⟨w5, hw5⟩ := hcommon
                have hzw5 : G.Adj zb w5 := (G.mem_neighborFinset zb w5).mp (mem_inter.mp (mem_inter.mp hw5).1).1
                have huw5 : G.Adj ub5 w5 := (G.mem_neighborFinset ub5 w5).mp (mem_inter.mp (mem_inter.mp hw5).2).1
                have h1 : IsConnectedSet G {w5, z, zb} := isConnectedSet_insert_of_adj G
                  (isConnectedSet_pair_s5 G hzzb) (mem_insert_of_mem (mem_singleton_self zb)) hzw5.symm
                have h2 : IsConnectedSet G {ub5, w5, z, zb} := isConnectedSet_insert_of_adj G h1 (mem_insert_self w5 _) huw5
                have h3 : IsConnectedSet G {u, ub5, w5, z, zb} := isConnectedSet_insert_of_adj G h2 (mem_insert_self ub5 _) huub5
                have h5c : ({u, ub5, w5, z, zb} : Finset V).card ≤ 7 :=
                  (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ
                    ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton]; omega)))))))
                exact hLs_cds {u, ub5, w5, z, zb} h5c h3 (h_dom_zu _ (by simp) (by simp))
          · have hZb_e : Zb = ∅ := not_nonempty_iff_eq_empty.mp hZb_ne
            have hZa_ne : Za.Nonempty := by
              by_contra hZae; rw [not_nonempty_iff_eq_empty] at hZae
              obtain ⟨a, ha, b, hb, hab⟩ := exists_edge_leaving_k1 G hConn {z} ⟨z, mem_singleton_self z⟩
                ⟨u, mem_sdiff.mpr ⟨mem_univ u, by simp [huz]⟩⟩
              rw [mem_singleton.mp ha] at hab
              have hbz : b ≠ z := fun h => hb (h ▸ mem_singleton_self z)
              have hbu : b ≠ u := fun h => hzu (h ▸ hab)
              rcases hp b hbz hbu with hbCa | hbCb
              · have : b ∈ Za := mem_inter.mpr ⟨(G.mem_neighborFinset z b).mpr hab, hbCa⟩
                rw [hZae] at this; exact notMem_empty b this
              · have : b ∈ Zb := mem_inter.mpr ⟨(G.mem_neighborFinset z b).mpr hab, hbCb⟩
                rw [hZb_e] at this; exact notMem_empty b this
            have hUa_ne : Ua.Nonempty := by
              by_contra hUae; rw [not_nonempty_iff_eq_empty] at hUae
              obtain ⟨a, ha, b, hb, hab⟩ := exists_edge_leaving_k1 G hConn (insert u Cb) ⟨u, mem_insert_self u Cb⟩
                ⟨z, mem_sdiff.mpr ⟨mem_univ z, by simp [huz.symm, hzb]⟩⟩
              rcases mem_insert.mp ha with hau | haCb
              · rw [hau] at hab
                by_cases hbz : b = z; exact hzu (hbz ▸ hab).symm
                have hbu : b ≠ u := fun h => hb (h ▸ mem_insert_self u Cb)
                rcases hp b hbz hbu with hbCa | hbCb
                · have : b ∈ Ua := mem_inter.mpr ⟨(G.mem_neighborFinset u b).mpr hab, hbCa⟩
                  rw [hUae] at this; exact notMem_empty b this
                · exact hb (mem_insert_of_mem hbCb)
              · have hbz : b ≠ z := fun h => by
                  have : a ∈ Zb := mem_inter.mpr ⟨(G.mem_neighborFinset z a).mpr (h ▸ hab).symm, haCb⟩
                  rw [hZb_e] at this; exact notMem_empty a this
                have hbu : b ≠ u := fun h => hb (h ▸ mem_insert_self u Cb)
                rcases hp b hbz hbu with hbCa | hbCb
                · exact hnab b hbCa a haCb hab.symm
                · exact hb (mem_insert_of_mem hbCb)
            have hex_path_zu : ∃ za ∈ Za, ∃ ua ∈ Ua, (za = ua ∨ G.Adj za ua) := by
              by_cases hcap : (Za ∩ Ua).Nonempty
              · obtain ⟨w, hw⟩ := hcap; exact ⟨w, (mem_inter.mp hw).1, w, (mem_inter.mp hw).2, Or.inl rfl⟩
              · obtain ⟨za, hza_m⟩ := hZa_ne
                have hzaC := hZa_sub hza_m
                have hza_nU : za ∉ Ua := fun hU => hcap ⟨za, mem_inter.mpr ⟨hza_m, hU⟩⟩
                have hza_3 : 3 ≤ (G.neighborFinset za ∩ Ca).card := _hCa_min za hzaC
                by_contra hno; push Not at hno
                have hsub : insert za (G.neighborFinset za ∩ Ca) ⊆ Ca \ Ua := fun t ht => by
                  rcases mem_insert.mp ht with rfl | ht'
                  · exact mem_sdiff.mpr ⟨hzaC, hza_nU⟩
                  · have htC := (mem_inter.mp ht').2; have hzt := (G.mem_neighborFinset za t).mp (mem_inter.mp ht').1
                    exact mem_sdiff.mpr ⟨htC, fun htU => (hno za hza_m t htU).2 hzt⟩
                have hzan : za ∉ G.neighborFinset za ∩ Ca := fun h => G.irrefl ((G.mem_neighborFinset za za).mp (mem_inter.mp h).1)
                have h1 := card_le_card hsub; rw [card_insert_of_notMem hzan] at h1
                have h2 : (Ca \ Ua).card + Ua.card = 5 := by
                  have hle := card_le_card hUa_sub; rw [Finset.card_sdiff_of_subset hUa_sub, hCa5] at *; omega
                obtain ⟨ua, hua_m⟩ := hUa_ne
                have huaC := hUa_sub hua_m
                have hsub_u : insert ua (G.neighborFinset ua ∩ Ca) ⊆ Ua := fun t ht => by
                  rcases mem_insert.mp ht with rfl | ht'
                  · exact hua_m
                  · have htC := (mem_inter.mp ht').2; have hut := (G.mem_neighborFinset ua t).mp (mem_inter.mp ht').1
                    by_contra ht_nU
                    have htZ : t ∈ Za := (mem_union.mp (hCa_sub_ZU htC)).resolve_right ht_nU
                    exact (hno t htZ ua hua_m).2 hut.symm
                have huan : ua ∉ G.neighborFinset ua ∩ Ca := fun h => G.irrefl ((G.mem_neighborFinset ua ua).mp (mem_inter.mp h).1)
                have h3 := card_le_card hsub_u; rw [card_insert_of_notMem huan] at h3
                have hua_3 : 3 ≤ (G.neighborFinset ua ∩ Ca).card := _hCa_min ua huaC
                omega
            obtain ⟨za, hza_m, ua, hua_m, hza_ua⟩ := hex_path_zu
            have hzza : G.Adj z za := (G.mem_neighborFinset z za).mp (mem_inter.mp hza_m).1
            have huua : G.Adj u ua := (G.mem_neighborFinset u ua).mp (mem_inter.mp hua_m).1
            rcases hza_ua with rfl | h_adj
            · have h1 : IsConnectedSet G {u, z, za} := isConnectedSet_insert_of_adj G
                (isConnectedSet_pair_s5 G hzza) (mem_insert_of_mem (mem_singleton_self za)) huua
              exact hLs_cds {u, z, za} ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton]; omega))))
                h1 (h_dom_zu {u, z, za} (by simp) (by simp))
            · have h1 : IsConnectedSet G {ua, z, za} := isConnectedSet_insert_of_adj G
                (isConnectedSet_pair_s5 G hzza) (mem_insert_of_mem (mem_singleton_self za)) h_adj.symm
              have h2 : IsConnectedSet G {u, ua, z, za} := isConnectedSet_insert_of_adj G h1 (mem_insert_self ua _) huua
              have h4c : ({u, ua, z, za} : Finset V).card ≤ 7 :=
                (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ
                  ((card_insert_le _ _).trans (by rw [card_singleton]; omega)))))
              exact hLs_cds {u, ua, z, za} h4c h2 (h_dom_zu _ (by simp) (by simp))



