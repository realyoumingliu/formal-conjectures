import WOWII190.R40_S3_H11

set_option maxHeartbeats 1200000

/-!
# `R40_S3_H10Kernel.lean` — Unconditional Proof of `H10Kernel` (`n = 10`, `|C1| = 8`, `¬ IsOneTough`) (0 sorry)

Proves `h10Kernel_proved : H10Kernel G z`, unconditionally discharging the `n = 10` cut kernel
from `R40_S3_H11.lean` (`¬ IsOneTough (G.induce C1) ∧ ¬ HasHamPathFromNuCellA G C1 u → RuleC_loc G u C1`).

0 sorry, 0 custom axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Section 1 — Path & Cut-Fiber Helpers -/

private lemma hasHamPath_of_fin8 {G : SimpleGraph V} [DecidableRel G.Adj]
    {C1 : Finset V} {u : V} (hC1 : C1.card = 8)
    (g : Fin 8 → V) (hinj : Function.Injective g)
    (hmem : ∀ i : Fin 8, g i ∈ C1)
    (hadj : ∀ i : Fin 7, G.Adj (g i.castSucc) (g i.succ))
    (hu0 : G.Adj u (g 0)) :
    HasHamPathFromNuCellA G C1 u := by
  have hk : (C1.card - 1) + 1 = 8 := by omega
  let P : PathVec G (C1.card - 1) :=
    { f := fun i => g ⟨i.1, by omega⟩
      inj := fun a b hab => Fin.ext (by
        have := congrArg Fin.val (hinj hab); simpa using this)
      adj := fun i => by
        have h := hadj ⟨i.1, by omega⟩
        convert h using 2 <;> apply Fin.ext <;> simp [Fin.val_castSucc, Fin.val_succ] }
  have hcov : ∀ i : Fin ((C1.card - 1) + 1), P.f i ∈ C1 := fun i => hmem _
  have hsurj : ∀ v ∈ C1, ∃ i : Fin ((C1.card - 1) + 1), P.f i = v := by
    let img : Finset V := Finset.univ.image g
    have himg_sub : img ⊆ C1 := Finset.image_subset_iff.mpr fun i _ => hmem i
    have himg_card : img.card = 8 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have himg_eq : img = C1 := Finset.eq_of_subset_of_card_le himg_sub (by omega)
    intro v hv
    rw [← himg_eq] at hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨⟨j.1, by omega⟩, rfl⟩
  exact ⟨P, hcov, hsurj, by simpa [P] using hu0⟩

private def h10CutFiber (C1 S : Finset V) {m : ℕ}
    (f : {v : V // v ∈ C1 \ S} → Fin m) (i : Fin m) : Finset V :=
  (C1 \ S).filter (fun v => ∃ h : v ∈ C1 \ S, f ⟨v, h⟩ = i)

private lemma mem_h10CutFiber {C1 S : Finset V} {m : ℕ}
    {f : {v : V // v ∈ C1 \ S} → Fin m} {i : Fin m} {v : V} :
    v ∈ h10CutFiber C1 S f i ↔ ∃ h : v ∈ C1 \ S, f ⟨v, h⟩ = i := by
  simp only [h10CutFiber, Finset.mem_filter]
  exact ⟨fun ⟨_, h⟩ => h, fun ⟨h, eq⟩ => ⟨h, h, eq⟩⟩

private lemma h10CutFiber_subset {C1 S : Finset V} {m : ℕ}
    {f : {v : V // v ∈ C1 \ S} → Fin m} {i : Fin m} :
    h10CutFiber C1 S f i ⊆ C1 \ S :=
  Finset.filter_subset _ _

private lemma h10CutFiber_disjoint {C1 S : Finset V} {m : ℕ}
    {f : {v : V // v ∈ C1 \ S} → Fin m} {i j : Fin m} (hij : i ≠ j) :
    Disjoint (h10CutFiber C1 S f i) (h10CutFiber C1 S f j) := by
  rw [Finset.disjoint_left]
  intro v hvi hvj
  obtain ⟨_, hfi⟩ := mem_h10CutFiber.mp hvi
  obtain ⟨_, hfj⟩ := mem_h10CutFiber.mp hvj
  exact hij (hfi.symm.trans hfj)

private lemma h10CutFiber_sum_card {C1 S : Finset V} {m : ℕ}
    (f : {v : V // v ∈ C1 \ S} → Fin m) :
    ∑ i : Fin m, (h10CutFiber C1 S f i).card = (C1 \ S).card := by
  have hunion : Finset.univ.biUnion (h10CutFiber C1 S f) = C1 \ S := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_h10CutFiber]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨f ⟨v, h⟩, h, rfl⟩⟩
  rw [← hunion, Finset.card_biUnion]
  intro i _ j _ hij
  exact h10CutFiber_disjoint hij

private lemma h10CutFiber_nonempty_of_surj {C1 S : Finset V} {m : ℕ}
    {f : {v : V // v ∈ C1 \ S} → Fin m} (hf : Function.Surjective f) (i : Fin m) :
    (h10CutFiber C1 S f i).Nonempty := by
  obtain ⟨⟨v, hv⟩, hfv⟩ := hf i
  exact ⟨v, mem_h10CutFiber.mpr ⟨hv, hfv⟩⟩

private lemma h10CutFiber_no_cross {G : SimpleGraph V} {C1 S : Finset V} {m : ℕ}
    {f : {v : V // v ∈ C1 \ S} → Fin m}
    (hno : ∀ a b : {v : V // v ∈ C1 \ S}, G.Adj a.1 b.1 → f a = f b)
    {i j : Fin m} (hij : i ≠ j) {v w : V}
    (hv : v ∈ h10CutFiber C1 S f i) (hw : w ∈ h10CutFiber C1 S f j) :
    ¬ G.Adj v w := by
  intro hadj
  obtain ⟨hvC, hfv⟩ := mem_h10CutFiber.mp hv
  obtain ⟨hwC, hfw⟩ := mem_h10CutFiber.mp hw
  exact hij (hfv.symm.trans ((hno ⟨v, hvC⟩ ⟨w, hwC⟩ hadj).trans hfw))

private lemma fiber_deg_split {G : SimpleGraph V} [DecidableRel G.Adj]
    {C1 S F : Finset V} (hSsub : S ⊆ C1) (hFsub : F ⊆ C1 \ S)
    (hFclosed : ∀ v ∈ F, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ F)
    {v : V} (hv : v ∈ F) :
    degC G C1 v = (G.neighborFinset v ∩ F).card + (G.neighborFinset v ∩ S).card := by
  have h1 : G.neighborFinset v ∩ C1 = (G.neighborFinset v ∩ F) ∪ (G.neighborFinset v ∩ S) := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hvw, hwC⟩
      by_cases hwS : w ∈ S
      · exact Or.inr ⟨hvw, hwS⟩
      · exact Or.inl ⟨hvw, hFclosed v hv w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) ((G.mem_neighborFinset v w).mp hvw)⟩
    · rintro (⟨hvw, hwF⟩ | ⟨hvw, hwS⟩)
      · exact ⟨hvw, (Finset.mem_sdiff.mp (hFsub hwF)).1⟩
      · exact ⟨hvw, hSsub hwS⟩
  have hdisj : Disjoint (G.neighborFinset v ∩ F) (G.neighborFinset v ∩ S) := by
    rw [Finset.disjoint_left]; intro w hwF hwS
    exact (Finset.mem_sdiff.mp (hFsub (Finset.mem_inter.mp hwF).2)).2 (Finset.mem_inter.mp hwS).2
  rw [degC, h1, Finset.card_union_of_disjoint hdisj]

private lemma fiber_min_card_ge2_of_k1 {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S F : Finset V} (hres : ResidHyps G z u C1)
    (hSsub : S ⊆ C1) (hS1 : S.card = 1) (hFsub : F ⊆ C1 \ S)
    (hFclosed : ∀ v ∈ F, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ F)
    (hFne : F.Nonempty) :
    2 ≤ F.card ∧
      (F.card = 2 → F ⊆ G.neighborFinset u ∩ C1 ∧
        ∀ a ∈ F, ∀ b ∈ F, a ≠ b → G.Adj a b ∧ ∀ s ∈ S, G.Adj a s) := by
  have hle1 : ∀ v ∈ F, (G.neighborFinset v ∩ S).card ≤ 1 := fun v _ =>
    (Finset.card_le_card Finset.inter_subset_right).trans_eq hS1
  have h2 : 2 ≤ F.card := by
    obtain ⟨v, hv⟩ := hFne
    have hdeg := (resid_degC_bounds hres (Finset.mem_sdiff.mp (hFsub hv)).1).1
    have hsp := fiber_deg_split hSsub hFsub hFclosed hv
    have hlo : (G.neighborFinset v ∩ F).card ≤ (F.erase v).card := by
      refine Finset.card_le_card fun w hw => ?_
      rw [Finset.mem_erase]
      exact ⟨((G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1).ne.symm, (Finset.mem_inter.mp hw).2⟩
    rw [Finset.card_erase_of_mem hv] at hlo
    have := hle1 v hv
    omega
  refine ⟨h2, fun hF2 => ?_⟩
  have hFsubA : F ⊆ G.neighborFinset u ∩ C1 := fun v hv => by
    by_contra hvA
    have hdeg := (resid_degC_bounds hres (Finset.mem_sdiff.mp (hFsub hv)).1).2.2.1 hvA
    have hsp := fiber_deg_split hSsub hFsub hFclosed hv
    have hlo : (G.neighborFinset v ∩ F).card ≤ (F.erase v).card := by
      refine Finset.card_le_card fun w hw => ?_
      rw [Finset.mem_erase]
      exact ⟨((G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1).ne.symm, (Finset.mem_inter.mp hw).2⟩
    rw [Finset.card_erase_of_mem hv, hF2] at hlo
    have := hle1 v hv
    omega
  refine ⟨hFsubA, fun a ha b hb hab => ?_⟩
  have hdeg := (resid_degC_bounds hres (Finset.mem_sdiff.mp (hFsub ha)).1).1
  have hsp := fiber_deg_split hSsub hFsub hFclosed ha
  have hsub1 : G.neighborFinset a ∩ F ⊆ {b} := fun w hw => by
    have hwF := (Finset.mem_inter.mp hw).2
    have hwa : w ≠ a := ((G.mem_neighborFinset a w).mp (Finset.mem_inter.mp hw).1).ne.symm
    obtain ⟨x, y, _, hFeq⟩ := Finset.card_eq_two.mp hF2
    rw [hFeq] at ha hb hwF
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hwF ⊢
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hwF with rfl | rfl <;> tauto
  have hlo : (G.neighborFinset a ∩ F).card ≤ 1 :=
    (Finset.card_le_card hsub1).trans_eq (Finset.card_singleton b)
  have hs1 := hle1 a ha
  have hFeq1 : (G.neighborFinset a ∩ F).card = 1 := by omega
  have hSeq1 : (G.neighborFinset a ∩ S).card = 1 := by omega
  have hF_eq : G.neighborFinset a ∩ F = {b} :=
    Finset.eq_of_subset_of_card_le hsub1 (by rw [Finset.card_singleton, hFeq1])
  have hadj_ab : G.Adj a b :=
    (G.mem_neighborFinset a b).mp (Finset.mem_inter.mp (hF_eq ▸ Finset.mem_singleton_self b)).1
  have hS_eq : G.neighborFinset a ∩ S = S :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  refine ⟨hadj_ab, fun s hs => ?_⟩
  exact (G.mem_neighborFinset a s).mp (Finset.mem_inter.mp (hS_eq ▸ hs)).1

/-! ## Section 2 — Small Component Hamilton Path Helpers (`|K| = 5`) -/

private lemma card5_of_distinct {a b c d e : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ({a, b, c, d, e} : Finset V).card = 5 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hae]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]),
      Finset.card_insert_of_notMem (by simp [hcd, hce]),
      Finset.card_pair hde]

private lemma chain5_to_path5 {G : SimpleGraph V} {K₁ B : Finset V}
    {v0 v1 v2 v3 v4 : V}
    (h0 : v0 ∈ K₁) (h1 : v1 ∈ K₁) (h2 : v2 ∈ K₁) (h3 : v3 ∈ K₁) (h4 : v4 ∈ K₁)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h34 : v3 ≠ v4)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4)
    (hv0B : v0 ∈ B) :
    ∃ p : Fin 5 → V, Function.Injective p ∧ (∀ i, p i ∈ K₁) ∧ p 0 ∈ B ∧
      ∀ i : Fin 4, G.Adj (p i.castSucc) (p i.succ) := by
  let p : Fin 5 → V := ![v0, v1, v2, v3, v4]
  refine ⟨p, fun a b hab => ?_, fun i => by fin_cases i <;> assumption, hv0B,
    fun i => by fin_cases i <;> simpa [p]⟩
  fin_cases a <;> fin_cases b <;> dsimp [p] at hab
  all_goals first | rfl | exact absurd hab ‹_› | exact absurd hab.symm ‹_›

/-- Connected 5-vertex component `K₁` with `|A ∩ K₁| ≤ 1` always has a Hamilton path starting in `B`. -/
private lemma comp5_ham_from_B {G : SimpleGraph V} [DecidableRel G.Adj]
    (K₁ A B : Finset V) (hK5 : K₁.card = 5)
    (hKconn : (G.induce (K₁ : Set V)).Connected)
    (hAK1 : (A ∩ K₁).card ≤ 1)
    (hBsub : B ⊆ K₁) (hBne : B.Nonempty)
    (hdeg : ∀ v ∈ K₁, (if v ∈ A then 2 else 3) ≤ (G.neighborFinset v ∩ K₁).card + (if v ∈ B then 1 else 0)) :
    ∃ p : Fin 5 → V, Function.Injective p ∧ (∀ i, p i ∈ K₁) ∧ p 0 ∈ B ∧
      ∀ i : Fin 4, G.Adj (p i.castSucc) (p i.succ) := by
  classical
  have hKpos : ∀ v ∈ K₁, 1 ≤ (G.neighborFinset v ∩ K₁).card := fun v hv => by
    by_contra h0
    have hemp : G.neighborFinset v ∩ K₁ = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨w, hw, hvw⟩ := Finset.exists_mem_ne (by omega : 1 < K₁.card) v
    obtain ⟨p⟩ := hKconn ⟨v, hv⟩ ⟨w, hw⟩
    cases p with
    | nil => exact hvw rfl
    | @cons _ x _ hadj _ =>
      have hx_mem : x.1 ∈ G.neighborFinset v ∩ K₁ :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v x.1).mpr hadj, x.2⟩
      rw [hemp] at hx_mem; exact Finset.notMem_empty _ hx_mem
  by_cases hleaf : ∃ q ∈ K₁, (G.neighborFinset q ∩ K₁).card = 1
  · obtain ⟨q, hqK, hq1⟩ := hleaf
    have hqA : q ∈ A := by
      by_contra hnA
      have hd := hdeg q hqK; rw [if_neg hnA] at hd
      by_cases hqB : q ∈ B
      · rw [if_pos hqB] at hd; omega
      · rw [if_neg hqB] at hd; omega
    have hqB : q ∈ B := by
      by_contra hnB
      have hd := hdeg q hqK; rw [if_neg hnB] at hd
      rw [if_pos hqA] at hd; omega
    have hother_deg : ∀ v ∈ K₁, v ≠ q → (if v ∈ B then 2 else 3) ≤ (G.neighborFinset v ∩ K₁).card := by
      intro v hv hvq
      have hvA : v ∉ A := fun hvA => by
        have hpair : ({q, v} : Finset V) ⊆ A ∩ K₁ := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hqA, hqK⟩
          · exact Finset.mem_inter.mpr ⟨hvA, hv⟩
        have hc := Finset.card_le_card hpair
        rw [Finset.card_pair hvq.symm] at hc; omega
      have hd := hdeg v hv; rw [if_neg hvA] at hd
      by_cases hvB : v ∈ B
      · rw [if_pos hvB] at hd ⊢; omega
      · rw [if_neg hvB] at hd ⊢; omega
    obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hq1
    have hr_in : r ∈ G.neighborFinset q ∩ K₁ := hr_eq ▸ Finset.mem_singleton_self r
    have hqr : G.Adj q r := (G.mem_neighborFinset q r).mp (Finset.mem_inter.mp hr_in).1
    have hrK : r ∈ K₁ := (Finset.mem_inter.mp hr_in).2
    have hqr_ne : q ≠ r := hqr.ne
    let R := (K₁.erase q).erase r
    have hR3 : R.card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hqr_ne.symm, hrK⟩),
          Finset.card_erase_of_mem hqK, hK5]
    have hR_not_q : ∀ v ∈ R, ¬ G.Adj q v := fun v hv hvq => by
      have hv1 := Finset.mem_erase.mp hv
      have hvK := (Finset.mem_erase.mp hv1.2).2
      have hvin : v ∈ G.neighborFinset q ∩ K₁ := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset q v).mpr hvq, hvK⟩
      rw [hr_eq, Finset.mem_singleton] at hvin
      exact hv1.1 hvin
    have hR_deg : ∀ v ∈ R, 2 ≤ (G.neighborFinset v ∩ insert r R).card := fun v hv => by
      have hvK : v ∈ K₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2
      have hvq : v ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
      have h1 := hother_deg v hvK hvq
      have hsub : G.neighborFinset v ∩ K₁ ⊆ G.neighborFinset v ∩ insert r R := fun w hw => by
        obtain ⟨hvw, hwK⟩ := Finset.mem_inter.mp hw
        refine Finset.mem_inter.mpr ⟨hvw, ?_⟩
        by_cases hwr : w = r
        · exact hwr ▸ Finset.mem_insert_self _ _
        · have hwq : w ≠ q := fun h => hR_not_q v hv ((G.mem_neighborFinset v w).mp hvw |> fun a => (h ▸ a).symm)
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwr, Finset.mem_erase.mpr ⟨hwq, hwK⟩⟩)
      have hc := Finset.card_le_card hsub
      by_cases hvB : v ∈ B <;> [rw [if_pos hvB] at h1; rw [if_neg hvB] at h1] <;> omega
    have hr_nbr_R : ∃ x ∈ R, G.Adj r x := by
      obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
      have hx0K : x0 ∈ K₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx0).2).2
      obtain ⟨p⟩ := hKconn ⟨r, hrK⟩ ⟨x0, hx0K⟩
      have hreach : ∀ {a b : (K₁ : Set V)} (w : (G.induce (K₁ : Set V)).Walk a b),
          a.1 = r ∨ a.1 = q → b.1 ∈ R → ∃ x ∈ R, G.Adj r x := by
        intro a b w
        induction w with
        | nil =>
          intro ha hb
          rcases ha with h | h
          · rw [h] at hb; exact absurd rfl (Finset.mem_erase.mp hb).1
          · rw [h] at hb; exact absurd rfl (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
        | @cons a c b hadj _ ih =>
          intro ha hb
          have hac : G.Adj a.1 c.1 := hadj
          by_cases hcR : c.1 ∈ R
          · rcases ha with h | h
            · exact ⟨c.1, hcR, h ▸ hac⟩
            · exfalso; exact hR_not_q c.1 hcR (h ▸ hac)
          · have hcq_or_r : c.1 = r ∨ c.1 = q := by
              by_cases hcq : c.1 = q
              · exact Or.inr hcq
              · left; by_contra hcr
                exact hcR (Finset.mem_erase.mpr ⟨hcr, Finset.mem_erase.mpr ⟨hcq, c.2⟩⟩)
            exact ih hcq_or_r hb
      exact hreach p (Or.inl rfl) hx0
    obtain ⟨x, hxR, hrx⟩ := hr_nbr_R
    have hxK : x ∈ K₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hxR).2).2
    have hRx : (R.erase x).card = 2 := by rw [Finset.card_erase_of_mem hxR, hR3]
    obtain ⟨y, z, hyz, hR_eq⟩ := Finset.card_eq_two.mp hRx
    have hyR : y ∈ R := (Finset.mem_erase.mp (by rw [hR_eq]; simp)).2
    have hzR : z ∈ R := (Finset.mem_erase.mp (by rw [hR_eq]; simp)).2
    have hyK : y ∈ K₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hyR).2).2
    have hzK : z ∈ K₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hzR).2).2
    have hxy_ne : x ≠ y := (Finset.mem_erase.mp (by rw [hR_eq]; simp)).1.symm
    have hxz_ne : x ≠ z := (Finset.mem_erase.mp (by rw [hR_eq]; simp)).1.symm
    have hqx_ne : q ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hxR).2).1.symm
    have hqy_ne : q ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp hyR).2).1.symm
    have hqz_ne : q ≠ z := (Finset.mem_erase.mp (Finset.mem_erase.mp hzR).2).1.symm
    have hrx_ne : r ≠ x := (Finset.mem_erase.mp hxR).1.symm
    have hry_ne : r ≠ y := (Finset.mem_erase.mp hyR).1.symm
    have hrz_ne : r ≠ z := (Finset.mem_erase.mp hzR).1.symm
    have hsub_ins : ∀ w ∈ R, G.neighborFinset w ∩ insert r R ⊆ ({r, x, y, z} : Finset V).erase w := fun w _ v hv => by
      have hvw := (G.mem_neighborFinset w v).mp (Finset.mem_inter.mp hv).1
      refine Finset.mem_erase.mpr ⟨hvw.ne.symm, ?_⟩
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hv).2 with rfl | hvR
      · simp
      · by_cases hvx : v = x
        · simp [hvx]
        · have hv' : v ∈ R.erase x := Finset.mem_erase.mpr ⟨hvx, hvR⟩
          rw [hR_eq] at hv'
          rcases Finset.mem_insert.mp hv' with rfl | h'
          · simp
          · rw [Finset.mem_singleton.mp h']; simp
    by_cases hxy : G.Adj x y
    · by_cases hyz_adj : G.Adj y z
      · exact chain5_to_path5 hqK hrK hxK hyK hzK hqr_ne hqx_ne hqy_ne hqz_ne
          hrx_ne hry_ne hrz_ne hxy_ne hxz_ne hyz hqr hrx hxy hyz_adj hqB
      · have hz_deg := hR_deg z hzR
        have hz_sub : G.neighborFinset z ∩ insert r R ⊆ ({r, x} : Finset V) := fun w hw => by
          have hw' := hsub_ins z hzR hw
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hw' ⊢
          rcases hw' with ⟨hwz, h1 | h2 | h3 | h4⟩
          · exact Or.inl h1
          · exact Or.inr h2
          · exfalso; exact hyz_adj (h3 ▸ ((G.mem_neighborFinset z w).mp (Finset.mem_inter.mp hw).1).symm)
          · exact absurd h4 hwz
        have hz_eq : G.neighborFinset z ∩ insert r R = {r, x} :=
          Finset.eq_of_subset_of_card_le hz_sub (by rw [Finset.card_pair hrx_ne]; omega)
        have hrz_adj : G.Adj r z :=
          ((G.mem_neighborFinset z r).mp (Finset.mem_inter.mp (hz_eq ▸ Finset.mem_insert_self r _)).1).symm
        have hzx_adj : G.Adj z x :=
          (G.mem_neighborFinset z x).mp (Finset.mem_inter.mp (hz_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x))).1
        exact chain5_to_path5 hqK hrK hzK hxK hyK hqr_ne hqz_ne hqx_ne hqy_ne
          hrz_ne hrx_ne hry_ne hxz_ne.symm hyz.symm hxy_ne hqr hrz_adj hzx_adj hxy hqB
    · by_cases hxz : G.Adj x z
      · by_cases hyz_adj : G.Adj y z
        · exact chain5_to_path5 hqK hrK hxK hzK hyK hqr_ne hqx_ne hqz_ne hqy_ne
            hrx_ne hrz_ne hry_ne hxz_ne hxy_ne hyz.symm hqr hrx hxz hyz_adj.symm hqB
        · have hy_deg := hR_deg y hyR
          have hy_sub : G.neighborFinset y ∩ insert r R ⊆ ({r, x} : Finset V) := fun w hw => by
            have hw' := hsub_ins y hyR hw
            simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hw' ⊢
            rcases hw' with ⟨hwy, h1 | h2 | h3 | h4⟩
            · exact Or.inl h1
            · exact Or.inr h2
            · exact absurd h3 hwy
            · exfalso; exact hyz_adj (h4 ▸ (G.mem_neighborFinset y w).mp (Finset.mem_inter.mp hw).1)
          have hy_eq : G.neighborFinset y ∩ insert r R = {r, x} :=
            Finset.eq_of_subset_of_card_le hy_sub (by rw [Finset.card_pair hrx_ne]; omega)
          have hry_adj : G.Adj r y :=
            ((G.mem_neighborFinset y r).mp (Finset.mem_inter.mp (hy_eq ▸ Finset.mem_insert_self r _)).1).symm
          have hyx_adj : G.Adj y x :=
            (G.mem_neighborFinset y x).mp (Finset.mem_inter.mp (hy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x))).1
          exact chain5_to_path5 hqK hrK hyK hxK hzK hqr_ne hqy_ne hqx_ne hqz_ne
            hry_ne hrx_ne hrz_ne hxy_ne.symm hyz hxz_ne hqr hry_adj hyx_adj hxz hqB
      · exfalso
        have hx_deg := hR_deg x hxR
        have hx_sub : G.neighborFinset x ∩ insert r R ⊆ {r} := fun w hw => by
          have hw' := hsub_ins x hxR hw
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hw' ⊢
          rcases hw' with ⟨hwx, h1 | h2 | h3 | h4⟩
          · exact h1
          · exact absurd h2 hwx
          · exact absurd (h3 ▸ (G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hw).1) hxy
          · exact absurd (h4 ▸ (G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hw).1) hxz
        have := Finset.card_le_card hx_sub
        rw [Finset.card_singleton] at this; omega
  · push Not at hleaf
    have hmin2 : ∀ v ∈ K₁, 2 ≤ (G.neighborFinset v ∩ K₁).card := fun v hv => by
      have h1 := hKpos v hv; have hne := hleaf v hv; omega
    have hcyc_to_B : ∀ (v0 v1 v2 v3 v4 : V),
        v0 ∈ K₁ → v1 ∈ K₁ → v2 ∈ K₁ → v3 ∈ K₁ → v4 ∈ K₁ →
        v0 ≠ v1 → v0 ≠ v2 → v0 ≠ v3 → v0 ≠ v4 →
        v1 ≠ v2 → v1 ≠ v3 → v1 ≠ v4 → v2 ≠ v3 → v2 ≠ v4 → v3 ≠ v4 →
        G.Adj v0 v1 → G.Adj v1 v2 → G.Adj v2 v3 → G.Adj v3 v4 → G.Adj v4 v0 →
        ∃ p : Fin 5 → V, Function.Injective p ∧ (∀ i, p i ∈ K₁) ∧ p 0 ∈ B ∧
          ∀ i : Fin 4, G.Adj (p i.castSucc) (p i.succ) := by
      intro v0 v1 v2 v3 v4 h0 h1 h2 h3 h4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 e01 e12 e23 e34 e40
      obtain ⟨b, hbB⟩ := hBne
      have hbK := hBsub hbB
      have hKeq : K₁ = {v0, v1, v2, v3, v4} := by
        refine (Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_).symm
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
        · rw [card5_of_distinct h01 h02 h03 h04 h12 h13 h14 h23 h24 h34, hK5]
      have hb_mem : b ∈ ({v0, v1, v2, v3, v4} : Finset V) := hKeq ▸ hbK
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
      rcases hb_mem with rfl | rfl | rfl | rfl | rfl
      · exact chain5_to_path5 h0 h1 h2 h3 h4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 e01 e12 e23 e34 hbB
      · exact chain5_to_path5 h1 h2 h3 h4 h0 h12 h13 h14 h01.symm h23 h24 h02.symm h34 h03.symm h04.symm e12 e23 e34 e40 hbB
      · exact chain5_to_path5 h2 h3 h4 h0 h1 h23 h24 h02.symm h12.symm h34 h03.symm h13.symm h04.symm h14.symm h01 e23 e34 e40 e01 hbB
      · exact chain5_to_path5 h3 h4 h0 h1 h2 h34 h03.symm h13.symm h23.symm h04.symm h14.symm h24.symm h01 h02 h12 e34 e40 e01 e12 hbB
      · exact chain5_to_path5 h4 h0 h1 h2 h3 h04.symm h14.symm h24.symm h34.symm h01 h02 h03 h12 h13 h23 e40 e01 e12 e23 hbB
    by_cases hdeg4 : ∃ a ∈ K₁, (G.neighborFinset a ∩ K₁).card = 4
    · obtain ⟨a, haK, ha4⟩ := hdeg4
      have hRa : (K₁.erase a).card = 4 := by rw [Finset.card_erase_of_mem haK, hK5]
      have ha_univ : ∀ v ∈ K₁, v ≠ a → G.Adj a v := fun v hv hva => by
        have heq : G.neighborFinset a ∩ K₁ = K₁.erase a := by
          refine Finset.eq_of_subset_of_card_le (fun w hw => Finset.mem_erase.mpr
            ⟨((G.mem_neighborFinset a w).mp (Finset.mem_inter.mp hw).1).ne.symm, (Finset.mem_inter.mp hw).2⟩)
            (by rw [ha4, hRa])
        exact (G.mem_neighborFinset a v).mp (Finset.mem_inter.mp (heq ▸ Finset.mem_erase.mpr ⟨hva, hv⟩)).1
      have hpos4 : ∀ v ∈ K₁.erase a, 1 ≤ (G.neighborFinset v ∩ K₁.erase a).card := fun v hv => by
        have hvK := (Finset.mem_erase.mp hv).2
        have h2 := hmin2 v hvK
        have hsub : G.neighborFinset v ∩ K₁ ⊆ insert a (G.neighborFinset v ∩ K₁.erase a) := fun w hw => by
          obtain ⟨hvw, hwK⟩ := Finset.mem_inter.mp hw
          by_cases hwa : w = a
          · exact hwa ▸ Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hvw, Finset.mem_erase.mpr ⟨hwa, hwK⟩⟩)
        have hc := Finset.card_le_card hsub
        have hle := Finset.card_insert_le a (G.neighborFinset v ∩ K₁.erase a)
        omega
      obtain ⟨u1, hu1R⟩ := Finset.card_pos.mp (by omega : 0 < (K₁.erase a).card)
      have hpos1 := hpos4 u1 hu1R
      obtain ⟨u2, hu2_in⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u1 ∩ K₁.erase a).card)
      have hu12 : G.Adj u1 u2 := (G.mem_neighborFinset u1 u2).mp (Finset.mem_inter.mp hu2_in).1
      have hu2R : u2 ∈ K₁.erase a := (Finset.mem_inter.mp hu2_in).2
      have hu1_ne_u2 : u1 ≠ u2 := hu12.ne
      have hrem2 : ((K₁.erase a).erase u1 |>.erase u2).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu1_ne_u2.symm, hu2R⟩),
            Finset.card_erase_of_mem hu1R, hRa]
      obtain ⟨u3, u4, hu34, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
      have hu3R : u3 ∈ K₁.erase a := (Finset.mem_erase.mp (Finset.mem_erase.mp (by rw [hrem_eq]; simp)).2).2
      have hu4R : u4 ∈ K₁.erase a := (Finset.mem_erase.mp (Finset.mem_erase.mp (by rw [hrem_eq]; simp)).2).2
      have hu1K := (Finset.mem_erase.mp hu1R).2; have hu1a := (Finset.mem_erase.mp hu1R).1
      have hu2K := (Finset.mem_erase.mp hu2R).2; have hu2a := (Finset.mem_erase.mp hu2R).1
      have hu3K := (Finset.mem_erase.mp hu3R).2; have hu3a := (Finset.mem_erase.mp hu3R).1
      have hu4K := (Finset.mem_erase.mp hu4R).2; have hu4a := (Finset.mem_erase.mp hu4R).1
      have hu13 : u1 ≠ u3 := (Finset.mem_erase.mp (Finset.mem_erase.mp (by rw [hrem_eq]; simp)).2).1.symm
      have hu14 : u1 ≠ u4 := (Finset.mem_erase.mp (Finset.mem_erase.mp (by rw [hrem_eq]; simp)).2).1.symm
      have hu23 : u2 ≠ u3 := (Finset.mem_erase.mp (by rw [hrem_eq]; simp)).1.symm
      have hu24 : u2 ≠ u4 := (Finset.mem_erase.mp (by rw [hrem_eq]; simp)).1.symm
      have hau1 := ha_univ u1 hu1K hu1a
      have hau2 := ha_univ u2 hu2K hu2a
      have hau3 := ha_univ u3 hu3K hu3a
      have hau4 := ha_univ u4 hu4K hu4a
      have hK_eq_a : K₁ = {a, u1, u2, u3, u4} := by
        refine (Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_).symm
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
        · rw [card5_of_distinct hu1a.symm hu2a.symm hu3a.symm hu4a.symm hu1_ne_u2 hu13 hu14 hu23 hu24 hu34, hK5]
      have hex4_to_5 : ∀ (p q r s : V),
          p ∈ K₁ → q ∈ K₁ → r ∈ K₁ → s ∈ K₁ →
          p ≠ a → q ≠ a → r ≠ a → s ≠ a →
          p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
          G.Adj p q → G.Adj q r → G.Adj r s →
          ∃ t : Fin 5 → V, Function.Injective t ∧ (∀ i, t i ∈ K₁) ∧ t 0 ∈ B ∧
            ∀ i : Fin 4, G.Adj (t i.castSucc) (t i.succ) := by
        intro p q r s hpK hqK hrK hsK hpa hqa hra hsa hpq_ne hpr hps hqr_ne hqs hrs_ne hpq hqr hrs
        obtain ⟨b, hbB⟩ := hBne
        have hbK := hBsub hbB
        have hKeq : K₁ = {a, p, q, r, s} := by
          refine (Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_).symm
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
          · rw [card5_of_distinct hpa.symm hqa.symm hra.symm hsa.symm hpq_ne hpr hps hqr_ne hqs hrs_ne, hK5]
        have hb_mem : b ∈ ({a, p, q, r, s} : Finset V) := hKeq ▸ hbK
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
        rcases hb_mem with rfl | rfl | rfl | rfl | rfl
        · exact chain5_to_path5 haK hpK hqK hrK hsK hpa.symm hqa.symm hra.symm hsa.symm
            hpq_ne hpr hps hqr_ne hqs hrs_ne (ha_univ p hpK hpa) hpq hqr hrs hbB
        · exact chain5_to_path5 hpK hqK hrK hsK haK hpq_ne hpr hps hpa
            hqr_ne hqs hqa hrs_ne hra hsa hpq hqr hrs (ha_univ s hsK hsa).symm hbB
        · exact chain5_to_path5 hqK hpK haK hrK hsK hpq_ne.symm hqa hqr_ne hqs
            hpa hpr hps hra.symm hsa.symm hrs_ne hpq.symm (ha_univ p hpK hpa).symm (ha_univ r hrK hra) hrs hbB
        · exact chain5_to_path5 hrK hsK haK hqK hpK hrs_ne hra hqr_ne.symm hpr.symm
            hsa hqs.symm hps.symm hqa.symm hpa.symm hpq_ne.symm hrs (ha_univ s hsK hsa).symm (ha_univ q hqK hqa) hpq.symm hbB
        · exact chain5_to_path5 hsK hrK hqK hpK haK hrs_ne.symm hqs.symm hps.symm hsa
            hqr_ne.symm hpr.symm hra hpq_ne.symm hqa hpa hrs.symm hqr.symm hpq.symm (ha_univ p hpK hpa).symm hbB
      by_cases hu34_adj : G.Adj u3 u4
      · by_cases hu23_adj : G.Adj u2 u3
        · exact hex4_to_5 u1 u2 u3 u4 hu1K hu2K hu3K hu4K hu1a hu2a hu3a hu4a
            hu1_ne_u2 hu13 hu14 hu23 hu24 hu34 hu12 hu23_adj hu34_adj
        · by_cases hu24_adj : G.Adj u2 u4
          · exact hex4_to_5 u1 u2 u4 u3 hu1K hu2K hu4K hu3K hu1a hu2a hu4a hu3a
              hu1_ne_u2 hu14 hu13 hu24 hu23 hu34.symm hu12 hu24_adj hu34_adj.symm
          · by_cases hu13_adj : G.Adj u1 u3
            · exact hex4_to_5 u2 u1 u3 u4 hu2K hu1K hu3K hu4K hu2a hu1a hu3a hu4a
                hu1_ne_u2.symm hu23 hu24 hu13 hu14 hu34 hu12.symm hu13_adj hu34_adj
            · by_cases hu14_adj : G.Adj u1 u4
              · exact hex4_to_5 u2 u1 u4 u3 hu2K hu1K hu4K hu3K hu2a hu1a hu4a hu3a
                  hu1_ne_u2.symm hu24 hu23 hu14 hu13 hu34.symm hu12.symm hu14_adj hu34_adj.symm
              · have h2B : ∃ x ∈ ({u1, u2, u3, u4} : Finset V), x ∈ B := by
                  by_contra hnoB; push Not at hnoB
                  have hnoA : ∃ x ∈ ({u1, u2, u3, u4} : Finset V), x ∉ A := by
                    by_contra hallA; push Not at hallA
                    have hsubA : ({u1, u2, u3, u4} : Finset V) ⊆ A ∩ K₁ := fun x hx => by
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                      refine Finset.mem_inter.mpr ⟨hallA x (by simp [hx]), ?_⟩
                      rcases hx with rfl | rfl | rfl | rfl <;> assumption
                    have h4 : ({u1, u2, u3, u4} : Finset V).card = 4 := by
                      rw [Finset.card_insert_of_notMem (by simp [hu1_ne_u2, hu13, hu14]),
                          Finset.card_insert_of_notMem (by simp [hu23, hu24]), Finset.card_pair hu34]
                    have := Finset.card_le_card hsubA; omega
                  obtain ⟨x, hx4, hxA⟩ := hnoA
                  have hxK : x ∈ K₁ := by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hx4
                    rcases hx4 with rfl | rfl | rfl | rfl <;> assumption
                  have hd := hdeg x hxK; rw [if_neg hxA, if_neg (hnoB x hx4)] at hd
                  rcases Finset.mem_insert.mp hx4 with h | h
                  · rw [h] at hd
                    have hsub2 : G.neighborFinset u1 ∩ K₁ ⊆ {a, u2} := fun w hw => by
                      obtain ⟨hxw, hwK⟩ := Finset.mem_inter.mp hw
                      have hwx_adj := (G.mem_neighborFinset u1 w).mp hxw
                      rw [hK_eq_a] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                      rcases hwK with rfl | rfl | rfl | rfl | rfl
                      · simp
                      · exact absurd hwx_adj (G.loopless.irrefl _)
                      · simp
                      · exact absurd hwx_adj hu13_adj
                      · exact absurd hwx_adj hu14_adj
                    have hc := Finset.card_le_card hsub2; have := Finset.card_insert_le a ({u2} : Finset V); simp at this; omega
                  · rcases Finset.mem_insert.mp h with h | h
                    · rw [h] at hd
                      have hsub2 : G.neighborFinset u2 ∩ K₁ ⊆ {a, u1} := fun w hw => by
                        obtain ⟨hxw, hwK⟩ := Finset.mem_inter.mp hw
                        have hwx_adj := (G.mem_neighborFinset u2 w).mp hxw
                        rw [hK_eq_a] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                        rcases hwK with rfl | rfl | rfl | rfl | rfl
                        · simp
                        · simp
                        · exact absurd hwx_adj (G.loopless.irrefl _)
                        · exact absurd hwx_adj hu23_adj
                        · exact absurd hwx_adj hu24_adj
                      have hc := Finset.card_le_card hsub2; have := Finset.card_insert_le a ({u1} : Finset V); simp at this; omega
                    · rcases Finset.mem_insert.mp h with h | h
                      · rw [h] at hd
                        have hsub2 : G.neighborFinset u3 ∩ K₁ ⊆ {a, u4} := fun w hw => by
                          obtain ⟨hxw, hwK⟩ := Finset.mem_inter.mp hw
                          have hwx_adj := (G.mem_neighborFinset u3 w).mp hxw
                          rw [hK_eq_a] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                          rcases hwK with rfl | rfl | rfl | rfl | rfl
                          · simp
                          · exact absurd hwx_adj.symm hu13_adj
                          · exact absurd hwx_adj.symm hu23_adj
                          · exact absurd hwx_adj (G.loopless.irrefl _)
                          · simp
                        have hc := Finset.card_le_card hsub2; have := Finset.card_insert_le a ({u4} : Finset V); simp at this; omega
                      · rw [Finset.mem_singleton.mp h] at hd
                        have hsub2 : G.neighborFinset u4 ∩ K₁ ⊆ {a, u3} := fun w hw => by
                          obtain ⟨hxw, hwK⟩ := Finset.mem_inter.mp hw
                          have hwx_adj := (G.mem_neighborFinset u4 w).mp hxw
                          rw [hK_eq_a] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                          rcases hwK with rfl | rfl | rfl | rfl | rfl
                          · simp
                          · exact absurd hwx_adj.symm hu14_adj
                          · exact absurd hwx_adj.symm hu24_adj
                          · simp
                          · exact absurd hwx_adj (G.loopless.irrefl _)
                        have hc := Finset.card_le_card hsub2; have := Finset.card_insert_le a ({u3} : Finset V); simp at this; omega
                obtain ⟨x, hx4, hxB⟩ := h2B
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx4
                rcases hx4 with rfl | rfl | rfl | rfl
                · exact chain5_to_path5 hu1K hu2K haK hu3K hu4K hu1_ne_u2 hu1a hu13 hu14 hu2a hu23 hu24 hu3a.symm hu4a.symm hu34
                    hu12 hau2.symm hau3 hu34_adj hxB
                · exact chain5_to_path5 hu2K hu1K haK hu3K hu4K hu1_ne_u2.symm hu2a hu23 hu24 hu1a hu13 hu14 hu3a.symm hu4a.symm hu34
                    hu12.symm hau1.symm hau3 hu34_adj hxB
                · exact chain5_to_path5 hu3K hu4K haK hu1K hu2K hu34 hu3a hu13.symm hu23.symm hu4a hu14.symm hu24.symm hu1a.symm hu2a.symm hu1_ne_u2
                    hu34_adj hau4.symm hau1 hu12 hxB
                · exact chain5_to_path5 hu4K hu3K haK hu1K hu2K hu34.symm hu4a hu14.symm hu24.symm hu3a hu13.symm hu23.symm hu1a.symm hu2a.symm hu1_ne_u2
                    hu34_adj.symm hau3.symm hau1 hu12 hxB
      · have hRK_er : K₁.erase a = {u1, u2, u3, u4} := by
          refine Finset.eq_of_subset_of_card_le (fun z hz => by
            by_cases hz1 : z = u1; simp [hz1]
            by_cases hz2 : z = u2; simp [hz2]
            have hz_rem : z ∈ (((K₁.erase a).erase u1).erase u2) :=
              Finset.mem_erase.mpr ⟨hz2, Finset.mem_erase.mpr ⟨hz1, hz⟩⟩
            rw [hrem_eq] at hz_rem; simp only [Finset.mem_insert, Finset.mem_singleton] at hz_rem; simp [hz_rem])
            (by rw [Finset.card_insert_of_notMem (by simp [hu1_ne_u2, hu13, hu14]),
                    Finset.card_insert_of_notMem (by simp [hu23, hu24]), Finset.card_pair hu34, hRa])
        have hu3_hit : G.Adj u3 u1 ∨ G.Adj u3 u2 := by
          have hpos3 := hpos4 u3 hu3R
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u3 ∩ K₁.erase a).card)
          have h3w := (G.mem_neighborFinset u3 w).mp (Finset.mem_inter.mp hw).1
          have hwR := (Finset.mem_inter.mp hw).2
          rw [hRK_er] at hwR; simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
          rcases hwR with rfl | rfl | rfl | rfl
          · exact Or.inl h3w
          · exact Or.inr h3w
          · exact absurd h3w (G.loopless.irrefl _)
          · exact absurd h3w hu34_adj
        have hu4_hit : G.Adj u4 u1 ∨ G.Adj u4 u2 := by
          have hpos4' := hpos4 u4 hu4R
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u4 ∩ K₁.erase a).card)
          have h4w := (G.mem_neighborFinset u4 w).mp (Finset.mem_inter.mp hw).1
          have hwR := (Finset.mem_inter.mp hw).2
          rw [hRK_er] at hwR; simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
          rcases hwR with rfl | rfl | rfl | rfl
          · exact Or.inl h4w
          · exact Or.inr h4w
          · exact absurd h4w.symm hu34_adj
          · exact absurd h4w (G.loopless.irrefl _)
        rcases hu3_hit with h31 | h32 <;> rcases hu4_hit with h41 | h42
        · by_cases hu3B : u3 ∈ B
          · exact chain5_to_path5 hu3K hu1K hu2K haK hu4K hu13.symm hu23.symm hu3a hu34
              hu1_ne_u2 hu1a hu14 hu2a hu24 hu4a.symm h31 hu12 hau2.symm hau4 hu3B
          · by_cases hu4B : u4 ∈ B
            · exact chain5_to_path5 hu4K hu1K hu2K haK hu3K hu14.symm hu24.symm hu4a hu34.symm
                hu1_ne_u2 hu1a hu13 hu2a hu23 hu3a.symm h41 hu12 hau2.symm hau3 hu4B
            · have hhit2 : G.Adj u3 u2 ∨ G.Adj u4 u2 := by
                by_contra hno2; push Not at hno2
                have hnoA : u3 ∉ A ∨ u4 ∉ A := by
                  by_contra hboth; push Not at hboth
                  have hsub : ({u3, u4} : Finset V) ⊆ A ∩ K₁ := fun x hx => by
                    rcases Finset.mem_insert.mp hx with rfl | h'
                    · exact Finset.mem_inter.mpr ⟨hboth.1, hu3K⟩
                    · rw [Finset.mem_singleton.mp h']; exact Finset.mem_inter.mpr ⟨hboth.2, hu4K⟩
                  have := Finset.card_le_card hsub; rw [Finset.card_pair hu34] at this; omega
                rcases hnoA with hu3A | hu4A
                · have hd := hdeg u3 hu3K; rw [if_neg hu3A, if_neg hu3B] at hd
                  have hsub : G.neighborFinset u3 ∩ K₁ ⊆ {a, u1} := fun w hw => by
                    have hxw := (G.mem_neighborFinset u3 w).mp (Finset.mem_inter.mp hw).1
                    have hwK := (Finset.mem_inter.mp hw).2
                    rw [hK_eq_a] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                    rcases hwK with rfl | rfl | rfl | rfl | rfl
                    · simp
                    · simp
                    · exact absurd hxw hno2.1
                    · exact absurd hxw (G.loopless.irrefl _)
                    · exact absurd hxw hu34_adj
                  have hc := Finset.card_le_card hsub; have := Finset.card_insert_le a ({u1} : Finset V); simp at this; omega
                · have hd := hdeg u4 hu4K; rw [if_neg hu4A, if_neg hu4B] at hd
                  have hsub : G.neighborFinset u4 ∩ K₁ ⊆ {a, u1} := fun w hw => by
                    have hxw := (G.mem_neighborFinset u4 w).mp (Finset.mem_inter.mp hw).1
                    have hwK := (Finset.mem_inter.mp hw).2
                    rw [hK_eq_a] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                    rcases hwK with rfl | rfl | rfl | rfl | rfl
                    · simp
                    · simp
                    · exact absurd hxw hno2.2
                    · exact absurd hxw.symm hu34_adj
                    · exact absurd hxw (G.loopless.irrefl _)
                  have hc := Finset.card_le_card hsub; have := Finset.card_insert_le a ({u1} : Finset V); simp at this; omega
              rcases hhit2 with h32 | h42
              · exact hex4_to_5 u4 u1 u2 u3 hu4K hu1K hu2K hu3K hu4a hu1a hu2a hu3a
                  hu14.symm hu24.symm hu34.symm hu1_ne_u2 hu13 hu23 h41 hu12 h32.symm
              · exact hex4_to_5 u3 u1 u2 u4 hu3K hu1K hu2K hu4K hu3a hu1a hu2a hu4a
                  hu13.symm hu23.symm hu34 hu1_ne_u2 hu14 hu24 h31 hu12 h42.symm
        · exact hex4_to_5 u3 u1 u2 u4 hu3K hu1K hu2K hu4K hu3a hu1a hu2a hu4a
            hu13.symm hu23.symm hu34 hu1_ne_u2 hu14 hu24 h31 hu12 h42.symm
        · exact hex4_to_5 u4 u1 u2 u3 hu4K hu1K hu2K hu3K hu4a hu1a hu2a hu3a
            hu14.symm hu24.symm hu34.symm hu1_ne_u2 hu13 hu23 h41 hu12 h32.symm
        · by_cases hu3B : u3 ∈ B
          · exact chain5_to_path5 hu3K hu2K hu1K haK hu4K hu23.symm hu13.symm hu3a hu34
              hu1_ne_u2.symm hu2a hu24 hu1a hu14 hu4a.symm h32 hu12.symm hau1.symm hau4 hu3B
          · by_cases hu4B : u4 ∈ B
            · exact chain5_to_path5 hu4K hu2K hu1K haK hu3K hu24.symm hu14.symm hu4a hu34.symm
                hu1_ne_u2.symm hu2a hu23 hu1a hu13 hu3a.symm h42 hu12.symm hau1.symm hau3 hu4B
            · have hhit1 : G.Adj u3 u1 ∨ G.Adj u4 u1 := by
                by_contra hno1; push Not at hno1
                have hnoA : u3 ∉ A ∨ u4 ∉ A := by
                  by_contra hboth; push Not at hboth
                  have hsub : ({u3, u4} : Finset V) ⊆ A ∩ K₁ := fun x hx => by
                    rcases Finset.mem_insert.mp hx with rfl | h'
                    · exact Finset.mem_inter.mpr ⟨hboth.1, hu3K⟩
                    · rw [Finset.mem_singleton.mp h']; exact Finset.mem_inter.mpr ⟨hboth.2, hu4K⟩
                  have := Finset.card_le_card hsub; rw [Finset.card_pair hu34] at this; omega
                rcases hnoA with hu3A | hu4A
                · have hd := hdeg u3 hu3K; rw [if_neg hu3A, if_neg hu3B] at hd
                  have hsub : G.neighborFinset u3 ∩ K₁ ⊆ {a, u2} := fun w hw => by
                    have hxw := (G.mem_neighborFinset u3 w).mp (Finset.mem_inter.mp hw).1
                    have hwK := (Finset.mem_inter.mp hw).2
                    rw [hK_eq_a] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                    rcases hwK with rfl | rfl | rfl | rfl | rfl
                    · simp
                    · exact absurd hxw hno1.1
                    · simp
                    · exact absurd hxw (G.loopless.irrefl _)
                    · exact absurd hxw hu34_adj
                  have hc := Finset.card_le_card hsub; have := Finset.card_insert_le a ({u2} : Finset V); simp at this; omega
                · have hd := hdeg u4 hu4K; rw [if_neg hu4A, if_neg hu4B] at hd
                  have hsub : G.neighborFinset u4 ∩ K₁ ⊆ {a, u2} := fun w hw => by
                    have hxw := (G.mem_neighborFinset u4 w).mp (Finset.mem_inter.mp hw).1
                    have hwK := (Finset.mem_inter.mp hw).2
                    rw [hK_eq_a] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                    rcases hwK with rfl | rfl | rfl | rfl | rfl
                    · simp
                    · exact absurd hxw hno1.2
                    · simp
                    · exact absurd hxw.symm hu34_adj
                    · exact absurd hxw (G.loopless.irrefl _)
                  have hc := Finset.card_le_card hsub; have := Finset.card_insert_le a ({u2} : Finset V); simp at this; omega
              rcases hhit1 with h31 | h41
              · exact hex4_to_5 u4 u2 u1 u3 hu4K hu2K hu1K hu3K hu4a hu2a hu1a hu3a
                  hu24.symm hu14.symm hu34.symm hu1_ne_u2.symm hu23 hu13 h42 hu12.symm h31.symm
              · exact hex4_to_5 u3 u2 u1 u4 hu3K hu2K hu1K hu4K hu3a hu2a hu1a hu4a
                  hu23.symm hu13.symm hu34 hu1_ne_u2.symm hu24 hu14 h32 hu12.symm h41.symm
    · push Not at hdeg4
      have hle3 : ∀ v ∈ K₁, (G.neighborFinset v ∩ K₁).card ≤ 3 := fun v hv => by
        have hlt := hdeg4 v hv
        have hsub : G.neighborFinset v ∩ K₁ ⊆ K₁.erase v := fun w hw =>
          Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1).ne.symm,
            (Finset.mem_inter.mp hw).2⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hv, hK5] at hc; omega
      have hdeg2 : ∃ x ∈ K₁, (G.neighborFinset x ∩ K₁).card = 2 := by
        by_contra hno2; push Not at hno2
        have h3all : ∀ v ∈ K₁, (G.neighborFinset v ∩ K₁).card = 3 := fun v hv => by
          have := hmin2 v hv; have := hle3 v hv; have := hno2 v hv; omega
        have hsum : ∑ v ∈ K₁, (G.neighborFinset v ∩ K₁).card = 15 := by
          rw [Finset.sum_congr rfl fun v hv => h3all v hv, Finset.sum_const, hK5]; norm_num
        have heven : Even (∑ v ∈ K₁, (G.neighborFinset v ∩ K₁).card) := by
          have h := SimpleGraph.sum_degrees_eq_twice_card_edges (G.induce (K₁ : Set V))
          have hsum_eq : ∑ v ∈ K₁, (G.neighborFinset v ∩ K₁).card =
              ∑ v : (K₁ : Set V), (G.induce (K₁ : Set V)).degree v := by
            rw [← Finset.sum_coe_sort K₁]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← (G.induce (K₁ : Set V)).card_neighborFinset_eq_degree]
            have heq : ((G.induce (K₁ : Set V)).neighborFinset v).image Subtype.val =
                G.neighborFinset v.1 ∩ K₁ := by
              ext w; simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_inter,
                SimpleGraph.induce_adj]
              exact ⟨fun ⟨a, hadj, ha⟩ => ⟨ha ▸ hadj, ha ▸ a.2⟩, fun ⟨hadj, hw⟩ => ⟨⟨w, hw⟩, hadj, rfl⟩⟩
            rw [← heq, Finset.card_image_of_injective _ Subtype.val_injective]
          rw [hsum_eq, h]; exact ⟨_, two_mul _⟩
        rw [hsum] at heven; exact (by decide : ¬ Even 15) heven
      obtain ⟨x, hxK, hx2⟩ := hdeg2
      obtain ⟨u, v, huv, hNx_eq⟩ := Finset.card_eq_two.mp hx2
      have huK : u ∈ K₁ := (Finset.mem_inter.mp (hNx_eq ▸ Finset.mem_insert_self u _)).2
      have hvK : v ∈ K₁ := (Finset.mem_inter.mp (hNx_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).2
      have hxu : G.Adj x u := (G.mem_neighborFinset x u).mp (Finset.mem_inter.mp (hNx_eq ▸ Finset.mem_insert_self u _)).1
      have hxv : G.Adj x v := (G.mem_neighborFinset x v).mp (Finset.mem_inter.mp (hNx_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).1
      have hux_ne : u ≠ x := hxu.ne.symm
      have hvx_ne : v ≠ x := hxv.ne.symm
      have hrem2 : (((K₁.erase x).erase u).erase v).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_erase.mpr ⟨hvx_ne, hvK⟩⟩),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hux_ne, huK⟩),
            Finset.card_erase_of_mem hxK, hK5]
      obtain ⟨y, w, hyw, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
      have hy_rem : y ∈ ((K₁.erase x).erase u).erase v := by rw [hrem_eq]; simp
      have hw_rem : w ∈ ((K₁.erase x).erase u).erase v := by rw [hrem_eq]; simp
      have hy_mem := Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy_rem).2).2
      have hw_mem := Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw_rem).2).2
      have hyK : y ∈ K₁ := hy_mem.2; have hyx : y ≠ x := hy_mem.1
      have hwK : w ∈ K₁ := hw_mem.2; have hwx : w ≠ x := hw_mem.1
      have hyu : y ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hy_rem).2).1
      have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_rem).2).1
      have hyv : y ≠ v := (Finset.mem_erase.mp hy_rem).1
      have hwv : w ≠ v := (Finset.mem_erase.mp hw_rem).1
      have hK_eq : K₁ = {x, u, v, y, w} := by
        refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
        · by_cases hzx : z = x; simp [hzx]
          by_cases hzu : z = u; simp [hzu]
          by_cases hzv : z = v; simp [hzv]
          have hz' : z ∈ ((K₁.erase x).erase u).erase v := Finset.mem_erase.mpr ⟨hzv, Finset.mem_erase.mpr ⟨hzu, Finset.mem_erase.mpr ⟨hzx, hz⟩⟩⟩
          rw [hrem_eq] at hz'; simp only [Finset.mem_insert, Finset.mem_singleton] at hz'; simp [hz']
        · rw [card5_of_distinct hux_ne.symm hvx_ne.symm hyx.symm hwx.symm huv hyu.symm hwu.symm hyv.symm hwv.symm hyw, hK5]
      have hnyx : ¬ G.Adj x y := fun h => by
        have hy_in : y ∈ G.neighborFinset x ∩ K₁ := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr h, hyK⟩
        rw [hNx_eq] at hy_in; rcases Finset.mem_insert.mp hy_in with rfl | h'
        · exact hyu rfl
        · exact hyv (Finset.mem_singleton.mp h')
      have hnwx : ¬ G.Adj x w := fun h => by
        have hw_in : w ∈ G.neighborFinset x ∩ K₁ := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x w).mpr h, hwK⟩
        rw [hNx_eq] at hw_in; rcases Finset.mem_insert.mp hw_in with rfl | h'
        · exact hwu rfl
        · exact hwv (Finset.mem_singleton.mp h')
      have hy_sub : G.neighborFinset y ∩ K₁ ⊆ {u, v, w} := fun z hz => by
        obtain ⟨hyz, hzK⟩ := Finset.mem_inter.mp hz
        have hadj := (G.mem_neighborFinset y z).mp hyz
        rw [hK_eq] at hzK; simp only [Finset.mem_insert, Finset.mem_singleton] at hzK ⊢
        rcases hzK with rfl | rfl | rfl | rfl | rfl
        · exact absurd hadj.symm hnyx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd hadj (G.loopless.irrefl _)
        · exact Or.inr (Or.inr rfl)
      have hw_sub : G.neighborFinset w ∩ K₁ ⊆ {u, v, y} := fun z hz => by
        obtain ⟨hwz, hzK⟩ := Finset.mem_inter.mp hz
        have hadj := (G.mem_neighborFinset w z).mp hwz
        rw [hK_eq] at hzK; simp only [Finset.mem_insert, Finset.mem_singleton] at hzK ⊢
        rcases hzK with rfl | rfl | rfl | rfl | rfl
        · exact absurd hadj.symm hnwx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd hadj (G.loopless.irrefl _)
      by_cases hyw_adj : G.Adj y w
      · by_cases hyu_adj : G.Adj y u
        · by_cases hwv_adj : G.Adj w v
          · exact hcyc_to_B x u y w v hxK huK hyK hwK hvK hux_ne.symm hyx.symm hwx.symm hvx_ne.symm
              hyu.symm hwu.symm huv hyw hyv hwv hxu hyu_adj.symm hyw_adj hwv_adj hxv.symm
          · by_cases hyv_adj : G.Adj y v
            · by_cases hwu_adj : G.Adj w u
              · exact hcyc_to_B x v y w u hxK hvK hyK hwK huK hvx_ne.symm hyx.symm hwx.symm hux_ne.symm
                  hyv.symm hwv.symm huv.symm hyw hyu hwu hxv hyv_adj.symm hyw_adj hwu_adj hxu.symm
              · exfalso
                have hs : G.neighborFinset w ∩ K₁ ⊆ {y} := fun t ht => by
                  rcases Finset.mem_insert.mp (hw_sub ht) with h | ht'
                  · exact absurd (h ▸ (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1) hwu_adj
                  · rcases Finset.mem_insert.mp ht' with h | ht''
                    · exact absurd (h ▸ (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1) hwv_adj
                    · exact ht''
                have hc := (Finset.card_le_card hs).trans_eq (Finset.card_singleton y)
                have := hmin2 w hwK; omega
            · have hv_sub : G.neighborFinset v ∩ K₁ ⊆ {x, u} := fun z hz => by
                obtain ⟨hvz, hzK⟩ := Finset.mem_inter.mp hz
                have hadj := (G.mem_neighborFinset v z).mp hvz
                rw [hK_eq] at hzK; simp only [Finset.mem_insert, Finset.mem_singleton] at hzK ⊢
                rcases hzK with rfl | rfl | rfl | h | h
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exact absurd hadj (G.loopless.irrefl _)
                · exact absurd (h ▸ hadj.symm) hyv_adj
                · exact absurd (h ▸ hadj.symm) hwv_adj
              have hv2 := hmin2 v hvK
              have hv_eq : G.neighborFinset v ∩ K₁ = {x, u} :=
                Finset.eq_of_subset_of_card_le hv_sub (by rw [Finset.card_pair hux_ne.symm]; omega)
              have hvu_adj : G.Adj v u :=
                (G.mem_neighborFinset v u).mp (Finset.mem_inter.mp (hv_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u))).1
              have h4B : ∃ z ∈ ({x, v, y, w} : Finset V), z ∈ B := by
                by_contra hnoB; push Not at hnoB
                have hnoA : ∃ z ∈ ({x, v, y, w} : Finset V), z ∉ A := by
                  by_contra hallA; push Not at hallA
                  have hsub : ({x, v, y, w} : Finset V) ⊆ A ∩ K₁ := fun z hz => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    refine Finset.mem_inter.mpr ⟨hallA z (by simp [hz]), ?_⟩
                    rcases hz with rfl | rfl | rfl | rfl <;> assumption
                  have h4 : ({x, v, y, w} : Finset V).card = 4 := by
                    rw [Finset.card_insert_of_notMem (by simp [hvx_ne.symm, hyx.symm, hwx.symm]),
                        Finset.card_insert_of_notMem (by simp [hyv.symm, hwv.symm]), Finset.card_pair hyw]
                  have := Finset.card_le_card hsub; omega
                obtain ⟨z, hz4, hzA⟩ := hnoA
                have hzK : z ∈ K₁ := by simp only [Finset.mem_insert, Finset.mem_singleton] at hz4; rcases hz4 with rfl | rfl | rfl | rfl <;> assumption
                have hd := hdeg z hzK; rw [if_neg hzA, if_neg (hnoB z hz4)] at hd
                rcases Finset.mem_insert.mp hz4 with h | h
                · rw [h] at hd; omega
                · rcases Finset.mem_insert.mp h with h | h
                  · rw [h] at hd; have hc := Finset.card_le_card hv_sub; have := Finset.card_insert_le x ({u} : Finset V); simp at this; omega
                  · rcases Finset.mem_insert.mp h with h | h
                    · rw [h] at hd
                      have hy_sub2 : G.neighborFinset y ∩ K₁ ⊆ {u, w} := fun t ht => by
                        rcases Finset.mem_insert.mp (hy_sub ht) with h1 | ht'
                        · simp [h1]
                        · rcases Finset.mem_insert.mp ht' with h1 | ht''
                          · exact absurd (h1 ▸ (G.mem_neighborFinset y t).mp (Finset.mem_inter.mp ht).1) hyv_adj
                          · simp [Finset.mem_singleton.mp ht'']
                      have hc := Finset.card_le_card hy_sub2; have := Finset.card_insert_le u ({w} : Finset V); simp at this; omega
                    · rw [Finset.mem_singleton.mp h] at hd
                      have hw_sub2 : G.neighborFinset w ∩ K₁ ⊆ {u, y} := fun t ht => by
                        rcases Finset.mem_insert.mp (hw_sub ht) with h1 | ht'
                        · simp [h1]
                        · rcases Finset.mem_insert.mp ht' with h1 | ht''
                          · exact absurd (h1 ▸ (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1) hwv_adj
                          · simp [Finset.mem_singleton.mp ht'']
                      have hc := Finset.card_le_card hw_sub2; have := Finset.card_insert_le u ({y} : Finset V); simp at this; omega
              obtain ⟨z, hz4, hzB⟩ := h4B
              rcases Finset.mem_insert.mp hz4 with rfl | h
              · exact chain5_to_path5 hxK hvK huK hyK hwK hvx_ne.symm hux_ne.symm hyx.symm hwx.symm huv.symm hyv.symm hwv.symm hyu.symm hwu.symm hyw
                  hxv hvu_adj hyu_adj.symm hyw_adj hzB
              · rcases Finset.mem_insert.mp h with rfl | h
                · exact chain5_to_path5 hvK hxK huK hyK hwK hvx_ne huv.symm hyv.symm hwv.symm hux_ne.symm hyx.symm hwx.symm hyu.symm hwu.symm hyw
                    hxv.symm hxu hyu_adj.symm hyw_adj hzB
                · have hwu_adj : G.Adj w u := by
                    by_contra hno_wu
                    have hs : G.neighborFinset w ∩ K₁ ⊆ {y} := fun t ht => by
                      rcases Finset.mem_insert.mp (hw_sub ht) with h1 | ht'
                      · exact absurd (h1 ▸ (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1) hno_wu
                      · rcases Finset.mem_insert.mp ht' with h1 | ht''
                        · exact absurd (h1 ▸ (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1) hwv_adj
                        · exact ht''
                    have hc := (Finset.card_le_card hs).trans_eq (Finset.card_singleton y)
                    have := hmin2 w hwK; omega
                  rcases Finset.mem_insert.mp h with rfl | h
                  · exact chain5_to_path5 hyK hwK huK hvK hxK hyw hyu hyv hyx hwu hwv hwx huv hux_ne hvx_ne
                      hyw_adj hwu_adj hvu_adj.symm hxv.symm hzB
                  · rw [Finset.mem_singleton.mp h] at hzB
                    exact chain5_to_path5 hwK hyK huK hvK hxK hyw.symm hwu hwv hwx hyu hyv hyx huv hux_ne hvx_ne
                      hyw_adj.symm hyu_adj hvu_adj.symm hxv.symm hzB
        · by_cases hyv_adj : G.Adj y v
          · by_cases hwu_adj : G.Adj w u
            · exact hcyc_to_B x v y w u hxK hvK hyK hwK huK hvx_ne.symm hyx.symm hwx.symm hux_ne.symm
                hyv.symm hwv.symm huv.symm hyw hyu hwu hxv hyv_adj.symm hyw_adj hwu_adj hxu.symm
            · by_cases hwv_adj : G.Adj w v
              · have hu_sub : G.neighborFinset u ∩ K₁ ⊆ {x, v} := fun z hz => by
                  obtain ⟨huz, hzK⟩ := Finset.mem_inter.mp hz
                  have hadj := (G.mem_neighborFinset u z).mp huz
                  rw [hK_eq] at hzK; simp only [Finset.mem_insert, Finset.mem_singleton] at hzK ⊢
                  rcases hzK with rfl | rfl | rfl | h | h
                  · exact Or.inl rfl
                  · exact absurd hadj (G.loopless.irrefl _)
                  · exact Or.inr rfl
                  · exact absurd (h ▸ hadj.symm) hyu_adj
                  · exact absurd (h ▸ hadj.symm) hwu_adj
                have hu2 := hmin2 u huK
                have hu_eq : G.neighborFinset u ∩ K₁ = {x, v} :=
                  Finset.eq_of_subset_of_card_le hu_sub (by rw [Finset.card_pair hvx_ne.symm]; omega)
                have huv_adj : G.Adj u v :=
                  (G.mem_neighborFinset u v).mp (Finset.mem_inter.mp (hu_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).1
                have h4B : ∃ z ∈ ({x, u, y, w} : Finset V), z ∈ B := by
                  by_contra hnoB; push Not at hnoB
                  have hnoA : ∃ z ∈ ({x, u, y, w} : Finset V), z ∉ A := by
                    by_contra hallA; push Not at hallA
                    have hsub : ({x, u, y, w} : Finset V) ⊆ A ∩ K₁ := fun z hz => by
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                      refine Finset.mem_inter.mpr ⟨hallA z (by simp [hz]), ?_⟩
                      rcases hz with rfl | rfl | rfl | rfl <;> assumption
                    have h4 : ({x, u, y, w} : Finset V).card = 4 := by
                      rw [Finset.card_insert_of_notMem (by simp [hux_ne.symm, hyx.symm, hwx.symm]),
                          Finset.card_insert_of_notMem (by simp [hyu.symm, hwu.symm]), Finset.card_pair hyw]
                    have := Finset.card_le_card hsub; omega
                  obtain ⟨z, hz4, hzA⟩ := hnoA
                  have hzK : z ∈ K₁ := by simp only [Finset.mem_insert, Finset.mem_singleton] at hz4; rcases hz4 with rfl | rfl | rfl | rfl <;> assumption
                  have hd := hdeg z hzK; rw [if_neg hzA, if_neg (hnoB z hz4)] at hd
                  rcases Finset.mem_insert.mp hz4 with h | h
                  · rw [h] at hd; omega
                  · rcases Finset.mem_insert.mp h with h | h
                    · rw [h] at hd; have hc := Finset.card_le_card hu_sub; have := Finset.card_insert_le x ({v} : Finset V); simp at this; omega
                    · rcases Finset.mem_insert.mp h with h | h
                      · rw [h] at hd
                        have hy_sub2 : G.neighborFinset y ∩ K₁ ⊆ {v, w} := fun t ht => by
                          rcases Finset.mem_insert.mp (hy_sub ht) with h1 | ht'
                          · exact absurd (h1 ▸ (G.mem_neighborFinset y t).mp (Finset.mem_inter.mp ht).1) hyu_adj
                          · exact ht'
                        have hc := Finset.card_le_card hy_sub2; have := Finset.card_insert_le v ({w} : Finset V); simp at this; omega
                      · rw [Finset.mem_singleton.mp h] at hd
                        have hw_sub2 : G.neighborFinset w ∩ K₁ ⊆ {v, y} := fun t ht => by
                          rcases Finset.mem_insert.mp (hw_sub ht) with h1 | ht'
                          · exact absurd (h1 ▸ (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1) hwu_adj
                          · exact ht'
                        have hc := Finset.card_le_card hw_sub2; have := Finset.card_insert_le v ({y} : Finset V); simp at this; omega
                obtain ⟨z, hz4, hzB⟩ := h4B
                rcases Finset.mem_insert.mp hz4 with rfl | h
                · exact chain5_to_path5 hxK huK hvK hyK hwK hux_ne.symm hvx_ne.symm hyx.symm hwx.symm huv hyu.symm hwu.symm hyv.symm hwv.symm hyw
                    hxu huv_adj hyv_adj.symm hyw_adj hzB
                · rcases Finset.mem_insert.mp h with rfl | h
                  · exact chain5_to_path5 huK hxK hvK hyK hwK hux_ne huv hyu.symm hwu.symm hvx_ne.symm hyx.symm hwx.symm hyv.symm hwv.symm hyw
                      hxu.symm hxv hyv_adj.symm hyw_adj hzB
                  · rcases Finset.mem_insert.mp h with rfl | h
                    · exact chain5_to_path5 hyK hwK hvK huK hxK hyw hyv hyu hyx hwv hwu hwx huv.symm hvx_ne hux_ne
                        hyw_adj hwv_adj huv_adj.symm hxu.symm hzB
                    · rw [Finset.mem_singleton.mp h] at hzB
                      exact chain5_to_path5 hwK hyK hvK huK hxK hyw.symm hwv hwu hwx hyv hyu hyx huv.symm hvx_ne hux_ne
                        hyw_adj.symm hyv_adj huv_adj.symm hxu.symm hzB
              · exfalso
                have hs : G.neighborFinset w ∩ K₁ ⊆ {y} := fun t ht => by
                  rcases Finset.mem_insert.mp (hw_sub ht) with h1 | ht'
                  · exact absurd (h1 ▸ (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1) hwu_adj
                  · rcases Finset.mem_insert.mp ht' with h1 | ht''
                    · exact absurd (h1 ▸ (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1) hwv_adj
                    · exact ht''
                have hc := (Finset.card_le_card hs).trans_eq (Finset.card_singleton y)
                have := hmin2 w hwK; omega
          · exfalso
            have hs : G.neighborFinset y ∩ K₁ ⊆ {w} := fun t ht => by
              rcases Finset.mem_insert.mp (hy_sub ht) with h1 | ht'
              · exact absurd (h1 ▸ (G.mem_neighborFinset y t).mp (Finset.mem_inter.mp ht).1) hyu_adj
              · rcases Finset.mem_insert.mp ht' with h1 | ht''
                · exact absurd (h1 ▸ (G.mem_neighborFinset y t).mp (Finset.mem_inter.mp ht).1) hyv_adj
                · exact ht''
            have hc := (Finset.card_le_card hs).trans_eq (Finset.card_singleton w)
            have := hmin2 y hyK; omega
      · have hy_sub2 : G.neighborFinset y ∩ K₁ ⊆ {u, v} := fun t ht => by
          rcases Finset.mem_insert.mp (hy_sub ht) with h1 | ht'
          · simp [h1]
          · rcases Finset.mem_insert.mp ht' with h1 | ht''
            · simp [h1]
            · exact absurd ((Finset.mem_singleton.mp ht'') ▸ (G.mem_neighborFinset y t).mp (Finset.mem_inter.mp ht).1) hyw_adj
        have hw_sub2 : G.neighborFinset w ∩ K₁ ⊆ {u, v} := fun t ht => by
          rcases Finset.mem_insert.mp (hw_sub ht) with h1 | ht'
          · simp [h1]
          · rcases Finset.mem_insert.mp ht' with h1 | ht''
            · simp [h1]
            · exact absurd ((Finset.mem_singleton.mp ht'') ▸ (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1) (fun h => hyw_adj h.symm)
        have hy2 := hmin2 y hyK; have hw2 := hmin2 w hwK
        have hy_eq : G.neighborFinset y ∩ K₁ = {u, v} := Finset.eq_of_subset_of_card_le hy_sub2 (by rw [Finset.card_pair huv]; omega)
        have hw_eq : G.neighborFinset w ∩ K₁ = {u, v} := Finset.eq_of_subset_of_card_le hw_sub2 (by rw [Finset.card_pair huv]; omega)
        have hyu_adj : G.Adj y u := (G.mem_neighborFinset y u).mp (Finset.mem_inter.mp (hy_eq ▸ Finset.mem_insert_self u _)).1
        have hyv_adj : G.Adj y v := (G.mem_neighborFinset y v).mp (Finset.mem_inter.mp (hy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).1
        have hwu_adj : G.Adj w u := (G.mem_neighborFinset w u).mp (Finset.mem_inter.mp (hw_eq ▸ Finset.mem_insert_self u _)).1
        have hwv_adj : G.Adj w v := (G.mem_neighborFinset w v).mp (Finset.mem_inter.mp (hw_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).1
        have h3B : ∃ z ∈ ({x, y, w} : Finset V), z ∈ B := by
          by_contra hnoB; push Not at hnoB
          have hnoA : ∃ z ∈ ({x, y, w} : Finset V), z ∉ A := by
            by_contra hallA; push Not at hallA
            have hsub : ({x, y, w} : Finset V) ⊆ A ∩ K₁ := fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              refine Finset.mem_inter.mpr ⟨hallA z (by simp [hz]), ?_⟩
              rcases hz with rfl | rfl | rfl <;> assumption
            have h3 : ({x, y, w} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hyx.symm, hwx.symm]), Finset.card_pair hyw]
            have := Finset.card_le_card hsub; omega
          obtain ⟨z, hz3, hzA⟩ := hnoA
          have hzK : z ∈ K₁ := by simp only [Finset.mem_insert, Finset.mem_singleton] at hz3; rcases hz3 with rfl | rfl | rfl <;> assumption
          have hd := hdeg z hzK; rw [if_neg hzA, if_neg (hnoB z hz3)] at hd
          rcases Finset.mem_insert.mp hz3 with h | h
          · rw [h] at hd; omega
          · rcases Finset.mem_insert.mp h with h | h
            · rw [h] at hd; have hc := Finset.card_le_card hy_sub2; have := Finset.card_insert_le u ({v} : Finset V); simp at this; omega
            · rw [Finset.mem_singleton.mp h] at hd; have hc := Finset.card_le_card hw_sub2; have := Finset.card_insert_le u ({v} : Finset V); simp at this; omega
        obtain ⟨z, hz3, hzB⟩ := h3B
        rcases Finset.mem_insert.mp hz3 with rfl | h
        · exact chain5_to_path5 hxK huK hyK hvK hwK hux_ne.symm hyx.symm hvx_ne.symm hwx.symm hyu.symm huv hwu.symm hyv hyw hwv.symm
            hxu hyu_adj.symm hyv_adj hwv_adj.symm hzB
        · rcases Finset.mem_insert.mp h with rfl | h
          · exact chain5_to_path5 hyK huK hxK hvK hwK hyu hyx hyv hyw hux_ne huv hwu.symm hvx_ne.symm hwx.symm hwv.symm
              hyu_adj hxu.symm hxv hwv_adj.symm hzB
          · rw [Finset.mem_singleton.mp h] at hzB
            exact chain5_to_path5 hwK huK hxK hvK hyK hwu hwx hwv hyw.symm hux_ne huv hyu.symm hvx_ne.symm hyx.symm hyv.symm
              hwu_adj hxu.symm hxv hyv_adj.symm hzB

/-! ## Section 3 — 4-Vertex Component Helper (`comp4_ham_from_B`) -/

private lemma card4_of_distinct {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset V).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_pair hcd]

private lemma chain4_to_path4 {G : SimpleGraph V} {K₁ B : Finset V}
    {v0 v1 v2 v3 : V}
    (h0 : v0 ∈ K₁) (h1 : v1 ∈ K₁) (h2 : v2 ∈ K₁) (h3 : v3 ∈ K₁)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (hv0B : v0 ∈ B) :
    ∃ p : Fin 4 → V, Function.Injective p ∧ (∀ i, p i ∈ K₁) ∧ p 0 ∈ B ∧
      ∀ i : Fin 3, G.Adj (p i.castSucc) (p i.succ) := by
  let p : Fin 4 → V := ![v0, v1, v2, v3]
  refine ⟨p, fun a b hab => ?_, fun i => by fin_cases i <;> assumption, hv0B,
    fun i => by fin_cases i <;> simpa [p]⟩
  fin_cases a <;> fin_cases b <;> dsimp [p] at hab
  all_goals first | rfl | exact absurd hab ‹_› | exact absurd hab.symm ‹_›

/-- Connected 4-vertex component `K₁` where `v ∉ B → 2 ≤ deg_{K₁}(v)` and no vertex is adjacent
to 3 leaves has a Hamilton path starting in `B`. -/
private lemma comp4_ham_from_B_gen {G : SimpleGraph V} [DecidableRel G.Adj]
    (K₁ B : Finset V) (hK4 : K₁.card = 4)
    (hKconn : (G.induce (K₁ : Set V)).Connected)
    (hBsub : B ⊆ K₁) (hBne : B.Nonempty)
    (hB1 : ∀ v ∈ K₁, v ∉ B → 2 ≤ (G.neighborFinset v ∩ K₁).card)
    (hno_star : ∀ c ∈ K₁, ¬ (∀ v ∈ K₁, v ≠ c → (G.neighborFinset v ∩ K₁).card = 1)) :
    ∃ p : Fin 4 → V, Function.Injective p ∧ (∀ i, p i ∈ K₁) ∧ p 0 ∈ B ∧
      ∀ i : Fin 3, G.Adj (p i.castSucc) (p i.succ) := by
  classical
  have hKpos : ∀ v ∈ K₁, 1 ≤ (G.neighborFinset v ∩ K₁).card := fun v hv => by
    by_contra h0
    have hemp : G.neighborFinset v ∩ K₁ = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨w, hw, hvw⟩ := Finset.exists_mem_ne (by omega : 1 < K₁.card) v
    exact (hKconn.preconnected ⟨v, hv⟩ ⟨w, hw⟩).elim fun p => by
      cases p with
      | nil => exact hvw rfl
      | @cons _ x _ hadj _ =>
        exact Finset.notMem_empty x.1 (hemp ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v x.1).mpr hadj, x.2⟩)
  obtain ⟨u0, hu0K⟩ := Finset.card_pos.mp (by omega : 0 < K₁.card)
  have hu0_pos := hKpos u0 hu0K
  obtain ⟨u1, hu1_in⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u0 ∩ K₁).card)
  have hu01 : G.Adj u0 u1 := (G.mem_neighborFinset u0 u1).mp (Finset.mem_inter.mp hu1_in).1
  have hu1K : u1 ∈ K₁ := (Finset.mem_inter.mp hu1_in).2
  have hu01_ne : u0 ≠ u1 := hu01.ne
  have hrem2 : ((K₁.erase u0).erase u1).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu01_ne.symm, hu1K⟩),
        Finset.card_erase_of_mem hu0K, hK4]
  obtain ⟨u2, u3, hu23, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
  have hu2_er : u2 ∈ (K₁.erase u0).erase u1 := by rw [hrem_eq]; simp
  have hu3_er : u3 ∈ (K₁.erase u0).erase u1 := by rw [hrem_eq]; simp
  have hu2K : u2 ∈ K₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu2_er).2).2
  have hu3K : u3 ∈ K₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu3_er).2).2
  have hu02 : u0 ≠ u2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu2_er).2).1.symm
  have hu03 : u0 ≠ u3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu3_er).2).1.symm
  have hu12 : u1 ≠ u2 := (Finset.mem_erase.mp hu2_er).1.symm
  have hu13 : u1 ≠ u3 := (Finset.mem_erase.mp hu3_er).1.symm
  have hK_eq : K₁ = {u0, u1, u2, u3} := by
    refine (Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    · rw [card4_of_distinct hu01_ne hu02 hu03 hu12 hu13 hu23, hK4]
  have hpath_to_B : ∀ (a b c d : V),
      a ∈ K₁ → b ∈ K₁ → c ∈ K₁ → d ∈ K₁ →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      G.Adj a b → G.Adj b c → G.Adj c d →
      ∃ p : Fin 4 → V, Function.Injective p ∧ (∀ i, p i ∈ K₁) ∧ p 0 ∈ B ∧
        ∀ i : Fin 3, G.Adj (p i.castSucc) (p i.succ) := by
    intro a b c d ha hb hc hd hab hac had hbc hbd hcd eab ebc ecd
    by_cases haB : a ∈ B
    · exact chain4_to_path4 ha hb hc hd hab hac had hbc hbd hcd eab ebc ecd haB
    · by_cases hdB : d ∈ B
      · exact chain4_to_path4 hd hc hb ha hcd.symm hbd.symm had.symm hbc.symm hac.symm hab.symm ecd.symm ebc.symm eab.symm hdB
      · have hK4' : K₁ = {a, b, c, d} := by
          refine (Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_).symm
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl | rfl <;> assumption
          · rw [card4_of_distinct hab hac had hbc hbd hcd, hK4]
        obtain ⟨x, hxB⟩ := hBne
        have hxK := hBsub hxB
        rw [hK4'] at hxK; simp only [Finset.mem_insert, Finset.mem_singleton] at hxK
        have ha2 := hB1 a ha haB
        have hd2 := hB1 d hd hdB
        have ha_hit : G.Adj a c ∨ G.Adj a d := by
          by_contra hno; push Not at hno
          have hsub : G.neighborFinset a ∩ K₁ ⊆ {b} := fun w hw => by
            have haw := (G.mem_neighborFinset a w).mp (Finset.mem_inter.mp hw).1
            have hwK := (Finset.mem_inter.mp hw).2
            rw [hK4'] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
            rcases hwK with rfl | rfl | rfl | rfl
            · exact absurd haw (G.loopless.irrefl _)
            · simp
            · exact absurd haw hno.1
            · exact absurd haw hno.2
          have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton b); omega
        have hd_hit : G.Adj d a ∨ G.Adj d b := by
          by_contra hno; push Not at hno
          have hsub : G.neighborFinset d ∩ K₁ ⊆ {c} := fun w hw => by
            have hdw := (G.mem_neighborFinset d w).mp (Finset.mem_inter.mp hw).1
            have hwK := (Finset.mem_inter.mp hw).2
            rw [hK4'] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
            rcases hwK with rfl | rfl | rfl | rfl
            · exact absurd hdw hno.1
            · exact absurd hdw hno.2
            · simp
            · exact absurd hdw (G.loopless.irrefl _)
          have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton c); omega
        rcases hxK with rfl | rfl | rfl | rfl
        · exact absurd hxB haB
        · rcases hd_hit with hda | hdb
          · exact chain4_to_path4 hb hc hd ha hbc hbd hab.symm hcd hac.symm had.symm ebc ecd hda hxB
          · rcases ha_hit with hac' | had'
            · exact chain4_to_path4 hb hd hc ha hbd hbc hab.symm hcd.symm had.symm hac.symm hdb.symm ecd.symm hac'.symm hxB
            · exact chain4_to_path4 hb hc hd ha hbc hbd hab.symm hcd hac.symm had.symm ebc ecd had'.symm hxB
        · rcases ha_hit with hac' | had'
          · rcases hd_hit with hda | hdb
            · exact chain4_to_path4 hc hd ha hb hcd hac.symm hbc.symm had.symm hbd.symm hab ecd hda eab hxB
            · exact chain4_to_path4 hc ha hb hd hac.symm hbc.symm hcd hab had hbd hac'.symm eab hdb.symm hxB
          · exact chain4_to_path4 hc hb ha hd hbc.symm hac.symm hcd hab.symm hbd had ebc.symm eab.symm had' hxB
        · exact absurd hxB hdB
  have hbridge : G.Adj u0 u2 ∨ G.Adj u0 u3 ∨ G.Adj u1 u2 ∨ G.Adj u1 u3 := by
    by_contra hno; push Not at hno
    exact (hKconn.preconnected ⟨u0, hu0K⟩ ⟨u2, hu2K⟩).elim fun p => by
      have hreach : ∀ {a b : (K₁ : Set V)} (w : (G.induce (K₁ : Set V)).Walk a b),
          a.1 = u0 ∨ a.1 = u1 → b.1 = u2 ∨ b.1 = u3 → False := by
        intro a b w
        induction w with
        | nil =>
          intro ha hb
          rcases ha with h | h <;> rcases hb with h' | h' <;> rw [h] at h'
          · exact hu02 h'
          · exact hu03 h'
          · exact hu12 h'
          · exact hu13 h'
        | @cons a c b hadj _ ih =>
          intro ha hb
          have hac : G.Adj a.1 c.1 := hadj
          have hcK : c.1 ∈ K₁ := c.2
          have hcK' : c.1 ∈ ({u0, u1, u2, u3} : Finset V) := hK_eq ▸ hcK
          simp only [Finset.mem_insert, Finset.mem_singleton] at hcK'
          rcases ha with h | h <;> rcases hcK' with hc | hc | hc | hc
          · exact ih (Or.inl hc) hb
          · exact ih (Or.inr hc) hb
          · exact hno.1 (h ▸ hc ▸ hac)
          · exact hno.2.1 (h ▸ hc ▸ hac)
          · exact ih (Or.inl hc) hb
          · exact ih (Or.inr hc) hb
          · exact hno.2.2.1 (h ▸ hc ▸ hac)
          · exact hno.2.2.2 (h ▸ hc ▸ hac)
      exact hreach p (Or.inl rfl) (Or.inl rfl)
  by_cases h23 : G.Adj u2 u3
  · rcases hbridge with h02 | h03 | h12 | h13
    · exact hpath_to_B u1 u0 u2 u3 hu1K hu0K hu2K hu3K hu01_ne.symm hu12 hu13 hu02 hu03 hu23 hu01.symm h02 h23
    · exact hpath_to_B u1 u0 u3 u2 hu1K hu0K hu3K hu2K hu01_ne.symm hu13 hu12 hu03 hu02 hu23.symm hu01.symm h03 h23.symm
    · exact hpath_to_B u0 u1 u2 u3 hu0K hu1K hu2K hu3K hu01_ne hu02 hu03 hu12 hu13 hu23 hu01 h12 h23
    · exact hpath_to_B u0 u1 u3 u2 hu0K hu1K hu3K hu2K hu01_ne hu03 hu02 hu13 hu12 hu23.symm hu01 h13 h23.symm
  · have hu2_hit : G.Adj u2 u0 ∨ G.Adj u2 u1 := by
      have hu2p := hKpos u2 hu2K
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u2 ∩ K₁).card)
      have h2w := (G.mem_neighborFinset u2 w).mp (Finset.mem_inter.mp hw).1
      have hwK := (Finset.mem_inter.mp hw).2
      rw [hK_eq] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
      rcases hwK with rfl | rfl | rfl | rfl
      · exact Or.inl h2w
      · exact Or.inr h2w
      · exact absurd h2w (G.loopless.irrefl _)
      · exact absurd h2w h23
    have hu3_hit : G.Adj u3 u0 ∨ G.Adj u3 u1 := by
      have hu3p := hKpos u3 hu3K
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u3 ∩ K₁).card)
      have h3w := (G.mem_neighborFinset u3 w).mp (Finset.mem_inter.mp hw).1
      have hwK := (Finset.mem_inter.mp hw).2
      rw [hK_eq] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
      rcases hwK with rfl | rfl | rfl | rfl
      · exact Or.inl h3w
      · exact Or.inr h3w
      · exact absurd h3w.symm h23
      · exact absurd h3w (G.loopless.irrefl _)
    rcases hu2_hit with h20 | h21 <;> rcases hu3_hit with h30 | h31
    · by_cases h21 : G.Adj u2 u1
      · exact hpath_to_B u3 u0 u2 u1 hu3K hu0K hu2K hu1K hu03.symm hu23.symm hu13.symm hu02 hu01_ne hu12.symm h30 h20.symm h21
      · by_cases h31 : G.Adj u3 u1
        · exact hpath_to_B u2 u0 u3 u1 hu2K hu0K hu3K hu1K hu02.symm hu23 hu12.symm hu03 hu01_ne hu13.symm h20 h30.symm h31
        · exfalso
          have hu1_pos := hKpos u1 hu1K
          have hu2_pos := hKpos u2 hu2K
          have hu3_pos := hKpos u3 hu3K
          refine hno_star u0 hu0K (fun v hv hv0 => ?_)
          rw [hK_eq] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact absurd rfl hv0
          · have hs : G.neighborFinset v ∩ K₁ ⊆ {u0} := fun w hw => by
              have h1w := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
              have hwK := (Finset.mem_inter.mp hw).2
              rw [hK_eq] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
              rcases hwK with rfl | rfl | rfl | rfl
              · simp
              · exact absurd h1w (G.loopless.irrefl _)
              · exact absurd h1w.symm h21
              · exact absurd h1w.symm h31
            exact le_antisymm ((Finset.card_le_card hs).trans_eq (Finset.card_singleton u0)) hu1_pos
          · have hs : G.neighborFinset v ∩ K₁ ⊆ {u0} := fun w hw => by
              have h2w := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
              have hwK := (Finset.mem_inter.mp hw).2
              rw [hK_eq] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
              rcases hwK with rfl | rfl | rfl | rfl
              · simp
              · exact absurd h2w h21
              · exact absurd h2w (G.loopless.irrefl _)
              · exact absurd h2w h23
            exact le_antisymm ((Finset.card_le_card hs).trans_eq (Finset.card_singleton u0)) hu2_pos
          · have hs : G.neighborFinset v ∩ K₁ ⊆ {u0} := fun w hw => by
              have h3w := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
              have hwK := (Finset.mem_inter.mp hw).2
              rw [hK_eq] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
              rcases hwK with rfl | rfl | rfl | rfl
              · simp
              · exact absurd h3w h31
              · exact absurd h3w.symm h23
              · exact absurd h3w (G.loopless.irrefl _)
            exact le_antisymm ((Finset.card_le_card hs).trans_eq (Finset.card_singleton u0)) hu3_pos
    · exact hpath_to_B u2 u0 u1 u3 hu2K hu0K hu1K hu3K hu02.symm hu12.symm hu23 hu01_ne hu03 hu13 h20 hu01 h31.symm
    · exact hpath_to_B u3 u0 u1 u2 hu3K hu0K hu1K hu2K hu03.symm hu13.symm hu23.symm hu01_ne hu02 hu12 h30 hu01 h21.symm
    · by_cases h20 : G.Adj u2 u0
      · exact hpath_to_B u3 u1 u2 u0 hu3K hu1K hu2K hu0K hu13.symm hu23.symm hu03.symm hu12 hu01_ne.symm hu02.symm h31 h21.symm h20
      · by_cases h30 : G.Adj u3 u0
        · exact hpath_to_B u2 u1 u3 u0 hu2K hu1K hu3K hu0K hu12.symm hu23 hu02.symm hu13 hu01_ne.symm hu03.symm h21 h31.symm h30
        · exfalso
          have hu2_pos := hKpos u2 hu2K
          have hu3_pos := hKpos u3 hu3K
          refine hno_star u1 hu1K (fun v hv hv1 => ?_)
          rw [hK_eq] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · have hs : G.neighborFinset v ∩ K₁ ⊆ {u1} := fun w hw => by
              have h0w := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
              have hwK := (Finset.mem_inter.mp hw).2
              rw [hK_eq] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
              rcases hwK with rfl | rfl | rfl | rfl
              · exact absurd h0w (G.loopless.irrefl _)
              · simp
              · exact absurd h0w.symm h20
              · exact absurd h0w.symm h30
            exact le_antisymm ((Finset.card_le_card hs).trans_eq (Finset.card_singleton u1)) hu0_pos
          · exact absurd rfl hv1
          · have hs : G.neighborFinset v ∩ K₁ ⊆ {u1} := fun w hw => by
              have h2w := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
              have hwK := (Finset.mem_inter.mp hw).2
              rw [hK_eq] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
              rcases hwK with rfl | rfl | rfl | rfl
              · exact absurd h2w h20
              · simp
              · exact absurd h2w (G.loopless.irrefl _)
              · exact absurd h2w h23
            exact le_antisymm ((Finset.card_le_card hs).trans_eq (Finset.card_singleton u1)) hu2_pos
          · have hs : G.neighborFinset v ∩ K₁ ⊆ {u1} := fun w hw => by
              have h3w := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
              have hwK := (Finset.mem_inter.mp hw).2
              rw [hK_eq] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
              rcases hwK with rfl | rfl | rfl | rfl
              · exact absurd h3w h30
              · simp
              · exact absurd h3w.symm h23
              · exact absurd h3w (G.loopless.irrefl _)
            exact le_antisymm ((Finset.card_le_card hs).trans_eq (Finset.card_singleton u1)) hu3_pos

/-- Connected 4-vertex component `K₁` with `|A ∩ K₁| ≤ 2` always has a Hamilton path starting in `B`. -/
private lemma comp4_ham_from_B {G : SimpleGraph V} [DecidableRel G.Adj]
    (K₁ A B : Finset V) (hK4 : K₁.card = 4)
    (hKconn : (G.induce (K₁ : Set V)).Connected)
    (hAK1 : (A ∩ K₁).card ≤ 2)
    (hBsub : B ⊆ K₁) (hBne : B.Nonempty)
    (hdeg : ∀ v ∈ K₁, (if v ∈ A then 2 else 3) ≤ (G.neighborFinset v ∩ K₁).card + (if v ∈ B then 1 else 0)) :
    ∃ p : Fin 4 → V, Function.Injective p ∧ (∀ i, p i ∈ K₁) ∧ p 0 ∈ B ∧
      ∀ i : Fin 3, G.Adj (p i.castSucc) (p i.succ) := by
  refine comp4_ham_from_B_gen K₁ B hK4 hKconn hBsub hBne (fun v hv hvB => ?_) (fun c hc hstar => ?_)
  · have hd := hdeg v hv; rw [if_neg hvB] at hd
    by_cases hvA : v ∈ A <;> [rw [if_pos hvA] at hd; rw [if_neg hvA] at hd] <;> omega
  · have hc_er : (K₁.erase c).card = 3 := by rw [Finset.card_erase_of_mem hc, hK4]
    have hsub : K₁.erase c ⊆ A ∩ K₁ := fun v hv => by
      have hvc := (Finset.mem_erase.mp hv).1
      have hvK := (Finset.mem_erase.mp hv).2
      have h1 := hstar v hvK hvc
      have hd := hdeg v hvK
      refine Finset.mem_inter.mpr ⟨?_, hvK⟩
      by_contra hvA; rw [if_neg hvA] at hd
      by_cases hvB : v ∈ B <;> [rw [if_pos hvB] at hd; rw [if_neg hvB] at hd] <;> omega
    have := Finset.card_le_card hsub; omega

/-! ## Section 4 — `k = 1` Case (`|S| = 1`, `(2, 5)` and `(3, 4)`) -/

private lemma ruleC_loc_of_miss_le1 {G : SimpleGraph V} [DecidableRel G.Adj]
    {C1 : Finset V} (hC1 : C1.card = 8) {u x y : V}
    (hx : x ∈ C1) (hy : y ∈ C1) (hux : G.Adj u x) (hxy : G.Adj x y)
    (bad : V) (hcov : ∀ v ∈ C1, v ≠ bad →
      v ∈ G.neighborFinset u ∩ C1 ∨ G.Adj x v ∨ G.Adj y v) :
    RuleC_loc G u C1 := by
  refine ⟨x, hx, y, hy, hux, hxy, ?_⟩
  have hsub : C1.erase bad ⊆ (G.neighborFinset u ∩ C1) ∪ (G.neighborFinset x ∩ C1) ∪
      (G.neighborFinset y ∩ C1) := by
    intro v hv
    obtain ⟨hvne, hvC⟩ := Finset.mem_erase.mp hv
    rcases hcov v hvC hvne with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x v).mpr h, hvC⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y v).mpr h, hvC⟩)
  have hc := Finset.card_le_card hsub
  have h7 : 7 ≤ (C1.erase bad).card := by
    by_cases hbad : bad ∈ C1
    · rw [Finset.card_erase_of_mem hbad, hC1]
    · rw [Finset.erase_eq_of_notMem hbad, hC1]; omega
  omega

private lemma isConnectedSet_sub_closed {G : SimpleGraph V}
    {C1 S F : Finset V} (hconn : IsConnectedSet G C1)
    (_ : S ⊆ C1) (hFsub : F ⊆ C1 \ S) (hFne : F.Nonempty)
    (hFclosed : ∀ v ∈ F, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ F)
    (hFne_all : ((C1 \ S) \ F).Nonempty) :
    ∃ s ∈ S, ∃ y ∈ F, G.Adj s y := by
  obtain ⟨y0, hy0F⟩ := hFne
  obtain ⟨w0, hw0⟩ := hFne_all
  have hy0C : y0 ∈ C1 := (Finset.mem_sdiff.mp (hFsub hy0F)).1
  have hw0C : w0 ∈ C1 := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw0).1).1
  have hw0S : w0 ∉ S := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw0).1).2
  have hw0F : w0 ∉ F := (Finset.mem_sdiff.mp hw0).2
  obtain ⟨p, hp⟩ := hconn.2 y0 hy0C w0 hw0C
  have hwalk : ∀ {a b : V} (w : G.Walk a b),
      (∀ z ∈ w.support, z ∈ C1) → a ∈ F → b ∉ F → b ∉ S → ∃ s ∈ S, ∃ y ∈ F, G.Adj s y := by
    intro a b w
    induction w with
    | nil => intro _ ha hb _; exact absurd ha hb
    | @cons a c b hadj rest ih =>
      intro hsup haF hbF hbS
      have hcC : c ∈ C1 := hsup c (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))
      by_cases hcS : c ∈ S
      · exact ⟨c, hcS, a, haF, hadj.symm⟩
      · exact ih (fun z hz => hsup z (List.mem_cons_of_mem _ hz))
          (hFclosed a haF c (Finset.mem_sdiff.mpr ⟨hcC, hcS⟩) hadj) hbF hbS
  exact hwalk p hp hy0F hw0F hw0S

private lemma fiber_connected_of_card_le3 {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S F : Finset V} (hres : ResidHyps G z u C1)
    (hSsub : S ⊆ C1) (hS1 : S.card = 1) (hFsub : F ⊆ C1 \ S)
    (hFclosed : ∀ v ∈ F, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ F)
    (hFne : F.Nonempty) (hFle3 : F.card ≤ 3) :
    (G.induce (F : Set V)).Connected := by
  have hFdeg : ∀ v ∈ F, 1 ≤ (G.neighborFinset v ∩ F).card := fun v hv => by
    have hdeg := (resid_degC_bounds hres (Finset.mem_sdiff.mp (hFsub hv)).1).1
    have hsp := fiber_deg_split hSsub hFsub hFclosed hv
    have hs1 : (G.neighborFinset v ∩ S).card ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_right).trans_eq hS1
    omega
  haveI : Nonempty (F : Set V) := ⟨⟨hFne.choose, hFne.choose_spec⟩⟩
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
  by_cases hab : a = b
  · subst hab; exact ⟨SimpleGraph.Walk.nil⟩
  · by_cases hadj : G.Adj a b
    · exact ⟨@SimpleGraph.Walk.cons _ (G.induce (F : Set V)) ⟨a, ha⟩ ⟨b, hb⟩ ⟨b, hb⟩ hadj SimpleGraph.Walk.nil⟩
    · have ha_pos := hFdeg a ha
      obtain ⟨c, hc_in⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset a ∩ F).card)
      have hac : G.Adj a c := (G.mem_neighborFinset a c).mp (Finset.mem_inter.mp hc_in).1
      have hcF : c ∈ F := (Finset.mem_inter.mp hc_in).2
      have hac_ne : a ≠ c := hac.ne
      have hbc_ne : b ≠ c := fun h => hadj (h ▸ hac)
      by_cases hcb : G.Adj c b
      · exact ⟨@SimpleGraph.Walk.cons _ (G.induce (F : Set V)) ⟨a, ha⟩ ⟨c, hcF⟩ ⟨b, hb⟩ hac
          (@SimpleGraph.Walk.cons _ (G.induce (F : Set V)) ⟨c, hcF⟩ ⟨b, hb⟩ ⟨b, hb⟩ hcb SimpleGraph.Walk.nil)⟩
      · exfalso
        have h3 : ({a, b, c} : Finset V) ⊆ F := fun w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        have hcard3 : ({a, b, c} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, hac_ne]), Finset.card_pair hbc_ne]
        have hFeq : F = {a, b, c} := (Finset.eq_of_subset_of_card_le h3 (by omega)).symm
        have hsub : G.neighborFinset b ∩ F ⊆ ∅ := fun w hw => by
          have hbw := (G.mem_neighborFinset b w).mp (Finset.mem_inter.mp hw).1
          have hwF := (Finset.mem_inter.mp hw).2
          rw [hFeq] at hwF; simp only [Finset.mem_insert, Finset.mem_singleton] at hwF
          rcases hwF with rfl | rfl | rfl
          · exact absurd hbw.symm hadj
          · exact absurd hbw (G.loopless.irrefl _)
          · exact absurd hbw.symm hcb
        have hc := Finset.card_le_card hsub; rw [Finset.card_empty] at hc
        have := hFdeg b hb; omega

private lemma hasHamPath_3_5 {G : SimpleGraph V} [DecidableRel G.Adj]
    {C1 : Finset V} {u : V} (hC1 : C1.card = 8)
    (a0 a1 s : V) (ha0 : a0 ∈ C1) (ha1 : a1 ∈ C1) (hs : s ∈ C1)
    (ha01 : a0 ≠ a1) (ha0s : a0 ≠ s) (ha1s : a1 ≠ s)
    (hua0 : G.Adj u a0) (e01 : G.Adj a0 a1) (e1s : G.Adj a1 s)
    (p : Fin 5 → V) (hpinj : Function.Injective p) (hpmem : ∀ i, p i ∈ C1)
    (hpdisj : ∀ i, p i ≠ a0 ∧ p i ≠ a1 ∧ p i ≠ s)
    (hsp0 : G.Adj s (p 0)) (hpadj : ∀ i : Fin 4, G.Adj (p i.castSucc) (p i.succ)) :
    HasHamPathFromNuCellA G C1 u := by
  let q : Fin 3 → V := ![a0, a1, s]
  have hqinj : Function.Injective q := fun x y hxy => by
    fin_cases x <;> fin_cases y <;> dsimp [q] at hxy
    all_goals first | rfl | exact absurd hxy ‹_› | exact absurd hxy.symm ‹_›
  let g : Fin 8 → V := fun i => if h : i.1 < 3 then q ⟨i.1, h⟩ else p ⟨i.1 - 3, by omega⟩
  have hginj : Function.Injective g := fun i j hij => by
    dsimp [g] at hij
    by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3
    · simp only [dif_pos hi, dif_pos hj] at hij
      have hval := congrArg Fin.val (hqinj hij)
      exact Fin.ext hval
    · simp only [dif_pos hi, dif_neg hj] at hij
      exfalso; have hdis := hpdisj ⟨j.1 - 3, by omega⟩
      have hi' : (⟨i.1, hi⟩ : Fin 3) = 0 ∨ (⟨i.1, hi⟩ : Fin 3) = 1 ∨ (⟨i.1, hi⟩ : Fin 3) = 2 := by omega
      rcases hi' with h0 | h1 | h2 <;> [rw [h0] at hij; rw [h1] at hij; rw [h2] at hij] <;>
        simp [q] at hij <;> tauto
    · simp only [dif_neg hi, dif_pos hj] at hij
      exfalso; have hdis := hpdisj ⟨i.1 - 3, by omega⟩
      have hj' : (⟨j.1, hj⟩ : Fin 3) = 0 ∨ (⟨j.1, hj⟩ : Fin 3) = 1 ∨ (⟨j.1, hj⟩ : Fin 3) = 2 := by omega
      rcases hj' with h0 | h1 | h2 <;> [rw [h0] at hij; rw [h1] at hij; rw [h2] at hij] <;>
        simp [q] at hij <;> tauto
    · simp only [dif_neg hi, dif_neg hj] at hij
      have := congrArg Fin.val (hpinj hij); simp at this; exact Fin.ext (by omega)
  refine hasHamPath_of_fin8 hC1 g hginj ?_ ?_ (by simpa [g, q] using hua0)
  · intro i; dsimp [g]; split_ifs with hi
    · rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h0 | h1 | h2
      · simp [q, h0, ha0]
      · simp [q, h1, ha1]
      · simp [q, h2, hs]
    · exact hpmem _
  · intro i; dsimp [g]
    fin_cases i
    · simpa [q] using e01
    · simpa [q] using e1s
    · simpa [q] using hsp0
    · simpa using hpadj 0
    · simpa using hpadj 1
    · simpa using hpadj 2
    · simpa using hpadj 3

private lemma hasHamPath_4_4 {G : SimpleGraph V} [DecidableRel G.Adj]
    {C1 : Finset V} {u : V} (hC1 : C1.card = 8)
    (q : Fin 4 → V) (hqinj : Function.Injective q) (hqmem : ∀ i, q i ∈ C1)
    (huq0 : G.Adj u (q 0)) (hqadj : ∀ i : Fin 3, G.Adj (q i.castSucc) (q i.succ))
    (p : Fin 4 → V) (hpinj : Function.Injective p) (hpmem : ∀ i, p i ∈ C1)
    (hdisj : ∀ i j : Fin 4, q i ≠ p j)
    (hq3p0 : G.Adj (q 3) (p 0)) (hpadj : ∀ i : Fin 3, G.Adj (p i.castSucc) (p i.succ)) :
    HasHamPathFromNuCellA G C1 u := by
  let g : Fin 8 → V := fun i => if h : i.1 < 4 then q ⟨i.1, h⟩ else p ⟨i.1 - 4, by omega⟩
  have hginj : Function.Injective g := fun i j hij => by
    dsimp [g] at hij
    by_cases hi : i.1 < 4 <;> by_cases hj : j.1 < 4
    · simp only [dif_pos hi, dif_pos hj] at hij
      have hval := congrArg Fin.val (hqinj hij)
      exact Fin.ext hval
    · simp only [dif_pos hi, dif_neg hj] at hij
      exact absurd hij (hdisj _ _)
    · simp only [dif_neg hi, dif_pos hj] at hij
      exact absurd hij.symm (hdisj _ _)
    · simp only [dif_neg hi, dif_neg hj] at hij
      have := congrArg Fin.val (hpinj hij); simp at this; exact Fin.ext (by omega)
  refine hasHamPath_of_fin8 hC1 g hginj ?_ ?_ (by simpa [g] using huq0)
  · intro i; dsimp [g]; split_ifs <;> [exact hqmem _; exact hpmem _]
  · intro i; dsimp [g]
    fin_cases i
    · simpa using hqadj 0
    · simpa using hqadj 1
    · simpa using hqadj 2
    · simpa using hq3p0
    · simpa using hpadj 0
    · simpa using hpadj 1
    · simpa using hpadj 2

private lemma h10k_k1_ordered {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S K0 K1 : Finset V} (hres : ResidHyps G z u C1)
    (hC1 : C1.card = 8) (hSsub : S ⊆ C1) (hS1 : S.card = 1)
    (hK0sub : K0 ⊆ C1 \ S) (hK1sub : K1 ⊆ C1 \ S)
    (hdisj : Disjoint K0 K1) (hunion : K0 ∪ K1 = C1 \ S)
    (hK0closed : ∀ v ∈ K0, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ K0)
    (hK1closed : ∀ v ∈ K1, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ K1)
    (hK0ne : K0.Nonempty) (hK1ne : K1.Nonempty) (hle : K0.card ≤ K1.card)
    (hHP : ¬ HasHamPathFromNuCellA G C1 u) :
    RuleC_loc G u C1 := by
  classical
  have hCS7 : (C1 \ S).card = 7 := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, hC1, hS1]
  have hsum : K0.card + K1.card = 7 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hCS7]
  obtain ⟨hK0ge2, hK0two⟩ := fiber_min_card_ge2_of_k1 hres hSsub hS1 hK0sub hK0closed hK0ne
  obtain ⟨hK1ge2, _⟩ := fiber_min_card_ge2_of_k1 hres hSsub hS1 hK1sub hK1closed hK1ne
  obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp hS1
  have hsS : s ∈ S := hs_eq ▸ Finset.mem_singleton_self s
  have hsC : s ∈ C1 := hSsub hsS
  have hA_le3 : (G.neighborFinset u ∩ C1).card ≤ 3 := by
    rcases hres.2.2.2.2.2.2.2.2.1 with h2 | h3 <;> omega
  have hA_ge2 : 2 ≤ (G.neighborFinset u ∩ C1).card := by
    rcases hres.2.2.2.2.2.2.2.2.1 with h2 | h3 <;> omega
  have hK1_not_empty_diff : ((C1 \ S) \ K0).Nonempty := by
    obtain ⟨y, hy⟩ := hK1ne
    exact ⟨y, Finset.mem_sdiff.mpr ⟨hK1sub hy, Finset.disjoint_right.mp hdisj hy⟩⟩
  have hK0_not_empty_diff : ((C1 \ S) \ K1).Nonempty := by
    obtain ⟨x, hx⟩ := hK0ne
    exact ⟨x, Finset.mem_sdiff.mpr ⟨hK0sub hx, Finset.disjoint_left.mp hdisj hx⟩⟩
  have hk_cases : (K0.card = 2 ∧ K1.card = 5) ∨ (K0.card = 3 ∧ K1.card = 4) := by omega
  rcases hk_cases with ⟨hK02, hK15⟩ | ⟨hK03, hK14⟩
  · -- `(2, 5)` case
    exfalso
    obtain ⟨hK0A, hK0_adj⟩ := hK0two hK02
    obtain ⟨a0, a1, ha01, hK0eq⟩ := Finset.card_eq_two.mp hK02
    have ha0K0 : a0 ∈ K0 := hK0eq ▸ Finset.mem_insert_self a0 _
    have ha1K0 : a1 ∈ K0 := hK0eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a1)
    have ha01_adj : G.Adj a0 a1 := (hK0_adj a0 ha0K0 a1 ha1K0 ha01).1
    have ha1s_adj : G.Adj a1 s := (hK0_adj a1 ha1K0 a0 ha0K0 ha01.symm).2 s hsS
    have hua0 : G.Adj u a0 := (G.mem_neighborFinset u a0).mp (Finset.mem_inter.mp (hK0A ha0K0)).1
    have ha0C : a0 ∈ C1 := (Finset.mem_sdiff.mp (hK0sub ha0K0)).1
    have ha1C : a1 ∈ C1 := (Finset.mem_sdiff.mp (hK0sub ha1K0)).1
    have ha0S : a0 ∉ S := (Finset.mem_sdiff.mp (hK0sub ha0K0)).2
    have ha1S : a1 ∉ S := (Finset.mem_sdiff.mp (hK0sub ha1K0)).2
    have ha0s : a0 ≠ s := fun h => ha0S (h ▸ hsS)
    have ha1s : a1 ≠ s := fun h => ha1S (h ▸ hsS)
    have hAK1_le1 : ((G.neighborFinset u ∩ C1) ∩ K1).card ≤ 1 := by
      have hdisjA : Disjoint K0 ((G.neighborFinset u ∩ C1) ∩ K1) :=
        Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj
      have hunA : K0 ∪ ((G.neighborFinset u ∩ C1) ∩ K1) ⊆ G.neighborFinset u ∩ C1 :=
        Finset.union_subset hK0A Finset.inter_subset_left
      have hc := Finset.card_le_card hunA
      rw [Finset.card_union_of_disjoint hdisjA, hK02] at hc; omega
    have hK1_conn : (G.induce (K1 : Set V)).Connected := by
      by_contra hnc
      have hex : ∃ x0 y0, ∃ (hx0 : x0 ∈ K1) (hy0 : y0 ∈ K1),
          ¬ Nonempty ((G.induce (K1 : Set V)).Walk ⟨x0, hx0⟩ ⟨y0, hy0⟩) := by
        by_contra hall; push Not at hall
        haveI : Nonempty (K1 : Set V) := ⟨⟨hK1ne.choose, hK1ne.choose_spec⟩⟩
        apply hnc; refine ⟨fun ⟨x0, hx0⟩ ⟨y0, hy0⟩ => hall x0 y0 hx0 hy0⟩
      obtain ⟨x0, y0, hx0K1, hy0K1, hno_w⟩ := hex
      let C0 := K1.filter (fun v => ∃ hv : v ∈ K1, Nonempty ((G.induce (K1 : Set V)).Walk ⟨x0, hx0K1⟩ ⟨v, hv⟩))
      let C0' := K1 \ C0
      have hx0C0 : x0 ∈ C0 := Finset.mem_filter.mpr ⟨hx0K1, hx0K1, ⟨SimpleGraph.Walk.nil⟩⟩
      have hy0C0' : y0 ∈ C0' := Finset.mem_sdiff.mpr ⟨hy0K1, fun hy => by
        obtain ⟨_, _, hw⟩ := Finset.mem_filter.mp hy; exact hno_w hw⟩
      have hC0closed : ∀ v ∈ C0, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ C0 := fun v hv w hw hvw => by
        obtain ⟨hvK1, hvK1', ⟨pw⟩⟩ := Finset.mem_filter.mp hv
        have hwK1 : w ∈ K1 := hK1closed v hvK1 w hw hvw
        exact Finset.mem_filter.mpr ⟨hwK1, hwK1, ⟨pw.concat hvw⟩⟩
      have hC0'closed : ∀ v ∈ C0', ∀ w ∈ C1 \ S, G.Adj v w → w ∈ C0' := fun v hv w hw hvw => by
        obtain ⟨hvK1, hvC0⟩ := Finset.mem_sdiff.mp hv
        have hwK1 : w ∈ K1 := hK1closed v hvK1 w hw hvw
        refine Finset.mem_sdiff.mpr ⟨hwK1, fun hwC0 => hvC0 ?_⟩
        obtain ⟨_, _, ⟨pw⟩⟩ := Finset.mem_filter.mp hwC0
        exact Finset.mem_filter.mpr ⟨hvK1, hvK1, ⟨pw.concat hvw.symm⟩⟩
      have hC0_sub : C0 ⊆ C1 \ S := (Finset.filter_subset _ _).trans hK1sub
      have hC0'_sub : C0' ⊆ C1 \ S := Finset.sdiff_subset.trans hK1sub
      obtain ⟨hC0ge2, hC0two⟩ := fiber_min_card_ge2_of_k1 hres hSsub hS1 hC0_sub hC0closed ⟨x0, hx0C0⟩
      obtain ⟨hC0'ge2, hC0'two⟩ := fiber_min_card_ge2_of_k1 hres hSsub hS1 hC0'_sub hC0'closed ⟨y0, hy0C0'⟩
      have hc_sum : C0.card + C0'.card = 5 := by
        have hun : C0 ∪ C0' = K1 := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
        have hdj : Disjoint C0 C0' := Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
        rw [← Finset.card_union_of_disjoint hdj, hun, hK15]
      rcases (by omega : C0.card = 2 ∨ C0'.card = 2) with h2 | h2
      · obtain ⟨hC0A, _⟩ := hC0two h2
        have hsub : C0 ⊆ (G.neighborFinset u ∩ C1) ∩ K1 := Finset.subset_inter hC0A (Finset.filter_subset _ _)
        have := Finset.card_le_card hsub; omega
      · obtain ⟨hC0'A, _⟩ := hC0'two h2
        have hsub : C0' ⊆ (G.neighborFinset u ∩ C1) ∩ K1 := Finset.subset_inter hC0'A Finset.sdiff_subset
        have := Finset.card_le_card hsub; omega
    let B := K1.filter (G.Adj s)
    have hBsub : B ⊆ K1 := Finset.filter_subset _ _
    have hBne : B.Nonempty := by
      obtain ⟨s', hs'S, y, hyK1, hs'y⟩ :=
        isConnectedSet_sub_closed hres.2.2.1 hSsub hK1sub hK1ne hK1closed hK0_not_empty_diff
      rw [hs_eq, Finset.mem_singleton] at hs'S
      exact ⟨y, Finset.mem_filter.mpr ⟨hyK1, hs'S ▸ hs'y⟩⟩
    have hdeg5 : ∀ v ∈ K1, (if v ∈ G.neighborFinset u ∩ C1 then 2 else 3) ≤
        (G.neighborFinset v ∩ K1).card + (if v ∈ B then 1 else 0) := by
      intro v hv
      have hsp := fiber_deg_split hSsub hK1sub hK1closed hv
      have hsubS : G.neighborFinset v ∩ S ⊆ if v ∈ B then {s} else ∅ := fun w hw => by
        have hvw := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
        have hwS := (Finset.mem_inter.mp hw).2
        rw [hs_eq, Finset.mem_singleton] at hwS; subst hwS
        have hvB : v ∈ B := Finset.mem_filter.mpr ⟨hv, hvw.symm⟩
        rw [if_pos hvB]; simp
      have hSc := Finset.card_le_card hsubS
      by_cases hvB : v ∈ B
      · simp only [hvB, ↓reduceIte, Finset.card_singleton] at hSc ⊢
        by_cases hvA : v ∈ G.neighborFinset u ∩ C1
        · have hb := (resid_degC_bounds hres (Finset.mem_sdiff.mp (hK1sub hv)).1).1
          simp only [hvA, ↓reduceIte]; omega
        · have hb := (resid_degC_bounds hres (Finset.mem_sdiff.mp (hK1sub hv)).1).2.2.1 hvA
          simp only [hvA, ↓reduceIte]; omega
      · simp only [hvB, ↓reduceIte, Finset.card_empty] at hSc ⊢
        by_cases hvA : v ∈ G.neighborFinset u ∩ C1
        · have hb := (resid_degC_bounds hres (Finset.mem_sdiff.mp (hK1sub hv)).1).1
          simp only [hvA, ↓reduceIte]; omega
        · have hb := (resid_degC_bounds hres (Finset.mem_sdiff.mp (hK1sub hv)).1).2.2.1 hvA
          simp only [hvA, ↓reduceIte]; omega
    obtain ⟨p, hpinj, hpmem, hp0B, hpadj⟩ :=
      comp5_ham_from_B K1 (G.neighborFinset u ∩ C1) B hK15 hK1_conn hAK1_le1 hBsub hBne hdeg5
    have hsp0 : G.Adj s (p 0) := (Finset.mem_filter.mp hp0B).2
    have hp_not_01 : ∀ i : Fin 5, p i ≠ a0 ∧ p i ≠ a1 ∧ p i ≠ s := fun i => by
      have hpK1 := hpmem i
      refine ⟨fun h => Finset.disjoint_right.mp hdisj hpK1 (h ▸ ha0K0),
              fun h => Finset.disjoint_right.mp hdisj hpK1 (h ▸ ha1K0),
              fun h => (Finset.mem_sdiff.mp (hK1sub hpK1)).2 (h ▸ hsS)⟩
    exact hHP (hasHamPath_3_5 hC1 a0 a1 s ha0C ha1C hsC ha01 ha0s ha1s hua0 ha01_adj ha1s_adj
      p hpinj (fun i => (Finset.mem_sdiff.mp (hK1sub (hpmem i))).1) hp_not_01 hsp0 hpadj)
  · -- `(3, 4)` case
    have hK0_conn : (G.induce (K0 : Set V)).Connected :=
      fiber_connected_of_card_le3 hres hSsub hS1 hK0sub hK0closed hK0ne (by omega)
    have hK1_conn : (G.induce (K1 : Set V)).Connected := by
      by_contra hnc
      have hex : ∃ x0 y0, ∃ (hx0 : x0 ∈ K1) (hy0 : y0 ∈ K1),
          ¬ Nonempty ((G.induce (K1 : Set V)).Walk ⟨x0, hx0⟩ ⟨y0, hy0⟩) := by
        by_contra hall; push Not at hall
        haveI : Nonempty (K1 : Set V) := ⟨⟨hK1ne.choose, hK1ne.choose_spec⟩⟩
        apply hnc; refine ⟨fun ⟨x0, hx0⟩ ⟨y0, hy0⟩ => hall x0 y0 hx0 hy0⟩
      obtain ⟨x0, y0, hx0K1, hy0K1, hno_w⟩ := hex
      let C0 := K1.filter (fun v => ∃ hv : v ∈ K1, Nonempty ((G.induce (K1 : Set V)).Walk ⟨x0, hx0K1⟩ ⟨v, hv⟩))
      let C0' := K1 \ C0
      have hx0C0 : x0 ∈ C0 := Finset.mem_filter.mpr ⟨hx0K1, hx0K1, ⟨SimpleGraph.Walk.nil⟩⟩
      have hy0C0' : y0 ∈ C0' := Finset.mem_sdiff.mpr ⟨hy0K1, fun hy => by
        obtain ⟨_, _, hw⟩ := Finset.mem_filter.mp hy; exact hno_w hw⟩
      have hC0closed : ∀ v ∈ C0, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ C0 := fun v hv w hw hvw => by
        obtain ⟨hvK1, _, ⟨pw⟩⟩ := Finset.mem_filter.mp hv
        have hwK1 : w ∈ K1 := hK1closed v hvK1 w hw hvw
        exact Finset.mem_filter.mpr ⟨hwK1, hwK1, ⟨pw.concat hvw⟩⟩
      have hC0'closed : ∀ v ∈ C0', ∀ w ∈ C1 \ S, G.Adj v w → w ∈ C0' := fun v hv w hw hvw => by
        obtain ⟨hvK1, hvC0⟩ := Finset.mem_sdiff.mp hv
        have hwK1 : w ∈ K1 := hK1closed v hvK1 w hw hvw
        refine Finset.mem_sdiff.mpr ⟨hwK1, fun hwC0 => hvC0 ?_⟩
        obtain ⟨_, _, ⟨pw⟩⟩ := Finset.mem_filter.mp hwC0
        exact Finset.mem_filter.mpr ⟨hvK1, hvK1, ⟨pw.concat hvw.symm⟩⟩
      have hC0_sub : C0 ⊆ C1 \ S := (Finset.filter_subset _ _).trans hK1sub
      have hC0'_sub : C0' ⊆ C1 \ S := Finset.sdiff_subset.trans hK1sub
      obtain ⟨hC0ge2, hC0two⟩ := fiber_min_card_ge2_of_k1 hres hSsub hS1 hC0_sub hC0closed ⟨x0, hx0C0⟩
      obtain ⟨hC0'ge2, hC0'two⟩ := fiber_min_card_ge2_of_k1 hres hSsub hS1 hC0'_sub hC0'closed ⟨y0, hy0C0'⟩
      have hc_sum : C0.card + C0'.card = 4 := by
        have hun : C0 ∪ C0' = K1 := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
        have hdj : Disjoint C0 C0' := Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
        rw [← Finset.card_union_of_disjoint hdj, hun, hK14]
      have hC0_2 : C0.card = 2 := by omega
      have hC0'_2 : C0'.card = 2 := by omega
      obtain ⟨hC0A, _⟩ := hC0two hC0_2
      obtain ⟨hC0'A, _⟩ := hC0'two hC0'_2
      have hun : C0 ∪ C0' ⊆ G.neighborFinset u ∩ C1 := Finset.union_subset hC0A hC0'A
      have hdisj0 : Disjoint C0 C0' := Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
      have hc := Finset.card_le_card hun
      rw [Finset.card_union_of_disjoint hdisj0] at hc; omega
    let B1 := K1.filter (G.Adj s)
    have hB1sub : B1 ⊆ K1 := Finset.filter_subset _ _
    have hB1ne : B1.Nonempty := by
      obtain ⟨s', hs'S, y, hyK1, hs'y⟩ :=
        isConnectedSet_sub_closed hres.2.2.1 hSsub hK1sub hK1ne hK1closed hK0_not_empty_diff
      rw [hs_eq, Finset.mem_singleton] at hs'S
      exact ⟨y, Finset.mem_filter.mpr ⟨hyK1, hs'S ▸ hs'y⟩⟩
    have hdeg4 : ∀ v ∈ K1, (if v ∈ G.neighborFinset u ∩ C1 then 2 else 3) ≤
        (G.neighborFinset v ∩ K1).card + (if v ∈ B1 then 1 else 0) := by
      intro v hv
      have hsp := fiber_deg_split hSsub hK1sub hK1closed hv
      have hsubS : G.neighborFinset v ∩ S ⊆ if v ∈ B1 then {s} else ∅ := fun w hw => by
        have hvw := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
        have hwS := (Finset.mem_inter.mp hw).2
        rw [hs_eq, Finset.mem_singleton] at hwS; subst hwS
        rw [if_pos (Finset.mem_filter.mpr ⟨hv, hvw.symm⟩)]; simp
      have hSc := Finset.card_le_card hsubS
      by_cases hvB : v ∈ B1
      · simp only [hvB, ↓reduceIte, Finset.card_singleton] at hSc ⊢
        by_cases hvA : v ∈ G.neighborFinset u ∩ C1
        · have hb := (resid_degC_bounds hres (Finset.mem_sdiff.mp (hK1sub hv)).1).1
          simp only [hvA, ↓reduceIte]; omega
        · have hb := (resid_degC_bounds hres (Finset.mem_sdiff.mp (hK1sub hv)).1).2.2.1 hvA
          simp only [hvA, ↓reduceIte]; omega
      · simp only [hvB, ↓reduceIte, Finset.card_empty] at hSc ⊢
        by_cases hvA : v ∈ G.neighborFinset u ∩ C1
        · have hb := (resid_degC_bounds hres (Finset.mem_sdiff.mp (hK1sub hv)).1).1
          simp only [hvA, ↓reduceIte]; omega
        · have hb := (resid_degC_bounds hres (Finset.mem_sdiff.mp (hK1sub hv)).1).2.2.1 hvA
          simp only [hvA, ↓reduceIte]; omega
    by_cases hK0A : (K0 ∩ (G.neighborFinset u ∩ C1)).Nonempty
    · exfalso
      obtain ⟨a0, ha0⟩ := hK0A
      obtain ⟨ha0K0, ha0A⟩ := Finset.mem_inter.mp ha0
      have hAK1_le2 : ((G.neighborFinset u ∩ C1) ∩ K1).card ≤ 2 := by
        have hdisjA : Disjoint ({a0} : Finset V) ((G.neighborFinset u ∩ C1) ∩ K1) := by
          rw [Finset.disjoint_singleton_left]
          intro h; exact Finset.disjoint_left.mp hdisj ha0K0 (Finset.mem_inter.mp h).2
        have hunA : insert a0 ((G.neighborFinset u ∩ C1) ∩ K1) ⊆ G.neighborFinset u ∩ C1 :=
          Finset.insert_subset_iff.mpr ⟨ha0A, Finset.inter_subset_left⟩
        have hc := Finset.card_le_card hunA
        rw [Finset.card_insert_of_notMem (Finset.disjoint_singleton_left.mp hdisjA)] at hc; omega
      obtain ⟨p, hpinj, hpmem, hp0B, hpadj⟩ :=
        comp4_ham_from_B K1 (G.neighborFinset u ∩ C1) B1 hK14 hK1_conn hAK1_le2 hB1sub hB1ne hdeg4
      have hsp0 : G.Adj s (p 0) := (Finset.mem_filter.mp hp0B).2
      have hK0e : (K0.erase a0).card = 2 := by rw [Finset.card_erase_of_mem ha0K0, hK03]
      obtain ⟨x1, x2, hx12, hK0e_eq⟩ := Finset.card_eq_two.mp hK0e
      have hx1K0 : x1 ∈ K0 := (Finset.mem_erase.mp (hK0e_eq ▸ Finset.mem_insert_self x1 _)).2
      have hx2K0 : x2 ∈ K0 := (Finset.mem_erase.mp (hK0e_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x2))).2
      have ha0x1_ne : a0 ≠ x1 := (Finset.mem_erase.mp (hK0e_eq ▸ Finset.mem_insert_self x1 _)).1.symm
      have ha0x2_ne : a0 ≠ x2 := (Finset.mem_erase.mp (hK0e_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x2))).1.symm
      have hK0_eq3 : K0 = {a0, x1, x2} := by
        refine (Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_).symm
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        · rw [Finset.card_insert_of_notMem (by simp [ha0x1_ne, ha0x2_ne]), Finset.card_pair hx12, hK03]
      have hK0_deg1 : ∀ v ∈ K0, 1 ≤ (G.neighborFinset v ∩ K0).card := fun v hv => by
        have hd := (resid_degC_bounds hres (Finset.mem_sdiff.mp (hK0sub hv)).1).1
        have hsp := fiber_deg_split hSsub hK0sub hK0closed hv
        have hs1 : (G.neighborFinset v ∩ S).card ≤ 1 :=
          (Finset.card_le_card Finset.inter_subset_right).trans_eq hS1
        omega
      have hsplice3 : ∀ (q0 q1 q2 : V), q0 ∈ K0 → q1 ∈ K0 → q2 ∈ K0 →
          q0 ≠ q1 → q0 ≠ q2 → q1 ≠ q2 →
          G.Adj q0 q1 → G.Adj q1 q2 → G.Adj q2 s → G.Adj u q0 → False := by
        intro q0 q1 q2 hq0 hq1 hq2 h01 h02 h12 e01 e12 e2s huq0
        let q : Fin 4 → V := ![q0, q1, q2, s]
        have hqS : ∀ q' ∈ K0, q' ≠ s := fun q' hq' h => (Finset.mem_sdiff.mp (hK0sub hq')).2 (h ▸ hsS)
        have hqinj : Function.Injective q := fun a b hab => by
          fin_cases a <;> fin_cases b <;> dsimp [q] at hab
          all_goals first
            | rfl
            | exact absurd hab h01 | exact absurd hab.symm h01
            | exact absurd hab h02 | exact absurd hab.symm h02
            | exact absurd hab h12 | exact absurd hab.symm h12
            | exact absurd hab (hqS q0 hq0) | exact absurd hab.symm (hqS q0 hq0)
            | exact absurd hab (hqS q1 hq1) | exact absurd hab.symm (hqS q1 hq1)
            | exact absurd hab (hqS q2 hq2) | exact absurd hab.symm (hqS q2 hq2)
        have hqmem : ∀ i : Fin 4, q i ∈ C1 := fun i => by
          fin_cases i
          · exact (Finset.mem_sdiff.mp (hK0sub hq0)).1
          · exact (Finset.mem_sdiff.mp (hK0sub hq1)).1
          · exact (Finset.mem_sdiff.mp (hK0sub hq2)).1
          · exact hsC
        have hqadj : ∀ i : Fin 3, G.Adj (q i.castSucc) (q i.succ) := fun i => by
          fin_cases i
          · simpa [q] using e01
          · simpa [q] using e12
          · simpa [q] using e2s
        have hdisj_qp : ∀ i j : Fin 4, q i ≠ p j := fun i j => by
          have hpK1 := hpmem j
          fin_cases i <;> dsimp [q]
          · exact fun h => Finset.disjoint_right.mp hdisj hpK1 (h ▸ hq0)
          · exact fun h => Finset.disjoint_right.mp hdisj hpK1 (h ▸ hq1)
          · exact fun h => Finset.disjoint_right.mp hdisj hpK1 (h ▸ hq2)
          · exact fun h => (Finset.mem_sdiff.mp (hK1sub hpK1)).2 (h.symm ▸ hsS)
        exact hHP (hasHamPath_4_4 hC1 q hqinj hqmem (by simpa [q] using huq0) hqadj
          p hpinj (fun j => (Finset.mem_sdiff.mp (hK1sub (hpmem j))).1) hdisj_qp hsp0 hpadj)
      have hua0 : G.Adj u a0 := (G.mem_neighborFinset u a0).mp (Finset.mem_inter.mp ha0A).1
      have ha0_hit : G.Adj a0 x1 ∨ G.Adj a0 x2 := by
        have := hK0_deg1 a0 ha0K0
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset a0 ∩ K0).card)
        have haw := (G.mem_neighborFinset a0 w).mp (Finset.mem_inter.mp hw).1
        have hwK := (Finset.mem_inter.mp hw).2
        rw [hK0_eq3] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
        rcases hwK with rfl | rfl | rfl
        · exact absurd haw (G.loopless.irrefl _)
        · exact Or.inl haw
        · exact Or.inr haw
      by_cases hs1 : G.Adj s x1
      · by_cases h21 : G.Adj x2 x1
        · rcases ha0_hit with ha1 | ha2
          · by_cases ha2 : G.Adj a0 x2
            · exact hsplice3 a0 x2 x1 ha0K0 hx2K0 hx1K0 ha0x2_ne ha0x1_ne hx12.symm ha2 h21 hs1.symm hua0
            · have h12' : G.Adj x1 x2 := h21.symm
              -- Wait: `a0 - x1 - x2` ends at `x2`, need `s ~ x2` or `s ~ x1`! If `¬(a0 ~ x2)`, `x2` only hits `x1`, wait `s ~ x2`!
              by_cases hs2 : G.Adj s x2
              · exact hsplice3 a0 x1 x2 ha0K0 hx1K0 hx2K0 ha0x1_ne ha0x2_ne hx12 ha1 h12' hs2.symm hua0
              · -- `¬(a0 ~ x2)` and `¬(s ~ x2)` -> `degC x2 ≤ 1` (`{x1}`), contradicting `2 ≤ degC x2`!
                have hsub : G.neighborFinset x2 ∩ C1 ⊆ {x1} := fun w hw => by
                  have hxw := (G.mem_neighborFinset x2 w).mp (Finset.mem_inter.mp hw).1
                  have hwC := (Finset.mem_inter.mp hw).2
                  by_cases hwS : w ∈ S
                  · rw [hs_eq, Finset.mem_singleton] at hwS; subst hwS; exact absurd hxw.symm hs2
                  · have hwK0 := hK0closed x2 hx2K0 w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) hxw
                    rw [hK0_eq3] at hwK0; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK0
                    rcases hwK0 with rfl | rfl | rfl
                    · exact absurd hxw.symm ha2
                    · simp
                    · exact absurd hxw (G.loopless.irrefl _)
                have hc := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton x1)
                have hd := (resid_degC_bounds hres (Finset.mem_sdiff.mp (hK0sub hx2K0)).1).1
                rw [degC] at hd; omega
          · exact hsplice3 a0 x2 x1 ha0K0 hx2K0 hx1K0 ha0x2_ne ha0x1_ne hx12.symm ha2 h21 hs1.symm hua0
        · -- `¬ G.Adj x2 x1` -> `x2` must hit `a0`, and `x1` must hit `a0`!
          have hx2_hit : G.Adj x2 a0 := by
            have := hK0_deg1 x2 hx2K0
            obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset x2 ∩ K0).card)
            have hxw := (G.mem_neighborFinset x2 w).mp (Finset.mem_inter.mp hw).1
            have hwK := (Finset.mem_inter.mp hw).2
            rw [hK0_eq3] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
            rcases hwK with rfl | rfl | rfl
            · exact hxw
            · exact absurd hxw h21
            · exact absurd hxw (G.loopless.irrefl _)
          have hx1_hit : G.Adj x1 a0 := by
            have := hK0_deg1 x1 hx1K0
            obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset x1 ∩ K0).card)
            have hxw := (G.mem_neighborFinset x1 w).mp (Finset.mem_inter.mp hw).1
            have hwK := (Finset.mem_inter.mp hw).2
            rw [hK0_eq3] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
            rcases hwK with rfl | rfl | rfl
            · exact hxw
            · exact absurd hxw (G.loopless.irrefl _)
            · exact absurd hxw.symm h21
          by_cases hs2 : G.Adj s x2
          · have hx2A : x2 ∈ G.neighborFinset u ∩ C1 := by
              by_contra hnA
              have hd := (resid_degC_bounds hres (Finset.mem_sdiff.mp (hK0sub hx2K0)).1).2.2.1 hnA
              have hsp := fiber_deg_split hSsub hK0sub hK0closed hx2K0
              have hs_le : (G.neighborFinset x2 ∩ S).card ≤ 1 :=
                (Finset.card_le_card Finset.inter_subset_right).trans_eq hS1
              have hK0_sub : G.neighborFinset x2 ∩ K0 ⊆ {a0} := fun w hw => by
                have hxw := (G.mem_neighborFinset x2 w).mp (Finset.mem_inter.mp hw).1
                have hwK := (Finset.mem_inter.mp hw).2
                rw [hK0_eq3] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                rcases hwK with rfl | rfl | rfl
                · simp
                · exact absurd hxw h21
                · exact absurd hxw (G.loopless.irrefl _)
              have hc := (Finset.card_le_card hK0_sub).trans_eq (Finset.card_singleton a0)
              omega
            exact hsplice3 x2 a0 x1 hx2K0 ha0K0 hx1K0 ha0x2_ne.symm hx12.symm ha0x1_ne hx2_hit hx1_hit.symm hs1.symm
              ((G.mem_neighborFinset u x2).mp (Finset.mem_inter.mp hx2A).1)
          · have hsub : G.neighborFinset x2 ∩ C1 ⊆ {a0} := fun w hw => by
              have hxw := (G.mem_neighborFinset x2 w).mp (Finset.mem_inter.mp hw).1
              have hwC := (Finset.mem_inter.mp hw).2
              by_cases hwS : w ∈ S
              · rw [hs_eq, Finset.mem_singleton] at hwS; subst hwS; exact absurd hxw.symm hs2
              · have hwK0 := hK0closed x2 hx2K0 w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) hxw
                rw [hK0_eq3] at hwK0; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK0
                rcases hwK0 with rfl | rfl | rfl
                · simp
                · exact absurd hxw h21
                · exact absurd hxw (G.loopless.irrefl _)
            have hc := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton a0)
            have hd := (resid_degC_bounds hres (Finset.mem_sdiff.mp (hK0sub hx2K0)).1).1
            rw [degC] at hd; omega
      · by_cases hs2 : G.Adj s x2
        · by_cases h12 : G.Adj x1 x2
          · rcases ha0_hit with ha1 | ha2
            · exact hsplice3 a0 x1 x2 ha0K0 hx1K0 hx2K0 ha0x1_ne ha0x2_ne hx12 ha1 h12 hs2.symm hua0
            · by_cases ha1 : G.Adj a0 x1
              · exact hsplice3 a0 x1 x2 ha0K0 hx1K0 hx2K0 ha0x1_ne ha0x2_ne hx12 ha1 h12 hs2.symm hua0
              · have hsub : G.neighborFinset x1 ∩ C1 ⊆ {x2} := fun w hw => by
                  have hxw := (G.mem_neighborFinset x1 w).mp (Finset.mem_inter.mp hw).1
                  have hwC := (Finset.mem_inter.mp hw).2
                  by_cases hwS : w ∈ S
                  · rw [hs_eq, Finset.mem_singleton] at hwS; subst hwS; exact absurd hxw.symm hs1
                  · have hwK0 := hK0closed x1 hx1K0 w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) hxw
                    rw [hK0_eq3] at hwK0; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK0
                    rcases hwK0 with rfl | rfl | rfl
                    · exact absurd hxw.symm ha1
                    · exact absurd hxw (G.loopless.irrefl _)
                    · simp
                have hc := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton x2)
                have hd := (resid_degC_bounds hres (Finset.mem_sdiff.mp (hK0sub hx1K0)).1).1
                rw [degC] at hd; omega
          · have hx1_hit : G.Adj x1 a0 := by
              have := hK0_deg1 x1 hx1K0
              obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset x1 ∩ K0).card)
              have hxw := (G.mem_neighborFinset x1 w).mp (Finset.mem_inter.mp hw).1
              have hwK := (Finset.mem_inter.mp hw).2
              rw [hK0_eq3] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
              rcases hwK with rfl | rfl | rfl
              · exact hxw
              · exact absurd hxw (G.loopless.irrefl _)
              · exact absurd hxw h12
            have hx2_hit : G.Adj x2 a0 := by
              have := hK0_deg1 x2 hx2K0
              obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset x2 ∩ K0).card)
              have hxw := (G.mem_neighborFinset x2 w).mp (Finset.mem_inter.mp hw).1
              have hwK := (Finset.mem_inter.mp hw).2
              rw [hK0_eq3] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
              rcases hwK with rfl | rfl | rfl
              · exact hxw
              · exact absurd hxw.symm h12
              · exact absurd hxw (G.loopless.irrefl _)
            have hx1A : x1 ∈ G.neighborFinset u ∩ C1 := by
              by_contra hnA
              have hd := (resid_degC_bounds hres (Finset.mem_sdiff.mp (hK0sub hx1K0)).1).2.2.1 hnA
              have hsp := fiber_deg_split hSsub hK0sub hK0closed hx1K0
              have hs_le : (G.neighborFinset x1 ∩ S).card ≤ 1 :=
                (Finset.card_le_card Finset.inter_subset_right).trans_eq hS1
              have hK0_sub : G.neighborFinset x1 ∩ K0 ⊆ {a0} := fun w hw => by
                have hxw := (G.mem_neighborFinset x1 w).mp (Finset.mem_inter.mp hw).1
                have hwK := (Finset.mem_inter.mp hw).2
                rw [hK0_eq3] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                rcases hwK with rfl | rfl | rfl
                · simp
                · exact absurd hxw (G.loopless.irrefl _)
                · exact absurd hxw h12
              have hc := (Finset.card_le_card hK0_sub).trans_eq (Finset.card_singleton a0)
              omega
            exact hsplice3 x1 a0 x2 hx1K0 ha0K0 hx2K0 ha0x1_ne.symm hx12 ha0x2_ne hx1_hit hx2_hit.symm hs2.symm
              ((G.mem_neighborFinset u x1).mp (Finset.mem_inter.mp hx1A).1)
        · -- `¬ G.Adj s x1 ∧ ¬ G.Adj s x2` -> `x1, x2 ∈ A`, `x1 ~ x2`, `a0 ~ s`, start at `x1`!
          have hs_a0 : G.Adj s a0 := by
            obtain ⟨s', hs'S, y, hyK0, hs'y⟩ :=
              isConnectedSet_sub_closed hres.2.2.1 hSsub hK0sub hK0ne hK0closed hK1_not_empty_diff
            rw [hs_eq, Finset.mem_singleton] at hs'S; subst hs'S
            rw [hK0_eq3] at hyK0; simp only [Finset.mem_insert, Finset.mem_singleton] at hyK0
            rcases hyK0 with rfl | rfl | rfl
            · exact hs'y
            · exact absurd hs'y hs1
            · exact absurd hs'y hs2
          have hx1A : x1 ∈ G.neighborFinset u ∩ C1 := by
            by_contra hnA
            have hd := (resid_degC_bounds hres (Finset.mem_sdiff.mp (hK0sub hx1K0)).1).2.2.1 hnA
            have hsp := fiber_deg_split hSsub hK0sub hK0closed hx1K0
            have hS0 : G.neighborFinset x1 ∩ S = ∅ := Finset.eq_empty_of_forall_notMem fun w hw => by
              have hwS := (Finset.mem_inter.mp hw).2
              rw [hs_eq, Finset.mem_singleton] at hwS; subst hwS
              exact hs1 ((G.mem_neighborFinset x1 w).mp (Finset.mem_inter.mp hw).1).symm
            have hK0_le : (G.neighborFinset x1 ∩ K0).card ≤ 2 := by
              have hsub : G.neighborFinset x1 ∩ K0 ⊆ K0.erase x1 := fun w hw =>
                Finset.mem_erase.mpr ⟨((G.mem_neighborFinset x1 w).mp (Finset.mem_inter.mp hw).1).ne.symm, (Finset.mem_inter.mp hw).2⟩
              have hc := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hx1K0, hK03] at hc; exact hc
            rw [hS0, Finset.card_empty] at hsp; omega
          have hx1_eq2 : G.neighborFinset x1 ∩ K0 = {a0, x2} := by
            have hsub : G.neighborFinset x1 ∩ K0 ⊆ {a0, x2} := fun w hw => by
              have hxw := (G.mem_neighborFinset x1 w).mp (Finset.mem_inter.mp hw).1
              have hwK := (Finset.mem_inter.mp hw).2
              rw [hK0_eq3] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
              rcases hwK with rfl | rfl | rfl
              · simp
              · exact absurd hxw (G.loopless.irrefl _)
              · simp
            have hd := (resid_degC_bounds hres (Finset.mem_sdiff.mp (hK0sub hx1K0)).1).1
            have hsp := fiber_deg_split hSsub hK0sub hK0closed hx1K0
            have hS0 : (G.neighborFinset x1 ∩ S).card = 0 := Finset.card_eq_zero.mpr
              (Finset.eq_empty_of_forall_notMem fun w hw => by
                have hwS := (Finset.mem_inter.mp hw).2
                rw [hs_eq, Finset.mem_singleton] at hwS; subst hwS
                exact hs1 ((G.mem_neighborFinset x1 w).mp (Finset.mem_inter.mp hw).1).symm)
            exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair ha0x2_ne]; omega)
          have h12 : G.Adj x1 x2 :=
            (G.mem_neighborFinset x1 x2).mp (Finset.mem_inter.mp (hx1_eq2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x2))).1
          have h2a0 : G.Adj x2 a0 := by
            have hsub : G.neighborFinset x2 ∩ K0 ⊆ {a0, x1} := fun w hw => by
              have hxw := (G.mem_neighborFinset x2 w).mp (Finset.mem_inter.mp hw).1
              have hwK := (Finset.mem_inter.mp hw).2
              rw [hK0_eq3] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
              rcases hwK with rfl | rfl | rfl
              · simp
              · simp
              · exact absurd hxw (G.loopless.irrefl _)
            have hd := (resid_degC_bounds hres (Finset.mem_sdiff.mp (hK0sub hx2K0)).1).1
            have hsp := fiber_deg_split hSsub hK0sub hK0closed hx2K0
            have hS0 : (G.neighborFinset x2 ∩ S).card = 0 := Finset.card_eq_zero.mpr
              (Finset.eq_empty_of_forall_notMem fun w hw => by
                have hwS := (Finset.mem_inter.mp hw).2
                rw [hs_eq, Finset.mem_singleton] at hwS; subst hwS
                exact hs2 ((G.mem_neighborFinset x2 w).mp (Finset.mem_inter.mp hw).1).symm)
            have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair ha0x1_ne]; omega)
            exact (G.mem_neighborFinset x2 a0).mp (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self a0 _)).1
          exact hsplice3 x1 x2 a0 hx1K0 hx2K0 ha0K0 hx12 ha0x1_ne.symm ha0x2_ne.symm h12 h2a0 hs_a0.symm
            ((G.mem_neighborFinset u x1).mp (Finset.mem_inter.mp hx1A).1)
    · -- `K0 ∩ A = ∅`: every `x ∈ K0` has `deg_{K0} = 2` and `G.Adj s x`!
      rw [Finset.not_nonempty_iff_eq_empty] at hK0A
      have hK0_notA : ∀ x ∈ K0, x ∉ G.neighborFinset u ∩ C1 := fun x hx hxA =>
        Finset.notMem_empty x (hK0A ▸ Finset.mem_inter.mpr ⟨hx, hxA⟩)
      have hK0_univ_s : ∀ x ∈ K0, G.Adj s x := fun x hx => by
        have hd := (resid_degC_bounds hres (Finset.mem_sdiff.mp (hK0sub hx)).1).2.2.1 (hK0_notA x hx)
        have hsp := fiber_deg_split hSsub hK0sub hK0closed hx
        have hK0_le : (G.neighborFinset x ∩ K0).card ≤ 2 := by
          have hsub : G.neighborFinset x ∩ K0 ⊆ K0.erase x := fun w hw =>
            Finset.mem_erase.mpr ⟨((G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hw).1).ne.symm, (Finset.mem_inter.mp hw).2⟩
          have hc := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hx, hK03] at hc; exact hc
        have hS_le : (G.neighborFinset x ∩ S).card ≤ 1 :=
          (Finset.card_le_card Finset.inter_subset_right).trans_eq hS1
        have hS1' : (G.neighborFinset x ∩ S).card = 1 := by omega
        have hSeq : G.neighborFinset x ∩ S = S :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact ((G.mem_neighborFinset x s).mp (Finset.mem_inter.mp (hSeq ▸ hsS)).1).symm
      have hK0_cliq : ∀ x ∈ K0, ∀ y ∈ K0, x ≠ y → G.Adj x y := fun x hx y hy hxy => by
        have hd := (resid_degC_bounds hres (Finset.mem_sdiff.mp (hK0sub hx)).1).2.2.1 (hK0_notA x hx)
        have hsp := fiber_deg_split hSsub hK0sub hK0closed hx
        have hS_le : (G.neighborFinset x ∩ S).card ≤ 1 :=
          (Finset.card_le_card Finset.inter_subset_right).trans_eq hS1
        have hK0_eq : G.neighborFinset x ∩ K0 = K0.erase x := by
          refine Finset.eq_of_subset_of_card_le (fun w hw =>
            Finset.mem_erase.mpr ⟨((G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hw).1).ne.symm, (Finset.mem_inter.mp hw).2⟩)
            (by rw [Finset.card_erase_of_mem hx, hK03]; omega)
        exact (G.mem_neighborFinset x y).mp (Finset.mem_inter.mp (hK0_eq ▸ Finset.mem_erase.mpr ⟨hxy.symm, hy⟩)).1
      have hK1A_ne : (K1 ∩ (G.neighborFinset u ∩ C1)).Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hsub : G.neighborFinset u ∩ C1 ⊆ S := fun v hv => by
          have hvC := (Finset.mem_inter.mp hv).2
          by_contra hvS
          have hvCS : v ∈ C1 \ S := Finset.mem_sdiff.mpr ⟨hvC, hvS⟩
          rw [← hunion] at hvCS
          rcases Finset.mem_union.mp hvCS with hvK0 | hvK1
          · exact hK0_notA v hvK0 hv
          · exact Finset.notMem_empty v (hemp ▸ Finset.mem_inter.mpr ⟨hvK1, hv⟩)
        have hc := Finset.card_le_card hsub; omega
      by_cases hAw_s : ∃ w ∈ K1, w ∈ G.neighborFinset u ∩ C1 ∧ G.Adj s w
      · obtain ⟨w, hwK1, hwA, hsw⟩ := hAw_s
        have hwC := (Finset.mem_sdiff.mp (hK1sub hwK1)).1
        have huw := (G.mem_neighborFinset u w).mp (Finset.mem_inter.mp hwA).1
        refine ruleC_loc_of_miss_le1 hC1 hwC hsC huw hsw.symm u (fun v hvC _ => ?_)
        by_cases hvA : v ∈ G.neighborFinset u ∩ C1
        · exact Or.inl hvA
        · by_cases hvS : v ∈ S
          · rw [hs_eq, Finset.mem_singleton] at hvS; subst hvS; exact Or.inr (Or.inl hsw.symm)
          · have hvCS : v ∈ C1 \ S := Finset.mem_sdiff.mpr ⟨hvC, hvS⟩
            rw [← hunion] at hvCS
            rcases Finset.mem_union.mp hvCS with hvK0 | hvK1
            · exact Or.inr (Or.inr (hK0_univ_s v hvK0))
            · by_cases hvw : v = w
              · subst hvw; exact Or.inr (Or.inr hsw)
              · by_cases hsv : G.Adj s v
                · exact Or.inr (Or.inr hsv)
                · by_cases hwv : G.Adj w v
                  · exact Or.inr (Or.inl hwv)
                  · exfalso
                    have hd := (resid_degC_bounds hres hvC).2.2.1 hvA
                    have hsp := fiber_deg_split hSsub hK1sub hK1closed hvK1
                    have hS0 : (G.neighborFinset v ∩ S).card = 0 := Finset.card_eq_zero.mpr
                      (Finset.eq_empty_of_forall_notMem fun x hx => by
                        have hxS := (Finset.mem_inter.mp hx).2
                        rw [hs_eq, Finset.mem_singleton] at hxS; subst hxS
                        exact hsv ((G.mem_neighborFinset v x).mp (Finset.mem_inter.mp hx).1).symm)
                    have hsub : G.neighborFinset v ∩ K1 ⊆ (K1.erase v).erase w := fun x hx => by
                      have hvx := (G.mem_neighborFinset v x).mp (Finset.mem_inter.mp hx).1
                      have hxK := (Finset.mem_inter.mp hx).2
                      exact Finset.mem_erase.mpr ⟨fun h => hwv (h ▸ hvx).symm,
                        Finset.mem_erase.mpr ⟨hvx.ne.symm, hxK⟩⟩
                    have hc := Finset.card_le_card hsub
                    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun h => hvw h.symm, hwK1⟩),
                        Finset.card_erase_of_mem hvK1, hK14] at hc
                    omega
      · push Not at hAw_s
        exfalso
        obtain ⟨k0, hk0⟩ := hK0ne
        have hK0e : (K0.erase k0).card = 2 := by rw [Finset.card_erase_of_mem hk0, hK03]
        obtain ⟨k1, k2, hk12, hK0e_eq⟩ := Finset.card_eq_two.mp hK0e
        have hk1K0 : k1 ∈ K0 := (Finset.mem_erase.mp (hK0e_eq ▸ Finset.mem_insert_self k1 _)).2
        have hk2K0 : k2 ∈ K0 := (Finset.mem_erase.mp (hK0e_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k2))).2
        have hk01 : k0 ≠ k1 := (Finset.mem_erase.mp (hK0e_eq ▸ Finset.mem_insert_self k1 _)).1.symm
        have hk02 : k0 ≠ k2 := (Finset.mem_erase.mp (hK0e_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k2))).1.symm
        have hk0s : k0 ≠ s := fun h => (Finset.mem_sdiff.mp (hK0sub hk0)).2 (h ▸ hsS)
        have hk1s : k1 ≠ s := fun h => (Finset.mem_sdiff.mp (hK0sub hk1K0)).2 (h ▸ hsS)
        have hk2s : k2 ≠ s := fun h => (Finset.mem_sdiff.mp (hK0sub hk2K0)).2 (h ▸ hsS)
        have hsplice4 : ∀ (p0 p1 p2 p3 : V), p0 ∈ K1 → p1 ∈ K1 → p2 ∈ K1 → p3 ∈ K1 →
            p0 ≠ p1 → p0 ≠ p2 → p0 ≠ p3 → p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
            G.Adj p0 p1 → G.Adj p1 p2 → G.Adj p2 p3 → G.Adj p3 s →
            p0 ∈ G.neighborFinset u ∩ C1 → False := by
          intro p0 p1 p2 p3 hp0 hp1 hp2 hp3 h01 h02 h03 h12 h13 h23 e01 e12 e23 e3s hp0A
          let pp : Fin 4 → V := ![p0, p1, p2, p3]
          let qq : Fin 4 → V := ![s, k0, k1, k2]
          have hpp_inj : Function.Injective pp := fun i j hij => by
            fin_cases i <;> fin_cases j <;> dsimp [pp] at hij
            all_goals first | rfl | exact absurd hij ‹_› | exact absurd hij.symm ‹_›
          have hqq_inj : Function.Injective qq := fun i j hij => by
            fin_cases i <;> fin_cases j <;> dsimp [qq] at hij
            all_goals first | rfl | exact absurd hij ‹_› | exact absurd hij.symm ‹_›
          have hp_not_K0S : ∀ p ∈ K1, p ∉ K0 ∧ p ≠ s := fun p hp =>
            ⟨fun h => Finset.disjoint_right.mp hdisj hp h,
             fun h => (Finset.mem_sdiff.mp (hK1sub hp)).2 (h ▸ hsS)⟩
          have hdisj_pq : ∀ i j : Fin 4, pp i ≠ qq j := fun i j => by
            have hpi_K1 : pp i ∈ K1 := by fin_cases i <;> dsimp [pp] <;> assumption
            fin_cases j <;> dsimp [qq]
            · exact (hp_not_K0S _ hpi_K1).2
            · exact fun h => (hp_not_K0S _ hpi_K1).1 (h ▸ hk0)
            · exact fun h => (hp_not_K0S _ hpi_K1).1 (h ▸ hk1K0)
            · exact fun h => (hp_not_K0S _ hpi_K1).1 (h ▸ hk2K0)
          exact hHP (hasHamPath_4_4 hC1 pp hpp_inj
            (fun i => by fin_cases i <;> dsimp [pp] <;> exact (Finset.mem_sdiff.mp (hK1sub ‹_›)).1)
            (by simpa [pp] using (G.mem_neighborFinset u p0).mp (Finset.mem_inter.mp hp0A).1)
            (fun i => by fin_cases i <;> dsimp [pp] <;> assumption)
            qq hqq_inj
            (fun j => by fin_cases j <;> [exact hsC; exact (Finset.mem_sdiff.mp (hK0sub hk0)).1;
              exact (Finset.mem_sdiff.mp (hK0sub hk1K0)).1; exact (Finset.mem_sdiff.mp (hK0sub hk2K0)).1])
            hdisj_pq (by simpa [pp, qq] using e3s)
            (fun j => by fin_cases j <;> [simpa [qq] using hK0_univ_s k0 hk0;
              simpa [qq] using hK0_cliq k0 hk0 k1 hk1K0 hk01;
              simpa [qq] using hK0_cliq k1 hk1K0 k2 hk2K0 hk12]))
        obtain ⟨w, hw_in⟩ := hK1A_ne
        obtain ⟨hwK1, hwA⟩ := Finset.mem_inter.mp hw_in
        obtain ⟨y, hyB1⟩ := hB1ne
        have hyK1 : y ∈ K1 := (Finset.mem_filter.mp hyB1).1
        have hsy : G.Adj s y := (Finset.mem_filter.mp hyB1).2
        have hsw_no : ¬ G.Adj s w := hAw_s w hwK1 hwA
        have hwy : w ≠ y := fun h => hsw_no (h ▸ hsy)
        have hrem2 : ((K1.erase w).erase y).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwy.symm, hyK1⟩),
              Finset.card_erase_of_mem hwK1, hK14]
        obtain ⟨a, b, hab, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
        have ha_er : a ∈ (K1.erase w).erase y := by rw [hrem_eq]; simp
        have hb_er : b ∈ (K1.erase w).erase y := by rw [hrem_eq]; simp
        have haK1 : a ∈ K1 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha_er).2).2
        have hbK1 : b ∈ K1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb_er).2).2
        have hwa : w ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp ha_er).2).1.symm
        have hwb : w ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hb_er).2).1.symm
        have hya : y ≠ a := (Finset.mem_erase.mp ha_er).1.symm
        have hyb : y ≠ b := (Finset.mem_erase.mp hb_er).1.symm
        have hK1_eq4 : K1 = {w, y, a, b} := by
          refine (Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_).symm
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in hz
            rcases hz with rfl | rfl | rfl | rfl <;> assumption
          · rw [card4_of_distinct hwy hwa hwb hya hyb hab, hK14]
        have hdeg_ge2 : ∀ v ∈ K1, v ∉ B1 → 2 ≤ (G.neighborFinset v ∩ K1).card := fun v hv hvB => by
          have hd := hdeg4 v hv; rw [if_neg hvB] at hd
          by_cases hvA : v ∈ G.neighborFinset u ∩ C1 <;> [rw [if_pos hvA] at hd; rw [if_neg hvA] at hd] <;> omega
        have hyA_no : y ∉ G.neighborFinset u ∩ C1 := fun hyA => hAw_s y hyK1 hyA hsy
        have hy_deg2 : 2 ≤ (G.neighborFinset y ∩ K1).card := by
          have hd := hdeg4 y hyK1; rw [if_neg hyA_no, if_pos hyB1] at hd; omega
        have hw_deg2 : 2 ≤ (G.neighborFinset w ∩ K1).card := hdeg_ge2 w hwK1 (fun h => hsw_no (Finset.mem_filter.mp h).2)
        have hnoA_s_deg : ∀ v ∈ K1, v ∉ G.neighborFinset u ∩ C1 → v ∉ B1 → 3 ≤ (G.neighborFinset v ∩ K1).card :=
          fun v hv hvA hvB => by have hd := hdeg4 v hv; rw [if_neg hvA, if_neg hvB] at hd; omega
        by_cases hab_adj : G.Adj a b
        · have hy_hit : G.Adj y a ∨ G.Adj y b := by
            by_contra hno; push Not at hno
            have hsub : G.neighborFinset y ∩ K1 ⊆ {w} := fun z hz => by
              have hyz := (G.mem_neighborFinset y z).mp (Finset.mem_inter.mp hz).1
              have hzK := (Finset.mem_inter.mp hz).2
              rw [hK1_eq4] at hzK; simp only [Finset.mem_insert, Finset.mem_singleton] at hzK
              rcases hzK with rfl | rfl | rfl | rfl
              · simp
              · exact absurd hyz (G.loopless.irrefl _)
              · exact absurd hyz hno.1
              · exact absurd hyz hno.2
            have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton w); omega
          have hw_hit : G.Adj w a ∨ G.Adj w b := by
            by_contra hno; push Not at hno
            have hsub : G.neighborFinset w ∩ K1 ⊆ {y} := fun z hz => by
              have hwz := (G.mem_neighborFinset w z).mp (Finset.mem_inter.mp hz).1
              have hzK := (Finset.mem_inter.mp hz).2
              rw [hK1_eq4] at hzK; simp only [Finset.mem_insert, Finset.mem_singleton] at hzK
              rcases hzK with rfl | rfl | rfl | rfl
              · exact absurd hwz (G.loopless.irrefl _)
              · simp
              · exact absurd hwz hno.1
              · exact absurd hwz hno.2
            have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton y); omega
          rcases hw_hit with hwa_adj | hwb_adj <;> rcases hy_hit with hya_adj | hyb_adj
          · by_cases hby : G.Adj b y
            · exact hsplice4 w a b y hwK1 haK1 hbK1 hyK1 hwa hwb hwy hab hya.symm hyb.symm hwa_adj hab_adj hby hsy.symm hwA
            · by_cases hwb_adj : G.Adj w b
              · exact hsplice4 w b a y hwK1 hbK1 haK1 hyK1 hwb hwa hwy hab.symm hyb.symm hya.symm hwb_adj hab_adj.symm hya_adj.symm hsy.symm hwA
              · have hbB : b ∈ B1 := by
                  by_contra hbB
                  have hb_sub : G.neighborFinset b ∩ K1 ⊆ {a} := fun z hz => by
                    have hbz := (G.mem_neighborFinset b z).mp (Finset.mem_inter.mp hz).1
                    have hzK := (Finset.mem_inter.mp hz).2
                    rw [hK1_eq4] at hzK; simp only [Finset.mem_insert, Finset.mem_singleton] at hzK
                    rcases hzK with rfl | rfl | rfl | rfl
                    · exact absurd hbz.symm hwb_adj
                    · exact absurd hbz hby
                    · simp
                    · exact absurd hbz (G.loopless.irrefl _)
                  have := (Finset.card_le_card hb_sub).trans_eq (Finset.card_singleton a)
                  have := hdeg_ge2 b hbK1 hbB; omega
                have hbA_no : b ∉ G.neighborFinset u ∩ C1 := fun hbA => hAw_s b hbK1 hbA (Finset.mem_filter.mp hbB).2
                have hb_deg2 : 2 ≤ (G.neighborFinset b ∩ K1).card := by
                  have hd := hdeg4 b hbK1; rw [if_neg hbA_no, if_pos hbB] at hd; omega
                have hb_sub : G.neighborFinset b ∩ K1 ⊆ {a} := fun z hz => by
                  have hbz := (G.mem_neighborFinset b z).mp (Finset.mem_inter.mp hz).1
                  have hzK := (Finset.mem_inter.mp hz).2
                  rw [hK1_eq4] at hzK; simp only [Finset.mem_insert, Finset.mem_singleton] at hzK
                  rcases hzK with rfl | rfl | rfl | rfl
                  · exact absurd hbz.symm hwb_adj
                  · exact absurd hbz hby
                  · simp
                  · exact absurd hbz (G.loopless.irrefl _)
                have := (Finset.card_le_card hb_sub).trans_eq (Finset.card_singleton a); omega
          · exact hsplice4 w a b y hwK1 haK1 hbK1 hyK1 hwa hwb hwy hab hya.symm hyb.symm hwa_adj hab_adj hyb_adj.symm hsy.symm hwA
          · exact hsplice4 w b a y hwK1 hbK1 haK1 hyK1 hwb hwa hwy hab.symm hyb.symm hya.symm hwb_adj hab_adj.symm hya_adj.symm hsy.symm hwA
          · by_cases hay : G.Adj a y
            · exact hsplice4 w b a y hwK1 hbK1 haK1 hyK1 hwb hwa hwy hab.symm hyb.symm hya.symm hwb_adj hab_adj.symm hay hsy.symm hwA
            · by_cases hwa_adj : G.Adj w a
              · exact hsplice4 w a b y hwK1 haK1 hbK1 hyK1 hwa hwb hwy hab hya.symm hyb.symm hwa_adj hab_adj hyb_adj.symm hsy.symm hwA
              · have haB : a ∈ B1 := by
                  by_contra haB
                  have ha_sub : G.neighborFinset a ∩ K1 ⊆ {b} := fun z hz => by
                    have haz := (G.mem_neighborFinset a z).mp (Finset.mem_inter.mp hz).1
                    have hzK := (Finset.mem_inter.mp hz).2
                    rw [hK1_eq4] at hzK; simp only [Finset.mem_insert, Finset.mem_singleton] at hzK
                    rcases hzK with rfl | rfl | rfl | rfl
                    · exact absurd haz.symm hwa_adj
                    · exact absurd haz hay
                    · exact absurd haz (G.loopless.irrefl _)
                    · simp
                  have := (Finset.card_le_card ha_sub).trans_eq (Finset.card_singleton b)
                  have := hdeg_ge2 a haK1 haB; omega
                have haA_no : a ∉ G.neighborFinset u ∩ C1 := fun haA => hAw_s a haK1 haA (Finset.mem_filter.mp haB).2
                have ha_deg2 : 2 ≤ (G.neighborFinset a ∩ K1).card := by
                  have hd := hdeg4 a haK1; rw [if_neg haA_no, if_pos haB] at hd; omega
                have ha_sub : G.neighborFinset a ∩ K1 ⊆ {b} := fun z hz => by
                  have haz := (G.mem_neighborFinset a z).mp (Finset.mem_inter.mp hz).1
                  have hzK := (Finset.mem_inter.mp hz).2
                  rw [hK1_eq4] at hzK; simp only [Finset.mem_insert, Finset.mem_singleton] at hzK
                  rcases hzK with rfl | rfl | rfl | rfl
                  · exact absurd haz.symm hwa_adj
                  · exact absurd haz hay
                  · exact absurd haz (G.loopless.irrefl _)
                  · simp
                have := (Finset.card_le_card ha_sub).trans_eq (Finset.card_singleton b); omega
        · -- `¬ G.Adj a b`: `a, b` each only have `{w, y}` in `K1`, so `deg_{K1}(a), deg_{K1}(b) ≤ 2`!
          have ha_sub2 : G.neighborFinset a ∩ K1 ⊆ {w, y} := fun z hz => by
            have haz := (G.mem_neighborFinset a z).mp (Finset.mem_inter.mp hz).1
            have hzK := (Finset.mem_inter.mp hz).2
            rw [hK1_eq4] at hzK; simp only [Finset.mem_insert, Finset.mem_singleton] at hzK
            rcases hzK with rfl | rfl | rfl | rfl
            · simp
            · simp
            · exact absurd haz (G.loopless.irrefl _)
            · exact absurd haz hab_adj
          have hb_sub2 : G.neighborFinset b ∩ K1 ⊆ {w, y} := fun z hz => by
            have hbz := (G.mem_neighborFinset b z).mp (Finset.mem_inter.mp hz).1
            have hzK := (Finset.mem_inter.mp hz).2
            rw [hK1_eq4] at hzK; simp only [Finset.mem_insert, Finset.mem_singleton] at hzK
            rcases hzK with rfl | rfl | rfl | rfl
            · simp
            · simp
            · exact absurd hbz.symm hab_adj
            · exact absurd hbz (G.loopless.irrefl _)
          have ha_le2 : (G.neighborFinset a ∩ K1).card ≤ 2 :=
            (Finset.card_le_card ha_sub2).trans (by rw [Finset.card_pair hwy])
          have hb_le2 : (G.neighborFinset b ∩ K1).card ≤ 2 :=
            (Finset.card_le_card hb_sub2).trans (by rw [Finset.card_pair hwy])
          have ha_in_AB : a ∈ G.neighborFinset u ∩ C1 ∨ a ∈ B1 := by
            by_contra hno; push Not at hno; have := hnoA_s_deg a haK1 hno.1 hno.2; omega
          have hb_in_AB : b ∈ G.neighborFinset u ∩ C1 ∨ b ∈ B1 := by
            by_contra hno; push Not at hno; have := hnoA_s_deg b hbK1 hno.1 hno.2; omega
          have hdeg_a2 : (G.neighborFinset a ∩ K1).card = 2 ∨ a ∈ B1 := by
            by_cases haB : a ∈ B1
            · exact Or.inr haB
            · left; have := hdeg_ge2 a haK1 haB; omega
          have hdeg_b2 : (G.neighborFinset b ∩ K1).card = 2 ∨ b ∈ B1 := by
            by_cases hbB : b ∈ B1
            · exact Or.inr hbB
            · left; have := hdeg_ge2 b hbK1 hbB; omega
          have ha_both : G.Adj a w ∧ G.Adj a y ∨ a ∈ B1 := by
            rcases hdeg_a2 with ha2 | haB
            · left
              have haeq : G.neighborFinset a ∩ K1 = {w, y} :=
                Finset.eq_of_subset_of_card_le ha_sub2 (by rw [Finset.card_pair hwy]; omega)
              exact ⟨(G.mem_neighborFinset a w).mp (Finset.mem_inter.mp (haeq ▸ Finset.mem_insert_self w _)).1,
                     (G.mem_neighborFinset a y).mp (Finset.mem_inter.mp (haeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).1⟩
            · exact Or.inr haB
          have hb_both : G.Adj b w ∧ G.Adj b y ∨ b ∈ B1 := by
            rcases hdeg_b2 with hb2 | hbB
            · left
              have hbeq : G.neighborFinset b ∩ K1 = {w, y} :=
                Finset.eq_of_subset_of_card_le hb_sub2 (by rw [Finset.card_pair hwy]; omega)
              exact ⟨(G.mem_neighborFinset b w).mp (Finset.mem_inter.mp (hbeq ▸ Finset.mem_insert_self w _)).1,
                     (G.mem_neighborFinset b y).mp (Finset.mem_inter.mp (hbeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).1⟩
            · exact Or.inr hbB
          rcases ha_both with ⟨haw, hay⟩ | haB
          · rcases hb_both with ⟨hbw, hby⟩ | hbB
            · rcases ha_in_AB with haA | haB
              · exact hsplice4 a w b y haK1 hwK1 hbK1 hyK1 hwa.symm hab hya.symm hwb hwy hyb.symm haw hbw.symm hby hsy.symm haA
              · rcases hb_in_AB with hbA | hbB
                · exact hsplice4 b w a y hbK1 hwK1 haK1 hyK1 hwb.symm hab.symm hyb.symm hwa hwy hya.symm hbw haw.symm hay hsy.symm hbA
                · exact hsplice4 w a y b hwK1 haK1 hyK1 hbK1 hwa hwy hwb hya.symm hab hyb haw.symm hay hby.symm (Finset.mem_filter.mp hbB).2.symm hwA
            · have hsb : G.Adj s b := (Finset.mem_filter.mp hbB).2
              have hbA_no : b ∉ G.neighborFinset u ∩ C1 := fun hbA => hAw_s b hbK1 hbA hsb
              have hb2 : 2 ≤ (G.neighborFinset b ∩ K1).card := by
                have hd := hdeg4 b hbK1; rw [if_neg hbA_no, if_pos hbB] at hd; omega
              have hb_eq : G.neighborFinset b ∩ K1 = {w, y} :=
                Finset.eq_of_subset_of_card_le hb_sub2 (by rw [Finset.card_pair hwy]; omega)
              have hby : G.Adj b y :=
                (G.mem_neighborFinset b y).mp (Finset.mem_inter.mp (hb_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).1
              exact hsplice4 w a y b hwK1 haK1 hyK1 hbK1 hwa hwy hwb hya.symm hab hyb haw.symm hay hby.symm hsb.symm hwA
          · have hsa : G.Adj s a := (Finset.mem_filter.mp haB).2
            have haA_no : a ∉ G.neighborFinset u ∩ C1 := fun haA => hAw_s a haK1 haA hsa
            have ha2 : 2 ≤ (G.neighborFinset a ∩ K1).card := by
              have hd := hdeg4 a haK1; rw [if_neg haA_no, if_pos haB] at hd; omega
            have ha_eq : G.neighborFinset a ∩ K1 = {w, y} :=
              Finset.eq_of_subset_of_card_le ha_sub2 (by rw [Finset.card_pair hwy]; omega)
            have haw : G.Adj a w :=
              (G.mem_neighborFinset a w).mp (Finset.mem_inter.mp (ha_eq ▸ Finset.mem_insert_self w _)).1
            have hay : G.Adj a y :=
              (G.mem_neighborFinset a y).mp (Finset.mem_inter.mp (ha_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).1
            rcases hb_both with ⟨hbw, hby⟩ | hbB
            · exact hsplice4 w b y a hwK1 hbK1 hyK1 haK1 hwb hwy hwa hyb.symm hab.symm hya hbw.symm hby hay.symm hsa.symm hwA
            · have hsb : G.Adj s b := (Finset.mem_filter.mp hbB).2
              have hbA_no : b ∉ G.neighborFinset u ∩ C1 := fun hbA => hAw_s b hbK1 hbA hsb
              have hb2 : 2 ≤ (G.neighborFinset b ∩ K1).card := by
                have hd := hdeg4 b hbK1; rw [if_neg hbA_no, if_pos hbB] at hd; omega
              have hb_eq : G.neighborFinset b ∩ K1 = {w, y} :=
                Finset.eq_of_subset_of_card_le hb_sub2 (by rw [Finset.card_pair hwy]; omega)
              have hby : G.Adj b y :=
                (G.mem_neighborFinset b y).mp (Finset.mem_inter.mp (hb_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).1
              exact hsplice4 w a y b hwK1 haK1 hyK1 hbK1 hwa hwy hwb hya.symm hab hyb haw.symm hay hby.symm hsb.symm hwA

private lemma h10k_k1 {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S : Finset V} (hres : ResidHyps G z u C1)
    (hC1 : C1.card = 8) (hSsub : S ⊆ C1) (hS1 : S.card = 1)
    (f : {v : V // v ∈ C1 \ S} → Fin 2)
    (hf : Function.Surjective f)
    (hno : ∀ a b : {v : V // v ∈ C1 \ S}, G.Adj a.1 b.1 → f a = f b)
    (hHP : ¬ HasHamPathFromNuCellA G C1 u) :
    RuleC_loc G u C1 := by
  let F0 := h10CutFiber C1 S f 0
  let F1 := h10CutFiber C1 S f 1
  have hF0sub : F0 ⊆ C1 \ S := h10CutFiber_subset
  have hF1sub : F1 ⊆ C1 \ S := h10CutFiber_subset
  have hdisj : Disjoint F0 F1 := h10CutFiber_disjoint (by decide)
  have hunion : F0 ∪ F1 = C1 \ S := by
    ext v; simp only [Finset.mem_union, F0, F1, mem_h10CutFiber]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have : f ⟨v, h⟩ = 0 ∨ f ⟨v, h⟩ = 1 := by omega
      rcases this with heq | heq <;> [exact Or.inl ⟨h, heq⟩; exact Or.inr ⟨h, heq⟩]
  have hF0cl : ∀ v ∈ F0, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ F0 := fun v hv w hw hvw => by
    obtain ⟨hv', hfv⟩ := mem_h10CutFiber.mp hv
    exact mem_h10CutFiber.mpr ⟨hw, (hno ⟨v, hv'⟩ ⟨w, hw⟩ hvw).symm.trans hfv⟩
  have hF1cl : ∀ v ∈ F1, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ F1 := fun v hv w hw hvw => by
    obtain ⟨hv', hfv⟩ := mem_h10CutFiber.mp hv
    exact mem_h10CutFiber.mpr ⟨hw, (hno ⟨v, hv'⟩ ⟨w, hw⟩ hvw).symm.trans hfv⟩
  have hF0ne : F0.Nonempty := h10CutFiber_nonempty_of_surj hf 0
  have hF1ne : F1.Nonempty := h10CutFiber_nonempty_of_surj hf 1
  by_cases hle : F0.card ≤ F1.card
  · exact h10k_k1_ordered hres hC1 hSsub hS1 hF0sub hF1sub hdisj hunion hF0cl hF1cl hF0ne hF1ne hle hHP
  · exact h10k_k1_ordered hres hC1 hSsub hS1 hF1sub hF0sub hdisj.symm (Finset.union_comm F0 F1 ▸ hunion)
      hF1cl hF0cl hF1ne hF0ne (by omega) hHP

/-! ## Section 5 — `k = 2` Case (`|S| = 2`, `(1, 1, 4)`, `(1, 2, 3)`, and `(2, 2, 2)`) -/

private lemma singleton_fiber_in_A_and_S {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S F : Finset V} (hres : ResidHyps G z u C1)
    (hSsub : S ⊆ C1) (hS2 : S.card = 2) (hFsub : F ⊆ C1 \ S)
    (hFclosed : ∀ v ∈ F, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ F)
    {v : V} (hFeq : F = {v}) :
    v ∈ G.neighborFinset u ∩ C1 ∧ ∀ s ∈ S, G.Adj v s := by
  have hvF : v ∈ F := hFeq ▸ Finset.mem_singleton_self v
  have hvCS := hFsub hvF
  have hvC := (Finset.mem_sdiff.mp hvCS).1
  have hsp := fiber_deg_split hSsub hFsub hFclosed hvF
  have hF0 : G.neighborFinset v ∩ F = ∅ := Finset.eq_empty_of_forall_notMem fun w hw => by
    have hvw := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
    have hwF := (Finset.mem_inter.mp hw).2
    rw [hFeq, Finset.mem_singleton] at hwF
    exact hvw.ne hwF.symm
  rw [hF0, Finset.card_empty, zero_add] at hsp
  have hS_le : (G.neighborFinset v ∩ S).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq hS2
  have hvA : v ∈ G.neighborFinset u ∩ C1 := by
    by_contra hnA
    have hd := (resid_degC_bounds hres hvC).2.2.1 hnA
    omega
  have hd := (resid_degC_bounds hres hvC).1
  have hSeq : G.neighborFinset v ∩ S = S :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  refine ⟨hvA, fun s hs => ?_⟩
  exact (G.mem_neighborFinset v s).mp (Finset.mem_inter.mp (hSeq ▸ hs)).1

private lemma h10k_k2_114 {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S K0 K1 K2 : Finset V} (hres : ResidHyps G z u C1)
    (hC1 : C1.card = 8) (hSsub : S ⊆ C1) (hS2 : S.card = 2)
    (hK0sub : K0 ⊆ C1 \ S) (hK1sub : K1 ⊆ C1 \ S) (hK2sub : K2 ⊆ C1 \ S)
    (h01 : Disjoint K0 K1) (h02 : Disjoint K0 K2) (h12 : Disjoint K1 K2)
    (hunion : K0 ∪ K1 ∪ K2 = C1 \ S)
    (hK0cl : ∀ v ∈ K0, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ K0)
    (hK1cl : ∀ v ∈ K1, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ K1)
    (hK2cl : ∀ v ∈ K2, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ K2)
    (hK01 : K0.card = 1) (hK11 : K1.card = 1) (hK24 : K2.card = 4)
    (hHP : ¬ HasHamPathFromNuCellA G C1 u) :
    RuleC_loc G u C1 := by
  classical
  obtain ⟨v0, hK0eq⟩ := Finset.card_eq_one.mp hK01
  obtain ⟨v1, hK1eq⟩ := Finset.card_eq_one.mp hK11
  obtain ⟨s0, s1, hs01, hSeq⟩ := Finset.card_eq_two.mp hS2
  have hs0S : s0 ∈ S := hSeq ▸ Finset.mem_insert_self s0 _
  have hs1S : s1 ∈ S := hSeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s1)
  have hs0C : s0 ∈ C1 := hSsub hs0S
  have hs1C : s1 ∈ C1 := hSsub hs1S
  obtain ⟨hv0A, hv0S⟩ := singleton_fiber_in_A_and_S hres hSsub hS2 hK0sub hK0cl hK0eq
  obtain ⟨hv1A, hv1S⟩ := singleton_fiber_in_A_and_S hres hSsub hS2 hK1sub hK1cl hK1eq
  have hv0K0 : v0 ∈ K0 := hK0eq ▸ Finset.mem_singleton_self v0
  have hv1K1 : v1 ∈ K1 := hK1eq ▸ Finset.mem_singleton_self v1
  have hv0C : v0 ∈ C1 := (Finset.mem_sdiff.mp (hK0sub hv0K0)).1
  have hv1C : v1 ∈ C1 := (Finset.mem_sdiff.mp (hK1sub hv1K1)).1
  have hv01_ne : v0 ≠ v1 := fun h => Finset.disjoint_left.mp h01 hv0K0 (h ▸ hv1K1)
  have hv0s0 : v0 ≠ s0 := fun h => (Finset.mem_sdiff.mp (hK0sub hv0K0)).2 (h ▸ hs0S)
  have hv0s1 : v0 ≠ s1 := fun h => (Finset.mem_sdiff.mp (hK0sub hv0K0)).2 (h ▸ hs1S)
  have hv1s0 : v1 ≠ s0 := fun h => (Finset.mem_sdiff.mp (hK1sub hv1K1)).2 (h ▸ hs0S)
  have hv1s1 : v1 ≠ s1 := fun h => (Finset.mem_sdiff.mp (hK1sub hv1K1)).2 (h ▸ hs1S)
  have huv0 : G.Adj u v0 := (G.mem_neighborFinset u v0).mp (Finset.mem_inter.mp hv0A).1
  have hA_le3 : (G.neighborFinset u ∩ C1).card ≤ 3 := by
    rcases hres.2.2.2.2.2.2.2.2.1 with h2 | h3 <;> omega
  have hAK2_le1 : ((G.neighborFinset u ∩ C1) ∩ K2).card ≤ 1 := by
    have hdisjA : Disjoint ({v0, v1} : Finset V) ((G.neighborFinset u ∩ C1) ∩ K2) := by
      rw [Finset.disjoint_left]; intro x hx hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.disjoint_left.mp h02 hv0K0 (Finset.mem_inter.mp hx2).2
      · exact Finset.disjoint_left.mp h12 hv1K1 (Finset.mem_inter.mp hx2).2
    have hunA : ({v0, v1} : Finset V) ∪ ((G.neighborFinset u ∩ C1) ∩ K2) ⊆ G.neighborFinset u ∩ C1 := by
      refine Finset.union_subset (fun x hx => ?_) Finset.inter_subset_left
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hv0A
      · rw [Finset.mem_singleton.mp hx']; exact hv1A
    have hc := Finset.card_le_card hunA
    rw [Finset.card_union_of_disjoint hdisjA, Finset.card_pair hv01_ne] at hc; omega
  by_cases hK2conn : (G.induce (K2 : Set V)).Connected
  · by_cases hstar : ∃ c ∈ K2, ∀ v ∈ K2, v ≠ c → (G.neighborFinset v ∩ K2).card = 1
    · obtain ⟨c, hcK2, hstar_deg⟩ := hstar
      refine ruleC_loc_of_miss_le1 hC1 hv0C hs0C huv0 (hv0S s0 hs0S) c (fun v hvC hvc => ?_)
      by_cases hvA : v ∈ G.neighborFinset u ∩ C1
      · exact Or.inl hvA
      · by_cases hvS : v ∈ S
        · rw [hSeq] at hvS; simp only [Finset.mem_insert, Finset.mem_singleton] at hvS
          rcases hvS with rfl | rfl <;> exact Or.inr (Or.inl (hv0S _ (by assumption)))
        · have hvCS : v ∈ C1 \ S := Finset.mem_sdiff.mpr ⟨hvC, hvS⟩
          rw [← hunion] at hvCS
          rcases Finset.mem_union.mp hvCS with hv01 | hvK2
          · rcases Finset.mem_union.mp hv01 with hvK0 | hvK1
            · rw [hK0eq, Finset.mem_singleton] at hvK0; subst hvK0; exact Or.inl hv0A
            · rw [hK1eq, Finset.mem_singleton] at hvK1; subst hvK1; exact Or.inl hv1A
          · have hd := (resid_degC_bounds hres hvC).2.2.1 hvA
            have hsp := fiber_deg_split hSsub hK2sub hK2cl hvK2
            have h1 := hstar_deg v hvK2 hvc
            have hS_le : (G.neighborFinset v ∩ S).card ≤ 2 :=
              (Finset.card_le_card Finset.inter_subset_right).trans_eq hS2
            have hSeq' : G.neighborFinset v ∩ S = S :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
            exact Or.inr (Or.inr ((G.mem_neighborFinset v s0).mp (Finset.mem_inter.mp (hSeq' ▸ hs0S)).1).symm)
    · exfalso
      let B := K2.filter (fun v => G.Adj s0 v ∨ G.Adj s1 v)
      have hBsub : B ⊆ K2 := Finset.filter_subset _ _
      have hBne : B.Nonempty := by
        have hK2ne : K2.Nonempty := Finset.card_pos.mp (by omega)
        have hdiff : ((C1 \ S) \ K2).Nonempty := ⟨v0, Finset.mem_sdiff.mpr ⟨hK0sub hv0K0, Finset.disjoint_left.mp h02 hv0K0⟩⟩
        obtain ⟨s, hsS, y, hyK2, hsy⟩ := isConnectedSet_sub_closed hres.2.2.1 hSsub hK2sub hK2ne hK2cl hdiff
        rw [hSeq] at hsS; simp only [Finset.mem_insert, Finset.mem_singleton] at hsS
        refine ⟨y, Finset.mem_filter.mpr ⟨hyK2, ?_⟩⟩
        rcases hsS with rfl | rfl <;> [exact Or.inl hsy; exact Or.inr hsy]
      have hB1 : ∀ v ∈ K2, v ∉ B → 2 ≤ (G.neighborFinset v ∩ K2).card := fun v hv hvB => by
        have hsp := fiber_deg_split hSsub hK2sub hK2cl hv
        have hS0 : (G.neighborFinset v ∩ S).card = 0 := Finset.card_eq_zero.mpr
          (Finset.eq_empty_of_forall_notMem fun x hx => by
            have hvx := (G.mem_neighborFinset v x).mp (Finset.mem_inter.mp hx).1
            have hxS := (Finset.mem_inter.mp hx).2
            rw [hSeq] at hxS; simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
            apply hvB; refine Finset.mem_filter.mpr ⟨hv, ?_⟩
            rcases hxS with rfl | rfl <;> [exact Or.inl hvx.symm; exact Or.inr hvx.symm])
        have hb := (resid_degC_bounds hres (Finset.mem_sdiff.mp (hK2sub hv)).1).1
        omega
      obtain ⟨p, hpinj, hpmem, hp0B, hpadj⟩ :=
        comp4_ham_from_B_gen K2 B hK24 hK2conn hBsub hBne hB1 (fun c hc h => hstar ⟨c, hc, h⟩)
      have hp_hit : G.Adj s0 (p 0) ∨ G.Adj s1 (p 0) := (Finset.mem_filter.mp hp0B).2
      have hdisj_qp : ∀ q : Fin 4 → V, (∀ i, q i ∈ ({v0, v1, s0, s1} : Finset V)) →
          ∀ i j : Fin 4, q i ≠ p j := fun q hq i j => by
        have hpK2 := hpmem j
        have hqi := hq i
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqi
        rcases hqi with rfl | rfl | rfl | rfl
        · exact fun h => Finset.disjoint_left.mp h02 hv0K0 (h ▸ hpK2)
        · exact fun h => Finset.disjoint_left.mp h12 hv1K1 (h ▸ hpK2)
        · exact fun h => (Finset.mem_sdiff.mp (hK2sub hpK2)).2 (h ▸ hs0S)
        · exact fun h => (Finset.mem_sdiff.mp (hK2sub hpK2)).2 (h ▸ hs1S)
      rcases hp_hit with hs0p | hs1p
      · let q : Fin 4 → V := ![v0, s1, v1, s0]
        have hqinj : Function.Injective q := fun a b hab => by
          fin_cases a <;> fin_cases b <;> dsimp [q] at hab
          all_goals first | rfl | exact absurd hab ‹_› | exact absurd hab.symm ‹_›
        refine hHP (hasHamPath_4_4 hC1 q hqinj
          (fun i => by fin_cases i <;> dsimp [q] <;> assumption)
          (by simpa [q] using huv0)
          (fun i => by fin_cases i <;> dsimp [q]; exact hv0S s1 hs1S; exact (hv1S s1 hs1S).symm; exact hv1S s0 hs0S)
          p hpinj (fun j => (Finset.mem_sdiff.mp (hK2sub (hpmem j))).1)
          (hdisj_qp q (fun i => by fin_cases i <;> simp [q]))
          (by simpa [q] using hs0p) hpadj)
      · let q : Fin 4 → V := ![v0, s0, v1, s1]
        have hqinj : Function.Injective q := fun a b hab => by
          fin_cases a <;> fin_cases b <;> dsimp [q] at hab
          all_goals first | rfl | exact absurd hab ‹_› | exact absurd hab.symm ‹_›
        refine hHP (hasHamPath_4_4 hC1 q hqinj
          (fun i => by fin_cases i <;> dsimp [q] <;> assumption)
          (by simpa [q] using huv0)
          (fun i => by fin_cases i <;> dsimp [q]; exact hv0S s0 hs0S; exact (hv1S s0 hs0S).symm; exact hv1S s1 hs1S)
          p hpinj (fun j => (Finset.mem_sdiff.mp (hK2sub (hpmem j))).1)
          (hdisj_qp q (fun i => by fin_cases i <;> simp [q]))
          (by simpa [q] using hs1p) hpadj)
  · -- `K2` disconnected: splits into `(1, 3)` or `(2, 2)`!
    have hex : ∃ x0 y0, ∃ (hx0 : x0 ∈ K2) (hy0 : y0 ∈ K2),
        ¬ Nonempty ((G.induce (K2 : Set V)).Walk ⟨x0, hx0⟩ ⟨y0, hy0⟩) := by
      by_contra hall; push Not at hall
      have hK2ne : K2.Nonempty := Finset.card_pos.mp (by omega)
      haveI : Nonempty (K2 : Set V) := ⟨⟨hK2ne.choose, hK2ne.choose_spec⟩⟩
      exact hK2conn ⟨fun ⟨x0, hx0⟩ ⟨y0, hy0⟩ => hall x0 y0 hx0 hy0⟩
    obtain ⟨x0, y0, hx0K2, hy0K2, hno_w⟩ := hex
    let C0 := K2.filter (fun v => ∃ hv : v ∈ K2, Nonempty ((G.induce (K2 : Set V)).Walk ⟨x0, hx0K2⟩ ⟨v, hv⟩))
    let C0' := K2 \ C0
    have hx0C0 : x0 ∈ C0 := Finset.mem_filter.mpr ⟨hx0K2, hx0K2, ⟨SimpleGraph.Walk.nil⟩⟩
    have hy0C0' : y0 ∈ C0' := Finset.mem_sdiff.mpr ⟨hy0K2, fun hy => by
      obtain ⟨_, _, hw⟩ := Finset.mem_filter.mp hy; exact hno_w hw⟩
    have hC0sub : C0 ⊆ C1 \ S := (Finset.filter_subset _ _).trans hK2sub
    have hC0'sub : C0' ⊆ C1 \ S := Finset.sdiff_subset.trans hK2sub
    have hC0cl : ∀ v ∈ C0, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ C0 := fun v hv w hw hvw => by
      obtain ⟨hvK2, _, ⟨pw⟩⟩ := Finset.mem_filter.mp hv
      have hwK2 := hK2cl v hvK2 w hw hvw
      exact Finset.mem_filter.mpr ⟨hwK2, hwK2, ⟨pw.concat hvw⟩⟩
    have hC0'cl : ∀ v ∈ C0', ∀ w ∈ C1 \ S, G.Adj v w → w ∈ C0' := fun v hv w hw hvw => by
      obtain ⟨hvK2, hvC0⟩ := Finset.mem_sdiff.mp hv
      have hwK2 := hK2cl v hvK2 w hw hvw
      refine Finset.mem_sdiff.mpr ⟨hwK2, fun hwC0 => hvC0 ?_⟩
      obtain ⟨_, _, ⟨pw⟩⟩ := Finset.mem_filter.mp hwC0
      exact Finset.mem_filter.mpr ⟨hvK2, hvK2, ⟨pw.concat hvw.symm⟩⟩
    have hC0_union : C0 ∪ C0' = K2 := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hC0disj : Disjoint C0 C0' := Finset.disjoint_left.mpr fun _ _ h2 => (Finset.mem_sdiff.mp h2).2 ‹_›
    have hc_sum : C0.card + C0'.card = 4 := by
      rw [← Finset.card_union_of_disjoint hC0disj, hC0_union, hK24]
    have hC0pos : 1 ≤ C0.card := Finset.card_pos.mpr ⟨x0, hx0C0⟩
    have hC0'pos : 1 ≤ C0'.card := Finset.card_pos.mpr ⟨y0, hy0C0'⟩
    have hsplit_13_22 : ∀ (P1 P2 : Finset V), P1 ⊆ K2 → P2 ⊆ K2 → Disjoint P1 P2 →
        P1 ∪ P2 = K2 → P1.card ≤ P2.card →
        (∀ v ∈ P1, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ P1) →
        (∀ v ∈ P2, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ P2) →
        1 ≤ P1.card → RuleC_loc G u C1 := by
      intro P1 P2 hP1sub hP2sub hPd hPun hPle hP1cl hP2cl hP1pos
      have hPsum : P1.card + P2.card = 4 := by
        rw [← Finset.card_union_of_disjoint hPd, hPun, hK24]
      rcases (by omega : P1.card = 1 ∧ P2.card = 3 ∨ P1.card = 2 ∧ P2.card = 2) with ⟨hP11, hP23⟩ | ⟨hP12, hP22⟩
      · obtain ⟨x, hP1eq⟩ := Finset.card_eq_one.mp hP11
        obtain ⟨hxA, _⟩ := singleton_fiber_in_A_and_S hres hSsub hS2 (hP1sub.trans hK2sub) hP1cl hP1eq
        have hxP1 : x ∈ P1 := hP1eq ▸ Finset.mem_singleton_self x
        have hxK2 : x ∈ K2 := hP1sub hxP1
        have hP2_notA : ∀ y ∈ P2, y ∉ G.neighborFinset u ∩ C1 := fun y hy hyA => by
          have h3sub : ({v0, v1, x, y} : Finset V) ⊆ G.neighborFinset u ∩ C1 := fun w hw => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl | rfl <;> assumption
          have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hPd hxP1 (h ▸ hy)
          have hv0x : v0 ≠ x := fun h => Finset.disjoint_left.mp h02 hv0K0 (h ▸ hxK2)
          have hv1x : v1 ≠ x := fun h => Finset.disjoint_left.mp h12 hv1K1 (h ▸ hxK2)
          have hv0y : v0 ≠ y := fun h => Finset.disjoint_left.mp h02 hv0K0 (h ▸ hP2sub hy)
          have hv1y : v1 ≠ y := fun h => Finset.disjoint_left.mp h12 hv1K1 (h ▸ hP2sub hy)
          have h4 := card4_of_distinct hv01_ne hv0x hv0y hv1x hv1y hxy
          have := Finset.card_le_card h3sub; omega
        have hP2_S : ∀ y ∈ P2, 1 ≤ (G.neighborFinset y ∩ S).card := fun y hy => by
          have hd := (resid_degC_bounds hres (Finset.mem_sdiff.mp (hK2sub (hP2sub hy))).1).2.2.1 (hP2_notA y hy)
          have hsp := fiber_deg_split hSsub (hP2sub.trans hK2sub) hP2cl hy
          have hsub : G.neighborFinset y ∩ P2 ⊆ P2.erase y := fun w hw =>
            Finset.mem_erase.mpr ⟨((G.mem_neighborFinset y w).mp (Finset.mem_inter.mp hw).1).ne.symm, (Finset.mem_inter.mp hw).2⟩
          have hc := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hy, hP23] at hc; omega
        have hP2_hit_sum : (P2.filter (G.Adj s0)).card + (P2.filter (G.Adj s1)).card ≥ 3 := by
          have hsum3 : 3 ≤ ∑ y ∈ P2, (G.neighborFinset y ∩ S).card := by
            have := Finset.sum_le_sum (fun y hy => hP2_S y hy)
            rw [Finset.sum_const, hP23] at this; simpa using this
          have hsplit_sum : ∑ y ∈ P2, (G.neighborFinset y ∩ S).card =
              (P2.filter (G.Adj s0)).card + (P2.filter (G.Adj s1)).card := by
            have hpt : ∀ y ∈ P2, (G.neighborFinset y ∩ S).card =
                (if G.Adj s0 y then 1 else 0) + (if G.Adj s1 y then 1 else 0) := fun y _ => by
              have hS_eq : G.neighborFinset y ∩ S = (if G.Adj s0 y then {s0} else ∅) ∪ (if G.Adj s1 y then {s1} else ∅) := by
                ext w; simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_union]
                rw [hSeq]; simp only [Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨hyw, rfl | rfl⟩
                  · left; rw [if_pos hyw.symm]; simp
                  · right; rw [if_pos hyw.symm]; simp
                · rintro (h | h) <;> split_ifs at h with h1
                  · rw [Finset.mem_singleton.mp h]; exact ⟨h1.symm, Or.inl rfl⟩
                  · simp at h
                  · rw [Finset.mem_singleton.mp h]; exact ⟨h1.symm, Or.inr rfl⟩
                  · simp at h
              have hdisj_s : Disjoint (if G.Adj s0 y then ({s0} : Finset V) else ∅) (if G.Adj s1 y then {s1} else ∅) := by
                split_ifs <;> simp [hs01]
              rw [hS_eq, Finset.card_union_of_disjoint hdisj_s]
              split_ifs <;> simp
            rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
            have hsum_f : ∀ s : V, ∑ y ∈ P2, (if G.Adj s y then 1 else 0) = (P2.filter (G.Adj s)).card := fun s => by
              rw [Finset.card_filter]
            rw [hsum_f s0, hsum_f s1]
          omega
        have hex_s : ∃ s ∈ S, 2 ≤ (P2.filter (G.Adj s)).card := by
          by_cases h0 : 2 ≤ (P2.filter (G.Adj s0)).card
          · exact ⟨s0, hs0S, h0⟩
          · exact ⟨s1, hs1S, by omega⟩
        obtain ⟨s, hsS, hs_ge2⟩ := hex_s
        have hmiss_le1 : (P2 \ P2.filter (G.Adj s)).card ≤ 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _), hP23]; omega
        let bad := if h : (P2 \ P2.filter (G.Adj s)).Nonempty then h.choose else u
        refine ruleC_loc_of_miss_le1 hC1 hv0C (hSsub hsS) huv0 (hv0S s hsS) bad (fun v hvC hvbad => ?_)
        by_cases hvA : v ∈ G.neighborFinset u ∩ C1
        · exact Or.inl hvA
        · by_cases hvS : v ∈ S
          · rw [hSeq] at hvS; simp only [Finset.mem_insert, Finset.mem_singleton] at hvS
            rcases hvS with rfl | rfl <;> exact Or.inr (Or.inl (hv0S _ (by assumption)))
          · have hvCS : v ∈ C1 \ S := Finset.mem_sdiff.mpr ⟨hvC, hvS⟩
            rw [← hunion] at hvCS
            rcases Finset.mem_union.mp hvCS with hv01 | hvK2
            · rcases Finset.mem_union.mp hv01 with hvK0 | hvK1
              · rw [hK0eq, Finset.mem_singleton] at hvK0; subst hvK0; exact Or.inl hv0A
              · rw [hK1eq, Finset.mem_singleton] at hvK1; subst hvK1; exact Or.inl hv1A
            · rw [← hPun] at hvK2
              rcases Finset.mem_union.mp hvK2 with hvP1 | hvP2
              · rw [hP1eq, Finset.mem_singleton] at hvP1; subst hvP1; exact Or.inl hxA
              · by_cases hsv : G.Adj s v
                · exact Or.inr (Or.inr hsv)
                · exfalso
                  have hv_rem : v ∈ P2 \ P2.filter (G.Adj s) :=
                    Finset.mem_sdiff.mpr ⟨hvP2, fun h => hsv (Finset.mem_filter.mp h).2⟩
                  have hne : (P2 \ P2.filter (G.Adj s)).Nonempty := ⟨v, hv_rem⟩
                  have hbad_eq : bad = hne.choose := dif_pos hne
                  have h1 : (P2 \ P2.filter (G.Adj s)).card = 1 := by
                    have := Finset.card_pos.mpr hne; omega
                  obtain ⟨w0, hw0_eq⟩ := Finset.card_eq_one.mp h1
                  have hv_w0 : v = w0 := Finset.mem_singleton.mp (hw0_eq ▸ hv_rem)
                  have hc_w0 : hne.choose = w0 := Finset.mem_singleton.mp (hw0_eq ▸ hne.choose_spec)
                  exact hvbad (hv_w0.trans (hbad_eq.trans hc_w0).symm)
      · refine ruleC_loc_of_miss_le1 hC1 hv0C hs0C huv0 (hv0S s0 hs0S) u (fun v hvC _ => ?_)
        by_cases hvA : v ∈ G.neighborFinset u ∩ C1
        · exact Or.inl hvA
        · by_cases hvS : v ∈ S
          · rw [hSeq] at hvS; simp only [Finset.mem_insert, Finset.mem_singleton] at hvS
            rcases hvS with rfl | rfl <;> exact Or.inr (Or.inl (hv0S _ (by assumption)))
          · have hvCS : v ∈ C1 \ S := Finset.mem_sdiff.mpr ⟨hvC, hvS⟩
            rw [← hunion] at hvCS
            rcases Finset.mem_union.mp hvCS with hv01 | hvK2
            · rcases Finset.mem_union.mp hv01 with hvK0 | hvK1
              · rw [hK0eq, Finset.mem_singleton] at hvK0; subst hvK0; exact Or.inl hv0A
              · rw [hK1eq, Finset.mem_singleton] at hvK1; subst hvK1; exact Or.inl hv1A
            · have hv_S2 : (G.neighborFinset v ∩ S).card = 2 := by
                have hd := (resid_degC_bounds hres hvC).2.2.1 hvA
                have hsp := fiber_deg_split hSsub hK2sub hK2cl hvK2
                have hS_le : (G.neighborFinset v ∩ S).card ≤ 2 :=
                  (Finset.card_le_card Finset.inter_subset_right).trans_eq hS2
                have hK2_le1 : (G.neighborFinset v ∩ K2).card ≤ 1 := by
                  rw [← hPun] at hvK2
                  rcases Finset.mem_union.mp hvK2 with hvP1 | hvP2
                  · have hsub : G.neighborFinset v ∩ K2 ⊆ P1.erase v := fun w hw => by
                      have hvw := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
                      have hwK2 := (Finset.mem_inter.mp hw).2
                      exact Finset.mem_erase.mpr ⟨hvw.ne.symm, hP1cl v hvP1 w (hK2sub hwK2) hvw⟩
                    have hc := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hvP1, hP12] at hc; exact hc
                  · have hsub : G.neighborFinset v ∩ K2 ⊆ P2.erase v := fun w hw => by
                      have hvw := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
                      have hwK2 := (Finset.mem_inter.mp hw).2
                      exact Finset.mem_erase.mpr ⟨hvw.ne.symm, hP2cl v hvP2 w (hK2sub hwK2) hvw⟩
                    have hc := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hvP2, hP22] at hc; exact hc
                omega
              have hSeq' : G.neighborFinset v ∩ S = S :=
                Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
              exact Or.inr (Or.inr ((G.mem_neighborFinset v s0).mp (Finset.mem_inter.mp (hSeq' ▸ hs0S)).1).symm)
    by_cases hle : C0.card ≤ C0'.card
    · exact hsplit_13_22 C0 C0' (Finset.filter_subset _ _) Finset.sdiff_subset
        hC0disj hC0_union hle hC0cl hC0'cl hC0pos
    · exact hsplit_13_22 C0' C0 Finset.sdiff_subset (Finset.filter_subset _ _)
        hC0disj.symm (Finset.union_comm C0 C0' ▸ hC0_union) (by omega) hC0'cl hC0cl hC0'pos

private lemma h10k_k2_123 {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S K0 K1 K2 : Finset V} (hres : ResidHyps G z u C1)
    (hC1 : C1.card = 8) (hSsub : S ⊆ C1) (hS2 : S.card = 2)
    (hK0sub : K0 ⊆ C1 \ S) (hK1sub : K1 ⊆ C1 \ S) (hK2sub : K2 ⊆ C1 \ S)
    (h01 : Disjoint K0 K1) (h02 : Disjoint K0 K2) (h12 : Disjoint K1 K2)
    (hunion : K0 ∪ K1 ∪ K2 = C1 \ S)
    (hK0cl : ∀ v ∈ K0, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ K0)
    (hK1cl : ∀ v ∈ K1, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ K1)
    (hK2cl : ∀ v ∈ K2, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ K2)
    (hK01 : K0.card = 1) (hK12 : K1.card = 2) (hK23 : K2.card = 3) :
    RuleC_loc G u C1 := by
  classical
  obtain ⟨v0, hK0eq⟩ := Finset.card_eq_one.mp hK01
  obtain ⟨s0, s1, hs01, hSeq⟩ := Finset.card_eq_two.mp hS2
  have hs0S : s0 ∈ S := hSeq ▸ Finset.mem_insert_self s0 _
  have hs1S : s1 ∈ S := hSeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s1)
  obtain ⟨hv0A, hv0S⟩ := singleton_fiber_in_A_and_S hres hSsub hS2 hK0sub hK0cl hK0eq
  have hv0K0 : v0 ∈ K0 := hK0eq ▸ Finset.mem_singleton_self v0
  have hv0C : v0 ∈ C1 := (Finset.mem_sdiff.mp (hK0sub hv0K0)).1
  have huv0 : G.Adj u v0 := (G.mem_neighborFinset u v0).mp (Finset.mem_inter.mp hv0A).1
  have hK1_S : ∀ v ∈ K1, v ∉ G.neighborFinset u ∩ C1 → ∀ s ∈ S, G.Adj s v := fun v hv hvA s hs => by
    have hvC := (Finset.mem_sdiff.mp (hK1sub hv)).1
    have hd := (resid_degC_bounds hres hvC).2.2.1 hvA
    have hsp := fiber_deg_split hSsub hK1sub hK1cl hv
    have hK1_le1 : (G.neighborFinset v ∩ K1).card ≤ 1 := by
      have hsub : G.neighborFinset v ∩ K1 ⊆ K1.erase v := fun w hw =>
        Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1).ne.symm, (Finset.mem_inter.mp hw).2⟩
      have hc := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hv, hK12] at hc; exact hc
    have hS_le : (G.neighborFinset v ∩ S).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans_eq hS2
    have hSeq' : G.neighborFinset v ∩ S = S :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact ((G.mem_neighborFinset v s).mp (Finset.mem_inter.mp (hSeq' ▸ hs)).1).symm
  let R := K2 \ (G.neighborFinset u ∩ C1)
  have hR_S : ∀ v ∈ R, 1 ≤ (G.neighborFinset v ∩ S).card := fun v hv => by
    obtain ⟨hvK2, hvA⟩ := Finset.mem_sdiff.mp hv
    have hvC := (Finset.mem_sdiff.mp (hK2sub hvK2)).1
    have hd := (resid_degC_bounds hres hvC).2.2.1 hvA
    have hsp := fiber_deg_split hSsub hK2sub hK2cl hvK2
    have hK2_le2 : (G.neighborFinset v ∩ K2).card ≤ 2 := by
      have hsub : G.neighborFinset v ∩ K2 ⊆ K2.erase v := fun w hw =>
        Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1).ne.symm, (Finset.mem_inter.mp hw).2⟩
      have hc := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hvK2, hK23] at hc; exact hc
    omega
  have hR_le3 : R.card ≤ 3 := (Finset.card_le_card Finset.sdiff_subset).trans_eq hK23
  have hex_s : ∃ s ∈ S, (R \ R.filter (G.Adj s)).card ≤ 1 := by
    by_cases hR1 : R.card ≤ 1
    · refine ⟨s0, hs0S, (Finset.card_le_card Finset.sdiff_subset).trans hR1⟩
    · have hsumR : (R.filter (G.Adj s0)).card + (R.filter (G.Adj s1)).card ≥ R.card := by
        have hsum := Finset.sum_le_sum (fun v hv => hR_S v hv)
        have hpt : ∀ v ∈ R, (G.neighborFinset v ∩ S).card =
            (if G.Adj s0 v then 1 else 0) + (if G.Adj s1 v then 1 else 0) := fun v _ => by
          have hS_eq : G.neighborFinset v ∩ S = (if G.Adj s0 v then {s0} else ∅) ∪ (if G.Adj s1 v then {s1} else ∅) := by
            ext w; simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_union]
            rw [hSeq]; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hyw, rfl | rfl⟩
              · left; rw [if_pos hyw.symm]; simp
              · right; rw [if_pos hyw.symm]; simp
            · rintro (h | h) <;> split_ifs at h with h1
              · rw [Finset.mem_singleton.mp h]; exact ⟨h1.symm, Or.inl rfl⟩
              · simp at h
              · rw [Finset.mem_singleton.mp h]; exact ⟨h1.symm, Or.inr rfl⟩
              · simp at h
          have hdisj_s : Disjoint (if G.Adj s0 v then ({s0} : Finset V) else ∅) (if G.Adj s1 v then {s1} else ∅) := by
            split_ifs <;> simp [hs01]
          rw [hS_eq, Finset.card_union_of_disjoint hdisj_s]; split_ifs <;> simp
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib] at hsum
        have hsum_f : ∀ s : V, ∑ v ∈ R, (if G.Adj s v then 1 else 0) = (R.filter (G.Adj s)).card := fun s => by
          rw [Finset.card_filter]
        have hR1 : ∑ _ ∈ R, (1 : ℕ) = R.card := by simp
        rw [hsum_f s0, hsum_f s1, hR1] at hsum
        exact hsum
      have hdis0 : (R \ R.filter (G.Adj s0)).card + (R.filter (G.Adj s0)).card = R.card := by
        have hun : (R \ R.filter (G.Adj s0)) ∪ R.filter (G.Adj s0) = R :=
          Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
        have hdj : Disjoint (R \ R.filter (G.Adj s0)) (R.filter (G.Adj s0)) :=
          Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 h2
        rw [← Finset.card_union_of_disjoint hdj, hun]
      have hdis1 : (R \ R.filter (G.Adj s1)).card + (R.filter (G.Adj s1)).card = R.card := by
        have hun : (R \ R.filter (G.Adj s1)) ∪ R.filter (G.Adj s1) = R :=
          Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
        have hdj : Disjoint (R \ R.filter (G.Adj s1)) (R.filter (G.Adj s1)) :=
          Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 h2
        rw [← Finset.card_union_of_disjoint hdj, hun]
      by_cases h0 : (R \ R.filter (G.Adj s0)).card ≤ 1
      · exact ⟨s0, hs0S, h0⟩
      · refine ⟨s1, hs1S, by omega⟩
  obtain ⟨s, hsS, hs_le1⟩ := hex_s
  let bad := if h : (R \ R.filter (G.Adj s)).Nonempty then h.choose else u
  refine ruleC_loc_of_miss_le1 hC1 hv0C (hSsub hsS) huv0 (hv0S s hsS) bad (fun v hvC hvbad => ?_)
  by_cases hvA : v ∈ G.neighborFinset u ∩ C1
  · exact Or.inl hvA
  · by_cases hvS : v ∈ S
    · rw [hSeq] at hvS; simp only [Finset.mem_insert, Finset.mem_singleton] at hvS
      rcases hvS with rfl | rfl <;> exact Or.inr (Or.inl (hv0S _ (by assumption)))
    · have hvCS : v ∈ C1 \ S := Finset.mem_sdiff.mpr ⟨hvC, hvS⟩
      rw [← hunion] at hvCS
      rcases Finset.mem_union.mp hvCS with hv01 | hvK2
      · rcases Finset.mem_union.mp hv01 with hvK0 | hvK1
        · rw [hK0eq, Finset.mem_singleton] at hvK0; subst hvK0; exact Or.inl hv0A
        · exact Or.inr (Or.inr (hK1_S v hvK1 hvA s hsS))
      · by_cases hsv : G.Adj s v
        · exact Or.inr (Or.inr hsv)
        · exfalso
          have hvR : v ∈ R \ R.filter (G.Adj s) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hvK2, hvA⟩, fun h => hsv (Finset.mem_filter.mp h).2⟩
          have hne : (R \ R.filter (G.Adj s)).Nonempty := ⟨v, hvR⟩
          have hbad_eq : bad = hne.choose := dif_pos hne
          have h1 : (R \ R.filter (G.Adj s)).card = 1 := by
            have := Finset.card_pos.mpr hne; omega
          obtain ⟨w0, hw0_eq⟩ := Finset.card_eq_one.mp h1
          exact hvbad ((Finset.mem_singleton.mp (hw0_eq ▸ hvR)).trans
            (hbad_eq.trans (Finset.mem_singleton.mp (hw0_eq ▸ hne.choose_spec))).symm)

private lemma h10k_k2 {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S : Finset V} (hres : ResidHyps G z u C1)
    (hC1 : C1.card = 8) (hSsub : S ⊆ C1) (hS2 : S.card = 2)
    (f : {v : V // v ∈ C1 \ S} → Fin 3)
    (hf : Function.Surjective f)
    (hno : ∀ a b : {v : V // v ∈ C1 \ S}, G.Adj a.1 b.1 → f a = f b)
    (hHP : ¬ HasHamPathFromNuCellA G C1 u) :
    RuleC_loc G u C1 := by
  classical
  let F0 := h10CutFiber C1 S f 0
  let F1 := h10CutFiber C1 S f 1
  let F2 := h10CutFiber C1 S f 2
  have hF0sub : F0 ⊆ C1 \ S := h10CutFiber_subset
  have hF1sub : F1 ⊆ C1 \ S := h10CutFiber_subset
  have hF2sub : F2 ⊆ C1 \ S := h10CutFiber_subset
  have h01 : Disjoint F0 F1 := h10CutFiber_disjoint (by decide)
  have h02 : Disjoint F0 F2 := h10CutFiber_disjoint (by decide)
  have h12 : Disjoint F1 F2 := h10CutFiber_disjoint (by decide)
  have hunion : F0 ∪ F1 ∪ F2 = C1 \ S := by
    ext v; simp only [Finset.mem_union, F0, F1, F2, mem_h10CutFiber]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      have : f ⟨v, h⟩ = 0 ∨ f ⟨v, h⟩ = 1 ∨ f ⟨v, h⟩ = 2 := by omega
      rcases this with heq | heq | heq
      · exact Or.inl (Or.inl ⟨h, heq⟩)
      · exact Or.inl (Or.inr ⟨h, heq⟩)
      · exact Or.inr ⟨h, heq⟩
  have hF0cl : ∀ v ∈ F0, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ F0 := fun v hv w hw hvw => by
    obtain ⟨hv', hfv⟩ := mem_h10CutFiber.mp hv
    exact mem_h10CutFiber.mpr ⟨hw, (hno ⟨v, hv'⟩ ⟨w, hw⟩ hvw).symm.trans hfv⟩
  have hF1cl : ∀ v ∈ F1, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ F1 := fun v hv w hw hvw => by
    obtain ⟨hv', hfv⟩ := mem_h10CutFiber.mp hv
    exact mem_h10CutFiber.mpr ⟨hw, (hno ⟨v, hv'⟩ ⟨w, hw⟩ hvw).symm.trans hfv⟩
  have hF2cl : ∀ v ∈ F2, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ F2 := fun v hv w hw hvw => by
    obtain ⟨hv', hfv⟩ := mem_h10CutFiber.mp hv
    exact mem_h10CutFiber.mpr ⟨hw, (hno ⟨v, hv'⟩ ⟨w, hw⟩ hvw).symm.trans hfv⟩
  have h0ne := h10CutFiber_nonempty_of_surj hf 0
  have h1ne := h10CutFiber_nonempty_of_surj hf 1
  have h2ne := h10CutFiber_nonempty_of_surj hf 2
  have hc0 : 1 ≤ F0.card := Finset.card_pos.mpr h0ne
  have hc1 : 1 ≤ F1.card := Finset.card_pos.mpr h1ne
  have hc2 : 1 ≤ F2.card := Finset.card_pos.mpr h2ne
  have hCS6 : (C1 \ S).card = 6 := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, hC1, hS2]
  have hsum : F0.card + F1.card + F2.card = 6 := by
    rw [← Finset.card_union_of_disjoint h01,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h02, h12⟩),
        hunion, hCS6]
  have hun_120 : F1 ∪ F2 ∪ F0 = C1 \ S := by rw [← hunion]; ext v; simp only [Finset.mem_union]; tauto
  have hun_021 : F0 ∪ F2 ∪ F1 = C1 \ S := by rw [← hunion]; ext v; simp only [Finset.mem_union]; tauto
  have hun_102 : F1 ∪ F0 ∪ F2 = C1 \ S := by rw [← hunion]; ext v; simp only [Finset.mem_union]; tauto
  have hun_201 : F2 ∪ F0 ∪ F1 = C1 \ S := by rw [← hunion]; ext v; simp only [Finset.mem_union]; tauto
  have hun_210 : F2 ∪ F1 ∪ F0 = C1 \ S := by rw [← hunion]; ext v; simp only [Finset.mem_union]; tauto
  by_cases h114 : F0.card = 4 ∨ F1.card = 4 ∨ F2.card = 4
  · rcases h114 with h4 | h4 | h4
    · exact h10k_k2_114 hres hC1 hSsub hS2 hF1sub hF2sub hF0sub h12 h01.symm h02.symm
        hun_120 hF1cl hF2cl hF0cl (by omega) (by omega) h4 hHP
    · exact h10k_k2_114 hres hC1 hSsub hS2 hF0sub hF2sub hF1sub h02 h01 h12.symm
        hun_021 hF0cl hF2cl hF1cl (by omega) (by omega) h4 hHP
    · exact h10k_k2_114 hres hC1 hSsub hS2 hF0sub hF1sub hF2sub h01 h02 h12 hunion
        hF0cl hF1cl hF2cl (by omega) (by omega) h4 hHP
  · by_cases h123 : F0.card = 1 ∨ F1.card = 1 ∨ F2.card = 1
    · rcases h123 with h1 | h1 | h1
      · by_cases h23 : F1.card = 2
        · exact h10k_k2_123 hres hC1 hSsub hS2 hF0sub hF1sub hF2sub h01 h02 h12 hunion hF0cl hF1cl hF2cl h1 h23 (by omega)
        · exact h10k_k2_123 hres hC1 hSsub hS2 hF0sub hF2sub hF1sub h02 h01 h12.symm
            hun_021 hF0cl hF2cl hF1cl h1 (by omega) (by omega)
      · by_cases h23 : F0.card = 2
        · exact h10k_k2_123 hres hC1 hSsub hS2 hF1sub hF0sub hF2sub h01.symm h12 h02
            hun_102 hF1cl hF0cl hF2cl h1 h23 (by omega)
        · exact h10k_k2_123 hres hC1 hSsub hS2 hF1sub hF2sub hF0sub h12 h01.symm h02.symm
            hun_120 hF1cl hF2cl hF0cl h1 (by omega) (by omega)
      · by_cases h23 : F0.card = 2
        · exact h10k_k2_123 hres hC1 hSsub hS2 hF2sub hF0sub hF1sub h02.symm h12.symm h01
            hun_201 hF2cl hF0cl hF1cl h1 h23 (by omega)
        · exact h10k_k2_123 hres hC1 hSsub hS2 hF2sub hF1sub hF0sub h12.symm h02.symm h01.symm
            hun_210 hF2cl hF1cl hF0cl h1 (by omega) (by omega)
    · have hc2_all : F0.card = 2 ∧ F1.card = 2 ∧ F2.card = 2 := by omega
      obtain ⟨s0, s1, hs01, hSeq⟩ := Finset.card_eq_two.mp hS2
      have hs0S : s0 ∈ S := hSeq ▸ Finset.mem_insert_self s0 _
      have hs1S : s1 ∈ S := hSeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s1)
      have hCS_S2 : ∀ v ∈ C1 \ S, v ∉ G.neighborFinset u ∩ C1 → ∀ s ∈ S, G.Adj s v := fun v hv hvA s hs => by
        have hvC := (Finset.mem_sdiff.mp hv).1
        have hd := (resid_degC_bounds hres hvC).2.2.1 hvA
        have hS_le : (G.neighborFinset v ∩ S).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_right).trans_eq hS2
        have hF_le1 : (G.neighborFinset v ∩ (C1 \ S)).card ≤ 1 := by
          rw [← hunion] at hv
          have hsub_F : ∀ F' : Finset V, F' ⊆ C1 \ S → F'.card = 2 → v ∈ F' →
              (∀ x ∈ F', ∀ w ∈ C1 \ S, G.Adj x w → w ∈ F') →
              (G.neighborFinset v ∩ (C1 \ S)).card ≤ 1 := fun F' _ hF'2 hvF' hF'cl => by
            have hsub : G.neighborFinset v ∩ (C1 \ S) ⊆ F'.erase v := fun w hw =>
              Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1).ne.symm,
                hF'cl v hvF' w (Finset.mem_inter.mp hw).2 ((G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1)⟩
            have hc := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hvF', hF'2] at hc; exact hc
          rcases Finset.mem_union.mp hv with hv01 | hv2
          · rcases Finset.mem_union.mp hv01 with hv0 | hv1
            · exact hsub_F F0 hF0sub hc2_all.1 hv0 hF0cl
            · exact hsub_F F1 hF1sub hc2_all.2.1 hv1 hF1cl
          · exact hsub_F F2 hF2sub hc2_all.2.2 hv2 hF2cl
        have hsp : degC G C1 v = (G.neighborFinset v ∩ (C1 \ S)).card + (G.neighborFinset v ∩ S).card := by
          have h1 : G.neighborFinset v ∩ C1 = (G.neighborFinset v ∩ (C1 \ S)) ∪ (G.neighborFinset v ∩ S) := by
            ext w; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro ⟨hvw, hwC⟩; by_cases hwS : w ∈ S <;> [exact Or.inr ⟨hvw, hwS⟩; exact Or.inl ⟨hvw, hwC, hwS⟩]
            · rintro (⟨hvw, hwC, _⟩ | ⟨hvw, hwS⟩) <;> exact ⟨hvw, by first | exact hwC | exact hSsub hwS⟩
          have hdj : Disjoint (G.neighborFinset v ∩ (C1 \ S)) (G.neighborFinset v ∩ S) := by
            rw [Finset.disjoint_left]; intro w h1 h2
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp h2).2
          rw [degC, h1, Finset.card_union_of_disjoint hdj]
        have hSeq' : G.neighborFinset v ∩ S = S :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact ((G.mem_neighborFinset v s).mp (Finset.mem_inter.mp (hSeq' ▸ hs)).1).symm
      by_cases hA_CS : ((C1 \ S) ∩ (G.neighborFinset u ∩ C1)).Nonempty
      · obtain ⟨a, ha_in⟩ := hA_CS
        obtain ⟨haCS, haA⟩ := Finset.mem_inter.mp ha_in
        have haC := (Finset.mem_sdiff.mp haCS).1
        have hua := (G.mem_neighborFinset u a).mp (Finset.mem_inter.mp haA).1
        have ha_S_pos : 1 ≤ (G.neighborFinset a ∩ S).card := by
          have hd := (resid_degC_bounds hres haC).1
          have hF_le1 : (G.neighborFinset a ∩ (C1 \ S)).card ≤ 1 := by
            rw [← hunion] at haCS
            have hsub_F : ∀ F' : Finset V, F' ⊆ C1 \ S → F'.card = 2 → a ∈ F' →
                (∀ x ∈ F', ∀ w ∈ C1 \ S, G.Adj x w → w ∈ F') →
                (G.neighborFinset a ∩ (C1 \ S)).card ≤ 1 := fun F' _ hF'2 haF' hF'cl => by
              have hsub : G.neighborFinset a ∩ (C1 \ S) ⊆ F'.erase a := fun w hw =>
                Finset.mem_erase.mpr ⟨((G.mem_neighborFinset a w).mp (Finset.mem_inter.mp hw).1).ne.symm,
                  hF'cl a haF' w (Finset.mem_inter.mp hw).2 ((G.mem_neighborFinset a w).mp (Finset.mem_inter.mp hw).1)⟩
              have hc := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem haF', hF'2] at hc; exact hc
            rcases Finset.mem_union.mp haCS with ha01 | ha2
            · rcases Finset.mem_union.mp ha01 with ha0 | ha1
              · exact hsub_F F0 hF0sub hc2_all.1 ha0 hF0cl
              · exact hsub_F F1 hF1sub hc2_all.2.1 ha1 hF1cl
            · exact hsub_F F2 hF2sub hc2_all.2.2 ha2 hF2cl
          have hsp : degC G C1 a = (G.neighborFinset a ∩ (C1 \ S)).card + (G.neighborFinset a ∩ S).card := by
            have h1 : G.neighborFinset a ∩ C1 = (G.neighborFinset a ∩ (C1 \ S)) ∪ (G.neighborFinset a ∩ S) := by
              ext w; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
              constructor
              · rintro ⟨haw, hwC⟩; by_cases hwS : w ∈ S <;> [exact Or.inr ⟨haw, hwS⟩; exact Or.inl ⟨haw, hwC, hwS⟩]
              · rintro (⟨haw, hwC, _⟩ | ⟨haw, hwS⟩) <;> exact ⟨haw, by first | exact hwC | exact hSsub hwS⟩
            have hdj : Disjoint (G.neighborFinset a ∩ (C1 \ S)) (G.neighborFinset a ∩ S) := by
              rw [Finset.disjoint_left]; intro w h1 h2
              exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp h2).2
            rw [degC, h1, Finset.card_union_of_disjoint hdj]
          omega
        obtain ⟨s, hs_in⟩ := Finset.card_pos.mp ha_S_pos
        have has : G.Adj a s := (G.mem_neighborFinset a s).mp (Finset.mem_inter.mp hs_in).1
        have hsS := (Finset.mem_inter.mp hs_in).2
        let bad := if s = s0 then s1 else s0
        refine ruleC_loc_of_miss_le1 hC1 haC (hSsub hsS) hua has bad (fun v hvC hvbad => ?_)
        by_cases hvA : v ∈ G.neighborFinset u ∩ C1
        · exact Or.inl hvA
        · by_cases hvS : v ∈ S
          · rw [hSeq] at hvS; simp only [Finset.mem_insert, Finset.mem_singleton] at hvS
            rcases hvS with h0 | h1
            · rw [h0]
              by_cases h : s = s0
              · rw [h]; exact Or.inr (Or.inl (h ▸ has))
              · exfalso; apply hvbad; simp [bad, h, h0]
            · rw [h1]
              by_cases h : s = s0
              · exfalso; apply hvbad; simp [bad, h, h1]
              · have hs1' : s = s1 := by
                  rw [hSeq] at hsS; simp only [Finset.mem_insert, Finset.mem_singleton] at hsS
                  rcases hsS with rfl | rfl <;> [exact absurd rfl h; rfl]
                rw [hs1']; exact Or.inr (Or.inl (hs1' ▸ has))
          · exact Or.inr (Or.inr (hCS_S2 v (Finset.mem_sdiff.mpr ⟨hvC, hvS⟩) hvA s hsS))
      · rw [Finset.not_nonempty_iff_eq_empty] at hA_CS
        have hA_sub_S : G.neighborFinset u ∩ C1 ⊆ S := fun v hv => by
          by_contra hvS
          exact Finset.notMem_empty v (hA_CS ▸ Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hv).2, hvS⟩, hv⟩)
        have hA2 : 2 ≤ (G.neighborFinset u ∩ C1).card := by
          rcases hres.2.2.2.2.2.2.2.2.1 with h2 | h3 <;> omega
        have hAS_eq : G.neighborFinset u ∩ C1 = S :=
          Finset.eq_of_subset_of_card_le hA_sub_S (by omega)
        have hs0A : s0 ∈ G.neighborFinset u ∩ C1 := hAS_eq ▸ hs0S
        have hs0C : s0 ∈ C1 := hSsub hs0S
        obtain ⟨y, hyF0⟩ := h0ne
        have hyCS : y ∈ C1 \ S := hF0sub hyF0
        have hyC := (Finset.mem_sdiff.mp hyCS).1
        have hyA : y ∉ G.neighborFinset u ∩ C1 := fun h =>
          (Finset.mem_sdiff.mp hyCS).2 (hA_sub_S h)
        have hs0y := hCS_S2 y hyCS hyA s0 hs0S
        have hus0 := (G.mem_neighborFinset u s0).mp (Finset.mem_inter.mp hs0A).1
        refine ruleC_loc_of_miss_le1 hC1 hs0C hyC hus0 hs0y u (fun v hvC _ => ?_)
        by_cases hvA : v ∈ G.neighborFinset u ∩ C1
        · exact Or.inl hvA
        · have hvS : v ∉ S := fun h => hvA (hAS_eq ▸ h)
          exact Or.inr (Or.inl (hCS_S2 v (Finset.mem_sdiff.mpr ⟨hvC, hvS⟩) hvA s0 hs0S))

/-! ## Section 6 — `k = 3` Case (`|S| = 3`, `(1, 1, 1, 2)`) -/

private lemma vec4_inj {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Function.Injective (![a, b, c, d] : Fin 4 → V) := fun i j hij => by
  fin_cases i <;> fin_cases j <;> simp at hij
  all_goals first
    | rfl
    | exact absurd hij hab | exact absurd hij.symm hab
    | exact absurd hij hac | exact absurd hij.symm hac
    | exact absurd hij had | exact absurd hij.symm had
    | exact absurd hij hbc | exact absurd hij.symm hbc
    | exact absurd hij hbd | exact absurd hij.symm hbd
    | exact absurd hij hcd | exact absurd hij.symm hcd

private lemma k3_splice_4_4 {G : SimpleGraph V} [DecidableRel G.Adj]
    {C1 : Finset V} (hC1 : C1.card = 8) {u : V}
    (q0 q1 q2 q3 p0 p1 p2 p3 : V)
    (hq0 : q0 ∈ C1) (hq1 : q1 ∈ C1) (hq2 : q2 ∈ C1) (hq3 : q3 ∈ C1)
    (hp0 : p0 ∈ C1) (hp1 : p1 ∈ C1) (hp2 : p2 ∈ C1) (hp3 : p3 ∈ C1)
    (hq01 : q0 ≠ q1) (hq02 : q0 ≠ q2) (hq03 : q0 ≠ q3)
    (hq12 : q1 ≠ q2) (hq13 : q1 ≠ q3) (hq23 : q2 ≠ q3)
    (hp01 : p0 ≠ p1) (hp02 : p0 ≠ p2) (hp03 : p0 ≠ p3)
    (hp12 : p1 ≠ p2) (hp13 : p1 ≠ p3) (hp23 : p2 ≠ p3)
    (hd00 : q0 ≠ p0) (hd01 : q0 ≠ p1) (hd02 : q0 ≠ p2) (hd03 : q0 ≠ p3)
    (hd10 : q1 ≠ p0) (hd11 : q1 ≠ p1) (hd12 : q1 ≠ p2) (hd13 : q1 ≠ p3)
    (hd20 : q2 ≠ p0) (hd21 : q2 ≠ p1) (hd22 : q2 ≠ p2) (hd23 : q2 ≠ p3)
    (hd30 : q3 ≠ p0) (hd31 : q3 ≠ p1) (hd32 : q3 ≠ p2) (hd33 : q3 ≠ p3)
    (huq0 : G.Adj u q0) (eq01 : G.Adj q0 q1) (eq12 : G.Adj q1 q2) (eq23 : G.Adj q2 q3)
    (eqp : G.Adj q3 p0) (ep01 : G.Adj p0 p1) (ep12 : G.Adj p1 p2) (ep23 : G.Adj p2 p3) :
    HasHamPathFromNuCellA G C1 u := by
  let q : Fin 4 → V := ![q0, q1, q2, q3]
  let p : Fin 4 → V := ![p0, p1, p2, p3]
  have hqinj := vec4_inj hq01 hq02 hq03 hq12 hq13 hq23
  have hpinj := vec4_inj hp01 hp02 hp03 hp12 hp13 hp23
  have hdisj : ∀ i j : Fin 4, q i ≠ p j := fun i j => by
    fin_cases i <;> fin_cases j <;> dsimp [q, p] <;> assumption
  exact hasHamPath_4_4 hC1 q hqinj
    (fun i => by fin_cases i <;> dsimp [q] <;> assumption) (by simpa [q] using huq0)
    (fun i => by fin_cases i <;> dsimp [q] <;> assumption)
    p hpinj (fun j => by fin_cases j <;> dsimp [p] <;> assumption)
    hdisj (by simpa [q, p] using eqp) (fun j => by fin_cases j <;> dsimp [p] <;> assumption)

private lemma k3_hw_opp {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S K3 : Finset V} (hres : ResidHyps G z u C1)
    (hC1 : C1.card = 8) (hSsub : S ⊆ C1) (hK3sub : K3 ⊆ C1 \ S)
    (hHP : ¬ HasHamPathFromNuCellA G C1 u)
    {va vb vc s s' sb x0 x1 : V}
    (hvaCS : va ∈ C1 \ S) (hvbCS : vb ∈ C1 \ S) (hvcCS : vc ∈ C1 \ S)
    (hvab : va ≠ vb) (hvac : va ≠ vc) (hvbc : vb ≠ vc)
    (hsS : s ∈ S) (hs'S : s' ∈ S) (hsbS : sb ∈ S)
    (hss' : s ≠ s') (hs_sb : s ≠ sb) (hs'_sb : s' ≠ sb)
    (hSeq3 : S = {s, s', sb})
    (huva : G.Adj u va) (hvas : G.Adj va s) (hvas' : G.Adj va s')
    (hvasb_no : ¬ G.Adj va sb) (hsb_A : sb ∉ G.neighborFinset u ∩ C1)
    (hssb : ¬ G.Adj s sb) (hs'sb : ¬ G.Adj s' sb)
    (hCS_eq : ∀ v ∈ C1 \ S, v = va ∨ v = vb ∨ v = vc ∨ v ∈ K3)
    (hw_nva : ∀ w ∈ K3, w ≠ va ∧ w ≠ vb ∧ w ≠ vc)
    (hvbS2 : 2 ≤ (G.neighborFinset vb ∩ S).card)
    (hvcS2 : 2 ≤ (G.neighborFinset vc ∩ S).card)
    (hx0K3 : x0 ∈ K3) (hx1K3 : x1 ∈ K3) (hx01 : x0 ≠ x1)
    (hx01_adj : G.Adj x0 x1) (hK3_2 : ∀ w ∈ K3, w = x0 ∨ w = x1)
    (hsx0 : G.Adj s x0) (hs'x1 : G.Adj s' x1)
    (hsbx0 : G.Adj sb x0) (hsbx1 : G.Adj sb x1) : False := by
  have hvaC := (Finset.mem_sdiff.mp hvaCS).1
  have hsbC : sb ∈ C1 := hSsub hsbS
  have hsb_hit : G.Adj sb vb ∨ G.Adj sb vc := by
    have hd := (resid_degC_bounds hres hsbC).2.2.1 hsb_A
    by_contra hno; push Not at hno
    have hsub : G.neighborFinset sb ∩ C1 ⊆ {x0, x1} := fun w hw => by
      have hbw := (G.mem_neighborFinset sb w).mp (Finset.mem_inter.mp hw).1
      have hwC := (Finset.mem_inter.mp hw).2
      by_cases hwS : w ∈ S
      · rw [hSeq3] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
        rcases hwS with rfl | rfl | rfl
        · exact absurd hbw.symm hssb
        · exact absurd hbw.symm hs'sb
        · exact absurd hbw (G.loopless.irrefl _)
      · rcases hCS_eq w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) with rfl | rfl | rfl | hwK3
        · exact absurd hbw.symm hvasb_no
        · exact absurd hbw hno.1
        · exact absurd hbw hno.2
        · rcases hK3_2 w hwK3 with rfl | rfl <;> simp
    have h2 := (Finset.card_le_card hsub).trans_eq (Finset.card_pair hx01)
    rw [degC] at hd; omega
  have hC1_disj_s : ∀ {p q : V}, p ∈ C1 \ S → q ∈ S → p ≠ q := fun hp hq h =>
    (Finset.mem_sdiff.mp hp).2 (h ▸ hq)
  have hx0_nva := hw_nva x0 hx0K3
  have hx1_nva := hw_nva x1 hx1K3
  have hsb_choose : ∀ (b1 b2 : V), b1 ∈ C1 \ S → b2 ∈ C1 \ S → b1 ≠ b2 →
      b1 ≠ va → b2 ≠ va → b1 ≠ x0 → b1 ≠ x1 → b2 ≠ x0 → b2 ≠ x1 →
      2 ≤ (G.neighborFinset b1 ∩ S).card →
      2 ≤ (G.neighborFinset b2 ∩ S).card →
      G.Adj sb b1 → False := by
    intro b1 b2 hb1CS hb2CS hb12 hb1va hb2va hb1x0 hb1x1 hb2x0 hb2x1 hb1_2 hb2_2 hsb_b1
    have hb1C := (Finset.mem_sdiff.mp hb1CS).1
    have hb2C := (Finset.mem_sdiff.mp hb2CS).1
    have hx0C' := (Finset.mem_sdiff.mp (hK3sub hx0K3)).1
    have hx1C' := (Finset.mem_sdiff.mp (hK3sub hx1K3)).1
    have hit_or : ∀ (b : V), 2 ≤ (G.neighborFinset b ∩ S).card → G.Adj b s ∨ G.Adj b s' := fun b hb2 => by
      by_contra hno; push Not at hno
      have hsub : G.neighborFinset b ∩ S ⊆ {sb} := fun w hw => by
        have hbw := (G.mem_neighborFinset b w).mp (Finset.mem_inter.mp hw).1
        have hwS := (Finset.mem_inter.mp hw).2
        rw [hSeq3] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
        rcases hwS with rfl | rfl | rfl
        · exact absurd hbw hno.1
        · exact absurd hbw hno.2
        · simp
      have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton sb); omega
    have hcho1 : ∀ (y0 y1 sA sB : V), y0 ∈ K3 → y1 ∈ K3 → y0 ≠ y1 →
        y0 ≠ va → y1 ≠ va → b1 ≠ y0 → b1 ≠ y1 → b2 ≠ y0 → b2 ≠ y1 →
        sA ∈ S → sB ∈ S → sA ≠ sB → sA ≠ sb → sB ≠ sb →
        G.Adj va sA → G.Adj sA b1 → G.Adj b1 sb →
        G.Adj sb y0 → G.Adj y0 y1 → G.Adj y1 sB → G.Adj sB b2 → False :=
      fun y0 y1 sA sB hy0K3 hy1K3 hy01 hy0va hy1va hb1y0 hb1y1 hb2y0 hb2y1 hsAS hsBS hsAB hsAsb hsBsb e1 e2 e3 e4 e5 e6 e7 =>
        hHP (k3_splice_4_4 hC1 va sA b1 sb y0 y1 sB b2
          hvaC (hSsub hsAS) hb1C hsbC (Finset.mem_sdiff.mp (hK3sub hy0K3)).1 (Finset.mem_sdiff.mp (hK3sub hy1K3)).1 (hSsub hsBS) hb2C
          (hC1_disj_s hvaCS hsAS) hb1va.symm (hC1_disj_s hvaCS hsbS)
          (hC1_disj_s hb1CS hsAS).symm hsAsb (hC1_disj_s hb1CS hsbS)
          hy01 (hC1_disj_s (hK3sub hy0K3) hsBS) hb2y0.symm
          (hC1_disj_s (hK3sub hy1K3) hsBS) hb2y1.symm (hC1_disj_s hb2CS hsBS).symm
          hy0va.symm hy1va.symm (hC1_disj_s hvaCS hsBS) hb2va.symm
          (hC1_disj_s (hK3sub hy0K3) hsAS).symm (hC1_disj_s (hK3sub hy1K3) hsAS).symm hsAB (hC1_disj_s hb2CS hsAS).symm
          hb1y0 hb1y1 (hC1_disj_s hb1CS hsBS) hb12
          (hC1_disj_s (hK3sub hy0K3) hsbS).symm (hC1_disj_s (hK3sub hy1K3) hsbS).symm hsBsb.symm (hC1_disj_s hb2CS hsbS).symm
          huva e1 e2 e3 e4 e5 e6 e7)
    have hcho2 : ∀ (y0 y1 sA sB : V), y0 ∈ K3 → y1 ∈ K3 → y0 ≠ y1 →
        y0 ≠ va → y1 ≠ va → b1 ≠ y0 → b1 ≠ y1 → b2 ≠ y0 → b2 ≠ y1 →
        sA ∈ S → sB ∈ S → sA ≠ sB → sA ≠ sb → sB ≠ sb →
        G.Adj va sA → G.Adj sA y0 → G.Adj y0 y1 →
        G.Adj y1 sb → G.Adj sb b1 → G.Adj b1 sB → G.Adj sB b2 → False :=
      fun y0 y1 sA sB hy0K3 hy1K3 hy01 hy0va hy1va hb1y0 hb1y1 hb2y0 hb2y1 hsAS hsBS hsAB hsAsb hsBsb e1 e2 e3 e4 e5 e6 e7 =>
        hHP (k3_splice_4_4 hC1 va sA y0 y1 sb b1 sB b2
          hvaC (hSsub hsAS) (Finset.mem_sdiff.mp (hK3sub hy0K3)).1 (Finset.mem_sdiff.mp (hK3sub hy1K3)).1 hsbC hb1C (hSsub hsBS) hb2C
          (hC1_disj_s hvaCS hsAS) hy0va.symm hy1va.symm
          (hC1_disj_s (hK3sub hy0K3) hsAS).symm (hC1_disj_s (hK3sub hy1K3) hsAS).symm hy01
          (hC1_disj_s hb1CS hsbS).symm hsBsb.symm (hC1_disj_s hb2CS hsbS).symm
          (hC1_disj_s hb1CS hsBS) hb12 (hC1_disj_s hb2CS hsBS).symm
          (hC1_disj_s hvaCS hsbS) hb1va.symm (hC1_disj_s hvaCS hsBS) hb2va.symm
          hsAsb (hC1_disj_s hb1CS hsAS).symm hsAB (hC1_disj_s hb2CS hsAS).symm
          (hC1_disj_s (hK3sub hy0K3) hsbS) hb1y0.symm (hC1_disj_s (hK3sub hy0K3) hsBS) hb2y0.symm
          (hC1_disj_s (hK3sub hy1K3) hsbS) hb1y1.symm (hC1_disj_s (hK3sub hy1K3) hsBS) hb2y1.symm
          huva e1 e2 e3 e4 e5 e6 e7)
    rcases hit_or b1 hb1_2 with hb1s | hb1s' <;> rcases hit_or b2 hb2_2 with hb2s | hb2s'
    · exact hcho2 x1 x0 s' s hx1K3 hx0K3 hx01.symm hx1_nva.1 hx0_nva.1 hb1x1 hb1x0 hb2x1 hb2x0
        hs'S hsS hss'.symm hs'_sb hs_sb hvas' hs'x1 hx01_adj.symm hsbx0.symm hsb_b1 hb1s hb2s.symm
    · exact hcho1 x0 x1 s s' hx0K3 hx1K3 hx01 hx0_nva.1 hx1_nva.1 hb1x0 hb1x1 hb2x0 hb2x1
        hsS hs'S hss' hs_sb hs'_sb hvas hb1s.symm hsb_b1.symm hsbx0 hx01_adj hs'x1.symm hb2s'.symm
    · exact hcho1 x1 x0 s' s hx1K3 hx0K3 hx01.symm hx1_nva.1 hx0_nva.1 hb1x1 hb1x0 hb2x1 hb2x0
        hs'S hsS hss'.symm hs'_sb hs_sb hvas' hb1s'.symm hsb_b1.symm hsbx1 hx01_adj.symm hsx0.symm hb2s.symm
    · exact hcho2 x0 x1 s s' hx0K3 hx1K3 hx01 hx0_nva.1 hx1_nva.1 hb1x0 hb1x1 hb2x0 hb2x1
        hsS hs'S hss' hs_sb hs'_sb hvas hsx0 hx01_adj hsbx1.symm hsb_b1 hb1s' hb2s'.symm
  rcases hsb_hit with hsb_vb | hsb_vc
  · exact hsb_choose vb vc hvbCS hvcCS hvbc hvab.symm hvac.symm
      hx0_nva.2.1.symm hx1_nva.2.1.symm hx0_nva.2.2.symm hx1_nva.2.2.symm hvbS2 hvcS2 hsb_vb
  · exact hsb_choose vc vb hvcCS hvbCS hvbc.symm hvac.symm hvab.symm
      hx0_nva.2.2.symm hx1_nva.2.2.symm hx0_nva.2.1.symm hx1_nva.2.1.symm hvcS2 hvbS2 hsb_vc

private lemma singleton_fiber_S3 {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S F : Finset V} (hres : ResidHyps G z u C1)
    (hSsub : S ⊆ C1) (hS3 : S.card = 3) (hFsub : F ⊆ C1 \ S)
    (hFclosed : ∀ v ∈ F, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ F)
    {v : V} (hFeq : F = {v}) :
    (v ∉ G.neighborFinset u ∩ C1 → ∀ s ∈ S, G.Adj v s) ∧
    2 ≤ (G.neighborFinset v ∩ S).card := by
  have hvF : v ∈ F := hFeq ▸ Finset.mem_singleton_self v
  have hvC := (Finset.mem_sdiff.mp (hFsub hvF)).1
  have hsp := fiber_deg_split hSsub hFsub hFclosed hvF
  have hF0 : G.neighborFinset v ∩ F = ∅ := Finset.eq_empty_of_forall_notMem fun w hw => by
    have hvw := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
    have hwF := (Finset.mem_inter.mp hw).2
    rw [hFeq, Finset.mem_singleton] at hwF
    exact hvw.ne hwF.symm
  rw [hF0, Finset.card_empty, zero_add] at hsp
  have hS_le : (G.neighborFinset v ∩ S).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq hS3
  have hd2 := (resid_degC_bounds hres hvC).1
  refine ⟨fun hnA s hs => ?_, by omega⟩
  have hd3 := (resid_degC_bounds hres hvC).2.2.1 hnA
  have hSeq : G.neighborFinset v ∩ S = S :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact (G.mem_neighborFinset v s).mp (Finset.mem_inter.mp (hSeq ▸ hs)).1

private lemma h10k_k3_1112 {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S K0 K1 K2 K3 : Finset V} (hres : ResidHyps G z u C1)
    (hC1 : C1.card = 8) (hSsub : S ⊆ C1) (hS3 : S.card = 3)
    (hK0sub : K0 ⊆ C1 \ S) (hK1sub : K1 ⊆ C1 \ S) (hK2sub : K2 ⊆ C1 \ S) (hK3sub : K3 ⊆ C1 \ S)
    (h01 : Disjoint K0 K1) (h02 : Disjoint K0 K2) (h03 : Disjoint K0 K3)
    (h12 : Disjoint K1 K2) (h13 : Disjoint K1 K3) (h23 : Disjoint K2 K3)
    (hunion : K0 ∪ K1 ∪ K2 ∪ K3 = C1 \ S)
    (hK0cl : ∀ v ∈ K0, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ K0)
    (hK1cl : ∀ v ∈ K1, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ K1)
    (hK2cl : ∀ v ∈ K2, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ K2)
    (hK3cl : ∀ v ∈ K3, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ K3)
    (hK01 : K0.card = 1) (hK11 : K1.card = 1) (hK21 : K2.card = 1) (hK32 : K3.card = 2)
    (hHP : ¬ HasHamPathFromNuCellA G C1 u) :
    RuleC_loc G u C1 := by
  classical
  obtain ⟨v0, hK0eq⟩ := Finset.card_eq_one.mp hK01
  obtain ⟨v1, hK1eq⟩ := Finset.card_eq_one.mp hK11
  obtain ⟨v2, hK2eq⟩ := Finset.card_eq_one.mp hK21
  obtain ⟨w0, w1, hw01, hK3eq⟩ := Finset.card_eq_two.mp hK32
  have hv0K0 : v0 ∈ K0 := hK0eq ▸ Finset.mem_singleton_self v0
  have hv1K1 : v1 ∈ K1 := hK1eq ▸ Finset.mem_singleton_self v1
  have hv2K2 : v2 ∈ K2 := hK2eq ▸ Finset.mem_singleton_self v2
  have hw0K3 : w0 ∈ K3 := hK3eq ▸ Finset.mem_insert_self w0 _
  have hw1K3 : w1 ∈ K3 := hK3eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w1)
  have hv0CS := hK0sub hv0K0
  have hv1CS := hK1sub hv1K1
  have hv2CS := hK2sub hv2K2
  have hw0CS := hK3sub hw0K3
  have hw1CS := hK3sub hw1K3
  have hv0C := (Finset.mem_sdiff.mp hv0CS).1
  have hv1C := (Finset.mem_sdiff.mp hv1CS).1
  have hv2C := (Finset.mem_sdiff.mp hv2CS).1
  have hw0C := (Finset.mem_sdiff.mp hw0CS).1
  have hw1C := (Finset.mem_sdiff.mp hw1CS).1
  have hv01 : v0 ≠ v1 := fun h => Finset.disjoint_left.mp h01 hv0K0 (h ▸ hv1K1)
  have hv02 : v0 ≠ v2 := fun h => Finset.disjoint_left.mp h02 hv0K0 (h ▸ hv2K2)
  have hv12 : v1 ≠ v2 := fun h => Finset.disjoint_left.mp h12 hv1K1 (h ▸ hv2K2)
  have hw_not_single : ∀ w ∈ K3, w ≠ v0 ∧ w ≠ v1 ∧ w ≠ v2 := fun w hw =>
    ⟨fun h => Finset.disjoint_right.mp h03 hw (h ▸ hv0K0),
     fun h => Finset.disjoint_right.mp h13 hw (h ▸ hv1K1),
     fun h => Finset.disjoint_right.mp h23 hw (h ▸ hv2K2)⟩
  have hA_le3 : (G.neighborFinset u ∩ C1).card ≤ 3 := by
    rcases hres.2.2.2.2.2.2.2.2.1 with h2 | h3 <;> omega
  have hA_ge2 : 2 ≤ (G.neighborFinset u ∩ C1).card := by
    rcases hres.2.2.2.2.2.2.2.2.1 with h2 | h3 <;> omega
  have hv0S := singleton_fiber_S3 hres hSsub hS3 hK0sub hK0cl hK0eq
  have hv1S := singleton_fiber_S3 hres hSsub hS3 hK1sub hK1cl hK1eq
  have hv2S := singleton_fiber_S3 hres hSsub hS3 hK2sub hK2cl hK2eq
  have hw_S_ge2 : ∀ w ∈ K3, w ∉ G.neighborFinset u ∩ C1 → 2 ≤ (G.neighborFinset w ∩ S).card := fun w hw hwA => by
    have hwC := (Finset.mem_sdiff.mp (hK3sub hw)).1
    have hd := (resid_degC_bounds hres hwC).2.2.1 hwA
    have hsp := fiber_deg_split hSsub hK3sub hK3cl hw
    have hsub : G.neighborFinset w ∩ K3 ⊆ K3.erase w := fun x hx =>
      Finset.mem_erase.mpr ⟨((G.mem_neighborFinset w x).mp (Finset.mem_inter.mp hx).1).ne.symm, (Finset.mem_inter.mp hx).2⟩
    have hc := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hw, hK32] at hc; omega
  have hw_S_ge1 : ∀ w ∈ K3, 1 ≤ (G.neighborFinset w ∩ S).card := fun w hw => by
    have hwC := (Finset.mem_sdiff.mp (hK3sub hw)).1
    have hd := (resid_degC_bounds hres hwC).1
    have hsp := fiber_deg_split hSsub hK3sub hK3cl hw
    have hsub : G.neighborFinset w ∩ K3 ⊆ K3.erase w := fun x hx =>
      Finset.mem_erase.mpr ⟨((G.mem_neighborFinset w x).mp (Finset.mem_inter.mp hx).1).ne.symm, (Finset.mem_inter.mp hx).2⟩
    have hc := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hw, hK32] at hc; omega
  have hcaseA : ∀ (va vb vc : V), va ∈ G.neighborFinset u ∩ C1 →
      va ∈ C1 \ S → vb ∈ C1 \ S → vc ∈ C1 \ S →
      va ≠ vb → va ≠ vc → vb ≠ vc →
      (∀ w ∈ K3, w ≠ va ∧ w ≠ vb ∧ w ≠ vc) →
      (∀ v ∈ C1 \ S, v = va ∨ v = vb ∨ v = vc ∨ v ∈ K3) →
      2 ≤ (G.neighborFinset va ∩ S).card →
      (vb ∉ G.neighborFinset u ∩ C1 → ∀ s ∈ S, G.Adj vb s) →
      2 ≤ (G.neighborFinset vb ∩ S).card →
      (vc ∉ G.neighborFinset u ∩ C1 → ∀ s ∈ S, G.Adj vc s) →
      2 ≤ (G.neighborFinset vc ∩ S).card →
      RuleC_loc G u C1 := by
    intro va vb vc hvaA hvaCS hvbCS hvcCS hvab hvac hvbc hw_nva hCS_eq hvaS2 hvbS hvbS2 hvcS hvcS2
    have hvaC := (Finset.mem_sdiff.mp hvaCS).1
    have hvbC := (Finset.mem_sdiff.mp hvbCS).1
    have hvcC := (Finset.mem_sdiff.mp hvcCS).1
    have huva := (G.mem_neighborFinset u va).mp (Finset.mem_inter.mp hvaA).1
    by_cases hSa3 : (G.neighborFinset va ∩ S).card = 3
    · have hSa_eq : G.neighborFinset va ∩ S = S :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      have hex_s : ∃ s ∈ S, (w0 ∈ G.neighborFinset u ∩ C1 ∨ G.Adj s w0) ∧
          (w1 ∈ G.neighborFinset u ∩ C1 ∨ G.Adj s w1) := by
        by_cases hw0A : w0 ∈ G.neighborFinset u ∩ C1
        · by_cases hw1A : w1 ∈ G.neighborFinset u ∩ C1
          · obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
            exact ⟨s, hs, Or.inl hw0A, Or.inl hw1A⟩
          · have h1 := hw_S_ge2 w1 hw1K3 hw1A
            obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset w1 ∩ S).card)
            exact ⟨s, (Finset.mem_inter.mp hs).2, Or.inl hw0A, Or.inr ((G.mem_neighborFinset w1 s).mp (Finset.mem_inter.mp hs).1).symm⟩
        · by_cases hw1A : w1 ∈ G.neighborFinset u ∩ C1
          · have h0 := hw_S_ge2 w0 hw0K3 hw0A
            obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset w0 ∩ S).card)
            exact ⟨s, (Finset.mem_inter.mp hs).2, Or.inr ((G.mem_neighborFinset w0 s).mp (Finset.mem_inter.mp hs).1).symm, Or.inl hw1A⟩
          · have h0 := hw_S_ge2 w0 hw0K3 hw0A
            have h1 := hw_S_ge2 w1 hw1K3 hw1A
            have hinter : ((G.neighborFinset w0 ∩ S) ∩ (G.neighborFinset w1 ∩ S)).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]; intro hemp
              have hun : (G.neighborFinset w0 ∩ S) ∪ (G.neighborFinset w1 ∩ S) ⊆ S :=
                Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
              have hc := Finset.card_le_card hun
              rw [Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hemp), hS3] at hc; omega
            obtain ⟨s, hs⟩ := hinter
            obtain ⟨hs0, hs1⟩ := Finset.mem_inter.mp hs
            exact ⟨s, (Finset.mem_inter.mp hs0).2,
              Or.inr ((G.mem_neighborFinset w0 s).mp (Finset.mem_inter.mp hs0).1).symm,
              Or.inr ((G.mem_neighborFinset w1 s).mp (Finset.mem_inter.mp hs1).1).symm⟩
      obtain ⟨s, hsS, hw0_cov, hw1_cov⟩ := hex_s
      have hvas : G.Adj va s := (G.mem_neighborFinset va s).mp (Finset.mem_inter.mp (hSa_eq ▸ hsS)).1
      refine ruleC_loc_of_miss_le1 hC1 hvaC (hSsub hsS) huva hvas u (fun v hvC _ => ?_)
      by_cases hvA : v ∈ G.neighborFinset u ∩ C1
      · exact Or.inl hvA
      · by_cases hvS : v ∈ S
        · exact Or.inr (Or.inl ((G.mem_neighborFinset va v).mp (Finset.mem_inter.mp (hSa_eq ▸ hvS)).1))
        · have hvCS := Finset.mem_sdiff.mpr ⟨hvC, hvS⟩
          rcases hCS_eq v hvCS with rfl | rfl | rfl | hvK3
          · exact Or.inl hvaA
          · exact Or.inr (Or.inr (hvbS hvA s hsS).symm)
          · exact Or.inr (Or.inr (hvcS hvA s hsS).symm)
          · rw [hK3eq] at hvK3; simp only [Finset.mem_insert, Finset.mem_singleton] at hvK3
            rcases hvK3 with rfl | rfl
            · rcases hw0_cov with h | h <;> [exact Or.inl h; exact Or.inr (Or.inr h)]
            · rcases hw1_cov with h | h <;> [exact Or.inl h; exact Or.inr (Or.inr h)]
    · have hSa2 : (G.neighborFinset va ∩ S).card = 2 := by
        have := (Finset.card_le_card (Finset.inter_subset_right : G.neighborFinset va ∩ S ⊆ S)).trans_eq hS3
        omega
      obtain ⟨s, s', hss', hSa_eq⟩ := Finset.card_eq_two.mp hSa2
      have hS_rem : (S \ (G.neighborFinset va ∩ S)).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right, hS3, hSa2]
      obtain ⟨sb, hSb_eq⟩ := Finset.card_eq_one.mp hS_rem
      have hsSa : s ∈ G.neighborFinset va ∩ S := hSa_eq ▸ Finset.mem_insert_self s _
      have hs'Sa : s' ∈ G.neighborFinset va ∩ S := hSa_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s')
      have hsS : s ∈ S := (Finset.mem_inter.mp hsSa).2
      have hs'S : s' ∈ S := (Finset.mem_inter.mp hs'Sa).2
      have hvas : G.Adj va s := (G.mem_neighborFinset va s).mp (Finset.mem_inter.mp hsSa).1
      have hvas' : G.Adj va s' := (G.mem_neighborFinset va s').mp (Finset.mem_inter.mp hs'Sa).1
      have hsb_mem : sb ∈ S \ (G.neighborFinset va ∩ S) := hSb_eq ▸ Finset.mem_singleton_self sb
      have hsbS : sb ∈ S := (Finset.mem_sdiff.mp hsb_mem).1
      have hvasb_no : ¬ G.Adj va sb := fun h =>
        (Finset.mem_sdiff.mp hsb_mem).2 (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset va sb).mpr h, hsbS⟩)
      have hs_sb : s ≠ sb := fun h => hvasb_no (h ▸ hvas)
      have hs'_sb : s' ≠ sb := fun h => hvasb_no (h ▸ hvas')
      have hSeq3 : S = {s, s', sb} := by
        refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        · rw [Finset.card_insert_of_notMem (by simp [hss', hs_sb]), Finset.card_pair hs'_sb, hS3]
      have hrule_of_cov1 : ∀ (x : V), x ∈ S → G.Adj va x →
          (∃ bad : V, (sb ∈ G.neighborFinset u ∩ C1 ∨ G.Adj x sb ∨ sb = bad) ∧
            (w0 ∈ G.neighborFinset u ∩ C1 ∨ G.Adj x w0 ∨ w0 = bad) ∧
            (w1 ∈ G.neighborFinset u ∩ C1 ∨ G.Adj x w1 ∨ w1 = bad)) →
          RuleC_loc G u C1 := by
        intro x hxS hvax ⟨bad, hsb_c, hw0_c, hw1_c⟩
        refine ruleC_loc_of_miss_le1 hC1 hvaC (hSsub hxS) huva hvax bad (fun v hvC hvbad => ?_)
        by_cases hvA : v ∈ G.neighborFinset u ∩ C1
        · exact Or.inl hvA
        · by_cases hvS : v ∈ S
          · rw [hSeq3] at hvS; simp only [Finset.mem_insert, Finset.mem_singleton] at hvS
            rcases hvS with rfl | rfl | rfl
            · exact Or.inr (Or.inl hvas)
            · exact Or.inr (Or.inl hvas')
            · rcases hsb_c with h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inr h)
              · exact absurd h hvbad
          · have hvCS := Finset.mem_sdiff.mpr ⟨hvC, hvS⟩
            rcases hCS_eq v hvCS with rfl | rfl | rfl | hvK3
            · exact Or.inl hvaA
            · exact Or.inr (Or.inr (hvbS hvA x hxS).symm)
            · exact Or.inr (Or.inr (hvcS hvA x hxS).symm)
            · rw [hK3eq] at hvK3; simp only [Finset.mem_insert, Finset.mem_singleton] at hvK3
              rcases hvK3 with rfl | rfl
              · rcases hw0_c with h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inr h)
                · exact absurd h hvbad
              · rcases hw1_c with h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inr h)
                · exact absurd h hvbad
      by_cases hsb_A : sb ∈ G.neighborFinset u ∩ C1
      · by_cases hw0_s : w0 ∈ G.neighborFinset u ∩ C1 ∨ G.Adj s w0
        · exact hrule_of_cov1 s hsS hvas ⟨w1, Or.inl hsb_A, hw0_s.imp id Or.inl, Or.inr (Or.inr rfl)⟩
        · have hw0_A : w0 ∉ G.neighborFinset u ∩ C1 := fun h => hw0_s (Or.inl h)
          have h0_S2 := hw_S_ge2 w0 hw0K3 hw0_A
          have hw0_s' : G.Adj s' w0 := by
            by_contra hno
            have hsub : G.neighborFinset w0 ∩ S ⊆ {sb} := fun w hw => by
              have h0w := (G.mem_neighborFinset w0 w).mp (Finset.mem_inter.mp hw).1
              have hwS := (Finset.mem_inter.mp hw).2
              rw [hSeq3] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
              rcases hwS with rfl | rfl | rfl
              · exact absurd h0w.symm (fun h => hw0_s (Or.inr h))
              · exact absurd h0w.symm hno
              · simp
            have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton sb); omega
          exact hrule_of_cov1 s' hs'S hvas' ⟨w1, Or.inl hsb_A, Or.inr (Or.inl hw0_s'), Or.inr (Or.inr rfl)⟩
      · by_cases hssb : G.Adj s sb
        · by_cases hw0_s : w0 ∈ G.neighborFinset u ∩ C1 ∨ G.Adj s w0
          · exact hrule_of_cov1 s hsS hvas ⟨w1, Or.inr (Or.inl hssb), hw0_s.imp id Or.inl, Or.inr (Or.inr rfl)⟩
          · by_cases hw1_s' : w1 ∈ G.neighborFinset u ∩ C1 ∨ G.Adj s' w1
            · exact hrule_of_cov1 s' hs'S hvas' ⟨sb, Or.inr (Or.inr rfl),
                Or.inr (Or.inl (by
                  have hw0_A : w0 ∉ G.neighborFinset u ∩ C1 := fun h => hw0_s (Or.inl h)
                  have h0_S2 := hw_S_ge2 w0 hw0K3 hw0_A
                  by_contra hno
                  have hsub : G.neighborFinset w0 ∩ S ⊆ {sb} := fun w hw => by
                    have h0w := (G.mem_neighborFinset w0 w).mp (Finset.mem_inter.mp hw).1
                    have hwS := (Finset.mem_inter.mp hw).2
                    rw [hSeq3] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
                    rcases hwS with rfl | rfl | rfl
                    · exact absurd h0w.symm (fun h => hw0_s (Or.inr h))
                    · exact absurd h0w.symm hno
                    · simp
                  have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton sb); omega)),
                hw1_s'.imp id Or.inl⟩
            · -- `¬(s' ~ w1)` and `¬(s ~ w0)`: `s` misses `{w0, ...}`, wait if `s ~ w1`? If `s ~ w1`, `(va, s)` covers `sb, w1` and misses only `w0`!
              have hw1_A : w1 ∉ G.neighborFinset u ∩ C1 := fun h => hw1_s' (Or.inl h)
              have h1_S2 := hw_S_ge2 w1 hw1K3 hw1_A
              have hw1_s : G.Adj s w1 := by
                by_contra hno
                have hsub : G.neighborFinset w1 ∩ S ⊆ {sb} := fun w hw => by
                  have h1w := (G.mem_neighborFinset w1 w).mp (Finset.mem_inter.mp hw).1
                  have hwS := (Finset.mem_inter.mp hw).2
                  rw [hSeq3] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
                  rcases hwS with rfl | rfl | rfl
                  · exact absurd h1w.symm hno
                  · exact absurd h1w.symm (fun h => hw1_s' (Or.inr h))
                  · simp
                have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton sb); omega
              exact hrule_of_cov1 s hsS hvas ⟨w0, Or.inr (Or.inl hssb), Or.inr (Or.inr rfl), Or.inr (Or.inl hw1_s)⟩
        · by_cases hs'sb : G.Adj s' sb
          · by_cases hw0_s' : w0 ∈ G.neighborFinset u ∩ C1 ∨ G.Adj s' w0
            · exact hrule_of_cov1 s' hs'S hvas' ⟨w1, Or.inr (Or.inl hs'sb), hw0_s'.imp id Or.inl, Or.inr (Or.inr rfl)⟩
            · have hw0_A : w0 ∉ G.neighborFinset u ∩ C1 := fun h => hw0_s' (Or.inl h)
              have h0_S2 := hw_S_ge2 w0 hw0K3 hw0_A
              have hw0_s : G.Adj s w0 := by
                by_contra hno
                have hsub : G.neighborFinset w0 ∩ S ⊆ {sb} := fun w hw => by
                  have h0w := (G.mem_neighborFinset w0 w).mp (Finset.mem_inter.mp hw).1
                  have hwS := (Finset.mem_inter.mp hw).2
                  rw [hSeq3] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
                  rcases hwS with rfl | rfl | rfl
                  · exact absurd h0w.symm hno
                  · exact absurd h0w.symm (fun h => hw0_s' (Or.inr h))
                  · simp
                have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton sb); omega
              by_cases hw1_s : w1 ∈ G.neighborFinset u ∩ C1 ∨ G.Adj s w1
              · exact hrule_of_cov1 s hsS hvas ⟨sb, Or.inr (Or.inr rfl), Or.inr (Or.inl hw0_s), hw1_s.imp id Or.inl⟩
              · have hw1_A : w1 ∉ G.neighborFinset u ∩ C1 := fun h => hw1_s (Or.inl h)
                have h1_S2 := hw_S_ge2 w1 hw1K3 hw1_A
                have hw1_s' : G.Adj s' w1 := by
                  by_contra hno
                  have hsub : G.neighborFinset w1 ∩ S ⊆ {sb} := fun w hw => by
                    have h1w := (G.mem_neighborFinset w1 w).mp (Finset.mem_inter.mp hw).1
                    have hwS := (Finset.mem_inter.mp hw).2
                    rw [hSeq3] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
                    rcases hwS with rfl | rfl | rfl
                    · exact absurd h1w.symm (fun h => hw1_s (Or.inr h))
                    · exact absurd h1w.symm hno
                    · simp
                  have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton sb); omega
                exact hrule_of_cov1 s' hs'S hvas' ⟨w0, Or.inr (Or.inl hs'sb), Or.inr (Or.inr rfl), Or.inr (Or.inl hw1_s')⟩
          · -- `sb ∉ A`, `¬(s ~ sb)`, `¬(s' ~ sb)`: check if `(va, s)` or `(va, s')` covers BOTH `w0, w1`!
            by_cases hcov_s : (w0 ∈ G.neighborFinset u ∩ C1 ∨ G.Adj s w0) ∧ (w1 ∈ G.neighborFinset u ∩ C1 ∨ G.Adj s w1)
            · exact hrule_of_cov1 s hsS hvas ⟨sb, Or.inr (Or.inr rfl), hcov_s.1.imp id Or.inl, hcov_s.2.imp id Or.inl⟩
            · by_cases hcov_s' : (w0 ∈ G.neighborFinset u ∩ C1 ∨ G.Adj s' w0) ∧ (w1 ∈ G.neighborFinset u ∩ C1 ∨ G.Adj s' w1)
              · exact hrule_of_cov1 s' hs'S hvas' ⟨sb, Or.inr (Or.inr rfl), hcov_s'.1.imp id Or.inl, hcov_s'.2.imp id Or.inl⟩
              · exfalso
                -- Neither `s` nor `s'` covers both `w0, w1` -> `w0 ∉ A, w1 ∉ A` and one hits `{s, sb}`, the other `{s', sb}`, and `G.Adj w0 w1`!
                have hw0A : w0 ∉ G.neighborFinset u ∩ C1 := by
                  intro hw0A
                  by_cases hw1A : w1 ∈ G.neighborFinset u ∩ C1
                  · exact hcov_s ⟨Or.inl hw0A, Or.inl hw1A⟩
                  · have h1 := hw_S_ge2 w1 hw1K3 hw1A
                    by_cases h1s : G.Adj s w1
                    · exact hcov_s ⟨Or.inl hw0A, Or.inr h1s⟩
                    · have h1s' : G.Adj s' w1 := by
                        by_contra hno
                        have hsub : G.neighborFinset w1 ∩ S ⊆ {sb} := fun w hw => by
                          have hw1w := (G.mem_neighborFinset w1 w).mp (Finset.mem_inter.mp hw).1
                          have hwS := (Finset.mem_inter.mp hw).2
                          rw [hSeq3] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
                          rcases hwS with rfl | rfl | rfl
                          · exact absurd hw1w.symm h1s
                          · exact absurd hw1w.symm hno
                          · simp
                        have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton sb); omega
                      exact hcov_s' ⟨Or.inl hw0A, Or.inr h1s'⟩
                have hw1A : w1 ∉ G.neighborFinset u ∩ C1 := by
                  intro hw1A
                  have h0 := hw_S_ge2 w0 hw0K3 hw0A
                  by_cases h0s : G.Adj s w0
                  · exact hcov_s ⟨Or.inr h0s, Or.inl hw1A⟩
                  · have h0s' : G.Adj s' w0 := by
                      by_contra hno
                      have hsub : G.neighborFinset w0 ∩ S ⊆ {sb} := fun w hw => by
                        have hw0w := (G.mem_neighborFinset w0 w).mp (Finset.mem_inter.mp hw).1
                        have hwS := (Finset.mem_inter.mp hw).2
                        rw [hSeq3] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
                        rcases hwS with rfl | rfl | rfl
                        · exact absurd hw0w.symm h0s
                        · exact absurd hw0w.symm hno
                        · simp
                      have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton sb); omega
                    exact hcov_s' ⟨Or.inr h0s', Or.inl hw1A⟩
                have h0_S2 := hw_S_ge2 w0 hw0K3 hw0A
                have h1_S2 := hw_S_ge2 w1 hw1K3 hw1A
                have hno_both_s : ¬ (G.Adj s w0 ∧ G.Adj s w1) := fun h => hcov_s ⟨Or.inr h.1, Or.inr h.2⟩
                have hno_both_s' : ¬ (G.Adj s' w0 ∧ G.Adj s' w1) := fun h => hcov_s' ⟨Or.inr h.1, Or.inr h.2⟩
                have hw01_adj : G.Adj w0 w1 := by
                  have hd0 := (resid_degC_bounds hres hw0C).2.2.1 hw0A
                  have hsp0 := fiber_deg_split hSsub hK3sub hK3cl hw0K3
                  have hS_le2 : (G.neighborFinset w0 ∩ S).card ≤ 2 := by
                    by_contra h3
                    have hSeq' : G.neighborFinset w0 ∩ S = S :=
                      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
                    have h0s := (G.mem_neighborFinset w0 s).mp (Finset.mem_inter.mp (hSeq' ▸ hsS)).1
                    have h0s' := (G.mem_neighborFinset w0 s').mp (Finset.mem_inter.mp (hSeq' ▸ hs'S)).1
                    by_cases h1s : G.Adj s w1
                    · exact hno_both_s ⟨h0s.symm, h1s⟩
                    · have h1s' : G.Adj s' w1 := by
                        by_contra hno
                        have hsub : G.neighborFinset w1 ∩ S ⊆ {sb} := fun w hw => by
                          have hw1w := (G.mem_neighborFinset w1 w).mp (Finset.mem_inter.mp hw).1
                          have hwS := (Finset.mem_inter.mp hw).2
                          rw [hSeq3] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
                          rcases hwS with rfl | rfl | rfl
                          · exact absurd hw1w.symm h1s
                          · exact absurd hw1w.symm hno
                          · simp
                        have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton sb); omega
                      exact hno_both_s' ⟨h0s'.symm, h1s'⟩
                  have hpos : 0 < (G.neighborFinset w0 ∩ K3).card := by omega
                  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
                  have h0x := (G.mem_neighborFinset w0 x).mp (Finset.mem_inter.mp hx).1
                  have hxK := (Finset.mem_inter.mp hx).2
                  rw [hK3eq] at hxK; simp only [Finset.mem_insert, Finset.mem_singleton] at hxK
                  rcases hxK with rfl | rfl
                  · exact absurd h0x (G.loopless.irrefl _)
                  · exact h0x
                have hw0_s_or_s' : G.Adj s w0 ∨ G.Adj s' w0 := by
                  by_contra hno; push Not at hno
                  have hsub : G.neighborFinset w0 ∩ S ⊆ {sb} := fun w hw => by
                    have h0w := (G.mem_neighborFinset w0 w).mp (Finset.mem_inter.mp hw).1
                    have hwS := (Finset.mem_inter.mp hw).2
                    rw [hSeq3] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
                    rcases hwS with rfl | rfl | rfl
                    · exact absurd h0w.symm hno.1
                    · exact absurd h0w.symm hno.2
                    · simp
                  have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton sb); omega
                rcases hw0_s_or_s' with hs0 | hs'0
                · have hs1_no : ¬ G.Adj s w1 := fun h => hno_both_s ⟨hs0, h⟩
                  have hs'1 : G.Adj s' w1 := by
                    by_contra hno
                    have hsub : G.neighborFinset w1 ∩ S ⊆ {sb} := fun w hw => by
                      have h1w := (G.mem_neighborFinset w1 w).mp (Finset.mem_inter.mp hw).1
                      have hwS := (Finset.mem_inter.mp hw).2
                      rw [hSeq3] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
                      rcases hwS with rfl | rfl | rfl
                      · exact absurd h1w.symm hs1_no
                      · exact absurd h1w.symm hno
                      · simp
                    have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton sb); omega
                  have hs'0_no : ¬ G.Adj s' w0 := fun h => hno_both_s' ⟨h, hs'1⟩
                  have hsb0 : G.Adj sb w0 := by
                    by_contra hno
                    have hsub : G.neighborFinset w0 ∩ S ⊆ {s} := fun w hw => by
                      have h0w := (G.mem_neighborFinset w0 w).mp (Finset.mem_inter.mp hw).1
                      have hwS := (Finset.mem_inter.mp hw).2
                      rw [hSeq3] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
                      rcases hwS with rfl | rfl | rfl
                      · simp
                      · exact absurd h0w.symm hs'0_no
                      · exact absurd h0w.symm hno
                    have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton s); omega
                  have hsb1 : G.Adj sb w1 := by
                    by_contra hno
                    have hsub : G.neighborFinset w1 ∩ S ⊆ {s'} := fun w hw => by
                      have h1w := (G.mem_neighborFinset w1 w).mp (Finset.mem_inter.mp hw).1
                      have hwS := (Finset.mem_inter.mp hw).2
                      rw [hSeq3] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
                      rcases hwS with rfl | rfl | rfl
                      · exact absurd h1w.symm hs1_no
                      · simp
                      · exact absurd h1w.symm hno
                    have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton s'); omega
                  exact k3_hw_opp hres hC1 hSsub hK3sub hHP hvaCS hvbCS hvcCS hvab hvac hvbc
                    hsS hs'S hsbS hss' hs_sb hs'_sb hSeq3 huva hvas hvas' hvasb_no hsb_A hssb hs'sb
                    hCS_eq hw_nva hvbS2 hvcS2 hw0K3 hw1K3 hw01 hw01_adj
                    (fun w hw => by rw [hK3eq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; exact hw)
                    hs0 hs'1 hsb0 hsb1
                · have hs'1_no : ¬ G.Adj s' w1 := fun h => hno_both_s' ⟨hs'0, h⟩
                  have hs1 : G.Adj s w1 := by
                    by_contra hno
                    have hsub : G.neighborFinset w1 ∩ S ⊆ {sb} := fun w hw => by
                      have h1w := (G.mem_neighborFinset w1 w).mp (Finset.mem_inter.mp hw).1
                      have hwS := (Finset.mem_inter.mp hw).2
                      rw [hSeq3] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
                      rcases hwS with rfl | rfl | rfl
                      · exact absurd h1w.symm hno
                      · exact absurd h1w.symm hs'1_no
                      · simp
                    have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton sb); omega
                  have hs0_no : ¬ G.Adj s w0 := fun h => hno_both_s ⟨h, hs1⟩
                  have hsb1 : G.Adj sb w1 := by
                    by_contra hno
                    have hsub : G.neighborFinset w1 ∩ S ⊆ {s} := fun w hw => by
                      have h1w := (G.mem_neighborFinset w1 w).mp (Finset.mem_inter.mp hw).1
                      have hwS := (Finset.mem_inter.mp hw).2
                      rw [hSeq3] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
                      rcases hwS with rfl | rfl | rfl
                      · simp
                      · exact absurd h1w.symm hs'1_no
                      · exact absurd h1w.symm hno
                    have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton s); omega
                  have hsb0 : G.Adj sb w0 := by
                    by_contra hno
                    have hsub : G.neighborFinset w0 ∩ S ⊆ {s'} := fun w hw => by
                      have h0w := (G.mem_neighborFinset w0 w).mp (Finset.mem_inter.mp hw).1
                      have hwS := (Finset.mem_inter.mp hw).2
                      rw [hSeq3] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
                      rcases hwS with rfl | rfl | rfl
                      · exact absurd h0w.symm hs0_no
                      · simp
                      · exact absurd h0w.symm hno
                    have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton s'); omega
                  exact k3_hw_opp hres hC1 hSsub hK3sub hHP hvaCS hvbCS hvcCS hvab hvac hvbc
                    hsS hs'S hsbS hss' hs_sb hs'_sb hSeq3 huva hvas hvas' hvasb_no hsb_A hssb hs'sb
                    hCS_eq hw_nva hvbS2 hvcS2 hw1K3 hw0K3 hw01.symm hw01_adj.symm
                    (fun w hw => by
                      rw [hK3eq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                      rcases hw with rfl | rfl <;> [exact Or.inr rfl; exact Or.inl rfl])
                    hs1 hs'0 hsb1 hsb0
  have hCS_mem : ∀ v ∈ C1 \ S, v = v0 ∨ v = v1 ∨ v = v2 ∨ v ∈ K3 := fun v hv => by
    rw [← hunion] at hv
    rcases Finset.mem_union.mp hv with hv012 | hv3
    · rcases Finset.mem_union.mp hv012 with hv01' | hv2'
      · rcases Finset.mem_union.mp hv01' with hv0' | hv1'
        · rw [hK0eq, Finset.mem_singleton] at hv0'; exact Or.inl hv0'
        · rw [hK1eq, Finset.mem_singleton] at hv1'; exact Or.inr (Or.inl hv1')
      · rw [hK2eq, Finset.mem_singleton] at hv2'; exact Or.inr (Or.inr (Or.inl hv2'))
    · exact Or.inr (Or.inr (Or.inr hv3))
  by_cases hv0A : v0 ∈ G.neighborFinset u ∩ C1
  · exact hcaseA v0 v1 v2 hv0A hv0CS hv1CS hv2CS hv01 hv02 hv12 hw_not_single
      hCS_mem hv0S.2 hv1S.1 hv1S.2 hv2S.1 hv2S.2
  · by_cases hv1A : v1 ∈ G.neighborFinset u ∩ C1
    · exact hcaseA v1 v0 v2 hv1A hv1CS hv0CS hv2CS hv01.symm hv12 hv02
        (fun w hw => ⟨(hw_not_single w hw).2.1, (hw_not_single w hw).1, (hw_not_single w hw).2.2⟩)
        (fun v hv => by rcases hCS_mem v hv with h | h | h | h <;> tauto)
        hv1S.2 hv0S.1 hv0S.2 hv2S.1 hv2S.2
    · by_cases hv2A : v2 ∈ G.neighborFinset u ∩ C1
      · exact hcaseA v2 v0 v1 hv2A hv2CS hv0CS hv1CS hv02.symm hv12.symm hv01
          (fun w hw => ⟨(hw_not_single w hw).2.2, (hw_not_single w hw).1, (hw_not_single w hw).2.1⟩)
          (fun v hv => by rcases hCS_mem v hv with h | h | h | h <;> tauto)
          hv2S.2 hv0S.1 hv0S.2 hv1S.1 hv1S.2
      · -- Case 3B: `v0, v1, v2 ∉ A`, so `∀ s ∈ S, G.Adj v_i s`!
        have hv0_all : ∀ s ∈ S, G.Adj v0 s := hv0S.1 hv0A
        have hv1_all : ∀ s ∈ S, G.Adj v1 s := hv1S.1 hv1A
        have hv2_all : ∀ s ∈ S, G.Adj v2 s := hv2S.1 hv2A
        by_cases hSA : (S ∩ (G.neighborFinset u ∩ C1)).Nonempty
        · obtain ⟨s, hs_in⟩ := hSA
          obtain ⟨hsS, hsA⟩ := Finset.mem_inter.mp hs_in
          have hsC := hSsub hsS
          have hus := (G.mem_neighborFinset u s).mp (Finset.mem_inter.mp hsA).1
          have hrule_of_s : ∀ s' ∈ S, s' ∈ G.neighborFinset u ∩ C1 →
              (∃ bad : V, (w0 ∈ G.neighborFinset u ∩ C1 ∨ G.Adj s' w0 ∨ w0 = bad) ∧
                (w1 ∈ G.neighborFinset u ∩ C1 ∨ G.Adj s' w1 ∨ w1 = bad)) →
              RuleC_loc G u C1 := by
            intro s' hs'S hs'A ⟨bad, hw0c, hw1c⟩
            have hus' := (G.mem_neighborFinset u s').mp (Finset.mem_inter.mp hs'A).1
            refine ruleC_loc_of_miss_le1 hC1 (hSsub hs'S) hv0C hus' (hv0_all s' hs'S).symm bad (fun v hvC hvbad => ?_)
            by_cases hvA : v ∈ G.neighborFinset u ∩ C1
            · exact Or.inl hvA
            · by_cases hvS : v ∈ S
              · exact Or.inr (Or.inr (hv0_all v hvS))
              · rcases hCS_mem v (Finset.mem_sdiff.mpr ⟨hvC, hvS⟩) with rfl | rfl | rfl | hvK3
                · exact Or.inr (Or.inl (hv0_all s' hs'S).symm)
                · exact Or.inr (Or.inl (hv1_all s' hs'S).symm)
                · exact Or.inr (Or.inl (hv2_all s' hs'S).symm)
                · rw [hK3eq] at hvK3; simp only [Finset.mem_insert, Finset.mem_singleton] at hvK3
                  rcases hvK3 with rfl | rfl
                  · rcases hw0c with h | h | h
                    · exact Or.inl h
                    · exact Or.inr (Or.inl h)
                    · exact absurd h hvbad
                  · rcases hw1c with h | h | h
                    · exact Or.inl h
                    · exact Or.inr (Or.inl h)
                    · exact absurd h hvbad
          by_cases hw0_s : w0 ∈ G.neighborFinset u ∩ C1 ∨ G.Adj s w0
          · exact hrule_of_s s hsS hsA ⟨w1, hw0_s.imp id Or.inl, Or.inr (Or.inr rfl)⟩
          · by_cases hw1_s : w1 ∈ G.neighborFinset u ∩ C1 ∨ G.Adj s w1
            · exact hrule_of_s s hsS hsA ⟨w0, Or.inr (Or.inr rfl), hw1_s.imp id Or.inl⟩
            · have hw0A : w0 ∉ G.neighborFinset u ∩ C1 := fun h => hw0_s (Or.inl h)
              have hw1A : w1 ∉ G.neighborFinset u ∩ C1 := fun h => hw1_s (Or.inl h)
              have hA_sub_S : G.neighborFinset u ∩ C1 ⊆ S := fun v hv => by
                by_contra hvS
                rcases hCS_mem v (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hv).2, hvS⟩) with rfl | rfl | rfl | hvK3
                · exact hv0A hv
                · exact hv1A hv
                · exact hv2A hv
                · rw [hK3eq] at hvK3; simp only [Finset.mem_insert, Finset.mem_singleton] at hvK3
                  rcases hvK3 with rfl | rfl <;> [exact hw0A hv; exact hw1A hv]
              have hS_er_pos : 0 < ((G.neighborFinset u ∩ C1).erase s).card := by
                rw [Finset.card_erase_of_mem hsA]; omega
              obtain ⟨s', hs'er⟩ := Finset.card_pos.mp hS_er_pos
              have hs's : s' ≠ s := (Finset.mem_erase.mp hs'er).1
              have hs'A : s' ∈ G.neighborFinset u ∩ C1 := (Finset.mem_erase.mp hs'er).2
              have hs'S : s' ∈ S := hA_sub_S hs'A
              have h0_S2 := hw_S_ge2 w0 hw0K3 hw0A
              have h1_S2 := hw_S_ge2 w1 hw1K3 hw1A
              have hS_er_card : (S.erase s).card = 2 := by rw [Finset.card_erase_of_mem hsS, hS3]
              have hw0_hit : G.Adj s' w0 := by
                have hsub : G.neighborFinset w0 ∩ S ⊆ S.erase s := fun w hw =>
                  Finset.mem_erase.mpr ⟨fun h => hw0_s (Or.inr (h ▸ ((G.mem_neighborFinset w0 w).mp (Finset.mem_inter.mp hw).1).symm)),
                    (Finset.mem_inter.mp hw).2⟩
                have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
                exact ((G.mem_neighborFinset w0 s').mp (Finset.mem_inter.mp (heq ▸ Finset.mem_erase.mpr ⟨hs's, hs'S⟩)).1).symm
              have hw1_hit : G.Adj s' w1 := by
                have hsub : G.neighborFinset w1 ∩ S ⊆ S.erase s := fun w hw =>
                  Finset.mem_erase.mpr ⟨fun h => hw1_s (Or.inr (h ▸ ((G.mem_neighborFinset w1 w).mp (Finset.mem_inter.mp hw).1).symm)),
                    (Finset.mem_inter.mp hw).2⟩
                have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
                exact ((G.mem_neighborFinset w1 s').mp (Finset.mem_inter.mp (heq ▸ Finset.mem_erase.mpr ⟨hs's, hs'S⟩)).1).symm
              exact hrule_of_s s' hs'S hs'A ⟨u, Or.inr (Or.inl hw0_hit), Or.inr (Or.inl hw1_hit)⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hSA
          have hS_notA : ∀ s ∈ S, s ∉ G.neighborFinset u ∩ C1 := fun s hs hA =>
            Finset.notMem_empty s (hSA ▸ Finset.mem_inter.mpr ⟨hs, hA⟩)
          have hA_sub_K3 : G.neighborFinset u ∩ C1 ⊆ K3 := fun v hv => by
            by_cases hvS : v ∈ S
            · exact absurd hv (hS_notA v hvS)
            · rcases hCS_mem v (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hv).2, hvS⟩) with rfl | rfl | rfl | hvK3
              · exact absurd hv hv0A
              · exact absurd hv hv1A
              · exact absurd hv hv2A
              · exact hvK3
          have hAK3_eq : G.neighborFinset u ∩ C1 = K3 :=
            Finset.eq_of_subset_of_card_le hA_sub_K3 (by omega)
          have hw0A : w0 ∈ G.neighborFinset u ∩ C1 := hAK3_eq ▸ hw0K3
          have hw1A : w1 ∈ G.neighborFinset u ∩ C1 := hAK3_eq ▸ hw1K3
          by_cases hw01_adj : G.Adj w0 w1
          · exfalso
            have h1_S1 := hw_S_ge1 w1 hw1K3
            obtain ⟨s, hs_in⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset w1 ∩ S).card)
            have hw1s : G.Adj w1 s := (G.mem_neighborFinset w1 s).mp (Finset.mem_inter.mp hs_in).1
            have hsS := (Finset.mem_inter.mp hs_in).2
            have hS_er2 : (S.erase s).card = 2 := by rw [Finset.card_erase_of_mem hsS, hS3]
            obtain ⟨s', s'', hs's'', hSer_eq⟩ := Finset.card_eq_two.mp hS_er2
            have hs'er : s' ∈ S.erase s := hSer_eq ▸ Finset.mem_insert_self s' _
            have hs''er : s'' ∈ S.erase s := hSer_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s'')
            have hs's : s' ≠ s := (Finset.mem_erase.mp hs'er).1
            have hs''s : s'' ≠ s := (Finset.mem_erase.mp hs''er).1
            have hs'S : s' ∈ S := (Finset.mem_erase.mp hs'er).2
            have hs''S : s'' ∈ S := (Finset.mem_erase.mp hs''er).2
            let q : Fin 4 → V := ![w0, w1, s, v0]
            let p : Fin 4 → V := ![s', v1, s'', v2]
            have hC1_disj_s : ∀ {x y : V}, x ∈ C1 \ S → y ∈ S → x ≠ y := fun hx hy h =>
              (Finset.mem_sdiff.mp hx).2 (h ▸ hy)
            have hqinj : Function.Injective q := fun i j hij => by
              fin_cases i <;> fin_cases j <;> dsimp [q] at hij
              all_goals first
                | rfl
                | exact absurd hij hw01 | exact absurd hij.symm hw01
                | exact absurd hij (hw_not_single w0 hw0K3).1 | exact absurd hij.symm (hw_not_single w0 hw0K3).1
                | exact absurd hij (hw_not_single w1 hw1K3).1 | exact absurd hij.symm (hw_not_single w1 hw1K3).1
                | exact absurd hij (hC1_disj_s hw0CS hsS) | exact absurd hij.symm (hC1_disj_s hw0CS hsS)
                | exact absurd hij (hC1_disj_s hw1CS hsS) | exact absurd hij.symm (hC1_disj_s hw1CS hsS)
                | exact absurd hij (hC1_disj_s hv0CS hsS).symm | exact absurd hij.symm (hC1_disj_s hv0CS hsS).symm
            have hpinj : Function.Injective p := fun i j hij => by
              fin_cases i <;> fin_cases j <;> dsimp [p] at hij
              all_goals first
                | rfl
                | exact absurd hij hs's'' | exact absurd hij.symm hs's''
                | exact absurd hij hv12 | exact absurd hij.symm hv12
                | exact absurd hij (hC1_disj_s hv1CS hs'S).symm | exact absurd hij.symm (hC1_disj_s hv1CS hs'S).symm
                | exact absurd hij (hC1_disj_s hv2CS hs'S).symm | exact absurd hij.symm (hC1_disj_s hv2CS hs'S).symm
                | exact absurd hij (hC1_disj_s hv1CS hs''S) | exact absurd hij.symm (hC1_disj_s hv1CS hs''S)
                | exact absurd hij (hC1_disj_s hv2CS hs''S).symm | exact absurd hij.symm (hC1_disj_s hv2CS hs''S).symm
            have hdisj_qp : ∀ i j : Fin 4, q i ≠ p j := fun i j => by
              fin_cases i <;> fin_cases j <;> dsimp [q, p]
              all_goals first
                | exact hC1_disj_s hw0CS hs'S | exact (hw_not_single w0 hw0K3).2.1
                | exact hC1_disj_s hw0CS hs''S | exact (hw_not_single w0 hw0K3).2.2
                | exact hC1_disj_s hw1CS hs'S | exact (hw_not_single w1 hw1K3).2.1
                | exact hC1_disj_s hw1CS hs''S | exact (hw_not_single w1 hw1K3).2.2
                | exact hs's.symm | exact (hC1_disj_s hv1CS hsS).symm
                | exact hs''s.symm | exact (hC1_disj_s hv2CS hsS).symm
                | exact hC1_disj_s hv0CS hs'S | exact hv01
                | exact hC1_disj_s hv0CS hs''S | exact hv02
            exact hHP (hasHamPath_4_4 hC1 q hqinj
              (fun i => by fin_cases i <;> dsimp [q] <;> [exact hw0C; exact hw1C; exact hSsub hsS; exact hv0C])
              (by simpa [q] using (G.mem_neighborFinset u w0).mp (Finset.mem_inter.mp hw0A).1)
              (fun i => by fin_cases i <;> dsimp [q] <;> [exact hw01_adj; exact hw1s; exact (hv0_all s hsS).symm])
              p hpinj
              (fun j => by fin_cases j <;> dsimp [p] <;> [exact hSsub hs'S; exact hv1C; exact hSsub hs''S; exact hv2C])
              hdisj_qp (by simpa [q, p] using hv0_all s' hs'S)
              (fun j => by fin_cases j <;> dsimp [p] <;> [exact (hv1_all s' hs'S).symm; exact hv1_all s'' hs''S;
                exact (hv2_all s'' hs''S).symm]))
          · have hw_S2 : ∀ w ∈ K3, 2 ≤ (G.neighborFinset w ∩ S).card := fun w hw => by
              have hwC := (Finset.mem_sdiff.mp (hK3sub hw)).1
              have hd := (resid_degC_bounds hres hwC).1
              have hsp := fiber_deg_split hSsub hK3sub hK3cl hw
              have hK3_0 : G.neighborFinset w ∩ K3 = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
                have hwx := (G.mem_neighborFinset w x).mp (Finset.mem_inter.mp hx).1
                have hxK := (Finset.mem_inter.mp hx).2
                rw [hK3eq] at hxK; simp only [Finset.mem_insert, Finset.mem_singleton] at hxK
                rw [hK3eq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl <;> rcases hxK with rfl | rfl
                · exact absurd hwx (G.loopless.irrefl _)
                · exact absurd hwx hw01_adj
                · exact absurd hwx.symm hw01_adj
                · exact absurd hwx (G.loopless.irrefl _)
              rw [hK3_0, Finset.card_empty, zero_add] at hsp; omega
            have h0 := hw_S2 w0 hw0K3
            have h1 := hw_S2 w1 hw1K3
            have hinter : ((G.neighborFinset w0 ∩ S) ∩ (G.neighborFinset w1 ∩ S)).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]; intro hemp
              have hun : (G.neighborFinset w0 ∩ S) ∪ (G.neighborFinset w1 ∩ S) ⊆ S :=
                Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
              have hc := Finset.card_le_card hun
              rw [Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hemp), hS3] at hc; omega
            obtain ⟨s, hs⟩ := hinter
            obtain ⟨hs0, hs1⟩ := Finset.mem_inter.mp hs
            have hsS := (Finset.mem_inter.mp hs0).2
            have hw0s := (G.mem_neighborFinset w0 s).mp (Finset.mem_inter.mp hs0).1
            have hw1s := (G.mem_neighborFinset w1 s).mp (Finset.mem_inter.mp hs1).1
            have hremS : (S \ (G.neighborFinset w0 ∩ S)).card ≤ 1 := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right, hS3]; omega
            let bad := if h : (S \ (G.neighborFinset w0 ∩ S)).Nonempty then h.choose else u
            refine ruleC_loc_of_miss_le1 hC1 hw0C (hSsub hsS)
              ((G.mem_neighborFinset u w0).mp (Finset.mem_inter.mp hw0A).1) hw0s bad (fun v hvC hvbad => ?_)
            by_cases hvA : v ∈ G.neighborFinset u ∩ C1
            · exact Or.inl hvA
            · by_cases hvS : v ∈ S
              · by_cases hw0v : G.Adj w0 v
                · exact Or.inr (Or.inl hw0v)
                · exfalso
                  have hv_rem : v ∈ S \ (G.neighborFinset w0 ∩ S) :=
                    Finset.mem_sdiff.mpr ⟨hvS, fun h => hw0v ((G.mem_neighborFinset w0 v).mp (Finset.mem_inter.mp h).1)⟩
                  have hne : (S \ (G.neighborFinset w0 ∩ S)).Nonempty := ⟨v, hv_rem⟩
                  have hbad_eq : bad = hne.choose := dif_pos hne
                  have h1' : (S \ (G.neighborFinset w0 ∩ S)).card = 1 := by
                    have := Finset.card_pos.mpr hne; omega
                  obtain ⟨sbad, hsbad_eq⟩ := Finset.card_eq_one.mp h1'
                  exact hvbad ((Finset.mem_singleton.mp (hsbad_eq ▸ hv_rem)).trans
                    (hbad_eq.trans (Finset.mem_singleton.mp (hsbad_eq ▸ hne.choose_spec))).symm)
              · rcases hCS_mem v (Finset.mem_sdiff.mpr ⟨hvC, hvS⟩) with rfl | rfl | rfl | hvK3
                · exact Or.inr (Or.inr (hv0_all s hsS).symm)
                · exact Or.inr (Or.inr (hv1_all s hsS).symm)
                · exact Or.inr (Or.inr (hv2_all s hsS).symm)
                · rw [hK3eq] at hvK3; simp only [Finset.mem_insert, Finset.mem_singleton] at hvK3
                  rcases hvK3 with rfl | rfl
                  · exact Or.inl hw0A
                  · exact Or.inr (Or.inr hw1s.symm)

private lemma h10k_k3 {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S : Finset V} (hres : ResidHyps G z u C1)
    (hC1 : C1.card = 8) (hSsub : S ⊆ C1) (hS3 : S.card = 3)
    (f : {v : V // v ∈ C1 \ S} → Fin 4)
    (hf : Function.Surjective f)
    (hno : ∀ a b : {v : V // v ∈ C1 \ S}, G.Adj a.1 b.1 → f a = f b)
    (hHP : ¬ HasHamPathFromNuCellA G C1 u) :
    RuleC_loc G u C1 := by
  classical
  let F0 := h10CutFiber C1 S f 0
  let F1 := h10CutFiber C1 S f 1
  let F2 := h10CutFiber C1 S f 2
  let F3 := h10CutFiber C1 S f 3
  have hF0sub : F0 ⊆ C1 \ S := h10CutFiber_subset
  have hF1sub : F1 ⊆ C1 \ S := h10CutFiber_subset
  have hF2sub : F2 ⊆ C1 \ S := h10CutFiber_subset
  have hF3sub : F3 ⊆ C1 \ S := h10CutFiber_subset
  have h01 : Disjoint F0 F1 := h10CutFiber_disjoint (by decide)
  have h02 : Disjoint F0 F2 := h10CutFiber_disjoint (by decide)
  have h03 : Disjoint F0 F3 := h10CutFiber_disjoint (by decide)
  have h12 : Disjoint F1 F2 := h10CutFiber_disjoint (by decide)
  have h13 : Disjoint F1 F3 := h10CutFiber_disjoint (by decide)
  have h23 : Disjoint F2 F3 := h10CutFiber_disjoint (by decide)
  have hunion : F0 ∪ F1 ∪ F2 ∪ F3 = C1 \ S := by
    ext v; simp only [Finset.mem_union, F0, F1, F2, F3, mem_h10CutFiber]
    constructor
    · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      have : f ⟨v, h⟩ = 0 ∨ f ⟨v, h⟩ = 1 ∨ f ⟨v, h⟩ = 2 ∨ f ⟨v, h⟩ = 3 := by omega
      rcases this with heq | heq | heq | heq
      · exact Or.inl (Or.inl (Or.inl ⟨h, heq⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨h, heq⟩))
      · exact Or.inl (Or.inr ⟨h, heq⟩)
      · exact Or.inr ⟨h, heq⟩
  have hF0cl : ∀ v ∈ F0, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ F0 := fun v hv w hw hvw => by
    obtain ⟨hv', hfv⟩ := mem_h10CutFiber.mp hv
    exact mem_h10CutFiber.mpr ⟨hw, (hno ⟨v, hv'⟩ ⟨w, hw⟩ hvw).symm.trans hfv⟩
  have hF1cl : ∀ v ∈ F1, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ F1 := fun v hv w hw hvw => by
    obtain ⟨hv', hfv⟩ := mem_h10CutFiber.mp hv
    exact mem_h10CutFiber.mpr ⟨hw, (hno ⟨v, hv'⟩ ⟨w, hw⟩ hvw).symm.trans hfv⟩
  have hF2cl : ∀ v ∈ F2, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ F2 := fun v hv w hw hvw => by
    obtain ⟨hv', hfv⟩ := mem_h10CutFiber.mp hv
    exact mem_h10CutFiber.mpr ⟨hw, (hno ⟨v, hv'⟩ ⟨w, hw⟩ hvw).symm.trans hfv⟩
  have hF3cl : ∀ v ∈ F3, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ F3 := fun v hv w hw hvw => by
    obtain ⟨hv', hfv⟩ := mem_h10CutFiber.mp hv
    exact mem_h10CutFiber.mpr ⟨hw, (hno ⟨v, hv'⟩ ⟨w, hw⟩ hvw).symm.trans hfv⟩
  have hc0 : 1 ≤ F0.card := Finset.card_pos.mpr (h10CutFiber_nonempty_of_surj hf 0)
  have hc1 : 1 ≤ F1.card := Finset.card_pos.mpr (h10CutFiber_nonempty_of_surj hf 1)
  have hc2 : 1 ≤ F2.card := Finset.card_pos.mpr (h10CutFiber_nonempty_of_surj hf 2)
  have hc3 : 1 ≤ F3.card := Finset.card_pos.mpr (h10CutFiber_nonempty_of_surj hf 3)
  have hCS5 : (C1 \ S).card = 5 := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, hC1, hS3]
  have hsum : F0.card + F1.card + F2.card + F3.card = 5 := by
    rw [← Finset.card_union_of_disjoint h01,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h02, h12⟩),
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨h03, h13⟩, h23⟩),
        hunion, hCS5]
  rcases (by omega : F3.card = 2 ∨ F2.card = 2 ∨ F1.card = 2 ∨ F0.card = 2) with h2 | h2 | h2 | h2
  · exact h10k_k3_1112 hres hC1 hSsub hS3 hF0sub hF1sub hF2sub hF3sub h01 h02 h03 h12 h13 h23
      hunion hF0cl hF1cl hF2cl hF3cl (by omega) (by omega) (by omega) h2 hHP
  · exact h10k_k3_1112 hres hC1 hSsub hS3 hF0sub hF1sub hF3sub hF2sub h01 h03 h02 h13 h12 h23.symm
      (by rw [← hunion]; ext v; simp only [Finset.mem_union]; tauto)
      hF0cl hF1cl hF3cl hF2cl (by omega) (by omega) (by omega) h2 hHP
  · exact h10k_k3_1112 hres hC1 hSsub hS3 hF0sub hF2sub hF3sub hF1sub h02 h03 h01 h23 h12.symm h13.symm
      (by rw [← hunion]; ext v; simp only [Finset.mem_union]; tauto)
      hF0cl hF2cl hF3cl hF1cl (by omega) (by omega) (by omega) h2 hHP
  · exact h10k_k3_1112 hres hC1 hSsub hS3 hF1sub hF2sub hF3sub hF0sub h12 h13 h01.symm h23 h02.symm h03.symm
      (by rw [← hunion]; ext v; simp only [Finset.mem_union]; tauto)
      hF1cl hF2cl hF3cl hF0cl (by omega) (by omega) (by omega) h2 hHP

/-! ## Section 7 — `h10Kernel_proved : H10Kernel G z` -/

theorem h10Kernel_proved {G : SimpleGraph V} [DecidableRel G.Adj] {z : V} :
    H10Kernel G z := by
  classical
  intro u C1 hres hn10 hntough hHP
  have hC1 : C1.card = 8 := by have := resid_C1_card hres; omega
  have h_not_tough : ∃ (S_ind : Finset (C1 : Set V)), S_ind.Nonempty ∧
      ∃ f_ind : {w : (C1 : Set V) // w ∉ S_ind} → Fin (S_ind.card + 1),
        Function.Surjective f_ind ∧
        ∀ x y : {w : (C1 : Set V) // w ∉ S_ind}, (G.induce (C1 : Set V)).Adj x y → f_ind x = f_ind y := by
    by_contra hno; push Not at hno
    apply hntough
    intro S_ind hSne f_ind hsurj
    obtain ⟨x, y, hxy, hfne⟩ := hno S_ind hSne f_ind hsurj
    exact ⟨x, y, hxy, hfne⟩
  obtain ⟨S_ind, hSne, f_ind, hsurj_ind, hno_ind⟩ := h_not_tough
  let S : Finset V := S_ind.image Subtype.val
  have hSsub : S ⊆ C1 := fun v hv => by
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv; exact w.2
  have hScard : S.card = S_ind.card := Finset.card_image_of_injective S_ind Subtype.val_injective
  have hSpos : 1 ≤ S.card := hScard ▸ Finset.card_pos.mpr hSne
  have hS_le3 : S.card ≤ 3 := by
    have hcard_dom : Fintype.card {w : (C1 : Set V) // w ∉ S_ind} = 8 - S.card := by
      rw [Fintype.card_subtype_compl]; simp only [Finset.coe_sort_coe, Fintype.card_coe, hC1, hScard]
    have hle := Fintype.card_le_of_surjective f_ind hsurj_ind
    rw [Fintype.card_fin, hcard_dom] at hle; omega
  let toInd : {v : V // v ∈ C1 \ S} → {w : (C1 : Set V) // w ∉ S_ind} := fun v =>
    ⟨⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩, fun h =>
      (Finset.mem_sdiff.mp v.2).2 (Finset.mem_image_of_mem Subtype.val h)⟩
  have htoInd_bij : Function.Bijective toInd := by
    refine ⟨fun a b hab => Subtype.ext (congrArg (fun x => x.1.1) hab), fun b => ?_⟩
    have hbC : b.1.1 ∈ C1 := b.1.2
    have hbS : b.1.1 ∉ S := fun h => by
      obtain ⟨w, hwS, hwv⟩ := Finset.mem_image.mp h
      exact b.2 (Subtype.ext hwv.symm ▸ hwS)
    exact ⟨⟨b.1.1, Finset.mem_sdiff.mpr ⟨hbC, hbS⟩⟩, rfl⟩
  rcases (by omega : S.card = 1 ∨ S.card = 2 ∨ S.card = 3) with h1 | h2 | h3
  · let f : {v : V // v ∈ C1 \ S} → Fin 2 := fun v =>
      Fin.cast (by omega : S_ind.card + 1 = 2) (f_ind (toInd v))
    have hf : Function.Surjective f := fun k => by
      obtain ⟨x, hx⟩ := hsurj_ind (Fin.cast (by omega : 2 = S_ind.card + 1) k)
      obtain ⟨v, rfl⟩ := htoInd_bij.2 x
      exact ⟨v, Fin.ext (by simp [f, hx])⟩
    have hno : ∀ a b : {v : V // v ∈ C1 \ S}, G.Adj a.1 b.1 → f a = f b := fun a b hab => by
      have := hno_ind (toInd a) (toInd b) hab
      exact Fin.ext (by simp [f, this])
    exact h10k_k1 hres hC1 hSsub h1 f hf hno hHP
  · let f : {v : V // v ∈ C1 \ S} → Fin 3 := fun v =>
      Fin.cast (by omega : S_ind.card + 1 = 3) (f_ind (toInd v))
    have hf : Function.Surjective f := fun k => by
      obtain ⟨x, hx⟩ := hsurj_ind (Fin.cast (by omega : 3 = S_ind.card + 1) k)
      obtain ⟨v, rfl⟩ := htoInd_bij.2 x
      exact ⟨v, Fin.ext (by simp [f, hx])⟩
    have hno : ∀ a b : {v : V // v ∈ C1 \ S}, G.Adj a.1 b.1 → f a = f b := fun a b hab => by
      have := hno_ind (toInd a) (toInd b) hab
      exact Fin.ext (by simp [f, this])
    exact h10k_k2 hres hC1 hSsub h2 f hf hno hHP
  · let f : {v : V // v ∈ C1 \ S} → Fin 4 := fun v =>
      Fin.cast (by omega : S_ind.card + 1 = 4) (f_ind (toInd v))
    have hf : Function.Surjective f := fun k => by
      obtain ⟨x, hx⟩ := hsurj_ind (Fin.cast (by omega : 4 = S_ind.card + 1) k)
      obtain ⟨v, rfl⟩ := htoInd_bij.2 x
      exact ⟨v, Fin.ext (by simp [f, hx])⟩
    have hno : ∀ a b : {v : V // v ∈ C1 \ S}, G.Adj a.1 b.1 → f a = f b := fun a b hab => by
      have := hno_ind (toInd a) (toInd b) hab
      exact Fin.ext (by simp [f, this])
    exact h10k_k3 hres hC1 hSsub h3 f hf hno hHP

/-- **`h10L_proved : H10L G z`** unconditionally (`0 sorry`, `[propext, choice, Quot.sound]`). -/
theorem h10L_proved {G : SimpleGraph V} [DecidableRel G.Adj] {z : V} : H10L G z :=
  h10L_of_kernel h10Kernel_proved

end WOWII190
