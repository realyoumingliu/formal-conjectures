import WOWII190.R38_S3_PosaResid11
import WOWII190.BipartiteHam
import WOWII190.OreTraceable

/-!
# `R38_S3_PosaResid12.lean` — s3 wrap-up (session 12)

Work in progress.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. Ore Hamilton cycle on a finset -/

lemma hamCycle_of_ore_finset (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC3 : 3 ≤ C.card)
    (hOre : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ¬ G.Adj u v →
      C.card ≤ degC G C u + degC G C v) :
    ∃ f : Fin C.card → V, Function.Injective f ∧ (∀ i, f i ∈ C) ∧
      ∀ i : Fin C.card,
        G.Adj (f i) (f ⟨(i.1 + 1) % C.card, Nat.mod_lt _ (by omega)⟩) := by
  classical
  let H := G.induce (C : Set V)
  have hcard : Fintype.card (C : Set V) = C.card := Fintype.card_coe C
  have hdeg : ∀ x : (C : Set V), H.degree x = degC G C x.1 := by
    intro x; exact induce_degree_eq_degC C x
  have hOreH : ∀ u v : (C : Set V), u ≠ v → ¬ H.Adj u v →
      Fintype.card (C : Set V) ≤ H.degree u + H.degree v := by
    intro u v huv hna
    rw [hcard, hdeg u, hdeg v]
    refine hOre u.1 u.2 v.1 v.2 (fun h => huv (Subtype.ext h)) ?_
    intro hadj
    exact hna (SimpleGraph.induce_adj.mpr hadj)
  have hcard3 : 3 ≤ Fintype.card (C : Set V) := by rw [hcard]; exact hC3
  obtain ⟨cv⟩ := exists_hamCycle_of_ore H hcard3 hOreH
  let e : Fin C.card → Fin (Fintype.card (C : Set V)) := fun i => ⟨i.1, by rw [hcard]; exact i.2⟩
  refine ⟨fun i => (cv.f (e i)).1, ?_, ?_, ?_⟩
  · intro i j hij
    have hh : cv.f (e i) = cv.f (e j) := Subtype.ext hij
    have h2 := congrArg Fin.val (cv.inj hh)
    exact Fin.ext (by simpa [e] using h2)
  · intro i; exact (cv.f (e i)).2
  · intro i
    have hadj := cv.adj (e i)
    have hidx : (⟨((e i).1 + 1) % Fintype.card (C : Set V),
        Nat.mod_lt _ (by rw [hcard]; omega)⟩ : Fin (Fintype.card (C : Set V))) =
        e ⟨(i.1 + 1) % C.card, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      simp only [e]
      rw [hcard]
    rw [hidx] at hadj
    exact SimpleGraph.induce_adj.mp hadj

/-! ## 2. A Hamilton cycle on a finset gives `HamFromStart` everywhere -/

lemma hamFromStart_of_hamCycleSet (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V)
    (hpos : 0 < C.card)
    (f : Fin C.card → V) (hinj : Function.Injective f) (hsub : ∀ i, f i ∈ C)
    (hadj : ∀ i : Fin C.card,
      G.Adj (f i) (f ⟨(i.1 + 1) % C.card, Nat.mod_lt _ hpos⟩))
    (a : V) (ha : a ∈ C) : HamFromStart G C a := by
  have himg : Finset.univ.image f ⊆ C := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩; exact hsub i
  have hcardimg : (Finset.univ.image f).card = C.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have heq : Finset.univ.image f = C := Finset.eq_of_subset_of_card_le himg (by omega)
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (heq ▸ ha)
  let g : Fin (C.card - 1 + 1) → V := fun t =>
    if h : t.1 + j.1 < C.card then f ⟨t.1 + j.1, h⟩
    else f ⟨t.1 + j.1 - C.card, by omega⟩
  have hginj : Function.Injective g := by
    intro s t hst
    simp only [g] at hst
    split_ifs at hst with hs ht
    · have h := congrArg Fin.val (hinj hst); simp only at h; exact Fin.ext (by omega)
    · have h := congrArg Fin.val (hinj hst); simp only at h; omega
    · have h := congrArg Fin.val (hinj hst); simp only at h; omega
    · have h := congrArg Fin.val (hinj hst); simp only at h; exact Fin.ext (by omega)
  have hgadj : ∀ t : Fin (C.card - 1), G.Adj (g t.castSucc) (g t.succ) := by
    intro t
    have ht : t.1 < C.card - 1 := t.2
    simp only [g, Fin.val_castSucc, Fin.val_succ]
    by_cases h1 : t.1 + j.1 < C.card
    · by_cases h2 : t.1 + 1 + j.1 < C.card
      · rw [dif_pos h1, dif_pos h2]
        have had := hadj ⟨t.1 + j.1, h1⟩
        have hidx : (⟨((⟨t.1 + j.1, h1⟩ : Fin C.card).1 + 1) % C.card,
            Nat.mod_lt _ hpos⟩ : Fin C.card) = ⟨t.1 + 1 + j.1, h2⟩ := by
          apply Fin.ext
          show ((t.1 + j.1) + 1) % C.card = t.1 + 1 + j.1
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hidx] at had
        exact had
      · have heq1 : t.1 + 1 + j.1 = C.card := by omega
        rw [dif_pos h1, dif_neg h2]
        have had := hadj ⟨t.1 + j.1, h1⟩
        have hidx : (⟨((⟨t.1 + j.1, h1⟩ : Fin C.card).1 + 1) % C.card,
            Nat.mod_lt _ hpos⟩ : Fin C.card) = ⟨t.1 + 1 + j.1 - C.card, by omega⟩ := by
          apply Fin.ext
          show ((t.1 + j.1) + 1) % C.card = t.1 + 1 + j.1 - C.card
          rw [show (t.1 + j.1) + 1 = C.card by omega, Nat.mod_self]
          omega
        rw [hidx] at had
        exact had
    · have h2 : ¬ (t.1 + 1 + j.1 < C.card) := by omega
      rw [dif_neg h1, dif_neg h2]
      have had := hadj ⟨t.1 + j.1 - C.card, by omega⟩
      have hidx : (⟨((⟨t.1 + j.1 - C.card, by omega⟩ : Fin C.card).1 + 1) % C.card,
          Nat.mod_lt _ hpos⟩ : Fin C.card) = ⟨t.1 + 1 + j.1 - C.card, by omega⟩ := by
        apply Fin.ext
        show ((t.1 + j.1 - C.card) + 1) % C.card = t.1 + 1 + j.1 - C.card
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hidx] at had
      exact had
  have hgsub : ∀ i, g i ∈ C := by
    intro i
    simp only [g]
    split_ifs with h
    · exact hsub ⟨i.1 + j.1, h⟩
    · exact hsub ⟨i.1 + j.1 - C.card, by omega⟩
  have hg0 : g 0 = a := by
    have h0 : (0 : Fin (C.card - 1 + 1)).1 + j.1 < C.card := by
      simp only [Fin.val_zero, Nat.zero_add]; exact j.2
    simp only [g, dif_pos h0]
    have hidx : (⟨(0 : Fin (C.card - 1 + 1)).1 + j.1, h0⟩ : Fin C.card) = j := by
      apply Fin.ext; simp only [Fin.val_zero, Nat.zero_add]
    rw [hidx, hj]
  have hcov : ∀ v ∈ C, ∃ i, g i = v := by
    intro v hv
    have himg2 : Finset.univ.image g ⊆ C := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩; exact hgsub i
    have hcard2 : (Finset.univ.image g).card = C.card := by
      rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
      omega
    have heq2 : Finset.univ.image g = C := Finset.eq_of_subset_of_card_le himg2 (by omega)
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (heq2 ▸ hv)
    exact ⟨i, hi⟩
  exact ⟨⟨g, hginj, hgadj⟩, hgsub, hcov, hg0⟩


/-! ## 3. Prepending a vertex to a covering path (general cardinality) -/

lemma hamFromStart_prepend_gen {G : SimpleGraph V} [DecidableRel G.Adj]
    (C1 : Finset V) (a w : V) (hcard2 : 2 ≤ C1.card) (ha : a ∈ C1)
    (haw : G.Adj a w) (h : HamFromStart G (C1.erase a) w) :
    HamFromStart G C1 a := by
  obtain ⟨P, hPsub, hPcov, hP0⟩ := h
  have hce : (C1.erase a).card = C1.card - 1 := Finset.card_erase_of_mem ha
  have hk : (C1.erase a).card - 1 = C1.card - 2 := by omega
  let P2 : PathVec G (C1.card - 2) := pathVecCongr hk P
  have hP2sub : ∀ i, P2.f i ∈ C1.erase a := by
    intro i
    exact hPsub ⟨i.1, by omega⟩
  have hP20 : P2.f 0 = w := by
    have h0 : P2.f 0 = P.f 0 := by simp [P2, pathVecCongr]
    rw [h0, hP0]
  let g : Fin (C1.card - 1 + 1) → V := fun t =>
    if t.1 = 0 then a else P2.f ⟨t.1 - 1, by omega⟩
  have hginj : Function.Injective g := by
    intro s t hst
    by_cases hs : s.1 = 0 <;> by_cases ht : t.1 = 0
    · apply Fin.ext; omega
    · simp only [g, hs, ht, if_true, if_false] at hst
      exact absurd hst.symm (Finset.mem_erase.mp (hP2sub ⟨t.1 - 1, by omega⟩)).1
    · simp only [g, hs, ht, if_true, if_false] at hst
      exact absurd hst (Finset.mem_erase.mp (hP2sub ⟨s.1 - 1, by omega⟩)).1
    · simp only [g, hs, ht, if_true, if_false] at hst
      have hin := P2.inj hst
      have hv := congrArg Fin.val hin
      simp only at hv
      apply Fin.ext
      omega
  have hgadj : ∀ i : Fin (C1.card - 1), G.Adj (g i.castSucc) (g i.succ) := by
    intro i
    by_cases hi : i.1 = 0
    · have hc : (i.castSucc : Fin (C1.card - 1 + 1)).1 = 0 := by
        simp [Fin.val_castSucc, hi]
      have hs1 : (i.succ : Fin (C1.card - 1 + 1)).1 = 1 := by
        simp [Fin.val_succ, hi]
      have hgc : g i.castSucc = a := by
        simp only [g]; rw [if_pos hc]
      have hgs : g i.succ = w := by
        simp only [g]
        rw [if_neg (by omega : ¬ (i.succ : Fin (C1.card - 1 + 1)).1 = 0)]
        have hidx : (⟨(i.succ : Fin (C1.card - 1 + 1)).1 - 1, by omega⟩ : Fin (C1.card - 2 + 1)) = 0 := by
          apply Fin.ext; simp only [Fin.val_mk, Fin.val_zero]; omega
        rw [hidx, hP20]
      rw [hgc, hgs]; exact haw
    · have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero hi
      have hc : (i.castSucc : Fin (C1.card - 1 + 1)).1 = i.1 := by simp [Fin.val_castSucc]
      have hs1 : (i.succ : Fin (C1.card - 1 + 1)).1 = i.1 + 1 := by simp [Fin.val_succ]
      have hgc : g i.castSucc = P2.f ⟨i.1 - 1, by omega⟩ := by
        simp only [g]
        rw [if_neg (by omega : ¬ (i.castSucc : Fin (C1.card - 1 + 1)).1 = 0)]
        congr 1
      have hgs : g i.succ = P2.f ⟨i.1, by omega⟩ := by
        simp only [g]
        rw [if_neg (by omega : ¬ (i.succ : Fin (C1.card - 1 + 1)).1 = 0)]
        congr 1
      rw [hgc, hgs]
      have hadj := P2.adj ⟨i.1 - 1, by omega⟩
      have e1 : (⟨i.1 - 1, by omega⟩ : Fin (C1.card - 2)).castSucc =
          (⟨i.1 - 1, by omega⟩ : Fin (C1.card - 2 + 1)) := by
        apply Fin.ext; simp
      have e2 : (⟨i.1 - 1, by omega⟩ : Fin (C1.card - 2)).succ =
          (⟨i.1, by omega⟩ : Fin (C1.card - 2 + 1)) := by
        apply Fin.ext; simp only [Fin.val_succ]; omega
      rw [e1, e2] at hadj
      exact hadj
  have hgsub : ∀ t : Fin (C1.card - 1 + 1), g t ∈ C1 := by
    intro t
    by_cases ht : t.1 = 0
    · have hgt : g t = a := by simp only [g]; rw [if_pos ht]
      rw [hgt]; exact ha
    · have hgt : g t = P2.f ⟨t.1 - 1, by omega⟩ := by
        simp only [g]; rw [if_neg ht]
      rw [hgt]
      exact Finset.mem_of_mem_erase (hP2sub ⟨t.1 - 1, by omega⟩)
  have hg0 : g 0 = a := by
    simp only [g]
    rw [if_pos (show (0 : Fin (C1.card - 1 + 1)).1 = 0 by simp)]
  exact hamFromStart_of_body C1 g hginj hgadj hgsub (by omega) hg0

/-! ## 4. Four- and five-vertex start lemmas -/

lemma hamFromStart_of_card_four (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V)
    (hcard : C.card = 4) (hmin : ∀ z ∈ C, 2 ≤ degC G C z)
    (a : V) (ha : a ∈ C) : HamFromStart G C a := by
  obtain ⟨f, hinj, hsub, hadj⟩ := hamCycle_of_ore_finset G C (by omega)
    (fun u hu v hv _ _ => by have := hmin u hu; have := hmin v hv; omega)
  exact hamFromStart_of_hamCycleSet G C (by omega) f hinj hsub hadj a ha

lemma hamFromStart_of_card_five_degOne (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V)
    (hcard : C.card = 5) (hconn : IsConnectedSet G C) (p : V) (hp : p ∈ C)
    (hp1 : 1 ≤ degC G C p) (hrest : ∀ z ∈ C, z ≠ p → 3 ≤ degC G C z) :
    HamFromStart G C p := by
  unfold degC at hp1
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset p ∩ C).card)
  obtain ⟨hwN, hwC⟩ := Finset.mem_inter.mp hw
  have haw : G.Adj p w := (G.mem_neighborFinset p w).mp hwN
  have hwp : w ≠ p := fun h => by rw [h] at haw; exact G.loopless.irrefl p haw
  have hwL : w ∈ C.erase p := Finset.mem_erase.mpr ⟨hwp, hwC⟩
  have hLcard : (C.erase p).card = 4 := by rw [Finset.card_erase_of_mem hp, hcard]
  have hminL : ∀ z ∈ C.erase p, 2 ≤ degC G (C.erase p) z := by
    intro z hz
    obtain ⟨hzp, hzC⟩ := Finset.mem_erase.mp hz
    have hz3 : 3 ≤ degC G C z := hrest z hzC hzp
    by_cases hadj : G.Adj z p
    · rw [degC_erase_eq_sub C hp hadj]; omega
    · rw [degC_erase_eq (C1 := C) hadj]; omega
  have hstart : HamFromStart G (C.erase p) w :=
    hamFromStart_of_card_four G (C.erase p) hLcard hminL w hwL
  exact hamFromStart_prepend_gen C p w (by omega) hp haw hstart


/-! ## 5. Deleting a leaf or a degree-2 vertex keeps a connected set connected -/

lemma isConnectedSet_erase_of_degC_one (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V)
    (hcard : 2 ≤ C.card) (hconn : IsConnectedSet G C) (a : V) (ha : a ∈ C)
    (hdeg : degC G C a = 1) :
    IsConnectedSet G (C.erase a) := by
  classical
  set K := C.erase a with hKdef
  have hKcard : K.card = C.card - 1 := by rw [hKdef, Finset.card_erase_of_mem ha]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hdeg : (G.neighborFinset a ∩ C).card = 1)
  have hwN : w ∈ G.neighborFinset a ∩ C := by rw [hw]; simp
  obtain ⟨hwN', hwC⟩ := Finset.mem_inter.mp hwN
  have haw : G.Adj a w := (SimpleGraph.mem_neighborFinset G a w).mp hwN'
  have hwa : w ≠ a := by intro h; rw [h] at haw; exact G.loopless.irrefl a haw
  have hwK : w ∈ K := Finset.mem_erase.mpr ⟨hwa, hwC⟩
  have hadj_aw : ∀ z ∈ C, G.Adj a z → z = w := by
    intro z hzC haz
    have hz : z ∈ G.neighborFinset a ∩ C := by
      simp [SimpleGraph.mem_neighborFinset, haz, hzC]
    rw [hw] at hz
    simpa using hz
  have hnonemptyK : K.Nonempty := by
    rw [← Finset.card_pos, hKcard]; omega
  refine ⟨hnonemptyK, ?_⟩
  intro u hu v hv
  let X : Finset V := K.filter (fun z => ReachIn G K w z)
  have hwX : w ∈ X := Finset.mem_filter.mpr ⟨hwK, reachIn_refl hwK⟩
  have hclos : ∀ z ∈ insert a X, ∀ y : V, G.Adj z y → y ∈ C → y ∈ insert a X := by
    intro z hz y hzy hyC
    rcases Finset.mem_insert.mp hz with rfl | hzX
    · have hyw : y = w := hadj_aw y hyC hzy
      subst hyw
      exact Finset.mem_insert_of_mem hwX
    · by_cases hya : y = a
      · exact Finset.mem_insert.mpr (Or.inl hya)
      · have hyK : y ∈ K := Finset.mem_erase.mpr ⟨hya, hyC⟩
        have hzK : z ∈ K := (Finset.mem_filter.mp hzX).1
        have hwz : ReachIn G K w z := (Finset.mem_filter.mp hzX).2
        have hzy' : ReachIn G K z y := by
          refine ⟨SimpleGraph.Walk.cons hzy SimpleGraph.Walk.nil, ?_⟩
          intro q hq
          rw [SimpleGraph.Walk.support_cons] at hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hzK
          · rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq'
            rw [hq']; exact hyK
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyK, reachIn_trans hwz hzy'⟩)
  have hwalk : ∀ {p₁ p₂ : V} (p : G.Walk p₁ p₂), p₁ ∈ insert a X →
      (∀ z ∈ p.support, z ∈ C) → p₂ ∈ insert a X := by
    intro p₁ p₂ p
    induction p with
    | nil => intro hp _; exact hp
    | @cons p₁ p₂ p₃ hadj rest ih =>
        intro hp hs
        have hp2C : p₂ ∈ C := hs p₂ (by
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))
        have hrest : ∀ z ∈ rest.support, z ∈ C := by
          intro z hz; apply hs z
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ hz
        exact ih (hclos p₁ hp p₂ hadj hp2C) hrest
  have hS : ∀ z ∈ C, z ∈ insert a X := by
    intro z hzC
    obtain ⟨p, hp⟩ := hconn.2 w hwC z hzC
    exact hwalk p (Finset.mem_insert_of_mem hwX) hp
  have hXall : ∀ z ∈ K, z ∈ X := by
    intro z hzK
    have hzC : z ∈ C := Finset.mem_of_mem_erase hzK
    have h := hS z hzC
    rcases Finset.mem_insert.mp h with hza | hzX
    · exact absurd hza (Finset.mem_erase.mp hzK).1
    · exact hzX
  have hreach : ∀ z ∈ K, ReachIn G K w z := fun z hz => (Finset.mem_filter.mp (hXall z hz)).2
  exact reachIn_trans (reachIn_symm (hreach u hu)) (hreach v hv)

lemma isConnectedSet_erase_of_degC_two_of_min3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hcard : C.card = 6) (hconn : IsConnectedSet G C) (a : V) (ha : a ∈ C)
    (ha2 : degC G C a = 2) (hrest : ∀ z ∈ C, z ≠ a → 3 ≤ degC G C z) :
    IsConnectedSet G (C.erase a) := by
  classical
  set K := C.erase a with hKdef
  have hKcard : K.card = 5 := by rw [hKdef, Finset.card_erase_of_mem ha, hcard]
  obtain ⟨x, y, hxy, hN⟩ := Finset.card_eq_two.mp (ha2 : (G.neighborFinset a ∩ C).card = 2)
  have hxm : x ∈ G.neighborFinset a ∩ C := by rw [hN]; simp
  have hym : y ∈ G.neighborFinset a ∩ C := by rw [hN]; simp
  have hxC : x ∈ C := (Finset.mem_inter.mp hxm).2
  have hyC : y ∈ C := (Finset.mem_inter.mp hym).2
  have hxadj : G.Adj a x := (SimpleGraph.mem_neighborFinset G a x).mp (Finset.mem_inter.mp hxm).1
  have hyadj : G.Adj a y := (SimpleGraph.mem_neighborFinset G a y).mp (Finset.mem_inter.mp hym).1
  have hxa : x ≠ a := by intro h; rw [h] at hxadj; exact G.loopless.irrefl a hxadj
  have hya : y ≠ a := by intro h; rw [h] at hyadj; exact G.loopless.irrefl a hyadj
  have hxK : x ∈ K := Finset.mem_erase.mpr ⟨hxa, hxC⟩
  have hyK : y ∈ K := Finset.mem_erase.mpr ⟨hya, hyC⟩
  have hadj_xy : ∀ z ∈ C, G.Adj a z → z = x ∨ z = y := by
    intro z hzC haz
    have hz : z ∈ G.neighborFinset a ∩ C := by
      simp [SimpleGraph.mem_neighborFinset, haz, hzC]
    rw [hN] at hz
    simpa using hz
  have hnonemptyK : K.Nonempty := by
    rw [← Finset.card_pos, hKcard]; omega
  refine ⟨hnonemptyK, ?_⟩
  intro u hu v hv
  let X : Finset V := K.filter (fun w => ReachIn G K x w)
  let Y : Finset V := K.filter (fun w => ReachIn G K y w)
  have hxX : x ∈ X := Finset.mem_filter.mpr ⟨hxK, reachIn_refl hxK⟩
  have hyY : y ∈ Y := Finset.mem_filter.mpr ⟨hyK, reachIn_refl hyK⟩
  have hclos : ∀ z ∈ insert a (X ∪ Y), ∀ w : V, G.Adj z w → w ∈ C →
      w ∈ insert a (X ∪ Y) := by
    intro z hz w hzw hwC
    rcases Finset.mem_insert.mp hz with rfl | hzU
    · rcases hadj_xy w hwC hzw with rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hxK, reachIn_refl hxK⟩))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hyK, reachIn_refl hyK⟩))
    · rcases Finset.mem_union.mp hzU with hzX | hzY
      · have hzK : z ∈ K := (Finset.mem_filter.mp hzX).1
        have hzx : ReachIn G K x z := (Finset.mem_filter.mp hzX).2
        by_cases hwa : w = a
        · exact Finset.mem_insert.mpr (Or.inl hwa)
        · have hwK : w ∈ K := Finset.mem_erase.mpr ⟨hwa, hwC⟩
          have hzw' : ReachIn G K z w := by
            refine ⟨SimpleGraph.Walk.cons hzw SimpleGraph.Walk.nil, ?_⟩
            intro q hq
            rw [SimpleGraph.Walk.support_cons] at hq
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact hzK
            · rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq'
              rw [hq']; exact hwK
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hwK, reachIn_trans hzx hzw'⟩))
      · have hzK : z ∈ K := (Finset.mem_filter.mp hzY).1
        have hzy : ReachIn G K y z := (Finset.mem_filter.mp hzY).2
        by_cases hwa : w = a
        · exact Finset.mem_insert.mpr (Or.inl hwa)
        · have hwK : w ∈ K := Finset.mem_erase.mpr ⟨hwa, hwC⟩
          have hzw' : ReachIn G K z w := by
            refine ⟨SimpleGraph.Walk.cons hzw SimpleGraph.Walk.nil, ?_⟩
            intro q hq
            rw [SimpleGraph.Walk.support_cons] at hq
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact hzK
            · rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq'
              rw [hq']; exact hwK
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hwK, reachIn_trans hzy hzw'⟩))
  have hS : ∀ w ∈ C, w ∈ insert a (X ∪ Y) := by
    have hwalk : ∀ {p₁ p₂ : V} (p : G.Walk p₁ p₂), p₁ ∈ insert a (X ∪ Y) →
        (∀ z ∈ p.support, z ∈ C) → p₂ ∈ insert a (X ∪ Y) := by
      intro p₁ p₂ p
      induction p with
      | nil => intro hp _; exact hp
      | @cons p₁ p₂ p₃ hadj rest ih =>
          intro hp hs
          have hp2C : p₂ ∈ C := hs p₂ (by
            rw [SimpleGraph.Walk.support_cons]
            exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))
          have hrest : ∀ z ∈ rest.support, z ∈ C := by
            intro z hz; apply hs z
            rw [SimpleGraph.Walk.support_cons]
            exact List.mem_cons_of_mem _ hz
          exact ih (hclos p₁ hp p₂ hadj hp2C) hrest
    intro w hwC
    obtain ⟨p, hp⟩ := hconn.2 x hxC w hwC
    exact hwalk p (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨hxK, reachIn_refl hxK⟩))) hp
  have hcov : ∀ w ∈ K, w ∈ X ∨ w ∈ Y := by
    intro w hwK
    have hwC : w ∈ C := Finset.mem_of_mem_erase hwK
    have h := hS w hwC
    rcases Finset.mem_insert.mp h with hwa | hwU
    · exact absurd hwa (Finset.mem_erase.mp hwK).1
    · exact Finset.mem_union.mp hwU
  have hXge : 3 ≤ X.card := by
    have hdegx : 3 ≤ degC G C x := hrest x hxC hxa
    unfold degC at hdegx
    have hsubN : G.neighborFinset x ∩ C ⊆ insert a (G.neighborFinset x ∩ K) := by
      intro z hz
      obtain ⟨hzN, hzC⟩ := Finset.mem_inter.mp hz
      by_cases hza : z = a
      · subst hza; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_inter.mpr ⟨hzN, Finset.mem_erase.mpr ⟨hza, hzC⟩⟩)
    have hnotmem : a ∉ G.neighborFinset x ∩ K := by
      rintro h
      exact (Finset.mem_erase.mp (Finset.mem_inter.mp h).2).1 rfl
    have hcardle := Finset.card_le_card hsubN
    rw [Finset.card_insert_of_notMem hnotmem] at hcardle
    have hNK : 2 ≤ (G.neighborFinset x ∩ K).card := by omega
    have hsubX : insert x (G.neighborFinset x ∩ K) ⊆ X := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hxX
      · obtain ⟨hzN, hzK⟩ := Finset.mem_inter.mp hz'
        have hxz : G.Adj x z := (SimpleGraph.mem_neighborFinset G x z).mp hzN
        refine Finset.mem_filter.mpr ⟨hzK, ?_⟩
        refine ⟨SimpleGraph.Walk.cons hxz SimpleGraph.Walk.nil, ?_⟩
        intro q hq
        rw [SimpleGraph.Walk.support_cons] at hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hxK
        · rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq'
          rw [hq']; exact hzK
    have hnotin : x ∉ G.neighborFinset x ∩ K := by
      rintro h
      have h' := (Finset.mem_inter.mp h).1
      rw [SimpleGraph.mem_neighborFinset] at h'
      exact G.loopless.irrefl x h'
    have hcardX := Finset.card_le_card hsubX
    rw [Finset.card_insert_of_notMem hnotin] at hcardX
    omega
  have hYge : 3 ≤ Y.card := by
    have hdegy : 3 ≤ degC G C y := hrest y hyC hya
    unfold degC at hdegy
    have hsubN : G.neighborFinset y ∩ C ⊆ insert a (G.neighborFinset y ∩ K) := by
      intro z hz
      obtain ⟨hzN, hzC⟩ := Finset.mem_inter.mp hz
      by_cases hza : z = a
      · subst hza; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_inter.mpr ⟨hzN, Finset.mem_erase.mpr ⟨hza, hzC⟩⟩)
    have hnotmem : a ∉ G.neighborFinset y ∩ K := by
      rintro h
      exact (Finset.mem_erase.mp (Finset.mem_inter.mp h).2).1 rfl
    have hcardle := Finset.card_le_card hsubN
    rw [Finset.card_insert_of_notMem hnotmem] at hcardle
    have hNK : 2 ≤ (G.neighborFinset y ∩ K).card := by omega
    have hsubY : insert y (G.neighborFinset y ∩ K) ⊆ Y := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hyY
      · obtain ⟨hzN, hzK⟩ := Finset.mem_inter.mp hz'
        have hyz : G.Adj y z := (SimpleGraph.mem_neighborFinset G y z).mp hzN
        refine Finset.mem_filter.mpr ⟨hzK, ?_⟩
        refine ⟨SimpleGraph.Walk.cons hyz SimpleGraph.Walk.nil, ?_⟩
        intro q hq
        rw [SimpleGraph.Walk.support_cons] at hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hyK
        · rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq'
          rw [hq']; exact hzK
    have hnotin : y ∉ G.neighborFinset y ∩ K := by
      rintro h
      have h' := (Finset.mem_inter.mp h).1
      rw [SimpleGraph.mem_neighborFinset] at h'
      exact G.loopless.irrefl y h'
    have hcardY := Finset.card_le_card hsubY
    rw [Finset.card_insert_of_notMem hnotin] at hcardY
    omega
  by_cases hreach : ReachIn G K x y
  · have hall : ∀ w ∈ K, ReachIn G K x w := by
      intro w hw
      rcases hcov w hw with h | h
      · exact (Finset.mem_filter.mp h).2
      · exact reachIn_trans hreach (Finset.mem_filter.mp h).2
    exact reachIn_trans (reachIn_symm (hall u hu)) (hall v hv)
  · exfalso
    have hdisj : ∀ w, w ∈ X → w ∈ Y → False := by
      intro w hwX hwY
      exact hreach (reachIn_trans (Finset.mem_filter.mp hwX).2
        (reachIn_symm (Finset.mem_filter.mp hwY).2))
    have hunion : X ∪ Y = K := by
      apply Finset.Subset.antisymm
      · intro w hw
        rcases Finset.mem_union.mp hw with h | h
        · exact (Finset.mem_filter.mp h).1
        · exact (Finset.mem_filter.mp h).1
      · intro w hw
        rcases hcov w hw with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ h
    have hdis : Disjoint X Y := by
      rw [Finset.disjoint_left]
      intro w hwX hwY
      exact hdisj w hwX hwY
    have hcardXY : X.card + Y.card = 5 := by
      have hcard : X.card + Y.card = (X ∪ Y).card :=
        (Finset.card_union_of_disjoint hdis).symm
      rw [hcard, hunion, hKcard]
    omega

/-- Connected 6-set, `degC a = 2`, all other vertices of degree `≥ 2`: then `C.erase a` is
connected. -/
lemma isConnectedSet_erase_of_degC_two_of_min2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hcard : C.card = 6) (hconn : IsConnectedSet G C) (a : V) (ha : a ∈ C)
    (ha2 : degC G C a = 2) (hrest : ∀ z ∈ C, z ≠ a → 2 ≤ degC G C z) :
    IsConnectedSet G (C.erase a) := by
  classical
  set K := C.erase a with hKdef
  have hKcard : K.card = 5 := by rw [hKdef, Finset.card_erase_of_mem ha, hcard]
  obtain ⟨x, y, hxy, hN⟩ := Finset.card_eq_two.mp (ha2 : (G.neighborFinset a ∩ C).card = 2)
  have hxm : x ∈ G.neighborFinset a ∩ C := by rw [hN]; simp
  have hym : y ∈ G.neighborFinset a ∩ C := by rw [hN]; simp
  have hxC : x ∈ C := (Finset.mem_inter.mp hxm).2
  have hyC : y ∈ C := (Finset.mem_inter.mp hym).2
  have hxadj : G.Adj a x := (SimpleGraph.mem_neighborFinset G a x).mp (Finset.mem_inter.mp hxm).1
  have hyadj : G.Adj a y := (SimpleGraph.mem_neighborFinset G a y).mp (Finset.mem_inter.mp hym).1
  have hxa : x ≠ a := by intro h; rw [h] at hxadj; exact G.loopless.irrefl a hxadj
  have hya : y ≠ a := by intro h; rw [h] at hyadj; exact G.loopless.irrefl a hyadj
  have hxK : x ∈ K := Finset.mem_erase.mpr ⟨hxa, hxC⟩
  have hyK : y ∈ K := Finset.mem_erase.mpr ⟨hya, hyC⟩
  have hadj_xy : ∀ z ∈ C, G.Adj a z → z = x ∨ z = y := by
    intro z hzC haz
    have hz : z ∈ G.neighborFinset a ∩ C := by
      simp [SimpleGraph.mem_neighborFinset, haz, hzC]
    rw [hN] at hz
    simpa using hz
  have hnonemptyK : K.Nonempty := by
    rw [← Finset.card_pos, hKcard]; omega
  refine ⟨hnonemptyK, ?_⟩
  intro u hu v hv
  let X : Finset V := K.filter (fun w => ReachIn G K x w)
  let Y : Finset V := K.filter (fun w => ReachIn G K y w)
  have hxX : x ∈ X := Finset.mem_filter.mpr ⟨hxK, reachIn_refl hxK⟩
  have hyY : y ∈ Y := Finset.mem_filter.mpr ⟨hyK, reachIn_refl hyK⟩
  have hclos : ∀ z ∈ insert a (X ∪ Y), ∀ w : V, G.Adj z w → w ∈ C →
      w ∈ insert a (X ∪ Y) := by
    intro z hz w hzw hwC
    rcases Finset.mem_insert.mp hz with rfl | hzU
    · rcases hadj_xy w hwC hzw with rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hxK, reachIn_refl hxK⟩))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hyK, reachIn_refl hyK⟩))
    · rcases Finset.mem_union.mp hzU with hzX | hzY
      · have hzK : z ∈ K := (Finset.mem_filter.mp hzX).1
        have hzx : ReachIn G K x z := (Finset.mem_filter.mp hzX).2
        by_cases hwa : w = a
        · exact Finset.mem_insert.mpr (Or.inl hwa)
        · have hwK : w ∈ K := Finset.mem_erase.mpr ⟨hwa, hwC⟩
          have hzw' : ReachIn G K z w := by
            refine ⟨SimpleGraph.Walk.cons hzw SimpleGraph.Walk.nil, ?_⟩
            intro q hq
            rw [SimpleGraph.Walk.support_cons] at hq
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact hzK
            · rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq'
              rw [hq']; exact hwK
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hwK, reachIn_trans hzx hzw'⟩))
      · have hzK : z ∈ K := (Finset.mem_filter.mp hzY).1
        have hzy : ReachIn G K y z := (Finset.mem_filter.mp hzY).2
        by_cases hwa : w = a
        · exact Finset.mem_insert.mpr (Or.inl hwa)
        · have hwK : w ∈ K := Finset.mem_erase.mpr ⟨hwa, hwC⟩
          have hzw' : ReachIn G K z w := by
            refine ⟨SimpleGraph.Walk.cons hzw SimpleGraph.Walk.nil, ?_⟩
            intro q hq
            rw [SimpleGraph.Walk.support_cons] at hq
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact hzK
            · rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq'
              rw [hq']; exact hwK
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hwK, reachIn_trans hzy hzw'⟩))
  have hS : ∀ w ∈ C, w ∈ insert a (X ∪ Y) := by
    have hwalk : ∀ {p₁ p₂ : V} (p : G.Walk p₁ p₂), p₁ ∈ insert a (X ∪ Y) →
        (∀ z ∈ p.support, z ∈ C) → p₂ ∈ insert a (X ∪ Y) := by
      intro p₁ p₂ p
      induction p with
      | nil => intro hp _; exact hp
      | @cons p₁ p₂ p₃ hadj rest ih =>
          intro hp hs
          have hp2C : p₂ ∈ C := hs p₂ (by
            rw [SimpleGraph.Walk.support_cons]
            exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))
          have hrest : ∀ z ∈ rest.support, z ∈ C := by
            intro z hz; apply hs z
            rw [SimpleGraph.Walk.support_cons]
            exact List.mem_cons_of_mem _ hz
          exact ih (hclos p₁ hp p₂ hadj hp2C) hrest
    intro w hwC
    obtain ⟨p, hp⟩ := hconn.2 x hxC w hwC
    exact hwalk p (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨hxK, reachIn_refl hxK⟩))) hp
  have hcov : ∀ w ∈ K, w ∈ X ∨ w ∈ Y := by
    intro w hwK
    have hwC : w ∈ C := Finset.mem_of_mem_erase hwK
    have h := hS w hwC
    rcases Finset.mem_insert.mp h with hwa | hwU
    · exact absurd hwa (Finset.mem_erase.mp hwK).1
    · exact Finset.mem_union.mp hwU
  -- each side has at least 2 elements
  have hside : ∀ q : V, q ∈ ({x, y} : Finset V) → 2 ≤ (K.filter (fun w => ReachIn G K q w)).card := by
    intro q hq
    have hqC : q ∈ C := by
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact hxC
      · rw [Finset.mem_singleton.mp hq']; exact hyC
    have hqa : q ≠ a := by
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact hxa
      · rw [Finset.mem_singleton.mp hq']; exact hya
    have hqa' : G.Adj a q := by
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact hxadj
      · rw [Finset.mem_singleton.mp hq']; exact hyadj
    have hqK : q ∈ K := Finset.mem_erase.mpr ⟨hqa, hqC⟩
    have hdegq : 2 ≤ degC G C q := hrest q hqC hqa
    unfold degC at hdegq
    have hmem : a ∈ G.neighborFinset q ∩ C := by
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      exact ⟨hqa'.symm, ha⟩
    have heq : G.neighborFinset q ∩ K = (G.neighborFinset q ∩ C).erase a := by
      rw [hKdef]
      ext z
      simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
    have hcardq : (G.neighborFinset q ∩ K).card = (G.neighborFinset q ∩ C).card - 1 := by
      rw [heq]; exact Finset.card_erase_of_mem hmem
    have hposK : 0 < (G.neighborFinset q ∩ K).card := by omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hposK
    have hpK : p ∈ K := (Finset.mem_inter.mp hp).2
    have hpq : G.Adj q p := (SimpleGraph.mem_neighborFinset G q p).mp (Finset.mem_inter.mp hp).1
    have hqp : p ≠ q := by intro h; rw [h] at hpq; exact G.loopless.irrefl q hpq
    have hqX : q ∈ K.filter (fun w => ReachIn G K q w) :=
      Finset.mem_filter.mpr ⟨hqK, reachIn_refl hqK⟩
    have hpX : p ∈ K.filter (fun w => ReachIn G K q w) := by
      refine Finset.mem_filter.mpr ⟨hpK, ?_⟩
      refine ⟨SimpleGraph.Walk.cons hpq SimpleGraph.Walk.nil, ?_⟩
      intro z hz
      rw [SimpleGraph.Walk.support_cons] at hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hqK
      · rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz'
        rw [hz']; exact hpK
    have hsub : ({q, p} : Finset V) ⊆ K.filter (fun w => ReachIn G K q w) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hqX
      · rw [Finset.mem_singleton.mp hz']; exact hpX
    have hc2 : ({q, p} : Finset V).card = 2 := Finset.card_pair hqp.symm
    calc 2 = ({q, p} : Finset V).card := hc2.symm
      _ ≤ _ := Finset.card_le_card hsub
  have hXge2 : 2 ≤ X.card := hside x (Finset.mem_insert_self _ _)
  have hYge2 : 2 ≤ Y.card := hside y (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  by_cases hreach : ReachIn G K x y
  · have hall : ∀ w ∈ K, ReachIn G K x w := by
      intro w hw
      rcases hcov w hw with h | h
      · exact (Finset.mem_filter.mp h).2
      · exact reachIn_trans hreach (Finset.mem_filter.mp h).2
    exact reachIn_trans (reachIn_symm (hall u hu)) (hall v hv)
  · exfalso
    have hdisj : ∀ w, w ∈ X → w ∈ Y → False := by
      intro w hwX hwY
      exact hreach (reachIn_trans (Finset.mem_filter.mp hwX).2
        (reachIn_symm (Finset.mem_filter.mp hwY).2))
    have hunion : X ∪ Y = K := by
      apply Finset.Subset.antisymm
      · intro w hw
        rcases Finset.mem_union.mp hw with h | h
        · exact (Finset.mem_filter.mp h).1
        · exact (Finset.mem_filter.mp h).1
      · intro w hw
        rcases hcov w hw with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ h
    have hdis : Disjoint X Y := by
      rw [Finset.disjoint_left]
      intro w hwX hwY
      exact hdisj w hwX hwY
    have hcardXY : X.card + Y.card = 5 := by
      have hcard : X.card + Y.card = (X ∪ Y).card :=
        (Finset.card_union_of_disjoint hdis).symm
      rw [hcard, hunion, hKcard]
    have hyX : y ∉ X := fun h => hreach (Finset.mem_filter.mp h).2
    have hxY : x ∉ Y := fun h => hreach (reachIn_symm (Finset.mem_filter.mp h).2)
    have hne2 : ∀ q : V, q ∈ ({x, y} : Finset V) →
        (K.filter (fun w => ReachIn G K q w)).card ≠ 2 := by
      intro q hq hZ2
      have hqC : q ∈ C := by
        rcases Finset.mem_insert.mp hq with rfl | hq1
        · exact hxC
        · rw [Finset.mem_singleton.mp hq1]; exact hyC
      have hqa : q ≠ a := by
        rcases Finset.mem_insert.mp hq with rfl | hq1
        · exact hxa
        · rw [Finset.mem_singleton.mp hq1]; exact hya
      have hqa' : G.Adj a q := by
        rcases Finset.mem_insert.mp hq with rfl | hq1
        · exact hxadj
        · rw [Finset.mem_singleton.mp hq1]; exact hyadj
      have hqK : q ∈ K := Finset.mem_erase.mpr ⟨hqa, hqC⟩
      have hq'not : ∃ q' ∈ ({x, y} : Finset V), q' ≠ q ∧
          q' ∉ K.filter (fun w => ReachIn G K q w) := by
        rcases Finset.mem_insert.mp hq with rfl | hq1
        · refine ⟨y, ?_, hxy.symm, fun h => hreach (Finset.mem_filter.mp h).2⟩
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · rw [Finset.mem_singleton.mp hq1] at *
          refine ⟨x, ?_, hxy, fun h => hreach (reachIn_symm (Finset.mem_filter.mp h).2)⟩
          exact Finset.mem_insert_self _ _
      have hdegq : 2 ≤ degC G C q := hrest q hqC hqa
      unfold degC at hdegq
      have hmem : a ∈ G.neighborFinset q ∩ C := by
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        exact ⟨hqa'.symm, ha⟩
      have heq : G.neighborFinset q ∩ K = (G.neighborFinset q ∩ C).erase a := by
        rw [hKdef]
        ext z
        simp only [Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
      have hcardq : (G.neighborFinset q ∩ K).card = (G.neighborFinset q ∩ C).card - 1 := by
        rw [heq]; exact Finset.card_erase_of_mem hmem
      have hposK : 0 < (G.neighborFinset q ∩ K).card := by omega
      have hNsub : G.neighborFinset q ∩ K ⊆
          (K.filter (fun w => ReachIn G K q w)).erase q := by
        intro z hz
        obtain ⟨hzN, hzK⟩ := Finset.mem_inter.mp hz
        have hqz : G.Adj q z := (SimpleGraph.mem_neighborFinset G q z).mp hzN
        have hzq : z ≠ q := by intro h; rw [h] at hqz; exact G.loopless.irrefl q hqz
        refine Finset.mem_erase.mpr ⟨hzq, ?_⟩
        refine Finset.mem_filter.mpr ⟨hzK, ?_⟩
        refine ⟨SimpleGraph.Walk.cons hqz SimpleGraph.Walk.nil, ?_⟩
        intro t ht
        rw [SimpleGraph.Walk.support_cons] at ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact hqK
        · rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at ht'
          rw [ht']; exact hzK
      have hcard1 : ((K.filter (fun w => ReachIn G K q w)).erase q).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hqK, reachIn_refl hqK⟩), hZ2]
      have hNKle1 : (G.neighborFinset q ∩ K).card ≤ 1 := by
        calc (G.neighborFinset q ∩ K).card
            ≤ ((K.filter (fun w => ReachIn G K q w)).erase q).card := Finset.card_le_card hNsub
          _ = 1 := hcard1
      have hNK1 : (G.neighborFinset q ∩ K).card = 1 := by omega
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hNK1
      have hp_mem : p ∈ G.neighborFinset q ∩ K := by rw [hp]; simp
      have hpK : p ∈ K := (Finset.mem_inter.mp hp_mem).2
      have hpC : p ∈ C := Finset.mem_of_mem_erase hpK
      have hqp : G.Adj q p :=
        (SimpleGraph.mem_neighborFinset G q p).mp (Finset.mem_inter.mp hp_mem).1
      have hpq : p ≠ q := by intro h; rw [h] at hqp; exact G.loopless.irrefl q hqp
      have hpZ : p ∈ K.filter (fun w => ReachIn G K q w) := by
        refine Finset.mem_filter.mpr ⟨hpK, ?_⟩
        refine ⟨SimpleGraph.Walk.cons hqp SimpleGraph.Walk.nil, ?_⟩
        intro t ht
        rw [SimpleGraph.Walk.support_cons] at ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact hqK
        · rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at ht'
          rw [ht']; exact hpK
      have hZeq : K.filter (fun w => ReachIn G K q w) = {q, p} := by
        have hsub : ({q, p} : Finset V) ⊆ K.filter (fun w => ReachIn G K q w) := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_filter.mpr ⟨hqK, reachIn_refl hqK⟩
          · rw [Finset.mem_singleton.mp hz']; exact hpZ
        have hc2 : ({q, p} : Finset V).card = 2 := Finset.card_pair hpq.symm
        have := Finset.eq_of_subset_of_card_le hsub (by rw [hc2, hZ2])
        exact this.symm
      obtain ⟨q', hq'mem, hq'ne, hq'not⟩ := hq'not
      have hpne_q' : p ≠ q' := by
        intro h; exact hq'not (h ▸ hpZ)
      have hset : ({x, y} : Finset V) = {q, q'} := by
        have hsub : ({q, q'} : Finset V) ⊆ ({x, y} : Finset V) := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hq
          · rw [Finset.mem_singleton.mp hz']; exact hq'mem
        have hc1 : ({q, q'} : Finset V).card = 2 := Finset.card_pair hq'ne.symm
        have hc2 : ({x, y} : Finset V).card = 2 := Finset.card_pair hxy
        have := Finset.eq_of_subset_of_card_le hsub (by rw [hc1, hc2])
        exact this.symm
      have hpna : ¬ G.Adj p a := by
        intro hadj
        rcases hadj_xy p hpC hadj.symm with h | h
        · have hmem2 : p ∈ ({x, y} : Finset V) := by
            rw [h]; exact Finset.mem_insert_self _ _
          rw [hset] at hmem2
          rcases Finset.mem_insert.mp hmem2 with hp1 | hp1
          · exact hpq hp1
          · exact hpne_q' (Finset.mem_singleton.mp hp1)
        · have hmem2 : p ∈ ({x, y} : Finset V) := by
            rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          rw [hset] at hmem2
          rcases Finset.mem_insert.mp hmem2 with hp1 | hp1
          · exact hpq hp1
          · exact hpne_q' (Finset.mem_singleton.mp hp1)
      have hdegp : 2 ≤ degC G C p :=
        hrest p hpC (fun h => (Finset.mem_erase.mp hpK).1 h)
      have hpN : G.neighborFinset p ∩ C ⊆ {q} := by
        intro z hz
        obtain ⟨hzN, hzC⟩ := Finset.mem_inter.mp hz
        have hpz : G.Adj p z := (SimpleGraph.mem_neighborFinset G p z).mp hzN
        have hza : z ≠ a := by intro h; rw [h] at hpz; exact hpna hpz
        have hzK : z ∈ K := Finset.mem_erase.mpr ⟨hza, hzC⟩
        have hzZ : z ∈ K.filter (fun w => ReachIn G K q w) := by
          refine Finset.mem_filter.mpr ⟨hzK, ?_⟩
          have hqzp : ReachIn G K q p := (Finset.mem_filter.mp hpZ).2
          have hpz' : ReachIn G K p z := by
            refine ⟨SimpleGraph.Walk.cons hpz SimpleGraph.Walk.nil, ?_⟩
            intro t ht
            rw [SimpleGraph.Walk.support_cons] at ht
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact hpK
            · rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at ht'
              rw [ht']; exact hzK
          exact reachIn_trans hqzp hpz'
        have hzp : z ≠ p := by intro h; rw [h] at hpz; exact G.loopless.irrefl p hpz
        have hme : z ∈ ({q, p} : Finset V) := by
          rw [← hZeq]; exact hzZ
        rcases Finset.mem_insert.mp hme with h | h
        · exact Finset.mem_singleton.mpr h
        · rw [Finset.mem_singleton.mp h] at hzp; exact absurd rfl hzp
      have hcardle := Finset.card_le_card hpN
      rw [Finset.card_singleton] at hcardle
      unfold degC at hdegp
      omega
    have hXne2 : X.card ≠ 2 := hne2 x (Finset.mem_insert_self _ _)
    have hYne2 : Y.card ≠ 2 := hne2 y (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hX3 : 3 ≤ X.card := by omega
    have hY3 : 3 ≤ Y.card := by omega
    omega

/-! ## 6. Five-vertex two-endpoint lemma `L5b` -/

/-- A list whose `toFinset` has full cardinality is `Nodup`. -/
lemma nodup_of_toFinset_card_eq {α : Type*} [DecidableEq α] : ∀ (L : List α),
    L.toFinset.card = L.length → L.Nodup
  | [], _ => by simp
  | a :: t, h => by
    have hnot : a ∉ t := by
      intro hat
      have heq : (a :: t).toFinset = t.toFinset := by
        ext x
        simp only [List.mem_toFinset, List.mem_cons]
        constructor
        · rintro (rfl | hx)
          · exact hat
          · exact hx
        · exact Or.inr
      rw [heq, List.length_cons] at h
      have := List.toFinset_card_le (l := t)
      omega
    have hmem : a ∉ t.toFinset := by simpa using hnot
    have ht : t.toFinset.card = t.length := by
      have h1 : (a :: t).toFinset = insert a t.toFinset := by
        ext x; simp
      rw [h1, List.length_cons] at h
      rw [Finset.card_insert_of_notMem hmem] at h
      omega
    exact List.nodup_cons.mpr ⟨hnot, nodup_of_toFinset_card_eq t ht⟩

/-- A `PathVec G 4` from a 5-element `Nodup` list with consecutive adjacencies. -/
lemma pathVec5_of_adj {G : SimpleGraph V} {a b c d e : V}
    (hnodup : ([a, b, c, d, e] : List V).Nodup)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e) :
    ∃ P : PathVec G 4, P.f 0 = a ∧ P.f (Fin.last 4) = e ∧
      ∀ i : Fin 5, P.f i ∈ ([a, b, c, d, e] : List V) := by
  have hchain : ([a, b, c, d, e] : List V).IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i h
    have hi : i < 4 := by simp at h; omega
    interval_cases i <;> simp [h1, h2, h3, h4]
  refine ⟨⟨fun i : Fin 5 =>
      ([a, b, c, d, e] : List V)[i.1]'(by
        have h := i.isLt
        simp only [List.length_cons, List.length_nil] at *
        omega), ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij)
  · intro t
    exact List.isChain_iff_getElem.mp hchain t.1 (by
      have h := t.isLt
      simp only [List.length_cons, List.length_nil] at *
      omega)
  · simp
  · simp [Fin.last]
  · intro i
    exact List.getElem_mem (by
      have h := i.isLt
      simp only [List.length_cons, List.length_nil] at *
      omega)

/-- **L5b**: a 5-vertex set `L` with `degC p, degC q ≥ 2` and every other vertex of
`degC`-degree `≥ 3` has a Hamilton path starting at `p` and ending at `q`. -/
lemma five_hamPath_twoEndpoints (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V)
    (hcard : L.card = 5) (hconn : IsConnectedSet G L) (p q : V) (hp : p ∈ L) (hq : q ∈ L)
    (hpq : p ≠ q) (hdp : 2 ≤ degC G L p) (hdq : 2 ≤ degC G L q)
    (hrest : ∀ z ∈ L, z ≠ p → z ≠ q → 3 ≤ degC G L z) :
    ∃ P : PathVec G 4, (∀ i, P.f i ∈ L) ∧ P.f 0 = p ∧ P.f (Fin.last 4) = q := by
  classical
  let A := (L.erase p).erase q
  have hqEp : q ∈ L.erase p := Finset.mem_erase.mpr ⟨fun h => hpq h.symm, hq⟩
  have hAcard : A.card = 3 := by
    rw [show A = (L.erase p).erase q from rfl, Finset.card_erase_of_mem hqEp,
      Finset.card_erase_of_mem hp, hcard]
  obtain ⟨r, s, t, hrs, hrt, hst, hAset⟩ := Finset.card_eq_three.mp hAcard
  have hmemA : ∀ z, z ∈ A → z ∈ L ∧ z ≠ p ∧ z ≠ q := by
    intro z hz
    rw [show A = (L.erase p).erase q from rfl] at hz
    obtain ⟨hzq, hz'⟩ := Finset.mem_erase.mp hz
    obtain ⟨hzp, hzL⟩ := Finset.mem_erase.mp hz'
    exact ⟨hzL, hzp, hzq⟩
  have hdeg3 : ∀ a ∈ A, 3 ≤ degC G L a := by
    intro a ha
    obtain ⟨haL, hap, haq⟩ := hmemA a ha
    exact hrest a haL hap haq
  have hnbrA : ∀ a ∈ A, ∃ b ∈ A, b ≠ a ∧ G.Adj a b := by
    intro a haA
    obtain ⟨haL, hap, haq⟩ := hmemA a haA
    have h3 := hrest a haL hap haq
    unfold degC at h3
    by_contra hcon
    push Not at hcon
    have hsub : G.neighborFinset a ∩ L ⊆ ({p, q} : Finset V) := by
      intro z hz
      obtain ⟨hzN, hzL⟩ := Finset.mem_inter.mp hz
      have haz : G.Adj a z := (SimpleGraph.mem_neighborFinset G a z).mp hzN
      have hza : z ≠ a := by intro h; rw [h] at haz; exact G.loopless.irrefl a haz
      by_cases hzp : z = p
      · simp [hzp]
      by_cases hzq : z = q
      · simp [hzq]
      have hzA : z ∈ A := by
        rw [show A = (L.erase p).erase q from rfl]
        exact Finset.mem_erase.mpr ⟨hzq, Finset.mem_erase.mpr ⟨hzp, hzL⟩⟩
      exact absurd haz (hcon z hzA hza)
    have hc := Finset.card_le_card hsub
    have hpqcard : ({p, q} : Finset V).card = 2 := Finset.card_pair hpq
    omega
  by_cases htri : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → G.Adj a b
  · -- triangle case
    have hXne : ∃ a ∈ A, G.Adj p a := by
      have hdp' := hdp
      unfold degC at hdp'
      by_contra hcon
      push Not at hcon
      have hsub : G.neighborFinset p ∩ L ⊆ ({q} : Finset V) := by
        intro z hz
        obtain ⟨hzN, hzL⟩ := Finset.mem_inter.mp hz
        have hpz : G.Adj p z := (SimpleGraph.mem_neighborFinset G p z).mp hzN
        have hzp : z ≠ p := by intro h; rw [h] at hpz; exact G.loopless.irrefl p hpz
        by_cases hzq : z = q
        · simp [hzq]
        have hzA : z ∈ A := by
          rw [show A = (L.erase p).erase q from rfl]
          exact Finset.mem_erase.mpr ⟨hzq, Finset.mem_erase.mpr ⟨hzp, hzL⟩⟩
        exact absurd hpz (hcon z hzA)
      have hc := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at hc
      omega
    have hYne : ∃ a ∈ A, G.Adj q a := by
      have hdq' := hdq
      unfold degC at hdq'
      by_contra hcon
      push Not at hcon
      have hsub : G.neighborFinset q ∩ L ⊆ ({p} : Finset V) := by
        intro z hz
        obtain ⟨hzN, hzL⟩ := Finset.mem_inter.mp hz
        have hqz : G.Adj q z := (SimpleGraph.mem_neighborFinset G q z).mp hzN
        have hzq : z ≠ q := by intro h; rw [h] at hqz; exact G.loopless.irrefl q hqz
        by_cases hzp : z = p
        · simp [hzp]
        have hzA : z ∈ A := by
          rw [show A = (L.erase p).erase q from rfl]
          exact Finset.mem_erase.mpr ⟨hzq, Finset.mem_erase.mpr ⟨hzp, hzL⟩⟩
        exact absurd hqz (hcon z hzA)
      have hc := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at hc
      omega
    by_cases hdiff : ∃ a1 ∈ A, ∃ a3 ∈ A, G.Adj p a1 ∧ G.Adj q a3 ∧ a1 ≠ a3
    · obtain ⟨a1, ha1A, a3, ha3A, hp1, hq3, hne13⟩ := hdiff
      have hthird : ∃ a2 ∈ A, a2 ≠ a1 ∧ a2 ≠ a3 := by
        have ha3e : a3 ∈ A.erase a1 := Finset.mem_erase.mpr ⟨hne13.symm, ha3A⟩
        have hc : ((A.erase a1).erase a3).card = 1 := by
          rw [Finset.card_erase_of_mem ha3e, Finset.card_erase_of_mem ha1A, hAcard]
        obtain ⟨a2, ha2eq⟩ := Finset.card_eq_one.mp hc
        have ha2mem : a2 ∈ (A.erase a1).erase a3 := by
          rw [ha2eq]; exact Finset.mem_singleton_self _
        refine ⟨a2, ?_, ?_, ?_⟩
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp ha2mem).2).2
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp ha2mem).2).1
        · exact (Finset.mem_erase.mp ha2mem).1
      obtain ⟨a2, ha2A, h21, h23⟩ := hthird
      have hadj12 : G.Adj a1 a2 := htri a1 ha1A a2 ha2A (fun h => h21 h.symm)
      have hadj23 : G.Adj a2 a3 := htri a2 ha2A a3 ha3A h23
      have hAeq : A = {a1, a2, a3} := by
        have hsub : ({a1, a2, a3} : Finset V) ⊆ A := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have hc3 : ({a1, a2, a3} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_singleton]
          · simp only [Finset.mem_singleton]; exact h23
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => h21 h.symm, hne13⟩
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc3, hAcard])).symm
      have hsetL : ({p, a1, a2, a3, q} : Finset V) = L := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hz
          rcases hz with h | h | h | h | h
          · rw [h]; exact hp
          · rw [h]; exact (hmemA a1 ha1A).1
          · rw [h]; exact (hmemA a2 ha2A).1
          · rw [h]; exact (hmemA a3 ha3A).1
          · rw [h]; exact hq
        · intro hzL
          by_cases hzp : z = p
          · exact Or.inl hzp
          by_cases hzq : z = q
          · exact Or.inr (Or.inr (Or.inr (Or.inr hzq)))
          have hzA : z ∈ A :=
            Finset.mem_erase.mpr ⟨hzq, Finset.mem_erase.mpr ⟨hzp, hzL⟩⟩
          have hz' : z ∈ ({a1, a2, a3} : Finset V) := by rw [← hAeq]; exact hzA
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
          rcases hz' with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      have hnodup : ([p, a1, a2, a3, q] : List V).Nodup := by
        apply nodup_of_toFinset_card_eq
        rw [show ([p, a1, a2, a3, q] : List V).toFinset =
            ({p, a1, a2, a3, q} : Finset V) from by simp, hsetL, hcard]
        simp
      obtain ⟨P, hP0, hPl, hPm⟩ := pathVec5_of_adj hnodup hp1 hadj12 hadj23 hq3.symm
      refine ⟨P, ?_, hP0, hPl⟩
      intro i
      have hm := hPm i
      have hmem : ∀ x ∈ ([p, a1, a2, a3, q] : List V), x ∈ L := by
        intro x hx
        have hx' : x ∈ ({p, a1, a2, a3, q} : Finset V) := by simpa using hx
        rwa [hsetL] at hx'
      exact hmem _ hm
    · -- all `p`-neighbours and `q`-neighbours in `A` coincide
      have hsing : ∀ a1 a3, a1 ∈ A → a3 ∈ A → G.Adj p a1 → G.Adj q a3 → a1 = a3 := by
        intro a1 a3 ha1 ha3 hp1 hq3
        by_contra hne
        exact hdiff ⟨a1, ha1, a3, ha3, hp1, hq3, hne⟩
      obtain ⟨a0, ha0A, hpa0⟩ := hXne
      have hqa0 : G.Adj q a0 := by
        obtain ⟨b, hbA, hqb⟩ := hYne
        have hb_eq : b = a0 := (hsing a0 b ha0A hbA hpa0 hqb).symm
        rwa [hb_eq] at hqb
      obtain ⟨a', ha'A, ha'ne⟩ : ∃ a' ∈ A, a' ≠ a0 := by
        have hcard' : 0 < (A.erase a0).card := by
          rw [Finset.card_erase_of_mem ha0A, hAcard]; omega
        obtain ⟨a', ha'⟩ := Finset.card_pos.mp hcard'
        exact ⟨a', Finset.mem_of_mem_erase ha', (Finset.mem_erase.mp ha').1⟩
      have hna'p : ¬ G.Adj a' p := by
        intro hadj
        exact ha'ne (hsing a' a0 ha'A ha0A hadj.symm hqa0)
      have hna'q : ¬ G.Adj a' q := by
        intro hadj
        have h1 : a0 = a' := hsing a0 a' ha0A ha'A hpa0 hadj.symm
        exact ha'ne h1.symm
      have hsubN : G.neighborFinset a' ∩ L ⊆ A.erase a' := by
        intro z hz
        obtain ⟨hzN, hzL⟩ := Finset.mem_inter.mp hz
        have hadj : G.Adj a' z := (SimpleGraph.mem_neighborFinset G a' z).mp hzN
        have hza : z ≠ a' := by intro h; rw [h] at hadj; exact G.loopless.irrefl a' hadj
        have hzp : z ≠ p := by intro h; rw [h] at hadj; exact hna'p hadj
        have hzq : z ≠ q := by intro h; rw [h] at hadj; exact hna'q hadj
        exact Finset.mem_erase.mpr ⟨hza, Finset.mem_erase.mpr ⟨hzq,
          Finset.mem_erase.mpr ⟨hzp, hzL⟩⟩⟩
      have hc := Finset.card_le_card hsubN
      rw [Finset.card_erase_of_mem ha'A, hAcard] at hc
      have h3 := hdeg3 a' ha'A
      unfold degC at h3
      omega
  · -- non-triangle: a non-adjacent pair spans a `P3` with a third middle vertex
    push Not at htri
    obtain ⟨u, huA, v, hvA, huv, hnuv⟩ := htri
    have hthird : ∃ m ∈ A, m ≠ u ∧ m ≠ v := by
      have hv' : v ∈ A.erase u := Finset.mem_erase.mpr ⟨fun h => huv h.symm, hvA⟩
      have hc : ((A.erase u).erase v).card = 1 := by
        rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem huA, hAcard]
      obtain ⟨m, hmeq⟩ := Finset.card_eq_one.mp hc
      have hmm : m ∈ (A.erase u).erase v := by rw [hmeq]; exact Finset.mem_singleton_self _
      exact ⟨m, (Finset.mem_erase.mp (Finset.mem_erase.mp hmm).2).2,
        (Finset.mem_erase.mp (Finset.mem_erase.mp hmm).2).1, (Finset.mem_erase.mp hmm).1⟩
    obtain ⟨m, hmA, hmu, hmv⟩ := hthird
    have hmq : m ≠ q := (hmemA m hmA).2.2
    have hmp : m ≠ p := (hmemA m hmA).2.1
    have hAeq : A = {u, m, v} := by
      have hsub : ({u, m, v} : Finset V) ⊆ A := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hc3 : ({u, m, v} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton]
        · simp only [Finset.mem_singleton]; exact hmv
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hmu h.symm, huv⟩
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc3, hAcard])).symm
    have hu_pq : G.Adj u p ∧ G.Adj u q := by
      obtain ⟨b, hbA, hbu, hub⟩ := hnbrA u huA
      have hbm : b = m := by
        have hb' : b ∈ ({u, m, v} : Finset V) := by rw [← hAeq]; exact hbA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
        rcases hb' with h | h | h
        · exact absurd h hbu
        · exact h
        · have hbv : b = v := h
          exact absurd (hbv ▸ hub) hnuv
      refine ⟨?_, ?_⟩
      · by_contra hcon
        have hsub : G.neighborFinset u ∩ L ⊆ ({m, q} : Finset V) := by
          intro z hz
          obtain ⟨hzN, hzL⟩ := Finset.mem_inter.mp hz
          have huz : G.Adj u z := (SimpleGraph.mem_neighborFinset G u z).mp hzN
          have hzu : z ≠ u := by intro h; rw [h] at huz; exact G.loopless.irrefl u huz
          by_cases hzp : z = p
          · exact absurd (hzp ▸ huz) hcon
          by_cases hzq : z = q
          · simp [hzq]
          have hzA : z ∈ A :=
            Finset.mem_erase.mpr ⟨hzq, Finset.mem_erase.mpr ⟨hzp, hzL⟩⟩
          have hz' : z ∈ ({u, m, v} : Finset V) := by rw [← hAeq]; exact hzA
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
          rcases hz' with rfl | rfl | rfl
          · exact absurd rfl hzu
          · simp
          · exact absurd huz hnuv
        have hc := Finset.card_le_card hsub
        have hc2 : ({m, q} : Finset V).card = 2 := Finset.card_pair hmq
        have h3 := hdeg3 u huA
        unfold degC at h3
        omega
      · by_contra hcon
        have hsub : G.neighborFinset u ∩ L ⊆ ({m, p} : Finset V) := by
          intro z hz
          obtain ⟨hzN, hzL⟩ := Finset.mem_inter.mp hz
          have huz : G.Adj u z := (SimpleGraph.mem_neighborFinset G u z).mp hzN
          have hzu : z ≠ u := by intro h; rw [h] at huz; exact G.loopless.irrefl u huz
          by_cases hzq : z = q
          · exact absurd (hzq ▸ huz) hcon
          by_cases hzp : z = p
          · simp [hzp]
          have hzA : z ∈ A :=
            Finset.mem_erase.mpr ⟨hzq, Finset.mem_erase.mpr ⟨hzp, hzL⟩⟩
          have hz' : z ∈ ({u, m, v} : Finset V) := by rw [← hAeq]; exact hzA
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
          rcases hz' with rfl | rfl | rfl
          · exact absurd rfl hzu
          · simp
          · exact absurd huz hnuv
        have hc := Finset.card_le_card hsub
        have hc2 : ({m, p} : Finset V).card = 2 := Finset.card_pair hmp
        have h3 := hdeg3 u huA
        unfold degC at h3
        omega
    have hv_pq : G.Adj v p ∧ G.Adj v q := by
      obtain ⟨b, hbA, hbv, hvb⟩ := hnbrA v hvA
      have hbm : b = m := by
        have hb' : b ∈ ({u, m, v} : Finset V) := by rw [← hAeq]; exact hbA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
        rcases hb' with h | h | h
        · have hbu2 : b = u := h
          exact absurd (hbu2 ▸ hvb) (fun h2 => hnuv h2.symm)
        · exact h
        · exact absurd h hbv
      refine ⟨?_, ?_⟩
      · by_contra hcon
        have hsub : G.neighborFinset v ∩ L ⊆ ({m, q} : Finset V) := by
          intro z hz
          obtain ⟨hzN, hzL⟩ := Finset.mem_inter.mp hz
          have hvz : G.Adj v z := (SimpleGraph.mem_neighborFinset G v z).mp hzN
          have hzv : z ≠ v := by intro h; rw [h] at hvz; exact G.loopless.irrefl v hvz
          by_cases hzp : z = p
          · exact absurd (hzp ▸ hvz) hcon
          by_cases hzq : z = q
          · simp [hzq]
          have hzA : z ∈ A :=
            Finset.mem_erase.mpr ⟨hzq, Finset.mem_erase.mpr ⟨hzp, hzL⟩⟩
          have hz' : z ∈ ({u, m, v} : Finset V) := by rw [← hAeq]; exact hzA
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
          rcases hz' with rfl | rfl | rfl
          · exact absurd hvz (fun h => hnuv h.symm)
          · simp
          · exact absurd rfl hzv
        have hc := Finset.card_le_card hsub
        have hc2 : ({m, q} : Finset V).card = 2 := Finset.card_pair hmq
        have h3 := hdeg3 v hvA
        unfold degC at h3
        omega
      · by_contra hcon
        have hsub : G.neighborFinset v ∩ L ⊆ ({m, p} : Finset V) := by
          intro z hz
          obtain ⟨hzN, hzL⟩ := Finset.mem_inter.mp hz
          have hvz : G.Adj v z := (SimpleGraph.mem_neighborFinset G v z).mp hzN
          have hzv : z ≠ v := by intro h; rw [h] at hvz; exact G.loopless.irrefl v hvz
          by_cases hzq : z = q
          · exact absurd (hzq ▸ hvz) hcon
          by_cases hzp : z = p
          · simp [hzp]
          have hzA : z ∈ A :=
            Finset.mem_erase.mpr ⟨hzq, Finset.mem_erase.mpr ⟨hzp, hzL⟩⟩
          have hz' : z ∈ ({u, m, v} : Finset V) := by rw [← hAeq]; exact hzA
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
          rcases hz' with rfl | rfl | rfl
          · exact absurd hvz (fun h => hnuv h.symm)
          · simp
          · exact absurd rfl hzv
        have hc := Finset.card_le_card hsub
        have hc2 : ({m, p} : Finset V).card = 2 := Finset.card_pair hmp
        have h3 := hdeg3 v hvA
        unfold degC at h3
        omega
    have hum : G.Adj u m := by
      obtain ⟨b, hbA, hbu, hub⟩ := hnbrA u huA
      have hb' : b ∈ ({u, m, v} : Finset V) := by rw [← hAeq]; exact hbA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
      rcases hb' with h | h | h
      · exact absurd h hbu
      · exact h ▸ hub
      · have hbv : b = v := h
        exact absurd (hbv ▸ hub) hnuv
    have hvm : G.Adj v m := by
      obtain ⟨b, hbA, hbv, hvb⟩ := hnbrA v hvA
      have hb' : b ∈ ({u, m, v} : Finset V) := by rw [← hAeq]; exact hbA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
      rcases hb' with h | h | h
      · have hbu2 : b = u := h
        exact absurd (hbu2 ▸ hvb) (fun h2 => hnuv h2.symm)
      · exact h ▸ hvb
      · exact absurd h hbv
    have hsetL : ({p, v, m, u, q} : Finset V) = L := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz
        rcases hz with h | h | h | h | h
        · rw [h]; exact hp
        · rw [h]; exact (hmemA v hvA).1
        · rw [h]; exact (hmemA m hmA).1
        · rw [h]; exact (hmemA u huA).1
        · rw [h]; exact hq
      · intro hzL
        by_cases hzp : z = p
        · exact Or.inl hzp
        by_cases hzq : z = q
        · exact Or.inr (Or.inr (Or.inr (Or.inr hzq)))
        have hzA : z ∈ A :=
          Finset.mem_erase.mpr ⟨hzq, Finset.mem_erase.mpr ⟨hzp, hzL⟩⟩
        have hz' : z ∈ ({u, m, v} : Finset V) := by rw [← hAeq]; exact hzA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
        rcases hz' with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
    have hnodup : ([p, v, m, u, q] : List V).Nodup := by
      apply nodup_of_toFinset_card_eq
      rw [show ([p, v, m, u, q] : List V).toFinset =
          ({p, v, m, u, q} : Finset V) from by simp, hsetL, hcard]
      simp
    obtain ⟨P, hP0, hPl, hPm⟩ := pathVec5_of_adj hnodup hv_pq.1.symm hvm hum.symm hu_pq.2
    refine ⟨P, ?_, hP0, hPl⟩
    intro i
    have hm := hPm i
    have hmem : ∀ x ∈ ([p, v, m, u, q] : List V), x ∈ L := by
      intro x hx
      have hx' : x ∈ ({p, v, m, u, q} : Finset V) := by simpa using hx
      rwa [hsetL] at hx'
    exact hmem _ hm

/-! ## 7. Six-vertex unique degree-2 lemma `T2` -/

/-- **T2**: a connected 6-vertex set `C` with a unique vertex `a` of `degC`-degree `2` and all
other vertices of `degC`-degree `≥ 3` is Hamiltonian, and every vertex starts a Hamilton path. -/
lemma hamFromStart_of_card_six_unique_deg2 (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V)
    (hcard : C.card = 6) (hconn : IsConnectedSet G C) (a : V) (ha : a ∈ C)
    (ha2 : degC G C a = 2) (hrest : ∀ z ∈ C, z ≠ a → 3 ≤ degC G C z)
    (u : V) (hu : u ∈ C) : HamFromStart G C u := by
  classical
  set L := C.erase a with hLdef
  have hLcard : L.card = 5 := by
    rw [hLdef, Finset.card_erase_of_mem ha, hcard]
  obtain ⟨p, q, hpq, hN⟩ := Finset.card_eq_two.mp (ha2 : (G.neighborFinset a ∩ C).card = 2)
  have hpm : p ∈ G.neighborFinset a ∩ C := by rw [hN]; simp
  have hqm : q ∈ G.neighborFinset a ∩ C := by rw [hN]; simp
  have hpC : p ∈ C := (Finset.mem_inter.mp hpm).2
  have hqC : q ∈ C := (Finset.mem_inter.mp hqm).2
  have hpa : G.Adj a p := (SimpleGraph.mem_neighborFinset G a p).mp (Finset.mem_inter.mp hpm).1
  have hqa : G.Adj a q := (SimpleGraph.mem_neighborFinset G a q).mp (Finset.mem_inter.mp hqm).1
  have hpne : p ≠ a := by intro h; rw [h] at hpa; exact G.loopless.irrefl a hpa
  have hqne : q ≠ a := by intro h; rw [h] at hqa; exact G.loopless.irrefl a hqa
  have hpL : p ∈ L := by
    rw [hLdef]; exact Finset.mem_erase.mpr ⟨hpne, hpC⟩
  have hqL : q ∈ L := by
    rw [hLdef]; exact Finset.mem_erase.mpr ⟨hqne, hqC⟩
  have hNonly : ∀ z ∈ C, G.Adj a z → z = p ∨ z = q := by
    intro z hzC haz
    have hz : z ∈ G.neighborFinset a ∩ C := by
      simp [SimpleGraph.mem_neighborFinset, haz, hzC]
    rw [hN] at hz
    simpa using hz
  have hpdeg : 2 ≤ degC G L p := by
    have h3 := hrest p hpC hpne
    rw [hLdef, degC_erase_eq_sub C ha hpa.symm]
    omega
  have hqdeg : 2 ≤ degC G L q := by
    have h3 := hrest q hqC hqne
    rw [hLdef, degC_erase_eq_sub C ha hqa.symm]
    omega
  have hLrest : ∀ z ∈ L, z ≠ p → z ≠ q → 3 ≤ degC G L z := by
    intro z hzL hzp hzq
    have hzL' : z ∈ C.erase a := hLdef ▸ hzL
    have hzC : z ∈ C := Finset.mem_of_mem_erase hzL'
    have hza : z ≠ a := (Finset.mem_erase.mp hzL').1
    have hna : ¬ G.Adj z a := by
      intro hadj
      rcases hNonly z hzC hadj.symm with h | h
      · exact hzp h
      · exact hzq h
    rw [hLdef, degC_erase_eq C hna]
    exact hrest z hzC hza
  have hLconn : IsConnectedSet G L := by
    have h := isConnectedSet_erase_of_degC_two_of_min2 G C hcard hconn a ha ha2
      (fun z hz hza => le_trans (by norm_num : 2 ≤ 3) (hrest z hz hza))
    rw [hLdef]; exact h
  obtain ⟨P, hPm, hP0, hPlast⟩ :=
    five_hamPath_twoEndpoints G L hLcard hLconn p q hpL hqL hpq hpdeg hqdeg hLrest
  have hpos : 0 < C.card := by omega
  let f : Fin C.card → V := fun i =>
    if h : i.1 = 0 then a
    else P.f ⟨i.1 - 1, by have hi := i.isLt; omega⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
    · omega
    · exfalso
      have hfi : f i = a := by simp [f, hi0]
      have hfj : f j = P.f ⟨j.1 - 1, by omega⟩ := by simp [f, hj0]
      rw [hfi, hfj] at hij
      have hmem := hPm ⟨j.1 - 1, by omega⟩
      have hne : P.f ⟨j.1 - 1, by omega⟩ ≠ a :=
        (Finset.mem_erase.mp (hLdef ▸ hmem)).1
      exact hne hij.symm
    · exfalso
      have hfj : f j = a := by simp [f, hj0]
      have hfi : f i = P.f ⟨i.1 - 1, by omega⟩ := by simp [f, hi0]
      rw [hfi, hfj] at hij
      have hmem := hPm ⟨i.1 - 1, by omega⟩
      have hne : P.f ⟨i.1 - 1, by omega⟩ ≠ a :=
        (Finset.mem_erase.mp (hLdef ▸ hmem)).1
      exact hne hij
    · have hfi : f i = P.f ⟨i.1 - 1, by omega⟩ := by simp [f, hi0]
      have hfj : f j = P.f ⟨j.1 - 1, by omega⟩ := by simp [f, hj0]
      rw [hfi, hfj] at hij
      have hv := congrArg Fin.val (P.inj hij)
      simp only at hv
      omega
  have hsub : ∀ i : Fin C.card, f i ∈ C := by
    intro i
    have hi := i.isLt
    by_cases hi0 : i.1 = 0
    · have hfi : f i = a := by simp [f, hi0]
      rw [hfi]; exact ha
    · have hfi : f i = P.f ⟨i.1 - 1, by omega⟩ := by simp [f, hi0]
      rw [hfi]
      exact Finset.mem_of_mem_erase (hLdef ▸ hPm ⟨i.1 - 1, by omega⟩)
  have hadj : ∀ i : Fin C.card,
      G.Adj (f i) (f ⟨(i.1 + 1) % C.card, Nat.mod_lt _ hpos⟩) := by
    intro i
    have hi := i.isLt
    by_cases hi0 : i.1 = 0
    · have hfi : f i = a := by simp [f, hi0]
      have hidx : (⟨(i.1 + 1) % C.card, Nat.mod_lt _ hpos⟩ : Fin C.card) =
          ⟨1, by omega⟩ := by
        apply Fin.ext
        simp only
        rw [show (i.1 + 1) % C.card = 1 by rw [hi0, hcard]]
      have hf1 : f ⟨1, by omega⟩ = p := by
        have hnot : (⟨1, by omega⟩ : Fin C.card).1 ≠ 0 := by simp
        rw [show f ⟨1, by omega⟩ = P.f ⟨(1 : ℕ) - 1, by omega⟩ from by simp [f, hnot]]
        have h0 : (⟨(1 : ℕ) - 1, by omega⟩ : Fin 5) = 0 := by apply Fin.ext; simp
        rw [h0, hP0]
      rw [hfi, hidx, hf1]
      exact hpa
    · by_cases hi5 : i.1 = 5
      · have hfi : f i = q := by
          rw [show f i = P.f ⟨i.1 - 1, by omega⟩ from by simp [f, hi0]]
          have hidx : (⟨i.1 - 1, by omega⟩ : Fin 5) = Fin.last 4 := by
            apply Fin.ext; simp [Fin.last]; omega
          rw [hidx]; exact hPlast
        have hidx : (⟨(i.1 + 1) % C.card, Nat.mod_lt _ hpos⟩ : Fin C.card) =
            ⟨0, by omega⟩ := by
          apply Fin.ext
          simp only
          rw [show (i.1 + 1) % C.card = 0 by rw [hi5, hcard]]
        have hf0 : f ⟨0, by omega⟩ = a := by simp [f]
        rw [hfi, hidx, hf0]
        exact hqa.symm
      · have hfi : f i = P.f ⟨i.1 - 1, by omega⟩ := by simp [f, hi0]
        have hidx : (⟨(i.1 + 1) % C.card, Nat.mod_lt _ hpos⟩ : Fin C.card) =
            ⟨i.1 + 1, by omega⟩ := by
          apply Fin.ext
          simp only
          rw [Nat.mod_eq_of_lt (by omega)]
        have hfnext : f ⟨i.1 + 1, by omega⟩ = P.f ⟨i.1, by omega⟩ := by
          have hnot : (⟨i.1 + 1, by omega⟩ : Fin C.card).1 ≠ 0 := by simp
          rw [show f ⟨i.1 + 1, by omega⟩ = P.f ⟨i.1 + 1 - 1, by omega⟩ from by
            simp [f, hnot]]
          have hidx2 : (⟨i.1 + 1 - 1, by omega⟩ : Fin 5) = ⟨i.1, by omega⟩ := by
            apply Fin.ext; simp
          rw [hidx2]
        rw [hfi, hidx, hfnext]
        have hk : i.1 - 1 < 4 := by omega
        have hadjP := P.adj ⟨i.1 - 1, hk⟩
        convert hadjP using 2 <;> (apply Fin.ext; simp [Fin.castSucc, Fin.succ]; try omega)
  exact hamFromStart_of_hamCycleSet G C hpos f hf_inj hsub hadj u hu

/-- **Ore, 6-vertex case**: a 6-set satisfying the Ore condition on all non-adjacent pairs is
Hamiltonian and every vertex of it starts a Hamilton path. -/
lemma hamFromStart_of_card_six_ore (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V)
    (hcard : C.card = 6)
    (hOre : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ¬ G.Adj u v → 6 ≤ degC G C u + degC G C v)
    (u : V) (hu : u ∈ C) : HamFromStart G C u := by
  have hpos : 0 < C.card := by omega
  obtain ⟨f, hinj, hsub, hadj⟩ := hamCycle_of_ore_finset G C (by omega) (by
    intro a ha b hb hab hna
    rw [hcard]
    exact hOre a ha b hb hab hna)
  exact hamFromStart_of_hamCycleSet G C hpos f hinj hsub hadj u hu

end WOWII190



