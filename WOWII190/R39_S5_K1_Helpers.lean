import WOWII190.DelZ_S5_k1_tail
import WOWII190.DelZ_S5_k1_lemmas
import WOWII190.DelZ_S5_k1_glue
import WOWII190.Theorem_S5_SmallDelta

set_option maxHeartbeats 2000000

/-!
# `R39_S5_K1_Helpers.lean` — Clean Helpers for `s = 5, k = 1, 14 ≤ n ≤ 17` (`4 ≤ Δ ≤ 7`)

Provides:
1. `k1_nonOre6_path_s5`: any 6-vertex non-Ore fibre `Ca` has a Hamiltonian path from a
   `z`-neighbor to a distinct `u`-neighbor.
2. `k1_s5_hsingle_absurd`: single-cut contradiction (`N(z) ∩ Ca = N(u) ∩ Ca = {za}`,
   `N(z) ∩ Cb = ∅`, `z ≁ u`) for all `4 ≤ Δ ≤ 7`.

0 `sorry`, 0 custom axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma fin6_nbrs_card_k1 (a b : Fin 6) (hab : a ≠ b)
    (ha : a ≠ prevIdx b) (hb : b ≠ prevIdx a) :
    3 ≤ ({prevIdx a, nextIdx a, prevIdx b, nextIdx b} : Finset (Fin 6)).card ∧
      a ∉ ({prevIdx a, nextIdx a, prevIdx b, nextIdx b} : Finset (Fin 6)) ∧
      b ∉ ({prevIdx a, nextIdx a, prevIdx b, nextIdx b} : Finset (Fin 6)) := by
  revert a b hab ha hb
  decide

private lemma exists_card_eq_three_elts_k1 {A : Finset (Fin 6)} (hA : 3 ≤ A.card) :
    ∃ a b c : Fin 6, a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < A.card)
  obtain ⟨b, hb⟩ := card_pos.mp (by rw [card_erase_of_mem ha]; omega : 0 < (A.erase a).card)
  obtain ⟨c, hc⟩ := card_pos.mp (by
    rw [card_erase_of_mem hb, card_erase_of_mem ha]; omega : 0 < ((A.erase a).erase b).card)
  exact ⟨a, b, c, ha, (mem_erase.mp hb).2, (mem_erase.mp (mem_erase.mp hc).2).2,
    (mem_erase.mp hb).1.symm, (mem_erase.mp (mem_erase.mp hc).2).1.symm, (mem_erase.mp hc).1.symm⟩

omit [Fintype V] [DecidableEq V] in
private lemma exists_single_avg_k1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) {r m : ℕ}
    (hmiss : ∀ b ∈ B, (A.filter (fun a => ¬ G.Adj a b)).card ≤ r)
    (hlt : B.card * r < (m + 1) * A.card) :
    ∃ a ∈ A, (B.filter (fun b => ¬ G.Adj a b)).card ≤ m := by
  by_contra hall
  push Not at hall
  have h1 : (m + 1) * A.card ≤ ∑ a ∈ A, (B.filter (fun b => ¬ G.Adj a b)).card := by
    calc (m + 1) * A.card = ∑ _a ∈ A, (m + 1) := by simp [mul_comm]
      _ ≤ ∑ a ∈ A, (B.filter (fun b => ¬ G.Adj a b)).card :=
        Finset.sum_le_sum fun a ha => hall a ha
  have hcomm : ∑ a ∈ A, (B.filter (fun b => ¬ G.Adj a b)).card =
      ∑ b ∈ B, (A.filter (fun a => ¬ G.Adj a b)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h2 : ∑ b ∈ B, (A.filter (fun a => ¬ G.Adj a b)).card ≤ B.card * r := by
    calc ∑ b ∈ B, (A.filter (fun a => ¬ G.Adj a b)).card
        ≤ ∑ _b ∈ B, r := Finset.sum_le_sum hmiss
      _ = B.card * r := by simp
  omega

/-- **Helper 1**: Any 6-vertex fibre `Ca` where Ore fails (`∃ x ≠ y, x ≁ y, deg_Ca x + deg_Ca y ≤ 6`)
    contains a Hamiltonian path `Pa : PathVec G 5` from a `z`-neighbor to a distinct `u`-neighbor. -/
lemma k1_nonOre6_path_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (Ca Cb : Finset V) (hza : z ∉ Ca) (hua : u ∉ Ca)
    (hp : ∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb)
    (hnab : ∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b)
    (hCa6 : Ca.card = 6)
    (hCa_min : ∀ v ∈ Ca, 3 ≤ (G.neighborFinset v ∩ Ca).card)
    (x y : V) (hxC : x ∈ Ca) (hyC : y ∈ Ca) (hxy : x ≠ y)
    (hzx : G.Adj z x) (hux : G.Adj u x) (hzy : G.Adj z y) (huy : G.Adj u y) :
    ∃ (za ua : V) (Pa : PathVec G 5),
      za ∈ Ca ∧ ua ∈ Ca ∧ za ≠ ua ∧ G.Adj z za ∧ G.Adj u ua ∧
      Pa.f 0 = za ∧ Pa.f (Fin.last 5) = ua ∧ ∀ i, Pa.f i ∈ Ca := by
  classical
  let H := G.induce (Ca : Set V)
  have hcardH : Fintype.card (Ca : Set V) = 6 := (Fintype.card_coe Ca).trans hCa6
  have hdegH : ∀ v : (Ca : Set V), H.degree v = (G.neighborFinset v.1 ∩ Ca).card := by
    intro v; rw [← H.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw; exact mem_inter.mpr ⟨(G.mem_neighborFinset v.1 w.1).mpr ((H.mem_neighborFinset v w).mp hw), w.2⟩
    · intro w1 _ w2 _ h; exact Subtype.ext h
    · intro w hw
      exact ⟨⟨w, (mem_inter.mp hw).2⟩, (H.mem_neighborFinset v ⟨w, (mem_inter.mp hw).2⟩).mpr
        ((G.mem_neighborFinset v.1 w).mp (mem_inter.mp hw).1), rfl⟩
  have ⟨C0⟩ := exists_hamCycle_of_ore H (by omega) (fun v w _ _ => by
    rw [hcardH, hdegH v, hdegH w]; have := hCa_min v.1 v.2; have := hCa_min w.1 w.2; omega)
  let C : CycleVec H 6 := hcardH ▸ C0
  by_cases hconsec : ∃ r : Fin 6,
      (G.Adj z (C.f r).1 ∧ G.Adj u (C.f (prevIdx r)).1) ∨
      (G.Adj u (C.f r).1 ∧ G.Adj z (C.f (prevIdx r)).1)
  · obtain ⟨r, hr⟩ := hconsec
    let R := C.rotate r
    let Pa : PathVec G 5 := {
      f := fun i => (R.f i).1
      inj := fun i j hij => R.inj (Subtype.ext hij)
      adj := fun t => by
        have hadj := R.adj t.castSucc
        have hnext : (⟨((t.castSucc : Fin 6).1 + 1) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = t.succ := by
          apply Fin.ext; simp only [Fin.val_castSucc, Fin.val_succ]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hnext] at hadj; exact hadj
    }
    have hPa0 : Pa.f 0 = (C.f r).1 := by
      dsimp only [Pa, R, CycleVec.rotate]
      exact congrArg (fun k => (C.f k).1) (Fin.ext (by simp [Nat.mod_eq_of_lt r.2]))
    have hPa5 : Pa.f (Fin.last 5) = (C.f (prevIdx r)).1 := by
      dsimp only [Pa, R, CycleVec.rotate, prevIdx]
      exact congrArg (fun k => (C.f k).1) (Fin.ext (by simp [Fin.last]))
    have hne_end : (C.f r).1 ≠ (C.f (prevIdx r)).1 := by
      intro h
      have h0 : r = prevIdx r := C.inj (Subtype.ext h)
      have : r.1 = (r.1 + 5) % 6 := congrArg Fin.val h0
      have hr6 := r.2; omega
    rcases hr with ⟨hzr, hup⟩ | ⟨hur, hzp⟩
    · exact ⟨(C.f r).1, (C.f (prevIdx r)).1, Pa, (C.f r).2, (C.f (prevIdx r)).2, hne_end,
        hzr, hup, hPa0, hPa5, fun i => (R.f i).2⟩
    · exact ⟨(C.f (prevIdx r)).1, (C.f r).1, Pa.reverse, (C.f (prevIdx r)).2, (C.f r).2,
        hne_end.symm, hzp, hur, by rw [PathVec.reverse_zero, hPa5],
        by rw [PathVec.reverse_last, hPa0], fun i => (R.f _).2⟩
  · push Not at hconsec
    have hC_bij : Function.Bijective C.f := ⟨C.inj, fun w => by
      haveI : Finite (Ca : Set V) := inferInstance
      have hcard_eq : Fintype.card (Fin 6) = Fintype.card (Ca : Set V) := by rw [Fintype.card_fin, hcardH]
      exact ((Fintype.bijective_iff_injective_and_card C.f).mpr ⟨C.inj, hcard_eq⟩).2 w⟩
    obtain ⟨ix, hix⟩ := hC_bij.2 ⟨x, hxC⟩
    obtain ⟨iy, hiy⟩ := hC_bij.2 ⟨y, hyC⟩
    have hixv : (C.f ix).1 = x := congrArg Subtype.val hix
    have hiyv : (C.f iy).1 = y := congrArg Subtype.val hiy
    have hixy : ix ≠ iy := fun h => hxy (by rw [← hixv, ← hiyv, h])
    have hix_np : ix ≠ prevIdx iy := fun h =>
      (hconsec iy).1 (hiyv ▸ hzy) (by rw [← h, hixv]; exact hux)
    have hiy_np : iy ≠ prevIdx ix := fun h =>
      (hconsec ix).1 (hixv ▸ hzx) (by rw [← h, hiyv]; exact huy)
    let A : Finset (Fin 6) := {prevIdx ix, nextIdx ix, prevIdx iy, nextIdx iy}
    obtain ⟨hA3, hixnA, hiynA⟩ := fin6_nbrs_card_k1 ix iy hixy hix_np hiy_np
    have hA_nozu : ∀ j ∈ A, ¬ G.Adj z (C.f j).1 ∧ ¬ G.Adj u (C.f j).1 := by
      intro j hj
      have hprev_next : ∀ a : Fin 6, prevIdx (nextIdx a) = a := by intro a; revert a; decide
      simp only [A, mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · exact ⟨fun h => (hconsec ix).2 (hixv ▸ hux) h, fun h => (hconsec ix).1 (hixv ▸ hzx) h⟩
      · exact ⟨fun h => (hconsec (nextIdx ix)).1 h (by rw [hprev_next, hixv]; exact hux),
               fun h => (hconsec (nextIdx ix)).2 h (by rw [hprev_next, hixv]; exact hzx)⟩
      · exact ⟨fun h => (hconsec iy).2 (hiyv ▸ huy) h, fun h => (hconsec iy).1 (hiyv ▸ hzy) h⟩
      · exact ⟨fun h => (hconsec (nextIdx iy)).1 h (by rw [hprev_next, hiyv]; exact huy),
               fun h => (hconsec (nextIdx iy)).2 h (by rw [hprev_next, hiyv]; exact hzy)⟩
    have hA_univ : ∀ j ∈ A, ∀ v ∈ Ca, v ≠ (C.f j).1 → G.Adj (C.f j).1 v := by
      intro j hj v hv hne
      obtain ⟨hnz, hnu⟩ := hA_nozu j hj
      have hwC : (C.f j).1 ∈ Ca := (C.f j).2
      have hNw : G.neighborFinset (C.f j).1 ⊆ Ca.erase (C.f j).1 := fun t ht => by
        have hadj := (G.mem_neighborFinset (C.f j).1 t).mp ht
        by_cases htz : t = z
        · exact absurd (htz ▸ hadj).symm hnz
        · by_cases htu : t = u
          · exact absurd (htu ▸ hadj).symm hnu
          · rcases hp t htz htu with hta | htb
            · exact mem_erase.mpr ⟨hadj.ne.symm, hta⟩
            · exact absurd hadj (hnab (C.f j).1 hwC t htb)
      have hdeg := hrest (C.f j).1 (fun h => hza (h ▸ hwC))
      rw [← G.card_neighborFinset_eq_degree] at hdeg
      have heq := Finset.eq_of_subset_of_card_le hNw (by rw [card_erase_of_mem hwC]; omega)
      have hvN : v ∈ G.neighborFinset (C.f j).1 := by rw [heq]; exact mem_erase.mpr ⟨hne, hv⟩
      exact (G.mem_neighborFinset (C.f j).1 v).mp hvN
    obtain ⟨j1, j2, j3, hj1A, hj2A, hj3A, h12, h13, h23⟩ := exists_card_eq_three_elts_k1 hA3
    set w1 := (C.f j1).1
    set w2 := (C.f j2).1
    set w3 := (C.f j3).1
    have hw1C : w1 ∈ Ca := (C.f j1).2
    have hw2C : w2 ∈ Ca := (C.f j2).2
    have hw3C : w3 ∈ Ca := (C.f j3).2
    have hne_val : ∀ a b : Fin 6, a ≠ b → (C.f a).1 ≠ (C.f b).1 := fun a b hab h =>
      hab (C.inj (Subtype.ext h))
    have hw12 : w1 ≠ w2 := hne_val j1 j2 h12
    have hw13 : w1 ≠ w3 := hne_val j1 j3 h13
    have hw23 : w2 ≠ w3 := hne_val j2 j3 h23
    have hxw1 : x ≠ w1 := hixv ▸ hne_val ix j1 (fun h => hixnA (h ▸ hj1A))
    have hxw2 : x ≠ w2 := hixv ▸ hne_val ix j2 (fun h => hixnA (h ▸ hj2A))
    have hxw3 : x ≠ w3 := hixv ▸ hne_val ix j3 (fun h => hixnA (h ▸ hj3A))
    have hyw1 : y ≠ w1 := hiyv ▸ hne_val iy j1 (fun h => hiynA (h ▸ hj1A))
    have hyw2 : y ≠ w2 := hiyv ▸ hne_val iy j2 (fun h => hiynA (h ▸ hj2A))
    have hyw3 : y ≠ w3 := hiyv ▸ hne_val iy j3 (fun h => hiynA (h ▸ hj3A))
    let S5 : Finset V := {x, y, w1, w2, w3}
    have hS5_sub : S5 ⊆ Ca := by
      intro v hv; simp only [S5, mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hS5_card : S5.card ≤ 5 := by
      have h1 := card_insert_le x {y, w1, w2, w3}
      have h2 := card_insert_le y {w1, w2, w3}
      have h3 := card_insert_le w1 {w2, w3}
      have h4 := card_insert_le w2 {w3}
      rw [card_singleton] at h4; dsimp only [S5]; omega
    obtain ⟨t, ht⟩ := card_pos.mp (by rw [Finset.card_sdiff_of_subset hS5_sub]; omega : 0 < (Ca \ S5).card)
    have htC : t ∈ Ca := (mem_sdiff.mp ht).1
    have htn : t ∉ S5 := (mem_sdiff.mp ht).2
    have htx : t ≠ x := fun h => htn (by simp [S5, h])
    have hty : t ≠ y := fun h => htn (by simp [S5, h])
    have htw1 : t ≠ w1 := fun h => htn (by simp [S5, h])
    have htw2 : t ≠ w2 := fun h => htn (by simp [S5, h])
    have htw3 : t ≠ w3 := fun h => htn (by simp [S5, h])
    let L : List V := [x, w1, t, w2, w3, y]
    have hLnodup : L.Nodup := by
      simp [L, hxw1, htx.symm, hxw2, hxw3, hxy, htw1.symm, hw12, hw13, hyw1.symm,
            htw2, htw3, hty, hw23, hyw2.symm, hyw3.symm]
    have hLchain : L.IsChain G.Adj := by
      simp only [L, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨(hA_univ j1 hj1A x hxC hxw1).symm,
             hA_univ j1 hj1A t htC htw1,
             (hA_univ j2 hj2A t htC htw2).symm,
             hA_univ j2 hj2A w3 hw3C hw23.symm,
             hA_univ j3 hj3A y hyC hyw3⟩
    obtain ⟨Pa, hPa0, hPa5, hPaL⟩ := pathVec_of_list_s5 G L (by simp [L]) hLnodup hLchain
    have hPaC : ∀ i, Pa.f i ∈ Ca := fun i => by
      have hm := hPaL i
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h <;> (rw [h]; assumption)
    have hPa0' : Pa.f 0 = x := hPa0
    have hPa5' : Pa.f (Fin.last 5) = y := by simpa [L] using hPa5
    exact ⟨x, y, Pa, hxC, hyC, hxy, hzx, huy, hPa0', hPa5', hPaC⟩

/-- **Helper 2**: Single-cut absurdity for `s = 5`, `4 ≤ Δ ≤ 7`:
    `N(z) ∩ Ca = {za}`, `N(u) ∩ Ca = {za}`, `N(z) ∩ Cb = ∅`, `¬ G.Adj z u` contradicts `Ls G < 10`. -/
lemma k1_s5_hsingle_absurd (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : u ≠ z)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hLs : Ls G < 10) {Δ : ℕ} (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7) (hn : Fintype.card V = 10 + Δ)
    (Ca Cb : Finset V) (za : V)
    (hza : z ∉ Ca) (hzb : z ∉ Cb) (hua : u ∉ Ca) (hub : u ∉ Cb) (hdj : Disjoint Ca Cb)
    (hp : ∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb)
    (hcs : Ca.card + Cb.card = 8 + Δ)
    (hnab : ∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b)
    (hCa4 : 4 ≤ Ca.card) (hCb4 : 4 ≤ Cb.card)
    (hzaC : za ∈ Ca) (hzza : G.Adj z za) (huza : G.Adj u za)
    (hZa : ∀ w ∈ Ca, G.Adj z w → w = za)
    (hUa : ∀ w ∈ Ca, G.Adj u w → w = za)
    (hZb : ∀ w ∈ Cb, ¬ G.Adj z w) (hnzu : ¬ G.Adj z u) : False := by
  classical
  have hLs_cds : ∀ D : Finset V, D.card ≤ Δ → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hDc hDconn hDdom => by
      have hls := ls_ge_of_cds G D hDconn hDdom
      have hle : (10 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
        exact_mod_cast (show 10 ≤ Fintype.card V - D.card by omega)
      linarith
  let Na := G.neighborFinset za ∩ Ca
  let Ub := G.neighborFinset u ∩ Cb
  have hNa_c : 3 ≤ Na.card := by
    have hsub : G.neighborFinset za ⊆ insert z (insert u Na) := fun y hy => by
      have hadj : G.Adj za y := (G.mem_neighborFinset za y).mp hy
      by_cases hyz : y = z
      · rw [hyz]; exact mem_insert_self z _
      · by_cases hyu : y = u
        · exact mem_insert_of_mem (by rw [hyu]; exact mem_insert_self u _)
        · rcases hp y hyz hyu with hya | hyb
          · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hy, hya⟩))
          · exact absurd hadj (hnab za hzaC y hyb)
    have h1 := card_le_card hsub; have h2 := card_insert_le (a := z) (s := insert u Na)
    have h3 := card_insert_le (a := u) (s := Na)
    have hdeg := hrest za (fun h => hza (h ▸ hzaC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hUb_c : 4 ≤ Ub.card := by
    have hsub : G.neighborFinset u ⊆ insert za Ub := fun y hy => by
      have hadj : G.Adj u y := (G.mem_neighborFinset u y).mp hy
      by_cases hyz : y = z
      · exact absurd (hyz ▸ hadj).symm hnzu
      · have hyu : y ≠ u := hadj.ne.symm
        rcases hp y hyz hyu with hya | hyb
        · rw [hUa y hya hadj]; exact mem_insert_self za _
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hy, hyb⟩)
    have h1 := card_le_card hsub; have h2 := card_insert_le (a := za) (s := Ub)
    have hdeg := hrest u huz; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hCa_nw_deg5 : ∀ w ∈ Ca, w ≠ za → G.neighborFinset w ⊆ Ca.erase w := fun w hwC hwne y hy => by
    have hadj := (G.mem_neighborFinset w y).mp hy
    by_cases hyz : y = z
    · exact absurd (hZa w hwC (hyz ▸ hadj).symm) hwne
    · by_cases hyu : y = u
      · exact absurd (hUa w hwC (hyu ▸ hadj).symm) hwne
      · rcases hp y hyz hyu with hya | hyb
        · exact mem_erase.mpr ⟨hadj.ne.symm, hya⟩
        · exact absurd hadj (hnab w hwC y hyb)
  have hCa_deg5 : ∀ w ∈ Ca, w ≠ za → 5 ≤ (G.neighborFinset w ∩ Ca).card := fun w hwC hwne => by
    have hsub : G.neighborFinset w ⊆ G.neighborFinset w ∩ Ca := fun y hy =>
      mem_inter.mpr ⟨hy, (mem_erase.mp (hCa_nw_deg5 w hwC hwne hy)).2⟩
    have hdeg := hrest w (fun h => hza (h ▸ hwC)); rw [← G.card_neighborFinset_eq_degree] at hdeg
    exact hdeg.trans (card_le_card hsub)
  have hCb_ge5 : 5 ≤ Cb.card := by
    obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < Cb.card)
    have hNw : G.neighborFinset w ⊆ insert u (Cb.erase w) := fun y hy => by
      have hadj := (G.mem_neighborFinset w y).mp hy
      by_cases hyz : y = z
      · exact absurd (hyz ▸ hadj).symm (hZb w hw)
      · by_cases hyu : y = u
        · rw [hyu]; exact mem_insert_self u _
        · rcases hp y hyz hyu with hya | hyb
          · exact absurd hadj.symm (hnab y hya w hw)
          · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, hyb⟩)
    have h1 := (card_le_card hNw).trans (card_insert_le u (Cb.erase w))
    rw [card_erase_of_mem hw] at h1
    have hdeg := hrest w (fun h => hzb (h ▸ hw)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hCa_ge6 : 6 ≤ Ca.card := by
    have hsub : Na ⊆ Ca.erase za := fun y hy =>
      mem_erase.mpr ⟨((G.mem_neighborFinset za y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
    obtain ⟨w, hw⟩ := card_pos.mp (by have := card_le_card hsub; omega : 0 < (Ca.erase za).card)
    have hwC := (mem_erase.mp hw).2; have hwne := (mem_erase.mp hw).1
    have h1 := card_le_card (hCa_nw_deg5 w hwC hwne); rw [card_erase_of_mem hwC] at h1
    have hdeg := hrest w (fun h => hza (h ▸ hwC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hfinish : ∀ (Da Db : Finset V), Da ⊆ Ca → za ∈ Da → IsConnectedSet G Da →
      (∀ v ∈ Ca, v ∈ Da ∨ ∃ d ∈ Da, G.Adj d v) →
      Db ⊆ insert u Cb → u ∈ Db → IsConnectedSet G Db →
      (∀ v ∈ Cb, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v) →
      Da.card + Db.card ≤ Δ → False := by
    intro Da Db hDaC hzaDa hDa_conn hDa_dom hDbC huDb hDb_conn hDb_dom hcard_le
    let D := Da ∪ Db
    have hDc : D.card ≤ Δ := (card_union_le Da Db).trans hcard_le
    have hD_conn : IsConnectedSet G D := isConnectedSet_union_adj_s5 G hDa_conn hDb_conn hzaDa huDb huza.symm
    have hD_dom : IsDomSet G D := fun v => by
      by_cases hvz : v = z
      · exact ⟨za, mem_union_left Db hzaDa, by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z za).mpr hzza)⟩
      · by_cases hvu : v = u
        · exact ⟨u, mem_union_right Da huDb, by rw [hvu]; exact mem_insert_self u _⟩
        · rcases hp v hvz hvu with hva | hvb
          · rcases hDa_dom v hva with hvDa | ⟨d, hd, hdv⟩
            · exact ⟨v, mem_union_left Db hvDa, mem_insert_self v _⟩
            · exact ⟨d, mem_union_left Db hd, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
          · rcases hDb_dom v hvb with hvDb | ⟨d, hd, hdv⟩
            · exact ⟨v, mem_union_right Da hvDb, mem_insert_self v _⟩
            · exact ⟨d, mem_union_right Da hd, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
    exact hLs_cds D hDc hD_conn hD_dom
  -- Construct `Db ⊆ insert u Cb` (`u ∈ Db`) dominating `Cb`, with `Db.card ≤ Cb.card - 4`:
  have hCb_cds : ∃ Db ⊆ insert u Cb, u ∈ Db ∧ IsConnectedSet G Db ∧
      (∀ v ∈ Cb, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v) ∧ Db.card ≤ Cb.card - 4 := by
    have hCb_miss : ∀ w ∈ Cb \ Ub, (Ub.filter (fun x => ¬ G.Adj x w)).card ≤ Cb.card - 6 := by
      intro w hw
      have hwC := (mem_sdiff.mp hw).1; have hwnU := (mem_sdiff.mp hw).2
      have hnu : ¬ G.Adj u w := fun h => hwnU (mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr h, hwC⟩)
      have hNw : G.neighborFinset w ⊆ Cb.erase w := fun y hy => by
        have hadj := (G.mem_neighborFinset w y).mp hy
        by_cases hyz : y = z; exact absurd (hyz ▸ hadj).symm (hZb w hwC)
        by_cases hyu : y = u; exact absurd (hyu ▸ hadj).symm hnu
        rcases hp y hyz hyu with hya | hyb
        · exact absurd hadj.symm (hnab y hya w hwC)
        · exact mem_erase.mpr ⟨hadj.ne.symm, hyb⟩
      have hsub : Ub.filter (fun x => ¬ G.Adj x w) ⊆ (Cb.erase w) \ G.neighborFinset w := fun x hx =>
        mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hwnU (h ▸ (mem_filter.mp hx).1),
          (inter_subset_right : Ub ⊆ Cb) (mem_filter.mp hx).1⟩,
          fun hm => (mem_filter.mp hx).2 ((G.mem_neighborFinset w x).mp hm).symm⟩
      have h1 := card_le_card hsub
      rw [Finset.card_sdiff_of_subset hNw, card_erase_of_mem hwC] at h1
      have hdeg := hrest w (fun h => hzb (h ▸ hwC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
    have hUb_sub : Ub ⊆ Cb := inter_subset_right
    have hCbu_c : (Cb \ Ub).card + Ub.card = Cb.card := by
      rw [Finset.card_sdiff_of_subset hUb_sub]; have := card_le_card hUb_sub; omega
    by_cases hCb5 : Cb.card = 5
    · refine ⟨{u}, singleton_subset_iff.mpr (mem_insert_self u Cb), mem_singleton_self u,
        isConnectedSet_singleton G u, fun v hv => ?_, by rw [card_singleton]; omega⟩
      by_cases hvU : v ∈ Ub
      · exact Or.inr ⟨u, mem_singleton_self u, (G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1⟩
      · exfalso
        have hnu : ¬ G.Adj u v := fun h => hvU (mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr h, hv⟩)
        have hNw : G.neighborFinset v ⊆ Cb.erase v := fun y hy => by
          have hadj := (G.mem_neighborFinset v y).mp hy
          by_cases hyz : y = z; exact absurd (hyz ▸ hadj).symm (hZb v hv)
          by_cases hyu : y = u; exact absurd (hyu ▸ hadj).symm hnu
          rcases hp y hyz hyu with hya | hyb
          · exact absurd hadj.symm (hnab y hya v hv)
          · exact mem_erase.mpr ⟨hadj.ne.symm, hyb⟩
        have h1 := card_le_card hNw; rw [card_erase_of_mem hv] at h1
        have hdeg := hrest v (fun h => hzb (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
    · by_cases hCb67 : Cb.card = 6 ∨ Cb.card = 7
      · have hlt : (Cb \ Ub).card * (Cb.card - 6) < 1 * Ub.card := by
          rcases hCb67 with h6 | h7
          · rw [h6]; simp only [Nat.sub_self, mul_zero, one_mul]; omega
          · rw [h7]; omega
        obtain ⟨vb, hvbUb, hvb0⟩ := exists_single_avg_k1 G Ub (Cb \ Ub) hCb_miss hlt
        have hvbC := hUb_sub hvbUb
        have huvb : G.Adj u vb := (G.mem_neighborFinset u vb).mp (mem_inter.mp hvbUb).1
        refine ⟨{u, vb}, insert_subset (mem_insert_self u Cb) (singleton_subset_iff.mpr (mem_insert_of_mem hvbC)),
          mem_insert_self u _, isConnectedSet_pair_s5 G huvb, fun v hv => ?_,
          (card_insert_le u {vb}).trans (by rw [card_singleton]; rcases hCb67 with h6 | h7 <;> omega)⟩
        by_cases hvU : v ∈ Ub
        · exact Or.inr ⟨u, mem_insert_self u _, (G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1⟩
        · have hv_dom : G.Adj vb v := by
            by_contra hna
            have hpos : 0 < ((Cb \ Ub).filter (fun b => ¬ G.Adj vb b)).card :=
              card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv, hvU⟩, hna⟩⟩
            omega
          exact Or.inr ⟨vb, mem_insert_of_mem (mem_singleton_self vb), hv_dom⟩
      · have hCb8 : 8 ≤ Cb.card := by omega
        have hCb9 : Cb.card ≤ 9 := by omega
        have h_uCb_conn : (G.induce ((insert u Cb : Finset V) : Set V)).Connected := by
          have hconn_set : IsConnectedSet G (insert u Cb) := ⟨⟨u, mem_insert_self u Cb⟩, fun x hx y hy => by
            have hr : ∀ t ∈ insert u Cb, ReachIn G (insert u Cb) t u := fun t ht => by
              rcases mem_insert.mp ht with heq | htC
              · rw [heq]; exact reachIn_refl (mem_insert_self u Cb)
              · by_cases htU : t ∈ Ub
                · exact ⟨Walk.cons ((G.mem_neighborFinset u t).mp (mem_inter.mp htU).1).symm Walk.nil,
                    fun s hs => by
                      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
                      rcases hs with hs1 | hs2
                      · rw [hs1]; exact mem_insert_of_mem htC
                      · rw [hs2]; exact mem_insert_self u Cb⟩
                · have h_nonempty : (G.neighborFinset t ∩ Ub).Nonempty := by
                    by_contra he; rw [not_nonempty_iff_eq_empty] at he
                    have hsub : G.neighborFinset t ∩ Cb ⊆ (Cb \ Ub).erase t := fun s hs =>
                      mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset t s).mp (mem_inter.mp hs).1)).symm,
                        mem_sdiff.mpr ⟨(mem_inter.mp hs).2, fun hsU => by
                          have : s ∈ G.neighborFinset t ∩ Ub := mem_inter.mpr ⟨(mem_inter.mp hs).1, hsU⟩
                          rw [he] at this; exact notMem_empty s this⟩⟩
                    have hnu : ¬ G.Adj u t := fun h => htU (mem_inter.mpr ⟨(G.mem_neighborFinset u t).mpr h, htC⟩)
                    have hNw : G.neighborFinset t ⊆ G.neighborFinset t ∩ Cb := fun s hs => by
                      have hadj := (G.mem_neighborFinset t s).mp hs
                      by_cases hsz : s = z; exact absurd (hsz ▸ hadj).symm (hZb t htC)
                      by_cases hsu : s = u; exact absurd (hsu ▸ hadj).symm hnu
                      rcases hp s hsz hsu with hsa | hsb
                      · exact absurd hadj.symm (hnab s hsa t htC)
                      · exact mem_inter.mpr ⟨hs, hsb⟩
                    have hdeg := hrest t (fun h => hzb (h ▸ htC)); rw [← G.card_neighborFinset_eq_degree] at hdeg
                    have h1 := (hdeg.trans (card_le_card hNw)).trans (card_le_card hsub)
                    rw [card_erase_of_mem (mem_sdiff.mpr ⟨htC, htU⟩)] at h1; omega
                  obtain ⟨u0, hu0⟩ := h_nonempty
                  have hu0U := (mem_inter.mp hu0).2
                  have hu0C := hUb_sub hu0U
                  have htu0 : G.Adj t u0 := (G.mem_neighborFinset t u0).mp (mem_inter.mp hu0).1
                  have hu0u : G.Adj u0 u := ((G.mem_neighborFinset u u0).mp (mem_inter.mp hu0U).1).symm
                  exact ⟨Walk.cons htu0 (Walk.cons hu0u Walk.nil), fun s hs => by
                    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
                    rcases hs with hs1 | hs2 | hs3
                    · rw [hs1]; exact mem_insert_of_mem htC
                    · rw [hs2]; exact mem_insert_of_mem hu0C
                    · rw [hs3]; exact mem_insert_self u Cb⟩
            exact reachIn_trans (hr x hx) (reachIn_symm (hr y hy))⟩
          exact isConnectedSet_to_induce_s5 G hconn_set
        by_cases hCbu1 : (Cb \ Ub).card ≤ 1
        · have hundom1 : ((insert u Cb).filter (fun v => v ∉ ({u} : Finset V) ∧
              ∀ d ∈ ({u} : Finset V), ¬ G.Adj d v)).card ≤ 1 := by
            have hsub : (insert u Cb).filter (fun v => v ∉ ({u} : Finset V) ∧
                ∀ d ∈ ({u} : Finset V), ¬ G.Adj d v) ⊆ Cb \ Ub := fun v hv => by
              have hv1 := (mem_filter.mp hv).1; have hv2 := (mem_filter.mp hv).2.1; have hv3 := (mem_filter.mp hv).2.2
              have hvne_u : v ≠ u := fun h => hv2 (by rw [h]; exact mem_singleton_self u)
              have hvC : v ∈ Cb := (mem_insert.mp hv1).resolve_left hvne_u
              have hvU : v ∉ Ub := fun h => hv3 u (mem_singleton_self u) ((G.mem_neighborFinset u v).mp (mem_inter.mp h).1)
              exact mem_sdiff.mpr ⟨hvC, hvU⟩
            exact (card_le_card hsub).trans hCbu1
          obtain ⟨Db, hDb_sub, huDb, hDb_c, hDb_conn, hDb_dom⟩ :=
            extend_cds_s5 G (insert u Cb) h_uCb_conn u (mem_insert_self u Cb)
              1 {u} (singleton_subset_iff.mpr (mem_insert_self u Cb))
              (mem_singleton_self u) (isConnectedSet_singleton G u) hundom1
          rw [card_singleton] at hDb_c
          refine ⟨Db, hDb_sub, huDb, hDb_conn, fun v hv => hDb_dom v (mem_insert_of_mem hv), by omega⟩
        · have hlt_vb : ∃ vb ∈ Ub, (Cb \ Ub).card - ((Cb \ Ub).filter (fun b => ¬ G.Adj vb b)).card ≥ 2 := by
            by_contra hall; push Not at hall
            have hbig : ∀ vb ∈ Ub, (Cb \ Ub).card - 1 ≤ ((Cb \ Ub).filter (fun b => ¬ G.Adj vb b)).card :=
              fun vb hvb => by have := hall vb hvb; omega
            have h1 : Ub.card * ((Cb \ Ub).card - 1) ≤ ∑ vb ∈ Ub, ((Cb \ Ub).filter (fun b => ¬ G.Adj vb b)).card := by
              calc Ub.card * ((Cb \ Ub).card - 1) = ∑ _vb ∈ Ub, ((Cb \ Ub).card - 1) := by simp
                _ ≤ ∑ vb ∈ Ub, ((Cb \ Ub).filter (fun b => ¬ G.Adj vb b)).card := Finset.sum_le_sum hbig
            have hcomm : ∑ vb ∈ Ub, ((Cb \ Ub).filter (fun b => ¬ G.Adj vb b)).card =
                ∑ b ∈ Cb \ Ub, (Ub.filter (fun vb => ¬ G.Adj vb b)).card := by
              simp only [Finset.card_filter]; exact Finset.sum_comm
            have h2 : ∑ b ∈ Cb \ Ub, (Ub.filter (fun vb => ¬ G.Adj vb b)).card ≤ (Cb \ Ub).card * (Cb.card - 6) := by
              calc ∑ b ∈ Cb \ Ub, (Ub.filter (fun vb => ¬ G.Adj vb b)).card
                  ≤ ∑ _b ∈ Cb \ Ub, (Cb.card - 6) := Finset.sum_le_sum hCb_miss
                _ = (Cb \ Ub).card * (Cb.card - 6) := by simp
            have h3 : Ub.card * ((Cb \ Ub).card - 1) ≤ (Cb \ Ub).card * (Cb.card - 6) := h1.trans (hcomm ▸ h2)
            have hCbu_le : (Cb \ Ub).card ≤ 5 := by omega
            rcases (show (Cb \ Ub).card = 2 ∨ (Cb \ Ub).card = 3 ∨
                (Cb \ Ub).card = 4 ∨ (Cb \ Ub).card = 5 by omega) with
                hk | hk | hk | hk <;>
              (rw [hk] at h3 hCbu_c;
               rcases (show Cb.card = 8 ∨ Cb.card = 9 by omega) with hcb | hcb <;>
                 (rw [hcb] at h3 hCbu_c; try omega))
          obtain ⟨vb, hvbUb, hvb_ge2⟩ := hlt_vb
          have hvbC := hUb_sub hvbUb
          have huvb : G.Adj u vb := (G.mem_neighborFinset u vb).mp (mem_inter.mp hvbUb).1
          have hundom_le : ((insert u Cb).filter (fun v => v ∉ ({u, vb} : Finset V) ∧
              ∀ d ∈ ({u, vb} : Finset V), ¬ G.Adj d v)).card ≤ Cb.card - 6 := by
            have hsub : (insert u Cb).filter (fun v => v ∉ ({u, vb} : Finset V) ∧
                ∀ d ∈ ({u, vb} : Finset V), ¬ G.Adj d v) ⊆ (Cb \ Ub).filter (fun b => ¬ G.Adj vb b) := by
              intro v hv
              have hv1 := (mem_filter.mp hv).1; have hv2 := (mem_filter.mp hv).2.1; have hv3 := (mem_filter.mp hv).2.2
              have hvne_u : v ≠ u := fun h => hv2 (by rw [h]; exact mem_insert_self u _)
              have hvC : v ∈ Cb := (mem_insert.mp hv1).resolve_left hvne_u
              have hvU : v ∉ Ub := fun h => hv3 u (mem_insert_self u _) ((G.mem_neighborFinset u v).mp (mem_inter.mp h).1)
              exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvC, hvU⟩, hv3 vb (mem_insert_of_mem (mem_singleton_self vb))⟩
            have h1 := card_le_card hsub
            have h2 := card_le_card (filter_subset (fun b => ¬ G.Adj vb b) (Cb \ Ub))
            omega
          obtain ⟨Db, hDb_sub, huDb, hDb_c, hDb_conn, hDb_dom⟩ :=
            extend_cds_s5 G (insert u Cb) h_uCb_conn u (mem_insert_self u Cb)
              (Cb.card - 6) {u, vb}
              (insert_subset (mem_insert_self u Cb) (singleton_subset_iff.mpr (mem_insert_of_mem hvbC)))
              (mem_insert_self u _) (isConnectedSet_pair_s5 G huvb) hundom_le
          have h2c : ({u, vb} : Finset V).card ≤ 2 := (card_insert_le u {vb}).trans (by rw [card_singleton])
          refine ⟨Db, hDb_sub, huDb, hDb_conn, fun v hv => hDb_dom v (mem_insert_of_mem hv), by omega⟩
  obtain ⟨Db, hDbC, huDb, hDb_conn, hDb_dom, hDb_budget⟩ := hCb_cds
  let Ba := Ca \ insert za Na
  have hNa_sub : Na ⊆ Ca := inter_subset_right
  have hza_nNa : za ∉ Na := fun h => G.irrefl ((G.mem_neighborFinset za za).mp (mem_inter.mp h).1)
  have hBa_c : (insert za Na).card + Ba.card = Ca.card := by
    rw [Finset.card_sdiff_of_subset (insert_subset hzaC hNa_sub)]
    have := card_le_card (insert_subset hzaC hNa_sub); omega
  have hBa_eq_sum : Na.card + 1 + Ba.card = Ca.card := by
    rw [card_insert_of_notMem hza_nNa] at hBa_c; omega
  have hBa_le : Ba.card ≤ Ca.card - 4 := by omega
  have hBa_miss : ∀ w ∈ Ba, (Na.filter (fun x => ¬ G.Adj x w)).card ≤ Ca.card - 6 := fun w hw => by
    have hwC := (mem_sdiff.mp hw).1; have hwn := (mem_sdiff.mp hw).2
    have hwne : w ≠ za := fun h => hwn (h ▸ mem_insert_self za Na)
    have hNw := hCa_nw_deg5 w hwC hwne
    have hsub : Na.filter (fun x => ¬ G.Adj x w) ⊆ (Ca.erase w) \ G.neighborFinset w := fun x hx =>
      mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hwn (mem_insert_of_mem (h ▸ (mem_filter.mp hx).1)),
        hNa_sub (mem_filter.mp hx).1⟩,
        fun hm => (mem_filter.mp hx).2 ((G.mem_neighborFinset w x).mp hm).symm⟩
    have h1 := card_le_card hsub
    rw [Finset.card_sdiff_of_subset hNw, card_erase_of_mem hwC] at h1
    have hdeg := hrest w (fun h => hza (h ▸ hwC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  by_cases hCa7 : Ca.card ≤ 7
  · have hva_all : ∃ va ∈ Na, ∀ w ∈ Ba, G.Adj va w := by
      by_cases h6 : Ca.card = 6
      · have hlt : Ba.card * (Ca.card - 6) < 1 * Na.card := by
          rw [h6]; simp only [Nat.sub_self, mul_zero, one_mul]; omega
        obtain ⟨va, hvaNa, hva0⟩ := exists_single_avg_k1 G Na Ba hBa_miss hlt
        refine ⟨va, hvaNa, fun w hw => ?_⟩
        by_contra hna
        have hpos : 0 < (Ba.filter (fun b => ¬ G.Adj va b)).card :=
          card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, hna⟩⟩
        omega
      · have h7 : Ca.card = 7 := by omega
        by_cases hBa2 : Ba.card ≤ 2
        · have hlt : Ba.card * (Ca.card - 6) < 1 * Na.card := by rw [h7]; omega
          obtain ⟨va, hvaNa, hva0⟩ := exists_single_avg_k1 G Na Ba hBa_miss hlt
          refine ⟨va, hvaNa, fun w hw => ?_⟩
          by_contra hna
          have hpos : 0 < (Ba.filter (fun b => ¬ G.Adj va b)).card :=
            card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, hna⟩⟩
          omega
        · by_cases hNa4 : 4 ≤ Na.card
          · have hlt : Ba.card * (Ca.card - 6) < 1 * Na.card := by rw [h7]; omega
            obtain ⟨va, hvaNa, hva0⟩ := exists_single_avg_k1 G Na Ba hBa_miss hlt
            refine ⟨va, hvaNa, fun w hw => ?_⟩
            by_contra hna
            have hpos : 0 < (Ba.filter (fun b => ¬ G.Adj va b)).card :=
              card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, hna⟩⟩
            omega
          · have hBa3 : Ba.card = 3 := by omega
            have hNa3 : Na.card = 3 := by omega
            obtain ⟨va, hvaNa⟩ := card_pos.mp (by omega : 0 < Na.card)
            refine ⟨va, hvaNa, fun w hw => ?_⟩
            have hwC := (mem_sdiff.mp hw).1; have hwn := (mem_sdiff.mp hw).2
            have hwne : w ≠ za := fun h => hwn (h ▸ mem_insert_self za Na)
            have hsub : G.neighborFinset w ∩ Ca ⊆ Na ∪ Ba.erase w := fun t ht => by
              have htC := (mem_inter.mp ht).2
              have hwt := (G.mem_neighborFinset w t).mp (mem_inter.mp ht).1
              by_cases htn : t ∈ insert za Na
              · rcases mem_insert.mp htn with heq | htNa
                · exact absurd (heq ▸ hwt).symm (fun h => hwn (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset za w).mpr h, hwC⟩)))
                · exact mem_union_left _ htNa
              · exact mem_union_right _ (mem_erase.mpr ⟨hwt.ne.symm, mem_sdiff.mpr ⟨htC, htn⟩⟩)
            have hdeg_w := hCa_deg5 w hwC hwne
            have hdisj_nb : Disjoint Na (Ba.erase w) := by
              rw [Finset.disjoint_left]; intro t ht1 ht2
              exact (mem_sdiff.mp (mem_erase.mp ht2).2).2 (mem_insert_of_mem ht1)
            have h_eq : G.neighborFinset w ∩ Ca = Na ∪ Ba.erase w :=
              eq_of_subset_of_card_le hsub (by
                rw [card_union_of_disjoint hdisj_nb, card_erase_of_mem hw, hBa3, hNa3]; omega)
            have hva_in : va ∈ G.neighborFinset w ∩ Ca := by
              rw [h_eq]; exact mem_union_left _ hvaNa
            exact ((G.mem_neighborFinset w va).mp (mem_inter.mp hva_in).1).symm
    obtain ⟨va, hvaNa, hva_all⟩ := hva_all
    have hvaC := hNa_sub hvaNa
    have hzava : G.Adj za va := (G.mem_neighborFinset za va).mp (mem_inter.mp hvaNa).1
    refine hfinish {za, va} Db (insert_subset hzaC (singleton_subset_iff.mpr hvaC))
      (mem_insert_self za _) (isConnectedSet_pair_s5 G hzava) (fun v hv => ?_)
      hDbC huDb hDb_conn hDb_dom (by
        have := card_insert_le za {va}; rw [card_singleton] at this; omega)
    by_cases hvz : v = za; exact Or.inl (by simp [hvz])
    by_cases hvN : v ∈ Na; exact Or.inr ⟨za, mem_insert_self za _, (G.mem_neighborFinset za v).mp (mem_inter.mp hvN).1⟩
    exact Or.inr ⟨va, mem_insert_of_mem (mem_singleton_self va),
      hva_all v (mem_sdiff.mpr ⟨hv, fun h => by
        rcases mem_insert.mp h with heq | h'; exact hvz heq; exact hvN h'⟩)⟩
  · have hCa8 : 8 ≤ Ca.card := by omega
    have hCa10 : Ca.card ≤ 10 := by omega
    have hCa_conn : (G.induce (Ca : Set V)).Connected := by
      haveI : Nonempty (Ca : Set V) := ⟨⟨za, hzaC⟩⟩
      by_contra hnc
      let K : Finset V := Ca.filter (fun w => ∃ hw : w ∈ Ca, (G.induce (Ca : Set V)).Reachable ⟨za, hzaC⟩ ⟨w, hw⟩)
      have hK_sub : K ⊆ Ca := filter_subset _ _
      have hzaK : za ∈ K := mem_filter.mpr ⟨hzaC, hzaC, SimpleGraph.Reachable.refl _⟩
      have hNaK : Na ⊆ K := fun v hv => by
        have hvC := hNa_sub hv
        have hzv := (G.mem_neighborFinset za v).mp (mem_inter.mp hv).1
        exact mem_filter.mpr ⟨hvC, hvC, SimpleGraph.Adj.reachable (show (G.induce (Ca : Set V)).Adj ⟨za, hzaC⟩ ⟨v, hvC⟩ from hzv)⟩
      have hCaK_ne : (Ca \ K).Nonempty := by
        by_contra he; rw [not_nonempty_iff_eq_empty] at he
        have hKeq : K = Ca := Finset.Subset.antisymm hK_sub (fun v hv => by
          by_contra hnv
          have : v ∈ Ca \ K := mem_sdiff.mpr ⟨hv, hnv⟩
          rw [he] at this; exact notMem_empty v this)
        exact hnc (SimpleGraph.Connected.mk fun ⟨a, ha⟩ ⟨b, hb⟩ => by
          have haK : a ∈ K := hKeq ▸ ha; have hbK : b ∈ K := hKeq ▸ hb
          exact ((mem_filter.mp haK).2.choose_spec).symm.trans (mem_filter.mp hbK).2.choose_spec)
      obtain ⟨w0, hw0⟩ := hCaK_ne
      have hw0C := (mem_sdiff.mp hw0).1; have hw0nK := (mem_sdiff.mp hw0).2
      have hclosed : ∀ x ∈ Ca \ K, ∀ y : V, G.Adj x y → y ∈ Ca \ K := fun x hx y hxy => by
        have hxC := (mem_sdiff.mp hx).1; have hxnK := (mem_sdiff.mp hx).2
        have hxne : x ≠ za := fun h => hxnK (h ▸ hzaK)
        have hy_in := hCa_nw_deg5 x hxC hxne ((G.mem_neighborFinset x y).mpr hxy)
        have hyC := (mem_erase.mp hy_in).2
        refine mem_sdiff.mpr ⟨hyC, fun hyK => hxnK ?_⟩
        have hreach : (G.induce (Ca : Set V)).Reachable ⟨za, hzaC⟩ ⟨x, hxC⟩ :=
          (mem_filter.mp hyK).2.choose_spec.trans
            (SimpleGraph.Adj.reachable (show (G.induce (Ca : Set V)).Adj ⟨y, hyC⟩ ⟨x, hxC⟩ from hxy.symm))
        exact mem_filter.mpr ⟨hxC, hxC, hreach⟩
      have hle6 : 6 ≤ (Ca \ K).card := by
        have hsub : insert w0 (G.neighborFinset w0 ∩ Ca) ⊆ Ca \ K := fun y hy => by
          rcases mem_insert.mp hy with rfl | hy'
          · exact hw0
          · exact hclosed w0 hw0 y ((G.mem_neighborFinset w0 y).mp (mem_inter.mp hy').1)
        have hw0_notin : w0 ∉ G.neighborFinset w0 ∩ Ca := fun h => G.irrefl ((G.mem_neighborFinset w0 w0).mp (mem_inter.mp h).1)
        have := card_le_card hsub; rw [card_insert_of_notMem hw0_notin] at this
        have := hCa_deg5 w0 hw0C (fun h => hw0nK (h ▸ hzaK)); omega
      have hCaK_le6 : (Ca \ K).card ≤ 6 := by
        have hsub : Ca \ K ⊆ Ba := fun v hv => by
          have hvC := (mem_sdiff.mp hv).1; have hvnK := (mem_sdiff.mp hv).2
          exact mem_sdiff.mpr ⟨hvC, fun h => by
            rcases mem_insert.mp h with heq | h'
            · exact hvnK (heq ▸ hzaK)
            · exact hvnK (hNaK h')⟩
        exact (card_le_card hsub).trans (hBa_le.trans (by omega))
      have hne_comp : (Finset.univ \ (Ca \ K)).Nonempty :=
        ⟨z, mem_sdiff.mpr ⟨mem_univ z, fun h => hza (mem_sdiff.mp h).1⟩⟩
      obtain ⟨a, ha, b, hb, hab⟩ := exists_edge_leaving_k1 G hConn (Ca \ K) ⟨w0, hw0⟩ hne_comp
      exact hb (hclosed a ha b hab)
    have h_da_ex : ∃ Da ⊆ Ca, za ∈ Da ∧ Da.card ≤ Ca.card - 4 ∧ IsConnectedSet G Da ∧
        ∀ v ∈ Ca, v ∈ Da ∨ ∃ d ∈ Da, G.Adj d v := by
      by_cases hex2 : ∃ va ∈ Na, 2 ≤ (Ba.filter (fun b => G.Adj va b)).card
      · obtain ⟨va, hvaNa, hva2⟩ := hex2
        have hvaC := hNa_sub hvaNa
        have hzava : G.Adj za va := (G.mem_neighborFinset za va).mp (mem_inter.mp hvaNa).1
        have hrest_le : (Ca.filter (fun v => v ∉ ({za, va} : Finset V) ∧
            ∀ d ∈ ({za, va} : Finset V), ¬ G.Adj d v)).card ≤ Ba.card - 2 := by
          have hsub : Ca.filter (fun v => v ∉ ({za, va} : Finset V) ∧
              ∀ d ∈ ({za, va} : Finset V), ¬ G.Adj d v) ⊆ Ba \ Ba.filter (fun b => G.Adj va b) := fun v hv => by
            have hvC := (mem_filter.mp hv).1; have hvn := (mem_filter.mp hv).2.1; have hno := (mem_filter.mp hv).2.2
            have hvne : v ≠ za := fun h => hvn (by rw [h]; exact mem_insert_self za _)
            have hvnNa : v ∉ Na := fun h => hno za (mem_insert_self za _) ((G.mem_neighborFinset za v).mp (mem_inter.mp h).1)
            exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hvC, fun h => by
              rcases mem_insert.mp h with heq | h'; exact hvne heq; exact hvnNa h'⟩,
              fun h => hno va (mem_insert_of_mem (mem_singleton_self va)) (mem_filter.mp h).2⟩
          have h1 := card_le_card hsub
          rw [Finset.card_sdiff_of_subset (filter_subset _ _)] at h1; omega
        obtain ⟨Da, hDaC, hzaDa, hDac, hDa_conn, hDa_dom⟩ :=
          extend_cds_s5 G Ca hCa_conn za hzaC (Ba.card - 2) {za, va}
            (insert_subset hzaC (singleton_subset_iff.mpr hvaC))
            (mem_insert_self za _) (isConnectedSet_pair_s5 G hzava) hrest_le
        have h2c : ({za, va} : Finset V).card ≤ 2 := (card_insert_le za {va}).trans (by rw [card_singleton])
        exact ⟨Da, hDaC, hzaDa, by omega, hDa_conn, hDa_dom⟩
      · push Not at hex2
        have hsum_ub : ∑ b ∈ Ba, (Na.filter (fun x => G.Adj x b)).card ≤ Na.card := by
          have hcomm : ∑ b ∈ Ba, (Na.filter (fun x => G.Adj x b)).card =
              ∑ va ∈ Na, (Ba.filter (fun b => G.Adj va b)).card := by
            simp only [Finset.card_filter]; exact Finset.sum_comm
          rw [hcomm]
          calc ∑ va ∈ Na, (Ba.filter (fun b => G.Adj va b)).card
              ≤ ∑ _va ∈ Na, 1 := Finset.sum_le_sum fun va hva => Nat.le_of_lt_succ (hex2 va hva)
            _ = Na.card := by simp
        by_cases hBa_small : Ba.card ≤ Ca.card - 5
        · obtain ⟨Da, hDaC, hzaDa, hDac, hDa_conn, hDa_dom⟩ :=
            extend_cds_s5 G Ca hCa_conn za hzaC Ba.card {za}
              (singleton_subset_iff.mpr hzaC) (mem_singleton_self za) (isConnectedSet_singleton G za)
              (by
                have hsub : Ca.filter (fun v => v ∉ ({za} : Finset V) ∧
                    ∀ d ∈ ({za} : Finset V), ¬ G.Adj d v) ⊆ Ba := fun v hv => by
                  have hvC := (mem_filter.mp hv).1; have hvn := (mem_filter.mp hv).2.1; have hno := (mem_filter.mp hv).2.2
                  refine mem_sdiff.mpr ⟨hvC, fun h => ?_⟩
                  rcases mem_insert.mp h with heq | h'
                  · exact hvn (heq ▸ mem_singleton_self _)
                  · exact hno za (mem_singleton_self za) ((G.mem_neighborFinset za v).mp (mem_inter.mp h').1)
                exact card_le_card hsub)
          rw [card_singleton] at hDac
          exact ⟨Da, hDaC, hzaDa, by omega, hDa_conn, hDa_dom⟩
        · have hBa_eq : Ba.card = Ca.card - 4 := by omega
          have hNa3 : Na.card = 3 := by omega
          have hsum_lb : ∀ w ∈ Ba, 5 ≤ (Ba.filter (fun b => G.Adj b w)).card + (Na.filter (fun x => G.Adj x w)).card := by
            intro w hw
            have hwC := (mem_sdiff.mp hw).1; have hwn := (mem_sdiff.mp hw).2
            have hwne : w ≠ za := fun h => hwn (h ▸ mem_insert_self za Na)
            have hsub : G.neighborFinset w ∩ Ca ⊆ Ba.filter (fun b => G.Adj b w) ∪ Na.filter (fun x => G.Adj x w) := fun t ht => by
              have htC := (mem_inter.mp ht).2; have hwt := (G.mem_neighborFinset w t).mp (mem_inter.mp ht).1
              by_cases htn : t ∈ insert za Na
              · rcases mem_insert.mp htn with heq | htNa
                · exact absurd (heq ▸ hwt).symm (fun h => hwn (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset za w).mpr h, hwC⟩)))
                · exact mem_union_right _ (mem_filter.mpr ⟨htNa, hwt.symm⟩)
              · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨htC, htn⟩, hwt.symm⟩)
            have h1 := (card_le_card hsub).trans (card_union_le _ _)
            have := hCa_deg5 w hwC hwne; omega
          by_cases hCa89 : Ca.card ≤ 9
          · exfalso
            have hlb_each : ∀ b ∈ Ba, (if Ca.card = 8 then 2 else 1) ≤ (Na.filter (fun x => G.Adj x b)).card := fun b hb => by
              have h1 := hsum_lb b hb
              have h2 : (Ba.filter (fun x => G.Adj x b)).card ≤ Ba.card - 1 := by
                have hsub : Ba.filter (fun x => G.Adj x b) ⊆ Ba.erase b := fun x hx =>
                  mem_erase.mpr ⟨G.ne_of_adj (mem_filter.mp hx).2, (mem_filter.mp hx).1⟩
                exact (card_le_card hsub).trans (by rw [card_erase_of_mem hb])
              split_ifs <;> omega
            have hsum2 : Ba.card * (if Ca.card = 8 then 2 else 1) ≤ ∑ b ∈ Ba, (Na.filter (fun x => G.Adj x b)).card := by
              calc Ba.card * (if Ca.card = 8 then 2 else 1) = ∑ _b ∈ Ba, (if Ca.card = 8 then 2 else 1) := by simp
                _ ≤ ∑ b ∈ Ba, (Na.filter (fun x => G.Adj x b)).card := Finset.sum_le_sum hlb_each
            rcases (show Ca.card = 8 ∨ Ca.card = 9 by omega) with hc8 | hc9
            · rw [hc8] at hsum2 hBa_eq; simp only [ite_true] at hsum2; omega
            · rw [hc9] at hsum2 hBa_eq; simp only [show ¬ ((9 : ℕ) = 8) by omega, ite_false] at hsum2; omega
          · have hCa10_eq : Ca.card = 10 := by omega
            have hBa6 : Ba.card = 6 := by omega
            have hex_w1 : ∃ w1 ∈ Ba, (Na.filter (fun x => G.Adj x w1)).card = 0 := by
              by_contra hall; push Not at hall
              have hsum2 : Ba.card * 1 ≤ ∑ b ∈ Ba, (Na.filter (fun x => G.Adj x b)).card := by
                calc Ba.card * 1 = ∑ _b ∈ Ba, 1 := by simp
                  _ ≤ ∑ b ∈ Ba, (Na.filter (fun x => G.Adj x b)).card :=
                    Finset.sum_le_sum fun b hb => Nat.pos_of_ne_zero (hall b hb)
              omega
            obtain ⟨w1, hw1Ba, hw1_noNa⟩ := hex_w1
            have hw1_all : ∀ b ∈ Ba, b ≠ w1 → G.Adj w1 b := fun b hb hne => by
              have h1' := hsum_lb w1 hw1Ba
              rw [hw1_noNa, add_zero] at h1'
              have hsub : Ba.filter (fun x => G.Adj x w1) ⊆ Ba.erase w1 := fun x hx =>
                mem_erase.mpr ⟨G.ne_of_adj (mem_filter.mp hx).2, (mem_filter.mp hx).1⟩
              have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hw1Ba, hBa6]; exact h1')
              have hmem : b ∈ Ba.filter (fun x => G.Adj x w1) := heq ▸ mem_erase.mpr ⟨hne, hb⟩
              exact (mem_filter.mp hmem).2.symm
            obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < Ba.card)
            obtain ⟨c, hc, d, hdC, hd_notin, hcd⟩ := exists_edge_leaving_sub_s5 G Ca (insert za Na) hCa_conn
              (insert_subset hzaC hNa_sub) (mem_insert_self za Na) (mem_sdiff.mp hb0).1 (mem_sdiff.mp hb0).2
            have hdBa : d ∈ Ba := mem_sdiff.mpr ⟨hdC, hd_notin⟩
            have hc_ne_za : c ≠ za := fun h => hd_notin (mem_insert_of_mem (mem_inter.mpr
              ⟨(G.mem_neighborFinset za d).mpr (h ▸ hcd), hdC⟩))
            have hcNa : c ∈ Na := (mem_insert.mp hc).resolve_left hc_ne_za
            have hzac : G.Adj za c := (G.mem_neighborFinset za c).mp (mem_inter.mp hcNa).1
            by_cases hdw1 : d = w1
            · have h3c : ({za, c, w1} : Finset V).card ≤ 6 :=
                (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton]; omega)))
              refine ⟨{za, c, w1}, insert_subset hzaC (insert_subset (hNa_sub hcNa) (singleton_subset_iff.mpr (mem_sdiff.mp hw1Ba).1)),
                mem_insert_self _ _, by omega,
                isConnectedSet_insert_of_adj G (isConnectedSet_pair_s5 G (hdw1 ▸ hcd))
                  (mem_insert_self c _) hzac,
                fun v hv => ?_⟩
              by_cases hvz : v = za; exact Or.inl (by simp [hvz])
              by_cases hvN : v ∈ Na; exact Or.inr ⟨za, mem_insert_self _ _, (G.mem_neighborFinset za v).mp (mem_inter.mp hvN).1⟩
              have hvBa : v ∈ Ba := mem_sdiff.mpr ⟨hv, fun h => by
                rcases mem_insert.mp h with heq | h'; exact hvz heq; exact hvN h'⟩
              by_cases hvw1 : v = w1; exact Or.inl (by simp [hvw1])
              exact Or.inr ⟨w1, by simp, hw1_all v hvBa hvw1⟩
            · have hw1d : G.Adj w1 d := hw1_all d hdBa hdw1
              have hconn3 : IsConnectedSet G {za, c, d} := by
                have h1 : IsConnectedSet G {d, c, za} := isConnectedSet_insert_of_adj G
                  (isConnectedSet_pair_s5 G hzac.symm) (mem_insert_self c _) hcd.symm
                have hset : ({d, c, za} : Finset V) = {za, c, d} := by ext x; simp [or_left_comm, or_comm]
                rwa [← hset]
              have hconn4 : IsConnectedSet G {za, c, d, w1} := by
                have h1 : IsConnectedSet G {w1, za, c, d} := isConnectedSet_insert_of_adj G hconn3
                  (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self d))) hw1d
                have hset : ({w1, za, c, d} : Finset V) = {za, c, d, w1} := by ext x; simp [or_left_comm, or_comm]
                rwa [← hset]
              have h4c : ({za, c, d, w1} : Finset V).card ≤ 6 :=
                (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ
                  ((card_insert_le _ _).trans (by rw [card_singleton]; omega)))))
              refine ⟨{za, c, d, w1},
                insert_subset hzaC (insert_subset (hNa_sub hcNa) (insert_subset hdC (singleton_subset_iff.mpr (mem_sdiff.mp hw1Ba).1))),
                mem_insert_self _ _, by omega, hconn4, fun v hv => ?_⟩
              by_cases hvz : v = za; exact Or.inl (by simp [hvz])
              by_cases hvN : v ∈ Na; exact Or.inr ⟨za, mem_insert_self _ _, (G.mem_neighborFinset za v).mp (mem_inter.mp hvN).1⟩
              have hvBa : v ∈ Ba := mem_sdiff.mpr ⟨hv, fun h => by
                rcases mem_insert.mp h with heq | h'; exact hvz heq; exact hvN h'⟩
              by_cases hvw1 : v = w1; exact Or.inl (by simp [hvw1])
              exact Or.inr ⟨w1, by simp, hw1_all v hvBa hvw1⟩
    obtain ⟨Da, hDaC, hzaDa, hDac, hDa_conn, hDa_dom⟩ := h_da_ex
    exact hfinish Da Db hDaC hzaDa hDa_conn hDa_dom hDbC huDb hDb_conn hDb_dom (by omega)

end WOWII190
