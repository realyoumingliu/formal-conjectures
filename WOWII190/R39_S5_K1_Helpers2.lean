import WOWII190.R39_S5_K1_Helpers

set_option maxHeartbeats 2000000

/-!
# `R39_S5_K1_Helpers2.lean` — Closing `Cb.card = 4` and `Ca.card = 6` (`s = 5, k = 1, 14 ≤ n ≤ 17`)

Provides:
1. `k1_s5_cb4_close`: closes `Cb.card = 4` (`8 ≤ Ca.card ≤ 11`, `Δ = Ca.card - 4`).
2. `k1_s5_ca6_close`: closes `Ca.card = 6, ¬ Ore Ca` (`6 ≤ Cb.card ≤ 9`, `4 ≤ Δ ≤ 7`).

0 `sorry`, 0 custom axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma induce_deg_eq_inter_k1 (G : SimpleGraph V) [DecidableRel G.Adj]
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

omit [Fintype V] [DecidableEq V] in
private lemma exists_single_avg_ge_k1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) {r m : ℕ}
    (hsum : A.card * r < ∑ a ∈ A, (B.filter (fun b => G.Adj a b)).card)
    (hm : m = r + 1) :
    ∃ a ∈ A, m ≤ (B.filter (fun b => G.Adj a b)).card := by
  by_contra hall; push Not at hall
  have h1 : ∑ a ∈ A, (B.filter (fun b => G.Adj a b)).card ≤ A.card * r := by
    calc ∑ a ∈ A, (B.filter (fun b => G.Adj a b)).card
        ≤ ∑ _a ∈ A, r := Finset.sum_le_sum fun a ha => by have := hall a ha; omega
      _ = A.card * r := by simp
  omega

/-- Splice a `PathVec G 5` in `Ca` (`z ~ Pa.f 0`, `u ~ Pa.f 5`) with any Hamiltonian
    `PathVec G (Cb.card - 1)` in `Cb` starting at `ub` (`u ~ ub`). -/
lemma splice_ca6_cb_path_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) (huz : u ≠ z)
    (Ca Cb : Finset V) (hza : z ∉ Ca) (hzb : z ∉ Cb) (hua : u ∉ Ca) (hub : u ∉ Cb)
    (hdj : Disjoint Ca Cb) (hCa6 : Ca.card = 6) (hCb1 : 1 ≤ Cb.card)
    (hcs : Ca.card + Cb.card + 2 = Fintype.card V)
    (Pa : PathVec G 5) (hPaC : ∀ i, Pa.f i ∈ Ca)
    (hz0 : G.Adj z (Pa.f 0)) (hu5 : G.Adj u (Pa.f (Fin.last 5)))
    (Pb : PathVec G (Cb.card - 1)) (hPbC : ∀ i, Pb.f i ∈ Cb)
    (hub_adj : G.Adj u (Pb.f 0)) : IsTraceable G := by
  let Qa := Pa.consHead z (fun i h => hza (h ▸ hPaC i)) hz0
  let Qb := Pb.consHead u (fun i h => hub (h ▸ hPbC i)) hub_adj
  have hQal : Qa.f (Fin.last _) = Pa.f (Fin.last 5) := by
    dsimp only [Qa, PathVec.consHead]
    have hnz : ¬ ((Fin.last (5 + 1)).1 = 0) := by simp
    rw [dif_neg hnz]; rfl
  have hQb0 : Qb.f 0 = u := by simp [Qb, PathVec.consHead]
  have hQdisj : ∀ i j, Qa.f i ≠ Qb.f j := by
    intro i j; dsimp only [Qa, Qb, PathVec.consHead]
    by_cases hi : i.1 = 0
    · rw [dif_pos hi]
      by_cases hj : j.1 = 0
      · rw [dif_pos hj]; exact huz.symm
      · rw [dif_neg hj]; exact fun h => hzb (h ▸ hPbC _)
    · rw [dif_neg hi]
      by_cases hj : j.1 = 0
      · rw [dif_pos hj]; exact fun h => hua (h ▸ hPaC _)
      · rw [dif_neg hj]; exact fun h => (Finset.disjoint_left.mp hdj) (hPaC _) (h ▸ hPbC _)
  exact isTraceable_of_pathVec_card G (Qa.appendEdge Qb hQdisj (by rw [hQal, hQb0]; exact hu5.symm)) (by omega)

/-- **Helper 3**: Closes `Cb.card = 4` (`8 ≤ Ca.card ≤ 11`, `Δ = Ca.card - 4`, `4 ≤ Δ ≤ 7`). -/
lemma k1_s5_cb4_close (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : u ≠ z)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v) (hdz : G.degree z < 5)
    (hLs : Ls G < 10) {Δ : ℕ} (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7) (hn : Fintype.card V = 10 + Δ)
    (Ca Cb : Finset V) (hza : z ∉ Ca) (hzb : z ∉ Cb) (hua : u ∉ Ca) (hub : u ∉ Cb)
    (hdj : Disjoint Ca Cb) (hp : ∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb)
    (hcs : Ca.card + Cb.card = 8 + Δ)
    (hnab : ∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b)
    (hCa_min : ∀ v ∈ Ca, 3 ≤ (G.neighborFinset v ∩ Ca).card)
    (hCb_min : ∀ v ∈ Cb, 3 ≤ (G.neighborFinset v ∩ Cb).card)
    (hCb4 : Cb.card = 4) : IsTraceable G := by
  classical
  have hCa_eq : Ca.card = 4 + Δ := by omega
  -- In `Cb` of size 4, every vertex has internal deg = 3, so `Cb` is `K_4` and every vertex hits BOTH `z` and `u`.
  have hCb_zu : ∀ w ∈ Cb, G.Adj w z ∧ G.Adj w u := fun w hw => by
    have hsub : G.neighborFinset w ∩ Cb ⊆ Cb.erase w := fun t ht =>
      mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩
    have hdeg3 : (G.neighborFinset w ∩ Cb).card = 3 := by
      have := (card_le_card hsub).trans (by rw [card_erase_of_mem hw, hCb4])
      have := hCb_min w hw; omega
    have h1 : ∀ c, (c = z ∨ c = u) → G.Adj w c := fun c hczu => by
      by_contra hnc
      have hNw : G.neighborFinset w ⊆ G.neighborFinset w ∩ Cb := fun t ht => by
        have hadj := (G.mem_neighborFinset w t).mp ht
        by_cases htz : t = z
        · rcases hczu with heq | heq
          · exact absurd (heq ▸ htz ▸ hadj) hnc
          · exact absurd (htz ▸ hadj) (fun h => by
              have hNw2 : G.neighborFinset w ⊆ insert z (G.neighborFinset w ∩ Cb) := fun s hs => by
                have ha := (G.mem_neighborFinset w s).mp hs
                by_cases hsz : s = z; rw [hsz]; exact mem_insert_self z _
                by_cases hsu : s = u; exact absurd (heq ▸ hsu ▸ ha) hnc
                rcases hp s hsz hsu with hsa | hsb
                · exact absurd ha.symm (hnab s hsa w hw)
                · exact mem_insert_of_mem (mem_inter.mpr ⟨hs, hsb⟩)
              have hc := (card_le_card hNw2).trans (card_insert_le z _)
              have hdw := hrest w (fun h => hzb (h ▸ hw)); rw [← G.card_neighborFinset_eq_degree] at hdw; omega)
        · by_cases htu : t = u
          · rcases hczu with heq | heq
            · exact absurd (htu ▸ hadj) (fun h => by
                have hNw2 : G.neighborFinset w ⊆ insert u (G.neighborFinset w ∩ Cb) := fun s hs => by
                  have ha := (G.mem_neighborFinset w s).mp hs
                  by_cases hsz : s = z; exact absurd (heq ▸ hsz ▸ ha) hnc
                  by_cases hsu : s = u; rw [hsu]; exact mem_insert_self u _
                  rcases hp s hsz hsu with hsa | hsb
                  · exact absurd ha.symm (hnab s hsa w hw)
                  · exact mem_insert_of_mem (mem_inter.mpr ⟨hs, hsb⟩)
                have hc := (card_le_card hNw2).trans (card_insert_le u _)
                have hdw := hrest w (fun h => hzb (h ▸ hw)); rw [← G.card_neighborFinset_eq_degree] at hdw; omega)
            · exact absurd (heq ▸ htu ▸ hadj) hnc
          · rcases hp t htz htu with hta | htb
            · exact absurd hadj.symm (hnab t hta w hw)
            · exact mem_inter.mpr ⟨ht, htb⟩
      have hc := card_le_card hNw
      have hdw := hrest w (fun h => hzb (h ▸ hw)); rw [← G.card_neighborFinset_eq_degree] at hdw; omega
    exact ⟨h1 z (Or.inl rfl), h1 u (Or.inr rfl)⟩
  have hCb_k4 : ∀ x ∈ Cb, ∀ y ∈ Cb, x ≠ y → G.Adj x y := fun x hx y hy hxy => by
    have hsub : G.neighborFinset x ∩ Cb ⊆ Cb.erase x := fun t ht =>
      mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset x t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩
    have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hx, hCb4]; exact hCb_min x hx)
    have hmem : y ∈ G.neighborFinset x ∩ Cb := heq ▸ mem_erase.mpr ⟨hxy.symm, hy⟩
    exact (G.mem_neighborFinset x y).mp (mem_inter.mp hmem).1
  -- `N(z) = Cb`, so `¬ G.Adj z u` and every `v ∈ Ca` has `¬ G.Adj z v`, hence `4 ≤ deg_{Ca}(v)` and `v ∉ Ua → 5 ≤ deg_{Ca}(v)`.
  have hNz_eq : G.neighborFinset z = Cb := by
    have hsub : Cb ⊆ G.neighborFinset z := fun w hw => (G.mem_neighborFinset z w).mpr (hCb_zu w hw).1.symm
    refine (eq_of_subset_of_card_le hsub ?_).symm
    rw [G.card_neighborFinset_eq_degree]; omega
  let Ua := G.neighborFinset u ∩ Ca
  have hUa_sub : Ua ⊆ Ca := inter_subset_right
  have hCa_no_z : ∀ v ∈ Ca, ¬ G.Adj z v := fun v hv hadj => by
    have hvN : v ∈ G.neighborFinset z := (G.mem_neighborFinset z v).mpr hadj
    rw [hNz_eq] at hvN
    exact Finset.disjoint_left.mp hdj hv hvN
  have hCa_deg4 : ∀ v ∈ Ca, 4 ≤ (G.neighborFinset v ∩ Ca).card := fun v hv => by
    have hNw : G.neighborFinset v ⊆ insert u (G.neighborFinset v ∩ Ca) := fun t ht => by
      have hadj := (G.mem_neighborFinset v t).mp ht
      by_cases htz : t = z; exact absurd (htz ▸ hadj).symm (hCa_no_z v hv)
      by_cases htu : t = u; rw [htu]; exact mem_insert_self u _
      rcases hp t htz htu with hta | htb
      · exact mem_insert_of_mem (mem_inter.mpr ⟨ht, hta⟩)
      · exact absurd hadj (hnab v hv t htb)
    have h1 := (card_le_card hNw).trans (card_insert_le u _)
    have hdeg := hrest v (fun h => hza (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hCa_deg5_nU : ∀ v ∈ Ca \ Ua, 5 ≤ (G.neighborFinset v ∩ Ca).card := fun v hv => by
    have hvC := (mem_sdiff.mp hv).1; have hvnU := (mem_sdiff.mp hv).2
    have hnu : ¬ G.Adj u v := fun h => hvnU (mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr h, hvC⟩)
    have hNw : G.neighborFinset v ⊆ G.neighborFinset v ∩ Ca := fun t ht => by
      have hadj := (G.mem_neighborFinset v t).mp ht
      by_cases htz : t = z; exact absurd (htz ▸ hadj).symm (hCa_no_z v hvC)
      by_cases htu : t = u; exact absurd (htu ▸ hadj).symm hnu
      rcases hp t htz htu with hta | htb
      · exact mem_inter.mpr ⟨ht, hta⟩
      · exact absurd hadj (hnab v hvC t htb)
    have h1 := card_le_card hNw
    have hdeg := hrest v (fun h => hza (h ▸ hvC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  -- Also `Ua.Nonempty` by `hConn` on `Ca`:
  have hUa_ne : Ua.Nonempty := by
    by_contra he; rw [not_nonempty_iff_eq_empty] at he
    have hCa_ne : Ca.Nonempty := card_pos.mp (by omega : 0 < Ca.card)
    have hcomp_ne : (Finset.univ \ Ca).Nonempty := ⟨z, mem_sdiff.mpr ⟨mem_univ z, hza⟩⟩
    obtain ⟨a, ha, b, hb, hab⟩ := exists_edge_leaving_k1 G hConn Ca hCa_ne hcomp_ne
    have hbz : b ≠ z := fun h => hCa_no_z a ha (h ▸ hab).symm
    have hbu : b ≠ u := fun h => by
      have hm : a ∈ Ua := mem_inter.mpr ⟨(G.mem_neighborFinset u a).mpr (h ▸ hab).symm, ha⟩
      rw [he] at hm; exact notMem_empty a hm
    rcases hp b hbz hbu with hba | hbb
    · exact hb hba
    · exact hnab a ha b hbb hab
  -- Case 1: `Ca.card = 8` (`Δ = 4`): `Ca` has an 8-cycle (`4 + 4 ≥ 8`), splice with `z — c0 — c1 — c2 — c3 — u`!
  by_cases hCa8 : Ca.card = 8
  · let Ha := G.induce (Ca : Set V)
    have hcardHa : Fintype.card (Ca : Set V) = 8 := (Fintype.card_coe Ca).trans hCa8
    have hdegHa : ∀ v : (Ca : Set V), Ha.degree v = (G.neighborFinset v.1 ∩ Ca).card := by
      intro v; rw [← Ha.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw; exact mem_inter.mpr ⟨(G.mem_neighborFinset v.1 w.1).mpr ((Ha.mem_neighborFinset v w).mp hw), w.2⟩
      · intro w1 _ w2 _ h; exact Subtype.ext h
      · intro w hw
        exact ⟨⟨w, (mem_inter.mp hw).2⟩, (Ha.mem_neighborFinset v ⟨w, (mem_inter.mp hw).2⟩).mpr
          ((G.mem_neighborFinset v.1 w).mp (mem_inter.mp hw).1), rfl⟩
    have ⟨C0⟩ := exists_hamCycle_of_ore Ha (by omega) (fun v w _ _ => by
      rw [hcardHa, hdegHa v, hdegHa w]; have := hCa_deg4 v.1 v.2; have := hCa_deg4 w.1 w.2; omega)
    let C : CycleVec Ha 8 := hcardHa ▸ C0
    have hC_bij : Function.Bijective C.f := ⟨C.inj, fun w => by
      haveI : Finite (Ca : Set V) := inferInstance
      exact ((Fintype.bijective_iff_injective_and_card C.f).mpr ⟨C.inj, by rw [Fintype.card_fin, hcardHa]⟩).2 w⟩
    obtain ⟨ua, huaUa⟩ := hUa_ne
    have huaC := hUa_sub huaUa
    have huua : G.Adj u ua := (G.mem_neighborFinset u ua).mp (mem_inter.mp huaUa).1
    obtain ⟨r, hr⟩ := hC_bij.2 ⟨ua, huaC⟩
    let R := C.rotate r
    let Pa : PathVec G 7 := {
      f := fun i => (R.f i).1
      inj := fun i j hij => R.inj (Subtype.ext hij)
      adj := fun t => by
        have hadj := R.adj t.castSucc
        have hnext : (⟨((t.castSucc : Fin 8).1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = t.succ := by
          apply Fin.ext; simp only [Fin.val_castSucc, Fin.val_succ]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hnext] at hadj; exact hadj
    }
    have hPa0 : Pa.f 0 = ua := by
      dsimp only [Pa, R, CycleVec.rotate]
      have : (⟨(r.1 + (0 : Fin 8).1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = r :=
        Fin.ext (by simp [Nat.mod_eq_of_lt r.2])
      rw [this]; exact congrArg Subtype.val hr
    have hPaC : ∀ i, Pa.f i ∈ Ca := fun i => (R.f i).2
    -- Construct 5-edge path `z — c0 — c1 — c2 — c3 — u` in `V \ Ca`:
    obtain ⟨c0, hc0⟩ := card_pos.mp (by omega : 0 < Cb.card)
    obtain ⟨c1, hc1⟩ := card_pos.mp (by rw [card_erase_of_mem hc0]; omega : 0 < (Cb.erase c0).card)
    obtain ⟨c2, hc2⟩ := card_pos.mp (by rw [card_erase_of_mem hc1, card_erase_of_mem hc0]; omega : 0 < ((Cb.erase c0).erase c1).card)
    obtain ⟨c3, hc3⟩ := card_pos.mp (by
      rw [card_erase_of_mem hc2, card_erase_of_mem hc1, card_erase_of_mem hc0]; omega :
      0 < (((Cb.erase c0).erase c1).erase c2).card)
    have hc1C := (mem_erase.mp hc1).2; have h01 : c0 ≠ c1 := (mem_erase.mp hc1).1.symm
    have hc2C := (mem_erase.mp (mem_erase.mp hc2).2).2
    have h02 : c0 ≠ c2 := (mem_erase.mp (mem_erase.mp hc2).2).1.symm
    have h12 : c1 ≠ c2 := (mem_erase.mp hc2).1.symm
    have hc3C := (mem_erase.mp (mem_erase.mp (mem_erase.mp hc3).2).2).2
    have h03 : c0 ≠ c3 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hc3).2).2).1.symm
    have h13 : c1 ≠ c3 := (mem_erase.mp (mem_erase.mp hc3).2).1.symm
    have h23 : c2 ≠ c3 := (mem_erase.mp hc3).1.symm
    let L : List V := [z, c0, c1, c2, c3, u]
    have hzc0 : z ≠ c0 := fun h => hzb (h ▸ hc0)
    have hzc1 : z ≠ c1 := fun h => hzb (h ▸ hc1C)
    have hzc2 : z ≠ c2 := fun h => hzb (h ▸ hc2C)
    have hzc3 : z ≠ c3 := fun h => hzb (h ▸ hc3C)
    have huc0 : c0 ≠ u := fun h => hub (h ▸ hc0)
    have huc1 : c1 ≠ u := fun h => hub (h ▸ hc1C)
    have huc2 : c2 ≠ u := fun h => hub (h ▸ hc2C)
    have huc3 : c3 ≠ u := fun h => hub (h ▸ hc3C)
    have hLnodup : L.Nodup := by
      simp [L, hzc0, hzc1, hzc2, hzc3, huz.symm, h01, h02, h03, huc0, h12, h13, huc1, h23, huc2, huc3]
    have hLchain : L.IsChain G.Adj := by
      simp only [L, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨(hCb_zu c0 hc0).1.symm, hCb_k4 c0 hc0 c1 hc1C h01, hCb_k4 c1 hc1C c2 hc2C h12,
        hCb_k4 c2 hc2C c3 hc3C h23, (hCb_zu c3 hc3C).2⟩
    obtain ⟨Qb, -, hQb5, hQbL⟩ := pathVec_of_list_s5 G L (by simp [L]) hLnodup hLchain
    have hQb_not_Ca : ∀ j, Qb.f j ∉ Ca := fun j hj => by
      have hm := hQbL j
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h
      · exact hza (h ▸ hj)
      · exact (Finset.disjoint_left.mp hdj) hj (h ▸ hc0)
      · exact (Finset.disjoint_left.mp hdj) hj (h ▸ hc1C)
      · exact (Finset.disjoint_left.mp hdj) hj (h ▸ hc2C)
      · exact (Finset.disjoint_left.mp hdj) hj (h ▸ hc3C)
      · exact hua (h ▸ hj)
    have hQb5u : Qb.f (Fin.last (L.length - 1)) = u := by simp [L]; exact hQb5
    have hL6 : L.length = 6 := rfl
    exact isTraceable_of_pathVec_card G
      (Qb.appendEdge Pa (fun i j h => hQb_not_Ca i (h ▸ hPaC j)) (by rw [hQb5u, hPa0]; exact huua))
      (by omega)
  · -- Case 2: `9 ≤ Ca.card ≤ 11` (`5 ≤ Δ ≤ 7`). Obtain `Da ⊆ Ca` (`|Da| ≤ Ca.card - 6`, `IsConnectedSet G (insert u Da)`)
    -- dominating `Ca \ Ua`, and finish with `D = insert c0 (insert u Da)` (`|D| ≤ 2 + (Ca.card - 6) = Δ`).
    exfalso
    have hCa9 : 9 ≤ Ca.card := by omega
    have hCa11 : Ca.card ≤ 11 := by omega
    obtain ⟨c0, hc0⟩ := card_pos.mp (by omega : 0 < Cb.card)
    have huc0 : G.Adj u c0 := (hCb_zu c0 hc0).2.symm
    have hLs_cds : ∀ D : Finset V, D.card ≤ Δ → IsConnectedSet G D → IsDomSet G D → False :=
      fun D hDc hDconn hDdom => by
        have hls := ls_ge_of_cds G D hDconn hDdom
        have hle : (10 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
          exact_mod_cast (show 10 ≤ Fintype.card V - D.card by omega)
        linarith
    have hfinish_da : ∀ Da ⊆ Ca, Da.card ≤ Ca.card - 6 → IsConnectedSet G (insert u Da) →
        (∀ v ∈ Ca \ Ua, v ∈ Da ∨ ∃ d ∈ Da, G.Adj d v) → False := fun Da hDaC hDac hDa_conn hDa_dom => by
      let D := insert c0 (insert u Da)
      have hc0_notin : c0 ∉ insert u Da := fun h => by
        rcases mem_insert.mp h with heq | h'
        · exact hub (heq ▸ hc0)
        · exact (Finset.disjoint_left.mp hdj) (hDaC h') hc0
      have hDc : D.card ≤ Δ := by
        dsimp only [D]
        have h1 := card_insert_le c0 (insert u Da)
        have h2 := card_insert_le u Da
        omega
      have hDconn : IsConnectedSet G D :=
        isConnectedSet_insert_of_adj G hDa_conn (mem_insert_self u Da) huc0.symm
      have hDdom : IsDomSet G D := fun v => by
        by_cases hvz : v = z
        · exact ⟨c0, mem_insert_self c0 _, by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z c0).mpr (hCb_zu c0 hc0).1.symm)⟩
        · by_cases hvu : v = u
          · exact ⟨u, mem_insert_of_mem (mem_insert_self u Da), by rw [hvu]; exact mem_insert_self u _⟩
          · rcases hp v hvz hvu with hva | hvb
            · by_cases hvU : v ∈ Ua
              · exact ⟨u, mem_insert_of_mem (mem_insert_self u Da),
                  mem_insert_of_mem ((G.mem_neighborFinset v u).mpr ((G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1).symm)⟩
              · rcases hDa_dom v (mem_sdiff.mpr ⟨hva, hvU⟩) with hvD | ⟨d, hd, hdv⟩
                · exact ⟨v, mem_insert_of_mem (mem_insert_of_mem hvD), mem_insert_self v _⟩
                · exact ⟨d, mem_insert_of_mem (mem_insert_of_mem hd), mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
            · by_cases hvc0 : v = c0
              · exact ⟨c0, mem_insert_self c0 _, by rw [hvc0]; exact mem_insert_self c0 _⟩
              · exact ⟨c0, mem_insert_self c0 _, mem_insert_of_mem ((G.mem_neighborFinset v c0).mpr (hCb_k4 c0 hc0 v hvb (Ne.symm hvc0)).symm)⟩
      exact hLs_cds D hDc hDconn hDdom
    by_cases hCaU_empty : Ca \ Ua = ∅
    · exact hfinish_da ∅ (empty_subset _) (by rw [card_empty]; omega) (isConnectedSet_singleton G u)
        (fun v hv => by rw [hCaU_empty] at hv; exact False.elim (notMem_empty v hv))
    · by_cases hCa_conn : (G.induce (Ca : Set V)).Connected
      · -- `Ca` is connected and `Ca \ Ua` is nonempty.
        have h_uCa_conn : (G.induce ((insert u Ca : Finset V) : Set V)).Connected := by
          obtain ⟨u0, hu0⟩ := hUa_ne
          have hu0C := hUa_sub hu0
          have huu0 : G.Adj u u0 := (G.mem_neighborFinset u u0).mp (mem_inter.mp hu0).1
          have hCa_isconn : IsConnectedSet G Ca :=
            ⟨⟨u0, hu0C⟩, fun x hx y hy => reachIn_of_induce hCa_conn hx hy⟩
          have hset : IsConnectedSet G (insert u Ca) :=
            isConnectedSet_insert_of_adj G hCa_isconn hu0C huu0
          exact isConnectedSet_to_induce_s5 G hset
        -- Helper: given `D' ⊆ insert u Ca` with `u ∈ D'`, `D'.card ≤ Ca.card - 5`, connected, dominating `insert u Ca`,
        -- `Da = D'.erase u` finishes!
        have hfinish_D' : ∀ D' ⊆ insert u Ca, u ∈ D' → D'.card ≤ Ca.card - 5 → IsConnectedSet G D' →
            (∀ v ∈ insert u Ca, v ∈ D' ∨ ∃ d ∈ D', G.Adj d v) → False := by
          intro D' hD'sub huD' hD'c hD'conn hD'dom
          let Da := D'.erase u
          have hDaC : Da ⊆ Ca := fun v hv => by
            have hv1 := (mem_erase.mp hv).2
            exact (mem_insert.mp (hD'sub hv1)).resolve_left (mem_erase.mp hv).1
          have hD'eq : insert u Da = D' := insert_erase huD'
          have hDac : Da.card ≤ Ca.card - 6 := by rw [card_erase_of_mem huD']; omega
          refine hfinish_da Da hDaC hDac (hD'eq.symm ▸ hD'conn) (fun v hv => ?_)
          have hvC := (mem_sdiff.mp hv).1; have hvnU := (mem_sdiff.mp hv).2
          rcases hD'dom v (mem_insert_of_mem hvC) with hvD' | ⟨d, hdD', hdv⟩
          · exact Or.inl (mem_erase.mpr ⟨fun h => hua (h ▸ hvC), hvD'⟩)
          · have hdne : d ≠ u := fun h => hvnU (mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr (h ▸ hdv), hvC⟩)
            exact Or.inr ⟨d, mem_erase.mpr ⟨hdne, hdD'⟩, hdv⟩
        -- Subcase A: `∃ w ∈ Ua, 5 ≤ (G.neighborFinset w ∩ Ca).card`
        by_cases hex5 : ∃ w ∈ Ua, 5 ≤ (G.neighborFinset w ∩ Ca).card
        · obtain ⟨w, hwUa, hw5⟩ := hex5
          have hwC := hUa_sub hwUa
          have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (mem_inter.mp hwUa).1
          let N0 := G.neighborFinset w ∩ Ca
          let M := Ca \ insert w N0
          have hN0_sub : N0 ⊆ Ca := inter_subset_right
          have hwnN0 : w ∉ N0 := fun h => G.irrefl ((G.mem_neighborFinset w w).mp (mem_inter.mp h).1)
          have hM_c : (insert w N0).card + M.card = Ca.card := by
            rw [Finset.card_sdiff_of_subset (insert_subset hwC hN0_sub)]
            have := card_le_card (insert_subset hwC hN0_sub); omega
          have hN0_5 : 5 ≤ N0.card := hw5
          have hM_le : M.card ≤ Ca.card - 6 := by rw [card_insert_of_notMem hwnN0] at hM_c; omega
          by_cases hMU : (M ∩ Ua).Nonempty
          · obtain ⟨u1, hu1⟩ := hMU
            have h_undom : ((insert u Ca).filter (fun v => v ∉ ({u, w} : Finset V) ∧
                ∀ d ∈ ({u, w} : Finset V), ¬ G.Adj d v)).card ≤ Ca.card - 7 := by
              have hsub : (insert u Ca).filter (fun v => v ∉ ({u, w} : Finset V) ∧
                  ∀ d ∈ ({u, w} : Finset V), ¬ G.Adj d v) ⊆ M.erase u1 := fun v hv => by
                have hv1 := (mem_filter.mp hv).1; have hv2 := (mem_filter.mp hv).2.1; have hv3 := (mem_filter.mp hv).2.2
                have hvne_u : v ≠ u := fun h => hv2 (by rw [h]; exact mem_insert_self u _)
                have hvC : v ∈ Ca := (mem_insert.mp hv1).resolve_left hvne_u
                have hvne_w : v ≠ w := fun h => hv2 (by rw [h]; exact mem_insert_of_mem (mem_singleton_self w))
                have hvnN0 : v ∉ N0 := fun h => hv3 w (mem_insert_of_mem (mem_singleton_self w))
                  ((G.mem_neighborFinset w v).mp (mem_inter.mp h).1)
                have hvM : v ∈ M := mem_sdiff.mpr ⟨hvC, fun h => by
                  rcases mem_insert.mp h with heq | h'; exact hvne_w heq; exact hvnN0 h'⟩
                have hvu1 : v ≠ u1 := fun h => hv3 u (mem_insert_self u _)
                  ((G.mem_neighborFinset u v).mp (mem_inter.mp (h ▸ (mem_inter.mp hu1).2)).1)
                exact mem_erase.mpr ⟨hvu1, hvM⟩
              exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_inter.mp hu1).1]; omega)
            obtain ⟨D', hD's, huD', hD'c, hD'conn, hD'dom⟩ :=
              extend_cds_s5 G (insert u Ca) h_uCa_conn u (mem_insert_self u Ca)
                (Ca.card - 7) {u, w}
                (insert_subset (mem_insert_self u Ca) (singleton_subset_iff.mpr (mem_insert_of_mem hwC)))
                (mem_insert_self u _) (isConnectedSet_pair_s5 G huw) h_undom
            have h2c : ({u, w} : Finset V).card ≤ 2 := (card_insert_le u {w}).trans (by rw [card_singleton])
            exact hfinish_D' D' hD's huD' (by omega) hD'conn hD'dom
          · -- `M ∩ Ua = ∅`: if `∃ v ∈ N0` hits `≥ 2` of `M`, `{u, w, v}` leaves `≤ |M| - 2 ≤ Ca.card - 8`; else `M = K_5`, `Ca = 11`.
            rw [not_nonempty_iff_eq_empty] at hMU
            have hM_nU : ∀ m ∈ M, m ∉ Ua := fun m hm hmU => by
              have : m ∈ M ∩ Ua := mem_inter.mpr ⟨hm, hmU⟩
              rw [hMU] at this; exact notMem_empty m this
            by_cases hM_le : M.card ≤ Ca.card - 7
            · have h_undom : ((insert u Ca).filter (fun v => v ∉ ({u, w} : Finset V) ∧
                  ∀ d ∈ ({u, w} : Finset V), ¬ G.Adj d v)).card ≤ Ca.card - 7 := by
                have hsub : (insert u Ca).filter (fun v => v ∉ ({u, w} : Finset V) ∧
                    ∀ d ∈ ({u, w} : Finset V), ¬ G.Adj d v) ⊆ M := fun v hv => by
                  have hv1 := (mem_filter.mp hv).1; have hv2 := (mem_filter.mp hv).2.1; have hv3 := (mem_filter.mp hv).2.2
                  have hvne_u : v ≠ u := fun h => hv2 (by rw [h]; exact mem_insert_self u _)
                  have hvC : v ∈ Ca := (mem_insert.mp hv1).resolve_left hvne_u
                  have hvne_w : v ≠ w := fun h => hv2 (by rw [h]; exact mem_insert_of_mem (mem_singleton_self w))
                  have hvnN0 : v ∉ N0 := fun h => hv3 w (by simp)
                    ((G.mem_neighborFinset w v).mp (mem_inter.mp h).1)
                  exact mem_sdiff.mpr ⟨hvC, fun h => by
                    rcases mem_insert.mp h with heq | h'; exact hvne_w heq; exact hvnN0 h'⟩
                exact (card_le_card hsub).trans hM_le
              obtain ⟨D', hD's, huD', hD'c, hD'conn, hD'dom⟩ :=
                extend_cds_s5 G (insert u Ca) h_uCa_conn u (mem_insert_self u Ca)
                  (Ca.card - 7) {u, w}
                  (insert_subset (mem_insert_self u Ca) (singleton_subset_iff.mpr (mem_insert_of_mem hwC)))
                  (mem_insert_self u _) (isConnectedSet_pair_s5 G huw) h_undom
              have h2c : ({u, w} : Finset V).card ≤ 2 := (card_insert_le u {w}).trans (by rw [card_singleton])
              exact hfinish_D' D' hD's huD' (by omega) hD'conn hD'dom
            · have hM_eq6 : M.card = Ca.card - 6 := by omega
              have hN0_eq5 : N0.card = 5 := by rw [card_insert_of_notMem hwnN0] at hM_c; omega
              by_cases hex_v2 : ∃ v ∈ N0, 2 ≤ (M.filter (fun m => G.Adj v m)).card
              · obtain ⟨v, hvN0, hv2⟩ := hex_v2
                have hvC := hN0_sub hvN0
                have hwv : G.Adj w v := (G.mem_neighborFinset w v).mp (mem_inter.mp hvN0).1
                have hconn3 : IsConnectedSet G {u, w, v} := by
                  have h1 : IsConnectedSet G {v, u, w} := isConnectedSet_insert_of_adj G
                    (isConnectedSet_pair_s5 G huw) (mem_insert_of_mem (mem_singleton_self w)) hwv.symm
                  have hset : ({v, u, w} : Finset V) = {u, w, v} := by ext x; simp [or_left_comm, or_comm]
                  rwa [← hset]
                have h_undom : ((insert u Ca).filter (fun t => t ∉ ({u, w, v} : Finset V) ∧
                    ∀ d ∈ ({u, w, v} : Finset V), ¬ G.Adj d t)).card ≤ M.card - 2 := by
                  have hsub : (insert u Ca).filter (fun t => t ∉ ({u, w, v} : Finset V) ∧
                      ∀ d ∈ ({u, w, v} : Finset V), ¬ G.Adj d t) ⊆ M \ M.filter (fun m => G.Adj v m) := fun t ht => by
                    have ht1 := (mem_filter.mp ht).1; have ht2 := (mem_filter.mp ht).2.1; have ht3 := (mem_filter.mp ht).2.2
                    have htne_u : t ≠ u := fun h => ht2 (by rw [h]; exact mem_insert_self u _)
                    have htC : t ∈ Ca := (mem_insert.mp ht1).resolve_left htne_u
                    have htne_w : t ≠ w := fun h => ht2 (by rw [h]; exact mem_insert_of_mem (mem_insert_self w {v}))
                    have htnN0 : t ∉ N0 := fun h => ht3 w (by simp)
                      ((G.mem_neighborFinset w t).mp (mem_inter.mp h).1)
                    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨htC, fun h => by
                      rcases mem_insert.mp h with heq | h'; exact htne_w heq; exact htnN0 h'⟩,
                      fun h => ht3 v (by simp) (mem_filter.mp h).2⟩
                  have h1 := card_le_card hsub
                  rw [Finset.card_sdiff_of_subset (filter_subset _ _)] at h1; omega
                obtain ⟨D', hD's, huD', hD'c, hD'conn, hD'dom⟩ :=
                  extend_cds_s5 G (insert u Ca) h_uCa_conn u (mem_insert_self u Ca)
                    (M.card - 2) {u, w, v}
                    (insert_subset (mem_insert_self u Ca) (insert_subset (mem_insert_of_mem hwC)
                      (singleton_subset_iff.mpr (mem_insert_of_mem hvC))))
                    (mem_insert_self u _) hconn3 h_undom
                have h3c : ({u, w, v} : Finset V).card ≤ 3 :=
                  (card_insert_le u {w, v}).trans (Nat.succ_le_succ ((card_insert_le w {v}).trans (by rw [card_singleton])))
                exact hfinish_D' D' hD's huD' (by omega) hD'conn hD'dom
              · push Not at hex_v2
                have hsum_ub : ∑ m ∈ M, (N0.filter (fun v => G.Adj v m)).card ≤ N0.card := by
                  have hcomm : ∑ m ∈ M, (N0.filter (fun v => G.Adj v m)).card =
                      ∑ v ∈ N0, (M.filter (fun m => G.Adj v m)).card := by
                    simp only [Finset.card_filter]; exact Finset.sum_comm
                  rw [hcomm]
                  calc ∑ v ∈ N0, (M.filter (fun m => G.Adj v m)).card
                      ≤ ∑ _v ∈ N0, 1 := Finset.sum_le_sum fun v hv => Nat.le_of_lt_succ (hex_v2 v hv)
                    _ = N0.card := by simp
                have hlb_each : ∀ m ∈ M, 6 - M.card ≤ (N0.filter (fun v => G.Adj v m)).card := fun m hm => by
                  have hmC := (mem_sdiff.mp hm).1; have hmn := (mem_sdiff.mp hm).2
                  have hsub : G.neighborFinset m ∩ Ca ⊆ N0.filter (fun v => G.Adj v m) ∪ M.erase m := fun t ht => by
                    have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
                    by_cases htn : t ∈ insert w N0
                    · rcases mem_insert.mp htn with heq | htN0
                      · exact absurd (heq ▸ hmt).symm (fun h => hmn (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset w m).mpr h, hmC⟩)))
                      · exact mem_union_left _ (mem_filter.mpr ⟨htN0, hmt.symm⟩)
                    · exact mem_union_right _ (mem_erase.mpr ⟨hmt.ne.symm, mem_sdiff.mpr ⟨htC, htn⟩⟩)
                  have h1 := (card_le_card hsub).trans (card_union_le _ _)
                  rw [card_erase_of_mem hm] at h1
                  have := hCa_deg5_nU m (mem_sdiff.mpr ⟨hmC, hM_nU m hm⟩); omega
                have hsum_lb : M.card * (6 - M.card) ≤ ∑ m ∈ M, (N0.filter (fun v => G.Adj v m)).card := by
                  calc M.card * (6 - M.card) = ∑ _m ∈ M, (6 - M.card) := by simp
                    _ ≤ ∑ m ∈ M, (N0.filter (fun v => G.Adj v m)).card := Finset.sum_le_sum hlb_each
                rcases (show Ca.card = 9 ∨ Ca.card = 10 ∨ Ca.card = 11 by omega) with hc9 | hc10 | hc11
                · have hm3 : M.card = 3 := by omega
                  rw [hm3] at hsum_lb; rw [hN0_eq5] at hsum_ub; simp only [Nat.reduceSub, Nat.reduceMul] at hsum_lb; omega
                · have hm4 : M.card = 4 := by omega
                  rw [hm4] at hsum_lb; rw [hN0_eq5] at hsum_ub; simp only [Nat.reduceSub, Nat.reduceMul] at hsum_lb; omega
                · have hm5 : M.card = 5 := by omega
                  obtain ⟨m1, hm1M⟩ := card_pos.mp (by omega : 0 < M.card)
                  have hm1C := (mem_sdiff.mp hm1M).1
                  have hlb1 := hlb_each m1 hm1M
                  have hex_v1 : ∃ v1 ∈ N0, G.Adj v1 m1 := by
                    have hpos : 0 < (N0.filter (fun v => G.Adj v m1)).card := by omega
                    obtain ⟨v1, hv1⟩ := card_pos.mp hpos
                    exact ⟨v1, (mem_filter.mp hv1).1, (mem_filter.mp hv1).2⟩
                  obtain ⟨v1, hv1N0, hv1m1⟩ := hex_v1
                  have hv1C := hN0_sub hv1N0
                  have hm1_all : ∀ m ∈ M, m ≠ m1 → G.Adj m1 m := fun m hm hne => by
                    have hsub : M.filter (fun x => G.Adj x m1) ⊆ M.erase m1 := fun x hx =>
                      mem_erase.mpr ⟨G.ne_of_adj (mem_filter.mp hx).2, (mem_filter.mp hx).1⟩
                    have hm1_4 : 4 ≤ (M.filter (fun x => G.Adj x m1)).card := by
                      by_contra hlt4
                      have h2 : 2 ≤ (N0.filter (fun v => G.Adj v m1)).card := by
                        have hsub2 : G.neighborFinset m1 ∩ Ca ⊆ N0.filter (fun v => G.Adj v m1) ∪ M.filter (fun x => G.Adj x m1) := fun t ht => by
                          have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m1 t).mp (mem_inter.mp ht).1
                          by_cases htn : t ∈ insert w N0
                          · rcases mem_insert.mp htn with heq | htN0
                            · exact absurd (heq ▸ hmt).symm (fun h => (mem_sdiff.mp hm1M).2 (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset w m1).mpr h, hm1C⟩)))
                            · exact mem_union_left _ (mem_filter.mpr ⟨htN0, hmt.symm⟩)
                          · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨htC, htn⟩, hmt.symm⟩)
                        have := (card_le_card hsub2).trans (card_union_le _ _)
                        have := hCa_deg5_nU m1 (mem_sdiff.mpr ⟨hm1C, hM_nU m1 hm1M⟩); omega
                      have hsum_rest : (M.erase m1).card * 1 ≤ ∑ m ∈ M.erase m1, (N0.filter (fun v => G.Adj v m)).card := by
                        calc (M.erase m1).card * 1 = ∑ _m ∈ M.erase m1, 1 := by simp
                          _ ≤ ∑ m ∈ M.erase m1, (N0.filter (fun v => G.Adj v m)).card :=
                            Finset.sum_le_sum fun m hm => by have := hlb_each m (mem_erase.mp hm).2; omega
                      have hsplit : ∑ m ∈ M, (N0.filter (fun v => G.Adj v m)).card =
                          (N0.filter (fun v => G.Adj v m1)).card + ∑ m ∈ M.erase m1, (N0.filter (fun v => G.Adj v m)).card :=
                        (Finset.add_sum_erase M (fun m => (N0.filter (fun v => G.Adj v m)).card) hm1M).symm
                      rw [card_erase_of_mem hm1M] at hsum_rest; omega
                    have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hm1M, hm5]; exact hm1_4)
                    have hmem : m ∈ M.filter (fun x => G.Adj x m1) := heq ▸ mem_erase.mpr ⟨hne, hm⟩
                    exact (mem_filter.mp hmem).2.symm
                  have hwv1 : G.Adj w v1 := (G.mem_neighborFinset w v1).mp (mem_inter.mp hv1N0).1
                  have hconn3 : IsConnectedSet G {u, w, v1} := by
                    have h1 : IsConnectedSet G {v1, u, w} := isConnectedSet_insert_of_adj G
                      (isConnectedSet_pair_s5 G huw) (mem_insert_of_mem (mem_singleton_self w)) hwv1.symm
                    have hset : ({v1, u, w} : Finset V) = {u, w, v1} := by ext x; simp [or_left_comm, or_comm]
                    rwa [← hset]
                  have hconn4 : IsConnectedSet G {u, w, v1, m1} := by
                    have h1 : IsConnectedSet G {m1, u, w, v1} := isConnectedSet_insert_of_adj G hconn3
                      (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self v1))) hv1m1.symm
                    have hset : ({m1, u, w, v1} : Finset V) = {u, w, v1, m1} := by ext x; simp [or_left_comm, or_comm]
                    rwa [← hset]
                  have h4c0 : ({u, w, v1, m1} : Finset V).card ≤ 4 :=
                    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
                      (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))))
                  have h4c : ({u, w, v1, m1} : Finset V).card ≤ Ca.card - 5 := by omega
                  refine hfinish_D' {u, w, v1, m1}
                    (insert_subset (mem_insert_self u Ca) (insert_subset (mem_insert_of_mem hwC)
                      (insert_subset (mem_insert_of_mem hv1C) (singleton_subset_iff.mpr (mem_insert_of_mem hm1C)))))
                    (mem_insert_self u _) h4c hconn4 (fun t ht => ?_)
                  rcases mem_insert.mp ht with rfl | htC
                  · exact Or.inl (mem_insert_self _ _)
                  · by_cases htw : t = w; exact Or.inl (by simp [htw])
                    by_cases htN0 : t ∈ N0
                    · exact Or.inr ⟨w, by simp, (G.mem_neighborFinset w t).mp (mem_inter.mp htN0).1⟩
                    · have htM : t ∈ M := mem_sdiff.mpr ⟨htC, fun h => by
                        rcases mem_insert.mp h with heq | h'; exact htw heq; exact htN0 h'⟩
                      by_cases htm1 : t = m1; exact Or.inl (by simp [htm1])
                      exact Or.inr ⟨m1, by simp, hm1_all t htM htm1⟩
        · -- Subcase B: `∀ w ∈ Ua, (G.neighborFinset w ∩ Ca).card ≤ 4` (so `= 4`).
          push Not at hex5
          obtain ⟨w, hwUa⟩ := hUa_ne
          have hwC := hUa_sub hwUa
          have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (mem_inter.mp hwUa).1
          let N0 := G.neighborFinset w ∩ Ca
          let M := Ca \ insert w N0
          have hN0_sub : N0 ⊆ Ca := inter_subset_right
          have hwnN0 : w ∉ N0 := fun h => G.irrefl ((G.mem_neighborFinset w w).mp (mem_inter.mp h).1)
          have hN0_4 : N0.card = 4 := by
            have hlt5 : N0.card < 5 := hex5 w hwUa
            have hge4 := hCa_deg4 w hwC
            change 4 ≤ N0.card at hge4
            omega
          have hM_c : M.card = Ca.card - 5 := by
            have h1 : (insert w N0).card + M.card = Ca.card := by
              rw [Finset.card_sdiff_of_subset (insert_subset hwC hN0_sub)]
              have := card_le_card (insert_subset hwC hN0_sub); omega
            rw [card_insert_of_notMem hwnN0, hN0_4] at h1; omega
          -- If `∃ v ∈ N0, 3 ≤ (M.filter (fun m => G.Adj v m)).card`, `{u, w, v}` leaves `≤ Ca.card - 8`!
          by_cases hex_v3 : ∃ v ∈ N0, 3 ≤ (M.filter (fun m => G.Adj v m)).card
          · obtain ⟨v, hvN0, hv3⟩ := hex_v3
            have hvC := hN0_sub hvN0
            have hwv : G.Adj w v := (G.mem_neighborFinset w v).mp (mem_inter.mp hvN0).1
            have hconn3 : IsConnectedSet G {u, w, v} := by
              have h1 : IsConnectedSet G {v, u, w} := isConnectedSet_insert_of_adj G
                (isConnectedSet_pair_s5 G huw) (mem_insert_of_mem (mem_singleton_self w)) hwv.symm
              have hset : ({v, u, w} : Finset V) = {u, w, v} := by ext x; simp [or_left_comm, or_comm]
              rwa [← hset]
            have h_undom : ((insert u Ca).filter (fun t => t ∉ ({u, w, v} : Finset V) ∧
                ∀ d ∈ ({u, w, v} : Finset V), ¬ G.Adj d t)).card ≤ M.card - 3 := by
              have hsub : (insert u Ca).filter (fun t => t ∉ ({u, w, v} : Finset V) ∧
                  ∀ d ∈ ({u, w, v} : Finset V), ¬ G.Adj d t) ⊆ M \ M.filter (fun m => G.Adj v m) := fun t ht => by
                have ht1 := (mem_filter.mp ht).1; have ht2 := (mem_filter.mp ht).2.1; have ht3 := (mem_filter.mp ht).2.2
                have htne_u : t ≠ u := fun h => ht2 (by rw [h]; exact mem_insert_self u _)
                have htC : t ∈ Ca := (mem_insert.mp ht1).resolve_left htne_u
                have htne_w : t ≠ w := fun h => ht2 (by rw [h]; exact mem_insert_of_mem (mem_insert_self w _))
                have htnN0 : t ∉ N0 := fun h => ht3 w (mem_insert_of_mem (mem_insert_self w _))
                  ((G.mem_neighborFinset w t).mp (mem_inter.mp h).1)
                exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨htC, fun h => by
                  rcases mem_insert.mp h with heq | h'; exact htne_w heq; exact htnN0 h'⟩,
                  fun h => ht3 v (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self v))) (mem_filter.mp h).2⟩
              have h1 := card_le_card hsub
              rw [Finset.card_sdiff_of_subset (filter_subset _ _)] at h1; omega
            obtain ⟨D', hD's, huD', hD'c, hD'conn, hD'dom⟩ :=
              extend_cds_s5 G (insert u Ca) h_uCa_conn u (mem_insert_self u Ca)
                (M.card - 3) {u, w, v}
                (insert_subset (mem_insert_self u Ca) (insert_subset (mem_insert_of_mem hwC)
                  (singleton_subset_iff.mpr (mem_insert_of_mem hvC))))
                (mem_insert_self u _) hconn3 h_undom
            have h3c : ({u, w, v} : Finset V).card ≤ 3 :=
              (card_insert_le u {w, v}).trans (Nat.succ_le_succ ((card_insert_le w {v}).trans (by rw [card_singleton])))
            exact hfinish_D' D' hD's huD' (by omega) hD'conn hD'dom
          · -- `∀ v ∈ N0, (M.filter (G.Adj v)).card ≤ 2`.
            push Not at hex_v3
            -- Look at `MU := M ∩ Ua` and `M' := M \ Ua` (`M' = Ca \ Ua`? No, `M' ⊆ Ca \ Ua`).
            let MU := M ∩ Ua
            let M' := M \ Ua
            have hM'_c : MU.card + M'.card = M.card := by
              simpa [MU, M'] using Finset.card_inter_add_card_sdiff M Ua
            -- Wait: if `∃ u1 ∈ MU, 1 ≤ (M'.filter (G.Adj u1)).card`, `{u, w, u1}` leaves `≤ M'.card - 1 = Ca.card - 6 - MU.card ≤ Ca.card - 7`? No!
            -- Wait: `{u, w, u1}` has `3` vertices, so we need `≤ Ca.card - 8`, i.e., `M'.card - (M'.filter (G.Adj u1)).card ≤ Ca.card - 8`!
            -- Wait `M'.card ≤ Ca.card - 5 - MU.card`: if `MU.card ≥ 2`, `M'.card ≤ Ca.card - 7`, so `≥ 1` neighbor in `M'` leaves `≤ Ca.card - 8`!
            -- What if `MU.card = 1`? Then `M'.card = Ca.card - 6` (`3, 4, 5`), so `1` neighbor leaves `≤ Ca.card - 7` (1 too big!), UNLESS `u1` hits `≥ 2`!
            -- BETTER: handle `M' = ∅` (`Ca \ Ua`? No, `M' = ∅` means `Ca \ Ua ⊆ N0`, so `M ⊆ Ua`, `{u, w}` leaves `0` in `insert u Ca`, done!!),
            -- OR look directly at `M'`: every `m ∈ M'` has `deg_{Ca}(m) ≥ 5`!
            by_cases hex_u1_good : ∃ u1 ∈ MU, (M'.filter (fun m => ¬ G.Adj u1 m)).card ≤ Ca.card - 8
            · obtain ⟨u1, hu1MU, hu1_good⟩ := hex_u1_good
              have hu1M := (mem_inter.mp hu1MU).1; have hu1Ua := (mem_inter.mp hu1MU).2
              have hu1C := hUa_sub hu1Ua
              have huu1 : G.Adj u u1 := (G.mem_neighborFinset u u1).mp (mem_inter.mp hu1Ua).1
              have hconn3 : IsConnectedSet G {u, w, u1} := by
                have h1 : IsConnectedSet G {u1, u, w} := isConnectedSet_insert_of_adj G
                  (isConnectedSet_pair_s5 G huw) (mem_insert_self u _) huu1.symm
                have hset : ({u1, u, w} : Finset V) = {u, w, u1} := by ext x; simp [or_left_comm, or_comm]
                rwa [← hset]
              have h_undom : ((insert u Ca).filter (fun t => t ∉ ({u, w, u1} : Finset V) ∧
                  ∀ d ∈ ({u, w, u1} : Finset V), ¬ G.Adj d t)).card ≤ Ca.card - 8 := by
                have hsub : (insert u Ca).filter (fun t => t ∉ ({u, w, u1} : Finset V) ∧
                    ∀ d ∈ ({u, w, u1} : Finset V), ¬ G.Adj d t) ⊆ M'.filter (fun m => ¬ G.Adj u1 m) := fun t ht => by
                  have ht1 := (mem_filter.mp ht).1; have ht2 := (mem_filter.mp ht).2.1; have ht3 := (mem_filter.mp ht).2.2
                  have htne_u : t ≠ u := fun h => ht2 (by rw [h]; exact mem_insert_self u _)
                  have htC : t ∈ Ca := (mem_insert.mp ht1).resolve_left htne_u
                  have htne_w : t ≠ w := fun h => ht2 (by rw [h]; exact mem_insert_of_mem (mem_insert_self w {u1}))
                  have htnN0 : t ∉ N0 := fun h => ht3 w (mem_insert_of_mem (mem_insert_self w {u1}))
                    ((G.mem_neighborFinset w t).mp (mem_inter.mp h).1)
                  have htU : t ∉ Ua := fun h => ht3 u (mem_insert_self u _)
                    ((G.mem_neighborFinset u t).mp (mem_inter.mp h).1)
                  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨htC, fun h => by
                    rcases mem_insert.mp h with heq | h'; exact htne_w heq; exact htnN0 h'⟩, htU⟩,
                    ht3 u1 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self u1)))⟩
                exact (card_le_card hsub).trans hu1_good
              obtain ⟨D', hD's, huD', hD'c, hD'conn, hD'dom⟩ :=
                extend_cds_s5 G (insert u Ca) h_uCa_conn u (mem_insert_self u Ca)
                  (Ca.card - 8) {u, w, u1}
                  (insert_subset (mem_insert_self u Ca) (insert_subset (mem_insert_of_mem hwC)
                    (singleton_subset_iff.mpr (mem_insert_of_mem hu1C))))
                  (mem_insert_self u _) hconn3 h_undom
              have h3c : ({u, w, u1} : Finset V).card ≤ 3 :=
                (card_insert_le u {w, u1}).trans (Nat.succ_le_succ ((card_insert_le w {u1}).trans (by rw [card_singleton])))
              exact hfinish_D' D' hD's huD' (by omega) hD'conn hD'dom
            · push Not at hex_u1_good
              -- Also check if `∃ v ∈ N0, (M'.filter (¬ G.Adj v)).card ≤ Ca.card - 8`: then `{u, w, v}` works!
              by_cases hex_v_good : ∃ v ∈ N0, (M'.filter (fun m => ¬ G.Adj v m)).card ≤ Ca.card - 8
              · obtain ⟨v, hvN0, hv_good⟩ := hex_v_good
                have hvC := hN0_sub hvN0
                have hwv : G.Adj w v := (G.mem_neighborFinset w v).mp (mem_inter.mp hvN0).1
                have hconn3 : IsConnectedSet G {u, w, v} := by
                  have h1 : IsConnectedSet G {v, u, w} := isConnectedSet_insert_of_adj G
                    (isConnectedSet_pair_s5 G huw) (mem_insert_of_mem (mem_singleton_self w)) hwv.symm
                  have hset : ({v, u, w} : Finset V) = {u, w, v} := by ext x; simp [or_left_comm, or_comm]
                  rwa [← hset]
                have h_undom : ((insert u Ca).filter (fun t => t ∉ ({u, w, v} : Finset V) ∧
                    ∀ d ∈ ({u, w, v} : Finset V), ¬ G.Adj d t)).card ≤ Ca.card - 8 := by
                  have hsub : (insert u Ca).filter (fun t => t ∉ ({u, w, v} : Finset V) ∧
                      ∀ d ∈ ({u, w, v} : Finset V), ¬ G.Adj d t) ⊆ M'.filter (fun m => ¬ G.Adj v m) := fun t ht => by
                    have ht1 := (mem_filter.mp ht).1; have ht2 := (mem_filter.mp ht).2.1; have ht3 := (mem_filter.mp ht).2.2
                    have htne_u : t ≠ u := fun h => ht2 (by rw [h]; exact mem_insert_self u _)
                    have htC : t ∈ Ca := (mem_insert.mp ht1).resolve_left htne_u
                    have htne_w : t ≠ w := fun h => ht2 (by rw [h]; exact mem_insert_of_mem (mem_insert_self w {v}))
                    have htnN0 : t ∉ N0 := fun h => ht3 w (by simp)
                      ((G.mem_neighborFinset w t).mp (mem_inter.mp h).1)
                    have htU : t ∉ Ua := fun h => ht3 u (by simp)
                      ((G.mem_neighborFinset u t).mp (mem_inter.mp h).1)
                    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨htC, fun h => by
                      rcases mem_insert.mp h with heq | h'; exact htne_w heq; exact htnN0 h'⟩, htU⟩,
                      ht3 v (by simp)⟩
                  exact (card_le_card hsub).trans hv_good
                obtain ⟨D', hD's, huD', hD'c, hD'conn, hD'dom⟩ :=
                  extend_cds_s5 G (insert u Ca) h_uCa_conn u (mem_insert_self u Ca)
                    (Ca.card - 8) {u, w, v}
                    (insert_subset (mem_insert_self u Ca) (insert_subset (mem_insert_of_mem hwC)
                      (singleton_subset_iff.mpr (mem_insert_of_mem hvC))))
                    (mem_insert_self u _) hconn3 h_undom
                have h3c : ({u, w, v} : Finset V).card ≤ 3 :=
                  (card_insert_le u {w, v}).trans (Nat.succ_le_succ ((card_insert_le w {v}).trans (by rw [card_singleton])))
                exact hfinish_D' D' hD's huD' (by omega) hD'conn hD'dom
              · push Not at hex_v_good
                -- Every `v ∈ N0` misses `≥ Ca.card - 7` of `M'`, and every `u1 ∈ MU` misses `≥ Ca.card - 7` of `M'`!
                -- Since `M'.card ≤ Ca.card - 5`, every `v ∈ N0` hits `≤ M'.card - (Ca.card - 7)` (`≤ 2 - MU.card`!) of `M'`,
                -- and every `u1 ∈ MU` hits `≤ 2 - MU.card` of `M'`.
                have hM'pos : M'.card ≥ Ca.card - 7 := by
                  by_contra hlt
                  have h_undom : ((insert u Ca).filter (fun t => t ∉ ({u, w} : Finset V) ∧
                      ∀ d ∈ ({u, w} : Finset V), ¬ G.Adj d t)).card ≤ Ca.card - 7 := by
                    have hsub : (insert u Ca).filter (fun t => t ∉ ({u, w} : Finset V) ∧
                        ∀ d ∈ ({u, w} : Finset V), ¬ G.Adj d t) ⊆ M' := fun t ht => by
                      have ht1 := (mem_filter.mp ht).1; have ht2 := (mem_filter.mp ht).2.1; have ht3 := (mem_filter.mp ht).2.2
                      have htne_u : t ≠ u := fun h => ht2 (by rw [h]; exact mem_insert_self u _)
                      have htC : t ∈ Ca := (mem_insert.mp ht1).resolve_left htne_u
                      have htne_w : t ≠ w := fun h => ht2 (by rw [h]; exact mem_insert_of_mem (mem_singleton_self w))
                      have htnN0 : t ∉ N0 := fun h => ht3 w (by simp)
                        ((G.mem_neighborFinset w t).mp (mem_inter.mp h).1)
                      have htU : t ∉ Ua := fun h => ht3 u (by simp)
                        ((G.mem_neighborFinset u t).mp (mem_inter.mp h).1)
                      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨htC, fun h => by
                        rcases mem_insert.mp h with heq | h'; exact htne_w heq; exact htnN0 h'⟩, htU⟩
                    exact (card_le_card hsub).trans (by omega)
                  obtain ⟨D', hD's, huD', hD'c, hD'conn, hD'dom⟩ :=
                    extend_cds_s5 G (insert u Ca) h_uCa_conn u (mem_insert_self u Ca)
                      (Ca.card - 7) {u, w}
                      (insert_subset (mem_insert_self u Ca) (singleton_subset_iff.mpr (mem_insert_of_mem hwC)))
                      (mem_insert_self u _) (isConnectedSet_pair_s5 G huw) h_undom
                  have h2c : ({u, w} : Finset V).card ≤ 2 := (card_insert_le u {w}).trans (by rw [card_singleton])
                  exact hfinish_D' D' hD's huD' (by omega) hD'conn hD'dom
                -- Also check `M'.card = Ca.card - 7`: if `M'.card = Ca.card - 7`, `{u, w}` leaves `≤ Ca.card - 7` (`2 + Ca - 7 = Ca - 5`), DONE!
                -- Wait: we ALREADY proved `M'.card ≤ Ca.card - 7 → False`! So `M'.card ≥ Ca.card - 6`!
                have hM'ge6 : Ca.card - 6 ≤ M'.card := by
                  by_contra hlt
                  have hle7 : M'.card ≤ Ca.card - 7 := by omega
                  have h_undom : ((insert u Ca).filter (fun t => t ∉ ({u, w} : Finset V) ∧
                      ∀ d ∈ ({u, w} : Finset V), ¬ G.Adj d t)).card ≤ Ca.card - 7 := by
                    have hsub : (insert u Ca).filter (fun t => t ∉ ({u, w} : Finset V) ∧
                        ∀ d ∈ ({u, w} : Finset V), ¬ G.Adj d t) ⊆ M' := fun t ht => by
                      have ht1 := (mem_filter.mp ht).1; have ht2 := (mem_filter.mp ht).2.1; have ht3 := (mem_filter.mp ht).2.2
                      have htne_u : t ≠ u := fun h => ht2 (by rw [h]; exact mem_insert_self u _)
                      have htC : t ∈ Ca := (mem_insert.mp ht1).resolve_left htne_u
                      have htne_w : t ≠ w := fun h => ht2 (by rw [h]; exact mem_insert_of_mem (mem_singleton_self w))
                      have htnN0 : t ∉ N0 := fun h => ht3 w (by simp)
                        ((G.mem_neighborFinset w t).mp (mem_inter.mp h).1)
                      have htU : t ∉ Ua := fun h => ht3 u (by simp)
                        ((G.mem_neighborFinset u t).mp (mem_inter.mp h).1)
                      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨htC, fun h => by
                        rcases mem_insert.mp h with heq | h'; exact htne_w heq; exact htnN0 h'⟩, htU⟩
                    exact (card_le_card hsub).trans hle7
                  obtain ⟨D', hD's, huD', hD'c, hD'conn, hD'dom⟩ :=
                    extend_cds_s5 G (insert u Ca) h_uCa_conn u (mem_insert_self u Ca)
                      (Ca.card - 7) {u, w}
                      (insert_subset (mem_insert_self u Ca) (singleton_subset_iff.mpr (mem_insert_of_mem hwC)))
                      (mem_insert_self u _) (isConnectedSet_pair_s5 G huw) h_undom
                  have h2c : ({u, w} : Finset V).card ≤ 2 := (card_insert_le u {w}).trans (by rw [card_singleton])
                  exact hfinish_D' D' hD's huD' (by omega) hD'conn hD'dom
                -- So `MU.card ≤ 1` (`M'.card ∈ {Ca - 6, Ca - 5}`).
                have hMU_le1 : MU.card ≤ 1 := by omega
                have hhit_le : ∀ x ∈ N0 ∪ MU, (M'.filter (fun m => G.Adj x m)).card ≤ M'.card - (Ca.card - 7) := fun x hx => by
                  have hsplit := Finset.card_filter_add_card_filter_not (s := M') (p := fun m => G.Adj x m)
                  rcases mem_union.mp hx with hxN0 | hxMU
                  · have := hex_v_good x hxN0; omega
                  · have := hex_u1_good x hxMU; omega
                have hsum_ub : ∑ m ∈ M', ((N0 ∪ MU).filter (fun x => G.Adj x m)).card ≤
                    (N0.card + MU.card) * (M'.card - (Ca.card - 7)) := by
                  have hcomm : ∑ m ∈ M', ((N0 ∪ MU).filter (fun x => G.Adj x m)).card =
                      ∑ x ∈ N0 ∪ MU, (M'.filter (fun m => G.Adj x m)).card := by
                    simp only [Finset.card_filter]; exact Finset.sum_comm
                  rw [hcomm]
                  calc ∑ x ∈ N0 ∪ MU, (M'.filter (fun m => G.Adj x m)).card
                      ≤ ∑ _x ∈ N0 ∪ MU, (M'.card - (Ca.card - 7)) := Finset.sum_le_sum hhit_le
                    _ = (N0 ∪ MU).card * (M'.card - (Ca.card - 7)) := by simp
                    _ ≤ (N0.card + MU.card) * (M'.card - (Ca.card - 7)) :=
                      Nat.mul_le_mul_right _ (card_union_le N0 MU)
                have hlb_m : ∀ m ∈ M', 6 - M'.card ≤ ((N0 ∪ MU).filter (fun x => G.Adj x m)).card := fun m hm => by
                  have hmM := (mem_sdiff.mp hm).1; have hmnU := (mem_sdiff.mp hm).2
                  have hmC := (mem_sdiff.mp hmM).1; have hmn := (mem_sdiff.mp hmM).2
                  have hsub : G.neighborFinset m ∩ Ca ⊆ (N0 ∪ MU).filter (fun x => G.Adj x m) ∪ M'.erase m := fun t ht => by
                    have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
                    by_cases htn : t ∈ insert w N0
                    · rcases mem_insert.mp htn with heq | htN0
                      · exact absurd (heq ▸ hmt).symm (fun h => hmn (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset w m).mpr h, hmC⟩)))
                      · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_left _ htN0, hmt.symm⟩)
                    · have htM : t ∈ M := mem_sdiff.mpr ⟨htC, htn⟩
                      by_cases htU : t ∈ Ua
                      · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_right _ (mem_inter.mpr ⟨htM, htU⟩), hmt.symm⟩)
                      · exact mem_union_right _ (mem_erase.mpr ⟨hmt.ne.symm, mem_sdiff.mpr ⟨htM, htU⟩⟩)
                  have h1 := (card_le_card hsub).trans (card_union_le _ _)
                  rw [card_erase_of_mem hm] at h1
                  have := hCa_deg5_nU m (mem_sdiff.mpr ⟨hmC, hmnU⟩); omega
                have hsum_lb : M'.card * (6 - M'.card) ≤ ∑ m ∈ M', ((N0 ∪ MU).filter (fun x => G.Adj x m)).card := by
                  calc M'.card * (6 - M'.card) = ∑ _m ∈ M', (6 - M'.card) := by simp
                    _ ≤ ∑ m ∈ M', ((N0 ∪ MU).filter (fun x => G.Adj x m)).card := Finset.sum_le_sum hlb_m
                -- Check `(Ca.card, M'.card, MU.card)`:
                -- `Ca=9`: `M' ∈ {3, 4}`. If `M'=3` (`MU=1`): `3*3=9 ≤ 5*1=5` (false!). If `M'=4` (`MU=0`): `4*2=8 ≤ 4*2=8` ⇒ `M'=K_4`!
                -- `Ca=10`: `M' ∈ {4, 5}`. If `M'=4` (`MU=1`): `4*2=8 ≤ 5*1=5` (false!). If `M'=5` (`MU=0`): `5*1=5 ≤ 4*2=8` ⇒ `∃ m1` with `deg_{M'}=4` (`m1` hits ALL of `M'`)? Wait `M'=5` (`MU=0`, `Ca=10`): `Ca` has `N0=4, M=5` (`w` hits `N0=4`): `|M|=5, deg_{M'}(m) + deg_{N0}(m) ≥ 5`! If `∀ v ∈ N0, hits ≤ 2` and `|M'|=5`: can `∀ m ∈ M', deg_{M'}(m) = 3` and `deg_{N0}(m) = 2` (`5*2 = 10 > 4*2 = 8`!!)? NO (`sum ≥ 5*1 = 5`, max `8`) — wait `Ca=10, M'=5` CAN have `deg_{M'} = 3, 3, 4, 4, 4` (`sum_{N0} = 2+2+1+1+1 = 7 ≤ 8`), in which case pick `m1 ∈ M'` with `deg_{M'}(m1) = 4` (`m1` hits ALL of `M'`), AND `m1` hits some `v1 ∈ N0` (`{u, w, v1, m1}` has size `4 = Ca.card - 6`!!)!
                -- `Ca=11`: `M' ∈ {5, 6}`. If `M'=5` (`MU=1`): `5*1=5 ≤ 5*1=5` ⇒ equality forces `∀ m ∈ M', deg_{M'}(m) = 4` (`M' = K_5`!), pick `m1 ∈ M'` hitting `x ∈ N0 ∪ MU`: `{u, w, x, m1}` (`4 ≤ 5`!)! If `M'=6` (`MU=0`): `∑_{m ∈ M'} deg_{N0}(m) ≤ 8`, so at most `4` vertices have `deg_{N0} ≥ 2`, wait if `∀ m ∈ M', deg_{M'}(m) = 4` (`deg_{N0}(m) ≥ 1`): `6` vertices of `M'` with `deg_{M'} = 4` (`sum_{N0} ≤ 8` ⇒ `∃ m1` with `deg_{M'}(m1) = 5` OR `deg_{M'}(m1) = 4` + `N_M'` leaves 1 miss)!
                --Wait! Even better for `Ca=11, M'=6`: if `∃ m1 ∈ M'` with `deg_{M'}(m1) ≥ 4` (ALWAYS since `6 * 1 = 6` or `deg_{M'} = 3` needs `deg_{N0} ≥ 2`, at most 4 such vertices (`4*2=8`!), so `≥ 2` vertices have `deg_{M'} ≥ 4`!), AND `∃ v1 ∈ N0` hitting `m1`: `{u, w, v1, m1}` (`4` vertices) leaves `≤ 1` vertex of `M'`, so `extend_cds_s5` adds `≤ 1`, giving `D'.card ≤ 4 + 1 = 5 = 11 - 6`? Wait we need `D'.card ≤ Ca.card - 5 = 6`!! `4 + 1 = 5 ≤ 6`, EVEN **`4 + 2 = 6` WORKS (`deg_{M'}(m1) ≥ 3` ALREADY WORKS FOR `Ca = 11`!!)**!
                -- Look! For `Ca = 11`, we ONLY need `D'.card ≤ 6` (`4 + 2 = 6`!), so ANY `v1 ∈ N0, m1 ∈ M'` with `v1 ~ m1` AND `deg_{M'}(m1) ≥ 3` ALREADY leaves `≤ 2` misses (`{u, w, v1, m1}` + `2` = `6 = Ca.card - 5`)!!
                have h_case_split : (Ca.card = 9 ∧ M'.card = 4 ∧ MU.card = 0) ∨
                    (Ca.card = 10 ∧ M'.card = 5 ∧ MU.card = 0) ∨ (Ca.card = 11) := by
                  rcases (show Ca.card = 9 ∨ Ca.card = 10 ∨ Ca.card = 11 by omega) with hc9 | hc10 | hc11
                  · rw [hc9] at hsum_ub hM'ge6 hM_c
                    have : M'.card = 3 ∨ M'.card = 4 := by omega
                    rcases this with hm3 | hm4
                    · rw [hm3] at hsum_ub hsum_lb; simp only [hN0_4, Nat.reduceSub, Nat.reduceMul] at hsum_ub hsum_lb; omega
                    · refine Or.inl ⟨hc9, hm4, by omega⟩
                  · rw [hc10] at hsum_ub hM'ge6 hM_c
                    have : M'.card = 4 ∨ M'.card = 5 := by omega
                    rcases this with hm4 | hm5
                    · rw [hm4] at hsum_ub hsum_lb; simp only [hN0_4, Nat.reduceSub, Nat.reduceMul] at hsum_ub hsum_lb; omega
                    · refine Or.inr (Or.inl ⟨hc10, hm5, by omega⟩)
                  · exact Or.inr (Or.inr hc11)
                rcases h_case_split with ⟨hc9, hm4, hmu0⟩ | ⟨hc10, hm5, hmu0⟩ | hc11
                · -- `Ca = 9, M' = 4, MU = 0`: `4 * 2 = 8 ≤ 4 * 2`, so every `m ∈ M'` has `deg_{N0}(m) = 2`, hence `deg_{M'}(m) = 3`!
                  have hex_edge : ∃ v1 ∈ N0, ∃ m1 ∈ M', G.Adj v1 m1 := by
                    by_contra hno; push Not at hno
                    have h0 : ∑ m ∈ M', ((N0 ∪ MU).filter (fun x => G.Adj x m)).card = 0 := by
                      refine Finset.sum_eq_zero fun m hm => Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x hx hax => ?_)
                      rcases mem_union.mp hx with hxN | hxM
                      · exact hno x hxN m hm hax
                      · have : MU.card = 0 := hmu0
                        rw [card_eq_zero] at this; rw [this] at hxM; exact notMem_empty x hxM
                    rw [h0, hm4] at hsum_lb; omega
                  obtain ⟨v1, hv1N0, m1, hm1M', hv1m1⟩ := hex_edge
                  have hv1C := hN0_sub hv1N0; have hm1C := (mem_sdiff.mp (mem_sdiff.mp hm1M').1).1
                  have hm1_all : ∀ m ∈ M', m ≠ m1 → G.Adj m1 m := fun m hm hne => by
                    have hsum_eq : ∑ m ∈ M', ((N0 ∪ MU).filter (fun x => G.Adj x m)).card = 8 := by
                      rw [hm4, hc9, hN0_4, hmu0] at hsum_ub
                      rw [hm4] at hsum_lb
                      simp only [add_zero, Nat.reduceSub, Nat.reduceMul] at hsum_ub hsum_lb; omega
                    have hall2 : ∀ b ∈ M', ((N0 ∪ MU).filter (fun x => G.Adj x b)).card = 2 := by
                      intro b hb
                      by_contra hne2
                      have hge2 := hlb_m b hb
                      have hgt : 3 ≤ ((N0 ∪ MU).filter (fun x => G.Adj x b)).card := by rw [hm4] at hge2; omega
                      have hlt : ∑ m ∈ M', ((N0 ∪ MU).filter (fun x => G.Adj x m)).card ≥ 3 + 3 * 2 := by
                        have hsplit := Finset.add_sum_erase M' (fun m => ((N0 ∪ MU).filter (fun x => G.Adj x m)).card) hb
                        have hrest_sum : (M'.erase b).card * 2 ≤ ∑ m ∈ M'.erase b, ((N0 ∪ MU).filter (fun x => G.Adj x m)).card := by
                          calc (M'.erase b).card * 2 = ∑ _m ∈ M'.erase b, 2 := by simp
                            _ ≤ ∑ m ∈ M'.erase b, ((N0 ∪ MU).filter (fun x => G.Adj x m)).card :=
                              Finset.sum_le_sum fun m hm => by have := hlb_m m (mem_erase.mp hm).2; rw [hm4] at this; exact this
                        rw [card_erase_of_mem hb, hm4] at hrest_sum; omega
                      omega
                    have hsub : M'.filter (fun x => G.Adj x m1) ⊆ M'.erase m1 := fun x hx =>
                      mem_erase.mpr ⟨G.ne_of_adj (mem_filter.mp hx).2, (mem_filter.mp hx).1⟩
                    have hdeg3 : 3 ≤ (M'.filter (fun x => G.Adj x m1)).card := by
                      have hsub2 : G.neighborFinset m1 ∩ Ca ⊆ (N0 ∪ MU).filter (fun x => G.Adj x m1) ∪ M'.filter (fun x => G.Adj x m1) := fun t ht => by
                        have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m1 t).mp (mem_inter.mp ht).1
                        by_cases htn : t ∈ insert w N0
                        · rcases mem_insert.mp htn with heq | htN0
                          · exact absurd (heq ▸ hmt).symm (fun h => (mem_sdiff.mp (mem_sdiff.mp hm1M').1).2
                              (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset w m1).mpr h, hm1C⟩)))
                          · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_left _ htN0, hmt.symm⟩)
                        · have htM : t ∈ M := mem_sdiff.mpr ⟨htC, htn⟩
                          by_cases htU : t ∈ Ua
                          · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_right _ (mem_inter.mpr ⟨htM, htU⟩), hmt.symm⟩)
                          · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨htM, htU⟩, hmt.symm⟩)
                      have h1 := (card_le_card hsub2).trans (card_union_le _ _)
                      have := hCa_deg5_nU m1 (mem_sdiff.mpr ⟨hm1C, (mem_sdiff.mp hm1M').2⟩)
                      have := hall2 m1 hm1M'; omega
                    have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hm1M', hm4]; exact hdeg3)
                    have hmem : m ∈ M'.filter (fun x => G.Adj x m1) := heq ▸ mem_erase.mpr ⟨hne, hm⟩
                    exact (mem_filter.mp hmem).2.symm
                  have hwv1 : G.Adj w v1 := (G.mem_neighborFinset w v1).mp (mem_inter.mp hv1N0).1
                  have hconn3 : IsConnectedSet G {u, w, v1} := by
                    have h1 : IsConnectedSet G {v1, u, w} := isConnectedSet_insert_of_adj G
                      (isConnectedSet_pair_s5 G huw) (mem_insert_of_mem (mem_singleton_self w)) hwv1.symm
                    have hset : ({v1, u, w} : Finset V) = {u, w, v1} := by ext x; simp [or_left_comm, or_comm]
                    rwa [← hset]
                  have hconn4 : IsConnectedSet G {u, w, v1, m1} := by
                    have h1 : IsConnectedSet G {m1, u, w, v1} := isConnectedSet_insert_of_adj G hconn3
                      (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self v1))) hv1m1.symm
                    have hset : ({m1, u, w, v1} : Finset V) = {u, w, v1, m1} := by ext x; simp [or_left_comm, or_comm]
                    rwa [← hset]
                  have h4c0 : ({u, w, v1, m1} : Finset V).card ≤ 4 :=
                    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
                      (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))))
                  have h4c : ({u, w, v1, m1} : Finset V).card ≤ Ca.card - 5 := by omega
                  refine hfinish_D' {u, w, v1, m1}
                    (insert_subset (mem_insert_self u Ca) (insert_subset (mem_insert_of_mem hwC)
                      (insert_subset (mem_insert_of_mem hv1C) (singleton_subset_iff.mpr (mem_insert_of_mem hm1C)))))
                    (mem_insert_self u _) h4c hconn4 (fun t ht => ?_)
                  rcases mem_insert.mp ht with rfl | htC
                  · exact Or.inl (mem_insert_self _ _)
                  · by_cases htw : t = w; exact Or.inl (by simp [htw])
                    by_cases htN0 : t ∈ N0
                    · exact Or.inr ⟨w, by simp, (G.mem_neighborFinset w t).mp (mem_inter.mp htN0).1⟩
                    · have htM : t ∈ M := mem_sdiff.mpr ⟨htC, fun h => by
                        rcases mem_insert.mp h with heq | h'; exact htw heq; exact htN0 h'⟩
                      have htnU : t ∉ Ua := fun h => by
                        have hm_in : t ∈ MU := mem_inter.mpr ⟨htM, h⟩
                        have : MU.card = 0 := hmu0
                        rw [card_eq_zero] at this; rw [this] at hm_in; exact notMem_empty t hm_in
                      have htM' : t ∈ M' := mem_sdiff.mpr ⟨htM, htnU⟩
                      by_cases htm1 : t = m1; exact Or.inl (by simp [htm1])
                      exact Or.inr ⟨m1, by simp, hm1_all t htM' htm1⟩
                · -- `Ca = 10, M' = 5, MU = 0`: at most 4 of `M'` can have `deg_{N0} ≥ 2` (`sum ≤ 8`),
                  -- wait: if EVERY `m ∈ M'` has `deg_{M'}(m) ≤ 3`, then EVERY `m ∈ M'` has `deg_{N0}(m) ≥ 2` (`5*2 = 10 > 8`)!
                  -- So `∃ m1 ∈ M'` with `deg_{M'}(m1) = 4` (`m1` hits ALL of `M'`) AND `m1` hits some `v1 ∈ N0` (`deg_{N0}(m1) ≥ 1`)!
                  have hex_m1 : ∃ m1 ∈ M', 4 ≤ (M'.filter (fun x => G.Adj x m1)).card := by
                    by_contra hall3; push Not at hall3
                    have hge2 : ∀ m ∈ M', 2 ≤ ((N0 ∪ MU).filter (fun x => G.Adj x m)).card := fun m hm => by
                      have hmC := (mem_sdiff.mp (mem_sdiff.mp hm).1).1
                      have hsub2 : G.neighborFinset m ∩ Ca ⊆ (N0 ∪ MU).filter (fun x => G.Adj x m) ∪ M'.filter (fun x => G.Adj x m) := fun t ht => by
                        have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
                        by_cases htn : t ∈ insert w N0
                        · rcases mem_insert.mp htn with heq | htN0
                          · exact absurd (heq ▸ hmt).symm (fun h => (mem_sdiff.mp (mem_sdiff.mp hm).1).2
                              (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset w m).mpr h, hmC⟩)))
                          · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_left _ htN0, hmt.symm⟩)
                        · have htM : t ∈ M := mem_sdiff.mpr ⟨htC, htn⟩
                          by_cases htU : t ∈ Ua
                          · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_right _ (mem_inter.mpr ⟨htM, htU⟩), hmt.symm⟩)
                          · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨htM, htU⟩, hmt.symm⟩)
                      have h1 := (card_le_card hsub2).trans (card_union_le _ _)
                      have := hCa_deg5_nU m (mem_sdiff.mpr ⟨hmC, (mem_sdiff.mp hm).2⟩)
                      have := hall3 m hm; omega
                    have hsum2 : M'.card * 2 ≤ ∑ m ∈ M', ((N0 ∪ MU).filter (fun x => G.Adj x m)).card := by
                      calc M'.card * 2 = ∑ _m ∈ M', 2 := by simp
                        _ ≤ ∑ m ∈ M', ((N0 ∪ MU).filter (fun x => G.Adj x m)).card := Finset.sum_le_sum hge2
                    rw [hm5, hc10, hN0_4, hmu0] at hsum_ub
                    rw [hm5] at hsum_lb
                    simp only [add_zero, Nat.reduceSub, Nat.reduceMul] at hsum_ub; omega
                  obtain ⟨m1, hm1M', hm1_4⟩ := hex_m1
                  have hm1C := (mem_sdiff.mp (mem_sdiff.mp hm1M').1).1
                  have hlb1 := hlb_m m1 hm1M'
                  have hex_v1 : ∃ v1 ∈ N0, G.Adj v1 m1 := by
                    have hpos : 0 < ((N0 ∪ MU).filter (fun x => G.Adj x m1)).card := by rw [hm5] at hlb1; omega
                    obtain ⟨x, hx⟩ := card_pos.mp hpos
                    rcases mem_union.mp (mem_filter.mp hx).1 with hxN | hxM
                    · exact ⟨x, hxN, (mem_filter.mp hx).2⟩
                    · exfalso; have : MU.card = 0 := hmu0; rw [card_eq_zero] at this; rw [this] at hxM; exact notMem_empty x hxM
                  obtain ⟨v1, hv1N0, hv1m1⟩ := hex_v1
                  have hv1C := hN0_sub hv1N0
                  have hm1_all : ∀ m ∈ M', m ≠ m1 → G.Adj m1 m := fun m hm hne => by
                    have hsub : M'.filter (fun x => G.Adj x m1) ⊆ M'.erase m1 := fun x hx =>
                      mem_erase.mpr ⟨G.ne_of_adj (mem_filter.mp hx).2, (mem_filter.mp hx).1⟩
                    have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hm1M', hm5]; exact hm1_4)
                    have hmem : m ∈ M'.filter (fun x => G.Adj x m1) := heq ▸ mem_erase.mpr ⟨hne, hm⟩
                    exact (mem_filter.mp hmem).2.symm
                  have hwv1 : G.Adj w v1 := (G.mem_neighborFinset w v1).mp (mem_inter.mp hv1N0).1
                  have hconn3 : IsConnectedSet G {u, w, v1} := by
                    have h1 : IsConnectedSet G {v1, u, w} := isConnectedSet_insert_of_adj G
                      (isConnectedSet_pair_s5 G huw) (mem_insert_of_mem (mem_singleton_self w)) hwv1.symm
                    have hset : ({v1, u, w} : Finset V) = {u, w, v1} := by ext x; simp [or_left_comm, or_comm]
                    rwa [← hset]
                  have hconn4 : IsConnectedSet G {u, w, v1, m1} := by
                    have h1 : IsConnectedSet G {m1, u, w, v1} := isConnectedSet_insert_of_adj G hconn3
                      (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self v1))) hv1m1.symm
                    have hset : ({m1, u, w, v1} : Finset V) = {u, w, v1, m1} := by ext x; simp [or_left_comm, or_comm]
                    rwa [← hset]
                  have h4c0 : ({u, w, v1, m1} : Finset V).card ≤ 4 :=
                    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
                      (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))))
                  have h4c : ({u, w, v1, m1} : Finset V).card ≤ Ca.card - 5 := by omega
                  refine hfinish_D' {u, w, v1, m1}
                    (insert_subset (mem_insert_self u Ca) (insert_subset (mem_insert_of_mem hwC)
                      (insert_subset (mem_insert_of_mem hv1C) (singleton_subset_iff.mpr (mem_insert_of_mem hm1C)))))
                    (mem_insert_self u _) h4c hconn4 (fun t ht => ?_)
                  rcases mem_insert.mp ht with rfl | htC
                  · exact Or.inl (mem_insert_self _ _)
                  · by_cases htw : t = w; exact Or.inl (by simp [htw])
                    by_cases htN0 : t ∈ N0
                    · exact Or.inr ⟨w, by simp, (G.mem_neighborFinset w t).mp (mem_inter.mp htN0).1⟩
                    · have htM : t ∈ M := mem_sdiff.mpr ⟨htC, fun h => by
                        rcases mem_insert.mp h with heq | h'; exact htw heq; exact htN0 h'⟩
                      have htnU : t ∉ Ua := fun h => by
                        have hm_in : t ∈ MU := mem_inter.mpr ⟨htM, h⟩
                        have : MU.card = 0 := hmu0
                        rw [card_eq_zero] at this; rw [this] at hm_in; exact notMem_empty t hm_in
                      have htM' : t ∈ M' := mem_sdiff.mpr ⟨htM, htnU⟩
                      by_cases htm1 : t = m1; exact Or.inl (by simp [htm1])
                      exact Or.inr ⟨m1, by simp, hm1_all t htM' htm1⟩
                · -- `Ca = 11`: `M'.card ∈ {5, 6}`! Need `D'.card ≤ 6` (`{u, w, x1, m1}` + `≤ 2` undominated!).
                  -- Pick `m1 ∈ M'` with `3 ≤ deg_{M'}(m1)` and `∃ x1 ∈ N0 ∪ MU, G.Adj x1 m1`!
                  -- Wait: `M'.card ∈ {5, 6}`, `sum_{m ∈ M'} deg_{N0 ∪ MU}(m) ≤ 5 * 2 = 10`, wait if `∀ m ∈ M', deg_{M'}(m) ≤ 2` (`deg_{N0∪MU} ≥ 3`),
                  -- `5*3 = 15 > 5` (`M'=5`) or `6*3 = 18 > 8` (`M'=6`), IMPOSSIBLE!
                  -- Wait even better: on `M'=5` (`MU=1`): `5*1=5 ≤ 5*1` forces `deg_{N0∪MU}(m) = 1` for ALL `m ∈ M'`, so `deg_{M'}(m) = 4` (`m1` hits ALL of `M'`!), `4` vertices `{u,w,x1,m1}`!
                  -- On `M'=6` (`MU=0`): `∑ deg_{N0}(m) ≤ 4*2 = 8` (`5`? Wait `6 - M' = 0` (`deg_{N0} ≥ 0`)!! Wait: if `M'=6` (`MU=0`), `∃ m ∈ M'` could have `deg_{N0}(m) = 0` (`deg_{M'}(m) = 5`!) AND `∃ x ∈ N0, m1 ∈ M'` with `x ~ m1` AND `deg_{M'}(m1) ≥ 3`!).
                  -- Check if EVERY `m ∈ M'` adjacent to `N0` has `deg_{M'}(m) ≤ 2`: then `deg_{N0}(m) ≥ 3`, so at most `2` vertices of `M'` can hit `N0` (`2*3 ≤ 8`, `3*3 = 9 > 8`), leaving `≥ 4` vertices of `M'` with `deg_{N0} = 0`, contradicting `Ca` connected? Even simpler: `∑_{m ∈ M', deg_{N0}(m)≥1} deg_{N0}(m) ≤ 8` AND if ALL `m ∈ M'` with `deg_{N0}(m) ≥ 1` had `deg_{M'}(m) ≤ 2` (`deg_{N0}(m) ≥ 3`), at most `2` vertices of `M'` hit `N0`, AND ANY OTHER `m' ∈ M'` (`4` of them!) has `deg_{N0}(m') = 0` (`deg_{M'}(m') = 5`), so `m'` hits BOTH of those `2` (`m' ~ m1` AND `m1` hits those `4`! So `deg_{M'}(m1) ≥ 4`, CONTRADICTION!!)!
                  -- BINGO!! SO `∃ m1 ∈ M', ∃ x1 ∈ N0 ∪ MU, G.Adj x1 m1 ∧ 3 ≤ (M'.filter (fun x => G.Adj x m1)).card` ALWAYS HOLDS FOR `Ca = 11`!!
                  have hex_pair : ∃ m1 ∈ M', ∃ x1 ∈ N0 ∪ MU, G.Adj x1 m1 ∧
                      3 ≤ (M'.filter (fun x => G.Adj x m1)).card := by
                    by_contra hno; push Not at hno
                    -- Any `m ∈ M'` with `∃ x1 ∈ N0 ∪ MU, G.Adj x1 m` has `deg_{M'}(m) ≤ 2`, hence `deg_{N0 ∪ MU}(m) ≥ 3`!
                    have hge3 : ∀ m ∈ M', 1 ≤ ((N0 ∪ MU).filter (fun x => G.Adj x m)).card →
                        3 ≤ ((N0 ∪ MU).filter (fun x => G.Adj x m)).card := fun m hm hpos => by
                      obtain ⟨x1, hx1⟩ := card_pos.mp hpos
                      have hx1in := (mem_filter.mp hx1).1; have hx1m := (mem_filter.mp hx1).2
                      have hm_le2 : (M'.filter (fun x => G.Adj x m)).card ≤ 2 := Nat.le_of_lt_succ (hno m hm x1 hx1in hx1m)
                      have hmC := (mem_sdiff.mp (mem_sdiff.mp hm).1).1
                      have hsub2 : G.neighborFinset m ∩ Ca ⊆ (N0 ∪ MU).filter (fun x => G.Adj x m) ∪ M'.filter (fun x => G.Adj x m) := fun t ht => by
                        have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
                        by_cases htn : t ∈ insert w N0
                        · rcases mem_insert.mp htn with heq | htN0
                          · exact absurd (heq ▸ hmt).symm (fun h => (mem_sdiff.mp (mem_sdiff.mp hm).1).2
                              (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset w m).mpr h, hmC⟩)))
                          · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_left _ htN0, hmt.symm⟩)
                        · have htM : t ∈ M := mem_sdiff.mpr ⟨htC, htn⟩
                          by_cases htU : t ∈ Ua
                          · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_right _ (mem_inter.mpr ⟨htM, htU⟩), hmt.symm⟩)
                          · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨htM, htU⟩, hmt.symm⟩)
                      have h1 := (card_le_card hsub2).trans (card_union_le _ _)
                      have := hCa_deg5_nU m (mem_sdiff.mpr ⟨hmC, (mem_sdiff.mp hm).2⟩); omega
                    -- Count `B = M'.filter (fun m => 1 ≤ deg_{N0 ∪ MU}(m))`:
                    let B := M'.filter (fun m => 1 ≤ ((N0 ∪ MU).filter (fun x => G.Adj x m)).card)
                    have hB_pos : 1 ≤ B.card := by
                      obtain ⟨m0, hm0⟩ := card_pos.mp (by omega : 0 < M'.card)
                      have hm0C := (mem_sdiff.mp (mem_sdiff.mp hm0).1).1
                      obtain ⟨c, hc, d, hdC, hdn, hcd⟩ := exists_edge_leaving_sub_s5 G Ca (insert w (N0 ∪ MU)) hCa_conn
                        (insert_subset hwC (union_subset hN0_sub (inter_subset_right.trans (by simp [Ua]))))
                        (mem_insert_self w _) hm0C (fun h => by
                          rcases mem_insert.mp h with rfl | hx
                          · exact (mem_sdiff.mp (mem_sdiff.mp hm0).1).2 (mem_insert_self _ _)
                          · rcases mem_union.mp hx with hxN | hxM
                            · exact (mem_sdiff.mp (mem_sdiff.mp hm0).1).2 (mem_insert_of_mem hxN)
                            · exact (mem_sdiff.mp hm0).2 (mem_inter.mp hxM).2)
                      have hdM' : d ∈ M' := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hdC, fun h => hdn (by
                        rcases mem_insert.mp h with heq | hx; rw [heq]; exact mem_insert_self w _; exact mem_insert_of_mem (mem_union_left _ hx))⟩,
                        fun h => hdn (mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hdC, fun h' => hdn (by
                          rcases mem_insert.mp h' with heq | hx; rw [heq]; exact mem_insert_self w _; exact mem_insert_of_mem (mem_union_left _ hx))⟩, h⟩)))⟩
                      have hc_ne_w : c ≠ w := fun h => hdn (mem_insert_of_mem (mem_union_left _ (mem_inter.mpr
                        ⟨(G.mem_neighborFinset w d).mpr (h ▸ hcd), hdC⟩)))
                      have hcNU : c ∈ N0 ∪ MU := (mem_insert.mp hc).resolve_left hc_ne_w
                      exact card_pos.mpr ⟨d, mem_filter.mpr ⟨hdM', card_pos.mpr ⟨c, mem_filter.mpr ⟨hcNU, hcd⟩⟩⟩⟩
                    have hsum_B : B.card * 3 ≤ ∑ m ∈ M', ((N0 ∪ MU).filter (fun x => G.Adj x m)).card := by
                      have hsubB : B ⊆ M' := filter_subset _ _
                      calc B.card * 3 = ∑ _m ∈ B, 3 := by simp
                        _ ≤ ∑ m ∈ B, ((N0 ∪ MU).filter (fun x => G.Adj x m)).card :=
                          Finset.sum_le_sum fun m hm => hge3 m (mem_filter.mp hm).1 (mem_filter.mp hm).2
                        _ ≤ ∑ m ∈ M', ((N0 ∪ MU).filter (fun x => G.Adj x m)).card :=
                          Finset.sum_le_sum_of_subset hsubB
                    have hB_le2 : B.card ≤ 2 := by
                      rw [hc11, hN0_4] at hsum_ub
                      have h56 : M'.card = 5 ∨ M'.card = 6 := by omega
                      rcases h56 with hm5' | hm6'
                      · rw [hm5'] at hsum_ub; simp only [Nat.reduceSub] at hsum_ub; omega
                      · have hmu_0 : MU.card = 0 := by omega
                        rw [hm6', hmu_0] at hsum_ub; simp only [add_zero, Nat.reduceSub, Nat.reduceMul] at hsum_ub; omega
                    have hM'5' : 5 ≤ M'.card := by omega
                    have hex_notB : ∃ m0 ∈ M', m0 ∉ B := by
                      have hBsub : B ⊆ M' := filter_subset _ _
                      have hpos : 0 < (M' \ B).card := by
                        rw [Finset.card_sdiff_of_subset hBsub]; omega
                      obtain ⟨m0, hm0⟩ := card_pos.mp hpos
                      exact ⟨m0, (mem_sdiff.mp hm0).1, (mem_sdiff.mp hm0).2⟩
                    obtain ⟨m0, hm0M', hm0nB⟩ := hex_notB
                    have hm0_0 : ((N0 ∪ MU).filter (fun x => G.Adj x m0)).card = 0 := by
                      by_contra hne0
                      exact hm0nB (mem_filter.mpr ⟨hm0M', Nat.pos_of_ne_zero hne0⟩)
                    have hm0_all : ∀ m ∈ M', m ≠ m0 → G.Adj m0 m := fun m hm hne => by
                      have hm0C := (mem_sdiff.mp (mem_sdiff.mp hm0M').1).1
                      have hsub2 : G.neighborFinset m0 ∩ Ca ⊆ (N0 ∪ MU).filter (fun x => G.Adj x m0) ∪ M'.filter (fun x => G.Adj x m0) := fun t ht => by
                        have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m0 t).mp (mem_inter.mp ht).1
                        by_cases htn : t ∈ insert w N0
                        · rcases mem_insert.mp htn with heq | htN0
                          · exact absurd (heq ▸ hmt).symm (fun h => (mem_sdiff.mp (mem_sdiff.mp hm0M').1).2
                              (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset w m0).mpr h, hm0C⟩)))
                          · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_left _ htN0, hmt.symm⟩)
                        · have htM : t ∈ M := mem_sdiff.mpr ⟨htC, htn⟩
                          by_cases htU : t ∈ Ua
                          · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_right _ (mem_inter.mpr ⟨htM, htU⟩), hmt.symm⟩)
                          · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨htM, htU⟩, hmt.symm⟩)
                      have h1 := (card_le_card hsub2).trans (card_union_le _ _)
                      rw [hm0_0, zero_add] at h1
                      have hdeg := hCa_deg5_nU m0 (mem_sdiff.mpr ⟨hm0C, (mem_sdiff.mp hm0M').2⟩)
                      have hsub3 : M'.filter (fun x => G.Adj x m0) ⊆ M'.erase m0 := fun x hx =>
                        mem_erase.mpr ⟨G.ne_of_adj (mem_filter.mp hx).2, (mem_filter.mp hx).1⟩
                      have heq := eq_of_subset_of_card_le hsub3 (by rw [card_erase_of_mem hm0M']; omega)
                      have hmem : m ∈ M'.filter (fun x => G.Adj x m0) := heq ▸ mem_erase.mpr ⟨hne, hm⟩
                      exact (mem_filter.mp hmem).2.symm
                    -- Pick `m1 ∈ B` (`m1 ≠ m0`), `m1` hits ALL `M' \ B` (`≥ 3` vertices!) -> `deg_{M'}(m1) ≥ 3`!
                    obtain ⟨m1, hm1B⟩ := card_pos.mp hB_pos
                    have hm1M' := (mem_filter.mp hm1B).1
                    have h_sub_nbrs : M' \ B ⊆ M'.filter (fun x => G.Adj x m1) := fun m hm => by
                      have hmM' := (mem_sdiff.mp hm).1; have hmnB := (mem_sdiff.mp hm).2
                      have hm0 : ((N0 ∪ MU).filter (fun x => G.Adj x m)).card = 0 := by
                        by_contra hne0; exact hmnB (mem_filter.mpr ⟨hmM', Nat.pos_of_ne_zero hne0⟩)
                      have hm_all : ∀ x ∈ M', x ≠ m → G.Adj m x := fun x hx hne => by
                        have hmC := (mem_sdiff.mp (mem_sdiff.mp hmM').1).1
                        have hsub2 : G.neighborFinset m ∩ Ca ⊆ (N0 ∪ MU).filter (fun y => G.Adj y m) ∪ M'.filter (fun y => G.Adj y m) := fun t ht => by
                          have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
                          by_cases htn : t ∈ insert w N0
                          · rcases mem_insert.mp htn with heq | htN0
                            · exact absurd (heq ▸ hmt).symm (fun h => (mem_sdiff.mp (mem_sdiff.mp hmM').1).2
                                (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset w m).mpr h, hmC⟩)))
                            · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_left _ htN0, hmt.symm⟩)
                          · have htM : t ∈ M := mem_sdiff.mpr ⟨htC, htn⟩
                            by_cases htU : t ∈ Ua
                            · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_right _ (mem_inter.mpr ⟨htM, htU⟩), hmt.symm⟩)
                            · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨htM, htU⟩, hmt.symm⟩)
                        have h1 := (card_le_card hsub2).trans (card_union_le _ _)
                        rw [hm0, zero_add] at h1
                        have hdeg := hCa_deg5_nU m (mem_sdiff.mpr ⟨hmC, (mem_sdiff.mp hmM').2⟩)
                        have hsub3 : M'.filter (fun y => G.Adj y m) ⊆ M'.erase m := fun y hy =>
                          mem_erase.mpr ⟨G.ne_of_adj (mem_filter.mp hy).2, (mem_filter.mp hy).1⟩
                        have heq := eq_of_subset_of_card_le hsub3 (by rw [card_erase_of_mem hmM']; omega)
                        have hmem : x ∈ M'.filter (fun y => G.Adj y m) := heq ▸ mem_erase.mpr ⟨hne, hx⟩
                        exact (mem_filter.mp hmem).2.symm
                      have hne : m1 ≠ m := fun h => hmnB (h ▸ hm1B)
                      exact mem_filter.mpr ⟨hmM', hm_all m1 hm1M' hne⟩
                    have hc3 : 3 ≤ (M'.filter (fun x => G.Adj x m1)).card := by
                      have h1 := card_le_card h_sub_nbrs
                      rw [Finset.card_sdiff_of_subset (filter_subset _ _)] at h1
                      dsimp only [B] at hB_le2; omega
                    obtain ⟨x1, hx1⟩ := card_pos.mp (mem_filter.mp hm1B).2
                    exact absurd hc3 (Nat.not_le_of_lt (hno m1 hm1M' x1 (mem_filter.mp hx1).1 (mem_filter.mp hx1).2))
                  obtain ⟨m1, hm1M', x1, hx1, hx1m1, hm1_3⟩ := hex_pair
                  have hm1C := (mem_sdiff.mp (mem_sdiff.mp hm1M').1).1
                  have hx1C : x1 ∈ Ca := by
                    rcases mem_union.mp hx1 with hxN | hxM
                    · exact hN0_sub hxN
                    · exact hUa_sub (mem_inter.mp hxM).2
                  have hconn_4 : IsConnectedSet G {u, w, x1, m1} := by
                    rcases mem_union.mp hx1 with hxN | hxM
                    · have hwx1 : G.Adj w x1 := (G.mem_neighborFinset w x1).mp (mem_inter.mp hxN).1
                      have hconn3 : IsConnectedSet G {u, w, x1} := by
                        have h1 : IsConnectedSet G {x1, u, w} := isConnectedSet_insert_of_adj G
                          (isConnectedSet_pair_s5 G huw) (mem_insert_of_mem (mem_singleton_self w)) hwx1.symm
                        have hset : ({x1, u, w} : Finset V) = {u, w, x1} := by ext t; simp [or_left_comm, or_comm]
                        rwa [← hset]
                      have h1 : IsConnectedSet G {m1, u, w, x1} := isConnectedSet_insert_of_adj G hconn3
                        (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self x1))) hx1m1.symm
                      have hset : ({m1, u, w, x1} : Finset V) = {u, w, x1, m1} := by ext t; simp [or_left_comm, or_comm]
                      rwa [← hset]
                    · have hux1 : G.Adj u x1 := (G.mem_neighborFinset u x1).mp (mem_inter.mp (mem_inter.mp hxM).2).1
                      have hconn3 : IsConnectedSet G {u, w, x1} := by
                        have h1 : IsConnectedSet G {x1, u, w} := isConnectedSet_insert_of_adj G
                          (isConnectedSet_pair_s5 G huw) (mem_insert_self u _) hux1.symm
                        have hset : ({x1, u, w} : Finset V) = {u, w, x1} := by ext t; simp [or_left_comm, or_comm]
                        rwa [← hset]
                      have h1 : IsConnectedSet G {m1, u, w, x1} := isConnectedSet_insert_of_adj G hconn3
                        (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self x1))) hx1m1.symm
                      have hset : ({m1, u, w, x1} : Finset V) = {u, w, x1, m1} := by ext t; simp [or_left_comm, or_comm]
                      rwa [← hset]
                  have h_undom : ((insert u Ca).filter (fun t => t ∉ ({u, w, x1, m1} : Finset V) ∧
                      ∀ d ∈ ({u, w, x1, m1} : Finset V), ¬ G.Adj d t)).card ≤ 2 := by
                    have hsub : (insert u Ca).filter (fun t => t ∉ ({u, w, x1, m1} : Finset V) ∧
                        ∀ d ∈ ({u, w, x1, m1} : Finset V), ¬ G.Adj d t) ⊆
                        (M'.erase m1) \ M'.filter (fun x => G.Adj x m1) := fun t ht => by
                      have ht1 := (mem_filter.mp ht).1; have ht2 := (mem_filter.mp ht).2.1; have ht3 := (mem_filter.mp ht).2.2
                      have htne_u : t ≠ u := fun h => ht2 (by rw [h]; exact mem_insert_self u _)
                      have htC : t ∈ Ca := (mem_insert.mp ht1).resolve_left htne_u
                      have htne_w : t ≠ w := fun h => ht2 (by rw [h]; simp)
                      have htnN0 : t ∉ N0 := fun h => ht3 w (by simp)
                        ((G.mem_neighborFinset w t).mp (mem_inter.mp h).1)
                      have htU : t ∉ Ua := fun h => ht3 u (by simp)
                        ((G.mem_neighborFinset u t).mp (mem_inter.mp h).1)
                      have htm1 : t ≠ m1 := fun h => ht2 (by rw [h]; simp)
                      have htM' : t ∈ M' := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨htC, fun h => by
                        rcases mem_insert.mp h with heq | h'; exact htne_w heq; exact htnN0 h'⟩, htU⟩
                      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨htm1, htM'⟩, fun h =>
                        ht3 m1 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self m1)))) (mem_filter.mp h).2.symm⟩
                    have h1 := card_le_card hsub
                    have hsub3 : M'.filter (fun x => G.Adj x m1) ⊆ M'.erase m1 := fun x hx =>
                      mem_erase.mpr ⟨G.ne_of_adj (mem_filter.mp hx).2, (mem_filter.mp hx).1⟩
                    rw [Finset.card_sdiff_of_subset hsub3, card_erase_of_mem hm1M'] at h1
                    omega
                  obtain ⟨D', hD's, huD', hD'c, hD'conn, hD'dom⟩ :=
                    extend_cds_s5 G (insert u Ca) h_uCa_conn u (mem_insert_self u Ca)
                      2 {u, w, x1, m1}
                      (insert_subset (mem_insert_self u Ca) (insert_subset (mem_insert_of_mem hwC)
                        (insert_subset (mem_insert_of_mem hx1C) (singleton_subset_iff.mpr (mem_insert_of_mem hm1C)))))
                      (mem_insert_self u _) hconn_4 h_undom
                  have h4c : ({u, w, x1, m1} : Finset V).card ≤ 4 :=
                    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
                      (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))))
                  exact hfinish_D' D' hD's huD' (by omega) hD'conn hD'dom
      · -- `Ca` is disconnected (`9 ≤ Ca.card ≤ 11`), every component has `|K| ≥ 5`.
        -- Pick `x ∈ Ca \ Ua` (`deg_{Ca}(x) ≥ 5`), its component `K` has `|K| ≥ 6`, leaving `|Ca \ K| ≤ 5` (so `Ca \ K ⊆ Ua`!),
        -- and `hConn` gives `uk ∈ K ∩ Ua` (`deg_K(uk) ≥ 4`), so `{uk}` dominates `K \ Ua` (`|Da| = 1 ≤ Ca.card - 6`)!
        obtain ⟨x0, hx0⟩ := card_pos.mp (Finset.nonempty_iff_ne_empty.mpr hCaU_empty |>.card_pos)
        have hx0C := (mem_sdiff.mp hx0).1
        haveI : Nonempty (Ca : Set V) := ⟨⟨x0, hx0C⟩⟩
        let K : Finset V := Ca.filter (fun w => ∃ hw : w ∈ Ca, (G.induce (Ca : Set V)).Reachable ⟨x0, hx0C⟩ ⟨w, hw⟩)
        have hK_sub : K ⊆ Ca := filter_subset _ _
        have hx0K : x0 ∈ K := mem_filter.mpr ⟨hx0C, hx0C, SimpleGraph.Reachable.refl _⟩
        have hK_closed : ∀ a ∈ K, ∀ b ∈ Ca, G.Adj a b → b ∈ K := fun a ha b hb hab =>
          mem_filter.mpr ⟨hb, hb, (mem_filter.mp ha).2.choose_spec.trans
            (SimpleGraph.Adj.reachable (show (G.induce (Ca : Set V)).Adj ⟨a, hK_sub ha⟩ ⟨b, hb⟩ from hab))⟩
        have hK_ge6 : 6 ≤ K.card := by
          have hsub : insert x0 (G.neighborFinset x0 ∩ Ca) ⊆ K := fun y hy => by
            rcases mem_insert.mp hy with heq | hy'
            · exact heq ▸ hx0K
            · exact hK_closed x0 hx0K y (mem_inter.mp hy').2 ((G.mem_neighborFinset x0 y).mp (mem_inter.mp hy').1)
          have hx0n : x0 ∉ G.neighborFinset x0 ∩ Ca := fun h => G.irrefl ((G.mem_neighborFinset x0 x0).mp (mem_inter.mp h).1)
          have := card_le_card hsub; rw [card_insert_of_notMem hx0n] at this
          have := hCa_deg5_nU x0 hx0; omega
        -- Check `K = Ca` impossible (`Ca` disconnected):
        have hCaK_ne : (Ca \ K).Nonempty := by
          by_contra he; rw [not_nonempty_iff_eq_empty] at he
          have hKeq : K = Ca := Subset.antisymm hK_sub (fun v hv => by
            by_contra hnv; have : v ∈ Ca \ K := mem_sdiff.mpr ⟨hv, hnv⟩; rw [he] at this; exact notMem_empty v this)
          exact hCa_conn (SimpleGraph.Connected.mk fun ⟨a, ha⟩ ⟨b, hb⟩ => by
            have haK : a ∈ K := hKeq ▸ ha; have hbK : b ∈ K := hKeq ▸ hb
            exact ((mem_filter.mp haK).2.choose_spec).symm.trans (mem_filter.mp hbK).2.choose_spec)
        have hCaK_ge5 : 5 ≤ (Ca \ K).card := by
          obtain ⟨y0, hy0⟩ := hCaK_ne
          have hy0C := (mem_sdiff.mp hy0).1; have hy0nK := (mem_sdiff.mp hy0).2
          have hsub : insert y0 (G.neighborFinset y0 ∩ Ca) ⊆ Ca \ K := fun t ht => by
            rcases mem_insert.mp ht with heq | ht'
            · exact heq ▸ hy0
            · have htC := (mem_inter.mp ht').2; have hyt := (G.mem_neighborFinset y0 t).mp (mem_inter.mp ht').1
              exact mem_sdiff.mpr ⟨htC, fun htK => hy0nK (hK_closed t htK y0 hy0C hyt.symm)⟩
          have hy0n : y0 ∉ G.neighborFinset y0 ∩ Ca := fun h => G.irrefl ((G.mem_neighborFinset y0 y0).mp (mem_inter.mp h).1)
          have := card_le_card hsub; rw [card_insert_of_notMem hy0n] at this
          have := hCa_deg4 y0 hy0C; omega
        have hK6 : K.card = 6 := by
          have := card_le_card hK_sub
          have h1 : (Ca \ K).card + K.card = Ca.card := by rw [Finset.card_sdiff_of_subset hK_sub]; omega
          omega
        have hCa11_eq : Ca.card = 11 := by
          have := card_le_card hK_sub
          have h1 : (Ca \ K).card + K.card = Ca.card := by rw [Finset.card_sdiff_of_subset hK_sub]; omega
          omega
        have hCaK_sub_Ua : Ca \ K ⊆ Ua := fun v hv => by
          by_contra hvnU
          have hvC := (mem_sdiff.mp hv).1; have hvnK := (mem_sdiff.mp hv).2
          have hsub : insert v (G.neighborFinset v ∩ Ca) ⊆ Ca \ K := fun t ht => by
            rcases mem_insert.mp ht with heq | ht'
            · exact heq ▸ hv
            · have htC := (mem_inter.mp ht').2; have hvt := (G.mem_neighborFinset v t).mp (mem_inter.mp ht').1
              exact mem_sdiff.mpr ⟨htC, fun htK => hvnK (hK_closed t htK v hvC hvt.symm)⟩
          have hvn : v ∉ G.neighborFinset v ∩ Ca := fun h => G.irrefl ((G.mem_neighborFinset v v).mp (mem_inter.mp h).1)
          have h1 := card_le_card hsub; rw [card_insert_of_notMem hvn] at h1
          have hdeg := hCa_deg5_nU v (mem_sdiff.mpr ⟨hvC, hvnU⟩)
          have h2 : (Ca \ K).card + K.card = Ca.card := by rw [Finset.card_sdiff_of_subset hK_sub]; omega
          omega
        have hK_Ua_ne : (K ∩ Ua).Nonempty := by
          by_contra he; rw [not_nonempty_iff_eq_empty] at he
          have hcomp : (Finset.univ \ K).Nonempty := ⟨z, mem_sdiff.mpr ⟨mem_univ z, fun h => hza (hK_sub h)⟩⟩
          obtain ⟨a, haK, b, hb, hab⟩ := exists_edge_leaving_k1 G hConn K ⟨x0, hx0K⟩ hcomp
          have haC := hK_sub haK
          have hbz : b ≠ z := fun h => hCa_no_z a haC (h ▸ hab).symm
          have hbu : b ≠ u := fun h => by
            have hm : a ∈ K ∩ Ua := mem_inter.mpr ⟨haK, mem_inter.mpr ⟨(G.mem_neighborFinset u a).mpr (h ▸ hab).symm, haC⟩⟩
            rw [he] at hm; exact notMem_empty a hm
          rcases hp b hbz hbu with hbC | hbCb
          · exact hb (hK_closed a haK b hbC hab)
          · exact hnab a haC b hbCb hab
        obtain ⟨uk, huk⟩ := hK_Ua_ne
        have hukK := (mem_inter.mp huk).1; have hukUa := (mem_inter.mp huk).2
        have hukC := hUa_sub hukUa
        have huuk : G.Adj u uk := (G.mem_neighborFinset u uk).mp (mem_inter.mp hukUa).1
        refine hfinish_da {uk} (singleton_subset_iff.mpr hukC) (by rw [card_singleton]; omega)
          (isConnectedSet_pair_s5 G huuk) (fun v hv => ?_)
        have hvC := (mem_sdiff.mp hv).1; have hvnU := (mem_sdiff.mp hv).2
        have hvK : v ∈ K := by
          by_contra hvnK
          exact hvnU (hCaK_sub_Ua (mem_sdiff.mpr ⟨hvC, hvnK⟩))
        by_cases hvuk : v = uk
        · exact Or.inl (hvuk ▸ mem_singleton_self uk)
        · right
          have hsub : G.neighborFinset v ∩ Ca ⊆ K.erase v := fun t ht =>
            mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)).symm,
              hK_closed v hvK t (mem_inter.mp ht).2 ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)⟩
          have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hvK, hK6]; exact hCa_deg5_nU v hv)
          have hmem : uk ∈ G.neighborFinset v ∩ Ca := heq ▸ mem_erase.mpr ⟨Ne.symm hvuk, hukK⟩
          exact ⟨uk, mem_singleton_self uk, ((G.mem_neighborFinset v uk).mp (mem_inter.mp hmem).1).symm⟩

lemma seven_hampath_from_deg3_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC7 : C.card = 7)
    (hdegC : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (hdeg3_le4 : (C.filter (fun v => (G.neighborFinset v ∩ C).card = 3)).card ≤ 4) :
    Nonempty (CycleVec (G.induce (C : Set V)) 7) ∨
    ∃ P : PathVec (G.induce (C : Set V)) 6, (G.induce (C : Set V)).degree (P.f 0) = 3 := by
  classical
  let H := G.induce (C : Set V)
  have hcardC : Fintype.card (C : Set V) = 7 := (Fintype.card_coe C).trans hC7
  have hCconn : H.Connected := induce_connected_of_le8_deg3_s5 G C (by omega) (by omega) hdegC hdeg3_le4
  by_cases hcyc : Nonempty (CycleVec H 7)
  · exact Or.inl hcyc
  · right
    haveI : Nonempty (C : Set V) := Fintype.card_pos_iff.mp (by rw [hcardC]; omega)
    obtain ⟨k, P, hmax⟩ := exists_max_pathVec H
    have hk_ge6 : 6 ≤ k := max_path_len_ge6_of_deg3_s5 G C (by omega) hCconn hdegC P hmax
    have hk_le6 : k ≤ 6 := by
      have h1 := Fintype.card_le_of_injective P.f P.inj
      rw [Fintype.card_fin, hcardC] at h1; omega
    have hk_eq6 : k = 6 := by omega
    subst hk_eq6
    exact ⟨P, (seven_path_forced_n0_s5 G C (by omega) hdegC hdeg3_le4 hcyc P hmax).1⟩

lemma nine_posa_cycle_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC9 : C.card = 9)
    (hdegC : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ C).card)
    (hdeg4_le2 : (C.filter (fun v => (G.neighborFinset v ∩ C).card ≤ 4)).card ≤ 2) :
    Nonempty (CycleVec (G.induce (C : Set V)) 9) := by
  classical
  let H := G.induce (C : Set V)
  have hcardC : Fintype.card (C : Set V) = 9 := (Fintype.card_coe C).trans hC9
  have hH_min : ∀ v : (C : Set V), 4 ≤ H.degree v := fun v => by
    rw [induce_deg_eq_inter_k1]; exact hdegC v.1 v.2
  have hCconn : H.Connected := by
    have hdeg3 : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card := fun v hv => le_trans (by omega) (hdegC v hv)
    haveI : Nonempty (C : Set V) := Fintype.card_pos_iff.mp (by rw [hcardC]; omega)
    obtain ⟨v0⟩ := ‹Nonempty (C : Set V)›
    let K := Finset.univ.filter (fun w : (C : Set V) => H.Reachable v0 w)
    have hK_ge5 : 5 ≤ K.card := by
      have hsub : insert v0 (H.neighborFinset v0) ⊆ K := fun w hw => by
        rcases mem_insert.mp hw with heq | hw'
        · exact mem_filter.mpr ⟨mem_univ _, heq ▸ (SimpleGraph.Reachable.refl v0 : H.Reachable v0 v0)⟩
        · exact mem_filter.mpr ⟨mem_univ _, SimpleGraph.Adj.reachable ((H.mem_neighborFinset v0 w).mp hw')⟩
      have hv0n : v0 ∉ H.neighborFinset v0 := fun h => H.irrefl ((H.mem_neighborFinset v0 v0).mp h)
      have := card_le_card hsub; rw [card_insert_of_notMem hv0n, H.card_neighborFinset_eq_degree] at this
      have := hH_min v0; omega
    by_contra hnc
    obtain ⟨w0, hw0⟩ : ∃ w0 : (C : Set V), w0 ∉ K := by
      by_contra hall; push Not at hall
      exact hnc (SimpleGraph.Connected.mk fun a b =>
        ((mem_filter.mp (hall a)).2).symm.trans (mem_filter.mp (hall b)).2)
    have hKc_ge5 : 5 ≤ (Finset.univ \ K).card := by
      have hsub : insert w0 (H.neighborFinset w0) ⊆ Finset.univ \ K := fun x hx => by
        rcases mem_insert.mp hx with heq | hx'
        · exact mem_sdiff.mpr ⟨mem_univ _, heq ▸ hw0⟩
        · exact mem_sdiff.mpr ⟨mem_univ _, fun hxK => hw0 (mem_filter.mpr ⟨mem_univ _,
            (mem_filter.mp hxK).2.trans (SimpleGraph.Adj.reachable ((H.mem_neighborFinset w0 x).mp hx').symm)⟩)⟩
      have hw0n : w0 ∉ H.neighborFinset w0 := fun h => H.irrefl ((H.mem_neighborFinset w0 w0).mp h)
      have := card_le_card hsub; rw [card_insert_of_notMem hw0n, H.card_neighborFinset_eq_degree] at this
      have := hH_min w0; omega
    have h1 := card_le_card (subset_univ K)
    rw [card_univ, hcardC] at h1
    have h2 : K.card + (Finset.univ \ K).card = 9 := by
      rw [Finset.card_sdiff_of_subset (subset_univ K), card_univ, hcardC]; omega
    omega
  haveI : Nonempty (C : Set V) := Fintype.card_pos_iff.mp (by rw [hcardC]; omega)
  obtain ⟨k, P, hmax⟩ := exists_max_pathVec H
  have hk_ge4 : 4 ≤ k := by
    have hsub : H.neighborFinset (P.f 0) ⊆ (Finset.univ.image P.f).erase (P.f 0) := fun w hw => by
      have hadj := (H.mem_neighborFinset (P.f 0) w).mp hw
      have hne0 : w ≠ P.f 0 := hadj.ne.symm
      refine mem_erase.mpr ⟨hne0, ?_⟩
      by_contra hwn
      have hw' : ∀ i : Fin (k + 1), P.f i ≠ w := fun i hi => hwn (mem_image.mpr ⟨i, mem_univ i, hi⟩)
      have := hmax (k + 1) (P.consHead w hw' hadj.symm); omega
    have hle : (Finset.univ.image P.f).card ≤ k + 1 := by
      have h := card_image_le (f := P.f) (s := Finset.univ)
      rw [card_univ, Fintype.card_fin] at h; exact h
    have hcard_img : ((Finset.univ.image P.f).erase (P.f 0)).card ≤ k := by
      rw [card_erase_of_mem (mem_image.mpr ⟨0, mem_univ 0, rfl⟩)]
      exact Nat.sub_le_sub_right hle 1
    have h1 := (card_le_card hsub).trans hcard_img
    rw [H.card_neighborFinset_eq_degree] at h1
    have := hH_min (P.f 0); omega
  have hk_le8 : k ≤ 8 := by
    have h1 := Fintype.card_le_of_injective P.f P.inj; rw [Fintype.card_fin, hcardC] at h1; omega
  have hcyc_of_ends : ∀ (Q : PathVec H k),
      (H.Adj (Q.f 0) (Q.f (Fin.last k)) ∨
        ∃ i : Fin k, H.Adj (Q.f 0) (Q.f i.succ) ∧ H.Adj (Q.f i.castSucc) (Q.f (Fin.last k))) →
      Nonempty (CycleVec H (k + 1)) := fun Q h => by
    rcases h with h0k | ⟨i, h0i, hik⟩
    · exact ⟨⟨by omega, Q.f, Q.inj, fun t => by
        by_cases htk : t.1 < k
        · have hmod : (t.1 + 1) % (k + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
          convert Q.adj ⟨t.1, htk⟩ using 2 <;> (apply Fin.ext; simp [hmod, Fin.succ])
        · have htk_eq : t.1 = k := by omega
          have hmod : (t.1 + 1) % (k + 1) = 0 := by rw [htk_eq, Nat.mod_self]
          convert h0k.symm using 2 <;> (apply Fin.ext; simp [Fin.last, htk_eq])⟩⟩
    · let c : Fin (k + 1) → (C : Set V) := fun t =>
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
            have hs : (⟨(t.1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = i.succ := Fin.ext (by simp [hmod, hti])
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
  have hdeg_sum_cyc : ∀ (Q : PathVec H k),
      (∀ t : (C : Set V), H.Adj (Q.f 0) t → t ∈ Set.range Q.f) →
      (∀ t : (C : Set V), H.Adj (Q.f (Fin.last k)) t → t ∈ Set.range Q.f) →
      k + 1 ≤ H.degree (Q.f 0) + H.degree (Q.f (Fin.last k)) →
      Nonempty (CycleVec H (k + 1)) := fun Q hr0 hrk hsum => by
    by_cases h0k : H.Adj (Q.f 0) (Q.f (Fin.last k))
    · exact hcyc_of_ends Q (Or.inl h0k)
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
        exact hcyc_of_ends Q (Or.inr ⟨i, (mem_filter.mp hi0).2, (mem_filter.mp hik).2⟩)
  have hmax_range : ∀ (Q : PathVec H k), (∀ x : Fin (k + 1), Q.f x ∈ Set.range P.f) →
      (∀ t : (C : Set V), H.Adj (Q.f 0) t → t ∈ Set.range Q.f) ∧
      (∀ t : (C : Set V), H.Adj (Q.f (Fin.last k)) t → t ∈ Set.range Q.f) := fun Q hQsub => by
    have hQeq : Set.range Q.f = Set.range P.f := by
      have h1 : Finset.univ.image Q.f ⊆ Finset.univ.image P.f := fun w hw => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hw
        obtain ⟨j, hj⟩ := hQsub i
        exact mem_image.mpr ⟨j, mem_univ j, hj⟩
      have hcard_eq : (Finset.univ.image Q.f).card = (Finset.univ.image P.f).card := by
        rw [card_image_of_injective _ Q.inj, card_image_of_injective _ P.inj]
      have heq := eq_of_subset_of_card_le h1 (by omega)
      ext w
      constructor
      · rintro ⟨i, rfl⟩; exact hQsub i
      · rintro ⟨j, rfl⟩
        have hm : P.f j ∈ Finset.univ.image Q.f := heq ▸ mem_image.mpr ⟨j, mem_univ j, rfl⟩
        obtain ⟨i, _, hi⟩ := mem_image.mp hm
        exact ⟨i, hi⟩
    constructor
    · intro t ht; by_contra htn
      have := hmax (k + 1) (Q.consHead t (fun i hi => htn ⟨i, hi⟩) ht.symm); omega
    · intro t ht; by_contra htn
      have := hmax (k + 1) (Q.snocTail t (fun i hi => htn ⟨i, hi⟩) ht); omega
  by_cases hk_lt8 : k ≤ 7
  · exfalso
    have ⟨hr0, hrk⟩ := hmax_range P (fun i => ⟨i, rfl⟩)
    obtain ⟨C'⟩ := hdeg_sum_cyc P hr0 hrk (by have := hH_min (P.f 0); have := hH_min (P.f (Fin.last k)); omega)
    let ranC : Finset (C : Set V) := Finset.univ.image C'.f
    have hran_c : ranC.card = k + 1 := by
      rw [card_image_of_injective _ C'.inj, card_univ, Fintype.card_fin]
    have hcomp_ne : (Finset.univ \ ranC).Nonempty := by
      rw [← card_pos, Finset.card_sdiff_of_subset (subset_univ _), card_univ, hcardC, hran_c]; omega
    obtain ⟨y0, hy0⟩ := hcomp_ne
    obtain ⟨a, ha, b, hb, hab⟩ := exists_edge_leaving_k1 H hCconn ranC
      ⟨C'.f 0, mem_image.mpr ⟨0, mem_univ 0, rfl⟩⟩ ⟨y0, hy0⟩
    obtain ⟨r, _, rfl⟩ := mem_image.mp ha
    let R := C'.rotate (⟨(r.1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1))
    let Q : PathVec H k := {
      f := fun i => R.f ⟨i.1, by omega⟩
      inj := fun i j hij => Fin.ext (congrArg Fin.val (R.inj hij))
      adj := fun t => by
        have hadj := R.adj ⟨t.1, by omega⟩
        have hnext : (⟨((t.1 + 1) % (k + 1)), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) =
            ⟨t.succ.1, by omega⟩ := Fin.ext (by simp [Fin.succ, Nat.mod_eq_of_lt (by omega : t.1 + 1 < k + 1)])
        rw [hnext] at hadj; exact hadj
    }
    have hQ_last : Q.f (Fin.last k) = C'.f r := by
      dsimp only [Q, R, CycleVec.rotate]
      refine congrArg C'.f (Fin.ext ?_)
      simp only [Fin.val_last]
      have hrk : r.1 < k + 1 := r.2
      have : ((r.1 + 1) % (k + 1) + k) % (k + 1) = r.1 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : r.1 + 1 + k = r.1 + (k + 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hrk]
      exact this
    have hbn : ∀ i : Fin (k + 1), Q.f i ≠ b := fun i hi => hb (by
      rw [← hi]; exact mem_image.mpr ⟨_, mem_univ _, rfl⟩)
    have := hmax (k + 1) (Q.snocTail b hbn (hQ_last ▸ hab))
    omega
  · have hk8 : k = 8 := by omega
    subst hk8
    have ⟨hr0, hrk⟩ := hmax_range P (fun i => ⟨i, rfl⟩)
    by_cases hsum9 : 9 ≤ H.degree (P.f 0) + H.degree (P.f (Fin.last 8))
    · exact hdeg_sum_cyc P hr0 hrk hsum9
    · -- Both `P.f 0` and `P.f 8` have degree `4`, so every `P.f j` (`0 < j < 8`) has degree ≥ 5!
      have hP0_4 : H.degree (P.f 0) = 4 := by have := hH_min (P.f 0); have := hH_min (P.f (Fin.last 8)); omega
      have hP8_4 : H.degree (P.f (Fin.last 8)) = 4 := by have := hH_min (P.f 0); have := hH_min (P.f (Fin.last 8)); omega
      have h08_ne : P.f 0 ≠ P.f (Fin.last 8) := fun h => by
        have := congrArg Fin.val (P.inj h); simp at this
      have h_mid_deg5 : ∀ j : Fin 9, 0 < j.1 → j.1 < 8 → 5 ≤ H.degree (P.f j) := fun j hj0 hj8 => by
        by_contra hlt
        have hj_le4 : H.degree (P.f j) ≤ 4 := by omega
        let S3 : Finset V := {(P.f 0).1, (P.f (Fin.last 8)).1, (P.f j).1}
        have h0j_ne : P.f 0 ≠ P.f j := fun h => by
          have := congrArg Fin.val (P.inj h); simp at this; omega
        have h8j_ne : P.f (Fin.last 8) ≠ P.f j := fun h => by
          have := congrArg Fin.val (P.inj h); simp at this; omega
        have hS3_card : S3.card = 3 := by
          rw [card_insert_of_notMem (fun h => by
            simp only [mem_insert, mem_singleton] at h
            rcases h with h1 | h2
            · exact h08_ne (Subtype.ext h1)
            · exact h0j_ne (Subtype.ext h2)),
            card_insert_of_notMem (fun h => h8j_ne (Subtype.ext (mem_singleton.mp h))),
            card_singleton]
        have hS3_sub : S3 ⊆ C.filter (fun v => (G.neighborFinset v ∩ C).card ≤ 4) := fun v hv => by
          simp only [S3, mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨(P.f 0).2, by
              have hd := induce_deg_eq_inter_k1 G C (P.f 0)
              change H.degree (P.f 0) = (G.neighborFinset (P.f 0).1 ∩ C).card at hd
              omega⟩
          · exact mem_filter.mpr ⟨(P.f (Fin.last 8)).2, by
              have hd := induce_deg_eq_inter_k1 G C (P.f (Fin.last 8))
              change H.degree (P.f (Fin.last 8)) = (G.neighborFinset (P.f (Fin.last 8)).1 ∩ C).card at hd
              omega⟩
          · exact mem_filter.mpr ⟨(P.f j).2, by
              have hd := induce_deg_eq_inter_k1 G C (P.f j)
              change H.degree (P.f j) = (G.neighborFinset (P.f j).1 ∩ C).card at hd
              omega⟩
        have hle := card_le_card hS3_sub; omega
      have hex_a : ∃ a : Fin 8, 1 ≤ a.1 ∧ H.Adj (P.f 0) (P.f a.succ) := by
        by_contra hno; push Not at hno
        have hsub : H.neighborFinset (P.f 0) ⊆ {P.f 1} := fun w hw => by
          have hadj := (H.mem_neighborFinset (P.f 0) w).mp hw
          obtain ⟨j, hj⟩ := hr0 w hadj
          have hj0 : j.1 ≠ 0 := fun h => H.irrefl (by rw [← hj, show j = 0 from Fin.ext h] at hadj; exact hadj)
          have hj1 : j.1 = 1 := by
            by_contra hne1
            have ha1 : 1 ≤ j.1 - 1 := by omega
            let a : Fin 8 := ⟨j.1 - 1, by omega⟩
            have has : a.succ = j := Fin.ext (by simp [a]; omega)
            exact hno a ha1 (has ▸ hj ▸ hadj)
          rw [← hj, show j = 1 from Fin.ext hj1]; exact mem_singleton_self _
        have h1 := (card_le_card hsub).trans (by rw [card_singleton])
        rw [H.card_neighborFinset_eq_degree, hP0_4] at h1; omega
      obtain ⟨a, ha1, hadj_a⟩ := hex_a
      obtain ⟨Q, hQ0, hQ8, hQran⟩ := pathVec_flip_left_s5 P a hadj_a
      have hQdeg5 : 5 ≤ H.degree (Q.f 0) := by
        rw [hQ0]; exact h_mid_deg5 a.castSucc (by dsimp; omega) (by dsimp; omega)
      have ⟨hr0', hrk'⟩ := hmax_range Q (fun i => hQran i)
      exact hdeg_sum_cyc Q hr0' hrk' (by rw [hQ8, hP8_4]; omega)

lemma nine_cds_ub_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (Cb Zb : Finset V) (huCb : u ∉ Cb) (hCb9 : Cb.card = 9)
    (hZb_sub : Zb ⊆ Cb) (hZb_le2 : Zb.card ≤ 2)
    (hdeg3 : ∀ v ∈ Cb, 3 ≤ (G.neighborFinset v ∩ Cb).card)
    (hdeg4 : ∀ v ∈ Cb \ Zb, 4 ≤ (G.neighborFinset v ∩ Cb).card)
    (hdeg4_nU : ∀ v ∈ Cb \ (G.neighborFinset u ∩ Cb), 4 ≤ (G.neighborFinset v ∩ Cb).card)
    (hdeg5 : ∀ v ∈ Cb \ (Zb ∪ (G.neighborFinset u ∩ Cb)), 5 ≤ (G.neighborFinset v ∩ Cb).card)
    (hUb_ne : (G.neighborFinset u ∩ Cb).Nonempty) :
    ∃ Db ⊆ insert u Cb, u ∈ Db ∧ Db.card ≤ 5 ∧ IsConnectedSet G Db ∧
      ∀ v ∈ Cb, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := by
  classical
  let Ub := G.neighborFinset u ∩ Cb
  have hUb_sub : Ub ⊆ Cb := inter_subset_right
  -- First, `(G.induce (Cb : Set V)).Connected`: any component has size ≥ 5 (`hZb_le2` rules out `K_4`), so `5 + 5 > 9`.
  have hCb_conn : (G.induce (Cb : Set V)).Connected := by
    let H := G.induce (Cb : Set V)
    have hcardC : Fintype.card (Cb : Set V) = 9 := (Fintype.card_coe Cb).trans hCb9
    haveI : Nonempty (Cb : Set V) := Fintype.card_pos_iff.mp (by rw [hcardC]; omega)
    obtain ⟨v0⟩ := ‹Nonempty (Cb : Set V)›
    let K := Finset.univ.filter (fun w : (Cb : Set V) => H.Reachable v0 w)
    have hcomp_ge5 : ∀ (A : Finset (Cb : Set V)), A.Nonempty →
        (∀ x ∈ A, ∀ y : (Cb : Set V), H.Adj x y → y ∈ A) → 5 ≤ A.card := fun A ⟨a0, ha0⟩ hcl => by
      by_contra hlt4
      have hA4 : A.card ≤ 4 := by omega
      have hsub_A : ∀ x ∈ A, H.neighborFinset x ⊆ A.erase x := fun x hx y hy =>
        mem_erase.mpr ⟨(H.ne_of_adj ((H.mem_neighborFinset x y).mp hy)).symm,
          hcl x hx y ((H.mem_neighborFinset x y).mp hy)⟩
      have hdeg3_A : ∀ x ∈ A, H.degree x = 3 := fun x hx => by
        rw [← H.card_neighborFinset_eq_degree]
        have h1 := (card_le_card (hsub_A x hx)).trans (by rw [card_erase_of_mem hx])
        have h2 : 3 ≤ H.degree x := by rw [induce_deg_eq_inter_k1]; exact hdeg3 x.1 x.2
        rw [← H.card_neighborFinset_eq_degree] at h2; omega
      have hA_in_Zb : A.image Subtype.val ⊆ Zb := fun w hw => by
        obtain ⟨x, hxA, rfl⟩ := mem_image.mp hw
        by_contra hnw
        have h4 : 4 ≤ H.degree x := by rw [induce_deg_eq_inter_k1]; exact hdeg4 x.1 (mem_sdiff.mpr ⟨x.2, hnw⟩)
        have := hdeg3_A x hxA; omega
      have h1 : 4 ≤ (A.image Subtype.val).card := by
        rw [card_image_of_injective _ Subtype.val_injective]
        have hsub0 : insert a0 (H.neighborFinset a0) ⊆ A := fun y hy => by
          rcases mem_insert.mp hy with rfl | hy'; exact ha0; exact hcl a0 ha0 y ((H.mem_neighborFinset a0 y).mp hy')
        have ha0n : a0 ∉ H.neighborFinset a0 := fun h => H.irrefl ((H.mem_neighborFinset a0 a0).mp h)
        have := card_le_card hsub0; rw [card_insert_of_notMem ha0n, H.card_neighborFinset_eq_degree, hdeg3_A a0 ha0] at this; omega
      have := card_le_card hA_in_Zb; omega
    have hK_ge5 : 5 ≤ K.card := hcomp_ge5 K ⟨v0, mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.refl v0⟩⟩
      fun x hx y hxy => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans hxy.reachable⟩
    by_contra hnc
    obtain ⟨w0, hw0⟩ : ∃ w0 : (Cb : Set V), w0 ∉ K := by
      by_contra hall; push Not at hall
      exact hnc (SimpleGraph.Connected.mk fun a b =>
        ((mem_filter.mp (hall a)).2).symm.trans (mem_filter.mp (hall b)).2)
    have hKc_ge5 : 5 ≤ (Finset.univ \ K).card :=
      hcomp_ge5 (Finset.univ \ K) ⟨w0, mem_sdiff.mpr ⟨mem_univ _, hw0⟩⟩ fun x hx y hxy =>
        mem_sdiff.mpr ⟨mem_univ _, fun hyK => (mem_sdiff.mp hx).2
          (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hyK).2.trans hxy.symm.reachable⟩)⟩
    have h1 : K.card + (Finset.univ \ K).card = 9 := by
      have hk := card_le_card (subset_univ K)
      rw [card_univ, hcardC] at hk
      rw [Finset.card_sdiff_of_subset (subset_univ K), card_univ, hcardC]; omega
    omega
  obtain ⟨ub, hubUb⟩ := hUb_ne
  have hubC := hUb_sub hubUb
  have huub : G.Adj u ub := (G.mem_neighborFinset u ub).mp (mem_inter.mp hubUb).1
  have h_uCb_conn : (G.induce ((insert u Cb : Finset V) : Set V)).Connected :=
    isConnectedSet_to_induce_s5 G (isConnectedSet_insert_of_adj G
      ⟨⟨ub, hubC⟩, fun x hx y hy => reachIn_of_induce hCb_conn hx hy⟩ hubC huub)
  let N0 := G.neighborFinset ub ∩ Cb
  let M := Cb \ insert ub N0
  have hN0_sub : N0 ⊆ Cb := inter_subset_right
  have hub_nN0 : ub ∉ N0 := fun h => G.irrefl ((G.mem_neighborFinset ub ub).mp (mem_inter.mp h).1)
  have hM_c : (insert ub N0).card + M.card = 9 := by
    rw [Finset.card_sdiff_of_subset (insert_subset hubC hN0_sub), hCb9]
    have := card_le_card (insert_subset hubC hN0_sub); omega
  rw [card_insert_of_notMem hub_nN0] at hM_c
  let MU := M ∩ Ub
  let M' := M \ Ub
  have hM'_c : MU.card + M'.card = M.card := by
    simpa [MU, M'] using Finset.card_inter_add_card_sdiff M Ub
  have hN0_ge3 : 3 ≤ N0.card := hdeg3 ub hubC
  by_cases hM'3 : M'.card ≤ 3
  · have hundom : ((insert u Cb).filter (fun v => v ∉ ({u, ub} : Finset V) ∧
        ∀ d ∈ ({u, ub} : Finset V), ¬ G.Adj d v)).card ≤ 3 := by
      have hsub : (insert u Cb).filter (fun v => v ∉ ({u, ub} : Finset V) ∧
          ∀ d ∈ ({u, ub} : Finset V), ¬ G.Adj d v) ⊆ M' := fun v hv => by
        have hv1 := (mem_filter.mp hv).1; have hv2 := (mem_filter.mp hv).2.1; have hv3 := (mem_filter.mp hv).2.2
        have hvne_u : v ≠ u := fun h => hv2 (by rw [h]; exact mem_insert_self u _)
        have hvC : v ∈ Cb := (mem_insert.mp hv1).resolve_left hvne_u
        have hvne_ub : v ≠ ub := fun h => hv2 (by rw [h]; exact mem_insert_of_mem (mem_singleton_self ub))
        have hvnN0 : v ∉ N0 := fun h => hv3 ub (mem_insert_of_mem (mem_singleton_self ub))
          ((G.mem_neighborFinset ub v).mp (mem_inter.mp h).1)
        have hvU : v ∉ Ub := fun h => hv3 u (mem_insert_self u _) ((G.mem_neighborFinset u v).mp (mem_inter.mp h).1)
        exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hvC, fun h => by
          rcases mem_insert.mp h with heq | h'; exact hvne_ub heq; exact hvnN0 h'⟩, hvU⟩
      exact (card_le_card hsub).trans hM'3
    obtain ⟨Db, hDb_s, huDb, hDbc, hDb_conn, hDb_dom⟩ :=
      extend_cds_s5 G (insert u Cb) h_uCb_conn u (mem_insert_self u Cb) 3 {u, ub}
        (insert_subset (mem_insert_self u Cb) (singleton_subset_iff.mpr (mem_insert_of_mem hubC)))
        (mem_insert_self u _) (isConnectedSet_pair_s5 G huub) hundom
    have h2c : ({u, ub} : Finset V).card ≤ 2 := (card_insert_le u {ub}).trans (by rw [card_singleton])
    exact ⟨Db, hDb_s, huDb, by omega, hDb_conn, fun v hv => hDb_dom v (mem_insert_of_mem hv)⟩
  · -- Now `4 ≤ M'.card ≤ 5`, and `M'.card ≤ M.card ≤ 5`, so `N0.card ∈ {3, 4}`!
    have hM'4 : 4 ≤ M'.card := by omega
    have hM5 : M.card ≤ 5 := by have := hdeg3 ub hubC; omega
    -- If `∃ x ∈ N0 ∪ MU, 2 ≤ (M'.filter (fun m => G.Adj x m)).card`, `{u, ub, x}` leaves `≤ 3`, wait `3 + 3 = 6 > 5`!
    -- Wait: we need `3 + 2 = 5`, so `{u, ub, x}` must leave `≤ 2` (`M'.card - (hits) ≤ 2`, i.e. `x` misses `≤ 2` of `M'`)!
    by_cases hex_x_good : ∃ x ∈ N0 ∪ MU, (M'.filter (fun m => ¬ G.Adj x m)).card ≤ 2
    · obtain ⟨x, hxNU, hx_good⟩ := hex_x_good
      have hxC : x ∈ Cb := by
        rcases mem_union.mp hxNU with hxN | hxM
        · exact hN0_sub hxN
        · exact hUb_sub (mem_inter.mp hxM).2
      have hconn3 : IsConnectedSet G {u, ub, x} := by
        rcases mem_union.mp hxNU with hxN | hxM
        · have hubx : G.Adj ub x := (G.mem_neighborFinset ub x).mp (mem_inter.mp hxN).1
          have h1 : IsConnectedSet G {x, u, ub} := isConnectedSet_insert_of_adj G
            (isConnectedSet_pair_s5 G huub) (mem_insert_of_mem (mem_singleton_self ub)) hubx.symm
          have hset : ({x, u, ub} : Finset V) = {u, ub, x} := by ext t; simp [or_left_comm, or_comm]
          rwa [← hset]
        · have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (mem_inter.mp (mem_inter.mp hxM).2).1
          have h1 : IsConnectedSet G {x, u, ub} := isConnectedSet_insert_of_adj G
            (isConnectedSet_pair_s5 G huub) (mem_insert_self u _) hux.symm
          have hset : ({x, u, ub} : Finset V) = {u, ub, x} := by ext t; simp [or_left_comm, or_comm]
          rwa [← hset]
      have hundom : ((insert u Cb).filter (fun v => v ∉ ({u, ub, x} : Finset V) ∧
          ∀ d ∈ ({u, ub, x} : Finset V), ¬ G.Adj d v)).card ≤ 2 := by
        have hsub : (insert u Cb).filter (fun v => v ∉ ({u, ub, x} : Finset V) ∧
            ∀ d ∈ ({u, ub, x} : Finset V), ¬ G.Adj d v) ⊆ M'.filter (fun m => ¬ G.Adj x m) := fun v hv => by
          have hv1 := (mem_filter.mp hv).1; have hv2 := (mem_filter.mp hv).2.1; have hv3 := (mem_filter.mp hv).2.2
          have hvne_u : v ≠ u := fun h => hv2 (by rw [h]; exact mem_insert_self u _)
          have hvC : v ∈ Cb := (mem_insert.mp hv1).resolve_left hvne_u
          have hvne_ub : v ≠ ub := fun h => hv2 (by rw [h]; exact mem_insert_of_mem (mem_insert_self ub _))
          have hvnN0 : v ∉ N0 := fun h => hv3 ub (mem_insert_of_mem (mem_insert_self ub _))
            ((G.mem_neighborFinset ub v).mp (mem_inter.mp h).1)
          have hvU : v ∉ Ub := fun h => hv3 u (mem_insert_self u _) ((G.mem_neighborFinset u v).mp (mem_inter.mp h).1)
          exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hvC, fun h => by
            rcases mem_insert.mp h with heq | h'; exact hvne_ub heq; exact hvnN0 h'⟩, hvU⟩,
            hv3 x (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self x)))⟩
        exact (card_le_card hsub).trans hx_good
      obtain ⟨Db, hDb_s, huDb, hDbc, hDb_conn, hDb_dom⟩ :=
        extend_cds_s5 G (insert u Cb) h_uCb_conn u (mem_insert_self u Cb) 2 {u, ub, x}
          (insert_subset (mem_insert_self u Cb) (insert_subset (mem_insert_of_mem hubC)
            (singleton_subset_iff.mpr (mem_insert_of_mem hxC))))
          (mem_insert_self u _) hconn3 hundom
      have h3c : ({u, ub, x} : Finset V).card ≤ 3 :=
        (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))
      exact ⟨Db, hDb_s, huDb, by omega, hDb_conn, fun v hv => hDb_dom v (mem_insert_of_mem hv)⟩
    · push Not at hex_x_good
      -- Every `x ∈ N0 ∪ MU` hits `≤ M'.card - 3` of `M'`!
      have hhit_le : ∀ x ∈ N0 ∪ MU, (M'.filter (fun m => G.Adj x m)).card ≤ M'.card - 3 := fun x hx => by
        have hsplit := Finset.card_filter_add_card_filter_not (s := M') (p := fun m => G.Adj x m)
        have := hex_x_good x hx; omega
      have hsum_ub : ∑ m ∈ M', ((N0 ∪ MU).filter (fun x => G.Adj x m)).card ≤ (N0.card + MU.card) * (M'.card - 3) := by
        have hcomm : ∑ m ∈ M', ((N0 ∪ MU).filter (fun x => G.Adj x m)).card =
            ∑ x ∈ N0 ∪ MU, (M'.filter (fun m => G.Adj x m)).card := by
          simp only [Finset.card_filter]; exact Finset.sum_comm
        rw [hcomm]
        calc ∑ x ∈ N0 ∪ MU, (M'.filter (fun m => G.Adj x m)).card
            ≤ ∑ _x ∈ N0 ∪ MU, (M'.card - 3) := Finset.sum_le_sum hhit_le
          _ = (N0 ∪ MU).card * (M'.card - 3) := by simp
          _ ≤ (N0.card + MU.card) * (M'.card - 3) := Nat.mul_le_mul_right _ (card_union_le N0 MU)
      have hdeg_split : ∀ m ∈ M', (if m ∈ Zb then 4 else 5) ≤
          (M'.filter (fun x => G.Adj x m)).card + ((N0 ∪ MU).filter (fun x => G.Adj x m)).card := fun m hm => by
        have hmM := (mem_sdiff.mp hm).1; have hmnU := (mem_sdiff.mp hm).2
        have hmC := (mem_sdiff.mp hmM).1; have hmn := (mem_sdiff.mp hmM).2
        have hsub : G.neighborFinset m ∩ Cb ⊆ M'.filter (fun x => G.Adj x m) ∪ (N0 ∪ MU).filter (fun x => G.Adj x m) := fun t ht => by
          have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
          by_cases htn : t ∈ insert ub N0
          · rcases mem_insert.mp htn with heq | htN0
            · exact absurd (heq ▸ hmt).symm (fun h => hmn (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset ub m).mpr h, hmC⟩)))
            · exact mem_union_right _ (mem_filter.mpr ⟨mem_union_left _ htN0, hmt.symm⟩)
          · have htM : t ∈ M := mem_sdiff.mpr ⟨htC, htn⟩
            by_cases htU : t ∈ Ub
            · exact mem_union_right _ (mem_filter.mpr ⟨mem_union_right _ (mem_inter.mpr ⟨htM, htU⟩), hmt.symm⟩)
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨htM, htU⟩, hmt.symm⟩)
        have h1 := (card_le_card hsub).trans (card_union_le _ _)
        split_ifs with hmZ
        · have := hdeg4_nU m (mem_sdiff.mpr ⟨hmC, hmnU⟩); omega
        · have := hdeg5 m (mem_sdiff.mpr ⟨hmC, fun h => by rcases mem_union.mp h with h1 | h2; exact hmZ h1; exact hmnU h2⟩)
          omega
      by_cases hM'4_eq : M'.card = 4
      · exfalso
        have hsum_lb_m : ∀ m ∈ M', (if m ∈ Zb then 1 else 2) ≤ ((N0 ∪ MU).filter (fun x => G.Adj x m)).card := fun m hm => by
          have h1 := hdeg_split m hm
          have h2 : (M'.filter (fun x => G.Adj x m)).card ≤ 3 := by
            have hsub : M'.filter (fun x => G.Adj x m) ⊆ M'.erase m := fun x hx =>
              mem_erase.mpr ⟨G.ne_of_adj (mem_filter.mp hx).2, (mem_filter.mp hx).1⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem hm, hM'4_eq])
          split_ifs at h1 ⊢ <;> omega
        have hMZ_le : (M' ∩ Zb).card ≤ (if N0.card = 3 then 1 else 2) := by
          split_ifs with h3
          · have hubZ : ub ∈ Zb := by
              by_contra hubnZ
              have h4 := hdeg4 ub (mem_sdiff.mpr ⟨hubC, hubnZ⟩)
              change 4 ≤ N0.card at h4; omega
            have hsub : M' ∩ Zb ⊆ Zb.erase ub := fun x hx =>
              mem_erase.mpr ⟨fun h => (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hx).1).1).2
                (h ▸ mem_insert_self ub N0), (mem_inter.mp hx).2⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem hubZ]; omega)
          · exact (card_le_card inter_subset_right).trans hZb_le2
        have hsum_tot : (if N0.card = 3 then 7 else 6) ≤ ∑ m ∈ M', ((N0 ∪ MU).filter (fun x => G.Adj x m)).card := by
          have hsplit : ∑ m ∈ M', ((N0 ∪ MU).filter (fun x => G.Adj x m)).card ≥
              ∑ m ∈ M', (if m ∈ Zb then 1 else 2) := Finset.sum_le_sum hsum_lb_m
          have hsum_if : ∑ m ∈ M', (if m ∈ Zb then (1 : ℕ) else 2) + (M' ∩ Zb).card = 2 * M'.card := by
            have h1 : ∀ m ∈ M', (if m ∈ Zb then (1 : ℕ) else 2) + (if m ∈ Zb then 1 else 0) = 2 := fun m _ => by
              split_ifs <;> omega
            have h2 := Finset.sum_congr rfl h1
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h2
            have h3 : ∑ m ∈ M', (if m ∈ Zb then (1 : ℕ) else 0) = (M' ∩ Zb).card := by
              rw [← card_filter, Finset.filter_mem_eq_inter]
            rw [h3] at h2; omega
          split_ifs at hMZ_le ⊢ <;> omega
        rw [hM'4_eq] at hsum_ub
        have hN0_34 : N0.card = 3 ∨ N0.card = 4 := by omega
        rcases hN0_34 with h3 | h4
        · rw [h3] at hsum_tot hsum_ub hM_c; simp only [ite_true, Nat.reduceSub] at hsum_tot hsum_ub; omega
        · rw [h4] at hsum_tot hsum_ub hM_c; simp only [show ¬ ((4 : ℕ) = 3) by omega, ite_false, Nat.reduceSub] at hsum_tot hsum_ub; omega
      · -- `M'.card = 5`, so `M.card = 5`, `MU.card = 0`, `N0.card = 3`, `ub ∈ Zb`, `(M' ∩ Zb).card ≤ 1`!
        have hM'5 : M'.card = 5 := by omega
        have hMU0 : MU.card = 0 := by omega
        have hN0_3 : N0.card = 3 := by omega
        have hubZ : ub ∈ Zb := by
          by_contra hubnZ
          have h4 := hdeg4 ub (mem_sdiff.mpr ⟨hubC, hubnZ⟩)
          change 4 ≤ N0.card at h4; omega
        have hMZ_le1 : (M' ∩ Zb).card ≤ 1 := by
          have hsub : M' ∩ Zb ⊆ Zb.erase ub := fun x hx =>
            mem_erase.mpr ⟨fun h => (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hx).1).1).2
              (h ▸ mem_insert_self ub N0), (mem_inter.mp hx).2⟩
          exact (card_le_card hsub).trans (by rw [card_erase_of_mem hubZ]; omega)
        have hex_m1 : ∃ m1 ∈ M' \ Zb, 4 ≤ (M'.filter (fun x => G.Adj x m1)).card := by
          by_contra hall; push Not at hall
          have hge2 : ∀ m ∈ M' \ Zb, 2 ≤ ((N0 ∪ MU).filter (fun x => G.Adj x m)).card := fun m hm => by
            have hmM' := (mem_sdiff.mp hm).1; have hmnZ := (mem_sdiff.mp hm).2
            have h1 := hdeg_split m hmM'
            rw [if_neg hmnZ] at h1
            have := hall m hm; omega
          have hMZ_ge4 : 4 ≤ (M' \ Zb).card := by
            have h1 : (M' \ Zb).card + (M' ∩ Zb).card = M'.card := by
              have := Finset.card_sdiff_add_card_inter M' Zb; exact this
            omega
          have hsum2 : (M' \ Zb).card * 2 ≤ ∑ m ∈ M', ((N0 ∪ MU).filter (fun x => G.Adj x m)).card := by
            calc (M' \ Zb).card * 2 = ∑ _m ∈ M' \ Zb, 2 := by simp
              _ ≤ ∑ m ∈ M' \ Zb, ((N0 ∪ MU).filter (fun x => G.Adj x m)).card := Finset.sum_le_sum hge2
              _ ≤ ∑ m ∈ M', ((N0 ∪ MU).filter (fun x => G.Adj x m)).card :=
                Finset.sum_le_sum_of_subset sdiff_subset
          rw [hM'5, hN0_3, hMU0] at hsum_ub; omega
        obtain ⟨m1, hm1, hm1_4⟩ := hex_m1
        have hm1M' := (mem_sdiff.mp hm1).1; have hm1nZ := (mem_sdiff.mp hm1).2
        have hm1C := (mem_sdiff.mp (mem_sdiff.mp hm1M').1).1
        have h1 := hdeg_split m1 hm1M'; rw [if_neg hm1nZ] at h1
        have hex_v1 : ∃ v1 ∈ N0, G.Adj v1 m1 := by
          have hsub : M'.filter (fun x => G.Adj x m1) ⊆ M'.erase m1 := fun x hx =>
            mem_erase.mpr ⟨G.ne_of_adj (mem_filter.mp hx).2, (mem_filter.mp hx).1⟩
          have hle4 := (card_le_card hsub).trans (by rw [card_erase_of_mem hm1M', hM'5])
          have hpos : 0 < ((N0 ∪ MU).filter (fun x => G.Adj x m1)).card := by omega
          obtain ⟨v1, hv1⟩ := card_pos.mp hpos
          rcases mem_union.mp (mem_filter.mp hv1).1 with hvN | hvM
          · exact ⟨v1, hvN, (mem_filter.mp hv1).2⟩
          · exfalso; rw [card_eq_zero] at hMU0; rw [hMU0] at hvM; exact notMem_empty v1 hvM
        obtain ⟨v1, hv1N0, hv1m1⟩ := hex_v1
        have hv1C := hN0_sub hv1N0
        have hubv1 : G.Adj ub v1 := (G.mem_neighborFinset ub v1).mp (mem_inter.mp hv1N0).1
        have hm1_all : ∀ m ∈ M', m ≠ m1 → G.Adj m1 m := fun m hm hne => by
          have hsub : M'.filter (fun x => G.Adj x m1) ⊆ M'.erase m1 := fun x hx =>
            mem_erase.mpr ⟨G.ne_of_adj (mem_filter.mp hx).2, (mem_filter.mp hx).1⟩
          have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hm1M', hM'5]; exact hm1_4)
          have hmem : m ∈ M'.filter (fun x => G.Adj x m1) := heq ▸ mem_erase.mpr ⟨hne, hm⟩
          exact (mem_filter.mp hmem).2.symm
        have hconn3 : IsConnectedSet G {u, ub, v1} := by
          have h1 : IsConnectedSet G {v1, u, ub} := isConnectedSet_insert_of_adj G
            (isConnectedSet_pair_s5 G huub) (mem_insert_of_mem (mem_singleton_self ub)) hubv1.symm
          have hset : ({v1, u, ub} : Finset V) = {u, ub, v1} := by ext t; simp [or_left_comm, or_comm]
          rwa [← hset]
        have hconn4 : IsConnectedSet G {u, ub, v1, m1} := by
          have h1 : IsConnectedSet G {m1, u, ub, v1} := isConnectedSet_insert_of_adj G hconn3
            (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self v1))) hv1m1.symm
          have hset : ({m1, u, ub, v1} : Finset V) = {u, ub, v1, m1} := by ext t; simp [or_left_comm, or_comm]
          rwa [← hset]
        have h4c : ({u, ub, v1, m1} : Finset V).card ≤ 5 :=
          (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
            (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton]; omega)))))
        refine ⟨{u, ub, v1, m1},
          insert_subset (mem_insert_self u Cb) (insert_subset (mem_insert_of_mem hubC)
            (insert_subset (mem_insert_of_mem hv1C) (singleton_subset_iff.mpr (mem_insert_of_mem hm1C)))),
          mem_insert_self u _, h4c, hconn4, fun t ht => ?_⟩
        by_cases htub : t = ub; exact Or.inl (by simp [htub])
        by_cases htN0 : t ∈ N0
        · exact Or.inr ⟨ub, by simp, (G.mem_neighborFinset ub t).mp (mem_inter.mp htN0).1⟩
        · have htM : t ∈ M := mem_sdiff.mpr ⟨ht, fun h => by
            rcases mem_insert.mp h with heq | h'; exact htub heq; exact htN0 h'⟩
          have htnU : t ∉ Ub := fun h => by
            have hm_in : t ∈ MU := mem_inter.mpr ⟨htM, h⟩
            rw [card_eq_zero] at hMU0; rw [hMU0] at hm_in; exact notMem_empty t hm_in
          have htM' : t ∈ M' := mem_sdiff.mpr ⟨htM, htnU⟩
          by_cases htm1 : t = m1; exact Or.inl (by simp [htm1])
          exact Or.inr ⟨m1, by simp, hm1_all t htM' htm1⟩

/-- **Helper 4**: Closes `Ca.card = 6, ¬ Ore Ca` (`6 ≤ Cb.card ≤ 9`, `4 ≤ Δ ≤ 7`). -/
lemma k1_s5_ca6_close (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : u ≠ z)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    {Δ : ℕ} (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7) (hn : Fintype.card V = 10 + Δ)
    (Ca Cb : Finset V) (hza : z ∉ Ca) (hzb : z ∉ Cb) (hua : u ∉ Ca) (hub : u ∉ Cb)
    (hdj : Disjoint Ca Cb) (hp : ∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb)
    (hcs : Ca.card + Cb.card = 8 + Δ)
    (hnab : ∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b)
    (hCa_min : ∀ v ∈ Ca, 3 ≤ (G.neighborFinset v ∩ Ca).card)
    (hCb_min : ∀ v ∈ Cb, 3 ≤ (G.neighborFinset v ∩ Cb).card)
    (hCa6 : Ca.card = 6)
    (hnot_ore_a : ¬ ∀ x ∈ Ca, ∀ y ∈ Ca, x ≠ y → ¬ G.Adj x y →
      Ca.card + 1 ≤ (G.neighborFinset x ∩ Ca).card + (G.neighborFinset y ∩ Ca).card) :
    IsTraceable G := by
  classical
  push Not at hnot_ore_a
  obtain ⟨x, hxC, y, hyC, hxy, _, hsum_lt⟩ := hnot_ore_a
  have hboth_zu : ∀ v ∈ Ca, (G.neighborFinset v ∩ Ca).card = 3 → G.Adj z v ∧ G.Adj u v := fun v hv h3 => by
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
  have hx3 := hCa_min x hxC; have hy3 := hCa_min y hyC
  obtain ⟨hzx, hux⟩ := hboth_zu x hxC (by omega)
  obtain ⟨hzy, huy⟩ := hboth_zu y hyC (by omega)
  -- Obtain Hamiltonian path `Pa : PathVec G 5` in `Ca` from `za` (`~ z`) to `ua` (`~ u`):
  obtain ⟨za, ua, Pa, hzaC, huaC, hza_ne_ua, hzza, huua, hPa0, hPa5, hPaC⟩ :=
    k1_nonOre6_path_s5 G z u hrest Ca Cb hza hua hp hnab hCa6 hCa_min x y hxC hyC hxy hzx hux hzy huy
  let Zb := G.neighborFinset z ∩ Cb
  let Ub := G.neighborFinset u ∩ Cb
  have hZb_sub : Zb ⊆ Cb := inter_subset_right
  have hUb_sub : Ub ⊆ Cb := inter_subset_right
  have hZb_le2 : Zb.card ≤ 2 := by
    have hdisj_xy : Disjoint Zb ({x, y} : Finset V) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      have hwCb := hZb_sub hw1
      simp only [mem_insert, mem_singleton] at hw2
      rcases hw2 with rfl | rfl
      · exact Finset.disjoint_left.mp hdj hxC hwCb
      · exact Finset.disjoint_left.mp hdj hyC hwCb
    have hsub : Zb ∪ {x, y} ⊆ G.neighborFinset z := union_subset inter_subset_left (fun w hw => by
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with heq | heq
      · rw [heq]; exact (G.mem_neighborFinset z x).mpr hzx
      · rw [heq]; exact (G.mem_neighborFinset z y).mpr hzy)
    have h1 := card_le_card hsub
    rw [card_union_of_disjoint hdisj_xy, card_insert_of_notMem (fun h => hxy (mem_singleton.mp h)), card_singleton,
      G.card_neighborFinset_eq_degree] at h1
    omega
  have hCb_deg4_nZ : ∀ v ∈ Cb \ Zb, 4 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv => by
    have hvC := (mem_sdiff.mp hv).1; have hvnZ := (mem_sdiff.mp hv).2
    have hnz : ¬ G.Adj z v := fun h => hvnZ (mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr h, hvC⟩)
    have hNw : G.neighborFinset v ⊆ insert u (G.neighborFinset v ∩ Cb) := fun t ht => by
      have hadj := (G.mem_neighborFinset v t).mp ht
      by_cases htz : t = z; exact absurd (htz ▸ hadj).symm hnz
      by_cases htu : t = u; rw [htu]; exact mem_insert_self u _
      rcases hp t htz htu with hta | htb
      · exact absurd hadj.symm (hnab t hta v hvC)
      · exact mem_insert_of_mem (mem_inter.mpr ⟨ht, htb⟩)
    have h1 := (card_le_card hNw).trans (card_insert_le u _)
    have hdeg := hrest v (fun h => hzb (h ▸ hvC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hCb_deg4_nU : ∀ v ∈ Cb \ Ub, 4 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv => by
    have hvC := (mem_sdiff.mp hv).1; have hvnU := (mem_sdiff.mp hv).2
    have hnu : ¬ G.Adj u v := fun h => hvnU (mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr h, hvC⟩)
    have hNw : G.neighborFinset v ⊆ insert z (G.neighborFinset v ∩ Cb) := fun t ht => by
      have hadj := (G.mem_neighborFinset v t).mp ht
      by_cases htz : t = z; rw [htz]; exact mem_insert_self z _
      by_cases htu : t = u; exact absurd (htu ▸ hadj).symm hnu
      rcases hp t htz htu with hta | htb
      · exact absurd hadj.symm (hnab t hta v hvC)
      · exact mem_insert_of_mem (mem_inter.mpr ⟨ht, htb⟩)
    have h1 := (card_le_card hNw).trans (card_insert_le z _)
    have hdeg := hrest v (fun h => hzb (h ▸ hvC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hCb_deg5 : ∀ v ∈ Cb \ (Zb ∪ Ub), 5 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv => by
    have hvC := (mem_sdiff.mp hv).1; have hvn := (mem_sdiff.mp hv).2
    have hnz : ¬ G.Adj z v := fun h => hvn (mem_union_left _ (mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr h, hvC⟩))
    have hnu : ¬ G.Adj u v := fun h => hvn (mem_union_right _ (mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr h, hvC⟩))
    have hNw : G.neighborFinset v ⊆ G.neighborFinset v ∩ Cb := fun t ht => by
      have hadj := (G.mem_neighborFinset v t).mp ht
      by_cases htz : t = z; exact absurd (htz ▸ hadj).symm hnz
      by_cases htu : t = u; exact absurd (htu ▸ hadj).symm hnu
      rcases hp t htz htu with hta | htb
      · exact absurd hadj.symm (hnab t hta v hvC)
      · exact mem_inter.mpr ⟨ht, htb⟩
    have h1 := card_le_card hNw
    have hdeg := hrest v (fun h => hzb (h ▸ hvC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hdeg3_le2 : (Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card = 3)).card ≤ 2 := by
    have hsub : Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card = 3) ⊆ Zb := fun v hv => by
      by_contra hvnZ
      have := hCb_deg4_nZ v (mem_sdiff.mpr ⟨(mem_filter.mp hv).1, hvnZ⟩)
      have := (mem_filter.mp hv).2; omega
    exact (card_le_card hsub).trans hZb_le2
  have hCb_ge6 : 6 ≤ Cb.card := by omega
  have hCb_le9 : Cb.card ≤ 9 := by omega
  -- Splice helper when `Cb` has a HamCycle and `Ub` (or `Zb`) is nonempty:
  have hsplice_u : ∀ (Pb : PathVec G (Cb.card - 1)), (∀ i, Pb.f i ∈ Cb) → G.Adj u (Pb.f 0) → IsTraceable G :=
    fun Pb hPbC hub0 => splice_ca6_cb_path_s5 G z u huz Ca Cb hza hzb hua hub hdj hCa6 (by omega)
      (by omega) Pa hPaC (hPa0 ▸ hzza) (hPa5 ▸ huua) Pb hPbC hub0
  have hsplice_z : ∀ (Pb : PathVec G (Cb.card - 1)), (∀ i, Pb.f i ∈ Cb) → G.Adj z (Pb.f 0) → IsTraceable G := by
    intro Pb hPbC hzb0
    let Pa' := Pa.reverse
    let Qa := Pa'.consHead u (fun i h => hua (h ▸ hPaC _)) (by rw [PathVec.reverse_zero, hPa5]; exact huua)
    let Qb := Pb.consHead z (fun i h => hzb (h ▸ hPbC i)) hzb0
    have hQal : Qa.f (Fin.last _) = za := by
      dsimp only [Qa, PathVec.consHead]
      have hnz : ¬ ((Fin.last (5 + 1)).1 = 0) := by simp
      rw [dif_neg hnz]
      have hrev : Pa'.f (Fin.last 5) = Pa.f 0 := PathVec.reverse_last Pa
      exact hrev.trans hPa0
    have hQb0 : Qb.f 0 = z := by simp [Qb, PathVec.consHead]
    have hQdisj : ∀ i j, Qa.f i ≠ Qb.f j := by
      intro i j; dsimp only [Qa, Qb, PathVec.consHead]
      by_cases hi : i.1 = 0
      · rw [dif_pos hi]
        by_cases hj : j.1 = 0
        · rw [dif_pos hj]; exact huz
        · rw [dif_neg hj]; exact fun h => hub (h ▸ hPbC _)
      · rw [dif_neg hi]
        by_cases hj : j.1 = 0
        · rw [dif_pos hj]; exact fun h => hza (h ▸ hPaC _)
        · rw [dif_neg hj]; exact fun h => (Finset.disjoint_left.mp hdj) (hPaC _) (h ▸ hPbC _)
    exact isTraceable_of_pathVec_card G (Qa.appendEdge Qb hQdisj (by rw [hQal, hQb0]; exact hzza.symm)) (by omega)
  have hpath_of_cycle_s5 : ∀ (k : ℕ) (hk : k = Cb.card) (C : CycleVec (G.induce (Cb : Set V)) k)
      (w : V) (hwC : w ∈ Cb),
      ∃ Pb : PathVec G (Cb.card - 1), Pb.f 0 = w ∧ ∀ i, Pb.f i ∈ Cb := by
    intro k hk C w hwC
    subst hk
    have hC_bij : Function.Bijective C.f := ⟨C.inj, fun x => by
      haveI : Finite (Cb : Set V) := inferInstance
      have hcardC : Fintype.card (Cb : Set V) = Cb.card := Fintype.card_coe Cb
      exact ((Fintype.bijective_iff_injective_and_card C.f).mpr ⟨C.inj, by rw [Fintype.card_fin, hcardC]⟩).2 x⟩
    obtain ⟨r, hr⟩ := hC_bij.2 ⟨w, hwC⟩
    let R := C.rotate r
    let Pb : PathVec G (Cb.card - 1) := {
      f := fun i => (R.f ⟨i.1, by omega⟩).1
      inj := fun i j hij => Fin.ext (by
        have h := congrArg Fin.val (R.inj (Subtype.ext hij))
        dsimp at h; exact h)
      adj := fun t => by
        have hadj := R.adj ⟨t.1, by omega⟩
        have hnext : (⟨(t.1 + 1) % Cb.card, Nat.mod_lt _ (by omega)⟩ : Fin Cb.card) =
            ⟨t.succ.1, by omega⟩ := Fin.ext (by simp [Fin.succ, Nat.mod_eq_of_lt (by omega : t.1 + 1 < Cb.card)])
        rw [hnext] at hadj; exact hadj
    }
    have hPb0 : Pb.f 0 = w := by
      dsimp only [Pb, R, CycleVec.rotate]
      have hidx : (⟨(r.1 + (⟨(0 : Fin (Cb.card - 1 + 1)).1, by omega⟩ : Fin Cb.card).1) % Cb.card,
          Nat.mod_lt _ (by omega)⟩ : Fin Cb.card) = r :=
        Fin.ext (by simp [Nat.mod_eq_of_lt r.2])
      exact (congrArg (fun idx => (C.f idx).1) hidx).trans (congrArg Subtype.val hr)
    exact ⟨Pb, hPb0, fun i => (R.f _).2⟩
  by_cases hUb_empty : Ub = ∅
  · -- `Ub = ∅`: `Zb.Nonempty` by `hConn`, and `∀ v ∈ Cb, 4 ≤ deg_{Cb}(v)` gives a HamCycle in all `Cb.card ∈ {6..9}`!
    have hZb_ne : Zb.Nonempty := by
      by_contra he; rw [not_nonempty_iff_eq_empty] at he
      have hCb_ne : Cb.Nonempty := card_pos.mp (by omega : 0 < Cb.card)
      have hcomp : (Finset.univ \ Cb).Nonempty := ⟨z, mem_sdiff.mpr ⟨mem_univ z, hzb⟩⟩
      obtain ⟨a, ha, b, hb, hab⟩ := exists_edge_leaving_k1 G hConn Cb hCb_ne hcomp
      have hbz : b ≠ z := fun h => by
        have hm : a ∈ Zb := mem_inter.mpr ⟨(G.mem_neighborFinset z a).mpr (h ▸ hab).symm, ha⟩
        rw [he] at hm; exact notMem_empty a hm
      have hbu : b ≠ u := fun h => by
        have hm : a ∈ Ub := mem_inter.mpr ⟨(G.mem_neighborFinset u a).mpr (h ▸ hab).symm, ha⟩
        rw [hUb_empty] at hm; exact notMem_empty a hm
      rcases hp b hbz hbu with hba | hbb
      · exact absurd hab (fun h => hnab b hba a ha h.symm)
      · exact hb hbb
    obtain ⟨zb, hzbZb⟩ := hZb_ne
    have hzbC := hZb_sub hzbZb
    have hzzb : G.Adj z zb := (G.mem_neighborFinset z zb).mp (mem_inter.mp hzbZb).1
    have hCb_deg4 : ∀ v ∈ Cb, 4 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv =>
      hCb_deg4_nU v (mem_sdiff.mpr ⟨hv, fun h => by rw [hUb_empty] at h; exact notMem_empty v h⟩)
    let Hb := G.induce (Cb : Set V)
    have hcardHb : Fintype.card (Cb : Set V) = Cb.card := Fintype.card_coe Cb
    have hdegHb : ∀ v : (Cb : Set V), Hb.degree v = (G.neighborFinset v.1 ∩ Cb).card := by
      intro v; rw [← Hb.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw; exact mem_inter.mpr ⟨(G.mem_neighborFinset v.1 w.1).mpr ((Hb.mem_neighborFinset v w).mp hw), w.2⟩
      · intro w1 _ w2 _ h; exact Subtype.ext h
      · intro w hw
        exact ⟨⟨w, (mem_inter.mp hw).2⟩, (Hb.mem_neighborFinset v ⟨w, (mem_inter.mp hw).2⟩).mpr
          ((G.mem_neighborFinset v.1 w).mp (mem_inter.mp hw).1), rfl⟩
    have hHb_cyc : ∃ k : ℕ, ∃ hk : k = Cb.card, Nonempty (CycleVec Hb k) := by
      rcases (show Cb.card = 6 ∨ Cb.card = 7 ∨ Cb.card = 8 ∨ Cb.card = 9 by omega) with
          h6 | h7 | h8 | h9
      · exact ⟨Cb.card, rfl, hcardHb ▸ exists_hamCycle_of_ore Hb (by omega) (fun v w _ _ => by
          rw [hcardHb, hdegHb v, hdegHb w]; have := hCb_deg4 v.1 v.2; have := hCb_deg4 w.1 w.2; omega)⟩
      · exact ⟨Cb.card, rfl, hcardHb ▸ exists_hamCycle_of_ore Hb (by omega) (fun v w _ _ => by
          rw [hcardHb, hdegHb v, hdegHb w]; have := hCb_deg4 v.1 v.2; have := hCb_deg4 w.1 w.2; omega)⟩
      · rcases eight_vert_deg3_dichotomy_s5 G Cb h8 hCb_min (le_trans hdeg3_le2 (by omega)) with hc | ⟨P, hP0_3, _⟩
        · exact ⟨8, h8.symm, hc⟩
        · exfalso; rw [induce_deg_eq_inter_k1] at hP0_3; have := hCb_deg4 (P.f 0).1 (P.f 0).2; omega
      · have hdeg4_le2 : (Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card ≤ 4)).card ≤ 2 := by
          have hsub : Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card ≤ 4) ⊆ Zb := fun v hv => by
            by_contra hvnZ
            have := hCb_deg5 v (mem_sdiff.mpr ⟨(mem_filter.mp hv).1, fun h => by
              rcases mem_union.mp h with h1 | h2
              · exact hvnZ h1
              · rw [hUb_empty] at h2; exact notMem_empty v h2⟩)
            have := (mem_filter.mp hv).2; omega
          exact (card_le_card hsub).trans hZb_le2
        exact ⟨9, h9.symm, nine_posa_cycle_s5 G Cb h9 hCb_deg4 hdeg4_le2⟩
    obtain ⟨k, hk, ⟨C⟩⟩ := hHb_cyc
    obtain ⟨Pb, hPb0, hPbC⟩ := hpath_of_cycle_s5 k hk C zb hzbC
    exact hsplice_z Pb hPbC (hPb0 ▸ hzzb)
  · -- `Ub.Nonempty`:
    have hUb_ne : Ub.Nonempty := nonempty_iff_ne_empty.mpr hUb_empty
    obtain ⟨ub, hubUb⟩ := hUb_ne
    have hubC := hUb_sub hubUb
    have huub : G.Adj u ub := (G.mem_neighborFinset u ub).mp (mem_inter.mp hubUb).1
    rcases (show Cb.card = 6 ∨ Cb.card = 7 ∨ Cb.card = 8 ∨ Cb.card = 9 by omega) with
        h6 | h7 | h8 | h9
    · by_cases hore_b : ∀ a ∈ Cb, ∀ b ∈ Cb, a ≠ b → ¬ G.Adj a b →
          Cb.card + 1 ≤ (G.neighborFinset a ∩ Cb).card + (G.neighborFinset b ∩ Cb).card
      · obtain ⟨bb, hbb⟩ := card_pos.mp (by rw [card_erase_of_mem hubC]; omega : 0 < (Cb.erase ub).card)
        obtain ⟨Pb, hPb0, _, hPbC⟩ := hamPath_in_finset_of_ore G Cb (by omega) hore_b
          hubC (mem_erase.mp hbb).2 (mem_erase.mp hbb).1.symm
        exact hsplice_u Pb hPbC (hPb0 ▸ huub)
      · push Not at hore_b
        obtain ⟨xb, hxbC, yb, hybC, hxyb, _, hsum_lt_b⟩ := hore_b
        have hboth_zu_b : ∀ v ∈ Cb, (G.neighborFinset v ∩ Cb).card = 3 → G.Adj z v ∧ G.Adj u v := fun v hv h3 => by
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
        have hxb3 := hCb_min xb hxbC; have hyb3 := hCb_min yb hybC
        obtain ⟨hzxb, huxb⟩ := hboth_zu_b xb hxbC (by omega)
        obtain ⟨hzyb, huyb⟩ := hboth_zu_b yb hybC (by omega)
        obtain ⟨zb', ub', Pb, hzb'C, hub'C, _, hzzb', huub', hPb0, hPb5, hPbC⟩ :=
          k1_nonOre6_path_s5 G z u hrest Cb Ca hzb hub (fun v hvz hvu => (hp v hvz hvu).symm)
            (fun b hb a ha hadj => hnab a ha b hb hadj.symm) h6 hCb_min xb yb hxbC hybC hxyb hzxb huxb hzyb huyb
        have hlen5 : 5 = Cb.card - 1 := by omega
        let Pb' : PathVec G (Cb.card - 1) := hlen5 ▸ Pb.reverse
        have hPb'0 : Pb'.f 0 = ub' := by
          have : ∀ {m : ℕ} (h : 5 = m) (P : PathVec G 5), (h ▸ P).f 0 = P.f 0 := by
            intro m h P; subst h; rfl
          exact (this hlen5 Pb.reverse).trans ((PathVec.reverse_zero Pb).trans hPb5)
        have hPb'C : ∀ i, Pb'.f i ∈ Cb := fun i => by
          have : ∀ {m : ℕ} (h : 5 = m) (P : PathVec G 5) (i : Fin (m + 1)), ∃ j, (h ▸ P).f i = P.f j := by
            intro m h P i; subst h; exact ⟨i, rfl⟩
          obtain ⟨j, hj⟩ := this hlen5 Pb.reverse i
          rw [hj]; exact hPbC _
        exact hsplice_u Pb' hPb'C (hPb'0 ▸ huub')
    · rcases seven_hampath_from_deg3_s5 G Cb h7 hCb_min (le_trans hdeg3_le2 (by omega)) with ⟨⟨C⟩⟩ | ⟨P, hP0_3⟩
      · obtain ⟨Pb, hPb0, hPbC⟩ := hpath_of_cycle_s5 7 h7.symm C ub hubC
        exact hsplice_u Pb hPbC (hPb0 ▸ huub)
      · rw [induce_deg_eq_inter_k1] at hP0_3
        have hP0_C : (P.f 0).1 ∈ Cb := (P.f 0).2
        have hP0_u : G.Adj u (P.f 0).1 := by
          by_contra hnu
          have := hCb_deg4_nU (P.f 0).1 (mem_sdiff.mpr ⟨hP0_C, fun h => hnu ((G.mem_neighborFinset u _).mp (mem_inter.mp h).1)⟩)
          omega
        have hlen6 : 6 = Cb.card - 1 := by omega
        let P0 : PathVec G 6 := {
          f := fun i => (P.f i).1
          inj := fun i j hij => P.inj (Subtype.ext hij)
          adj := fun t => P.adj t
        }
        let Pb : PathVec G (Cb.card - 1) := hlen6 ▸ P0
        have hPb0 : Pb.f 0 = (P.f 0).1 := by
          have : ∀ {m : ℕ} (h : 6 = m) (Q : PathVec G 6), (h ▸ Q).f 0 = Q.f 0 := by
            intro m h Q; subst h; rfl
          exact this hlen6 P0
        have hPbC : ∀ i, Pb.f i ∈ Cb := fun i => by
          have : ∀ {m : ℕ} (h : 6 = m) (Q : PathVec G 6) (i : Fin (m + 1)), ∃ j, (h ▸ Q).f i = Q.f j := by
            intro m h Q i; subst h; exact ⟨i, rfl⟩
          obtain ⟨j, hj⟩ := this hlen6 P0 i
          rw [hj]; exact (P.f j).2
        exact hsplice_u Pb hPbC (hPb0 ▸ hP0_u)
    · rcases eight_vert_deg3_dichotomy_s5 G Cb h8 hCb_min (le_trans hdeg3_le2 (by omega)) with ⟨⟨C⟩⟩ | ⟨P, hP0_3, _⟩
      · obtain ⟨Pb, hPb0, hPbC⟩ := hpath_of_cycle_s5 8 h8.symm C ub hubC
        exact hsplice_u Pb hPbC (hPb0 ▸ huub)
      · rw [induce_deg_eq_inter_k1] at hP0_3
        have hP0_C : (P.f 0).1 ∈ Cb := (P.f 0).2
        have hP0_u : G.Adj u (P.f 0).1 := by
          by_contra hnu
          have := hCb_deg4_nU (P.f 0).1 (mem_sdiff.mpr ⟨hP0_C, fun h => hnu ((G.mem_neighborFinset u _).mp (mem_inter.mp h).1)⟩)
          omega
        have hlen7 : 7 = Cb.card - 1 := by omega
        let P0 : PathVec G 7 := {
          f := fun i => (P.f i).1
          inj := fun i j hij => P.inj (Subtype.ext hij)
          adj := fun t => P.adj t
        }
        let Pb : PathVec G (Cb.card - 1) := hlen7 ▸ P0
        have hPb0 : Pb.f 0 = (P.f 0).1 := by
          have : ∀ {m : ℕ} (h : 7 = m) (Q : PathVec G 7), (h ▸ Q).f 0 = Q.f 0 := by
            intro m h Q; subst h; rfl
          exact this hlen7 P0
        have hPbC : ∀ i, Pb.f i ∈ Cb := fun i => by
          have : ∀ {m : ℕ} (h : 7 = m) (Q : PathVec G 7) (i : Fin (m + 1)), ∃ j, (h ▸ Q).f i = Q.f j := by
            intro m h Q i; subst h; exact ⟨i, rfl⟩
          obtain ⟨j, hj⟩ := this hlen7 P0 i
          rw [hj]; exact (P.f j).2
        exact hsplice_u Pb hPbC (hPb0 ▸ hP0_u)
    · -- `Cb.card = 9`, so `Δ = 7`! Build `Da ⊆ {u, x, z, wa}` (`u ∈ Da, Da.card ≤ 3`) and `Db` (`u ∈ Db, Db.card ≤ 5`).
      exfalso
      have hΔ7' : Δ = 7 := by omega
      have hneighCa : ∀ v ∈ Ca, G.neighborFinset v ⊆ insert z (insert u (G.neighborFinset v ∩ Ca)) := fun v hv t ht => by
        have hadj := (G.mem_neighborFinset v t).mp ht
        by_cases htz : t = z; rw [htz]; exact mem_insert_self z _
        by_cases htu : t = u; exact mem_insert_of_mem (by rw [htu]; exact mem_insert_self u _)
        rcases hp t htz htu with hta | htb
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨ht, hta⟩))
        · exact absurd hadj (hnab v hv t htb)
      have hDa_ex : ∃ Da : Finset V, u ∈ Da ∧ Da.card ≤ 3 ∧ IsConnectedSet G Da ∧
          (∀ v ∈ insert z (insert u Ca), v ∈ Da ∨ ∃ d ∈ Da, G.Adj d v) := by
        rcases fibre_dominated_6_s5 G z u Ca hneighCa hCa6 hCa_min (fun v hv => hrest v (fun h => hza (h ▸ hv))) with
            ⟨wa, hwaC, hwa_univ⟩ | hCa_uz
        · have hconn3 : IsConnectedSet G {u, x, wa} := by
            by_cases hxwa : x = wa
            · have hset : ({u, x, wa} : Finset V) = {u, x} := by ext t; simp [hxwa]
              rw [hset]; exact isConnectedSet_pair_s5 G hux
            · have h1 : IsConnectedSet G {wa, u, x} := isConnectedSet_insert_of_adj G
                (isConnectedSet_pair_s5 G hux) (mem_insert_of_mem (mem_singleton_self x)) (hwa_univ x hxC hxwa)
              have hset : ({wa, u, x} : Finset V) = {u, x, wa} := by ext t; simp [or_left_comm, or_comm]
              rwa [← hset]
          have h3c : ({u, x, wa} : Finset V).card ≤ 3 :=
            (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))
          refine ⟨{u, x, wa}, mem_insert_self _ _, h3c, hconn3, fun v hv => ?_⟩
          rcases mem_insert.mp hv with rfl | hv'
          · exact Or.inr ⟨x, by simp, hzx.symm⟩
          · rcases mem_insert.mp hv' with rfl | hvC
            · exact Or.inl (mem_insert_self _ _)
            · by_cases hvwa : v = wa
              · exact Or.inl (by simp [hvwa])
              · exact Or.inr ⟨wa, by simp, hwa_univ v hvC hvwa⟩
        · have hconn3 : IsConnectedSet G {u, x, z} := by
            have h1 : IsConnectedSet G {z, u, x} := isConnectedSet_insert_of_adj G
              (isConnectedSet_pair_s5 G hux) (mem_insert_of_mem (mem_singleton_self x)) hzx
            have hset : ({z, u, x} : Finset V) = {u, x, z} := by ext t; simp [or_left_comm, or_comm]
            rwa [← hset]
          have h3c : ({u, x, z} : Finset V).card ≤ 3 :=
            (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))
          refine ⟨{u, x, z}, mem_insert_self _ _, h3c, hconn3, fun v hv => ?_⟩
          rcases mem_insert.mp hv with rfl | hv'
          · exact Or.inl (by simp)
          · rcases mem_insert.mp hv' with rfl | hvC
            · exact Or.inl (mem_insert_self _ _)
            · rcases hCa_uz v hvC with hvu | hvz
              · exact Or.inr ⟨u, mem_insert_self _ _, hvu.symm⟩
              · exact Or.inr ⟨z, by simp, hvz.symm⟩
      obtain ⟨Da, huDa, hDac, hDa_conn, hDa_dom⟩ := hDa_ex
      obtain ⟨Db, _, huDb, hDbc, hDb_conn, hDb_dom⟩ :=
        nine_cds_ub_s5 G u Cb Zb hub h9 hZb_sub hZb_le2 hCb_min hCb_deg4_nZ hCb_deg4_nU hCb_deg5 ⟨ub, hubUb⟩
      let D := Da ∪ Db
      have hDc : D.card ≤ 7 := by
        have h1 := Finset.card_union_add_card_inter Da Db
        have h2 : 1 ≤ (Da ∩ Db).card := card_pos.mpr ⟨u, mem_inter.mpr ⟨huDa, huDb⟩⟩
        change D.card + (Da ∩ Db).card = Da.card + Db.card at h1
        omega
      have hDconn : IsConnectedSet G D := by
        refine ⟨⟨u, mem_union_left Db huDa⟩, fun a ha b hb => ?_⟩
        have hra : ReachIn G D a u := by
          rcases mem_union.mp ha with haA | haB
          · exact reachIn_mono subset_union_left (hDa_conn.2 a haA u huDa)
          · exact reachIn_mono subset_union_right (hDb_conn.2 a haB u huDb)
        have hrb : ReachIn G D u b := by
          rcases mem_union.mp hb with hbA | hbB
          · exact reachIn_mono subset_union_left (hDa_conn.2 u huDa b hbA)
          · exact reachIn_mono subset_union_right (hDb_conn.2 u huDb b hbB)
        exact reachIn_trans hra hrb
      have hDdom : IsDomSet G D := fun v => by
        by_cases hvz : v = z
        · rcases hDa_dom z (mem_insert_self z _) with hzD | ⟨d, hd, hdz'⟩
          · exact ⟨z, mem_union_left Db hzD, by rw [hvz]; exact mem_insert_self z _⟩
          · exact ⟨d, mem_union_left Db hd, by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z d).mpr hdz'.symm)⟩
        · by_cases hvu : v = u
          · exact ⟨u, mem_union_left Db huDa, by rw [hvu]; exact mem_insert_self u _⟩
          · rcases hp v hvz hvu with hva | hvb
            · rcases hDa_dom v (mem_insert_of_mem (mem_insert_of_mem hva)) with hvD | ⟨d, hd, hdv⟩
              · exact ⟨v, mem_union_left Db hvD, mem_insert_self v _⟩
              · exact ⟨d, mem_union_left Db hd, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
            · rcases hDb_dom v hvb with hvD | ⟨d, hd, hdv⟩
              · exact ⟨v, mem_union_right Da hvD, mem_insert_self v _⟩
              · exact ⟨d, mem_union_right Da hd, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
      have hls := ls_ge_of_cds G D hDconn hDdom
      have hle : (10 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
        exact_mod_cast (show 10 ≤ Fintype.card V - D.card by omega)
      linarith
