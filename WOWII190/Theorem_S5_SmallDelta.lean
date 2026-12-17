import WOWII190.TheoremC_SmallN_OneTough
import WOWII190.DelZ_SmallDelta_A1

/-!
# `Theorem_S5_SmallDelta.lean` — Unconditional `11 ≤ n ≤ 13` (`s = 5, Δ ∈ {1, 2, 3}`) closure

Proves `delZ_close_s5_11to13`: for connected `G` on `11 ≤ |V| ≤ 13` with `∀ v ≠ z, 5 ≤ deg(v)`,
`deg(z) < 5`, and `Ls G < 10`, `G` is traceable (`IsTraceable G`).

Structure:
1. If `IsOneTough (G.induce {v : V | v ≠ z})`: immediate from
   `TheoremC_SmallN_OneTough.delZ_traceable_of_oneTough_le_2s3` (`s = 5, 1 ≤ Δ ≤ 3 ≤ 5 - 2`).
2. Otherwise extract `S ⊆ V \ {z}` nonempty with `f : {w // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)`
   surjective and `hno`, forcing `1 ≤ S.card ≤ 5`:
   - `S.card = 1` (`delZ_smallDelta_k1_s5`): `|C0| + |C1| = 8 + Δ ∈ {9, 10, 11}`. Handles non-Ore-HC
     `(6, 5)` via `exists_hamCycle_of_ore` + `fin6_nbrs_card` universal vertices, then splices via
     `hHC0`/`hHC1` or closes single-cut / `N(z) = {u}` by CDS of size `≤ 2`.
   - `S.card ∈ {2, 3}` (`delZ_smallDelta_k_mid_absurd_s5`): impossible via `deg(z) < 5` (every vertex
     in a fiber of minimum size `5 - k` must be adjacent to `z`).
   - `S.card = 4` (`delZ_smallDelta_k4_s5`): `Δ = 1` explicit 11-vertex Hamiltonian path; `Δ = 2`
     CDS `{w0, s*}` of size 2; `Δ = 3` CDS `{w0, s1, s2}` of size 3 by pair-averaging on `S`.
   - `S.card = 5` (`delZ_smallDelta_k5_s5`, `Δ ∈ {2, 3}`): `Δ = 2` bipartite Ore cycle on `(S, W \ {w0})`
     or CDS `{s0, w0}` of size 2; `Δ = 3` CDS of size 3 (`¬ G.Adj a b` or `N(z) ∩ S ≠ ∅`), or
     bipartite Ore cycle on `(S, W1)` / explicit 13-vertex path when `G.Adj a b`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Small Helpers -/

omit [Fintype V] [DecidableEq V] in
private lemma pathVec_of_list (G : SimpleGraph V) (L : List V) (hpos : 0 < L.length)
    (hnodup : L.Nodup) (hchain : L.IsChain G.Adj) :
    ∃ P : PathVec G (L.length - 1),
      P.f 0 = L[0] ∧
      P.f (Fin.last (L.length - 1)) = L[L.length - 1] ∧
      ∀ i, P.f i ∈ L := by
  refine ⟨⟨fun i => L[i.1]'(by omega), ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i j hij
    have h := (List.Nodup.getElem_inj_iff hnodup).mp hij
    exact Fin.ext h
  · intro t
    exact List.isChain_iff_getElem.mp hchain t.1 (by omega)
  · rfl
  · simp [Fin.last]
  · intro i; exact List.getElem_mem (by omega)

private lemma isTraceable_of_list (G : SimpleGraph V) (L : List V)
    (hlen : L.length = Fintype.card V) (hpos : 0 < L.length)
    (hnodup : L.Nodup) (hchain : L.IsChain G.Adj) : IsTraceable G := by
  obtain ⟨P, _, _, _⟩ := pathVec_of_list G L hpos hnodup hchain
  exact isTraceable_of_pathVec_card G P (by omega)

private lemma fin6_nbrs_card (a b : Fin 6) (hab : a ≠ b)
    (h1 : a ≠ prevIdx b) (h2 : b ≠ prevIdx a) :
    3 ≤ ({prevIdx a, nextIdx a, prevIdx b, nextIdx b} : Finset (Fin 6)).card ∧
    a ∉ ({prevIdx a, nextIdx a, prevIdx b, nextIdx b} : Finset (Fin 6)) ∧
    b ∉ ({prevIdx a, nextIdx a, prevIdx b, nextIdx b} : Finset (Fin 6)) := by
  revert a b
  decide

omit [Fintype V] in
private lemma orderedPairs_card (A : Finset V) :
    ((A ×ˢ A).filter (fun p : V × V => p.1 ≠ p.2)).card = A.card * (A.card - 1) := by
  have heq : (A ×ˢ A).filter (fun p : V × V => p.1 ≠ p.2) =
      A.biUnion (fun a => (A.erase a).image (fun b => (a, b))) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product, mem_biUnion, mem_image, mem_erase, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, hy⟩, hne⟩; exact ⟨x, hx, y, ⟨hne.symm, hy⟩, rfl, rfl⟩
    · rintro ⟨a, ha, b, ⟨hne, hb⟩, rfl, rfl⟩; exact ⟨⟨ha, hb⟩, hne.symm⟩
  rw [heq, card_biUnion]
  · trans ∑ _a ∈ A, (A.card - 1)
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), card_erase_of_mem ha]
    · rw [sum_const, smul_eq_mul]
  · intro x _ y _ hxy
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [mem_image] at hp1 hp2
    rcases hp1 with ⟨_, _, rfl⟩
    rcases hp2 with ⟨_, _, h2⟩
    exact hxy (Prod.mk.inj h2).1.symm

omit [Fintype V] in
private lemma exists_pair_dom_of_sum_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    (S R : Finset V)
    (hsum : ∑ v ∈ R, (S.filter (fun s => ¬ G.Adj s v)).card *
        ((S.filter (fun s => ¬ G.Adj s v)).card - 1) < S.card * (S.card - 1)) :
    ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧ ∀ v ∈ R, G.Adj s₁ v ∨ G.Adj s₂ v := by
  classical
  let P : Finset (V × V) := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
  have hP_card : P.card = S.card * (S.card - 1) := orderedPairs_card S
  have hswap : ∑ p ∈ P, (R.filter (fun v => ¬ G.Adj p.1 v ∧ ¬ G.Adj p.2 v)).card =
      ∑ v ∈ R, (P.filter (fun p => ¬ G.Adj p.1 v ∧ ¬ G.Adj p.2 v)).card := by
    simp_rw [card_filter]; exact Finset.sum_comm
  have hle : ∑ v ∈ R, (P.filter (fun p => ¬ G.Adj p.1 v ∧ ¬ G.Adj p.2 v)).card ≤
      ∑ v ∈ R, (S.filter (fun s => ¬ G.Adj s v)).card *
        ((S.filter (fun s => ¬ G.Adj s v)).card - 1) := by
    refine Finset.sum_le_sum fun v _ => ?_
    let Mv := S.filter (fun s => ¬ G.Adj s v)
    have hsub : P.filter (fun p => ¬ G.Adj p.1 v ∧ ¬ G.Adj p.2 v) ⊆
        (Mv ×ˢ Mv).filter (fun p => p.1 ≠ p.2) := by
      intro p hp
      simp only [P, Mv, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.1.1, hp.2.1⟩, ⟨hp.1.1.2, hp.2.2⟩⟩, hp.1.2⟩
    exact (card_le_card hsub).trans (by rw [orderedPairs_card Mv])
  have hlt : ∑ p ∈ P, (R.filter (fun v => ¬ G.Adj p.1 v ∧ ¬ G.Adj p.2 v)).card < P.card := by
    omega
  have hex : ∃ p ∈ P, (R.filter (fun v => ¬ G.Adj p.1 v ∧ ¬ G.Adj p.2 v)).card = 0 := by
    by_contra hall; push Not at hall
    have hge : P.card ≤ ∑ p ∈ P, (R.filter (fun v => ¬ G.Adj p.1 v ∧ ¬ G.Adj p.2 v)).card := by
      calc P.card = ∑ _p ∈ P, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ _ := Finset.sum_le_sum fun p hp => Nat.pos_of_ne_zero (hall p hp)
    omega
  obtain ⟨⟨s₁, s₂⟩, hpP, hp0⟩ := hex
  dsimp only at hp0
  simp only [P, mem_filter, mem_product] at hpP
  refine ⟨s₁, hpP.1.1, s₂, hpP.1.2, hpP.2, fun v hv => ?_⟩
  by_contra hnot; push Not at hnot
  have hmem : v ∈ R.filter (fun v => ¬ G.Adj s₁ v ∧ ¬ G.Adj s₂ v) := mem_filter.mpr ⟨hv, hnot⟩
  have hpos := card_pos.mpr ⟨v, hmem⟩
  omega

omit [Fintype V] [DecidableEq V] in
private lemma exists_single_dom_of_sum_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    (S R : Finset V)
    (hsum : ∑ v ∈ R, (S.filter (fun s => ¬ G.Adj s v)).card < S.card) :
    ∃ s ∈ S, ∀ v ∈ R, G.Adj s v := by
  classical
  have hswap : ∑ s ∈ S, (R.filter (fun v => ¬ G.Adj s v)).card =
      ∑ v ∈ R, (S.filter (fun s => ¬ G.Adj s v)).card := by
    simp_rw [card_filter]; exact Finset.sum_comm
  have hex : ∃ s ∈ S, (R.filter (fun v => ¬ G.Adj s v)).card = 0 := by
    by_contra hall; push Not at hall
    have hge : S.card ≤ ∑ s ∈ S, (R.filter (fun v => ¬ G.Adj s v)).card := by
      calc S.card = ∑ _s ∈ S, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ _ := Finset.sum_le_sum fun s hs => Nat.pos_of_ne_zero (hall s hs)
    omega
  obtain ⟨s, hsS, hs0⟩ := hex
  refine ⟨s, hsS, fun v hv => ?_⟩
  by_contra hna
  have hmem : v ∈ R.filter (fun v => ¬ G.Adj s v) := mem_filter.mpr ⟨hv, hna⟩
  have hpos := card_pos.mpr ⟨v, hmem⟩
  omega

omit [Fintype V] in
private lemma exists_card_eq_three_elts {A : Finset V} (hA : 3 ≤ A.card) :
    ∃ a b c : V, a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < A.card)
  obtain ⟨b, hb⟩ := card_pos.mp (by rw [card_erase_of_mem ha]; omega : 0 < (A.erase a).card)
  have hbA : b ∈ A := (mem_erase.mp hb).2
  have hba : b ≠ a := (mem_erase.mp hb).1
  obtain ⟨c, hc⟩ := card_pos.mp (by rw [card_erase_of_mem hb, card_erase_of_mem ha]; omega :
    0 < ((A.erase a).erase b).card)
  have hcb : c ≠ b := (mem_erase.mp hc).1
  have hca : c ≠ a := (mem_erase.mp (mem_erase.mp hc).2).1
  have hcA : c ∈ A := (mem_erase.mp (mem_erase.mp hc).2).2
  exact ⟨a, b, c, ha, hbA, hcA, hba.symm, hca.symm, hcb.symm⟩

omit [Fintype V] in
private lemma exists_card_eq_four_exact {A : Finset V} (hA : A.card = 4) :
    ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      A = {a, b, c, d} := by
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < A.card)
  have h3 : (A.erase a).card = 3 := by rw [card_erase_of_mem ha]; omega
  obtain ⟨b, c, d, hbc, hbd, hcd, heq⟩ := Finset.card_eq_three.mp h3
  have hna : a ∉ A.erase a := notMem_erase a A
  rw [heq] at hna
  have hab : a ≠ b := fun h => hna (by simp [h])
  have hac : a ≠ c := fun h => hna (by simp [h])
  have had : a ≠ d := fun h => hna (by simp [h])
  refine ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ?_⟩
  rw [← insert_erase ha, heq]

/-! ### Case 1: `k = 1` (`S.card = 1`) -/

private lemma k1_nonOre6_traceable (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) (huz : u ≠ z)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v) (hdz : G.degree z < 5)
    (Ca Cb : Finset V) (hza : z ∉ Ca) (hzb : z ∉ Cb) (hua : u ∉ Ca) (hub : u ∉ Cb)
    (hdj : Disjoint Ca Cb) (hp : ∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb)
    (hcs : Ca.card + Cb.card + 2 = Fintype.card V)
    (hnab : ∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b)
    (hCa6 : Ca.card = 6) (hCb5 : Cb.card = 5)
    (hCa_min : ∀ v ∈ Ca, 3 ≤ (G.neighborFinset v ∩ Ca).card)
    (hCb_min : ∀ v ∈ Cb, 3 ≤ (G.neighborFinset v ∩ Cb).card)
    (x y : V) (hxC : x ∈ Ca) (hyC : y ∈ Ca) (hxy : x ≠ y)
    (hzx : G.Adj z x) (hux : G.Adj u x) (hzy : G.Adj z y) (huy : G.Adj u y) :
    IsTraceable G := by
  classical
  -- Step 1: `Cb` (size 5, min internal deg ≥ 3) is Ore-HC, and `u` has a neighbor in `Cb`.
  have hHCb : ∀ a ∈ Cb, ∀ b ∈ Cb, a ≠ b →
      ∃ P : PathVec G (Cb.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Cb := by
    intro a ha b hb hab
    refine hamPath_in_finset_of_ore G Cb (by omega) ?_ ha hb hab
    intro v hv w hw _ _
    have := hCb_min v hv; have := hCb_min w hw; omega
  have hUb_ne : (G.neighborFinset u ∩ Cb).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hCb_sub_Nz : Cb ⊆ G.neighborFinset z := fun w hw => by
      by_contra hnz
      have hsub : G.neighborFinset w ⊆ Cb.erase w := fun t ht => by
        have hadj := (G.mem_neighborFinset w t).mp ht
        by_cases htz : t = z
        · exact False.elim (hnz ((G.mem_neighborFinset z w).mpr (htz ▸ hadj).symm))
        · by_cases htu : t = u
          · have hmem : w ∈ G.neighborFinset u ∩ Cb :=
              mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr (htu ▸ hadj).symm, hw⟩
            rw [hempty] at hmem; exact False.elim (notMem_empty w hmem)
          · rcases hp t htz htu with hta | htb
            · exact absurd hadj.symm (hnab t hta w hw)
            · exact mem_erase.mpr ⟨hadj.ne.symm, htb⟩
      have h1 := card_le_card hsub; rw [card_erase_of_mem hw] at h1
      have hdeg := hrest w (fun h => hzb (h ▸ hw)); rw [← G.card_neighborFinset_eq_degree] at hdeg
      omega
    have hle := card_le_card hCb_sub_Nz
    rw [G.card_neighborFinset_eq_degree] at hle; omega
  -- Helper: splice any Ham path `Pa : PathVec G 5` of `Ca` with `z ~ Pa.f 0` and `u ~ Pa.f 5`.
  have hsplice : ∀ (Pa : PathVec G 5), (∀ i, Pa.f i ∈ Ca) →
      G.Adj z (Pa.f 0) → G.Adj u (Pa.f (Fin.last 5)) → IsTraceable G := by
    intro Pa hPaC hza0 hua5
    obtain ⟨ub, hub'⟩ := hUb_ne
    have hubC : ub ∈ Cb := (mem_inter.mp hub').2
    have hadj_ub : G.Adj u ub := (G.mem_neighborFinset u ub).mp (mem_inter.mp hub').1
    obtain ⟨bb, hbb⟩ := card_pos.mp (by rw [card_erase_of_mem hubC]; omega : 0 < (Cb.erase ub).card)
    obtain ⟨Pb, hPb0, _, hPbC⟩ := hHCb ub hubC bb (mem_erase.mp hbb).2 (mem_erase.mp hbb).1.symm
    let Qa := Pa.consHead z (fun i h => hza (h ▸ hPaC i)) hza0
    let Qb := Pb.consHead u (fun i h => hub (h ▸ hPbC i)) (hPb0 ▸ hadj_ub)
    have hQal : Qa.f (Fin.last _) = Pa.f (Fin.last 5) := by
      dsimp only [Qa, PathVec.consHead]
      have hnz : ¬ ((Fin.last (5 + 1)).1 = 0) := by simp
      simp only [hnz, ↓reduceDIte]
      rfl
    have hQb0 : Qb.f 0 = u := by simp [Qb, PathVec.consHead]
    have hQdisj : ∀ i j, Qa.f i ≠ Qb.f j := by
      intro i j; dsimp only [Qa, Qb, PathVec.consHead]
      split_ifs with h1 h2 h2
      · exact huz.symm
      · exact fun h => hzb (h ▸ hPbC _)
      · exact fun h => hua (h ▸ hPaC _)
      · exact fun h => (Finset.disjoint_left.mp hdj) (hPaC _) (h ▸ hPbC _)
    exact isTraceable_of_pathVec_card G (Qa.appendEdge Qb hQdisj (by rw [hQal, hQb0]; exact hua5.symm)) (by omega)
  -- Step 2: Obtain a 6-cycle `C` on `H = G.induce Ca` via Ore (`3 + 3 = 6`).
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
  -- Check if some consecutive pair `(prevIdx r, r)` on `C` connects `{z, u}`.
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
    rcases hr with ⟨hzr, hup⟩ | ⟨hur, hzp⟩
    · exact hsplice Pa (fun i => (R.f i).2) (hPa0 ▸ hzr) (hPa5 ▸ hup)
    · exact hsplice Pa.reverse (fun i => (R.f _).2)
        (by rw [PathVec.reverse_zero, hPa5]; exact hzp)
        (by rw [PathVec.reverse_last, hPa0]; exact hur)
  · -- No consecutive pair on `C` has one in `N(z)` and one in `N(u)`.
    push Not at hconsec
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
    obtain ⟨hA3, hixnA, hiynA⟩ := fin6_nbrs_card ix iy hixy hix_np hiy_np
    have hA_nozu : ∀ j ∈ A, ¬ G.Adj z (C.f j).1 ∧ ¬ G.Adj u (C.f j).1 := by
      intro j hj
      have hprev_next : ∀ a : Fin 6, prevIdx (nextIdx a) = a := by
        intro a; revert a; decide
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
    obtain ⟨j1, j2, j3, hj1A, hj2A, hj3A, h12, h13, h23⟩ := exists_card_eq_three_elts hA3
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
    obtain ⟨Pa, hPa0, hPa5, hPaL⟩ := pathVec_of_list G L (by simp [L]) hLnodup hLchain
    have hPaC : ∀ i, Pa.f i ∈ Ca := fun i => by
      have hm := hPaL i
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h <;> (rw [h]; assumption)
    exact hsplice Pa hPaC (by simpa [L] using hPa0 ▸ hzx) (by simpa [L] using hPa5 ▸ huy)

private lemma delZ_smallDelta_k1_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ : ℕ}
    (hΔ1 : 1 ≤ Δ) (hΔ3 : Δ ≤ 3) (hn : Fintype.card V = 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 1)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    IsTraceable G := by
  classical
  obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hScard
  have huz : u ≠ z := fun h => hzS (h ▸ mem_singleton_self u)
  let C0 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ ({u} : Finset V), f ⟨w, h⟩ = 0)
  let C1 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ ({u} : Finset V), f ⟨w, h⟩ = 1)
  have hz0 : z ∉ C0 := fun h => by simp only [C0, mem_filter] at h; exact h.2.choose.1 rfl
  have hz1 : z ∉ C1 := fun h => by simp only [C1, mem_filter] at h; exact h.2.choose.1 rfl
  have hu0 : u ∉ C0 := fun h => by simp only [C0, mem_filter] at h; exact h.2.choose.2 (mem_singleton_self u)
  have hu1 : u ∉ C1 := fun h => by simp only [C1, mem_filter] at h; exact h.2.choose.2 (mem_singleton_self u)
  have hdisj : Disjoint C0 C1 := by
    rw [Finset.disjoint_left]; intro w h0 h1
    simp only [C0, C1, mem_filter, mem_univ, true_and] at h0 h1
    exact absurd (h0.choose_spec.symm.trans h1.choose_spec) (by decide)
  have hpart : ∀ v : V, v ≠ z → v ≠ u → v ∈ C0 ∨ v ∈ C1 := by
    intro v hvz hvu
    have hvn : v ∉ ({u} : Finset V) := fun h => hvu (mem_singleton.mp h)
    have := (f ⟨v, hvz, hvn⟩).isLt
    rcases (show (f ⟨v, hvz, hvn⟩).1 = 0 ∨ (f ⟨v, hvz, hvn⟩).1 = 1 by omega) with h0 | h1
    · exact Or.inl (mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvn⟩, Fin.ext h0⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvn⟩, Fin.ext h1⟩)
  have hno01 : ∀ a ∈ C0, ∀ b ∈ C1, ¬ G.Adj a b := by
    intro a ha b hb hadj
    simp only [C0, C1, mem_filter, mem_univ, true_and] at ha hb
    obtain ⟨ha', e0⟩ := ha; obtain ⟨hb', e1⟩ := hb
    exact absurd (e0.symm.trans ((hno ⟨a, ha'⟩ ⟨b, hb'⟩ hadj).trans e1)) (by decide)
  have hcard_sum : C0.card + C1.card + 2 = Fintype.card V := by
    have hun : insert z (insert u (C0 ∪ C1)) = Finset.univ := by
      ext v; simp only [mem_insert, mem_union, mem_univ, iff_true]
      by_cases hvz : v = z
      · exact Or.inl hvz
      · by_cases hvu : v = u
        · exact Or.inr (Or.inl hvu)
        · exact Or.inr (Or.inr (hpart v hvz hvu))
    have h := congrArg Finset.card hun
    rw [card_insert_of_notMem (by simp [huz.symm, hz0, hz1]),
        card_insert_of_notMem (by simp [hu0, hu1]),
        card_union_of_disjoint hdisj, card_univ] at h
    omega
  have hC0_min : ∀ v ∈ C0, 3 ≤ (G.neighborFinset v ∩ C0).card := by
    intro v hv
    have hsub : G.neighborFinset v ⊆ insert z (insert u (G.neighborFinset v ∩ C0)) := fun y hy => by
      have hadj : G.Adj v y := (G.mem_neighborFinset v y).mp hy
      by_cases hyz : y = z
      · rw [hyz]; exact mem_insert_self z _
      · by_cases hyu : y = u
        · exact mem_insert_of_mem (by rw [hyu]; exact mem_insert_self u _)
        · rcases hpart y hyz hyu with hy0 | hy1
          · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hy, hy0⟩))
          · exact absurd hadj (hno01 v hv y hy1)
    have h1 := card_le_card hsub
    have h2 := card_insert_le (a := z) (s := insert u (G.neighborFinset v ∩ C0))
    have h3 := card_insert_le (a := u) (s := G.neighborFinset v ∩ C0)
    have hdeg := hrest v (fun h => hz0 (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hC1_min : ∀ v ∈ C1, 3 ≤ (G.neighborFinset v ∩ C1).card := by
    intro v hv
    have hsub : G.neighborFinset v ⊆ insert z (insert u (G.neighborFinset v ∩ C1)) := fun y hy => by
      have hadj : G.Adj v y := (G.mem_neighborFinset v y).mp hy
      by_cases hyz : y = z
      · rw [hyz]; exact mem_insert_self z _
      · by_cases hyu : y = u
        · exact mem_insert_of_mem (by rw [hyu]; exact mem_insert_self u _)
        · rcases hpart y hyz hyu with hy0 | hy1
          · exact absurd hadj.symm (hno01 y hy0 v hv)
          · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hy, hy1⟩))
    have h1 := card_le_card hsub
    have h2 := card_insert_le (a := z) (s := insert u (G.neighborFinset v ∩ C1))
    have h3 := card_insert_le (a := u) (s := G.neighborFinset v ∩ C1)
    have hdeg := hrest v (fun h => hz1 (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hC0_ge : 4 ≤ C0.card := by
    obtain ⟨w, hw⟩ := hf 0
    have hwC0 : w.1 ∈ C0 := mem_filter.mpr ⟨mem_univ w.1, w.2, hw⟩
    have hsub : G.neighborFinset w.1 ∩ C0 ⊆ C0.erase w.1 := fun y hy =>
      mem_erase.mpr ⟨((G.mem_neighborFinset w.1 y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
    have h1 := card_le_card hsub; rw [card_erase_of_mem hwC0] at h1
    have := hC0_min w.1 hwC0; omega
  have hC1_ge : 4 ≤ C1.card := by
    obtain ⟨w, hw⟩ := hf 1
    have hwC1 : w.1 ∈ C1 := mem_filter.mpr ⟨mem_univ w.1, w.2, hw⟩
    have hsub : G.neighborFinset w.1 ∩ C1 ⊆ C1.erase w.1 := fun y hy =>
      mem_erase.mpr ⟨((G.mem_neighborFinset w.1 y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
    have h1 := card_le_card hsub; rw [card_erase_of_mem hwC1] at h1
    have := hC1_min w.1 hwC1; omega
  -- Helper: either `Ca` is Ore-HC, or `IsTraceable G` directly!
  have hHC_or_tr : ∀ (Ca Cb : Finset V),
      z ∉ Ca → z ∉ Cb → u ∉ Ca → u ∉ Cb → Disjoint Ca Cb →
      (∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb) →
      Ca.card + Cb.card + 2 = Fintype.card V →
      (∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b) →
      4 ≤ Ca.card → 4 ≤ Cb.card →
      (∀ v ∈ Ca, 3 ≤ (G.neighborFinset v ∩ Ca).card) →
      (∀ v ∈ Cb, 3 ≤ (G.neighborFinset v ∩ Cb).card) →
      IsTraceable G ∨ (∀ a ∈ Ca, ∀ b ∈ Ca, a ≠ b →
        ∃ P : PathVec G (Ca.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Ca) := by
    intro Ca Cb hza hzb hua hub hdj hp hcs hnab hCa_ge hCb_ge hCa_min hCb_min
    by_cases hore : ∀ x ∈ Ca, ∀ y ∈ Ca, x ≠ y → ¬ G.Adj x y →
        Ca.card + 1 ≤ (G.neighborFinset x ∩ Ca).card + (G.neighborFinset y ∩ Ca).card
    · exact Or.inr (fun a ha b hb hab => hamPath_in_finset_of_ore G Ca (by omega) hore ha hb hab)
    · left
      push Not at hore
      obtain ⟨x, hxC, y, hyC, hxy, _, hsum_lt⟩ := hore
      have hx3 : (G.neighborFinset x ∩ Ca).card ≥ 3 := hCa_min x hxC
      have hy3 : (G.neighborFinset y ∩ Ca).card ≥ 3 := hCa_min y hyC
      have hCa_ge6 : 6 ≤ Ca.card := by omega
      -- If `Cb.card = 4`, then `Cb ⊆ N(z) ⇒ N(z) = Cb`, forcing internal deg ≥ 4 in `Ca` (contradicting `hsum_lt`).
      have hCb_ne4 : Cb.card ≠ 4 := by
        intro hCb4
        have hCb_sub_Nz : Cb ⊆ G.neighborFinset z := fun w hw => by
          by_contra hnz
          have hsub : G.neighborFinset w ⊆ insert u (Cb.erase w) := fun t ht => by
            have hadj := (G.mem_neighborFinset w t).mp ht
            by_cases htz : t = z
            · exact False.elim (hnz ((G.mem_neighborFinset z w).mpr (htz ▸ hadj).symm))
            · by_cases htu : t = u
              · rw [htu]; exact mem_insert_self u _
              · rcases hp t htz htu with hta | htb
                · exact absurd hadj.symm (hnab t hta w hw)
                · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, htb⟩)
          have h1 := (card_le_card hsub).trans (card_insert_le u (Cb.erase w))
          rw [card_erase_of_mem hw] at h1
          have hdeg := hrest w (fun h => hzb (h ▸ hw)); rw [← G.card_neighborFinset_eq_degree] at hdeg
          omega
        have hNz_eq : G.neighborFinset z = Cb :=
          (Finset.eq_of_subset_of_card_le hCb_sub_Nz (by rw [G.card_neighborFinset_eq_degree]; omega)).symm
        have hCa_min4 : ∀ v ∈ Ca, 4 ≤ (G.neighborFinset v ∩ Ca).card := fun v hv => by
          have hsub : G.neighborFinset v ⊆ insert u (G.neighborFinset v ∩ Ca) := fun t ht => by
            have hadj := (G.mem_neighborFinset v t).mp ht
            by_cases htz : t = z
            · have hvNz : v ∈ G.neighborFinset z := (G.mem_neighborFinset z v).mpr (htz ▸ hadj).symm
              rw [hNz_eq] at hvNz; exact absurd hvNz (Finset.disjoint_left.mp hdj hv)
            · by_cases htu : t = u
              · rw [htu]; exact mem_insert_self u _
              · rcases hp t htz htu with hta | htb
                · exact mem_insert_of_mem (mem_inter.mpr ⟨ht, hta⟩)
                · exact absurd hadj (hnab v hv t htb)
          have h1 := (card_le_card hsub).trans (card_insert_le u (G.neighborFinset v ∩ Ca))
          have hdeg := hrest v (fun h => hza (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg
          omega
        have := hCa_min4 x hxC; have := hCa_min4 y hyC; omega
      have hCa6 : Ca.card = 6 := by omega
      have hCb5 : Cb.card = 5 := by omega
      -- Now `(G.neighborFinset x ∩ Ca).card = 3` and `(G.neighborFinset y ∩ Ca).card = 3`,
      -- forcing both `x` and `y` adjacent to both `z` and `u`.
      have hboth_zu : ∀ v ∈ Ca, (G.neighborFinset v ∩ Ca).card = 3 → G.Adj z v ∧ G.Adj u v := by
        intro v hv h3
        constructor
        · by_contra hnz
          have hsub : G.neighborFinset v ⊆ insert u (G.neighborFinset v ∩ Ca) := fun t ht => by
            have hadj := (G.mem_neighborFinset v t).mp ht
            by_cases htz : t = z
            · exact False.elim (hnz (htz ▸ hadj).symm)
            · by_cases htu : t = u
              · rw [htu]; exact mem_insert_self u _
              · rcases hp t htz htu with hta | htb
                · exact mem_insert_of_mem (mem_inter.mpr ⟨ht, hta⟩)
                · exact absurd hadj (hnab v hv t htb)
          have h1 := (card_le_card hsub).trans (card_insert_le u (G.neighborFinset v ∩ Ca))
          have hdeg := hrest v (fun h => hza (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg
          omega
        · by_contra hnu
          have hsub : G.neighborFinset v ⊆ insert z (G.neighborFinset v ∩ Ca) := fun t ht => by
            have hadj := (G.mem_neighborFinset v t).mp ht
            by_cases htz : t = z
            · rw [htz]; exact mem_insert_self z _
            · by_cases htu : t = u
              · exact False.elim (hnu (htu ▸ hadj).symm)
              · rcases hp t htz htu with hta | htb
                · exact mem_insert_of_mem (mem_inter.mpr ⟨ht, hta⟩)
                · exact absurd hadj (hnab v hv t htb)
          have h1 := (card_le_card hsub).trans (card_insert_le z (G.neighborFinset v ∩ Ca))
          have hdeg := hrest v (fun h => hza (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg
          omega
      obtain ⟨hzx, hux⟩ := hboth_zu x hxC (by omega)
      obtain ⟨hzy, huy⟩ := hboth_zu y hyC (by omega)
      exact k1_nonOre6_traceable G z u huz hrest hdz Ca Cb hza hzb hua hub hdj hp hcs hnab
        hCa6 hCb5 hCa_min hCb_min x y hxC hyC hxy hzx hux hzy huy
  rcases hHC_or_tr C0 C1 hz0 hz1 hu0 hu1 hdisj hpart hcard_sum hno01 hC0_ge hC1_ge hC0_min hC1_min with htr | hHC0
  · exact htr
  rcases hHC_or_tr C1 C0 hz1 hz0 hu1 hu0 hdisj.symm (fun v hvz hvu => (hpart v hvz hvu).symm)
      (by omega) (fun a ha b hb h => hno01 b hb a ha h.symm) hC1_ge hC0_ge hC1_min hC0_min with htr | hHC1
  · exact htr
  -- Both `C0` and `C1` are Hamiltonian-connected!
  let U0 := G.neighborFinset u ∩ C0
  let U1 := G.neighborFinset u ∩ C1
  have hu_sum : 4 ≤ U0.card + U1.card := by
    have hsub : G.neighborFinset u ⊆ insert z (U0 ∪ U1) := fun y hy => by
      have hadj : G.Adj u y := (G.mem_neighborFinset u y).mp hy
      by_cases hyz : y = z
      · rw [hyz]; exact mem_insert_self z _
      · have hyu : y ≠ u := hadj.ne.symm
        rcases hpart y hyz hyu with hy0 | hy1
        · exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨hy, hy0⟩))
        · exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨hy, hy1⟩))
    have h1 := card_le_card hsub; have h2 := card_insert_le (a := z) (s := U0 ∪ U1); have h3 := card_union_le U0 U1
    have hdeg := hrest u huz; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hU0c : U0.card = (G.neighborFinset u ∩ C0).card := rfl
  have hU1c : U1.card = (G.neighborFinset u ∩ C1).card := rfl
  by_cases hU0_e : U0 = ∅
  · exact k1_traceable_of_u_empty G hConn z u huz C0 C1 (by omega) (by omega) hdisj hz0 hz1 hu0 hu1
      hcard_sum hno01 hHC0 hHC1 hU0_e (by rw [hU0_e, card_empty] at hu_sum; omega)
  · by_cases hU1_e : U1 = ∅
    · exact k1_traceable_of_u_empty G hConn z u huz C1 C0 (by omega) (by omega) hdisj.symm hz1 hz0 hu1 hu0
        (by omega) (fun a ha b hb h => hno01 b hb a ha h.symm) hHC1 hHC0 hU1_e
        (by rw [hU1_e, card_empty] at hu_sum; omega)
    · have hU0_ne : U0.Nonempty := nonempty_iff_ne_empty.mpr hU0_e
      have hU1_ne : U1.Nonempty := nonempty_iff_ne_empty.mpr hU1_e
      have hglue_diff : ∀ (Ca Cb : Finset V), 3 ≤ Ca.card → 3 ≤ Cb.card → Disjoint Ca Cb →
          z ∉ Ca → z ∉ Cb → u ∉ Ca → u ∉ Cb → Ca.card + Cb.card + 2 = Fintype.card V →
          (∀ a ∈ Ca, ∀ b ∈ Ca, a ≠ b →
            ∃ P : PathVec G (Ca.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Ca) →
          (∀ a ∈ Cb, ∀ b ∈ Cb, a ≠ b →
            ∃ P : PathVec G (Cb.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Cb) →
          (G.neighborFinset u ∩ Cb).Nonempty →
          (∃ za ∈ Ca, ∃ ua ∈ Ca, za ≠ ua ∧ G.Adj z za ∧ G.Adj u ua) → IsTraceable G := by
        intro Ca Cb hCa3 hCb3 hdj hza hzb hua hub hcs hHCa hHCb hUb ⟨za, hzaC, ua, huaC, hne, hadj_z, hadj_u⟩
        obtain ⟨ub, hub'⟩ := hUb
        have hubC : ub ∈ Cb := (mem_inter.mp hub').2
        have hadj_ub : G.Adj u ub := (G.mem_neighborFinset u ub).mp (mem_inter.mp hub').1
        obtain ⟨bb, hbb⟩ := card_pos.mp (by rw [card_erase_of_mem hubC]; omega : 0 < (Cb.erase ub).card)
        obtain ⟨Pa, hPa0, hPal, hPaC⟩ := hHCa za hzaC ua huaC hne
        obtain ⟨Pb, hPb0, _, hPbC⟩ := hHCb ub hubC bb (mem_erase.mp hbb).2 (mem_erase.mp hbb).1.symm
        let Qa := Pa.consHead z (fun i h => hza (h ▸ hPaC i)) (hPa0 ▸ hadj_z)
        let Qb := Pb.consHead u (fun i h => hub (h ▸ hPbC i)) (hPb0 ▸ hadj_ub)
        have hQal : Qa.f (Fin.last _) = ua := by
          dsimp only [Qa, PathVec.consHead]
          have hnz : ¬ ((Fin.last (Ca.card - 1 + 1)).1 = 0) := by simp
          simp only [hnz, ↓reduceDIte]
          convert hPal using 2; exact Fin.ext (by simp)
        have hQb0 : Qb.f 0 = u := by simp [Qb, PathVec.consHead]
        have hQdisj : ∀ i j, Qa.f i ≠ Qb.f j := by
          intro i j; dsimp only [Qa, Qb, PathVec.consHead]
          split_ifs with h1 h2 h2
          · exact huz.symm
          · exact fun h => hzb (h ▸ hPbC _)
          · exact fun h => hua (h ▸ hPaC _)
          · exact fun h => (Finset.disjoint_left.mp hdj) (hPaC _) (h ▸ hPbC _)
        exact isTraceable_of_pathVec_card G (Qa.appendEdge Qb hQdisj (by rw [hQal, hQb0]; exact hadj_u.symm)) (by omega)
      have hglue_zu : ∀ (Ca Cb : Finset V), 3 ≤ Ca.card → 3 ≤ Cb.card → Disjoint Ca Cb →
          z ∉ Ca → z ∉ Cb → u ∉ Ca → u ∉ Cb → Ca.card + Cb.card + 2 = Fintype.card V →
          (∀ a ∈ Ca, ∀ b ∈ Ca, a ≠ b →
            ∃ P : PathVec G (Ca.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Ca) →
          (∀ a ∈ Cb, ∀ b ∈ Cb, a ≠ b →
            ∃ P : PathVec G (Cb.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Cb) →
          (G.neighborFinset u ∩ Cb).Nonempty →
          (∃ za ∈ Ca, G.Adj z za) → G.Adj z u → IsTraceable G := by
        intro Ca Cb hCa3 hCb3 hdj hza hzb hua hub hcs hHCa hHCb hUb ⟨za, hzaC, hadj_z⟩ hadj_zu
        obtain ⟨aa, haa⟩ := card_pos.mp (by rw [card_erase_of_mem hzaC]; omega : 0 < (Ca.erase za).card)
        obtain ⟨ub, hub'⟩ := hUb
        have hubC : ub ∈ Cb := (mem_inter.mp hub').2
        have hadj_ub : G.Adj u ub := (G.mem_neighborFinset u ub).mp (mem_inter.mp hub').1
        obtain ⟨bb, hbb⟩ := card_pos.mp (by rw [card_erase_of_mem hubC]; omega : 0 < (Cb.erase ub).card)
        obtain ⟨Pa, _, hPal, hPaC⟩ := hHCa aa (mem_erase.mp haa).2 za hzaC (mem_erase.mp haa).1
        obtain ⟨Pb, hPb0, _, hPbC⟩ := hHCb ub hubC bb (mem_erase.mp hbb).2 (mem_erase.mp hbb).1.symm
        let Qa := Pa.snocTail z (fun i h => hza (h ▸ hPaC i)) (hPal ▸ hadj_z.symm)
        let Qb := Pb.consHead u (fun i h => hub (h ▸ hPbC i)) (hPb0 ▸ hadj_ub)
        have hQal : Qa.f (Fin.last _) = z := by simp [Qa, PathVec.snocTail]
        have hQb0 : Qb.f 0 = u := by simp [Qb, PathVec.consHead]
        have hQdisj : ∀ i j, Qa.f i ≠ Qb.f j := by
          intro i j; dsimp only [Qa, Qb, PathVec.snocTail, PathVec.consHead]
          split_ifs with h1 h2 h2
          · exact fun h => hua (h ▸ hPaC _)
          · exact fun h => (Finset.disjoint_left.mp hdj) (hPaC _) (h ▸ hPbC _)
          · exact huz.symm
          · exact fun h => hzb (h ▸ hPbC _)
        exact isTraceable_of_pathVec_card G (Qa.appendEdge Qb hQdisj (by rw [hQal, hQb0]; exact hadj_zu)) (by omega)
      -- Single-cut absurdity: `N(z) = {za}` and `N(u) ∩ Ca = {za}` forces `|Ca| = 6, |Cb| = 5, Δ = 3`,
      -- and `D = {za, u}` is a CDS of size 2 (`Ls G ≥ 11`).
      have hsingle_absurd : ∀ (Ca Cb : Finset V) (za : V),
          z ∉ Ca → z ∉ Cb → u ∉ Ca → u ∉ Cb → Disjoint Ca Cb →
          (∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb) →
          Ca.card + Cb.card = 8 + Δ →
          (∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b) →
          4 ≤ Ca.card → 4 ≤ Cb.card →
          za ∈ Ca → G.Adj z za → G.Adj u za →
          (∀ w ∈ Ca, G.Adj z w → w = za) →
          (∀ w ∈ Ca, G.Adj u w → w = za) →
          (∀ w ∈ Cb, ¬ G.Adj z w) → ¬ G.Adj z u → False := by
        intro Ca Cb za hza hzb hua hub hdj hp hcs hnab hCa4 hCb4 hzaC hzza huza hZa hUa hZb hnzu
        have hCa_ge6 : 6 ≤ Ca.card := by
          obtain ⟨w, hw⟩ := card_pos.mp (by rw [card_erase_of_mem hzaC]; omega : 0 < (Ca.erase za).card)
          have hwC : w ∈ Ca := (mem_erase.mp hw).2; have hwne : w ≠ za := (mem_erase.mp hw).1
          have hNw : G.neighborFinset w ⊆ Ca.erase w := fun y hy => by
            have hadj := (G.mem_neighborFinset w y).mp hy
            by_cases hyz : y = z
            · exact absurd (hZa w hwC (hyz ▸ hadj).symm) hwne
            · by_cases hyu : y = u
              · exact absurd (hUa w hwC (hyu ▸ hadj).symm) hwne
              · rcases hp y hyz hyu with hya | hyb
                · exact mem_erase.mpr ⟨hadj.ne.symm, hya⟩
                · exact absurd hadj (hnab w hwC y hyb)
          have h1 := card_le_card hNw; rw [card_erase_of_mem hwC] at h1
          have hdeg := hrest w (fun h => hza (h ▸ hwC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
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
        have hCa6 : Ca.card = 6 := by omega
        have hCb5 : Cb.card = 5 := by omega
        have hΔ3' : Δ = 3 := by omega
        let D : Finset V := insert u ({za} : Finset V)
        have hD_card : D.card ≤ 2 := by
          have := card_insert_le u ({za} : Finset V); rw [card_singleton] at this; exact this
        have hD_conn : IsConnectedSet G D :=
          isConnectedSet_insert_of_adj G (isConnectedSet_singleton G za) (mem_singleton_self za) huza
        have hD_dom : IsDomSet G D := by
          intro v
          by_cases hvz : v = z
          · exact ⟨za, by simp [D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z za).mpr hzza)⟩
          · by_cases hvu : v = u
            · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u _⟩
            · rcases hp v hvz hvu with hva | hvb
              · by_cases hvza : v = za
                · exact ⟨za, by simp [D], by rw [hvza]; exact mem_insert_self za _⟩
                · have hNw : G.neighborFinset v ⊆ Ca.erase v := fun y hy => by
                    have hadj := (G.mem_neighborFinset v y).mp hy
                    by_cases hyz : y = z
                    · exact absurd (hZa v hva (hyz ▸ hadj).symm) hvza
                    · by_cases hyu : y = u
                      · exact absurd (hUa v hva (hyu ▸ hadj).symm) hvza
                      · rcases hp y hyz hyu with hya | hyb
                        · exact mem_erase.mpr ⟨hadj.ne.symm, hya⟩
                        · exact absurd hadj (hnab v hva y hyb)
                  have hdeg := hrest v (fun h => hza (h ▸ hva)); rw [← G.card_neighborFinset_eq_degree] at hdeg
                  have heq := Finset.eq_of_subset_of_card_le hNw (by rw [card_erase_of_mem hva]; omega)
                  have hzaN : za ∈ G.neighborFinset v := by rw [heq]; exact mem_erase.mpr ⟨Ne.symm hvza, hzaC⟩
                  exact ⟨za, by simp [D], mem_insert_of_mem hzaN⟩
              · have hvu_adj : G.Adj u v := by
                  by_contra hnu
                  have hNw : G.neighborFinset v ⊆ Cb.erase v := fun y hy => by
                    have hadj := (G.mem_neighborFinset v y).mp hy
                    by_cases hyz : y = z
                    · exact absurd (hyz ▸ hadj).symm (hZb v hvb)
                    · by_cases hyu : y = u
                      · exact absurd (hyu ▸ hadj).symm hnu
                      · rcases hp y hyz hyu with hya | hyb
                        · exact absurd hadj.symm (hnab y hya v hvb)
                        · exact mem_erase.mpr ⟨hadj.ne.symm, hyb⟩
                  have h1 := card_le_card hNw; rw [card_erase_of_mem hvb] at h1
                  have hdeg := hrest v (fun h => hzb (h ▸ hvb)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
                exact ⟨u, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hvu_adj.symm)⟩
        have hls := ls_ge_of_cds G D hD_conn hD_dom
        have hle : (10 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
          exact_mod_cast (show 10 ≤ Fintype.card V - D.card by omega)
        linarith
      by_cases h0d : ∃ z0 ∈ C0, ∃ u0 ∈ C0, z0 ≠ u0 ∧ G.Adj z z0 ∧ G.Adj u u0
      · exact hglue_diff C0 C1 (by omega) (by omega) hdisj hz0 hz1 hu0 hu1 hcard_sum hHC0 hHC1 hU1_ne h0d
      · by_cases h1d : ∃ z1 ∈ C1, ∃ u1 ∈ C1, z1 ≠ u1 ∧ G.Adj z z1 ∧ G.Adj u u1
        · exact hglue_diff C1 C0 (by omega) (by omega) hdisj.symm hz1 hz0 hu1 hu0 (by omega) hHC1 hHC0 hU0_ne h1d
        · by_cases hzC0 : ∃ z0 ∈ C0, G.Adj z z0
          · by_cases hzu : G.Adj z u
            · exact hglue_zu C0 C1 (by omega) (by omega) hdisj hz0 hz1 hu0 hu1 hcard_sum hHC0 hHC1 hU1_ne hzC0 hzu
            · exfalso
              obtain ⟨z0, hz0C, hadj_zz0⟩ := hzC0
              push Not at h0d h1d
              have hU0_eq : ∀ w ∈ C0, G.Adj u w → w = z0 := fun w hw haw => by
                by_contra hne; exact h0d z0 hz0C w hw (Ne.symm hne) hadj_zz0 haw
              obtain ⟨u0, hu0'⟩ := hU0_ne
              have hu0_eq : u0 = z0 := hU0_eq u0 (mem_inter.mp hu0').2 ((G.mem_neighborFinset u u0).mp (mem_inter.mp hu0').1)
              have hadj_uz0 : G.Adj u z0 := hu0_eq ▸ (G.mem_neighborFinset u u0).mp (mem_inter.mp hu0').1
              have hZ0_eq : ∀ w ∈ C0, G.Adj z w → w = z0 := fun w hw haw => by
                by_contra hne; exact h0d w hw z0 hz0C hne haw hadj_uz0
              have hU0_card1 : U0.card = 1 := by
                have heq : U0 = {z0} := by
                  ext w; simp only [U0, mem_inter, G.mem_neighborFinset, mem_singleton]
                  exact ⟨fun ⟨haw, hw0⟩ => hU0_eq w hw0 haw, fun h => h ▸ ⟨hadj_uz0, hz0C⟩⟩
                rw [heq, card_singleton]
              have hU1_ge2 : 2 ≤ U1.card := by omega
              have hZ1_empty : ∀ w ∈ C1, ¬ G.Adj z w := fun w hw haw => by
                have hpos : 0 < (U1.erase w).card := by
                  by_cases hm : w ∈ U1
                  · rw [card_erase_of_mem hm]; omega
                  · rw [erase_eq_of_notMem hm]; omega
                obtain ⟨u1, hu1'⟩ := card_pos.mp hpos
                exact h1d w hw u1 (mem_inter.mp (mem_erase.mp hu1').2).2 (mem_erase.mp hu1').1.symm
                  haw ((G.mem_neighborFinset u u1).mp (mem_inter.mp (mem_erase.mp hu1').2).1)
              exact hsingle_absurd C0 C1 z0 hz0 hz1 hu0 hu1 hdisj hpart (by omega) hno01 hC0_ge hC1_ge
                hz0C hadj_zz0 hadj_uz0 hZ0_eq hU0_eq hZ1_empty hzu
          · by_cases hzC1 : ∃ z1 ∈ C1, G.Adj z z1
            · by_cases hzu : G.Adj z u
              · exact hglue_zu C1 C0 (by omega) (by omega) hdisj.symm hz1 hz0 hu1 hu0 (by omega) hHC1 hHC0 hU0_ne hzC1 hzu
              · exfalso
                obtain ⟨z1, hz1C, hadj_zz1⟩ := hzC1
                push Not at h0d h1d hzC0
                have hU1_eq : ∀ w ∈ C1, G.Adj u w → w = z1 := fun w hw haw => by
                  by_contra hne; exact h1d z1 hz1C w hw (Ne.symm hne) hadj_zz1 haw
                obtain ⟨u1, hu1'⟩ := hU1_ne
                have hu1_eq : u1 = z1 := hU1_eq u1 (mem_inter.mp hu1').2 ((G.mem_neighborFinset u u1).mp (mem_inter.mp hu1').1)
                have hadj_uz1 : G.Adj u z1 := hu1_eq ▸ (G.mem_neighborFinset u u1).mp (mem_inter.mp hu1').1
                have hZ1_eq : ∀ w ∈ C1, G.Adj z w → w = z1 := fun w hw haw => by
                  by_contra hne; exact h1d w hw z1 hz1C hne haw hadj_uz1
                exact hsingle_absurd C1 C0 z1 hz1 hz0 hu1 hu0 hdisj.symm
                  (fun v hvz hvu => (hpart v hvz hvu).symm) (by omega)
                  (fun a ha b hb h => hno01 b hb a ha h.symm) hC1_ge hC0_ge
                  hz1C hadj_zz1 hadj_uz1 hZ1_eq hU1_eq hzC0 hzu
            · -- `N(z) = {u}`: `5 ≤ |C0|, 5 ≤ |C1|`, forcing `(5, 5)` (`D = {u}`) or `(6, 5)` / `(5, 6)` (`D = {u, v0}`).
              exfalso
              push Not at hzC0 hzC1
              have hadj_zu : G.Adj z u := by
                obtain ⟨p⟩ := hConn z u
                cases p with
                | nil => exact absurd rfl huz.symm
                | cons hzw _ =>
                  rename_i w _
                  by_cases hwz : w = z
                  · exact absurd (hwz ▸ hzw) G.irrefl
                  · by_cases hwu : w = u
                    · exact hwu ▸ hzw
                    · rcases hpart w hwz hwu with hw0 | hw1
                      · exact absurd hzw (hzC0 w hw0)
                      · exact absurd hzw (hzC1 w hw1)
              have hC0_nbr : ∀ w ∈ C0, G.neighborFinset w ⊆ insert u (C0.erase w) := fun w hw y hy => by
                have hadj := (G.mem_neighborFinset w y).mp hy
                by_cases hyz : y = z
                · exact absurd (hyz ▸ hadj).symm (hzC0 w hw)
                · by_cases hyu : y = u
                  · rw [hyu]; exact mem_insert_self u _
                  · rcases hpart y hyz hyu with hy0 | hy1
                    · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, hy0⟩)
                    · exact absurd hadj (hno01 w hw y hy1)
              have hC1_nbr : ∀ w ∈ C1, G.neighborFinset w ⊆ insert u (C1.erase w) := fun w hw y hy => by
                have hadj := (G.mem_neighborFinset w y).mp hy
                by_cases hyz : y = z
                · exact absurd (hyz ▸ hadj).symm (hzC1 w hw)
                · by_cases hyu : y = u
                  · rw [hyu]; exact mem_insert_self u _
                  · rcases hpart y hyz hyu with hy0 | hy1
                    · exact absurd hadj.symm (hno01 y hy0 w hw)
                    · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, hy1⟩)
              have hC0_5 : 5 ≤ C0.card := by
                obtain ⟨w, hw⟩ := hU0_ne; have hwC := (mem_inter.mp hw).2
                have h1 := (card_le_card (hC0_nbr w hwC)).trans (card_insert_le u (C0.erase w))
                rw [card_erase_of_mem hwC] at h1
                have hdeg := hrest w (fun h => hz0 (h ▸ hwC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
              have hC1_5 : 5 ≤ C1.card := by
                obtain ⟨w, hw⟩ := hU1_ne; have hwC := (mem_inter.mp hw).2
                have h1 := (card_le_card (hC1_nbr w hwC)).trans (card_insert_le u (C1.erase w))
                rw [card_erase_of_mem hwC] at h1
                have hdeg := hrest w (fun h => hz1 (h ▸ hwC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
              have hside_dom : ∀ (C : Finset V), z ∉ C → u ∉ C →
                  (∀ w ∈ C, G.neighborFinset w ⊆ insert u (C.erase w)) →
                  (C.card = 5 → ∀ w ∈ C, G.Adj u w) := by
                intro C hzC _ hCn hC5 w hw
                by_contra hnu
                have hsub : G.neighborFinset w ⊆ C.erase w := fun y hy => by
                  have h1 := hCn w hw hy
                  rcases mem_insert.mp h1 with hyu | h2
                  · rw [hyu] at hy; exact absurd ((G.mem_neighborFinset w u).mp hy).symm hnu
                  · exact h2
                have h1 := card_le_card hsub; rw [card_erase_of_mem hw] at h1
                have hdeg := hrest w (fun h => hzC (h ▸ hw)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
              have hside6_dom : ∀ (C : Finset V) (v0 : V), z ∉ C → u ∉ C →
                  C.card = 6 → (∀ w ∈ C, G.neighborFinset w ⊆ insert u (C.erase w)) →
                  v0 ∈ C → G.Adj u v0 → ∀ w ∈ C, G.Adj u w ∨ w = v0 ∨ G.Adj w v0 := by
                intro C v0 hzC _ hC6 hCn hv0C _ w hw
                by_cases huw : G.Adj u w
                · exact Or.inl huw
                · by_cases hwv : w = v0
                  · exact Or.inr (Or.inl hwv)
                  · right; right
                    have hsub : G.neighborFinset w ⊆ C.erase w := fun y hy => by
                      have h1 := hCn w hw hy
                      rcases mem_insert.mp h1 with hyu | h2
                      · rw [hyu] at hy; exact absurd ((G.mem_neighborFinset w u).mp hy).symm huw
                      · exact h2
                    have hdeg := hrest w (fun h => hzC (h ▸ hw)); rw [← G.card_neighborFinset_eq_degree] at hdeg
                    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hw]; omega)
                    have hv0N : v0 ∈ G.neighborFinset w := by rw [heq]; exact mem_erase.mpr ⟨Ne.symm hwv, hv0C⟩
                    exact (G.mem_neighborFinset w v0).mp hv0N
              by_cases h55 : C0.card = 5 ∧ C1.card = 5
              · let D : Finset V := {u}
                have hD_conn : IsConnectedSet G D := isConnectedSet_singleton G u
                have hD_dom : IsDomSet G D := fun v => by
                  by_cases hvz : v = z
                  · exact ⟨u, mem_singleton_self u, by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z u).mpr hadj_zu)⟩
                  · by_cases hvu : v = u
                    · exact ⟨u, mem_singleton_self u, by rw [hvu]; exact mem_insert_self u _⟩
                    · rcases hpart v hvz hvu with hv0 | hv1
                      · exact ⟨u, mem_singleton_self u, mem_insert_of_mem ((G.mem_neighborFinset v u).mpr
                          (hside_dom C0 hz0 hu0 hC0_nbr h55.1 v hv0).symm)⟩
                      · exact ⟨u, mem_singleton_self u, mem_insert_of_mem ((G.mem_neighborFinset v u).mpr
                          (hside_dom C1 hz1 hu1 hC1_nbr h55.2 v hv1).symm)⟩
                have hls := ls_ge_of_cds G D hD_conn hD_dom
                have hle : (10 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
                  exact_mod_cast (show 10 ≤ Fintype.card V - D.card by rw [card_singleton]; omega)
                linarith
              · have hΔ3' : Δ = 3 := by omega
                have hcases : (C0.card = 6 ∧ C1.card = 5) ∨ (C0.card = 5 ∧ C1.card = 6) := by omega
                rcases hcases with ⟨hC06, hC15⟩ | ⟨hC05, hC16⟩
                · obtain ⟨v0, hv0⟩ := hU0_ne
                  have hv0C : v0 ∈ C0 := (mem_inter.mp hv0).2
                  have huv0 : G.Adj u v0 := (G.mem_neighborFinset u v0).mp (mem_inter.mp hv0).1
                  let D : Finset V := insert v0 ({u} : Finset V)
                  have hD_card : D.card ≤ 2 := by
                    have := card_insert_le v0 ({u} : Finset V); rw [card_singleton] at this; exact this
                  have hD_conn : IsConnectedSet G D :=
                    isConnectedSet_insert_of_adj G (isConnectedSet_singleton G u) (mem_singleton_self u) huv0.symm
                  have hD_dom : IsDomSet G D := fun v => by
                    by_cases hvz : v = z
                    · exact ⟨u, by simp [D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z u).mpr hadj_zu)⟩
                    · by_cases hvu : v = u
                      · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u _⟩
                      · rcases hpart v hvz hvu with hv0' | hv1'
                        · rcases hside6_dom C0 v0 hz0 hu0 hC06 hC0_nbr hv0C huv0 v hv0' with h1 | hvv0 | h3
                          · exact ⟨u, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v u).mpr h1.symm)⟩
                          · exact ⟨v0, by simp [D], by rw [hvv0]; exact mem_insert_self v0 _⟩
                          · exact ⟨v0, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v v0).mpr h3)⟩
                        · exact ⟨u, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v u).mpr
                            (hside_dom C1 hz1 hu1 hC1_nbr hC15 v hv1').symm)⟩
                  have hls := ls_ge_of_cds G D hD_conn hD_dom
                  have hle : (10 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
                    exact_mod_cast (show 10 ≤ Fintype.card V - D.card by omega)
                  linarith
                · obtain ⟨v1, hv1⟩ := hU1_ne
                  have hv1C : v1 ∈ C1 := (mem_inter.mp hv1).2
                  have huv1 : G.Adj u v1 := (G.mem_neighborFinset u v1).mp (mem_inter.mp hv1).1
                  let D : Finset V := insert v1 ({u} : Finset V)
                  have hD_card : D.card ≤ 2 := by
                    have := card_insert_le v1 ({u} : Finset V); rw [card_singleton] at this; exact this
                  have hD_conn : IsConnectedSet G D :=
                    isConnectedSet_insert_of_adj G (isConnectedSet_singleton G u) (mem_singleton_self u) huv1.symm
                  have hD_dom : IsDomSet G D := fun v => by
                    by_cases hvz : v = z
                    · exact ⟨u, by simp [D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z u).mpr hadj_zu)⟩
                    · by_cases hvu : v = u
                      · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u _⟩
                      · rcases hpart v hvz hvu with hv0' | hv1'
                        · exact ⟨u, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v u).mpr
                            (hside_dom C0 hz0 hu0 hC0_nbr hC05 v hv0').symm)⟩
                        · rcases hside6_dom C1 v1 hz1 hu1 hC16 hC1_nbr hv1C huv1 v hv1' with h1 | hvv1 | h3
                          · exact ⟨u, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v u).mpr h1.symm)⟩
                          · exact ⟨v1, by simp [D], by rw [hvv1]; exact mem_insert_self v1 _⟩
                          · exact ⟨v1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v v1).mpr h3)⟩
                  have hls := ls_ge_of_cds G D hD_conn hD_dom
                  have hle : (10 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
                    exact_mod_cast (show 10 ≤ Fintype.card V - D.card by omega)
                  linarith

/-! ### Case 2: `k ∈ {2, 3}` (`2 ≤ S.card ≤ 3`) — impossible via `G.degree z < 5` -/

private lemma delZ_smallDelta_k_mid_absurd_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) {Δ : ℕ} (hΔ3 : Δ ≤ 3) (hn : Fintype.card V = 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v) (hdz : G.degree z < 5)
    (S : Finset V) (hzS : z ∉ S) (hlo : 2 ≤ S.card) (hhi : S.card ≤ 3)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    False := by
  classical
  let k := S.card
  let m := 5 - k
  let fib : Fin (k + 1) → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (k + 1))) fib := by
    intro i _ j _ hij; change Disjoint (fib i) (fib j); rw [Finset.disjoint_left]
    intro w hw1 hw2; simp only [fib, mem_filter, mem_univ, true_and] at hw1 hw2
    exact hij (hw1.choose_spec.symm.trans hw2.choose_spec)
  have hfib_lb : ∀ i : Fin (k + 1), m ≤ (fib i).card := fun i => by
    obtain ⟨u, hu⟩ := hf i
    have hui : u.1 ∈ fib i := mem_filter.mpr ⟨mem_univ u.1, u.2, hu⟩
    have hsub : G.neighborFinset u.1 ⊆ (fib i).erase u.1 ∪ insert z S := fun x hx => by
      have hadj := (G.mem_neighborFinset u.1 x).mp hx
      by_cases hxz : x = z
      · rw [hxz]; exact mem_union_right _ (mem_insert_self z S)
      · by_cases hxS : x ∈ S
        · exact mem_union_right _ (mem_insert_of_mem hxS)
        · exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm,
            mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno u ⟨x, hxz, hxS⟩ hadj).symm.trans hu⟩⟩)
    have h1 := (card_le_card hsub).trans (card_union_le ((fib i).erase u.1) (insert z S))
    rw [card_erase_of_mem hui, card_insert_of_notMem hzS] at h1
    have hdeg := hrest u.1 u.2.1; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hkc : k = S.card := rfl; have hmc : m = 5 - k := rfl; omega
  have hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    simp only [mem_biUnion, mem_univ, true_and, fib, mem_filter] at hw1
    obtain ⟨_, ⟨hwz, hwS⟩, _⟩ := hw1
    rcases mem_insert.mp hw2 with hweq | hwS'
    · exact hwz hweq
    · exact hwS hwS'
  have hunion_eq : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
    ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hwz : w = z
    · exact Or.inr (Or.inl hwz)
    · by_cases hwS : w ∈ S
      · exact Or.inr (Or.inr hwS)
      · exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
  have hsum : ∑ i : Fin (k + 1), (fib i).card = 9 + Δ - k := by
    have h := congrArg Finset.card hunion_eq
    rw [card_union_of_disjoint hdisj_zS, card_biUnion hfib_disj, card_insert_of_notMem hzS, card_univ] at h
    have hkc : k = S.card := rfl; omega
  let small : Finset (Fin (k + 1)) := Finset.univ.filter (fun i => (fib i).card = m)
  have hsmall_sub_Nz : small.biUnion fib ⊆ G.neighborFinset z := fun w hw => by
    obtain ⟨i, hi, hwi⟩ := mem_biUnion.mp hw
    have hci : (fib i).card = m := (mem_filter.mp hi).2
    obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hwi).2
    by_contra hnz
    have hsub : G.neighborFinset w ⊆ (fib i).erase w ∪ S := fun x hx => by
      have hadj := (G.mem_neighborFinset w x).mp hx
      by_cases hxz : x = z
      · exact False.elim (hnz ((G.mem_neighborFinset z w).mpr (hxz ▸ hadj).symm))
      · by_cases hxS : x ∈ S
        · exact mem_union_right _ hxS
        · exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm,
            mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩⟩)
    have h1 := (card_le_card hsub).trans (card_union_le ((fib i).erase w) S)
    rw [card_erase_of_mem hwi] at h1
    have hdeg := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hkc : k = S.card := rfl; have hmc : m = 5 - k := rfl; omega
  have hsmall_mul : small.card * m ≤ 4 := by
    have h1 := card_le_card hsmall_sub_Nz
    rw [card_biUnion (hfib_disj.subset (subset_univ _)), G.card_neighborFinset_eq_degree] at h1
    have h2 : ∑ i ∈ small, (fib i).card = small.card * m := by
      calc ∑ i ∈ small, (fib i).card = ∑ _i ∈ small, m := Finset.sum_congr rfl fun i hi => (mem_filter.mp hi).2
        _ = small.card * m := by rw [sum_const, smul_eq_mul]
    omega
  have hsplit : ∑ i : Fin (k + 1), (fib i).card =
      (∑ i ∈ small, (fib i).card) + (∑ i ∈ Finset.univ \ small, (fib i).card) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (subset_univ _)]
  have h1 : ∑ i ∈ small, (fib i).card = small.card * m := by
    calc ∑ i ∈ small, (fib i).card = ∑ _i ∈ small, m := Finset.sum_congr rfl fun i hi => (mem_filter.mp hi).2
      _ = small.card * m := by rw [sum_const, smul_eq_mul]
  have h2 : (Finset.univ \ small).card * (m + 1) ≤ ∑ i ∈ Finset.univ \ small, (fib i).card := by
    calc (Finset.univ \ small).card * (m + 1) = ∑ _i ∈ Finset.univ \ small, (m + 1) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i hi => by
          have hne : (fib i).card ≠ m := fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i, h⟩)
          have := hfib_lb i; omega
  have hdiff : (Finset.univ \ small).card = k + 1 - small.card := by
    rw [Finset.card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have hle_sm : small.card ≤ k + 1 := by simpa using Finset.card_le_univ small
  have hkc : k = S.card := rfl
  have hmc : m = 5 - k := rfl
  rcases (show k = 2 ∨ k = 3 by omega) with hk2 | hk3
  · have hm3 : m = 3 := by omega
    rw [hm3] at hsmall_mul h1 h2
    have hsum' : ∑ i : Fin (k + 1), (fib i).card = 9 + Δ - 2 := by omega
    have hdiff' : (Finset.univ \ small).card = 3 - small.card := by omega
    have hle_sm' : small.card ≤ 3 := by omega
    omega
  · have hm2 : m = 2 := by omega
    rw [hm2] at hsmall_mul h1 h2
    have hsum' : ∑ i : Fin (k + 1), (fib i).card = 9 + Δ - 3 := by omega
    have hdiff' : (Finset.univ \ small).card = 4 - small.card := by omega
    have hle_sm' : small.card ≤ 4 := by omega
    omega

/-! ### Case 3: `k = 4` (`S.card = 4`, `5` fibers) -/

private lemma delZ_smallDelta_k4_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) {Δ : ℕ} (hΔ1 : 1 ≤ Δ) (hΔ3 : Δ ≤ 3) (hn : Fintype.card V = 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 5)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    IsTraceable G := by
  classical
  let fib : Fin 5 → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 5)) fib := by
    intro i _ j _ hij; change Disjoint (fib i) (fib j); rw [Finset.disjoint_left]
    intro w hw1 hw2; simp only [fib, mem_filter, mem_univ, true_and] at hw1 hw2
    exact hij (hw1.choose_spec.symm.trans hw2.choose_spec)
  have hfib_ne : ∀ i : Fin 5, 1 ≤ (fib i).card := fun i => by
    obtain ⟨u, hu⟩ := hf i; exact card_pos.mpr ⟨u.1, mem_filter.mpr ⟨mem_univ u.1, u.2, hu⟩⟩
  have hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    simp only [mem_biUnion, mem_univ, true_and, fib, mem_filter] at hw1
    obtain ⟨_, ⟨hwz, hwS⟩, _⟩ := hw1
    rcases mem_insert.mp hw2 with hweq | hwS'
    · exact hwz hweq
    · exact hwS hwS'
  have hunion_eq : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
    ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hwz : w = z
    · exact Or.inr (Or.inl hwz)
    · by_cases hwS : w ∈ S
      · exact Or.inr (Or.inr hwS)
      · exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
  have hsum_fib : ∑ i : Fin 5, (fib i).card = 5 + Δ := by
    have h := congrArg Finset.card hunion_eq
    rw [card_union_of_disjoint hdisj_zS, card_biUnion hfib_disj, card_insert_of_notMem hzS, card_univ] at h
    omega
  let I1 : Finset (Fin 5) := Finset.univ.filter (fun i => (fib i).card = 1)
  let I2 : Finset (Fin 5) := Finset.univ.filter (fun i => 2 ≤ (fib i).card)
  have hI_disj : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp only [I1, I2, mem_filter] at h1 h2; omega
  have hI_un : I1 ∪ I2 = Finset.univ := by
    ext i; simp only [mem_union, I1, I2, mem_filter, mem_univ, true_and, iff_true]
    have := hfib_ne i; omega
  have hI_part : I1.card + I2.card = 5 := by
    have := congrArg Finset.card hI_un
    rw [card_union_of_disjoint hI_disj, card_univ, Fintype.card_fin] at this; exact this
  let W1 : Finset V := I1.biUnion fib
  let R : Finset V := I2.biUnion fib
  have hW1_card : W1.card = I1.card := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _))]
    calc ∑ i ∈ I1, (fib i).card = ∑ _i ∈ I1, 1 := Finset.sum_congr rfl fun i hi => (mem_filter.mp hi).2
      _ = I1.card := by rw [sum_const, smul_eq_mul, mul_one]
  have hR_ge : 2 * I2.card ≤ R.card := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _))]
    calc 2 * I2.card = ∑ _i ∈ I2, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ i ∈ I2, (fib i).card := Finset.sum_le_sum fun i hi => (mem_filter.mp hi).2
  have hW1_R_sum : W1.card + R.card = 5 + Δ := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _)), card_biUnion (hfib_disj.subset (subset_univ _)),
        ← Finset.sum_union hI_disj, hI_un]; exact hsum_fib
  have hW1_R_disj : Disjoint W1 R := by
    rw [Finset.disjoint_left]; intro w h1 h2
    obtain ⟨i1, hi1, hw1⟩ := mem_biUnion.mp h1
    obtain ⟨i2, hi2, hw2⟩ := mem_biUnion.mp h2
    have heq : i1 = i2 := by
      by_contra hne
      exact (Finset.disjoint_left.mp (hfib_disj (mem_univ i1) (mem_univ i2) hne)) hw1 hw2
    exact (Finset.disjoint_left.mp hI_disj) hi1 (heq ▸ hi2)
  have hpart_V : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W1 ∨ v ∈ R := fun v => by
    have hv : v ∈ (Finset.univ.biUnion fib) ∪ insert z S := by rw [hunion_eq]; exact mem_univ v
    rcases mem_union.mp hv with h1 | h2
    · obtain ⟨i, _, hvi⟩ := mem_biUnion.mp h1
      have hi : i ∈ I1 ∪ I2 := by rw [hI_un]; exact mem_univ i
      rcases mem_union.mp hi with hi1 | hi2
      · exact Or.inr (Or.inr (Or.inl (mem_biUnion.mpr ⟨i, hi1, hvi⟩)))
      · exact Or.inr (Or.inr (Or.inr (mem_biUnion.mpr ⟨i, hi2, hvi⟩)))
    · rcases mem_insert.mp h2 with rfl | hvS
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hvS)
  -- Every singleton fiber vertex `w ∈ W1` is adjacent to `z` and to ALL of `S`.
  have hw1_full : ∀ w ∈ W1, ∀ u ∈ insert z S, G.Adj w u := by
    intro w hw
    simp only [W1, mem_biUnion, I1, mem_filter, mem_univ, true_and] at hw
    obtain ⟨i, hi1, hwi⟩ := hw; obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hwi).2
    have hsub : G.neighborFinset w ⊆ insert z S := fun x hx => by
      have hadj := (G.mem_neighborFinset w x).mp hx
      by_cases hxz : x = z
      · rw [hxz]; exact mem_insert_self z S
      · by_cases hxS : x ∈ S
        · exact mem_insert_of_mem hxS
        · exfalso
          have hxi : x ∈ fib i := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
            (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩
          have hpair : ({w, x} : Finset V) ⊆ fib i := fun y hy => by
            rcases mem_insert.mp hy with hyeq | hy'
            · rw [hyeq]; exact hwi
            · rw [mem_singleton.mp hy']; exact hxi
          have := card_le_card hpair; rw [card_pair hadj.ne] at this; omega
    have heq : G.neighborFinset w = insert z S :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [G.card_neighborFinset_eq_degree, card_insert_of_notMem hzS]; have := hrest w hwz; omega)
    intro u hu; rw [← heq] at hu; exact (G.mem_neighborFinset w u).mp hu
  have hW1_sub_Nz : W1 ⊆ G.neighborFinset z := fun w hw =>
    (G.mem_neighborFinset z w).mpr (hw1_full w hw z (mem_insert_self z S)).symm
  have hW1_le4 : W1.card ≤ 4 := by
    have := card_le_card hW1_sub_Nz; rw [G.card_neighborFinset_eq_degree] at this; omega
  have hW1_ge2 : 2 ≤ W1.card := by omega
  have hW1_ne : W1.Nonempty := card_pos.mp (by omega)
  have hfib_miss : ∀ i ∈ I2, ∀ v ∈ fib i,
      (¬ G.Adj z v → (S.filter (fun s => ¬ G.Adj s v)).card + 2 ≤ (fib i).card) ∧
      (G.Adj z v → (S.filter (fun s => ¬ G.Adj s v)).card + 1 ≤ (fib i).card) := by
    intro i _ v hv
    obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hv).2
    have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hSsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun s => G.Adj s v)
    have hSeq : (S.filter (fun s => G.Adj s v)) = G.neighborFinset v ∩ S := by
      ext s; simp [mem_filter, mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
    rw [hSeq] at hSsplit
    constructor
    · intro hnz
      have hsub : G.neighborFinset v ⊆ (fib i).erase v ∪ (G.neighborFinset v ∩ S) := fun x hx => by
        have hadj := (G.mem_neighborFinset v x).mp hx
        by_cases hxz : x = z
        · exact absurd (hxz ▸ hadj).symm hnz
        · by_cases hxS : x ∈ S
          · exact mem_union_right _ (mem_inter.mpr ⟨hx, hxS⟩)
          · exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm,
              mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩⟩)
      have h1 := (card_le_card hsub).trans (card_union_le ((fib i).erase v) (G.neighborFinset v ∩ S))
      rw [card_erase_of_mem hv] at h1; omega
    · intro _
      have hsub : G.neighborFinset v ⊆ insert z ((fib i).erase v ∪ (G.neighborFinset v ∩ S)) := fun x hx => by
        have hadj := (G.mem_neighborFinset v x).mp hx
        by_cases hxz : x = z
        · rw [hxz]; exact mem_insert_self z _
        · by_cases hxS : x ∈ S
          · exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨hx, hxS⟩))
          · exact mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm,
              mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩⟩))
      have h1 := (card_le_card hsub).trans (card_insert_le z _)
      have h2 := card_union_le ((fib i).erase v) (G.neighborFinset v ∩ S)
      have hne1 := hfib_ne i
      rw [card_erase_of_mem hv] at h2; omega
  rcases (show Δ = 1 ∨ Δ = 2 ∨ Δ = 3 by omega) with rfl | rfl | rfl
  · -- `Δ = 1` (`n = 11`): `|W1| = 4`, `|R| = 2` (`F = {a, b}`), `N(z) = W1`, `a ~ b`, `a, b` full to `S`.
    have hW1_4 : W1.card = 4 := by omega
    have hR_2 : R.card = 2 := by omega
    have hI2_1 : I2.card = 1 := by omega
    obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hI2_1
    have hR_eq : R = fib i0 := by simp [R, hi0]
    have hNz_eq : G.neighborFinset z = W1 :=
      (Finset.eq_of_subset_of_card_le hW1_sub_Nz (by rw [G.card_neighborFinset_eq_degree]; omega)).symm
    obtain ⟨a, b, hab, hFab⟩ := Finset.card_eq_two.mp (show (fib i0).card = 2 by rw [← hR_eq]; exact hR_2)
    have haR : a ∈ R := by rw [hR_eq, hFab]; simp
    have hbR : b ∈ R := by rw [hR_eq, hFab]; simp
    have hnz_a : ¬ G.Adj z a := fun h => by
      have haW : a ∈ W1 := by rw [← hNz_eq]; exact (G.mem_neighborFinset z a).mpr h
      exact (Finset.disjoint_left.mp hW1_R_disj) haW haR
    have hnz_b : ¬ G.Adj z b := fun h => by
      have hbW : b ∈ W1 := by rw [← hNz_eq]; exact (G.mem_neighborFinset z b).mpr h
      exact (Finset.disjoint_left.mp hW1_R_disj) hbW hbR
    have ha_all : G.Adj a b ∧ ∀ s ∈ S, G.Adj a s := by
      have haF : a ∈ fib i0 := by rw [hFab]; simp
      obtain ⟨⟨haz, haS⟩, hfa⟩ := (mem_filter.mp haF).2
      have hsub : G.neighborFinset a ⊆ insert b S := fun x hx => by
        have hadj := (G.mem_neighborFinset a x).mp hx
        by_cases hxz : x = z
        · exact absurd (hxz ▸ hadj).symm hnz_a
        · by_cases hxS : x ∈ S
          · exact mem_insert_of_mem hxS
          · have hxi : x ∈ fib i0 := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
              (hno ⟨a, haz, haS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfa⟩
            rw [hFab] at hxi
            rcases mem_insert.mp hxi with rfl | hxb
            · exact absurd hadj G.irrefl
            · rw [mem_singleton.mp hxb]; exact mem_insert_self b S
      have hbS : b ∉ S := fun h =>
        (Finset.disjoint_left.mp hdisj_zS) (mem_biUnion.mpr ⟨i0, mem_univ i0, by rw [hFab]; simp⟩) (mem_insert_of_mem h)
      have heq := Finset.eq_of_subset_of_card_le hsub (by
        rw [G.card_neighborFinset_eq_degree, card_insert_of_notMem hbS]; have := hrest a haz; omega)
      exact ⟨(G.mem_neighborFinset a b).mp (by rw [heq]; exact mem_insert_self b S),
             fun s hs => (G.mem_neighborFinset a s).mp (by rw [heq]; exact mem_insert_of_mem hs)⟩
    have hb_all : ∀ s ∈ S, G.Adj b s := by
      have hbF : b ∈ fib i0 := by rw [hFab]; simp
      obtain ⟨⟨hbz, hbS⟩, hfb⟩ := (mem_filter.mp hbF).2
      have hsub : G.neighborFinset b ⊆ insert a S := fun x hx => by
        have hadj := (G.mem_neighborFinset b x).mp hx
        by_cases hxz : x = z
        · exact absurd (hxz ▸ hadj).symm hnz_b
        · by_cases hxS : x ∈ S
          · exact mem_insert_of_mem hxS
          · have hxi : x ∈ fib i0 := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
              (hno ⟨b, hbz, hbS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfb⟩
            rw [hFab] at hxi
            rcases mem_insert.mp hxi with hxa | hxb
            · rw [hxa]; exact mem_insert_self a S
            · exact absurd (mem_singleton.mp hxb ▸ hadj) G.irrefl
      have haS : a ∉ S := fun h =>
        (Finset.disjoint_left.mp hdisj_zS) (mem_biUnion.mpr ⟨i0, mem_univ i0, by rw [hFab]; simp⟩) (mem_insert_of_mem h)
      have heq := Finset.eq_of_subset_of_card_le hsub (by
        rw [G.card_neighborFinset_eq_degree, card_insert_of_notMem haS]; have := hrest b hbz; omega)
      exact fun s hs => (G.mem_neighborFinset b s).mp (by rw [heq]; exact mem_insert_of_mem hs)
    obtain ⟨w0, w1, w2, w3, hw01, hw02, hw03, hw12, hw13, hw23, hW1eq⟩ := exists_card_eq_four_exact hW1_4
    obtain ⟨s0, s1, s2, s3, hs01, hs02, hs03, hs12, hs13, hs23, hSeq⟩ := exists_card_eq_four_exact hScard
    have hdisj_W1_zS : ∀ w ∈ W1, w ≠ z ∧ w ∉ S := fun w hw => by
      have hm : w ∈ Finset.univ.biUnion fib := by
        obtain ⟨i, _, hwi⟩ := mem_biUnion.mp hw; exact mem_biUnion.mpr ⟨i, mem_univ i, hwi⟩
      have hnot := (Finset.disjoint_left.mp hdisj_zS) hm
      exact ⟨fun h => hnot (h ▸ mem_insert_self z S), fun h => hnot (mem_insert_of_mem h)⟩
    have hdisj_R_zS : ∀ w ∈ R, w ≠ z ∧ w ∉ S := fun w hw => by
      have hm : w ∈ Finset.univ.biUnion fib := by
        obtain ⟨i, _, hwi⟩ := mem_biUnion.mp hw; exact mem_biUnion.mpr ⟨i, mem_univ i, hwi⟩
      have hnot := (Finset.disjoint_left.mp hdisj_zS) hm
      exact ⟨fun h => hnot (h ▸ mem_insert_self z S), fun h => hnot (mem_insert_of_mem h)⟩
    have hne_WS : ∀ w ∈ W1, ∀ s ∈ S, w ≠ s := fun w hw s hs h => (hdisj_W1_zS w hw).2 (h ▸ hs)
    have hne_WR : ∀ w ∈ W1, ∀ r ∈ R, w ≠ r := fun w hw r hr h => (Finset.disjoint_left.mp hW1_R_disj) hw (h ▸ hr)
    have hne_SR : ∀ s ∈ S, ∀ r ∈ R, s ≠ r := fun s hs r hr h => (hdisj_R_zS r hr).2 (h ▸ hs)
    have hw0m : w0 ∈ W1 := by rw [hW1eq]; simp
    have hw1m : w1 ∈ W1 := by rw [hW1eq]; simp
    have hw2m : w2 ∈ W1 := by rw [hW1eq]; simp
    have hw3m : w3 ∈ W1 := by rw [hW1eq]; simp
    have hs0m : s0 ∈ S := by rw [hSeq]; simp
    have hs1m : s1 ∈ S := by rw [hSeq]; simp
    have hs2m : s2 ∈ S := by rw [hSeq]; simp
    have hs3m : s3 ∈ S := by rw [hSeq]; simp
    let L : List V := [w0, z, w1, s0, w2, s1, w3, s2, a, b, s3]
    have hLnodup : L.Nodup := by
      simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨(hdisj_W1_zS w0 hw0m).1, hw01, hne_WS w0 hw0m s0 hs0m, hw02, hne_WS w0 hw0m s1 hs1m,
               hw03, hne_WS w0 hw0m s2 hs2m, hne_WR w0 hw0m a haR, hne_WR w0 hw0m b hbR, hne_WS w0 hw0m s3 hs3m⟩,
              ⟨(hdisj_W1_zS w1 hw1m).1.symm, fun h => hzS (h ▸ hs0m), (hdisj_W1_zS w2 hw2m).1.symm,
               fun h => hzS (h ▸ hs1m), (hdisj_W1_zS w3 hw3m).1.symm, fun h => hzS (h ▸ hs2m),
               (hdisj_R_zS a haR).1.symm, (hdisj_R_zS b hbR).1.symm, fun h => hzS (h ▸ hs3m)⟩,
              ⟨hne_WS w1 hw1m s0 hs0m, hw12, hne_WS w1 hw1m s1 hs1m, hw13, hne_WS w1 hw1m s2 hs2m,
               hne_WR w1 hw1m a haR, hne_WR w1 hw1m b hbR, hne_WS w1 hw1m s3 hs3m⟩,
              ⟨(hne_WS w2 hw2m s0 hs0m).symm, hs01, (hne_WS w3 hw3m s0 hs0m).symm, hs02,
               hne_SR s0 hs0m a haR, hne_SR s0 hs0m b hbR, hs03⟩,
              ⟨hne_WS w2 hw2m s1 hs1m, hw23, hne_WS w2 hw2m s2 hs2m, hne_WR w2 hw2m a haR,
               hne_WR w2 hw2m b hbR, hne_WS w2 hw2m s3 hs3m⟩,
              ⟨(hne_WS w3 hw3m s1 hs1m).symm, hs12, hne_SR s1 hs1m a haR, hne_SR s1 hs1m b hbR, hs13⟩,
              ⟨hne_WS w3 hw3m s2 hs2m, hne_WR w3 hw3m a haR, hne_WR w3 hw3m b hbR, hne_WS w3 hw3m s3 hs3m⟩,
              ⟨hne_SR s2 hs2m a haR, hne_SR s2 hs2m b hbR, hs23⟩,
              ⟨hab, (hne_SR s3 hs3m a haR).symm⟩,
              (hne_SR s3 hs3m b hbR).symm⟩
    have hLchain : L.IsChain G.Adj := by
      simp only [L, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨hw1_full w0 hw0m z (mem_insert_self z S),
             (hw1_full w1 hw1m z (mem_insert_self z S)).symm,
             hw1_full w1 hw1m s0 (mem_insert_of_mem hs0m),
             (hw1_full w2 hw2m s0 (mem_insert_of_mem hs0m)).symm,
             hw1_full w2 hw2m s1 (mem_insert_of_mem hs1m),
             (hw1_full w3 hw3m s1 (mem_insert_of_mem hs1m)).symm,
             hw1_full w3 hw3m s2 (mem_insert_of_mem hs2m),
             (ha_all.2 s2 hs2m).symm,
             ha_all.1,
             hb_all s3 hs3m⟩
    exact isTraceable_of_list G L (by simp [L]; omega) (by simp [L]) hLnodup hLchain
  · -- `Δ = 2` (`n = 12`): `∑_{v ∈ R} miss(v) ≤ 3 < 4 = S.card` ⇒ `∃ s* ∈ S` dom `R`, `D = {w0, s*}` CDS of size 2.
    exfalso
    have hsum_lt : ∑ v ∈ R, (S.filter (fun s => ¬ G.Adj s v)).card < S.card := by
      by_cases hI2_1 : I2.card = 1
      · have hW1_4 : W1.card = 4 := by omega
        have hR_3 : R.card = 3 := by omega
        have hNz_eq : G.neighborFinset z = W1 :=
          (Finset.eq_of_subset_of_card_le hW1_sub_Nz (by rw [G.card_neighborFinset_eq_degree]; omega)).symm
        obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hI2_1
        have hR_eq : R = fib i0 := by simp [R, hi0]
        have hi0_mem : i0 ∈ I2 := by rw [hi0]; exact mem_singleton_self i0
        have hle1 : ∀ v ∈ R, (S.filter (fun s => ¬ G.Adj s v)).card ≤ 1 := fun v hv => by
          have hnz : ¬ G.Adj z v := fun h => by
            have hvW : v ∈ W1 := by rw [← hNz_eq]; exact (G.mem_neighborFinset z v).mpr h
            exact (Finset.disjoint_left.mp hW1_R_disj) hvW hv
          have := (hfib_miss i0 hi0_mem v (hR_eq ▸ hv)).1 hnz
          rw [← hR_eq] at this; omega
        calc ∑ v ∈ R, (S.filter (fun s => ¬ G.Adj s v)).card
            ≤ ∑ _v ∈ R, 1 := Finset.sum_le_sum hle1
          _ = R.card := by rw [sum_const, smul_eq_mul, mul_one]
          _ < S.card := by omega
      · have hI2_2 : I2.card = 2 := by omega
        have hW1_3 : W1.card = 3 := by omega
        have hR_4 : R.card = 4 := by omega
        have hfib2 : ∀ i ∈ I2, (fib i).card = 2 := by
          intro i hi
          have hsplit := Finset.add_sum_erase I2 (fun j => (fib j).card) hi
          have hsumR : ∑ j ∈ I2, (fib j).card = 4 := by
            rw [← card_biUnion (hfib_disj.subset (subset_univ _))]; exact hR_4
          have hother : 2 * (I2.erase i).card ≤ ∑ j ∈ I2.erase i, (fib j).card := by
            calc 2 * (I2.erase i).card = ∑ _j ∈ I2.erase i, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
              _ ≤ _ := Finset.sum_le_sum fun j hj => (mem_filter.mp (mem_erase.mp hj).2).2
          rw [card_erase_of_mem hi] at hother
          have hge2 : 2 ≤ (fib i).card := (mem_filter.mp hi).2
          omega
        have hle_ind : ∀ v ∈ R, (S.filter (fun s => ¬ G.Adj s v)).card ≤ if G.Adj z v then 1 else 0 := by
          intro v hv
          obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
          have hci := hfib2 i hi
          split_ifs with hzv
          · have := (hfib_miss i hi v hvi).2 hzv; omega
          · have := (hfib_miss i hi v hvi).1 hzv; omega
        have hRNz : (R.filter (fun v => G.Adj z v)).card ≤ 1 := by
          have hsub : W1 ∪ R.filter (fun v => G.Adj z v) ⊆ G.neighborFinset z := by
            intro x hx
            rcases mem_union.mp hx with hxW | hxR
            · exact hW1_sub_Nz hxW
            · exact (G.mem_neighborFinset z x).mpr (mem_filter.mp hxR).2
          have hdj : Disjoint W1 (R.filter (fun v => G.Adj z v)) :=
            hW1_R_disj.mono_right (filter_subset _ R)
          have h1 := card_le_card hsub
          rw [card_union_of_disjoint hdj, G.card_neighborFinset_eq_degree] at h1; omega
        calc ∑ v ∈ R, (S.filter (fun s => ¬ G.Adj s v)).card
            ≤ ∑ v ∈ R, (if G.Adj z v then 1 else 0) := Finset.sum_le_sum hle_ind
          _ = (R.filter (fun v => G.Adj z v)).card := by rw [card_filter]
          _ < S.card := by omega
    obtain ⟨s, hsS, hsR⟩ := exists_single_dom_of_sum_lt G S R hsum_lt
    obtain ⟨w0, hw0⟩ := hW1_ne
    let D : Finset V := insert s ({w0} : Finset V)
    have hD_card : D.card ≤ 2 := by
      have := card_insert_le s ({w0} : Finset V); rw [card_singleton] at this; exact this
    have hD_conn : IsConnectedSet G D :=
      isConnectedSet_insert_of_adj G (isConnectedSet_singleton G w0) (mem_singleton_self w0)
        (hw1_full w0 hw0 s (mem_insert_of_mem hsS)).symm
    have hD_dom : IsDomSet G D := fun v => by
      rcases hpart_V v with hvz | hvS | hvW1 | hvR
      · exact ⟨w0, by simp [D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z w0).mpr (hw1_full w0 hw0 z (mem_insert_self z S)).symm)⟩
      · exact ⟨w0, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v w0).mpr (hw1_full w0 hw0 v (mem_insert_of_mem hvS)).symm)⟩
      · exact ⟨s, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s).mpr (hw1_full v hvW1 s (mem_insert_of_mem hsS)))⟩
      · exact ⟨s, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s).mpr (hsR v hvR).symm)⟩
    have hls := ls_ge_of_cds G D hD_conn hD_dom
    have hle : (10 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
      exact_mod_cast (show 10 ≤ Fintype.card V - D.card by omega)
    linarith
  · -- `Δ = 3` (`n = 13`): `∑_{v ∈ R} miss(v)*(miss(v)-1) < 12 = 4*3` ⇒ `∃ s1 ≠ s2 ∈ S` dom `R`, `D = {w0, s1, s2}` CDS of size 3.
    exfalso
    have hsum_lt : ∑ v ∈ R, (S.filter (fun s => ¬ G.Adj s v)).card *
        ((S.filter (fun s => ¬ G.Adj s v)).card - 1) < S.card * (S.card - 1) := by
      by_cases hI2_1 : I2.card = 1
      · have hW1_4 : W1.card = 4 := by omega
        have hR_4 : R.card = 4 := by omega
        have hNz_eq : G.neighborFinset z = W1 :=
          (Finset.eq_of_subset_of_card_le hW1_sub_Nz (by rw [G.card_neighborFinset_eq_degree]; omega)).symm
        obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hI2_1
        have hR_eq : R = fib i0 := by simp [R, hi0]
        have hi0_mem : i0 ∈ I2 := by rw [hi0]; exact mem_singleton_self i0
        have hle2 : ∀ v ∈ R, (S.filter (fun s => ¬ G.Adj s v)).card *
            ((S.filter (fun s => ¬ G.Adj s v)).card - 1) ≤ 2 := fun v hv => by
          have hnz : ¬ G.Adj z v := fun h => by
            have hvW : v ∈ W1 := by rw [← hNz_eq]; exact (G.mem_neighborFinset z v).mpr h
            exact (Finset.disjoint_left.mp hW1_R_disj) hvW hv
          have hm := (hfib_miss i0 hi0_mem v (hR_eq ▸ hv)).1 hnz
          rw [← hR_eq] at hm
          have hm2 : (S.filter (fun s => ¬ G.Adj s v)).card ≤ 2 := by omega
          calc (S.filter (fun s => ¬ G.Adj s v)).card * ((S.filter (fun s => ¬ G.Adj s v)).card - 1)
              ≤ 2 * (2 - 1) := Nat.mul_le_mul hm2 (Nat.sub_le_sub_right hm2 1)
            _ = 2 := rfl
        calc ∑ v ∈ R, (S.filter (fun s => ¬ G.Adj s v)).card * ((S.filter (fun s => ¬ G.Adj s v)).card - 1)
            ≤ ∑ _v ∈ R, 2 := Finset.sum_le_sum hle2
          _ = R.card * 2 := by rw [sum_const, smul_eq_mul]
          _ < S.card * (S.card - 1) := by rw [hScard]; omega
      · have hI2_ge2 : 2 ≤ I2.card := by omega
        have hfib_le3 : ∀ i ∈ I2, (fib i).card ≤ 3 := by
          intro i hi
          have hsplit := Finset.add_sum_erase I2 (fun j => (fib j).card) hi
          have hsumR : ∑ j ∈ I2, (fib j).card = R.card := by
            rw [← card_biUnion (hfib_disj.subset (subset_univ _))]
          have hother : 2 * (I2.erase i).card ≤ ∑ j ∈ I2.erase i, (fib j).card := by
            calc 2 * (I2.erase i).card = ∑ _j ∈ I2.erase i, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
              _ ≤ _ := Finset.sum_le_sum fun j hj => (mem_filter.mp (mem_erase.mp hj).2).2
          rw [card_erase_of_mem hi] at hother; omega
        have hle_ind : ∀ v ∈ R, (S.filter (fun s => ¬ G.Adj s v)).card *
            ((S.filter (fun s => ¬ G.Adj s v)).card - 1) ≤ if G.Adj z v then 2 else 0 := by
          intro v hv
          obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
          have hci := hfib_le3 i hi
          split_ifs with hzv
          · have hm := (hfib_miss i hi v hvi).2 hzv
            have hm2 : (S.filter (fun s => ¬ G.Adj s v)).card ≤ 2 := by omega
            calc (S.filter (fun s => ¬ G.Adj s v)).card * ((S.filter (fun s => ¬ G.Adj s v)).card - 1)
                ≤ 2 * (2 - 1) := Nat.mul_le_mul hm2 (Nat.sub_le_sub_right hm2 1)
              _ = 2 := rfl
          · have hm := (hfib_miss i hi v hvi).1 hzv
            have hm1 : (S.filter (fun s => ¬ G.Adj s v)).card ≤ 1 := by omega
            have hsub0 : (S.filter (fun s => ¬ G.Adj s v)).card - 1 = 0 := by omega
            rw [hsub0, mul_zero]
        have hRNz : (R.filter (fun v => G.Adj z v)).card ≤ 2 := by
          have hsub : W1 ∪ R.filter (fun v => G.Adj z v) ⊆ G.neighborFinset z := by
            intro x hx
            rcases mem_union.mp hx with hxW | hxR
            · exact hW1_sub_Nz hxW
            · exact (G.mem_neighborFinset z x).mpr (mem_filter.mp hxR).2
          have hdj : Disjoint W1 (R.filter (fun v => G.Adj z v)) :=
            hW1_R_disj.mono_right (filter_subset _ R)
          have h1 := card_le_card hsub
          rw [card_union_of_disjoint hdj, G.card_neighborFinset_eq_degree] at h1; omega
        calc ∑ v ∈ R, (S.filter (fun s => ¬ G.Adj s v)).card * ((S.filter (fun s => ¬ G.Adj s v)).card - 1)
            ≤ ∑ v ∈ R, (if G.Adj z v then 2 else 0) := Finset.sum_le_sum hle_ind
          _ = 2 * (R.filter (fun v => G.Adj z v)).card := by
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, sum_const, smul_eq_mul, Nat.mul_comm]
          _ < S.card * (S.card - 1) := by rw [hScard]; omega
    obtain ⟨s1, hs1S, s2, hs2S, _, hpair_R⟩ := exists_pair_dom_of_sum_lt G S R hsum_lt
    obtain ⟨w0, hw0⟩ := hW1_ne
    let D : Finset V := insert s2 (insert s1 ({w0} : Finset V))
    have hD_card : D.card ≤ 3 := by
      have h1 := card_insert_le s2 (insert s1 ({w0} : Finset V))
      have h2 := card_insert_le s1 ({w0} : Finset V)
      rw [card_singleton] at h2; dsimp only [D]; omega
    have hD_conn : IsConnectedSet G D := by
      have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G w0) (mem_singleton_self w0)
        (hw1_full w0 hw0 s1 (mem_insert_of_mem hs1S)).symm
      exact isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self w0))
        (hw1_full w0 hw0 s2 (mem_insert_of_mem hs2S)).symm
    have hD_dom : IsDomSet G D := fun v => by
      rcases hpart_V v with hvz | hvS | hvW1 | hvR
      · exact ⟨w0, by simp [D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z w0).mpr (hw1_full w0 hw0 z (mem_insert_self z S)).symm)⟩
      · exact ⟨w0, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v w0).mpr (hw1_full w0 hw0 v (mem_insert_of_mem hvS)).symm)⟩
      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr (hw1_full v hvW1 s1 (mem_insert_of_mem hs1S)))⟩
      · rcases hpair_R v hvR with h1 | h2
        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1.symm)⟩
        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2.symm)⟩
    have hls := ls_ge_of_cds G D hD_conn hD_dom
    have hle : (10 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
      exact_mod_cast (show 10 ≤ Fintype.card V - D.card by omega)
    linarith

/-! ### Case 4: `k = 5` (`S.card = 5`, `6` fibers, `Δ ∈ {2, 3}`) -/

private lemma delZ_smallDelta_k5_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ : ℕ} (hΔ1 : 1 ≤ Δ) (hΔ3 : Δ ≤ 3) (hn : Fintype.card V = 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    IsTraceable G := by
  classical
  let fib : Fin 6 → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 6)) fib := by
    intro i _ j _ hij; change Disjoint (fib i) (fib j); rw [Finset.disjoint_left]
    intro w hw1 hw2; simp only [fib, mem_filter, mem_univ, true_and] at hw1 hw2
    exact hij (hw1.choose_spec.symm.trans hw2.choose_spec)
  have hfib_ne : ∀ i : Fin 6, 1 ≤ (fib i).card := fun i => by
    obtain ⟨u, hu⟩ := hf i; exact card_pos.mpr ⟨u.1, mem_filter.mpr ⟨mem_univ u.1, u.2, hu⟩⟩
  have hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    simp only [mem_biUnion, mem_univ, true_and, fib, mem_filter] at hw1
    obtain ⟨_, ⟨hwz, hwS⟩, _⟩ := hw1
    rcases mem_insert.mp hw2 with hweq | hwS'
    · exact hwz hweq
    · exact hwS hwS'
  have hunion_eq : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
    ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hwz : w = z
    · exact Or.inr (Or.inl hwz)
    · by_cases hwS : w ∈ S
      · exact Or.inr (Or.inr hwS)
      · exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
  have hsum_fib : ∑ i : Fin 6, (fib i).card = 4 + Δ := by
    have h := congrArg Finset.card hunion_eq
    rw [card_union_of_disjoint hdisj_zS, card_biUnion hfib_disj, card_insert_of_notMem hzS, card_univ] at h
    omega
  have hsum_ge6 : 6 ≤ ∑ i : Fin 6, (fib i).card := by
    calc 6 = ∑ _i : Fin 6, 1 := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hfib_ne i
  have hΔ23 : Δ = 2 ∨ Δ = 3 := by omega
  let I1 : Finset (Fin 6) := Finset.univ.filter (fun i => (fib i).card = 1)
  let I2 : Finset (Fin 6) := Finset.univ.filter (fun i => 2 ≤ (fib i).card)
  have hI_disj : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp only [I1, I2, mem_filter] at h1 h2; omega
  have hI_un : I1 ∪ I2 = Finset.univ := by
    ext i; simp only [mem_union, I1, I2, mem_filter, mem_univ, true_and, iff_true]
    have := hfib_ne i; omega
  have hI_part : I1.card + I2.card = 6 := by
    have := congrArg Finset.card hI_un
    rw [card_union_of_disjoint hI_disj, card_univ, Fintype.card_fin] at this; exact this
  let W1 : Finset V := I1.biUnion fib
  have hW1_card : W1.card = I1.card := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _))]
    calc ∑ i ∈ I1, (fib i).card = ∑ _i ∈ I1, 1 := Finset.sum_congr rfl fun i hi => (mem_filter.mp hi).2
      _ = I1.card := by rw [sum_const, smul_eq_mul, mul_one]
  -- Properties of singleton-fiber vertices `w ∈ W1`:
  have hW1_nbr : ∀ w ∈ W1, G.neighborFinset w ⊆ insert z S := fun w hw x hx => by
    simp only [W1, mem_biUnion, I1, mem_filter, mem_univ, true_and] at hw
    obtain ⟨i, hi1, hwi⟩ := hw; obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hwi).2
    have hadj := (G.mem_neighborFinset w x).mp hx
    by_cases hxz : x = z
    · rw [hxz]; exact mem_insert_self z S
    · by_cases hxS : x ∈ S
      · exact mem_insert_of_mem hxS
      · exfalso
        have hxi : x ∈ fib i := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
          (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩
        have hpair : ({w, x} : Finset V) ⊆ fib i := fun y hy => by
          rcases mem_insert.mp hy with hyeq | hy'
          · rw [hyeq]; exact hwi
          · rw [mem_singleton.mp hy']; exact hxi
        have := card_le_card hpair; rw [card_pair hadj.ne] at this; omega
  have hW1_full : ∀ w ∈ W1, ¬ G.Adj z w → ∀ s ∈ S, G.Adj w s := fun w hw hnz => by
    have hsub : G.neighborFinset w ⊆ S := fun x hx => by
      rcases mem_insert.mp (hW1_nbr w hw hx) with hxz | hxS
      · rw [hxz] at hx; exact absurd ((G.mem_neighborFinset w z).mp hx).symm hnz
      · exact hxS
    have hwz : w ≠ z := fun h => by
      obtain ⟨i, _, hwi⟩ := mem_biUnion.mp hw; exact (mem_filter.mp hwi).2.choose.1 h
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [G.card_neighborFinset_eq_degree]; have := hrest w hwz; omega)
    exact fun s hs => (G.mem_neighborFinset w s).mp (by rw [heq]; exact hs)
  have hW1_degS : ∀ w ∈ W1, 4 ≤ (G.neighborFinset w ∩ S).card := fun w hw => by
    have hwz : w ≠ z := fun h => by
      obtain ⟨i, _, hwi⟩ := mem_biUnion.mp hw; exact (mem_filter.mp hwi).2.choose.1 h
    have hsub : G.neighborFinset w ⊆ insert z (G.neighborFinset w ∩ S) := fun x hx => by
      rcases mem_insert.mp (hW1_nbr w hw hx) with hxz | hxS
      · rw [hxz]; exact mem_insert_self z _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩)
    have h1 := (card_le_card hsub).trans (card_insert_le z _)
    have hdeg := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hW1_miss : ∀ w ∈ W1, (S.filter (fun s => ¬ G.Adj s w)).card ≤ 1 := fun w hw => by
    have hSsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun s => G.Adj s w)
    have hSeq : (S.filter (fun s => G.Adj s w)) = G.neighborFinset w ∩ S := by
      ext s; simp [mem_filter, mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
    rw [hSeq] at hSsplit
    have := hW1_degS w hw; omega
  have hW1_disj_zS : Disjoint W1 (insert z S) :=
    hdisj_zS.mono_left (Finset.biUnion_subset_biUnion_of_subset_left fib (subset_univ I1))
  have hzW1 : z ∉ W1 := fun h => (Finset.disjoint_left.mp hW1_disj_zS) h (mem_insert_self z S)
  have hdisj_SW1 : Disjoint S W1 :=
    (hW1_disj_zS.mono_right (subset_insert z S)).symm
  rcases hΔ23 with rfl | rfl
  · -- **`Δ = 2` (`n = 12`)**: all 6 fibers are singletons (`W1.card = 6`).
    have hI2_0 : I2.card = 0 := by
      by_contra hne
      have hR_ge : 2 * I2.card ≤ ∑ i ∈ I2, (fib i).card := by
        calc 2 * I2.card = ∑ _i ∈ I2, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun i hi => (mem_filter.mp hi).2
      have htot : W1.card + ∑ i ∈ I2, (fib i).card = 6 := by
        rw [card_biUnion (hfib_disj.subset (subset_univ _)), ← Finset.sum_union hI_disj, hI_un]; exact hsum_fib
      omega
    have hW1_6 : W1.card = 6 := by omega
    have hpart2 : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W1 := fun v => by
      have hv : v ∈ (Finset.univ.biUnion fib) ∪ insert z S := by rw [hunion_eq]; exact mem_univ v
      rcases mem_union.mp hv with h1 | h2
      · obtain ⟨i, _, hvi⟩ := mem_biUnion.mp h1
        have hi2 : i ∉ I2 := fun h => by have := card_pos.mpr ⟨i, h⟩; omega
        have hi1 : i ∈ I1 := by
          have : i ∈ I1 ∪ I2 := by rw [hI_un]; exact mem_univ i
          exact (mem_union.mp this).resolve_right hi2
        exact Or.inr (Or.inr (mem_biUnion.mpr ⟨i, hi1, hvi⟩))
      · rcases mem_insert.mp h2 with rfl | hvS
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hvS)
    by_cases hzw : ∃ w0 ∈ W1, G.Adj z w0
    · obtain ⟨w0, hw0W, hzw0⟩ := hzw
      let W' := W1.erase w0
      have hW'_card : W'.card = 5 := by rw [card_erase_of_mem hw0W]; omega
      have hdisj_SW' : Disjoint S W' := hdisj_SW1.mono_right (erase_subset w0 W1)
      -- Every `s ∈ S` is adj to all of `W1 \ N(z) ⊆ W'`, and `|W1 \ N(z)| ≥ 6 - 4 = 2`.
      have hWnZ_sub : W1 \ G.neighborFinset z ⊆ W' := fun w hw =>
        mem_erase.mpr ⟨fun h => (mem_sdiff.mp hw).2 ((G.mem_neighborFinset z w).mpr (h ▸ hzw0)), (mem_sdiff.mp hw).1⟩
      have hWnZ_ge2 : 2 ≤ (W1 \ G.neighborFinset z).card := by
        have h1 : W1 \ G.neighborFinset z = W1 \ (W1 ∩ G.neighborFinset z) := by ext x; simp
        rw [h1, Finset.card_sdiff_of_subset inter_subset_left]
        have h2 := card_le_card (inter_subset_right : W1 ∩ G.neighborFinset z ⊆ G.neighborFinset z)
        rw [G.card_neighborFinset_eq_degree] at h2; omega
      have hore_bp : ∀ s ∈ S, ∀ w ∈ W', ¬ G.Adj s w →
          6 ≤ (G.neighborFinset s ∩ W').card + (G.neighborFinset w ∩ S).card := fun s hs w hw hna => by
        have hwW : w ∈ W1 := (mem_erase.mp hw).2
        have hdS : 4 ≤ (G.neighborFinset w ∩ S).card := hW1_degS w hwW
        have hsub : W1 \ G.neighborFinset z ⊆ G.neighborFinset s ∩ W' := fun x hx =>
          mem_inter.mpr ⟨(G.mem_neighborFinset s x).mpr
            (hW1_full x (mem_sdiff.mp hx).1 (fun h => (mem_sdiff.mp hx).2 ((G.mem_neighborFinset z x).mpr h)) s hs).symm,
            hWnZ_sub hx⟩
        have hdW' : 2 ≤ (G.neighborFinset s ∩ W').card := hWnZ_ge2.trans (card_le_card hsub)
        omega
      obtain ⟨fx, fy, hfx_inj, hfy_inj, hfx_S, hfy_W', hstep1, hstep2⟩ :=
        bipartite_hamCycle_of_ore G S W' hdisj_SW' (by omega) hScard hW'_card hore_bp
      have hfx_surj : Function.Surjective (fun i : Fin 5 => (⟨fx i, hfx_S i⟩ : (S : Set V))) := by
        have hcard_eq : Fintype.card (Fin 5) = Fintype.card (S : Set V) :=
          (Fintype.card_fin 5).trans (hScard.symm.trans (Fintype.card_coe S).symm)
        exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h => hfx_inj (congrArg Subtype.val h), hcard_eq⟩).2
      obtain ⟨s0, hs0⟩ := card_pos.mp (by have := hW1_degS w0 hw0W; omega : 0 < (G.neighborFinset w0 ∩ S).card)
      obtain ⟨r, hr⟩ := hfx_surj ⟨s0, (mem_inter.mp hs0).2⟩
      have hfxr : fx r = s0 := congrArg Subtype.val hr
      obtain ⟨P, hP0, _, hPSW'⟩ :=
        bipartiteCycle_path_xy G S W' hdisj_SW' (by omega) fx fy hfx_inj hfy_inj hfx_S hfy_W' hstep1 hstep2 r
      have hw0_not : ∀ i, P.f i ≠ w0 := fun i h => by
        rcases mem_union.mp (hPSW' i) with hS | hW'
        · exact (Finset.disjoint_left.mp hdisj_SW1) hS (h ▸ hw0W)
        · exact (mem_erase.mp (h ▸ hW')).1 rfl
      let Q1 := P.consHead w0 hw0_not (by rw [hP0, hfxr]; exact (G.mem_neighborFinset w0 s0).mp (mem_inter.mp hs0).1)
      have hz_not : ∀ i, Q1.f i ≠ z := fun i h => by
        dsimp only [Q1, PathVec.consHead] at h
        split_ifs at h
        · exact hzW1 (h ▸ hw0W)
        · rcases mem_union.mp (hPSW' _) with hS | hW'
          · exact hzS (h ▸ hS)
          · exact hzW1 (h ▸ (mem_erase.mp hW').2)
      let Q2 := Q1.consHead z hz_not (by simp [Q1, PathVec.consHead]; exact hzw0)
      exact isTraceable_of_pathVec_card G Q2 (by omega)
    · -- `N(z) ∩ W1 = ∅`: every `w ∈ W1` is full to `S`; pick `s0 ∈ N(z) ∩ S`, `w0 ∈ W1`, `D = {s0, w0}` CDS of size 2!
      exfalso
      push Not at hzw
      obtain ⟨w0, hw0W⟩ := card_pos.mp (by omega : 0 < W1.card)
      have hz_s : ∃ s0 ∈ S, G.Adj z s0 := by
        obtain ⟨p⟩ := hConn z w0
        cases p with
        | nil => exact absurd hw0W hzW1
        | cons hzx _ =>
          rename_i x _
          rcases hpart2 x with rfl | hxS | hxW
          · exact absurd hzx G.irrefl
          · exact ⟨x, hxS, hzx⟩
          · exact absurd hzx (hzw x hxW)
      obtain ⟨s0, hs0S, hzs0⟩ := hz_s
      let D : Finset V := insert s0 ({w0} : Finset V)
      have hD_card : D.card ≤ 2 := by
        have := card_insert_le s0 ({w0} : Finset V); rw [card_singleton] at this; exact this
      have hD_conn : IsConnectedSet G D :=
        isConnectedSet_insert_of_adj G (isConnectedSet_singleton G w0) (mem_singleton_self w0)
          (hW1_full w0 hw0W (hzw w0 hw0W) s0 hs0S).symm
      have hD_dom : IsDomSet G D := fun v => by
        rcases hpart2 v with hvz | hvS | hvW
        · exact ⟨s0, by simp [D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z s0).mpr hzs0)⟩
        · exact ⟨w0, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v w0).mpr
            (hW1_full w0 hw0W (hzw w0 hw0W) v hvS).symm)⟩
        · exact ⟨s0, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s0).mpr
            (hW1_full v hvW (hzw v hvW) s0 hs0S))⟩
      have hls := ls_ge_of_cds G D hD_conn hD_dom
      have hle : (10 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
        exact_mod_cast (show 10 ≤ Fintype.card V - D.card by omega)
      linarith
  · -- **`Δ = 3` (`n = 13`)**: 5 singleton fibers (`|W1| = 5`) and 1 fiber `F = {a, b}` of size 2.
    have hI2_1 : I2.card = 1 := by
      have hR_ge : 2 * I2.card ≤ ∑ i ∈ I2, (fib i).card := by
        calc 2 * I2.card = ∑ _i ∈ I2, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun i hi => (mem_filter.mp hi).2
      have htot : W1.card + ∑ i ∈ I2, (fib i).card = 7 := by
        rw [card_biUnion (hfib_disj.subset (subset_univ _)), ← Finset.sum_union hI_disj, hI_un]; exact hsum_fib
      have hI2_ne0 : I2.card ≠ 0 := by
        intro h0
        have hI2e : I2 = ∅ := card_eq_zero.mp h0
        rw [hI2e, sum_empty] at htot; omega
      omega
    have hW1_5 : W1.card = 5 := by omega
    obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hI2_1
    have hF_card : (fib i0).card = 2 := by
      have htot : W1.card + ∑ i ∈ I2, (fib i).card = 7 := by
        rw [card_biUnion (hfib_disj.subset (subset_univ _)), ← Finset.sum_union hI_disj, hI_un]; exact hsum_fib
      rw [hi0, sum_singleton] at htot; omega
    obtain ⟨a, b, hab, hFab⟩ := Finset.card_eq_two.mp hF_card
    have haF : a ∈ fib i0 := by rw [hFab]; simp
    have hbF : b ∈ fib i0 := by rw [hFab]; simp
    have hdisj_F_W1 : Disjoint (fib i0) W1 := by
      rw [Finset.disjoint_left]; intro w hwF hwW
      obtain ⟨i, hi1, hwi⟩ := mem_biUnion.mp hwW
      have hne : i0 ≠ i := fun h => by
        have : i0 ∈ I1 := h ▸ hi1
        have : i0 ∈ I2 := by rw [hi0]; exact mem_singleton_self i0
        exact (Finset.disjoint_left.mp hI_disj) ‹i0 ∈ I1› ‹i0 ∈ I2›
      exact (Finset.disjoint_left.mp (hfib_disj (mem_univ i0) (mem_univ i) hne)) hwF hwi
    have hdisj_F_zS : Disjoint (fib i0) (insert z S) :=
      hdisj_zS.mono_left (Finset.subset_biUnion_of_mem fib (mem_univ i0))
    have haz : a ≠ z := fun h => (Finset.disjoint_left.mp hdisj_F_zS) haF (h ▸ mem_insert_self z S)
    have hbz : b ≠ z := fun h => (Finset.disjoint_left.mp hdisj_F_zS) hbF (h ▸ mem_insert_self z S)
    have haS : a ∉ S := fun h => (Finset.disjoint_left.mp hdisj_F_zS) haF (mem_insert_of_mem h)
    have hbS : b ∉ S := fun h => (Finset.disjoint_left.mp hdisj_F_zS) hbF (mem_insert_of_mem h)
    have haW1 : a ∉ W1 := fun h => (Finset.disjoint_left.mp hdisj_F_W1) haF h
    have hbW1 : b ∉ W1 := fun h => (Finset.disjoint_left.mp hdisj_F_W1) hbF h
    have hpart3 : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W1 ∨ v = a ∨ v = b := fun v => by
      have hv : v ∈ (Finset.univ.biUnion fib) ∪ insert z S := by rw [hunion_eq]; exact mem_univ v
      rcases mem_union.mp hv with h1 | h2
      · obtain ⟨i, _, hvi⟩ := mem_biUnion.mp h1
        have hi : i ∈ I1 ∪ I2 := by rw [hI_un]; exact mem_univ i
        rcases mem_union.mp hi with hi1 | hi2
        · exact Or.inr (Or.inr (Or.inl (mem_biUnion.mpr ⟨i, hi1, hvi⟩)))
        · rw [hi0, mem_singleton] at hi2; subst hi2; rw [hFab] at hvi
          rcases mem_insert.mp hvi with rfl | hvb
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (mem_singleton.mp hvb))))
      · rcases mem_insert.mp h2 with rfl | hvS
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hvS)
    -- Pick `w0 ∈ W1 \ N(z)`: `N(w0) = S`.
    have hW1nZ_pos : 0 < (W1 \ G.neighborFinset z).card := by
      have h1 : W1 \ G.neighborFinset z = W1 \ (W1 ∩ G.neighborFinset z) := by ext x; simp
      rw [h1, Finset.card_sdiff_of_subset inter_subset_left]
      have h2 := card_le_card (inter_subset_right : W1 ∩ G.neighborFinset z ⊆ G.neighborFinset z)
      rw [G.card_neighborFinset_eq_degree] at h2; omega
    obtain ⟨w0, hw0_sd⟩ := card_pos.mp hW1nZ_pos
    have hw0W : w0 ∈ W1 := (mem_sdiff.mp hw0_sd).1
    have hw0nz : ¬ G.Adj z w0 := fun h => (mem_sdiff.mp hw0_sd).2 ((G.mem_neighborFinset z w0).mpr h)
    have hw0_all : ∀ s ∈ S, G.Adj w0 s := hW1_full w0 hw0W hw0nz
    -- Degree bounds on `a` and `b` inside `S`:
    have hF_nbr : ∀ v ∈ fib i0, G.neighborFinset v ⊆ ((fib i0).erase v) ∪ insert z S := fun v hv x hx => by
      obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hv).2
      have hadj := (G.mem_neighborFinset v x).mp hx
      by_cases hxz : x = z
      · rw [hxz]; exact mem_union_right _ (mem_insert_self z S)
      · by_cases hxS : x ∈ S
        · exact mem_union_right _ (mem_insert_of_mem hxS)
        · exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm,
            mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩⟩)
    have hF_degS : ∀ v ∈ fib i0,
        3 ≤ (G.neighborFinset v ∩ S).card ∧
        (¬ G.Adj z v → 4 ≤ (G.neighborFinset v ∩ S).card) ∧
        (¬ G.Adj a b → 4 ≤ (G.neighborFinset v ∩ S).card) ∧
        (¬ G.Adj a b → ¬ G.Adj z v → ∀ s ∈ S, G.Adj v s) := by
      intro v hv
      have hvz : v ≠ z := fun h => (Finset.disjoint_left.mp hdisj_F_zS) hv (h ▸ mem_insert_self z S)
      have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
      have hsub0 : G.neighborFinset v ⊆ ((fib i0).erase v) ∪ insert z (G.neighborFinset v ∩ S) := fun x hx => by
        rcases mem_union.mp (hF_nbr v hv hx) with h1 | h2
        · exact mem_union_left _ h1
        · rcases mem_insert.mp h2 with hxz | hxS
          · rw [hxz]; exact mem_union_right _ (mem_insert_self z _)
          · exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩))
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h1 := (card_le_card hsub0).trans (card_union_le _ _)
        have h2 := card_insert_le z (G.neighborFinset v ∩ S)
        rw [card_erase_of_mem hv] at h1; omega
      · intro hnz
        have hsub : G.neighborFinset v ⊆ ((fib i0).erase v) ∪ (G.neighborFinset v ∩ S) := fun x hx => by
          rcases mem_union.mp (hF_nbr v hv hx) with h1 | h2
          · exact mem_union_left _ h1
          · rcases mem_insert.mp h2 with hxz | hxS
            · rw [hxz] at hx; exact absurd ((G.mem_neighborFinset v z).mp hx).symm hnz
            · exact mem_union_right _ (mem_inter.mpr ⟨hx, hxS⟩)
        have h1 := (card_le_card hsub).trans (card_union_le _ _)
        rw [card_erase_of_mem hv] at h1; omega
      · intro hnab
        have hsub : G.neighborFinset v ⊆ insert z (G.neighborFinset v ∩ S) := fun x hx => by
          rcases mem_union.mp (hF_nbr v hv hx) with h1 | h2
          · exfalso
            have hv2 := hv; have hx2 := (mem_erase.mp h1).2
            rw [hFab] at hv2 hx2
            have hadj := (G.mem_neighborFinset v x).mp hx
            rcases mem_insert.mp hv2 with rfl | hvb <;> rcases mem_insert.mp hx2 with rfl | hxb
            · exact G.irrefl hadj
            · exact hnab ((mem_singleton.mp hxb) ▸ hadj)
            · exact hnab ((mem_singleton.mp hvb) ▸ hadj).symm
            · exact G.irrefl ((mem_singleton.mp hvb) ▸ (mem_singleton.mp hxb) ▸ hadj)
          · rcases mem_insert.mp h2 with hxz | hxS
            · rw [hxz]; exact mem_insert_self z _
            · exact mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩)
        have h1 := (card_le_card hsub).trans (card_insert_le z _); omega
      · intro hnab hnz
        have hsub : G.neighborFinset v ⊆ S := fun x hx => by
          rcases mem_union.mp (hF_nbr v hv hx) with h1 | h2
          · exfalso
            have hv2 := hv; have hx2 := (mem_erase.mp h1).2
            rw [hFab] at hv2 hx2
            have hadj := (G.mem_neighborFinset v x).mp hx
            rcases mem_insert.mp hv2 with rfl | hvb <;> rcases mem_insert.mp hx2 with rfl | hxb
            · exact G.irrefl hadj
            · exact hnab ((mem_singleton.mp hxb) ▸ hadj)
            · exact hnab ((mem_singleton.mp hvb) ▸ hadj).symm
            · exact G.irrefl ((mem_singleton.mp hvb) ▸ (mem_singleton.mp hxb) ▸ hadj)
          · rcases mem_insert.mp h2 with hxz | hxS
            · rw [hxz] at hx; exact absurd ((G.mem_neighborFinset v z).mp hx).symm hnz
            · exact hxS
        have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
        exact fun s hs => (G.mem_neighborFinset v s).mp (by rw [heq]; exact hs)
    -- First: if `N(z) ∩ S ≠ ∅`, CDS `{w0, s0, s1}` of size 3 closes BOTH `G.Adj a b` and `¬ G.Adj a b`!
    by_cases hzs : ∃ s0 ∈ S, G.Adj z s0
    · exfalso
      obtain ⟨s0, hs0S, hzs0⟩ := hzs
      let Ma := (S.erase s0).filter (fun s => ¬ G.Adj a s0 ∧ ¬ G.Adj a s)
      let Mb := (S.erase s0).filter (fun s => ¬ G.Adj b s0 ∧ ¬ G.Adj b s)
      have hMa_le1 : Ma.card ≤ 1 := by
        by_cases ha0 : G.Adj a s0
        · have : Ma = ∅ := Finset.filter_eq_empty_iff.mpr fun s _ h => h.1 ha0
          rw [this, card_empty]; omega
        · have hsub : insert s0 Ma ⊆ S.filter (fun s => ¬ G.Adj a s) := fun s hs => by
            rcases mem_insert.mp hs with rfl | hsM
            · exact mem_filter.mpr ⟨hs0S, ha0⟩
            · exact mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp hsM).1).2, (mem_filter.mp hsM).2.2⟩
          have hs0n : s0 ∉ Ma := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
          have h1 := card_le_card hsub; rw [card_insert_of_notMem hs0n] at h1
          have hSsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun s => G.Adj a s)
          have hSeq : S.filter (fun s => G.Adj a s) = G.neighborFinset a ∩ S := by
            ext s; simp [mem_filter, mem_inter, G.mem_neighborFinset, and_comm]
          rw [hSeq] at hSsplit
          have := (hF_degS a haF).1; omega
      have hMb_le1 : Mb.card ≤ 1 := by
        by_cases hb0 : G.Adj b s0
        · have : Mb = ∅ := Finset.filter_eq_empty_iff.mpr fun s _ h => h.1 hb0
          rw [this, card_empty]; omega
        · have hsub : insert s0 Mb ⊆ S.filter (fun s => ¬ G.Adj b s) := fun s hs => by
            rcases mem_insert.mp hs with rfl | hsM
            · exact mem_filter.mpr ⟨hs0S, hb0⟩
            · exact mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp hsM).1).2, (mem_filter.mp hsM).2.2⟩
          have hs0n : s0 ∉ Mb := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
          have h1 := card_le_card hsub; rw [card_insert_of_notMem hs0n] at h1
          have hSsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun s => G.Adj b s)
          have hSeq : S.filter (fun s => G.Adj b s) = G.neighborFinset b ∩ S := by
            ext s; simp [mem_filter, mem_inter, G.mem_neighborFinset, and_comm]
          rw [hSeq] at hSsplit
          have := (hF_degS b hbF).1; omega
      have hrem_pos : 0 < ((S.erase s0) \ (Ma ∪ Mb)).card := by
        have hsub : Ma ∪ Mb ⊆ S.erase s0 := union_subset (filter_subset _ _) (filter_subset _ _)
        rw [Finset.card_sdiff_of_subset hsub, card_erase_of_mem hs0S]
        have := card_union_le Ma Mb; omega
      obtain ⟨s1, hs1_sd⟩ := card_pos.mp hrem_pos
      have hs1S : s1 ∈ S := (mem_erase.mp (mem_sdiff.mp hs1_sd).1).2
      have hs1ne : s1 ≠ s0 := (mem_erase.mp (mem_sdiff.mp hs1_sd).1).1
      have hs1_nMa : s1 ∉ Ma := fun h => (mem_sdiff.mp hs1_sd).2 (mem_union_left Mb h)
      have hs1_nMb : s1 ∉ Mb := fun h => (mem_sdiff.mp hs1_sd).2 (mem_union_right Ma h)
      let D : Finset V := insert s1 (insert s0 ({w0} : Finset V))
      have hD_card : D.card ≤ 3 := by
        have h1 := card_insert_le s1 (insert s0 ({w0} : Finset V))
        have h2 := card_insert_le s0 ({w0} : Finset V)
        rw [card_singleton] at h2; dsimp only [D]; omega
      have hD_conn : IsConnectedSet G D := by
        have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G w0) (mem_singleton_self w0) (hw0_all s0 hs0S).symm
        exact isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self w0)) (hw0_all s1 hs1S).symm
      have hD_dom : IsDomSet G D := fun v => by
        rcases hpart3 v with hvz | hvS | hvW1 | hva | hvb
        · exact ⟨s0, by simp [D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z s0).mpr hzs0)⟩
        · exact ⟨w0, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v w0).mpr (hw0_all v hvS).symm)⟩
        · by_cases h1 : G.Adj s0 v
          · exact ⟨s0, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s0).mpr h1.symm)⟩
          · by_cases h2 : G.Adj s1 v
            · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h2.symm)⟩
            · exfalso
              have hsub : ({s1, s0} : Finset V) ⊆ S.filter (fun s => ¬ G.Adj s v) := fun y hy => by
                rcases mem_insert.mp hy with hy1 | hy'
                · rw [hy1]; exact mem_filter.mpr ⟨hs1S, h2⟩
                · rw [mem_singleton.mp hy']; exact mem_filter.mpr ⟨hs0S, h1⟩
              have hc := card_le_card hsub; rw [card_pair hs1ne] at hc; have := hW1_miss v hvW1; omega
        · rw [hva]
          by_cases h1 : G.Adj a s0
          · exact ⟨s0, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset a s0).mpr h1)⟩
          · have h2 : G.Adj a s1 := by
              by_contra hna; exact hs1_nMa (mem_filter.mpr ⟨mem_erase.mpr ⟨hs1ne, hs1S⟩, h1, hna⟩)
            exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset a s1).mpr h2)⟩
        · rw [hvb]
          by_cases h1 : G.Adj b s0
          · exact ⟨s0, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset b s0).mpr h1)⟩
          · have h2 : G.Adj b s1 := by
              by_contra hnb; exact hs1_nMb (mem_filter.mpr ⟨mem_erase.mpr ⟨hs1ne, hs1S⟩, h1, hnb⟩)
            exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset b s1).mpr h2)⟩
      have hls := ls_ge_of_cds G D hD_conn hD_dom
      have hle : (10 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
        exact_mod_cast (show 10 ≤ Fintype.card V - D.card by omega)
      linarith
    · -- `N(z) ∩ S = ∅`!
      push Not at hzs
      by_cases hab_adj : G.Adj a b
      · -- **`G.Adj a b`**:
        -- Helper: if `G.Adj z x` with `{x, y} = {a, b}`, then `(S, W1)` satisfies bipartite Ore ⇒ `z - x - y - (S ∪ W1)`.
        have htrace_zF : ∀ x y : V, (x = a ∧ y = b) ∨ (x = b ∧ y = a) → G.Adj z x → IsTraceable G := by
          intro x y hxy hzx
          have hxF : x ∈ fib i0 := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have hyF : y ∈ fib i0 := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have hxy_adj : G.Adj x y := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hab_adj; exact hab_adj.symm
          have hxy_ne : x ≠ y := hxy_adj.ne
          have hW1nZ_ge2 : 2 ≤ (W1 \ G.neighborFinset z).card := by
            have h1 : W1 \ G.neighborFinset z = W1 \ (W1 ∩ G.neighborFinset z) := by ext v; simp
            rw [h1, Finset.card_sdiff_of_subset inter_subset_left]
            have hxW1 : x ∉ W1 := fun h => (Finset.disjoint_left.mp hdisj_F_W1) hxF h
            have hsub : insert x (W1 ∩ G.neighborFinset z) ⊆ G.neighborFinset z := by
              intro v hv; rcases mem_insert.mp hv with hvx | hv'
              · rw [hvx]; exact (G.mem_neighborFinset z x).mpr hzx
              · exact (mem_inter.mp hv').2
            have h2 := card_le_card hsub
            rw [card_insert_of_notMem (fun h => hxW1 (mem_inter.mp h).1), G.card_neighborFinset_eq_degree] at h2
            omega
          have hore_bp : ∀ s ∈ S, ∀ w ∈ W1, ¬ G.Adj s w →
              6 ≤ (G.neighborFinset s ∩ W1).card + (G.neighborFinset w ∩ S).card := fun s hs w hw _ => by
            have hsub : W1 \ G.neighborFinset z ⊆ G.neighborFinset s ∩ W1 := fun v hv =>
              mem_inter.mpr ⟨(G.mem_neighborFinset s v).mpr
                (hW1_full v (mem_sdiff.mp hv).1 (fun h => (mem_sdiff.mp hv).2 ((G.mem_neighborFinset z v).mpr h)) s hs).symm,
                (mem_sdiff.mp hv).1⟩
            have := hW1_degS w hw; have := card_le_card hsub; omega
          obtain ⟨fx, fy, hfx_inj, hfy_inj, hfx_S, hfy_W1, hstep1, hstep2⟩ :=
            bipartite_hamCycle_of_ore G S W1 hdisj_SW1 (by omega) hScard hW1_5 hore_bp
          have hfx_surj : Function.Surjective (fun i : Fin 5 => (⟨fx i, hfx_S i⟩ : (S : Set V))) := by
            have hcard_eq : Fintype.card (Fin 5) = Fintype.card (S : Set V) :=
              (Fintype.card_fin 5).trans (hScard.symm.trans (Fintype.card_coe S).symm)
            exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h => hfx_inj (congrArg Subtype.val h), hcard_eq⟩).2
          obtain ⟨s0, hs0⟩ := card_pos.mp (by have := (hF_degS y hyF).1; omega : 0 < (G.neighborFinset y ∩ S).card)
          obtain ⟨r, hr⟩ := hfx_surj ⟨s0, (mem_inter.mp hs0).2⟩
          have hfxr : fx r = s0 := congrArg Subtype.val hr
          obtain ⟨P, hP0, _, hPSW1⟩ :=
            bipartiteCycle_path_xy G S W1 hdisj_SW1 (by omega) fx fy hfx_inj hfy_inj hfx_S hfy_W1 hstep1 hstep2 r
          have hSW1_notF : ∀ v ∈ S ∪ W1, v ≠ x ∧ v ≠ y ∧ v ≠ z := fun v hv => by
            rcases mem_union.mp hv with hvS | hvW
            · exact ⟨fun h => (Finset.disjoint_left.mp hdisj_F_zS) hxF (mem_insert_of_mem (h ▸ hvS)),
                     fun h => (Finset.disjoint_left.mp hdisj_F_zS) hyF (mem_insert_of_mem (h ▸ hvS)),
                     fun h => hzS (h ▸ hvS)⟩
            · exact ⟨fun h => (Finset.disjoint_left.mp hdisj_F_W1) hxF (h ▸ hvW),
                     fun h => (Finset.disjoint_left.mp hdisj_F_W1) hyF (h ▸ hvW),
                     fun h => hzW1 (h ▸ hvW)⟩
          let Q1 := P.consHead y (fun i => (hSW1_notF (P.f i) (hPSW1 i)).2.1)
            (by rw [hP0, hfxr]; exact (G.mem_neighborFinset y s0).mp (mem_inter.mp hs0).1)
          let Q2 := Q1.consHead x (fun i h => by
            dsimp only [Q1, PathVec.consHead] at h; split_ifs at h
            · exact hxy_ne.symm h
            · exact (hSW1_notF _ (hPSW1 _)).1 h)
            (by simp [Q1, PathVec.consHead]; exact hxy_adj)
          let Q3 := Q2.consHead z (fun i h => by
            dsimp only [Q2, Q1, PathVec.consHead] at h; split_ifs at h
            · exact (Finset.disjoint_left.mp hdisj_F_zS) hxF (h ▸ mem_insert_self z S)
            · exact (Finset.disjoint_left.mp hdisj_F_zS) hyF (h ▸ mem_insert_self z S)
            · exact (hSW1_notF _ (hPSW1 _)).2.2 h)
            (by simp [Q2, PathVec.consHead]; exact hzx)
          exact isTraceable_of_pathVec_card G Q3 (by omega)
        by_cases hza : G.Adj z a
        · exact htrace_zF a b (Or.inl ⟨rfl, rfl⟩) hza
        · by_cases hzb : G.Adj z b
          · exact htrace_zF b a (Or.inr ⟨rfl, rfl⟩) hzb
          · -- `N(z) ⊆ W1`! Both `a` and `b` have `≥ 4` neighbors in `S`.
            have ha_degS4 : 4 ≤ (G.neighborFinset a ∩ S).card := (hF_degS a haF).2.1 hza
            have hzw1 : ∃ w1 ∈ W1, G.Adj z w1 := by
              obtain ⟨p⟩ := hConn z w0
              cases p with
              | nil => exact absurd hw0W hzW1
              | cons hzx _ =>
                rename_i x _
                rcases hpart3 x with rfl | hxS | hxW | rfl | rfl
                · exact absurd hzx G.irrefl
                · exact absurd hzx (hzs x hxS)
                · exact ⟨x, hxW, hzx⟩
                · exact absurd hzx hza
                · exact absurd hzx hzb
            obtain ⟨w1, hw1W, hzw1_adj⟩ := hzw1
            by_cases hall2 : ∀ s ∈ S, 2 ≤ (G.neighborFinset s ∩ W1).card
            · -- `(S, W1)` satisfies bipartite Ore! Unroll from `w1` in either direction to end at `s ∈ N(a) ∩ S`, then append `a - b`!
              have hore_bp : ∀ s ∈ S, ∀ w ∈ W1, ¬ G.Adj s w →
                  6 ≤ (G.neighborFinset s ∩ W1).card + (G.neighborFinset w ∩ S).card := fun s hs w hw _ => by
                have := hall2 s hs; have := hW1_degS w hw; omega
              obtain ⟨fx, fy, hfx_inj, hfy_inj, hfx_S, hfy_W1, hstep1, hstep2⟩ :=
                bipartite_hamCycle_of_ore G S W1 hdisj_SW1 (by omega) hScard hW1_5 hore_bp
              have hfy_surj : Function.Surjective (fun i : Fin 5 => (⟨fy i, hfy_W1 i⟩ : (W1 : Set V))) := by
                have hcard_eq : Fintype.card (Fin 5) = Fintype.card (W1 : Set V) :=
                  (Fintype.card_fin 5).trans (hW1_5.symm.trans (Fintype.card_coe W1).symm)
                exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h => hfy_inj (congrArg Subtype.val h), hcard_eq⟩).2
              obtain ⟨r, hr⟩ := hfy_surj ⟨w1, hw1W⟩
              have hfyr : fy r = w1 := congrArg Subtype.val hr
              let r' : Fin 5 := ⟨(r.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩
              have hrr' : r ≠ r' := by
                intro heq
                have := congrArg Fin.val heq; dsimp only [r'] at this
                have hr5 := r.2; omega
              have hfx_ne : fx r ≠ fx r' := fun h => hrr' (hfx_inj h)
              have hSW1_not : ∀ v ∈ S ∪ W1, v ≠ a ∧ v ≠ b ∧ v ≠ z := fun v hv => by
                rcases mem_union.mp hv with hvS | hvW
                · exact ⟨fun h => haS (h ▸ hvS), fun h => hbS (h ▸ hvS), fun h => hzS (h ▸ hvS)⟩
                · exact ⟨fun h => haW1 (h ▸ hvW), fun h => hbW1 (h ▸ hvW), fun h => hzW1 (h ▸ hvW)⟩
              have hclose_P : ∀ P : PathVec G 9, P.f 0 = w1 → G.Adj (P.f (Fin.last 9)) a →
                  (∀ i, P.f i ∈ S ∪ W1) → IsTraceable G := by
                intro P hP0 hPa hPSW1
                let Q1 := P.consHead z (fun i => (hSW1_not (P.f i) (hPSW1 i)).2.2) (hP0 ▸ hzw1_adj)
                have hQ1l : Q1.f (Fin.last 10) = P.f (Fin.last 9) := by
                  dsimp only [Q1, PathVec.consHead]
                  have hnz : ¬ ((Fin.last 10).1 = 0) := by simp
                  simp only [hnz, ↓reduceDIte]; rfl
                let Q2 := Q1.snocTail a (fun i h => by
                  dsimp only [Q1, PathVec.consHead] at h; split_ifs at h
                  · exact haz.symm h
                  · exact (hSW1_not _ (hPSW1 _)).1 h) (hQ1l ▸ hPa)
                let Q3 := Q2.snocTail b (fun i h => by
                  dsimp only [Q2, Q1, PathVec.snocTail, PathVec.consHead] at h; split_ifs at h
                  · exact hbz.symm h
                  · exact (hSW1_not _ (hPSW1 _)).2.1 h
                  · exact hab h) (by simp [Q2, PathVec.snocTail]; exact hab_adj)
                exact isTraceable_of_pathVec_card G Q3 (by omega)
              by_cases ha_r : G.Adj (fx r) a
              · obtain ⟨P, hP0, hPl, hPSW1⟩ :=
                  bipartiteCycle_path_yx G S W1 hdisj_SW1 (by omega) fx fy hfx_inj hfy_inj hfx_S hfy_W1 hstep1 hstep2 r
                exact hclose_P P (hP0.trans hfyr) (hPl ▸ ha_r) hPSW1
              · have ha_r' : G.Adj (fx r') a := by
                  by_contra hna
                  have hsub : ({fx r, fx r'} : Finset V) ⊆ S.filter (fun s => ¬ G.Adj a s) := fun s hs => by
                    rcases mem_insert.mp hs with rfl | hs'
                    · exact mem_filter.mpr ⟨hfx_S r, fun h => ha_r h.symm⟩
                    · rw [mem_singleton.mp hs']; exact mem_filter.mpr ⟨hfx_S r', fun h => hna h.symm⟩
                  have h1 := card_le_card hsub; rw [card_pair hfx_ne] at h1
                  have hSsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun s => G.Adj a s)
                  have hSeq : S.filter (fun s => G.Adj a s) = G.neighborFinset a ∩ S := by
                    ext s; simp [mem_filter, mem_inter, G.mem_neighborFinset, and_comm]
                  rw [hSeq] at hSsplit; omega
                obtain ⟨P0, hP0_0, hP0_l, hP0_SW1⟩ :=
                  bipartiteCycle_path_xy G S W1 hdisj_SW1 (by omega) fx fy hfx_inj hfy_inj hfx_S hfy_W1 hstep1 hstep2 r'
                have hidx : (⟨(r'.1 + 4) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = r := by
                  apply Fin.ext; dsimp only [r']; have hr5 := r.2; omega
                have hP0_l' : P0.f (Fin.last 9) = w1 := by rw [hP0_l, hidx, hfyr]
                exact hclose_P P0.reverse (by rw [PathVec.reverse_zero, hP0_l'])
                  (by rw [PathVec.reverse_last, hP0_0]; exact ha_r')
                  (fun i => hP0_SW1 _)
            · -- Some `s0 ∈ S` has `|N(s0) ∩ W1| ≤ 1`: `W1 \ N(z) = {w0}`, `|W1 ∩ N(z)| = 4`,
              -- `S \ {s0}` is completely joined to `W1`! Explicit 13-vertex path!
              push Not at hall2
              obtain ⟨s0, hs0S, hs0_le1⟩ := hall2
              have hW1nZ_eq : W1 \ G.neighborFinset z = {w0} := by
                have hsub : W1 \ G.neighborFinset z ⊆ G.neighborFinset s0 ∩ W1 := fun v hv =>
                  mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr
                    (hW1_full v (mem_sdiff.mp hv).1 (fun h => (mem_sdiff.mp hv).2 ((G.mem_neighborFinset z v).mpr h)) s0 hs0S).symm,
                    (mem_sdiff.mp hv).1⟩
                have hc1 : (W1 \ G.neighborFinset z).card = 1 := by
                  have := card_le_card hsub; omega
                have hsub0 : ({w0} : Finset V) ⊆ W1 \ G.neighborFinset z := singleton_subset_iff.mpr hw0_sd
                exact (Finset.eq_of_subset_of_card_le hsub0 (by rw [card_singleton]; omega)).symm
              have hW1z_eq : W1 ∩ G.neighborFinset z = W1.erase w0 := by
                ext v; simp only [mem_inter, G.mem_neighborFinset, mem_erase]
                constructor
                · rintro ⟨hvW, hzv⟩
                  exact ⟨fun h => hw0nz (h ▸ hzv), hvW⟩
                · rintro ⟨hvne, hvW⟩
                  refine ⟨hvW, ?_⟩
                  by_contra hnz
                  have hm : v ∈ W1 \ G.neighborFinset z := mem_sdiff.mpr ⟨hvW, fun h => hnz ((G.mem_neighborFinset z v).mp h)⟩
                  rw [hW1nZ_eq, mem_singleton] at hm; exact hvne hm
              have hW1z_card : (W1.erase w0).card = 4 := by rw [card_erase_of_mem hw0W]; omega
              -- `s0` is adj to `w0`, hence `s0` is NOT adj to any `u ∈ W1.erase w0`.
              have hs0_no : ∀ u ∈ W1.erase w0, ¬ G.Adj s0 u := fun u hu hsu => by
                have hpair : ({w0, u} : Finset V) ⊆ G.neighborFinset s0 ∩ W1 := fun v hv => by
                  rcases mem_insert.mp hv with hvw0 | hv'
                  · rw [hvw0]; exact mem_inter.mpr ⟨(G.mem_neighborFinset s0 w0).mpr (hw0_all s0 hs0S).symm, hw0W⟩
                  · rw [mem_singleton.mp hv']
                    exact mem_inter.mpr ⟨(G.mem_neighborFinset s0 u).mpr hsu, (mem_erase.mp hu).2⟩
                have h1 := card_le_card hpair; rw [card_pair (mem_erase.mp hu).1.symm] at h1; omega
              -- Therefore every `s ∈ S.erase s0` is adjacent to ALL of `W1`!
              have hSrest_full : ∀ s ∈ S.erase s0, ∀ u ∈ W1, G.Adj s u := fun s hs u hu => by
                by_cases huw0 : u = w0
                · rw [huw0]; exact (hw0_all s (mem_erase.mp hs).2).symm
                · by_contra hna
                  have hpair : ({s0, s} : Finset V) ⊆ S.filter (fun x => ¬ G.Adj x u) := fun x hx => by
                    rcases mem_insert.mp hx with rfl | hx'
                    · exact mem_filter.mpr ⟨hs0S, hs0_no u (mem_erase.mpr ⟨huw0, hu⟩)⟩
                    · rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨(mem_erase.mp hs).2, hna⟩
                  have h1 := card_le_card hpair; rw [card_pair (mem_erase.mp hs).1.symm] at h1
                  have := hW1_miss u hu; omega
              -- Pick `s4 ∈ N(a) ∩ (S.erase s0)` (since `|N(a) ∩ S| ≥ 4`).
              have hs4_pos : 0 < ((G.neighborFinset a ∩ S).erase s0).card := by
                by_cases hm : s0 ∈ G.neighborFinset a ∩ S
                · rw [card_erase_of_mem hm]; omega
                · rw [erase_eq_of_notMem hm]; omega
              obtain ⟨s4, hs4_mem⟩ := card_pos.mp hs4_pos
              have hs4ne0 : s4 ≠ s0 := (mem_erase.mp hs4_mem).1
              have hs4a : G.Adj s4 a := ((G.mem_neighborFinset a s4).mp (mem_inter.mp (mem_erase.mp hs4_mem).2).1).symm
              have hs4S : s4 ∈ S := (mem_inter.mp (mem_erase.mp hs4_mem).2).2
              have hs4_er : s4 ∈ S.erase s0 := mem_erase.mpr ⟨hs4ne0, hs4S⟩
              have hS3_card : ((S.erase s0).erase s4).card = 3 := by
                rw [card_erase_of_mem hs4_er, card_erase_of_mem hs0S]; omega
              obtain ⟨s1, s2, s3, hs12, hs13, hs23, hS3eq⟩ := Finset.card_eq_three.mp hS3_card
              have hs1_in : s1 ∈ (S.erase s0).erase s4 := by rw [hS3eq]; simp
              have hs2_in : s2 ∈ (S.erase s0).erase s4 := by rw [hS3eq]; simp
              have hs3_in : s3 ∈ (S.erase s0).erase s4 := by rw [hS3eq]; simp
              have hs1_er : s1 ∈ S.erase s0 := (mem_erase.mp hs1_in).2
              have hs2_er : s2 ∈ S.erase s0 := (mem_erase.mp hs2_in).2
              have hs3_er : s3 ∈ S.erase s0 := (mem_erase.mp hs3_in).2
              have hs1S : s1 ∈ S := (mem_erase.mp hs1_er).2
              have hs2S : s2 ∈ S := (mem_erase.mp hs2_er).2
              have hs3S : s3 ∈ S := (mem_erase.mp hs3_er).2
              have hs01 : s0 ≠ s1 := (mem_erase.mp hs1_er).1.symm
              have hs02 : s0 ≠ s2 := (mem_erase.mp hs2_er).1.symm
              have hs03 : s0 ≠ s3 := (mem_erase.mp hs3_er).1.symm
              have hs14 : s1 ≠ s4 := (mem_erase.mp hs1_in).1
              have hs24 : s2 ≠ s4 := (mem_erase.mp hs2_in).1
              have hs34 : s3 ≠ s4 := (mem_erase.mp hs3_in).1
              obtain ⟨u1, u2, u3, u4, hu12, hu13, hu14, hu23, hu24, hu34, hUeq⟩ := exists_card_eq_four_exact hW1z_card
              have hu1e : u1 ∈ W1.erase w0 := by rw [hUeq]; simp
              have hu2e : u2 ∈ W1.erase w0 := by rw [hUeq]; simp
              have hu3e : u3 ∈ W1.erase w0 := by rw [hUeq]; simp
              have hu4e : u4 ∈ W1.erase w0 := by rw [hUeq]; simp
              have hu1W : u1 ∈ W1 := (mem_erase.mp hu1e).2
              have hu2W : u2 ∈ W1 := (mem_erase.mp hu2e).2
              have hu3W : u3 ∈ W1 := (mem_erase.mp hu3e).2
              have hu4W : u4 ∈ W1 := (mem_erase.mp hu4e).2
              have hu3z : G.Adj u3 z := ((G.mem_neighborFinset z u3).mp (mem_inter.mp (hW1z_eq.symm ▸ hu3e)).2).symm
              have hzu4 : G.Adj z u4 := (G.mem_neighborFinset z u4).mp (mem_inter.mp (hW1z_eq.symm ▸ hu4e)).2
              have hne_SW : ∀ s ∈ S, ∀ u ∈ W1, s ≠ u := fun s hs u hu h => (Finset.disjoint_left.mp hdisj_SW1) hs (h ▸ hu)
              have hne_Sz : ∀ s ∈ S, s ≠ z := fun s hs h => hzS (h ▸ hs)
              have hne_Sa : ∀ s ∈ S, s ≠ a := fun s hs h => haS (h ▸ hs)
              have hne_Sb : ∀ s ∈ S, s ≠ b := fun s hs h => hbS (h ▸ hs)
              have hne_Wz : ∀ u ∈ W1, u ≠ z := fun u hu h => hzW1 (h ▸ hu)
              have hne_Wa : ∀ u ∈ W1, u ≠ a := fun u hu h => haW1 (h ▸ hu)
              have hne_Wb : ∀ u ∈ W1, u ≠ b := fun u hu h => hbW1 (h ▸ hu)
              let L : List V := [s0, w0, s1, u1, s2, u2, s3, u3, z, u4, s4, a, b]
              have hLnodup : L.Nodup := by
                simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
                refine ⟨⟨hne_SW s0 hs0S w0 hw0W, hs01, hne_SW s0 hs0S u1 hu1W, hs02, hne_SW s0 hs0S u2 hu2W,
                         hs03, hne_SW s0 hs0S u3 hu3W, hne_Sz s0 hs0S, hne_SW s0 hs0S u4 hu4W, hs4ne0.symm,
                         hne_Sa s0 hs0S, hne_Sb s0 hs0S⟩,
                        ⟨(hne_SW s1 hs1S w0 hw0W).symm, (mem_erase.mp hu1e).1.symm, (hne_SW s2 hs2S w0 hw0W).symm,
                         (mem_erase.mp hu2e).1.symm, (hne_SW s3 hs3S w0 hw0W).symm, (mem_erase.mp hu3e).1.symm,
                         hne_Wz w0 hw0W, (mem_erase.mp hu4e).1.symm, (hne_SW s4 hs4S w0 hw0W).symm,
                         hne_Wa w0 hw0W, hne_Wb w0 hw0W⟩,
                        ⟨hne_SW s1 hs1S u1 hu1W, hs12, hne_SW s1 hs1S u2 hu2W, hs13, hne_SW s1 hs1S u3 hu3W,
                         hne_Sz s1 hs1S, hne_SW s1 hs1S u4 hu4W, hs14, hne_Sa s1 hs1S, hne_Sb s1 hs1S⟩,
                        ⟨(hne_SW s2 hs2S u1 hu1W).symm, hu12, (hne_SW s3 hs3S u1 hu1W).symm, hu13, hne_Wz u1 hu1W,
                         hu14, (hne_SW s4 hs4S u1 hu1W).symm, hne_Wa u1 hu1W, hne_Wb u1 hu1W⟩,
                        ⟨hne_SW s2 hs2S u2 hu2W, hs23, hne_SW s2 hs2S u3 hu3W, hne_Sz s2 hs2S,
                         hne_SW s2 hs2S u4 hu4W, hs24, hne_Sa s2 hs2S, hne_Sb s2 hs2S⟩,
                        ⟨(hne_SW s3 hs3S u2 hu2W).symm, hu23, hne_Wz u2 hu2W, hu24,
                         (hne_SW s4 hs4S u2 hu2W).symm, hne_Wa u2 hu2W, hne_Wb u2 hu2W⟩,
                        ⟨hne_SW s3 hs3S u3 hu3W, hne_Sz s3 hs3S, hne_SW s3 hs3S u4 hu4W, hs34,
                         hne_Sa s3 hs3S, hne_Sb s3 hs3S⟩,
                        ⟨hne_Wz u3 hu3W, hu34, (hne_SW s4 hs4S u3 hu3W).symm, hne_Wa u3 hu3W, hne_Wb u3 hu3W⟩,
                        ⟨(hne_Wz u4 hu4W).symm, (hne_Sz s4 hs4S).symm, haz.symm, hbz.symm⟩,
                        ⟨(hne_SW s4 hs4S u4 hu4W).symm, hne_Wa u4 hu4W, hne_Wb u4 hu4W⟩,
                        ⟨hne_Sa s4 hs4S, hne_Sb s4 hs4S⟩,
                        hab⟩
              have hLchain : L.IsChain G.Adj := by
                simp only [L, List.isChain_cons_cons, List.isChain_singleton, and_true]
                exact ⟨(hw0_all s0 hs0S).symm, hw0_all s1 hs1S,
                       hSrest_full s1 hs1_er u1 hu1W, (hSrest_full s2 hs2_er u1 hu1W).symm,
                       hSrest_full s2 hs2_er u2 hu2W, (hSrest_full s3 hs3_er u2 hu2W).symm,
                       hSrest_full s3 hs3_er u3 hu3W, hu3z, hzu4,
                       (hSrest_full s4 hs4_er u4 hu4W).symm, hs4a, hab_adj⟩
              exact isTraceable_of_list G L (by simp [L]; omega) (by simp [L]) hLnodup hLchain
      · -- **`¬ G.Adj a b`**: `W = W1 ∪ {a, b}` (`|W| = 7`) is an independent set, `N(z) ⊆ W`, CDS `{w1, s*, w0}` of size 3!
        exfalso
        let W : Finset V := W1 ∪ fib i0
        have hW_miss : ∀ w ∈ W, (S.filter (fun s => ¬ G.Adj s w)).card ≤ if G.Adj z w then 1 else 0 := by
          intro w hw
          rcases mem_union.mp hw with hw1 | hwF
          · split_ifs with hzw
            · exact hW1_miss w hw1
            · have : S.filter (fun s => ¬ G.Adj s w) = ∅ :=
                Finset.filter_eq_empty_iff.mpr fun s hs => not_not.mpr (hW1_full w hw1 hzw s hs).symm
              rw [this, card_empty]
          · split_ifs with hzw
            · have hSsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun s => G.Adj s w)
              have hSeq : S.filter (fun s => G.Adj s w) = G.neighborFinset w ∩ S := by
                ext s; simp [mem_filter, mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
              rw [hSeq] at hSsplit
              have := (hF_degS w hwF).2.2.1 hab_adj; omega
            · have : S.filter (fun s => ¬ G.Adj s w) = ∅ :=
                Finset.filter_eq_empty_iff.mpr fun s hs => not_not.mpr ((hF_degS w hwF).2.2.2 hab_adj hzw s hs).symm
              rw [this, card_empty]
        have hsum_lt : ∑ w ∈ W, (S.filter (fun s => ¬ G.Adj s w)).card < S.card := by
          calc ∑ w ∈ W, (S.filter (fun s => ¬ G.Adj s w)).card
              ≤ ∑ w ∈ W, (if G.Adj z w then 1 else 0) := Finset.sum_le_sum hW_miss
            _ = (W.filter (fun w => G.Adj z w)).card := by rw [card_filter]
            _ ≤ (G.neighborFinset z).card := card_le_card fun w hw => (G.mem_neighborFinset z w).mpr (mem_filter.mp hw).2
            _ < S.card := by rw [G.card_neighborFinset_eq_degree]; omega
        obtain ⟨s_star, hsS, hsW⟩ := exists_single_dom_of_sum_lt G S W hsum_lt
        have hzw1 : ∃ w1 ∈ W, G.Adj z w1 := by
          obtain ⟨p⟩ := hConn z w0
          cases p with
          | nil => exact absurd hw0W hzW1
          | cons hzx _ =>
            rename_i x _
            rcases hpart3 x with hxz | hxS | hxW | hxa | hxb
            · exact absurd (hxz ▸ hzx) G.irrefl
            · exact absurd hzx (hzs x hxS)
            · exact ⟨x, mem_union_left _ hxW, hzx⟩
            · exact ⟨a, mem_union_right _ haF, hxa ▸ hzx⟩
            · exact ⟨b, mem_union_right _ hbF, hxb ▸ hzx⟩
        obtain ⟨w1, hw1W, hzw1_adj⟩ := hzw1
        let D : Finset V := insert w1 (insert s_star ({w0} : Finset V))
        have hD_card : D.card ≤ 3 := by
          have h1 := card_insert_le w1 (insert s_star ({w0} : Finset V))
          have h2 := card_insert_le s_star ({w0} : Finset V)
          rw [card_singleton] at h2; dsimp only [D]; omega
        have hD_conn : IsConnectedSet G D := by
          have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G w0) (mem_singleton_self w0)
            (hw0_all s_star hsS).symm
          exact isConnectedSet_insert_of_adj G h1 (mem_insert_self s_star _) (hsW w1 hw1W).symm
        have hD_dom : IsDomSet G D := fun v => by
          rcases hpart3 v with hvz | hvS | hvW1 | hva | hvb
          · exact ⟨w1, by simp [D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z w1).mpr hzw1_adj)⟩
          · exact ⟨w0, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v w0).mpr (hw0_all v hvS).symm)⟩
          · exact ⟨s_star, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s_star).mpr (hsW v (mem_union_left _ hvW1)).symm)⟩
          · exact ⟨s_star, by simp [D], by rw [hva]; exact mem_insert_of_mem ((G.mem_neighborFinset a s_star).mpr (hsW a (mem_union_right _ haF)).symm)⟩
          · exact ⟨s_star, by simp [D], by rw [hvb]; exact mem_insert_of_mem ((G.mem_neighborFinset b s_star).mpr (hsW b (mem_union_right _ hbF)).symm)⟩
        have hls := ls_ge_of_cds G D hD_conn hD_dom
        have hle : (10 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
          exact_mod_cast (show 10 ≤ Fintype.card V - D.card by omega)
        linarith

/-! ### Main Theorem -/

/-- **Unconditional `s = 5, 11 ≤ n ≤ 13` (`Δ ∈ {1, 2, 3}`) closure (0 sorry, 0 custom axioms)** -/
theorem delZ_close_s5_11to13 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hn1 : 11 ≤ Fintype.card V) (hn3 : Fintype.card V ≤ 13)
    (hLs : Ls G < 10) : IsTraceable G := by
  set Δ := Fintype.card V - 10 with hΔ_def
  have hΔ1 : 1 ≤ Δ := by omega
  have hΔ3 : Δ ≤ 3 := by omega
  have hn_eq : Fintype.card V = 2 * 5 + Δ := by omega
  by_cases htough : IsOneTough (G.induce {v : V | v ≠ z})
  · exact delZ_traceable_of_oneTough_le_2s3 G hConn z (s := 5) (Δ := Δ)
      (by omega) hΔ1 hΔ3 (by omega) hrest hn_eq htough
  · unfold IsOneTough at htough; push Not at htough
    obtain ⟨S', hS'_ne, f', hf', hno'⟩ := htough
    let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hzS : z ∉ S := fun h => by
      obtain ⟨⟨x, hx⟩, _, hxeq⟩ := mem_map.mp h; exact hx hxeq
    have hScard_eq : S.card = S'.card := card_map _
    have hS_ne : S.Nonempty := ⟨hS'_ne.choose.1, mem_map.mpr ⟨hS'_ne.choose, hS'_ne.choose_spec, rfl⟩⟩
    have hmem_S : ∀ w : V, (hw : w ≠ z) → (w ∈ S ↔ (⟨w, hw⟩ : {v : V | v ≠ z}) ∈ S') := fun w hw => by
      simp only [S, mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
      exact ⟨fun ⟨a, ha, hmem, heq⟩ => by subst heq; exact hmem, fun h => ⟨w, hw, h, rfl⟩⟩
    let f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1) := fun w =>
      Fin.cast (by omega : S'.card + 1 = S.card + 1)
        (f' ⟨⟨w.1, w.2.1⟩, fun hm => w.2.2 ((hmem_S w.1 w.2.1).mpr hm)⟩)
    have hf : Function.Surjective f := fun i => by
      obtain ⟨⟨⟨v, hv⟩, hvS'⟩, hfv⟩ := hf' (Fin.cast (by omega : S.card + 1 = S'.card + 1) i)
      refine ⟨⟨v, hv, fun hm => hvS' ((hmem_S v hv).mp hm)⟩, ?_⟩
      dsimp only [f]; rw [hfv]; exact Fin.ext (by simp)
    have hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v := fun u v huv => by
      have heq := hno' ⟨⟨u.1, u.2.1⟩, fun hm => u.2.2 ((hmem_S u.1 u.2.1).mpr hm)⟩
        ⟨⟨v.1, v.2.1⟩, fun hm => v.2.2 ((hmem_S v.1 v.2.1).mpr hm)⟩ huv
      dsimp only [f]; rw [heq]
    have hS_ub : S.card ≤ 5 := by
      have hcard_dom : Fintype.card {w : V // w ≠ z ∧ w ∉ S} = Fintype.card V - 1 - S.card := by
        rw [Fintype.card_subtype]
        have heq : (Finset.univ.filter (fun w : V => w ≠ z ∧ w ∉ S)) = Finset.univ \ insert z S := by
          ext w; simp [mem_sdiff, mem_insert, not_or]
        rw [heq, Finset.card_sdiff_of_subset (subset_univ _), card_univ, card_insert_of_notMem hzS]; omega
      have hle := Fintype.card_le_of_surjective f hf
      rw [Fintype.card_fin, hcard_dom] at hle; omega
    have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
    by_cases hk1 : S.card = 1
    · let f2 : {w : V // w ≠ z ∧ w ∉ S} → Fin 2 := fun w => Fin.cast (by omega : S.card + 1 = 2) (f w)
      have hf2 : Function.Surjective f2 := fun i => by
        obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : 2 = S.card + 1) i)
        exact ⟨w, by dsimp only [f2]; rw [hw]; exact Fin.ext (by simp)⟩
      have hno2 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f2 u = f2 v := fun u v huv => by
        dsimp only [f2]; rw [hno u v huv]
      exact delZ_smallDelta_k1_s5 G hConn z hΔ1 hΔ3 (by omega) hrest hdz hLs S hzS hk1 f2 hf2 hno2
    · by_cases hmid : S.card ≤ 3
      · exfalso
        exact delZ_smallDelta_k_mid_absurd_s5 G z hΔ3 (by omega) hrest hdz S hzS (by omega) hmid f hf hno
      · by_cases hk4 : S.card = 4
        · let f5 : {w : V // w ≠ z ∧ w ∉ S} → Fin 5 := fun w => Fin.cast (by omega : S.card + 1 = 5) (f w)
          have hf5 : Function.Surjective f5 := fun i => by
            obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : 5 = S.card + 1) i)
            exact ⟨w, by dsimp only [f5]; rw [hw]; exact Fin.ext (by simp)⟩
          have hno5 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f5 u = f5 v := fun u v huv => by
            dsimp only [f5]; rw [hno u v huv]
          exact delZ_smallDelta_k4_s5 G z hΔ1 hΔ3 (by omega) hrest hdz hLs S hzS hk4 f5 hf5 hno5
        · have hk5 : S.card = 5 := by omega
          let f6 : {w : V // w ≠ z ∧ w ∉ S} → Fin 6 := fun w => Fin.cast (by omega : S.card + 1 = 6) (f w)
          have hf6 : Function.Surjective f6 := fun i => by
            obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : 6 = S.card + 1) i)
            exact ⟨w, by dsimp only [f6]; rw [hw]; exact Fin.ext (by simp)⟩
          have hno6 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f6 u = f6 v := fun u v huv => by
            dsimp only [f6]; rw [hno u v huv]
          exact delZ_smallDelta_k5_s5 G hConn z hΔ1 hΔ3 (by omega) hrest hdz hLs S hzS hk5 f6 hf6 hno6

end WOWII190
