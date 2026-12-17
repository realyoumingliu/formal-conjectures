import WOWII190.DelZ_SmallDelta_S7

/-!
# `DelZ_SmallDelta_S6_NonTough.lean` — Non-1-tough `G - z` closure for `s = 6, 13 ≤ n ≤ 16` (`Δ ∈ {1, 2, 3, 4}`)

Proves `delZ_nonOneTough_s6_13to16`: for connected `G` on `13 ≤ |V| ≤ 16` (`|V| = 12 + Δ`, `1 ≤ Δ ≤ 4`)
with `∀ v ≠ z, 6 ≤ deg(v)`, `deg(z) < 6`, `¬ IsOneTough (G.induce {v : V | v ≠ z})`, and `Ls G < 12`,
`G` is traceable (`IsTraceable G`).

Structure (extracting `S ⊆ V \ {z}` with `1 ≤ S.card ≤ 7` and `f : {w // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)`):
1. `S.card = 1` (`delZ_smallDelta_k1_s6`): `|C0| + |C1| = 10 + Δ ∈ {11..14}`, `5 ≤ |C_i|`.
   - Handles the sole non-Ore-HC case `(|Ca| = 8, |Cb| = 6, Δ = 4)` via `k1_nonOre8_traceable`:
     an 8-cycle on `Ca` either has a consecutive `(z, u)`-bridge or allows arc-insertion between `x` and `y`.
   - Otherwise both `C0, C1` are Ore-HC, closing by `k1_traceable_of_u_empty`, `hglue_diff`, `hglue_zu`,
     `hsingle_absurd` (`D` of size `≤ 4`), and `N(z) = {u}` (`hside_le`).
2. `2 ≤ S.card ≤ 4` (`delZ_smallDelta_k_mid_absurd_s6`): impossible for all `1 ≤ Δ ≤ 4` via `deg(z) < 6`
   (`small.card * (6 - k) ≥ 6 > 5`).
3. `S.card = 5` (`delZ_smallDelta_a0_s6`):
   - `Δ = 1`: bipartite Ore cycle on `(S, W1)` + `R = {rx, ry}` + `z`.
   - `Δ = 2`: `|R| ≤ 4 < 5`, single vertex `x1 ∈ S` dominates `R`, CDS `{w1, x1}`.
   - `Δ = 3`: `|R| * 2 ≤ 12 < 20`, pair `{x1, x2} ⊆ S` dominates `R`, CDS `{w1, x1, x2}`.
   - `Δ = 4`: if `I2.card ≤ 2`, `|R| ≤ 6` (`36 < 40`, pair missing `≤ 1` of `R`, CDS of size `≤ 4`);
     if `3 ≤ I2.card`, max fiber size `≤ 3` (`miss ≤ 2`, `16 < 20`, CDS `{w1, x1, x2}`).
4. `S.card = 6` (`delZ_smallDelta_a1_s6`, `Δ ∈ {2, 3, 4}`):
   - `Δ = 2`: bipartite Ore cycle on `(S, W1.erase z1)` or CDS `{vz, b1}`.
   - `Δ = 3`: `I2 = 0` or `¬ G.Adj rx ry` via `delZ_smallDelta_a1_noedge_absurd_s6`; `G.Adj rx ry` via
     bipartite Ore cycle (`hmatch` or `G.Adj z rx ∨ G.Adj z ry` or `|T| ≥ 4 > |Bz|`) or `¬ hS2` (`D = {x2, x1, w0}`).
   - `Δ = 4`: `hWnZ` (`24 < 30`) or `¬ hWnZ` (`W1 = N(z)` forces `|W1| = 5, |I2| = 2`, fiber size 2,
     `miss ≤ 1`, `8 < 20`).
5. `S.card = 7` (`delZ_smallDelta_a2_s6`, `Δ = 4`):
   - `hNzW, hS3`: bipartite Ore cycle on `(S, W1.erase z1)`.
   - `hNzW, ¬ hS3`: split on `G.Adj z x0` (`|Bz| ≤ 4 ⇒ 8 < 10`) vs `¬ G.Adj z x0` (`|T0| ≥ 3 ⇒ 10 < 15`).
   - `¬ hNzW`: CDS of size `≤ 4`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Case 1: `k = 1` (`S.card = 1`) -/

/-- When `|Ca| = 8, |Cb| = 6` and Ore-HC fails on `Ca`, `Ca` has `x ≠ y` both adjacent to `z` and `u`.
An 8-cycle on `Ca` (from Ore's cycle theorem `4 + 4 ≥ 8`) either has a consecutive `(z, u)`-bridge
or has `w_L, w_R` (cycle neighbors of `x, y`) missing `≤ 1` vertex of `Ca`, giving a Hamiltonian path
in `Ca` from `x` to `y` by splicing the short arc `[1..k-1]` into an edge of the long arc `[0, 7, ..., k]`. -/
private lemma k1_nonOre8_traceable (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) (huz : u ≠ z)
    (hrest : ∀ v : V, v ≠ z → 6 ≤ G.degree v) (hdz : G.degree z < 6)
    (Ca Cb : Finset V) (hza : z ∉ Ca) (hzb : z ∉ Cb) (hua : u ∉ Ca) (hub : u ∉ Cb)
    (hdj : Disjoint Ca Cb) (hp : ∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb)
    (hcs : Ca.card + Cb.card + 2 = Fintype.card V)
    (hnab : ∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b)
    (hCa8 : Ca.card = 8) (hCb6 : Cb.card = 6)
    (hCa_min : ∀ v ∈ Ca, 4 ≤ (G.neighborFinset v ∩ Ca).card)
    (hCb_min : ∀ v ∈ Cb, 4 ≤ (G.neighborFinset v ∩ Cb).card)
    (x y : V) (hxC : x ∈ Ca) (hyC : y ∈ Ca) (hxy : x ≠ y)
    (hzx : G.Adj z x) (hux : G.Adj u x) (hzy : G.Adj z y) (huy : G.Adj u y) :
    IsTraceable G := by
  classical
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
  have hsplice : ∀ (Pa : PathVec G 7), (∀ i, Pa.f i ∈ Ca) →
      G.Adj z (Pa.f 0) → G.Adj u (Pa.f (Fin.last 7)) → IsTraceable G := by
    intro Pa hPaC hza0 hua7
    obtain ⟨ub, hub'⟩ := hUb_ne
    have hubC : ub ∈ Cb := (mem_inter.mp hub').2
    have hadj_ub : G.Adj u ub := (G.mem_neighborFinset u ub).mp (mem_inter.mp hub').1
    obtain ⟨bb, hbb⟩ := card_pos.mp (by rw [card_erase_of_mem hubC]; omega : 0 < (Cb.erase ub).card)
    obtain ⟨Pb, hPb0, _, hPbC⟩ := hHCb ub hubC bb (mem_erase.mp hbb).2 (mem_erase.mp hbb).1.symm
    let Qa := Pa.consHead z (fun i h => hza (h ▸ hPaC i)) hza0
    let Qb := Pb.consHead u (fun i h => hub (h ▸ hPbC i)) (hPb0 ▸ hadj_ub)
    have hQal : Qa.f (Fin.last _) = Pa.f (Fin.last 7) := by
      dsimp only [Qa, PathVec.consHead]
      have hnz : ¬ ((Fin.last (7 + 1)).1 = 0) := by simp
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
    exact isTraceable_of_pathVec_card G (Qa.appendEdge Qb hQdisj (by rw [hQal, hQb0]; exact hua7.symm)) (by omega)
  let H := G.induce (Ca : Set V)
  have hcardH : Fintype.card (Ca : Set V) = 8 := (Fintype.card_coe Ca).trans hCa8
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
  let C : CycleVec H 8 := hcardH ▸ C0
  by_cases hconsec : ∃ r : Fin 8,
      (G.Adj z (C.f r).1 ∧ G.Adj u (C.f (prevIdx r)).1) ∨
      (G.Adj u (C.f r).1 ∧ G.Adj z (C.f (prevIdx r)).1)
  · obtain ⟨r, hr⟩ := hconsec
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
    have hPa0 : Pa.f 0 = (C.f r).1 := by
      dsimp only [Pa, R, CycleVec.rotate]
      exact congrArg (fun k => (C.f k).1) (Fin.ext (by simp [Nat.mod_eq_of_lt r.2]))
    have hPa7 : Pa.f (Fin.last 7) = (C.f (prevIdx r)).1 := by
      dsimp only [Pa, R, CycleVec.rotate, prevIdx]
      exact congrArg (fun k => (C.f k).1) (Fin.ext (by simp [Fin.last]))
    rcases hr with ⟨hzr, hup⟩ | ⟨hur, hzp⟩
    · exact hsplice Pa (fun i => (R.f i).2) (hPa0 ▸ hzr) (hPa7 ▸ hup)
    · exact hsplice Pa.reverse (fun i => (R.f _).2)
        (by rw [PathVec.reverse_zero, hPa7]; exact hzp)
        (by rw [PathVec.reverse_last, hPa0]; exact hur)
  · push Not at hconsec
    have hC_bij : Function.Bijective C.f :=
      (Fintype.bijective_iff_injective_and_card C.f).mpr ⟨C.inj, by rw [Fintype.card_fin, hcardH]⟩
    obtain ⟨ix, hix⟩ := hC_bij.2 ⟨x, hxC⟩
    let R0 : CycleVec H 8 := C.rotate ix
    have hR0_0 : (R0.f 0).1 = x := by
      dsimp only [R0, CycleVec.rotate]
      have heq : (⟨(ix.1 + (0 : Fin 8).1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = ix :=
        Fin.ext (by simp [Nat.mod_eq_of_lt ix.2])
      rw [heq, hix]
    have hR0_bij : Function.Bijective R0.f :=
      (Fintype.bijective_iff_injective_and_card R0.f).mpr ⟨R0.inj, by rw [Fintype.card_fin, hcardH]⟩
    obtain ⟨d, hd⟩ := hR0_bij.2 ⟨y, hyC⟩
    have hdy : (R0.f d).1 = y := congrArg Subtype.val hd
    have hconsec_R0 : ∀ r : Fin 8,
        ¬ (G.Adj z (R0.f r).1 ∧ G.Adj u (R0.f (prevIdx r)).1) ∧
        ¬ (G.Adj u (R0.f r).1 ∧ G.Adj z (R0.f (prevIdx r)).1) := by
      intro r
      let r' : Fin 8 := ⟨(ix.1 + r.1) % 8, Nat.mod_lt _ (by omega)⟩
      have h1 : R0.f r = C.f r' := rfl
      have h2 : R0.f (prevIdx r) = C.f (prevIdx r') := by
        dsimp only [R0, CycleVec.rotate, prevIdx]
        congr 1; apply Fin.ext; dsimp
        have h1' : (ix.1 + (r.1 + 7) % 8) % 8 = (ix.1 + (r.1 + 7)) % 8 := Nat.add_mod_mod _ _ _
        have h2' : ((ix.1 + r.1) % 8 + 7) % 8 = (ix.1 + r.1 + 7) % 8 := Nat.mod_add_mod _ _ _
        rw [h1', h2', Nat.add_assoc]
      rw [h1, h2]
      exact ⟨fun ⟨hz, hu⟩ => (hconsec r').1 hz hu, fun ⟨hu, hz⟩ => (hconsec r').2 hu hz⟩
    have hR0_1_no : ¬ G.Adj z (R0.f 1).1 ∧ ¬ G.Adj u (R0.f 1).1 := by
      have hp0 : prevIdx (1 : Fin 8) = 0 := by decide
      have h := hconsec_R0 1
      rw [hp0, hR0_0] at h
      exact ⟨fun hz => h.1 ⟨hz, hux⟩, fun hu => h.2 ⟨hu, hzx⟩⟩
    have hR0_7_no : ¬ G.Adj z (R0.f 7).1 ∧ ¬ G.Adj u (R0.f 7).1 := by
      have hp7 : prevIdx (0 : Fin 8) = 7 := by decide
      have h := hconsec_R0 0
      rw [hp7, hR0_0] at h
      exact ⟨fun hz => h.2 ⟨hux, hz⟩, fun hu => h.1 ⟨hzx, hu⟩⟩
    have hd0 : d.1 ≠ 0 := fun h => by
      have : (R0.f d).1 = (R0.f 0).1 := congrArg (fun i => (R0.f i).1) (Fin.ext h)
      rw [hdy, hR0_0] at this; exact hxy this.symm
    have hd1 : d.1 ≠ 1 := fun h => by
      have heq : d = 1 := Fin.ext h
      rw [heq] at hdy; exact hR0_1_no.1 (hdy ▸ hzy)
    have hd7 : d.1 ≠ 7 := fun h => by
      have heq : d = 7 := Fin.ext h
      rw [heq] at hdy; exact hR0_7_no.1 (hdy ▸ hzy)
    have hd_lo : 2 ≤ d.1 := by have := d.2; omega
    have hd_hi : d.1 ≤ 6 := by have := d.2; omega
    -- Orient cycle `R0` into `C'` so `y` sits at index `k ∈ {2, 3, 4}` and `x` at `0`.
    let R0_rev : CycleVec H 8 := {
      hm := by decide
      f := fun i => R0.f ⟨(8 - i.1) % 8, Nat.mod_lt _ (by omega)⟩
      inj := fun a b hab => by
        have h1 := congrArg Fin.val (R0.inj hab); dsimp at h1
        have ha := a.2; have hb := b.2
        by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
        · exact Fin.ext (by omega)
        · rw [ha0] at h1; simp only [Nat.sub_zero, Nat.mod_self] at h1
          rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
        · rw [hb0] at h1; simp only [Nat.sub_zero, Nat.mod_self] at h1
          rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
          exact Fin.ext (by omega)
      adj := fun i => by
        have hi := i.2
        have hprev := R0.adj ⟨(8 - (i.1 + 1) % 8) % 8, Nat.mod_lt _ (by omega)⟩
        have hstep : (⟨((8 - (i.1 + 1) % 8) % 8 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) =
            ⟨(8 - i.1) % 8, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp
          rcases (show i.1 = 0 ∨ i.1 = 7 ∨ (1 ≤ i.1 ∧ i.1 ≤ 6) by omega) with h0 | h7 | ⟨h1, h6⟩
          · rw [h0]
          · rw [h7]
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [hstep] at hprev
        exact hprev.symm
    }
    let C' : CycleVec H 8 := if d.1 ≤ 4 then R0 else R0_rev
    let k : ℕ := if d.1 ≤ 4 then d.1 else 8 - d.1
    have hk2 : 2 ≤ k := by dsimp only [k]; split_ifs <;> omega
    have hk4 : k ≤ 4 := by dsimp only [k]; split_ifs <;> omega
    have hC'0 : (C'.f 0).1 = x := by
      dsimp only [C']; split_ifs
      · exact hR0_0
      · change (R0.f ⟨(8 - 0) % 8, _⟩).1 = x
        have heq : (⟨(8 - 0) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = 0 := Fin.ext (by simp)
        rw [heq]; exact hR0_0
    have hC'k : (C'.f ⟨k, by omega⟩).1 = y := by
      dsimp only [C', k]; split_ifs with hle
      · convert hdy using 2
      · change (R0.f ⟨(8 - (8 - d.1)) % 8, _⟩).1 = y
        have heq : (⟨(8 - (8 - d.1)) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = d := by
          apply Fin.ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [heq]; exact hdy
    have hC'1_no : ¬ G.Adj z (C'.f 1).1 ∧ ¬ G.Adj u (C'.f 1).1 := by
      dsimp only [C']; split_ifs
      · exact hR0_1_no
      · have heq : (R0_rev.f 1).1 = (R0.f 7).1 :=
          congrArg (fun i => (R0.f i).1) (Fin.ext (by simp : (8 - 1) % 8 = 7))
        rw [heq]; exact hR0_7_no
    have hC'km1_no : ¬ G.Adj z (C'.f ⟨k - 1, by omega⟩).1 ∧ ¬ G.Adj u (C'.f ⟨k - 1, by omega⟩).1 := by
      dsimp only [C', k]; split_ifs with hle
      · have hp : prevIdx d = ⟨d.1 - 1, by omega⟩ := by
          apply Fin.ext; dsimp [prevIdx]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have h := hconsec_R0 d
        rw [hdy, hp] at h
        exact ⟨fun hz => h.2 ⟨huy, hz⟩, fun hu => h.1 ⟨hzy, hu⟩⟩
      · have hrev : (R0_rev.f ⟨8 - d.1 - 1, by omega⟩).1 = (R0.f ⟨(d.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩).1 := by
          change (R0.f ⟨(8 - (8 - d.1 - 1)) % 8, _⟩).1 = _
          congr 2; apply Fin.ext; dsimp
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hn : prevIdx ⟨(d.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ = d := by
          apply Fin.ext; dsimp [prevIdx]
          have h1' : (d.1 + 1) % 8 + 7 = d.1 + 8 := by rw [Nat.mod_eq_of_lt (by omega)]
          rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h := hconsec_R0 ⟨(d.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩
        rw [hn, hdy] at h
        rw [hrev]
        exact ⟨fun hz => h.1 ⟨hz, huy⟩, fun hu => h.2 ⟨hu, hzy⟩⟩
    have hmiss_le1 : ∀ w ∈ Ca, ¬ G.Adj z w → ¬ G.Adj u w →
        ((Ca.erase w).filter (fun v => ¬ G.Adj w v)).card ≤ 1 := by
      intro w hw hnz hnu
      have hsub : G.neighborFinset w ⊆ Ca.erase w := fun t ht => by
        have hadj := (G.mem_neighborFinset w t).mp ht
        by_cases htz : t = z
        · exact absurd (htz ▸ hadj).symm hnz
        · by_cases htu : t = u
          · exact absurd (htu ▸ hadj).symm hnu
          · rcases hp t htz htu with hta | htb
            · exact mem_erase.mpr ⟨hadj.ne.symm, hta⟩
            · exact absurd hadj (hnab w hw t htb)
      have hdeg := hrest w (fun h => hza (h ▸ hw)); rw [← G.card_neighborFinset_eq_degree] at hdeg
      have hsplit := Finset.card_filter_add_card_filter_not (s := Ca.erase w) (p := fun v => G.Adj w v)
      have hfil : (Ca.erase w).filter (fun v => G.Adj w v) = G.neighborFinset w := by
        ext t; simp only [mem_filter, mem_erase, G.mem_neighborFinset]
        exact ⟨fun h => h.2, fun h => let hm := mem_erase.mp (hsub ((G.mem_neighborFinset w t).mpr h)); ⟨⟨hm.1, hm.2⟩, h⟩⟩
      rw [hfil, card_erase_of_mem hw, hCa8] at hsplit
      omega
    let wL := (C'.f 1).1
    let wR := (C'.f ⟨k - 1, by omega⟩).1
    have hwLC : wL ∈ Ca := (C'.f 1).2
    have hwRC : wR ∈ Ca := (C'.f ⟨k - 1, by omega⟩).2
    have hmL : ((Ca.erase wL).filter (fun v => ¬ G.Adj wL v)).card ≤ 1 :=
      hmiss_le1 wL hwLC hC'1_no.1 hC'1_no.2
    have hmR : ((Ca.erase wR).filter (fun v => ¬ G.Adj wR v)).card ≤ 1 :=
      hmiss_le1 wR hwRC hC'km1_no.1 hC'km1_no.2
    -- Long arc `Q : Fin (8 - k + 1) → Fin 8` backwards from `0` to `k`: `Q t = (8 - t) % 8`.
    let Qidx : Fin (8 - k + 1) → Fin 8 := fun t => ⟨(8 - t.1) % 8, Nat.mod_lt _ (by omega)⟩
    have hQidx_inj : Function.Injective Qidx := fun a b hab => by
      have h1 := congrArg Fin.val hab; dsimp [Qidx] at h1
      have ha := a.2; have hb := b.2
      by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
      · exact Fin.ext (by omega)
      · rw [ha0] at h1; simp only [Nat.sub_zero, Nat.mod_self] at h1
        rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
      · rw [hb0] at h1; simp only [Nat.sub_zero, Nat.mod_self] at h1
        rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
        exact Fin.ext (by omega)
    have hQ_adj : ∀ t : Fin (8 - k), G.Adj (C'.f (Qidx t.castSucc)).1 (C'.f (Qidx t.succ)).1 := by
      intro t
      have ht := t.2
      have hprev := C'.adj (Qidx t.succ)
      have hstep : (⟨((Qidx t.succ).1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = Qidx t.castSucc := by
        apply Fin.ext; dsimp [Qidx]
        by_cases ht0 : t.1 = 0
        · rw [ht0]
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
      rw [hstep] at hprev
      exact hprev.symm
    let Su := (Finset.univ : Finset (Fin (8 - k))).filter (fun t => ¬ G.Adj wL (C'.f (Qidx t.castSucc)).1)
    let Sv := (Finset.univ : Finset (Fin (8 - k))).filter (fun t => ¬ G.Adj wR (C'.f (Qidx t.succ)).1)
    have hSu_le : Su.card ≤ 1 := by
      have himg : Su.image (fun t => (C'.f (Qidx t.castSucc)).1) ⊆
          (Ca.erase wL).filter (fun v => ¬ G.Adj wL v) := by
        intro v hv
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
        have hne_idx : Qidx t.castSucc ≠ 1 := by
          intro h
          have hv1 := congrArg Fin.val h; dsimp [Qidx] at hv1
          have ht := t.2
          by_cases ht0 : t.1 = 0
          · rw [ht0] at hv1; simp at hv1
          · rw [Nat.mod_eq_of_lt (by omega)] at hv1; omega
        have hne_v : (C'.f (Qidx t.castSucc)).1 ≠ wL := fun h => hne_idx (C'.inj (Subtype.ext h))
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne_v, Subtype.coe_prop _⟩, (mem_filter.mp ht).2⟩
      have h1 := card_le_card himg
      rw [card_image_of_injective _ (fun a b h => by
        have hq := C'.inj (Subtype.ext h)
        exact Fin.ext (by simpa using congrArg Fin.val (hQidx_inj hq)))] at h1
      omega
    have hSv_le : Sv.card ≤ 1 := by
      have himg : Sv.image (fun t => (C'.f (Qidx t.succ)).1) ⊆
          (Ca.erase wR).filter (fun v => ¬ G.Adj wR v) := by
        intro v hv
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
        have hne_idx : Qidx t.succ ≠ ⟨k - 1, by omega⟩ := by
          intro h
          have hv1 := congrArg Fin.val h; dsimp [Qidx] at hv1
          have ht := t.2
          rw [Nat.mod_eq_of_lt (by omega)] at hv1; omega
        have hne_v : (C'.f (Qidx t.succ)).1 ≠ wR := fun h => hne_idx (C'.inj (Subtype.ext h))
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne_v, Subtype.coe_prop _⟩, (mem_filter.mp ht).2⟩
      have h1 := card_le_card himg
      rw [card_image_of_injective _ (fun a b h => by
        have hq := C'.inj (Subtype.ext h)
        have h2 := congrArg Fin.val (hQidx_inj hq); dsimp at h2
        exact Fin.ext (by omega))] at h1
      omega
    have hgood_ex : (Finset.univ \ (Su ∪ Sv)).Nonempty := by
      rw [← card_pos, Finset.card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      have := card_union_le Su Sv; omega
    obtain ⟨t0, ht0⟩ := hgood_ex
    have ht0_u : G.Adj wL (C'.f (Qidx t0.castSucc)).1 := by
      by_contra hna
      exact (mem_sdiff.mp ht0).2 (mem_union_left _ (mem_filter.mpr ⟨mem_univ t0, hna⟩))
    have ht0_v : G.Adj wR (C'.f (Qidx t0.succ)).1 := by
      by_contra hna
      exact (mem_sdiff.mp ht0).2 (mem_union_right _ (mem_filter.mpr ⟨mem_univ t0, hna⟩))
    -- Construct the 8-vertex Hamiltonian path in `Ca` from `x` to `y`:
    let idxFn : Fin 8 → Fin 8 := fun i =>
      if h1 : i.1 ≤ t0.1 then Qidx ⟨i.1, by have := t0.2; omega⟩
      else if h2 : i.1 ≤ t0.1 + (k - 1) then ⟨i.1 - t0.1, by have := i.2; omega⟩
      else Qidx ⟨i.1 - (k - 1), by have := i.2; omega⟩
    have hidxFn_inj : Function.Injective idxFn := by
      intro a b hab
      have ht0_lt := t0.2
      have hval := congrArg Fin.val hab
      dsimp only [idxFn] at hval
      split_ifs at hval with ha1 hb1 hb1' ha2 hb2 hb2' ha2' hb2''
      · exact Fin.ext (by simpa using congrArg Fin.val (hQidx_inj (Fin.ext hval)))
      · exfalso; dsimp [Qidx] at hval
        by_cases ha0 : a.1 = 0
        · rw [ha0] at hval; simp at hval; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
      · exfalso
        have hq := hQidx_inj (Fin.ext hval); have hq' := congrArg Fin.val hq; dsimp at hq'; omega
      · exfalso; dsimp [Qidx] at hval
        by_cases hb0 : b.1 = 0
        · rw [hb0] at hval; simp at hval; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
      · dsimp at hval; exact Fin.ext (by have := a.2; have := b.2; omega)
      · exfalso; dsimp [Qidx] at hval
        rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
      · exfalso
        have hq := hQidx_inj (Fin.ext hval); have hq' := congrArg Fin.val hq; dsimp at hq'; omega
      · exfalso; dsimp [Qidx] at hval
        rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
      · have hq := hQidx_inj (Fin.ext hval); have hq' := congrArg Fin.val hq; dsimp at hq'; exact Fin.ext (by omega)
    let Pa : PathVec G 7 := {
      f := fun i => (C'.f (idxFn i)).1
      inj := fun a b hab => hidxFn_inj (C'.inj (Subtype.ext hab))
      adj := fun t => by
        have ht7 := t.2; have ht0_lt := t0.2
        dsimp only [idxFn]
        by_cases h1 : t.1 < t0.1
        · have hle1 : t.castSucc.1 ≤ t0.1 := by simp; omega
          have hle2 : t.succ.1 ≤ t0.1 := by simp; omega
          rw [dif_pos hle1, dif_pos hle2]
          exact hQ_adj ⟨t.1, by omega⟩
        · by_cases h2 : t.1 = t0.1
          · have hle1 : t.castSucc.1 ≤ t0.1 := by simp; omega
            have hgt2 : ¬ t.succ.1 ≤ t0.1 := by simp; omega
            have hle2 : t.succ.1 ≤ t0.1 + (k - 1) := by simp; omega
            rw [dif_pos hle1, dif_neg hgt2, dif_pos hle2]
            have heq1 : (⟨t.castSucc.1, by omega⟩ : Fin (8 - k + 1)) = t0.castSucc := Fin.ext (by simp [h2])
            have heq2 : (⟨t.succ.1 - t0.1, by omega⟩ : Fin 8) = 1 := Fin.ext (by simp [h2])
            rw [heq1, heq2]
            exact ht0_u.symm
          · by_cases h3 : t.1 < t0.1 + (k - 1)
            · have hgt1 : ¬ t.castSucc.1 ≤ t0.1 := by simp; omega
              have hle1 : t.castSucc.1 ≤ t0.1 + (k - 1) := by simp; omega
              have hgt2 : ¬ t.succ.1 ≤ t0.1 := by simp; omega
              have hle2 : t.succ.1 ≤ t0.1 + (k - 1) := by simp; omega
              rw [dif_neg hgt1, dif_pos hle1, dif_neg hgt2, dif_pos hle2]
              have hadj := C'.adj ⟨t.1 - t0.1, by omega⟩
              have hstep : (⟨((t.1 - t0.1) + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) =
                  ⟨t.succ.1 - t0.1, by omega⟩ := by
                apply Fin.ext; simp; rw [Nat.mod_eq_of_lt (by omega)]; omega
              rw [hstep] at hadj; exact hadj
            · by_cases h4 : t.1 = t0.1 + (k - 1)
              · have hgt1 : ¬ t.castSucc.1 ≤ t0.1 := by simp; omega
                have hle1 : t.castSucc.1 ≤ t0.1 + (k - 1) := by simp; omega
                have hgt2 : ¬ t.succ.1 ≤ t0.1 := by simp; omega
                have hgt2' : ¬ t.succ.1 ≤ t0.1 + (k - 1) := by simp; omega
                rw [dif_neg hgt1, dif_pos hle1, dif_neg hgt2, dif_neg hgt2']
                have heq1 : (⟨t.castSucc.1 - t0.1, by omega⟩ : Fin 8) = ⟨k - 1, by omega⟩ := by
                  apply Fin.ext; simp [h4]
                have heq2 : (⟨t.succ.1 - (k - 1), by omega⟩ : Fin (8 - k + 1)) = t0.succ := by
                  apply Fin.ext; simp [h4]; omega
                rw [heq1, heq2]
                exact ht0_v
              · have hgt1 : ¬ t.castSucc.1 ≤ t0.1 := by simp; omega
                have hgt1' : ¬ t.castSucc.1 ≤ t0.1 + (k - 1) := by simp; omega
                have hgt2 : ¬ t.succ.1 ≤ t0.1 := by simp; omega
                have hgt2' : ¬ t.succ.1 ≤ t0.1 + (k - 1) := by simp; omega
                rw [dif_neg hgt1, dif_neg hgt1', dif_neg hgt2, dif_neg hgt2']
                have hadj := hQ_adj ⟨t.1 - (k - 1), by omega⟩
                have h1 : (⟨t.1 - (k - 1), by omega⟩ : Fin (8 - k)).castSucc = ⟨t.castSucc.1 - (k - 1), by omega⟩ :=
                  Fin.ext rfl
                have h2 : (⟨t.1 - (k - 1), by omega⟩ : Fin (8 - k)).succ = ⟨t.succ.1 - (k - 1), by omega⟩ :=
                  Fin.ext (by simp; omega)
                rw [h1, h2] at hadj; exact hadj
    }
    have hPa0 : Pa.f 0 = x := by
      have ht0_ge : (0 : Fin 8).1 ≤ t0.1 := Nat.zero_le _
      dsimp only [Pa, idxFn]; rw [dif_pos ht0_ge]
      have hq0 : Qidx ⟨(0 : Fin 8).1, by omega⟩ = 0 := by apply Fin.ext; simp [Qidx]
      rw [hq0]; exact hC'0
    have hPa7 : Pa.f (Fin.last 7) = y := by
      have ht0_lt := t0.2
      have hgt1 : ¬ (Fin.last 7).1 ≤ t0.1 := by simp [Fin.last]; omega
      have hgt2 : ¬ (Fin.last 7).1 ≤ t0.1 + (k - 1) := by simp [Fin.last]; omega
      dsimp only [Pa, idxFn]; rw [dif_neg hgt1, dif_neg hgt2]
      have hqk : Qidx ⟨(Fin.last 7).1 - (k - 1), by omega⟩ = ⟨k, by omega⟩ := by
        apply Fin.ext; simp [Qidx, Fin.last]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hqk]; exact hC'k
    exact hsplice Pa (fun i => (C'.f (idxFn i)).2) (hPa0 ▸ hzx) (hPa7 ▸ huy)

private lemma delZ_smallDelta_k1_s6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ : ℕ}
    (hΔ1 : 1 ≤ Δ) (hΔ4 : Δ ≤ 4) (hn : Fintype.card V = 12 + Δ)
    (hrest : ∀ v : V, v ≠ z → 6 ≤ G.degree v)
    (hdz : G.degree z < 6) (hLs : Ls G < 12)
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
  have hC0_min : ∀ v ∈ C0, 4 ≤ (G.neighborFinset v ∩ C0).card := by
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
  have hC1_min : ∀ v ∈ C1, 4 ≤ (G.neighborFinset v ∩ C1).card := by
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
  have hC0_ge : 5 ≤ C0.card := by
    obtain ⟨w, hw⟩ := hf 0
    have hwC0 : w.1 ∈ C0 := mem_filter.mpr ⟨mem_univ w.1, w.2, hw⟩
    have hsub : G.neighborFinset w.1 ∩ C0 ⊆ C0.erase w.1 := fun y hy =>
      mem_erase.mpr ⟨((G.mem_neighborFinset w.1 y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
    have h1 := card_le_card hsub; rw [card_erase_of_mem hwC0] at h1
    have := hC0_min w.1 hwC0; omega
  have hC1_ge : 5 ≤ C1.card := by
    obtain ⟨w, hw⟩ := hf 1
    have hwC1 : w.1 ∈ C1 := mem_filter.mpr ⟨mem_univ w.1, w.2, hw⟩
    have hsub : G.neighborFinset w.1 ∩ C1 ⊆ C1.erase w.1 := fun y hy =>
      mem_erase.mpr ⟨((G.mem_neighborFinset w.1 y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
    have h1 := card_le_card hsub; rw [card_erase_of_mem hwC1] at h1
    have := hC1_min w.1 hwC1; omega
  have hHC_or_tr : ∀ (Ca Cb : Finset V),
      z ∉ Ca → z ∉ Cb → u ∉ Ca → u ∉ Cb → Disjoint Ca Cb →
      (∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb) →
      Ca.card + Cb.card + 2 = Fintype.card V →
      (∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b) →
      5 ≤ Ca.card → 5 ≤ Cb.card →
      (∀ v ∈ Ca, 4 ≤ (G.neighborFinset v ∩ Ca).card) →
      (∀ v ∈ Cb, 4 ≤ (G.neighborFinset v ∩ Cb).card) →
      IsTraceable G ∨ (∀ a ∈ Ca, ∀ b ∈ Ca, a ≠ b →
        ∃ P : PathVec G (Ca.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Ca) := by
    intro Ca Cb hza hzb hua hub hdj hp hcs hnab hCa_ge hCb_ge hCa_min hCb_min
    by_cases hore : ∀ x ∈ Ca, ∀ y ∈ Ca, x ≠ y → ¬ G.Adj x y →
        Ca.card + 1 ≤ (G.neighborFinset x ∩ Ca).card + (G.neighborFinset y ∩ Ca).card
    · exact Or.inr (fun a ha b hb hab => hamPath_in_finset_of_ore G Ca (by omega) hore ha hb hab)
    · left
      push Not at hore
      obtain ⟨x, hxC, y, hyC, hxy, _, hsum_lt⟩ := hore
      have hx4 : (G.neighborFinset x ∩ Ca).card ≥ 4 := hCa_min x hxC
      have hy4 : (G.neighborFinset y ∩ Ca).card ≥ 4 := hCa_min y hyC
      have hCa_ge8 : 8 ≤ Ca.card := by omega
      have hCb_ne5 : Cb.card ≠ 5 := by
        intro hCb5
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
        have hCa_min5 : ∀ v ∈ Ca, 5 ≤ (G.neighborFinset v ∩ Ca).card := fun v hv => by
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
        have := hCa_min5 x hxC; have := hCa_min5 y hyC; omega
      have hCa8 : Ca.card = 8 := by omega
      have hCb6 : Cb.card = 6 := by omega
      have hboth_zu : ∀ v ∈ Ca, (G.neighborFinset v ∩ Ca).card = 4 → G.Adj z v ∧ G.Adj u v := by
        intro v hv h4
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
      exact k1_nonOre8_traceable G z u huz hrest hdz Ca Cb hza hzb hua hub hdj hp hcs hnab hCa8 hCb6
        hCa_min hCb_min x y hxC hyC hxy hzx hux hzy huy
  rcases hHC_or_tr C0 C1 hz0 hz1 hu0 hu1 hdisj hpart hcard_sum hno01 hC0_ge hC1_ge hC0_min hC1_min with htr | hHC0
  · exact htr
  rcases hHC_or_tr C1 C0 hz1 hz0 hu1 hu0 hdisj.symm (fun v hvz hvu => (hpart v hvz hvu).symm)
      (by omega) (fun a ha b hb h => hno01 b hb a ha h.symm) hC1_ge hC0_ge hC1_min hC0_min with htr | hHC1
  · exact htr
  let U0 := G.neighborFinset u ∩ C0
  let U1 := G.neighborFinset u ∩ C1
  have hu_sum : 5 ≤ U0.card + U1.card := by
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
      have hsingle_absurd : ∀ (Ca Cb : Finset V) (za : V),
          z ∉ Ca → z ∉ Cb → u ∉ Ca → u ∉ Cb → Disjoint Ca Cb →
          (∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb) →
          Ca.card + Cb.card = 10 + Δ →
          (∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b) →
          5 ≤ Ca.card → 5 ≤ Cb.card →
          za ∈ Ca → G.Adj z za → G.Adj u za →
          (∀ w ∈ Ca, G.Adj z w → w = za) →
          (∀ w ∈ Ca, G.Adj u w → w = za) →
          (∀ w ∈ Cb, ¬ G.Adj z w) → ¬ G.Adj z u → False := by
        intro Ca Cb za hza hzb hua hub hdj hp hcs hnab hCa5 hCb5 hzaC hzza huza hZa hUa hZb hnzu
        let Na := G.neighborFinset za ∩ Ca
        let Ub := G.neighborFinset u ∩ Cb
        have hNa_c : 4 ≤ Na.card := by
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
        have hUb_c : 5 ≤ Ub.card := by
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
        have hCa_ge7 : 7 ≤ Ca.card := by
          have hsub : Na ⊆ Ca.erase za := fun y hy =>
            mem_erase.mpr ⟨((G.mem_neighborFinset za y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
          obtain ⟨w, hw⟩ := card_pos.mp (by have := card_le_card hsub; omega : 0 < (Ca.erase za).card)
          have hwC : w ∈ Ca := (mem_erase.mp hw).2; have hwne : w ≠ za := (mem_erase.mp hw).1
          have hNw : G.neighborFinset w ⊆ Ca.erase w := fun y hy => by
            have hadj : G.Adj w y := (G.mem_neighborFinset w y).mp hy
            by_cases hyz : y = z
            · exact absurd (hZa w hwC (hyz ▸ hadj).symm) hwne
            · by_cases hyu : y = u
              · exact absurd (hUa w hwC (hyu ▸ hadj).symm) hwne
              · rcases hp y hyz hyu with hya | hyb
                · exact mem_erase.mpr ⟨hadj.ne.symm, hya⟩
                · exact absurd hadj (hnab w hwC y hyb)
          have h1 := card_le_card hNw; rw [card_erase_of_mem hwC] at h1
          have hdeg := hrest w (fun h => hza (h ▸ hwC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
        have hCb_ge6 : 6 ≤ Cb.card := by
          have hCb_pos : 0 < Cb.card := by
            have h1 : 0 < Ub.card := by have hh := hUb_c; omega
            exact lt_of_lt_of_le h1 (card_le_card (inter_subset_right : Ub ⊆ Cb))
          obtain ⟨w, hw⟩ := card_pos.mp hCb_pos
          have hNw : G.neighborFinset w ⊆ insert u (Cb.erase w) := fun y hy => by
            have hadj : G.Adj w y := (G.mem_neighborFinset w y).mp hy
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
        let Ba := Ca \ insert za Na
        have hBa_c : Ba.card ≤ 3 := by
          have hsub : insert za Na ⊆ Ca := insert_subset hzaC inter_subset_right
          have hza_n : za ∉ Na := fun h => G.irrefl ((G.mem_neighborFinset za za).mp (mem_inter.mp h).1)
          have hle := card_le_card hsub
          have hsd := Finset.card_sdiff_of_subset hsub
          have hBac : Ba.card = (Ca \ insert za Na).card := rfl
          rw [card_insert_of_notMem hza_n] at hle hsd
          omega
        have hBa_miss : ∀ w ∈ Ba, (Na.filter (fun x => ¬ G.Adj x w)).card ≤ 1 := by
          intro w hw
          have hwC : w ∈ Ca := (mem_sdiff.mp hw).1; have hwn : w ∉ insert za Na := (mem_sdiff.mp hw).2
          have hwne : w ≠ za := fun h => hwn (h ▸ mem_insert_self za Na)
          have hNw : G.neighborFinset w ⊆ Ca.erase w := fun y hy => by
            have hadj : G.Adj w y := (G.mem_neighborFinset w y).mp hy
            by_cases hyz : y = z
            · exact absurd (hZa w hwC (hyz ▸ hadj).symm) hwne
            · by_cases hyu : y = u
              · exact absurd (hUa w hwC (hyu ▸ hadj).symm) hwne
              · rcases hp y hyz hyu with hya | hyb
                · exact mem_erase.mpr ⟨hadj.ne.symm, hya⟩
                · exact absurd hadj (hnab w hwC y hyb)
          have hsub : Na.filter (fun x => ¬ G.Adj x w) ⊆ (Ca.erase w) \ G.neighborFinset w := fun x hx => by
            have hxN : x ∈ Na := (mem_filter.mp hx).1
            have hxne : x ≠ w := fun h => hwn (mem_insert_of_mem (h ▸ hxN))
            exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxne, (inter_subset_right : Na ⊆ Ca) hxN⟩,
              fun hm => (mem_filter.mp hx).2 ((G.mem_neighborFinset w x).mp hm).symm⟩
          have h1 := card_le_card hsub
          rw [Finset.card_sdiff_of_subset hNw, card_erase_of_mem hwC] at h1
          have hdeg := hrest w (fun h => hza (h ▸ hwC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
        obtain ⟨va, hvaNa, hva0⟩ := exists_single_avg G Na Ba (r := 1) (m := 0) hBa_miss (by omega)
        have hva_dom : ∀ w ∈ Ba, G.Adj va w := by
          intro w hw; by_contra hna
          have hpos : 0 < (Ba.filter (fun x => ¬ G.Adj va x)).card := card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, hna⟩⟩
          omega
        by_cases hCb_6 : Cb.card = 6
        · let D : Finset V := insert va (insert u ({za} : Finset V))
          have hD_card : D.card ≤ Δ := by
            have h1 := card_insert_le (a := va) (s := insert u ({za} : Finset V))
            have h2 := card_insert_le (a := u) (s := ({za} : Finset V))
            rw [card_singleton] at h2; dsimp only [D]; omega
          have hD_conn : IsConnectedSet G D := by
            have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G za) (mem_singleton_self za) huza
            exact isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self za))
              ((G.mem_neighborFinset za va).mp (mem_inter.mp hvaNa).1).symm
          have hD_dom : IsDomSet G D := by
            intro v
            by_cases hvz : v = z
            · exact ⟨za, by simp [D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z za).mpr hzza)⟩
            · by_cases hvu : v = u
              · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u _⟩
              · rcases hp v hvz hvu with hva | hvb
                · by_cases hvN : v ∈ insert za Na
                  · rcases mem_insert.mp hvN with hveq | hvN'
                    · exact ⟨za, by simp [D], by rw [hveq]; exact mem_insert_self za _⟩
                    · exact ⟨za, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v za).mpr
                        ((G.mem_neighborFinset za v).mp (mem_inter.mp hvN').1).symm)⟩
                  · exact ⟨va, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v va).mpr (hva_dom v (mem_sdiff.mpr ⟨hva, hvN⟩)).symm)⟩
                · have hvU : v ∈ Ub := by
                    by_contra hvnU
                    have hNw : G.neighborFinset v ⊆ Cb.erase v := fun y hy => by
                      have hadj := (G.mem_neighborFinset v y).mp hy
                      by_cases hyz : y = z
                      · exact absurd (hyz ▸ hadj).symm (hZb v hvb)
                      · by_cases hyu : y = u
                        · exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr (hyu ▸ hadj).symm, hvb⟩) hvnU
                        · rcases hp y hyz hyu with hya | hyb
                          · exact absurd hadj.symm (hnab y hya v hvb)
                          · exact mem_erase.mpr ⟨hadj.ne.symm, hyb⟩
                    have h1 := card_le_card hNw; rw [card_erase_of_mem hvb] at h1
                    have hdeg := hrest v (fun h => hzb (h ▸ hvb)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
                  exact ⟨u, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v u).mpr
                    ((G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1).symm)⟩
          have hls := ls_ge_of_cds G D hD_conn hD_dom
          have hle : (12 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
            exact_mod_cast (show 12 ≤ Fintype.card V - D.card by omega)
          linarith
        · have hCb_7 : Cb.card = 7 := by omega
          have hΔ_4 : Δ = 4 := by omega
          obtain ⟨vb, hvbUb⟩ := card_pos.mp (by omega : 0 < Ub.card)
          let D : Finset V := insert vb (insert va (insert u ({za} : Finset V)))
          have hD_card : D.card ≤ Δ := by
            have h1 := card_insert_le (a := vb) (s := insert va (insert u ({za} : Finset V)))
            have h2 := card_insert_le (a := va) (s := insert u ({za} : Finset V))
            have h3 := card_insert_le (a := u) (s := ({za} : Finset V))
            rw [card_singleton] at h3; dsimp only [D]; omega
          have hD_conn : IsConnectedSet G D := by
            have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G za) (mem_singleton_self za) huza
            have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self za))
              ((G.mem_neighborFinset za va).mp (mem_inter.mp hvaNa).1).symm
            exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_self u {za}))
              ((G.mem_neighborFinset u vb).mp (mem_inter.mp hvbUb).1).symm
          have hD_dom : IsDomSet G D := by
            intro v
            by_cases hvz : v = z
            · exact ⟨za, by simp [D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z za).mpr hzza)⟩
            · by_cases hvu : v = u
              · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u _⟩
              · rcases hp v hvz hvu with hva | hvb
                · by_cases hvN : v ∈ insert za Na
                  · rcases mem_insert.mp hvN with hveq | hvN'
                    · exact ⟨za, by simp [D], by rw [hveq]; exact mem_insert_self za _⟩
                    · exact ⟨za, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v za).mpr
                        ((G.mem_neighborFinset za v).mp (mem_inter.mp hvN').1).symm)⟩
                  · exact ⟨va, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v va).mpr (hva_dom v (mem_sdiff.mpr ⟨hva, hvN⟩)).symm)⟩
                · by_cases hvU : v ∈ Ub
                  · exact ⟨u, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v u).mpr
                      ((G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1).symm)⟩
                  · have hNw : G.neighborFinset v ⊆ Cb.erase v := fun y hy => by
                      have hadj := (G.mem_neighborFinset v y).mp hy
                      by_cases hyz : y = z
                      · exact absurd (hyz ▸ hadj).symm (hZb v hvb)
                      · by_cases hyu : y = u
                        · exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr (hyu ▸ hadj).symm, hvb⟩) hvU
                        · rcases hp y hyz hyu with hya | hyb
                          · exact absurd hadj.symm (hnab y hya v hvb)
                          · exact mem_erase.mpr ⟨hadj.ne.symm, hyb⟩
                    have hdeg := hrest v (fun h => hzb (h ▸ hvb)); rw [← G.card_neighborFinset_eq_degree] at hdeg
                    have heq := Finset.eq_of_subset_of_card_le hNw (by rw [card_erase_of_mem hvb]; omega)
                    have hvb_in : vb ∈ G.neighborFinset v := by
                      rw [heq]; exact mem_erase.mpr ⟨fun h => hvU (h ▸ hvbUb), (inter_subset_right : Ub ⊆ Cb) hvbUb⟩
                    exact ⟨vb, by simp [D], mem_insert_of_mem hvb_in⟩
          have hls := ls_ge_of_cds G D hD_conn hD_dom
          have hle : (12 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
            exact_mod_cast (show 12 ≤ Fintype.card V - D.card by omega)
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
            · exfalso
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
              have hC0_6 : 6 ≤ C0.card := by
                obtain ⟨w, hw⟩ := hU0_ne; have hwC := (mem_inter.mp hw).2
                have h1 := (card_le_card (hC0_nbr w hwC)).trans (card_insert_le u (C0.erase w))
                rw [card_erase_of_mem hwC] at h1
                have hdeg := hrest w (fun h => hz0 (h ▸ hwC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
              have hC1_6 : 6 ≤ C1.card := by
                obtain ⟨w, hw⟩ := hU1_ne; have hwC := (mem_inter.mp hw).2
                have h1 := (card_le_card (hC1_nbr w hwC)).trans (card_insert_le u (C1.erase w))
                rw [card_erase_of_mem hwC] at h1
                have hdeg := hrest w (fun h => hz1 (h ▸ hwC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
              have hside_le : ∀ (C : Finset V) (a : ℕ), z ∉ C → u ∉ C → C.card = 6 + a → a ≤ 2 →
                  (∀ w ∈ C, G.neighborFinset w ⊆ insert u (C.erase w)) → (G.neighborFinset u ∩ C).Nonempty →
                  ∃ E : Finset V, 2 * E.card ≤ 3 * a ∧ IsConnectedSet G (insert u E) ∧
                    ∀ v ∈ C, ∃ d ∈ insert u E, v = d ∨ G.Adj v d := by
                intro C a hzC huC hCc ha2 hCn hUn
                let U := G.neighborFinset u ∩ C
                rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
                · refine ⟨∅, by simp, ⟨⟨u, mem_insert_self u ∅⟩, fun x hx y hy => by
                    simp only [insert_empty_eq, mem_singleton] at hx hy; rw [hx, hy]; exact rIn_refl G _ (mem_insert_self u ∅)⟩, ?_⟩
                  intro v hvC
                  have hvU : v ∈ U := by
                    by_contra hvnU
                    have hNw : G.neighborFinset v ⊆ C.erase v := fun y hy => by
                      rcases mem_insert.mp (hCn v hvC hy) with hyu | hyC
                      · exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr (hyu ▸ (G.mem_neighborFinset v y).mp hy).symm, hvC⟩) hvnU
                      · exact hyC
                    have h1 := card_le_card hNw; rw [card_erase_of_mem hvC] at h1
                    have hdeg := hrest v (fun h => hzC (h ▸ hvC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
                  exact ⟨u, mem_insert_self u ∅, Or.inr ((G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1).symm⟩
                · obtain ⟨v0, hv0U⟩ := hUn
                  have hv0C : v0 ∈ C := (mem_inter.mp hv0U).2
                  have hconn : IsConnectedSet G (insert u ({v0} : Finset V)) := by
                    have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G u) (mem_singleton_self u)
                      ((G.mem_neighborFinset u v0).mp (mem_inter.mp hv0U).1).symm
                    convert h1 using 1; exact Finset.pair_comm u v0
                  refine ⟨{v0}, by simp, hconn, fun v hvC => ?_⟩
                  by_cases hvU : v ∈ U
                  · exact ⟨u, mem_insert_self u _, Or.inr ((G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1).symm⟩
                  · have hNw : G.neighborFinset v ⊆ C.erase v := fun y hy => by
                      rcases mem_insert.mp (hCn v hvC hy) with hyu | hyC
                      · exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr (hyu ▸ (G.mem_neighborFinset v y).mp hy).symm, hvC⟩) hvU
                      · exact hyC
                    have hdeg := hrest v (fun h => hzC (h ▸ hvC)); rw [← G.card_neighborFinset_eq_degree] at hdeg
                    have heq := Finset.eq_of_subset_of_card_le hNw (by rw [card_erase_of_mem hvC]; omega)
                    have hv0_in : v0 ∈ G.neighborFinset v := by
                      rw [heq]; exact mem_erase.mpr ⟨fun h => hvU (h ▸ hv0U), hv0C⟩
                    exact ⟨v0, mem_insert_of_mem (mem_singleton_self v0), Or.inr ((G.mem_neighborFinset v v0).mp hv0_in)⟩
                · obtain ⟨v0, hv0U⟩ := hUn; have hv0C : v0 ∈ C := (mem_inter.mp hv0U).2
                  let M := (C \ U).filter (fun w => ¬ G.Adj v0 w)
                  have hM_c : M.card ≤ 2 := by
                    have hsub : M ⊆ C \ insert v0 (G.neighborFinset v0 ∩ C) := fun w hw => by
                      have hwC := (mem_sdiff.mp (mem_filter.mp hw).1).1
                      have hwnU := (mem_sdiff.mp (mem_filter.mp hw).1).2
                      have hna := (mem_filter.mp hw).2
                      refine mem_sdiff.mpr ⟨hwC, fun hm => ?_⟩
                      rcases mem_insert.mp hm with hweq | hm'
                      · exact hwnU (hweq ▸ hv0U)
                      · exact hna ((G.mem_neighborFinset v0 w).mp (mem_inter.mp hm').1)
                    have h1 := card_le_card hsub
                    have hsub2 : insert v0 (G.neighborFinset v0 ∩ C) ⊆ C := insert_subset hv0C inter_subset_right
                    have hv0_n : v0 ∉ G.neighborFinset v0 ∩ C := fun h => G.irrefl ((G.mem_neighborFinset v0 v0).mp (mem_inter.mp h).1)
                    have hle2 := card_le_card hsub2; have hsd := Finset.card_sdiff_of_subset hsub2
                    rw [card_insert_of_notMem hv0_n] at hle2 hsd
                    have hNv0 : 5 ≤ (G.neighborFinset v0 ∩ C).card := by
                      have h3 : G.neighborFinset v0 ⊆ insert u (G.neighborFinset v0 ∩ C) := fun y hy => by
                        rcases mem_insert.mp (hCn v0 hv0C hy) with hyu | hyC
                        · rw [hyu]; exact mem_insert_self u _
                        · exact mem_insert_of_mem (mem_inter.mpr ⟨hy, (mem_erase.mp hyC).2⟩)
                      have h4 := (card_le_card h3).trans (card_insert_le u (G.neighborFinset v0 ∩ C))
                      have hdeg := hrest v0 (fun h => hzC (h ▸ hv0C)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
                    omega
                  have hpick_ex : ∀ w ∈ M, ∃ y ∈ G.neighborFinset v0 ∩ C, G.Adj w y := by
                    intro w hw
                    have hwC := (mem_sdiff.mp (mem_filter.mp hw).1).1
                    have hwnU := (mem_sdiff.mp (mem_filter.mp hw).1).2
                    have hNw_sub : G.neighborFinset w ⊆ C := fun y hy => by
                      rcases mem_insert.mp (hCn w hwC hy) with hyu | hyC
                      · exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr (hyu ▸ (G.mem_neighborFinset w y).mp hy).symm, hwC⟩) hwnU
                      · exact (mem_erase.mp hyC).2
                    have hNw_c : 6 ≤ (G.neighborFinset w ∩ C).card := by
                      rw [inter_eq_left.mpr hNw_sub, G.card_neighborFinset_eq_degree]; exact hrest w (fun h => hzC (h ▸ hwC))
                    have hNv0 : 5 ≤ (G.neighborFinset v0 ∩ C).card := by
                      have h3 : G.neighborFinset v0 ⊆ insert u (G.neighborFinset v0 ∩ C) := fun y hy => by
                        rcases mem_insert.mp (hCn v0 hv0C hy) with hyu | hyC
                        · rw [hyu]; exact mem_insert_self u _
                        · exact mem_insert_of_mem (mem_inter.mpr ⟨hy, (mem_erase.mp hyC).2⟩)
                      have h4 := (card_le_card h3).trans (card_insert_le u (G.neighborFinset v0 ∩ C))
                      have hdeg := hrest v0 (fun h => hzC (h ▸ hv0C)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
                    have hinter : 0 < ((G.neighborFinset w ∩ C) ∩ (G.neighborFinset v0 ∩ C)).card := by
                      have hu : (G.neighborFinset w ∩ C) ∪ (G.neighborFinset v0 ∩ C) ⊆ C := union_subset inter_subset_right inter_subset_right
                      have h1 := card_le_card hu; have h2 := card_union_add_card_inter (G.neighborFinset w ∩ C) (G.neighborFinset v0 ∩ C); omega
                    obtain ⟨y, hy⟩ := card_pos.mp hinter
                    exact ⟨y, (mem_inter.mp hy).2, (G.mem_neighborFinset w y).mp (mem_inter.mp (mem_inter.mp hy).1).1⟩
                  let pick : V → V := fun w => if h : w ∈ M then (hpick_ex w h).choose else v0
                  let E : Finset V := insert v0 (M.image pick)
                  have hEc : E.card ≤ 3 := by
                    have h1 := card_insert_le (a := v0) (s := M.image pick)
                    have h2 := card_image_le (s := M) (f := pick); dsimp only [E]; omega
                  have huv0 : IsConnectedSet G ({u, v0} : Finset V) := by
                    have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G u) (mem_singleton_self u)
                      ((G.mem_neighborFinset u v0).mp (mem_inter.mp hv0U).1).symm
                    convert h1 using 1; exact Finset.pair_comm u v0
                  have hconn : IsConnectedSet G (insert u E) := by
                    have hun := isConnectedSet_union_of_each_adj G huv0 (E := M.image pick) fun e he => by
                      obtain ⟨w, hw, rfl⟩ := mem_image.mp he
                      have hy : pick w ∈ G.neighborFinset v0 ∩ C := by dsimp only [pick]; rw [dif_pos hw]; exact (hpick_ex w hw).choose_spec.1
                      exact ⟨v0, by simp, Or.inr ((G.mem_neighborFinset v0 _).mp (mem_inter.mp hy).1).symm⟩
                    have hDeq : insert u E = ({u, v0} ∪ M.image pick) := by
                      ext x; simp only [E, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, or_assoc]
                    rw [hDeq]; exact hun
                  refine ⟨E, by omega, hconn, fun v hvC => ?_⟩
                  by_cases hvU : v ∈ U
                  · exact ⟨u, mem_insert_self u E, Or.inr ((G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1).symm⟩
                  · by_cases ha : G.Adj v0 v
                    · exact ⟨v0, mem_insert_of_mem (mem_insert_self v0 _), Or.inr ha.symm⟩
                    · have hvM : v ∈ M := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvC, hvU⟩, ha⟩
                      have hadj : G.Adj v (pick v) := by dsimp only [pick]; rw [dif_pos hvM]; exact (hpick_ex v hvM).choose_spec.2
                      exact ⟨pick v, mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem pick hvM)), Or.inr hadj⟩
              obtain ⟨E0, hE0c, hE0conn, hE0dom⟩ := hside_le C0 (C0.card - 6) hz0 hu0 (by omega) (by omega) hC0_nbr hU0_ne
              obtain ⟨E1, hE1c, hE1conn, hE1dom⟩ := hside_le C1 (C1.card - 6) hz1 hu1 (by omega) (by omega) hC1_nbr hU1_ne
              let D : Finset V := insert u E0 ∪ insert u E1
              have hD_card : D.card ≤ Δ := by
                have h1 : D = insert u (E0 ∪ E1) := by
                  dsimp only [D]; rw [Finset.insert_union, Finset.union_insert]
                  exact Finset.insert_eq_self.mpr (mem_insert_self u _)
                rw [h1]
                have h2 := card_insert_le (a := u) (s := E0 ∪ E1)
                have h3 := card_union_le E0 E1
                have h4 : 2 * E0.card + 2 * E1.card ≤ 3 * (C0.card - 6) + 3 * (C1.card - 6) := by omega
                have h5 : (C0.card - 6) + (C1.card - 6) = Δ - 2 := by omega
                omega
              have hD_conn : IsConnectedSet G D := by
                refine ⟨⟨u, mem_union_left _ (mem_insert_self u E0)⟩, ?_⟩
                have hreach : ∀ x ∈ D, ReachIn G D x u := fun x hx => by
                  rcases mem_union.mp hx with h0 | h1
                  · obtain ⟨p, hp⟩ := hE0conn.2 x h0 u (mem_insert_self u E0)
                    exact ⟨p, fun w hw => mem_union_left _ (hp w hw)⟩
                  · obtain ⟨p, hp⟩ := hE1conn.2 x h1 u (mem_insert_self u E1)
                    exact ⟨p, fun w hw => mem_union_right _ (hp w hw)⟩
                intro x hx y hy; exact rIn_trans G D (hreach x hx) (rIn_symm G D (hreach y hy))
              have hD_dom : IsDomSet G D := by
                intro v
                by_cases hvz : v = z
                · exact ⟨u, mem_union_left _ (mem_insert_self u E0), by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z u).mpr hadj_zu)⟩
                · by_cases hvu : v = u
                  · exact ⟨u, mem_union_left _ (mem_insert_self u E0), by rw [hvu]; exact mem_insert_self u _⟩
                  · rcases hpart v hvz hvu with hv0 | hv1
                    · obtain ⟨d, hd, h⟩ := hE0dom v hv0
                      rcases h with hveq | hadj
                      · exact ⟨v, mem_union_left _ (hveq ▸ hd), mem_insert_self v _⟩
                      · exact ⟨d, mem_union_left _ hd, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hadj)⟩
                    · obtain ⟨d, hd, h⟩ := hE1dom v hv1
                      rcases h with hveq | hadj
                      · exact ⟨v, mem_union_right _ (hveq ▸ hd), mem_insert_self v _⟩
                      · exact ⟨d, mem_union_right _ hd, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hadj)⟩
              have hls := ls_ge_of_cds G D hD_conn hD_dom
              have hle : (12 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
                exact_mod_cast (show 12 ≤ Fintype.card V - D.card by omega)
              linarith

/-! ### Case 2: `k ∈ {2, 3, 4}` (`2 ≤ S.card ≤ 4`) — impossible for all `1 ≤ Δ ≤ 4` via `G.degree z < 6` -/

private lemma delZ_smallDelta_k_mid_absurd_s6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) {Δ : ℕ} (hΔ4 : Δ ≤ 4) (hn : Fintype.card V = 12 + Δ)
    (hrest : ∀ v : V, v ≠ z → 6 ≤ G.degree v) (hdz : G.degree z < 6)
    (S : Finset V) (hzS : z ∉ S) (hlo : 2 ≤ S.card) (hhi : S.card ≤ 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    False := by
  classical
  let k := S.card
  let m := 6 - k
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
    have hkc : k = S.card := rfl; have hmc : m = 6 - k := rfl; omega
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
  have hsum : ∑ i : Fin (k + 1), (fib i).card = 11 + Δ - k := by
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
    have hkc : k = S.card := rfl; have hmc : m = 6 - k := rfl; omega
  have hsmall_mul : small.card * m ≤ 5 := by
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
  have hmc : m = 6 - k := rfl
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 by omega) with hk2 | hk3 | hk4
  · have hm4 : m = 4 := by omega
    rw [hm4] at hsmall_mul h1 h2
    have hsum' : ∑ i : Fin (k + 1), (fib i).card = 11 + Δ - 2 := by omega
    have hdiff' : (Finset.univ \ small).card = 3 - small.card := by omega
    have hle_sm' : small.card ≤ 3 := by omega
    omega
  · have hm3 : m = 3 := by omega
    rw [hm3] at hsmall_mul h1 h2
    have hsum' : ∑ i : Fin (k + 1), (fib i).card = 11 + Δ - 3 := by omega
    have hdiff' : (Finset.univ \ small).card = 4 - small.card := by omega
    have hle_sm' : small.card ≤ 4 := by omega
    omega
  · have hm2 : m = 2 := by omega
    rw [hm2] at hsmall_mul h1 h2
    have hsum' : ∑ i : Fin (k + 1), (fib i).card = 11 + Δ - 4 := by omega
    have hdiff' : (Finset.univ \ small).card = 5 - small.card := by omega
    have hle_sm' : small.card ≤ 5 := by omega
    omega

/-! ### Case 3: `k = 5` (`a = 0`, `S.card = 5`, `6` fibers) -/

private lemma delZ_smallDelta_a0_s6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) {Δ : ℕ} (hΔ1 : 1 ≤ Δ) (hΔ4 : Δ ≤ 4) (hn : Fintype.card V = 12 + Δ)
    (hrest : ∀ v : V, v ≠ z → 6 ≤ G.degree v)
    (hdz : G.degree z < 6) (hLs : Ls G < 12)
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
  have hunion_eq : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
    ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hwz : w = z
    · exact Or.inr (Or.inl hwz)
    · by_cases hwS : w ∈ S
      · exact Or.inr (Or.inr hwS)
      · exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
  have hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    simp only [mem_biUnion, mem_univ, true_and, fib, mem_filter] at hw1
    obtain ⟨_, ⟨hwz, hwS⟩, _⟩ := hw1
    rcases mem_insert.mp hw2 with hweq | hwS'
    · exact hwz hweq
    · exact hwS hwS'
  have hsum_fib : ∑ i : Fin 6, (fib i).card = 6 + Δ := by
    have h := congrArg Finset.card hunion_eq
    rw [card_union_of_disjoint hdisj_zS, card_biUnion hfib_disj, card_insert_of_notMem hzS, card_univ] at h
    omega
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
  let R : Finset V := I2.biUnion fib
  have hW1_card : W1.card = I1.card := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _))]
    calc ∑ i ∈ I1, (fib i).card = ∑ _i ∈ I1, 1 := Finset.sum_congr rfl fun i hi => (mem_filter.mp hi).2
      _ = I1.card := by rw [sum_const, smul_eq_mul, mul_one]
  have hR_ge : 2 * I2.card ≤ R.card := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _))]
    calc 2 * I2.card = ∑ _i ∈ I2, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ i ∈ I2, (fib i).card := Finset.sum_le_sum fun i hi => (mem_filter.mp hi).2
  have hW1_R_sum : W1.card + R.card = 6 + Δ := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _)), card_biUnion (hfib_disj.subset (subset_univ _)),
        ← Finset.sum_union hI_disj, hI_un]; exact hsum_fib
  have hR_le : R.card ≤ 2 * Δ := by omega
  have hW1_ne : W1.Nonempty := card_pos.mp (by omega)
  have hfib_le : ∀ i : Fin 6, (fib i).card ≤ Δ + 1 := by
    intro i
    have hother : 5 ≤ ∑ j ∈ Finset.univ.erase i, (fib j).card := by
      calc 5 = ∑ _j ∈ Finset.univ.erase i, 1 := by
            rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        _ ≤ _ := Finset.sum_le_sum fun j _ => hfib_ne j
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i)
    have htot : (fib i).card + ∑ j ∈ Finset.univ.erase i, (fib j).card = 6 + Δ := by
      rw [hsplit]; exact hsum_fib
    omega
  have hw1_full : ∀ w ∈ W1, ∀ u ∈ insert z S, G.Adj w u := by
    intro w hw
    simp only [W1, mem_biUnion, I1, mem_filter, mem_univ, true_and] at hw
    obtain ⟨i, hi1, hwi⟩ := hw; obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hwi).2
    have hsub : G.neighborFinset w ⊆ insert z S := fun x hx => by
      have hadj : G.Adj w x := (G.mem_neighborFinset w x).mp hx
      by_cases hxz : x = z
      · rw [hxz]; exact mem_insert_self z S
      · by_cases hxS : x ∈ S
        · exact mem_insert_of_mem hxS
        · exfalso
          have hxi : x ∈ fib i := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩
          have hpair : ({w, x} : Finset V) ⊆ fib i := fun y hy => by
            rcases mem_insert.mp hy with hyeq | hy'
            · rw [hyeq]; exact hwi
            · rw [mem_singleton.mp hy']; exact hxi
          have := card_le_card hpair; rw [card_pair hadj.ne] at this; omega
    have hcard_eq : (G.neighborFinset w).card = (insert z S).card := by
      have h1 := card_le_card hsub; have h2 := hrest w hwz
      rw [← G.card_neighborFinset_eq_degree] at h2; rw [card_insert_of_notMem hzS] at h1 ⊢; omega
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    intro u hu; rw [← heq] at hu; exact (G.mem_neighborFinset w u).mp hu
  have hR_degS : ∀ v ∈ R, 6 - Δ - 1 ≤ (G.neighborFinset v ∩ S).card := by
    intro v hv
    simp only [R, mem_biUnion, I2, mem_filter, mem_univ, true_and] at hv
    obtain ⟨i, _, hvi⟩ := hv; obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hvi).2
    have hsub : G.neighborFinset v ⊆ ((fib i).erase v) ∪ insert z (G.neighborFinset v ∩ S) := fun x hx => by
      have hadj : G.Adj v x := (G.mem_neighborFinset v x).mp hx
      by_cases hxz : x = z
      · rw [hxz]; exact mem_union_right _ (mem_insert_self z _)
      · by_cases hxS : x ∈ S
        · exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩))
        · refine mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, ?_⟩)
          exact mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩
    have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hle := card_le_card hsub; have h1 := card_union_le ((fib i).erase v) (insert z (G.neighborFinset v ∩ S))
    have h2 := card_insert_le (a := z) (s := G.neighborFinset v ∩ S); rw [card_erase_of_mem hvi] at h1
    have h3 := hfib_le i; omega
  by_cases hΔeq1 : Δ = 1
  · have hsum2 : (∑ i ∈ I1, (fib i).card) + (∑ i ∈ I2, (fib i).card) = 6 + Δ := by
      rw [← Finset.sum_union hI_disj, hI_un]; exact hsum_fib
    have h1 : (∑ i ∈ I1, (fib i).card) = I1.card := by
      have hh : (∑ i ∈ I1, (fib i).card) = ∑ _i ∈ I1, (1:ℕ) :=
        Finset.sum_congr rfl fun i hi => (mem_filter.mp hi).2
      rw [hh, Finset.sum_const, smul_eq_mul, mul_one]
    have h2 : (∑ i ∈ I2, (fib i).card) = 2 * I2.card := by
      have hle : (∑ i ∈ I2, (fib i).card) ≤ ∑ _i ∈ I2, (2:ℕ) :=
        Finset.sum_le_sum fun i hi => by have hl := hfib_le i; omega
      have hge : (∑ _i ∈ I2, (2:ℕ)) ≤ ∑ i ∈ I2, (fib i).card :=
        Finset.sum_le_sum fun i hi => (mem_filter.mp hi).2
      have e1 : (∑ _i ∈ I2, (2:ℕ)) = 2 * I2.card := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      omega
    have hkey : I1.card + 2 * I2.card = 6 + Δ := by rw [← h1, ← h2]; exact hsum2
    have hI2_1 : I2.card = 1 := by omega
    have hR_2 : R.card = 2 := by omega
    have hW1_eq : W1.card = 5 := by omega
    obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hI2_1
    have hR_fib : R = fib i0 := by dsimp only [R]; rw [hi0, Finset.singleton_biUnion]
    obtain ⟨rx, ry, hrxry, hR_pair⟩ := Finset.card_eq_two.mp hR_2
    have hrx_R : rx ∈ R := by rw [hR_pair]; simp
    have hry_R : ry ∈ R := by rw [hR_pair]; simp
    have hNz_eq : G.neighborFinset z = W1 := by
      have hsub : W1 ⊆ G.neighborFinset z := fun w hw => (G.mem_neighborFinset z w).mpr (hw1_full w hw z (mem_insert_self z S)).symm
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree]; omega)).symm
    have hrz_not : ∀ r ∈ R, ¬ G.Adj z r := fun r hr hadj => by
      have hrW : r ∈ W1 := hNz_eq ▸ (G.mem_neighborFinset z r).mpr hadj
      simp only [W1, R, mem_biUnion] at hrW hr
      obtain ⟨i1, hi1, hr1⟩ := hrW; obtain ⟨i2, hi2, hr2⟩ := hr
      have hne : i1 ≠ i2 := fun h => (Finset.disjoint_left.mp hI_disj) hi1 (h ▸ hi2)
      exact (Finset.disjoint_left.mp (hfib_disj (mem_univ i1) (mem_univ i2) hne)) hr1 hr2
    have hR_full : ∀ r ∈ R, G.neighborFinset r = (R.erase r) ∪ S := by
      intro r hr
      have hri : r ∈ fib i0 := hR_fib ▸ hr
      obtain ⟨⟨hrz, hrS⟩, hfr⟩ := (mem_filter.mp hri).2
      have hsub : G.neighborFinset r ⊆ (R.erase r) ∪ S := fun x hx => by
        have hadj : G.Adj r x := (G.mem_neighborFinset r x).mp hx
        by_cases hxz : x = z
        · exact absurd (hxz ▸ hadj).symm (hrz_not r hr)
        · by_cases hxS : x ∈ S
          · exact mem_union_right _ hxS
          · refine mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, ?_⟩)
            rw [hR_fib]; exact mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨r, hrz, hrS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfr⟩
      have hdisjRS : Disjoint (R.erase r) S := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have hxR : x ∈ R := (mem_erase.mp hx1).2
        simp only [R, mem_biUnion, fib, mem_filter] at hxR
        obtain ⟨_, _, _, ⟨_, hnS⟩, _⟩ := hxR; exact hnS hx2
      have hdeg := hrest r hrz; rw [← G.card_neighborFinset_eq_degree] at hdeg
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [card_union_of_disjoint hdisjRS, card_erase_of_mem hr]; omega
    have hadj_rxry : G.Adj rx ry := by
      have : ry ∈ (R.erase rx) ∪ S := mem_union_left _ (mem_erase.mpr ⟨hrxry.symm, hry_R⟩)
      rw [← hR_full rx hrx_R] at this; exact (G.mem_neighborFinset rx ry).mp this
    have hadj_ryS : ∀ x ∈ S, G.Adj ry x := fun x hx => by
      have : x ∈ (R.erase ry) ∪ S := mem_union_right _ hx
      rw [← hR_full ry hry_R] at this; exact (G.mem_neighborFinset ry x).mp this
    have hdisjSW1 : Disjoint S W1 := by
      rw [Finset.disjoint_left]; intro x hxS hxW
      simp only [W1, mem_biUnion, fib, mem_filter] at hxW
      obtain ⟨_, _, _, ⟨_, hnS⟩, _⟩ := hxW; exact hnS hxS
    have hore_SW1 : ∀ x ∈ S, ∀ y ∈ W1, ¬ G.Adj x y → 5 + 1 ≤ (G.neighborFinset x ∩ W1).card + (G.neighborFinset y ∩ S).card :=
      fun x hx y hy hna => absurd (hw1_full y hy x (mem_insert_of_mem hx)).symm hna
    obtain ⟨fx, fy, hfx_inj, hfy_inj, hfx_S, hfy_W1, hs1, hs2⟩ :=
      bipartite_hamCycle_of_ore G S W1 hdisjSW1 (k := 5) (by omega) hScard hW1_eq hore_SW1
    obtain ⟨P, hP0, hPl, hPSW⟩ := bipartiteCycle_path_xy G S W1 hdisjSW1 (by omega) fx fy hfx_inj hfy_inj hfx_S hfy_W1 hs1 hs2 ⟨0, by omega⟩
    have hrx_not : ∀ v ∈ S ∪ W1, v ≠ rx := fun v hv h => by
      rcases mem_union.mp hv with hS | hW
      · simp only [R, mem_biUnion, fib, mem_filter] at hrx_R
        obtain ⟨_, _, _, ⟨_, hnS⟩, _⟩ := hrx_R; exact hnS (h ▸ hS)
      · simp only [W1, R, mem_biUnion] at hW hrx_R
        obtain ⟨i1, hi1, hr1⟩ := hW; obtain ⟨i2, hi2, hr2⟩ := hrx_R
        exact (Finset.disjoint_left.mp (hfib_disj (mem_univ i1) (mem_univ i2) (fun he => (Finset.disjoint_left.mp hI_disj) hi1 (he ▸ hi2)))) (h ▸ hr1) hr2
    have hry_not : ∀ v ∈ S ∪ W1, v ≠ ry := fun v hv h => by
      rcases mem_union.mp hv with hS | hW
      · simp only [R, mem_biUnion, fib, mem_filter] at hry_R
        obtain ⟨_, _, _, ⟨_, hnS⟩, _⟩ := hry_R; exact hnS (h ▸ hS)
      · simp only [W1, R, mem_biUnion] at hW hry_R
        obtain ⟨i1, hi1, hr1⟩ := hW; obtain ⟨i2, hi2, hr2⟩ := hry_R
        exact (Finset.disjoint_left.mp (hfib_disj (mem_univ i1) (mem_univ i2) (fun he => (Finset.disjoint_left.mp hI_disj) hi1 (he ▸ hi2)))) (h ▸ hr1) hr2
    have hz_not : ∀ v ∈ S ∪ W1, v ≠ z := fun v hv h => by
      rcases mem_union.mp hv with hS | hW
      · exact hzS (h ▸ hS)
      · simp only [W1, mem_biUnion, fib, mem_filter] at hW
        obtain ⟨_, _, _, ⟨hz, _⟩, _⟩ := hW; exact hz h
    let Q1 := P.consHead ry (fun i => hry_not _ (hPSW i)) (by rw [hP0]; exact hadj_ryS _ (hfx_S _))
    let Q2 := Q1.consHead rx (fun i => by
      dsimp only [Q1, PathVec.consHead]; split_ifs; exact hrxry.symm; exact hrx_not _ (hPSW _))
      (by dsimp only [Q1, PathVec.consHead]; simp; exact hadj_rxry)
    have hQ2l : Q2.f (Fin.last _) = P.f (Fin.last _) := by
      dsimp only [Q2, Q1, PathVec.consHead]
      have h1 : ¬ ((Fin.last (2 * 5 - 1 + 1 + 1)).1 = 0) := by simp
      have h2 : ¬ ((Fin.last (2 * 5 - 1 + 1 + 1)).1 - 1 = 0) := by simp
      simp only [h1, h2, ↓reduceDIte]; congr 1
    let Q3 := Q2.snocTail z (fun i => by
      dsimp only [Q2, Q1, PathVec.consHead]; split_ifs
      · exact fun h => by simp only [R, mem_biUnion, fib, mem_filter] at hrx_R; obtain ⟨_, _, _, ⟨hz, _⟩, _⟩ := hrx_R; exact hz h
      · exact fun h => by simp only [R, mem_biUnion, fib, mem_filter] at hry_R; obtain ⟨_, _, _, ⟨hz, _⟩, _⟩ := hry_R; exact hz h
      · exact hz_not _ (hPSW _))
      (by rw [hQ2l, hPl]; exact hw1_full _ (hfy_W1 _) z (mem_insert_self z S))
    exact isTraceable_of_pathVec_card G Q3 (by omega)
  · exfalso
    have hR_degS_tight : ∀ v ∈ R, 6 - Δ ≤ (G.neighborFinset v ∩ S).card := by
      intro v hv
      have hI2_pos : 1 ≤ I2.card := by
        by_contra h0
        have hI2_eq0 : I2.card = 0 := by omega
        have hI2_emp : I2 = ∅ := Finset.card_eq_zero.mp hI2_eq0
        have hR0 : R.card = 0 := by simp [R, hI2_emp]
        omega
      simp only [R, mem_biUnion, I2, mem_filter, mem_univ, true_and] at hv
      obtain ⟨i, hi2, hvi⟩ := hv; obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hvi).2
      by_cases hI2_one : I2.card = 1
      · have hW1_eq : W1.card = 5 := by omega
        have hNz_eq : G.neighborFinset z = W1 := by
          have hsub : W1 ⊆ G.neighborFinset z := fun w hw =>
            (G.mem_neighborFinset z w).mpr (hw1_full w hw z (mem_insert_self z S)).symm
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree]; omega)).symm
        have hvz_not : ¬ G.Adj v z := fun hadj => by
          have hvW : v ∈ W1 := hNz_eq ▸ (G.mem_neighborFinset z v).mpr hadj.symm
          simp only [W1, mem_biUnion] at hvW
          obtain ⟨j, hj1, hvj⟩ := hvW
          have hiI2 : i ∈ I2 := mem_filter.mpr ⟨mem_univ i, hi2⟩
          have hne : j ≠ i := fun h => (Finset.disjoint_left.mp hI_disj) hj1 (h ▸ hiI2)
          exact (Finset.disjoint_left.mp (hfib_disj (mem_univ j) (mem_univ i) hne)) hvj hvi
        have hsub : G.neighborFinset v ⊆ ((fib i).erase v) ∪ (G.neighborFinset v ∩ S) := fun x hx => by
          have hadj : G.Adj v x := (G.mem_neighborFinset v x).mp hx
          by_cases hxz : x = z
          · exact False.elim (hvz_not (hxz ▸ hadj))
          · by_cases hxS : x ∈ S
            · exact mem_union_right _ (mem_inter.mpr ⟨hx, hxS⟩)
            · refine mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, ?_⟩)
              exact mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩
        have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
        have hle := (card_le_card hsub).trans (card_union_le _ _)
        rw [card_erase_of_mem hvi] at hle
        have h3 := hfib_le i; omega
      · have hiI2 : i ∈ I2 := mem_filter.mpr ⟨mem_univ i, hi2⟩
        obtain ⟨j, hj_er⟩ := card_pos.mp (by rw [card_erase_of_mem hiI2]; omega : 0 < (I2.erase i).card)
        have hji : j ≠ i := (mem_erase.mp hj_er).1
        have hj2 : 2 ≤ (fib j).card := (mem_filter.mp (mem_erase.mp hj_er).2).2
        have hother : 6 ≤ ∑ k ∈ Finset.univ.erase i, (fib k).card := by
          have hj_in : j ∈ Finset.univ.erase i := mem_erase.mpr ⟨hji, mem_univ j⟩
          have hsp := Finset.add_sum_erase (Finset.univ.erase i) (fun k => (fib k).card) hj_in
          have hrest_ge : 4 ≤ ∑ k ∈ (Finset.univ.erase i).erase j, (fib k).card := by
            calc 4 = ∑ _k ∈ (Finset.univ.erase i).erase j, 1 := by
                  rw [sum_const, card_erase_of_mem hj_in, card_erase_of_mem (mem_univ i),
                      card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
              _ ≤ _ := Finset.sum_le_sum fun k _ => hfib_ne k
          omega
        have hsplit := Finset.add_sum_erase Finset.univ (fun k => (fib k).card) (mem_univ i)
        have hfib_i_le : (fib i).card ≤ Δ := by omega
        have hsub : G.neighborFinset v ⊆ ((fib i).erase v) ∪ insert z (G.neighborFinset v ∩ S) := fun x hx => by
          have hadj : G.Adj v x := (G.mem_neighborFinset v x).mp hx
          by_cases hxz : x = z
          · rw [hxz]; exact mem_union_right _ (mem_insert_self z _)
          · by_cases hxS : x ∈ S
            · exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩))
            · refine mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, ?_⟩)
              exact mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩
        have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
        have hle := card_le_card hsub; have h1 := card_union_le ((fib i).erase v) (insert z (G.neighborFinset v ∩ S))
        have h2 := card_insert_le (a := z) (s := G.neighborFinset v ∩ S); rw [card_erase_of_mem hvi] at h1
        omega
    have hmiss_tight : ∀ v ∈ R, (S.filter (fun a => ¬ G.Adj a v)).card ≤ Δ - 1 := by
      intro v hv; have h1 := hR_degS_tight v hv
      have h2 : S.filter (fun a => G.Adj a v) = G.neighborFinset v ∩ S := by
        ext a; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
      have h3 := Finset.card_filter_add_card_filter_not (s := S) (p := fun a => G.Adj a v)
      rw [h2] at h3; omega
    obtain ⟨w1, hw1⟩ := hW1_ne
    have hdom_all : ∀ (X : Finset V), X.Nonempty → X ⊆ S → X.card + (R.filter (fun v => ∀ x ∈ X, ¬ G.Adj x v)).card + 1 ≤ Δ → False := by
      intro X hXne hXS hbound
      let M := R.filter (fun v => ∀ x ∈ X, ¬ G.Adj x v)
      have hMc : M.card = (R.filter (fun v => ∀ x ∈ X, ¬ G.Adj x v)).card := rfl
      have hpick_ex : ∀ v ∈ M, ∃ y ∈ S, G.Adj v y := fun v hv => by
        have hpos : 0 < (G.neighborFinset v ∩ S).card := by have := hR_degS v (mem_filter.mp hv).1; omega
        obtain ⟨y, hy⟩ := card_pos.mp hpos
        exact ⟨y, (mem_inter.mp hy).2, (G.mem_neighborFinset v y).mp (mem_inter.mp hy).1⟩
      obtain ⟨x0, hx0⟩ := hXne
      let pick : V → V := fun v => if h : v ∈ M then (hpick_ex v h).choose else x0
      let D : Finset V := insert w1 (X ∪ M.image pick)
      have hD_card : D.card ≤ Δ := by
        have h1 := card_insert_le (a := w1) (s := X ∪ M.image pick)
        have h2 := card_union_le X (M.image pick)
        have h3 := card_image_le (s := M) (f := pick)
        dsimp only [D]; omega
      have hD_conn : IsConnectedSet G D := by
        have h0 : IsConnectedSet G ({w1} : Finset V) := isConnectedSet_singleton G w1
        have hun := isConnectedSet_union_of_each_adj G h0 (E := X ∪ M.image pick) fun e he => by
          have heS : e ∈ S := by
            rcases mem_union.mp he with heX | heM
            · exact hXS heX
            · obtain ⟨v, hvM, rfl⟩ := mem_image.mp heM
              dsimp only [pick]; rw [dif_pos hvM]; exact (hpick_ex v hvM).choose_spec.1
          exact ⟨w1, mem_singleton_self w1, Or.inr (hw1_full w1 hw1 e (mem_insert_of_mem heS)).symm⟩
        convert hun using 1; ext a; simp [D]
      have hD_dom : IsDomSet G D := by
        intro v
        by_cases hvz : v = z
        · exact ⟨w1, mem_insert_self w1 _, by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z w1).mpr (hw1_full w1 hw1 z (mem_insert_self z S)).symm)⟩
        · by_cases hvS : v ∈ S
          · exact ⟨w1, mem_insert_self w1 _, mem_insert_of_mem ((G.mem_neighborFinset v w1).mpr (hw1_full w1 hw1 v (mem_insert_of_mem hvS)).symm)⟩
          · have hvin : v ∈ W1 ∪ R := by
              have hfib : v ∈ Finset.univ.biUnion fib := by
                have := hunion_eq ▸ mem_univ v
                rcases mem_union.mp this with h1 | h2
                · exact h1
                · exfalso; rcases mem_insert.mp h2 with hveq | hS; exact hvz hveq; exact hvS hS
              obtain ⟨i, _, hvi⟩ := mem_biUnion.mp hfib
              by_cases h1 : (fib i).card = 1
              · exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, h1⟩, hvi⟩)
              · have := hfib_ne i
                exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, by omega⟩, hvi⟩)
            rcases mem_union.mp hvin with hvW1 | hvR
            · exact ⟨x0, mem_insert_of_mem (mem_union_left _ hx0),
                mem_insert_of_mem ((G.mem_neighborFinset v x0).mpr (hw1_full v hvW1 x0 (mem_insert_of_mem (hXS hx0))))⟩
            · by_cases hex : ∃ x ∈ X, G.Adj x v
              · obtain ⟨x, hxX, hxv⟩ := hex
                exact ⟨x, mem_insert_of_mem (mem_union_left _ hxX), mem_insert_of_mem ((G.mem_neighborFinset v x).mpr hxv.symm)⟩
              · push Not at hex
                have hvM : v ∈ M := mem_filter.mpr ⟨hvR, hex⟩
                have hadj : G.Adj v (pick v) := by dsimp only [pick]; rw [dif_pos hvM]; exact (hpick_ex v hvM).choose_spec.2
                exact ⟨pick v, mem_insert_of_mem (mem_union_right _ (mem_image_of_mem pick hvM)),
                  mem_insert_of_mem ((G.mem_neighborFinset v _).mpr hadj)⟩
      have hls := ls_ge_of_cds G D hD_conn hD_dom
      have hle : (12 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
        exact_mod_cast (show 12 ≤ Fintype.card V - D.card by omega)
      linarith
    rcases (show Δ = 2 ∨ Δ = 3 ∨ Δ = 4 by omega) with rfl | rfl | rfl
    · obtain ⟨x1, hx1S, hM0⟩ := exists_single_avg G S R (r := 1) (m := 0) hmiss_tight (by omega)
      have hM' : (R.filter (fun v => ∀ x ∈ ({x1} : Finset V), ¬ G.Adj x v)).card ≤ 0 := by
        convert hM0 using 2; ext v; simp
      exact hdom_all {x1} ⟨x1, mem_singleton_self x1⟩ (singleton_subset_iff.mpr hx1S) (by rw [card_singleton]; omega)
    · obtain ⟨x1, hx1S, x2, hx2S, hne, hM0⟩ := exists_ordered_pair_avg G S S R (Subset.refl S) (r := 2) (m := 0) hmiss_tight (by
        have h1 : R.card * 2 ≤ 6 * 2 := Nat.mul_le_mul_right 2 hR_le
        rw [hScard]; omega)
      have hM' : (R.filter (fun v => ∀ x ∈ ({x1, x2} : Finset V), ¬ G.Adj x v)).card ≤ 0 := by
        convert hM0 using 2; ext v; simp [and_comm]
      exact hdom_all {x1, x2} ⟨x1, mem_insert_self x1 {x2}⟩ (insert_subset hx1S (singleton_subset_iff.mpr hx2S))
        (by rw [card_pair hne]; omega)
    · by_cases hI2_le2 : I2.card ≤ 2
      · have hR_le6 : R.card ≤ 6 := by omega
        obtain ⟨x1, hx1S, x2, hx2S, hne, hM1⟩ := exists_ordered_pair_avg G S S R (Subset.refl S) (r := 3) (m := 1) hmiss_tight (by
          have h1 : R.card * 6 ≤ 6 * 6 := Nat.mul_le_mul_right 6 hR_le6
          rw [hScard]; omega)
        have hM' : (R.filter (fun v => ∀ x ∈ ({x1, x2} : Finset V), ¬ G.Adj x v)).card ≤ 1 := by
          convert hM1 using 2; ext v; simp [and_comm]
        exact hdom_all {x1, x2} ⟨x1, mem_insert_self x1 {x2}⟩ (insert_subset hx1S (singleton_subset_iff.mpr hx2S))
          (by rw [card_pair hne]; omega)
      · have hI2_ge3 : 3 ≤ I2.card := by omega
        have hmiss_le2 : ∀ v ∈ R, (S.filter (fun a => ¬ G.Adj a v)).card ≤ 2 := by
          intro v hv
          simp only [R, mem_biUnion, I2, mem_filter, mem_univ, true_and] at hv
          obtain ⟨i, hi2, hvi⟩ := hv; obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hvi).2
          have hiI2 : i ∈ I2 := mem_filter.mpr ⟨mem_univ i, hi2⟩
          have hother_I1 : I1.card ≤ ∑ k ∈ I1, (fib k).card := by
            calc I1.card = ∑ _k ∈ I1, 1 := by rw [sum_const, smul_eq_mul, mul_one]
              _ ≤ _ := Finset.sum_le_sum fun k _ => hfib_ne k
          have hother_I2 : 2 * (I2.erase i).card ≤ ∑ k ∈ I2.erase i, (fib k).card := by
            calc 2 * (I2.erase i).card = ∑ _k ∈ I2.erase i, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
              _ ≤ _ := Finset.sum_le_sum fun k hk => (mem_filter.mp (mem_erase.mp hk).2).2
          have hsplit_I2 := Finset.add_sum_erase I2 (fun k => (fib k).card) hiI2
          have hsum_I12 : (∑ k ∈ I1, (fib k).card) + (∑ k ∈ I2, (fib k).card) = 10 := by
            rw [← Finset.sum_union hI_disj, hI_un]; exact hsum_fib
          rw [card_erase_of_mem hiI2] at hother_I2
          have hfib_i_le3 : (fib i).card ≤ 3 := by omega
          have hsub : G.neighborFinset v ⊆ ((fib i).erase v) ∪ insert z (G.neighborFinset v ∩ S) := fun x hx => by
            have hadj : G.Adj v x := (G.mem_neighborFinset v x).mp hx
            by_cases hxz : x = z
            · rw [hxz]; exact mem_union_right _ (mem_insert_self z _)
            · by_cases hxS : x ∈ S
              · exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩))
              · refine mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, ?_⟩)
                exact mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩
          have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
          have hle := (card_le_card hsub).trans (card_union_le ((fib i).erase v) (insert z (G.neighborFinset v ∩ S)))
          have h2 := card_insert_le (a := z) (s := G.neighborFinset v ∩ S); rw [card_erase_of_mem hvi] at hle
          have h3 : S.filter (fun a => G.Adj a v) = G.neighborFinset v ∩ S := by
            ext a; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
          have h4 := Finset.card_filter_add_card_filter_not (s := S) (p := fun a => G.Adj a v)
          rw [h3] at h4; omega
        obtain ⟨x1, hx1S, x2, hx2S, hne, hM0⟩ := exists_ordered_pair_avg G S S R (Subset.refl S) (r := 2) (m := 0) hmiss_le2 (by
          have h1 : R.card * 2 ≤ 8 * 2 := Nat.mul_le_mul_right 2 hR_le
          rw [hScard]; omega)
        have hM' : (R.filter (fun v => ∀ x ∈ ({x1, x2} : Finset V), ¬ G.Adj x v)).card ≤ 0 := by
          convert hM0 using 2; ext v; simp [and_comm]
        exact hdom_all {x1, x2} ⟨x1, mem_insert_self x1 {x2}⟩ (insert_subset hx1S (singleton_subset_iff.mpr hx2S))
          (by rw [card_pair hne]; omega)

/-! ### Case 4: `k = 6` (`a = 1`, `S.card = 6`, `7` fibers, `2 ≤ Δ ≤ 4`) -/

private lemma delZ_smallDelta_a1_noedge_absurd_s6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hn : Fintype.card V = 15)
    (_hrest : ∀ v : V, v ≠ z → 6 ≤ G.degree v)
    (hdz : G.degree z < 6)
    (hLs : Ls G < 12)
    (S W : Finset V) (_hzS : z ∉ S) (hzW : z ∉ W) (_hdisj : Disjoint S W)
    (hSc : S.card = 6) (hWc : W.card = 8)
    (hpart : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W)
    (hW_full : ∀ w ∈ W, ¬ G.Adj z w → ∀ x ∈ S, G.Adj w x)
    (hW_miss : ∀ w ∈ W, (S.filter (fun x => ¬ G.Adj x w)).card ≤ 1) :
    False := by
  classical
  have hWnZ : 0 < (W \ G.neighborFinset z).card := by
    have h1 := card_le_card (inter_subset_left : G.neighborFinset z ∩ W ⊆ G.neighborFinset z)
    rw [G.card_neighborFinset_eq_degree] at h1
    have hsd : (W \ G.neighborFinset z).card = W.card - (G.neighborFinset z ∩ W).card := by
      have : W \ G.neighborFinset z = W \ (G.neighborFinset z ∩ W) := by ext x; simp
      rw [this, Finset.card_sdiff_of_subset inter_subset_right]
    omega
  obtain ⟨b1, hb1_sd⟩ := card_pos.mp hWnZ
  have hb1W : b1 ∈ W := (mem_sdiff.mp hb1_sd).1
  have hb1nz : ¬ G.Adj z b1 := fun h => (mem_sdiff.mp hb1_sd).2 ((G.mem_neighborFinset z b1).mpr h)
  have hb1_all : ∀ x ∈ S, G.Adj b1 x := hW_full b1 hb1W hb1nz
  have hz_ne : (G.neighborFinset z).Nonempty := by
    obtain ⟨p⟩ := hConn z b1
    cases p with
    | nil => exact absurd hb1W hzW
    | cons hzw _ => exact ⟨_, (G.mem_neighborFinset z _).mpr hzw⟩
  obtain ⟨vz, hvzN⟩ := hz_ne
  have hvz_adj : G.Adj z vz := (G.mem_neighborFinset z vz).mp hvzN
  have hvz_ne_z : vz ≠ z := hvz_adj.ne.symm
  rcases hpart vz with hveq | hvzS | hvzW
  · exact hvz_ne_z hveq
  · obtain ⟨x2, hx2⟩ := card_pos.mp (by rw [card_erase_of_mem hvzS]; omega : 0 < (S.erase vz).card)
    have hx2S : x2 ∈ S := (mem_erase.mp hx2).2
    have hx2ne : x2 ≠ vz := (mem_erase.mp hx2).1
    let D : Finset V := insert x2 (insert vz ({b1} : Finset V))
    have hD_card : D.card ≤ 3 := by
      have h1 := card_insert_le (a := x2) (s := insert vz ({b1} : Finset V))
      have h2 := card_insert_le (a := vz) (s := ({b1} : Finset V))
      rw [card_singleton] at h2; dsimp only [D]; omega
    have hD_conn : IsConnectedSet G D := by
      have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1) (hb1_all vz hvzS).symm
      exact isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self b1)) (hb1_all x2 hx2S).symm
    have hD_dom : IsDomSet G D := by
      intro v
      rcases hpart v with hveq | hvS | hvW
      · exact ⟨vz, mem_insert_of_mem (mem_insert_self vz _), by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z vz).mpr hvz_adj)⟩
      · exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1)),
          mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr (hb1_all v hvS).symm)⟩
      · by_cases h1 : G.Adj vz v
        · exact ⟨vz, mem_insert_of_mem (mem_insert_self vz _), mem_insert_of_mem ((G.mem_neighborFinset v vz).mpr h1.symm)⟩
        · by_cases h2 : G.Adj x2 v
          · exact ⟨x2, mem_insert_self x2 _, mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr h2.symm)⟩
          · exfalso
            have hsub : ({x2, vz} : Finset V) ⊆ S.filter (fun x => ¬ G.Adj x v) := fun y hy => by
              rcases mem_insert.mp hy with hyeq | hy'
              · rw [hyeq]; exact mem_filter.mpr ⟨hx2S, h2⟩
              · rw [mem_singleton.mp hy']; exact mem_filter.mpr ⟨hvzS, h1⟩
            have hc := card_le_card hsub; rw [card_pair hx2ne] at hc; have hm := hW_miss v hvW; omega
    have hls := ls_ge_of_cds G D hD_conn hD_dom
    have hle : (12 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
      exact_mod_cast (show 12 ≤ Fintype.card V - D.card by omega)
    linarith
  · let A := G.neighborFinset vz ∩ S
    let B := (W.erase vz).filter (fun w => G.Adj z w)
    have hAc : 5 ≤ A.card := by
      have h1 := hW_miss vz hvzW
      have h2 : S.filter (fun x => G.Adj x vz) = A := by
        ext x; simp [A, mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
      have h3 := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => G.Adj x vz)
      rw [h2] at h3; omega
    have hBc : B.card ≤ 4 := by
      have hsub : B ⊆ (G.neighborFinset z).erase vz := fun w hw =>
        mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hw).1).1, (G.mem_neighborFinset z w).mpr (mem_filter.mp hw).2⟩
      have h1 := card_le_card hsub; rw [card_erase_of_mem hvzN, G.card_neighborFinset_eq_degree] at h1; omega
    have hB_miss : ∀ w ∈ B, (A.filter (fun x => ¬ G.Adj x w)).card ≤ 1 := fun w hw =>
      le_trans (card_le_card (Finset.filter_subset_filter _ inter_subset_right))
        (hW_miss w (mem_erase.mp (mem_filter.mp hw).1).2)
    obtain ⟨x1, hx1A, hx1_zero⟩ := exists_single_avg G A B (r := 1) (m := 0) hB_miss (by omega)
    have hx1S : x1 ∈ S := (mem_inter.mp hx1A).2
    have hx1vz : G.Adj vz x1 := (G.mem_neighborFinset vz x1).mp (mem_inter.mp hx1A).1
    have hx1W : ∀ w ∈ W, G.Adj x1 w := fun w hw => by
      by_cases hweq : w = vz
      · rw [hweq]; exact hx1vz.symm
      · by_cases hwz : G.Adj z w
        · have hwB : w ∈ B := mem_filter.mpr ⟨mem_erase.mpr ⟨hweq, hw⟩, hwz⟩
          by_contra hna
          have hpos : 0 < (B.filter (fun b => ¬ G.Adj x1 b)).card := card_pos.mpr ⟨w, mem_filter.mpr ⟨hwB, hna⟩⟩
          omega
        · exact (hW_full w hw hwz x1 hx1S).symm
    let D : Finset V := insert vz (insert x1 ({b1} : Finset V))
    have hD_card : D.card ≤ 3 := by
      have h1 := card_insert_le (a := vz) (s := insert x1 ({b1} : Finset V))
      have h2 := card_insert_le (a := x1) (s := ({b1} : Finset V))
      rw [card_singleton] at h2; dsimp only [D]; omega
    have hD_conn : IsConnectedSet G D := by
      have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1) (hb1_all x1 hx1S).symm
      exact isConnectedSet_insert_of_adj G h1 (mem_insert_self x1 _) hx1vz
    have hD_dom : IsDomSet G D := by
      intro v
      rcases hpart v with hveq | hvS | hvW
      · exact ⟨vz, mem_insert_self vz _, by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z vz).mpr hvz_adj)⟩
      · exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1)),
          mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr (hb1_all v hvS).symm)⟩
      · exact ⟨x1, mem_insert_of_mem (mem_insert_self x1 _),
          mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr (hx1W v hvW).symm)⟩
    have hls := ls_ge_of_cds G D hD_conn hD_dom
    have hle : (12 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
      exact_mod_cast (show 12 ≤ Fintype.card V - D.card by omega)
    linarith

private lemma delZ_smallDelta_a1_s6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ : ℕ}
    (hΔ1 : 1 ≤ Δ) (hΔ4 : Δ ≤ 4) (hn : Fintype.card V = 12 + Δ)
    (hrest : ∀ v : V, v ≠ z → 6 ≤ G.degree v)
    (hdz : G.degree z < 6) (hLs : Ls G < 12)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 6)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 7)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    IsTraceable G := by
  classical
  let fib : Fin 7 → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 7)) fib := by
    intro i _ j _ hij; change Disjoint (fib i) (fib j); rw [Finset.disjoint_left]
    intro w hw1 hw2; simp only [fib, mem_filter, mem_univ, true_and] at hw1 hw2
    exact hij (hw1.choose_spec.symm.trans hw2.choose_spec)
  have hfib_ne : ∀ i : Fin 7, 1 ≤ (fib i).card := fun i => by
    obtain ⟨u, hu⟩ := hf i; exact card_pos.mpr ⟨u.1, mem_filter.mpr ⟨mem_univ u.1, u.2, hu⟩⟩
  have hunion_eq : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
    ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hwz : w = z
    · exact Or.inr (Or.inl hwz)
    · by_cases hwS : w ∈ S
      · exact Or.inr (Or.inr hwS)
      · exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
  have hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    simp only [mem_biUnion, mem_univ, true_and, fib, mem_filter] at hw1
    obtain ⟨_, ⟨hwz, hwS⟩, _⟩ := hw1
    rcases mem_insert.mp hw2 with hweq | hwS'
    · exact hwz hweq
    · exact hwS hwS'
  have hsum_fib : ∑ i : Fin 7, (fib i).card = 5 + Δ := by
    have h := congrArg Finset.card hunion_eq
    rw [card_union_of_disjoint hdisj_zS, card_biUnion hfib_disj, card_insert_of_notMem hzS, card_univ] at h
    omega
  have hsum_ge : 7 ≤ ∑ i : Fin 7, (fib i).card := by
    calc 7 = ∑ _i : Fin 7, 1 := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hfib_ne i
  have hΔ2 : 2 ≤ Δ := by omega
  let I1 : Finset (Fin 7) := Finset.univ.filter (fun i => (fib i).card = 1)
  let I2 : Finset (Fin 7) := Finset.univ.filter (fun i => 2 ≤ (fib i).card)
  have hI_disj : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp only [I1, I2, mem_filter] at h1 h2; omega
  have hI_un : I1 ∪ I2 = Finset.univ := by
    ext i; simp only [mem_union, I1, I2, mem_filter, mem_univ, true_and, iff_true]
    have := hfib_ne i; omega
  have hI_part : I1.card + I2.card = 7 := by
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
  have hI2_le : I2.card ≤ Δ - 2 := by omega
  have hR_le : R.card ≤ 2 * (Δ - 2) := by omega
  have hzW1 : z ∉ W1 := fun h => by
    simp only [W1, mem_biUnion, fib, mem_filter] at h; obtain ⟨_, _, _, ⟨hz, _⟩, _⟩ := h; exact hz rfl
  have hzR : z ∉ R := fun h => by
    simp only [R, mem_biUnion, fib, mem_filter] at h; obtain ⟨_, _, _, ⟨hz, _⟩, _⟩ := h; exact hz rfl
  have hdisjSW1 : Disjoint S W1 := by
    rw [Finset.disjoint_left]; intro x hxS hxW
    simp only [W1, mem_biUnion, fib, mem_filter] at hxW; obtain ⟨_, _, _, ⟨_, hnS⟩, _⟩ := hxW; exact hnS hxS
  have hdisjSR : Disjoint S R := by
    rw [Finset.disjoint_left]; intro x hxS hxR
    simp only [R, mem_biUnion, fib, mem_filter] at hxR; obtain ⟨_, _, _, ⟨_, hnS⟩, _⟩ := hxR; exact hnS hxS
  have hdisjW1R : Disjoint W1 R := by
    rw [Finset.disjoint_left]; intro x hxW hxR
    simp only [W1, R, mem_biUnion] at hxW hxR
    obtain ⟨i1, hi1, h1⟩ := hxW; obtain ⟨i2, hi2, h2⟩ := hxR
    exact (Finset.disjoint_left.mp (hfib_disj (mem_univ i1) (mem_univ i2)
      (fun h => (Finset.disjoint_left.mp hI_disj) hi1 (h ▸ hi2)))) h1 h2
  have hpart_all : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W1 ∨ v ∈ R := fun v => by
    by_cases hvz : v = z
    · exact Or.inl hvz
    · by_cases hvS : v ∈ S
      · exact Or.inr (Or.inl hvS)
      · have hfib : v ∈ Finset.univ.biUnion fib := by
          have := hunion_eq ▸ mem_univ v
          rcases mem_union.mp this with h1 | h2
          · exact h1
          · exfalso; rcases mem_insert.mp h2 with hveq | hS; exact hvz hveq; exact hvS hS
        obtain ⟨i, _, hvi⟩ := mem_biUnion.mp hfib
        by_cases h1 : (fib i).card = 1
        · exact Or.inr (Or.inr (Or.inl (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, h1⟩, hvi⟩)))
        · have := hfib_ne i
          exact Or.inr (Or.inr (Or.inr (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, by omega⟩, hvi⟩)))
  have hW1_nbr : ∀ w ∈ W1, G.neighborFinset w ⊆ insert z S := by
    intro w hw
    simp only [W1, mem_biUnion, I1, mem_filter, mem_univ, true_and] at hw
    obtain ⟨i, _, hwi⟩ := hw; obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hwi).2
    intro x hx; have hadj : G.Adj w x := (G.mem_neighborFinset w x).mp hx
    by_cases hxz : x = z
    · rw [hxz]; exact mem_insert_self z S
    · by_cases hxS : x ∈ S
      · exact mem_insert_of_mem hxS
      · exfalso
        have hxi : x ∈ fib i := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩
        have hpair : ({w, x} : Finset V) ⊆ fib i := fun y hy => by
          rcases mem_insert.mp hy with hyeq | hy'
          · rw [hyeq]; exact hwi
          · rw [mem_singleton.mp hy']; exact hxi
        have := card_le_card hpair; rw [card_pair hadj.ne] at this; omega
  have hW1_degS : ∀ w ∈ W1, 5 ≤ (G.neighborFinset w ∩ S).card := fun w hw => by
    have hsub : G.neighborFinset w ⊆ insert z (G.neighborFinset w ∩ S) := fun x hx => by
      rcases mem_insert.mp (hW1_nbr w hw hx) with hxz | hxS
      · rw [hxz]; exact mem_insert_self z _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩)
    have h1 := card_le_card hsub; have h2 := card_insert_le (a := z) (s := G.neighborFinset w ∩ S)
    have hdeg := hrest w (fun h => hzW1 (h ▸ hw)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hW1_full : ∀ w ∈ W1, ¬ G.Adj z w → ∀ x ∈ S, G.Adj w x := fun w hw hnz => by
    have hsub : G.neighborFinset w ⊆ S := fun x hx => by
      rcases mem_insert.mp (hW1_nbr w hw hx) with hxz | hxS
      · exact absurd (hxz ▸ (G.mem_neighborFinset w x).mp hx).symm hnz
      · exact hxS
    have hdeg := hrest w (fun h => hzW1 (h ▸ hw)); rw [← G.card_neighborFinset_eq_degree] at hdeg
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro x hx; rw [← heq] at hx; exact (G.mem_neighborFinset w x).mp hx
  have hW1_miss : ∀ w ∈ W1, (S.filter (fun x => ¬ G.Adj x w)).card ≤ 1 := fun w hw => by
    have h1 := hW1_degS w hw
    have h2 : S.filter (fun x => G.Adj x w) = G.neighborFinset w ∩ S := by
      ext x; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
    have h3 := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => G.Adj x w)
    rw [h2] at h3; omega
  have hfib_le : ∀ i : Fin 7, (fib i).card ≤ Δ - 1 := by
    intro i
    have hother : 6 ≤ ∑ j ∈ Finset.univ.erase i, (fib j).card := by
      calc 6 = ∑ _j ∈ Finset.univ.erase i, 1 := by
            rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        _ ≤ _ := Finset.sum_le_sum fun j _ => hfib_ne j
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i)
    have htot : (fib i).card + ∑ j ∈ Finset.univ.erase i, (fib j).card = 5 + Δ := by
      rw [hsplit]; exact hsum_fib
    omega
  have hR_degS : ∀ v ∈ R, 6 - (Δ - 1) ≤ (G.neighborFinset v ∩ S).card := by
    intro v hv
    simp only [R, mem_biUnion, I2, mem_filter, mem_univ, true_and] at hv
    obtain ⟨i, _, hvi⟩ := hv; obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hvi).2
    have hsub : G.neighborFinset v ⊆ ((fib i).erase v) ∪ insert z (G.neighborFinset v ∩ S) := fun x hx => by
      have hadj : G.Adj v x := (G.mem_neighborFinset v x).mp hx
      by_cases hxz : x = z
      · rw [hxz]; exact mem_union_right _ (mem_insert_self z _)
      · by_cases hxS : x ∈ S
        · exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩))
        · refine mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, ?_⟩)
          exact mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩
    have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hle := card_le_card hsub; have h1 := card_union_le ((fib i).erase v) (insert z (G.neighborFinset v ∩ S))
    have h2 := card_insert_le (a := z) (s := G.neighborFinset v ∩ S); rw [card_erase_of_mem hvi] at h1
    have h3 := hfib_le i; omega
  rcases (show Δ = 2 ∨ Δ = 3 ∨ Δ = 4 by omega) with rfl | rfl | rfl
  · have hR0 : R = ∅ := card_eq_zero.mp (by omega)
    have hW1c : W1.card = 7 := by omega
    by_cases hNzW : ∃ z1 ∈ W1, G.Adj z z1
    · obtain ⟨z1, hz1W, hzz1⟩ := hNzW
      let W' := W1.erase z1
      have hW'c : W'.card = 6 := by rw [card_erase_of_mem hz1W]; omega
      have hdisjSW' : Disjoint S W' := Disjoint.mono_right (erase_subset z1 W1) hdisjSW1
      have hW'deg : ∀ x ∈ S, 2 ≤ (G.neighborFinset x ∩ W').card := fun x hx => by
        have hsub : W' \ G.neighborFinset z ⊆ G.neighborFinset x ∩ W' := fun w hw => by
          have hwW' := (mem_sdiff.mp hw).1; have hwW := (mem_erase.mp hwW').2
          have hwnz : ¬ G.Adj z w := fun h => (mem_sdiff.mp hw).2 ((G.mem_neighborFinset z w).mpr h)
          exact mem_inter.mpr ⟨(G.mem_neighborFinset x w).mpr (hW1_full w hwW hwnz x hx).symm, hwW'⟩
        have h1 := card_le_card hsub
        have h2 : (G.neighborFinset z ∩ W').card ≤ 4 := by
          have hs' : G.neighborFinset z ∩ W' ⊆ (G.neighborFinset z).erase z1 := fun w hw =>
            mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hw).2).1, (mem_inter.mp hw).1⟩
          have hc := card_le_card hs'
          rw [card_erase_of_mem ((G.mem_neighborFinset z z1).mpr hzz1), G.card_neighborFinset_eq_degree] at hc; omega
        have hsd : (W' \ G.neighborFinset z).card = W'.card - (G.neighborFinset z ∩ W').card := by
          have : W' \ G.neighborFinset z = W' \ (G.neighborFinset z ∩ W') := by ext y; simp
          rw [this, Finset.card_sdiff_of_subset inter_subset_right]
        omega
      have hore : ∀ x ∈ S, ∀ y ∈ W', ¬ G.Adj x y → 6 + 1 ≤ (G.neighborFinset x ∩ W').card + (G.neighborFinset y ∩ S).card :=
        fun x hx y hy _ => by have h1 := hW'deg x hx; have h2 := hW1_degS y (mem_erase.mp hy).2; omega
      obtain ⟨fx, fy, hfx_inj, hfy_inj, hfx_S, hfy_W', hs1, hs2⟩ :=
        bipartite_hamCycle_of_ore G S W' hdisjSW' (k := 6) (by omega) hScard hW'c hore
      have hfx_surj : ∀ y ∈ S, ∃ i : Fin 6, fx i = y := fun y hy => by
        have hsub : Finset.univ.image fx ⊆ S := fun x hx => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hfx_S i
        have heq : Finset.univ.image fx = S :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hfx_inj, Finset.card_univ, Fintype.card_fin]; omega)
        have hmem : y ∈ Finset.univ.image fx := by rw [heq]; exact hy
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
        exact ⟨i, hi⟩
      obtain ⟨x0, hx0⟩ := card_pos.mp (by have := hW1_degS z1 hz1W; omega : 0 < (G.neighborFinset z1 ∩ S).card)
      obtain ⟨r, hfxr⟩ := hfx_surj x0 (mem_inter.mp hx0).2
      have hadj_z1r : G.Adj z1 (fx r) := hfxr ▸ (G.mem_neighborFinset z1 x0).mp (mem_inter.mp hx0).1
      obtain ⟨P, hP0, _, hPSW'⟩ := bipartiteCycle_path_xy G S W' hdisjSW' (by omega) fx fy hfx_inj hfy_inj hfx_S hfy_W' hs1 hs2 r
      have hz1_not : ∀ i, P.f i ≠ z1 := fun i h => by
        rcases mem_union.mp (h ▸ hPSW' i) with hS | hW'
        · exact (Finset.disjoint_left.mp hdisjSW1) hS hz1W
        · exact (mem_erase.mp hW').1 rfl
      let Q1 := P.consHead z1 hz1_not (hP0 ▸ hadj_z1r)
      have hz_not : ∀ i, Q1.f i ≠ z := fun i h => by
        dsimp only [Q1, PathVec.consHead] at h
        split_ifs at h
        · exact hzW1 (h ▸ hz1W)
        · rcases mem_union.mp (h ▸ hPSW' _) with hS | hW'
          · exact hzS hS
          · exact hzW1 (mem_erase.mp hW').2
      let Q2 := Q1.consHead z hz_not (by simp [Q1, PathVec.consHead]; exact hzz1)
      exact isTraceable_of_pathVec_card G Q2 (by omega)
    · exfalso; push Not at hNzW
      obtain ⟨b1, hb1W⟩ := card_pos.mp (by omega : 0 < W1.card)
      have hz_ne : (G.neighborFinset z).Nonempty := by
        obtain ⟨p⟩ := hConn z b1
        cases p with
        | nil => exact absurd hb1W hzW1
        | cons hzw _ => exact ⟨_, (G.mem_neighborFinset z _).mpr hzw⟩
      obtain ⟨vz, hvzN⟩ := hz_ne
      have hvz_adj : G.Adj z vz := (G.mem_neighborFinset z vz).mp hvzN
      have hvzS : vz ∈ S := by
        rcases hpart_all vz with hveq | hS | hW | hR
        · exact absurd (hveq ▸ hvz_adj) G.irrefl
        · exact hS
        · exact absurd hvz_adj (hNzW vz hW)
        · rw [hR0] at hR; exact absurd hR (notMem_empty vz)
      let D : Finset V := insert vz ({b1} : Finset V)
      have hD_card : D.card ≤ 2 := by
        have h1 := card_insert_le (a := vz) (s := ({b1} : Finset V)); rw [card_singleton] at h1; dsimp only [D]; omega
      have hD_conn : IsConnectedSet G D :=
        isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1) (hW1_full b1 hb1W (hNzW b1 hb1W) vz hvzS).symm
      have hD_dom : IsDomSet G D := by
        intro v
        rcases hpart_all v with hveq | hvS | hvW | hvR
        · exact ⟨vz, mem_insert_self vz _, by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z vz).mpr hvz_adj)⟩
        · exact ⟨b1, mem_insert_of_mem (mem_singleton_self b1),
            mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr (hW1_full b1 hb1W (hNzW b1 hb1W) v hvS).symm)⟩
        · exact ⟨vz, mem_insert_self vz _,
            mem_insert_of_mem ((G.mem_neighborFinset v vz).mpr (hW1_full v hvW (hNzW v hvW) vz hvzS))⟩
        · rw [hR0] at hvR; exact absurd hvR (notMem_empty v)
      have hls := ls_ge_of_cds G D hD_conn hD_dom
      have hle : (12 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
        exact_mod_cast (show 12 ≤ Fintype.card V - D.card by omega)
      linarith
  · by_cases hI20 : I2.card = 0
    · exfalso
      have hI2e : I2 = ∅ := Finset.card_eq_zero.mp hI20
      have hR0 : R = ∅ := by dsimp only [R]; rw [hI2e, Finset.biUnion_empty]
      have hR0c : R.card = 0 := by rw [hR0]; exact card_empty
      have hW1_8 : W1.card = 8 := by omega
      exact delZ_smallDelta_a1_noedge_absurd_s6 G hConn z hn hrest hdz hLs S W1 hzS hzW1 hdisjSW1 hScard hW1_8
        (fun v => by rcases hpart_all v with h1 | h2 | h3 | h4; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr h3); rw [hR0] at h4; exact absurd h4 (notMem_empty v))
        hW1_full hW1_miss
    · have hsum2 : (∑ i ∈ I1, (fib i).card) + (∑ i ∈ I2, (fib i).card) = 8 := by
        rw [← Finset.sum_union hI_disj, hI_un]; exact hsum_fib
      have hs1 : (∑ i ∈ I1, (fib i).card) = I1.card := by
        have hh : (∑ i ∈ I1, (fib i).card) = ∑ _i ∈ I1, (1:ℕ) :=
          Finset.sum_congr rfl fun i hi => (mem_filter.mp hi).2
        rw [hh, Finset.sum_const, smul_eq_mul, mul_one]
      have hs2 : (∑ i ∈ I2, (fib i).card) = 2 * I2.card := by
        have hle : (∑ i ∈ I2, (fib i).card) ≤ ∑ _i ∈ I2, (2:ℕ) :=
          Finset.sum_le_sum fun i hi => by have hl := hfib_le i; omega
        have hge : (∑ _i ∈ I2, (2:ℕ)) ≤ ∑ i ∈ I2, (fib i).card :=
          Finset.sum_le_sum fun i hi => (mem_filter.mp hi).2
        have e1 : (∑ _i ∈ I2, (2:ℕ)) = 2 * I2.card := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        omega
      have hkey : I1.card + 2 * I2.card = 8 := by rw [← hs1, ← hs2]; exact hsum2
      have hI2_1 : I2.card = 1 := by omega
      have hR_2 : R.card = 2 := by omega
      have hW1_6 : W1.card = 6 := by omega
      obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hI2_1
      have hR_fib : R = fib i0 := by dsimp only [R]; rw [hi0, Finset.singleton_biUnion]
      obtain ⟨rx, ry, hrxry, hR_pair⟩ := Finset.card_eq_two.mp hR_2
      have hrxR : rx ∈ R := by rw [hR_pair]; simp
      have hryR : ry ∈ R := by rw [hR_pair]; simp
      by_cases hrxry_adj : G.Adj rx ry
      · by_cases hS2 : ∀ x ∈ S, 2 ≤ (G.neighborFinset x ∩ W1).card
        · have hore : ∀ x ∈ S, ∀ y ∈ W1, ¬ G.Adj x y → 6 + 1 ≤ (G.neighborFinset x ∩ W1).card + (G.neighborFinset y ∩ S).card :=
            fun x hx y hy _ => by have h1 := hS2 x hx; have h2 := hW1_degS y hy; omega
          obtain ⟨fx, fy, hfx_inj, hfy_inj, hfx_S, hfy_W1, hs1, hs2⟩ :=
            bipartite_hamCycle_of_ore G S W1 hdisjSW1 (k := 6) (by omega) hScard hW1_6 hore
          have hfx_surj : ∀ y ∈ S, ∃ i : Fin 6, fx i = y := fun y hy => by
            have hsub : Finset.univ.image fx ⊆ S := fun x hx => by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hfx_S i
            have heq : Finset.univ.image fx = S :=
              Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hfx_inj, Finset.card_univ, Fintype.card_fin]; omega)
            have hmem : y ∈ Finset.univ.image fx := by rw [heq]; exact hy
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
            exact ⟨i, hi⟩
          have htrace_z_pair : ∀ r1 r2 : V, (r1 = rx ∧ r2 = ry) ∨ (r1 = ry ∧ r2 = rx) → G.Adj z r1 → IsTraceable G := by
            intro r1 r2 hrr hzr1
            have hr1R : r1 ∈ R := by rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
            have hr2R : r2 ∈ R := by rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
            have hr12_adj : G.Adj r1 r2 := by rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hrxry_adj; exact hrxry_adj.symm
            have hr12_ne : r1 ≠ r2 := hr12_adj.ne
            obtain ⟨s0, hs0⟩ := card_pos.mp (by have := hR_degS r2 hr2R; omega : 0 < (G.neighborFinset r2 ∩ S).card)
            obtain ⟨j, hfxj⟩ := hfx_surj s0 (mem_inter.mp hs0).2
            obtain ⟨P, hP0, _, hPSW⟩ := bipartiteCycle_path_xy G S W1 hdisjSW1 (by omega) fx fy hfx_inj hfy_inj hfx_S hfy_W1 hs1 hs2 j
            have hSW_not : ∀ i, P.f i ≠ r1 ∧ P.f i ≠ r2 ∧ P.f i ≠ z := fun i => by
              rcases mem_union.mp (hPSW i) with hS | hW
              · exact ⟨fun h => (Finset.disjoint_left.mp hdisjSR) (h ▸ hS) hr1R,
                       fun h => (Finset.disjoint_left.mp hdisjSR) (h ▸ hS) hr2R,
                       fun h => hzS (h ▸ hS)⟩
              · exact ⟨fun h => (Finset.disjoint_left.mp hdisjW1R) (h ▸ hW) hr1R,
                       fun h => (Finset.disjoint_left.mp hdisjW1R) (h ▸ hW) hr2R,
                       fun h => hzW1 (h ▸ hW)⟩
            let Q1 := P.consHead r2 (fun i => (hSW_not i).2.1) (by rw [hP0, hfxj]; exact (G.mem_neighborFinset r2 s0).mp (mem_inter.mp hs0).1)
            let Q2 := Q1.consHead r1 (fun i h => by
              dsimp only [Q1, PathVec.consHead] at h; split_ifs at h
              · exact hr12_ne.symm h
              · exact (hSW_not _).1 h) (by simp [Q1, PathVec.consHead]; exact hr12_adj)
            let Q3 := Q2.consHead z (fun i h => by
              dsimp only [Q2, Q1, PathVec.consHead] at h; split_ifs at h
              · exact hzR (h ▸ hr1R)
              · exact hzR (h ▸ hr2R)
              · exact (hSW_not _).2.2 h) (by simp [Q2, PathVec.consHead]; exact hzr1)
            exact isTraceable_of_pathVec_card G Q3 (by omega)
          by_cases hmatch : ∃ j : Fin 6, G.Adj z (fy j) ∧ G.Adj rx (fx j)
          · obtain ⟨j, hzj, hrxj⟩ := hmatch
            obtain ⟨P, hP0, hPl, hPSW⟩ := bipartiteCycle_path_yx G S W1 hdisjSW1 (by omega) fx fy hfx_inj hfy_inj hfx_S hfy_W1 hs1 hs2 j
            have hz_not : ∀ i, P.f i ≠ z := fun i h => by
              rcases mem_union.mp (h ▸ hPSW i) with hS | hW; exact hzS hS; exact hzW1 hW
            let Q1 := P.consHead z hz_not (hP0 ▸ hzj)
            have hQ1l : Q1.f (Fin.last _) = fx j := by
              dsimp only [Q1, PathVec.consHead]
              have hnz : ¬ ((Fin.last (2 * 6 - 1 + 1)).1 = 0) := by simp
              simp only [hnz, ↓reduceDIte]; convert hPl using 2; exact Fin.ext (by simp)
            have hrx_not : ∀ i, Q1.f i ≠ rx := fun i h => by
              dsimp only [Q1, PathVec.consHead] at h; split_ifs at h
              · exact hzR (h ▸ hrxR)
              · rcases mem_union.mp (h ▸ hPSW _) with hS | hW
                · exact (Finset.disjoint_left.mp hdisjSR) hS hrxR
                · exact (Finset.disjoint_left.mp hdisjW1R) hW hrxR
            let Q2 := Q1.snocTail rx hrx_not (by rw [hQ1l]; exact hrxj.symm)
            have hry_not : ∀ i, Q2.f i ≠ ry := fun i h => by
              dsimp only [Q2, Q1, PathVec.snocTail, PathVec.consHead] at h; split_ifs at h
              · exact hzR (h ▸ hryR)
              · rcases mem_union.mp (h ▸ hPSW _) with hS | hW
                · exact (Finset.disjoint_left.mp hdisjSR) hS hryR
                · exact (Finset.disjoint_left.mp hdisjW1R) hW hryR
              · exact hrxry h
            let Q3 := Q2.snocTail ry hry_not (by simp [Q2, PathVec.snocTail]; exact hrxry_adj)
            exact isTraceable_of_pathVec_card G Q3 (by omega)
          · by_cases hzrx : G.Adj z rx
            · exact htrace_z_pair rx ry (Or.inl ⟨rfl, rfl⟩) hzrx
            · by_cases hzry : G.Adj z ry
              · exact htrace_z_pair ry rx (Or.inr ⟨rfl, rfl⟩) hzry
              · exfalso; push Not at hmatch
                have hR_degS_5 : ∀ r ∈ R, ¬ G.Adj z r → 5 ≤ (G.neighborFinset r ∩ S).card := by
                  intro r hr hnz
                  have hri : r ∈ fib i0 := hR_fib ▸ hr
                  obtain ⟨⟨hrz, hrS⟩, hfr⟩ := (mem_filter.mp hri).2
                  have hsub : G.neighborFinset r ⊆ ((fib i0).erase r) ∪ (G.neighborFinset r ∩ S) := fun x hx => by
                    have hadj := (G.mem_neighborFinset r x).mp hx
                    by_cases hxz : x = z
                    · exact absurd (hxz ▸ hadj).symm hnz
                    · by_cases hxS : x ∈ S
                      · exact mem_union_right _ (mem_inter.mpr ⟨hx, hxS⟩)
                      · refine mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, ?_⟩)
                        exact mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨r, hrz, hrS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfr⟩
                  have hdeg := hrest r hrz; rw [← G.card_neighborFinset_eq_degree] at hdeg
                  have hle := (card_le_card hsub).trans (card_union_le ((fib i0).erase r) (G.neighborFinset r ∩ S))
                  have hfi2 : (fib i0).card = 2 := by rw [← hR_fib]; exact hR_2
                  rw [card_erase_of_mem hri, hfi2] at hle; omega
                have hfy_surj : ∀ y ∈ W1, ∃ i : Fin 6, fy i = y := fun y hy => by
                  have hsub : Finset.univ.image fy ⊆ W1 := fun x hx => by
                    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hfy_W1 i
                  have heq : Finset.univ.image fy = W1 :=
                    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hfy_inj, Finset.card_univ, Fintype.card_fin]; omega)
                  have hmem : y ∈ Finset.univ.image fy := by rw [heq]; exact hy
                  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
                  exact ⟨i, hi⟩
                have hWz_le1 : (G.neighborFinset z ∩ W1).card ≤ 1 := by
                  let badIdx := Finset.univ.filter (fun j : Fin 6 => G.Adj z (fy j))
                  have hbad_sub : badIdx.image fx ⊆ S.filter (fun x => ¬ G.Adj x rx) := fun x hx => by
                    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
                    exact mem_filter.mpr ⟨hfx_S j, fun h => hmatch j (mem_filter.mp hj).2 h.symm⟩
                  have h1 := card_le_card hbad_sub
                  rw [card_image_of_injective _ hfx_inj] at h1
                  have hrx_miss : (S.filter (fun x => ¬ G.Adj x rx)).card ≤ 1 := by
                    have hd := hR_degS_5 rx hrxR hzrx
                    have h2 : S.filter (fun x => G.Adj x rx) = G.neighborFinset rx ∩ S := by
                      ext x; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
                    have h3 := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => G.Adj x rx)
                    rw [h2] at h3; omega
                  have hWz_sub : G.neighborFinset z ∩ W1 ⊆ badIdx.image fy := fun w hw => by
                    obtain ⟨j, hfyj⟩ := hfy_surj w (mem_inter.mp hw).2
                    exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hfyj ▸ (G.mem_neighborFinset z w).mp (mem_inter.mp hw).1⟩, hfyj⟩
                  have h2 := card_le_card hWz_sub; rw [card_image_of_injective _ hfy_inj] at h2; omega
                let T := (G.neighborFinset rx ∩ S) ∩ (G.neighborFinset ry ∩ S)
                have hTc : 4 ≤ T.card := by
                  have h1 := hR_degS_5 rx hrxR hzrx; have h2 := hR_degS_5 ry hryR hzry
                  have hu : (G.neighborFinset rx ∩ S) ∪ (G.neighborFinset ry ∩ S) ⊆ S := union_subset inter_subset_right inter_subset_right
                  have h3 := card_le_card hu; rw [hScard] at h3
                  have h4 := card_union_add_card_inter (G.neighborFinset rx ∩ S) (G.neighborFinset ry ∩ S)
                  have hTeq : T.card = ((G.neighborFinset rx ∩ S) ∩ (G.neighborFinset ry ∩ S)).card := rfl
                  rw [← hTeq] at h4; omega
                let Bz := G.neighborFinset z ∩ W1
                have hBz_le : Bz.card ≤ 1 := hWz_le1
                have hBz_miss : ∀ w ∈ Bz, (T.filter (fun x => ¬ G.Adj x w)).card ≤ 1 := fun w hw =>
                  le_trans (card_le_card (Finset.filter_subset_filter _ (Subset.trans inter_subset_left inter_subset_right)))
                    (hW1_miss w (mem_inter.mp hw).2)
                obtain ⟨x1, hx1T, hx1_zero⟩ := exists_single_avg G T Bz (r := 1) (m := 0) hBz_miss (by omega)
                have hx1S : x1 ∈ S := (mem_inter.mp (mem_inter.mp hx1T).1).2
                have hx1rx : G.Adj rx x1 := (G.mem_neighborFinset rx x1).mp (mem_inter.mp (mem_inter.mp hx1T).1).1
                have hx1ry : G.Adj ry x1 := (G.mem_neighborFinset ry x1).mp (mem_inter.mp (mem_inter.mp hx1T).2).1
                have hx1W1 : ∀ w ∈ W1, G.Adj x1 w := fun w hw => by
                  by_cases hwz : G.Adj z w
                  · have hwB : w ∈ Bz := mem_inter.mpr ⟨(G.mem_neighborFinset z w).mpr hwz, hw⟩
                    by_contra hna
                    have hpos : 0 < (Bz.filter (fun b => ¬ G.Adj x1 b)).card := card_pos.mpr ⟨w, mem_filter.mpr ⟨hwB, hna⟩⟩
                    omega
                  · exact (hW1_full w hw hwz x1 hx1S).symm
                have hWnZ : 0 < (W1 \ G.neighborFinset z).card := by
                  have hsd : (W1 \ G.neighborFinset z).card = W1.card - (G.neighborFinset z ∩ W1).card := by
                    have : W1 \ G.neighborFinset z = W1 \ (G.neighborFinset z ∩ W1) := by ext y; simp
                    rw [this, Finset.card_sdiff_of_subset inter_subset_right]
                  omega
                obtain ⟨b1, hb1_sd⟩ := card_pos.mp hWnZ
                have hb1W : b1 ∈ W1 := (mem_sdiff.mp hb1_sd).1
                have hb1_all : ∀ x ∈ S, G.Adj b1 x := hW1_full b1 hb1W (fun h => (mem_sdiff.mp hb1_sd).2 ((G.mem_neighborFinset z b1).mpr h))
                have hz_ne : (G.neighborFinset z).Nonempty := by
                  obtain ⟨p⟩ := hConn z b1
                  cases p with
                  | nil => exact absurd hb1W hzW1
                  | cons hzw _ => exact ⟨_, (G.mem_neighborFinset z _).mpr hzw⟩
                obtain ⟨vz, hvzN⟩ := hz_ne
                have hvz_adj : G.Adj z vz := (G.mem_neighborFinset z vz).mp hvzN
                let D : Finset V := insert vz (insert x1 ({b1} : Finset V))
                have hD_card : D.card ≤ 3 := by
                  have h1 := card_insert_le (a := vz) (s := insert x1 ({b1} : Finset V))
                  have h2 := card_insert_le (a := x1) (s := ({b1} : Finset V))
                  rw [card_singleton] at h2; dsimp only [D]; omega
                have hD_conn : IsConnectedSet G D := by
                  have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1) (hb1_all x1 hx1S).symm
                  rcases hpart_all vz with hveq | hvS | hvW | hvR
                  · exact absurd (hveq ▸ hvz_adj) G.irrefl
                  · exact isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self b1)) (hb1_all vz hvS).symm
                  · exact isConnectedSet_insert_of_adj G h1 (mem_insert_self x1 _) (hx1W1 vz hvW).symm
                  · rw [hR_pair] at hvR
                    rcases mem_insert.mp hvR with hveq | hv'
                    · exact isConnectedSet_insert_of_adj G h1 (mem_insert_self x1 _) (hveq ▸ hx1rx)
                    · exact isConnectedSet_insert_of_adj G h1 (mem_insert_self x1 _) ((mem_singleton.mp hv') ▸ hx1ry)
                have hD_dom : IsDomSet G D := by
                  intro v
                  rcases hpart_all v with hveq | hvS | hvW | hvR
                  · exact ⟨vz, mem_insert_self vz _, by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z vz).mpr hvz_adj)⟩
                  · exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1)),
                      mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr (hb1_all v hvS).symm)⟩
                  · exact ⟨x1, mem_insert_of_mem (mem_insert_self x1 _),
                      mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr (hx1W1 v hvW).symm)⟩
                  · rw [hR_pair] at hvR
                    rcases mem_insert.mp hvR with hveq | hv'
                    · exact ⟨x1, mem_insert_of_mem (mem_insert_self x1 _), by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset rx x1).mpr hx1rx)⟩
                    · exact ⟨x1, mem_insert_of_mem (mem_insert_self x1 _), by rw [mem_singleton.mp hv']; exact mem_insert_of_mem ((G.mem_neighborFinset ry x1).mpr hx1ry)⟩
                have hls := ls_ge_of_cds G D hD_conn hD_dom
                have hle : (12 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
                  exact_mod_cast (show 12 ≤ Fintype.card V - D.card by omega)
                linarith
        · exfalso; push Not at hS2
          obtain ⟨x0, hx0S, hx0_le1⟩ := hS2
          have hWnZ_le1 : (W1 \ G.neighborFinset z).card ≤ 1 := by
            have hsub : W1 \ G.neighborFinset z ⊆ G.neighborFinset x0 ∩ W1 := fun w hw => by
              have hwW := (mem_sdiff.mp hw).1
              have hwnz : ¬ G.Adj z w := fun h => (mem_sdiff.mp hw).2 ((G.mem_neighborFinset z w).mpr h)
              exact mem_inter.mpr ⟨(G.mem_neighborFinset x0 w).mpr (hW1_full w hwW hwnz x0 hx0S).symm, hwW⟩
            have := card_le_card hsub; omega
          have hNz_eq : G.neighborFinset z ⊆ W1 := by
            have hsd : (W1 \ G.neighborFinset z).card = W1.card - (G.neighborFinset z ∩ W1).card := by
              have : W1 \ G.neighborFinset z = W1 \ (G.neighborFinset z ∩ W1) := by ext y; simp
              rw [this, Finset.card_sdiff_of_subset inter_subset_right]
            have h1 := card_le_card (inter_subset_left : G.neighborFinset z ∩ W1 ⊆ G.neighborFinset z)
            rw [G.card_neighborFinset_eq_degree] at h1
            have heq := Finset.eq_of_subset_of_card_le (inter_subset_left : G.neighborFinset z ∩ W1 ⊆ G.neighborFinset z)
              (by rw [G.card_neighborFinset_eq_degree]; omega)
            rw [← heq]; exact inter_subset_right
          have hNz_c : (G.neighborFinset z).card = 5 := by
            have hsd : (W1 \ G.neighborFinset z).card = W1.card - (G.neighborFinset z).card := Finset.card_sdiff_of_subset hNz_eq
            rw [G.card_neighborFinset_eq_degree] at hsd ⊢; omega
          have hNz_W1_eq : ∀ w ∈ G.neighborFinset z, ¬ G.Adj w x0 := by
            intro w hw hadj
            have hsub : insert w (W1 \ G.neighborFinset z) ⊆ G.neighborFinset x0 ∩ W1 := fun y hy => by
              rcases mem_insert.mp hy with hyeq | hy'
              · rw [hyeq]; exact mem_inter.mpr ⟨(G.mem_neighborFinset x0 w).mpr hadj.symm, hNz_eq hw⟩
              · have hyW := (mem_sdiff.mp hy').1
                have hynz : ¬ G.Adj z y := fun h => (mem_sdiff.mp hy').2 ((G.mem_neighborFinset z y).mpr h)
                exact mem_inter.mpr ⟨(G.mem_neighborFinset x0 y).mpr (hW1_full y hyW hynz x0 hx0S).symm, hyW⟩
            have hc := card_le_card hsub
            rw [card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 hw), Finset.card_sdiff_of_subset hNz_eq] at hc; omega
          have hNz_full : ∀ w ∈ G.neighborFinset z, ∀ x ∈ S.erase x0, G.Adj w x := fun w hw => by
            have hsub : G.neighborFinset w ∩ S ⊆ S.erase x0 := fun x hx =>
              mem_erase.mpr ⟨fun h => hNz_W1_eq w hw (h ▸ (G.mem_neighborFinset w x).mp (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
            have hd := hW1_degS w (hNz_eq hw)
            have heq := Finset.eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hx0S]; omega)
            intro x hx; rw [← heq] at hx; exact (G.mem_neighborFinset w x).mp (mem_inter.mp hx).1
          have hx0_S : 3 ≤ (G.neighborFinset x0 ∩ S.erase x0).card := by
            have hsub : G.neighborFinset x0 ⊆ (G.neighborFinset x0 ∩ W1) ∪ (R ∪ (G.neighborFinset x0 ∩ S.erase x0)) := fun y hy => by
              have hadj := (G.mem_neighborFinset x0 y).mp hy
              rcases hpart_all y with hyeq | hyS | hyW | hyR
              · exfalso; exact (Finset.disjoint_left.mp hdisjSW1) hx0S (hNz_eq ((G.mem_neighborFinset z x0).mpr (hyeq ▸ hadj).symm))
              · exact mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨hy, mem_erase.mpr ⟨hadj.ne.symm, hyS⟩⟩))
              · exact mem_union_left _ (mem_inter.mpr ⟨hy, hyW⟩)
              · exact mem_union_right _ (mem_union_left _ hyR)
            have h1 := card_le_card hsub
            have h2 := card_union_le (G.neighborFinset x0 ∩ W1) (R ∪ (G.neighborFinset x0 ∩ S.erase x0))
            have h3 := card_union_le R (G.neighborFinset x0 ∩ S.erase x0)
            have hdeg := hrest x0 (fun h => hzS (h ▸ hx0S)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
          let A0 := G.neighborFinset x0 ∩ S.erase x0
          let A1 := G.neighborFinset rx ∩ S.erase x0
          let A2 := G.neighborFinset ry ∩ S.erase x0
          have hA1c : 3 ≤ A1.card := by
            have h1 := hR_degS rx hrxR
            have hsub : G.neighborFinset rx ∩ S ⊆ insert x0 A1 := fun y hy => by
              by_cases hyx : y = x0; rw [hyx]; exact mem_insert_self x0 _
              exact mem_insert_of_mem (mem_inter.mpr ⟨(mem_inter.mp hy).1, mem_erase.mpr ⟨hyx, (mem_inter.mp hy).2⟩⟩)
            have h2 := card_le_card hsub; have h3 := card_insert_le (a := x0) (s := A1); omega
          have hA2c : 3 ≤ A2.card := by
            have h1 := hR_degS ry hryR
            have hsub : G.neighborFinset ry ∩ S ⊆ insert x0 A2 := fun y hy => by
              by_cases hyx : y = x0; rw [hyx]; exact mem_insert_self x0 _
              exact mem_insert_of_mem (mem_inter.mpr ⟨(mem_inter.mp hy).1, mem_erase.mpr ⟨hyx, (mem_inter.mp hy).2⟩⟩)
            have h2 := card_le_card hsub; have h3 := card_insert_le (a := x0) (s := A2); omega
          have hA12_pos : 0 < (A1 ∩ A2).card := by
            have hu : A1 ∪ A2 ⊆ S.erase x0 := union_subset inter_subset_right inter_subset_right
            have hc := card_le_card hu; rw [card_erase_of_mem hx0S] at hc
            have hcu := card_union_add_card_inter A1 A2; omega
          obtain ⟨x1, hx1⟩ := card_pos.mp hA12_pos
          have hx1S' : x1 ∈ S.erase x0 := (mem_inter.mp (mem_inter.mp hx1).1).2
          have hx1rx : G.Adj rx x1 := (G.mem_neighborFinset rx x1).mp (mem_inter.mp (mem_inter.mp hx1).1).1
          have hx1ry : G.Adj ry x1 := (G.mem_neighborFinset ry x1).mp (mem_inter.mp (mem_inter.mp hx1).2).1
          have hA0c : 3 ≤ A0.card := hx0_S
          obtain ⟨x2, hx2⟩ := card_pos.mp (by omega : 0 < A0.card)
          have hx2S' : x2 ∈ S.erase x0 := (mem_inter.mp hx2).2
          have hx2x0 : G.Adj x0 x2 := (G.mem_neighborFinset x0 x2).mp (mem_inter.mp hx2).1
          obtain ⟨w0, hw0Nz⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset z).card)
          let D : Finset V := insert x2 (insert x1 ({w0} : Finset V))
          have hD_card : D.card ≤ 3 := by
            have h1 := card_insert_le (a := x2) (s := insert x1 ({w0} : Finset V))
            have h2 := card_insert_le (a := x1) (s := ({w0} : Finset V))
            rw [card_singleton] at h2; dsimp only [D]; omega
          have hD_conn : IsConnectedSet G D := by
            have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G w0) (mem_singleton_self w0)
              (hNz_full w0 hw0Nz x1 hx1S').symm
            exact isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self w0))
              (hNz_full w0 hw0Nz x2 hx2S').symm
          have hD_dom : IsDomSet G D := by
            intro v
            rcases hpart_all v with hveq | hvS | hvW | hvR
            · exact ⟨w0, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self w0)), by rw [hveq]; exact mem_insert_of_mem hw0Nz⟩
            · by_cases hvx0 : v = x0
              · exact ⟨x2, mem_insert_self x2 _, by rw [hvx0]; exact mem_insert_of_mem ((G.mem_neighborFinset x0 x2).mpr hx2x0)⟩
              · exact ⟨w0, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self w0)),
                  mem_insert_of_mem ((G.mem_neighborFinset v w0).mpr (hNz_full w0 hw0Nz v (mem_erase.mpr ⟨hvx0, hvS⟩)).symm)⟩
            · by_cases hvNz : v ∈ G.neighborFinset z
              · exact ⟨x1, mem_insert_of_mem (mem_insert_self x1 _), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr (hNz_full v hvNz x1 hx1S'))⟩
              · exact ⟨x1, mem_insert_of_mem (mem_insert_self x1 _), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr
                  (hW1_full v hvW (fun h => hvNz ((G.mem_neighborFinset z v).mpr h)) x1 (mem_erase.mp hx1S').2))⟩
            · rw [hR_pair] at hvR
              rcases mem_insert.mp hvR with hveq | hv'
              · exact ⟨x1, mem_insert_of_mem (mem_insert_self x1 _), by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset rx x1).mpr hx1rx)⟩
              · exact ⟨x1, mem_insert_of_mem (mem_insert_self x1 _), by rw [mem_singleton.mp hv']; exact mem_insert_of_mem ((G.mem_neighborFinset ry x1).mpr hx1ry)⟩
          have hls := ls_ge_of_cds G D hD_conn hD_dom
          have hle : (12 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
            exact_mod_cast (show 12 ≤ Fintype.card V - D.card by omega)
          linarith
      · exfalso
        have hR_nbr : ∀ r ∈ R, G.neighborFinset r ⊆ insert z S := fun r hr x hx => by
          have hadj := (G.mem_neighborFinset r x).mp hx
          have hri : r ∈ fib i0 := hR_fib ▸ hr
          obtain ⟨⟨hrz, hrS⟩, hfr⟩ := (mem_filter.mp hri).2
          by_cases hxz : x = z
          · rw [hxz]; exact mem_insert_self z S
          · by_cases hxS : x ∈ S
            · exact mem_insert_of_mem hxS
            · exfalso
              have hxR : x ∈ R := by
                rw [hR_fib]; exact mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨r, hrz, hrS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfr⟩
              rw [hR_pair] at hr hxR
              rcases mem_insert.mp hr with hreq | hr' <;> rcases mem_insert.mp hxR with hxeq | hx'
              · exact G.irrefl (hreq ▸ hxeq ▸ hadj)
              · exact hrxry_adj (hreq ▸ (mem_singleton.mp hx') ▸ hadj)
              · exact hrxry_adj ((mem_singleton.mp hr') ▸ hxeq ▸ hadj).symm
              · exact G.irrefl ((mem_singleton.mp hr') ▸ (mem_singleton.mp hx') ▸ hadj)
        have hR_full : ∀ r ∈ R, ¬ G.Adj z r → ∀ x ∈ S, G.Adj r x := fun r hr hnz => by
          have hsub : G.neighborFinset r ⊆ S := fun x hx => by
            rcases mem_insert.mp (hR_nbr r hr hx) with hxz | hxS
            · exact absurd (hxz ▸ (G.mem_neighborFinset r x).mp hx).symm hnz
            · exact hxS
          have hdeg := hrest r (fun h => hzR (h ▸ hr)); rw [← G.card_neighborFinset_eq_degree] at hdeg
          have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
          intro x hx; rw [← heq] at hx; exact (G.mem_neighborFinset r x).mp hx
        have hR_miss : ∀ r ∈ R, (S.filter (fun x => ¬ G.Adj x r)).card ≤ 1 := fun r hr => by
          have hsub : G.neighborFinset r ⊆ insert z (G.neighborFinset r ∩ S) := fun x hx => by
            rcases mem_insert.mp (hR_nbr r hr hx) with hxz | hxS
            · rw [hxz]; exact mem_insert_self z _
            · exact mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩)
          have h1 := (card_le_card hsub).trans (card_insert_le z _)
          have hdeg := hrest r (fun h => hzR (h ▸ hr)); rw [← G.card_neighborFinset_eq_degree] at hdeg
          have h3 : S.filter (fun x => G.Adj x r) = G.neighborFinset r ∩ S := by
            ext x; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
          have h4 := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => G.Adj x r)
          rw [h3] at h4; omega
        exact delZ_smallDelta_a1_noedge_absurd_s6 G hConn z hn hrest hdz hLs S (W1 ∪ R) hzS
          (fun h => by rcases mem_union.mp h with h1 | h2; exact hzW1 h1; exact hzR h2)
          (Finset.disjoint_union_right.mpr ⟨hdisjSW1, hdisjSR⟩) hScard
          (by rw [card_union_of_disjoint hdisjW1R]; omega)
          (fun v => by rcases hpart_all v with h1 | h2 | h3 | h4; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (mem_union_left R h3)); exact Or.inr (Or.inr (mem_union_right W1 h4)))
          (fun w hw => by rcases mem_union.mp hw with h1 | h2; exact hW1_full w h1; exact hR_full w h2)
          (fun w hw => by rcases mem_union.mp hw with h1 | h2; exact hW1_miss w h1; exact hR_miss w h2)
  · exfalso
    have hW1_ge : 5 ≤ W1.card := by omega
    have hR_miss4 : ∀ v ∈ R, (S.filter (fun x => ¬ G.Adj x v)).card ≤ 3 := fun v hv => by
      have h1 := hR_degS v hv
      have h2 : S.filter (fun x => G.Adj x v) = G.neighborFinset v ∩ S := by
        ext x; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
      have h3 := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => G.Adj x v)
      rw [h2] at h3; omega
    by_cases hWnZ : ∃ b1 ∈ W1, ¬ G.Adj z b1
    · obtain ⟨b1, hb1W, hb1nz⟩ := hWnZ
      have hb1_all : ∀ x ∈ S, G.Adj b1 x := hW1_full b1 hb1W hb1nz
      obtain ⟨x1, hx1S, x2, hx2S, hx12, hM0⟩ := exists_ordered_pair_avg G S S R (Subset.refl S) (r := 3) (m := 0) hR_miss4 (by
        have h1 : R.card * 6 ≤ 4 * 6 := Nat.mul_le_mul_right 6 hR_le
        rw [hScard]; omega)
      have hR_dom : ∀ v ∈ R, G.Adj x1 v ∨ G.Adj x2 v := fun v hv => by
        by_contra h; push Not at h
        have hpos : 0 < (R.filter (fun v => ¬ G.Adj x1 v ∧ ¬ G.Adj x2 v)).card :=
          card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, h⟩⟩
        omega
      have hW1_dom : ∀ w ∈ W1, G.Adj x1 w ∨ G.Adj x2 w := fun w hw => by
        by_contra h; push Not at h
        have hsub : ({x1, x2} : Finset V) ⊆ S.filter (fun x => ¬ G.Adj x w) := fun y hy => by
          rcases mem_insert.mp hy with hyeq | hy'
          · rw [hyeq]; exact mem_filter.mpr ⟨hx1S, h.1⟩
          · rw [mem_singleton.mp hy']; exact mem_filter.mpr ⟨hx2S, h.2⟩
        have hc := card_le_card hsub; rw [card_pair hx12] at hc; have hm := hW1_miss w hw; omega
      have hz_ne : (G.neighborFinset z).Nonempty := by
        obtain ⟨p⟩ := hConn z b1
        cases p with
        | nil => exact absurd hb1W hzW1
        | cons hzw _ => exact ⟨_, (G.mem_neighborFinset z _).mpr hzw⟩
      obtain ⟨vz, hvzN⟩ := hz_ne
      have hvz_adj : G.Adj z vz := (G.mem_neighborFinset z vz).mp hvzN
      let D : Finset V := insert vz (insert x2 (insert x1 ({b1} : Finset V)))
      have hD_card : D.card ≤ 4 := by
        have h1 := card_insert_le (a := vz) (s := insert x2 (insert x1 ({b1} : Finset V)))
        have h2 := card_insert_le (a := x2) (s := insert x1 ({b1} : Finset V))
        have h3 := card_insert_le (a := x1) (s := ({b1} : Finset V))
        rw [card_singleton] at h3; dsimp only [D]; omega
      have hD_conn : IsConnectedSet G D := by
        have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1) (hb1_all x1 hx1S).symm
        have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self b1)) (hb1_all x2 hx2S).symm
        rcases hpart_all vz with hveq | hvS | hvW | hvR
        · exact absurd (hveq ▸ hvz_adj) G.irrefl
        · exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1))) (hb1_all vz hvS).symm
        · rcases hW1_dom vz hvW with ha1 | ha2
          · exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_self x1 _)) ha1.symm
          · exact isConnectedSet_insert_of_adj G h2 (mem_insert_self x2 _) ha2.symm
        · rcases hR_dom vz hvR with ha1 | ha2
          · exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_self x1 _)) ha1.symm
          · exact isConnectedSet_insert_of_adj G h2 (mem_insert_self x2 _) ha2.symm
      have hD_dom : IsDomSet G D := by
        intro v
        rcases hpart_all v with hveq | hvS | hvW | hvR
        · exact ⟨vz, mem_insert_self vz _, by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z vz).mpr hvz_adj)⟩
        · exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1))),
            mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr (hb1_all v hvS).symm)⟩
        · rcases hW1_dom v hvW with ha1 | ha2
          · exact ⟨x1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self x1 _)), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr ha1.symm)⟩
          · exact ⟨x2, mem_insert_of_mem (mem_insert_self x2 _), mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr ha2.symm)⟩
        · rcases hR_dom v hvR with ha1 | ha2
          · exact ⟨x1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self x1 _)), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr ha1.symm)⟩
          · exact ⟨x2, mem_insert_of_mem (mem_insert_self x2 _), mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr ha2.symm)⟩
      have hls := ls_ge_of_cds G D hD_conn hD_dom
      have hle : (12 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
        exact_mod_cast (show 12 ≤ Fintype.card V - D.card by omega)
      linarith
    · push Not at hWnZ
      have hNz_eq : G.neighborFinset z = W1 := by
        have hsub : W1 ⊆ G.neighborFinset z := fun w hw => (G.mem_neighborFinset z w).mpr (hWnZ w hw)
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree]; omega)).symm
      have hW1_5 : W1.card = 5 := by
        have hle : W1.card ≤ G.degree z := by
          rw [← G.card_neighborFinset_eq_degree]
          exact card_le_card (fun w hw => (G.mem_neighborFinset z w).mpr (hWnZ w hw))
        omega
      have hR_4 : R.card = 4 := by omega
      have hI2_2 : I2.card = 2 := by omega
      have hR_miss1 : ∀ v ∈ R, (S.filter (fun x => ¬ G.Adj x v)).card ≤ 2 := by
        intro v hv
        simp only [R, mem_biUnion, I2, mem_filter, mem_univ, true_and] at hv
        obtain ⟨i, hi2, hvi⟩ := hv; obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hvi).2
        have hiI2 : i ∈ I2 := mem_filter.mpr ⟨mem_univ i, hi2⟩
        obtain ⟨j, hj⟩ := card_pos.mp (by rw [card_erase_of_mem hiI2]; omega : 0 < (I2.erase i).card)
        have hji : j ≠ i := (mem_erase.mp hj).1
        have hj2 : 2 ≤ (fib j).card := (mem_filter.mp (mem_erase.mp hj).2).2
        have hsumR : ∑ k ∈ I2, (fib k).card = 4 := by
          rw [← card_biUnion (hfib_disj.subset (subset_univ _))]; exact hR_4
        have hsp := Finset.add_sum_erase I2 (fun k => (fib k).card) hiI2
        have hsum_er : ∑ k ∈ I2.erase i, (fib k).card = (fib j).card := by
          have hj_eq : I2.erase i = {j} :=
            (Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr hj) (by rw [card_singleton, card_erase_of_mem hiI2]; omega)).symm
          rw [hj_eq, sum_singleton]
        have hfib_i_2 : (fib i).card = 2 := by omega
        have hvz_not : ¬ G.Adj z v := fun hadj => by
          have hvW : v ∈ W1 := hNz_eq ▸ (G.mem_neighborFinset z v).mpr hadj
          simp only [W1, mem_biUnion] at hvW
          obtain ⟨k, hk1, hvk⟩ := hvW
          have hne : k ≠ i := fun h => (Finset.disjoint_left.mp hI_disj) hk1 (h ▸ hiI2)
          exact (Finset.disjoint_left.mp (hfib_disj (mem_univ k) (mem_univ i) hne)) hvk hvi
        have hsub : G.neighborFinset v ⊆ ((fib i).erase v) ∪ (G.neighborFinset v ∩ S) := fun x hx => by
          have hadj := (G.mem_neighborFinset v x).mp hx
          by_cases hxz : x = z
          · exact absurd (hxz ▸ hadj).symm hvz_not
          · by_cases hxS : x ∈ S
            · exact mem_union_right _ (mem_inter.mpr ⟨hx, hxS⟩)
            · refine mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, ?_⟩)
              exact mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩
        have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
        have h1 := (card_le_card hsub).trans (card_union_le ((fib i).erase v) (G.neighborFinset v ∩ S))
        rw [card_erase_of_mem hvi, hfib_i_2] at h1
        have h2 : S.filter (fun x => G.Adj x v) = G.neighborFinset v ∩ S := by
          ext x; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
        have h3 := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => G.Adj x v)
        rw [h2] at h3; omega
      obtain ⟨b1, hb1W⟩ := card_pos.mp (by omega : 0 < W1.card)
      let Nb1 := G.neighborFinset b1 ∩ S
      have hNb1c : 5 ≤ Nb1.card := hW1_degS b1 hb1W
      have hR_miss_Nb1 : ∀ v ∈ R, (Nb1.filter (fun x => ¬ G.Adj x v)).card ≤ 2 := fun v hv =>
        le_trans (card_le_card (Finset.filter_subset_filter _ inter_subset_right)) (hR_miss1 v hv)
      obtain ⟨x1, hx1N, x2, hx2N, hx12, hM0⟩ := exists_ordered_pair_avg G Nb1 Nb1 R (Subset.refl Nb1) (r := 2) (m := 0) hR_miss_Nb1 (by
        have h1 : R.card * 2 ≤ 4 * 2 := Nat.mul_le_mul_right 2 hR_4.le
        have h2 : 5 * 4 ≤ Nb1.card * (Nb1.card - 1) := Nat.mul_le_mul (by omega) (by omega)
        omega)
      have hx1S : x1 ∈ S := (mem_inter.mp hx1N).2
      have hx2S : x2 ∈ S := (mem_inter.mp hx2N).2
      have hx1b1 : G.Adj b1 x1 := (G.mem_neighborFinset b1 x1).mp (mem_inter.mp hx1N).1
      have hx2b1 : G.Adj b1 x2 := (G.mem_neighborFinset b1 x2).mp (mem_inter.mp hx2N).1
      have hR_dom : ∀ v ∈ R, G.Adj x1 v ∨ G.Adj x2 v := fun v hv => by
        by_contra h; push Not at h
        have hpos : 0 < (R.filter (fun v => ¬ G.Adj x1 v ∧ ¬ G.Adj x2 v)).card :=
          card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, h⟩⟩
        omega
      have hW1_dom : ∀ w ∈ W1, G.Adj x1 w ∨ G.Adj x2 w := fun w hw => by
        by_contra h; push Not at h
        have hsub : ({x1, x2} : Finset V) ⊆ S.filter (fun x => ¬ G.Adj x w) := fun y hy => by
          rcases mem_insert.mp hy with hyeq | hy'
          · rw [hyeq]; exact mem_filter.mpr ⟨hx1S, h.1⟩
          · rw [mem_singleton.mp hy']; exact mem_filter.mpr ⟨hx2S, h.2⟩
        have hc := card_le_card hsub; rw [card_pair hx12] at hc; have hm := hW1_miss w hw; omega
      by_cases hSN : S ⊆ Nb1
      · let D : Finset V := insert x2 (insert x1 ({b1} : Finset V))
        have hD_card : D.card ≤ 4 := by
          have h1 := card_insert_le (a := x2) (s := insert x1 ({b1} : Finset V))
          have h2 := card_insert_le (a := x1) (s := ({b1} : Finset V))
          rw [card_singleton] at h2; dsimp only [D]; omega
        have hD_conn : IsConnectedSet G D := by
          have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1) hx1b1.symm
          exact isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self b1)) hx2b1.symm
        have hD_dom : IsDomSet G D := by
          intro v
          rcases hpart_all v with hveq | hvS | hvW | hvR
          · exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1)),
              by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z b1).mpr (hWnZ b1 hb1W))⟩
          · exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1)),
              mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr ((G.mem_neighborFinset b1 v).mp (mem_inter.mp (hSN hvS)).1).symm)⟩
          · rcases hW1_dom v hvW with ha1 | ha2
            · exact ⟨x1, mem_insert_of_mem (mem_insert_self x1 _), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr ha1.symm)⟩
            · exact ⟨x2, mem_insert_self x2 _, mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr ha2.symm)⟩
          · rcases hR_dom v hvR with ha1 | ha2
            · exact ⟨x1, mem_insert_of_mem (mem_insert_self x1 _), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr ha1.symm)⟩
            · exact ⟨x2, mem_insert_self x2 _, mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr ha2.symm)⟩
        have hls := ls_ge_of_cds G D hD_conn hD_dom
        have hle : (12 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
          exact_mod_cast (show 12 ≤ Fintype.card V - D.card by omega)
        linarith
      · obtain ⟨s0, hs0S, hs0nN⟩ := Finset.not_subset.mp hSN
        have hs0_uniq : ∀ x ∈ S, x ≠ s0 → x ∈ Nb1 := fun x hx hne => by
          by_contra hxn
          have hsub : ({x, s0} : Finset V) ⊆ S \ Nb1 := fun y hy => by
            rcases mem_insert.mp hy with hyeq | hy'
            · rw [hyeq]; exact mem_sdiff.mpr ⟨hx, hxn⟩
            · rw [mem_singleton.mp hy']; exact mem_sdiff.mpr ⟨hs0S, hs0nN⟩
          have h1 := card_le_card hsub; rw [card_pair hne] at h1
          have hsub2 : Nb1 ⊆ S := fun y hy => (mem_inter.mp hy).2
          have h2 : (S \ Nb1).card ≤ 1 := by
            rw [Finset.card_sdiff_of_subset hsub2, hScard]; omega
          omega
        have hy_ex : ∃ y, y ≠ z ∧ G.Adj s0 y := by
          have hsub : G.neighborFinset s0 ⊆ insert z ((G.neighborFinset s0).erase z) := fun y hy => by
            by_cases hyz : y = z; rw [hyz]; exact mem_insert_self z _
            exact mem_insert_of_mem (mem_erase.mpr ⟨hyz, hy⟩)
          have h1 := (card_le_card hsub).trans (card_insert_le z _)
          have hdeg := hrest s0 (fun h => hzS (h ▸ hs0S)); rw [← G.card_neighborFinset_eq_degree] at hdeg
          obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < ((G.neighborFinset s0).erase z).card)
          exact ⟨y, (mem_erase.mp hy).1, (G.mem_neighborFinset s0 y).mp (mem_erase.mp hy).2⟩
        obtain ⟨y, hyz, hs0y⟩ := hy_ex
        let D : Finset V := insert y (insert x2 (insert x1 ({b1} : Finset V)))
        have hD_card : D.card ≤ 4 := by
          have h1 := card_insert_le (a := y) (s := insert x2 (insert x1 ({b1} : Finset V)))
          have h2 := card_insert_le (a := x2) (s := insert x1 ({b1} : Finset V))
          have h3 := card_insert_le (a := x1) (s := ({b1} : Finset V))
          rw [card_singleton] at h3; dsimp only [D]; omega
        have hD_conn : IsConnectedSet G D := by
          have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1) hx1b1.symm
          have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self b1)) hx2b1.symm
          rcases hpart_all y with hyeq | hyS | hyW | hyR
          · exact absurd hyeq hyz
          · have hyN : y ∈ Nb1 := hs0_uniq y hyS hs0y.ne.symm
            exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1)))
              ((G.mem_neighborFinset b1 y).mp (mem_inter.mp hyN).1).symm
          · rcases hW1_dom y hyW with ha1 | ha2
            · exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_self x1 _)) ha1.symm
            · exact isConnectedSet_insert_of_adj G h2 (mem_insert_self x2 _) ha2.symm
          · rcases hR_dom y hyR with ha1 | ha2
            · exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_self x1 _)) ha1.symm
            · exact isConnectedSet_insert_of_adj G h2 (mem_insert_self x2 _) ha2.symm
        have hD_dom : IsDomSet G D := by
          intro v
          rcases hpart_all v with hveq | hvS | hvW | hvR
          · exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1))),
              by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z b1).mpr (hWnZ b1 hb1W))⟩
          · by_cases hvs0 : v = s0
            · exact ⟨y, mem_insert_self y _, by rw [hvs0]; exact mem_insert_of_mem ((G.mem_neighborFinset s0 y).mpr hs0y)⟩
            · exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1))),
                mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr ((G.mem_neighborFinset b1 v).mp (mem_inter.mp (hs0_uniq v hvS hvs0)).1).symm)⟩
          · rcases hW1_dom v hvW with ha1 | ha2
            · exact ⟨x1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self x1 _)), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr ha1.symm)⟩
            · exact ⟨x2, mem_insert_of_mem (mem_insert_self x2 _), mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr ha2.symm)⟩
          · rcases hR_dom v hvR with ha1 | ha2
            · exact ⟨x1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self x1 _)), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr ha1.symm)⟩
            · exact ⟨x2, mem_insert_of_mem (mem_insert_self x2 _), mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr ha2.symm)⟩
        have hls := ls_ge_of_cds G D hD_conn hD_dom
        have hle : (12 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
          exact_mod_cast (show 12 ≤ Fintype.card V - D.card by omega)
        linarith

/-! ### Case 5: `k = 7` (`a = 2`, `S.card = 7`, `Δ = 4`, `8` singletons) -/

private lemma delZ_smallDelta_a2_s6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hn : Fintype.card V = 16)
    (hrest : ∀ v : V, v ≠ z → 6 ≤ G.degree v)
    (hdz : G.degree z < 6) (hLs : Ls G < 12)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 7)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 8)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    IsTraceable G := by
  classical
  let fib : Fin 8 → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 8)) fib := by
    intro i _ j _ hij; change Disjoint (fib i) (fib j); rw [Finset.disjoint_left]
    intro w hw1 hw2; simp only [fib, mem_filter, mem_univ, true_and] at hw1 hw2
    exact hij (hw1.choose_spec.symm.trans hw2.choose_spec)
  have hfib_ne : ∀ i : Fin 8, 1 ≤ (fib i).card := fun i => by
    obtain ⟨u, hu⟩ := hf i; exact card_pos.mpr ⟨u.1, mem_filter.mpr ⟨mem_univ u.1, u.2, hu⟩⟩
  let W1 : Finset V := Finset.univ.biUnion fib
  have hunion_eq : W1 ∪ insert z S = Finset.univ := by
    ext w; simp only [W1, mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hwz : w = z
    · exact Or.inr (Or.inl hwz)
    · by_cases hwS : w ∈ S
      · exact Or.inr (Or.inr hwS)
      · exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
  have hdisj_zS : Disjoint W1 (insert z S) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    simp only [W1, mem_biUnion, mem_univ, true_and, fib, mem_filter] at hw1
    obtain ⟨_, ⟨hwz, hwS⟩, _⟩ := hw1
    rcases mem_insert.mp hw2 with hweq | hwS'
    · exact hwz hweq
    · exact hwS hwS'
  have hW1c : W1.card = 8 := by
    have h := congrArg Finset.card hunion_eq
    rw [card_union_of_disjoint hdisj_zS, card_insert_of_notMem hzS, card_univ] at h; omega
  have hfib_one : ∀ i : Fin 8, (fib i).card = 1 := fun i => by
    have hsum : ∑ j : Fin 8, (fib j).card = 8 := by rw [← card_biUnion hfib_disj]; exact hW1c
    have hother : 7 ≤ ∑ j ∈ Finset.univ.erase i, (fib j).card := by
      calc 7 = ∑ _j ∈ Finset.univ.erase i, 1 := by
            rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        _ ≤ _ := Finset.sum_le_sum fun j _ => hfib_ne j
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i)
    have htot : (fib i).card + ∑ j ∈ Finset.univ.erase i, (fib j).card = 8 := by rw [hsplit]; exact hsum
    have h1 := hfib_ne i; omega
  have hzW1 : z ∉ W1 := fun h => (Finset.disjoint_left.mp hdisj_zS) h (mem_insert_self z S)
  have hdisjSW1 : Disjoint S W1 := by
    rw [Finset.disjoint_left]; intro x hxS hxW
    exact (Finset.disjoint_left.mp hdisj_zS) hxW (mem_insert_of_mem hxS)
  have hpart : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W1 := fun v => by
    have := hunion_eq ▸ mem_univ v
    rcases mem_union.mp this with hW | hzS'
    · exact Or.inr (Or.inr hW)
    · rcases mem_insert.mp hzS' with hveq | hS
      · exact Or.inl hveq
      · exact Or.inr (Or.inl hS)
  have hW1_nbr : ∀ w ∈ W1, G.neighborFinset w ⊆ insert z S := fun w hw => by
    obtain ⟨i, _, hwi⟩ := mem_biUnion.mp hw
    obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hwi).2
    intro x hx; have hadj := (G.mem_neighborFinset w x).mp hx
    by_cases hxz : x = z
    · rw [hxz]; exact mem_insert_self z S
    · by_cases hxS : x ∈ S
      · exact mem_insert_of_mem hxS
      · exfalso
        have hxi : x ∈ fib i := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩
        have hpair : ({w, x} : Finset V) ⊆ fib i := fun y hy => by
          rcases mem_insert.mp hy with hyeq | hy'
          · rw [hyeq]; exact hwi
          · rw [mem_singleton.mp hy']; exact hxi
        have := card_le_card hpair; rw [card_pair hadj.ne, hfib_one i] at this; omega
  have hW1_degS : ∀ w ∈ W1, 5 ≤ (G.neighborFinset w ∩ S).card := fun w hw => by
    have hsub : G.neighborFinset w ⊆ insert z (G.neighborFinset w ∩ S) := fun x hx => by
      rcases mem_insert.mp (hW1_nbr w hw hx) with hxz | hxS
      · rw [hxz]; exact mem_insert_self z _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩)
    have h1 := card_le_card hsub; have h2 := card_insert_le (a := z) (s := G.neighborFinset w ∩ S)
    have hdeg := hrest w (fun h => hzW1 (by rw [← h]; exact hw)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hW1_degS_nz : ∀ w ∈ W1, ¬ G.Adj z w → 6 ≤ (G.neighborFinset w ∩ S).card := fun w hw hnz => by
    have hsub : G.neighborFinset w ⊆ G.neighborFinset w ∩ S := fun x hx => by
      rcases mem_insert.mp (hW1_nbr w hw hx) with hxz | hxS
      · exact absurd (by rw [← hxz]; exact ((G.mem_neighborFinset w x).mp hx).symm) hnz
      · exact mem_inter.mpr ⟨hx, hxS⟩
    have h1 := card_le_card hsub
    have hdeg := hrest w (fun h => hzW1 (by rw [← h]; exact hw)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hW1_miss_nz : ∀ w ∈ W1, ¬ G.Adj z w → (S.filter (fun x => ¬ G.Adj x w)).card ≤ 1 := fun w hw hnz => by
    have h1 := hW1_degS_nz w hw hnz
    have h2 : S.filter (fun x => G.Adj x w) = G.neighborFinset w ∩ S := by
      ext x; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
    have h3 := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => G.Adj x w)
    rw [h2] at h3; omega
  have hW1_miss_z : ∀ w ∈ W1, (S.filter (fun x => ¬ G.Adj x w)).card ≤ 2 := fun w hw => by
    have h1 := hW1_degS w hw
    have h2 : S.filter (fun x => G.Adj x w) = G.neighborFinset w ∩ S := by
      ext x; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
    have h3 := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => G.Adj x w)
    rw [h2] at h3; omega
  by_cases hNzW : ∃ z1 ∈ W1, G.Adj z z1
  · obtain ⟨z1, hz1W, hzz1⟩ := hNzW
    let W' := W1.erase z1
    have hW'c : W'.card = 7 := by rw [card_erase_of_mem hz1W]; omega
    have hdisjSW' : Disjoint S W' := Disjoint.mono_right (erase_subset z1 W1) hdisjSW1
    by_cases hS3 : ∀ x ∈ S, 3 ≤ (G.neighborFinset x ∩ W').card
    · have hore : ∀ x ∈ S, ∀ y ∈ W', ¬ G.Adj x y → 7 + 1 ≤ (G.neighborFinset x ∩ W').card + (G.neighborFinset y ∩ S).card :=
        fun x hx y hy _ => by have h1 := hS3 x hx; have h2 := hW1_degS y (mem_erase.mp hy).2; omega
      obtain ⟨fx, fy, hfx_inj, hfy_inj, hfx_S, hfy_W', hs1, hs2⟩ :=
        bipartite_hamCycle_of_ore G S W' hdisjSW' (k := 7) (by omega) hScard hW'c hore
      have hfx_surj : ∀ y ∈ S, ∃ i : Fin 7, fx i = y := fun y hy => by
        have hsub : Finset.univ.image fx ⊆ S := fun x hx => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hfx_S i
        have heq : Finset.univ.image fx = S :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hfx_inj, Finset.card_univ, Fintype.card_fin, hScard])
        have hmem : y ∈ Finset.univ.image fx := by rw [heq]; exact hy
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
        exact ⟨i, hi⟩
      obtain ⟨x0, hx0⟩ := card_pos.mp (by have := hW1_degS z1 hz1W; omega : 0 < (G.neighborFinset z1 ∩ S).card)
      obtain ⟨r, hfxr⟩ := hfx_surj x0 (mem_inter.mp hx0).2
      have hadj_z1r : G.Adj z1 (fx r) := hfxr ▸ (G.mem_neighborFinset z1 x0).mp (mem_inter.mp hx0).1
      obtain ⟨P, hP0, _, hPSW'⟩ := bipartiteCycle_path_xy G S W' hdisjSW' (by omega) fx fy hfx_inj hfy_inj hfx_S hfy_W' hs1 hs2 r
      have hz1_not : ∀ i, P.f i ≠ z1 := fun i h => by
        rcases mem_union.mp (h ▸ hPSW' i) with hS | hW'
        · exact (Finset.disjoint_left.mp hdisjSW1) hS hz1W
        · exact (mem_erase.mp hW').1 rfl
      let Q1 := P.consHead z1 hz1_not (hP0 ▸ hadj_z1r)
      have hz_not : ∀ i, Q1.f i ≠ z := fun i h => by
        dsimp only [Q1, PathVec.consHead] at h; split_ifs at h
        · exact hzW1 (h ▸ hz1W)
        · rcases mem_union.mp (h ▸ hPSW' _) with hS | hW'
          · exact hzS hS
          · exact hzW1 (mem_erase.mp hW').2
      let Q2 := Q1.consHead z hz_not (by simp [Q1, PathVec.consHead]; exact hzz1)
      exact isTraceable_of_pathVec_card G Q2 (by omega)
    · exfalso; push Not at hS3
      obtain ⟨x0, hx0S, hx0_le2⟩ := hS3
      have hWnZ_c : 3 ≤ (W' \ G.neighborFinset z).card := by
        have h1 : (G.neighborFinset z ∩ W').card ≤ 4 := by
          have hs' : G.neighborFinset z ∩ W' ⊆ (G.neighborFinset z).erase z1 := fun w hw =>
            mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hw).2).1, (mem_inter.mp hw).1⟩
          have hc := card_le_card hs'
          rw [card_erase_of_mem ((G.mem_neighborFinset z z1).mpr hzz1), G.card_neighborFinset_eq_degree] at hc; omega
        have hsd : (W' \ G.neighborFinset z).card = W'.card - (G.neighborFinset z ∩ W').card := by
          have : W' \ G.neighborFinset z = W' \ (G.neighborFinset z ∩ W') := by ext y; simp
          rw [this, Finset.card_sdiff_of_subset inter_subset_right]
        omega
      have hb1_ex : 0 < ((W' \ G.neighborFinset z) \ (G.neighborFinset x0 ∩ W')).card := by
        have h1 := card_le_card (inter_subset_right : (W' \ G.neighborFinset z) ∩ (G.neighborFinset x0 ∩ W') ⊆ G.neighborFinset x0 ∩ W')
        have hsd : ((W' \ G.neighborFinset z) \ (G.neighborFinset x0 ∩ W')).card =
            (W' \ G.neighborFinset z).card - ((W' \ G.neighborFinset z) ∩ (G.neighborFinset x0 ∩ W')).card := by
          have : (W' \ G.neighborFinset z) \ (G.neighborFinset x0 ∩ W') =
              (W' \ G.neighborFinset z) \ ((W' \ G.neighborFinset z) ∩ (G.neighborFinset x0 ∩ W')) := by ext y; simp
          rw [this, Finset.card_sdiff_of_subset inter_subset_left]
        omega
      obtain ⟨b1, hb1⟩ := card_pos.mp hb1_ex
      have hb1W' : b1 ∈ W' := (mem_sdiff.mp (mem_sdiff.mp hb1).1).1
      have hb1W : b1 ∈ W1 := (mem_erase.mp hb1W').2
      have hb1nz : ¬ G.Adj z b1 := fun h => (mem_sdiff.mp (mem_sdiff.mp hb1).1).2 ((G.mem_neighborFinset z b1).mpr h)
      have hb1nx0 : ¬ G.Adj x0 b1 := fun h => (mem_sdiff.mp hb1).2 (mem_inter.mpr ⟨(G.mem_neighborFinset x0 b1).mpr h, hb1W'⟩)
      let Nb1 := G.neighborFinset b1 ∩ S
      have hNb1_eq : Nb1 = S.erase x0 := by
        have hsub : Nb1 ⊆ S.erase x0 := fun x hx =>
          mem_erase.mpr ⟨fun h => hb1nx0 (by rw [← h]; exact ((G.mem_neighborFinset b1 x).mp (mem_inter.mp hx).1).symm), (mem_inter.mp hx).2⟩
        have h1 := hW1_degS_nz b1 hb1W hb1nz
        have hNb1c : Nb1.card = (G.neighborFinset b1 ∩ S).card := rfl
        exact Finset.eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hx0S]; omega)
      have hNb1c : Nb1.card = 6 := by rw [hNb1_eq, card_erase_of_mem hx0S]; omega
      let T0 := Nb1 ∩ G.neighborFinset x0
      let Bz := W1.filter (fun w => G.Adj z w)
      have hT0_Bz_strict : Bz.card * (2 * (2 - 1)) < (0 + 1) * (T0.card * (Nb1.card - 1)) := by
        by_cases hzx0 : G.Adj z x0
        · have hT0c : 2 ≤ T0.card := by
            have hT0eq : T0.card = (Nb1 ∩ G.neighborFinset x0).card := rfl
            have hsub : G.neighborFinset x0 ⊆ insert z (insert z1 ((G.neighborFinset x0 ∩ W') ∪ T0)) := fun y hy => by
              have hadj := (G.mem_neighborFinset x0 y).mp hy
              rcases hpart y with hyeq | hyS | hyW
              · rw [hyeq]; exact mem_insert_self z _
              · refine mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨?_, hy⟩)))
                rw [hNb1_eq]; exact mem_erase.mpr ⟨hadj.ne.symm, hyS⟩
              · by_cases hyz1 : y = z1
                · rw [hyz1]; exact mem_insert_of_mem (mem_insert_self z1 _)
                · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨hy, mem_erase.mpr ⟨hyz1, hyW⟩⟩)))
            have h1 := card_le_card hsub
            have h2 := card_insert_le (a := z) (s := insert z1 ((G.neighborFinset x0 ∩ W') ∪ T0))
            have h3 := card_insert_le (a := z1) (s := (G.neighborFinset x0 ∩ W') ∪ T0)
            have h4 := card_union_le (G.neighborFinset x0 ∩ W') T0
            have hdeg := hrest x0 (fun h => hzS (by rw [← h]; exact hx0S)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
          have hBzc : Bz.card ≤ 4 := by
            have hsub : insert x0 Bz ⊆ G.neighborFinset z := fun w hw => by
              rcases mem_insert.mp hw with hweq | hwB
              · rw [hweq]; exact (G.mem_neighborFinset z x0).mpr hzx0
              · exact (G.mem_neighborFinset z w).mpr (mem_filter.mp hwB).2
            have hx0nB : x0 ∉ Bz := fun h => (Finset.disjoint_left.mp hdisjSW1) hx0S (mem_filter.mp h).1
            have h1 := card_le_card hsub; rw [card_insert_of_notMem hx0nB, G.card_neighborFinset_eq_degree] at h1; omega
          have h2 : 2 * (Nb1.card - 1) ≤ T0.card * (Nb1.card - 1) := Nat.mul_le_mul_right _ hT0c
          omega
        · have hT0c : 3 ≤ T0.card := by
            have hT0eq : T0.card = (Nb1 ∩ G.neighborFinset x0).card := rfl
            have hsub : G.neighborFinset x0 ⊆ insert z1 ((G.neighborFinset x0 ∩ W') ∪ T0) := fun y hy => by
              have hadj := (G.mem_neighborFinset x0 y).mp hy
              rcases hpart y with hyeq | hyS | hyW
              · exact absurd (hyeq ▸ hadj).symm hzx0
              · refine mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨?_, hy⟩))
                rw [hNb1_eq]; exact mem_erase.mpr ⟨hadj.ne.symm, hyS⟩
              · by_cases hyz1 : y = z1
                · rw [hyz1]; exact mem_insert_self z1 _
                · exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨hy, mem_erase.mpr ⟨hyz1, hyW⟩⟩))
            have h1 := card_le_card hsub
            have h3 := card_insert_le (a := z1) (s := (G.neighborFinset x0 ∩ W') ∪ T0)
            have h4 := card_union_le (G.neighborFinset x0 ∩ W') T0
            have hdeg := hrest x0 (fun h => hzS (by rw [← h]; exact hx0S)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
          have hBzc : Bz.card ≤ 5 := by
            have hsub : Bz ⊆ G.neighborFinset z := fun w hw => (G.mem_neighborFinset z w).mpr (mem_filter.mp hw).2
            have h1 := card_le_card hsub; rw [G.card_neighborFinset_eq_degree] at h1; omega
          have h2 : 3 * (Nb1.card - 1) ≤ T0.card * (Nb1.card - 1) := Nat.mul_le_mul_right _ hT0c
          omega
      have hBz_miss : ∀ w ∈ Bz, (Nb1.filter (fun x => ¬ G.Adj x w)).card ≤ 2 := fun w hw =>
        le_trans (card_le_card (Finset.filter_subset_filter _ inter_subset_right)) (hW1_miss_z w (mem_filter.mp hw).1)
      obtain ⟨x1, hx1T0, x2, hx2N, hx12, hM0⟩ := exists_ordered_pair_avg G T0 Nb1 Bz inter_subset_left (r := 2) (m := 0) hBz_miss hT0_Bz_strict
      have hx1N : x1 ∈ Nb1 := (mem_inter.mp hx1T0).1
      have hx1x0 : G.Adj x0 x1 := (G.mem_neighborFinset x0 x1).mp (mem_inter.mp hx1T0).2
      have hx1S : x1 ∈ S := (mem_inter.mp hx1N).2
      have hx2S : x2 ∈ S := (mem_inter.mp hx2N).2
      have hx1b1 : G.Adj b1 x1 := (G.mem_neighborFinset b1 x1).mp (mem_inter.mp hx1N).1
      have hx2b1 : G.Adj b1 x2 := (G.mem_neighborFinset b1 x2).mp (mem_inter.mp hx2N).1
      have hW1_dom : ∀ w ∈ W1, G.Adj x1 w ∨ G.Adj x2 w := fun w hw => by
        by_cases hwz : G.Adj z w
        · have hwB : w ∈ Bz := mem_filter.mpr ⟨hw, hwz⟩
          by_contra h; push Not at h
          have hpos : 0 < (Bz.filter (fun b => ¬ G.Adj x1 b ∧ ¬ G.Adj x2 b)).card :=
            card_pos.mpr ⟨w, mem_filter.mpr ⟨hwB, h⟩⟩
          omega
        · by_contra h; push Not at h
          have hsub : ({x1, x2} : Finset V) ⊆ S.filter (fun x => ¬ G.Adj x w) := fun y hy => by
            rcases mem_insert.mp hy with hyeq | hy'
            · rw [hyeq]; exact mem_filter.mpr ⟨hx1S, h.1⟩
            · rw [mem_singleton.mp hy']; exact mem_filter.mpr ⟨hx2S, h.2⟩
          have hc := card_le_card hsub; rw [card_pair hx12] at hc; have hm := hW1_miss_nz w hw hwz; omega
      let D : Finset V := insert z1 (insert x2 (insert x1 ({b1} : Finset V)))
      have hD_card : D.card ≤ 4 := by
        have h1 := card_insert_le (a := z1) (s := insert x2 (insert x1 ({b1} : Finset V)))
        have h2 := card_insert_le (a := x2) (s := insert x1 ({b1} : Finset V))
        have h3 := card_insert_le (a := x1) (s := ({b1} : Finset V))
        rw [card_singleton] at h3; dsimp only [D]; omega
      have hD_conn : IsConnectedSet G D := by
        have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1) hx1b1.symm
        have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self b1)) hx2b1.symm
        rcases hW1_dom z1 hz1W with ha1 | ha2
        · exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_self x1 _)) ha1.symm
        · exact isConnectedSet_insert_of_adj G h2 (mem_insert_self x2 _) ha2.symm
      have hD_dom : IsDomSet G D := by
        intro v
        rcases hpart v with hveq | hvS | hvW
        · exact ⟨z1, mem_insert_self z1 _, by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z z1).mpr hzz1)⟩
        · by_cases hvx0 : v = x0
          · exact ⟨x1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self x1 _)),
              by rw [hvx0]; exact mem_insert_of_mem ((G.mem_neighborFinset x0 x1).mpr hx1x0)⟩
          · have hvN : v ∈ Nb1 := by rw [hNb1_eq]; exact mem_erase.mpr ⟨hvx0, hvS⟩
            exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1))),
              mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr ((G.mem_neighborFinset b1 v).mp (mem_inter.mp hvN).1).symm)⟩
        · rcases hW1_dom v hvW with ha1 | ha2
          · exact ⟨x1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self x1 _)), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr ha1.symm)⟩
          · exact ⟨x2, mem_insert_of_mem (mem_insert_self x2 _), mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr ha2.symm)⟩
      have hls := ls_ge_of_cds G D hD_conn hD_dom
      have hle : (12 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
        exact_mod_cast (show 12 ≤ Fintype.card V - D.card by omega)
      linarith
  · exfalso; push Not at hNzW
    obtain ⟨b1, hb1W⟩ := card_pos.mp (by omega : 0 < W1.card)
    have hz_ne : (G.neighborFinset z).Nonempty := by
      obtain ⟨p⟩ := hConn z b1
      cases p with
      | nil => exact absurd hb1W hzW1
      | cons hzw _ => exact ⟨_, (G.mem_neighborFinset z _).mpr hzw⟩
    obtain ⟨vz, hvzN⟩ := hz_ne
    have hvz_adj : G.Adj z vz := (G.mem_neighborFinset z vz).mp hvzN
    have hvzS : vz ∈ S := by
      rcases hpart vz with hveq | hS | hW
      · exact absurd (hveq ▸ hvz_adj) G.irrefl
      · exact hS
      · exact absurd hvz_adj (hNzW vz hW)
    have hpair_dom_W1 : ∀ x1 ∈ S, ∀ x2 ∈ S, x1 ≠ x2 → ∀ w ∈ W1, G.Adj x1 w ∨ G.Adj x2 w := fun x1 hx1 x2 hx2 hne w hw => by
      by_contra h; push Not at h
      have hsub : ({x1, x2} : Finset V) ⊆ S.filter (fun x => ¬ G.Adj x w) := fun y hy => by
        rcases mem_insert.mp hy with hyeq | hy'
        · rw [hyeq]; exact mem_filter.mpr ⟨hx1, h.1⟩
        · rw [mem_singleton.mp hy']; exact mem_filter.mpr ⟨hx2, h.2⟩
      have hc := card_le_card hsub; rw [card_pair hne] at hc; have hm := hW1_miss_nz w hw (hNzW w hw); omega
    let Nb1 := G.neighborFinset b1 ∩ S
    have hNb1c : 6 ≤ Nb1.card := hW1_degS_nz b1 hb1W (hNzW b1 hb1W)
    by_cases hvzN' : vz ∈ Nb1
    · obtain ⟨x2, hx2⟩ := card_pos.mp (by rw [card_erase_of_mem hvzN']; omega : 0 < (Nb1.erase vz).card)
      have hx2N : x2 ∈ Nb1 := (mem_erase.mp hx2).2; have hx2ne : x2 ≠ vz := (mem_erase.mp hx2).1
      have hx2S : x2 ∈ S := (mem_inter.mp hx2N).2
      have h1_conn : IsConnectedSet G (insert x2 (insert vz ({b1} : Finset V))) := by
        have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1)
          ((G.mem_neighborFinset b1 vz).mp (mem_inter.mp hvzN').1).symm
        exact isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self b1))
          ((G.mem_neighborFinset b1 x2).mp (mem_inter.mp hx2N).1).symm
      by_cases hSN : S ⊆ Nb1
      · let D : Finset V := insert x2 (insert vz ({b1} : Finset V))
        have hD_card : D.card ≤ 4 := by
          have h1 := card_insert_le (a := x2) (s := insert vz ({b1} : Finset V))
          have h2 := card_insert_le (a := vz) (s := ({b1} : Finset V))
          rw [card_singleton] at h2; dsimp only [D]; omega
        have hD_dom : IsDomSet G D := by
          intro v
          rcases hpart v with hveq | hvS | hvW
          · exact ⟨vz, mem_insert_of_mem (mem_insert_self vz _), by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z vz).mpr hvz_adj)⟩
          · exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1)),
              mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr ((G.mem_neighborFinset b1 v).mp (mem_inter.mp (hSN hvS)).1).symm)⟩
          · rcases hpair_dom_W1 x2 hx2S vz hvzS hx2ne v hvW with ha1 | ha2
            · exact ⟨x2, mem_insert_self x2 _, mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr ha1.symm)⟩
            · exact ⟨vz, mem_insert_of_mem (mem_insert_self vz _), mem_insert_of_mem ((G.mem_neighborFinset v vz).mpr ha2.symm)⟩
        have hls := ls_ge_of_cds G D h1_conn hD_dom
        have hle : (12 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
          exact_mod_cast (show 12 ≤ Fintype.card V - D.card by omega)
        linarith
      · obtain ⟨s0, hs0S, hs0nN⟩ := Finset.not_subset.mp hSN
        have hs0_uniq : ∀ x ∈ S, x ≠ s0 → x ∈ Nb1 := fun x hx hne => by
          by_contra hxn
          have hsub : ({x, s0} : Finset V) ⊆ S \ Nb1 := fun y hy => by
            rcases mem_insert.mp hy with hyeq | hy'
            · rw [hyeq]; exact mem_sdiff.mpr ⟨hx, hxn⟩
            · rw [mem_singleton.mp hy']; exact mem_sdiff.mpr ⟨hs0S, hs0nN⟩
          have h1 := card_le_card hsub; rw [card_pair hne] at h1
          have hsub2 : Nb1 ⊆ S := fun y hy => (mem_inter.mp hy).2
          have h2 : (S \ Nb1).card ≤ 1 := by
            rw [Finset.card_sdiff_of_subset hsub2, hScard]; omega
          omega
        have hy_ex : ∃ y, y ≠ z ∧ G.Adj s0 y := by
          have hsub : G.neighborFinset s0 ⊆ insert z ((G.neighborFinset s0).erase z) := fun y hy => by
            by_cases hyz : y = z; rw [hyz]; exact mem_insert_self z _
            exact mem_insert_of_mem (mem_erase.mpr ⟨hyz, hy⟩)
          have h1 := (card_le_card hsub).trans (card_insert_le z _)
          have hdeg := hrest s0 (fun h => hzS (by rw [← h]; exact hs0S)); rw [← G.card_neighborFinset_eq_degree] at hdeg
          obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < ((G.neighborFinset s0).erase z).card)
          exact ⟨y, (mem_erase.mp hy).1, (G.mem_neighborFinset s0 y).mp (mem_erase.mp hy).2⟩
        obtain ⟨y, hyz, hs0y⟩ := hy_ex
        let D : Finset V := insert y (insert x2 (insert vz ({b1} : Finset V)))
        have hD_card : D.card ≤ 4 := by
          have h1 := card_insert_le (a := y) (s := insert x2 (insert vz ({b1} : Finset V)))
          have h2 := card_insert_le (a := x2) (s := insert vz ({b1} : Finset V))
          have h3 := card_insert_le (a := vz) (s := ({b1} : Finset V))
          rw [card_singleton] at h3; dsimp only [D]; omega
        have hD_conn : IsConnectedSet G D := by
          rcases hpart y with hyeq | hyS | hyW
          · exact absurd hyeq hyz
          · have hyN := hs0_uniq y hyS hs0y.ne.symm
            exact isConnectedSet_insert_of_adj G h1_conn (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1)))
              ((G.mem_neighborFinset b1 y).mp (mem_inter.mp hyN).1).symm
          · rcases hpair_dom_W1 x2 hx2S vz hvzS hx2ne y hyW with ha1 | ha2
            · exact isConnectedSet_insert_of_adj G h1_conn (mem_insert_self x2 _) ha1.symm
            · exact isConnectedSet_insert_of_adj G h1_conn (mem_insert_of_mem (mem_insert_self vz _)) ha2.symm
        have hD_dom : IsDomSet G D := by
          intro v
          rcases hpart v with hveq | hvS | hvW
          · exact ⟨vz, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self vz _)),
              by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z vz).mpr hvz_adj)⟩
          · by_cases hvs0 : v = s0
            · exact ⟨y, mem_insert_self y _, by rw [hvs0]; exact mem_insert_of_mem ((G.mem_neighborFinset s0 y).mpr hs0y)⟩
            · exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1))),
                mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr ((G.mem_neighborFinset b1 v).mp (mem_inter.mp (hs0_uniq v hvS hvs0)).1).symm)⟩
          · rcases hpair_dom_W1 x2 hx2S vz hvzS hx2ne v hvW with ha1 | ha2
            · exact ⟨x2, mem_insert_of_mem (mem_insert_self x2 _), mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr ha1.symm)⟩
            · exact ⟨vz, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self vz _)), mem_insert_of_mem ((G.mem_neighborFinset v vz).mpr ha2.symm)⟩
        have hls := ls_ge_of_cds G D hD_conn hD_dom
        have hle : (12 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
          exact_mod_cast (show 12 ≤ Fintype.card V - D.card by omega)
        linarith
    · have hNb1_eq : Nb1 = S.erase vz := by
        have hsub : Nb1 ⊆ S.erase vz := fun x hx => mem_erase.mpr ⟨fun h => hvzN' (by rw [← h]; exact hx), (mem_inter.mp hx).2⟩
        exact Finset.eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hvzS]; omega)
      by_cases hN_adj : ∃ x1 ∈ Nb1, G.Adj vz x1
      · obtain ⟨x1, hx1N, hvzx1⟩ := hN_adj
        have hx1S : x1 ∈ S := (mem_inter.mp hx1N).2
        have hx1ne : x1 ≠ vz := hvzx1.ne.symm
        let D : Finset V := insert vz (insert x1 ({b1} : Finset V))
        have hD_card : D.card ≤ 4 := by
          have h1 := card_insert_le (a := vz) (s := insert x1 ({b1} : Finset V))
          have h2 := card_insert_le (a := x1) (s := ({b1} : Finset V))
          rw [card_singleton] at h2; dsimp only [D]; omega
        have hD_conn : IsConnectedSet G D := by
          have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1)
            ((G.mem_neighborFinset b1 x1).mp (mem_inter.mp hx1N).1).symm
          exact isConnectedSet_insert_of_adj G h1 (mem_insert_self x1 _) hvzx1
        have hD_dom : IsDomSet G D := by
          intro v
          rcases hpart v with hveq | hvS | hvW
          · exact ⟨vz, mem_insert_self vz _, by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z vz).mpr hvz_adj)⟩
          · by_cases hvvz : v = vz
            · exact ⟨vz, mem_insert_self vz _, by rw [hvvz]; exact mem_insert_self vz _⟩
            · have hvN : v ∈ Nb1 := by rw [hNb1_eq]; exact mem_erase.mpr ⟨hvvz, hvS⟩
              exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1)),
                mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr ((G.mem_neighborFinset b1 v).mp (mem_inter.mp hvN).1).symm)⟩
          · rcases hpair_dom_W1 x1 hx1S vz hvzS hx1ne v hvW with ha1 | ha2
            · exact ⟨x1, mem_insert_of_mem (mem_insert_self x1 _), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr ha1.symm)⟩
            · exact ⟨vz, mem_insert_self vz _, mem_insert_of_mem ((G.mem_neighborFinset v vz).mpr ha2.symm)⟩
        have hls := ls_ge_of_cds G D hD_conn hD_dom
        have hle : (12 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
          exact_mod_cast (show 12 ≤ Fintype.card V - D.card by omega)
        linarith
      · push Not at hN_adj
        have hsub : G.neighborFinset vz ⊆ insert z (G.neighborFinset vz ∩ W1) := fun y hy => by
          have hadj := (G.mem_neighborFinset vz y).mp hy
          rcases hpart y with hyeq | hyS | hyW
          · rw [hyeq]; exact mem_insert_self z _
          · have hyN : y ∈ Nb1 := by rw [hNb1_eq]; exact mem_erase.mpr ⟨hadj.ne.symm, hyS⟩
            exact absurd hadj (hN_adj y hyN)
          · exact mem_insert_of_mem (mem_inter.mpr ⟨hy, hyW⟩)
        have h1 := (card_le_card hsub).trans (card_insert_le z _)
        have hdeg := hrest vz (fun h => hzS (by rw [← h]; exact hvzS)); rw [← G.card_neighborFinset_eq_degree] at hdeg
        obtain ⟨b2, hb2⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset vz ∩ W1).card)
        have hb2W : b2 ∈ W1 := (mem_inter.mp hb2).2
        have hvzb2 : G.Adj vz b2 := (G.mem_neighborFinset vz b2).mp (mem_inter.mp hb2).1
        have hx1_ex : 0 < (Nb1 ∩ G.neighborFinset b2).card := by
          have hsub2 : G.neighborFinset b2 ∩ S ⊆ insert vz (Nb1 ∩ G.neighborFinset b2) := fun y hy => by
            by_cases hyv : y = vz
            · rw [hyv]; exact mem_insert_self vz _
            · refine mem_insert_of_mem (mem_inter.mpr ⟨?_, (mem_inter.mp hy).1⟩)
              rw [hNb1_eq]; exact mem_erase.mpr ⟨hyv, (mem_inter.mp hy).2⟩
          have h3 := (card_le_card hsub2).trans (card_insert_le vz _)
          have h5 := hW1_degS_nz b2 hb2W (hNzW b2 hb2W); omega
        obtain ⟨x1, hx1⟩ := card_pos.mp hx1_ex
        have hx1N : x1 ∈ Nb1 := (mem_inter.mp hx1).1
        have hx1S : x1 ∈ S := (mem_inter.mp hx1N).2
        have hx1ne : x1 ≠ vz := fun h => hvzN' (by rw [← h]; exact hx1N)
        have hb2x1 : G.Adj b2 x1 := (G.mem_neighborFinset b2 x1).mp (mem_inter.mp hx1).2
        let D : Finset V := insert vz (insert b2 (insert x1 ({b1} : Finset V)))
        have hD_card : D.card ≤ 4 := by
          have h1' := card_insert_le (a := vz) (s := insert b2 (insert x1 ({b1} : Finset V)))
          have h2' := card_insert_le (a := b2) (s := insert x1 ({b1} : Finset V))
          have h3' := card_insert_le (a := x1) (s := ({b1} : Finset V))
          rw [card_singleton] at h3'; dsimp only [D]; omega
        have hD_conn : IsConnectedSet G D := by
          have h1' := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1)
            ((G.mem_neighborFinset b1 x1).mp (mem_inter.mp hx1N).1).symm
          have h2' := isConnectedSet_insert_of_adj G h1' (mem_insert_self x1 _) hb2x1
          exact isConnectedSet_insert_of_adj G h2' (mem_insert_self b2 _) hvzb2
        have hD_dom : IsDomSet G D := by
          intro v
          rcases hpart v with hveq | hvS | hvW
          · exact ⟨vz, mem_insert_self vz _, by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z vz).mpr hvz_adj)⟩
          · by_cases hvvz : v = vz
            · exact ⟨vz, mem_insert_self vz _, by rw [hvvz]; exact mem_insert_self vz _⟩
            · have hvN : v ∈ Nb1 := by rw [hNb1_eq]; exact mem_erase.mpr ⟨hvvz, hvS⟩
              exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1))),
                mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr ((G.mem_neighborFinset b1 v).mp (mem_inter.mp hvN).1).symm)⟩
          · rcases hpair_dom_W1 x1 hx1S vz hvzS hx1ne v hvW with ha1 | ha2
            · exact ⟨x1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self x1 _)), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr ha1.symm)⟩
            · exact ⟨vz, mem_insert_self vz _, mem_insert_of_mem ((G.mem_neighborFinset v vz).mpr ha2.symm)⟩
        have hls := ls_ge_of_cds G D hD_conn hD_dom
        have hle : (12 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
          exact_mod_cast (show 12 ≤ Fintype.card V - D.card by omega)
        linarith

/-! ### Main Theorem -/

/-- **Non-1-tough `G - z` closure for `s = 6, 13 ≤ n ≤ 16` (`Δ ∈ {1, 2, 3, 4}`) (0 sorry, 0 custom axioms)**. -/
theorem delZ_nonOneTough_s6_13to16 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 6 ≤ G.degree v)
    (hdz : G.degree z < 6) (hn1 : 13 ≤ Fintype.card V) (hn4 : Fintype.card V ≤ 16)
    (hnotTough : ¬ IsOneTough (G.induce {v : V | v ≠ z}))
    (hLs : Ls G < 12) : IsTraceable G := by
  set Δ := Fintype.card V - 12 with hΔ_def
  have hΔ1 : 1 ≤ Δ := by omega
  have hΔ4 : Δ ≤ 4 := by omega
  have hn_eq : Fintype.card V = 12 + Δ := by omega
  unfold IsOneTough at hnotTough; push Not at hnotTough
  obtain ⟨S', hS'_ne, f', hf', hno'⟩ := hnotTough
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
  have hsurj_le : S.card + 1 ≤ Fintype.card V - 1 - S.card := by
    have hcard_dom : Fintype.card {w : V // w ≠ z ∧ w ∉ S} = Fintype.card V - 1 - S.card := by
      rw [Fintype.card_subtype]
      have heq : (Finset.univ.filter (fun w : V => w ≠ z ∧ w ∉ S)) = Finset.univ \ insert z S := by
        ext w; simp [mem_sdiff, mem_insert, not_or]
      rw [heq, Finset.card_sdiff_of_subset (subset_univ _), card_univ, card_insert_of_notMem hzS]; omega
    have hle := Fintype.card_le_of_surjective f hf
    rw [Fintype.card_fin, hcard_dom] at hle; exact hle
  have hS_ub : S.card ≤ 7 := by omega
  by_cases hk1 : S.card = 1
  · let f2 : {w : V // w ≠ z ∧ w ∉ S} → Fin 2 := fun w => Fin.cast (by omega : S.card + 1 = 2) (f w)
    have hf2 : Function.Surjective f2 := fun i => by
      obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : 2 = S.card + 1) i)
      exact ⟨w, by dsimp only [f2]; rw [hw]; exact Fin.ext (by simp)⟩
    have hno2 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f2 u = f2 v := fun u v huv => by
      dsimp only [f2]; rw [hno u v huv]
    exact delZ_smallDelta_k1_s6 G hConn z hΔ1 hΔ4 hn_eq hrest hdz hLs S hzS hk1 f2 hf2 hno2
  · by_cases hmid : S.card ≤ 4
    · exfalso
      exact delZ_smallDelta_k_mid_absurd_s6 G z hΔ4 hn_eq hrest hdz S hzS (by have h := Finset.card_pos.mpr hS_ne; omega) hmid f hf hno
    · by_cases ha0 : S.card = 5
      · let f0 : {w : V // w ≠ z ∧ w ∉ S} → Fin 6 := fun w => Fin.cast (by omega : S.card + 1 = 6) (f w)
        have hf0 : Function.Surjective f0 := fun i => by
          obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : 6 = S.card + 1) i)
          exact ⟨w, by dsimp only [f0]; rw [hw]; exact Fin.ext (by simp)⟩
        have hno0 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f0 u = f0 v := fun u v huv => by
          dsimp only [f0]; rw [hno u v huv]
        exact delZ_smallDelta_a0_s6 G z hΔ1 hΔ4 hn_eq hrest hdz hLs S hzS ha0 f0 hf0 hno0
      · by_cases ha1 : S.card = 6
        · let f1 : {w : V // w ≠ z ∧ w ∉ S} → Fin 7 := fun w => Fin.cast (by omega : S.card + 1 = 7) (f w)
          have hf1 : Function.Surjective f1 := fun i => by
            obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : 7 = S.card + 1) i)
            exact ⟨w, by dsimp only [f1]; rw [hw]; exact Fin.ext (by simp)⟩
          have hno1 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f1 u = f1 v := fun u v huv => by
            dsimp only [f1]; rw [hno u v huv]
          exact delZ_smallDelta_a1_s6 G hConn z hΔ1 hΔ4 hn_eq hrest hdz hLs S hzS ha1 f1 hf1 hno1
        · have ha2 : S.card = 7 := by omega
          have hn16 : Fintype.card V = 16 := by omega
          let f2 : {w : V // w ≠ z ∧ w ∉ S} → Fin 8 := fun w => Fin.cast (by omega : S.card + 1 = 8) (f w)
          have hf2 : Function.Surjective f2 := fun i => by
            obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : 8 = S.card + 1) i)
            exact ⟨w, by dsimp only [f2]; rw [hw]; exact Fin.ext (by simp)⟩
          have hno2 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f2 u = f2 v := fun u v huv => by
            dsimp only [f2]; rw [hno u v huv]
          exact delZ_smallDelta_a2_s6 G hConn z hn16 hrest hdz hLs S hzS ha2 f2 hf2 hno2

end WOWII190


