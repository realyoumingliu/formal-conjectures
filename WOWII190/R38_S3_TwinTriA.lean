import WOWII190.R38_S3_TwinTri

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Finite decidability core (10-bit adjacency vector on the 6 vertices `0..5`) -/

private def ttA_pidx (i j : ℕ) : ℕ :=
  let a := min i j
  let b := max i j
  (a - 1) * 5 - (a - 1) * a / 2 + (b - a - 1)

private def ttA_bitA (a : Fin 10 → Bool) (i j : ℕ) : Bool :=
  if i = j then false
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then true
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then true
  else if i = 0 ∨ j = 0 then false
  else if h : ttA_pidx i j < 10 then a ⟨ttA_pidx i j, h⟩ else false

private def ttA_deg (a : Fin 10 → Bool) (i : ℕ) : ℕ :=
  ∑ j : Fin 6, if ttA_bitA a i j.1 then 1 else 0

private def ttA_ok (a : Fin 10 → Bool) : Bool :=
  decide (∀ i : Fin 6, 2 ≤ ttA_deg a i.1)
  && decide ((∑ i : Fin 6, if ttA_deg a i.1 = 2 then 1 else 0) ≤ 3)

private def ttA_pick (l : List ℕ) (k : ℕ) : ℕ × List ℕ :=
  match l with
  | [] => (0, [])
  | x :: xs => if k = 0 then (x, xs) else
      (let r := ttA_pick xs (k - 1); (r.1, x :: r.2))

private def ttA_permOf (p : ℕ) : List ℕ :=
  let d0 := p / 24
  let r1 := p % 24
  let d1 := r1 / 6
  let r2 := r1 % 6
  let d2 := r2 / 2
  let d3 := r2 % 2
  let q0 := ttA_pick [1,2,3,4,5] d0
  let q1 := ttA_pick q0.2 d1
  let q2 := ttA_pick q1.2 d2
  let q3 := ttA_pick q2.2 d3
  [q0.1, q1.1, q2.1, q3.1, q3.2.headD 0]

private def ttA_chain (a : Fin 10 → Bool) : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => ttA_bitA a x y && ttA_chain a (y :: rest)

private def ttA_witOK (a : Fin 10 → Bool) (p : ℕ) : Bool :=
  let seq := 0 :: ttA_permOf p
  (((decide (seq.length = 6) && decide seq.Nodup) &&
      seq.all (fun x => decide (x < 6))) && ttA_chain a seq)

set_option maxRecDepth 200000 in
private theorem ttA_dec :
    ∀ a : Fin 10 → Bool, ttA_ok a = true → ∃ p : Fin 120, ttA_witOK a p.1 = true := by
  decide

/-! ### Pair encoding sanity lemmas -/

private def ttA_pairL : List (ℕ × ℕ) :=
  [(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

private def ttA_pairN (k : ℕ) : ℕ × ℕ := ttA_pairL.getD k (0,0)

private lemma ttA_pidx_lt : ∀ i j : Fin 6, i.1 < j.1 → 1 ≤ i.1 → ttA_pidx i.1 j.1 < 10 := by
  decide

private lemma ttA_pairN_pidx : ∀ i j : Fin 6,
    i.1 < j.1 → 1 ≤ i.1 → ttA_pairN (ttA_pidx i.1 j.1) = (i.1, j.1) := by
  decide

private lemma ttA_pairN_gen : ∀ i j : Fin 6, i.1 ≠ j.1 → 1 ≤ i.1 → 1 ≤ j.1 →
    ttA_pidx i.1 j.1 < 10 ∧ ttA_pairN (ttA_pidx i.1 j.1) = (min i.1 j.1, max i.1 j.1) := by
  decide

/-! ### Modular arithmetic sanity lemmas for cycle rotation -/

private lemma ttA_mod_inj : ∀ r i j : Fin 6,
    (r.1 + i.1) % 6 = (r.1 + j.1) % 6 → i = j := by
  decide

private lemma ttA_mod_succ : ∀ r i : Fin 6,
    (((r.1 + i.1) % 6 + 1) % 6) = (r.1 + i.1 + 1) % 6 := by
  decide

/-! ### Chain reflection -/

private lemma ttA_chain_get {a : Fin 10 → Bool} :
    ∀ (l : List ℕ), ttA_chain a l = true →
      ∀ (i : ℕ) (hi : i + 1 < l.length),
        ttA_bitA a (l[i]'(Nat.lt_of_succ_lt hi)) (l[i+1]'hi) = true := by
  intro l
  induction l with
  | nil => intro h i hi; simp at hi
  | cons x xs ih =>
    cases xs with
    | nil => intro h i hi; simp at hi
    | cons y rest =>
      intro h i hi
      simp only [ttA_chain, Bool.and_eq_true] at h
      rcases h with ⟨hxy, hrest⟩
      cases i with
      | zero =>
        simpa using hxy
      | succ i =>
        have h' := ih hrest i (by simp at hi ⊢; omega)
        simpa using h'

/-! ### Card of the coerced subtype -/

omit [Fintype V] in
private lemma ttA_card_coe_set (C : Finset V) : Fintype.card (C : Set V) = C.card := by
  have h1 : (Finset.univ : Finset (C : Set V)).image (fun x : (C : Set V) => (x.1 : V)) = C := by
    ext v
    constructor
    · intro hv
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
      exact x.2
    · intro hv
      exact Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩
  calc Fintype.card (C : Set V)
      = (Finset.univ : Finset (C : Set V)).card := (Finset.card_univ (α := (C : Set V))).symm
    _ = ((Finset.univ : Finset (C : Set V)).image (fun x : (C : Set V) => (x.1 : V))).card :=
        (Finset.card_image_of_injective (f := fun x : (C : Set V) => (x.1 : V)) _ (fun a b h => Subtype.ext h)).symm
    _ = C.card := by rw [h1]

/-! ### Induced degree identity -/

private lemma ttA_induce_deg_eq_inter (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u : (C : Set V)) :
    (G.induce (C : Set V)).degree u = (G.neighborFinset u.1 ∩ C).card := by
  let H := G.induce (C : Set V)
  rw [← H.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
  · intro w hw
    exact mem_inter.mpr ⟨(G.mem_neighborFinset u.1 w.1).mpr ((H.mem_neighborFinset u w).mp hw), w.2⟩
  · intro w1 _ w2 _ h; exact Subtype.ext h
  · intro y hy
    exact ⟨⟨y, (mem_inter.mp hy).2⟩, (H.mem_neighborFinset u ⟨y, (mem_inter.mp hy).2⟩).mpr
      ((G.mem_neighborFinset u.1 y).mp (mem_inter.mp hy).1), rfl⟩

/-! ### Prepend `s` to a Hamilton path of `C = W.erase s` -/

omit [Fintype V] in
private lemma ttA_prepend {G : SimpleGraph V} [DecidableRel G.Adj]
    (W C : Finset V) (s : V) (hW : W = insert s C) (hsC : s ∉ C)
    (P : PathVec (G.induce (C : Set V)) 5) (u0 : (C : Set V))
    (hP0 : P.f 0 = u0) (hsu : G.Adj s u0.1) (hC6 : C.card = 6) :
    ∃ P' : PathVec G 6, P'.f 0 = s ∧
      (∀ i, P'.f i ∈ W) ∧ (∀ v ∈ W, ∃ i, P'.f i = v) := by
  classical
  let f : Fin 7 → V := fun i => if i.1 = 0 then s else (P.f ⟨i.1 - 1, by omega⟩).1
  have hf0 : f 0 = s := by simp [f]
  have hfinj : Function.Injective f := by
    intro i j hij
    by_cases hi : i.1 = 0
    · by_cases hj : j.1 = 0
      · exact Fin.ext (by omega)
      · have hmem : (P.f ⟨j.1 - 1, by omega⟩).1 ∈ C := (P.f _).2
        have hsi : f i = s := by dsimp only [f]; rw [if_pos hi]
        have hfj : f j = (P.f ⟨j.1 - 1, by omega⟩).1 := by
          dsimp only [f]; rw [if_neg hj]
        rw [hsi, hfj] at hij
        have hmem' : s ∈ C := by rw [hij]; exact hmem
        exact absurd hmem' hsC
    · by_cases hj : j.1 = 0
      · have hmem : (P.f ⟨i.1 - 1, by omega⟩).1 ∈ C := (P.f _).2
        have hsj : f j = s := by dsimp only [f]; rw [if_pos hj]
        have hfi : f i = (P.f ⟨i.1 - 1, by omega⟩).1 := by
          dsimp only [f]; rw [if_neg hi]
        rw [hsj, hfi] at hij
        have hmem' : s ∈ C := by rw [← hij]; exact hmem
        exact absurd hmem' hsC
      · have hfi : f i = (P.f ⟨i.1 - 1, by omega⟩).1 := by
          dsimp only [f]; rw [if_neg hi]
        have hfj : f j = (P.f ⟨j.1 - 1, by omega⟩).1 := by
          dsimp only [f]; rw [if_neg hj]
        rw [hfi, hfj] at hij
        have hsub : P.f ⟨i.1 - 1, by omega⟩ = P.f ⟨j.1 - 1, by omega⟩ := Subtype.ext hij
        have hidx := P.inj hsub
        have hvals : i.1 - 1 = j.1 - 1 := congrArg Fin.val hidx
        exact Fin.ext (by omega)
  have hfadj : ∀ t : Fin 6, G.Adj (f t.castSucc) (f t.succ) := by
    intro t
    by_cases ht : t.1 = 0
    · have h1 : f t.castSucc = s := by
        dsimp only [f]
        rw [if_pos (by simp [Fin.val_castSucc, ht])]
      rw [h1]
      have h2 : f t.succ = (P.f 0).1 := by
        dsimp only [f]
        rw [if_neg (by simp [Fin.val_succ, ht])]
        have hidx : (⟨(t.succ : Fin 7).1 - 1, by omega⟩ : Fin 6) = 0 := by
          apply Fin.ext
          show (t.succ : Fin 7).1 - 1 = (0 : Fin 6).1
          rw [Fin.val_succ]
          omega
        rw [hidx]
      rw [h2, hP0]
      exact hsu
    · have h1 : f t.castSucc = (P.f ⟨t.1 - 1, by omega⟩).1 := by
        dsimp only [f]
        rw [if_neg (by simp [Fin.val_castSucc, ht])]
        have hidx : (⟨(t.castSucc : Fin 7).1 - 1, by omega⟩ : Fin 6) = ⟨t.1 - 1, by omega⟩ := by
          apply Fin.ext; simp [Fin.val_castSucc]
        rw [hidx]
      have h2 : f t.succ = (P.f ⟨t.1 + 1 - 1, by omega⟩).1 := by
        dsimp only [f]
        rw [if_neg (by simp [Fin.val_succ] : ¬ ((t.succ : Fin 7).1 = 0))]
        have hidx : (⟨(t.succ : Fin 7).1 - 1, by omega⟩ : Fin 6) = ⟨t.1 + 1 - 1, by omega⟩ := by
          apply Fin.ext; simp [Fin.val_succ]
        rw [hidx]
      rw [h1, h2]
      have hstep := P.adj ⟨t.1 - 1, by omega⟩
      have e1 : ((⟨t.1 - 1, by omega⟩ : Fin 5).castSucc) = (⟨t.1 - 1, by omega⟩ : Fin 6) :=
        Fin.ext rfl
      have e2 : ((⟨t.1 - 1, by omega⟩ : Fin 5).succ) = (⟨t.1 + 1 - 1, by omega⟩ : Fin 6) :=
        Fin.ext (by simp; omega)
      rw [e1, e2] at hstep
      exact hstep
  have hfW : ∀ i, f i ∈ W := by
    intro i
    by_cases hi : i.1 = 0
    · have hfi : f i = s := by dsimp only [f]; rw [if_pos hi]
      rw [hfi, hW]; simp
    · have hfi : f i = (P.f ⟨i.1 - 1, by omega⟩).1 := by
        dsimp only [f]; rw [if_neg hi]
      rw [hfi, hW]
      exact Finset.mem_insert_of_mem (P.f ⟨i.1 - 1, by omega⟩).2
  have hsurj : ∀ v ∈ W, ∃ i : Fin 7, f i = v := by
    intro v hv
    by_cases hvs : v = s
    · exact ⟨0, by rw [hf0, hvs]⟩
    · have hvC : v ∈ C := by
        rw [hW] at hv
        rcases Finset.mem_insert.mp hv with h | h
        · exact absurd h hvs
        · exact h
      have hbij : Function.Bijective P.f :=
        (Fintype.bijective_iff_injective_and_card P.f).mpr ⟨P.inj, by
          rw [Fintype.card_fin, ttA_card_coe_set C, hC6]⟩
      obtain ⟨j, hj⟩ := hbij.2 ⟨v, hvC⟩
      refine ⟨⟨j.1 + 1, by omega⟩, ?_⟩
      have hval : f ⟨j.1 + 1, by omega⟩ = (P.f ⟨j.1 + 1 - 1, by omega⟩).1 := by
        dsimp only [f]
        rw [if_neg (by simp)]
      rw [hval]
      have hidx : (⟨j.1 + 1 - 1, by omega⟩ : Fin 6) = j := Fin.ext (by simp)
      rw [hidx]
      exact congrArg Subtype.val hj
  exact ⟨⟨f, hfinj, hfadj⟩, hf0, hfW, hsurj⟩

/-! ### Hamilton path from a Hamilton cycle (rotate to start at a given vertex) -/

private lemma ttA_pathOfCycle {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    (hcard : Fintype.card W = 6) (C0 : CycleVec H (Fintype.card W)) (u : W) :
    ∃ P : PathVec H 5, P.f 0 = u := by
  classical
  let C : CycleVec H 6 := hcard ▸ C0
  have hbij : Function.Bijective C.f :=
    (Fintype.bijective_iff_injective_and_card C.f).mpr ⟨C.inj, by rw [Fintype.card_fin, hcard]⟩
  obtain ⟨r, hr⟩ := hbij.2 u
  let g : Fin 6 → W := fun i => C.f ⟨(r.1 + i.1) % 6, Nat.mod_lt _ (by omega)⟩
  have hg0 : g 0 = u := by
    dsimp only [g]
    have hz : (⟨(r.1 + (0 : Fin 6).1) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = r := by
      apply Fin.ext
      show (r.1 + (0 : Fin 6).1) % 6 = r.1
      rw [show (0 : Fin 6).1 = 0 from rfl, Nat.add_zero]
      exact Nat.mod_eq_of_lt r.2
    rw [hz, hr]
  have hginj : Function.Injective g := by
    intro i j hij
    dsimp only [g] at hij
    have hCf : (⟨(r.1 + i.1) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) =
        (⟨(r.1 + j.1) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) := C.inj hij
    have hmod : (r.1 + i.1) % 6 = (r.1 + j.1) % 6 := congrArg Fin.val hCf
    exact ttA_mod_inj r i j hmod
  have hgadj : ∀ t : Fin 5, H.Adj (g t.castSucc) (g t.succ) := by
    intro t
    have h1 : (t.castSucc : Fin 6).1 = t.1 := by simp [Fin.val_castSucc]
    have h2 : (t.succ : Fin 6).1 = t.1 + 1 := by simp [Fin.val_succ]
    have hL : g t.castSucc = C.f ⟨(r.1 + t.1) % 6, Nat.mod_lt _ (by omega)⟩ := by
      dsimp only [g]; rw [h1]
    have hR : g t.succ = C.f ⟨(r.1 + (t.1 + 1)) % 6, Nat.mod_lt _ (by omega)⟩ := by
      dsimp only [g]; rw [h2]
    rw [hL, hR]
    have hadj := C.adj ⟨(r.1 + t.1) % 6, Nat.mod_lt _ (by omega)⟩
    have hidx : (⟨(((r.1 + t.1) % 6) + 1) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) =
        ⟨(r.1 + (t.1 + 1)) % 6, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      show (((r.1 + t.1) % 6) + 1) % 6 = (r.1 + (t.1 + 1)) % 6
      have hms := ttA_mod_succ r ⟨t.1, by omega⟩
      dsimp only at hms
      rw [show r.1 + (t.1 + 1) = r.1 + t.1 + 1 by omega]
      exact hms
    rw [hidx] at hadj
    exact hadj
  exact ⟨⟨g, hginj, hgadj⟩, hg0⟩

/-! ### Main 6-vertex lemma: from a degree-2 vertex to a Hamilton path -/

private lemma ttA_pathOfDecide (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC6 : C.card = 6)
    (hδ : ∀ u : (C : Set V), 2 ≤ (G.induce (C : Set V)).degree u)
    (hD2 : ((Finset.univ : Finset (C : Set V)).filter
        (fun u => (G.induce (C : Set V)).degree u = 2)).card ≤ 3)
    (v0 : (C : Set V)) (hv0 : (G.induce (C : Set V)).degree v0 = 2) :
    ∃ P : PathVec (G.induce (C : Set V)) 5, P.f 0 = v0 := by
  classical
  let H := G.induce (C : Set V)
  have hadegH : ∀ u : (C : Set V), H.degree u = (G.neighborFinset u.1 ∩ C).card :=
    fun u => ttA_induce_deg_eq_inter G C u
  have hadeg2 : (H.neighborFinset v0).card = 2 := by
    rw [H.card_neighborFinset_eq_degree]; exact hv0
  obtain ⟨a, b, hab, hNab⟩ := Finset.card_eq_two.mp hadeg2
  have hva : H.Adj v0 a := (H.mem_neighborFinset v0 a).mp (by rw [hNab]; simp)
  have hvb : H.Adj v0 b := (H.mem_neighborFinset v0 b).mp (by rw [hNab]; simp)
  have hv0a : v0 ≠ a := hva.ne
  have hv0b : v0 ≠ b := hvb.ne
  let rem : Finset (C : Set V) := ((Finset.univ.erase v0).erase a).erase b
  have ha_in : a ∈ (Finset.univ : Finset (C : Set V)).erase v0 :=
    Finset.mem_erase.mpr ⟨hv0a.symm, Finset.mem_univ a⟩
  have hb_in : b ∈ ((Finset.univ : Finset (C : Set V)).erase v0).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_erase.mpr ⟨hv0b.symm, Finset.mem_univ b⟩⟩
  have hremcard : rem.card = 3 := by
    dsimp only [rem]
    rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem ha_in,
        Finset.card_erase_of_mem (Finset.mem_univ v0)]
    have hU : (Finset.univ : Finset (C : Set V)).card = 6 := by
      rw [Finset.card_univ, ttA_card_coe_set C, hC6]
    omega
  let g : Fin 6 → (C : Set V) := fun i =>
    if i.1 = 0 then v0
    else if i.1 = 1 then a
    else if i.1 = 2 then b
    else (rem.equivFin.symm (Fin.cast hremcard.symm ⟨i.1 - 3, by omega⟩)).1
  let h : ↥(C : Set V) → Fin 6 := fun x =>
    if x = v0 then 0
    else if x = a then 1
    else if x = b then 2
    else if hxr : x ∈ rem then
      ⟨3 + (rem.equivFin ⟨x, hxr⟩).1, by
        have h2 := (rem.equivFin ⟨x, hxr⟩).2
        omega⟩
    else 0
  have h_else : ∀ (i : Fin 6), i.1 ≠ 0 → i.1 ≠ 1 → i.1 ≠ 2 → h (g i) = i := by
    intro i h0 h1 h2
    let z : Fin rem.card := Fin.cast hremcard.symm ⟨i.1 - 3, by omega⟩
    have hg_i : g i = (rem.equivFin.symm z).1 := by
      dsimp only [g]
      rw [if_neg h0, if_neg h1, if_neg h2]
    have hy_mem : (rem.equivFin.symm z).1 ∈ rem := (rem.equivFin.symm z).2
    have hmem := Finset.mem_erase.mp hy_mem
    have hy_b : (rem.equivFin.symm z).1 ≠ b := hmem.1
    have hmem2 := Finset.mem_erase.mp hmem.2
    have hy_a : (rem.equivFin.symm z).1 ≠ a := hmem2.1
    have hy_v0 : (rem.equivFin.symm z).1 ≠ v0 := (Finset.mem_erase.mp hmem2.2).1
    apply Fin.ext
    rw [hg_i]
    dsimp only [h]
    rw [if_neg hy_v0, if_neg hy_a, if_neg hy_b, dif_pos hy_mem]
    show 3 + (rem.equivFin ⟨(rem.equivFin.symm z).1, hy_mem⟩).1 = i.1
    have hsub : (⟨(rem.equivFin.symm z).1, hy_mem⟩ : ↥rem) = rem.equivFin.symm z :=
      Subtype.ext rfl
    rw [hsub, Equiv.apply_symm_apply]
    have hz : z.1 = i.1 - 3 := rfl
    rw [hz]
    omega
  have hg_left : ∀ i : Fin 6, h (g i) = i := by
    intro i
    fin_cases i
    · simp [g, h]
    · simp [g, h, hv0a.symm]
    · simp [g, h, hv0b.symm, hab.symm]
    · exact h_else 3 (by decide) (by decide) (by decide)
    · exact h_else 4 (by decide) (by decide) (by decide)
    · exact h_else 5 (by decide) (by decide) (by decide)
  have hg_inj : Function.Injective g := by
    intro i j hij
    have hh := congrArg h hij
    rw [hg_left i, hg_left j] at hh
    exact hh
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by
      rw [Fintype.card_fin, ttA_card_coe_set C, hC6]⟩
  have hg0 : g 0 = v0 := by simp [g]
  have hg1 : g 1 = a := by simp [g]
  have hg2 : g 2 = b := by simp [g]
  have hNchar : ∀ j : Fin 6, H.Adj v0 (g j) ↔ (j.1 = 1 ∨ j.1 = 2) := by
    intro j
    have hga_eq : g j = a ↔ j = (1 : Fin 6) := by
      constructor
      · intro h; exact hg_inj (by rw [h, hg1])
      · intro h; rw [h, hg1]
    have hgb_eq : g j = b ↔ j = (2 : Fin 6) := by
      constructor
      · intro h; exact hg_inj (by rw [h, hg2])
      · intro h; rw [h, hg2]
    have hm : H.Adj v0 (g j) ↔ g j ∈ ({a, b} : Finset (C : Set V)) := by
      rw [← H.mem_neighborFinset v0 (g j), hNab]
    rw [hm]
    have hset : g j ∈ ({a, b} : Finset (C : Set V)) ↔ (g j = a ∨ g j = b) := by simp
    rw [hset, hga_eq, hgb_eq]
    constructor
    · rintro (h | h)
      · exact Or.inl (by rw [h]; decide)
      · exact Or.inr (by rw [h]; decide)
    · rintro (h | h)
      · exact Or.inl (Fin.ext (by simpa using h))
      · exact Or.inr (Fin.ext (by simpa using h))
  let av : Fin 10 → Bool := fun k =>
    let pp := ttA_pairN k.1
    if hp : pp.1 < 6 ∧ pp.2 < 6 then
      decide (H.Adj (g ⟨pp.1, hp.1⟩) (g ⟨pp.2, hp.2⟩))
    else false
  have hbit_0i : ∀ j : Fin 6, (ttA_bitA av 0 j.1 = true ↔ H.Adj (g 0) (g j)) := by
    intro j
    by_cases hj0 : j.1 = 0
    · have hje : j = 0 := Fin.ext (by simpa using hj0)
      subst hje
      rw [hg0]
      constructor
      · intro hh; simp [ttA_bitA] at hh
      · intro hh; exact (G.irrefl hh).elim
    · by_cases hj1 : j.1 = 1
      · have hje : j = 1 := Fin.ext (by simpa using hj1)
        subst hje
        rw [hg0, hg1]
        constructor
        · intro _; exact hva
        · intro _; simp [ttA_bitA]
      · by_cases hj2 : j.1 = 2
        · have hje : j = 2 := Fin.ext (by simpa using hj2)
          subst hje
          rw [hg0, hg2]
          constructor
          · intro _; exact hvb
          · intro _; simp [ttA_bitA]
        · have hbitfalse : ttA_bitA av 0 j.1 = false := by
            simp only [ttA_bitA]
            rw [if_neg (by omega),
              if_neg (by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> omega),
              if_neg (by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> omega),
              if_pos (by simp)]
          rw [hg0, hNchar j, hbitfalse]
          constructor
          · intro hh; exact absurd hh (by simp)
          · intro hh; exact absurd hh (by rintro (h | h) <;> omega)
  have hbit_i0 : ∀ i : Fin 6, (ttA_bitA av i.1 0 = true ↔ H.Adj (g i) (g 0)) := by
    intro i
    by_cases hi0 : i.1 = 0
    · have hie : i = 0 := Fin.ext (by simpa using hi0)
      subst hie
      rw [hg0]
      constructor
      · intro hh; simp [ttA_bitA] at hh
      · intro hh; exact (G.irrefl hh).elim
    · by_cases hi1 : i.1 = 1
      · have hie : i = 1 := Fin.ext (by simpa using hi1)
        subst hie
        rw [hg1, hg0]
        constructor
        · intro _; exact hva.symm
        · intro _; simp [ttA_bitA]
      · by_cases hi2 : i.1 = 2
        · have hie : i = 2 := Fin.ext (by simpa using hi2)
          subst hie
          rw [hg2, hg0]
          constructor
          · intro _; exact hvb.symm
          · intro _; simp [ttA_bitA]
        · have hbitfalse : ttA_bitA av i.1 0 = false := by
            simp only [ttA_bitA]
            rw [if_neg (by omega),
              if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega),
              if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega),
              if_pos (by simp)]
          have hs : H.Adj (g i) v0 ↔ H.Adj v0 (g i) := ⟨fun hh => hh.symm, fun hh => hh.symm⟩
          rw [hg0, hs, hNchar i, hbitfalse]
          constructor
          · intro hh; exact absurd hh (by simp)
          · intro hh; exact absurd hh (by rintro (h | h) <;> omega)
  have hbit_pos : ∀ i j : Fin 6, 1 ≤ i.1 → 1 ≤ j.1 →
      (ttA_bitA av i.1 j.1 = true ↔ H.Adj (g i) (g j)) := by
    intro i j hi hj
    by_cases hij : i.1 = j.1
    · have heq : i = j := Fin.ext hij
      subst heq
      constructor
      · intro hh; simp [ttA_bitA] at hh
      · intro hh; exact (G.irrefl hh).elim
    · have hgen := ttA_pairN_gen i j hij hi hj
      rcases hgen with ⟨hlt, hp⟩
      have hbitval : ttA_bitA av i.1 j.1 = av ⟨ttA_pidx i.1 j.1, hlt⟩ := by
        simp only [ttA_bitA]
        rw [if_neg hij, if_neg (by omega), if_neg (by omega), if_neg (by omega), dif_pos hlt]
      have hcond : min i.1 j.1 < 6 ∧ max i.1 j.1 < 6 := by
        constructor <;> omega
      have hp' : ttA_pairN (⟨ttA_pidx i.1 j.1, hlt⟩ : Fin 10).1 =
          (min i.1 j.1, max i.1 j.1) := hp
      have hav : av ⟨ttA_pidx i.1 j.1, hlt⟩ =
          decide (H.Adj (g ⟨min i.1 j.1, hcond.1⟩) (g ⟨max i.1 j.1, hcond.2⟩)) := by
        dsimp only [av]
        rw [hp', dif_pos hcond]
      rw [hbitval, hav]
      by_cases hle : i.1 ≤ j.1
      · have hmini : min i.1 j.1 = i.1 := min_eq_left hle
        have hmaxi : max i.1 j.1 = j.1 := max_eq_right hle
        have hgmin : (⟨min i.1 j.1, hcond.1⟩ : Fin 6) = i := Fin.ext hmini
        have hgmax : (⟨max i.1 j.1, hcond.2⟩ : Fin 6) = j := Fin.ext hmaxi
        rw [hgmin, hgmax, decide_eq_true_eq]
      · have hmini : min i.1 j.1 = j.1 := min_eq_right (by omega)
        have hmaxi : max i.1 j.1 = i.1 := max_eq_left (by omega)
        have hgmin : (⟨min i.1 j.1, hcond.1⟩ : Fin 6) = j := Fin.ext hmini
        have hgmax : (⟨max i.1 j.1, hcond.2⟩ : Fin 6) = i := Fin.ext hmaxi
        rw [hgmin, hgmax, decide_eq_true_eq]
        exact ⟨fun hh => hh.symm, fun hh => hh.symm⟩
  have hbit : ∀ i j : Fin 6, ttA_bitA av i.1 j.1 = true ↔ H.Adj (g i) (g j) := by
    intro i j
    by_cases hi : 1 ≤ i.1
    · by_cases hj : 1 ≤ j.1
      · exact hbit_pos i j hi hj
      · have hj0 : j = 0 := Fin.ext (by omega)
        subst hj0
        exact hbit_i0 i
    · have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      exact hbit_0i j
  have hdeg_av : ∀ i : Fin 6, ttA_deg av i.1 = H.degree (g i) := by
    intro i
    have hsum : ttA_deg av i.1 = ∑ j : Fin 6, (if H.Adj (g i) (g j) then 1 else 0) := by
      dsimp only [ttA_deg]
      refine Finset.sum_congr rfl ?_
      intro j _
      have hb := hbit i j
      by_cases hadj : H.Adj (g i) (g j)
      · have hbtrue : ttA_bitA av i.1 j.1 = true := hb.mpr hadj
        rw [if_pos hbtrue, if_pos hadj]
      · have hbfalse : ttA_bitA av i.1 j.1 = false := by
          cases hval : ttA_bitA av i.1 j.1 with
          | false => rfl
          | true => exact absurd (hb.mp hval) hadj
        rw [if_neg (by simp [hbfalse]), if_neg hadj]
    have hL : (∑ j : Fin 6, (if H.Adj (g i) (g j) then 1 else 0)) =
        (Finset.univ.filter (fun j : Fin 6 => H.Adj (g i) (g j))).card := by
      rw [← Finset.card_filter]
    have hcard : (Finset.univ.filter (fun j : Fin 6 => H.Adj (g i) (g j))).card =
        (Finset.univ.filter (fun x : (C : Set V) => H.Adj (g i) x)).card := by
      refine Finset.card_bij (fun j _ => g j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj
      · intro j1 _ j2 _ hh
        exact hg_inj hh
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨j, hj⟩ := hg_bij.2 x
        exact ⟨j, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hj]; exact hx, hj⟩
    have hR : (Finset.univ.filter (fun x : (C : Set V) => H.Adj (g i) x)).card =
        H.degree (g i) := by
      rw [← H.card_neighborFinset_eq_degree]
      congr 1
      ext x
      simp [H.mem_neighborFinset]
    rw [hsum, hL, hcard, hR]
  have hok : ttA_ok av = true := by
    dsimp only [ttA_ok]
    rw [Bool.and_eq_true]
    constructor
    · rw [decide_eq_true_eq]
      intro i
      rw [hdeg_av i]
      exact hδ (g i)
    · rw [decide_eq_true_eq]
      have hsum2 : (∑ i : Fin 6, (if ttA_deg av i.1 = 2 then 1 else 0)) =
          ((Finset.univ : Finset (C : Set V)).filter (fun u => H.degree u = 2)).card := by
        have h1 : ∀ i : Fin 6, (if ttA_deg av i.1 = 2 then 1 else 0) =
            (if H.degree (g i) = 2 then 1 else 0) := by
          intro i; rw [hdeg_av i]
        simp only [h1]
        rw [← Finset.card_filter]
        refine Finset.card_bij (fun i _ => g i) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi
        · intro i1 _ i2 _ hh; exact hg_inj hh
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          obtain ⟨i, hi⟩ := hg_bij.2 x
          exact ⟨i, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hi]; exact hx, hi⟩
      rw [hsum2]
      exact hD2
  obtain ⟨p, hp⟩ := ttA_dec av hok
  let seq : List ℕ := 0 :: ttA_permOf p.1
  have hp3 : (((decide (seq.length = 6) && decide seq.Nodup) &&
      seq.all (fun x => decide (x < 6))) && ttA_chain av seq) = true := by
    simpa only [ttA_witOK, seq] using hp
  simp only [Bool.and_eq_true] at hp3
  rcases hp3 with ⟨⟨⟨hA, hB⟩, hC⟩, hD⟩
  have hlen : seq.length = 6 := of_decide_eq_true hA
  have hnodup : seq.Nodup := of_decide_eq_true hB
  have hsmall : ∀ x ∈ seq, x < 6 := by
    intro x hx
    have := List.all_eq_true.mp hC x hx
    exact of_decide_eq_true this
  have hchain : ttA_chain av seq = true := hD
  let q : Fin 6 → Fin 6 := fun i =>
    ⟨seq[i.1]'(by omega), by
      have hm := List.getElem_mem (l := seq) (n := i.1) (h := by omega)
      exact hsmall _ hm⟩
  have hq_inj : Function.Injective q := by
    intro i j hij
    have hval : seq[i.1]'(by omega) = seq[j.1]'(by omega) := congrArg Fin.val hij
    have := (List.Nodup.getElem_inj_iff hnodup).mp hval
    exact Fin.ext this
  have hq0 : q 0 = 0 := by
    apply Fin.ext
    show seq[(0 : Fin 6).1]'(by omega) = (0 : Fin 6).1
    have h0 : seq[0]'(by omega) = 0 := by
      dsimp only [seq]
      exact List.getElem_cons_zero _ _ _
    simpa using h0
  have hq_step : ∀ i : Fin 5,
      ttA_bitA av (seq[i.1]'(by omega)) (seq[i.1 + 1]'(by omega)) = true := by
    intro i
    have hi : i.1 + 1 < seq.length := by omega
    exact ttA_chain_get seq hchain i.1 hi
  have hP_adj : ∀ t : Fin 5, H.Adj (g (q t.castSucc)) (g (q t.succ)) := by
    intro t
    have hbt := hbit (q t.castSucc) (q t.succ)
    rw [← hbt]
    have hv1 : (q t.castSucc).1 = seq[t.1]'(by omega) := by
      dsimp only [q]
      have hidx : (t.castSucc : Fin 6).1 = t.1 := by simp [Fin.val_castSucc]
      simp only [hidx]
    have hv2 : (q t.succ).1 = seq[t.1 + 1]'(by omega) := by
      dsimp only [q]
      have hidx : (t.succ : Fin 6).1 = t.1 + 1 := by simp [Fin.val_succ]
      simp only [hidx]
    rw [hv1, hv2]
    exact hq_step t
  have hP_inj : Function.Injective (fun i : Fin 6 => g (q i)) :=
    fun i j hij => hq_inj (hg_inj hij)
  have hP0 : g (q 0) = v0 := by rw [hq0, hg0]
  exact ⟨⟨fun i : Fin 6 => g (q i), hP_inj, hP_adj⟩, hP0⟩

/-! ### Theorem A of the `s = 3` twin branch: 7-vertex Hamilton-path lemma -/

theorem twin_W_hamPath_from_of_deg_le3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (hW7 : W.card = 7) (hWconn : (G.induce (W : Set V)).Connected)
    (s : V) (hsW : s ∈ W)
    (hs2 : (G.neighborFinset s ∩ W).card = 2 ∨ (G.neighborFinset s ∩ W).card = 3)
    (hmin : ∀ v ∈ W, v ≠ s → 3 ≤ (G.neighborFinset v ∩ W).card) :
    HasHamPathFrom G W s := by
  classical
  have _ := hWconn
  unfold HasHamPathFrom
  let C : Finset V := W.erase s
  have hCcard : C.card = 6 := by
    dsimp only [C]
    rw [Finset.card_erase_of_mem hsW]
    omega
  have hWins : W = insert s C := (Finset.insert_erase hsW).symm
  have hsC : s ∉ C := by dsimp only [C]; simp
  let H := G.induce (C : Set V)
  have hdegrel : ∀ u : (C : Set V), (G.neighborFinset u.1 ∩ W).card = H.degree u +
      (if G.Adj u.1 s then 1 else 0) := by
    intro u
    have hHI : H.degree u = (G.neighborFinset u.1 ∩ C).card :=
      ttA_induce_deg_eq_inter G C u
    rw [hHI]
    by_cases hadj : G.Adj u.1 s
    · rw [if_pos hadj]
      have hs_in : s ∈ G.neighborFinset u.1 := (G.mem_neighborFinset u.1 s).mpr hadj
      have hnotin : s ∉ (G.neighborFinset u.1 ∩ C) :=
        fun hh => hsC (Finset.mem_inter.mp hh).2
      have heq : G.neighborFinset u.1 ∩ W = insert s (G.neighborFinset u.1 ∩ C) := by
        rw [hWins]
        ext x
        constructor
        · intro hx
          have hx' := Finset.mem_inter.mp hx
          rcases Finset.mem_insert.mp hx'.2 with rfl | hxC
          · exact Finset.mem_insert_self x _
          · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hx'.1, hxC⟩)
        · intro hx
          rcases Finset.mem_insert.mp hx with hxs | hxC
          · rw [hxs]
            exact Finset.mem_inter.mpr ⟨hs_in, Finset.mem_insert_self s _⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxC).1,
              Finset.mem_insert_of_mem (Finset.mem_inter.mp hxC).2⟩
      rw [heq, Finset.card_insert_of_notMem hnotin]
    · rw [if_neg hadj]
      have hs_notin : s ∉ G.neighborFinset u.1 :=
        fun hh => hadj ((G.mem_neighborFinset u.1 s).mp hh)
      have heq : G.neighborFinset u.1 ∩ W = G.neighborFinset u.1 ∩ C := by
        rw [hWins]
        ext x
        constructor
        · intro hx
          have hx' := Finset.mem_inter.mp hx
          rcases Finset.mem_insert.mp hx'.2 with rfl | hxC
          · exact absurd hx'.1 hs_notin
          · exact Finset.mem_inter.mpr ⟨hx'.1, hxC⟩
        · intro hx
          have hx' := Finset.mem_inter.mp hx
          exact Finset.mem_inter.mpr ⟨hx'.1, Finset.mem_insert_of_mem hx'.2⟩
      rw [heq]
      omega
  have hδ : ∀ u : (C : Set V), 2 ≤ H.degree u := by
    intro u
    have huW : u.1 ∈ W := by rw [hWins]; exact Finset.mem_insert_of_mem u.2
    have hune : u.1 ≠ s := (Finset.mem_erase.mp u.2).1
    have hminu := hmin u.1 huW hune
    have hr := hdegrel u
    by_cases hadj : G.Adj u.1 s
    · rw [if_pos hadj] at hr
      omega
    · rw [if_neg hadj] at hr
      omega
  have hD2 : ((Finset.univ : Finset (C : Set V)).filter (fun u => H.degree u = 2)).card ≤ 3 := by
    have hsub : ((Finset.univ : Finset (C : Set V)).filter (fun u => H.degree u = 2)).image
        (fun u : (C : Set V) => (u.1 : V)) ⊆ G.neighborFinset s ∩ W := by
      intro x hx
      obtain ⟨u, hu, hux⟩ := Finset.mem_image.mp hx
      have hdeg2 : H.degree u = 2 := (Finset.mem_filter.mp hu).2
      have huW : u.1 ∈ W := by rw [hWins]; exact Finset.mem_insert_of_mem u.2
      have hune : u.1 ≠ s := (Finset.mem_erase.mp u.2).1
      have hadj : G.Adj u.1 s := by
        by_contra hno
        have hminu := hmin u.1 huW hune
        have hr := hdegrel u
        rw [if_neg hno, hdeg2] at hr
        omega
      rw [← hux]
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s u.1).mpr hadj.symm, huW⟩
    have hcardle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext h)] at hcardle
    have hs23 : (G.neighborFinset s ∩ W).card ≤ 3 := by rcases hs2 with h | h <;> omega
    omega
  have hNpos : 0 < (G.neighborFinset s ∩ W).card := by rcases hs2 with h | h <;> omega
  have hmain : ∃ P' : PathVec G 6, P'.f 0 = s ∧
      (∀ i, P'.f i ∈ W) ∧ (∀ v ∈ W, ∃ i, P'.f i = v) := by
    by_cases hex : ∃ u : (C : Set V), H.degree u = 2
    · obtain ⟨v0, hv0⟩ := hex
      have hv0W : v0.1 ∈ W := by rw [hWins]; exact Finset.mem_insert_of_mem v0.2
      have hv0ne : v0.1 ≠ s := (Finset.mem_erase.mp v0.2).1
      have hv0adj : G.Adj v0.1 s := by
        by_contra hno
        have hminv := hmin v0.1 hv0W hv0ne
        have hr := hdegrel v0
        rw [if_neg hno, hv0] at hr
        omega
      obtain ⟨P, hP0⟩ := ttA_pathOfDecide G C hCcard hδ hD2 v0 hv0
      exact ttA_prepend W C s hWins hsC P v0 hP0 hv0adj.symm hCcard
    · have hge3 : ∀ u : (C : Set V), 3 ≤ H.degree u := by
        intro u
        have h1 := hδ u
        have h2 : H.degree u ≠ 2 := fun h => hex ⟨u, h⟩
        omega
      have hcard6 : Fintype.card (C : Set V) = 6 := by
        rw [ttA_card_coe_set C, hCcard]
      have hore : ∀ u v : (C : Set V), u ≠ v → ¬ H.Adj u v →
          Fintype.card (C : Set V) ≤ H.degree u + H.degree v := by
        intro u v _ _
        have h1 := hge3 u
        have h2 := hge3 v
        omega
      obtain ⟨Ccyc⟩ := exists_hamCycle_of_ore H (by omega) hore
      obtain ⟨u0val, hu0⟩ := Finset.card_pos.mp hNpos
      have hu0mem := Finset.mem_inter.mp hu0
      have hsu0 : G.Adj s u0val := (G.mem_neighborFinset s u0val).mp hu0mem.1
      have hu0C : u0val ∈ C := by
        dsimp only [C]
        exact Finset.mem_erase.mpr ⟨hsu0.ne.symm, hu0mem.2⟩
      let u0 : (C : Set V) := ⟨u0val, hu0C⟩
      have hsu0' : G.Adj s u0.1 := hsu0
      obtain ⟨P, hP0⟩ := ttA_pathOfCycle hcard6 Ccyc u0
      exact ttA_prepend W C s hWins hsC P u0 hP0 hsu0' hCcard
  obtain ⟨P', hP0, hPW, hPs⟩ := hmain
  have hk : W.card - 1 = 6 := by omega
  let cf : Fin (W.card - 1 + 1) → Fin 7 := fun i => Fin.cast (by omega) i
  let Pfun : Fin (W.card - 1 + 1) → V := fun i => P'.f (cf i)
  have hPfun_inj : Function.Injective Pfun := by
    intro i j hij
    have h2 : cf i = cf j := P'.inj hij
    apply Fin.ext
    have := congrArg Fin.val h2
    simpa [cf, Fin.val_cast] using this
  have hPfun_adj : ∀ i : Fin (W.card - 1), G.Adj (Pfun i.castSucc) (Pfun i.succ) := by
    intro i
    let j : Fin 6 := ⟨i.1, by have := i.2; omega⟩
    have hc1 : cf i.castSucc = j.castSucc := by
      apply Fin.ext
      simp [cf, Fin.val_cast, Fin.val_castSucc, j]
    have hc2 : cf i.succ = j.succ := by
      apply Fin.ext
      simp [cf, Fin.val_cast, Fin.val_succ, j]
    have hadj := P'.adj j
    dsimp only [Pfun]
    rw [hc1, hc2]
    exact hadj
  let P : PathVec G (W.card - 1) := ⟨Pfun, hPfun_inj, hPfun_adj⟩
  refine ⟨P, ?_, ?_, ?_⟩
  · have hc0 : cf 0 = 0 := by
      apply Fin.ext
      simp [cf]
    dsimp only [P, Pfun]
    rw [hc0]
    exact hP0
  · intro i
    exact hPW (cf i)
  · intro v hv
    obtain ⟨j, hj⟩ := hPs v hv
    refine ⟨Fin.cast (by omega : 7 = W.card - 1 + 1) j, ?_⟩
    dsimp only [P, Pfun]
    have hcc : cf (Fin.cast (by omega : 7 = W.card - 1 + 1) j) = j := by
      apply Fin.ext
      simp [cf]
    rw [hcc, hj]

#print axioms WOWII190.twin_W_hamPath_from_of_deg_le3
