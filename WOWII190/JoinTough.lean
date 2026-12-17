import WOWII190.OreTraceable
import WOWII190.DeadLeafUnified

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Join with K₁, 1-Toughness, and Non-1-Tough Cut Reductions (0 sorry) -/

/-- The join `H = G ∨ K₁` on `Option V`, where `none` is the universal apex vertex. -/
def JoinK1 (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj a b := match a, b with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some u, some v => G.Adj u v
  symm := ⟨by
    rintro (_ | u) (_ | v) h
    · exact h
    · trivial
    · trivial
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | u) h
    · exact h
    · exact G.loopless.irrefl u h⟩

instance instDecidableRelJoinK1 (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (JoinK1 G).Adj := fun a b => by
  cases a <;> cases b <;> dsimp [JoinK1] <;> infer_instance

lemma degree_joinK1_some (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (JoinK1 G).degree (some v) = G.degree v + 1 := by
  rw [← (JoinK1 G).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  have heq : (JoinK1 G).neighborFinset (some v) =
      insert none ((G.neighborFinset v).image some) := by
    ext x; cases x with
    | none => simp [JoinK1]
    | some u => simp [JoinK1]
  have hnot : (none : Option V) ∉ (G.neighborFinset v).image some := by simp
  rw [heq, Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj h)]

lemma degree_joinK1_none (G : SimpleGraph V) [DecidableRel G.Adj] :
    (JoinK1 G).degree none = Fintype.card V := by
  rw [← (JoinK1 G).card_neighborFinset_eq_degree]
  have heq : (JoinK1 G).neighborFinset none = Finset.univ.image some := by
    ext x; cases x with
    | none => simp [JoinK1]
    | some u => simp [JoinK1]
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj h), Finset.card_univ]

/-- If `JoinK1 G` has a Hamiltonian cycle, then `G` is traceable! (0 sorry) -/
theorem isTraceable_of_hamCycle_joinK1 [Nontrivial V] (G : SimpleGraph V)
    (C : CycleVec (JoinK1 G) (Fintype.card (Option V))) :
    IsTraceable G := by
  have hcard : Fintype.card (Option V) = Fintype.card V + 1 := Fintype.card_option
  have hVpos : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hbij : Function.Bijective C.f :=
    (Fintype.bijective_iff_injective_and_card C.f).mpr ⟨C.inj, by simp⟩
  obtain ⟨r, hr⟩ := hbij.2 none
  let idx (t : Fin (Fintype.card V)) : Fin (Fintype.card (Option V)) :=
    ⟨(r.1 + 1 + t.1) % Fintype.card (Option V), Nat.mod_lt _ (by omega)⟩
  have hidx_ne : ∀ t : Fin (Fintype.card V), C.f (idx t) ≠ none := by
    intro t heq
    have h1 := congrArg Fin.val (C.inj (heq.trans hr.symm))
    dsimp [idx] at h1
    by_cases hle : r.1 + (1 + t.1) < Fintype.card (Option V)
    · have : (r.1 + 1 + t.1) % Fintype.card (Option V) = r.1 + 1 + t.1 :=
        Nat.mod_eq_of_lt (by omega)
      omega
    · have hsub : (r.1 + 1 + t.1) % Fintype.card (Option V) =
          r.1 + 1 + t.1 - Fintype.card (Option V) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  let g : Fin (Fintype.card V) → V := fun t => Option.get (C.f (idx t)) (Option.isSome_iff_ne_none.mpr (hidx_ne t))
  have hg_some : ∀ t, some (g t) = C.f (idx t) := fun t => Option.some_get _
  have hginj : Function.Injective g := by
    intro a b hab
    have h1 := congrArg Fin.val (C.inj ((hg_some a).symm.trans ((congrArg some hab).trans (hg_some b))))
    dsimp [idx] at h1
    by_cases ha : r.1 + 1 + a.1 < Fintype.card (Option V)
    · by_cases hb : r.1 + 1 + b.1 < Fintype.card (Option V)
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1; exact Fin.ext (by omega)
      · have hmb : (r.1 + 1 + b.1) % Fintype.card (Option V) = r.1 + 1 + b.1 - Fintype.card (Option V) := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt ha, hmb] at h1; exact Fin.ext (by omega)
    · by_cases hb : r.1 + 1 + b.1 < Fintype.card (Option V)
      · have hma : (r.1 + 1 + a.1) % Fintype.card (Option V) = r.1 + 1 + a.1 - Fintype.card (Option V) := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hma, Nat.mod_eq_of_lt hb] at h1; exact Fin.ext (by omega)
      · have hma : (r.1 + 1 + a.1) % Fintype.card (Option V) = r.1 + 1 + a.1 - Fintype.card (Option V) := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hmb : (r.1 + 1 + b.1) % Fintype.card (Option V) = r.1 + 1 + b.1 - Fintype.card (Option V) := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hma, hmb] at h1; exact Fin.ext (by omega)
  let k := Fintype.card V - 1
  have hk1 : k + 1 = Fintype.card V := by omega
  let P : PathVec G k :=
    { f := fun t => g ⟨t.1, by omega⟩
      inj := fun a b h => Fin.ext (by have := congrArg Fin.val (hginj h); dsimp at this; exact this)
      adj := fun t => by
        have hadj := C.adj (idx ⟨t.1, by omega⟩)
        have hnext : (⟨((idx ⟨t.1, by omega⟩).1 + 1) % Fintype.card (Option V),
            Nat.mod_lt _ (by omega)⟩ : Fin (Fintype.card (Option V))) =
            idx ⟨t.1 + 1, by omega⟩ := by
          apply Fin.ext; dsimp [idx]
          rw [Nat.mod_add_mod]
          have : r.1 + 1 + t.1 + 1 = r.1 + 1 + (t.1 + 1) := by omega
          rw [this]
        rw [hnext, ← hg_some ⟨t.1, by omega⟩, ← hg_some ⟨t.1 + 1, by omega⟩] at hadj
        exact hadj }
  exact ⟨P.f 0, P.f (Fin.last k), PathVec.toWalkAux k P.f P.adj, P.isHamiltonian_of_card_eq hk1⟩

/-- **1-Toughness** (quotient-free surjection formulation). -/
def IsOneTough {W : Type*} [Fintype W] (H : SimpleGraph W) : Prop :=
  ∀ (S : Finset W), S.Nonempty →
    ∀ (f : {w : W // w ∉ S} → Fin (S.card + 1)),
      Function.Surjective f → ∃ u v : {w : W // w ∉ S}, H.Adj u.1 v.1 ∧ f u ≠ f v

/-- Any 1-tough graph on `≥ 3` vertices is 2-connected (`H - {v}` is connected for all `v`). -/
theorem twoConnected_of_oneTough {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hT : IsOneTough H) (hcard3 : 3 ≤ Fintype.card W) (v : W) :
    (H.induce {w : W | w ≠ v}).Connected := by
  haveI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u0, hu0v⟩ := exists_ne v
  haveI : Nonempty ({w : W | w ≠ v} : Set W) := ⟨⟨u0, hu0v⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  by_contra hnot
  let S : Finset W := {v}
  have hScard : S.card = 1 := Finset.card_singleton v
  let H' := H.induce {w : W | w ≠ v}
  let toSub : {w : W // w ∉ S} → ({w : W | w ≠ v} : Set W) :=
    fun x => ⟨x.1, fun h => x.2 (Finset.mem_singleton.mpr h)⟩
  let f : {w : W // w ∉ S} → Fin (S.card + 1) := fun x =>
    if H'.Reachable a (toSub x) then ⟨0, by omega⟩ else ⟨1, by omega⟩
  have hsurj : Function.Surjective f := by
    intro y
    have hy : y.1 = 0 ∨ y.1 = 1 := by omega
    rcases hy with hy0 | hy1
    · refine ⟨⟨a.1, fun h => a.2 (Finset.mem_singleton.mp h)⟩, ?_⟩
      apply Fin.ext; dsimp only [f]
      have ha_eq : toSub ⟨a.1, fun h => a.2 (Finset.mem_singleton.mp h)⟩ = a := Subtype.ext rfl
      rw [ha_eq, if_pos (SimpleGraph.Reachable.refl a)]; exact hy0.symm
    · refine ⟨⟨b.1, fun h => b.2 (Finset.mem_singleton.mp h)⟩, ?_⟩
      apply Fin.ext; dsimp only [f]
      have hb_eq : toSub ⟨b.1, fun h => b.2 (Finset.mem_singleton.mp h)⟩ = b := Subtype.ext rfl
      rw [hb_eq, if_neg hnot]; exact hy1.symm
  obtain ⟨u, w, huw, hne_f⟩ := hT S ⟨v, Finset.mem_singleton_self v⟩ f hsurj
  have hreach_uw : H'.Reachable (toSub u) (toSub w) := SimpleGraph.Adj.reachable huw
  apply hne_f
  dsimp only [f]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (h1.trans hreach_uw) h2
  · exact absurd (h2.trans hreach_uw.symm) h1
  · rfl

/-- In a connected 1-tough graph `H` on `≥ 2` vertices, every independent set `I` satisfies `2 * |I| ≤ |W|`. -/
theorem two_mul_indep_le_card_of_oneTough {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hConn : H.Connected) (hT : IsOneTough H)
    (hcard2 : 2 ≤ Fintype.card W)
    (I : Finset W) (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) :
    2 * I.card ≤ Fintype.card W := by
  by_contra hgt
  let S : Finset W := Finset.univ \ I
  have hI_le : I.card ≤ Fintype.card W := Finset.card_le_univ I
  have hScard : S.card = Fintype.card W - I.card := by
    dsimp [S]; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  by_cases hSne : S.Nonempty
  · have hlt : S.card + 1 ≤ I.card := by omega
    have hcomp : ∀ x : {w : W // w ∉ S}, x.1 ∈ I := fun x => by
      by_contra hni; exact x.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hni⟩)
    let eI : I ≃ Fin I.card := Fintype.equivFinOfCardEq (Fintype.card_coe I)
    let f : {w : W // w ∉ S} → Fin (S.card + 1) := fun x =>
      let idx := (eI ⟨x.1, hcomp x⟩).1
      if h : idx < S.card then ⟨idx, by omega⟩ else ⟨S.card, by omega⟩
    have hsurj : Function.Surjective f := by
      intro y
      let j : Fin I.card := ⟨y.1, by omega⟩
      let w : I := eI.symm j
      have hwS : w.1 ∉ S := fun h => (Finset.mem_sdiff.mp h).2 w.2
      refine ⟨⟨w.1, hwS⟩, ?_⟩
      apply Fin.ext; dsimp only [f]
      have heq : (eI ⟨w.1, hcomp ⟨w.1, hwS⟩⟩).1 = y.1 := by
        have : (⟨w.1, hcomp ⟨w.1, hwS⟩⟩ : I) = w := Subtype.ext rfl
        rw [this, Equiv.apply_symm_apply]
      by_cases hy : y.1 < S.card
      · rw [dif_pos (by omega)]; exact heq
      · rw [dif_neg (by omega)]; dsimp; omega
    obtain ⟨u, v, huv, _⟩ := hT S hSne f hsurj
    exact hind u.1 (hcomp u) v.1 (hcomp v) huv
  · have hIall : ∀ w : W, w ∈ I := fun w => by
      by_contra hni
      exact hSne ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hni⟩⟩
    haveI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, v, huv⟩ := exists_pair_ne W
    obtain ⟨p⟩ := hConn u v
    cases p with
    | nil => exact absurd rfl huv
    | @cons _ w _ hadj _ => exact hind u (hIall u) w (hIall w) hadj

/-- **Characterization of Non-1-Toughness of `H = G ∨ K₁`**:
If `G` is connected and `¬ IsOneTough (JoinK1 G)`, then there exists a nonempty cut `S : Finset V`
and a surjection `f : {v : V // v ∉ S} → Fin (S.card + 2)` constant on all edges of `G - S`! (0 sorry) -/
theorem exists_cut_of_not_oneTough_joinK1 (G : SimpleGraph V) (hG : G.Connected)
    (hnot : ¬ IsOneTough (JoinK1 G)) :
    ∃ (S : Finset V) (_hSne : S.Nonempty) (f : {v : V // v ∉ S} → Fin (S.card + 2)),
      Function.Surjective f ∧ ∀ u v : {v : V // v ∉ S}, G.Adj u.1 v.1 → f u = f v := by
  unfold IsOneTough at hnot
  push Not at hnot
  obtain ⟨SH, hSHne, fH, hsurjH, hconstH⟩ := hnot
  have hnone_mem : (none : Option V) ∈ SH := by
    by_contra hnone_not
    have hcard_ge : 2 ≤ SH.card + 1 := by
      have := Finset.card_pos.mpr hSHne; omega
    obtain ⟨a, ha⟩ := hsurjH ⟨0, by omega⟩
    obtain ⟨b, hb⟩ := hsurjH ⟨1, by omega⟩
    let apex : {w : Option V // w ∉ SH} := ⟨none, hnone_not⟩
    have hfa : fH a = fH apex := by
      cases ha1 : a.1 with
      | none => exact congrArg fH (Subtype.ext ha1)
      | some u =>
        have hadj : (JoinK1 G).Adj a.1 apex.1 := by rw [ha1]; trivial
        exact hconstH a apex hadj
    have hfb : fH b = fH apex := by
      cases hb1 : b.1 with
      | none => exact congrArg fH (Subtype.ext hb1)
      | some u =>
        have hadj : (JoinK1 G).Adj b.1 apex.1 := by rw [hb1]; trivial
        exact hconstH b apex hadj
    have h01 : (⟨0, by omega⟩ : Fin (SH.card + 1)) = ⟨1, by omega⟩ := by
      rw [← ha, ← hb, hfa, hfb]
    have := congrArg Fin.val h01; simp at this
  let S : Finset V := Finset.univ.filter (fun v => some v ∈ SH)
  have hS_eq : SH = insert none (S.image some) := by
    ext x; cases x with
    | none => simp [hnone_mem]
    | some v => simp [S]
  have hSHcard : SH.card = S.card + 1 := by
    rw [hS_eq, Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj h)]
  have hSne : S.Nonempty := by
    by_contra hSempty
    have hS0 : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hSempty)
    obtain ⟨a, ha⟩ := hsurjH ⟨0, by omega⟩
    obtain ⟨b, hb⟩ := hsurjH ⟨1, by omega⟩
    cases ha1 : a.1 with
    | none => exact a.2 (ha1 ▸ hnone_mem)
    | some va =>
      cases hb1 : b.1 with
      | none => exact b.2 (hb1 ▸ hnone_mem)
      | some vb =>
        have hconst_walk : ∀ (x y : V) (p : G.Walk x y)
            (hx : (some x : Option V) ∉ SH) (hy : (some y : Option V) ∉ SH),
            fH ⟨some x, hx⟩ = fH ⟨some y, hy⟩ := by
          intro x y p
          induction p with
          | nil => intro _ _; rfl
          | @cons u w z hadj rest ih =>
            intro hu hz
            have hw : (some w : Option V) ∉ SH := by
              intro hwSH
              have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwSH⟩
              exact hSempty ⟨w, hwS⟩
            exact (hconstH ⟨some u, hu⟩ ⟨some w, hw⟩ hadj).trans (ih hw hz)
        obtain ⟨p⟩ := hG va vb
        have hfeq := hconst_walk va vb p (ha1 ▸ a.2) (hb1 ▸ b.2)
        have hfa' : fH a = fH ⟨some va, ha1 ▸ a.2⟩ := congrArg fH (Subtype.ext ha1)
        have hfb' : fH b = fH ⟨some vb, hb1 ▸ b.2⟩ := congrArg fH (Subtype.ext hb1)
        have h01 : (⟨0, by omega⟩ : Fin (SH.card + 1)) = ⟨1, by omega⟩ := by
          rw [← ha, ← hb, hfa', hfb', hfeq]
        have := congrArg Fin.val h01; simp at this
  let f : {v : V // v ∉ S} → Fin (S.card + 2) := fun x =>
    let y := fH ⟨some x.1, fun h => x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
    ⟨y.1, by omega⟩
  refine ⟨S, hSne, f, ?_, ?_⟩
  · intro j
    obtain ⟨w, hw⟩ := hsurjH ⟨j.1, by omega⟩
    cases hw1 : w.1 with
    | none => exact absurd (hw1 ▸ hnone_mem) w.2
    | some v =>
      have hvS : v ∉ S := fun h => w.2 (hw1 ▸ (Finset.mem_filter.mp h).2)
      refine ⟨⟨v, hvS⟩, ?_⟩
      apply Fin.ext; dsimp [f]
      have hweq : (⟨some v, fun h => hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩ :
          {x : Option V // x ∉ SH}) = w := Subtype.ext hw1.symm
      rw [hweq, hw]
  · intro u v huv
    apply Fin.ext; dsimp [f]
    exact congrArg Fin.val (hconstH _ _ huv)

/-- Fiber finset `C_i = {v ∉ S | f v = i}` of a cut surjection. -/
noncomputable def cutFiber (S : Finset V) {q : ℕ}
    (f : {v : V // v ∉ S} → Fin q) (i : Fin q) : Finset V :=
  Finset.univ.filter (fun v => ∃ hv : v ∉ S, f ⟨v, hv⟩ = i)

lemma cutFiber_nonempty (S : Finset V) {q : ℕ} (f : {v : V // v ∉ S} → Fin q)
    (hsurj : Function.Surjective f) (i : Fin q) :
    (cutFiber S f i).Nonempty := by
  obtain ⟨⟨v, hv⟩, hfv⟩ := hsurj i
  exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, hfv⟩⟩

lemma cutFiber_disjoint (S : Finset V) {q : ℕ} (f : {v : V // v ∉ S} → Fin q)
    {i j : Fin q} (hij : i ≠ j) :
    Disjoint (cutFiber S f i) (cutFiber S f j) := by
  rw [Finset.disjoint_left]
  intro v hvi hvj
  obtain ⟨_, hf1⟩ := (Finset.mem_filter.mp hvi).2
  obtain ⟨_, hf2⟩ := (Finset.mem_filter.mp hvj).2
  exact hij (hf1.symm.trans hf2)

lemma cutFiber_card_lower (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {q : ℕ} (f : {v : V // v ∉ S} → Fin q)
    (hconst : ∀ u v : {v : V // v ∉ S}, G.Adj u.1 v.1 → f u = f v)
    {s : ℕ} (hmin : ∀ v : V, s ≤ G.degree v) (i : Fin q)
    {u : V} (hu : u ∈ cutFiber S f i) :
    s + 1 ≤ (cutFiber S f i).card + S.card := by
  obtain ⟨huS, hfu⟩ := (Finset.mem_filter.mp hu).2
  have hsub : G.neighborFinset u ⊆ (cutFiber S f i).erase u ∪ S := by
    intro w hw
    rw [G.mem_neighborFinset] at hw
    rw [Finset.mem_union, Finset.mem_erase]
    by_cases hwS : w ∈ S
    · exact Or.inr hwS
    · left
      refine ⟨hw.ne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwS, ?_⟩⟩
      exact (hconst ⟨u, huS⟩ ⟨w, hwS⟩ hw).symm.trans hfu
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hu] at hle
  have hpos : 1 ≤ (cutFiber S f i).card := Finset.card_pos.mpr ⟨u, hu⟩
  have hdu := hmin u
  omega

lemma sum_cutFiber_card_add_S (S : Finset V) {q : ℕ} (f : {v : V // v ∉ S} → Fin q) :
    S.card + ∑ i : Fin q, (cutFiber S f i).card = Fintype.card V := by
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin q)) (fun i => cutFiber S f i) :=
    fun i _ j _ hij => cutFiber_disjoint S f hij
  have hunion : S ∪ Finset.univ.biUnion (fun i => cutFiber S f i) = Finset.univ := by
    ext v; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases hv : v ∈ S
    · exact Or.inl hv
    · right; exact ⟨f ⟨v, hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, rfl⟩⟩
  have hdisjS : Disjoint S (Finset.univ.biUnion (fun i => cutFiber S f i)) := by
    rw [Finset.disjoint_left]
    intro v hvS hvU
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvU
    exact (Finset.mem_filter.mp hvi).2.1 hvS
  have h1 := Finset.card_union_of_disjoint hdisjS
  rw [hunion, Finset.card_univ, Finset.card_biUnion hdisj] at h1
  exact h1.symm

/-- **Non-1-Tough `H = G ∨ K₁`, Case `2 ≤ |S| ≤ s - 2` (`δ ≥ s ≥ 5`, `n ≤ 3s + 2`)**: IMPOSSIBLE! (0 sorry) -/
theorem nonOneTough_k_mid_impossible (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : ℕ} (hs : 5 ≤ s) (hmin : ∀ v : V, s ≤ G.degree v)
    (hcard : Fintype.card V ≤ 3 * s + 2)
    (S : Finset V) (hk_lo : 2 ≤ S.card) (hk_hi : S.card ≤ s - 2)
    (f : {v : V // v ∉ S} → Fin (S.card + 2))
    (hsurj : Function.Surjective f)
    (hconst : ∀ u v : {v : V // v ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    False := by
  have hsum := sum_cutFiber_card_add_S S f
  have heach : ∀ i : Fin (S.card + 2), s + 1 - S.card ≤ (cutFiber S f i).card := by
    intro i
    obtain ⟨u, hu⟩ := cutFiber_nonempty S f hsurj i
    have := cutFiber_card_lower G S f hconst hmin i hu
    omega
  have hlb : (S.card + 2) * (s + 1 - S.card) ≤ ∑ i : Fin (S.card + 2), (cutFiber S f i).card := by
    calc (S.card + 2) * (s + 1 - S.card)
        = ∑ _i : Fin (S.card + 2), (s + 1 - S.card) := by simp
      _ ≤ ∑ i : Fin (S.card + 2), (cutFiber S f i).card := Finset.sum_le_sum fun i _ => heach i
  have hsZ : (5 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
  have hk1Z : (2 : ℤ) ≤ (S.card : ℤ) := by exact_mod_cast hk_lo
  have hk2Z : (S.card : ℤ) ≤ (s : ℤ) - 2 := by omega
  have hsumZ : (S.card : ℤ) + ((S.card : ℤ) + 2) * ((s : ℤ) + 1 - (S.card : ℤ)) ≤ (Fintype.card V : ℤ) := by
    have h1 : S.card + (S.card + 2) * (s + 1 - S.card) ≤ Fintype.card V := by omega
    have hsub : ((s + 1 - S.card : ℕ) : ℤ) = (s : ℤ) + 1 - (S.card : ℤ) := by omega
    have h1Z : (S.card : ℤ) + ((S.card : ℤ) + 2) * ((s + 1 - S.card : ℕ) : ℤ) ≤ (Fintype.card V : ℤ) := by
      exact_mod_cast h1
    rwa [hsub] at h1Z
  have hcardZ : (Fintype.card V : ℤ) ≤ 3 * (s : ℤ) + 2 := by exact_mod_cast hcard
  nlinarith

/-- **Non-1-Tough `H = G ∨ K₁`, Case `|S| = s - 1` (`δ ≥ s ≥ 5`, `n ≤ 3s + 2`)**: `(2 * s : ℝ) ≤ Ls G`! (0 sorry) -/
theorem nonOneTough_k_pred (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {s : ℕ} (hs : 5 ≤ s)
    (hmin : ∀ v : V, s ≤ G.degree v) (hcard : Fintype.card V ≤ 3 * s + 2)
    (S : Finset V) (hk : S.card = s - 1)
    (f : {v : V // v ∉ S} → Fin (S.card + 2))
    (hsurj : Function.Surjective f)
    (hconst : ∀ u v : {v : V // v ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    (2 * s : ℝ) ≤ Ls G := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v0, hv0S⟩ := hSne
  have hge2 : ∀ i : Fin (S.card + 2), 2 ≤ (cutFiber S f i).card := by
    intro i; obtain ⟨u, hu⟩ := cutFiber_nonempty S f hsurj i
    have := cutFiber_card_lower G S f hconst hmin i hu; omega
  let smallIdx := Finset.univ.filter (fun i : Fin (S.card + 2) => (cutFiber S f i).card = 2)
  have hsmall_card : s ≤ smallIdx.card := by
    by_contra hlt
    have hbig : ∀ i ∈ Finset.univ \ smallIdx, 3 ≤ (cutFiber S f i).card := by
      intro i hi
      have hni : i ∉ smallIdx := (Finset.mem_sdiff.mp hi).2
      have hne2 : (cutFiber S f i).card ≠ 2 := fun h => hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      have := hge2 i; omega
    have hsplit : ∑ i : Fin (S.card + 2), (cutFiber S f i).card =
        (∑ i ∈ smallIdx, (cutFiber S f i).card) + (∑ i ∈ Finset.univ \ smallIdx, (cutFiber S f i).card) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have h1 : ∑ i ∈ smallIdx, (cutFiber S f i).card = 2 * smallIdx.card := by
      calc ∑ i ∈ smallIdx, (cutFiber S f i).card
          = ∑ _i ∈ smallIdx, 2 := Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
        _ = 2 * smallIdx.card := by simp [mul_comm]
    have h2 : 3 * (Finset.univ \ smallIdx).card ≤ ∑ i ∈ Finset.univ \ smallIdx, (cutFiber S f i).card := by
      calc 3 * (Finset.univ \ smallIdx).card
          = ∑ _i ∈ Finset.univ \ smallIdx, 3 := by simp [mul_comm]
        _ ≤ ∑ i ∈ Finset.univ \ smallIdx, (cutFiber S f i).card := Finset.sum_le_sum hbig
    have hdiff : (Finset.univ \ smallIdx).card = (S.card + 2) - smallIdx.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hsum := sum_cutFiber_card_add_S S f
    have hle_sm : smallIdx.card ≤ S.card + 2 := by
      have := Finset.card_le_univ smallIdx; simpa using this
    omega
  have hadj_v0 : ∀ i ∈ smallIdx, ∀ u ∈ cutFiber S f i, G.Adj v0 u := by
    intro i hi u hu
    have hci : (cutFiber S f i).card = 2 := (Finset.mem_filter.mp hi).2
    obtain ⟨huS, hfu⟩ := (Finset.mem_filter.mp hu).2
    have hsub : G.neighborFinset u ⊆ (cutFiber S f i).erase u ∪ S := by
      intro w hw
      rw [G.mem_neighborFinset] at hw
      rw [Finset.mem_union, Finset.mem_erase]
      by_cases hwS : w ∈ S
      · exact Or.inr hwS
      · left; exact ⟨hw.ne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwS, (hconst ⟨u, huS⟩ ⟨w, hwS⟩ hw).symm.trans hfu⟩⟩
    have hSsub : S ⊆ G.neighborFinset u := by
      by_contra hnot
      rw [Finset.not_subset] at hnot
      obtain ⟨w, hwS, hwnot⟩ := hnot
      have hsub2 : G.neighborFinset u ⊆ (cutFiber S f i).erase u ∪ S.erase w := by
        intro x hx
        rcases Finset.mem_union.mp (hsub hx) with h1 | h2
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun hxw => hwnot (hxw ▸ hx), h2⟩)
      have hle := (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
      rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hu, Finset.card_erase_of_mem hwS] at hle
      have := hmin u; omega
    exact ((G.mem_neighborFinset u v0).mp (hSsub hv0S)).symm
  let U := smallIdx.biUnion (fun i => cutFiber S f i)
  have hU_sub : U ⊆ G.neighborFinset v0 := by
    intro u hu
    obtain ⟨i, hi, hui⟩ := Finset.mem_biUnion.mp hu
    rw [G.mem_neighborFinset]; exact hadj_v0 i hi u hui
  have hU_card : 2 * s ≤ U.card := by
    have hdisj : Set.PairwiseDisjoint (smallIdx : Set (Fin (S.card + 2))) (fun i => cutFiber S f i) :=
      fun i _ j _ hij => cutFiber_disjoint S f hij
    rw [Finset.card_biUnion hdisj]
    have hsum : ∑ i ∈ smallIdx, (cutFiber S f i).card = 2 * smallIdx.card := by
      calc ∑ i ∈ smallIdx, (cutFiber S f i).card
          = ∑ _i ∈ smallIdx, 2 := Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
        _ = 2 * smallIdx.card := by simp [mul_comm]
    omega
  have hdeg_v0 : 2 * s ≤ G.degree v0 := by
    rw [← G.card_neighborFinset_eq_degree]
    exact hU_card.trans (Finset.card_le_card hU_sub)
  let Tbase : Subgraph G :=
    { verts := {v0}
      Adj := fun _ _ => False
      adj_sub := fun h => False.elim h
      edge_vert := fun h => False.elim h
      symm := ⟨fun _ _ h => False.elim h⟩ }
  have hTbase : IsTree Tbase.coe := by
    haveI : Nonempty Tbase.verts := ⟨⟨v0, rfl⟩⟩
    refine ⟨SimpleGraph.Connected.mk fun a b => ?_, fun _ p hp => ?_⟩
    · have ha : a = ⟨v0, rfl⟩ := Subtype.ext a.2
      have hb : b = ⟨v0, rfl⟩ := Subtype.ext b.2
      rw [ha, hb]
    · cases p with
      | nil => exact absurd hp.three_le_length (by simp)
      | cons hadj _ => exact False.elim hadj
  let S0 := G.neighborFinset v0
  have hS0_disj : ∀ w ∈ S0, w ∉ Tbase.verts := fun w hw hmem =>
    G.loopless.irrefl v0 ((G.mem_neighborFinset v0 w).mp hw |> fun h => hmem ▸ h)
  have hS0_adj : ∀ w ∈ S0, G.Adj v0 w := fun w hw => (G.mem_neighborFinset v0 w).mp hw
  let T0 := addStarSub Tbase v0 rfl S0 hS0_adj
  have hT0 : IsTree T0.coe := isTree_addStarSub G Tbase hTbase v0 rfl S0 hS0_disj hS0_adj
  have hL0 : G.degree v0 ≤ (leafFinset T0).card := by
    rw [← G.card_neighborFinset_eq_degree]
    apply Finset.card_le_card
    intro w hw
    rw [leafFinset, Finset.mem_filter, Set.mem_toFinset]
    exact ⟨Or.inr hw, addStarSub_degree_new G Tbase v0 rfl S0 hS0_disj hS0_adj hw⟩
  have hleR : (2 * s : ℝ) ≤ ((leafFinset T0).card : ℝ) := by
    have : 2 * s ≤ (leafFinset T0).card := hdeg_v0.trans hL0
    exact_mod_cast this
  exact hleR.trans (ls_ge_leaves_of_subtree G hG T0 hT0)

/-- **Non-1-Tough `H = G ∨ K₁`, Case `|S| = 1` (`δ ≥ s ≥ 3`, `q ≥ 3`)**: `(2 * s : ℝ) ≤ Ls G`! (0 sorry) -/
theorem nonOneTough_k1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {s : ℕ} (hs : 3 ≤ s)
    (hmin : ∀ v : V, s ≤ G.degree v)
    (v0 : V) (f : {v : V // v ∉ ({v0} : Finset V)} → Fin 3)
    (hsurj : Function.Surjective f)
    (hconst : ∀ u v : {v : V // v ∉ ({v0} : Finset V)}, G.Adj u.1 v.1 → f u = f v) :
    (2 * s : ℝ) ≤ Ls G := by
  have hex_u : ∀ i : Fin 3, ∃ u ∈ cutFiber ({v0} : Finset V) f i, G.Adj v0 u := by
    intro i
    obtain ⟨w0, hw0⟩ := cutFiber_nonempty ({v0} : Finset V) f hsurj i
    obtain ⟨p0⟩ := hG w0 v0
    have hstep : ∀ {x y : V} (p : G.Walk x y), y = v0 → x ∈ cutFiber ({v0} : Finset V) f i →
        ∃ u ∈ cutFiber ({v0} : Finset V) f i, G.Adj v0 u := by
      intro x y p
      induction p with
      | nil =>
        intro hy hx
        subst hy
        exact absurd (Finset.mem_singleton_self _) (Finset.mem_filter.mp hx).2.1
      | @cons a b c hadj rest ih =>
        intro hc ha
        by_cases hb : b = v0
        · subst hb; exact ⟨a, ha, hadj.symm⟩
        · have hbS : b ∉ ({v0} : Finset V) := fun h => hb (Finset.mem_singleton.mp h)
          obtain ⟨haS, hfa⟩ := (Finset.mem_filter.mp ha).2
          have hb_in : b ∈ cutFiber ({v0} : Finset V) f i :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbS, (hconst ⟨a, haS⟩ ⟨b, hbS⟩ hadj).symm.trans hfa⟩
          exact ih hc hb_in
    exact hstep p0 rfl hw0
  choose u hu_mem hu_adj using hex_u
  let Tbase : Subgraph G :=
    { verts := {v0}
      Adj := fun _ _ => False
      adj_sub := fun h => False.elim h
      edge_vert := fun h => False.elim h
      symm := ⟨fun _ _ h => False.elim h⟩ }
  have hTbase : IsTree Tbase.coe := by
    haveI : Nonempty Tbase.verts := ⟨⟨v0, rfl⟩⟩
    refine ⟨SimpleGraph.Connected.mk fun a b => ?_, fun _ p hp => ?_⟩
    · have ha : a = ⟨v0, rfl⟩ := Subtype.ext a.2
      have hb : b = ⟨v0, rfl⟩ := Subtype.ext b.2
      rw [ha, hb]
    · cases p with
      | nil => exact absurd hp.three_le_length (by simp)
      | cons hadj _ => exact False.elim hadj
  let Uset : Finset V := Finset.univ.image u
  have hU_disj : ∀ w ∈ Uset, w ∉ Tbase.verts := by
    intro w hw hmem
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    have hwv0 : u i = v0 := hmem
    exact (Finset.mem_filter.mp (hu_mem i)).2.1 (hwv0 ▸ Finset.mem_singleton_self v0)
  have hU_adj : ∀ w ∈ Uset, G.Adj v0 w := by
    intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw; exact hu_adj i
  let T0 := addStarSub Tbase v0 rfl Uset hU_adj
  have hT0 : IsTree T0.coe := isTree_addStarSub G Tbase hTbase v0 rfl Uset hU_disj hU_adj
  let N (i : Fin 3) : Finset V := (G.neighborFinset (u i)).erase v0
  have hN_sub : ∀ i, N i ⊆ cutFiber ({v0} : Finset V) f i := by
    intro i w hw
    rw [Finset.mem_erase, G.mem_neighborFinset] at hw
    have hwS : w ∉ ({v0} : Finset V) := fun h => hw.1 (Finset.mem_singleton.mp h)
    obtain ⟨huiS, hfui⟩ := (Finset.mem_filter.mp (hu_mem i)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwS, (hconst ⟨u i, huiS⟩ ⟨w, hwS⟩ hw.2).symm.trans hfui⟩
  have hN_not_u : ∀ i j, ∀ w ∈ N i, w ≠ u j := by
    intro i j w hw hEq
    subst hEq
    by_cases hij : i = j
    · subst hij
      have := (Finset.mem_erase.mp hw).2
      rw [G.mem_neighborFinset] at this; exact G.loopless.irrefl _ this
    · exact Finset.disjoint_left.mp (cutFiber_disjoint ({v0} : Finset V) f hij) (hN_sub i hw) (hu_mem j)
  have hN_card : ∀ i, s - 1 ≤ (N i).card := by
    intro i
    have hv0_in : v0 ∈ G.neighborFinset (u i) := by rw [G.mem_neighborFinset]; exact (hu_adj i).symm
    have h1 : (N i).card = G.degree (u i) - 1 := by
      dsimp [N]; rw [Finset.card_erase_of_mem hv0_in, G.card_neighborFinset_eq_degree]
    have := hmin (u i); omega
  have hN_adj : ∀ i, ∀ w ∈ N i, G.Adj (u i) w := fun i w hw =>
    (G.mem_neighborFinset (u i) w).mp (Finset.mem_erase.mp hw).2
  have hu_in_T0 : ∀ i, u i ∈ T0.verts := fun i => Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hN0_disj : ∀ w ∈ N 0, w ∉ T0.verts := by
    rintro w hw (h1 | h2)
    · exact (Finset.mem_erase.mp hw).1 h1
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2; exact hN_not_u 0 j (u j) hw rfl
  let T1 := addStarSub T0 (u 0) (hu_in_T0 0) (N 0) (hN_adj 0)
  have hT1 : IsTree T1.coe := isTree_addStarSub G T0 hT0 (u 0) (hu_in_T0 0) (N 0) hN0_disj (hN_adj 0)
  have hN1_disj : ∀ w ∈ N 1, w ∉ T1.verts := by
    rintro w hw ((h1 | h2) | h3)
    · exact (Finset.mem_erase.mp hw).1 h1
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2; exact hN_not_u 1 j (u j) hw rfl
    · exact Finset.disjoint_left.mp (cutFiber_disjoint ({v0} : Finset V) f (by decide : (1 : Fin 3) ≠ 0))
        (hN_sub 1 hw) (hN_sub 0 h3)
  let T2 := addStarSub T1 (u 1) (Or.inl (hu_in_T0 1)) (N 1) (hN_adj 1)
  have hT2 : IsTree T2.coe := isTree_addStarSub G T1 hT1 (u 1) (Or.inl (hu_in_T0 1)) (N 1) hN1_disj (hN_adj 1)
  have hN2_disj : ∀ w ∈ N 2, w ∉ T2.verts := by
    rintro w hw (((h1 | h2) | h3) | h4)
    · exact (Finset.mem_erase.mp hw).1 h1
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2; exact hN_not_u 2 j (u j) hw rfl
    · exact Finset.disjoint_left.mp (cutFiber_disjoint ({v0} : Finset V) f (by decide : (2 : Fin 3) ≠ 0))
        (hN_sub 2 hw) (hN_sub 0 h3)
    · exact Finset.disjoint_left.mp (cutFiber_disjoint ({v0} : Finset V) f (by decide : (2 : Fin 3) ≠ 1))
        (hN_sub 2 hw) (hN_sub 1 h4)
  let T3 := addStarSub T2 (u 2) (Or.inl (Or.inl (hu_in_T0 2))) (N 2) (hN_adj 2)
  have hT3 : IsTree T3.coe :=
    isTree_addStarSub G T2 hT2 (u 2) (Or.inl (Or.inl (hu_in_T0 2))) (N 2) hN2_disj (hN_adj 2)
  have hsub_L : (N 0 ∪ N 1 ∪ N 2) ⊆ leafFinset T3 := by
    intro w hw
    rw [leafFinset, Finset.mem_filter, Set.mem_toFinset]
    rcases Finset.mem_union.mp hw with h01 | h2
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · refine ⟨Or.inl (Or.inl (Or.inr h0)), ?_⟩
        rw [addStarSub_degree_other G T2 (u 2) _ (N 2) hN2_disj (hN_adj 2)
              (Or.inl (Or.inr h0)) (hN_not_u 0 2 w h0),
            addStarSub_degree_other G T1 (u 1) _ (N 1) hN1_disj (hN_adj 1)
              (Or.inr h0) (hN_not_u 0 1 w h0),
            addStarSub_degree_new G T0 (u 0) _ (N 0) hN0_disj (hN_adj 0) h0]
      · refine ⟨Or.inl (Or.inr h1), ?_⟩
        rw [addStarSub_degree_other G T2 (u 2) _ (N 2) hN2_disj (hN_adj 2)
              (Or.inr h1) (hN_not_u 1 2 w h1),
            addStarSub_degree_new G T1 (u 1) _ (N 1) hN1_disj (hN_adj 1) h1]
    · exact ⟨Or.inr h2, addStarSub_degree_new G T2 (u 2) _ (N 2) hN2_disj (hN_adj 2) h2⟩
  have hd01 : Disjoint (N 0) (N 1) :=
    Disjoint.mono (hN_sub 0) (hN_sub 1) (cutFiber_disjoint ({v0} : Finset V) f (by decide : (0 : Fin 3) ≠ 1))
  have hd012 : Disjoint (N 0 ∪ N 1) (N 2) :=
    Finset.disjoint_union_left.mpr
      ⟨Disjoint.mono (hN_sub 0) (hN_sub 2) (cutFiber_disjoint ({v0} : Finset V) f (by decide : (0 : Fin 3) ≠ 2)),
       Disjoint.mono (hN_sub 1) (hN_sub 2) (cutFiber_disjoint ({v0} : Finset V) f (by decide : (1 : Fin 3) ≠ 2))⟩
  have hcard_L : 2 * s ≤ (leafFinset T3).card := by
    have h1 := Finset.card_le_card hsub_L
    rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01] at h1
    have := hN_card 0; have := hN_card 1; have := hN_card 2
    omega
  exact (show (2 * s : ℝ) ≤ ((leafFinset T3).card : ℝ) by exact_mod_cast hcard_L).trans
    (ls_ge_leaves_of_subtree G hG T3 hT3)

end WOWII190
