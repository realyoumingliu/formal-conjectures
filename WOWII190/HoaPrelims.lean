import WOWII190.ToughMaster

namespace WOWII190

open SimpleGraph Finset Classical

variable {W : Type*} [Fintype W] [DecidableEq W]

/-! ## Hoa (1998) Cycle-Splice & 2-Interval Preliminaries (`HoaPrelims.lean`, 0 sorry)
Provides:
1. `apex_mem_max_cycle`: `none ∈ C.verts` for every longest cycle of `JoinK1 G`.
2. `nextIdx_prevIdx`, `prevIdx_nextIdx`, `nextIdx_injective`, `prevIdx_injective`.
3. `CycleVec.swapAt`, `CycleVec.swapAt_verts`, `CycleVec.not_mem_swapAt_verts`.
4. `three_mul_degC_le_len_add_twoIntervals`: `3 * deg_C(u) ≤ ℓ + |A|`.
5. `CycleVec.ofList`: Build a `CycleVec H L.length` from a nodup adjacent-chained list `L`
   with `3 ≤ L.length` and wrap-around edge `H.Adj L.getLast L.head`.
6. `cycDist`, `arcFwd`, `arcRev`: Forward/backward cycle arcs with exact length, head,
   getLast, adjacency chain, membership, cyclic triangle identity, and disjointness!
-/

/-- **L0 (`v* ∈ V(C)` for any longest cycle of `JoinK1 G`)**. -/
theorem apex_mem_max_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {ℓ : ℕ}
    (C : CycleVec (JoinK1 G) ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec (JoinK1 G) ℓ')) :
    (none : Option V) ∈ C.verts := by
  by_contra hnot
  have hnot_range : (none : Option V) ∉ Set.range C.f := by
    intro ⟨i, hi⟩
    exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
  let g : Fin (ℓ + 1) → Option V := fun i =>
    if h : i.1 = 0 then none else C.f ⟨i.1 - 1, by omega⟩
  have hg_inj : Function.Injective g := by
    intro i j hij
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · exact Fin.ext (by omega)
    · exfalso; dsimp only [g] at hij; rw [dif_pos hi, dif_neg hj] at hij
      exact hnot_range ⟨⟨j.1 - 1, by omega⟩, hij.symm⟩
    · exfalso; dsimp only [g] at hij; rw [dif_neg hi, dif_pos hj] at hij
      exact hnot_range ⟨⟨i.1 - 1, by omega⟩, hij⟩
    · dsimp only [g] at hij; rw [dif_neg hi, dif_neg hj] at hij
      have hidx := C.inj hij
      have hval : i.1 - 1 = j.1 - 1 := congrArg Fin.val hidx
      exact Fin.ext (by omega)
  have hC_ne_none : ∀ k : Fin ℓ, C.f k ≠ none := fun k hk => hnot_range ⟨k, hk⟩
  have hadj_none : ∀ w : Option V, w ≠ none → (JoinK1 G).Adj none w := by
    intro w hw; cases w with
    | none => exact absurd rfl hw
    | some a => simp [JoinK1]
  have hg_adj : ∀ i : Fin (ℓ + 1),
      (JoinK1 G).Adj (g i) (g ⟨(i.1 + 1) % (ℓ + 1), Nat.mod_lt _ (by omega)⟩) := by
    intro i
    by_cases hi0 : i.1 = 0
    · have h1 : (i.1 + 1) % (ℓ + 1) = 1 := by rw [hi0]; exact Nat.mod_eq_of_lt (by have := C.hm; omega)
      dsimp only [g]; rw [dif_pos hi0, dif_neg (by omega)]
      exact hadj_none _ (hC_ne_none _)
    · by_cases hilast : i.1 = ℓ
      · have h0 : (i.1 + 1) % (ℓ + 1) = 0 := by rw [hilast, Nat.mod_self]
        dsimp only [g]; rw [dif_neg hi0, dif_pos h0]
        exact (hadj_none _ (hC_ne_none _)).symm
      · have hnext : (i.1 + 1) % (ℓ + 1) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        dsimp only [g]; rw [dif_neg hi0, dif_neg (by omega)]
        have hstep := C.adj ⟨i.1 - 1, by omega⟩
        have hidx_eq : (⟨((i.1 - 1) + 1) % ℓ, Nat.mod_lt _ (by have := C.hm; omega)⟩ : Fin ℓ) =
            ⟨(i.1 + 1) % (ℓ + 1) - 1, by omega⟩ := by
          apply Fin.ext; dsimp only; rw [hnext]
          have : i.1 - 1 + 1 = i.1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]; omega
        rw [← hidx_eq]; exact hstep
  exact (hmax (ℓ + 1) (by omega)).false
    { hm := by have := C.hm; omega, f := g, inj := hg_inj, adj := hg_adj }

lemma nextIdx_prevIdx {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (i : Fin ℓ) : nextIdx (prevIdx i) = i := by
  apply Fin.ext; dsimp only [nextIdx, prevIdx]
  by_cases hi : i.1 = 0
  · rw [hi, zero_add, Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ),
        show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self]
  · rw [show i.1 + (ℓ - 1) = (i.1 - 1) + ℓ by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : i.1 - 1 < ℓ),
        show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]

lemma prevIdx_nextIdx {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (i : Fin ℓ) : prevIdx (nextIdx i) = i := by
  apply Fin.ext; dsimp only [nextIdx, prevIdx]
  by_cases hi : i.1 + 1 < ℓ
  · rw [Nat.mod_eq_of_lt hi, show i.1 + 1 + (ℓ - 1) = i.1 + ℓ by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  · rw [show i.1 + 1 = ℓ by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ)]
    omega

lemma nextIdx_injective {ℓ : ℕ} (hℓ : 3 ≤ ℓ) : Function.Injective (nextIdx : Fin ℓ → Fin ℓ) :=
  fun a b hab => by rw [← prevIdx_nextIdx hℓ a, ← prevIdx_nextIdx hℓ b, hab]

lemma prevIdx_injective {ℓ : ℕ} (hℓ : 3 ≤ ℓ) : Function.Injective (prevIdx : Fin ℓ → Fin ℓ) :=
  fun a b hab => by rw [← nextIdx_prevIdx hℓ a, ← nextIdx_prevIdx hℓ b, hab]

/-- **Cycle swap at a 2-interval inner vertex**. -/
def CycleVec.swapAt {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) (u : W) (hu : u ∉ C.verts) (i : Fin ℓ)
    (hprev : H.Adj (C.f (prevIdx i)) u)
    (hnext : H.Adj u (C.f (nextIdx i))) : CycleVec H ℓ where
  hm := C.hm
  f := fun k => if k = i then u else C.f k
  inj := by
    intro a b hab
    dsimp only at hab
    by_cases ha : a = i <;> by_cases hb : b = i
    · exact ha.trans hb.symm
    · exfalso; rw [if_pos ha, if_neg hb] at hab
      exact hu (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hab.symm⟩)
    · exfalso; rw [if_neg ha, if_pos hb] at hab
      exact hu (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, hab⟩)
    · rw [if_neg ha, if_neg hb] at hab; exact C.inj hab
  adj := by
    intro k
    let k' : Fin ℓ := ⟨(k.1 + 1) % ℓ, Nat.mod_lt _ (by have := C.hm; omega)⟩
    have hk'_eq : k' = nextIdx k := rfl
    have hk_ne : k ≠ k' := by
      intro heq
      have hval : k.1 = (k.1 + 1) % ℓ := congrArg Fin.val heq
      have hℓ := C.hm
      by_cases hlast : k.1 + 1 < ℓ
      · rw [Nat.mod_eq_of_lt hlast] at hval; omega
      · rw [show k.1 + 1 = ℓ by omega, Nat.mod_self] at hval; omega
    by_cases hk : k = i
    · have hk'_ne : k' ≠ i := fun h => hk_ne (hk.trans h.symm)
      change H.Adj (if k = i then u else C.f k) (if k' = i then u else C.f k')
      rw [if_pos hk, if_neg hk'_ne, hk'_eq, hk]
      exact hnext
    · by_cases hk' : k' = i
      · change H.Adj (if k = i then u else C.f k) (if k' = i then u else C.f k')
        rw [if_neg hk, if_pos hk']
        have hEq : k = prevIdx i := by rw [← hk', hk'_eq, prevIdx_nextIdx C.hm k]
        rw [hEq]; exact hprev
      · change H.Adj (if k = i then u else C.f k) (if k' = i then u else C.f k')
        rw [if_neg hk, if_neg hk']
        exact C.adj k

omit [Fintype W] in
lemma CycleVec.swapAt_verts {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) (u : W) (hu : u ∉ C.verts) (i : Fin ℓ)
    (hprev : H.Adj (C.f (prevIdx i)) u)
    (hnext : H.Adj u (C.f (nextIdx i))) :
    (C.swapAt u hu i hprev hnext).verts = insert u (C.verts.erase (C.f i)) := by
  ext w
  simp only [CycleVec.verts, CycleVec.swapAt, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨k, hk⟩
    by_cases hki : k = i
    · rw [if_pos hki] at hk; exact Or.inl hk.symm
    · rw [if_neg hki] at hk
      exact Or.inr ⟨fun h => hki (C.inj (hk.trans h)), k, hk⟩
  · rintro (rfl | ⟨hne, k, rfl⟩)
    · exact ⟨i, if_pos rfl⟩
    · exact ⟨k, if_neg (fun h => hne (congrArg C.f h))⟩

omit [Fintype W] in
lemma CycleVec.not_mem_swapAt_verts {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) (u : W) (hu : u ∉ C.verts) (i : Fin ℓ)
    (hprev : H.Adj (C.f (prevIdx i)) u)
    (hnext : H.Adj u (C.f (nextIdx i))) :
    C.f i ∉ (C.swapAt u hu i hprev hnext).verts := by
  rw [C.swapAt_verts]
  simp only [Finset.mem_insert, Finset.mem_erase, ne_eq, not_true_eq_false, false_and, or_false]
  intro h; exact hu (h ▸ C.mem_verts.mpr ⟨i, rfl⟩)

omit [Fintype W] in
/-- **Interval count lower bound (`3 * deg_C(u) ≤ ℓ + |A|`)**. -/
theorem three_mul_degC_le_len_add_twoIntervals {H : SimpleGraph W} [DecidableRel H.Adj]
    {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    (u : W) (hu : u ∉ C.verts) :
    3 * (Finset.univ.filter (fun i : Fin ℓ => H.Adj u (C.f i))).card ≤
      ℓ + (Finset.univ.filter (fun i : Fin ℓ =>
        H.Adj u (C.f (prevIdx i)) ∧ H.Adj u (C.f (nextIdx i)))).card := by
  let S : Finset (Fin ℓ) := Finset.univ.filter (fun i : Fin ℓ => H.Adj u (C.f i))
  let S1 : Finset (Fin ℓ) := S.image nextIdx
  let S2 : Finset (Fin ℓ) := S.image prevIdx
  let A_idx : Finset (Fin ℓ) := Finset.univ.filter (fun i : Fin ℓ =>
    H.Adj u (C.f (prevIdx i)) ∧ H.Adj u (C.f (nextIdx i)))
  have hS1_card : S1.card = S.card := Finset.card_image_of_injective S (nextIdx_injective C.hm)
  have hS2_card : S2.card = S.card := Finset.card_image_of_injective S (prevIdx_injective C.hm)
  have hdisj_S_S1 : Disjoint S S1 := Finset.disjoint_left.mpr fun i hiS hiS1 => by
    obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hiS1
    exact max_cycle_no_consec_nbr C hmax hu j (Finset.mem_filter.mp hjS).2 (Finset.mem_filter.mp hiS).2
  have hdisj_S_S2 : Disjoint S S2 := Finset.disjoint_left.mpr fun i hiS hiS2 => by
    obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hiS2
    have hstep := max_cycle_no_consec_nbr C hmax hu (prevIdx j) (Finset.mem_filter.mp hiS).2
    rw [nextIdx_prevIdx C.hm j] at hstep
    exact hstep (Finset.mem_filter.mp hjS).2
  have hinter_eq : S1 ∩ S2 = A_idx := by
    ext i
    simp only [S1, S2, S, A_idx, Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, ⟨k, hk, hkeq⟩⟩
      rw [prevIdx_nextIdx C.hm j]
      refine ⟨hj, ?_⟩
      have hk' : nextIdx (nextIdx j) = k := by rw [← hkeq, nextIdx_prevIdx C.hm k]
      rw [hk']; exact hk
    · rintro ⟨hp, hn⟩
      exact ⟨⟨prevIdx i, hp, nextIdx_prevIdx C.hm i⟩, ⟨nextIdx i, hn, prevIdx_nextIdx C.hm i⟩⟩
  have hcard_union : (S ∪ (S1 ∪ S2)).card ≤ ℓ := by
    calc (S ∪ (S1 ∪ S2)).card ≤ (Finset.univ : Finset (Fin ℓ)).card := Finset.card_le_univ _
      _ = ℓ := Fintype.card_fin ℓ
  have h1 : (S ∪ (S1 ∪ S2)).card = S.card + (S1 ∪ S2).card :=
    Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_S_S1, hdisj_S_S2⟩)
  have h2 : (S1 ∪ S2).card + A_idx.card = S.card + S.card := by
    rw [← hinter_eq, Finset.card_union_add_card_inter, hS1_card, hS2_card]
  change 3 * S.card ≤ ℓ + A_idx.card
  omega

/-! ### Reusable Cycle-Splice Toolkit (`CycleVec.ofList` + `arcFwd` / `arcRev`) -/

omit [Fintype W] [DecidableEq W] in
/-- Construct a `CycleVec H L.length` from any nodup adjacent-chained list `L` of length `≥ 3`
whose last element is adjacent to its first element. -/
def CycleVec.ofList {H : SimpleGraph W} (L : List W)
    (hlen : 3 ≤ L.length)
    (hnodup : L.Nodup)
    (hchain : L.IsChain H.Adj)
    (hwrap : H.Adj (L.getLast (by intro h; simp [h] at hlen)) (L.head (by intro h; simp [h] at hlen))) :
    CycleVec H L.length where
  hm := hlen
  f := fun i => L[i.1]
  inj := fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij)
  adj := fun i => by
    by_cases hlast : i.1 + 1 < L.length
    · have hmod : (i.1 + 1) % L.length = i.1 + 1 := Nat.mod_eq_of_lt hlast
      simp only [hmod]
      exact List.isChain_iff_getElem.mp hchain i.1 hlast
    · have hi : i.1 = L.length - 1 := by omega
      have hmod : (i.1 + 1) % L.length = 0 := by
        rw [show i.1 + 1 = L.length by omega, Nat.mod_self]
      simp only [hmod]
      have h1 : L[i.1] = L.getLast (by intro h; simp [h] at hlen) := by
        rw [List.getLast_eq_getElem]; congr 1
      have h2 : L[0]'(by omega) = L.head (by intro h; simp [h] at hlen) :=
        (List.head_eq_getElem _).symm
      rw [h1, h2]; exact hwrap

/-- Forward cyclic distance from `a` to `b` on `Fin ℓ`: `0 ≤ cycDist a b < ℓ`. -/
def cycDist {ℓ : ℕ} (a b : Fin ℓ) : ℕ := (b.1 + ℓ - a.1) % ℓ

lemma cycDist_lt {ℓ : ℕ} (hℓ : 0 < ℓ) (a b : Fin ℓ) : cycDist a b < ℓ :=
  Nat.mod_lt _ hℓ

lemma cycDist_self {ℓ : ℕ} (a : Fin ℓ) : cycDist a a = 0 := by
  dsimp only [cycDist]
  rw [show a.1 + ℓ - a.1 = ℓ by omega, Nat.mod_self]

lemma cycDist_eq_zero_iff {ℓ : ℕ} (a b : Fin ℓ) : cycDist a b = 0 ↔ a = b := by
  constructor
  · intro h
    dsimp only [cycDist] at h
    by_cases hab : a.1 ≤ b.1
    · rw [show b.1 + ℓ - a.1 = (b.1 - a.1) + ℓ by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : b.1 - a.1 < ℓ)] at h
      exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt (by omega : b.1 + ℓ - a.1 < ℓ)] at h
      omega
  · rintro rfl; exact cycDist_self a

lemma add_cycDist_mod {ℓ : ℕ} (a b : Fin ℓ) : (a.1 + cycDist a b) % ℓ = b.1 := by
  dsimp only [cycDist]
  by_cases hab : a.1 ≤ b.1
  · rw [show b.1 + ℓ - a.1 = (b.1 - a.1) + ℓ by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : b.1 - a.1 < ℓ),
        show a.1 + (b.1 - a.1) = b.1 by omega, Nat.mod_eq_of_lt b.2]
  · rw [Nat.mod_eq_of_lt (by omega : b.1 + ℓ - a.1 < ℓ),
        show a.1 + (b.1 + ℓ - a.1) = b.1 + ℓ by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt b.2]

lemma cycDist_add_symm {ℓ : ℕ} (a b : Fin ℓ) (hab : a ≠ b) :
    cycDist a b + cycDist b a = ℓ := by
  have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  dsimp only [cycDist]
  by_cases hlt : a.1 < b.1
  · rw [show b.1 + ℓ - a.1 = (b.1 - a.1) + ℓ by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : b.1 - a.1 < ℓ),
        Nat.mod_eq_of_lt (by omega : a.1 + ℓ - b.1 < ℓ)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : b.1 + ℓ - a.1 < ℓ),
        show a.1 + ℓ - b.1 = (a.1 - b.1) + ℓ by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : a.1 - b.1 < ℓ)]
    omega

lemma cycDist_add_of_le {ℓ : ℕ} (a x b : Fin ℓ) (h : cycDist a x ≤ cycDist a b) :
    cycDist a x + cycDist x b = cycDist a b := by
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero (by intro h0; exact Fin.elim0 (h0 ▸ a))
  have hlt1 : cycDist a b < ℓ := cycDist_lt hℓ a b
  have hlt2 : cycDist x b < ℓ := cycDist_lt hℓ x b
  have hmod1 : (a.1 + cycDist a x) % ℓ = x.1 := add_cycDist_mod a x
  have hmod2 : (x.1 + cycDist x b) % ℓ = b.1 := add_cycDist_mod x b
  have hmod3 : (a.1 + cycDist a b) % ℓ = b.1 := add_cycDist_mod a b
  have hmod_sum : (a.1 + (cycDist a x + cycDist x b)) % ℓ = (a.1 + cycDist a b) % ℓ := by
    rw [← add_assoc, Nat.add_mod, hmod1, Nat.mod_eq_of_lt hlt2, hmod2, hmod3]
  have hdiff_mod : (cycDist a x + cycDist x b) % ℓ = cycDist a b := by
    have h1 : (cycDist a x + cycDist x b) % ℓ = ((a.1 + (cycDist a x + cycDist x b)) + (ℓ - a.1)) % ℓ := by
      rw [show a.1 + (cycDist a x + cycDist x b) + (ℓ - a.1) = (cycDist a x + cycDist x b) + ℓ by omega,
          Nat.add_mod_right]
    have h2 : cycDist a b = ((a.1 + cycDist a b) + (ℓ - a.1)) % ℓ := by
      rw [show a.1 + cycDist a b + (ℓ - a.1) = cycDist a b + ℓ by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
    rw [h1, h2, Nat.add_mod, hmod_sum, ← Nat.add_mod]
  by_cases hsum : cycDist a x + cycDist x b < ℓ
  · rw [Nat.mod_eq_of_lt hsum] at hdiff_mod; exact hdiff_mod
  · rw [show cycDist a x + cycDist x b = (cycDist a x + cycDist x b - ℓ) + ℓ by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : cycDist a x + cycDist x b - ℓ < ℓ)] at hdiff_mod
    omega

/-- Shift an index `a : Fin ℓ` forward by `k` steps along `C`. -/
def shiftFwd {ℓ : ℕ} (hℓ : 0 < ℓ) (a : Fin ℓ) (k : ℕ) : Fin ℓ :=
  ⟨(a.1 + k) % ℓ, Nat.mod_lt _ hℓ⟩

lemma cycDist_shiftFwd {ℓ : ℕ} (hℓ : 0 < ℓ) (a : Fin ℓ) {k : ℕ} (hk : k < ℓ) :
    cycDist a (shiftFwd hℓ a k) = k := by
  dsimp only [cycDist, shiftFwd]
  by_cases h1 : a.1 + k < ℓ
  · rw [Nat.mod_eq_of_lt h1, show a.1 + k + ℓ - a.1 = k + ℓ by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · rw [show a.1 + k = (a.1 + k - ℓ) + ℓ by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : a.1 + k - ℓ < ℓ),
        show a.1 + k - ℓ + ℓ - a.1 = k by omega, Nat.mod_eq_of_lt hk]

/-- Forward arc on `C` from `a` to `b` (inclusive of both endpoints), length `cycDist a b + 1`. -/
def arcFwd {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) (a b : Fin ℓ) : List W :=
  (List.range (cycDist a b + 1)).map (fun k => C.f (shiftFwd (by have := C.hm; omega) a k))

/-- Backward arc on `C` from `a` to `b` (inclusive of both endpoints), length `cycDist b a + 1`. -/
def arcRev {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) (a b : Fin ℓ) : List W :=
  (arcFwd C b a).reverse

omit [Fintype W] [DecidableEq W] in
lemma arcFwd_length {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) (a b : Fin ℓ) :
    (arcFwd C a b).length = cycDist a b + 1 := by
  simp [arcFwd]

omit [Fintype W] [DecidableEq W] in
lemma arcRev_length {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) (a b : Fin ℓ) :
    (arcRev C a b).length = cycDist b a + 1 := by
  simp [arcRev, arcFwd]

omit [Fintype W] [DecidableEq W] in
lemma arcFwd_head {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) (a b : Fin ℓ) :
    (arcFwd C a b).head (by intro h; have := congrArg List.length h; simp [arcFwd_length] at this) = C.f a := by
  rw [List.head_eq_getElem]
  simp only [arcFwd, List.getElem_map, List.getElem_range]
  congr 1; apply Fin.ext; dsimp only [shiftFwd]; simp [Nat.mod_eq_of_lt a.2]

omit [Fintype W] [DecidableEq W] in
lemma arcFwd_getLast {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) (a b : Fin ℓ) :
    (arcFwd C a b).getLast (by intro h; have := congrArg List.length h; simp [arcFwd_length] at this) = C.f b := by
  rw [List.getLast_eq_getElem]
  simp only [arcFwd, List.length_map, List.length_range, Nat.add_sub_cancel, List.getElem_map, List.getElem_range]
  congr 1; apply Fin.ext; dsimp only [shiftFwd]; exact add_cycDist_mod a b

omit [Fintype W] [DecidableEq W] in
lemma arcRev_head {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) (a b : Fin ℓ) :
    (arcRev C a b).head (by intro h; have := congrArg List.length h; simp [arcRev_length] at this) = C.f a := by
  dsimp only [arcRev]; rw [List.head_reverse]; exact arcFwd_getLast C b a

omit [Fintype W] [DecidableEq W] in
lemma arcRev_getLast {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) (a b : Fin ℓ) :
    (arcRev C a b).getLast (by intro h; have := congrArg List.length h; simp [arcRev_length] at this) = C.f b := by
  dsimp only [arcRev]; rw [List.getLast_reverse]; exact arcFwd_head C b a

omit [Fintype W] [DecidableEq W] in
lemma mem_arcFwd_iff {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) (a b : Fin ℓ) (w : W) :
    w ∈ arcFwd C a b ↔ ∃ i : Fin ℓ, C.f i = w ∧ cycDist a i ≤ cycDist a b := by
  have hℓ : 0 < ℓ := by have := C.hm; omega
  constructor
  · intro hw
    simp only [arcFwd, List.mem_map, List.mem_range] at hw
    obtain ⟨k, hk, rfl⟩ := hw
    have hk_lt : k < ℓ := lt_of_le_of_lt (Nat.lt_succ_iff.mp hk) (cycDist_lt hℓ a b)
    exact ⟨shiftFwd hℓ a k, rfl, by rw [cycDist_shiftFwd hℓ a hk_lt]; omega⟩
  · rintro ⟨i, rfl, hle⟩
    simp only [arcFwd, List.mem_map, List.mem_range]
    refine ⟨cycDist a i, by omega, ?_⟩
    congr 1; apply Fin.ext; dsimp only [shiftFwd]; exact add_cycDist_mod a i

omit [Fintype W] [DecidableEq W] in
lemma mem_arcRev_iff {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) (a b : Fin ℓ) (w : W) :
    w ∈ arcRev C a b ↔ ∃ i : Fin ℓ, C.f i = w ∧ cycDist b i ≤ cycDist b a := by
  dsimp only [arcRev]; rw [List.mem_reverse]; exact mem_arcFwd_iff C b a w

omit [Fintype W] [DecidableEq W] in
/-- Disjointness of two cyclic arcs in cyclic order `a ≤ b < c ≤ d` (measured from `a`). -/
lemma disjoint_arcFwd_of_cyclic_order {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    {a b c d : Fin ℓ}
    (hbc : cycDist a b < cycDist a c)
    (hcd : cycDist a c ≤ cycDist a d) :
    List.Disjoint (arcFwd C a b) (arcFwd C c d) := by
  intro w hw1 hw2
  rw [mem_arcFwd_iff] at hw1 hw2
  obtain ⟨i, rfl, hi1⟩ := hw1
  obtain ⟨j, hjeq, hj2⟩ := hw2
  have hij : i = j := C.inj hjeq.symm
  subst hij
  have hℓ : 0 < ℓ := by have := C.hm; omega
  have hcd_eq := cycDist_add_of_le a c d hcd
  have hci_lt : cycDist c i < ℓ := cycDist_lt hℓ c i
  have hsum : cycDist a c + cycDist c i ≤ cycDist a d := by omega
  have hlt_d : cycDist a d < ℓ := cycDist_lt hℓ a d
  have hmod_i : (a.1 + (cycDist a c + cycDist c i)) % ℓ = i.1 := by
    rw [← add_assoc, Nat.add_mod, add_cycDist_mod a c, Nat.mod_eq_of_lt hci_lt, add_cycDist_mod c i]
  have hshift : shiftFwd hℓ a (cycDist a c + cycDist c i) = i := Fin.ext hmod_i
  have hdist_eq : cycDist a i = cycDist a c + cycDist c i := by
    calc cycDist a i = cycDist a (shiftFwd hℓ a (cycDist a c + cycDist c i)) := by rw [hshift]
      _ = cycDist a c + cycDist c i := cycDist_shiftFwd hℓ a (by omega)
  omega

omit [Fintype W] [DecidableEq W] in
lemma arcFwd_nodup {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) (a b : Fin ℓ) :
    (arcFwd C a b).Nodup := by
  dsimp only [arcFwd]
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro k₁ hk₁ k₂ hk₂ heq
  rw [List.mem_range] at hk₁ hk₂
  have hfin := C.inj heq
  have hmod : (a.1 + k₁) % ℓ = (a.1 + k₂) % ℓ := congrArg Fin.val hfin
  have hℓ := C.hm
  have hlt : cycDist a b < ℓ := cycDist_lt (by omega) a b
  have hk1_lt : k₁ < ℓ := by omega
  have hk2_lt : k₂ < ℓ := by omega
  by_cases h1 : a.1 + k₁ < ℓ <;> by_cases h2 : a.1 + k₂ < ℓ
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
  · rw [Nat.mod_eq_of_lt h1, show a.1 + k₂ = (a.1 + k₂ - ℓ) + ℓ by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod; omega
  · rw [Nat.mod_eq_of_lt h2, show a.1 + k₁ = (a.1 + k₁ - ℓ) + ℓ by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod; omega
  · rw [show a.1 + k₁ = (a.1 + k₁ - ℓ) + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
        show a.1 + k₂ = (a.1 + k₂ - ℓ) + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod
    omega

omit [Fintype W] [DecidableEq W] in
lemma arcRev_nodup {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) (a b : Fin ℓ) :
    (arcRev C a b).Nodup := List.nodup_reverse.mpr (arcFwd_nodup C b a)

omit [Fintype W] [DecidableEq W] in
lemma arcFwd_isChain {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) (a b : Fin ℓ) :
    (arcFwd C a b).IsChain H.Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [arcFwd, List.length_map, List.length_range] at hi ⊢
  simp only [List.getElem_map, List.getElem_range]
  have hstep := C.adj (shiftFwd (by have := C.hm; omega) a i)
  have hEq : (⟨((shiftFwd (by have := C.hm; omega) a i).1 + 1) % ℓ, Nat.mod_lt _ (by have := C.hm; omega)⟩ : Fin ℓ) =
      shiftFwd (by have := C.hm; omega) a (i + 1) := by
    apply Fin.ext; dsimp only [shiftFwd]
    rw [Nat.mod_add_mod, add_assoc]
  rw [← hEq]; exact hstep

omit [Fintype W] [DecidableEq W] in
lemma arcRev_isChain {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) (a b : Fin ℓ) :
    (arcRev C a b).IsChain H.Adj := by
  dsimp only [arcRev]
  rw [List.isChain_reverse]
  have hsym : (fun x y => H.Adj y x) = H.Adj := by funext x y; exact propext (H.adj_comm y x)
  rw [hsym]
  exact arcFwd_isChain C b a

omit [Fintype W] [DecidableEq W] in
/-- Joining two adjacent-chained lists when the last element of `L₁` is adjacent to the head of `L₂`. -/
lemma isChain_append_of_adj {H : SimpleGraph W} {L₁ L₂ : List W}
    (h1 : L₁.IsChain H.Adj) (h2 : L₂.IsChain H.Adj)
    (hne1 : L₁ ≠ []) (hne2 : L₂ ≠ [])
    (hlink : H.Adj (L₁.getLast hne1) (L₂.head hne2)) :
    (L₁ ++ L₂).IsChain H.Adj := by
  rw [List.isChain_append]
  refine ⟨h1, h2, fun x hx y hy => ?_⟩
  rw [List.getLast?_eq_some_getLast hne1, Option.mem_some_iff] at hx
  rw [List.head?_eq_some_head hne2, Option.mem_some_iff] at hy
  rw [← hx, ← hy]; exact hlink

end WOWII190
