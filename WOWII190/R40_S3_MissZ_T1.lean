import Mathlib
import WOWII190.R40_S3_MissZ_T2b
import WOWII190.R40_S3_MissZ_Close
import WOWII190.CaseS2
import WOWII190.DelZ_OneTough_K1

/-!
# `R40_S3_MissZ_T1.lean` -- miss-Z `n = 9`, six-component case and socket assembly

0 sorry, no custom axioms, no `native_decide`.
-/

noncomputable section

namespace WOWII190.S3MissZT1

set_option maxHeartbeats 1000000

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Part 1: finite bitmask evaluators -/

def allMask : Nat -> (Nat -> Bool) -> Bool
  | 0, p => p 0
  | n, p =>
    let rec go : Nat -> Nat -> Bool
      | 0, b => p b
      | k + 1, b => go k b && go k (b + (1 <<< k))
    go n 0

lemma allMask_go_true (p : Nat -> Bool) :
    forall k b : Nat, allMask.go p k b = true -> forall m, b <= m -> m < b + 2 ^ k -> p m = true
  | 0, b, h, m, h1, h2 => by
    have hm : m = b := by omega
    subst hm; exact h
  | k + 1, b, h, m, h1, h2 => by
    simp only [allMask.go, Bool.and_eq_true] at h
    have hpow : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
    have hpow1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    by_cases hm : m < b + 2 ^ k
    · exact allMask_go_true p k b h.1 m h1 hm
    · rw [hpow] at h
      exact allMask_go_true p k (b + 2 ^ k) h.2 m (by omega) (by omega)

lemma allMask_true {n : Nat} {p : Nat -> Bool}
    (h : allMask n p = true) {m : Nat} (hm : m < 2 ^ n) : p m = true := by
  cases n with
  | zero =>
    have hm0 : m = 0 := by simpa using hm
    subst hm0; exact h
  | succ k =>
    exact allMask_go_true p (k + 1) 0 h m (Nat.zero_le m) (by simpa using hm)

def hasBit (m i : Nat) : Bool := (m &&& (1 <<< i)) != 0

lemma one_shiftLeft_eq_two_pow (i : Nat) : 1 <<< i = 2 ^ i := by
  rw [Nat.shiftLeft_eq, one_mul]

lemma hasBit_eq_testBit (m i : Nat) : hasBit m i = m.testBit i := by
  simp only [hasBit]
  rw [one_shiftLeft_eq_two_pow]
  by_cases h : m.testBit i = true
  · have hne : (m &&& 2 ^ i) ≠ 0 := by
      intro hz
      have htb := congrArg (fun x => x.testBit i) hz
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit] at htb
      simp [h] at htb
    simp [hne, h]
  · have hf : m.testBit i = false := Bool.eq_false_iff.mpr h
    have hz : m &&& 2 ^ i = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hij : i = j
      · subst hij; simp [hf]
      · simp [hij]
    simp [hz, hf]

def maskOf : Nat -> (Nat -> Bool) -> Nat
  | 0, _ => 0
  | k + 1, p => maskOf k p ||| (if p k then 1 <<< k else 0)

lemma maskOf_lt : forall (k : Nat) (p : Nat -> Bool), maskOf k p < 2 ^ k
  | 0, _ => by simp [maskOf]
  | k + 1, p => by
    dsimp only [maskOf]
    have ih := maskOf_lt k p
    split_ifs
    · exact Nat.or_lt_two_pow (lt_trans ih (Nat.pow_lt_pow_right (by omega) (by omega)))
        (by rw [one_shiftLeft_eq_two_pow]; exact Nat.pow_lt_pow_right (by omega) (by omega))
    · simp only [Nat.or_zero]; exact lt_trans ih (Nat.pow_lt_pow_right (by omega) (by omega))

private lemma testBit_maskOf : forall (k : Nat) (p : Nat -> Bool) (j : Nat),
    (maskOf k p).testBit j = if j < k then p j else false
  | 0, _, j => by simp [maskOf]
  | k + 1, p, j => by
    dsimp only [maskOf]
    rw [Nat.testBit_or, testBit_maskOf k p j, one_shiftLeft_eq_two_pow]
    by_cases hjk : j < k
    · have hne : k ≠ j := by omega
      have h1 : (if p k = true then 2 ^ k else 0).testBit j = false := by
        split_ifs
        · rw [Nat.testBit_two_pow]; simp [hne]
        · simp
      rw [h1, Bool.or_false, if_pos hjk, if_pos (by omega : j < k + 1)]
    · by_cases hje : j = k
      · subst hje
        rw [if_neg (Nat.lt_irrefl _), Bool.false_or, if_pos (Nat.lt_succ_self _)]
        split_ifs with hp
        · rw [Nat.testBit_two_pow]; simp [hp]
        · simp [Bool.eq_false_iff.mpr hp]
      · have hgt : ¬ j < k + 1 := by omega
        have hne : k ≠ j := by omega
        have h1 : (if p k = true then 2 ^ k else 0).testBit j = false := by
          split_ifs
          · rw [Nat.testBit_two_pow]; simp [hne]
          · simp
        rw [if_neg hjk, h1, Bool.false_or, if_neg hgt]

lemma hasBit_maskOf {k : Nat} {p : Nat -> Bool} {j : Nat} (hj : j < k) :
    hasBit (maskOf k p) j = p j := by
  rw [hasBit_eq_testBit, testBit_maskOf, if_pos hj]

/-! ## Part 2: path search on bitmask adjacency -/

def findPathF (nb : Nat -> Nat) : Nat -> Nat -> Nat -> Option (List Nat)
  | 0, rem, v =>
      if rem = 0 then some [v] else none
  | fuel + 1, rem, v =>
      if rem = 0 then some [v]
      else
        match List.find? (fun (w : Nat) =>
          w < 9 && ((nb v >>> w) &&& 1 = 1) && ((rem >>> w) &&& 1 = 1) &&
          (findPathF nb fuel (rem ^^^ (1 <<< w)) w).isSome) (List.range 9) with
        | some w =>
            match findPathF nb fuel (rem ^^^ (1 <<< w)) w with
            | some tail => some (v :: tail)
            | none => none
        | none => none

def findHam (nb : Nat -> Nat) (target : Nat) : Option (List Nat) :=
  match List.find? (fun (j : Nat) =>
    j < 9 && ((target >>> j) &&& 1 = 1) &&
    (findPathF nb 9 (target ^^^ (1 <<< j)) j).isSome) (List.range 9) with
  | some j => findPathF nb 9 (target ^^^ (1 <<< j)) j
  | none => none

def PathListOK (nb : Nat -> Nat) : List Nat -> Prop
  | [] => True
  | [_] => True
  | a :: b :: t => (((nb a >>> b) &&& 1 : Nat) = 1) ∧ PathListOK nb (b :: t)

lemma shift_and_one_eq (m w : Nat) :
    (((m >>> w) &&& 1 : Nat) = if hasBit m w then 1 else 0) := by
  rw [hasBit_eq_testBit]
  rw [show (1 : Nat) = 2 ^ (0 : Nat) by norm_num]
  rw [Nat.and_two_pow]
  have hsh : (m >>> w).testBit 0 = m.testBit w := by
    simpa using Nat.testBit_shiftRight (i := w) (j := 0) m
  rw [hsh]
  cases m.testBit w <;> simp

lemma shift_and_one_eq_one_iff (m w : Nat) :
    (((m >>> w) &&& 1 : Nat) = 1) ↔ hasBit m w = true := by
  rw [shift_and_one_eq]
  cases hasBit m w <;> simp

lemma shift_and_one_eq_zero_iff (m w : Nat) :
    (((m >>> w) &&& 1 : Nat) = 0) ↔ hasBit m w = false := by
  rw [shift_and_one_eq]
  cases hasBit m w <;> simp

lemma hasBit_xor_pow_self (m w : Nat) :
    hasBit (m ^^^ (1 <<< w)) w = !hasBit m w := by
  rw [hasBit_eq_testBit, hasBit_eq_testBit, Nat.testBit_xor, one_shiftLeft_eq_two_pow,
    Nat.testBit_two_pow]
  simp

lemma hasBit_xor_pow_ne {m w x : Nat} (hx : x ≠ w) :
    hasBit (m ^^^ (1 <<< w)) x = hasBit m x := by
  rw [hasBit_eq_testBit, hasBit_eq_testBit, Nat.testBit_xor, one_shiftLeft_eq_two_pow,
    Nat.testBit_two_pow]
  simp [Ne.symm hx]

lemma pathListOK_cons_tail {nb : Nat -> Nat} {v w : Nat} {tail : List Nat}
    (hv : ((nb v >>> w) &&& 1 : Nat) = 1)
    (ht : PathListOK nb (w :: tail)) : PathListOK nb (v :: w :: tail) :=
  ⟨hv, ht⟩

lemma list_head_tail_eq {v : Nat} {l : List Nat} (h : l.head? = some v) : ∃ t, l = v :: t := by
  cases l with
  | nil => simp at h
  | cons a t =>
      simp at h
      exact ⟨t, by rw [h]⟩

lemma findPathF_spec (nb : Nat -> Nat) :
    ∀ (fuel rem v : Nat) (l : List Nat),
      findPathF nb fuel rem v = some l ->
      v < 9 -> hasBit rem v = false ->
      l.head? = some v ∧ l.Nodup ∧ (∀ x ∈ l, x < 9) ∧
      (∀ x ∈ l.tail, hasBit rem x = true) ∧
      (∀ x, x < 9 -> hasBit rem x = true -> x ∈ l.tail) ∧
      PathListOK nb l := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem v l h hv hr
    by_cases hrem : rem = 0
    · simp only [findPathF, if_pos hrem, Option.some.injEq] at h
      subst h
      refine ⟨rfl, List.nodup_singleton v, ?_, ?_, ?_, trivial⟩
      · intro x hx; simp at hx; subst hx; exact hv
      · intro x hx; simp at hx
      · intro x hx hbit
        rw [hrem] at hbit
        simp [hasBit] at hbit
    · simp [findPathF, hrem] at h
  | succ fuel ih =>
    intro rem v l h hv hr
    by_cases hrem : rem = 0
    · simp only [findPathF, if_pos hrem, Option.some.injEq] at h
      subst h
      refine ⟨rfl, List.nodup_singleton v, ?_, ?_, ?_, trivial⟩
      · intro x hx; simp at hx; subst hx; exact hv
      · intro x hx; simp at hx
      · intro x hx hbit
        rw [hrem] at hbit
        simp [hasBit] at hbit
    · simp only [findPathF, if_neg hrem] at h
      set pp : Nat -> Bool := fun (w : Nat) =>
          w < 9 && ((nb v >>> w) &&& 1 = 1) && ((rem >>> w) &&& 1 = 1) &&
          (findPathF nb fuel (rem ^^^ (1 <<< w)) w).isSome with hpp
      cases hfind : List.find? pp (List.range 9) with
      | none =>
        simp [hfind] at h
      | some w =>
        simp only [hfind] at h
        have hcond : pp w = true := List.find?_some hfind
        simp only [hpp, Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨⟨⟨hwlt, hvw⟩, hrw⟩, hrecsome⟩ := hcond
        cases hrec : findPathF nb fuel (rem ^^^ (1 <<< w)) w with
        | none =>
          simp [hrec] at hrecsome
        | some tail =>
          simp only [hrec, Option.some.injEq] at h
          subst h
          have hrwbit : hasBit rem w = true := (shift_and_one_eq_one_iff rem w).mp hrw
          have hrmw0 : hasBit (rem ^^^ (1 <<< w)) w = false := by
            rw [hasBit_xor_pow_self, hrwbit]; rfl
          have hne_vw : v ≠ w := by
            intro hvw_eq
            subst hvw_eq
            rw [hr] at hrwbit
            simp at hrwbit
          have hrmv0 : hasBit (rem ^^^ (1 <<< w)) v = false := by
            rw [hasBit_xor_pow_ne hne_vw, hr]
          obtain ⟨hhead, hnd, hlt9, hbits, hcov, hpath⟩ :=
            ih (rem ^^^ (1 <<< w)) w tail hrec hwlt hrmw0
          obtain ⟨rest, hrest⟩ := list_head_tail_eq hhead
          subst hrest
          have hv_not_tail : v ∉ w :: rest := by
            intro hvmem
            rcases List.mem_cons.mp hvmem with hv_eq | hv_rest
            · exact hne_vw hv_eq
            · have hb := hbits v hv_rest
              rw [hrmv0] at hb
              simp at hb
          refine ⟨rfl, List.nodup_cons.mpr ⟨hv_not_tail, hnd⟩, ?_, ?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx2
            · exact hv
            · exact hlt9 x hx2
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx2
            · exact hrwbit
            · have hw_not_rest : w ∉ rest := (List.nodup_cons.mp hnd).1
              have hxne : x ≠ w := fun hxw => hw_not_rest (hxw ▸ hx2)
              rw [← hasBit_xor_pow_ne hxne]
              exact hbits x hx2
          · intro x hxlt hbit
            by_cases hxw : x = w
            · subst hxw
              simp
            · have hne_xw : x ≠ w := hxw
              have hbit' : hasBit (rem ^^^ (1 <<< w)) x = true := by
                rw [hasBit_xor_pow_ne hne_xw]; exact hbit
              have hmem := hcov x hxlt hbit'
              show x ∈ w :: rest
              exact List.mem_cons_of_mem w hmem
          · exact pathListOK_cons_tail hvw hpath

lemma findHam_spec (nb : Nat -> Nat) (target : Nat) (l : List Nat)
    (h : findHam nb target = some l) :
    ∃ j : Nat, j < 9 ∧ hasBit target j = true ∧
      l.head? = some j ∧ l.Nodup ∧ (∀ x ∈ l, x < 9) ∧
      PathListOK nb l ∧
      (∀ x, x < 9 -> hasBit target x = true -> x ∈ l) ∧
      (∀ x ∈ l, hasBit target x = true) := by
  unfold findHam at h
  set pp : Nat -> Bool := fun (j : Nat) =>
    j < 9 && ((target >>> j) &&& 1 = 1) &&
    (findPathF nb 9 (target ^^^ (1 <<< j)) j).isSome with hpp
  cases hfind : List.find? pp (List.range 9) with
  | none => simp [hfind] at h
  | some j =>
      simp only [hfind] at h
      have hcond : pp j = true := List.find?_some hfind
      simp only [hpp, Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨hjlt, hjt⟩, hrecsome⟩ := hcond
      have hjtb : hasBit target j = true := (shift_and_one_eq_one_iff target j).mp hjt
      have hremj0 : hasBit (target ^^^ (1 <<< j)) j = false := by
        rw [hasBit_xor_pow_self, hjtb]; rfl
      have hrec : findPathF nb 9 (target ^^^ (1 <<< j)) j = some l := h
      obtain ⟨hhead, hnd, hlt9, hbits, hcov, hpath⟩ :=
        findPathF_spec nb 9 (target ^^^ (1 <<< j)) j l hrec hjlt hremj0
      refine ⟨j, hjlt, hjtb, hhead, hnd, hlt9, hpath, ?_, ?_⟩
      · intro x hxlt hxt
        by_cases hxj : x = j
        · subst hxj
          rcases list_head_tail_eq hhead with ⟨t, ht⟩
          rw [ht]; simp
        · have hne : x ≠ j := hxj
          have hbit' : hasBit (target ^^^ (1 <<< j)) x = true := by
            rw [hasBit_xor_pow_ne hne]; exact hxt
          have hmem := hcov x hxlt hbit'
          exact List.mem_of_mem_tail hmem
      · intro x hx
        by_cases hxj : x = j
        · rw [hxj]; exact hjtb
        · have hne : x ≠ j := hxj
          have hxtail : x ∈ l.tail := by
            rcases list_head_tail_eq hhead with ⟨t, ht⟩
            rw [ht] at hx ⊢
            simp only [List.mem_cons] at hx ⊢
            rcases hx with h | h
            · exact absurd h hxj
            · exact h
          have hb := hbits x hxtail
          rw [hasBit_xor_pow_ne hne] at hb
          exact hb
def hamMask (nb : Nat -> Nat) (target : Nat) : Bool := (findHam nb target).isSome

lemma hasBit_511 {x : Nat} (hx : x < 9) : hasBit 511 x = true := by
  interval_cases x <;> decide

lemma pathListOK_adj_get {nb : Nat -> Nat} :
    forall (l : List Nat), PathListOK nb l ->
      forall i : Nat, (hi : i + 1 < l.length) ->
        (((nb (l.get (Fin.mk i (Nat.lt_of_succ_lt hi)))
             >>> l.get (Fin.mk (i+1) hi)) &&& 1 : Nat) = 1) := by
  intro l
  induction l with
  | nil => intro h i hi; simp at hi
  | cons a t ih =>
      intro h i hi
      cases t with
      | nil => simp at hi
      | cons b u =>
          cases i with
          | zero =>
              simpa using h.1
          | succ k =>
              have hk : k + 1 < (b :: u).length := by simpa using hi
              have hres := ih h.2 k hk
              simpa using hres

lemma findHam_mem_univ {nb : Nat -> Nat} {l : List Nat}
    (h : findHam nb 511 = some l) : (forall x, x < 9 -> x ∈ l) ∧ l.length = 9 := by
  obtain ⟨j, hj, hjt, hhead, hnd, hlt9, hpath, hcov, h_all⟩ := findHam_spec nb 511 l h
  have hmem : forall x, x < 9 -> x ∈ l := by
    intro x hx
    exact hcov x hx (hasBit_511 hx)
  have hsub : l.toFinset ⊆ Finset.range 9 := by
    intro x hx
    have hx' : x ∈ l := List.mem_toFinset.mp hx
    exact Finset.mem_range.mpr (hlt9 x hx')
  have hsup : Finset.range 9 ⊆ l.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (hmem x (Finset.mem_range.mp hx))
  have heq : l.toFinset = Finset.range 9 := Finset.Subset.antisymm hsub hsup
  have hcard := List.toFinset_card_of_nodup hnd
  rw [heq, Finset.card_range] at hcard
  exact ⟨hmem, hcard.symm⟩

lemma isTraceable_of_findHam {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (e : Fin 9 -> W) (he : Function.Injective e)
    (hcard : Fintype.card W = 9)
    (nb : Nat -> Nat)
    (hnb : forall i j : Fin 9,
      (((nb i.1 >>> j.1) &&& 1 : Nat) = 1) <-> H.Adj (e i) (e j))
    (l : List Nat) (h : findHam nb 511 = some l) : IsTraceable H := by
  obtain ⟨j, hj, hjt, hhead, hnd, hlt9, hpath, hcov, h_all⟩ := findHam_spec nb 511 l h
  obtain ⟨hmem, hlen⟩ := findHam_mem_univ h
  let cast9 : Fin 9 -> Fin l.length := fun i => ⟨i.1, by omega⟩
  let g : Fin 9 -> Nat := fun i => l.get (cast9 i)
  have hg_mem : forall i, g i ∈ l := by
    intro i
    exact List.get_mem l (cast9 i)
  have hg_lt : forall i, g i < 9 := by
    intro i
    exact hlt9 _ (hg_mem i)
  have hg_inj : Function.Injective g := by
    intro i j hij
    have hget := List.nodup_iff_injective_getElem.mp hnd
    have heqi : cast9 i = cast9 j := hget (by simpa [g] using hij)
    exact Fin.ext (by simpa [cast9] using congrArg Fin.val heqi)
  let f : Fin (8 + 1) -> W := fun i => e ⟨g i, hg_lt i⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hfin : (⟨g i, hg_lt i⟩ : Fin 9) = ⟨g j, hg_lt j⟩ := he hij
    have hgij : g i = g j := congrArg Fin.val hfin
    exact hg_inj hgij
  have hadj : forall i : Fin 8, H.Adj (f i.castSucc) (f i.succ) := by
    intro i
    have hi1 : i.1 + 1 < l.length := by omega
    have hres := pathListOK_adj_get l hpath i.1 hi1
    have hlt_i : g i.castSucc < 9 := hg_lt i.castSucc
    have hlt_s : g i.succ < 9 := hg_lt i.succ
    have hval := (hnb ⟨g i.castSucc, hlt_i⟩ ⟨g i.succ, hlt_s⟩).mp (by
      have hgc : g i.castSucc = l.get (Fin.mk i.1 (Nat.lt_of_succ_lt hi1)) := by
        simp [g, cast9]
      have hgs : g i.succ = l.get (Fin.mk (i.1 + 1) hi1) := by
        simp [g, cast9]
      simpa [hgc, hgs] using hres)
    dsimp only [f]
    exact hval
  let P : PathVec H 8 := ⟨f, hinj, hadj⟩
  exact ⟨P.f 0, P.f (Fin.last 8), PathVec.toWalkAux 8 P.f P.adj,
    P.isHamiltonian_of_card_eq (by omega)⟩
def NoConsec {W : Type*} [DecidableEq W] (S : Finset W) : List W -> Prop
  | [] => True
  | [_] => True
  | a :: b :: t => ¬ (a ∈ S ∧ b ∈ S) ∧ NoConsec S (b :: t)

lemma walk_support_noConsec {W : Type*} [DecidableEq W]
    (H : SimpleGraph W) {u v : W} (p : H.Walk u v) (S : Finset W)
    (hind : forall x, x ∈ S -> forall y, y ∈ S -> x ≠ y -> ¬ H.Adj x y) :
    NoConsec S p.support := by
  induction p with
  | nil => simp [NoConsec]
  | cons hadj rest ih =>
      cases rest with
      | nil =>
          rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
          exact ⟨fun hpair => hind _ hpair.1 _ hpair.2 (H.ne_of_adj hadj) hadj, trivial⟩
      | cons h2 rest2 =>
          rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons]
          refine ⟨?_, ?_⟩
          · intro hpair
            exact hind _ hpair.1 _ hpair.2 (H.ne_of_adj hadj) hadj
          · simpa [SimpleGraph.Walk.support_cons] using ih

lemma countS_le_of_noConsec {W : Type*} [DecidableEq W] (S : Finset W) :
    forall L : List W, NoConsec S L ->
      2 * (L.filter (fun x => x ∈ S)).length <= L.length + 1 := by
  let p : Nat -> Prop := fun n =>
    forall L : List W, L.length = n -> NoConsec S L ->
      2 * (L.filter (fun x => x ∈ S)).length <= L.length + 1
  have hp : forall n, p n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro L hlen hnc
        cases L with
        | nil => simp
        | cons a t =>
            cases t with
            | nil =>
                by_cases ha : a ∈ S
                · simp [List.filter, ha]
                · simp [List.filter, ha]
            | cons b u =>
                have hpair : ¬ (a ∈ S ∧ b ∈ S) := hnc.1
                have hnc_tail : NoConsec S (b :: u) := hnc.2
                have hnc_u : NoConsec S u := by
                  cases u with
                  | nil => simp [NoConsec]
                  | cons c v => exact hnc_tail.2
                have hu_lt : u.length < n := by
                  simp only [List.length_cons] at hlen
                  omega
                have ih_u := ih u.length hu_lt u rfl hnc_u
                by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
                · exfalso; exact hpair ⟨ha, hb⟩
                · simp [List.filter, ha, hb]; omega
                · simp [List.filter, ha, hb]; omega
                · simp [List.filter, ha, hb]; omega
  intro L h
  exact hp L.length L rfl h

lemma not_isTraceable_of_indep5 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hcard : Fintype.card W = 8)
    (S : Finset W) (hScard : S.card = 5)
    (hind : forall x, x ∈ S -> forall y, y ∈ S -> x ≠ y -> ¬ H.Adj x y) :
    ¬ IsTraceable H := by
  intro htr
  obtain ⟨a0, b0, p, hp⟩ := htr
  let L := p.support
  have hcount : forall x : W, List.count x L = 1 := by
    intro x
    exact hp x
  have hnd : L.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro x
    rw [hcount x]
  have hmemL : forall x : W, x ∈ L := by
    intro x
    have hpos : 0 < List.count x L := by rw [hcount x]; norm_num
    exact List.count_pos_iff.mp hpos
  have hLcover : L.toFinset = Finset.univ := by
    ext x
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact hmemL x
  have hLlen : L.length = 8 := by
    have h := List.toFinset_card_of_nodup hnd
    rw [hLcover, Finset.card_univ, hcard] at h
    exact h.symm
  have hbound := countS_le_of_noConsec S L (walk_support_noConsec H p S hind)
  have hfilterNodup : (L.filter (fun x => x ∈ S)).Nodup := hnd.filter _
  have hfilterCover : (L.filter (fun x => x ∈ S)).toFinset = S := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter]
    constructor
    · intro h; exact of_decide_eq_true h.2
    · intro hx
      exact ⟨hmemL x, decide_eq_true hx⟩
  have hfilterLen : (L.filter (fun x => x ∈ S)).length = 5 := by
    have h := List.toFinset_card_of_nodup hfilterNodup
    rw [hfilterCover, hScard] at h
    exact h.symm
  rw [hfilterLen, hLlen] at hbound
  omega
lemma hasBit_eq_false_of_lt {m b x : Nat} (hm : m < 2 ^ b) (hx : b <= x) :
    hasBit m x = false := by
  rw [hasBit_eq_testBit, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ b <= 2 ^ x := Nat.pow_le_pow_right (by omega) hx
  have hdiv : m / 2 ^ x = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hm hpow)
  simp [hdiv]

lemma pathVec_of_findHam_all {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (m : Nat) (hm1 : 1 <= m) (hm9 : m <= 9)
    (e : Fin m -> W) (he : Function.Injective e)
    (hcard : Fintype.card W = m)
    (nb : Nat -> Nat)
    (hnb : forall i j : Fin m,
      (((nb i.1 >>> j.1) &&& 1 : Nat) = 1) <-> H.Adj (e i) (e j))
    (target : Nat)
    (hbits : forall x, x < m -> hasBit target x = true)
    (hsmall : target < 2 ^ m)
    (l : List Nat) (h : findHam nb target = some l) :
    ∃ P : PathVec H (m - 1), True := by
  obtain ⟨j, hj, hjt, hhead, hnd, hlt9, hpath, hcov, hall⟩ := findHam_spec nb target l h
  have hltm : forall x, x ∈ l -> x < m := by
    intro x hx
    by_contra hge
    have hxge : m <= x := by omega
    have hf := hasBit_eq_false_of_lt hsmall hxge
    have ht := hall x hx
    rw [hf] at ht
    simp at ht
  have hmem : forall x, x < m -> x ∈ l := by
    intro x hx
    exact hcov x (by omega) (hbits x hx)
  have hlen : l.length = m := by
    have hsub : l.toFinset ⊆ Finset.range m := by
      intro x hx
      exact Finset.mem_range.mpr (hltm x (List.mem_toFinset.mp hx))
    have hsup : Finset.range m ⊆ l.toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr (hmem x (Finset.mem_range.mp hx))
    have heq : l.toFinset = Finset.range m := Finset.Subset.antisymm hsub hsup
    have hcardl := List.toFinset_card_of_nodup hnd
    rw [heq, Finset.card_range] at hcardl
    exact hcardl.symm
  let idx : Fin (m - 1 + 1) -> Fin l.length := fun i =>
    ⟨i.1, by
      have hi : i.1 < m := by omega
      omega⟩
  let g : Fin (m - 1 + 1) -> Nat := fun i => l.get (idx i)
  have hg_mem : forall i, g i ∈ l := by intro i; exact List.get_mem l (idx i)
  have hg_lt : forall i, g i < m := by intro i; exact hltm _ (hg_mem i)
  have hg_inj : Function.Injective g := by
    intro i k hik
    have hget := List.nodup_iff_injective_getElem.mp hnd
    have hidx : idx i = idx k := hget (by simpa [g] using hik)
    exact Fin.ext (by simpa [idx] using congrArg Fin.val hidx)
  let f : Fin (m - 1 + 1) -> W := fun i => e ⟨g i, hg_lt i⟩
  have hinj : Function.Injective f := by
    intro i k hik
    have hfin : (⟨g i, hg_lt i⟩ : Fin m) = ⟨g k, hg_lt k⟩ := he hik
    exact hg_inj (congrArg Fin.val hfin)
  have hadj : forall i : Fin (m - 1), H.Adj (f i.castSucc) (f i.succ) := by
    intro i
    have hi_len : i.1 + 1 < l.length := by
      have hi : i.1 < m - 1 := i.2
      omega
    have hres := pathListOK_adj_get l hpath i.1 hi_len
    have hval := (hnb ⟨g i.castSucc, hg_lt i.castSucc⟩ ⟨g i.succ, hg_lt i.succ⟩).mp (by
      have hgc : g i.castSucc = l.get (Fin.mk i.1 (Nat.lt_of_succ_lt hi_len)) := by
        simp [g, idx]
      have hgs : g i.succ = l.get (Fin.mk (i.1 + 1) hi_len) := by
        simp [g, idx]
      simpa [hgc, hgs] using hres)
    dsimp only [f]
    exact hval
  exact ⟨⟨f, hinj, hadj⟩, trivial⟩
def nbK (p u : Nat) : Nat := (p >>> (6 * u)) &&& 63

def inA (c v : Nat) : Bool := hasBit c (2 * v)
def inB (c v : Nat) : Bool := hasBit c (2 * v + 1)
def inF (c v : Nat) : Bool := !inA c v && !inB c v
def abFl (c : Nat) : Bool := hasBit c 12
def maskA (c : Nat) : Nat := maskOf 6 (fun v => inA c v)
def maskB (c : Nat) : Nat := maskOf 6 (fun v => inB c v)

def countA (c : Nat) : Nat := (List.range 6).countP (inA c)
def countB (c : Nat) : Nat := (List.range 6).countP (inB c)
def fCard (c : Nat) : Nat := (List.range 6).countP (inF c)
def degK (p v : Nat) : Nat := (List.range 6).countP (hasBit (nbK p v))

def nbG (p c : Nat) : Nat -> Nat
  | u =>
      if u < 6 then
        nbK p u ||| (if inA c u then 1 <<< 6 else 0) ||| (if inB c u then 1 <<< 7 else 0)
      else if u = 6 then
        maskA c ||| (if abFl c then 1 <<< 7 else 0) ||| (1 <<< 8)
      else if u = 7 then
        maskB c ||| (if abFl c then 1 <<< 6 else 0) ||| (1 <<< 8)
      else
        (1 <<< 6) ||| (1 <<< 7)

def nbH (p c : Nat) : Nat -> Nat := fun u => nbG p c u &&& 255

def validDeg (p c : Nat) : Bool :=
  (List.range 6).all (fun v =>
    let d := degK p v
    if inF c v then 3 <= d
    else if inA c v != inB c v then 2 <= d
    else 1 <= d) &&
  (countA c + (if abFl c then 1 else 0) >= 2) &&
  (countB c + (if abFl c then 1 else 0) >= 2)

def goodV (p c : Nat) : Bool :=
  if fCard c >= 2 then false
  else
    (List.range 6).any (fun v =>
      let conn := if abFl c then (inA c v || inB c v) else (inA c v && inB c v)
      let adjF := (List.range 6).all (fun w => !inF c w || hasBit (nbK p v) w)
      conn && adjF)

def indepMask8 (nb : Nat -> Nat) (m : Nat) : Bool :=
  (List.range 8).all (fun i =>
    !hasBit m i ||
      (List.range 8).all (fun j =>
        i == j || !hasBit m j || !hasBit (nb i) j))

def indep5H (p c : Nat) : Bool :=
  (List.range 256).any (fun m =>
    (List.range 8).countP (hasBit m) == 5 && indepMask8 (nbH p c) m)

def okState (p c : Nat) : Bool :=
  if !validDeg p c then true
  else if goodV p c then true
  else if hamMask (nbG p c) 511 then true
  else indep5H p c

def okPat (p : Nat) : Bool := allMask 13 (okState p)

def edgeM (u v : Nat) : Nat := (1 <<< (6 * u + v)) ||| (1 <<< (6 * v + u))

def mk5 (xm cm : Nat) : Nat :=
  edgeM 0 1 ||| edgeM 1 2 ||| edgeM 2 3 ||| edgeM 3 4 |||
  (if hasBit xm 0 then edgeM 5 0 else 0) |||
  (if hasBit xm 1 then edgeM 5 1 else 0) |||
  (if hasBit xm 2 then edgeM 5 2 else 0) |||
  (if hasBit xm 3 then edgeM 5 3 else 0) |||
  (if hasBit xm 4 then edgeM 5 4 else 0) |||
  (if hasBit cm 0 then edgeM 0 2 else 0) |||
  (if hasBit cm 1 then edgeM 0 3 else 0) |||
  (if hasBit cm 2 then edgeM 0 4 else 0) |||
  (if hasBit cm 3 then edgeM 1 3 else 0) |||
  (if hasBit cm 4 then edgeM 1 4 else 0) |||
  (if hasBit cm 5 then edgeM 2 4 else 0)

def mk4 (em : Nat) : Nat :=
  edgeM 0 1 ||| edgeM 1 2 ||| edgeM 2 3 |||
  (if hasBit em 0 then edgeM 0 2 else 0) |||
  (if hasBit em 1 then edgeM 0 3 else 0) |||
  (if hasBit em 2 then edgeM 0 4 else 0) |||
  (if hasBit em 3 then edgeM 0 5 else 0) |||
  (if hasBit em 4 then edgeM 1 3 else 0) |||
  (if hasBit em 5 then edgeM 1 4 else 0) |||
  (if hasBit em 6 then edgeM 1 5 else 0) |||
  (if hasBit em 7 then edgeM 2 4 else 0) |||
  (if hasBit em 8 then edgeM 2 5 else 0) |||
  (if hasBit em 9 then edgeM 3 4 else 0) |||
  (if hasBit em 10 then edgeM 3 5 else 0) |||
  (if hasBit em 11 then edgeM 4 5 else 0)

def crossNonzero (p : Nat) : Bool := (((nbK p 4 ||| nbK p 5) &&& 15) != 0)

def p5WitnessMasks : List Nat := [4, 8, 512, 1024, 33, 34, 65, 66, 130, 144, 160, 258, 272, 320, 2080, 2112, 2176, 2304]

def hasP5Cheap (em : Nat) : Bool :=
  p5WitnessMasks.any (fun m => (em &&& m) == m)

def memL : Nat -> List Nat -> Bool
  | _, [] => false
  | x, y :: t => (x == y) || memL x t

lemma memL_spec {x : Nat} {l : List Nat} (h : memL x l = true) : x ∈ l := by
  induction l with
  | nil => simp [memL] at h
  | cons y t ih =>
      simp only [memL, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | h
      · simp
      · exact List.mem_cons_of_mem y (ih h)

def Xopts5 : List Nat := [2, 4, 8, 10]

def pats5 : List Nat := [2286987586, 2287249738, 2287512386, 2287774538, 2320543042, 2320805194, 2321067842, 2321329994, 2354161986, 2354686786, 2387717442, 2388242242, 4434600258, 4434604358, 4435125058, 4501774658, 4501778758, 8737825090, 8737829190, 8738087242, 8738091342, 8738349890, 8738353990, 8738612042, 8738616142, 8771380546, 8771642698, 8771905346, 8772167498, 10885310786, 10885572938, 10885835586, 10886097738, 10918866242, 10919128394, 10919391042, 10919653194]

def pats4 : List Nat := [34645314, 35170114, 2148575554, 2149100354, 2182131010, 2182655810, 68264258, 68268358, 2215749954, 4296188226, 4296192326, 4329743682, 4363362626, 4363366726]

lemma mem_pats5_of {xm cm : Nat} (hxm : xm ∈ Xopts5) (hcm : cm < 64)
    (hnt : hamMask (nbK (mk5 xm cm)) 63 = false) : mk5 xm cm ∈ pats5 := by
  have hdec : Xopts5.all (fun xm => allMask 6 (fun cm =>
      if !hamMask (nbK (mk5 xm cm)) 63 then memL (mk5 xm cm) pats5 else true)) = true := by decide
  have hall := List.all_eq_true.mp hdec
  have h1 : (allMask 6 (fun cm =>
      if !hamMask (nbK (mk5 xm cm)) 63 then memL (mk5 xm cm) pats5 else true)) = true :=
    hall xm hxm
  have h2 := allMask_true h1 hcm
  simp [hnt] at h2
  exact memL_spec h2

lemma mem_pats4_of {em : Nat} (hem : em < 4096)
    (hc : crossNonzero (mk4 em) = true) (hp5 : hasP5Cheap em = false) :
    mk4 em ∈ pats4 := by
  have hdec : allMask 12 (fun em =>
      if crossNonzero (mk4 em) && !hasP5Cheap em then memL (mk4 em) pats4 else true) = true := by decide
  have h1 := allMask_true hdec hem
  simp [hc, hp5] at h1
  exact memL_spec h1


def pathListOK9 (nb : Nat -> Nat) : List Nat -> Bool
  | [] => true
  | [_] => true
  | a :: b :: t => (((nb a >>> b) &&& 1 : Nat) = 1) && pathListOK9 nb (b :: t)

lemma pathListOK9_to_Prop {nb : Nat -> Nat} : forall (o : List Nat),
    pathListOK9 nb o = true -> PathListOK nb o
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: t, h => by
      simp only [pathListOK9, Bool.and_eq_true] at h
      exact ⟨of_decide_eq_true h.1, pathListOK9_to_Prop (b :: t) h.2⟩

def edgeG (p c u v : Nat) : Bool :=
  if u < 6 then
    if v < 6 then hasBit (nbK p u) v
    else if v = 6 then inA c u
    else if v = 7 then inB c u
    else false
  else if u = 6 then
    if v < 6 then inA c v
    else if v = 7 then abFl c
    else if v = 8 then true
    else false
  else if u = 7 then
    if v < 6 then inB c v
    else if v = 6 then abFl c
    else if v = 8 then true
    else false
  else if u = 8 then
    v = 6 || v = 7
  else false

def pathOrderOK (p c : Nat) : List Nat -> Bool
  | [] => true
  | [_] => true
  | a :: b :: t => edgeG p c a b && pathOrderOK p c (b :: t)

def candidateList5 : List (List Nat) :=
  [
    [0,1,2,3,4,6,5,7,8],
    [0,1,2,3,4,7,5,6,8],
    [0,1,2,4,3,6,5,7,8],
    [0,1,2,4,3,7,5,6,8],
    [0,6,8,7,5,1,2,3,4],
    [0,1,3,4,2,6,5,7,8],
    [0,1,3,4,2,7,5,6,8],
    [0,1,2,3,4,7,8,6,5],
    [0,1,2,3,4,6,8,7,5],
    [0,7,8,6,2,1,4,3,5],
    [0,1,2,6,8,7,4,3,5],
    [0,1,2,7,8,6,4,3,5],
    [0,6,8,7,2,1,4,3,5]
  ]
lemma candidateList5_perm : candidateList5.all (fun o =>
    o.length == 9 && o.Nodup && o.all (fun x => x < 9)) = true := by decide

def simpleCover5 (p c : Nat) : Bool :=
  candidateList5.any (pathOrderOK p c)

def candidateList4 : List (List Nat) :=
  [
    [0,1,5,6,3,2,4,7,8],
    [0,1,4,6,3,2,5,7,8]
  ]


def simpleCover4 (p c : Nat) : Bool :=
  candidateList4.any (pathOrderOK p c)

def okState5 (p c : Nat) : Bool :=
  if !validDeg p c then true
  else if goodV p c then true
  else if simpleCover5 p c then true
  else indep5H p c

def okPat5 (p : Nat) : Bool := allMask 13 (okState5 p)

lemma isTraceable_of_orderList {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (e : Fin 9 -> W) (he : Function.Injective e)
    (hcard : Fintype.card W = 9)
    (nb : Nat -> Nat)
    (hnb : forall i j : Fin 9,
      (((nb i.1 >>> j.1) &&& 1 : Nat) = 1) <-> H.Adj (e i) (e j))
    (o : List Nat) (hlen : o.length = 9) (hnd : o.Nodup)
    (hlt : forall x, x ∈ o -> x < 9)
    (hpath : PathListOK nb o) : IsTraceable H := by
  let cast9 : Fin 9 -> Fin o.length := fun i => ⟨i.1, by omega⟩
  let g : Fin 9 -> Nat := fun i => o.get (cast9 i)
  have hg_mem : forall i, g i ∈ o := by intro i; exact List.get_mem o (cast9 i)
  have hg_lt : forall i, g i < 9 := by intro i; exact hlt _ (hg_mem i)
  have hg_inj : Function.Injective g := by
    intro i j hij
    have hget := List.nodup_iff_injective_getElem.mp hnd
    have heqi : cast9 i = cast9 j := hget (by simpa [g] using hij)
    exact Fin.ext (by simpa [cast9] using congrArg Fin.val heqi)
  let f : Fin (8 + 1) -> W := fun i => e ⟨g i, hg_lt i⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hfin : (⟨g i, hg_lt i⟩ : Fin 9) = ⟨g j, hg_lt j⟩ := he hij
    exact hg_inj (congrArg Fin.val hfin)
  have hadj : forall i : Fin 8, H.Adj (f i.castSucc) (f i.succ) := by
    intro i
    have hi_len : i.1 + 1 < o.length := by omega
    have hres := pathListOK_adj_get o hpath i.1 hi_len
    have hval := (hnb ⟨g i.castSucc, hg_lt i.castSucc⟩ ⟨g i.succ, hg_lt i.succ⟩).mp (by
      have hgc : g i.castSucc = o.get (Fin.mk i.1 (Nat.lt_of_succ_lt hi_len)) := by
        simp [g, cast9]
      have hgs : g i.succ = o.get (Fin.mk (i.1 + 1) hi_len) := by
        simp [g, cast9]
      simpa [hgc, hgs] using hres)
    dsimp only [f]
    exact hval
  let P : PathVec H 8 := ⟨f, hinj, hadj⟩
  exact ⟨P.f 0, P.f (Fin.last 8), PathVec.toWalkAux 8 P.f P.adj,
    P.isHamiltonian_of_card_eq (by omega)⟩


def hasPathB (nb : Nat -> Nat) : Nat -> Nat -> Nat -> Bool
  | 0, rem, _ => rem = 0
  | fuel + 1, rem, v =>
      if rem = 0 then true
      else
        (List.range 9).any (fun (w : Nat) =>
          ((nb v >>> w) &&& 1 = 1) && ((rem >>> w) &&& 1 = 1) &&
          hasPathB nb fuel (rem ^^^ (1 <<< w)) w)

def hamMaskB (nb : Nat -> Nat) (target : Nat) : Bool :=
  (List.range 9).any (fun (j : Nat) =>
    j < 9 && ((target >>> j) &&& 1 = 1) &&
    hasPathB nb 9 (target ^^^ (1 <<< j)) j)

def colorOK (d v c : Nat) : Bool :=
  if inF c v then 3 <= d
  else if inA c v != inB c v then 2 <= d
  else 1 <= d

def validDegD (d0 d1 d2 d3 d4 d5 c : Nat) : Bool :=
  colorOK d0 0 c && colorOK d1 1 c && colorOK d2 2 c &&
  colorOK d3 3 c && colorOK d4 4 c && colorOK d5 5 c &&
  (countA c + (if abFl c then 1 else 0) >= 2) &&
  (countB c + (if abFl c then 1 else 0) >= 2)

def okState5D (d0 d1 d2 d3 d4 d5 p c : Nat) : Bool :=
  if !validDegD d0 d1 d2 d3 d4 d5 c then true
  else if goodV p c then true
  else if simpleCover5 p c then true
  else indep5H p c

def okState4D (d0 d1 d2 d3 d4 d5 p c : Nat) : Bool :=
  if !validDegD d0 d1 d2 d3 d4 d5 c then true
  else if goodV p c then true
  else simpleCover4 p c

def okAll5 (p : Nat) : Bool :=
  let d0 := degK p 0
  let d1 := degK p 1
  let d2 := degK p 2
  let d3 := degK p 3
  let d4 := degK p 4
  let d5 := degK p 5
  allMask 13 (fun c => okState5D d0 d1 d2 d3 d4 d5 p c)

def okAll4 (p : Nat) : Bool :=
  let d0 := degK p 0
  let d1 := degK p 1
  let d2 := degK p 2
  let d3 := degK p 3
  let d4 := degK p 4
  let d5 := degK p 5
  allMask 13 (fun c => okState4D d0 d1 d2 d3 d4 d5 p c)


def okStateFast (p c : Nat) : Bool :=
  if !validDeg p c then true
  else if goodV p c then true
  else simpleCover4 p c

def okPatFast (p : Nat) : Bool := allMask 13 (okStateFast p)



def inA1 (s : Nat) : Bool := (s &&& 1) != 0
def inB1 (s : Nat) : Bool := (s &&& 2) != 0

def allowedCodes (d : Nat) : List Nat :=
  if 3 <= d then [0, 1, 2, 3]
  else if 2 <= d then [1, 2, 3]
  else if 1 <= d then [3]
  else []

def sAt (s0 s1 s2 s3 s4 s5 v : Nat) : Nat :=
  if v = 0 then s0 else if v = 1 then s1 else if v = 2 then s2
  else if v = 3 then s3 else if v = 4 then s4 else if v = 5 then s5 else 0

def inAv (s0 s1 s2 s3 s4 s5 v : Nat) : Bool := inA1 (sAt s0 s1 s2 s3 s4 s5 v)
def inBv (s0 s1 s2 s3 s4 s5 v : Nat) : Bool := inB1 (sAt s0 s1 s2 s3 s4 s5 v)

def cntA (s0 s1 s2 s3 s4 s5 : Nat) : Nat :=
  (if inA1 s0 then 1 else 0) + (if inA1 s1 then 1 else 0) +
  (if inA1 s2 then 1 else 0) + (if inA1 s3 then 1 else 0) +
  (if inA1 s4 then 1 else 0) + (if inA1 s5 then 1 else 0)

def cntB (s0 s1 s2 s3 s4 s5 : Nat) : Nat :=
  (if inB1 s0 then 1 else 0) + (if inB1 s1 then 1 else 0) +
  (if inB1 s2 then 1 else 0) + (if inB1 s3 then 1 else 0) +
  (if inB1 s4 then 1 else 0) + (if inB1 s5 then 1 else 0)

def fCnt (s0 s1 s2 s3 s4 s5 : Nat) : Nat :=
  (if s0 = 0 then 1 else 0) + (if s1 = 0 then 1 else 0) +
  (if s2 = 0 then 1 else 0) + (if s3 = 0 then 1 else 0) +
  (if s4 = 0 then 1 else 0) + (if s5 = 0 then 1 else 0)

def edgeGd (p s0 s1 s2 s3 s4 s5 ab u v : Nat) : Bool :=
  if u < 6 then
    if v < 6 then hasBit (nbK p u) v
    else if v = 6 then inAv s0 s1 s2 s3 s4 s5 u
    else if v = 7 then inBv s0 s1 s2 s3 s4 s5 u
    else false
  else if u = 6 then
    if v < 6 then inAv s0 s1 s2 s3 s4 s5 v
    else if v = 7 then ab = 1
    else if v = 8 then true
    else false
  else if u = 7 then
    if v < 6 then inBv s0 s1 s2 s3 s4 s5 v
    else if v = 6 then ab = 1
    else if v = 8 then true
    else false
  else if u = 8 then
    v = 6 || v = 7
  else false

def pathOrderOKd (p s0 s1 s2 s3 s4 s5 ab : Nat) : List Nat -> Bool
  | [] => true
  | [_] => true
  | a :: b :: t => edgeGd p s0 s1 s2 s3 s4 s5 ab a b &&
      pathOrderOKd p s0 s1 s2 s3 s4 s5 ab (b :: t)

def simpleCover5d (p s0 s1 s2 s3 s4 s5 ab : Nat) : Bool :=
  candidateList5.any (pathOrderOKd p s0 s1 s2 s3 s4 s5 ab)

def simpleCover4d (p s0 s1 s2 s3 s4 s5 ab : Nat) : Bool :=
  candidateList4.any (pathOrderOKd p s0 s1 s2 s3 s4 s5 ab)

def goodVd (p s0 s1 s2 s3 s4 s5 ab : Nat) : Bool :=
  if fCnt s0 s1 s2 s3 s4 s5 >= 2 then false
  else
    (List.range 6).any (fun v =>
      let conn := if ab = 1 then
          inAv s0 s1 s2 s3 s4 s5 v || inBv s0 s1 s2 s3 s4 s5 v
        else
          inAv s0 s1 s2 s3 s4 s5 v && inBv s0 s1 s2 s3 s4 s5 v
      let adjF := (List.range 6).all (fun w =>
        (sAt s0 s1 s2 s3 s4 s5 w != 0) || hasBit (nbK p v) w)
      conn && adjF)

def indepMask8d (p s0 s1 s2 s3 s4 s5 ab m : Nat) : Bool :=
  (List.range 8).all (fun i =>
    !hasBit m i ||
      (List.range 8).all (fun j =>
        i == j || !hasBit m j || !edgeGd p s0 s1 s2 s3 s4 s5 ab i j))

def indep5Hd (p s0 s1 s2 s3 s4 s5 ab : Nat) : Bool :=
  (List.range 256).any (fun m =>
    (List.range 8).countP (hasBit m) == 5 &&
    indepMask8d p s0 s1 s2 s3 s4 s5 ab m)

def okStateDigits (p s0 s1 s2 s3 s4 s5 ab : Nat) : Bool :=
  if goodVd p s0 s1 s2 s3 s4 s5 ab then true
  else if simpleCover5d p s0 s1 s2 s3 s4 s5 ab then true
  else indep5Hd p s0 s1 s2 s3 s4 s5 ab

def okStateDigits4 (p s0 s1 s2 s3 s4 s5 ab : Nat) : Bool :=
  if goodVd p s0 s1 s2 s3 s4 s5 ab then true
  else simpleCover4d p s0 s1 s2 s3 s4 s5 ab

def okDigitState (p s0 s1 s2 s3 s4 s5 : Nat) : Bool :=
  let ca := cntA s0 s1 s2 s3 s4 s5
  let cb := cntB s0 s1 s2 s3 s4 s5
  (if ca >= 2 && cb >= 2 then okStateDigits p s0 s1 s2 s3 s4 s5 0 else true) &&
  (if ca + 1 >= 2 && cb + 1 >= 2 then okStateDigits p s0 s1 s2 s3 s4 s5 1 else true)

def okDigitState4 (p s0 s1 s2 s3 s4 s5 : Nat) : Bool :=
  let ca := cntA s0 s1 s2 s3 s4 s5
  let cb := cntB s0 s1 s2 s3 s4 s5
  (if ca >= 2 && cb >= 2 then okStateDigits4 p s0 s1 s2 s3 s4 s5 0 else true) &&
  (if ca + 1 >= 2 && cb + 1 >= 2 then okStateDigits4 p s0 s1 s2 s3 s4 s5 1 else true)

def allDigits (L0 L1 L2 L3 L4 L5 : List Nat)
    (P : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Bool) : Bool :=
  L0.all (fun s0 => L1.all (fun s1 => L2.all (fun s2 =>
    L3.all (fun s3 => L4.all (fun s4 => L5.all (fun s5 =>
      P s0 s1 s2 s3 s4 s5))))))

def okAllDigits5 (p : Nat) : Bool :=
  let d0 := degK p 0
  let d1 := degK p 1
  let d2 := degK p 2
  let d3 := degK p 3
  let d4 := degK p 4
  let d5 := degK p 5
  allDigits (allowedCodes d0) (allowedCodes d1) (allowedCodes d2)
    (allowedCodes d3) (allowedCodes d4) (allowedCodes d5)
    (fun s0 s1 s2 s3 s4 s5 => okDigitState p s0 s1 s2 s3 s4 s5)

def okAllDigits4 (p : Nat) : Bool :=
  let d0 := degK p 0
  let d1 := degK p 1
  let d2 := degK p 2
  let d3 := degK p 3
  let d4 := degK p 4
  let d5 := degK p 5
  allDigits (allowedCodes d0) (allowedCodes d1) (allowedCodes d2)
    (allowedCodes d3) (allowedCodes d4) (allowedCodes d5)
    (fun s0 s1 s2 s3 s4 s5 => okDigitState4 p s0 s1 s2 s3 s4 s5)

lemma allDigits_true {L0 L1 L2 L3 L4 L5 : List Nat}
    {P : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Bool}
    (h : allDigits L0 L1 L2 L3 L4 L5 P = true)
    {s0 s1 s2 s3 s4 s5 : Nat}
    (h0 : s0 ∈ L0) (h1 : s1 ∈ L1) (h2 : s2 ∈ L2)
    (h3 : s3 ∈ L3) (h4 : s4 ∈ L4) (h5 : s5 ∈ L5) :
    P s0 s1 s2 s3 s4 s5 = true := by
  simp only [allDigits, List.all_eq_true] at h
  exact h s0 h0 s1 h1 s2 h2 s3 h3 s4 h4 s5 h5



private theorem okDigitPat5_0 : okAllDigits5 2286987586 = true := by decide
private theorem okDigitPat5_1 : okAllDigits5 2287249738 = true := by decide
private theorem okDigitPat5_2 : okAllDigits5 2287512386 = true := by decide
private theorem okDigitPat5_3 : okAllDigits5 2287774538 = true := by decide
private theorem okDigitPat5_4 : okAllDigits5 2320543042 = true := by decide
private theorem okDigitPat5_5 : okAllDigits5 2320805194 = true := by decide
private theorem okDigitPat5_6 : okAllDigits5 2321067842 = true := by decide
private theorem okDigitPat5_7 : okAllDigits5 2321329994 = true := by decide
private theorem okDigitPat5_8 : okAllDigits5 2354161986 = true := by decide
private theorem okDigitPat5_9 : okAllDigits5 2354686786 = true := by decide
private theorem okDigitPat5_10 : okAllDigits5 2387717442 = true := by decide
private theorem okDigitPat5_11 : okAllDigits5 2388242242 = true := by decide
private theorem okDigitPat5_12 : okAllDigits5 4434600258 = true := by decide
private theorem okDigitPat5_13 : okAllDigits5 4434604358 = true := by decide
private theorem okDigitPat5_14 : okAllDigits5 4435125058 = true := by decide
private theorem okDigitPat5_15 : okAllDigits5 4501774658 = true := by decide
private theorem okDigitPat5_16 : okAllDigits5 4501778758 = true := by decide
private theorem okDigitPat5_17 : okAllDigits5 8737825090 = true := by decide
private theorem okDigitPat5_18 : okAllDigits5 8737829190 = true := by decide
private theorem okDigitPat5_19 : okAllDigits5 8738087242 = true := by decide
private theorem okDigitPat5_20 : okAllDigits5 8738091342 = true := by decide
private theorem okDigitPat5_21 : okAllDigits5 8738349890 = true := by decide
private theorem okDigitPat5_22 : okAllDigits5 8738353990 = true := by decide
private theorem okDigitPat5_23 : okAllDigits5 8738612042 = true := by decide
private theorem okDigitPat5_24 : okAllDigits5 8738616142 = true := by decide
private theorem okDigitPat5_25 : okAllDigits5 8771380546 = true := by decide
private theorem okDigitPat5_26 : okAllDigits5 8771642698 = true := by decide
private theorem okDigitPat5_27 : okAllDigits5 8771905346 = true := by decide
private theorem okDigitPat5_28 : okAllDigits5 8772167498 = true := by decide
private theorem okDigitPat5_29 : okAllDigits5 10885310786 = true := by decide
private theorem okDigitPat5_30 : okAllDigits5 10885572938 = true := by decide
private theorem okDigitPat5_31 : okAllDigits5 10885835586 = true := by decide
private theorem okDigitPat5_32 : okAllDigits5 10886097738 = true := by decide
private theorem okDigitPat5_33 : okAllDigits5 10918866242 = true := by decide
private theorem okDigitPat5_34 : okAllDigits5 10919128394 = true := by decide
private theorem okDigitPat5_35 : okAllDigits5 10919391042 = true := by decide
private theorem okDigitPat5_36 : okAllDigits5 10919653194 = true := by decide
private theorem okDigitPat4_0 : okAllDigits4 34645314 = true := by decide
private theorem okDigitPat4_1 : okAllDigits4 35170114 = true := by decide
private theorem okDigitPat4_2 : okAllDigits4 2148575554 = true := by decide
private theorem okDigitPat4_3 : okAllDigits4 2149100354 = true := by decide
private theorem okDigitPat4_4 : okAllDigits4 2182131010 = true := by decide
private theorem okDigitPat4_5 : okAllDigits4 2182655810 = true := by decide
private theorem okDigitPat4_6 : okAllDigits4 68264258 = true := by decide
private theorem okDigitPat4_7 : okAllDigits4 68268358 = true := by decide
private theorem okDigitPat4_8 : okAllDigits4 2215749954 = true := by decide
private theorem okDigitPat4_9 : okAllDigits4 4296188226 = true := by decide
private theorem okDigitPat4_10 : okAllDigits4 4296192326 = true := by decide
private theorem okDigitPat4_11 : okAllDigits4 4329743682 = true := by decide
private theorem okDigitPat4_12 : okAllDigits4 4363362626 = true := by decide
private theorem okDigitPat4_13 : okAllDigits4 4363366726 = true := by decide
private lemma okAllDigits5_list : pats5.all okAllDigits5 = true := by simp [pats5, okDigitPat5_0, okDigitPat5_1, okDigitPat5_2, okDigitPat5_3, okDigitPat5_4, okDigitPat5_5, okDigitPat5_6, okDigitPat5_7, okDigitPat5_8, okDigitPat5_9, okDigitPat5_10, okDigitPat5_11, okDigitPat5_12, okDigitPat5_13, okDigitPat5_14, okDigitPat5_15, okDigitPat5_16, okDigitPat5_17, okDigitPat5_18, okDigitPat5_19, okDigitPat5_20, okDigitPat5_21, okDigitPat5_22, okDigitPat5_23, okDigitPat5_24, okDigitPat5_25, okDigitPat5_26, okDigitPat5_27, okDigitPat5_28, okDigitPat5_29, okDigitPat5_30, okDigitPat5_31, okDigitPat5_32, okDigitPat5_33, okDigitPat5_34, okDigitPat5_35, okDigitPat5_36]
private lemma okAllDigits4_list : pats4.all okAllDigits4 = true := by simp [pats4, okDigitPat4_0, okDigitPat4_1, okDigitPat4_2, okDigitPat4_3, okDigitPat4_4, okDigitPat4_5, okDigitPat4_6, okDigitPat4_7, okDigitPat4_8, okDigitPat4_9, okDigitPat4_10, okDigitPat4_11, okDigitPat4_12, okDigitPat4_13]

lemma okDigits5_of_mem {p : Nat} (hp : p ∈ pats5)
    {s0 s1 s2 s3 s4 s5 : Nat}
    (h0 : s0 ∈ allowedCodes (degK p 0)) (h1 : s1 ∈ allowedCodes (degK p 1))
    (h2 : s2 ∈ allowedCodes (degK p 2)) (h3 : s3 ∈ allowedCodes (degK p 3))
    (h4 : s4 ∈ allowedCodes (degK p 4)) (h5 : s5 ∈ allowedCodes (degK p 5)) :
    okDigitState p s0 s1 s2 s3 s4 s5 = true := by
  have hl : pats5.all okAllDigits5 = true := okAllDigits5_list
  have h := (List.all_eq_true.mp hl) p hp
  have h' : allDigits (allowedCodes (degK p 0)) (allowedCodes (degK p 1))
      (allowedCodes (degK p 2)) (allowedCodes (degK p 3))
      (allowedCodes (degK p 4)) (allowedCodes (degK p 5))
      (fun a b c d e f => okDigitState p a b c d e f) = true := by
    simpa [okAllDigits5] using h
  exact allDigits_true h' h0 h1 h2 h3 h4 h5

lemma okDigits4_of_mem {p : Nat} (hp : p ∈ pats4)
    {s0 s1 s2 s3 s4 s5 : Nat}
    (h0 : s0 ∈ allowedCodes (degK p 0)) (h1 : s1 ∈ allowedCodes (degK p 1))
    (h2 : s2 ∈ allowedCodes (degK p 2)) (h3 : s3 ∈ allowedCodes (degK p 3))
    (h4 : s4 ∈ allowedCodes (degK p 4)) (h5 : s5 ∈ allowedCodes (degK p 5)) :
    okDigitState4 p s0 s1 s2 s3 s4 s5 = true := by
  have hl : pats4.all okAllDigits4 = true := okAllDigits4_list
  have h := (List.all_eq_true.mp hl) p hp
  have h' : allDigits (allowedCodes (degK p 0)) (allowedCodes (degK p 1))
      (allowedCodes (degK p 2)) (allowedCodes (degK p 3))
      (allowedCodes (degK p 4)) (allowedCodes (degK p 5))
      (fun a b c d e f => okDigitState4 p a b c d e f) = true := by
    simpa [okAllDigits4] using h
  exact allDigits_true h' h0 h1 h2 h3 h4 h5

