import WOWII190.R39_S4_K1_NoCN9

/-!
# `R39_S4_K1_NoCN10_YHam.lean` — Spanning-path vs `(b - 6)`-CDS dichotomy for `b ∈ {9, 10}`

Public results (0 sorry, no `native_decide`, axioms ⊆ `{propext, Classical.choice, Quot.sound}`):
- `nc10_Y9_hamPath_or_cds3`
- `nc10_Y10_hamPath_or_cds4`
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Part 1 — Bitmask evaluators & `decide` tables -/

def allMask : Nat → (Nat → Bool) → Bool
  | 0, p => p 0
  | n, p =>
    let rec go : Nat → Nat → Bool
      | 0, b => p b
      | k + 1, b => go k b && go k (b + (1 <<< k))
    go n 0

lemma allMask_go_true (p : Nat → Bool) :
    ∀ k b : Nat, allMask.go p k b = true → ∀ m, b ≤ m → m < b + 2 ^ k → p m = true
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

lemma allMask_true {n : Nat} {p : Nat → Bool}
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

def maskOf : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k + 1, p => maskOf k p ||| (if p k then 1 <<< k else 0)

lemma maskOf_lt : ∀ (k : Nat) (p : Nat → Bool), maskOf k p < 2 ^ k
  | 0, _ => by simp [maskOf]
  | k + 1, p => by
    dsimp only [maskOf]
    have ih := maskOf_lt k p
    split_ifs
    · exact Nat.or_lt_two_pow (lt_trans ih (Nat.pow_lt_pow_right (by omega) (by omega)))
        (by rw [one_shiftLeft_eq_two_pow]; exact Nat.pow_lt_pow_right (by omega) (by omega))
    · simp only [Nat.or_zero]; exact lt_trans ih (Nat.pow_lt_pow_right (by omega) (by omega))

private lemma testBit_maskOf : ∀ (k : Nat) (p : Nat → Bool) (j : Nat),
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

lemma hasBit_maskOf {k : Nat} {p : Nat → Bool} {j : Nat} (hj : j < k) :
    hasBit (maskOf k p) j = p j := by
  rw [hasBit_eq_testBit, testBit_maskOf, if_pos hj]

lemma countP_hasBit_eq : ∀ (n m : Nat),
    (List.range n).countP (hasBit m) = (Finset.univ.filter (fun j : Fin n => hasBit m j.1)).card := by
  intro n m
  rw [List.countP_eq_length_filter]
  have h1 : ((List.range n).filter (hasBit m)).length =
      (Finset.univ.filter (fun j : Fin n => hasBit m j.1)).card := by
    have hnd : ((List.range n).filter (hasBit m)).Nodup := (List.nodup_range).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij (fun x hx => ⟨x, by
      have := List.mem_filter.mp (List.mem_toFinset.mp hx)
      exact List.mem_range.mp this.1⟩) ?_ ?_ ?_
    · intro x hx
      have := List.mem_filter.mp (List.mem_toFinset.mp hx)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this.2⟩
    · intro x _ y _ h; exact congrArg Fin.val h
    · intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      exact ⟨j.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr j.2, hj'⟩), Fin.ext rfl⟩
  exact h1

def isConn3 (a b c ma mb mc : Nat) : Bool :=
  let mask := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)
  let step (r : Nat) := r |||
    (if hasBit r a then ma else 0) ||| (if hasBit r b then mb else 0) |||
    (if hasBit r c then mc else 0)
  let r1 := (step (1 <<< a)) &&& mask
  let r2 := (step r1) &&& mask
  r2 == mask

def isConn4 (a b c d ma mb mc md : Nat) : Bool :=
  let mask := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c) ||| (1 <<< d)
  let step (r : Nat) := r |||
    (if hasBit r a then ma else 0) ||| (if hasBit r b then mb else 0) |||
    (if hasBit r c then mc else 0) ||| (if hasBit r d then md else 0)
  let r1 := (step (1 <<< a)) &&& mask
  let r2 := (step r1) &&& mask
  let r3 := (step r2) &&& mask
  r3 == mask

def pathMask (n i : Nat) : Nat :=
  (1 <<< i) ||| (if i > 0 then 1 <<< (i - 1) else 0) ||| (if i + 1 < n then 1 <<< (i + 1) else 0)

def checkTuples3 (m0 m1 m2 m3 m4 m5 m6 m7 m8 : Nat) (hitA : Nat → Bool)
    (ts : List (Nat × Nat × Nat)) : Bool :=
  let get (i : Nat) : Nat := match i with
    | 0 => m0 | 1 => m1 | 2 => m2 | 3 => m3 | 4 => m4 | 5 => m5 | 6 => m6 | 7 => m7 | _ => m8
  ts.any (fun (a, b, c) =>
    (hitA a || hitA b || hitA c) &&
    let ma := get a; let mb := get b; let mc := get c
    ((ma ||| mb ||| mc) == 511) && isConn3 a b c ma mb mc)

def checkTuples4 (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 : Nat) (hitA : Nat → Bool)
    (ts : List (Nat × Nat × Nat × Nat)) : Bool :=
  let get (i : Nat) : Nat := match i with
    | 0 => m0 | 1 => m1 | 2 => m2 | 3 => m3 | 4 => m4 | 5 => m5 | 6 => m6 | 7 => m7 | 8 => m8 | _ => m9
  ts.any (fun (a, b, c, d) =>
    (hitA a || hitA b || hitA c || hitA d) &&
    let ma := get a; let mb := get b; let mc := get c; let md := get d
    ((ma ||| mb ||| mc ||| md) == 1023) && isConn4 a b c d ma mb mc md)

private def indep5_ge1 : List Nat := [2, 4, 8, 16, 32, 10, 18, 34, 20, 36, 40, 42]
private def indep5_ge2 : List Nat := [10, 18, 34, 20, 36, 40, 42]
private def indep6_ge3 : List Nat := [42, 84, 74, 82]
private def indep6_ge2 : List Nat := [10, 18, 34, 66, 20, 36, 68, 40, 72, 80, 42, 74, 82, 84]
private def indep7_ge3 : List Nat := [42, 74, 82, 84, 138, 146, 162, 148, 164, 168, 170]

private def ts96 : List (Nat × Nat × Nat) := [(0, 1, 3), (0, 1, 4), (0, 2, 3)]
private def ts97 : List (Nat × Nat × Nat) := [(3, 4, 8), (1, 5, 8), (2, 4, 8), (1, 4, 8), (3, 6, 8)]
private def ts98 : List (Nat × Nat × Nat) :=
  [(0, 3, 6), (0, 4, 8), (2, 5, 8), (0, 1, 5), (0, 2, 6), (0, 3, 7), (0, 3, 8), (0, 4, 7), (0, 5, 6), (0, 7, 8)]
private def ts106 : List (Nat × Nat × Nat × Nat) := [(0, 1, 4, 5), (0, 2, 3, 4)]
private def ts107 : List (Nat × Nat × Nat × Nat) :=
  [(0, 3, 4, 5), (2, 3, 6, 7), (0, 1, 4, 7), (0, 3, 6, 7)]
private def ts108 : List (Nat × Nat × Nat × Nat) :=
  [(3, 4, 5, 9), (0, 1, 5, 8), (2, 4, 5, 9), (1, 2, 6, 9), (3, 6, 7, 9),
   (0, 3, 5, 9), (1, 4, 5, 9), (0, 3, 7, 8), (0, 1, 2, 5), (0, 4, 7, 8)]
private def ts109 : List (Nat × Nat × Nat × Nat) :=
  [(0, 3, 6, 7), (2, 5, 6, 9), (0, 4, 8, 9), (0, 3, 5, 9), (0, 1, 4, 7), (0, 3, 8, 9), (0, 2, 6, 9),
   (0, 1, 5, 9), (0, 2, 5, 7), (0, 1, 5, 6), (0, 1, 4, 6), (0, 4, 5, 9), (2, 3, 4, 9), (2, 5, 8, 9),
   (2, 4, 5, 9), (3, 4, 8, 9), (0, 1, 6, 9), (0, 1, 8, 9), (0, 2, 7, 9), (0, 3, 5, 8), (0, 3, 7, 9),
   (0, 5, 8, 9), (0, 1, 7, 9), (0, 2, 5, 9), (0, 2, 8, 9), (0, 3, 6, 9), (0, 4, 6, 9), (0, 4, 7, 9)]

private def ok96 (n7 n8 : Nat) (e78 : Bool) (m0 m6 : Nat) : Bool :=
  let n0 := 2 ||| (m0 <<< 2)
  let n6 := 32 ||| (m6 <<< 1)
  let deg0 := (List.range 6).countP (hasBit n0)
  let deg6 := (List.range 6).countP (hasBit n6)
  let noOre := !(List.range 5).any (fun i => i >= 1 && hasBit n0 (i + 1) && hasBit n6 i)
  let noExt := !(List.range 5).any (fun i => i >= 1 && (hasBit n7 i || hasBit n8 i) && hasBit n0 (i + 1)) &&
               !(List.range 6).any (fun i => i >= 2 && (hasBit n7 i || hasBit n8 i) && hasBit n6 (i - 1))
  if deg0 < 3 || deg6 < 3 || !noOre || !noExt then true
  else
    let g (i : Nat) := pathMask 7 i |||
      (if hasBit n0 i then 1 <<< 0 else 0) ||| (if hasBit n6 i then 1 <<< 6 else 0) |||
      (if hasBit n7 i then 1 <<< 7 else 0) ||| (if hasBit n8 i then 1 <<< 8 else 0)
    let m7 := (1 <<< 7) ||| n7 ||| (if e78 then 1 <<< 8 else 0)
    let m8 := (1 <<< 8) ||| n8 ||| (if e78 then 1 <<< 7 else 0)
    let deg7 := (List.range 6).countP (hasBit n7) + (if e78 then 1 else 0)
    let deg8 := (List.range 6).countP (hasBit n8) + (if e78 then 1 else 0)
    let isDeg3 (v : Nat) := (v == 0 && deg0 == 3) || (v == 6 && deg6 == 3) || (v == 7 && deg7 == 3) || (v == 8 && deg8 == 3)
    checkTuples3 (1 ||| n0) (g 1) (g 2) (g 3) (g 4) (g 5) ((1 <<< 6) ||| n6) m7 m8 isDeg3 ts96

private def ok97 (n8 m0 m7 : Nat) : Bool :=
  let n0 := 2 ||| (m0 <<< 2)
  let n7 := 64 ||| (m7 <<< 1)
  let deg0 := (List.range 7).countP (hasBit n0)
  let deg7 := (List.range 7).countP (hasBit n7)
  let noOre := !(List.range 6).any (fun i => i >= 1 && hasBit n0 (i + 1) && hasBit n7 i)
  let noExt := !(List.range 6).any (fun i => i >= 1 && hasBit n8 i && hasBit n0 (i + 1)) &&
               !(List.range 7).any (fun i => i >= 2 && hasBit n8 i && hasBit n7 (i - 1))
  if deg0 < 3 || deg7 < 3 || !noOre || !noExt then true
  else
    let g (i : Nat) := pathMask 8 i |||
      (if hasBit n0 i then 1 <<< 0 else 0) ||| (if hasBit n7 i then 1 <<< 7 else 0) |||
      (if hasBit n8 i then 1 <<< 8 else 0)
    checkTuples3 (1 ||| n0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) ((1 <<< 7) ||| n7) ((1 <<< 8) ||| n8) (fun v => v == 8) ts97

private def pat98 (n0 n8 m : Nat) : Bool :=
  hasBit n0 (m + 1) ||
  hasBit n8 (m - 1) ||
  (hasBit n0 (m - 1) && (List.range m).any (fun b => b >= 1 && b + 1 < m && hasBit n8 b)) ||
  (hasBit n8 (m + 1) && (List.range 8).any (fun a => a >= m + 2 && hasBit n0 a)) ||
  (m == 7 && (List.range 7).any (fun a => a >= 3 && hasBit n0 a &&
    (List.range a).any (fun b => b >= 1 && b + 1 < a && hasBit n8 b && hasBit n8 (b + 1)))) ||
  (m == 1 && (List.range 6).any (fun b => b >= 1 && hasBit n8 b &&
    (List.range 8).any (fun a => a >= b + 2 && hasBit n0 (a - 1) && hasBit n0 a))) ||
  (m == 7 && hasBit n0 7 && hasBit n8 1 && (List.range 7).any (fun a => a >= 2 && hasBit n0 a && hasBit n8 (a + 1))) ||
  (m == 1 && hasBit n0 7 && hasBit n8 1 && (List.range 7).any (fun a => a >= 2 && hasBit n0 a && hasBit n8 (a + 1))) ||
  (hasBit n8 (m + 1) && (List.range 7).any (fun a => a >= m + 1 && hasBit n0 a && hasBit n8 (a + 1))) ||
  (hasBit n0 (m - 1) && (List.range m).any (fun b => b >= 2 && hasBit n8 b && hasBit n0 (b - 1))) ||
  (hasBit n0 7 && hasBit n8 (m + 1)) ||
  (hasBit n8 1 && hasBit n0 (m - 1))

private def ok98 (m0 m8 : Nat) : Bool :=
  let n0 := 2 ||| (m0 <<< 2)
  let n8 := 128 ||| (m8 <<< 1)
  let deg0 := (List.range 8).countP (hasBit n0)
  let deg8 := (List.range 8).countP (hasBit n8)
  let noOre := !(List.range 7).any (fun i => i >= 1 && hasBit n0 (i + 1) && hasBit n8 i)
  if deg0 < 4 || deg8 < 4 || !noOre then true
  else
    let g (i : Nat) := pathMask 9 i |||
      (if hasBit n0 i then 1 <<< 0 else 0) ||| (if hasBit n8 i then 1 <<< 8 else 0)
    (List.range 7).all (fun m1 =>
      let m := m1 + 1
      pat98 n0 n8 m || checkTuples3 (1 ||| n0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7) ((1 <<< 8) ||| n8) (fun v => v == m) ts98)

private def noPairW (nx ny d : Nat) : Bool :=
  !(List.range 6).any (fun i => i >= 1 && hasBit nx i &&
    (List.range 6).any (fun j => j >= 1 && hasBit ny j && i != j && ((i <= j && j - i <= d) || (j <= i && i - j <= d))))

private def ok106 (n7 n8 n9 : Nat) (e78 e89 e79 : Bool) (m0 m6 : Nat) : Bool :=
  let n0 := 2 ||| (m0 <<< 2)
  let n6 := 32 ||| (m6 <<< 1)
  let deg0 := (List.range 6).countP (hasBit n0)
  let deg6 := (List.range 6).countP (hasBit n6)
  let noOre := !(List.range 5).any (fun i => i >= 1 && hasBit n0 (i + 1) && hasBit n6 i)
  let noExt := !(List.range 5).any (fun i => i >= 1 && (hasBit n7 i || hasBit n8 i || hasBit n9 i) && hasBit n0 (i + 1)) &&
               !(List.range 6).any (fun i => i >= 2 && (hasBit n7 i || hasBit n8 i || hasBit n9 i) && hasBit n6 (i - 1))
  if deg0 < 3 || deg6 < 3 || !noOre || !noExt then true
  else
    let g (i : Nat) := pathMask 7 i |||
      (if hasBit n0 i then 1 <<< 0 else 0) ||| (if hasBit n6 i then 1 <<< 6 else 0) |||
      (if hasBit n7 i then 1 <<< 7 else 0) ||| (if hasBit n8 i then 1 <<< 8 else 0) |||
      (if hasBit n9 i then 1 <<< 9 else 0)
    let m7 := (1 <<< 7) ||| n7 ||| (if e78 then 1 <<< 8 else 0) ||| (if e79 then 1 <<< 9 else 0)
    let m8 := (1 <<< 8) ||| n8 ||| (if e78 then 1 <<< 7 else 0) ||| (if e89 then 1 <<< 9 else 0)
    let m9 := (1 <<< 9) ||| n9 ||| (if e79 then 1 <<< 7 else 0) ||| (if e89 then 1 <<< 8 else 0)
    checkTuples4 (1 ||| n0) (g 1) (g 2) (g 3) (g 4) (g 5) ((1 <<< 6) ||| n6) m7 m8 m9
      (fun v => (v == 0 && deg0 == 3) || (v == 6 && deg6 == 3)) ts106

private def ok107 (n8 n9 : Nat) (e89 : Bool) (m0 m7 : Nat) : Bool :=
  let n0 := 2 ||| (m0 <<< 2)
  let n7 := 64 ||| (m7 <<< 1)
  let deg0 := (List.range 7).countP (hasBit n0)
  let deg7 := (List.range 7).countP (hasBit n7)
  let deg8 := (List.range 7).countP (hasBit n8) + (if e89 then 1 else 0)
  let deg9 := (List.range 7).countP (hasBit n9) + (if e89 then 1 else 0)
  let noOre := !(List.range 6).any (fun i => i >= 1 && hasBit n0 (i + 1) && hasBit n7 i)
  let noExt := !(List.range 6).any (fun i => i >= 1 && (hasBit n8 i || hasBit n9 i) && hasBit n0 (i + 1)) &&
               !(List.range 7).any (fun i => i >= 2 && (hasBit n8 i || hasBit n9 i) && hasBit n7 (i - 1))
  if deg0 < 3 || deg7 < 3 || !noOre || !noExt then true
  else
    let g (i : Nat) := pathMask 8 i |||
      (if hasBit n0 i then 1 <<< 0 else 0) ||| (if hasBit n7 i then 1 <<< 7 else 0) |||
      (if hasBit n8 i then 1 <<< 8 else 0) ||| (if hasBit n9 i then 1 <<< 9 else 0)
    let m8 := (1 <<< 8) ||| n8 ||| (if e89 then 1 <<< 9 else 0)
    let m9 := (1 <<< 9) ||| n9 ||| (if e89 then 1 <<< 8 else 0)
    let isDeg3 (v : Nat) := (v == 0 && deg0 == 3) || (v == 7 && deg7 == 3) || (v == 8 && deg8 == 3) || (v == 9 && deg9 == 3)
    if deg0 == 3 || deg7 == 3 || deg8 == 3 || deg9 == 3 then
      checkTuples4 (1 ||| n0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) ((1 <<< 7) ||| n7) m8 m9 isDeg3 ts107
    else true

private def ok108 (m0 m8 : Nat) : Bool :=
  let n0 := 2 ||| (m0 <<< 2)
  let n8 := 128 ||| (m8 <<< 1)
  let deg0 := (List.range 8).countP (hasBit n0)
  let deg8 := (List.range 8).countP (hasBit n8)
  let noOre := !(List.range 7).any (fun i => i >= 1 && hasBit n0 (i + 1) && hasBit n8 i)
  if deg0 < 3 || deg8 < 3 || !noOre then true
  else
    indep7_ge3.all (fun n9 =>
      let noExt := !(List.range 7).any (fun i => i >= 1 && hasBit n9 i && hasBit n0 (i + 1)) &&
                   !(List.range 8).any (fun i => i >= 2 && hasBit n9 i && hasBit n8 (i - 1))
      if !noExt then true
      else
        let deg9 := (List.range 8).countP (hasBit n9)
        let g (i : Nat) := pathMask 9 i |||
          (if hasBit n0 i then 1 <<< 0 else 0) ||| (if hasBit n8 i then 1 <<< 8 else 0) |||
          (if hasBit n9 i then 1 <<< 9 else 0)
        let m0' := 1 ||| n0; let m8' := (1 <<< 8) ||| n8; let m9' := (1 <<< 9) ||| n9
        if deg0 == 4 && deg8 == 4 && deg9 == 4 then
          (List.range 10).all (fun m => checkTuples4 m0' (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7) m8' m9' (fun v => v == m) ts108)
        else
          let isDeg3 (v : Nat) := (v == 0 && deg0 == 3) || (v == 8 && deg8 == 3) || (v == 9 && deg9 == 3)
          checkTuples4 m0' (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7) m8' m9' isDeg3 ts108)

private def pat109 (n0 n9 m : Nat) : Bool :=
  hasBit n0 (m + 1) ||
  hasBit n9 (m - 1) ||
  (hasBit n0 (m - 1) && (List.range m).any (fun b => b >= 1 && b + 1 < m && hasBit n9 b)) ||
  (hasBit n9 (m + 1) && (List.range 9).any (fun a => a >= m + 2 && hasBit n0 a)) ||
  (m == 8 && (List.range 8).any (fun a => a >= 3 && hasBit n0 a &&
    (List.range a).any (fun b => b >= 1 && b + 1 < a && hasBit n9 b && hasBit n9 (b + 1)))) ||
  (m == 1 && (List.range 7).any (fun b => b >= 1 && hasBit n9 b &&
    (List.range 9).any (fun a => a >= b + 2 && hasBit n0 (a - 1) && hasBit n0 a))) ||
  (m == 8 && hasBit n0 8 && hasBit n9 1 && (List.range 8).any (fun a => a >= 2 && hasBit n0 a && hasBit n9 (a + 1))) ||
  (m == 1 && hasBit n0 8 && hasBit n9 1 && (List.range 8).any (fun a => a >= 2 && hasBit n0 a && hasBit n9 (a + 1))) ||
  (hasBit n9 (m + 1) && (List.range 8).any (fun a => a >= m + 1 && hasBit n0 a && hasBit n9 (a + 1))) ||
  (hasBit n0 (m - 1) && (List.range m).any (fun b => b >= 2 && hasBit n9 b && hasBit n0 (b - 1))) ||
  (hasBit n0 8 && hasBit n9 (m + 1)) ||
  (hasBit n9 1 && hasBit n0 (m - 1))

private def ok109 (m0 m9 : Nat) : Bool :=
  let n0 := 2 ||| (m0 <<< 2)
  let n9 := 256 ||| (m9 <<< 1)
  let deg0 := (List.range 9).countP (hasBit n0)
  let deg9 := (List.range 9).countP (hasBit n9)
  let noOre := !(List.range 8).any (fun i => i >= 1 && hasBit n0 (i + 1) && hasBit n9 i)
  if deg0 < 4 || deg9 < 4 || !noOre then true
  else
    let g (i : Nat) := pathMask 10 i |||
      (if hasBit n0 i then 1 <<< 0 else 0) ||| (if hasBit n9 i then 1 <<< 9 else 0)
    (List.range 8).all (fun m1 =>
      let m := m1 + 1
      pat109 n0 n9 m || checkTuples4 (1 ||| n0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7) (g 8) ((1 <<< 9) ||| n9) (fun v => v == m) ts109)

private theorem dec_t96_0 : allMask 4 (fun m0 => allMask 4 (fun m6 => ok96 42 42 false m0 m6)) = true := by decide
private theorem dec_t96_1 : indep5_ge2.all (fun n7 => indep5_ge2.all (fun n8 =>
  if (List.range 6).any (fun i => i >= 1 && hasBit n7 i &&
    (List.range 6).any (fun j => j >= 1 && hasBit n8 j && i != j && ((i <= j && j - i <= 2) || (j <= i && i - j <= 2))))
  then true else allMask 4 (fun m0 => allMask 4 (fun m6 => ok96 n7 n8 true m0 m6)))) = true := by decide
private theorem dec_t97 : indep6_ge3.all (fun n8 => allMask 5 (fun m0 => allMask 5 (fun m7 => ok97 n8 m0 m7))) = true := by decide
private theorem dec_t98 : allMask 6 (fun m0 => allMask 6 (fun m8 => ok98 m0 m8)) = true := by decide
private theorem dec_t106_0 : allMask 4 (fun m0 => allMask 4 (fun m6 => ok106 42 42 42 false false false m0 m6)) = true := by decide
private theorem dec_t106_1 : indep5_ge2.all (fun n7 => indep5_ge2.all (fun n8 =>
  allMask 4 (fun m0 => allMask 4 (fun m6 => ok106 n7 n8 42 true false false m0 m6)))) = true := by decide
private theorem dec_t106_2 : indep5_ge1.all (fun n7 => indep5_ge1.all (fun n8 => indep5_ge1.all (fun n9 =>
  if (List.range 6).countP (hasBit n7) + 1 < 3 || (List.range 6).countP (hasBit n8) + 2 < 3 ||
     (List.range 6).countP (hasBit n9) + 1 < 3 || !noPairW n7 n8 2 || !noPairW n8 n9 2 || !noPairW n7 n9 3
  then true else allMask 4 (fun m0 => allMask 4 (fun m6 => ok106 n7 n8 n9 true true false m0 m6))))) = true := by decide
private theorem dec_t106_3 : indep5_ge1.all (fun n7 => indep5_ge1.all (fun n8 => indep5_ge1.all (fun n9 =>
  if (List.range 6).countP (hasBit n7) + 2 < 3 || (List.range 6).countP (hasBit n8) + 2 < 3 ||
     (List.range 6).countP (hasBit n9) + 2 < 3 || !noPairW n7 n8 3 || !noPairW n8 n9 3 || !noPairW n7 n9 3
  then true else allMask 4 (fun m0 => allMask 4 (fun m6 => ok106 n7 n8 n9 true true true m0 m6))))) = true := by decide
private theorem dec_t107_0 : indep6_ge3.all (fun n8 => indep6_ge3.all (fun n9 =>
  allMask 5 (fun m0 => allMask 5 (fun m7 => ok107 n8 n9 false m0 m7)))) = true := by decide
private theorem dec_t107_1 : indep6_ge2.all (fun n8 => indep6_ge2.all (fun n9 =>
  if (List.range 7).any (fun i => i >= 1 && hasBit n8 i &&
    (List.range 7).any (fun j => j >= 1 && hasBit n9 j && i != j && ((i <= j && j - i <= 2) || (j <= i && i - j <= 2))))
  then true else allMask 5 (fun m0 => allMask 5 (fun m7 => ok107 n8 n9 true m0 m7)))) = true := by decide
private theorem dec_t108 : allMask 6 (fun m0 => allMask 6 (fun m8 => ok108 m0 m8)) = true := by decide
private theorem dec_t109 : allMask 7 (fun m0 => allMask 7 (fun m9 => ok109 m0 m9)) = true := by decide

/-! ## Part 2 — Bitmask-to-CDS and pattern-to-PathVec bridges -/

lemma hasBit_or (a b i : Nat) : hasBit (a ||| b) i = (hasBit a i || hasBit b i) := by
  rw [hasBit_eq_testBit, hasBit_eq_testBit, hasBit_eq_testBit, Nat.testBit_or]

lemma hasBit_and (a b i : Nat) : hasBit (a &&& b) i = (hasBit a i && hasBit b i) := by
  rw [hasBit_eq_testBit, hasBit_eq_testBit, hasBit_eq_testBit, Nat.testBit_and]

lemma hasBit_two_pow (n i : Nat) : hasBit (1 <<< n) i = decide (n = i) := by
  rw [hasBit_eq_testBit, one_shiftLeft_eq_two_pow, Nat.testBit_two_pow]

lemma hasBit_shiftLeft (x s j : Nat) :
    hasBit (x <<< s) j = (decide (s ≤ j) && hasBit x (j - s)) := by
  rw [hasBit_eq_testBit, hasBit_eq_testBit, Nat.testBit_shiftLeft]

lemma hasBit_511 (j : Fin 9) : hasBit 511 j.1 = true := by
  fin_cases j <;> decide

lemma hasBit_1023 (j : Fin 10) : hasBit 1023 j.1 = true := by
  fin_cases j <;> decide

omit [Fintype V] [DecidableEq V] in
lemma reachIn_singleton_nc10y {G : SimpleGraph V} {D : Finset V} {x : V} (hx : x ∈ D) :
    ReachIn G D x x :=
  ⟨SimpleGraph.Walk.nil, fun w hw => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ hx⟩

omit [Fintype V] [DecidableEq V] in
lemma reachIn_step_nc10y {G : SimpleGraph V} {D : Finset V} {x y z : V}
    (hxy : ReachIn G D x y) (hz : z ∈ D) (hyz : G.Adj y z) : ReachIn G D x z := by
  obtain ⟨W, hW⟩ := hxy
  exact rIn_trans G D ⟨W, hW⟩ (rIn_step G D (hW y W.end_mem_support) hz hyz)

omit [Fintype V] in
lemma cds3_of_checkTuples (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V)
    (v : Fin 9 → (Y : Set V)) (hv_surj : Function.Surjective v)
    (A : Finset V) (hitA : Nat → Bool)
    (hhit : ∀ j : Fin 9, hitA j.1 = true → (v j).1 ∈ A)
    (ms : Fin 9 → Nat)
    (hms : ∀ i j : Fin 9, hasBit (ms i) j.1 = true → i = j ∨ G.Adj (v i).1 (v j).1)
    (ts : List (Nat × Nat × Nat))
    (hts_lt : ∀ t ∈ ts, t.1 < 9 ∧ t.2.1 < 9 ∧ t.2.2 < 9)
    (hchk : checkTuples3 (ms 0) (ms 1) (ms 2) (ms 3) (ms 4) (ms 5) (ms 6) (ms 7) (ms 8) hitA ts = true) :
    ∃ D : Finset V, D ⊆ Y ∧ D.card ≤ 3 ∧ IsConnectedSet G D ∧
      (D ∩ A).Nonempty ∧ ∀ y ∈ Y, y ∈ D ∨ ∃ d ∈ D, G.Adj d y := by
  classical
  dsimp only [checkTuples3] at hchk
  rw [List.any_eq_true] at hchk
  obtain ⟨⟨a, b, c⟩, hmem, hok⟩ := hchk
  obtain ⟨ha9, hb9, hc9⟩ := hts_lt (a, b, c) hmem
  let fa : Fin 9 := ⟨a, ha9⟩; let fb : Fin 9 := ⟨b, hb9⟩; let fc : Fin 9 := ⟨c, hc9⟩
  let get9 : Nat → Nat := fun i => match i with
    | 0 => ms 0 | 1 => ms 1 | 2 => ms 2 | 3 => ms 3 | 4 => ms 4
    | 5 => ms 5 | 6 => ms 6 | 7 => ms 7 | _ => ms 8
  have hget : ∀ i : Fin 9, get9 i.1 = ms i := fun i => by fin_cases i <;> rfl
  dsimp only at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨hhit3, hdom, hconn⟩
  change ((get9 a ||| get9 b ||| get9 c) = 511) at hdom
  rw [hget fa, hget fb, hget fc] at hdom
  change isConn3 a b c (get9 a) (get9 b) (get9 c) = true at hconn
  rw [hget fa, hget fb, hget fc] at hconn
  let D : Finset V := {(v fa).1, (v fb).1, (v fc).1}
  have hD_sub : D ⊆ Y := fun w hw => by
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> exact (v _).2
  have hD_card : D.card ≤ 3 := by
    dsimp only [D]
    have h1 := Finset.card_insert_le (v fa).1 {(v fb).1, (v fc).1}
    have h2 := Finset.card_insert_le (v fb).1 {(v fc).1}
    rw [Finset.card_singleton] at h2; omega
  have hD_hit : (D ∩ A).Nonempty := by
    rcases hhit3 with (h | h) | h
    · exact ⟨(v fa).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hhit fa h⟩⟩
    · exact ⟨(v fb).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hhit fb h⟩⟩
    · exact ⟨(v fc).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hhit fc h⟩⟩
  have hD_dom : ∀ y ∈ Y, y ∈ D ∨ ∃ d ∈ D, G.Adj d y := fun y hy => by
    obtain ⟨j, hj⟩ := hv_surj ⟨y, hy⟩
    have hyj : y = (v j).1 := (congrArg Subtype.val hj).symm
    have htb : hasBit (ms fa ||| ms fb ||| ms fc) j.1 = true := by
      rw [hdom]; exact hasBit_511 j
    rw [hasBit_or, hasBit_or, Bool.or_eq_true, Bool.or_eq_true] at htb
    rcases htb with (h | h) | h
    · rcases hms fa j h with rfl | hadj
      · exact Or.inl (hyj ▸ Finset.mem_insert_self _ _)
      · exact Or.inr ⟨(v fa).1, Finset.mem_insert_self _ _, hyj ▸ hadj⟩
    · rcases hms fb j h with rfl | hadj
      · exact Or.inl (hyj ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exact Or.inr ⟨(v fb).1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hyj ▸ hadj⟩
    · rcases hms fc j h with rfl | hadj
      · exact Or.inl (hyj ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      · exact Or.inr ⟨(v fc).1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hyj ▸ hadj⟩
  -- Connectivity via `isConn3`!
  dsimp only [isConn3] at hconn
  rw [beq_iff_eq] at hconn
  let mask := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)
  let step : Nat → Nat := fun r => r |||
    (if hasBit r a then ms fa else 0) ||| (if hasBit r b then ms fb else 0) |||
    (if hasBit r c then ms fc else 0)
  have hstep_pres : ∀ r : Nat,
      (∀ (j : Fin 9), hasBit r j.1 = true → ReachIn G D (v fa).1 (v j).1) →
      ∀ (j : Fin 9), hasBit ((step r) &&& mask) j.1 = true → ReachIn G D (v fa).1 (v j).1 := by
    intro r hr j hj
    rw [hasBit_and, Bool.and_eq_true] at hj
    have hmj : j = fa ∨ j = fb ∨ j = fc := by
      have hm := hj.2
      simp only [mask, hasBit_or, hasBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hm
      rcases hm with (h | h) | h
      · exact Or.inl (Fin.ext h.symm)
      · exact Or.inr (Or.inl (Fin.ext h.symm))
      · exact Or.inr (Or.inr (Fin.ext h.symm))
    have hvjD : (v j).1 ∈ D := by
      rcases hmj with rfl | rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hsj := hj.1
    dsimp only [step] at hsj
    simp only [hasBit_or, Bool.or_eq_true] at hsj
    have hbranch : ∀ (x : Fin 9) (mx : Nat),
        (∀ k : Fin 9, hasBit mx k.1 = true → x = k ∨ G.Adj (v x).1 (v k).1) →
        hasBit (if hasBit r x.1 then mx else 0) j.1 = true → ReachIn G D (v fa).1 (v j).1 := by
      intro x mx hmx hx
      by_cases hrx : hasBit r x.1 = true
      · rw [if_pos hrx] at hx
        rcases hmx j hx with rfl | hadj
        · exact hr x hrx
        · exact reachIn_step_nc10y (hr x hrx) hvjD hadj
      · rw [if_neg hrx] at hx; simp [hasBit] at hx
    rcases hsj with ((hrj | h1) | h2) | h3
    · exact hr j hrj
    · exact hbranch fa (ms fa) (hms fa) h1
    · exact hbranch fb (ms fb) (hms fb) h2
    · exact hbranch fc (ms fc) (hms fc) h3
  have hr0 : ∀ j : Fin 9, hasBit (1 <<< a) j.1 = true → ReachIn G D (v fa).1 (v j).1 := by
    intro j hj
    rw [hasBit_two_pow, decide_eq_true_eq] at hj
    have heq : j = fa := Fin.ext hj.symm
    subst heq; exact reachIn_singleton_nc10y (Finset.mem_insert_self _ _)
  have hr2 := hstep_pres _ (hstep_pres _ hr0)
  have hreach_all : ∀ x ∈ D, ReachIn G D (v fa).1 x := fun x hx => by
    have hfa_reach : ∀ j : Fin 9, j = fa ∨ j = fb ∨ j = fc → ReachIn G D (v fa).1 (v j).1 := by
      intro j hj
      apply hr2 j
      rw [hconn]
      simp only [hasBit_or, hasBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
      rcases hj with rfl | rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hfa_reach fa (Or.inl rfl)
    · exact hfa_reach fb (Or.inr (Or.inl rfl))
    · exact hfa_reach fc (Or.inr (Or.inr rfl))
  have hD_conn : IsConnectedSet G D := ⟨⟨(v fa).1, Finset.mem_insert_self _ _⟩, fun x hx y hy =>
    rIn_trans G D (rIn_symm G D (hreach_all x hx)) (hreach_all y hy)⟩
  exact ⟨D, hD_sub, hD_card, hD_conn, hD_hit, hD_dom⟩

omit [Fintype V] in
lemma cds4_of_checkTuples (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V)
    (v : Fin 10 → (Y : Set V)) (hv_surj : Function.Surjective v)
    (A : Finset V) (hitA : Nat → Bool)
    (hhit : ∀ j : Fin 10, hitA j.1 = true → (v j).1 ∈ A)
    (ms : Fin 10 → Nat)
    (hms : ∀ i j : Fin 10, hasBit (ms i) j.1 = true → i = j ∨ G.Adj (v i).1 (v j).1)
    (ts : List (Nat × Nat × Nat × Nat))
    (hts_lt : ∀ t ∈ ts, t.1 < 10 ∧ t.2.1 < 10 ∧ t.2.2.1 < 10 ∧ t.2.2.2 < 10)
    (hchk : checkTuples4 (ms 0) (ms 1) (ms 2) (ms 3) (ms 4) (ms 5) (ms 6) (ms 7) (ms 8) (ms 9) hitA ts = true) :
    ∃ D : Finset V, D ⊆ Y ∧ D.card ≤ 4 ∧ IsConnectedSet G D ∧
      (D ∩ A).Nonempty ∧ ∀ y ∈ Y, y ∈ D ∨ ∃ d ∈ D, G.Adj d y := by
  classical
  dsimp only [checkTuples4] at hchk
  rw [List.any_eq_true] at hchk
  obtain ⟨⟨a, b, c, d⟩, hmem, hok⟩ := hchk
  obtain ⟨ha10, hb10, hc10, hd10⟩ := hts_lt (a, b, c, d) hmem
  let fa : Fin 10 := ⟨a, ha10⟩; let fb : Fin 10 := ⟨b, hb10⟩
  let fc : Fin 10 := ⟨c, hc10⟩; let fd : Fin 10 := ⟨d, hd10⟩
  let get10 : Nat → Nat := fun i => match i with
    | 0 => ms 0 | 1 => ms 1 | 2 => ms 2 | 3 => ms 3 | 4 => ms 4
    | 5 => ms 5 | 6 => ms 6 | 7 => ms 7 | 8 => ms 8 | _ => ms 9
  have hget : ∀ i : Fin 10, get10 i.1 = ms i := fun i => by fin_cases i <;> rfl
  dsimp only at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨hhit4, hdom, hconn⟩
  change ((get10 a ||| get10 b ||| get10 c ||| get10 d) = 1023) at hdom
  rw [hget fa, hget fb, hget fc, hget fd] at hdom
  change isConn4 a b c d (get10 a) (get10 b) (get10 c) (get10 d) = true at hconn
  rw [hget fa, hget fb, hget fc, hget fd] at hconn
  let D : Finset V := {(v fa).1, (v fb).1, (v fc).1, (v fd).1}
  have hD_sub : D ⊆ Y := fun w hw => by
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> exact (v _).2
  have hD_card : D.card ≤ 4 := by
    dsimp only [D]
    have h1 := Finset.card_insert_le (v fa).1 {(v fb).1, (v fc).1, (v fd).1}
    have h2 := Finset.card_insert_le (v fb).1 {(v fc).1, (v fd).1}
    have h3 := Finset.card_insert_le (v fc).1 {(v fd).1}
    rw [Finset.card_singleton] at h3; omega
  have hD_hit : (D ∩ A).Nonempty := by
    rcases hhit4 with ((h | h) | h) | h
    · exact ⟨(v fa).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hhit fa h⟩⟩
    · exact ⟨(v fb).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hhit fb h⟩⟩
    · exact ⟨(v fc).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), hhit fc h⟩⟩
    · exact ⟨(v fd).1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))), hhit fd h⟩⟩
  have hD_dom : ∀ y ∈ Y, y ∈ D ∨ ∃ d' ∈ D, G.Adj d' y := fun y hy => by
    obtain ⟨j, hj⟩ := hv_surj ⟨y, hy⟩
    have hyj : y = (v j).1 := (congrArg Subtype.val hj).symm
    have htb : hasBit (ms fa ||| ms fb ||| ms fc ||| ms fd) j.1 = true := by
      rw [hdom]; exact hasBit_1023 j
    rw [hasBit_or, hasBit_or, hasBit_or, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at htb
    rcases htb with ((h | h) | h) | h
    · rcases hms fa j h with rfl | hadj
      · exact Or.inl (hyj ▸ Finset.mem_insert_self _ _)
      · exact Or.inr ⟨(v fa).1, Finset.mem_insert_self _ _, hyj ▸ hadj⟩
    · rcases hms fb j h with rfl | hadj
      · exact Or.inl (hyj ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exact Or.inr ⟨(v fb).1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hyj ▸ hadj⟩
    · rcases hms fc j h with rfl | hadj
      · exact Or.inl (hyj ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      · exact Or.inr ⟨(v fc).1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), hyj ▸ hadj⟩
    · rcases hms fd j h with rfl | hadj
      · exact Or.inl (hyj ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
      · exact Or.inr ⟨(v fd).1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))), hyj ▸ hadj⟩
  dsimp only [isConn4] at hconn
  rw [beq_iff_eq] at hconn
  let mask := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c) ||| (1 <<< d)
  let step : Nat → Nat := fun r => r |||
    (if hasBit r a then ms fa else 0) ||| (if hasBit r b then ms fb else 0) |||
    (if hasBit r c then ms fc else 0) ||| (if hasBit r d then ms fd else 0)
  have hstep_pres : ∀ r : Nat,
      (∀ (j : Fin 10), hasBit r j.1 = true → ReachIn G D (v fa).1 (v j).1) →
      ∀ (j : Fin 10), hasBit ((step r) &&& mask) j.1 = true → ReachIn G D (v fa).1 (v j).1 := by
    intro r hr j hj
    rw [hasBit_and, Bool.and_eq_true] at hj
    have hmj : j = fa ∨ j = fb ∨ j = fc ∨ j = fd := by
      have hm := hj.2
      simp only [mask, hasBit_or, hasBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hm
      rcases hm with ((h | h) | h) | h
      · exact Or.inl (Fin.ext h.symm)
      · exact Or.inr (Or.inl (Fin.ext h.symm))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h.symm)))
      · exact Or.inr (Or.inr (Or.inr (Fin.ext h.symm)))
    have hvjD : (v j).1 ∈ D := by
      rcases hmj with rfl | rfl | rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hsj := hj.1
    dsimp only [step] at hsj
    simp only [hasBit_or, Bool.or_eq_true] at hsj
    have hbranch : ∀ (x : Fin 10) (mx : Nat),
        (∀ k : Fin 10, hasBit mx k.1 = true → x = k ∨ G.Adj (v x).1 (v k).1) →
        hasBit (if hasBit r x.1 then mx else 0) j.1 = true → ReachIn G D (v fa).1 (v j).1 := by
      intro x mx hmx hx
      by_cases hrx : hasBit r x.1 = true
      · rw [if_pos hrx] at hx
        rcases hmx j hx with rfl | hadj
        · exact hr x hrx
        · exact reachIn_step_nc10y (hr x hrx) hvjD hadj
      · rw [if_neg hrx] at hx; simp [hasBit] at hx
    rcases hsj with (((hrj | h1) | h2) | h3) | h4
    · exact hr j hrj
    · exact hbranch fa (ms fa) (hms fa) h1
    · exact hbranch fb (ms fb) (hms fb) h2
    · exact hbranch fc (ms fc) (hms fc) h3
    · exact hbranch fd (ms fd) (hms fd) h4
  have hr0 : ∀ j : Fin 10, hasBit (1 <<< a) j.1 = true → ReachIn G D (v fa).1 (v j).1 := by
    intro j hj
    rw [hasBit_two_pow, decide_eq_true_eq] at hj
    have heq : j = fa := Fin.ext hj.symm
    subst heq; exact reachIn_singleton_nc10y (Finset.mem_insert_self _ _)
  have hr3 := hstep_pres _ (hstep_pres _ (hstep_pres _ hr0))
  have hreach_all : ∀ x ∈ D, ReachIn G D (v fa).1 x := fun x hx => by
    have hfa_reach : ∀ j : Fin 10, j = fa ∨ j = fb ∨ j = fc ∨ j = fd → ReachIn G D (v fa).1 (v j).1 := by
      intro j hj
      apply hr3 j
      rw [hconn]
      simp only [hasBit_or, hasBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
      rcases hj with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inl (Or.inr rfl))
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hfa_reach fa (Or.inl rfl)
    · exact hfa_reach fb (Or.inr (Or.inl rfl))
    · exact hfa_reach fc (Or.inr (Or.inr (Or.inl rfl)))
    · exact hfa_reach fd (Or.inr (Or.inr (Or.inr rfl)))
  have hD_conn : IsConnectedSet G D := ⟨⟨(v fa).1, Finset.mem_insert_self _ _⟩, fun x hx y hy =>
    rIn_trans G D (rIn_symm G D (hreach_all x hx)) (hreach_all y hy)⟩
  exact ⟨D, hD_sub, hD_card, hD_conn, hD_hit, hD_dom⟩

/-! ## Part 3 — PathVec pattern builders & max-path structural lemmas -/

private def natV {W : Type*} {H : SimpleGraph W} {k : ℕ} (P : PathVec H k) (x : ℕ) : W :=
  if h : x ≤ k then P.f ⟨x, Nat.lt_succ_of_le h⟩ else P.f 0

private lemma natV_fin {W : Type*} {H : SimpleGraph W} {k : ℕ} (P : PathVec H k) (i : Fin (k + 1)) :
    natV P i.1 = P.f i := by
  simp only [natV, dif_pos (Nat.lt_succ_iff.mp i.2)]

private lemma pathVec_of_nat {W : Type*} {H : SimpleGraph W} {k : ℕ}
    (P : PathVec H k) (p : ℕ → ℕ)
    (hp_lt : ∀ i ≤ k, p i ≤ k)
    (hp_inj : ∀ i j, i ≤ k → j ≤ k → p i = p j → i = j)
    (hp_adj : ∀ i < k, H.Adj (natV P (p i)) (natV P (p (i + 1)))) :
    ∃ Q : PathVec H k, Q.f 0 = natV P (p 0) :=
  ⟨{ f := fun i => natV P (p i.1)
     inj := fun a b hab => by
       have ha : p a.1 ≤ k := hp_lt a.1 (Nat.lt_succ_iff.mp a.2)
       have hb : p b.1 ≤ k := hp_lt b.1 (Nat.lt_succ_iff.mp b.2)
       simp only [natV, dif_pos ha, dif_pos hb] at hab
       exact Fin.ext (hp_inj a.1 b.1 (Nat.lt_succ_iff.mp a.2) (Nat.lt_succ_iff.mp b.2)
         (congrArg Fin.val (P.inj hab)))
     adj := fun i => hp_adj i.1 i.2 }, rfl⟩

private lemma natV_adj_consec {W : Type*} {H : SimpleGraph W} {k : ℕ} (P : PathVec H k)
    {a b : ℕ} (ha : a ≤ k) (hb : b ≤ k) (h : a + 1 = b ∨ b + 1 = a) :
    H.Adj (natV P a) (natV P b) := by
  simp only [natV, dif_pos ha, dif_pos hb]
  rcases h with rfl | rfl
  · exact P.adj ⟨a, by omega⟩
  · exact (P.adj ⟨b, by omega⟩).symm

private lemma ham10_half {W : Type*} {H : SimpleGraph W}
    (P : PathVec H 9) (n0 n9 : Nat)
    (hn0 : ∀ j : Fin 10, hasBit n0 j.1 = true → H.Adj (P.f 0) (P.f j))
    (hn9 : ∀ j : Fin 10, hasBit n9 j.1 = true → H.Adj (P.f 9) (P.f j))
    (m : Fin 10) (hm1 : 1 ≤ m.1) (hm8 : m.1 ≤ 8)
    (hpat :
      hasBit n0 (m.1 + 1) = true ∨
      (hasBit n0 (m.1 - 1) = true ∧ ∃ b, 1 ≤ b ∧ b + 1 < m.1 ∧ hasBit n9 b = true) ∨
      (m.1 = 8 ∧ ∃ a, 3 ≤ a ∧ a ≤ 8 ∧ ∃ b, 1 ≤ b ∧ b + 1 < a ∧
        hasBit n0 a = true ∧ hasBit n9 b = true ∧ hasBit n9 (b + 1) = true) ∨
      (m.1 = 8 ∧ hasBit n0 8 = true ∧ hasBit n9 1 = true ∧
        ∃ a, 1 ≤ a ∧ a ≤ 7 ∧ hasBit n0 a = true ∧ hasBit n9 (a + 1) = true) ∨
      (hasBit n9 (m.1 + 1) = true ∧
        ∃ a, m.1 + 1 ≤ a ∧ a ≤ 7 ∧ hasBit n0 a = true ∧ hasBit n9 (a + 1) = true) ∨
      (m.1 ≤ 7 ∧ hasBit n0 8 = true ∧ hasBit n9 (m.1 + 1) = true)) :
    ∃ Q : PathVec H 9, Q.f 0 = P.f m := by
  have hadj0 : ∀ j < 10, hasBit n0 j = true → H.Adj (natV P 0) (natV P j) := fun j hj h => by
    have h0 : natV P 0 = P.f 0 := natV_fin P 0
    have hj' : natV P j = P.f ⟨j, hj⟩ := natV_fin P ⟨j, hj⟩
    rw [h0, hj']; exact hn0 ⟨j, hj⟩ h
  have hadj9 : ∀ j < 10, hasBit n9 j = true → H.Adj (natV P 9) (natV P j) := fun j hj h => by
    have h9 : natV P 9 = P.f 9 := natV_fin P 9
    have hj' : natV P j = P.f ⟨j, hj⟩ := natV_fin P ⟨j, hj⟩
    rw [h9, hj']; exact hn9 ⟨j, hj⟩ h
  rcases hpat with h1 | h3 | h5 | h7 | h9 | h11
  · let p : ℕ → ℕ := fun i => if i ≤ m.1 then m.1 - i else i
    obtain ⟨Q, hQ⟩ := pathVec_of_nat P p (fun i hi => by dsimp [p]; split_ifs <;> omega)
      (fun a b ha hb hab => by dsimp [p] at hab; split_ifs at hab <;> omega)
      (fun i hi => by
        dsimp only [p]; split_ifs <;> first
        | contradiction
        | omega
        | exact natV_adj_consec P (by omega) (by omega) (Or.inl (by omega))
        | exact natV_adj_consec P (by omega) (by omega) (Or.inr (by omega))
        | (convert hadj0 (m.1 + 1) (by omega) h1 using 2 <;> omega))
    refine ⟨Q, ?_⟩; rw [hQ]; dsimp only [p]; simp [natV_fin]
  · obtain ⟨hm0, b, hb1, hbm, hbn9⟩ := h3
    let t1 := 9 - m.1; let t2 := t1 + 1 + b
    let p : ℕ → ℕ := fun i =>
      if i ≤ t1 then m.1 + i else if i ≤ t2 then t2 - i else 10 + b - i
    obtain ⟨Q, hQ⟩ := pathVec_of_nat P p (fun i hi => by dsimp [p, t1, t2]; split_ifs <;> omega)
      (fun a b' ha hb hab => by dsimp [p, t1, t2] at hab; split_ifs at hab <;> omega)
      (fun i hi => by
        dsimp only [p, t1, t2]; split_ifs <;> first
        | contradiction
        | omega
        | exact natV_adj_consec P (by omega) (by omega) (Or.inl (by omega))
        | exact natV_adj_consec P (by omega) (by omega) (Or.inr (by omega))
        | (convert hadj9 b (by omega) hbn9 using 2 <;> omega)
        | (convert hadj0 (m.1 - 1) (by omega) hm0 using 2 <;> omega))
    refine ⟨Q, ?_⟩; rw [hQ]; dsimp only [p]; simp [t1, natV_fin]
  · obtain ⟨hm8', a, ha3, ha8, b, hb1, hba, han0, hbn9, hb1n9⟩ := h5
    let t1 := 8 - a; let t2 := t1 + 1 + b
    let p : ℕ → ℕ := fun i =>
      if i ≤ t1 then 8 - i else if i ≤ t2 then i - (t1 + 1) else if i = t2 + 1 then 9 else i + a - 10
    obtain ⟨Q, hQ⟩ := pathVec_of_nat P p (fun i hi => by dsimp [p, t1, t2]; split_ifs <;> omega)
      (fun x y hx hy hxy => by dsimp [p, t1, t2] at hxy; split_ifs at hxy <;> omega)
      (fun i hi => by
        dsimp only [p, t1, t2]; split_ifs <;> first
        | contradiction
        | omega
        | exact natV_adj_consec P (by omega) (by omega) (Or.inl (by omega))
        | exact natV_adj_consec P (by omega) (by omega) (Or.inr (by omega))
        | (convert (hadj0 a (by omega) han0).symm using 2 <;> omega)
        | (convert (hadj9 b (by omega) hbn9).symm using 2 <;> omega)
        | (convert hadj9 (b + 1) (by omega) hb1n9 using 2 <;> omega))
    refine ⟨Q, ?_⟩; rw [hQ]; dsimp only [p]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    rw [natV, dif_pos (by omega)]; exact congrArg P.f (Fin.ext (by simp; omega))
  · obtain ⟨hm8', h8n0, h1n9, a, ha1, ha7, han0, ha1n9⟩ := h7
    let p : ℕ → ℕ := fun i =>
      if i = 0 then 8 else if i = 1 then 0 else if i ≤ a + 1 then a + 2 - i else if i = a + 2 then 9 else i - 2
    obtain ⟨Q, hQ⟩ := pathVec_of_nat P p (fun i hi => by dsimp [p]; split_ifs <;> omega)
      (fun x y hx hy hxy => by dsimp [p] at hxy; split_ifs at hxy <;> omega)
      (fun i hi => by
        dsimp only [p]; split_ifs <;> first
        | contradiction
        | omega
        | exact (hadj0 8 (by omega) h8n0).symm
        | (convert hadj0 a (by omega) han0 using 2 <;> omega)
        | exact natV_adj_consec P (by omega) (by omega) (Or.inl (by omega))
        | exact natV_adj_consec P (by omega) (by omega) (Or.inr (by omega))
        | (convert (hadj9 1 (by omega) h1n9).symm using 2 <;> omega)
        | (convert hadj9 (a + 1) (by omega) ha1n9 using 2 <;> omega))
    refine ⟨Q, ?_⟩; rw [hQ]; dsimp only [p]
    simp only [↓reduceIte]
    rw [natV, dif_pos (by omega)]; exact congrArg P.f (Fin.ext (by simp; omega))
  · obtain ⟨hm1n9, a, hma, ha7, han0, ha1n9⟩ := h9
    let p : ℕ → ℕ := fun i =>
      if i ≤ m.1 then m.1 - i else if i ≤ a then a + m.1 + 1 - i else if i = a + 1 then 9 else i - 1
    obtain ⟨Q, hQ⟩ := pathVec_of_nat P p (fun i hi => by dsimp [p]; split_ifs <;> omega)
      (fun x y hx hy hxy => by dsimp [p] at hxy; split_ifs at hxy <;> omega)
      (fun i hi => by
        dsimp only [p]; split_ifs <;> first
        | contradiction
        | omega
        | exact natV_adj_consec P (by omega) (by omega) (Or.inl (by omega))
        | exact natV_adj_consec P (by omega) (by omega) (Or.inr (by omega))
        | (convert hadj0 a (by omega) han0 using 2 <;> omega)
        | (convert (hadj9 (m.1 + 1) (by omega) hm1n9).symm using 2 <;> omega)
        | (convert hadj9 (a + 1) (by omega) ha1n9 using 2 <;> omega))
    refine ⟨Q, ?_⟩; rw [hQ]; dsimp only [p]; simp [natV_fin]
  · obtain ⟨hm7'', h8n0, hm1n9⟩ := h11
    let p : ℕ → ℕ := fun i =>
      if i ≤ m.1 then m.1 - i else if i ≤ 8 then 8 + m.1 + 1 - i else 9
    obtain ⟨Q, hQ⟩ := pathVec_of_nat P p (fun i hi => by dsimp [p]; split_ifs <;> omega)
      (fun x y hx hy hxy => by dsimp [p] at hxy; split_ifs at hxy <;> omega)
      (fun i hi => by
        dsimp only [p]; split_ifs <;> first
        | contradiction
        | omega
        | exact natV_adj_consec P (by omega) (by omega) (Or.inr (by omega))
        | (convert hadj0 8 (by omega) h8n0 using 2 <;> omega)
        | (convert (hadj9 (m.1 + 1) (by omega) hm1n9).symm using 2 <;> omega))
    refine ⟨Q, ?_⟩; rw [hQ]; dsimp only [p]; simp [natV_fin]

private lemma ham10_of_pat109 {W : Type*} {H : SimpleGraph W}
    (P : PathVec H 9) (n0 n9 : Nat)
    (hn0 : ∀ j : Fin 10, hasBit n0 j.1 = true → H.Adj (P.f 0) (P.f j))
    (hn9 : ∀ j : Fin 10, hasBit n9 j.1 = true → H.Adj (P.f 9) (P.f j))
    (hn0_0 : hasBit n0 0 = false) (hn9_9 : hasBit n9 9 = false)
    (m : Fin 10) (hm1 : 1 ≤ m.1) (hm8 : m.1 ≤ 8)
    (hpat : pat109 n0 n9 m.1 = true) :
    ∃ Q : PathVec H 9, Q.f 0 = P.f m := by
  let n0' := maskOf 10 (fun j => hasBit n9 (9 - j))
  let n9' := maskOf 10 (fun j => hasBit n0 (9 - j))
  have h0' : ∀ j : Fin 10, hasBit n0' j.1 = true → H.Adj (P.reverse.f 0) (P.reverse.f j) := fun j hj => by
    rw [hasBit_maskOf j.2] at hj
    have h0e : P.reverse.f 0 = P.f 9 := by simp [PathVec.reverse, Fin.rev]
    have hje : P.reverse.f j = P.f ⟨9 - j.1, by omega⟩ := congrArg P.f (Fin.ext (by simp [Fin.rev]))
    rw [h0e, hje]; exact hn9 ⟨9 - j.1, by omega⟩ hj
  have h9' : ∀ j : Fin 10, hasBit n9' j.1 = true → H.Adj (P.reverse.f 9) (P.reverse.f j) := fun j hj => by
    rw [hasBit_maskOf j.2] at hj
    have h9e : P.reverse.f 9 = P.f 0 := by simp [PathVec.reverse, Fin.rev]
    have hje : P.reverse.f j = P.f ⟨9 - j.1, by omega⟩ := congrArg P.f (Fin.ext (by simp [Fin.rev]))
    rw [h9e, hje]; exact hn0 ⟨9 - j.1, by omega⟩ hj
  have hrev_m : P.reverse.f m.rev = P.f m := congrArg P.f (Fin.ext (by simp [Fin.rev]; omega))
  dsimp only [pat109] at hpat
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq, ge_iff_le, and_assoc, or_assoc] at hpat
  rcases hpat with h1 | h2 | ⟨h3a, b, hbm_lt, hb1, hbm, hbn9⟩ | ⟨h4a, a, ha9, hma, han0⟩ |
    ⟨hm8', a, ha8, ha3, han0, b, hba, hb1, hba2, hbn9, hb1n9⟩ |
    ⟨hm1', b, hb7, hb1, hbn9, a, ha9, ha2, ha1n0, han0⟩ |
    ⟨hm8', h8n0, h1n9, a, ha8, ha2, han0, ha1n9⟩ |
    ⟨hm1', h8n0, h1n9, a, ha8, ha2, han0, ha1n9⟩ |
    ⟨h9a, a, ha8, hma, han0, ha1n9⟩ |
    ⟨h10a, b, hbm_lt, hb2, hbn9, hb1n0⟩ | ⟨h8n0, hm1n9⟩ | ⟨h1n9, hm1n0⟩
  · exact ham10_half P n0 n9 hn0 hn9 m hm1 hm8 (Or.inl h1)
  · obtain ⟨Q, hQ⟩ := ham10_half P.reverse n0' n9' h0' h9' m.rev (by simp [Fin.rev]; omega) (by simp [Fin.rev]; omega)
      (Or.inl (by rw [hasBit_maskOf (by simp [Fin.rev]; omega)]; simp [Fin.rev]; simpa [show 8 - (9 - m.1) = m.1 - 1 by omega] using h2))
    exact ⟨Q, by rw [hQ, hrev_m]⟩
  · exact ham10_half P n0 n9 hn0 hn9 m hm1 hm8 (Or.inr (Or.inl ⟨h3a, b, hb1, hbm, hbn9⟩))
  · obtain ⟨Q, hQ⟩ := ham10_half P.reverse n0' n9' h0' h9' m.rev (by simp [Fin.rev]; omega) (by simp [Fin.rev]; omega)
      (Or.inr (Or.inl ⟨by rw [hasBit_maskOf (by simp [Fin.rev]; omega)]; simp [Fin.rev]; simpa [show 9 - (9 - m.1 - 1) = m.1 + 1 by omega] using h4a,
        9 - a, by omega, by simp [Fin.rev]; omega, by rw [hasBit_maskOf (by omega)]; simpa [show 9 - (9 - a) = a by omega] using han0⟩))
    exact ⟨Q, by rw [hQ, hrev_m]⟩
  · exact ham10_half P n0 n9 hn0 hn9 m hm1 hm8 (Or.inr (Or.inr (Or.inl ⟨hm8', a, ha3, by omega, b, hb1, hba2, han0, hbn9, hb1n9⟩)))
  · obtain ⟨Q, hQ⟩ := ham10_half P.reverse n0' n9' h0' h9' m.rev (by simp [Fin.rev]; omega) (by simp [Fin.rev]; omega)
      (Or.inr (Or.inr (Or.inl ⟨by simp [Fin.rev, hm1'], 9 - b, by omega, by omega, 9 - a, by omega, by omega,
        by rw [hasBit_maskOf (by omega)]; simpa [show 9 - (9 - b) = b by omega] using hbn9,
        by rw [hasBit_maskOf (by omega)]; simpa [show 9 - (9 - a) = a by omega] using han0,
        by rw [hasBit_maskOf (by omega)]; simpa [show 9 - (9 - a + 1) = a - 1 by omega] using ha1n0⟩)))
    exact ⟨Q, by rw [hQ, hrev_m]⟩
  · exact ham10_half P n0 n9 hn0 hn9 m hm1 hm8 (Or.inr (Or.inr (Or.inr (Or.inl ⟨hm8', h8n0, h1n9, a, by omega, by omega, han0, ha1n9⟩))))
  · obtain ⟨Q, hQ⟩ := ham10_half P.reverse n0' n9' h0' h9' m.rev (by simp [Fin.rev]; omega) (by simp [Fin.rev]; omega)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [Fin.rev, hm1'],
        by rw [hasBit_maskOf (by omega)]; exact h1n9,
        by rw [hasBit_maskOf (by omega)]; exact h8n0,
        8 - a, by omega, by omega,
        by rw [hasBit_maskOf (by omega)]; simpa [show 9 - (8 - a) = a + 1 by omega] using ha1n9,
        by rw [hasBit_maskOf (by omega)]; simpa [show 9 - (8 - a + 1) = a by omega] using han0⟩))))
    exact ⟨Q, by rw [hQ, hrev_m]⟩
  · exact ham10_half P n0 n9 hn0 hn9 m hm1 hm8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h9a, a, hma, by omega, han0, ha1n9⟩)))))
  · obtain ⟨Q, hQ⟩ := ham10_half P.reverse n0' n9' h0' h9' m.rev (by simp [Fin.rev]; omega) (by simp [Fin.rev]; omega)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hasBit_maskOf (by simp [Fin.rev]; omega)]; simp [Fin.rev]; simpa [show 8 - (9 - m.1) = m.1 - 1 by omega] using h10a,
        9 - b, by simp [Fin.rev]; omega, by omega,
        by rw [hasBit_maskOf (by omega)]; simpa [show 9 - (9 - b) = b by omega] using hbn9,
        by rw [hasBit_maskOf (by omega)]; simpa [show 9 - (9 - b + 1) = b - 1 by omega] using hb1n0⟩)))))
    exact ⟨Q, by rw [hQ, hrev_m]⟩
  · have hm7'' : m.1 ≤ 7 := by
      by_contra h; have heq : m.1 + 1 = 9 := by omega
      rw [heq, hn9_9] at hm1n9; cases hm1n9
    exact ham10_half P n0 n9 hn0 hn9 m hm1 hm8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hm7'', h8n0, hm1n9⟩)))))
  · have hm2'' : 2 ≤ m.1 := by
      by_contra h; have heq : m.1 - 1 = 0 := by omega
      rw [heq, hn0_0] at hm1n0; cases hm1n0
    obtain ⟨Q, hQ⟩ := ham10_half P.reverse n0' n9' h0' h9' m.rev (by simp [Fin.rev]; omega) (by simp [Fin.rev]; omega)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [Fin.rev]; omega,
        by rw [hasBit_maskOf (by omega)]; exact h1n9,
        by rw [hasBit_maskOf (by simp [Fin.rev]; omega)]; simp [Fin.rev]; simpa [show 8 - (9 - m.1) = m.1 - 1 by omega] using hm1n0⟩)))))
    exact ⟨Q, by rw [hQ, hrev_m]⟩

private lemma ham9_half {W : Type*} {H : SimpleGraph W}
    (P : PathVec H 8) (n0 n8 : Nat)
    (hn0 : ∀ j : Fin 9, hasBit n0 j.1 = true → H.Adj (P.f 0) (P.f j))
    (hn8 : ∀ j : Fin 9, hasBit n8 j.1 = true → H.Adj (P.f 8) (P.f j))
    (m : Fin 9) (hm1 : 1 ≤ m.1) (hm7 : m.1 ≤ 7)
    (hpat :
      hasBit n0 (m.1 + 1) = true ∨
      (hasBit n0 (m.1 - 1) = true ∧ ∃ b, 1 ≤ b ∧ b + 1 < m.1 ∧ hasBit n8 b = true) ∨
      (m.1 = 7 ∧ ∃ a, 3 ≤ a ∧ a ≤ 7 ∧ ∃ b, 1 ≤ b ∧ b + 1 < a ∧
        hasBit n0 a = true ∧ hasBit n8 b = true ∧ hasBit n8 (b + 1) = true) ∨
      (m.1 = 7 ∧ hasBit n0 7 = true ∧ hasBit n8 1 = true ∧
        ∃ a, 1 ≤ a ∧ a ≤ 6 ∧ hasBit n0 a = true ∧ hasBit n8 (a + 1) = true) ∨
      (hasBit n8 (m.1 + 1) = true ∧
        ∃ a, m.1 + 1 ≤ a ∧ a ≤ 6 ∧ hasBit n0 a = true ∧ hasBit n8 (a + 1) = true) ∨
      (m.1 ≤ 6 ∧ hasBit n0 7 = true ∧ hasBit n8 (m.1 + 1) = true)) :
    ∃ Q : PathVec H 8, Q.f 0 = P.f m := by
  have hadj0 : ∀ j < 9, hasBit n0 j = true → H.Adj (natV P 0) (natV P j) := fun j hj h => by
    have h0 : natV P 0 = P.f 0 := natV_fin P 0
    have hj' : natV P j = P.f ⟨j, hj⟩ := natV_fin P ⟨j, hj⟩
    rw [h0, hj']; exact hn0 ⟨j, hj⟩ h
  have hadj8 : ∀ j < 9, hasBit n8 j = true → H.Adj (natV P 8) (natV P j) := fun j hj h => by
    have h8 : natV P 8 = P.f 8 := natV_fin P 8
    have hj' : natV P j = P.f ⟨j, hj⟩ := natV_fin P ⟨j, hj⟩
    rw [h8, hj']; exact hn8 ⟨j, hj⟩ h
  rcases hpat with h1 | h3 | h5 | h7 | h9 | h11
  · let p : ℕ → ℕ := fun i => if i ≤ m.1 then m.1 - i else i
    obtain ⟨Q, hQ⟩ := pathVec_of_nat P p (fun i hi => by dsimp [p]; split_ifs <;> omega)
      (fun a b ha hb hab => by dsimp [p] at hab; split_ifs at hab <;> omega)
      (fun i hi => by
        dsimp only [p]; split_ifs <;> first
        | contradiction
        | omega
        | exact natV_adj_consec P (by omega) (by omega) (Or.inl (by omega))
        | exact natV_adj_consec P (by omega) (by omega) (Or.inr (by omega))
        | (convert hadj0 (m.1 + 1) (by omega) h1 using 2 <;> omega))
    refine ⟨Q, ?_⟩; rw [hQ]; dsimp only [p]; simp [natV_fin]
  · obtain ⟨hm0, b, hb1, hbm, hbn8⟩ := h3
    let t1 := 8 - m.1; let t2 := t1 + 1 + b
    let p : ℕ → ℕ := fun i =>
      if i ≤ t1 then m.1 + i else if i ≤ t2 then t2 - i else 9 + b - i
    obtain ⟨Q, hQ⟩ := pathVec_of_nat P p (fun i hi => by dsimp [p, t1, t2]; split_ifs <;> omega)
      (fun a b' ha hb hab => by dsimp [p, t1, t2] at hab; split_ifs at hab <;> omega)
      (fun i hi => by
        dsimp only [p, t1, t2]; split_ifs <;> first
        | contradiction
        | omega
        | exact natV_adj_consec P (by omega) (by omega) (Or.inl (by omega))
        | exact natV_adj_consec P (by omega) (by omega) (Or.inr (by omega))
        | (convert hadj8 b (by omega) hbn8 using 2 <;> omega)
        | (convert hadj0 (m.1 - 1) (by omega) hm0 using 2 <;> omega))
    refine ⟨Q, ?_⟩; rw [hQ]; dsimp only [p]; simp [t1, natV_fin]
  · obtain ⟨hm7', a, ha3, ha7, b, hb1, hba, han0, hbn8, hb1n8⟩ := h5
    let t1 := 7 - a; let t2 := t1 + 1 + b
    let p : ℕ → ℕ := fun i =>
      if i ≤ t1 then 7 - i else if i ≤ t2 then i - (t1 + 1) else if i = t2 + 1 then 8 else i + a - 9
    obtain ⟨Q, hQ⟩ := pathVec_of_nat P p (fun i hi => by dsimp [p, t1, t2]; split_ifs <;> omega)
      (fun x y hx hy hxy => by dsimp [p, t1, t2] at hxy; split_ifs at hxy <;> omega)
      (fun i hi => by
        dsimp only [p, t1, t2]; split_ifs <;> first
        | contradiction
        | omega
        | exact natV_adj_consec P (by omega) (by omega) (Or.inl (by omega))
        | exact natV_adj_consec P (by omega) (by omega) (Or.inr (by omega))
        | (convert (hadj0 a (by omega) han0).symm using 2 <;> omega)
        | (convert (hadj8 b (by omega) hbn8).symm using 2 <;> omega)
        | (convert hadj8 (b + 1) (by omega) hb1n8 using 2 <;> omega))
    refine ⟨Q, ?_⟩; rw [hQ]; dsimp only [p]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    rw [natV, dif_pos (by omega)]; exact congrArg P.f (Fin.ext (by simp; omega))
  · obtain ⟨hm7', h7n0, h1n8, a, ha1, ha6, han0, ha1n8⟩ := h7
    let p : ℕ → ℕ := fun i =>
      if i = 0 then 7 else if i = 1 then 0 else if i ≤ a + 1 then a + 2 - i else if i = a + 2 then 8 else i - 2
    obtain ⟨Q, hQ⟩ := pathVec_of_nat P p (fun i hi => by dsimp [p]; split_ifs <;> omega)
      (fun x y hx hy hxy => by dsimp [p] at hxy; split_ifs at hxy <;> omega)
      (fun i hi => by
        dsimp only [p]; split_ifs <;> first
        | contradiction
        | omega
        | exact (hadj0 7 (by omega) h7n0).symm
        | (convert hadj0 a (by omega) han0 using 2 <;> omega)
        | exact natV_adj_consec P (by omega) (by omega) (Or.inl (by omega))
        | exact natV_adj_consec P (by omega) (by omega) (Or.inr (by omega))
        | (convert (hadj8 1 (by omega) h1n8).symm using 2 <;> omega)
        | (convert hadj8 (a + 1) (by omega) ha1n8 using 2 <;> omega))
    refine ⟨Q, ?_⟩; rw [hQ]; dsimp only [p]
    simp only [↓reduceIte]
    rw [natV, dif_pos (by omega)]; exact congrArg P.f (Fin.ext (by simp; omega))
  · obtain ⟨hm1n8, a, hma, ha6, han0, ha1n8⟩ := h9
    let p : ℕ → ℕ := fun i =>
      if i ≤ m.1 then m.1 - i else if i ≤ a then a + m.1 + 1 - i else if i = a + 1 then 8 else i - 1
    obtain ⟨Q, hQ⟩ := pathVec_of_nat P p (fun i hi => by dsimp [p]; split_ifs <;> omega)
      (fun x y hx hy hxy => by dsimp [p] at hxy; split_ifs at hxy <;> omega)
      (fun i hi => by
        dsimp only [p]; split_ifs <;> first
        | contradiction
        | omega
        | exact natV_adj_consec P (by omega) (by omega) (Or.inl (by omega))
        | exact natV_adj_consec P (by omega) (by omega) (Or.inr (by omega))
        | (convert hadj0 a (by omega) han0 using 2 <;> omega)
        | (convert (hadj8 (m.1 + 1) (by omega) hm1n8).symm using 2 <;> omega)
        | (convert hadj8 (a + 1) (by omega) ha1n8 using 2 <;> omega))
    refine ⟨Q, ?_⟩; rw [hQ]; dsimp only [p]; simp [natV_fin]
  · obtain ⟨hm6'', h7n0, hm1n8⟩ := h11
    let p : ℕ → ℕ := fun i =>
      if i ≤ m.1 then m.1 - i else if i ≤ 7 then 7 + m.1 + 1 - i else 8
    obtain ⟨Q, hQ⟩ := pathVec_of_nat P p (fun i hi => by dsimp [p]; split_ifs <;> omega)
      (fun x y hx hy hxy => by dsimp [p] at hxy; split_ifs at hxy <;> omega)
      (fun i hi => by
        dsimp only [p]; split_ifs <;> first
        | contradiction
        | omega
        | exact natV_adj_consec P (by omega) (by omega) (Or.inr (by omega))
        | (convert hadj0 7 (by omega) h7n0 using 2 <;> omega)
        | (convert (hadj8 (m.1 + 1) (by omega) hm1n8).symm using 2 <;> omega))
    refine ⟨Q, ?_⟩; rw [hQ]; dsimp only [p]; simp [natV_fin]

private lemma ham9_of_pat98 {W : Type*} {H : SimpleGraph W}
    (P : PathVec H 8) (n0 n8 : Nat)
    (hn0 : ∀ j : Fin 9, hasBit n0 j.1 = true → H.Adj (P.f 0) (P.f j))
    (hn8 : ∀ j : Fin 9, hasBit n8 j.1 = true → H.Adj (P.f 8) (P.f j))
    (hn0_0 : hasBit n0 0 = false) (hn8_8 : hasBit n8 8 = false)
    (m : Fin 9) (hm1 : 1 ≤ m.1) (hm7 : m.1 ≤ 7)
    (hpat : pat98 n0 n8 m.1 = true) :
    ∃ Q : PathVec H 8, Q.f 0 = P.f m := by
  let n0' := maskOf 9 (fun j => hasBit n8 (8 - j))
  let n8' := maskOf 9 (fun j => hasBit n0 (8 - j))
  have h0' : ∀ j : Fin 9, hasBit n0' j.1 = true → H.Adj (P.reverse.f 0) (P.reverse.f j) := fun j hj => by
    rw [hasBit_maskOf j.2] at hj
    have h0e : P.reverse.f 0 = P.f 8 := by simp [PathVec.reverse, Fin.rev]
    have hje : P.reverse.f j = P.f ⟨8 - j.1, by omega⟩ := congrArg P.f (Fin.ext (by simp [Fin.rev]))
    rw [h0e, hje]; exact hn8 ⟨8 - j.1, by omega⟩ hj
  have h8' : ∀ j : Fin 9, hasBit n8' j.1 = true → H.Adj (P.reverse.f 8) (P.reverse.f j) := fun j hj => by
    rw [hasBit_maskOf j.2] at hj
    have h8e : P.reverse.f 8 = P.f 0 := by simp [PathVec.reverse, Fin.rev]
    have hje : P.reverse.f j = P.f ⟨8 - j.1, by omega⟩ := congrArg P.f (Fin.ext (by simp [Fin.rev]))
    rw [h8e, hje]; exact hn0 ⟨8 - j.1, by omega⟩ hj
  have hrev_m : P.reverse.f m.rev = P.f m := congrArg P.f (Fin.ext (by simp [Fin.rev]; omega))
  dsimp only [pat98] at hpat
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq, ge_iff_le, and_assoc, or_assoc] at hpat
  rcases hpat with h1 | h2 | ⟨h3a, b, hbm_lt, hb1, hbm, hbn8⟩ | ⟨h4a, a, ha8, hma, han0⟩ |
    ⟨hm7', a, ha7, ha3, han0, b, hba, hb1, hba2, hbn8, hb1n8⟩ |
    ⟨hm1', b, hb6, hb1, hbn8, a, ha8, ha2, ha1n0, han0⟩ |
    ⟨hm7', h7n0, h1n8, a, ha7, ha2, han0, ha1n8⟩ |
    ⟨hm1', h7n0, h1n8, a, ha7, ha2, han0, ha1n8⟩ |
    ⟨h9a, a, ha7, hma, han0, ha1n8⟩ |
    ⟨h10a, b, hbm_lt, hb2, hbn8, hb1n0⟩ | ⟨h7n0, hm1n8⟩ | ⟨h1n8, hm1n0⟩
  · exact ham9_half P n0 n8 hn0 hn8 m hm1 hm7 (Or.inl h1)
  · obtain ⟨Q, hQ⟩ := ham9_half P.reverse n0' n8' h0' h8' m.rev (by simp [Fin.rev]; omega) (by simp [Fin.rev]; omega)
      (Or.inl (by rw [hasBit_maskOf (by simp [Fin.rev]; omega)]; simp [Fin.rev]; simpa [show 7 - (8 - m.1) = m.1 - 1 by omega] using h2))
    exact ⟨Q, by rw [hQ, hrev_m]⟩
  · exact ham9_half P n0 n8 hn0 hn8 m hm1 hm7 (Or.inr (Or.inl ⟨h3a, b, hb1, hbm, hbn8⟩))
  · obtain ⟨Q, hQ⟩ := ham9_half P.reverse n0' n8' h0' h8' m.rev (by simp [Fin.rev]; omega) (by simp [Fin.rev]; omega)
      (Or.inr (Or.inl ⟨by rw [hasBit_maskOf (by simp [Fin.rev]; omega)]; simp [Fin.rev]; simpa [show 8 - (8 - m.1 - 1) = m.1 + 1 by omega] using h4a,
        8 - a, by omega, by simp [Fin.rev]; omega, by rw [hasBit_maskOf (by omega)]; simpa [show 8 - (8 - a) = a by omega] using han0⟩))
    exact ⟨Q, by rw [hQ, hrev_m]⟩
  · exact ham9_half P n0 n8 hn0 hn8 m hm1 hm7 (Or.inr (Or.inr (Or.inl ⟨hm7', a, ha3, by omega, b, hb1, hba2, han0, hbn8, hb1n8⟩)))
  · obtain ⟨Q, hQ⟩ := ham9_half P.reverse n0' n8' h0' h8' m.rev (by simp [Fin.rev]; omega) (by simp [Fin.rev]; omega)
      (Or.inr (Or.inr (Or.inl ⟨by simp [Fin.rev, hm1'], 8 - b, by omega, by omega, 8 - a, by omega, by omega,
        by rw [hasBit_maskOf (by omega)]; simpa [show 8 - (8 - b) = b by omega] using hbn8,
        by rw [hasBit_maskOf (by omega)]; simpa [show 8 - (8 - a) = a by omega] using han0,
        by rw [hasBit_maskOf (by omega)]; simpa [show 8 - (8 - a + 1) = a - 1 by omega] using ha1n0⟩)))
    exact ⟨Q, by rw [hQ, hrev_m]⟩
  · exact ham9_half P n0 n8 hn0 hn8 m hm1 hm7 (Or.inr (Or.inr (Or.inr (Or.inl ⟨hm7', h7n0, h1n8, a, by omega, by omega, han0, ha1n8⟩))))
  · obtain ⟨Q, hQ⟩ := ham9_half P.reverse n0' n8' h0' h8' m.rev (by simp [Fin.rev]; omega) (by simp [Fin.rev]; omega)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [Fin.rev, hm1'],
        by rw [hasBit_maskOf (by omega)]; exact h1n8,
        by rw [hasBit_maskOf (by omega)]; exact h7n0,
        7 - a, by omega, by omega,
        by rw [hasBit_maskOf (by omega)]; simpa [show 8 - (7 - a) = a + 1 by omega] using ha1n8,
        by rw [hasBit_maskOf (by omega)]; simpa [show 8 - (7 - a + 1) = a by omega] using han0⟩))))
    exact ⟨Q, by rw [hQ, hrev_m]⟩
  · exact ham9_half P n0 n8 hn0 hn8 m hm1 hm7 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h9a, a, hma, by omega, han0, ha1n8⟩)))))
  · obtain ⟨Q, hQ⟩ := ham9_half P.reverse n0' n8' h0' h8' m.rev (by simp [Fin.rev]; omega) (by simp [Fin.rev]; omega)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hasBit_maskOf (by simp [Fin.rev]; omega)]; simp [Fin.rev]; simpa [show 7 - (8 - m.1) = m.1 - 1 by omega] using h10a,
        8 - b, by simp [Fin.rev]; omega, by omega,
        by rw [hasBit_maskOf (by omega)]; simpa [show 8 - (8 - b) = b by omega] using hbn8,
        by rw [hasBit_maskOf (by omega)]; simpa [show 8 - (8 - b + 1) = b - 1 by omega] using hb1n0⟩)))))
    exact ⟨Q, by rw [hQ, hrev_m]⟩
  · have hm6'' : m.1 ≤ 6 := by
      by_contra h; have heq : m.1 + 1 = 8 := by omega
      rw [heq, hn8_8] at hm1n8; cases hm1n8
    exact ham9_half P n0 n8 hn0 hn8 m hm1 hm7 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hm6'', h7n0, hm1n8⟩)))))
  · have hm2'' : 2 ≤ m.1 := by
      by_contra h; have heq : m.1 - 1 = 0 := by omega
      rw [heq, hn0_0] at hm1n0; cases hm1n0
    obtain ⟨Q, hQ⟩ := ham9_half P.reverse n0' n8' h0' h8' m.rev (by simp [Fin.rev]; omega) (by simp [Fin.rev]; omega)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [Fin.rev]; omega,
        by rw [hasBit_maskOf (by omega)]; exact h1n8,
        by rw [hasBit_maskOf (by simp [Fin.rev]; omega)]; simp [Fin.rev]; simpa [show 7 - (8 - m.1) = m.1 - 1 by omega] using hm1n0⟩)))))
    exact ⟨Q, by rw [hQ, hrev_m]⟩

/-! ## Part 4 — Independent-set bitmask lemmas & max-path structural lemmas -/

private theorem dec_indep5_ge1 : allMask 5 (fun m =>
    let n := m <<< 1
    let deg := (List.range 6).countP (hasBit n)
    let indep := !(List.range 5).any (fun i => i >= 1 && hasBit n i && hasBit n (i + 1))
    if 1 ≤ deg && indep then indep5_ge1.contains n else true) = true := by decide

private theorem dec_indep5_ge2 : allMask 5 (fun m =>
    let n := m <<< 1
    let deg := (List.range 6).countP (hasBit n)
    let indep := !(List.range 5).any (fun i => i >= 1 && hasBit n i && hasBit n (i + 1))
    if 2 ≤ deg && indep then indep5_ge2.contains n else true) = true := by decide

private theorem dec_indep5_ge3 : allMask 5 (fun m =>
    let n := m <<< 1
    let deg := (List.range 6).countP (hasBit n)
    let indep := !(List.range 5).any (fun i => i >= 1 && hasBit n i && hasBit n (i + 1))
    if 3 ≤ deg && indep then n == 42 else true) = true := by decide

private theorem dec_indep6_ge2 : allMask 6 (fun m =>
    let n := m <<< 1
    let deg := (List.range 7).countP (hasBit n)
    let indep := !(List.range 6).any (fun i => i >= 1 && hasBit n i && hasBit n (i + 1))
    if 2 ≤ deg && indep then indep6_ge2.contains n else true) = true := by decide

private theorem dec_indep6_ge3 : allMask 6 (fun m =>
    let n := m <<< 1
    let deg := (List.range 7).countP (hasBit n)
    let indep := !(List.range 6).any (fun i => i >= 1 && hasBit n i && hasBit n (i + 1))
    if 3 ≤ deg && indep then indep6_ge3.contains n else true) = true := by decide

private theorem dec_indep7_ge3 : allMask 7 (fun m =>
    let n := m <<< 1
    let deg := (List.range 8).countP (hasBit n)
    let indep := !(List.range 7).any (fun i => i >= 1 && hasBit n i && hasBit n (i + 1))
    if 3 ≤ deg && indep then indep7_ge3.contains n else true) = true := by decide

lemma induce_deg_eq_inter_nc10y (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u : (C : Set V)) :
    (G.induce (C : Set V)).degree u = (C ∩ G.neighborFinset u.1).card := by
  let H := G.induce (C : Set V)
  rw [← H.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
  · intro w hw
    exact mem_inter.mpr ⟨w.2, (G.mem_neighborFinset u.1 w.1).mpr ((H.mem_neighborFinset u w).mp hw)⟩
  · intro w1 _ w2 _ h; exact Subtype.ext h
  · intro y hy
    exact ⟨⟨y, (mem_inter.mp hy).1⟩, (H.mem_neighborFinset u ⟨y, (mem_inter.mp hy).1⟩).mpr
      ((G.mem_neighborFinset u.1 y).mp (mem_inter.mp hy).2), rfl⟩

private lemma max_path_len_ge6_nc10y {G : SimpleGraph V} [DecidableRel G.Adj]
    (Y : Finset V) (hY8 : 8 ≤ Y.card)
    (hYconn : (G.induce (Y : Set V)).Connected)
    (hYdeg3 : ∀ y ∈ Y, 3 ≤ (Y ∩ G.neighborFinset y).card)
    {k : ℕ} (P : PathVec (G.induce (Y : Set V)) k)
    (hmax : ∀ k', PathVec (G.induce (Y : Set V)) k' → k' ≤ k) :
    6 ≤ k := by
  let H := G.induce (Y : Set V)
  have hcardY : Fintype.card (Y : Set V) = Y.card := Fintype.card_coe Y
  have hdeg3 : ∀ v : (Y : Set V), 3 ≤ H.degree v := fun v => by
    rw [induce_deg_eq_inter_nc10y]; exact hYdeg3 v.1 v.2
  by_contra hlt; push Not at hlt
  have hk_lt : k + 1 ≠ Fintype.card (Y : Set V) := by omega
  obtain ⟨mFin, w, hw, hmadj⟩ := exists_edge_from_path_outside H hYconn P hk_lt
  have h0_sub : ∀ u, H.Adj (P.f 0) u → u ∈ Set.range P.f := fun u hu => by
    by_contra hnot; exact max_path_not_adj_outside_start P hmax hnot hu
  have hk_sub : ∀ u, H.Adj (P.f (Fin.last k)) u → u ∈ Set.range P.f := fun u hu => by
    by_contra hnot
    have hrev_not : u ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hnot ⟨t.rev, ht⟩
    have hrev_adj : H.Adj (P.reverse.f 0) u := by rw [P.reverse_zero]; exact hu
    exact max_path_not_adj_outside_start P.reverse hmax hrev_not hrev_adj
  have hdeg_sum : k + 1 ≤ H.degree (P.f 0) + H.degree (P.f (Fin.last k)) := by
    have h1 := hdeg3 (P.f 0); have h2 := hdeg3 (P.f (Fin.last k)); omega
  obtain ⟨i, h0i, hik⟩ := ore_pigeonhole_on_path H P h0_sub hk_sub hdeg_sum
  exact max_path_no_ore_swap P hmax hw mFin.2 hmadj i ⟨h0i, hik⟩

private lemma max_path_no_ore_nc10y {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (hHconn : H.Connected)
    {k : ℕ} (hk2 : 2 ≤ k) (P : PathVec H k) (hmax : ∀ k', PathVec H k' → k' ≤ k)
    (hno : k + 1 < Fintype.card W ∨ ¬ Nonempty (CycleVec H (k + 1))) :
    ¬ H.Adj (P.f 0) (P.f (Fin.last k)) ∧
    ∀ i : Fin k, ¬ (H.Adj (P.f 0) (P.f i.succ) ∧ H.Adj (P.f (Fin.last k)) (P.f i.castSucc)) := by
  have hcontra_cyc : CycleVec H (k + 1) → False := fun C => by
    rcases hno with hlt | hnc
    · have hex_edge : ∃ u ∉ Set.range C.f, ∃ j : Fin (k + 1), H.Adj u (C.f j) := by
        have hne : (Finset.univ : Finset W).card > k + 1 := by simpa using hlt
        have himg : (Finset.univ.image C.f).card = k + 1 := by
          rw [Finset.card_image_of_injective _ C.inj, Finset.card_fin]
        have hsub : (Finset.univ \ Finset.univ.image C.f).Nonempty :=
          Finset.card_pos.mp (by
            have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset W) (Finset.univ.image C.f)
            rw [Finset.univ_inter, Finset.card_univ, himg] at this
            omega)
        obtain ⟨w, hw⟩ := hsub
        have hw' : w ∉ Set.range C.f := by
          simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range, not_exists] at hw ⊢
          exact hw
        obtain ⟨Wk⟩ := hHconn w (C.f 0)
        have hex : ∃ n, ∃ u ∉ Set.range C.f, ∃ j : Fin (k + 1), ∃ (Q : H.Walk u (C.f j)), Q.length = n :=
          ⟨Wk.length, w, hw', 0, Wk, rfl⟩
        classical
        let n := Nat.find hex
        obtain ⟨u, hu, j, Q, hQlen⟩ := Nat.find_spec hex
        cases Q with
        | nil => exact absurd ⟨j, rfl⟩ hu
        | @cons _ b _ hadj Q' =>
          by_cases hb : b ∈ Set.range C.f
          · obtain ⟨j', hj'⟩ := hb; exact ⟨u, hu, j', hj' ▸ hadj⟩
          · have hlt_n : Q'.length < n := by dsimp only [n]; rw [← hQlen]; simp
            exact absurd ⟨b, hb, j, Q', rfl⟩ (Nat.find_min hex hlt_n)
      obtain ⟨w, hw, j, hj⟩ := hex_edge
      let Q : PathVec H (k + 1) := {
        f := fun t => if ht : t.1 = 0 then w else C.f ⟨(j.1 + (t.1 - 1)) % (k + 1), Nat.mod_lt _ (by omega)⟩
        inj := fun a b hab => by
          by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
          · exact Fin.ext (by omega)
          · simp only [dif_pos ha, dif_neg hb] at hab
            exact absurd ⟨_, hab.symm⟩ hw
          · simp only [dif_neg ha, dif_pos hb] at hab
            exact absurd ⟨_, hab⟩ hw
          · simp only [dif_neg ha, dif_neg hb] at hab
            have heq := congrArg Fin.val (C.inj hab)
            simp only at heq
            have hmod : a.1 - 1 = b.1 - 1 := by
              have ha1 : a.1 - 1 < k + 1 := by omega
              have hb1 : b.1 - 1 < k + 1 := by omega
              have hj1 : j.1 < k + 1 := j.2
              by_cases ha' : j.1 + (a.1 - 1) < k + 1 <;> by_cases hb' : j.1 + (b.1 - 1) < k + 1
              · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at heq; omega
              · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb'] at heq; omega
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                    Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
            exact Fin.ext (by omega)
        adj := fun t => by
          by_cases ht : t.1 = 0
          · have h1 : t.castSucc.1 = 0 := ht
            have h2 : t.succ.1 ≠ 0 := by simp [ht]
            simp only [dif_pos h1, dif_neg h2]
            have heq : (⟨(j.1 + (t.succ.1 - 1)) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = j := by
              ext; simp [ht, Nat.mod_eq_of_lt j.2]
            rw [heq]; exact hj
          · have h1 : t.castSucc.1 ≠ 0 := ht
            have h2 : t.succ.1 ≠ 0 := by simp
            simp only [dif_neg h1, dif_neg h2]
            have hc := C.adj ⟨(j.1 + (t.castSucc.1 - 1)) % (k + 1), Nat.mod_lt _ (by omega)⟩
            convert hc using 2
            ext; simp only [Fin.val_succ, Fin.val_castSucc]
            rw [Nat.mod_add_mod]
            exact congrArg (· % (k + 1)) (by omega) }
      have hle := hmax (k + 1) Q; omega
    · exact hnc ⟨C⟩
  refine ⟨fun hadj => ?_, fun i ⟨h0i, hik⟩ => ?_⟩
  · exact hcontra_cyc ⟨by omega, P.f, P.inj, fun j => by
      by_cases hj : j.1 < k
      · have h1 := P.adj ⟨j.1, hj⟩
        have h2 : (⟨(j.1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = (⟨j.1, hj⟩ : Fin k).succ :=
          Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : j.1 + 1 < k + 1)])
        rw [h2]; exact h1
      · have hjk : j.1 = k := by omega
        have h1 : j = Fin.last k := Fin.ext hjk
        rw [h1]
        have h2 : (⟨((Fin.last k).1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = 0 := by
          ext; simp
        rw [h2]; exact hadj.symm⟩
  · let q : ℕ → ℕ := fun x => if x ≤ i.1 then x else k + i.1 + 1 - x
    have hq_lt : ∀ x ≤ k, q x ≤ k := fun x hx => by dsimp [q]; split_ifs <;> omega
    have hq_inj : ∀ x y, x ≤ k → y ≤ k → q x = q y → x = y := fun x y hx hy hxy => by
      dsimp [q] at hxy; split_ifs at hxy <;> omega
    refine hcontra_cyc ⟨by omega, fun t : Fin (k + 1) => P.f ⟨q t.1, by have := hq_lt t.1 (Nat.lt_succ_iff.mp t.2); omega⟩,
      fun a b hab => Fin.ext (hq_inj a.1 b.1 (Nat.lt_succ_iff.mp a.2) (Nat.lt_succ_iff.mp b.2) (congrArg Fin.val (P.inj hab))),
      fun t => ?_⟩
    by_cases ht : t.1 < k
    · have ht1 : (t.1 + 1) % (k + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hadj : H.Adj (natV P (q t.1)) (natV P (q (t.1 + 1))) := by
        dsimp only [q]; split_ifs <;> first
        | omega
        | exact natV_adj_consec P (by omega) (by omega) (Or.inl (by omega))
        | exact natV_adj_consec P (by omega) (by omega) (Or.inr (by omega))
        | (have heq1 : t.1 = i.1 := by omega
           have heq2 : k + i.1 + 1 - (t.1 + 1) = k := by omega
           have hL : natV P t.1 = P.f i.castSucc := by rw [natV, dif_pos (by omega)]; exact congrArg P.f (Fin.ext heq1)
           have hR : natV P (k + i.1 + 1 - (t.1 + 1)) = P.f (Fin.last k) := by rw [natV, dif_pos (by omega)]; exact congrArg P.f (Fin.ext heq2)
           rw [hL, hR]; exact hik.symm)
      rw [natV, natV, dif_pos (hq_lt t.1 (Nat.lt_succ_iff.mp t.2)), dif_pos (hq_lt (t.1 + 1) (by omega))] at hadj
      convert hadj using 2; exact Fin.ext (by simp [ht1])
    · have htk : t.1 = k := by omega
      have ht1 : (t.1 + 1) % (k + 1) = 0 := by simp [htk]
      have hL : q t.1 = i.1 + 1 := by dsimp [q]; rw [if_neg (by omega)]; omega
      have hR : q ((t.1 + 1) % (k + 1)) = 0 := by rw [ht1]; exact if_pos (Nat.zero_le _)
      have h0e : (⟨q ((t.1 + 1) % (k + 1)), by have := hq_lt ((t.1 + 1) % (k + 1)) (by omega); omega⟩ : Fin (k + 1)) = 0 := Fin.ext hR
      have hie : (⟨q t.1, by have := hq_lt t.1 (Nat.lt_succ_iff.mp t.2); omega⟩ : Fin (k + 1)) = i.succ := Fin.ext hL
      rw [h0e, hie]; exact h0i.symm

private lemma path_contra_of_list {W : Type*} {H : SimpleGraph W}
    {k : ℕ} (hmax : ∀ k', PathVec H k' → k' ≤ k)
    (L : List W) (hlen : k + 1 < L.length) (hnd : L.Nodup)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < L.length), H.Adj (L[i]'(by omega)) (L[i + 1]'hi)) :
    False := by
  have hpos : 0 < L.length := by omega
  let Q : PathVec H (L.length - 1) := {
    f := fun i => L[i.1]'(by omega)
    inj := fun a b hab => Fin.ext (Fin.mk.inj ((List.Nodup.get_inj_iff hnd).mp hab))
    adj := fun i => hadj i.1 (by omega) }
  have hle := hmax (L.length - 1) Q; omega

private lemma pAdj_nc10y {W : Type*} {H : SimpleGraph W} {k : ℕ} (P : PathVec H k)
    (x y : ℕ) (hx : x ≤ k) (hy : y ≤ k) (h : x + 1 = y ∨ y + 1 = x) :
    H.Adj (P.f ⟨x, by omega⟩) (P.f ⟨y, by omega⟩) := by
  rcases h with rfl | rfl
  · exact P.adj ⟨x, by omega⟩
  · exact (P.adj ⟨y, by omega⟩).symm

private lemma noConsec_nc10y {W : Type*} {H : SimpleGraph W}
    {k : ℕ} (P : PathVec H k) (hmax : ∀ k', PathVec H k' → k' ≤ k)
    {w : W} (hw : w ∉ Set.range P.f)
    (i : Fin k) (hi1 : H.Adj w (P.f i.castSucc)) (hi2 : H.Adj w (P.f i.succ)) :
    False := by
  have hw' : ∀ t, P.f t ≠ w := fun t ht => hw ⟨t, ht⟩
  let q : Fin (k + 2) → W := fun x =>
    if hx : x.1 ≤ i.1 then P.f ⟨x.1, by omega⟩
    else if hx1 : x.1 = i.1 + 1 then w
    else P.f ⟨x.1 - 1, by omega⟩
  have hQ : PathVec H (k + 1) := {
    f := q
    inj := fun a b hab => by
      dsimp only [q] at hab
      split_ifs at hab <;> first
      | exact Fin.ext (by omega)
      | (exfalso; apply hw'; assumption)
      | (exfalso; apply hw'; apply Eq.symm; assumption)
      | (have := congrArg Fin.val (P.inj hab); simp only at this; exact Fin.ext (by omega))
    adj := fun x => by
      have hxk := x.2; have hik := i.2
      dsimp only [q, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> first
      | (exfalso; omega)
      | (have he : (⟨x.1, by omega⟩ : Fin (k + 1)) = i.castSucc := Fin.ext (by simp; omega)
         rw [he]; exact hi1.symm)
      | (have he : (⟨x.1 + 1 - 1, by omega⟩ : Fin (k + 1)) = i.succ := Fin.ext (by simp; omega)
         rw [he]; exact hi2)
      | (refine pAdj_nc10y P _ _ ?_ ?_ ?_ <;> omega) }
  have := hmax (k + 1) hQ; omega

private lemma noExt0_nc10y {W : Type*} {H : SimpleGraph W}
    {k : ℕ} (P : PathVec H k) (hmax : ∀ k', PathVec H k' → k' ≤ k)
    {w : W} (hw : w ∉ Set.range P.f)
    (i : Fin k) (hi1 : H.Adj w (P.f i.castSucc)) (h0 : H.Adj (P.f 0) (P.f i.succ)) :
    False := by
  have hw' : ∀ t, P.f t ≠ w := fun t ht => hw ⟨t, ht⟩
  let q : Fin (k + 2) → W := fun x =>
    if hx0 : x.1 = 0 then w
    else if hxi : x.1 ≤ i.1 + 1 then P.f ⟨i.1 + 1 - x.1, by omega⟩
    else P.f ⟨x.1 - 1, by omega⟩
  have hQ : PathVec H (k + 1) := {
    f := q
    inj := fun a b hab => by
      dsimp only [q] at hab
      split_ifs at hab <;> first
      | exact Fin.ext (by omega)
      | (exfalso; apply hw'; assumption)
      | (exfalso; apply hw'; apply Eq.symm; assumption)
      | (have := congrArg Fin.val (P.inj hab); simp only at this; exact Fin.ext (by omega))
    adj := fun x => by
      have hxk := x.2; have hik := i.2
      dsimp only [q, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> first
      | (exfalso; omega)
      | (have he : (⟨i.1 + 1 - (x.1 + 1), by omega⟩ : Fin (k + 1)) = i.castSucc := Fin.ext (by simp; omega)
         rw [he]; exact hi1)
      | (have hL : (⟨i.1 + 1 - x.1, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by simp; omega)
         have hR : (⟨x.1 + 1 - 1, by omega⟩ : Fin (k + 1)) = i.succ := Fin.ext (by simp; omega)
         rw [hL, hR]; exact h0)
      | (refine pAdj_nc10y P _ _ ?_ ?_ ?_ <;> omega) }
  have := hmax (k + 1) hQ; omega

private lemma noExtK_nc10y {W : Type*} {H : SimpleGraph W}
    {k : ℕ} (P : PathVec H k) (hmax : ∀ k', PathVec H k' → k' ≤ k)
    {w : W} (hw : w ∉ Set.range P.f)
    (i : Fin k) (hi1 : H.Adj w (P.f i.succ)) (hk : H.Adj (P.f (Fin.last k)) (P.f i.castSucc)) :
    False := by
  have hw_rev : w ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hw ⟨t.rev, ht⟩
  have hmax_rev : ∀ k', PathVec H k' → k' ≤ k := hmax
  let j : Fin k := ⟨k - 1 - i.1, by omega⟩
  have hj1 : H.Adj w (P.reverse.f j.castSucc) := by
    have he : P.reverse.f j.castSucc = P.f i.succ := congrArg P.f (Fin.ext (by simp [Fin.rev, j]; omega))
    rw [he]; exact hi1
  have hj2 : H.Adj (P.reverse.f 0) (P.reverse.f j.succ) := by
    have he0 : P.reverse.f 0 = P.f (Fin.last k) := P.reverse_zero
    have hej : P.reverse.f j.succ = P.f i.castSucc := congrArg P.f (Fin.ext (by simp [Fin.rev, j]; omega))
    rw [he0, hej]; exact hk
  exact noExt0_nc10y P.reverse hmax_rev hw_rev j hj1 hj2

private lemma noPair2_nc10y {W : Type*} {H : SimpleGraph W}
    {k : ℕ} (P : PathVec H k) (hmax : ∀ k', PathVec H k' → k' ≤ k)
    {w1 w2 : W} (hw12 : w1 ≠ w2) (hw1 : w1 ∉ Set.range P.f) (hw2 : w2 ∉ Set.range P.f)
    (hadj12 : H.Adj w1 w2) {i j : ℕ} (hi : i < j) (hj : j ≤ k) (hdiff : j ≤ i + 2)
    (h1i : H.Adj w1 (P.f ⟨i, by omega⟩)) (h2j : H.Adj w2 (P.f ⟨j, by omega⟩)) :
    False := by
  have hw1' : ∀ t, P.f t ≠ w1 := fun t ht => hw1 ⟨t, ht⟩
  have hw2' : ∀ t, P.f t ≠ w2 := fun t ht => hw2 ⟨t, ht⟩
  have h1i' : ∀ t : Fin (k + 1), t.1 = i → H.Adj (P.f t) w1 := fun t ht => (Fin.ext ht : t = ⟨i, by omega⟩) ▸ h1i.symm
  have h2j' : ∀ t : Fin (k + 1), t.1 = j → H.Adj w2 (P.f t) := fun t ht => (Fin.ext ht : t = ⟨j, by omega⟩) ▸ h2j
  let len := k + 3 - (j - i)
  have hlen_gt : k < len := by omega
  let q : Fin (len + 1) → W := fun x =>
    if hx1 : x.1 ≤ i then P.f ⟨x.1, by omega⟩
    else if hx2 : x.1 = i + 1 then w1
    else if hx3 : x.1 = i + 2 then w2
    else P.f ⟨x.1 + j - i - 3, by omega⟩
  have hQ : PathVec H len := {
    f := q
    inj := fun a b hab => by
      dsimp only [q] at hab
      split_ifs at hab <;> first
      | exact Fin.ext (by omega)
      | (exfalso; apply hw12; assumption)
      | (exfalso; apply hw12; apply Eq.symm; assumption)
      | (exfalso; apply hw1'; assumption)
      | (exfalso; apply hw1'; apply Eq.symm; assumption)
      | (exfalso; apply hw2'; assumption)
      | (exfalso; apply hw2'; apply Eq.symm; assumption)
      | (have := congrArg Fin.val (P.inj hab); simp only at this; exact Fin.ext (by omega))
    adj := fun x => by
      have hxk := x.2
      dsimp only [q, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> first
      | (exfalso; omega)
      | (apply h1i'; simp; omega)
      | exact hadj12
      | (apply h2j'; simp; omega)
      | (refine pAdj_nc10y P _ _ ?_ ?_ ?_ <;> omega) }
  have := hmax len hQ; omega

private lemma noW3_nc10y {W : Type*} {H : SimpleGraph W}
    {k : ℕ} (P : PathVec H k) (hmax : ∀ k', PathVec H k' → k' ≤ k)
    {w1 w2 w3 : W} (hw12 : w1 ≠ w2) (hw23 : w2 ≠ w3) (hw13 : w1 ≠ w3)
    (hw1 : w1 ∉ Set.range P.f) (hw2 : w2 ∉ Set.range P.f) (hw3 : w3 ∉ Set.range P.f)
    (hadj12 : H.Adj w1 w2) (hadj23 : H.Adj w2 w3)
    {i j : ℕ} (hi : i < j) (hj : j ≤ k) (hdiff : j ≤ i + 3)
    (h1i : H.Adj w1 (P.f ⟨i, by omega⟩)) (h3j : H.Adj w3 (P.f ⟨j, by omega⟩)) :
    False := by
  have hw1' : ∀ t, P.f t ≠ w1 := fun t ht => hw1 ⟨t, ht⟩
  have hw2' : ∀ t, P.f t ≠ w2 := fun t ht => hw2 ⟨t, ht⟩
  have hw3' : ∀ t, P.f t ≠ w3 := fun t ht => hw3 ⟨t, ht⟩
  have h1i' : ∀ t : Fin (k + 1), t.1 = i → H.Adj (P.f t) w1 := fun t ht => (Fin.ext ht : t = ⟨i, by omega⟩) ▸ h1i.symm
  have h3j' : ∀ t : Fin (k + 1), t.1 = j → H.Adj w3 (P.f t) := fun t ht => (Fin.ext ht : t = ⟨j, by omega⟩) ▸ h3j
  let len := k + 4 - (j - i)
  have hlen_gt : k < len := by omega
  let q : Fin (len + 1) → W := fun x =>
    if hx1 : x.1 ≤ i then P.f ⟨x.1, by omega⟩
    else if hx2 : x.1 = i + 1 then w1
    else if hx3 : x.1 = i + 2 then w2
    else if hx4 : x.1 = i + 3 then w3
    else P.f ⟨x.1 + j - i - 4, by omega⟩
  have hQ : PathVec H len := {
    f := q
    inj := fun a b hab => by
      dsimp only [q] at hab
      split_ifs at hab <;> first
      | exact Fin.ext (by omega)
      | (exfalso; apply hw12; assumption)
      | (exfalso; apply hw12; apply Eq.symm; assumption)
      | (exfalso; apply hw23; assumption)
      | (exfalso; apply hw23; apply Eq.symm; assumption)
      | (exfalso; apply hw13; assumption)
      | (exfalso; apply hw13; apply Eq.symm; assumption)
      | (exfalso; apply hw1'; assumption)
      | (exfalso; apply hw1'; apply Eq.symm; assumption)
      | (exfalso; apply hw2'; assumption)
      | (exfalso; apply hw2'; apply Eq.symm; assumption)
      | (exfalso; apply hw3'; assumption)
      | (exfalso; apply hw3'; apply Eq.symm; assumption)
      | (have := congrArg Fin.val (P.inj hab); simp only at this; exact Fin.ext (by omega))
    adj := fun x => by
      have hxk := x.2
      dsimp only [q, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> first
      | (exfalso; omega)
      | (apply h1i'; simp; omega)
      | exact hadj12
      | exact hadj23
      | (apply h3j'; simp; omega)
      | (refine pAdj_nc10y P _ _ ?_ ?_ ?_ <;> omega) }
  have := hmax len hQ; omega

/-! ## Part 5 — Unconditional `nc10_Y9_hamPath_or_cds3` & `nc10_Y10_hamPath_or_cds4` -/

omit [Fintype V] [DecidableEq V] in
lemma liftP_nc10y (G : SimpleGraph V) (Y : Finset V) {k : ℕ}
    (P : PathVec (G.induce (Y : Set V)) k) :
    ∃ Q : PathVec G k, (∀ i, Q.f i = (P.f i).1) ∧ (∀ i, Q.f i ∈ Y) :=
  ⟨{ f := fun i => (P.f i).1
     inj := fun _ _ h => P.inj (Subtype.ext h)
     adj := fun i => P.adj i }, fun _ => rfl, fun i => (P.f i).2⟩

private lemma ts96_lt : ts96.all (fun t => decide (t.1 < 9 ∧ t.2.1 < 9 ∧ t.2.2 < 9)) = true := by decide
private lemma ts97_lt : ts97.all (fun t => decide (t.1 < 9 ∧ t.2.1 < 9 ∧ t.2.2 < 9)) = true := by decide
private lemma ts98_lt : ts98.all (fun t => decide (t.1 < 9 ∧ t.2.1 < 9 ∧ t.2.2 < 9)) = true := by decide
private lemma ts106_lt : ts106.all (fun t => decide (t.1 < 10 ∧ t.2.1 < 10 ∧ t.2.2.1 < 10 ∧ t.2.2.2 < 10)) = true := by decide
private lemma ts107_lt : ts107.all (fun t => decide (t.1 < 10 ∧ t.2.1 < 10 ∧ t.2.2.1 < 10 ∧ t.2.2.2 < 10)) = true := by decide
private lemma ts108_lt : ts108.all (fun t => decide (t.1 < 10 ∧ t.2.1 < 10 ∧ t.2.2.1 < 10 ∧ t.2.2.2 < 10)) = true := by decide
private lemma ts109_lt : ts109.all (fun t => decide (t.1 < 10 ∧ t.2.1 < 10 ∧ t.2.2.1 < 10 ∧ t.2.2.2 < 10)) = true := by decide

private lemma indep5_ge1_mem {m : Nat} (hm : m < 2 ^ 5)
    (hdeg : 1 ≤ (List.range 6).countP (hasBit (m <<< 1)))
    (hind : ∀ i, 1 ≤ i → i < 5 → ¬ (hasBit (m <<< 1) i = true ∧ hasBit (m <<< 1) (i + 1) = true)) :
    m <<< 1 ∈ indep5_ge1 := by
  have h := allMask_true dec_indep5_ge1 hm
  have hind' : (List.range 5).any (fun i => decide (i ≥ 1) && hasBit (m <<< 1) i && hasBit (m <<< 1) (i + 1)) = false := by
    rw [Bool.eq_false_iff]; intro ha; rw [List.any_eq_true] at ha
    rcases ha with ⟨i, hi, hcond⟩
    rw [List.mem_range] at hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact hind i hcond.1.1 hi ⟨hcond.1.2, hcond.2⟩
  dsimp only at h
  rw [hind', Bool.not_false, Bool.and_true, decide_eq_true hdeg, if_pos rfl] at h
  simpa [List.contains_iff_mem] using h

private lemma indep5_ge2_mem {m : Nat} (hm : m < 2 ^ 5)
    (hdeg : 2 ≤ (List.range 6).countP (hasBit (m <<< 1)))
    (hind : ∀ i, 1 ≤ i → i < 5 → ¬ (hasBit (m <<< 1) i = true ∧ hasBit (m <<< 1) (i + 1) = true)) :
    m <<< 1 ∈ indep5_ge2 := by
  have h := allMask_true dec_indep5_ge2 hm
  have hind' : (List.range 5).any (fun i => decide (i ≥ 1) && hasBit (m <<< 1) i && hasBit (m <<< 1) (i + 1)) = false := by
    rw [Bool.eq_false_iff]; intro ha; rw [List.any_eq_true] at ha
    rcases ha with ⟨i, hi, hcond⟩
    rw [List.mem_range] at hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact hind i hcond.1.1 hi ⟨hcond.1.2, hcond.2⟩
  dsimp only at h
  rw [hind', Bool.not_false, Bool.and_true, decide_eq_true hdeg, if_pos rfl] at h
  simpa [List.contains_iff_mem] using h

private lemma indep5_ge3_eq {m : Nat} (hm : m < 2 ^ 5)
    (hdeg : 3 ≤ (List.range 6).countP (hasBit (m <<< 1)))
    (hind : ∀ i, 1 ≤ i → i < 5 → ¬ (hasBit (m <<< 1) i = true ∧ hasBit (m <<< 1) (i + 1) = true)) :
    m <<< 1 = 42 := by
  have h := allMask_true dec_indep5_ge3 hm
  have hind' : (List.range 5).any (fun i => decide (i ≥ 1) && hasBit (m <<< 1) i && hasBit (m <<< 1) (i + 1)) = false := by
    rw [Bool.eq_false_iff]; intro ha; rw [List.any_eq_true] at ha
    rcases ha with ⟨i, hi, hcond⟩
    rw [List.mem_range] at hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact hind i hcond.1.1 hi ⟨hcond.1.2, hcond.2⟩
  dsimp only at h
  rw [hind', Bool.not_false, Bool.and_true, decide_eq_true hdeg, if_pos rfl, beq_iff_eq] at h
  exact h

private lemma indep6_ge2_mem {m : Nat} (hm : m < 2 ^ 6)
    (hdeg : 2 ≤ (List.range 7).countP (hasBit (m <<< 1)))
    (hind : ∀ i, 1 ≤ i → i < 6 → ¬ (hasBit (m <<< 1) i = true ∧ hasBit (m <<< 1) (i + 1) = true)) :
    m <<< 1 ∈ indep6_ge2 := by
  have h := allMask_true dec_indep6_ge2 hm
  have hind' : (List.range 6).any (fun i => decide (i ≥ 1) && hasBit (m <<< 1) i && hasBit (m <<< 1) (i + 1)) = false := by
    rw [Bool.eq_false_iff]; intro ha; rw [List.any_eq_true] at ha
    rcases ha with ⟨i, hi, hcond⟩
    rw [List.mem_range] at hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact hind i hcond.1.1 hi ⟨hcond.1.2, hcond.2⟩
  dsimp only at h
  rw [hind', Bool.not_false, Bool.and_true, decide_eq_true hdeg, if_pos rfl] at h
  simpa [List.contains_iff_mem] using h

private lemma indep6_ge3_mem {m : Nat} (hm : m < 2 ^ 6)
    (hdeg : 3 ≤ (List.range 7).countP (hasBit (m <<< 1)))
    (hind : ∀ i, 1 ≤ i → i < 6 → ¬ (hasBit (m <<< 1) i = true ∧ hasBit (m <<< 1) (i + 1) = true)) :
    m <<< 1 ∈ indep6_ge3 := by
  have h := allMask_true dec_indep6_ge3 hm
  have hind' : (List.range 6).any (fun i => decide (i ≥ 1) && hasBit (m <<< 1) i && hasBit (m <<< 1) (i + 1)) = false := by
    rw [Bool.eq_false_iff]; intro ha; rw [List.any_eq_true] at ha
    rcases ha with ⟨i, hi, hcond⟩
    rw [List.mem_range] at hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact hind i hcond.1.1 hi ⟨hcond.1.2, hcond.2⟩
  dsimp only at h
  rw [hind', Bool.not_false, Bool.and_true, decide_eq_true hdeg, if_pos rfl] at h
  simpa [List.contains_iff_mem] using h

private lemma indep7_ge3_mem {m : Nat} (hm : m < 2 ^ 7)
    (hdeg : 3 ≤ (List.range 8).countP (hasBit (m <<< 1)))
    (hind : ∀ i, 1 ≤ i → i < 7 → ¬ (hasBit (m <<< 1) i = true ∧ hasBit (m <<< 1) (i + 1) = true)) :
    m <<< 1 ∈ indep7_ge3 := by
  have h := allMask_true dec_indep7_ge3 hm
  have hind' : (List.range 7).any (fun i => decide (i ≥ 1) && hasBit (m <<< 1) i && hasBit (m <<< 1) (i + 1)) = false := by
    rw [Bool.eq_false_iff]; intro ha; rw [List.any_eq_true] at ha
    rcases ha with ⟨i, hi, hcond⟩
    rw [List.mem_range] at hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact hind i hcond.1.1 hi ⟨hcond.1.2, hcond.2⟩
  dsimp only at h
  rw [hind', Bool.not_false, Bool.and_true, decide_eq_true hdeg, if_pos rfl] at h
  simpa [List.contains_iff_mem] using h

private lemma w_mask_info_nc10y {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {k : ℕ} (hk2 : 2 ≤ k) (P : PathVec H k) (hmax : ∀ k', PathVec H k' → k' ≤ k)
    (w : W) (hw : w ∉ Set.range P.f) :
    let mw := maskOf (k - 1) (fun j => if hj : j + 1 < k + 1 then decide (H.Adj w (P.f ⟨j + 1, hj⟩)) else false)
    let nw := mw <<< 1
    mw < 2 ^ (k - 1) ∧
    (∀ j : Fin (k + 1), hasBit nw j.1 = true ↔ H.Adj w (P.f j)) ∧
    (∀ i, 1 ≤ i → i < k - 1 → ¬ (hasBit nw i = true ∧ hasBit nw (i + 1) = true)) ∧
    (List.range k).countP (hasBit nw) = (Finset.univ.filter (fun j : Fin (k + 1) => H.Adj w (P.f j))).card := by
  intro mw nw
  have hmw_lt : mw < 2 ^ (k - 1) := maskOf_lt (k - 1) _
  have hno0 : ¬ H.Adj w (P.f 0) := fun hadj =>
    max_path_not_adj_outside_start P hmax hw hadj.symm
  have hnok : ¬ H.Adj w (P.f (Fin.last k)) := fun hadj =>
    max_path_not_adj_outside_start P.reverse hmax (fun ⟨t, ht⟩ => hw ⟨t.rev, ht⟩)
      (by rw [P.reverse_zero]; exact hadj.symm)
  have hiff : ∀ j : Fin (k + 1), hasBit nw j.1 = true ↔ H.Adj w (P.f j) := fun j => by
    have hj_le : j.1 ≤ k := Nat.lt_succ_iff.mp j.2
    dsimp only [nw]
    rw [hasBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hj1, hbm⟩
      have hjk : j.1 < k := by
        by_contra hge
        have hje : j.1 = k := by omega
        have hjlt : j.1 - 1 = k - 1 := by omega
        have hlt2 : hasBit mw (k - 1) = false := by
          rw [hasBit_eq_testBit, Nat.testBit_lt_two_pow hmw_lt]
        rw [hjlt, hlt2] at hbm; cases hbm
      rw [hasBit_maskOf (by omega : j.1 - 1 < k - 1)] at hbm
      rw [dif_pos (by omega), decide_eq_true_eq] at hbm
      have he : (⟨j.1 - 1 + 1, by omega⟩ : Fin (k + 1)) = j := Fin.ext (by simp; omega)
      rw [he] at hbm; exact hbm
    · intro hadj
      have hj0 : j.1 ≠ 0 := fun h0 => hno0 ((Fin.ext h0 : j = 0) ▸ hadj)
      have hjk : j.1 ≠ k := fun hk => hnok ((Fin.ext hk : j = Fin.last k) ▸ hadj)
      refine ⟨by omega, ?_⟩
      rw [hasBit_maskOf (by omega : j.1 - 1 < k - 1), dif_pos (by omega), decide_eq_true_eq]
      have he : (⟨j.1 - 1 + 1, by omega⟩ : Fin (k + 1)) = j := Fin.ext (by simp; omega)
      rw [he]; exact hadj
  have hind : ∀ i, 1 ≤ i → i < k - 1 → ¬ (hasBit nw i = true ∧ hasBit nw (i + 1) = true) := by
    intro i hi1 hik ⟨h1, h2⟩
    have h1' := (hiff ⟨i, by omega⟩).mp h1
    have h2' := (hiff ⟨i + 1, by omega⟩).mp h2
    exact noConsec_nc10y P hmax hw ⟨i, by omega⟩ h1'
      (by convert h2' using 2; exact Fin.ext (by simp))
  have hcnt : (List.range k).countP (hasBit nw) =
      (Finset.univ.filter (fun j : Fin (k + 1) => H.Adj w (P.f j))).card := by
    rw [countP_hasBit_eq]
    refine Finset.card_bij (fun j _ => ⟨j.1, by omega⟩) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, (hiff ⟨j.1, by omega⟩).mp hj.2⟩
    · intro j1 _ j2 _ h; exact Fin.ext (Fin.mk.inj h)
    · intro j hj
      have hj_le : j.1 ≤ k := Nat.lt_succ_iff.mp j.2
      rw [Finset.mem_filter] at hj
      have hbit := (hiff j).mpr hj.2
      have hjk : j.1 < k := by
        by_contra hge
        have hje : j = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
        exact hnok (hje ▸ hj.2)
      exact ⟨⟨j.1, hjk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbit⟩, Fin.ext rfl⟩
  exact ⟨hmw_lt, hiff, hind, hcnt⟩

private lemma end_masks_nc10y {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {k : ℕ} (hk2 : 2 ≤ k) (P : PathVec H k)
    (hnoOre : ¬ H.Adj (P.f 0) (P.f (Fin.last k)) ∧
      ∀ i : Fin k, ¬ (H.Adj (P.f 0) (P.f i.succ) ∧ H.Adj (P.f (Fin.last k)) (P.f i.castSucc)))
    (hno0 : ∀ w ∉ Set.range P.f, ¬ H.Adj w (P.f 0))
    (hnok : ∀ w ∉ Set.range P.f, ¬ H.Adj w (P.f (Fin.last k))) :
    let m0 := maskOf (k - 2) (fun j => if hj : j + 2 < k + 1 then decide (H.Adj (P.f 0) (P.f ⟨j + 2, hj⟩)) else false)
    let mk := maskOf (k - 2) (fun j => if hj : j + 1 < k + 1 then decide (H.Adj (P.f (Fin.last k)) (P.f ⟨j + 1, hj⟩)) else false)
    let n0 := 2 ||| (m0 <<< 2)
    let nk := (1 <<< (k - 1)) ||| (mk <<< 1)
    m0 < 2 ^ (k - 2) ∧ mk < 2 ^ (k - 2) ∧
    (∀ j : Fin (k + 1), hasBit n0 j.1 = true ↔ H.Adj (P.f 0) (P.f j)) ∧
    (∀ j : Fin (k + 1), hasBit nk j.1 = true ↔ H.Adj (P.f (Fin.last k)) (P.f j)) ∧
    hasBit n0 0 = false ∧ hasBit nk k = false ∧
    H.degree (P.f 0) = (List.range k).countP (hasBit n0) ∧
    H.degree (P.f (Fin.last k)) = (List.range k).countP (hasBit nk) ∧
    ((!(List.range (k - 1)).any (fun i => decide (i ≥ 1) && hasBit n0 (i + 1) && hasBit nk i)) = true) := by
  intro m0 mk n0 nk
  have hm0_lt : m0 < 2 ^ (k - 2) := maskOf_lt (k - 2) _
  have hmk_lt : mk < 2 ^ (k - 2) := maskOf_lt (k - 2) _
  have hn0_iff : ∀ j : Fin (k + 1), hasBit n0 j.1 = true ↔ H.Adj (P.f 0) (P.f j) := fun j => by
    have hj_le : j.1 ≤ k := Nat.lt_succ_iff.mp j.2
    dsimp only [n0]
    rw [hasBit_or, Bool.or_eq_true, hasBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (h2 | ⟨hj2, hbm⟩)
      · have hj1 : j.1 = 1 := by
          have : (2 : Nat) = 1 <<< 1 := rfl
          rw [this, hasBit_two_pow, decide_eq_true_eq] at h2; omega
        have heq : j = (⟨0, by omega⟩ : Fin k).succ := Fin.ext (by simp; omega)
        rw [heq]; exact P.adj ⟨0, by omega⟩
      · have hjk : j.1 < k := by
          by_contra hge
          have hje : j.1 = k := by omega
          have hjlt : j.1 - 2 = k - 2 := by omega
          have hlt2 : hasBit m0 (k - 2) = false := by
            rw [hasBit_eq_testBit, Nat.testBit_lt_two_pow hm0_lt]
          rw [hjlt, hlt2] at hbm; cases hbm
        rw [hasBit_maskOf (by omega : j.1 - 2 < k - 2), dif_pos (by omega), decide_eq_true_eq] at hbm
        have he : (⟨j.1 - 2 + 2, by omega⟩ : Fin (k + 1)) = j := Fin.ext (by simp; omega)
        rw [he] at hbm; exact hbm
    · intro hadj
      have hj0 : j.1 ≠ 0 := fun h0 => H.loopless.irrefl (P.f 0) ((Fin.ext h0 : j = 0) ▸ hadj)
      have hjk : j.1 ≠ k := fun hk => hnoOre.1 ((Fin.ext hk : j = Fin.last k) ▸ hadj)
      by_cases hj1 : j.1 = 1
      · left; have : (2 : Nat) = 1 <<< 1 := rfl
        rw [this, hasBit_two_pow, decide_eq_true_eq]; omega
      · right; refine ⟨by omega, ?_⟩
        rw [hasBit_maskOf (by omega : j.1 - 2 < k - 2), dif_pos (by omega), decide_eq_true_eq]
        have he : (⟨j.1 - 2 + 2, by omega⟩ : Fin (k + 1)) = j := Fin.ext (by simp; omega)
        rw [he]; exact hadj
  have hnk_iff : ∀ j : Fin (k + 1), hasBit nk j.1 = true ↔ H.Adj (P.f (Fin.last k)) (P.f j) := fun j => by
    have hj_le : j.1 ≤ k := Nat.lt_succ_iff.mp j.2
    dsimp only [nk]
    rw [hasBit_or, Bool.or_eq_true, hasBit_two_pow, decide_eq_true_eq,
      hasBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (hk1 | ⟨hj1, hbm⟩)
      · have hstep := (P.adj ⟨k - 1, by omega⟩).symm
        have heq1 : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
        have heq2 : (⟨k - 1, by omega⟩ : Fin k).castSucc = j := Fin.ext (by simp; omega)
        rw [heq1, heq2] at hstep; exact hstep
      · have hjlt : j.1 < k - 1 := by
          by_contra hge
          have hge' : k - 2 ≤ j.1 - 1 := by omega
          have hlt2 : hasBit mk (j.1 - 1) = false := by
            rw [hasBit_eq_testBit, Nat.testBit_lt_two_pow (lt_of_lt_of_le hmk_lt (Nat.pow_le_pow_right (by omega) hge'))]
          rw [hlt2] at hbm; cases hbm
        rw [hasBit_maskOf (by omega : j.1 - 1 < k - 2), dif_pos (by omega), decide_eq_true_eq] at hbm
        have he : (⟨j.1 - 1 + 1, by omega⟩ : Fin (k + 1)) = j := Fin.ext (by simp; omega)
        rw [he] at hbm; exact hbm
    · intro hadj
      have hj0 : j.1 ≠ 0 := fun h0 => hnoOre.1 (((Fin.ext h0 : j = 0) ▸ hadj).symm)
      have hjk : j.1 ≠ k := fun hk => H.loopless.irrefl (P.f (Fin.last k)) ((Fin.ext hk : j = Fin.last k) ▸ hadj)
      by_cases hk1 : j.1 = k - 1
      · left; omega
      · right; refine ⟨by omega, ?_⟩
        rw [hasBit_maskOf (by omega : j.1 - 1 < k - 2), dif_pos (by omega), decide_eq_true_eq]
        have he : (⟨j.1 - 1 + 1, by omega⟩ : Fin (k + 1)) = j := Fin.ext (by simp; omega)
        rw [he]; exact hadj
  have h0_false : hasBit n0 0 = false := by
    rw [Bool.eq_false_iff]; intro h
    exact H.loopless.irrefl (P.f 0) ((hn0_iff 0).mp h)
  have hk_false : hasBit nk k = false := by
    rw [Bool.eq_false_iff]; intro h
    exact H.loopless.irrefl (P.f (Fin.last k)) ((hnk_iff (Fin.last k)).mp h)
  have hdeg0 : H.degree (P.f 0) = (List.range k).countP (hasBit n0) := by
    rw [← H.card_neighborFinset_eq_degree, countP_hasBit_eq]
    have hrange0 : ∀ u ∈ H.neighborFinset (P.f 0), u ∈ Set.range P.f := fun u hu =>
      by_contra fun hnot => hno0 u hnot ((H.mem_neighborFinset _ _).mp hu).symm
    refine Finset.card_bij (fun u hu => ⟨(Classical.choose (hrange0 u hu)).1, by
      let j := Classical.choose (hrange0 u hu)
      have hj : P.f j = u := Classical.choose_spec (hrange0 u hu)
      have hadj : H.Adj (P.f 0) (P.f j) := by rw [hj]; exact (H.mem_neighborFinset _ _).mp hu
      have hne : j ≠ Fin.last k := fun h => hnoOre.1 (h ▸ hadj)
      have := Fin.val_ne_of_ne hne; simp [Fin.last] at this; omega⟩) ?_ ?_ ?_
    · intro u hu
      have hj : P.f (Classical.choose (hrange0 u hu)) = u := Classical.choose_spec (hrange0 u hu)
      have hadj : H.Adj (P.f 0) (P.f (Classical.choose (hrange0 u hu))) := by rw [hj]; exact (H.mem_neighborFinset _ _).mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hn0_iff _).mpr hadj⟩
    · intro u1 hu1 u2 hu2 heq
      have hj1 := Classical.choose_spec (hrange0 u1 hu1)
      have hj2 := Classical.choose_spec (hrange0 u2 hu2)
      have hv : Classical.choose (hrange0 u1 hu1) = Classical.choose (hrange0 u2 hu2) :=
        Fin.ext (Fin.mk.inj heq)
      rw [← hj1, ← hj2, hv]
    · intro j hj
      rw [Finset.mem_filter] at hj
      have hadj := (hn0_iff ⟨j.1, by omega⟩).mp hj.2
      have hu := (H.mem_neighborFinset (P.f 0) (P.f ⟨j.1, by omega⟩)).mpr hadj
      refine ⟨P.f ⟨j.1, by omega⟩, hu, Fin.ext ?_⟩
      have hspec := Classical.choose_spec (hrange0 _ hu)
      have := congrArg Fin.val (P.inj hspec); simp only at this; exact this
  have hdegk : H.degree (P.f (Fin.last k)) = (List.range k).countP (hasBit nk) := by
    rw [← H.card_neighborFinset_eq_degree, countP_hasBit_eq]
    have hrangek : ∀ u ∈ H.neighborFinset (P.f (Fin.last k)), u ∈ Set.range P.f := fun u hu =>
      by_contra fun hnot => hnok u hnot ((H.mem_neighborFinset _ _).mp hu).symm
    refine Finset.card_bij (fun u hu => ⟨(Classical.choose (hrangek u hu)).1, by
      let j := Classical.choose (hrangek u hu)
      have hj : P.f j = u := Classical.choose_spec (hrangek u hu)
      have hadj : H.Adj (P.f (Fin.last k)) (P.f j) := by rw [hj]; exact (H.mem_neighborFinset _ _).mp hu
      have hne : j ≠ Fin.last k := fun h => H.loopless.irrefl _ (h ▸ hadj)
      have := Fin.val_ne_of_ne hne; simp [Fin.last] at this; omega⟩) ?_ ?_ ?_
    · intro u hu
      have hj : P.f (Classical.choose (hrangek u hu)) = u := Classical.choose_spec (hrangek u hu)
      have hadj : H.Adj (P.f (Fin.last k)) (P.f (Classical.choose (hrangek u hu))) := by rw [hj]; exact (H.mem_neighborFinset _ _).mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hnk_iff _).mpr hadj⟩
    · intro u1 hu1 u2 hu2 heq
      have hj1 := Classical.choose_spec (hrangek u1 hu1)
      have hj2 := Classical.choose_spec (hrangek u2 hu2)
      have hv : Classical.choose (hrangek u1 hu1) = Classical.choose (hrangek u2 hu2) :=
        Fin.ext (Fin.mk.inj heq)
      rw [← hj1, ← hj2, hv]
    · intro j hj
      rw [Finset.mem_filter] at hj
      have hadj := (hnk_iff ⟨j.1, by omega⟩).mp hj.2
      have hu := (H.mem_neighborFinset (P.f (Fin.last k)) (P.f ⟨j.1, by omega⟩)).mpr hadj
      refine ⟨P.f ⟨j.1, by omega⟩, hu, Fin.ext ?_⟩
      have hspec := Classical.choose_spec (hrangek _ hu)
      have := congrArg Fin.val (P.inj hspec); simp only at this; exact this
  have hnoOre_b : ((!(List.range (k - 1)).any (fun i => decide (i ≥ 1) && hasBit n0 (i + 1) && hasBit nk i)) = true) := by
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq, not_exists, not_and]
    rintro i hi ⟨hi1, h0i⟩ hki
    exact hnoOre.2 ⟨i, by omega⟩ ⟨(hn0_iff ⟨i + 1, by omega⟩).mp h0i, (hnk_iff ⟨i, by omega⟩).mp hki⟩
  exact ⟨hm0_lt, hmk_lt, hn0_iff, hnk_iff, h0_false, hk_false, hdeg0, hdegk, hnoOre_b⟩

private def takeBits : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | n + 1, k + 1, m =>
    if hasBit m n then takeBits n k m ||| (1 <<< n)
    else takeBits n (k + 1) m

private lemma takeBits_lt : ∀ (n k m : Nat), takeBits n k m < 2 ^ n
  | 0, _, _ => by simp [takeBits]
  | n + 1, 0, _ => by simp [takeBits]
  | n + 1, k + 1, m => by
    dsimp only [takeBits]
    have ih1 := takeBits_lt n k m
    have ih2 := takeBits_lt n (k + 1) m
    split_ifs
    · exact Nat.or_lt_two_pow (lt_trans ih1 (Nat.pow_lt_pow_right (by omega) (by omega)))
        (by rw [one_shiftLeft_eq_two_pow]; exact Nat.pow_lt_pow_right (by omega) (by omega))
    · exact lt_trans ih2 (Nat.pow_lt_pow_right (by omega) (by omega))

private lemma hasBit_takeBits : ∀ (n k m j : Nat),
    hasBit (takeBits n k m) j = true → j < n ∧ hasBit m j = true
  | 0, _, _, j, h => by simp [takeBits, hasBit] at h
  | _ + 1, 0, _, j, h => by simp [takeBits, hasBit] at h
  | n + 1, k + 1, m, j, h => by
    dsimp only [takeBits] at h
    split_ifs at h with hm
    · rw [hasBit_or, Bool.or_eq_true, hasBit_two_pow, decide_eq_true_eq] at h
      rcases h with h1 | rfl
      · obtain ⟨hjn, hmj⟩ := hasBit_takeBits n k m j h1
        exact ⟨by omega, hmj⟩
      · exact ⟨by omega, hm⟩
    · obtain ⟨hjn, hmj⟩ := hasBit_takeBits n (k + 1) m j h
      exact ⟨by omega, hmj⟩

private lemma countP_takeBits : ∀ (n k m : Nat),
    k ≤ (List.range n).countP (hasBit m) →
    (List.range n).countP (hasBit (takeBits n k m)) = k
  | 0, k, m, h => by
    simp only [List.range_zero, List.countP_nil] at h ⊢
    have hk : k = 0 := by omega
    subst hk; rfl
  | n + 1, 0, m, _ => by
    simp only [takeBits]
    have : ∀ x ∈ List.range (n + 1), hasBit 0 x = false := fun x _ => by simp [hasBit]
    rw [List.countP_eq_zero]
    intro x hx; simp [hasBit]
  | n + 1, k + 1, m, h => by
    dsimp only [takeBits]
    by_cases hm : hasBit m n = true
    · rw [if_pos hm]
      rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil] at h ⊢
      have hk' : k ≤ (List.range n).countP (hasBit m) := by simp [hm] at h; omega
      have ih := countP_takeBits n k m hk'
      have hsub : (List.range n).countP (hasBit (takeBits n k m ||| 1 <<< n)) =
          (List.range n).countP (hasBit (takeBits n k m)) := by
        refine List.countP_congr fun x hx => ?_
        rw [List.mem_range] at hx
        rw [hasBit_or, hasBit_two_pow, show decide (n = x) = false from decide_eq_false (by omega), Bool.or_false]
      have hn1 : hasBit (takeBits n k m ||| 1 <<< n) n = true := by
        rw [hasBit_or, hasBit_two_pow, decide_eq_true rfl, Bool.or_true]
      rw [hsub, ih, if_pos hn1]
    · have hmf : hasBit m n = false := Bool.eq_false_iff.mpr hm
      rw [if_neg hm]
      rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil] at h ⊢
      have hk' : k + 1 ≤ (List.range n).countP (hasBit m) := by simp [hmf] at h; omega
      have ih := countP_takeBits n (k + 1) m hk'
      have hnf : hasBit (takeBits n (k + 1) m) n = false := by
        rw [Bool.eq_false_iff]; intro hcontra
        have := (hasBit_takeBits n (k + 1) m n hcontra).1; omega
      rw [ih, if_neg (by simp [hnf])]

private def g98 (n0 n8 i : Nat) : Nat :=
  if i = 0 then (1 ||| n0)
  else if i = 8 then ((1 <<< 8) ||| n8)
  else pathMask 9 i ||| (if hasBit n0 i then 1 <<< 0 else 0) ||| (if hasBit n8 i then 1 <<< 8 else 0)

private def g97 (n0 n7 n8 i : Nat) : Nat :=
  if i = 0 then (1 ||| n0)
  else if i = 7 then ((1 <<< 7) ||| n7)
  else if i = 8 then ((1 <<< 8) ||| n8)
  else pathMask 8 i |||
    (if hasBit n0 i then 1 <<< 0 else 0) |||
    (if hasBit n7 i then 1 <<< 7 else 0) |||
    (if hasBit n8 i then 1 <<< 8 else 0)

private def g96 (n0 n6 n7 n8 : Nat) (e78 : Bool) (i : Nat) : Nat :=
  if i = 0 then (1 ||| n0)
  else if i = 6 then ((1 <<< 6) ||| n6)
  else if i = 7 then ((1 <<< 7) ||| n7) ||| (if e78 then 1 <<< 8 else 0)
  else if i = 8 then ((1 <<< 8) ||| n8) ||| (if e78 then 1 <<< 7 else 0)
  else pathMask 7 i |||
    (if hasBit n0 i then 1 <<< 0 else 0) ||| (if hasBit n6 i then 1 <<< 6 else 0) |||
    (if hasBit n7 i then 1 <<< 7 else 0) ||| (if hasBit n8 i then 1 <<< 8 else 0)

private def isDeg3_96 (n0 n6 n7 n8 : Nat) (e78 : Bool) (v : Nat) : Bool :=
  (v == 0 && ((List.range 6).countP (hasBit n0) == 3)) ||
  (v == 6 && ((List.range 6).countP (hasBit n6) == 3)) ||
  (v == 7 && ((List.range 6).countP (hasBit n7) + (if e78 then 1 else 0) == 3)) ||
  (v == 8 && ((List.range 6).countP (hasBit n8) + (if e78 then 1 else 0) == 3))

private lemma ok98_elim (m0 m8 : Nat)
    (hok : ok98 m0 m8 = true)
    (hd0 : 4 ≤ (List.range 8).countP (hasBit (2 ||| (m0 <<< 2))))
    (hd8 : 4 ≤ (List.range 8).countP (hasBit ((1 <<< 7) ||| (m8 <<< 1))))
    (hore : ((!(List.range 7).any (fun i => decide (i ≥ 1) && hasBit (2 ||| (m0 <<< 2)) (i + 1) && hasBit ((1 <<< 7) ||| (m8 <<< 1)) i)) = true)) :
    ∀ m ∈ List.range 7,
      pat98 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) (m + 1) = true ∨
      checkTuples3 (g98 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) 0)
        (g98 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) 1)
        (g98 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) 2)
        (g98 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) 3)
        (g98 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) 4)
        (g98 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) 5)
        (g98 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) 6)
        (g98 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) 7)
        (g98 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) 8) (fun v => v == m + 1) ts98 = true := by
  have hd8' : 4 ≤ (List.range 8).countP (hasBit (128 ||| (m8 <<< 1))) := hd8
  have hore' : ((!(List.range 7).any (fun i => decide (i ≥ 1) && hasBit (2 ||| (m0 <<< 2)) (i + 1) && hasBit (128 ||| (m8 <<< 1)) i)) = true) := hore
  dsimp only [ok98] at hok
  rw [if_neg (by
    intro hbad
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hbad
    rcases hbad with (h1 | h2) | h3
    · omega
    · omega
    · rw [h3] at hore'; cases hore')] at hok
  intro m hm
  have := (List.all_eq_true.mp hok) m hm
  rw [Bool.or_eq_true] at this
  exact this

private lemma ok97_elim (m0 m7 n8 : Nat)
    (hok : ok97 n8 m0 m7 = true)
    (hd0 : 3 ≤ (List.range 7).countP (hasBit (2 ||| (m0 <<< 2))))
    (hd7 : 3 ≤ (List.range 7).countP (hasBit ((1 <<< 6) ||| (m7 <<< 1))))
    (hore : ((!(List.range 6).any (fun i => decide (i ≥ 1) && hasBit (2 ||| (m0 <<< 2)) (i + 1) && hasBit ((1 <<< 6) ||| (m7 <<< 1)) i)) = true))
    (hext : ((!(List.range 6).any (fun i => decide (i ≥ 1) && hasBit n8 i && hasBit (2 ||| (m0 <<< 2)) (i + 1))) &&
        (!(List.range 7).any (fun i => decide (i ≥ 2) && hasBit n8 i && hasBit ((1 <<< 6) ||| (m7 <<< 1)) (i - 1)))) = true) :
    checkTuples3 (g97 (2 ||| (m0 <<< 2)) ((1 <<< 6) ||| (m7 <<< 1)) n8 0)
      (g97 (2 ||| (m0 <<< 2)) ((1 <<< 6) ||| (m7 <<< 1)) n8 1)
      (g97 (2 ||| (m0 <<< 2)) ((1 <<< 6) ||| (m7 <<< 1)) n8 2)
      (g97 (2 ||| (m0 <<< 2)) ((1 <<< 6) ||| (m7 <<< 1)) n8 3)
      (g97 (2 ||| (m0 <<< 2)) ((1 <<< 6) ||| (m7 <<< 1)) n8 4)
      (g97 (2 ||| (m0 <<< 2)) ((1 <<< 6) ||| (m7 <<< 1)) n8 5)
      (g97 (2 ||| (m0 <<< 2)) ((1 <<< 6) ||| (m7 <<< 1)) n8 6)
      (g97 (2 ||| (m0 <<< 2)) ((1 <<< 6) ||| (m7 <<< 1)) n8 7)
      (g97 (2 ||| (m0 <<< 2)) ((1 <<< 6) ||| (m7 <<< 1)) n8 8) (fun v => v == 8) ts97 = true := by
  have hd7' : 3 ≤ (List.range 7).countP (hasBit (64 ||| (m7 <<< 1))) := hd7
  have hore' : ((!(List.range 6).any (fun i => decide (i ≥ 1) && hasBit (2 ||| (m0 <<< 2)) (i + 1) && hasBit (64 ||| (m7 <<< 1)) i)) = true) := hore
  have hext' : ((!(List.range 6).any (fun i => decide (i ≥ 1) && hasBit n8 i && hasBit (2 ||| (m0 <<< 2)) (i + 1))) &&
      (!(List.range 7).any (fun i => decide (i ≥ 2) && hasBit n8 i && hasBit (64 ||| (m7 <<< 1)) (i - 1)))) = true := hext
  obtain ⟨he1, he2⟩ := (Bool.and_eq_true _ _).mp hext'
  dsimp only [ok97] at hok
  rw [if_neg (by
    intro hbad
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq] at hbad
    rcases hbad with ((h1 | h2) | h3) | (h4a | h4b)
    · omega
    · omega
    · rw [h3] at hore'; cases hore'
    · rw [h4a] at he1; cases he1
    · rw [h4b] at he2; cases he2)] at hok
  exact hok

private lemma ok96_elim (n7 n8 : Nat) (e78 : Bool) (m0 m6 : Nat)
    (hok : ok96 n7 n8 e78 m0 m6 = true)
    (hd0 : 3 ≤ (List.range 6).countP (hasBit (2 ||| (m0 <<< 2))))
    (hd6 : 3 ≤ (List.range 6).countP (hasBit ((1 <<< 5) ||| (m6 <<< 1))))
    (hore : ((!(List.range 5).any (fun i => decide (i ≥ 1) && hasBit (2 ||| (m0 <<< 2)) (i + 1) && hasBit ((1 <<< 5) ||| (m6 <<< 1)) i)) = true))
    (hext : ((!(List.range 5).any (fun i => decide (i ≥ 1) && (hasBit n7 i || hasBit n8 i) && hasBit (2 ||| (m0 <<< 2)) (i + 1))) &&
        (!(List.range 6).any (fun i => decide (i ≥ 2) && (hasBit n7 i || hasBit n8 i) && hasBit ((1 <<< 5) ||| (m6 <<< 1)) (i - 1)))) = true) :
    checkTuples3 (g96 (2 ||| (m0 <<< 2)) ((1 <<< 5) ||| (m6 <<< 1)) n7 n8 e78 0)
      (g96 (2 ||| (m0 <<< 2)) ((1 <<< 5) ||| (m6 <<< 1)) n7 n8 e78 1)
      (g96 (2 ||| (m0 <<< 2)) ((1 <<< 5) ||| (m6 <<< 1)) n7 n8 e78 2)
      (g96 (2 ||| (m0 <<< 2)) ((1 <<< 5) ||| (m6 <<< 1)) n7 n8 e78 3)
      (g96 (2 ||| (m0 <<< 2)) ((1 <<< 5) ||| (m6 <<< 1)) n7 n8 e78 4)
      (g96 (2 ||| (m0 <<< 2)) ((1 <<< 5) ||| (m6 <<< 1)) n7 n8 e78 5)
      (g96 (2 ||| (m0 <<< 2)) ((1 <<< 5) ||| (m6 <<< 1)) n7 n8 e78 6)
      (g96 (2 ||| (m0 <<< 2)) ((1 <<< 5) ||| (m6 <<< 1)) n7 n8 e78 7)
      (g96 (2 ||| (m0 <<< 2)) ((1 <<< 5) ||| (m6 <<< 1)) n7 n8 e78 8)
      (isDeg3_96 (2 ||| (m0 <<< 2)) ((1 <<< 5) ||| (m6 <<< 1)) n7 n8 e78) ts96 = true := by
  have hd6' : 3 ≤ (List.range 6).countP (hasBit (32 ||| (m6 <<< 1))) := hd6
  have hore' : ((!(List.range 5).any (fun i => decide (i ≥ 1) && hasBit (2 ||| (m0 <<< 2)) (i + 1) && hasBit (32 ||| (m6 <<< 1)) i)) = true) := hore
  have hext' : ((!(List.range 5).any (fun i => decide (i ≥ 1) && (hasBit n7 i || hasBit n8 i) && hasBit (2 ||| (m0 <<< 2)) (i + 1))) &&
      (!(List.range 6).any (fun i => decide (i ≥ 2) && (hasBit n7 i || hasBit n8 i) && hasBit (32 ||| (m6 <<< 1)) (i - 1)))) = true := hext
  obtain ⟨he1, he2⟩ := (Bool.and_eq_true _ _).mp hext'
  dsimp only [ok96] at hok
  rw [if_neg (by
    intro hbad
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq] at hbad
    rcases hbad with ((h1 | h2) | h3) | (h4a | h4b)
    · omega
    · omega
    · rw [h3] at hore'; cases hore'
    · rw [h4a] at he1; cases he1
    · rw [h4b] at he2; cases he2)] at hok
  exact hok

/-- For any connected `9`-vertex `δ ≥ 3` fibre `Y` with nonempty `A ⊆ Y` (`deg_Y ≥ 4` outside `A`),
either `Y` has a spanning `9`-path starting in `A`, or `Y` has a `≤ 3`-CDS hitting `A`. -/
theorem nc10_Y9_hamPath_or_cds3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (hY9 : Y.card = 9)
    (hYconn : (G.induce (Y : Set V)).Connected)
    (hYint : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card)
    (A : Finset V) (hASub : A ⊆ Y) (hANe : A.Nonempty)
    (hYdeg4 : ∀ v ∈ Y, v ∉ A → 4 ≤ (G.neighborFinset v ∩ Y).card) :
    (∃ y0 ∈ A, ∃ PY : PathVec G 8, PY.f 0 = y0 ∧ ∀ i, PY.f i ∈ Y) ∨
    (∃ DY : Finset V, DY ⊆ Y ∧ DY.card ≤ 3 ∧ IsConnectedSet G DY ∧
      (DY ∩ A).Nonempty ∧ ∀ y ∈ Y, y ∈ DY ∨ ∃ d ∈ DY, G.Adj d y) := by
  classical
  let H := G.induce (Y : Set V)
  have hcardY : Fintype.card (Y : Set V) = 9 := (Fintype.card_coe Y).trans hY9
  have hYint' : ∀ v ∈ Y, 3 ≤ (Y ∩ G.neighborFinset v).card := fun v hv => by
    rw [Finset.inter_comm]; exact hYint v hv
  have hHdeg3 : ∀ v : (Y : Set V), 3 ≤ H.degree v := fun v => by
    rw [induce_deg_eq_inter_nc10y]; exact hYint' v.1 v.2
  have hHdeg4 : ∀ v : (Y : Set V), v.1 ∉ A → 4 ≤ H.degree v := fun v hv => by
    rw [induce_deg_eq_inter_nc10y, Finset.inter_comm]; exact hYdeg4 v.1 v.2 hv
  have ⟨a_ne, ha_ne⟩ := hANe
  haveI : Nonempty (Y : Set V) := ⟨⟨a_ne, hASub ha_ne⟩⟩
  obtain ⟨k, P, hmax⟩ := exists_max_pathVec H
  have hk6 : 6 ≤ k := max_path_len_ge6_nc10y Y (by omega) hYconn hYint' P hmax
  have hk8 : k ≤ 8 := by
    have hle := Fintype.card_le_of_injective P.f P.inj
    rw [Fintype.card_fin, hcardY] at hle; omega
  have hno0 : ∀ w ∉ Set.range P.f, ¬ H.Adj w (P.f 0) :=
    fun w hw hadj => max_path_not_adj_outside_start P hmax hw hadj.symm
  have hnok : ∀ w ∉ Set.range P.f, ¬ H.Adj w (P.f (Fin.last k)) :=
    fun w hw hadj => max_path_not_adj_outside_start P.reverse hmax (fun ⟨t, ht⟩ => hw ⟨t.rev, ht⟩)
      (by rw [P.reverse_zero]; exact hadj.symm)
  rcases (by omega : k = 8 ∨ k = 7 ∨ k = 6) with rfl | rfl | rfl
  · -- `k = 8` (spanning `9`-path `P`)
    by_cases hCyc : Nonempty (CycleVec H 9)
    · obtain ⟨Cyc⟩ := hCyc
      obtain ⟨a0, ha0A⟩ := hANe
      have hsurjC : Function.Surjective Cyc.f :=
        (Fintype.bijective_iff_injective_and_card Cyc.f).mpr ⟨Cyc.inj, by rw [Fintype.card_fin, hcardY]⟩ |>.2
      obtain ⟨i0, hi0⟩ := hsurjC ⟨a0, hASub ha0A⟩
      let PY : PathVec G 8 := {
        f := fun t => (Cyc.f ⟨(i0.1 + t.1) % 9, Nat.mod_lt _ (by omega)⟩).1
        inj := fun a b hab => by
          have := Cyc.inj (Subtype.ext hab)
          have hv := congrArg Fin.val this
          simp only at hv
          have ha : a.1 < 9 := a.2; have hb : b.1 < 9 := b.2; have hi : i0.1 < 9 := i0.2
          exact Fin.ext (by omega)
        adj := fun t => by
          have ha := Cyc.adj ⟨(i0.1 + t.1) % 9, Nat.mod_lt _ (by omega)⟩
          have hidx : (⟨((⟨(i0.1 + t.1) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9).1 + 1) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) =
              ⟨(i0.1 + t.succ.1) % 9, Nat.mod_lt _ (by omega)⟩ := by
            ext; simp [Fin.val_succ]; omega
          change H.Adj (Cyc.f ⟨(i0.1 + t.castSucc.1) % 9, _⟩) (Cyc.f ⟨(i0.1 + t.succ.1) % 9, _⟩)
          simpa only [Fin.val_castSucc, hidx] using ha }
      exact Or.inl ⟨a0, ha0A, PY, by
        dsimp only [PY]; have h0 : (i0.1 + (0 : Fin 9).1) % 9 = i0.1 := by simp [Nat.mod_eq_of_lt i0.2]
        have : (⟨(i0.1 + (0 : Fin 9).1) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) = i0 := Fin.ext h0
        rw [this, hi0], fun i => (Cyc.f _).2⟩
    · by_cases h0A : (P.f 0).1 ∈ A
      · obtain ⟨Q, hQ, hQm⟩ := liftP_nc10y G Y P
        exact Or.inl ⟨(P.f 0).1, h0A, Q, hQ 0, hQm⟩
      · by_cases h8A : (P.f (Fin.last 8)).1 ∈ A
        · obtain ⟨Q, hQ, hQm⟩ := liftP_nc10y G Y P.reverse
          exact Or.inl ⟨(P.f (Fin.last 8)).1, h8A, Q, by rw [hQ 0, P.reverse_zero], hQm⟩
        · have hnoOre := max_path_no_ore_nc10y hYconn (by omega) P hmax (Or.inr hCyc)
          obtain ⟨hm0_lt, hm8_lt, hn0_iff, hnk_iff, h0_f, h8_f, hdeg0, hdeg8, hnoOre_b⟩ :=
            end_masks_nc10y (by omega) P hnoOre hno0 hnok
          let m0 := maskOf (8 - 2) (fun j => if hj : j + 2 < 8 + 1 then decide (H.Adj (P.f 0) (P.f ⟨j + 2, hj⟩)) else false)
          let m8 := maskOf (8 - 2) (fun j => if hj : j + 1 < 8 + 1 then decide (H.Adj (P.f (Fin.last 8)) (P.f ⟨j + 1, hj⟩)) else false)
          let n0 := 2 ||| (m0 <<< 2)
          let n8 := (1 <<< 7) ||| (m8 <<< 1)
          have hdeg0_4 : 4 ≤ (List.range 8).countP (hasBit n0) := by
            rw [← hdeg0]; exact hHdeg4 (P.f 0) h0A
          have hdeg8_4 : 4 ≤ (List.range 8).countP (hasBit n8) := by
            change H.degree (P.f (Fin.last 8)) = (List.range 8).countP (hasBit n8) at hdeg8
            rw [← hdeg8]; exact hHdeg4 (P.f (Fin.last 8)) h8A
          have hsurj : Function.Surjective P.f :=
            (Fintype.bijective_iff_injective_and_card P.f).mpr ⟨P.inj, by rw [Fintype.card_fin, hcardY]⟩ |>.2
          obtain ⟨a0, ha0A⟩ := hANe
          obtain ⟨m, hm⟩ := hsurj ⟨a0, hASub ha0A⟩
          have hm1 : 1 ≤ m.1 := by
            by_contra hlt
            have hm0 : m = 0 := Fin.ext (by simp; omega)
            rw [hm0] at hm; exact h0A (hm ▸ ha0A)
          have hm7 : m.1 ≤ 7 := by
            by_contra hgt
            have hm8 : m = Fin.last 8 := Fin.ext (by simp [Fin.last]; omega)
            rw [hm8] at hm; exact h8A (hm ▸ ha0A)
          have hok_m := ok98_elim m0 m8 (allMask_true (allMask_true dec_t98 hm0_lt) hm8_lt)
            hdeg0_4 hdeg8_4 hnoOre_b (m.1 - 1) (List.mem_range.mpr (by omega))
          have hm_eq : m.1 - 1 + 1 = m.1 := by omega
          rw [hm_eq] at hok_m
          rcases hok_m with hpat | hcds
          · obtain ⟨Q, hQ0⟩ := ham9_of_pat98 P n0 n8
              (fun j hj => (hn0_iff j).mp hj)
              (fun j hj => by
                have hfl : (8 : Fin 9) = Fin.last 8 := Fin.ext rfl
                rw [hfl]; exact (hnk_iff j).mp hj)
              h0_f h8_f m hm1 hm7 hpat
            obtain ⟨QL, hQL, hQLm⟩ := liftP_nc10y G Y Q
            exact Or.inl ⟨a0, ha0A, QL, by rw [hQL 0, hQ0, hm], hQLm⟩
          · right
            refine cds3_of_checkTuples G Y P.f hsurj A (fun v => v == m.1)
              (fun j hj => by
                rw [beq_iff_eq] at hj
                have : j = m := Fin.ext hj
                rw [this, hm]; exact ha0A)
              (fun i => g98 n0 n8 i.1) (fun i j hij => ?_) ts98
              (fun t ht => by simpa using (List.all_eq_true.mp ts98_lt) t ht)
              hcds
            dsimp only [g98] at hij
            by_cases hi0 : i.1 = 0
            · rw [if_pos hi0, hasBit_or, show (1 : Nat) = 1 <<< 0 from rfl, hasBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hij
              have hi' : i = 0 := Fin.ext hi0; subst hi'
              rcases hij with hj0 | hbn0
              · left; exact Fin.ext (by omega)
              · right; exact (hn0_iff j).mp hbn0
            · by_cases hi8 : i.1 = 8
              · rw [if_neg hi0, if_pos hi8, hasBit_or, hasBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hij
                have hi' : i = Fin.last 8 := Fin.ext hi8; subst hi'
                rcases hij with hj8 | hbn8
                · left; exact Fin.ext (by simp [Fin.last]; omega)
                · right; exact (hnk_iff j).mp hbn8
              · rw [if_neg hi0, if_neg hi8] at hij
                simp only [hasBit_or, Bool.or_eq_true] at hij
                rcases hij with ((hpm | h0b) | h8b)
                · dsimp only [pathMask] at hpm
                  simp only [hasBit_or, Bool.or_eq_true, hasBit_two_pow, decide_eq_true_eq] at hpm
                  rcases hpm with (heq | h1) | h2
                  · left; exact Fin.ext heq
                  · split_ifs at h1 with hgt
                    · rw [hasBit_two_pow, decide_eq_true_eq] at h1
                      right; exact (pAdj_nc10y P i.1 j.1 (by omega) (by omega) (Or.inr (by omega)))
                    · simp [hasBit] at h1
                  · split_ifs at h2 with hlt
                    · rw [hasBit_two_pow, decide_eq_true_eq] at h2
                      right; exact (pAdj_nc10y P i.1 j.1 (by omega) (by omega) (Or.inl (by omega)))
                    · simp [hasBit] at h2
                · split_ifs at h0b with hn0i
                  · rw [hasBit_two_pow, decide_eq_true_eq] at h0b
                    have hj0 : j = 0 := Fin.ext h0b.symm
                    subst hj0; right; exact ((hn0_iff i).mp hn0i).symm
                  · simp [hasBit] at h0b
                · split_ifs at h8b with hn8i
                  · rw [hasBit_two_pow, decide_eq_true_eq] at h8b
                    have hj8 : j = Fin.last 8 := Fin.ext (by simp [Fin.last]; omega)
                    subst hj8; right; exact ((hnk_iff i).mp hn8i).symm
                  · simp [hasBit] at h8b
  · -- `k = 7`, `|W| = 1`
    right
    have hnoOre := max_path_no_ore_nc10y hYconn (by omega) P hmax (Or.inl (by omega))
    obtain ⟨hm0_lt, hm7_lt, hn0_iff, hnk_iff, _, _, hdeg0, hdeg7, hnoOre_b⟩ :=
      end_masks_nc10y (by omega) P hnoOre hno0 hnok
    let m0 := maskOf (7 - 2) (fun j => if hj : j + 2 < 7 + 1 then decide (H.Adj (P.f 0) (P.f ⟨j + 2, hj⟩)) else false)
    let m7 := maskOf (7 - 2) (fun j => if hj : j + 1 < 7 + 1 then decide (H.Adj (P.f (Fin.last 7)) (P.f ⟨j + 1, hj⟩)) else false)
    let n0 := 2 ||| (m0 <<< 2)
    let n7 := (1 <<< 6) ||| (m7 <<< 1)
    let WFin : Finset (Y : Set V) := Finset.univ.filter (fun w => w ∉ Set.range P.f)
    have hWcard : WFin.card = 1 := by
      have himg : (Finset.univ.image P.f).card = 8 := by
        rw [Finset.card_image_of_injective _ P.inj, Finset.card_univ, Fintype.card_fin]
      have hpart := (Finset.univ : Finset (Y : Set V)).card_filter_add_card_filter_not (fun w => w ∈ Set.range P.f)
      have heq : Finset.univ.filter (fun w => w ∈ Set.range P.f) = Finset.univ.image P.f := by
        ext x; simp
      have hW_eq : Finset.univ.filter (fun w : (Y : Set V) => ¬ w ∈ Set.range P.f) = WFin := rfl
      rw [heq, himg, hW_eq, Finset.card_univ, hcardY] at hpart
      omega
    obtain ⟨w8, hW8⟩ := Finset.card_eq_one.mp hWcard
    have hw8 : w8 ∉ Set.range P.f := by
      have hm : w8 ∈ WFin := by rw [hW8]; exact Finset.mem_singleton_self w8
      exact (Finset.mem_filter.mp hm).2
    obtain ⟨hm8_lt, hn8_iff, hn8_ind, hdeg8⟩ := w_mask_info_nc10y (by omega) P hmax w8 hw8
    let mw8 := maskOf (7 - 1) (fun j => if hj : j + 1 < 7 + 1 then decide (H.Adj w8 (P.f ⟨j + 1, hj⟩)) else false)
    let n8 := mw8 <<< 1
    have hdeg8_ge3 : 3 ≤ (List.range 7).countP (hasBit n8) := by
      rw [hdeg8]
      have hbij : (Finset.univ.filter (fun j : Fin 8 => H.Adj w8 (P.f j))).card = H.degree w8 := by
        rw [← H.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun j _ => P.f j) ?_ (fun _ _ _ _ h => P.inj h) ?_
        · intro j hj; exact (H.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hj).2
        · intro u hu
          have huP : u ∈ Set.range P.f := by_contra fun hnot => by
            have huW : u ∈ WFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
            rw [hW8, Finset.mem_singleton] at huW
            have hloop : H.Adj w8 u := (H.mem_neighborFinset _ _).mp hu
            rw [huW] at hloop; exact H.loopless.irrefl w8 hloop
          obtain ⟨j, hj⟩ := huP
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj ▸ (H.mem_neighborFinset _ _).mp hu⟩, hj⟩
      rw [hbij]; exact hHdeg3 w8
    have hn8_mem : n8 ∈ indep6_ge3 := indep6_ge3_mem hm8_lt hdeg8_ge3 hn8_ind
    have hdeg0_3 : 3 ≤ (List.range 7).countP (hasBit n0) := by rw [← hdeg0]; exact hHdeg3 (P.f 0)
    have hdeg7_3 : 3 ≤ (List.range 7).countP (hasBit n7) := by
      change H.degree (P.f (Fin.last 7)) = (List.range 7).countP (hasBit n7) at hdeg7
      rw [← hdeg7]; exact hHdeg3 (P.f (Fin.last 7))
    have hnoExt_b : ((!(List.range 6).any (fun i => decide (i ≥ 1) && hasBit n8 i && hasBit n0 (i + 1))) &&
        (!(List.range 7).any (fun i => decide (i ≥ 2) && hasBit n8 i && hasBit n7 (i - 1)))) = true := by
      rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', Bool.eq_false_iff, Bool.eq_false_iff]
      constructor
      · intro ha; rw [List.any_eq_true] at ha
        rcases ha with ⟨i, hi, hcond⟩
        rw [List.mem_range] at hi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨hi1, h8i⟩, h0i⟩
        have h1 : H.Adj w8 (P.f (⟨i, by omega⟩ : Fin 7).castSucc) := (hn8_iff ⟨i, by omega⟩).mp h8i
        have h2 : H.Adj (P.f 0) (P.f (⟨i, by omega⟩ : Fin 7).succ) := (hn0_iff ⟨i + 1, by omega⟩).mp h0i
        exact noExt0_nc10y P hmax hw8 ⟨i, by omega⟩ h1 h2
      · intro ha; rw [List.any_eq_true] at ha
        rcases ha with ⟨i, hi, hcond⟩
        rw [List.mem_range] at hi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨hi2, h8i⟩, h7i⟩
        have he1 : (⟨i - 1, by omega⟩ : Fin 7).succ = ⟨i, by omega⟩ := Fin.ext (by simp; omega)
        have he2 : (⟨i - 1, by omega⟩ : Fin 7).castSucc = ⟨i - 1, by omega⟩ := Fin.ext rfl
        have h1 : H.Adj w8 (P.f (⟨i - 1, by omega⟩ : Fin 7).succ) := by
          rw [he1]; exact (hn8_iff ⟨i, by omega⟩).mp h8i
        have h2 : H.Adj (P.f (Fin.last 7)) (P.f (⟨i - 1, by omega⟩ : Fin 7).castSucc) := by
          rw [he2]; exact (hnk_iff ⟨i - 1, by omega⟩).mp h7i
        exact noExtK_nc10y P hmax hw8 ⟨i - 1, by omega⟩ h1 h2
    have hok := ok97_elim m0 m7 n8 (allMask_true (allMask_true ((List.all_eq_true.mp dec_t97) n8 hn8_mem) hm0_lt) hm7_lt)
      hdeg0_3 hdeg7_3 hnoOre_b hnoExt_b
    let v : Fin 9 → (Y : Set V) := fun i => if h : i.1 ≤ 7 then P.f ⟨i.1, by omega⟩ else w8
    have hv_surj : Function.Surjective v := fun y => by
      by_cases hyP : y ∈ Set.range P.f
      · obtain ⟨j, rfl⟩ := hyP
        refine ⟨⟨j.1, by omega⟩, ?_⟩
        dsimp only [v]; rw [dif_pos (by omega)]
      · have hyW : y ∈ WFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyP⟩
        rw [hW8, Finset.mem_singleton] at hyW; subst hyW
        exact ⟨8, by dsimp only [v]; rw [dif_neg (by omega)]⟩
    have hw8A : w8.1 ∈ A := by
      by_contra hnot
      have h4 := hHdeg4 w8 hnot
      have hle3 : H.degree w8 ≤ 3 := by
        have hlt : H.degree w8 = (List.range 7).countP (hasBit n8) := by
          rw [hdeg8]
          rw [← H.card_neighborFinset_eq_degree]
          symm
          refine Finset.card_bij (fun j _ => P.f j) ?_ (fun _ _ _ _ h => P.inj h) ?_
          · intro j hj; exact (H.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hj).2
          · intro u hu
            have huP : u ∈ Set.range P.f := by_contra fun hnot => by
              have huW : u ∈ WFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
              rw [hW8, Finset.mem_singleton] at huW
              have hloop : H.Adj w8 u := (H.mem_neighborFinset _ _).mp hu
              rw [huW] at hloop; exact H.loopless.irrefl w8 hloop
            obtain ⟨j, hj⟩ := huP
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj ▸ (H.mem_neighborFinset _ _).mp hu⟩, hj⟩
        have hle' : (List.range 7).countP (hasBit n8) ≤ 3 := by
          have : indep6_ge3.all (fun x => decide ((List.range 7).countP (hasBit x) ≤ 3)) = true := by decide
          have := (List.all_eq_true.mp this) n8 hn8_mem
          exact decide_eq_true_eq.mp this
        omega
      omega
    refine cds3_of_checkTuples G Y v hv_surj A (fun x => x == 8)
      (fun j hj => by rw [beq_iff_eq] at hj; have : j = 8 := Fin.ext hj; rw [this]; dsimp only [v]; rw [dif_neg (by omega)]; exact hw8A)
      (fun i => g97 n0 n7 n8 i.1) (fun i j hij => ?_) ts97
      (fun t ht => by simpa using (List.all_eq_true.mp ts97_lt) t ht)
      hok
    dsimp only [g97] at hij
    by_cases hi0 : i.1 = 0
    · rw [if_pos hi0, hasBit_or, show (1 : Nat) = 1 <<< 0 from rfl, hasBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hij
      have hi' : i = 0 := Fin.ext hi0; subst hi'
      rcases hij with hj0 | hbn0
      · left; exact Fin.ext (by omega)
      · have hj8 : j.1 ≤ 7 := by
          by_contra hgt; have hj8' : j.1 = 8 := by omega
          have hlt2 : hasBit n0 8 = false := by
            dsimp only [n0]; rw [hasBit_or, hasBit_shiftLeft, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
            refine ⟨by decide, Or.inr ?_⟩
            rw [hasBit_eq_testBit, Nat.testBit_lt_two_pow (lt_trans hm0_lt (by decide : 2^5 < 2^6))]
          rw [hj8', hlt2] at hbn0; cases hbn0
        right; dsimp only [v]; rw [dif_pos (by omega), dif_pos hj8]
        exact (hn0_iff ⟨j.1, by omega⟩).mp hbn0
    · by_cases hi7 : i.1 = 7
      · rw [if_neg hi0, if_pos hi7, hasBit_or, hasBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hij
        have hi' : i = 7 := Fin.ext hi7; subst hi'
        rcases hij with hj7 | hbn7
        · left; exact Fin.ext (by omega)
        · have hj8 : j.1 ≤ 7 := by
            by_contra hgt; have hj8' : j.1 = 8 := by omega
            have hlt2 : hasBit n7 8 = false := by
              dsimp only [n7]; rw [hasBit_or, hasBit_two_pow, hasBit_shiftLeft, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
              refine ⟨by decide, Or.inr ?_⟩
              rw [hasBit_eq_testBit, Nat.testBit_lt_two_pow (lt_trans hm7_lt (by decide : 2^5 < 2^7))]
            rw [hj8', hlt2] at hbn7; cases hbn7
          right; dsimp only [v]; rw [dif_pos (by omega), dif_pos hj8]
          exact (hnk_iff ⟨j.1, by omega⟩).mp hbn7
      · by_cases hi8 : i.1 = 8
        · rw [if_neg hi0, if_neg hi7, if_pos hi8, hasBit_or, hasBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hij
          have hi' : i = 8 := Fin.ext hi8; subst hi'
          rcases hij with hj8 | hbn8
          · left; exact Fin.ext (by omega)
          · have hj8' : j.1 ≤ 7 := by
              by_contra hgt; have hj8e : j.1 = 8 := by omega
              have hlt2 : hasBit n8 8 = false := by
                dsimp only [n8]; rw [hasBit_shiftLeft]
                have hlt : hasBit mw8 7 = false := by
                  rw [hasBit_eq_testBit, Nat.testBit_lt_two_pow (lt_trans hm8_lt (by decide : 2^6 < 2^7))]
                simp [hlt]
              rw [hj8e, hlt2] at hbn8; cases hbn8
            right; dsimp only [v]; rw [dif_neg (by omega), dif_pos hj8']
            exact (hn8_iff ⟨j.1, by omega⟩).mp hbn8
        · rw [if_neg hi0, if_neg hi7, if_neg hi8] at hij
          simp only [hasBit_or, Bool.or_eq_true] at hij
          have hi7le : i.1 ≤ 7 := by omega
          rcases hij with ((hpm | h0b) | h7b) | h8b
          · dsimp only [pathMask] at hpm
            simp only [hasBit_or, Bool.or_eq_true, hasBit_two_pow, decide_eq_true_eq] at hpm
            rcases hpm with (heq | h1) | h2
            · left; exact Fin.ext heq
            · split_ifs at h1 with hgt
              · rw [hasBit_two_pow, decide_eq_true_eq] at h1
                right; dsimp only [v]; rw [dif_pos hi7le, dif_pos (by omega)]
                exact pAdj_nc10y P i.1 j.1 (by omega) (by omega) (Or.inr (by omega))
              · simp [hasBit] at h1
            · split_ifs at h2 with hlt
              · rw [hasBit_two_pow, decide_eq_true_eq] at h2
                right; dsimp only [v]; rw [dif_pos hi7le, dif_pos (by omega)]
                exact pAdj_nc10y P i.1 j.1 (by omega) (by omega) (Or.inl (by omega))
              · simp [hasBit] at h2
          · split_ifs at h0b with hn0i
            · rw [hasBit_two_pow, decide_eq_true_eq] at h0b
              have hj0 : j = 0 := Fin.ext h0b.symm; subst hj0
              right; dsimp only [v]; rw [dif_pos hi7le, dif_pos (by omega)]
              exact ((hn0_iff ⟨i.1, by omega⟩).mp hn0i).symm
            · simp [hasBit] at h0b
          · split_ifs at h7b with hn7i
            · rw [hasBit_two_pow, decide_eq_true_eq] at h7b
              have hj7 : j = 7 := Fin.ext h7b.symm; subst hj7
              right; dsimp only [v]; rw [dif_pos hi7le, dif_pos (by omega)]
              exact ((hnk_iff ⟨i.1, by omega⟩).mp hn7i).symm
            · simp [hasBit] at h7b
          · split_ifs at h8b with hn8i
            · rw [hasBit_two_pow, decide_eq_true_eq] at h8b
              have hj8 : j = 8 := Fin.ext h8b.symm; subst hj8
              right; dsimp only [v]; rw [dif_pos hi7le, dif_neg (by omega)]
              exact ((hn8_iff ⟨i.1, by omega⟩).mp hn8i).symm
            · simp [hasBit] at h8b
  · -- `k = 6`, `|W| = 2`
    right
    have hnoOre := max_path_no_ore_nc10y hYconn (by omega) P hmax (Or.inl (by omega))
    obtain ⟨hm0_lt, hm6_lt, hn0_iff, hnk_iff, _, _, hdeg0, hdeg6, hnoOre_b⟩ :=
      end_masks_nc10y (by omega) P hnoOre hno0 hnok
    let m0 := maskOf (6 - 2) (fun j => if hj : j + 2 < 6 + 1 then decide (H.Adj (P.f 0) (P.f ⟨j + 2, hj⟩)) else false)
    let m6 := maskOf (6 - 2) (fun j => if hj : j + 1 < 6 + 1 then decide (H.Adj (P.f (Fin.last 6)) (P.f ⟨j + 1, hj⟩)) else false)
    let n0 := 2 ||| (m0 <<< 2)
    let n6 := (1 <<< 5) ||| (m6 <<< 1)
    let WFin : Finset (Y : Set V) := Finset.univ.filter (fun w => w ∉ Set.range P.f)
    have hWcard : WFin.card = 2 := by
      have himg : (Finset.univ.image P.f).card = 7 := by
        rw [Finset.card_image_of_injective _ P.inj, Finset.card_univ, Fintype.card_fin]
      have hpart := (Finset.univ : Finset (Y : Set V)).card_filter_add_card_filter_not (fun w => w ∈ Set.range P.f)
      have heq : Finset.univ.filter (fun w => w ∈ Set.range P.f) = Finset.univ.image P.f := by
        ext x; simp
      have hW_eq : Finset.univ.filter (fun w : (Y : Set V) => ¬ w ∈ Set.range P.f) = WFin := rfl
      rw [heq, himg, hW_eq, Finset.card_univ, hcardY] at hpart
      omega
    obtain ⟨w7, w8, hw78, hW78⟩ := Finset.card_eq_two.mp hWcard
    have hw7m : w7 ∈ WFin := by rw [hW78]; exact Finset.mem_insert_self w7 {w8}
    have hw8m : w8 ∈ WFin := by rw [hW78]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self w8)
    have hw7 : w7 ∉ Set.range P.f := (Finset.mem_filter.mp hw7m).2
    have hw8 : w8 ∉ Set.range P.f := (Finset.mem_filter.mp hw8m).2
    obtain ⟨hm7_lt, hn7_iff, hn7_ind, hdeg7_p⟩ := w_mask_info_nc10y (by omega) P hmax w7 hw7
    obtain ⟨hm8_lt, hn8_iff, hn8_ind, hdeg8_p⟩ := w_mask_info_nc10y (by omega) P hmax w8 hw8
    let mw7 := maskOf (6 - 1) (fun j => if hj : j + 1 < 6 + 1 then decide (H.Adj w7 (P.f ⟨j + 1, hj⟩)) else false)
    let mw8 := maskOf (6 - 1) (fun j => if hj : j + 1 < 6 + 1 then decide (H.Adj w8 (P.f ⟨j + 1, hj⟩)) else false)
    let n7 := mw7 <<< 1
    let n8 := mw8 <<< 1
    have hdeg_split : ∀ (w : (Y : Set V)), w ∉ Set.range P.f → w ∈ WFin →
        H.degree w = (Finset.univ.filter (fun j : Fin 7 => H.Adj w (P.f j))).card +
          (if (w = w7 ∧ H.Adj w w8) ∨ (w = w8 ∧ H.Adj w w7) then 1 else 0) := by
      intro w hw hwW
      rw [← H.card_neighborFinset_eq_degree]
      have hdisj_nf : Disjoint (Finset.univ.filter (fun u : (Y : Set V) => u ∈ Set.range P.f ∧ H.Adj w u))
          (Finset.univ.filter (fun u : (Y : Set V) => u ∉ Set.range P.f ∧ H.Adj w u)) := by
        rw [Finset.disjoint_left]; intro u hu1 hu2
        exact (Finset.mem_filter.mp hu2).2.1 (Finset.mem_filter.mp hu1).2.1
      have hunion_nf : H.neighborFinset w =
          Finset.univ.filter (fun u : (Y : Set V) => u ∈ Set.range P.f ∧ H.Adj w u) ∪
          Finset.univ.filter (fun u : (Y : Set V) => u ∉ Set.range P.f ∧ H.Adj w u) := by
        ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, H.mem_neighborFinset]
        by_cases hu : u ∈ Set.range P.f <;> simp [hu]
      rw [hunion_nf, Finset.card_union_of_disjoint hdisj_nf]
      have h1 : (Finset.univ.filter (fun u : (Y : Set V) => u ∈ Set.range P.f ∧ H.Adj w u)).card =
          (Finset.univ.filter (fun j : Fin 7 => H.Adj w (P.f j))).card := by
        refine Finset.card_bij (fun u hu => Classical.choose (Finset.mem_filter.mp hu).2.1) ?_ ?_ ?_
        · intro u hu
          have hspec := Classical.choose_spec (Finset.mem_filter.mp hu).2.1
          have hadj : H.Adj w (P.f (Classical.choose (Finset.mem_filter.mp hu).2.1)) := by
            rw [hspec]; exact (Finset.mem_filter.mp hu).2.2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
        · intro u1 hu1 u2 hu2 heq
          have h1s := Classical.choose_spec (Finset.mem_filter.mp hu1).2.1
          have h2s := Classical.choose_spec (Finset.mem_filter.mp hu2).2.1
          rw [← h1s, ← h2s, heq]
        · intro j hj
          exact ⟨P.f j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, rfl⟩, (Finset.mem_filter.mp hj).2⟩,
            P.inj (Classical.choose_spec (show P.f j ∈ Set.range P.f from ⟨j, rfl⟩))⟩
      have h2 : (Finset.univ.filter (fun u : (Y : Set V) => u ∉ Set.range P.f ∧ H.Adj w u)).card =
          if (w = w7 ∧ H.Adj w w8) ∨ (w = w8 ∧ H.Adj w w7) then 1 else 0 := by
        rw [hW78, Finset.mem_insert, Finset.mem_singleton] at hwW
        rcases hwW with hweq | hweq
        · rw [hweq]
          have heq : Finset.univ.filter (fun u : (Y : Set V) => u ∉ Set.range P.f ∧ H.Adj w7 u) =
              if H.Adj w7 w8 then {w8} else ∅ := by
            split_ifs with ha
            · ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨huP, hadj⟩
                have huW : u ∈ WFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huP⟩
                rw [hW78, Finset.mem_insert, Finset.mem_singleton] at huW
                rcases huW with rfl | rfl
                · exact absurd hadj (H.loopless.irrefl _)
                · rfl
              · rintro rfl; exact ⟨hw8, ha⟩
            · rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
              rcases Finset.mem_filter.mp hu with ⟨_, huP, hadj⟩
              have huW : u ∈ WFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huP⟩
              rw [hW78, Finset.mem_insert, Finset.mem_singleton] at huW
              rcases huW with rfl | rfl
              · exact H.loopless.irrefl _ hadj
              · exact ha hadj
          rw [heq]; by_cases ha : H.Adj w7 w8 <;> simp [ha, hw78]
        · rw [hweq]
          have heq : Finset.univ.filter (fun u : (Y : Set V) => u ∉ Set.range P.f ∧ H.Adj w8 u) =
              if H.Adj w8 w7 then {w7} else ∅ := by
            split_ifs with ha
            · ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨huP, hadj⟩
                have huW : u ∈ WFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huP⟩
                rw [hW78, Finset.mem_insert, Finset.mem_singleton] at huW
                rcases huW with rfl | rfl
                · rfl
                · exact absurd hadj (H.loopless.irrefl _)
              · rintro rfl; exact ⟨hw7, ha⟩
            · rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
              rcases Finset.mem_filter.mp hu with ⟨_, huP, hadj⟩
              have huW : u ∈ WFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huP⟩
              rw [hW78, Finset.mem_insert, Finset.mem_singleton] at huW
              rcases huW with rfl | rfl
              · exact ha hadj
              · exact H.loopless.irrefl _ hadj
          rw [heq]; by_cases ha : H.Adj w8 w7 <;> simp [ha, hw78.symm]
      rw [h1, h2]
    have hdeg7_eq : H.degree w7 = (List.range 6).countP (hasBit n7) + (if H.Adj w7 w8 then 1 else 0) := by
      have hs := hdeg_split w7 hw7 (by rw [hW78]; exact Finset.mem_insert_self w7 {w8})
      rw [hdeg7_p, hs]
      congr 1; by_cases ha : H.Adj w7 w8 <;> simp [ha, hw78]
    have hdeg8_eq : H.degree w8 = (List.range 6).countP (hasBit n8) + (if H.Adj w7 w8 then 1 else 0) := by
      have hs := hdeg_split w8 hw8 (by rw [hW78]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self w8))
      rw [hdeg8_p, hs]
      congr 1; by_cases ha : H.Adj w7 w8 <;> simp [ha, hw78.symm, H.adj_comm]
    have hdeg0_3 : 3 ≤ (List.range 6).countP (hasBit n0) := by rw [← hdeg0]; exact hHdeg3 (P.f 0)
    have hdeg6_3 : 3 ≤ (List.range 6).countP (hasBit n6) := by
      change H.degree (P.f (Fin.last 6)) = (List.range 6).countP (hasBit n6) at hdeg6
      rw [← hdeg6]; exact hHdeg3 (P.f (Fin.last 6))
    have hnoExt_b : ((!(List.range 5).any (fun i => decide (i ≥ 1) && (hasBit n7 i || hasBit n8 i) && hasBit n0 (i + 1))) &&
        (!(List.range 6).any (fun i => decide (i ≥ 2) && (hasBit n7 i || hasBit n8 i) && hasBit n6 (i - 1)))) = true := by
      rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', Bool.eq_false_iff, Bool.eq_false_iff]
      constructor
      · intro ha; rw [List.any_eq_true] at ha
        rcases ha with ⟨i, hi, hcond⟩
        rw [List.mem_range] at hi
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨hi1, h7i | h8i⟩, h0i⟩
        · exact noExt0_nc10y P hmax hw7 ⟨i, by omega⟩
            ((hn7_iff ⟨i, by omega⟩).mp h7i) ((hn0_iff ⟨i + 1, by omega⟩).mp h0i)
        · exact noExt0_nc10y P hmax hw8 ⟨i, by omega⟩
            ((hn8_iff ⟨i, by omega⟩).mp h8i) ((hn0_iff ⟨i + 1, by omega⟩).mp h0i)
      · intro ha; rw [List.any_eq_true] at ha
        rcases ha with ⟨i, hi, hcond⟩
        rw [List.mem_range] at hi
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨hi2, hwi⟩, h6i⟩
        have he1 : (⟨i - 1, by omega⟩ : Fin 6).succ = ⟨i, by omega⟩ := Fin.ext (by simp; omega)
        have he2 : (⟨i - 1, by omega⟩ : Fin 6).castSucc = ⟨i - 1, by omega⟩ := Fin.ext rfl
        have h6' : H.Adj (P.f (Fin.last 6)) (P.f (⟨i - 1, by omega⟩ : Fin 6).castSucc) := by
          rw [he2]; exact (hnk_iff ⟨i - 1, by omega⟩).mp h6i
        rcases hwi with h7i | h8i
        · have h7' : H.Adj w7 (P.f (⟨i - 1, by omega⟩ : Fin 6).succ) := by
            rw [he1]; exact (hn7_iff ⟨i, by omega⟩).mp h7i
          exact noExtK_nc10y P hmax hw7 ⟨i - 1, by omega⟩ h7' h6'
        · have h8' : H.Adj w8 (P.f (⟨i - 1, by omega⟩ : Fin 6).succ) := by
            rw [he1]; exact (hn8_iff ⟨i, by omega⟩).mp h8i
          exact noExtK_nc10y P hmax hw8 ⟨i - 1, by omega⟩ h8' h6'
    let v : Fin 9 → (Y : Set V) := fun i =>
      if h6 : i.1 ≤ 6 then P.f ⟨i.1, by omega⟩ else if i.1 = 7 then w7 else w8
    have hv_surj : Function.Surjective v := fun y => by
      by_cases hyP : y ∈ Set.range P.f
      · obtain ⟨j, rfl⟩ := hyP
        exact ⟨⟨j.1, by omega⟩, by dsimp only [v]; rw [dif_pos (by omega)]⟩
      · have hyW : y ∈ WFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyP⟩
        rw [hW78, Finset.mem_insert, Finset.mem_singleton] at hyW
        rcases hyW with rfl | rfl
        · exact ⟨7, by dsimp only [v]; rw [dif_neg (by omega), if_pos (by simp)]⟩
        · exact ⟨8, by dsimp only [v]; rw [dif_neg (by omega), if_neg (by omega)]⟩
    by_cases he78 : H.Adj w7 w8
    · -- `e78 = true`: `dec_t96_1`
      have h7c : 2 ≤ (List.range 6).countP (hasBit n7) := by
        have := hHdeg3 w7; rw [hdeg7_eq, if_pos he78] at this; omega
      have h8c : 2 ≤ (List.range 6).countP (hasBit n8) := by
        have := hHdeg3 w8; rw [hdeg8_eq, if_pos he78] at this; omega
      have hn7_mem := indep5_ge2_mem hm7_lt h7c hn7_ind
      have hn8_mem := indep5_ge2_mem hm8_lt h8c hn8_ind
      have hok := ok96_elim n7 n8 true m0 m6 (allMask_true (allMask_true ((by
        have h := (List.all_eq_true.mp ((List.all_eq_true.mp dec_t96_1) n7 hn7_mem)) n8 hn8_mem
        have hnp : (List.range 6).any (fun i => decide (i ≥ 1) && hasBit n7 i &&
            (List.range 6).any (fun j => decide (j ≥ 1) && hasBit n8 j && (i != j) &&
              ((decide (i ≤ j) && decide (j - i ≤ 2)) || (decide (j ≤ i) && decide (i - j ≤ 2))))) = false := by
          rw [Bool.eq_false_iff]; intro ha; rw [List.any_eq_true] at ha
          rcases ha with ⟨i, hi, hcond1⟩
          rw [List.mem_range] at hi
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond1
          rcases hcond1 with ⟨⟨hi1, h7i⟩, hj⟩
          rw [List.any_eq_true] at hj
          obtain ⟨j, hjr, hcond⟩ := hj
          rw [List.mem_range] at hjr
          simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hcond
          rcases hcond with ⟨⟨⟨hj1, h8j⟩, hne⟩, hle | hge⟩
          · exact noPair2_nc10y P hmax hw78 hw7 hw8 he78 (i := i) (j := j) (by omega) (by omega) (by omega)
              ((hn7_iff ⟨i, by omega⟩).mp h7i) ((hn8_iff ⟨j, by omega⟩).mp h8j)
          · exact noPair2_nc10y P hmax hw78.symm hw8 hw7 he78.symm (i := j) (j := i) (by omega) (by omega) (by omega)
              ((hn8_iff ⟨j, by omega⟩).mp h8j) ((hn7_iff ⟨i, by omega⟩).mp h7i)
        rw [hnp, if_neg (by decide)] at h; exact h)) hm0_lt) hm6_lt)
        hdeg0_3 hdeg6_3 hnoOre_b hnoExt_b
      refine cds3_of_checkTuples G Y v hv_surj A (isDeg3_96 n0 n6 n7 n8 true) (fun j hj => by
        dsimp only [isDeg3_96] at hj
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hj
        rcases hj with (((⟨hj0, h⟩ | ⟨hj6, h⟩) | ⟨hj7, h⟩) | ⟨hj8, h⟩)
        · have : j = 0 := Fin.ext hj0; subst this
          by_contra hnot
          have hv0 : v 0 = P.f 0 := by simp [v]
          rw [hv0] at hnot; have := hHdeg4 (P.f 0) hnot
          change H.degree (P.f 0) = (List.range 6).countP (hasBit n0) at hdeg0
          rw [hdeg0] at this; omega
        · have : j = 6 := Fin.ext hj6; subst this
          by_contra hnot
          have hv6 : v 6 = P.f (Fin.last 6) := by simp [v]
          rw [hv6] at hnot; have := hHdeg4 (P.f (Fin.last 6)) hnot
          change H.degree (P.f (Fin.last 6)) = (List.range 6).countP (hasBit n6) at hdeg6
          rw [hdeg6] at this; omega
        · have : j = 7 := Fin.ext hj7; subst this
          by_contra hnot
          have hv7 : v 7 = w7 := by simp [v]
          rw [hv7] at hnot; have := hHdeg4 w7 hnot; rw [hdeg7_eq, if_pos he78] at this
          simp at h; omega
        · have : j = 8 := Fin.ext hj8; subst this
          by_contra hnot
          have hv8 : v 8 = w8 := by simp [v]
          rw [hv8] at hnot; have := hHdeg4 w8 hnot; rw [hdeg8_eq, if_pos he78] at this
          simp at h; omega)
        (fun i => g96 n0 n6 n7 n8 true i.1) (fun i j hij => ?_) ts96
        (fun t ht => by simpa using (List.all_eq_true.mp ts96_lt) t ht)
        hok
      -- verify `hms` for `g96`
      dsimp only [g96] at hij
      by_cases hi0 : i.1 = 0
      · rw [if_pos hi0, hasBit_or, show (1 : Nat) = 1 <<< 0 from rfl, hasBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hij
        have hi' : i = 0 := Fin.ext hi0; subst hi'
        rcases hij with hj0 | hbn0
        · left; exact Fin.ext (by omega)
        · have hj6 : j.1 ≤ 6 := by
            by_contra hgt
            have : hasBit n0 j.1 = false := by
              dsimp only [n0]; rw [hasBit_or, hasBit_shiftLeft, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
              refine ⟨by rw [show (2:Nat) = 1<<<1 from rfl, hasBit_two_pow]; exact decide_eq_false (by omega), Or.inr ?_⟩
              rw [hasBit_eq_testBit, Nat.testBit_lt_two_pow (lt_of_lt_of_le hm0_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
            rw [this] at hbn0; cases hbn0
          right; dsimp only [v]; rw [dif_pos (by omega), dif_pos hj6]
          exact (hn0_iff ⟨j.1, by omega⟩).mp hbn0
      · by_cases hi6 : i.1 = 6
        · rw [if_neg hi0, if_pos hi6, hasBit_or, hasBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hij
          have hi' : i = 6 := Fin.ext hi6; subst hi'
          rcases hij with hj6 | hbn6
          · left; exact Fin.ext (by omega)
          · have hj6' : j.1 ≤ 6 := by
              by_contra hgt
              have : hasBit n6 j.1 = false := by
                dsimp only [n6]; rw [hasBit_or, hasBit_two_pow, hasBit_shiftLeft, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
                refine ⟨decide_eq_false (by omega), Or.inr ?_⟩
                rw [hasBit_eq_testBit, Nat.testBit_lt_two_pow (lt_of_lt_of_le hm6_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
              rw [this] at hbn6; cases hbn6
            right; dsimp only [v]; rw [dif_pos (by omega), dif_pos hj6']
            exact (hnk_iff ⟨j.1, by omega⟩).mp hbn6
        · by_cases hi7 : i.1 = 7
          · rw [if_neg hi0, if_neg hi6, if_pos hi7, if_pos rfl, hasBit_or, hasBit_or, Bool.or_eq_true, Bool.or_eq_true,
              hasBit_two_pow, hasBit_two_pow, decide_eq_true_eq, decide_eq_true_eq] at hij
            have hi' : i = 7 := Fin.ext hi7; subst hi'
            rcases hij with (hj7 | hbn7) | hj8
            · left; exact Fin.ext (by omega)
            · have hj6' : j.1 ≤ 6 := by
                by_contra hgt
                have : hasBit n7 j.1 = false := by
                  dsimp only [n7]; rw [hasBit_shiftLeft, Bool.and_eq_false_iff]; right
                  rw [hasBit_eq_testBit, Nat.testBit_lt_two_pow (lt_of_lt_of_le hm7_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
                rw [this] at hbn7; cases hbn7
              right; dsimp only [v]; rw [dif_neg (by omega), if_pos (by simp), dif_pos hj6']
              exact (hn7_iff ⟨j.1, by omega⟩).mp hbn7
            · right; have hj8' : j = 8 := Fin.ext (by omega); subst hj8'
              dsimp only [v]; rw [dif_neg (by omega), if_pos (by simp), dif_neg (by omega), if_neg (by simp)]; exact he78
          · by_cases hi8 : i.1 = 8
            · rw [if_neg hi0, if_neg hi6, if_neg hi7, if_pos hi8, if_pos rfl, hasBit_or, hasBit_or, Bool.or_eq_true, Bool.or_eq_true,
                hasBit_two_pow, hasBit_two_pow, decide_eq_true_eq, decide_eq_true_eq] at hij
              have hi' : i = 8 := Fin.ext hi8; subst hi'
              rcases hij with (hj8 | hbn8) | hj7
              · left; exact Fin.ext (by omega)
              · have hj6' : j.1 ≤ 6 := by
                  by_contra hgt
                  have : hasBit n8 j.1 = false := by
                    dsimp only [n8]; rw [hasBit_shiftLeft, Bool.and_eq_false_iff]; right
                    rw [hasBit_eq_testBit, Nat.testBit_lt_two_pow (lt_of_lt_of_le hm8_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
                  rw [this] at hbn8; cases hbn8
                right; dsimp only [v]; rw [dif_neg (by omega), if_neg (by simp), dif_pos hj6']
                exact (hn8_iff ⟨j.1, by omega⟩).mp hbn8
              · right; have hj7' : j = 7 := Fin.ext (by omega); subst hj7'
                dsimp only [v]; rw [dif_neg (by omega), if_neg (by simp), dif_neg (by omega), if_pos (by simp)]; exact he78.symm
            · rw [if_neg hi0, if_neg hi6, if_neg hi7, if_neg hi8] at hij
              simp only [hasBit_or, Bool.or_eq_true] at hij
              have hi6le : i.1 ≤ 6 := by omega
              rcases hij with (((hpm | h0b) | h6b) | h7b) | h8b
              · dsimp only [pathMask] at hpm
                simp only [hasBit_or, Bool.or_eq_true, hasBit_two_pow, decide_eq_true_eq] at hpm
                rcases hpm with (heq | h1) | h2
                · left; exact Fin.ext heq
                · split_ifs at h1 with hgt
                  · rw [hasBit_two_pow, decide_eq_true_eq] at h1
                    right; dsimp only [v]; rw [dif_pos hi6le, dif_pos (by omega)]
                    exact pAdj_nc10y P i.1 j.1 (by omega) (by omega) (Or.inr (by omega))
                  · simp [hasBit] at h1
                · split_ifs at h2 with hlt
                  · rw [hasBit_two_pow, decide_eq_true_eq] at h2
                    right; dsimp only [v]; rw [dif_pos hi6le, dif_pos (by omega)]
                    exact pAdj_nc10y P i.1 j.1 (by omega) (by omega) (Or.inl (by omega))
                  · simp [hasBit] at h2
              · split_ifs at h0b with hn0i
                · rw [hasBit_two_pow, decide_eq_true_eq] at h0b
                  have hj0 : j = 0 := Fin.ext h0b.symm; subst hj0
                  right; dsimp only [v]; rw [dif_pos hi6le, dif_pos (by omega)]
                  exact ((hn0_iff ⟨i.1, by omega⟩).mp hn0i).symm
                · simp [hasBit] at h0b
              · split_ifs at h6b with hn6i
                · rw [hasBit_two_pow, decide_eq_true_eq] at h6b
                  have hj6 : j = 6 := Fin.ext h6b.symm; subst hj6
                  right; dsimp only [v]; rw [dif_pos hi6le, dif_pos (by omega)]
                  exact ((hnk_iff ⟨i.1, by omega⟩).mp hn6i).symm
                · simp [hasBit] at h6b
              · split_ifs at h7b with hn7i
                · rw [hasBit_two_pow, decide_eq_true_eq] at h7b
                  have hj7 : j = 7 := Fin.ext (by omega); subst hj7
                  right; dsimp only [v]; rw [dif_pos hi6le, dif_neg (by omega), if_pos (by simp)]
                  exact ((hn7_iff ⟨i.1, by omega⟩).mp hn7i).symm
                · simp [hasBit] at h7b
              · split_ifs at h8b with hn8i
                · rw [hasBit_two_pow, decide_eq_true_eq] at h8b
                  have hj8 : j = 8 := Fin.ext (by omega); subst hj8
                  right; dsimp only [v]; rw [dif_pos hi6le, dif_neg (by omega), if_neg (by simp)]
                  exact ((hn8_iff ⟨i.1, by omega⟩).mp hn8i).symm
                · simp [hasBit] at h8b
    · -- `e78 = false`: `dec_t96_0` (`n7 = 42, n8 = 42`)
      have h7c : 3 ≤ (List.range 6).countP (hasBit n7) := by
        have := hHdeg3 w7; rw [hdeg7_eq, if_neg he78] at this; omega
      have h8c : 3 ≤ (List.range 6).countP (hasBit n8) := by
        have := hHdeg3 w8; rw [hdeg8_eq, if_neg he78] at this; omega
      have hn7_eq : n7 = 42 := indep5_ge3_eq hm7_lt h7c hn7_ind
      have hn8_eq : n8 = 42 := indep5_ge3_eq hm8_lt h8c hn8_ind
      have hnoExt_b' : ((!(List.range 5).any (fun i => decide (i ≥ 1) && (hasBit 42 i || hasBit 42 i) && hasBit n0 (i + 1))) &&
          (!(List.range 6).any (fun i => decide (i ≥ 2) && (hasBit 42 i || hasBit 42 i) && hasBit n6 (i - 1)))) = true := by
        rw [hn7_eq, hn8_eq] at hnoExt_b; exact hnoExt_b
      have hok := ok96_elim 42 42 false m0 m6 (allMask_true (allMask_true dec_t96_0 hm0_lt) hm6_lt)
        hdeg0_3 hdeg6_3 hnoOre_b hnoExt_b'
      refine cds3_of_checkTuples G Y v hv_surj A (isDeg3_96 n0 n6 42 42 false) (fun j hj => by
        dsimp only [isDeg3_96] at hj
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hj
        rcases hj with (((⟨hj0, h⟩ | ⟨hj6, h⟩) | ⟨hj7, _⟩) | ⟨hj8, _⟩)
        · have : j = 0 := Fin.ext hj0; subst this
          by_contra hnot
          have hv0 : v 0 = P.f 0 := by simp [v]
          rw [hv0] at hnot; have := hHdeg4 (P.f 0) hnot
          change H.degree (P.f 0) = (List.range 6).countP (hasBit n0) at hdeg0
          rw [hdeg0] at this; omega
        · have : j = 6 := Fin.ext hj6; subst this
          by_contra hnot
          have hv6 : v 6 = P.f (Fin.last 6) := by simp [v]
          rw [hv6] at hnot; have := hHdeg4 (P.f (Fin.last 6)) hnot
          change H.degree (P.f (Fin.last 6)) = (List.range 6).countP (hasBit n6) at hdeg6
          rw [hdeg6] at this; omega
        · have : j = 7 := Fin.ext hj7; subst this
          by_contra hnot
          have hv7 : v 7 = w7 := by simp [v]
          rw [hv7] at hnot; have := hHdeg4 w7 hnot; rw [hdeg7_eq, if_neg he78, hn7_eq] at this
          have : (List.range 6).countP (hasBit 42) = 3 := by decide
          omega
        · have : j = 8 := Fin.ext hj8; subst this
          by_contra hnot
          have hv8 : v 8 = w8 := by simp [v]
          rw [hv8] at hnot; have := hHdeg4 w8 hnot; rw [hdeg8_eq, if_neg he78, hn8_eq] at this
          have : (List.range 6).countP (hasBit 42) = 3 := by decide
          omega)
        (fun i => g96 n0 n6 42 42 false i.1) (fun i j hij => ?_) ts96
        (fun t ht => by simpa using (List.all_eq_true.mp ts96_lt) t ht)
        hok
      dsimp only [g96] at hij
      by_cases hi0 : i.1 = 0
      · rw [if_pos hi0, hasBit_or, show (1 : Nat) = 1 <<< 0 from rfl, hasBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hij
        have hi' : i = 0 := Fin.ext hi0; subst hi'
        rcases hij with hj0 | hbn0
        · left; exact Fin.ext (by omega)
        · have hj6 : j.1 ≤ 6 := by
            by_contra hgt
            have : hasBit n0 j.1 = false := by
              dsimp only [n0]; rw [hasBit_or, hasBit_shiftLeft, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
              refine ⟨by rw [show (2:Nat) = 1<<<1 from rfl, hasBit_two_pow]; exact decide_eq_false (by omega), Or.inr ?_⟩
              rw [hasBit_eq_testBit, Nat.testBit_lt_two_pow (lt_of_lt_of_le hm0_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
            rw [this] at hbn0; cases hbn0
          right; dsimp only [v]; rw [dif_pos (by omega), dif_pos hj6]
          exact (hn0_iff ⟨j.1, by omega⟩).mp hbn0
      · by_cases hi6 : i.1 = 6
        · rw [if_neg hi0, if_pos hi6, hasBit_or, hasBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hij
          have hi' : i = 6 := Fin.ext hi6; subst hi'
          rcases hij with hj6 | hbn6
          · left; exact Fin.ext (by omega)
          · have hj6' : j.1 ≤ 6 := by
              by_contra hgt
              have : hasBit n6 j.1 = false := by
                dsimp only [n6]; rw [hasBit_or, hasBit_two_pow, hasBit_shiftLeft, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
                refine ⟨decide_eq_false (by omega), Or.inr ?_⟩
                rw [hasBit_eq_testBit, Nat.testBit_lt_two_pow (lt_of_lt_of_le hm6_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
              rw [this] at hbn6; cases hbn6
            right; dsimp only [v]; rw [dif_pos (by omega), dif_pos hj6']
            exact (hnk_iff ⟨j.1, by omega⟩).mp hbn6
        · by_cases hi7 : i.1 = 7
          · rw [if_neg hi0, if_neg hi6, if_pos hi7, if_neg (by decide : ¬false = true), Nat.or_zero,
              hasBit_or, Bool.or_eq_true, hasBit_two_pow, decide_eq_true_eq] at hij
            have hi' : i = 7 := Fin.ext hi7; subst hi'
            rcases hij with hj7 | hbn7
            · left; exact Fin.ext (by omega)
            · have hj6' : j.1 ≤ 6 := by
                by_contra hgt
                have : hasBit 42 j.1 = false := by
                  rcases (by omega : j.1 = 7 ∨ j.1 = 8) with h | h <;> rw [h] <;> decide
                rw [this] at hbn7; cases hbn7
              right; dsimp only [v]; rw [dif_neg (by omega), if_pos (by simp), dif_pos hj6']
              exact (hn7_iff ⟨j.1, by omega⟩).mp (hn7_eq.symm ▸ hbn7)
          · by_cases hi8 : i.1 = 8
            · rw [if_neg hi0, if_neg hi6, if_neg hi7, if_pos hi8, if_neg (by decide : ¬false = true), Nat.or_zero,
                hasBit_or, Bool.or_eq_true, hasBit_two_pow, decide_eq_true_eq] at hij
              have hi' : i = 8 := Fin.ext hi8; subst hi'
              rcases hij with hj8 | hbn8
              · left; exact Fin.ext (by omega)
              · have hj6' : j.1 ≤ 6 := by
                  by_contra hgt
                  have : hasBit 42 j.1 = false := by
                    rcases (by omega : j.1 = 7 ∨ j.1 = 8) with h | h <;> rw [h] <;> decide
                  rw [this] at hbn8; cases hbn8
                right; dsimp only [v]; rw [dif_neg (by omega), if_neg (by simp), dif_pos hj6']
                exact (hn8_iff ⟨j.1, by omega⟩).mp (hn8_eq.symm ▸ hbn8)
            · rw [if_neg hi0, if_neg hi6, if_neg hi7, if_neg hi8] at hij
              simp only [hasBit_or, Bool.or_eq_true] at hij
              have hi6le : i.1 ≤ 6 := by omega
              rcases hij with (((hpm | h0b) | h6b) | h7b) | h8b
              · dsimp only [pathMask] at hpm
                simp only [hasBit_or, Bool.or_eq_true, hasBit_two_pow, decide_eq_true_eq] at hpm
                rcases hpm with (heq | h1) | h2
                · left; exact Fin.ext heq
                · split_ifs at h1 with hgt
                  · rw [hasBit_two_pow, decide_eq_true_eq] at h1
                    right; dsimp only [v]; rw [dif_pos hi6le, dif_pos (by omega)]
                    exact pAdj_nc10y P i.1 j.1 (by omega) (by omega) (Or.inr (by omega))
                  · simp [hasBit] at h1
                · split_ifs at h2 with hlt
                  · rw [hasBit_two_pow, decide_eq_true_eq] at h2
                    right; dsimp only [v]; rw [dif_pos hi6le, dif_pos (by omega)]
                    exact pAdj_nc10y P i.1 j.1 (by omega) (by omega) (Or.inl (by omega))
                  · simp [hasBit] at h2
              · split_ifs at h0b with hn0i
                · rw [hasBit_two_pow, decide_eq_true_eq] at h0b
                  have hj0 : j = 0 := Fin.ext h0b.symm; subst hj0
                  right; dsimp only [v]; rw [dif_pos hi6le, dif_pos (by omega)]
                  exact ((hn0_iff ⟨i.1, by omega⟩).mp hn0i).symm
                · simp [hasBit] at h0b
              · split_ifs at h6b with hn6i
                · rw [hasBit_two_pow, decide_eq_true_eq] at h6b
                  have hj6 : j = 6 := Fin.ext h6b.symm; subst hj6
                  right; dsimp only [v]; rw [dif_pos hi6le, dif_pos (by omega)]
                  exact ((hnk_iff ⟨i.1, by omega⟩).mp hn6i).symm
                · simp [hasBit] at h6b
              · split_ifs at h7b with hn7i
                · rw [hasBit_two_pow, decide_eq_true_eq] at h7b
                  have hj7 : j = 7 := Fin.ext (by omega); subst hj7
                  right; dsimp only [v]; rw [dif_pos hi6le, dif_neg (by omega), if_pos (by simp)]
                  exact ((hn7_iff ⟨i.1, by omega⟩).mp (hn7_eq.symm ▸ hn7i)).symm
                · simp [hasBit] at h7b
              · split_ifs at h8b with hn8i
                · rw [hasBit_two_pow, decide_eq_true_eq] at h8b
                  have hj8 : j = 8 := Fin.ext (by omega); subst hj8
                  right; dsimp only [v]; rw [dif_pos hi6le, dif_neg (by omega), if_neg (by simp)]
                  exact ((hn8_iff ⟨i.1, by omega⟩).mp (hn8_eq.symm ▸ hn8i)).symm
                · simp [hasBit] at h8b

private def g109 (n0 n9 i : Nat) : Nat :=
  if i = 0 then (1 ||| n0)
  else if i = 9 then ((1 <<< 9) ||| n9)
  else pathMask 10 i ||| (if hasBit n0 i then 1 <<< 0 else 0) ||| (if hasBit n9 i then 1 <<< 9 else 0)

private def g108 (n0 n8 n9 i : Nat) : Nat :=
  if i = 0 then (1 ||| n0)
  else if i = 8 then ((1 <<< 8) ||| n8)
  else if i = 9 then ((1 <<< 9) ||| n9)
  else pathMask 9 i |||
    (if hasBit n0 i then 1 <<< 0 else 0) |||
    (if hasBit n8 i then 1 <<< 8 else 0) |||
    (if hasBit n9 i then 1 <<< 9 else 0)

private def g107 (n0 n7 n8 n9 : Nat) (e89 : Bool) (i : Nat) : Nat :=
  if i = 0 then (1 ||| n0)
  else if i = 7 then ((1 <<< 7) ||| n7)
  else if i = 8 then ((1 <<< 8) ||| n8) ||| (if e89 then 1 <<< 9 else 0)
  else if i = 9 then ((1 <<< 9) ||| n9) ||| (if e89 then 1 <<< 8 else 0)
  else pathMask 8 i |||
    (if hasBit n0 i then 1 <<< 0 else 0) ||| (if hasBit n7 i then 1 <<< 7 else 0) |||
    (if hasBit n8 i then 1 <<< 8 else 0) ||| (if hasBit n9 i then 1 <<< 9 else 0)

private def g106 (n0 n6 n7 n8 n9 : Nat) (e78 e89 e79 : Bool) (i : Nat) : Nat :=
  if i = 0 then (1 ||| n0)
  else if i = 6 then ((1 <<< 6) ||| n6)
  else if i = 7 then ((1 <<< 7) ||| n7) ||| (if e78 then 1 <<< 8 else 0) ||| (if e79 then 1 <<< 9 else 0)
  else if i = 8 then ((1 <<< 8) ||| n8) ||| (if e78 then 1 <<< 7 else 0) ||| (if e89 then 1 <<< 9 else 0)
  else if i = 9 then ((1 <<< 9) ||| n9) ||| (if e79 then 1 <<< 7 else 0) ||| (if e89 then 1 <<< 8 else 0)
  else pathMask 7 i |||
    (if hasBit n0 i then 1 <<< 0 else 0) ||| (if hasBit n6 i then 1 <<< 6 else 0) |||
    (if hasBit n7 i then 1 <<< 7 else 0) ||| (if hasBit n8 i then 1 <<< 8 else 0) |||
    (if hasBit n9 i then 1 <<< 9 else 0)

private def isDeg3_108 (n0 n8 n9 : Nat) (v : Nat) : Bool :=
  (v == 0 && ((List.range 8).countP (hasBit n0) == 3)) ||
  (v == 8 && ((List.range 8).countP (hasBit n8) == 3)) ||
  (v == 9 && ((List.range 8).countP (hasBit n9) == 3))

private def isDeg3_107 (n0 n7 n8 n9 : Nat) (e89 : Bool) (v : Nat) : Bool :=
  (v == 0 && ((List.range 7).countP (hasBit n0) == 3)) ||
  (v == 7 && ((List.range 7).countP (hasBit n7) == 3)) ||
  (v == 8 && ((List.range 7).countP (hasBit n8) + (if e89 then 1 else 0) == 3)) ||
  (v == 9 && ((List.range 7).countP (hasBit n9) + (if e89 then 1 else 0) == 3))

private def isDeg3_106 (n0 n6 : Nat) (v : Nat) : Bool :=
  (v == 0 && ((List.range 6).countP (hasBit n0) == 3)) ||
  (v == 6 && ((List.range 6).countP (hasBit n6) == 3))

private def noPairW7 (nx ny d : Nat) : Bool :=
  !(List.range 7).any (fun i => i >= 1 && hasBit nx i &&
    (List.range 7).any (fun j => j >= 1 && hasBit ny j && i != j && ((i <= j && j - i <= d) || (j <= i && i - j <= d))))

private theorem dec_ok107_deg89 : indep6_ge2.all (fun x => indep6_ge2.all (fun y =>
    !(decide (3 ≤ (List.range 7).countP (hasBit x)) && decide (3 ≤ (List.range 7).countP (hasBit y)) &&
      noPairW7 x y 2))) = true := by decide

private theorem dec_t106_deg3_0 : allMask 4 (fun m0 => allMask 4 (fun m6 =>
    let n0 := 2 ||| (m0 <<< 2); let n6 := 32 ||| (m6 <<< 1)
    let deg0 := (List.range 6).countP (hasBit n0); let deg6 := (List.range 6).countP (hasBit n6)
    let noOre := !(List.range 5).any (fun i => i >= 1 && hasBit n0 (i + 1) && hasBit n6 i)
    let noExt := !(List.range 5).any (fun i => i >= 1 && (hasBit 42 i || hasBit 42 i || hasBit 42 i) && hasBit n0 (i + 1)) &&
                 !(List.range 6).any (fun i => i >= 2 && (hasBit 42 i || hasBit 42 i || hasBit 42 i) && hasBit n6 (i - 1))
    if deg0 < 3 || deg6 < 3 || !noOre || !noExt then true else (deg0 == 3 || deg6 == 3))) = true := by decide

private theorem dec_t106_deg3_1 : indep5_ge2.all (fun n7 => indep5_ge2.all (fun n8 =>
    allMask 4 (fun m0 => allMask 4 (fun m6 =>
      let n0 := 2 ||| (m0 <<< 2); let n6 := 32 ||| (m6 <<< 1)
      let deg0 := (List.range 6).countP (hasBit n0); let deg6 := (List.range 6).countP (hasBit n6)
      let noOre := !(List.range 5).any (fun i => i >= 1 && hasBit n0 (i + 1) && hasBit n6 i)
      let noExt := !(List.range 5).any (fun i => i >= 1 && (hasBit n7 i || hasBit n8 i || hasBit 42 i) && hasBit n0 (i + 1)) &&
                   !(List.range 6).any (fun i => i >= 2 && (hasBit n7 i || hasBit n8 i || hasBit 42 i) && hasBit n6 (i - 1))
      if deg0 < 3 || deg6 < 3 || !noOre || !noExt then true else (deg0 == 3 || deg6 == 3))))) = true := by decide

private theorem dec_t106_deg3_2 : indep5_ge1.all (fun n7 => indep5_ge1.all (fun n8 => indep5_ge1.all (fun n9 =>
    if (List.range 6).countP (hasBit n7) + 1 < 3 || (List.range 6).countP (hasBit n8) + 2 < 3 ||
       (List.range 6).countP (hasBit n9) + 1 < 3 || !noPairW n7 n8 2 || !noPairW n8 n9 2 || !noPairW n7 n9 3
    then true else allMask 4 (fun m0 => allMask 4 (fun m6 =>
      let n0 := 2 ||| (m0 <<< 2); let n6 := 32 ||| (m6 <<< 1)
      let deg0 := (List.range 6).countP (hasBit n0); let deg6 := (List.range 6).countP (hasBit n6)
      let noOre := !(List.range 5).any (fun i => i >= 1 && hasBit n0 (i + 1) && hasBit n6 i)
      let noExt := !(List.range 5).any (fun i => i >= 1 && (hasBit n7 i || hasBit n8 i || hasBit n9 i) && hasBit n0 (i + 1)) &&
                   !(List.range 6).any (fun i => i >= 2 && (hasBit n7 i || hasBit n8 i || hasBit n9 i) && hasBit n6 (i - 1))
      if deg0 < 3 || deg6 < 3 || !noOre || !noExt then true else (deg0 == 3 || deg6 == 3)))))) = true := by decide

private theorem dec_t106_deg3_3 : indep5_ge1.all (fun n7 => indep5_ge1.all (fun n8 => indep5_ge1.all (fun n9 =>
    if (List.range 6).countP (hasBit n7) + 2 < 3 || (List.range 6).countP (hasBit n8) + 2 < 3 ||
       (List.range 6).countP (hasBit n9) + 2 < 3 || !noPairW n7 n8 3 || !noPairW n8 n9 3 || !noPairW n7 n9 3
    then true else allMask 4 (fun m0 => allMask 4 (fun m6 =>
      let n0 := 2 ||| (m0 <<< 2); let n6 := 32 ||| (m6 <<< 1)
      let deg0 := (List.range 6).countP (hasBit n0); let deg6 := (List.range 6).countP (hasBit n6)
      let noOre := !(List.range 5).any (fun i => i >= 1 && hasBit n0 (i + 1) && hasBit n6 i)
      let noExt := !(List.range 5).any (fun i => i >= 1 && (hasBit n7 i || hasBit n8 i || hasBit n9 i) && hasBit n0 (i + 1)) &&
                   !(List.range 6).any (fun i => i >= 2 && (hasBit n7 i || hasBit n8 i || hasBit n9 i) && hasBit n6 (i - 1))
      if deg0 < 3 || deg6 < 3 || !noOre || !noExt then true else (deg0 == 3 || deg6 == 3)))))) = true := by decide

private lemma ok109_elim (m0 m9 : Nat)
    (hok : ok109 m0 m9 = true)
    (hd0 : 4 ≤ (List.range 9).countP (hasBit (2 ||| (m0 <<< 2))))
    (hd9 : 4 ≤ (List.range 9).countP (hasBit ((1 <<< 8) ||| (m9 <<< 1))))
    (hore : ((!(List.range 8).any (fun i => decide (i ≥ 1) && hasBit (2 ||| (m0 <<< 2)) (i + 1) && hasBit ((1 <<< 8) ||| (m9 <<< 1)) i)) = true)) :
    ∀ m ∈ List.range 8,
      pat109 (2 ||| (m0 <<< 2)) ((1 <<< 8) ||| (m9 <<< 1)) (m + 1) = true ∨
      checkTuples4 (g109 (2 ||| (m0 <<< 2)) ((1 <<< 8) ||| (m9 <<< 1)) 0)
        (g109 (2 ||| (m0 <<< 2)) ((1 <<< 8) ||| (m9 <<< 1)) 1)
        (g109 (2 ||| (m0 <<< 2)) ((1 <<< 8) ||| (m9 <<< 1)) 2)
        (g109 (2 ||| (m0 <<< 2)) ((1 <<< 8) ||| (m9 <<< 1)) 3)
        (g109 (2 ||| (m0 <<< 2)) ((1 <<< 8) ||| (m9 <<< 1)) 4)
        (g109 (2 ||| (m0 <<< 2)) ((1 <<< 8) ||| (m9 <<< 1)) 5)
        (g109 (2 ||| (m0 <<< 2)) ((1 <<< 8) ||| (m9 <<< 1)) 6)
        (g109 (2 ||| (m0 <<< 2)) ((1 <<< 8) ||| (m9 <<< 1)) 7)
        (g109 (2 ||| (m0 <<< 2)) ((1 <<< 8) ||| (m9 <<< 1)) 8)
        (g109 (2 ||| (m0 <<< 2)) ((1 <<< 8) ||| (m9 <<< 1)) 9) (fun v => v == m + 1) ts109 = true := by
  have hd9' : 4 ≤ (List.range 9).countP (hasBit (256 ||| (m9 <<< 1))) := hd9
  have hore' : ((!(List.range 8).any (fun i => decide (i ≥ 1) && hasBit (2 ||| (m0 <<< 2)) (i + 1) && hasBit (256 ||| (m9 <<< 1)) i)) = true) := hore
  dsimp only [ok109] at hok
  rw [if_neg (by
    intro hbad
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hbad
    rcases hbad with (h1 | h2) | h3
    · omega
    · omega
    · rw [h3] at hore'; cases hore')] at hok
  intro m hm
  have := (List.all_eq_true.mp hok) m hm
  rw [Bool.or_eq_true] at this
  exact this

private lemma ok108_elim (m0 m8 n9 : Nat)
    (hok : ok108 m0 m8 = true)
    (hd0 : 3 ≤ (List.range 8).countP (hasBit (2 ||| (m0 <<< 2))))
    (hd8 : 3 ≤ (List.range 8).countP (hasBit ((1 <<< 7) ||| (m8 <<< 1))))
    (hore : ((!(List.range 7).any (fun i => decide (i ≥ 1) && hasBit (2 ||| (m0 <<< 2)) (i + 1) && hasBit ((1 <<< 7) ||| (m8 <<< 1)) i)) = true))
    (hn9 : n9 ∈ indep7_ge3)
    (hext : ((!(List.range 7).any (fun i => decide (i ≥ 1) && hasBit n9 i && hasBit (2 ||| (m0 <<< 2)) (i + 1))) &&
        (!(List.range 8).any (fun i => decide (i ≥ 2) && hasBit n9 i && hasBit ((1 <<< 7) ||| (m8 <<< 1)) (i - 1)))) = true) :
    if ((List.range 8).countP (hasBit (2 ||| (m0 <<< 2))) == 4 &&
        (List.range 8).countP (hasBit ((1 <<< 7) ||| (m8 <<< 1))) == 4 &&
        (List.range 8).countP (hasBit n9) == 4) then
      ∀ m ∈ List.range 10,
        checkTuples4 (g108 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) n9 0)
          (g108 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) n9 1)
          (g108 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) n9 2)
          (g108 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) n9 3)
          (g108 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) n9 4)
          (g108 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) n9 5)
          (g108 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) n9 6)
          (g108 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) n9 7)
          (g108 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) n9 8)
          (g108 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) n9 9) (fun v => v == m) ts108 = true
    else
      checkTuples4 (g108 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) n9 0)
        (g108 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) n9 1)
        (g108 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) n9 2)
        (g108 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) n9 3)
        (g108 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) n9 4)
        (g108 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) n9 5)
        (g108 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) n9 6)
        (g108 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) n9 7)
        (g108 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) n9 8)
        (g108 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) n9 9)
        (isDeg3_108 (2 ||| (m0 <<< 2)) ((1 <<< 7) ||| (m8 <<< 1)) n9) ts108 = true := by
  have hd8' : 3 ≤ (List.range 8).countP (hasBit (128 ||| (m8 <<< 1))) := hd8
  have hore' : ((!(List.range 7).any (fun i => decide (i ≥ 1) && hasBit (2 ||| (m0 <<< 2)) (i + 1) && hasBit (128 ||| (m8 <<< 1)) i)) = true) := hore
  have hext' : ((!(List.range 7).any (fun i => decide (i ≥ 1) && hasBit n9 i && hasBit (2 ||| (m0 <<< 2)) (i + 1))) &&
      (!(List.range 8).any (fun i => decide (i ≥ 2) && hasBit n9 i && hasBit (128 ||| (m8 <<< 1)) (i - 1)))) = true := hext
  dsimp only [ok108] at hok
  rw [if_neg (by
    intro hbad
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hbad
    rcases hbad with (h1 | h2) | h3
    · omega
    · omega
    · rw [h3] at hore'; cases hore')] at hok
  have h9 := (List.all_eq_true.mp hok) n9 hn9
  rw [hext', Bool.not_true, if_neg (by decide)] at h9
  have h444_iff : ((List.range 8).countP (hasBit (2 ||| (m0 <<< 2))) == 4 &&
      (List.range 8).countP (hasBit ((1 <<< 7) ||| (m8 <<< 1))) == 4 &&
      (List.range 8).countP (hasBit n9) == 4) =
      ((List.range 8).countP (hasBit (2 ||| (m0 <<< 2))) == 4 &&
      (List.range 8).countP (hasBit (128 ||| (m8 <<< 1))) == 4 &&
      (List.range 8).countP (hasBit n9) == 4) := rfl
  split_ifs with h444
  · rw [h444_iff] at h444
    rw [if_pos h444] at h9
    intro m hm
    exact (List.all_eq_true.mp h9) m hm
  · rw [h444_iff] at h444
    rw [if_neg h444] at h9
    exact h9

private lemma ok107_elim (n8 n9 : Nat) (e89 : Bool) (m0 m7 : Nat)
    (hok : ok107 n8 n9 e89 m0 m7 = true)
    (hd0 : 3 ≤ (List.range 7).countP (hasBit (2 ||| (m0 <<< 2))))
    (hd7 : 3 ≤ (List.range 7).countP (hasBit ((1 <<< 6) ||| (m7 <<< 1))))
    (hore : ((!(List.range 6).any (fun i => decide (i ≥ 1) && hasBit (2 ||| (m0 <<< 2)) (i + 1) && hasBit ((1 <<< 6) ||| (m7 <<< 1)) i)) = true))
    (hext : ((!(List.range 6).any (fun i => decide (i ≥ 1) && (hasBit n8 i || hasBit n9 i) && hasBit (2 ||| (m0 <<< 2)) (i + 1))) &&
        (!(List.range 7).any (fun i => decide (i ≥ 2) && (hasBit n8 i || hasBit n9 i) && hasBit ((1 <<< 6) ||| (m7 <<< 1)) (i - 1)))) = true)
    (hdeg3 : ((List.range 7).countP (hasBit (2 ||| (m0 <<< 2))) == 3 ||
              (List.range 7).countP (hasBit ((1 <<< 6) ||| (m7 <<< 1))) == 3 ||
              (List.range 7).countP (hasBit n8) + (if e89 then 1 else 0) == 3 ||
              (List.range 7).countP (hasBit n9) + (if e89 then 1 else 0) == 3) = true) :
    checkTuples4 (g107 (2 ||| (m0 <<< 2)) ((1 <<< 6) ||| (m7 <<< 1)) n8 n9 e89 0)
      (g107 (2 ||| (m0 <<< 2)) ((1 <<< 6) ||| (m7 <<< 1)) n8 n9 e89 1)
      (g107 (2 ||| (m0 <<< 2)) ((1 <<< 6) ||| (m7 <<< 1)) n8 n9 e89 2)
      (g107 (2 ||| (m0 <<< 2)) ((1 <<< 6) ||| (m7 <<< 1)) n8 n9 e89 3)
      (g107 (2 ||| (m0 <<< 2)) ((1 <<< 6) ||| (m7 <<< 1)) n8 n9 e89 4)
      (g107 (2 ||| (m0 <<< 2)) ((1 <<< 6) ||| (m7 <<< 1)) n8 n9 e89 5)
      (g107 (2 ||| (m0 <<< 2)) ((1 <<< 6) ||| (m7 <<< 1)) n8 n9 e89 6)
      (g107 (2 ||| (m0 <<< 2)) ((1 <<< 6) ||| (m7 <<< 1)) n8 n9 e89 7)
      (g107 (2 ||| (m0 <<< 2)) ((1 <<< 6) ||| (m7 <<< 1)) n8 n9 e89 8)
      (g107 (2 ||| (m0 <<< 2)) ((1 <<< 6) ||| (m7 <<< 1)) n8 n9 e89 9)
      (isDeg3_107 (2 ||| (m0 <<< 2)) ((1 <<< 6) ||| (m7 <<< 1)) n8 n9 e89) ts107 = true := by
  have hd7' : 3 ≤ (List.range 7).countP (hasBit (64 ||| (m7 <<< 1))) := hd7
  have hore' : ((!(List.range 6).any (fun i => decide (i ≥ 1) && hasBit (2 ||| (m0 <<< 2)) (i + 1) && hasBit (64 ||| (m7 <<< 1)) i)) = true) := hore
  have hext' : ((!(List.range 6).any (fun i => decide (i ≥ 1) && (hasBit n8 i || hasBit n9 i) && hasBit (2 ||| (m0 <<< 2)) (i + 1))) &&
      (!(List.range 7).any (fun i => decide (i ≥ 2) && (hasBit n8 i || hasBit n9 i) && hasBit (64 ||| (m7 <<< 1)) (i - 1)))) = true := hext
  have hdeg3' : ((List.range 7).countP (hasBit (2 ||| (m0 <<< 2))) == 3 ||
      (List.range 7).countP (hasBit (64 ||| (m7 <<< 1))) == 3 ||
      (List.range 7).countP (hasBit n8) + (if e89 then 1 else 0) == 3 ||
      (List.range 7).countP (hasBit n9) + (if e89 then 1 else 0) == 3) = true := hdeg3
  obtain ⟨he1, he2⟩ := (Bool.and_eq_true _ _).mp hext'
  dsimp only [ok107] at hok
  rw [if_neg (by
    intro hbad
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq] at hbad
    rcases hbad with ((h1 | h2) | h3) | (h4a | h4b)
    · omega
    · omega
    · rw [h3] at hore'; cases hore'
    · rw [h4a] at he1; cases he1
    · rw [h4b] at he2; cases he2)] at hok
  rw [if_pos hdeg3'] at hok
  exact hok

private lemma ok106_elim (n7 n8 n9 : Nat) (e78 e89 e79 : Bool) (m0 m6 : Nat)
    (hok : ok106 n7 n8 n9 e78 e89 e79 m0 m6 = true)
    (hd0 : 3 ≤ (List.range 6).countP (hasBit (2 ||| (m0 <<< 2))))
    (hd6 : 3 ≤ (List.range 6).countP (hasBit ((1 <<< 5) ||| (m6 <<< 1))))
    (hore : ((!(List.range 5).any (fun i => decide (i ≥ 1) && hasBit (2 ||| (m0 <<< 2)) (i + 1) && hasBit ((1 <<< 5) ||| (m6 <<< 1)) i)) = true))
    (hext : ((!(List.range 5).any (fun i => decide (i ≥ 1) && (hasBit n7 i || hasBit n8 i || hasBit n9 i) && hasBit (2 ||| (m0 <<< 2)) (i + 1))) &&
        (!(List.range 6).any (fun i => decide (i ≥ 2) && (hasBit n7 i || hasBit n8 i || hasBit n9 i) && hasBit ((1 <<< 5) ||| (m6 <<< 1)) (i - 1)))) = true) :
    checkTuples4 (g106 (2 ||| (m0 <<< 2)) ((1 <<< 5) ||| (m6 <<< 1)) n7 n8 n9 e78 e89 e79 0)
      (g106 (2 ||| (m0 <<< 2)) ((1 <<< 5) ||| (m6 <<< 1)) n7 n8 n9 e78 e89 e79 1)
      (g106 (2 ||| (m0 <<< 2)) ((1 <<< 5) ||| (m6 <<< 1)) n7 n8 n9 e78 e89 e79 2)
      (g106 (2 ||| (m0 <<< 2)) ((1 <<< 5) ||| (m6 <<< 1)) n7 n8 n9 e78 e89 e79 3)
      (g106 (2 ||| (m0 <<< 2)) ((1 <<< 5) ||| (m6 <<< 1)) n7 n8 n9 e78 e89 e79 4)
      (g106 (2 ||| (m0 <<< 2)) ((1 <<< 5) ||| (m6 <<< 1)) n7 n8 n9 e78 e89 e79 5)
      (g106 (2 ||| (m0 <<< 2)) ((1 <<< 5) ||| (m6 <<< 1)) n7 n8 n9 e78 e89 e79 6)
      (g106 (2 ||| (m0 <<< 2)) ((1 <<< 5) ||| (m6 <<< 1)) n7 n8 n9 e78 e89 e79 7)
      (g106 (2 ||| (m0 <<< 2)) ((1 <<< 5) ||| (m6 <<< 1)) n7 n8 n9 e78 e89 e79 8)
      (g106 (2 ||| (m0 <<< 2)) ((1 <<< 5) ||| (m6 <<< 1)) n7 n8 n9 e78 e89 e79 9)
      (isDeg3_106 (2 ||| (m0 <<< 2)) ((1 <<< 5) ||| (m6 <<< 1))) ts106 = true := by
  have hd6' : 3 ≤ (List.range 6).countP (hasBit (32 ||| (m6 <<< 1))) := hd6
  have hore' : ((!(List.range 5).any (fun i => decide (i ≥ 1) && hasBit (2 ||| (m0 <<< 2)) (i + 1) && hasBit (32 ||| (m6 <<< 1)) i)) = true) := hore
  have hext' : ((!(List.range 5).any (fun i => decide (i ≥ 1) && (hasBit n7 i || hasBit n8 i || hasBit n9 i) && hasBit (2 ||| (m0 <<< 2)) (i + 1))) &&
      (!(List.range 6).any (fun i => decide (i ≥ 2) && (hasBit n7 i || hasBit n8 i || hasBit n9 i) && hasBit (32 ||| (m6 <<< 1)) (i - 1)))) = true := hext
  obtain ⟨he1, he2⟩ := (Bool.and_eq_true _ _).mp hext'
  dsimp only [ok106] at hok
  rw [if_neg (by
    intro hbad
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq] at hbad
    rcases hbad with ((h1 | h2) | h3) | (h4a | h4b)
    · omega
    · omega
    · rw [h3] at hore'; cases hore'
    · rw [h4a] at he1; cases he1
    · rw [h4b] at he2; cases he2)] at hok
  exact hok

private lemma k6_exec_10 (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (hY10 : Y.card = 10)
    (A : Finset V)
    (hHdeg3 : ∀ v : (Y : Set V), 3 ≤ (G.induce (Y : Set V)).degree v)
    (hHdeg4 : ∀ v : (Y : Set V), v.1 ∉ A → 4 ≤ (G.induce (Y : Set V)).degree v)
    (P : PathVec (G.induce (Y : Set V)) 6)
    (hmax : ∀ k', PathVec (G.induce (Y : Set V)) k' → k' ≤ 6)
    (hno0 : ∀ w ∉ Set.range P.f, ¬ (G.induce (Y : Set V)).Adj w (P.f 0))
    (hnok : ∀ w ∉ Set.range P.f, ¬ (G.induce (Y : Set V)).Adj w (P.f (Fin.last 6)))
    (m0 m6 : Nat) (hm0_lt : m0 < 2 ^ 4) (hm6_lt : m6 < 2 ^ 4)
    (hn0_iff : ∀ j : Fin 7, hasBit (2 ||| (m0 <<< 2)) j.1 = true ↔ (G.induce (Y : Set V)).Adj (P.f 0) (P.f j))
    (hnk_iff : ∀ j : Fin 7, hasBit ((1 <<< 5) ||| (m6 <<< 1)) j.1 = true ↔ (G.induce (Y : Set V)).Adj (P.f (Fin.last 6)) (P.f j))
    (hdeg0 : (G.induce (Y : Set V)).degree (P.f 0) = (List.range 6).countP (hasBit (2 ||| (m0 <<< 2))))
    (hdeg6 : (G.induce (Y : Set V)).degree (P.f (Fin.last 6)) = (List.range 6).countP (hasBit ((1 <<< 5) ||| (m6 <<< 1))))
    (hnoOre_b : ((!(List.range 5).any (fun i => decide (i ≥ 1) && hasBit (2 ||| (m0 <<< 2)) (i + 1) && hasBit ((1 <<< 5) ||| (m6 <<< 1)) i)) = true))
    (wa wb wc : (Y : Set V)) (hwab : wa ≠ wb) (hwbc : wb ≠ wc) (hwac : wa ≠ wc)
    (hwa : wa ∉ Set.range P.f) (hwb : wb ∉ Set.range P.f) (hwc : wc ∉ Set.range P.f)
    (na nb nc : Nat) (hna_lt : na < 2 ^ 6) (hnb_lt : nb < 2 ^ 6) (hnc_lt : nc < 2 ^ 6)
    (hna_iff : ∀ j : Fin 7, hasBit na j.1 = true ↔ (G.induce (Y : Set V)).Adj wa (P.f j))
    (hnb_iff : ∀ j : Fin 7, hasBit nb j.1 = true ↔ (G.induce (Y : Set V)).Adj wb (P.f j))
    (hnc_iff : ∀ j : Fin 7, hasBit nc j.1 = true ↔ (G.induce (Y : Set V)).Adj wc (P.f j))
    (eab ebc eac : Bool)
    (heab : eab = true ↔ (G.induce (Y : Set V)).Adj wa wb)
    (hebc : ebc = true ↔ (G.induce (Y : Set V)).Adj wb wc)
    (heac : eac = true ↔ (G.induce (Y : Set V)).Adj wa wc)
    (hok_raw : ok106 na nb nc eab ebc eac m0 m6 = true) :
    ∃ DY : Finset V, DY ⊆ Y ∧ DY.card ≤ 4 ∧ IsConnectedSet G DY ∧
      (DY ∩ A).Nonempty ∧ ∀ y ∈ Y, y ∈ DY ∨ ∃ d ∈ DY, G.Adj d y := by
  classical
  let H := G.induce (Y : Set V)
  have hcardY : Fintype.card (Y : Set V) = 10 := (Fintype.card_coe Y).trans hY10
  let n0 := 2 ||| (m0 <<< 2)
  let n6 := (1 <<< 5) ||| (m6 <<< 1)
  have hdeg0_3 : 3 ≤ (List.range 6).countP (hasBit n0) := by rw [← hdeg0]; exact hHdeg3 (P.f 0)
  have hdeg6_3 : 3 ≤ (List.range 6).countP (hasBit n6) := by
    change H.degree (P.f (Fin.last 6)) = (List.range 6).countP (hasBit n6) at hdeg6
    rw [← hdeg6]; exact hHdeg3 (P.f (Fin.last 6))
  have hnoExt_b : ((!(List.range 5).any (fun i => decide (i ≥ 1) && (hasBit na i || hasBit nb i || hasBit nc i) && hasBit n0 (i + 1))) &&
      (!(List.range 6).any (fun i => decide (i ≥ 2) && (hasBit na i || hasBit nb i || hasBit nc i) && hasBit n6 (i - 1)))) = true := by
    rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', Bool.eq_false_iff, Bool.eq_false_iff]
    constructor
    · intro h_any; rw [List.any_eq_true] at h_any
      rcases h_any with ⟨i, hi, hcond⟩
      rw [List.mem_range] at hi
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hi1, (hai | hbi) | hci⟩, h0i⟩
      · exact noExt0_nc10y P hmax hwa ⟨i, by omega⟩ ((hna_iff ⟨i, by omega⟩).mp hai) ((hn0_iff ⟨i + 1, by omega⟩).mp h0i)
      · exact noExt0_nc10y P hmax hwb ⟨i, by omega⟩ ((hnb_iff ⟨i, by omega⟩).mp hbi) ((hn0_iff ⟨i + 1, by omega⟩).mp h0i)
      · exact noExt0_nc10y P hmax hwc ⟨i, by omega⟩ ((hnc_iff ⟨i, by omega⟩).mp hci) ((hn0_iff ⟨i + 1, by omega⟩).mp h0i)
    · intro h_any; rw [List.any_eq_true] at h_any
      rcases h_any with ⟨i, hi, hcond⟩
      rw [List.mem_range] at hi
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hi2, (hai | hbi) | hci⟩, h6i⟩
      · have he1 : (⟨i - 1, by omega⟩ : Fin 6).succ = ⟨i, by omega⟩ := Fin.ext (by simp; omega)
        have he2 : (⟨i - 1, by omega⟩ : Fin 6).castSucc = ⟨i - 1, by omega⟩ := Fin.ext rfl
        exact noExtK_nc10y P hmax hwa ⟨i - 1, by omega⟩ (he1 ▸ (hna_iff ⟨i, by omega⟩).mp hai) (he2 ▸ (hnk_iff ⟨i - 1, by omega⟩).mp h6i)
      · have he1 : (⟨i - 1, by omega⟩ : Fin 6).succ = ⟨i, by omega⟩ := Fin.ext (by simp; omega)
        have he2 : (⟨i - 1, by omega⟩ : Fin 6).castSucc = ⟨i - 1, by omega⟩ := Fin.ext rfl
        exact noExtK_nc10y P hmax hwb ⟨i - 1, by omega⟩ (he1 ▸ (hnb_iff ⟨i, by omega⟩).mp hbi) (he2 ▸ (hnk_iff ⟨i - 1, by omega⟩).mp h6i)
      · have he1 : (⟨i - 1, by omega⟩ : Fin 6).succ = ⟨i, by omega⟩ := Fin.ext (by simp; omega)
        have he2 : (⟨i - 1, by omega⟩ : Fin 6).castSucc = ⟨i - 1, by omega⟩ := Fin.ext rfl
        exact noExtK_nc10y P hmax hwc ⟨i - 1, by omega⟩ (he1 ▸ (hnc_iff ⟨i, by omega⟩).mp hci) (he2 ▸ (hnk_iff ⟨i - 1, by omega⟩).mp h6i)
  have hok := ok106_elim na nb nc eab ebc eac m0 m6 hok_raw hdeg0_3 hdeg6_3 hnoOre_b hnoExt_b
  let v : Fin 10 → (Y : Set V) := fun i =>
    if h6 : i.1 ≤ 6 then P.f ⟨i.1, by omega⟩ else if i.1 = 7 then wa else if i.1 = 8 then wb else wc
  have hvinj : Function.Injective v := fun i j hij => by
    dsimp only [v] at hij
    split_ifs at hij with hi6 hj6 hj6' hj7 hj8 hj7' hj8' hj7'' hj8''
    · exact Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) (P.inj hij))
    · exact absurd ⟨⟨i.1, by omega⟩, hij⟩ hwa
    · exact absurd ⟨⟨i.1, by omega⟩, hij⟩ hwb
    · exact absurd ⟨⟨i.1, by omega⟩, hij⟩ hwc
    · exact absurd ⟨⟨j.1, by omega⟩, hij.symm⟩ hwa
    · exact Fin.ext (by omega)
    · exact absurd hij hwab
    · exact absurd hij hwac
    · exact absurd ⟨⟨j.1, by omega⟩, hij.symm⟩ hwb
    · exact absurd hij.symm hwab
    · exact Fin.ext (by omega)
    · exact absurd hij hwbc
    · exact absurd ⟨⟨j.1, by omega⟩, hij.symm⟩ hwc
    · exact absurd hij.symm hwac
    · exact absurd hij.symm hwbc
    · exact Fin.ext (by omega)
  have hv_surj : Function.Surjective v :=
    ((Fintype.bijective_iff_injective_and_card v).mpr ⟨hvinj, by rw [Fintype.card_fin, hcardY]⟩).2
  have hv7 : v 7 = wa := by simp [v]
  have hv8 : v 8 = wb := by simp [v]
  have hv9 : v 9 = wc := by simp [v]
  have hvp : ∀ t : Fin 10, ∀ ht : t.1 ≤ 6, v t = P.f ⟨t.1, by omega⟩ := fun t ht => by
    dsimp only [v]; rw [dif_pos ht]
  refine cds4_of_checkTuples G Y v hv_surj A (isDeg3_106 n0 n6) (fun j hj => by
    dsimp only [isDeg3_106] at hj
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hj
    rcases hj with ⟨hj0, h⟩ | ⟨hj6, h⟩
    · have : j = 0 := Fin.ext hj0; subst this
      by_contra hnot
      have hv0 : v 0 = P.f 0 := by simp [v]
      rw [hv0] at hnot; have := hHdeg4 (P.f 0) hnot
      change H.degree (P.f 0) = (List.range 6).countP (hasBit n0) at hdeg0
      rw [hdeg0] at this; omega
    · have : j = 6 := Fin.ext hj6; subst this
      by_contra hnot
      have hv6 : v 6 = P.f (Fin.last 6) := by simp [v]
      rw [hv6] at hnot; have := hHdeg4 (P.f (Fin.last 6)) hnot
      change H.degree (P.f (Fin.last 6)) = (List.range 6).countP (hasBit n6) at hdeg6
      rw [hdeg6] at this; omega)
    (fun i => g106 n0 n6 na nb nc eab ebc eac i.1) (fun i j hij => ?_) ts106
    (fun t ht => by simpa using (List.all_eq_true.mp ts106_lt) t ht) hok
  dsimp only [g106] at hij
  by_cases hi0 : i.1 = 0
  · rw [if_pos hi0, hasBit_or, show (1 : Nat) = 1 <<< 0 from rfl, hasBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hij
    have hi' : i = 0 := Fin.ext hi0; subst hi'
    rcases hij with hj0 | hbn0
    · left; exact Fin.ext (by omega)
    · have hj6 : j.1 ≤ 6 := by
        by_contra hgt
        have : hasBit n0 j.1 = false := by
          dsimp only [n0]; rw [hasBit_or, hasBit_shiftLeft, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
          refine ⟨by rw [show (2:Nat) = 1<<<1 from rfl, hasBit_two_pow]; exact decide_eq_false (by omega), Or.inr ?_⟩
          rw [hasBit_eq_testBit, Nat.testBit_lt_two_pow (lt_of_lt_of_le hm0_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
        rw [this] at hbn0; cases hbn0
      right; rw [hvp 0 (by omega), hvp j hj6]
      exact (hn0_iff ⟨j.1, by omega⟩).mp hbn0
  · by_cases hi6 : i.1 = 6
    · rw [if_neg hi0, if_pos hi6, hasBit_or, hasBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hij
      have hi' : i = 6 := Fin.ext hi6; subst hi'
      rcases hij with hj6 | hbn6
      · left; exact Fin.ext (by omega)
      · have hj6' : j.1 ≤ 6 := by
          by_contra hgt
          have : hasBit n6 j.1 = false := by
            dsimp only [n6]; rw [hasBit_or, hasBit_two_pow, hasBit_shiftLeft, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
            refine ⟨decide_eq_false (by omega), Or.inr ?_⟩
            rw [hasBit_eq_testBit, Nat.testBit_lt_two_pow (lt_of_lt_of_le hm6_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
          rw [this] at hbn6; cases hbn6
        right; rw [hvp 6 (by omega), hvp j hj6']
        exact (hnk_iff ⟨j.1, by omega⟩).mp hbn6
    · by_cases hi7 : i.1 = 7
      · rw [if_neg hi0, if_neg hi6, if_pos hi7, hasBit_or, hasBit_or, hasBit_or, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, hasBit_two_pow, decide_eq_true_eq] at hij
        have hi' : i = 7 := Fin.ext hi7; subst hi'
        rcases hij with ((hj7 | hbna) | hj8) | hj9
        · left; exact Fin.ext (by omega)
        · have hj6' : j.1 ≤ 6 := by
            by_contra hgt
            have : hasBit na j.1 = false := by
              rw [hasBit_eq_testBit, Nat.testBit_lt_two_pow (lt_of_lt_of_le hna_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
            rw [this] at hbna; cases hbna
          right; rw [hv7, hvp j hj6']
          exact (hna_iff ⟨j.1, by omega⟩).mp hbna
        · split_ifs at hj8 with he
          · rw [hasBit_two_pow, decide_eq_true_eq] at hj8
            right; have hj8' : j = 8 := Fin.ext (by omega); subst hj8'
            rw [hv7, hv8]; exact heab.mp he
          · simp [hasBit] at hj8
        · split_ifs at hj9 with he
          · rw [hasBit_two_pow, decide_eq_true_eq] at hj9
            right; have hj9' : j = 9 := Fin.ext (by omega); subst hj9'
            rw [hv7, hv9]; exact heac.mp he
          · simp [hasBit] at hj9
      · by_cases hi8 : i.1 = 8
        · rw [if_neg hi0, if_neg hi6, if_neg hi7, if_pos hi8, hasBit_or, hasBit_or, hasBit_or, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, hasBit_two_pow, decide_eq_true_eq] at hij
          have hi' : i = 8 := Fin.ext hi8; subst hi'
          rcases hij with ((hj8 | hbnb) | hj7) | hj9
          · left; exact Fin.ext (by omega)
          · have hj6' : j.1 ≤ 6 := by
              by_contra hgt
              have : hasBit nb j.1 = false := by
                rw [hasBit_eq_testBit, Nat.testBit_lt_two_pow (lt_of_lt_of_le hnb_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
              rw [this] at hbnb; cases hbnb
            right; rw [hv8, hvp j hj6']
            exact (hnb_iff ⟨j.1, by omega⟩).mp hbnb
          · split_ifs at hj7 with he
            · rw [hasBit_two_pow, decide_eq_true_eq] at hj7
              right; have hj7' : j = 7 := Fin.ext (by omega); subst hj7'
              rw [hv8, hv7]; exact (heab.mp he).symm
            · simp [hasBit] at hj7
          · split_ifs at hj9 with he
            · rw [hasBit_two_pow, decide_eq_true_eq] at hj9
              right; have hj9' : j = 9 := Fin.ext (by omega); subst hj9'
              rw [hv8, hv9]; exact hebc.mp he
            · simp [hasBit] at hj9
        · by_cases hi9 : i.1 = 9
          · rw [if_neg hi0, if_neg hi6, if_neg hi7, if_neg hi8, if_pos hi9, hasBit_or, hasBit_or, hasBit_or, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, hasBit_two_pow, decide_eq_true_eq] at hij
            have hi' : i = 9 := Fin.ext hi9; subst hi'
            rcases hij with ((hj9 | hbnc) | hj7) | hj8
            · left; exact Fin.ext (by omega)
            · have hj6' : j.1 ≤ 6 := by
                by_contra hgt
                have : hasBit nc j.1 = false := by
                  rw [hasBit_eq_testBit, Nat.testBit_lt_two_pow (lt_of_lt_of_le hnc_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
                rw [this] at hbnc; cases hbnc
              right; rw [hv9, hvp j hj6']
              exact (hnc_iff ⟨j.1, by omega⟩).mp hbnc
            · split_ifs at hj7 with he
              · rw [hasBit_two_pow, decide_eq_true_eq] at hj7
                right; have hj7' : j = 7 := Fin.ext (by omega); subst hj7'
                rw [hv9, hv7]; exact (heac.mp he).symm
              · simp [hasBit] at hj7
            · split_ifs at hj8 with he
              · rw [hasBit_two_pow, decide_eq_true_eq] at hj8
                right; have hj8' : j = 8 := Fin.ext (by omega); subst hj8'
                rw [hv9, hv8]; exact (hebc.mp he).symm
              · simp [hasBit] at hj8
          · rw [if_neg hi0, if_neg hi6, if_neg hi7, if_neg hi8, if_neg hi9] at hij
            simp only [hasBit_or, Bool.or_eq_true] at hij
            have hi6le : i.1 ≤ 6 := by omega
            rcases hij with ((((hpm | h0b) | h6b) | h7b) | h8b) | h9b
            · dsimp only [pathMask] at hpm
              simp only [hasBit_or, Bool.or_eq_true, hasBit_two_pow, decide_eq_true_eq] at hpm
              rcases hpm with (heq | h1) | h2
              · left; exact Fin.ext heq
              · split_ifs at h1 with hgt
                · rw [hasBit_two_pow, decide_eq_true_eq] at h1
                  right; rw [hvp i hi6le, hvp j (by omega)]
                  exact pAdj_nc10y P i.1 j.1 (by omega) (by omega) (Or.inr (by omega))
                · simp [hasBit] at h1
              · split_ifs at h2 with hlt
                · rw [hasBit_two_pow, decide_eq_true_eq] at h2
                  right; rw [hvp i hi6le, hvp j (by omega)]
                  exact pAdj_nc10y P i.1 j.1 (by omega) (by omega) (Or.inl (by omega))
                · simp [hasBit] at h2
            · split_ifs at h0b with hn0i
              · rw [hasBit_two_pow, decide_eq_true_eq] at h0b
                have hj0 : j = 0 := Fin.ext h0b.symm; subst hj0
                right; rw [hvp i hi6le, hvp 0 (by omega)]
                exact ((hn0_iff ⟨i.1, by omega⟩).mp hn0i).symm
              · simp [hasBit] at h0b
            · split_ifs at h6b with hn6i
              · rw [hasBit_two_pow, decide_eq_true_eq] at h6b
                have hj6 : j = 6 := Fin.ext h6b.symm; subst hj6
                right; rw [hvp i hi6le, hvp 6 (by omega)]
                exact ((hnk_iff ⟨i.1, by omega⟩).mp hn6i).symm
              · simp [hasBit] at h6b
            · split_ifs at h7b with hnai
              · rw [hasBit_two_pow, decide_eq_true_eq] at h7b
                have hj7 : j = 7 := Fin.ext (by omega); subst hj7
                right; rw [hvp i hi6le, hv7]
                exact ((hna_iff ⟨i.1, by omega⟩).mp hnai).symm
              · simp [hasBit] at h7b
            · split_ifs at h8b with hnbi
              · rw [hasBit_two_pow, decide_eq_true_eq] at h8b
                have hj8 : j = 8 := Fin.ext (by omega); subst hj8
                right; rw [hvp i hi6le, hv8]
                exact ((hnb_iff ⟨i.1, by omega⟩).mp hnbi).symm
              · simp [hasBit] at h8b
            · split_ifs at h9b with hnci
              · rw [hasBit_two_pow, decide_eq_true_eq] at h9b
                have hj9 : j = 9 := Fin.ext (by omega); subst hj9
                right; rw [hvp i hi6le, hv9]
                exact ((hnc_iff ⟨i.1, by omega⟩).mp hnci).symm
              · simp [hasBit] at h9b

/-- For any connected `10`-vertex `δ ≥ 3` fibre `Y` with nonempty `A ⊆ Y` (`deg_Y ≥ 4` outside `A`),
either `Y` has a spanning `10`-path starting in `A`, or `Y` has a `≤ 4`-CDS hitting `A`. -/
theorem nc10_Y10_hamPath_or_cds4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (hY10 : Y.card = 10)
    (hYconn : (G.induce (Y : Set V)).Connected)
    (hYint : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card)
    (A : Finset V) (hASub : A ⊆ Y) (hANe : A.Nonempty)
    (hYdeg4 : ∀ v ∈ Y, v ∉ A → 4 ≤ (G.neighborFinset v ∩ Y).card) :
    (∃ y0 ∈ A, ∃ PY : PathVec G 9, PY.f 0 = y0 ∧ ∀ i, PY.f i ∈ Y) ∨
    (∃ DY : Finset V, DY ⊆ Y ∧ DY.card ≤ 4 ∧ IsConnectedSet G DY ∧
      (DY ∩ A).Nonempty ∧ ∀ y ∈ Y, y ∈ DY ∨ ∃ d ∈ DY, G.Adj d y) := by
  classical
  let H := G.induce (Y : Set V)
  have hcardY : Fintype.card (Y : Set V) = 10 := (Fintype.card_coe Y).trans hY10
  have hYint' : ∀ v ∈ Y, 3 ≤ (Y ∩ G.neighborFinset v).card := fun v hv => by
    rw [Finset.inter_comm]; exact hYint v hv
  have hHdeg3 : ∀ v : (Y : Set V), 3 ≤ H.degree v := fun v => by
    rw [induce_deg_eq_inter_nc10y]; exact hYint' v.1 v.2
  have hHdeg4 : ∀ v : (Y : Set V), v.1 ∉ A → 4 ≤ H.degree v := fun v hv => by
    rw [induce_deg_eq_inter_nc10y, Finset.inter_comm]; exact hYdeg4 v.1 v.2 hv
  have ⟨a_ne, ha_ne⟩ := hANe
  haveI : Nonempty (Y : Set V) := ⟨⟨a_ne, hASub ha_ne⟩⟩
  obtain ⟨k, P, hmax⟩ := exists_max_pathVec H
  have hk6 : 6 ≤ k := max_path_len_ge6_nc10y Y (by omega) hYconn hYint' P hmax
  have hk9 : k ≤ 9 := by
    have hle := Fintype.card_le_of_injective P.f P.inj
    rw [Fintype.card_fin, hcardY] at hle; omega
  have hno0 : ∀ w ∉ Set.range P.f, ¬ H.Adj w (P.f 0) :=
    fun w hw hadj => max_path_not_adj_outside_start P hmax hw hadj.symm
  have hnok : ∀ w ∉ Set.range P.f, ¬ H.Adj w (P.f (Fin.last k)) :=
    fun w hw hadj => max_path_not_adj_outside_start P.reverse hmax (fun ⟨t, ht⟩ => hw ⟨t.rev, ht⟩)
      (by rw [P.reverse_zero]; exact hadj.symm)
  rcases (by omega : k = 9 ∨ k = 8 ∨ k = 7 ∨ k = 6) with rfl | rfl | rfl | rfl
  · -- `k = 9` (spanning `10`-path `P`)
    by_cases hCyc : Nonempty (CycleVec H 10)
    · obtain ⟨Cyc⟩ := hCyc
      obtain ⟨a0, ha0A⟩ := hANe
      have hsurjC : Function.Surjective Cyc.f :=
        (Fintype.bijective_iff_injective_and_card Cyc.f).mpr ⟨Cyc.inj, by rw [Fintype.card_fin, hcardY]⟩ |>.2
      obtain ⟨i0, hi0⟩ := hsurjC ⟨a0, hASub ha0A⟩
      let PY : PathVec G 9 := {
        f := fun t => (Cyc.f ⟨(i0.1 + t.1) % 10, Nat.mod_lt _ (by omega)⟩).1
        inj := fun a b hab => by
          have := Cyc.inj (Subtype.ext hab)
          have hv := congrArg Fin.val this
          simp only at hv
          have ha : a.1 < 10 := a.2; have hb : b.1 < 10 := b.2; have hi : i0.1 < 10 := i0.2
          exact Fin.ext (by omega)
        adj := fun t => by
          have ha := Cyc.adj ⟨(i0.1 + t.1) % 10, Nat.mod_lt _ (by omega)⟩
          have hidx : (⟨((⟨(i0.1 + t.1) % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10).1 + 1) % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10) =
              ⟨(i0.1 + t.succ.1) % 10, Nat.mod_lt _ (by omega)⟩ := by
            ext; simp [Fin.val_succ]; omega
          change H.Adj (Cyc.f ⟨(i0.1 + t.castSucc.1) % 10, _⟩) (Cyc.f ⟨(i0.1 + t.succ.1) % 10, _⟩)
          simpa only [Fin.val_castSucc, hidx] using ha }
      exact Or.inl ⟨a0, ha0A, PY, by
        dsimp only [PY]; have h0 : (i0.1 + (0 : Fin 10).1) % 10 = i0.1 := by simp [Nat.mod_eq_of_lt i0.2]
        have : (⟨(i0.1 + (0 : Fin 10).1) % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10) = i0 := Fin.ext h0
        rw [this, hi0], fun i => (Cyc.f _).2⟩
    · by_cases h0A : (P.f 0).1 ∈ A
      · obtain ⟨Q, hQ, hQm⟩ := liftP_nc10y G Y P
        exact Or.inl ⟨(P.f 0).1, h0A, Q, hQ 0, hQm⟩
      · by_cases h9A : (P.f (Fin.last 9)).1 ∈ A
        · obtain ⟨Q, hQ, hQm⟩ := liftP_nc10y G Y P.reverse
          exact Or.inl ⟨(P.f (Fin.last 9)).1, h9A, Q, by rw [hQ 0, P.reverse_zero], hQm⟩
        · have hnoOre := max_path_no_ore_nc10y hYconn (by omega) P hmax (Or.inr hCyc)
          obtain ⟨hm0_lt, hm9_lt, hn0_iff, hnk_iff, h0_f, h9_f, hdeg0, hdeg9, hnoOre_b⟩ :=
            end_masks_nc10y (by omega) P hnoOre hno0 hnok
          let m0 := maskOf (9 - 2) (fun j => if hj : j + 2 < 9 + 1 then decide (H.Adj (P.f 0) (P.f ⟨j + 2, hj⟩)) else false)
          let m9 := maskOf (9 - 2) (fun j => if hj : j + 1 < 9 + 1 then decide (H.Adj (P.f (Fin.last 9)) (P.f ⟨j + 1, hj⟩)) else false)
          let n0 := 2 ||| (m0 <<< 2)
          let n9 := (1 <<< 8) ||| (m9 <<< 1)
          have hdeg0_4 : 4 ≤ (List.range 9).countP (hasBit n0) := by
            rw [← hdeg0]; exact hHdeg4 (P.f 0) h0A
          have hdeg9_4 : 4 ≤ (List.range 9).countP (hasBit n9) := by
            change H.degree (P.f (Fin.last 9)) = (List.range 9).countP (hasBit n9) at hdeg9
            rw [← hdeg9]; exact hHdeg4 (P.f (Fin.last 9)) h9A
          have hsurj : Function.Surjective P.f :=
            (Fintype.bijective_iff_injective_and_card P.f).mpr ⟨P.inj, by rw [Fintype.card_fin, hcardY]⟩ |>.2
          obtain ⟨a0, ha0A⟩ := hANe
          obtain ⟨m, hm⟩ := hsurj ⟨a0, hASub ha0A⟩
          have hm1 : 1 ≤ m.1 := by
            by_contra hlt
            have hm0 : m = 0 := Fin.ext (by simp; omega)
            rw [hm0] at hm; exact h0A (hm ▸ ha0A)
          have hm8 : m.1 ≤ 8 := by
            by_contra hgt
            have hm9 : m = Fin.last 9 := Fin.ext (by simp [Fin.last]; omega)
            rw [hm9] at hm; exact h9A (hm ▸ ha0A)
          have hok_m := ok109_elim m0 m9 (allMask_true (allMask_true dec_t109 hm0_lt) hm9_lt)
            hdeg0_4 hdeg9_4 hnoOre_b (m.1 - 1) (List.mem_range.mpr (by omega))
          have hm_eq : m.1 - 1 + 1 = m.1 := by omega
          rw [hm_eq] at hok_m
          rcases hok_m with hpat | hcds
          · obtain ⟨Q, hQ0⟩ := ham10_of_pat109 P n0 n9
              (fun j hj => (hn0_iff j).mp hj)
              (fun j hj => by
                have hfl : (9 : Fin 10) = Fin.last 9 := Fin.ext rfl
                rw [hfl]; exact (hnk_iff j).mp hj)
              h0_f h9_f m hm1 hm8 hpat
            obtain ⟨QL, hQL, hQLm⟩ := liftP_nc10y G Y Q
            exact Or.inl ⟨a0, ha0A, QL, by rw [hQL 0, hQ0, hm], hQLm⟩
          · right
            refine cds4_of_checkTuples G Y P.f hsurj A (fun v => v == m.1)
              (fun j hj => by
                rw [beq_iff_eq] at hj
                have : j = m := Fin.ext hj
                rw [this, hm]; exact ha0A)
              (fun i => g109 n0 n9 i.1) (fun i j hij => ?_) ts109
              (fun t ht => by simpa using (List.all_eq_true.mp ts109_lt) t ht)
              hcds
            dsimp only [g109] at hij
            by_cases hi0 : i.1 = 0
            · rw [if_pos hi0, hasBit_or, show (1 : Nat) = 1 <<< 0 from rfl, hasBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hij
              have hi' : i = 0 := Fin.ext hi0; subst hi'
              rcases hij with hj0 | hbn0
              · left; exact Fin.ext (by omega)
              · right; exact (hn0_iff j).mp hbn0
            · by_cases hi9 : i.1 = 9
              · rw [if_neg hi0, if_pos hi9, hasBit_or, hasBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hij
                have hi' : i = Fin.last 9 := Fin.ext hi9; subst hi'
                rcases hij with hj9 | hbn9
                · left; exact Fin.ext (by simp [Fin.last]; omega)
                · right; exact (hnk_iff j).mp hbn9
              · rw [if_neg hi0, if_neg hi9] at hij
                simp only [hasBit_or, Bool.or_eq_true] at hij
                rcases hij with ((hpm | h0b) | h9b)
                · dsimp only [pathMask] at hpm
                  simp only [hasBit_or, Bool.or_eq_true, hasBit_two_pow, decide_eq_true_eq] at hpm
                  rcases hpm with (heq | h1) | h2
                  · left; exact Fin.ext heq
                  · split_ifs at h1 with hgt
                    · rw [hasBit_two_pow, decide_eq_true_eq] at h1
                      right; exact (pAdj_nc10y P i.1 j.1 (by omega) (by omega) (Or.inr (by omega)))
                    · simp [hasBit] at h1
                  · split_ifs at h2 with hlt
                    · rw [hasBit_two_pow, decide_eq_true_eq] at h2
                      right; exact (pAdj_nc10y P i.1 j.1 (by omega) (by omega) (Or.inl (by omega)))
                    · simp [hasBit] at h2
                · split_ifs at h0b with hn0i
                  · rw [hasBit_two_pow, decide_eq_true_eq] at h0b
                    have hj0 : j = 0 := Fin.ext h0b.symm
                    subst hj0; right; exact ((hn0_iff i).mp hn0i).symm
                  · simp [hasBit] at h0b
                · split_ifs at h9b with hn9i
                  · rw [hasBit_two_pow, decide_eq_true_eq] at h9b
                    have hj9 : j = Fin.last 9 := Fin.ext (by simp [Fin.last]; omega)
                    subst hj9; right; exact ((hnk_iff i).mp hn9i).symm
                  · simp [hasBit] at h9b
  · -- `k = 8`, `|W| = 1`
    right
    have hnoOre := max_path_no_ore_nc10y hYconn (by omega) P hmax (Or.inl (by omega))
    obtain ⟨hm0_lt, hm8_lt, hn0_iff, hnk_iff, _, _, hdeg0, hdeg8, hnoOre_b⟩ :=
      end_masks_nc10y (by omega) P hnoOre hno0 hnok
    let m0 := maskOf (8 - 2) (fun j => if hj : j + 2 < 8 + 1 then decide (H.Adj (P.f 0) (P.f ⟨j + 2, hj⟩)) else false)
    let m8 := maskOf (8 - 2) (fun j => if hj : j + 1 < 8 + 1 then decide (H.Adj (P.f (Fin.last 8)) (P.f ⟨j + 1, hj⟩)) else false)
    let n0 := 2 ||| (m0 <<< 2)
    let n8 := (1 <<< 7) ||| (m8 <<< 1)
    let WFin : Finset (Y : Set V) := Finset.univ.filter (fun w => w ∉ Set.range P.f)
    have hWcard : WFin.card = 1 := by
      have himg : (Finset.univ.image P.f).card = 9 := by
        rw [Finset.card_image_of_injective _ P.inj, Finset.card_univ, Fintype.card_fin]
      have hpart := (Finset.univ : Finset (Y : Set V)).card_filter_add_card_filter_not (fun w => w ∈ Set.range P.f)
      have heq : Finset.univ.filter (fun w => w ∈ Set.range P.f) = Finset.univ.image P.f := by ext x; simp
      have hW_eq : Finset.univ.filter (fun w : (Y : Set V) => ¬ w ∈ Set.range P.f) = WFin := rfl
      rw [heq, himg, hW_eq, Finset.card_univ, hcardY] at hpart; omega
    obtain ⟨w9, hW9⟩ := Finset.card_eq_one.mp hWcard
    have hw9m : w9 ∈ WFin := by rw [hW9]; exact Finset.mem_singleton_self w9
    have hw9 : w9 ∉ Set.range P.f := (Finset.mem_filter.mp hw9m).2
    obtain ⟨hm9_lt, hn9_iff, hn9_ind, hdeg9⟩ := w_mask_info_nc10y (by omega) P hmax w9 hw9
    let mw9 := maskOf (8 - 1) (fun j => if hj : j + 1 < 8 + 1 then decide (H.Adj w9 (P.f ⟨j + 1, hj⟩)) else false)
    let n9 := mw9 <<< 1
    have hdeg9_ge3 : 3 ≤ (List.range 8).countP (hasBit n9) := by
      rw [hdeg9]
      have hbij : (Finset.univ.filter (fun j : Fin 9 => H.Adj w9 (P.f j))).card = H.degree w9 := by
        rw [← H.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun j _ => P.f j) ?_ (fun _ _ _ _ h => P.inj h) ?_
        · intro j hj; exact (H.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hj).2
        · intro u hu
          have huP : u ∈ Set.range P.f := by_contra fun hnot => by
            have huW : u ∈ WFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
            rw [hW9, Finset.mem_singleton] at huW
            have hloop : H.Adj w9 u := (H.mem_neighborFinset _ _).mp hu
            rw [huW] at hloop; exact H.loopless.irrefl w9 hloop
          obtain ⟨j, hj⟩ := huP
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj ▸ (H.mem_neighborFinset _ _).mp hu⟩, hj⟩
      rw [hbij]; exact hHdeg3 w9
    have hn9_mem : n9 ∈ indep7_ge3 := indep7_ge3_mem hm9_lt hdeg9_ge3 hn9_ind
    have hdeg0_3 : 3 ≤ (List.range 8).countP (hasBit n0) := by rw [← hdeg0]; exact hHdeg3 (P.f 0)
    have hdeg8_3 : 3 ≤ (List.range 8).countP (hasBit n8) := by
      change H.degree (P.f (Fin.last 8)) = (List.range 8).countP (hasBit n8) at hdeg8
      rw [← hdeg8]; exact hHdeg3 (P.f (Fin.last 8))
    have hnoExt_b : ((!(List.range 7).any (fun i => decide (i ≥ 1) && hasBit n9 i && hasBit n0 (i + 1))) &&
        (!(List.range 8).any (fun i => decide (i ≥ 2) && hasBit n9 i && hasBit n8 (i - 1)))) = true := by
      rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', Bool.eq_false_iff, Bool.eq_false_iff]
      constructor
      · intro ha; rw [List.any_eq_true] at ha
        rcases ha with ⟨i, hi, hcond⟩; rw [List.mem_range] at hi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨hi1, h9i⟩, h0i⟩
        exact noExt0_nc10y P hmax hw9 ⟨i, by omega⟩ ((hn9_iff ⟨i, by omega⟩).mp h9i) ((hn0_iff ⟨i + 1, by omega⟩).mp h0i)
      · intro ha; rw [List.any_eq_true] at ha
        rcases ha with ⟨i, hi, hcond⟩; rw [List.mem_range] at hi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨hi2, h9i⟩, h8i⟩
        have he1 : (⟨i - 1, by omega⟩ : Fin 8).succ = ⟨i, by omega⟩ := Fin.ext (by simp; omega)
        have he2 : (⟨i - 1, by omega⟩ : Fin 8).castSucc = ⟨i - 1, by omega⟩ := Fin.ext rfl
        exact noExtK_nc10y P hmax hw9 ⟨i - 1, by omega⟩ (he1 ▸ (hn9_iff ⟨i, by omega⟩).mp h9i) (he2 ▸ (hnk_iff ⟨i - 1, by omega⟩).mp h8i)
    have hok_raw := ok108_elim m0 m8 n9 (allMask_true (allMask_true dec_t108 hm0_lt) hm8_lt)
      hdeg0_3 hdeg8_3 hnoOre_b hn9_mem hnoExt_b
    let v : Fin 10 → (Y : Set V) := fun i => if h : i.1 ≤ 8 then P.f ⟨i.1, by omega⟩ else w9
    have hv_surj : Function.Surjective v := fun y => by
      by_cases hyP : y ∈ Set.range P.f
      · obtain ⟨j, rfl⟩ := hyP; refine ⟨⟨j.1, by omega⟩, ?_⟩; dsimp only [v]; rw [dif_pos (by omega)]
      · have hyW : y ∈ WFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyP⟩
        rw [hW9, Finset.mem_singleton] at hyW; subst hyW
        exact ⟨9, by dsimp only [v]; rw [dif_neg (by omega)]⟩
    have hv9 : v 9 = w9 := by simp [v]
    have hvp : ∀ t : Fin 10, ∀ ht : t.1 ≤ 8, v t = P.f ⟨t.1, by omega⟩ := fun t ht => by
      dsimp only [v]; rw [dif_pos ht]
    have hms_g108 : ∀ i j : Fin 10, hasBit (g108 n0 n8 n9 i.1) j.1 = true → i = j ∨ G.Adj (v i).1 (v j).1 := fun i j hij => by
      dsimp only [g108] at hij
      by_cases hi0 : i.1 = 0
      · rw [if_pos hi0, hasBit_or, show (1 : Nat) = 1 <<< 0 from rfl, hasBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hij
        have hi' : i = 0 := Fin.ext hi0; subst hi'
        rcases hij with hj0 | hbn0
        · left; exact Fin.ext (by omega)
        · have hj8 : j.1 ≤ 8 := by
            by_contra hgt; have hj9 : j.1 = 9 := by omega
            have hlt2 : hasBit n0 9 = false := by
              dsimp only [n0]; rw [hasBit_or, hasBit_shiftLeft, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
              refine ⟨by decide, Or.inr ?_⟩
              rw [hasBit_eq_testBit, Nat.testBit_lt_two_pow (lt_trans hm0_lt (by decide : 2^6 < 2^7))]
            rw [hj9, hlt2] at hbn0; cases hbn0
          right; rw [hvp 0 (by omega), hvp j hj8]; exact (hn0_iff ⟨j.1, by omega⟩).mp hbn0
      · by_cases hi8 : i.1 = 8
        · rw [if_neg hi0, if_pos hi8, hasBit_or, hasBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hij
          have hi' : i = 8 := Fin.ext hi8; subst hi'
          rcases hij with hj8 | hbn8
          · left; exact Fin.ext (by omega)
          · have hj8' : j.1 ≤ 8 := by
              by_contra hgt; have hj9 : j.1 = 9 := by omega
              have hlt2 : hasBit n8 9 = false := by
                dsimp only [n8]; rw [hasBit_or, hasBit_two_pow, hasBit_shiftLeft, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
                refine ⟨by decide, Or.inr ?_⟩
                rw [hasBit_eq_testBit, Nat.testBit_lt_two_pow (lt_trans hm8_lt (by decide : 2^6 < 2^8))]
              rw [hj9, hlt2] at hbn8; cases hbn8
            right; rw [hvp 8 (by omega), hvp j hj8']; exact (hnk_iff ⟨j.1, by omega⟩).mp hbn8
        · by_cases hi9 : i.1 = 9
          · rw [if_neg hi0, if_neg hi8, if_pos hi9, hasBit_or, hasBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hij
            have hi' : i = 9 := Fin.ext hi9; subst hi'
            rcases hij with hj9 | hbn9
            · left; exact Fin.ext (by omega)
            · have hj8' : j.1 ≤ 8 := by
                by_contra hgt; have hj9' : j.1 = 9 := by omega
                have hlt2 : hasBit n9 9 = false := by
                  dsimp only [n9]; rw [hasBit_shiftLeft, Bool.and_eq_false_iff]; right
                  rw [hasBit_eq_testBit, Nat.testBit_lt_two_pow (lt_trans hm9_lt (by decide : 2^7 < 2^8))]
                rw [hj9', hlt2] at hbn9; cases hbn9
              right; rw [hv9, hvp j hj8']; exact (hn9_iff ⟨j.1, by omega⟩).mp hbn9
          · rw [if_neg hi0, if_neg hi8, if_neg hi9] at hij
            simp only [hasBit_or, Bool.or_eq_true] at hij
            have hi8le : i.1 ≤ 8 := by omega
            rcases hij with (((hpm | h0b) | h8b) | h9b)
            · dsimp only [pathMask] at hpm
              simp only [hasBit_or, Bool.or_eq_true, hasBit_two_pow, decide_eq_true_eq] at hpm
              rcases hpm with (heq | h1) | h2
              · left; exact Fin.ext heq
              · split_ifs at h1 with hgt
                · rw [hasBit_two_pow, decide_eq_true_eq] at h1
                  right; rw [hvp i hi8le, hvp j (by omega)]; exact pAdj_nc10y P i.1 j.1 (by omega) (by omega) (Or.inr (by omega))
                · simp [hasBit] at h1
              · split_ifs at h2 with hlt
                · rw [hasBit_two_pow, decide_eq_true_eq] at h2
                  right; rw [hvp i hi8le, hvp j (by omega)]; exact pAdj_nc10y P i.1 j.1 (by omega) (by omega) (Or.inl (by omega))
                · simp [hasBit] at h2
            · split_ifs at h0b with hn0i
              · rw [hasBit_two_pow, decide_eq_true_eq] at h0b
                have hj0 : j = 0 := Fin.ext h0b.symm; subst hj0
                right; rw [hvp i hi8le, hvp 0 (by omega)]; exact ((hn0_iff ⟨i.1, by omega⟩).mp hn0i).symm
              · simp [hasBit] at h0b
            · split_ifs at h8b with hn8i
              · rw [hasBit_two_pow, decide_eq_true_eq] at h8b
                have hj8 : j = 8 := Fin.ext h8b.symm; subst hj8
                right; rw [hvp i hi8le, hvp 8 (by omega)]; exact ((hnk_iff ⟨i.1, by omega⟩).mp hn8i).symm
              · simp [hasBit] at h8b
            · split_ifs at h9b with hn9i
              · rw [hasBit_two_pow, decide_eq_true_eq] at h9b
                have hj9 : j = 9 := Fin.ext h9b.symm; subst hj9
                right; rw [hvp i hi8le, hv9]; exact ((hn9_iff ⟨i.1, by omega⟩).mp hn9i).symm
              · simp [hasBit] at h9b
    split_ifs at hok_raw with h444
    · obtain ⟨a0, ha0A⟩ := hANe
      obtain ⟨m, hm⟩ := hv_surj ⟨a0, hASub ha0A⟩
      exact cds4_of_checkTuples G Y v hv_surj A (fun x => x == m.1)
        (fun j hj => by rw [beq_iff_eq] at hj; have : j = m := Fin.ext hj; rw [this, hm]; exact ha0A)
        (fun i => g108 n0 n8 n9 i.1) hms_g108 ts108
        (fun t ht => by simpa using (List.all_eq_true.mp ts108_lt) t ht)
        (hok_raw m.1 (List.mem_range.mpr m.2))
    · exact cds4_of_checkTuples G Y v hv_surj A (isDeg3_108 n0 n8 n9) (fun j hj => by
        dsimp only [isDeg3_108] at hj
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hj
        rcases hj with (⟨hj0, h⟩ | ⟨hj8, h⟩) | ⟨hj9, h⟩
        · have : j = 0 := Fin.ext hj0; subst this
          by_contra hnot
          have hv0 : v 0 = P.f 0 := by simp [v]
          rw [hv0] at hnot; have := hHdeg4 (P.f 0) hnot
          change H.degree (P.f 0) = (List.range 8).countP (hasBit n0) at hdeg0
          rw [hdeg0] at this; omega
        · have : j = 8 := Fin.ext hj8; subst this
          by_contra hnot
          have hv8 : v 8 = P.f (Fin.last 8) := by simp [v]
          rw [hv8] at hnot; have := hHdeg4 (P.f (Fin.last 8)) hnot
          change H.degree (P.f (Fin.last 8)) = (List.range 8).countP (hasBit n8) at hdeg8
          rw [hdeg8] at this; omega
        · have : j = 9 := Fin.ext hj9; subst this
          by_contra hnot
          rw [hv9] at hnot; have := hHdeg4 w9 hnot
          have hdeg9' : H.degree w9 = (List.range 8).countP (hasBit n9) := by
            rw [hdeg9, ← H.card_neighborFinset_eq_degree]
            symm
            refine Finset.card_bij (fun j _ => P.f j) ?_ (fun _ _ _ _ h => P.inj h) ?_
            · intro j hj; exact (H.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hj).2
            · intro u hu
              have huP : u ∈ Set.range P.f := by_contra fun hnot => by
                have huW : u ∈ WFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
                rw [hW9, Finset.mem_singleton] at huW
                have hloop : H.Adj w9 u := (H.mem_neighborFinset _ _).mp hu
                rw [huW] at hloop; exact H.loopless.irrefl w9 hloop
              obtain ⟨j, hj⟩ := huP
              exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj ▸ (H.mem_neighborFinset _ _).mp hu⟩, hj⟩
          rw [hdeg9'] at this; omega)
        (fun i => g108 n0 n8 n9 i.1) hms_g108 ts108
        (fun t ht => by simpa using (List.all_eq_true.mp ts108_lt) t ht) hok_raw
  · -- `k = 7`, `|W| = 2`
    right
    have hnoOre := max_path_no_ore_nc10y hYconn (by omega) P hmax (Or.inl (by omega))
    obtain ⟨hm0_lt, hm7_lt, hn0_iff, hnk_iff, _, _, hdeg0, hdeg7, hnoOre_b⟩ :=
      end_masks_nc10y (by omega) P hnoOre hno0 hnok
    let m0 := maskOf (7 - 2) (fun j => if hj : j + 2 < 7 + 1 then decide (H.Adj (P.f 0) (P.f ⟨j + 2, hj⟩)) else false)
    let m7 := maskOf (7 - 2) (fun j => if hj : j + 1 < 7 + 1 then decide (H.Adj (P.f (Fin.last 7)) (P.f ⟨j + 1, hj⟩)) else false)
    let n0 := 2 ||| (m0 <<< 2)
    let n7 := (1 <<< 6) ||| (m7 <<< 1)
    let WFin : Finset (Y : Set V) := Finset.univ.filter (fun w => w ∉ Set.range P.f)
    have hWcard : WFin.card = 2 := by
      have himg : (Finset.univ.image P.f).card = 8 := by
        rw [Finset.card_image_of_injective _ P.inj, Finset.card_univ, Fintype.card_fin]
      have hpart := (Finset.univ : Finset (Y : Set V)).card_filter_add_card_filter_not (fun w => w ∈ Set.range P.f)
      have heq : Finset.univ.filter (fun w => w ∈ Set.range P.f) = Finset.univ.image P.f := by ext x; simp
      have hW_eq : Finset.univ.filter (fun w : (Y : Set V) => ¬ w ∈ Set.range P.f) = WFin := rfl
      rw [heq, himg, hW_eq, Finset.card_univ, hcardY] at hpart; omega
    obtain ⟨w8, w9, hw89, hW89⟩ := Finset.card_eq_two.mp hWcard
    have hw8m : w8 ∈ WFin := by rw [hW89]; exact Finset.mem_insert_self w8 {w9}
    have hw9m : w9 ∈ WFin := by rw [hW89]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self w9)
    have hw8 : w8 ∉ Set.range P.f := (Finset.mem_filter.mp hw8m).2
    have hw9 : w9 ∉ Set.range P.f := (Finset.mem_filter.mp hw9m).2
    obtain ⟨hm8_lt, hn8_iff, hn8_ind, hdeg8_p⟩ := w_mask_info_nc10y (by omega) P hmax w8 hw8
    obtain ⟨hm9_lt, hn9_iff, hn9_ind, hdeg9_p⟩ := w_mask_info_nc10y (by omega) P hmax w9 hw9
    let mw8 := maskOf (7 - 1) (fun j => if hj : j + 1 < 7 + 1 then decide (H.Adj w8 (P.f ⟨j + 1, hj⟩)) else false)
    let mw9 := maskOf (7 - 1) (fun j => if hj : j + 1 < 7 + 1 then decide (H.Adj w9 (P.f ⟨j + 1, hj⟩)) else false)
    let n8 := mw8 <<< 1
    let n9 := mw9 <<< 1
    have hdeg_split : ∀ (w : (Y : Set V)), w ∉ Set.range P.f → w ∈ WFin →
        H.degree w = (Finset.univ.filter (fun j : Fin 8 => H.Adj w (P.f j))).card +
          (if (w = w8 ∧ H.Adj w w9) ∨ (w = w9 ∧ H.Adj w w8) then 1 else 0) := by
      intro w hw hwW
      rw [← H.card_neighborFinset_eq_degree]
      have hdisj_nf : Disjoint (Finset.univ.filter (fun u : (Y : Set V) => u ∈ Set.range P.f ∧ H.Adj w u))
          (Finset.univ.filter (fun u : (Y : Set V) => u ∉ Set.range P.f ∧ H.Adj w u)) := by
        rw [Finset.disjoint_left]; intro u hu1 hu2
        exact (Finset.mem_filter.mp hu2).2.1 (Finset.mem_filter.mp hu1).2.1
      have hunion_nf : H.neighborFinset w =
          Finset.univ.filter (fun u : (Y : Set V) => u ∈ Set.range P.f ∧ H.Adj w u) ∪
          Finset.univ.filter (fun u : (Y : Set V) => u ∉ Set.range P.f ∧ H.Adj w u) := by
        ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, H.mem_neighborFinset]
        by_cases hu : u ∈ Set.range P.f <;> simp [hu]
      rw [hunion_nf, Finset.card_union_of_disjoint hdisj_nf]
      have h1 : (Finset.univ.filter (fun u : (Y : Set V) => u ∈ Set.range P.f ∧ H.Adj w u)).card =
          (Finset.univ.filter (fun j : Fin 8 => H.Adj w (P.f j))).card := by
        refine Finset.card_bij (fun u hu => Classical.choose (Finset.mem_filter.mp hu).2.1) ?_ ?_ ?_
        · intro u hu
          have hspec := Classical.choose_spec (Finset.mem_filter.mp hu).2.1
          have hadj : H.Adj w (P.f (Classical.choose (Finset.mem_filter.mp hu).2.1)) := by
            rw [hspec]; exact (Finset.mem_filter.mp hu).2.2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
        · intro u1 hu1 u2 hu2 heq
          have h1s := Classical.choose_spec (Finset.mem_filter.mp hu1).2.1
          have h2s := Classical.choose_spec (Finset.mem_filter.mp hu2).2.1
          rw [← h1s, ← h2s, heq]
        · intro j hj
          exact ⟨P.f j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, rfl⟩, (Finset.mem_filter.mp hj).2⟩,
            P.inj (Classical.choose_spec (show P.f j ∈ Set.range P.f from ⟨j, rfl⟩))⟩
      have h2 : (Finset.univ.filter (fun u : (Y : Set V) => u ∉ Set.range P.f ∧ H.Adj w u)).card =
          if (w = w8 ∧ H.Adj w w9) ∨ (w = w9 ∧ H.Adj w w8) then 1 else 0 := by
        rw [hW89, Finset.mem_insert, Finset.mem_singleton] at hwW
        rcases hwW with hweq | hweq
        · rw [hweq]
          have heq : Finset.univ.filter (fun u : (Y : Set V) => u ∉ Set.range P.f ∧ H.Adj w8 u) =
              if H.Adj w8 w9 then {w9} else ∅ := by
            split_ifs with ha
            · ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨huP, hadj⟩
                have huW : u ∈ WFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huP⟩
                rw [hW89, Finset.mem_insert, Finset.mem_singleton] at huW
                rcases huW with rfl | rfl; exact absurd hadj (H.loopless.irrefl _); rfl
              · rintro rfl; exact ⟨hw9, ha⟩
            · rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
              rcases Finset.mem_filter.mp hu with ⟨_, huP, hadj⟩
              have huW : u ∈ WFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huP⟩
              rw [hW89, Finset.mem_insert, Finset.mem_singleton] at huW
              rcases huW with rfl | rfl; exact H.loopless.irrefl _ hadj; exact ha hadj
          rw [heq]; by_cases ha : H.Adj w8 w9 <;> simp [ha, hw89]
        · rw [hweq]
          have heq : Finset.univ.filter (fun u : (Y : Set V) => u ∉ Set.range P.f ∧ H.Adj w9 u) =
              if H.Adj w9 w8 then {w8} else ∅ := by
            split_ifs with ha
            · ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨huP, hadj⟩
                have huW : u ∈ WFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huP⟩
                rw [hW89, Finset.mem_insert, Finset.mem_singleton] at huW
                rcases huW with rfl | rfl; rfl; exact absurd hadj (H.loopless.irrefl _)
              · rintro rfl; exact ⟨hw8, ha⟩
            · rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
              rcases Finset.mem_filter.mp hu with ⟨_, huP, hadj⟩
              have huW : u ∈ WFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huP⟩
              rw [hW89, Finset.mem_insert, Finset.mem_singleton] at huW
              rcases huW with rfl | rfl; exact ha hadj; exact H.loopless.irrefl _ hadj
          rw [heq]; by_cases ha : H.Adj w9 w8 <;> simp [ha, hw89.symm]
      rw [h1, h2]
    have hdeg8_eq : H.degree w8 = (List.range 7).countP (hasBit n8) + (if H.Adj w8 w9 then 1 else 0) := by
      have hs := hdeg_split w8 hw8 (by rw [hW89]; exact Finset.mem_insert_self w8 {w9})
      rw [hdeg8_p, hs]; congr 1; by_cases ha : H.Adj w8 w9 <;> simp [ha, hw89]
    have hdeg9_eq : H.degree w9 = (List.range 7).countP (hasBit n9) + (if H.Adj w8 w9 then 1 else 0) := by
      have hs := hdeg_split w9 hw9 (by rw [hW89]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self w9))
      rw [hdeg9_p, hs]; congr 1; by_cases ha : H.Adj w8 w9 <;> simp [ha, hw89.symm, H.adj_comm]
    have hdeg0_3 : 3 ≤ (List.range 7).countP (hasBit n0) := by rw [← hdeg0]; exact hHdeg3 (P.f 0)
    have hdeg7_3 : 3 ≤ (List.range 7).countP (hasBit n7) := by
      change H.degree (P.f (Fin.last 7)) = (List.range 7).countP (hasBit n7) at hdeg7
      rw [← hdeg7]; exact hHdeg3 (P.f (Fin.last 7))
    have hnoExt_b : ((!(List.range 6).any (fun i => decide (i ≥ 1) && (hasBit n8 i || hasBit n9 i) && hasBit n0 (i + 1))) &&
        (!(List.range 7).any (fun i => decide (i ≥ 2) && (hasBit n8 i || hasBit n9 i) && hasBit n7 (i - 1)))) = true := by
      rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', Bool.eq_false_iff, Bool.eq_false_iff]
      constructor
      · intro ha; rw [List.any_eq_true] at ha
        rcases ha with ⟨i, hi, hcond⟩; rw [List.mem_range] at hi
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨hi1, h8i | h9i⟩, h0i⟩
        · exact noExt0_nc10y P hmax hw8 ⟨i, by omega⟩ ((hn8_iff ⟨i, by omega⟩).mp h8i) ((hn0_iff ⟨i + 1, by omega⟩).mp h0i)
        · exact noExt0_nc10y P hmax hw9 ⟨i, by omega⟩ ((hn9_iff ⟨i, by omega⟩).mp h9i) ((hn0_iff ⟨i + 1, by omega⟩).mp h0i)
      · intro ha; rw [List.any_eq_true] at ha
        rcases ha with ⟨i, hi, hcond⟩; rw [List.mem_range] at hi
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨hi2, h8i | h9i⟩, h7i⟩
        · have he1 : (⟨i - 1, by omega⟩ : Fin 7).succ = ⟨i, by omega⟩ := Fin.ext (by simp; omega)
          have he2 : (⟨i - 1, by omega⟩ : Fin 7).castSucc = ⟨i - 1, by omega⟩ := Fin.ext rfl
          exact noExtK_nc10y P hmax hw8 ⟨i - 1, by omega⟩ (he1 ▸ (hn8_iff ⟨i, by omega⟩).mp h8i) (he2 ▸ (hnk_iff ⟨i - 1, by omega⟩).mp h7i)
        · have he1 : (⟨i - 1, by omega⟩ : Fin 7).succ = ⟨i, by omega⟩ := Fin.ext (by simp; omega)
          have he2 : (⟨i - 1, by omega⟩ : Fin 7).castSucc = ⟨i - 1, by omega⟩ := Fin.ext rfl
          exact noExtK_nc10y P hmax hw9 ⟨i - 1, by omega⟩ (he1 ▸ (hn9_iff ⟨i, by omega⟩).mp h9i) (he2 ▸ (hnk_iff ⟨i - 1, by omega⟩).mp h7i)
    let v : Fin 10 → (Y : Set V) := fun i =>
      if h7 : i.1 ≤ 7 then P.f ⟨i.1, by omega⟩ else if i.1 = 8 then w8 else w9
    have hv_surj : Function.Surjective v := fun y => by
      by_cases hyP : y ∈ Set.range P.f
      · obtain ⟨j, rfl⟩ := hyP; refine ⟨⟨j.1, by omega⟩, ?_⟩; dsimp only [v]; rw [dif_pos (by omega)]
      · have hyW : y ∈ WFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyP⟩
        rw [hW89, Finset.mem_insert, Finset.mem_singleton] at hyW
        rcases hyW with rfl | rfl
        · exact ⟨8, by simp [v]⟩
        · exact ⟨9, by simp [v]⟩
    have hv8 : v 8 = w8 := by simp [v]
    have hv9 : v 9 = w9 := by simp [v]
    have hvp : ∀ t : Fin 10, ∀ ht : t.1 ≤ 7, v t = P.f ⟨t.1, by omega⟩ := fun t ht => by
      dsimp only [v]; rw [dif_pos ht]
    by_cases he89 : H.Adj w8 w9
    · have h8c : 2 ≤ (List.range 7).countP (hasBit n8) := by
        have := hHdeg3 w8; rw [hdeg8_eq, if_pos he89] at this; omega
      have h9c : 2 ≤ (List.range 7).countP (hasBit n9) := by
        have := hHdeg3 w9; rw [hdeg9_eq, if_pos he89] at this; omega
      have hn8_mem := indep6_ge2_mem hm8_lt h8c hn8_ind
      have hn9_mem := indep6_ge2_mem hm9_lt h9c hn9_ind
      have hnp : noPairW7 n8 n9 2 = true := by
        dsimp only [noPairW7]
        rw [Bool.not_eq_true', Bool.eq_false_iff]; intro ha; rw [List.any_eq_true] at ha
        rcases ha with ⟨i, hi, hcond1⟩; rw [List.mem_range] at hi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond1
        rcases hcond1 with ⟨⟨hi1, h8i⟩, hj⟩; rw [List.any_eq_true] at hj
        obtain ⟨j, hjr, hcond⟩ := hj; rw [List.mem_range] at hjr
        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨⟨hj1, h9j⟩, hne⟩, hle | hge⟩
        · exact noPair2_nc10y P hmax hw89 hw8 hw9 he89 (i := i) (j := j) (by omega) (by omega) (by omega)
            ((hn8_iff ⟨i, by omega⟩).mp h8i) ((hn9_iff ⟨j, by omega⟩).mp h9j)
        · exact noPair2_nc10y P hmax hw89.symm hw9 hw8 he89.symm (i := j) (j := i) (by omega) (by omega) (by omega)
            ((hn9_iff ⟨j, by omega⟩).mp h9j) ((hn8_iff ⟨i, by omega⟩).mp h8i)
      have hdeg89_one3 : (List.range 7).countP (hasBit n8) ≤ 2 ∨ (List.range 7).countP (hasBit n9) ≤ 2 := by
        have h := (List.all_eq_true.mp ((List.all_eq_true.mp dec_ok107_deg89) n8 hn8_mem)) n9 hn9_mem
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, hnp] at h
        rcases h with (h8 | h9) | hfalse
        · left; omega
        · right; omega
        · cases hfalse
      have hdeg3 : ((List.range 7).countP (hasBit n0) == 3 || (List.range 7).countP (hasBit n7) == 3 ||
          (List.range 7).countP (hasBit n8) + (if true then 1 else 0) == 3 ||
          (List.range 7).countP (hasBit n9) + (if true then 1 else 0) == 3) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, ite_true]
        rcases hdeg89_one3 with h8le | h9le
        · left; right; omega
        · right; omega
      have hdec107 : allMask 5 (fun m0 => allMask 5 (fun m7 => ok107 n8 n9 true m0 m7)) = true := by
        have h := (List.all_eq_true.mp ((List.all_eq_true.mp dec_t107_1) n8 hn8_mem)) n9 hn9_mem
        have hnp' : (List.range 7).any (fun i => decide (i ≥ 1) && hasBit n8 i &&
            (List.range 7).any (fun j => decide (j ≥ 1) && hasBit n9 j && (i != j) &&
              ((decide (i ≤ j) && decide (j - i ≤ 2)) || (decide (j ≤ i) && decide (i - j ≤ 2))))) = false := by
          simpa [noPairW7] using hnp
        rw [hnp', if_neg (by decide)] at h; exact h
      have hok := ok107_elim n8 n9 true m0 m7
        (allMask_true (allMask_true hdec107 hm0_lt) hm7_lt)
        hdeg0_3 hdeg7_3 hnoOre_b hnoExt_b hdeg3
      refine cds4_of_checkTuples G Y v hv_surj A (isDeg3_107 n0 n7 n8 n9 true) (fun j hj => by
        dsimp only [isDeg3_107] at hj
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hj
        rcases hj with (((⟨hj0, h⟩ | ⟨hj7, h⟩) | ⟨hj8, h⟩) | ⟨hj9, h⟩)
        · have : j = 0 := Fin.ext hj0; subst this; by_contra hnot
          have hv0 : v 0 = P.f 0 := by simp [v]
          rw [hv0] at hnot; have := hHdeg4 (P.f 0) hnot
          change H.degree (P.f 0) = (List.range 7).countP (hasBit n0) at hdeg0
          rw [hdeg0] at this; omega
        · have : j = 7 := Fin.ext hj7; subst this; by_contra hnot
          have hv7 : v 7 = P.f (Fin.last 7) := by simp [v]
          rw [hv7] at hnot; have := hHdeg4 (P.f (Fin.last 7)) hnot
          change H.degree (P.f (Fin.last 7)) = (List.range 7).countP (hasBit n7) at hdeg7
          rw [hdeg7] at this; omega
        · have : j = 8 := Fin.ext hj8; subst this; by_contra hnot
          rw [hv8] at hnot; have := hHdeg4 w8 hnot; rw [hdeg8_eq, if_pos he89] at this
          simp at h; omega
        · have : j = 9 := Fin.ext hj9; subst this; by_contra hnot
          rw [hv9] at hnot; have := hHdeg4 w9 hnot; rw [hdeg9_eq, if_pos he89] at this
          simp at h; omega)
        (fun i => g107 n0 n7 n8 n9 true i.1) (fun i j hij => ?_) ts107
        (fun t ht => by simpa using (List.all_eq_true.mp ts107_lt) t ht) hok
      dsimp only [g107] at hij
      by_cases hi0 : i.1 = 0
      · rw [if_pos hi0, hasBit_or, show (1 : Nat) = 1 <<< 0 from rfl, hasBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hij
        have hi' : i = 0 := Fin.ext hi0; subst hi'
        rcases hij with hj0 | hbn0
        · left; exact Fin.ext (by omega)
        · have hj7 : j.1 ≤ 7 := by
            by_contra hgt
            have : hasBit n0 j.1 = false := by
              dsimp only [n0]; rw [hasBit_or, hasBit_shiftLeft, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
              refine ⟨by rw [show (2:Nat) = 1<<<1 from rfl, hasBit_two_pow]; exact decide_eq_false (by omega), Or.inr ?_⟩
              rw [hasBit_eq_testBit, Nat.testBit_lt_two_pow (lt_of_lt_of_le hm0_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
            rw [this] at hbn0; cases hbn0
          right; rw [hvp 0 (by omega), hvp j hj7]; exact (hn0_iff ⟨j.1, by omega⟩).mp hbn0
      · by_cases hi7 : i.1 = 7
        · rw [if_neg hi0, if_pos hi7, hasBit_or, hasBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hij
          have hi' : i = 7 := Fin.ext hi7; subst hi'
          rcases hij with hj7 | hbn7
          · left; exact Fin.ext (by omega)
          · have hj7' : j.1 ≤ 7 := by
              by_contra hgt
              have : hasBit n7 j.1 = false := by
                dsimp only [n7]; rw [hasBit_or, hasBit_two_pow, hasBit_shiftLeft, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
                refine ⟨decide_eq_false (by omega), Or.inr ?_⟩
                rw [hasBit_eq_testBit, Nat.testBit_lt_two_pow (lt_of_lt_of_le hm7_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
              rw [this] at hbn7; cases hbn7
            right; rw [hvp 7 (by omega), hvp j hj7']; exact (hnk_iff ⟨j.1, by omega⟩).mp hbn7
        · by_cases hi8 : i.1 = 8
          · rw [if_neg hi0, if_neg hi7, if_pos hi8, if_pos rfl, hasBit_or, hasBit_or, Bool.or_eq_true, Bool.or_eq_true,
              hasBit_two_pow, hasBit_two_pow, decide_eq_true_eq, decide_eq_true_eq] at hij
            have hi' : i = 8 := Fin.ext hi8; subst hi'
            rcases hij with (hj8 | hbn8) | hj9
            · left; exact Fin.ext (by omega)
            · have hj7' : j.1 ≤ 7 := by
                by_contra hgt
                have : hasBit n8 j.1 = false := by
                  dsimp only [n8]; rw [hasBit_shiftLeft, Bool.and_eq_false_iff]; right
                  rw [hasBit_eq_testBit, Nat.testBit_lt_two_pow (lt_of_lt_of_le hm8_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
                rw [this] at hbn8; cases hbn8
              right; rw [hv8, hvp j hj7']; exact (hn8_iff ⟨j.1, by omega⟩).mp hbn8
            · right; have hj9' : j = 9 := Fin.ext (by omega); subst hj9'
              rw [hv8, hv9]; exact he89
          · by_cases hi9 : i.1 = 9
            · rw [if_neg hi0, if_neg hi7, if_neg hi8, if_pos hi9, if_pos rfl, hasBit_or, hasBit_or, Bool.or_eq_true, Bool.or_eq_true,
                hasBit_two_pow, hasBit_two_pow, decide_eq_true_eq, decide_eq_true_eq] at hij
              have hi' : i = 9 := Fin.ext hi9; subst hi'
              rcases hij with (hj9 | hbn9) | hj8
              · left; exact Fin.ext (by omega)
              · have hj7' : j.1 ≤ 7 := by
                  by_contra hgt
                  have : hasBit n9 j.1 = false := by
                    dsimp only [n9]; rw [hasBit_shiftLeft, Bool.and_eq_false_iff]; right
                    rw [hasBit_eq_testBit, Nat.testBit_lt_two_pow (lt_of_lt_of_le hm9_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
                  rw [this] at hbn9; cases hbn9
                right; rw [hv9, hvp j hj7']; exact (hn9_iff ⟨j.1, by omega⟩).mp hbn9
              · right; have hj8' : j = 8 := Fin.ext (by omega); subst hj8'
                rw [hv9, hv8]; exact he89.symm
            · rw [if_neg hi0, if_neg hi7, if_neg hi8, if_neg hi9] at hij
              simp only [hasBit_or, Bool.or_eq_true] at hij
              have hi7le : i.1 ≤ 7 := by omega
              rcases hij with ((((hpm | h0b) | h7b) | h8b) | h9b)
              · dsimp only [pathMask] at hpm
                simp only [hasBit_or, Bool.or_eq_true, hasBit_two_pow, decide_eq_true_eq] at hpm
                rcases hpm with (heq | h1) | h2
                · left; exact Fin.ext heq
                · split_ifs at h1 with hgt
                  · rw [hasBit_two_pow, decide_eq_true_eq] at h1
                    right; rw [hvp i hi7le, hvp j (by omega)]; exact pAdj_nc10y P i.1 j.1 (by omega) (by omega) (Or.inr (by omega))
                  · simp [hasBit] at h1
                · split_ifs at h2 with hlt
                  · rw [hasBit_two_pow, decide_eq_true_eq] at h2
                    right; rw [hvp i hi7le, hvp j (by omega)]; exact pAdj_nc10y P i.1 j.1 (by omega) (by omega) (Or.inl (by omega))
                  · simp [hasBit] at h2
              · split_ifs at h0b with hn0i
                · rw [hasBit_two_pow, decide_eq_true_eq] at h0b
                  have hj0 : j = 0 := Fin.ext h0b.symm; subst hj0
                  right; rw [hvp i hi7le, hvp 0 (by omega)]; exact ((hn0_iff ⟨i.1, by omega⟩).mp hn0i).symm
                · simp [hasBit] at h0b
              · split_ifs at h7b with hn7i
                · rw [hasBit_two_pow, decide_eq_true_eq] at h7b
                  have hj7 : j = 7 := Fin.ext h7b.symm; subst hj7
                  right; rw [hvp i hi7le, hvp 7 (by omega)]; exact ((hnk_iff ⟨i.1, by omega⟩).mp hn7i).symm
                · simp [hasBit] at h7b
              · split_ifs at h8b with hn8i
                · rw [hasBit_two_pow, decide_eq_true_eq] at h8b
                  have hj8 : j = 8 := Fin.ext (by omega); subst hj8
                  right; rw [hvp i hi7le, hv8]; exact ((hn8_iff ⟨i.1, by omega⟩).mp hn8i).symm
                · simp [hasBit] at h8b
              · split_ifs at h9b with hn9i
                · rw [hasBit_two_pow, decide_eq_true_eq] at h9b
                  have hj9 : j = 9 := Fin.ext (by omega); subst hj9
                  right; rw [hvp i hi7le, hv9]; exact ((hn9_iff ⟨i.1, by omega⟩).mp hn9i).symm
                · simp [hasBit] at h9b
    · -- `e89 = false`: `n8, n9 ∈ indep6_ge3`, `deg8, deg9 ≤ 3`
      have h8c : 3 ≤ (List.range 7).countP (hasBit n8) := by
        have := hHdeg3 w8; rw [hdeg8_eq, if_neg he89] at this; omega
      have h9c : 3 ≤ (List.range 7).countP (hasBit n9) := by
        have := hHdeg3 w9; rw [hdeg9_eq, if_neg he89] at this; omega
      have hn8_mem := indep6_ge3_mem hm8_lt h8c hn8_ind
      have hn9_mem := indep6_ge3_mem hm9_lt h9c hn9_ind
      have h8_le3 : (List.range 7).countP (hasBit n8) ≤ 3 := by
        have : indep6_ge3.all (fun x => decide ((List.range 7).countP (hasBit x) ≤ 3)) = true := by decide
        exact decide_eq_true_eq.mp ((List.all_eq_true.mp this) n8 hn8_mem)
      have h9_le3 : (List.range 7).countP (hasBit n9) ≤ 3 := by
        have : indep6_ge3.all (fun x => decide ((List.range 7).countP (hasBit x) ≤ 3)) = true := by decide
        exact decide_eq_true_eq.mp ((List.all_eq_true.mp this) n9 hn9_mem)
      have hdeg3 : ((List.range 7).countP (hasBit n0) == 3 || (List.range 7).countP (hasBit n7) == 3 ||
          (List.range 7).countP (hasBit n8) + (if false then 1 else 0) == 3 ||
          (List.range 7).countP (hasBit n9) + (if false then 1 else 0) == 3) = true := by
        have h8eq : (List.range 7).countP (hasBit n8) = 3 := by omega
        simp [h8eq]
      have hok := ok107_elim n8 n9 false m0 m7
        (allMask_true (allMask_true ((List.all_eq_true.mp ((List.all_eq_true.mp dec_t107_0) n8 hn8_mem)) n9 hn9_mem) hm0_lt) hm7_lt)
        hdeg0_3 hdeg7_3 hnoOre_b hnoExt_b hdeg3
      refine cds4_of_checkTuples G Y v hv_surj A (isDeg3_107 n0 n7 n8 n9 false) (fun j hj => by
        dsimp only [isDeg3_107] at hj
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hj
        rcases hj with (((⟨hj0, h⟩ | ⟨hj7, h⟩) | ⟨hj8, _⟩) | ⟨hj9, _⟩)
        · have : j = 0 := Fin.ext hj0; subst this; by_contra hnot
          have hv0 : v 0 = P.f 0 := by simp [v]
          rw [hv0] at hnot; have := hHdeg4 (P.f 0) hnot
          change H.degree (P.f 0) = (List.range 7).countP (hasBit n0) at hdeg0
          rw [hdeg0] at this; omega
        · have : j = 7 := Fin.ext hj7; subst this; by_contra hnot
          have hv7 : v 7 = P.f (Fin.last 7) := by simp [v]
          rw [hv7] at hnot; have := hHdeg4 (P.f (Fin.last 7)) hnot
          change H.degree (P.f (Fin.last 7)) = (List.range 7).countP (hasBit n7) at hdeg7
          rw [hdeg7] at this; omega
        · have : j = 8 := Fin.ext hj8; subst this; by_contra hnot
          rw [hv8] at hnot; have := hHdeg4 w8 hnot; rw [hdeg8_eq, if_neg he89] at this; omega
        · have : j = 9 := Fin.ext hj9; subst this; by_contra hnot
          rw [hv9] at hnot; have := hHdeg4 w9 hnot; rw [hdeg9_eq, if_neg he89] at this; omega)
        (fun i => g107 n0 n7 n8 n9 false i.1) (fun i j hij => ?_) ts107
        (fun t ht => by simpa using (List.all_eq_true.mp ts107_lt) t ht) hok
      dsimp only [g107] at hij
      by_cases hi0 : i.1 = 0
      · rw [if_pos hi0, hasBit_or, show (1 : Nat) = 1 <<< 0 from rfl, hasBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hij
        have hi' : i = 0 := Fin.ext hi0; subst hi'
        rcases hij with hj0 | hbn0
        · left; exact Fin.ext (by omega)
        · have hj7 : j.1 ≤ 7 := by
            by_contra hgt
            have : hasBit n0 j.1 = false := by
              dsimp only [n0]; rw [hasBit_or, hasBit_shiftLeft, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
              refine ⟨by rw [show (2:Nat) = 1<<<1 from rfl, hasBit_two_pow]; exact decide_eq_false (by omega), Or.inr ?_⟩
              rw [hasBit_eq_testBit, Nat.testBit_lt_two_pow (lt_of_lt_of_le hm0_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
            rw [this] at hbn0; cases hbn0
          right; rw [hvp 0 (by omega), hvp j hj7]; exact (hn0_iff ⟨j.1, by omega⟩).mp hbn0
      · by_cases hi7 : i.1 = 7
        · rw [if_neg hi0, if_pos hi7, hasBit_or, hasBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hij
          have hi' : i = 7 := Fin.ext hi7; subst hi'
          rcases hij with hj7 | hbn7
          · left; exact Fin.ext (by omega)
          · have hj7' : j.1 ≤ 7 := by
              by_contra hgt
              have : hasBit n7 j.1 = false := by
                dsimp only [n7]; rw [hasBit_or, hasBit_two_pow, hasBit_shiftLeft, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
                refine ⟨decide_eq_false (by omega), Or.inr ?_⟩
                rw [hasBit_eq_testBit, Nat.testBit_lt_two_pow (lt_of_lt_of_le hm7_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
              rw [this] at hbn7; cases hbn7
            right; rw [hvp 7 (by omega), hvp j hj7']; exact (hnk_iff ⟨j.1, by omega⟩).mp hbn7
        · by_cases hi8 : i.1 = 8
          · rw [if_neg hi0, if_neg hi7, if_pos hi8, if_neg (by decide : ¬false = true), Nat.or_zero,
              hasBit_or, Bool.or_eq_true, hasBit_two_pow, decide_eq_true_eq] at hij
            have hi' : i = 8 := Fin.ext hi8; subst hi'
            rcases hij with hj8 | hbn8
            · left; exact Fin.ext (by omega)
            · have hj7' : j.1 ≤ 7 := by
                by_contra hgt
                have : hasBit n8 j.1 = false := by
                  dsimp only [n8]; rw [hasBit_shiftLeft, Bool.and_eq_false_iff]; right
                  rw [hasBit_eq_testBit, Nat.testBit_lt_two_pow (lt_of_lt_of_le hm8_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
                rw [this] at hbn8; cases hbn8
              right; rw [hv8, hvp j hj7']; exact (hn8_iff ⟨j.1, by omega⟩).mp hbn8
          · by_cases hi9 : i.1 = 9
            · rw [if_neg hi0, if_neg hi7, if_neg hi8, if_pos hi9, if_neg (by decide : ¬false = true), Nat.or_zero,
                hasBit_or, Bool.or_eq_true, hasBit_two_pow, decide_eq_true_eq] at hij
              have hi' : i = 9 := Fin.ext hi9; subst hi'
              rcases hij with hj9 | hbn9
              · left; exact Fin.ext (by omega)
              · have hj7' : j.1 ≤ 7 := by
                  by_contra hgt
                  have : hasBit n9 j.1 = false := by
                    dsimp only [n9]; rw [hasBit_shiftLeft, Bool.and_eq_false_iff]; right
                    rw [hasBit_eq_testBit, Nat.testBit_lt_two_pow (lt_of_lt_of_le hm9_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
                  rw [this] at hbn9; cases hbn9
                right; rw [hv9, hvp j hj7']; exact (hn9_iff ⟨j.1, by omega⟩).mp hbn9
            · rw [if_neg hi0, if_neg hi7, if_neg hi8, if_neg hi9] at hij
              simp only [hasBit_or, Bool.or_eq_true] at hij
              have hi7le : i.1 ≤ 7 := by omega
              rcases hij with ((((hpm | h0b) | h7b) | h8b) | h9b)
              · dsimp only [pathMask] at hpm
                simp only [hasBit_or, Bool.or_eq_true, hasBit_two_pow, decide_eq_true_eq] at hpm
                rcases hpm with (heq | h1) | h2
                · left; exact Fin.ext heq
                · split_ifs at h1 with hgt
                  · rw [hasBit_two_pow, decide_eq_true_eq] at h1
                    right; rw [hvp i hi7le, hvp j (by omega)]; exact pAdj_nc10y P i.1 j.1 (by omega) (by omega) (Or.inr (by omega))
                  · simp [hasBit] at h1
                · split_ifs at h2 with hlt
                  · rw [hasBit_two_pow, decide_eq_true_eq] at h2
                    right; rw [hvp i hi7le, hvp j (by omega)]; exact pAdj_nc10y P i.1 j.1 (by omega) (by omega) (Or.inl (by omega))
                  · simp [hasBit] at h2
              · split_ifs at h0b with hn0i
                · rw [hasBit_two_pow, decide_eq_true_eq] at h0b
                  have hj0 : j = 0 := Fin.ext h0b.symm; subst hj0
                  right; rw [hvp i hi7le, hvp 0 (by omega)]; exact ((hn0_iff ⟨i.1, by omega⟩).mp hn0i).symm
                · simp [hasBit] at h0b
              · split_ifs at h7b with hn7i
                · rw [hasBit_two_pow, decide_eq_true_eq] at h7b
                  have hj7 : j = 7 := Fin.ext h7b.symm; subst hj7
                  right; rw [hvp i hi7le, hvp 7 (by omega)]; exact ((hnk_iff ⟨i.1, by omega⟩).mp hn7i).symm
                · simp [hasBit] at h7b
              · split_ifs at h8b with hn8i
                · rw [hasBit_two_pow, decide_eq_true_eq] at h8b
                  have hj8 : j = 8 := Fin.ext (by omega); subst hj8
                  right; rw [hvp i hi7le, hv8]; exact ((hn8_iff ⟨i.1, by omega⟩).mp hn8i).symm
                · simp [hasBit] at h8b
              · split_ifs at h9b with hn9i
                · rw [hasBit_two_pow, decide_eq_true_eq] at h9b
                  have hj9 : j = 9 := Fin.ext (by omega); subst hj9
                  right; rw [hvp i hi7le, hv9]; exact ((hn9_iff ⟨i.1, by omega⟩).mp hn9i).symm
                · simp [hasBit] at h9b
  · -- `k = 6`, `|W| = 3`
    right
    have hnoOre := max_path_no_ore_nc10y hYconn (by omega) P hmax (Or.inl (by omega))
    obtain ⟨hm0_lt, hm6_lt, hn0_iff, hnk_iff, _, _, hdeg0, hdeg6, hnoOre_b⟩ :=
      end_masks_nc10y (by omega) P hnoOre hno0 hnok
    let m0 := maskOf (6 - 2) (fun j => if hj : j + 2 < 6 + 1 then decide (H.Adj (P.f 0) (P.f ⟨j + 2, hj⟩)) else false)
    let m6 := maskOf (6 - 2) (fun j => if hj : j + 1 < 6 + 1 then decide (H.Adj (P.f (Fin.last 6)) (P.f ⟨j + 1, hj⟩)) else false)
    let WFin : Finset (Y : Set V) := Finset.univ.filter (fun w => w ∉ Set.range P.f)
    have hWcard : WFin.card = 3 := by
      have himg : (Finset.univ.image P.f).card = 7 := by
        rw [Finset.card_image_of_injective _ P.inj, Finset.card_univ, Fintype.card_fin]
      have hpart := (Finset.univ : Finset (Y : Set V)).card_filter_add_card_filter_not (fun w => w ∈ Set.range P.f)
      have heq : Finset.univ.filter (fun w => w ∈ Set.range P.f) = Finset.univ.image P.f := by ext x; simp
      have hW_eq : Finset.univ.filter (fun w : (Y : Set V) => ¬ w ∈ Set.range P.f) = WFin := rfl
      rw [heq, himg, hW_eq, Finset.card_univ, hcardY] at hpart; omega
    obtain ⟨w7, w8, w9, hw78, hw79, hw89, hW789⟩ := Finset.card_eq_three.mp hWcard
    have hw7m : w7 ∈ WFin := by rw [hW789]; exact Finset.mem_insert_self _ _
    have hw8m : w8 ∈ WFin := by rw [hW789]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hw9m : w9 ∈ WFin := by rw [hW789]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hw7 : w7 ∉ Set.range P.f := (Finset.mem_filter.mp hw7m).2
    have hw8 : w8 ∉ Set.range P.f := (Finset.mem_filter.mp hw8m).2
    have hw9 : w9 ∉ Set.range P.f := (Finset.mem_filter.mp hw9m).2
    obtain ⟨hm7_lt, hn7_iff, hn7_ind, hdeg7_p⟩ := w_mask_info_nc10y (by omega) P hmax w7 hw7
    obtain ⟨hm8_lt, hn8_iff, hn8_ind, hdeg8_p⟩ := w_mask_info_nc10y (by omega) P hmax w8 hw8
    obtain ⟨hm9_lt, hn9_iff, hn9_ind, hdeg9_p⟩ := w_mask_info_nc10y (by omega) P hmax w9 hw9
    let mw7 := maskOf (6 - 1) (fun j => if hj : j + 1 < 6 + 1 then decide (H.Adj w7 (P.f ⟨j + 1, hj⟩)) else false)
    let mw8 := maskOf (6 - 1) (fun j => if hj : j + 1 < 6 + 1 then decide (H.Adj w8 (P.f ⟨j + 1, hj⟩)) else false)
    let mw9 := maskOf (6 - 1) (fun j => if hj : j + 1 < 6 + 1 then decide (H.Adj w9 (P.f ⟨j + 1, hj⟩)) else false)
    let n7 := mw7 <<< 1
    let n8 := mw8 <<< 1
    let n9 := mw9 <<< 1
    have hn7_lt : n7 < 2 ^ 6 := by
      dsimp only [n7]; rw [Nat.shiftLeft_eq]; exact Nat.mul_lt_mul_of_pos_right hm7_lt (by omega)
    have hn8_lt : n8 < 2 ^ 6 := by
      dsimp only [n8]; rw [Nat.shiftLeft_eq]; exact Nat.mul_lt_mul_of_pos_right hm8_lt (by omega)
    have hn9_lt : n9 < 2 ^ 6 := by
      dsimp only [n9]; rw [Nat.shiftLeft_eq]; exact Nat.mul_lt_mul_of_pos_right hm9_lt (by omega)
    have hdeg_split : ∀ (w : (Y : Set V)) (a b : (Y : Set V)),
        w ≠ a → w ≠ b → a ≠ b → WFin = {w, a, b} →
        H.degree w = (Finset.univ.filter (fun j : Fin 7 => H.Adj w (P.f j))).card +
          (if H.Adj w a then 1 else 0) + (if H.Adj w b then 1 else 0) := by
      intro w a b hwa hwb hab hWeq
      rw [← H.card_neighborFinset_eq_degree]
      have hdisj_nf : Disjoint (Finset.univ.filter (fun u : (Y : Set V) => u ∈ Set.range P.f ∧ H.Adj w u))
          (Finset.univ.filter (fun u : (Y : Set V) => u ∉ Set.range P.f ∧ H.Adj w u)) := by
        rw [Finset.disjoint_left]; intro u hu1 hu2
        exact (Finset.mem_filter.mp hu2).2.1 (Finset.mem_filter.mp hu1).2.1
      have hunion_nf : H.neighborFinset w =
          Finset.univ.filter (fun u : (Y : Set V) => u ∈ Set.range P.f ∧ H.Adj w u) ∪
          Finset.univ.filter (fun u : (Y : Set V) => u ∉ Set.range P.f ∧ H.Adj w u) := by
        ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, H.mem_neighborFinset]
        by_cases hu : u ∈ Set.range P.f <;> simp [hu]
      rw [hunion_nf, Finset.card_union_of_disjoint hdisj_nf]
      have h1 : (Finset.univ.filter (fun u : (Y : Set V) => u ∈ Set.range P.f ∧ H.Adj w u)).card =
          (Finset.univ.filter (fun j : Fin 7 => H.Adj w (P.f j))).card := by
        refine Finset.card_bij (fun u hu => Classical.choose (Finset.mem_filter.mp hu).2.1) ?_ ?_ ?_
        · intro u hu
          have hspec := Classical.choose_spec (Finset.mem_filter.mp hu).2.1
          have hadj : H.Adj w (P.f (Classical.choose (Finset.mem_filter.mp hu).2.1)) := by
            rw [hspec]; exact (Finset.mem_filter.mp hu).2.2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
        · intro u1 hu1 u2 hu2 heq
          have h1s := Classical.choose_spec (Finset.mem_filter.mp hu1).2.1
          have h2s := Classical.choose_spec (Finset.mem_filter.mp hu2).2.1
          rw [← h1s, ← h2s, heq]
        · intro j hj
          exact ⟨P.f j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, rfl⟩, (Finset.mem_filter.mp hj).2⟩,
            P.inj (Classical.choose_spec (show P.f j ∈ Set.range P.f from ⟨j, rfl⟩))⟩
      have haW : a ∈ WFin := by rw [hWeq]; simp
      have hbW : b ∈ WFin := by rw [hWeq]; simp
      have ha_not : a ∉ Set.range P.f := (Finset.mem_filter.mp haW).2
      have hb_not : b ∉ Set.range P.f := (Finset.mem_filter.mp hbW).2
      have h2 : (Finset.univ.filter (fun u : (Y : Set V) => u ∉ Set.range P.f ∧ H.Adj w u)).card =
          (if H.Adj w a then 1 else 0) + (if H.Adj w b then 1 else 0) := by
        have hsub : Finset.univ.filter (fun u : (Y : Set V) => u ∉ Set.range P.f ∧ H.Adj w u) =
            (if H.Adj w a then {a} else ∅) ∪ (if H.Adj w b then {b} else ∅) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · rintro ⟨huP, hadj⟩
            have huW : u ∈ WFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huP⟩
            rw [hWeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at huW
            rcases huW with rfl | rfl | rfl
            · exact absurd hadj (H.loopless.irrefl _)
            · left; rw [if_pos hadj]; simp
            · right; rw [if_pos hadj]; simp
          · intro h
            rcases h with h | h <;> split_ifs at h with ha'
            · rw [Finset.mem_singleton.mp h]; exact ⟨ha_not, ha'⟩
            · exact absurd h (Finset.notMem_empty _)
            · rw [Finset.mem_singleton.mp h]; exact ⟨hb_not, ha'⟩
            · exact absurd h (Finset.notMem_empty _)
        rw [hsub, Finset.card_union_of_disjoint (by
          by_cases ha1 : H.Adj w a <;> by_cases ha2 : H.Adj w b <;> simp [ha1, ha2]
          exact hab)]
        by_cases ha1 : H.Adj w a <;> by_cases ha2 : H.Adj w b <;> simp [ha1, ha2]
      rw [h1, h2, Nat.add_assoc]
    have hd7 : H.degree w7 = (List.range 6).countP (hasBit n7) + (if H.Adj w7 w8 then 1 else 0) + (if H.Adj w7 w9 then 1 else 0) := by
      have hs := hdeg_split w7 w8 w9 hw78 hw79 hw89 hW789
      rw [hdeg7_p, hs]
    have hd8 : H.degree w8 = (List.range 6).countP (hasBit n8) + (if H.Adj w7 w8 then 1 else 0) + (if H.Adj w8 w9 then 1 else 0) := by
      have hWeq : WFin = {w8, w7, w9} := by rw [hW789]; ext x; simp [or_left_comm, or_comm]
      have hs := hdeg_split w8 w7 w9 hw78.symm hw89 hw79 hWeq
      rw [hdeg8_p, hs]; congr 1; congr 1; by_cases h : H.Adj w7 w8 <;> simp [h, H.adj_comm]
    have hd9 : H.degree w9 = (List.range 6).countP (hasBit n9) + (if H.Adj w7 w9 then 1 else 0) + (if H.Adj w8 w9 then 1 else 0) := by
      have hWeq : WFin = {w9, w7, w8} := by rw [hW789]; ext x; simp [or_left_comm, or_comm]
      have hs := hdeg_split w9 w7 w8 hw79.symm hw89.symm hw78 hWeq
      rw [hdeg9_p, hs]; congr 1; congr 1; by_cases h : H.Adj w7 w9 <;> simp [h, H.adj_comm]; by_cases h : H.Adj w8 w9 <;> simp [h, H.adj_comm]
    have hnoP2 : ∀ {wa wb : (Y : Set V)} {na nb : Nat}, wa ≠ wb → wa ∉ Set.range P.f → wb ∉ Set.range P.f →
        H.Adj wa wb →
        (∀ j : Fin 7, hasBit na j.1 = true ↔ H.Adj wa (P.f j)) →
        (∀ j : Fin 7, hasBit nb j.1 = true ↔ H.Adj wb (P.f j)) →
        noPairW na nb 2 = true := by
      intro wa wb na nb hwab hwa hwb heab hna hnb
      dsimp only [noPairW]; rw [Bool.not_eq_true', Bool.eq_false_iff]; intro ha; rw [List.any_eq_true] at ha
      rcases ha with ⟨i, hi, hcond1⟩; rw [List.mem_range] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond1
      rcases hcond1 with ⟨⟨hi1, hai⟩, hj⟩; rw [List.any_eq_true] at hj
      obtain ⟨j, hjr, hcond⟩ := hj; rw [List.mem_range] at hjr
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨hj1, hbj⟩, hne⟩, hle | hge⟩
      · exact noPair2_nc10y P hmax hwab hwa hwb heab (i := i) (j := j) (by omega) (by omega) (by omega)
          ((hna ⟨i, by omega⟩).mp hai) ((hnb ⟨j, by omega⟩).mp hbj)
      · exact noPair2_nc10y P hmax hwab.symm hwb hwa heab.symm (i := j) (j := i) (by omega) (by omega) (by omega)
          ((hnb ⟨j, by omega⟩).mp hbj) ((hna ⟨i, by omega⟩).mp hai)
    have hnoW3 : ∀ {wa wb wc : (Y : Set V)} {na nc : Nat},
        wa ≠ wb → wb ≠ wc → wa ≠ wc →
        wa ∉ Set.range P.f → wb ∉ Set.range P.f → wc ∉ Set.range P.f →
        H.Adj wa wb → H.Adj wb wc →
        (∀ j : Fin 7, hasBit na j.1 = true ↔ H.Adj wa (P.f j)) →
        (∀ j : Fin 7, hasBit nc j.1 = true ↔ H.Adj wc (P.f j)) →
        noPairW na nc 3 = true := by
      intro wa wb wc na nc hwab hwbc hwac hwa hwb hwc heab hebc hna hnc
      dsimp only [noPairW]; rw [Bool.not_eq_true', Bool.eq_false_iff]; intro ha; rw [List.any_eq_true] at ha
      rcases ha with ⟨i, hi, hcond1⟩; rw [List.mem_range] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond1
      rcases hcond1 with ⟨⟨hi1, hai⟩, hj⟩; rw [List.any_eq_true] at hj
      obtain ⟨j, hjr, hcond⟩ := hj; rw [List.mem_range] at hjr
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨hj1, hcj⟩, hne⟩, hle | hge⟩
      · exact noW3_nc10y P hmax hwab hwbc hwac hwa hwb hwc heab hebc (i := i) (j := j) (by omega) (by omega) (by omega)
          ((hna ⟨i, by omega⟩).mp hai) ((hnc ⟨j, by omega⟩).mp hcj)
      · exact noW3_nc10y P hmax hwbc.symm hwab.symm hwac.symm hwc hwb hwa hebc.symm heab.symm (i := j) (j := i) (by omega) (by omega) (by omega)
          ((hnc ⟨j, by omega⟩).mp hcj) ((hna ⟨i, by omega⟩).mp hai)
    by_cases h78 : H.Adj w7 w8 <;> by_cases h89 : H.Adj w8 w9 <;> by_cases h79 : H.Adj w7 w9
    · -- (T, T, T): triangle `dec_t106_3`
      have h7c : 1 ≤ (List.range 6).countP (hasBit n7) := by
        have := hHdeg3 w7; rw [hd7, if_pos h78, if_pos h79] at this; omega
      have h8c : 1 ≤ (List.range 6).countP (hasBit n8) := by
        have := hHdeg3 w8; rw [hd8, if_pos h78, if_pos h89] at this; omega
      have h9c : 1 ≤ (List.range 6).countP (hasBit n9) := by
        have := hHdeg3 w9; rw [hd9, if_pos h79, if_pos h89] at this; omega
      have hn7_mem := indep5_ge1_mem hm7_lt h7c hn7_ind
      have hn8_mem := indep5_ge1_mem hm8_lt h8c hn8_ind
      have hn9_mem := indep5_ge1_mem hm9_lt h9c hn9_ind
      have hnp78 : noPairW n7 n8 3 = true := hnoW3 hw79 hw89.symm hw78 hw7 hw9 hw8 h79 h89.symm hn7_iff hn8_iff
      have hnp89 : noPairW n8 n9 3 = true := hnoW3 hw78.symm hw79 hw89 hw8 hw7 hw9 h78.symm h79 hn8_iff hn9_iff
      have hnp79 : noPairW n7 n9 3 = true := hnoW3 hw78 hw89 hw79 hw7 hw8 hw9 h78 h89 hn7_iff hn9_iff
      have hdec := (List.all_eq_true.mp ((List.all_eq_true.mp ((List.all_eq_true.mp dec_t106_3) n7 hn7_mem)) n8 hn8_mem)) n9 hn9_mem
      have hif : ((List.range 6).countP (hasBit n7) + 2 < 3 || (List.range 6).countP (hasBit n8) + 2 < 3 ||
          (List.range 6).countP (hasBit n9) + 2 < 3 || !noPairW n7 n8 3 || !noPairW n8 n9 3 || !noPairW n7 n9 3) = false := by
        have h1 : ¬ ((List.range 6).countP (hasBit n7) + 2 < 3) := by omega
        have h2 : ¬ ((List.range 6).countP (hasBit n8) + 2 < 3) := by omega
        have h3 : ¬ ((List.range 6).countP (hasBit n9) + 2 < 3) := by omega
        simp [hnp78, hnp89, hnp79, decide_eq_false h1, decide_eq_false h2, decide_eq_false h3]
      rw [if_neg (by rw [hif]; decide)] at hdec
      exact k6_exec_10 G Y hY10 A hHdeg3 hHdeg4 P hmax hno0 hnok m0 m6 hm0_lt hm6_lt
        hn0_iff hnk_iff hdeg0 hdeg6 hnoOre_b w7 w8 w9 hw78 hw89 hw79 hw7 hw8 hw9 n7 n8 n9 hn7_lt hn8_lt hn9_lt
        hn7_iff hn8_iff hn9_iff true true true ⟨fun _ => h78, fun _ => rfl⟩ ⟨fun _ => h89, fun _ => rfl⟩ ⟨fun _ => h79, fun _ => rfl⟩
        (allMask_true (allMask_true hdec hm0_lt) hm6_lt)
    · -- (T, T, F): `w7 ~ w8 ~ w9`, `dec_t106_2`
      have h7c : 2 ≤ (List.range 6).countP (hasBit n7) := by
        have := hHdeg3 w7; rw [hd7, if_pos h78, if_neg h79] at this; omega
      have h8c : 1 ≤ (List.range 6).countP (hasBit n8) := by
        have := hHdeg3 w8; rw [hd8, if_pos h78, if_pos h89] at this; omega
      have h9c : 2 ≤ (List.range 6).countP (hasBit n9) := by
        have := hHdeg3 w9; rw [hd9, if_neg h79, if_pos h89] at this; omega
      have hn7_mem := indep5_ge1_mem hm7_lt (Nat.le_trans (by omega) h7c) hn7_ind
      have hn8_mem := indep5_ge1_mem hm8_lt h8c hn8_ind
      have hn9_mem := indep5_ge1_mem hm9_lt (Nat.le_trans (by omega) h9c) hn9_ind
      have hnp78 : noPairW n7 n8 2 = true := hnoP2 hw78 hw7 hw8 h78 hn7_iff hn8_iff
      have hnp89 : noPairW n8 n9 2 = true := hnoP2 hw89 hw8 hw9 h89 hn8_iff hn9_iff
      have hnp79 : noPairW n7 n9 3 = true := hnoW3 hw78 hw89 hw79 hw7 hw8 hw9 h78 h89 hn7_iff hn9_iff
      have hdec := (List.all_eq_true.mp ((List.all_eq_true.mp ((List.all_eq_true.mp dec_t106_2) n7 hn7_mem)) n8 hn8_mem)) n9 hn9_mem
      have hif : ((List.range 6).countP (hasBit n7) + 1 < 3 || (List.range 6).countP (hasBit n8) + 2 < 3 ||
          (List.range 6).countP (hasBit n9) + 1 < 3 || !noPairW n7 n8 2 || !noPairW n8 n9 2 || !noPairW n7 n9 3) = false := by
        have h1 : ¬ ((List.range 6).countP (hasBit n7) + 1 < 3) := by omega
        have h2 : ¬ ((List.range 6).countP (hasBit n8) + 2 < 3) := by omega
        have h3 : ¬ ((List.range 6).countP (hasBit n9) + 1 < 3) := by omega
        simp [hnp78, hnp89, hnp79, decide_eq_false h1, decide_eq_false h2, decide_eq_false h3]
      rw [if_neg (by rw [hif]; decide)] at hdec
      exact k6_exec_10 G Y hY10 A hHdeg3 hHdeg4 P hmax hno0 hnok m0 m6 hm0_lt hm6_lt
        hn0_iff hnk_iff hdeg0 hdeg6 hnoOre_b w7 w8 w9 hw78 hw89 hw79 hw7 hw8 hw9 n7 n8 n9 hn7_lt hn8_lt hn9_lt
        hn7_iff hn8_iff hn9_iff true true false ⟨fun _ => h78, fun _ => rfl⟩ ⟨fun _ => h89, fun _ => rfl⟩ ⟨fun hc => (by cases hc), fun hp => absurd hp h79⟩
        (allMask_true (allMask_true hdec hm0_lt) hm6_lt)
    · -- (T, F, T): `w8 ~ w7 ~ w9`, `dec_t106_2`
      have h8c : 2 ≤ (List.range 6).countP (hasBit n8) := by
        have := hHdeg3 w8; rw [hd8, if_pos h78, if_neg h89] at this; omega
      have h7c : 1 ≤ (List.range 6).countP (hasBit n7) := by
        have := hHdeg3 w7; rw [hd7, if_pos h78, if_pos h79] at this; omega
      have h9c : 2 ≤ (List.range 6).countP (hasBit n9) := by
        have := hHdeg3 w9; rw [hd9, if_pos h79, if_neg h89] at this; omega
      have hn8_mem := indep5_ge1_mem hm8_lt (Nat.le_trans (by omega) h8c) hn8_ind
      have hn7_mem := indep5_ge1_mem hm7_lt h7c hn7_ind
      have hn9_mem := indep5_ge1_mem hm9_lt (Nat.le_trans (by omega) h9c) hn9_ind
      have hnp87 : noPairW n8 n7 2 = true := hnoP2 hw78.symm hw8 hw7 h78.symm hn8_iff hn7_iff
      have hnp79 : noPairW n7 n9 2 = true := hnoP2 hw79 hw7 hw9 h79 hn7_iff hn9_iff
      have hnp89 : noPairW n8 n9 3 = true := hnoW3 hw78.symm hw79 hw89 hw8 hw7 hw9 h78.symm h79 hn8_iff hn9_iff
      have hdec := (List.all_eq_true.mp ((List.all_eq_true.mp ((List.all_eq_true.mp dec_t106_2) n8 hn8_mem)) n7 hn7_mem)) n9 hn9_mem
      have hif : ((List.range 6).countP (hasBit n8) + 1 < 3 || (List.range 6).countP (hasBit n7) + 2 < 3 ||
          (List.range 6).countP (hasBit n9) + 1 < 3 || !noPairW n8 n7 2 || !noPairW n7 n9 2 || !noPairW n8 n9 3) = false := by
        have h1 : ¬ ((List.range 6).countP (hasBit n8) + 1 < 3) := by omega
        have h2 : ¬ ((List.range 6).countP (hasBit n7) + 2 < 3) := by omega
        have h3 : ¬ ((List.range 6).countP (hasBit n9) + 1 < 3) := by omega
        simp [hnp87, hnp79, hnp89, decide_eq_false h1, decide_eq_false h2, decide_eq_false h3]
      rw [if_neg (by rw [hif]; decide)] at hdec
      exact k6_exec_10 G Y hY10 A hHdeg3 hHdeg4 P hmax hno0 hnok m0 m6 hm0_lt hm6_lt
        hn0_iff hnk_iff hdeg0 hdeg6 hnoOre_b w8 w7 w9 hw78.symm hw79 hw89 hw8 hw7 hw9 n8 n7 n9 hn8_lt hn7_lt hn9_lt
        hn8_iff hn7_iff hn9_iff true true false ⟨fun _ => h78.symm, fun _ => rfl⟩ ⟨fun _ => h79, fun _ => rfl⟩ ⟨fun hc => (by cases hc), fun hp => absurd hp h89⟩
        (allMask_true (allMask_true hdec hm0_lt) hm6_lt)
    · -- (T, F, F): `w7 ~ w8`, `w9` isolated, `dec_t106_1`
      have h7c : 2 ≤ (List.range 6).countP (hasBit n7) := by
        have := hHdeg3 w7; rw [hd7, if_pos h78, if_neg h79] at this; omega
      have h8c : 2 ≤ (List.range 6).countP (hasBit n8) := by
        have := hHdeg3 w8; rw [hd8, if_pos h78, if_neg h89] at this; omega
      have h9c : 3 ≤ (List.range 6).countP (hasBit n9) := by
        have := hHdeg3 w9; rw [hd9, if_neg h79, if_neg h89] at this; omega
      have hn7_mem := indep5_ge2_mem hm7_lt h7c hn7_ind
      have hn8_mem := indep5_ge2_mem hm8_lt h8c hn8_ind
      have hn9_eq : n9 = 42 := indep5_ge3_eq hm9_lt h9c hn9_ind
      have hdec := (List.all_eq_true.mp ((List.all_eq_true.mp dec_t106_1) n7 hn7_mem)) n8 hn8_mem
      exact k6_exec_10 G Y hY10 A hHdeg3 hHdeg4 P hmax hno0 hnok m0 m6 hm0_lt hm6_lt
        hn0_iff hnk_iff hdeg0 hdeg6 hnoOre_b w7 w8 w9 hw78 hw89 hw79 hw7 hw8 hw9 n7 n8 42 hn7_lt hn8_lt (by decide)
        hn7_iff hn8_iff (fun j => by rw [← hn9_eq]; exact hn9_iff j)
        true false false ⟨fun _ => h78, fun _ => rfl⟩ ⟨fun hc => (by cases hc), fun hp => absurd hp h89⟩ ⟨fun hc => (by cases hc), fun hp => absurd hp h79⟩
        (allMask_true (allMask_true hdec hm0_lt) hm6_lt)
    · -- (F, T, T): `w7 ~ w9 ~ w8`, `dec_t106_2`
      have h7c : 2 ≤ (List.range 6).countP (hasBit n7) := by
        have := hHdeg3 w7; rw [hd7, if_neg h78, if_pos h79] at this; omega
      have h9c : 1 ≤ (List.range 6).countP (hasBit n9) := by
        have := hHdeg3 w9; rw [hd9, if_pos h79, if_pos h89] at this; omega
      have h8c : 2 ≤ (List.range 6).countP (hasBit n8) := by
        have := hHdeg3 w8; rw [hd8, if_neg h78, if_pos h89] at this; omega
      have hn7_mem := indep5_ge1_mem hm7_lt (Nat.le_trans (by omega) h7c) hn7_ind
      have hn9_mem := indep5_ge1_mem hm9_lt h9c hn9_ind
      have hn8_mem := indep5_ge1_mem hm8_lt (Nat.le_trans (by omega) h8c) hn8_ind
      have hnp79 : noPairW n7 n9 2 = true := hnoP2 hw79 hw7 hw9 h79 hn7_iff hn9_iff
      have hnp98 : noPairW n9 n8 2 = true := hnoP2 hw89.symm hw9 hw8 h89.symm hn9_iff hn8_iff
      have hnp78 : noPairW n7 n8 3 = true := hnoW3 hw79 hw89.symm hw78 hw7 hw9 hw8 h79 h89.symm hn7_iff hn8_iff
      have hdec := (List.all_eq_true.mp ((List.all_eq_true.mp ((List.all_eq_true.mp dec_t106_2) n7 hn7_mem)) n9 hn9_mem)) n8 hn8_mem
      have hif : ((List.range 6).countP (hasBit n7) + 1 < 3 || (List.range 6).countP (hasBit n9) + 2 < 3 ||
          (List.range 6).countP (hasBit n8) + 1 < 3 || !noPairW n7 n9 2 || !noPairW n9 n8 2 || !noPairW n7 n8 3) = false := by
        have h1 : ¬ ((List.range 6).countP (hasBit n7) + 1 < 3) := by omega
        have h2 : ¬ ((List.range 6).countP (hasBit n9) + 2 < 3) := by omega
        have h3 : ¬ ((List.range 6).countP (hasBit n8) + 1 < 3) := by omega
        simp [hnp79, hnp98, hnp78, decide_eq_false h1, decide_eq_false h2, decide_eq_false h3]
      rw [if_neg (by rw [hif]; decide)] at hdec
      exact k6_exec_10 G Y hY10 A hHdeg3 hHdeg4 P hmax hno0 hnok m0 m6 hm0_lt hm6_lt
        hn0_iff hnk_iff hdeg0 hdeg6 hnoOre_b w7 w9 w8 hw79 hw89.symm hw78 hw7 hw9 hw8 n7 n9 n8 hn7_lt hn9_lt hn8_lt
        hn7_iff hn9_iff hn8_iff true true false ⟨fun _ => h79, fun _ => rfl⟩ ⟨fun _ => h89.symm, fun _ => rfl⟩ ⟨fun hc => (by cases hc), fun hp => absurd hp h78⟩
        (allMask_true (allMask_true hdec hm0_lt) hm6_lt)
    · -- (F, T, F): `w8 ~ w9`, `w7` isolated, `dec_t106_1`
      have h8c : 2 ≤ (List.range 6).countP (hasBit n8) := by
        have := hHdeg3 w8; rw [hd8, if_neg h78, if_pos h89] at this; omega
      have h9c : 2 ≤ (List.range 6).countP (hasBit n9) := by
        have := hHdeg3 w9; rw [hd9, if_neg h79, if_pos h89] at this; omega
      have h7c : 3 ≤ (List.range 6).countP (hasBit n7) := by
        have := hHdeg3 w7; rw [hd7, if_neg h78, if_neg h79] at this; omega
      have hn8_mem := indep5_ge2_mem hm8_lt h8c hn8_ind
      have hn9_mem := indep5_ge2_mem hm9_lt h9c hn9_ind
      have hn7_eq : n7 = 42 := indep5_ge3_eq hm7_lt h7c hn7_ind
      have hdec := (List.all_eq_true.mp ((List.all_eq_true.mp dec_t106_1) n8 hn8_mem)) n9 hn9_mem
      exact k6_exec_10 G Y hY10 A hHdeg3 hHdeg4 P hmax hno0 hnok m0 m6 hm0_lt hm6_lt
        hn0_iff hnk_iff hdeg0 hdeg6 hnoOre_b w8 w9 w7 hw89 hw79.symm hw78.symm hw8 hw9 hw7 n8 n9 42 hn8_lt hn9_lt (by decide)
        hn8_iff hn9_iff (fun j => by rw [← hn7_eq]; exact hn7_iff j)
        true false false ⟨fun _ => h89, fun _ => rfl⟩ ⟨fun hc => (by cases hc), fun hp => absurd hp.symm h79⟩ ⟨fun hc => (by cases hc), fun hp => absurd hp.symm h78⟩
        (allMask_true (allMask_true hdec hm0_lt) hm6_lt)
    · -- (F, F, T): `w7 ~ w9`, `w8` isolated, `dec_t106_1`
      have h7c : 2 ≤ (List.range 6).countP (hasBit n7) := by
        have := hHdeg3 w7; rw [hd7, if_neg h78, if_pos h79] at this; omega
      have h9c : 2 ≤ (List.range 6).countP (hasBit n9) := by
        have := hHdeg3 w9; rw [hd9, if_pos h79, if_neg h89] at this; omega
      have h8c : 3 ≤ (List.range 6).countP (hasBit n8) := by
        have := hHdeg3 w8; rw [hd8, if_neg h78, if_neg h89] at this; omega
      have hn7_mem := indep5_ge2_mem hm7_lt h7c hn7_ind
      have hn9_mem := indep5_ge2_mem hm9_lt h9c hn9_ind
      have hn8_eq : n8 = 42 := indep5_ge3_eq hm8_lt h8c hn8_ind
      have hdec := (List.all_eq_true.mp ((List.all_eq_true.mp dec_t106_1) n7 hn7_mem)) n9 hn9_mem
      exact k6_exec_10 G Y hY10 A hHdeg3 hHdeg4 P hmax hno0 hnok m0 m6 hm0_lt hm6_lt
        hn0_iff hnk_iff hdeg0 hdeg6 hnoOre_b w7 w9 w8 hw79 hw89.symm hw78 hw7 hw9 hw8 n7 n9 42 hn7_lt hn9_lt (by decide)
        hn7_iff hn9_iff (fun j => by rw [← hn8_eq]; exact hn8_iff j)
        true false false ⟨fun _ => h79, fun _ => rfl⟩ ⟨fun hc => (by cases hc), fun hp => absurd hp.symm h89⟩ ⟨fun hc => (by cases hc), fun hp => absurd hp h78⟩
        (allMask_true (allMask_true hdec hm0_lt) hm6_lt)
    · -- (F, F, F): no edges among W, `dec_t106_0`
      have h7c : 3 ≤ (List.range 6).countP (hasBit n7) := by
        have := hHdeg3 w7; rw [hd7, if_neg h78, if_neg h79] at this; omega
      have h8c : 3 ≤ (List.range 6).countP (hasBit n8) := by
        have := hHdeg3 w8; rw [hd8, if_neg h78, if_neg h89] at this; omega
      have h9c : 3 ≤ (List.range 6).countP (hasBit n9) := by
        have := hHdeg3 w9; rw [hd9, if_neg h79, if_neg h89] at this; omega
      have hn7_eq : n7 = 42 := indep5_ge3_eq hm7_lt h7c hn7_ind
      have hn8_eq : n8 = 42 := indep5_ge3_eq hm8_lt h8c hn8_ind
      have hn9_eq : n9 = 42 := indep5_ge3_eq hm9_lt h9c hn9_ind
      exact k6_exec_10 G Y hY10 A hHdeg3 hHdeg4 P hmax hno0 hnok m0 m6 hm0_lt hm6_lt
        hn0_iff hnk_iff hdeg0 hdeg6 hnoOre_b w7 w8 w9 hw78 hw89 hw79 hw7 hw8 hw9 42 42 42 (by decide) (by decide) (by decide)
        (fun j => by rw [← hn7_eq]; exact hn7_iff j)
        (fun j => by rw [← hn8_eq]; exact hn8_iff j)
        (fun j => by rw [← hn9_eq]; exact hn9_iff j)
        false false false ⟨fun hc => (by cases hc), fun hp => absurd hp h78⟩ ⟨fun hc => (by cases hc), fun hp => absurd hp h89⟩ ⟨fun hc => (by cases hc), fun hp => absurd hp h79⟩
        (allMask_true (allMask_true dec_t106_0 hm0_lt) hm6_lt)

#print axioms WOWII190.nc10_Y9_hamPath_or_cds3
#print axioms WOWII190.nc10_Y10_hamPath_or_cds4

end WOWII190
