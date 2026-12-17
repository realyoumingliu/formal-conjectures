import WOWII190.R40_S3_MissZ_T1b

namespace WOWII190.S3MissZT1

open SimpleGraph Finset Classical

lemma hasBit_or (a b i : Nat) : hasBit (a ||| b) i = (hasBit a i || hasBit b i) := by
  rw [hasBit_eq_testBit, hasBit_eq_testBit, hasBit_eq_testBit, Nat.testBit_or]

lemma hasBit_shift_one (k i : Nat) : hasBit (1 <<< k) i = decide (i = k) := by
  rw [hasBit_eq_testBit, one_shiftLeft_eq_two_pow, Nat.testBit_two_pow]
  simp [eq_comm]

lemma hasBit_ite0 (b : Bool) (x i : Nat) :
    hasBit (if b then x else 0) i = (b && hasBit x i) := by
  cases b <;> simp [hasBit]

lemma decide_eq_swap (a b : Nat) : decide (a = b) = decide (b = a) := by
  by_cases h : a = b
  · subst h; rfl
  · have h' : ¬ b = a := fun hh => h hh.symm
    rw [decide_eq_false_iff_not.mpr h, decide_eq_false_iff_not.mpr h']

lemma hasBit_edgeM (x y i : Nat) :
    hasBit (edgeM x y) i = (decide (i = 6 * x + y) || decide (i = 6 * y + x)) := by
  rw [hasBit_eq_testBit, edgeM, Nat.testBit_or, one_shiftLeft_eq_two_pow,
    one_shiftLeft_eq_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow]
  rw [decide_eq_swap (6 * x + y) i, decide_eq_swap (6 * y + x) i]

def adj5 (xm cm u v : Nat) : Bool :=
  (u = 0 && v = 1) || (u = 1 && v = 0) ||
  (u = 1 && v = 2) || (u = 2 && v = 1) ||
  (u = 2 && v = 3) || (u = 3 && v = 2) ||
  (u = 3 && v = 4) || (u = 4 && v = 3) ||
  (u = 5 && v < 5 && hasBit xm v) ||
  (v = 5 && u < 5 && hasBit xm u) ||
  ((u = 0 && v = 2) || (u = 2 && v = 0)) && hasBit cm 0 ||
  ((u = 0 && v = 3) || (u = 3 && v = 0)) && hasBit cm 1 ||
  ((u = 0 && v = 4) || (u = 4 && v = 0)) && hasBit cm 2 ||
  ((u = 1 && v = 3) || (u = 3 && v = 1)) && hasBit cm 3 ||
  ((u = 1 && v = 4) || (u = 4 && v = 1)) && hasBit cm 4 ||
  ((u = 2 && v = 4) || (u = 4 && v = 2)) && hasBit cm 5

lemma hasBit_mk5_spec (xm cm u v : Nat) (hxm : xm < 32) (hcm : cm < 64)
    (hu : u < 6) (hv : v < 6) :
    hasBit (nbK (mk5 xm cm) u) v = adj5 xm cm u v := by
  rw [hasBit_nbK_eq hv]
  interval_cases u <;> interval_cases v <;>
    simp [mk5, adj5, hasBit_or, hasBit_ite0, hasBit_edgeM]

def adj4 (em u v : Nat) : Bool :=
  (u = 0 && v = 1) || (u = 1 && v = 0) ||
  (u = 1 && v = 2) || (u = 2 && v = 1) ||
  (u = 2 && v = 3) || (u = 3 && v = 2) ||
  ((u = 0 && v = 2) || (u = 2 && v = 0)) && hasBit em 0 ||
  ((u = 0 && v = 3) || (u = 3 && v = 0)) && hasBit em 1 ||
  ((u = 0 && v = 4) || (u = 4 && v = 0)) && hasBit em 2 ||
  ((u = 0 && v = 5) || (u = 5 && v = 0)) && hasBit em 3 ||
  ((u = 1 && v = 3) || (u = 3 && v = 1)) && hasBit em 4 ||
  ((u = 1 && v = 4) || (u = 4 && v = 1)) && hasBit em 5 ||
  ((u = 1 && v = 5) || (u = 5 && v = 1)) && hasBit em 6 ||
  ((u = 2 && v = 4) || (u = 4 && v = 2)) && hasBit em 7 ||
  ((u = 2 && v = 5) || (u = 5 && v = 2)) && hasBit em 8 ||
  ((u = 3 && v = 4) || (u = 4 && v = 3)) && hasBit em 9 ||
  ((u = 3 && v = 5) || (u = 5 && v = 3)) && hasBit em 10 ||
  ((u = 4 && v = 5) || (u = 5 && v = 4)) && hasBit em 11

lemma hasBit_mk4_spec (em u v : Nat) (hem : em < 4096) (hu : u < 6) (hv : v < 6) :
    hasBit (nbK (mk4 em) u) v = adj4 em u v := by
  rw [hasBit_nbK_eq hv]
  interval_cases u <;> interval_cases v <;>
    simp [mk4, adj4, hasBit_or, hasBit_ite0, hasBit_edgeM]

def mkT (em : Nat) : Nat :=
  edgeM 0 1 ||| edgeM 1 2 ||| edgeM 2 3 ||| edgeM 3 4 ||| edgeM 4 5 |||
  (if hasBit em 0 then edgeM 0 2 else 0) |||
  (if hasBit em 1 then edgeM 0 3 else 0) |||
  (if hasBit em 2 then edgeM 0 4 else 0) |||
  (if hasBit em 3 then edgeM 0 5 else 0) |||
  (if hasBit em 4 then edgeM 5 1 else 0) |||
  (if hasBit em 5 then edgeM 5 2 else 0) |||
  (if hasBit em 6 then edgeM 5 3 else 0)

def adjT (em u v : Nat) : Bool :=
  (u = 0 && v = 1) || (u = 1 && v = 0) ||
  (u = 1 && v = 2) || (u = 2 && v = 1) ||
  (u = 2 && v = 3) || (u = 3 && v = 2) ||
  (u = 3 && v = 4) || (u = 4 && v = 3) ||
  (u = 4 && v = 5) || (u = 5 && v = 4) ||
  ((u = 0 && v = 2) || (u = 2 && v = 0)) && hasBit em 0 ||
  ((u = 0 && v = 3) || (u = 3 && v = 0)) && hasBit em 1 ||
  ((u = 0 && v = 4) || (u = 4 && v = 0)) && hasBit em 2 ||
  ((u = 0 && v = 5) || (u = 5 && v = 0)) && hasBit em 3 ||
  ((u = 5 && v = 1) || (u = 1 && v = 5)) && hasBit em 4 ||
  ((u = 5 && v = 2) || (u = 2 && v = 5)) && hasBit em 5 ||
  ((u = 5 && v = 3) || (u = 3 && v = 5)) && hasBit em 6

lemma hasBit_mkT_spec (em u v : Nat) (hem : em < 128) (hu : u < 6) (hv : v < 6) :
    hasBit (nbK (mkT em) u) v = adjT em u v := by
  rw [hasBit_nbK_eq hv]
  interval_cases u <;> interval_cases v <;>
    simp [mkT, adjT, hasBit_or, hasBit_ite0, hasBit_edgeM]


def edgeK (p u v : Nat) : Bool := hasBit (nbK p u) v

def pathOrderK (p : Nat) : List Nat -> Bool
  | [] => true
  | [_] => true
  | a :: b :: t => edgeK p a b && pathOrderK p (b :: t)

def pathStartOK (p s0 s1 s2 s3 s4 s5 ab : Nat) : List Nat -> Bool
  | [] => false
  | a :: t => (sAt s0 s1 s2 s3 s4 s5 a != 0) && pathOrderK p (a :: t)

def candidateListT : List (List Nat) :=
  [
    [4,3,2,0,1,5],
    [3,2,0,1,5,4],
    [2,0,1,5,4,3],
    [1,0,2,3,4,5],
    [4,3,0,5,1,2],
    [3,2,1,0,5,4],
    [2,1,0,3,4,5],
    [1,0,5,4,3,2],
    [4,3,0,2,1,5],
    [3,0,2,1,5,4],
    [4,0,5,1,2,3],
    [3,2,1,0,4,5],
    [2,1,0,5,4,3],
    [4,0,3,2,1,5],
    [3,0,4,5,1,2],
    [4,3,2,1,0,5],
    [4,3,0,1,2,5],
    [3,0,1,2,5,4],
    [1,0,3,2,5,4],
    [1,0,4,3,2,5],
    [4,0,1,5,2,3],
    [2,1,0,5,3,4],
    [4,0,1,2,3,5],
    [2,1,0,4,3,5],
    [1,0,4,5,3,2],
    [2,0,1,5,3,4]
  ]

def okStateT (p s0 s1 s2 s3 s4 s5 ab : Nat) : Bool :=
  candidateListT.any (fun o => pathStartOK p s0 s1 s2 s3 s4 s5 ab o)

def okDigitT (p s1 s2 s3 s4 : Nat) : Bool :=
  let s0 := 0
  let s5 := 0
  let ca := cntA s0 s1 s2 s3 s4 s5
  let cb := cntB s0 s1 s2 s3 s4 s5
  (if ca + 0 >= 2 && cb + 0 >= 2 then okStateT p s0 s1 s2 s3 s4 s5 0 else true) &&
  (if ca + 1 >= 2 && cb + 1 >= 2 then okStateT p s0 s1 s2 s3 s4 s5 1 else true)

lemma okAllT : (List.range 128).all (fun em =>
    if 3 <= degK (mkT em) 0 && 3 <= degK (mkT em) 5 then
      (List.range 4).all (fun s1 => (List.range 4).all (fun s2 =>
        (List.range 4).all (fun s3 => (List.range 4).all (fun s4 =>
          okDigitT (mkT em) s1 s2 s3 s4))))
    else true) = true := by decide

lemma okDigitT_spec {em s1 s2 s3 s4 : Nat} (hem : em < 128)
    (hd0 : 3 <= degK (mkT em) 0) (hd5 : 3 <= degK (mkT em) 5)
    (hs1 : s1 < 4) (hs2 : s2 < 4) (hs3 : s3 < 4) (hs4 : s4 < 4) :
    okDigitT (mkT em) s1 s2 s3 s4 = true := by
  have h1 := all_range_spec okAllT em hem
  have hcond : (3 <= degK (mkT em) 0 && 3 <= degK (mkT em) 5) = true := by
    simp [hd0, hd5]
  simp only [hcond, if_true] at h1
  have h2 := all_range_spec h1 s1 hs1
  have h3 := all_range_spec h2 s2 hs2
  have h4 := all_range_spec h3 s3 hs3
  exact all_range_spec h4 s4 hs4

end WOWII190.S3MissZT1
