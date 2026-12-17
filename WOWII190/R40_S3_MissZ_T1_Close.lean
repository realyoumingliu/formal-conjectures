import WOWII190.R40_S3_MissZ_T1p
import WOWII190.Theorem_S3_N7N8
import WOWII190.R40_S3_MissZ_T2b
import WOWII190.R40_S3_MissZ_K1
import WOWII190.R40_S3_MissZ_Close

namespace WOWII190.S3MissZT1

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma isTraceable_of_adj_order {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcardV : Fintype.card V = 9)
    (e : Fin 9 -> V) (he : Function.Injective e)
    (o : List Nat) (hlen : o.length = 9) (hnd : o.Nodup)
    (hlt : forall x, x ∈ o -> x < 9)
    (hadj : forall (i : Nat) (hi : i + 1 < o.length),
      G.Adj (e ⟨o.get (Fin.mk i (Nat.lt_of_succ_lt hi)), hlt _ (List.get_mem o _)⟩)
            (e ⟨o.get (Fin.mk (i+1) hi), hlt _ (List.get_mem o _)⟩)) :
    IsTraceable G := by
  let castLen : Fin 9 -> Fin o.length := fun i => ⟨i.1, by omega⟩
  let g : Fin 9 -> V := fun i =>
    e ⟨o.get (castLen i), hlt _ (List.get_mem o (castLen i))⟩
  have hginj : Function.Injective g := by
    intro i j hij
    have hget := List.nodup_iff_injective_getElem.mp hnd
    have heq_fin : (⟨o.get (castLen i), hlt _ (List.get_mem o (castLen i))⟩ : Fin 9) =
        ⟨o.get (castLen j), hlt _ (List.get_mem o (castLen j))⟩ := he hij
    have hval : o.get (castLen i) = o.get (castLen j) := congrArg Fin.val heq_fin
    have hi : castLen i = castLen j := hget (by simpa [castLen] using hval)
    exact Fin.ext (by simpa [castLen] using congrArg Fin.val hi)
  have hgadj : forall i : Fin 8, G.Adj (g i.castSucc) (g i.succ) := by
    intro i
    have hi_len : i.1 + 1 < o.length := by
      have : i.1 < 8 := i.isLt
      omega
    have hrec := hadj i.1 hi_len
    have hgc : g i.castSucc = e ⟨o.get (Fin.mk i.1 (Nat.lt_of_succ_lt hi_len)),
        hlt _ (List.get_mem o _)⟩ := by
      simp [g, castLen]
    have hgs : g i.succ = e ⟨o.get (Fin.mk (i.1 + 1) hi_len),
        hlt _ (List.get_mem o _)⟩ := by
      simp [g, castLen]
    simpa [hgc, hgs] using hrec
  let P : PathVec G 8 := ⟨g, hginj, hgadj⟩
  exact isTraceable_of_pathVec_card G P (by rw [hcardV])

lemma pathOrderK_adj_get (p : Nat) :
    forall (o : List Nat), pathOrderK p o = true ->
      forall (i : Nat) (hi : i + 1 < o.length),
        edgeK p (o.get (Fin.mk i (Nat.lt_of_succ_lt hi)))
          (o.get (Fin.mk (i+1) hi)) = true := by
  intro o
  induction o with
  | nil => intro h i hi; simp at hi
  | cons a t ih =>
      intro h i hi
      cases t with
      | nil => simp at hi
      | cons b u =>
          cases i with
          | zero =>
              simp only [pathOrderK, Bool.and_eq_true] at h
              simpa using h.1
          | succ k =>
              have hk : k + 1 < (b :: u).length := by simpa using hi
              have hrest : pathOrderK p (b :: u) = true := by
                simp only [pathOrderK, Bool.and_eq_true] at h
                exact h.2
              simpa using ih hrest k hk

lemma candidateListT_props : candidateListT.all (fun o =>
    o.length == 6 && o.Nodup && o.all (fun x => x < 6)) = true := by decide

lemma pathStartOK_unpack (p s0 s1 s2 s3 s4 s5 ab : Nat) (o : List Nat)
    (h : pathStartOK p s0 s1 s2 s3 s4 s5 ab o = true) :
    exists a t, o = a :: t ∧ (sAt s0 s1 s2 s3 s4 s5 a != 0) = true ∧
      pathOrderK p (a :: t) = true := by
  cases o with
  | nil => simp [pathStartOK] at h
  | cons a t =>
      simp only [pathStartOK, Bool.and_eq_true] at h
      exact ⟨a, t, rfl, h.1, h.2⟩

lemma okStateT_unpack (p s0 s1 s2 s3 s4 s5 ab : Nat)
    (h : okStateT p s0 s1 s2 s3 s4 s5 ab = true) :
    exists o a t, o ∈ candidateListT ∧ o.length = 6 ∧ o.Nodup ∧
      (forall x, x ∈ o -> x < 6) ∧ o = a :: t ∧
      (sAt s0 s1 s2 s3 s4 s5 a != 0) = true ∧ pathOrderK p (a :: t) = true := by
  obtain ⟨o, ho_mem, ho_ok⟩ := List.any_eq_true.mp h
  have hp := (List.all_eq_true.mp candidateListT_props) o ho_mem
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨⟨hlen, hnd0⟩, hall⟩ := hp
  have hnd : o.Nodup := of_decide_eq_true hnd0
  have hlt : forall x, x ∈ o -> x < 6 := by
    intro x hx
    exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)
  obtain ⟨a, t, rfl, hstart, hpath⟩ := pathStartOK_unpack p s0 s1 s2 s3 s4 s5 ab o ho_ok
  exact ⟨a :: t, a, t, ho_mem, hlen, hnd, hlt, rfl, hstart, hpath⟩

lemma edgeK_mkT_imp {G : SimpleGraph V} [DecidableRel G.Adj]
    (e : Fin 9 -> V) (em : Nat) (hem : em < 128)
    (hT : forall (u v : Nat) (hu : u < 6) (hv : v < 6),
      adjT em u v = true -> G.Adj (e ⟨u, by omega⟩) (e ⟨v, by omega⟩))
    (u v : Nat) (hu : u < 6) (hv : v < 6)
    (h : edgeK (mkT em) u v = true) :
    G.Adj (e ⟨u, by omega⟩) (e ⟨v, by omega⟩) := by
  have hb := hasBit_mkT_spec em u v hem hu hv
  have hbt : hasBit (nbK (mkT em) u) v = true := by simpa [edgeK] using h
  have hadjT : adjT em u v = true := by
    rw [← hb]; exact hbt
  exact hT u v hu hv hadjT


lemma digit_bits_spec (d : Nat) (hd4 : d < 4) (hne : d ≠ 0) :
    inA1 d = true ∨ inB1 d = true := by
  interval_cases d <;> simp_all [inA1, inB1]

lemma digit_nonzero_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    (e : Fin 9 -> V) {s1 s2 s3 s4 a : Nat}
    (hs1 : s1 < 4) (hs2 : s2 < 4) (hs3 : s3 < 4) (hs4 : s4 < 4)
    (ha6 : a < 6)
    (hne : (sAt 0 s1 s2 s3 s4 0 a != 0) = true)
    (hA : forall (v : Nat) (hv : v < 6),
      (inA1 (sAt 0 s1 s2 s3 s4 0 v) = true) ↔ G.Adj (e ⟨v, by omega⟩) (e ⟨6, by decide⟩))
    (hB : forall (v : Nat) (hv : v < 6),
      (inB1 (sAt 0 s1 s2 s3 s4 0 v) = true) ↔ G.Adj (e ⟨v, by omega⟩) (e ⟨7, by decide⟩)) :
    G.Adj (e ⟨a, by omega⟩) (e ⟨6, by decide⟩) ∨
    G.Adj (e ⟨a, by omega⟩) (e ⟨7, by decide⟩) := by
  have hd4 : sAt 0 s1 s2 s3 s4 0 a < 4 := by
    interval_cases a <;> simp [sAt] <;> omega
  have hdne : sAt 0 s1 s2 s3 s4 0 a ≠ 0 := by
    intro h0
    simp [h0] at hne
  rcases digit_bits_spec (sAt 0 s1 s2 s3 s4 0 a) hd4 hdne with hA1 | hB1
  · exact Or.inl ((hA a ha6).mp hA1)
  · exact Or.inr ((hB a ha6).mp hB1)

lemma okStateT_of_okDigitT {p s1 s2 s3 s4 ab : Nat}
    (hab01 : ab = 0 ∨ ab = 1)
    (hA : cntA 0 s1 s2 s3 s4 0 + ab >= 2)
    (hB : cntB 0 s1 s2 s3 s4 0 + ab >= 2)
    (h : okDigitT p s1 s2 s3 s4 = true) :
    okStateT p 0 s1 s2 s3 s4 0 ab = true := by
  simp only [okDigitT, Bool.and_eq_true] at h
  rcases h with ⟨h1, h2⟩
  rcases hab01 with rfl | rfl
  · have hc : decide (cntA 0 s1 s2 s3 s4 0 + 0 >= 2) = true ∧
        decide (cntB 0 s1 s2 s3 s4 0 + 0 >= 2) = true := by
      simp only [decide_eq_true_eq]
      exact ⟨hA, hB⟩
    rw [if_pos hc] at h1
    exact h1
  · have hc : decide (cntA 0 s1 s2 s3 s4 0 + 1 >= 2) = true ∧
        decide (cntB 0 s1 s2 s3 s4 0 + 1 >= 2) = true := by
      simp only [decide_eq_true_eq]
      exact ⟨hA, hB⟩
    rw [if_pos hc] at h2
    exact h2


lemma isTraceable_of_traceCert {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcardV : Fintype.card V = 9)
    (e : Fin 9 -> V) (he : Function.Injective e)
    {em s1 s2 s3 s4 ab : Nat}
    (hem : em < 128)
    (hs1 : s1 < 4) (hs2 : s2 < 4) (hs3 : s3 < 4) (hs4 : s4 < 4)
    (hd0 : 3 <= degK (mkT em) 0) (hd5 : 3 <= degK (mkT em) 5)
    (hT : forall (u v : Nat) (hu : u < 6) (hv : v < 6),
      adjT em u v = true -> G.Adj (e ⟨u, by omega⟩) (e ⟨v, by omega⟩))
    (hok : okDigitT (mkT em) s1 s2 s3 s4 = true)
    (hab01 : ab = 0 ∨ ab = 1)
    (hcountA : cntA 0 s1 s2 s3 s4 0 + ab >= 2)
    (hcountB : cntB 0 s1 s2 s3 s4 0 + ab >= 2)
    (hA : forall (v : Nat) (hv : v < 6),
      (inA1 (sAt 0 s1 s2 s3 s4 0 v) = true) ↔ G.Adj (e ⟨v, by omega⟩) (e ⟨6, by decide⟩))
    (hB : forall (v : Nat) (hv : v < 6),
      (inB1 (sAt 0 s1 s2 s3 s4 0 v) = true) ↔ G.Adj (e ⟨v, by omega⟩) (e ⟨7, by decide⟩))
    (hza : G.Adj (e ⟨8, by decide⟩) (e ⟨6, by decide⟩))
    (hzb : G.Adj (e ⟨8, by decide⟩) (e ⟨7, by decide⟩)) :
    IsTraceable G := by
  have hstate := okStateT_of_okDigitT (p := mkT em) hab01 hcountA hcountB hok
  obtain ⟨o, a, t, ho_mem, hlen, hnd, hlt, ho_eq, hstart, hpath⟩ :=
    okStateT_unpack (mkT em) 0 s1 s2 s3 s4 0 ab hstate
  rw [← ho_eq] at hpath
  have ha6 : a < 6 := by
    rw [ho_eq] at hlt
    exact hlt a (by simp)
  have hfirst := digit_nonzero_adj e hs1 hs2 hs3 hs4 ha6 hstart hA hB
  have hget9 : forall (j : Nat) (hj : j < o.length),
      o.get (Fin.mk j hj) < 9 := by
    intro j hj
    have := hlt _ (List.get_mem o (Fin.mk j hj))
    omega
  have hpath_adj : forall (i : Nat) (hi : i + 1 < o.length),
      G.Adj (e ⟨o.get (Fin.mk i (Nat.lt_of_succ_lt hi)),
          hget9 i (Nat.lt_of_succ_lt hi)⟩)
            (e ⟨o.get (Fin.mk (i+1) hi), hget9 (i+1) hi⟩) := by
    intro i hi
    have hrec := pathOrderK_adj_get (mkT em) o hpath i hi
    have hu6 := hlt _ (List.get_mem o (Fin.mk i (Nat.lt_of_succ_lt hi)))
    have hv6 := hlt _ (List.get_mem o (Fin.mk (i+1) hi))
    exact edgeK_mkT_imp e em hem hT _ _ hu6 hv6 hrec
  have hnot6 : (6 : Nat) ∉ o := fun hmem => by have := hlt 6 hmem; omega
  have hnot7 : (7 : Nat) ∉ o := fun hmem => by have := hlt 7 hmem; omega
  have hnot8 : (8 : Nat) ∉ o := fun hmem => by have := hlt 8 hmem; omega
  rcases hfirst with hfirst6 | hfirst7
  · let o9 : List Nat := 7 :: 8 :: 6 :: o
    refine isTraceable_of_adj_order hcardV e he o9 ?_ ?_ ?_ ?_
    · simp [o9, hlen]
    · simp [o9, List.nodup_cons, hnd, hnot6, hnot7, hnot8]
    · intro x hx
      simp only [o9, List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · omega
      · omega
      · omega
      · have := hlt x hx; omega
    · intro i hi
      have hi8 : i < 8 := by
        simp [o9, hlen] at hi
        omega
      interval_cases i
      · simpa [o9] using hzb.symm
      · simpa [o9] using hza
      · simpa [o9, ho_eq] using hfirst6.symm
      · have hrec := hpath_adj 0 (by omega)
        simpa [o9] using hrec
      · have hrec := hpath_adj 1 (by omega)
        simpa [o9] using hrec
      · have hrec := hpath_adj 2 (by omega)
        simpa [o9] using hrec
      · have hrec := hpath_adj 3 (by omega)
        simpa [o9] using hrec
      · have hrec := hpath_adj 4 (by omega)
        simpa [o9] using hrec
  · let o9 : List Nat := 6 :: 8 :: 7 :: o
    refine isTraceable_of_adj_order hcardV e he o9 ?_ ?_ ?_ ?_
    · simp [o9, hlen]
    · simp [o9, List.nodup_cons, hnd, hnot6, hnot7, hnot8]
    · intro x hx
      simp only [o9, List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · omega
      · omega
      · omega
      · have := hlt x hx; omega
    · intro i hi
      have hi8 : i < 8 := by
        simp [o9, hlen] at hi
        omega
      interval_cases i
      · simpa [o9] using hza.symm
      · simpa [o9] using hzb
      · simpa [o9, ho_eq] using hfirst7.symm
      · have hrec := hpath_adj 0 (by omega)
        simpa [o9] using hrec
      · have hrec := hpath_adj 1 (by omega)
        simpa [o9] using hrec
      · have hrec := hpath_adj 2 (by omega)
        simpa [o9] using hrec
      · have hrec := hpath_adj 3 (by omega)
        simpa [o9] using hrec
      · have hrec := hpath_adj 4 (by omega)
        simpa [o9] using hrec


lemma reachIn_support {G : SimpleGraph V} {C : Finset V} {u v : V}
    (p : G.Walk u v) (hp : forall w, w ∈ p.support -> w ∈ C) {w : V}
    (hw : w ∈ p.support) : ReachIn G C u w := by
  refine ⟨p.takeUntil w hw, ?_⟩
  intro z hz
  exact hp z (SimpleGraph.Walk.support_takeUntil_subset_support p hw hz)

lemma isConnectedSet_compOf {G : SimpleGraph V} {C : Finset V} {x : V} (hx : x ∈ C) :
    IsConnectedSet G (compOf G C x) := by
  classical
  set K : Finset V := compOf G C x with hKdef
  have hxK : x ∈ K := Finset.mem_filter.mpr ⟨hx, reachIn_refl hx⟩
  refine ⟨⟨x, hxK⟩, ?_⟩
  intro u hu v hv
  have hux : ReachIn G C x u := (Finset.mem_filter.mp hu).2
  have hvx : ReachIn G C x v := (Finset.mem_filter.mp hv).2
  have huv : ReachIn G C u v := reachIn_trans (reachIn_symm hux) hvx
  obtain ⟨p, hp⟩ := huv
  have hsuppK : forall w, w ∈ p.support -> w ∈ K := by
    intro w hw
    refine Finset.mem_filter.mpr ⟨hp w hw, ?_⟩
    exact reachIn_trans hux (reachIn_support p hp hw)
  exact ⟨p, hsuppK⟩


def mkE (c : Fin 6 -> V) (a b z : V) (i : Fin 9) : V :=
  if h : i.1 < 6 then c ⟨i.1, h⟩
  else if i.1 = 6 then a
  else if i.1 = 7 then b
  else z

@[simp] lemma mkE_zero (c : Fin 6 -> V) (a b z : V) :
    mkE c a b z ⟨0, by decide⟩ = c ⟨0, by decide⟩ := by simp [mkE]
@[simp] lemma mkE_one (c : Fin 6 -> V) (a b z : V) :
    mkE c a b z ⟨1, by decide⟩ = c ⟨1, by decide⟩ := by simp [mkE]
@[simp] lemma mkE_two (c : Fin 6 -> V) (a b z : V) :
    mkE c a b z ⟨2, by decide⟩ = c ⟨2, by decide⟩ := by simp [mkE]
@[simp] lemma mkE_three (c : Fin 6 -> V) (a b z : V) :
    mkE c a b z ⟨3, by decide⟩ = c ⟨3, by decide⟩ := by simp [mkE]
@[simp] lemma mkE_four (c : Fin 6 -> V) (a b z : V) :
    mkE c a b z ⟨4, by decide⟩ = c ⟨4, by decide⟩ := by simp [mkE]
@[simp] lemma mkE_five (c : Fin 6 -> V) (a b z : V) :
    mkE c a b z ⟨5, by decide⟩ = c ⟨5, by decide⟩ := by simp [mkE]
@[simp] lemma mkE_six (c : Fin 6 -> V) (a b z : V) :
    mkE c a b z ⟨6, by decide⟩ = a := by simp [mkE]
@[simp] lemma mkE_seven (c : Fin 6 -> V) (a b z : V) :
    mkE c a b z ⟨7, by decide⟩ = b := by simp [mkE]
@[simp] lemma mkE_eight (c : Fin 6 -> V) (a b z : V) :
    mkE c a b z ⟨8, by decide⟩ = z := by simp [mkE]

lemma mkE_injective (c : Fin 6 -> V) (a b z : V) (hc : Function.Injective c)
    (hca : forall i, c i ≠ a) (hcb : forall i, c i ≠ b) (hcz : forall i, c i ≠ z)
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) :
    Function.Injective (mkE c a b z) := by
  intro i j hij
  by_cases hi : i.1 < 6 <;> by_cases hj : j.1 < 6
  · simp only [mkE, hi, hj, dif_pos] at hij
    have hfin := hc hij
    apply Fin.ext
    simpa using congrArg Fin.val hfin
  · have hj9 := j.isLt
    have hjv : j.1 = 6 ∨ j.1 = 7 ∨ j.1 = 8 := by omega
    rcases hjv with hjv | hjv | hjv
    · have hjeq : j = ⟨6, by decide⟩ := Fin.ext hjv
      rw [hjeq, mkE_six] at hij
      simp only [mkE, hi, dif_pos] at hij
      exact absurd hij (hca ⟨i.1, hi⟩)
    · have hjeq : j = ⟨7, by decide⟩ := Fin.ext hjv
      rw [hjeq, mkE_seven] at hij
      simp only [mkE, hi, dif_pos] at hij
      exact absurd hij (hcb ⟨i.1, hi⟩)
    · have hjeq : j = ⟨8, by decide⟩ := Fin.ext hjv
      rw [hjeq, mkE_eight] at hij
      simp only [mkE, hi, dif_pos] at hij
      exact absurd hij (hcz ⟨i.1, hi⟩)
  · have hi9 := i.isLt
    have hiv : i.1 = 6 ∨ i.1 = 7 ∨ i.1 = 8 := by omega
    rcases hiv with hiv | hiv | hiv
    · have hieq : i = ⟨6, by decide⟩ := Fin.ext hiv
      rw [hieq, mkE_six] at hij
      simp only [mkE, hj, dif_pos] at hij
      exact absurd hij.symm (hca ⟨j.1, hj⟩)
    · have hieq : i = ⟨7, by decide⟩ := Fin.ext hiv
      rw [hieq, mkE_seven] at hij
      simp only [mkE, hj, dif_pos] at hij
      exact absurd hij.symm (hcb ⟨j.1, hj⟩)
    · have hieq : i = ⟨8, by decide⟩ := Fin.ext hiv
      rw [hieq, mkE_eight] at hij
      simp only [mkE, hj, dif_pos] at hij
      exact absurd hij.symm (hcz ⟨j.1, hj⟩)
  · -- both outside
    have hiLT := i.isLt
    have hjLT := j.isLt
    have hi_n : i.1 = 6 ∨ i.1 = 7 ∨ i.1 = 8 := by omega
    have hj_n : j.1 = 6 ∨ j.1 = 7 ∨ j.1 = 8 := by omega
    rcases hi_n with hi_n | hi_n | hi_n <;> rcases hj_n with hj_n | hj_n | hj_n
    · have hie : i = ⟨6, by decide⟩ := Fin.ext hi_n
      have hje : j = ⟨6, by decide⟩ := Fin.ext hj_n
      rw [hie, hje]
    · have hie : i = ⟨6, by decide⟩ := Fin.ext hi_n
      have hje : j = ⟨7, by decide⟩ := Fin.ext hj_n
      rw [hie, hje, mkE_six, mkE_seven] at hij
      exact absurd hij hab
    · have hie : i = ⟨6, by decide⟩ := Fin.ext hi_n
      have hje : j = ⟨8, by decide⟩ := Fin.ext hj_n
      rw [hie, hje, mkE_six, mkE_eight] at hij
      exact absurd hij haz
    · have hie : i = ⟨7, by decide⟩ := Fin.ext hi_n
      have hje : j = ⟨6, by decide⟩ := Fin.ext hj_n
      rw [hie, hje, mkE_seven, mkE_six] at hij
      exact absurd hij.symm hab
    · have hie : i = ⟨7, by decide⟩ := Fin.ext hi_n
      have hje : j = ⟨7, by decide⟩ := Fin.ext hj_n
      rw [hie, hje]
    · have hie : i = ⟨7, by decide⟩ := Fin.ext hi_n
      have hje : j = ⟨8, by decide⟩ := Fin.ext hj_n
      rw [hie, hje, mkE_seven, mkE_eight] at hij
      exact absurd hij hbz
    · have hie : i = ⟨8, by decide⟩ := Fin.ext hi_n
      have hje : j = ⟨6, by decide⟩ := Fin.ext hj_n
      rw [hie, hje, mkE_eight, mkE_six] at hij
      exact absurd hij.symm haz
    · have hie : i = ⟨8, by decide⟩ := Fin.ext hi_n
      have hje : j = ⟨7, by decide⟩ := Fin.ext hj_n
      rw [hie, hje, mkE_eight, mkE_seven] at hij
      exact absurd hij.symm hbz
    · have hie : i = ⟨8, by decide⟩ := Fin.ext hi_n
      have hje : j = ⟨8, by decide⟩ := Fin.ext hj_n
      rw [hie, hje]

lemma mkE_surjective (c : Fin 6 -> V) (a b z : V) (hcard : Fintype.card V = 9)
    (he : Function.Injective (mkE c a b z)) :
    Function.Surjective (mkE c a b z) := by
  have hbij := (Fintype.bijective_iff_injective_and_card (mkE c a b z)).mpr ⟨he, by
    rw [Fintype.card_fin, hcard]⟩
  exact hbij.2


lemma allowedCode_of_deg {d s : Nat} (hs : s < 4)
    (hdeg : 3 <= d + (if inA1 s then 1 else 0) + (if inB1 s then 1 else 0)) :
    s ∈ allowedCodes d := by
  interval_cases s
  · simp [inA1, inB1] at hdeg
    have h3 : 3 <= d := by omega
    simp [allowedCodes, h3]
  · simp [inA1, inB1] at hdeg
    have h2 : 2 <= d := by omega
    by_cases h3 : 3 <= d
    · simp [allowedCodes, h3]
    · simp [allowedCodes, h3, h2]
  · simp [inA1, inB1] at hdeg
    have h2 : 2 <= d := by omega
    by_cases h3 : 3 <= d
    · simp [allowedCodes, h3]
    · simp [allowedCodes, h3, h2]
  · simp [inA1, inB1] at hdeg
    have h1 : 1 <= d := by omega
    by_cases h3 : 3 <= d
    · simp [allowedCodes, h3]
    · by_cases h2 : 2 <= d
      · simp [allowedCodes, h3, h2]
      · simp [allowedCodes, h3, h2, h1]

lemma okStateDigits_cases {p s0 s1 s2 s3 s4 s5 ab : Nat}
    (h : okStateDigits p s0 s1 s2 s3 s4 s5 ab = true) :
    goodVd p s0 s1 s2 s3 s4 s5 ab = true ∨
    simpleCover5d p s0 s1 s2 s3 s4 s5 ab = true ∨
    indep5Hd p s0 s1 s2 s3 s4 s5 ab = true := by
  unfold okStateDigits at h
  by_cases hg : goodVd p s0 s1 s2 s3 s4 s5 ab = true
  · exact Or.inl hg
  · by_cases hs : simpleCover5d p s0 s1 s2 s3 s4 s5 ab = true
    · exact Or.inr (Or.inl hs)
    · have hg' : goodVd p s0 s1 s2 s3 s4 s5 ab = false := by
        cases hval : goodVd p s0 s1 s2 s3 s4 s5 ab <;> simp_all
      have hs' : simpleCover5d p s0 s1 s2 s3 s4 s5 ab = false := by
        cases hval : simpleCover5d p s0 s1 s2 s3 s4 s5 ab <;> simp_all
      rw [hg', hs'] at h
      exact Or.inr (Or.inr (by simpa using h))

lemma okStateDigits4_cases {p s0 s1 s2 s3 s4 s5 ab : Nat}
    (h : okStateDigits4 p s0 s1 s2 s3 s4 s5 ab = true) :
    goodVd p s0 s1 s2 s3 s4 s5 ab = true ∨
    simpleCover4d p s0 s1 s2 s3 s4 s5 ab = true := by
  unfold okStateDigits4 at h
  by_cases hg : goodVd p s0 s1 s2 s3 s4 s5 ab = true
  · exact Or.inl hg
  · have hg' : goodVd p s0 s1 s2 s3 s4 s5 ab = false := by
      cases hval : goodVd p s0 s1 s2 s3 s4 s5 ab <;> simp_all
    rw [hg'] at h
    exact Or.inr (by simpa using h)

lemma okState5d_of_okDigitState {p s0 s1 s2 s3 s4 s5 ab : Nat}
    (hab01 : ab = 0 ∨ ab = 1)
    (hA : cntA s0 s1 s2 s3 s4 s5 + ab >= 2)
    (hB : cntB s0 s1 s2 s3 s4 s5 + ab >= 2)
    (h : okDigitState p s0 s1 s2 s3 s4 s5 = true) :
    okStateDigits p s0 s1 s2 s3 s4 s5 ab = true := by
  simp only [okDigitState, Bool.and_eq_true] at h
  rcases h with ⟨h1, h2⟩
  rcases hab01 with rfl | rfl
  · have hA0 : cntA s0 s1 s2 s3 s4 s5 >= 2 := by omega
    have hB0 : cntB s0 s1 s2 s3 s4 s5 >= 2 := by omega
    have hc : decide (cntA s0 s1 s2 s3 s4 s5 >= 2) = true ∧
        decide (cntB s0 s1 s2 s3 s4 s5 >= 2) = true := by
      simp only [decide_eq_true_eq]
      exact ⟨hA0, hB0⟩
    rw [if_pos hc] at h1
    exact h1
  · have hc : decide (cntA s0 s1 s2 s3 s4 s5 + 1 >= 2) = true ∧
        decide (cntB s0 s1 s2 s3 s4 s5 + 1 >= 2) = true := by
      simp only [decide_eq_true_eq]
      exact ⟨hA, hB⟩
    rw [if_pos hc] at h2
    exact h2

lemma okState4d_of_okDigitState4 {p s0 s1 s2 s3 s4 s5 ab : Nat}
    (hab01 : ab = 0 ∨ ab = 1)
    (hA : cntA s0 s1 s2 s3 s4 s5 + ab >= 2)
    (hB : cntB s0 s1 s2 s3 s4 s5 + ab >= 2)
    (h : okDigitState4 p s0 s1 s2 s3 s4 s5 = true) :
    okStateDigits4 p s0 s1 s2 s3 s4 s5 ab = true := by
  simp only [okDigitState4, Bool.and_eq_true] at h
  rcases h with ⟨h1, h2⟩
  rcases hab01 with rfl | rfl
  · have hA0 : cntA s0 s1 s2 s3 s4 s5 >= 2 := by omega
    have hB0 : cntB s0 s1 s2 s3 s4 s5 >= 2 := by omega
    have hc : decide (cntA s0 s1 s2 s3 s4 s5 >= 2) = true ∧
        decide (cntB s0 s1 s2 s3 s4 s5 >= 2) = true := by
      simp only [decide_eq_true_eq]
      exact ⟨hA0, hB0⟩
    rw [if_pos hc] at h1
    exact h1
  · have hc : decide (cntA s0 s1 s2 s3 s4 s5 + 1 >= 2) = true ∧
        decide (cntB s0 s1 s2 s3 s4 s5 + 1 >= 2) = true := by
      simp only [decide_eq_true_eq]
      exact ⟨hA, hB⟩
    rw [if_pos hc] at h2
    exact h2


lemma edgeGd_iff_mkE {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : Fin 6 -> V} {a b z : V}
    (p s0 s1 s2 s3 s4 s5 ab : Nat)
    (hK : forall (u v : Nat) (hu : u < 6) (hv : v < 6),
      ((hasBit (nbK p u) v = true) ↔ G.Adj (c ⟨u, by omega⟩) (c ⟨v, by omega⟩)))
    (hA : forall (v : Nat) (hv : v < 6), (inAv s0 s1 s2 s3 s4 s5 v = true ↔ G.Adj a (c ⟨v, by omega⟩)))
    (hB : forall (v : Nat) (hv : v < 6), (inBv s0 s1 s2 s3 s4 s5 v = true ↔ G.Adj b (c ⟨v, by omega⟩)))
    (hab : (ab = 1) ↔ G.Adj a b)
    (hza : G.Adj z a) (hzb : G.Adj z b)
    (hKz : forall (v : Nat) (hv : v < 6), ¬ G.Adj (c ⟨v, by omega⟩) z) :
    forall (u v : Nat) (hu : u < 9) (hv : v < 9),
      (edgeGd p s0 s1 s2 s3 s4 s5 ab u v = true) ↔
        G.Adj (mkE c a b z ⟨u, hu⟩) (mkE c a b z ⟨v, hv⟩) := by
  intro u v hu hv
  have hAs : forall (w : Nat) (hw : w < 6), (inAv s0 s1 s2 s3 s4 s5 w = true ↔
      G.Adj (c ⟨w, by omega⟩) a) := by
    intro w hw
    constructor
    · intro h; exact (hA w hw).mp h |>.symm
    · intro h; exact (hA w hw).mpr h.symm
  have hBs : forall (w : Nat) (hw : w < 6), (inBv s0 s1 s2 s3 s4 s5 w = true ↔
      G.Adj (c ⟨w, by omega⟩) b) := by
    intro w hw
    constructor
    · intro h; exact (hB w hw).mp h |>.symm
    · intro h; exact (hB w hw).mpr h.symm
  have hzas : G.Adj a z := hza.symm
  have hzbs : G.Adj b z := hzb.symm
  have hKzs : forall (w : Nat) (hw : w < 6), ¬ G.Adj z (c ⟨w, by omega⟩) := by
    intro w hw h; exact hKz w hw h.symm
  have habs : (ab = 1) ↔ G.Adj b a := by
    constructor
    · intro h; exact (hab.mp h).symm
    · intro h; exact hab.mpr h.symm
  interval_cases u <;> interval_cases v <;>
    simp [edgeGd, mkE, hK, hAs, hBs, hab, habs, hza, hzb, hzas, hzbs, hKz, hKzs,
      G.loopless.irrefl, adj_comm]


lemma hasBit_nbK_mk5_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : Fin 6 -> V} {xm cm : Nat} (hxm : xm < 32) (hcm : cm < 64)
    (hp01 : G.Adj (c ⟨0, by decide⟩) (c ⟨1, by decide⟩))
    (hp12 : G.Adj (c ⟨1, by decide⟩) (c ⟨2, by decide⟩))
    (hp23 : G.Adj (c ⟨2, by decide⟩) (c ⟨3, by decide⟩))
    (hp34 : G.Adj (c ⟨3, by decide⟩) (c ⟨4, by decide⟩))
    (hx0 : (hasBit xm 0 = true) ↔ G.Adj (c ⟨5, by decide⟩) (c ⟨0, by decide⟩))
    (hx1 : (hasBit xm 1 = true) ↔ G.Adj (c ⟨5, by decide⟩) (c ⟨1, by decide⟩))
    (hx2 : (hasBit xm 2 = true) ↔ G.Adj (c ⟨5, by decide⟩) (c ⟨2, by decide⟩))
    (hx3 : (hasBit xm 3 = true) ↔ G.Adj (c ⟨5, by decide⟩) (c ⟨3, by decide⟩))
    (hx4 : (hasBit xm 4 = true) ↔ G.Adj (c ⟨5, by decide⟩) (c ⟨4, by decide⟩))
    (hc0 : (hasBit cm 0 = true) ↔ G.Adj (c ⟨0, by decide⟩) (c ⟨2, by decide⟩))
    (hc1 : (hasBit cm 1 = true) ↔ G.Adj (c ⟨0, by decide⟩) (c ⟨3, by decide⟩))
    (hc2 : (hasBit cm 2 = true) ↔ G.Adj (c ⟨0, by decide⟩) (c ⟨4, by decide⟩))
    (hc3 : (hasBit cm 3 = true) ↔ G.Adj (c ⟨1, by decide⟩) (c ⟨3, by decide⟩))
    (hc4 : (hasBit cm 4 = true) ↔ G.Adj (c ⟨1, by decide⟩) (c ⟨4, by decide⟩))
    (hc5 : (hasBit cm 5 = true) ↔ G.Adj (c ⟨2, by decide⟩) (c ⟨4, by decide⟩)) :
    forall (u v : Nat) (hu : u < 6) (hv : v < 6),
      (hasBit (nbK (mk5 xm cm) u) v = true) ↔
        G.Adj (c ⟨u, hu⟩) (c ⟨v, hv⟩) := by
  intro u v hu hv
  rw [hasBit_mk5_spec xm cm u v hxm hcm hu hv]
  have hp10 : G.Adj (c ⟨1, by decide⟩) (c ⟨0, by decide⟩) := hp01.symm
  have hp21 : G.Adj (c ⟨2, by decide⟩) (c ⟨1, by decide⟩) := hp12.symm
  have hp32 : G.Adj (c ⟨3, by decide⟩) (c ⟨2, by decide⟩) := hp23.symm
  have hp43 : G.Adj (c ⟨4, by decide⟩) (c ⟨3, by decide⟩) := hp34.symm
  have hx0r : (hasBit xm 0 = true) ↔ G.Adj (c ⟨0, by decide⟩) (c ⟨5, by decide⟩) := by
    constructor
    · intro h; exact (hx0.mp h).symm
    · intro h; exact hx0.mpr h.symm
  have hx1r : (hasBit xm 1 = true) ↔ G.Adj (c ⟨1, by decide⟩) (c ⟨5, by decide⟩) := by
    constructor
    · intro h; exact (hx1.mp h).symm
    · intro h; exact hx1.mpr h.symm
  have hx2r : (hasBit xm 2 = true) ↔ G.Adj (c ⟨2, by decide⟩) (c ⟨5, by decide⟩) := by
    constructor
    · intro h; exact (hx2.mp h).symm
    · intro h; exact hx2.mpr h.symm
  have hx3r : (hasBit xm 3 = true) ↔ G.Adj (c ⟨3, by decide⟩) (c ⟨5, by decide⟩) := by
    constructor
    · intro h; exact (hx3.mp h).symm
    · intro h; exact hx3.mpr h.symm
  have hx4r : (hasBit xm 4 = true) ↔ G.Adj (c ⟨4, by decide⟩) (c ⟨5, by decide⟩) := by
    constructor
    · intro h; exact (hx4.mp h).symm
    · intro h; exact hx4.mpr h.symm
  have hc0r : (hasBit cm 0 = true) ↔ G.Adj (c ⟨2, by decide⟩) (c ⟨0, by decide⟩) := by
    constructor
    · intro h; exact (hc0.mp h).symm
    · intro h; exact hc0.mpr h.symm
  have hc1r : (hasBit cm 1 = true) ↔ G.Adj (c ⟨3, by decide⟩) (c ⟨0, by decide⟩) := by
    constructor
    · intro h; exact (hc1.mp h).symm
    · intro h; exact hc1.mpr h.symm
  have hc2r : (hasBit cm 2 = true) ↔ G.Adj (c ⟨4, by decide⟩) (c ⟨0, by decide⟩) := by
    constructor
    · intro h; exact (hc2.mp h).symm
    · intro h; exact hc2.mpr h.symm
  have hc3r : (hasBit cm 3 = true) ↔ G.Adj (c ⟨3, by decide⟩) (c ⟨1, by decide⟩) := by
    constructor
    · intro h; exact (hc3.mp h).symm
    · intro h; exact hc3.mpr h.symm
  have hc4r : (hasBit cm 4 = true) ↔ G.Adj (c ⟨4, by decide⟩) (c ⟨1, by decide⟩) := by
    constructor
    · intro h; exact (hc4.mp h).symm
    · intro h; exact hc4.mpr h.symm
  have hc5r : (hasBit cm 5 = true) ↔ G.Adj (c ⟨4, by decide⟩) (c ⟨2, by decide⟩) := by
    constructor
    · intro h; exact (hc5.mp h).symm
    · intro h; exact hc5.mpr h.symm
  interval_cases u <;> interval_cases v <;>
    simp [adj5] <;>
    first
    | assumption
    | (constructor <;> intro h <;> exact h.symm)
    | (intro h; exact G.loopless.irrefl _ h)

def xm5Of (G : SimpleGraph V) [DecidableRel G.Adj] (c : Fin 6 -> V) : Nat :=
  maskOf 5 (fun v => if hv : v < 5 then
    decide (G.Adj (c ⟨5, by decide⟩) (c ⟨v, by omega⟩)) else false)

lemma hasBit_xm5Of {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V}
    {v : Nat} (hv : v < 5) :
    (hasBit (xm5Of G c) v = true) ↔
      G.Adj (c ⟨5, by decide⟩) (c ⟨v, by omega⟩) := by
  rw [xm5Of, hasBit_maskOf hv]
  simp [hv, decide_eq_true_eq]

def cm5Of (G : SimpleGraph V) [DecidableRel G.Adj] (c : Fin 6 -> V) : Nat :=
  maskOf 6 (fun j => match j with
    | 0 => decide (G.Adj (c ⟨0, by decide⟩) (c ⟨2, by decide⟩))
    | 1 => decide (G.Adj (c ⟨0, by decide⟩) (c ⟨3, by decide⟩))
    | 2 => decide (G.Adj (c ⟨0, by decide⟩) (c ⟨4, by decide⟩))
    | 3 => decide (G.Adj (c ⟨1, by decide⟩) (c ⟨3, by decide⟩))
    | 4 => decide (G.Adj (c ⟨1, by decide⟩) (c ⟨4, by decide⟩))
    | 5 => decide (G.Adj (c ⟨2, by decide⟩) (c ⟨4, by decide⟩))
    | _ => false)

lemma cm5Of_lt {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} :
    cm5Of G c < 64 := by
  have h := maskOf_lt 6 (fun j => match j with
    | 0 => decide (G.Adj (c ⟨0, by decide⟩) (c ⟨2, by decide⟩))
    | 1 => decide (G.Adj (c ⟨0, by decide⟩) (c ⟨3, by decide⟩))
    | 2 => decide (G.Adj (c ⟨0, by decide⟩) (c ⟨4, by decide⟩))
    | 3 => decide (G.Adj (c ⟨1, by decide⟩) (c ⟨3, by decide⟩))
    | 4 => decide (G.Adj (c ⟨1, by decide⟩) (c ⟨4, by decide⟩))
    | 5 => decide (G.Adj (c ⟨2, by decide⟩) (c ⟨4, by decide⟩))
    | _ => false)
  simpa [cm5Of] using h

lemma hasBit_cm5Of_0 {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} :
    (hasBit (cm5Of G c) 0 = true) ↔
      G.Adj (c ⟨0, by decide⟩) (c ⟨2, by decide⟩) := by
  rw [cm5Of, hasBit_maskOf (by decide)]
  simp [decide_eq_true_eq]

lemma hasBit_cm5Of_1 {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} :
    (hasBit (cm5Of G c) 1 = true) ↔
      G.Adj (c ⟨0, by decide⟩) (c ⟨3, by decide⟩) := by
  rw [cm5Of, hasBit_maskOf (by decide)]
  simp [decide_eq_true_eq]

lemma hasBit_cm5Of_2 {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} :
    (hasBit (cm5Of G c) 2 = true) ↔
      G.Adj (c ⟨0, by decide⟩) (c ⟨4, by decide⟩) := by
  rw [cm5Of, hasBit_maskOf (by decide)]
  simp [decide_eq_true_eq]

lemma hasBit_cm5Of_3 {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} :
    (hasBit (cm5Of G c) 3 = true) ↔
      G.Adj (c ⟨1, by decide⟩) (c ⟨3, by decide⟩) := by
  rw [cm5Of, hasBit_maskOf (by decide)]
  simp [decide_eq_true_eq]

lemma hasBit_cm5Of_4 {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} :
    (hasBit (cm5Of G c) 4 = true) ↔
      G.Adj (c ⟨1, by decide⟩) (c ⟨4, by decide⟩) := by
  rw [cm5Of, hasBit_maskOf (by decide)]
  simp [decide_eq_true_eq]

lemma hasBit_cm5Of_5 {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} :
    (hasBit (cm5Of G c) 5 = true) ↔
      G.Adj (c ⟨2, by decide⟩) (c ⟨4, by decide⟩) := by
  rw [cm5Of, hasBit_maskOf (by decide)]
  simp [decide_eq_true_eq]

def em4Of (G : SimpleGraph V) [DecidableRel G.Adj] (c : Fin 6 -> V) : Nat :=
  maskOf 12 (fun j => match j with
    | 0 => decide (G.Adj (c ⟨0, by decide⟩) (c ⟨2, by decide⟩))
    | 1 => decide (G.Adj (c ⟨0, by decide⟩) (c ⟨3, by decide⟩))
    | 2 => decide (G.Adj (c ⟨0, by decide⟩) (c ⟨4, by decide⟩))
    | 3 => decide (G.Adj (c ⟨0, by decide⟩) (c ⟨5, by decide⟩))
    | 4 => decide (G.Adj (c ⟨1, by decide⟩) (c ⟨3, by decide⟩))
    | 5 => decide (G.Adj (c ⟨1, by decide⟩) (c ⟨4, by decide⟩))
    | 6 => decide (G.Adj (c ⟨1, by decide⟩) (c ⟨5, by decide⟩))
    | 7 => decide (G.Adj (c ⟨2, by decide⟩) (c ⟨4, by decide⟩))
    | 8 => decide (G.Adj (c ⟨2, by decide⟩) (c ⟨5, by decide⟩))
    | 9 => decide (G.Adj (c ⟨3, by decide⟩) (c ⟨4, by decide⟩))
    | 10 => decide (G.Adj (c ⟨3, by decide⟩) (c ⟨5, by decide⟩))
    | 11 => decide (G.Adj (c ⟨4, by decide⟩) (c ⟨5, by decide⟩))
    | _ => false)

lemma em4Of_lt {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} :
    em4Of G c < 4096 := by
  have h := maskOf_lt 12 (fun j => match j with
    | 0 => decide (G.Adj (c ⟨0, by decide⟩) (c ⟨2, by decide⟩))
    | 1 => decide (G.Adj (c ⟨0, by decide⟩) (c ⟨3, by decide⟩))
    | 2 => decide (G.Adj (c ⟨0, by decide⟩) (c ⟨4, by decide⟩))
    | 3 => decide (G.Adj (c ⟨0, by decide⟩) (c ⟨5, by decide⟩))
    | 4 => decide (G.Adj (c ⟨1, by decide⟩) (c ⟨3, by decide⟩))
    | 5 => decide (G.Adj (c ⟨1, by decide⟩) (c ⟨4, by decide⟩))
    | 6 => decide (G.Adj (c ⟨1, by decide⟩) (c ⟨5, by decide⟩))
    | 7 => decide (G.Adj (c ⟨2, by decide⟩) (c ⟨4, by decide⟩))
    | 8 => decide (G.Adj (c ⟨2, by decide⟩) (c ⟨5, by decide⟩))
    | 9 => decide (G.Adj (c ⟨3, by decide⟩) (c ⟨4, by decide⟩))
    | 10 => decide (G.Adj (c ⟨3, by decide⟩) (c ⟨5, by decide⟩))
    | 11 => decide (G.Adj (c ⟨4, by decide⟩) (c ⟨5, by decide⟩))
    | _ => false)
  simpa [em4Of] using h

lemma hasBit_em4Of_0 {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} :
    (hasBit (em4Of G c) 0 = true) ↔
      G.Adj (c ⟨0, by decide⟩) (c ⟨2, by decide⟩) := by
  rw [em4Of, hasBit_maskOf (by decide)]
  simp [decide_eq_true_eq]

lemma hasBit_em4Of_1 {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} :
    (hasBit (em4Of G c) 1 = true) ↔
      G.Adj (c ⟨0, by decide⟩) (c ⟨3, by decide⟩) := by
  rw [em4Of, hasBit_maskOf (by decide)]
  simp [decide_eq_true_eq]

lemma hasBit_em4Of_2 {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} :
    (hasBit (em4Of G c) 2 = true) ↔
      G.Adj (c ⟨0, by decide⟩) (c ⟨4, by decide⟩) := by
  rw [em4Of, hasBit_maskOf (by decide)]
  simp [decide_eq_true_eq]

lemma hasBit_em4Of_3 {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} :
    (hasBit (em4Of G c) 3 = true) ↔
      G.Adj (c ⟨0, by decide⟩) (c ⟨5, by decide⟩) := by
  rw [em4Of, hasBit_maskOf (by decide)]
  simp [decide_eq_true_eq]

lemma hasBit_em4Of_4 {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} :
    (hasBit (em4Of G c) 4 = true) ↔
      G.Adj (c ⟨1, by decide⟩) (c ⟨3, by decide⟩) := by
  rw [em4Of, hasBit_maskOf (by decide)]
  simp [decide_eq_true_eq]

lemma hasBit_em4Of_5 {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} :
    (hasBit (em4Of G c) 5 = true) ↔
      G.Adj (c ⟨1, by decide⟩) (c ⟨4, by decide⟩) := by
  rw [em4Of, hasBit_maskOf (by decide)]
  simp [decide_eq_true_eq]

lemma hasBit_em4Of_6 {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} :
    (hasBit (em4Of G c) 6 = true) ↔
      G.Adj (c ⟨1, by decide⟩) (c ⟨5, by decide⟩) := by
  rw [em4Of, hasBit_maskOf (by decide)]
  simp [decide_eq_true_eq]

lemma hasBit_em4Of_7 {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} :
    (hasBit (em4Of G c) 7 = true) ↔
      G.Adj (c ⟨2, by decide⟩) (c ⟨4, by decide⟩) := by
  rw [em4Of, hasBit_maskOf (by decide)]
  simp [decide_eq_true_eq]

lemma hasBit_em4Of_8 {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} :
    (hasBit (em4Of G c) 8 = true) ↔
      G.Adj (c ⟨2, by decide⟩) (c ⟨5, by decide⟩) := by
  rw [em4Of, hasBit_maskOf (by decide)]
  simp [decide_eq_true_eq]

lemma hasBit_em4Of_9 {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} :
    (hasBit (em4Of G c) 9 = true) ↔
      G.Adj (c ⟨3, by decide⟩) (c ⟨4, by decide⟩) := by
  rw [em4Of, hasBit_maskOf (by decide)]
  simp [decide_eq_true_eq]

lemma hasBit_em4Of_10 {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} :
    (hasBit (em4Of G c) 10 = true) ↔
      G.Adj (c ⟨3, by decide⟩) (c ⟨5, by decide⟩) := by
  rw [em4Of, hasBit_maskOf (by decide)]
  simp [decide_eq_true_eq]

lemma hasBit_em4Of_11 {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} :
    (hasBit (em4Of G c) 11 = true) ↔
      G.Adj (c ⟨4, by decide⟩) (c ⟨5, by decide⟩) := by
  rw [em4Of, hasBit_maskOf (by decide)]
  simp [decide_eq_true_eq]

lemma hasBit_nbK_mk4_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : Fin 6 -> V} {em : Nat} (hem : em < 4096)
    (hp01 : G.Adj (c ⟨0, by decide⟩) (c ⟨1, by decide⟩))
    (hp12 : G.Adj (c ⟨1, by decide⟩) (c ⟨2, by decide⟩))
    (hp23 : G.Adj (c ⟨2, by decide⟩) (c ⟨3, by decide⟩))
    (h0 : (hasBit em 0 = true) ↔ G.Adj (c ⟨0, by decide⟩) (c ⟨2, by decide⟩))
    (h1 : (hasBit em 1 = true) ↔ G.Adj (c ⟨0, by decide⟩) (c ⟨3, by decide⟩))
    (h2 : (hasBit em 2 = true) ↔ G.Adj (c ⟨0, by decide⟩) (c ⟨4, by decide⟩))
    (h3 : (hasBit em 3 = true) ↔ G.Adj (c ⟨0, by decide⟩) (c ⟨5, by decide⟩))
    (h4 : (hasBit em 4 = true) ↔ G.Adj (c ⟨1, by decide⟩) (c ⟨3, by decide⟩))
    (h5 : (hasBit em 5 = true) ↔ G.Adj (c ⟨1, by decide⟩) (c ⟨4, by decide⟩))
    (h6 : (hasBit em 6 = true) ↔ G.Adj (c ⟨1, by decide⟩) (c ⟨5, by decide⟩))
    (h7 : (hasBit em 7 = true) ↔ G.Adj (c ⟨2, by decide⟩) (c ⟨4, by decide⟩))
    (h8 : (hasBit em 8 = true) ↔ G.Adj (c ⟨2, by decide⟩) (c ⟨5, by decide⟩))
    (h9 : (hasBit em 9 = true) ↔ G.Adj (c ⟨3, by decide⟩) (c ⟨4, by decide⟩))
    (h10 : (hasBit em 10 = true) ↔ G.Adj (c ⟨3, by decide⟩) (c ⟨5, by decide⟩))
    (h11 : (hasBit em 11 = true) ↔ G.Adj (c ⟨4, by decide⟩) (c ⟨5, by decide⟩))
    :
    forall (u v : Nat) (hu : u < 6) (hv : v < 6),
      (hasBit (nbK (mk4 em) u) v = true) ↔
        G.Adj (c ⟨u, hu⟩) (c ⟨v, hv⟩) := by
  intro u v hu hv
  rw [hasBit_mk4_spec em u v hem hu hv]
  have hp10 : G.Adj (c ⟨1, by decide⟩) (c ⟨0, by decide⟩) := hp01.symm
  have hp21 : G.Adj (c ⟨2, by decide⟩) (c ⟨1, by decide⟩) := hp12.symm
  have hp32 : G.Adj (c ⟨3, by decide⟩) (c ⟨2, by decide⟩) := hp23.symm
  have h0r : (hasBit em 0 = true) ↔ G.Adj (c ⟨2, by decide⟩) (c ⟨0, by decide⟩) := by
    constructor
    · intro hh; exact (h0.mp hh).symm
    · intro hh; exact h0.mpr hh.symm
  have h1r : (hasBit em 1 = true) ↔ G.Adj (c ⟨3, by decide⟩) (c ⟨0, by decide⟩) := by
    constructor
    · intro hh; exact (h1.mp hh).symm
    · intro hh; exact h1.mpr hh.symm
  have h2r : (hasBit em 2 = true) ↔ G.Adj (c ⟨4, by decide⟩) (c ⟨0, by decide⟩) := by
    constructor
    · intro hh; exact (h2.mp hh).symm
    · intro hh; exact h2.mpr hh.symm
  have h3r : (hasBit em 3 = true) ↔ G.Adj (c ⟨5, by decide⟩) (c ⟨0, by decide⟩) := by
    constructor
    · intro hh; exact (h3.mp hh).symm
    · intro hh; exact h3.mpr hh.symm
  have h4r : (hasBit em 4 = true) ↔ G.Adj (c ⟨3, by decide⟩) (c ⟨1, by decide⟩) := by
    constructor
    · intro hh; exact (h4.mp hh).symm
    · intro hh; exact h4.mpr hh.symm
  have h5r : (hasBit em 5 = true) ↔ G.Adj (c ⟨4, by decide⟩) (c ⟨1, by decide⟩) := by
    constructor
    · intro hh; exact (h5.mp hh).symm
    · intro hh; exact h5.mpr hh.symm
  have h6r : (hasBit em 6 = true) ↔ G.Adj (c ⟨5, by decide⟩) (c ⟨1, by decide⟩) := by
    constructor
    · intro hh; exact (h6.mp hh).symm
    · intro hh; exact h6.mpr hh.symm
  have h7r : (hasBit em 7 = true) ↔ G.Adj (c ⟨4, by decide⟩) (c ⟨2, by decide⟩) := by
    constructor
    · intro hh; exact (h7.mp hh).symm
    · intro hh; exact h7.mpr hh.symm
  have h8r : (hasBit em 8 = true) ↔ G.Adj (c ⟨5, by decide⟩) (c ⟨2, by decide⟩) := by
    constructor
    · intro hh; exact (h8.mp hh).symm
    · intro hh; exact h8.mpr hh.symm
  have h9r : (hasBit em 9 = true) ↔ G.Adj (c ⟨4, by decide⟩) (c ⟨3, by decide⟩) := by
    constructor
    · intro hh; exact (h9.mp hh).symm
    · intro hh; exact h9.mpr hh.symm
  have h10r : (hasBit em 10 = true) ↔ G.Adj (c ⟨5, by decide⟩) (c ⟨3, by decide⟩) := by
    constructor
    · intro hh; exact (h10.mp hh).symm
    · intro hh; exact h10.mpr hh.symm
  have h11r : (hasBit em 11 = true) ↔ G.Adj (c ⟨5, by decide⟩) (c ⟨4, by decide⟩) := by
    constructor
    · intro hh; exact (h11.mp hh).symm
    · intro hh; exact h11.mpr hh.symm
  interval_cases u <;> interval_cases v <;>
    simp [adj4] <;>
    first
    | assumption
    | (constructor <;> intro hh <;> exact hh.symm)
    | (intro hh; exact G.loopless.irrefl _ hh)

def pathOrderB (E : Nat -> Nat -> Bool) : List Nat -> Bool
  | [] => true
  | [_] => true
  | a :: b :: t => E a b && pathOrderB E (b :: t)

lemma pathOrderB_adj_get (E : Nat -> Nat -> Bool) :
    forall (o : List Nat), pathOrderB E o = true ->
      forall (i : Nat) (hi : i + 1 < o.length),
        E (o.get (Fin.mk i (Nat.lt_of_succ_lt hi))) (o.get (Fin.mk (i+1) hi)) = true := by
  intro o
  induction o with
  | nil => intro h i hi; simp at hi
  | cons a t ih =>
      intro h i hi
      cases t with
      | nil => simp at hi
      | cons b u =>
          cases i with
          | zero =>
              simp only [pathOrderB, Bool.and_eq_true] at h
              simpa using h.1
          | succ k =>
              have hk : k + 1 < (b :: u).length := by simpa using hi
              have hrest : pathOrderB E (b :: u) = true := by
                simp only [pathOrderB, Bool.and_eq_true] at h
                exact h.2
              simpa using ih hrest k hk

def pathVec_of_order_idx {H : Type*} [DecidableEq H] {G_H : SimpleGraph H}
    (m : Nat) (v : Fin m -> H) (hv : Function.Injective v)
    (o : List Nat) (hlen1 : 1 <= o.length) (hnd : o.Nodup)
    (hlt : forall x, x ∈ o -> x < m)
    (hadj : forall (i : Nat) (hi : i + 1 < o.length),
      G_H.Adj (v ⟨o.get (Fin.mk i (Nat.lt_of_succ_lt hi)), hlt _ (List.get_mem o _)⟩)
              (v ⟨o.get (Fin.mk (i+1) hi), hlt _ (List.get_mem o _)⟩)) :
    PathVec G_H (o.length - 1) := by
  let idx : Fin ((o.length - 1) + 1) -> Fin o.length := fun i =>
    ⟨i.1, by omega⟩
  let f : Fin ((o.length - 1) + 1) -> H := fun i =>
    v ⟨o.get (idx i), hlt _ (List.get_mem o (idx i))⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hget := List.nodup_iff_injective_getElem.mp hnd
    have hvf : (⟨o.get (idx i), hlt _ (List.get_mem o (idx i))⟩ : Fin m) =
        ⟨o.get (idx j), hlt _ (List.get_mem o (idx j))⟩ := hv hij
    have hval : o.get (idx i) = o.get (idx j) := congrArg Fin.val hvf
    have hidx : idx i = idx j := hget (by simpa [idx] using hval)
    exact Fin.ext (by simpa [idx] using congrArg Fin.val hidx)
  have hadj' : forall i : Fin (o.length - 1), G_H.Adj (f i.castSucc) (f i.succ) := by
    intro i
    have hi : i.1 + 1 < o.length := by have := i.isLt; omega
    have hrec := hadj i.1 hi
    have hfc : f i.castSucc = v ⟨o.get (Fin.mk i.1 (Nat.lt_of_succ_lt hi)),
        hlt _ (List.get_mem o _)⟩ := by simp [f, idx]
    have hfs : f i.succ = v ⟨o.get (Fin.mk (i.1 + 1) hi),
        hlt _ (List.get_mem o _)⟩ := by simp [f, idx]
    simpa [hfc, hfs] using hrec
  exact ⟨f, hinj, hadj'⟩

def badXmOrders : List (Nat × List Nat) := [
  (1, [4,3,2,1,0,5]),
  (3, [0,5,1,2,3,4]),
  (5, [1,0,5,2,3,4]),
  (6, [0,1,5,2,3,4]),
  (7, [0,1,5,2,3,4]),
  (9, [2,1,0,5,3,4]),
  (11, [0,5,1,2,3,4]),
  (12, [0,1,2,5,3,4]),
  (13, [0,1,2,5,3,4]),
  (14, [0,1,2,5,3,4]),
  (15, [0,1,2,5,3,4]),
  (16, [0,1,2,3,4,5]),
  (17, [0,1,2,3,4,5]),
  (18, [0,1,2,3,4,5]),
  (19, [0,1,2,3,4,5]),
  (20, [0,1,2,3,4,5]),
  (21, [0,1,2,3,4,5]),
  (22, [0,1,2,3,4,5]),
  (23, [0,1,2,3,4,5]),
  (24, [0,1,2,3,4,5]),
  (25, [0,1,2,3,4,5]),
  (26, [0,1,2,3,4,5]),
  (27, [0,1,2,3,4,5]),
  (28, [0,1,2,3,4,5]),
  (29, [0,1,2,3,4,5]),
  (30, [0,1,2,3,4,5]),
  (31, [0,1,2,3,4,5])
]

lemma badXm_cover : allMask 5 (fun xm => (xm == 0) || memL xm Xopts5 ||
    badXmOrders.any (fun p => p.1 == xm && pathOrderB (adj5 xm 0) p.2)) = true := by decide

lemma badXmOrders_valid : badXmOrders.all (fun p =>
    p.2.length == 6 && p.2.Nodup && p.2.all (fun x => x < 6)) = true := by decide

def p5Orders : List (List Nat) := [
  [0,1,2,3,4],
  [0,1,2,3,5],
  [0,1,2,4,5],
  [0,1,2,5,4],
  [0,1,3,2,4],
  [0,1,3,2,5],
  [0,1,4,2,3],
  [0,1,5,2,3],
  [0,3,2,1,4],
  [0,3,2,1,5],
  [1,0,3,2,4],
  [1,0,3,2,5],
  [3,2,0,1,4],
  [3,2,0,1,5],
  [3,2,1,0,4],
  [3,2,1,0,5],
  [3,2,1,4,5],
  [3,2,1,5,4]
]

lemma p5Cheap_cover : allMask 12 (fun em => !hasP5Cheap em ||
    p5Orders.any (fun o => pathOrderB (adj4 em) o)) = true := by decide

lemma p5Orders_valid : p5Orders.all (fun o =>
    o.length == 5 && o.Nodup && o.all (fun x => x < 6)) = true := by decide

lemma order_of_badXm {xm : Nat} (hxm : xm < 32) (h0 : xm ≠ 0)
    (hnot : xm ∉ Xopts5) :
    exists o : List Nat, o.length = 6 ∧ o.Nodup ∧ (forall x, x ∈ o -> x < 6) ∧
      pathOrderB (adj5 xm 0) o = true := by
  have h1 := allMask_true badXm_cover hxm
  have hm0 : (xm == 0) = false := by simp [h0]
  have hmx : memL xm Xopts5 = false := by
    cases h : memL xm Xopts5 with
    | false => rfl
    | true => exact absurd (memL_spec h) hnot
  simp only [hm0, hmx, Bool.false_or] at h1
  obtain ⟨p, hp_mem, hp_ok⟩ := List.any_eq_true.mp h1
  have hpv := (List.all_eq_true.mp badXmOrders_valid) p hp_mem
  simp only [Bool.and_eq_true, beq_iff_eq] at hpv
  obtain ⟨⟨hlen, hnd0⟩, hall⟩ := hpv
  have hnd : p.2.Nodup := of_decide_eq_true hnd0
  have hlt : forall x, x ∈ p.2 -> x < 6 := by
    intro x hx; exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)
  simp only [Bool.and_eq_true, beq_iff_eq] at hp_ok
  obtain ⟨hxeq, hpath⟩ := hp_ok
  refine ⟨p.2, ?_, hnd, hlt, ?_⟩
  · exact hlen
  · exact hpath

lemma order_of_hasP5Cheap {em : Nat} (hem : em < 4096)
    (hcheap : hasP5Cheap em = true) :
    exists o : List Nat, o.length = 5 ∧ o.Nodup ∧ (forall x, x ∈ o -> x < 6) ∧
      pathOrderB (adj4 em) o = true := by
  have h1 := allMask_true p5Cheap_cover hem
  simp only [hcheap, Bool.not_true, Bool.false_or] at h1
  obtain ⟨o, ho_mem, ho_ok⟩ := List.any_eq_true.mp h1
  have hov := (List.all_eq_true.mp p5Orders_valid) o ho_mem
  simp only [Bool.and_eq_true, beq_iff_eq] at hov
  obtain ⟨⟨hlen, hnd0⟩, hall⟩ := hov
  have hnd : o.Nodup := of_decide_eq_true hnd0
  have hlt : forall x, x ∈ o -> x < 6 := by
    intro x hx; exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)
  exact ⟨o, by simpa using hlen, hnd, hlt, ho_ok⟩

lemma hasBit_zero (i : Nat) : hasBit 0 i = false := by
  rw [hasBit_eq_testBit]
  simp

lemma adj5_zero_imp {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} {xm : Nat}
    (hp01 : G.Adj (c ⟨0, by decide⟩) (c ⟨1, by decide⟩))
    (hp12 : G.Adj (c ⟨1, by decide⟩) (c ⟨2, by decide⟩))
    (hp23 : G.Adj (c ⟨2, by decide⟩) (c ⟨3, by decide⟩))
    (hp34 : G.Adj (c ⟨3, by decide⟩) (c ⟨4, by decide⟩))
    (hx0 : (hasBit xm 0 = true) ↔ G.Adj (c ⟨5, by decide⟩) (c ⟨0, by decide⟩))
    (hx1 : (hasBit xm 1 = true) ↔ G.Adj (c ⟨5, by decide⟩) (c ⟨1, by decide⟩))
    (hx2 : (hasBit xm 2 = true) ↔ G.Adj (c ⟨5, by decide⟩) (c ⟨2, by decide⟩))
    (hx3 : (hasBit xm 3 = true) ↔ G.Adj (c ⟨5, by decide⟩) (c ⟨3, by decide⟩))
    (hx4 : (hasBit xm 4 = true) ↔ G.Adj (c ⟨5, by decide⟩) (c ⟨4, by decide⟩))
    : forall (u v : Nat) (hu : u < 6) (hv : v < 6),
      adj5 xm 0 u v = true -> G.Adj (c ⟨u, hu⟩) (c ⟨v, hv⟩) := by
  intro u v hu hv h
  have hp10 : G.Adj (c ⟨1, by decide⟩) (c ⟨0, by decide⟩) := hp01.symm
  have hp21 : G.Adj (c ⟨2, by decide⟩) (c ⟨1, by decide⟩) := hp12.symm
  have hp32 : G.Adj (c ⟨3, by decide⟩) (c ⟨2, by decide⟩) := hp23.symm
  have hp43 : G.Adj (c ⟨4, by decide⟩) (c ⟨3, by decide⟩) := hp34.symm
  interval_cases u <;> interval_cases v <;> simp [adj5, hasBit_zero] at h <;>
    first
    | exact False.elim h
    | exact absurd h (by decide)
    | exact hp01 | exact hp10 | exact hp12 | exact hp21
    | exact hp23 | exact hp32 | exact hp34 | exact hp43
    | exact (hx0.mp h) | exact (hx0.mp h).symm
    | exact (hx1.mp h) | exact (hx1.mp h).symm
    | exact (hx2.mp h) | exact (hx2.mp h).symm
    | exact (hx3.mp h) | exact (hx3.mp h).symm
    | exact (hx4.mp h) | exact (hx4.mp h).symm

lemma adj4_true_imp {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} {em : Nat}
    (hp01 : G.Adj (c ⟨0, by decide⟩) (c ⟨1, by decide⟩))
    (hp12 : G.Adj (c ⟨1, by decide⟩) (c ⟨2, by decide⟩))
    (hp23 : G.Adj (c ⟨2, by decide⟩) (c ⟨3, by decide⟩))
    (h0 : (hasBit em 0 = true) ↔ G.Adj (c ⟨0, by decide⟩) (c ⟨2, by decide⟩))
    (h1 : (hasBit em 1 = true) ↔ G.Adj (c ⟨0, by decide⟩) (c ⟨3, by decide⟩))
    (h2 : (hasBit em 2 = true) ↔ G.Adj (c ⟨0, by decide⟩) (c ⟨4, by decide⟩))
    (h3 : (hasBit em 3 = true) ↔ G.Adj (c ⟨0, by decide⟩) (c ⟨5, by decide⟩))
    (h4 : (hasBit em 4 = true) ↔ G.Adj (c ⟨1, by decide⟩) (c ⟨3, by decide⟩))
    (h5 : (hasBit em 5 = true) ↔ G.Adj (c ⟨1, by decide⟩) (c ⟨4, by decide⟩))
    (h6 : (hasBit em 6 = true) ↔ G.Adj (c ⟨1, by decide⟩) (c ⟨5, by decide⟩))
    (h7 : (hasBit em 7 = true) ↔ G.Adj (c ⟨2, by decide⟩) (c ⟨4, by decide⟩))
    (h8 : (hasBit em 8 = true) ↔ G.Adj (c ⟨2, by decide⟩) (c ⟨5, by decide⟩))
    (h9 : (hasBit em 9 = true) ↔ G.Adj (c ⟨3, by decide⟩) (c ⟨4, by decide⟩))
    (h10 : (hasBit em 10 = true) ↔ G.Adj (c ⟨3, by decide⟩) (c ⟨5, by decide⟩))
    (h11 : (hasBit em 11 = true) ↔ G.Adj (c ⟨4, by decide⟩) (c ⟨5, by decide⟩))
    : forall (u v : Nat) (hu : u < 6) (hv : v < 6),
      adj4 em u v = true -> G.Adj (c ⟨u, hu⟩) (c ⟨v, hv⟩) := by
  intro u v hu hv h
  have hp10 : G.Adj (c ⟨1, by decide⟩) (c ⟨0, by decide⟩) := hp01.symm
  have hp21 : G.Adj (c ⟨2, by decide⟩) (c ⟨1, by decide⟩) := hp12.symm
  have hp32 : G.Adj (c ⟨3, by decide⟩) (c ⟨2, by decide⟩) := hp23.symm
  interval_cases u <;> interval_cases v <;> simp [adj4] at h <;>
    first
    | exact False.elim h
    | exact hp01 | exact hp10 | exact hp12 | exact hp21 | exact hp23 | exact hp32
    | exact (h0.mp h) | exact (h0.mp h).symm
    | exact (h1.mp h) | exact (h1.mp h).symm
    | exact (h2.mp h) | exact (h2.mp h).symm
    | exact (h3.mp h) | exact (h3.mp h).symm
    | exact (h4.mp h) | exact (h4.mp h).symm
    | exact (h5.mp h) | exact (h5.mp h).symm
    | exact (h6.mp h) | exact (h6.mp h).symm
    | exact (h7.mp h) | exact (h7.mp h).symm
    | exact (h8.mp h) | exact (h8.mp h).symm
    | exact (h9.mp h) | exact (h9.mp h).symm
    | exact (h10.mp h) | exact (h10.mp h).symm
    | exact (h11.mp h) | exact (h11.mp h).symm

lemma no_isolated_of_isConnectedSet {G : SimpleGraph V} {K : Finset V}
    (hconn : IsConnectedSet G K) {x y : V} (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y) :
    exists z, z ∈ K ∧ G.Adj x z := by
  obtain ⟨p, hp⟩ := hconn.2 x hx y hy
  cases p with
  | nil => exact absurd rfl hxy
  | cons hadj rest =>
      refine ⟨_, hp _ ?_, hadj⟩
      simp [SimpleGraph.Walk.support_cons]

lemma hamMask_false_of_max4 {H : Type*} [Fintype H] [DecidableEq H]
    {G_H : SimpleGraph H} [DecidableRel G_H.Adj]
    (hcardH : Fintype.card H = 6) (p : Nat) (v : Fin 6 -> H)
    (hv : Function.Injective v)
    (hK : forall (u w : Nat) (hu : u < 6) (hw : w < 6),
      (hasBit (nbK p u) w = true) ↔ G_H.Adj (v ⟨u, by omega⟩) (v ⟨w, by omega⟩))
    (hmax : forall k : Nat, PathVec G_H k -> k <= 4) :
    hamMask (nbK p) 63 = false := by
  unfold hamMask
  cases hfind : findHam (nbK p) 63 with
  | none => rfl
  | some l =>
      exfalso
      have hnb : forall i j : Fin 6,
          (((nbK p i.1 >>> j.1) &&& 1 : Nat) = 1) ↔ G_H.Adj (v i) (v j) := by
        intro i j
        rw [shift_and_one_eq_one_iff]
        simpa using hK i.1 j.1 i.isLt j.isLt
      have hbits : forall x, x < 6 -> hasBit 63 x = true := by
        intro x hx; interval_cases x <;> decide
      have hsmall : 63 < 2 ^ 6 := by decide
      obtain ⟨P, _⟩ := pathVec_of_findHam_all G_H 6 (by omega) (by omega) v hv
        (by omega) (nbK p) hnb 63 hbits hsmall l hfind
      have := hmax 5 P
      omega

def colorAt (G : SimpleGraph V) [DecidableRel G.Adj] (c : Fin 6 -> V) (a b : V) (v : Fin 6) : Nat :=
  (if G.Adj (c v) a then 1 else 0) + (if G.Adj (c v) b then 2 else 0)

lemma colorAt_lt (G : SimpleGraph V) [DecidableRel G.Adj] (c : Fin 6 -> V) (a b : V) (v : Fin 6) :
    colorAt G c a b v < 4 := by
  unfold colorAt
  split_ifs <;> omega

lemma colorAt_inA (G : SimpleGraph V) [DecidableRel G.Adj] (c : Fin 6 -> V) (a b : V) (v : Fin 6) :
    (inA1 (colorAt G c a b v) = true) ↔ G.Adj (c v) a := by
  unfold colorAt inA1
  by_cases ha : G.Adj (c v) a <;> by_cases hb : G.Adj (c v) b <;> simp [ha, hb]

lemma colorAt_inB (G : SimpleGraph V) [DecidableRel G.Adj] (c : Fin 6 -> V) (a b : V) (v : Fin 6) :
    (inB1 (colorAt G c a b v) = true) ↔ G.Adj (c v) b := by
  unfold colorAt inB1
  by_cases ha : G.Adj (c v) a <;> by_cases hb : G.Adj (c v) b <;> simp [ha, hb]

lemma countP_range6_eq_sum (P : Nat -> Bool) :
    (List.range 6).countP P = ∑ w : Fin 6, (if P w.1 = true then (1:Nat) else 0) := by
  simp only [Fin.sum_univ_succ]
  simp [List.range_succ, List.countP_cons]
  ring_nf

lemma sum6_expand (f : Fin 6 -> Nat) :
    (∑ w : Fin 6, f w) = f ⟨0,by decide⟩ + f ⟨1,by decide⟩ + f ⟨2,by decide⟩ +
      f ⟨3,by decide⟩ + f ⟨4,by decide⟩ + f ⟨5,by decide⟩ := by
  simp [Fin.sum_univ_succ]
  ring

lemma sum9_expand (f : Fin 9 -> Nat) :
    (∑ w : Fin 9, f w) = f ⟨0,by decide⟩ + f ⟨1,by decide⟩ + f ⟨2,by decide⟩ +
      f ⟨3,by decide⟩ + f ⟨4,by decide⟩ + f ⟨5,by decide⟩ + f ⟨6,by decide⟩ +
      f ⟨7,by decide⟩ + f ⟨8,by decide⟩ := by
  simp [Fin.sum_univ_succ]
  ring

lemma degree_sum_fin9 {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : Fin 6 -> V) (a b z : V) (hcard9 : Fintype.card V = 9)
    (he : Function.Injective (mkE c a b z)) (x : V) :
    G.degree x = ∑ i : Fin 9, (if G.Adj x (mkE c a b z i) then (1:Nat) else 0) := by
  have hsurj := mkE_surjective c a b z hcard9 he
  rw [← G.card_neighborFinset_eq_degree]
  have hfilter : G.neighborFinset x =
      ((Finset.univ : Finset (Fin 9)).filter
        (fun i : Fin 9 => G.Adj x (mkE c a b z i))).image (mkE c a b z) := by
    ext y
    simp only [G.mem_neighborFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hy
      obtain ⟨i, rfl⟩ := hsurj y
      exact ⟨i, hy, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact hi
  rw [hfilter, Finset.card_image_of_injective _ he, Finset.card_eq_sum_ones, Finset.sum_filter]

lemma degK_eq_six {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : Fin 6 -> V} {p v : Nat} (hv : v < 6)
    (hKrow : forall (w : Nat) (hw : w < 6),
      (hasBit (nbK p v) w = true) ↔ G.Adj (c ⟨v, hv⟩) (c ⟨w, by omega⟩)) :
    degK p v = (if G.Adj (c ⟨v,hv⟩) (c ⟨0,by decide⟩) then (1:Nat) else 0) +
      (if G.Adj (c ⟨v,hv⟩) (c ⟨1,by decide⟩) then 1 else 0) +
      (if G.Adj (c ⟨v,hv⟩) (c ⟨2,by decide⟩) then 1 else 0) +
      (if G.Adj (c ⟨v,hv⟩) (c ⟨3,by decide⟩) then 1 else 0) +
      (if G.Adj (c ⟨v,hv⟩) (c ⟨4,by decide⟩) then 1 else 0) +
      (if G.Adj (c ⟨v,hv⟩) (c ⟨5,by decide⟩) then 1 else 0) := by
  unfold degK
  rw [countP_range6_eq_sum]
  have hsum : (∑ w : Fin 6, (if hasBit (nbK p v) w.1 = true then (1:Nat) else 0)) =
      (∑ w : Fin 6, (if G.Adj (c ⟨v,hv⟩) (c w) then (1:Nat) else 0)) := by
    apply Finset.sum_congr rfl
    intro w hw
    have h := hKrow w.1 w.isLt
    by_cases hA : G.Adj (c ⟨v,hv⟩) (c w)
    · have hb : hasBit (nbK p v) w.1 = true := h.mpr (by simpa using hA)
      simp [hb, hA]
    · have hb : hasBit (nbK p v) w.1 = false := by
        cases hval : hasBit (nbK p v) w.1 with
        | false => rfl
        | true => exact absurd (h.mp hval) hA
      simp [hb, hA]
  rw [hsum]
  exact sum6_expand (fun w : Fin 6 => if G.Adj (c ⟨v,hv⟩) (c w) then (1:Nat) else 0)

lemma degree_color_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : Nat) (c : Fin 6 -> V) (a b z : V) (hcard9 : Fintype.card V = 9)
    (he : Function.Injective (mkE c a b z)) (v : Fin 6)
    (hKrow : forall (w : Nat) (hw : w < 6),
      (hasBit (nbK p v.1) w = true) ↔ G.Adj (c v) (c ⟨w, by omega⟩))
    (hvz : ¬ G.Adj (c v) z) :
    G.degree (c v) = degK p v.1 +
      (if G.Adj (c v) a then 1 else 0) + (if G.Adj (c v) b then 1 else 0) := by
  rw [degree_sum_fin9 c a b z hcard9 he (c v)]
  rw [sum9_expand (fun i : Fin 9 => if G.Adj (c v) (mkE c a b z i) then (1:Nat) else 0)]
  rw [degK_eq_six (p := p) (c := c) (v := v.1) v.isLt hKrow]
  simp [mkE, hvz]
  ring

lemma cntA_color_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : Fin 6 -> V) (a b : V) :
    cntA (colorAt G c a b ⟨0,by decide⟩) (colorAt G c a b ⟨1,by decide⟩)
      (colorAt G c a b ⟨2,by decide⟩) (colorAt G c a b ⟨3,by decide⟩)
      (colorAt G c a b ⟨4,by decide⟩) (colorAt G c a b ⟨5,by decide⟩)
      = (if G.Adj a (c 0) then (1:Nat) else 0) +
        (if G.Adj a (c 1) then 1 else 0) +
        (if G.Adj a (c 2) then 1 else 0) +
        (if G.Adj a (c 3) then 1 else 0) +
        (if G.Adj a (c 4) then 1 else 0) +
        (if G.Adj a (c 5) then 1 else 0) := by
  have hterm : forall (i : Fin 6),
      (if inA1 (colorAt G c a b i) then (1:Nat) else 0) =
        (if G.Adj a (c i) then (1:Nat) else 0) := by
    intro i
    by_cases hA : G.Adj a (c i)
    · have hin : inA1 (colorAt G c a b i) = true := (colorAt_inA G c a b i).mpr hA.symm
      simp [hin, hA]
    · have hin : inA1 (colorAt G c a b i) = false := by
        cases hval : inA1 (colorAt G c a b i) with
        | false => rfl
        | true => exact absurd ((colorAt_inA G c a b i).mp hval).symm hA
      simp [hin, hA]
  unfold cntA
  simp only [hterm]
  rfl

lemma cntB_color_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : Fin 6 -> V) (a b : V) :
    cntB (colorAt G c a b ⟨0,by decide⟩) (colorAt G c a b ⟨1,by decide⟩)
      (colorAt G c a b ⟨2,by decide⟩) (colorAt G c a b ⟨3,by decide⟩)
      (colorAt G c a b ⟨4,by decide⟩) (colorAt G c a b ⟨5,by decide⟩)
      = (if G.Adj b (c 0) then (1:Nat) else 0) +
        (if G.Adj b (c 1) then 1 else 0) +
        (if G.Adj b (c 2) then 1 else 0) +
        (if G.Adj b (c 3) then 1 else 0) +
        (if G.Adj b (c 4) then 1 else 0) +
        (if G.Adj b (c 5) then 1 else 0) := by
  have hterm : forall (i : Fin 6),
      (if inB1 (colorAt G c a b i) then (1:Nat) else 0) =
        (if G.Adj b (c i) then (1:Nat) else 0) := by
    intro i
    by_cases hA : G.Adj b (c i)
    · have hin : inB1 (colorAt G c a b i) = true := (colorAt_inB G c a b i).mpr hA.symm
      simp [hin, hA]
    · have hin : inB1 (colorAt G c a b i) = false := by
        cases hval : inB1 (colorAt G c a b i) with
        | false => rfl
        | true => exact absurd ((colorAt_inB G c a b i).mp hval).symm hA
      simp [hin, hA]
  unfold cntB
  simp only [hterm]
  rfl

lemma degree_a_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : Fin 6 -> V) (a b z : V) (hcard9 : Fintype.card V = 9)
    (he : Function.Injective (mkE c a b z))
    (hza : G.Adj z a) :
    G.degree a = cntA (colorAt G c a b ⟨0,by decide⟩) (colorAt G c a b ⟨1,by decide⟩)
      (colorAt G c a b ⟨2,by decide⟩) (colorAt G c a b ⟨3,by decide⟩)
      (colorAt G c a b ⟨4,by decide⟩) (colorAt G c a b ⟨5,by decide⟩)
      + (if G.Adj a b then 1 else 0) + 1 := by
  rw [degree_sum_fin9 c a b z hcard9 he a]
  rw [sum9_expand (fun i : Fin 9 => if G.Adj a (mkE c a b z i) then (1:Nat) else 0)]
  simp [mkE]
  rw [← cntA_color_eq (G := G) c a b]
  simp [G.loopless.irrefl, hza.symm]

lemma degree_b_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : Fin 6 -> V) (a b z : V) (hcard9 : Fintype.card V = 9)
    (he : Function.Injective (mkE c a b z))
    (hzb : G.Adj z b) :
    G.degree b = cntB (colorAt G c a b ⟨0,by decide⟩) (colorAt G c a b ⟨1,by decide⟩)
      (colorAt G c a b ⟨2,by decide⟩) (colorAt G c a b ⟨3,by decide⟩)
      (colorAt G c a b ⟨4,by decide⟩) (colorAt G c a b ⟨5,by decide⟩)
      + (if G.Adj b a then 1 else 0) + 1 := by
  rw [degree_sum_fin9 c a b z hcard9 he b]
  rw [sum9_expand (fun i : Fin 9 => if G.Adj b (mkE c a b z i) then (1:Nat) else 0)]
  simp [mkE]
  rw [← cntB_color_eq (G := G) c a b]
  simp [G.loopless.irrefl, hzb.symm]

lemma sAt_colorAt (G : SimpleGraph V) [DecidableRel G.Adj] (c : Fin 6 -> V) (a b : V)
    (v : Nat) (hv : v < 6) :
    sAt (colorAt G c a b ⟨0,by decide⟩) (colorAt G c a b ⟨1,by decide⟩)
      (colorAt G c a b ⟨2,by decide⟩) (colorAt G c a b ⟨3,by decide⟩)
      (colorAt G c a b ⟨4,by decide⟩) (colorAt G c a b ⟨5,by decide⟩) v =
    colorAt G c a b ⟨v, hv⟩ := by
  interval_cases v <;> simp [sAt]

lemma color_weight_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : Fin 6 -> V) (a b : V) (v : Fin 6) :
    (if inA1 (colorAt G c a b v) then (1:Nat) else 0) +
      (if inB1 (colorAt G c a b v) then 1 else 0) =
    (if G.Adj (c v) a then (1:Nat) else 0) +
      (if G.Adj (c v) b then 1 else 0) := by
  by_cases ha : G.Adj (c v) a <;> by_cases hb : G.Adj (c v) b
  · have h1 : inA1 (colorAt G c a b v) = true := (colorAt_inA G c a b v).mpr ha
    have h2 : inB1 (colorAt G c a b v) = true := (colorAt_inB G c a b v).mpr hb
    simp [h1, h2, ha, hb]
  · have h1 : inA1 (colorAt G c a b v) = true := (colorAt_inA G c a b v).mpr ha
    have h2 : inB1 (colorAt G c a b v) = false := by
        cases hval : inB1 (colorAt G c a b v) with
        | false => rfl
        | true => exact absurd ((colorAt_inB G c a b v).mp hval) hb
    simp [h1, h2, ha, hb]
  · have h1 : inA1 (colorAt G c a b v) = false := by
        cases hval : inA1 (colorAt G c a b v) with
        | false => rfl
        | true => exact absurd ((colorAt_inA G c a b v).mp hval) ha
    have h2 : inB1 (colorAt G c a b v) = true := (colorAt_inB G c a b v).mpr hb
    simp [h1, h2, ha, hb]
  · have h1 : inA1 (colorAt G c a b v) = false := by
        cases hval : inA1 (colorAt G c a b v) with
        | false => rfl
        | true => exact absurd ((colorAt_inA G c a b v).mp hval) ha
    have h2 : inB1 (colorAt G c a b v) = false := by
        cases hval : inB1 (colorAt G c a b v) with
        | false => rfl
        | true => exact absurd ((colorAt_inB G c a b v).mp hval) hb
    simp [h1, h2, ha, hb]

lemma if_adj_symm (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) :
    (if G.Adj b a then (1:Nat) else 0) = (if G.Adj a b then (1:Nat) else 0) := by
  by_cases h : G.Adj a b
  · have h' : G.Adj b a := h.symm
    simp [h, h']
  · have h' : ¬ G.Adj b a := fun hh => h hh.symm
    simp [h, h']

lemma color_mem_allowed {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : Nat) (c : Fin 6 -> V) (a b z : V) (hcard9 : Fintype.card V = 9)
    (he : Function.Injective (mkE c a b z)) (v : Fin 6)
    (hrest : forall w : V, w ≠ z -> 3 <= G.degree w)
    (hKrow : forall (w : Nat) (hw : w < 6),
      (hasBit (nbK p v.1) w = true) ↔ G.Adj (c v) (c ⟨w, by omega⟩))
    (hvz : ¬ G.Adj (c v) z) (hcvz : c v ≠ z) :
    colorAt G c a b v ∈ allowedCodes (degK p v.1) := by
  have hdeg := degree_color_eq p c a b z hcard9 he v hKrow hvz
  have h3 := hrest (c v) hcvz
  have hw := color_weight_eq G c a b v
  have h3' : 3 <= degK p v.1 + (if inA1 (colorAt G c a b v) then 1 else 0) +
      (if inB1 (colorAt G c a b v) then 1 else 0) := by
    omega
  exact allowedCode_of_deg (colorAt_lt G c a b v) h3'

lemma hE_of_coords {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : Nat) (c : Fin 6 -> V) (a b z : V)
    (hK : forall (u w : Nat) (hu : u < 6) (hw : w < 6),
      (hasBit (nbK p u) w = true) ↔ G.Adj (c ⟨u, by omega⟩) (c ⟨w, by omega⟩))
    (hza : G.Adj z a) (hzb : G.Adj z b)
    (hnoKz : forall v : Fin 6, ¬ G.Adj (c v) z)
    (hAB : (if G.Adj a b then (1:Nat) else 0) = 1 ↔ G.Adj a b) :
    let s0 := colorAt G c a b ⟨0,by decide⟩
    let s1 := colorAt G c a b ⟨1,by decide⟩
    let s2 := colorAt G c a b ⟨2,by decide⟩
    let s3 := colorAt G c a b ⟨3,by decide⟩
    let s4 := colorAt G c a b ⟨4,by decide⟩
    let s5 := colorAt G c a b ⟨5,by decide⟩
    forall (u v : Nat) (hu : u < 9) (hv : v < 9),
      (edgeGd p s0 s1 s2 s3 s4 s5 (if G.Adj a b then 1 else 0) u v = true) ↔
        G.Adj (mkE c a b z ⟨u,hu⟩) (mkE c a b z ⟨v,hv⟩) := by
  intro s0 s1 s2 s3 s4 s5
  have hAv : forall (v : Nat) (hv : v < 6),
      (inAv s0 s1 s2 s3 s4 s5 v = true) ↔ G.Adj a (c ⟨v,by omega⟩) := by
    intro v hv
    have hs : sAt s0 s1 s2 s3 s4 s5 v = colorAt G c a b ⟨v,by omega⟩ := by
      simpa [s0,s1,s2,s3,s4,s5] using sAt_colorAt G c a b v hv
    rw [inAv, hs]
    constructor
    · intro h; exact ((colorAt_inA G c a b ⟨v,by omega⟩).mp h).symm
    · intro h; exact (colorAt_inA G c a b ⟨v,by omega⟩).mpr h.symm
  have hBv : forall (v : Nat) (hv : v < 6),
      (inBv s0 s1 s2 s3 s4 s5 v = true) ↔ G.Adj b (c ⟨v,by omega⟩) := by
    intro v hv
    have hs : sAt s0 s1 s2 s3 s4 s5 v = colorAt G c a b ⟨v,by omega⟩ := by
      simpa [s0,s1,s2,s3,s4,s5] using sAt_colorAt G c a b v hv
    rw [inBv, hs]
    constructor
    · intro h; exact ((colorAt_inB G c a b ⟨v,by omega⟩).mp h).symm
    · intro h; exact (colorAt_inB G c a b ⟨v,by omega⟩).mpr h.symm
  have hKz' : forall (v : Nat) (hv : v < 6), ¬ G.Adj (c ⟨v,by omega⟩) z :=
    fun v hv => hnoKz ⟨v,hv⟩
  have hab : ((if G.Adj a b then (1:Nat) else 0) = 1) ↔ G.Adj a b := hAB
  exact edgeGd_iff_mkE p s0 s1 s2 s3 s4 s5 (if G.Adj a b then (1:Nat) else 0)
    hK hAv hBv hab hza hzb hKz'


lemma hAB_if (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) :
    ((if G.Adj a b then (1:Nat) else 0) = 1) ↔ G.Adj a b := by
  by_cases h : G.Adj a b <;> simp [h]

lemma missZ_of_pat4 {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b z : V} (hcard9 : Fintype.card V = 9)
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (hza : G.Adj z a) (hzb : G.Adj z b)
    (hrest : forall w : V, w ≠ z -> 3 <= G.degree w)
    (hntr : ¬ IsTraceable G)
    (c : Fin 6 -> V) (hc : Function.Injective c)
    (hc_def : forall v : Fin 6, c v ≠ a ∧ c v ≠ b ∧ c v ≠ z)
    (hnoKz : forall v : Fin 6, ¬ G.Adj (c v) z)
    (p : Nat) (hp : p ∈ pats4)
    (hK : forall (u w : Nat) (hu : u < 6) (hw : w < 6),
      (hasBit (nbK p u) w = true) ↔ G.Adj (c ⟨u, by omega⟩) (c ⟨w, by omega⟩)) :
    exists D : Finset V, MissZCds G z D := by
  let s0 := colorAt G c a b ⟨0,by decide⟩
  let s1 := colorAt G c a b ⟨1,by decide⟩
  let s2 := colorAt G c a b ⟨2,by decide⟩
  let s3 := colorAt G c a b ⟨3,by decide⟩
  let s4 := colorAt G c a b ⟨4,by decide⟩
  let s5 := colorAt G c a b ⟨5,by decide⟩
  let ab := if G.Adj a b then 1 else 0
  have hca : forall i, c i ≠ a := fun i => (hc_def i).1
  have hcb : forall i, c i ≠ b := fun i => (hc_def i).2.1
  have hcz : forall i, c i ≠ z := fun i => (hc_def i).2.2
  have he : Function.Injective (mkE c a b z) :=
    mkE_injective c a b z hc hca hcb hcz hab haz hbz
  have hesurj : Function.Surjective (mkE c a b z) :=
    mkE_surjective c a b z hcard9 he
  have hE0 := hE_of_coords p c a b z hK hza hzb hnoKz (hAB_if G a b)
  have hE : forall (u v : Nat) (hu : u < 9) (hv : v < 9),
      (edgeGd p s0 s1 s2 s3 s4 s5 ab u v = true) ↔
        G.Adj (mkE c a b z ⟨u,hu⟩) (mkE c a b z ⟨v,hv⟩) := by
    intro u v hu hv
    have := hE0 u v hu hv
    simpa [s0,s1,s2,s3,s4,s5,ab] using this
  have hslt : forall v, v < 6 -> sAt s0 s1 s2 s3 s4 s5 v < 4 := by
    intro v hv
    have hs : sAt s0 s1 s2 s3 s4 s5 v = colorAt G c a b ⟨v,hv⟩ := by
      simpa [s0,s1,s2,s3,s4,s5] using sAt_colorAt G c a b v hv
    rw [hs]
    exact colorAt_lt G c a b _
  have hrow : forall (v : Fin 6) (w : Nat) (hw : w < 6),
      (hasBit (nbK p v.1) w = true) ↔ G.Adj (c v) (c ⟨w, by omega⟩) := by
    intro v w hw
    have := hK v.1 w v.isLt hw
    simpa using this
  have hmem0 : s0 ∈ allowedCodes (degK p 0) := by
    have := color_mem_allowed p c a b z hcard9 he ⟨0,by decide⟩ hrest (hrow ⟨0,by decide⟩)
      (hnoKz ⟨0,by decide⟩) (hcz ⟨0,by decide⟩)
    simpa [s0] using this
  have hmem1 : s1 ∈ allowedCodes (degK p 1) := by
    have := color_mem_allowed p c a b z hcard9 he ⟨1,by decide⟩ hrest (hrow ⟨1,by decide⟩)
      (hnoKz ⟨1,by decide⟩) (hcz ⟨1,by decide⟩)
    simpa [s1] using this
  have hmem2 : s2 ∈ allowedCodes (degK p 2) := by
    have := color_mem_allowed p c a b z hcard9 he ⟨2,by decide⟩ hrest (hrow ⟨2,by decide⟩)
      (hnoKz ⟨2,by decide⟩) (hcz ⟨2,by decide⟩)
    simpa [s2] using this
  have hmem3 : s3 ∈ allowedCodes (degK p 3) := by
    have := color_mem_allowed p c a b z hcard9 he ⟨3,by decide⟩ hrest (hrow ⟨3,by decide⟩)
      (hnoKz ⟨3,by decide⟩) (hcz ⟨3,by decide⟩)
    simpa [s3] using this
  have hmem4 : s4 ∈ allowedCodes (degK p 4) := by
    have := color_mem_allowed p c a b z hcard9 he ⟨4,by decide⟩ hrest (hrow ⟨4,by decide⟩)
      (hnoKz ⟨4,by decide⟩) (hcz ⟨4,by decide⟩)
    simpa [s4] using this
  have hmem5 : s5 ∈ allowedCodes (degK p 5) := by
    have := color_mem_allowed p c a b z hcard9 he ⟨5,by decide⟩ hrest (hrow ⟨5,by decide⟩)
      (hnoKz ⟨5,by decide⟩) (hcz ⟨5,by decide⟩)
    simpa [s5] using this
  have hok := okDigits4_of_mem hp hmem0 hmem1 hmem2 hmem3 hmem4 hmem5
  have hdegA := degree_a_eq (G := G) c a b z hcard9 he hza
  have hdegB := degree_b_eq (G := G) c a b z hcard9 he hzb
  have hrestA : 3 <= G.degree a := hrest a (G.ne_of_adj hza.symm)
  have hrestB : 3 <= G.degree b := hrest b (G.ne_of_adj hzb.symm)
  have hcntA : cntA s0 s1 s2 s3 s4 s5 + ab >= 2 := by
    have h1 : cntA s0 s1 s2 s3 s4 s5 = cntA (colorAt G c a b ⟨0,by decide⟩)
        (colorAt G c a b ⟨1,by decide⟩) (colorAt G c a b ⟨2,by decide⟩)
        (colorAt G c a b ⟨3,by decide⟩) (colorAt G c a b ⟨4,by decide⟩)
        (colorAt G c a b ⟨5,by decide⟩) := rfl
    rw [h1]
    have hsym : (if G.Adj b a then (1:Nat) else 0) = ab := by
      simpa [ab] using if_adj_symm G a b
    omega
  have hcntB : cntB s0 s1 s2 s3 s4 s5 + ab >= 2 := by
    have h1 : cntB s0 s1 s2 s3 s4 s5 = cntB (colorAt G c a b ⟨0,by decide⟩)
        (colorAt G c a b ⟨1,by decide⟩) (colorAt G c a b ⟨2,by decide⟩)
        (colorAt G c a b ⟨3,by decide⟩) (colorAt G c a b ⟨4,by decide⟩)
        (colorAt G c a b ⟨5,by decide⟩) := rfl
    rw [h1]
    have hsym : (if G.Adj b a then (1:Nat) else 0) = ab := by
      simpa [ab] using if_adj_symm G a b
    omega
  have hab01 : ab = 0 ∨ ab = 1 := by
    by_cases h : G.Adj a b <;> simp [ab, h]
  have hstate := okState4d_of_okDigitState4 (p := p) (s0 := s0) (s1 := s1) (s2 := s2)
    (s3 := s3) (s4 := s4) (s5 := s5) (ab := ab) hab01 hcntA hcntB hok
  have hcases := okStateDigits4_cases (p := p) (s0 := s0) (s1 := s1) (s2 := s2)
    (s3 := s3) (s4 := s4) (s5 := s5) (ab := ab) hstate
  rcases hcases with hgood | hsimple
  · have hab_enc : (ab = 1) ↔ G.Adj (mkE c a b z ⟨6,by decide⟩) (mkE c a b z ⟨7,by decide⟩) := by
      by_cases h : G.Adj a b
      · simp [ab, h, mkE]
      · have h' : ¬ G.Adj b a := fun hh => h hh.symm
        simp [ab, h, h', mkE]
    have hza_mk : G.Adj (mkE c a b z ⟨8,by decide⟩) (mkE c a b z ⟨6,by decide⟩) := by
      simpa [mkE] using hza
    have hgood' : goodVd p s0 s1 s2 s3 s4 s5 ab = true := hgood
    obtain ⟨D, hD⟩ := missZCds_of_goodVd hcard9 (mkE c a b z) he hesurj p s0 s1 s2 s3 s4 s5 ab
      hslt hE hab_enc hza_mk hgood'
    exact ⟨D, hD⟩
  · have hsimple' : simpleCover4d p s0 s1 s2 s3 s4 s5 ab = true := hsimple
    exact absurd (isTraceable_of_simpleCover4d hcard9 (mkE c a b z) he p s0 s1 s2 s3 s4 s5 ab hE hsimple') hntr

lemma missZ_of_pat5 {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b z : V} (hcard9 : Fintype.card V = 9)
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (hza : G.Adj z a) (hzb : G.Adj z b)
    (hrest : forall w : V, w ≠ z -> 3 <= G.degree w)
    (hntr : ¬ IsTraceable G)
    (htrH : IsTraceable (G.induce {v : V | v ≠ z}))
    (c : Fin 6 -> V) (hc : Function.Injective c)
    (hc_def : forall v : Fin 6, c v ≠ a ∧ c v ≠ b ∧ c v ≠ z)
    (hnoKz : forall v : Fin 6, ¬ G.Adj (c v) z)
    (p : Nat) (hp : p ∈ pats5)
    (hK : forall (u w : Nat) (hu : u < 6) (hw : w < 6),
      (hasBit (nbK p u) w = true) ↔ G.Adj (c ⟨u, by omega⟩) (c ⟨w, by omega⟩)) :
    exists D : Finset V, MissZCds G z D := by
  let s0 := colorAt G c a b ⟨0,by decide⟩
  let s1 := colorAt G c a b ⟨1,by decide⟩
  let s2 := colorAt G c a b ⟨2,by decide⟩
  let s3 := colorAt G c a b ⟨3,by decide⟩
  let s4 := colorAt G c a b ⟨4,by decide⟩
  let s5 := colorAt G c a b ⟨5,by decide⟩
  let ab := if G.Adj a b then 1 else 0
  have hca : forall i, c i ≠ a := fun i => (hc_def i).1
  have hcb : forall i, c i ≠ b := fun i => (hc_def i).2.1
  have hcz : forall i, c i ≠ z := fun i => (hc_def i).2.2
  have he : Function.Injective (mkE c a b z) :=
    mkE_injective c a b z hc hca hcb hcz hab haz hbz
  have hesurj : Function.Surjective (mkE c a b z) :=
    mkE_surjective c a b z hcard9 he
  have hE0 := hE_of_coords p c a b z hK hza hzb hnoKz (hAB_if G a b)
  have hE : forall (u v : Nat) (hu : u < 9) (hv : v < 9),
      (edgeGd p s0 s1 s2 s3 s4 s5 ab u v = true) ↔
        G.Adj (mkE c a b z ⟨u,hu⟩) (mkE c a b z ⟨v,hv⟩) := by
    intro u v hu hv
    have := hE0 u v hu hv
    simpa [s0,s1,s2,s3,s4,s5,ab] using this
  have hslt : forall v, v < 6 -> sAt s0 s1 s2 s3 s4 s5 v < 4 := by
    intro v hv
    have hs : sAt s0 s1 s2 s3 s4 s5 v = colorAt G c a b ⟨v,hv⟩ := by
      simpa [s0,s1,s2,s3,s4,s5] using sAt_colorAt G c a b v hv
    rw [hs]
    exact colorAt_lt G c a b _
  have hrow : forall (v : Fin 6) (w : Nat) (hw : w < 6),
      (hasBit (nbK p v.1) w = true) ↔ G.Adj (c v) (c ⟨w, by omega⟩) := by
    intro v w hw
    have := hK v.1 w v.isLt hw
    simpa using this
  have hmem0 : s0 ∈ allowedCodes (degK p 0) := by
    have := color_mem_allowed p c a b z hcard9 he ⟨0,by decide⟩ hrest (hrow ⟨0,by decide⟩)
      (hnoKz ⟨0,by decide⟩) (hcz ⟨0,by decide⟩)
    simpa [s0] using this
  have hmem1 : s1 ∈ allowedCodes (degK p 1) := by
    have := color_mem_allowed p c a b z hcard9 he ⟨1,by decide⟩ hrest (hrow ⟨1,by decide⟩)
      (hnoKz ⟨1,by decide⟩) (hcz ⟨1,by decide⟩)
    simpa [s1] using this
  have hmem2 : s2 ∈ allowedCodes (degK p 2) := by
    have := color_mem_allowed p c a b z hcard9 he ⟨2,by decide⟩ hrest (hrow ⟨2,by decide⟩)
      (hnoKz ⟨2,by decide⟩) (hcz ⟨2,by decide⟩)
    simpa [s2] using this
  have hmem3 : s3 ∈ allowedCodes (degK p 3) := by
    have := color_mem_allowed p c a b z hcard9 he ⟨3,by decide⟩ hrest (hrow ⟨3,by decide⟩)
      (hnoKz ⟨3,by decide⟩) (hcz ⟨3,by decide⟩)
    simpa [s3] using this
  have hmem4 : s4 ∈ allowedCodes (degK p 4) := by
    have := color_mem_allowed p c a b z hcard9 he ⟨4,by decide⟩ hrest (hrow ⟨4,by decide⟩)
      (hnoKz ⟨4,by decide⟩) (hcz ⟨4,by decide⟩)
    simpa [s4] using this
  have hmem5 : s5 ∈ allowedCodes (degK p 5) := by
    have := color_mem_allowed p c a b z hcard9 he ⟨5,by decide⟩ hrest (hrow ⟨5,by decide⟩)
      (hnoKz ⟨5,by decide⟩) (hcz ⟨5,by decide⟩)
    simpa [s5] using this
  have hok := okDigits5_of_mem hp hmem0 hmem1 hmem2 hmem3 hmem4 hmem5
  have hdegA := degree_a_eq (G := G) c a b z hcard9 he hza
  have hdegB := degree_b_eq (G := G) c a b z hcard9 he hzb
  have hrestA : 3 <= G.degree a := hrest a (G.ne_of_adj hza.symm)
  have hrestB : 3 <= G.degree b := hrest b (G.ne_of_adj hzb.symm)
  have hcntA : cntA s0 s1 s2 s3 s4 s5 + ab >= 2 := by
    have h1 : cntA s0 s1 s2 s3 s4 s5 = cntA (colorAt G c a b ⟨0,by decide⟩)
        (colorAt G c a b ⟨1,by decide⟩) (colorAt G c a b ⟨2,by decide⟩)
        (colorAt G c a b ⟨3,by decide⟩) (colorAt G c a b ⟨4,by decide⟩)
        (colorAt G c a b ⟨5,by decide⟩) := rfl
    rw [h1]
    have hsym : (if G.Adj b a then (1:Nat) else 0) = ab := by
      simpa [ab] using if_adj_symm G a b
    omega
  have hcntB : cntB s0 s1 s2 s3 s4 s5 + ab >= 2 := by
    have h1 : cntB s0 s1 s2 s3 s4 s5 = cntB (colorAt G c a b ⟨0,by decide⟩)
        (colorAt G c a b ⟨1,by decide⟩) (colorAt G c a b ⟨2,by decide⟩)
        (colorAt G c a b ⟨3,by decide⟩) (colorAt G c a b ⟨4,by decide⟩)
        (colorAt G c a b ⟨5,by decide⟩) := rfl
    rw [h1]
    have hsym : (if G.Adj b a then (1:Nat) else 0) = ab := by
      simpa [ab] using if_adj_symm G a b
    omega
  have hab01 : ab = 0 ∨ ab = 1 := by
    by_cases h : G.Adj a b <;> simp [ab, h]
  have hstate := okState5d_of_okDigitState (p := p) (s0 := s0) (s1 := s1) (s2 := s2)
    (s3 := s3) (s4 := s4) (s5 := s5) (ab := ab) hab01 hcntA hcntB hok
  have hcases := okStateDigits_cases (p := p) (s0 := s0) (s1 := s1) (s2 := s2)
    (s3 := s3) (s4 := s4) (s5 := s5) (ab := ab) hstate
  rcases hcases with hgood | hsimple | hindep
  · have hab_enc : (ab = 1) ↔ G.Adj (mkE c a b z ⟨6,by decide⟩) (mkE c a b z ⟨7,by decide⟩) := by
      by_cases h : G.Adj a b
      · simp [ab, h, mkE]
      · have h' : ¬ G.Adj b a := fun hh => h hh.symm
        simp [ab, h, h', mkE]
    have hza_mk : G.Adj (mkE c a b z ⟨8,by decide⟩) (mkE c a b z ⟨6,by decide⟩) := by
      simpa [mkE] using hza
    have hgood' : goodVd p s0 s1 s2 s3 s4 s5 ab = true := hgood
    obtain ⟨D, hD⟩ := missZCds_of_goodVd hcard9 (mkE c a b z) he hesurj p s0 s1 s2 s3 s4 s5 ab
      hslt hE hab_enc hza_mk hgood'
    exact ⟨D, hD⟩
  · have hsimple' : simpleCover5d p s0 s1 s2 s3 s4 s5 ab = true := hsimple
    exact absurd (isTraceable_of_simpleCover5d hcard9 (mkE c a b z) he p s0 s1 s2 s3 s4 s5 ab hE hsimple') hntr
  · have hindep' : indep5Hd p s0 s1 s2 s3 s4 s5 ab = true := hindep
    have hnot := not_isTraceable_induce_of_indep5Hd hcard9 (mkE c a b z) he p s0 s1 s2 s3 s4 s5 ab hE hindep'
    have htrH' : IsTraceable (G.induce {v : V | v ≠ mkE c a b z ⟨8, by decide⟩}) := by
      have hz8 : mkE c a b z ⟨8, by decide⟩ = z := by simp [mkE]
      rw [hz8]
      exact htrH
    exact (hnot htrH').elim

lemma pathVec_val_adj {G : SimpleGraph V} {K : Finset V} {k : Nat}
    (P : PathVec (G.induce (K : Set V)) k) (i : Fin k) :
    G.Adj (P.f i.castSucc).1 (P.f i.succ).1 := by
  have h := P.adj i
  exact h

lemma xm5Of_lt (G : SimpleGraph V) [DecidableRel G.Adj] (c : Fin 6 -> V) :
    xm5Of G c < 32 := by
  unfold xm5Of
  have h := maskOf_lt 5 (fun v => if hv : v < 5 then
    decide (G.Adj (c ⟨5, by decide⟩) (c ⟨v, by omega⟩)) else false)
  simpa using h

lemma card_induce_finset (K : Finset V) :
    Fintype.card {v : V // v ∈ K} = K.card := by
  rw [Fintype.card_coe]

lemma cover_of_inj_card {K : Finset V} {c : Fin 6 -> V}
    (hc : Function.Injective c) (hsub : forall i, c i ∈ K) (hKcard : K.card = 6) :
    forall x, x ∈ K -> exists i : Fin 6, c i = x := by
  have himgsub : (Finset.univ.image c) ⊆ K := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact hsub i
  have himgcard : (Finset.univ.image c).card = 6 := by
    rw [Finset.card_image_of_injective _ hc]
    simp
  have himgeq : Finset.univ.image c = K := by
    apply Finset.eq_of_subset_of_card_le himgsub
    omega
  intro x hx
  have hx' : x ∈ Finset.univ.image c := by rw [himgeq]; exact hx
  rcases Finset.mem_image.mp hx' with ⟨i, _, hi⟩
  exact ⟨i, hi⟩


lemma case_k4 {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b z : V} {K : Finset V}
    (hcard9 : Fintype.card V = 9)
    (hKcard : K.card = 6)
    (hKconn : IsConnectedSet G K)
    (hKall : forall v, v ∈ K ↔ v ≠ a ∧ v ≠ b ∧ v ≠ z)
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (hza : G.Adj z a) (hzb : G.Adj z b)
    (hzN : forall w : V, G.Adj z w -> w = a ∨ w = b)
    (hrest : forall w : V, w ≠ z -> 3 <= G.degree w)
    (hntr : ¬ IsTraceable G)
    (htrH : IsTraceable (G.induce {v : V | v ≠ z}))
    (P : PathVec (G.induce (K : Set V)) 4)
    (hmax : forall k', PathVec (G.induce (K : Set V)) k' -> k' <= 4) :
    exists D : Finset V, MissZCds G z D := by
  classical
  let S : Finset V := Finset.univ.image (fun i : Fin (4 + 1) => (P.f i).1)
  have hinjPath : Function.Injective (fun i : Fin (4 + 1) => (P.f i).1) := by
    intro i j hij
    exact P.inj (Subtype.ext hij)
  have hSsub : S ⊆ K := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact (P.f i).2
  have hScard : S.card = 5 := by
    have h := Finset.card_image_of_injective (Finset.univ : Finset (Fin (4+1))) hinjPath
    simpa [S] using h
  have hdiffcard : (K \ S).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, hKcard, hScard]
  obtain ⟨w, hweq⟩ := Finset.card_eq_one.mp hdiffcard
  have hwmem : w ∈ K \ S := by rw [hweq]; simp
  have hwK : w ∈ K := (Finset.mem_sdiff.mp hwmem).1
  have hwS : w ∉ S := (Finset.mem_sdiff.mp hwmem).2
  let wH : {v : V // v ∈ K} := ⟨w, hwK⟩
  let c : Fin 6 -> {v : V // v ∈ K} := fun i =>
    if h : i.1 < 5 then P.f ⟨i.1, h⟩ else wH
  have hc_inj : Function.Injective c := by
    intro i j hij
    by_cases hi : i.1 < 5 <;> by_cases hj : j.1 < 5
    · simp only [c, hi, hj, dif_pos] at hij
      have hf : P.f ⟨i.1, hi⟩ = P.f ⟨j.1, hj⟩ := hij
      have hval := congrArg Fin.val (P.inj hf)
      apply Fin.ext
      simpa using hval
    · simp only [c, hi, hj, dif_pos, dif_neg, not_false_eq_true] at hij
      exfalso
      apply hwS
      apply Finset.mem_image.mpr
      refine ⟨⟨i.1, hi⟩, Finset.mem_univ _, ?_⟩
      exact congrArg Subtype.val hij
    · simp only [c, hi, hj, dif_pos, dif_neg, not_false_eq_true] at hij
      exfalso
      apply hwS
      apply Finset.mem_image.mpr
      refine ⟨⟨j.1, hj⟩, Finset.mem_univ _, ?_⟩
      exact (congrArg Subtype.val hij).symm
    · apply Fin.ext
      have hi6 := i.isLt
      have hj6 := j.isLt
      omega
  let cV : Fin 6 -> V := fun i => (c i).1
  have hcV_inj : Function.Injective cV := fun i j h => hc_inj (Subtype.ext h)
  have hVK : forall i, cV i ∈ K := fun i => (c i).2
  have hVdef : forall i, cV i ≠ a ∧ cV i ≠ b ∧ cV i ≠ z := fun i => (hKall (cV i)).mp (hVK i)
  have hnoKz : forall i : Fin 6, ¬ G.Adj (cV i) z := by
    intro i h
    rcases hzN (cV i) h.symm with hA | hB
    · exact (hVdef i).1 hA
    · exact (hVdef i).2.1 hB
  have hcover := cover_of_inj_card hcV_inj hVK hKcard
  have hp01 : G.Adj (cV ⟨0,by decide⟩) (cV ⟨1,by decide⟩) := by
    have h := pathVec_val_adj P (⟨0,by decide⟩ : Fin 4)
    simpa [cV, c] using h
  have hp12 : G.Adj (cV ⟨1,by decide⟩) (cV ⟨2,by decide⟩) := by
    have h := pathVec_val_adj P (⟨1,by decide⟩ : Fin 4)
    simpa [cV, c] using h
  have hp23 : G.Adj (cV ⟨2,by decide⟩) (cV ⟨3,by decide⟩) := by
    have h := pathVec_val_adj P (⟨2,by decide⟩ : Fin 4)
    simpa [cV, c] using h
  have hp34 : G.Adj (cV ⟨3,by decide⟩) (cV ⟨4,by decide⟩) := by
    have h := pathVec_val_adj P (⟨3,by decide⟩ : Fin 4)
    simpa [cV, c] using h
  let xm := xm5Of G cV
  let cm := cm5Of G cV
  let p := mk5 xm cm
  have hxm_lt : xm < 32 := xm5Of_lt G cV
  have hcm_lt : cm < 64 := by simpa [cm] using cm5Of_lt (G := G) (c := cV)
  have hx0 : (hasBit xm 0 = true) ↔ G.Adj (cV ⟨5,by decide⟩) (cV ⟨0,by decide⟩) := by
    simpa [xm] using hasBit_xm5Of (G := G) (c := cV) (v := 0) (by decide)
  have hx1 : (hasBit xm 1 = true) ↔ G.Adj (cV ⟨5,by decide⟩) (cV ⟨1,by decide⟩) := by
    simpa [xm] using hasBit_xm5Of (G := G) (c := cV) (v := 1) (by decide)
  have hx2 : (hasBit xm 2 = true) ↔ G.Adj (cV ⟨5,by decide⟩) (cV ⟨2,by decide⟩) := by
    simpa [xm] using hasBit_xm5Of (G := G) (c := cV) (v := 2) (by decide)
  have hx3 : (hasBit xm 3 = true) ↔ G.Adj (cV ⟨5,by decide⟩) (cV ⟨3,by decide⟩) := by
    simpa [xm] using hasBit_xm5Of (G := G) (c := cV) (v := 3) (by decide)
  have hx4 : (hasBit xm 4 = true) ↔ G.Adj (cV ⟨5,by decide⟩) (cV ⟨4,by decide⟩) := by
    simpa [xm] using hasBit_xm5Of (G := G) (c := cV) (v := 4) (by decide)
  have hc0 : (hasBit cm 0 = true) ↔ G.Adj (cV ⟨0,by decide⟩) (cV ⟨2,by decide⟩) := by
    simpa [cm] using hasBit_cm5Of_0 (G := G) (c := cV)
  have hc1 : (hasBit cm 1 = true) ↔ G.Adj (cV ⟨0,by decide⟩) (cV ⟨3,by decide⟩) := by
    simpa [cm] using hasBit_cm5Of_1 (G := G) (c := cV)
  have hc2 : (hasBit cm 2 = true) ↔ G.Adj (cV ⟨0,by decide⟩) (cV ⟨4,by decide⟩) := by
    simpa [cm] using hasBit_cm5Of_2 (G := G) (c := cV)
  have hc3 : (hasBit cm 3 = true) ↔ G.Adj (cV ⟨1,by decide⟩) (cV ⟨3,by decide⟩) := by
    simpa [cm] using hasBit_cm5Of_3 (G := G) (c := cV)
  have hc4 : (hasBit cm 4 = true) ↔ G.Adj (cV ⟨1,by decide⟩) (cV ⟨4,by decide⟩) := by
    simpa [cm] using hasBit_cm5Of_4 (G := G) (c := cV)
  have hc5 : (hasBit cm 5 = true) ↔ G.Adj (cV ⟨2,by decide⟩) (cV ⟨4,by decide⟩) := by
    simpa [cm] using hasBit_cm5Of_5 (G := G) (c := cV)
  have hK : forall (u w : Nat) (hu : u < 6) (hw : w < 6),
      (hasBit (nbK p u) w = true) ↔ G.Adj (cV ⟨u, by omega⟩) (cV ⟨w, by omega⟩) :=
    hasBit_nbK_mk5_iff hxm_lt hcm_lt hp01 hp12 hp23 hp34 hx0 hx1 hx2 hx3 hx4 hc0 hc1 hc2 hc3 hc4 hc5
  have hKH : forall (u w : Nat) (hu : u < 6) (hw : w < 6),
      (hasBit (nbK p u) w = true) ↔
        (G.induce (K : Set V)).Adj (c ⟨u, by omega⟩) (c ⟨w, by omega⟩) := by
    intro u w hu hw
    have h := hK u w hu hw
    simpa [cV] using h
  have hmax4 : forall k', PathVec (G.induce (K : Set V)) k' -> k' <= 4 := by
    intro k' P'
    have := hmax k' P'
    omega
  have hcardH : Fintype.card {v : V // v ∈ K} = 6 := by
    rw [card_induce_finset, hKcard]
  have hnt : hamMask (nbK p) 63 = false :=
    hamMask_false_of_max4 hcardH p c hc_inj hKH hmax4
  have hxm_mem : xm ∈ Xopts5 := by
    by_contra hnot
    have hxm_ne0 : xm ≠ 0 := by
      intro hzero
      have h5K : cV 5 ∈ K := hVK 5
      have h0K : cV 0 ∈ K := hVK 0
      have h50 : cV 5 ≠ cV 0 := by
        intro h
        have hfin : (5 : Fin 6) = (0 : Fin 6) := hcV_inj h
        exact absurd hfin (by decide)
      obtain ⟨y, hyK, hadj⟩ := no_isolated_of_isConnectedSet hKconn h5K h0K h50
      obtain ⟨j, hj⟩ := hcover y hyK
      by_cases hj5 : j = 5
      · have hloop : G.Adj (cV 5) (cV 5) := by
          have h2 := hadj
          rw [hj5] at hj
          rw [← hj] at h2
          exact h2
        exact G.loopless.irrefl _ hloop
      · have hjlt : j.1 < 5 := by
          have := j.isLt
          omega
        have hbit : hasBit xm j.1 = true := by
          apply (hasBit_xm5Of (G := G) (c := cV) (v := j.1) hjlt).mpr
          have h2 : G.Adj (cV ⟨5, by decide⟩) (cV ⟨j.1, by omega⟩) := by
            simpa [← hj] using hadj
          exact h2
        have hb0 : hasBit (0 : Nat) j.1 = true := by
          simpa [hzero] using hbit
        rw [hasBit_zero] at hb0
        simp at hb0
    obtain ⟨o, hlen, hnd, hlt, hpath⟩ := order_of_badXm hxm_lt hxm_ne0 hnot
    have hadj_o : forall (i : Nat) (hi : i + 1 < o.length),
        G.Adj (cV ⟨o.get (Fin.mk i (Nat.lt_of_succ_lt hi)), hlt _ (List.get_mem o _)⟩)
              (cV ⟨o.get (Fin.mk (i+1) hi), hlt _ (List.get_mem o _)⟩) := by
      intro i hi
      have hb := pathOrderB_adj_get (adj5 xm 0) o hpath i hi
      have hu : o.get (Fin.mk i (Nat.lt_of_succ_lt hi)) < 6 := hlt _ (List.get_mem o _)
      have hv : o.get (Fin.mk (i+1) hi) < 6 := hlt _ (List.get_mem o _)
      exact adj5_zero_imp hp01 hp12 hp23 hp34 hx0 hx1 hx2 hx3 hx4 _ _ hu hv hb
    have hadjH : forall (i : Nat) (hi : i + 1 < o.length),
        (G.induce (K : Set V)).Adj
          (c ⟨o.get (Fin.mk i (Nat.lt_of_succ_lt hi)), hlt _ (List.get_mem o _)⟩)
          (c ⟨o.get (Fin.mk (i+1) hi), hlt _ (List.get_mem o _)⟩) := by
      intro i hi
      have h := hadj_o i hi
      simpa [cV] using h
    have Pbad0 := pathVec_of_order_idx 6 c hc_inj o (by omega) hnd hlt hadjH
    have hlen5 : o.length - 1 = 5 := by omega
    have Pbad : PathVec (G.induce (K : Set V)) 5 := by
      simpa [hlen5] using Pbad0
    have := hmax4 5 Pbad
    omega
  exact missZ_of_pat5 hcard9 hab haz hbz hza hzb hrest hntr htrH cV hcV_inj hVdef hnoKz p
    (mem_pats5_of hxm_mem hcm_lt hnt) hK


lemma walk_support_head {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support.head? = some u := by
  cases p <;> rfl

lemma walk_support_last {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support.getLast? = some v := by
  induction p with
  | nil => rfl
  | @cons a b c hadj rest ih =>
      simp only [SimpleGraph.Walk.support_cons]
      cases rest with
      | nil => rfl
      | cons hadj2 rest2 =>
          simpa using ih

lemma list_cross_adj {G : SimpleGraph V} {S T : Finset V}
    (hdisj : forall v, v ∈ S -> v ∈ T -> False) :
    forall (l : List V), l.IsChain G.Adj ->
      forall (s t : V), l.head? = some s -> l.getLast? = some t ->
        s ∈ S -> t ∈ T -> (forall v, v ∈ l -> v ∈ S ∨ v ∈ T) ->
        ∃ a, a ∈ S ∧ ∃ b, b ∈ T ∧ G.Adj a b := by
  intro l
  induction l with
  | nil => intro hchain s t hhead hlast hs ht hall; simp at hhead
  | cons x xs ih =>
      intro hchain s t hhead hlast hs ht hall
      cases xs with
      | nil =>
          have hsx : x = s := by simpa using hhead
          have htx : x = t := by simpa using hlast
          have hxS : x ∈ S := by rw [hsx]; exact hs
          have hxT : x ∈ T := by rw [htx]; exact ht
          exact absurd hxS (fun h => hdisj x h hxT)
      | cons y ys =>
          simp only [List.isChain_cons_cons] at hchain
          obtain ⟨hxy, hchain'⟩ := hchain
          have hsx : x = s := by simpa using hhead
          have hxS : x ∈ S := by rw [hsx]; exact hs
          have hy : y ∈ S ∨ y ∈ T := hall y (by simp)
          rcases hy with hyS | hyT
          · have hlast' : (y :: ys).getLast? = some t := by simpa using hlast
            have hall' : forall v, v ∈ y :: ys -> v ∈ S ∨ v ∈ T := by
              intro v hv; exact hall v (by simp [hv])
            exact ih hchain' y t rfl hlast' hyS ht hall'
          · exact ⟨x, hxS, y, hyT, hxy⟩

lemma exists_cross_adj_of_isConnectedSet {G : SimpleGraph V} {K S T : Finset V}
    (hconn : IsConnectedSet G K) (hSsub : S ⊆ K) (hTsub : T ⊆ K)
    (hST : forall v, v ∈ K -> v ∈ S ∨ v ∈ T)
    (hdisj : forall v, v ∈ S -> v ∈ T -> False)
    {x y : V} (hxS : x ∈ S) (hyT : y ∈ T) :
    ∃ a, a ∈ S ∧ ∃ b, b ∈ T ∧ G.Adj a b := by
  have hxK : x ∈ K := hSsub hxS
  have hyK : y ∈ K := hTsub hyT
  obtain ⟨p, hp⟩ := hconn.2 x hxK y hyK
  exact list_cross_adj hdisj p.support (SimpleGraph.Walk.isChain_adj_support p)
    x y (walk_support_head p) (walk_support_last p) hxS hyT
    (fun v hv => hST v (hp v hv))

lemma crossNonzero_of_bit {p u v : Nat} (hu : u = 4 ∨ u = 5) (hv : v < 4)
    (hb : hasBit (nbK p u) v = true) : crossNonzero p = true := by
  unfold crossNonzero
  by_contra hzero
  have hz : ((nbK p 4 ||| nbK p 5) &&& 15) = 0 := by
    simpa using hzero
  have hor : hasBit (nbK p 4 ||| nbK p 5) v = true := by
    rw [hasBit_or]
    rcases hu with rfl | rfl
    · simp [hb]
    · simp [hb]
  rw [hasBit_eq_testBit] at hor
  have htest : (((nbK p 4 ||| nbK p 5) &&& 15).testBit v) = true := by
    rw [Nat.testBit_and, hor]
    have h15 : (15 : Nat).testBit v = true := by interval_cases v <;> decide
    simp [h15]
  rw [hz] at htest
  simp at htest

lemma case_k3 {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b z : V} {K : Finset V}
    (hcard9 : Fintype.card V = 9)
    (hKcard : K.card = 6)
    (hKconn : IsConnectedSet G K)
    (hKall : forall v, v ∈ K ↔ v ≠ a ∧ v ≠ b ∧ v ≠ z)
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (hza : G.Adj z a) (hzb : G.Adj z b)
    (hzN : forall w : V, G.Adj z w -> w = a ∨ w = b)
    (hrest : forall w : V, w ≠ z -> 3 <= G.degree w)
    (hntr : ¬ IsTraceable G)
    (P : PathVec (G.induce (K : Set V)) 3)
    (hmax : forall k', PathVec (G.induce (K : Set V)) k' -> k' <= 3) :
    exists D : Finset V, MissZCds G z D := by
  classical
  let S : Finset V := Finset.univ.image (fun i : Fin (3 + 1) => (P.f i).1)
  have hinjPath : Function.Injective (fun i : Fin (3 + 1) => (P.f i).1) := by
    intro i j hij; exact P.inj (Subtype.ext hij)
  have hSsub : S ⊆ K := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨i,_,rfl⟩; exact (P.f i).2
  have hScard : S.card = 4 := by
    have h := Finset.card_image_of_injective (Finset.univ : Finset (Fin (3+1))) hinjPath
    simpa [S] using h
  have hdiffcard : (K \ S).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, hKcard, hScard]
  obtain ⟨w4, w5, h45, hS45⟩ := Finset.card_eq_two.mp hdiffcard
  have hw4mem : w4 ∈ K \ S := by rw [hS45]; simp
  have hw5mem : w5 ∈ K \ S := by rw [hS45]; simp [h45.symm]
  have hw4K : w4 ∈ K := (Finset.mem_sdiff.mp hw4mem).1
  have hw5K : w5 ∈ K := (Finset.mem_sdiff.mp hw5mem).1
  have hw4S : w4 ∉ S := (Finset.mem_sdiff.mp hw4mem).2
  have hw5S : w5 ∉ S := (Finset.mem_sdiff.mp hw5mem).2
  let w4H : {v : V // v ∈ K} := ⟨w4, hw4K⟩
  let w5H : {v : V // v ∈ K} := ⟨w5, hw5K⟩
  let c : Fin 6 -> {v : V // v ∈ K} := fun i =>
    if h : i.1 < 4 then P.f ⟨i.1, h⟩
    else if h4 : i.1 = 4 then w4H else w5H
  have hc_inj : Function.Injective c := by
    intro i j hij
    have hi6 := i.isLt
    have hj6 := j.isLt
    by_cases hi : i.1 < 4 <;> by_cases hj : j.1 < 4
    · simp only [c, hi, hj, dif_pos] at hij
      have hf : P.f ⟨i.1, hi⟩ = P.f ⟨j.1, hj⟩ := hij
      have hval := congrArg Fin.val (P.inj hf)
      apply Fin.ext
      simpa using hval
    · have hj45 : j.1 = 4 ∨ j.1 = 5 := by omega
      rcases hj45 with hj4 | hj5
      · have hjeq : j = ⟨4, by decide⟩ := Fin.ext hj4
        rw [hjeq] at hij
        exfalso; apply hw4S
        apply Finset.mem_image.mpr
        refine ⟨⟨i.1, hi⟩, Finset.mem_univ _, ?_⟩
        have hc4 : c ⟨4, by decide⟩ = w4H := by simp [c]
        rw [hc4] at hij
        simp only [c, hi, dif_pos] at hij
        exact congrArg Subtype.val hij
      · have hjeq : j = ⟨5, by decide⟩ := Fin.ext hj5
        rw [hjeq] at hij
        exfalso; apply hw5S
        apply Finset.mem_image.mpr
        refine ⟨⟨i.1, hi⟩, Finset.mem_univ _, ?_⟩
        have hc5 : c ⟨5, by decide⟩ = w5H := by simp [c]
        rw [hc5] at hij
        simp only [c, hi, dif_pos] at hij
        exact congrArg Subtype.val hij
    · have hi45 : i.1 = 4 ∨ i.1 = 5 := by omega
      rcases hi45 with hi4 | hi5
      · have hieq : i = ⟨4, by decide⟩ := Fin.ext hi4
        rw [hieq] at hij
        exfalso; apply hw4S
        apply Finset.mem_image.mpr
        refine ⟨⟨j.1, hj⟩, Finset.mem_univ _, ?_⟩
        have hc4 : c ⟨4, by decide⟩ = w4H := by simp [c]
        rw [hc4] at hij
        simp only [c, hj, dif_pos] at hij
        exact (congrArg Subtype.val hij).symm
      · have hieq : i = ⟨5, by decide⟩ := Fin.ext hi5
        rw [hieq] at hij
        exfalso; apply hw5S
        apply Finset.mem_image.mpr
        refine ⟨⟨j.1, hj⟩, Finset.mem_univ _, ?_⟩
        have hc5 : c ⟨5, by decide⟩ = w5H := by simp [c]
        rw [hc5] at hij
        simp only [c, hj, dif_pos] at hij
        exact (congrArg Subtype.val hij).symm
    · have hi45 : i.1 = 4 ∨ i.1 = 5 := by omega
      have hj45 : j.1 = 4 ∨ j.1 = 5 := by omega
      rcases hi45 with hi4 | hi5 <;> rcases hj45 with hj4 | hj5
      · apply Fin.ext; omega
      · exfalso
        have hieq : i = ⟨4, by decide⟩ := Fin.ext hi4
        have hjeq : j = ⟨5, by decide⟩ := Fin.ext hj5
        rw [hieq, hjeq] at hij
        have hc4 : c ⟨4, by decide⟩ = w4H := by simp [c]
        have hc5 : c ⟨5, by decide⟩ = w5H := by simp [c]
        rw [hc4, hc5] at hij
        exact h45 (congrArg Subtype.val hij)
      · exfalso
        have hieq : i = ⟨5, by decide⟩ := Fin.ext hi5
        have hjeq : j = ⟨4, by decide⟩ := Fin.ext hj4
        rw [hieq, hjeq] at hij
        have hc4 : c ⟨4, by decide⟩ = w4H := by simp [c]
        have hc5 : c ⟨5, by decide⟩ = w5H := by simp [c]
        rw [hc4, hc5] at hij
        exact h45 (congrArg Subtype.val hij).symm
      · apply Fin.ext; omega
  let cV : Fin 6 -> V := fun i => (c i).1
  have hcV_inj : Function.Injective cV := fun i j h => hc_inj (Subtype.ext h)
  have hVK : forall i, cV i ∈ K := fun i => (c i).2
  have hVdef : forall i, cV i ≠ a ∧ cV i ≠ b ∧ cV i ≠ z := fun i => (hKall (cV i)).mp (hVK i)
  have hnoKz : forall i : Fin 6, ¬ G.Adj (cV i) z := by
    intro i h
    rcases hzN (cV i) h.symm with hA | hB
    · exact (hVdef i).1 hA
    · exact (hVdef i).2.1 hB
  have hcover := cover_of_inj_card hcV_inj hVK hKcard
  have hp01 : G.Adj (cV ⟨0,by decide⟩) (cV ⟨1,by decide⟩) := by
    have h := pathVec_val_adj P (⟨0,by decide⟩ : Fin 3)
    simpa [cV, c] using h
  have hp12 : G.Adj (cV ⟨1,by decide⟩) (cV ⟨2,by decide⟩) := by
    have h := pathVec_val_adj P (⟨1,by decide⟩ : Fin 3)
    simpa [cV, c] using h
  have hp23 : G.Adj (cV ⟨2,by decide⟩) (cV ⟨3,by decide⟩) := by
    have h := pathVec_val_adj P (⟨2,by decide⟩ : Fin 3)
    simpa [cV, c] using h
  let em := em4Of G cV
  let p := mk4 em
  have hem : em < 4096 := by simpa [em] using em4Of_lt (G := G) (c := cV)
  have h0 : (hasBit em 0 = true) ↔ G.Adj (cV ⟨0,by decide⟩) (cV ⟨2,by decide⟩) := by
    simpa [em] using hasBit_em4Of_0 (G := G) (c := cV)
  have h1 : (hasBit em 1 = true) ↔ G.Adj (cV ⟨0,by decide⟩) (cV ⟨3,by decide⟩) := by
    simpa [em] using hasBit_em4Of_1 (G := G) (c := cV)
  have h2 : (hasBit em 2 = true) ↔ G.Adj (cV ⟨0,by decide⟩) (cV ⟨4,by decide⟩) := by
    simpa [em] using hasBit_em4Of_2 (G := G) (c := cV)
  have h3 : (hasBit em 3 = true) ↔ G.Adj (cV ⟨0,by decide⟩) (cV ⟨5,by decide⟩) := by
    simpa [em] using hasBit_em4Of_3 (G := G) (c := cV)
  have h4 : (hasBit em 4 = true) ↔ G.Adj (cV ⟨1,by decide⟩) (cV ⟨3,by decide⟩) := by
    simpa [em] using hasBit_em4Of_4 (G := G) (c := cV)
  have h5 : (hasBit em 5 = true) ↔ G.Adj (cV ⟨1,by decide⟩) (cV ⟨4,by decide⟩) := by
    simpa [em] using hasBit_em4Of_5 (G := G) (c := cV)
  have h6 : (hasBit em 6 = true) ↔ G.Adj (cV ⟨1,by decide⟩) (cV ⟨5,by decide⟩) := by
    simpa [em] using hasBit_em4Of_6 (G := G) (c := cV)
  have h7 : (hasBit em 7 = true) ↔ G.Adj (cV ⟨2,by decide⟩) (cV ⟨4,by decide⟩) := by
    simpa [em] using hasBit_em4Of_7 (G := G) (c := cV)
  have h8 : (hasBit em 8 = true) ↔ G.Adj (cV ⟨2,by decide⟩) (cV ⟨5,by decide⟩) := by
    simpa [em] using hasBit_em4Of_8 (G := G) (c := cV)
  have h9 : (hasBit em 9 = true) ↔ G.Adj (cV ⟨3,by decide⟩) (cV ⟨4,by decide⟩) := by
    simpa [em] using hasBit_em4Of_9 (G := G) (c := cV)
  have h10 : (hasBit em 10 = true) ↔ G.Adj (cV ⟨3,by decide⟩) (cV ⟨5,by decide⟩) := by
    simpa [em] using hasBit_em4Of_10 (G := G) (c := cV)
  have h11 : (hasBit em 11 = true) ↔ G.Adj (cV ⟨4,by decide⟩) (cV ⟨5,by decide⟩) := by
    simpa [em] using hasBit_em4Of_11 (G := G) (c := cV)
  have hK : forall (u w : Nat) (hu : u < 6) (hw : w < 6),
      (hasBit (nbK p u) w = true) ↔ G.Adj (cV ⟨u, by omega⟩) (cV ⟨w, by omega⟩) :=
    hasBit_nbK_mk4_iff hem hp01 hp12 hp23 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have hcross : crossNonzero p = true := by
    let E : Finset V := {cV ⟨4,by decide⟩, cV ⟨5,by decide⟩}
    let Tset : Finset V := {cV ⟨0,by decide⟩, cV ⟨1,by decide⟩,
      cV ⟨2,by decide⟩, cV ⟨3,by decide⟩}
    have hEsub : E ⊆ K := by
      intro v hv
      simp only [E, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hv4 | hv5
      · rw [hv4]; exact hVK _
      · rw [hv5]; exact hVK _
    have hTsub : Tset ⊆ K := by
      intro v hv
      simp only [Tset, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hv0 | hv1 | hv2 | hv3
      · rw [hv0]; exact hVK _
      · rw [hv1]; exact hVK _
      · rw [hv2]; exact hVK _
      · rw [hv3]; exact hVK _
    have hST : forall v, v ∈ K -> v ∈ E ∨ v ∈ Tset := by
      intro v hvK
      obtain ⟨i, hi⟩ := hcover v hvK
      fin_cases i <;> (rw [← hi]; simp [E, Tset])
    have hdisj : forall v, v ∈ E -> v ∈ Tset -> False := by
      intro v hvE hvT
      simp only [E, Tset, Finset.mem_insert, Finset.mem_singleton] at hvE hvT
      rcases hvE with h4 | h5 <;> rcases hvT with t0 | t1 | t2 | t3
      · exact absurd (hcV_inj (h4.symm.trans t0)) (by decide)
      · exact absurd (hcV_inj (h4.symm.trans t1)) (by decide)
      · exact absurd (hcV_inj (h4.symm.trans t2)) (by decide)
      · exact absurd (hcV_inj (h4.symm.trans t3)) (by decide)
      · exact absurd (hcV_inj (h5.symm.trans t0)) (by decide)
      · exact absurd (hcV_inj (h5.symm.trans t1)) (by decide)
      · exact absurd (hcV_inj (h5.symm.trans t2)) (by decide)
      · exact absurd (hcV_inj (h5.symm.trans t3)) (by decide)
    obtain ⟨s, hsE, t, htT, hadj⟩ :=
      exists_cross_adj_of_isConnectedSet (S := E) (T := Tset) hKconn hEsub hTsub hST hdisj
        (x := cV ⟨4,by decide⟩) (y := cV ⟨0,by decide⟩) (by simp [E]) (by simp [Tset])
    have hbitex : exists u v : Nat, (u = 4 ∨ u = 5) ∧ v < 4 ∧ hasBit (nbK p u) v = true := by
      simp only [E, Tset, Finset.mem_insert, Finset.mem_singleton] at hsE htT
      rcases hsE with hs4 | hs5 <;> rcases htT with ht0 | ht1 | ht2 | ht3
      · refine ⟨4, 0, Or.inl rfl, by decide, ?_⟩
        have hh := hadj
        simp only [hs4, ht0] at hh
        have hb := (hK 4 0 (by decide) (by decide)).mpr (by simpa using hh)
        simpa using hb
      · refine ⟨4, 1, Or.inl rfl, by decide, ?_⟩
        have hh := hadj
        simp only [hs4, ht1] at hh
        have hb := (hK 4 1 (by decide) (by decide)).mpr (by simpa using hh)
        simpa using hb
      · refine ⟨4, 2, Or.inl rfl, by decide, ?_⟩
        have hh := hadj
        simp only [hs4, ht2] at hh
        have hb := (hK 4 2 (by decide) (by decide)).mpr (by simpa using hh)
        simpa using hb
      · refine ⟨4, 3, Or.inl rfl, by decide, ?_⟩
        have hh := hadj
        simp only [hs4, ht3] at hh
        have hb := (hK 4 3 (by decide) (by decide)).mpr (by simpa using hh)
        simpa using hb
      · refine ⟨5, 0, Or.inr rfl, by decide, ?_⟩
        have hh := hadj
        simp only [hs5, ht0] at hh
        have hb := (hK 5 0 (by decide) (by decide)).mpr (by simpa using hh)
        simpa using hb
      · refine ⟨5, 1, Or.inr rfl, by decide, ?_⟩
        have hh := hadj
        simp only [hs5, ht1] at hh
        have hb := (hK 5 1 (by decide) (by decide)).mpr (by simpa using hh)
        simpa using hb
      · refine ⟨5, 2, Or.inr rfl, by decide, ?_⟩
        have hh := hadj
        simp only [hs5, ht2] at hh
        have hb := (hK 5 2 (by decide) (by decide)).mpr (by simpa using hh)
        simpa using hb
      · refine ⟨5, 3, Or.inr rfl, by decide, ?_⟩
        have hh := hadj
        simp only [hs5, ht3] at hh
        have hb := (hK 5 3 (by decide) (by decide)).mpr (by simpa using hh)
        simpa using hb
    obtain ⟨u, v, hu, hv, hb⟩ := hbitex
    exact crossNonzero_of_bit hu hv hb
  have hp5false : hasP5Cheap em = false := by
    cases hc5 : hasP5Cheap em with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨o, hlen, hnd, hlt, hpath⟩ := order_of_hasP5Cheap hem hc5
      have hadj_o : forall (i : Nat) (hi : i + 1 < o.length),
          G.Adj (cV ⟨o.get (Fin.mk i (Nat.lt_of_succ_lt hi)), hlt _ (List.get_mem o _)⟩)
                (cV ⟨o.get (Fin.mk (i+1) hi), hlt _ (List.get_mem o _)⟩) := by
        intro i hi
        have hb := pathOrderB_adj_get (adj4 em) o hpath i hi
        have hu : o.get (Fin.mk i (Nat.lt_of_succ_lt hi)) < 6 := hlt _ (List.get_mem o _)
        have hv : o.get (Fin.mk (i+1) hi) < 6 := hlt _ (List.get_mem o _)
        exact adj4_true_imp hp01 hp12 hp23 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 _ _ hu hv hb
      have hadjH : forall (i : Nat) (hi : i + 1 < o.length),
          (G.induce (K : Set V)).Adj
            (c ⟨o.get (Fin.mk i (Nat.lt_of_succ_lt hi)), hlt _ (List.get_mem o _)⟩)
            (c ⟨o.get (Fin.mk (i+1) hi), hlt _ (List.get_mem o _)⟩) := by
        intro i hi
        have h := hadj_o i hi
        simpa [cV] using h
      have Pbad0 := pathVec_of_order_idx 6 c hc_inj o (by omega) hnd hlt hadjH
      have hlen4 : o.length - 1 = 4 := by omega
      have Pbad : PathVec (G.induce (K : Set V)) 4 := by
        simpa [hlen4] using Pbad0
      have := hmax 4 Pbad
      omega
  exact missZ_of_pat4 hcard9 hab haz hbz hza hzb hrest hntr cV hcV_inj hVdef hnoKz p
    (mem_pats4_of hem hcross hp5false) hK

def emTof (G : SimpleGraph V) [DecidableRel G.Adj] (c : Fin 6 -> V) : Nat :=
  maskOf 7 (fun j => match j with
    | 0 => decide (G.Adj (c ⟨0, by decide⟩) (c ⟨2, by decide⟩))
    | 1 => decide (G.Adj (c ⟨0, by decide⟩) (c ⟨3, by decide⟩))
    | 2 => decide (G.Adj (c ⟨0, by decide⟩) (c ⟨4, by decide⟩))
    | 3 => decide (G.Adj (c ⟨0, by decide⟩) (c ⟨5, by decide⟩))
    | 4 => decide (G.Adj (c ⟨5, by decide⟩) (c ⟨1, by decide⟩))
    | 5 => decide (G.Adj (c ⟨5, by decide⟩) (c ⟨2, by decide⟩))
    | 6 => decide (G.Adj (c ⟨5, by decide⟩) (c ⟨3, by decide⟩))
    | _ => false)

lemma emTof_lt (G : SimpleGraph V) [DecidableRel G.Adj] (c : Fin 6 -> V) :
    emTof G c < 128 := by
  unfold emTof
  have h := maskOf_lt 7 (fun j => match j with
    | 0 => decide (G.Adj (c ⟨0, by decide⟩) (c ⟨2, by decide⟩))
    | 1 => decide (G.Adj (c ⟨0, by decide⟩) (c ⟨3, by decide⟩))
    | 2 => decide (G.Adj (c ⟨0, by decide⟩) (c ⟨4, by decide⟩))
    | 3 => decide (G.Adj (c ⟨0, by decide⟩) (c ⟨5, by decide⟩))
    | 4 => decide (G.Adj (c ⟨5, by decide⟩) (c ⟨1, by decide⟩))
    | 5 => decide (G.Adj (c ⟨5, by decide⟩) (c ⟨2, by decide⟩))
    | 6 => decide (G.Adj (c ⟨5, by decide⟩) (c ⟨3, by decide⟩))
    | _ => false)
  simpa using h

lemma hasBit_emTof_0 {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} :
    (hasBit (emTof G c) 0 = true) ↔
      G.Adj (c ⟨0, by decide⟩) (c ⟨2, by decide⟩) := by
  rw [emTof, hasBit_maskOf (by decide)]
  simp [decide_eq_true_eq]

lemma hasBit_emTof_1 {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} :
    (hasBit (emTof G c) 1 = true) ↔
      G.Adj (c ⟨0, by decide⟩) (c ⟨3, by decide⟩) := by
  rw [emTof, hasBit_maskOf (by decide)]
  simp [decide_eq_true_eq]

lemma hasBit_emTof_2 {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} :
    (hasBit (emTof G c) 2 = true) ↔
      G.Adj (c ⟨0, by decide⟩) (c ⟨4, by decide⟩) := by
  rw [emTof, hasBit_maskOf (by decide)]
  simp [decide_eq_true_eq]

lemma hasBit_emTof_3 {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} :
    (hasBit (emTof G c) 3 = true) ↔
      G.Adj (c ⟨0, by decide⟩) (c ⟨5, by decide⟩) := by
  rw [emTof, hasBit_maskOf (by decide)]
  simp [decide_eq_true_eq]

lemma hasBit_emTof_4 {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} :
    (hasBit (emTof G c) 4 = true) ↔
      G.Adj (c ⟨5, by decide⟩) (c ⟨1, by decide⟩) := by
  rw [emTof, hasBit_maskOf (by decide)]
  simp [decide_eq_true_eq]

lemma hasBit_emTof_5 {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} :
    (hasBit (emTof G c) 5 = true) ↔
      G.Adj (c ⟨5, by decide⟩) (c ⟨2, by decide⟩) := by
  rw [emTof, hasBit_maskOf (by decide)]
  simp [decide_eq_true_eq]

lemma hasBit_emTof_6 {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} :
    (hasBit (emTof G c) 6 = true) ↔
      G.Adj (c ⟨5, by decide⟩) (c ⟨3, by decide⟩) := by
  rw [emTof, hasBit_maskOf (by decide)]
  simp [decide_eq_true_eq]

lemma adjT_true_imp {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} {em : Nat}
    (hp01 : G.Adj (c ⟨0, by decide⟩) (c ⟨1, by decide⟩))
    (hp12 : G.Adj (c ⟨1, by decide⟩) (c ⟨2, by decide⟩))
    (hp23 : G.Adj (c ⟨2, by decide⟩) (c ⟨3, by decide⟩))
    (hp34 : G.Adj (c ⟨3, by decide⟩) (c ⟨4, by decide⟩))
    (hp45 : G.Adj (c ⟨4, by decide⟩) (c ⟨5, by decide⟩))
    (he0 : (hasBit em 0 = true) ↔ G.Adj (c ⟨0, by decide⟩) (c ⟨2, by decide⟩))
    (he1 : (hasBit em 1 = true) ↔ G.Adj (c ⟨0, by decide⟩) (c ⟨3, by decide⟩))
    (he2 : (hasBit em 2 = true) ↔ G.Adj (c ⟨0, by decide⟩) (c ⟨4, by decide⟩))
    (he3 : (hasBit em 3 = true) ↔ G.Adj (c ⟨0, by decide⟩) (c ⟨5, by decide⟩))
    (he4 : (hasBit em 4 = true) ↔ G.Adj (c ⟨5, by decide⟩) (c ⟨1, by decide⟩))
    (he5 : (hasBit em 5 = true) ↔ G.Adj (c ⟨5, by decide⟩) (c ⟨2, by decide⟩))
    (he6 : (hasBit em 6 = true) ↔ G.Adj (c ⟨5, by decide⟩) (c ⟨3, by decide⟩))
    : forall (u v : Nat) (hu : u < 6) (hv : v < 6),
      adjT em u v = true -> G.Adj (c ⟨u, hu⟩) (c ⟨v, hv⟩) := by
  intro u v hu hv h
  have hp10 : G.Adj (c ⟨1, by decide⟩) (c ⟨0, by decide⟩) := hp01.symm
  have hp21 : G.Adj (c ⟨2, by decide⟩) (c ⟨1, by decide⟩) := hp12.symm
  have hp32 : G.Adj (c ⟨3, by decide⟩) (c ⟨2, by decide⟩) := hp23.symm
  have hp43 : G.Adj (c ⟨4, by decide⟩) (c ⟨3, by decide⟩) := hp34.symm
  have hp54 : G.Adj (c ⟨5, by decide⟩) (c ⟨4, by decide⟩) := hp45.symm
  interval_cases u <;> interval_cases v <;> simp [adjT] at h <;>
    first
    | exact False.elim h
    | exact hp01 | exact hp10 | exact hp12 | exact hp21
    | exact hp23 | exact hp32 | exact hp34 | exact hp43 | exact hp45 | exact hp54
    | exact (he0.mp h) | exact (he0.mp h).symm
    | exact (he1.mp h) | exact (he1.mp h).symm
    | exact (he2.mp h) | exact (he2.mp h).symm
    | exact (he3.mp h) | exact (he3.mp h).symm
    | exact (he4.mp h) | exact (he4.mp h).symm
    | exact (he5.mp h) | exact (he5.mp h).symm
    | exact (he6.mp h) | exact (he6.mp h).symm


lemma row0_mkT_iff {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} {em : Nat}
    (hem : em < 128)
    (hp01 : G.Adj (c ⟨0,by decide⟩) (c ⟨1,by decide⟩))
    (he0 : (hasBit em 0 = true) ↔ G.Adj (c ⟨0,by decide⟩) (c ⟨2,by decide⟩))
    (he1 : (hasBit em 1 = true) ↔ G.Adj (c ⟨0,by decide⟩) (c ⟨3,by decide⟩))
    (he2 : (hasBit em 2 = true) ↔ G.Adj (c ⟨0,by decide⟩) (c ⟨4,by decide⟩))
    (he3 : (hasBit em 3 = true) ↔ G.Adj (c ⟨0,by decide⟩) (c ⟨5,by decide⟩)) :
    forall (w : Nat) (hw : w < 6),
      (hasBit (nbK (mkT em) 0) w = true) ↔ G.Adj (c ⟨0,by decide⟩) (c ⟨w,by omega⟩) := by
  intro w hw
  interval_cases w
  · rw [hasBit_mkT_spec em 0 0 hem (by decide) (by decide)]
    simp [adjT, G.loopless.irrefl]
  · rw [hasBit_mkT_spec em 0 1 hem (by decide) (by decide)]
    have hT : adjT em 0 1 = true := by simp [adjT]
    exact ⟨fun _ => hp01, fun _ => hT⟩
  · rw [hasBit_mkT_spec em 0 2 hem (by decide) (by decide)]
    simpa [adjT] using he0
  · rw [hasBit_mkT_spec em 0 3 hem (by decide) (by decide)]
    simpa [adjT] using he1
  · rw [hasBit_mkT_spec em 0 4 hem (by decide) (by decide)]
    simpa [adjT] using he2
  · rw [hasBit_mkT_spec em 0 5 hem (by decide) (by decide)]
    simpa [adjT] using he3

lemma row5_mkT_iff {G : SimpleGraph V} [DecidableRel G.Adj] {c : Fin 6 -> V} {em : Nat}
    (hem : em < 128)
    (hp45 : G.Adj (c ⟨4,by decide⟩) (c ⟨5,by decide⟩))
    (he3 : (hasBit em 3 = true) ↔ G.Adj (c ⟨0,by decide⟩) (c ⟨5,by decide⟩))
    (he4 : (hasBit em 4 = true) ↔ G.Adj (c ⟨5,by decide⟩) (c ⟨1,by decide⟩))
    (he5 : (hasBit em 5 = true) ↔ G.Adj (c ⟨5,by decide⟩) (c ⟨2,by decide⟩))
    (he6 : (hasBit em 6 = true) ↔ G.Adj (c ⟨5,by decide⟩) (c ⟨3,by decide⟩)) :
    forall (w : Nat) (hw : w < 6),
      (hasBit (nbK (mkT em) 5) w = true) ↔ G.Adj (c ⟨5,by decide⟩) (c ⟨w,by omega⟩) := by
  intro w hw
  interval_cases w
  · rw [hasBit_mkT_spec em 5 0 hem (by decide) (by decide)]
    constructor
    · intro h
      have hb : hasBit em 3 = true := by simpa [adjT] using h
      exact (he3.mp hb).symm
    · intro h
      have hb : hasBit em 3 = true := he3.mpr h.symm
      simpa [adjT] using hb
  · rw [hasBit_mkT_spec em 5 1 hem (by decide) (by decide)]
    simpa [adjT] using he4
  · rw [hasBit_mkT_spec em 5 2 hem (by decide) (by decide)]
    simpa [adjT] using he5
  · rw [hasBit_mkT_spec em 5 3 hem (by decide) (by decide)]
    simpa [adjT] using he6
  · rw [hasBit_mkT_spec em 5 4 hem (by decide) (by decide)]
    have hT : adjT em 5 4 = true := by simp [adjT]
    exact ⟨fun _ => hp45.symm, fun _ => hT⟩
  · rw [hasBit_mkT_spec em 5 5 hem (by decide) (by decide)]
    simp [adjT, G.loopless.irrefl]


lemma sAt_trace_inA {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : Fin 6 -> V) (a b : V)
    (h0a : ¬ G.Adj (c ⟨0,by decide⟩) a) (h5a : ¬ G.Adj (c ⟨5,by decide⟩) a) :
    forall (v : Nat) (hv : v < 6),
      (inA1 (sAt 0 (colorAt G c a b ⟨1,by decide⟩) (colorAt G c a b ⟨2,by decide⟩)
        (colorAt G c a b ⟨3,by decide⟩) (colorAt G c a b ⟨4,by decide⟩) 0 v) = true) ↔
      G.Adj (c ⟨v, hv⟩) a := by
  intro v hv
  interval_cases v
  · constructor
    · intro h; simp [sAt, inA1] at h
    · intro h; exact absurd h h0a
  · simpa [sAt] using colorAt_inA G c a b (⟨1, by decide⟩ : Fin 6)
  · simpa [sAt] using colorAt_inA G c a b (⟨2, by decide⟩ : Fin 6)
  · simpa [sAt] using colorAt_inA G c a b (⟨3, by decide⟩ : Fin 6)
  · simpa [sAt] using colorAt_inA G c a b (⟨4, by decide⟩ : Fin 6)
  · constructor
    · intro h; simp [sAt, inA1] at h
    · intro h; exact absurd h h5a

lemma sAt_trace_inB {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : Fin 6 -> V) (a b : V)
    (h0b : ¬ G.Adj (c ⟨0,by decide⟩) b) (h5b : ¬ G.Adj (c ⟨5,by decide⟩) b) :
    forall (v : Nat) (hv : v < 6),
      (inB1 (sAt 0 (colorAt G c a b ⟨1,by decide⟩) (colorAt G c a b ⟨2,by decide⟩)
        (colorAt G c a b ⟨3,by decide⟩) (colorAt G c a b ⟨4,by decide⟩) 0 v) = true) ↔
      G.Adj (c ⟨v, hv⟩) b := by
  intro v hv
  interval_cases v
  · constructor
    · intro h; simp [sAt, inB1] at h
    · intro h; exact absurd h h0b
  · simpa [sAt] using colorAt_inB G c a b (⟨1, by decide⟩ : Fin 6)
  · simpa [sAt] using colorAt_inB G c a b (⟨2, by decide⟩ : Fin 6)
  · simpa [sAt] using colorAt_inB G c a b (⟨3, by decide⟩ : Fin 6)
  · simpa [sAt] using colorAt_inB G c a b (⟨4, by decide⟩ : Fin 6)
  · constructor
    · intro h; simp [sAt, inB1] at h
    · intro h; exact absurd h h5b

lemma case_k5 {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b z : V} {K : Finset V}
    (hcard9 : Fintype.card V = 9)
    (hKcard : K.card = 6)
    (hKall : forall v, v ∈ K ↔ v ≠ a ∧ v ≠ b ∧ v ≠ z)
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (hza : G.Adj z a) (hzb : G.Adj z b)
    (hzN : forall w : V, G.Adj z w -> w = a ∨ w = b)
    (hrest : forall w : V, w ≠ z -> 3 <= G.degree w)
    (hntr : ¬ IsTraceable G)
    (P : PathVec (G.induce (K : Set V)) 5) : False := by
  classical
  let c : Fin 6 -> {v : V // v ∈ K} := fun i => P.f i
  have hc_inj : Function.Injective c := by
    intro i j h; exact P.inj h
  let cV : Fin 6 -> V := fun i => (c i).1
  have hcV_inj : Function.Injective cV := fun i j h => hc_inj (Subtype.ext h)
  have hVK : forall i, cV i ∈ K := fun i => (c i).2
  have hVdef : forall i, cV i ≠ a ∧ cV i ≠ b ∧ cV i ≠ z := fun i => (hKall (cV i)).mp (hVK i)
  have hnoKz : forall i : Fin 6, ¬ G.Adj (cV i) z := by
    intro i h
    rcases hzN (cV i) h.symm with hA | hB
    · exact (hVdef i).1 hA
    · exact (hVdef i).2.1 hB
  have he : Function.Injective (mkE cV a b z) :=
    mkE_injective cV a b z hcV_inj (fun i => (hVdef i).1) (fun i => (hVdef i).2.1)
      (fun i => (hVdef i).2.2) hab haz hbz
  have hp01 : G.Adj (cV ⟨0,by decide⟩) (cV ⟨1,by decide⟩) := by
    have h := pathVec_val_adj P (⟨0,by decide⟩ : Fin 5)
    simpa [cV, c] using h
  have hp12 : G.Adj (cV ⟨1,by decide⟩) (cV ⟨2,by decide⟩) := by
    have h := pathVec_val_adj P (⟨1,by decide⟩ : Fin 5)
    simpa [cV, c] using h
  have hp23 : G.Adj (cV ⟨2,by decide⟩) (cV ⟨3,by decide⟩) := by
    have h := pathVec_val_adj P (⟨2,by decide⟩ : Fin 5)
    simpa [cV, c] using h
  have hp34 : G.Adj (cV ⟨3,by decide⟩) (cV ⟨4,by decide⟩) := by
    have h := pathVec_val_adj P (⟨3,by decide⟩ : Fin 5)
    simpa [cV, c] using h
  have hp45 : G.Adj (cV ⟨4,by decide⟩) (cV ⟨5,by decide⟩) := by
    have h := pathVec_val_adj P (⟨4,by decide⟩ : Fin 5)
    simpa [cV, c] using h
  have tr0a : G.Adj (cV 0) a -> IsTraceable G := by
    intro h
    refine isTraceable_of_adj_order hcard9 (mkE cV a b z) he [7,8,6,0,1,2,3,4,5]
      (by decide) (by decide) (by decide) ?_
    intro i hi
    have hi8 : i < 8 := by have h := hi; simp at h; omega
    interval_cases i <;> simp [mkE] <;>
      first
      | exact hzb.symm | exact hza | exact h.symm
      | exact hp01 | exact hp12 | exact hp23 | exact hp34 | exact hp45
  have tr0b : G.Adj (cV 0) b -> IsTraceable G := by
    intro h
    refine isTraceable_of_adj_order hcard9 (mkE cV a b z) he [6,8,7,0,1,2,3,4,5]
      (by decide) (by decide) (by decide) ?_
    intro i hi
    have hi8 : i < 8 := by have h := hi; simp at h; omega
    interval_cases i <;> simp [mkE] <;>
      first
      | exact hza.symm | exact hzb | exact h.symm
      | exact hp01 | exact hp12 | exact hp23 | exact hp34 | exact hp45
  have tr5a : G.Adj (cV 5) a -> IsTraceable G := by
    intro h
    refine isTraceable_of_adj_order hcard9 (mkE cV a b z) he [7,8,6,5,4,3,2,1,0]
      (by decide) (by decide) (by decide) ?_
    intro i hi
    have hi8 : i < 8 := by have h := hi; simp at h; omega
    interval_cases i <;> simp [mkE] <;>
      first
      | exact hzb.symm | exact hza | exact h.symm
      | exact hp45.symm | exact hp34.symm | exact hp23.symm | exact hp12.symm | exact hp01.symm
  have tr5b : G.Adj (cV 5) b -> IsTraceable G := by
    intro h
    refine isTraceable_of_adj_order hcard9 (mkE cV a b z) he [6,8,7,5,4,3,2,1,0]
      (by decide) (by decide) (by decide) ?_
    intro i hi
    have hi8 : i < 8 := by have h := hi; simp at h; omega
    interval_cases i <;> simp [mkE] <;>
      first
      | exact hza.symm | exact hzb | exact h.symm
      | exact hp45.symm | exact hp34.symm | exact hp23.symm | exact hp12.symm | exact hp01.symm
  have h0a : ¬ G.Adj (cV 0) a := fun h => hntr (tr0a h)
  have h0b : ¬ G.Adj (cV 0) b := fun h => hntr (tr0b h)
  have h5a : ¬ G.Adj (cV 5) a := fun h => hntr (tr5a h)
  have h5b : ¬ G.Adj (cV 5) b := fun h => hntr (tr5b h)
  let em := emTof G cV
  let p := mkT em
  have hem : em < 128 := by simpa [em] using emTof_lt (G := G) (c := cV)
  have he0 : (hasBit em 0 = true) ↔ G.Adj (cV ⟨0,by decide⟩) (cV ⟨2,by decide⟩) := by
    simpa [em] using hasBit_emTof_0 (G := G) (c := cV)
  have he1 : (hasBit em 1 = true) ↔ G.Adj (cV ⟨0,by decide⟩) (cV ⟨3,by decide⟩) := by
    simpa [em] using hasBit_emTof_1 (G := G) (c := cV)
  have he2 : (hasBit em 2 = true) ↔ G.Adj (cV ⟨0,by decide⟩) (cV ⟨4,by decide⟩) := by
    simpa [em] using hasBit_emTof_2 (G := G) (c := cV)
  have he3 : (hasBit em 3 = true) ↔ G.Adj (cV ⟨0,by decide⟩) (cV ⟨5,by decide⟩) := by
    simpa [em] using hasBit_emTof_3 (G := G) (c := cV)
  have he4 : (hasBit em 4 = true) ↔ G.Adj (cV ⟨5,by decide⟩) (cV ⟨1,by decide⟩) := by
    simpa [em] using hasBit_emTof_4 (G := G) (c := cV)
  have he5 : (hasBit em 5 = true) ↔ G.Adj (cV ⟨5,by decide⟩) (cV ⟨2,by decide⟩) := by
    simpa [em] using hasBit_emTof_5 (G := G) (c := cV)
  have he6 : (hasBit em 6 = true) ↔ G.Adj (cV ⟨5,by decide⟩) (cV ⟨3,by decide⟩) := by
    simpa [em] using hasBit_emTof_6 (G := G) (c := cV)
  have hT0 := adjT_true_imp hp01 hp12 hp23 hp34 hp45 he0 he1 he2 he3 he4 he5 he6
  have hT : forall (u v : Nat) (hu : u < 6) (hv : v < 6),
      adjT em u v = true -> G.Adj (mkE cV a b z ⟨u, by omega⟩) (mkE cV a b z ⟨v, by omega⟩) := by
    intro u v hu hv h
    have h' := hT0 u v hu hv h
    simpa [mkE, hu, hv] using h'

  have hrow0 := row0_mkT_iff (G := G) (c := cV) (em := em) hem hp01 he0 he1 he2 he3
  have hrow5 := row5_mkT_iff (G := G) (c := cV) (em := em) hem hp45 he3 he4 he5 he6
  have hdeg0eq := degree_color_eq p cV a b z hcard9 he ⟨0,by decide⟩ hrow0 (hnoKz ⟨0,by decide⟩)
  have hrest0 : 3 <= G.degree (cV ⟨0,by decide⟩) :=
    hrest _ (hVdef ⟨0,by decide⟩).2.2
  have hdeg0 : 3 <= degK p 0 := by
    have h := hrest0
    rw [hdeg0eq] at h
    simp [h0a, h0b] at h
    exact h
  have hdeg5eq := degree_color_eq p cV a b z hcard9 he ⟨5,by decide⟩ hrow5 (hnoKz ⟨5,by decide⟩)
  have hrest5 : 3 <= G.degree (cV ⟨5,by decide⟩) :=
    hrest _ (hVdef ⟨5,by decide⟩).2.2
  have hdeg5 : 3 <= degK p 5 := by
    have h := hrest5
    rw [hdeg5eq] at h
    simp [h5a, h5b] at h
    exact h
  let s1 := colorAt G cV a b ⟨1,by decide⟩
  let s2 := colorAt G cV a b ⟨2,by decide⟩
  let s3 := colorAt G cV a b ⟨3,by decide⟩
  let s4 := colorAt G cV a b ⟨4,by decide⟩
  have hs1 : s1 < 4 := colorAt_lt G cV a b ⟨1,by decide⟩
  have hs2 : s2 < 4 := colorAt_lt G cV a b ⟨2,by decide⟩
  have hs3 : s3 < 4 := colorAt_lt G cV a b ⟨3,by decide⟩
  have hs4 : s4 < 4 := colorAt_lt G cV a b ⟨4,by decide⟩
  have hok : okDigitT (mkT em) s1 s2 s3 s4 = true :=
    okDigitT_spec hem hdeg0 hdeg5 hs1 hs2 hs3 hs4
  let ab := if G.Adj a b then 1 else 0
  have hab01 : ab = 0 ∨ ab = 1 := by by_cases h : G.Adj a b <;> simp [ab, h]
  have hdegA := degree_a_eq cV a b z hcard9 he hza
  have hrestA : 3 <= G.degree a := hrest a (G.ne_of_adj hza.symm)
  have hcol0 : colorAt G cV a b ⟨0,by decide⟩ = 0 := by
    unfold colorAt; simp [h0a, h0b]
  have hcol5 : colorAt G cV a b ⟨5,by decide⟩ = 0 := by
    unfold colorAt; simp [h5a, h5b]
  have hcntA : cntA 0 s1 s2 s3 s4 0 + ab >= 2 := by
    have heq : cntA (colorAt G cV a b ⟨0,by decide⟩) (colorAt G cV a b ⟨1,by decide⟩)
        (colorAt G cV a b ⟨2,by decide⟩) (colorAt G cV a b ⟨3,by decide⟩)
        (colorAt G cV a b ⟨4,by decide⟩) (colorAt G cV a b ⟨5,by decide⟩) =
        cntA 0 s1 s2 s3 s4 0 := by
      rw [hcol0, hcol5]
    rw [heq] at hdegA
    dsimp [ab]
    omega
  have hdegB := degree_b_eq cV a b z hcard9 he hzb
  have hrestB : 3 <= G.degree b := hrest b (G.ne_of_adj hzb.symm)
  have hcntB : cntB 0 s1 s2 s3 s4 0 + ab >= 2 := by
    have heq : cntB (colorAt G cV a b ⟨0,by decide⟩) (colorAt G cV a b ⟨1,by decide⟩)
        (colorAt G cV a b ⟨2,by decide⟩) (colorAt G cV a b ⟨3,by decide⟩)
        (colorAt G cV a b ⟨4,by decide⟩) (colorAt G cV a b ⟨5,by decide⟩) =
        cntB 0 s1 s2 s3 s4 0 := by
      rw [hcol0, hcol5]
    rw [heq] at hdegB
    have hsym : (if G.Adj b a then (1:Nat) else 0) = ab := by
      simpa [ab] using if_adj_symm G a b
    rw [hsym] at hdegB
    dsimp [ab]
    omega
  have hA0 := sAt_trace_inA (G := G) cV a b h0a h5a
  have hB0 := sAt_trace_inB (G := G) cV a b h0b h5b
  have hA : forall (v : Nat) (hv : v < 6),
      (inA1 (sAt 0 s1 s2 s3 s4 0 v) = true) ↔
        G.Adj (mkE cV a b z ⟨v, by omega⟩) (mkE cV a b z ⟨6, by decide⟩) := by
    intro v hv
    have h' := hA0 v hv
    simpa [s1,s2,s3,s4, mkE, hv] using h'
  have hB : forall (v : Nat) (hv : v < 6),
      (inB1 (sAt 0 s1 s2 s3 s4 0 v) = true) ↔
        G.Adj (mkE cV a b z ⟨v, by omega⟩) (mkE cV a b z ⟨7, by decide⟩) := by
    intro v hv
    have h' := hB0 v hv
    simpa [s1,s2,s3,s4, mkE, hv] using h'

  have hza_mk : G.Adj (mkE cV a b z ⟨8,by decide⟩) (mkE cV a b z ⟨6,by decide⟩) := by
    simpa [mkE] using hza
  have hzb_mk : G.Adj (mkE cV a b z ⟨8,by decide⟩) (mkE cV a b z ⟨7,by decide⟩) := by
    simpa [mkE] using hzb
  have htrG := isTraceable_of_traceCert hcard9 (mkE cV a b z) he hem hs1 hs2 hs3 hs4
    hdeg0 hdeg5 hT hok hab01 hcntA hcntB hA hB hza_mk hzb_mk
  exact hntr htrG

lemma pathVec_of_walk_subset {G : SimpleGraph V} {K : Finset V} {u v : V}
    (p : G.Walk u v) (hp : forall w, w ∈ p.support -> w ∈ K) :
    exists k : Nat, exists P : PathVec (G.induce (K : Set V)) k,
      (P.f 0).1 = u ∧ (P.f (Fin.last k)).1 = v := by
  classical
  let q := p.toPath.1
  have hqK : forall w, w ∈ q.support -> w ∈ K := fun w hw =>
    hp w (SimpleGraph.Walk.support_toPath_subset_support p hw)
  have hqpath : q.IsPath := p.toPath.property
  have hnd := hqpath.support_nodup
  have hlen : q.support.length = q.length + 1 := SimpleGraph.Walk.length_support q
  let P : PathVec (G.induce (K : Set V)) q.length :=
    { f := fun i => ⟨q.getVert i.1, hqK _ (SimpleGraph.Walk.getVert_mem_support q i.1)⟩
      inj := fun i j hij => by
        have hval : q.getVert i.1 = q.getVert j.1 := congrArg Subtype.val hij
        have hi : i.1 < q.support.length := by omega
        have hj : j.1 < q.support.length := by omega
        have hgi : q.getVert i.1 = q.support[i.1]'hi :=
          SimpleGraph.Walk.getVert_eq_support_getElem q (by omega)
        have hgj : q.getVert j.1 = q.support[j.1]'hj :=
          SimpleGraph.Walk.getVert_eq_support_getElem q (by omega)
        have heq : q.support[i.1]'hi = q.support[j.1]'hj := hgi.symm.trans (hval.trans hgj)
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
      adj := fun i => SimpleGraph.Walk.adj_getVert_succ q i.2 }
  refine ⟨q.length, P, ?_, ?_⟩
  · simp [P, SimpleGraph.Walk.getVert_zero]
  · simp [P, SimpleGraph.Walk.getVert_length]

lemma not_path3 {G : SimpleGraph V} {K : Finset V}
    (hmax : forall k', PathVec (G.induce (K : Set V)) k' -> k' <= 2)
    {a b c d : V} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d)
    (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) : False := by
  classical
  let v : Fin 4 -> {x : V // x ∈ K} := fun i =>
    match i.1 with
    | 0 => ⟨a, ha⟩
    | 1 => ⟨b, hb⟩
    | 2 => ⟨c, hc⟩
    | _ => ⟨d, hd⟩
  have hv : Function.Injective v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢ <;> simp_all
  let o : List Nat := [0,1,2,3]
  have hlt : forall x, x ∈ o -> x < 4 := by intro x hx; simp [o] at hx; omega
  have hadj : forall (i : Nat) (hi : i + 1 < o.length),
      (G.induce (K : Set V)).Adj
        (v ⟨o.get (Fin.mk i (Nat.lt_of_succ_lt hi)), hlt _ (List.get_mem o _)⟩)
        (v ⟨o.get (Fin.mk (i+1) hi), hlt _ (List.get_mem o _)⟩) := by
    intro i hi
    have hi3 : i < 3 := by simp [o] at hi; omega
    interval_cases i <;> simp [v, o] <;> first | exact hab | exact hbc | exact hcd
  have P := pathVec_of_order_idx 4 v hv o (by decide) (by decide) hlt hadj
  have ho : o.length - 1 = 3 := by simp [o]
  have P' : PathVec (G.induce (K : Set V)) 3 := by simpa [ho] using P
  have := hmax 3 P'
  omega


lemma star_struct {G : SimpleGraph V} {K : Finset V}
    (hKcard : K.card = 6) (hKconn : IsConnectedSet G K)
    (P : PathVec (G.induce (K : Set V)) 2)
    (hmax : forall k', PathVec (G.induce (K : Set V)) k' -> k' <= 2) :
    let center : V := (P.f (1 : Fin 3)).1
    center ∈ K ∧
    (forall v, v ∈ K -> v ≠ center -> G.Adj v center) ∧
    (forall v, v ∈ K -> v ≠ center -> forall w, w ∈ K -> w ≠ center -> w ≠ v ->
      ¬ G.Adj v w) := by
  classical
  let x0 : V := (P.f (0 : Fin 3)).1
  let center : V := (P.f (1 : Fin 3)).1
  let x2 : V := (P.f (2 : Fin 3)).1
  have hx0K : x0 ∈ K := (P.f (0 : Fin 3)).2
  have hcenterK : center ∈ K := (P.f (1 : Fin 3)).2
  have hx2K : x2 ∈ K := (P.f (2 : Fin 3)).2
  have hx0c : x0 ≠ center := by
    intro h; have hh : P.f (0 : Fin 3) = P.f (1 : Fin 3) := Subtype.ext h
    have := P.inj hh; simp at this
  have hcx2 : center ≠ x2 := by
    intro h; have hh : P.f (1 : Fin 3) = P.f (2 : Fin 3) := Subtype.ext h
    have := P.inj hh; simp at this
  have hx0x2 : x0 ≠ x2 := by
    intro h; have hh : P.f (0 : Fin 3) = P.f (2 : Fin 3) := Subtype.ext h
    have := P.inj hh; simp at this
  have hcx0 : center ≠ x0 := hx0c.symm
  have hx2c : x2 ≠ center := hcx2.symm
  have hx2x0 : x2 ≠ x0 := hx0x2.symm
  have hadj_x0c : G.Adj x0 center := by
    have h := P.adj (0 : Fin 2); simpa [x0, center] using h
  have hadj_cx2 : G.Adj center x2 := by
    have h := P.adj (1 : Fin 2); simpa [center, x2] using h
  have hadj_x0t : forall t, t∈K -> t≠center -> t≠x0 -> t≠x2 -> G.Adj t center := by
    intro t htK htc ht0 ht2
    obtain ⟨p, hp⟩ := hKconn.2 t htK center hcenterK
    obtain ⟨k, Q, hQ0, hQlast⟩ := pathVec_of_walk_subset p hp
    have hk : k <= 2 := hmax k Q
    have hQ0v : (Q.f 0).1 = t := hQ0
    interval_cases k
    · simp only [Fin.last_zero] at hQ0 hQlast
      exact absurd (hQ0.symm.trans hQlast) htc
    · have h := Q.adj (0 : Fin 1)
      have hQ1 : (Q.f (Fin.last 1)).1 = center := hQlast
      have hG : G.Adj (Q.f 0).1 (Q.f (Fin.last 1)).1 := by simpa using h
      rw [hQ0, hQ1] at hG
      exact hG
    · exfalso
      let w : V := (Q.f (1 : Fin 3)).1
      have hwK : w ∈ K := (Q.f (1 : Fin 3)).2
      have hQ2 : (Q.f (Fin.last 2)).1 = center := hQlast
      have hvw : G.Adj t w := by
        have h := Q.adj (0 : Fin 2)
        have hG : G.Adj (Q.f 0).1 (Q.f 1).1 := by simpa using h
        rwa [hQ0] at hG
      have hwc : G.Adj w center := by
        have h := Q.adj (1 : Fin 2)
        have hG : G.Adj (Q.f 1).1 (Q.f 2).1 := by simpa using h
        have hQ2' : (Q.f 2).1 = center := by simpa [Fin.last] using hQlast
        rwa [hQ2'] at hG
      have hwv : w ≠ t := by
        intro h
        have hh : Q.f (0 : Fin 3) = Q.f (1 : Fin 3) := Subtype.ext (by rw [hQ0]; exact h.symm)
        have := Q.inj hh; simp at this
      have hwc' : w ≠ center := by
        intro h
        have hQ2' : (Q.f (2 : Fin 3)).1 = center := by simpa [Fin.last] using hQlast
        have hh : Q.f (1 : Fin 3) = Q.f (2 : Fin 3) :=
          Subtype.ext (show (Q.f (1 : Fin 3)).1 = (Q.f (2 : Fin 3)).1 from h.trans hQ2'.symm)
        have := Q.inj hh; simp at this
      by_cases hw0 : w = x0
      · exact not_path3 hmax htK hwK hcenterK hx2K hvw hwc hadj_cx2
          hwv.symm htc ht2 hwc' (by rw [hw0]; exact hx0x2) hcx2
      · by_cases hw2 : w = x2
        · exact not_path3 hmax htK hwK hcenterK hx0K hvw hwc hadj_x0c.symm
            hwv.symm htc ht0 hwc' (by rw [hw2]; exact hx2x0) hcx0
        · exact not_path3 hmax htK hwK hcenterK hx0K hvw hwc hadj_x0c.symm
            hwv.symm htc ht0 hwc' hw0 hcx0
  have hAll : forall v, v ∈ K -> v ≠ center -> G.Adj v center := by
    intro v hvK hvc
    by_cases hv0 : v = x0
    · rw [hv0]; exact hadj_x0c
    · by_cases hv2 : v = x2
      · rw [hv2]; exact hadj_cx2.symm
      · exact hadj_x0t v hvK hvc hv0 hv2
  refine ⟨hcenterK, hAll, ?_⟩
  intro v hvK hvc w hwK hwc hwv hadj
  exfalso
  have hsub : ({center, v, w} : Finset V) ⊆ K := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hcenterK
    · exact hvK
    · exact hwK
  have hc_v : center ≠ v := hvc.symm
  have hc_w : center ≠ w := hwc.symm
  have hcard3 : ({center, v, w} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hc_v, hc_w]),
      Finset.card_insert_of_notMem (by simp [hwv.symm]), Finset.card_singleton]
  have hdiff : (K \ ({center, v, w} : Finset V)).card = 3 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hKcard, hcard3]
  have hne : (K \ ({center, v, w} : Finset V)).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨y, hy⟩ := hne
  have hyK : y ∈ K := (Finset.mem_sdiff.mp hy).1
  have hynot : y ∉ ({center, v, w} : Finset V) := (Finset.mem_sdiff.mp hy).2
  have hyc : y ≠ center := by intro h; exact hynot (by simp [h])
  have hyv : y ≠ v := by intro h; exact hynot (by simp [h])
  have hyw : y ≠ w := by intro h; exact hynot (by simp [h])
  exact not_path3 hmax hvK hwK hcenterK hyK hadj (hAll w hwK hwc) (hAll y hyK hyc).symm
    hwv.symm hvc (hyv.symm) hwc (hyw.symm) hyc.symm

lemma isConnectedSet_triple_adj {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) :
    IsConnectedSet G ({x, y, z} : Finset V) := by
  classical
  have hsub_xy : x ∈ ({x,y,z} : Finset V) := by simp
  have hsub_y : y ∈ ({x,y,z} : Finset V) := by simp
  have hsub_z : z ∈ ({x,y,z} : Finset V) := by simp
  refine ⟨⟨x, hsub_xy⟩, ?_⟩
  intro u hu v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact reachIn_refl hsub_xy
  · exact ⟨SimpleGraph.Walk.cons hxy SimpleGraph.Walk.nil, by intro w hw; simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] at hw; rcases hw with rfl | rfl <;> simp⟩
  · refine ⟨SimpleGraph.Walk.cons hxy (SimpleGraph.Walk.cons hyz SimpleGraph.Walk.nil), ?_⟩
    intro w hw; simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] at hw
    rcases hw with rfl | rfl | rfl <;> simp
  · exact ⟨SimpleGraph.Walk.cons hxy.symm SimpleGraph.Walk.nil, by intro w hw; simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] at hw; rcases hw with rfl | rfl <;> simp⟩
  · exact reachIn_refl hsub_y
  · exact ⟨SimpleGraph.Walk.cons hyz SimpleGraph.Walk.nil, by intro w hw; simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] at hw; rcases hw with rfl | rfl <;> simp⟩
  · refine ⟨SimpleGraph.Walk.cons hyz.symm (SimpleGraph.Walk.cons hxy.symm SimpleGraph.Walk.nil), ?_⟩
    intro w hw; simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] at hw
    rcases hw with rfl | rfl | rfl <;> simp
  · exact ⟨SimpleGraph.Walk.cons hyz.symm SimpleGraph.Walk.nil, by intro w hw; simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] at hw; rcases hw with rfl | rfl <;> simp⟩
  · exact reachIn_refl hsub_z

def pathVec_take_two {G : SimpleGraph V} {k : Nat} (P : PathVec G k) (hk : 2 <= k) :
    PathVec G 2 := by
  refine ⟨fun i : Fin (2+1) => P.f ⟨i.1, by have := i.isLt; omega⟩, ?_, ?_⟩
  · intro i j hij
    have h := P.inj hij
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro i
    have h := P.adj ⟨i.1, by have := i.isLt; omega⟩
    simpa using h

lemma exists_pathVec_two_of_conn {G : SimpleGraph V} {K : Finset V}
    (hKcard : 3 <= K.card) (hKconn : IsConnectedSet G K) :
    exists P : PathVec (G.induce (K : Set V)) 2, True := by
  classical
  have hne := Finset.card_pos.mp (by omega : 0 < K.card)
  obtain ⟨x, hxK⟩ := hne
  have hne2 : (K.erase x).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxK]; omega)
  obtain ⟨y, hy⟩ := hne2
  have hyK : y ∈ K := (Finset.mem_erase.mp hy).2
  have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
  obtain ⟨p, hp⟩ := hKconn.2 x hxK y hyK
  obtain ⟨k, P, hP0, hPlast⟩ := pathVec_of_walk_subset p hp
  have hk1 : 1 <= k := by
    by_contra hlt
    have hk0 : k = 0 := by omega
    subst hk0
    have h0 := hP0
    have hl := hPlast
    simp only [Fin.last_zero] at hl
    have : x = y := by rw [← h0, ← hl]
    exact hyx this.symm
  by_cases hk2 : 2 <= k
  · exact ⟨pathVec_take_two P hk2, trivial⟩
  · have hk_eq : k = 1 := by omega
    subst hk_eq
    have hxy : G.Adj x y := by
      have h := hP0
      have hl := hPlast
      have hp0 : (P.f (0 : Fin 2)).1 = x := by simpa using h
      have hp1 : (P.f (1 : Fin 2)).1 = y := by simpa using hl
      have hadjG : G.Adj (P.f (0 : Fin 2)).1 (P.f (1 : Fin 2)).1 := by
        have ha := P.adj (0 : Fin 1)
        simpa using ha
      rwa [hp0, hp1] at hadjG
    have hne3 : (K.erase x |>.erase y).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyx, hyK⟩)]
      rw [Finset.card_erase_of_mem hxK]
      omega)
    obtain ⟨z, hz⟩ := hne3
    have hzK : z ∈ K := by
      have := (Finset.mem_erase.mp hz).2
      exact (Finset.mem_erase.mp this).2
    have hzx : z ≠ x := by
      have := (Finset.mem_erase.mp hz).2
      exact (Finset.mem_erase.mp this).1
    have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
    obtain ⟨q, hq⟩ := hKconn.2 x hxK z hzK
    obtain ⟨k2, Q, hQ0, hQlast⟩ := pathVec_of_walk_subset q hq
    have hk2_1 : 1 <= k2 := by
      by_contra hlt
      have hk0 : k2 = 0 := by omega
      subst hk0
      have hl := hQlast
      simp only [Fin.last_zero] at hl
      have : x = z := by rw [← hQ0, ← hl]
      exact hzx this.symm
    by_cases hk2_2 : 2 <= k2
    · exact ⟨pathVec_take_two Q hk2_2, trivial⟩
    · have hk2_eq : k2 = 1 := by omega
      subst hk2_eq
      have hxz : G.Adj x z := by
        have hp0 : (Q.f (0 : Fin 2)).1 = x := by simpa using hQ0
        have hp1 : (Q.f (1 : Fin 2)).1 = z := by simpa using hQlast
        have hadjG : G.Adj (Q.f (0 : Fin 2)).1 (Q.f (1 : Fin 2)).1 := by
          have ha := Q.adj (0 : Fin 1)
          simpa using ha
        rwa [hp0, hp1] at hadjG
      let v : Fin 3 -> {w : V // w ∈ K} := fun i =>
        match i.1 with
        | 0 => ⟨y, hyK⟩
        | 1 => ⟨x, hxK⟩
        | _ => ⟨z, hzK⟩
      have hv : Function.Injective v := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢ <;> simp_all
      let o : List Nat := [0,1,2]
      have hlt : forall a, a ∈ o -> a < 3 := by intro a ha; simp [o] at ha; omega
      have hadj : forall (i : Nat) (hi : i + 1 < o.length),
          (G.induce (K : Set V)).Adj
            (v ⟨o.get (Fin.mk i (Nat.lt_of_succ_lt hi)), hlt _ (List.get_mem o _)⟩)
            (v ⟨o.get (Fin.mk (i+1) hi), hlt _ (List.get_mem o _)⟩) := by
        intro i hi
        have hi2 : i < 2 := by simp [o] at hi; omega
        interval_cases i <;> simp [v, o] <;> first | exact hxy.symm | exact hxz
      have P2 := pathVec_of_order_idx 3 v hv o (by decide) (by decide) hlt hadj
      have ho : o.length - 1 = 2 := by simp [o]
      exact ⟨by simpa [ho] using P2, trivial⟩


lemma missZ_of_star_comp {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b z : V} {K : Finset V}
    (hcard9 : Fintype.card V = 9)
    (hKcard : K.card = 6)
    (hKconn : IsConnectedSet G K)
    (hKall : forall v, v ∈ K <-> v ≠ a ∧ v ≠ b ∧ v ≠ z)
    (hKcl : forall v, v ∈ K -> forall w : V, G.Adj v w -> w ∈ K ∨ w = a ∨ w = b)
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (hza : G.Adj z a) (hzb : G.Adj z b)
    (hrest : forall v : V, v ≠ z -> 3 <= G.degree v)
    (P : PathVec (G.induce (K : Set V)) 2)
    (hmax : forall k', PathVec (G.induce (K : Set V)) k' -> k' <= 2) :
    exists D : Finset V, MissZCds G z D := by
  classical
  obtain ⟨hcenterK, hAllAdj, hnoEdge⟩ :=
    star_struct hKcard hKconn P hmax
  let center : V := (P.f (1 : Fin 3)).1
  let x0 : V := (P.f (0 : Fin 3)).1
  have hx0K : x0 ∈ K := (P.f (0 : Fin 3)).2
  have hx0c : x0 ≠ center := by
    intro h
    have hh : P.f (0 : Fin 3) = P.f (1 : Fin 3) := Subtype.ext h
    have := P.inj hh; simp at this
  have hadj_x0c : G.Adj x0 center := by
    have h := P.adj (0 : Fin 2); simpa [x0, center] using h
  have hleaf_ab : forall v, v ∈ K -> v ≠ center -> G.Adj v a ∧ G.Adj v b := by
    intro v hvK hvc
    have hvz : v ≠ z := ((hKall v).mp hvK).2.2
    have hva : G.Adj v a := by
      by_contra hna
      have hsub : G.neighborFinset v ⊆ ({center, b} : Finset V) := by
        intro w hw
        have hv_w : G.Adj v w := (G.mem_neighborFinset v w).mp hw
        rcases hKcl v hvK w hv_w with hwK | hwa | hwb
        · by_cases hwc : w = center
          · simp [hwc]
          · exfalso
            have hwv : w ≠ v := fun h => G.loopless.irrefl v (h ▸ hv_w)
            exact hnoEdge v hvK hvc w hwK hwc hwv hv_w
        · exact absurd (hwa ▸ hv_w) hna
        · simp [hwb]
      have hle : G.degree v <= 2 := by
        rw [← G.card_neighborFinset_eq_degree]
        refine le_trans (Finset.card_le_card hsub) ?_
        calc ({center, b} : Finset V).card <= ({b} : Finset V).card + 1 := Finset.card_insert_le center {b}
          _ = 2 := by simp
      have := hrest v hvz
      omega
    have hvb : G.Adj v b := by
      by_contra hnb
      have hsub : G.neighborFinset v ⊆ ({center, a} : Finset V) := by
        intro w hw
        have hv_w : G.Adj v w := (G.mem_neighborFinset v w).mp hw
        rcases hKcl v hvK w hv_w with hwK | hwa | hwb
        · by_cases hwc : w = center
          · simp [hwc]
          · exfalso
            have hwv : w ≠ v := fun h => G.loopless.irrefl v (h ▸ hv_w)
            exact hnoEdge v hvK hvc w hwK hwc hwv hv_w
        · simp [hwa]
        · exact absurd (hwb ▸ hv_w) hnb
      have hle : G.degree v <= 2 := by
        rw [← G.card_neighborFinset_eq_degree]
        refine le_trans (Finset.card_le_card hsub) ?_
        calc ({center, a} : Finset V).card <= ({a} : Finset V).card + 1 := Finset.card_insert_le center {a}
          _ = 2 := by simp
      have := hrest v hvz
      omega
    exact ⟨hva, hvb⟩
  have hx0_le := hleaf_ab x0 hx0K hx0c
  have hx0a : G.Adj x0 a := hx0_le.1
  have hx0b : G.Adj x0 b := hx0_le.2
  have hxa : x0 ≠ a := ((hKall x0).mp hx0K).1
  have hxc_a : center ≠ a := ((hKall center).mp hcenterK).1
  have hza' : z ≠ a := hza.ne
  have hzb' : z ≠ b := hzb.ne
  refine ⟨({a, x0, center} : Finset V), ?_, ?_, ?_, ?_, ?_⟩
  · -- z not in D
    intro hzD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzD
    rcases hzD with h | h | h
    · exact hza' h
    · exact ((hKall x0).mp hx0K).2.2 h.symm
    · exact ((hKall center).mp hcenterK).2.2 h.symm
  · -- connected
    have htri := isConnectedSet_triple_adj (G := G) (x := a) (y := x0) (z := center)
      hx0a.symm hadj_x0c
    simpa [Finset.insert_comm] using htri
  · -- domination
    intro w hwz
    by_cases hwa : w = a
    · exact ⟨a, by simp, Or.inl hwa⟩
    by_cases hwb : w = b
    · refine ⟨x0, by simp, Or.inr ?_⟩
      rw [hwb]; exact hx0b.symm
    have hwK : w ∈ K := (hKall w).mpr ⟨hwa, hwb, hwz⟩
    by_cases hwc : w = center
    · exact ⟨center, by simp, Or.inl hwc⟩
    · have hwa_adj := (hleaf_ab w hwK hwc).1
      exact ⟨a, by simp, Or.inr hwa_adj⟩
  · -- hits N(z)
    exact ⟨a, by simp, hza.symm⟩
  · -- card
    have hcardD : ({a, x0, center} : Finset V).card = 3 := by
      have hx0a' : a ≠ x0 := hxa.symm
      have hca' : a ≠ center := hxc_a.symm
      rw [Finset.card_insert_of_notMem (by simp [hx0a', hca']),
        Finset.card_insert_of_notMem (by simp [hx0c]), Finset.card_singleton]
    rw [hcardD, hcard9]

lemma missZ_of_six_comp {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b z : V} {K : Finset V}
    (hcard9 : Fintype.card V = 9)
    (hKcard : K.card = 6)
    (hKconn : IsConnectedSet G K)
    (hKall : forall v, v ∈ K <-> v ≠ a ∧ v ≠ b ∧ v ≠ z)
    (hKcl : forall v, v ∈ K -> forall w : V, G.Adj v w -> w ∈ K ∨ w = a ∨ w = b)
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (hza : G.Adj z a) (hzb : G.Adj z b)
    (hzN : forall w : V, G.Adj z w -> w = a ∨ w = b)
    (hrest : forall v : V, v ≠ z -> 3 <= G.degree v)
    (hntr : ¬ IsTraceable G)
    (htrH : IsTraceable (G.induce {v : V | v ≠ z})) :
    exists D : Finset V, MissZCds G z D := by
  classical
  have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨xx, hxx⟩ := hKne
  letI : Nonempty {v : V // v ∈ K} := ⟨⟨xx, hxx⟩⟩
  obtain ⟨k, P, hmax⟩ := exists_max_pathVec (G.induce (K : Set V))
  have hcardH : Fintype.card {v : V // v ∈ K} = 6 := by
    rw [card_induce_finset, hKcard]
  have hk5 : k <= 5 := by
    have hle := Fintype.card_le_of_injective P.f P.inj
    rw [Fintype.card_fin] at hle
    have hle2 : k + 1 <= 6 := by
      simpa [card_induce_finset, hKcard] using hle
    omega
  have hk2 : 2 <= k := by
    by_contra hlt
    have hle1 : k <= 1 := by omega
    obtain ⟨Q, _⟩ := exists_pathVec_two_of_conn (G := G) (K := K) (by omega) hKconn
    have := hmax 2 Q
    omega
  have hkcases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hkcases with hk | hk | hk | hk
  · subst hk
    exact missZ_of_star_comp hcard9 hKcard hKconn hKall hKcl hab haz hbz hza hzb hrest P
      (fun k' P' => by have := hmax k' P'; omega)
  · subst hk
    exact case_k3 hcard9 hKcard hKconn hKall hab haz hbz hza hzb hzN hrest hntr P
      (fun k' P' => by have := hmax k' P'; omega)
  · subst hk
    exact case_k4 hcard9 hKcard hKconn hKall hab haz hbz hza hzb hzN hrest hntr htrH P
      (fun k' P' => by have := hmax k' P'; omega)
  · subst hk
    exact (case_k5 hcard9 hKcard hKall hab haz hbz hza hzb hzN hrest hntr P).elim


lemma compO_props {G : SimpleGraph V} [DecidableRel G.Adj]
    {z : V} {C : Finset V}
    (hCz : compOf G C z = {z}) {K : Finset V}
    (hK : K ∈ (compSet G C).erase (compOf G C z)) :
    exists x, x ∈ C ∧ K = compOf G C x ∧ K ⊆ C ∧ z ∉ K ∧
      ¬ ReachIn G C x z := by
  classical
  have hzC : z ∈ C := by
    have hzcomp : z ∈ compOf G C z := by rw [hCz]; simp
    exact (Finset.mem_filter.mp hzcomp).1
  have hKm := Finset.mem_erase.mp hK
  have hKcomp : K ∈ compSet G C := hKm.2
  have hKne : K ≠ compOf G C z := hKm.1
  obtain ⟨x, hxC, hKx⟩ := Finset.mem_image.mp hKcomp
  have hKdef : K = compOf G C x := hKx.symm
  have hKsub : K ⊆ C := by
    rw [hKdef]; intro v hv; exact (Finset.mem_filter.mp hv).1
  have hxz : ¬ ReachIn G C x z := by
    intro hr
    have heq : compOf G C x = compOf G C z := compOf_eq_of_reachIn hr
    exact hKne (hKdef.trans heq)
  have hzK : z ∉ K := by
    intro hz
    have hzcomp : z ∈ compOf G C x := by rw [hKdef] at hz; exact hz
    exact hxz (Finset.mem_filter.mp hzcomp).2
  exact ⟨x, hxC, hKdef, hKsub, hzK, hxz⟩

lemma third_in_card3 {K : Finset V} (hK : K.card = 3) {x z : V}
    (hx : x ∈ K) (hz : z ∈ K) (hxz : x ≠ z) :
    exists y, y ∈ K ∧ y ≠ x ∧ y ≠ z := by
  classical
  have hz_mem : z ∈ K.erase x := Finset.mem_erase.mpr ⟨hxz.symm, hz⟩
  have hcard : ((K.erase x).erase z).card = 1 := by
    rw [Finset.card_erase_of_mem hz_mem, Finset.card_erase_of_mem hx, hK]
  obtain ⟨y, hyeq⟩ := Finset.card_eq_one.mp hcard
  have hy : y ∈ ((K.erase x).erase z) := by rw [hyeq]; simp
  have hyz := Finset.mem_erase.mp hy
  have hyx := Finset.mem_erase.mp hyz.2
  exact ⟨y, hyx.2, hyx.1, hyz.1⟩

lemma three_path_lemma {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} {K : Finset V}
    (hKcard : K.card = 3) (hKconn : IsConnectedSet G K)
    (hKcl : forall v, v ∈ K -> forall w : V, G.Adj v w -> w ∈ K ∨ w = a ∨ w = b)
    (hdeg : forall v, v ∈ K -> 3 <= G.degree v)
    (hKne : forall v, v ∈ K -> v ≠ a ∧ v ≠ b)
    (hha : exists u, u ∈ K ∧ G.Adj a u)
    (hhb : exists u, u ∈ K ∧ G.Adj b u) :
    exists x y z : V, x ∈ K ∧ y ∈ K ∧ z ∈ K ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      G.Adj a x ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z b := by
  classical
  obtain ⟨p, q, r, hpq_ne, hpr_ne, hqr_ne, hKeq⟩ := Finset.card_eq_three.mp hKcard
  have hpK : p ∈ K := by rw [hKeq]; simp
  have hqK : q ∈ K := by rw [hKeq]; simp
  have hrK : r ∈ K := by rw [hKeq]; simp
  have mem_split : forall v, v ∈ K -> v = p ∨ v = q ∨ v = r := by
    intro v hv; rw [hKeq] at hv; simpa using hv
  have nbr_k : forall u v, u ∈ K -> v ∈ K -> u ≠ v -> exists w, w ∈ K ∧ G.Adj u w := by
    intro u v hu hv huv
    obtain ⟨pth, hpth⟩ := hKconn.2 u hu v hv
    cases pth with
    | nil => exact absurd rfl huv
    | @cons _ y _ hadj rest =>
        exact ⟨y, hpth y (by simp [SimpleGraph.Walk.support_cons]), hadj⟩
  have hn_p : G.Adj p q ∨ G.Adj p r := by
    obtain ⟨w, hwK, hadj⟩ := nbr_k p q hpK hqK hpq_ne
    rcases mem_split w hwK with rfl | rfl | rfl
    · exact absurd hadj (G.loopless.irrefl _)
    · exact Or.inl hadj
    · exact Or.inr hadj
  have hn_q : G.Adj q p ∨ G.Adj q r := by
    obtain ⟨w, hwK, hadj⟩ := nbr_k q r hqK hrK hqr_ne
    rcases mem_split w hwK with rfl | rfl | rfl
    · exact Or.inl hadj
    · exact absurd hadj (G.loopless.irrefl _)
    · exact Or.inr hadj
  have hn_r : G.Adj r p ∨ G.Adj r q := by
    obtain ⟨w, hwK, hadj⟩ := nbr_k r p hrK hpK hpr_ne.symm
    rcases mem_split w hwK with rfl | rfl | rfl
    · exact Or.inl hadj
    · exact Or.inr hadj
    · exact absurd hadj (G.loopless.irrefl _)
  have hedge : (G.Adj p q ∧ G.Adj q r) ∨ (G.Adj p q ∧ G.Adj p r) ∨
      (G.Adj p r ∧ G.Adj q r) := by
    by_cases h1 : G.Adj p q
    · by_cases h2 : G.Adj p r
      · by_cases h3 : G.Adj q r
        · exact Or.inl ⟨h1, h3⟩
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · by_cases h3 : G.Adj q r
        · exact Or.inl ⟨h1, h3⟩
        · exfalso; rcases hn_r with h | h
          · exact h2 h.symm
          · exact h3 h.symm
    · by_cases h2 : G.Adj p r
      · by_cases h3 : G.Adj q r
        · exact Or.inr (Or.inr ⟨h2, h3⟩)
        · exfalso; rcases hn_q with h | h
          · exact h1 h.symm
          · exact h3 h
      · exfalso; rcases hn_p with h | h
        · exact h1 h
        · exact h2 h
  have leaf_ab : forall v w, v ∈ K -> w ∈ K ->
      (forall w', w' ∈ K -> G.Adj v w' -> w' = w) -> G.Adj v a ∧ G.Adj v b := by
    intro v w hvK hwK honly
    have hva : G.Adj v a := by
      by_contra hna
      have hsub : G.neighborFinset v ⊆ ({w, b} : Finset V) := by
        intro y hy
        have hadj : G.Adj v y := (G.mem_neighborFinset v y).mp hy
        rcases hKcl v hvK y hadj with hyK | hya | hyb
        · have hyw : y = w := honly y hyK hadj
          simp [hyw]
        · exact absurd (hya ▸ hadj) hna
        · simp [hyb]
      have hle : G.degree v <= 2 := by
        rw [← G.card_neighborFinset_eq_degree]
        refine le_trans (Finset.card_le_card hsub) ?_
        calc ({w, b} : Finset V).card <= ({b} : Finset V).card + 1 := Finset.card_insert_le w {b}
          _ = 2 := by simp
      have := hdeg v hvK
      omega
    have hvb : G.Adj v b := by
      by_contra hnb
      have hsub : G.neighborFinset v ⊆ ({w, a} : Finset V) := by
        intro y hy
        have hadj : G.Adj v y := (G.mem_neighborFinset v y).mp hy
        rcases hKcl v hvK y hadj with hyK | hya | hyb
        · have hyw : y = w := honly y hyK hadj
          simp [hyw]
        · simp [hya]
        · exact absurd (hyb ▸ hadj) hnb
      have hle : G.degree v <= 2 := by
        rw [← G.card_neighborFinset_eq_degree]
        refine le_trans (Finset.card_le_card hsub) ?_
        calc ({w, a} : Finset V).card <= ({a} : Finset V).card + 1 := Finset.card_insert_le w {a}
          _ = 2 := by simp
      have := hdeg v hvK
      omega
    exact ⟨hva, hvb⟩
  have tri_ext : forall v, v ∈ K -> G.Adj v a ∨ G.Adj v b := by
    intro v hvK
    by_contra h
    push Not at h
    have hsub : G.neighborFinset v ⊆ (K.erase v) := by
      intro y hy
      have hadj : G.Adj v y := (G.mem_neighborFinset v y).mp hy
      rcases hKcl v hvK y hadj with hyK | hya | hyb
      · refine Finset.mem_erase.mpr ⟨?_, hyK⟩
        intro hyv; exact G.loopless.irrefl v (by simpa [hyv] using hadj)
      · exact absurd (hya ▸ hadj) h.1
      · exact absurd (hyb ▸ hadj) h.2
    have hle : G.degree v <= 2 := by
      rw [← G.card_neighborFinset_eq_degree]
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hvK, hKcard] at hc
      omega
    have := hdeg v hvK
    omega
  have tri_case : G.Adj p q -> G.Adj p r -> G.Adj q r ->
      exists x y z : V, x ∈ K ∧ y ∈ K ∧ z ∈ K ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        G.Adj a x ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z b := by
    intro hpq hpr hqr
    have hcomplete : forall u v, u ∈ K -> v ∈ K -> u ≠ v -> G.Adj u v := by
      intro u v hu hv huv
      rcases mem_split u hu with rfl | rfl | rfl <;> rcases mem_split v hv with rfl | rfl | rfl
      · exact absurd rfl huv
      · exact hpq
      · exact hpr
      · exact hpq.symm
      · exact absurd rfl huv
      · exact hqr
      · exact hpr.symm
      · exact hqr.symm
      · exact absurd rfl huv
    obtain ⟨u, huK, hua⟩ := hha
    obtain ⟨v0, hv0K, hvb⟩ := hhb
    have hv0b : G.Adj v0 b := hvb.symm
    by_cases huv : u = v0
    · -- same vertex hits a and b
      have hother : exists w, w ∈ K ∧ w ≠ u := by
        have hpos : 0 < (K.erase u).card := by
          rw [Finset.card_erase_of_mem huK, hKcard]; omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        exact ⟨w, (Finset.mem_erase.mp hw).2, (Finset.mem_erase.mp hw).1⟩
      obtain ⟨w, hwK, hwu⟩ := hother
      obtain ⟨t, htK, htw, htu⟩ := third_in_card3 hKcard hwK huK hwu
      have hw_ext := tri_ext w hwK
      rcases hw_ext with hwa | hwb
      · refine ⟨w, t, u, hwK, htK, huK, htw.symm, hwu, htu, hwa.symm, ?_, ?_, ?_⟩
        · exact hcomplete w t hwK htK htw.symm
        · exact hcomplete t u htK huK htu
        · exact huv.symm ▸ hv0b
      · refine ⟨u, t, w, huK, htK, hwK, htu.symm, hwu.symm, htw, hua, ?_, ?_, hwb⟩
        · exact hcomplete u t huK htK htu.symm
        · exact hcomplete t w htK hwK htw
    · obtain ⟨y, hyK, hyu, hyv⟩ := third_in_card3 hKcard huK hv0K huv
      refine ⟨u, y, v0, huK, hyK, hv0K, hyu.symm, huv, hyv, hua, ?_, ?_, hv0b⟩
      · exact hcomplete u y huK hyK hyu.symm
      · exact hcomplete y v0 hyK hv0K hyv
  rcases hedge with ⟨hpq, hqr⟩ | ⟨hpq, hpr⟩ | ⟨hpr, hqr⟩
  · by_cases hpr : G.Adj p r
    · exact tri_case hpq hpr hqr
    · have honly_p : forall w', w' ∈ K -> G.Adj p w' -> w' = q := by
        intro w' hw' h
        rcases mem_split w' hw' with rfl | rfl | rfl
        · exact absurd h (G.loopless.irrefl _)
        · rfl
        · exact absurd h hpr
      have honly_r : forall w', w' ∈ K -> G.Adj r w' -> w' = q := by
        intro w' hw' h
        rcases mem_split w' hw' with rfl | rfl | rfl
        · exact absurd (h.symm) hpr
        · rfl
        · exact absurd h (G.loopless.irrefl _)
      have hp_ab := leaf_ab p q hpK hqK honly_p
      have hr_ab := leaf_ab r q hrK hqK honly_r
      exact ⟨p, q, r, hpK, hqK, hrK, hpq_ne, hpr_ne, hqr_ne,
        hp_ab.1.symm, hpq, hqr, hr_ab.2⟩
  · by_cases hqr : G.Adj q r
    · exact tri_case hpq hpr hqr
    · have honly_q : forall w', w' ∈ K -> G.Adj q w' -> w' = p := by
        intro w' hw' h
        rcases mem_split w' hw' with rfl | rfl | rfl
        · rfl
        · exact absurd h (G.loopless.irrefl _)
        · exact absurd h hqr
      have honly_r : forall w', w' ∈ K -> G.Adj r w' -> w' = p := by
        intro w' hw' h
        rcases mem_split w' hw' with rfl | rfl | rfl
        · rfl
        · exact absurd (h.symm) hqr
        · exact absurd h (G.loopless.irrefl _)
      have hq_ab := leaf_ab q p hqK hpK honly_q
      have hr_ab := leaf_ab r p hrK hpK honly_r
      refine ⟨q, p, r, hqK, hpK, hrK, hpq_ne.symm, hqr_ne, hpr_ne, ?_, ?_, ?_, hr_ab.2⟩
      · exact hq_ab.1.symm
      · exact hpq.symm
      · exact hpr
  · by_cases hpq : G.Adj p q
    · exact tri_case hpq hpr hqr
    · have honly_p : forall w', w' ∈ K -> G.Adj p w' -> w' = r := by
        intro w' hw' h
        rcases mem_split w' hw' with rfl | rfl | rfl
        · exact absurd h (G.loopless.irrefl _)
        · exact absurd h hpq
        · rfl
      have honly_q : forall w', w' ∈ K -> G.Adj q w' -> w' = r := by
        intro w' hw' h
        rcases mem_split w' hw' with rfl | rfl | rfl
        · exact absurd (h.symm) hpq
        · exact absurd h (G.loopless.irrefl _)
        · rfl
      have hp_ab := leaf_ab p r hpK hrK honly_p
      have hq_ab := leaf_ab q r hqK hrK honly_q
      refine ⟨p, r, q, hpK, hrK, hqK, hpr_ne, hpq_ne, hqr_ne.symm, ?_, ?_, ?_, hq_ab.2⟩
      · exact hp_ab.1.symm
      · exact hpr
      · exact hqr.symm

theorem _root_.WOWII190.missZ_socket_n9 {G : SimpleGraph V} [DecidableRel G.Adj]
    {z : V}
    (hcard9 : Fintype.card V = 9)
    (hconn : G.Connected)
    (h2a : forall u : V, IsConnectedSet G (Finset.univ.erase u))
    (hrest : forall v : V, v ≠ z -> 3 <= G.degree v)
    (hdz : G.degree z < 3)
    (htough : IsOneTough (JoinK1 G)) :
    MissZSocket G z := by
  classical
  intro htrH hntr
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  -- degree z ≥ 2 and N(z) = {a,b}
  have hge2 : 2 <= G.degree z := by
    by_contra hlt
    have hpos : 1 <= G.degree z := degree_pos_of_connected G hconn z
    have h1 : G.degree z = 1 := by omega
    rw [← G.card_neighborFinset_eq_degree] at h1
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
    have hzw : G.Adj z w := (G.mem_neighborFinset z w).mp (hw ▸ Finset.mem_singleton_self w)
    have hex : exists u : V, u ≠ z ∧ u ≠ w := by
      by_contra hall
      push Not at hall
      have hsub : Finset.univ ⊆ ({z, w} : Finset V) := fun x _ => by
        by_cases hxz : x = z
        · subst hxz; simp
        · have hxw : x = w := hall x hxz
          simp [hxw]
      have hc := Finset.card_le_card hsub
      have hpair := Finset.card_insert_le z ({w} : Finset V)
      rw [Finset.card_singleton] at hpair
      rw [Finset.card_univ, hcard9] at hc
      omega
    obtain ⟨u, huz, huw⟩ := hex
    have hconnW := h2a w
    have hzmem : z ∈ Finset.univ.erase w := Finset.mem_erase.mpr ⟨hzw.ne, Finset.mem_univ z⟩
    have humem : u ∈ Finset.univ.erase w := Finset.mem_erase.mpr ⟨huw, Finset.mem_univ u⟩
    obtain ⟨p, hp⟩ := hconnW.2 z hzmem u humem
    cases p with
    | nil => exact huz rfl
    | @cons _ y _ hadj rest =>
        have hyw : y = w := by
          have hyN : y ∈ ({w} : Finset V) := hw ▸ (G.mem_neighborFinset z y).mpr hadj
          exact Finset.mem_singleton.mp hyN
        have hymem : y ∈ Finset.univ.erase w :=
          hp y (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))
        exact (Finset.mem_erase.mp hymem).1 hyw
  have hdz2 : G.degree z = 2 := by omega
  rw [← G.card_neighborFinset_eq_degree] at hdz2
  obtain ⟨a, b, hab, hNab⟩ := Finset.card_eq_two.mp hdz2
  have hza : G.Adj z a := (G.mem_neighborFinset z a).mp (hNab ▸ Finset.mem_insert_self a _)
  have hzb : G.Adj z b := (G.mem_neighborFinset z b).mp (hNab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have haz : a ≠ z := hza.ne.symm
  have hbz : b ≠ z := hzb.ne.symm
  have hzN : forall w : V, G.Adj z w -> w = a ∨ w = b := by
    intro w hw
    have hwN : w ∈ G.neighborFinset z := (G.mem_neighborFinset z w).mpr hw
    rw [hNab] at hwN
    simpa using hwN
  let C : Finset V := Finset.univ \ ({a, b} : Finset V)
  have hCcard : C.card = 7 := by
    have hsub : ({a, b} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    rw [show C = Finset.univ \ ({a, b} : Finset V) from rfl, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hsub, Finset.card_univ, hcard9]
    have h2ab : ({a, b} : Finset V).card = 2 := by simp [hab]
    rw [h2ab]
  have hzC : z ∈ C := by
    rw [show C = Finset.univ \ ({a, b} : Finset V) from rfl, Finset.mem_sdiff]
    exact ⟨Finset.mem_univ z, by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => haz h.symm, fun h => hbz h.symm⟩⟩
  have hCz_eq : compOf G C z = {z} := by
    apply Finset.Subset.antisymm
    · intro v hv
      rw [Finset.mem_singleton]
      have hvC : v ∈ C := (Finset.mem_filter.mp hv).1
      have hr : ReachIn G C z v := (Finset.mem_filter.mp hv).2
      rcases hr with ⟨p, hp⟩
      cases p with
      | nil => rfl
      | @cons _ y _ hadj rest =>
          exfalso
          have hyC : y ∈ C := hp y (by simp [SimpleGraph.Walk.support_cons])
          rcases hzN y hadj with rfl | rfl
          · exact (Finset.mem_sdiff.mp hyC).2 (by simp)
          · exact (Finset.mem_sdiff.mp hyC).2 (by simp)
    · intro v hv
      rw [Finset.mem_singleton] at hv
      subst v
      exact Finset.mem_filter.mpr ⟨hzC, reachIn_refl hzC⟩
  have hCz_mem : compOf G C z ∈ compSet G C := Finset.mem_image_of_mem _ hzC
  let O : Finset (Finset V) := (compSet G C).erase (compOf G C z)
  have hOcard_le : O.card <= 2 := by
    have h3 := oneTough_joinK1_comps_le_three G htough hab hza.ne hzb.ne
    have h3' : (compSet G C).card <= 3 := by simpa [C] using h3
    have hpos : 0 < (compSet G C).card := Finset.card_pos.mpr ⟨compOf G C z, hCz_mem⟩
    have hc : O.card = (compSet G C).card - 1 := by
      simpa [O] using Finset.card_erase_of_mem hCz_mem
    omega
  have hzCsub : ({z} : Finset V) ⊆ C := by
    intro v hv; rw [Finset.mem_singleton] at hv; subst v; exact hzC
  have hCz_card : (C \ {z}).card = 6 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hzCsub, hCcard]
    simp
  have hO_ne : O.Nonempty := by
    have hne : (C \ {z}).Nonempty := Finset.card_pos.mp (by rw [hCz_card]; omega)
    obtain ⟨x, hx⟩ := hne
    have hxC : x ∈ C := (Finset.mem_sdiff.mp hx).1
    have hxz : x ≠ z := by
      intro h; apply (Finset.mem_sdiff.mp hx).2; simp [h]
    have hcomp_mem : compOf G C x ∈ compSet G C := Finset.mem_image_of_mem _ hxC
    have hcomp_ne : compOf G C x ≠ compOf G C z := by
      intro h
      have hxself : x ∈ compOf G C x := Finset.mem_filter.mpr ⟨hxC, reachIn_refl hxC⟩
      rw [h, hCz_eq, Finset.mem_singleton] at hxself
      exact hxz hxself
    exact ⟨compOf G C x, Finset.mem_erase.mpr ⟨hcomp_ne, hcomp_mem⟩⟩
  have hOcard_pos : 0 < O.card := Finset.card_pos.mpr hO_ne
  have hOcases : O.card = 1 ∨ O.card = 2 := by omega
  rcases hOcases with hO1 | hO2
  · -- exactly one component besides {z}
    obtain ⟨K, hOeq⟩ := Finset.card_eq_one.mp hO1
    have hKO : K ∈ O := by rw [hOeq]; simp
    obtain ⟨x, hxC, hKdef, hKsub, hzK, hxz⟩ := compO_props hCz_eq hKO
    have hxK : x ∈ K := by
      rw [hKdef]; exact Finset.mem_filter.mpr ⟨hxC, reachIn_refl hxC⟩
    have hK_eq : K = C \ {z} := by
      apply Finset.Subset.antisymm
      · intro v hv
        refine Finset.mem_sdiff.mpr ⟨hKsub hv, ?_⟩
        simp only [Finset.mem_singleton]
        intro h; exact hzK (h ▸ hv)
      · intro v hv
        have hvC : v ∈ C := (Finset.mem_sdiff.mp hv).1
        have hvz : v ≠ z := by
          intro h; apply (Finset.mem_sdiff.mp hv).2; simp [h]
        have hcomp_mem : compOf G C v ∈ compSet G C := Finset.mem_image_of_mem _ hvC
        have hcomp_ne : compOf G C v ≠ compOf G C z := by
          intro h
          have hvself : v ∈ compOf G C v := Finset.mem_filter.mpr ⟨hvC, reachIn_refl hvC⟩
          rw [h, hCz_eq, Finset.mem_singleton] at hvself
          exact hvz hvself
        have hcompO : compOf G C v ∈ O := Finset.mem_erase.mpr ⟨hcomp_ne, hcomp_mem⟩
        rw [hOeq] at hcompO
        have hcompK : compOf G C v = K := by simpa using hcompO
        rw [← hcompK]
        exact Finset.mem_filter.mpr ⟨hvC, reachIn_refl hvC⟩
    have hKcard : K.card = 6 := by rw [hK_eq, hCz_card]
    have hKall : forall v, v ∈ K ↔ v ≠ a ∧ v ≠ b ∧ v ≠ z := by
      intro v
      rw [hK_eq]
      constructor
      · intro hv
        have hvC : v ∈ C := (Finset.mem_sdiff.mp hv).1
        have hvz : v ≠ z := by
          intro h; apply (Finset.mem_sdiff.mp hv).2; simp [h]
        have hvab : v ∉ ({a, b} : Finset V) := (Finset.mem_sdiff.mp hvC).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvab
        exact ⟨hvab.1, hvab.2, hvz⟩
      · intro h
        rcases h with ⟨hva, hvb, hvz⟩
        refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, ?_⟩
          simp [hva, hvb]
        · simp [hvz]
    have hKconn : IsConnectedSet G K := by
      rw [hKdef]; exact isConnectedSet_compOf hxC
    have hKcl : forall v, v ∈ K -> forall w : V, G.Adj v w -> w ∈ K ∨ w = a ∨ w = b := by
      intro v hv w hvw
      have hv' : v ∈ compOf G C x := by rw [hKdef] at hv; exact hv
      rcases compOf_delZ_neighbor_sub hv' hvw with h | h | h
      · left; rw [hKdef]; exact h
      · right; left; exact h
      · right; right; exact h
    exact missZ_of_six_comp hcard9 hKcard hKconn hKall hKcl hab haz hbz hza hzb hzN hrest hntr htrH
  · -- two components K1,K2
    obtain ⟨K1, K2, hK12, hOeq⟩ := Finset.card_eq_two.mp hO2
    have hK1O : K1 ∈ O := by rw [hOeq]; simp
    have hK2O : K2 ∈ O := by rw [hOeq]; simp [hK12.symm]
    obtain ⟨x1, hx1C, hK1def, hK1sub, hzK1, hxz1⟩ := compO_props hCz_eq hK1O
    obtain ⟨x2, hx2C, hK2def, hK2sub, hzK2, hxz2⟩ := compO_props hCz_eq hK2O
    have hdisj_comp : Disjoint (compOf G C x1) (compOf G C x2) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have hr1 : ReachIn G C x1 v := (Finset.mem_filter.mp hv1).2
      have hr2 : ReachIn G C x2 v := (Finset.mem_filter.mp hv2).2
      have heq : compOf G C x1 = compOf G C x2 := by
        rw [compOf_eq_of_reachIn hr1, compOf_eq_of_reachIn hr2]
      exact hK12 (by rw [hK1def, hK2def, heq])
    have hdisjK : Disjoint K1 K2 := by
      rw [hK1def, hK2def]; exact hdisj_comp
    have hcov : forall v, v ∈ C -> v = z ∨ v ∈ compOf G C x1 ∨ v ∈ compOf G C x2 := by
      intro v hvC
      by_cases hvz : v = z
      · exact Or.inl hvz
      · have hcomp_mem : compOf G C v ∈ compSet G C := Finset.mem_image_of_mem _ hvC
        have hcomp_ne : compOf G C v ≠ compOf G C z := by
          intro h
          have hvself : v ∈ compOf G C v := Finset.mem_filter.mpr ⟨hvC, reachIn_refl hvC⟩
          rw [h, hCz_eq, Finset.mem_singleton] at hvself
          exact hvz hvself
        have hcompO : compOf G C v ∈ O := Finset.mem_erase.mpr ⟨hcomp_ne, hcomp_mem⟩
        rw [hOeq] at hcompO
        simp only [Finset.mem_insert, Finset.mem_singleton] at hcompO
        have hvself : v ∈ compOf G C v := Finset.mem_filter.mpr ⟨hvC, reachIn_refl hvC⟩
        rcases hcompO with h1 | h2
        · right; left
          have hvK1 : v ∈ K1 := by rwa [h1] at hvself
          simpa [hK1def] using hvK1
        · right; right
          have hvK2 : v ∈ K2 := by rwa [h2] at hvself
          simpa [hK2def] using hvK2
    have hcover : C \ {z} ⊆ K1 ∪ K2 := by
      intro v hv
      have hvC : v ∈ C := (Finset.mem_sdiff.mp hv).1
      have hvz : v ≠ z := by
        intro h; apply (Finset.mem_sdiff.mp hv).2; simp [h]
      rcases hcov v hvC with h | h1 | h2
      · exact absurd h hvz
      · exact Finset.mem_union.mpr (Or.inl (by rwa [hK1def]))
      · exact Finset.mem_union.mpr (Or.inr (by rwa [hK2def]))
    have hUeq : K1 ∪ K2 = C \ {z} := by
      apply Finset.Subset.antisymm
      · intro v hv
        rcases Finset.mem_union.mp hv with h1 | h2
        · refine Finset.mem_sdiff.mpr ⟨hK1sub h1, ?_⟩
          simp only [Finset.mem_singleton]
          intro h; exact hzK1 (h ▸ h1)
        · refine Finset.mem_sdiff.mpr ⟨hK2sub h2, ?_⟩
          simp only [Finset.mem_singleton]
          intro h; exact hzK2 (h ▸ h2)
      · exact hcover
    have hsum : K1.card + K2.card = 6 := by
      have hc := congrArg Finset.card hUeq
      rw [Finset.card_union_of_disjoint hdisjK, hCz_card] at hc
      omega
    have hK1ge : 2 <= K1.card := by
      have h := compOf_delZ_card_ge_two (a := a) (b := b) (z := z) (x := x1) hrest hx1C hxz1
      simpa [hK1def] using h
    have hK2ge : 2 <= K2.card := by
      have h := compOf_delZ_card_ge_two (a := a) (b := b) (z := z) (x := x2) hrest hx2C hxz2
      simpa [hK2def] using h
    have hcases : K1.card = 2 ∨ K2.card = 2 ∨ (K1.card = 3 ∧ K2.card = 3) := by omega
    rcases hcases with hc1 | hc2 | hc33
    · have hK1c : (compOf G C x1).card = 2 := by simpa [hK1def] using hc1
      have hK2c : (compOf G C x2).card = 4 := by
        have h : K2.card = 4 := by omega
        simpa [hK2def] using h
      exact missZ_cds_of_two_four hcard9 h2a hza hzb hzN hrest hntr hab
        hx1C hxz1 hx2C hxz2 hK1c hK2c hdisj_comp hcov
    · have hK2c : (compOf G C x2).card = 2 := by simpa [hK2def] using hc2
      have hK1c : (compOf G C x1).card = 4 := by
        have h : K1.card = 4 := by omega
        simpa [hK1def] using h
      have hdisj' : Disjoint (compOf G C x2) (compOf G C x1) := hdisj_comp.symm
      have hcov' : forall v, v ∈ C -> v = z ∨ v ∈ compOf G C x2 ∨ v ∈ compOf G C x1 := by
        intro v hv
        rcases hcov v hv with h | h1 | h2
        · exact Or.inl h
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl h2)
      exact missZ_cds_of_two_four hcard9 h2a hza hzb hzN hrest hntr hab
        hx2C hxz2 hx1C hxz1 hK2c hK1c hdisj' hcov'
    · -- (3,3): both remaining components have 3 vertices
      obtain ⟨hK13, hK23⟩ := hc33
      have hKconn1 : IsConnectedSet G K1 := by
        rw [hK1def]; exact isConnectedSet_compOf hx1C
      have hKconn2 : IsConnectedSet G K2 := by
        rw [hK2def]; exact isConnectedSet_compOf hx2C
      have hKcl1 : forall v, v ∈ K1 -> forall w : V, G.Adj v w -> w ∈ K1 ∨ w = a ∨ w = b := by
        intro v hv w hvw
        have hv' : v ∈ compOf G C x1 := by rw [hK1def] at hv; exact hv
        rcases compOf_delZ_neighbor_sub hv' hvw with h | h | h
        · left; rw [hK1def]; exact h
        · right; left; exact h
        · right; right; exact h
      have hKcl2 : forall v, v ∈ K2 -> forall w : V, G.Adj v w -> w ∈ K2 ∨ w = a ∨ w = b := by
        intro v hv w hvw
        have hv' : v ∈ compOf G C x2 := by rw [hK2def] at hv; exact hv
        rcases compOf_delZ_neighbor_sub hv' hvw with h | h | h
        · left; rw [hK2def]; exact h
        · right; left; exact h
        · right; right; exact h
      have hKne1 : forall v, v ∈ K1 -> v ≠ a ∧ v ≠ b := by
        intro v hv
        have hvab : v ∉ ({a, b} : Finset V) := (Finset.mem_sdiff.mp (hK1sub hv)).2
        simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hvab
      have hKne2 : forall v, v ∈ K2 -> v ≠ a ∧ v ≠ b := by
        intro v hv
        have hvab : v ∉ ({a, b} : Finset V) := (Finset.mem_sdiff.mp (hK2sub hv)).2
        simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hvab
      have hdeg1 : forall v, v ∈ K1 -> 3 <= G.degree v := by
        intro v hv
        exact hrest v (fun h => hzK1 (by rw [← h]; exact hv))
      have hdeg2 : forall v, v ∈ K2 -> 3 <= G.degree v := by
        intro v hv
        exact hrest v (fun h => hzK2 (by rw [← h]; exact hv))
      have hha1 : exists u, u ∈ K1 ∧ G.Adj a u := by
        obtain ⟨y, hy, hadj⟩ := compOf_delZ_hits_a (G := G) (a := a) (b := b) (z := z) (x := x1) h2a hza hzb hzN hx1C hxz1
        exact ⟨y, by simpa [hK1def] using hy, hadj.symm⟩
      have hhb1 : exists u, u ∈ K1 ∧ G.Adj b u := by
        obtain ⟨y, hy, hadj⟩ := compOf_delZ_hits_b (G := G) (a := a) (b := b) (z := z) (x := x1) h2a hza hzb hzN hx1C hxz1
        exact ⟨y, by simpa [hK1def] using hy, hadj.symm⟩
      have hha2 : exists u, u ∈ K2 ∧ G.Adj a u := by
        obtain ⟨y, hy, hadj⟩ := compOf_delZ_hits_a (G := G) (a := a) (b := b) (z := z) (x := x2) h2a hza hzb hzN hx2C hxz2
        exact ⟨y, by simpa [hK2def] using hy, hadj.symm⟩
      have hhb2 : exists u, u ∈ K2 ∧ G.Adj b u := by
        obtain ⟨y, hy, hadj⟩ := compOf_delZ_hits_b (G := G) (a := a) (b := b) (z := z) (x := x2) h2a hza hzb hzN hx2C hxz2
        exact ⟨y, by simpa [hK2def] using hy, hadj.symm⟩
      obtain ⟨x1p, y1, z1, hx1pK1, hy1K1, hz1K1, hx1py1, hx1pz1, hy1z1, hax1p, hx1py1adj, hy1z1adj, hz1b⟩ :=
        three_path_lemma hK13 hKconn1 hKcl1 hdeg1 hKne1 hha1 hhb1
      obtain ⟨x2p, y2, z2, hx2pK2, hy2K2, hz2K2, hx2py2, hx2pz2, hy2z2, hax2p, hx2py2adj, hy2z2adj, hz2b⟩ :=
        three_path_lemma hK23 hKconn2 hKcl2 hdeg2 hKne2 hha2 hhb2
      have hdisj12 : forall v, v ∈ K1 -> v ∈ K2 -> False := by
        have h := Finset.disjoint_left.mp hdisjK
        intro v hv1 hv2
        exact h hv1 hv2
      have hK1ne_z : forall v, v ∈ K1 -> v ≠ z := fun v hv h => hzK1 (by rw [← h]; exact hv)
      have hK2ne_z : forall v, v ∈ K2 -> v ≠ z := fun v hv h => hzK2 (by rw [← h]; exact hv)
      let seq : Fin 9 -> V := fun i =>
        match i.1 with
        | 0 => x1p | 1 => y1 | 2 => z1 | 3 => b | 4 => z | 5 => a | 6 => x2p | 7 => y2 | _ => z2
      have hne_0_1 : x1p ≠ y1 := hx1py1
      have hne_0_2 : x1p ≠ z1 := hx1pz1
      have hne_0_3 : x1p ≠ b := (hKne1 x1p hx1pK1).2
      have hne_0_4 : x1p ≠ z := hK1ne_z x1p hx1pK1
      have hne_0_5 : x1p ≠ a := (hKne1 x1p hx1pK1).1
      have hne_0_6 : x1p ≠ x2p := by intro h; exact hdisj12 x1p hx1pK1 (by rw [h]; exact hx2pK2)
      have hne_0_7 : x1p ≠ y2 := by intro h; exact hdisj12 x1p hx1pK1 (by rw [h]; exact hy2K2)
      have hne_0_8 : x1p ≠ z2 := by intro h; exact hdisj12 x1p hx1pK1 (by rw [h]; exact hz2K2)
      have hne_1_2 : y1 ≠ z1 := hy1z1
      have hne_1_3 : y1 ≠ b := (hKne1 y1 hy1K1).2
      have hne_1_4 : y1 ≠ z := hK1ne_z y1 hy1K1
      have hne_1_5 : y1 ≠ a := (hKne1 y1 hy1K1).1
      have hne_1_6 : y1 ≠ x2p := by intro h; exact hdisj12 y1 hy1K1 (by rw [h]; exact hx2pK2)
      have hne_1_7 : y1 ≠ y2 := by intro h; exact hdisj12 y1 hy1K1 (by rw [h]; exact hy2K2)
      have hne_1_8 : y1 ≠ z2 := by intro h; exact hdisj12 y1 hy1K1 (by rw [h]; exact hz2K2)
      have hne_2_3 : z1 ≠ b := (hKne1 z1 hz1K1).2
      have hne_2_4 : z1 ≠ z := hK1ne_z z1 hz1K1
      have hne_2_5 : z1 ≠ a := (hKne1 z1 hz1K1).1
      have hne_2_6 : z1 ≠ x2p := by intro h; exact hdisj12 z1 hz1K1 (by rw [h]; exact hx2pK2)
      have hne_2_7 : z1 ≠ y2 := by intro h; exact hdisj12 z1 hz1K1 (by rw [h]; exact hy2K2)
      have hne_2_8 : z1 ≠ z2 := by intro h; exact hdisj12 z1 hz1K1 (by rw [h]; exact hz2K2)
      have hne_3_4 : b ≠ z := hbz
      have hne_3_5 : b ≠ a := hab.symm
      have hne_3_6 : b ≠ x2p := ((hKne2 x2p hx2pK2).2).symm
      have hne_3_7 : b ≠ y2 := ((hKne2 y2 hy2K2).2).symm
      have hne_3_8 : b ≠ z2 := ((hKne2 z2 hz2K2).2).symm
      have hne_4_5 : z ≠ a := haz.symm
      have hne_4_6 : z ≠ x2p := (hK2ne_z x2p hx2pK2).symm
      have hne_4_7 : z ≠ y2 := (hK2ne_z y2 hy2K2).symm
      have hne_4_8 : z ≠ z2 := (hK2ne_z z2 hz2K2).symm
      have hne_5_6 : a ≠ x2p := ((hKne2 x2p hx2pK2).1).symm
      have hne_5_7 : a ≠ y2 := ((hKne2 y2 hy2K2).1).symm
      have hne_5_8 : a ≠ z2 := ((hKne2 z2 hz2K2).1).symm
      have hne_6_7 : x2p ≠ y2 := hx2py2
      have hne_6_8 : x2p ≠ z2 := hx2pz2
      have hne_7_8 : y2 ≠ z2 := hy2z2
      have hseq_inj : Function.Injective seq := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp only [seq] at hij
        all_goals first
          | rfl
          | decide
          | (exfalso; first | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption))
      have hadjseq : forall i : Fin 8, G.Adj (seq i.castSucc) (seq i.succ) := by
        intro i
        fin_cases i <;> simp [seq] <;>
          first | exact hx1py1adj | exact hy1z1adj | exact hz1b | exact hzb.symm | exact hza | exact hax2p | exact hx2py2adj | exact hy2z2adj
      let P : PathVec G 8 := ⟨seq, hseq_inj, hadjseq⟩
      have htrG : IsTraceable G := by
        refine ⟨P.f 0, P.f (Fin.last 8), PathVec.toWalkAux 8 P.f P.adj, ?_⟩
        exact PathVec.isHamiltonian_of_card_eq P (by omega)
      exact (hntr htrG).elim

end WOWII190.S3MissZT1
