import WOWII190.R40_S3_MissZ_T1

namespace WOWII190.S3MissZT1

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma hasBit_nbK_eq {p u v : Nat} (hv : v < 6) :
    hasBit (nbK p u) v = hasBit p (6 * u + v) := by
  rw [hasBit_eq_testBit, hasBit_eq_testBit, nbK, Nat.testBit_and, Nat.testBit_shiftRight]
  have h63 : (63 : Nat).testBit v = true := by
    interval_cases v <;> decide
  simp [h63]

lemma any_range_spec {n : Nat} {p : Nat -> Bool}
    (h : (List.range n).any p = true) : ∃ i, i < n ∧ p i = true := by
  obtain ⟨i, hi, hp⟩ := List.any_eq_true.mp h
  exact ⟨i, List.mem_range.mp hi, hp⟩

lemma all_range_spec {n : Nat} {p : Nat -> Bool}
    (h : (List.range n).all p = true) : ∀ i, i < n -> p i = true := by
  intro i hi
  exact (List.all_eq_true.mp h) i (List.mem_range.mpr hi)

lemma pathOrderOKd_adj_get (p s0 s1 s2 s3 s4 s5 ab : Nat) :
    forall (o : List Nat), pathOrderOKd p s0 s1 s2 s3 s4 s5 ab o = true ->
      forall (i : Nat) (hi : i + 1 < o.length),
        edgeGd p s0 s1 s2 s3 s4 s5 ab
          (o.get (Fin.mk i (Nat.lt_of_succ_lt hi)))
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
              simp only [pathOrderOKd, Bool.and_eq_true] at h
              simpa using h.1
          | succ k =>
              have hk : k + 1 < (b :: u).length := by simpa using hi
              have hres := ih (by
                simp only [pathOrderOKd, Bool.and_eq_true] at h
                exact h.2) k hk
              simpa using hres

lemma isTraceable_of_candidate_any {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcardV : Fintype.card V = 9)
    (e : Fin 9 -> V) (he : Function.Injective e)
    (p s0 s1 s2 s3 s4 s5 ab : Nat)
    (hE : forall (u v : Nat) (hu : u < 9) (hv : v < 9),
      (edgeGd p s0 s1 s2 s3 s4 s5 ab u v = true) <->
        G.Adj (e ⟨u, hu⟩) (e ⟨v, hv⟩))
    (cands : List (List Nat))
    (hcand : cands.all (fun o => o.length == 9 && o.Nodup && o.all (fun x => x < 9)) = true)
    (h : cands.any (pathOrderOKd p s0 s1 s2 s3 s4 s5 ab) = true) :
    IsTraceable G := by
  obtain ⟨o, ho_mem, ho_ok⟩ := List.any_eq_true.mp h
  have ho_props := (List.all_eq_true.mp hcand) o ho_mem
  simp only [Bool.and_eq_true, beq_iff_eq] at ho_props
  obtain ⟨⟨hlen, hnd0⟩, hall⟩ := ho_props
  have hnd : o.Nodup := of_decide_eq_true hnd0
  have hlt : forall x, x ∈ o -> x < 9 := by
    intro x hx
    exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)
  let castLen : Fin 9 -> Fin o.length := fun i => ⟨i.1, by omega⟩
  let g : Fin 9 -> V := fun i =>
    e ⟨o.get (castLen i), hlt _ (List.get_mem o (castLen i))⟩
  have hginj : Function.Injective g := by
    intro i j hij
    have hget := List.nodup_iff_injective_getElem.mp hnd
    have heq_fin : (⟨o.get (castLen i), hlt _ (List.get_mem o (castLen i))⟩ : Fin 9) =
        ⟨o.get (castLen j), hlt _ (List.get_mem o (castLen j))⟩ := by
      apply he
      exact hij
    have hval : o.get (castLen i) = o.get (castLen j) := congrArg Fin.val heq_fin
    have hi : castLen i = castLen j := hget (by
      simpa [castLen] using hval)
    exact Fin.ext (by simpa [castLen] using congrArg Fin.val hi)
  have hgadj : forall i : Fin 8, G.Adj (g i.castSucc) (g i.succ) := by
    intro i
    have hi_len : i.1 + 1 < o.length := by
      have : i.1 < 8 := i.isLt
      omega
    have hedge := pathOrderOKd_adj_get p s0 s1 s2 s3 s4 s5 ab o ho_ok i.1 hi_len
    have hu : o.get (Fin.mk i.1 (Nat.lt_of_succ_lt hi_len)) < 9 :=
      hlt _ (List.get_mem o _)
    have hv : o.get (Fin.mk (i.1 + 1) hi_len) < 9 :=
      hlt _ (List.get_mem o _)
    have hadj := (hE _ _ hu hv).mp hedge
    have hgc : g i.castSucc = e ⟨o.get (Fin.mk i.1 (Nat.lt_of_succ_lt hi_len)),
        hlt _ (List.get_mem o _)⟩ := by
      simp [g, castLen]
    have hgs : g i.succ = e ⟨o.get (Fin.mk (i.1 + 1) hi_len),
        hlt _ (List.get_mem o _)⟩ := by
      simp [g, castLen]
    simpa [hgc, hgs] using hadj
  let P : PathVec G 8 := ⟨g, hginj, hgadj⟩
  exact isTraceable_of_pathVec_card G P (by rw [hcardV])

lemma isTraceable_of_simpleCover5d {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcardV : Fintype.card V = 9)
    (e : Fin 9 -> V) (he : Function.Injective e)
    (p s0 s1 s2 s3 s4 s5 ab : Nat)
    (hE : forall (u v : Nat) (hu : u < 9) (hv : v < 9),
      (edgeGd p s0 s1 s2 s3 s4 s5 ab u v = true) <->
        G.Adj (e ⟨u, hu⟩) (e ⟨v, hv⟩))
    (h : simpleCover5d p s0 s1 s2 s3 s4 s5 ab = true) : IsTraceable G :=
  isTraceable_of_candidate_any hcardV e he p s0 s1 s2 s3 s4 s5 ab hE
    candidateList5 candidateList5_perm (by simpa [simpleCover5d] using h)

lemma isTraceable_of_simpleCover4d {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcardV : Fintype.card V = 9)
    (e : Fin 9 -> V) (he : Function.Injective e)
    (p s0 s1 s2 s3 s4 s5 ab : Nat)
    (hE : forall (u v : Nat) (hu : u < 9) (hv : v < 9),
      (edgeGd p s0 s1 s2 s3 s4 s5 ab u v = true) <->
        G.Adj (e ⟨u, hu⟩) (e ⟨v, hv⟩))
    (h : simpleCover4d p s0 s1 s2 s3 s4 s5 ab = true) : IsTraceable G := by
  have hcand : candidateList4.all (fun o =>
      o.length == 9 && o.Nodup && o.all (fun x => x < 9)) = true := by decide
  exact isTraceable_of_candidate_any hcardV e he p s0 s1 s2 s3 s4 s5 ab hE
    candidateList4 hcand (by simpa [simpleCover4d] using h)


lemma goodVd_unpack (p s0 s1 s2 s3 s4 s5 ab : Nat)
    (h : goodVd p s0 s1 s2 s3 s4 s5 ab = true) :
    fCnt s0 s1 s2 s3 s4 s5 < 2 ∧
    ∃ v, v < 6 ∧
      ((if ab = 1 then (inAv s0 s1 s2 s3 s4 s5 v || inBv s0 s1 s2 s3 s4 s5 v)
        else (inAv s0 s1 s2 s3 s4 s5 v && inBv s0 s1 s2 s3 s4 s5 v)) = true) ∧
      (forall w, w < 6 ->
        (sAt s0 s1 s2 s3 s4 s5 w != 0) = true ∨
        hasBit (nbK p v) w = true) := by
  unfold goodVd at h
  by_cases hf : fCnt s0 s1 s2 s3 s4 s5 >= 2
  · simp [hf] at h
  · simp only [hf, if_false, Bool.false_eq_true] at h
    obtain ⟨v, hv_mem, hv_ok⟩ := List.any_eq_true.mp h
    have hv6 : v < 6 := List.mem_range.mp hv_mem
    simp only [Bool.and_eq_true] at hv_ok
    obtain ⟨hconn, hadjF⟩ := hv_ok
    refine ⟨by omega, v, hv6, hconn, ?_⟩
    intro w hw
    have hwA := (List.all_eq_true.mp hadjF) w (List.mem_range.mpr hw)
    by_cases hs : (sAt s0 s1 s2 s3 s4 s5 w != 0) = true
    · exact Or.inl hs
    · right
      simpa [hs] using hwA

lemma reachIn_adj {G : SimpleGraph V} {D : Finset V} {x y : V}
    (hxy : G.Adj x y) (hx : x ∈ D) (hy : y ∈ D) : ReachIn G D x y := by
  refine ⟨SimpleGraph.Walk.cons hxy SimpleGraph.Walk.nil, ?_⟩
  intro t ht
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
    List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> assumption

lemma reachIn_adj2 {G : SimpleGraph V} {D : Finset V} {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) :
    ReachIn G D x z := by
  refine ⟨SimpleGraph.Walk.cons hxy (SimpleGraph.Walk.cons hyz SimpleGraph.Walk.nil), ?_⟩
  intro t ht
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
    List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> assumption

lemma missZCds_of_goodVd {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcardV : Fintype.card V = 9)
    (e : Fin 9 -> V) (he : Function.Injective e) (hesurj : Function.Surjective e)
    (p s0 s1 s2 s3 s4 s5 ab : Nat)
    (hslt : forall v, v < 6 -> sAt s0 s1 s2 s3 s4 s5 v < 4)
    (hE : forall (u v : Nat) (hu : u < 9) (hv : v < 9),
      (edgeGd p s0 s1 s2 s3 s4 s5 ab u v = true) <->
        G.Adj (e ⟨u, hu⟩) (e ⟨v, hv⟩))
    (hab_enc : (ab = 1) <-> G.Adj (e ⟨6, by decide⟩) (e ⟨7, by decide⟩))
    (hza : G.Adj (e ⟨8, by decide⟩) (e ⟨6, by decide⟩))
    (hgood : goodVd p s0 s1 s2 s3 s4 s5 ab = true) :
    exists D : Finset V, MissZCds G (e ⟨8, by decide⟩) D := by
  classical
  obtain ⟨hf, v, hv6, hconn, hadjF⟩ := goodVd_unpack p s0 s1 s2 s3 s4 s5 ab hgood
  have hv9 : v < 9 := by omega
  let ca : V := e ⟨6, by decide⟩
  let cb : V := e ⟨7, by decide⟩
  let cz : V := e ⟨8, by decide⟩
  let cv : V := e ⟨v, hv9⟩
  have h6 : (6 : Nat) < 9 := by decide
  have h7 : (7 : Nat) < 9 := by decide
  have h8 : (8 : Nat) < 9 := by decide
  have h_neq : ∀ i j : Fin 9, i ≠ j -> e i ≠ e j := by
    intro i j hij heq
    exact hij (he heq)
  have hE6 : ∀ (w : Nat) (hw : w < 6),
      (inAv s0 s1 s2 s3 s4 s5 w = true) <-> G.Adj ca (e ⟨w, by omega⟩) := by
    intro w hw
    have h := hE 6 w h6 (by omega)
    simpa [edgeGd, ca, hw] using h
  have hE7 : ∀ (w : Nat) (hw : w < 6),
      (inBv s0 s1 s2 s3 s4 s5 w = true) <-> G.Adj cb (e ⟨w, by omega⟩) := by
    intro w hw
    have h := hE 7 w h7 (by omega)
    simpa [edgeGd, cb, hw] using h
  have h_av_or_bv : G.Adj ca cv ∨ G.Adj cb cv := by
    by_cases hab1 : ab = 1
    · have hc := hconn
      simp only [if_pos hab1] at hc
      by_cases hA : inAv s0 s1 s2 s3 s4 s5 v = true
      · left
        have := (hE6 v hv6).mp hA
        simpa [cv] using this
      · right
        have hB : inBv s0 s1 s2 s3 s4 s5 v = true := by
          have hc' := hc
          simp [hA] at hc'
          exact hc'
        have := (hE7 v hv6).mp hB
        simpa [cv] using this
    · have hc := hconn
      simp only [if_neg hab1] at hc
      have hA : inAv s0 s1 s2 s3 s4 s5 v = true := by
        by_contra hAf
        have hAf' : inAv s0 s1 s2 s3 s4 s5 v = false := Bool.eq_false_iff.mpr hAf
        simp [hAf'] at hc
      exact Or.inl (by have := (hE6 v hv6).mp hA; simpa [cv] using this)
  have h_ab_or_both : G.Adj ca cb ∨ (G.Adj ca cv ∧ G.Adj cb cv) := by
    by_cases hab1 : ab = 1
    · exact Or.inl (by simpa [ca, cb] using hab_enc.mp hab1)
    · have hc := hconn
      simp only [if_neg hab1] at hc
      have hA : inAv s0 s1 s2 s3 s4 s5 v = true := by
        by_contra hAf
        have hAf' : inAv s0 s1 s2 s3 s4 s5 v = false := Bool.eq_false_iff.mpr hAf
        simp [hAf'] at hc
      have hB : inBv s0 s1 s2 s3 s4 s5 v = true := by
        by_contra hBf
        have hBf' : inBv s0 s1 s2 s3 s4 s5 v = false := Bool.eq_false_iff.mpr hBf
        simp [hBf'] at hc
      exact Or.inr ⟨by have := (hE6 v hv6).mp hA; simpa [cv] using this,
        by have := (hE7 v hv6).mp hB; simpa [cv] using this⟩
  let D : Finset V := {ca, cb, cv}
  have hcaD : ca ∈ D := by simp [D]
  have hcbD : cb ∈ D := by simp [D]
  have hcvD : cv ∈ D := by simp [D]
  have h_neq_vals : ∀ x y : Nat, (hx : x < 9) -> (hy : y < 9) -> x ≠ y ->
      e ⟨x, hx⟩ ≠ e ⟨y, hy⟩ := by
    intro x y hx hy hxy heq
    exact hxy (congrArg Fin.val (he heq))
  have h_ne_ca_cb : ca ≠ cb := h_neq_vals 6 7 h6 h7 (by decide)
  have h_ne_ca_cv : ca ≠ cv := h_neq_vals 6 v h6 hv9 (by omega)
  have h_ne_cb_cv : cb ≠ cv := h_neq_vals 7 v h7 hv9 (by omega)
  have h_ne_cz_ca : cz ≠ ca := h_neq_vals 8 6 h8 h6 (by decide)
  have h_ne_cz_cb : cz ≠ cb := h_neq_vals 8 7 h8 h7 (by decide)
  have h_ne_cz_cv : cz ≠ cv := h_neq_vals 8 v h8 hv9 (by omega)
  refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
  · -- z not in D
    intro hzD
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hzD
    rcases hzD with h | h | h
    · exact h_ne_cz_ca h
    · exact h_ne_cz_cb h
    · exact h_ne_cz_cv h
  · -- connected
    have hto : ∀ x ∈ D, ReachIn G D x cv := by
      intro x hx
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · rcases h_av_or_bv with hav | hbv
        · exact reachIn_adj hav hcaD hcvD
        · rcases h_ab_or_both with hab | hb
          · exact reachIn_adj2 hab hbv hcaD hcbD hcvD
          · exact reachIn_adj hb.1 hcaD hcvD
      · rcases h_av_or_bv with hav | hbv
        · rcases h_ab_or_both with hab | hb
          · exact reachIn_adj2 hab.symm hav hcbD hcaD hcvD
          · exact reachIn_adj hb.2 hcbD hcvD
        · exact reachIn_adj hbv hcbD hcvD
      · exact reachIn_refl hcvD
    refine ⟨⟨cv, hcvD⟩, ?_⟩
    intro x hx y hy
    exact reachIn_trans (hto x hx) (reachIn_symm (hto y hy))
  · -- domination off z
    intro w hwz
    obtain ⟨i, rfl⟩ := hesurj w
    by_cases hi8 : i.1 = 8
    · exfalso
      apply hwz
      have hie : i = ⟨8, h8⟩ := Fin.ext hi8
      rw [hie]
    by_cases hi6eq : i.1 = 6
    · refine ⟨ca, hcaD, Or.inl ?_⟩
      have hie : i = ⟨6, h6⟩ := Fin.ext hi6eq
      rw [hie]
    by_cases hi7eq : i.1 = 7
    · refine ⟨cb, hcbD, Or.inl ?_⟩
      have hie : i = ⟨7, h7⟩ := Fin.ext hi7eq
      rw [hie]
    have hi6lt : i.1 < 6 := by
      have := i.isLt
      omega
    by_cases hs : (sAt s0 s1 s2 s3 s4 s5 i.1 != 0) = true
    · have hcode : sAt s0 s1 s2 s3 s4 s5 i.1 = 0 ∨ sAt s0 s1 s2 s3 s4 s5 i.1 = 1 ∨
          sAt s0 s1 s2 s3 s4 s5 i.1 = 2 ∨ sAt s0 s1 s2 s3 s4 s5 i.1 = 3 := by
        have := hslt i.1 hi6lt
        omega
      rcases hcode with h0 | h1 | h2 | h3
      · simp [h0] at hs
      · have hA : inAv s0 s1 s2 s3 s4 s5 i.1 = true := by
          simp [inAv, inA1, h1]
        have hadj := (hE6 i.1 hi6lt).mp hA
        have heq : e ⟨i.1, by omega⟩ = e i := by
          apply congrArg e; apply Fin.ext; rfl
        refine ⟨ca, hcaD, Or.inr ?_⟩
        simpa [heq] using hadj.symm
      · have hB : inBv s0 s1 s2 s3 s4 s5 i.1 = true := by
          simp [inBv, inB1, h2]
        have hadj := (hE7 i.1 hi6lt).mp hB
        have heq : e ⟨i.1, by omega⟩ = e i := by
          apply congrArg e; apply Fin.ext; rfl
        refine ⟨cb, hcbD, Or.inr ?_⟩
        simpa [heq] using hadj.symm
      · have hA : inAv s0 s1 s2 s3 s4 s5 i.1 = true := by
          simp [inAv, inA1, h3]
        have hadj := (hE6 i.1 hi6lt).mp hA
        have heq : e ⟨i.1, by omega⟩ = e i := by
          apply congrArg e; apply Fin.ext; rfl
        refine ⟨ca, hcaD, Or.inr ?_⟩
        simpa [heq] using hadj.symm
    · have hF : sAt s0 s1 s2 s3 s4 s5 i.1 = 0 := by
        by_contra hne
        have hnn : (sAt s0 s1 s2 s3 s4 s5 i.1 != 0) = true := by simp [hne]
        exact hs hnn
      have hbit : hasBit (nbK p v) i.1 = true := by
        rcases hadjF i.1 hi6lt with hs0 | hb
        · simp [hF] at hs0
        · exact hb
      have hGedge : edgeGd p s0 s1 s2 s3 s4 s5 ab v i.1 = true := by
        simp [edgeGd, hv6, hi6lt, hbit]
      have hedge := (hE v i.1 hv9 i.isLt).mp hGedge
      have heq : e ⟨i.1, by omega⟩ = e i := by
        apply congrArg e; apply Fin.ext; rfl
      refine ⟨cv, hcvD, Or.inr ?_⟩
      simpa [cv, heq] using hedge.symm
  · exact ⟨ca, hcaD, hza.symm⟩
  · have hcardD : D.card ≤ 3 := by
      have h : ({ca, cb, cv} : Finset V).card ≤ 3 := by
        calc ({ca, cb, cv} : Finset V).card ≤ ({cb, cv} : Finset V).card + 1 :=
              Finset.card_insert_le ca {cb, cv}
          _ ≤ ({cv} : Finset V).card + 1 + 1 := by
              have := Finset.card_insert_le cb {cv}
              omega
          _ = 3 := by simp
      exact h
    omega


lemma not_isTraceable_induce_of_indep5Hd {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcardV : Fintype.card V = 9)
    (e : Fin 9 -> V) (he : Function.Injective e)
    (p s0 s1 s2 s3 s4 s5 ab : Nat)
    (hE : forall (u v : Nat) (hu : u < 9) (hv : v < 9),
      (edgeGd p s0 s1 s2 s3 s4 s5 ab u v = true) <->
        G.Adj (e ⟨u, hu⟩) (e ⟨v, hv⟩))
    (hind : indep5Hd p s0 s1 s2 s3 s4 s5 ab = true) :
    ¬ IsTraceable (G.induce {v : V | v ≠ e ⟨8, by decide⟩}) := by
  classical
  let z : V := e ⟨8, by decide⟩
  unfold indep5Hd at hind
  obtain ⟨m, hm_mem, hm_ok⟩ := List.any_eq_true.mp hind
  have hm256 : m < 256 := List.mem_range.mp hm_mem
  simp only [Bool.and_eq_true, beq_iff_eq] at hm_ok
  obtain ⟨hcnt, hindep⟩ := hm_ok
  have hindep' : (List.range 8).all (fun i =>
      !hasBit m i || (List.range 8).all (fun j =>
        i == j || !hasBit m j || !edgeGd p s0 s1 s2 s3 s4 s5 ab i j)) = true := by
    simpa [indepMask8d] using hindep
  have hcnt' : ((List.range 8).filter (fun i => hasBit m i = true)).length = 5 := by
    rw [← List.countP_eq_length_filter]
    simpa using hcnt
  let L : List Nat := (List.range 8).filter (fun i => hasBit m i = true)
  have hLnodup : L.Nodup := (List.nodup_range).filter _
  let U : Finset Nat := (Finset.range 8).filter (fun i => hasBit m i = true)
  have hUeq : U = L.toFinset := by
    ext i
    simp [U, L, List.mem_toFinset, List.mem_filter, Finset.mem_filter, List.mem_range]
  have hUcard : U.card = 5 := by
    rw [hUeq, List.toFinset_card_of_nodup hLnodup, hcnt']
  let g : {i : Nat // i ∈ U} -> {v : V // v ≠ z} := fun i =>
    let hi8 : i.1 < 8 := (Finset.mem_range.mp (Finset.mem_filter.mp i.2).1)
    let hi9 : i.1 < 9 := by omega
    ⟨e ⟨i.1, hi9⟩, by
      intro hEq
      have hfin := he hEq
      have hval : i.1 = 8 := congrArg Fin.val hfin
      omega⟩
  let S : Finset {v : V // v ≠ z} := U.attach.image g
  have hginj : Function.Injective g := by
    intro i j hij
    have hi8 : i.1 < 8 := Finset.mem_range.mp (Finset.mem_filter.mp i.2).1
    have hj8 : j.1 < 8 := Finset.mem_range.mp (Finset.mem_filter.mp j.2).1
    have hv : e ⟨i.1, by omega⟩ = e ⟨j.1, by omega⟩ := by
      have := congrArg Subtype.val hij
      simpa [g] using this
    have hfin := he hv
    have hval : i.1 = j.1 := congrArg Fin.val hfin
    exact Subtype.ext hval
  have hScard : S.card = 5 := by
    rw [show S = U.attach.image g from rfl, Finset.card_image_of_injective _ hginj,
      Finset.card_attach, hUcard]
  have hWcard : Fintype.card {v : V // v ≠ z} = 8 := by
    rw [Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun v : V => v ≠ z) = Finset.univ.erase z := by
      ext v; simp
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, hcardV]
  refine not_isTraceable_of_indep5 (G.induce {v : V | v ≠ z}) hWcard S hScard ?_
  intro x hx y hy hxy
  obtain ⟨ix, hix, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨iy, hiy, rfl⟩ := Finset.mem_image.mp hy
  have hixU : ix.1 ∈ (Finset.range 8).filter (fun i => hasBit m i = true) := ix.2
  have hiyU : iy.1 ∈ (Finset.range 8).filter (fun i => hasBit m i = true) := iy.2
  have hix8 : ix.1 < 8 := Finset.mem_range.mp (Finset.mem_filter.mp hixU).1
  have hiy8 : iy.1 < 8 := Finset.mem_range.mp (Finset.mem_filter.mp hiyU).1
  have hixb : hasBit m ix.1 = true := (Finset.mem_filter.mp hixU).2
  have hiyb : hasBit m iy.1 = true := (Finset.mem_filter.mp hiyU).2
  have hval_ne : ix.1 ≠ iy.1 := by
    intro hval
    apply hxy
    apply Subtype.ext
    show e ⟨ix.1, _⟩ = e ⟨iy.1, _⟩
    congr 1
    apply Fin.ext
    exact hval
  have hind_ij : !edgeGd p s0 s1 s2 s3 s4 s5 ab ix.1 iy.1 = true := by
    have houter := (List.all_eq_true.mp hindep') ix.1 (List.mem_range.mpr hix8)
    have hinner : (List.range 8).all (fun j =>
        ix.1 == j || !hasBit m j || !edgeGd p s0 s1 s2 s3 s4 s5 ab ix.1 j) = true := by
      simpa [hixb] using houter
    have hclause := (List.all_eq_true.mp hinner) iy.1 (List.mem_range.mpr hiy8)
    simpa [beq_iff_eq, hval_ne, hiyb] using hclause
  have hedge_false : edgeGd p s0 s1 s2 s3 s4 s5 ab ix.1 iy.1 = false := by
    simpa using hind_ij
  have hnotadj : ¬ G.Adj (e ⟨ix.1, by omega⟩) (e ⟨iy.1, by omega⟩) := by
    intro hadj
    have htrue := (hE ix.1 iy.1 (by omega) (by omega)).mpr hadj
    rw [hedge_false] at htrue
    contradiction
  exact hnotadj

end WOWII190.S3MissZT1
