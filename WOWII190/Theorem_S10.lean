import WOWII190.DelZ_Absorption_Split
import WOWII190.Theorem_S11
import WOWII190.DelZ_S9S10_DeadLeaf
import WOWII190.DelZ_OneTough_S10
import WOWII190.DelZ_OneTough_K1_S10
import WOWII190.DelZ_OneTough_Mid_S10
import WOWII190.DelZ_OneTough_I2_S10
import WOWII190.DelZ_S10_K1_Extreme
import WOWII190.DelZ_S10_Odd73
import WOWII190.DelZ_S10_HoaSpecial
import WOWII190.DelZ_Odd2a1_Star

/-!
# `Theorem_S10.lean` — End-to-end WOWII #190 for `s = secondSmallestDegree G = 10` (0 sorry)
Closes every connected finite simple graph with `s = 10` and `(Ls G + 1) / 2 ≤ 10`
except the single `(n = 29, δ < 10, IsOneTough (G - z), α(G'[L]) ≥ 3)` residual:
- `split10_cert1_ne` / `split10_cert2_ne` (binomial certificates, `decide`).
- `ineq_I6_s10` / `ineq_I7b_s10` (`k = 1` inequalities).
- `delZ_hoa_window_extract_of_sigma3`: σ₃-generalized Hoa window extractor (including BMSV-9 seed
  when `σ₃ = 3 * (s - 1) + 1`, giving `5 ≤ W.card` at `s = 10, Δ = 9, σ₃ = 28`).
- `delZ_absurd_of_hoa_window_s10`: closes EVERY `(Δ, a)` cell with `5 ≤ Δ ≤ 9`.
- `delZ_close_s10_of_sigma3`: closes `n ≥ 25, G.degree z < 10` whenever `n ≤ 28`, OR
  `¬ IsOneTough (G - z)` (all `n ≥ 25` including `n = 29`), OR `n = 29 ∧ α(G'[L]) ≤ 2`.
- `conjecture190_s10_of_le_28`: unconditional closure for ALL `s = 10, n ≤ 28`.
- `conjecture190_s10_except_d9_alpha3`: end-to-end closure for ALL `s = 10` except the single
  `(n = 29, δ < 10, IsOneTough (G - z), α(G'[L]) ≥ 3)` residual.
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma split10_cert1_ne {Δ a : ℕ} (hΔ5 : 5 ≤ Δ) (hΔ9 : Δ ≤ 9)
    (ha : 2 * a + 2 ≤ Δ) (ha1 : 1 ≤ a)
    (hne : ¬ (a = 2 ∨ a = 3)) :
    SplitCert1 10 Δ a := by
  have hcheck : ∀ Δ ∈ List.range' 5 5, ∀ a ∈ List.range' 1 3,
      2 * a + 2 ≤ Δ → ¬ (a = 2 ∨ a = 3) →
      (List.range' 1 (a + 1)).any (fun q =>
        (decide (q = a + 1) ||
          decide ((10 + Δ - a - 1) * Nat.choose (a - 1) (q - 1) < Nat.choose 9 (q - 1))) &&
        (List.range' (a + 1) (Δ - 2 * a - 1)).any (fun u =>
          decide ((2 * Δ - 3 - a) * Nat.choose (Δ + q - 3) u < (Δ - u - a) * Nat.choose 10 u))) = true := by
    decide
  have ha_le3 : a ≤ 3 := by omega
  have h := hcheck Δ (List.mem_range'.mpr ⟨Δ - 5, by omega, by omega⟩)
    a (List.mem_range'.mpr ⟨a - 1, by omega, by omega⟩) ha hne
  obtain ⟨q, hqmem, hqok⟩ := List.any_eq_true.mp h
  obtain ⟨hq1, hqu⟩ := Bool.and_eq_true_iff.mp hqok
  obtain ⟨u, humem, huok⟩ := List.any_eq_true.mp hqu
  obtain ⟨iq, hiq, rfl⟩ := List.mem_range'.mp hqmem
  obtain ⟨iu, hiu, rfl⟩ := List.mem_range'.mp humem
  intro _
  refine ⟨1 + 1 * iq, by omega, by omega, ?_, a + 1 + 1 * iu, by omega, by omega, of_decide_eq_true huok⟩
  intro hle
  rcases Bool.or_eq_true_iff.mp hq1 with h1 | h2
  · exact absurd (of_decide_eq_true h1) (by omega)
  · exact of_decide_eq_true h2

lemma split10_cert2_ne {Δ a : ℕ} (hΔ5 : 5 ≤ Δ) (hΔ9 : Δ ≤ 9) (ha : 2 * a + 2 ≤ Δ)
    (hne : ¬ ((Δ = 7 ∧ a = 2) ∨ (Δ = 8 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨
      (Δ = 9 ∧ (a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3)))) :
    SplitCert2 10 Δ a := by
  have hcheck : ∀ Δ ∈ List.range' 5 5, ∀ a ∈ List.range' 0 4,
      2 * a + 2 ≤ Δ → ¬ ((Δ = 7 ∧ a = 2) ∨ (Δ = 8 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨
        (Δ = 9 ∧ (a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3))) →
      ((List.range' (a + 1) (Δ - 2 * a - 1)).any (fun u =>
          decide ((2 * Δ - 3 - a) * Nat.choose (Δ - 1) u < (Δ - u - a) * Nat.choose 9 u)) ||
       (List.range' 1 (Δ - a - 2)).any (fun u =>
          decide ((2 * Δ - 3 - a) * Nat.choose (Δ - 1) u < (Δ - u - a - 1) * Nat.choose 9 u))) = true := by
    decide
  have h := hcheck Δ (List.mem_range'.mpr ⟨Δ - 5, by omega, by omega⟩)
    a (List.mem_range'.mpr ⟨a, by omega, by omega⟩) ha hne
  rcases Bool.or_eq_true_iff.mp h with hb1 | hb2
  · obtain ⟨u, humem, huok⟩ := List.any_eq_true.mp hb1
    obtain ⟨iu, hiu, rfl⟩ := List.mem_range'.mp humem
    exact Or.inl ⟨a + 1 + 1 * iu, by omega, by omega, of_decide_eq_true huok⟩
  · obtain ⟨u, humem, huok⟩ := List.any_eq_true.mp hb2
    obtain ⟨iu, hiu, rfl⟩ := List.mem_range'.mp humem
    exact Or.inr ⟨1 + 1 * iu, by omega, by omega, of_decide_eq_true huok⟩

lemma ineq_I6_s10 {Δ a1 a2 : ℕ} (hΔ5 : 5 ≤ Δ) (hΔ9 : Δ ≤ 9) (hsum : a1 + a2 = Δ - 2)
    (hnot : ¬ (Δ = 9 ∧ a1 = 7)) :
    (a1 + 1) * (a1 - 1) / 8 + (a2 + 1) * (a2 - 1) / 9 ≤ Δ - 4 := by
  have hcheck : ∀ Δ ∈ List.range' 5 5, ∀ a1 ∈ List.range' 0 8, a1 ≤ Δ - 2 →
      ¬ (Δ = 9 ∧ a1 = 7) →
      (a1 + 1) * (a1 - 1) / 8 + ((Δ - 2 - a1) + 1) * ((Δ - 2 - a1) - 1) / 9 ≤ Δ - 4 := by decide
  have := hcheck Δ (List.mem_range'.mpr ⟨Δ - 5, by omega, by omega⟩)
    a1 (List.mem_range'.mpr ⟨a1, by omega, by omega⟩) (by omega) hnot
  rwa [show Δ - 2 - a1 = a2 by omega] at this

lemma ineq_I7b_s10 {Δ a1 d1 : ℕ} (hΔ9 : Δ ≤ 9) (ha4 : 4 ≤ a1) (ha_hi : a1 ≤ Δ - 5)
    (hd1lo : 9 ≤ 2 * d1) (hd1hi : d1 ≤ 10 + a1) :
    (10 + a1 - d1) * ((a1 - 1) * (a1 - 2) * (a1 - 3)) < (a1 - 2) * (d1 * (d1 - 1) * (d1 - 2)) := by
  have ha4_eq : a1 = 4 := by omega
  subst ha4_eq
  have hd5 : 5 ≤ d1 := by omega
  have h1 : 5 * 4 * 3 ≤ d1 * (d1 - 1) * (d1 - 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul hd5 (by omega)) (by omega)
  omega

/-! ### Section 1: BMSV-9 Seed (`σ₃ ≤ 3d + 1`) and `delZ_hoa_window_extract_of_sigma3` -/

section Sigma3Window

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [Fintype W] in
/-- **(ℓ + 1)-cycle splice for two distinct 2-segments with crossed chords `u_a ~ w_b` and `w_a ~ u_b`.**
    Given `v ∉ C.verts`, `b, b' ∈ Nv`, `u_a = nextIdx a`, `w_a = nextIdx u_a`,
    `w_b = prevIdx b`, `u_b = prevIdx w_b`, `b' = prevIdx u_b` with
    `cycDist b u_a + 1 = cycDist b w_a` and `cycDist b w_a ≤ cycDist b b' < cycDist b u_b < cycDist b w_b = ℓ - 1`,
    produces a cycle of length `ℓ + 1`! -/
private lemma splice_ell_plus_one_of_cross {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) {v : W} (hv : v ∉ C.verts)
    {a b : Fin ℓ} (hvb : H.Adj v (C.f b))
    (hvb' : H.Adj v (C.f (prevIdx (prevIdx (prevIdx b)))))
    (hadj1 : H.Adj (C.f (nextIdx a)) (C.f (prevIdx b)))
    (hadj2 : H.Adj (C.f (nextIdx (nextIdx a))) (C.f (prevIdx (prevIdx b))))
    (hℓ6 : 6 ≤ ℓ)
    (hord : cycDist b (nextIdx a) + 1 = cycDist b (nextIdx (nextIdx a)) ∧
            cycDist b (nextIdx (nextIdx a)) ≤ cycDist b (prevIdx (prevIdx (prevIdx b))) ∧
            cycDist b (prevIdx (prevIdx (prevIdx b))) = ℓ - 3 ∧
            cycDist b (prevIdx (prevIdx b)) = ℓ - 2 ∧
            cycDist b (prevIdx b) = ℓ - 1) :
    Nonempty (CycleVec H (ℓ + 1)) := by
  have hℓ := C.hm
  let u_a := nextIdx a
  let w_a := nextIdx u_a
  let w_b := prevIdx b
  let u_b := prevIdx w_b
  let b' := prevIdx u_b
  obtain ⟨hduw, hdwb', hdb', hdub, hdwb⟩ := hord
  let p1 := arcFwd C b u_a
  let p2 : List W := [C.f w_b, C.f u_b]
  let p3 := arcFwd C w_a b'
  let L : List W := [v] ++ p1 ++ p2 ++ p3
  have hne1 : p1 ≠ [] := by intro h; have := congrArg List.length h; simp [p1, arcFwd_length] at this
  have hne3 : p3 ≠ [] := by intro h; have := congrArg List.length h; simp [p3, arcFwd_length] at this
  have hadd1 := cycDist_add_of_le b w_a b' hdwb'
  have hlenL : L.length = ℓ + 1 := by
    simp only [L, p1, p2, p3, List.length_append, List.length_cons, List.length_nil,
      arcFwd_length]
    dsimp only [u_a, w_a, w_b, u_b, b'] at hadd1 ⊢; omega
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
  have hnodupL : L.Nodup := by
    have heq : L = ([[v], p1, [C.f w_b], [C.f u_b], p3]).flatten := by
      simp [L, p2, List.append_assoc]
    rw [heq]
    apply nodup_concat_of_pairwise_disj
    · intro B hB; simp at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl
      · exact List.nodup_singleton v
      · exact arcFwd_nodup C _ _
      · exact List.nodup_singleton _
      · exact List.nodup_singleton _
      · exact arcFwd_nodup C _ _
    · have hp1 := arcFwd_in_interval C (base := b) (p := b) (q := u_a) (by rw [cycDist_self]; exact Nat.zero_le _)
      have hwb := singleton_in_interval C (base := b) (k := w_b)
      have hub := singleton_in_interval C (base := b) (k := u_b)
      have hp3 := arcFwd_in_interval C (base := b) (p := w_a) (q := b') hdwb'
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      refine ⟨⟨not_mem_of_in_interval C hv hp1, not_mem_of_in_interval C hv hwb,
               not_mem_of_in_interval C hv hub, not_mem_of_in_interval C hv hp3⟩,
              ⟨disj_of_cycDist_intervals C hp1 hwb (by dsimp only [u_a, w_a, w_b, u_b, b']; omega),
               disj_of_cycDist_intervals C hp1 hub (by dsimp only [u_a, w_a, w_b, u_b, b']; omega),
               disj_of_cycDist_intervals C hp1 hp3 (by dsimp only [u_a, w_a, w_b, u_b, b']; omega)⟩,
              ⟨disj_of_cycDist_intervals C hwb hub (by dsimp only [u_a, w_a, w_b, u_b, b']; omega),
               disj_of_cycDist_intervals C hwb hp3 (by dsimp only [u_a, w_a, w_b, u_b, b']; omega)⟩,
              disj_of_cycDist_intervals C hub hp3 (by dsimp only [u_a, w_a, w_b, u_b, b']; omega), fun _ h => False.elim h⟩
  have hc1 : ([v] ++ p1).IsChain H.Adj :=
    isChain_append_of_adj (List.isChain_singleton v) (arcFwd_isChain C _ _)
      (List.cons_ne_nil _ _) hne1 (by simp [p1, arcFwd_head]; exact hvb)
  have hc2 : p2.IsChain H.Adj := by
    dsimp only [p2]
    exact List.isChain_cons_cons.mpr ⟨(C.adj_prev w_b).symm, List.isChain_singleton _⟩
  have hc12 : ([v] ++ p1 ++ p2).IsChain H.Adj :=
    isChain_append_of_adj hc1 hc2 (by simp) (by simp [p2])
      (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [p1, p2, arcFwd_getLast]; exact hadj1)
  have hcL : L.IsChain H.Adj :=
    isChain_append_of_adj hc12 (arcFwd_isChain C _ _) (by simp [p2]) hne3
      (by rw [List.getLast_append_of_ne_nil _ (by simp [p2])]; simp [p2, p3, arcFwd_head]; exact hadj2.symm)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f b' := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne3]; exact arcFwd_getLast C _ _
    have hhead : L.head hneL = v := by dsimp only [L]; simp
    rw [hlast, hhead]; exact hvb'.symm
  let C0 := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
  exact ⟨{
    hm := by rw [← hlenL]; exact C0.hm
    f := fun i => C0.f (Fin.cast hlenL.symm i)
    inj := fun i j hij => Fin.ext (by have := congrArg Fin.val (C0.inj hij); simpa using this)
    adj := fun i => by
      have h := C0.adj (Fin.cast hlenL.symm i)
      convert h using 2; apply Fin.ext; simp [hlenL] }⟩

omit [Fintype W] in
/-- **ℓ-cycle splice avoiding `b_t = prevIdx t`**: given `a_t = prevIdx (prevIdx t) ∈ Nv`, `a ∈ Nv`,
    `H.Adj (C.f t) (C.f (nextIdx a))` with `2 ≤ cycDist t a` and `cycDist t (nextIdx a) ≤ ℓ - 3`,
    produces a cycle `C'` of length `ℓ` avoiding `C.f (prevIdx t)`. -/
private lemma splice_ell_avoid_bt {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) {v : W} (hv : v ∉ C.verts)
    {t a : Fin ℓ} (hva : H.Adj v (C.f a)) (hva_t : H.Adj v (C.f (prevIdx (prevIdx t))))
    (hadj : H.Adj (C.f t) (C.f (nextIdx a)))
    (hℓ6 : 6 ≤ ℓ)
    (hord : 2 ≤ cycDist t a ∧ cycDist t (nextIdx a) = cycDist t a + 1 ∧
            cycDist t (nextIdx a) ≤ ℓ - 3 ∧
            cycDist t (prevIdx (prevIdx t)) = ℓ - 2 ∧
            cycDist t (prevIdx t) = ℓ - 1) :
    ∃ C' : CycleVec H ℓ, C.f (prevIdx t) ∉ C'.verts := by
  have hℓ := C.hm
  let a_t := prevIdx (prevIdx t)
  let b_t := prevIdx t
  let u_a := nextIdx a
  obtain ⟨hd2, hdua, hdu_le, hdat, hdbt⟩ := hord
  let p1 := arcRev C a t
  let p2 := arcFwd C u_a a_t
  let L : List W := [v] ++ p1 ++ p2
  have hne1 : p1 ≠ [] := by intro h; have := congrArg List.length h; simp [p1, arcRev_length] at this
  have hne2 : p2 ≠ [] := by intro h; have := congrArg List.length h; simp [p2, arcFwd_length] at this
  have hadd := cycDist_add_of_le t u_a a_t (by dsimp only [a_t, u_a]; omega)
  have hlenL : L.length = ℓ := by
    simp only [L, p1, p2, List.length_append, List.length_singleton, arcRev_length, arcFwd_length]
    dsimp only [a_t, b_t, u_a] at hadd ⊢; omega
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL; omega
  have hnodupL : L.Nodup := by
    have heq : L = ([[v], p1, p2]).flatten := by simp [L, List.append_assoc]
    rw [heq]
    apply nodup_concat_of_pairwise_disj
    · intro B hB; simp at hB
      rcases hB with rfl | rfl | rfl
      · exact List.nodup_singleton v
      · exact arcRev_nodup C _ _
      · exact arcFwd_nodup C _ _
    · have hp1 := arcRev_in_interval C (base := t) (p := t) (q := a) (by rw [cycDist_self]; exact Nat.zero_le _)
      have hp2 := arcFwd_in_interval C (base := t) (p := u_a) (q := a_t) (by dsimp only [a_t, u_a]; omega)
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      refine ⟨⟨not_mem_of_in_interval C hv hp1, not_mem_of_in_interval C hv hp2⟩,
              disj_of_cycDist_intervals C hp1 hp2 (by dsimp only [a_t, u_a]; omega), fun _ h => False.elim h⟩
  have hc1 : ([v] ++ p1).IsChain H.Adj :=
    isChain_append_of_adj (List.isChain_singleton v) (arcRev_isChain C _ _)
      (List.cons_ne_nil _ _) hne1 (by simp [p1, arcRev_head]; exact hva)
  have hcL : L.IsChain H.Adj :=
    isChain_append_of_adj hc1 (arcFwd_isChain C _ _) (by simp) hne2
      (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [p1, p2, arcRev_getLast, arcFwd_head]; exact hadj)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f a_t := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne2]; exact arcFwd_getLast C _ _
    have hhead : L.head hneL = v := by dsimp only [L]; simp
    rw [hlast, hhead]; exact hva_t.symm
  let C0 := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
  let C' : CycleVec H ℓ :=
    { hm := by rw [← hlenL]; exact C0.hm
      f := fun i => C0.f (Fin.cast hlenL.symm i)
      inj := fun i j hij => Fin.ext (by have := congrArg Fin.val (C0.inj hij); simpa using this)
      adj := fun i => by
        have h := C0.adj (Fin.cast hlenL.symm i)
        convert h using 2; apply Fin.ext; simp [hlenL] }
  refine ⟨C', fun hmem => ?_⟩
  obtain ⟨i, hi⟩ := C'.mem_verts.mp hmem
  have hwinL : C.f b_t ∈ L := by
    change C0.f (Fin.cast hlenL.symm i) = C.f b_t at hi
    rw [← hi]; exact List.get_mem L _
  simp only [L, List.mem_append, List.mem_singleton] at hwinL
  rcases hwinL with (hwv | hwp1) | hwp2
  · exact hv (hwv ▸ C.mem_verts.mpr ⟨b_t, rfl⟩)
  · obtain ⟨k, hk, _, hhi⟩ := arcRev_in_interval C (base := t) (p := t) (q := a)
      (by rw [cycDist_self]; exact Nat.zero_le _) (C.f b_t) hwp1
    have := C.inj hk; subst this; dsimp only [b_t] at hhi; omega
  · obtain ⟨k, hk, _, hhi⟩ := arcFwd_in_interval C (base := t) (p := u_a) (q := a_t)
      (by dsimp only [a_t, u_a]; omega) (C.f b_t) hwp2
    have := C.inj hk; subst this; dsimp only [a_t, b_t] at hhi; omega

/-- Helper: `cycDist x (prevIdx y)` when `y ≠ x`. -/
private lemma cycDist_prevIdx_eq {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (x y : Fin ℓ) (hxy : x ≠ y) :
    cycDist x (prevIdx y) = cycDist x y - 1 := by
  have h1 := cycDist_nextIdx_right hℓ x (prevIdx y) (by rw [nextIdx_prevIdx hℓ]; exact hxy.symm)
  rw [nextIdx_prevIdx hℓ] at h1; omega

/-- Helper: `cycDist x (prevIdx x) = ℓ - 1`. -/
private lemma cycDist_prevIdx_self {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (x : Fin ℓ) :
    cycDist x (prevIdx x) = ℓ - 1 := by
  have h1 : cycDist (prevIdx x) x = 1 := by
    have := cycDist_nextIdx_right hℓ (prevIdx x) (prevIdx x) (nextIdx_ne_self hℓ _)
    rw [cycDist_self, nextIdx_prevIdx hℓ] at this; exact this
  have h2 := cycDist_add_symm (prevIdx x) x (prevIdx_ne_self hℓ x); omega

set_option maxHeartbeats 800000 in
/-- **BMSV-9 Seed Lemma for `σ₃ ≤ 3 * d + 1` (0 sorry)**:
    If `H` is 1-tough with `δ(H) ≥ d ≥ 3`, `|W| ≤ σ₃ ≤ 3 * d + 1`, `σ₃(H) ≥ σ₃`,
    longest cycle length `ℓ < |W|`, and every longest cycle is dominating,
    then there exist a longest cycle `C` and vertex `v ∉ C.verts` with `σ₃ ≤ 3 * H.degree v`. -/
private lemma exists_hoa_seed_of_sigma3_le_3d1 (H : SimpleGraph W) [DecidableRel H.Adj]
    (htough : IsOneTough H) {ℓ d σ₃ : ℕ} (hd3 : 3 ≤ d)
    (hmin : ∀ w : W, d ≤ H.degree w)
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    (hdom_all : ∀ C₀ : CycleVec H ℓ, ∀ x ∉ C₀.verts, ∀ y ∉ C₀.verts, ¬ H.Adj x y)
    (hℓ_lt : ℓ < Fintype.card W)
    (hσ3_ge : Fintype.card W ≤ σ₃) (hσ3_ub : σ₃ ≤ 3 * d + 1)
    (hsigma3 : ∀ x y w : W, x ≠ y → x ≠ w → y ≠ w →
      ¬ H.Adj x y → ¬ H.Adj x w → ¬ H.Adj y w →
      σ₃ ≤ H.degree x + H.degree y + H.degree w) :
    ∃ (C₀ : CycleVec H ℓ) (v₀ : W), v₀ ∉ C₀.verts ∧ σ₃ ≤ 3 * H.degree v₀ := by
  have hv_ex : ∃ v : W, v ∉ C.verts := by
    by_contra hall; push Not at hall
    have hc := congrArg Finset.card (Finset.eq_univ_iff_forall.mpr hall)
    rw [C.card_verts, Finset.card_univ] at hc; omega
  obtain ⟨v, hv⟩ := hv_ex
  by_cases hσ3_le3d : σ₃ ≤ 3 * d
  · exact ⟨C, v, hv, by have := hmin v; omega⟩
  have hσ3_eq : σ₃ = 3 * d + 1 := by omega
  by_contra hno
  push Not at hno
  have hall_deg_eq : ∀ (C' : CycleVec H ℓ) (w : W), w ∉ C'.verts → H.degree w = d := fun C' w hw => by
    have h1 := hmin w; have h2 := hno C' w hw; omega
  have hℓ := C.hm
  have hdom : ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ H.Adj x y := hdom_all C
  have hsigma3_n : ∀ x y w : W, x ≠ y → x ≠ w → y ≠ w →
      ¬ H.Adj x y → ¬ H.Adj x w → ¬ H.Adj y w →
      Fintype.card W ≤ H.degree x + H.degree y + H.degree w := fun x y w h1 h2 h3 h4 h5 h6 =>
    hσ3_ge.trans (hsigma3 x y w h1 h2 h3 h4 h5 h6)
  have hdegv : H.degree v = d := hall_deg_eq C v hv
  have hdegv2 : 2 ≤ H.degree v := by omega
  let Nv := Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))
  let S_idx := Finset.univ.filter (fun i : Fin ℓ => H.Adj v (C.f (prevIdx i)) ∧ H.Adj v (C.f (nextIdx i)))
  let T_C := Finset.univ \ (Nv ∪ Nv.image nextIdx ∪ Nv.image prevIdx)
  have hNv_card : Nv.card = d := by
    rw [← hdegv, ← H.card_neighborFinset_eq_degree]
    have hbij : Nv.image C.f = H.neighborFinset v := by
      ext w
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, H.mem_neighborFinset, Nv]
      refine ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun hvw => ?_⟩
      have hwC : w ∈ C.verts := by by_contra hnot; exact hdom v hv w hnot hvw
      obtain ⟨a, rfl⟩ := C.mem_verts.mp hwC; exact ⟨a, hvw, rfl⟩
    rw [← hbij, Finset.card_image_of_injective _ C.inj]
  have hid : ℓ + S_idx.card = 3 * d + T_C.card := by
    have hraw := hoa_len_identity C hmax hv
    have h0 : ℓ + S_idx.card = 3 * Nv.card + T_C.card := by
      convert hraw using 1
      · congr 1; congr 1; ext i; simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and]
      · congr 1
        · congr 2; ext i; simp only [Nv, Finset.mem_filter, Finset.mem_univ, true_and]
        · congr 1; ext i
          simp only [T_C, Nv, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image,
            Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hL4_next := hoa_lemma4_indep H C hmax hdom hsigma3_n hv hdegv2
  have hL4_prev := hoa_lemma4_indep_prev H C hmax hdom hsigma3_n hv hdegv2
  have hS_deg : ∀ u ∈ S_idx, H.degree (C.f u) = d := fun u hu => by
    have ⟨hpi, hni⟩ := (Finset.mem_filter.mp hu).2
    exact hall_deg_eq (C.swapAt v hv u hpi.symm hni) (C.f u) (C.not_mem_swapAt_verts v hv u hpi.symm hni)
  -- `I_out_S = (univ \ C.verts) ∪ S_idx.image C.f` is an independent set of degree-`d` vertices ⇒ card ≤ 2
  let I_out_S : Finset W := (Finset.univ \ C.verts) ∪ S_idx.image C.f
  have hI_indep : ∀ x ∈ I_out_S, ∀ y ∈ I_out_S, ¬ H.Adj x y := fun x hx y hy => by
    have hmemL : ∀ z ∈ I_out_S, z ∈ (Finset.univ \ C.verts) ∪
        (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))).image (fun a => C.f (nextIdx a)) ∪
        (Finset.univ.filter (fun b : Fin ℓ => ∃ i ∈ S_idx, H.Adj (C.f i) (C.f b))).image (fun b => C.f (nextIdx b)) := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hz1)
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz2
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨prevIdx u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩,
            by rw [nextIdx_prevIdx hℓ]⟩))
    exact hL4_next x (hmemL x hx) y (hmemL y hy)
  have hI_deg : ∀ x ∈ I_out_S, H.degree x = d := fun x hx => by
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · exact hall_deg_eq C x (Finset.mem_sdiff.mp hx1).2
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx2; exact hS_deg u hu
  have hI_le2 : I_out_S.card ≤ 2 := by
    by_contra hgt
    obtain ⟨T3, hT3sub, hT3c⟩ := Finset.exists_subset_card_eq (show 3 ≤ I_out_S.card by omega)
    obtain ⟨x₁, x₂, x₃, h12, h13, h23, hT3eq⟩ := Finset.card_eq_three.mp hT3c
    have hx₁ : x₁ ∈ I_out_S := hT3sub (hT3eq ▸ Finset.mem_insert_self _ _)
    have hx₂ : x₂ ∈ I_out_S := hT3sub (hT3eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hx₃ : x₃ ∈ I_out_S := hT3sub (hT3eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hsum := hsigma3 x₁ x₂ x₃ h12 h13 h23 (hI_indep x₁ hx₁ x₂ hx₂) (hI_indep x₁ hx₁ x₃ hx₃) (hI_indep x₂ hx₂ x₃ hx₃)
    have hd1 := hI_deg x₁ hx₁; have hd2 := hI_deg x₂ hx₂; have hd3 := hI_deg x₃ hx₃; omega
  have hI_card : I_out_S.card = (Fintype.card W - ℓ) + S_idx.card := by
    have hdisj : Disjoint (Finset.univ \ C.verts) (S_idx.image C.f) :=
      Finset.disjoint_left.mpr fun w h1 h2 => by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h2
        exact (Finset.mem_sdiff.mp h1).2 (C.mem_verts.mpr ⟨u, rfl⟩)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ C.inj,
        Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, C.card_verts]
  have hℓ_eq_n1 : ℓ + 1 = Fintype.card W := by omega
  have hall_on_C : ∀ w : W, w ≠ v → w ∈ C.verts := fun w hwv => by
    by_contra hwC
    have h1 : ({v, w} : Finset W) ⊆ Finset.univ \ C.verts :=
      Finset.insert_subset (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwC⟩))
    have h2 := Finset.card_le_card h1
    rw [Finset.card_pair hwv.symm, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, C.card_verts] at h2; omega
  have hNv_ne : Nv.Nonempty := Finset.card_pos.mp (by omega)
  have hℓ_ge8 : 8 ≤ ℓ := by omega
  -- Helper: given `u_a = nextIdx a`, `w_b = prevIdx b` with `H.Adj (C.f u_a) (C.f w_b)`,
  -- if `a` is a 2-segment (i.e. `nextIdx (nextIdx (nextIdx a)) ∈ Nv` and `b ∉ {u_a, w_a, v2}`),
  -- then `H.degree (C.f (nextIdx (nextIdx a))) = d`.
  have hdeg_wa : ∀ a b : Fin ℓ, a ∈ Nv → b ∈ Nv →
      H.Adj (C.f (nextIdx a)) (C.f (prevIdx b)) →
      nextIdx (nextIdx (nextIdx a)) ∈ Nv →
      nextIdx a ∉ Nv → nextIdx (nextIdx a) ∉ Nv →
      b ≠ nextIdx (nextIdx (nextIdx a)) →
      H.degree (C.f (nextIdx (nextIdx a))) = d := fun a b _ hb hadj hv2 hna hnna hbv2 => by
    have hb_ne_u : b ≠ nextIdx a := fun h => hna (h ▸ hb)
    have hb_ne_w : b ≠ nextIdx (nextIdx a) := fun h => hnna (h ▸ hb)
    obtain ⟨C', hnot⟩ := hoa5_cycle_avoiding_wi C hv (Finset.mem_filter.mp hb).2
      (Finset.mem_filter.mp hv2).2 hadj (by omega) hb_ne_u hb_ne_w hbv2
    exact hall_deg_eq C' _ hnot
  -- Mirror helper via `C.reverse`: if `b` ends a 2-segment (`prevIdx^3 b ∈ Nv`),
  -- then `H.degree (C.f (prevIdx (prevIdx b))) = d`.
  have hdeg_ub : ∀ a b : Fin ℓ, a ∈ Nv → b ∈ Nv →
      H.Adj (C.f (nextIdx a)) (C.f (prevIdx b)) →
      prevIdx (prevIdx (prevIdx b)) ∈ Nv →
      prevIdx b ∉ Nv → prevIdx (prevIdx b) ∉ Nv →
      a ≠ prevIdx (prevIdx (prevIdx b)) →
      H.degree (C.f (prevIdx (prevIdx b))) = d := fun a b ha _ hadj hb' hpb hppb hab' => by
    let Cr := C.reverse
    have hvr : v ∉ Cr.verts := by rwa [CycleVec.reverse_verts]
    have h1 : H.Adj v (Cr.f (revIdx a)) := by
      show H.Adj v (C.f (revIdx (revIdx a))); rw [revIdx_involutive]; exact (Finset.mem_filter.mp ha).2
    have h2 : H.Adj v (Cr.f (nextIdx (nextIdx (nextIdx (revIdx b))))) := by
      rw [← revIdx_prevIdx hℓ, ← revIdx_prevIdx hℓ, ← revIdx_prevIdx hℓ]
      show H.Adj v (C.f (revIdx (revIdx (prevIdx (prevIdx (prevIdx b))))))
      rw [revIdx_involutive]; exact (Finset.mem_filter.mp hb').2
    have h3 : H.Adj (Cr.f (nextIdx (revIdx b))) (Cr.f (prevIdx (revIdx a))) := by
      rw [← revIdx_prevIdx hℓ, ← revIdx_nextIdx hℓ]
      show H.Adj (C.f (revIdx (revIdx (prevIdx b)))) (C.f (revIdx (revIdx (nextIdx a))))
      rw [revIdx_involutive, revIdx_involutive]; exact hadj.symm
    have hne1 : revIdx a ≠ nextIdx (revIdx b) := fun h => by
      rw [← revIdx_prevIdx hℓ] at h; exact hpb (revIdx_injective h ▸ ha)
    have hne2 : revIdx a ≠ nextIdx (nextIdx (revIdx b)) := fun h => by
      rw [← revIdx_prevIdx hℓ, ← revIdx_prevIdx hℓ] at h; exact hppb (revIdx_injective h ▸ ha)
    have hne3 : revIdx a ≠ nextIdx (nextIdx (nextIdx (revIdx b))) := fun h => by
      rw [← revIdx_prevIdx hℓ, ← revIdx_prevIdx hℓ, ← revIdx_prevIdx hℓ] at h; exact hab' (revIdx_injective h)
    obtain ⟨C', hnot⟩ := hoa5_cycle_avoiding_wi Cr hvr h1 h2 h3 (by omega) hne1 hne2 hne3
    have hfeq : Cr.f (nextIdx (nextIdx (revIdx b))) = C.f (prevIdx (prevIdx b)) := by
      rw [← revIdx_prevIdx hℓ, ← revIdx_prevIdx hℓ]; show C.f (revIdx (revIdx _)) = _; rw [revIdx_involutive]
    rw [hfeq] at hnot
    exact hall_deg_eq C' _ hnot
  -- Helper: standard 1-tough cross-edge on `S_cut = Nv.image C.f`
  have htough_Nv : ∃ p q : Fin ℓ, p ∉ Nv ∧ q ∉ Nv ∧
      segStart Nv hNv_ne p ≠ segStart Nv hNv_ne q ∧ H.Adj (C.f p) (C.f q) := by
    let S_cut : Finset W := Nv.image C.f
    have hSc : S_cut.card = Nv.card := Finset.card_image_of_injective _ C.inj
    have eNv : Nv ≃ Fin S_cut.card := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSc])
    let f : {w : W // w ∉ S_cut} → Fin (S_cut.card + 1) := fun x =>
      if hxC : x.1 ∈ C.verts then
        (eNv ⟨segStart Nv hNv_ne (Classical.choose (C.mem_verts.mp hxC)),
              segStart_mem Nv hNv_ne _⟩).succ
      else 0
    have hsurj : Function.Surjective f := fun c => by
      refine Fin.cases ?_ ?_ c
      · refine ⟨⟨v, fun hvS => by obtain ⟨a, _, hae⟩ := Finset.mem_image.mp hvS; exact hv (hae ▸ C.mem_verts.mpr ⟨a, rfl⟩)⟩, ?_⟩
        dsimp only [f]; rw [dif_neg hv]
      · intro r
        let a := (eNv.symm r).1; have ha := (eNv.symm r).2
        have hna : nextIdx a ∉ Nv := fun h => max_cycle_no_consec_nbr C hmax hv a (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp h).2
        have hnaS : C.f (nextIdx a) ∉ S_cut := fun hS => by obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hS; exact hna (C.inj heq ▸ hb)
        refine ⟨⟨C.f (nextIdx a), hnaS⟩, ?_⟩
        have hmemC : C.f (nextIdx a) ∈ C.verts := C.mem_verts.mpr ⟨nextIdx a, rfl⟩
        dsimp only [f]; rw [dif_pos hmemC]
        have hk : Classical.choose (C.mem_verts.mp hmemC) = nextIdx a := C.inj (Classical.choose_spec (C.mem_verts.mp hmemC))
        have hseg : segStart Nv hNv_ne (Classical.choose (C.mem_verts.mp hmemC)) = a := by
          rw [hk]; exact segStart_nextIdx_of_mem hℓ Nv hNv_ne ha hna
        exact congrArg Fin.succ (by calc eNv ⟨segStart Nv hNv_ne _, _⟩ = eNv (eNv.symm r) := congrArg eNv (Subtype.ext hseg)
          _ = r := eNv.apply_symm_apply r)
    obtain ⟨x, y, hxy, hfne⟩ := htough S_cut (hNv_ne.image C.f) f hsurj
    have hno_v : ∀ a b : {w : W // w ∉ S_cut}, a.1 = v → ¬ H.Adj a.1 b.1 := fun a b hav hadj => by
      rw [hav] at hadj
      obtain ⟨k, hk⟩ := C.mem_verts.mp (hall_on_C b.1 (fun h => H.loopless.irrefl v (h ▸ hadj)))
      exact b.2 (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk ▸ hadj⟩, hk⟩)
    have hxC : x.1 ∈ C.verts := hall_on_C x.1 (fun h => hno_v x y h hxy)
    have hyC : y.1 ∈ C.verts := hall_on_C y.1 (fun h => hno_v y x h hxy.symm)
    obtain ⟨p, hp⟩ := C.mem_verts.mp hxC; obtain ⟨q, hq⟩ := C.mem_verts.mp hyC
    refine ⟨p, q, fun h => x.2 (Finset.mem_image.mpr ⟨p, h, hp⟩),
      fun h => y.2 (Finset.mem_image.mpr ⟨q, h, hq⟩), ?_, hp ▸ hq ▸ hxy⟩
    intro heq; apply hfne; dsimp only [f]; rw [dif_pos hxC, dif_pos hyC]
    have hkp : Classical.choose (C.mem_verts.mp hxC) = p := C.inj ((Classical.choose_spec (C.mem_verts.mp hxC)).trans hp.symm)
    have hkq : Classical.choose (C.mem_verts.mp hyC) = q := C.inj ((Classical.choose_spec (C.mem_verts.mp hyC)).trans hq.symm)
    simp only [hkp, hkq, heq]
  -- Now split on the only 3 possible values of `(S_idx.card, T_C.card)`: `(0, 0)`, `(1, 0)`, `(1, 1)`!
  by_cases hT0 : T_C.card = 0
  · have hmem_all : ∀ k : Fin ℓ, k ∈ Nv ∪ Nv.image nextIdx ∪ Nv.image prevIdx := fun k => by
      by_contra hnot
      have h1 : k ∈ T_C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hnot⟩
      rw [Finset.card_eq_zero.mp hT0] at h1; exact Finset.notMem_empty k h1
    obtain ⟨p, q, hpN, hqN, hseg_ne, hpq⟩ := htough_Nv
    have hpm : ∀ k : Fin ℓ, k ∉ Nv → k ∈ Nv.image nextIdx ∨ k ∈ Nv.image prevIdx := fun k hk => by
      rcases Finset.mem_union.mp (hmem_all k) with h1 | h2
      · rcases Finset.mem_union.mp h1 with hN | hP
        · exact absurd hN hk
        · exact Or.inl hP
      · exact Or.inr h2
    have hcross : ∃ a b : Fin ℓ, a ∈ Nv ∧ b ∈ Nv ∧
        segStart Nv hNv_ne (nextIdx a) ≠ segStart Nv hNv_ne (prevIdx b) ∧
        H.Adj (C.f (nextIdx a)) (C.f (prevIdx b)) := by
      rcases hpm p hpN with hpp | hpm' <;> rcases hpm q hqN with hqp | hqm'
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpp; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hqp
        exact absurd hpq (hL4_next _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
          _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))))
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpp; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hqm'
        exact ⟨a, b, ha, hb, hseg_ne, hpq⟩
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hpm'; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hqp
        exact ⟨a, b, ha, hb, hseg_ne.symm, hpq.symm⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpm'; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hqm'
        exact absurd hpq (hL4_prev _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
          _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))))
    obtain ⟨a, b, ha, hb, hseg_ab, hadj_ab⟩ := hcross
    have hna_not_Nm : nextIdx a ∉ Nv.image prevIdx := fun h => by
      obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp h
      exact hL4_prev _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hc, congrArg C.f hce⟩)))
        _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))) hadj_ab
    have hna : nextIdx a ∉ Nv := fun h => max_cycle_no_consec_nbr C hmax hv a (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp h).2
    have hnna : nextIdx (nextIdx a) ∉ Nv := fun h =>
      hna_not_Nm (Finset.mem_image.mpr ⟨nextIdx (nextIdx a), h, prevIdx_nextIdx hℓ _⟩)
    have hnna_not_Np : nextIdx (nextIdx a) ∉ Nv.image nextIdx := fun h => by
      obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp h; exact hna (nextIdx_injective hℓ heq ▸ hc)
    have hv2_mem : nextIdx (nextIdx (nextIdx a)) ∈ Nv := by
      rcases hpm (nextIdx (nextIdx a)) hnna with hP | hM
      · exact absurd hP hnna_not_Np
      · obtain ⟨v2, hv2, heq⟩ := Finset.mem_image.mp hM
        rwa [show nextIdx (nextIdx (nextIdx a)) = v2 by rw [← nextIdx_prevIdx hℓ v2, heq]]
    have hbv2 : b ≠ nextIdx (nextIdx (nextIdx a)) := fun h => by
      apply hseg_ab
      rw [segStart_nextIdx_of_mem hℓ Nv hNv_ne ha hna, h, prevIdx_nextIdx hℓ,
          segStart_nextIdx_of_not_mem hℓ Nv hNv_ne hnna, segStart_nextIdx_of_mem hℓ Nv hNv_ne ha hna]
    have hdw_a : H.degree (C.f (nextIdx (nextIdx a))) = d :=
      hdeg_wa a b ha hb hadj_ab hv2_mem hna hnna hbv2
    by_cases hS1 : S_idx.card = 1
    · -- Case C: `S_idx = {u₁}`, `T_C = ∅` ⇒ independent triple `{v, C.f u₁, C.f w_a}`
      obtain ⟨u₁, hu₁eq⟩ := Finset.card_eq_one.mp hS1
      have hu₁ : u₁ ∈ S_idx := hu₁eq ▸ Finset.mem_singleton_self u₁
      have hu₁_ne_v : v ≠ C.f u₁ := fun h => hv (h ▸ C.mem_verts.mpr ⟨u₁, rfl⟩)
      have hwa_ne_v : v ≠ C.f (nextIdx (nextIdx a)) := fun h => hv (h ▸ C.mem_verts.mpr ⟨_, rfl⟩)
      have hu₁_ne_wa : C.f u₁ ≠ C.f (nextIdx (nextIdx a)) := fun h => by
        have heq : u₁ = nextIdx (nextIdx a) := C.inj h
        exact hna (by rw [← prevIdx_nextIdx hℓ (nextIdx a), ← heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu₁).2.1⟩)
      have hvu₁ : ¬ H.Adj v (C.f u₁) := fun h => max_cycle_no_consec_nbr C hmax hv (prevIdx u₁) (Finset.mem_filter.mp hu₁).2.1 (by rwa [nextIdx_prevIdx hℓ])
      have hvwa : ¬ H.Adj v (C.f (nextIdx (nextIdx a))) := fun h => hnna (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hu₁wa : ¬ H.Adj (C.f u₁) (C.f (nextIdx (nextIdx a))) :=
        hL4_prev _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨nextIdx u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu₁).2.2⟩, by rw [prevIdx_nextIdx hℓ]⟩)))
          _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨nextIdx (nextIdx (nextIdx a)), hv2_mem, by rw [prevIdx_nextIdx hℓ]⟩)))
      have hsum := hsigma3 v (C.f u₁) (C.f (nextIdx (nextIdx a))) hu₁_ne_v hwa_ne_v hu₁_ne_wa hvu₁ hvwa hu₁wa
      have hdu₁ := hS_deg u₁ hu₁; omega
    · -- Case A: `S_idx = ∅`, `T_C = ∅` ⇒ mirror gives `H.degree (C.f u_b) = d`, forcing `w_a ~ u_b`,
      -- and `splice_ell_plus_one_of_cross` gives an `(ℓ + 1)`-cycle!
      have hpb_not_Np : prevIdx b ∉ Nv.image nextIdx := fun h => by
        obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp h
        exact hL4_next _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
          _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hc, congrArg C.f hce⟩))) hadj_ab
      have hpb : prevIdx b ∉ Nv := fun h => max_cycle_no_consec_nbr C hmax hv (prevIdx b) (Finset.mem_filter.mp h).2 (by rw [nextIdx_prevIdx hℓ]; exact (Finset.mem_filter.mp hb).2)
      have hppb : prevIdx (prevIdx b) ∉ Nv := fun h =>
        hpb_not_Np (Finset.mem_image.mpr ⟨prevIdx (prevIdx b), h, nextIdx_prevIdx hℓ _⟩)
      have hppb_not_Nm : prevIdx (prevIdx b) ∉ Nv.image prevIdx := fun h => by
        obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp h; exact hpb (prevIdx_injective hℓ heq ▸ hc)
      have hb'_mem : prevIdx (prevIdx (prevIdx b)) ∈ Nv := by
        rcases hpm (prevIdx (prevIdx b)) hppb with hP | hM
        · obtain ⟨b', hb', heq⟩ := Finset.mem_image.mp hP
          rwa [show prevIdx (prevIdx (prevIdx b)) = b' by rw [← prevIdx_nextIdx hℓ b', heq]]
        · exact absurd hM hppb_not_Nm
      have hab' : a ≠ prevIdx (prevIdx (prevIdx b)) := fun h => by
        apply hseg_ab
        rw [segStart_nextIdx_of_mem hℓ Nv hNv_ne ha hna,
            show segStart Nv hNv_ne (prevIdx b) = prevIdx (prevIdx (prevIdx b)) from by
              rw [← segStart_prevIdx_of_not_mem hℓ Nv hNv_ne hpb,
                  ← segStart_prevIdx_of_not_mem hℓ Nv hNv_ne hppb,
                  segStart_of_mem Nv hNv_ne hb'_mem], h]
      have hdu_b : H.degree (C.f (prevIdx (prevIdx b))) = d :=
        hdeg_ub a b ha hb hadj_ab hb'_mem hpb hppb hab'
      have hwa_ne_ub : C.f (nextIdx (nextIdx a)) ≠ C.f (prevIdx (prevIdx b)) := fun h => by
        have heq : nextIdx (nextIdx a) = prevIdx (prevIdx b) := C.inj h
        exact hna (by rw [← prevIdx_nextIdx hℓ (nextIdx a), heq]; exact False.elim (hab' (by
          have h1 : nextIdx a = prevIdx (prevIdx (prevIdx b)) := by rw [← prevIdx_nextIdx hℓ (nextIdx a), heq]
          exact absurd (h1 ▸ hb'_mem) hna)))
      have hadj2 : H.Adj (C.f (nextIdx (nextIdx a))) (C.f (prevIdx (prevIdx b))) := by
        by_contra hnot
        have hsum := hsigma3 v (C.f (nextIdx (nextIdx a))) (C.f (prevIdx (prevIdx b)))
          (fun h => hv (h ▸ C.mem_verts.mpr ⟨_, rfl⟩))
          (fun h => hv (h ▸ C.mem_verts.mpr ⟨_, rfl⟩)) hwa_ne_ub
          (fun h => hnna (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          (fun h => hppb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) hnot
        omega
      -- Cyclic order check for `splice_ell_plus_one_of_cross`
      have hdwb : cycDist b (prevIdx b) = ℓ - 1 := cycDist_prevIdx_self hℓ b
      have hpb_ne_b : prevIdx b ≠ b := prevIdx_ne_self hℓ b
      have hdub : cycDist b (prevIdx (prevIdx b)) = ℓ - 2 := by
        rw [cycDist_prevIdx_eq hℓ b (prevIdx b) hpb_ne_b.symm, hdwb]; omega
      have hppb_ne_b : prevIdx (prevIdx b) ≠ b := fun h => hppb (h.symm ▸ hb)
      have hdb' : cycDist b (prevIdx (prevIdx (prevIdx b))) = ℓ - 3 := by
        rw [cycDist_prevIdx_eq hℓ b (prevIdx (prevIdx b)) hppb_ne_b.symm, hdub]; omega
      have hduw : cycDist b (nextIdx a) + 1 = cycDist b (nextIdx (nextIdx a)) :=
        (cycDist_nextIdx_right hℓ b (nextIdx a) (fun h => hnna (h ▸ hb))).symm
      have hdwa_le : cycDist b (nextIdx (nextIdx a)) ≤ ℓ - 3 := by
        have hlt := cycDist_lt (by omega : 0 < ℓ) b (nextIdx (nextIdx a))
        have hne1 : nextIdx (nextIdx a) ≠ prevIdx b := fun h => by
          have : nextIdx (nextIdx (nextIdx a)) = b := by rw [h, nextIdx_prevIdx hℓ]
          exact hbv2 this.symm
        have hne2 : nextIdx (nextIdx a) ≠ prevIdx (prevIdx b) := fun h => hwa_ne_ub (congrArg C.f h)
        have hd1 : cycDist b (nextIdx (nextIdx a)) ≠ ℓ - 1 := fun h => by
          have : nextIdx (nextIdx a) = prevIdx b := by
            have e1 := add_cycDist_mod b (nextIdx (nextIdx a)); have e2 := add_cycDist_mod b (prevIdx b)
            rw [h, ← hdwb] at e1; exact Fin.ext (e1.symm.trans e2)
          exact hne1 this
        have hd2 : cycDist b (nextIdx (nextIdx a)) ≠ ℓ - 2 := fun h => by
          have : nextIdx (nextIdx a) = prevIdx (prevIdx b) := by
            have e1 := add_cycDist_mod b (nextIdx (nextIdx a)); have e2 := add_cycDist_mod b (prevIdx (prevIdx b))
            rw [h, ← hdub] at e1; exact Fin.ext (e1.symm.trans e2)
          exact hne2 this
        omega
      have ⟨Cbig⟩ := splice_ell_plus_one_of_cross C hv (Finset.mem_filter.mp hb).2
        (Finset.mem_filter.mp hb'_mem).2 hadj_ab hadj2 (by omega) ⟨hduw, by omega, hdb', hdub, hdwb⟩
      exact (hmax (ℓ + 1) (by omega)).false Cbig
  · -- Case B: `S_idx.card = 1`, `T_C.card = 1`!
    have hS1 : S_idx.card = 1 := by omega
    have hT1 : T_C.card = 1 := by omega
    obtain ⟨u₁, hu₁eq⟩ := Finset.card_eq_one.mp hS1
    obtain ⟨t, hteq⟩ := Finset.card_eq_one.mp hT1
    have hu₁ : u₁ ∈ S_idx := hu₁eq ▸ Finset.mem_singleton_self u₁
    have ht : t ∈ T_C := hteq ▸ Finset.mem_singleton_self t
    have hmem_t : ∀ k : Fin ℓ, k ≠ t → k ∈ Nv ∪ Nv.image nextIdx ∪ Nv.image prevIdx := fun k hkt => by
      by_contra hnot
      have h1 : k ∈ T_C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hnot⟩
      rw [hteq] at h1; exact hkt (Finset.mem_singleton.mp h1)
    have ht_not_Nv : t ∉ Nv := fun h => (Finset.mem_sdiff.mp ht).2 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have ht_not_Np : t ∉ Nv.image nextIdx := fun h => (Finset.mem_sdiff.mp ht).2 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have ht_not_Nm : t ∉ Nv.image prevIdx := fun h => (Finset.mem_sdiff.mp ht).2 (Finset.mem_union_right _ h)
    have hbt_not_Nv : prevIdx t ∉ Nv := fun h => ht_not_Np (Finset.mem_image.mpr ⟨prevIdx t, h, nextIdx_prevIdx hℓ t⟩)
    have hct_not_Nv : nextIdx t ∉ Nv := fun h => ht_not_Nm (Finset.mem_image.mpr ⟨nextIdx t, h, prevIdx_nextIdx hℓ t⟩)
    have hbt_not_Nm : prevIdx t ∉ Nv.image prevIdx := fun h => by
      obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp h; exact ht_not_Nv (prevIdx_injective hℓ heq ▸ hc)
    have hct_not_Np : nextIdx t ∉ Nv.image nextIdx := fun h => by
      obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp h; exact ht_not_Nv (nextIdx_injective hℓ heq ▸ hc)
    have ha_t_mem : prevIdx (prevIdx t) ∈ Nv := by
      rcases Finset.mem_union.mp (hmem_t (prevIdx t) (prevIdx_ne_self hℓ t)) with h1 | h2
      · rcases Finset.mem_union.mp h1 with hN | hP
        · exact absurd hN hbt_not_Nv
        · obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp hP
          rwa [show prevIdx (prevIdx t) = c by rw [← prevIdx_nextIdx hℓ c, heq]]
      · exact absurd h2 hbt_not_Nm
    have ha_t'_mem : nextIdx (nextIdx t) ∈ Nv := by
      rcases Finset.mem_union.mp (hmem_t (nextIdx t) (nextIdx_ne_self hℓ t)) with h1 | h2
      · rcases Finset.mem_union.mp h1 with hN | hP
        · exact absurd hN hct_not_Nv
        · exact absurd hP hct_not_Np
      · obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp h2
        rwa [show nextIdx (nextIdx t) = c by rw [← nextIdx_prevIdx hℓ c, heq]]
    have hdu₁ : H.degree (C.f u₁) = d := hS_deg u₁ hu₁
    have hvu₁_ne : v ≠ C.f u₁ := fun h => hv (h ▸ C.mem_verts.mpr ⟨u₁, rfl⟩)
    have hvu₁ : ¬ H.Adj v (C.f u₁) := fun h => max_cycle_no_consec_nbr C hmax hv (prevIdx u₁) (Finset.mem_filter.mp hu₁).2.1 (by rwa [nextIdx_prevIdx hℓ])
    -- Helpers: contradicting degree `d` of any `C.f w` in `Nv⁺` or `Nv⁻` distinct from `u₁`!
    have hcontra_Np : ∀ a : Fin ℓ, a ∈ Nv → nextIdx a ≠ u₁ → H.degree (C.f (nextIdx a)) = d → False := fun a ha hne hdeg => by
      have hna : nextIdx a ∉ Nv := fun h => max_cycle_no_consec_nbr C hmax hv a (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp h).2
      have hsum := hsigma3 v (C.f u₁) (C.f (nextIdx a)) hvu₁_ne (fun h => hv (h ▸ C.mem_verts.mpr ⟨_, rfl⟩))
        (fun h => hne (C.inj h).symm) hvu₁ (fun h => hna (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        (hL4_next _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨prevIdx u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu₁).2.1⟩, by rw [nextIdx_prevIdx hℓ]⟩)))
          _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩))))
      omega
    have hcontra_Nm : ∀ b : Fin ℓ, b ∈ Nv → prevIdx b ≠ u₁ → H.degree (C.f (prevIdx b)) = d → False := fun b hb hne hdeg => by
      have hpb : prevIdx b ∉ Nv := fun h => max_cycle_no_consec_nbr C hmax hv (prevIdx b) (Finset.mem_filter.mp h).2 (by rw [nextIdx_prevIdx hℓ]; exact (Finset.mem_filter.mp hb).2)
      have hsum := hsigma3 v (C.f u₁) (C.f (prevIdx b)) hvu₁_ne (fun h => hv (h ▸ C.mem_verts.mpr ⟨_, rfl⟩))
        (fun h => hne (C.inj h).symm) hvu₁ (fun h => hpb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        (hL4_prev _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨nextIdx u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu₁).2.2⟩, by rw [prevIdx_nextIdx hℓ]⟩)))
          _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))))
      omega
    -- Helper: any cross-edge `nextIdx a ~ prevIdx b` with `segStart ≠ segStart` closes Case B!
    have hclose_cross_B : ∀ a b : Fin ℓ, a ∈ Nv → b ∈ Nv →
        segStart Nv hNv_ne (nextIdx a) ≠ segStart Nv hNv_ne (prevIdx b) →
        H.Adj (C.f (nextIdx a)) (C.f (prevIdx b)) → False := fun a b ha hb hseg_ab hadj_ab => by
      have hna : nextIdx a ∉ Nv := fun h => max_cycle_no_consec_nbr C hmax hv a (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp h).2
      have hpb : prevIdx b ∉ Nv := fun h => max_cycle_no_consec_nbr C hmax hv (prevIdx b) (Finset.mem_filter.mp h).2 (by rw [nextIdx_prevIdx hℓ]; exact (Finset.mem_filter.mp hb).2)
      have hna_not_Nm : nextIdx a ∉ Nv.image prevIdx := fun h => by
        obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp h
        exact hL4_prev _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hc, congrArg C.f hce⟩)))
          _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))) hadj_ab
      have hpb_not_Np : prevIdx b ∉ Nv.image nextIdx := fun h => by
        obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp h
        exact hL4_next _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
          _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hc, congrArg C.f hce⟩))) hadj_ab
      by_cases hat : a = prevIdx (prevIdx t)
      · have hbt_ne : b ≠ nextIdx (nextIdx t) := fun h => by
          apply hseg_ab
          rw [hat, segStart_nextIdx_of_mem hℓ Nv hNv_ne ha_t_mem (by rw [nextIdx_prevIdx hℓ]; exact hbt_not_Nv),
              h, prevIdx_nextIdx hℓ, ← segStart_prevIdx_of_not_mem hℓ Nv hNv_ne hct_not_Nv,
              prevIdx_nextIdx hℓ, ← segStart_prevIdx_of_not_mem hℓ Nv hNv_ne ht_not_Nv,
              ← segStart_prevIdx_of_not_mem hℓ Nv hNv_ne hbt_not_Nv,
              segStart_of_mem Nv hNv_ne ha_t_mem]
        have hppb_ne_t : prevIdx (prevIdx b) ≠ t := fun h => hbt_ne (by
          rw [← nextIdx_prevIdx hℓ b, ← nextIdx_prevIdx hℓ (prevIdx b), h])
        have hppb : prevIdx (prevIdx b) ∉ Nv := fun h =>
          hpb_not_Np (Finset.mem_image.mpr ⟨prevIdx (prevIdx b), h, nextIdx_prevIdx hℓ _⟩)
        have hppb_not_Nm : prevIdx (prevIdx b) ∉ Nv.image prevIdx := fun h => by
          obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp h; exact hpb (prevIdx_injective hℓ heq ▸ hc)
        have hb'_mem : prevIdx (prevIdx (prevIdx b)) ∈ Nv := by
          rcases Finset.mem_union.mp (hmem_t (prevIdx (prevIdx b)) hppb_ne_t) with h1 | h2
          · rcases Finset.mem_union.mp h1 with hN | hP
            · exact absurd hN hppb
            · obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp hP
              rwa [show prevIdx (prevIdx (prevIdx b)) = c by rw [← prevIdx_nextIdx hℓ c, heq]]
          · exact absurd h2 hppb_not_Nm
        have hab' : a ≠ prevIdx (prevIdx (prevIdx b)) := fun h => by
          apply hseg_ab
          rw [segStart_nextIdx_of_mem hℓ Nv hNv_ne ha hna,
              ← segStart_prevIdx_of_not_mem hℓ Nv hNv_ne hpb,
              ← nextIdx_prevIdx hℓ (prevIdx (prevIdx b)),
              segStart_nextIdx_of_mem hℓ Nv hNv_ne hb'_mem (by rwa [nextIdx_prevIdx hℓ]), h]
        have hdu_b : H.degree (C.f (prevIdx (prevIdx b))) = d :=
          hdeg_ub a b ha hb hadj_ab hb'_mem hpb hppb hab'
        have hub_ne_u1 : nextIdx (prevIdx (prevIdx (prevIdx b))) ≠ u₁ := fun h => by
          rw [nextIdx_prevIdx hℓ] at h
          exact hpb (by rw [← nextIdx_prevIdx hℓ (prevIdx b), h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu₁).2.2⟩)
        exact hcontra_Np (prevIdx (prevIdx (prevIdx b))) hb'_mem hub_ne_u1 (by rwa [nextIdx_prevIdx hℓ])
      · have hnna_ne_t : nextIdx (nextIdx a) ≠ t := fun h => hat (by
          rw [← prevIdx_nextIdx hℓ a, ← prevIdx_nextIdx hℓ (nextIdx a), h])
        have hnna : nextIdx (nextIdx a) ∉ Nv := fun h =>
          hna_not_Nm (Finset.mem_image.mpr ⟨nextIdx (nextIdx a), h, prevIdx_nextIdx hℓ _⟩)
        have hnna_not_Np : nextIdx (nextIdx a) ∉ Nv.image nextIdx := fun h => by
          obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp h; exact hna (nextIdx_injective hℓ heq ▸ hc)
        have hv2_mem : nextIdx (nextIdx (nextIdx a)) ∈ Nv := by
          rcases Finset.mem_union.mp (hmem_t (nextIdx (nextIdx a)) hnna_ne_t) with h1 | h2
          · rcases Finset.mem_union.mp h1 with hN | hP
            · exact absurd hN hnna
            · exact absurd hP hnna_not_Np
          · obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp h2
            rwa [show nextIdx (nextIdx (nextIdx a)) = c by rw [← nextIdx_prevIdx hℓ c, heq]]
        have hbv2 : b ≠ nextIdx (nextIdx (nextIdx a)) := fun h => by
          apply hseg_ab
          rw [segStart_nextIdx_of_mem hℓ Nv hNv_ne ha hna, h, prevIdx_nextIdx hℓ,
              segStart_nextIdx_of_not_mem hℓ Nv hNv_ne hnna, segStart_nextIdx_of_mem hℓ Nv hNv_ne ha hna]
        have hdw_a : H.degree (C.f (nextIdx (nextIdx a))) = d :=
          hdeg_wa a b ha hb hadj_ab hv2_mem hna hnna hbv2
        have hwa_ne_u1 : prevIdx (nextIdx (nextIdx (nextIdx a))) ≠ u₁ := fun h => by
          rw [prevIdx_nextIdx hℓ] at h
          exact hna (by rw [← prevIdx_nextIdx hℓ (nextIdx a), h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu₁).2.1⟩)
        exact hcontra_Nm (nextIdx (nextIdx (nextIdx a))) hv2_mem hwa_ne_u1 (by rwa [prevIdx_nextIdx hℓ])
    -- Split Case B on `H.Adj (C.f (prevIdx t)) (C.f (nextIdx t))`!
    by_cases hbtct : H.Adj (C.f (prevIdx t)) (C.f (nextIdx t))
    · -- Subcase B2: `b_t ~ c_t` ⇒ `¬ (u₁ ~ t)` by `hoa_lemma4_indep`, so `htough_Nv` gives a cross-edge!
      have hu1t : ¬ H.Adj (C.f u₁) (C.f t) := fun hadj =>
        hL4_next (C.f (prevIdx t))
          (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨prevIdx (prevIdx t), ha_t_mem, by rw [nextIdx_prevIdx hℓ]⟩)))
          (C.f (nextIdx t))
          (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₁, hu₁, hadj⟩, rfl⟩))
          hbtct
      obtain ⟨p, q, hpN, hqN, hseg_ne, hpq⟩ := htough_Nv
      have hclose_t_edge : ∀ k : Fin ℓ, k ∉ Nv → k ≠ t →
          segStart Nv hNv_ne t ≠ segStart Nv hNv_ne k → H.Adj (C.f t) (C.f k) → False := fun k hkN hkt hsegtk htk => by
        have hkpm : k ∈ Nv.image nextIdx ∨ k ∈ Nv.image prevIdx := by
          rcases Finset.mem_union.mp (hmem_t k hkt) with h1 | h2
          · rcases Finset.mem_union.mp h1 with hN | hP
            · exact absurd hN hkN
            · exact Or.inl hP
          · exact Or.inr h2
        have hseg_t : segStart Nv hNv_ne t = prevIdx (prevIdx t) := by
          rw [← segStart_prevIdx_of_not_mem hℓ Nv hNv_ne ht_not_Nv,
              ← segStart_prevIdx_of_not_mem hℓ Nv hNv_ne hbt_not_Nv,
              segStart_of_mem Nv hNv_ne ha_t_mem]
        rcases hkpm with hkP | hkM
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hkP
          have hna : nextIdx a ∉ Nv := hkN
          have ha_ne_at : a ≠ prevIdx (prevIdx t) := fun h =>
            hsegtk (by rw [hseg_t, segStart_nextIdx_of_mem hℓ Nv hNv_ne ha hna, h])
          have hdbt : cycDist t (prevIdx t) = ℓ - 1 := cycDist_prevIdx_self hℓ t
          have hdat : cycDist t (prevIdx (prevIdx t)) = ℓ - 2 := by
            rw [cycDist_prevIdx_eq hℓ t (prevIdx t) (prevIdx_ne_self hℓ t).symm, hdbt]; omega
          have ha_ne_t : a ≠ t := fun h => ht_not_Nv (h ▸ ha)
          have ha_ne_ct : a ≠ nextIdx t := fun h => hct_not_Nv (h ▸ ha)
          have ha_ne_bt : a ≠ prevIdx t := fun h => hbt_not_Nv (h ▸ ha)
          have hda_pos : 2 ≤ cycDist t a := by
            have h1 : cycDist t a ≠ 0 := fun h => ha_ne_t ((cycDist_eq_zero_iff t a).mp h).symm
            have h2 : cycDist t a ≠ 1 := fun h => by
              have hct1 : cycDist t (nextIdx t) = 1 := by
                have := cycDist_nextIdx_right hℓ t t (nextIdx_ne_self hℓ t); rwa [cycDist_self] at this
              have e1 := add_cycDist_mod t a; have e2 := add_cycDist_mod t (nextIdx t)
              rw [h, ← hct1] at e1; exact ha_ne_ct (Fin.ext (e1.symm.trans e2))
            omega
          have hda_le : cycDist t a ≤ ℓ - 4 := by
            have hlt := cycDist_lt (by omega : 0 < ℓ) t a
            have hna_ne_at : nextIdx a ≠ prevIdx (prevIdx t) := fun h =>
              max_cycle_no_consec_nbr C hmax hv a (Finset.mem_filter.mp ha).2 (h ▸ (Finset.mem_filter.mp ha_t_mem).2)
            have h1 : cycDist t a ≠ ℓ - 1 := fun h => by
              have e1 := add_cycDist_mod t a; have e2 := add_cycDist_mod t (prevIdx t)
              rw [h, ← hdbt] at e1; exact ha_ne_bt (Fin.ext (e1.symm.trans e2))
            have h2 : cycDist t a ≠ ℓ - 2 := fun h => by
              have e1 := add_cycDist_mod t a; have e2 := add_cycDist_mod t (prevIdx (prevIdx t))
              rw [h, ← hdat] at e1; exact ha_ne_at (Fin.ext (e1.symm.trans e2))
            have h3 : cycDist t a ≠ ℓ - 3 := fun h => by
              have hd_na := cycDist_nextIdx_right hℓ t a (fun h' => hkt h')
              have e1 := add_cycDist_mod t (nextIdx a); have e2 := add_cycDist_mod t (prevIdx (prevIdx t))
              rw [hd_na, h, show ℓ - 3 + 1 = ℓ - 2 by omega, ← hdat] at e1; exact hna_ne_at (Fin.ext (e1.symm.trans e2))
            omega
          have hdua : cycDist t (nextIdx a) = cycDist t a + 1 := cycDist_nextIdx_right hℓ t a (fun h => hkt h)
          obtain ⟨C', hnot⟩ := splice_ell_avoid_bt C hv (Finset.mem_filter.mp ha).2
            (Finset.mem_filter.mp ha_t_mem).2 htk (by omega) ⟨hda_pos, hdua, by omega, hdat, hdbt⟩
          have hdbt_deg : H.degree (C.f (prevIdx t)) = d := hall_deg_eq C' _ hnot
          have hbt_ne_u1 : nextIdx (prevIdx (prevIdx t)) ≠ u₁ := fun h => by
            rw [nextIdx_prevIdx hℓ] at h
            exact ht_not_Nv (by rw [← nextIdx_prevIdx hℓ t, h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu₁).2.2⟩)
          exact hcontra_Np (prevIdx (prevIdx t)) ha_t_mem hbt_ne_u1 (by rwa [nextIdx_prevIdx hℓ])
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hkM
          -- Mirror on `C.reverse`: `revIdx t` has `prevIdx (prevIdx (revIdx t)) = revIdx (nextIdx (nextIdx t))`
          let Cr := C.reverse
          have hvr : v ∉ Cr.verts := by rwa [CycleVec.reverse_verts]
          have htr_at : H.Adj v (Cr.f (prevIdx (prevIdx (revIdx t)))) := by
            rw [← revIdx_nextIdx hℓ, ← revIdx_nextIdx hℓ]
            show H.Adj v (C.f (revIdx (revIdx _))); rw [revIdx_involutive]
            exact (Finset.mem_filter.mp ha_t'_mem).2
          have hrb : H.Adj v (Cr.f (revIdx b)) := by
            show H.Adj v (C.f (revIdx (revIdx b))); rw [revIdx_involutive]; exact (Finset.mem_filter.mp hb).2
          have htr_adj : H.Adj (Cr.f (revIdx t)) (Cr.f (nextIdx (revIdx b))) := by
            rw [← revIdx_prevIdx hℓ]
            show H.Adj (C.f (revIdx (revIdx t))) (C.f (revIdx (revIdx (prevIdx b))))
            rw [revIdx_involutive, revIdx_involutive]; exact htk
          have hb_ne_at' : b ≠ nextIdx (nextIdx t) := fun h => by
            apply hsegtk
            rw [hseg_t, h, prevIdx_nextIdx hℓ, ← segStart_prevIdx_of_not_mem hℓ Nv hNv_ne hct_not_Nv,
                prevIdx_nextIdx hℓ, ← segStart_prevIdx_of_not_mem hℓ Nv hNv_ne ht_not_Nv,
                ← segStart_prevIdx_of_not_mem hℓ Nv hNv_ne hbt_not_Nv, segStart_of_mem Nv hNv_ne ha_t_mem]
          have h1 : cycDist (revIdx t) (prevIdx (revIdx t)) = ℓ - 1 := cycDist_prevIdx_self hℓ (revIdx t)
          have h2 : cycDist (revIdx t) (prevIdx (prevIdx (revIdx t))) = ℓ - 2 := by
            rw [cycDist_prevIdx_eq hℓ (revIdx t) (prevIdx (revIdx t)) (prevIdx_ne_self hℓ _).symm, h1]; omega
          have hrb_ne_rt : revIdx b ≠ revIdx t := fun h => ht_not_Nv (revIdx_injective h ▸ hb)
          have hrb_ne_nrt : revIdx b ≠ nextIdx (revIdx t) := fun h => by
            rw [← revIdx_prevIdx hℓ] at h; exact hbt_not_Nv (revIdx_injective h ▸ hb)
          have hrb_ne_prt : revIdx b ≠ prevIdx (revIdx t) := fun h => by
            rw [← revIdx_nextIdx hℓ] at h; exact hct_not_Nv (revIdx_injective h ▸ hb)
          have hrb_ne_pprt : revIdx b ≠ prevIdx (prevIdx (revIdx t)) := fun h => by
            rw [← revIdx_nextIdx hℓ, ← revIdx_nextIdx hℓ] at h; exact hb_ne_at' (revIdx_injective h)
          have hnrb_ne_pprt : nextIdx (revIdx b) ≠ prevIdx (prevIdx (revIdx t)) := fun h => by
            rw [← revIdx_prevIdx hℓ, ← revIdx_nextIdx hℓ, ← revIdx_nextIdx hℓ] at h
            have hpb_eq : prevIdx b = nextIdx (nextIdx t) := revIdx_injective h
            exact max_cycle_no_consec_nbr C hmax hv (prevIdx b) (hpb_eq ▸ (Finset.mem_filter.mp ha_t'_mem).2)
              (by rw [nextIdx_prevIdx hℓ]; exact (Finset.mem_filter.mp hb).2)
          have hdnrb : cycDist (revIdx t) (nextIdx (revIdx b)) = cycDist (revIdx t) (revIdx b) + 1 :=
            cycDist_nextIdx_right hℓ (revIdx t) (revIdx b) (fun h => by
              rw [← revIdx_prevIdx hℓ] at h; exact hkt (revIdx_injective h))
          have hdb_pos : 2 ≤ cycDist (revIdx t) (revIdx b) := by
            have hd0 : cycDist (revIdx t) (revIdx b) ≠ 0 := fun h => hrb_ne_rt ((cycDist_eq_zero_iff _ _).mp h).symm
            have hd1 : cycDist (revIdx t) (revIdx b) ≠ 1 := fun h => by
              have hc1 : cycDist (revIdx t) (nextIdx (revIdx t)) = 1 := by
                have := cycDist_nextIdx_right hℓ (revIdx t) (revIdx t) (nextIdx_ne_self hℓ _); rwa [cycDist_self] at this
              have e1 := add_cycDist_mod (revIdx t) (revIdx b); have e2 := add_cycDist_mod (revIdx t) (nextIdx (revIdx t))
              rw [h, ← hc1] at e1; exact hrb_ne_nrt (Fin.ext (e1.symm.trans e2))
            omega
          have hdb_le : cycDist (revIdx t) (revIdx b) ≤ ℓ - 4 := by
            have hlt := cycDist_lt (by omega : 0 < ℓ) (revIdx t) (revIdx b)
            have hd1 : cycDist (revIdx t) (revIdx b) ≠ ℓ - 1 := fun h => by
              have e1 := add_cycDist_mod (revIdx t) (revIdx b); have e2 := add_cycDist_mod (revIdx t) (prevIdx (revIdx t))
              rw [h, ← h1] at e1; exact hrb_ne_prt (Fin.ext (e1.symm.trans e2))
            have hd2 : cycDist (revIdx t) (revIdx b) ≠ ℓ - 2 := fun h => by
              have e1 := add_cycDist_mod (revIdx t) (revIdx b); have e2 := add_cycDist_mod (revIdx t) (prevIdx (prevIdx (revIdx t)))
              rw [h, ← h2] at e1; exact hrb_ne_pprt (Fin.ext (e1.symm.trans e2))
            have hd3 : cycDist (revIdx t) (revIdx b) ≠ ℓ - 3 := fun h => by
              have e1 := add_cycDist_mod (revIdx t) (nextIdx (revIdx b)); have e2 := add_cycDist_mod (revIdx t) (prevIdx (prevIdx (revIdx t)))
              rw [hdnrb, h, show ℓ - 3 + 1 = ℓ - 2 by omega, ← h2] at e1; exact hnrb_ne_pprt (Fin.ext (e1.symm.trans e2))
            omega
          obtain ⟨C', hnot⟩ := splice_ell_avoid_bt Cr hvr hrb htr_at htr_adj (by omega) ⟨hdb_pos, hdnrb, by omega, h2, h1⟩
          have hfeq : Cr.f (prevIdx (revIdx t)) = C.f (nextIdx t) := by
            rw [← revIdx_nextIdx hℓ]; show C.f (revIdx (revIdx _)) = _; rw [revIdx_involutive]
          rw [hfeq] at hnot
          have hdct_deg : H.degree (C.f (nextIdx t)) = d := hall_deg_eq C' _ hnot
          have hct_ne_u1 : prevIdx (nextIdx (nextIdx t)) ≠ u₁ := fun h => by
            rw [prevIdx_nextIdx hℓ] at h
            exact ht_not_Nv (by rw [← prevIdx_nextIdx hℓ t, h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu₁).2.1⟩)
          exact hcontra_Nm (nextIdx (nextIdx t)) ha_t'_mem hct_ne_u1 (by rwa [prevIdx_nextIdx hℓ])
      by_cases hpt : p = t
      · exact hclose_t_edge q hqN (fun h => hseg_ne (by rw [hpt, h])) (hpt ▸ hseg_ne) (hpt ▸ hpq)
      · by_cases hqt : q = t
        · exact hclose_t_edge p hpN hpt (hqt ▸ hseg_ne.symm) (hqt ▸ hpq.symm)
        · have hpm : ∀ k : Fin ℓ, k ∉ Nv → k ≠ t → k ∈ Nv.image nextIdx ∨ k ∈ Nv.image prevIdx := fun k hk hkt => by
            rcases Finset.mem_union.mp (hmem_t k hkt) with h1 | h2
            · rcases Finset.mem_union.mp h1 with hN | hP
              · exact absurd hN hk
              · exact Or.inl hP
            · exact Or.inr h2
          rcases hpm p hpN hpt with hpp | hpm' <;> rcases hpm q hqN hqt with hqp | hqm'
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpp; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hqp
            exact hL4_next _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
              _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))) hpq
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpp; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hqm'
            exact hclose_cross_B a b ha hb hseg_ne hpq
          · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hpm'; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hqp
            exact hclose_cross_B a b ha hb hseg_ne.symm hpq.symm
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpm'; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hqm'
            exact hL4_prev _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
              _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))) hpq
    · -- Subcase B1: `¬ (b_t ~ c_t)` ⇒ delete `S' = insert (C.f t) (Nv.image C.f)` (size `d + 1`),
      -- partition complement into `d + 2` pieces (`{v}`, `{C.f (nextIdx t)}`, and `d` segments) ⇒ cross-edge!
      let S' : Finset W := insert (C.f t) (Nv.image C.f)
      have ht_not_img : C.f t ∉ Nv.image C.f := fun h => by
        obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp h; exact ht_not_Nv (C.inj heq ▸ ha)
      have hS'_card : S'.card = Nv.card + 1 := by
        dsimp only [S']; rw [Finset.card_insert_of_notMem ht_not_img, Finset.card_image_of_injective _ C.inj]
      have eNv : Nv ≃ Fin Nv.card := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])
      let f' : {w : W // w ∉ S'} → Fin (S'.card + 1) := fun x =>
        Fin.cast (by omega : Nv.card + 2 = S'.card + 1) (
          if hxC : x.1 ∈ C.verts then
            let k := Classical.choose (C.mem_verts.mp hxC)
            if k = nextIdx t then 1
            else (eNv ⟨segStart Nv hNv_ne k, segStart_mem Nv hNv_ne k⟩).succ.succ
          else 0)
      have hsurj' : Function.Surjective f' := fun c => by
        let c0 : Fin (Nv.card + 2) := Fin.cast (by omega) c
        suffices ∃ x : {w : W // w ∉ S'},
            (if hxC : x.1 ∈ C.verts then
              let k := Classical.choose (C.mem_verts.mp hxC)
              if k = nextIdx t then (1 : Fin (Nv.card + 2))
              else (eNv ⟨segStart Nv hNv_ne k, segStart_mem Nv hNv_ne k⟩).succ.succ
            else 0) = c0 by
          obtain ⟨x, hx⟩ := this; exact ⟨x, by dsimp only [f']; rw [hx]; exact Fin.ext (by simp [c0])⟩
        refine Fin.cases ?_ (fun c1 => Fin.cases ?_ ?_ c1) c0
        · have hvS' : v ∉ S' := fun h => by
            rcases Finset.mem_insert.mp h with rfl | h2
            · exact hv (C.mem_verts.mpr ⟨t, rfl⟩)
            · obtain ⟨a, _, hae⟩ := Finset.mem_image.mp h2; exact hv (hae ▸ C.mem_verts.mpr ⟨a, rfl⟩)
          exact ⟨⟨v, hvS'⟩, by rw [dif_neg hv]⟩
        · have hctS' : C.f (nextIdx t) ∉ S' := fun h => by
            rcases Finset.mem_insert.mp h with heq | h2
            · exact nextIdx_ne_self hℓ t (C.inj heq)
            · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h2; exact hct_not_Nv (C.inj hae ▸ ha)
          have hmemC : C.f (nextIdx t) ∈ C.verts := C.mem_verts.mpr ⟨nextIdx t, rfl⟩
          refine ⟨⟨C.f (nextIdx t), hctS'⟩, ?_⟩
          rw [dif_pos hmemC]
          have hk : Classical.choose (C.mem_verts.mp hmemC) = nextIdx t := C.inj (Classical.choose_spec (C.mem_verts.mp hmemC))
          simp [hk]
        · intro r
          let a := (eNv.symm r).1; have ha := (eNv.symm r).2
          have hna : nextIdx a ∉ Nv := fun h => max_cycle_no_consec_nbr C hmax hv a (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp h).2
          have hna_ne_t : nextIdx a ≠ t := fun h => ht_not_Np (Finset.mem_image.mpr ⟨a, ha, h⟩)
          have hna_ne_ct : nextIdx a ≠ nextIdx t := fun h => ht_not_Nv (nextIdx_injective hℓ h ▸ ha)
          have hnaS' : C.f (nextIdx a) ∉ S' := fun h => by
            rcases Finset.mem_insert.mp h with heq | h2
            · exact hna_ne_t (C.inj heq)
            · obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp h2; exact hna (C.inj hbe ▸ hb)
          have hmemC : C.f (nextIdx a) ∈ C.verts := C.mem_verts.mpr ⟨nextIdx a, rfl⟩
          refine ⟨⟨C.f (nextIdx a), hnaS'⟩, ?_⟩
          rw [dif_pos hmemC]
          have hk : Classical.choose (C.mem_verts.mp hmemC) = nextIdx a := C.inj (Classical.choose_spec (C.mem_verts.mp hmemC))
          simp only [hk, hna_ne_ct, ↓reduceIte]
          have hseg : segStart Nv hNv_ne (nextIdx a) = a := segStart_nextIdx_of_mem hℓ Nv hNv_ne ha hna
          exact congrArg (fun z : Fin Nv.card => z.succ.succ)
            (by calc eNv ⟨segStart Nv hNv_ne (nextIdx a), _⟩ = eNv (eNv.symm r) := congrArg eNv (Subtype.ext hseg)
              _ = r := eNv.apply_symm_apply r)
      obtain ⟨x, y, hxy, hfne⟩ := htough S' ⟨C.f t, Finset.mem_insert_self _ _⟩ f' hsurj'
      have hno_v : ∀ a b : {w : W // w ∉ S'}, a.1 = v → ¬ H.Adj a.1 b.1 := fun a b hav hadj => by
        rw [hav] at hadj
        obtain ⟨k, hk⟩ := C.mem_verts.mp (hall_on_C b.1 (fun h => H.loopless.irrefl v (h ▸ hadj)))
        exact b.2 (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk ▸ hadj⟩, hk⟩))
      have hxC : x.1 ∈ C.verts := hall_on_C x.1 (fun h => hno_v x y h hxy)
      have hyC : y.1 ∈ C.verts := hall_on_C y.1 (fun h => hno_v y x h hxy.symm)
      obtain ⟨p, hp⟩ := C.mem_verts.mp hxC; obtain ⟨q, hq⟩ := C.mem_verts.mp hyC
      have hpN : p ∉ Nv := fun h => x.2 (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p, h, hp⟩))
      have hqN : q ∉ Nv := fun h => y.2 (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q, h, hq⟩))
      have hpt : p ≠ t := fun h => x.2 (by rw [← hp, h]; exact Finset.mem_insert_self _ _)
      have hqt : q ≠ t := fun h => y.2 (by rw [← hq, h]; exact Finset.mem_insert_self _ _)
      have hpq : H.Adj (C.f p) (C.f q) := hp ▸ hq ▸ hxy
      have hkp : Classical.choose (C.mem_verts.mp hxC) = p := C.inj ((Classical.choose_spec (C.mem_verts.mp hxC)).trans hp.symm)
      have hkq : Classical.choose (C.mem_verts.mp hyC) = q := C.inj ((Classical.choose_spec (C.mem_verts.mp hyC)).trans hq.symm)
      have hpm : ∀ k : Fin ℓ, k ∉ Nv → k ≠ t → k ∈ Nv.image nextIdx ∨ k ∈ Nv.image prevIdx := fun k hk hkt => by
        rcases Finset.mem_union.mp (hmem_t k hkt) with h1 | h2
        · rcases Finset.mem_union.mp h1 with hN | hP
          · exact absurd hN hk
          · exact Or.inl hP
        · exact Or.inr h2
      have hseg_of_ne : ∀ a b : Fin ℓ, a ∈ Nv → b ∈ Nv →
          (nextIdx a = p ∧ prevIdx b = q ∨ nextIdx a = q ∧ prevIdx b = p) →
          H.Adj (C.f (nextIdx a)) (C.f (prevIdx b)) → False := fun a b ha hb hpair hadj => by
        have hseg_ne' : segStart Nv hNv_ne (nextIdx a) ≠ segStart Nv hNv_ne (prevIdx b) := by
          intro hseq
          have hnot_btct : ¬ (nextIdx a = prevIdx t ∧ prevIdx b = nextIdx t) := fun ⟨h1, h2⟩ =>
            hbtct (h1 ▸ h2 ▸ hadj)
          have hna_ne_ct : nextIdx a ≠ nextIdx t := fun h => ht_not_Nv (nextIdx_injective hℓ h ▸ ha)
          have hpb_ne_ct : prevIdx b ≠ nextIdx t := fun h => by
            apply hnot_btct; refine ⟨?_, h⟩
            have hna : nextIdx a ∉ Nv := fun hn => max_cycle_no_consec_nbr C hmax hv a (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hn).2
            rw [segStart_nextIdx_of_mem hℓ Nv hNv_ne ha hna, h,
                ← segStart_prevIdx_of_not_mem hℓ Nv hNv_ne hct_not_Nv,
                prevIdx_nextIdx hℓ,
                ← segStart_prevIdx_of_not_mem hℓ Nv hNv_ne ht_not_Nv,
                ← segStart_prevIdx_of_not_mem hℓ Nv hNv_ne hbt_not_Nv,
                segStart_of_mem Nv hNv_ne ha_t_mem] at hseq
            rw [hseq, nextIdx_prevIdx hℓ]
          apply hfne; dsimp only [f']; congr 1; rw [dif_pos hxC, dif_pos hyC]
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp only [hkp, hkq, hna_ne_ct, hpb_ne_ct, ↓reduceIte, hseq]
          · simp only [hkp, hkq, hna_ne_ct, hpb_ne_ct, ↓reduceIte, hseq]
        exact hclose_cross_B a b ha hb hseg_ne' hadj
      rcases hpm p hpN hpt with hpp | hpm' <;> rcases hpm q hqN hqt with hqp | hqm'
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpp; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hqp
        exact hL4_next _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
          _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))) hpq
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpp; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hqm'
        exact hseg_of_ne a b ha hb (Or.inl ⟨rfl, rfl⟩) hpq
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hpm'; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hqp
        exact hseg_of_ne a b ha hb (Or.inr ⟨rfl, rfl⟩) hpq.symm
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpm'; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hqm'
        exact hL4_prev _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
          _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))) hpq

end Sigma3Window

/-- **σ₃-Generalized Hoa Window Extraction on `G' = G - z` (0 sorry)**:
    Replaces `hΔ_le : Δ ≤ s - 2` in `DelZ_Window.delZ_hoa_window_extract` with explicit `σ₃` hypotheses
    (`|V'| ≤ σ₃ ≤ 3 * (s - 1) + 1`), using `exists_hoa_seed_of_sigma3_le_3d1` for the BMSV-9 seed when
    `σ₃ = 3 * (s - 1) + 1`, and additionally returning `σ₃ + 5 ≤ W.card + (2 * s + Δ - 1)`
    (which gives `5 ≤ W.card` when `s = 10, Δ = 9, σ₃ = 28`)! -/
theorem delZ_hoa_window_extract_of_sigma3 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ σ₃ : ℕ} (hs : 6 ≤ s) (hΔ1 : 1 ≤ Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hn : Fintype.card V = 2 * s + Δ)
    (htough : IsOneTough (G.induce {v : V | v ≠ z}))
    (hnotT : ¬ IsTraceable G)
    (hσ3_ge : Fintype.card ({v : V | v ≠ z} : Set V) ≤ σ₃)
    (hσ3_ub : σ₃ ≤ 3 * (s - 1) + 1)
    (hsigma3 : ∀ x y w : ({v : V | v ≠ z} : Set V), x ≠ y → x ≠ w → y ≠ w →
      ¬ (G.induce {v : V | v ≠ z}).Adj x y →
      ¬ (G.induce {v : V | v ≠ z}).Adj x w →
      ¬ (G.induce {v : V | v ≠ z}).Adj y w →
      σ₃ ≤ (G.induce {v : V | v ≠ z}).degree x +
           (G.induce {v : V | v ≠ z}).degree y +
           (G.induce {v : V | v ≠ z}).degree w) :
    ∃ W S_W : Finset V,
      W.Nonempty ∧ Disjoint W S_W ∧ z ∉ W ∧ z ∉ S_W ∧
      (∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W) ∧
      s + 3 ≤ W.card + Δ ∧
      σ₃ + 5 ≤ W.card + (2 * s + Δ - 1) ∧
      2 * S_W.card + 4 ≤ 2 * s + Δ := by
  let G' := G.induce {v : V | v ≠ z}
  have hcardV' : Fintype.card ({v : V | v ≠ z} : Set V) = 2 * s + Δ - 1 := by
    rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]; omega
  haveI : Nonempty ({v : V | v ≠ z} : Set V) := Fintype.card_pos_iff.mp (by omega)
  have hminG' : ∀ v : ({v : V | v ≠ z} : Set V), s - 1 ≤ G'.degree v := delZ_degree_ge G z hrest
  have hcyc3 : ∃ ℓ : ℕ, 3 ≤ ℓ ∧ Nonempty (CycleVec G' ℓ) :=
    exists_cycle_of_minDeg_ge2 G' (fun v => by have := hminG' v; omega)
  obtain ⟨ℓ, C₀, hmax⟩ := exists_max_cycleVec G' hcyc3
  have hℓ_le : ℓ ≤ Fintype.card ({v : V | v ≠ z} : Set V) := by
    have hc := Finset.card_le_card (Finset.subset_univ C₀.verts)
    rwa [C₀.card_verts, Finset.card_univ] at hc
  have hℓ_lt : ℓ < Fintype.card ({v : V | v ≠ z} : Set V) := by
    by_contra hge
    have hℓ_eq : ℓ = Fintype.card ({v : V | v ≠ z} : Set V) := by omega
    exact hnotT (isTraceable_of_hamCycle_delZ G hConn z (hℓ_eq ▸ C₀))
  let σ₃' := max σ₃ (3 * (s - 1))
  have hσ3'_ge : Fintype.card ({v : V | v ≠ z} : Set V) ≤ σ₃' := le_trans hσ3_ge (le_max_left _ _)
  have hσ3'_ub : σ₃' ≤ 3 * (s - 1) + 1 := max_le hσ3_ub (by omega)
  have hsigma3' : ∀ x y w : ({v : V | v ≠ z} : Set V), x ≠ y → x ≠ w → y ≠ w →
      ¬ G'.Adj x y → ¬ G'.Adj x w → ¬ G'.Adj y w →
      σ₃' ≤ G'.degree x + G'.degree y + G'.degree w := fun x y w h1 h2 h3 h4 h5 h6 =>
    max_le (hsigma3 x y w h1 h2 h3 h4 h5 h6) (by have := hminG' x; have := hminG' y; have := hminG' w; omega)
  have hdom_all : ∀ C : CycleVec G' ℓ, ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ G'.Adj x y := fun C x hx y hy =>
    bmsv_theorem5 G' htough (fun a b c h1 h2 h3 h4 h5 h6 => hσ3'_ge.trans (hsigma3' a b c h1 h2 h3 h4 h5 h6))
      C hmax x y hx hy
  have hseed : ∃ (C : CycleVec G' ℓ) (v : ({v : V | v ≠ z} : Set V)),
      v ∉ C.verts ∧ σ₃' ≤ 3 * G'.degree v :=
    exists_hoa_seed_of_sigma3_le_3d1 G' htough (d := s - 1) (by omega) hminG' C₀ hmax hdom_all
      hℓ_lt hσ3'_ge hσ3'_ub hsigma3'
  obtain ⟨I, hI_indep, hI_card, hNI_card⟩ :=
    hoa_theorem1 G' htough hmax hdom_all hℓ_lt hσ3'_ge hsigma3' hseed
  let N_I : Finset ({v : V | v ≠ z} : Set V) :=
    Finset.univ.filter (fun w : ({v : V | v ≠ z} : Set V) => ∃ x ∈ I, G'.Adj x w)
  have hNI_card' : 2 * N_I.card + 2 ≤ ℓ := hNI_card
  let W : Finset V := I.image Subtype.val
  let S_W : Finset V := N_I.image Subtype.val
  have hW_card : W.card = I.card := Finset.card_image_of_injective I Subtype.val_injective
  have hSW_card : S_W.card = N_I.card := Finset.card_image_of_injective N_I Subtype.val_injective
  have hσ3_le_σ3' : σ₃ ≤ σ₃' := le_max_left _ _
  have h3s3_le_σ3' : 3 * (s - 1) ≤ σ₃' := le_max_right _ _
  refine ⟨W, S_W, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.card_pos.mp (by omega)
  · rw [Finset.disjoint_left]; intro x hxW hxSW
    obtain ⟨a, haI, rfl⟩ := Finset.mem_image.mp hxW
    obtain ⟨b, hbN, hba⟩ := Finset.mem_image.mp hxSW
    have hab : b = a := Subtype.ext hba; subst hab
    obtain ⟨y, hyI, hyb⟩ := (Finset.mem_filter.mp hbN).2
    exact hI_indep y hyI b haI hyb
  · intro hz; obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hz; exact a.2 ha
  · intro hz; obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hz; exact a.2 ha
  · intro w hwW u hu
    obtain ⟨a, haI, rfl⟩ := Finset.mem_image.mp hwW
    obtain ⟨huz, huN⟩ := Finset.mem_erase.mp hu
    refine Finset.mem_image.mpr ⟨⟨u, huz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, haI, ?_⟩, rfl⟩
    exact (G.mem_neighborFinset a.1 u).mp huN
  · omega
  · omega
  · omega

/-! ### Section 2: Branch I Special Closures for `s = 10` and `delZ_absurd_of_hoa_window_s10` -/

/-- Shared shortest-path engine for `s = 10` Branch I when `Nb1 ∩ N(x₀) = ∅`:
    extracts a shortest walk `p` from `x₀` to `Nb1 ∪ W` (`ℓ = p.length ≥ 2`) and proves
    `(20 : ℝ) ≤ Ls G` from ANY connected `D0` containing `b₁` and `u0 = p.end`, dominating `W`,
    with `D0.card ≤ W.card + Nb1.card - 11`! -/
private lemma delZ_case2b_branchI_s10_sp (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ : ℕ}
    (hrest : ∀ v : V, v ≠ z → 10 ≤ G.degree v)
    (hn : Fintype.card V = 20 + Δ)
    (W S_W : Finset V) (hWdisj : Disjoint W S_W) (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (b₁ : V) (hb₁W : b₁ ∈ W) (_hb₁z : ¬ G.Adj b₁ z)
    (hNb1_sub : G.neighborFinset b₁ ⊆ S_W)
    (hNb1_card : 10 ≤ (G.neighborFinset b₁).card)
    (x₀ : V) (hx₀T : x₀ ∈ Finset.univ.erase z \ (W ∪ S_W))
    (hx₀_noNb1 : ∀ u ∈ G.neighborFinset b₁, ¬ G.Adj x₀ u)
    (hD0 : W.card + (G.neighborFinset b₁).card ≤ 9 + Δ →
      ∀ u0 ∈ G.neighborFinset b₁ ∪ W,
      ∃ D0 : Finset V, (G.induce (D0 : Set V)).Connected ∧
        b₁ ∈ D0 ∧ u0 ∈ D0 ∧ D0.card ≤ W.card + (G.neighborFinset b₁).card - 11 ∧
        ∀ w ∈ W, w ∈ D0 ∨ ∃ d ∈ D0, G.Adj d w) :
    (20 : ℝ) ≤ Ls G := by
  let Nb1 := G.neighborFinset b₁
  let M : Finset V := S_W \ Nb1
  let T : Finset V := Finset.univ.erase z \ (W ∪ S_W)
  have hNb_le : Nb1.card ≤ S_W.card := card_le_card hNb1_sub
  have hM_card : M.card = S_W.card - Nb1.card := by
    dsimp only [M]; rw [card_sdiff, inter_eq_left.mpr hNb1_sub]
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := fun x hxT w hwW hxw => by
    have hxz : x ≠ z := (mem_erase.mp (mem_sdiff.mp hxT).1).1
    exact (mem_sdiff.mp hxT).2 (mem_union_right _
      (hW_nbr w hwW (mem_erase.mpr ⟨hxz, (G.mem_neighborFinset w x).mpr hxw.symm⟩)))
  have hTMz_eq : (insert z (T ∪ M)).card = 20 + Δ - W.card - Nb1.card := by
    have hz_not_WSW : z ∉ W ∪ S_W := fun h => (mem_union.mp h).elim hzW hzSW
    have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z :=
      fun x hx => mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), mem_univ x⟩
    have hWSW_le : W.card + S_W.card ≤ 19 + Δ := by
      have h1 := card_le_card hWSW_sub
      rw [card_union_of_disjoint hWdisj, card_erase_of_mem (mem_univ z), card_univ] at h1; omega
    have hTcard : T.card = 19 + Δ - (W.card + S_W.card) := by
      dsimp only [T]
      rw [card_sdiff, inter_eq_left.mpr hWSW_sub, card_erase_of_mem (mem_univ z),
        card_univ, card_union_of_disjoint hWdisj]; omega
    have hz_not_TM : z ∉ T ∪ M := fun h => (mem_union.mp h).elim
      (fun hT => (mem_erase.mp (mem_sdiff.mp hT).1).1 rfl) (fun hM => hzSW (mem_sdiff.mp hM).1)
    have hTM_disj : Disjoint T M := Finset.disjoint_left.mpr fun x hxT hxM =>
      (mem_sdiff.mp hxT).2 (mem_union_right _ (mem_sdiff.mp hxM).1)
    rw [card_insert_of_notMem hz_not_TM, card_union_of_disjoint hTM_disj, hTcard, hM_card]; omega
  have hx0_all_TMz : G.neighborFinset x₀ ⊆ insert z (T ∪ M) := fun w hw => by
    have hxw : G.Adj x₀ w := (G.mem_neighborFinset x₀ w).mp hw
    by_cases hwz : w = z
    · rw [hwz]; exact mem_insert_self z (T ∪ M)
    · by_cases hwW : w ∈ W
      · exact absurd hxw (hT_no_W x₀ hx₀T w hwW)
      · by_cases hwSW : w ∈ S_W
        · exact mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr ⟨hwSW, fun h => hx₀_noNb1 w h hxw⟩))
        · exact mem_insert_of_mem (mem_union_left _
            (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwz, mem_univ w⟩, fun h => (mem_union.mp h).elim hwW hwSW⟩))
  have hW_Nb_ub : W.card + Nb1.card ≤ 9 + Δ := by
    have hsub : insert x₀ (G.neighborFinset x₀) ⊆ insert z (T ∪ M) :=
      insert_subset (mem_insert_of_mem (mem_union_left _ hx₀T)) hx0_all_TMz
    have hx0_not : x₀ ∉ G.neighborFinset x₀ := fun h => G.irrefl ((G.mem_neighborFinset x₀ x₀).mp h)
    have hdeg := hrest x₀ (mem_erase.mp (mem_sdiff.mp hx₀T).1).1
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    have h1 := card_le_card hsub; rw [card_insert_of_notMem hx0_not, hTMz_eq] at h1; omega
  let Q (ℓ : ℕ) : Prop := ∃ u ∈ Nb1 ∪ W, ∃ p : G.Walk x₀ u, p.length = ℓ
  have hQex : ∃ ℓ, Q ℓ := by
    obtain ⟨p⟩ := hConn x₀ b₁; exact ⟨p.length, b₁, mem_union_right _ hb₁W, p, rfl⟩
  let ℓ := Nat.find hQex
  obtain ⟨u0, hu0, p, hplen⟩ := Nat.find_spec hQex
  have hQmin : ∀ ℓ' < ℓ, ¬ Q ℓ' := fun ℓ' hlt => Nat.find_min hQex hlt
  have hℓ_ge2 : 2 ≤ ℓ := by
    cases p with
    | nil =>
      rcases mem_union.mp hu0 with hNb | hW
      · exact False.elim ((mem_sdiff.mp hx₀T).2 (mem_union_right _ (hNb1_sub hNb)))
      · exact False.elim ((mem_sdiff.mp hx₀T).2 (mem_union_left _ hW))
    | @cons _ w _ hadj rest =>
      cases rest with
      | nil =>
        rcases mem_union.mp hu0 with hNb | hW
        · exact absurd hadj (hx₀_noNb1 _ hNb)
        · exact absurd hadj (hT_no_W x₀ hx₀T _ hW)
      | cons _ _ => simp at hplen; omega
  let extraIdx : Finset (Fin (ℓ + 1)) :=
    Finset.univ.filter (fun i : Fin (ℓ + 1) => 2 ≤ i.1 ∧ i.1 + 1 ≤ ℓ)
  have hextraIdx_card : ℓ - 2 ≤ extraIdx.card := by
    let eFin : Fin (ℓ - 2) ↪ Fin (ℓ + 1) :=
      ⟨fun j => ⟨j.1 + 2, by omega⟩,
       fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hsub : Finset.univ.map eFin ⊆ extraIdx := fun i hi => by
      obtain ⟨j, _, rfl⟩ := mem_map.mp hi
      exact mem_filter.mpr ⟨mem_univ _, by dsimp [eFin]; omega, by dsimp [eFin]; omega⟩
    have h1 := card_le_card hsub; rwa [card_map, card_univ, Fintype.card_fin] at h1
  let Extra : Finset V := extraIdx.image (fun i => p.getVert i.1)
  have hgetVert_inj : ∀ i j : Fin (ℓ + 1), p.getVert i.1 = p.getVert j.1 → i = j := by
    intro i j hij; by_contra hne
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this j i hij.symm (Ne.symm hne) (by omega)
    obtain ⟨⟨p1, hp1⟩, _⟩ := walk_split_at G p i.1 (by omega)
    obtain ⟨_, ⟨p2, hp2⟩⟩ := walk_split_at G p j.1 (by omega)
    let hq : G.Walk x₀ u0 := (p1.copy rfl hij).append p2
    have hqlen : hq.length < ℓ := by
      change ((p1.copy rfl hij).append p2).length < ℓ
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy, hp1, hp2, hplen]; omega
    exact hQmin hq.length hqlen ⟨u0, hu0, hq, rfl⟩
  have hExtra_card : ℓ - 2 ≤ Extra.card := by
    dsimp only [Extra]; rw [card_image_of_injOn (fun a _ b _ h => hgetVert_inj a b h)]; exact hextraIdx_card
  have hExtra_props : ∀ v ∈ Extra, v ∈ insert z (T ∪ M) ∧ v ∈ p.support.toFinset ∧
      v ∉ insert x₀ (G.neighborFinset x₀) := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    obtain ⟨_, hi2, hi_end⟩ := mem_filter.mp hi
    have hv_not_target : p.getVert i.1 ∉ Nb1 ∪ W := fun htg => by
      obtain ⟨⟨p1, hp1⟩, _⟩ := walk_split_at G p i.1 (by omega)
      exact hQmin p1.length (by omega) ⟨p.getVert i.1, htg, p1, rfl⟩
    have hv_not_Nb1 : p.getVert i.1 ∉ Nb1 := fun h => hv_not_target (mem_union_left _ h)
    have hv_not_W : p.getVert i.1 ∉ W := fun h => hv_not_target (mem_union_right _ h)
    have hv_TMz : p.getVert i.1 ∈ insert z (T ∪ M) := by
      by_cases hvz : p.getVert i.1 = z
      · exact hvz.symm ▸ mem_insert_self z (T ∪ M)
      · by_cases hvSW : p.getVert i.1 ∈ S_W
        · exact mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hv_not_Nb1⟩))
        · exact mem_insert_of_mem (mem_union_left _
            (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ _⟩, fun h => (mem_union.mp h).elim hv_not_W hvSW⟩))
    have hv_not_x0N : p.getVert i.1 ∉ insert x₀ (G.neighborFinset x₀) := fun hmem => by
      rcases mem_insert.mp hmem with heq | hN
      · have h0 : p.getVert (0 : Fin (ℓ + 1)).1 = x₀ := p.getVert_zero
        have := congrArg Fin.val (hgetVert_inj i ⟨0, by omega⟩ (heq.trans h0.symm)); dsimp at this; omega
      · obtain ⟨_, ⟨p2, hp2⟩⟩ := walk_split_at G p i.1 (by omega)
        let hq : G.Walk x₀ u0 := SimpleGraph.Walk.cons ((G.mem_neighborFinset x₀ _).mp hN) p2
        have hqlen : hq.length < ℓ := by
          change (SimpleGraph.Walk.cons _ p2).length < ℓ; rw [SimpleGraph.Walk.length_cons, hp2, hplen]; omega
        exact hQmin hq.length hqlen ⟨u0, hu0, hq, rfl⟩
    exact ⟨hv_TMz, List.mem_toFinset.mpr (p.getVert_mem_support i.1), hv_not_x0N⟩
  let Cov : Finset V := insert x₀ (G.neighborFinset x₀) ∪ Extra
  have hCov_sub : Cov ⊆ insert z (T ∪ M) :=
    union_subset (insert_subset (mem_insert_of_mem (mem_union_left _ hx₀T)) hx0_all_TMz)
      (fun v hv => (hExtra_props v hv).1)
  have hCov_card : 9 + ℓ ≤ Cov.card := by
    have hdisj : Disjoint (insert x₀ (G.neighborFinset x₀)) Extra :=
      Finset.disjoint_right.mpr fun v hv => (hExtra_props v hv).2.2
    have hx0_not : x₀ ∉ G.neighborFinset x₀ := fun h => G.irrefl ((G.mem_neighborFinset x₀ x₀).mp h)
    have hdeg := hrest x₀ (mem_erase.mp (mem_sdiff.mp hx₀T).1).1
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    dsimp only [Cov]; rw [card_union_of_disjoint hdisj, card_insert_of_notMem hx0_not]; omega
  obtain ⟨D0, hD0_conn, hb1D0, hu0D0, hD0_card, hD0_domW⟩ := hD0 hW_Nb_ub u0 hu0
  let D := D0 ∪ p.support.toFinset
  have hD_conn : (G.induce (D : Set V)).Connected := connected_union_walk_support G D0 hD0_conn p hu0D0
  have hp_card : p.support.toFinset.card ≤ ℓ + 1 := by
    calc p.support.toFinset.card ≤ p.support.length := List.toFinset_card_le _
      _ = p.length + 1 := p.length_support
      _ = ℓ + 1 := by omega
  have hW_pos : 1 ≤ W.card := card_pos.mpr ⟨b₁, hb₁W⟩
  have hW_pos : 1 ≤ W.card := card_pos.mpr ⟨b₁, hb₁W⟩
  have hCov_le : Cov.card ≤ (insert z (T ∪ M)).card := card_le_card hCov_sub
  have hD_card : D.card ≤ W.card + Nb1.card + ℓ - 11 := by
    have hu0_both : u0 ∈ D0 ∩ p.support.toFinset := mem_inter.mpr ⟨hu0D0, List.mem_toFinset.mpr p.end_mem_support⟩
    have hpos : 1 ≤ (D0 ∩ p.support.toFinset).card := card_pos.mpr ⟨u0, hu0_both⟩
    have hcu := card_union_add_card_inter D0 p.support.toFinset
    change (D0 ∪ p.support.toFinset).card ≤ _
    change D0.card ≤ W.card + Nb1.card - 11 at hD0_card
    change 10 ≤ Nb1.card at hNb1_card
    omega
  let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
  have hR_sub : R ⊆ insert z (T ∪ M) \ Cov := fun v hv => by
    have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
    refine mem_sdiff.mpr ⟨?_, fun hvCov => ?_⟩
    · by_cases hvz : v = z
      · rw [hvz]; exact mem_insert_self _ _
      · refine mem_insert_of_mem ?_
        by_cases hvW : v ∈ W
        · rcases hD0_domW v hvW with hvD0 | ⟨d, hdD0, hdv⟩
          · exact False.elim (hvnotD (mem_union_left _ hvD0))
          · exact False.elim (hvno d (mem_union_left _ hdD0) hdv)
        · by_cases hvSW : v ∈ S_W
          · by_cases hvNb : v ∈ Nb1
            · exact False.elim (hvno b₁ (mem_union_left _ hb1D0) ((G.mem_neighborFinset b₁ v).mp hvNb))
            · exact mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hvNb⟩)
          · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩,
              fun h => (mem_union.mp h).elim hvW hvSW⟩)
    · rcases mem_union.mp hvCov with h1 | h2
      · rcases mem_insert.mp h1 with rfl | hN
        · exact hvnotD (mem_union_right _ (List.mem_toFinset.mpr p.start_mem_support))
        · exact hvno x₀ (mem_union_right _ (List.mem_toFinset.mpr p.start_mem_support))
            ((G.mem_neighborFinset x₀ v).mp hN)
      · exact hvnotD (mem_union_right _ (hExtra_props v h2).2.1)
  have hR_card : R.card ≤ (insert z (T ∪ M)).card - Cov.card := by
    have := card_le_card hR_sub; rwa [card_sdiff, inter_eq_left.mpr hCov_sub] at this
  have habs := cds_absorption G hConn D ⟨b₁, mem_union_left _ hb1D0⟩ hD_conn
  have hCov_le : Cov.card ≤ (insert z (T ∪ M)).card := card_le_card hCov_sub
  have h20 : 20 ≤ Fintype.card V - D.card - R.card := by
    change 10 ≤ Nb1.card at hNb1_card; omega
  exact (show (20 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h20).trans habs

/-- **Branch I closure for `(s = 10, Δ ∈ {8, 9}, a = 1)` (0 sorry)**:
    `M = ∅`, `|Nb1| = 10`, `|T| ≤ 2Δ - 4`.
    - `miss ≤ Δ - 1`: `12*C(7,4) = 420 < 3*C(10,4) = 630` (`Δ = 8`), `14*C(8,6) = 392 < 2*C(10,6) = 420` (`Δ = 9`).
    - `miss ≥ Δ`: either `delZ_case2b_branchI` (`Δ + 1 ≤ 10`), or `D = {x₀, b₁, u₀, u₁}` (`|D| ≤ 4, |R| ≤ Δ - 4`). -/
private lemma delZ_hoa_branchI_10_a1_89 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ : ℕ} (hΔ89 : Δ = 8 ∨ Δ = 9)
    (hrest : ∀ v : V, v ≠ z → 10 ≤ G.degree v)
    (hn : Fintype.card V = 20 + Δ)
    (W S_W : Finset V) (hdisj : Disjoint W S_W) (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_lb : 13 ≤ W.card + Δ) (hSW_eq : S_W.card = 10)
    (b₁ : V) (hb₁W : b₁ ∈ W) (hb₁_notz : ¬ G.Adj b₁ z) :
    (20 : ℝ) ≤ Ls G := by
  let T := (Finset.univ.erase z) \ (W ∪ S_W)
  let Nb1 := G.neighborFinset b₁
  have hNb1_sub : Nb1 ⊆ S_W := fun u hu =>
    hW_nbr b₁ hb₁W (mem_erase.mpr ⟨fun h => hb₁_notz (h ▸ (G.mem_neighborFinset b₁ u).mp hu), hu⟩)
  have hNb1_card : 10 ≤ Nb1.card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest b₁ (fun h => hzW (h ▸ hb₁W))
  have hNb1_eq : Nb1 = S_W := eq_of_subset_of_card_le hNb1_sub (by omega)
  have hz_not_WSW : z ∉ W ∪ S_W := fun h => (mem_union.mp h).elim hzW hzSW
  have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z :=
    fun x hx => mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), mem_univ x⟩
  have hT_card_eq : T.card = 19 + Δ - (W.card + 10) := by
    dsimp only [T]; rw [card_sdiff, inter_eq_left.mpr hWSW_sub, card_erase_of_mem (mem_univ z),
      card_univ, card_union_of_disjoint hdisj]; omega
  have hT_le : T.card ≤ 2 * Δ - 4 := by omega
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := fun x hxT w hwW hxw => by
    have hxz : x ≠ z := (mem_erase.mp (mem_sdiff.mp hxT).1).1
    exact (mem_sdiff.mp hxT).2 (mem_union_right _
      (hW_nbr w hwW (mem_erase.mpr ⟨hxz, (G.mem_neighborFinset w x).mpr hxw.symm⟩)))
  have hW_hit_2 : ∀ U : Finset V, U ⊆ S_W → 2 ≤ U.card → ∀ w ∈ W, ∃ u ∈ U, G.Adj u w :=
    fun U hUsub hU2 w hwW => by
      by_contra hno; push Not at hno
      have hsub : (G.neighborFinset w).erase z ⊆ S_W \ U := fun u hu =>
        mem_sdiff.mpr ⟨hW_nbr w hwW hu, fun huU => hno u huU ((G.mem_neighborFinset w u).mp (mem_erase.mp hu).2).symm⟩
      have hle := card_le_card hsub; rw [card_sdiff, inter_eq_left.mpr hUsub] at hle
      have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
      by_cases hz : z ∈ G.neighborFinset w
      · have := card_erase_of_mem hz; omega
      · rw [erase_eq_of_notMem hz] at hle; omega
  have hClose_star : ∀ (U : Finset V) (u : ℕ), U ⊆ Nb1 → U.card = u → 2 ≤ u →
      (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card + u + 2 ≤ Δ → (20 : ℝ) ≤ Ls G := by
    intro U u hUsub hUc hu2 hbound
    let D := insert b₁ U
    have hD_card : D.card ≤ u + 1 := by dsimp only [D]; have := card_insert_le b₁ U; omega
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw)
    let RT := T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)
    let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
    have hR_sub : R ⊆ insert z RT := fun v hv => by
      have hvno := (mem_filter.mp hv).2
      by_cases hvz : v = z
      · rw [hvz]; exact mem_insert_self _ _
      · refine mem_insert_of_mem ?_
        by_cases hvW : v ∈ W
        · obtain ⟨u', hu'U, hu'v⟩ := hW_hit_2 U (hUsub.trans hNb1_sub) (by omega) v hvW
          exact absurd hu'v (hvno u' (mem_insert_of_mem hu'U))
        · by_cases hvSW : v ∈ S_W
          · exact absurd ((G.mem_neighborFinset b₁ v).mp (show v ∈ Nb1 from hNb1_eq.symm ▸ hvSW)) (hvno b₁ (mem_insert_self _ _))
          · exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩,
              fun h => (mem_union.mp h).elim hvW hvSW⟩, fun w hw => hvno w (mem_insert_of_mem hw)⟩
    have hR_card : R.card ≤ RT.card + 1 := (card_le_card hR_sub).trans (card_insert_le _ _)
    have habs := cds_absorption G hConn D ⟨b₁, mem_insert_self _ _⟩ hD_conn
    have h20 : 20 ≤ Fintype.card V - D.card - R.card := by dsimp only [RT] at hR_card; omega
    exact (show (20 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h20).trans habs
  by_cases hall : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ Δ - 1
  · rcases hΔ89 with rfl | rfl
    · have h10 : Nat.choose 10 4 ≤ Nat.choose Nb1.card 4 := Nat.choose_le_choose 4 hNb1_card
      have hineq : T.card * Nat.choose 7 4 < 3 * Nat.choose Nb1.card 4 :=
        (Nat.mul_le_mul_right _ hT_le).trans_lt
          ((show 12 * Nat.choose 7 4 < 3 * Nat.choose 10 4 by decide).trans_le (Nat.mul_le_mul_left 3 h10))
      obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nb1 T hall hineq
      exact hClose_star U 4 hUsub hUc (by omega) (by omega)
    · have h10 : Nat.choose 10 6 ≤ Nat.choose Nb1.card 6 := Nat.choose_le_choose 6 hNb1_card
      have hineq : T.card * Nat.choose 8 6 < 2 * Nat.choose Nb1.card 6 :=
        (Nat.mul_le_mul_right _ hT_le).trans_lt
          ((show 14 * Nat.choose 8 6 < 2 * Nat.choose 10 6 by decide).trans_le (Nat.mul_le_mul_left 2 h10))
      obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nb1 T hall hineq
      exact hClose_star U 6 hUsub hUc (by omega) (by omega)
  · push Not at hall
    obtain ⟨x₀, hx₀T, hx₀_m⟩ := hall
    by_cases hx₀_pos : 0 < (Nb1 ∩ G.neighborFinset x₀).card
    · obtain ⟨u₀, hu₀⟩ := card_pos.mp hx₀_pos
      have hu₀Nb1 : u₀ ∈ Nb1 := (mem_inter.mp hu₀).1
      have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (mem_inter.mp hu₀).2
      obtain ⟨u₁, hu₁⟩ := card_pos.mp (show 0 < (Nb1.erase u₀).card by rw [card_erase_of_mem hu₀Nb1]; omega)
      have hu₁ne : u₁ ≠ u₀ := (mem_erase.mp hu₁).1
      have hu₁Nb1 : u₁ ∈ Nb1 := (mem_erase.mp hu₁).2
      let U : Finset V := {u₀, u₁}
      have hUsub : U ⊆ Nb1 := insert_subset hu₀Nb1 (singleton_subset_iff.mpr hu₁Nb1)
      have hU2 : U.card = 2 := card_pair hu₁ne.symm
      let D := insert x₀ (insert b₁ U)
      have hD_card : D.card ≤ 4 := by
        dsimp only [D]; have h1 := card_insert_le x₀ (insert b₁ U); have h2 := card_insert_le b₁ U; omega
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_of_adj G (insert b₁ U)
          (connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw))
          x₀ u₀ (mem_insert_of_mem (mem_insert_self _ _)) hx₀u₀.symm
      let Cov := insert x₀ (G.neighborFinset x₀ ∩ insert z T)
      have hCov_sub : Cov ⊆ insert z T := insert_subset (mem_insert_of_mem hx₀T) inter_subset_right
      have hCov_ge : Δ + 1 ≤ Cov.card := by
        have hxz : x₀ ≠ z := (mem_erase.mp (mem_sdiff.mp hx₀T).1).1
        have hsub : G.neighborFinset x₀ ⊆ (Nb1 ∩ G.neighborFinset x₀) ∪ (G.neighborFinset x₀ ∩ insert z T) := fun w hw => by
          have hxw := (G.mem_neighborFinset x₀ w).mp hw
          by_cases hwNb : w ∈ Nb1
          · exact mem_union_left _ (mem_inter.mpr ⟨hwNb, hw⟩)
          · refine mem_union_right _ (mem_inter.mpr ⟨hw, ?_⟩)
            by_cases hwz : w = z
            · rw [hwz]; exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwz, mem_univ w⟩,
                fun h => (mem_union.mp h).elim (fun hW => hT_no_W x₀ hx₀T w hW hxw) (fun hS => hwNb (hNb1_eq ▸ hS))⟩)
        have h1 := (card_le_card hsub).trans (card_union_le _ _)
        have h2 : (Nb1 \ G.neighborFinset x₀).card = Nb1.card - (Nb1 ∩ G.neighborFinset x₀).card := by rw [card_sdiff, inter_comm]
        have h3 : (Nb1 ∩ G.neighborFinset x₀).card ≤ Nb1.card := card_le_card inter_subset_left
        have h4 : 10 ≤ (G.neighborFinset x₀).card := by rw [G.card_neighborFinset_eq_degree]; exact hrest x₀ hxz
        have h5 : Cov.card = (G.neighborFinset x₀ ∩ insert z T).card + 1 :=
          card_insert_of_notMem fun h => G.irrefl ((G.mem_neighborFinset x₀ x₀).mp (mem_inter.mp h).1)
        have hNb_le10 : Nb1.card ≤ 10 := hNb1_eq ▸ hSW_eq.le
        omega
      let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
      have hR_sub : R ⊆ insert z T \ Cov := fun v hv => by
        have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
        refine mem_sdiff.mpr ⟨?_, fun hvCov => ?_⟩
        · by_cases hvz : v = z
          · rw [hvz]; exact mem_insert_self _ _
          · refine mem_insert_of_mem ?_
            by_cases hvW : v ∈ W
            · obtain ⟨u, huU, huv⟩ := hW_hit_2 U (hUsub.trans hNb1_sub) (by omega) v hvW
              exact absurd huv (hvno u (mem_insert_of_mem (mem_insert_of_mem huU)))
            · by_cases hvSW : v ∈ S_W
              · exact absurd ((G.mem_neighborFinset b₁ v).mp (show v ∈ Nb1 from hNb1_eq.symm ▸ hvSW))
                  (hvno b₁ (mem_insert_of_mem (mem_insert_self _ _)))
              · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩, fun h => (mem_union.mp h).elim hvW hvSW⟩
        · rcases mem_insert.mp hvCov with rfl | hvN
          · exact hvnotD (mem_insert_self _ _)
          · exact hvno x₀ (mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp hvN).1)
      have hz_not_T : z ∉ T := fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 rfl
      have hR_le : R.card ≤ Δ - 4 := by
        have h1 := card_le_card hR_sub
        rw [card_sdiff, inter_eq_left.mpr hCov_sub, card_insert_of_notMem hz_not_T] at h1; omega
      have habs := cds_absorption G hConn D ⟨x₀, mem_insert_self _ _⟩ hD_conn
      have h20 : 20 ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (20 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h20).trans habs
    · have hx₀_zero : ∀ u ∈ Nb1, ¬ G.Adj x₀ u := fun u hu hxu =>
        hx₀_pos (card_pos.mpr ⟨u, mem_inter.mpr ⟨hu, (G.mem_neighborFinset x₀ u).mpr hxu⟩⟩)
      have h20 := delZ_case2b_branchI G hConn z (s := 10) (Δ := Δ) (a := 1)
        hrest (by omega) W S_W hdisj hzW hzSW hW_nbr (by omega) (by omega) (by omega)
        b₁ hb₁W hb₁_notz hNb1_sub hNb1_card (by omega)
        (by rw [card_sdiff, inter_eq_left.mpr hNb1_sub]; omega) x₀ hx₀T hx₀_zero (by omega)
      norm_num at h20; exact h20

/-- **Branch I closure for `(s = 10, 6 ≤ Δ ≤ 9, a = 2)` (0 sorry)**. -/
private lemma delZ_hoa_branchI_10_a2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ : ℕ} (hΔ6 : 6 ≤ Δ) (hΔ9 : Δ ≤ 9)
    (hrest : ∀ v : V, v ≠ z → 10 ≤ G.degree v)
    (hn : Fintype.card V = 20 + Δ)
    (W S_W : Finset V) (hdisj : Disjoint W S_W) (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_lb : 13 ≤ W.card + Δ) (hSW_eq : S_W.card = 11)
    (b₁ : V) (hb₁W : b₁ ∈ W) (hb₁_notz : ¬ G.Adj b₁ z) :
    (20 : ℝ) ≤ Ls G := by
  let T := (Finset.univ.erase z) \ (W ∪ S_W)
  let Nb1 := G.neighborFinset b₁
  let M := S_W \ Nb1
  have hNb1_sub : Nb1 ⊆ S_W := fun u hu =>
    hW_nbr b₁ hb₁W (mem_erase.mpr ⟨fun h => hb₁_notz (h ▸ (G.mem_neighborFinset b₁ u).mp hu), hu⟩)
  have hNb1_card : 10 ≤ Nb1.card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest b₁ (fun h => hzW (h ▸ hb₁W))
  have hNb_le : Nb1.card ≤ S_W.card := card_le_card hNb1_sub
  have hM_card : M.card = S_W.card - Nb1.card := by
    dsimp only [M]; rw [card_sdiff, inter_eq_left.mpr hNb1_sub]
  have hM_le1 : M.card ≤ 1 := by omega
  have hz_not_WSW : z ∉ W ∪ S_W := fun h => (mem_union.mp h).elim hzW hzSW
  have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z :=
    fun x hx => mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), mem_univ x⟩
  have hWSW_le : W.card + 11 ≤ 19 + Δ := by
    have h1 := card_le_card hWSW_sub
    rw [card_union_of_disjoint hdisj, card_erase_of_mem (mem_univ z), card_univ] at h1; omega
  have hT_card_eq : T.card = 19 + Δ - (W.card + 11) := by
    dsimp only [T]; rw [card_sdiff, inter_eq_left.mpr hWSW_sub, card_erase_of_mem (mem_univ z),
      card_univ, card_union_of_disjoint hdisj]; omega
  have hT_le : T.card ≤ 2 * Δ - 5 := by omega
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := fun x hxT w hwW hxw => by
    have hxz : x ≠ z := (mem_erase.mp (mem_sdiff.mp hxT).1).1
    exact (mem_sdiff.mp hxT).2 (mem_union_right _
      (hW_nbr w hwW (mem_erase.mpr ⟨hxz, (G.mem_neighborFinset w x).mpr hxw.symm⟩)))
  have hTM_disj : Disjoint T M := Finset.disjoint_left.mpr fun x hxT hxM =>
    (mem_sdiff.mp hxT).2 (mem_union_right _ (mem_sdiff.mp hxM).1)
  have hTMz_card : (insert z (T ∪ M)).card = 20 + Δ - W.card - Nb1.card := by
    have hz_not_TM : z ∉ T ∪ M := fun h => (mem_union.mp h).elim
      (fun hT => (mem_erase.mp (mem_sdiff.mp hT).1).1 rfl) (fun hM => hzSW (mem_sdiff.mp hM).1)
    rw [card_insert_of_notMem hz_not_TM, card_union_of_disjoint hTM_disj, hT_card_eq, hM_card]; omega
  have hW_miss2 : ∀ w ∈ W, (Nb1 \ G.neighborFinset w).card ≤ 2 := fun w hwW => by
    have hwz : w ≠ z := fun h => hzW (h ▸ hwW)
    have hdw := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdw
    have her : 9 ≤ ((G.neighborFinset w).erase z).card := by
      by_cases hz : z ∈ G.neighborFinset w
      · rw [card_erase_of_mem hz]; omega
      · rw [erase_eq_of_notMem hz]; omega
    have hsub1 : (G.neighborFinset w).erase z ⊆ S_W ∩ G.neighborFinset w := fun u hu =>
      mem_inter.mpr ⟨hW_nbr w hwW hu, (mem_erase.mp hu).2⟩
    have hc1 := card_le_card hsub1
    have hsd := card_sdiff_add_card_inter S_W (G.neighborFinset w)
    have hsub2 : Nb1 \ G.neighborFinset w ⊆ S_W \ G.neighborFinset w :=
      sdiff_subset_sdiff hNb1_sub (Subset.refl _)
    have := card_le_card hsub2; omega
  have hW_hit_3 : ∀ U : Finset V, U ⊆ S_W → 3 ≤ U.card → ∀ w ∈ W, ∃ u ∈ U, G.Adj u w :=
    fun U hUsub hU3 w hwW => by
      by_contra hno; push Not at hno
      have hsub : (G.neighborFinset w).erase z ⊆ S_W \ U := fun u hu =>
        mem_sdiff.mpr ⟨hW_nbr w hwW hu, fun huU => hno u huU ((G.mem_neighborFinset w u).mp (mem_erase.mp hu).2).symm⟩
      have hle := card_le_card hsub; rw [card_sdiff, inter_eq_left.mpr hUsub] at hle
      have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
      by_cases hz : z ∈ G.neighborFinset w
      · have := card_erase_of_mem hz; omega
      · rw [erase_eq_of_notMem hz] at hle; omega
  have hClose_star : ∀ (U : Finset V) (u : ℕ), U ⊆ Nb1 → U.card = u → 3 ≤ u →
      (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card + M.card + u + 2 ≤ Δ → (20 : ℝ) ≤ Ls G := by
    intro U u hUsub hUc hu3 hbound
    let D := insert b₁ U
    have hD_card : D.card ≤ u + 1 := by dsimp only [D]; have := card_insert_le b₁ U; omega
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw)
    let RT := T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)
    let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
    have hR_sub : R ⊆ insert z (M ∪ RT) := fun v hv => by
      have hvno := (mem_filter.mp hv).2
      by_cases hvz : v = z
      · rw [hvz]; exact mem_insert_self _ _
      · refine mem_insert_of_mem ?_
        by_cases hvW : v ∈ W
        · obtain ⟨u', hu'U, hu'v⟩ := hW_hit_3 U (hUsub.trans hNb1_sub) (by omega) v hvW
          exact absurd hu'v (hvno u' (mem_insert_of_mem hu'U))
        · by_cases hvSW : v ∈ S_W
          · by_cases hvNb : v ∈ Nb1
            · exact absurd ((G.mem_neighborFinset b₁ v).mp hvNb) (hvno b₁ (mem_insert_self _ _))
            · exact mem_union_left _ (mem_sdiff.mpr ⟨hvSW, hvNb⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩,
              fun h => (mem_union.mp h).elim hvW hvSW⟩, fun w hw => hvno w (mem_insert_of_mem hw)⟩)
    have hR_card : R.card ≤ M.card + RT.card + 1 := by
      have h1 := card_le_card hR_sub; have h2 := card_insert_le z (M ∪ RT); have h3 := card_union_le M RT; omega
    have habs := cds_absorption G hConn D ⟨b₁, mem_insert_self _ _⟩ hD_conn
    have h20 : 20 ≤ Fintype.card V - D.card - R.card := by dsimp only [RT] at hR_card; omega
    exact (show (20 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h20).trans habs
  have hCov_ge : ∀ x ∈ T, 11 + (Nb1 \ G.neighborFinset x).card ≤
      (insert x (G.neighborFinset x ∩ insert z (T ∪ M))).card + Nb1.card := fun x hxT => by
    have hxz : x ≠ z := (mem_erase.mp (mem_sdiff.mp hxT).1).1
    have hsub : G.neighborFinset x ⊆ (Nb1 ∩ G.neighborFinset x) ∪ (G.neighborFinset x ∩ insert z (T ∪ M)) := fun w hw => by
      have hxw := (G.mem_neighborFinset x w).mp hw
      by_cases hwNb : w ∈ Nb1
      · exact mem_union_left _ (mem_inter.mpr ⟨hwNb, hw⟩)
      · refine mem_union_right _ (mem_inter.mpr ⟨hw, ?_⟩)
        by_cases hwz : w = z
        · rw [hwz]; exact mem_insert_self _ _
        · refine mem_insert_of_mem ?_
          by_cases hwSW : w ∈ S_W
          · exact mem_union_right _ (mem_sdiff.mpr ⟨hwSW, hwNb⟩)
          · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwz, mem_univ w⟩,
              fun h => (mem_union.mp h).elim (fun hW => hT_no_W x hxT w hW hxw) hwSW⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 : (Nb1 \ G.neighborFinset x).card = Nb1.card - (Nb1 ∩ G.neighborFinset x).card := by rw [card_sdiff, inter_comm]
    have h3 : (Nb1 ∩ G.neighborFinset x).card ≤ Nb1.card := card_le_card inter_subset_left
    have h4 : 10 ≤ (G.neighborFinset x).card := by rw [G.card_neighborFinset_eq_degree]; exact hrest x hxz
    have h5 : (insert x (G.neighborFinset x ∩ insert z (T ∪ M))).card = (G.neighborFinset x ∩ insert z (T ∪ M)).card + 1 :=
      card_insert_of_notMem fun h => G.irrefl ((G.mem_neighborFinset x x).mp (mem_inter.mp h).1)
    omega
  have hClose_D : ∀ x₀ ∈ T, ∀ u₀ ∈ Nb1, G.Adj x₀ u₀ → ∀ U : Finset V, U ⊆ Nb1 → u₀ ∈ U →
      (∀ w ∈ W, ∃ u ∈ U, G.Adj u w) →
      (∃ extra : Finset V, extra ⊆ insert z (T ∪ M) \ insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M)) ∧
        (∀ v ∈ extra, ∃ u ∈ U, G.Adj u v) ∧
        U.card + 2 + ((insert z (T ∪ M)).card - (insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))).card - extra.card) ≤ Δ) →
      (20 : ℝ) ≤ Ls G := by
    intro x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ U hUsub hu₀U hUdomW ⟨extra, hexSub, hexDom, hbound⟩
    let D := insert x₀ (insert b₁ U)
    have hD_card : D.card ≤ U.card + 2 := by
      dsimp only [D]; have h1 := card_insert_le x₀ (insert b₁ U); have h2 := card_insert_le b₁ U; omega
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_of_adj G (insert b₁ U)
        (connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw))
        x₀ u₀ (mem_insert_of_mem hu₀U) hx₀u₀.symm
    let Cov := insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))
    have hCov_sub : Cov ⊆ insert z (T ∪ M) := insert_subset (mem_insert_of_mem (mem_union_left _ hx₀T)) inter_subset_right
    let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
    have hR_sub : R ⊆ (insert z (T ∪ M) \ Cov) \ extra := fun v hv => by
      have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨?_, fun hvCov => ?_⟩, fun hvEx => ?_⟩
      · by_cases hvz : v = z
        · rw [hvz]; exact mem_insert_self _ _
        · refine mem_insert_of_mem ?_
          by_cases hvW : v ∈ W
          · obtain ⟨u, huU, huv⟩ := hUdomW v hvW
            exact absurd huv (hvno u (mem_insert_of_mem (mem_insert_of_mem huU)))
          · by_cases hvSW : v ∈ S_W
            · by_cases hvNb : v ∈ Nb1
              · exact absurd ((G.mem_neighborFinset b₁ v).mp hvNb) (hvno b₁ (mem_insert_of_mem (mem_insert_self _ _)))
              · exact mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hvNb⟩)
            · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩, fun h => (mem_union.mp h).elim hvW hvSW⟩)
      · rcases mem_insert.mp hvCov with rfl | hvN
        · exact hvnotD (mem_insert_self _ _)
        · exact hvno x₀ (mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp hvN).1)
      · obtain ⟨u, huU, huv⟩ := hexDom v hvEx; exact hvno u (mem_insert_of_mem (mem_insert_of_mem huU)) huv
    have hR_le : R.card ≤ (insert z (T ∪ M)).card - Cov.card - extra.card := by
      have h1 := card_le_card hR_sub
      rw [card_sdiff, inter_eq_left.mpr hexSub, card_sdiff, inter_eq_left.mpr hCov_sub] at h1; exact h1
    have habs := cds_absorption G hConn D ⟨x₀, mem_insert_self _ _⟩ hD_conn
    have h20 : 20 ≤ Fintype.card V - D.card - R.card := by dsimp only [Cov] at hR_le; omega
    exact (show (20 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h20).trans habs
  -- Helper: when `u₀ ∈ Nb1`, `BadB = {u ∈ Nb1.erase u₀ | ∃ w ∈ B, ¬ Adj u w}` has `|BadB| ≤ W.card - 1`.
  have hBadB_le : ∀ u₀ ∈ Nb1,
      ((Nb1.erase u₀).filter (fun u => ∃ w ∈ W.filter (fun w => ¬ G.Adj u₀ w), ¬ G.Adj u w)).card ≤ W.card - 1 := by
    intro u₀ hu₀
    let B := W.filter (fun w => ¬ G.Adj u₀ w)
    have hB_le : B.card ≤ W.card - 1 := by
      have hb1_not : b₁ ∉ B := fun h => (mem_filter.mp h).2 ((G.mem_neighborFinset b₁ u₀).mp hu₀).symm
      have hsub : B ⊆ W.erase b₁ := fun w hw => mem_erase.mpr ⟨fun h => hb1_not (h ▸ hw), (mem_filter.mp hw).1⟩
      have := card_le_card hsub; rw [card_erase_of_mem hb₁W] at this; exact this
    have hsub : (Nb1.erase u₀).filter (fun u => ∃ w ∈ B, ¬ G.Adj u w) ⊆
        B.biUnion (fun w => (Nb1.erase u₀) \ G.neighborFinset w) := fun u hu => by
      obtain ⟨hu_er, w, hwB, huw⟩ := mem_filter.mp hu
      exact mem_biUnion.mpr ⟨w, hwB, mem_sdiff.mpr ⟨hu_er, fun h => huw ((G.mem_neighborFinset w u).mp h).symm⟩⟩
    have h1 := (card_le_card hsub).trans card_biUnion_le
    have h2 : ∑ w ∈ B, ((Nb1.erase u₀) \ G.neighborFinset w).card ≤ B.card := by
      calc ∑ w ∈ B, ((Nb1.erase u₀) \ G.neighborFinset w).card
          ≤ ∑ _w ∈ B, 1 := sum_le_sum fun w hwB => by
            have hwW := (mem_filter.mp hwB).1; have hwn := (mem_filter.mp hwB).2
            have hu0_in : u₀ ∈ Nb1 \ G.neighborFinset w :=
              mem_sdiff.mpr ⟨hu₀, fun h => hwn ((G.mem_neighborFinset w u₀).mp h).symm⟩
            have hss : (Nb1.erase u₀) \ G.neighborFinset w ⊆ (Nb1 \ G.neighborFinset w).erase u₀ := fun y hy =>
              mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hy).1).1,
                mem_sdiff.mpr ⟨(mem_erase.mp (mem_sdiff.mp hy).1).2, (mem_sdiff.mp hy).2⟩⟩
            have hle := card_le_card hss; rw [card_erase_of_mem hu0_in] at hle
            have := hW_miss2 w hwW; omega
        _ = B.card := by simp
    change ((Nb1.erase u₀).filter (fun u => ∃ w ∈ B, ¬ G.Adj u w)).card ≤ W.card - 1; omega
  -- Split `Δ ≤ 8` vs `Δ = 9`
  by_cases hΔ8 : Δ ≤ 8
  · by_cases hall : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ Δ - 1
    · have hcase : Δ = 6 ∨ Δ = 7 ∨ Δ = 8 := by omega
      rcases hcase with rfl | rfl | rfl
      · have h10 : Nat.choose 10 3 ≤ Nat.choose Nb1.card 3 := Nat.choose_le_choose 3 hNb1_card
        have hineq : T.card * Nat.choose 5 3 < 1 * Nat.choose Nb1.card 3 :=
          (Nat.mul_le_mul_right _ hT_le).trans_lt
            ((show 7 * Nat.choose 5 3 < 1 * Nat.choose 10 3 by decide).trans_le (Nat.mul_le_mul_left 1 h10))
        obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nb1 T hall hineq
        exact hClose_star U 3 hUsub hUc le_rfl (by omega)
      · have h10 : Nat.choose 10 3 ≤ Nat.choose Nb1.card 3 := Nat.choose_le_choose 3 hNb1_card
        have hineq : T.card * Nat.choose 6 3 < 2 * Nat.choose Nb1.card 3 :=
          (Nat.mul_le_mul_right _ hT_le).trans_lt
            ((show 9 * Nat.choose 6 3 < 2 * Nat.choose 10 3 by decide).trans_le (Nat.mul_le_mul_left 2 h10))
        obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nb1 T hall hineq
        exact hClose_star U 3 hUsub hUc le_rfl (by omega)
      · have h10 : Nat.choose 10 4 ≤ Nat.choose Nb1.card 4 := Nat.choose_le_choose 4 hNb1_card
        have hineq : T.card * Nat.choose 7 4 < 2 * Nat.choose Nb1.card 4 :=
          (Nat.mul_le_mul_right _ hT_le).trans_lt
            ((show 11 * Nat.choose 7 4 < 2 * Nat.choose 10 4 by decide).trans_le (Nat.mul_le_mul_left 2 h10))
        obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nb1 T hall hineq
        exact hClose_star U 4 hUsub hUc (by omega) (by omega)
    · push Not at hall
      obtain ⟨x₀, hx₀T, hx₀_m⟩ := hall
      by_cases hx₀_pos : 0 < (Nb1 ∩ G.neighborFinset x₀).card
      · obtain ⟨u₀, hu₀⟩ := card_pos.mp hx₀_pos
        have hu₀Nb1 : u₀ ∈ Nb1 := (mem_inter.mp hu₀).1
        have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (mem_inter.mp hu₀).2
        have hCov := hCov_ge x₀ hx₀T
        by_cases hRem5 : (insert z (T ∪ M)).card - (insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))).card ≤ Δ - 5
        · obtain ⟨U0, hU0sub, hU0c⟩ := exists_subset_card_eq
            (show 2 ≤ (Nb1.erase u₀).card by rw [card_erase_of_mem hu₀Nb1]; omega)
          have hu₀_not : u₀ ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
          refine hClose_D x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ (insert u₀ U0)
            (insert_subset hu₀Nb1 (hU0sub.trans (erase_subset _ _))) (mem_insert_self _ _)
            (fun w hwW => hW_hit_3 _ ((insert_subset hu₀Nb1 (hU0sub.trans (erase_subset _ _))).trans hNb1_sub)
              (by rw [card_insert_of_notMem hu₀_not, hU0c]) w hwW)
            ⟨∅, empty_subset _, fun _ h => absurd h (notMem_empty _), ?_⟩
          rw [card_insert_of_notMem hu₀_not, hU0c, card_empty, Nat.sub_zero]; omega
        · -- Then `W.card ≤ 13 - Δ ≤ 7`, so `|BadB| ≤ 6 < 9 ≤ |(Nb1.erase u₀)|`, giving `u₁` dominating `W` (`|D| ≤ 4`)!
          have hW_small : W.card ≤ 7 := by omega
          let BadB := (Nb1.erase u₀).filter (fun u => ∃ w ∈ W.filter (fun w => ¬ G.Adj u₀ w), ¬ G.Adj u w)
          have hBad_le : BadB.card ≤ 6 := (hBadB_le u₀ hu₀Nb1).trans (by omega)
          have hBad_sub : BadB ⊆ Nb1.erase u₀ := filter_subset _ _
          obtain ⟨u₁, hu₁⟩ := card_pos.mp (show 0 < ((Nb1.erase u₀) \ BadB).card by
            rw [card_sdiff, inter_eq_left.mpr hBad_sub, card_erase_of_mem hu₀Nb1]; omega)
          have hu₁er := (mem_sdiff.mp hu₁).1; have hu₁not := (mem_sdiff.mp hu₁).2
          have hu₁ne : u₁ ≠ u₀ := (mem_erase.mp hu₁er).1
          refine hClose_D x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ {u₀, u₁}
            (insert_subset hu₀Nb1 (singleton_subset_iff.mpr (mem_erase.mp hu₁er).2)) (mem_insert_self _ _)
            (fun w hwW => by
              by_cases hwu : G.Adj u₀ w
              · exact ⟨u₀, mem_insert_self _ _, hwu⟩
              · by_contra hno; push Not at hno
                exact hu₁not (mem_filter.mpr ⟨hu₁er, w, mem_filter.mpr ⟨hwW, hwu⟩,
                  hno u₁ (mem_insert_of_mem (mem_singleton_self _))⟩))
            ⟨∅, empty_subset _, fun _ h => absurd h (notMem_empty _), ?_⟩
          rw [card_pair hu₁ne.symm, card_empty, Nat.sub_zero]; omega
      · have hx₀_zero : ∀ u ∈ Nb1, ¬ G.Adj x₀ u := fun u hu hxu =>
          hx₀_pos (card_pos.mpr ⟨u, mem_inter.mpr ⟨hu, (G.mem_neighborFinset x₀ u).mpr hxu⟩⟩)
        have h20 := delZ_case2b_branchI G hConn z (s := 10) (Δ := Δ) (a := 2)
          hrest (by omega) W S_W hdisj hzW hzSW hW_nbr (by omega) (by omega) (by omega)
          b₁ hb₁W hb₁_notz hNb1_sub hNb1_card (by omega) (by change M.card ≤ 1; omega) x₀ hx₀T hx₀_zero (by omega)
        norm_num at h20; exact h20
  · -- `Δ = 9, a = 2`
    have hΔeq9 : Δ = 9 := by omega
    subst hΔeq9
    by_cases hall7 : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ 7
    · have h10 : Nat.choose 10 4 ≤ Nat.choose Nb1.card 4 := Nat.choose_le_choose 4 hNb1_card
      have hineq : T.card * Nat.choose 7 4 < 3 * Nat.choose Nb1.card 4 :=
        (Nat.mul_le_mul_right _ hT_le).trans_lt
          ((show 13 * Nat.choose 7 4 < 3 * Nat.choose 10 4 by decide).trans_le (Nat.mul_le_mul_left 3 h10))
      obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nb1 T hall7 hineq
      exact hClose_star U 4 hUsub hUc (by omega) (by omega)
    · push Not at hall7
      by_cases hge9 : ∃ x₀ ∈ T, 9 ≤ (Nb1 \ G.neighborFinset x₀).card
      · obtain ⟨x₀, hx₀T, hx₀_m⟩ := hge9
        by_cases hx₀_pos : 0 < (Nb1 ∩ G.neighborFinset x₀).card
        · obtain ⟨u₀, hu₀⟩ := card_pos.mp hx₀_pos
          have hu₀Nb1 : u₀ ∈ Nb1 := (mem_inter.mp hu₀).1
          have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (mem_inter.mp hu₀).2
          have hCov := hCov_ge x₀ hx₀T
          by_cases hRem4 : (insert z (T ∪ M)).card - (insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))).card ≤ 4
          · obtain ⟨U0, hU0sub, hU0c⟩ := exists_subset_card_eq
              (show 2 ≤ (Nb1.erase u₀).card by rw [card_erase_of_mem hu₀Nb1]; omega)
            have hu₀_not : u₀ ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
            refine hClose_D x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ (insert u₀ U0)
              (insert_subset hu₀Nb1 (hU0sub.trans (erase_subset _ _))) (mem_insert_self _ _)
              (fun w hwW => hW_hit_3 _ ((insert_subset hu₀Nb1 (hU0sub.trans (erase_subset _ _))).trans hNb1_sub)
                (by rw [card_insert_of_notMem hu₀_not, hU0c]) w hwW)
              ⟨∅, empty_subset _, fun _ h => absurd h (notMem_empty _), ?_⟩
            rw [card_insert_of_notMem hu₀_not, hU0c, card_empty, Nat.sub_zero]; omega
          · -- `W.card = 4`, `|Rem| = 5`, `|BadB| ≤ 3 < 9` ⇒ `|D| ≤ 4, |R| ≤ 5`
            have hW4 : W.card = 4 := by omega
            let BadB := (Nb1.erase u₀).filter (fun u => ∃ w ∈ W.filter (fun w => ¬ G.Adj u₀ w), ¬ G.Adj u w)
            have hBad_le : BadB.card ≤ 3 := (hBadB_le u₀ hu₀Nb1).trans (by omega)
            have hBad_sub : BadB ⊆ Nb1.erase u₀ := filter_subset _ _
            obtain ⟨u₁, hu₁⟩ := card_pos.mp (show 0 < ((Nb1.erase u₀) \ BadB).card by
              rw [card_sdiff, inter_eq_left.mpr hBad_sub, card_erase_of_mem hu₀Nb1]; omega)
            have hu₁er := (mem_sdiff.mp hu₁).1; have hu₁not := (mem_sdiff.mp hu₁).2
            have hu₁ne : u₁ ≠ u₀ := (mem_erase.mp hu₁er).1
            refine hClose_D x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ {u₀, u₁}
              (insert_subset hu₀Nb1 (singleton_subset_iff.mpr (mem_erase.mp hu₁er).2)) (mem_insert_self _ _)
              (fun w hwW => by
                by_cases hwu : G.Adj u₀ w
                · exact ⟨u₀, mem_insert_self _ _, hwu⟩
                · by_contra hno; push Not at hno
                  exact hu₁not (mem_filter.mpr ⟨hu₁er, w, mem_filter.mpr ⟨hwW, hwu⟩,
                    hno u₁ (mem_insert_of_mem (mem_singleton_self _))⟩))
              ⟨∅, empty_subset _, fun _ h => absurd h (notMem_empty _), ?_⟩
            rw [card_pair hu₁ne.symm, card_empty, Nat.sub_zero]; omega
        · -- `Nb1 ∩ N(x₀) = ∅`: use `delZ_case2b_branchI_s10_sp`!
          have hx₀_zero : ∀ u ∈ Nb1, ¬ G.Adj x₀ u := fun u hu hxu =>
            hx₀_pos (card_pos.mpr ⟨u, mem_inter.mpr ⟨hu, (G.mem_neighborFinset x₀ u).mpr hxu⟩⟩)
          refine delZ_case2b_branchI_s10_sp G hConn z hrest hn W S_W hdisj hzW hzSW hW_nbr
            b₁ hb₁W hb₁_notz hNb1_sub hNb1_card x₀ hx₀T hx₀_zero fun _ u0 hu0 => ?_
          have hNb1_c : 10 ≤ (G.neighborFinset b₁).card := hNb1_card
          rcases mem_union.mp hu0 with hu0Nb | hu0W
          · by_cases hW5 : 5 ≤ W.card
            · obtain ⟨U0, hU0sub, hU0c⟩ := exists_subset_card_eq
                (show 2 ≤ (Nb1.erase u0).card by rw [card_erase_of_mem hu0Nb]; omega)
              have hu0_not : u0 ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
              let U := insert u0 U0
              have hUsub : U ⊆ Nb1 := insert_subset hu0Nb (hU0sub.trans (erase_subset _ _))
              refine ⟨insert b₁ U,
                connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw),
                mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _),
                by have := card_insert_le b₁ U
                   have hUc : U.card = 3 := by dsimp only [U]; rw [card_insert_of_notMem hu0_not, hU0c]
                   omega,
                fun w hwW => by
                  obtain ⟨u, huU, huv⟩ := hW_hit_3 U (hUsub.trans hNb1_sub)
                    (by dsimp only [U]; rw [card_insert_of_notMem hu0_not, hU0c]) w hwW
                  exact Or.inr ⟨u, mem_insert_of_mem huU, huv⟩⟩
            · have hW4 : W.card = 4 := by omega
              let BadB := (Nb1.erase u0).filter (fun u => ∃ w ∈ W.filter (fun w => ¬ G.Adj u0 w), ¬ G.Adj u w)
              have hBad_le : BadB.card ≤ 3 := (hBadB_le u0 hu0Nb).trans (by omega)
              have hBad_sub : BadB ⊆ Nb1.erase u0 := filter_subset _ _
              obtain ⟨u₁, hu₁⟩ := card_pos.mp (show 0 < ((Nb1.erase u0) \ BadB).card by
                rw [card_sdiff, inter_eq_left.mpr hBad_sub, card_erase_of_mem hu0Nb]; omega)
              have hu₁er := (mem_sdiff.mp hu₁).1; have hu₁not := (mem_sdiff.mp hu₁).2
              let U : Finset V := {u0, u₁}
              have hUsub : U ⊆ Nb1 := insert_subset hu0Nb (singleton_subset_iff.mpr (mem_erase.mp hu₁er).2)
              refine ⟨insert b₁ U,
                connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw),
                mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _),
                by have h1 := card_insert_le b₁ U
                   have hU2 : U.card ≤ 2 := by dsimp only [U]; exact (card_insert_le _ _).trans (by simp)
                   omega,
                fun w hwW => by
                  by_cases hwu : G.Adj u0 w
                  · exact Or.inr ⟨u0, mem_insert_of_mem (mem_insert_self _ _), hwu⟩
                  · by_contra hno; push Not at hno
                    exact hu₁not (mem_filter.mpr ⟨hu₁er, w, mem_filter.mpr ⟨hwW, hwu⟩,
                      fun hadj => hno.2 u₁ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) hadj⟩)⟩
          · by_cases hub : u0 = b₁
            · rcases hub.symm with rfl
              by_cases hW5 : 5 ≤ W.card
              · obtain ⟨U, hUsub, hUc⟩ := exists_subset_card_eq (show 3 ≤ Nb1.card by omega)
                refine ⟨insert b₁ U,
                  connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw),
                  mem_insert_self _ _, mem_insert_self _ _,
                  by have := card_insert_le b₁ U; omega,
                  fun w hwW => by
                    obtain ⟨u, huU, huv⟩ := hW_hit_3 U (hUsub.trans hNb1_sub) (by omega) w hwW
                    exact Or.inr ⟨u, mem_insert_of_mem huU, huv⟩⟩
              · have hW4 : W.card = 4 := by omega
                have hBad_le : (Nb1.filter (fun u => ∃ w ∈ W.erase b₁, ¬ G.Adj u w)).card ≤ 6 := by
                  have hsub : Nb1.filter (fun u => ∃ w ∈ W.erase b₁, ¬ G.Adj u w) ⊆
                      (W.erase b₁).biUnion (fun w => Nb1 \ G.neighborFinset w) := fun u hu => by
                    obtain ⟨huN, w, hw, huw⟩ := mem_filter.mp hu
                    exact mem_biUnion.mpr ⟨w, hw, mem_sdiff.mpr ⟨huN, fun h => huw ((G.mem_neighborFinset w u).mp h).symm⟩⟩
                  calc (Nb1.filter (fun u => ∃ w ∈ W.erase b₁, ¬ G.Adj u w)).card
                      ≤ ∑ w ∈ W.erase b₁, (Nb1 \ G.neighborFinset w).card := (card_le_card hsub).trans card_biUnion_le
                    _ ≤ ∑ _w ∈ W.erase b₁, 2 := sum_le_sum fun w hw => hW_miss2 w (mem_erase.mp hw).2
                    _ = 6 := by rw [sum_const, card_erase_of_mem hb₁W, smul_eq_mul]; omega
                obtain ⟨u₁, hu₁⟩ := card_pos.mp (show 0 < (Nb1 \ Nb1.filter (fun u => ∃ w ∈ W.erase b₁, ¬ G.Adj u w)).card by
                  rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _)]; omega)
                have hu₁N := (mem_sdiff.mp hu₁).1; have hu₁not := (mem_sdiff.mp hu₁).2
                refine ⟨{b₁, u₁},
                  connected_insert_star G b₁ {u₁} fun w hw => by rw [mem_singleton.mp hw]; exact (G.mem_neighborFinset b₁ u₁).mp hu₁N,
                  mem_insert_self _ _, mem_insert_self _ _,
                  by have := card_insert_le b₁ ({u₁} : Finset V); simp at this; omega,
                  fun w hwW => by
                    by_cases hwb : w = b₁
                    · exact Or.inl (hwb ▸ mem_insert_self _ _)
                    · by_contra hno; push Not at hno
                      exact hu₁not (mem_filter.mpr ⟨hu₁N, w, mem_erase.mpr ⟨hwb, hwW⟩,
                        fun hadj => hno.2 u₁ (mem_insert_of_mem (mem_singleton_self _)) hadj⟩)⟩
            · let Nu0 := Nb1 ∩ G.neighborFinset u0
              have hNu0_ge8 : 8 ≤ Nu0.card := by
                have hsd := card_sdiff_add_card_inter Nb1 (G.neighborFinset u0)
                have := hW_miss2 u0 hu0W; dsimp only [Nu0]; omega
              by_cases hW6 : 6 ≤ W.card
              · obtain ⟨u₁, hu₁⟩ := card_pos.mp (by omega : 0 < Nu0.card)
                have hu₁N := (mem_inter.mp hu₁).1
                have hu₀u₁ : G.Adj u0 u₁ := (G.mem_neighborFinset u0 u₁).mp (mem_inter.mp hu₁).2
                obtain ⟨U0, hU0sub, hU0c⟩ := exists_subset_card_eq
                  (show 2 ≤ (Nb1.erase u₁).card by rw [card_erase_of_mem hu₁N]; omega)
                have hu₁_not : u₁ ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
                let U := insert u₁ U0
                have hUsub : U ⊆ Nb1 := insert_subset hu₁N (hU0sub.trans (erase_subset _ _))
                refine ⟨insert u0 (insert b₁ U),
                  connected_insert_of_adj G (insert b₁ U)
                    (connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw))
                    u0 u₁ (mem_insert_of_mem (mem_insert_self _ _)) hu₀u₁.symm,
                  mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _,
                  by have h1 := card_insert_le u0 (insert b₁ U); have h2 := card_insert_le b₁ U
                     have hUc : U.card = 3 := by dsimp only [U]; rw [card_insert_of_notMem hu₁_not, hU0c]
                     omega,
                  fun w hwW => by
                    obtain ⟨u, huU, huv⟩ := hW_hit_3 U (hUsub.trans hNb1_sub)
                      (by dsimp only [U]; rw [card_insert_of_notMem hu₁_not, hU0c]) w hwW
                    exact Or.inr ⟨u, mem_insert_of_mem (mem_insert_of_mem huU), huv⟩⟩
              · -- `W.card ≤ 5`: `W' = (W.erase u0).erase b₁` has `|W'| ≤ 3`, each misses `≤ 2` of `Nu0` (`≥ 8`), `6 < 8`!
                let W' := (W.erase u0).erase b₁
                have hW'_le3 : W'.card ≤ 3 := by
                  have hbu : b₁ ∈ W.erase u0 := mem_erase.mpr ⟨Ne.symm hub, hb₁W⟩
                  dsimp only [W']; rw [card_erase_of_mem hbu, card_erase_of_mem hu0W]; omega
                have hBad_le : (Nu0.filter (fun u => ∃ w ∈ W', ¬ G.Adj u w)).card ≤ 6 := by
                  have hsub : Nu0.filter (fun u => ∃ w ∈ W', ¬ G.Adj u w) ⊆
                      W'.biUnion (fun w => Nu0 \ G.neighborFinset w) := fun u hu => by
                    obtain ⟨huN, w, hw, huw⟩ := mem_filter.mp hu
                    exact mem_biUnion.mpr ⟨w, hw, mem_sdiff.mpr ⟨huN, fun h => huw ((G.mem_neighborFinset w u).mp h).symm⟩⟩
                  calc (Nu0.filter (fun u => ∃ w ∈ W', ¬ G.Adj u w)).card
                      ≤ ∑ w ∈ W', (Nu0 \ G.neighborFinset w).card := (card_le_card hsub).trans card_biUnion_le
                    _ ≤ ∑ _w ∈ W', 2 := sum_le_sum fun w hw =>
                        (card_le_card (sdiff_subset_sdiff inter_subset_left (Subset.refl _))).trans
                          (hW_miss2 w (mem_of_mem_erase (mem_of_mem_erase hw)))
                    _ = W'.card * 2 := by simp
                    _ ≤ 6 := by omega
                obtain ⟨u₁, hu₁⟩ := card_pos.mp (show 0 < (Nu0 \ Nu0.filter (fun u => ∃ w ∈ W', ¬ G.Adj u w)).card by
                  rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _)]; omega)
                have hu₁Nu := (mem_sdiff.mp hu₁).1; have hu₁not := (mem_sdiff.mp hu₁).2
                have hu₁N := (mem_inter.mp hu₁Nu).1
                have hu₀u₁ : G.Adj u0 u₁ := (G.mem_neighborFinset u0 u₁).mp (mem_inter.mp hu₁Nu).2
                refine ⟨{u0, b₁, u₁},
                  connected_insert_of_adj G {b₁, u₁}
                    (connected_insert_star G b₁ {u₁} fun w hw => by rw [mem_singleton.mp hw]; exact (G.mem_neighborFinset b₁ u₁).mp hu₁N)
                    u0 u₁ (mem_insert_of_mem (mem_singleton_self _)) hu₀u₁.symm,
                  mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _,
                  by have h1 := card_insert_le u0 ({b₁, u₁} : Finset V); have h2 := card_insert_le b₁ ({u₁} : Finset V); simp at h2; omega,
                  fun w hwW => by
                    by_cases hwu0 : w = u0
                    · exact Or.inl (hwu0 ▸ mem_insert_self _ _)
                    · by_cases hwb1 : w = b₁
                      · exact Or.inl (mem_insert_of_mem (hwb1 ▸ mem_insert_self _ _))
                      · by_contra hno; push Not at hno
                        exact hu₁not (mem_filter.mpr ⟨hu₁Nu, w, mem_erase.mpr ⟨hwb1, mem_erase.mpr ⟨hwu0, hwW⟩⟩,
                          fun hadj => hno.2 u₁ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) hadj⟩)⟩
      · -- `∀ x ∈ T, miss ≤ 8` AND `∃ x₀ ∈ T, miss = 8`!
        push Not at hge9
        obtain ⟨x₀, hx₀T, hx₀_m⟩ := hall7
        have hx₀_pos : 0 < (Nb1 ∩ G.neighborFinset x₀).card := by
          have h1 : (Nb1 \ G.neighborFinset x₀).card = Nb1.card - (Nb1 ∩ G.neighborFinset x₀).card := by rw [card_sdiff, inter_comm]
          have h2 := hge9 x₀ hx₀T; omega
        obtain ⟨u₀, hu₀⟩ := card_pos.mp hx₀_pos
        have hu₀Nb1 : u₀ ∈ Nb1 := (mem_inter.mp hu₀).1
        have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (mem_inter.mp hu₀).2
        have hCov := hCov_ge x₀ hx₀T
        let Cov := insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))
        have hCov_sub : Cov ⊆ insert z (T ∪ M) := insert_subset (mem_insert_of_mem (mem_union_left _ hx₀T)) inter_subset_right
        have hCov' : 11 + (Nb1 \ G.neighborFinset x₀).card ≤ Cov.card + Nb1.card := hCov
        by_cases hRem4 : (insert z (T ∪ M)).card - Cov.card ≤ 4
        · obtain ⟨U0, hU0sub, hU0c⟩ := exists_subset_card_eq
            (show 2 ≤ (Nb1.erase u₀).card by rw [card_erase_of_mem hu₀Nb1]; omega)
          have hu₀_not : u₀ ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
          refine hClose_D x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ (insert u₀ U0)
            (insert_subset hu₀Nb1 (hU0sub.trans (erase_subset _ _))) (mem_insert_self _ _)
            (fun w hwW => hW_hit_3 _ ((insert_subset hu₀Nb1 (hU0sub.trans (erase_subset _ _))).trans hNb1_sub)
              (by rw [card_insert_of_notMem hu₀_not, hU0c]) w hwW)
            ⟨∅, empty_subset _, fun _ h => absurd h (notMem_empty _), ?_⟩
          rw [card_insert_of_notMem hu₀_not, hU0c, card_empty, Nat.sub_zero]; dsimp only [Cov] at hRem4; omega
        · by_cases hRem5 : (insert z (T ∪ M)).card - Cov.card = 5
          · -- `W.card ≤ 5`, `|BadB| ≤ 4 < 9` ⇒ `|D| ≤ 4, |R| ≤ 5`!
            have hW_le5 : W.card ≤ 5 := by omega
            let BadB := (Nb1.erase u₀).filter (fun u => ∃ w ∈ W.filter (fun w => ¬ G.Adj u₀ w), ¬ G.Adj u w)
            have hBad_le : BadB.card ≤ 4 := (hBadB_le u₀ hu₀Nb1).trans (by omega)
            have hBad_sub : BadB ⊆ Nb1.erase u₀ := filter_subset _ _
            obtain ⟨u₁, hu₁⟩ := card_pos.mp (show 0 < ((Nb1.erase u₀) \ BadB).card by
              rw [card_sdiff, inter_eq_left.mpr hBad_sub, card_erase_of_mem hu₀Nb1]; omega)
            have hu₁er := (mem_sdiff.mp hu₁).1; have hu₁not := (mem_sdiff.mp hu₁).2
            have hu₁ne : u₁ ≠ u₀ := (mem_erase.mp hu₁er).1
            refine hClose_D x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ {u₀, u₁}
              (insert_subset hu₀Nb1 (singleton_subset_iff.mpr (mem_erase.mp hu₁er).2)) (mem_insert_self _ _)
              (fun w hwW => by
                by_cases hwu : G.Adj u₀ w
                · exact ⟨u₀, mem_insert_self _ _, hwu⟩
                · by_contra hno; push Not at hno
                  exact hu₁not (mem_filter.mpr ⟨hu₁er, w, mem_filter.mpr ⟨hwW, hwu⟩,
                    hno u₁ (mem_insert_of_mem (mem_singleton_self _))⟩))
              ⟨∅, empty_subset _, fun _ h => absurd h (notMem_empty _), ?_⟩
            rw [card_pair hu₁ne.symm, card_empty, Nat.sub_zero]; dsimp only [Cov] at hRem5; omega
          · -- `|Rem| = 6`, `W.card = 4`, `|BadB| ≤ 3`, `|Rem ∩ T| ≥ 4`!
            have hRem6 : (insert z (T ∪ M)).card - Cov.card = 6 := by omega
            have hW4 : W.card = 4 := by omega
            let BadB := (Nb1.erase u₀).filter (fun u => ∃ w ∈ W.filter (fun w => ¬ G.Adj u₀ w), ¬ G.Adj u w)
            let GoodB := (Nb1.erase u₀) \ BadB
            have hBad_le : BadB.card ≤ 3 := (hBadB_le u₀ hu₀Nb1).trans (by omega)
            have hBad_sub : BadB ⊆ Nb1.erase u₀ := filter_subset _ _
            have hGood_pos : 0 < GoodB.card := by
              dsimp only [GoodB]; rw [card_sdiff, inter_eq_left.mpr hBad_sub, card_erase_of_mem hu₀Nb1]; omega
            let RemT := (insert z (T ∪ M) \ Cov).filter (fun y => y ∈ T)
            have hRemT_ge4 : 4 ≤ RemT.card := by
              have hsub : (insert z (T ∪ M) \ Cov) \ RemT ⊆ insert z M := fun v hv => by
                have hv1 := (mem_sdiff.mp (mem_sdiff.mp hv).1).1
                have hvnotT : v ∉ T := fun hT => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, hT⟩)
                rcases mem_insert.mp hv1 with rfl | hvTM
                · exact mem_insert_self _ _
                · rcases mem_union.mp hvTM with hT | hM
                  · exact absurd hT hvnotT
                  · exact mem_insert_of_mem hM
              have h1 := card_le_card hsub; have h2 := card_insert_le z M
              have hRT_sub : RemT ⊆ insert z (T ∪ M) \ Cov := filter_subset _ _
              rw [card_sdiff, inter_eq_left.mpr hRT_sub, card_sdiff, inter_eq_left.mpr hCov_sub] at h1; omega
            have hGood_dom : ∀ u₁ ∈ GoodB, ∀ w ∈ W, ∃ u ∈ ({u₀, u₁} : Finset V), G.Adj u w := fun u₁ hu₁ w hwW => by
              by_cases hwu : G.Adj u₀ w
              · exact ⟨u₀, mem_insert_self _ _, hwu⟩
              · by_contra hno; push Not at hno
                exact (mem_sdiff.mp hu₁).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu₁).1, w, mem_filter.mpr ⟨hwW, hwu⟩,
                  hno u₁ (mem_insert_of_mem (mem_singleton_self _))⟩)
            by_cases hu0_hit : ∃ y ∈ RemT, G.Adj u₀ y
            · obtain ⟨y, hyRT, hu0y⟩ := hu0_hit
              obtain ⟨u₁, hu₁G⟩ := card_pos.mp hGood_pos
              have hu₁er := (mem_sdiff.mp hu₁G).1; have hu₁ne : u₁ ≠ u₀ := (mem_erase.mp hu₁er).1
              refine hClose_D x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ {u₀, u₁}
                (insert_subset hu₀Nb1 (singleton_subset_iff.mpr (mem_erase.mp hu₁er).2)) (mem_insert_self _ _)
                (hGood_dom u₁ hu₁G) ⟨{y}, singleton_subset_iff.mpr (mem_filter.mp hyRT).1,
                  fun v hv => by rw [mem_singleton.mp hv]; exact ⟨u₀, mem_insert_self _ _, hu0y⟩, ?_⟩
              rw [card_pair hu₁ne.symm, card_singleton]; omega
            · push Not at hu0_hit
              by_cases hGood_hit : ∃ u₁ ∈ GoodB, ∃ y ∈ RemT, G.Adj u₁ y
              · obtain ⟨u₁, hu₁G, y, hyRT, hu1y⟩ := hGood_hit
                have hu₁er := (mem_sdiff.mp hu₁G).1; have hu₁ne : u₁ ≠ u₀ := (mem_erase.mp hu₁er).1
                refine hClose_D x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ {u₀, u₁}
                  (insert_subset hu₀Nb1 (singleton_subset_iff.mpr (mem_erase.mp hu₁er).2)) (mem_insert_self _ _)
                  (hGood_dom u₁ hu₁G) ⟨{y}, singleton_subset_iff.mpr (mem_filter.mp hyRT).1,
                    fun v hv => by rw [mem_singleton.mp hv]; exact ⟨u₁, mem_insert_of_mem (mem_singleton_self _), hu1y⟩, ?_⟩
                rw [card_pair hu₁ne.symm, card_singleton]; omega
              · push Not at hGood_hit
                -- Every `y ∈ RemT` has `≥ 2` neighbors in `BadB`!
                have hBad_deg : ∀ y ∈ RemT, 2 ≤ (BadB ∩ G.neighborFinset y).card := fun y hyRT => by
                  have hyT := (mem_filter.mp hyRT).2
                  have hsub : Nb1 ∩ G.neighborFinset y ⊆ BadB ∩ G.neighborFinset y := fun u hu => by
                    have huN := (mem_inter.mp hu).1; have hyu := (mem_inter.mp hu).2
                    have hune : u ≠ u₀ := fun h => hu0_hit y hyRT (h ▸ ((G.mem_neighborFinset y u).mp hyu).symm)
                    have huer : u ∈ Nb1.erase u₀ := mem_erase.mpr ⟨hune, huN⟩
                    have huB : u ∈ BadB := by
                      by_contra hnot
                      exact hGood_hit u (mem_sdiff.mpr ⟨huer, hnot⟩) y hyRT ((G.mem_neighborFinset y u).mp hyu).symm
                    exact mem_inter.mpr ⟨huB, hyu⟩
                  have h1 := card_le_card hsub
                  have hsd := card_sdiff_add_card_inter Nb1 (G.neighborFinset y)
                  have hle8 := hge9 y hyT; omega
                obtain ⟨u₁, hu₁B, hhit2⟩ := exists_greedy_hit_gt G BadB RemT (d := 2) (t := 1) hBad_deg (by omega)
                obtain ⟨u₂, hu₂G⟩ := card_pos.mp hGood_pos
                have hu₁er : u₁ ∈ Nb1.erase u₀ := (mem_filter.mp hu₁B).1
                have hu₂er : u₂ ∈ Nb1.erase u₀ := (mem_sdiff.mp hu₂G).1
                let U : Finset V := {u₀, u₁, u₂}
                have hUsub : U ⊆ Nb1 := insert_subset hu₀Nb1
                  (insert_subset (mem_erase.mp hu₁er).2 (singleton_subset_iff.mpr (mem_erase.mp hu₂er).2))
                have hU_le3 : U.card ≤ 3 := by
                  dsimp only [U]; have h1 := card_insert_le u₀ ({u₁, u₂} : Finset V)
                  have h2 := card_insert_le u₁ ({u₂} : Finset V); simp at h2; omega
                refine hClose_D x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ U hUsub (mem_insert_self _ _)
                  (fun w hwW => by
                    obtain ⟨u, hu, huv⟩ := hGood_dom u₂ hu₂G w hwW
                    rcases mem_insert.mp hu with hu0 | hu'
                    · exact ⟨u₀, mem_insert_self _ _, hu0 ▸ huv⟩
                    · exact ⟨u₂, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), (mem_singleton.mp hu') ▸ huv⟩)
                  ⟨RemT.filter (fun y => G.Adj u₁ y),
                    (filter_subset _ _).trans (filter_subset _ _),
                    fun v hv => ⟨u₁, mem_insert_of_mem (mem_insert_self _ _), (mem_filter.mp hv).2⟩, ?_⟩
                dsimp only [Cov] at hRem6; omega

/-- **Branch I closure for `(s = 10, Δ = 8, a = 3)` (0 sorry)**. -/
private lemma delZ_hoa_branchI_10_8_3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hrest : ∀ v : V, v ≠ z → 10 ≤ G.degree v)
    (hn : Fintype.card V = 28)
    (W S_W : Finset V) (hdisj : Disjoint W S_W) (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_lb : 5 ≤ W.card) (hSW_eq : S_W.card = 12)
    (b₁ : V) (hb₁W : b₁ ∈ W) (hb₁_notz : ¬ G.Adj b₁ z) :
    (20 : ℝ) ≤ Ls G := by
  let T := (Finset.univ.erase z) \ (W ∪ S_W)
  let Nb1 := G.neighborFinset b₁
  let M := S_W \ Nb1
  have hNb1_sub : Nb1 ⊆ S_W := fun u hu =>
    hW_nbr b₁ hb₁W (mem_erase.mpr ⟨fun h => hb₁_notz (h ▸ (G.mem_neighborFinset b₁ u).mp hu), hu⟩)
  have hNb1_card : 10 ≤ Nb1.card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest b₁ (fun h => hzW (h ▸ hb₁W))
  have hNb_le : Nb1.card ≤ S_W.card := card_le_card hNb1_sub
  have hM_card : M.card = S_W.card - Nb1.card := by
    dsimp only [M]; rw [card_sdiff, inter_eq_left.mpr hNb1_sub]
  have hM_le2 : M.card ≤ 2 := by omega
  have hz_not_WSW : z ∉ W ∪ S_W := fun h => (mem_union.mp h).elim hzW hzSW
  have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z :=
    fun x hx => mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), mem_univ x⟩
  have hWSW_le : W.card + 12 ≤ 27 := by
    have h1 := card_le_card hWSW_sub
    rw [card_union_of_disjoint hdisj, card_erase_of_mem (mem_univ z), card_univ] at h1; omega
  have hT_card_eq : T.card = 27 - (W.card + 12) := by
    dsimp only [T]; rw [card_sdiff, inter_eq_left.mpr hWSW_sub, card_erase_of_mem (mem_univ z),
      card_univ, card_union_of_disjoint hdisj]; omega
  have hT_le10 : T.card ≤ 10 := by omega
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := fun x hxT w hwW hxw => by
    have hxz : x ≠ z := (mem_erase.mp (mem_sdiff.mp hxT).1).1
    exact (mem_sdiff.mp hxT).2 (mem_union_right _
      (hW_nbr w hwW (mem_erase.mpr ⟨hxz, (G.mem_neighborFinset w x).mpr hxw.symm⟩)))
  have hTM_disj : Disjoint T M := Finset.disjoint_left.mpr fun x hxT hxM =>
    (mem_sdiff.mp hxT).2 (mem_union_right _ (mem_sdiff.mp hxM).1)
  have hTMz_card : (insert z (T ∪ M)).card = 28 - W.card - Nb1.card := by
    have hz_not_TM : z ∉ T ∪ M := fun h => (mem_union.mp h).elim
      (fun hT => (mem_erase.mp (mem_sdiff.mp hT).1).1 rfl) (fun hM => hzSW (mem_sdiff.mp hM).1)
    rw [card_insert_of_notMem hz_not_TM, card_union_of_disjoint hTM_disj, hT_card_eq, hM_card]; omega
  have hW_miss3 : ∀ w ∈ W, (Nb1 \ G.neighborFinset w).card ≤ 3 := fun w hwW => by
    have hwz : w ≠ z := fun h => hzW (h ▸ hwW)
    have hdw := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdw
    have her : 9 ≤ ((G.neighborFinset w).erase z).card := by
      by_cases hz : z ∈ G.neighborFinset w
      · rw [card_erase_of_mem hz]; omega
      · rw [erase_eq_of_notMem hz]; omega
    have hsub1 : (G.neighborFinset w).erase z ⊆ S_W ∩ G.neighborFinset w := fun u hu =>
      mem_inter.mpr ⟨hW_nbr w hwW hu, (mem_erase.mp hu).2⟩
    have hc1 := card_le_card hsub1
    have hsd := card_sdiff_add_card_inter S_W (G.neighborFinset w)
    have hsub2 : Nb1 \ G.neighborFinset w ⊆ S_W \ G.neighborFinset w :=
      sdiff_subset_sdiff hNb1_sub (Subset.refl _)
    have := card_le_card hsub2; omega
  have hW_hit_4 : ∀ U : Finset V, U ⊆ S_W → 4 ≤ U.card → ∀ w ∈ W, ∃ u ∈ U, G.Adj u w :=
    fun U hUsub hU4 w hwW => by
      by_contra hno; push Not at hno
      have hsub : (G.neighborFinset w).erase z ⊆ S_W \ U := fun u hu =>
        mem_sdiff.mpr ⟨hW_nbr w hwW hu, fun huU => hno u huU ((G.mem_neighborFinset w u).mp (mem_erase.mp hu).2).symm⟩
      have hle := card_le_card hsub; rw [card_sdiff, inter_eq_left.mpr hUsub] at hle
      have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
      by_cases hz : z ∈ G.neighborFinset w
      · have := card_erase_of_mem hz; omega
      · rw [erase_eq_of_notMem hz] at hle; omega
  -- If `∀ x ∈ T, miss ≤ 6`: `10 * C(6, 4) = 150 < 210 = C(10, 4)`!
  by_cases hall6 : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ 6
  · have h10 : Nat.choose 10 4 ≤ Nat.choose Nb1.card 4 := Nat.choose_le_choose 4 hNb1_card
    have hineq : T.card * Nat.choose 6 4 < 1 * Nat.choose Nb1.card 4 :=
      (Nat.mul_le_mul_right _ hT_le10).trans_lt
        ((show 10 * Nat.choose 6 4 < 1 * Nat.choose 10 4 by decide).trans_le (Nat.mul_le_mul_left 1 h10))
    obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nb1 T hall6 hineq
    let D := insert b₁ U
    have hD_card : D.card ≤ 5 := by dsimp only [D]; have := card_insert_le b₁ U; omega
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw)
    let RT := T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)
    let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
    have hR_sub : R ⊆ insert z (M ∪ RT) := fun v hv => by
      have hvno := (mem_filter.mp hv).2
      by_cases hvz : v = z
      · rw [hvz]; exact mem_insert_self _ _
      · refine mem_insert_of_mem ?_
        by_cases hvW : v ∈ W
        · obtain ⟨u, huU, huv⟩ := hW_hit_4 U (hUsub.trans hNb1_sub) (by omega) v hvW
          exact absurd huv (hvno u (mem_insert_of_mem huU))
        · by_cases hvSW : v ∈ S_W
          · by_cases hvNb : v ∈ Nb1
            · exact absurd ((G.mem_neighborFinset b₁ v).mp hvNb) (hvno b₁ (mem_insert_self _ _))
            · exact mem_union_left _ (mem_sdiff.mpr ⟨hvSW, hvNb⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩,
              fun h => (mem_union.mp h).elim hvW hvSW⟩, fun w hw => hvno w (mem_insert_of_mem hw)⟩)
    have hR_card : R.card ≤ 3 := by
      have h1 := card_le_card hR_sub; have h2 := card_insert_le z (M ∪ RT); have h3 := card_union_le M RT
      have hRT0 : RT.card = 0 := by dsimp only [RT]; omega
      omega
    have habs := cds_absorption G hConn D ⟨b₁, mem_insert_self _ _⟩ hD_conn
    have h20 : 20 ≤ Fintype.card V - D.card - R.card := by omega
    exact (show (20 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h20).trans habs
  · push Not at hall6
    have hCov_ge : ∀ x ∈ T, 11 + (Nb1 \ G.neighborFinset x).card ≤
        (insert x (G.neighborFinset x ∩ insert z (T ∪ M))).card + Nb1.card := fun x hxT => by
      have hxz : x ≠ z := (mem_erase.mp (mem_sdiff.mp hxT).1).1
      have hsub : G.neighborFinset x ⊆ (Nb1 ∩ G.neighborFinset x) ∪ (G.neighborFinset x ∩ insert z (T ∪ M)) := fun w hw => by
        have hxw := (G.mem_neighborFinset x w).mp hw
        by_cases hwNb : w ∈ Nb1
        · exact mem_union_left _ (mem_inter.mpr ⟨hwNb, hw⟩)
        · refine mem_union_right _ (mem_inter.mpr ⟨hw, ?_⟩)
          by_cases hwz : w = z
          · rw [hwz]; exact mem_insert_self _ _
          · refine mem_insert_of_mem ?_
            by_cases hwSW : w ∈ S_W
            · exact mem_union_right _ (mem_sdiff.mpr ⟨hwSW, hwNb⟩)
            · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwz, mem_univ w⟩,
                fun h => (mem_union.mp h).elim (fun hW => hT_no_W x hxT w hW hxw) hwSW⟩)
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      have h2 : (Nb1 \ G.neighborFinset x).card = Nb1.card - (Nb1 ∩ G.neighborFinset x).card := by rw [card_sdiff, inter_comm]
      have h3 : (Nb1 ∩ G.neighborFinset x).card ≤ Nb1.card := card_le_card inter_subset_left
      have h4 : 10 ≤ (G.neighborFinset x).card := by rw [G.card_neighborFinset_eq_degree]; exact hrest x hxz
      have h5 : (insert x (G.neighborFinset x ∩ insert z (T ∪ M))).card = (G.neighborFinset x ∩ insert z (T ∪ M)).card + 1 :=
        card_insert_of_notMem fun h => G.irrefl ((G.mem_neighborFinset x x).mp (mem_inter.mp h).1)
      omega
    have hBadPairs_le : ∀ u₀ ∈ Nb1,
        (((Nb1.erase u₀).powersetCard 2).filter
          (fun U0 => ∃ w ∈ W.filter (fun w => ¬ G.Adj u₀ w), ∀ u ∈ U0, ¬ G.Adj u w)).card ≤ W.card - 1 := by
      intro u₀ hu₀
      let B := W.filter (fun w => ¬ G.Adj u₀ w)
      have hB_le : B.card ≤ W.card - 1 := by
        have hb1_not : b₁ ∉ B := fun h => (mem_filter.mp h).2 ((G.mem_neighborFinset b₁ u₀).mp hu₀).symm
        have hsub : B ⊆ W.erase b₁ := fun w hw => mem_erase.mpr ⟨fun h => hb1_not (h ▸ hw), (mem_filter.mp hw).1⟩
        have := card_le_card hsub; rw [card_erase_of_mem hb₁W] at this; exact this
      have hsub : ((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w) ⊆
          B.biUnion (fun w => ((Nb1.erase u₀) \ G.neighborFinset w).powersetCard 2) := fun U0 hU0 => by
        obtain ⟨hPu, w, hwB, hno⟩ := mem_filter.mp hU0
        obtain ⟨hUs, hUc⟩ := mem_powersetCard.mp hPu
        exact mem_biUnion.mpr ⟨w, hwB, mem_powersetCard.mpr
          ⟨fun u hu => mem_sdiff.mpr ⟨hUs hu, fun h => hno u hu ((G.mem_neighborFinset w u).mp h).symm⟩, hUc⟩⟩
      have h1 := (card_le_card hsub).trans card_biUnion_le
      have h2 : ∑ w ∈ B, (((Nb1.erase u₀) \ G.neighborFinset w).powersetCard 2).card ≤ B.card := by
        calc ∑ w ∈ B, (((Nb1.erase u₀) \ G.neighborFinset w).powersetCard 2).card
            ≤ ∑ _w ∈ B, 1 := sum_le_sum fun w hwB => by
              rw [card_powersetCard]
              have hwW := (mem_filter.mp hwB).1; have hwn := (mem_filter.mp hwB).2
              have hu0_in : u₀ ∈ Nb1 \ G.neighborFinset w :=
                mem_sdiff.mpr ⟨hu₀, fun h => hwn ((G.mem_neighborFinset w u₀).mp h).symm⟩
              have hss : (Nb1.erase u₀) \ G.neighborFinset w ⊆ (Nb1 \ G.neighborFinset w).erase u₀ := fun y hy =>
                mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hy).1).1,
                  mem_sdiff.mpr ⟨(mem_erase.mp (mem_sdiff.mp hy).1).2, (mem_sdiff.mp hy).2⟩⟩
              have hle := card_le_card hss; rw [card_erase_of_mem hu0_in] at hle
              have := hW_miss3 w hwW
              exact (Nat.choose_le_choose 2 (by omega : ((Nb1.erase u₀) \ G.neighborFinset w).card ≤ 2)).trans (by decide)
          _ = B.card := by simp
      change (((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w)).card ≤ W.card - 1; omega
    have hClose_D5 : ∀ x₀ ∈ T, ∀ u₀ ∈ Nb1, G.Adj x₀ u₀ → ∀ U0 : Finset V, U0 ⊆ Nb1.erase u₀ → U0.card = 2 →
        (∀ w ∈ W, ∃ u ∈ insert u₀ U0, G.Adj u w) →
        (∃ extra : Finset V, extra ⊆ insert z (T ∪ M) \ insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M)) ∧
          (∀ v ∈ extra, ∃ u ∈ insert u₀ U0, G.Adj u v) ∧
          (insert z (T ∪ M)).card - (insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))).card - extra.card ≤ 3) →
        (20 : ℝ) ≤ Ls G := by
      intro x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ U0 hU0sub hU0c hUdomW ⟨extra, hexSub, hexDom, hrem⟩
      let U := insert u₀ U0
      have hu₀_not : u₀ ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
      have hUsub : U ⊆ Nb1 := insert_subset hu₀Nb1 (hU0sub.trans (erase_subset _ _))
      have hUc : U.card = 3 := by dsimp only [U]; rw [card_insert_of_notMem hu₀_not, hU0c]
      let D := insert x₀ (insert b₁ U)
      have hD_card : D.card ≤ 5 := by
        dsimp only [D]; have h1 := card_insert_le x₀ (insert b₁ U); have h2 := card_insert_le b₁ U; omega
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_of_adj G (insert b₁ U)
          (connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw))
          x₀ u₀ (mem_insert_of_mem (mem_insert_self _ _)) hx₀u₀.symm
      let Cov := insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))
      have hCov_sub : Cov ⊆ insert z (T ∪ M) := insert_subset (mem_insert_of_mem (mem_union_left _ hx₀T)) inter_subset_right
      let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
      have hR_sub : R ⊆ (insert z (T ∪ M) \ Cov) \ extra := fun v hv => by
        have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
        refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨?_, fun hvCov => ?_⟩, fun hvEx => ?_⟩
        · by_cases hvz : v = z
          · rw [hvz]; exact mem_insert_self _ _
          · refine mem_insert_of_mem ?_
            by_cases hvW : v ∈ W
            · obtain ⟨u, huU, huv⟩ := hUdomW v hvW
              exact absurd huv (hvno u (mem_insert_of_mem (mem_insert_of_mem huU)))
            · by_cases hvSW : v ∈ S_W
              · by_cases hvNb : v ∈ Nb1
                · exact absurd ((G.mem_neighborFinset b₁ v).mp hvNb) (hvno b₁ (mem_insert_of_mem (mem_insert_self _ _)))
                · exact mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hvNb⟩)
              · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩, fun h => (mem_union.mp h).elim hvW hvSW⟩)
        · rcases mem_insert.mp hvCov with rfl | hvN
          · exact hvnotD (mem_insert_self _ _)
          · exact hvno x₀ (mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp hvN).1)
        · obtain ⟨u, huU, huv⟩ := hexDom v hvEx; exact hvno u (mem_insert_of_mem (mem_insert_of_mem huU)) huv
      have hR_le : R.card ≤ 3 := by
        have h1 := card_le_card hR_sub
        rw [card_sdiff, inter_eq_left.mpr hexSub, card_sdiff, inter_eq_left.mpr hCov_sub] at h1; dsimp only [Cov] at h1; omega
      have habs := cds_absorption G hConn D ⟨x₀, mem_insert_self _ _⟩ hD_conn
      have h20 : 20 ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (20 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h20).trans habs
    -- Helper: given `x₀ ∈ T` with `u₀ ∈ Nb1 ∩ N(x₀)`, if `|Rem| ≤ 3`, close immediately (`|BadW| ≤ 14 < 36`)!
    have hClose_Rem3 : ∀ x₀ ∈ T, ∀ u₀ ∈ Nb1, G.Adj x₀ u₀ →
        (insert z (T ∪ M)).card - (insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))).card ≤ 3 →
        (20 : ℝ) ≤ Ls G := fun x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ hRem3 => by
      let Pu := (Nb1.erase u₀).powersetCard 2
      let BadW := Pu.filter (fun U0 => ∃ w ∈ W.filter (fun w => ¬ G.Adj u₀ w), ∀ u ∈ U0, ¬ G.Adj u w)
      have hPu36 : 36 ≤ Pu.card := by
        rw [card_powersetCard, card_erase_of_mem hu₀Nb1]
        exact (show 36 = Nat.choose 9 2 by decide).le.trans (Nat.choose_le_choose 2 (by omega))
      have hBad_le : BadW.card ≤ 14 := (hBadPairs_le u₀ hu₀Nb1).trans (by omega)
      have hBad_sub : BadW ⊆ Pu := filter_subset _ _
      obtain ⟨U0, hU0⟩ := card_pos.mp (show 0 < (Pu \ BadW).card by
        rw [card_sdiff, inter_eq_left.mpr hBad_sub]; omega)
      obtain ⟨hU0sub, hU0c⟩ := mem_powersetCard.mp (mem_sdiff.mp hU0).1
      refine hClose_D5 x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ U0 hU0sub hU0c (fun w hwW => by
        by_cases hwu : G.Adj u₀ w
        · exact ⟨u₀, mem_insert_self _ _, hwu⟩
        · by_contra hno; push Not at hno
          exact (mem_sdiff.mp hU0).2 (mem_filter.mpr ⟨(mem_sdiff.mp hU0).1, w, mem_filter.mpr ⟨hwW, hwu⟩,
            fun u hu => hno u (mem_insert_of_mem hu)⟩))
        ⟨∅, empty_subset _, fun _ h => absurd h (notMem_empty _), by rw [card_empty, Nat.sub_zero]; exact hRem3⟩
    by_cases hge9 : ∃ x₀ ∈ T, 9 ≤ (Nb1 \ G.neighborFinset x₀).card
    · obtain ⟨x₀, hx₀T, hx₀_m⟩ := hge9
      by_cases hx₀_pos : 0 < (Nb1 ∩ G.neighborFinset x₀).card
      · obtain ⟨u₀, hu₀⟩ := card_pos.mp hx₀_pos
        have := hCov_ge x₀ hx₀T
        exact hClose_Rem3 x₀ hx₀T u₀ (mem_inter.mp hu₀).1 ((G.mem_neighborFinset x₀ u₀).mp (mem_inter.mp hu₀).2) (by omega)
      · have hx₀_zero : ∀ u ∈ Nb1, ¬ G.Adj x₀ u := fun u hu hxu =>
          hx₀_pos (card_pos.mpr ⟨u, mem_inter.mpr ⟨hu, (G.mem_neighborFinset x₀ u).mpr hxu⟩⟩)
        refine delZ_case2b_branchI_s10_sp G hConn z (Δ := 8) hrest (by omega) W S_W hdisj hzW hzSW hW_nbr
          b₁ hb₁W hb₁_notz hNb1_sub hNb1_card x₀ hx₀T hx₀_zero fun hWNb u0 hu0 => ?_
        have hNb1_c : 10 ≤ (G.neighborFinset b₁).card := hNb1_card
        have hWNb' : W.card + Nb1.card ≤ 17 := hWNb
        rcases mem_union.mp hu0 with hu0Nb | hu0W
        · by_cases hW6 : 6 ≤ W.card
          · obtain ⟨U0, hU0sub, hU0c⟩ := exists_subset_card_eq
              (show 3 ≤ (Nb1.erase u0).card by rw [card_erase_of_mem hu0Nb]; omega)
            have hu0_not : u0 ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
            let U := insert u0 U0
            have hUsub : U ⊆ Nb1 := insert_subset hu0Nb (hU0sub.trans (erase_subset _ _))
            refine ⟨insert b₁ U,
              connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw),
              mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _),
              by have := card_insert_le b₁ U
                 have hUc : U.card = 4 := by dsimp only [U]; rw [card_insert_of_notMem hu0_not, hU0c]
                 omega,
              fun w hwW => by
                obtain ⟨u, huU, huv⟩ := hW_hit_4 U (hUsub.trans hNb1_sub)
                  (by dsimp only [U]; rw [card_insert_of_notMem hu0_not, hU0c]) w hwW
                exact Or.inr ⟨u, mem_insert_of_mem huU, huv⟩⟩
          · let Pu := (Nb1.erase u0).powersetCard 2
            let BadW := Pu.filter (fun U0 => ∃ w ∈ W.filter (fun w => ¬ G.Adj u0 w), ∀ u ∈ U0, ¬ G.Adj u w)
            have hPu36 : 36 ≤ Pu.card := by
              rw [card_powersetCard, card_erase_of_mem hu0Nb]
              exact (show 36 = Nat.choose 9 2 by decide).le.trans (Nat.choose_le_choose 2 (by omega))
            have hBad_le : BadW.card ≤ 4 := (hBadPairs_le u0 hu0Nb).trans (by omega)
            have hBad_sub : BadW ⊆ Pu := filter_subset _ _
            obtain ⟨U0, hU0⟩ := card_pos.mp (show 0 < (Pu \ BadW).card by
              rw [card_sdiff, inter_eq_left.mpr hBad_sub]; omega)
            obtain ⟨hU0sub, hU0c⟩ := mem_powersetCard.mp (mem_sdiff.mp hU0).1
            have hu0_not : u0 ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
            let U := insert u0 U0
            have hUsub : U ⊆ Nb1 := insert_subset hu0Nb (hU0sub.trans (erase_subset _ _))
            refine ⟨insert b₁ U,
              connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw),
              mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _),
              by have := card_insert_le b₁ U
                 have hUc : U.card = 3 := by dsimp only [U]; rw [card_insert_of_notMem hu0_not, hU0c]
                 omega,
              fun w hwW => by
                by_cases hwu : G.Adj u0 w
                · exact Or.inr ⟨u0, mem_insert_of_mem (mem_insert_self _ _), hwu⟩
                · by_contra hno; push Not at hno
                  exact (mem_sdiff.mp hU0).2 (mem_filter.mpr ⟨(mem_sdiff.mp hU0).1, w, mem_filter.mpr ⟨hwW, hwu⟩,
                    fun u hu hadj => hno.2 u (mem_insert_of_mem (mem_insert_of_mem hu)) hadj⟩)⟩
        · by_cases hub : u0 = b₁
          · rcases hub.symm with rfl
            by_cases hW6 : 6 ≤ W.card
            · obtain ⟨U, hUsub, hUc⟩ := exists_subset_card_eq (show 4 ≤ Nb1.card by omega)
              refine ⟨insert b₁ U,
                connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw),
                mem_insert_self _ _, mem_insert_self _ _,
                by have := card_insert_le b₁ U; omega,
                fun w hwW => by
                  obtain ⟨u, huU, huv⟩ := hW_hit_4 U (hUsub.trans hNb1_sub) (by omega) w hwW
                  exact Or.inr ⟨u, mem_insert_of_mem huU, huv⟩⟩
            · have hW5 : W.card = 5 := by omega
              have h10 : Nat.choose 10 2 ≤ Nat.choose Nb1.card 2 := Nat.choose_le_choose 2 hNb1_card
              have hineq : (W.erase b₁).card * Nat.choose 3 2 < 1 * Nat.choose Nb1.card 2 := by
                rw [card_erase_of_mem hb₁W]
                exact (show (W.card - 1) * Nat.choose 3 2 < 1 * Nat.choose 10 2 by
                  rw [hW5]; decide).trans_le (Nat.mul_le_mul_left 1 h10)
              obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nb1 (W.erase b₁)
                (fun w hw => hW_miss3 w (mem_erase.mp hw).2) hineq
              refine ⟨insert b₁ U,
                connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw),
                mem_insert_self _ _, mem_insert_self _ _,
                by have := card_insert_le b₁ U; omega,
                fun w hwW => by
                  by_cases hwb : w = b₁
                  · exact Or.inl (hwb ▸ mem_insert_self _ _)
                  · by_contra hno; push Not at hno
                    have hmem : w ∈ (W.erase b₁).filter (fun x => ∀ u ∈ U, ¬ G.Adj u x) :=
                      mem_filter.mpr ⟨mem_erase.mpr ⟨hwb, hwW⟩, fun u hu hadj => hno.2 u (mem_insert_of_mem hu) hadj⟩
                    have := card_pos.mpr ⟨w, hmem⟩; omega⟩
          · -- `u0 ∈ W.erase b₁`, `W.card ≤ 7` (since `W.card + Nb1.card ≤ 17`!)
            let Nu0 := Nb1 ∩ G.neighborFinset u0
            have hNu0_ge7 : 7 ≤ Nu0.card := by
              have hsd := card_sdiff_add_card_inter Nb1 (G.neighborFinset u0)
              have := hW_miss3 u0 hu0W; dsimp only [Nu0]; omega
            let W' := (W.erase u0).erase b₁
            have hW'_card : W'.card = W.card - 2 := by
              have hbu : b₁ ∈ W.erase u0 := mem_erase.mpr ⟨Ne.symm hub, hb₁W⟩
              dsimp only [W']; rw [card_erase_of_mem hbu, card_erase_of_mem hu0W]; omega
            have hW'_deg : ∀ w ∈ W', Nu0.card - 3 ≤ (Nu0 ∩ G.neighborFinset w).card := fun w hw => by
              have hsd := card_sdiff_add_card_inter Nu0 (G.neighborFinset w)
              have hle : (Nu0 \ G.neighborFinset w).card ≤ 3 :=
                (card_le_card (sdiff_subset_sdiff inter_subset_left (Subset.refl _))).trans
                  (hW_miss3 w (mem_of_mem_erase (mem_of_mem_erase hw)))
              omega
            have hpick_one : ∀ w ∈ W, ∃ u ∈ Nb1, G.Adj u w := fun w hwW => by
              have hsd := card_sdiff_add_card_inter Nb1 (G.neighborFinset w)
              have := hW_miss3 w hwW
              obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (Nb1 ∩ G.neighborFinset w).card)
              exact ⟨u, (mem_inter.mp hu).1, ((G.mem_neighborFinset w u).mp (mem_inter.mp hu).2).symm⟩
            by_cases hW5 : W.card = 5
            · obtain ⟨u₁, hu₁Nu, hhit2⟩ := exists_greedy_hit_gt G Nu0 W' (d := Nu0.card - 3) (t := 1) hW'_deg
                (by rw [show W'.card = 3 by omega]; omega)
              have hu₁N := (mem_inter.mp hu₁Nu).1
              have hu₀u₁ : G.Adj u0 u₁ := (G.mem_neighborFinset u0 u₁).mp (mem_inter.mp hu₁Nu).2
              let RemW := W'.filter (fun w => ¬ G.Adj u₁ w)
              have hRemW_le1 : RemW.card ≤ 1 := by
                have h := card_filter_add_card_filter_not (s := W') (p := fun w => G.Adj u₁ w)
                dsimp only [RemW]; omega
              have hex_u2 : ∃ u₂ ∈ Nb1, ∀ w ∈ RemW, G.Adj u₂ w := by
                by_cases h0 : RemW.card = 0
                · exact ⟨u₁, hu₁N, fun w hw => absurd hw (card_eq_zero.mp h0 ▸ notMem_empty w)⟩
                · obtain ⟨w₂, hw₂⟩ := card_pos.mp (by omega : 0 < RemW.card)
                  obtain ⟨u₂, hu₂N, hu₂w⟩ := hpick_one w₂ (mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp hw₂).1))
                  refine ⟨u₂, hu₂N, fun w hw => ?_⟩
                  have hweq : w = w₂ := by
                    by_contra hne
                    have hle := card_le_card (insert_subset hw (singleton_subset_iff.mpr hw₂))
                    rw [card_pair hne] at hle; omega
                  exact hweq ▸ hu₂w
              obtain ⟨u₂, hu₂N, hu₂dom⟩ := hex_u2
              let U : Finset V := {u₁, u₂}
              have hUsub : U ⊆ Nb1 := insert_subset hu₁N (singleton_subset_iff.mpr hu₂N)
              refine ⟨insert u0 (insert b₁ U),
                connected_insert_of_adj G (insert b₁ U)
                  (connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw))
                  u0 u₁ (mem_insert_of_mem (mem_insert_self _ _)) hu₀u₁.symm,
                mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _,
                by have h1 := card_insert_le u0 (insert b₁ U); have h2 := card_insert_le b₁ U
                   have hU2 : U.card ≤ 2 := by dsimp only [U]; exact (card_insert_le _ _).trans (by simp)
                   omega,
                fun w hwW => by
                  by_cases hwu0 : w = u0
                  · exact Or.inl (hwu0 ▸ mem_insert_self _ _)
                  · by_cases hwb1 : w = b₁
                    · exact Or.inl (mem_insert_of_mem (hwb1 ▸ mem_insert_self _ _))
                    · by_cases ha1 : G.Adj u₁ w
                      · exact Or.inr ⟨u₁, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), ha1⟩
                      · exact Or.inr ⟨u₂, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))),
                          hu₂dom w (mem_filter.mpr ⟨mem_erase.mpr ⟨hwb1, mem_erase.mpr ⟨hwu0, hwW⟩⟩, ha1⟩)⟩⟩
            · -- `W.card ∈ {6, 7}` (`|W'| ∈ {4, 5}`): pick `u₁ ∈ Nu0` leaving `≤ 2` of `W'`, hit by `u₂, u₃ ∈ Nb1` (`|D0| ≤ 5`)!
              have hW_67 : W'.card = 4 ∨ W'.card = 5 := by omega
              have hex_u1 : ∃ u₁ ∈ Nu0, (W'.filter (fun w => ¬ G.Adj u₁ w)).card ≤ 2 := by
                rcases hW_67 with h4 | h5
                · obtain ⟨u₁, hu₁, hh⟩ := exists_greedy_hit_gt G Nu0 W' (d := Nu0.card - 3) (t := 1) hW'_deg (by rw [h4]; omega)
                  have h := card_filter_add_card_filter_not (s := W') (p := fun w => G.Adj u₁ w)
                  exact ⟨u₁, hu₁, by omega⟩
                · obtain ⟨u₁, hu₁, hh⟩ := exists_greedy_hit_gt G Nu0 W' (d := Nu0.card - 3) (t := 2) hW'_deg (by rw [h5]; omega)
                  have h := card_filter_add_card_filter_not (s := W') (p := fun w => G.Adj u₁ w)
                  exact ⟨u₁, hu₁, by omega⟩
              obtain ⟨u₁, hu₁Nu, hRemW_le2⟩ := hex_u1
              have hu₁N := (mem_inter.mp hu₁Nu).1
              have hu₀u₁ : G.Adj u0 u₁ := (G.mem_neighborFinset u0 u₁).mp (mem_inter.mp hu₁Nu).2
              let RemW := W'.filter (fun w => ¬ G.Adj u₁ w)
              have hex_U2 : ∃ U2 : Finset V, U2 ⊆ Nb1 ∧ U2.card ≤ 2 ∧ ∀ w ∈ RemW, ∃ u ∈ U2, G.Adj u w := by
                have hpick : ∀ S : Finset V, S ⊆ W → ∃ U2 ⊆ Nb1, U2.card ≤ S.card ∧ ∀ w ∈ S, ∃ u ∈ U2, G.Adj u w := fun S => by
                  induction S using Finset.induction_on with
                  | empty => intro _; exact ⟨∅, empty_subset _, le_rfl, fun _ h => absurd h (notMem_empty _)⟩
                  | @insert w S hw ih =>
                    intro hsub
                    obtain ⟨U2, hU2N, hU2c, hU2d⟩ := ih (fun x hx => hsub (mem_insert_of_mem hx))
                    obtain ⟨u, huN, huw⟩ := hpick_one w (hsub (mem_insert_self _ _))
                    refine ⟨insert u U2, insert_subset huN hU2N, by rw [card_insert_of_notMem hw]; have := card_insert_le u U2; omega,
                      fun x hx => by
                        rcases mem_insert.mp hx with rfl | hxS
                        · exact ⟨u, mem_insert_self _ _, huw⟩
                        · obtain ⟨u', hu', hu'x⟩ := hU2d x hxS; exact ⟨u', mem_insert_of_mem hu', hu'x⟩⟩
                obtain ⟨U2, hU2N, hU2c, hU2d⟩ := hpick RemW (fun w hw => mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp hw).1))
                exact ⟨U2, hU2N, hU2c.trans hRemW_le2, hU2d⟩
              obtain ⟨U2, hU2N, hU2c, hU2d⟩ := hex_U2
              let U := insert u₁ U2
              have hUsub : U ⊆ Nb1 := insert_subset hu₁N hU2N
              refine ⟨insert u0 (insert b₁ U),
                connected_insert_of_adj G (insert b₁ U)
                  (connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw))
                  u0 u₁ (mem_insert_of_mem (mem_insert_self _ _)) hu₀u₁.symm,
                mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _,
                by have h1 := card_insert_le u0 (insert b₁ U); have h2 := card_insert_le b₁ U
                   have hU3 : U.card ≤ 3 := by dsimp only [U]; have := card_insert_le u₁ U2; omega
                   omega,
                fun w hwW => by
                  by_cases hwu0 : w = u0
                  · exact Or.inl (hwu0 ▸ mem_insert_self _ _)
                  · by_cases hwb1 : w = b₁
                    · exact Or.inl (mem_insert_of_mem (hwb1 ▸ mem_insert_self _ _))
                    · by_cases ha1 : G.Adj u₁ w
                      · exact Or.inr ⟨u₁, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), ha1⟩
                      · obtain ⟨u, hu, huw⟩ := hU2d w (mem_filter.mpr ⟨mem_erase.mpr ⟨hwb1, mem_erase.mpr ⟨hwu0, hwW⟩⟩, ha1⟩)
                        exact Or.inr ⟨u, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hu)), huw⟩⟩
    · -- `∀ x ∈ T, miss ≤ 8` AND `∃ x₀ ∈ T, miss ≥ 7`: split on `∃ x₀ ∈ T, miss = 8` vs `∀ x ∈ T, miss ≤ 7`!
      push Not at hge9
      by_cases hex8 : ∃ x₀ ∈ T, 8 ≤ (Nb1 \ G.neighborFinset x₀).card
      · obtain ⟨x₀, hx₀T, hx₀_m⟩ := hex8
        have hx₀_pos : 0 < (Nb1 ∩ G.neighborFinset x₀).card := by
          have h1 : (Nb1 \ G.neighborFinset x₀).card = Nb1.card - (Nb1 ∩ G.neighborFinset x₀).card := by rw [card_sdiff, inter_comm]
          have h2 := hge9 x₀ hx₀T; omega
        obtain ⟨u₀, hu₀⟩ := card_pos.mp hx₀_pos
        have hu₀Nb1 := (mem_inter.mp hu₀).1; have hx₀u₀ := (G.mem_neighborFinset x₀ u₀).mp (mem_inter.mp hu₀).2
        have hCov := hCov_ge x₀ hx₀T
        let Cov := insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))
        have hCov_sub : Cov ⊆ insert z (T ∪ M) := insert_subset (mem_insert_of_mem (mem_union_left _ hx₀T)) inter_subset_right
        have hCov' : 11 + (Nb1 \ G.neighborFinset x₀).card ≤ Cov.card + Nb1.card := hCov
        by_cases hRem3 : (insert z (T ∪ M)).card - Cov.card ≤ 3
        · exact hClose_Rem3 x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ hRem3
        · -- `|Rem| = 4`, `W.card = 5`, `|BadW| ≤ 4`, `∃ y ∈ Rem ∩ T`, `4 + C(7, 2) = 25 < 36`!
          have hRem4 : (insert z (T ∪ M)).card - Cov.card = 4 := by omega
          have hW5 : W.card = 5 := by omega
          have hex_y : ∃ y ∈ insert z (T ∪ M) \ Cov, y ∈ T := by
            by_contra hno; push Not at hno
            have hsub : insert z (T ∪ M) \ Cov ⊆ insert z M := fun v hv => by
              rcases mem_insert.mp (mem_sdiff.mp hv).1 with rfl | hvTM
              · exact mem_insert_self _ _
              · rcases mem_union.mp hvTM with hT | hM
                · exact absurd hT (hno v hv)
                · exact mem_insert_of_mem hM
            have h1 := card_le_card hsub; have h2 := card_insert_le z M
            rw [card_sdiff, inter_eq_left.mpr hCov_sub] at h1; omega
          obtain ⟨y, hyRem, hyT⟩ := hex_y
          let Pu := (Nb1.erase u₀).powersetCard 2
          let BadW := Pu.filter (fun U0 => ∃ w ∈ W.filter (fun w => ¬ G.Adj u₀ w), ∀ u ∈ U0, ¬ G.Adj u w)
          have hPu36 : 36 ≤ Pu.card := by
            rw [card_powersetCard, card_erase_of_mem hu₀Nb1]
            exact (show 36 = Nat.choose 9 2 by decide).le.trans (Nat.choose_le_choose 2 (by omega))
          have hBadW_le : BadW.card ≤ 4 := (hBadPairs_le u₀ hu₀Nb1).trans (by omega)
          have hBadW_sub : BadW ⊆ Pu := filter_subset _ _
          by_cases hu0y : G.Adj u₀ y
          · obtain ⟨U0, hU0⟩ := card_pos.mp (show 0 < (Pu \ BadW).card by
              rw [card_sdiff, inter_eq_left.mpr hBadW_sub]; omega)
            obtain ⟨hU0sub, hU0c⟩ := mem_powersetCard.mp (mem_sdiff.mp hU0).1
            refine hClose_D5 x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ U0 hU0sub hU0c (fun w hwW => by
              by_cases hwu : G.Adj u₀ w
              · exact ⟨u₀, mem_insert_self _ _, hwu⟩
              · by_contra hno; push Not at hno
                exact (mem_sdiff.mp hU0).2 (mem_filter.mpr ⟨(mem_sdiff.mp hU0).1, w, mem_filter.mpr ⟨hwW, hwu⟩,
                  fun u hu => hno u (mem_insert_of_mem hu)⟩))
              ⟨{y}, singleton_subset_iff.mpr hyRem,
                fun v hv => by rw [mem_singleton.mp hv]; exact ⟨u₀, mem_insert_self _ _, hu0y⟩,
                by rw [card_singleton]; omega⟩
          · have hy_miss7 : ((Nb1.erase u₀) \ G.neighborFinset y).card ≤ 7 := by
              have hu0_in : u₀ ∈ Nb1 \ G.neighborFinset y :=
                mem_sdiff.mpr ⟨hu₀Nb1, fun h => hu0y ((G.mem_neighborFinset y u₀).mp h).symm⟩
              have hss : (Nb1.erase u₀) \ G.neighborFinset y ⊆ (Nb1 \ G.neighborFinset y).erase u₀ := fun u hu =>
                mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hu).1).1,
                  mem_sdiff.mpr ⟨(mem_erase.mp (mem_sdiff.mp hu).1).2, (mem_sdiff.mp hu).2⟩⟩
              have h1 := card_le_card hss; rw [card_erase_of_mem hu0_in] at h1
              have := hge9 y hyT; omega
            let BadY := ((Nb1.erase u₀) \ G.neighborFinset y).powersetCard 2
            have hBadY_le : BadY.card ≤ 21 := by
              rw [card_powersetCard]
              exact (Nat.choose_le_choose 2 hy_miss7).trans (by decide)
            have hBad_sub : BadW ∪ BadY ⊆ Pu := union_subset (filter_subset _ _)
              (fun U0 hU0 => by obtain ⟨hs, hc⟩ := mem_powersetCard.mp hU0; exact mem_powersetCard.mpr ⟨hs.trans sdiff_subset, hc⟩)
            obtain ⟨U0, hU0⟩ := card_pos.mp (show 0 < (Pu \ (BadW ∪ BadY)).card by
              rw [card_sdiff, inter_eq_left.mpr hBad_sub]; have := card_union_le BadW BadY; omega)
            obtain ⟨hU0sub, hU0c⟩ := mem_powersetCard.mp (mem_sdiff.mp hU0).1
            have hU0_hit_y : ∃ u ∈ U0, G.Adj u y := by
              by_contra hno; push Not at hno
              exact (mem_sdiff.mp hU0).2 (mem_union_right _ (mem_powersetCard.mpr
                ⟨fun u hu => mem_sdiff.mpr ⟨hU0sub hu, fun hyu => hno u hu ((G.mem_neighborFinset y u).mp hyu).symm⟩, hU0c⟩))
            refine hClose_D5 x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ U0 hU0sub hU0c (fun w hwW => by
              by_cases hwu : G.Adj u₀ w
              · exact ⟨u₀, mem_insert_self _ _, hwu⟩
              · by_contra hno; push Not at hno
                exact (mem_sdiff.mp hU0).2 (mem_union_left _ (mem_filter.mpr ⟨(mem_sdiff.mp hU0).1, w,
                  mem_filter.mpr ⟨hwW, hwu⟩, fun u hu => hno u (mem_insert_of_mem hu)⟩)))
              ⟨{y}, singleton_subset_iff.mpr hyRem,
                fun v hv => by rw [mem_singleton.mp hv]; obtain ⟨u, hu, huy⟩ := hU0_hit_y; exact ⟨u, mem_insert_of_mem hu, huy⟩,
                by rw [card_singleton]; omega⟩
      · -- `∀ x ∈ T, miss ≤ 7` AND `∃ x₀ ∈ T, miss = 7`: `4 + C(6,2) + C(6,2) = 34 < 36`!
        push Not at hex8
        obtain ⟨x₀, hx₀T, hx₀_m⟩ := hall6
        have hx₀_pos : 0 < (Nb1 ∩ G.neighborFinset x₀).card := by
          have h1 : (Nb1 \ G.neighborFinset x₀).card = Nb1.card - (Nb1 ∩ G.neighborFinset x₀).card := by rw [card_sdiff, inter_comm]
          have h2 := hex8 x₀ hx₀T; omega
        obtain ⟨u₀, hu₀⟩ := card_pos.mp hx₀_pos
        have hu₀Nb1 := (mem_inter.mp hu₀).1; have hx₀u₀ := (G.mem_neighborFinset x₀ u₀).mp (mem_inter.mp hu₀).2
        have hCov := hCov_ge x₀ hx₀T
        let Cov := insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))
        have hCov_sub : Cov ⊆ insert z (T ∪ M) := insert_subset (mem_insert_of_mem (mem_union_left _ hx₀T)) inter_subset_right
        have hCov' : 11 + (Nb1 \ G.neighborFinset x₀).card ≤ Cov.card + Nb1.card := hCov
        let Pu := (Nb1.erase u₀).powersetCard 2
        let BadW := Pu.filter (fun U0 => ∃ w ∈ W.filter (fun w => ¬ G.Adj u₀ w), ∀ u ∈ U0, ¬ G.Adj u w)
        have hPu36 : 36 ≤ Pu.card := by
          rw [card_powersetCard, card_erase_of_mem hu₀Nb1]
          exact (show 36 = Nat.choose 9 2 by decide).le.trans (Nat.choose_le_choose 2 (by omega))
        have hBadY_card : ∀ y ∈ T, ¬ G.Adj u₀ y → (((Nb1.erase u₀) \ G.neighborFinset y).powersetCard 2).card ≤ 15 :=
          fun y hyT hno => by
            rw [card_powersetCard]
            have hu0_in : u₀ ∈ Nb1 \ G.neighborFinset y :=
              mem_sdiff.mpr ⟨hu₀Nb1, fun h => hno ((G.mem_neighborFinset y u₀).mp h).symm⟩
            have hss : (Nb1.erase u₀) \ G.neighborFinset y ⊆ (Nb1 \ G.neighborFinset y).erase u₀ := fun u hu =>
              mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hu).1).1,
                mem_sdiff.mpr ⟨(mem_erase.mp (mem_sdiff.mp hu).1).2, (mem_sdiff.mp hu).2⟩⟩
            have h1 := card_le_card hss; rw [card_erase_of_mem hu0_in] at h1
            have := hex8 y hyT
            exact (Nat.choose_le_choose 2 (by omega : ((Nb1.erase u₀) \ G.neighborFinset y).card ≤ 6)).trans (by decide)
        by_cases hRem3 : (insert z (T ∪ M)).card - Cov.card ≤ 3
        · exact hClose_Rem3 x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ hRem3
        · let RemT := (insert z (T ∪ M) \ Cov).filter (fun y => y ∈ T)
          have hRemT_lb : (insert z (T ∪ M)).card - Cov.card - 3 ≤ RemT.card := by
            have hsub : (insert z (T ∪ M) \ Cov) \ RemT ⊆ insert z M := fun v hv => by
              have hv1 := (mem_sdiff.mp (mem_sdiff.mp hv).1).1
              have hvnotT : v ∉ T := fun hT => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, hT⟩)
              rcases mem_insert.mp hv1 with rfl | hvTM
              · exact mem_insert_self _ _
              · rcases mem_union.mp hvTM with hT | hM
                · exact absurd hT hvnotT
                · exact mem_insert_of_mem hM
            have h1 := card_le_card hsub; have h2 := card_insert_le z M
            have hRT_sub : RemT ⊆ insert z (T ∪ M) \ Cov := filter_subset _ _
            rw [card_sdiff, inter_eq_left.mpr hRT_sub, card_sdiff, inter_eq_left.mpr hCov_sub] at h1; omega
          by_cases hRem4 : (insert z (T ∪ M)).card - Cov.card = 4
          · have hBadW_le : BadW.card ≤ 5 := (hBadPairs_le u₀ hu₀Nb1).trans (by omega)
            obtain ⟨y, hyRT⟩ := card_pos.mp (by omega : 0 < RemT.card)
            have hyRem := (mem_filter.mp hyRT).1; have hyT := (mem_filter.mp hyRT).2
            let BadY := if G.Adj u₀ y then ∅ else ((Nb1.erase u₀) \ G.neighborFinset y).powersetCard 2
            have hBadY_le : BadY.card ≤ 15 := by
              dsimp only [BadY]; split_ifs with h
              · simp
              · exact hBadY_card y hyT h
            have hBad_sub : BadW ∪ BadY ⊆ Pu := union_subset (filter_subset _ _) (by
              dsimp only [BadY]; split_ifs
              · exact empty_subset _
              · exact fun U0 hU0 => by obtain ⟨hs, hc⟩ := mem_powersetCard.mp hU0; exact mem_powersetCard.mpr ⟨hs.trans sdiff_subset, hc⟩)
            obtain ⟨U0, hU0⟩ := card_pos.mp (show 0 < (Pu \ (BadW ∪ BadY)).card by
              rw [card_sdiff, inter_eq_left.mpr hBad_sub]; have := card_union_le BadW BadY; omega)
            obtain ⟨hU0sub, hU0c⟩ := mem_powersetCard.mp (mem_sdiff.mp hU0).1
            refine hClose_D5 x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ U0 hU0sub hU0c (fun w hwW => by
              by_cases hwu : G.Adj u₀ w
              · exact ⟨u₀, mem_insert_self _ _, hwu⟩
              · by_contra hno; push Not at hno
                exact (mem_sdiff.mp hU0).2 (mem_union_left _ (mem_filter.mpr ⟨(mem_sdiff.mp hU0).1, w,
                  mem_filter.mpr ⟨hwW, hwu⟩, fun u hu => hno u (mem_insert_of_mem hu)⟩)))
              ⟨{y}, singleton_subset_iff.mpr hyRem, fun v hv => by
                rw [mem_singleton.mp hv]
                by_cases hu0y : G.Adj u₀ y
                · exact ⟨u₀, mem_insert_self _ _, hu0y⟩
                · by_contra hno; push Not at hno
                  have hmem : U0 ∈ BadY := by
                    dsimp only [BadY]; rw [if_neg hu0y]
                    exact mem_powersetCard.mpr ⟨fun u hu => mem_sdiff.mpr ⟨hU0sub hu,
                      fun hyu => hno u (mem_insert_of_mem hu) ((G.mem_neighborFinset y u).mp hyu).symm⟩, hU0c⟩
                  exact (mem_sdiff.mp hU0).2 (mem_union_right _ hmem),
                by rw [card_singleton]; dsimp only [Cov] at hRem4; omega⟩
          · -- `|Rem| = 5`, `W.card = 5`, `|BadW| ≤ 4`, `|RemT| ≥ 2`, `4 + 15 + 15 = 34 < 36`!
            have hRem5 : (insert z (T ∪ M)).card - Cov.card = 5 := by omega
            have hBadW_le : BadW.card ≤ 4 := (hBadPairs_le u₀ hu₀Nb1).trans (by omega)
            obtain ⟨S2, hS2sub, hS2c⟩ := exists_subset_card_eq (by omega : 2 ≤ RemT.card)
            obtain ⟨y₁, y₂, hne12, hS2eq⟩ := card_eq_two.mp hS2c
            have hy₁RT : y₁ ∈ RemT := hS2sub (hS2eq ▸ mem_insert_self _ _)
            have hy₂RT : y₂ ∈ RemT := hS2sub (hS2eq ▸ mem_insert_of_mem (mem_singleton_self _))
            let BadY1 := if G.Adj u₀ y₁ then ∅ else ((Nb1.erase u₀) \ G.neighborFinset y₁).powersetCard 2
            let BadY2 := if G.Adj u₀ y₂ then ∅ else ((Nb1.erase u₀) \ G.neighborFinset y₂).powersetCard 2
            have hBadY1_le : BadY1.card ≤ 15 := by
              dsimp only [BadY1]; split_ifs with h
              · simp
              · exact hBadY_card y₁ (mem_filter.mp hy₁RT).2 h
            have hBadY2_le : BadY2.card ≤ 15 := by
              dsimp only [BadY2]; split_ifs with h
              · simp
              · exact hBadY_card y₂ (mem_filter.mp hy₂RT).2 h
            have hBad_sub : BadW ∪ (BadY1 ∪ BadY2) ⊆ Pu := union_subset (filter_subset _ _) (union_subset
              (by dsimp only [BadY1]; split_ifs
                  · exact empty_subset _
                  · exact fun U0 hU0 => by obtain ⟨hs, hc⟩ := mem_powersetCard.mp hU0; exact mem_powersetCard.mpr ⟨hs.trans sdiff_subset, hc⟩)
              (by dsimp only [BadY2]; split_ifs
                  · exact empty_subset _
                  · exact fun U0 hU0 => by obtain ⟨hs, hc⟩ := mem_powersetCard.mp hU0; exact mem_powersetCard.mpr ⟨hs.trans sdiff_subset, hc⟩))
            obtain ⟨U0, hU0⟩ := card_pos.mp (show 0 < (Pu \ (BadW ∪ (BadY1 ∪ BadY2))).card by
              rw [card_sdiff, inter_eq_left.mpr hBad_sub]
              have h1 := card_union_le BadW (BadY1 ∪ BadY2); have h2 := card_union_le BadY1 BadY2; omega)
            obtain ⟨hU0sub, hU0c⟩ := mem_powersetCard.mp (mem_sdiff.mp hU0).1
            refine hClose_D5 x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ U0 hU0sub hU0c (fun w hwW => by
              by_cases hwu : G.Adj u₀ w
              · exact ⟨u₀, mem_insert_self _ _, hwu⟩
              · by_contra hno; push Not at hno
                exact (mem_sdiff.mp hU0).2 (mem_union_left _ (mem_filter.mpr ⟨(mem_sdiff.mp hU0).1, w,
                  mem_filter.mpr ⟨hwW, hwu⟩, fun u hu => hno u (mem_insert_of_mem hu)⟩)))
              ⟨{y₁, y₂}, insert_subset (mem_filter.mp hy₁RT).1 (singleton_subset_iff.mpr (mem_filter.mp hy₂RT).1),
                fun v hv => by
                  rcases mem_insert.mp hv with hv1 | hv'
                  · rw [hv1]
                    by_cases h1 : G.Adj u₀ y₁
                    · exact ⟨u₀, mem_insert_self _ _, h1⟩
                    · by_contra hno; push Not at hno
                      have hmem : U0 ∈ BadY1 := by
                        dsimp only [BadY1]; rw [if_neg h1]
                        exact mem_powersetCard.mpr ⟨fun u hu => mem_sdiff.mpr ⟨hU0sub hu,
                          fun hyu => hno u (mem_insert_of_mem hu) ((G.mem_neighborFinset y₁ u).mp hyu).symm⟩, hU0c⟩
                      exact (mem_sdiff.mp hU0).2 (mem_union_right _ (mem_union_left _ hmem))
                  · rw [mem_singleton.mp hv']
                    by_cases h2 : G.Adj u₀ y₂
                    · exact ⟨u₀, mem_insert_self _ _, h2⟩
                    · by_contra hno; push Not at hno
                      have hmem : U0 ∈ BadY2 := by
                        dsimp only [BadY2]; rw [if_neg h2]
                        exact mem_powersetCard.mpr ⟨fun u hu => mem_sdiff.mpr ⟨hU0sub hu,
                          fun hyu => hno u (mem_insert_of_mem hu) ((G.mem_neighborFinset y₂ u).mp hyu).symm⟩, hU0c⟩
                      exact (mem_sdiff.mp hU0).2 (mem_union_right _ (mem_union_right _ hmem)),
                by rw [card_pair hne12]; dsimp only [Cov] at hRem5; omega⟩

/-- **Complete Hoa Window Closure for `s = 10`, EVERY `(Δ, a)` with `5 ≤ Δ ≤ 9` (0 sorry)**:
    Takes `(hW5_93 : Δ = 9 → S_W.card - 9 = 3 → 5 ≤ W.card)` and dispatches to
    `delZ_hoa_branchI_10_9_3`, `delZ_hoa_branchII_10_special`, `split10_cert1_ne`, `split10_cert2_ne`,
    `delZ_hoa_e_cancellation_split`, and the Branch I `(a=1, Δ∈{8,9}) / (a=2) / (8,3)` closures. -/
theorem delZ_absurd_of_hoa_window_s10 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ : ℕ}
    (hΔ5 : 5 ≤ Δ) (hΔ9 : Δ ≤ 9) (hn : Fintype.card V = 2 * 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 10 ≤ G.degree v) (hLs : Ls G < 2 * (10 : ℝ))
    (W S_W : Finset V) (hW_ne : W.Nonempty) (hdisj : Disjoint W S_W)
    (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_lb : 10 + 3 ≤ W.card + Δ) (hSW_ub : 2 * S_W.card + 4 ≤ 2 * 10 + Δ)
    (hW5_93 : Δ = 9 → S_W.card - 9 = 3 → 5 ≤ W.card) : False := by
  classical
  have hSW_lo : 9 ≤ S_W.card := by
    obtain ⟨w₀, hw₀⟩ := hW_ne
    have h1 := Finset.card_le_card (hW_nbr w₀ hw₀)
    have h2 := hrest w₀ (fun h => hzW (h ▸ hw₀))
    rw [← G.card_neighborFinset_eq_degree] at h2
    by_cases hz : z ∈ G.neighborFinset w₀
    · have := Finset.card_erase_of_mem hz; omega
    · rw [Finset.erase_eq_of_notMem hz] at h1; omega
  set a := S_W.card - 9 with ha_def
  have ha : 2 * a + 2 ≤ Δ := by omega
  by_cases hBrI : ∃ b₁ ∈ W, ¬ G.Adj b₁ z
  · obtain ⟨b₁, hb₁W, hb₁_notz⟩ := hBrI
    have ha1 : 1 ≤ a := by
      have hsub : G.neighborFinset b₁ ⊆ S_W := fun u hu =>
        hW_nbr b₁ hb₁W (mem_erase.mpr ⟨fun h => hb₁_notz (h ▸ (G.mem_neighborFinset b₁ u).mp hu), hu⟩)
      have h1 := card_le_card hsub; rw [G.card_neighborFinset_eq_degree] at h1
      have h2 := hrest b₁ (fun h => hzW (h ▸ hb₁W)); omega
    have ha_cases : a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases ha_cases with ha1_eq | ha2_eq | ha3_eq
    · by_cases hΔ7 : Δ ≤ 7
      · have hcert1 : (∃ b₁ ∈ W, ¬ G.Adj b₁ z) → SplitCert1 10 Δ a := fun _ ha1' =>
          split10_cert1_ne hΔ5 hΔ9 ha ha1' (by omega) ha1'
        have hcert2 : SplitCert2 10 Δ a := split10_cert2_ne hΔ5 hΔ9 ha (by omega)
        have hLs2 : (2 * (10 : ℕ) : ℝ) ≤ Ls G :=
          delZ_hoa_e_cancellation_split G hConn z (by omega) (by omega) (by omega) hrest hn
            W S_W hW_ne hdisj hzW hzSW hW_nbr hW_lb hSW_ub (by omega) hcert1 hcert2
        norm_num at hLs2; linarith
      · have h20 := delZ_hoa_branchI_10_a1_89 G hConn z (by omega : Δ = 8 ∨ Δ = 9) hrest (by omega)
          W S_W hdisj hzW hzSW hW_nbr (by omega) (by omega) b₁ hb₁W hb₁_notz
        linarith
    · have h20 := delZ_hoa_branchI_10_a2 G hConn z (by omega) hΔ9 hrest (by omega)
        W S_W hdisj hzW hzSW hW_nbr (by omega) (by omega) b₁ hb₁W hb₁_notz
      linarith
    · by_cases hΔ8 : Δ = 8
      · subst hΔ8
        have h20 := delZ_hoa_branchI_10_8_3 G hConn z hrest (by omega)
          W S_W hdisj hzW hzSW hW_nbr (by omega) (by omega) b₁ hb₁W hb₁_notz
        linarith
      · have hΔ9' : Δ = 9 := by omega
        subst hΔ9'
        have h20 := delZ_hoa_branchI_10_9_3 G hConn z hrest (by omega)
          W S_W hdisj hzW hzSW hW_nbr (hW5_93 rfl ha3_eq) (by omega) b₁ hb₁W hb₁_notz
        linarith
  · push Not at hBrI
    by_cases hspec : (Δ = 7 ∧ a = 2) ∨ (Δ = 8 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨
        (Δ = 9 ∧ (a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3))
    · have h20 := delZ_hoa_branchII_10_special G hConn z hspec hrest (by omega) W S_W hW_ne hdisj hzW hzSW
        hW_nbr (by omega) (fun h9 h3 => hW5_93 h9 (by omega)) (by omega) hBrI
      linarith
    · have hcert1 : (∃ b₁ ∈ W, ¬ G.Adj b₁ z) → SplitCert1 10 Δ a := fun ⟨b₁, hb₁, hnz⟩ =>
        absurd (hBrI b₁ hb₁) hnz
      have hcert2 : SplitCert2 10 Δ a := split10_cert2_ne hΔ5 hΔ9 ha hspec
      have hLs2 : (2 * (10 : ℕ) : ℝ) ≤ Ls G :=
        delZ_hoa_e_cancellation_split G hConn z (by omega) (by omega) (by omega) hrest hn
          W S_W hW_ne hdisj hzW hzSW hW_nbr hW_lb hSW_ub (by omega) hcert1 hcert2
      norm_num at hLs2; linarith

/-! ### Section 3: `delZ_close_s10_of_sigma3` and End-to-End `s = 10` Theorems -/

/-- Exact degree relation in `G' = G.induce {v | v ≠ z}`: if `G.degree v ≥ 10` and `G'.degree v < 10`,
    then `G.Adj z v` and `G.degree v = 10` (i.e. `v ∈ L`). -/
private lemma delZ_deg_lt10_mem_L (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (hrest : ∀ v : V, v ≠ z → 10 ≤ G.degree v)
    (v : ({v : V | v ≠ z} : Set V))
    (hlt : (G.induce {v : V | v ≠ z}).degree v < 10) :
    G.Adj z v.1 ∧ G.degree v.1 = 10 := by
  let G' := G.induce {v : V | v ≠ z}
  have h1 := hrest v.1 v.2
  rw [← G.card_neighborFinset_eq_degree] at h1
  change G'.degree v < 10 at hlt
  rw [← G'.card_neighborFinset_eq_degree] at hlt
  have heq : (G'.neighborFinset v).image Subtype.val = (G.neighborFinset v.1).erase z := by
    ext w; simp only [Finset.mem_image, G'.mem_neighborFinset, Finset.mem_erase, G.mem_neighborFinset]
    refine ⟨fun ⟨u, hu, hwu⟩ => ⟨hwu ▸ u.2, hwu ▸ hu⟩, fun ⟨hwz, hvw⟩ => ⟨⟨w, hwz⟩, hvw, rfl⟩⟩
  have hcard : (G'.neighborFinset v).card = ((G.neighborFinset v.1).erase z).card := by
    rw [← heq, Finset.card_image_of_injective _ Subtype.val_injective]
  by_cases hz : z ∈ G.neighborFinset v.1
  · rw [Finset.card_erase_of_mem hz] at hcard
    exact ⟨((G.mem_neighborFinset v.1 z).mp hz).symm, by rw [← G.card_neighborFinset_eq_degree]; omega⟩
  · rw [Finset.erase_eq_of_notMem hz] at hcard; omega

/-- **Closure of `s = 10, δ(G) < 10, n ≥ 25`** whenever EITHER:
    - `n ≤ 28` (`Δ ≤ 8`, unconditional `σ₃ = 27`), OR
    - `¬ IsOneTough (G - z)` (unconditional for ALL `n ≥ 25`, including `n = 29`!), OR
    - `α(G'[L]) ≤ 2` (where `L = {v | v ≠ z ∧ G.Adj z v ∧ G.degree v = 10}`, giving `σ₃ = 28`!). -/
theorem delZ_close_s10_of_sigma3 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 10 ≤ G.degree v)
    (hdz : G.degree z < 10) (hn5 : 2 * 10 + 5 ≤ Fintype.card V) (hLs : Ls G < 2 * (10 : ℝ))
    (hcond : Fintype.card V ≤ 28 ∨
      ¬ IsOneTough (G.induce {v : V | v ≠ z}) ∨
      (∀ x y w : V, x ≠ z → y ≠ z → w ≠ z →
        x ≠ y → x ≠ w → y ≠ w →
        G.Adj z x → G.Adj z y → G.Adj z w →
        G.degree x = 10 → G.degree y = 10 → G.degree w = 10 →
        G.Adj x y ∨ G.Adj x w ∨ G.Adj y w)) :
    IsTraceable G := by
  classical
  have hn29 : Fintype.card V ≤ 29 := delZ_card_le_29_of_s10 G hConn z hrest hLs
  set Δ := Fintype.card V - 2 * 10
  have hΔ5 : 5 ≤ Δ := by omega
  have hΔ9 : Δ ≤ 9 := by omega
  have hn : Fintype.card V = 2 * 10 + Δ := by omega
  by_cases htough : IsOneTough (G.induce {v : V | v ≠ z})
  · by_contra hnotT
    have hcardV' : Fintype.card ({v : V | v ≠ z} : Set V) = 2 * 10 + Δ - 1 := by
      rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp),
          Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]; omega
    by_cases hΔ8 : Δ ≤ 8
    · have hminG' := delZ_degree_ge G z hrest
      obtain ⟨W, S_W, hWne, hdisj, hzW, hzSW, hW_nbr, hW_lb, _, hSW_ub⟩ :=
        delZ_hoa_window_extract_of_sigma3 G hConn z (s := 10) (Δ := Δ) (σ₃ := 27)
          (by omega) (by omega) hrest hn htough hnotT (by omega) (by omega)
          (fun x y w _ _ _ _ _ _ => by have := hminG' x; have := hminG' y; have := hminG' w; omega)
      exact delZ_absurd_of_hoa_window_s10 G hConn z hΔ5 hΔ9 hn hrest hLs W S_W hWne hdisj hzW hzSW
        hW_nbr hW_lb hSW_ub (fun h9 _ => by omega)
    · have hΔeq9 : Δ = 9 := by omega
      have hα2 : ∀ x y w : V, x ≠ z → y ≠ z → w ≠ z →
          x ≠ y → x ≠ w → y ≠ w →
          G.Adj z x → G.Adj z y → G.Adj z w →
          G.degree x = 10 → G.degree y = 10 → G.degree w = 10 →
          G.Adj x y ∨ G.Adj x w ∨ G.Adj y w := by
        rcases hcond with h28 | hnt | hα
        · omega
        · exact absurd htough hnt
        · exact hα
      have hminG' := delZ_degree_ge G z hrest
      have hsigma3_28 : ∀ x y w : ({v : V | v ≠ z} : Set V), x ≠ y → x ≠ w → y ≠ w →
          ¬ (G.induce {v : V | v ≠ z}).Adj x y →
          ¬ (G.induce {v : V | v ≠ z}).Adj x w →
          ¬ (G.induce {v : V | v ≠ z}).Adj y w →
          28 ≤ (G.induce {v : V | v ≠ z}).degree x +
               (G.induce {v : V | v ≠ z}).degree y +
               (G.induce {v : V | v ≠ z}).degree w := by
        intro x y w hxy hxw hyw hna1 hna2 hna3
        have hx := hminG' x; have hy := hminG' y; have hw := hminG' w
        by_contra hlt
        have hx9 : (G.induce {v : V | v ≠ z}).degree x < 10 := by omega
        have hy9 : (G.induce {v : V | v ≠ z}).degree y < 10 := by omega
        have hw9 : (G.induce {v : V | v ≠ z}).degree w < 10 := by omega
        obtain ⟨hxz, hdx⟩ := delZ_deg_lt10_mem_L G z hrest x hx9
        obtain ⟨hyz, hdy⟩ := delZ_deg_lt10_mem_L G z hrest y hy9
        obtain ⟨hwz, hdw⟩ := delZ_deg_lt10_mem_L G z hrest w hw9
        rcases hα2 x.1 y.1 w.1 x.2 y.2 w.2
            (fun h => hxy (Subtype.ext h)) (fun h => hxw (Subtype.ext h)) (fun h => hyw (Subtype.ext h))
            hxz hyz hwz hdx hdy hdw with h1 | h2 | h3
        · exact hna1 h1
        · exact hna2 h2
        · exact hna3 h3
      obtain ⟨W, S_W, hWne, hdisj, hzW, hzSW, hW_nbr, hW_lb, hW_sig, hSW_ub⟩ :=
        delZ_hoa_window_extract_of_sigma3 G hConn z (s := 10) (Δ := Δ) (σ₃ := 28)
          (by omega) (by omega) hrest hn htough hnotT (by omega) (by omega) hsigma3_28
      exact delZ_absurd_of_hoa_window_s10 G hConn z hΔ5 hΔ9 hn hrest hLs W S_W hWne hdisj hzW hzSW
        hW_nbr hW_lb hSW_ub (fun _ _ => by omega)
  · -- Non-1-tough `G - z`: unconditional for ALL `25 ≤ n ≤ 29` (`5 ≤ Δ ≤ 9`)!
    unfold IsOneTough at htough; push Not at htough
    obtain ⟨S', hS'_ne, f', hf', hno'⟩ := htough
    let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hScard_eq : S.card = S'.card := Finset.card_map _
    have hzS : z ∉ S := fun h => by obtain ⟨x, _, hx⟩ := mem_map.mp h; exact x.2 hx
    have hS_ne : S.Nonempty := ⟨Subtype.val hS'_ne.choose, mem_map.mpr ⟨hS'_ne.choose, hS'_ne.choose_spec, rfl⟩⟩
    let f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1) := fun w =>
      Fin.cast (by omega) (f' ⟨⟨w.1, w.2.1⟩, fun hm => w.2.2 (mem_map.mpr ⟨⟨w.1, w.2.1⟩, hm, rfl⟩)⟩)
    have hf : Function.Surjective f := fun i => by
      obtain ⟨⟨⟨w, hwz⟩, hwS'⟩, hfw⟩ := hf' (Fin.cast (by omega) i)
      have hwS : w ∉ S := fun hm => by
        obtain ⟨x, hx, hxw⟩ := mem_map.mp hm
        have hxw' : x = ⟨w, hwz⟩ := Subtype.ext hxw; rw [hxw'] at hx; exact hwS' hx
      refine ⟨⟨w, hwz, hwS⟩, ?_⟩
      dsimp only [f]
      have : f' ⟨⟨w, hwz⟩, fun hm => hwS (mem_map.mpr ⟨⟨w, hwz⟩, hm, rfl⟩)⟩ = Fin.cast (by omega) i := hfw
      rw [this]; exact Fin.ext (by simp)
    have hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v := fun u v huv => by
      dsimp only [f]; congr 1
      exact hno' ⟨⟨u.1, u.2.1⟩, fun hm => u.2.2 (mem_map.mpr ⟨⟨u.1, u.2.1⟩, hm, rfl⟩)⟩
        ⟨⟨v.1, v.2.1⟩, fun hm => v.2.2 (mem_map.mpr ⟨⟨v.1, v.2.1⟩, hm, rfl⟩)⟩ huv
    by_cases hk1 : S.card = 1
    · have hf2 : Function.Surjective (fun w : {w : V // w ≠ z ∧ w ∉ S} => Fin.cast (by omega : S.card + 1 = 2) (f w)) := fun i => by
        obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : 2 = S.card + 1) i)
        exact ⟨w, Fin.ext (by simpa using congrArg Fin.val hw)⟩
      have hno2 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 →
          Fin.cast (by omega : S.card + 1 = 2) (f u) = Fin.cast (by omega : S.card + 1 = 2) (f v) := fun u v huv => by rw [hno u v huv]
      exact delZ_k1_close_s10 G hConn z (s := 10) (by omega) hΔ5 (by omega)
        (fun a1 a2 hsum hmid => ineq_I6_s10 hΔ5 hΔ9 hsum (by intro ⟨h9, h7⟩; have := (hmid (by omega)).2; omega))
        (fun a1 d1 ha4 ha_hi hd1 hd1_le => ineq_I7b_s10 hΔ9 ha4 ha_hi hd1 hd1_le)
        (fun hΔ79 u huz C0 C1 hC0ne hC1ne hsmall hz0 hz1 hu0 hu1 hdisj hpart hno01 => by
          rcases hsmall with hC0le | hC1le
          · have h20 := delZ_k1_extreme_s10 G hConn z u huz (by omega : Δ = 7 ∨ Δ = 8 ∨ Δ = 9) (by omega) hrest
              C1 C0 hC1ne hC0ne hC0le hz1 hz0 hu1 hu0 hdisj.symm
              (fun v => by rcases hpart v with h | h | h | h <;> tauto) (fun x hx y hy hxy => hno01 y hy x hx hxy.symm)
            norm_num; linarith
          · have h20 := delZ_k1_extreme_s10 G hConn z u huz (by omega : Δ = 7 ∨ Δ = 8 ∨ Δ = 9) (by omega) hrest
              C0 C1 hC0ne hC1ne hC1le hz0 hz1 hu0 hu1 hdisj hpart hno01
            norm_num; linarith)
        hn hrest (by norm_num; linarith) S hzS hk1 (fun w => Fin.cast (by omega : S.card + 1 = 2) (f w)) hf2 hno2
    · by_cases hk_mid : S.card ≤ 10 - 2
      · exfalso
        exact delZ_k_mid_close_le_3s_sub1 G hConn z (s := 10) (by omega) hrest (by omega)
          (by norm_num; linarith) S hzS (by have := hS_ne.card_pos; omega) hk_mid f hf hno
      · by_cases hk_a0 : S.card = 9
        · exfalso
          let f0 : {w : V // w ≠ z ∧ w ∉ S} → Fin 10 := fun w => Fin.cast (by omega) (f w)
          have hf0 : Function.Surjective f0 := fun i => by
            obtain ⟨w, hw⟩ := hf (Fin.cast (by omega) i)
            exact ⟨w, by dsimp only [f0]; rw [hw]; exact Fin.ext (by simp)⟩
          have hno0 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f0 u = f0 v := fun u v huv => by
            dsimp only [f0]; rw [hno u v huv]
          have hls := delZ_k_a0_close_s10 G hConn z hΔ5 hΔ9 hn hrest S hzS hk_a0 f0 hf0 hno0
          linarith
        · exfalso
          by_cases h73 : Δ = 7 ∧ S.card = 12
          · obtain ⟨hΔ7, hS12⟩ := h73
            let f13 : {w : V // w ≠ z ∧ w ∉ S} → Fin 13 := fun w => Fin.cast (by omega) (f w)
            have hf13 : Function.Surjective f13 := fun i => by
              obtain ⟨w, hw⟩ := hf (Fin.cast (by omega) i)
              exact ⟨w, by dsimp only [f13]; rw [hw]; exact Fin.ext (by simp)⟩
            have hno13 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f13 u = f13 v := fun u v huv => by
              dsimp only [f13]; rw [hno u v huv]
            have hls := delZ_s10_d7_a3_close G hConn z (by omega) hrest S hzS hS12 f13 hf13 hno13
            linarith
          · by_cases h94 : Δ = 9 ∧ S.card = 13
            · obtain ⟨hΔ9', hS13⟩ := h94
              let f14 : {w : V // w ≠ z ∧ w ∉ S} → Fin 14 := fun w => Fin.cast (by omega) (f w)
              have hf14 : Function.Surjective f14 := fun i => by
                obtain ⟨w, hw⟩ := hf (Fin.cast (by omega) i)
                exact ⟨w, by dsimp only [f14]; rw [hw]; exact Fin.ext (by simp)⟩
              have hno14 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f14 u = f14 v := fun u v huv => by
                dsimp only [f14]; rw [hno u v huv]
              have hls := delZ_s10_d9_a4_close G hConn z (by omega) hrest S hzS hS13 f14 hf14 hno14
              linarith
            · by_cases hΔ9' : Δ = 9
              · -- `Δ = 9, S.card ∈ {10, 11, 12}` (`a ∈ {1, 2, 3}`, `2a + 2 ≤ 9`): build singleton window `W1` directly
                -- (`W1.card ≥ 1 + 3a`, so `a = 3 ⇒ W1.card ≥ 10 ≥ 5`!) and call `delZ_absurd_of_hoa_window_s10`!
                let fib : Fin (S.card + 1) → Finset V := fun i =>
                  Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
                have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (S.card + 1))) fib := fun i _ j _ hij =>
                  Finset.disjoint_left.mpr fun w h1 h2 => by
                    obtain ⟨_, e1⟩ := (mem_filter.mp h1).2; obtain ⟨_, e2⟩ := (mem_filter.mp h2).2
                    exact hij (e1.symm.trans e2)
                have hfib_ne : ∀ i, 1 ≤ (fib i).card := fun i => by
                  obtain ⟨u, hu⟩ := hf i; exact card_pos.mpr ⟨u.1, mem_filter.mpr ⟨mem_univ u.1, u.2, hu⟩⟩
                have hun : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
                  ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
                  by_cases hwz : w = z; · exact Or.inr (Or.inl hwz)
                  by_cases hwS : w ∈ S; · exact Or.inr (Or.inr hwS)
                  exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
                have hdj : Disjoint (Finset.univ.biUnion fib) (insert z S) := Finset.disjoint_left.mpr fun w h1 h2 => by
                  obtain ⟨_, _, hwf⟩ := mem_biUnion.mp h1; obtain ⟨⟨hwz, hwS⟩, _⟩ := (mem_filter.mp hwf).2
                  rcases mem_insert.mp h2 with rfl | hS
                  · exact hwz rfl
                  · exact hwS hS
                have hsum_fib : ∑ i : Fin (S.card + 1), (fib i).card = 28 - S.card := by
                  have h := congrArg Finset.card hun
                  rw [card_union_of_disjoint hdj, card_biUnion hfib_disj, card_insert_of_notMem hzS, card_univ] at h; omega
                have hSc_le12 : S.card ≤ 12 := by
                  have hlb : S.card + 1 ≤ ∑ i : Fin (S.card + 1), (fib i).card := by
                    calc S.card + 1 = ∑ _i : Fin (S.card + 1), 1 := by simp
                      _ ≤ ∑ i : Fin (S.card + 1), (fib i).card := sum_le_sum fun i _ => hfib_ne i
                  omega
                let I1 := Finset.univ.filter (fun i : Fin (S.card + 1) => (fib i).card = 1)
                let I2 := Finset.univ.filter (fun i : Fin (S.card + 1) => 2 ≤ (fib i).card)
                have hI_disj : Disjoint I1 I2 := Finset.disjoint_left.mpr fun i h1 h2 => by
                  simp only [I1, I2, mem_filter] at h1 h2; omega
                have hI_un : I1 ∪ I2 = Finset.univ := by
                  ext i; simp only [mem_union, I1, I2, mem_filter, mem_univ, true_and, iff_true]; have := hfib_ne i; omega
                have hI_part : I1.card + I2.card = S.card + 1 := by
                  have h := congrArg Finset.card hI_un
                  rw [card_union_of_disjoint hI_disj, card_univ, Fintype.card_fin] at h; omega
                let W1 := I1.biUnion fib
                have hW1_card : W1.card = I1.card := by
                  rw [card_biUnion (hfib_disj.subset (subset_univ _))]
                  calc ∑ i ∈ I1, (fib i).card = ∑ _i ∈ I1, 1 := sum_congr rfl fun i hi => (mem_filter.mp hi).2
                    _ = I1.card := by simp
                have hR_ge : 2 * I2.card ≤ (I2.biUnion fib).card := by
                  rw [card_biUnion (hfib_disj.subset (subset_univ _))]
                  calc 2 * I2.card = ∑ _i ∈ I2, 2 := by simp [Nat.mul_comm]
                    _ ≤ ∑ i ∈ I2, (fib i).card := sum_le_sum fun i hi => (mem_filter.mp hi).2
                have hW1_R : W1.card + (I2.biUnion fib).card = 28 - S.card := by
                  rw [card_biUnion (hfib_disj.subset (subset_univ _)), card_biUnion (hfib_disj.subset (subset_univ _)),
                      ← sum_union hI_disj, hI_un]; exact hsum_fib
                have hW1_lb : 3 * S.card - 26 ≤ W1.card := by omega
                have hzW1 : z ∉ W1 := fun h => by
                  obtain ⟨_, _, hw⟩ := mem_biUnion.mp h; exact (mem_filter.mp hw).2.1.1 rfl
                have hdisj_W1S : Disjoint W1 S := Finset.disjoint_left.mpr fun w hw hS => by
                  obtain ⟨_, _, hwf⟩ := mem_biUnion.mp hw; exact (mem_filter.mp hwf).2.1.2 hS
                have hW1_N : ∀ w ∈ W1, (G.neighborFinset w).erase z ⊆ S := fun w hw u hu => by
                  have huz := (mem_erase.mp hu).1; have hwu := (G.mem_neighborFinset w u).mp (mem_erase.mp hu).2
                  obtain ⟨i, hi1, hwi⟩ := mem_biUnion.mp hw
                  have hfi1 : (fib i).card = 1 := (mem_filter.mp hi1).2
                  obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hwi).2
                  by_contra huS
                  have hui : u ∈ fib i := mem_filter.mpr ⟨mem_univ u, ⟨huz, huS⟩, (hno ⟨w, hwz, hwS⟩ ⟨u, huz, huS⟩ hwu).symm.trans hfw⟩
                  have := card_le_card (insert_subset hwi (singleton_subset_iff.mpr hui))
                  rw [card_pair hwu.ne] at this; omega
                exact delZ_absurd_of_hoa_window_s10 G hConn z hΔ5 hΔ9 hn hrest hLs W1 S
                  (card_pos.mp (by omega)) hdisj_W1S hzW1 hzS hW1_N (by omega) (by omega) (fun _ h3 => by omega)
              · -- `Δ ≤ 8` (and not `(7, 12)`): `delZ_k_ge_s_close_s10` works directly!
                have ha1 : 1 ≤ S.card - 9 := by omega
                have hSc : S.card = 10 - 1 + (S.card - 9) := by omega
                exact delZ_k_ge_s_close_s10 G hConn z (s := 10) (by omega) hΔ5 (by omega)
                  (fun heven ha3 => by
                    by_cases h3 : S.card - 9 = 3
                    · rw [h3]; decide
                    · have h4 : S.card - 9 = 4 := by omega
                      rw [h4]; decide)
                  (fun hodd ha3 => by omega)
                  (fun W S_W hW_ne hdisj hzW hzSW hW_nbr hW_lb hSW_ub =>
                    delZ_absurd_of_hoa_window_s10 G hConn z hΔ5 hΔ9 hn hrest hLs W S_W hW_ne hdisj hzW hzSW
                      hW_nbr hW_lb hSW_ub (fun h9 _ => by omega))
                  (a := S.card - 9) ha1 hn hrest hdz (by norm_num; linarith) S hzS hSc f hf hno

/-- **WOWII #190 for `s = secondSmallestDegree G = 10` and `|V| ≤ 28`, unconditional (0 sorry).** -/
theorem conjecture190_s10_of_le_28 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs10 : secondSmallestDegree G = 10)
    (hn28 : Fintype.card V ≤ 28)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) : IsTraceable G := by
  classical
  have hLs : Ls G < 2 * (10 : ℝ) := by rw [hs10] at hG; norm_num at hG; linarith
  rcases branch_split_of_secondSmallestDegree G with hmin | ⟨z, hdz, hrest⟩
  · rw [hs10] at hmin
    exact theoremA_s_ge_5 G hConn (s := 10) (by omega) hmin (by norm_num; linarith)
  · rw [hs10] at hdz hrest
    by_cases hn20 : Fintype.card V ≤ 2 * 10
    · exact isTraceable_of_card_le_two_s G hConn hs10 hn20
    · by_cases hn5 : 2 * 10 + 5 ≤ Fintype.card V
      · exact delZ_close_s10_of_sigma3 G hConn z hrest hdz hn5 hLs (Or.inl hn28)
      · exact delZ_close_2s1_to_2s4_uncond_s10 G hConn z (s := 10) (by omega) hrest hdz
          (by omega) (by omega) (by norm_num; linarith)

/-- **WOWII #190 for `s = secondSmallestDegree G = 10`, end to end except the single
    `(n = 29, δ < 10, IsOneTough (G - z), α(G'[L]) ≥ 3)` residual (0 sorry).** -/
theorem conjecture190_s10_except_d9_alpha3 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs10 : secondSmallestDegree G = 10)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ))
    (hres : ∀ z : V, G.degree z < 10 → (∀ v : V, v ≠ z → 10 ≤ G.degree v) →
      Fintype.card V = 29 → IsOneTough (G.induce {v : V | v ≠ z}) →
      ∀ x y w : V, x ≠ z → y ≠ z → w ≠ z →
        x ≠ y → x ≠ w → y ≠ w →
        G.Adj z x → G.Adj z y → G.Adj z w →
        G.degree x = 10 → G.degree y = 10 → G.degree w = 10 →
        G.Adj x y ∨ G.Adj x w ∨ G.Adj y w) :
    IsTraceable G := by
  classical
  have hLs : Ls G < 2 * (10 : ℝ) := by rw [hs10] at hG; norm_num at hG; linarith
  rcases branch_split_of_secondSmallestDegree G with hmin | ⟨z, hdz, hrest⟩
  · rw [hs10] at hmin
    exact theoremA_s_ge_5 G hConn (s := 10) (by omega) hmin (by norm_num; linarith)
  · rw [hs10] at hdz hrest
    by_cases hn20 : Fintype.card V ≤ 2 * 10
    · exact isTraceable_of_card_le_two_s G hConn hs10 hn20
    · by_cases hn5 : 2 * 10 + 5 ≤ Fintype.card V
      · have hn29 : Fintype.card V ≤ 29 := delZ_card_le_29_of_s10 G hConn z hrest hLs
        by_cases hn28 : Fintype.card V ≤ 28
        · exact delZ_close_s10_of_sigma3 G hConn z hrest hdz hn5 hLs (Or.inl hn28)
        · by_cases htough : IsOneTough (G.induce {v : V | v ≠ z})
          · exact delZ_close_s10_of_sigma3 G hConn z hrest hdz hn5 hLs
              (Or.inr (Or.inr (hres z hdz hrest (by omega) htough)))
          · exact delZ_close_s10_of_sigma3 G hConn z hrest hdz hn5 hLs (Or.inr (Or.inl htough))
      · exact delZ_close_2s1_to_2s4_uncond_s10 G hConn z (s := 10) (by omega) hrest hdz
          (by omega) (by omega) (by norm_num; linarith)

/-- **Unconditional non-1-tough closure for `s = 10, δ(G) < 10, n ≥ 25` (`5 ≤ Δ ≤ 9`, 0 sorry).** -/
theorem delZ_close_s10_nonOneTough [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 10 ≤ G.degree v)
    (hdz : G.degree z < 10) (hn5 : 2 * 10 + 5 ≤ Fintype.card V)
    (hLs : Ls G < 2 * (10 : ℝ))
    (hnotTough : ¬ IsOneTough (G.induce {v : V | v ≠ z})) :
    IsTraceable G :=
  delZ_close_s10_of_sigma3 G hConn z hrest hdz hn5 hLs (Or.inr (Or.inl hnotTough))

/-- **WOWII #190 for `s = secondSmallestDegree G = 10` and `|V| ≠ 29` (ALL `n ≤ 28` and ALL `n ≥ 30`, unconditional, 0 sorry).** -/
theorem conjecture190_s10_of_ne_29 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs10 : secondSmallestDegree G = 10)
    (hne29 : Fintype.card V ≠ 29)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) : IsTraceable G :=
  conjecture190_s10_except_d9_alpha3 G hConn hs10 hG
    (fun _ _ _ h29 => absurd h29 hne29)

/-- Low-degree neighbors of `z` in `G` at `s = 10`: `{v ≠ z | z ~ v ∧ deg_G(v) = 10}`,
    i.e., precisely the vertices of `G - z` whose degree drops to `9`. -/
def L_s10 (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) : Finset V :=
  Finset.univ.filter (fun v : V => v ≠ z ∧ G.Adj z v ∧ G.degree v = 10)

/-- **WOWII #190 for `s = 10`, end to end except `(n = 29, δ < 10, IsOneTough (G - z), ∃ indep triple T ⊆ L_s10 G z)` (0 sorry).** -/
theorem conjecture190_s10_of_not_d9_1tough_alpha3 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs10 : secondSmallestDegree G = 10)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ))
    (hno_alpha3 : ∀ z : V, G.degree z < 10 → (∀ v : V, v ≠ z → 10 ≤ G.degree v) →
      Fintype.card V = 29 → IsOneTough (G.induce {v : V | v ≠ z}) →
      ¬ ∃ T : Finset V, T ⊆ L_s10 G z ∧ T.card = 3 ∧ ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) :
    IsTraceable G :=
  conjecture190_s10_except_d9_alpha3 G hConn hs10 hG
    (fun z hdz hrest hn29 htough x y w hxz hyz hwz hxy hxw hyw hadjx hadjy hadjw hdx hdy hdw => by
      by_contra hno
      push Not at hno
      obtain ⟨h1, h2, h3⟩ := hno
      apply hno_alpha3 z hdz hrest hn29 htough
      refine ⟨{x, y, w}, ?_, ?_, ?_⟩
      · intro v hv
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, hxz, hadjx, hdx⟩
        · exact mem_filter.mpr ⟨mem_univ _, hyz, hadjy, hdy⟩
        · exact mem_filter.mpr ⟨mem_univ _, hwz, hadjw, hdw⟩
      · rw [card_insert_of_notMem (by simp [hxy, hxw]), card_pair hyw]
      · intro a ha b hb
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact G.loopless.irrefl _
        · exact h1
        · exact h2
        · exact fun h => h1 h.symm
        · exact G.loopless.irrefl _
        · exact h3
        · exact fun h => h2 h.symm
        · exact fun h => h3 h.symm
        · exact G.loopless.irrefl _)

end WOWII190
