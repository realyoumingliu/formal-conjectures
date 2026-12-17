import WOWII190.TheoremA_S3_N12
import WOWII190.TheoremA_S3_N12_L9Data

/-!
# `TheoremA_S3_N12_Part2.lean` — 2-connected cubic 12-vertex graphs are traceable (0 sorry)

Proves `cubic12_two_conn_traceable`: every 2-connected cubic 12-vertex graph `G` is traceable,
by ruling out every possible longest-cycle length `ℓ`:
- `ℓ ≤ 5`: unified K4 (`L2'` insertion) + K7 (2-connectedness cut-vertex criterion) + cycle independence;
- `ℓ ∈ {6, 7}`: unified zero-witness closure via K4 + 2-connectedness (`|K| ≤ 2 ⟹ d_C ≥ 2 ⟹ 8 ≤ ℓ`);
- `ℓ = 8`: zero-witness closure via K4 + `Fin 4` graph pattern lemma (`decide`, 64 cases);
- `ℓ = 9`: `e(R) = 0` via K4 + `l9Data` 132 Hamiltonian witnesses (`TheoremA_S3_N12_L9Data`, `decide`);
- `ℓ ≥ 10`: `TheoremA_S3_N12.nontraceable_no_cycle_ge_10`.

Also preserves all previously exported lemmas (`nextIdx_ne_prevIdx`, `dC_add_dR_eq_three`,
`nbr_out_card_le_one`, `cycDistU`, `kernel_l678`).
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `nextIdx i ≠ prevIdx i` whenever `3 ≤ ℓ`. -/
lemma nextIdx_ne_prevIdx {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (i : Fin ℓ) : nextIdx i ≠ prevIdx i := by
  intro h
  have hval : (i.1 + 1) % ℓ = (i.1 + (ℓ - 1)) % ℓ := by
    dsimp [nextIdx, prevIdx] at h
    exact congrArg Fin.val h
  have hi : i.1 < ℓ := i.2
  have hℓ2 : 2 ≤ ℓ := by omega
  by_cases h1 : i.1 + 1 = ℓ
  · rw [h1, Nat.mod_self] at hval
    have hiℓ : i.1 = ℓ - 1 := by omega
    have hmod2 : (i.1 + (ℓ - 1)) % ℓ = ℓ - 2 := by
      rw [hiℓ, show ℓ - 1 + (ℓ - 1) = (ℓ - 2) + ℓ by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    rw [hmod2] at hval
    omega
  · have h1lt : i.1 + 1 < ℓ := by omega
    rw [Nat.mod_eq_of_lt h1lt] at hval
    have hrewrite : i.1 + (ℓ - 1) = (i.1 + 1) + (ℓ - 2) := by omega
    by_cases hsum : (i.1 + 1) + (ℓ - 2) < ℓ
    · rw [hrewrite, Nat.mod_eq_of_lt hsum] at hval
      omega
    · have hmod2 : (i.1 + (ℓ - 1)) % ℓ = (i.1 + 1) + (ℓ - 2) - ℓ := by
        rw [hrewrite, Nat.mod_eq_sub_mod (by omega : ℓ ≤ (i.1 + 1) + (ℓ - 2)),
            Nat.mod_eq_of_lt (by omega)]
      rw [hmod2] at hval
      omega

/-- (K5) Every vertex's neighbors split into in-cycle and out-of-cycle, summing to degree 3. -/
lemma dC_add_dR_eq_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : ∀ v, G.degree v = 3) {ℓ : ℕ} (C : CycleVec G ℓ) (x : V) :
    (G.neighborFinset x ∩ C.verts).card + (G.neighborFinset x \ C.verts).card = 3 := by
  have hdisj : Disjoint (G.neighborFinset x ∩ C.verts) (G.neighborFinset x \ C.verts) :=
    Finset.disjoint_left.mpr (fun v hv hvd => (Finset.mem_sdiff.mp hvd).2 (Finset.mem_inter.mp hv).2)
  have hunion : G.neighborFinset x ∩ C.verts ∪ G.neighborFinset x \ C.verts = G.neighborFinset x := by
    ext v
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hvC : v ∈ C.verts <;> simp [hvC]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, G.card_neighborFinset_eq_degree, hcubic x]

/-- (weakened K3) Each cycle vertex has at most one neighbor outside the cycle. -/
lemma nbr_out_card_le_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {ℓ : ℕ} (C : CycleVec G ℓ) (hcubic : ∀ v, G.degree v = 3) (i : Fin ℓ) :
    (G.neighborFinset (C.f i) \ C.verts).card ≤ 1 := by
  have hℓ : 3 ≤ ℓ := C.hm
  have hni : C.f (nextIdx i) ∈ G.neighborFinset (C.f i) ∩ C.verts := by
    rw [Finset.mem_inter]
    exact ⟨(G.mem_neighborFinset (C.f i) (C.f (nextIdx i))).mpr (C.adj i),
      (CycleVec.mem_verts C).mpr ⟨nextIdx i, rfl⟩⟩
  have hpi : C.f (prevIdx i) ∈ G.neighborFinset (C.f i) ∩ C.verts := by
    rw [Finset.mem_inter]
    refine ⟨?_, (CycleVec.mem_verts C).mpr ⟨prevIdx i, rfl⟩⟩
    have hadj := C.adj (prevIdx i)
    have hnp : nextIdx (prevIdx i) = i := nextIdx_prevIdx_n12 hℓ i
    simp only [nextIdx] at hnp
    rw [hnp] at hadj
    exact (G.mem_neighborFinset (C.f i) (C.f (prevIdx i))).mpr hadj.symm
  have hne : C.f (nextIdx i) ≠ C.f (prevIdx i) := fun h => nextIdx_ne_prevIdx hℓ i (C.inj h)
  have htwo : {C.f (nextIdx i), C.f (prevIdx i)} ⊆ G.neighborFinset (C.f i) ∩ C.verts := by
    intro v hv
    rw [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hni
    · exact hpi
  have hcard2 : 2 ≤ (G.neighborFinset (C.f i) ∩ C.verts).card := by
    have hcard := Finset.card_le_card htwo
    have htwo_card : ({C.f (nextIdx i), C.f (prevIdx i)} : Finset V).card = 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_singleton]
      intro h
      exact hne (Finset.mem_singleton.mp h)
    rwa [htwo_card] at hcard
  have hd := dC_add_dR_eq_three hcubic C (C.f i)
  omega

/-! ## Route β kernel: `ℓ ∈ {6,7,8}` zero-witness (spec: `chvatal_erdos_and_l678_kernel.md` §2) -/

/-- Cyclic distance on `Z/ℓ` between two indices. -/
def cycDistU (ℓ : ℕ) (a b : ℕ) : ℕ := min ((a + ℓ - b) % ℓ) ((b + ℓ - a) % ℓ)

lemma cycDist_shift (ℓ : ℕ) (hℓ : ℓ = 6 ∨ ℓ = 7 ∨ ℓ = 8) (s x y : Fin 8)
    (hs : s.1 < ℓ) (hx : x.1 < ℓ) (hy : y.1 < ℓ) :
    cycDistU ℓ ((x.1 + ℓ - s.1) % ℓ) ((y.1 + ℓ - s.1) % ℓ) = cycDistU ℓ x.1 y.1 := by
  rcases hℓ with rfl | rfl | rfl <;> revert s x y hs hx hy <;> decide

lemma shift_inj_mod (ℓ s x y : ℕ) (hx : x < ℓ) (hy : y < ℓ) (hs : s < ℓ)
    (h : (x + ℓ - s) % ℓ = (y + ℓ - s) % ℓ) : x = y := by
  by_cases hsx : s ≤ x <;> by_cases hsy : s ≤ y
  · rw [show x + ℓ - s = (x - s) + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
    rw [show y + ℓ - s = (y - s) + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [show x + ℓ - s = (x - s) + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
    rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    rw [show y + ℓ - s = (y - s) + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega

theorem kernel_k3_bool :
    [6, 7, 8].all (fun ℓ =>
      (List.range ℓ).all (fun a1 =>
        (a1 == 0 || cycDistU ℓ 0 a1 < 3) ||
        (List.range ℓ).all (fun a2 =>
          a2 == 0 || a2 == a1 || cycDistU ℓ a1 a2 < 3 || cycDistU ℓ 0 a2 < 4))) = true := by
  decide

theorem kernel_k4_bool :
    [6, 7, 8].all (fun ℓ =>
      (List.range ℓ).all (fun a1 =>
        (a1 == 0 || cycDistU ℓ 0 a1 < 3) ||
        (List.range ℓ).all (fun a2 =>
          (a2 == 0 || a2 == a1 || cycDistU ℓ a1 a2 < 3) ||
          (List.range ℓ).all (fun a3 =>
            a3 == 0 || a3 == a1 || a3 == a2 || cycDistU ℓ a2 a3 < 3 || cycDistU ℓ 0 a3 < 5)))) = true := by
  decide

theorem kernel_k5_bool :
    [6, 7, 8].all (fun ℓ =>
      (List.range ℓ).all (fun a1 =>
        (a1 == 0 || cycDistU ℓ 0 a1 < 3) ||
        (List.range ℓ).all (fun a2 =>
          (a2 == 0 || a2 == a1 || cycDistU ℓ a1 a2 < 3) ||
          (List.range ℓ).all (fun a3 =>
            (a3 == 0 || a3 == a1 || a3 == a2 || cycDistU ℓ a2 a3 < 3) ||
            (List.range ℓ).all (fun a4 =>
              a4 == 0 || a4 == a1 || a4 == a2 || a4 == a3 ||
              cycDistU ℓ a3 a4 < 3 || cycDistU ℓ 0 a4 < 6))))) = true := by
  decide

/-- Unfold one level of `List.all` into pointwise application. -/
lemma list_all_apply {α : Type*} (p : α → Bool) (l : List α) (x : α) (hx : x ∈ l)
    (hall : l.all p = true) : p x = true := by
  rw [List.all_eq_true] at hall
  exact hall x hx

/-- Injective `pos` has distinct values at distinct indices. -/
lemma val_ne_of_inj {n k : ℕ} (pos : Fin k → Fin n) (hinj : Function.Injective pos)
    (i j : Fin k) (hij : i ≠ j) : (pos i).val ≠ (pos j).val := by
  intro h
  exact hij (hinj (Fin.ext h))

/-- ★ MASTER KERNEL (abstract form): on `C_ℓ` (`ℓ ∈ {6,7,8}`) one cannot place `k ∈ {3,4,5}`
    distinct points with every consecutive cyclic distance ≥ 3 and total span ≥ k + 1. -/
theorem kernel_l678 (ℓ k : ℕ) (hℓ : ℓ = 6 ∨ ℓ = 7 ∨ ℓ = 8) (hk3 : 3 ≤ k) (hk5 : k ≤ 5)
    (pos : Fin k → Fin ℓ) (hinj : Function.Injective pos)
    (hstep : ∀ i : Fin (k - 1), 3 ≤ cycDistU ℓ (pos ⟨i.val, by omega⟩).val (pos ⟨i.val + 1, by omega⟩).val)
    (hspan : k + 1 ≤ cycDistU ℓ (pos ⟨0, by omega⟩).val (pos ⟨k - 1, by omega⟩).val) :
    False := by
  have hk : k = 3 ∨ k = 4 ∨ k = 5 := by omega
  have hℓ0 : 0 < ℓ := by rcases hℓ with rfl | rfl | rfl <;> omega
  have hℓ8 : ℓ ≤ 8 := by rcases hℓ with rfl | rfl | rfl <;> omega
  have hℓmem : ℓ ∈ [6, 7, 8] := by rcases hℓ with rfl | rfl | rfl <;> simp
  rcases hk with rfl | rfl | rfl
  · let s := (pos 0).val
    let q : Fin 3 → ℕ := fun i => ((pos i).val + ℓ - s) % ℓ
    have hq_lt : ∀ i : Fin 3, q i < ℓ := fun i => Nat.mod_lt _ hℓ0
    have hq0 : q 0 = 0 := by dsimp only [q, s]; rw [show (pos 0).val + ℓ - (pos 0).val = ℓ by omega, Nat.mod_self]
    have hq_inj : Function.Injective q := fun i j hij =>
      hinj (Fin.ext (shift_inj_mod ℓ s (pos i).val (pos j).val (pos i).isLt (pos j).isLt (pos 0).isLt hij))
    have hq_dist : ∀ i j : Fin 3, cycDistU ℓ (q i) (q j) = cycDistU ℓ (pos i).val (pos j).val := fun i j =>
      cycDist_shift ℓ hℓ ⟨s, by omega⟩ ⟨(pos i).val, by omega⟩ ⟨(pos j).val, by omega⟩ (pos 0).isLt (pos i).isLt (pos j).isLt
    have h0 := (List.all_eq_true.mp kernel_k3_bool) ℓ hℓmem
    have h1 := (List.all_eq_true.mp h0) (q 1) (List.mem_range.mpr (hq_lt 1))
    have h1_lt : ¬ (q 1 == 0 || cycDistU ℓ 0 (q 1) < 3) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt]
      refine ⟨fun h => absurd (hq_inj (h.trans hq0.symm)) (by decide), ?_⟩
      rw [← hq0, hq_dist 0 1]; simpa using hstep ⟨0, by omega⟩
    have h1' := ((Bool.or_eq_true _ _).mp h1).resolve_left h1_lt
    have h2 := (List.all_eq_true.mp h1') (q 2) (List.mem_range.mpr (hq_lt 2))
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
    rcases h2 with ((h20 | h21) | h2d) | h2s
    · exact absurd (hq_inj (h20.trans hq0.symm)) (by decide)
    · exact absurd (hq_inj h21) (by decide)
    · have hs1 : 3 ≤ cycDistU ℓ (pos 1).val (pos 2).val := hstep ⟨1, by omega⟩
      rw [← hq_dist 1 2] at hs1; omega
    · have hs0 : 4 ≤ cycDistU ℓ (pos 0).val (pos 2).val := hspan
      rw [← hq_dist 0 2, hq0] at hs0; omega
  · let s := (pos 0).val
    let q : Fin 4 → ℕ := fun i => ((pos i).val + ℓ - s) % ℓ
    have hq_lt : ∀ i : Fin 4, q i < ℓ := fun i => Nat.mod_lt _ hℓ0
    have hq0 : q 0 = 0 := by dsimp only [q, s]; rw [show (pos 0).val + ℓ - (pos 0).val = ℓ by omega, Nat.mod_self]
    have hq_inj : Function.Injective q := fun i j hij =>
      hinj (Fin.ext (shift_inj_mod ℓ s (pos i).val (pos j).val (pos i).isLt (pos j).isLt (pos 0).isLt hij))
    have hq_dist : ∀ i j : Fin 4, cycDistU ℓ (q i) (q j) = cycDistU ℓ (pos i).val (pos j).val := fun i j =>
      cycDist_shift ℓ hℓ ⟨s, by omega⟩ ⟨(pos i).val, by omega⟩ ⟨(pos j).val, by omega⟩ (pos 0).isLt (pos i).isLt (pos j).isLt
    have h0 := (List.all_eq_true.mp kernel_k4_bool) ℓ hℓmem
    have h1 := (List.all_eq_true.mp h0) (q 1) (List.mem_range.mpr (hq_lt 1))
    have h1_lt : ¬ (q 1 == 0 || cycDistU ℓ 0 (q 1) < 3) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt]
      refine ⟨fun h => absurd (hq_inj (h.trans hq0.symm)) (by decide), ?_⟩
      rw [← hq0, hq_dist 0 1]; simpa using hstep ⟨0, by omega⟩
    have h1' := ((Bool.or_eq_true _ _).mp h1).resolve_left h1_lt
    have h2 := (List.all_eq_true.mp h1') (q 2) (List.mem_range.mpr (hq_lt 2))
    have h2_lt : ¬ ((q 2 == 0 || q 2 == q 1) || cycDistU ℓ (q 1) (q 2) < 3) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt]
      refine ⟨⟨fun h => absurd (hq_inj (h.trans hq0.symm)) (by decide),
        fun h => absurd (hq_inj h) (by decide)⟩, ?_⟩
      rw [hq_dist 1 2]; simpa using hstep ⟨1, by omega⟩
    have h2' := ((Bool.or_eq_true _ _).mp h2).resolve_left h2_lt
    have h3 := (List.all_eq_true.mp h2') (q 3) (List.mem_range.mpr (hq_lt 3))
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h3
    rcases h3 with (((h30 | h31) | h32) | h3d) | h3s
    · exact absurd (hq_inj (h30.trans hq0.symm)) (by decide)
    · exact absurd (hq_inj h31) (by decide)
    · exact absurd (hq_inj h32) (by decide)
    · have hs2 : 3 ≤ cycDistU ℓ (pos 2).val (pos 3).val := hstep ⟨2, by omega⟩
      rw [← hq_dist 2 3] at hs2; omega
    · have hs0 : 5 ≤ cycDistU ℓ (pos 0).val (pos 3).val := hspan
      rw [← hq_dist 0 3, hq0] at hs0; omega
  · let s := (pos 0).val
    let q : Fin 5 → ℕ := fun i => ((pos i).val + ℓ - s) % ℓ
    have hq_lt : ∀ i : Fin 5, q i < ℓ := fun i => Nat.mod_lt _ hℓ0
    have hq0 : q 0 = 0 := by dsimp only [q, s]; rw [show (pos 0).val + ℓ - (pos 0).val = ℓ by omega, Nat.mod_self]
    have hq_inj : Function.Injective q := fun i j hij =>
      hinj (Fin.ext (shift_inj_mod ℓ s (pos i).val (pos j).val (pos i).isLt (pos j).isLt (pos 0).isLt hij))
    have hq_dist : ∀ i j : Fin 5, cycDistU ℓ (q i) (q j) = cycDistU ℓ (pos i).val (pos j).val := fun i j =>
      cycDist_shift ℓ hℓ ⟨s, by omega⟩ ⟨(pos i).val, by omega⟩ ⟨(pos j).val, by omega⟩ (pos 0).isLt (pos i).isLt (pos j).isLt
    have h0 := (List.all_eq_true.mp kernel_k5_bool) ℓ hℓmem
    have h1 := (List.all_eq_true.mp h0) (q 1) (List.mem_range.mpr (hq_lt 1))
    have h1_lt : ¬ (q 1 == 0 || cycDistU ℓ 0 (q 1) < 3) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt]
      refine ⟨fun h => absurd (hq_inj (h.trans hq0.symm)) (by decide), ?_⟩
      rw [← hq0, hq_dist 0 1]; simpa using hstep ⟨0, by omega⟩
    have h1' := ((Bool.or_eq_true _ _).mp h1).resolve_left h1_lt
    have h2 := (List.all_eq_true.mp h1') (q 2) (List.mem_range.mpr (hq_lt 2))
    have h2_lt : ¬ ((q 2 == 0 || q 2 == q 1) || cycDistU ℓ (q 1) (q 2) < 3) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt]
      refine ⟨⟨fun h => absurd (hq_inj (h.trans hq0.symm)) (by decide),
        fun h => absurd (hq_inj h) (by decide)⟩, ?_⟩
      rw [hq_dist 1 2]; simpa using hstep ⟨1, by omega⟩
    have h2' := ((Bool.or_eq_true _ _).mp h2).resolve_left h2_lt
    have h3 := (List.all_eq_true.mp h2') (q 3) (List.mem_range.mpr (hq_lt 3))
    have h3_lt : ¬ (((q 3 == 0 || q 3 == q 1) || q 3 == q 2) || cycDistU ℓ (q 2) (q 3) < 3) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt]
      refine ⟨⟨⟨fun h => absurd (hq_inj (h.trans hq0.symm)) (by decide),
        fun h => absurd (hq_inj h) (by decide)⟩,
        fun h => absurd (hq_inj h) (by decide)⟩, ?_⟩
      rw [hq_dist 2 3]; simpa using hstep ⟨2, by omega⟩
    have h3' := ((Bool.or_eq_true _ _).mp h3).resolve_left h3_lt
    have h4 := (List.all_eq_true.mp h3') (q 4) (List.mem_range.mpr (hq_lt 4))
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h4
    rcases h4 with ((((h40 | h41) | h42) | h43) | h4d) | h4s
    · exact absurd (hq_inj (h40.trans hq0.symm)) (by decide)
    · exact absurd (hq_inj h41) (by decide)
    · exact absurd (hq_inj h42) (by decide)
    · exact absurd (hq_inj h43) (by decide)
    · have hs3 : 3 ≤ cycDistU ℓ (pos 3).val (pos 4).val := hstep ⟨3, by omega⟩
      rw [← hq_dist 3 4] at hs3; omega
    · have hs0 : 6 ≤ cycDistU ℓ (pos 0).val (pos 4).val := hspan
      rw [← hq_dist 0 4, hq0] at hs0; omega

/-! ## Section A: 2-connectedness & K4 (`L2'` path insertion lemma) -/

/-- A graph `G` is 2-connected: connected, and removing any single vertex leaves a connected set. -/
def IsTwoConnected (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ u : V, IsConnectedSet G (Finset.univ.erase u)

/-- Reverse a `PathVec`. -/
private def PathVec.rev {G : SimpleGraph V} {p : ℕ} (P : PathVec G p) : PathVec G p where
  f t := P.f ⟨p - t.1, by omega⟩
  inj a b hab := Fin.ext (by
    have h := congrArg Fin.val (P.inj hab)
    dsimp only at h
    omega)
  adj t := by
    have hadj := (P.adj ⟨p - t.1 - 1, by omega⟩).symm
    have h1 : (⟨p - (t.castSucc).1, by omega⟩ : Fin (p + 1)) = (⟨p - t.1 - 1, by omega⟩ : Fin p).succ :=
      Fin.ext (by dsimp [Fin.castSucc, Fin.succ]; omega)
    have h2 : (⟨p - (t.succ).1, by omega⟩ : Fin (p + 1)) = (⟨p - t.1 - 1, by omega⟩ : Fin p).castSucc :=
      Fin.ext (by dsimp [Fin.castSucc, Fin.succ]; omega)
    rw [h1, h2]
    exact hadj

/-- One-sided K4 (`L2'`): splicing an outside `p`-edge path `P` between distinct cycle vertices
`C.f i` and `C.f j` into the longest cycle `C` yields `p + 2 ≤ (j - i) mod ℓ`. -/
lemma longest_cycle_path_arc_ge {G : SimpleGraph V} {ℓ p : ℕ} (C : CycleVec G ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec G ℓ'))
    (P : PathVec G p) (hP_out : ∀ t : Fin (p + 1), P.f t ∉ C.verts)
    (i j : Fin ℓ) (hij : i ≠ j)
    (h1 : G.Adj (P.f 0) (C.f i)) (h2 : G.Adj (P.f (Fin.last p)) (C.f j)) :
    p + 2 ≤ (j.1 + ℓ - i.1) % ℓ := by
  have hℓ : 3 ≤ ℓ := C.hm
  let s := (j.1 + ℓ - i.1) % ℓ
  have hs_lt : s < ℓ := Nat.mod_lt _ (by omega)
  have hs_pos : 0 < s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    have heq : i.1 = j.1 := by
      dsimp only [s] at hs0
      by_cases hle : i.1 ≤ j.1
      · rw [show j.1 + ℓ - i.1 = (j.1 - i.1) + ℓ by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at hs0
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hs0
        omega
    exact hij (Fin.ext heq)
  let C' := C.rotate i
  have hP_out' : ∀ t : Fin (p + 1), P.f t ∉ C'.verts := by
    intro t ht
    rw [CycleVec.mem_verts] at ht
    have hmem : P.f t ∈ Set.range C'.f := ht
    rw [C.rotate_range i] at hmem
    exact hP_out t ((CycleVec.mem_verts C).mpr hmem)
  have hC'0 : C'.f ⟨0, by omega⟩ = C.f i := by
    dsimp [C', CycleVec.rotate]
    congr 1; exact Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt i.2])
  have hC's : C'.f ⟨s, hs_lt⟩ = C.f j := by
    dsimp [C', CycleVec.rotate]
    congr 1; apply Fin.ext; dsimp [s]
    rw [Nat.add_mod i.1 ((j.1 + ℓ - i.1) % ℓ) ℓ, Nat.mod_mod, ← Nat.add_mod]
    rw [show i.1 + (j.1 + ℓ - i.1) = j.1 + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  let m := (ℓ - s) + p + 2
  have hm3 : 3 ≤ m := by dsimp [m]; omega
  let g : Fin m → V := fun t =>
    if h : t.1 ≤ p then P.f ⟨t.1, by omega⟩
    else C'.f ⟨(s + (t.1 - (p + 1))) % ℓ, Nat.mod_lt _ (by omega)⟩
  have hginj : Function.Injective g := by
    intro a b hab
    dsimp only [g] at hab
    by_cases ha : a.1 ≤ p <;> by_cases hb : b.1 ≤ p
    · rw [dif_pos ha, dif_pos hb] at hab
      exact Fin.ext (by have := congrArg Fin.val (P.inj hab); dsimp at this; omega)
    · rw [dif_pos ha, dif_neg hb] at hab
      exact absurd ((CycleVec.mem_verts C').mpr ⟨_, hab.symm⟩) (hP_out' _)
    · rw [dif_neg ha, dif_pos hb] at hab
      exact absurd ((CycleVec.mem_verts C').mpr ⟨_, hab⟩) (hP_out' _)
    · rw [dif_neg ha, dif_neg hb] at hab
      have hmod := congrArg Fin.val (C'.inj hab)
      dsimp only at hmod
      have ha_le : a.1 - (p + 1) ≤ ℓ - s := by dsimp [m] at a; omega
      have hb_le : b.1 - (p + 1) ≤ ℓ - s := by dsimp [m] at b; omega
      by_cases ha_eq : a.1 - (p + 1) = ℓ - s <;> by_cases hb_eq : b.1 - (p + 1) = ℓ - s
      · exact Fin.ext (by omega)
      · rw [ha_eq, show s + (ℓ - s) = ℓ by omega, Nat.mod_self,
            Nat.mod_eq_of_lt (by omega : s + (b.1 - (p + 1)) < ℓ)] at hmod
        omega
      · rw [hb_eq, show s + (ℓ - s) = ℓ by omega, Nat.mod_self,
            Nat.mod_eq_of_lt (by omega : s + (a.1 - (p + 1)) < ℓ)] at hmod
        omega
      · rw [Nat.mod_eq_of_lt (by omega : s + (a.1 - (p + 1)) < ℓ),
            Nat.mod_eq_of_lt (by omega : s + (b.1 - (p + 1)) < ℓ)] at hmod
        exact Fin.ext (by omega)
  have hgadj : ∀ t : Fin m, G.Adj (g t) (g ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro t
    by_cases htp : t.1 < p
    · have hmod : (t.1 + 1) % m = t.1 + 1 := Nat.mod_eq_of_lt (by dsimp [m]; omega)
      have ha : t.1 ≤ p := by omega
      have hb : (t.1 + 1) % m ≤ p := by rw [hmod]; omega
      simp only [g, dif_pos ha, dif_pos hb]
      have hcs : (⟨t.1, by omega⟩ : Fin (p + 1)) = (⟨t.1, htp⟩ : Fin p).castSucc := rfl
      have hsc : (⟨(t.1 + 1) % m, by omega⟩ : Fin (p + 1)) = (⟨t.1, htp⟩ : Fin p).succ :=
        Fin.ext (by dsimp [Fin.succ]; exact hmod)
      rw [hcs, hsc]
      exact P.adj ⟨t.1, htp⟩
    · by_cases hteq : t.1 = p
      · have hmod : (t.1 + 1) % m = p + 1 := by rw [hteq]; exact Nat.mod_eq_of_lt (by dsimp [m]; omega)
        have ha : t.1 ≤ p := by omega
        have hb : ¬ (t.1 + 1) % m ≤ p := by rw [hmod]; omega
        simp only [g, dif_pos ha, dif_neg hb]
        have hPeq : (⟨t.1, by omega⟩ : Fin (p + 1)) = Fin.last p := Fin.ext hteq
        have hCeq : (⟨(s + ((t.1 + 1) % m - (p + 1))) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) = ⟨s, hs_lt⟩ :=
          Fin.ext (by dsimp; rw [hmod, Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt hs_lt])
        rw [hPeq, hCeq, hC's]
        exact h2
      · by_cases htlast : t.1 + 1 = m
        · have hmod : (t.1 + 1) % m = 0 := by rw [htlast, Nat.mod_self]
          have ha : ¬ t.1 ≤ p := by omega
          have hb : (t.1 + 1) % m ≤ p := by rw [hmod]; omega
          simp only [g, dif_neg ha, dif_pos hb]
          have hCeq : (⟨(s + (t.1 - (p + 1))) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) = ⟨0, by omega⟩ :=
            Fin.ext (by
              dsimp
              rw [show s + (t.1 - (p + 1)) = ℓ by dsimp [m] at htlast; omega, Nat.mod_self])
          have hPeq : (⟨(t.1 + 1) % m, by omega⟩ : Fin (p + 1)) = 0 := Fin.ext hmod
          rw [hCeq, hC'0, hPeq]
          exact h1.symm
        · have hmod : (t.1 + 1) % m = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
          have ha : ¬ t.1 ≤ p := by omega
          have hb : ¬ (t.1 + 1) % m ≤ p := by rw [hmod]; omega
          simp only [g, dif_neg ha, dif_neg hb]
          let idx : Fin ℓ := ⟨(s + (t.1 - (p + 1))) % ℓ, Nat.mod_lt _ (by omega)⟩
          have hadj := C'.adj idx
          have hstep : (⟨(idx.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) =
              ⟨(s + ((t.1 + 1) % m - (p + 1))) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp [idx]
            rw [Nat.mod_add_mod, hmod]
            congr 1; omega
          rwa [hstep] at hadj
  let Cnew : CycleVec G m := { hm := hm3, f := g, inj := hginj, adj := hgadj }
  by_contra hlt
  exact (hmax m (by dsimp [m]; omega)).false Cnew

/-- ★ K4 (`L2'` insertion lemma): splicing an outside `p`-edge path `P` between distinct
cycle vertices `C.f i` and `C.f j` forces `p + 2 ≤ cycDistU ℓ i.1 j.1`. -/
lemma longest_cycle_path_dist_ge {G : SimpleGraph V} {ℓ p : ℕ} (C : CycleVec G ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec G ℓ'))
    (P : PathVec G p) (hP_out : ∀ t : Fin (p + 1), P.f t ∉ C.verts)
    (i j : Fin ℓ) (hij : i ≠ j)
    (h1 : G.Adj (P.f 0) (C.f i)) (h2 : G.Adj (P.f (Fin.last p)) (C.f j)) :
    p + 2 ≤ cycDistU ℓ i.1 j.1 := by
  dsimp [cycDistU]
  refine le_min ?_ ?_
  · have hP'_out : ∀ t : Fin (p + 1), P.rev.f t ∉ C.verts := fun t => hP_out _
    have h1' : G.Adj (P.rev.f 0) (C.f j) := by
      dsimp [PathVec.rev]; simpa [Fin.last] using h2
    have h2' : G.Adj (P.rev.f (Fin.last p)) (C.f i) := by
      dsimp [PathVec.rev, Fin.last]
      have h0 : (⟨p - p, by omega⟩ : Fin (p + 1)) = 0 := Fin.ext (by simp)
      rwa [h0]
    exact longest_cycle_path_arc_ge C hmax P.rev hP'_out j i hij.symm h1' h2'
  · exact longest_cycle_path_arc_ge C hmax P hP_out i j hij h1 h2

/-- Helper: two distinct outside vertices cannot share a neighbor on `C` in a cubic graph. -/
lemma cycle_nbr_ne_of_outside_ne {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : ∀ v, G.degree v = 3) {ℓ : ℕ} (C : CycleVec G ℓ)
    {u v : V} (hu : u ∉ C.verts) (hv : v ∉ C.verts) (huv : u ≠ v)
    {i j : Fin ℓ} (h1 : G.Adj u (C.f i)) (h2 : G.Adj v (C.f j)) : i ≠ j := by
  intro hij
  subst hij
  have huN : u ∈ G.neighborFinset (C.f i) \ C.verts :=
    Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr h1.symm, hu⟩
  have hvN : v ∈ G.neighborFinset (C.f i) \ C.verts :=
    Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr h2.symm, hv⟩
  have hsub : ({u, v} : Finset V) ⊆ G.neighborFinset (C.f i) \ C.verts := by
    intro w hw; rw [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have hcard2 : ({u, v} : Finset V).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simpa using huv), Finset.card_singleton]
  have hle := Finset.card_le_card hsub
  have hle1 := nbr_out_card_le_one C hcubic i
  omega

/-- `2 * cycDistU ℓ a b ≤ ℓ` for all `a, b < ℓ`. -/
lemma two_mul_cycDist_le {ℓ a b : ℕ} (ha : a < ℓ) (hb : b < ℓ) :
    2 * cycDistU ℓ a b ≤ ℓ := by
  dsimp [cycDistU]
  by_cases hab : a = b
  · subst hab
    rw [show a + ℓ - a = ℓ by omega, Nat.mod_self, min_self]
    omega
  · have hsum : (a + ℓ - b) % ℓ + (b + ℓ - a) % ℓ = ℓ := by
      by_cases hle : b ≤ a
      · rw [show a + ℓ - b = (a - b) + ℓ by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega),
            show b + ℓ - a = (b - a) + ℓ by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        omega
    have h1 := Nat.min_le_left ((a + ℓ - b) % ℓ) ((b + ℓ - a) % ℓ)
    have h2 := Nat.min_le_right ((a + ℓ - b) % ℓ) ((b + ℓ - a) % ℓ)
    omega

/-- Corollary of K4 for `p ≥ 1`: in a cubic graph, `2 * (p + 2) ≤ ℓ`. -/
lemma longest_cycle_path_len_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : ∀ v, G.degree v = 3) {ℓ p : ℕ} (hp : 1 ≤ p) (C : CycleVec G ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec G ℓ'))
    (P : PathVec G p) (hP_out : ∀ t : Fin (p + 1), P.f t ∉ C.verts)
    (i j : Fin ℓ) (h1 : G.Adj (P.f 0) (C.f i)) (h2 : G.Adj (P.f (Fin.last p)) (C.f j)) :
    2 * (p + 2) ≤ ℓ := by
  have hne_end : P.f 0 ≠ P.f (Fin.last p) := fun h => by
    have := congrArg Fin.val (P.inj h); dsimp [Fin.last] at this; omega
  have hij : i ≠ j := cycle_nbr_ne_of_outside_ne hcubic C (hP_out 0) (hP_out (Fin.last p)) hne_end h1 h2
  have hd := longest_cycle_path_dist_ge C hmax P hP_out i j hij h1 h2
  have h2 := two_mul_cycDist_le i.2 j.2
  omega

/-- Special case `p = 0`: two distinct cycle neighbors of an outside vertex have `cycDistU ≥ 2`. -/
lemma longest_cycle_same_out_dist_ge2 {G : SimpleGraph V} {ℓ : ℕ} (C : CycleVec G ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec G ℓ'))
    {x : V} (hx : x ∉ C.verts) {i j : Fin ℓ} (hij : i ≠ j)
    (h1 : G.Adj x (C.f i)) (h2 : G.Adj x (C.f j)) :
    2 ≤ cycDistU ℓ i.1 j.1 := by
  let P : PathVec G 0 :=
    { f := fun _ => x
      inj := fun a b _ => Fin.ext (by omega)
      adj := fun t => Fin.elim0 t }
  exact longest_cycle_path_dist_ge C hmax P (fun _ => hx) i j hij h1 h2

/-- Special case `p = 1`: cycle neighbors of two adjacent outside vertices have `cycDistU ≥ 3`. -/
lemma longest_cycle_edge_dist_ge3 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : ∀ v, G.degree v = 3) {ℓ : ℕ} (C : CycleVec G ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec G ℓ'))
    {u v : V} (hu : u ∉ C.verts) (hv : v ∉ C.verts) (huv : G.Adj u v)
    {i j : Fin ℓ} (h1 : G.Adj u (C.f i)) (h2 : G.Adj v (C.f j)) :
    3 ≤ cycDistU ℓ i.1 j.1 := by
  have hne : u ≠ v := huv.ne
  have hij := cycle_nbr_ne_of_outside_ne hcubic C hu hv hne h1 h2
  let P : PathVec G 1 :=
    { f := fun t => if t.1 = 0 then u else v
      inj := fun a b hab => Fin.ext (by
        dsimp only at hab
        by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
        · omega
        · rw [if_pos ha, if_neg hb] at hab; exact absurd hab hne
        · rw [if_neg ha, if_pos hb] at hab; exact absurd hab.symm hne
        · omega)
      adj := fun t => by
        have ht0 : (t.castSucc).1 = 0 := by simp
        have ht1 : (t.succ).1 ≠ 0 := by simp
        rw [if_pos ht0, if_neg ht1]; exact huv }
  have hP_out : ∀ t : Fin 2, P.f t ∉ C.verts := fun t => by
    dsimp [P]; split_ifs <;> assumption
  exact longest_cycle_path_dist_ge C hmax P hP_out i j hij (by simpa [P] using h1) (by simpa [P, Fin.last] using h2)

/-- Special case `p = 2`: cycle neighbors of endpoints of a 2-edge outside path have `cycDistU ≥ 4`. -/
lemma longest_cycle_p2_dist_ge4 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : ∀ v, G.degree v = 3) {ℓ : ℕ} (C : CycleVec G ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec G ℓ'))
    {u w v : V} (hu : u ∉ C.verts) (hw : w ∉ C.verts) (hv : v ∉ C.verts)
    (huv_ne : u ≠ v) (huw : G.Adj u w) (hwv : G.Adj w v)
    {i j : Fin ℓ} (h1 : G.Adj u (C.f i)) (h2 : G.Adj v (C.f j)) :
    4 ≤ cycDistU ℓ i.1 j.1 := by
  have hij := cycle_nbr_ne_of_outside_ne hcubic C hu hv huv_ne h1 h2
  let P : PathVec G 2 :=
    { f := fun t => if t.1 = 0 then u else if t.1 = 1 then w else v
      inj := fun a b hab => by
        dsimp only at hab
        fin_cases a <;> fin_cases b <;> simp at hab ⊢
        · exact absurd hab huw.ne
        · exact absurd hab huv_ne
        · exact absurd hab.symm huw.ne
        · exact absurd hab hwv.ne
        · exact absurd hab.symm huv_ne
        · exact absurd hab.symm hwv.ne
      adj := fun t => by
        fin_cases t
        · simpa using huw
        · simpa using hwv }
  have hP_out : ∀ t : Fin 3, P.f t ∉ C.verts := fun t => by
    dsimp [P]; split_ifs <;> assumption
  exact longest_cycle_path_dist_ge C hmax P hP_out i j hij (by simpa [P] using h1) (by simpa [P, Fin.last] using h2)

/-! ## Section B: Walk-to-PathVec, First-Hit, and Cut-Vertex Criterion (K7) -/

private def pathVecOfIsPath {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    PathVec G p.length where
  f i := p.getVert i.1
  inj i j hij := by
    have hnd : p.support.Nodup := hp.support_nodup
    have hi : i.1 < p.support.length := by rw [SimpleGraph.Walk.length_support]; exact i.2
    have hj : j.1 < p.support.length := by rw [SimpleGraph.Walk.length_support]; exact j.2
    have hgi : p.support[i.1]'hi = p.getVert i.1 :=
      (SimpleGraph.Walk.getVert_eq_support_getElem p (Nat.le_of_lt_succ i.2)).symm
    have hgj : p.support[j.1]'hj = p.getVert j.1 :=
      (SimpleGraph.Walk.getVert_eq_support_getElem p (Nat.le_of_lt_succ j.2)).symm
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (hgi.trans (hij.trans hgj.symm)))
  adj i := SimpleGraph.Walk.adj_getVert_succ p i.2

private lemma exists_pathVec_of_reachIn {G : SimpleGraph V} {S : Finset V} {u v : V}
    (h : ReachIn G S u v) :
    ∃ (p : ℕ) (P : PathVec G p), P.f 0 = u ∧ P.f (Fin.last p) = v ∧ ∀ t, P.f t ∈ S := by
  obtain ⟨w, hw⟩ := h
  let q := w.toPath
  refine ⟨q.1.length, pathVecOfIsPath q.1 q.2, ?_, ?_, ?_⟩
  · exact SimpleGraph.Walk.getVert_zero q.1
  · exact SimpleGraph.Walk.getVert_length q.1
  · intro t
    exact hw _ (SimpleGraph.Walk.support_toPath_subset w (SimpleGraph.Walk.getVert_mem_support q.1 t.1))

private lemma reachIn_refl' {G : SimpleGraph V} {S : Finset V} {u : V} (hu : u ∈ S) :
    ReachIn G S u u :=
  ⟨SimpleGraph.Walk.nil, fun w hw => by simp at hw; rwa [hw]⟩

private lemma reachIn_symm' {G : SimpleGraph V} {S : Finset V} {u v : V}
    (h : ReachIn G S u v) : ReachIn G S v u := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.reverse, fun w hw => hp w ?_⟩
  rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw

private lemma reachIn_trans' {G : SimpleGraph V} {S : Finset V} {u v w : V}
    (h1 : ReachIn G S u v) (h2 : ReachIn G S v w) : ReachIn G S u w := by
  obtain ⟨p1, hp1⟩ := h1
  obtain ⟨p2, hp2⟩ := h2
  refine ⟨p1.append p2, fun x hx => ?_⟩
  rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
  rcases hx with h | h
  · exact hp1 x h
  · exact hp2 x (List.mem_of_mem_tail h)

private lemma reachIn_mono' {G : SimpleGraph V} {S T : Finset V} (hST : S ⊆ T) {u v : V}
    (h : ReachIn G S u v) : ReachIn G T u v := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun w hw => hST (hp w hw)⟩

/-- Along any walk in `S` starting outside `C.verts` and ending inside `C.verts`,
the vertex immediately before first entering `C.verts` lies in `(univ \ C.verts) ∩ S`,
is reachable from the start inside `(univ \ C.verts) ∩ S`, and is adjacent to `C.verts`. -/
private lemma exists_first_hit_cycle {G : SimpleGraph V} {ℓ : ℕ} (C : CycleVec G ℓ)
    (S : Finset V) {u c₀ : V} (w : G.Walk u c₀)
    (hu : u ∉ C.verts) (hc₀ : c₀ ∈ C.verts) (hw : ∀ x ∈ w.support, x ∈ S) :
    ∃ a ∈ (Finset.univ \ C.verts) ∩ S, ∃ c ∈ C.verts, G.Adj a c ∧
      ReachIn G ((Finset.univ \ C.verts) ∩ S) u a := by
  induction w with
  | nil => exact absurd hc₀ hu
  | @cons x y z hadj rest ih =>
    have hxS : x ∈ S := hw x (by simp)
    have hxR : x ∈ (Finset.univ \ C.verts) ∩ S :=
      Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hu⟩, hxS⟩
    by_cases hyC : y ∈ C.verts
    · exact ⟨x, hxR, y, hyC, hadj, reachIn_refl' hxR⟩
    · have hrest : ∀ v ∈ rest.support, v ∈ S := fun v hv => hw v (by simp [hv])
      obtain ⟨a, haRS, c, hcC, hac, ⟨q, hq⟩⟩ := ih hyC hc₀ hrest
      refine ⟨a, haRS, c, hcC, hac, ⟨SimpleGraph.Walk.cons hadj q, fun v hv => ?_⟩⟩
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hvq
      · exact hxR
      · exact hq v hvq

/-- (K7) In a 2-connected graph, any connected component `K` of `G[R]` with `|K| ≥ 2`
has at least 2 distinct vertices adjacent to `C.verts`. -/
lemma twoConn_attach_card_ge_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hTwo : IsTwoConnected G) {ℓ : ℕ} (C : CycleVec G ℓ)
    {x : V} (hx : x ∈ Finset.univ \ C.verts)
    (hK2 : 2 ≤ ((Finset.univ \ C.verts).filter (fun w => ReachIn G (Finset.univ \ C.verts) x w)).card) :
    2 ≤ (((Finset.univ \ C.verts).filter (fun w => ReachIn G (Finset.univ \ C.verts) x w)).filter
          (fun w => ∃ c ∈ C.verts, G.Adj w c)).card := by
  let R := Finset.univ \ C.verts
  let K := R.filter (fun w => ReachIn G R x w)
  let A := K.filter (fun w => ∃ c ∈ C.verts, G.Adj w c)
  change 2 ≤ K.card at hK2
  change 2 ≤ A.card
  have hxnot : x ∉ C.verts := (Finset.mem_sdiff.mp hx).2
  have hc0 : C.f ⟨0, by have := C.hm; omega⟩ ∈ C.verts := (CycleVec.mem_verts C).mpr ⟨_, rfl⟩
  -- First, A is nonempty (from connectedness of G)
  have hAne : A.Nonempty := by
    obtain ⟨w⟩ := hTwo.1 x (C.f ⟨0, by have := C.hm; omega⟩)
    obtain ⟨a, haRS, c, hcC, hac, hxa⟩ :=
      exists_first_hit_cycle C Finset.univ w hxnot hc0 (fun _ _ => Finset.mem_univ _)
    have haR : a ∈ R := (Finset.mem_inter.mp haRS).1
    have hxaR : ReachIn G R x a := reachIn_mono' (Finset.inter_subset_left) hxa
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨haR, hxaR⟩, c, hcC, hac⟩⟩
  by_contra hlt
  have hA1 : A.card = 1 := by have := Finset.card_pos.mpr hAne; omega
  obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp hA1
  have huA : u ∈ A := by rw [huEq]; exact Finset.mem_singleton_self u
  have huR : u ∈ R := (Finset.mem_filter.mp (Finset.mem_filter.mp huA).1).1
  have hu_notC : u ∉ C.verts := (Finset.mem_sdiff.mp huR).2
  -- Pick w ∈ K \ {u}
  have hKne : (K.erase u).Nonempty := by
    have hcard : 1 ≤ (K.erase u).card := by
      have huK : u ∈ K := (Finset.mem_filter.mp huA).1
      rw [Finset.card_erase_of_mem huK]; omega
    exact Finset.card_pos.mp hcard
  obtain ⟨w, hwE⟩ := hKne
  have hwu : w ≠ u := (Finset.mem_erase.mp hwE).1
  have hwK : w ∈ K := (Finset.mem_erase.mp hwE).2
  have hwR : w ∈ R := (Finset.mem_filter.mp hwK).1
  have hxw : ReachIn G R x w := (Finset.mem_filter.mp hwK).2
  -- Walk in G - u from w to C.f 0
  have hw_er : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩
  have hc0_er : C.f ⟨0, by have := C.hm; omega⟩ ∈ Finset.univ.erase u :=
    Finset.mem_erase.mpr ⟨fun h => hu_notC (h ▸ hc0), Finset.mem_univ _⟩
  obtain ⟨p, hp⟩ := (hTwo.2 u).2 w hw_er _ hc0_er
  obtain ⟨a, haRS, c, hcC, hac, hwa⟩ :=
    exists_first_hit_cycle C (Finset.univ.erase u) p (Finset.mem_sdiff.mp hwR).2 hc0 hp
  have haR : a ∈ R := (Finset.mem_inter.mp haRS).1
  have hau : a ≠ u := (Finset.mem_erase.mp (Finset.mem_inter.mp haRS).2).1
  have hxa : ReachIn G R x a := reachIn_trans' hxw (reachIn_mono' Finset.inter_subset_left hwa)
  have haA : a ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨haR, hxa⟩, c, hcC, hac⟩
  rw [huEq, Finset.mem_singleton] at haA
  exact hau haA

/-- In a 2-connected graph, any connected component `K` of `G[R]` with `|K| ≥ 3`
contains a simple path of length `p ≥ 2` in `R` between two distinct attachments in `A`. -/
lemma exists_path_len_ge2_of_K_card_ge3 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hTwo : IsTwoConnected G) {ℓ : ℕ} (C : CycleVec G ℓ)
    {x : V} (hx : x ∈ Finset.univ \ C.verts)
    (hK3 : 3 ≤ ((Finset.univ \ C.verts).filter (fun w => ReachIn G (Finset.univ \ C.verts) x w)).card) :
    ∃ (p : ℕ) (P : PathVec G p), 2 ≤ p ∧ (∀ t, P.f t ∈ Finset.univ \ C.verts) ∧
      (∃ c1 ∈ C.verts, G.Adj (P.f 0) c1) ∧ (∃ c2 ∈ C.verts, G.Adj (P.f (Fin.last p)) c2) := by
  let R := Finset.univ \ C.verts
  let K := R.filter (fun w => ReachIn G R x w)
  let A := K.filter (fun w => ∃ c ∈ C.verts, G.Adj w c)
  change 3 ≤ K.card at hK3
  have hA2 : 2 ≤ A.card := twoConn_attach_card_ge_two hTwo C hx (by change 2 ≤ K.card; omega)
  by_cases hA3 : 3 ≤ A.card
  · -- Pick 3 distinct attachments a, b, c ∈ A
    obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    obtain ⟨b, hbE⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haA]; omega : 0 < (A.erase a).card)
    have hba : b ≠ a := (Finset.mem_erase.mp hbE).1
    have hbA : b ∈ A := (Finset.mem_erase.mp hbE).2
    obtain ⟨c, hcE⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hbE, Finset.card_erase_of_mem haA]; omega : 0 < ((A.erase a).erase b).card)
    have hcb : c ≠ b := (Finset.mem_erase.mp hcE).1
    have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hcE).2).1
    have hcA : c ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hcE).2).2
    have hxa : ReachIn G R x a := (Finset.mem_filter.mp (Finset.mem_filter.mp haA).1).2
    have hxb : ReachIn G R x b := (Finset.mem_filter.mp (Finset.mem_filter.mp hbA).1).2
    have hxc : ReachIn G R x c := (Finset.mem_filter.mp (Finset.mem_filter.mp hcA).1).2
    have hab : ReachIn G R a b := reachIn_trans' (reachIn_symm' hxa) hxb
    have hbc : ReachIn G R b c := reachIn_trans' (reachIn_symm' hxb) hxc
    obtain ⟨p1, P1, hP10, hP1e, hP1R⟩ := exists_pathVec_of_reachIn hab
    obtain ⟨p2, P2, hP20, hP2e, hP2R⟩ := exists_pathVec_of_reachIn hbc
    by_cases hp1 : 2 ≤ p1
    · exact ⟨p1, P1, hp1, hP1R, hP10.symm ▸ (Finset.mem_filter.mp haA).2, hP1e.symm ▸ (Finset.mem_filter.mp hbA).2⟩
    · by_cases hp2 : 2 ≤ p2
      · exact ⟨p2, P2, hp2, hP2R, hP20.symm ▸ (Finset.mem_filter.mp hbA).2, hP2e.symm ▸ (Finset.mem_filter.mp hcA).2⟩
      · have hp1_eq : p1 = 1 := by
          by_contra hne
          have hp10 : p1 = 0 := by omega
          subst hp10
          exact hba (hP1e.symm.trans (by simpa [Fin.last] using hP10))
        have hp2_eq : p2 = 1 := by
          by_contra hne
          have hp20 : p2 = 0 := by omega
          subst hp20
          exact hcb (hP2e.symm.trans (by simpa [Fin.last] using hP20))
        subst hp1_eq; subst hp2_eq
        have hadj1 : G.Adj a b := by
          have := P1.adj ⟨0, by norm_num⟩
          rwa [show (⟨0, by norm_num⟩ : Fin 1).castSucc = 0 by rfl, hP10,
               show (⟨0, by norm_num⟩ : Fin 1).succ = Fin.last 1 by rfl, hP1e] at this
        have hadj2 : G.Adj b c := by
          have := P2.adj ⟨0, by norm_num⟩
          rwa [show (⟨0, by norm_num⟩ : Fin 1).castSucc = 0 by rfl, hP20,
               show (⟨0, by norm_num⟩ : Fin 1).succ = Fin.last 1 by rfl, hP2e] at this
        let P : PathVec G 2 :=
          { f := fun t => if t.1 = 0 then a else if t.1 = 1 then b else c
            inj := fun i j hij => by
              dsimp only at hij
              fin_cases i <;> fin_cases j <;> simp at hij ⊢
              · exact absurd hij hba.symm
              · exact absurd hij hca.symm
              · exact absurd hij hba
              · exact absurd hij hcb.symm
              · exact absurd hij hca
              · exact absurd hij hcb
            adj := fun t => by
              fin_cases t
              · simpa using hadj1
              · simpa using hadj2 }
        refine ⟨2, P, le_rfl, fun t => ?_, ?_, ?_⟩
        · dsimp [P]; split_ifs
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp haA).1).1
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hbA).1).1
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hcA).1).1
        · simpa [P] using (Finset.mem_filter.mp haA).2
        · simpa [P, Fin.last] using (Finset.mem_filter.mp hcA).2
  · -- A.card = 2: A = {u, v}, pick w ∈ K \ {u, v}, splice Q2 (u→w in R\{v}) and Q1 (w→v in R\{u})
    have hAeq2 : A.card = 2 := by omega
    obtain ⟨u, v, huv, hAuv⟩ := Finset.card_eq_two.mp hAeq2
    have huA : u ∈ A := by rw [hAuv]; simp
    have hvA : v ∈ A := by rw [hAuv]; simp
    have huK : u ∈ K := (Finset.mem_filter.mp huA).1
    have hvK : v ∈ K := (Finset.mem_filter.mp hvA).1
    have hu_notC : u ∉ C.verts := (Finset.mem_sdiff.mp (Finset.mem_filter.mp huK).1).2
    have hv_notC : v ∉ C.verts := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvK).1).2
    -- Pick w ∈ K \ {u, v}
    have hKrem : ((K.erase u).erase v).Nonempty := by
      have hv_er : v ∈ K.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvK⟩
      have hcard : 1 ≤ ((K.erase u).erase v).card := by
        rw [Finset.card_erase_of_mem hv_er, Finset.card_erase_of_mem huK]; omega
      exact Finset.card_pos.mp hcard
    obtain ⟨w, hwE⟩ := hKrem
    have hwv : w ≠ v := (Finset.mem_erase.mp hwE).1
    have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hwE).2).1
    have hwK : w ∈ K := (Finset.mem_erase.mp (Finset.mem_erase.mp hwE).2).2
    have hwR : w ∈ R := (Finset.mem_filter.mp hwK).1
    have hxw : ReachIn G R x w := (Finset.mem_filter.mp hwK).2
    have hc0 : C.f ⟨0, by have := C.hm; omega⟩ ∈ C.verts := (CycleVec.mem_verts C).mpr ⟨_, rfl⟩
    -- Q1: path in R \ {u} from w to v
    obtain ⟨p1, hp1⟩ := (hTwo.2 u).2 w (Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩)
      _ (Finset.mem_erase.mpr ⟨fun h => hu_notC (h ▸ hc0), Finset.mem_univ _⟩)
    obtain ⟨a1, ha1RS, c1, hc1C, ha1c1, hwa1⟩ :=
      exists_first_hit_cycle C (Finset.univ.erase u) p1 (Finset.mem_sdiff.mp hwR).2 hc0 hp1
    have ha1_eq_v : a1 = v := by
      have ha1A : a1 ∈ A := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp ha1RS).1,
          reachIn_trans' hxw (reachIn_mono' Finset.inter_subset_left hwa1)⟩, c1, hc1C, ha1c1⟩
      rw [hAuv, Finset.mem_insert, Finset.mem_singleton] at ha1A
      exact ha1A.resolve_left (Finset.mem_erase.mp (Finset.mem_inter.mp ha1RS).2).1
    rw [ha1_eq_v] at hwa1
    obtain ⟨q1, Q1, hQ10, hQ1e, hQ1mem⟩ := exists_pathVec_of_reachIn hwa1
    -- Q2: path in R \ {v} from u to w (reversed from w to u)
    obtain ⟨p2, hp2⟩ := (hTwo.2 v).2 w (Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩)
      _ (Finset.mem_erase.mpr ⟨fun h => hv_notC (h ▸ hc0), Finset.mem_univ _⟩)
    obtain ⟨a2, ha2RS, c2, hc2C, ha2c2, hwa2⟩ :=
      exists_first_hit_cycle C (Finset.univ.erase v) p2 (Finset.mem_sdiff.mp hwR).2 hc0 hp2
    have ha2_eq_u : a2 = u := by
      have ha2A : a2 ∈ A := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp ha2RS).1,
          reachIn_trans' hxw (reachIn_mono' Finset.inter_subset_left hwa2)⟩, c2, hc2C, ha2c2⟩
      rw [hAuv, Finset.mem_insert, Finset.mem_singleton] at ha2A
      exact ha2A.resolve_right (Finset.mem_erase.mp (Finset.mem_inter.mp ha2RS).2).1
    rw [ha2_eq_u] at hwa2
    obtain ⟨q2, Q2, hQ20, hQ2e, hQ2mem⟩ := exists_pathVec_of_reachIn (reachIn_symm' hwa2)
    -- Find first index i0 on Q2 hitting the vertex set of Q1
    let hitSet : Finset (Fin (q2 + 1)) := Finset.univ.filter (fun i => ∃ j : Fin (q1 + 1), Q2.f i = Q1.f j)
    have hhit_ne : hitSet.Nonempty :=
      ⟨Fin.last q2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hQ2e.trans hQ10.symm⟩⟩
    let i0 : Fin (q2 + 1) := hitSet.min' hhit_ne
    have hi0_mem : i0 ∈ hitSet := Finset.min'_mem hitSet hhit_ne
    obtain ⟨j0, hj0_eq⟩ := (Finset.mem_filter.mp hi0_mem).2
    have hi0_lt : i0.1 < q2 + 1 := i0.2
    have hi0_min : ∀ i : Fin (q2 + 1), i.1 < i0.1 → ∀ j : Fin (q1 + 1), Q2.f i ≠ Q1.f j := by
      intro i hilt j heq
      have him : i ∈ hitSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, j, heq⟩
      have hle : i0 ≤ i := Finset.min'_le hitSet i him
      exact absurd hle (not_le.mpr hilt)
    have hi0_pos : 1 ≤ i0.1 := by
      by_contra h0
      have hi00 : i0 = 0 := Fin.ext (by change i0.1 = 0; omega)
      have hu_eq : u = Q1.f j0 := hQ20.symm.trans (hi00 ▸ hj0_eq)
      have hu_er := (Finset.mem_inter.mp (hQ1mem j0)).2
      exact (Finset.mem_erase.mp hu_er).1 hu_eq.symm
    have hj0_lt : j0.1 < q1 := by
      by_contra hge
      have hj0e : j0 = Fin.last q1 := Fin.ext (by dsimp [Fin.last]; omega)
      have hv_eq : Q2.f i0 = v := hj0_eq.trans (hj0e ▸ hQ1e)
      have hv_er := (Finset.mem_inter.mp (hQ2mem i0)).2
      exact (Finset.mem_erase.mp hv_er).1 hv_eq
    -- Splice Q2[0..i0] and Q1[j0..q1]
    let plen := i0.1 + (q1 - j0.1)
    let Pf : Fin (plen + 1) → V := fun t =>
      if h : t.1 ≤ i0.1 then Q2.f ⟨t.1, by omega⟩
      else Q1.f ⟨j0.1 + (t.1 - i0.1), by dsimp [plen] at t; omega⟩
    have hPfinj : Function.Injective Pf := by
      intro a b hab
      dsimp only [Pf] at hab
      by_cases ha : a.1 ≤ i0.1 <;> by_cases hb : b.1 ≤ i0.1
      · rw [dif_pos ha, dif_pos hb] at hab
        exact Fin.ext (by have := congrArg Fin.val (Q2.inj hab); dsimp at this; omega)
      · rw [dif_pos ha, dif_neg hb] at hab
        by_cases ha_eq : a.1 = i0.1
        · have hQ2i0 : (⟨a.1, by omega⟩ : Fin (q2 + 1)) = i0 := Fin.ext ha_eq
          rw [hQ2i0, hj0_eq] at hab
          have := congrArg Fin.val (Q1.inj hab); dsimp at this; omega
        · exact absurd hab (hi0_min ⟨a.1, by omega⟩ (by dsimp; omega) _)
      · rw [dif_neg ha, dif_pos hb] at hab
        by_cases hb_eq : b.1 = i0.1
        · have hQ2i0 : (⟨b.1, by omega⟩ : Fin (q2 + 1)) = i0 := Fin.ext hb_eq
          rw [hQ2i0, hj0_eq] at hab
          have := congrArg Fin.val (Q1.inj hab); dsimp at this; omega
        · exact absurd hab.symm (hi0_min ⟨b.1, by omega⟩ (by dsimp; omega) _)
      · rw [dif_neg ha, dif_neg hb] at hab
        exact Fin.ext (by have := congrArg Fin.val (Q1.inj hab); dsimp at this; omega)
    have hPfadj : ∀ t : Fin plen, G.Adj (Pf t.castSucc) (Pf t.succ) := by
      intro t
      by_cases ht1 : t.1 + 1 ≤ i0.1
      · have ha : (t.castSucc).1 ≤ i0.1 := by simp; omega
        have hb : (t.succ).1 ≤ i0.1 := by simp; omega
        simp only [Pf, dif_pos ha, dif_pos hb]
        exact Q2.adj ⟨t.1, by omega⟩
      · by_cases ht2 : t.1 = i0.1
        · have ha : (t.castSucc).1 ≤ i0.1 := by simp; omega
          have hb : ¬ (t.succ).1 ≤ i0.1 := by simp; omega
          simp only [Pf, dif_pos ha, dif_neg hb]
          have hQ2i0 : (⟨(t.castSucc).1, by omega⟩ : Fin (q2 + 1)) = i0 := Fin.ext ht2
          rw [hQ2i0, hj0_eq]
          have hQ1s : (⟨j0.1 + ((t.succ).1 - i0.1), by dsimp [plen] at t; omega⟩ : Fin (q1 + 1)) =
              (⟨j0.1, hj0_lt⟩ : Fin q1).succ := Fin.ext (by simp [Fin.succ]; omega)
          rw [hQ1s]
          exact Q1.adj ⟨j0.1, hj0_lt⟩
        · have ha : ¬ (t.castSucc).1 ≤ i0.1 := by simp; omega
          have hb : ¬ (t.succ).1 ≤ i0.1 := by simp; omega
          simp only [Pf, dif_neg ha, dif_neg hb]
          have hcs : (⟨j0.1 + ((t.castSucc).1 - i0.1), by dsimp [plen] at t; omega⟩ : Fin (q1 + 1)) =
              (⟨j0.1 + (t.1 - i0.1), by dsimp [plen] at t; omega⟩ : Fin q1).castSucc := rfl
          have hsc : (⟨j0.1 + ((t.succ).1 - i0.1), by dsimp [plen] at t; omega⟩ : Fin (q1 + 1)) =
              (⟨j0.1 + (t.1 - i0.1), by dsimp [plen] at t; omega⟩ : Fin q1).succ :=
            Fin.ext (by simp; omega)
          rw [hcs, hsc]
          exact Q1.adj ⟨j0.1 + (t.1 - i0.1), by dsimp [plen] at t; omega⟩
    let P : PathVec G plen := { f := Pf, inj := hPfinj, adj := hPfadj }
    refine ⟨plen, P, by dsimp [plen]; omega, fun t => ?_, ?_, ?_⟩
    · dsimp [P, Pf]; split_ifs
      · exact (Finset.mem_inter.mp (hQ2mem _)).1
      · exact (Finset.mem_inter.mp (hQ1mem _)).1
    · have hP0 : P.f 0 = u := by dsimp [P, Pf]; exact hQ20
      rw [hP0]; exact (Finset.mem_filter.mp huA).2
    · have hPe : P.f (Fin.last plen) = v := by
        dsimp [P, Pf, Fin.last]
        rw [dif_neg (by dsimp [plen]; omega)]
        have hidx : (⟨j0.1 + (plen - i0.1), by omega⟩ : Fin (q1 + 1)) = Fin.last q1 :=
          Fin.ext (by dsimp [plen, Fin.last]; omega)
        rw [hidx]; exact hQ1e
      rw [hPe]; exact (Finset.mem_filter.mp hvA).2

/-! ## Section C: Double-counting edges between `R` and `C` (G0) -/

/-- Double counting edges between `R = univ \ C.verts` and `C.verts`. -/
lemma sum_dC_eq_sum_dR_out {G : SimpleGraph V} [DecidableRel G.Adj]
    {ℓ : ℕ} (C : CycleVec G ℓ) :
    ∑ x ∈ Finset.univ \ C.verts, (G.neighborFinset x ∩ C.verts).card =
      ∑ c ∈ C.verts, (G.neighborFinset c \ C.verts).card := by
  have hL : ∀ x : V, (G.neighborFinset x ∩ C.verts).card =
      ∑ c ∈ C.verts, if G.Adj x c then 1 else 0 := by
    intro x; rw [Finset.sum_boole, Nat.cast_id]
    congr 1; ext c; simp [SimpleGraph.mem_neighborFinset, and_comm]
  have hR : ∀ c : V, (G.neighborFinset c \ C.verts).card =
      ∑ x ∈ Finset.univ \ C.verts, if G.Adj x c then 1 else 0 := by
    intro c; rw [Finset.sum_boole, Nat.cast_id]
    congr 1; ext x; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm, and_comm]
  simp_rw [hL, hR]
  exact Finset.sum_comm

/-- Corollary: `e(C, R) = ∑_{x ∈ R} d_C(x) ≤ ℓ`. -/
lemma sum_dC_le_len {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : ∀ v, G.degree v = 3) {ℓ : ℕ} (C : CycleVec G ℓ) :
    ∑ x ∈ Finset.univ \ C.verts, (G.neighborFinset x ∩ C.verts).card ≤ ℓ := by
  rw [sum_dC_eq_sum_dR_out C]
  calc ∑ c ∈ C.verts, (G.neighborFinset c \ C.verts).card
      ≤ ∑ _c ∈ C.verts, 1 := Finset.sum_le_sum fun c hc => by
        obtain ⟨i, rfl⟩ := (CycleVec.mem_verts C).mp hc
        exact nbr_out_card_le_one C hcubic i
    _ = C.verts.card := by simp
    _ = ℓ := C.card_verts

/-- Helper: index subset of `Fin ℓ` with no consecutive pair has size `≤ ℓ / 2`. -/
private lemma no_consec_fin_card_bound {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (J : Finset (Fin ℓ))
    (hno : ∀ i ∈ J, nextIdx i ∉ J) : 2 * J.card ≤ ℓ := by
  have hsub : J.image nextIdx ⊆ Finset.univ \ J := by
    intro j hj
    obtain ⟨i, hiJ, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hno i hiJ⟩
  have hinj : Function.Injective (nextIdx : Fin ℓ → Fin ℓ) := by
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp [nextIdx] at hval
    by_cases ha : a.1 + 1 = ℓ <;> by_cases hb : b.1 + 1 = ℓ
    · exact Fin.ext (by omega)
    · rw [ha, Nat.mod_self, Nat.mod_eq_of_lt (by omega : b.1 + 1 < ℓ)] at hval; omega
    · rw [hb, Nat.mod_self, Nat.mod_eq_of_lt (by omega : a.1 + 1 < ℓ)] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega : a.1 + 1 < ℓ), Nat.mod_eq_of_lt (by omega : b.1 + 1 < ℓ)] at hval
      exact Fin.ext (by omega)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective J hinj, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin] at hle
  omega

/-! ## Section D: `ℓ ≤ 5` unified exclusion -/

/-- No 2-connected cubic 12-vertex graph has longest cycle length `ℓ ≤ 5`. -/
theorem longest_cycle_not_le_5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTwo : IsTwoConnected G) (hcubic : ∀ v, G.degree v = 3) (hn : Fintype.card V = 12)
    {ℓ : ℕ} (C : CycleVec G ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec G ℓ'))
    (hℓ5 : ℓ ≤ 5) : False := by
  have hℓ3 : 3 ≤ ℓ := C.hm
  let R := Finset.univ \ C.verts
  have hRcard : R.card = 12 - ℓ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn, C.card_verts]
  obtain ⟨x, hxR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
  have hxnot : x ∉ C.verts := (Finset.mem_sdiff.mp hxR).2
  -- Show d_R(x) = 0; otherwise K(x) has ≥ 2 vertices ⇒ 2 attachments (K7) ⇒ p ≥ 1 path ⇒ 6 ≤ ℓ (K4)
  have hdR0 : (G.neighborFinset x \ C.verts).card = 0 := by
    by_contra hpos
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset x \ C.verts).card)
    have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp (Finset.mem_sdiff.mp hy).1
    have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, (Finset.mem_sdiff.mp hy).2⟩
    let K := R.filter (fun w => ReachIn G R x w)
    have hxK : x ∈ K := Finset.mem_filter.mpr ⟨hxR, reachIn_refl' hxR⟩
    have hyK : y ∈ K := Finset.mem_filter.mpr ⟨hyR, ⟨SimpleGraph.Walk.cons hxy .nil, fun w hw => by
      simp at hw; rcases hw with rfl | rfl <;> assumption⟩⟩
    have hK2 : 2 ≤ K.card := by
      have hsub : ({x, y} : Finset V) ⊆ K := by
        intro w hw; rw [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      have h2 : ({x, y} : Finset V).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simpa using hxy.ne), Finset.card_singleton]
      exact h2.symm.trans_le (Finset.card_le_card hsub)
    let A := K.filter (fun w => ∃ c ∈ C.verts, G.Adj w c)
    have hA2 : 2 ≤ A.card := twoConn_attach_card_ge_two hTwo C hxR hK2
    obtain ⟨u, huA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    obtain ⟨v, hvE⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem huA]; omega : 0 < (A.erase u).card)
    have hvu : v ≠ u := (Finset.mem_erase.mp hvE).1
    have hvA : v ∈ A := (Finset.mem_erase.mp hvE).2
    have huv_reach : ReachIn G R u v :=
      reachIn_trans' (reachIn_symm' (Finset.mem_filter.mp (Finset.mem_filter.mp huA).1).2)
        (Finset.mem_filter.mp (Finset.mem_filter.mp hvA).1).2
    obtain ⟨p, P, hP0, hPe, hPR⟩ := exists_pathVec_of_reachIn huv_reach
    have hp1 : 1 ≤ p := by
      by_contra h0; have hp0 : p = 0 := by omega
      subst hp0; exact hvu (hPe.symm.trans (by simpa [Fin.last] using hP0))
    obtain ⟨cu, hcuC, hucu⟩ := (Finset.mem_filter.mp huA).2
    obtain ⟨cv, hcvC, hvcv⟩ := (Finset.mem_filter.mp hvA).2
    obtain ⟨i, rfl⟩ := (CycleVec.mem_verts C).mp hcuC
    obtain ⟨j, rfl⟩ := (CycleVec.mem_verts C).mp hcvC
    have h6 := longest_cycle_path_len_le hcubic hp1 C hmax P (fun t => (Finset.mem_sdiff.mp (hPR t)).2)
      i j (hP0.symm ▸ hucu) (hPe.symm ▸ hvcv)
    omega
  -- Hence d_C(x) = 3, contradicting 2 * 3 ≤ ℓ ≤ 5
  have hdC3 : (G.neighborFinset x ∩ C.verts).card = 3 := by
    have := dC_add_dR_eq_three hcubic C x; omega
  let J : Finset (Fin ℓ) := Finset.univ.filter (fun i => G.Adj x (C.f i))
  have hJcard : J.card = 3 := by
    have himg : J.image C.f = G.neighborFinset x ∩ C.verts := by
      ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter, SimpleGraph.mem_neighborFinset, CycleVec.mem_verts, J]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i, rfl⟩
      · rintro ⟨hxv, i, rfl⟩; exact ⟨i, hxv, rfl⟩
    rw [← Finset.card_image_of_injective J C.inj, himg, hdC3]
  have hno : ∀ i ∈ J, nextIdx i ∉ J := fun i hi hni =>
    no_consecutive_nbr_of_longest C hmax hxnot i ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hni).2⟩
  have hle := no_consec_fin_card_bound (by omega) J hno
  omega

/-! ## Section E: `ℓ ∈ {6, 7}` unified zero-witness closure -/

/-- No 2-connected cubic 12-vertex graph has longest cycle length `ℓ ∈ {6, 7}`. -/
theorem longest_cycle_not_6_7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTwo : IsTwoConnected G) (hcubic : ∀ v, G.degree v = 3) (hn : Fintype.card V = 12)
    {ℓ : ℕ} (C : CycleVec G ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec G ℓ'))
    (hℓ67 : ℓ = 6 ∨ ℓ = 7) : False := by
  let R := Finset.univ \ C.verts
  have hRcard : R.card = 12 - ℓ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn, C.card_verts]
  -- Every x ∈ R has d_R(x) ≤ 1 (else |K(x)| ≥ 3 ⇒ p ≥ 2 path ⇒ 8 ≤ ℓ), so d_C(x) ≥ 2
  have hdC_ge2 : ∀ x ∈ R, 2 ≤ (G.neighborFinset x ∩ C.verts).card := by
    intro x hxR
    have hdR_le1 : (G.neighborFinset x \ C.verts).card ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ (G.neighborFinset x \ C.verts).card := by omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset x \ C.verts).card)
      obtain ⟨z, hzE⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hy]; omega : 0 < ((G.neighborFinset x \ C.verts).erase y).card)
      have hzy : z ≠ y := (Finset.mem_erase.mp hzE).1
      have hz := (Finset.mem_erase.mp hzE).2
      have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp (Finset.mem_sdiff.mp hy).1
      have hxz : G.Adj x z := (G.mem_neighborFinset x z).mp (Finset.mem_sdiff.mp hz).1
      have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, (Finset.mem_sdiff.mp hy).2⟩
      have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, (Finset.mem_sdiff.mp hz).2⟩
      let K := R.filter (fun w => ReachIn G R x w)
      have hxK : x ∈ K := Finset.mem_filter.mpr ⟨hxR, reachIn_refl' hxR⟩
      have hyK : y ∈ K := Finset.mem_filter.mpr ⟨hyR, ⟨SimpleGraph.Walk.cons hxy .nil, fun w hw => by
        simp at hw; rcases hw with rfl | rfl <;> assumption⟩⟩
      have hzK : z ∈ K := Finset.mem_filter.mpr ⟨hzR, ⟨SimpleGraph.Walk.cons hxz .nil, fun w hw => by
        simp at hw; rcases hw with rfl | rfl <;> assumption⟩⟩
      have hK3 : 3 ≤ K.card := by
        have hsub : ({x, y, z} : Finset V) ⊆ K := by
          intro w hw; rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        have hcard3 : ({x, y, z} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simpa using hzy.symm
          · simp [hxy.ne, hxz.ne]
        exact hcard3.symm.trans_le (Finset.card_le_card hsub)
      obtain ⟨p, P, hp2, hPR, ⟨c1, hc1C, h1⟩, ⟨c2, hc2C, h2⟩⟩ :=
        exists_path_len_ge2_of_K_card_ge3 hTwo C hxR hK3
      obtain ⟨i, rfl⟩ := (CycleVec.mem_verts C).mp hc1C
      obtain ⟨j, rfl⟩ := (CycleVec.mem_verts C).mp hc2C
      have h8 := longest_cycle_path_len_le hcubic (by omega) C hmax P
        (fun t => (Finset.mem_sdiff.mp (hPR t)).2) i j h1 h2
      omega
    have := dC_add_dR_eq_three hcubic C x
    omega
  have hlb : 2 * R.card ≤ ∑ x ∈ R, (G.neighborFinset x ∩ C.verts).card := by
    calc 2 * R.card = ∑ _x ∈ R, 2 := by simp [mul_comm]
      _ ≤ ∑ x ∈ R, (G.neighborFinset x ∩ C.verts).card := Finset.sum_le_sum hdC_ge2
  have hub : ∑ x ∈ R, (G.neighborFinset x ∩ C.verts).card ≤ ℓ := sum_dC_le_len hcubic C
  omega

/-! ## Section F: `ℓ = 8` zero-witness closure -/

private lemma cycDist8_ge4_unique (x y₁ y₂ : Fin 8)
    (h1 : 4 ≤ cycDistU 8 x.1 y₁.1) (h2 : 4 ≤ cycDistU 8 x.1 y₂.1) : y₁ = y₂ := by
  revert x y₁ y₂ h1 h2; decide

private lemma no_2K2_C8_C9 (ℓ : ℕ) (hℓ : ℓ = 8 ∨ ℓ = 9) (a1 a2 b1 b2 : Fin ℓ)
    (ha : 2 ≤ cycDistU ℓ a1.1 a2.1) (hb : 2 ≤ cycDistU ℓ b1.1 b2.1)
    (h11 : 3 ≤ cycDistU ℓ a1.1 b1.1) (h12 : 3 ≤ cycDistU ℓ a1.1 b2.1)
    (h21 : 3 ≤ cycDistU ℓ a2.1 b1.1) (h22 : 3 ≤ cycDistU ℓ a2.1 b2.1) : False := by
  rcases hℓ with rfl | rfl <;> revert a1 a2 b1 b2 ha hb h11 h12 h21 h22 <;> decide

private def adj4 (e01 e02 e03 e12 e13 e23 : Bool) (a b : Fin 4) : Bool :=
  match a.1, b.1 with
  | 0, 1 | 1, 0 => e01
  | 0, 2 | 2, 0 => e02
  | 0, 3 | 3, 0 => e03
  | 1, 2 | 2, 1 => e12
  | 1, 3 | 3, 1 => e13
  | 2, 3 | 3, 2 => e23
  | _, _ => false

private def deg4 (e01 e02 e03 e12 e13 e23 : Bool) (a : Fin 4) : ℕ :=
  (List.finRange 4).countP (fun b => adj4 e01 e02 e03 e12 e13 e23 a b)

/-- Every 4-vertex graph with `∑ deg ≥ 4` and at least one vertex of degree `< 3`
contains one of 4 forbidden patterns (proved by `decide` over 64 graphs). -/
private theorem fin4_graph_patterns (e01 e02 e03 e12 e13 e23 : Bool)
    (hsum : 4 ≤ deg4 e01 e02 e03 e12 e13 e23 0 + deg4 e01 e02 e03 e12 e13 e23 1 +
                deg4 e01 e02 e03 e12 e13 e23 2 + deg4 e01 e02 e03 e12 e13 e23 3)
    (hcon : ∃ a : Fin 4, deg4 e01 e02 e03 e12 e13 e23 a < 3) :
    (∃ a b c d : Fin 4, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      adj4 e01 e02 e03 e12 e13 e23 a b = true ∧ adj4 e01 e02 e03 e12 e13 e23 b c = true ∧
      adj4 e01 e02 e03 e12 e13 e23 c d = true ∧
      deg4 e01 e02 e03 e12 e13 e23 a < 3 ∧ deg4 e01 e02 e03 e12 e13 e23 d < 3) ∨
    (∃ a b c : Fin 4, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      adj4 e01 e02 e03 e12 e13 e23 a b = true ∧ adj4 e01 e02 e03 e12 e13 e23 b c = true ∧
      deg4 e01 e02 e03 e12 e13 e23 a < 3 ∧ deg4 e01 e02 e03 e12 e13 e23 c ≤ 1) ∨
    (∃ a b c : Fin 4, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      adj4 e01 e02 e03 e12 e13 e23 a b = true ∧ adj4 e01 e02 e03 e12 e13 e23 b c = true ∧
      adj4 e01 e02 e03 e12 e13 e23 a c = true ∧
      deg4 e01 e02 e03 e12 e13 e23 a < 3 ∧ deg4 e01 e02 e03 e12 e13 e23 b < 3 ∧
      deg4 e01 e02 e03 e12 e13 e23 c < 3) ∨
    (∃ a b : Fin 4, a ≠ b ∧ adj4 e01 e02 e03 e12 e13 e23 a b = true ∧
      deg4 e01 e02 e03 e12 e13 e23 a ≤ 1 ∧ deg4 e01 e02 e03 e12 e13 e23 b ≤ 1) := by
  revert e01 e02 e03 e12 e13 e23 hsum hcon
  decide

/-- Extract one cycle index adjacent to `v` when `1 ≤ d_C(v)`. -/
private lemma exists_cycle_idx_of_dC_ge1 {G : SimpleGraph V} [DecidableRel G.Adj]
    {ℓ : ℕ} (C : CycleVec G ℓ) {v : V} (h : 1 ≤ (G.neighborFinset v ∩ C.verts).card) :
    ∃ i : Fin ℓ, G.Adj v (C.f i) := by
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ C.verts).card)
  obtain ⟨i, rfl⟩ := (CycleVec.mem_verts C).mp (Finset.mem_inter.mp hc).2
  exact ⟨i, (G.mem_neighborFinset v (C.f i)).mp (Finset.mem_inter.mp hc).1⟩

/-- Extract two distinct cycle indices adjacent to `v` when `2 ≤ d_C(v)`. -/
private lemma exists_two_cycle_idx_of_dC_ge2 {G : SimpleGraph V} [DecidableRel G.Adj]
    {ℓ : ℕ} (C : CycleVec G ℓ) {v : V} (h : 2 ≤ (G.neighborFinset v ∩ C.verts).card) :
    ∃ i j : Fin ℓ, i ≠ j ∧ G.Adj v (C.f i) ∧ G.Adj v (C.f j) := by
  obtain ⟨c1, hc1⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ C.verts).card)
  obtain ⟨c2, hc2E⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hc1]; omega : 0 < ((G.neighborFinset v ∩ C.verts).erase c1).card)
  have hc21 : c2 ≠ c1 := (Finset.mem_erase.mp hc2E).1
  have hc2 := (Finset.mem_erase.mp hc2E).2
  obtain ⟨i, rfl⟩ := (CycleVec.mem_verts C).mp (Finset.mem_inter.mp hc1).2
  obtain ⟨j, rfl⟩ := (CycleVec.mem_verts C).mp (Finset.mem_inter.mp hc2).2
  exact ⟨i, j, fun hij => hc21 (congrArg C.f hij.symm),
    (G.mem_neighborFinset v (C.f i)).mp (Finset.mem_inter.mp hc1).1,
    (G.mem_neighborFinset v (C.f j)).mp (Finset.mem_inter.mp hc2).1⟩

/-- No connected cubic 12-vertex graph has longest cycle length `ℓ = 8`. -/
theorem longest_cycle_not_8 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hcubic : ∀ v, G.degree v = 3) (hn : Fintype.card V = 12)
    (C : CycleVec G 8) (hmax : ∀ ℓ', 8 < ℓ' → IsEmpty (CycleVec G ℓ')) : False := by
  let R := Finset.univ \ C.verts
  have hRcard : R.card = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn, C.card_verts]
  have hFcard : Fintype.card {v : V // v ∈ R} = 4 := by rw [Fintype.card_coe, hRcard]
  let e : Fin 4 ≃ {v : V // v ∈ R} := (Fintype.equivFinOfCardEq hFcard).symm
  let r : Fin 4 → V := fun a => (e a).1
  have hr_out : ∀ a : Fin 4, r a ∉ C.verts := fun a => (Finset.mem_sdiff.mp (e a).2).2
  have hr_inj : Function.Injective r := fun a b hab => e.injective (Subtype.ext hab)
  let e01 : Bool := decide (G.Adj (r 0) (r 1))
  let e02 : Bool := decide (G.Adj (r 0) (r 2))
  let e03 : Bool := decide (G.Adj (r 0) (r 3))
  let e12 : Bool := decide (G.Adj (r 1) (r 2))
  let e13 : Bool := decide (G.Adj (r 1) (r 3))
  let e23 : Bool := decide (G.Adj (r 2) (r 3))
  have hadj_iff : ∀ a b : Fin 4, adj4 e01 e02 e03 e12 e13 e23 a b = true ↔ G.Adj (r a) (r b) := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      (simp only [adj4, e01, e02, e03, e12, e13, e23, decide_eq_true_eq, Bool.false_eq_true, false_iff];
       try exact Iff.rfl;
       try (constructor <;> exact SimpleGraph.Adj.symm);
       try exact G.loopless.irrefl _)
  have hdeg_eq : ∀ a : Fin 4, deg4 e01 e02 e03 e12 e13 e23 a = (G.neighborFinset (r a) \ C.verts).card := by
    intro a
    dsimp [deg4]
    rw [List.countP_eq_length_filter]
    have hnd : ((List.finRange 4).filter (fun b => adj4 e01 e02 e03 e12 e13 e23 a b)).Nodup :=
      (List.nodup_finRange 4).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    let S := ((List.finRange 4).filter (fun b => adj4 e01 e02 e03 e12 e13 e23 a b)).toFinset
    have himg : S.image r = G.neighborFinset (r a) \ C.verts := by
      ext v
      simp only [Finset.mem_image, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, S]
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact ⟨(hadj_iff a b).mp hb, hr_out b⟩
      · rintro ⟨hav, hvC⟩
        have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvC⟩
        refine ⟨e.symm ⟨v, hvR⟩, ?_, ?_⟩
        · have hr_eq : r (e.symm ⟨v, hvR⟩) = v := congrArg Subtype.val (e.apply_symm_apply ⟨v, hvR⟩)
          exact (hadj_iff a _).mpr (hr_eq.symm ▸ hav)
        · exact congrArg Subtype.val (e.apply_symm_apply ⟨v, hvR⟩)
    rw [← Finset.card_image_of_injective S hr_inj, himg]
  -- Double counting gives ∑ deg4 ≥ 4
  have hsum4 : 4 ≤ deg4 e01 e02 e03 e12 e13 e23 0 + deg4 e01 e02 e03 e12 e13 e23 1 +
                   deg4 e01 e02 e03 e12 e13 e23 2 + deg4 e01 e02 e03 e12 e13 e23 3 := by
    have hsum_R : ∑ x ∈ R, ((G.neighborFinset x ∩ C.verts).card + (G.neighborFinset x \ C.verts).card) = 12 := by
      rw [Finset.sum_congr rfl (fun x _ => dC_add_dR_eq_three hcubic C x), Finset.sum_const, smul_eq_mul, hRcard]
    rw [Finset.sum_add_distrib] at hsum_R
    have hle8 : ∑ x ∈ R, (G.neighborFinset x ∩ C.verts).card ≤ 8 := sum_dC_le_len hcubic C
    have hR_sum_eq : ∑ x ∈ R, (G.neighborFinset x \ C.verts).card =
        ∑ a : Fin 4, (G.neighborFinset (r a) \ C.verts).card := by
      rw [← Finset.sum_coe_sort R]
      exact (Equiv.sum_comp e (fun v : {v // v ∈ R} => (G.neighborFinset v.1 \ C.verts).card)).symm
    have hfin4 : ∑ a : Fin 4, (G.neighborFinset (r a) \ C.verts).card =
        deg4 e01 e02 e03 e12 e13 e23 0 + deg4 e01 e02 e03 e12 e13 e23 1 +
        deg4 e01 e02 e03 e12 e13 e23 2 + deg4 e01 e02 e03 e12 e13 e23 3 := by
      simp only [Fin.sum_univ_four, hdeg_eq]
    omega
  -- Connectedness gives ∃ a, deg4 a < 3
  have hcon : ∃ a : Fin 4, deg4 e01 e02 e03 e12 e13 e23 a < 3 := by
    obtain ⟨w⟩ := hConn (r 0) (C.f ⟨0, by norm_num⟩)
    obtain ⟨u, huRS, c, hcC, huc, _⟩ := exists_first_hit_cycle C Finset.univ w (hr_out 0)
      ((CycleVec.mem_verts C).mpr ⟨_, rfl⟩) (fun _ _ => Finset.mem_univ _)
    have huR : u ∈ R := (Finset.mem_inter.mp huRS).1
    let a := e.symm ⟨u, huR⟩
    have hra : r a = u := congrArg Subtype.val (e.apply_symm_apply ⟨u, huR⟩)
    refine ⟨a, ?_⟩
    rw [hdeg_eq a, hra]
    have hdC1 : 1 ≤ (G.neighborFinset u ∩ C.verts).card :=
      Finset.card_pos.mpr ⟨c, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u c).mpr huc, hcC⟩⟩
    have := dC_add_dR_eq_three hcubic C u
    omega
  -- Apply the 64-graph dichotomy
  rcases fin4_graph_patterns e01 e02 e03 e12 e13 e23 hsum4 hcon with
    ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, h1, h2, h3, hda, hdd⟩ |
    ⟨a, b, c, hab, hac, hbc, h1, h2, hda, hdc⟩ |
    ⟨a, b, c, hab, hac, hbc, h1, h2, h3, hda, hdb, hdc⟩ |
    ⟨a, b, hab, h1, hda, hdb⟩
  · -- Pattern 1: p = 3 path a-b-c-d with deg a < 3 and deg d < 3 ⇒ 10 ≤ 8
    have hda' : 1 ≤ (G.neighborFinset (r a) ∩ C.verts).card := by
      have := hdeg_eq a; have := dC_add_dR_eq_three hcubic C (r a); omega
    have hdd' : 1 ≤ (G.neighborFinset (r d) ∩ C.verts).card := by
      have := hdeg_eq d; have := dC_add_dR_eq_three hcubic C (r d); omega
    obtain ⟨i, hi⟩ := exists_cycle_idx_of_dC_ge1 C hda'
    obtain ⟨j, hj⟩ := exists_cycle_idx_of_dC_ge1 C hdd'
    let P : PathVec G 3 :=
      { f := fun t => if t.1 = 0 then r a else if t.1 = 1 then r b else if t.1 = 2 then r c else r d
        inj := fun x y hxy => by
          dsimp only at hxy
          fin_cases x <;> fin_cases y <;> simp at hxy ⊢
          · exact absurd (hr_inj hxy) hab
          · exact absurd (hr_inj hxy) hac
          · exact absurd (hr_inj hxy) had
          · exact absurd (hr_inj hxy) hab.symm
          · exact absurd (hr_inj hxy) hbc
          · exact absurd (hr_inj hxy) hbd
          · exact absurd (hr_inj hxy) hac.symm
          · exact absurd (hr_inj hxy) hbc.symm
          · exact absurd (hr_inj hxy) hcd
          · exact absurd (hr_inj hxy) had.symm
          · exact absurd (hr_inj hxy) hbd.symm
          · exact absurd (hr_inj hxy) hcd.symm
        adj := fun t => by
          fin_cases t
          · exact (hadj_iff a b).mp h1
          · exact (hadj_iff b c).mp h2
          · exact (hadj_iff c d).mp h3 }
    have hPout : ∀ t : Fin 4, P.f t ∉ C.verts := fun t => by
      fin_cases t <;> exact hr_out _
    have h10 := longest_cycle_path_len_le hcubic (by omega) C hmax P hPout i j hi hj
    omega
  · -- Pattern 2: p = 2 path a-b-c with deg a < 3 and deg c ≤ 1 ⇒ 2 distinct C-nbrs of c at dist ≥ 4 from C-nbr of a
    have hda' : 1 ≤ (G.neighborFinset (r a) ∩ C.verts).card := by
      have := hdeg_eq a; have := dC_add_dR_eq_three hcubic C (r a); omega
    have hdc' : 2 ≤ (G.neighborFinset (r c) ∩ C.verts).card := by
      have := hdeg_eq c; have := dC_add_dR_eq_three hcubic C (r c); omega
    obtain ⟨i, hi⟩ := exists_cycle_idx_of_dC_ge1 C hda'
    obtain ⟨j1, j2, hj12, hj1, hj2⟩ := exists_two_cycle_idx_of_dC_ge2 C hdc'
    have hd1 := longest_cycle_p2_dist_ge4 hcubic C hmax (hr_out a) (hr_out b) (hr_out c)
      (fun h => hac (hr_inj h)) ((hadj_iff a b).mp h1) ((hadj_iff b c).mp h2) hi hj1
    have hd2 := longest_cycle_p2_dist_ge4 hcubic C hmax (hr_out a) (hr_out b) (hr_out c)
      (fun h => hac (hr_inj h)) ((hadj_iff a b).mp h1) ((hadj_iff b c).mp h2) hi hj2
    exact hj12 (cycDist8_ge4_unique i j1 j2 hd1 hd2)
  · -- Pattern 3: triangle a-b-c with all deg < 3 ⇒ b and c have distinct C-nbrs both at dist ≥ 4 from C-nbr of a
    have hda' : 1 ≤ (G.neighborFinset (r a) ∩ C.verts).card := by
      have := hdeg_eq a; have := dC_add_dR_eq_three hcubic C (r a); omega
    have hdb' : 1 ≤ (G.neighborFinset (r b) ∩ C.verts).card := by
      have := hdeg_eq b; have := dC_add_dR_eq_three hcubic C (r b); omega
    have hdc' : 1 ≤ (G.neighborFinset (r c) ∩ C.verts).card := by
      have := hdeg_eq c; have := dC_add_dR_eq_three hcubic C (r c); omega
    obtain ⟨i, hi⟩ := exists_cycle_idx_of_dC_ge1 C hda'
    obtain ⟨jb, hjb⟩ := exists_cycle_idx_of_dC_ge1 C hdb'
    obtain ⟨jc, hjc⟩ := exists_cycle_idx_of_dC_ge1 C hdc'
    have hjbc : jb ≠ jc :=
      cycle_nbr_ne_of_outside_ne hcubic C (hr_out b) (hr_out c) (fun h => hbc (hr_inj h)) hjb hjc
    have hd1 := longest_cycle_p2_dist_ge4 hcubic C hmax (hr_out a) (hr_out c) (hr_out b)
      (fun h => hab (hr_inj h)) ((hadj_iff a c).mp h3) ((hadj_iff b c).mp h2).symm hi hjb
    have hd2 := longest_cycle_p2_dist_ge4 hcubic C hmax (hr_out a) (hr_out b) (hr_out c)
      (fun h => hac (hr_inj h)) ((hadj_iff a b).mp h1) ((hadj_iff b c).mp h2) hi hjc
    exact hjbc (cycDist8_ge4_unique i jb jc hd1 hd2)
  · -- Pattern 4: edge a-b with deg a ≤ 1 and deg b ≤ 1 ⇒ no_2K2_C8_C9
    have hda' : 2 ≤ (G.neighborFinset (r a) ∩ C.verts).card := by
      have := hdeg_eq a; have := dC_add_dR_eq_three hcubic C (r a); omega
    have hdb' : 2 ≤ (G.neighborFinset (r b) ∩ C.verts).card := by
      have := hdeg_eq b; have := dC_add_dR_eq_three hcubic C (r b); omega
    obtain ⟨a1, a2, ha12, ha1, ha2⟩ := exists_two_cycle_idx_of_dC_ge2 C hda'
    obtain ⟨b1, b2, hb12, hb1, hb2⟩ := exists_two_cycle_idx_of_dC_ge2 C hdb'
    exact no_2K2_C8_C9 8 (Or.inl rfl) a1 a2 b1 b2
      (longest_cycle_same_out_dist_ge2 C hmax (hr_out a) ha12 ha1 ha2)
      (longest_cycle_same_out_dist_ge2 C hmax (hr_out b) hb12 hb1 hb2)
      (longest_cycle_edge_dist_ge3 hcubic C hmax (hr_out a) (hr_out b) ((hadj_iff a b).mp h1) ha1 hb1)
      (longest_cycle_edge_dist_ge3 hcubic C hmax (hr_out a) (hr_out b) ((hadj_iff a b).mp h1) ha1 hb2)
      (longest_cycle_edge_dist_ge3 hcubic C hmax (hr_out a) (hr_out b) ((hadj_iff a b).mp h1) ha2 hb1)
      (longest_cycle_edge_dist_ge3 hcubic C hmax (hr_out a) (hr_out b) ((hadj_iff a b).mp h1) ha2 hb2)

/-! ## Section G: `ℓ = 9` closure via `l9Data` (132 Hamiltonian witnesses) -/

private lemma no_K3_C9 (a b c : Fin 9)
    (hab : 4 ≤ cycDistU 9 a.1 b.1) (hbc : 4 ≤ cycDistU 9 b.1 c.1) (hac : 4 ≤ cycDistU 9 a.1 c.1) :
    False := by
  revert a b c hab hbc hac; decide

private lemma no_P3_C9 (a b1 b2 : Fin 9)
    (hb : 2 ≤ cycDistU 9 b1.1 b2.1) (h1 : 4 ≤ cycDistU 9 a.1 b1.1) (h2 : 4 ≤ cycDistU 9 a.1 b2.1) :
    False := by
  revert a b1 b2 hb h1 h2; decide

/-- No cubic 12-vertex graph has longest cycle length `ℓ = 9`. -/
theorem longest_cycle_not_9 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : ∀ v, G.degree v = 3) (hn : Fintype.card V = 12)
    (C : CycleVec G 9) (hmax : ∀ ℓ', 9 < ℓ' → IsEmpty (CycleVec G ℓ')) : False := by
  let R := Finset.univ \ C.verts
  have hRcard : R.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn, C.card_verts]
  have hFcard : Fintype.card {v : V // v ∈ R} = 3 := by rw [Fintype.card_coe, hRcard]
  let e : Fin 3 ≃ {v : V // v ∈ R} := (Fintype.equivFinOfCardEq hFcard).symm
  let r : Fin 3 → V := fun a => (e a).1
  have hr_out : ∀ a : Fin 3, r a ∉ C.verts := fun a => (Finset.mem_sdiff.mp (e a).2).2
  have hr_inj : Function.Injective r := fun a b hab => e.injective (Subtype.ext hab)
  have hR_dR_le2 : ∀ a : Fin 3, (G.neighborFinset (r a) \ C.verts).card ≤ 2 := by
    intro a
    have hsub : G.neighborFinset (r a) \ C.verts ⊆ R.erase (r a) := by
      intro w hw
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, (Finset.mem_sdiff.mp hw).2⟩⟩
      exact ((G.mem_neighborFinset (r a) w).mp (Finset.mem_sdiff.mp hw).1).ne.symm
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (e a).2, hRcard] at hle
    exact hle
  -- Helper: if r a is not adjacent to r c (for distinct a, c), then d_R(r a) ≤ 1 hence d_C(r a) ≥ 2
  have hdC_ge2_of_not_adj : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → ¬ G.Adj (r a) (r c) →
      2 ≤ (G.neighborFinset (r a) ∩ C.verts).card := by
    intro a b c hab hac hbc hnac
    have hsub : G.neighborFinset (r a) \ C.verts ⊆ {r b} := by
      intro w hw
      have haw : G.Adj (r a) w := (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hw).1
      have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, (Finset.mem_sdiff.mp hw).2⟩
      let k := e.symm ⟨w, hwR⟩
      have hrk : r k = w := congrArg Subtype.val (e.apply_symm_apply ⟨w, hwR⟩)
      rw [Finset.mem_singleton, ← hrk]
      have hka : k ≠ a := fun h => G.loopless.irrefl (r a) (by rw [← hrk, h] at haw; exact haw)
      have hkc : k ≠ c := fun h => hnac (by rw [← hrk, h] at haw; exact haw)
      have hkb : k = b := by omega
      rw [hkb]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    have := dC_add_dR_eq_three hcubic C (r a)
    omega
  -- Helper: eliminate a P_3 (r a ~ r b ~ r c) when ¬ r a ~ r c
  have hno_P3 : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      G.Adj (r a) (r b) → G.Adj (r b) (r c) → ¬ G.Adj (r a) (r c) → False := by
    intro a b c hab hac hbc h1 h2 hnac
    have hda := hdC_ge2_of_not_adj a b c hab hac hbc hnac
    have hdc := hdC_ge2_of_not_adj c b a hbc.symm hac.symm hab.symm (fun h => hnac h.symm)
    obtain ⟨i, hi⟩ := exists_cycle_idx_of_dC_ge1 C (by omega : 1 ≤ (G.neighborFinset (r a) ∩ C.verts).card)
    obtain ⟨j1, j2, hj12, hj1, hj2⟩ := exists_two_cycle_idx_of_dC_ge2 C hdc
    exact no_P3_C9 i j1 j2
      (longest_cycle_same_out_dist_ge2 C hmax (hr_out c) hj12 hj1 hj2)
      (longest_cycle_p2_dist_ge4 hcubic C hmax (hr_out a) (hr_out b) (hr_out c) (fun h => hac (hr_inj h)) h1 h2 hi hj1)
      (longest_cycle_p2_dist_ge4 hcubic C hmax (hr_out a) (hr_out b) (hr_out c) (fun h => hac (hr_inj h)) h1 h2 hi hj2)
  -- Helper: eliminate an isolated edge (r a ~ r b, neither adj to r c)
  have hno_K2 : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      G.Adj (r a) (r b) → ¬ G.Adj (r a) (r c) → ¬ G.Adj (r b) (r c) → False := by
    intro a b c hab hac hbc h1 hnac hnbc
    have hda := hdC_ge2_of_not_adj a b c hab hac hbc hnac
    have hdb := hdC_ge2_of_not_adj b a c hab.symm hbc hac hnbc
    obtain ⟨a1, a2, ha12, ha1, ha2⟩ := exists_two_cycle_idx_of_dC_ge2 C hda
    obtain ⟨b1, b2, hb12, hb1, hb2⟩ := exists_two_cycle_idx_of_dC_ge2 C hdb
    exact no_2K2_C8_C9 9 (Or.inr rfl) a1 a2 b1 b2
      (longest_cycle_same_out_dist_ge2 C hmax (hr_out a) ha12 ha1 ha2)
      (longest_cycle_same_out_dist_ge2 C hmax (hr_out b) hb12 hb1 hb2)
      (longest_cycle_edge_dist_ge3 hcubic C hmax (hr_out a) (hr_out b) h1 ha1 hb1)
      (longest_cycle_edge_dist_ge3 hcubic C hmax (hr_out a) (hr_out b) h1 ha1 hb2)
      (longest_cycle_edge_dist_ge3 hcubic C hmax (hr_out a) (hr_out b) h1 ha2 hb1)
      (longest_cycle_edge_dist_ge3 hcubic C hmax (hr_out a) (hr_out b) h1 ha2 hb2)
  -- Step 1: R is an independent set (no edges inside R)
  have hR_indep : ∀ a b : Fin 3, ¬ G.Adj (r a) (r b) := by
    have hno012 : ¬ (G.Adj (r 0) (r 1) ∧ G.Adj (r 1) (r 2) ∧ G.Adj (r 0) (r 2)) := by
      rintro ⟨h01, h12, h02⟩
      have hd0 : 1 ≤ (G.neighborFinset (r 0) ∩ C.verts).card := by
        have := hR_dR_le2 0; have := dC_add_dR_eq_three hcubic C (r 0); omega
      have hd1 : 1 ≤ (G.neighborFinset (r 1) ∩ C.verts).card := by
        have := hR_dR_le2 1; have := dC_add_dR_eq_three hcubic C (r 1); omega
      have hd2 : 1 ≤ (G.neighborFinset (r 2) ∩ C.verts).card := by
        have := hR_dR_le2 2; have := dC_add_dR_eq_three hcubic C (r 2); omega
      obtain ⟨i0, hi0⟩ := exists_cycle_idx_of_dC_ge1 C hd0
      obtain ⟨i1, hi1⟩ := exists_cycle_idx_of_dC_ge1 C hd1
      obtain ⟨i2, hi2⟩ := exists_cycle_idx_of_dC_ge1 C hd2
      exact no_K3_C9 i0 i1 i2
        (longest_cycle_p2_dist_ge4 hcubic C hmax (hr_out 0) (hr_out 2) (hr_out 1)
          (fun h => absurd (hr_inj h) (by decide)) h02 h12.symm hi0 hi1)
        (longest_cycle_p2_dist_ge4 hcubic C hmax (hr_out 1) (hr_out 0) (hr_out 2)
          (fun h => absurd (hr_inj h) (by decide)) h01.symm h02 hi1 hi2)
        (longest_cycle_p2_dist_ge4 hcubic C hmax (hr_out 0) (hr_out 1) (hr_out 2)
          (fun h => absurd (hr_inj h) (by decide)) h01 h12 hi0 hi2)
    have h01 : ¬ G.Adj (r 0) (r 1) := fun h => by
      by_cases h12 : G.Adj (r 1) (r 2)
      · by_cases h02 : G.Adj (r 0) (r 2)
        · exact hno012 ⟨h, h12, h02⟩
        · exact hno_P3 0 1 2 (by decide) (by decide) (by decide) h h12 h02
      · by_cases h02 : G.Adj (r 0) (r 2)
        · exact hno_P3 1 0 2 (by decide) (by decide) (by decide) h.symm h02 h12
        · exact hno_K2 0 1 2 (by decide) (by decide) (by decide) h h02 h12
    have h12 : ¬ G.Adj (r 1) (r 2) := fun h => by
      by_cases h02 : G.Adj (r 0) (r 2)
      · exact hno_P3 1 2 0 (by decide) (by decide) (by decide) h h02.symm (fun h' => h01 h'.symm)
      · exact hno_K2 1 2 0 (by decide) (by decide) (by decide) h (fun h' => h01 h'.symm) (fun h' => h02 h'.symm)
    have h02 : ¬ G.Adj (r 0) (r 2) := fun h =>
      hno_K2 0 2 1 (by decide) (by decide) (by decide) h h01 (fun h' => h12 h'.symm)
    intro a b
    fin_cases a <;> fin_cases b
    · exact G.loopless.irrefl _
    · exact h01
    · exact h02
    · exact fun h => h01 h.symm
    · exact G.loopless.irrefl _
    · exact h12
    · exact fun h => h02 h.symm
    · exact fun h => h12 h.symm
    · exact G.loopless.irrefl _
  -- Step 2: Every r k has d_C(r k) = 3, and every C.f i has exactly one neighbor in R
  have hr_dC3 : ∀ k : Fin 3, (G.neighborFinset (r k) ∩ C.verts).card = 3 := by
    intro k
    have hdR0 : (G.neighborFinset (r k) \ C.verts).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      have hkw : G.Adj (r k) w := (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hw).1
      have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, (Finset.mem_sdiff.mp hw).2⟩
      let j := e.symm ⟨w, hwR⟩
      have hrj : r j = w := congrArg Subtype.val (e.apply_symm_apply ⟨w, hwR⟩)
      exact hR_indep k j (hrj.symm ▸ hkw)
    have := dC_add_dR_eq_three hcubic C (r k)
    omega
  have hsum_out9 : ∑ c ∈ C.verts, (G.neighborFinset c \ C.verts).card = 9 := by
    rw [← sum_dC_eq_sum_dR_out C, ← Finset.sum_coe_sort R,
        ← Equiv.sum_comp e (fun v : {v // v ∈ R} => (G.neighborFinset v.1 ∩ C.verts).card)]
    simp [r, hr_dC3]
  have hC_out1 : ∀ i : Fin 9, (G.neighborFinset (C.f i) \ C.verts).card = 1 := by
    intro i
    by_contra hne
    have hle := nbr_out_card_le_one C hcubic i
    have h0 : (G.neighborFinset (C.f i) \ C.verts).card = 0 := by omega
    have hsum_lt : ∑ c ∈ C.verts, (G.neighborFinset c \ C.verts).card ≤ 8 := by
      have hsplit := Finset.add_sum_erase C.verts (fun c => (G.neighborFinset c \ C.verts).card)
        ((CycleVec.mem_verts C).mpr ⟨i, rfl⟩)
      have hrest : ∑ c ∈ C.verts.erase (C.f i), (G.neighborFinset c \ C.verts).card ≤
          (C.verts.erase (C.f i)).card := by
        calc ∑ c ∈ C.verts.erase (C.f i), (G.neighborFinset c \ C.verts).card
            ≤ ∑ _c ∈ C.verts.erase (C.f i), 1 := Finset.sum_le_sum fun c hc => by
              obtain ⟨j, rfl⟩ := (CycleVec.mem_verts C).mp (Finset.mem_erase.mp hc).2
              exact nbr_out_card_le_one C hcubic j
          _ = (C.verts.erase (C.f i)).card := by simp
      have hcard_er : (C.verts.erase (C.f i)).card = 8 := by
        rw [Finset.card_erase_of_mem ((CycleVec.mem_verts C).mpr ⟨i, rfl⟩), C.card_verts]
      omega
    omega
  -- Define coloring col : Fin 9 → Fin 3
  have hex_col : ∀ i : Fin 9, ∃ k : Fin 3, G.Adj (C.f i) (r k) := by
    intro i
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [hC_out1 i]; norm_num : 0 < (G.neighborFinset (C.f i) \ C.verts).card)
    have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, (Finset.mem_sdiff.mp hw).2⟩
    refine ⟨e.symm ⟨w, hwR⟩, ?_⟩
    have hr_eq : r (e.symm ⟨w, hwR⟩) = w := congrArg Subtype.val (e.apply_symm_apply ⟨w, hwR⟩)
    exact hr_eq.symm ▸ (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hw).1
  choose col hcol using hex_col
  have hcol_uniq : ∀ (i : Fin 9) (k : Fin 3), G.Adj (C.f i) (r k) → k = col i := by
    intro i k hadj
    by_contra hne
    have h1 := cycle_nbr_ne_of_outside_ne hcubic C (hr_out k) (hr_out (col i))
      (fun h => hne (hr_inj h)) hadj.symm (hcol i).symm
    exact h1 rfl
  have hprop : ∀ i : Fin 9, col i ≠ col ⟨(i.1 + 1) % 9, Nat.mod_lt _ (by norm_num)⟩ := by
    intro i heq
    have h1 : G.Adj (r (col i)) (C.f i) := (hcol i).symm
    have h2 : G.Adj (r (col i)) (C.f (nextIdx i)) := by
      have := (hcol (nextIdx i)).symm
      simpa [nextIdx, heq] using this
    exact no_consecutive_nbr_of_longest C hmax (hr_out (col i)) i ⟨h1, h2⟩
  have hbal : ∀ k : Fin 3, (Finset.univ.filter (fun i : Fin 9 => col i = k)).card = 3 := by
    intro k
    have himg : (Finset.univ.filter (fun i : Fin 9 => col i = k)).image C.f =
        G.neighborFinset (r k) ∩ C.verts := by
      ext v
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter, SimpleGraph.mem_neighborFinset, CycleVec.mem_verts]
      constructor
      · rintro ⟨i, rfl, rfl⟩
        exact ⟨(hcol i).symm, i, rfl⟩
      · rintro ⟨hkv, i, rfl⟩
        exact ⟨i, (hcol_uniq i k hkv.symm).symm, rfl⟩
    rw [← Finset.card_image_of_injective _ C.inj, himg, hr_dC3 k]
  -- Step 3: Pull the verified Hamiltonian cycle witness from `l9Data`
  obtain ⟨cyc, hvalid⟩ := exists_l9_witness col hprop hbal
  let L : List Nat := List.ofFn (fun i : Fin 9 => (col i).1)
  have hLgetD : ∀ u : Nat, (hu : u < 9) → L.getD u 99 = (col ⟨u, hu⟩).1 := by
    intro u hu
    have hlen : u < L.length := by simp [L, hu]
    simp only [List.getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    exact List.getElem_ofFn hu
  have hall12 : (List.range 12).all (fun t =>
      let u := cyc.getD t 99
      let v := cyc.getD ((t + 1) % 12) 99
      (u < 12) && l9Edge L u v &&
      (List.range 12).all (fun s => (t == s) || (u != cyc.getD s 99))) = true := by
    simp only [checkL9Entry, Bool.and_eq_true] at hvalid
    exact hvalid.2
  have ht_info : ∀ t : Fin 12,
      cyc.getD t.1 99 < 12 ∧
      l9Edge L (cyc.getD t.1 99) (cyc.getD ((t.1 + 1) % 12) 99) = true ∧
      ∀ s : Fin 12, t ≠ s → cyc.getD t.1 99 ≠ cyc.getD s.1 99 := by
    intro t
    have h1 := (List.all_eq_true.mp hall12) t.1 (List.mem_range.mpr t.2)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    refine ⟨h1.1.1, h1.1.2, fun s hts => ?_⟩
    have h2 := (List.all_eq_true.mp h1.2) s.1 (List.mem_range.mpr s.2)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h2
    exact h2.resolve_left (fun h => hts (Fin.ext h))
  -- Map Fin 12 → V (0..8 ↦ C.f, 9..11 ↦ r)
  let vmap : Fin 12 → V := fun n =>
    if h : n.1 < 9 then C.f ⟨n.1, h⟩ else r ⟨n.1 - 9, by omega⟩
  have hvmap_inj : Function.Injective vmap := by
    intro a b hab
    dsimp only [vmap] at hab
    by_cases ha : a.1 < 9 <;> by_cases hb : b.1 < 9
    · rw [dif_pos ha, dif_pos hb] at hab
      exact Fin.ext (by have := congrArg Fin.val (C.inj hab); dsimp at this; exact this)
    · rw [dif_pos ha, dif_neg hb] at hab
      exact absurd ((CycleVec.mem_verts C).mpr ⟨_, hab⟩) (hr_out _)
    · rw [dif_neg ha, dif_pos hb] at hab
      exact absurd ((CycleVec.mem_verts C).mpr ⟨_, hab.symm⟩) (hr_out _)
    · rw [dif_neg ha, dif_neg hb] at hab
      have := congrArg Fin.val (hr_inj hab); dsimp at this; exact Fin.ext (by omega)
  have hedge_adj : ∀ u v : Fin 12, l9Edge L u.1 v.1 = true → G.Adj (vmap u) (vmap v) := by
    intro u v he
    dsimp only [vmap]
    by_cases hu : u.1 < 9 <;> by_cases hv : v.1 < 9
    · rw [dif_pos hu, dif_pos hv]
      have he' : ((u.1 + 1) % 9 = v.1) ∨ ((v.1 + 1) % 9 = u.1) := by
        simp [l9Edge, hu, hv] at he; exact he
      rcases he' with h | h
      · have hadj := C.adj ⟨u.1, hu⟩
        have hidx : (⟨(u.1 + 1) % 9, Nat.mod_lt _ (by norm_num)⟩ : Fin 9) = ⟨v.1, hv⟩ := Fin.ext h
        rwa [hidx] at hadj
      · have hadj := (C.adj ⟨v.1, hv⟩).symm
        have hidx : (⟨(v.1 + 1) % 9, Nat.mod_lt _ (by norm_num)⟩ : Fin 9) = ⟨u.1, hu⟩ := Fin.ext h
        rwa [hidx] at hadj
    · rw [dif_pos hu, dif_neg hv]
      have he' : L.getD u.1 99 = v.1 - 9 := by
        have hv9 : 9 ≤ v.1 := by omega
        have hv12 : v.1 < 12 := v.2
        simp [l9Edge, hu, hv, hv9, hv12] at he; exact he
      rw [hLgetD u.1 hu] at he'
      have hcol_eq : col ⟨u.1, hu⟩ = ⟨v.1 - 9, by omega⟩ := Fin.ext he'
      rw [← hcol_eq]
      exact hcol ⟨u.1, hu⟩
    · rw [dif_neg hu, dif_pos hv]
      have he' : L.getD v.1 99 = u.1 - 9 := by
        have hu9 : 9 ≤ u.1 := by omega
        have hu12 : u.1 < 12 := u.2
        simp [l9Edge, hu, hv, hu9, hu12] at he; exact he
      rw [hLgetD v.1 hv] at he'
      have hcol_eq : col ⟨v.1, hv⟩ = ⟨u.1 - 9, by omega⟩ := Fin.ext he'
      rw [← hcol_eq]
      exact (hcol ⟨v.1, hv⟩).symm
    · exfalso
      simp [l9Edge, hu, hv] at he
  let C12 : CycleVec G 12 :=
    { hm := by norm_num
      f := fun t => vmap ⟨cyc.getD t.1 99, (ht_info t).1⟩
      inj := fun a b hab => by
        by_contra hne
        have heq := congrArg Fin.val (hvmap_inj hab)
        exact (ht_info a).2.2 b hne heq
      adj := fun t => hedge_adj _ _ (ht_info t).2.1 }
  exact (hmax 12 (by norm_num)).false C12

/-! ## Section H: Master Theorem -/

/-- ★ Main theorem: every 2-connected cubic 12-vertex graph is traceable. -/
theorem cubic12_two_conn_traceable (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTwo : IsTwoConnected G) (hcubic : ∀ v : V, G.degree v = 3)
    (hn : Fintype.card V = 12) : IsTraceable G := by
  by_contra hnotT
  have hcyc := exists_cycle_of_minDeg_ge_two G (by omega) (fun v => by rw [hcubic v]; omega)
  obtain ⟨ℓ, C, hmax⟩ := exists_max_cycleVec G hcyc
  have hℓ3 : 3 ≤ ℓ := C.hm
  by_cases h10 : 10 ≤ ℓ
  · exact nontraceable_no_cycle_ge_10 G hTwo.1 hcubic hn hnotT ⟨ℓ, h10, ⟨C⟩⟩
  · have hcases : ℓ ≤ 5 ∨ (ℓ = 6 ∨ ℓ = 7) ∨ ℓ = 8 ∨ ℓ = 9 := by omega
    rcases hcases with h5 | h67 | rfl | rfl
    · exact longest_cycle_not_le_5 G hTwo hcubic hn C hmax h5
    · exact longest_cycle_not_6_7 G hTwo hcubic hn C hmax h67
    · exact longest_cycle_not_8 G hTwo.1 hcubic hn C hmax
    · exact longest_cycle_not_9 G hcubic hn C hmax

end WOWII190
