import WOWII190.HoaPrelims

namespace WOWII190

open SimpleGraph Finset Classical

variable {W : Type*} [Fintype W] [DecidableEq W]

/-! ## BMSV (1989/90) Lemma 8: `(V - V(C)) ∪ N(v₀)⁺` is Independent (0 sorry)
Formalizes Bauer–Morgana–Schmeichel–Veldman (Discrete Math. 79, 1989/90), Lemma 8:
If `H` has `σ₃ ≥ n`, `C` is a longest cycle which is a dominating cycle (`V - V(C)` independent),
and `v₀ ∉ C.verts` has `deg_H(v₀) ≥ 2`, then `(V - V(C)) ∪ N(v₀)⁺` is an independent set.
-/

lemma nextIdx_ne_self {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (i : Fin ℓ) : nextIdx i ≠ i := by
  intro heq
  have hv := congrArg Fin.val heq
  dsimp only [nextIdx] at hv
  by_cases hlt : i.1 + 1 < ℓ
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [show i.1 + 1 = ℓ by omega, Nat.mod_self] at hv; omega

lemma cycDist_nextIdx_left {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (a b : Fin ℓ) (hab : a ≠ b) :
    cycDist (nextIdx a) b + 1 = cycDist a b := by
  have h1 : cycDist a (nextIdx a) = 1 := by
    dsimp only [cycDist, nextIdx]
    by_cases ha : a.1 + 1 < ℓ
    · rw [Nat.mod_eq_of_lt ha, show a.1 + 1 + ℓ - a.1 = 1 + ℓ by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 1 < ℓ)]
    · rw [show a.1 + 1 = ℓ by omega, Nat.mod_self, zero_add,
          show ℓ - a.1 = 1 by omega, Nat.mod_eq_of_lt (by omega : 1 < ℓ)]
  have hpos : 1 ≤ cycDist a b := by
    by_contra h0; push Not at h0
    exact hab ((cycDist_eq_zero_iff a b).mp (by omega))
  have htri := cycDist_add_of_le a (nextIdx a) b (by omega)
  omega

lemma cycDist_nextIdx_right {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (a b : Fin ℓ) (hb : nextIdx b ≠ a) :
    cycDist a (nextIdx b) = cycDist a b + 1 := by
  have hlt : cycDist a b < ℓ - 1 := by
    have hlt0 : cycDist a b < ℓ := cycDist_lt (by omega) a b
    by_contra hge
    have heq : cycDist a b = ℓ - 1 := by omega
    apply hb
    apply Fin.ext; dsimp only [nextIdx]
    have hmod := add_cycDist_mod a b
    rw [heq] at hmod
    have : (b.1 + 1) % ℓ = a.1 := by
      rw [← hmod, Nat.mod_add_mod, show a.1 + (ℓ - 1) + 1 = a.1 + ℓ by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
    exact this
  have hmod_nb : (a.1 + (cycDist a b + 1)) % ℓ = (nextIdx b).1 := by
    dsimp only [nextIdx]
    rw [← add_assoc, Nat.add_mod, add_cycDist_mod a b, Nat.mod_eq_of_lt (by omega : 1 < ℓ)]
  have hshift : shiftFwd (by omega) a (cycDist a b + 1) = nextIdx b := Fin.ext hmod_nb
  calc cycDist a (nextIdx b) = cycDist a (shiftFwd (by omega) a (cycDist a b + 1)) := by rw [hshift]
    _ = cycDist a b + 1 := cycDist_shiftFwd (by omega) a (by omega)

lemma cycDist_prevIdx_right {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (a b : Fin ℓ) (hab : a ≠ b) :
    cycDist a (prevIdx b) + 1 = cycDist a b := by
  have hne : nextIdx (prevIdx b) ≠ a := by rw [nextIdx_prevIdx hℓ]; exact hab.symm
  have h := cycDist_nextIdx_right hℓ a (prevIdx b) hne
  rw [nextIdx_prevIdx hℓ] at h; omega

omit [Fintype W] [DecidableEq W] in
lemma disjoint_arcRev_arcFwd {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    {a b c d : Fin ℓ}
    (hbc : cycDist a b < cycDist a c)
    (hcd : cycDist a c ≤ cycDist a d) :
    List.Disjoint (arcRev C b a) (arcFwd C c d) := by
  intro w hw1 hw2
  dsimp only [arcRev] at hw1
  rw [List.mem_reverse] at hw1
  exact disjoint_arcFwd_of_cyclic_order C hbc hcd hw1 hw2

omit [Fintype W] [DecidableEq W] in
lemma disjoint_arcRev_arcRev {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    {a b c d : Fin ℓ}
    (hbc : cycDist a b < cycDist a c)
    (hcd : cycDist a c ≤ cycDist a d) :
    List.Disjoint (arcRev C b a) (arcRev C d c) := by
  intro w hw1 hw2
  dsimp only [arcRev] at hw1 hw2
  rw [List.mem_reverse] at hw1 hw2
  exact disjoint_arcFwd_of_cyclic_order C hbc hcd hw1 hw2

omit [Fintype W] in
lemma not_mem_arcFwd_of_not_mem_verts {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    {u : W} (hu : u ∉ C.verts) (a b : Fin ℓ) : u ∉ arcFwd C a b := by
  intro h; rw [mem_arcFwd_iff] at h
  obtain ⟨i, rfl, _⟩ := h; exact hu (C.mem_verts.mpr ⟨i, rfl⟩)

omit [Fintype W] in
lemma not_mem_arcRev_of_not_mem_verts {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    {u : W} (hu : u ∉ C.verts) (a b : Fin ℓ) : u ∉ arcRev C a b := by
  dsimp only [arcRev]; rw [List.mem_reverse]; exact not_mem_arcFwd_of_not_mem_verts C hu b a

omit [Fintype W] in
/-- **BMSV Splice 0**: Two distinct vertices `v₀, v₁ ∉ C.verts` cannot satisfy
`v₀ ~ i₁, v₀ ~ i₂, v₁ ~ i₁⁺, v₁ ~ i₂⁺` (`i₁ ≠ i₂`), else length `ℓ + 2` cycle. -/
lemma bmsv_splice_no_two_succ {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {v₀ v₁ : W} (hv₀ : v₀ ∉ C.verts) (hv₁ : v₁ ∉ C.verts) (hne01 : v₀ ≠ v₁)
    {i₁ i₂ : Fin ℓ} (hi12 : i₁ ≠ i₂)
    (h01 : H.Adj v₀ (C.f i₁)) (h02 : H.Adj v₀ (C.f i₂))
    (h11 : H.Adj v₁ (C.f (nextIdx i₁))) (h12 : H.Adj v₁ (C.f (nextIdx i₂))) : False := by
  have hℓ := C.hm
  have hdi12 : 2 ≤ cycDist i₁ i₂ := by
    have hpos : 1 ≤ cycDist i₁ i₂ := by by_contra h; exact hi12 ((cycDist_eq_zero_iff _ _).mp (by omega))
    by_contra hlt
    have h1 : cycDist i₁ i₂ = 1 := by omega
    have heq : i₂ = nextIdx i₁ := Fin.ext (by dsimp [nextIdx]; rw [← add_cycDist_mod i₁ i₂, h1])
    exact max_cycle_no_consec_nbr C hmax hv₀ i₁ h01 (heq ▸ h02)
  have hdi21 : 2 ≤ cycDist i₂ i₁ := by
    have hpos : 1 ≤ cycDist i₂ i₁ := by by_contra h; exact hi12.symm ((cycDist_eq_zero_iff _ _).mp (by omega))
    by_contra hlt
    have h1 : cycDist i₂ i₁ = 1 := by omega
    have heq : i₁ = nextIdx i₂ := Fin.ext (by dsimp [nextIdx]; rw [← add_cycDist_mod i₂ i₁, h1])
    exact max_cycle_no_consec_nbr C hmax hv₀ i₂ h02 (heq ▸ h01)
  have hsum12 := cycDist_add_symm i₁ i₂ hi12
  let a1 := arcRev C i₁ (nextIdx i₂)
  let a2 := arcFwd C (nextIdx i₁) i₂
  let L : List W := [v₀] ++ a1 ++ [v₁] ++ a2
  have hne1 : a1 ≠ [] := by intro h; have := congrArg List.length h; simp [a1, arcRev_length] at this
  have hne2 : a2 ≠ [] := by intro h; have := congrArg List.length h; simp [a2, arcFwd_length] at this
  have hd_ni1_i2 : cycDist (nextIdx i₁) i₂ = cycDist i₁ i₂ - 1 := by
    have := cycDist_nextIdx_left hℓ i₁ i₂ hi12; omega
  have hd_ni2_i1 : cycDist (nextIdx i₂) i₁ = cycDist i₂ i₁ - 1 := by
    have := cycDist_nextIdx_left hℓ i₂ i₁ hi12.symm; omega
  have hlenL : L.length = ℓ + 2 := by
    simp only [L, a1, a2, List.length_append, List.length_singleton, arcRev_length, arcFwd_length]; omega
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
  have hne_ni1 : i₁ ≠ nextIdx i₁ := (nextIdx_ne_self hℓ i₁).symm
  have hd_ni1_i1 : cycDist (nextIdx i₁) i₁ = ℓ - 1 := by
    have h1 : cycDist i₁ (nextIdx i₁) = 1 := by
      have := cycDist_nextIdx_right hℓ i₁ i₁ (nextIdx_ne_self hℓ i₁); rw [cycDist_self] at this; omega
    have := cycDist_add_symm i₁ (nextIdx i₁) hne_ni1; omega
  have hni2_ne_ni1 : nextIdx i₂ ≠ nextIdx i₁ := fun h => hi12 (nextIdx_injective hℓ h).symm
  have hd_ni1_ni2 : cycDist (nextIdx i₁) (nextIdx i₂) = cycDist (nextIdx i₁) i₂ + 1 :=
    cycDist_nextIdx_right hℓ (nextIdx i₁) i₂ hni2_ne_ni1
  have hd_21 : List.Disjoint a2 a1 := by
    intro w hw2 hw1
    dsimp only [a1, arcRev] at hw1; rw [List.mem_reverse] at hw1
    exact disjoint_arcFwd_of_cyclic_order C (by omega) (by omega) hw2 hw1
  have hnodupL : L.Nodup := by
    dsimp only [L]
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨List.nodup_singleton v₀, arcRev_nodup C i₁ (nextIdx i₂), ?_⟩,
      List.nodup_singleton v₁, ?_⟩, arcFwd_nodup C (nextIdx i₁) i₂, ?_⟩
    · intro x hx y hy hxy; subst hxy; simp at hx; subst hx; exact not_mem_arcRev_of_not_mem_verts C hv₀ _ _ hy
    · intro x hx y hy hxy; subst hxy; simp at hy; subst hy
      rcases List.mem_append.mp hx with hx0 | hx1
      · simp at hx0; exact hne01 hx0.symm
      · exact not_mem_arcRev_of_not_mem_verts C hv₁ _ _ hx1
    · intro x hx y hy hxy; subst hxy
      rcases List.mem_append.mp hx with hx01 | hx2
      · rcases List.mem_append.mp hx01 with hx0 | hx1
        · simp at hx0; subst hx0; exact not_mem_arcFwd_of_not_mem_verts C hv₀ _ _ hy
        · exact hd_21 hy hx1
      · simp at hx2; subst hx2; exact not_mem_arcFwd_of_not_mem_verts C hv₁ _ _ hy
  have hc1 : ([v₀] ++ a1).IsChain H.Adj :=
    isChain_append_of_adj (List.isChain_singleton v₀) (arcRev_isChain C i₁ (nextIdx i₂))
      (List.cons_ne_nil _ _) hne1 (by simp [a1, arcRev_head]; exact h01)
  have hc2 : ([v₀] ++ a1 ++ [v₁]).IsChain H.Adj :=
    isChain_append_of_adj hc1 (List.isChain_singleton v₁)
      (by simp) (List.cons_ne_nil _ _) (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [a1, arcRev_getLast]; exact h12.symm)
  have hcL : L.IsChain H.Adj :=
    isChain_append_of_adj hc2 (arcFwd_isChain C (nextIdx i₁) i₂)
      (by simp) hne2 (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp [a2, arcFwd_head]; exact h11)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f i₂ := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne2]; exact arcFwd_getLast C _ _
    have hhead : L.head hneL = v₀ := by dsimp only [L]; simp
    rw [hlast, hhead]; exact h02.symm
  have hC' := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
  rw [hlenL] at hC'
  exact (hmax (ℓ + 2) (by omega)).false hC'

omit [Fintype W] in
/-- **BMSV Splice 1 (`x_j⁺ ∉ A₁`)**:
If `v₀ ~ i₁`, `v₀ ~ j` (`i₁ ≠ j`), `v₁ ~ i₁⁺`, then `v₁ ≁ j⁺⁺` (else length `ℓ + 1` cycle). -/
lemma bmsv_splice_A1_no_succ {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {v₀ v₁ : W} (hv₀ : v₀ ∉ C.verts) (hv₁ : v₁ ∉ C.verts) (hne01 : v₀ ≠ v₁)
    {i₁ j : Fin ℓ} (hij : i₁ ≠ j)
    (h0i : H.Adj v₀ (C.f i₁)) (h0j : H.Adj v₀ (C.f j))
    (h1i : H.Adj v₁ (C.f (nextIdx i₁))) :
    ¬ H.Adj v₁ (C.f (nextIdx (nextIdx j))) := by
  intro h1j2
  have hℓ := C.hm
  have hdi_ge2 : 2 ≤ cycDist i₁ j := by
    have hpos : 1 ≤ cycDist i₁ j := by
      by_contra h0; exact hij ((cycDist_eq_zero_iff i₁ j).mp (by omega))
    by_contra hlt
    have h1 : cycDist i₁ j = 1 := by omega
    have hj_eq : j = nextIdx i₁ := Fin.ext (by dsimp [nextIdx]; rw [← add_cycDist_mod i₁ j, h1])
    exact max_cycle_no_consec_nbr C hmax hv₀ i₁ h0i (hj_eq ▸ h0j)
  have hdj_ge2 : 2 ≤ cycDist j i₁ := by
    have hpos : 1 ≤ cycDist j i₁ := by
      by_contra h0; exact hij.symm ((cycDist_eq_zero_iff j i₁).mp (by omega))
    by_contra hlt
    have h1 : cycDist j i₁ = 1 := by omega
    have hi_eq : i₁ = nextIdx j := Fin.ext (by dsimp [nextIdx]; rw [← add_cycDist_mod j i₁, h1])
    exact max_cycle_no_consec_nbr C hmax hv₀ j h0j (hi_eq ▸ h0i)
  have hsum_ij := cycDist_add_symm i₁ j hij
  let a1 := arcRev C j (nextIdx i₁)
  let a2 := arcFwd C (nextIdx (nextIdx j)) i₁
  let L : List W := [v₀] ++ a1 ++ [v₁] ++ a2
  have hne_a1 : a1 ≠ [] := by intro h; have := congrArg List.length h; simp [a1, arcRev_length] at this
  have hne_a2 : a2 ≠ [] := by intro h; have := congrArg List.length h; simp [a2, arcFwd_length] at this
  have hd1 : cycDist (nextIdx i₁) j = cycDist i₁ j - 1 := by
    have := cycDist_nextIdx_left hℓ i₁ j hij; omega
  have hnj_ne_i : nextIdx j ≠ i₁ := fun h => by
    have h1 : cycDist j (nextIdx j) = 1 := by
      have := cycDist_nextIdx_right hℓ j j (nextIdx_ne_self hℓ j)
      rw [cycDist_self] at this; omega
    rw [h] at h1; omega
  have hd2_step1 : cycDist (nextIdx j) i₁ = cycDist j i₁ - 1 := by
    have := cycDist_nextIdx_left hℓ j i₁ hij.symm; omega
  have hd2 : cycDist (nextIdx (nextIdx j)) i₁ = cycDist j i₁ - 2 := by
    have := cycDist_nextIdx_left hℓ (nextIdx j) i₁ hnj_ne_i; omega
  have hlenL : L.length = ℓ + 1 := by
    simp only [L, a1, a2, List.length_append, List.length_singleton, arcRev_length, arcFwd_length]
    omega
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
  have hd_ni_j : cycDist (nextIdx i₁) j < cycDist (nextIdx i₁) (nextIdx (nextIdx j)) := by
    have hne1 : nextIdx j ≠ nextIdx i₁ := fun h => hij (nextIdx_injective hℓ h).symm
    have hne2 : nextIdx (nextIdx j) ≠ nextIdx i₁ := fun h => hnj_ne_i (nextIdx_injective hℓ h)
    have h1 := cycDist_nextIdx_right hℓ (nextIdx i₁) j hne1
    have h2 := cycDist_nextIdx_right hℓ (nextIdx i₁) (nextIdx j) hne2
    omega
  have hd_j2_i : cycDist (nextIdx i₁) (nextIdx (nextIdx j)) ≤ cycDist (nextIdx i₁) i₁ := by
    have hne_ni : i₁ ≠ nextIdx i₁ := (nextIdx_ne_self hℓ i₁).symm
    have h1' : cycDist i₁ (nextIdx i₁) = 1 := by
      have := cycDist_nextIdx_right hℓ i₁ i₁ (nextIdx_ne_self hℓ i₁)
      rw [cycDist_self] at this; omega
    have h1 : cycDist (nextIdx i₁) i₁ = ℓ - 1 := by
      have := cycDist_add_symm i₁ (nextIdx i₁) hne_ni; omega
    have hlt := cycDist_lt (by omega) (nextIdx i₁) (nextIdx (nextIdx j))
    omega
  have hdisj_a12 : List.Disjoint a1 a2 := disjoint_arcRev_arcFwd C hd_ni_j hd_j2_i
  have hnodupL : L.Nodup := by
    dsimp only [L]
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨List.nodup_singleton v₀, arcRev_nodup C j (nextIdx i₁), ?_⟩, List.nodup_singleton v₁, ?_⟩,
      arcFwd_nodup C (nextIdx (nextIdx j)) i₁, ?_⟩
    · intro x hx y hy hxy; subst hxy; simp at hx; subst hx; exact not_mem_arcRev_of_not_mem_verts C hv₀ _ _ hy
    · intro x hx y hy hxy; subst hxy; simp at hy; subst hy
      rcases List.mem_append.mp hx with hx0 | hx1
      · simp at hx0; exact hne01 hx0.symm
      · exact not_mem_arcRev_of_not_mem_verts C hv₁ _ _ hx1
    · intro x hx y hy hxy; subst hxy
      rcases List.mem_append.mp hx with hx01 | hx2
      · rcases List.mem_append.mp hx01 with hx0 | hx1
        · simp at hx0; subst hx0; exact not_mem_arcFwd_of_not_mem_verts C hv₀ _ _ hy
        · exact hdisj_a12 hx1 hy
      · simp at hx2; subst hx2; exact not_mem_arcFwd_of_not_mem_verts C hv₁ _ _ hy
  have hchain1 : ([v₀] ++ a1).IsChain H.Adj :=
    isChain_append_of_adj (List.isChain_singleton v₀) (arcRev_isChain C j (nextIdx i₁))
      (List.cons_ne_nil _ _) hne_a1 (by simp [a1, arcRev_head]; exact h0j)
  have hchain2 : ([v₀] ++ a1 ++ [v₁]).IsChain H.Adj :=
    isChain_append_of_adj hchain1 (List.isChain_singleton v₁)
      (by simp) (List.cons_ne_nil _ _) (by
        rw [List.getLast_append_of_ne_nil _ hne_a1]; simp [a1, arcRev_getLast]; exact h1i.symm)
  have hchainL : L.IsChain H.Adj :=
    isChain_append_of_adj hchain2 (arcFwd_isChain C (nextIdx (nextIdx j)) i₁)
      (by simp) hne_a2 (by
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp [a2, arcFwd_head]; exact h1j2)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f i₁ := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne_a2]; exact arcFwd_getLast C _ _
    have hhead : L.head hneL = v₀ := by dsimp only [L]; simp
    rw [hlast, hhead]; exact h0i.symm
  have hC' := CycleVec.ofList L (by omega) hnodupL hchainL hwrapL
  rw [hlenL] at hC'
  exact (hmax (ℓ + 1) (by omega)).false hC'

omit [Fintype W] in
/-- **BMSV Splice 2 (`A₁ ∩ A₂ = ∅`)**:
If `v₀ ~ i₁`, `v₀ ~ i₂` (`i₁ ≠ i₂`), `v₁ ~ i₁⁺`, and `w` lies on `i₁⁺ → i₂⁻`,
then we cannot have BOTH `v₁ ~ w⁺` AND `i₂⁺ ~ w` (else length `ℓ + 2` cycle). -/
lemma bmsv_splice_A1_A2_disj {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {v₀ v₁ : W} (hv₀ : v₀ ∉ C.verts) (hv₁ : v₁ ∉ C.verts) (hne01 : v₀ ≠ v₁)
    {i₁ i₂ w : Fin ℓ} (hi12 : i₁ ≠ i₂)
    (h01 : H.Adj v₀ (C.f i₁)) (h02 : H.Adj v₀ (C.f i₂))
    (h11 : H.Adj v₁ (C.f (nextIdx i₁)))
    (hw_in : cycDist (nextIdx i₁) w < cycDist (nextIdx i₁) i₂)
    (h1w : H.Adj v₁ (C.f (nextIdx w)))
    (h2w : H.Adj (C.f (nextIdx i₂)) (C.f w)) : False := by
  have hℓ := C.hm
  have hdi12 : 2 ≤ cycDist i₁ i₂ := by
    have hpos : 1 ≤ cycDist i₁ i₂ := by by_contra h; exact hi12 ((cycDist_eq_zero_iff _ _).mp (by omega))
    by_contra hlt
    have h1 : cycDist i₁ i₂ = 1 := by omega
    have heq : i₂ = nextIdx i₁ := Fin.ext (by dsimp [nextIdx]; rw [← add_cycDist_mod i₁ i₂, h1])
    exact max_cycle_no_consec_nbr C hmax hv₀ i₁ h01 (heq ▸ h02)
  have hdi21 : 2 ≤ cycDist i₂ i₁ := by
    have hpos : 1 ≤ cycDist i₂ i₁ := by by_contra h; exact hi12.symm ((cycDist_eq_zero_iff _ _).mp (by omega))
    by_contra hlt
    have h1 : cycDist i₂ i₁ = 1 := by omega
    have heq : i₁ = nextIdx i₂ := Fin.ext (by dsimp [nextIdx]; rw [← add_cycDist_mod i₂ i₁, h1])
    exact max_cycle_no_consec_nbr C hmax hv₀ i₂ h02 (heq ▸ h01)
  have hsum12 := cycDist_add_symm i₁ i₂ hi12
  let a1 := arcRev C i₁ (nextIdx i₂)
  let a2 := arcRev C w (nextIdx i₁)
  let a3 := arcFwd C (nextIdx w) i₂
  let L : List W := [v₀] ++ a1 ++ a2 ++ [v₁] ++ a3
  have hne1 : a1 ≠ [] := by intro h; have := congrArg List.length h; simp [a1, arcRev_length] at this
  have hne2 : a2 ≠ [] := by intro h; have := congrArg List.length h; simp [a2, arcRev_length] at this
  have hne3 : a3 ≠ [] := by intro h; have := congrArg List.length h; simp [a3, arcFwd_length] at this
  have hd_ni1_i2 : cycDist (nextIdx i₁) i₂ = cycDist i₁ i₂ - 1 := by
    have := cycDist_nextIdx_left hℓ i₁ i₂ hi12; omega
  have hd_ni2_i1 : cycDist (nextIdx i₂) i₁ = cycDist i₂ i₁ - 1 := by
    have := cycDist_nextIdx_left hℓ i₂ i₁ hi12.symm; omega
  have hw_ne_i2 : w ≠ i₂ := fun h => by rw [h] at hw_in; omega
  have hd_w_i2 : cycDist (nextIdx i₁) w + cycDist w i₂ = cycDist (nextIdx i₁) i₂ :=
    cycDist_add_of_le (nextIdx i₁) w i₂ (by omega)
  have hd_nw_i2 : cycDist (nextIdx w) i₂ + 1 = cycDist w i₂ :=
    cycDist_nextIdx_left hℓ w i₂ hw_ne_i2
  have hlenL : L.length = ℓ + 2 := by
    simp only [L, a1, a2, a3, List.length_append, List.length_singleton, arcRev_length, arcFwd_length]
    omega
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
  have hne_ni1 : i₁ ≠ nextIdx i₁ := (nextIdx_ne_self hℓ i₁).symm
  have hd_ni1_i1 : cycDist (nextIdx i₁) i₁ = ℓ - 1 := by
    have h1 : cycDist i₁ (nextIdx i₁) = 1 := by
      have := cycDist_nextIdx_right hℓ i₁ i₁ (nextIdx_ne_self hℓ i₁); rw [cycDist_self] at this; omega
    have := cycDist_add_symm i₁ (nextIdx i₁) hne_ni1; omega
  have hnw_ne_ni1 : nextIdx w ≠ nextIdx i₁ := fun h => by
    have : w = i₁ := nextIdx_injective hℓ h
    rw [this, hd_ni1_i1] at hw_in; omega
  have hd_ni1_nw : cycDist (nextIdx i₁) (nextIdx w) = cycDist (nextIdx i₁) w + 1 :=
    cycDist_nextIdx_right hℓ (nextIdx i₁) w hnw_ne_ni1
  have hni2_ne_ni1 : nextIdx i₂ ≠ nextIdx i₁ := fun h => hi12 (nextIdx_injective hℓ h).symm
  have hd_ni1_ni2 : cycDist (nextIdx i₁) (nextIdx i₂) = cycDist (nextIdx i₁) i₂ + 1 :=
    cycDist_nextIdx_right hℓ (nextIdx i₁) i₂ hni2_ne_ni1
  have hd_23 : List.Disjoint a2 a3 :=
    disjoint_arcRev_arcFwd C (by omega : cycDist (nextIdx i₁) w < cycDist (nextIdx i₁) (nextIdx w))
      (by omega : cycDist (nextIdx i₁) (nextIdx w) ≤ cycDist (nextIdx i₁) i₂)
  have hd_21 : List.Disjoint a2 a1 :=
    disjoint_arcRev_arcRev C (by omega : cycDist (nextIdx i₁) w < cycDist (nextIdx i₁) (nextIdx i₂))
      (by omega : cycDist (nextIdx i₁) (nextIdx i₂) ≤ cycDist (nextIdx i₁) i₁)
  have hd_31 : List.Disjoint a3 a1 := by
    intro x hx3 hx1
    dsimp only [a1, arcRev] at hx1; rw [List.mem_reverse] at hx1
    have hord : cycDist (nextIdx w) i₂ < cycDist (nextIdx w) (nextIdx i₂) := by
      have hne_i2 : nextIdx i₂ ≠ nextIdx w := fun h => hw_ne_i2 (nextIdx_injective hℓ h).symm
      have := cycDist_nextIdx_right hℓ (nextIdx w) i₂ hne_i2; omega
    have hle : cycDist (nextIdx w) (nextIdx i₂) ≤ cycDist (nextIdx w) i₁ := by
      have h1 := cycDist_add_of_le (nextIdx i₁) (nextIdx w) (nextIdx i₂) (by omega)
      have h2 := cycDist_add_of_le (nextIdx i₁) (nextIdx w) i₁ (by omega)
      omega
    exact disjoint_arcFwd_of_cyclic_order C hord hle hx3 hx1
  have hnodupL : L.Nodup := by
    dsimp only [L]
    rw [List.nodup_append, List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨⟨List.nodup_singleton v₀, arcRev_nodup C i₁ (nextIdx i₂), ?_⟩,
      arcRev_nodup C w (nextIdx i₁), ?_⟩, List.nodup_singleton v₁, ?_⟩, arcFwd_nodup C (nextIdx w) i₂, ?_⟩
    · intro x hx y hy hxy; subst hxy; simp at hx; subst hx; exact not_mem_arcRev_of_not_mem_verts C hv₀ _ _ hy
    · intro x hx y hy hxy; subst hxy
      rcases List.mem_append.mp hx with hx0 | hx1
      · simp at hx0; subst hx0; exact not_mem_arcRev_of_not_mem_verts C hv₀ _ _ hy
      · exact hd_21 hy hx1
    · intro x hx y hy hxy; subst hxy; simp at hy; subst hy
      rcases List.mem_append.mp hx with hx01 | hx2
      · rcases List.mem_append.mp hx01 with hx0 | hx1
        · simp at hx0; exact hne01 hx0.symm
        · exact not_mem_arcRev_of_not_mem_verts C hv₁ _ _ hx1
      · exact not_mem_arcRev_of_not_mem_verts C hv₁ _ _ hx2
    · intro x hx y hy hxy; subst hxy
      rcases List.mem_append.mp hx with hx012 | hx3
      · rcases List.mem_append.mp hx012 with hx01 | hx2
        · rcases List.mem_append.mp hx01 with hx0 | hx1
          · simp at hx0; subst hx0; exact not_mem_arcFwd_of_not_mem_verts C hv₀ _ _ hy
          · exact hd_31 hy hx1
        · exact hd_23 hx2 hy
      · simp at hx3; subst hx3; exact not_mem_arcFwd_of_not_mem_verts C hv₁ _ _ hy
  have hc1 : ([v₀] ++ a1).IsChain H.Adj :=
    isChain_append_of_adj (List.isChain_singleton v₀) (arcRev_isChain C i₁ (nextIdx i₂))
      (List.cons_ne_nil _ _) hne1 (by simp [a1, arcRev_head]; exact h01)
  have hc2 : ([v₀] ++ a1 ++ a2).IsChain H.Adj :=
    isChain_append_of_adj hc1 (arcRev_isChain C w (nextIdx i₁))
      (by simp) hne2 (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [a1, a2, arcRev_getLast, arcRev_head]; exact h2w)
  have hc3 : ([v₀] ++ a1 ++ a2 ++ [v₁]).IsChain H.Adj :=
    isChain_append_of_adj hc2 (List.isChain_singleton v₁)
      (by simp) (List.cons_ne_nil _ _) (by rw [List.getLast_append_of_ne_nil _ hne2]; simp [a2, arcRev_getLast]; exact h11.symm)
  have hcL : L.IsChain H.Adj :=
    isChain_append_of_adj hc3 (arcFwd_isChain C (nextIdx w) i₂)
      (by simp) hne3 (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp [a3, arcFwd_head]; exact h1w)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f i₂ := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne3]; exact arcFwd_getLast C _ _
    have hhead : L.head hneL = v₀ := by dsimp only [L]; simp
    rw [hlast, hhead]; exact h02.symm
  have hC' := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
  rw [hlenL] at hC'
  exact (hmax (ℓ + 2) (by omega)).false hC'

omit [Fintype W] in
/-- **BMSV Splice 3 (`B₁ ∩ B₂ = ∅`)**:
If `v₀ ~ i₁`, `v₀ ~ i₂` (`i₁ ≠ i₂`), `v₁ ~ i₁⁺`, and `w` lies on `i₂⁺ → i₁⁻`,
then we cannot have BOTH `v₁ ~ w` AND `i₂⁺ ~ w⁺` (else length `ℓ + 2` cycle). -/
lemma bmsv_splice_B1_B2_disj {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {v₀ v₁ : W} (hv₀ : v₀ ∉ C.verts) (hv₁ : v₁ ∉ C.verts) (hne01 : v₀ ≠ v₁)
    {i₁ i₂ w : Fin ℓ} (hi12 : i₁ ≠ i₂)
    (h01 : H.Adj v₀ (C.f i₁)) (h02 : H.Adj v₀ (C.f i₂))
    (h11 : H.Adj v₁ (C.f (nextIdx i₁)))
    (hw_in : cycDist (nextIdx i₂) w < cycDist (nextIdx i₂) i₁)
    (h1w : H.Adj v₁ (C.f w))
    (h2w : H.Adj (C.f (nextIdx i₂)) (C.f (nextIdx w))) : False := by
  have hℓ := C.hm
  have hdi12 : 2 ≤ cycDist i₁ i₂ := by
    have hpos : 1 ≤ cycDist i₁ i₂ := by by_contra h; exact hi12 ((cycDist_eq_zero_iff _ _).mp (by omega))
    by_contra hlt
    have h1 : cycDist i₁ i₂ = 1 := by omega
    have heq : i₂ = nextIdx i₁ := Fin.ext (by dsimp [nextIdx]; rw [← add_cycDist_mod i₁ i₂, h1])
    exact max_cycle_no_consec_nbr C hmax hv₀ i₁ h01 (heq ▸ h02)
  have hdi21 : 2 ≤ cycDist i₂ i₁ := by
    have hpos : 1 ≤ cycDist i₂ i₁ := by by_contra h; exact hi12.symm ((cycDist_eq_zero_iff _ _).mp (by omega))
    by_contra hlt
    have h1 : cycDist i₂ i₁ = 1 := by omega
    have heq : i₁ = nextIdx i₂ := Fin.ext (by dsimp [nextIdx]; rw [← add_cycDist_mod i₂ i₁, h1])
    exact max_cycle_no_consec_nbr C hmax hv₀ i₂ h02 (heq ▸ h01)
  have hsum12 := cycDist_add_symm i₁ i₂ hi12
  let a1 := arcRev C i₂ (nextIdx i₁)
  let a2 := arcRev C w (nextIdx i₂)
  let a3 := arcFwd C (nextIdx w) i₁
  let L : List W := [v₀] ++ a1 ++ [v₁] ++ a2 ++ a3
  have hne1 : a1 ≠ [] := by intro h; have := congrArg List.length h; simp [a1, arcRev_length] at this
  have hne2 : a2 ≠ [] := by intro h; have := congrArg List.length h; simp [a2, arcRev_length] at this
  have hne3 : a3 ≠ [] := by intro h; have := congrArg List.length h; simp [a3, arcFwd_length] at this
  have hd_ni1_i2 : cycDist (nextIdx i₁) i₂ = cycDist i₁ i₂ - 1 := by
    have := cycDist_nextIdx_left hℓ i₁ i₂ hi12; omega
  have hd_ni2_i1 : cycDist (nextIdx i₂) i₁ = cycDist i₂ i₁ - 1 := by
    have := cycDist_nextIdx_left hℓ i₂ i₁ hi12.symm; omega
  have hw_ne_i1 : w ≠ i₁ := fun h => by rw [h] at hw_in; omega
  have hd_w_i1 : cycDist (nextIdx i₂) w + cycDist w i₁ = cycDist (nextIdx i₂) i₁ :=
    cycDist_add_of_le (nextIdx i₂) w i₁ (by omega)
  have hd_nw_i1 : cycDist (nextIdx w) i₁ + 1 = cycDist w i₁ :=
    cycDist_nextIdx_left hℓ w i₁ hw_ne_i1
  have hlenL : L.length = ℓ + 2 := by
    simp only [L, a1, a2, a3, List.length_append, List.length_singleton, arcRev_length, arcFwd_length]
    omega
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
  have hne_ni1 : i₁ ≠ nextIdx i₁ := (nextIdx_ne_self hℓ i₁).symm
  have hd_ni1_i1 : cycDist (nextIdx i₁) i₁ = ℓ - 1 := by
    have h1 : cycDist i₁ (nextIdx i₁) = 1 := by
      have := cycDist_nextIdx_right hℓ i₁ i₁ (nextIdx_ne_self hℓ i₁); rw [cycDist_self] at this; omega
    have := cycDist_add_symm i₁ (nextIdx i₁) hne_ni1; omega
  have hni2_ne_ni1 : nextIdx i₂ ≠ nextIdx i₁ := fun h => hi12 (nextIdx_injective hℓ h).symm
  have hd_ni1_ni2 : cycDist (nextIdx i₁) (nextIdx i₂) = cycDist (nextIdx i₁) i₂ + 1 :=
    cycDist_nextIdx_right hℓ (nextIdx i₁) i₂ hni2_ne_ni1
  have hd_ni1_w : cycDist (nextIdx i₁) w = cycDist (nextIdx i₁) (nextIdx i₂) + cycDist (nextIdx i₂) w := by
    have hmod : ((nextIdx i₁).1 + (cycDist (nextIdx i₁) (nextIdx i₂) + cycDist (nextIdx i₂) w)) % ℓ = w.1 := by
      rw [← add_assoc, Nat.add_mod, add_cycDist_mod (nextIdx i₁) (nextIdx i₂),
          Nat.mod_eq_of_lt (cycDist_lt (by omega) _ _), add_cycDist_mod (nextIdx i₂) w]
    have hshift : shiftFwd (by omega) (nextIdx i₁) (cycDist (nextIdx i₁) (nextIdx i₂) + cycDist (nextIdx i₂) w) = w :=
      Fin.ext hmod
    calc cycDist (nextIdx i₁) w
        = cycDist (nextIdx i₁) (shiftFwd (by omega) (nextIdx i₁) (cycDist (nextIdx i₁) (nextIdx i₂) + cycDist (nextIdx i₂) w)) := by
          rw [hshift]
      _ = cycDist (nextIdx i₁) (nextIdx i₂) + cycDist (nextIdx i₂) w := cycDist_shiftFwd (by omega) _ (by omega)
  have hnw_ne_ni1 : nextIdx w ≠ nextIdx i₁ := fun h => hw_ne_i1 (nextIdx_injective hℓ h)
  have hd_ni1_nw : cycDist (nextIdx i₁) (nextIdx w) = cycDist (nextIdx i₁) w + 1 :=
    cycDist_nextIdx_right hℓ (nextIdx i₁) w hnw_ne_ni1
  have hd_12 : List.Disjoint a1 a2 :=
    disjoint_arcRev_arcRev C (by omega : cycDist (nextIdx i₁) i₂ < cycDist (nextIdx i₁) (nextIdx i₂))
      (by omega : cycDist (nextIdx i₁) (nextIdx i₂) ≤ cycDist (nextIdx i₁) w)
  have hd_13 : List.Disjoint a1 a3 :=
    disjoint_arcRev_arcFwd C (by omega : cycDist (nextIdx i₁) i₂ < cycDist (nextIdx i₁) (nextIdx w))
      (by omega : cycDist (nextIdx i₁) (nextIdx w) ≤ cycDist (nextIdx i₁) i₁)
  have hd_23 : List.Disjoint a2 a3 := by
    have hnw_ne_ni2 : nextIdx w ≠ nextIdx i₂ := fun h => by
      have : w = i₂ := nextIdx_injective hℓ h
      rw [this] at hd_ni1_w; omega
    have h1 := cycDist_nextIdx_right hℓ (nextIdx i₂) w hnw_ne_ni2
    exact disjoint_arcRev_arcFwd C (by omega) (by omega)
  have hnodupL : L.Nodup := by
    dsimp only [L]
    rw [List.nodup_append, List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨⟨List.nodup_singleton v₀, arcRev_nodup C i₂ (nextIdx i₁), ?_⟩,
      List.nodup_singleton v₁, ?_⟩, arcRev_nodup C w (nextIdx i₂), ?_⟩, arcFwd_nodup C (nextIdx w) i₁, ?_⟩
    · intro x hx y hy hxy; subst hxy; simp at hx; subst hx; exact not_mem_arcRev_of_not_mem_verts C hv₀ _ _ hy
    · intro x hx y hy hxy; subst hxy; simp at hy; subst hy
      rcases List.mem_append.mp hx with hx0 | hx1
      · simp at hx0; exact hne01 hx0.symm
      · exact not_mem_arcRev_of_not_mem_verts C hv₁ _ _ hx1
    · intro x hx y hy hxy; subst hxy
      rcases List.mem_append.mp hx with hx01 | hx2
      · rcases List.mem_append.mp hx01 with hx0 | hx1
        · simp at hx0; subst hx0; exact not_mem_arcRev_of_not_mem_verts C hv₀ _ _ hy
        · exact hd_12 hx1 hy
      · simp at hx2; subst hx2; exact not_mem_arcRev_of_not_mem_verts C hv₁ _ _ hy
    · intro x hx y hy hxy; subst hxy
      rcases List.mem_append.mp hx with hx012 | hx3
      · rcases List.mem_append.mp hx012 with hx01 | hx2
        · rcases List.mem_append.mp hx01 with hx0 | hx1
          · simp at hx0; subst hx0; exact not_mem_arcFwd_of_not_mem_verts C hv₀ _ _ hy
          · exact hd_13 hx1 hy
        · simp at hx2; subst hx2; exact not_mem_arcFwd_of_not_mem_verts C hv₁ _ _ hy
      · exact hd_23 hx3 hy
  have hc1 : ([v₀] ++ a1).IsChain H.Adj :=
    isChain_append_of_adj (List.isChain_singleton v₀) (arcRev_isChain C i₂ (nextIdx i₁))
      (List.cons_ne_nil _ _) hne1 (by simp [a1, arcRev_head]; exact h02)
  have hc2 : ([v₀] ++ a1 ++ [v₁]).IsChain H.Adj :=
    isChain_append_of_adj hc1 (List.isChain_singleton v₁)
      (by simp) (List.cons_ne_nil _ _) (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [a1, arcRev_getLast]; exact h11.symm)
  have hc3 : ([v₀] ++ a1 ++ [v₁] ++ a2).IsChain H.Adj :=
    isChain_append_of_adj hc2 (arcRev_isChain C w (nextIdx i₂))
      (by simp) hne2 (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp [a2, arcRev_head]; exact h1w)
  have hcL : L.IsChain H.Adj :=
    isChain_append_of_adj hc3 (arcFwd_isChain C (nextIdx w) i₁)
      (by simp) hne3 (by rw [List.getLast_append_of_ne_nil _ hne2]; simp [a2, a3, arcRev_getLast, arcFwd_head]; exact h2w)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f i₁ := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne3]; exact arcFwd_getLast C _ _
    have hhead : L.head hneL = v₀ := by dsimp only [L]; simp
    rw [hlast, hhead]; exact h01.symm
  have hC' := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
  rw [hlenL] at hC'
  exact (hmax (ℓ + 2) (by omega)).false hC'

/-- **BMSV (1989/90) Lemma 8 (Full 0-Sorry Theorem)**:
Let `H` be a graph on `n` vertices with `σ₃(H) ≥ n`, and let `C` be a longest cycle of `H`
which is a dominating cycle (`V \ C` is independent). If `v₀ ∉ C.verts` has `deg_H(v₀) ≥ 2`,
then NO vertex `v₁ ∉ C.verts` is adjacent to any `C.f (nextIdx i)` with `H.Adj v₀ (C.f i)`. -/
theorem bmsv_lemma8_no_out_to_succ (H : SimpleGraph W) [DecidableRel H.Adj]
    {ℓ : ℕ} (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    (hdom : ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ H.Adj x y)
    (hsigma3 : ∀ x y z : W, x ≠ y → x ≠ z → y ≠ z →
      ¬ H.Adj x y → ¬ H.Adj x z → ¬ H.Adj y z →
      Fintype.card W ≤ H.degree x + H.degree y + H.degree z)
    {v₀ : W} (hv₀ : v₀ ∉ C.verts) (hdeg0 : 2 ≤ H.degree v₀)
    {v₁ : W} (hv₁ : v₁ ∉ C.verts)
    {i₁ : Fin ℓ} (h01 : H.Adj v₀ (C.f i₁)) :
    ¬ H.Adj v₁ (C.f (nextIdx i₁)) := by
  intro h11
  have hℓ := C.hm
  have hne01 : v₀ ≠ v₁ := fun h => max_cycle_no_consec_nbr C hmax hv₀ i₁ h01 (h ▸ h11)
  let A_idx : Finset (Fin ℓ) := Finset.univ.filter (fun i : Fin ℓ => H.Adj v₀ (C.f i))
  have hA_card_eq : A_idx.card = H.degree v₀ := by
    rw [← H.card_neighborFinset_eq_degree]
    have himg : A_idx.image C.f = H.neighborFinset v₀ := by
      ext w; simp only [A_idx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        H.mem_neighborFinset]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hw
        by_contra hnot
        have hwC : w ∈ C.verts := by
          by_contra hw_out; exact hdom v₀ hv₀ w hw_out hw
        obtain ⟨i, rfl⟩ := C.mem_verts.mp hwC
        exact hnot ⟨i, hw, rfl⟩
    rw [← himg, Finset.card_image_of_injective A_idx C.inj]
  have hi₁_mem : i₁ ∈ A_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01⟩
  have hA_erase_ne : (A_idx.erase i₁).Nonempty := by
    have : 1 ≤ (A_idx.erase i₁).card := by rw [Finset.card_erase_of_mem hi₁_mem, hA_card_eq]; omega
    exact Finset.card_pos.mp this
  obtain ⟨i₂, hi₂_mem, hi₂_max⟩ := Finset.exists_max_image (A_idx.erase i₁) (fun i => cycDist i₁ i) hA_erase_ne
  have hi12 : i₁ ≠ i₂ := (Finset.mem_erase.mp hi₂_mem).1.symm
  have h02 : H.Adj v₀ (C.f i₂) := (Finset.mem_filter.mp (Finset.mem_erase.mp hi₂_mem).2).2
  have hA_le_i2 : ∀ j ∈ A_idx, cycDist i₁ j ≤ cycDist i₁ i₂ := by
    intro j hj
    by_cases hji : j = i₁
    · rw [hji, cycDist_self]; exact Nat.zero_le _
    · exact hi₂_max j (Finset.mem_erase.mpr ⟨hji, hj⟩)
  let z : W := C.f (nextIdx i₂)
  have hz_mem : z ∈ C.verts := C.mem_verts.mpr ⟨nextIdx i₂, rfl⟩
  have h0z_ne : v₀ ≠ z := fun h => hv₀ (h ▸ hz_mem)
  have h1z_ne : v₁ ≠ z := fun h => hv₁ (h ▸ hz_mem)
  have h01_na : ¬ H.Adj v₀ v₁ := hdom v₀ hv₀ v₁ hv₁
  have h0z_na : ¬ H.Adj v₀ z := max_cycle_no_consec_nbr C hmax hv₀ i₂ h02
  have h1z_na : ¬ H.Adj v₁ z := fun hadj =>
    bmsv_splice_no_two_succ C hmax hv₀ hv₁ hne01 hi12 h01 h02 h11 hadj
  let I₁ : Finset (Fin ℓ) := Finset.univ.filter (fun w => cycDist (nextIdx i₁) w ≤ cycDist (nextIdx i₁) i₂)
  let I₂ : Finset (Fin ℓ) := Finset.univ.filter (fun w => ¬ (cycDist (nextIdx i₁) w ≤ cycDist (nextIdx i₁) i₂))
  have hI_card : I₁.card + I₂.card = ℓ := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin ℓ)))
      (p := fun w => cycDist (nextIdx i₁) w ≤ cycDist (nextIdx i₁) i₂)
    simpa [I₁, I₂] using this
  let A₁ : Finset (Fin ℓ) := I₁.filter (fun w => H.Adj v₁ (C.f (nextIdx w)))
  let A₂ : Finset (Fin ℓ) := I₁.filter (fun w => H.Adj z (C.f w))
  let B₁ : Finset (Fin ℓ) := I₂.filter (fun w => H.Adj v₁ (C.f w))
  let B₂ : Finset (Fin ℓ) := I₂.filter (fun w => H.Adj z (C.f (nextIdx w)))
  let D : Finset W := (Finset.univ \ C.verts).filter (fun w => H.Adj z w)
  have hA12_disj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun w hw1 hw2 => by
    have hwI1 := (Finset.mem_filter.mp hw1).1
    have h1w := (Finset.mem_filter.mp hw1).2
    have h2w := (Finset.mem_filter.mp hw2).2
    have hle := (Finset.mem_filter.mp hwI1).2
    by_cases hwi2 : w = i₂
    · rw [hwi2] at h1w; exact h1z_na h1w
    · have hlt : cycDist (nextIdx i₁) w < cycDist (nextIdx i₁) i₂ := by
        have hne : cycDist (nextIdx i₁) w ≠ cycDist (nextIdx i₁) i₂ := fun heq => by
          apply hwi2; apply Fin.ext
          rw [← add_cycDist_mod (nextIdx i₁) w, heq, add_cycDist_mod (nextIdx i₁) i₂]
        omega
      exact bmsv_splice_A1_A2_disj C hmax hv₀ hv₁ hne01 hi12 h01 h02 h11 hlt h1w h2w
  have hdi12 : 2 ≤ cycDist i₁ i₂ := by
    have hpos : 1 ≤ cycDist i₁ i₂ := by by_contra h; exact hi12 ((cycDist_eq_zero_iff _ _).mp (by omega))
    by_contra hlt
    have h1 : cycDist i₁ i₂ = 1 := by omega
    have heq : i₂ = nextIdx i₁ := Fin.ext (by dsimp [nextIdx]; rw [← add_cycDist_mod i₁ i₂, h1])
    exact max_cycle_no_consec_nbr C hmax hv₀ i₁ h01 (heq ▸ h02)
  have hdi21 : 2 ≤ cycDist i₂ i₁ := by
    have hpos : 1 ≤ cycDist i₂ i₁ := by by_contra h; exact hi12.symm ((cycDist_eq_zero_iff _ _).mp (by omega))
    by_contra hlt
    have h1 : cycDist i₂ i₁ = 1 := by omega
    have heq : i₁ = nextIdx i₂ := Fin.ext (by dsimp [nextIdx]; rw [← add_cycDist_mod i₂ i₁, h1])
    exact max_cycle_no_consec_nbr C hmax hv₀ i₂ h02 (heq ▸ h01)
  have hsum12 := cycDist_add_symm i₁ i₂ hi12
  have hd_ni1_i2 : cycDist (nextIdx i₁) i₂ = cycDist i₁ i₂ - 1 := by
    have := cycDist_nextIdx_left hℓ i₁ i₂ hi12; omega
  have hd_ni2_i1 : cycDist (nextIdx i₂) i₁ = cycDist i₂ i₁ - 1 := by
    have := cycDist_nextIdx_left hℓ i₂ i₁ hi12.symm; omega
  have hne_ni1 : i₁ ≠ nextIdx i₁ := (nextIdx_ne_self hℓ i₁).symm
  have hd_ni1_i1 : cycDist (nextIdx i₁) i₁ = ℓ - 1 := by
    have h1 : cycDist i₁ (nextIdx i₁) = 1 := by
      have := cycDist_nextIdx_right hℓ i₁ i₁ (nextIdx_ne_self hℓ i₁); rw [cycDist_self] at this; omega
    have := cycDist_add_symm i₁ (nextIdx i₁) hne_ni1; omega
  have hni2_ne_ni1 : nextIdx i₂ ≠ nextIdx i₁ := fun h => hi12 (nextIdx_injective hℓ h).symm
  have hd_ni1_ni2 : cycDist (nextIdx i₁) (nextIdx i₂) = cycDist (nextIdx i₁) i₂ + 1 :=
    cycDist_nextIdx_right hℓ (nextIdx i₁) i₂ hni2_ne_ni1
  have hI2_dist : ∀ w ∈ I₂, cycDist (nextIdx i₂) w ≤ cycDist (nextIdx i₂) i₁ := by
    intro w hw
    have hgt : cycDist (nextIdx i₁) i₂ < cycDist (nextIdx i₁) w := by
      have := (Finset.mem_filter.mp hw).2; omega
    have hle1 : cycDist (nextIdx i₁) (nextIdx i₂) ≤ cycDist (nextIdx i₁) w := by omega
    have htri1 := cycDist_add_of_le (nextIdx i₁) (nextIdx i₂) w hle1
    have hlt_w : cycDist (nextIdx i₁) w < ℓ := cycDist_lt (by omega) _ _
    omega
  have hB12_disj : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun w hw1 hw2 => by
    have hwI2 := (Finset.mem_filter.mp hw1).1
    have h1w := (Finset.mem_filter.mp hw1).2
    have h2w := (Finset.mem_filter.mp hw2).2
    have hle := hI2_dist w hwI2
    by_cases hwi1 : w = i₁
    · rw [hwi1] at h1w; exact max_cycle_no_consec_nbr C hmax hv₁ i₁ h1w h11
    · have hlt : cycDist (nextIdx i₂) w < cycDist (nextIdx i₂) i₁ := by
        have hne : cycDist (nextIdx i₂) w ≠ cycDist (nextIdx i₂) i₁ := fun heq => by
          apply hwi1; apply Fin.ext
          rw [← add_cycDist_mod (nextIdx i₂) w, heq, add_cycDist_mod (nextIdx i₂) i₁]
        omega
      exact bmsv_splice_B1_B2_disj C hmax hv₀ hv₁ hne01 hi12 h01 h02 h11 hlt h1w h2w
  let F₁ : Finset (Fin ℓ) := (A_idx.erase i₂).image nextIdx
  have hi₂_in_A : i₂ ∈ A_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h02⟩
  have hF₁_card : F₁.card = A_idx.card - 1 := by
    rw [Finset.card_image_of_injective _ (nextIdx_injective hℓ), Finset.card_erase_of_mem hi₂_in_A]
  have hF₁_sub_I₁ : F₁ ⊆ I₁ := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
    have hj_ne_i2 : j ≠ i₂ := (Finset.mem_erase.mp hj).1
    have hjA : j ∈ A_idx := (Finset.mem_erase.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases hji1 : j = i₁
    · rw [hji1, cycDist_self]; exact Nat.zero_le _
    · have hj_le : cycDist i₁ j ≤ cycDist i₁ i₂ := hA_le_i2 j hjA
      have hj_lt : cycDist i₁ j < cycDist i₁ i₂ := by
        have hne : cycDist i₁ j ≠ cycDist i₁ i₂ := fun heq => by
          apply hj_ne_i2; apply Fin.ext
          rw [← add_cycDist_mod i₁ j, heq, add_cycDist_mod i₁ i₂]
        omega
      have h1 := cycDist_nextIdx_left hℓ i₁ j (Ne.symm hji1)
      have hnj_ne_ni1 : nextIdx j ≠ nextIdx i₁ := fun h => hji1 (nextIdx_injective hℓ h)
      have h2 := cycDist_nextIdx_right hℓ (nextIdx i₁) j hnj_ne_ni1
      omega
  have hF₁_disj_A₁ : Disjoint F₁ A₁ := Finset.disjoint_left.mpr fun w hwF hwA => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hwF
    have hjA : j ∈ A_idx := (Finset.mem_erase.mp hj).2
    have h0j : H.Adj v₀ (C.f j) := (Finset.mem_filter.mp hjA).2
    have h1j2 : H.Adj v₁ (C.f (nextIdx (nextIdx j))) := (Finset.mem_filter.mp hwA).2
    by_cases hji1 : j = i₁
    · rw [hji1] at h1j2; exact max_cycle_no_consec_nbr C hmax hv₁ (nextIdx i₁) h11 h1j2
    · exact bmsv_splice_A1_no_succ C hmax hv₀ hv₁ hne01 (Ne.symm hji1) h01 h0j h11 h1j2
  have hF₁_disj_A₂ : Disjoint F₁ A₂ := Finset.disjoint_left.mpr fun w hwF hwA => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hwF
    have hj_ne_i2 : j ≠ i₂ := (Finset.mem_erase.mp hj).1
    have h0j : H.Adj v₀ (C.f j) := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
    have hadj : H.Adj (C.f (nextIdx i₂)) (C.f (nextIdx j)) := (Finset.mem_filter.mp hwA).2
    exact max_cycle_succ_not_adj C hmax hv₀ hj_ne_i2.symm h02 h0j hadj
  have hi₁_in_I₂ : i₁ ∈ I₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hi₁_not_B₁ : i₁ ∉ B₁ := fun h =>
    max_cycle_no_consec_nbr C hmax hv₁ i₁ (Finset.mem_filter.mp h).2 h11
  have hi₁_not_B₂ : i₁ ∉ B₂ := fun h =>
    max_cycle_succ_not_adj C hmax hv₀ hi12.symm h02 h01 (Finset.mem_filter.mp h).2
  have hI1_bound : A₁.card + A₂.card + F₁.card ≤ I₁.card := by
    have hsub : (A₁ ∪ A₂) ∪ F₁ ⊆ I₁ :=
      Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) hF₁_sub_I₁
    have hdisjF : Disjoint (A₁ ∪ A₂) F₁ := Finset.disjoint_union_left.mpr ⟨hF₁_disj_A₁.symm, hF₁_disj_A₂.symm⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisjF, Finset.card_union_of_disjoint hA12_disj] at hle
    exact hle
  have hI2_bound : B₁.card + B₂.card + 1 ≤ I₂.card := by
    have hsub : B₁ ∪ B₂ ⊆ I₂.erase i₁ := fun w hw =>
      Finset.mem_erase.mpr ⟨fun heq => by
        subst heq; rcases Finset.mem_union.mp hw with h1 | h2
        · exact hi₁_not_B₁ h1
        · exact hi₁_not_B₂ h2,
        by rcases Finset.mem_union.mp hw with h1 | h2
           · exact (Finset.mem_filter.mp h1).1
           · exact (Finset.mem_filter.mp h2).1⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hB12_disj, Finset.card_erase_of_mem hi₁_in_I₂] at hle
    have hpos : 1 ≤ I₂.card := Finset.card_pos.mpr ⟨i₁, hi₁_in_I₂⟩
    omega
  have hdeg1_le : H.degree v₁ ≤ A₁.card + B₁.card + 1 := by
    rw [← H.card_neighborFinset_eq_degree]
    have hsub : H.neighborFinset v₁ ⊆
        insert (C.f (nextIdx i₁)) ((A₁.image (fun w => C.f (nextIdx w))) ∪ (B₁.image C.f)) := by
      intro x hx
      have h1x : H.Adj v₁ x := (H.mem_neighborFinset v₁ x).mp hx
      have hxC : x ∈ C.verts := by by_contra hxout; exact hdom v₁ hv₁ x hxout h1x
      obtain ⟨j, rfl⟩ := C.mem_verts.mp hxC
      by_cases hj : j = nextIdx i₁
      · rw [hj]; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ?_
        by_cases hjI2 : j ∈ I₂
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hjI2, h1x⟩, rfl⟩)
        · have hjI1 : j ∈ I₁ := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_contra hnot; exact hjI2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
          have hle := (Finset.mem_filter.mp hjI1).2
          have hprev_I1 : prevIdx j ∈ I₁ := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have := cycDist_prevIdx_right hℓ (nextIdx i₁) j (Ne.symm hj)
            omega
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨prevIdx j, Finset.mem_filter.mpr ⟨hprev_I1, ?_⟩, ?_⟩)
          · rw [nextIdx_prevIdx hℓ]; exact h1x
          · rw [nextIdx_prevIdx hℓ]
    have h1 := Finset.card_le_card hsub
    have h2 : (insert (C.f (nextIdx i₁)) ((A₁.image (fun w => C.f (nextIdx w))) ∪ (B₁.image C.f))).card ≤
        1 + ((A₁.image (fun w => C.f (nextIdx w))).card + (B₁.image C.f).card) := by
      have ha := Finset.card_insert_le (C.f (nextIdx i₁)) ((A₁.image (fun w => C.f (nextIdx w))) ∪ (B₁.image C.f))
      have hb := Finset.card_union_le (A₁.image (fun w => C.f (nextIdx w))) (B₁.image C.f)
      omega
    have h3 : (A₁.image (fun w => C.f (nextIdx w))).card ≤ A₁.card := Finset.card_image_le
    have h4 : (B₁.image C.f).card ≤ B₁.card := Finset.card_image_le
    omega
  have hdegz_le : H.degree z ≤ A₂.card + B₂.card + D.card := by
    rw [← H.card_neighborFinset_eq_degree]
    have hsub : H.neighborFinset z ⊆
        (A₂.image C.f) ∪ (B₂.image (fun w => C.f (nextIdx w))) ∪ D := by
      intro x hx
      have hzx : H.Adj z x := (H.mem_neighborFinset z x).mp hx
      by_cases hxC : x ∈ C.verts
      · obtain ⟨j, rfl⟩ := C.mem_verts.mp hxC
        refine Finset.mem_union_left _ ?_
        by_cases hjI1 : j ∈ I₁
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hjI1, hzx⟩, rfl⟩)
        · have hj_ne_ni2 : j ≠ nextIdx i₂ := fun h => by rw [h] at hzx; exact H.loopless.irrefl z hzx
          have hjI2 : j ∈ I₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hle =>
            hjI1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)⟩
          have hprev_I2 : prevIdx j ∈ I₂ := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hgt : cycDist (nextIdx i₁) i₂ < cycDist (nextIdx i₁) j := by
              have := (Finset.mem_filter.mp hjI2).2; omega
            have hj_ne_ni1 : j ≠ nextIdx i₁ := fun h => by rw [h, cycDist_self] at hgt; omega
            have hprev_d := cycDist_prevIdx_right hℓ (nextIdx i₁) j (Ne.symm hj_ne_ni1)
            have hne_step : cycDist (nextIdx i₁) j ≠ cycDist (nextIdx i₁) i₂ + 1 := fun heq => by
              apply hj_ne_ni2; apply Fin.ext
              rw [← add_cycDist_mod (nextIdx i₁) j, heq, ← hd_ni1_ni2, add_cycDist_mod (nextIdx i₁) (nextIdx i₂)]
            omega
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨prevIdx j, Finset.mem_filter.mpr ⟨hprev_I2, ?_⟩, ?_⟩)
          · rw [nextIdx_prevIdx hℓ]; exact hzx
          · rw [nextIdx_prevIdx hℓ]
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxC⟩, hzx⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le ((A₂.image C.f) ∪ (B₂.image (fun w => C.f (nextIdx w)))) D
    have h3 := Finset.card_union_le (A₂.image C.f) (B₂.image (fun w => C.f (nextIdx w)))
    have h4 : (A₂.image C.f).card ≤ A₂.card := Finset.card_image_le
    have h5 : (B₂.image (fun w => C.f (nextIdx w))).card ≤ B₂.card := Finset.card_image_le
    omega
  have hD_le : D.card + 2 ≤ Fintype.card W - ℓ := by
    have hsub : D ⊆ ((Finset.univ \ C.verts).erase v₀).erase v₁ := fun x hx => by
      have ⟨hxs, hzx⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_erase.mpr ⟨fun heq => h1z_na (heq ▸ hzx.symm),
        Finset.mem_erase.mpr ⟨fun heq => h0z_na (heq ▸ hzx.symm), hxs⟩⟩
    have hv₀_in : v₀ ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv₀⟩
    have hv₁_in : v₁ ∈ (Finset.univ \ C.verts).erase v₀ :=
      Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv₁⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv₁_in, Finset.card_erase_of_mem hv₀_in,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, C.card_verts] at hle
    have hle_ℓ : ℓ + 2 ≤ Fintype.card W := by
      have h2 : ({v₀, v₁} : Finset W) ⊆ Finset.univ \ C.verts := by
        intro x hx; simp at hx; rcases hx with rfl | rfl
        · exact hv₀_in
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv₁⟩
      have hc := Finset.card_le_card h2
      rw [Finset.card_pair hne01, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, C.card_verts] at hc
      have : ℓ ≤ Fintype.card W := by rw [← C.card_verts]; exact Finset.card_le_univ _
      omega
    omega
  have hsig := hsigma3 v₀ v₁ z hne01 h0z_ne h1z_ne h01_na h0z_na h1z_na
  omega

/-- **Corollary (BMSV Lemma 8, full independent set form)**:
Under the same hypotheses, `(V \ C.verts) ∪ N_C(v₀)⁺` is an independent set in `H`. -/
theorem bmsv_lemma8_indep (H : SimpleGraph W) [DecidableRel H.Adj]
    {ℓ : ℕ} (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    (hdom : ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ H.Adj x y)
    (hsigma3 : ∀ x y z : W, x ≠ y → x ≠ z → y ≠ z →
      ¬ H.Adj x y → ¬ H.Adj x z → ¬ H.Adj y z →
      Fintype.card W ≤ H.degree x + H.degree y + H.degree z)
    {v₀ : W} (hv₀ : v₀ ∉ C.verts) (hdeg0 : 2 ≤ H.degree v₀) :
    let S := (Finset.univ \ C.verts) ∪
      (Finset.univ.filter (fun i : Fin ℓ => H.Adj v₀ (C.f i))).image (fun i => C.f (nextIdx i))
    ∀ x ∈ S, ∀ y ∈ S, ¬ H.Adj x y := by
  intro S x hx y hy
  rcases Finset.mem_union.mp hx with hxout | hxsucc <;> rcases Finset.mem_union.mp hy with hyout | hysucc
  · exact hdom x (Finset.mem_sdiff.mp hxout).2 y (Finset.mem_sdiff.mp hyout).2
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hysucc
    exact bmsv_lemma8_no_out_to_succ H C hmax hdom hsigma3 hv₀ hdeg0
      (Finset.mem_sdiff.mp hxout).2 (Finset.mem_filter.mp hi).2
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxsucc
    exact fun hadj => bmsv_lemma8_no_out_to_succ H C hmax hdom hsigma3 hv₀ hdeg0
      (Finset.mem_sdiff.mp hyout).2 (Finset.mem_filter.mp hi).2 hadj.symm
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxsucc
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hysucc
    by_cases hij : i = j
    · subst hij; exact H.loopless.irrefl _
    · exact max_cycle_succ_not_adj C hmax hv₀ hij
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

end WOWII190
