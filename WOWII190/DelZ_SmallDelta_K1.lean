import WOWII190.DelZ_OneTough

/-!
# DelZ_SmallDelta_K1.lean

Helpers for closing `2s + 1 ≤ n ≤ 2s + 4` (`Δ ∈ {1, 2, 3, 4}`, `s ≥ 19`) when `G - z`
is NOT 1-tough:
- `bipartiteCycle_path_xy` and `bipartiteCycle_path_yx`: unroll `bipartite_hamCycle_of_ore`
  into a `PathVec G (2 * k - 1)` starting/ending at prescribed vertices
- `delZ_smallDelta_k1`: closes `k = 1` for `1 ≤ Δ ≤ 4`
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma bipartiteCycle_path_xy (G : SimpleGraph V) (X Y : Finset V) (hdisj : Disjoint X Y)
    {k : ℕ} (hk : 2 ≤ k) (fx fy : Fin k → V)
    (hfx_inj : Function.Injective fx) (hfy_inj : Function.Injective fy)
    (hfx_X : ∀ i, fx i ∈ X) (hfy_Y : ∀ i, fy i ∈ Y)
    (hstep1 : ∀ i : Fin k, G.Adj (fx i) (fy i))
    (hstep2 : ∀ i : Fin k, G.Adj (fy i) (fx ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩))
    (r : Fin k) :
    ∃ P : PathVec G (2 * k - 1),
      P.f 0 = fx r ∧
      P.f (Fin.last (2 * k - 1)) = fy ⟨(r.1 + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩ ∧
      ∀ i, P.f i ∈ X ∪ Y := by
  have hpos : 0 < k := by omega
  let f : Fin (2 * k - 1 + 1) → V := fun i =>
    if i.1 % 2 = 0 then
      fx ⟨(r.1 + i.1 / 2) % k, Nat.mod_lt _ hpos⟩
    else
      fy ⟨(r.1 + i.1 / 2) % k, Nat.mod_lt _ hpos⟩
  have hmod_inj : ∀ a b : ℕ, a < k → b < k → (r.1 + a) % k = (r.1 + b) % k → a = b := by
    intro a b ha hb hmod
    have hr : r.1 < k := r.2
    by_cases h1 : r.1 + a < k <;> by_cases h2 : r.1 + b < k
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
    · rw [Nat.mod_eq_of_lt h1] at hmod
      rw [Nat.mod_eq_sub_mod (le_of_not_gt h2), Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · rw [Nat.mod_eq_of_lt h2] at hmod
      rw [Nat.mod_eq_sub_mod (le_of_not_gt h1), Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · rw [Nat.mod_eq_sub_mod (le_of_not_gt h1), Nat.mod_eq_of_lt (by omega)] at hmod
      rw [Nat.mod_eq_sub_mod (le_of_not_gt h2), Nat.mod_eq_of_lt (by omega)] at hmod
      omega
  refine ⟨⟨f, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only [f] at hij
    by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0
    · simp only [hi, hj, ↓reduceIte] at hij
      have h1 := congrArg Fin.val (hfx_inj hij); dsimp only at h1
      have hdiv := hmod_inj (i.1 / 2) (j.1 / 2) (by omega) (by omega) h1
      exact Fin.ext (by omega)
    · simp only [hi, hj, ↓reduceIte] at hij
      exact absurd (hij ▸ hfx_X _) (Finset.disjoint_right.mp hdisj (hfy_Y _))
    · simp only [hi, hj, ↓reduceIte] at hij
      exact absurd (hij.symm ▸ hfx_X _) (Finset.disjoint_right.mp hdisj (hfy_Y _))
    · simp only [hi, hj, ↓reduceIte] at hij
      have h1 := congrArg Fin.val (hfy_inj hij); dsimp only at h1
      have hdiv := hmod_inj (i.1 / 2) (j.1 / 2) (by omega) (by omega) h1
      exact Fin.ext (by omega)
  · intro t
    dsimp only [f]
    by_cases ht : t.1 % 2 = 0
    · have h1 : (t.castSucc : Fin (2 * k - 1 + 1)).1 % 2 = 0 := by simp [ht]
      have h2 : ¬ ((t.succ : Fin (2 * k - 1 + 1)).1 % 2 = 0) := by simp; omega
      simp only [h1, h2, ↓reduceIte]
      convert hstep1 ⟨(r.1 + t.1 / 2) % k, Nat.mod_lt _ hpos⟩ using 2
      · exact Fin.ext (by simp)
      · exact Fin.ext (by simp; congr 1; omega)
    · have h1 : ¬ ((t.castSucc : Fin (2 * k - 1 + 1)).1 % 2 = 0) := by simp [ht]
      have h2 : (t.succ : Fin (2 * k - 1 + 1)).1 % 2 = 0 := by simp; omega
      simp only [h1, h2, ↓reduceIte]
      convert hstep2 ⟨(r.1 + t.1 / 2) % k, Nat.mod_lt _ hpos⟩ using 2
      · exact Fin.ext (by simp)
      · apply Fin.ext; dsimp only
        have hdiv : (t.succ : Fin (2 * k - 1 + 1)).1 / 2 = t.1 / 2 + 1 := by simp; omega
        rw [hdiv, ← Nat.add_assoc, ← Nat.mod_add_mod (r.1 + t.1 / 2) k 1]
  · dsimp only [f]; simp [Nat.mod_eq_of_lt r.2]
  · dsimp only [f]
    have hodd : ¬ ((Fin.last (2 * k - 1)).1 % 2 = 0) := by simp; omega
    simp only [hodd, ↓reduceIte]
    congr 1; apply Fin.ext; simp; congr 1; omega
  · intro i; dsimp only [f]
    split_ifs
    · exact mem_union_left Y (hfx_X _)
    · exact mem_union_right X (hfy_Y _)

omit [Fintype V] in
lemma bipartiteCycle_path_yx (G : SimpleGraph V) (X Y : Finset V) (hdisj : Disjoint X Y)
    {k : ℕ} (hk : 2 ≤ k) (fx fy : Fin k → V)
    (hfx_inj : Function.Injective fx) (hfy_inj : Function.Injective fy)
    (hfx_X : ∀ i, fx i ∈ X) (hfy_Y : ∀ i, fy i ∈ Y)
    (hstep1 : ∀ i : Fin k, G.Adj (fx i) (fy i))
    (hstep2 : ∀ i : Fin k, G.Adj (fy i) (fx ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩))
    (r : Fin k) :
    ∃ P : PathVec G (2 * k - 1),
      P.f 0 = fy r ∧
      P.f (Fin.last (2 * k - 1)) = fx r ∧
      ∀ i, P.f i ∈ X ∪ Y := by
  have hpos : 0 < k := by omega
  let f : Fin (2 * k - 1 + 1) → V := fun i =>
    if i.1 % 2 = 0 then
      fy ⟨(r.1 + i.1 / 2) % k, Nat.mod_lt _ hpos⟩
    else
      fx ⟨(r.1 + (i.1 + 1) / 2) % k, Nat.mod_lt _ hpos⟩
  have hmod_inj : ∀ a b : ℕ, a < k → b < k → (r.1 + a) % k = (r.1 + b) % k → a = b := by
    intro a b ha hb hmod
    have hr : r.1 < k := r.2
    by_cases h1 : r.1 + a < k <;> by_cases h2 : r.1 + b < k
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
    · rw [Nat.mod_eq_of_lt h1] at hmod
      rw [Nat.mod_eq_sub_mod (le_of_not_gt h2), Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · rw [Nat.mod_eq_of_lt h2] at hmod
      rw [Nat.mod_eq_sub_mod (le_of_not_gt h1), Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · rw [Nat.mod_eq_sub_mod (le_of_not_gt h1), Nat.mod_eq_of_lt (by omega)] at hmod
      rw [Nat.mod_eq_sub_mod (le_of_not_gt h2), Nat.mod_eq_of_lt (by omega)] at hmod
      omega
  refine ⟨⟨f, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only [f] at hij
    by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0
    · simp only [hi, hj, ↓reduceIte] at hij
      have h1 := congrArg Fin.val (hfy_inj hij); dsimp only at h1
      have hdiv := hmod_inj (i.1 / 2) (j.1 / 2) (by omega) (by omega) h1
      exact Fin.ext (by omega)
    · simp only [hi, hj, ↓reduceIte] at hij
      exact absurd (hij.symm ▸ hfx_X _) (Finset.disjoint_right.mp hdisj (hfy_Y _))
    · simp only [hi, hj, ↓reduceIte] at hij
      exact absurd (hij ▸ hfx_X _) (Finset.disjoint_right.mp hdisj (hfy_Y _))
    · simp only [hi, hj, ↓reduceIte] at hij
      have h1 := congrArg Fin.val (hfx_inj hij); dsimp only at h1
      have ha : (i.1 + 1) / 2 % k = (j.1 + 1) / 2 % k := by
        have hstep : ∀ m : ℕ, (r.1 + m) % k = (r.1 + m % k) % k := fun m => by
          rw [Nat.add_mod, Nat.mod_eq_of_lt r.2]
        have h1' : (r.1 + (i.1 + 1) / 2 % k) % k = (r.1 + (j.1 + 1) / 2 % k) % k := by
          rw [← hstep ((i.1 + 1) / 2), ← hstep ((j.1 + 1) / 2)]; exact h1
        exact hmod_inj ((i.1 + 1) / 2 % k) ((j.1 + 1) / 2 % k) (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) h1'
      have h1le : (i.1 + 1) / 2 ≤ k := by omega
      have h2le : (j.1 + 1) / 2 ≤ k := by omega
      have h1pos : 1 ≤ (i.1 + 1) / 2 := by omega
      have h2pos : 1 ≤ (j.1 + 1) / 2 := by omega
      have heq : (i.1 + 1) / 2 = (j.1 + 1) / 2 := by
        by_cases hik : (i.1 + 1) / 2 = k <;> by_cases hjk : (j.1 + 1) / 2 = k
        · omega
        · rw [hik, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at ha; omega
        · rw [hjk, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at ha; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ha; exact ha
      exact Fin.ext (by omega)
  · intro t
    dsimp only [f]
    by_cases ht : t.1 % 2 = 0
    · have h1 : (t.castSucc : Fin (2 * k - 1 + 1)).1 % 2 = 0 := by simp [ht]
      have h2 : ¬ ((t.succ : Fin (2 * k - 1 + 1)).1 % 2 = 0) := by simp; omega
      simp only [h1, h2, ↓reduceIte]
      convert hstep2 ⟨(r.1 + t.1 / 2) % k, Nat.mod_lt _ hpos⟩ using 2
      · exact Fin.ext (by simp)
      · apply Fin.ext; dsimp only
        have hdiv : ((t.succ : Fin (2 * k - 1 + 1)).1 + 1) / 2 = t.1 / 2 + 1 := by simp; omega
        rw [hdiv, ← Nat.add_assoc, ← Nat.mod_add_mod (r.1 + t.1 / 2) k 1]
    · have h1 : ¬ ((t.castSucc : Fin (2 * k - 1 + 1)).1 % 2 = 0) := by simp [ht]
      have h2 : (t.succ : Fin (2 * k - 1 + 1)).1 % 2 = 0 := by simp; omega
      simp only [h1, h2, ↓reduceIte]
      convert (hstep1 ⟨(r.1 + (t.1 + 1) / 2) % k, Nat.mod_lt _ hpos⟩) using 2
      · exact Fin.ext (by simp)
      · exact Fin.ext (by simp)
  · dsimp only [f]; simp [Nat.mod_eq_of_lt r.2]
  · dsimp only [f]
    have hodd : ¬ ((Fin.last (2 * k - 1)).1 % 2 = 0) := by simp; omega
    simp only [hodd, ↓reduceIte]
    congr 1; apply Fin.ext; dsimp only
    have hdiv : ((Fin.last (2 * k - 1)).1 + 1) / 2 = k := by simp; omega
    rw [hdiv, Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
  · intro i; dsimp only [f]
    split_ifs
    · exact mem_union_right X (hfy_Y _)
    · exact mem_union_left Y (hfx_X _)

lemma delZ_smallDelta_k1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ : ℕ}
    (hs : 8 ≤ s) (hΔ1 : 1 ≤ Δ) (hΔ4 : Δ ≤ 4)
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hLs : Ls G < 2 * (s : ℝ))
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 1)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    IsTraceable G := by
  classical
  obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hScard
  have huz : u ≠ z := fun h => hzS (h ▸ mem_singleton_self u)
  let C0 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ ({u} : Finset V), f ⟨w, h⟩ = 0)
  let C1 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ ({u} : Finset V), f ⟨w, h⟩ = 1)
  have hz0 : z ∉ C0 := fun h => by simp only [C0, mem_filter] at h; exact h.2.choose.1 rfl
  have hz1 : z ∉ C1 := fun h => by simp only [C1, mem_filter] at h; exact h.2.choose.1 rfl
  have hu0 : u ∉ C0 := fun h => by simp only [C0, mem_filter] at h; exact h.2.choose.2 (mem_singleton_self u)
  have hu1 : u ∉ C1 := fun h => by simp only [C1, mem_filter] at h; exact h.2.choose.2 (mem_singleton_self u)
  have hdisj : Disjoint C0 C1 := by
    rw [Finset.disjoint_left]; intro w h0 h1
    simp only [C0, C1, mem_filter, mem_univ, true_and] at h0 h1
    exact absurd (h0.choose_spec.symm.trans h1.choose_spec) (by decide)
  have hpart : ∀ v : V, v ≠ z → v ≠ u → v ∈ C0 ∨ v ∈ C1 := by
    intro v hvz hvu
    have hvn : v ∉ ({u} : Finset V) := fun h => hvu (mem_singleton.mp h)
    have hfin : f ⟨v, hvz, hvn⟩ = 0 ∨ f ⟨v, hvz, hvn⟩ = 1 := by
      have := (f ⟨v, hvz, hvn⟩).isLt
      rcases (show (f ⟨v, hvz, hvn⟩).1 = 0 ∨ (f ⟨v, hvz, hvn⟩).1 = 1 by omega) with h0 | h1
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h1)
    rcases hfin with h0 | h1
    · exact Or.inl (mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvn⟩, h0⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvn⟩, h1⟩)
  have hno01 : ∀ a ∈ C0, ∀ b ∈ C1, ¬ G.Adj a b := by
    intro a ha b hb hadj
    simp only [C0, C1, mem_filter, mem_univ, true_and] at ha hb
    obtain ⟨ha', e0⟩ := ha; obtain ⟨hb', e1⟩ := hb
    exact absurd (e0.symm.trans ((hno ⟨a, ha'⟩ ⟨b, hb'⟩ hadj).trans e1)) (by decide)
  have hcard_sum : C0.card + C1.card + 2 = Fintype.card V := by
    have hun : insert z (insert u (C0 ∪ C1)) = Finset.univ := by
      ext v; simp only [mem_insert, mem_union, mem_univ, iff_true]
      by_cases hvz : v = z
      · exact Or.inl hvz
      · by_cases hvu : v = u
        · exact Or.inr (Or.inl hvu)
        · exact Or.inr (Or.inr (hpart v hvz hvu))
    have h := congrArg Finset.card hun
    rw [card_insert_of_notMem (by simp [huz.symm, hz0, hz1]),
        card_insert_of_notMem (by simp [hu0, hu1]),
        card_union_of_disjoint hdisj, card_univ] at h
    omega
  have hC0_min : ∀ v ∈ C0, s - 2 ≤ (G.neighborFinset v ∩ C0).card := by
    intro v hv
    have hsub : G.neighborFinset v ⊆ insert z (insert u (G.neighborFinset v ∩ C0)) := fun y hy => by
      have hadj : G.Adj v y := (G.mem_neighborFinset v y).mp hy
      by_cases hyz : y = z
      · rw [hyz]; exact mem_insert_self z _
      · by_cases hyu : y = u
        · exact mem_insert_of_mem (by rw [hyu]; exact mem_insert_self u _)
        · rcases hpart y hyz hyu with hy0 | hy1
          · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hy, hy0⟩))
          · exact absurd hadj (hno01 v hv y hy1)
    have h1 := card_le_card hsub
    have h2 := card_insert_le (a := z) (s := insert u (G.neighborFinset v ∩ C0))
    have h3 := card_insert_le (a := u) (s := G.neighborFinset v ∩ C0)
    have hdeg := hrest v (fun h => hz0 (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hC1_min : ∀ v ∈ C1, s - 2 ≤ (G.neighborFinset v ∩ C1).card := by
    intro v hv
    have hsub : G.neighborFinset v ⊆ insert z (insert u (G.neighborFinset v ∩ C1)) := fun y hy => by
      have hadj : G.Adj v y := (G.mem_neighborFinset v y).mp hy
      by_cases hyz : y = z
      · rw [hyz]; exact mem_insert_self z _
      · by_cases hyu : y = u
        · exact mem_insert_of_mem (by rw [hyu]; exact mem_insert_self u _)
        · rcases hpart y hyz hyu with hy0 | hy1
          · exact absurd hadj.symm (hno01 y hy0 v hv)
          · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hy, hy1⟩))
    have h1 := card_le_card hsub
    have h2 := card_insert_le (a := z) (s := insert u (G.neighborFinset v ∩ C1))
    have h3 := card_insert_le (a := u) (s := G.neighborFinset v ∩ C1)
    have hdeg := hrest v (fun h => hz1 (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hC0_ge : s - 1 ≤ C0.card := by
    obtain ⟨w, hw⟩ := hf 0
    have hwC0 : w.1 ∈ C0 := mem_filter.mpr ⟨mem_univ w.1, w.2, hw⟩
    have hsub : G.neighborFinset w.1 ∩ C0 ⊆ C0.erase w.1 := fun y hy =>
      mem_erase.mpr ⟨((G.mem_neighborFinset w.1 y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
    have h1 := card_le_card hsub; rw [card_erase_of_mem hwC0] at h1
    have := hC0_min w.1 hwC0; omega
  have hC1_ge : s - 1 ≤ C1.card := by
    obtain ⟨w, hw⟩ := hf 1
    have hwC1 : w.1 ∈ C1 := mem_filter.mpr ⟨mem_univ w.1, w.2, hw⟩
    have hsub : G.neighborFinset w.1 ∩ C1 ⊆ C1.erase w.1 := fun y hy =>
      mem_erase.mpr ⟨((G.mem_neighborFinset w.1 y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
    have h1 := card_le_card hsub; rw [card_erase_of_mem hwC1] at h1
    have := hC1_min w.1 hwC1; omega
  have hHC0 : ∀ a ∈ C0, ∀ b ∈ C0, a ≠ b →
      ∃ P : PathVec G (C0.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ C0 :=
    fun a ha b hb hab => hamPath_in_finset_of_ore G C0 (by omega)
      (fun x hx y hy _ _ => by have h1 := hC0_min x hx; have h2 := hC0_min y hy; omega) ha hb hab
  have hHC1 : ∀ a ∈ C1, ∀ b ∈ C1, a ≠ b →
      ∃ P : PathVec G (C1.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ C1 :=
    fun a ha b hb hab => hamPath_in_finset_of_ore G C1 (by omega)
      (fun x hx y hy _ _ => by have h1 := hC1_min x hx; have h2 := hC1_min y hy; omega) ha hb hab
  let U0 := G.neighborFinset u ∩ C0
  let U1 := G.neighborFinset u ∩ C1
  have hU0c : U0.card = (G.neighborFinset u ∩ C0).card := rfl
  have hU1c : U1.card = (G.neighborFinset u ∩ C1).card := rfl
  have hu_sum : s - 1 ≤ U0.card + U1.card := by
    have hsub : G.neighborFinset u ⊆ insert z (U0 ∪ U1) := fun y hy => by
      have hadj : G.Adj u y := (G.mem_neighborFinset u y).mp hy
      by_cases hyz : y = z
      · rw [hyz]; exact mem_insert_self z _
      · have hyu : y ≠ u := hadj.ne.symm
        rcases hpart y hyz hyu with hy0 | hy1
        · exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨hy, hy0⟩))
        · exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨hy, hy1⟩))
    have h1 := card_le_card hsub; have h2 := card_insert_le (a := z) (s := U0 ∪ U1); have h3 := card_union_le U0 U1
    have hdeg := hrest u huz; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  by_cases hU0_e : U0 = ∅
  · exact k1_traceable_of_u_empty G hConn z u huz C0 C1 (by omega) (by omega) hdisj hz0 hz1 hu0 hu1
      hcard_sum hno01 hHC0 hHC1 hU0_e (by rw [hU0_e, card_empty] at hu_sum; omega)
  · by_cases hU1_e : U1 = ∅
    · exact k1_traceable_of_u_empty G hConn z u huz C1 C0 (by omega) (by omega) hdisj.symm hz1 hz0 hu1 hu0
        (by omega) (fun a ha b hb h => hno01 b hb a ha h.symm) hHC1 hHC0 hU1_e
        (by rw [hU1_e, card_empty] at hu_sum; omega)
    · have hU0_ne : U0.Nonempty := nonempty_iff_ne_empty.mpr hU0_e
      have hU1_ne : U1.Nonempty := nonempty_iff_ne_empty.mpr hU1_e
      have hglue_diff : ∀ (Ca Cb : Finset V), 3 ≤ Ca.card → 3 ≤ Cb.card → Disjoint Ca Cb →
          z ∉ Ca → z ∉ Cb → u ∉ Ca → u ∉ Cb → Ca.card + Cb.card + 2 = Fintype.card V →
          (∀ a ∈ Ca, ∀ b ∈ Ca, a ≠ b →
            ∃ P : PathVec G (Ca.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Ca) →
          (∀ a ∈ Cb, ∀ b ∈ Cb, a ≠ b →
            ∃ P : PathVec G (Cb.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Cb) →
          (G.neighborFinset u ∩ Cb).Nonempty →
          (∃ za ∈ Ca, ∃ ua ∈ Ca, za ≠ ua ∧ G.Adj z za ∧ G.Adj u ua) → IsTraceable G := by
        intro Ca Cb hCa3 hCb3 hdj hza hzb hua hub hcs hHCa hHCb hUb ⟨za, hzaC, ua, huaC, hne, hadj_z, hadj_u⟩
        obtain ⟨ub, hub'⟩ := hUb
        have hubC : ub ∈ Cb := (mem_inter.mp hub').2
        have hadj_ub : G.Adj u ub := (G.mem_neighborFinset u ub).mp (mem_inter.mp hub').1
        obtain ⟨bb, hbb⟩ := card_pos.mp (by rw [card_erase_of_mem hubC]; omega : 0 < (Cb.erase ub).card)
        obtain ⟨Pa, hPa0, hPal, hPaC⟩ := hHCa za hzaC ua huaC hne
        obtain ⟨Pb, hPb0, _, hPbC⟩ := hHCb ub hubC bb (mem_erase.mp hbb).2 (mem_erase.mp hbb).1.symm
        let Qa := Pa.consHead z (fun i h => hza (h ▸ hPaC i)) (hPa0 ▸ hadj_z)
        let Qb := Pb.consHead u (fun i h => hub (h ▸ hPbC i)) (hPb0 ▸ hadj_ub)
        have hQal : Qa.f (Fin.last _) = ua := by
          dsimp only [Qa, PathVec.consHead]
          have hnz : ¬ ((Fin.last (Ca.card - 1 + 1)).1 = 0) := by simp
          simp only [hnz, ↓reduceDIte]
          convert hPal using 2; exact Fin.ext (by simp)
        have hQb0 : Qb.f 0 = u := by simp [Qb, PathVec.consHead]
        have hQdisj : ∀ i j, Qa.f i ≠ Qb.f j := by
          intro i j; dsimp only [Qa, Qb, PathVec.consHead]
          split_ifs with h1 h2 h2
          · exact huz.symm
          · exact fun h => hzb (h ▸ hPbC _)
          · exact fun h => hua (h ▸ hPaC _)
          · exact fun h => (Finset.disjoint_left.mp hdj) (hPaC _) (h ▸ hPbC _)
        exact isTraceable_of_pathVec_card G (Qa.appendEdge Qb hQdisj (by rw [hQal, hQb0]; exact hadj_u.symm)) (by omega)
      have hglue_zu : ∀ (Ca Cb : Finset V), 3 ≤ Ca.card → 3 ≤ Cb.card → Disjoint Ca Cb →
          z ∉ Ca → z ∉ Cb → u ∉ Ca → u ∉ Cb → Ca.card + Cb.card + 2 = Fintype.card V →
          (∀ a ∈ Ca, ∀ b ∈ Ca, a ≠ b →
            ∃ P : PathVec G (Ca.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Ca) →
          (∀ a ∈ Cb, ∀ b ∈ Cb, a ≠ b →
            ∃ P : PathVec G (Cb.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Cb) →
          (G.neighborFinset u ∩ Cb).Nonempty →
          (∃ za ∈ Ca, G.Adj z za) → G.Adj z u → IsTraceable G := by
        intro Ca Cb hCa3 hCb3 hdj hza hzb hua hub hcs hHCa hHCb hUb ⟨za, hzaC, hadj_z⟩ hadj_zu
        obtain ⟨aa, haa⟩ := card_pos.mp (by rw [card_erase_of_mem hzaC]; omega : 0 < (Ca.erase za).card)
        obtain ⟨ub, hub'⟩ := hUb
        have hubC : ub ∈ Cb := (mem_inter.mp hub').2
        have hadj_ub : G.Adj u ub := (G.mem_neighborFinset u ub).mp (mem_inter.mp hub').1
        obtain ⟨bb, hbb⟩ := card_pos.mp (by rw [card_erase_of_mem hubC]; omega : 0 < (Cb.erase ub).card)
        obtain ⟨Pa, _, hPal, hPaC⟩ := hHCa aa (mem_erase.mp haa).2 za hzaC (mem_erase.mp haa).1
        obtain ⟨Pb, hPb0, _, hPbC⟩ := hHCb ub hubC bb (mem_erase.mp hbb).2 (mem_erase.mp hbb).1.symm
        let Qa := Pa.snocTail z (fun i h => hza (h ▸ hPaC i)) (hPal ▸ hadj_z.symm)
        let Qb := Pb.consHead u (fun i h => hub (h ▸ hPbC i)) (hPb0 ▸ hadj_ub)
        have hQal : Qa.f (Fin.last _) = z := by simp [Qa, PathVec.snocTail]
        have hQb0 : Qb.f 0 = u := by simp [Qb, PathVec.consHead]
        have hQdisj : ∀ i j, Qa.f i ≠ Qb.f j := by
          intro i j; dsimp only [Qa, Qb, PathVec.snocTail, PathVec.consHead]
          split_ifs with h1 h2 h2
          · exact fun h => hua (h ▸ hPaC _)
          · exact fun h => (Finset.disjoint_left.mp hdj) (hPaC _) (h ▸ hPbC _)
          · exact huz.symm
          · exact fun h => hzb (h ▸ hPbC _)
        exact isTraceable_of_pathVec_card G (Qa.appendEdge Qb hQdisj (by rw [hQal, hQb0]; exact hadj_zu)) (by omega)
      have hsingle_absurd : ∀ (Ca Cb : Finset V) (za : V),
          z ∉ Ca → z ∉ Cb → u ∉ Ca → u ∉ Cb → Disjoint Ca Cb →
          (∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb) →
          Ca.card + Cb.card = 2 * s + Δ - 2 →
          (∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b) →
          za ∈ Ca → G.Adj z za → G.Adj u za →
          (∀ w ∈ Ca, G.Adj z w → w = za) →
          (∀ w ∈ Ca, G.Adj u w → w = za) →
          (∀ w ∈ Cb, ¬ G.Adj z w) → ¬ G.Adj z u → False := by
        intro Ca Cb za hza hzb hua hub hdj hp hcs hnab hzaC hzza huza hZa hUa hZb hnzu
        let Na := G.neighborFinset za ∩ Ca
        let Ub := G.neighborFinset u ∩ Cb
        have hNa_c : s - 2 ≤ Na.card := by
          have hsub : G.neighborFinset za ⊆ insert z (insert u Na) := fun y hy => by
            have hadj : G.Adj za y := (G.mem_neighborFinset za y).mp hy
            by_cases hyz : y = z
            · rw [hyz]; exact mem_insert_self z _
            · by_cases hyu : y = u
              · exact mem_insert_of_mem (by rw [hyu]; exact mem_insert_self u _)
              · rcases hp y hyz hyu with hya | hyb
                · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hy, hya⟩))
                · exact absurd hadj (hnab za hzaC y hyb)
          have h1 := card_le_card hsub; have h2 := card_insert_le (a := z) (s := insert u Na)
          have h3 := card_insert_le (a := u) (s := Na)
          have hdeg := hrest za (fun h => hza (h ▸ hzaC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
        have hUb_c : s - 1 ≤ Ub.card := by
          have hsub : G.neighborFinset u ⊆ insert za Ub := fun y hy => by
            have hadj : G.Adj u y := (G.mem_neighborFinset u y).mp hy
            by_cases hyz : y = z
            · exact absurd (hyz ▸ hadj).symm hnzu
            · have hyu : y ≠ u := hadj.ne.symm
              rcases hp y hyz hyu with hya | hyb
              · rw [hUa y hya hadj]; exact mem_insert_self za _
              · exact mem_insert_of_mem (mem_inter.mpr ⟨hy, hyb⟩)
          have h1 := card_le_card hsub; have h2 := card_insert_le (a := za) (s := Ub)
          have hdeg := hrest u huz; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
        have hCa_ge : s + 1 ≤ Ca.card := by
          have hsub : Na ⊆ Ca.erase za := fun y hy =>
            mem_erase.mpr ⟨((G.mem_neighborFinset za y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
          obtain ⟨w, hw⟩ := card_pos.mp (by have := card_le_card hsub; omega : 0 < (Ca.erase za).card)
          have hwC : w ∈ Ca := (mem_erase.mp hw).2; have hwne : w ≠ za := (mem_erase.mp hw).1
          have hNw : G.neighborFinset w ⊆ Ca.erase w := fun y hy => by
            have hadj : G.Adj w y := (G.mem_neighborFinset w y).mp hy
            by_cases hyz : y = z
            · exact absurd (hZa w hwC (hyz ▸ hadj).symm) hwne
            · by_cases hyu : y = u
              · exact absurd (hUa w hwC (hyu ▸ hadj).symm) hwne
              · rcases hp y hyz hyu with hya | hyb
                · exact mem_erase.mpr ⟨hadj.ne.symm, hya⟩
                · exact absurd hadj (hnab w hwC y hyb)
          have h1 := card_le_card hNw; rw [card_erase_of_mem hwC] at h1
          have hdeg := hrest w (fun h => hza (h ▸ hwC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
        have hCb_ge : s ≤ Cb.card := by
          have hCb_pos : 0 < Cb.card := by
            have h1 : 0 < Ub.card := by have hh := hUb_c; omega
            exact lt_of_lt_of_le h1 (card_le_card (inter_subset_right : Ub ⊆ Cb))
          obtain ⟨w, hw⟩ := card_pos.mp hCb_pos
          have hNw : G.neighborFinset w ⊆ insert u (Cb.erase w) := fun y hy => by
            have hadj : G.Adj w y := (G.mem_neighborFinset w y).mp hy
            by_cases hyz : y = z
            · exact absurd (hyz ▸ hadj).symm (hZb w hw)
            · by_cases hyu : y = u
              · rw [hyu]; exact mem_insert_self u _
              · rcases hp y hyz hyu with hya | hyb
                · exact absurd hadj.symm (hnab y hya w hw)
                · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, hyb⟩)
          have h1 := card_le_card hNw; have h2 := card_insert_le (a := u) (s := Cb.erase w)
          rw [card_erase_of_mem hw] at h2
          have hdeg := hrest w (fun h => hzb (h ▸ hw)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
        let Ba := Ca \ insert za Na
        have hBa_c : Ba.card ≤ 3 := by
          have hsub : insert za Na ⊆ Ca := insert_subset hzaC inter_subset_right
          have hza_n : za ∉ Na := fun h => G.irrefl ((G.mem_neighborFinset za za).mp (mem_inter.mp h).1)
          have hle := card_le_card hsub
          have hsd := Finset.card_sdiff_of_subset hsub
          have hBac : Ba.card = (Ca \ insert za Na).card := rfl
          rw [card_insert_of_notMem hza_n] at hle hsd
          omega
        have hBa_miss : ∀ w ∈ Ba, (Na.filter (fun x => ¬ G.Adj x w)).card ≤ 1 := by
          intro w hw
          have hwC : w ∈ Ca := (mem_sdiff.mp hw).1; have hwn : w ∉ insert za Na := (mem_sdiff.mp hw).2
          have hwne : w ≠ za := fun h => hwn (h ▸ mem_insert_self za Na)
          have hNw : G.neighborFinset w ⊆ Ca.erase w := fun y hy => by
            have hadj : G.Adj w y := (G.mem_neighborFinset w y).mp hy
            by_cases hyz : y = z
            · exact absurd (hZa w hwC (hyz ▸ hadj).symm) hwne
            · by_cases hyu : y = u
              · exact absurd (hUa w hwC (hyu ▸ hadj).symm) hwne
              · rcases hp y hyz hyu with hya | hyb
                · exact mem_erase.mpr ⟨hadj.ne.symm, hya⟩
                · exact absurd hadj (hnab w hwC y hyb)
          have hsub : Na.filter (fun x => ¬ G.Adj x w) ⊆ (Ca.erase w) \ G.neighborFinset w := fun x hx => by
            have hxN : x ∈ Na := (mem_filter.mp hx).1
            have hxne : x ≠ w := fun h => hwn (mem_insert_of_mem (h ▸ hxN))
            exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxne, (inter_subset_right : Na ⊆ Ca) hxN⟩,
              fun hm => (mem_filter.mp hx).2 ((G.mem_neighborFinset w x).mp hm).symm⟩
          have h1 := card_le_card hsub; have h2 := card_le_card hNw
          rw [Finset.card_sdiff_of_subset hNw, card_erase_of_mem hwC] at h1
          have hdeg := hrest w (fun h => hza (h ▸ hwC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
        obtain ⟨va, hvaNa, hva0⟩ := exists_single_avg G Na Ba (r := 1) (m := 0) hBa_miss (by omega)
        have hva_dom : ∀ w ∈ Ba, G.Adj va w := by
          intro w hw
          by_contra hna
          have hpos : 0 < (Ba.filter (fun x => ¬ G.Adj va x)).card :=
            card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, hna⟩⟩
          omega
        by_cases hCb_s : Cb.card = s
        · let D : Finset V := insert va (insert u ({za} : Finset V))
          have hD_card : D.card ≤ Δ := by
            have h1 := card_insert_le (a := va) (s := insert u ({za} : Finset V))
            have h2 := card_insert_le (a := u) (s := ({za} : Finset V))
            rw [card_singleton] at h2; dsimp only [D]; omega
          have hD_conn : IsConnectedSet G D := by
            have h0 : IsConnectedSet G ({za} : Finset V) := ⟨⟨za, mem_singleton_self za⟩, fun x hx y hy => by
              rw [mem_singleton.mp hx, mem_singleton.mp hy]; exact rIn_refl G _ (mem_singleton_self za)⟩
            have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self za) huza
            have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self za))
              ((G.mem_neighborFinset za va).mp (mem_inter.mp hvaNa).1).symm
            exact h2
          have hD_dom : IsDomSet G D := by
            intro v
            by_cases hvz : v = z
            · exact ⟨za, by simp [D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z za).mpr hzza)⟩
            · by_cases hvu : v = u
              · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u _⟩
              · rcases hp v hvz hvu with hva | hvb
                · by_cases hvN : v ∈ insert za Na
                  · rcases mem_insert.mp hvN with hveq | hvN'
                    · exact ⟨za, by simp [D], by rw [hveq]; exact mem_insert_self za _⟩
                    · exact ⟨za, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v za).mpr
                        ((G.mem_neighborFinset za v).mp (mem_inter.mp hvN').1).symm)⟩
                  · exact ⟨va, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v va).mpr (hva_dom v (mem_sdiff.mpr ⟨hva, hvN⟩)).symm)⟩
                · have hvU : v ∈ Ub := by
                    by_contra hvnU
                    have hNw : G.neighborFinset v ⊆ Cb.erase v := fun y hy => by
                      have hadj : G.Adj v y := (G.mem_neighborFinset v y).mp hy
                      by_cases hyz : y = z
                      · exact absurd (hyz ▸ hadj).symm (hZb v hvb)
                      · by_cases hyu : y = u
                        · exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr (hyu ▸ hadj).symm, hvb⟩) hvnU
                        · rcases hp y hyz hyu with hya | hyb
                          · exact absurd hadj.symm (hnab y hya v hvb)
                          · exact mem_erase.mpr ⟨hadj.ne.symm, hyb⟩
                    have h1 := card_le_card hNw; rw [card_erase_of_mem hvb] at h1
                    have hdeg := hrest v (fun h => hzb (h ▸ hvb)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
                  exact ⟨u, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v u).mpr
                    ((G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1).symm)⟩
          have hls := ls_ge_of_cds G D hD_conn hD_dom
          have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
            exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
          linarith
        · have hCb_s1 : Cb.card = s + 1 := by omega
          have hΔ_eq4 : Δ = 4 := by omega
          obtain ⟨vb, hvbUb⟩ := card_pos.mp (by omega : 0 < Ub.card)
          let D : Finset V := insert vb (insert va (insert u ({za} : Finset V)))
          have hD_card : D.card ≤ Δ := by
            have h1 := card_insert_le (a := vb) (s := insert va (insert u ({za} : Finset V)))
            have h2 := card_insert_le (a := va) (s := insert u ({za} : Finset V))
            have h3 := card_insert_le (a := u) (s := ({za} : Finset V))
            rw [card_singleton] at h3; dsimp only [D]; omega
          have hD_conn : IsConnectedSet G D := by
            have h0 : IsConnectedSet G ({za} : Finset V) := ⟨⟨za, mem_singleton_self za⟩, fun x hx y hy => by
              rw [mem_singleton.mp hx, mem_singleton.mp hy]; exact rIn_refl G _ (mem_singleton_self za)⟩
            have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self za) huza
            have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self za))
              ((G.mem_neighborFinset za va).mp (mem_inter.mp hvaNa).1).symm
            have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_self u {za}))
              ((G.mem_neighborFinset u vb).mp (mem_inter.mp hvbUb).1).symm
            exact h3
          have hD_dom : IsDomSet G D := by
            intro v
            by_cases hvz : v = z
            · exact ⟨za, by simp [D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z za).mpr hzza)⟩
            · by_cases hvu : v = u
              · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u _⟩
              · rcases hp v hvz hvu with hva | hvb
                · by_cases hvN : v ∈ insert za Na
                  · rcases mem_insert.mp hvN with hveq | hvN'
                    · exact ⟨za, by simp [D], by rw [hveq]; exact mem_insert_self za _⟩
                    · exact ⟨za, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v za).mpr
                        ((G.mem_neighborFinset za v).mp (mem_inter.mp hvN').1).symm)⟩
                  · exact ⟨va, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v va).mpr (hva_dom v (mem_sdiff.mpr ⟨hva, hvN⟩)).symm)⟩
                · by_cases hvU : v ∈ Ub
                  · exact ⟨u, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v u).mpr
                      ((G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1).symm)⟩
                  · have hNw : G.neighborFinset v ⊆ Cb.erase v := fun y hy => by
                      have hadj : G.Adj v y := (G.mem_neighborFinset v y).mp hy
                      by_cases hyz : y = z
                      · exact absurd (hyz ▸ hadj).symm (hZb v hvb)
                      · by_cases hyu : y = u
                        · exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr (hyu ▸ hadj).symm, hvb⟩) hvU
                        · rcases hp y hyz hyu with hya | hyb
                          · exact absurd hadj.symm (hnab y hya v hvb)
                          · exact mem_erase.mpr ⟨hadj.ne.symm, hyb⟩
                    have hdeg := hrest v (fun h => hzb (h ▸ hvb)); rw [← G.card_neighborFinset_eq_degree] at hdeg
                    have heq := Finset.eq_of_subset_of_card_le hNw (by rw [card_erase_of_mem hvb]; omega)
                    have hvb_in : vb ∈ G.neighborFinset v := by
                      rw [heq]; exact mem_erase.mpr ⟨fun h => hvU (h ▸ hvbUb), (inter_subset_right : Ub ⊆ Cb) hvbUb⟩
                    exact ⟨vb, by simp [D], mem_insert_of_mem hvb_in⟩
          have hls := ls_ge_of_cds G D hD_conn hD_dom
          have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
            exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
          linarith
      by_cases h0d : ∃ z0 ∈ C0, ∃ u0 ∈ C0, z0 ≠ u0 ∧ G.Adj z z0 ∧ G.Adj u u0
      · exact hglue_diff C0 C1 (by omega) (by omega) hdisj hz0 hz1 hu0 hu1 hcard_sum hHC0 hHC1 hU1_ne h0d
      · by_cases h1d : ∃ z1 ∈ C1, ∃ u1 ∈ C1, z1 ≠ u1 ∧ G.Adj z z1 ∧ G.Adj u u1
        · exact hglue_diff C1 C0 (by omega) (by omega) hdisj.symm hz1 hz0 hu1 hu0 (by omega) hHC1 hHC0 hU0_ne h1d
        · by_cases hzC0 : ∃ z0 ∈ C0, G.Adj z z0
          · by_cases hzu : G.Adj z u
            · exact hglue_zu C0 C1 (by omega) (by omega) hdisj hz0 hz1 hu0 hu1 hcard_sum hHC0 hHC1 hU1_ne hzC0 hzu
            · exfalso
              obtain ⟨z0, hz0C, hadj_zz0⟩ := hzC0
              push Not at h0d h1d
              have hU0_eq : ∀ w ∈ C0, G.Adj u w → w = z0 := fun w hw haw => by
                by_contra hne; exact h0d z0 hz0C w hw (Ne.symm hne) hadj_zz0 haw
              obtain ⟨u0, hu0'⟩ := hU0_ne
              have hu0_eq : u0 = z0 := hU0_eq u0 (mem_inter.mp hu0').2 ((G.mem_neighborFinset u u0).mp (mem_inter.mp hu0').1)
              have hadj_uz0 : G.Adj u z0 := hu0_eq ▸ (G.mem_neighborFinset u u0).mp (mem_inter.mp hu0').1
              have hZ0_eq : ∀ w ∈ C0, G.Adj z w → w = z0 := fun w hw haw => by
                by_contra hne; exact h0d w hw z0 hz0C hne haw hadj_uz0
              have hU0_card1 : U0.card = 1 := by
                have heq : U0 = {z0} := by
                  ext w; simp only [U0, mem_inter, G.mem_neighborFinset, mem_singleton]
                  exact ⟨fun ⟨haw, hw0⟩ => hU0_eq w hw0 haw, fun h => h ▸ ⟨hadj_uz0, hz0C⟩⟩
                rw [heq, card_singleton]
              have hU1_ge2 : 2 ≤ U1.card := by omega
              have hZ1_empty : ∀ w ∈ C1, ¬ G.Adj z w := fun w hw haw => by
                have hpos : 0 < (U1.erase w).card := by
                  by_cases hm : w ∈ U1
                  · rw [card_erase_of_mem hm]; omega
                  · rw [erase_eq_of_notMem hm]; omega
                obtain ⟨u1, hu1'⟩ := card_pos.mp hpos
                exact h1d w hw u1 (mem_inter.mp (mem_erase.mp hu1').2).2 (mem_erase.mp hu1').1.symm
                  haw ((G.mem_neighborFinset u u1).mp (mem_inter.mp (mem_erase.mp hu1').2).1)
              exact hsingle_absurd C0 C1 z0 hz0 hz1 hu0 hu1 hdisj hpart (by omega) hno01 hz0C hadj_zz0 hadj_uz0 hZ0_eq hU0_eq hZ1_empty hzu
          · by_cases hzC1 : ∃ z1 ∈ C1, G.Adj z z1
            · by_cases hzu : G.Adj z u
              · exact hglue_zu C1 C0 (by omega) (by omega) hdisj.symm hz1 hz0 hu1 hu0 (by omega) hHC1 hHC0 hU0_ne hzC1 hzu
              · exfalso
                obtain ⟨z1, hz1C, hadj_zz1⟩ := hzC1
                push Not at h0d h1d hzC0
                have hU1_eq : ∀ w ∈ C1, G.Adj u w → w = z1 := fun w hw haw => by
                  by_contra hne; exact h1d z1 hz1C w hw (Ne.symm hne) hadj_zz1 haw
                obtain ⟨u1, hu1'⟩ := hU1_ne
                have hu1_eq : u1 = z1 := hU1_eq u1 (mem_inter.mp hu1').2 ((G.mem_neighborFinset u u1).mp (mem_inter.mp hu1').1)
                have hadj_uz1 : G.Adj u z1 := hu1_eq ▸ (G.mem_neighborFinset u u1).mp (mem_inter.mp hu1').1
                have hZ1_eq : ∀ w ∈ C1, G.Adj z w → w = z1 := fun w hw haw => by
                  by_contra hne; exact h1d w hw z1 hz1C hne haw hadj_uz1
                exact hsingle_absurd C1 C0 z1 hz1 hz0 hu1 hu0 hdisj.symm
                  (fun v hvz hvu => (hpart v hvz hvu).symm) (by omega)
                  (fun a ha b hb h => hno01 b hb a ha h.symm) hz1C hadj_zz1 hadj_uz1 hZ1_eq hU1_eq hzC0 hzu
            · exfalso
              push Not at hzC0 hzC1
              have hadj_zu : G.Adj z u := by
                obtain ⟨p⟩ := hConn z u
                cases p with
                | nil => exact absurd rfl huz.symm
                | cons hzw _ =>
                  rename_i w _
                  by_cases hwz : w = z
                  · exact absurd (hwz ▸ hzw) G.irrefl
                  · by_cases hwu : w = u
                    · exact hwu ▸ hzw
                    · rcases hpart w hwz hwu with hw0 | hw1
                      · exact absurd hzw (hzC0 w hw0)
                      · exact absurd hzw (hzC1 w hw1)
              have hC0_nbr : ∀ w ∈ C0, G.neighborFinset w ⊆ insert u (C0.erase w) := fun w hw y hy => by
                have hadj : G.Adj w y := (G.mem_neighborFinset w y).mp hy
                by_cases hyz : y = z
                · exact absurd (hyz ▸ hadj).symm (hzC0 w hw)
                · by_cases hyu : y = u
                  · rw [hyu]; exact mem_insert_self u _
                  · rcases hpart y hyz hyu with hy0 | hy1
                    · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, hy0⟩)
                    · exact absurd hadj (hno01 w hw y hy1)
              have hC1_nbr : ∀ w ∈ C1, G.neighborFinset w ⊆ insert u (C1.erase w) := fun w hw y hy => by
                have hadj : G.Adj w y := (G.mem_neighborFinset w y).mp hy
                by_cases hyz : y = z
                · exact absurd (hyz ▸ hadj).symm (hzC1 w hw)
                · by_cases hyu : y = u
                  · rw [hyu]; exact mem_insert_self u _
                  · rcases hpart y hyz hyu with hy0 | hy1
                    · exact absurd hadj.symm (hno01 y hy0 w hw)
                    · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, hy1⟩)
              have hC0_s : s ≤ C0.card := by
                obtain ⟨w, hw⟩ := hU0_ne; have hwC := (mem_inter.mp hw).2
                have h1 := card_le_card (hC0_nbr w hwC); have h2 := card_insert_le (a := u) (s := C0.erase w)
                rw [card_erase_of_mem hwC] at h2
                have hdeg := hrest w (fun h => hz0 (h ▸ hwC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
              have hC1_s : s ≤ C1.card := by
                obtain ⟨w, hw⟩ := hU1_ne; have hwC := (mem_inter.mp hw).2
                have h1 := card_le_card (hC1_nbr w hwC); have h2 := card_insert_le (a := u) (s := C1.erase w)
                rw [card_erase_of_mem hwC] at h2
                have hdeg := hrest w (fun h => hz1 (h ▸ hwC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
              have hside_le : ∀ (C : Finset V) (a : ℕ), z ∉ C → u ∉ C → C.card = s + a → a ≤ 2 →
                  (∀ w ∈ C, G.neighborFinset w ⊆ insert u (C.erase w)) → (G.neighborFinset u ∩ C).Nonempty →
                  ∃ E : Finset V, 2 * E.card ≤ 3 * a ∧ IsConnectedSet G (insert u E) ∧
                    ∀ v ∈ C, ∃ d ∈ insert u E, v = d ∨ G.Adj v d := by
                intro C a hzC huC hCc ha2 hCn hUn
                let U := G.neighborFinset u ∩ C
                rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
                · refine ⟨∅, by simp, ⟨⟨u, mem_insert_self u ∅⟩, fun x hx y hy => by
                    simp only [insert_empty_eq, mem_singleton] at hx hy; rw [hx, hy]; exact rIn_refl G _ (mem_insert_self u ∅)⟩, ?_⟩
                  intro v hvC
                  have hvU : v ∈ U := by
                    by_contra hvnU
                    have hNw : G.neighborFinset v ⊆ C.erase v := fun y hy => by
                      rcases mem_insert.mp (hCn v hvC hy) with hyu | hyC
                      · exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr (hyu ▸ (G.mem_neighborFinset v y).mp hy).symm, hvC⟩) hvnU
                      · exact hyC
                    have h1 := card_le_card hNw; rw [card_erase_of_mem hvC] at h1
                    have hdeg := hrest v (fun h => hzC (h ▸ hvC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
                  exact ⟨u, mem_insert_self u ∅, Or.inr ((G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1).symm⟩
                · obtain ⟨v0, hv0U⟩ := hUn
                  have hv0C : v0 ∈ C := (mem_inter.mp hv0U).2
                  have hconn : IsConnectedSet G (insert u ({v0} : Finset V)) := by
                    have h0 : IsConnectedSet G ({u} : Finset V) := ⟨⟨u, mem_singleton_self u⟩, fun x hx y hy => by
                      rw [mem_singleton.mp hx, mem_singleton.mp hy]; exact rIn_refl G _ (mem_singleton_self u)⟩
                    have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self u)
                      ((G.mem_neighborFinset u v0).mp (mem_inter.mp hv0U).1).symm
                    have hDeq : insert u ({v0} : Finset V) = insert v0 ({u} : Finset V) :=
                      Finset.insert_comm u v0 ∅
                    rw [hDeq]; exact h1
                  refine ⟨{v0}, by simp, hconn, fun v hvC => ?_⟩
                  by_cases hvU : v ∈ U
                  · exact ⟨u, mem_insert_self u _, Or.inr ((G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1).symm⟩
                  · have hNw : G.neighborFinset v ⊆ C.erase v := fun y hy => by
                      rcases mem_insert.mp (hCn v hvC hy) with hyu | hyC
                      · exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr (hyu ▸ (G.mem_neighborFinset v y).mp hy).symm, hvC⟩) hvU
                      · exact hyC
                    have hdeg := hrest v (fun h => hzC (h ▸ hvC)); rw [← G.card_neighborFinset_eq_degree] at hdeg
                    have heq := Finset.eq_of_subset_of_card_le hNw (by rw [card_erase_of_mem hvC]; omega)
                    have hv0_in : v0 ∈ G.neighborFinset v := by
                      rw [heq]; exact mem_erase.mpr ⟨fun h => hvU (h ▸ hv0U), hv0C⟩
                    exact ⟨v0, mem_insert_of_mem (mem_singleton_self v0), Or.inr ((G.mem_neighborFinset v v0).mp hv0_in)⟩
                · obtain ⟨v0, hv0U⟩ := hUn; have hv0C : v0 ∈ C := (mem_inter.mp hv0U).2
                  let M := (C \ U).filter (fun w => ¬ G.Adj v0 w)
                  have hM_c : M.card ≤ 2 := by
                    have hsub : M ⊆ C \ insert v0 (G.neighborFinset v0 ∩ C) := fun w hw => by
                      have hwC := (mem_sdiff.mp (mem_filter.mp hw).1).1
                      have hwnU := (mem_sdiff.mp (mem_filter.mp hw).1).2
                      have hna := (mem_filter.mp hw).2
                      refine mem_sdiff.mpr ⟨hwC, fun hm => ?_⟩
                      rcases mem_insert.mp hm with hweq | hm'
                      · exact hwnU (hweq ▸ hv0U)
                      · exact hna ((G.mem_neighborFinset v0 w).mp (mem_inter.mp hm').1)
                    have h1 := card_le_card hsub
                    have hsub2 : insert v0 (G.neighborFinset v0 ∩ C) ⊆ C := insert_subset hv0C inter_subset_right
                    have hv0_n : v0 ∉ G.neighborFinset v0 ∩ C := fun h => G.irrefl ((G.mem_neighborFinset v0 v0).mp (mem_inter.mp h).1)
                    have hle2 := card_le_card hsub2; have hsd := Finset.card_sdiff_of_subset hsub2
                    rw [card_insert_of_notMem hv0_n] at hle2 hsd
                    have hNv0 : s - 1 ≤ (G.neighborFinset v0 ∩ C).card := by
                      have h3 : G.neighborFinset v0 ⊆ insert u (G.neighborFinset v0 ∩ C) := fun y hy => by
                        rcases mem_insert.mp (hCn v0 hv0C hy) with hyu | hyC
                        · rw [hyu]; exact mem_insert_self u _
                        · exact mem_insert_of_mem (mem_inter.mpr ⟨hy, (mem_erase.mp hyC).2⟩)
                      have h4 := card_le_card h3; have h5 := card_insert_le (a := u) (s := G.neighborFinset v0 ∩ C)
                      have hdeg := hrest v0 (fun h => hzC (h ▸ hv0C)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
                    omega
                  have hpick_ex : ∀ w ∈ M, ∃ y ∈ G.neighborFinset v0 ∩ C, G.Adj w y := by
                    intro w hw
                    have hwC := (mem_sdiff.mp (mem_filter.mp hw).1).1
                    have hwnU := (mem_sdiff.mp (mem_filter.mp hw).1).2
                    have hNw_sub : G.neighborFinset w ⊆ C := fun y hy => by
                      rcases mem_insert.mp (hCn w hwC hy) with hyu | hyC
                      · exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr (hyu ▸ (G.mem_neighborFinset w y).mp hy).symm, hwC⟩) hwnU
                      · exact (mem_erase.mp hyC).2
                    have hNw_c : s ≤ (G.neighborFinset w ∩ C).card := by
                      rw [inter_eq_left.mpr hNw_sub, G.card_neighborFinset_eq_degree]; exact hrest w (fun h => hzC (h ▸ hwC))
                    have hNv0 : s - 1 ≤ (G.neighborFinset v0 ∩ C).card := by
                      have h3 : G.neighborFinset v0 ⊆ insert u (G.neighborFinset v0 ∩ C) := fun y hy => by
                        rcases mem_insert.mp (hCn v0 hv0C hy) with hyu | hyC
                        · rw [hyu]; exact mem_insert_self u _
                        · exact mem_insert_of_mem (mem_inter.mpr ⟨hy, (mem_erase.mp hyC).2⟩)
                      have h4 := card_le_card h3; have h5 := card_insert_le (a := u) (s := G.neighborFinset v0 ∩ C)
                      have hdeg := hrest v0 (fun h => hzC (h ▸ hv0C)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
                    have hinter : 0 < ((G.neighborFinset w ∩ C) ∩ (G.neighborFinset v0 ∩ C)).card := by
                      have hu : (G.neighborFinset w ∩ C) ∪ (G.neighborFinset v0 ∩ C) ⊆ C := union_subset inter_subset_right inter_subset_right
                      have h1 := card_le_card hu; have h2 := card_union_add_card_inter (G.neighborFinset w ∩ C) (G.neighborFinset v0 ∩ C); omega
                    obtain ⟨y, hy⟩ := card_pos.mp hinter
                    exact ⟨y, (mem_inter.mp hy).2, (G.mem_neighborFinset w y).mp (mem_inter.mp (mem_inter.mp hy).1).1⟩
                  let pick : V → V := fun w => if h : w ∈ M then (hpick_ex w h).choose else v0
                  let E : Finset V := insert v0 (M.image pick)
                  have hEc : E.card ≤ 3 := by
                    have h1 := card_insert_le (a := v0) (s := M.image pick)
                    have h2 := card_image_le (s := M) (f := pick); dsimp only [E]; omega
                  have huv0 : IsConnectedSet G ({u, v0} : Finset V) := by
                    have h0 : IsConnectedSet G ({u} : Finset V) := ⟨⟨u, mem_singleton_self u⟩, fun x hx y hy => by
                      rw [mem_singleton.mp hx, mem_singleton.mp hy]; exact rIn_refl G _ (mem_singleton_self u)⟩
                    have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self u)
                      ((G.mem_neighborFinset u v0).mp (mem_inter.mp hv0U).1).symm
                    have hDeq : ({u, v0} : Finset V) = insert v0 ({u} : Finset V) :=
                      Finset.insert_comm u v0 ∅
                    rw [hDeq]; exact h1
                  have hconn : IsConnectedSet G (insert u E) := by
                    have hun := isConnectedSet_union_of_each_adj G huv0 (E := M.image pick) fun e he => by
                      obtain ⟨w, hw, rfl⟩ := mem_image.mp he
                      have hy : pick w ∈ G.neighborFinset v0 ∩ C := by dsimp only [pick]; rw [dif_pos hw]; exact (hpick_ex w hw).choose_spec.1
                      exact ⟨v0, by simp, Or.inr ((G.mem_neighborFinset v0 _).mp (mem_inter.mp hy).1).symm⟩
                    have hDeq : insert u E = ({u, v0} ∪ M.image pick) := by
                      ext x
                      simp only [E, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, or_assoc]
                    rw [hDeq]; exact hun
                  refine ⟨E, by omega, hconn, fun v hvC => ?_⟩
                  by_cases hvU : v ∈ U
                  · exact ⟨u, mem_insert_self u E, Or.inr ((G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1).symm⟩
                  · by_cases ha : G.Adj v0 v
                    · exact ⟨v0, mem_insert_of_mem (mem_insert_self v0 _), Or.inr ha.symm⟩
                    · have hvM : v ∈ M := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvC, hvU⟩, ha⟩
                      have hadj : G.Adj v (pick v) := by dsimp only [pick]; rw [dif_pos hvM]; exact (hpick_ex v hvM).choose_spec.2
                      exact ⟨pick v, mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem pick hvM)), Or.inr hadj⟩
              obtain ⟨E0, hE0c, hE0conn, hE0dom⟩ := hside_le C0 (C0.card - s) hz0 hu0 (by omega) (by omega) hC0_nbr hU0_ne
              obtain ⟨E1, hE1c, hE1conn, hE1dom⟩ := hside_le C1 (C1.card - s) hz1 hu1 (by omega) (by omega) hC1_nbr hU1_ne
              let D : Finset V := insert u E0 ∪ insert u E1
              have hD_card : D.card ≤ Δ := by
                have h1 : D = insert u (E0 ∪ E1) := by
                  dsimp only [D]
                  rw [Finset.insert_union, Finset.union_insert]
                  exact Finset.insert_eq_self.mpr (mem_insert_self u _)
                rw [h1]
                have h2 := card_insert_le (a := u) (s := E0 ∪ E1)
                have h3 := card_union_le E0 E1
                have h4 : 2 * E0.card + 2 * E1.card ≤ 3 * (C0.card - s) + 3 * (C1.card - s) := by omega
                have h5 : (C0.card - s) + (C1.card - s) = Δ - 2 := by omega
                omega
              have hD_conn : IsConnectedSet G D := by
                refine ⟨⟨u, mem_union_left _ (mem_insert_self u E0)⟩, ?_⟩
                have hreach : ∀ x ∈ D, ReachIn G D x u := fun x hx => by
                  rcases mem_union.mp hx with h0 | h1
                  · obtain ⟨p, hp⟩ := hE0conn.2 x h0 u (mem_insert_self u E0)
                    exact ⟨p, fun w hw => mem_union_left _ (hp w hw)⟩
                  · obtain ⟨p, hp⟩ := hE1conn.2 x h1 u (mem_insert_self u E1)
                    exact ⟨p, fun w hw => mem_union_right _ (hp w hw)⟩
                intro x hx y hy; exact rIn_trans G D (hreach x hx) (rIn_symm G D (hreach y hy))
              have hD_dom : IsDomSet G D := by
                intro v
                by_cases hvz : v = z
                · exact ⟨u, mem_union_left _ (mem_insert_self u E0), by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z u).mpr hadj_zu)⟩
                · by_cases hvu : v = u
                  · exact ⟨u, mem_union_left _ (mem_insert_self u E0), by rw [hvu]; exact mem_insert_self u _⟩
                  · rcases hpart v hvz hvu with hv0 | hv1
                    · obtain ⟨d, hd, h⟩ := hE0dom v hv0
                      rcases h with hveq | hadj
                      · exact ⟨v, mem_union_left _ (hveq ▸ hd), mem_insert_self v _⟩
                      · exact ⟨d, mem_union_left _ hd, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hadj)⟩
                    · obtain ⟨d, hd, h⟩ := hE1dom v hv1
                      rcases h with hveq | hadj
                      · exact ⟨v, mem_union_right _ (hveq ▸ hd), mem_insert_self v _⟩
                      · exact ⟨d, mem_union_right _ hd, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hadj)⟩
              have hls := ls_ge_of_cds G D hD_conn hD_dom
              have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
                exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
              linarith

end WOWII190
