import WOWII190.R38_S4_K1_Core
import WOWII190.R38_S4_K1_Struct
import WOWII190.R38_S4_FiberDelta
import WOWII190.DelZ_S4_11to16_NonTough
import WOWII190.OreTraceable
import WOWII190.DelZ_OneTough_K1

/-!
# `R38_S4_K1_NotUZ5.lean` — the `(3, 7)` cell of the `k = 1`, `u ≁ z` branch is traceable

Cell `(|C₀|, |C₁|) = (3, 7)` (`n = 12`, and its mirror `(7, 3)`) of the socket
`hE1_notuz_rest`, in the common-neighbour-free branch (`hnocn`).

Setting (`delZ_s4_k1_setup`, `delZ_s4_k1_struct`): `X = C₀` is the `3`-fibre, a `K₃` all of
whose vertices are adjacent to both `u` and `z`; `Y = C₁` is the `7`-fibre; `N(z) = X`, so
no vertex of `Y` is adjacent to `z`; every `v ∈ Y` has internal degree `≥ 3`, and every
`v ∈ Y` **not** adjacent to `u` has internal degree `≥ 4`.

The `7`-vertex graph `H = G[Y]` therefore has `δ(H) ≥ 3` and `|Y| = 7 < 8`, so `H` is
connected and satisfies the Ore threshold `|Y| − 1 = 6 ≤ 3 + 3`: Ore's path theorem gives a
Hamiltonian path `P` of `Y`.  If an endpoint of `P` lies in `N(u) ∩ Y`, prepending
`u, x₃, x₂, x₁, z` (with `X = {x₁, x₂, x₃}` a clique) closes the path to a Hamiltonian path
of `G`.  Otherwise both endpoints of `P` are non-neighbours of `u` and `z`, hence have
internal degree `≥ 4`, so their degree sum is `≥ 8 ≥ |Y|` and the Ore pigeonhole argument
turns `P` into a Hamiltonian cycle of `Y`; rotating that cycle at a vertex of `N(u) ∩ Y`
gives again a Hamiltonian path of `Y` starting in `N(u) ∩ Y`, and the same splice closes.

Main results:

* `delZ_s4_k1_traceable_37` — socket `hE1_notuz_rest` on `(|C₀|, |C₁|) = (3, 7)` (`n = 12`);
* `delZ_s4_k1_traceable_73` — the same with the two fibres swapped.

0 sorry, no custom axioms, no `native_decide`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Ore's path theorem, `PathVec` form -/

/-- **Ore's path theorem**, producing the Hamiltonian `PathVec` directly. -/
theorem exists_pathVec_of_ore {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hG : H.Connected)
    (hOre : ∀ u v : W, u ≠ v → ¬ H.Adj u v → Fintype.card W - 1 ≤ H.degree u + H.degree v) :
    ∃ P : PathVec H (Fintype.card W - 1), True := by
  obtain ⟨k, P, hmax⟩ := exists_max_pathVec H
  by_cases hfull : k + 1 = Fintype.card W
  · exact ⟨hfull ▸ P, trivial⟩
  · exfalso
    have hlt_card : k + 1 < Fintype.card W := by
      have hle := Fintype.card_le_of_injective P.f P.inj
      simp only [Fintype.card_fin] at hle; omega
    obtain ⟨mFin, w, hw, hmadj⟩ := exists_edge_from_path_outside H hG P hfull
    have hm1 : 1 ≤ mFin.1 := by
      by_contra h0
      have hm0 : mFin = 0 := Fin.ext (by change mFin.1 = 0; omega)
      rw [hm0] at hmadj
      exact max_path_not_adj_outside_start P hmax hw hmadj
    have hmk : mFin.1 < k := by
      by_contra hge
      have hmk_eq : mFin = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
      rw [hmk_eq] at hmadj
      have hrev_hw : w ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hw ⟨t.rev, ht⟩
      have hrev_adj : H.Adj (P.reverse.f 0) w := by rw [PathVec.reverse_zero]; exact hmadj
      exact max_path_not_adj_outside_start P.reverse hmax hrev_hw hrev_adj
    have hne0k : P.f 0 ≠ P.f (Fin.last k) := fun h => by
      have := congrArg Fin.val (P.inj h); simp [Fin.last] at this; omega
    have hnot_ends : ¬ H.Adj (P.f 0) (P.f (Fin.last k)) :=
      max_path_not_adj_ends P hmax hw hm1 hmk hmadj
    have h0_in : ∀ u, H.Adj (P.f 0) u → u ∈ Set.range P.f := fun u hu => by
      by_contra hnot; exact max_path_not_adj_outside_start P hmax hnot hu
    have hk_in : ∀ u, H.Adj (P.f (Fin.last k)) u → u ∈ Set.range P.f := fun u hu => by
      by_contra hnot
      have hrev_not : u ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hnot ⟨t.rev, ht⟩
      have hrev_adj : H.Adj (P.reverse.f 0) u := by rw [PathVec.reverse_zero]; exact hu
      exact max_path_not_adj_outside_start P.reverse hmax hrev_not hrev_adj
    have hdeg_sum : k + 1 ≤ H.degree (P.f 0) + H.degree (P.f (Fin.last k)) := by
      have := hOre (P.f 0) (P.f (Fin.last k)) hne0k hnot_ends; omega
    obtain ⟨i, h0i, hik⟩ := ore_pigeonhole_on_path H P h0_in hk_in hdeg_sum
    exact max_path_no_ore_swap P hmax hw mFin.2 hmadj i ⟨h0i, hik⟩

/-! ### From an Ore swap to a Hamiltonian cycle -/

/-- **Ore swap → Hamiltonian cycle.**  If `P` is a `k`-edge path (`k ≥ 2`) and `i : Fin k`
satisfies `P.f 0 ~ P.f (i+1)` and `P.f i ~ P.f (last k)`, then `P.f` closes up into an
indexed cycle of length `k + 1`. -/
lemma cycleVec_of_swap {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) {k : ℕ} (hk : 2 ≤ k) (P : PathVec G k) (i : Fin k)
    (h0i : G.Adj (P.f 0) (P.f i.succ))
    (hik : G.Adj (P.f i.castSucc) (P.f (Fin.last k))) :
    ∃ Q : CycleVec G (k + 1), ∀ t, Q.f t ∈ Set.range P.f := by
  classical
  have hi := i.2
  let τ : Fin (k + 1) → Fin (k + 1) := fun t =>
    if h1 : t.1 = 0 then ⟨0, by omega⟩
    else if h2 : t.1 ≤ k - i.1 then ⟨i.1 + t.1, by omega⟩
    else ⟨k + 1 - t.1, by omega⟩
  have hτval : ∀ x : Fin (k + 1), (τ x).1 =
      if x.1 = 0 then 0 else if x.1 ≤ k - i.1 then i.1 + x.1 else k + 1 - x.1 := by
    intro x
    simp only [τ]
    by_cases h1 : x.1 = 0 <;> by_cases h2 : x.1 ≤ k - i.1 <;> simp [h1, h2]
  have hτinj : Function.Injective τ := by
    intro a b hab
    have ha := a.2
    have hb := b.2
    have hv : (τ a).1 = (τ b).1 := congrArg Fin.val hab
    rw [hτval a, hτval b] at hv
    split_ifs at hv <;> omega
  refine ⟨⟨by omega, fun t => P.f (τ t), ?_, ?_⟩, fun t => ⟨τ t, rfl⟩⟩
  · intro a b hab
    exact hτinj (P.inj hab)
  · intro t
    have ht := t.2
    set s : Fin (k + 1) := ⟨(t.1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ with hs
    have hsval : s.1 = if t.1 = k then 0 else t.1 + 1 := by
      rw [hs]; simp only
      split_ifs with h
      · rw [h]; exact Nat.mod_self (k + 1)
      · exact Nat.mod_eq_of_lt (by omega)
    by_cases htk : t.1 = k
    · -- `t` is the last position: it wraps to `0`; `τ s = 0`
      have hs1 : s.1 = 0 := hsval.trans (if_pos htk)
      have hτs : τ s = ⟨0, by omega⟩ := by
        apply Fin.ext
        show (τ s).1 = 0
        rw [hτval s]; simp [hs1]
      by_cases hik0 : i.1 = 0
      · -- `i = 0`: the closing edge is `P.f k ~ P.f 0`, i.e. `hik`
        have hτt : τ t = ⟨k, by omega⟩ := by
          apply Fin.ext
          show (τ t).1 = k
          rw [hτval t, htk, hik0]
          rw [if_neg (by omega : ¬ (k = 0)), if_pos (by omega : k ≤ k - 0)]
          omega
        rw [hτs, hτt]
        have hlast : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp [Fin.last])
        rw [hlast]
        have hi0 : i = ⟨0, by omega⟩ := Fin.ext hik0
        have h2 : i.castSucc = (0 : Fin (k + 1)) := by rw [hi0]; rfl
        have h := hik
        rw [h2] at h
        exact h.symm
      · -- `i ≥ 1`: `τ t = 1`
        have hτt : τ t = ⟨1, by omega⟩ := by
          apply Fin.ext
          show (τ t).1 = 1
          rw [hτval t, htk]
          rw [if_neg (by omega : ¬ (k = 0)), if_neg (by omega : ¬ (k ≤ k - i.1))]
          omega
        rw [hτs, hτt]
        have h5 : (⟨1, by omega⟩ : Fin (k + 1)) = (⟨0, by omega⟩ : Fin k).succ := by
          apply Fin.ext; simp
        rw [h5]
        exact (P.adj (⟨0, by omega⟩ : Fin k)).symm
    · -- `t` is not the last position: `s = t + 1`
      have hs' : s.1 = t.1 + 1 := hsval.trans (if_neg htk)
      by_cases ht0 : t.1 = 0
      · -- `t = 0`: `τ 0 = 0`, `τ 1 = i + 1`, the edge `h0i`
        have hτt : τ t = ⟨0, by omega⟩ := by
          apply Fin.ext
          show (τ t).1 = 0
          rw [hτval t, ht0, if_pos rfl]
        have hτs : τ s = ⟨i.1 + 1, by omega⟩ := by
          apply Fin.ext
          show (τ s).1 = i.1 + 1
          rw [hτval s, hs']
          rw [if_neg (by omega : ¬ (t.1 + 1 = 0)), if_pos (by omega : t.1 + 1 ≤ k - i.1)]
          omega
        rw [hτt, hτs]
        have h1 : (⟨i.1 + 1, by omega⟩ : Fin (k + 1)) = i.succ := rfl
        rw [h1]
        exact h0i
      · by_cases hle : t.1 ≤ k - i.1
        · by_cases hle2 : t.1 + 1 ≤ k - i.1
          · -- both in the increasing block: consecutive indices
            have hτt : τ t = ⟨i.1 + t.1, by omega⟩ := by
              apply Fin.ext
              show (τ t).1 = i.1 + t.1
              rw [hτval t, if_neg ht0, if_pos hle]
            have hτs : τ s = ⟨i.1 + t.1 + 1, by omega⟩ := by
              apply Fin.ext
              show (τ s).1 = i.1 + t.1 + 1
              rw [hτval s, hs']
              rw [if_neg (by omega : ¬ (t.1 + 1 = 0)), if_pos hle2]
              omega
            rw [hτt, hτs]
            have h1 : (⟨i.1 + t.1, by omega⟩ : Fin (k + 1))
                = (⟨i.1 + t.1, by omega⟩ : Fin k).castSucc := rfl
            have h2 : (⟨i.1 + t.1 + 1, by omega⟩ : Fin (k + 1))
                = (⟨i.1 + t.1, by omega⟩ : Fin k).succ := by
              apply Fin.ext; simp
            rw [h1, h2]
            exact P.adj ⟨i.1 + t.1, by omega⟩
          · -- boundary: `τ t = k`, `τ (t+1) = i`, the edge `hik`
            have hτt : τ t = ⟨k, by omega⟩ := by
              apply Fin.ext
              show (τ t).1 = k
              rw [hτval t, if_neg ht0, if_pos hle]
              omega
            have hτs : τ s = ⟨i.1, by omega⟩ := by
              apply Fin.ext
              show (τ s).1 = i.1
              rw [hτval s, hs']
              rw [if_neg (by omega : ¬ (t.1 + 1 = 0)), if_neg hle2]
              omega
            rw [hτt, hτs]
            have h1 : (⟨i.1, by omega⟩ : Fin (k + 1)) = i.castSucc := rfl
            have h2 : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp [Fin.last])
            rw [h1, h2]
            exact hik.symm
        · -- both in the decreasing block
          have hτt : τ t = ⟨k + 1 - t.1, by omega⟩ := by
            apply Fin.ext
            show (τ t).1 = k + 1 - t.1
            rw [hτval t, if_neg ht0, if_neg hle]
          have hτs : τ s = ⟨k + 1 - (t.1 + 1), by omega⟩ := by
            apply Fin.ext
            show (τ s).1 = k + 1 - (t.1 + 1)
            rw [hτval s, hs']
            rw [if_neg (by omega : ¬ (t.1 + 1 = 0)),
              if_neg (by omega : ¬ (t.1 + 1 ≤ k - i.1))]
          rw [hτt, hτs]
          have h1 : (⟨k + 1 - (t.1 + 1), by omega⟩ : Fin (k + 1))
              = (⟨k + 1 - (t.1 + 1), by omega⟩ : Fin k).castSucc := rfl
          have h2 : (⟨k + 1 - t.1, by omega⟩ : Fin (k + 1))
              = (⟨k + 1 - (t.1 + 1), by omega⟩ : Fin k).succ := by
            apply Fin.ext; simp; omega
          rw [h1, h2]
          exact (P.adj ⟨k + 1 - (t.1 + 1), by omega⟩).symm

/-! ### Rotating a cycle into a path from a chosen vertex -/

/-- From an indexed Hamiltonian `7`-cycle in `G` contained in `Y`, a Hamiltonian
`PathVec` of `G` on `Y` starting at any chosen position `r`. -/
lemma pathVec_of_cycleVec7 {G : SimpleGraph V} [DecidableRel G.Adj]
    (Q : CycleVec G 7) (r : Fin 7) (Y : Finset V) (hQY : ∀ t, Q.f t ∈ Y) :
    ∃ P : PathVec G 6, P.f 0 = Q.f r ∧ ∀ i, P.f i ∈ Y := by
  classical
  let g : Fin 7 → V :=
    fun i => Q.f ⟨(r.1 + i.1) % 7, Nat.mod_lt _ (by omega)⟩
  have hmod : ∀ a b : ℕ, a < 7 → b < 7 → (r.1 + a) % 7 = (r.1 + b) % 7 → a = b := by
    intro a b ha hb h
    have hr := r.2
    omega
  have hginj : Function.Injective g := by
    intro i j hij
    have hi : i.1 < 7 := by omega
    have hj : j.1 < 7 := by omega
    dsimp only [g] at hij
    have hfin := congrArg Fin.val (Q.inj hij)
    dsimp only at hfin
    exact Fin.ext (hmod i.1 j.1 hi hj hfin)
  have hgadj : ∀ i : Fin 6, G.Adj (g i.castSucc) (g i.succ) := by
    intro i
    have hidx : (r.1 + (i.succ : Fin 7).1) % 7 = ((r.1 + (i.castSucc : Fin 7).1) % 7 + 1) % 7 := by
      have h1 : (i.succ : Fin 7).1 = i.1 + 1 := rfl
      have h2 : (i.castSucc : Fin 7).1 = i.1 := rfl
      rw [h1, h2, ← Nat.add_assoc, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 7)]
    have hadj := Q.adj (⟨(r.1 + (i.castSucc : Fin 7).1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7)
    have hfix : (⟨(((r.1 + (i.castSucc : Fin 7).1) % 7) + 1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7)
        = ⟨(r.1 + (i.succ : Fin 7).1) % 7, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      exact hidx.symm
    have hsub := congrArg Q.f hfix
    rw [hsub] at hadj
    exact hadj
  have hfin0 : (⟨(r.1 + (0 : Fin 7).1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = r := by
    apply Fin.ext
    show (r.1 + (0 : Fin 7).1) % 7 = r.1
    have hzero : (0 : Fin 7).1 = 0 := rfl
    rw [hzero, Nat.add_zero, Nat.mod_eq_of_lt r.2]
  refine ⟨⟨g, hginj, hgadj⟩, ?_, fun i => hQY _⟩
  show g 0 = Q.f r
  dsimp only [g]
  exact congrArg Q.f hfin0

/-! ### Prepending a vertex to a `PathVec` -/

lemma consHead_mem {G : SimpleGraph V} {k : ℕ} (P : PathVec G k) (x : V)
    (hx : ∀ i, P.f i ≠ x) (hadj : G.Adj x (P.f 0)) (S : Finset V)
    (hPS : ∀ i, P.f i ∈ S) : ∀ i, (P.consHead x hx hadj).f i ∈ insert x S := by
  intro i
  by_cases hi : i.1 = 0
  · have h' : (P.consHead x hx hadj).f i = x := by
      dsimp only [PathVec.consHead]
      simp [hi]
    rw [h']
    exact Finset.mem_insert_self x S
  · have h' : (P.consHead x hx hadj).f i = P.f ⟨i.1 - 1, by omega⟩ := by
      dsimp only [PathVec.consHead]
      simp [hi]
    rw [h']
    exact Finset.mem_insert_of_mem (hPS _)

lemma consHead_f_zero {G : SimpleGraph V} {k : ℕ} (P : PathVec G k) (x : V)
    (hx : ∀ i, P.f i ≠ x) (hadj : G.Adj x (P.f 0)) :
    (P.consHead x hx hadj).f 0 = x := by
  dsimp only [PathVec.consHead]
  simp

/-! ### The `(3, 7)` cell -/

/-- **`(3, 7)` cell traceable.**  `X` is the `3`-fibre (a `K₃` all of whose vertices are
adjacent to `u` and `z`), `Y` the `7`-fibre (`δ ≥ 3`, and non-neighbours of `u` have
internal degree `≥ 4`). -/
theorem delZ_s4_k1_traceable_3_7_aux (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz_ne : u ≠ z) (hnotuz : ¬ G.Adj u z)
    (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v) (hdz : G.degree z < 4)
    (X Y : Finset V)
    (hzX : z ∉ X) (hzY : z ∉ Y) (huX : u ∉ X) (huY : u ∉ Y)
    (hdisj : Disjoint X Y)
    (hpart : ∀ v : V, v ≠ z → v ≠ u → v ∈ X ∨ v ∈ Y)
    (hnoXY : ∀ a' ∈ X, ∀ b' ∈ Y, ¬ G.Adj a' b')
    (hcard : X.card + Y.card + 2 = Fintype.card V)
    (hX3 : X.card = 3) (hY7 : Y.card = 7)
    (hXmin : ∀ v ∈ X, 2 ≤ (G.neighborFinset v ∩ X).card)
    (hYmin : ∀ v ∈ Y, 2 ≤ (G.neighborFinset v ∩ Y).card) :
    IsTraceable G := by
  classical
  have hXclique : ∀ v ∈ X, ∀ w ∈ X, w ≠ v → G.Adj v w := by
    intro v hv w hw hwv
    have hsub : G.neighborFinset v ∩ X ⊆ X.erase v := by
      intro t ht
      have htX : t ∈ X := (Finset.mem_inter.mp ht).2
      have hadj : G.Adj v t := (G.mem_neighborFinset v t).mp (Finset.mem_inter.mp ht).1
      exact Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl v (h ▸ hadj), htX⟩
    have hcard2 : (X.erase v).card = 2 := by
      rw [Finset.card_erase_of_mem hv, hX3]
    have hle := Finset.card_le_card hsub
    rw [hcard2] at hle
    have h2 := hXmin v hv
    have heq : G.neighborFinset v ∩ X = X.erase v :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hw' : w ∈ X.erase v := Finset.mem_erase.mpr ⟨hwv, hw⟩
    have hw'' : w ∈ G.neighborFinset v ∩ X := heq ▸ hw'
    exact (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw'').1
  obtain ⟨hNz_sub, hNz_le3, hsp0, hsp1, hXint3, hYint3, hXint4, hYint4, hX34, hY34,
    hnoZX, hnoZY⟩ :=
    delZ_s4_k1_struct G z u huz_ne X Y hzX hzY huX huY hdisj hpart hnoXY hrest hdz hXmin hYmin
  have hXu : ∀ v ∈ X, G.Adj v u ∧ G.Adj v z := hX34 hX3
  have hZY : ∀ v ∈ Y, ¬ G.Adj v z := hnoZX hX3
  have hYint : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card :=
    fun v hv => hYint3 v hv (hZY v hv)
  have hYint4' : ∀ v ∈ Y, ¬ G.Adj v u → 4 ≤ (G.neighborFinset v ∩ Y).card :=
    fun v hv h => hYint4 v hv h (hZY v hv)
  -- an anchor: some vertex of `Y` adjacent to `u`
  have hpart' : ∀ v : V, v ≠ z → v ≠ u → v ∈ Y ∨ v ∈ X := by
    intro v h1 h2
    rcases hpart v h1 h2 with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hno' : ∀ a' ∈ Y, ∀ b' ∈ X, ¬ G.Adj a' b' := by
    intro a' ha' b' hb' hadj
    exact hnoXY b' hb' a' ha' hadj.symm
  obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
  obtain ⟨a0, ha0Y, -, hqadj⟩ :=
    delZ_s4_k1_comp_anchor G hConn u z Y X hzY huY hpart' hno' v0 hv0
  have ha0u : G.Adj a0 u := by
    rcases hqadj with h | h
    · exact h
    · exact absurd h (hZY a0 ha0Y)
  -- the induced graph on `Y`
  let H := G.induce (Y : Set V)
  have hHcardY : Fintype.card (Y : Set V) = Y.card := Fintype.card_coe Y
  have hHcard : Fintype.card (Y : Set V) = 7 := by rw [hHcardY, hY7]
  have hHdeg : ∀ x : (Y : Set V), H.degree x = (G.neighborFinset x.1 ∩ Y).card := by
    intro x
    rw [← H.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      exact Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset x.1 w.1).mpr ((H.mem_neighborFinset x w).mp hw), w.2⟩
    · intro w1 _ w2 _ h; exact Subtype.ext h
    · intro y hy
      exact ⟨⟨y, (Finset.mem_inter.mp hy).2⟩,
        (H.mem_neighborFinset x ⟨y, (Finset.mem_inter.mp hy).2⟩).mpr
          ((G.mem_neighborFinset x.1 y).mp (Finset.mem_inter.mp hy).1), rfl⟩
  have hHore : ∀ a b : (Y : Set V), a ≠ b → ¬ H.Adj a b →
      Fintype.card (Y : Set V) - 1 ≤ H.degree a + H.degree b := by
    intro a b _ _
    rw [hHcard, hHdeg a, hHdeg b]
    have h1 := hYint a.1 a.2
    have h2 := hYint b.1 b.2
    omega
  haveI : Nonempty (Y : Set V) := ⟨⟨a0, ha0Y⟩⟩
  have hHconn : H.Connected := by
    refine SimpleGraph.Connected.mk (fun a b => ?_)
    by_contra hna
    have hab : a ≠ b := fun h => hna (h ▸ SimpleGraph.Reachable.refl a)
    have hnadj : ¬ H.Adj a b := fun h => hna (SimpleGraph.Adj.reachable h)
    let R : Finset (Y : Set V) := Finset.univ.filter (fun x => H.Reachable a x)
    have hclosed : ∀ x ∈ R, ∀ w : (Y : Set V), H.Adj x w → w ∈ R := by
      intro x hx w hxw
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.trans (SimpleGraph.Adj.reachable hxw)
    have haR : a ∈ R := by simp [R]
    have hbR : b ∉ R := by
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hna
    have hRlow : 1 + H.degree a ≤ R.card := by
      have hsub : insert a (H.neighborFinset a) ⊆ R := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact haR
        · exact hclosed a haR x ((H.mem_neighborFinset a x).mp hx')
      have hnmem : a ∉ H.neighborFinset a := by
        rw [H.mem_neighborFinset]
        exact H.loopless.irrefl a
      have hc : (insert a (H.neighborFinset a)).card = 1 + (H.neighborFinset a).card := by
        rw [Finset.card_insert_of_notMem hnmem, add_comm]
      have := Finset.card_le_card hsub
      rw [hc, H.card_neighborFinset_eq_degree] at this
      omega
    have hRup : R.card + (1 + H.degree b) ≤ 7 := by
      let Rc : Finset (Y : Set V) := Finset.univ.filter (fun x => x ∉ R)
      have hsubc : insert b (H.neighborFinset b) ⊆ Rc := by
        intro x hx
        simp only [Rc, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hxR
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hbR hxR
        · have hadj : H.Adj b x := (H.mem_neighborFinset b x).mp hx'
          exact hbR (hclosed x hxR b hadj.symm)
      have hnmem : b ∉ H.neighborFinset b := by
        rw [H.mem_neighborFinset]
        exact H.loopless.irrefl b
      have hc : (insert b (H.neighborFinset b)).card = 1 + (H.neighborFinset b).card := by
        rw [Finset.card_insert_of_notMem hnmem, add_comm]
      have hle := Finset.card_le_card hsubc
      rw [hc, H.card_neighborFinset_eq_degree] at hle
      have htot : R.card + Rc.card = Fintype.card (Y : Set V) := by
        have h := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Y : Set V))) (p := fun x => x ∈ R)
        rw [Finset.card_univ] at h
        have h1 : (Finset.univ.filter (fun x : (Y : Set V) => x ∈ R)) = R := by
          ext x; simp
        have h2 : (Finset.univ.filter (fun x : (Y : Set V) => x ∉ R)) = Rc := rfl
        rw [h1, h2] at h
        exact h
      rw [hHcard] at htot
      omega
    have hd := hHore a b hab hnadj
    rw [hHcard] at hd
    omega
  obtain ⟨P_H, _⟩ := exists_pathVec_of_ore H hHconn hHore
  rw [hHcard] at P_H
  let P : PathVec G 6 :=
    { f := fun i => (P_H.f i).1
      inj := fun i j h => P_H.inj (Subtype.ext h)
      adj := fun i => P_H.adj i }
  have hPY : ∀ i, P.f i ∈ Y := fun i => (P_H.f i).2
  have hrangeY : ∀ v, v ∈ Y → ∃ i : Fin 7, P.f i = v := by
    have himg : (Finset.univ.image (fun i : Fin 7 => P.f i)) = Y := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro v hv
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
        exact hPY i
      · rw [Finset.card_image_of_injective _ (fun i j h => P.inj h), Finset.card_univ,
          Fintype.card_fin, hY7]
    intro v hv
    rw [← himg] at hv
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hv
    exact ⟨i, hi⟩
  -- splicing: a Hamiltonian path of `Y` starting at a neighbour of `u`
  have hsplice : ∀ (Q : PathVec G 6), (∀ i, Q.f i ∈ Y) → G.Adj u (Q.f 0) → IsTraceable G := by
    intro Q hQY huQ
    have hu_notin : ∀ i, Q.f i ≠ u := fun i h => huY (h ▸ hQY i)
    let P1 := Q.consHead u hu_notin huQ
    have hP1mem : ∀ i, P1.f i ∈ insert u Y := consHead_mem Q u hu_notin huQ Y hQY
    have hP1_0 : P1.f 0 = u := consHead_f_zero Q u hu_notin huQ
    obtain ⟨x1, x2, x3, h12, h13, h23, hXeq⟩ := Finset.card_eq_three.mp hX3
    have hx1X : x1 ∈ X := by rw [hXeq]; simp
    have hx2X : x2 ∈ X := by rw [hXeq]; simp
    have hx3X : x3 ∈ X := by rw [hXeq]; simp
    have hmem_ne : ∀ v ∈ insert u Y, ∀ w ∈ X, v ≠ w := by
      intro v hv w hw h
      rcases Finset.mem_insert.mp hv with h1 | h1
      · have hwu : w = u := by rw [← h, h1]
        exact huX (hwu ▸ hw)
      · exact Finset.disjoint_left.mp hdisj hw (h ▸ h1)
    have hx3_not : ∀ i, P1.f i ≠ x3 := fun i => hmem_ne _ (hP1mem i) x3 hx3X
    have hadj_x3 : G.Adj x3 (P1.f 0) := by rw [hP1_0]; exact (hXu x3 hx3X).1
    let P2 := P1.consHead x3 hx3_not hadj_x3
    have hP2mem : ∀ i, P2.f i ∈ insert x3 (insert u Y) :=
      consHead_mem P1 x3 hx3_not hadj_x3 (insert u Y) hP1mem
    have hP2_0 : P2.f 0 = x3 := consHead_f_zero P1 x3 hx3_not hadj_x3
    have hx2_not : ∀ i, P2.f i ≠ x2 := by
      intro i h
      rcases Finset.mem_insert.mp (hP2mem i) with h1 | h1
      · exact h23 (h.symm.trans h1)
      · exact hmem_ne _ h1 x2 hx2X h
    have hadj_x2 : G.Adj x2 (P2.f 0) := by
      rw [hP2_0]
      exact hXclique x2 hx2X x3 hx3X (Ne.symm h23)
    let P3 := P2.consHead x2 hx2_not hadj_x2
    have hP3mem : ∀ i, P3.f i ∈ insert x2 (insert x3 (insert u Y)) :=
      consHead_mem P2 x2 hx2_not hadj_x2 (insert x3 (insert u Y)) hP2mem
    have hP3_0 : P3.f 0 = x2 := consHead_f_zero P2 x2 hx2_not hadj_x2
    have hx1_not : ∀ i, P3.f i ≠ x1 := by
      intro i h
      rcases Finset.mem_insert.mp (hP3mem i) with h1 | h1
      · exact h12 (h.symm.trans h1)
      · rcases Finset.mem_insert.mp h1 with h2 | h2
        · exact h13 (h.symm.trans h2)
        · exact hmem_ne _ h2 x1 hx1X h
    have hadj_x1 : G.Adj x1 (P3.f 0) := by
      rw [hP3_0]
      exact hXclique x1 hx1X x2 hx2X (Ne.symm h12)
    let P4 := P3.consHead x1 hx1_not hadj_x1
    have hP4mem : ∀ i, P4.f i ∈ insert x1 (insert x2 (insert x3 (insert u Y))) :=
      consHead_mem P3 x1 hx1_not hadj_x1 (insert x2 (insert x3 (insert u Y))) hP3mem
    have hP4_0 : P4.f 0 = x1 := consHead_f_zero P3 x1 hx1_not hadj_x1
    have hz_notin : ∀ i, P4.f i ≠ z := by
      intro i h
      rcases Finset.mem_insert.mp (hP4mem i) with h1 | h1
      · exact hzX (by rw [← h, h1]; exact hx1X)
      · rcases Finset.mem_insert.mp h1 with h2 | h2
        · exact hzX (by rw [← h, h2]; exact hx2X)
        · rcases Finset.mem_insert.mp h2 with h3 | h3
          · exact hzX (by rw [← h, h3]; exact hx3X)
          · rcases Finset.mem_insert.mp h3 with h4 | h4
            · exact huz_ne (by rw [← h, h4])
            · exact hzY (h ▸ h4)
    have hadj_z : G.Adj z (P4.f 0) := by
      rw [hP4_0]
      exact (hXu x1 hx1X).2.symm
    let P5 := P4.consHead z hz_notin hadj_z
    refine isTraceable_of_pathVec_card G P5 ?_
    omega
  -- the two endpoint cases
  by_cases h0 : G.Adj u (P.f 0)
  · exact hsplice P hPY h0
  by_cases h6 : G.Adj u (P.f (Fin.last 6))
  · have hQY : ∀ i, P.reverse.f i ∈ Y := by
      intro i
      simp only [PathVec.reverse]
      exact hPY _
    have hQ0 : G.Adj u (P.reverse.f 0) := by rw [PathVec.reverse_zero]; exact h6
    exact hsplice P.reverse hQY hQ0
  · -- both endpoints non-neighbours of `u`: Ore swap, then rotate the cycle
    have h0in : ∀ w, G.Adj (P.f 0) w → w ∈ Set.range P.f := by
      intro w hw
      have hwY : w ∈ Y := by
        by_contra hwY
        have hwz : w ≠ z := by rintro rfl; exact hZY (P.f 0) (hPY 0) hw
        have hwu : w ≠ u := by rintro rfl; exact h0 hw.symm
        rcases hpart w hwz hwu with hwX | hwY'
        · exact hnoXY w hwX (P.f 0) (hPY 0) hw.symm
        · exact hwY hwY'
      obtain ⟨i, hi⟩ := hrangeY w hwY
      exact ⟨i, hi⟩
    have h6in : ∀ w, G.Adj (P.f (Fin.last 6)) w → w ∈ Set.range P.f := by
      intro w hw
      have hwY : w ∈ Y := by
        by_contra hwY
        have hwz : w ≠ z := by rintro rfl; exact hZY _ (hPY _) hw
        have hwu : w ≠ u := by rintro rfl; exact h6 hw.symm
        rcases hpart w hwz hwu with hwX | hwY'
        · exact hnoXY w hwX _ (hPY _) hw.symm
        · exact hwY hwY'
      obtain ⟨i, hi⟩ := hrangeY w hwY
      exact ⟨i, hi⟩
    have hd0 : 4 ≤ G.degree (P.f 0) := by
      have hs := hsp1 (P.f 0) (hPY 0)
      have h4 := hYint4' (P.f 0) (hPY 0) (fun h => h0 h.symm)
      omega
    have hd6 : 4 ≤ G.degree (P.f (Fin.last 6)) := by
      have hs := hsp1 (P.f (Fin.last 6)) (hPY (Fin.last 6))
      have h4 := hYint4' (P.f (Fin.last 6)) (hPY (Fin.last 6)) (fun h => h6 h.symm)
      omega
    obtain ⟨i, h0i, hik⟩ := ore_pigeonhole_on_path G P h0in h6in (by omega)
    obtain ⟨Q, hQrange⟩ := cycleVec_of_swap G (by omega : 2 ≤ 6) P i h0i hik
    have hQY : ∀ t, Q.f t ∈ Y := by
      intro t
      obtain ⟨j, hj⟩ := hQrange t
      rw [← hj]
      exact hPY j
    have hsurj : ∀ x ∈ Y, ∃ r : Fin 7, Q.f r = x := by
      intro x hxY
      by_contra hcon
      push Not at hcon
      have hS : (Finset.univ.image Q.f) ⊆ Y.erase x := by
        intro y hy
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_erase.mpr ⟨hcon i, hQY i⟩
      have h1 : (Finset.univ.image Q.f).card = 7 := by
        rw [Finset.card_image_of_injective _ Q.inj, Finset.card_univ, Fintype.card_fin]
      have h2 : (Y.erase x).card = 6 := by
        rw [Finset.card_erase_of_mem hxY, hY7]
      have h3 := Finset.card_le_card hS
      omega
    obtain ⟨r, hr⟩ := hsurj a0 ha0Y
    obtain ⟨P2, hP20, hP2Y⟩ := pathVec_of_cycleVec7 Q r Y hQY
    have hP2adj : G.Adj u (P2.f 0) := by
      rw [hP20, hr]
      exact ha0u.symm
    exact hsplice P2 hP2Y hP2adj

/-! ### Socket-shaped statements -/

/-- **Socket `hE1_notuz_rest` on the `(3, 7)` cell** (`n = 12`). -/
theorem delZ_s4_k1_traceable_37 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn : 11 ≤ Fintype.card V ∧ Fintype.card V ≤ 16)
    (S : Finset V) (hzS : z ∉ S) (hS1 : S.card = 1)
    (hnotuz : ∀ u : V, S = {u} → ¬ G.Adj u z)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hnocn : ¬ (∀ u : V, S = {u} → ∃ (a : V) (ha : a ≠ z ∧ a ∉ S), G.Adj a u ∧ G.Adj a z ∧
        5 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = f ⟨a, ha⟩)).card ∧
        4 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ ≠ f ⟨a, ha⟩)).card))
    (h3 : (delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3)
    (h7 : (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 7) :
    IsTraceable G := by
  classical
  let C0 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = 0)
  let C1 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = 1)
  obtain ⟨u, huz_ne, hSu, hz0, hz1, hu0, hu1, hdisj, hpart, hcard, hno01, hC0_3, hC1_3,
    hC0_min, hC1_min⟩ := delZ_s4_k1_setup G z hrest S hzS hS1 f hf hno
  exact delZ_s4_k1_traceable_3_7_aux G hConn z u huz_ne (hnotuz u hSu) hrest hdz
    C0 C1 hz0 hz1 hu0 hu1 hdisj hpart hno01 hcard h3 h7 hC0_min hC1_min

/-- **Socket `hE1_notuz_rest` on the `(7, 3)` cell** (`n = 12`, fibres swapped). -/
theorem delZ_s4_k1_traceable_73 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn : 11 ≤ Fintype.card V ∧ Fintype.card V ≤ 16)
    (S : Finset V) (hzS : z ∉ S) (hS1 : S.card = 1)
    (hnotuz : ∀ u : V, S = {u} → ¬ G.Adj u z)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hnocn : ¬ (∀ u : V, S = {u} → ∃ (a : V) (ha : a ≠ z ∧ a ∉ S), G.Adj a u ∧ G.Adj a z ∧
        5 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = f ⟨a, ha⟩)).card ∧
        4 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ ≠ f ⟨a, ha⟩)).card))
    (h7 : (delZ_s4_cutFiber z S f (0 : Fin 2)).card = 7)
    (h3 : (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3) :
    IsTraceable G := by
  classical
  let C0 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = 0)
  let C1 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = 1)
  obtain ⟨u, huz_ne, hSu, hz0, hz1, hu0, hu1, hdisj, hpart, hcard, hno01, hC0_3, hC1_3,
    hC0_min, hC1_min⟩ := delZ_s4_k1_setup G z hrest S hzS hS1 f hf hno
  have hpart' : ∀ v : V, v ≠ z → v ≠ u → v ∈ C1 ∨ v ∈ C0 := by
    intro v h1 h2
    rcases hpart v h1 h2 with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hno01' : ∀ a' ∈ C1, ∀ b' ∈ C0, ¬ G.Adj a' b' := by
    intro a' ha' b' hb' hadj
    exact hno01 b' hb' a' ha' hadj.symm
  have hcard' : C1.card + C0.card + 2 = Fintype.card V := by
    rw [add_comm C1.card C0.card]; exact hcard
  exact delZ_s4_k1_traceable_3_7_aux G hConn z u huz_ne (hnotuz u hSu) hrest hdz
    C1 C0 hz1 hz0 hu1 hu0 hdisj.symm hpart' hno01' hcard' h3 h7
    hC1_min hC0_min

#print axioms WOWII190.delZ_s4_k1_traceable_37
#print axioms WOWII190.delZ_s4_k1_traceable_73

end WOWII190
