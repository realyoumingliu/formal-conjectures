import WOWII190.R38_S4_K2n15

/-!
# `R38_S4_K2n15_extra.lean` — `k = 2`, `n = 15`: `(4,4,4)` `z`-near lemma

The three fibers are `≥ 2` and sum to `12`, so the multiset is one of
`(2,2,8)`, `(2,3,7)`, `(2,4,6)`, `(2,5,5)`, `(3,3,6)`, `(3,4,5)`, `(4,4,4)`.
Each case is closed by its `contra` theorem in `R38_S4_K2n15`.  The only new
sub-case is `(4,4,4)` with `s₁ ~ s₂` and `z ~ s₁ ∨ z ~ s₂`: then `{z, s₁, s₂}`
is a connected dominating set of size `3`.

0 sorry, no custom axioms, no `native_decide`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `(4,4,4)`, `s₁ ~ s₂`, and `z ~ s₁ ∨ z ~ s₂`: `{z, s₁, s₂}` is a connected dominating
set of size `3`, contradicting `Ls G < 8`. -/
theorem delZ_s4_k2_n15_444_s12_znear_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn15 : Fintype.card V = 15)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hge3 : ∀ i : Fin 3, 3 ≤ (delZ_s4_cutFiber z S f i).card)
    (hno5 : ¬ ∃ i : Fin 3, (delZ_s4_cutFiber z S f i).card = 5)
    (hle5 : ∀ i : Fin 3, (delZ_s4_cutFiber z S f i).card ≤ 5)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V))
    (hs12 : G.Adj s1 s2)
    (hz_near : G.Adj z s1 ∨ G.Adj z s2) : False := by
  classical
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hsum : ∑ i : Fin 3, (fib i).card = 12 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h12 : Fintype.card V - 1 - S.card = 12 := by omega
    simpa [fib] using h.trans h12
  have hcds : ∀ (D : Finset V), D.card ≤ 7 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hge3' : ∀ i : Fin 3, 3 ≤ (fib i).card := fun i => by simpa [fib] using hge3 i
  have hle5' : ∀ i : Fin 3, (fib i).card ≤ 5 := fun i => by simpa [fib] using hle5 i
  have hno5' : ∀ i : Fin 3, (fib i).card ≠ 5 := fun i h => hno5 ⟨i, by simpa [fib] using h⟩
  have hle4 : ∀ i : Fin 3, (fib i).card ≤ 4 := fun i => by
    have hle := hle5' i; have hne := hno5' i; omega
  have hfiber4 : ∀ i : Fin 3, (fib i).card = 4 := fun i => by
    have hge := hge3' i; have hle := hle4 i
    have hsum_erase := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i)
    have herase_card : (Finset.univ.erase i).card = 2 := by
      rw [Finset.card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    obtain ⟨a, b, hab, herase_eq⟩ := Finset.card_eq_two.mp herase_card
    have hsum2 : (fib a).card + (fib b).card = 12 - (fib i).card := by
      rw [herase_eq] at hsum_erase
      have h2 : ∑ t ∈ ({a, b} : Finset (Fin 3)), (fib t).card = (fib a).card + (fib b).card := by
        rw [Finset.sum_insert (by rw [Finset.mem_singleton]; exact hab)]; simp
      rw [h2, hsum] at hsum_erase
      omega
    have hga := hge3' a; have hgb := hge3' b; have hla := hle4 a; have hlb := hle4 b
    omega
  have hdom : ∀ i : Fin 3, ∀ v ∈ fib i, G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z := fun i v hv => by
    have hc := hfiber4 i
    exact delZ_s4_dom3_le4 G z hrest s1 s2 S hS_eq (fib i) (by omega) (hzF i) (hclosed i) v hv
  -- `D = {z, s1, s2}`
  let D : Finset V := insert z (insert s1 ({s2} : Finset V))
  have hD_card : D.card ≤ 7 := by
    dsimp only [D]
    have c1 := card_insert_le z (insert s1 ({s2} : Finset V))
    have c2 := card_insert_le s1 ({s2} : Finset V)
    rw [card_singleton] at c2; omega
  have hD_conn : IsConnectedSet G D := by
    dsimp only [D]
    have h0 : IsConnectedSet G ({s2} : Finset V) := isConnectedSet_singleton G s2
    have h1 := isConnectedSet_insert_of_adj G h0 (by simp) hs12
    rcases hz_near with hzs1 | hzs2
    · exact isConnectedSet_insert_of_adj G h1 (by simp) hzs1
    · exact isConnectedSet_insert_of_adj G h1 (by simp) hzs2
  have hD_dom : IsDomSet G D := by
    intro v
    by_cases hvz : v = z
    · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
    by_cases hv1 : v = s1
    · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
    by_cases hv2 : v = s2
    · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
    · have hvS : v ∉ S := by
        intro h; rw [hS_eq] at h
        rcases Finset.mem_insert.mp h with rfl | hx2
        · exact hv1 rfl
        · exact hv2 (Finset.mem_singleton.mp hx2)
      have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
      let t : Fin 3 := f ⟨v, hvn⟩
      have hvt : v ∈ fib t := by
        dsimp only [fib, delZ_s4_cutFiber]; refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
      rcases hdom t v hvt with h1 | h2 | h3
      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
      · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr h3)⟩
  exact hcds D hD_card hD_conn hD_dom

end WOWII190
