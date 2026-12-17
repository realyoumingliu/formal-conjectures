import WOWII190.R38_S4_KCells4
import WOWII190.R38_S4_KCells6

/-!
# `R38_S4_KCells7.lean` — `s = 4`, `k ≥ 3`: `hUniqDeep` ⇐ `hUniq6` (`6 ≤ |F|`)

Closes the `|F| = 5` case of the `hUniqDeep` socket (KCells5):
`delZ_s4_kge3_Tconn_big_of_uniq6` proves the full `hUniqDeep` shape assuming only the
socket `hUniq6` (same statement with the extra hypothesis `6 ≤ |F_{i0}|`), by combining

* `delZ_s4_kge3_cds_Tconn_deep_m5_contra` (KCells4) for the slack-budget subcase
  `S.card + 2 ≤ n - 8`, and
* `delZ_s4_kge3_cds_Tconn_deep_m5_4111_contra` (KCells6) for the tight-budget subcase
  (which forces `k = 3`, `n = 12`, fibres `(5,1,1,1)`).

So the remaining s4 `k ≥ 3`, `T`-connected work is exactly: **unique deep fibre with
`|F| ≥ 6`** (`k = 3`, `n = 13..16` and `k = 4`, `n = 13..15`).

0 sorry, no custom axioms, no `native_decide`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_ge5_of_deep (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (i : Fin (S.card + 1)) {v : V} (hv : v ∈ delZ_s4_cutFiber z S f i)
    (hdeep : ∀ t ∈ S ∪ {z}, ¬ G.Adj v t) :
    5 ≤ (delZ_s4_cutFiber z S f i).card := by
  classical
  have hvz : v ≠ z := (Finset.mem_filter.mp hv).2.choose.1
  have hdeg : 4 ≤ (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest v hvz
  have hsub : insert v (G.neighborFinset v) ⊆ delZ_s4_cutFiber z S f i := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hwN
    · exact hv
    · have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hwN
      rcases delZ_s4_cutFiber_closed G z S f hno i v hv w hvw with h | h | h
      · exact h
      · exact absurd hvw (hdeep w (Finset.mem_union_left _ h))
      · exact absurd hvw (hdeep w (by rw [h]; exact Finset.mem_union_right _ (Finset.mem_singleton_self z)))
  have hv_notN : v ∉ G.neighborFinset v := by
    simp only [G.mem_neighborFinset]; exact G.loopless.irrefl v
  have h1 := Finset.card_le_card hsub
  have h2 : (insert v (G.neighborFinset v)).card = (G.neighborFinset v).card + 1 :=
    Finset.card_insert_of_notMem hv_notN
  omega

/-- **`hUniqDeep` ⇐ `hUniq6`**: the `|F| = 5` case of the unique-deep-fibre socket. -/
theorem delZ_s4_kge3_Tconn_big_of_uniq6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 16)
    (hLs : Ls G < 8)
    (hUniq6 : ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ∀ (i0 : Fin (S.card + 1)) (v : V), v ∈ delZ_s4_cutFiber z S f i0 →
      (∀ t ∈ S ∪ {z}, ¬ G.Adj v t) →
      (∀ w : V, w ∉ S ∪ {z} → w ∉ delZ_s4_cutFiber z S f i0 →
        ∃ t ∈ S ∪ {z}, G.Adj t w) →
      6 ≤ (delZ_s4_cutFiber z S f i0).card →
      IsConnectedSet G (S ∪ {z}) → IsTraceable G) :
    ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ∀ (i0 : Fin (S.card + 1)) (v : V), v ∈ delZ_s4_cutFiber z S f i0 →
      (∀ t ∈ S ∪ {z}, ¬ G.Adj v t) →
      (∀ w : V, w ∉ S ∪ {z} → w ∉ delZ_s4_cutFiber z S f i0 →
        ∃ t ∈ S ∪ {z}, G.Adj t w) →
      IsConnectedSet G (S ∪ {z}) → IsTraceable G := by
  classical
  intro S hzS hS3 f hf hno i0 v hvF hdeep hnotdeep hTc
  have hge5 : 5 ≤ (delZ_s4_cutFiber z S f i0).card :=
    card_ge5_of_deep G z hrest S f hno i0 hvF hdeep
  by_cases h6 : 6 ≤ (delZ_s4_cutFiber z S f i0).card
  · exact hUniq6 S hzS hS3 f hf hno i0 v hvF hdeep hnotdeep h6 hTc
  · have hm5 : (delZ_s4_cutFiber z S f i0).card = 5 := by omega
    by_cases hb : S.card + 2 ≤ Fintype.card V - 8
    · exact (delZ_s4_kge3_cds_Tconn_deep_m5_contra G hConn z hrest hLs hn1 S hzS f hno hTc
        i0 hm5 ⟨v, hvF, hdeep⟩ hnotdeep hb).elim
    · -- tight budget: `S.card = 3` and `n ≤ 12`
      have hn_le : Fintype.card V ≤ S.card + 9 := by
        have hlt : Fintype.card V - 8 < S.card + 2 := Nat.lt_of_not_le hb
        have h1 : Fintype.card V - 8 + 8 = Fintype.card V := by omega
        omega
      have hsum := delZ_s4_cutFiber_sum_card z S f hzS
      have hfib_ge1 : ∀ i : Fin (S.card + 1), 1 ≤ (delZ_s4_cutFiber z S f i).card := fun i =>
        Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
      have hsplit : (∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card) =
          (delZ_s4_cutFiber z S f i0).card +
            ∑ i ∈ Finset.univ.erase i0, (delZ_s4_cutFiber z S f i).card :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
      have hcard_erase : (Finset.univ.erase i0 : Finset (Fin (S.card + 1))).card = S.card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
        omega
      have hge_erase : S.card ≤ ∑ i ∈ Finset.univ.erase i0,
          (delZ_s4_cutFiber z S f i).card := by
        calc S.card = (Finset.univ.erase i0 : Finset (Fin (S.card + 1))).card :=
              hcard_erase.symm
          _ = ∑ i ∈ Finset.univ.erase i0, (1 : ℕ) := by simp
          _ ≤ _ := Finset.sum_le_sum fun i _ => hfib_ge1 i
      have hsum_ge : S.card + 5 ≤ ∑ i : Fin (S.card + 1),
          (delZ_s4_cutFiber z S f i).card := by
        rw [hsplit]; omega
      have hn_ge : 2 * S.card + 6 ≤ Fintype.card V := by
        have h := hsum_ge
        rw [hsum] at h
        omega
      have hk : S.card = 3 := by omega
      have hn12 : Fintype.card V ≤ 12 := by omega
      exact (delZ_s4_kge3_cds_Tconn_deep_m5_4111_contra G hConn z hrest hLs hn1 S hzS hk f hf
        hno hTc hn12 i0 hm5 ⟨v, hvF, hdeep⟩).elim

#print axioms WOWII190.delZ_s4_kge3_Tconn_big_of_uniq6

end WOWII190
