import WOWII190.DelZ_S4_11to16_NonTough
import WOWII190.R38_S4_FiberDelta
import WOWII190.R38_S4_K2n14_bridge

/-!
# `s = 4`, `k = 2`, `n = 14` — size-`≤5` fiber cases

Standalone engine (keeps `DelZ_S4_11to16_NonTough.lean` untouched). It reuses the
non-private `delZ_s4_cutFiber` / `delZ_s4_dom3_le4` / `delZ_s4_bad_univ5` helpers from
`R38_S4_FiberDelta` and the CDS contradiction `delZ_s4_cds_contra` from the main module.

## Status

* **DONE** `(2,4,5)` — `delZ_s4_k2_n14_245_contra`: the size-2 fiber `{a,b}` is *full*
  (`a ~ z, s₁, s₂, b`), so `{a, z, s₁, s₂, g}` is a connected dominating set of size `≤ 5`,
  where `g` is a good vertex of the size-5 fiber (dominated by the `bad_univ5` trick) and the
  size-4 fiber is dominated by `{s₁, s₂, z}` via `delZ_s4_dom3_le4`. Contradicts `Ls G < 8`.

* **TODO** `(3,3,5)`, `(3,4,4)` — no size-2 fiber (needs the `s₁ ~ s₂` bridge / double-vertex
  CDS), and `(2,3,6)`, `(2,2,7)` — need the size-6/7 `conn_dom_deg2/3` machinery.
-/

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `k = 2`, `n = 14`, fiber multiset `(2,4,5)`: the size-2 fiber `{a,b}` is full, the size-4
fiber is dominated by `{s₁, s₂, z}`, and the size-5 fiber is dominated by `{s₁, s₂, z, g}` for a
good vertex `g`. Hence `{a, z, s₁, s₂, g}` is a CDS of size `≤ 5 ≤ 14 - 8`, contradiction. -/
theorem delZ_s4_k2_n14_245_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn14 : Fintype.card V = 14)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hsmall : ∃ i : Fin 3, (delZ_s4_cutFiber z S f i).card = 2)
    (hle5 : ∀ i : Fin 3, (delZ_s4_cutFiber z S f i).card ≤ 5) : False := by
  classical
  obtain ⟨s1, s2, hs12, hS_eq⟩ := Finset.card_eq_two.mp hS2
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hs1z : s1 ≠ z := fun h => hzS (h ▸ hs1S)
  have hs2z : s2 ≠ z := fun h => hzS (h ▸ hs2S)
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hfib_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (fib i) (fib j) := fun i j hij =>
    Finset.disjoint_left.mpr fun w hwi hwj => by
      obtain ⟨h1, hf1⟩ := (mem_filter.mp hwi).2
      obtain ⟨h2, hf2⟩ := (mem_filter.mp hwj).2
      exact hij (hf1.symm.trans hf2)
  have hsum : ∑ i : Fin 3, (fib i).card = 11 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h11 : Fintype.card V - 1 - S.card = 11 := by omega
    simpa [fib] using h.trans h11
  have hfib_ge2 : ∀ i : Fin 3, 2 ≤ (fib i).card := fun i => by
    have hlb := delZ_s4_cutFiber_lb_s4 G z S hrest hzS f hf hno hS2 i
    omega
  have hfib_eq2_z : ∀ i : Fin 3, (fib i).card = 2 → fib i ⊆ G.neighborFinset z := fun i h2 w hwi => by
    obtain ⟨hw, hfw⟩ := (mem_filter.mp hwi).2
    rw [G.mem_neighborFinset]
    by_contra hnz
    have hdeg := hrest w hw.1; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hsub : G.neighborFinset w ⊆ (fib i).erase w ∪ S := fun x hx => by
      have hadj := (G.mem_neighborFinset w x).mp hx
      by_cases hxz : x = z
      · exact absurd (hxz ▸ hadj).symm hnz
      · by_cases hxS : x ∈ S
        · exact mem_union_right _ hxS
        · exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm,
            mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨w, hw⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩⟩)
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_erase_of_mem hwi] at this
    omega
  let small : Finset (Fin 3) := Finset.univ.filter fun i => (fib i).card = 2
  have hsmall_le1 : small.card ≤ 1 := by
    by_contra h
    have hsmall_ge2 : 2 ≤ small.card := by omega
    have hU_sub : small.biUnion fib ⊆ G.neighborFinset z := fun w hw => by
      obtain ⟨i, hi, hwi⟩ := mem_biUnion.mp hw
      exact hfib_eq2_z i (mem_filter.mp hi).2 hwi
    have hU_card : (small.biUnion fib).card = 2 * small.card := by
      rw [card_biUnion (fun i _ j _ hij => hfib_disj i j hij)]
      calc ∑ i ∈ small, (fib i).card = ∑ _i ∈ small, (2 : ℕ) :=
            sum_congr rfl fun i hi => (mem_filter.mp hi).2
        _ = 2 * small.card := by simp [mul_comm]
    have := card_le_card hU_sub
    rw [hU_card, G.card_neighborFinset_eq_degree] at this
    omega
  have hcds : ∀ (D : Finset V), D.card ≤ 6 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hs2F : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S
  have hsmall_ne : small.Nonempty := by
    obtain ⟨i, hi⟩ := hsmall
    exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  have hsmall_card1 : small.card = 1 := by
    have hpos := Finset.card_pos.mpr hsmall_ne
    omega
  obtain ⟨i0, hsmall_eq⟩ := Finset.card_eq_one.mp hsmall_card1
  have hi0_mem : i0 ∈ small := by rw [hsmall_eq]; exact mem_singleton_self i0
  have hfib_i0_2 : (fib i0).card = 2 := (mem_filter.mp hi0_mem).2
  obtain ⟨a, b, hab, hfib_i0_eq⟩ := Finset.card_eq_two.mp hfib_i0_2
  have ha_mem : a ∈ fib i0 := by rw [hfib_i0_eq]; exact mem_insert_self _ _
  have hb_mem : b ∈ fib i0 := by rw [hfib_i0_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have ha_z : G.Adj a z := ((G.mem_neighborFinset z a).mp (hfib_eq2_z i0 hfib_i0_2 ha_mem)).symm
  have hb_z : G.Adj b z := ((G.mem_neighborFinset z b).mp (hfib_eq2_z i0 hfib_i0_2 hb_mem)).symm
  have ha_nz : a ≠ z := by
    obtain ⟨⟨hz', _⟩, _⟩ := (mem_filter.mp ha_mem).2; exact hz'
  have ha_closed : ∀ w, G.Adj a w → w = b ∨ w = s1 ∨ w = s2 ∨ w = z := fun w hadj => by
    have hc := delZ_s4_cutFiber_closed G z S f hno i0 a ha_mem w hadj
    rcases hc with hfib' | hS | hz
    · have hw : w ∈ ({a, b} : Finset V) := by rw [← hfib_i0_eq]; exact hfib'
      rw [mem_insert, mem_singleton] at hw
      rcases hw with hwa | hwb
      · exact False.elim (G.irrefl (hwa ▸ hadj))
      · exact Or.inl hwb
    · have hwS : w ∈ ({s1, s2} : Finset V) := by rw [hS_eq] at hS; exact hS
      rw [mem_insert, mem_singleton] at hwS
      rcases hwS with hw1 | hw2
      · exact Or.inr (Or.inl hw1)
      · exact Or.inr (Or.inr (Or.inl hw2))
    · exact Or.inr (Or.inr (Or.inr hz))
  have ha_s1 : G.Adj a s1 := by
    by_contra hna
    have hsub : G.neighborFinset a ⊆ ({b, s2, z} : Finset V) := fun w hw => by
      have hadj := (G.mem_neighborFinset a w).mp hw
      rcases ha_closed w hadj with hb | h1 | h2 | hz
      · rw [hb]; exact mem_insert_self b _
      · exact False.elim (hna (h1 ▸ hadj))
      · rw [h2]; exact mem_insert_of_mem (mem_insert_self s2 _)
      · rw [hz]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))
    have hle := card_le_card hsub
    have h3 : ({b, s2, z} : Finset V).card ≤ 3 := by
      have c1 := card_insert_le b (insert s2 ({z} : Finset V))
      have c2 := card_insert_le s2 ({z} : Finset V)
      rw [card_singleton] at c2; omega
    have hdeg : 4 ≤ (G.neighborFinset a).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest a ha_nz
    omega
  have ha_s2 : G.Adj a s2 := by
    by_contra hna
    have hsub : G.neighborFinset a ⊆ ({b, s1, z} : Finset V) := fun w hw => by
      have hadj := (G.mem_neighborFinset a w).mp hw
      rcases ha_closed w hadj with hb | h1 | h2 | hz
      · rw [hb]; exact mem_insert_self b _
      · rw [h1]; exact mem_insert_of_mem (mem_insert_self s1 _)
      · exact False.elim (hna (h2 ▸ hadj))
      · rw [hz]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))
    have hle := card_le_card hsub
    have h3 : ({b, s1, z} : Finset V).card ≤ 3 := by
      have c1 := card_insert_le b (insert s1 ({z} : Finset V))
      have c2 := card_insert_le s1 ({z} : Finset V)
      rw [card_singleton] at c2; omega
    have hdeg : 4 ≤ (G.neighborFinset a).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest a ha_nz
    omega
  have herase_card : (Finset.univ.erase i0).card = 2 := by
    rw [Finset.card_erase_of_mem (mem_univ i0), card_univ, Fintype.card_fin]
  obtain ⟨j, k, hjk, herase_eq⟩ := Finset.card_eq_two.mp herase_card
  have hj_er : j ∈ Finset.univ.erase i0 := by rw [herase_eq]; exact mem_insert_self _ _
  have hk_er : k ∈ Finset.univ.erase i0 := by rw [herase_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hj_ne : j ≠ i0 := (Finset.mem_erase.mp hj_er).1
  have hk_ne : k ≠ i0 := (Finset.mem_erase.mp hk_er).1
  have hj_nsm : j ∉ small := fun h => by rw [hsmall_eq] at h; exact hj_ne (Finset.mem_singleton.mp h)
  have hk_nsm : k ∉ small := fun h => by rw [hsmall_eq] at h; exact hk_ne (Finset.mem_singleton.mp h)
  have hfj_ge3 : 3 ≤ (fib j).card := by
    have hne2 : (fib j).card ≠ 2 := fun h => hj_nsm (mem_filter.mpr ⟨mem_univ j, h⟩)
    have := hfib_ge2 j; omega
  have hfk_ge3 : 3 ≤ (fib k).card := by
    have hne2 : (fib k).card ≠ 2 := fun h => hk_nsm (mem_filter.mpr ⟨mem_univ k, h⟩)
    have := hfib_ge2 k; omega
  have hsum' : (fib i0).card + (fib j).card + (fib k).card = 11 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i0)
    rw [herase_eq] at h1
    have h2 : ∑ t ∈ ({j, k} : Finset (Fin 3)), (fib t).card = (fib j).card + (fib k).card := by
      rw [Finset.sum_insert (by rw [Finset.mem_singleton]; exact hjk)]
      simp
    rw [h2, hsum] at h1
    omega
  have hjk_sum : (fib j).card + (fib k).card = 9 := by omega
  have hjk5 : (fib j).card = 5 ∨ (fib k).card = 5 := by
    have hjle5 : (fib j).card ≤ 5 := hle5 j
    have hkle5 : (fib k).card ≤ 5 := hle5 k
    omega
  rcases hjk5 with hj5 | hk5
  · -- `fib j` size 5, `fib k` size 4.
    have hk_le4 : (fib k).card ≤ 4 := by omega
    have hj_le5 : (fib j).card ≤ 5 := by omega
    have hjn : (fib j).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib j).card)
    obtain ⟨x, hx⟩ := hjn
    obtain ⟨g, hg, b', hb', hgb'⟩ := delZ_s4_exists_edge_leaving G hConn (fib j) hx (hzF j)
    have hgood_g : G.Adj g s1 ∨ G.Adj g s2 ∨ G.Adj g z := by
      have hc := hclosed j g hg b' hgb'
      rcases hc with hF | hS | hz
      · exact False.elim (hb' hF)
      · rw [hS_eq] at hS
        rcases Finset.mem_insert.mp hS with h1 | h2
        · exact Or.inl (h1 ▸ hgb')
        · have h2' : b' = s2 := Finset.mem_singleton.mp h2
          exact Or.inr (Or.inl (h2' ▸ hgb'))
      · exact Or.inr (Or.inr (hz ▸ hgb'))
    let D : Finset V := insert g (insert s2 (insert s1 (insert z ({a} : Finset V))))
    have hD_card : D.card ≤ 5 := by
      dsimp only [D]
      have c1 := card_insert_le g (insert s2 (insert s1 (insert z ({a} : Finset V))))
      have c2 := card_insert_le s2 (insert s1 (insert z ({a} : Finset V)))
      have c3 := card_insert_le s1 (insert z ({a} : Finset V))
      have c4 := card_insert_le z ({a} : Finset V)
      rw [card_singleton] at c4; omega
    have hD_conn : IsConnectedSet G D := by
      have h0 : IsConnectedSet G ({a} : Finset V) := isConnectedSet_singleton G a
      have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self a) ha_z.symm
      have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self a)) ha_s1.symm
      have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self a))) ha_s2.symm
      rcases hgood_g with hgs1 | hgs2 | hgz
      · exact isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_self s1 (insert z ({a} : Finset V)))) hgs1
      · exact isConnectedSet_insert_of_adj G h3 (mem_insert_self s2 (insert s1 (insert z ({a} : Finset V)))) hgs2
      · exact isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self z ({a} : Finset V)))) hgz
    have hD_dom : IsDomSet G D := by
      intro v
      by_cases hva : v = a
      · exact ⟨a, by simp [D], by rw [hva]; exact mem_insert_self a (G.neighborFinset a)⟩
      · by_cases hvb : v = b
        · exact ⟨z, by simp [D], by rw [hvb]; exact mem_insert_of_mem ((G.mem_neighborFinset b z).mpr hb_z)⟩
        · by_cases hv1 : v = s1
          · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
          · by_cases hv2 : v = s2
            · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
            · by_cases hvz : v = z
              · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
              · have hvnS : v ∉ S := by
                  intro hvS
                  rw [hS_eq] at hvS
                  rcases Finset.mem_insert.mp hvS with rfl | hx2
                  · exact hv1 rfl
                  · exact hv2 (Finset.mem_singleton.mp hx2)
                have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvnS⟩
                let t : Fin 3 := f ⟨v, hvn⟩
                have hvt : v ∈ fib t := by
                  dsimp only [fib, delZ_s4_cutFiber]
                  refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                by_cases ht0 : t = i0
                · have hvab : v ∈ ({a, b} : Finset V) := by rw [← hfib_i0_eq]; exact (ht0 ▸ hvt)
                  rw [mem_insert, mem_singleton] at hvab
                  rcases hvab with hva' | hvb'
                  · exact False.elim (hva hva')
                  · exact False.elim (hvb hvb')
                · have htjk : t = j ∨ t = k := by
                    have hter : t ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨ht0, mem_univ t⟩
                    rw [herase_eq] at hter
                    rw [mem_insert, mem_singleton] at hter
                    exact hter
                  rcases htjk with htj | htk
                  · have hvj : v ∈ fib j := htj ▸ hvt
                    by_cases hvg : v = g
                    · exact ⟨g, by simp [D], by rw [hvg]; exact mem_insert_self g (G.neighborFinset g)⟩
                    · have hdom : G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v g := by
                        by_contra hmiss; push Not at hmiss
                        have hvg' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib j) hj_le5 (hzF j) (hclosed j) v g hvj hg hvg hmiss.2.1 hmiss.2.2.1 hmiss.1
                        exact hmiss.2.2.2 hvg'
                      rcases hdom with hvz' | hvs1 | hvs2 | hvg'
                      · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                      · exact ⟨g, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hvg')⟩
                  · have hdom := delZ_s4_dom3_le4 G z hrest s1 s2 S hS_eq (fib k) hk_le4 (hzF k) (hclosed k) v (htk ▸ hvt)
                    rcases hdom with hvs1 | hvs2 | hvz'
                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                    · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                    · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
    exact hcds D (by omega) hD_conn hD_dom
  · -- `fib k` size 5, `fib j` size 4.
    have hj_le4 : (fib j).card ≤ 4 := by omega
    have hk_le5 : (fib k).card ≤ 5 := by omega
    have hkn : (fib k).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib k).card)
    obtain ⟨x, hx⟩ := hkn
    obtain ⟨g, hg, b', hb', hgb'⟩ := delZ_s4_exists_edge_leaving G hConn (fib k) hx (hzF k)
    have hgood_g : G.Adj g s1 ∨ G.Adj g s2 ∨ G.Adj g z := by
      have hc := hclosed k g hg b' hgb'
      rcases hc with hF | hS | hz
      · exact False.elim (hb' hF)
      · rw [hS_eq] at hS
        rcases Finset.mem_insert.mp hS with h1 | h2
        · exact Or.inl (h1 ▸ hgb')
        · have h2' : b' = s2 := Finset.mem_singleton.mp h2
          exact Or.inr (Or.inl (h2' ▸ hgb'))
      · exact Or.inr (Or.inr (hz ▸ hgb'))
    let D : Finset V := insert g (insert s2 (insert s1 (insert z ({a} : Finset V))))
    have hD_card : D.card ≤ 5 := by
      dsimp only [D]
      have c1 := card_insert_le g (insert s2 (insert s1 (insert z ({a} : Finset V))))
      have c2 := card_insert_le s2 (insert s1 (insert z ({a} : Finset V)))
      have c3 := card_insert_le s1 (insert z ({a} : Finset V))
      have c4 := card_insert_le z ({a} : Finset V)
      rw [card_singleton] at c4; omega
    have hD_conn : IsConnectedSet G D := by
      have h0 : IsConnectedSet G ({a} : Finset V) := isConnectedSet_singleton G a
      have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self a) ha_z.symm
      have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self a)) ha_s1.symm
      have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self a))) ha_s2.symm
      rcases hgood_g with hgs1 | hgs2 | hgz
      · exact isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_self s1 (insert z ({a} : Finset V)))) hgs1
      · exact isConnectedSet_insert_of_adj G h3 (mem_insert_self s2 (insert s1 (insert z ({a} : Finset V)))) hgs2
      · exact isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self z ({a} : Finset V)))) hgz
    have hD_dom : IsDomSet G D := by
      intro v
      by_cases hva : v = a
      · exact ⟨a, by simp [D], by rw [hva]; exact mem_insert_self a (G.neighborFinset a)⟩
      · by_cases hvb : v = b
        · exact ⟨z, by simp [D], by rw [hvb]; exact mem_insert_of_mem ((G.mem_neighborFinset b z).mpr hb_z)⟩
        · by_cases hv1 : v = s1
          · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
          · by_cases hv2 : v = s2
            · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
            · by_cases hvz : v = z
              · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
              · have hvnS : v ∉ S := by
                  intro hvS
                  rw [hS_eq] at hvS
                  rcases Finset.mem_insert.mp hvS with rfl | hx2
                  · exact hv1 rfl
                  · exact hv2 (Finset.mem_singleton.mp hx2)
                have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvnS⟩
                let t : Fin 3 := f ⟨v, hvn⟩
                have hvt : v ∈ fib t := by
                  dsimp only [fib, delZ_s4_cutFiber]
                  refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                by_cases ht0 : t = i0
                · have hvab : v ∈ ({a, b} : Finset V) := by rw [← hfib_i0_eq]; exact (ht0 ▸ hvt)
                  rw [mem_insert, mem_singleton] at hvab
                  rcases hvab with hva' | hvb'
                  · exact False.elim (hva hva')
                  · exact False.elim (hvb hvb')
                · have htjk : t = j ∨ t = k := by
                    have hter : t ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨ht0, mem_univ t⟩
                    rw [herase_eq] at hter
                    rw [mem_insert, mem_singleton] at hter
                    exact hter
                  rcases htjk with htj | htk
                  · have hdom := delZ_s4_dom3_le4 G z hrest s1 s2 S hS_eq (fib j) hj_le4 (hzF j) (hclosed j) v (htj ▸ hvt)
                    rcases hdom with hvs1 | hvs2 | hvz'
                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                    · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                    · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                  · have hvk : v ∈ fib k := htk ▸ hvt
                    by_cases hvg : v = g
                    · exact ⟨g, by simp [D], by rw [hvg]; exact mem_insert_self g (G.neighborFinset g)⟩
                    · have hdom : G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v g := by
                        by_contra hmiss; push Not at hmiss
                        have hvg' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib k) hk_le5 (hzF k) (hclosed k) v g hvk hg hvg hmiss.2.1 hmiss.2.2.1 hmiss.1
                        exact hmiss.2.2.2 hvg'
                      rcases hdom with hvz' | hvs1 | hvs2 | hvg'
                      · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                      · exact ⟨g, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hvg')⟩
    exact hcds D (by omega) hD_conn hD_dom

/-- `k = 2`, `n = 14`, multiset `(3,3,5)` — the **`s₁ ~ s₂` bridge** sub-case where `z` has a
*good* neighbor `w` (`z ~ w` and `w ~ s₁ ∨ w ~ s₂`). Then the seed `{z, w, s₁, s₂}` is
connected, the two size-3 fibers are dominated by `{s₁, s₂}` (`delZ_s4_dom2_3`), and the
size-5 fiber is dominated by `{s₁, s₂, z, g}` for a good vertex `g` (`delZ_s4_bad_univ5`).
Hence `D = {g, s₂, s₁, w, z}` is a CDS of size `≤ 5 ≤ 14 − 8`, contradiction.

The remaining `(3,3,5)` branch — `s₁ ~ s₂` but `z` has **no** good neighbor — is obstructed:
the unique neighbor `u` of `z` lies in the size-5 fiber and (having `u ~ z`, `u ~̸ s₁, s₂`)
has only `≥ 3` internal neighbors, so it may miss the good vertex `g`, disconnecting
`{z, u, g, s₁, s₂}`. -/
theorem delZ_s4_k2_n14_335_s12good_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn14 : Fintype.card V = 14)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hge3 : ∀ i : Fin 3, 3 ≤ (delZ_s4_cutFiber z S f i).card)
    (hi5 : ∃ i : Fin 3, (delZ_s4_cutFiber z S f i).card = 5)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V))
    (hs12 : G.Adj s1 s2)
    (hz_good : ∃ w : V, G.Adj z w ∧ (G.Adj w s1 ∨ G.Adj w s2)) : False := by
  classical
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hs1z : s1 ≠ z := fun h => hzS (h ▸ hs1S)
  have hs2z : s2 ≠ z := fun h => hzS (h ▸ hs2S)
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hsum : ∑ i : Fin 3, (fib i).card = 11 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h11 : Fintype.card V - 1 - S.card = 11 := by omega
    simpa [fib] using h.trans h11
  have hcds : ∀ (D : Finset V), D.card ≤ 6 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hs2F : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S
  obtain ⟨i5, hi5_5⟩ := hi5
  have hi5_5' : (fib i5).card = 5 := by simpa [fib] using hi5_5
  have hge3' : ∀ i : Fin 3, 3 ≤ (fib i).card := fun i => by simpa [fib] using hge3 i
  have herase5_card : (Finset.univ.erase i5).card = 2 := by
    rw [Finset.card_erase_of_mem (mem_univ i5), card_univ, Fintype.card_fin]
  obtain ⟨p, q, hpq, herase5_eq⟩ := Finset.card_eq_two.mp herase5_card
  have hp_er : p ∈ Finset.univ.erase i5 := by rw [herase5_eq]; exact mem_insert_self _ _
  have hq_er : q ∈ Finset.univ.erase i5 := by rw [herase5_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hp_ne : p ≠ i5 := (Finset.mem_erase.mp hp_er).1
  have hq_ne : q ≠ i5 := (Finset.mem_erase.mp hq_er).1
  have hsum5 : (fib i5).card + (fib p).card + (fib q).card = 11 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i5)
    rw [herase5_eq] at h1
    have h2 : ∑ t ∈ ({p, q} : Finset (Fin 3)), (fib t).card = (fib p).card + (fib q).card := by
      rw [Finset.sum_insert (by rw [Finset.mem_singleton]; exact hpq)]
      simp
    rw [h2, hsum] at h1
    omega
  have hp3 : (fib p).card = 3 := by
    have hpg := hge3' p; have hqg := hge3' q
    have hpqsum : (fib p).card + (fib q).card = 6 := by omega
    omega
  have hq3 : (fib q).card = 3 := by
    have hpg := hge3' p; have hqg := hge3' q
    have hpqsum : (fib p).card + (fib q).card = 6 := by omega
    omega
  have hi5_le5 : (fib i5).card ≤ 5 := by omega
  have hdom2_p : ∀ v ∈ fib p, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib p) hp3 (hzF p) (hclosed p) v hv
  have hdom2_q : ∀ v ∈ fib q, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib q) hq3 (hzF q) (hclosed q) v hv
  have hi5n : (fib i5).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib i5).card)
  obtain ⟨x, hx⟩ := hi5n
  obtain ⟨g, hg, b', hb', hgb'⟩ := delZ_s4_exists_edge_leaving G hConn (fib i5) hx (hzF i5)
  have hgood_g : G.Adj g s1 ∨ G.Adj g s2 ∨ G.Adj g z := by
    have hc := hclosed i5 g hg b' hgb'
    rcases hc with hF | hS | hz
    · exact False.elim (hb' hF)
    · rw [hS_eq] at hS
      rcases Finset.mem_insert.mp hS with h1 | h2
      · exact Or.inl (h1 ▸ hgb')
      · have h2' : b' = s2 := Finset.mem_singleton.mp h2
        exact Or.inr (Or.inl (h2' ▸ hgb'))
    · exact Or.inr (Or.inr (hz ▸ hgb'))
  obtain ⟨w, hzw, hw⟩ := hz_good
  let D : Finset V := insert g (insert s2 (insert s1 (insert w ({z} : Finset V))))
  have hD_card : D.card ≤ 5 := by
    dsimp only [D]
    have c1 := card_insert_le g (insert s2 (insert s1 (insert w ({z} : Finset V))))
    have c2 := card_insert_le s2 (insert s1 (insert w ({z} : Finset V)))
    have c3 := card_insert_le s1 (insert w ({z} : Finset V))
    have c4 := card_insert_le w ({z} : Finset V)
    rw [card_singleton] at c4; omega
  have hD_conn : IsConnectedSet G D := by
    have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
    have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzw.symm
    rcases hw with hw1 | hw2
    · have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hw1.symm
      have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self s1 (insert w ({z} : Finset V))) hs12.symm
      rcases hgood_g with hgs1 | hgs2 | hgz
      · exact isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_self s1 (insert w ({z} : Finset V)))) hgs1
      · exact isConnectedSet_insert_of_adj G h3 (mem_insert_self s2 (insert s1 (insert w ({z} : Finset V)))) hgs2
      · exact isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z)))) hgz
    · have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hw2.symm
      have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self s2 (insert w ({z} : Finset V))) hs12
      rw [Finset.insert_comm s1 s2 (insert w ({z} : Finset V))] at h3
      rcases hgood_g with hgs1 | hgs2 | hgz
      · exact isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_self s1 (insert w ({z} : Finset V)))) hgs1
      · exact isConnectedSet_insert_of_adj G h3 (mem_insert_self s2 (insert s1 (insert w ({z} : Finset V)))) hgs2
      · exact isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z)))) hgz
  have hD_dom : IsDomSet G D := by
    intro v
    by_cases hvz : v = z
    · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
    · by_cases hvw : v = w
      · exact ⟨w, by simp [D], by rw [hvw]; exact mem_insert_self w (G.neighborFinset w)⟩
      · by_cases hv1 : v = s1
        · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
        · by_cases hv2 : v = s2
          · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
          · by_cases hvg : v = g
            · exact ⟨g, by simp [D], by rw [hvg]; exact mem_insert_self g (G.neighborFinset g)⟩
            · have hvS : v ∉ S := by
                intro h
                rw [hS_eq] at h
                rcases Finset.mem_insert.mp h with rfl | hx2
                · exact hv1 rfl
                · exact hv2 (Finset.mem_singleton.mp hx2)
              have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
              let t : Fin 3 := f ⟨v, hvn⟩
              have hvt : v ∈ fib t := by
                dsimp only [fib, delZ_s4_cutFiber]
                refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
              by_cases ht0 : t = i5
              · have hvi5 : v ∈ fib i5 := ht0 ▸ hvt
                have hdom : G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v g := by
                  by_contra hmiss; push Not at hmiss
                  have hvg' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib i5) hi5_le5 (hzF i5) (hclosed i5) v g hvi5 hg hvg hmiss.2.1 hmiss.2.2.1 hmiss.1
                  exact hmiss.2.2.2 hvg'
                rcases hdom with hvz' | hvs1 | hvs2 | hvg'
                · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                · exact ⟨g, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hvg')⟩
              · have htpq : t = p ∨ t = q := by
                  have hter : t ∈ Finset.univ.erase i5 := Finset.mem_erase.mpr ⟨ht0, mem_univ t⟩
                  rw [herase5_eq] at hter
                  rw [mem_insert, mem_singleton] at hter
                  exact hter
                rcases htpq with htp | htq
                · rcases hdom2_p v (htp ▸ hvt) with hvs1 | hvs2
                  · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                  · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                · rcases hdom2_q v (htq ▸ hvt) with hvs1 | hvs2
                  · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                  · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
  exact hcds D (by omega) hD_conn hD_dom

/-- `k = 2`, `n = 14`, multiset `(3,3,5)`, the **`s₁ ~ s₂` bridge with no good neighbor of `z`**
branch. Every neighbor of `z` lies in the size-5 fiber `i5` and misses `s₁, s₂`. Let `u` be a
neighbor of `z` (so `u ∈ i5`, `u ~ z`, `u ~̸ s₁, s₂` ⇒ `≥ 3` internal neighbors). If `u ~ g`
(for the good `g ∈ i5`) then `{z, u, g, s₁, s₂}` is a CDS. Otherwise `u`'s `≥ 3` internal
neighbors cannot all be `z`-neighbors (that would force `deg z ≥ 4`), so one of them `x` is
adjacent to `s₁/s₂` or to `g`; then `{z, u, x, g, s₁, s₂}` is a CDS of size `≤ 6 ≤ 14 − 8`. -/
theorem delZ_s4_k2_n14_335_s12_nogood_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn14 : Fintype.card V = 14)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hge3 : ∀ i : Fin 3, 3 ≤ (delZ_s4_cutFiber z S f i).card)
    (hi5 : ∃ i : Fin 3, (delZ_s4_cutFiber z S f i).card = 5)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V))
    (hs12 : G.Adj s1 s2)
    (hz_notS : ¬ (G.Adj z s1 ∨ G.Adj z s2))
    (hz_nogood : ∀ w : V, G.Adj z w → ¬ (G.Adj w s1 ∨ G.Adj w s2)) : False := by
  classical
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hs1z : s1 ≠ z := fun h => hzS (h ▸ hs1S)
  have hs2z : s2 ≠ z := fun h => hzS (h ▸ hs2S)
  have hz_notS' : ¬ G.Adj z s1 ∧ ¬ G.Adj z s2 := by simpa [not_or] using hz_notS
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hsum : ∑ i : Fin 3, (fib i).card = 11 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h11 : Fintype.card V - 1 - S.card = 11 := by omega
    simpa [fib] using h.trans h11
  have hcds : ∀ (D : Finset V), D.card ≤ 6 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hs2F : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S
  obtain ⟨i5, hi5_5⟩ := hi5
  have hi5_5' : (fib i5).card = 5 := by simpa [fib] using hi5_5
  have hge3' : ∀ i : Fin 3, 3 ≤ (fib i).card := fun i => by simpa [fib] using hge3 i
  have herase5_card : (Finset.univ.erase i5).card = 2 := by
    rw [Finset.card_erase_of_mem (mem_univ i5), card_univ, Fintype.card_fin]
  obtain ⟨p, q, hpq, herase5_eq⟩ := Finset.card_eq_two.mp herase5_card
  have hp_er : p ∈ Finset.univ.erase i5 := by rw [herase5_eq]; exact mem_insert_self _ _
  have hq_er : q ∈ Finset.univ.erase i5 := by rw [herase5_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hsum5 : (fib i5).card + (fib p).card + (fib q).card = 11 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i5)
    rw [herase5_eq] at h1
    have h2 : ∑ t ∈ ({p, q} : Finset (Fin 3)), (fib t).card = (fib p).card + (fib q).card := by
      rw [Finset.sum_insert (by rw [Finset.mem_singleton]; exact hpq)]
      simp
    rw [h2, hsum] at h1
    omega
  have hp3 : (fib p).card = 3 := by
    have hpg := hge3' p; have hqg := hge3' q
    have hpqsum : (fib p).card + (fib q).card = 6 := by omega
    omega
  have hq3 : (fib q).card = 3 := by
    have hpg := hge3' p; have hqg := hge3' q
    have hpqsum : (fib p).card + (fib q).card = 6 := by omega
    omega
  have hi5_le5 : (fib i5).card ≤ 5 := by omega
  have hdom2_p : ∀ v ∈ fib p, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib p) hp3 (hzF p) (hclosed p) v hv
  have hdom2_q : ∀ v ∈ fib q, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib q) hq3 (hzF q) (hclosed q) v hv
  have hz_nbr_i5 : ∀ w : V, G.Adj z w → w ∈ fib i5 := fun w hzw => by
    have hw_bad : ¬ G.Adj w s1 ∧ ¬ G.Adj w s2 := by simpa [not_or] using hz_nogood w hzw
    have hwz : w ≠ z := hzw.ne.symm
    have hwS : w ∉ S := by
      intro h; rw [hS_eq] at h
      rcases Finset.mem_insert.mp h with h1 | h2
      · exact hz_notS'.1 (h1 ▸ hzw)
      · have h2' : w = s2 := Finset.mem_singleton.mp h2
        exact hz_notS'.2 (h2' ▸ hzw)
    have hwn : w ≠ z ∧ w ∉ S := ⟨hwz, hwS⟩
    let iw : Fin 3 := f ⟨w, hwn⟩
    have hwi : w ∈ fib iw := by
      dsimp only [fib, delZ_s4_cutFiber]; refine mem_filter.mpr ⟨mem_univ w, ⟨hwn, rfl⟩⟩
    by_cases hiw5 : iw = i5
    · exact hiw5 ▸ hwi
    · have htpq : iw = p ∨ iw = q := by
        have hter : iw ∈ Finset.univ.erase i5 := Finset.mem_erase.mpr ⟨hiw5, mem_univ iw⟩
        rw [herase5_eq] at hter
        rw [mem_insert, mem_singleton] at hter
        exact hter
      rcases htpq with htp | htq
      · have h12 := hdom2_p w (htp ▸ hwi)
        rcases h12 with h1 | h2
        · exact False.elim (hw_bad.1 h1)
        · exact False.elim (hw_bad.2 h2)
      · have h12 := hdom2_q w (htq ▸ hwi)
        rcases h12 with h1 | h2
        · exact False.elim (hw_bad.1 h1)
        · exact False.elim (hw_bad.2 h2)
  have hgood_i5 : ∃ g ∈ fib i5, G.Adj g s1 ∨ G.Adj g s2 := by
    by_contra hno; push_neg at hno
    have hclosed_zF5 : ∀ v ∈ insert z (fib i5), ∀ w, G.Adj v w → w ∈ insert z (fib i5) := by
      intro v hv w hadj
      rw [mem_insert] at hv
      rcases hv with hvz | hvF
      · exact mem_insert_of_mem (hz_nbr_i5 w (hvz ▸ hadj))
      · have hvb : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 := hno v hvF
        have hc := hclosed i5 v hvF w hadj
        rcases hc with hF | hS | hz
        · exact mem_insert_of_mem hF
        · rw [hS_eq] at hS
          rcases Finset.mem_insert.mp hS with h1 | h2
          · exact False.elim (hvb.1 (h1 ▸ hadj))
          · have h2' : w = s2 := Finset.mem_singleton.mp h2
            exact False.elim (hvb.2 (h2' ▸ hadj))
        · exact hz ▸ mem_insert_self z (fib i5)
    have hx := delZ_s4_exists_edge_leaving G hConn (insert z (fib i5) : Finset V)
      (by simp : z ∈ insert z (fib i5))
      (by simp [hs1z, hs1F i5] : s1 ∉ insert z (fib i5))
    obtain ⟨a, ha, b', hb', hab'⟩ := hx
    exact hb' (hclosed_zF5 a ha b' hab')
  obtain ⟨g, hgi5, hggood⟩ := hgood_i5
  have hz_has_nbr : ∃ w : V, G.Adj z w := by
    obtain ⟨p⟩ := hConn z s1
    cases p with
    | nil => exact absurd rfl hs1z.symm
    | cons hzw _ => exact ⟨_, hzw⟩
  obtain ⟨u, hzu⟩ := hz_has_nbr
  have huz : u ≠ z := hzu.ne.symm
  have hu_bad : ¬ G.Adj u s1 ∧ ¬ G.Adj u s2 := by simpa [not_or] using hz_nogood u hzu
  have hui5 : u ∈ fib i5 := hz_nbr_i5 u hzu
  by_cases hug : G.Adj u g
  · -- `D = {z, u, g, s₁, s₂}`.
    let D : Finset V := insert s2 (insert s1 (insert g (insert u ({z} : Finset V))))
    have hD_card : D.card ≤ 6 := by
      dsimp only [D]
      have c1 := card_insert_le s2 (insert s1 (insert g (insert u ({z} : Finset V))))
      have c2 := card_insert_le s1 (insert g (insert u ({z} : Finset V)))
      have c3 := card_insert_le g (insert u ({z} : Finset V))
      have c4 := card_insert_le u ({z} : Finset V)
      rw [card_singleton] at c4; omega
    have hD_conn : IsConnectedSet G D := by
      have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
      have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzu.symm
      have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self u ({z} : Finset V)) hug.symm
      rcases hggood with hgs1 | hgs2
      · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self g (insert u ({z} : Finset V))) hgs1.symm
        exact isConnectedSet_insert_of_adj G h3 (mem_insert_self s1 (insert g (insert u ({z} : Finset V)))) hs12.symm
      · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self g (insert u ({z} : Finset V))) hgs2.symm
        have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self s2 (insert g (insert u ({z} : Finset V)))) hs12
        rw [Finset.insert_comm s1 s2 (insert g (insert u ({z} : Finset V)))] at h4
        exact h4
    have hD_dom : IsDomSet G D := by
      intro v
      by_cases hvz : v = z
      · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
      · by_cases hvu : v = u
        · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u (G.neighborFinset u)⟩
        · by_cases hvg : v = g
          · exact ⟨g, by simp [D], by rw [hvg]; exact mem_insert_self g (G.neighborFinset g)⟩
          · by_cases hv1 : v = s1
            · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
            · by_cases hv2 : v = s2
              · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
              · have hvS : v ∉ S := by
                  intro h
                  rw [hS_eq] at h
                  rcases Finset.mem_insert.mp h with rfl | hx2
                  · exact hv1 rfl
                  · exact hv2 (Finset.mem_singleton.mp hx2)
                have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                let t : Fin 3 := f ⟨v, hvn⟩
                have hvt : v ∈ fib t := by
                  dsimp only [fib, delZ_s4_cutFiber]
                  refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                by_cases ht0 : t = i5
                · have hvi5 : v ∈ fib i5 := ht0 ▸ hvt
                  have hdom : G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v g := by
                    by_contra hmiss; push Not at hmiss
                    have hvg' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib i5) hi5_le5 (hzF i5) (hclosed i5) v g hvi5 hgi5 hvg hmiss.2.1 hmiss.2.2.1 hmiss.1
                    exact hmiss.2.2.2 hvg'
                  rcases hdom with hvz' | hvs1 | hvs2 | hvg'
                  · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                  · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                  · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                  · exact ⟨g, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hvg')⟩
                · have htpq : t = p ∨ t = q := by
                    have hter : t ∈ Finset.univ.erase i5 := Finset.mem_erase.mpr ⟨ht0, mem_univ t⟩
                    rw [herase5_eq] at hter
                    rw [mem_insert, mem_singleton] at hter
                    exact hter
                  rcases htpq with htp | htq
                  · rcases hdom2_p v (htp ▸ hvt) with hvs1 | hvs2
                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                    · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                  · rcases hdom2_q v (htq ▸ hvt) with hvs1 | hvs2
                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                    · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
    exact hcds D (by omega) hD_conn hD_dom
  · -- `u` misses `g`: find a connector `x` (a fiber-neighbor of `u` adjacent to `s₁/s₂/g`).
    have hu_internal : 3 ≤ (G.neighborFinset u ∩ fib i5).card := by
      have hu_deg : 4 ≤ (G.neighborFinset u).card := by
        rw [G.card_neighborFinset_eq_degree]; exact hrest u huz
      have hsub : G.neighborFinset u ⊆ (G.neighborFinset u ∩ fib i5) ∪ ({z} : Finset V) := fun w hw => by
        have hadj := (G.mem_neighborFinset u w).mp hw
        have hc := hclosed i5 u hui5 w hadj
        rcases hc with hF | hS | hz
        · exact mem_union_left _ (mem_inter.mpr ⟨hw, hF⟩)
        · rw [hS_eq] at hS
          rcases Finset.mem_insert.mp hS with h1 | h2
          · exact False.elim (hu_bad.1 (h1 ▸ hadj))
          · have h2' : w = s2 := Finset.mem_singleton.mp h2
            exact False.elim (hu_bad.2 (h2' ▸ hadj))
        · exact hz ▸ mem_union_right _ (by simp [hz])
      have := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_singleton] at this
      omega
    have hex : ∃ x, x ∈ fib i5 ∧ G.Adj u x ∧ (G.Adj x s1 ∨ G.Adj x s2 ∨ G.Adj x g) := by
      by_contra hno; push_neg at hno
      have h_all_z : ∀ x ∈ fib i5, G.Adj u x → G.Adj x z := fun x hx hux => by
        have hb := hno x hx hux
        by_cases hxz : G.Adj x z
        · exact hxz
        · have hxg_ne : x ≠ g := fun h => hug (h ▸ hux)
          have hxg' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib i5) hi5_le5 (hzF i5) (hclosed i5) x g hx hgi5 hxg_ne hb.1 hb.2.1 hxz
          exact False.elim (hb.2.2 hxg')
      have hzdeg : 4 ≤ (G.neighborFinset z).card := by
        have hsub : insert u (G.neighborFinset u ∩ fib i5) ⊆ G.neighborFinset z := fun w hw => by
          rw [mem_insert] at hw
          rcases hw with hwu | hwint
          · exact hwu ▸ (G.mem_neighborFinset z u).mpr hzu
          · exact (G.mem_neighborFinset z w).mpr (h_all_z w (mem_inter.mp hwint).2 ((G.mem_neighborFinset u w).mp (mem_inter.mp hwint).1)).symm
        have hun : u ∉ G.neighborFinset u ∩ fib i5 := fun h => G.irrefl ((G.mem_neighborFinset u u).mp (mem_inter.mp h).1)
        have hcard : 4 ≤ (insert u (G.neighborFinset u ∩ fib i5)).card := by
          rw [card_insert_of_notMem hun]
          omega
        exact hcard.trans (card_le_card hsub)
      rw [G.card_neighborFinset_eq_degree] at hzdeg
      omega
    obtain ⟨x, hxi5, hux, hxgood⟩ := hex
    let D : Finset V := insert g (insert s2 (insert s1 (insert x (insert u ({z} : Finset V)))))
    have hD_card : D.card ≤ 6 := by
      dsimp only [D]
      have c1 := card_insert_le g (insert s2 (insert s1 (insert x (insert u ({z} : Finset V)))))
      have c2 := card_insert_le s2 (insert s1 (insert x (insert u ({z} : Finset V))))
      have c3 := card_insert_le s1 (insert x (insert u ({z} : Finset V)))
      have c4 := card_insert_le x (insert u ({z} : Finset V))
      have c5 := card_insert_le u ({z} : Finset V)
      rw [card_singleton] at c5; omega
    have hD_conn : IsConnectedSet G D := by
      have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
      have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzu.symm
      have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self u ({z} : Finset V)) hux.symm
      rcases hxgood with hxs1 | hxs2 | hxg
      · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self x (insert u ({z} : Finset V))) hxs1.symm
        have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self s1 (insert x (insert u ({z} : Finset V)))) hs12.symm
        rcases hggood with hgs1 | hgs2
        · exact isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_self s1 (insert x (insert u ({z} : Finset V))))) hgs1
        · exact isConnectedSet_insert_of_adj G h4 (mem_insert_self s2 (insert s1 (insert x (insert u ({z} : Finset V))))) hgs2
      · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self x (insert u ({z} : Finset V))) hxs2.symm
        have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self s2 (insert x (insert u ({z} : Finset V)))) hs12
        rw [Finset.insert_comm s1 s2 (insert x (insert u ({z} : Finset V)))] at h4
        rcases hggood with hgs1 | hgs2
        · exact isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_self s1 (insert x (insert u ({z} : Finset V))))) hgs1
        · exact isConnectedSet_insert_of_adj G h4 (mem_insert_self s2 (insert s1 (insert x (insert u ({z} : Finset V))))) hgs2
      · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self x (insert u ({z} : Finset V))) hxg.symm
        rcases hggood with hgs1 | hgs2
        · have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self g (insert x (insert u ({z} : Finset V)))) hgs1.symm
          have h5 := isConnectedSet_insert_of_adj G h4 (mem_insert_self s1 (insert g (insert x (insert u ({z} : Finset V))))) hs12.symm
          rw [Finset.insert_comm s1 g (insert x (insert u ({z} : Finset V)))] at h5
          rw [Finset.insert_comm s2 g (insert s1 (insert x (insert u ({z} : Finset V))))] at h5
          exact h5
        · have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self g (insert x (insert u ({z} : Finset V)))) hgs2.symm
          have h5 := isConnectedSet_insert_of_adj G h4 (mem_insert_self s2 (insert g (insert x (insert u ({z} : Finset V))))) hs12
          rw [Finset.insert_comm s1 s2 (insert g (insert x (insert u ({z} : Finset V))))] at h5
          rw [Finset.insert_comm s1 g (insert x (insert u ({z} : Finset V)))] at h5
          rw [Finset.insert_comm s2 g (insert s1 (insert x (insert u ({z} : Finset V))))] at h5
          exact h5
    have hD_dom : IsDomSet G D := by
      intro v
      by_cases hvz : v = z
      · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
      · by_cases hvu : v = u
        · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u (G.neighborFinset u)⟩
        · by_cases hvx : v = x
          · exact ⟨x, by simp [D], by rw [hvx]; exact mem_insert_self x (G.neighborFinset x)⟩
          · by_cases hvg : v = g
            · exact ⟨g, by simp [D], by rw [hvg]; exact mem_insert_self g (G.neighborFinset g)⟩
            · by_cases hv1 : v = s1
              · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
              · by_cases hv2 : v = s2
                · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
                · have hvS : v ∉ S := by
                    intro h
                    rw [hS_eq] at h
                    rcases Finset.mem_insert.mp h with rfl | hx2
                    · exact hv1 rfl
                    · exact hv2 (Finset.mem_singleton.mp hx2)
                  have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                  let t : Fin 3 := f ⟨v, hvn⟩
                  have hvt : v ∈ fib t := by
                    dsimp only [fib, delZ_s4_cutFiber]
                    refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                  by_cases ht0 : t = i5
                  · have hvi5 : v ∈ fib i5 := ht0 ▸ hvt
                    have hdom : G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v g := by
                      by_contra hmiss; push Not at hmiss
                      have hvg' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib i5) hi5_le5 (hzF i5) (hclosed i5) v g hvi5 hgi5 hvg hmiss.2.1 hmiss.2.2.1 hmiss.1
                      exact hmiss.2.2.2 hvg'
                    rcases hdom with hvz' | hvs1 | hvs2 | hvg'
                    · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                    · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                    · exact ⟨g, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hvg')⟩
                  · have htpq : t = p ∨ t = q := by
                      have hter : t ∈ Finset.univ.erase i5 := Finset.mem_erase.mpr ⟨ht0, mem_univ t⟩
                      rw [herase5_eq] at hter
                      rw [mem_insert, mem_singleton] at hter
                      exact hter
                    rcases htpq with htp | htq
                    · rcases hdom2_p v (htp ▸ hvt) with hvs1 | hvs2
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                    · rcases hdom2_q v (htq ▸ hvt) with hvs1 | hvs2
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
    exact hcds D (by omega) hD_conn hD_dom

/-- `k = 2, n = 14`, multiset `(3,3,5)`, `¬ s₁ ~ s₂`: a **double vertex** `d` (adjacent to
both `s₁, s₂`) must exist — otherwise the six size-3 vertices all hit `z`, forcing
`deg z ≥ 6 > 3`. -/
lemma delZ_s4_k2_n14_335_double_vertex (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn14 : Fintype.card V = 14)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hge3 : ∀ i : Fin 3, 3 ≤ (delZ_s4_cutFiber z S f i).card)
    (hi5 : ∃ i : Fin 3, (delZ_s4_cutFiber z S f i).card = 5)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V))
    (hns12 : ¬ G.Adj s1 s2) :
    ∃ d : V, (∃ i : Fin 3, d ∈ delZ_s4_cutFiber z S f i) ∧ G.Adj d s1 ∧ G.Adj d s2 := by
  classical
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hfib_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (fib i) (fib j) := fun i j hij =>
    Finset.disjoint_left.mpr fun w hwi hwj => by
      obtain ⟨h1, hf1⟩ := (mem_filter.mp hwi).2
      obtain ⟨h2, hf2⟩ := (mem_filter.mp hwj).2
      exact hij (hf1.symm.trans hf2)
  obtain ⟨i5, hi5_5⟩ := hi5
  have hi5_5' : (fib i5).card = 5 := by simpa [fib] using hi5_5
  have hge3' : ∀ i : Fin 3, 3 ≤ (fib i).card := fun i => by simpa [fib] using hge3 i
  have herase5_card : (Finset.univ.erase i5).card = 2 := by
    rw [Finset.card_erase_of_mem (mem_univ i5), card_univ, Fintype.card_fin]
  obtain ⟨p, q, hpq, herase5_eq⟩ := Finset.card_eq_two.mp herase5_card
  have hsum5 : (fib i5).card + (fib p).card + (fib q).card = 11 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h11 : Fintype.card V - 1 - S.card = 11 := by omega
    have hsum : ∑ i : Fin 3, (fib i).card = 11 := by simpa [fib] using h.trans h11
    have h1 := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i5)
    rw [herase5_eq] at h1
    have h2 : ∑ t ∈ ({p, q} : Finset (Fin 3)), (fib t).card = (fib p).card + (fib q).card := by
      rw [Finset.sum_insert (by rw [Finset.mem_singleton]; exact hpq)]
      simp
    rw [h2, hsum] at h1
    omega
  have hp3 : (fib p).card = 3 := by
    have hpg := hge3' p; have hqg := hge3' q
    have hpqsum : (fib p).card + (fib q).card = 6 := by omega
    omega
  have hq3 : (fib q).card = 3 := by
    have hpg := hge3' p; have hqg := hge3' q
    have hpqsum : (fib p).card + (fib q).card = 6 := by omega
    omega
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hdom2_p : ∀ v ∈ fib p, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib p) hp3 (hzF p) (hclosed p) v hv
  have hdom2_q : ∀ v ∈ fib q, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib q) hq3 (hzF q) (hclosed q) v hv
  by_contra hno; push_neg at hno
  have hp_z : ∀ v ∈ fib p, G.Adj z v := fun v hv => by
    have h12 := hdom2_p v hv
    rcases h12 with h1 | h2
    · have hn2 : ¬ G.Adj v s2 := hno v ⟨p, hv⟩ h1
      exact (delZ_s4_single_z3 G z hrest s1 s2 S hS_eq (fib p) hp3 (hzF p) (hclosed p) v hv h1 hn2).symm
    · have hn1 : ¬ G.Adj v s1 := fun h1 => (hno v ⟨p, hv⟩ h1) h2
      exact (delZ_s4_single_z3' G z hrest s1 s2 S hS_eq (fib p) hp3 (hzF p) (hclosed p) v hv h2 hn1).symm
  have hq_z : ∀ v ∈ fib q, G.Adj z v := fun v hv => by
    have h12 := hdom2_q v hv
    rcases h12 with h1 | h2
    · have hn2 : ¬ G.Adj v s2 := hno v ⟨q, hv⟩ h1
      exact (delZ_s4_single_z3 G z hrest s1 s2 S hS_eq (fib q) hq3 (hzF q) (hclosed q) v hv h1 hn2).symm
    · have hn1 : ¬ G.Adj v s1 := fun h1 => (hno v ⟨q, hv⟩ h1) h2
      exact (delZ_s4_single_z3' G z hrest s1 s2 S hS_eq (fib q) hq3 (hzF q) (hclosed q) v hv h2 hn1).symm
  have hsub : (fib p ∪ fib q) ⊆ G.neighborFinset z := fun w hw => by
    rcases mem_union.mp hw with hp' | hq'
    · exact (G.mem_neighborFinset z w).mpr (hp_z w hp')
    · exact (G.mem_neighborFinset z w).mpr (hq_z w hq')
  have hcard : (fib p ∪ fib q).card = 6 := by
    rw [Finset.card_union_of_disjoint (hfib_disj p q hpq)]
    rw [hp3, hq3]
  have hle := card_le_card hsub
  rw [hcard, G.card_neighborFinset_eq_degree] at hle
  omega

/-- `k = 2, n = 14`, multiset `(3,3,5)`, `¬ s₁ ~ s₂` with `z` *near* `{d, s₁, s₂}`
(`z ~ d ∨ z ~ s₁ ∨ z ~ s₂` or `z` has a good neighbor). `D = {g, z, s₂, s₁, d}` or
`D = {g, s₂, s₁, d, w, z}` is a CDS of size `≤ 6 ≤ 14 − 8`. -/
theorem delZ_s4_k2_n14_335_nots12_zconn_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn14 : Fintype.card V = 14)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hge3 : ∀ i : Fin 3, 3 ≤ (delZ_s4_cutFiber z S f i).card)
    (hi5 : ∃ i : Fin 3, (delZ_s4_cutFiber z S f i).card = 5)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V))
    (d : V) (hd1 : G.Adj d s1) (hd2 : G.Adj d s2)
    (hz_near : G.Adj z d ∨ G.Adj z s1 ∨ G.Adj z s2 ∨ (∃ w : V, G.Adj z w ∧ (G.Adj w s1 ∨ G.Adj w s2))) : False := by
  classical
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hs1z : s1 ≠ z := fun h => hzS (h ▸ hs1S)
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hsum : ∑ i : Fin 3, (fib i).card = 11 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h11 : Fintype.card V - 1 - S.card = 11 := by omega
    simpa [fib] using h.trans h11
  have hcds : ∀ (D : Finset V), D.card ≤ 6 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  obtain ⟨i5, hi5_5⟩ := hi5
  have hi5_5' : (fib i5).card = 5 := by simpa [fib] using hi5_5
  have hge3' : ∀ i : Fin 3, 3 ≤ (fib i).card := fun i => by simpa [fib] using hge3 i
  have herase5_card : (Finset.univ.erase i5).card = 2 := by
    rw [Finset.card_erase_of_mem (mem_univ i5), card_univ, Fintype.card_fin]
  obtain ⟨p, q, hpq, herase5_eq⟩ := Finset.card_eq_two.mp herase5_card
  have hsum5 : (fib i5).card + (fib p).card + (fib q).card = 11 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i5)
    rw [herase5_eq] at h1
    have h2 : ∑ t ∈ ({p, q} : Finset (Fin 3)), (fib t).card = (fib p).card + (fib q).card := by
      rw [Finset.sum_insert (by rw [Finset.mem_singleton]; exact hpq)]
      simp
    rw [h2, hsum] at h1
    omega
  have hp3 : (fib p).card = 3 := by
    have hpg := hge3' p; have hqg := hge3' q
    have hpqsum : (fib p).card + (fib q).card = 6 := by omega
    omega
  have hq3 : (fib q).card = 3 := by
    have hpg := hge3' p; have hqg := hge3' q
    have hpqsum : (fib p).card + (fib q).card = 6 := by omega
    omega
  have hi5_le5 : (fib i5).card ≤ 5 := by omega
  have hdom2_p : ∀ v ∈ fib p, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib p) hp3 (hzF p) (hclosed p) v hv
  have hdom2_q : ∀ v ∈ fib q, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib q) hq3 (hzF q) (hclosed q) v hv
  have hi5n : (fib i5).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib i5).card)
  obtain ⟨x, hx⟩ := hi5n
  obtain ⟨g, hg, b', hb', hgb'⟩ := delZ_s4_exists_edge_leaving G hConn (fib i5) hx (hzF i5)
  have hgood_g : G.Adj g s1 ∨ G.Adj g s2 ∨ G.Adj g z := by
    have hc := hclosed i5 g hg b' hgb'
    rcases hc with hF | hS | hz
    · exact False.elim (hb' hF)
    · rw [hS_eq] at hS
      rcases Finset.mem_insert.mp hS with h1 | h2
      · exact Or.inl (h1 ▸ hgb')
      · have h2' : b' = s2 := Finset.mem_singleton.mp h2
        exact Or.inr (Or.inl (h2' ▸ hgb'))
    · exact Or.inr (Or.inr (hz ▸ hgb'))
  by_cases hzd : G.Adj z d ∨ G.Adj z s1 ∨ G.Adj z s2
  · let D : Finset V := insert g (insert z (insert s2 (insert s1 ({d} : Finset V))))
    have hD_card : D.card ≤ 6 := by
      dsimp only [D]
      have c1 := card_insert_le g (insert z (insert s2 (insert s1 ({d} : Finset V))))
      have c2 := card_insert_le z (insert s2 (insert s1 ({d} : Finset V)))
      have c3 := card_insert_le s2 (insert s1 ({d} : Finset V))
      have c4 := card_insert_le s1 ({d} : Finset V)
      rw [card_singleton] at c4; omega
    have hD_conn : IsConnectedSet G D := by
      have h0 : IsConnectedSet G ({d} : Finset V) := isConnectedSet_singleton G d
      have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self d) hd1.symm
      have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self d)) hd2.symm
      rcases hzd with hzd' | hzs1 | hzs2
      · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self d))) hzd'
        rcases hgood_g with hgs1 | hgs2 | hgz
        · exact isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 ({d} : Finset V)))) hgs1
        · exact isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_self s2 (insert s1 ({d} : Finset V)))) hgs2
        · exact isConnectedSet_insert_of_adj G h3 (mem_insert_self z (insert s2 (insert s1 ({d} : Finset V)))) hgz
      · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_self s1 ({d} : Finset V))) hzs1
        rcases hgood_g with hgs1 | hgs2 | hgz
        · exact isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 ({d} : Finset V)))) hgs1
        · exact isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_self s2 (insert s1 ({d} : Finset V)))) hgs2
        · exact isConnectedSet_insert_of_adj G h3 (mem_insert_self z (insert s2 (insert s1 ({d} : Finset V)))) hgz
      · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self s2 (insert s1 ({d} : Finset V))) hzs2
        rcases hgood_g with hgs1 | hgs2 | hgz
        · exact isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 ({d} : Finset V)))) hgs1
        · exact isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_self s2 (insert s1 ({d} : Finset V)))) hgs2
        · exact isConnectedSet_insert_of_adj G h3 (mem_insert_self z (insert s2 (insert s1 ({d} : Finset V)))) hgz
    have hD_dom : IsDomSet G D := by
      intro v
      by_cases hvd : v = d
      · exact ⟨d, by simp [D], by rw [hvd]; exact mem_insert_self d (G.neighborFinset d)⟩
      · by_cases hv1 : v = s1
        · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
        · by_cases hv2 : v = s2
          · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
          · by_cases hvz : v = z
            · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
            · by_cases hvg : v = g
              · exact ⟨g, by simp [D], by rw [hvg]; exact mem_insert_self g (G.neighborFinset g)⟩
              · have hvS : v ∉ S := by
                  intro h
                  rw [hS_eq] at h
                  rcases Finset.mem_insert.mp h with rfl | hx2
                  · exact hv1 rfl
                  · exact hv2 (Finset.mem_singleton.mp hx2)
                have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                let t : Fin 3 := f ⟨v, hvn⟩
                have hvt : v ∈ fib t := by
                  dsimp only [fib, delZ_s4_cutFiber]
                  refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                by_cases ht0 : t = i5
                · have hvi5 : v ∈ fib i5 := ht0 ▸ hvt
                  have hdom : G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v g := by
                    by_contra hmiss; push Not at hmiss
                    have hvg' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib i5) hi5_le5 (hzF i5) (hclosed i5) v g hvi5 hg hvg hmiss.2.1 hmiss.2.2.1 hmiss.1
                    exact hmiss.2.2.2 hvg'
                  rcases hdom with hvz' | hvs1 | hvs2 | hvg'
                  · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                  · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                  · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                  · exact ⟨g, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hvg')⟩
                · have htpq : t = p ∨ t = q := by
                    have hter : t ∈ Finset.univ.erase i5 := Finset.mem_erase.mpr ⟨ht0, mem_univ t⟩
                    rw [herase5_eq] at hter
                    rw [mem_insert, mem_singleton] at hter
                    exact hter
                  rcases htpq with htp | htq
                  · rcases hdom2_p v (htp ▸ hvt) with hvs1 | hvs2
                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                    · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                  · rcases hdom2_q v (htq ▸ hvt) with hvs1 | hvs2
                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                    · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
    exact hcds D (by omega) hD_conn hD_dom
  · have hzd_neg : ¬ G.Adj z d ∧ ¬ G.Adj z s1 ∧ ¬ G.Adj z s2 := by simpa [not_or] using hzd
    have hw_ex : ∃ w : V, G.Adj z w ∧ (G.Adj w s1 ∨ G.Adj w s2) := by
      rcases hz_near with hzd' | hzs1 | hzs2 | hw
      · exact False.elim (hzd_neg.1 hzd')
      · exact False.elim (hzd_neg.2.1 hzs1)
      · exact False.elim (hzd_neg.2.2 hzs2)
      · exact hw
    obtain ⟨w, hzw, hw⟩ := hw_ex
    let D : Finset V := insert g (insert s2 (insert s1 (insert d (insert w ({z} : Finset V)))))
    have hD_card : D.card ≤ 6 := by
      dsimp only [D]
      have c1 := card_insert_le g (insert s2 (insert s1 (insert d (insert w ({z} : Finset V)))))
      have c2 := card_insert_le s2 (insert s1 (insert d (insert w ({z} : Finset V))))
      have c3 := card_insert_le s1 (insert d (insert w ({z} : Finset V)))
      have c4 := card_insert_le d (insert w ({z} : Finset V))
      have c5 := card_insert_le w ({z} : Finset V)
      rw [card_singleton] at c5; omega
    have hD_conn : IsConnectedSet G D := by
      have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
      have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzw.symm
      rcases hw with hw1 | hw2
      · have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hw1.symm
        have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self s1 (insert w ({z} : Finset V))) hd1
        rw [← Finset.insert_comm s1 d (insert w ({z} : Finset V))] at h3
        have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_self d (insert w ({z} : Finset V)))) hd2.symm
        rcases hgood_g with hgs1 | hgs2 | hgz
        · exact isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_self s1 (insert d (insert w ({z} : Finset V))))) hgs1
        · exact isConnectedSet_insert_of_adj G h4 (mem_insert_self s2 (insert s1 (insert d (insert w ({z} : Finset V))))) hgs2
        · exact isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))))) hgz
      · have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hw2.symm
        have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self s2 (insert w ({z} : Finset V))) hd2
        rw [← Finset.insert_comm s2 d (insert w ({z} : Finset V))] at h3
        have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_self d (insert w ({z} : Finset V)))) hd1.symm
        rw [Finset.insert_comm s1 s2 (insert d (insert w ({z} : Finset V)))] at h4
        rcases hgood_g with hgs1 | hgs2 | hgz
        · exact isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_self s1 (insert d (insert w ({z} : Finset V))))) hgs1
        · exact isConnectedSet_insert_of_adj G h4 (mem_insert_self s2 (insert s1 (insert d (insert w ({z} : Finset V))))) hgs2
        · exact isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))))) hgz
    have hD_dom : IsDomSet G D := by
      intro v
      by_cases hvz : v = z
      · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
      · by_cases hvw : v = w
        · exact ⟨w, by simp [D], by rw [hvw]; exact mem_insert_self w (G.neighborFinset w)⟩
        · by_cases hvd : v = d
          · exact ⟨d, by simp [D], by rw [hvd]; exact mem_insert_self d (G.neighborFinset d)⟩
          · by_cases hv1 : v = s1
            · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
            · by_cases hv2 : v = s2
              · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
              · by_cases hvg : v = g
                · exact ⟨g, by simp [D], by rw [hvg]; exact mem_insert_self g (G.neighborFinset g)⟩
                · have hvS : v ∉ S := by
                    intro h
                    rw [hS_eq] at h
                    rcases Finset.mem_insert.mp h with rfl | hx2
                    · exact hv1 rfl
                    · exact hv2 (Finset.mem_singleton.mp hx2)
                  have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                  let t : Fin 3 := f ⟨v, hvn⟩
                  have hvt : v ∈ fib t := by
                    dsimp only [fib, delZ_s4_cutFiber]
                    refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                  by_cases ht0 : t = i5
                  · have hvi5 : v ∈ fib i5 := ht0 ▸ hvt
                    have hdom : G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v g := by
                      by_contra hmiss; push Not at hmiss
                      have hvg' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib i5) hi5_le5 (hzF i5) (hclosed i5) v g hvi5 hg hvg hmiss.2.1 hmiss.2.2.1 hmiss.1
                      exact hmiss.2.2.2 hvg'
                    rcases hdom with hvz' | hvs1 | hvs2 | hvg'
                    · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                    · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                    · exact ⟨g, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hvg')⟩
                  · have htpq : t = p ∨ t = q := by
                      have hter : t ∈ Finset.univ.erase i5 := Finset.mem_erase.mpr ⟨ht0, mem_univ t⟩
                      rw [herase5_eq] at hter
                      rw [mem_insert, mem_singleton] at hter
                      exact hter
                    rcases htpq with htp | htq
                    · rcases hdom2_p v (htp ▸ hvt) with hvs1 | hvs2
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                    · rcases hdom2_q v (htq ▸ hvt) with hvs1 | hvs2
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
    exact hcds D (by omega) hD_conn hD_dom

/-- `k = 2`, `n = 14`, multiset `(3,3,5)`, `¬ s₁ ~ s₂` with `z` **far** from `{d, s₁, s₂}`
and **no good neighbor**. Every neighbor of `z` lies in the size-5 fiber `i5`; a good vertex
`g₂ ∈ i5` (adjacent to `s₁` or `s₂`) exists. With `u` a neighbor of `z`: if `u ~ g₂` then
`{d, s₁, g₂, u, z}` is a CDS (size 5); otherwise a connector `x` (adjacent to `s₁`/`g₂` or
`s₂`/`g₂`) exists by the `deg g₂ ≥ 4` contradiction, giving `{d, s₁, g₂, x, u, z}` (size 6). -/
theorem delZ_s4_k2_n14_335_nots12_nogood_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn14 : Fintype.card V = 14)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hge3 : ∀ i : Fin 3, 3 ≤ (delZ_s4_cutFiber z S f i).card)
    (hi5 : ∃ i : Fin 3, (delZ_s4_cutFiber z S f i).card = 5)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V))
    (d : V) (hd1 : G.Adj d s1) (hd2 : G.Adj d s2)
    (hz_far : ¬ G.Adj z d ∧ ¬ G.Adj z s1 ∧ ¬ G.Adj z s2)
    (hz_nogood : ∀ w : V, G.Adj z w → ¬ (G.Adj w s1 ∨ G.Adj w s2)) : False := by
  classical
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hs1z : s1 ≠ z := fun h => hzS (h ▸ hs1S)
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hsum : ∑ i : Fin 3, (fib i).card = 11 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h11 : Fintype.card V - 1 - S.card = 11 := by omega
    simpa [fib] using h.trans h11
  have hcds : ∀ (D : Finset V), D.card ≤ 6 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hs2F : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S
  obtain ⟨i5, hi5_5⟩ := hi5
  have hi5_5' : (fib i5).card = 5 := by simpa [fib] using hi5_5
  have hge3' : ∀ i : Fin 3, 3 ≤ (fib i).card := fun i => by simpa [fib] using hge3 i
  have herase5_card : (Finset.univ.erase i5).card = 2 := by
    rw [Finset.card_erase_of_mem (mem_univ i5), card_univ, Fintype.card_fin]
  obtain ⟨p, q, hpq, herase5_eq⟩ := Finset.card_eq_two.mp herase5_card
  have hsum5 : (fib i5).card + (fib p).card + (fib q).card = 11 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i5)
    rw [herase5_eq] at h1
    have h2 : ∑ t ∈ ({p, q} : Finset (Fin 3)), (fib t).card = (fib p).card + (fib q).card := by
      rw [Finset.sum_insert (by rw [Finset.mem_singleton]; exact hpq)]
      simp
    rw [h2, hsum] at h1
    omega
  have hp3 : (fib p).card = 3 := by
    have hpg := hge3' p; have hqg := hge3' q
    have hpqsum : (fib p).card + (fib q).card = 6 := by omega
    omega
  have hq3 : (fib q).card = 3 := by
    have hpg := hge3' p; have hqg := hge3' q
    have hpqsum : (fib p).card + (fib q).card = 6 := by omega
    omega
  have hi5_le5 : (fib i5).card ≤ 5 := by omega
  have hdom2_p : ∀ v ∈ fib p, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib p) hp3 (hzF p) (hclosed p) v hv
  have hdom2_q : ∀ v ∈ fib q, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib q) hq3 (hzF q) (hclosed q) v hv
  have hdom3_p_s1z : ∀ v ∈ fib p, G.Adj v s1 ∨ G.Adj v z := fun v hv => by
    have h12 := hdom2_p v hv
    rcases h12 with h1 | h2
    · exact Or.inl h1
    · by_cases h1' : G.Adj v s1
      · exact Or.inl h1'
      · exact Or.inr (delZ_s4_single_z3' G z hrest s1 s2 S hS_eq (fib p) hp3 (hzF p) (hclosed p) v hv h2 h1')
  have hdom3_p_s2z : ∀ v ∈ fib p, G.Adj v s2 ∨ G.Adj v z := fun v hv => by
    have h12 := hdom2_p v hv
    rcases h12 with h1 | h2
    · by_cases h2' : G.Adj v s2
      · exact Or.inl h2'
      · exact Or.inr (delZ_s4_single_z3 G z hrest s1 s2 S hS_eq (fib p) hp3 (hzF p) (hclosed p) v hv h1 h2')
    · exact Or.inl h2
  have hdom3_q_s1z : ∀ v ∈ fib q, G.Adj v s1 ∨ G.Adj v z := fun v hv => by
    have h12 := hdom2_q v hv
    rcases h12 with h1 | h2
    · exact Or.inl h1
    · by_cases h1' : G.Adj v s1
      · exact Or.inl h1'
      · exact Or.inr (delZ_s4_single_z3' G z hrest s1 s2 S hS_eq (fib q) hq3 (hzF q) (hclosed q) v hv h2 h1')
  have hdom3_q_s2z : ∀ v ∈ fib q, G.Adj v s2 ∨ G.Adj v z := fun v hv => by
    have h12 := hdom2_q v hv
    rcases h12 with h1 | h2
    · by_cases h2' : G.Adj v s2
      · exact Or.inl h2'
      · exact Or.inr (delZ_s4_single_z3 G z hrest s1 s2 S hS_eq (fib q) hq3 (hzF q) (hclosed q) v hv h1 h2')
    · exact Or.inl h2
  have hz_nbr_i5 : ∀ w : V, G.Adj z w → w ∈ fib i5 := fun w hzw => by
    have hw_bad : ¬ G.Adj w s1 ∧ ¬ G.Adj w s2 := by simpa [not_or] using hz_nogood w hzw
    have hwz : w ≠ z := hzw.ne.symm
    have hwS : w ∉ S := by
      intro h; rw [hS_eq] at h
      rcases Finset.mem_insert.mp h with h1 | h2
      · exact hz_far.2.1 (h1 ▸ hzw)
      · have h2' : w = s2 := Finset.mem_singleton.mp h2
        exact hz_far.2.2 (h2' ▸ hzw)
    have hwn : w ≠ z ∧ w ∉ S := ⟨hwz, hwS⟩
    let iw : Fin 3 := f ⟨w, hwn⟩
    have hwi : w ∈ fib iw := by
      dsimp only [fib, delZ_s4_cutFiber]; refine mem_filter.mpr ⟨mem_univ w, ⟨hwn, rfl⟩⟩
    by_cases hiw5 : iw = i5
    · exact hiw5 ▸ hwi
    · have htpq : iw = p ∨ iw = q := by
        have hter : iw ∈ Finset.univ.erase i5 := Finset.mem_erase.mpr ⟨hiw5, mem_univ iw⟩
        rw [herase5_eq] at hter
        rw [mem_insert, mem_singleton] at hter
        exact hter
      rcases htpq with htp | htq
      · have h12 := hdom2_p w (htp ▸ hwi)
        rcases h12 with h1 | h2
        · exact False.elim (hw_bad.1 h1)
        · exact False.elim (hw_bad.2 h2)
      · have h12 := hdom2_q w (htq ▸ hwi)
        rcases h12 with h1 | h2
        · exact False.elim (hw_bad.1 h1)
        · exact False.elim (hw_bad.2 h2)
  have hgood_i5 : ∃ g ∈ fib i5, G.Adj g s1 ∨ G.Adj g s2 := by
    by_contra hno; push_neg at hno
    have hclosed_zF5 : ∀ v ∈ insert z (fib i5), ∀ w, G.Adj v w → w ∈ insert z (fib i5) := by
      intro v hv w hadj
      rw [mem_insert] at hv
      rcases hv with hvz | hvF
      · exact mem_insert_of_mem (hz_nbr_i5 w (hvz ▸ hadj))
      · have hvb : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 := hno v hvF
        have hc := hclosed i5 v hvF w hadj
        rcases hc with hF | hS | hz
        · exact mem_insert_of_mem hF
        · rw [hS_eq] at hS
          rcases Finset.mem_insert.mp hS with h1 | h2
          · exact False.elim (hvb.1 (h1 ▸ hadj))
          · have h2' : w = s2 := Finset.mem_singleton.mp h2
            exact False.elim (hvb.2 (h2' ▸ hadj))
        · exact hz ▸ mem_insert_self z (fib i5)
    have hx2 := delZ_s4_exists_edge_leaving G hConn (insert z (fib i5) : Finset V)
      (by simp : z ∈ insert z (fib i5))
      (by simp [hs1z, hs1F i5] : s1 ∉ insert z (fib i5))
    obtain ⟨a, ha, b2, hb2, hab2⟩ := hx2
    exact hb2 (hclosed_zF5 a ha b2 hab2)
  obtain ⟨g2, hgi5, hggood⟩ := hgood_i5
  have hz_has_nbr : ∃ w : V, G.Adj z w := by
    obtain ⟨p0⟩ := hConn z s1
    cases p0 with
    | nil => exact absurd rfl hs1z.symm
    | cons hzw _ => exact ⟨_, hzw⟩
  obtain ⟨u, hzu⟩ := hz_has_nbr
  have huz : u ≠ z := hzu.ne.symm
  have hu_bad : ¬ G.Adj u s1 ∧ ¬ G.Adj u s2 := by simpa [not_or] using hz_nogood u hzu
  have hui5 : u ∈ fib i5 := hz_nbr_i5 u hzu
  have hug2_ne : u ≠ g2 := by
    rcases hggood with hgs1 | hgs2
    · exact fun h => hu_bad.1 (h ▸ hgs1)
    · exact fun h => hu_bad.2 (h ▸ hgs2)
  rcases hggood with hgs1 | hgs2
  · -- `g2 ~ s1`.
    have hgz2 : ¬ G.Adj g2 z := fun h => hz_nogood g2 h.symm (Or.inl hgs1)
    by_cases hug : G.Adj u g2
    · -- `D = {d, s1, g2, u, z}`.
      let D : Finset V := insert d (insert s1 (insert g2 (insert u ({z} : Finset V))))
      have hD_card : D.card ≤ 6 := by
        dsimp only [D]
        have c1 := card_insert_le d (insert s1 (insert g2 (insert u ({z} : Finset V))))
        have c2 := card_insert_le s1 (insert g2 (insert u ({z} : Finset V)))
        have c3 := card_insert_le g2 (insert u ({z} : Finset V))
        have c4 := card_insert_le u ({z} : Finset V)
        rw [card_singleton] at c4; omega
      have hD_conn : IsConnectedSet G D := by
        have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
        have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzu.symm
        have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self u ({z} : Finset V)) hug.symm
        have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self g2 (insert u ({z} : Finset V))) hgs1.symm
        exact isConnectedSet_insert_of_adj G h3 (mem_insert_self s1 (insert g2 (insert u ({z} : Finset V)))) hd1
      have hD_dom : IsDomSet G D := by
        intro v
        by_cases hvz : v = z
        · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
        · by_cases hvu : v = u
          · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u (G.neighborFinset u)⟩
          · by_cases hvg2 : v = g2
            · exact ⟨g2, by simp [D], by rw [hvg2]; exact mem_insert_self g2 (G.neighborFinset g2)⟩
            · by_cases hvd : v = d
              · exact ⟨d, by simp [D], by rw [hvd]; exact mem_insert_self d (G.neighborFinset d)⟩
              · by_cases hv1 : v = s1
                · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
                · by_cases hv2 : v = s2
                  · exact ⟨d, by simp [D], by rw [hv2]; exact mem_insert_of_mem ((G.mem_neighborFinset s2 d).mpr hd2.symm)⟩
                  · have hvS : v ∉ S := by
                      intro h
                      rw [hS_eq] at h
                      rcases Finset.mem_insert.mp h with rfl | hx2
                      · exact hv1 rfl
                      · exact hv2 (Finset.mem_singleton.mp hx2)
                    have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                    let t : Fin 3 := f ⟨v, hvn⟩
                    have hvt : v ∈ fib t := by
                      dsimp only [fib, delZ_s4_cutFiber]
                      refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                    by_cases ht0 : t = i5
                    · have hvi5 : v ∈ fib i5 := ht0 ▸ hvt
                      by_cases hvu' : v = u
                      · exact ⟨u, by simp [D], by rw [hvu']; exact mem_insert_self u (G.neighborFinset u)⟩
                      · by_cases hvg2' : v = g2
                        · exact ⟨g2, by simp [D], by rw [hvg2']; exact mem_insert_self g2 (G.neighborFinset g2)⟩
                        · by_cases hvd' : v = d
                          · exact ⟨d, by simp [D], by rw [hvd']; exact mem_insert_self d (G.neighborFinset d)⟩
                          · by_cases hvz' : G.Adj v z
                            · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                            · by_cases hvs1 : G.Adj v s1
                              · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                              · by_cases hvg2'' : G.Adj v g2
                                · exact ⟨g2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g2).mpr hvg2'')⟩
                                · have hvs2 : G.Adj v s2 := by
                                    by_contra hn2
                                    have hvg2''' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib i5) hi5_le5 (hzF i5) (hclosed i5) v g2 hvi5 hgi5 hvg2' hvs1 hn2 hvz'
                                    exact hvg2'' hvg2'''
                                  have hvu'' := delZ_s4_size5_vs2_conn G z hrest s1 s2 S hS_eq (fib i5) hi5_le5 (hzF i5) (hclosed i5) v u g2 hvi5 hui5 hgi5 hvu' hvg2' hug2_ne hvs2 hvs1 hvz' hvg2''
                                  exact ⟨u, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hvu'')⟩
                    · have htpq : t = p ∨ t = q := by
                        have hter : t ∈ Finset.univ.erase i5 := Finset.mem_erase.mpr ⟨ht0, mem_univ t⟩
                        rw [herase5_eq] at hter
                        rw [mem_insert, mem_singleton] at hter
                        exact hter
                      rcases htpq with htp | htq
                      · rcases hdom3_p_s1z v (htp ▸ hvt) with hvs1 | hvz'
                        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                        · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                      · rcases hdom3_q_s1z v (htq ▸ hvt) with hvs1 | hvz'
                        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                        · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
      exact hcds D (by omega) hD_conn hD_dom
    · -- connector `x`; `D = {d, s1, g2, x, u, z}`.
      obtain ⟨x, hxi5, hux, hxgood⟩ := delZ_s4_size5_connector_s1 G z hrest s1 s2 S hS_eq (fib i5) hi5_5' (hzF i5) (hclosed i5) u g2 hui5 hgi5 hug hzu.symm hu_bad.1 hu_bad.2 hgs1 hgz2
      let D : Finset V := insert d (insert s1 (insert g2 (insert x (insert u ({z} : Finset V)))))
      have hD_card : D.card ≤ 6 := by
        dsimp only [D]
        have c1 := card_insert_le d (insert s1 (insert g2 (insert x (insert u ({z} : Finset V)))))
        have c2 := card_insert_le s1 (insert g2 (insert x (insert u ({z} : Finset V))))
        have c3 := card_insert_le g2 (insert x (insert u ({z} : Finset V)))
        have c4 := card_insert_le x (insert u ({z} : Finset V))
        have c5 := card_insert_le u ({z} : Finset V)
        rw [card_singleton] at c5; omega
      have hD_conn : IsConnectedSet G D := by
        have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
        have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzu.symm
        have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self u ({z} : Finset V)) hux.symm
        rcases hxgood with hxs1 | hxg2'
        · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self x (insert u ({z} : Finset V))) hxs1.symm
          have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self s1 (insert x (insert u ({z} : Finset V)))) hgs1
          rw [← Finset.insert_comm s1 g2 (insert x (insert u ({z} : Finset V)))] at h4
          exact isConnectedSet_insert_of_adj G h4 (mem_insert_self s1 (insert g2 (insert x (insert u ({z} : Finset V))))) hd1
        · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self x (insert u ({z} : Finset V))) hxg2'.symm
          have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self g2 (insert x (insert u ({z} : Finset V)))) hgs1.symm
          exact isConnectedSet_insert_of_adj G h4 (mem_insert_self s1 (insert g2 (insert x (insert u ({z} : Finset V))))) hd1
      have hD_dom : IsDomSet G D := by
        intro v
        by_cases hvz : v = z
        · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
        · by_cases hvu : v = u
          · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u (G.neighborFinset u)⟩
          · by_cases hvx : v = x
            · exact ⟨x, by simp [D], by rw [hvx]; exact mem_insert_self x (G.neighborFinset x)⟩
            · by_cases hvg2 : v = g2
              · exact ⟨g2, by simp [D], by rw [hvg2]; exact mem_insert_self g2 (G.neighborFinset g2)⟩
              · by_cases hvd : v = d
                · exact ⟨d, by simp [D], by rw [hvd]; exact mem_insert_self d (G.neighborFinset d)⟩
                · by_cases hv1 : v = s1
                  · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
                  · by_cases hv2 : v = s2
                    · exact ⟨d, by simp [D], by rw [hv2]; exact mem_insert_of_mem ((G.mem_neighborFinset s2 d).mpr hd2.symm)⟩
                    · have hvS : v ∉ S := by
                        intro h
                        rw [hS_eq] at h
                        rcases Finset.mem_insert.mp h with rfl | hx2
                        · exact hv1 rfl
                        · exact hv2 (Finset.mem_singleton.mp hx2)
                      have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                      let t : Fin 3 := f ⟨v, hvn⟩
                      have hvt : v ∈ fib t := by
                        dsimp only [fib, delZ_s4_cutFiber]
                        refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                      by_cases ht0 : t = i5
                      · have hvi5 : v ∈ fib i5 := ht0 ▸ hvt
                        by_cases hvu' : v = u
                        · exact ⟨u, by simp [D], by rw [hvu']; exact mem_insert_self u (G.neighborFinset u)⟩
                        · by_cases hvg2' : v = g2
                          · exact ⟨g2, by simp [D], by rw [hvg2']; exact mem_insert_self g2 (G.neighborFinset g2)⟩
                          · by_cases hvd' : v = d
                            · exact ⟨d, by simp [D], by rw [hvd']; exact mem_insert_self d (G.neighborFinset d)⟩
                            · by_cases hvz' : G.Adj v z
                              · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                              · by_cases hvs1 : G.Adj v s1
                                · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                                · by_cases hvg2'' : G.Adj v g2
                                  · exact ⟨g2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g2).mpr hvg2'')⟩
                                  · have hvs2 : G.Adj v s2 := by
                                      by_contra hn2
                                      have hvg2''' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib i5) hi5_le5 (hzF i5) (hclosed i5) v g2 hvi5 hgi5 hvg2' hvs1 hn2 hvz'
                                      exact hvg2'' hvg2'''
                                    have hvu'' := delZ_s4_size5_vs2_conn G z hrest s1 s2 S hS_eq (fib i5) hi5_le5 (hzF i5) (hclosed i5) v u g2 hvi5 hui5 hgi5 hvu' hvg2' hug2_ne hvs2 hvs1 hvz' hvg2''
                                    exact ⟨u, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hvu'')⟩
                      · have htpq : t = p ∨ t = q := by
                          have hter : t ∈ Finset.univ.erase i5 := Finset.mem_erase.mpr ⟨ht0, mem_univ t⟩
                          rw [herase5_eq] at hter
                          rw [mem_insert, mem_singleton] at hter
                          exact hter
                        rcases htpq with htp | htq
                        · rcases hdom3_p_s1z v (htp ▸ hvt) with hvs1 | hvz'
                          · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                          · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                        · rcases hdom3_q_s1z v (htq ▸ hvt) with hvs1 | hvz'
                          · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                          · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
      exact hcds D (by omega) hD_conn hD_dom
  · -- `g2 ~ s2`.
    have hgz2 : ¬ G.Adj g2 z := fun h => hz_nogood g2 h.symm (Or.inr hgs2)
    by_cases hug : G.Adj u g2
    · -- `D = {d, s2, g2, u, z}`.
      let D : Finset V := insert d (insert s2 (insert g2 (insert u ({z} : Finset V))))
      have hD_card : D.card ≤ 6 := by
        dsimp only [D]
        have c1 := card_insert_le d (insert s2 (insert g2 (insert u ({z} : Finset V))))
        have c2 := card_insert_le s2 (insert g2 (insert u ({z} : Finset V)))
        have c3 := card_insert_le g2 (insert u ({z} : Finset V))
        have c4 := card_insert_le u ({z} : Finset V)
        rw [card_singleton] at c4; omega
      have hD_conn : IsConnectedSet G D := by
        have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
        have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzu.symm
        have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self u ({z} : Finset V)) hug.symm
        have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self g2 (insert u ({z} : Finset V))) hgs2.symm
        exact isConnectedSet_insert_of_adj G h3 (mem_insert_self s2 (insert g2 (insert u ({z} : Finset V)))) hd2
      have hD_dom : IsDomSet G D := by
        intro v
        by_cases hvz : v = z
        · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
        · by_cases hvu : v = u
          · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u (G.neighborFinset u)⟩
          · by_cases hvg2 : v = g2
            · exact ⟨g2, by simp [D], by rw [hvg2]; exact mem_insert_self g2 (G.neighborFinset g2)⟩
            · by_cases hvd : v = d
              · exact ⟨d, by simp [D], by rw [hvd]; exact mem_insert_self d (G.neighborFinset d)⟩
              · by_cases hv2 : v = s2
                · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
                · by_cases hv1 : v = s1
                  · exact ⟨d, by simp [D], by rw [hv1]; exact mem_insert_of_mem ((G.mem_neighborFinset s1 d).mpr hd1.symm)⟩
                  · have hvS : v ∉ S := by
                      intro h
                      rw [hS_eq] at h
                      rcases Finset.mem_insert.mp h with rfl | hx2
                      · exact hv1 rfl
                      · exact hv2 (Finset.mem_singleton.mp hx2)
                    have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                    let t : Fin 3 := f ⟨v, hvn⟩
                    have hvt : v ∈ fib t := by
                      dsimp only [fib, delZ_s4_cutFiber]
                      refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                    by_cases ht0 : t = i5
                    · have hvi5 : v ∈ fib i5 := ht0 ▸ hvt
                      by_cases hvu' : v = u
                      · exact ⟨u, by simp [D], by rw [hvu']; exact mem_insert_self u (G.neighborFinset u)⟩
                      · by_cases hvg2' : v = g2
                        · exact ⟨g2, by simp [D], by rw [hvg2']; exact mem_insert_self g2 (G.neighborFinset g2)⟩
                        · by_cases hvd' : v = d
                          · exact ⟨d, by simp [D], by rw [hvd']; exact mem_insert_self d (G.neighborFinset d)⟩
                          · by_cases hvz' : G.Adj v z
                            · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                            · by_cases hvs2 : G.Adj v s2
                              · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                              · by_cases hvg2'' : G.Adj v g2
                                · exact ⟨g2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g2).mpr hvg2'')⟩
                                · have hvs1 : G.Adj v s1 := by
                                    by_contra hn1
                                    have hvg2''' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib i5) hi5_le5 (hzF i5) (hclosed i5) v g2 hvi5 hgi5 hvg2' hn1 hvs2 hvz'
                                    exact hvg2'' hvg2'''
                                  have hvu'' := delZ_s4_size5_vs1_conn G z hrest s1 s2 S hS_eq (fib i5) hi5_le5 (hzF i5) (hclosed i5) v u g2 hvi5 hui5 hgi5 hvu' hvg2' hug2_ne hvs1 hvs2 hvz' hvg2''
                                  exact ⟨u, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hvu'')⟩
                    · have htpq : t = p ∨ t = q := by
                        have hter : t ∈ Finset.univ.erase i5 := Finset.mem_erase.mpr ⟨ht0, mem_univ t⟩
                        rw [herase5_eq] at hter
                        rw [mem_insert, mem_singleton] at hter
                        exact hter
                      rcases htpq with htp | htq
                      · rcases hdom3_p_s2z v (htp ▸ hvt) with hvs2 | hvz'
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                        · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                      · rcases hdom3_q_s2z v (htq ▸ hvt) with hvs2 | hvz'
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                        · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
      exact hcds D (by omega) hD_conn hD_dom
    · -- connector `x`; `D = {d, s2, g2, x, u, z}`.
      obtain ⟨x, hxi5, hux, hxgood⟩ := delZ_s4_size5_connector_s2 G z hrest s1 s2 S hS_eq (fib i5) hi5_5' (hzF i5) (hclosed i5) u g2 hui5 hgi5 hug hzu.symm hu_bad.1 hu_bad.2 hgs2 hgz2
      let D : Finset V := insert d (insert s2 (insert g2 (insert x (insert u ({z} : Finset V)))))
      have hD_card : D.card ≤ 6 := by
        dsimp only [D]
        have c1 := card_insert_le d (insert s2 (insert g2 (insert x (insert u ({z} : Finset V)))))
        have c2 := card_insert_le s2 (insert g2 (insert x (insert u ({z} : Finset V))))
        have c3 := card_insert_le g2 (insert x (insert u ({z} : Finset V)))
        have c4 := card_insert_le x (insert u ({z} : Finset V))
        have c5 := card_insert_le u ({z} : Finset V)
        rw [card_singleton] at c5; omega
      have hD_conn : IsConnectedSet G D := by
        have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
        have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzu.symm
        have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self u ({z} : Finset V)) hux.symm
        rcases hxgood with hxs2 | hxg2'
        · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self x (insert u ({z} : Finset V))) hxs2.symm
          have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self s2 (insert x (insert u ({z} : Finset V)))) hgs2
          rw [← Finset.insert_comm s2 g2 (insert x (insert u ({z} : Finset V)))] at h4
          exact isConnectedSet_insert_of_adj G h4 (mem_insert_self s2 (insert g2 (insert x (insert u ({z} : Finset V))))) hd2
        · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self x (insert u ({z} : Finset V))) hxg2'.symm
          have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self g2 (insert x (insert u ({z} : Finset V)))) hgs2.symm
          exact isConnectedSet_insert_of_adj G h4 (mem_insert_self s2 (insert g2 (insert x (insert u ({z} : Finset V))))) hd2
      have hD_dom : IsDomSet G D := by
        intro v
        by_cases hvz : v = z
        · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
        · by_cases hvu : v = u
          · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u (G.neighborFinset u)⟩
          · by_cases hvx : v = x
            · exact ⟨x, by simp [D], by rw [hvx]; exact mem_insert_self x (G.neighborFinset x)⟩
            · by_cases hvg2 : v = g2
              · exact ⟨g2, by simp [D], by rw [hvg2]; exact mem_insert_self g2 (G.neighborFinset g2)⟩
              · by_cases hvd : v = d
                · exact ⟨d, by simp [D], by rw [hvd]; exact mem_insert_self d (G.neighborFinset d)⟩
                · by_cases hv2 : v = s2
                  · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
                  · by_cases hv1 : v = s1
                    · exact ⟨d, by simp [D], by rw [hv1]; exact mem_insert_of_mem ((G.mem_neighborFinset s1 d).mpr hd1.symm)⟩
                    · have hvS : v ∉ S := by
                        intro h
                        rw [hS_eq] at h
                        rcases Finset.mem_insert.mp h with rfl | hx2
                        · exact hv1 rfl
                        · exact hv2 (Finset.mem_singleton.mp hx2)
                      have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                      let t : Fin 3 := f ⟨v, hvn⟩
                      have hvt : v ∈ fib t := by
                        dsimp only [fib, delZ_s4_cutFiber]
                        refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                      by_cases ht0 : t = i5
                      · have hvi5 : v ∈ fib i5 := ht0 ▸ hvt
                        by_cases hvu' : v = u
                        · exact ⟨u, by simp [D], by rw [hvu']; exact mem_insert_self u (G.neighborFinset u)⟩
                        · by_cases hvg2' : v = g2
                          · exact ⟨g2, by simp [D], by rw [hvg2']; exact mem_insert_self g2 (G.neighborFinset g2)⟩
                          · by_cases hvd' : v = d
                            · exact ⟨d, by simp [D], by rw [hvd']; exact mem_insert_self d (G.neighborFinset d)⟩
                            · by_cases hvz' : G.Adj v z
                              · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                              · by_cases hvs2 : G.Adj v s2
                                · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                                · by_cases hvg2'' : G.Adj v g2
                                  · exact ⟨g2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g2).mpr hvg2'')⟩
                                  · have hvs1 : G.Adj v s1 := by
                                      by_contra hn1
                                      have hvg2''' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib i5) hi5_le5 (hzF i5) (hclosed i5) v g2 hvi5 hgi5 hvg2' hn1 hvs2 hvz'
                                      exact hvg2'' hvg2'''
                                    have hvu'' := delZ_s4_size5_vs1_conn G z hrest s1 s2 S hS_eq (fib i5) hi5_le5 (hzF i5) (hclosed i5) v u g2 hvi5 hui5 hgi5 hvu' hvg2' hug2_ne hvs1 hvs2 hvz' hvg2''
                                    exact ⟨u, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hvu'')⟩
                      · have htpq : t = p ∨ t = q := by
                          have hter : t ∈ Finset.univ.erase i5 := Finset.mem_erase.mpr ⟨ht0, mem_univ t⟩
                          rw [herase5_eq] at hter
                          rw [mem_insert, mem_singleton] at hter
                          exact hter
                        rcases htpq with htp | htq
                        · rcases hdom3_p_s2z v (htp ▸ hvt) with hvs2 | hvz'
                          · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                          · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                        · rcases hdom3_q_s2z v (htq ▸ hvt) with hvs2 | hvz'
                          · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                          · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
      exact hcds D (by omega) hD_conn hD_dom

/-- `k = 2`, `n = 14`, multiset `(3,4,4)`, `s₁ ~ s₂` with a good neighbor of `z`.
Every fiber has size `≤ 4`, so every fiber vertex is adjacent to `s₁`/`s₂`/`z`
(`delZ_s4_dom3_le4`); `{z, w, s₁, s₂}` is a CDS of size `4 ≤ 14 − 8`. -/
theorem delZ_s4_k2_n14_344_s12good_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn14 : Fintype.card V = 14)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hge3 : ∀ i : Fin 3, 3 ≤ (delZ_s4_cutFiber z S f i).card)
    (hle4 : ∀ i : Fin 3, (delZ_s4_cutFiber z S f i).card ≤ 4)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V))
    (hs12 : G.Adj s1 s2)
    (hz_good : ∃ w : V, G.Adj z w ∧ (G.Adj w s1 ∨ G.Adj w s2)) : False := by
  classical
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hs1z : s1 ≠ z := fun h => hzS (h ▸ hs1S)
  have hs2z : s2 ≠ z := fun h => hzS (h ▸ hs2S)
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hsum : ∑ i : Fin 3, (fib i).card = 11 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h11 : Fintype.card V - 1 - S.card = 11 := by omega
    simpa [fib] using h.trans h11
  have hcds : ∀ (D : Finset V), D.card ≤ 6 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hs2F : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S
  have hge3' : ∀ i : Fin 3, 3 ≤ (fib i).card := fun i => by simpa [fib] using hge3 i
  have hle4' : ∀ i : Fin 3, (fib i).card ≤ 4 := fun i => by simpa [fib] using hle4 i
  have hdom3 : ∀ i : Fin 3, ∀ v ∈ fib i, G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z := fun i v hv =>
    delZ_s4_dom3_le4 G z hrest s1 s2 S hS_eq (fib i) (hle4' i) (hzF i) (hclosed i) v hv
  obtain ⟨w, hzw, hw⟩ := hz_good
  let D : Finset V := insert s2 (insert s1 (insert w ({z} : Finset V)))
  have hD_card : D.card ≤ 6 := by
    dsimp only [D]
    have c1 := card_insert_le s2 (insert s1 (insert w ({z} : Finset V)))
    have c2 := card_insert_le s1 (insert w ({z} : Finset V))
    have c3 := card_insert_le w ({z} : Finset V)
    rw [card_singleton] at c3; omega
  have hD_conn : IsConnectedSet G D := by
    have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
    have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzw.symm
    rcases hw with hw1 | hw2
    · have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hw1.symm
      exact isConnectedSet_insert_of_adj G h2 (mem_insert_self s1 (insert w ({z} : Finset V))) hs12.symm
    · have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hw2.symm
      have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self s2 (insert w ({z} : Finset V))) hs12
      rw [Finset.insert_comm s1 s2 (insert w ({z} : Finset V))] at h3
      exact h3
  have hD_dom : IsDomSet G D := by
    intro v
    by_cases hvz : v = z
    · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
    · by_cases hvw : v = w
      · exact ⟨w, by simp [D], by rw [hvw]; exact mem_insert_self w (G.neighborFinset w)⟩
      · by_cases hv1 : v = s1
        · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
        · by_cases hv2 : v = s2
          · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
          · have hvS : v ∉ S := by
              intro h
              rw [hS_eq] at h
              rcases Finset.mem_insert.mp h with rfl | hx2
              · exact hv1 rfl
              · exact hv2 (Finset.mem_singleton.mp hx2)
            have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
            let t : Fin 3 := f ⟨v, hvn⟩
            have hvt : v ∈ fib t := by
              dsimp only [fib, delZ_s4_cutFiber]
              refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
            rcases hdom3 t v hvt with hvs1 | hvs2 | hvz'
            · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
            · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
            · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
  exact hcds D (by omega) hD_conn hD_dom

/-- `k = 2`, `n = 14`, multiset `(3,4,4)`, `s₁ ~ s₂` with no good neighbor of `z`.
A neighbor `u` of `z` misses `s₁, s₂`, so it lies in a size-4 fiber and dominates its three
fiber-mates; not all three are `z`-neighbors (else `deg z ≥ 4`), so some `x` is adjacent to
`s₁`/`s₂`, and `{z, u, x, s₁, s₂}` is a CDS of size `5 ≤ 14 − 8`. -/
theorem delZ_s4_k2_n14_344_s12_nogood_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn14 : Fintype.card V = 14)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hge3 : ∀ i : Fin 3, 3 ≤ (delZ_s4_cutFiber z S f i).card)
    (hle4 : ∀ i : Fin 3, (delZ_s4_cutFiber z S f i).card ≤ 4)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V))
    (hs12 : G.Adj s1 s2)
    (hz_nogood : ∀ w : V, G.Adj z w → ¬ (G.Adj w s1 ∨ G.Adj w s2)) : False := by
  classical
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hs1z : s1 ≠ z := fun h => hzS (h ▸ hs1S)
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hcds : ∀ (D : Finset V), D.card ≤ 6 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hge3' : ∀ i : Fin 3, 3 ≤ (fib i).card := fun i => by simpa [fib] using hge3 i
  have hle4' : ∀ i : Fin 3, (fib i).card ≤ 4 := fun i => by simpa [fib] using hle4 i
  have hdom3 : ∀ i : Fin 3, ∀ v ∈ fib i, G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z := fun i v hv =>
    delZ_s4_dom3_le4 G z hrest s1 s2 S hS_eq (fib i) (hle4' i) (hzF i) (hclosed i) v hv
  have hz_has_nbr : ∃ w : V, G.Adj z w := by
    obtain ⟨p0⟩ := hConn z s1
    cases p0 with
    | nil => exact absurd rfl hs1z.symm
    | cons hzw _ => exact ⟨_, hzw⟩
  obtain ⟨u, hzu⟩ := hz_has_nbr
  have hu_bad : ¬ G.Adj u s1 ∧ ¬ G.Adj u s2 := by simpa [not_or] using hz_nogood u hzu
  have huz : u ≠ z := hzu.ne.symm
  have huS : u ∉ S := by
    intro h; rw [hS_eq] at h
    rcases Finset.mem_insert.mp h with h1 | h2
    · exact hu_bad.2 (by simpa [h1] using hs12)
    · have h2' : u = s2 := Finset.mem_singleton.mp h2
      exact hu_bad.1 (by simpa [h2'] using hs12.symm)
  let iu : Fin 3 := f ⟨u, ⟨huz, huS⟩⟩
  have hui : u ∈ fib iu := by
    dsimp only [fib, delZ_s4_cutFiber]
    refine mem_filter.mpr ⟨mem_univ u, ⟨⟨huz, huS⟩, rfl⟩⟩
  have hsub_u : G.neighborFinset u ⊆ (fib iu).erase u ∪ ({z} : Finset V) := fun w hw => by
    have hadj := (G.mem_neighborFinset u w).mp hw
    have hc := hclosed iu u hui w hadj
    rcases hc with hF | hS | hz
    · exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, hF⟩)
    · rw [hS_eq] at hS
      rcases Finset.mem_insert.mp hS with h1 | h2
      · exact False.elim (hu_bad.1 (h1 ▸ hadj))
      · have h2' : w = s2 := Finset.mem_singleton.mp h2
        exact False.elim (hu_bad.2 (h2' ▸ hadj))
    · exact hz ▸ mem_union_right _ (by simp [hz])
  have hiu4 : (fib iu).card = 4 := by
    by_cases hiu3 : (fib iu).card = 3
    · have hdeg : 4 ≤ (G.neighborFinset u).card := by
        rw [G.card_neighborFinset_eq_degree]; exact hrest u huz
      have hle_card := (card_le_card hsub_u).trans (card_union_le _ _)
      rw [card_singleton, card_erase_of_mem hui, hiu3] at hle_card
      omega
    · have hge := hge3' iu; have hle := hle4' iu
      omega
  have hiu4_le : (fib iu).card ≤ 4 := by omega
  have hu_internal : 3 ≤ (G.neighborFinset u ∩ fib iu).card := by
    have hsub' : G.neighborFinset u ⊆ (G.neighborFinset u ∩ fib iu) ∪ ({z} : Finset V) := fun w hw => by
      have hadj := (G.mem_neighborFinset u w).mp hw
      have hc := hclosed iu u hui w hadj
      rcases hc with hF | hS | hz
      · exact mem_union_left _ (mem_inter.mpr ⟨hw, hF⟩)
      · rw [hS_eq] at hS
        rcases Finset.mem_insert.mp hS with h1 | h2
        · exact False.elim (hu_bad.1 (h1 ▸ hadj))
        · have h2' : w = s2 := Finset.mem_singleton.mp h2
          exact False.elim (hu_bad.2 (h2' ▸ hadj))
      · exact hz ▸ mem_union_right _ (by simp [hz])
    have hdeg : 4 ≤ (G.neighborFinset u).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest u huz
    have hle_card := (card_le_card hsub').trans (card_union_le _ _)
    rw [card_singleton] at hle_card
    omega
  have hsub2 : G.neighborFinset u ∩ fib iu ⊆ (fib iu).erase u := fun w hw =>
    mem_erase.mpr ⟨((G.mem_neighborFinset u w).mp (mem_inter.mp hw).1).ne.symm, (mem_inter.mp hw).2⟩
  have hcard3 : ((fib iu).erase u).card = 3 := by rw [card_erase_of_mem hui, hiu4]
  have heq : G.neighborFinset u ∩ fib iu = (fib iu).erase u := by
    apply Finset.eq_of_subset_of_card_le hsub2
    have hle := card_le_card hsub2
    rw [hcard3] at hle
    omega
  have hu_all : ∀ x ∈ fib iu, x ≠ u → G.Adj u x := fun x hx hxu => by
    have hx_in : x ∈ (fib iu).erase u := mem_erase.mpr ⟨hxu, hx⟩
    have hxmem : x ∈ G.neighborFinset u ∩ fib iu := heq.symm ▸ hx_in
    exact (G.mem_neighborFinset u x).mp (mem_inter.mp hxmem).1
  have hex : ∃ x ∈ fib iu, x ≠ u ∧ (G.Adj x s1 ∨ G.Adj x s2) := by
    by_contra hno'; push_neg at hno'
    have hz_all : ∀ x ∈ fib iu, x ≠ u → G.Adj z x := fun x hx hxu => by
      have hdom := delZ_s4_dom3_le4 G z hrest s1 s2 S hS_eq (fib iu) hiu4_le (hzF iu) (hclosed iu) x hx
      rcases hdom with h1 | h2 | hz'
      · exact False.elim ((hno' x hx hxu).1 h1)
      · exact False.elim ((hno' x hx hxu).2 h2)
      · exact hz'.symm
    have hsub_z : (fib iu).erase u ⊆ G.neighborFinset z := fun x hx =>
      (G.mem_neighborFinset z x).mpr (hz_all x (mem_erase.mp hx).2 (mem_erase.mp hx).1)
    have hsub_z2 : (fib iu).erase u ∪ ({u} : Finset V) ⊆ G.neighborFinset z := fun x hx => by
      rw [Finset.mem_union] at hx
      rcases hx with hxer | hxu
      · exact hsub_z hxer
      · rw [Finset.mem_singleton] at hxu
        exact (G.mem_neighborFinset z x).mpr (hxu.symm ▸ hzu)
    have hle_z := card_le_card hsub_z2
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx hu => by
          rw [Finset.mem_singleton] at hu; exact (mem_erase.mp hx).1 hu),
        hcard3, Finset.card_singleton, G.card_neighborFinset_eq_degree] at hle_z
    omega
  obtain ⟨x, hxi, hxu_ne, hxgood⟩ := hex
  have hux : G.Adj u x := hu_all x hxi hxu_ne
  let D : Finset V := insert s2 (insert s1 (insert x (insert u ({z} : Finset V))))
  have hD_card : D.card ≤ 6 := by
    dsimp only [D]
    have c1 := card_insert_le s2 (insert s1 (insert x (insert u ({z} : Finset V))))
    have c2 := card_insert_le s1 (insert x (insert u ({z} : Finset V)))
    have c3 := card_insert_le x (insert u ({z} : Finset V))
    have c4 := card_insert_le u ({z} : Finset V)
    rw [card_singleton] at c4; omega
  have hD_conn : IsConnectedSet G D := by
    have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
    have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzu.symm
    have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self u ({z} : Finset V)) hux.symm
    rcases hxgood with hxs1 | hxs2
    · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self x (insert u ({z} : Finset V))) hxs1.symm
      exact isConnectedSet_insert_of_adj G h3 (mem_insert_self s1 (insert x (insert u ({z} : Finset V)))) hs12.symm
    · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self x (insert u ({z} : Finset V))) hxs2.symm
      have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self s2 (insert x (insert u ({z} : Finset V)))) hs12
      rw [Finset.insert_comm s1 s2 (insert x (insert u ({z} : Finset V)))] at h4
      exact h4
  have hD_dom : IsDomSet G D := by
    intro v
    by_cases hvz : v = z
    · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
    · by_cases hvu : v = u
      · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u (G.neighborFinset u)⟩
      · by_cases hvx : v = x
        · exact ⟨x, by simp [D], by rw [hvx]; exact mem_insert_self x (G.neighborFinset x)⟩
        · by_cases hv1 : v = s1
          · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
          · by_cases hv2 : v = s2
            · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
            · have hvS : v ∉ S := by
                intro h
                rw [hS_eq] at h
                rcases Finset.mem_insert.mp h with rfl | hx2
                · exact hv1 rfl
                · exact hv2 (Finset.mem_singleton.mp hx2)
              have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
              let t : Fin 3 := f ⟨v, hvn⟩
              have hvt : v ∈ fib t := by
                dsimp only [fib, delZ_s4_cutFiber]
                refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
              rcases hdom3 t v hvt with hvs1 | hvs2 | hvz'
              · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
              · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
              · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
  exact hcds D (by omega) hD_conn hD_dom

end WOWII190
