import WOWII190.DelZ_S4_11to16_NonTough
import WOWII190.R38_S4_FiberDelta
import WOWII190.R38_S4_Size7

/-!
# `s = 4`, `k = 2`, `n = 15` — size-`≤5` fiber cases (first engine)

Standalone engine (keeps `DelZ_S4_11to16_NonTough.lean` untouched). Reuses the
non-private `delZ_s4_cutFiber` / `delZ_s4_dom3_le4` / `delZ_s4_bad_univ5` helpers from
`R38_S4_FiberDelta` and the CDS contradiction `delZ_s4_cds_contra` from the main module.

Fiber cards sum to `15 - 1 - 2 = 12`; the CDS budget is `15 - 8 = 7`.

## Status
* **DONE** `(2,5,5)` — `delZ_s4_k2_n15_255_contra`.
-/

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `k = 2`, `n = 15`, fiber multiset `(2,5,5)`: the size-2 fiber `{a,b}` is full, and both
size-5 fibers are dominated by `{s₁, s₂, z, g}` / `{s₁, s₂, z, g'}` for good vertices `g, g'`.
Hence `{a, z, s₁, s₂, g, g'}` is a CDS of size `≤ 6 ≤ 15 - 8`, contradiction. -/
theorem delZ_s4_k2_n15_255_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn15 : Fintype.card V = 15)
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
  have hsum : ∑ i : Fin 3, (fib i).card = 12 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h12 : Fintype.card V - 1 - S.card = 12 := by omega
    simpa [fib] using h.trans h12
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
  have hcds : ∀ (D : Finset V), D.card ≤ 7 → IsConnectedSet G D → IsDomSet G D → False :=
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
  have hsum' : (fib i0).card + (fib j).card + (fib k).card = 12 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i0)
    rw [herase_eq] at h1
    have h2 : ∑ t ∈ ({j, k} : Finset (Fin 3)), (fib t).card = (fib j).card + (fib k).card := by
      rw [Finset.sum_insert (by rw [Finset.mem_singleton]; exact hjk)]
      simp
    rw [h2, hsum] at h1
    omega
  have hjk_sum : (fib j).card + (fib k).card = 10 := by omega
  have hj5 : (fib j).card = 5 := by
    have hjle5 : (fib j).card ≤ 5 := hle5 j
    have hkle5 : (fib k).card ≤ 5 := hle5 k
    omega
  have hk5 : (fib k).card = 5 := by
    have hjle5 : (fib j).card ≤ 5 := hle5 j
    have hkle5 : (fib k).card ≤ 5 := hle5 k
    omega
  have hj_le5 : (fib j).card ≤ 5 := by omega
  have hk_le5 : (fib k).card ≤ 5 := by omega
  -- good vertex g of fib j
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
  -- good vertex g' of fib k
  have hkn : (fib k).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib k).card)
  obtain ⟨x', hx'⟩ := hkn
  obtain ⟨g', hg', b'', hb'', hgb''⟩ := delZ_s4_exists_edge_leaving G hConn (fib k) hx' (hzF k)
  have hgood_g' : G.Adj g' s1 ∨ G.Adj g' s2 ∨ G.Adj g' z := by
    have hc := hclosed k g' hg' b'' hgb''
    rcases hc with hF | hS | hz
    · exact False.elim (hb'' hF)
    · rw [hS_eq] at hS
      rcases Finset.mem_insert.mp hS with h1 | h2
      · exact Or.inl (h1 ▸ hgb'')
      · have h2' : b'' = s2 := Finset.mem_singleton.mp h2
        exact Or.inr (Or.inl (h2' ▸ hgb''))
    · exact Or.inr (Or.inr (hz ▸ hgb''))
  let D : Finset V := insert g' (insert g (insert s2 (insert s1 (insert z ({a} : Finset V)))))
  have hD_card : D.card ≤ 7 := by
    dsimp only [D]
    have c1 := card_insert_le g' (insert g (insert s2 (insert s1 (insert z ({a} : Finset V)))))
    have c2 := card_insert_le g (insert s2 (insert s1 (insert z ({a} : Finset V))))
    have c3 := card_insert_le s2 (insert s1 (insert z ({a} : Finset V)))
    have c4 := card_insert_le s1 (insert z ({a} : Finset V))
    have c5 := card_insert_le z ({a} : Finset V)
    rw [card_singleton] at c5; omega
  have hD_conn : IsConnectedSet G D := by
    dsimp only [D]
    have h0 : IsConnectedSet G ({a} : Finset V) := isConnectedSet_singleton G a
    have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self a) ha_z.symm
    have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self a)) ha_s1.symm
    have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self a))) ha_s2.symm
    have h4 : IsConnectedSet G (insert g (insert s2 (insert s1 (insert z ({a} : Finset V))))) := by
      rcases hgood_g with hgs1 | hgs2 | hgz
      · exact isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_self s1 (insert z ({a} : Finset V)))) hgs1
      · exact isConnectedSet_insert_of_adj G h3 (mem_insert_self s2 (insert s1 (insert z ({a} : Finset V)))) hgs2
      · exact isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self z ({a} : Finset V)))) hgz
    rcases hgood_g' with hgs1 | hgs2 | hgz
    · exact isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 (insert z ({a} : Finset V))))) hgs1
    · exact isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_self s2 (insert s1 (insert z ({a} : Finset V))))) hgs2
    · exact isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self z ({a} : Finset V))))) hgz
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
                · have hvk : v ∈ fib k := htk ▸ hvt
                  by_cases hvg' : v = g'
                  · exact ⟨g', by simp [D], by rw [hvg']; exact mem_insert_self g' (G.neighborFinset g')⟩
                  · have hdom : G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v g' := by
                      by_contra hmiss; push Not at hmiss
                      have hvq := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib k) hk_le5 (hzF k) (hclosed k) v g' hvk hg' hvg' hmiss.2.1 hmiss.2.2.1 hmiss.1
                      exact hmiss.2.2.2 hvq
                    rcases hdom with hvz' | hvs1 | hvs2 | hvg'
                    · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                    · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                    · exact ⟨g', by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g').mpr hvg')⟩
  exact hcds D (by omega) hD_conn hD_dom

/-- `k = 2`, `n = 15`, multiset `(3,4,5)` — the **`s₁ ~ s₂` bridge** sub-case where `z` has a
*good* neighbor `w` (`z ~ w` and `w ~ s₁ ∨ w ~ s₂`). The seed `{z, w, s₁, s₂}` is connected,
the size-5 fiber is dominated by `{s₁, s₂, z, g}` (`delZ_s4_bad_univ5`), and the size-3/4 fibers
are dominated by `{s₁, s₂, z}` (`delZ_s4_dom3_le4`). Hence `D = {g, s₂, s₁, w, z}` is a CDS of
size `≤ 5 ≤ 15 − 8`, contradiction. -/
theorem delZ_s4_k2_n15_345_s12good_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn15 : Fintype.card V = 15)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hge3 : ∀ i : Fin 3, 3 ≤ (delZ_s4_cutFiber z S f i).card)
    (hi5 : ∃ i : Fin 3, (delZ_s4_cutFiber z S f i).card = 5)
    (hle5 : ∀ i : Fin 3, (delZ_s4_cutFiber z S f i).card ≤ 5)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V))
    (hs12 : G.Adj s1 s2)
    (hz_good : ∃ w : V, G.Adj z w ∧ (G.Adj w s1 ∨ G.Adj w s2)) : False := by
  classical
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hs1z : s1 ≠ z := fun h => hzS (h ▸ hs1S)
  have hs2z : s2 ≠ z := fun h => hzS (h ▸ hs2S)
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
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hs2F : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S
  obtain ⟨i5, hi5_5⟩ := hi5
  have hi5_5' : (fib i5).card = 5 := by simpa [fib] using hi5_5
  have hge3' : ∀ i : Fin 3, 3 ≤ (fib i).card := fun i => by simpa [fib] using hge3 i
  have hle5' : ∀ i : Fin 3, (fib i).card ≤ 5 := fun i => by simpa [fib] using hle5 i
  have herase5_card : (Finset.univ.erase i5).card = 2 := by
    rw [Finset.card_erase_of_mem (mem_univ i5), card_univ, Fintype.card_fin]
  obtain ⟨p, q, hpq, herase5_eq⟩ := Finset.card_eq_two.mp herase5_card
  have hp_er : p ∈ Finset.univ.erase i5 := by rw [herase5_eq]; exact mem_insert_self _ _
  have hq_er : q ∈ Finset.univ.erase i5 := by rw [herase5_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hp_ne : p ≠ i5 := (Finset.mem_erase.mp hp_er).1
  have hq_ne : q ≠ i5 := (Finset.mem_erase.mp hq_er).1
  have hsum5 : (fib i5).card + (fib p).card + (fib q).card = 12 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i5)
    rw [herase5_eq] at h1
    have h2 : ∑ t ∈ ({p, q} : Finset (Fin 3)), (fib t).card = (fib p).card + (fib q).card := by
      rw [Finset.sum_insert (by rw [Finset.mem_singleton]; exact hpq)]
      simp
    rw [h2, hsum] at h1
    omega
  have hp_le4 : (fib p).card ≤ 4 := by
    have hpg := hge3' p; have hqg := hge3' q
    have hpqsum : (fib p).card + (fib q).card = 7 := by omega
    omega
  have hq_le4 : (fib q).card ≤ 4 := by
    have hpg := hge3' p; have hqg := hge3' q
    have hpqsum : (fib p).card + (fib q).card = 7 := by omega
    omega
  have hi5_le5 : (fib i5).card ≤ 5 := by omega
  have hdom_p : ∀ v ∈ fib p, G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z := fun v hv =>
    delZ_s4_dom3_le4 G z hrest s1 s2 S hS_eq (fib p) hp_le4 (hzF p) (hclosed p) v hv
  have hdom_q : ∀ v ∈ fib q, G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z := fun v hv =>
    delZ_s4_dom3_le4 G z hrest s1 s2 S hS_eq (fib q) hq_le4 (hzF q) (hclosed q) v hv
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
  have hD_card : D.card ≤ 7 := by
    dsimp only [D]
    have c1 := card_insert_le g (insert s2 (insert s1 (insert w ({z} : Finset V))))
    have c2 := card_insert_le s2 (insert s1 (insert w ({z} : Finset V)))
    have c3 := card_insert_le s1 (insert w ({z} : Finset V))
    have c4 := card_insert_le w ({z} : Finset V)
    rw [card_singleton] at c4; omega
  have hD_conn : IsConnectedSet G D := by
    dsimp only [D]
    have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
    have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzw.symm
    rcases hw with hw1 | hw2
    · have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hw1.symm
      have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self s1 (insert w ({z} : Finset V))) hs12.symm
      rcases hgood_g with hgs1 | hgs2 | hgz
      · exact isConnectedSet_insert_of_adj G h3 (by simp) hgs1
      · exact isConnectedSet_insert_of_adj G h3 (by simp) hgs2
      · exact isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z)))) hgz
    · have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hw2.symm
      have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self s2 (insert w ({z} : Finset V))) hs12
      rw [Finset.insert_comm s1 s2 (insert w ({z} : Finset V))] at h3
      rcases hgood_g with hgs1 | hgs2 | hgz
      · exact isConnectedSet_insert_of_adj G h3 (by simp) hgs1
      · exact isConnectedSet_insert_of_adj G h3 (by simp) hgs2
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
                · rcases hdom_p v (htp ▸ hvt) with hvs1 | hvs2 | hvz'
                  · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                  · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                  · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                · rcases hdom_q v (htq ▸ hvt) with hvs1 | hvs2 | hvz'
                  · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                  · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                  · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
  exact hcds D (by omega) hD_conn hD_dom

/-- Three pairwise-distinct elements of `Fin 3` cover every element. -/
lemma fin3_cover (a b c t : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    t = a ∨ t = b ∨ t = c := by
  have hab' : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  have hac' : a.1 ≠ c.1 := fun h => hac (Fin.ext h)
  have hbc' : b.1 ≠ c.1 := fun h => hbc (Fin.ext h)
  have h : t.1 = a.1 ∨ t.1 = b.1 ∨ t.1 = c.1 := by omega
  rcases h with h1 | h2 | h3
  · exact Or.inl (Fin.ext h1)
  · exact Or.inr (Or.inl (Fin.ext h2))
  · exact Or.inr (Or.inr (Fin.ext h3))

/-- Core of the `(3,4,5)` `s₁~s₂` **no-good** bridge: given the size-5 fiber `i5`, the size-3
fiber `r3` and the size-4 fiber `r4`, either `z` has a neighbor `up ∈ r4` (then `up ~ g_p` for
the good `g_p ∈ r4` and we route through it), or every `z`-neighbor lies in `i5` (then the
n=14 `(3,3,5)` connector applies). -/
private lemma delZ_s4_k2_n15_345_nogood_core (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn15 : Fintype.card V = 15)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (i5 r3 r4 : Fin 3)
    (hi5_card : (delZ_s4_cutFiber z S f i5).card = 5)
    (hr3_card : (delZ_s4_cutFiber z S f r3).card = 3)
    (hr4_card : (delZ_s4_cutFiber z S f r4).card = 4)
    (hi5_r3 : i5 ≠ r3) (hi5_r4 : i5 ≠ r4) (hr3_r4 : r3 ≠ r4)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V))
    (hs12 : G.Adj s1 s2)
    (hz_notS : ¬ (G.Adj z s1 ∨ G.Adj z s2))
    (hz_nogood : ∀ w : V, G.Adj z w → ¬ (G.Adj w s1 ∨ G.Adj w s2)) : False := by
  classical
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hs1z : s1 ≠ z := fun h => hzS (h ▸ hs1S)
  have hs2z : s2 ≠ z := fun h => hzS (h ▸ hs2S)
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hcds : ∀ (D : Finset V), D.card ≤ 7 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hs2F : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S
  have hi5_5' : (fib i5).card = 5 := by simpa [fib] using hi5_card
  have hr3_3 : (fib r3).card = 3 := by simpa [fib] using hr3_card
  have hr4_4 : (fib r4).card = 4 := by simpa [fib] using hr4_card
  have hr4_le4 : (fib r4).card ≤ 4 := by omega
  have hi5_le5 : (fib i5).card ≤ 5 := by omega
  have hdom_r3 : ∀ v ∈ fib r3, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib r3) hr3_3 (hzF r3) (hclosed r3) v hv
  have hdom_r4 : ∀ v ∈ fib r4, G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z := fun v hv =>
    delZ_s4_dom3_le4 G z hrest s1 s2 S hS_eq (fib r4) hr4_le4 (hzF r4) (hclosed r4) v hv
  have hz_nbr_avoid_r3 : ∀ w : V, G.Adj z w → w ∉ fib r3 := fun w hzw hw => by
    have hw_bad : ¬ G.Adj w s1 ∧ ¬ G.Adj w s2 := by simpa [not_or] using hz_nogood w hzw
    rcases hdom_r3 w hw with h1 | h2
    · exact hw_bad.1 h1
    · exact hw_bad.2 h2
  by_cases hz_r4 : ∃ u : V, G.Adj z u ∧ u ∈ fib r4
  · -- Case P: z has a neighbour in the size-4 fiber
    obtain ⟨up, hzup, hup_r4⟩ := hz_r4
    have hup_bad : ¬ G.Adj up s1 ∧ ¬ G.Adj up s2 := by simpa [not_or] using hz_nogood up hzup
    have hupz : up ≠ z := hzup.ne.symm
    have hgood_r4 : ∃ g ∈ fib r4, G.Adj g s1 ∨ G.Adj g s2 := by
      by_contra hno'; push_neg at hno'
      have hsub : fib r4 ⊆ G.neighborFinset z := fun v hv => by
        rcases hdom_r4 v hv with h1 | h2 | hz
        · exact False.elim ((hno' v hv).1 h1)
        · exact False.elim ((hno' v hv).2 h2)
        · exact (G.mem_neighborFinset z v).mpr hz.symm
      have hle := card_le_card hsub
      rw [hr4_4, G.card_neighborFinset_eq_degree] at hle
      omega
    obtain ⟨g_p, hgp_r4, hgp_good⟩ := hgood_r4
    have hup_ne_gp : up ≠ g_p := fun heq => by
      rw [← heq] at hgp_good
      rcases hgp_good with h1 | h2
      · exact hup_bad.1 h1
      · exact hup_bad.2 h2
    have hup_internal : 3 ≤ (G.neighborFinset up ∩ fib r4).card := by
      have hu_deg : 4 ≤ (G.neighborFinset up).card := by
        rw [G.card_neighborFinset_eq_degree]; exact hrest up hupz
      have hsub : G.neighborFinset up ⊆ (G.neighborFinset up ∩ fib r4) ∪ ({z} : Finset V) := fun w hw => by
        have hadj := (G.mem_neighborFinset up w).mp hw
        have hc := hclosed r4 up hup_r4 w hadj
        rcases hc with hF | hS | hz
        · exact mem_union_left _ (mem_inter.mpr ⟨hw, hF⟩)
        · rw [hS_eq] at hS
          rcases Finset.mem_insert.mp hS with h1 | h2
          · exact False.elim (hup_bad.1 (h1 ▸ hadj))
          · have h2' : w = s2 := Finset.mem_singleton.mp h2
            exact False.elim (hup_bad.2 (h2' ▸ hadj))
        · exact hz ▸ mem_union_right _ (by simp [hz])
      have := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_singleton] at this
      omega
    have hup_gp : G.Adj up g_p := by
      have hsub2 : G.neighborFinset up ∩ fib r4 ⊆ (fib r4).erase up := fun w hw =>
        Finset.mem_erase.mpr ⟨((G.mem_neighborFinset up w).mp (mem_inter.mp hw).1).ne.symm, (mem_inter.mp hw).2⟩
      have hcard_eq : G.neighborFinset up ∩ fib r4 = (fib r4).erase up := by
        apply Finset.eq_of_subset_of_card_le hsub2
        rw [Finset.card_erase_of_mem hup_r4, hr4_4]
        exact hup_internal
      have hgp_er : g_p ∈ (fib r4).erase up := Finset.mem_erase.mpr ⟨(fun heq => hup_ne_gp heq.symm), hgp_r4⟩
      have hgp_in : g_p ∈ G.neighborFinset up ∩ fib r4 := hcard_eq.symm ▸ hgp_er
      exact (G.mem_neighborFinset up g_p).mp (mem_inter.mp hgp_in).1
    by_cases hgood_i5 : ∃ g ∈ fib i5, G.Adj g s1 ∨ G.Adj g s2
    · -- P-good: D6 = {z, up, g_p, g, s1, s2}
      obtain ⟨g, hgi5, hggood⟩ := hgood_i5
      let D : Finset V := insert g (insert s2 (insert s1 (insert g_p (insert up ({z} : Finset V)))))
      have hD_card : D.card ≤ 7 := by
        dsimp only [D]
        have c1 := card_insert_le g (insert s2 (insert s1 (insert g_p (insert up ({z} : Finset V)))))
        have c2 := card_insert_le s2 (insert s1 (insert g_p (insert up ({z} : Finset V))))
        have c3 := card_insert_le s1 (insert g_p (insert up ({z} : Finset V)))
        have c4 := card_insert_le g_p (insert up ({z} : Finset V))
        have c5 := card_insert_le up ({z} : Finset V)
        rw [card_singleton] at c5; omega
      have hD_conn : IsConnectedSet G D := by
        dsimp only [D]
        have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
        have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzup.symm
        have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self up ({z} : Finset V)) hup_gp.symm
        rcases hgp_good with hgp1 | hgp2
        · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self g_p (insert up ({z} : Finset V))) hgp1.symm
          have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self s1 (insert g_p (insert up ({z} : Finset V)))) hs12.symm
          rcases hggood with hg1 | hg2
          · exact isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_self s1 (insert g_p (insert up ({z} : Finset V))))) hg1
          · exact isConnectedSet_insert_of_adj G h4 (mem_insert_self s2 (insert s1 (insert g_p (insert up ({z} : Finset V))))) hg2
        · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self g_p (insert up ({z} : Finset V))) hgp2.symm
          have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self s2 (insert g_p (insert up ({z} : Finset V)))) hs12
          rw [Finset.insert_comm s1 s2 (insert g_p (insert up ({z} : Finset V)))] at h4
          rcases hggood with hg1 | hg2
          · exact isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_self s1 (insert g_p (insert up ({z} : Finset V))))) hg1
          · exact isConnectedSet_insert_of_adj G h4 (mem_insert_self s2 (insert s1 (insert g_p (insert up ({z} : Finset V))))) hg2
      have hD_dom : IsDomSet G D := by
        intro v
        by_cases hvz : v = z
        · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
        · by_cases hvu : v = up
          · exact ⟨up, by simp [D], by rw [hvu]; exact mem_insert_self up (G.neighborFinset up)⟩
          · by_cases hvg : v = g_p
            · exact ⟨g_p, by simp [D], by rw [hvg]; exact mem_insert_self g_p (G.neighborFinset g_p)⟩
            · by_cases hv1 : v = s1
              · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
              · by_cases hv2 : v = s2
                · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
                · by_cases hvg2 : v = g
                  · exact ⟨g, by simp [D], by rw [hvg2]; exact mem_insert_self g (G.neighborFinset g)⟩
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
                    by_cases ht5 : t = i5
                    · have hvi5 : v ∈ fib i5 := ht5 ▸ hvt
                      have hdom : G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v g := by
                        by_contra hmiss; push Not at hmiss
                        have hvg' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib i5) hi5_le5 (hzF i5) (hclosed i5) v g hvi5 hgi5 hvg2 hmiss.2.1 hmiss.2.2.1 hmiss.1
                        exact hmiss.2.2.2 hvg'
                      rcases hdom with hvz' | hvs1 | hvs2 | hvg'
                      · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                      · exact ⟨g, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hvg')⟩
                    · by_cases ht3 : t = r3
                      · rcases hdom_r3 v (ht3 ▸ hvt) with hvs1 | hvs2
                        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                      · have htr4 : t = r4 := by
                          have htpq : t = r3 ∨ t = r4 := by
                            have ht : t ∈ Finset.univ := mem_univ t
                            have hnot5 : t ≠ i5 := ht5
                            have hnot3 : t ≠ r3 := ht3
                            have hcases : t = i5 ∨ t = r3 ∨ t = r4 := by
                              have ht_fin : t.1 < 3 := t.2
                              exact fin3_cover i5 r3 r4 t hi5_r3 hi5_r4 hr3_r4
                            rcases hcases with h5 | h3 | h4
                            · exact False.elim (hnot5 h5)
                            · exact False.elim (hnot3 h3)
                            · exact Or.inr h4
                          rcases htpq with h3 | h4
                          · exact False.elim (ht3 h3)
                          · exact h4
                        rcases hdom_r4 v (htr4 ▸ hvt) with hvs1 | hvs2 | hvz'
                        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                        · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
      exact hcds D (by omega) hD_conn hD_dom
    · -- P-nogood: no good vertex in i5; D7 = {z, up, g_p, v, b, s1, s2}
      push_neg at hgood_i5
      have hz_i5_nbr : ∃ v : V, G.Adj z v ∧ v ∈ fib i5 := by
        by_contra hno'; push_neg at hno'
        have hclosed_i5 : ∀ v ∈ fib i5, ∀ w, G.Adj v w → w ∈ fib i5 := fun v hv w hadj => by
          have hb := hgood_i5 v hv
          have hc := hclosed i5 v hv w hadj
          rcases hc with hF | hS | hz
          · exact hF
          · rw [hS_eq] at hS
            rcases Finset.mem_insert.mp hS with h1 | h2
            · exact False.elim (hb.1 (h1 ▸ hadj))
            · have h2' : w = s2 := Finset.mem_singleton.mp h2
              exact False.elim (hb.2 (h2' ▸ hadj))
          · exact False.elim ((hno' v (hz ▸ hadj).symm) hv)
        have hi5n : (fib i5).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib i5).card)
        obtain ⟨x, hx⟩ := hi5n
        have hx' := delZ_s4_exists_edge_leaving G hConn (fib i5) hx (hs1F i5)
        obtain ⟨a, ha, b', hb', hab'⟩ := hx'
        exact hb' (hclosed_i5 a ha b' hab')
      obtain ⟨v, hzv, hvi5⟩ := hz_i5_nbr
      have hbad_i5 : ∃ b ∈ fib i5, ¬ G.Adj b s1 ∧ ¬ G.Adj b s2 ∧ ¬ G.Adj b z := by
        by_contra hno'; push_neg at hno'
        have hsub : fib i5 ⊆ G.neighborFinset z := fun x hx => by
          have hb := hno' x hx
          have hg := hgood_i5 x hx
          exact (G.mem_neighborFinset z x).mpr (hb hg.1 hg.2).symm
        have hle := card_le_card hsub
        rw [hi5_5', G.card_neighborFinset_eq_degree] at hle
        omega
      obtain ⟨b, hbi5, hb_bad⟩ := hbad_i5
      let D : Finset V := insert b (insert v (insert s2 (insert s1 (insert g_p (insert up ({z} : Finset V))))))
      have hD_card : D.card ≤ 7 := by
        dsimp only [D]
        have c1 := card_insert_le b (insert v (insert s2 (insert s1 (insert g_p (insert up ({z} : Finset V))))))
        have c2 := card_insert_le v (insert s2 (insert s1 (insert g_p (insert up ({z} : Finset V)))))
        have c3 := card_insert_le s2 (insert s1 (insert g_p (insert up ({z} : Finset V))))
        have c4 := card_insert_le s1 (insert g_p (insert up ({z} : Finset V)))
        have c5 := card_insert_le g_p (insert up ({z} : Finset V))
        have c6 := card_insert_le up ({z} : Finset V)
        rw [card_singleton] at c6; omega
      have hD_conn : IsConnectedSet G D := by
        dsimp only [D]
        have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
        have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzup.symm
        have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self up ({z} : Finset V)) hup_gp.symm
        rcases hgp_good with hgp1 | hgp2
        · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self g_p (insert up ({z} : Finset V))) hgp1.symm
          have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self s1 (insert g_p (insert up ({z} : Finset V)))) hs12.symm
          have h5 := isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))))) hzv.symm
          have hbv : G.Adj b v := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib i5) hi5_le5 (hzF i5) (hclosed i5) b v hbi5 hvi5 (fun heq => hb_bad.2.2 (heq ▸ hzv).symm) hb_bad.1 hb_bad.2.1 hb_bad.2.2
          exact isConnectedSet_insert_of_adj G h5 (mem_insert_self v (insert s2 (insert s1 (insert g_p (insert up ({z} : Finset V)))))) hbv
        · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self g_p (insert up ({z} : Finset V))) hgp2.symm
          have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self s2 (insert g_p (insert up ({z} : Finset V)))) hs12
          rw [Finset.insert_comm s1 s2 (insert g_p (insert up ({z} : Finset V)))] at h4
          have h5 := isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))))) hzv.symm
          have hbv : G.Adj b v := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib i5) hi5_le5 (hzF i5) (hclosed i5) b v hbi5 hvi5 (fun heq => hb_bad.2.2 (heq ▸ hzv).symm) hb_bad.1 hb_bad.2.1 hb_bad.2.2
          exact isConnectedSet_insert_of_adj G h5 (mem_insert_self v (insert s2 (insert s1 (insert g_p (insert up ({z} : Finset V)))))) hbv
      have hD_dom : IsDomSet G D := by
        intro v'
        by_cases hvz : v' = z
        · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
        · by_cases hvu : v' = up
          · exact ⟨up, by simp [D], by rw [hvu]; exact mem_insert_self up (G.neighborFinset up)⟩
          · by_cases hvg : v' = g_p
            · exact ⟨g_p, by simp [D], by rw [hvg]; exact mem_insert_self g_p (G.neighborFinset g_p)⟩
            · by_cases hvv : v' = v
              · exact ⟨v, by simp [D], by rw [hvv]; exact mem_insert_self v (G.neighborFinset v)⟩
              · by_cases hvb : v' = b
                · exact ⟨b, by simp [D], by rw [hvb]; exact mem_insert_self b (G.neighborFinset b)⟩
                · by_cases hv1 : v' = s1
                  · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
                  · by_cases hv2 : v' = s2
                    · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
                    · have hvS : v' ∉ S := by
                        intro h
                        rw [hS_eq] at h
                        rcases Finset.mem_insert.mp h with rfl | hx2
                        · exact hv1 rfl
                        · exact hv2 (Finset.mem_singleton.mp hx2)
                      have hvn : v' ≠ z ∧ v' ∉ S := ⟨hvz, hvS⟩
                      let t : Fin 3 := f ⟨v', hvn⟩
                      have hvt : v' ∈ fib t := by
                        dsimp only [fib, delZ_s4_cutFiber]
                        refine mem_filter.mpr ⟨mem_univ v', ⟨hvn, rfl⟩⟩
                      by_cases ht5 : t = i5
                      · have hvi5 : v' ∈ fib i5 := ht5 ▸ hvt
                        by_cases hv'b : v' = b
                        · exact ⟨b, by simp [D], by rw [hv'b]; exact mem_insert_self b (G.neighborFinset b)⟩
                        · have hbv' : G.Adj b v' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib i5) hi5_le5 (hzF i5) (hclosed i5) b v' hbi5 hvi5 (fun heq => hv'b heq.symm) hb_bad.1 hb_bad.2.1 hb_bad.2.2
                          exact ⟨b, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v' b).mpr hbv'.symm)⟩
                      · by_cases ht3 : t = r3
                        · rcases hdom_r3 v' (ht3 ▸ hvt) with hvs1 | hvs2
                          · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v' s1).mpr hvs1)⟩
                          · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v' s2).mpr hvs2)⟩
                        · have htr4 : t = r4 := by
                            have hcases : t = i5 ∨ t = r3 ∨ t = r4 := by
                              have ht_fin : t.1 < 3 := t.2
                              exact fin3_cover i5 r3 r4 t hi5_r3 hi5_r4 hr3_r4
                            rcases hcases with h5 | h3 | h4
                            · exact False.elim (ht5 h5)
                            · exact False.elim (ht3 h3)
                            · exact h4
                          rcases hdom_r4 v' (htr4 ▸ hvt) with hvs1 | hvs2 | hvz'
                          · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v' s1).mpr hvs1)⟩
                          · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v' s2).mpr hvs2)⟩
                          · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v' z).mpr hvz')⟩
      exact hcds D (by omega) hD_conn hD_dom
  · -- Case ¬P: every z-neighbour lies in i5
    push_neg at hz_r4
    have hz_nbr_i5 : ∀ w : V, G.Adj z w → w ∈ fib i5 := fun w hzw => by
      have hw_bad : ¬ G.Adj w s1 ∧ ¬ G.Adj w s2 := by simpa [not_or] using hz_nogood w hzw
      have hwz : w ≠ z := hzw.ne.symm
      have hwS : w ∉ S := by
        intro h; rw [hS_eq] at h
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact (hz_nogood w hzw) (Or.inr (h1 ▸ hs12))
        · have h2' : w = s2 := Finset.mem_singleton.mp h2
          exact (hz_nogood w hzw) (Or.inl (h2' ▸ hs12.symm))
      have hwn : w ≠ z ∧ w ∉ S := ⟨hwz, hwS⟩
      let iw : Fin 3 := f ⟨w, hwn⟩
      have hwi : w ∈ fib iw := by
        dsimp only [fib, delZ_s4_cutFiber]; refine mem_filter.mpr ⟨mem_univ w, ⟨hwn, rfl⟩⟩
      by_cases hiw5 : iw = i5
      · exact hiw5 ▸ hwi
      · have hcases3 : iw = i5 ∨ iw = r3 ∨ iw = r4 := fin3_cover i5 r3 r4 iw hi5_r3 hi5_r4 hr3_r4
        rcases hcases3 with h5 | h3 | h4
        · exact False.elim (hiw5 h5)
        · exact False.elim (hz_nbr_avoid_r3 w hzw (h3 ▸ hwi))
        · exact False.elim (hz_r4 w hzw (h4 ▸ hwi))
    have hgood_i5 : ∃ g ∈ fib i5, G.Adj g s1 ∨ G.Adj g s2 := by
      by_contra hno'; push_neg at hno'
      have hclosed_zF5 : ∀ v ∈ insert z (fib i5), ∀ w, G.Adj v w → w ∈ insert z (fib i5) := by
        intro v hv w hadj
        rw [mem_insert] at hv
        rcases hv with hvz | hvF
        · exact mem_insert_of_mem (hz_nbr_i5 w (hvz ▸ hadj))
        · have hvb : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 := hno' v hvF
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
    · -- D5 = {z, u, g, s1, s2}
      let D : Finset V := insert s2 (insert s1 (insert g (insert u ({z} : Finset V))))
      have hD_card : D.card ≤ 7 := by
        dsimp only [D]
        have c1 := card_insert_le s2 (insert s1 (insert g (insert u ({z} : Finset V))))
        have c2 := card_insert_le s1 (insert g (insert u ({z} : Finset V)))
        have c3 := card_insert_le g (insert u ({z} : Finset V))
        have c4 := card_insert_le u ({z} : Finset V)
        rw [card_singleton] at c4; omega
      have hD_conn : IsConnectedSet G D := by
        dsimp only [D]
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
                  by_cases ht5 : t = i5
                  · have hvi5 : v ∈ fib i5 := ht5 ▸ hvt
                    have hdom : G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v g := by
                      by_contra hmiss; push Not at hmiss
                      have hvg' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib i5) hi5_le5 (hzF i5) (hclosed i5) v g hvi5 hgi5 hvg hmiss.2.1 hmiss.2.2.1 hmiss.1
                      exact hmiss.2.2.2 hvg'
                    rcases hdom with hvz' | hvs1 | hvs2 | hvg'
                    · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                    · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                    · exact ⟨g, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hvg')⟩
                  · have hcases3 : t = i5 ∨ t = r3 ∨ t = r4 := fin3_cover i5 r3 r4 t hi5_r3 hi5_r4 hr3_r4
                    rcases hcases3 with h5 | h3 | h4
                    · exact False.elim (ht5 h5)
                    · rcases hdom_r3 v (h3 ▸ hvt) with hvs1 | hvs2
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                    · rcases hdom_r4 v (h4 ▸ hvt) with hvs1 | hvs2 | hvz'
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                      · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
      exact hcds D (by omega) hD_conn hD_dom
    · -- u misses g: find connector x ∈ i5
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
        by_contra hno'; push_neg at hno'
        have h_all_z : ∀ x ∈ fib i5, G.Adj u x → G.Adj x z := fun x hx hux => by
          have hb := hno' x hx hux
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
      have hD_card : D.card ≤ 7 := by
        dsimp only [D]
        have c1 := card_insert_le g (insert s2 (insert s1 (insert x (insert u ({z} : Finset V)))))
        have c2 := card_insert_le s2 (insert s1 (insert x (insert u ({z} : Finset V))))
        have c3 := card_insert_le s1 (insert x (insert u ({z} : Finset V)))
        have c4 := card_insert_le x (insert u ({z} : Finset V))
        have c5 := card_insert_le u ({z} : Finset V)
        rw [card_singleton] at c5; omega
      have hD_conn : IsConnectedSet G D := by
        dsimp only [D]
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
                    by_cases ht5 : t = i5
                    · have hvi5 : v ∈ fib i5 := ht5 ▸ hvt
                      have hdom : G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v g := by
                        by_contra hmiss; push Not at hmiss
                        have hvg' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib i5) hi5_le5 (hzF i5) (hclosed i5) v g hvi5 hgi5 hvg hmiss.2.1 hmiss.2.2.1 hmiss.1
                        exact hmiss.2.2.2 hvg'
                      rcases hdom with hvz' | hvs1 | hvs2 | hvg'
                      · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                      · exact ⟨g, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hvg')⟩
                    · have hcases3 : t = i5 ∨ t = r3 ∨ t = r4 := fin3_cover i5 r3 r4 t hi5_r3 hi5_r4 hr3_r4
                      rcases hcases3 with h5 | h3 | h4
                      · exact False.elim (ht5 h5)
                      · rcases hdom_r3 v (h3 ▸ hvt) with hvs1 | hvs2
                        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                      · rcases hdom_r4 v (h4 ▸ hvt) with hvs1 | hvs2 | hvz'
                        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                        · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
      exact hcds D (by omega) hD_conn hD_dom

/-- `k = 2`, `n = 15`, multiset `(3,4,5)` — the **`s₁ ~ s₂` bridge with no good neighbor of `z`**. -/
theorem delZ_s4_k2_n15_345_s12_nogood_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn15 : Fintype.card V = 15)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hge3 : ∀ i : Fin 3, 3 ≤ (delZ_s4_cutFiber z S f i).card)
    (hi5 : ∃ i : Fin 3, (delZ_s4_cutFiber z S f i).card = 5)
    (hle5 : ∀ i : Fin 3, (delZ_s4_cutFiber z S f i).card ≤ 5)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V))
    (hs12 : G.Adj s1 s2)
    (hz_notS : ¬ (G.Adj z s1 ∨ G.Adj z s2))
    (hz_nogood : ∀ w : V, G.Adj z w → ¬ (G.Adj w s1 ∨ G.Adj w s2)) : False := by
  classical
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hsum : ∑ i : Fin 3, (fib i).card = 12 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h12 : Fintype.card V - 1 - S.card = 12 := by omega
    simpa [fib] using h.trans h12
  obtain ⟨i5, hi5_5⟩ := hi5
  have hi5_5' : (fib i5).card = 5 := by simpa [fib] using hi5_5
  have hge3' : ∀ i : Fin 3, 3 ≤ (fib i).card := fun i => by simpa [fib] using hge3 i
  have herase5_card : (Finset.univ.erase i5).card = 2 := by
    rw [Finset.card_erase_of_mem (mem_univ i5), card_univ, Fintype.card_fin]
  obtain ⟨p, q, hpq, herase5_eq⟩ := Finset.card_eq_two.mp herase5_card
  have hp_er : p ∈ Finset.univ.erase i5 := by rw [herase5_eq]; exact mem_insert_self _ _
  have hq_er : q ∈ Finset.univ.erase i5 := by rw [herase5_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hp_ne_i5 : p ≠ i5 := (Finset.mem_erase.mp hp_er).1
  have hq_ne_i5 : q ≠ i5 := (Finset.mem_erase.mp hq_er).1
  have hsum5 : (fib i5).card + (fib p).card + (fib q).card = 12 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i5)
    rw [herase5_eq] at h1
    have h2 : ∑ t ∈ ({p, q} : Finset (Fin 3)), (fib t).card = (fib p).card + (fib q).card := by
      rw [Finset.sum_insert (by rw [Finset.mem_singleton]; exact hpq)]
      simp
    rw [h2, hsum] at h1
    omega
  have hpq_sum : (fib p).card + (fib q).card = 7 := by omega
  have hpq_cards : ((fib p).card = 3 ∧ (fib q).card = 4) ∨ ((fib p).card = 4 ∧ (fib q).card = 3) := by
    have hpg := hge3' p; have hqg := hge3' q
    have hpl := hle5 p; have hql := hle5 q
    omega
  rcases hpq_cards with ⟨hp3, hq4⟩ | ⟨hp4, hq3⟩
  · exact delZ_s4_k2_n15_345_nogood_core G hConn z hrest hdz hLs hn15 S hzS hS2 f hf hno
      i5 p q hi5_5 (by simpa [fib] using hp3) (by simpa [fib] using hq4)
      hp_ne_i5.symm hq_ne_i5.symm hpq
      s1 s2 hS_eq hs12 hz_notS hz_nogood
  · exact delZ_s4_k2_n15_345_nogood_core G hConn z hrest hdz hLs hn15 S hzS hS2 f hf hno
      i5 q p hi5_5 (by simpa [fib] using hq3) (by simpa [fib] using hp4)
      hq_ne_i5.symm hp_ne_i5.symm hpq.symm
      s1 s2 hS_eq hs12 hz_notS hz_nogood

/-- `k = 2`, `n = 15`, multiset `(4,4,4)` with the `s₁ ~ s₂` bridge: every fiber has size `4`,
so `dom3_le4` makes `{s₁, s₂, z}` dominate everything. Take a neighbour `w` of `z`; the fiber of
`w` has a good vertex `g`, and `w ~ g` unless `w` is itself good. Hence `{z, w, s₁, s₂}` (or
`{z, w, g, s₁, s₂}`) is a CDS of size `≤ 5 ≤ 7`. -/
theorem delZ_s4_k2_n15_444_contra (G : SimpleGraph V) [DecidableRel G.Adj]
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
    (hz_notS : ¬ (G.Adj z s1 ∨ G.Adj z s2)) : False := by
  classical
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hs1z : s1 ≠ z := fun h => hzS (h ▸ hs1S)
  have hs2z : s2 ≠ z := fun h => hzS (h ▸ hs2S)
  have hz_notS' : ¬ G.Adj z s1 ∧ ¬ G.Adj z s2 := by simpa [not_or] using hz_notS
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
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hs2F : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S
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
  have hz_has_nbr : ∃ w : V, G.Adj z w := by
    obtain ⟨p⟩ := hConn z s1
    cases p with
    | nil => exact absurd rfl hs1z.symm
    | cons hzw _ => exact ⟨_, hzw⟩
  obtain ⟨w, hzw⟩ := hz_has_nbr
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
  have hgood_iw : ∃ g ∈ fib iw, G.Adj g s1 ∨ G.Adj g s2 := by
    by_contra hno'; push_neg at hno'
    have hsub : fib iw ⊆ G.neighborFinset z := fun v hv => by
      rcases hdom iw v hv with h1 | h2 | hz
      · exact False.elim ((hno' v hv).1 h1)
      · exact False.elim ((hno' v hv).2 h2)
      · exact (G.mem_neighborFinset z v).mpr hz.symm
    have hle := card_le_card hsub
    rw [hfiber4 iw, G.card_neighborFinset_eq_degree] at hle
    omega
  obtain ⟨g, hgiw, hggood⟩ := hgood_iw
  by_cases hwgood : G.Adj w s1 ∨ G.Adj w s2
  · -- D = {z, w, s1, s2}
    let D : Finset V := insert s2 (insert s1 (insert w ({z} : Finset V)))
    have hD_card : D.card ≤ 7 := by
      dsimp only [D]
      have c1 := card_insert_le s2 (insert s1 (insert w ({z} : Finset V)))
      have c2 := card_insert_le s1 (insert w ({z} : Finset V))
      have c3 := card_insert_le w ({z} : Finset V)
      rw [card_singleton] at c3; omega
    have hD_conn : IsConnectedSet G D := by
      dsimp only [D]
      have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
      have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzw.symm
      rcases hwgood with hws1 | hws2
      · have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hws1.symm
        exact isConnectedSet_insert_of_adj G h2 (mem_insert_self s1 (insert w ({z} : Finset V))) hs12.symm
      · have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hws2.symm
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
                intro h; rw [hS_eq] at h
                rcases Finset.mem_insert.mp h with rfl | hx2
                · exact hv1 rfl
                · exact hv2 (Finset.mem_singleton.mp hx2)
              have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
              let t : Fin 3 := f ⟨v, hvn⟩
              have hvt : v ∈ fib t := by
                dsimp only [fib, delZ_s4_cutFiber]; refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
              rcases hdom t v hvt with hvs1 | hvs2 | hvz'
              · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
              · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
              · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
    exact hcds D (by omega) hD_conn hD_dom
  · -- w is not good: w ~ g, D = {z, w, g, s1, s2}
    have hw_bad : ¬ G.Adj w s1 ∧ ¬ G.Adj w s2 := by simpa [not_or] using hwgood
    have hw_ne_g : w ≠ g := fun heq => by
      rw [← heq] at hggood
      rcases hggood with h1 | h2
      · exact hw_bad.1 h1
      · exact hw_bad.2 h2
    have hw_internal : 3 ≤ (G.neighborFinset w ∩ fib iw).card := by
      have hw_deg : 4 ≤ (G.neighborFinset w).card := by
        rw [G.card_neighborFinset_eq_degree]; exact hrest w hwz
      have hsub : G.neighborFinset w ⊆ (G.neighborFinset w ∩ fib iw) ∪ ({z} : Finset V) := fun x hx => by
        have hadj := (G.mem_neighborFinset w x).mp hx
        have hc := hclosed iw w hwi x hadj
        rcases hc with hF | hS | hz
        · exact mem_union_left _ (mem_inter.mpr ⟨hx, hF⟩)
        · rw [hS_eq] at hS
          rcases Finset.mem_insert.mp hS with h1 | h2
          · exact False.elim (hw_bad.1 (h1 ▸ hadj))
          · have h2' : x = s2 := Finset.mem_singleton.mp h2
            exact False.elim (hw_bad.2 (h2' ▸ hadj))
        · exact hz ▸ mem_union_right _ (by simp [hz])
      have := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_singleton] at this
      omega
    have hw_g : G.Adj w g := by
      have hsub2 : G.neighborFinset w ∩ fib iw ⊆ (fib iw).erase w := fun x hx =>
        Finset.mem_erase.mpr ⟨((G.mem_neighborFinset w x).mp (mem_inter.mp hx).1).ne.symm, (mem_inter.mp hx).2⟩
      have hcard_eq : G.neighborFinset w ∩ fib iw = (fib iw).erase w := by
        apply Finset.eq_of_subset_of_card_le hsub2
        rw [Finset.card_erase_of_mem hwi, hfiber4 iw]
        exact hw_internal
      have hg_er : g ∈ (fib iw).erase w := Finset.mem_erase.mpr ⟨(fun heq => hw_ne_g heq.symm), hgiw⟩
      have hg_in : g ∈ G.neighborFinset w ∩ fib iw := hcard_eq.symm ▸ hg_er
      exact (G.mem_neighborFinset w g).mp (mem_inter.mp hg_in).1
    let D : Finset V := insert s2 (insert s1 (insert g (insert w ({z} : Finset V))))
    have hD_card : D.card ≤ 7 := by
      dsimp only [D]
      have c1 := card_insert_le s2 (insert s1 (insert g (insert w ({z} : Finset V))))
      have c2 := card_insert_le s1 (insert g (insert w ({z} : Finset V)))
      have c3 := card_insert_le g (insert w ({z} : Finset V))
      have c4 := card_insert_le w ({z} : Finset V)
      rw [card_singleton] at c4; omega
    have hD_conn : IsConnectedSet G D := by
      dsimp only [D]
      have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
      have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzw.symm
      have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hw_g.symm
      rcases hggood with hgs1 | hgs2
      · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self g (insert w ({z} : Finset V))) hgs1.symm
        exact isConnectedSet_insert_of_adj G h3 (mem_insert_self s1 (insert g (insert w ({z} : Finset V)))) hs12.symm
      · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self g (insert w ({z} : Finset V))) hgs2.symm
        have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self s2 (insert g (insert w ({z} : Finset V)))) hs12
        rw [Finset.insert_comm s1 s2 (insert g (insert w ({z} : Finset V)))] at h4
        exact h4
    have hD_dom : IsDomSet G D := by
      intro v
      by_cases hvz : v = z
      · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
      · by_cases hvw : v = w
        · exact ⟨w, by simp [D], by rw [hvw]; exact mem_insert_self w (G.neighborFinset w)⟩
        · by_cases hvg : v = g
          · exact ⟨g, by simp [D], by rw [hvg]; exact mem_insert_self g (G.neighborFinset g)⟩
          · by_cases hv1 : v = s1
            · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
            · by_cases hv2 : v = s2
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
                rcases hdom t v hvt with hvs1 | hvs2 | hvz'
                · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
    exact hcds D (by omega) hD_conn hD_dom

/-- Core of `(2,4,6)`: size-2 fiber `{a,b}` (full; `a` is a double vertex), size-4 fiber `r4`
dominated by `{s1,s2,z}` (`dom3_le4`), size-6 fiber `r6` dominated by `{v0,g,s1,s2,z}` for a
good `g` and a bad `v0` (if one exists). -/
private lemma delZ_s4_k2_n15_246_core (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8) (hn15 : Fintype.card V = 15)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (i2 r4 r6 : Fin 3)
    (hi2_card : (delZ_s4_cutFiber z S f i2).card = 2)
    (hr4_card : (delZ_s4_cutFiber z S f r4).card = 4)
    (hr6_card : (delZ_s4_cutFiber z S f r6).card = 6)
    (hi2_r4 : i2 ≠ r4) (hi2_r6 : i2 ≠ r6) (hr4_r6 : r4 ≠ r6)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V)) : False := by
  classical
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hs1z : s1 ≠ z := fun h => hzS (h ▸ hs1S)
  have hs2z : s2 ≠ z := fun h => hzS (h ▸ hs2S)
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hi2_2 : (fib i2).card = 2 := by simpa [fib] using hi2_card
  have hr4_4 : (fib r4).card = 4 := by simpa [fib] using hr4_card
  have hr6_6 : (fib r6).card = 6 := by simpa [fib] using hr6_card
  have hr4_le4 : (fib r4).card ≤ 4 := by omega
  have hcds : ∀ (D : Finset V), D.card ≤ 7 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hs2F : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S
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
  obtain ⟨a, b, hab, hfib_i2_eq⟩ := Finset.card_eq_two.mp hi2_2
  have ha_mem : a ∈ fib i2 := by rw [hfib_i2_eq]; exact mem_insert_self _ _
  have hb_mem : b ∈ fib i2 := by rw [hfib_i2_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have ha_z : G.Adj a z := ((G.mem_neighborFinset z a).mp (hfib_eq2_z i2 hi2_2 ha_mem)).symm
  have hb_z : G.Adj b z := ((G.mem_neighborFinset z b).mp (hfib_eq2_z i2 hi2_2 hb_mem)).symm
  have ha_nz : a ≠ z := by
    obtain ⟨⟨hz', _⟩, _⟩ := (mem_filter.mp ha_mem).2; exact hz'
  have ha_closed : ∀ w, G.Adj a w → w = b ∨ w = s1 ∨ w = s2 ∨ w = z := fun w hadj => by
    have hc := delZ_s4_cutFiber_closed G z S f hno i2 a ha_mem w hadj
    rcases hc with hfib' | hS | hz
    · have hw : w ∈ ({a, b} : Finset V) := by rw [← hfib_i2_eq]; exact hfib'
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
  have hdom_r4 : ∀ v ∈ fib r4, G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z := fun v hv =>
    delZ_s4_dom3_le4 G z hrest s1 s2 S hS_eq (fib r4) hr4_le4 (hzF r4) (hclosed r4) v hv
  have h6n : (fib r6).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib r6).card)
  obtain ⟨x6, hx6⟩ := h6n
  obtain ⟨g, hg, b', hb', hgb'⟩ := delZ_s4_exists_edge_leaving G hConn (fib r6) hx6 (hzF r6)
  have hgood_g : G.Adj g s1 ∨ G.Adj g s2 ∨ G.Adj g z := by
    have hc := hclosed r6 g hg b' hgb'
    rcases hc with hF | hS | hz
    · exact False.elim (hb' hF)
    · rw [hS_eq] at hS
      rcases Finset.mem_insert.mp hS with h1 | h2
      · exact Or.inl (h1 ▸ hgb')
      · have h2' : b' = s2 := Finset.mem_singleton.mp h2
        exact Or.inr (Or.inl (h2' ▸ hgb'))
    · exact Or.inr (Or.inr (hz ▸ hgb'))
  by_cases hbad : ∃ v ∈ fib r6, ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 ∧ ¬ G.Adj v z
  · -- has a bad vertex v0
    obtain ⟨v0, hv0_r6, hv0_bad⟩ := hbad
    have hdom6 := delZ_s4_size6_bad_dom G z hrest s1 s2 S hS_eq (fib r6) (hzF r6) hr6_6 (hclosed r6) v0 hv0_r6 hv0_bad.1 hv0_bad.2.1 hv0_bad.2.2
    let M : Finset V := ((fib r6).erase v0).filter (fun w => ¬ G.Adj v0 w)
    have hM_le1 : M.card ≤ 1 := by simpa [M] using hdom6.1
    have hdom6' : ∀ x ∈ fib r6, x = v0 ∨ G.Adj v0 x ∨ x ∈ M := by
      intro x hx; simpa [M] using hdom6.2 x hx
    have hv0_ne_g : v0 ≠ g := fun h => by
      rcases hgood_g with h1 | h2 | hz
      · exact hv0_bad.1 (h ▸ h1)
      · exact hv0_bad.2.1 (h ▸ h2)
      · exact hv0_bad.2.2 (h ▸ hz)
    have hbad_x_g : ∀ x ∈ fib r6, ¬ G.Adj x s1 → ¬ G.Adj x s2 → ¬ G.Adj x z → x ≠ v0 → ¬ G.Adj v0 x → G.Adj x g :=
      fun x hx hn1 hn2 hnz hxv hnvx => by
        have hd := delZ_s4_size6_bad_dom G z hrest s1 s2 S hS_eq (fib r6) (hzF r6) hr6_6 (hclosed r6) x hx hn1 hn2 hnz
        have hx_ne_g : x ≠ g := fun h => by
          rcases hgood_g with h1 | h2 | hz
          · exact hn1 (h ▸ h1)
          · exact hn2 (h ▸ h2)
          · exact hnz (h ▸ hz)
        have hv0_in : v0 ∈ ((fib r6).erase x).filter (fun w => ¬ G.Adj x w) :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxv.symm, hv0_r6⟩, (fun h => hnvx h.symm)⟩
        have hg_er : g ∈ (fib r6).erase x := Finset.mem_erase.mpr ⟨hx_ne_g.symm, hg⟩
        have hg_notM : g ∉ ((fib r6).erase x).filter (fun w => ¬ G.Adj x w) := by
          intro hgM
          have hsub : ({v0, g} : Finset V) ⊆ ((fib r6).erase x).filter (fun w => ¬ G.Adj x w) := by
            intro t ht
            rw [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact hv0_in
            · exact hgM
          have hcard2 : ({v0, g} : Finset V).card = 2 := by
            rw [Finset.card_insert_of_notMem]
            · simp
            · intro h; exact hv0_ne_g (Finset.mem_singleton.mp h)
          have hle := card_le_card hsub
          rw [hcard2] at hle
          omega
        by_contra hng
        exact hg_notM (Finset.mem_filter.mpr ⟨hg_er, hng⟩)
    have hF6_covered : ∀ x ∈ fib r6, x = v0 ∨ G.Adj v0 x ∨ G.Adj x g ∨ G.Adj x s1 ∨ G.Adj x s2 ∨ G.Adj x z :=
      fun x hx => by
        by_cases hg' : G.Adj x s1 ∨ G.Adj x s2 ∨ G.Adj x z
        · rcases hg' with h1 | h2 | hz
          · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hz))))
        · have hb : ¬ G.Adj x s1 ∧ ¬ G.Adj x s2 ∧ ¬ G.Adj x z := by simpa [not_or] using hg'
          by_cases hxv : x = v0
          · exact Or.inl hxv
          · by_cases hv0x : G.Adj v0 x
            · exact Or.inr (Or.inl hv0x)
            · exact Or.inr (Or.inr (Or.inl (hbad_x_g x hx hb.1 hb.2.1 hb.2.2 hxv hv0x)))
    by_cases hvg : G.Adj v0 g
    · -- v0 ~ g: D = {a, v0, z, s1, s2, g}
      let D : Finset V := insert v0 (insert g (insert s2 (insert s1 (insert z ({a} : Finset V)))))
      have hD_card : D.card ≤ 7 := by
        dsimp only [D]
        have c1 := card_insert_le v0 (insert g (insert s2 (insert s1 (insert z ({a} : Finset V)))))
        have c2 := card_insert_le g (insert s2 (insert s1 (insert z ({a} : Finset V))))
        have c3 := card_insert_le s2 (insert s1 (insert z ({a} : Finset V)))
        have c4 := card_insert_le s1 (insert z ({a} : Finset V))
        have c5 := card_insert_le z ({a} : Finset V)
        rw [card_singleton] at c5; omega
      have hD_conn : IsConnectedSet G D := by
        dsimp only [D]
        have h0 : IsConnectedSet G ({a} : Finset V) := isConnectedSet_singleton G a
        have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self a) ha_z.symm
        have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self a)) ha_s1.symm
        have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self a))) ha_s2.symm
        have h4 : IsConnectedSet G (insert g (insert s2 (insert s1 (insert z ({a} : Finset V))))) := by
          rcases hgood_g with hgs1 | hgs2 | hgz
          · exact isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_self s1 (insert z ({a} : Finset V)))) hgs1
          · exact isConnectedSet_insert_of_adj G h3 (mem_insert_self s2 (insert s1 (insert z ({a} : Finset V)))) hgs2
          · exact isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self z ({a} : Finset V)))) hgz
        exact isConnectedSet_insert_of_adj G h4 (mem_insert_self g (insert s2 (insert s1 (insert z ({a} : Finset V))))) hvg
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
                · by_cases hvv0 : v = v0
                  · exact ⟨v0, by simp [D], by rw [hvv0]; exact mem_insert_self v0 (G.neighborFinset v0)⟩
                  · by_cases hvgv : v = g
                    · exact ⟨g, by simp [D], by rw [hvgv]; exact mem_insert_self g (G.neighborFinset g)⟩
                    · have hvnS : v ∉ S := by
                        intro hvS; rw [hS_eq] at hvS
                        rcases Finset.mem_insert.mp hvS with rfl | hx2
                        · exact hv1 rfl
                        · exact hv2 (Finset.mem_singleton.mp hx2)
                      have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvnS⟩
                      let t : Fin 3 := f ⟨v, hvn⟩
                      have hvt : v ∈ fib t := by
                        dsimp only [fib, delZ_s4_cutFiber]; refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                      have ht : t = i2 ∨ t = r4 ∨ t = r6 := fin3_cover i2 r4 r6 t hi2_r4 hi2_r6 hr4_r6
                      rcases ht with h2 | h4 | h6
                      · have hvab : v ∈ ({a, b} : Finset V) := by rw [← hfib_i2_eq]; exact (h2 ▸ hvt)
                        rw [mem_insert, mem_singleton] at hvab
                        rcases hvab with hva' | hvb'
                        · exact False.elim (hva hva')
                        · exact False.elim (hvb hvb')
                      · rcases hdom_r4 v (h4 ▸ hvt) with hvs1 | hvs2 | hvz'
                        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                        · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                      · rcases hF6_covered v (h6 ▸ hvt) with hxv | hvx | hxg | hxs1 | hxs2 | hxz
                        · exact ⟨v0, by simp [D], by rw [hxv]; exact mem_insert_self v0 (G.neighborFinset v0)⟩
                        · exact ⟨v0, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v v0).mpr hvx.symm)⟩
                        · exact ⟨g, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hxg)⟩
                        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hxs1)⟩
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hxs2)⟩
                        · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hxz)⟩
      exact hcds D (by omega) hD_conn hD_dom
    · -- v0 misses g: route v0 through a connector x; D = {a, v0, z, s1, s2, g, x}
      have hv0_in_er : v0 ∈ (fib r6).erase g := Finset.mem_erase.mpr ⟨hv0_ne_g, hv0_r6⟩
      have hs1_not_er : s1 ∉ (fib r6).erase g := fun h => hs1F r6 (Finset.mem_erase.mp h).2
      have hle2 := delZ_s4_exists_edge_leaving G hConn ((fib r6).erase g) hv0_in_er hs1_not_er
      obtain ⟨x, hx_er, y, hy_ner, hxy⟩ := hle2
      have hx_r6 : x ∈ fib r6 := (Finset.mem_erase.mp hx_er).2
      have hx_ne_g : x ≠ g := (Finset.mem_erase.mp hx_er).1
      have hc := hclosed r6 x hx_r6 y hxy
      have hxgood : G.Adj x g ∨ G.Adj x s1 ∨ G.Adj x s2 ∨ G.Adj x z := by
        rcases hc with hyF | hyS | hyz
        · have hyg : y = g := by
            by_contra hyg'; exact hy_ner (Finset.mem_erase.mpr ⟨hyg', hyF⟩)
          exact Or.inl (hyg ▸ hxy)
        · rw [hS_eq] at hyS
          rcases Finset.mem_insert.mp hyS with h1 | h2
          · exact Or.inr (Or.inl (h1 ▸ hxy))
          · have h2' : y = s2 := Finset.mem_singleton.mp h2
            exact Or.inr (Or.inr (Or.inl (h2' ▸ hxy)))
        · exact Or.inr (Or.inr (Or.inr (hyz ▸ hxy)))
      have hx_ne_v0 : x ≠ v0 := fun h => by
        have hxy' : G.Adj v0 y := h ▸ hxy
        rcases hc with hyF | hyS | hyz
        · have hyg : y = g := by
            by_contra hyg'; exact hy_ner (Finset.mem_erase.mpr ⟨hyg', hyF⟩)
          exact hvg (hyg ▸ hxy')
        · rw [hS_eq] at hyS
          rcases Finset.mem_insert.mp hyS with h1 | h2
          · exact hv0_bad.1 (h1 ▸ hxy')
          · have h2' : y = s2 := Finset.mem_singleton.mp h2
            exact hv0_bad.2.1 (h2' ▸ hxy')
        · exact hv0_bad.2.2 (hyz ▸ hxy')
      have hv0x : G.Adj v0 x := by
        rcases hdom6' x hx_r6 with hxv | hvx | hxM
        · exact False.elim (hx_ne_v0 hxv)
        · exact hvx
        · have hxg' : x = g := by
            have hsub : ({g, x} : Finset V) ⊆ M := by
              intro t ht
              rw [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hv0_ne_g.symm, hg⟩, hvg⟩
              · exact hxM
            have hcard2 : ({g, x} : Finset V).card = 2 := by
              rw [Finset.card_insert_of_notMem]
              · simp
              · intro h; exact hx_ne_g (Finset.mem_singleton.mp h).symm
            have hle := card_le_card hsub
            rw [hcard2] at hle
            omega
          exact False.elim (hx_ne_g hxg')
      let D : Finset V := insert v0 (insert x (insert g (insert s2 (insert s1 (insert z ({a} : Finset V))))))
      have hD_card : D.card ≤ 7 := by
        dsimp only [D]
        have c1 := card_insert_le v0 (insert x (insert g (insert s2 (insert s1 (insert z ({a} : Finset V))))))
        have c2 := card_insert_le x (insert g (insert s2 (insert s1 (insert z ({a} : Finset V)))))
        have c3 := card_insert_le g (insert s2 (insert s1 (insert z ({a} : Finset V))))
        have c4 := card_insert_le s2 (insert s1 (insert z ({a} : Finset V)))
        have c5 := card_insert_le s1 (insert z ({a} : Finset V))
        have c6 := card_insert_le z ({a} : Finset V)
        rw [card_singleton] at c6; omega
      have hD_conn : IsConnectedSet G D := by
        dsimp only [D]
        have h0 : IsConnectedSet G ({a} : Finset V) := isConnectedSet_singleton G a
        have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self a) ha_z.symm
        have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self a)) ha_s1.symm
        have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self a))) ha_s2.symm
        have h4 : IsConnectedSet G (insert g (insert s2 (insert s1 (insert z ({a} : Finset V))))) := by
          rcases hgood_g with hgs1 | hgs2 | hgz
          · exact isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_self s1 (insert z ({a} : Finset V)))) hgs1
          · exact isConnectedSet_insert_of_adj G h3 (mem_insert_self s2 (insert s1 (insert z ({a} : Finset V)))) hgs2
          · exact isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self z ({a} : Finset V)))) hgz
        have h5 : IsConnectedSet G (insert x (insert g (insert s2 (insert s1 (insert z ({a} : Finset V)))))) := by
          rcases hxgood with hxg | hxs1 | hxs2 | hxz
          · exact isConnectedSet_insert_of_adj G h4 (mem_insert_self g (insert s2 (insert s1 (insert z ({a} : Finset V))))) hxg
          · exact isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 (insert z ({a} : Finset V))))) hxs1
          · exact isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_self s2 (insert s1 (insert z ({a} : Finset V))))) hxs2
          · exact isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self z ({a} : Finset V))))) hxz
        exact isConnectedSet_insert_of_adj G h5 (mem_insert_self x (insert g (insert s2 (insert s1 (insert z ({a} : Finset V)))))) hv0x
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
                · by_cases hvv0 : v = v0
                  · exact ⟨v0, by simp [D], by rw [hvv0]; exact mem_insert_self v0 (G.neighborFinset v0)⟩
                  · by_cases hvgv : v = g
                    · exact ⟨g, by simp [D], by rw [hvgv]; exact mem_insert_self g (G.neighborFinset g)⟩
                    · by_cases hvx : v = x
                      · exact ⟨x, by simp [D], by rw [hvx]; exact mem_insert_self x (G.neighborFinset x)⟩
                      · have hvnS : v ∉ S := by
                          intro hvS; rw [hS_eq] at hvS
                          rcases Finset.mem_insert.mp hvS with rfl | hx2
                          · exact hv1 rfl
                          · exact hv2 (Finset.mem_singleton.mp hx2)
                        have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvnS⟩
                        let t : Fin 3 := f ⟨v, hvn⟩
                        have hvt : v ∈ fib t := by
                          dsimp only [fib, delZ_s4_cutFiber]; refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                        have ht : t = i2 ∨ t = r4 ∨ t = r6 := fin3_cover i2 r4 r6 t hi2_r4 hi2_r6 hr4_r6
                        rcases ht with h2 | h4 | h6
                        · have hvab : v ∈ ({a, b} : Finset V) := by rw [← hfib_i2_eq]; exact (h2 ▸ hvt)
                          rw [mem_insert, mem_singleton] at hvab
                          rcases hvab with hva' | hvb'
                          · exact False.elim (hva hva')
                          · exact False.elim (hvb hvb')
                        · rcases hdom_r4 v (h4 ▸ hvt) with hvs1 | hvs2 | hvz'
                          · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                          · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                          · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                        · rcases hF6_covered v (h6 ▸ hvt) with hxv | hvx' | hxg | hxs1 | hxs2 | hxz
                          · exact ⟨v0, by simp [D], by rw [hxv]; exact mem_insert_self v0 (G.neighborFinset v0)⟩
                          · exact ⟨v0, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v v0).mpr hvx'.symm)⟩
                          · exact ⟨g, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hxg)⟩
                          · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hxs1)⟩
                          · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hxs2)⟩
                          · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hxz)⟩
      exact hcds D (by omega) hD_conn hD_dom
  · -- no bad vertex in r6: dominated by {s1,s2,z}
    push_neg at hbad
    have hdom6_nobad : ∀ v ∈ fib r6, G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z := fun v hv => by
      by_cases h1 : G.Adj v s1
      · exact Or.inl h1
      · by_cases h2 : G.Adj v s2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (hbad v hv h1 h2))
    let D : Finset V := insert s2 (insert s1 (insert z ({a} : Finset V)))
    have hD_card : D.card ≤ 7 := by
      dsimp only [D]
      have c1 := card_insert_le s2 (insert s1 (insert z ({a} : Finset V)))
      have c2 := card_insert_le s1 (insert z ({a} : Finset V))
      have c3 := card_insert_le z ({a} : Finset V)
      rw [card_singleton] at c3; omega
    have hD_conn : IsConnectedSet G D := by
      dsimp only [D]
      have h0 : IsConnectedSet G ({a} : Finset V) := isConnectedSet_singleton G a
      have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self a) ha_z.symm
      have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self a)) ha_s1.symm
      have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self a))) ha_s2.symm
      exact h3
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
                  intro hvS; rw [hS_eq] at hvS
                  rcases Finset.mem_insert.mp hvS with rfl | hx2
                  · exact hv1 rfl
                  · exact hv2 (Finset.mem_singleton.mp hx2)
                have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvnS⟩
                let t : Fin 3 := f ⟨v, hvn⟩
                have hvt : v ∈ fib t := by
                  dsimp only [fib, delZ_s4_cutFiber]; refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                have ht : t = i2 ∨ t = r4 ∨ t = r6 := fin3_cover i2 r4 r6 t hi2_r4 hi2_r6 hr4_r6
                rcases ht with h2 | h4 | h6
                · have hvab : v ∈ ({a, b} : Finset V) := by rw [← hfib_i2_eq]; exact (h2 ▸ hvt)
                  rw [mem_insert, mem_singleton] at hvab
                  rcases hvab with hva' | hvb'
                  · exact False.elim (hva hva')
                  · exact False.elim (hvb hvb')
                · rcases hdom_r4 v (h4 ▸ hvt) with hvs1 | hvs2 | hvz'
                  · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                  · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                  · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                · rcases hdom6_nobad v (h6 ▸ hvt) with hvs1 | hvs2 | hvz'
                  · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                  · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                  · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
    exact hcds D (by omega) hD_conn hD_dom

/-- `k = 2`, `n = 15`, multiset `(2,4,6)`: the size-2 fiber `{a,b}` yields a double vertex `a`
(`a ~ s1`, `a ~ s2`, `a ~ z`), the size-4 fiber is dominated by `{s1,s2,z}` and the size-6 fiber
by `{v0,g,s1,s2,z}` for a good `g` and bad `v0`. -/
theorem delZ_s4_k2_n15_246_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn15 : Fintype.card V = 15)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hsmall : ∃ i : Fin 3, (delZ_s4_cutFiber z S f i).card = 2)
    (hbig : ∃ i : Fin 3, (delZ_s4_cutFiber z S f i).card = 6) : False := by
  classical
  obtain ⟨s1, s2, _, hS_eq⟩ := Finset.card_eq_two.mp hS2
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hsum : ∑ i : Fin 3, (fib i).card = 12 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h12 : Fintype.card V - 1 - S.card = 12 := by omega
    simpa [fib] using h.trans h12
  obtain ⟨i2, hi2_card⟩ := hsmall
  obtain ⟨r6, hr6_card⟩ := hbig
  have hi2_2 : (fib i2).card = 2 := by simpa [fib] using hi2_card
  have hr6_6 : (fib r6).card = 6 := by simpa [fib] using hr6_card
  have hi2_ne_r6 : i2 ≠ r6 := fun h => by
    have : 2 = 6 := by rw [← hi2_2, h, hr6_6]
    omega
  have herase_card : (Finset.univ.erase i2).card = 2 := by
    rw [Finset.card_erase_of_mem (mem_univ i2), card_univ, Fintype.card_fin]
  obtain ⟨p, q, hpq, herase_eq⟩ := Finset.card_eq_two.mp herase_card
  have hr6_in_er : r6 ∈ Finset.univ.erase i2 := Finset.mem_erase.mpr ⟨hi2_ne_r6.symm, mem_univ r6⟩
  have hr6_pq : r6 = p ∨ r6 = q := by
    rw [herase_eq] at hr6_in_er
    rw [mem_insert, mem_singleton] at hr6_in_er
    exact hr6_in_er
  have hp_ne_i2 : p ≠ i2 := (Finset.mem_erase.mp (by rw [herase_eq]; exact mem_insert_self _ _)).1
  have hq_ne_i2 : q ≠ i2 := (Finset.mem_erase.mp (by rw [herase_eq]; exact mem_insert_of_mem (mem_singleton_self _))).1
  have hsum3 : (fib i2).card + (fib p).card + (fib q).card = 12 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i2)
    rw [herase_eq] at h1
    have h2 : ∑ t ∈ ({p, q} : Finset (Fin 3)), (fib t).card = (fib p).card + (fib q).card := by
      rw [Finset.sum_insert (by rw [Finset.mem_singleton]; exact hpq)]; simp
    rw [h2, hsum] at h1
    omega
  rcases hr6_pq with h6p | h6q
  · have hp6 : (fib p).card = 6 := h6p ▸ hr6_6
    have hq4 : (fib q).card = 4 := by
      rw [hp6, hi2_2] at hsum3
      omega
    have hi2_p : i2 ≠ p := fun h => hi2_ne_r6 (h.trans h6p.symm)
    have hi2_q : i2 ≠ q := hq_ne_i2.symm
    have hq_p : q ≠ p := hpq.symm
    exact delZ_s4_k2_n15_246_core G hConn z hrest hdz hLs hn15 S hzS hS2 f hno
      i2 q p hi2_card (by simpa [fib] using hq4) (by simpa [fib] using hp6)
      hi2_q hi2_p hq_p s1 s2 hS_eq
  · have hq6 : (fib q).card = 6 := h6q ▸ hr6_6
    have hp4 : (fib p).card = 4 := by
      rw [hq6, hi2_2] at hsum3
      omega
    have hi2_q : i2 ≠ q := fun h => hi2_ne_r6 (h.trans h6q.symm)
    have hi2_p : i2 ≠ p := hp_ne_i2.symm
    have hp_q : p ≠ q := hpq
    exact delZ_s4_k2_n15_246_core G hConn z hrest hdz hLs hn15 S hzS hS2 f hno
      i2 p q hi2_card (by simpa [fib] using hp4) (by simpa [fib] using hq6)
      hi2_p hi2_q hp_q s1 s2 hS_eq

/-- Size-6 fiber domination + connectivity: a bad `v0` (misses `s1,s2,z`) of a size-6 fiber `F`
misses ≤1 other fiber vertex, and `{v0,g,s1,s2,z}` dominates `F`; `v0` is adjacent to `g` or to
a connector `x` adjacent to `{g,s1,s2,z}`. -/
private lemma delZ_s4_f6_dom_conn (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (s1 s2 : V) (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (F : Finset V) (hF6 : F.card = 6) (hzF : z ∉ F)
    (hclosed : ∀ v ∈ F, ∀ w, G.Adj v w → w ∈ F ∨ w ∈ S ∨ w = z)
    (v0 : V) (hv0 : v0 ∈ F)
    (hv0_bad : ¬ G.Adj v0 s1 ∧ ¬ G.Adj v0 s2 ∧ ¬ G.Adj v0 z)
    (g : V) (hg : g ∈ F) (hggood : G.Adj g s1 ∨ G.Adj g s2 ∨ G.Adj g z) :
    (∀ x ∈ F, x = v0 ∨ G.Adj v0 x ∨ G.Adj x g ∨ G.Adj x s1 ∨ G.Adj x s2 ∨ G.Adj x z) ∧
      (G.Adj v0 g ∨ ∃ x, x ∈ F ∧ x ≠ g ∧ x ≠ v0 ∧ G.Adj v0 x ∧
        (G.Adj x g ∨ G.Adj x s1 ∨ G.Adj x s2 ∨ G.Adj x z)) := by
  classical
  have hdom6 := delZ_s4_size6_bad_dom G z hrest s1 s2 S hS_eq F hzF hF6 hclosed v0 hv0 hv0_bad.1 hv0_bad.2.1 hv0_bad.2.2
  let M : Finset V := (F.erase v0).filter (fun w => ¬ G.Adj v0 w)
  have hM_le1 : M.card ≤ 1 := by simpa [M] using hdom6.1
  have hdom6' : ∀ x ∈ F, x = v0 ∨ G.Adj v0 x ∨ x ∈ M := by intro x hx; simpa [M] using hdom6.2 x hx
  have hv0_ne_g : v0 ≠ g := fun h => by
    rcases hggood with h1 | h2 | hz
    · exact hv0_bad.1 (h ▸ h1)
    · exact hv0_bad.2.1 (h ▸ h2)
    · exact hv0_bad.2.2 (h ▸ hz)
  have hbad_x_g : ∀ x ∈ F, ¬ G.Adj x s1 → ¬ G.Adj x s2 → ¬ G.Adj x z → x ≠ v0 → ¬ G.Adj v0 x → G.Adj x g :=
    fun x hx hn1 hn2 hnz hxv hnvx => by
      have hd := delZ_s4_size6_bad_dom G z hrest s1 s2 S hS_eq F hzF hF6 hclosed x hx hn1 hn2 hnz
      have hx_ne_g : x ≠ g := fun h => by
        rcases hggood with h1 | h2 | hz
        · exact hn1 (h ▸ h1)
        · exact hn2 (h ▸ h2)
        · exact hnz (h ▸ hz)
      have hv0_in : v0 ∈ (F.erase x).filter (fun w => ¬ G.Adj x w) :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxv.symm, hv0⟩, (fun h => hnvx h.symm)⟩
      have hg_er : g ∈ F.erase x := Finset.mem_erase.mpr ⟨hx_ne_g.symm, hg⟩
      have hg_notM : g ∉ (F.erase x).filter (fun w => ¬ G.Adj x w) := by
        intro hgM
        have hsub : ({v0, g} : Finset V) ⊆ (F.erase x).filter (fun w => ¬ G.Adj x w) := by
          intro t ht
          rw [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact hv0_in
          · exact hgM
        have hcard2 : ({v0, g} : Finset V).card = 2 := by
          rw [Finset.card_insert_of_notMem]
          · simp
          · intro h; exact hv0_ne_g (Finset.mem_singleton.mp h)
        have hle := card_le_card hsub
        rw [hcard2] at hle
        omega
      by_contra hng
      exact hg_notM (Finset.mem_filter.mpr ⟨hg_er, hng⟩)
  have hcovered : ∀ x ∈ F, x = v0 ∨ G.Adj v0 x ∨ G.Adj x g ∨ G.Adj x s1 ∨ G.Adj x s2 ∨ G.Adj x z :=
    fun x hx => by
      by_cases hg' : G.Adj x s1 ∨ G.Adj x s2 ∨ G.Adj x z
      · rcases hg' with h1 | h2 | hz
        · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hz))))
      · have hb : ¬ G.Adj x s1 ∧ ¬ G.Adj x s2 ∧ ¬ G.Adj x z := by simpa [not_or] using hg'
        by_cases hxv : x = v0
        · exact Or.inl hxv
        · by_cases hv0x : G.Adj v0 x
          · exact Or.inr (Or.inl hv0x)
          · exact Or.inr (Or.inr (Or.inl (hbad_x_g x hx hb.1 hb.2.1 hb.2.2 hxv hv0x)))
  constructor
  · exact hcovered
  · by_cases hvg : G.Adj v0 g
    · exact Or.inl hvg
    · right
      have hv0_in_er : v0 ∈ F.erase g := Finset.mem_erase.mpr ⟨hv0_ne_g, hv0⟩
      have hz_not_er : z ∉ F.erase g := fun h => hzF (Finset.mem_erase.mp h).2
      have hle2 := delZ_s4_exists_edge_leaving G hConn (F.erase g) hv0_in_er hz_not_er
      obtain ⟨x, hx_er, y, hy_ner, hxy⟩ := hle2
      have hx_F : x ∈ F := (Finset.mem_erase.mp hx_er).2
      have hx_ne_g : x ≠ g := (Finset.mem_erase.mp hx_er).1
      have hc := hclosed x hx_F y hxy
      have hxgood : G.Adj x g ∨ G.Adj x s1 ∨ G.Adj x s2 ∨ G.Adj x z := by
        rcases hc with hyF | hyS | hyz
        · have hyg : y = g := by
            by_contra hyg'; exact hy_ner (Finset.mem_erase.mpr ⟨hyg', hyF⟩)
          exact Or.inl (hyg ▸ hxy)
        · rw [hS_eq] at hyS
          rcases Finset.mem_insert.mp hyS with h1 | h2
          · exact Or.inr (Or.inl (h1 ▸ hxy))
          · have h2' : y = s2 := Finset.mem_singleton.mp h2
            exact Or.inr (Or.inr (Or.inl (h2' ▸ hxy)))
        · exact Or.inr (Or.inr (Or.inr (hyz ▸ hxy)))
      have hx_ne_v0 : x ≠ v0 := fun h => by
        have hxy' : G.Adj v0 y := h ▸ hxy
        rcases hc with hyF | hyS | hyz
        · have hyg : y = g := by
            by_contra hyg'; exact hy_ner (Finset.mem_erase.mpr ⟨hyg', hyF⟩)
          exact hvg (hyg ▸ hxy')
        · rw [hS_eq] at hyS
          rcases Finset.mem_insert.mp hyS with h1 | h2
          · exact hv0_bad.1 (h1 ▸ hxy')
          · have h2' : y = s2 := Finset.mem_singleton.mp h2
            exact hv0_bad.2.1 (h2' ▸ hxy')
        · exact hv0_bad.2.2 (hyz ▸ hxy')
      have hv0x : G.Adj v0 x := by
        rcases hdom6' x hx_F with hxv | hvx | hxM
        · exact False.elim (hx_ne_v0 hxv)
        · exact hvx
        · have hxg' : x = g := by
            have hgM : g ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hv0_ne_g.symm, hg⟩, hvg⟩
            have hsub : ({g, x} : Finset V) ⊆ M := by
              intro t ht
              rw [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl
              · exact hgM
              · exact hxM
            have hcard2 : ({g, x} : Finset V).card = 2 := by
              rw [Finset.card_insert_of_notMem]
              · simp
              · intro h; exact hx_ne_g (Finset.mem_singleton.mp h).symm
            have hle := card_le_card hsub
            rw [hcard2] at hle
            omega
          exact False.elim (hx_ne_g hxg')
      exact ⟨x, hx_F, hx_ne_g, hx_ne_v0, hv0x, hxgood⟩

/-- `k = 2`, `n = 15`, multiset `(2,2,8)`: two size-2 fibers are both full (`⊆ N z`), so
`4 ≤ G.degree z < 4`, contradiction. -/
theorem delZ_s4_k2_n15_228_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn15 : Fintype.card V = 15)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hsmall : ∃ i : Fin 3, (delZ_s4_cutFiber z S f i).card = 2)
    (hbig : ∃ i : Fin 3, (delZ_s4_cutFiber z S f i).card = 8) : False := by
  classical
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hsum : ∑ i : Fin 3, (fib i).card = 12 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h12 : Fintype.card V - 1 - S.card = 12 := by omega
    simpa [fib] using h.trans h12
  have hfib_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (fib i) (fib j) := fun i j hij =>
    Finset.disjoint_left.mpr fun w hwi hwj => by
      obtain ⟨h1, hf1⟩ := (mem_filter.mp hwi).2
      obtain ⟨h2, hf2⟩ := (mem_filter.mp hwj).2
      exact hij (hf1.symm.trans hf2)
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
  obtain ⟨i0, hi0_card⟩ := hsmall
  obtain ⟨i8, hi8_card⟩ := hbig
  have hi0_2 : (fib i0).card = 2 := by simpa [fib] using hi0_card
  have hi8_8 : (fib i8).card = 8 := by simpa [fib] using hi8_card
  have hi0_ne_i8 : i0 ≠ i8 := fun h => by
    have : 2 = 8 := by rw [← hi0_2, h, hi8_8]
    omega
  have herase_card : (Finset.univ.erase i0).card = 2 := by
    rw [Finset.card_erase_of_mem (mem_univ i0), card_univ, Fintype.card_fin]
  obtain ⟨p, q, hpq, herase_eq⟩ := Finset.card_eq_two.mp herase_card
  have hp_er : p ∈ Finset.univ.erase i0 := by rw [herase_eq]; exact mem_insert_self _ _
  have hq_er : q ∈ Finset.univ.erase i0 := by rw [herase_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hp_ne_i0 : p ≠ i0 := (Finset.mem_erase.mp hp_er).1
  have hq_ne_i0 : q ≠ i0 := (Finset.mem_erase.mp hq_er).1
  have hi8_in_er : i8 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi0_ne_i8.symm, mem_univ i8⟩
  have hi8_pq : i8 = p ∨ i8 = q := by
    rw [herase_eq] at hi8_in_er
    rw [mem_insert, mem_singleton] at hi8_in_er
    exact hi8_in_er
  have hsum3 : (fib i0).card + (fib p).card + (fib q).card = 12 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i0)
    rw [herase_eq] at h1
    have h2 : ∑ t ∈ ({p, q} : Finset (Fin 3)), (fib t).card = (fib p).card + (fib q).card := by
      rw [Finset.sum_insert (by rw [Finset.mem_singleton]; exact hpq)]; simp
    rw [h2, hsum] at h1
    omega
  rcases hi8_pq with h8p | h8q
  · have hp8 : (fib p).card = 8 := h8p ▸ hi8_8
    have hq2 : (fib q).card = 2 := by
      rw [hi0_2, hp8] at hsum3
      omega
    have hsub : fib i0 ∪ fib q ⊆ G.neighborFinset z := fun w hw => by
      rw [Finset.mem_union] at hw
      rcases hw with hwi0 | hwq
      · exact hfib_eq2_z i0 hi0_2 hwi0
      · exact hfib_eq2_z q hq2 hwq
    have hcard : (fib i0 ∪ fib q).card = 4 := by
      rw [Finset.card_union_of_disjoint (hfib_disj i0 q hq_ne_i0.symm), hi0_2, hq2]
    have hle := card_le_card hsub
    rw [hcard, G.card_neighborFinset_eq_degree] at hle
    omega
  · have hq8 : (fib q).card = 8 := h8q ▸ hi8_8
    have hp2 : (fib p).card = 2 := by
      rw [hi0_2, hq8] at hsum3
      omega
    have hsub : fib i0 ∪ fib p ⊆ G.neighborFinset z := fun w hw => by
      rw [Finset.mem_union] at hw
      rcases hw with hwi0 | hwp
      · exact hfib_eq2_z i0 hi0_2 hwi0
      · exact hfib_eq2_z p hp2 hwp
    have hcard : (fib i0 ∪ fib p).card = 4 := by
      rw [Finset.card_union_of_disjoint (hfib_disj i0 p hp_ne_i0.symm), hi0_2, hp2]
    have hle := card_le_card hsub
    rw [hcard, G.card_neighborFinset_eq_degree] at hle
    omega

/-- `(3,3,6)` bridge case with **no bad vertex** in the size-6 fiber (3,3,6)` bridge case with **no bad vertex** in the size-6 fiber: every fiber vertex is
`~s1 ∨ ~s2 ∨ ~z`, so a shortest `z`-to-`s1` path has length ≤ 3, giving a CDS of size ≤ 5. -/
private lemma delZ_s4_k2_n15_336_nobad_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8) (hn15 : Fintype.card V = 15)
    (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (i6 r3a r3b : Fin 3)
    (hi6_card : (delZ_s4_cutFiber z S f i6).card = 6)
    (hr3a_card : (delZ_s4_cutFiber z S f r3a).card = 3)
    (hr3b_card : (delZ_s4_cutFiber z S f r3b).card = 3)
    (hi6_r3a : i6 ≠ r3a) (hi6_r3b : i6 ≠ r3b) (hr3a_r3b : r3a ≠ r3b)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V))
    (hs12 : G.Adj s1 s2)
    (hnobad : ¬ ∃ v ∈ delZ_s4_cutFiber z S f i6, ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 ∧ ¬ G.Adj v z) : False := by
  classical
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hs1z : s1 ≠ z := fun h => hzS (h ▸ hs1S)
  have hs2z : s2 ≠ z := fun h => hzS (h ▸ hs2S)
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hcds : ∀ (D : Finset V), D.card ≤ 7 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hs2F : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S
  have hr3a_3 : (fib r3a).card = 3 := by simpa [fib] using hr3a_card
  have hr3b_3 : (fib r3b).card = 3 := by simpa [fib] using hr3b_card
  have hdom_r3a : ∀ v ∈ fib r3a, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib r3a) hr3a_3 (hzF r3a) (hclosed r3a) v hv
  have hdom_r3b : ∀ v ∈ fib r3b, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib r3b) hr3b_3 (hzF r3b) (hclosed r3b) v hv
  have hnobad' : ¬ ∃ v ∈ fib i6, ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 ∧ ¬ G.Adj v z := by
    simpa [fib] using hnobad
  have hdom6_nobad : ∀ v ∈ fib i6, G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z := fun v hv => by
    by_contra hmiss; push_neg at hmiss
    exact hnobad' ⟨v, hv, hmiss⟩
  have hz_has_nbr : ∃ w : V, G.Adj z w := by
    obtain ⟨p⟩ := hConn z s1
    cases p with
    | nil => exact absurd rfl hs1z.symm
    | cons hzw _ => exact ⟨_, hzw⟩
  by_cases hz_good : ∃ w : V, G.Adj z w ∧ (G.Adj w s1 ∨ G.Adj w s2)
  · obtain ⟨w, hzw, hw⟩ := hz_good
    let D : Finset V := insert s2 (insert s1 (insert w ({z} : Finset V)))
    have hD_card : D.card ≤ 7 := by
      dsimp only [D]
      have c1 := card_insert_le s2 (insert s1 (insert w ({z} : Finset V)))
      have c2 := card_insert_le s1 (insert w ({z} : Finset V))
      have c3 := card_insert_le w ({z} : Finset V)
      rw [card_singleton] at c3; omega
    have hD_conn : IsConnectedSet G D := by
      dsimp only [D]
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
                intro h; rw [hS_eq] at h
                rcases Finset.mem_insert.mp h with rfl | hx2
                · exact hv1 rfl
                · exact hv2 (Finset.mem_singleton.mp hx2)
              have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
              let t : Fin 3 := f ⟨v, hvn⟩
              have hvt : v ∈ fib t := by
                dsimp only [fib, delZ_s4_cutFiber]; refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
              have ht : t = i6 ∨ t = r3a ∨ t = r3b := fin3_cover i6 r3a r3b t hi6_r3a hi6_r3b hr3a_r3b
              rcases ht with h6 | h3a | h3b
              · rcases hdom6_nobad v (h6 ▸ hvt) with hvs1 | hvs2 | hvz'
                · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
              · rcases hdom_r3a v (h3a ▸ hvt) with hvs1 | hvs2
                · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
              · rcases hdom_r3b v (h3b ▸ hvt) with hvs1 | hvs2
                · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
    exact hcds D (by omega) hD_conn hD_dom
  · have hz_nogood : ∀ w : V, G.Adj z w → ¬ (G.Adj w s1 ∨ G.Adj w s2) := fun w hzw hw => hz_good ⟨w, hzw, hw⟩
    have hz_nbr_i6 : ∀ w : V, G.Adj z w → w ∈ fib i6 := fun w hzw => by
      have hw_bad : ¬ G.Adj w s1 ∧ ¬ G.Adj w s2 := by simpa [not_or] using hz_nogood w hzw
      have hwz : w ≠ z := hzw.ne.symm
      have hwS : w ∉ S := by
        intro h; rw [hS_eq] at h
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact (hz_nogood w hzw) (Or.inr (h1 ▸ hs12))
        · have h2' : w = s2 := Finset.mem_singleton.mp h2
          exact (hz_nogood w hzw) (Or.inl (h2' ▸ hs12.symm))
      have hwn : w ≠ z ∧ w ∉ S := ⟨hwz, hwS⟩
      let iw : Fin 3 := f ⟨w, hwn⟩
      have hwi : w ∈ fib iw := by
        dsimp only [fib, delZ_s4_cutFiber]; refine mem_filter.mpr ⟨mem_univ w, ⟨hwn, rfl⟩⟩
      have hcases : iw = i6 ∨ iw = r3a ∨ iw = r3b := fin3_cover i6 r3a r3b iw hi6_r3a hi6_r3b hr3a_r3b
      rcases hcases with h6 | h3a | h3b
      · exact h6 ▸ hwi
      · rcases hdom_r3a w (h3a ▸ hwi) with h1 | h2
        · exact False.elim (hw_bad.1 h1)
        · exact False.elim (hw_bad.2 h2)
      · rcases hdom_r3b w (h3b ▸ hwi) with h1 | h2
        · exact False.elim (hw_bad.1 h1)
        · exact False.elim (hw_bad.2 h2)
    obtain ⟨w, hzw⟩ := hz_has_nbr
    let B : Finset V := (fib i6).filter (fun v => G.Adj v z ∧ ¬ G.Adj v s1 ∧ ¬ G.Adj v s2)
    have hz_nbr_B : ∀ w : V, G.Adj z w → w ∈ B := fun w hzw => by
      have hwi6 := hz_nbr_i6 w hzw
      have hw_bad : ¬ G.Adj w s1 ∧ ¬ G.Adj w s2 := by simpa [not_or] using hz_nogood w hzw
      exact Finset.mem_filter.mpr ⟨hwi6, ⟨hzw.symm, hw_bad.1, hw_bad.2⟩⟩
    have hw_B : w ∈ B := hz_nbr_B w hzw
    have hs1_not_A : s1 ∉ insert z B := by
      intro h; rw [mem_insert] at h
      rcases h with h1 | hB
      · exact hs1z h1
      · exact hs1F i6 (Finset.mem_filter.mp hB).1
    have hle := delZ_s4_exists_edge_leaving G hConn (insert z B) (mem_insert_self z B) hs1_not_A
    obtain ⟨x, hx_A, y, hy_notA, hxy⟩ := hle
    rw [mem_insert] at hx_A
    rcases hx_A with hxz | hxB
    · exact False.elim (hy_notA (mem_insert_of_mem (hz_nbr_B y (hxz ▸ hxy))))
    · have hx_i6 : x ∈ fib i6 := (Finset.mem_filter.mp hxB).1
      have hx_z : G.Adj x z := (Finset.mem_filter.mp hxB).2.1
      have hx_ns1 : ¬ G.Adj x s1 := (Finset.mem_filter.mp hxB).2.2.1
      have hx_ns2 : ¬ G.Adj x s2 := (Finset.mem_filter.mp hxB).2.2.2
      have hy_ne_z : y ≠ z := fun h => hy_notA (h ▸ mem_insert_self z B)
      have hy_notB : y ∉ B := fun h => hy_notA (mem_insert_of_mem h)
      have hc := hclosed i6 x hx_i6 y hxy
      rcases hc with hyF | hyS | hyz
      · have hy_good : G.Adj y s1 ∨ G.Adj y s2 := by
          have hd := hdom6_nobad y hyF
          rcases hd with h1 | h2 | hz'
          · exact Or.inl h1
          · exact Or.inr h2
          · by_cases hys1 : G.Adj y s1
            · exact Or.inl hys1
            · by_cases hys2 : G.Adj y s2
              · exact Or.inr hys2
              · exact False.elim (hy_notB (Finset.mem_filter.mpr ⟨hyF, ⟨hz', hys1, hys2⟩⟩))
        let D : Finset V := insert s2 (insert s1 (insert y (insert x ({z} : Finset V))))
        have hD_card : D.card ≤ 7 := by
          dsimp only [D]
          have c1 := card_insert_le s2 (insert s1 (insert y (insert x ({z} : Finset V))))
          have c2 := card_insert_le s1 (insert y (insert x ({z} : Finset V)))
          have c3 := card_insert_le y (insert x ({z} : Finset V))
          have c4 := card_insert_le x ({z} : Finset V)
          rw [card_singleton] at c4; omega
        have hD_conn : IsConnectedSet G D := by
          dsimp only [D]
          have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
          have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hx_z
          have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self x ({z} : Finset V)) hxy.symm
          rcases hy_good with hy1 | hy2
          · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self y (insert x ({z} : Finset V))) hy1.symm
            exact isConnectedSet_insert_of_adj G h3 (mem_insert_self s1 (insert y (insert x ({z} : Finset V)))) hs12.symm
          · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self y (insert x ({z} : Finset V))) hy2.symm
            have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self s2 (insert y (insert x ({z} : Finset V)))) hs12
            rw [Finset.insert_comm s1 s2 (insert y (insert x ({z} : Finset V)))] at h4
            exact h4
        have hD_dom : IsDomSet G D := by
          intro v
          by_cases hvz : v = z
          · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
          · by_cases hvx : v = x
            · exact ⟨x, by simp [D], by rw [hvx]; exact mem_insert_self x (G.neighborFinset x)⟩
            · by_cases hvy : v = y
              · exact ⟨y, by simp [D], by rw [hvy]; exact mem_insert_self y (G.neighborFinset y)⟩
              · by_cases hv1 : v = s1
                · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
                · by_cases hv2 : v = s2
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
                    have ht : t = i6 ∨ t = r3a ∨ t = r3b := fin3_cover i6 r3a r3b t hi6_r3a hi6_r3b hr3a_r3b
                    rcases ht with h6 | h3a | h3b
                    · rcases hdom6_nobad v (h6 ▸ hvt) with hvs1 | hvs2 | hvz'
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                      · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                    · rcases hdom_r3a v (h3a ▸ hvt) with hvs1 | hvs2
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                    · rcases hdom_r3b v (h3b ▸ hvt) with hvs1 | hvs2
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
        exact hcds D (by omega) hD_conn hD_dom
      · rw [hS_eq] at hyS
        rcases Finset.mem_insert.mp hyS with h1 | h2
        · exact False.elim (hx_ns1 (h1 ▸ hxy))
        · have h2' : y = s2 := Finset.mem_singleton.mp h2
          exact False.elim (hx_ns2 (h2' ▸ hxy))
      · exact False.elim (hy_ne_z hyz)

/-- `k = 2`, `n = 15`, multiset `(3,3,6)` — bridge `s₁~s₂` + a good neighbour `w` of `z`. -/
theorem delZ_s4_k2_n15_336_s12good_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn15 : Fintype.card V = 15)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hge3 : ∀ i : Fin 3, 3 ≤ (delZ_s4_cutFiber z S f i).card)
    (hbig : ∃ i : Fin 3, (delZ_s4_cutFiber z S f i).card = 6)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V))
    (hs12 : G.Adj s1 s2)
    (hz_good : ∃ w : V, G.Adj z w ∧ (G.Adj w s1 ∨ G.Adj w s2)) : False := by
  classical
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hs1z : s1 ≠ z := fun h => hzS (h ▸ hs1S)
  have hs2z : s2 ≠ z := fun h => hzS (h ▸ hs2S)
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
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hs2F : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S
  obtain ⟨i6, hi6_6⟩ := hbig
  have hi6_6' : (fib i6).card = 6 := by simpa [fib] using hi6_6
  have hge3' : ∀ i : Fin 3, 3 ≤ (fib i).card := fun i => by simpa [fib] using hge3 i
  have herase_card : (Finset.univ.erase i6).card = 2 := by
    rw [Finset.card_erase_of_mem (mem_univ i6), card_univ, Fintype.card_fin]
  obtain ⟨p, q, hpq, herase_eq⟩ := Finset.card_eq_two.mp herase_card
  have hp_er : p ∈ Finset.univ.erase i6 := by rw [herase_eq]; exact mem_insert_self _ _
  have hq_er : q ∈ Finset.univ.erase i6 := by rw [herase_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hp_ne_i6 : p ≠ i6 := (Finset.mem_erase.mp hp_er).1
  have hq_ne_i6 : q ≠ i6 := (Finset.mem_erase.mp hq_er).1
  have hsum6 : (fib i6).card + (fib p).card + (fib q).card = 12 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i6)
    rw [herase_eq] at h1
    have h2 : ∑ t ∈ ({p, q} : Finset (Fin 3)), (fib t).card = (fib p).card + (fib q).card := by
      rw [Finset.sum_insert (by rw [Finset.mem_singleton]; exact hpq)]; simp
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
  have hdom_p : ∀ v ∈ fib p, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib p) hp3 (hzF p) (hclosed p) v hv
  have hdom_q : ∀ v ∈ fib q, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib q) hq3 (hzF q) (hclosed q) v hv
  have h6n : (fib i6).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib i6).card)
  obtain ⟨x6, hx6⟩ := h6n
  obtain ⟨g, hg, b', hb', hgb'⟩ := delZ_s4_exists_edge_leaving G hConn (fib i6) hx6 (hzF i6)
  have hgood_g : G.Adj g s1 ∨ G.Adj g s2 ∨ G.Adj g z := by
    have hc := hclosed i6 g hg b' hgb'
    rcases hc with hF | hS | hz
    · exact False.elim (hb' hF)
    · rw [hS_eq] at hS
      rcases Finset.mem_insert.mp hS with h1 | h2
      · exact Or.inl (h1 ▸ hgb')
      · have h2' : b' = s2 := Finset.mem_singleton.mp h2
        exact Or.inr (Or.inl (h2' ▸ hgb'))
    · exact Or.inr (Or.inr (hz ▸ hgb'))
  obtain ⟨w, hzw, hw⟩ := hz_good
  by_cases hbad : ∃ v ∈ fib i6, ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 ∧ ¬ G.Adj v z
  · obtain ⟨v0, hv0_i6, hv0_bad⟩ := hbad
    have hf6 := delZ_s4_f6_dom_conn G hConn z hrest s1 s2 S hS_eq (fib i6) hi6_6' (hzF i6) (hclosed i6) v0 hv0_i6 hv0_bad g hg hgood_g
    have hcovered := hf6.1
    have hconn := hf6.2
    rcases hconn with hv0g | hx
    · let D : Finset V := insert v0 (insert g (insert s2 (insert s1 (insert w ({z} : Finset V)))))
      have hD_card : D.card ≤ 7 := by
        dsimp only [D]
        have c1 := card_insert_le v0 (insert g (insert s2 (insert s1 (insert w ({z} : Finset V)))))
        have c2 := card_insert_le g (insert s2 (insert s1 (insert w ({z} : Finset V))))
        have c3 := card_insert_le s2 (insert s1 (insert w ({z} : Finset V)))
        have c4 := card_insert_le s1 (insert w ({z} : Finset V))
        have c5 := card_insert_le w ({z} : Finset V)
        rw [card_singleton] at c5; omega
      have hD_conn : IsConnectedSet G D := by
        dsimp only [D]
        have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
        have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzw.symm
        rcases hw with hw1 | hw2
        · have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hw1.symm
          have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self s1 (insert w ({z} : Finset V))) hs12.symm
          have h4 : IsConnectedSet G (insert g (insert s2 (insert s1 (insert w ({z} : Finset V))))) := by
            rcases hgood_g with hgs1 | hgs2 | hgz
            · exact isConnectedSet_insert_of_adj G h3 (by simp) hgs1
            · exact isConnectedSet_insert_of_adj G h3 (by simp) hgs2
            · exact isConnectedSet_insert_of_adj G h3 (by simp) hgz
          exact isConnectedSet_insert_of_adj G h4 (mem_insert_self g (insert s2 (insert s1 (insert w ({z} : Finset V))))) hv0g
        · have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hw2.symm
          have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self s2 (insert w ({z} : Finset V))) hs12
          rw [Finset.insert_comm s1 s2 (insert w ({z} : Finset V))] at h3
          have h4 : IsConnectedSet G (insert g (insert s2 (insert s1 (insert w ({z} : Finset V))))) := by
            rcases hgood_g with hgs1 | hgs2 | hgz
            · exact isConnectedSet_insert_of_adj G h3 (by simp) hgs1
            · exact isConnectedSet_insert_of_adj G h3 (by simp) hgs2
            · exact isConnectedSet_insert_of_adj G h3 (by simp) hgz
          exact isConnectedSet_insert_of_adj G h4 (mem_insert_self g (insert s2 (insert s1 (insert w ({z} : Finset V))))) hv0g
      have hD_dom : IsDomSet G D := by
        intro v
        by_cases hvz : v = z
        · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
        · by_cases hvw : v = w
          · exact ⟨w, by simp [D], by rw [hvw]; exact mem_insert_self w (G.neighborFinset w)⟩
          · by_cases hvv0 : v = v0
            · exact ⟨v0, by simp [D], by rw [hvv0]; exact mem_insert_self v0 (G.neighborFinset v0)⟩
            · by_cases hvg : v = g
              · exact ⟨g, by simp [D], by rw [hvg]; exact mem_insert_self g (G.neighborFinset g)⟩
              · by_cases hv1 : v = s1
                · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
                · by_cases hv2 : v = s2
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
                    have ht : t = i6 ∨ t = p ∨ t = q := fin3_cover i6 p q t hp_ne_i6.symm hq_ne_i6.symm hpq
                    rcases ht with h6 | hp' | hq'
                    · rcases hcovered v (h6 ▸ hvt) with hxv | hvx | hxg | hxs1 | hxs2 | hxz
                      · exact ⟨v0, by simp [D], by rw [hxv]; exact mem_insert_self v0 (G.neighborFinset v0)⟩
                      · exact ⟨v0, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v v0).mpr hvx.symm)⟩
                      · exact ⟨g, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hxg)⟩
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hxs1)⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hxs2)⟩
                      · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hxz)⟩
                    · rcases hdom_p v (hp' ▸ hvt) with hvs1 | hvs2
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                    · rcases hdom_q v (hq' ▸ hvt) with hvs1 | hvs2
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
      exact hcds D (by omega) hD_conn hD_dom
    · obtain ⟨x, hx_i6, hx_ne_g, hx_ne_v0, hv0x, hxgood⟩ := hx
      let D : Finset V := insert v0 (insert x (insert g (insert s2 (insert s1 (insert w ({z} : Finset V))))))
      have hD_card : D.card ≤ 7 := by
        dsimp only [D]
        have c1 := card_insert_le v0 (insert x (insert g (insert s2 (insert s1 (insert w ({z} : Finset V))))))
        have c2 := card_insert_le x (insert g (insert s2 (insert s1 (insert w ({z} : Finset V)))))
        have c3 := card_insert_le g (insert s2 (insert s1 (insert w ({z} : Finset V))))
        have c4 := card_insert_le s2 (insert s1 (insert w ({z} : Finset V)))
        have c5 := card_insert_le s1 (insert w ({z} : Finset V))
        have c6 := card_insert_le w ({z} : Finset V)
        rw [card_singleton] at c6; omega
      have hD_conn : IsConnectedSet G D := by
        dsimp only [D]
        have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
        have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzw.symm
        rcases hw with hw1 | hw2
        · have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hw1.symm
          have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self s1 (insert w ({z} : Finset V))) hs12.symm
          have h4 : IsConnectedSet G (insert g (insert s2 (insert s1 (insert w ({z} : Finset V))))) := by
            rcases hgood_g with hgs1 | hgs2 | hgz
            · exact isConnectedSet_insert_of_adj G h3 (by simp) hgs1
            · exact isConnectedSet_insert_of_adj G h3 (by simp) hgs2
            · exact isConnectedSet_insert_of_adj G h3 (by simp) hgz
          have h5 : IsConnectedSet G (insert x (insert g (insert s2 (insert s1 (insert w ({z} : Finset V)))))) := by
            rcases hxgood with hxg | hxs1 | hxs2 | hxz
            · exact isConnectedSet_insert_of_adj G h4 (mem_insert_self g (insert s2 (insert s1 (insert w ({z} : Finset V))))) hxg
            · exact isConnectedSet_insert_of_adj G h4 (by simp) hxs1
            · exact isConnectedSet_insert_of_adj G h4 (by simp) hxs2
            · exact isConnectedSet_insert_of_adj G h4 (by simp) hxz
          exact isConnectedSet_insert_of_adj G h5 (mem_insert_self x (insert g (insert s2 (insert s1 (insert w ({z} : Finset V)))))) hv0x
        · have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hw2.symm
          have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self s2 (insert w ({z} : Finset V))) hs12
          rw [Finset.insert_comm s1 s2 (insert w ({z} : Finset V))] at h3
          have h4 : IsConnectedSet G (insert g (insert s2 (insert s1 (insert w ({z} : Finset V))))) := by
            rcases hgood_g with hgs1 | hgs2 | hgz
            · exact isConnectedSet_insert_of_adj G h3 (by simp) hgs1
            · exact isConnectedSet_insert_of_adj G h3 (by simp) hgs2
            · exact isConnectedSet_insert_of_adj G h3 (by simp) hgz
          have h5 : IsConnectedSet G (insert x (insert g (insert s2 (insert s1 (insert w ({z} : Finset V)))))) := by
            rcases hxgood with hxg | hxs1 | hxs2 | hxz
            · exact isConnectedSet_insert_of_adj G h4 (mem_insert_self g (insert s2 (insert s1 (insert w ({z} : Finset V))))) hxg
            · exact isConnectedSet_insert_of_adj G h4 (by simp) hxs1
            · exact isConnectedSet_insert_of_adj G h4 (by simp) hxs2
            · exact isConnectedSet_insert_of_adj G h4 (by simp) hxz
          exact isConnectedSet_insert_of_adj G h5 (mem_insert_self x (insert g (insert s2 (insert s1 (insert w ({z} : Finset V)))))) hv0x
      have hD_dom : IsDomSet G D := by
        intro v
        by_cases hvz : v = z
        · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
        · by_cases hvw : v = w
          · exact ⟨w, by simp [D], by rw [hvw]; exact mem_insert_self w (G.neighborFinset w)⟩
          · by_cases hvv0 : v = v0
            · exact ⟨v0, by simp [D], by rw [hvv0]; exact mem_insert_self v0 (G.neighborFinset v0)⟩
            · by_cases hvg : v = g
              · exact ⟨g, by simp [D], by rw [hvg]; exact mem_insert_self g (G.neighborFinset g)⟩
              · by_cases hvx : v = x
                · exact ⟨x, by simp [D], by rw [hvx]; exact mem_insert_self x (G.neighborFinset x)⟩
                · by_cases hv1 : v = s1
                  · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
                  · by_cases hv2 : v = s2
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
                      have ht : t = i6 ∨ t = p ∨ t = q := fin3_cover i6 p q t hp_ne_i6.symm hq_ne_i6.symm hpq
                      rcases ht with h6 | hp' | hq'
                      · rcases hcovered v (h6 ▸ hvt) with hxv | hvx' | hxg | hxs1 | hxs2 | hxz
                        · exact ⟨v0, by simp [D], by rw [hxv]; exact mem_insert_self v0 (G.neighborFinset v0)⟩
                        · exact ⟨v0, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v v0).mpr hvx'.symm)⟩
                        · exact ⟨g, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hxg)⟩
                        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hxs1)⟩
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hxs2)⟩
                        · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hxz)⟩
                      · rcases hdom_p v (hp' ▸ hvt) with hvs1 | hvs2
                        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                      · rcases hdom_q v (hq' ▸ hvt) with hvs1 | hvs2
                        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
      exact hcds D (by omega) hD_conn hD_dom
  · exact delZ_s4_k2_n15_336_nobad_contra G hConn z hrest hdz hLs hn15 S hzS f hno
      i6 p q hi6_6 (by simpa [fib] using hp3) (by simpa [fib] using hq3)
      hp_ne_i6.symm hq_ne_i6.symm hpq s1 s2 hS_eq hs12 (by simpa [fib] using hbad)

/-- If a bad vertex `t` of a size-6 fiber misses a vertex `b`, and `a` is any fiber vertex
adjacent to `z`, `s₁` or `s₂` with `a ≠ b`, then `t ~ a` (a bad vertex misses at most one fiber
vertex, so it misses only `b`). -/
private lemma delZ_s4_missed_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (s1 s2 : V) (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (F : Finset V) (hzF : z ∉ F) (hF6 : F.card = 6)
    (hclosed : ∀ v ∈ F, ∀ w : V, G.Adj v w → w ∈ F ∨ w ∈ S ∨ w = z)
    (t : V) (ht : t ∈ F) (htbad : ¬ G.Adj t s1 ∧ ¬ G.Adj t s2 ∧ ¬ G.Adj t z)
    (b : V) (hb : b ∈ F) (hbt : b ≠ t) (hnbt : ¬ G.Adj t b)
    (a : V) (ha : a ∈ F) (hagood : G.Adj a z ∨ G.Adj a s1 ∨ G.Adj a s2)
    (hab : a ≠ b) : G.Adj t a := by
  classical
  have htdom := delZ_s4_size6_bad_dom G z hrest s1 s2 S hS_eq F hzF hF6 hclosed t ht htbad.1 htbad.2.1 htbad.2.2
  have hmiss_le1 := htdom.1
  have hb_er : b ∈ F.erase t := Finset.mem_erase.mpr ⟨hbt, hb⟩
  have hb_miss : b ∈ (F.erase t).filter (fun u => ¬ G.Adj t u) := Finset.mem_filter.mpr ⟨hb_er, hnbt⟩
  have ha_ne_t : a ≠ t := by
    intro heq
    rcases hagood with haz | has1 | has2
    · exact htbad.2.2 (heq ▸ haz)
    · exact htbad.1 (heq ▸ has1)
    · exact htbad.2.1 (heq ▸ has2)
  by_contra hnat
  have ha_er : a ∈ F.erase t := Finset.mem_erase.mpr ⟨ha_ne_t, ha⟩
  have ha_miss : a ∈ (F.erase t).filter (fun u => ¬ G.Adj t u) := Finset.mem_filter.mpr ⟨ha_er, hnat⟩
  have hsub : ({a, b} : Finset V) ⊆ (F.erase t).filter (fun u => ¬ G.Adj t u) := by
    intro u hu; rw [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact ha_miss
    · exact hb_miss
  have hc := Finset.card_le_card hsub
  have hpair : ({a, b} : Finset V).card = 2 := by
    simp [card_insert_of_notMem, Finset.card_singleton, Finset.mem_singleton, hab]
  omega

/-- `k = 2`, `n = 15`, multiset `(3,3,6)` — bridge `s₁~s₂`, `z` misses `s₁,s₂`, and every
`z`-neighbour misses `s₁,s₂` (so every `z`-neighbour lies in the size-6 fiber). -/
theorem delZ_s4_k2_n15_336_s12_nogood_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn15 : Fintype.card V = 15)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hge3 : ∀ i : Fin 3, 3 ≤ (delZ_s4_cutFiber z S f i).card)
    (hbig : ∃ i : Fin 3, (delZ_s4_cutFiber z S f i).card = 6)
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
  have hsum : ∑ i : Fin 3, (fib i).card = 12 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h12 : Fintype.card V - 1 - S.card = 12 := by omega
    simpa [fib] using h.trans h12
  have hcds : ∀ (D : Finset V), D.card ≤ 7 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hs2F : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S
  obtain ⟨i6, hi6_6⟩ := hbig
  have hi6_6' : (fib i6).card = 6 := by simpa [fib] using hi6_6
  have hge3' : ∀ i : Fin 3, 3 ≤ (fib i).card := fun i => by simpa [fib] using hge3 i
  have herase_card : (Finset.univ.erase i6).card = 2 := by
    rw [Finset.card_erase_of_mem (mem_univ i6), card_univ, Fintype.card_fin]
  obtain ⟨p, q, hpq, herase_eq⟩ := Finset.card_eq_two.mp herase_card
  have hp_er : p ∈ Finset.univ.erase i6 := by rw [herase_eq]; exact mem_insert_self _ _
  have hq_er : q ∈ Finset.univ.erase i6 := by rw [herase_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hp_ne_i6 : p ≠ i6 := (Finset.mem_erase.mp hp_er).1
  have hq_ne_i6 : q ≠ i6 := (Finset.mem_erase.mp hq_er).1
  have hsum6 : (fib i6).card + (fib p).card + (fib q).card = 12 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i6)
    rw [herase_eq] at h1
    have h2 : ∑ t ∈ ({p, q} : Finset (Fin 3)), (fib t).card = (fib p).card + (fib q).card := by
      rw [Finset.sum_insert (by rw [Finset.mem_singleton]; exact hpq)]; simp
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
  have hdom_p : ∀ v ∈ fib p, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib p) hp3 (hzF p) (hclosed p) v hv
  have hdom_q : ∀ v ∈ fib q, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib q) hq3 (hzF q) (hclosed q) v hv
  have hz_has_nbr : ∃ w : V, G.Adj z w := by
    obtain ⟨pp⟩ := hConn z s1
    cases pp with
    | nil => exact absurd rfl hs1z.symm
    | cons hzw _ => exact ⟨_, hzw⟩
  obtain ⟨w, hzw⟩ := hz_has_nbr
  have hw_ns : ¬ G.Adj w s1 ∧ ¬ G.Adj w s2 := by simpa [not_or] using hz_nogood w hzw
  have hw_i6 : w ∈ fib i6 := by
    have hwz : w ≠ z := hzw.ne.symm
    have hwS : w ∉ S := by
      intro h; rw [hS_eq] at h
      rcases Finset.mem_insert.mp h with h1 | h2
      · exact (hz_nogood w hzw) (Or.inr (h1 ▸ hs12))
      · have h2' : w = s2 := Finset.mem_singleton.mp h2
        exact (hz_nogood w hzw) (Or.inl (h2' ▸ hs12.symm))
    have hwn : w ≠ z ∧ w ∉ S := ⟨hwz, hwS⟩
    let iw : Fin 3 := f ⟨w, hwn⟩
    have hwi : w ∈ fib iw := by
      dsimp only [fib, delZ_s4_cutFiber]; refine mem_filter.mpr ⟨mem_univ w, ⟨hwn, rfl⟩⟩
    have hcases : iw = i6 ∨ iw = p ∨ iw = q := fin3_cover i6 p q iw hp_ne_i6.symm hq_ne_i6.symm hpq
    rcases hcases with h6 | hp' | hq'
    · exact h6 ▸ hwi
    · rcases hdom_p w (hp' ▸ hwi) with h1 | h2
      · exact False.elim (hw_ns.1 h1)
      · exact False.elim (hw_ns.2 h2)
    · rcases hdom_q w (hq' ▸ hwi) with h1 | h2
      · exact False.elim (hw_ns.1 h1)
      · exact False.elim (hw_ns.2 h2)
  let U : Finset V := (fib i6).filter (fun v => ¬ G.Adj v s1 ∧ ¬ G.Adj v s2)
  have hs1_not_Uz : s1 ∉ insert z U := by
    intro h; rw [mem_insert] at h
    rcases h with h1 | hU
    · exact hs1z h1
    · exact hs1F i6 (Finset.mem_filter.mp hU).1
  have hle := delZ_s4_exists_edge_leaving G hConn (insert z U) (mem_insert_self z U) hs1_not_Uz
  obtain ⟨x, hx_A, y, hy_notA, hxy⟩ := hle
  rw [mem_insert] at hx_A
  rcases hx_A with hxz_eq | hxU
  · have hy_U : y ∈ U := by
      have hy_i6 : y ∈ fib i6 := by
        have hy_ns : ¬ G.Adj y s1 ∧ ¬ G.Adj y s2 := by simpa [not_or] using hz_nogood y (hxz_eq ▸ hxy)
        have hyz : y ≠ z := (hxz_eq ▸ hxy).ne.symm
        have hyS : y ∉ S := by
          intro h; rw [hS_eq] at h
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact hz_notS'.1 (h1 ▸ (hxz_eq ▸ hxy))
          · have h2' : y = s2 := Finset.mem_singleton.mp h2
            exact hz_notS'.2 (h2' ▸ (hxz_eq ▸ hxy))
        have hyn : y ≠ z ∧ y ∉ S := ⟨hyz, hyS⟩
        let iy : Fin 3 := f ⟨y, hyn⟩
        have hyi : y ∈ fib iy := by
          dsimp only [fib, delZ_s4_cutFiber]; refine mem_filter.mpr ⟨mem_univ y, ⟨hyn, rfl⟩⟩
        have hycases : iy = i6 ∨ iy = p ∨ iy = q := fin3_cover i6 p q iy hp_ne_i6.symm hq_ne_i6.symm hpq
        rcases hycases with h6 | hp' | hq'
        · exact h6 ▸ hyi
        · rcases hdom_p y (hp' ▸ hyi) with h1 | h2
          · exact False.elim (hy_ns.1 h1)
          · exact False.elim (hy_ns.2 h2)
        · rcases hdom_q y (hq' ▸ hyi) with h1 | h2
          · exact False.elim (hy_ns.1 h1)
          · exact False.elim (hy_ns.2 h2)
      exact Finset.mem_filter.mpr ⟨hy_i6, by simpa [not_or] using hz_nogood y (hxz_eq ▸ hxy)⟩
    exact False.elim (hy_notA (mem_insert_of_mem hy_U))
  · have hx_i6 : x ∈ fib i6 := (Finset.mem_filter.mp hxU).1
    have hx_ns : ¬ G.Adj x s1 ∧ ¬ G.Adj x s2 := (Finset.mem_filter.mp hxU).2
    have hy_ne_z : y ≠ z := fun h => hy_notA (h ▸ mem_insert_self z U)
    have hy_notU : y ∉ U := fun h => hy_notA (mem_insert_of_mem h)
    have hc := hclosed i6 x hx_i6 y hxy
    rcases hc with hyF | hyS | hyz
    · have hy_good : G.Adj y s1 ∨ G.Adj y s2 := by
        by_contra hno'; push_neg at hno'
        exact hy_notU (Finset.mem_filter.mpr ⟨hyF, hno'⟩)
      by_cases hbad : ∃ v0 ∈ fib i6, ¬ G.Adj v0 s1 ∧ ¬ G.Adj v0 s2 ∧ ¬ G.Adj v0 z
      · obtain ⟨v0, hv0_i6, hv0_bad⟩ := hbad
        have hv0_dom := delZ_s4_size6_bad_dom G z hrest s1 s2 S hS_eq (fib i6) (hzF i6) hi6_6' (hclosed i6) v0 hv0_i6 hv0_bad.1 hv0_bad.2.1 hv0_bad.2.2
        have hv0_miss_le1 := hv0_dom.1
        have hv0_cover := hv0_dom.2
        by_cases hxz : G.Adj x z
        · -- x is z-only: D = {z, x, y, v0, s1, s2}
          have hx_ne_v0 : x ≠ v0 := fun heq => hv0_bad.2.2 (heq ▸ hxz)
          have hy_ne_v0 : y ≠ v0 := fun heq => by
            rcases hy_good with h1 | h2
            · exact hv0_bad.1 (heq ▸ h1)
            · exact hv0_bad.2.1 (heq ▸ h2)
          have hxy_ne : x ≠ y := hxy.ne
          have hv0xy : G.Adj v0 x ∨ G.Adj v0 y := by
            by_cases hv0x : G.Adj v0 x
            · exact Or.inl hv0x
            · have hv0y : G.Adj v0 y := by
                by_contra hny
                have hx_er : x ∈ (fib i6).erase v0 := Finset.mem_erase.mpr ⟨hx_ne_v0, hx_i6⟩
                have hy_er : y ∈ (fib i6).erase v0 := Finset.mem_erase.mpr ⟨hy_ne_v0, hyF⟩
                have hx_m : x ∈ ((fib i6).erase v0).filter (fun t => ¬ G.Adj v0 t) := Finset.mem_filter.mpr ⟨hx_er, hv0x⟩
                have hy_m : y ∈ ((fib i6).erase v0).filter (fun t => ¬ G.Adj v0 t) := Finset.mem_filter.mpr ⟨hy_er, hny⟩
                have hsub : ({x, y} : Finset V) ⊆ ((fib i6).erase v0).filter (fun t => ¬ G.Adj v0 t) := by
                  intro t ht; rw [Finset.mem_insert, Finset.mem_singleton] at ht
                  rcases ht with rfl | rfl
                  · exact hx_m
                  · exact hy_m
                have hc2 := Finset.card_le_card hsub
                have hpair : ({x, y} : Finset V).card = 2 := by
                  simp [card_insert_of_notMem, Finset.card_singleton, Finset.mem_singleton, hxy_ne]
                omega
              exact Or.inr hv0y
          let D : Finset V := insert v0 (insert s2 (insert s1 (insert y (insert x ({z} : Finset V)))))
          have hD_card : D.card ≤ 7 := by
            dsimp only [D]
            have c1 := card_insert_le v0 (insert s2 (insert s1 (insert y (insert x ({z} : Finset V)))))
            have c2 := card_insert_le s2 (insert s1 (insert y (insert x ({z} : Finset V))))
            have c3 := card_insert_le s1 (insert y (insert x ({z} : Finset V)))
            have c4 := card_insert_le y (insert x ({z} : Finset V))
            have c5 := card_insert_le x ({z} : Finset V)
            rw [card_singleton] at c5; omega
          have hD_conn : IsConnectedSet G D := by
            dsimp only [D]
            have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
            have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hxz
            have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self x ({z} : Finset V)) hxy.symm
            rcases hy_good with hy1 | hy2
            · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self y (insert x ({z} : Finset V))) hy1.symm
              have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self s1 (insert y (insert x ({z} : Finset V)))) hs12.symm
              rcases hv0xy with hv0x | hv0y
              · exact isConnectedSet_insert_of_adj G h4 (by simp) hv0x
              · exact isConnectedSet_insert_of_adj G h4 (by simp) hv0y
            · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self y (insert x ({z} : Finset V))) hy2.symm
              have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self s2 (insert y (insert x ({z} : Finset V)))) hs12
              rw [Finset.insert_comm s1 s2 (insert y (insert x ({z} : Finset V)))] at h4
              rcases hv0xy with hv0x | hv0y
              · exact isConnectedSet_insert_of_adj G h4 (by simp) hv0x
              · exact isConnectedSet_insert_of_adj G h4 (by simp) hv0y
          have hD_dom : IsDomSet G D := by
            intro v
            by_cases hvz : v = z
            · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
            · by_cases hvx : v = x
              · exact ⟨x, by simp [D], by rw [hvx]; exact mem_insert_self x (G.neighborFinset x)⟩
              · by_cases hvy : v = y
                · exact ⟨y, by simp [D], by rw [hvy]; exact mem_insert_self y (G.neighborFinset y)⟩
                · by_cases hvv0 : v = v0
                  · exact ⟨v0, by simp [D], by rw [hvv0]; exact mem_insert_self v0 (G.neighborFinset v0)⟩
                  · by_cases hv1 : v = s1
                    · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
                    · by_cases hv2 : v = s2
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
                        have ht : t = i6 ∨ t = p ∨ t = q := fin3_cover i6 p q t hp_ne_i6.symm hq_ne_i6.symm hpq
                        rcases ht with h6 | hp' | hq'
                        · rcases hv0_cover v (h6 ▸ hvt) with hvv | hv0v | hv_miss
                          · exact ⟨v0, by simp [D], by rw [hvv]; exact mem_insert_self v0 (G.neighborFinset v0)⟩
                          · exact ⟨v0, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v v0).mpr hv0v.symm)⟩
                          · by_cases hv_good : G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z
                            · rcases hv_good with h1 | h2 | hz'
                              · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                              · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
                              · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hz')⟩
                            · have hvb : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 ∧ ¬ G.Adj v z :=
                                ⟨(fun h => hv_good (Or.inl h)), (fun h => hv_good (Or.inr (Or.inl h))), (fun h => hv_good (Or.inr (Or.inr h)))⟩
                              have hvv0_ne : v ≠ v0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hv_miss).1).1
                              have hvv0_miss : ¬ G.Adj v v0 := fun h => (Finset.mem_filter.mp hv_miss).2 h.symm
                              have hvx_adj : G.Adj v x := delZ_s4_missed_adj G z hrest s1 s2 S hS_eq (fib i6) (hzF i6) hi6_6' (hclosed i6) v (h6 ▸ hvt) hvb v0 hv0_i6 hvv0_ne.symm hvv0_miss x hx_i6 (Or.inl hxz) hx_ne_v0
                              exact ⟨x, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v x).mpr hvx_adj)⟩
                        · rcases hdom_p v (hp' ▸ hvt) with h1 | h2
                          · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                          · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
                        · rcases hdom_q v (hq' ▸ hvt) with h1 | h2
                          · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                          · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
          exact hcds D (by omega) hD_conn hD_dom
        · -- x is bad: D = {z, w, [c], x, y, s1, s2}
          have hx_bad : ¬ G.Adj x s1 ∧ ¬ G.Adj x s2 ∧ ¬ G.Adj x z := ⟨hx_ns.1, hx_ns.2, hxz⟩
          have hx_dom := delZ_s4_size6_bad_dom G z hrest s1 s2 S hS_eq (fib i6) (hzF i6) hi6_6' (hclosed i6) x hx_i6 hx_bad.1 hx_bad.2.1 hx_bad.2.2
          have hx_miss_le1 := hx_dom.1
          have hx_cover := hx_dom.2
          have hy_ne_x : y ≠ x := hxy.ne.symm
          by_cases hwx : G.Adj w x
          · let D : Finset V := insert s2 (insert s1 (insert y (insert x (insert w ({z} : Finset V)))))
            have hD_card : D.card ≤ 7 := by
              dsimp only [D]
              have c1 := card_insert_le s2 (insert s1 (insert y (insert x (insert w ({z} : Finset V)))))
              have c2 := card_insert_le s1 (insert y (insert x (insert w ({z} : Finset V))))
              have c3 := card_insert_le y (insert x (insert w ({z} : Finset V)))
              have c4 := card_insert_le x (insert w ({z} : Finset V))
              have c5 := card_insert_le w ({z} : Finset V)
              rw [card_singleton] at c5; omega
            have hD_conn : IsConnectedSet G D := by
              dsimp only [D]
              have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
              have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzw.symm
              have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hwx.symm
              have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self x (insert w ({z} : Finset V))) hxy.symm
              rcases hy_good with hy1 | hy2
              · have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self y (insert x (insert w ({z} : Finset V)))) hy1.symm
                exact isConnectedSet_insert_of_adj G h4 (mem_insert_self s1 (insert y (insert x (insert w ({z} : Finset V))))) hs12.symm
              · have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self y (insert x (insert w ({z} : Finset V)))) hy2.symm
                have h5 := isConnectedSet_insert_of_adj G h4 (mem_insert_self s2 (insert y (insert x (insert w ({z} : Finset V))))) hs12
                rw [Finset.insert_comm s1 s2 (insert y (insert x (insert w ({z} : Finset V))))] at h5
                exact h5
            have hD_dom : IsDomSet G D := by
              intro v
              by_cases hvz : v = z
              · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
              · by_cases hvw : v = w
                · exact ⟨w, by simp [D], by rw [hvw]; exact mem_insert_self w (G.neighborFinset w)⟩
                · by_cases hvx : v = x
                  · exact ⟨x, by simp [D], by rw [hvx]; exact mem_insert_self x (G.neighborFinset x)⟩
                  · by_cases hvy : v = y
                    · exact ⟨y, by simp [D], by rw [hvy]; exact mem_insert_self y (G.neighborFinset y)⟩
                    · by_cases hv1 : v = s1
                      · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
                      · by_cases hv2 : v = s2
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
                          have ht : t = i6 ∨ t = p ∨ t = q := fin3_cover i6 p q t hp_ne_i6.symm hq_ne_i6.symm hpq
                          rcases ht with h6 | hp' | hq'
                          · rcases hx_cover v (h6 ▸ hvt) with hvv | hxv | hv_miss
                            · exact ⟨x, by simp [D], by rw [hvv]; exact mem_insert_self x (G.neighborFinset x)⟩
                            · exact ⟨x, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v x).mpr hxv.symm)⟩
                            · by_cases hv_good : G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z
                              · rcases hv_good with h1 | h2 | hz'
                                · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                                · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
                                · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hz')⟩
                              · have hvb : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 ∧ ¬ G.Adj v z :=
                                  ⟨(fun h => hv_good (Or.inl h)), (fun h => hv_good (Or.inr (Or.inl h))), (fun h => hv_good (Or.inr (Or.inr h)))⟩
                                have hvvx_ne : v ≠ x := (Finset.mem_erase.mp (Finset.mem_filter.mp hv_miss).1).1
                                have hvvx_miss : ¬ G.Adj v x := fun h => (Finset.mem_filter.mp hv_miss).2 h.symm
                                have hvy_adj : G.Adj v y := delZ_s4_missed_adj G z hrest s1 s2 S hS_eq (fib i6) (hzF i6) hi6_6' (hclosed i6) v (h6 ▸ hvt) hvb x hx_i6 hvvx_ne.symm hvvx_miss y hyF (Or.inr hy_good) hy_ne_x
                                exact ⟨y, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v y).mpr hvy_adj)⟩
                          · rcases hdom_p v (hp' ▸ hvt) with h1 | h2
                            · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                            · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
                          · rcases hdom_q v (hq' ▸ hvt) with h1 | h2
                            · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                            · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
            exact hcds D (by omega) hD_conn hD_dom
          · have hx_miss_all : ∀ t ∈ fib i6, t ≠ x → t ≠ w → G.Adj x t := fun t ht htx htw => by
              by_contra hxt
              have ht_er : t ∈ (fib i6).erase x := Finset.mem_erase.mpr ⟨htx, ht⟩
              have hw_er : w ∈ (fib i6).erase x := Finset.mem_erase.mpr ⟨(fun heq => hxz (heq ▸ hzw.symm)), hw_i6⟩
              have ht_filter : t ∈ ((fib i6).erase x).filter (fun u => ¬ G.Adj x u) := Finset.mem_filter.mpr ⟨ht_er, hxt⟩
              have hw_filter : w ∈ ((fib i6).erase x).filter (fun u => ¬ G.Adj x u) := Finset.mem_filter.mpr ⟨hw_er, (fun h => hwx h.symm)⟩
              have hsub : ({t, w} : Finset V) ⊆ ((fib i6).erase x).filter (fun u => ¬ G.Adj x u) := by
                intro u hu; rw [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl
                · exact ht_filter
                · exact hw_filter
              have hc2 := Finset.card_le_card hsub
              have hpair : ({t, w} : Finset V).card = 2 := by
                simp [card_insert_of_notMem, Finset.card_singleton, Finset.mem_singleton, htw]
              omega
            by_cases hwy : G.Adj w y
            · let D : Finset V := insert x (insert s2 (insert s1 (insert y (insert w ({z} : Finset V)))))
              have hD_card : D.card ≤ 7 := by
                dsimp only [D]
                have c1 := card_insert_le x (insert s2 (insert s1 (insert y (insert w ({z} : Finset V)))))
                have c2 := card_insert_le s2 (insert s1 (insert y (insert w ({z} : Finset V))))
                have c3 := card_insert_le s1 (insert y (insert w ({z} : Finset V)))
                have c4 := card_insert_le y (insert w ({z} : Finset V))
                have c5 := card_insert_le w ({z} : Finset V)
                rw [card_singleton] at c5; omega
              have hD_conn : IsConnectedSet G D := by
                dsimp only [D]
                have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
                have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzw.symm
                have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hwy.symm
                rcases hy_good with hy1 | hy2
                · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self y (insert w ({z} : Finset V))) hy1.symm
                  have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self s1 (insert y (insert w ({z} : Finset V)))) hs12.symm
                  exact isConnectedSet_insert_of_adj G h4 (by simp) hxy
                · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self y (insert w ({z} : Finset V))) hy2.symm
                  have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self s2 (insert y (insert w ({z} : Finset V)))) hs12
                  rw [Finset.insert_comm s1 s2 (insert y (insert w ({z} : Finset V)))] at h4
                  exact isConnectedSet_insert_of_adj G h4 (by simp) hxy
              have hD_dom : IsDomSet G D := by
                intro v
                by_cases hvz : v = z
                · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
                · by_cases hvw : v = w
                  · exact ⟨w, by simp [D], by rw [hvw]; exact mem_insert_self w (G.neighborFinset w)⟩
                  · by_cases hvx : v = x
                    · exact ⟨x, by simp [D], by rw [hvx]; exact mem_insert_self x (G.neighborFinset x)⟩
                    · by_cases hvy : v = y
                      · exact ⟨y, by simp [D], by rw [hvy]; exact mem_insert_self y (G.neighborFinset y)⟩
                      · by_cases hv1 : v = s1
                        · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
                        · by_cases hv2 : v = s2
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
                            have ht : t = i6 ∨ t = p ∨ t = q := fin3_cover i6 p q t hp_ne_i6.symm hq_ne_i6.symm hpq
                            rcases ht with h6 | hp' | hq'
                            · rcases hx_cover v (h6 ▸ hvt) with hvv | hxv | hv_miss
                              · exact ⟨x, by simp [D], by rw [hvv]; exact mem_insert_self x (G.neighborFinset x)⟩
                              · exact ⟨x, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v x).mpr hxv.symm)⟩
                              · by_cases hv_good : G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z
                                · rcases hv_good with h1 | h2 | hz'
                                  · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                                  · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
                                  · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hz')⟩
                                · have hvb : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 ∧ ¬ G.Adj v z :=
                                    ⟨(fun h => hv_good (Or.inl h)), (fun h => hv_good (Or.inr (Or.inl h))), (fun h => hv_good (Or.inr (Or.inr h)))⟩
                                  have hvvx_ne : v ≠ x := (Finset.mem_erase.mp (Finset.mem_filter.mp hv_miss).1).1
                                  have hvvx_miss : ¬ G.Adj v x := fun h => (Finset.mem_filter.mp hv_miss).2 h.symm
                                  have hvy_adj : G.Adj v y := delZ_s4_missed_adj G z hrest s1 s2 S hS_eq (fib i6) (hzF i6) hi6_6' (hclosed i6) v (h6 ▸ hvt) hvb x hx_i6 hvvx_ne.symm hvvx_miss y hyF (Or.inr hy_good) hy_ne_x
                                  exact ⟨y, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v y).mpr hvy_adj)⟩
                            · rcases hdom_p v (hp' ▸ hvt) with h1 | h2
                              · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                              · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
                            · rcases hdom_q v (hq' ▸ hvt) with h1 | h2
                              · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                              · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
              exact hcds D (by omega) hD_conn hD_dom
            · -- w misses x and y: w ~ c for some c ∈ fib i6\{w,x,y}, and x~c
              have hw_internal : 3 ≤ (G.neighborFinset w ∩ fib i6).card := by
                have hw_deg : 4 ≤ (G.neighborFinset w).card := by
                  rw [G.card_neighborFinset_eq_degree]; exact hrest w hzw.ne.symm
                have hsub : G.neighborFinset w ⊆ (G.neighborFinset w ∩ fib i6) ∪ ({z} : Finset V) := fun u hu => by
                  have hadj := (G.mem_neighborFinset w u).mp hu
                  have hc' := hclosed i6 w hw_i6 u hadj
                  rcases hc' with hF | hS | hz'
                  · exact mem_union_left _ (mem_inter.mpr ⟨hu, hF⟩)
                  · rw [hS_eq] at hS
                    rcases Finset.mem_insert.mp hS with h1 | h2
                    · exact False.elim (hw_ns.1 (h1 ▸ hadj))
                    · have h2' : u = s2 := Finset.mem_singleton.mp h2
                      exact False.elim (hw_ns.2 (h2' ▸ hadj))
                  · exact hz' ▸ mem_union_right _ (by simp [hz'])
                have hle2 := (card_le_card hsub).trans (card_union_le _ _)
                rw [card_singleton] at hle2
                omega
              have hw_x_not : x ∉ G.neighborFinset w ∩ fib i6 := fun h => hwx ((G.mem_neighborFinset w x).mp (Finset.mem_inter.mp h).1)
              have hw_y_not : y ∉ G.neighborFinset w ∩ fib i6 := fun h => hwy ((G.mem_neighborFinset w y).mp (Finset.mem_inter.mp h).1)
              have hne_nonempty : (G.neighborFinset w ∩ fib i6).Nonempty := Finset.card_pos.mp (by omega)
              obtain ⟨c, hc⟩ := hne_nonempty
              have hc_i6 : c ∈ fib i6 := (Finset.mem_inter.mp hc).2
              have hwc : G.Adj w c := (G.mem_neighborFinset w c).mp (Finset.mem_inter.mp hc).1
              have hc_ne_w : c ≠ w := hwc.ne.symm
              have hc_ne_x : c ≠ x := fun heq => hw_x_not (heq ▸ hc)
              have hc_ne_y : c ≠ y := fun heq => hw_y_not (heq ▸ hc)
              have hxc : G.Adj x c := hx_miss_all c hc_i6 hc_ne_x hc_ne_w
              let D : Finset V := insert s2 (insert s1 (insert y (insert x (insert c (insert w ({z} : Finset V))))))
              have hD_card : D.card ≤ 7 := by
                dsimp only [D]
                have c1 := card_insert_le s2 (insert s1 (insert y (insert x (insert c (insert w ({z} : Finset V))))))
                have c2 := card_insert_le s1 (insert y (insert x (insert c (insert w ({z} : Finset V)))))
                have c3 := card_insert_le y (insert x (insert c (insert w ({z} : Finset V))))
                have c4 := card_insert_le x (insert c (insert w ({z} : Finset V)))
                have c5 := card_insert_le c (insert w ({z} : Finset V))
                have c6 := card_insert_le w ({z} : Finset V)
                rw [card_singleton] at c6; omega
              have hD_conn : IsConnectedSet G D := by
                dsimp only [D]
                have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
                have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzw.symm
                have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hwc.symm
                have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self c (insert w ({z} : Finset V))) hxc
                have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self x (insert c (insert w ({z} : Finset V)))) hxy.symm
                rcases hy_good with hy1 | hy2
                · have h5 := isConnectedSet_insert_of_adj G h4 (mem_insert_self y (insert x (insert c (insert w ({z} : Finset V))))) hy1.symm
                  exact isConnectedSet_insert_of_adj G h5 (mem_insert_self s1 (insert y (insert x (insert c (insert w ({z} : Finset V)))))) hs12.symm
                · have h5 := isConnectedSet_insert_of_adj G h4 (mem_insert_self y (insert x (insert c (insert w ({z} : Finset V))))) hy2.symm
                  have h6 := isConnectedSet_insert_of_adj G h5 (mem_insert_self s2 (insert y (insert x (insert c (insert w ({z} : Finset V)))))) hs12
                  rw [Finset.insert_comm s1 s2 (insert y (insert x (insert c (insert w ({z} : Finset V)))))] at h6
                  exact h6
              have hD_dom : IsDomSet G D := by
                intro v
                by_cases hvz : v = z
                · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
                · by_cases hvw : v = w
                  · exact ⟨w, by simp [D], by rw [hvw]; exact mem_insert_self w (G.neighborFinset w)⟩
                  · by_cases hvx : v = x
                    · exact ⟨x, by simp [D], by rw [hvx]; exact mem_insert_self x (G.neighborFinset x)⟩
                    · by_cases hvy : v = y
                      · exact ⟨y, by simp [D], by rw [hvy]; exact mem_insert_self y (G.neighborFinset y)⟩
                      · by_cases hvc : v = c
                        · exact ⟨c, by simp [D], by rw [hvc]; exact mem_insert_self c (G.neighborFinset c)⟩
                        · by_cases hv1 : v = s1
                          · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
                          · by_cases hv2 : v = s2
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
                              have ht : t = i6 ∨ t = p ∨ t = q := fin3_cover i6 p q t hp_ne_i6.symm hq_ne_i6.symm hpq
                              rcases ht with h6 | hp' | hq'
                              · rcases hx_cover v (h6 ▸ hvt) with hvv | hxv | hv_miss
                                · exact ⟨x, by simp [D], by rw [hvv]; exact mem_insert_self x (G.neighborFinset x)⟩
                                · exact ⟨x, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v x).mpr hxv.symm)⟩
                                · by_cases hv_good : G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z
                                  · rcases hv_good with h1 | h2 | hz'
                                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                                    · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
                                    · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hz')⟩
                                  · have hvb : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 ∧ ¬ G.Adj v z :=
                                      ⟨(fun h => hv_good (Or.inl h)), (fun h => hv_good (Or.inr (Or.inl h))), (fun h => hv_good (Or.inr (Or.inr h)))⟩
                                    have hvvx_ne : v ≠ x := (Finset.mem_erase.mp (Finset.mem_filter.mp hv_miss).1).1
                                    have hvvx_miss : ¬ G.Adj v x := fun h => (Finset.mem_filter.mp hv_miss).2 h.symm
                                    have hvy_adj : G.Adj v y := delZ_s4_missed_adj G z hrest s1 s2 S hS_eq (fib i6) (hzF i6) hi6_6' (hclosed i6) v (h6 ▸ hvt) hvb x hx_i6 hvvx_ne.symm hvvx_miss y hyF (Or.inr hy_good) hy_ne_x
                                    exact ⟨y, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v y).mpr hvy_adj)⟩
                              · rcases hdom_p v (hp' ▸ hvt) with h1 | h2
                                · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                                · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
                              · rcases hdom_q v (hq' ▸ hvt) with h1 | h2
                                · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                                · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
              exact hcds D (by omega) hD_conn hD_dom
      · exact delZ_s4_k2_n15_336_nobad_contra G hConn z hrest hdz hLs hn15 S hzS f hno
          i6 p q hi6_6 hp3 hq3 hp_ne_i6.symm hq_ne_i6.symm hpq s1 s2 hS_eq hs12 (by simpa [fib] using hbad)
    · rw [hS_eq] at hyS
      rcases Finset.mem_insert.mp hyS with h1 | h2
      · exact False.elim (hx_ns.1 (h1 ▸ hxy))
      · have h2' : y = s2 := Finset.mem_singleton.mp h2
        exact False.elim (hx_ns.2 (h2' ▸ hxy))
    · exact False.elim (hy_ne_z hyz)

/-- `k = 2`, `n = 15`, multiset `(3,3,6)`, `¬ s₁ ~ s₂`: there is a vertex `d` adjacent to both
`s₁` and `s₂` (otherwise both size-3 fibers are forced into `N z`, contradicting `deg z < 4`). -/
lemma delZ_s4_k2_n15_336_double_vertex (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn15 : Fintype.card V = 15)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hge3 : ∀ i : Fin 3, 3 ≤ (delZ_s4_cutFiber z S f i).card)
    (hbig : ∃ i : Fin 3, (delZ_s4_cutFiber z S f i).card = 6)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V))
    (hns12 : ¬ G.Adj s1 s2) :
    ∃ d : V, G.Adj d s1 ∧ G.Adj d s2 := by
  classical
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hfib_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (fib i) (fib j) := fun i j hij =>
    Finset.disjoint_left.mpr fun w hwi hwj => by
      obtain ⟨h1, hf1⟩ := (mem_filter.mp hwi).2
      obtain ⟨h2, hf2⟩ := (mem_filter.mp hwj).2
      exact hij (hf1.symm.trans hf2)
  obtain ⟨i6, hi6_6⟩ := hbig
  have hi6_6' : (fib i6).card = 6 := by simpa [fib] using hi6_6
  have hge3' : ∀ i : Fin 3, 3 ≤ (fib i).card := fun i => by simpa [fib] using hge3 i
  have herase_card : (Finset.univ.erase i6).card = 2 := by
    rw [Finset.card_erase_of_mem (mem_univ i6), card_univ, Fintype.card_fin]
  obtain ⟨p, q, hpq, herase_eq⟩ := Finset.card_eq_two.mp herase_card
  have hp_er : p ∈ Finset.univ.erase i6 := by rw [herase_eq]; exact mem_insert_self _ _
  have hq_er : q ∈ Finset.univ.erase i6 := by rw [herase_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hp_ne_i6 : p ≠ i6 := (Finset.mem_erase.mp hp_er).1
  have hq_ne_i6 : q ≠ i6 := (Finset.mem_erase.mp hq_er).1
  have hsum6 : (fib i6).card + (fib p).card + (fib q).card = 12 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i6)
    rw [herase_eq] at h1
    have h2 : ∑ t ∈ ({p, q} : Finset (Fin 3)), (fib t).card = (fib p).card + (fib q).card := by
      rw [Finset.sum_insert (by rw [Finset.mem_singleton]; exact hpq)]; simp
    have hsum : ∑ i : Fin 3, (fib i).card = 12 := by
      have h := delZ_s4_cutFiber_sum_card z S f hzS
      have h12 : Fintype.card V - 1 - S.card = 12 := by omega
      simpa [fib] using h.trans h12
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
  by_contra hno_d; push_neg at hno_d
  have hp_z : ∀ v ∈ fib p, G.Adj z v := fun v hv => by
    have h12 := hdom2_p v hv
    rcases h12 with h1 | h2
    · have hn2 : ¬ G.Adj v s2 := hno_d v h1
      exact (delZ_s4_single_z3 G z hrest s1 s2 S hS_eq (fib p) hp3 (hzF p) (hclosed p) v hv h1 hn2).symm
    · have hn1 : ¬ G.Adj v s1 := fun h1 => (hno_d v h1) h2
      exact (delZ_s4_single_z3' G z hrest s1 s2 S hS_eq (fib p) hp3 (hzF p) (hclosed p) v hv h2 hn1).symm
  have hq_z : ∀ v ∈ fib q, G.Adj z v := fun v hv => by
    have h12 := hdom2_q v hv
    rcases h12 with h1 | h2
    · have hn2 : ¬ G.Adj v s2 := hno_d v h1
      exact (delZ_s4_single_z3 G z hrest s1 s2 S hS_eq (fib q) hq3 (hzF q) (hclosed q) v hv h1 hn2).symm
    · have hn1 : ¬ G.Adj v s1 := fun h1 => (hno_d v h1) h2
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

/-- `k = 2`, `n = 15`, multiset `(3,3,6)`, `¬ s₁ ~ s₂` with `z` *near* `{d, s₁, s₂}`
(`z ~ d ∨ z ~ s₁ ∨ z ~ s₂`) or `z` having a good neighbour. -/
theorem delZ_s4_k2_n15_336_nots12_zconn_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn15 : Fintype.card V = 15)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hge3 : ∀ i : Fin 3, 3 ≤ (delZ_s4_cutFiber z S f i).card)
    (hbig : ∃ i : Fin 3, (delZ_s4_cutFiber z S f i).card = 6)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V))
    (d : V) (hd1 : G.Adj d s1) (hd2 : G.Adj d s2)
    (hz_near : G.Adj z d ∨ G.Adj z s1 ∨ G.Adj z s2 ∨ (∃ w : V, G.Adj z w ∧ (G.Adj w s1 ∨ G.Adj w s2))) : False := by
  classical
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hs1z : s1 ≠ z := fun h => hzS (h ▸ hs1S)
  have hs2z : s2 ≠ z := fun h => hzS (h ▸ hs2S)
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
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hs2F : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S
  obtain ⟨i6, hi6_6⟩ := hbig
  have hi6_6' : (fib i6).card = 6 := by simpa [fib] using hi6_6
  have hge3' : ∀ i : Fin 3, 3 ≤ (fib i).card := fun i => by simpa [fib] using hge3 i
  have herase_card : (Finset.univ.erase i6).card = 2 := by
    rw [Finset.card_erase_of_mem (mem_univ i6), card_univ, Fintype.card_fin]
  obtain ⟨p, q, hpq, herase_eq⟩ := Finset.card_eq_two.mp herase_card
  have hp_er : p ∈ Finset.univ.erase i6 := by rw [herase_eq]; exact mem_insert_self _ _
  have hq_er : q ∈ Finset.univ.erase i6 := by rw [herase_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hp_ne_i6 : p ≠ i6 := (Finset.mem_erase.mp hp_er).1
  have hq_ne_i6 : q ≠ i6 := (Finset.mem_erase.mp hq_er).1
  have hsum6 : (fib i6).card + (fib p).card + (fib q).card = 12 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i6)
    rw [herase_eq] at h1
    have h2 : ∑ t ∈ ({p, q} : Finset (Fin 3)), (fib t).card = (fib p).card + (fib q).card := by
      rw [Finset.sum_insert (by rw [Finset.mem_singleton]; exact hpq)]; simp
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
  have hdom2_p : ∀ v ∈ fib p, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib p) hp3 (hzF p) (hclosed p) v hv
  have hdom2_q : ∀ v ∈ fib q, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib q) hq3 (hzF q) (hclosed q) v hv
  have h6n : (fib i6).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib i6).card)
  obtain ⟨x6, hx6⟩ := h6n
  obtain ⟨g, hg, b', hb', hgb'⟩ := delZ_s4_exists_edge_leaving G hConn (fib i6) hx6 (hzF i6)
  have hgood_g : G.Adj g s1 ∨ G.Adj g s2 ∨ G.Adj g z := by
    have hc := hclosed i6 g hg b' hgb'
    rcases hc with hF | hS | hz'
    · exact False.elim (hb' hF)
    · rw [hS_eq] at hS
      rcases Finset.mem_insert.mp hS with h1 | h2
      · exact Or.inl (h1 ▸ hgb')
      · have h2' : b' = s2 := Finset.mem_singleton.mp h2
        exact Or.inr (Or.inl (h2' ▸ hgb'))
    · exact Or.inr (Or.inr (hz' ▸ hgb'))
  have hgood_g_z : G.Adj g z ∨ G.Adj g s1 ∨ G.Adj g s2 := by
    rcases hgood_g with h1 | h2 | h3
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
    · exact Or.inl h3
  by_cases hbad : ∃ v0 ∈ fib i6, ¬ G.Adj v0 s1 ∧ ¬ G.Adj v0 s2 ∧ ¬ G.Adj v0 z
  · obtain ⟨v0, hv0_i6, hv0_bad⟩ := hbad
    have hf6 := delZ_s4_f6_dom_conn G hConn z hrest s1 s2 S hS_eq (fib i6) hi6_6' (hzF i6) (hclosed i6) v0 hv0_i6 hv0_bad g hg hgood_g
    have hcovered := hf6.1
    have hconn := hf6.2
    rcases hconn with hv0g | hx2
    · -- v0 ~ g: D = core ∪ {g, v0}
      by_cases hz_near' : G.Adj z d ∨ G.Adj z s1 ∨ G.Adj z s2
      · let D : Finset V := insert v0 (insert g (insert z (insert s2 (insert s1 ({d} : Finset V)))))
        have hD_card : D.card ≤ 7 := by
          dsimp only [D]
          have c1 := card_insert_le v0 (insert g (insert z (insert s2 (insert s1 ({d} : Finset V)))))
          have c2 := card_insert_le g (insert z (insert s2 (insert s1 ({d} : Finset V))))
          have c3 := card_insert_le z (insert s2 (insert s1 ({d} : Finset V)))
          have c4 := card_insert_le s2 (insert s1 ({d} : Finset V))
          have c5 := card_insert_le s1 ({d} : Finset V)
          rw [card_singleton] at c5; omega
        have hD_conn : IsConnectedSet G D := by
          dsimp only [D]
          have h0 : IsConnectedSet G ({d} : Finset V) := isConnectedSet_singleton G d
          have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self d) hd1.symm
          have h2 := isConnectedSet_insert_of_adj G h1 (by simp) hd2.symm
          have h3 : IsConnectedSet G (insert z (insert s2 (insert s1 ({d} : Finset V)))) := by
            rcases hz_near' with hzd | hzs1 | hzs2
            · exact isConnectedSet_insert_of_adj G h2 (by simp) hzd
            · exact isConnectedSet_insert_of_adj G h2 (by simp) hzs1
            · exact isConnectedSet_insert_of_adj G h2 (by simp) hzs2
          have h4 : IsConnectedSet G (insert g (insert z (insert s2 (insert s1 ({d} : Finset V))))) := by
            rcases hgood_g with hgs1 | hgs2 | hgz
            · exact isConnectedSet_insert_of_adj G h3 (by simp) hgs1
            · exact isConnectedSet_insert_of_adj G h3 (by simp) hgs2
            · exact isConnectedSet_insert_of_adj G h3 (by simp) hgz
          exact isConnectedSet_insert_of_adj G h4 (by simp) hv0g
        have hD_dom : IsDomSet G D := by
          intro v
          by_cases hvz : v = z
          · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
          · by_cases hvd : v = d
            · exact ⟨d, by simp [D], by rw [hvd]; exact mem_insert_self d (G.neighborFinset d)⟩
            · by_cases hvv0 : v = v0
              · exact ⟨v0, by simp [D], by rw [hvv0]; exact mem_insert_self v0 (G.neighborFinset v0)⟩
              · by_cases hvg : v = g
                · exact ⟨g, by simp [D], by rw [hvg]; exact mem_insert_self g (G.neighborFinset g)⟩
                · by_cases hv1 : v = s1
                  · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
                  · by_cases hv2 : v = s2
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
                      have ht : t = i6 ∨ t = p ∨ t = q := fin3_cover i6 p q t hp_ne_i6.symm hq_ne_i6.symm hpq
                      rcases ht with h6 | hp' | hq'
                      · rcases hcovered v (h6 ▸ hvt) with hvv | hv0v | hvg' | hvs1 | hvs2 | hvz'
                        · exact ⟨v0, by simp [D], by rw [hvv]; exact mem_insert_self v0 (G.neighborFinset v0)⟩
                        · exact ⟨v0, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v v0).mpr hv0v.symm)⟩
                        · exact ⟨g, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hvg')⟩
                        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                        · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                      · rcases hdom2_p v (hp' ▸ hvt) with h1 | h2
                        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
                      · rcases hdom2_q v (hq' ▸ hvt) with h1 | h2
                        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
        exact hcds D (by omega) hD_conn hD_dom
      · have hz_near_neg : ¬ G.Adj z d ∧ ¬ G.Adj z s1 ∧ ¬ G.Adj z s2 := by simpa [not_or] using hz_near'
        have hw_ex : ∃ w : V, G.Adj z w ∧ (G.Adj w s1 ∨ G.Adj w s2) := by
          rcases hz_near with hzd | hzs1 | hzs2 | hw
          · exact False.elim (hz_near_neg.1 hzd)
          · exact False.elim (hz_near_neg.2.1 hzs1)
          · exact False.elim (hz_near_neg.2.2 hzs2)
          · exact hw
        obtain ⟨w, hzw, hw⟩ := hw_ex
        let D : Finset V := insert v0 (insert g (insert s2 (insert s1 (insert d (insert w ({z} : Finset V))))))
        have hD_card : D.card ≤ 7 := by
          dsimp only [D]
          have c1 := card_insert_le v0 (insert g (insert s2 (insert s1 (insert d (insert w ({z} : Finset V))))))
          have c2 := card_insert_le g (insert s2 (insert s1 (insert d (insert w ({z} : Finset V)))))
          have c3 := card_insert_le s2 (insert s1 (insert d (insert w ({z} : Finset V))))
          have c4 := card_insert_le s1 (insert d (insert w ({z} : Finset V)))
          have c5 := card_insert_le d (insert w ({z} : Finset V))
          have c6 := card_insert_le w ({z} : Finset V)
          rw [card_singleton] at c6; omega
        have hD_conn : IsConnectedSet G D := by
          dsimp only [D]
          have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
          have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzw.symm
          rcases hw with hw1 | hw2
          · have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hw1.symm
            have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self s1 (insert w ({z} : Finset V))) hd1
            rw [← Finset.insert_comm s1 d (insert w ({z} : Finset V))] at h3
            have h4 := isConnectedSet_insert_of_adj G h3 (by simp) hd2.symm
            have h5 : IsConnectedSet G (insert g (insert s2 (insert s1 (insert d (insert w ({z} : Finset V)))))) := by
              rcases hgood_g with hgs1 | hgs2 | hgz
              · exact isConnectedSet_insert_of_adj G h4 (by simp) hgs1
              · exact isConnectedSet_insert_of_adj G h4 (by simp) hgs2
              · exact isConnectedSet_insert_of_adj G h4 (by simp) hgz
            exact isConnectedSet_insert_of_adj G h5 (by simp) hv0g
          · have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hw2.symm
            have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self s2 (insert w ({z} : Finset V))) hd2
            rw [← Finset.insert_comm s2 d (insert w ({z} : Finset V))] at h3
            have h4 := isConnectedSet_insert_of_adj G h3 (by simp) hd1.symm
            rw [Finset.insert_comm s1 s2 (insert d (insert w ({z} : Finset V)))] at h4
            have h5 : IsConnectedSet G (insert g (insert s2 (insert s1 (insert d (insert w ({z} : Finset V)))))) := by
              rcases hgood_g with hgs1 | hgs2 | hgz
              · exact isConnectedSet_insert_of_adj G h4 (by simp) hgs1
              · exact isConnectedSet_insert_of_adj G h4 (by simp) hgs2
              · exact isConnectedSet_insert_of_adj G h4 (by simp) hgz
            exact isConnectedSet_insert_of_adj G h5 (by simp) hv0g
        have hD_dom : IsDomSet G D := by
          intro v
          by_cases hvz : v = z
          · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
          · by_cases hvw : v = w
            · exact ⟨w, by simp [D], by rw [hvw]; exact mem_insert_self w (G.neighborFinset w)⟩
            · by_cases hvd : v = d
              · exact ⟨d, by simp [D], by rw [hvd]; exact mem_insert_self d (G.neighborFinset d)⟩
              · by_cases hvv0 : v = v0
                · exact ⟨v0, by simp [D], by rw [hvv0]; exact mem_insert_self v0 (G.neighborFinset v0)⟩
                · by_cases hvg : v = g
                  · exact ⟨g, by simp [D], by rw [hvg]; exact mem_insert_self g (G.neighborFinset g)⟩
                  · by_cases hv1 : v = s1
                    · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
                    · by_cases hv2 : v = s2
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
                        have ht : t = i6 ∨ t = p ∨ t = q := fin3_cover i6 p q t hp_ne_i6.symm hq_ne_i6.symm hpq
                        rcases ht with h6 | hp' | hq'
                        · rcases hcovered v (h6 ▸ hvt) with hvv | hv0v | hvg' | hvs1 | hvs2 | hvz'
                          · exact ⟨v0, by simp [D], by rw [hvv]; exact mem_insert_self v0 (G.neighborFinset v0)⟩
                          · exact ⟨v0, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v v0).mpr hv0v.symm)⟩
                          · exact ⟨g, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hvg')⟩
                          · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                          · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                          · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                        · rcases hdom2_p v (hp' ▸ hvt) with h1 | h2
                          · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                          · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
                        · rcases hdom2_q v (hq' ▸ hvt) with h1 | h2
                          · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                          · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
        exact hcds D (by omega) hD_conn hD_dom
    · -- v0 ~ x2 ~ {g, s1, s2, z}
      obtain ⟨x2, hx2F, hx2_ne_g, hx2_ne_v0, hv0x2, hx2good⟩ := hx2
      by_cases hx2s : G.Adj x2 s1 ∨ G.Adj x2 s2 ∨ G.Adj x2 z
      · -- x2 good: D = core ∪ {x2, v0}
        have hf6_x2 := delZ_s4_f6_dom_conn G hConn z hrest s1 s2 S hS_eq (fib i6) hi6_6' (hzF i6) (hclosed i6) v0 hv0_i6 hv0_bad x2 hx2F hx2s
        have hcovered2 := hf6_x2.1
        by_cases hz_near' : G.Adj z d ∨ G.Adj z s1 ∨ G.Adj z s2
        · let D : Finset V := insert v0 (insert x2 (insert z (insert s2 (insert s1 ({d} : Finset V)))))
          have hD_card : D.card ≤ 7 := by
            dsimp only [D]
            have c1 := card_insert_le v0 (insert x2 (insert z (insert s2 (insert s1 ({d} : Finset V)))))
            have c2 := card_insert_le x2 (insert z (insert s2 (insert s1 ({d} : Finset V))))
            have c3 := card_insert_le z (insert s2 (insert s1 ({d} : Finset V)))
            have c4 := card_insert_le s2 (insert s1 ({d} : Finset V))
            have c5 := card_insert_le s1 ({d} : Finset V)
            rw [card_singleton] at c5; omega
          have hD_conn : IsConnectedSet G D := by
            dsimp only [D]
            have h0 : IsConnectedSet G ({d} : Finset V) := isConnectedSet_singleton G d
            have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self d) hd1.symm
            have h2 := isConnectedSet_insert_of_adj G h1 (by simp) hd2.symm
            have h3 : IsConnectedSet G (insert z (insert s2 (insert s1 ({d} : Finset V)))) := by
              rcases hz_near' with hzd | hzs1 | hzs2
              · exact isConnectedSet_insert_of_adj G h2 (by simp) hzd
              · exact isConnectedSet_insert_of_adj G h2 (by simp) hzs1
              · exact isConnectedSet_insert_of_adj G h2 (by simp) hzs2
            have h4 : IsConnectedSet G (insert x2 (insert z (insert s2 (insert s1 ({d} : Finset V))))) := by
              rcases hx2s with hx2s1 | hx2s2 | hx2z
              · exact isConnectedSet_insert_of_adj G h3 (by simp) hx2s1
              · exact isConnectedSet_insert_of_adj G h3 (by simp) hx2s2
              · exact isConnectedSet_insert_of_adj G h3 (by simp) hx2z
            exact isConnectedSet_insert_of_adj G h4 (by simp) hv0x2
          have hD_dom : IsDomSet G D := by
            intro v
            by_cases hvz : v = z
            · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
            · by_cases hvd : v = d
              · exact ⟨d, by simp [D], by rw [hvd]; exact mem_insert_self d (G.neighborFinset d)⟩
              · by_cases hvv0 : v = v0
                · exact ⟨v0, by simp [D], by rw [hvv0]; exact mem_insert_self v0 (G.neighborFinset v0)⟩
                · by_cases hvx2 : v = x2
                  · exact ⟨x2, by simp [D], by rw [hvx2]; exact mem_insert_self x2 (G.neighborFinset x2)⟩
                  · by_cases hv1 : v = s1
                    · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
                    · by_cases hv2 : v = s2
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
                        have ht : t = i6 ∨ t = p ∨ t = q := fin3_cover i6 p q t hp_ne_i6.symm hq_ne_i6.symm hpq
                        rcases ht with h6 | hp' | hq'
                        · rcases hcovered2 v (h6 ▸ hvt) with hvv | hv0v | hvx2' | hvs1 | hvs2 | hvz'
                          · exact ⟨v0, by simp [D], by rw [hvv]; exact mem_insert_self v0 (G.neighborFinset v0)⟩
                          · exact ⟨v0, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v v0).mpr hv0v.symm)⟩
                          · exact ⟨x2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr hvx2')⟩
                          · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                          · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                          · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                        · rcases hdom2_p v (hp' ▸ hvt) with h1 | h2
                          · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                          · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
                        · rcases hdom2_q v (hq' ▸ hvt) with h1 | h2
                          · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                          · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
          exact hcds D (by omega) hD_conn hD_dom
        · have hz_near_neg : ¬ G.Adj z d ∧ ¬ G.Adj z s1 ∧ ¬ G.Adj z s2 := by simpa [not_or] using hz_near'
          have hw_ex : ∃ w : V, G.Adj z w ∧ (G.Adj w s1 ∨ G.Adj w s2) := by
            rcases hz_near with hzd | hzs1 | hzs2 | hw
            · exact False.elim (hz_near_neg.1 hzd)
            · exact False.elim (hz_near_neg.2.1 hzs1)
            · exact False.elim (hz_near_neg.2.2 hzs2)
            · exact hw
          obtain ⟨w, hzw, hw⟩ := hw_ex
          let D : Finset V := insert v0 (insert x2 (insert s2 (insert s1 (insert d (insert w ({z} : Finset V))))))
          have hD_card : D.card ≤ 7 := by
            dsimp only [D]
            have c1 := card_insert_le v0 (insert x2 (insert s2 (insert s1 (insert d (insert w ({z} : Finset V))))))
            have c2 := card_insert_le x2 (insert s2 (insert s1 (insert d (insert w ({z} : Finset V)))))
            have c3 := card_insert_le s2 (insert s1 (insert d (insert w ({z} : Finset V))))
            have c4 := card_insert_le s1 (insert d (insert w ({z} : Finset V)))
            have c5 := card_insert_le d (insert w ({z} : Finset V))
            have c6 := card_insert_le w ({z} : Finset V)
            rw [card_singleton] at c6; omega
          have hD_conn : IsConnectedSet G D := by
            dsimp only [D]
            have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
            have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzw.symm
            rcases hw with hw1 | hw2
            · have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hw1.symm
              have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self s1 (insert w ({z} : Finset V))) hd1
              rw [← Finset.insert_comm s1 d (insert w ({z} : Finset V))] at h3
              have h4 := isConnectedSet_insert_of_adj G h3 (by simp) hd2.symm
              have h5 : IsConnectedSet G (insert x2 (insert s2 (insert s1 (insert d (insert w ({z} : Finset V)))))) := by
                rcases hx2s with hx2s1 | hx2s2 | hx2z
                · exact isConnectedSet_insert_of_adj G h4 (by simp) hx2s1
                · exact isConnectedSet_insert_of_adj G h4 (by simp) hx2s2
                · exact isConnectedSet_insert_of_adj G h4 (by simp) hx2z
              exact isConnectedSet_insert_of_adj G h5 (by simp) hv0x2
            · have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hw2.symm
              have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self s2 (insert w ({z} : Finset V))) hd2
              rw [← Finset.insert_comm s2 d (insert w ({z} : Finset V))] at h3
              have h4 := isConnectedSet_insert_of_adj G h3 (by simp) hd1.symm
              rw [Finset.insert_comm s1 s2 (insert d (insert w ({z} : Finset V)))] at h4
              have h5 : IsConnectedSet G (insert x2 (insert s2 (insert s1 (insert d (insert w ({z} : Finset V)))))) := by
                rcases hx2s with hx2s1 | hx2s2 | hx2z
                · exact isConnectedSet_insert_of_adj G h4 (by simp) hx2s1
                · exact isConnectedSet_insert_of_adj G h4 (by simp) hx2s2
                · exact isConnectedSet_insert_of_adj G h4 (by simp) hx2z
              exact isConnectedSet_insert_of_adj G h5 (by simp) hv0x2
          have hD_dom : IsDomSet G D := by
            intro v
            by_cases hvz : v = z
            · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
            · by_cases hvw : v = w
              · exact ⟨w, by simp [D], by rw [hvw]; exact mem_insert_self w (G.neighborFinset w)⟩
              · by_cases hvd : v = d
                · exact ⟨d, by simp [D], by rw [hvd]; exact mem_insert_self d (G.neighborFinset d)⟩
                · by_cases hvv0 : v = v0
                  · exact ⟨v0, by simp [D], by rw [hvv0]; exact mem_insert_self v0 (G.neighborFinset v0)⟩
                  · by_cases hvx2 : v = x2
                    · exact ⟨x2, by simp [D], by rw [hvx2]; exact mem_insert_self x2 (G.neighborFinset x2)⟩
                    · by_cases hv1 : v = s1
                      · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
                      · by_cases hv2 : v = s2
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
                          have ht : t = i6 ∨ t = p ∨ t = q := fin3_cover i6 p q t hp_ne_i6.symm hq_ne_i6.symm hpq
                          rcases ht with h6 | hp' | hq'
                          · rcases hcovered2 v (h6 ▸ hvt) with hvv | hv0v | hvx2' | hvs1 | hvs2 | hvz'
                            · exact ⟨v0, by simp [D], by rw [hvv]; exact mem_insert_self v0 (G.neighborFinset v0)⟩
                            · exact ⟨v0, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v v0).mpr hv0v.symm)⟩
                            · exact ⟨x2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr hvx2')⟩
                            · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                            · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                            · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                          · rcases hdom2_p v (hp' ▸ hvt) with h1 | h2
                            · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                            · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
                          · rcases hdom2_q v (hq' ▸ hvt) with h1 | h2
                            · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                            · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
          exact hcds D (by omega) hD_conn hD_dom
      · -- x2 bad (x2 ~ g only): D = core ∪ {g, x2}
        have hx2bad : ¬ G.Adj x2 s1 ∧ ¬ G.Adj x2 s2 ∧ ¬ G.Adj x2 z :=
          ⟨(fun h => hx2s (Or.inl h)), (fun h => hx2s (Or.inr (Or.inl h))), (fun h => hx2s (Or.inr (Or.inr h)))⟩
        have hx2g : G.Adj x2 g := by
          rcases hx2good with hxg | hxs
          · exact hxg
          · exact False.elim (hx2s hxs)
        have hx2_dom := delZ_s4_size6_bad_dom G z hrest s1 s2 S hS_eq (fib i6) (hzF i6) hi6_6' (hclosed i6) x2 hx2F hx2bad.1 hx2bad.2.1 hx2bad.2.2
        have hx2_cover := hx2_dom.2
        have hg_ne_x2 : g ≠ x2 := hx2_ne_g.symm
        by_cases hz_near' : G.Adj z d ∨ G.Adj z s1 ∨ G.Adj z s2
        · let D : Finset V := insert x2 (insert g (insert z (insert s2 (insert s1 ({d} : Finset V)))))
          have hD_card : D.card ≤ 7 := by
            dsimp only [D]
            have c1 := card_insert_le x2 (insert g (insert z (insert s2 (insert s1 ({d} : Finset V)))))
            have c2 := card_insert_le g (insert z (insert s2 (insert s1 ({d} : Finset V))))
            have c3 := card_insert_le z (insert s2 (insert s1 ({d} : Finset V)))
            have c4 := card_insert_le s2 (insert s1 ({d} : Finset V))
            have c5 := card_insert_le s1 ({d} : Finset V)
            rw [card_singleton] at c5; omega
          have hD_conn : IsConnectedSet G D := by
            dsimp only [D]
            have h0 : IsConnectedSet G ({d} : Finset V) := isConnectedSet_singleton G d
            have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self d) hd1.symm
            have h2 := isConnectedSet_insert_of_adj G h1 (by simp) hd2.symm
            have h3 : IsConnectedSet G (insert z (insert s2 (insert s1 ({d} : Finset V)))) := by
              rcases hz_near' with hzd | hzs1 | hzs2
              · exact isConnectedSet_insert_of_adj G h2 (by simp) hzd
              · exact isConnectedSet_insert_of_adj G h2 (by simp) hzs1
              · exact isConnectedSet_insert_of_adj G h2 (by simp) hzs2
            have h4 : IsConnectedSet G (insert g (insert z (insert s2 (insert s1 ({d} : Finset V))))) := by
              rcases hgood_g with hgs1 | hgs2 | hgz
              · exact isConnectedSet_insert_of_adj G h3 (by simp) hgs1
              · exact isConnectedSet_insert_of_adj G h3 (by simp) hgs2
              · exact isConnectedSet_insert_of_adj G h3 (by simp) hgz
            exact isConnectedSet_insert_of_adj G h4 (by simp) hx2g
          have hD_dom : IsDomSet G D := by
            intro v
            by_cases hvz : v = z
            · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
            · by_cases hvd : v = d
              · exact ⟨d, by simp [D], by rw [hvd]; exact mem_insert_self d (G.neighborFinset d)⟩
              · by_cases hvx2 : v = x2
                · exact ⟨x2, by simp [D], by rw [hvx2]; exact mem_insert_self x2 (G.neighborFinset x2)⟩
                · by_cases hvg : v = g
                  · exact ⟨g, by simp [D], by rw [hvg]; exact mem_insert_self g (G.neighborFinset g)⟩
                  · by_cases hv1 : v = s1
                    · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
                    · by_cases hv2 : v = s2
                      · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
                      · have hvS : v ∉ S := by
                          intro h; rw [hS_eq] at h
                          rcases Finset.mem_insert.mp h with rfl | hx2'
                          · exact hv1 rfl
                          · exact hv2 (Finset.mem_singleton.mp hx2')
                        have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                        let t : Fin 3 := f ⟨v, hvn⟩
                        have hvt : v ∈ fib t := by
                          dsimp only [fib, delZ_s4_cutFiber]; refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                        have ht : t = i6 ∨ t = p ∨ t = q := fin3_cover i6 p q t hp_ne_i6.symm hq_ne_i6.symm hpq
                        rcases ht with h6 | hp' | hq'
                        · rcases hx2_cover v (h6 ▸ hvt) with hvv | hx2v | hv_miss
                          · exact ⟨x2, by simp [D], by rw [hvv]; exact mem_insert_self x2 (G.neighborFinset x2)⟩
                          · exact ⟨x2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr hx2v.symm)⟩
                          · by_cases hv_good : G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z
                            · rcases hv_good with h1 | h2 | hz'
                              · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                              · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
                              · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hz')⟩
                            · have hvb : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 ∧ ¬ G.Adj v z :=
                                ⟨(fun h => hv_good (Or.inl h)), (fun h => hv_good (Or.inr (Or.inl h))), (fun h => hv_good (Or.inr (Or.inr h)))⟩
                              have hvvx2_ne : v ≠ x2 := (Finset.mem_erase.mp (Finset.mem_filter.mp hv_miss).1).1
                              have hvvx2_miss : ¬ G.Adj v x2 := fun h => (Finset.mem_filter.mp hv_miss).2 h.symm
                              have hvg_adj : G.Adj v g := delZ_s4_missed_adj G z hrest s1 s2 S hS_eq (fib i6) (hzF i6) hi6_6' (hclosed i6) v (h6 ▸ hvt) hvb x2 hx2F hvvx2_ne.symm hvvx2_miss g hg hgood_g_z hg_ne_x2
                              exact ⟨g, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hvg_adj)⟩
                        · rcases hdom2_p v (hp' ▸ hvt) with h1 | h2
                          · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                          · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
                        · rcases hdom2_q v (hq' ▸ hvt) with h1 | h2
                          · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                          · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
          exact hcds D (by omega) hD_conn hD_dom
        · have hz_near_neg : ¬ G.Adj z d ∧ ¬ G.Adj z s1 ∧ ¬ G.Adj z s2 := by simpa [not_or] using hz_near'
          have hw_ex : ∃ w : V, G.Adj z w ∧ (G.Adj w s1 ∨ G.Adj w s2) := by
            rcases hz_near with hzd | hzs1 | hzs2 | hw
            · exact False.elim (hz_near_neg.1 hzd)
            · exact False.elim (hz_near_neg.2.1 hzs1)
            · exact False.elim (hz_near_neg.2.2 hzs2)
            · exact hw
          obtain ⟨w, hzw, hw⟩ := hw_ex
          let D : Finset V := insert x2 (insert g (insert s2 (insert s1 (insert d (insert w ({z} : Finset V))))))
          have hD_card : D.card ≤ 7 := by
            dsimp only [D]
            have c1 := card_insert_le x2 (insert g (insert s2 (insert s1 (insert d (insert w ({z} : Finset V))))))
            have c2 := card_insert_le g (insert s2 (insert s1 (insert d (insert w ({z} : Finset V)))))
            have c3 := card_insert_le s2 (insert s1 (insert d (insert w ({z} : Finset V))))
            have c4 := card_insert_le s1 (insert d (insert w ({z} : Finset V)))
            have c5 := card_insert_le d (insert w ({z} : Finset V))
            have c6 := card_insert_le w ({z} : Finset V)
            rw [card_singleton] at c6; omega
          have hD_conn : IsConnectedSet G D := by
            dsimp only [D]
            have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
            have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzw.symm
            rcases hw with hw1 | hw2
            · have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hw1.symm
              have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self s1 (insert w ({z} : Finset V))) hd1
              rw [← Finset.insert_comm s1 d (insert w ({z} : Finset V))] at h3
              have h4 := isConnectedSet_insert_of_adj G h3 (by simp) hd2.symm
              have h5 : IsConnectedSet G (insert g (insert s2 (insert s1 (insert d (insert w ({z} : Finset V)))))) := by
                rcases hgood_g with hgs1 | hgs2 | hgz
                · exact isConnectedSet_insert_of_adj G h4 (by simp) hgs1
                · exact isConnectedSet_insert_of_adj G h4 (by simp) hgs2
                · exact isConnectedSet_insert_of_adj G h4 (by simp) hgz
              exact isConnectedSet_insert_of_adj G h5 (by simp) hx2g
            · have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hw2.symm
              have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self s2 (insert w ({z} : Finset V))) hd2
              rw [← Finset.insert_comm s2 d (insert w ({z} : Finset V))] at h3
              have h4 := isConnectedSet_insert_of_adj G h3 (by simp) hd1.symm
              rw [Finset.insert_comm s1 s2 (insert d (insert w ({z} : Finset V)))] at h4
              have h5 : IsConnectedSet G (insert g (insert s2 (insert s1 (insert d (insert w ({z} : Finset V)))))) := by
                rcases hgood_g with hgs1 | hgs2 | hgz
                · exact isConnectedSet_insert_of_adj G h4 (by simp) hgs1
                · exact isConnectedSet_insert_of_adj G h4 (by simp) hgs2
                · exact isConnectedSet_insert_of_adj G h4 (by simp) hgz
              exact isConnectedSet_insert_of_adj G h5 (by simp) hx2g
          have hD_dom : IsDomSet G D := by
            intro v
            by_cases hvz : v = z
            · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
            · by_cases hvw : v = w
              · exact ⟨w, by simp [D], by rw [hvw]; exact mem_insert_self w (G.neighborFinset w)⟩
              · by_cases hvd : v = d
                · exact ⟨d, by simp [D], by rw [hvd]; exact mem_insert_self d (G.neighborFinset d)⟩
                · by_cases hvx2 : v = x2
                  · exact ⟨x2, by simp [D], by rw [hvx2]; exact mem_insert_self x2 (G.neighborFinset x2)⟩
                  · by_cases hvg : v = g
                    · exact ⟨g, by simp [D], by rw [hvg]; exact mem_insert_self g (G.neighborFinset g)⟩
                    · by_cases hv1 : v = s1
                      · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
                      · by_cases hv2 : v = s2
                        · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
                        · have hvS : v ∉ S := by
                            intro h; rw [hS_eq] at h
                            rcases Finset.mem_insert.mp h with rfl | hx2'
                            · exact hv1 rfl
                            · exact hv2 (Finset.mem_singleton.mp hx2')
                          have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                          let t : Fin 3 := f ⟨v, hvn⟩
                          have hvt : v ∈ fib t := by
                            dsimp only [fib, delZ_s4_cutFiber]; refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                          have ht : t = i6 ∨ t = p ∨ t = q := fin3_cover i6 p q t hp_ne_i6.symm hq_ne_i6.symm hpq
                          rcases ht with h6 | hp' | hq'
                          · rcases hx2_cover v (h6 ▸ hvt) with hvv | hx2v | hv_miss
                            · exact ⟨x2, by simp [D], by rw [hvv]; exact mem_insert_self x2 (G.neighborFinset x2)⟩
                            · exact ⟨x2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr hx2v.symm)⟩
                            · by_cases hv_good : G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z
                              · rcases hv_good with h1 | h2 | hz'
                                · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                                · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
                                · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hz')⟩
                              · have hvb : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 ∧ ¬ G.Adj v z :=
                                  ⟨(fun h => hv_good (Or.inl h)), (fun h => hv_good (Or.inr (Or.inl h))), (fun h => hv_good (Or.inr (Or.inr h)))⟩
                                have hvvx2_ne : v ≠ x2 := (Finset.mem_erase.mp (Finset.mem_filter.mp hv_miss).1).1
                                have hvvx2_miss : ¬ G.Adj v x2 := fun h => (Finset.mem_filter.mp hv_miss).2 h.symm
                                have hvg_adj : G.Adj v g := delZ_s4_missed_adj G z hrest s1 s2 S hS_eq (fib i6) (hzF i6) hi6_6' (hclosed i6) v (h6 ▸ hvt) hvb x2 hx2F hvvx2_ne.symm hvvx2_miss g hg hgood_g_z hg_ne_x2
                                exact ⟨g, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hvg_adj)⟩
                          · rcases hdom2_p v (hp' ▸ hvt) with h1 | h2
                            · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                            · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
                          · rcases hdom2_q v (hq' ▸ hvt) with h1 | h2
                            · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                            · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
          exact hcds D (by omega) hD_conn hD_dom
  · -- no bad: F6 all-good
    have hdom6_nobad : ∀ v ∈ fib i6, G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z := fun v hv => by
      by_contra hmiss; push_neg at hmiss
      exact hbad ⟨v, hv, hmiss⟩
    by_cases hz_near' : G.Adj z d ∨ G.Adj z s1 ∨ G.Adj z s2
    · let D : Finset V := insert z (insert s2 (insert s1 ({d} : Finset V)))
      have hD_card : D.card ≤ 7 := by
        dsimp only [D]
        have c1 := card_insert_le z (insert s2 (insert s1 ({d} : Finset V)))
        have c2 := card_insert_le s2 (insert s1 ({d} : Finset V))
        have c3 := card_insert_le s1 ({d} : Finset V)
        rw [card_singleton] at c3; omega
      have hD_conn : IsConnectedSet G D := by
        dsimp only [D]
        have h0 : IsConnectedSet G ({d} : Finset V) := isConnectedSet_singleton G d
        have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self d) hd1.symm
        have h2 := isConnectedSet_insert_of_adj G h1 (by simp) hd2.symm
        rcases hz_near' with hzd | hzs1 | hzs2
        · exact isConnectedSet_insert_of_adj G h2 (by simp) hzd
        · exact isConnectedSet_insert_of_adj G h2 (by simp) hzs1
        · exact isConnectedSet_insert_of_adj G h2 (by simp) hzs2
      have hD_dom : IsDomSet G D := by
        intro v
        by_cases hvz : v = z
        · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
        · by_cases hvd : v = d
          · exact ⟨d, by simp [D], by rw [hvd]; exact mem_insert_self d (G.neighborFinset d)⟩
          · by_cases hv1 : v = s1
            · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
            · by_cases hv2 : v = s2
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
                have ht : t = i6 ∨ t = p ∨ t = q := fin3_cover i6 p q t hp_ne_i6.symm hq_ne_i6.symm hpq
                rcases ht with h6 | hp' | hq'
                · rcases hdom6_nobad v (h6 ▸ hvt) with hvs1 | hvs2 | hvz'
                  · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                  · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                  · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                · rcases hdom2_p v (hp' ▸ hvt) with h1 | h2
                  · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                  · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
                · rcases hdom2_q v (hq' ▸ hvt) with h1 | h2
                  · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                  · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
      exact hcds D (by omega) hD_conn hD_dom
    · have hz_near_neg : ¬ G.Adj z d ∧ ¬ G.Adj z s1 ∧ ¬ G.Adj z s2 := by simpa [not_or] using hz_near'
      have hw_ex : ∃ w : V, G.Adj z w ∧ (G.Adj w s1 ∨ G.Adj w s2) := by
        rcases hz_near with hzd | hzs1 | hzs2 | hw
        · exact False.elim (hz_near_neg.1 hzd)
        · exact False.elim (hz_near_neg.2.1 hzs1)
        · exact False.elim (hz_near_neg.2.2 hzs2)
        · exact hw
      obtain ⟨w, hzw, hw⟩ := hw_ex
      let D : Finset V := insert s2 (insert s1 (insert d (insert w ({z} : Finset V))))
      have hD_card : D.card ≤ 7 := by
        dsimp only [D]
        have c1 := card_insert_le s2 (insert s1 (insert d (insert w ({z} : Finset V))))
        have c2 := card_insert_le s1 (insert d (insert w ({z} : Finset V)))
        have c3 := card_insert_le d (insert w ({z} : Finset V))
        have c4 := card_insert_le w ({z} : Finset V)
        rw [card_singleton] at c4; omega
      have hD_conn : IsConnectedSet G D := by
        dsimp only [D]
        have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
        have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzw.symm
        rcases hw with hw1 | hw2
        · have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hw1.symm
          have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self s1 (insert w ({z} : Finset V))) hd1
          rw [← Finset.insert_comm s1 d (insert w ({z} : Finset V))] at h3
          exact isConnectedSet_insert_of_adj G h3 (by simp) hd2.symm
        · have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hw2.symm
          have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self s2 (insert w ({z} : Finset V))) hd2
          rw [← Finset.insert_comm s2 d (insert w ({z} : Finset V))] at h3
          have h4 := isConnectedSet_insert_of_adj G h3 (by simp) hd1.symm
          rw [Finset.insert_comm s1 s2 (insert d (insert w ({z} : Finset V)))] at h4
          exact h4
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
                · have hvS : v ∉ S := by
                    intro h; rw [hS_eq] at h
                    rcases Finset.mem_insert.mp h with rfl | hx2
                    · exact hv1 rfl
                    · exact hv2 (Finset.mem_singleton.mp hx2)
                  have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                  let t : Fin 3 := f ⟨v, hvn⟩
                  have hvt : v ∈ fib t := by
                    dsimp only [fib, delZ_s4_cutFiber]; refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                  have ht : t = i6 ∨ t = p ∨ t = q := fin3_cover i6 p q t hp_ne_i6.symm hq_ne_i6.symm hpq
                  rcases ht with h6 | hp' | hq'
                  · rcases hdom6_nobad v (h6 ▸ hvt) with hvs1 | hvs2 | hvz'
                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                    · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                    · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                  · rcases hdom2_p v (hp' ▸ hvt) with h1 | h2
                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                    · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
                  · rcases hdom2_q v (hq' ▸ hvt) with h1 | h2
                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                    · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
      exact hcds D (by omega) hD_conn hD_dom

/-- Size-6 connector (`s₁`-anchored): `u ~ z`, `u ~̸ s₁,s₂`, `u ~̸ g`, `g ~ s₁`, `g ~̸ z` ⇒ there
is a neighbor `x` of `u` in the size-6 fiber with `x ~ s₁ ∨ x ~ s₂ ∨ x ~ g`. If no such `x`
existed, `N(u) ∩ F` (of size ≥ 3) and `N(g) ∩ F` would be disjoint subsets of `F \ {u,g}` (size
4), so `|N(g) ∩ F| ≤ 1` and `deg g ≤ 3 < 4`. -/
lemma delZ_s4_size6_connector_s1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (s1 s2 : V) (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (F : Finset V) (hF6 : F.card = 6) (hzF : z ∉ F)
    (hclosed : ∀ v ∈ F, ∀ w : V, G.Adj v w → w ∈ F ∨ w ∈ S ∨ w = z)
    (u g : V) (hu : u ∈ F) (hg : g ∈ F) (hug : ¬ G.Adj u g)
    (huz : G.Adj u z) (hu1 : ¬ G.Adj u s1) (hu2 : ¬ G.Adj u s2)
    (hg1 : G.Adj g s1) (hgz : ¬ G.Adj g z) :
    ∃ x, x ∈ F ∧ G.Adj u x ∧ (G.Adj x s1 ∨ G.Adj x s2 ∨ G.Adj x g) := by
  classical
  have huz_ne : u ≠ z := huz.ne
  have hg_ne_z : g ≠ z := fun h => hzF (h ▸ hg)
  have hu_ne_g : u ≠ g := fun h => hu1 (h ▸ hg1)
  by_contra hno
  have hno' : ∀ x, x ∈ F → G.Adj u x → ¬ (G.Adj x s1 ∨ G.Adj x s2 ∨ G.Adj x g) := by
    intro x hxF hux hgood
    exact hno ⟨x, hxF, hux, hgood⟩
  have hu_internal : 3 ≤ (G.neighborFinset u ∩ F).card := by
    have hsub : G.neighborFinset u ⊆ (G.neighborFinset u ∩ F) ∪ ({z} : Finset V) := fun w hw => by
      have hadj := (G.mem_neighborFinset u w).mp hw
      have hc := hclosed u hu w hadj
      rcases hc with hF' | hS | hz
      · exact mem_union_left _ (mem_inter.mpr ⟨hw, hF'⟩)
      · rw [hS_eq] at hS
        rcases Finset.mem_insert.mp hS with h1 | h2
        · exact False.elim (hu1 (h1 ▸ hadj))
        · have h2' : w = s2 := Finset.mem_singleton.mp h2
          exact False.elim (hu2 (h2' ▸ hadj))
      · exact hz ▸ mem_union_right _ (by simp [hz])
    have hdeg : 4 ≤ (G.neighborFinset u).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest u huz_ne
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_singleton] at hle
    omega
  have hdisj : Disjoint (G.neighborFinset u ∩ F) (G.neighborFinset g ∩ F) := by
    apply Finset.disjoint_left.mpr
    intro w hwu hwg
    have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_inter.mp hwu).1
    have hgw : G.Adj g w := (G.mem_neighborFinset g w).mp (Finset.mem_inter.mp hwg).1
    have hwF : w ∈ F := (Finset.mem_inter.mp hwu).2
    have hno_w := hno' w hwF huw
    exact hno_w (Or.inr (Or.inr hgw.symm))
  have hu_sub : G.neighborFinset u ∩ F ⊆ (F.erase u).erase g := fun w hw => by
    have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_inter.mp hw).1
    have hwF : w ∈ F := (Finset.mem_inter.mp hw).2
    have hwg : w ≠ g := fun h => hug (h ▸ hadj)
    have hwu : w ≠ u := fun h => G.irrefl (h ▸ hadj)
    exact Finset.mem_erase.mpr ⟨hwg, Finset.mem_erase.mpr ⟨hwu, hwF⟩⟩
  have hg_sub : G.neighborFinset g ∩ F ⊆ (F.erase u).erase g := fun w hw => by
    have hadj : G.Adj g w := (G.mem_neighborFinset g w).mp (Finset.mem_inter.mp hw).1
    have hwF : w ∈ F := (Finset.mem_inter.mp hw).2
    have hwg : w ≠ g := fun h => G.irrefl (h ▸ hadj)
    have hwu : w ≠ u := fun h => hug (h ▸ hadj).symm
    exact Finset.mem_erase.mpr ⟨hwg, Finset.mem_erase.mpr ⟨hwu, hwF⟩⟩
  have hcard4 : ((F.erase u).erase g).card = 4 := by
    have hg_er : g ∈ F.erase u := Finset.mem_erase.mpr ⟨(fun h => hu1 (h ▸ hg1)), hg⟩
    rw [Finset.card_erase_of_mem hg_er, Finset.card_erase_of_mem hu, hF6]
  have hunion : (G.neighborFinset u ∩ F) ∪ (G.neighborFinset g ∩ F) ⊆ (F.erase u).erase g := by
    intro w hw; rcases Finset.mem_union.mp hw with h | h
    · exact hu_sub h
    · exact hg_sub h
  have hg_le1 : (G.neighborFinset g ∩ F).card ≤ 1 := by
    have hc := card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj, hcard4] at hc
    omega
  have hg_deg_le3 : (G.neighborFinset g).card ≤ 3 := by
    have hsub : G.neighborFinset g ⊆ (G.neighborFinset g ∩ F) ∪ ({s1, s2} : Finset V) := fun w hw => by
      have hadj := (G.mem_neighborFinset g w).mp hw
      have hc := hclosed g hg w hadj
      rcases hc with hF' | hS | hz
      · exact mem_union_left _ (mem_inter.mpr ⟨hw, hF'⟩)
      · rw [hS_eq] at hS; exact mem_union_right _ hS
      · exact False.elim (hgz (hz ▸ hadj))
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    have hs2c : ({s1, s2} : Finset V).card ≤ 2 := by
      have c1 := card_insert_le s1 ({s2} : Finset V)
      rw [card_singleton] at c1; omega
    omega
  have hdeg_g : 4 ≤ (G.neighborFinset g).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest g hg_ne_z
  omega

/-- Size-6 connector (`s₂`-anchored): symmetric of `delZ_s4_size6_connector_s1`. -/
lemma delZ_s4_size6_connector_s2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (s1 s2 : V) (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (F : Finset V) (hF6 : F.card = 6) (hzF : z ∉ F)
    (hclosed : ∀ v ∈ F, ∀ w : V, G.Adj v w → w ∈ F ∨ w ∈ S ∨ w = z)
    (u g : V) (hu : u ∈ F) (hg : g ∈ F) (hug : ¬ G.Adj u g)
    (huz : G.Adj u z) (hu1 : ¬ G.Adj u s1) (hu2 : ¬ G.Adj u s2)
    (hg2 : G.Adj g s2) (hgz : ¬ G.Adj g z) :
    ∃ x, x ∈ F ∧ G.Adj u x ∧ (G.Adj x s1 ∨ G.Adj x s2 ∨ G.Adj x g) := by
  classical
  have huz_ne : u ≠ z := huz.ne
  have hg_ne_z : g ≠ z := fun h => hzF (h ▸ hg)
  have hu_ne_g : u ≠ g := fun h => hu2 (h ▸ hg2)
  by_contra hno
  have hno' : ∀ x, x ∈ F → G.Adj u x → ¬ (G.Adj x s1 ∨ G.Adj x s2 ∨ G.Adj x g) := by
    intro x hxF hux hgood
    exact hno ⟨x, hxF, hux, hgood⟩
  have hu_internal : 3 ≤ (G.neighborFinset u ∩ F).card := by
    have hsub : G.neighborFinset u ⊆ (G.neighborFinset u ∩ F) ∪ ({z} : Finset V) := fun w hw => by
      have hadj := (G.mem_neighborFinset u w).mp hw
      have hc := hclosed u hu w hadj
      rcases hc with hF' | hS | hz
      · exact mem_union_left _ (mem_inter.mpr ⟨hw, hF'⟩)
      · rw [hS_eq] at hS
        rcases Finset.mem_insert.mp hS with h1 | h2
        · exact False.elim (hu1 (h1 ▸ hadj))
        · have h2' : w = s2 := Finset.mem_singleton.mp h2
          exact False.elim (hu2 (h2' ▸ hadj))
      · exact hz ▸ mem_union_right _ (by simp [hz])
    have hdeg : 4 ≤ (G.neighborFinset u).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest u huz_ne
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_singleton] at hle
    omega
  have hdisj : Disjoint (G.neighborFinset u ∩ F) (G.neighborFinset g ∩ F) := by
    apply Finset.disjoint_left.mpr
    intro w hwu hwg
    have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_inter.mp hwu).1
    have hgw : G.Adj g w := (G.mem_neighborFinset g w).mp (Finset.mem_inter.mp hwg).1
    have hwF : w ∈ F := (Finset.mem_inter.mp hwu).2
    have hno_w := hno' w hwF huw
    exact hno_w (Or.inr (Or.inr hgw.symm))
  have hu_sub : G.neighborFinset u ∩ F ⊆ (F.erase u).erase g := fun w hw => by
    have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_inter.mp hw).1
    have hwF : w ∈ F := (Finset.mem_inter.mp hw).2
    have hwg : w ≠ g := fun h => hug (h ▸ hadj)
    have hwu : w ≠ u := fun h => G.irrefl (h ▸ hadj)
    exact Finset.mem_erase.mpr ⟨hwg, Finset.mem_erase.mpr ⟨hwu, hwF⟩⟩
  have hg_sub : G.neighborFinset g ∩ F ⊆ (F.erase u).erase g := fun w hw => by
    have hadj : G.Adj g w := (G.mem_neighborFinset g w).mp (Finset.mem_inter.mp hw).1
    have hwF : w ∈ F := (Finset.mem_inter.mp hw).2
    have hwg : w ≠ g := fun h => G.irrefl (h ▸ hadj)
    have hwu : w ≠ u := fun h => hug (h ▸ hadj).symm
    exact Finset.mem_erase.mpr ⟨hwg, Finset.mem_erase.mpr ⟨hwu, hwF⟩⟩
  have hcard4 : ((F.erase u).erase g).card = 4 := by
    have hg_er : g ∈ F.erase u := Finset.mem_erase.mpr ⟨(fun h => hu2 (h ▸ hg2)), hg⟩
    rw [Finset.card_erase_of_mem hg_er, Finset.card_erase_of_mem hu, hF6]
  have hunion : (G.neighborFinset u ∩ F) ∪ (G.neighborFinset g ∩ F) ⊆ (F.erase u).erase g := by
    intro w hw; rcases Finset.mem_union.mp hw with h | h
    · exact hu_sub h
    · exact hg_sub h
  have hg_le1 : (G.neighborFinset g ∩ F).card ≤ 1 := by
    have hc := card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj, hcard4] at hc
    omega
  have hg_deg_le3 : (G.neighborFinset g).card ≤ 3 := by
    have hsub : G.neighborFinset g ⊆ (G.neighborFinset g ∩ F) ∪ ({s1, s2} : Finset V) := fun w hw => by
      have hadj := (G.mem_neighborFinset g w).mp hw
      have hc := hclosed g hg w hadj
      rcases hc with hF' | hS | hz
      · exact mem_union_left _ (mem_inter.mpr ⟨hw, hF'⟩)
      · rw [hS_eq] at hS; exact mem_union_right _ hS
      · exact False.elim (hgz (hz ▸ hadj))
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    have hs2c : ({s1, s2} : Finset V).card ≤ 2 := by
      have c1 := card_insert_le s1 ({s2} : Finset V)
      rw [card_singleton] at c1; omega
    omega
  have hdeg_g : 4 ≤ (G.neighborFinset g).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest g hg_ne_z
  omega

/-- `k = 2`, `n = 15`, multiset `(3,3,6)`, `¬ s₁ ~ s₂`, `z` far (`z ~̸ d,s₁,s₂`) and
`z`-nogood, with `d ∈ F₆` (the double vertex lies in the size-6 fiber). Then `d` doubles as the
good vertex: the CDS `{z,u,d,s₁,s₂}` (or `{z,u,x,d,s₁,s₂}`) has size ≤ 7. -/
theorem delZ_s4_k2_n15_336_nots12_nogood_d6_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn15 : Fintype.card V = 15)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hge3 : ∀ i : Fin 3, 3 ≤ (delZ_s4_cutFiber z S f i).card)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V))
    (d : V) (hd1 : G.Adj d s1) (hd2 : G.Adj d s2)
    (hz_far : ¬ G.Adj z d ∧ ¬ G.Adj z s1 ∧ ¬ G.Adj z s2)
    (hz_nogood : ∀ w : V, G.Adj z w → ¬ (G.Adj w s1 ∨ G.Adj w s2))
    (i6 : Fin 3) (hi6_6 : (delZ_s4_cutFiber z S f i6).card = 6)
    (hd_i6 : d ∈ delZ_s4_cutFiber z S f i6) : False := by
  classical
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hs1z : s1 ≠ z := fun h => hzS (h ▸ hs1S)
  have hs2z : s2 ≠ z := fun h => hzS (h ▸ hs2S)
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hi6_6' : (fib i6).card = 6 := by simpa [fib] using hi6_6
  have hsum : ∑ i : Fin 3, (fib i).card = 12 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h12 : Fintype.card V - 1 - S.card = 12 := by omega
    simpa [fib] using h.trans h12
  have hcds : ∀ (D : Finset V), D.card ≤ 7 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hs2F : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S
  have hge3' : ∀ i : Fin 3, 3 ≤ (fib i).card := fun i => by simpa [fib] using hge3 i
  have herase_card : (Finset.univ.erase i6).card = 2 := by
    rw [Finset.card_erase_of_mem (mem_univ i6), card_univ, Fintype.card_fin]
  obtain ⟨p, q, hpq, herase_eq⟩ := Finset.card_eq_two.mp herase_card
  have hp_er : p ∈ Finset.univ.erase i6 := by rw [herase_eq]; exact mem_insert_self _ _
  have hq_er : q ∈ Finset.univ.erase i6 := by rw [herase_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hp_ne_i6 : p ≠ i6 := (Finset.mem_erase.mp hp_er).1
  have hq_ne_i6 : q ≠ i6 := (Finset.mem_erase.mp hq_er).1
  have hsum6 : (fib i6).card + (fib p).card + (fib q).card = 12 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i6)
    rw [herase_eq] at h1
    have h2 : ∑ t ∈ ({p, q} : Finset (Fin 3)), (fib t).card = (fib p).card + (fib q).card := by
      rw [Finset.sum_insert (by rw [Finset.mem_singleton]; exact hpq)]; simp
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
  have hdom_p : ∀ v ∈ fib p, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib p) hp3 (hzF p) (hclosed p) v hv
  have hdom_q : ∀ v ∈ fib q, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib q) hq3 (hzF q) (hclosed q) v hv
  have hd_ne_z : d ≠ z := fun h => hz_far.2.1 (h ▸ hd1)
  have hd_not_z : ¬ G.Adj d z := fun h => hz_far.1 h.symm
  have hz_has_nbr : ∃ w : V, G.Adj z w := by
    obtain ⟨pp⟩ := hConn z s1
    cases pp with
    | nil => exact absurd rfl hs1z.symm
    | cons hzw _ => exact ⟨_, hzw⟩
  obtain ⟨u, hzu⟩ := hz_has_nbr
  have hu_ns : ¬ G.Adj u s1 ∧ ¬ G.Adj u s2 := by simpa [not_or] using hz_nogood u hzu
  have hu_i6 : u ∈ fib i6 := by
    have huz_ne : u ≠ z := hzu.ne.symm
    have huS : u ∉ S := by
      intro h; rw [hS_eq] at h
      rcases Finset.mem_insert.mp h with h1 | h2
      · exact hz_far.2.1 (h1 ▸ hzu)
      · have h2' : u = s2 := Finset.mem_singleton.mp h2
        exact hz_far.2.2 (h2' ▸ hzu)
    have hun : u ≠ z ∧ u ∉ S := ⟨huz_ne, huS⟩
    let iu : Fin 3 := f ⟨u, hun⟩
    have hui : u ∈ fib iu := by
      dsimp only [fib, delZ_s4_cutFiber]; refine mem_filter.mpr ⟨mem_univ u, ⟨hun, rfl⟩⟩
    have hcases : iu = i6 ∨ iu = p ∨ iu = q := fin3_cover i6 p q iu hp_ne_i6.symm hq_ne_i6.symm hpq
    rcases hcases with h6 | hp' | hq'
    · exact h6 ▸ hui
    · rcases hdom_p u (hp' ▸ hui) with h1 | h2
      · exact False.elim (hu_ns.1 h1)
      · exact False.elim (hu_ns.2 h2)
    · rcases hdom_q u (hq' ▸ hui) with h1 | h2
      · exact False.elim (hu_ns.1 h1)
      · exact False.elim (hu_ns.2 h2)
  by_cases hud : G.Adj u d
  · -- u ~ d : D = {z, u, d, s1, s2}
    let D : Finset V := insert z (insert u (insert s2 (insert s1 ({d} : Finset V))))
    have hD_card : D.card ≤ 7 := by
      dsimp only [D]
      have c1 := card_insert_le z (insert u (insert s2 (insert s1 ({d} : Finset V))))
      have c2 := card_insert_le u (insert s2 (insert s1 ({d} : Finset V)))
      have c3 := card_insert_le s2 (insert s1 ({d} : Finset V))
      have c4 := card_insert_le s1 ({d} : Finset V)
      rw [card_singleton] at c4; omega
    have hD_conn : IsConnectedSet G D := by
      dsimp only [D]
      have h0 : IsConnectedSet G ({d} : Finset V) := isConnectedSet_singleton G d
      have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self d) hd1.symm
      have h2 := isConnectedSet_insert_of_adj G h1 (by simp) hd2.symm
      have h3 := isConnectedSet_insert_of_adj G h2 (by simp) hud
      exact isConnectedSet_insert_of_adj G h3 (by simp) hzu
    have hD_dom : IsDomSet G D := by
      intro v
      by_cases hvz : v = z
      · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
      · by_cases hvd : v = d
        · exact ⟨d, by simp [D], by rw [hvd]; exact mem_insert_self d (G.neighborFinset d)⟩
        · by_cases hvu : v = u
          · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u (G.neighborFinset u)⟩
          · by_cases hv1 : v = s1
            · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
            · by_cases hv2 : v = s2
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
                have ht : t = i6 ∨ t = p ∨ t = q := fin3_cover i6 p q t hp_ne_i6.symm hq_ne_i6.symm hpq
                rcases ht with h6 | hp' | hq'
                · have hvi6 : v ∈ fib i6 := h6 ▸ hvt
                  by_cases hvd' : G.Adj v d
                  · exact ⟨d, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hvd')⟩
                  · by_cases hvs1 : G.Adj v s1
                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                    · by_cases hvs2 : G.Adj v s2
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                      · by_cases hvz' : G.Adj v z
                        · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                        · have hv_bad : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 ∧ ¬ G.Adj v z := ⟨hvs1, hvs2, hvz'⟩
                          have hd_ne_v : d ≠ v := fun h => hv_bad.1 (h ▸ hd1)
                          have hd_in_filter : d ∈ ((fib i6).erase v).filter (fun t => ¬ G.Adj v t) :=
                            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hd_ne_v, hd_i6⟩, hvd'⟩
                          have hvu_adj : G.Adj v u := by
                            have hbad := delZ_s4_size6_bad_dom G z hrest s1 s2 S hS_eq (fib i6) (hzF i6) hi6_6' (hclosed i6) v hvi6 hv_bad.1 hv_bad.2.1 hv_bad.2.2
                            have hcover := hbad.2 u hu_i6
                            rcases hcover with hvu_eq | hvu_adj | hu_in_filter
                            · exact False.elim (hvu hvu_eq.symm)
                            · exact hvu_adj
                            · have hu_ne_d : u ≠ d := fun h => hz_far.1 (h ▸ hzu)
                              have hpair_sub : ({d, u} : Finset V) ⊆ ((fib i6).erase v).filter (fun t => ¬ G.Adj v t) := by
                                intro t ht; rw [Finset.mem_insert, Finset.mem_singleton] at ht
                                rcases ht with rfl | rfl
                                · exact hd_in_filter
                                · exact hu_in_filter
                              have hpair_card : ({d, u} : Finset V).card = 2 := by
                                simp [card_insert_of_notMem, Finset.card_singleton, Finset.mem_singleton, hu_ne_d.symm]
                              have hle := Finset.card_le_card hpair_sub
                              rw [hpair_card] at hle
                              have hle1 := hbad.1
                              omega
                          exact ⟨u, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hvu_adj)⟩
                · rcases hdom_p v (hp' ▸ hvt) with h1 | h2
                  · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                  · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
                · rcases hdom_q v (hq' ▸ hvt) with h1 | h2
                  · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                  · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
    exact hcds D hD_card hD_conn hD_dom
  · -- u misses d : connector gives x, D = {z, u, x, d, s1, s2}
    obtain ⟨x, hx_i6, hux, hx_good⟩ := delZ_s4_size6_connector_s1 G z hrest s1 s2 S hS_eq (fib i6) hi6_6' (hzF i6) (hclosed i6) u d hu_i6 hd_i6 hud hzu.symm hu_ns.1 hu_ns.2 hd1 hd_not_z
    let D : Finset V := insert z (insert u (insert x (insert s2 (insert s1 ({d} : Finset V)))))
    have hD_card : D.card ≤ 7 := by
      dsimp only [D]
      have c1 := card_insert_le z (insert u (insert x (insert s2 (insert s1 ({d} : Finset V)))))
      have c2 := card_insert_le u (insert x (insert s2 (insert s1 ({d} : Finset V))))
      have c3 := card_insert_le x (insert s2 (insert s1 ({d} : Finset V)))
      have c4 := card_insert_le s2 (insert s1 ({d} : Finset V))
      have c5 := card_insert_le s1 ({d} : Finset V)
      rw [card_singleton] at c5; omega
    have hD_conn : IsConnectedSet G D := by
      dsimp only [D]
      have h0 : IsConnectedSet G ({d} : Finset V) := isConnectedSet_singleton G d
      have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self d) hd1.symm
      have h2 := isConnectedSet_insert_of_adj G h1 (by simp) hd2.symm
      have h3 : IsConnectedSet G (insert x (insert s2 (insert s1 ({d} : Finset V)))) := by
        rcases hx_good with hxs1 | hxs2 | hxd
        · exact isConnectedSet_insert_of_adj G h2 (by simp) hxs1
        · exact isConnectedSet_insert_of_adj G h2 (by simp) hxs2
        · exact isConnectedSet_insert_of_adj G h2 (by simp) hxd
      have h4 := isConnectedSet_insert_of_adj G h3 (by simp) hux
      exact isConnectedSet_insert_of_adj G h4 (by simp) hzu
    have hD_dom : IsDomSet G D := by
      intro v
      by_cases hvz : v = z
      · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
      · by_cases hvd : v = d
        · exact ⟨d, by simp [D], by rw [hvd]; exact mem_insert_self d (G.neighborFinset d)⟩
        · by_cases hvu : v = u
          · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u (G.neighborFinset u)⟩
          · by_cases hv1 : v = s1
            · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
            · by_cases hv2 : v = s2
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
                have ht : t = i6 ∨ t = p ∨ t = q := fin3_cover i6 p q t hp_ne_i6.symm hq_ne_i6.symm hpq
                rcases ht with h6 | hp' | hq'
                · have hvi6 : v ∈ fib i6 := h6 ▸ hvt
                  by_cases hvd' : G.Adj v d
                  · exact ⟨d, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hvd')⟩
                  · by_cases hvs1 : G.Adj v s1
                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                    · by_cases hvs2 : G.Adj v s2
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                      · by_cases hvz' : G.Adj v z
                        · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                        · have hv_bad : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 ∧ ¬ G.Adj v z := ⟨hvs1, hvs2, hvz'⟩
                          have hd_ne_v : d ≠ v := fun h => hv_bad.1 (h ▸ hd1)
                          have hd_in_filter : d ∈ ((fib i6).erase v).filter (fun t => ¬ G.Adj v t) :=
                            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hd_ne_v, hd_i6⟩, hvd'⟩
                          have hvu_adj : G.Adj v u := by
                            have hbad := delZ_s4_size6_bad_dom G z hrest s1 s2 S hS_eq (fib i6) (hzF i6) hi6_6' (hclosed i6) v hvi6 hv_bad.1 hv_bad.2.1 hv_bad.2.2
                            have hcover := hbad.2 u hu_i6
                            rcases hcover with hvu_eq | hvu_adj | hu_in_filter
                            · exact False.elim (hvu hvu_eq.symm)
                            · exact hvu_adj
                            · have hu_ne_d : u ≠ d := fun h => hz_far.1 (h ▸ hzu)
                              have hpair_sub : ({d, u} : Finset V) ⊆ ((fib i6).erase v).filter (fun t => ¬ G.Adj v t) := by
                                intro t ht; rw [Finset.mem_insert, Finset.mem_singleton] at ht
                                rcases ht with rfl | rfl
                                · exact hd_in_filter
                                · exact hu_in_filter
                              have hpair_card : ({d, u} : Finset V).card = 2 := by
                                simp [card_insert_of_notMem, Finset.card_singleton, Finset.mem_singleton, hu_ne_d.symm]
                              have hle := Finset.card_le_card hpair_sub
                              rw [hpair_card] at hle
                              have hle1 := hbad.1
                              omega
                          exact ⟨u, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hvu_adj)⟩
                · rcases hdom_p v (hp' ▸ hvt) with h1 | h2
                  · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                  · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
                · rcases hdom_q v (hq' ▸ hvt) with h1 | h2
                  · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                  · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
    exact hcds D hD_card hD_conn hD_dom

/-- Size-6 connector: `g` is a good vertex (`g ~ s₁ ∨ g ~ s₂`). Combines the two
anchored variants. -/
lemma delZ_s4_size6_connector (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (s1 s2 : V) (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (F : Finset V) (hF6 : F.card = 6) (hzF : z ∉ F)
    (hclosed : ∀ v ∈ F, ∀ w : V, G.Adj v w → w ∈ F ∨ w ∈ S ∨ w = z)
    (u g : V) (hu : u ∈ F) (hg : g ∈ F) (hug : ¬ G.Adj u g)
    (huz : G.Adj u z) (hu1 : ¬ G.Adj u s1) (hu2 : ¬ G.Adj u s2)
    (hg_good : G.Adj g s1 ∨ G.Adj g s2) (hgz : ¬ G.Adj g z) :
    ∃ x, x ∈ F ∧ G.Adj u x ∧ (G.Adj x s1 ∨ G.Adj x s2 ∨ G.Adj x g) := by
  rcases hg_good with hg1 | hg2
  · exact delZ_s4_size6_connector_s1 G z hrest s1 s2 S hS_eq F hF6 hzF hclosed u g hu hg hug huz hu1 hu2 hg1 hgz
  · exact delZ_s4_size6_connector_s2 G z hrest s1 s2 S hS_eq F hF6 hzF hclosed u g hu hg hug huz hu1 hu2 hg2 hgz

/-- `k = 2`, `n = 15`, multiset `(3,3,6)`, `¬ s₁ ~ s₂`, `z` far and `z`-nogood, with `d ∉ F₆`.
A good vertex `g ∈ F₆` exists (otherwise the leaving edge out of `insert z U` is forced to hit
`z ~ s₁/s₂`, against `hz_far`); the size-6 connector then routes `u` to `g`/`s₁`/`s₂` in one step,
so the CDS `{z,u,g,s₁,s₂,d}` (6) or `{z,u,x,g,s₁,s₂,d}` (7) closes. -/
theorem delZ_s4_k2_n15_336_nots12_nogood_d3_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn15 : Fintype.card V = 15)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hge3 : ∀ i : Fin 3, 3 ≤ (delZ_s4_cutFiber z S f i).card)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V))
    (d : V) (hd1 : G.Adj d s1) (hd2 : G.Adj d s2)
    (hz_far : ¬ G.Adj z d ∧ ¬ G.Adj z s1 ∧ ¬ G.Adj z s2)
    (hz_nogood : ∀ w : V, G.Adj z w → ¬ (G.Adj w s1 ∨ G.Adj w s2))
    (i6 : Fin 3) (hi6_6 : (delZ_s4_cutFiber z S f i6).card = 6) : False := by
  classical
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hs1z : s1 ≠ z := fun h => hzS (h ▸ hs1S)
  have hs2z : s2 ≠ z := fun h => hzS (h ▸ hs2S)
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hi6_6' : (fib i6).card = 6 := by simpa [fib] using hi6_6
  have hsum : ∑ i : Fin 3, (fib i).card = 12 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h12 : Fintype.card V - 1 - S.card = 12 := by omega
    simpa [fib] using h.trans h12
  have hcds : ∀ (D : Finset V), D.card ≤ 7 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hs2F : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S
  have hge3' : ∀ i : Fin 3, 3 ≤ (fib i).card := fun i => by simpa [fib] using hge3 i
  have herase_card : (Finset.univ.erase i6).card = 2 := by
    rw [Finset.card_erase_of_mem (mem_univ i6), card_univ, Fintype.card_fin]
  obtain ⟨p, q, hpq, herase_eq⟩ := Finset.card_eq_two.mp herase_card
  have hp_er : p ∈ Finset.univ.erase i6 := by rw [herase_eq]; exact mem_insert_self _ _
  have hq_er : q ∈ Finset.univ.erase i6 := by rw [herase_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hp_ne_i6 : p ≠ i6 := (Finset.mem_erase.mp hp_er).1
  have hq_ne_i6 : q ≠ i6 := (Finset.mem_erase.mp hq_er).1
  have hsum6 : (fib i6).card + (fib p).card + (fib q).card = 12 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i6)
    rw [herase_eq] at h1
    have h2 : ∑ t ∈ ({p, q} : Finset (Fin 3)), (fib t).card = (fib p).card + (fib q).card := by
      rw [Finset.sum_insert (by rw [Finset.mem_singleton]; exact hpq)]; simp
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
  have hdom_p : ∀ v ∈ fib p, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib p) hp3 (hzF p) (hclosed p) v hv
  have hdom_q : ∀ v ∈ fib q, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib q) hq3 (hzF q) (hclosed q) v hv
  have hz_has_nbr : ∃ w : V, G.Adj z w := by
    obtain ⟨pp⟩ := hConn z s1
    cases pp with
    | nil => exact absurd rfl hs1z.symm
    | cons hzw _ => exact ⟨_, hzw⟩
  obtain ⟨u, hzu⟩ := hz_has_nbr
  have hu_ns : ¬ G.Adj u s1 ∧ ¬ G.Adj u s2 := by simpa [not_or] using hz_nogood u hzu
  have hu_i6 : u ∈ fib i6 := by
    have huz_ne : u ≠ z := hzu.ne.symm
    have huS : u ∉ S := by
      intro h; rw [hS_eq] at h
      rcases Finset.mem_insert.mp h with h1 | h2
      · exact hz_far.2.1 (h1 ▸ hzu)
      · have h2' : u = s2 := Finset.mem_singleton.mp h2
        exact hz_far.2.2 (h2' ▸ hzu)
    have hun : u ≠ z ∧ u ∉ S := ⟨huz_ne, huS⟩
    let iu : Fin 3 := f ⟨u, hun⟩
    have hui : u ∈ fib iu := by
      dsimp only [fib, delZ_s4_cutFiber]; refine mem_filter.mpr ⟨mem_univ u, ⟨hun, rfl⟩⟩
    have hcases : iu = i6 ∨ iu = p ∨ iu = q := fin3_cover i6 p q iu hp_ne_i6.symm hq_ne_i6.symm hpq
    rcases hcases with h6 | hp' | hq'
    · exact h6 ▸ hui
    · rcases hdom_p u (hp' ▸ hui) with h1 | h2
      · exact False.elim (hu_ns.1 h1)
      · exact False.elim (hu_ns.2 h2)
    · rcases hdom_q u (hq' ▸ hui) with h1 | h2
      · exact False.elim (hu_ns.1 h1)
      · exact False.elim (hu_ns.2 h2)
  have hgood_exists : ∃ g ∈ fib i6, G.Adj g s1 ∨ G.Adj g s2 := by
    by_contra hno'; 
    have hno'' : ∀ g, g ∈ fib i6 → ¬ (G.Adj g s1 ∨ G.Adj g s2) := by
      intro g hg hgood; exact hno' ⟨g, hg, hgood⟩
    let U : Finset V := (fib i6).filter (fun v => ¬ G.Adj v s1 ∧ ¬ G.Adj v s2)
    have hs1_not_zU : s1 ∉ insert z U := by
      intro h; rw [mem_insert] at h
      rcases h with h1 | hU
      · exact hs1z h1
      · exact hs1F i6 (Finset.mem_filter.mp hU).1
    have hle := delZ_s4_exists_edge_leaving G hConn (insert z U) (mem_insert_self z U) hs1_not_zU
    obtain ⟨x, hx_A, y, hy_notA, hxy⟩ := hle
    rw [mem_insert] at hx_A
    rcases hx_A with hxz_eq | hxU
    · have hy_ns : ¬ G.Adj y s1 ∧ ¬ G.Adj y s2 := by simpa [not_or] using hz_nogood y (hxz_eq ▸ hxy)
      have hy_i6 : y ∈ fib i6 := by
        have hyz_ne : y ≠ z := (hxz_eq ▸ hxy).ne.symm
        have hyS : y ∉ S := by
          intro h; rw [hS_eq] at h
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact hz_far.2.1 (h1 ▸ (hxz_eq ▸ hxy))
          · have h2' : y = s2 := Finset.mem_singleton.mp h2
            exact hz_far.2.2 (h2' ▸ (hxz_eq ▸ hxy))
        have hyn : y ≠ z ∧ y ∉ S := ⟨hyz_ne, hyS⟩
        let iy : Fin 3 := f ⟨y, hyn⟩
        have hyi : y ∈ fib iy := by
          dsimp only [fib, delZ_s4_cutFiber]; refine mem_filter.mpr ⟨mem_univ y, ⟨hyn, rfl⟩⟩
        have hycases : iy = i6 ∨ iy = p ∨ iy = q := fin3_cover i6 p q iy hp_ne_i6.symm hq_ne_i6.symm hpq
        rcases hycases with h6 | hp' | hq'
        · exact h6 ▸ hyi
        · rcases hdom_p y (hp' ▸ hyi) with h1 | h2
          · exact False.elim (hy_ns.1 h1)
          · exact False.elim (hy_ns.2 h2)
        · rcases hdom_q y (hq' ▸ hyi) with h1 | h2
          · exact False.elim (hy_ns.1 h1)
          · exact False.elim (hy_ns.2 h2)
      have hy_U : y ∈ U := Finset.mem_filter.mpr ⟨hy_i6, hy_ns⟩
      exact hy_notA (mem_insert_of_mem hy_U)
    · have hx_i6 : x ∈ fib i6 := (Finset.mem_filter.mp hxU).1
      have hx_ns : ¬ G.Adj x s1 ∧ ¬ G.Adj x s2 := (Finset.mem_filter.mp hxU).2
      have hy_not_z : y ≠ z := fun h => hy_notA (h ▸ mem_insert_self z U)
      have hc := hclosed i6 x hx_i6 y hxy
      rcases hc with hyF | hyS | hyz
      · have hy_good : G.Adj y s1 ∨ G.Adj y s2 := by
          by_contra hng; push_neg at hng
          exact hy_notA (mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyF, hng⟩))
        exact hno' ⟨y, hyF, hy_good⟩
      · rw [hS_eq] at hyS
        rcases Finset.mem_insert.mp hyS with h1 | h2
        · exact hx_ns.1 (h1 ▸ hxy)
        · have h2' : y = s2 := Finset.mem_singleton.mp h2
          exact hx_ns.2 (h2' ▸ hxy)
      · exact False.elim (hy_not_z hyz)
  obtain ⟨g, hg_i6, hg_good⟩ := hgood_exists
  have hg_not_z : ¬ G.Adj g z := fun h => (hz_nogood g h.symm) hg_good
  have u_ne_g : u ≠ g := fun h => hg_not_z (h ▸ hzu).symm
  by_cases hug : G.Adj u g
  · -- u ~ g : D = {z, u, g, s1, s2, d}
    let D : Finset V := insert z (insert u (insert g (insert s2 (insert s1 ({d} : Finset V)))))
    have hD_card : D.card ≤ 7 := by
      dsimp only [D]
      have c1 := card_insert_le z (insert u (insert g (insert s2 (insert s1 ({d} : Finset V)))))
      have c2 := card_insert_le u (insert g (insert s2 (insert s1 ({d} : Finset V))))
      have c3 := card_insert_le g (insert s2 (insert s1 ({d} : Finset V)))
      have c4 := card_insert_le s2 (insert s1 ({d} : Finset V))
      have c5 := card_insert_le s1 ({d} : Finset V)
      rw [card_singleton] at c5; omega
    have hD_conn : IsConnectedSet G D := by
      dsimp only [D]
      have h0 : IsConnectedSet G ({d} : Finset V) := isConnectedSet_singleton G d
      have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self d) hd1.symm
      have h2 := isConnectedSet_insert_of_adj G h1 (by simp) hd2.symm
      have h3 : IsConnectedSet G (insert g (insert s2 (insert s1 ({d} : Finset V)))) := by
        rcases hg_good with hg1 | hg2
        · exact isConnectedSet_insert_of_adj G h2 (by simp) hg1
        · exact isConnectedSet_insert_of_adj G h2 (by simp) hg2
      have h4 := isConnectedSet_insert_of_adj G h3 (by simp) hug
      exact isConnectedSet_insert_of_adj G h4 (by simp) hzu
    have hD_dom : IsDomSet G D := by
      intro v
      by_cases hvz : v = z
      · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
      · by_cases hvd : v = d
        · exact ⟨d, by simp [D], by rw [hvd]; exact mem_insert_self d (G.neighborFinset d)⟩
        · by_cases hvu : v = u
          · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u (G.neighborFinset u)⟩
          · by_cases hvg_eq : v = g
            · exact ⟨g, by simp [D], by rw [hvg_eq]; exact mem_insert_self g (G.neighborFinset g)⟩
            · by_cases hv1 : v = s1
              · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
              · by_cases hv2 : v = s2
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
                  have ht : t = i6 ∨ t = p ∨ t = q := fin3_cover i6 p q t hp_ne_i6.symm hq_ne_i6.symm hpq
                  rcases ht with h6 | hp' | hq'
                  · have hvi6 : v ∈ fib i6 := h6 ▸ hvt
                    by_cases hvg' : G.Adj v g
                    · exact ⟨g, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hvg')⟩
                    · by_cases hvs1 : G.Adj v s1
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                      · by_cases hvs2 : G.Adj v s2
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                        · by_cases hvz' : G.Adj v z
                          · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                          · have hv_bad : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 ∧ ¬ G.Adj v z := ⟨hvs1, hvs2, hvz'⟩
                            have hbad := delZ_s4_size6_bad_dom G z hrest s1 s2 S hS_eq (fib i6) (hzF i6) hi6_6' (hclosed i6) v hvi6 hv_bad.1 hv_bad.2.1 hv_bad.2.2
                            have g_ne_v : g ≠ v := by
                              rcases hg_good with hg1 | hg2
                              · exact fun h => hv_bad.1 (h ▸ hg1)
                              · exact fun h => hv_bad.2.1 (h ▸ hg2)
                            have hg_in_filter : g ∈ ((fib i6).erase v).filter (fun t => ¬ G.Adj v t) :=
                              Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨g_ne_v, hg_i6⟩, hvg'⟩
                            have hvu_adj : G.Adj v u := by
                              have hcover := hbad.2 u hu_i6
                              rcases hcover with hvu_eq | hvu_adj | hu_in_filter
                              · exact False.elim (hvu hvu_eq.symm)
                              · exact hvu_adj
                              · have hpair_sub : ({g, u} : Finset V) ⊆ ((fib i6).erase v).filter (fun t => ¬ G.Adj v t) := by
                                  intro t ht; rw [Finset.mem_insert, Finset.mem_singleton] at ht
                                  rcases ht with rfl | rfl
                                  · exact hg_in_filter
                                  · exact hu_in_filter
                                have hpair_card : ({g, u} : Finset V).card = 2 := by
                                  simp [card_insert_of_notMem, Finset.card_singleton, Finset.mem_singleton, u_ne_g.symm]
                                have hle := Finset.card_le_card hpair_sub
                                rw [hpair_card] at hle
                                have hle1 := hbad.1
                                omega
                            exact ⟨u, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hvu_adj)⟩
                  · rcases hdom_p v (hp' ▸ hvt) with h1 | h2
                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                    · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
                  · rcases hdom_q v (hq' ▸ hvt) with h1 | h2
                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                    · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
    exact hcds D hD_card hD_conn hD_dom
  · -- u misses g : connector gives x, D = {z, u, x, g, s1, s2, d}
    obtain ⟨x, hx_i6, hux, hx_good⟩ := delZ_s4_size6_connector G z hrest s1 s2 S hS_eq (fib i6) hi6_6' (hzF i6) (hclosed i6) u g hu_i6 hg_i6 hug hzu.symm hu_ns.1 hu_ns.2 hg_good hg_not_z
    let D : Finset V := insert z (insert u (insert x (insert g (insert s2 (insert s1 ({d} : Finset V))))))
    have hD_card : D.card ≤ 7 := by
      dsimp only [D]
      have c1 := card_insert_le z (insert u (insert x (insert g (insert s2 (insert s1 ({d} : Finset V))))))
      have c2 := card_insert_le u (insert x (insert g (insert s2 (insert s1 ({d} : Finset V)))))
      have c3 := card_insert_le x (insert g (insert s2 (insert s1 ({d} : Finset V))))
      have c4 := card_insert_le g (insert s2 (insert s1 ({d} : Finset V)))
      have c5 := card_insert_le s2 (insert s1 ({d} : Finset V))
      have c6 := card_insert_le s1 ({d} : Finset V)
      rw [card_singleton] at c6; omega
    have hD_conn : IsConnectedSet G D := by
      dsimp only [D]
      have h0 : IsConnectedSet G ({d} : Finset V) := isConnectedSet_singleton G d
      have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self d) hd1.symm
      have h2 := isConnectedSet_insert_of_adj G h1 (by simp) hd2.symm
      have h3 : IsConnectedSet G (insert g (insert s2 (insert s1 ({d} : Finset V)))) := by
        rcases hg_good with hg1 | hg2
        · exact isConnectedSet_insert_of_adj G h2 (by simp) hg1
        · exact isConnectedSet_insert_of_adj G h2 (by simp) hg2
      have h4 : IsConnectedSet G (insert x (insert g (insert s2 (insert s1 ({d} : Finset V))))) := by
        rcases hx_good with hxs1 | hxs2 | hxg
        · exact isConnectedSet_insert_of_adj G h3 (by simp) hxs1
        · exact isConnectedSet_insert_of_adj G h3 (by simp) hxs2
        · exact isConnectedSet_insert_of_adj G h3 (by simp) hxg
      have h5 := isConnectedSet_insert_of_adj G h4 (by simp) hux
      exact isConnectedSet_insert_of_adj G h5 (by simp) hzu
    have hD_dom : IsDomSet G D := by
      intro v
      by_cases hvz : v = z
      · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
      · by_cases hvd : v = d
        · exact ⟨d, by simp [D], by rw [hvd]; exact mem_insert_self d (G.neighborFinset d)⟩
        · by_cases hvu : v = u
          · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u (G.neighborFinset u)⟩
          · by_cases hvg_eq : v = g
            · exact ⟨g, by simp [D], by rw [hvg_eq]; exact mem_insert_self g (G.neighborFinset g)⟩
            · by_cases hv1 : v = s1
              · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
              · by_cases hv2 : v = s2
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
                  have ht : t = i6 ∨ t = p ∨ t = q := fin3_cover i6 p q t hp_ne_i6.symm hq_ne_i6.symm hpq
                  rcases ht with h6 | hp' | hq'
                  · have hvi6 : v ∈ fib i6 := h6 ▸ hvt
                    by_cases hvg' : G.Adj v g
                    · exact ⟨g, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hvg')⟩
                    · by_cases hvs1 : G.Adj v s1
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                      · by_cases hvs2 : G.Adj v s2
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                        · by_cases hvz' : G.Adj v z
                          · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                          · have hv_bad : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 ∧ ¬ G.Adj v z := ⟨hvs1, hvs2, hvz'⟩
                            have hbad := delZ_s4_size6_bad_dom G z hrest s1 s2 S hS_eq (fib i6) (hzF i6) hi6_6' (hclosed i6) v hvi6 hv_bad.1 hv_bad.2.1 hv_bad.2.2
                            have g_ne_v : g ≠ v := by
                              rcases hg_good with hg1 | hg2
                              · exact fun h => hv_bad.1 (h ▸ hg1)
                              · exact fun h => hv_bad.2.1 (h ▸ hg2)
                            have hg_in_filter : g ∈ ((fib i6).erase v).filter (fun t => ¬ G.Adj v t) :=
                              Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨g_ne_v, hg_i6⟩, hvg'⟩
                            have hvu_adj : G.Adj v u := by
                              have hcover := hbad.2 u hu_i6
                              rcases hcover with hvu_eq | hvu_adj | hu_in_filter
                              · exact False.elim (hvu hvu_eq.symm)
                              · exact hvu_adj
                              · have hpair_sub : ({g, u} : Finset V) ⊆ ((fib i6).erase v).filter (fun t => ¬ G.Adj v t) := by
                                  intro t ht; rw [Finset.mem_insert, Finset.mem_singleton] at ht
                                  rcases ht with rfl | rfl
                                  · exact hg_in_filter
                                  · exact hu_in_filter
                                have hpair_card : ({g, u} : Finset V).card = 2 := by
                                  simp [card_insert_of_notMem, Finset.card_singleton, Finset.mem_singleton, u_ne_g.symm]
                                have hle := Finset.card_le_card hpair_sub
                                rw [hpair_card] at hle
                                have hle1 := hbad.1
                                omega
                            exact ⟨u, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hvu_adj)⟩
                  · rcases hdom_p v (hp' ▸ hvt) with h1 | h2
                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                    · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
                  · rcases hdom_q v (hq' ▸ hvt) with h1 | h2
                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                    · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
    exact hcds D hD_card hD_conn hD_dom

/-- `k = 2`, `n = 15`, multiset `(3,3,6)`, `¬ s₁ ~ s₂`, `z` far (`z ~̸ d,s₁,s₂`) and
`z`-nogood. Dispatches on whether the double vertex `d` lies in the size-6 fiber. -/
theorem delZ_s4_k2_n15_336_nots12_nogood_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn15 : Fintype.card V = 15)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hge3 : ∀ i : Fin 3, 3 ≤ (delZ_s4_cutFiber z S f i).card)
    (hbig : ∃ i : Fin 3, (delZ_s4_cutFiber z S f i).card = 6)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V))
    (d : V) (hd1 : G.Adj d s1) (hd2 : G.Adj d s2)
    (hz_far : ¬ G.Adj z d ∧ ¬ G.Adj z s1 ∧ ¬ G.Adj z s2)
    (hz_nogood : ∀ w : V, G.Adj z w → ¬ (G.Adj w s1 ∨ G.Adj w s2)) : False := by
  classical
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  obtain ⟨i6, hi6_6⟩ := hbig
  by_cases hd_i6 : d ∈ fib i6
  · exact delZ_s4_k2_n15_336_nots12_nogood_d6_contra G hConn z hrest hdz hLs hn15 S hzS hS2 f hf hno hge3 s1 s2 hS_eq d hd1 hd2 hz_far hz_nogood i6 hi6_6 hd_i6
  · exact delZ_s4_k2_n15_336_nots12_nogood_d3_contra G hConn z hrest hdz hLs hn15 S hzS hS2 f hf hno hge3 s1 s2 hS_eq d hd1 hd2 hz_far hz_nogood i6 hi6_6

/-- `k = 2`, `n = 15`, multiset `(2,3,7)`: the size-2 fiber `{a,c}` is full, the size-3 fiber is
dominated by `{s₁,s₂}`, and the size-7 fiber is dominated by `{g,v₀,w}` / `{v₀,w,x}` / `{g,x,w}`
for a good `g` and a bad `v₀` routed by the size-7 connector. -/
theorem delZ_s4_k2_n15_237_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn15 : Fintype.card V = 15)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hsmall : ∃ i : Fin 3, (delZ_s4_cutFiber z S f i).card = 2)
    (hmid : ∃ i : Fin 3, (delZ_s4_cutFiber z S f i).card = 3)
    (hbig : ∃ i : Fin 3, (delZ_s4_cutFiber z S f i).card = 7) : False := by
  classical
  obtain ⟨s1, s2, _, hS_eq⟩ := Finset.card_eq_two.mp hS2
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hs1z : s1 ≠ z := fun h => hzS (h ▸ hs1S)
  have hs2z : s2 ≠ z := fun h => hzS (h ▸ hs2S)
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  obtain ⟨i2, hi2_card⟩ := hsmall
  obtain ⟨i3, hi3_card⟩ := hmid
  obtain ⟨i7, hi7_card⟩ := hbig
  have hi2_2 : (fib i2).card = 2 := by simpa [fib] using hi2_card
  have hi3_3 : (fib i3).card = 3 := by simpa [fib] using hi3_card
  have hi7_7 : (fib i7).card = 7 := by simpa [fib] using hi7_card
  have hi2_ne_i3 : i2 ≠ i3 := fun h => by
    have : 2 = 3 := by rw [← hi2_2, h, hi3_3]
    omega
  have hi2_ne_i7 : i2 ≠ i7 := fun h => by
    have : 2 = 7 := by rw [← hi2_2, h, hi7_7]
    omega
  have hi3_ne_i7 : i3 ≠ i7 := fun h => by
    have : 3 = 7 := by rw [← hi3_3, h, hi7_7]
    omega
  have hsum : ∑ i : Fin 3, (fib i).card = 12 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h12 : Fintype.card V - 1 - S.card = 12 := by omega
    simpa [fib] using h.trans h12
  have hcds : ∀ (D : Finset V), D.card ≤ 7 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hs2F : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S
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
  obtain ⟨a, c, hac, hfib_i2_eq⟩ := Finset.card_eq_two.mp hi2_2
  have ha_mem : a ∈ fib i2 := by rw [hfib_i2_eq]; exact mem_insert_self _ _
  have hc_mem : c ∈ fib i2 := by rw [hfib_i2_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have ha_z : G.Adj a z := ((G.mem_neighborFinset z a).mp (hfib_eq2_z i2 hi2_2 ha_mem)).symm
  have hc_z : G.Adj c z := ((G.mem_neighborFinset z c).mp (hfib_eq2_z i2 hi2_2 hc_mem)).symm
  have ha_nz : a ≠ z := by
    obtain ⟨⟨hz', _⟩, _⟩ := (mem_filter.mp ha_mem).2; exact hz'
  have ha_closed : ∀ w, G.Adj a w → w = c ∨ w = s1 ∨ w = s2 ∨ w = z := fun w hadj => by
    have hc := delZ_s4_cutFiber_closed G z S f hno i2 a ha_mem w hadj
    rcases hc with hfib' | hS | hz
    · have hw : w ∈ ({a, c} : Finset V) := by rw [← hfib_i2_eq]; exact hfib'
      rw [mem_insert, mem_singleton] at hw
      rcases hw with hwa | hwc
      · exact False.elim (G.irrefl (hwa ▸ hadj))
      · exact Or.inl hwc
    · rw [hS_eq] at hS
      rcases Finset.mem_insert.mp hS with h1 | h2
      · exact Or.inr (Or.inl h1)
      · have h2' : w = s2 := Finset.mem_singleton.mp h2
        exact Or.inr (Or.inr (Or.inl h2'))
    · exact Or.inr (Or.inr (Or.inr hz))
  have ha_s1 : G.Adj a s1 := by
    by_contra hna
    have hsub : G.neighborFinset a ⊆ ({c, s2, z} : Finset V) := fun w hw => by
      have hadj := (G.mem_neighborFinset a w).mp hw
      rcases ha_closed w hadj with hc | h1 | h2 | hz
      · rw [hc]; exact mem_insert_self c _
      · exact False.elim (hna (h1 ▸ hadj))
      · rw [h2]; exact mem_insert_of_mem (mem_insert_self s2 _)
      · rw [hz]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))
    have hle := card_le_card hsub
    have h3 : ({c, s2, z} : Finset V).card ≤ 3 := by
      have c1 := card_insert_le c (insert s2 ({z} : Finset V))
      have c2 := card_insert_le s2 ({z} : Finset V)
      rw [card_singleton] at c2; omega
    have hdeg : 4 ≤ (G.neighborFinset a).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest a ha_nz
    omega
  have ha_s2 : G.Adj a s2 := by
    by_contra hna
    have hsub : G.neighborFinset a ⊆ ({c, s1, z} : Finset V) := fun w hw => by
      have hadj := (G.mem_neighborFinset a w).mp hw
      rcases ha_closed w hadj with hc | h1 | h2 | hz
      · rw [hc]; exact mem_insert_self c _
      · rw [h1]; exact mem_insert_of_mem (mem_insert_self s1 _)
      · exact False.elim (hna (h2 ▸ hadj))
      · rw [hz]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))
    have hle := card_le_card hsub
    have h3 : ({c, s1, z} : Finset V).card ≤ 3 := by
      have c1 := card_insert_le c (insert s1 ({z} : Finset V))
      have c2 := card_insert_le s1 ({z} : Finset V)
      rw [card_singleton] at c2; omega
    have hdeg : 4 ≤ (G.neighborFinset a).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest a ha_nz
    omega
  have hdom3 : ∀ v ∈ fib i3, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib i3) hi3_3 (hzF i3) (hclosed i3) v hv
  have h7n : (fib i7).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib i7).card)
  obtain ⟨x7, hx7⟩ := h7n
  obtain ⟨g, hg_i7, b', hb', hgb'⟩ := delZ_s4_exists_edge_leaving G hConn (fib i7) hx7 (hzF i7)
  have hg_good : G.Adj g s1 ∨ G.Adj g s2 ∨ G.Adj g z := by
    have hc := hclosed i7 g hg_i7 b' hgb'
    rcases hc with hF | hS | hz
    · exact False.elim (hb' hF)
    · rw [hS_eq] at hS
      rcases Finset.mem_insert.mp hS with h1 | h2
      · exact Or.inl (h1 ▸ hgb')
      · have h2' : b' = s2 := Finset.mem_singleton.mp h2
        exact Or.inr (Or.inl (h2' ▸ hgb'))
    · exact Or.inr (Or.inr (hz ▸ hgb'))
  by_cases hno_bad : ¬ ∃ v0 ∈ fib i7, ¬ G.Adj v0 s1 ∧ ¬ G.Adj v0 s2 ∧ ¬ G.Adj v0 z
  · -- no bad vertex: D = {a, z, s1, s2}
    have hdom7_nobad : ∀ v ∈ fib i7, G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z := fun v hv => by
      by_cases h1 : G.Adj v s1
      · exact Or.inl h1
      · by_cases h2 : G.Adj v s2
        · exact Or.inr (Or.inl h2)
        · have hzv : G.Adj v z := by
            by_contra hnz; exact hno_bad ⟨v, hv, ⟨h1, ⟨h2, hnz⟩⟩⟩
          exact Or.inr (Or.inr hzv)
    let D : Finset V := insert s2 (insert s1 (insert z ({a} : Finset V)))
    have hD_card : D.card ≤ 7 := by
      dsimp only [D]
      have c1 := card_insert_le s2 (insert s1 (insert z ({a} : Finset V)))
      have c2 := card_insert_le s1 (insert z ({a} : Finset V))
      have c3 := card_insert_le z ({a} : Finset V)
      rw [card_singleton] at c3; omega
    have hD_conn : IsConnectedSet G D := by
      dsimp only [D]
      have h0 : IsConnectedSet G ({a} : Finset V) := isConnectedSet_singleton G a
      have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self a) ha_z.symm
      have h2 := isConnectedSet_insert_of_adj G h1 (by simp) ha_s1.symm
      exact isConnectedSet_insert_of_adj G h2 (by simp) ha_s2.symm
    have hD_dom : IsDomSet G D := by
      intro v
      by_cases hva : v = a
      · exact ⟨a, by simp [D], by rw [hva]; exact mem_insert_self a (G.neighborFinset a)⟩
      · by_cases hvc : v = c
        · exact ⟨z, by simp [D], by rw [hvc]; exact mem_insert_of_mem ((G.mem_neighborFinset c z).mpr hc_z)⟩
        · by_cases hvz : v = z
          · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
          · by_cases hv1 : v = s1
            · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
            · by_cases hv2 : v = s2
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
                have ht : t = i2 ∨ t = i3 ∨ t = i7 := fin3_cover i2 i3 i7 t hi2_ne_i3 hi2_ne_i7 hi3_ne_i7
                rcases ht with h2 | h3 | h7
                · have hvac : v ∈ ({a, c} : Finset V) := by rw [← hfib_i2_eq]; exact (h2 ▸ hvt)
                  rw [mem_insert, mem_singleton] at hvac
                  rcases hvac with hva' | hvc'
                  · exact False.elim (hva hva')
                  · exact False.elim (hvc hvc')
                · rcases hdom3 v (h3 ▸ hvt) with h1 | h2'
                  · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                  · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2')⟩
                · rcases hdom7_nobad v (h7 ▸ hvt) with h1 | h2' | hz'
                  · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                  · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2')⟩
                  · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hz')⟩
    exact hcds D hD_card hD_conn hD_dom
  · -- some bad vertex exists
    have hbad : ∃ v0 ∈ fib i7, ¬ G.Adj v0 s1 ∧ ¬ G.Adj v0 s2 ∧ ¬ G.Adj v0 z := by
      by_contra h; exact hno_bad h
    obtain ⟨v0, hv0_i7, hv0_bad⟩ := hbad
    by_cases hbad_ng : ∃ v0 ∈ fib i7, (¬ G.Adj v0 s1 ∧ ¬ G.Adj v0 s2 ∧ ¬ G.Adj v0 z) ∧ ¬ G.Adj v0 g
    · -- some bad vertex misses g: use the size-7 connector
      obtain ⟨v0, hv0_i7, hv0_bad, hv0_ng⟩ := hbad_ng
      have hconn := delZ_s4_size7_bad_conn G hConn z hrest s1 s2 S hS_eq (fib i7) hi7_7 (hzF i7) (hclosed i7) v0 g hv0_i7 hg_i7 hv0_ng hv0_bad hg_good
      obtain ⟨w, hw_i7, hvw, hw_cases⟩ := hconn
      let M : Finset V := ((fib i7).erase v0).filter (fun t => ¬ G.Adj v0 t)
      have hv0_dom : M.card ≤ 2 ∧
          ∀ x ∈ fib i7, x = v0 ∨ G.Adj v0 x ∨ x ∈ M := by
        constructor
        · have h := delZ_s4_bad_miss_le G z hrest s1 s2 S hS_eq (fib i7) (hzF i7) (hclosed i7) v0 hv0_i7 hv0_bad.1 hv0_bad.2.1 hv0_bad.2.2
          rw [hi7_7] at h; simpa [M] using h
        · intro x hx
          by_cases hxv : x = v0
          · exact Or.inl hxv
          · by_cases hadj : G.Adj v0 x
            · exact Or.inr (Or.inl hadj)
            · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxv, hx⟩, hadj⟩))
      have hv0_cover : ∀ x ∈ fib i7, x = v0 ∨ G.Adj v0 x ∨ x ∈ M := by
        intro x hx; simpa [M] using hv0_dom.2 x hx
      have hM_le2 : M.card ≤ 2 := by simpa [M] using hv0_dom.1
      have hM_miss3 : ∀ b ∈ M, ∀ p ∈ fib i7, ∀ q ∈ fib i7,
          v0 ≠ p → v0 ≠ q → p ≠ q → b ≠ p → b ≠ q →
          (¬ G.Adj b s1 ∧ ¬ G.Adj b s2 ∧ ¬ G.Adj b z) → ¬ G.Adj b p → ¬ G.Adj b q → False :=
        fun b hbM p hp q hq hvp hvq hpq hbp hbq hbbad hbp' hbq' => by
          have hb_er : b ∈ (fib i7).erase v0 := (Finset.mem_filter.mp hbM).1
          have hbF : b ∈ fib i7 := (Finset.mem_erase.mp hb_er).2
          have hb_ne_v0 : b ≠ v0 := (Finset.mem_erase.mp hb_er).1
          have hb_miss_v0 : ¬ G.Adj b v0 := fun h => (Finset.mem_filter.mp hbM).2 h.symm
          have hmiss_le := delZ_s4_bad_miss_le G z hrest s1 s2 S hS_eq (fib i7) (hzF i7) (hclosed i7) b hbF hbbad.1 hbbad.2.1 hbbad.2.2
          have hv0_in_Mb : v0 ∈ ((fib i7).erase b).filter (fun t => ¬ G.Adj b t) :=
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hb_ne_v0.symm, hv0_i7⟩, hb_miss_v0⟩
          have hp_in_Mb : p ∈ ((fib i7).erase b).filter (fun t => ¬ G.Adj b t) :=
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hbp.symm, hp⟩, hbp'⟩
          have hq_in_Mb : q ∈ ((fib i7).erase b).filter (fun t => ¬ G.Adj b t) :=
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hbq.symm, hq⟩, hbq'⟩
          have htriple : ({v0, p, q} : Finset V) ⊆ ((fib i7).erase b).filter (fun t => ¬ G.Adj b t) := by
            intro t ht; rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl
            · exact hv0_in_Mb
            · exact hp_in_Mb
            · exact hq_in_Mb
          have hcard3 : ({v0, p, q} : Finset V).card = 3 := by
            simp [card_insert_of_notMem, Finset.card_singleton, Finset.mem_singleton, hvp, hvq, hpq]
          have hle := Finset.card_le_card htriple
          rw [hcard3] at hle
          omega
      by_cases hw_goodish : G.Adj w s1 ∨ G.Adj w s2 ∨ G.Adj w z ∨ G.Adj w g
      · -- level 1: D = {a, z, s1, s2, g, v0, w}
        have hM_bad_to_wg : ∀ b ∈ M, (¬ G.Adj b s1 ∧ ¬ G.Adj b s2 ∧ ¬ G.Adj b z) → G.Adj b w ∨ G.Adj b g :=
          fun b hbM hbbad => by
            by_contra hno'; push_neg at hno'
            have hb_er : b ∈ (fib i7).erase v0 := (Finset.mem_filter.mp hbM).1
            have hb_miss_v0 : ¬ G.Adj b v0 := fun h => (Finset.mem_filter.mp hbM).2 h.symm
            have hw_ne_v0 : v0 ≠ w := hvw.ne
            have hg_ne_v0 : v0 ≠ g := by
              rcases hg_good with h1 | h2 | h3
              · exact fun h => hv0_bad.1 (h ▸ h1)
              · exact fun h => hv0_bad.2.1 (h ▸ h2)
              · exact fun h => hv0_bad.2.2 (h ▸ h3)
            have hw_ne_g : w ≠ g := fun h => hv0_ng (h.symm ▸ hvw)
            have hb_ne_w : b ≠ w := fun h => hb_miss_v0 (h ▸ hvw).symm
            have hb_ne_g : b ≠ g := by
              rcases hg_good with h1 | h2 | h3
              · exact fun h => hbbad.1 (h ▸ h1)
              · exact fun h => hbbad.2.1 (h ▸ h2)
              · exact fun h => hbbad.2.2 (h ▸ h3)
            exact hM_miss3 b hbM w hw_i7 g hg_i7 hw_ne_v0 hg_ne_v0 hw_ne_g hb_ne_w hb_ne_g hbbad hno'.1 hno'.2
        let D : Finset V := insert v0 (insert w (insert g (insert s2 (insert s1 (insert z ({a} : Finset V))))))
        have hD_card : D.card ≤ 7 := by
          dsimp only [D]
          have c1 := card_insert_le v0 (insert w (insert g (insert s2 (insert s1 (insert z ({a} : Finset V))))))
          have c2 := card_insert_le w (insert g (insert s2 (insert s1 (insert z ({a} : Finset V)))))
          have c3 := card_insert_le g (insert s2 (insert s1 (insert z ({a} : Finset V))))
          have c4 := card_insert_le s2 (insert s1 (insert z ({a} : Finset V)))
          have c5 := card_insert_le s1 (insert z ({a} : Finset V))
          have c6 := card_insert_le z ({a} : Finset V)
          rw [card_singleton] at c6; omega
        have hD_conn : IsConnectedSet G D := by
          dsimp only [D]
          have h0 : IsConnectedSet G ({a} : Finset V) := isConnectedSet_singleton G a
          have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self a) ha_z.symm
          have h2 := isConnectedSet_insert_of_adj G h1 (by simp) ha_s1.symm
          have h3 := isConnectedSet_insert_of_adj G h2 (by simp) ha_s2.symm
          have h4 : IsConnectedSet G (insert g (insert s2 (insert s1 (insert z ({a} : Finset V))))) := by
            rcases hg_good with hgs1 | hgs2 | hgz
            · exact isConnectedSet_insert_of_adj G h3 (by simp) hgs1
            · exact isConnectedSet_insert_of_adj G h3 (by simp) hgs2
            · exact isConnectedSet_insert_of_adj G h3 (by simp) hgz
          have h5 : IsConnectedSet G (insert w (insert g (insert s2 (insert s1 (insert z ({a} : Finset V)))))) := by
            rcases hw_goodish with hws1 | hws2 | hwz | hwg
            · exact isConnectedSet_insert_of_adj G h4 (by simp) hws1
            · exact isConnectedSet_insert_of_adj G h4 (by simp) hws2
            · exact isConnectedSet_insert_of_adj G h4 (by simp) hwz
            · exact isConnectedSet_insert_of_adj G h4 (by simp) hwg
          exact isConnectedSet_insert_of_adj G h5 (by simp) hvw
        have hD_dom : IsDomSet G D := by
          intro v
          by_cases hva : v = a
          · exact ⟨a, by simp [D], by rw [hva]; exact mem_insert_self a (G.neighborFinset a)⟩
          · by_cases hvc : v = c
            · exact ⟨z, by simp [D], by rw [hvc]; exact mem_insert_of_mem ((G.mem_neighborFinset c z).mpr hc_z)⟩
            · by_cases hvz : v = z
              · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
              · by_cases hv1 : v = s1
                · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
                · by_cases hv2 : v = s2
                  · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
                  · by_cases hvgv : v = g
                    · exact ⟨g, by simp [D], by rw [hvgv]; exact mem_insert_self g (G.neighborFinset g)⟩
                    · by_cases hvv0 : v = v0
                      · exact ⟨v0, by simp [D], by rw [hvv0]; exact mem_insert_self v0 (G.neighborFinset v0)⟩
                      · by_cases hvwv : v = w
                        · exact ⟨w, by simp [D], by rw [hvwv]; exact mem_insert_self w (G.neighborFinset w)⟩
                        · have hvS : v ∉ S := by
                            intro h; rw [hS_eq] at h
                            rcases Finset.mem_insert.mp h with rfl | hx2
                            · exact hv1 rfl
                            · exact hv2 (Finset.mem_singleton.mp hx2)
                          have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                          let t : Fin 3 := f ⟨v, hvn⟩
                          have hvt : v ∈ fib t := by
                            dsimp only [fib, delZ_s4_cutFiber]; refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                          have ht : t = i2 ∨ t = i3 ∨ t = i7 := fin3_cover i2 i3 i7 t hi2_ne_i3 hi2_ne_i7 hi3_ne_i7
                          rcases ht with h2 | h3 | h7
                          · have hvac : v ∈ ({a, c} : Finset V) := by rw [← hfib_i2_eq]; exact (h2 ▸ hvt)
                            rw [mem_insert, mem_singleton] at hvac
                            rcases hvac with hva' | hvc'
                            · exact False.elim (hva hva')
                            · exact False.elim (hvc hvc')
                          · rcases hdom3 v (h3 ▸ hvt) with h1 | h2'
                            · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                            · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2')⟩
                          · have hvi7 : v ∈ fib i7 := h7 ▸ hvt
                            rcases hv0_cover v hvi7 with hvv0' | hv0v | hvM
                            · exact ⟨v0, by simp [D], by rw [hvv0']; exact mem_insert_self v0 (G.neighborFinset v0)⟩
                            · exact ⟨v0, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v v0).mpr hv0v.symm)⟩
                            · by_cases hgoodv : G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z
                              · rcases hgoodv with h1 | h2' | hz'
                                · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                                · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2')⟩
                                · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hz')⟩
                              · have hvb : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 ∧ ¬ G.Adj v z := by
                                  simpa [not_or] using hgoodv
                                rcases hM_bad_to_wg v hvM hvb with hvw' | hvg'
                                · exact ⟨w, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v w).mpr hvw')⟩
                                · exact ⟨g, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hvg')⟩
        exact hcds D hD_card hD_conn hD_dom
      · -- level 2
        have hw_badx : ¬ G.Adj w s1 ∧ ¬ G.Adj w s2 ∧ ¬ G.Adj w z ∧ ∃ x, x ∈ fib i7 ∧ G.Adj w x ∧ (G.Adj x s1 ∨ G.Adj x s2 ∨ G.Adj x z ∨ G.Adj x g) := by
          have hnot4 : ¬ G.Adj w s1 ∧ ¬ G.Adj w s2 ∧ ¬ G.Adj w z ∧ ¬ G.Adj w g := by
            simpa [not_or] using hw_goodish
          rcases hw_cases with h1 | h2 | h3 | h4 | h5
          · exact False.elim (hnot4.1 h1)
          · exact False.elim (hnot4.2.1 h2)
          · exact False.elim (hnot4.2.2.1 h3)
          · exact False.elim (hnot4.2.2.2 h4)
          · exact h5
        obtain ⟨hw_bad1, hw_bad2, hw_bad3, x, hx_i7, hwx, hx_goodish⟩ := hw_badx
        by_cases hx_sgood : G.Adj x s1 ∨ G.Adj x s2 ∨ G.Adj x z
        · -- x ~ s1/s2/z: D = {a, z, s1, s2, v0, w, x}
          have hM_bad_to_wx : ∀ b ∈ M, (¬ G.Adj b s1 ∧ ¬ G.Adj b s2 ∧ ¬ G.Adj b z) → G.Adj b w ∨ G.Adj b x :=
            fun b hbM hbbad => by
              by_contra hno'; push_neg at hno'
              have hb_er : b ∈ (fib i7).erase v0 := (Finset.mem_filter.mp hbM).1
              have hb_miss_v0 : ¬ G.Adj b v0 := fun h => (Finset.mem_filter.mp hbM).2 h.symm
              have hw_ne_v0 : v0 ≠ w := hvw.ne
              have hx_ne_v0 : v0 ≠ x := by
                rcases hx_sgood with h1 | h2 | h3
                · exact fun h => hv0_bad.1 (h ▸ h1)
                · exact fun h => hv0_bad.2.1 (h ▸ h2)
                · exact fun h => hv0_bad.2.2 (h ▸ h3)
              have hw_ne_x : w ≠ x := hwx.ne
              have hb_ne_w : b ≠ w := fun h => hb_miss_v0 (h ▸ hvw).symm
              have hb_ne_x : b ≠ x := by
                rcases hx_sgood with h1 | h2 | h3
                · exact fun h => hbbad.1 (h ▸ h1)
                · exact fun h => hbbad.2.1 (h ▸ h2)
                · exact fun h => hbbad.2.2 (h ▸ h3)
              exact hM_miss3 b hbM w hw_i7 x hx_i7 hw_ne_v0 hx_ne_v0 hw_ne_x hb_ne_w hb_ne_x hbbad hno'.1 hno'.2
          let D : Finset V := insert v0 (insert w (insert x (insert s2 (insert s1 (insert z ({a} : Finset V))))))
          have hD_card : D.card ≤ 7 := by
            dsimp only [D]
            have c1 := card_insert_le v0 (insert w (insert x (insert s2 (insert s1 (insert z ({a} : Finset V))))))
            have c2 := card_insert_le w (insert x (insert s2 (insert s1 (insert z ({a} : Finset V)))))
            have c3 := card_insert_le x (insert s2 (insert s1 (insert z ({a} : Finset V))))
            have c4 := card_insert_le s2 (insert s1 (insert z ({a} : Finset V)))
            have c5 := card_insert_le s1 (insert z ({a} : Finset V))
            have c6 := card_insert_le z ({a} : Finset V)
            rw [card_singleton] at c6; omega
          have hD_conn : IsConnectedSet G D := by
            dsimp only [D]
            have h0 : IsConnectedSet G ({a} : Finset V) := isConnectedSet_singleton G a
            have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self a) ha_z.symm
            have h2 := isConnectedSet_insert_of_adj G h1 (by simp) ha_s1.symm
            have h3 := isConnectedSet_insert_of_adj G h2 (by simp) ha_s2.symm
            have h4 : IsConnectedSet G (insert x (insert s2 (insert s1 (insert z ({a} : Finset V))))) := by
              rcases hx_sgood with hxs1 | hxs2 | hxz
              · exact isConnectedSet_insert_of_adj G h3 (by simp) hxs1
              · exact isConnectedSet_insert_of_adj G h3 (by simp) hxs2
              · exact isConnectedSet_insert_of_adj G h3 (by simp) hxz
            have h5 := isConnectedSet_insert_of_adj G h4 (by simp) hwx
            exact isConnectedSet_insert_of_adj G h5 (by simp) hvw
          have hD_dom : IsDomSet G D := by
            intro v
            by_cases hva : v = a
            · exact ⟨a, by simp [D], by rw [hva]; exact mem_insert_self a (G.neighborFinset a)⟩
            · by_cases hvc : v = c
              · exact ⟨z, by simp [D], by rw [hvc]; exact mem_insert_of_mem ((G.mem_neighborFinset c z).mpr hc_z)⟩
              · by_cases hvz : v = z
                · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
                · by_cases hv1 : v = s1
                  · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
                  · by_cases hv2 : v = s2
                    · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
                    · by_cases hvv0 : v = v0
                      · exact ⟨v0, by simp [D], by rw [hvv0]; exact mem_insert_self v0 (G.neighborFinset v0)⟩
                      · by_cases hvwv : v = w
                        · exact ⟨w, by simp [D], by rw [hvwv]; exact mem_insert_self w (G.neighborFinset w)⟩
                        · by_cases hvxv : v = x
                          · exact ⟨x, by simp [D], by rw [hvxv]; exact mem_insert_self x (G.neighborFinset x)⟩
                          · have hvS : v ∉ S := by
                              intro h; rw [hS_eq] at h
                              rcases Finset.mem_insert.mp h with rfl | hx2
                              · exact hv1 rfl
                              · exact hv2 (Finset.mem_singleton.mp hx2)
                            have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                            let t : Fin 3 := f ⟨v, hvn⟩
                            have hvt : v ∈ fib t := by
                              dsimp only [fib, delZ_s4_cutFiber]; refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                            have ht : t = i2 ∨ t = i3 ∨ t = i7 := fin3_cover i2 i3 i7 t hi2_ne_i3 hi2_ne_i7 hi3_ne_i7
                            rcases ht with h2 | h3 | h7
                            · have hvac : v ∈ ({a, c} : Finset V) := by rw [← hfib_i2_eq]; exact (h2 ▸ hvt)
                              rw [mem_insert, mem_singleton] at hvac
                              rcases hvac with hva' | hvc'
                              · exact False.elim (hva hva')
                              · exact False.elim (hvc hvc')
                            · rcases hdom3 v (h3 ▸ hvt) with h1 | h2'
                              · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                              · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2')⟩
                            · have hvi7 : v ∈ fib i7 := h7 ▸ hvt
                              rcases hv0_cover v hvi7 with hvv0' | hv0v | hvM
                              · exact ⟨v0, by simp [D], by rw [hvv0']; exact mem_insert_self v0 (G.neighborFinset v0)⟩
                              · exact ⟨v0, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v v0).mpr hv0v.symm)⟩
                              · by_cases hgoodv : G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z
                                · rcases hgoodv with h1 | h2' | hz'
                                  · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                                  · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2')⟩
                                  · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hz')⟩
                                · have hvb : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 ∧ ¬ G.Adj v z := by
                                    simpa [not_or] using hgoodv
                                  rcases hM_bad_to_wx v hvM hvb with hvw' | hvx'
                                  · exact ⟨w, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v w).mpr hvw')⟩
                                  · exact ⟨x, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v x).mpr hvx')⟩
          exact hcds D hD_card hD_conn hD_dom
        · -- x misses s1,s2,z: x bad, x ~ g. D = {a, z, s1, s2, g, x, w}
          have hx_bad : ¬ G.Adj x s1 ∧ ¬ G.Adj x s2 ∧ ¬ G.Adj x z := by simpa [not_or] using hx_sgood
          have hxg : G.Adj x g := by
            rcases hx_goodish with h1 | h2 | h3 | h4
            · exact False.elim (hx_bad.1 h1)
            · exact False.elim (hx_bad.2.1 h2)
            · exact False.elim (hx_bad.2.2 h3)
            · exact h4
          let Mx : Finset V := ((fib i7).erase x).filter (fun t => ¬ G.Adj x t)
          have hx_dom : Mx.card ≤ 2 ∧
              ∀ y ∈ fib i7, y = x ∨ G.Adj x y ∨ y ∈ Mx := by
            constructor
            · have h := delZ_s4_bad_miss_le G z hrest s1 s2 S hS_eq (fib i7) (hzF i7) (hclosed i7) x hx_i7 hx_bad.1 hx_bad.2.1 hx_bad.2.2
              rw [hi7_7] at h; simpa [Mx] using h
            · intro y hy
              by_cases hyx : y = x
              · exact Or.inl hyx
              · by_cases hadj : G.Adj x y
                · exact Or.inr (Or.inl hadj)
                · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hyx, hy⟩, hadj⟩))
          have hx_cover : ∀ y ∈ fib i7, y = x ∨ G.Adj x y ∨ y ∈ Mx := by
            intro y hy; simpa [Mx] using hx_dom.2 y hy
          have hMx_bad_to_wg : ∀ b ∈ Mx, (¬ G.Adj b s1 ∧ ¬ G.Adj b s2 ∧ ¬ G.Adj b z) → G.Adj b w ∨ G.Adj b g :=
            fun b hbMx hbbad => by
              by_contra hno'; push_neg at hno'
              have hb_er : b ∈ (fib i7).erase x := (Finset.mem_filter.mp hbMx).1
              have hbF : b ∈ fib i7 := (Finset.mem_erase.mp hb_er).2
              have hb_ne_x : b ≠ x := (Finset.mem_erase.mp hb_er).1
              have hb_miss_x : ¬ G.Adj b x := fun h => (Finset.mem_filter.mp hbMx).2 h.symm
              have hw_ne_x : x ≠ w := hwx.ne.symm
              have hg_ne_x : x ≠ g := hxg.ne
              have hw_ne_g : w ≠ g := by
                rcases hg_good with h1 | h2 | h3
                · exact fun h => hw_bad1 (h ▸ h1)
                · exact fun h => hw_bad2 (h ▸ h2)
                · exact fun h => hw_bad3 (h ▸ h3)
              have hb_ne_w : b ≠ w := fun h => hb_miss_x (h ▸ hwx)
              have hb_ne_g : b ≠ g := by
                rcases hg_good with h1 | h2 | h3
                · exact fun h => hbbad.1 (h ▸ h1)
                · exact fun h => hbbad.2.1 (h ▸ h2)
                · exact fun h => hbbad.2.2 (h ▸ h3)
              have hmiss_le := delZ_s4_bad_miss_le G z hrest s1 s2 S hS_eq (fib i7) (hzF i7) (hclosed i7) b hbF hbbad.1 hbbad.2.1 hbbad.2.2
              have hx_in_Mb : x ∈ ((fib i7).erase b).filter (fun t => ¬ G.Adj b t) :=
                Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hb_ne_x.symm, hx_i7⟩, hb_miss_x⟩
              have hw_in_Mb : w ∈ ((fib i7).erase b).filter (fun t => ¬ G.Adj b t) :=
                Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hb_ne_w.symm, hw_i7⟩, hno'.1⟩
              have hg_in_Mb : g ∈ ((fib i7).erase b).filter (fun t => ¬ G.Adj b t) :=
                Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hb_ne_g.symm, hg_i7⟩, hno'.2⟩
              have htriple : ({x, w, g} : Finset V) ⊆ ((fib i7).erase b).filter (fun t => ¬ G.Adj b t) := by
                intro t ht; rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl | rfl
                · exact hx_in_Mb
                · exact hw_in_Mb
                · exact hg_in_Mb
              have hcard3 : ({x, w, g} : Finset V).card = 3 := by
                simp [card_insert_of_notMem, Finset.card_singleton, Finset.mem_singleton, hw_ne_x, hg_ne_x, hw_ne_g]
              have hle := Finset.card_le_card htriple
              rw [hcard3] at hle
              omega
          let D : Finset V := insert w (insert x (insert g (insert s2 (insert s1 (insert z ({a} : Finset V))))))
          have hD_card : D.card ≤ 7 := by
            dsimp only [D]
            have c1 := card_insert_le w (insert x (insert g (insert s2 (insert s1 (insert z ({a} : Finset V))))))
            have c2 := card_insert_le x (insert g (insert s2 (insert s1 (insert z ({a} : Finset V)))))
            have c3 := card_insert_le g (insert s2 (insert s1 (insert z ({a} : Finset V))))
            have c4 := card_insert_le s2 (insert s1 (insert z ({a} : Finset V)))
            have c5 := card_insert_le s1 (insert z ({a} : Finset V))
            have c6 := card_insert_le z ({a} : Finset V)
            rw [card_singleton] at c6; omega
          have hD_conn : IsConnectedSet G D := by
            dsimp only [D]
            have h0 : IsConnectedSet G ({a} : Finset V) := isConnectedSet_singleton G a
            have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self a) ha_z.symm
            have h2 := isConnectedSet_insert_of_adj G h1 (by simp) ha_s1.symm
            have h3 := isConnectedSet_insert_of_adj G h2 (by simp) ha_s2.symm
            have h4 : IsConnectedSet G (insert g (insert s2 (insert s1 (insert z ({a} : Finset V))))) := by
              rcases hg_good with hgs1 | hgs2 | hgz
              · exact isConnectedSet_insert_of_adj G h3 (by simp) hgs1
              · exact isConnectedSet_insert_of_adj G h3 (by simp) hgs2
              · exact isConnectedSet_insert_of_adj G h3 (by simp) hgz
            have h5 := isConnectedSet_insert_of_adj G h4 (by simp) hxg
            exact isConnectedSet_insert_of_adj G h5 (by simp) hwx
          have hD_dom : IsDomSet G D := by
            intro v
            by_cases hva : v = a
            · exact ⟨a, by simp [D], by rw [hva]; exact mem_insert_self a (G.neighborFinset a)⟩
            · by_cases hvc : v = c
              · exact ⟨z, by simp [D], by rw [hvc]; exact mem_insert_of_mem ((G.mem_neighborFinset c z).mpr hc_z)⟩
              · by_cases hvz : v = z
                · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
                · by_cases hv1 : v = s1
                  · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
                  · by_cases hv2 : v = s2
                    · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
                    · by_cases hvgv : v = g
                      · exact ⟨g, by simp [D], by rw [hvgv]; exact mem_insert_self g (G.neighborFinset g)⟩
                      · by_cases hvxv : v = x
                        · exact ⟨x, by simp [D], by rw [hvxv]; exact mem_insert_self x (G.neighborFinset x)⟩
                        · by_cases hvwv : v = w
                          · exact ⟨w, by simp [D], by rw [hvwv]; exact mem_insert_self w (G.neighborFinset w)⟩
                          · have hvS : v ∉ S := by
                              intro h; rw [hS_eq] at h
                              rcases Finset.mem_insert.mp h with rfl | hx2
                              · exact hv1 rfl
                              · exact hv2 (Finset.mem_singleton.mp hx2)
                            have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                            let t : Fin 3 := f ⟨v, hvn⟩
                            have hvt : v ∈ fib t := by
                              dsimp only [fib, delZ_s4_cutFiber]; refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                            have ht : t = i2 ∨ t = i3 ∨ t = i7 := fin3_cover i2 i3 i7 t hi2_ne_i3 hi2_ne_i7 hi3_ne_i7
                            rcases ht with h2 | h3 | h7
                            · have hvac : v ∈ ({a, c} : Finset V) := by rw [← hfib_i2_eq]; exact (h2 ▸ hvt)
                              rw [mem_insert, mem_singleton] at hvac
                              rcases hvac with hva' | hvc'
                              · exact False.elim (hva hva')
                              · exact False.elim (hvc hvc')
                            · rcases hdom3 v (h3 ▸ hvt) with h1 | h2'
                              · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                              · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2')⟩
                            · have hvi7 : v ∈ fib i7 := h7 ▸ hvt
                              rcases hx_cover v hvi7 with hxv | hxv' | hvMx
                              · exact ⟨x, by simp [D], by rw [hxv]; exact mem_insert_self x (G.neighborFinset x)⟩
                              · exact ⟨x, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v x).mpr hxv'.symm)⟩
                              · by_cases hgoodv : G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z
                                · rcases hgoodv with h1 | h2' | hz'
                                  · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                                  · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2')⟩
                                  · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hz')⟩
                                · have hvb : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 ∧ ¬ G.Adj v z := by
                                    simpa [not_or] using hgoodv
                                  rcases hMx_bad_to_wg v hvMx hvb with hvw' | hvg'
                                  · exact ⟨w, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v w).mpr hvw')⟩
                                  · exact ⟨g, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hvg')⟩
          exact hcds D hD_card hD_conn hD_dom
    · -- all bad vertices are adjacent to g: D = {a, z, s1, s2, g, v0}
      have hv0_g : G.Adj v0 g := by
        by_contra hng; exact hbad_ng ⟨v0, hv0_i7, hv0_bad, hng⟩
      let D : Finset V := insert v0 (insert g (insert s2 (insert s1 (insert z ({a} : Finset V)))))
      have hD_card : D.card ≤ 7 := by
        dsimp only [D]
        have c1 := card_insert_le v0 (insert g (insert s2 (insert s1 (insert z ({a} : Finset V)))))
        have c2 := card_insert_le g (insert s2 (insert s1 (insert z ({a} : Finset V))))
        have c3 := card_insert_le s2 (insert s1 (insert z ({a} : Finset V)))
        have c4 := card_insert_le s1 (insert z ({a} : Finset V))
        have c5 := card_insert_le z ({a} : Finset V)
        rw [card_singleton] at c5; omega
      have hD_conn : IsConnectedSet G D := by
        dsimp only [D]
        have h0 : IsConnectedSet G ({a} : Finset V) := isConnectedSet_singleton G a
        have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self a) ha_z.symm
        have h2 := isConnectedSet_insert_of_adj G h1 (by simp) ha_s1.symm
        have h3 := isConnectedSet_insert_of_adj G h2 (by simp) ha_s2.symm
        have h4 : IsConnectedSet G (insert g (insert s2 (insert s1 (insert z ({a} : Finset V))))) := by
          rcases hg_good with hgs1 | hgs2 | hgz
          · exact isConnectedSet_insert_of_adj G h3 (by simp) hgs1
          · exact isConnectedSet_insert_of_adj G h3 (by simp) hgs2
          · exact isConnectedSet_insert_of_adj G h3 (by simp) hgz
        exact isConnectedSet_insert_of_adj G h4 (by simp) hv0_g
      have hD_dom : IsDomSet G D := by
        intro v
        by_cases hva : v = a
        · exact ⟨a, by simp [D], by rw [hva]; exact mem_insert_self a (G.neighborFinset a)⟩
        · by_cases hvc : v = c
          · exact ⟨z, by simp [D], by rw [hvc]; exact mem_insert_of_mem ((G.mem_neighborFinset c z).mpr hc_z)⟩
          · by_cases hvz : v = z
            · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
            · by_cases hv1 : v = s1
              · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
              · by_cases hv2 : v = s2
                · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
                · by_cases hvgv : v = g
                  · exact ⟨g, by simp [D], by rw [hvgv]; exact mem_insert_self g (G.neighborFinset g)⟩
                  · by_cases hvv0 : v = v0
                    · exact ⟨v0, by simp [D], by rw [hvv0]; exact mem_insert_self v0 (G.neighborFinset v0)⟩
                    · have hvS : v ∉ S := by
                        intro h; rw [hS_eq] at h
                        rcases Finset.mem_insert.mp h with rfl | hx2
                        · exact hv1 rfl
                        · exact hv2 (Finset.mem_singleton.mp hx2)
                      have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                      let t : Fin 3 := f ⟨v, hvn⟩
                      have hvt : v ∈ fib t := by
                        dsimp only [fib, delZ_s4_cutFiber]; refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                      have ht : t = i2 ∨ t = i3 ∨ t = i7 := fin3_cover i2 i3 i7 t hi2_ne_i3 hi2_ne_i7 hi3_ne_i7
                      rcases ht with h2 | h3 | h7
                      · have hvac : v ∈ ({a, c} : Finset V) := by rw [← hfib_i2_eq]; exact (h2 ▸ hvt)
                        rw [mem_insert, mem_singleton] at hvac
                        rcases hvac with hva' | hvc'
                        · exact False.elim (hva hva')
                        · exact False.elim (hvc hvc')
                      · rcases hdom3 v (h3 ▸ hvt) with h1 | h2'
                        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2')⟩
                      · have hvi7 : v ∈ fib i7 := h7 ▸ hvt
                        by_cases hgoodv : G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z
                        · rcases hgoodv with h1 | h2' | hz'
                          · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
                          · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2')⟩
                          · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hz')⟩
                        · have hvb : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 ∧ ¬ G.Adj v z := by
                            simpa [not_or] using hgoodv
                          have hvg' : G.Adj v g := by
                            by_contra hng; exact hbad_ng ⟨v, hvi7, hvb, hng⟩
                          exact ⟨g, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hvg')⟩
      exact hcds D hD_card hD_conn hD_dom

/-- Domination helper: any `D` containing `a, b, z` dominates, since every fiber vertex is
`~ a ∨ ~ b ∨ ~ z`. -/
private lemma delZ_s4_k2_n15_three_dom (G : SimpleGraph V) [DecidableRel G.Adj]
    (z a b : V) (S : Finset V) (hzS : z ∉ S) (hS_eq : S = ({a, b} : Finset V))
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3)
    (fib : Fin 3 → Finset V) (hfib : ∀ i : Fin 3, fib i = delZ_s4_cutFiber z S f i)
    (hdom : ∀ i : Fin 3, ∀ v ∈ fib i, G.Adj v a ∨ G.Adj v b ∨ G.Adj v z)
    (D : Finset V) (haD : a ∈ D) (hbD : b ∈ D) (hzD : z ∈ D) : IsDomSet G D := by
  intro v
  by_cases hva : v = a
  · exact ⟨a, haD, by rw [hva]; exact mem_insert_self a (G.neighborFinset a)⟩
  by_cases hvb : v = b
  · exact ⟨b, hbD, by rw [hvb]; exact mem_insert_self b (G.neighborFinset b)⟩
  by_cases hvz : v = z
  · exact ⟨z, hzD, by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
  · have hvS : v ∉ S := by
      intro h; rw [hS_eq] at h
      rcases Finset.mem_insert.mp h with h1 | h2
      · exact hva h1
      · exact hvb (Finset.mem_singleton.mp h2)
    have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
    let i : Fin 3 := f ⟨v, hvn⟩
    have hvi : v ∈ fib i := by
      rw [hfib i]
      dsimp only [delZ_s4_cutFiber]
      refine Finset.mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
    rcases hdom i v hvi with h1 | h2 | h3
    · exact ⟨a, haD, mem_insert_of_mem ((G.mem_neighborFinset v a).mpr h1)⟩
    · exact ⟨b, hbD, mem_insert_of_mem ((G.mem_neighborFinset v b).mpr h2)⟩
    · exact ⟨z, hzD, mem_insert_of_mem ((G.mem_neighborFinset v z).mpr h3)⟩

/-- `k = 2`, `n = 15`, multiset `(4,4,4)`, `¬ s₁ ~ s₂`: all three fibers have size `4`, so
`dom3_le4` makes `{s₁, s₂, z}` dominate everything. Connectivity is repaired by a small
connector (`b ~ s₂` plus, if needed, a fiber-mate `c` with `c ~ s₁ ∨ c ~ z`). -/
theorem delZ_s4_k2_n15_444_nots12_contra (G : SimpleGraph V) [DecidableRel G.Adj]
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
    (hns12 : ¬ G.Adj s1 s2) : False := by
  classical
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hs1z : s1 ≠ z := fun h => hzS (h ▸ hs1S)
  have hs2z : s2 ≠ z := fun h => hzS (h ▸ hs2S)
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hfib : ∀ i : Fin 3, fib i = delZ_s4_cutFiber z S f i := fun _ => rfl
  have hsum : ∑ i : Fin 3, (fib i).card = 12 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h12 : Fintype.card V - 1 - S.card = 12 := by omega
    simpa [fib] using h.trans h12
  have hcds : ∀ (D : Finset V), D.card ≤ 7 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hs2F : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S
  have hge3' : ∀ i : Fin 3, 3 ≤ (fib i).card := fun i => by simpa [fib] using hge3 i
  have hle5' : ∀ i : Fin 3, (fib i).card ≤ 5 := fun i => by simpa [fib] using hle5 i
  have hno5' : ∀ i : Fin 3, (fib i).card ≠ 5 := fun i h => hno5 ⟨i, by simpa [fib] using h⟩
  have hle4 : ∀ i : Fin 3, (fib i).card ≤ 4 := fun i => by have hle := hle5' i; have hne := hno5' i; omega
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
  have hdom : ∀ i : Fin 3, ∀ v ∈ fib i, G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z := fun i v hv =>
    delZ_s4_dom3_le4 G z hrest s1 s2 S hS_eq (fib i) (le_of_eq (hfiber4 i)) (hzF i) (hclosed i) v hv
  -- connector: given `¬ sa ~ sb` and `z ≁ sb`, find `b ~ sb` reaching `{sa, z}`.
  have conn_sb : ∀ (sa sb : V) (hS_eq' : S = ({sa, sb} : Finset V))
      (hns : ¬ G.Adj sa sb) (hz_not_sb : ¬ G.Adj z sb),
      ∃ b : V, (∃ i : Fin 3, b ∈ fib i) ∧ G.Adj b sb ∧
        (G.Adj b sa ∨ G.Adj b z ∨ ∃ c : V, (∃ i : Fin 3, c ∈ fib i) ∧ G.Adj b c ∧ (G.Adj c sa ∨ G.Adj c z)) := by
    intro sa sb hS_eq' hns hz_not_sb
    have hsaS : sa ∈ S := by rw [hS_eq']; exact mem_insert_self _ _
    have hsbS : sb ∈ S := by rw [hS_eq']; exact mem_insert_of_mem (mem_singleton_self _)
    have hsaF : ∀ i : Fin 3, sa ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hsaS
    have hsbF : ∀ i : Fin 3, sb ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hsbS
    have hdom_g : ∀ i : Fin 3, ∀ v ∈ fib i, G.Adj v sa ∨ G.Adj v sb ∨ G.Adj v z := fun i v hv =>
      delZ_s4_dom3_le4 G z hrest sa sb S hS_eq' (fib i) (le_of_eq (hfiber4 i)) (hzF i) (hclosed i) v hv
    by_contra hno_conn
    push_neg at hno_conn
    have hno_conn' : ∀ b : V, (∃ i : Fin 3, b ∈ fib i) → G.Adj b sb →
        ¬ G.Adj b sa ∧ ¬ G.Adj b z ∧
        ∀ c : V, (∃ i : Fin 3, c ∈ fib i) → G.Adj b c → ¬ G.Adj c sa ∧ ¬ G.Adj c z := by
      intro b hbi hbsb
      have h := hno_conn b hbi hbsb
      exact ⟨h.1, h.2.1, fun c hci hbc => h.2.2 c hci hbc⟩
    let C : Finset V := insert sb (Finset.univ.filter (fun v => (∃ i : Fin 3, v ∈ fib i) ∧ ¬ G.Adj v sa ∧ ¬ G.Adj v z))
    have hC_closed : ∀ v ∈ C, ∀ w, G.Adj v w → w ∈ C := by
      intro v hv w hadj
      rw [Finset.mem_insert] at hv
      rcases hv with hvsb | hvF
      · subst v
        have hw_ne_sa : w ≠ sa := fun h => hns ((h ▸ hadj).symm)
        have hw_ne_z : w ≠ z := fun h => hz_not_sb ((h ▸ hadj).symm)
        have hwS : w ∉ S := by
          intro h; rw [hS_eq'] at h
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact hw_ne_sa h1
          · have h2' : w = sb := Finset.mem_singleton.mp h2
            exact False.elim (G.irrefl (h2' ▸ hadj))
        have hwn : w ≠ z ∧ w ∉ S := ⟨hw_ne_z, hwS⟩
        let i : Fin 3 := f ⟨w, hwn⟩
        have hwi : w ∈ fib i := by dsimp only [fib, delZ_s4_cutFiber]; refine mem_filter.mpr ⟨mem_univ w, ⟨hwn, rfl⟩⟩
        have hconn := hno_conn' w ⟨i, hwi⟩ hadj.symm
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨mem_univ w, ⟨⟨i, hwi⟩, hconn.1, hconn.2.1⟩⟩)
      · have hvF' := Finset.mem_filter.mp hvF
        obtain ⟨i, hvi⟩ := hvF'.2.1
        have hvn_sa : ¬ G.Adj v sa := hvF'.2.2.1
        have hvn_z : ¬ G.Adj v z := hvF'.2.2.2
        have hvsb : G.Adj v sb := by
          rcases hdom_g i v hvi with h1 | h2 | h3
          · exact False.elim (hvn_sa h1)
          · exact h2
          · exact False.elim (hvn_z h3)
        have hconn := hno_conn' v ⟨i, hvi⟩ hvsb
        have hc := hclosed i v hvi w hadj
        rcases hc with hwF | hwS | hwz
        · have hwn_sa : ¬ G.Adj w sa := (hconn.2.2 w ⟨i, hwF⟩ hadj).1
          have hwn_z : ¬ G.Adj w z := (hconn.2.2 w ⟨i, hwF⟩ hadj).2
          exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨mem_univ w, ⟨⟨i, hwF⟩, hwn_sa, hwn_z⟩⟩)
        · rw [hS_eq'] at hwS
          rcases Finset.mem_insert.mp hwS with h1 | h2
          · exact False.elim (hvn_sa (h1 ▸ hadj))
          · have h2' : w = sb := Finset.mem_singleton.mp h2
            exact h2' ▸ mem_insert_self sb (Finset.univ.filter (fun v => (∃ i : Fin 3, v ∈ fib i) ∧ ¬ G.Adj v sa ∧ ¬ G.Adj v z))
        · exact False.elim (hvn_z (hwz ▸ hadj))
    have hsb_in_C : sb ∈ C := by dsimp only [C]; exact mem_insert_self sb _
    have hsa_ne_sb : sa ≠ sb := by
      intro h
      have hcard2 : ({sa, sb} : Finset V).card = 2 := hS_eq'.symm ▸ hS2
      rw [h] at hcard2
      simp at hcard2
    have hsa_not_C : sa ∉ C := by
      dsimp only [C]
      intro h; rw [Finset.mem_insert] at h
      rcases h with hsa_sb | hsaF'
      · exact hsa_ne_sb hsa_sb
      · have hsaF'' : ∃ i : Fin 3, sa ∈ fib i := (Finset.mem_filter.mp hsaF').2.1
        obtain ⟨i, hsai⟩ := hsaF''
        exact hsaF i hsai
    obtain ⟨a, haC, b', hb', hab'⟩ := delZ_s4_exists_edge_leaving G hConn C hsb_in_C hsa_not_C
    exact hb' (hC_closed a haC b' hab')
  -- z's neighbour exists
  have hz_has_nbr : ∃ w : V, G.Adj z w := by
    obtain ⟨p⟩ := hConn z s1
    cases p with
    | nil => exact absurd rfl hs1z.symm
    | cons hzw _ => exact ⟨_, hzw⟩
  -- z-near CDS builder: z ~ sa, z ≁ sb. D = {z, sa, sb, b, [c]}.
  have z_near_cds : ∀ (sa sb : V) (hS_eq' : S = ({sa, sb} : Finset V))
      (hns : ¬ G.Adj sa sb) (hz_sa : G.Adj z sa) (hz_not_sb : ¬ G.Adj z sb), False := by
    intro sa sb hS_eq' hns hz_sa hz_not_sb
    have hdom' : ∀ i : Fin 3, ∀ v ∈ fib i, G.Adj v sa ∨ G.Adj v sb ∨ G.Adj v z := fun i v hv =>
      delZ_s4_dom3_le4 G z hrest sa sb S hS_eq' (fib i) (le_of_eq (hfiber4 i)) (hzF i) (hclosed i) v hv
    obtain ⟨b, hbi, hbsb, hbreach⟩ := conn_sb sa sb hS_eq' hns hz_not_sb
    rcases hbreach with hbsa | hbz | hbc
    · let D : Finset V := insert sb (insert b (insert sa ({z} : Finset V)))
      have hD_card : D.card ≤ 7 := by
        dsimp only [D]
        have c1 := card_insert_le sb (insert b (insert sa ({z} : Finset V)))
        have c2 := card_insert_le b (insert sa ({z} : Finset V))
        have c3 := card_insert_le sa ({z} : Finset V)
        rw [card_singleton] at c3; omega
      have hD_conn : IsConnectedSet G D := by
        dsimp only [D]
        have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
        have h1 := isConnectedSet_insert_of_adj G h0 (by simp) hz_sa.symm
        have h2 := isConnectedSet_insert_of_adj G h1 (by simp) hbsa
        exact isConnectedSet_insert_of_adj G h2 (by simp) hbsb.symm
      exact hcds D hD_card hD_conn (delZ_s4_k2_n15_three_dom G z sa sb S hzS hS_eq' f fib hfib hdom' D (by simp [D]) (by simp [D]) (by simp [D]))
    · let D : Finset V := insert sb (insert b (insert sa ({z} : Finset V)))
      have hD_card : D.card ≤ 7 := by
        dsimp only [D]
        have c1 := card_insert_le sb (insert b (insert sa ({z} : Finset V)))
        have c2 := card_insert_le b (insert sa ({z} : Finset V))
        have c3 := card_insert_le sa ({z} : Finset V)
        rw [card_singleton] at c3; omega
      have hD_conn : IsConnectedSet G D := by
        dsimp only [D]
        have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
        have h1 := isConnectedSet_insert_of_adj G h0 (by simp) hz_sa.symm
        have h2 := isConnectedSet_insert_of_adj G h1 (by simp) hbz
        exact isConnectedSet_insert_of_adj G h2 (by simp) hbsb.symm
      exact hcds D hD_card hD_conn (delZ_s4_k2_n15_three_dom G z sa sb S hzS hS_eq' f fib hfib hdom' D (by simp [D]) (by simp [D]) (by simp [D]))
    · obtain ⟨c, hci, hbc, hcreach⟩ := hbc
      let D : Finset V := insert sb (insert b (insert c (insert sa ({z} : Finset V))))
      have hD_card : D.card ≤ 7 := by
        dsimp only [D]
        have c1 := card_insert_le sb (insert b (insert c (insert sa ({z} : Finset V))))
        have c2 := card_insert_le b (insert c (insert sa ({z} : Finset V)))
        have c3 := card_insert_le c (insert sa ({z} : Finset V))
        have c4 := card_insert_le sa ({z} : Finset V)
        rw [card_singleton] at c4; omega
      have hD_conn : IsConnectedSet G D := by
        dsimp only [D]
        have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
        have h1 := isConnectedSet_insert_of_adj G h0 (by simp) hz_sa.symm
        have h2 : IsConnectedSet G (insert c (insert sa ({z} : Finset V))) := by
          rcases hcreach with hcsa | hcz
          · exact isConnectedSet_insert_of_adj G h1 (by simp) hcsa
          · exact isConnectedSet_insert_of_adj G h1 (by simp) hcz
        have h3 := isConnectedSet_insert_of_adj G h2 (by simp) hbc
        exact isConnectedSet_insert_of_adj G h3 (by simp) hbsb.symm
      exact hcds D hD_card hD_conn (delZ_s4_k2_n15_three_dom G z sa sb S hzS hS_eq' f fib hfib hdom' D (by simp [D]) (by simp [D]) (by simp [D]))
  -- z-near dispatch
  by_cases hzs1 : G.Adj z s1
  · by_cases hzs2' : G.Adj z s2
    · let D : Finset V := insert s2 (insert s1 ({z} : Finset V))
      have hD_card : D.card ≤ 7 := by
        dsimp only [D]
        have c1 := card_insert_le s2 (insert s1 ({z} : Finset V))
        have c2 := card_insert_le s1 ({z} : Finset V)
        rw [card_singleton] at c2; omega
      have hD_conn : IsConnectedSet G D := by
        dsimp only [D]
        have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
        have h1 := isConnectedSet_insert_of_adj G h0 (by simp) hzs1.symm
        exact isConnectedSet_insert_of_adj G h1 (by simp) hzs2'.symm
      exact hcds D hD_card hD_conn (delZ_s4_k2_n15_three_dom G z s1 s2 S hzS hS_eq f fib hfib hdom D (by simp [D]) (by simp [D]) (by simp [D]))
    · exact z_near_cds s1 s2 hS_eq hns12 hzs1 hzs2'
  · have hz_not_s1 : ¬ G.Adj z s1 := hzs1
    by_cases hzs2' : G.Adj z s2
    · exact z_near_cds s2 s1 (by rw [hS_eq]; ext x; simp [or_comm]) (fun h => hns12 h.symm) hzs2' hz_not_s1
    · -- z far
      have hz_not_s2 : ¬ G.Adj z s2 := hzs2'
      obtain ⟨w, hzw⟩ := hz_has_nbr
      have hwz : w ≠ z := hzw.ne.symm
      have hwS : w ∉ S := by
        intro h; rw [hS_eq] at h
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact hz_not_s1 (h1 ▸ hzw)
        · have h2' : w = s2 := Finset.mem_singleton.mp h2
          exact hz_not_s2 (h2' ▸ hzw)
      have hwn : w ≠ z ∧ w ∉ S := ⟨hwz, hwS⟩
      let iw : Fin 3 := f ⟨w, hwn⟩
      have hwi : w ∈ fib iw := by dsimp only [fib, delZ_s4_cutFiber]; refine mem_filter.mpr ⟨mem_univ w, ⟨hwn, rfl⟩⟩
      have w_cds : ∀ (sa sb : V) (hS_eq' : S = ({sa, sb} : Finset V))
          (hns : ¬ G.Adj sa sb) (hw_sa : G.Adj w sa) (hz_not_sb : ¬ G.Adj z sb), False := by
        intro sa sb hS_eq' hns hw_sa hz_not_sb
        have hdom' : ∀ i : Fin 3, ∀ v ∈ fib i, G.Adj v sa ∨ G.Adj v sb ∨ G.Adj v z := fun i v hv =>
          delZ_s4_dom3_le4 G z hrest sa sb S hS_eq' (fib i) (le_of_eq (hfiber4 i)) (hzF i) (hclosed i) v hv
        obtain ⟨b, hbi, hbsb, hbreach⟩ := conn_sb sa sb hS_eq' hns hz_not_sb
        rcases hbreach with hbsa | hbz | hbc
        · let D : Finset V := insert sb (insert b (insert sa (insert w ({z} : Finset V))))
          have hD_card : D.card ≤ 7 := by
            dsimp only [D]
            have c1 := card_insert_le sb (insert b (insert sa (insert w ({z} : Finset V))))
            have c2 := card_insert_le b (insert sa (insert w ({z} : Finset V)))
            have c3 := card_insert_le sa (insert w ({z} : Finset V))
            have c4 := card_insert_le w ({z} : Finset V)
            rw [card_singleton] at c4; omega
          have hD_conn : IsConnectedSet G D := by
            dsimp only [D]
            have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
            have h1 := isConnectedSet_insert_of_adj G h0 (by simp) hzw.symm
            have h2 := isConnectedSet_insert_of_adj G h1 (by simp) hw_sa.symm
            have h3 := isConnectedSet_insert_of_adj G h2 (by simp) hbsa
            exact isConnectedSet_insert_of_adj G h3 (by simp) hbsb.symm
          exact hcds D hD_card hD_conn (delZ_s4_k2_n15_three_dom G z sa sb S hzS hS_eq' f fib hfib hdom' D (by simp [D]) (by simp [D]) (by simp [D]))
        · let D : Finset V := insert sb (insert b (insert sa (insert w ({z} : Finset V))))
          have hD_card : D.card ≤ 7 := by
            dsimp only [D]
            have c1 := card_insert_le sb (insert b (insert sa (insert w ({z} : Finset V))))
            have c2 := card_insert_le b (insert sa (insert w ({z} : Finset V)))
            have c3 := card_insert_le sa (insert w ({z} : Finset V))
            have c4 := card_insert_le w ({z} : Finset V)
            rw [card_singleton] at c4; omega
          have hD_conn : IsConnectedSet G D := by
            dsimp only [D]
            have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
            have h1 := isConnectedSet_insert_of_adj G h0 (by simp) hzw.symm
            have h2 := isConnectedSet_insert_of_adj G h1 (by simp) hw_sa.symm
            have h3 := isConnectedSet_insert_of_adj G h2 (by simp) hbz
            exact isConnectedSet_insert_of_adj G h3 (by simp) hbsb.symm
          exact hcds D hD_card hD_conn (delZ_s4_k2_n15_three_dom G z sa sb S hzS hS_eq' f fib hfib hdom' D (by simp [D]) (by simp [D]) (by simp [D]))
        · obtain ⟨c, hci, hbc, hcreach⟩ := hbc
          let D : Finset V := insert sb (insert b (insert c (insert sa (insert w ({z} : Finset V)))))
          have hD_card : D.card ≤ 7 := by
            dsimp only [D]
            have c1 := card_insert_le sb (insert b (insert c (insert sa (insert w ({z} : Finset V)))))
            have c2 := card_insert_le b (insert c (insert sa (insert w ({z} : Finset V))))
            have c3 := card_insert_le c (insert sa (insert w ({z} : Finset V)))
            have c4 := card_insert_le sa (insert w ({z} : Finset V))
            have c5 := card_insert_le w ({z} : Finset V)
            rw [card_singleton] at c5; omega
          have hD_conn : IsConnectedSet G D := by
            dsimp only [D]
            have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
            have h1 := isConnectedSet_insert_of_adj G h0 (by simp) hzw.symm
            have h2 := isConnectedSet_insert_of_adj G h1 (by simp) hw_sa.symm
            have h3 : IsConnectedSet G (insert c (insert sa (insert w ({z} : Finset V)))) := by
              rcases hcreach with hcsa | hcz
              · exact isConnectedSet_insert_of_adj G h2 (by simp) hcsa
              · exact isConnectedSet_insert_of_adj G h2 (by simp) hcz
            have h4 := isConnectedSet_insert_of_adj G h3 (by simp) hbc
            exact isConnectedSet_insert_of_adj G h4 (by simp) hbsb.symm
          exact hcds D hD_card hD_conn (delZ_s4_k2_n15_three_dom G z sa sb S hzS hS_eq' f fib hfib hdom' D (by simp [D]) (by simp [D]) (by simp [D]))
      by_cases hw_good : G.Adj w s1 ∨ G.Adj w s2
      · rcases hw_good with hws1 | hws2
        · exact w_cds s1 s2 hS_eq hns12 hws1 hz_not_s2
        · exact w_cds s2 s1 (by rw [hS_eq]; ext x; simp [or_comm]) (fun h => hns12 h.symm) hws2 hz_not_s1
      · -- w z-only
        have hw_bad : ¬ G.Adj w s1 ∧ ¬ G.Adj w s2 := by simpa [not_or] using hw_good
        have hgood_iw : ∃ g ∈ fib iw, G.Adj g s1 ∨ G.Adj g s2 := by
          by_contra hno'; push_neg at hno'
          have hsub : fib iw ⊆ G.neighborFinset z := fun v hv => by
            rcases hdom iw v hv with h1 | h2 | h3
            · exact False.elim ((hno' v hv).1 h1)
            · exact False.elim ((hno' v hv).2 h2)
            · exact (G.mem_neighborFinset z v).mpr h3.symm
          have hle := card_le_card hsub
          rw [hfiber4 iw, G.card_neighborFinset_eq_degree] at hle
          omega
        obtain ⟨g, hgiw, hggood⟩ := hgood_iw
        have hw_ne_g : w ≠ g := fun h => by
          rcases hggood with h1 | h2
          · exact hw_bad.1 (h.symm ▸ h1)
          · exact hw_bad.2 (h.symm ▸ h2)
        have hwg : G.Adj w g := delZ_s4_univ4_z G z hrest s1 s2 S hS_eq (fib iw) (le_of_eq (hfiber4 iw)) (hzF iw) (hclosed iw) w g hwi hgiw hw_ne_g hw_bad.1 hw_bad.2
        have g_cds : ∀ (sa sb : V) (hS_eq' : S = ({sa, sb} : Finset V))
            (hns : ¬ G.Adj sa sb) (hg_sa : G.Adj g sa) (hz_not_sb : ¬ G.Adj z sb), False := by
          intro sa sb hS_eq' hns hg_sa hz_not_sb
          have hdom' : ∀ i : Fin 3, ∀ v ∈ fib i, G.Adj v sa ∨ G.Adj v sb ∨ G.Adj v z := fun i v hv =>
            delZ_s4_dom3_le4 G z hrest sa sb S hS_eq' (fib i) (le_of_eq (hfiber4 i)) (hzF i) (hclosed i) v hv
          obtain ⟨b, hbi, hbsb, hbreach⟩ := conn_sb sa sb hS_eq' hns hz_not_sb
          rcases hbreach with hbsa | hbz | hbc
          · let D : Finset V := insert sb (insert b (insert sa (insert g (insert w ({z} : Finset V)))))
            have hD_card : D.card ≤ 7 := by
              dsimp only [D]
              have c1 := card_insert_le sb (insert b (insert sa (insert g (insert w ({z} : Finset V)))))
              have c2 := card_insert_le b (insert sa (insert g (insert w ({z} : Finset V))))
              have c3 := card_insert_le sa (insert g (insert w ({z} : Finset V)))
              have c4 := card_insert_le g (insert w ({z} : Finset V))
              have c5 := card_insert_le w ({z} : Finset V)
              rw [card_singleton] at c5; omega
            have hD_conn : IsConnectedSet G D := by
              dsimp only [D]
              have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
              have h1 := isConnectedSet_insert_of_adj G h0 (by simp) hzw.symm
              have h2 := isConnectedSet_insert_of_adj G h1 (by simp) hwg.symm
              have h3 := isConnectedSet_insert_of_adj G h2 (by simp) hg_sa.symm
              have h4 := isConnectedSet_insert_of_adj G h3 (by simp) hbsa
              exact isConnectedSet_insert_of_adj G h4 (by simp) hbsb.symm
            exact hcds D hD_card hD_conn (delZ_s4_k2_n15_three_dom G z sa sb S hzS hS_eq' f fib hfib hdom' D (by simp [D]) (by simp [D]) (by simp [D]))
          · let D : Finset V := insert sb (insert b (insert sa (insert g (insert w ({z} : Finset V)))))
            have hD_card : D.card ≤ 7 := by
              dsimp only [D]
              have c1 := card_insert_le sb (insert b (insert sa (insert g (insert w ({z} : Finset V)))))
              have c2 := card_insert_le b (insert sa (insert g (insert w ({z} : Finset V))))
              have c3 := card_insert_le sa (insert g (insert w ({z} : Finset V)))
              have c4 := card_insert_le g (insert w ({z} : Finset V))
              have c5 := card_insert_le w ({z} : Finset V)
              rw [card_singleton] at c5; omega
            have hD_conn : IsConnectedSet G D := by
              dsimp only [D]
              have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
              have h1 := isConnectedSet_insert_of_adj G h0 (by simp) hzw.symm
              have h2 := isConnectedSet_insert_of_adj G h1 (by simp) hwg.symm
              have h3 := isConnectedSet_insert_of_adj G h2 (by simp) hg_sa.symm
              have h4 := isConnectedSet_insert_of_adj G h3 (by simp) hbz
              exact isConnectedSet_insert_of_adj G h4 (by simp) hbsb.symm
            exact hcds D hD_card hD_conn (delZ_s4_k2_n15_three_dom G z sa sb S hzS hS_eq' f fib hfib hdom' D (by simp [D]) (by simp [D]) (by simp [D]))
          · obtain ⟨c, hci, hbc, hcreach⟩ := hbc
            let D : Finset V := insert sb (insert b (insert c (insert sa (insert g (insert w ({z} : Finset V))))))
            have hD_card : D.card ≤ 7 := by
              dsimp only [D]
              have c1 := card_insert_le sb (insert b (insert c (insert sa (insert g (insert w ({z} : Finset V))))))
              have c2 := card_insert_le b (insert c (insert sa (insert g (insert w ({z} : Finset V)))))
              have c3 := card_insert_le c (insert sa (insert g (insert w ({z} : Finset V))))
              have c4 := card_insert_le sa (insert g (insert w ({z} : Finset V)))
              have c5 := card_insert_le g (insert w ({z} : Finset V))
              have c6 := card_insert_le w ({z} : Finset V)
              rw [card_singleton] at c6; omega
            have hD_conn : IsConnectedSet G D := by
              dsimp only [D]
              have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
              have h1 := isConnectedSet_insert_of_adj G h0 (by simp) hzw.symm
              have h2 := isConnectedSet_insert_of_adj G h1 (by simp) hwg.symm
              have h3 := isConnectedSet_insert_of_adj G h2 (by simp) hg_sa.symm
              have h4 : IsConnectedSet G (insert c (insert sa (insert g (insert w ({z} : Finset V))))) := by
                rcases hcreach with hcsa | hcz
                · exact isConnectedSet_insert_of_adj G h3 (by simp) hcsa
                · exact isConnectedSet_insert_of_adj G h3 (by simp) hcz
              have h5 := isConnectedSet_insert_of_adj G h4 (by simp) hbc
              exact isConnectedSet_insert_of_adj G h5 (by simp) hbsb.symm
            exact hcds D hD_card hD_conn (delZ_s4_k2_n15_three_dom G z sa sb S hzS hS_eq' f fib hfib hdom' D (by simp [D]) (by simp [D]) (by simp [D]))
        rcases hggood with hgs1 | hgs2
        · exact g_cds s1 s2 hS_eq hns12 hgs1 hz_not_s2
        · exact g_cds s2 s1 (by rw [hS_eq]; ext x; simp [or_comm]) (fun h => hns12 h.symm) hgs2 hz_not_s1

/-- Size-5 two-step bridge (private copy for n=15): `w ~ s₁`, `a ~ s₂`, no double vertex, `z ≁ F`:
then `w ~ a` or they share a common neighbor `b ∈ F`. -/
private lemma delZ_s4_k2_n15_size5_dist2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (s1 s2 : V) (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (F : Finset V) (hzF : z ∉ F) (hF5 : F.card = 5)
    (hclosed : ∀ v ∈ F, ∀ x : V, G.Adj v x → x ∈ F ∨ x ∈ S ∨ x = z)
    (hdouble : ∀ d : V, ¬ (G.Adj d s1 ∧ G.Adj d s2))
    (hzn : ∀ v ∈ F, ¬ G.Adj v z)
    (w a : V) (hw : w ∈ F) (ha : a ∈ F)
    (hws1 : G.Adj w s1) (has2 : G.Adj a s2) :
    G.Adj w a ∨ ∃ b ∈ F, G.Adj w b ∧ G.Adj a b := by
  classical
  by_cases hwa : G.Adj w a
  · exact Or.inl hwa
  · have hwa_ne : w ≠ a := fun h => hdouble w ⟨h ▸ hws1, h ▸ has2⟩
    have hw_ns2 : ¬ G.Adj w s2 := fun h => hdouble w ⟨hws1, h⟩
    have hw_nz : ¬ G.Adj w z := hzn w hw
    have ha_ns1 : ¬ G.Adj a s1 := fun h => hdouble a ⟨h, has2⟩
    have ha_nz : ¬ G.Adj a z := hzn a ha
    have hwz : w ≠ z := fun h => hzF (h ▸ hw)
    have haz : a ≠ z := fun h => hzF (h ▸ ha)
    have hw_internal : 3 ≤ (G.neighborFinset w ∩ F).card := by
      have hwdeg : 4 ≤ (G.neighborFinset w).card := by
        rw [G.card_neighborFinset_eq_degree]; exact hrest w hwz
      have hsub : G.neighborFinset w ⊆ (G.neighborFinset w ∩ F) ∪ ({s1} : Finset V) := fun x hx => by
        have hadj := (G.mem_neighborFinset w x).mp hx
        have hc := hclosed w hw x hadj
        rcases hc with hF | hS | hz
        · exact mem_union_left _ (mem_inter.mpr ⟨hx, hF⟩)
        · rw [hS_eq] at hS
          rcases Finset.mem_insert.mp hS with h1 | h2
          · exact mem_union_right _ (by rw [h1]; exact mem_singleton_self s1)
          · have h2' : x = s2 := Finset.mem_singleton.mp h2
            exact False.elim (hw_ns2 (h2' ▸ hadj))
        · exact False.elim (hw_nz (hz ▸ hadj))
      have hle := (card_le_card hsub).trans (card_union_le _ _)
      rw [Finset.card_singleton] at hle
      omega
    have ha_internal : 3 ≤ (G.neighborFinset a ∩ F).card := by
      have hadeg : 4 ≤ (G.neighborFinset a).card := by
        rw [G.card_neighborFinset_eq_degree]; exact hrest a haz
      have hsub : G.neighborFinset a ⊆ (G.neighborFinset a ∩ F) ∪ ({s2} : Finset V) := fun x hx => by
        have hadj := (G.mem_neighborFinset a x).mp hx
        have hc := hclosed a ha x hadj
        rcases hc with hF | hS | hz
        · exact mem_union_left _ (mem_inter.mpr ⟨hx, hF⟩)
        · rw [hS_eq] at hS
          rcases Finset.mem_insert.mp hS with h1 | h2
          · have h1' : x = s1 := h1
            exact False.elim (ha_ns1 (h1' ▸ hadj))
          · exact mem_union_right _ h2
        · exact False.elim (ha_nz (hz ▸ hadj))
      have hle := (card_le_card hsub).trans (card_union_le _ _)
      rw [Finset.card_singleton] at hle
      omega
    have hw_sub2 : G.neighborFinset w ∩ F ⊆ (F.erase w).erase a := fun x hx => by
      have hxadj := (G.mem_neighborFinset w x).mp (mem_inter.mp hx).1
      have hxF := (mem_inter.mp hx).2
      have hxw : x ≠ w := hxadj.ne.symm
      have hxa : x ≠ a := fun h => hwa (h ▸ hxadj)
      exact Finset.mem_erase.mpr ⟨hxa, Finset.mem_erase.mpr ⟨hxw, hxF⟩⟩
    have ha_sub2 : G.neighborFinset a ∩ F ⊆ (F.erase a).erase w := fun x hx => by
      have hxadj := (G.mem_neighborFinset a x).mp (mem_inter.mp hx).1
      have hxF := (mem_inter.mp hx).2
      have hxa : x ≠ a := hxadj.ne.symm
      have haw : ¬ G.Adj a w := fun h' => hwa h'.symm
      have hxw : x ≠ w := fun h => haw (h ▸ hxadj)
      exact Finset.mem_erase.mpr ⟨hxw, Finset.mem_erase.mpr ⟨hxa, hxF⟩⟩
    have hcard3 : ((F.erase w).erase a).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwa_ne.symm, ha⟩)]
      rw [Finset.card_erase_of_mem hw, hF5]
    have hw_eq : G.neighborFinset w ∩ F = (F.erase w).erase a := by
      apply Finset.eq_of_subset_of_card_le hw_sub2
      have hle := card_le_card hw_sub2
      rw [hcard3] at hle
      omega
    have ha_eq : G.neighborFinset a ∩ F = (F.erase a).erase w := by
      apply Finset.eq_of_subset_of_card_le ha_sub2
      have hcard3' : ((F.erase a).erase w).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwa_ne, hw⟩)]
        rw [Finset.card_erase_of_mem ha, hF5]
      have hle := card_le_card ha_sub2
      rw [hcard3'] at hle
      omega
    have hnonempty : ((F.erase w).erase a).Nonempty := Finset.card_pos.mp (by rw [hcard3]; omega)
    obtain ⟨b, hb⟩ := hnonempty
    have hwb : G.Adj w b := (G.mem_neighborFinset w b).mp (mem_inter.mp (hw_eq.symm ▸ hb)).1
    have hb_in_a : b ∈ (F.erase a).erase w := by
      have hb' := Finset.mem_erase.mp hb
      have hba_ne : b ≠ a := hb'.1
      have hb'' := Finset.mem_erase.mp hb'.2
      have hbw_ne : b ≠ w := hb''.1
      have hbF : b ∈ F := hb''.2
      exact Finset.mem_erase.mpr ⟨hbw_ne, Finset.mem_erase.mpr ⟨hba_ne, hbF⟩⟩
    have hab : G.Adj a b := (G.mem_neighborFinset a b).mp (mem_inter.mp (ha_eq.symm ▸ hb_in_a)).1
    exact Or.inr ⟨b, (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2, hwb, hab⟩

/-- `(3,4,5) ¬s₁~s₂` finder: double vertex, or mixed size-3 bridge, or single-type size-3 with a
size-4/size-5 `w~s₁`/`a~s₂` bridge (adjacent or sharing a common neighbor `b`). -/
lemma delZ_s4_k2_n15_345_nots12_finder (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn15 : Fintype.card V = 15)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V))
    (hns12 : ¬ G.Adj s1 s2)
    (i3 i5 i4 : Fin 3)
    (h3 : (delZ_s4_cutFiber z S f i3).card = 3)
    (h5 : (delZ_s4_cutFiber z S f i5).card = 5)
    (h4 : (delZ_s4_cutFiber z S f i4).card = 4)
    (hi5_ne_i4 : i5 ≠ i4)
    (hdom3 : ∀ v ∈ delZ_s4_cutFiber z S f i3, G.Adj v s1 ∨ G.Adj v s2) :
    (∃ d : V, G.Adj d s1 ∧ G.Adj d s2) ∨
    (∃ v1 v2 : V, v1 ∈ delZ_s4_cutFiber z S f i3 ∧ v2 ∈ delZ_s4_cutFiber z S f i3 ∧
      G.Adj v1 s1 ∧ G.Adj v2 s2 ∧ G.Adj v1 z ∧ G.Adj v2 z) ∨
    (∃ i : Fin 3, ∃ v w a : V, (i = i5 ∨ i = i4) ∧ v ∈ delZ_s4_cutFiber z S f i3 ∧
      w ∈ delZ_s4_cutFiber z S f i ∧ a ∈ delZ_s4_cutFiber z S f i ∧ G.Adj v z ∧
      ((G.Adj v s1 ∧ G.Adj w s1 ∧ G.Adj a s2) ∨ (G.Adj v s2 ∧ G.Adj w s2 ∧ G.Adj a s1)) ∧
      (G.Adj w a ∨ ∃ b ∈ delZ_s4_cutFiber z S f i, G.Adj w b ∧ G.Adj a b)) := by
  classical
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hs1z : s1 ≠ z := fun h => hzS (h ▸ hs1S)
  have hs2z : s2 ≠ z := fun h => hzS (h ▸ hs2S)
  have hs1_ne_s2 : s1 ≠ s2 := by
    intro h
    have hcard2 : ({s1, s2} : Finset V).card = 2 := hS_eq.symm ▸ hS2
    rw [h] at hcard2
    simp at hcard2
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hfib_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (fib i) (fib j) := fun i j hij =>
    Finset.disjoint_left.mpr fun w hwi hwj => by
      obtain ⟨h1, hf1⟩ := (mem_filter.mp hwi).2
      obtain ⟨h2, hf2⟩ := (mem_filter.mp hwj).2
      exact hij (hf1.symm.trans hf2)
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hs2F : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S
  have h3' : (fib i3).card = 3 := by simpa [fib] using h3
  have h5' : (fib i5).card = 5 := by simpa [fib] using h5
  have h4' : (fib i4).card = 4 := by simpa [fib] using h4
  have hi3_ne_i5 : i3 ≠ i5 := fun h => by
    have : (fib i3).card = 5 := h.symm ▸ h5'
    rw [h3'] at this; omega
  have hi3_ne_i4 : i3 ≠ i4 := fun h => by
    have : (fib i3).card = 4 := h.symm ▸ h4'
    rw [h3'] at this; omega
  have hnonempty_i3 : (fib i3).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib i3).card)
  by_cases hdouble : ∃ d : V, G.Adj d s1 ∧ G.Adj d s2
  · exact Or.inl hdouble
  · push_neg at hdouble
    have hi3_z : ∀ v ∈ fib i3, G.Adj v z := fun v hv => by
      have h12 := hdom3 v (by simpa [fib] using hv)
      rcases h12 with h1 | h2
      · have hn2 : ¬ G.Adj v s2 := fun h2' => hdouble v h1 h2'
        exact delZ_s4_single_z3 G z hrest s1 s2 S hS_eq (fib i3) h3' (hzF i3) (hclosed i3) v hv h1 hn2
      · have hn1 : ¬ G.Adj v s1 := fun h1 => hdouble v h1 h2
        exact delZ_s4_single_z3' G z hrest s1 s2 S hS_eq (fib i3) h3' (hzF i3) (hclosed i3) v hv h2 hn1
    by_cases hmixed : (∃ v1 ∈ fib i3, G.Adj v1 s1) ∧ (∃ v2 ∈ fib i3, G.Adj v2 s2)
    · obtain ⟨⟨v1, hv1, h1⟩, ⟨v2, hv2, h2⟩⟩ := hmixed
      exact Or.inr (Or.inl ⟨v1, v2, by simpa [fib] using hv1, by simpa [fib] using hv2, h1, h2, hi3_z v1 hv1, hi3_z v2 hv2⟩)
    · have hsome : (∃ v ∈ fib i3, G.Adj v s1) ∨ (∃ v ∈ fib i3, G.Adj v s2) := by
        obtain ⟨v, hv⟩ := hnonempty_i3
        have h12 := hdom3 v (by simpa [fib] using hv)
        rcases h12 with h1 | h2
        · exact Or.inl ⟨v, hv, h1⟩
        · exact Or.inr ⟨v, hv, h2⟩
      have hsingle_dir : ∀ (s1 s2 : V) (hS_eq' : S = ({s1, s2} : Finset V)) (hns12' : ¬ G.Adj s1 s2)
          (hdouble' : ∀ d : V, G.Adj d s1 → ¬ G.Adj d s2)
          (hsome_s1 : ∃ v ∈ fib i3, G.Adj v s1) (hno_s2 : ∀ v ∈ fib i3, ¬ G.Adj v s2),
          ∃ i : Fin 3, ∃ v w a : V, (i = i5 ∨ i = i4) ∧ v ∈ fib i3 ∧ w ∈ fib i ∧ a ∈ fib i ∧
            G.Adj v s1 ∧ G.Adj v z ∧ G.Adj w s1 ∧ G.Adj a s2 ∧
            (G.Adj w a ∨ ∃ b ∈ fib i, G.Adj w b ∧ G.Adj a b) := by
        intro s1 s2 hS_eq' hns12' hdouble' hsome_s1 hno_s2
        have hs1S' : s1 ∈ S := by rw [hS_eq']; exact mem_insert_self _ _
        have hs2S' : s2 ∈ S := by rw [hS_eq']; exact mem_insert_of_mem (mem_singleton_self _)
        have hs1z' : s1 ≠ z := fun h => hzS (h ▸ hs1S')
        have hs2z' : s2 ≠ z := fun h => hzS (h ▸ hs2S')
        have hs1F' : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S'
        have hs2F' : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S'
        obtain ⟨v, hv, hv_s1⟩ := hsome_s1
        have hvz := hi3_z v hv
        have hz_not_s1 : ¬ G.Adj z s1 := by
          intro hzs1
          have hsub : fib i3 ∪ ({s1} : Finset V) ⊆ G.neighborFinset z := fun x hx => by
            rw [Finset.mem_union] at hx
            rcases hx with hx3 | hxs
            · exact (G.mem_neighborFinset z x).mpr (hi3_z x hx3).symm
            · rw [Finset.mem_singleton] at hxs
              exact (G.mem_neighborFinset z x).mpr (hxs.symm ▸ hzs1)
          have hcard : (fib i3 ∪ ({s1} : Finset V)).card = 4 := by
            rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx hs => by
              rw [Finset.mem_singleton] at hs
              exact hs1F' i3 (hs ▸ hx)), h3', Finset.card_singleton]
          have hle := card_le_card hsub
          rw [hcard, G.card_neighborFinset_eq_degree] at hle
          omega
        have hz_not_s2 : ¬ G.Adj z s2 := by
          intro hzs2
          have hsub : fib i3 ∪ ({s2} : Finset V) ⊆ G.neighborFinset z := fun x hx => by
            rw [Finset.mem_union] at hx
            rcases hx with hx3 | hxs
            · exact (G.mem_neighborFinset z x).mpr (hi3_z x hx3).symm
            · rw [Finset.mem_singleton] at hxs
              exact (G.mem_neighborFinset z x).mpr (hxs.symm ▸ hzs2)
          have hcard : (fib i3 ∪ ({s2} : Finset V)).card = 4 := by
            rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx hs => by
              rw [Finset.mem_singleton] at hs
              exact hs2F' i3 (hs ▸ hx)), h3', Finset.card_singleton]
          have hle := card_le_card hsub
          rw [hcard, G.card_neighborFinset_eq_degree] at hle
          omega
        have hz_n45 : ∀ x ∈ fib i5 ∪ fib i4, ¬ G.Adj z x := fun x hx5 hzx => by
          have hx_not_i3 : x ∉ fib i3 := by
            rw [Finset.mem_union] at hx5
            rcases hx5 with hx5a | hx4
            · exact Finset.disjoint_left.mp (hfib_disj i5 i3 hi3_ne_i5.symm) hx5a
            · exact Finset.disjoint_left.mp (hfib_disj i4 i3 hi3_ne_i4.symm) hx4
          have hsub : fib i3 ∪ ({x} : Finset V) ⊆ G.neighborFinset z := fun y hy => by
            rw [Finset.mem_union] at hy
            rcases hy with hy3 | hyx
            · exact (G.mem_neighborFinset z y).mpr (hi3_z y hy3).symm
            · rw [Finset.mem_singleton] at hyx
              exact (G.mem_neighborFinset z y).mpr (hyx.symm ▸ hzx)
          have hcard : (fib i3 ∪ ({x} : Finset V)).card = 4 := by
            rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun y hy hys => by
              rw [Finset.mem_singleton] at hys
              exact hx_not_i3 (hys ▸ hy)), h3', Finset.card_singleton]
          have hle := card_le_card hsub
          rw [hcard, G.card_neighborFinset_eq_degree] at hle
          omega
        have hs1_sub : G.neighborFinset s1 ⊆ fib i3 ∪ (fib i5 ∪ fib i4) := fun x hx => by
          have hadj := (G.mem_neighborFinset s1 x).mp hx
          by_cases hxz : x = z
          · exact False.elim (hz_not_s1 (hxz ▸ hadj).symm)
          · by_cases hxS : x ∈ S
            · rw [hS_eq'] at hxS
              rcases Finset.mem_insert.mp hxS with hx1 | hx2
              · exact False.elim (G.irrefl (hx1 ▸ hadj))
              · have hx2' : x = s2 := Finset.mem_singleton.mp hx2
                exact False.elim (hns12' (hx2' ▸ hadj))
            · let t : Fin 3 := f ⟨x, ⟨hxz, hxS⟩⟩
              have hxt : x ∈ fib t := by
                dsimp only [fib, delZ_s4_cutFiber]; refine mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, rfl⟩
              by_cases ht3 : t = i3
              · exact mem_union_left _ (ht3 ▸ hxt)
              · by_cases ht5 : t = i5
                · exact mem_union_right _ (mem_union_left _ (ht5 ▸ hxt))
                · have ht4 : t = i4 := by
                    by_contra ht4'
                    have hdist : t.val ≠ i3.val ∧ t.val ≠ i5.val ∧ t.val ≠ i4.val := by
                      constructor
                      · intro h; exact ht3 (Fin.eq_of_val_eq h)
                      constructor
                      · intro h; exact ht5 (Fin.eq_of_val_eq h)
                      · intro h; exact ht4' (Fin.eq_of_val_eq h)
                    omega
                  exact mem_union_right _ (mem_union_right _ (ht4 ▸ hxt))
        have hw_exists : ∃ w ∈ fib i5 ∪ fib i4, G.Adj s1 w := by
          by_contra hno'; push_neg at hno'
          have hs1_sub3 : G.neighborFinset s1 ⊆ fib i3 := fun x hx => by
            have hx' := hs1_sub hx
            rw [Finset.mem_union] at hx'
            rcases hx' with hx3 | hx5
            · exact hx3
            · exact False.elim (hno' x hx5 ((G.mem_neighborFinset s1 x).mp hx))
          have hle := card_le_card hs1_sub3
          rw [h3'] at hle
          have hs1deg : 4 ≤ (G.neighborFinset s1).card := by
            rw [G.card_neighborFinset_eq_degree]; exact hrest s1 hs1z'
          omega
        obtain ⟨w, hw5, hws1⟩ := hw_exists
        have hs2_sub : G.neighborFinset s2 ⊆ fib i5 ∪ fib i4 := fun x hx => by
          have hadj := (G.mem_neighborFinset s2 x).mp hx
          by_cases hxz : x = z
          · exact False.elim (hz_not_s2 (hxz ▸ hadj).symm)
          · by_cases hxS : x ∈ S
            · rw [hS_eq'] at hxS
              rcases Finset.mem_insert.mp hxS with hx1 | hx2
              · have hx1' : x = s1 := hx1
                exact False.elim (hns12' (hx1' ▸ hadj).symm)
              · have hx2' : x = s2 := Finset.mem_singleton.mp hx2
                exact False.elim (G.irrefl (hx2' ▸ hadj))
            · let t : Fin 3 := f ⟨x, ⟨hxz, hxS⟩⟩
              have hxt : x ∈ fib t := by
                dsimp only [fib, delZ_s4_cutFiber]; refine mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, rfl⟩
              by_cases ht3 : t = i3
              · exact False.elim (hno_s2 x (ht3 ▸ hxt) hadj.symm)
              · by_cases ht5 : t = i5
                · exact mem_union_left _ (ht5 ▸ hxt)
                · have ht4 : t = i4 := by
                    by_contra ht4'
                    have hdist : t.val ≠ i3.val ∧ t.val ≠ i5.val ∧ t.val ≠ i4.val := by
                      constructor
                      · intro h; exact ht3 (Fin.eq_of_val_eq h)
                      constructor
                      · intro h; exact ht5 (Fin.eq_of_val_eq h)
                      · intro h; exact ht4' (Fin.eq_of_val_eq h)
                    omega
                  exact mem_union_right _ (ht4 ▸ hxt)
        have has2_exists : ∃ a ∈ fib i5 ∪ fib i4, G.Adj a s2 := by
          have hs2deg : 4 ≤ (G.neighborFinset s2).card := by
            rw [G.card_neighborFinset_eq_degree]; exact hrest s2 hs2z'
          have hnonemptyN := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset s2).card)
          obtain ⟨a, ha⟩ := hnonemptyN
          exact ⟨a, hs2_sub ha, ((G.mem_neighborFinset s2 a).mp ha).symm⟩
        obtain ⟨a, ha5, has2⟩ := has2_exists
        have hz_neighbors : ∀ y : V, G.Adj z y → y ∈ fib i3 := fun y hzy => by
          by_cases hyz : y = z
          · exact False.elim (G.irrefl (hyz ▸ hzy))
          · by_cases hyS : y ∈ S
            · rw [hS_eq'] at hyS
              rcases Finset.mem_insert.mp hyS with hy1 | hy2
              · exact False.elim (hz_not_s1 (hy1 ▸ hzy))
              · have hy2' : y = s2 := Finset.mem_singleton.mp hy2
                exact False.elim (hz_not_s2 (hy2' ▸ hzy))
            · let t : Fin 3 := f ⟨y, ⟨hyz, hyS⟩⟩
              have hyt : y ∈ fib t := by
                dsimp only [fib, delZ_s4_cutFiber]; refine mem_filter.mpr ⟨mem_univ y, ⟨hyz, hyS⟩, rfl⟩
              by_cases ht3 : t = i3
              · exact ht3 ▸ hyt
              · by_cases ht5 : t = i5
                · exact False.elim (hz_n45 y (mem_union_left _ (ht5 ▸ hyt)) hzy)
                · have ht4 : t = i4 := by
                    by_contra ht4'
                    have hdist : t.val ≠ i3.val ∧ t.val ≠ i5.val ∧ t.val ≠ i4.val := by
                      constructor
                      · intro h; exact ht3 (Fin.eq_of_val_eq h)
                      constructor
                      · intro h; exact ht5 (Fin.eq_of_val_eq h)
                      · intro h; exact ht4' (Fin.eq_of_val_eq h)
                    omega
                  exact False.elim (hz_n45 y (mem_union_right _ (ht4 ▸ hyt)) hzy)
        have hboth_fiber : ∃ i : Fin 3, (i = i5 ∨ i = i4) ∧ (∃ w ∈ fib i, G.Adj w s1) ∧ (∃ a ∈ fib i, G.Adj a s2) := by
          by_contra hnb
          push_neg at hnb
          have hs1_ne_s2' : s1 ≠ s2 := by
            intro h
            have hcard2 : ({s1, s2} : Finset V).card = 2 := hS_eq'.symm ▸ hS2
            rw [h] at hcard2
            simp at hcard2
          rw [Finset.mem_union] at hw5
          rw [Finset.mem_union] at ha5
          rcases hw5 with hw5a | hw4a
          · have hno_s2_i5 : ∀ x ∈ fib i5, ¬ G.Adj x s2 := fun x hx hxs2 =>
              (hnb i5 (Or.inl rfl)) ⟨w, hw5a, hws1.symm⟩ x hx hxs2
            rcases ha5 with ha5a | ha4a
            · exact False.elim ((hnb i5 (Or.inl rfl)) ⟨w, hw5a, hws1.symm⟩ a ha5a has2)
            · have hno_s1_i4 : ∀ x ∈ fib i4, ¬ G.Adj x s1 := fun x hx hxs1 =>
                (hnb i4 (Or.inr rfl)) ⟨x, hx, hxs1⟩ a ha4a has2
              have hclosed_A : ∀ x ∈ insert s1 (insert z (fib i3 ∪ fib i5)), ∀ y, G.Adj x y → y ∈ insert s1 (insert z (fib i3 ∪ fib i5)) := by
                intro x hxA y hxy
                simp only [Finset.mem_insert, Finset.mem_union] at hxA ⊢
                rcases hxA with hxs1 | hxz | hx3 | hx5a
                · have hy_in : y ∈ fib i3 ∨ y ∈ fib i5 ∨ y ∈ fib i4 := by
                    have h := hs1_sub ((G.mem_neighborFinset s1 y).mpr (hxs1 ▸ hxy))
                    simpa only [Finset.mem_union] using h
                  rcases hy_in with hy3 | hy5a' | hy4
                  · exact Or.inr (Or.inr (Or.inl hy3))
                  · exact Or.inr (Or.inr (Or.inr hy5a'))
                  · exact False.elim (hno_s1_i4 y hy4 (hxs1 ▸ hxy).symm)
                · exact Or.inr (Or.inr (Or.inl (hz_neighbors y (hxz ▸ hxy))))
                · have hc := hclosed i3 x hx3 y hxy
                  rcases hc with hF | hS | hz'
                  · exact Or.inr (Or.inr (Or.inl hF))
                  · rw [hS_eq'] at hS
                    rcases Finset.mem_insert.mp hS with h1 | h2
                    · exact Or.inl h1
                    · have h2' : y = s2 := Finset.mem_singleton.mp h2
                      exact False.elim (hno_s2 x hx3 (h2' ▸ hxy))
                  · exact Or.inr (Or.inl hz')
                · have hc := hclosed i5 x hx5a y hxy
                  rcases hc with hF | hS | hz'
                  · exact Or.inr (Or.inr (Or.inr hF))
                  · rw [hS_eq'] at hS
                    rcases Finset.mem_insert.mp hS with h1 | h2
                    · exact Or.inl h1
                    · have h2' : y = s2 := Finset.mem_singleton.mp h2
                      exact False.elim (hno_s2_i5 x hx5a (h2' ▸ hxy))
                  · exact Or.inr (Or.inl hz')
              have hs2_not_A : s2 ∉ insert s1 (insert z (fib i3 ∪ fib i5)) := by
                intro h
                simp only [Finset.mem_insert, Finset.mem_union] at h
                rcases h with hs2s1 | hs2z | hs23 | hs25a
                · exact hs1_ne_s2' hs2s1.symm
                · exact hs2z' hs2z
                · exact hs2F' i3 hs23
                · exact hs2F' i5 hs25a
              have hx := delZ_s4_exists_edge_leaving G hConn (insert s1 (insert z (fib i3 ∪ fib i5))) (by simp : s1 ∈ insert s1 (insert z (fib i3 ∪ fib i5))) hs2_not_A
              obtain ⟨p, hp, q, hq, hpq⟩ := hx
              exact hq (hclosed_A p hp q hpq)
          · have hno_s2_i4 : ∀ x ∈ fib i4, ¬ G.Adj x s2 := fun x hx hxs2 =>
              (hnb i4 (Or.inr rfl)) ⟨w, hw4a, hws1.symm⟩ x hx hxs2
            rcases ha5 with ha5a | ha4a
            · have hno_s1_i5 : ∀ x ∈ fib i5, ¬ G.Adj x s1 := fun x hx hxs1 =>
                (hnb i5 (Or.inl rfl)) ⟨x, hx, hxs1⟩ a ha5a has2
              have hclosed_B : ∀ x ∈ insert s2 (fib i5), ∀ y, G.Adj x y → y ∈ insert s2 (fib i5) := by
                intro x hxB y hxy
                simp only [Finset.mem_insert] at hxB ⊢
                rcases hxB with hxs2 | hx5a
                · have hy_in : y ∈ fib i5 ∨ y ∈ fib i4 := by
                    have h := hs2_sub ((G.mem_neighborFinset s2 y).mpr (hxs2 ▸ hxy))
                    simpa only [Finset.mem_union] using h
                  rcases hy_in with hy5a' | hy4
                  · exact Or.inr hy5a'
                  · exact False.elim (hno_s2_i4 y hy4 (hxs2 ▸ hxy).symm)
                · have hc := hclosed i5 x hx5a y hxy
                  rcases hc with hF | hS | hz'
                  · exact Or.inr hF
                  · rw [hS_eq'] at hS
                    rcases Finset.mem_insert.mp hS with h1 | h2
                    · have h1' : y = s1 := h1
                      exact False.elim (hno_s1_i5 x hx5a (h1' ▸ hxy))
                    · exact Or.inl (Finset.mem_singleton.mp h2)
                  · exact False.elim (hz_n45 x (mem_union_left _ hx5a) (hz' ▸ hxy).symm)
              have hs1_not_B : s1 ∉ insert s2 (fib i5) := by
                intro h
                simp only [Finset.mem_insert] at h
                rcases h with hs1s2 | hs15a
                · exact hs1_ne_s2' hs1s2
                · exact hs1F' i5 hs15a
              have hx := delZ_s4_exists_edge_leaving G hConn (insert s2 (fib i5)) (by simp : s2 ∈ insert s2 (fib i5)) hs1_not_B
              obtain ⟨p, hp, q, hq, hpq⟩ := hx
              exact hq (hclosed_B p hp q hpq)
            · exact False.elim ((hnb i4 (Or.inr rfl)) ⟨w, hw4a, hws1.symm⟩ a ha4a has2)
        obtain ⟨i, hieq, hw_mem, ha_mem⟩ := hboth_fiber
        obtain ⟨w', hw'i, hw's1⟩ := hw_mem
        obtain ⟨a', ha'i, ha's2⟩ := ha_mem
        have hclosed_i : ∀ v ∈ fib i, ∀ x : V, G.Adj v x → x ∈ fib i ∨ x ∈ S ∨ x = z := by
          rcases hieq with hi5a | hi4a
          · intro v hv x hxy
            have hc := hclosed i5 v (hi5a.symm ▸ hv) x hxy
            rcases hc with hF | hS | hz'
            · exact Or.inl (hi5a.symm ▸ hF)
            · exact Or.inr (Or.inl hS)
            · exact Or.inr (Or.inr hz')
          · intro v hv x hxy
            have hc := hclosed i4 v (hi4a.symm ▸ hv) x hxy
            rcases hc with hF | hS | hz'
            · exact Or.inl (hi4a.symm ▸ hF)
            · exact Or.inr (Or.inl hS)
            · exact Or.inr (Or.inr hz')
        have hzn_i : ∀ x ∈ fib i, ¬ G.Adj x z := by
          rcases hieq with hi5a | hi4a
          · exact fun x hx h => hz_n45 x (mem_union_left _ (hi5a ▸ hx)) h.symm
          · exact fun x hx h => hz_n45 x (mem_union_right _ (hi4a ▸ hx)) h.symm
        have hbridge : G.Adj w' a' ∨ ∃ b ∈ fib i, G.Adj w' b ∧ G.Adj a' b := by
          rcases hieq with hi5a | hi4a
          · have hi5_card : (fib i).card = 5 := by rw [hi5a]; exact h5'
            exact delZ_s4_k2_n15_size5_dist2 G z hrest s1 s2 S hS_eq' (fib i) (hzF i) hi5_card hclosed_i (fun d h => hdouble' d h.1 h.2) hzn_i w' a' hw'i ha'i hw's1 ha's2
          · have hi4_card : (fib i).card = 4 := by rw [hi4a]; exact h4'
            have hw'_ns2 : ¬ G.Adj w' s2 := fun h => hdouble' w' hw's1 h
            have hw'_nz : ¬ G.Adj w' z := hzn_i w' hw'i
            have hw'_ne_a' : w' ≠ a' := fun h => hdouble' w' hw's1 (h.symm ▸ ha's2)
            exact Or.inl (delZ_s4_single_univ4 G z hrest s1 s2 S hS_eq' (fib i) (le_of_eq hi4_card) (hzF i) (hs1F' i) hclosed_i w' a' hw'i ha'i hw'_ne_a' hw's1 hw'_ns2 hw'_nz)
        exact ⟨i, v, w', a', hieq, hv, hw'i, ha'i, hv_s1, hvz, hw's1, ha's2, hbridge⟩
      rcases hsome with hs1' | hs2'
      · have hno_s2 : ∀ v ∈ fib i3, ¬ G.Adj v s2 := fun v hv hvs2 =>
          hmixed ⟨hs1', ⟨v, hv, hvs2⟩⟩
        have hbridge := hsingle_dir s1 s2 hS_eq hns12 hdouble hs1' hno_s2
        obtain ⟨i, v, w, a, hieq, hv, hw, ha, hvs1, hvz, hws1, has2, hconn⟩ := hbridge
        exact Or.inr (Or.inr ⟨i, v, w, a, hieq, by simpa [fib] using hv, by simpa [fib] using hw, by simpa [fib] using ha, hvz, Or.inl ⟨hvs1, hws1, has2⟩, hconn⟩)
      · have hno_s1 : ∀ v ∈ fib i3, ¬ G.Adj v s1 := fun v hv hvs1 =>
          hmixed ⟨⟨v, hv, hvs1⟩, hs2'⟩
        have hbridge := hsingle_dir s2 s1 (by rw [hS_eq]; ext x; simp [or_comm]) (fun h => hns12 h.symm) (fun d h1 h2 => hdouble d h2 h1) hs2' hno_s1
        obtain ⟨i, v, w, a, hieq, hv, hw, ha, hvs2, hvz, hws2, has1, hconn⟩ := hbridge
        exact Or.inr (Or.inr ⟨i, v, w, a, hieq, by simpa [fib] using hv, by simpa [fib] using hw, by simpa [fib] using ha, hvz, Or.inr ⟨hvs2, hws2, has1⟩, hconn⟩)

end WOWII190
