import WOWII190.DelZ_S4_11to16_NonTough
import WOWII190.R38_S4_FiberDelta
import WOWII190.R38_S4_K2n16_high

/- Scratch module: `k = 2`, `n = 16`, half `(2,2,9),(2,3,8),(2,4,7),(2,5,6)`. -/

noncomputable section
namespace WOWII190
open SimpleGraph Finset Classical
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `k = 2`, `n = 16`, multiset `(2,2,9)`. The two size-2 fibers are both contained in `N(z)`
and are disjoint, so `z` has `≥ 4` neighbors, contradicting `deg z < 4`. -/
theorem delZ_s4_k2_n16_229_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn16 : Fintype.card V = 16)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (htwo2 : ∃ i j : Fin 3, i ≠ j ∧ (delZ_s4_cutFiber z S f i).card = 2 ∧ (delZ_s4_cutFiber z S f j).card = 2) : False := by
  classical
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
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
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_erase_of_mem hwi] at hle
    omega
  obtain ⟨i, j, hij, hi2, hj2⟩ := htwo2
  have hi2' : (fib i).card = 2 := by simpa [fib] using hi2
  have hj2' : (fib j).card = 2 := by simpa [fib] using hj2
  have hsub : fib i ∪ fib j ⊆ G.neighborFinset z := fun w hw => by
    rw [Finset.mem_union] at hw
    rcases hw with hwi | hwj
    · exact hfib_eq2_z i hi2' hwi
    · exact hfib_eq2_z j hj2' hwj
  have hcard4 : (fib i ∪ fib j).card = 4 := by
    rw [Finset.card_union_of_disjoint (hfib_disj i j hij), hi2', hj2']
  have hle := card_le_card hsub
  rw [hcard4, G.card_neighborFinset_eq_degree] at hle
  omega

/-- `k = 2`, `n = 16`, multiset `(2,5,6)`. The size-2 fiber `{a, b}` is full; the size-5 fiber
is dominated by `{s₁, s₂, z, g₅}` (`delZ_s4_bad_univ5`) for a good vertex `g₅`; the size-6 fiber
is either all-good (dominated by `{s₁, s₂, z}`) or has a bad `w` adjacent to a good `g₆`, so
`{g₆, w}` dominates it. Hence `{a, z, s₁, s₂, g₅, g₆, w}` is a CDS of size `≤ 7 ≤ 16 − 8`. -/
theorem delZ_s4_k2_n16_256_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn16 : Fintype.card V = 16)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hsmall : ∃ i : Fin 3, (delZ_s4_cutFiber z S f i).card = 2)
    (hbig : ∃ i : Fin 3, (delZ_s4_cutFiber z S f i).card = 6) : False := by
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
  have hsum : ∑ i : Fin 3, (fib i).card = 13 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h13 : Fintype.card V - 1 - S.card = 13 := by omega
    simpa [fib] using h.trans h13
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
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_erase_of_mem hwi] at hle
    omega
  have hcds : ∀ (D : Finset V), D.card ≤ 8 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hs2F : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S
  obtain ⟨i0, hsmall_mem⟩ := hsmall
  let small : Finset (Fin 3) := Finset.univ.filter fun i => (fib i).card = 2
  have hsmall_ne : small.Nonempty := ⟨i0, mem_filter.mpr ⟨mem_univ i0, hsmall_mem⟩⟩
  have hsmall_card1 : small.card = 1 := by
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
    have hpos := Finset.card_pos.mpr hsmall_ne
    omega
  obtain ⟨i0', hsmall_eq⟩ := Finset.card_eq_one.mp hsmall_card1
  have hi0_mem : i0' ∈ small := by rw [hsmall_eq]; exact mem_singleton_self i0'
  have hfib_i0_2 : (fib i0').card = 2 := (mem_filter.mp hi0_mem).2
  obtain ⟨a, b, hab, hfib_i0_eq⟩ := Finset.card_eq_two.mp hfib_i0_2
  have ha_mem : a ∈ fib i0' := by rw [hfib_i0_eq]; exact mem_insert_self _ _
  have hb_mem : b ∈ fib i0' := by rw [hfib_i0_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have ha_z : G.Adj a z := ((G.mem_neighborFinset z a).mp (hfib_eq2_z i0' hfib_i0_2 ha_mem)).symm
  have hb_z : G.Adj b z := ((G.mem_neighborFinset z b).mp (hfib_eq2_z i0' hfib_i0_2 hb_mem)).symm
  have ha_nz : a ≠ z := by
    obtain ⟨⟨hz', _⟩, _⟩ := (mem_filter.mp ha_mem).2; exact hz'
  have ha_closed : ∀ w, G.Adj a w → w = b ∨ w = s1 ∨ w = s2 ∨ w = z := fun w hadj => by
    have hc := delZ_s4_cutFiber_closed G z S f hno i0' a ha_mem w hadj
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
  obtain ⟨i6, hi6_6⟩ := hbig
  have hi6_6' : (fib i6).card = 6 := by simpa [fib] using hi6_6
  have hi6_ne_i0 : i6 ≠ i0' := by
    intro h
    have : (fib i0').card = 6 := h ▸ hi6_6'
    rw [hfib_i0_2] at this; omega
  have hi6_mem : i6 ∈ Finset.univ.erase i0' := Finset.mem_erase.mpr ⟨hi6_ne_i0, mem_univ i6⟩
  have herase_i3_card : ((Finset.univ.erase i0').erase i6).card = 1 := by
    rw [Finset.card_erase_of_mem hi6_mem, Finset.card_erase_of_mem (mem_univ i0'), card_univ, Fintype.card_fin]
  obtain ⟨i3, hi3_eq⟩ := Finset.card_eq_one.mp herase_i3_card
  have hi3_mem : i3 ∈ (Finset.univ.erase i0').erase i6 := by rw [hi3_eq]; exact mem_singleton_self i3
  have hi3_ne_i6 : i3 ≠ i6 := (Finset.mem_erase.mp hi3_mem).1
  have hi3_ne_i0 : i3 ≠ i0' := (Finset.mem_erase.mp (Finset.mem_erase.mp hi3_mem).2).1
  have hsum_all : (fib i0').card + (fib i6).card + (fib i3).card = 13 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i0')
    rw [hsum] at h1
    have h2 := Finset.add_sum_erase (Finset.univ.erase i0') (fun t => (fib t).card) hi6_mem
    rw [hi3_eq] at h2
    have h3 : ∑ t ∈ ({i3} : Finset (Fin 3)), (fib t).card = (fib i3).card := by simp
    rw [h3] at h2
    omega
  have hi3_5 : (fib i3).card = 5 := by
    have hge := hfib_ge2 i3
    rw [hfib_i0_2, hi6_6'] at hsum_all
    omega
  have hi3_le5 : (fib i3).card ≤ 5 := by omega
  -- good vertex g5 of the size-5 fiber
  have hi3_nonempty : (fib i3).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib i3).card)
  obtain ⟨x, hx⟩ := hi3_nonempty
  obtain ⟨g5, hg5, b', hb', hgb'⟩ := delZ_s4_exists_edge_leaving G hConn (fib i3) hx (hzF i3)
  have hgood_g5 : G.Adj g5 s1 ∨ G.Adj g5 s2 ∨ G.Adj g5 z := by
    have hc := hclosed i3 g5 hg5 b' hgb'
    rcases hc with hF | hS | hz
    · exact False.elim (hb' hF)
    · rw [hS_eq] at hS
      rcases Finset.mem_insert.mp hS with h1 | h2
      · exact Or.inl (h1 ▸ hgb')
      · have h2' : b' = s2 := Finset.mem_singleton.mp h2
        exact Or.inr (Or.inl (h2' ▸ hgb'))
    · exact Or.inr (Or.inr (hz ▸ hgb'))
  -- bad vertices of the size-6 fiber
  let B : Finset V := (fib i6).filter (fun x => ¬ G.Adj x s1 ∧ ¬ G.Adj x s2 ∧ ¬ G.Adj x z)
  by_cases hB_empty : B = ∅
  · -- size-6 all good; D = {a, z, s1, s2, g5}
    let D : Finset V := insert g5 (insert z (insert s2 (insert s1 ({a} : Finset V))))
    have hD_card : D.card ≤ 8 := by
      dsimp only [D]
      have c1 := card_insert_le g5 (insert z (insert s2 (insert s1 ({a} : Finset V))))
      have c2 := card_insert_le z (insert s2 (insert s1 ({a} : Finset V)))
      have c3 := card_insert_le s2 (insert s1 ({a} : Finset V))
      have c4 := card_insert_le s1 ({a} : Finset V)
      rw [card_singleton] at c4; omega
    have hD_conn : IsConnectedSet G D := by
      have h0 : IsConnectedSet G ({a} : Finset V) := isConnectedSet_singleton G a
      have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self a) ha_s1.symm
      have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self a)) ha_s2.symm
      have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self a))) ha_z.symm
      rcases hgood_g5 with hgs1 | hgs2 | hgz
      · exact isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 ({a} : Finset V)))) hgs1
      · exact isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_self s2 (insert s1 ({a} : Finset V)))) hgs2
      · exact isConnectedSet_insert_of_adj G h3 (mem_insert_self z (insert s2 (insert s1 ({a} : Finset V)))) hgz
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
              · by_cases hvg5 : v = g5
                · exact ⟨g5, by simp [D], by rw [hvg5]; exact mem_insert_self g5 (G.neighborFinset g5)⟩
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
                  by_cases ht0 : t = i0'
                  · have hvab : v ∈ ({a, b} : Finset V) := by rw [← hfib_i0_eq]; exact (ht0 ▸ hvt)
                    rw [mem_insert, mem_singleton] at hvab
                    rcases hvab with hva' | hvb'
                    · exact False.elim (hva hva')
                    · exact False.elim (hvb hvb')
                  · by_cases ht6 : t = i6
                    · have hvi6 : v ∈ fib i6 := ht6 ▸ hvt
                      have hgood : G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z := by
                        by_contra hg; push_neg at hg
                        have hvB : v ∈ B := mem_filter.mpr ⟨hvi6, hg⟩
                        rw [hB_empty] at hvB
                        simpa using hvB
                      rcases hgood with hvs1 | hvs2 | hvz'
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                      · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                    · have ht3 : t = i3 := by
                        have hter : t ∈ Finset.univ.erase i0' := Finset.mem_erase.mpr ⟨ht0, mem_univ t⟩
                        by_cases hteq6 : t = i6
                        · exact False.elim (ht6 hteq6)
                        · have hter2 : t ∈ (Finset.univ.erase i0').erase i6 := Finset.mem_erase.mpr ⟨hteq6, hter⟩
                          rw [hi3_eq] at hter2
                          exact Finset.mem_singleton.mp hter2
                      have hdom : G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v g5 := by
                        by_contra hmiss; push Not at hmiss
                        have hvg' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib i3) hi3_le5 (hzF i3) (hclosed i3) v g5 (ht3 ▸ hvt) hg5 hvg5 hmiss.2.1 hmiss.2.2.1 hmiss.1
                        exact hmiss.2.2.2 hvg'
                      rcases hdom with hvz' | hvs1 | hvs2 | hvg'
                      · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                      · exact ⟨g5, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g5).mpr hvg')⟩
    exact hcds D (by omega) hD_conn hD_dom
  · -- bad vertices exist in the size-6 fiber
    have hB_nonempty : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB_empty
    obtain ⟨v, hvB⟩ := hB_nonempty
    have ha_not_B : a ∉ B := by
      intro h
      have ha_in6 : a ∈ fib i6 := (mem_filter.mp h).1
      exact (Finset.disjoint_left.mp (hfib_disj i0' i6 hi6_ne_i0.symm)) ha_mem ha_in6
    obtain ⟨w, hwB, g, hg_notB, hwg⟩ := delZ_s4_exists_edge_leaving G hConn B (x := v) (y := a) hvB ha_not_B
    have hw_mem : w ∈ fib i6 := (mem_filter.mp hwB).1
    have hw_bad : ¬ G.Adj w s1 ∧ ¬ G.Adj w s2 ∧ ¬ G.Adj w z := (mem_filter.mp hwB).2
    have hg_in : g ∈ fib i6 := by
      have hc := hclosed i6 w hw_mem g hwg
      rcases hc with hF | hS | hz
      · exact hF
      · rw [hS_eq] at hS
        rcases Finset.mem_insert.mp hS with h1 | h2
        · exact False.elim (hw_bad.1 (h1 ▸ hwg))
        · have h2' : g = s2 := Finset.mem_singleton.mp h2
          exact False.elim (hw_bad.2.1 (h2' ▸ hwg))
      · exact False.elim (hw_bad.2.2 (hz ▸ hwg))
    have hg_good : G.Adj g s1 ∨ G.Adj g s2 ∨ G.Adj g z := by
      by_contra h; push_neg at h
      have hg_in_B : g ∈ B := mem_filter.mpr ⟨hg_in, h⟩
      exact hg_notB hg_in_B
    have hw_ne_g : w ≠ g := fun h => by
      rcases hg_good with h1 | h2 | h3
      · exact hw_bad.1 (h ▸ h1)
      · exact hw_bad.2.1 (h ▸ h2)
      · exact hw_bad.2.2 (h ▸ h3)
    let D : Finset V := insert w (insert g (insert g5 (insert z (insert s2 (insert s1 ({a} : Finset V))))))
    have hD_card : D.card ≤ 8 := by
      dsimp only [D]
      have c1 := card_insert_le w (insert g (insert g5 (insert z (insert s2 (insert s1 ({a} : Finset V))))))
      have c2 := card_insert_le g (insert g5 (insert z (insert s2 (insert s1 ({a} : Finset V)))))
      have c3 := card_insert_le g5 (insert z (insert s2 (insert s1 ({a} : Finset V))))
      have c4 := card_insert_le z (insert s2 (insert s1 ({a} : Finset V)))
      have c5 := card_insert_le s2 (insert s1 ({a} : Finset V))
      have c6 := card_insert_le s1 ({a} : Finset V)
      rw [card_singleton] at c6; omega
    have hD_conn : IsConnectedSet G D := by
      have h0 : IsConnectedSet G ({a} : Finset V) := isConnectedSet_singleton G a
      have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self a) ha_s1.symm
      have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self a)) ha_s2.symm
      have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self a))) ha_z.symm
      have h4 : IsConnectedSet G (insert g5 (insert z (insert s2 (insert s1 ({a} : Finset V))))) := by
        rcases hgood_g5 with hgs1 | hgs2 | hgz
        · exact isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 ({a} : Finset V)))) hgs1
        · exact isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_self s2 (insert s1 ({a} : Finset V)))) hgs2
        · exact isConnectedSet_insert_of_adj G h3 (mem_insert_self z (insert s2 (insert s1 ({a} : Finset V)))) hgz
      rcases hg_good with hgs1 | hgs2 | hgz
      · have h5 := isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 ({a} : Finset V))))) hgs1
        exact isConnectedSet_insert_of_adj G h5 (mem_insert_self g (insert g5 (insert z (insert s2 (insert s1 ({a} : Finset V)))))) hwg
      · have h5 := isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s2 (insert s1 ({a} : Finset V))))) hgs2
        exact isConnectedSet_insert_of_adj G h5 (mem_insert_self g (insert g5 (insert z (insert s2 (insert s1 ({a} : Finset V)))))) hwg
      · have h5 := isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_self z (insert s2 (insert s1 ({a} : Finset V))))) hgz
        exact isConnectedSet_insert_of_adj G h5 (mem_insert_self g (insert g5 (insert z (insert s2 (insert s1 ({a} : Finset V)))))) hwg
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
              · by_cases hvg5 : v = g5
                · exact ⟨g5, by simp [D], by rw [hvg5]; exact mem_insert_self g5 (G.neighborFinset g5)⟩
                · by_cases hvg : v = g
                  · exact ⟨g, by simp [D], by rw [hvg]; exact mem_insert_self g (G.neighborFinset g)⟩
                  · by_cases hvw : v = w
                    · exact ⟨w, by simp [D], by rw [hvw]; exact mem_insert_self w (G.neighborFinset w)⟩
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
                      by_cases ht0 : t = i0'
                      · have hvab : v ∈ ({a, b} : Finset V) := by rw [← hfib_i0_eq]; exact (ht0 ▸ hvt)
                        rw [mem_insert, mem_singleton] at hvab
                        rcases hvab with hva' | hvb'
                        · exact False.elim (hva hva')
                        · exact False.elim (hvb hvb')
                      · by_cases ht6 : t = i6
                        · have hvi6 : v ∈ fib i6 := ht6 ▸ hvt
                          by_cases hgood : G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z
                          · rcases hgood with hvs1 | hvs2 | hvz'
                            · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                            · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                            · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                          · push_neg at hgood
                            have hvwg : G.Adj v w ∨ G.Adj v g := by
                              by_contra h; push_neg at h
                              have hmiss_le := delZ_s4_bad_miss_le G z hrest s1 s2 S hS_eq (fib i6) (hzF i6) (hclosed i6) v hvi6 hgood.1 hgood.2.1 hgood.2.2
                              rw [hi6_6'] at hmiss_le
                              have hw_in : w ∈ ((fib i6).erase v).filter (fun y => ¬ G.Adj v y) :=
                                mem_filter.mpr ⟨mem_erase.mpr ⟨Ne.symm hvw, hw_mem⟩, h.1⟩
                              have hg_in' : g ∈ ((fib i6).erase v).filter (fun y => ¬ G.Adj v y) :=
                                mem_filter.mpr ⟨mem_erase.mpr ⟨Ne.symm hvg, hg_in⟩, h.2⟩
                              have h2le : 2 ≤ (((fib i6).erase v).filter (fun y => ¬ G.Adj v y)).card := by
                                have hsub : ({w, g} : Finset V) ⊆ ((fib i6).erase v).filter (fun y => ¬ G.Adj v y) := fun y hy => by
                                  rw [mem_insert, mem_singleton] at hy
                                  rcases hy with hyw | hyg
                                  · exact hyw.symm ▸ hw_in
                                  · exact hyg.symm ▸ hg_in'
                                have hcard2 : ({w, g} : Finset V).card = 2 := Finset.card_pair hw_ne_g
                                have hle := card_le_card hsub
                                rw [hcard2] at hle
                                exact hle
                              omega
                            rcases hvwg with hvw' | hvg'
                            · exact ⟨w, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v w).mpr hvw')⟩
                            · exact ⟨g, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hvg')⟩
                        · have ht3 : t = i3 := by
                            have hter : t ∈ Finset.univ.erase i0' := Finset.mem_erase.mpr ⟨ht0, mem_univ t⟩
                            by_cases hteq6 : t = i6
                            · exact False.elim (ht6 hteq6)
                            · have hter2 : t ∈ (Finset.univ.erase i0').erase i6 := Finset.mem_erase.mpr ⟨hteq6, hter⟩
                              rw [hi3_eq] at hter2
                              exact Finset.mem_singleton.mp hter2
                          have hdom : G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v g5 := by
                            by_contra hmiss; push Not at hmiss
                            have hvg' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib i3) hi3_le5 (hzF i3) (hclosed i3) v g5 (ht3 ▸ hvt) hg5 hvg5 hmiss.2.1 hmiss.2.2.1 hmiss.1
                            exact hmiss.2.2.2 hvg'
                          rcases hdom with hvz' | hvs1 | hvs2 | hvg'
                          · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                          · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                          · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                          · exact ⟨g5, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g5).mpr hvg')⟩
    exact hcds D (by omega) hD_conn hD_dom

/-! ### Low half: size-2 fiber plus a size-7/8 fiber -/

/-- A vertex of a size-2 fiber is adjacent to `z`, `s₁`, `s₂` and its fiber mate. -/
private lemma delZ_s4_k2_n16_fiber2_vertex (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (s1 s2 : V) (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (F : Finset V) (hF2 : F.card = 2) (hzF : z ∉ F)
    (hclosed : ∀ v ∈ F, ∀ w, G.Adj v w → w ∈ F ∨ w ∈ S ∨ w = z)
    (x : V) (hx : x ∈ F) :
    G.Adj x z ∧ G.Adj x s1 ∧ G.Adj x s2 ∧ ∀ y ∈ F, y ≠ x → G.Adj x y := by
  classical
  have hxz : x ≠ z := fun h => hzF (h ▸ hx)
  have hsub : G.neighborFinset x ⊆ insert z (insert s1 (insert s2 (F.erase x))) := fun y hy => by
    have hadj := (G.mem_neighborFinset x y).mp hy
    rcases hclosed x hx y hadj with hyF | hyS | hyz
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hadj.ne.symm, hyF⟩)))
    · rw [hS_eq] at hyS
      rcases Finset.mem_insert.mp hyS with h1 | h2
      · rw [h1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self s1 (insert s2 (F.erase x)))
      · have h2' : y = s2 := Finset.mem_singleton.mp h2
        rw [h2']; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self s2 (F.erase x)))
    · rw [hyz]; exact Finset.mem_insert_self z _
  have hUcard : (insert z (insert s1 (insert s2 (F.erase x)))).card ≤ 4 := by
    have c1 := Finset.card_insert_le z (insert s1 (insert s2 (F.erase x)))
    have c2 := Finset.card_insert_le s1 (insert s2 (F.erase x))
    have c3 := Finset.card_insert_le s2 (F.erase x)
    have hFc : (F.erase x).card = 1 := by rw [Finset.card_erase_of_mem hx, hF2]
    omega
  have hdeg : 4 ≤ (G.neighborFinset x).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest x hxz
  have hle := Finset.card_le_card hsub
  have heq : G.neighborFinset x = insert z (insert s1 (insert s2 (F.erase x))) :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (G.mem_neighborFinset x z).mp (heq ▸ Finset.mem_insert_self z _)
  · exact (G.mem_neighborFinset x s1).mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self s1 _))
  · exact (G.mem_neighborFinset x s2).mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self s2 _)))
  · intro y hy hyx
    exact (G.mem_neighborFinset x y).mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyx, hy⟩))))

/-- Every vertex on a walk is reachable from its start within the walk's support. -/
private lemma delZ_s4_k2_n16_walk_prefix (G : SimpleGraph V) (C : Finset V)
    {u v : V} (p : G.Walk u v) (hp : ∀ w ∈ p.support, w ∈ C) :
    ∀ x ∈ p.support, ReachIn G C u x := by
  induction p with
  | nil =>
    intro x hx
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨SimpleGraph.Walk.nil, fun y hy => by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hy
      subst hy
      exact hp y (by simp)⟩
  | cons hadj rest ih =>
    intro x hx
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨SimpleGraph.Walk.nil, fun y hy => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hy
        subst hy
        exact hp _ ((SimpleGraph.Walk.cons hadj rest).start_mem_support)⟩
    · obtain ⟨q, hq⟩ := ih (fun w hw => hp w (by simp [hw])) x hx
      refine ⟨SimpleGraph.Walk.cons hadj q, fun y hy => ?_⟩
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hp _ ((SimpleGraph.Walk.cons hadj rest).start_mem_support)
      · exact hq y hy

/-- A walk inside `K` from `u ∈ B` to `v ∉ B` crosses an edge leaving `B`. -/
private lemma delZ_s4_k2_n16_walk_exit (G : SimpleGraph V) (K B : Finset V) :
    ∀ {u v : V} (p : G.Walk u v), (∀ w ∈ p.support, w ∈ K) → u ∈ B → v ∉ B →
      ∃ b ∈ B, ∃ x ∈ K, x ∉ B ∧ G.Adj b x := by
  intro u v p
  induction p with
  | @nil w => intro hp hu hv; exact absurd hu hv
  | @cons a b c hadj rest ih =>
    intro hp hu hv
    by_cases hbB : b ∈ B
    · exact ih (fun w hw => hp w (by simp [hw])) hbB hv
    · exact ⟨a, hu, b, hp b (by simp), hbB, hadj⟩

/-- A connected set contains connected subsets of every size up to its own, through any vertex. -/
private lemma delZ_s4_k2_n16_conn_subset_card (G : SimpleGraph V) (K : Finset V)
    (hK : IsConnectedSet G K) {g : V} (hg : g ∈ K) :
    ∀ r, 1 ≤ r → r ≤ K.card → ∃ X : Finset V, X ⊆ K ∧ g ∈ X ∧ X.card = r ∧ IsConnectedSet G X := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ n ih =>
    intro hr1 hrK
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      refine ⟨({g} : Finset V), ?_, Finset.mem_singleton_self g, by simp, isConnectedSet_singleton G g⟩
      intro x hx; rw [Finset.mem_singleton.mp hx]; exact hg
    · obtain ⟨X0, hX0K, hgX0, hcard0, hconn0⟩ := ih (by omega) (by omega)
      obtain ⟨x, hxK, hxX0⟩ : ∃ x ∈ K, x ∉ X0 := by
        by_contra h; push_neg at h
        have hsub : K ⊆ X0 := h
        have hle := Finset.card_le_card hsub
        omega
      obtain ⟨b0, hb0⟩ := hconn0.1
      obtain ⟨p, hp⟩ := hK.2 b0 (hX0K hb0) x hxK
      obtain ⟨b, hbX0, y, hyK, hyX0, hby⟩ := delZ_s4_k2_n16_walk_exit G K X0 p hp hb0 hxX0
      refine ⟨insert y X0, ?_, ?_, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hyK
        · exact hX0K hz
      · exact Finset.mem_insert_of_mem hgX0
      · rw [Finset.card_insert_of_notMem hyX0, hcard0]
      · exact isConnectedSet_insert_of_adj G hconn0 hbX0 hby.symm

private lemma delZ_s4_k2_n16_reach_self (G : SimpleGraph V) (F : Finset V) {x : V} (hx : x ∈ F) :
    ReachIn G F x x :=
  ⟨SimpleGraph.Walk.nil, fun w hw => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ hx⟩

private lemma delZ_s4_k2_n16_reach_end (G : SimpleGraph V) (F : Finset V) {x w : V}
    (h : ReachIn G F x w) : w ∈ F := by
  obtain ⟨p, hp⟩ := h; exact hp w p.end_mem_support

private lemma delZ_s4_k2_n16_reach_step (G : SimpleGraph V) (F : Finset V) {x u w : V}
    (h : ReachIn G F x u) (huw : G.Adj u w) (hw : w ∈ F) : ReachIn G F x w := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.append (SimpleGraph.Walk.cons huw SimpleGraph.Walk.nil), fun z hz => ?_⟩
  rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
  rcases hz with h1 | h2
  · exact hp z h1
  · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
      List.mem_singleton] at h2
    subst h2
    exact hw

private lemma delZ_s4_k2_n16_reach_conn (G : SimpleGraph V) (F : Finset V) {x : V} (hx : x ∈ F) :
    IsConnectedSet G (Finset.univ.filter (fun w => ReachIn G F x w)) := by
  have hxK : x ∈ Finset.univ.filter (fun w => ReachIn G F x w) :=
    Finset.mem_filter.mpr ⟨mem_univ x, delZ_s4_k2_n16_reach_self G F hx⟩
  refine ⟨⟨x, hxK⟩, ?_⟩
  have hmem : ∀ w ∈ Finset.univ.filter (fun w => ReachIn G F x w),
      ReachIn G (Finset.univ.filter (fun w => ReachIn G F x w)) x w := by
    intro w hw
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hw).2
    refine ⟨p, fun z hz => Finset.mem_filter.mpr ⟨mem_univ z, ?_⟩⟩
    exact delZ_s4_k2_n16_walk_prefix G F p hp z hz
  intro u hu w hw
  exact reachIn_trans (reachIn_symm (hmem u hu)) (hmem w hw)

/-- Union of two connected sets with an edge between them is connected. -/
private lemma delZ_s4_k2_n16_conn_union_edge (G : SimpleGraph V) {A B : Finset V}
    (hA : IsConnectedSet G A) (hB : IsConnectedSet G B)
    {x y : V} (hx : x ∈ A) (hy : y ∈ B) (hxy : G.Adj x y) :
    IsConnectedSet G (A ∪ B) := by
  have hsubA : A ⊆ A ∪ B := Finset.subset_union_left
  have hsubB : B ⊆ A ∪ B := Finset.subset_union_right
  refine ⟨⟨x, hsubA hx⟩, ?_⟩
  have hto : ∀ u ∈ A ∪ B, ReachIn G (A ∪ B) u y := by
    intro u hu
    rcases Finset.mem_union.mp hu with huA | huB
    · have r1 : ReachIn G (A ∪ B) u x := reachIn_mono hsubA (hA.2 u huA x hx)
      have r2 : ReachIn G (A ∪ B) x y := by
        refine ⟨SimpleGraph.Walk.cons hxy SimpleGraph.Walk.nil, fun w hw => ?_⟩
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact hsubA hx
        · exact hsubB hy
      exact reachIn_trans r1 r2
    · exact reachIn_mono hsubB (hB.2 u huB y hy)
  intro u hu v hv
  exact reachIn_trans (hto u hu) (reachIn_symm (hto v hv))

/-- Core for `k = 2`, `n = 16`: a size-2 fiber and a fiber of size `m ∈ {7, 8}` force a
contradiction via the CDS `{a, z, s₁, s₂} ∪ X`, where `X` is a connected `(m-4)`-subset of the
reachable set of a bad vertex inside the size-`m` fiber. -/
private lemma delZ_s4_k2_n16_low_core (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn16 : Fintype.card V = 16)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (i2 im i3 : Fin 3) (hi2_im : i2 ≠ im) (hi3_2 : i3 ≠ i2) (hi3_m : i3 ≠ im)
    (hcard2 : (delZ_s4_cutFiber z S f i2).card = 2)
    (hcardm7 : 7 ≤ (delZ_s4_cutFiber z S f im).card)
    (hcardm8 : (delZ_s4_cutFiber z S f im).card ≤ 8) : False := by
  classical
  obtain ⟨s1, s2, hs12, hS_eq⟩ := Finset.card_eq_two.mp hS2
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hsum : ∑ i : Fin 3, (fib i).card = 13 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h13 : Fintype.card V - 1 - S.card = 13 := by omega
    simpa [fib] using h.trans h13
  have hge2 : ∀ i : Fin 3, 2 ≤ (fib i).card := fun i => by
    have hlb := delZ_s4_cutFiber_lb_s4 G z S hrest hzS f hf hno hS2 i
    omega
  have hcds : ∀ (D : Finset V), D.card ≤ 8 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hs2F : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S
  -- covering of `Fin 3`
  have hcover : ∀ t : Fin 3, t = i2 ∨ t = im ∨ t = i3 := by
    have hcard3 : ({i2, im, i3} : Finset (Fin 3)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by
            intro h; rcases Finset.mem_insert.mp h with h' | h'
            · exact hi2_im h'
            · exact hi3_2 (Finset.mem_singleton.mp h').symm),
          Finset.card_insert_of_notMem (by
            intro h; exact hi3_m (Finset.mem_singleton.mp h).symm),
          Finset.card_singleton]
    have huniv : ({i2, im, i3} : Finset (Fin 3)) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [card_univ, Fintype.card_fin]; omega
    intro t
    have ht : t ∈ ({i2, im, i3} : Finset (Fin 3)) := by rw [huniv]; exact Finset.mem_univ t
    simpa only [Finset.mem_insert, Finset.mem_singleton] using ht
  have hsum3 : (fib i2).card + (fib im).card + (fib i3).card = 13 := by
    have herase_eq : Finset.univ.erase i2 = ({im, i3} : Finset (Fin 3)) := by
      apply Finset.eq_of_subset_of_card_le
      · intro t ht
        have hti2 : t ≠ i2 := (Finset.mem_erase.mp ht).1
        rcases hcover t with h | h | h
        · exact False.elim (hti2 h)
        · exact Finset.mem_insert.mpr (Or.inl h)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))
      · rw [Finset.card_pair (Ne.symm hi3_m), Finset.card_erase_of_mem (mem_univ i2), card_univ,
          Fintype.card_fin]
    have h1 := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i2)
    rw [hsum, herase_eq] at h1
    rw [Finset.sum_pair (Ne.symm hi3_m)] at h1
    omega
  have hi2c : (fib i2).card = 2 := by simpa [fib] using hcard2
  have hm7 : 7 ≤ (fib im).card := by simpa [fib] using hcardm7
  have hm8 : (fib im).card ≤ 8 := by simpa [fib] using hcardm8
  have hi3c : (fib i3).card ≤ 4 := by omega
  obtain ⟨a, b, hab, hfib2_eq⟩ := Finset.card_eq_two.mp hi2c
  have ha_mem : a ∈ fib i2 := by rw [hfib2_eq]; exact Finset.mem_insert_self _ _
  have hb_mem : b ∈ fib i2 := by rw [hfib2_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have ha_all := delZ_s4_k2_n16_fiber2_vertex G z hrest s1 s2 S hS_eq (fib i2) hi2c (hzF i2) (hclosed i2) a ha_mem
  obtain ⟨ha_z, ha_s1, ha_s2, ha_fiber⟩ := ha_all
  have hb_all := delZ_s4_k2_n16_fiber2_vertex G z hrest s1 s2 S hS_eq (fib i2) hi2c (hzF i2) (hclosed i2) b hb_mem
  obtain ⟨hb_z, hb_s1, hb_s2, hb_fiber⟩ := hb_all
  let base : Finset V := insert z (insert s1 (insert s2 ({a} : Finset V)))
  have hbase_card : base.card ≤ 4 := by
    dsimp only [base]
    have c1 := Finset.card_insert_le z (insert s1 (insert s2 ({a} : Finset V)))
    have c2 := Finset.card_insert_le s1 (insert s2 ({a} : Finset V))
    have c3 := Finset.card_insert_le s2 ({a} : Finset V)
    rw [Finset.card_singleton] at c3
    omega
  have hz_base : z ∈ base := Finset.mem_insert_self _ _
  have hs1_base : s1 ∈ base := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hs2_base : s2 ∈ base := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have ha_base : a ∈ base := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self a)))
  have hbase_conn : IsConnectedSet G base := by
    have h0 : IsConnectedSet G ({a} : Finset V) := isConnectedSet_singleton G a
    have h1 : IsConnectedSet G (insert s2 ({a} : Finset V)) :=
      isConnectedSet_insert_of_adj G h0 (Finset.mem_singleton_self a) ha_s2.symm
    have h2 : IsConnectedSet G (insert s1 (insert s2 ({a} : Finset V))) :=
      isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self a)) ha_s1.symm
    have h3 : IsConnectedSet G (insert z (insert s1 (insert s2 ({a} : Finset V)))) :=
      isConnectedSet_insert_of_adj G h2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self a))) ha_z.symm
    exact h3
  let Bad : Finset V := (fib im).filter (fun x => ¬ G.Adj x s1 ∧ ¬ G.Adj x s2 ∧ ¬ G.Adj x z)
  by_cases hBad_empty : Bad = ∅
  · have hbase_dom : IsDomSet G base := by
      intro v
      by_cases hva : v = a
      · exact ⟨a, ha_base, by rw [hva]; exact Finset.mem_insert_self a (G.neighborFinset a)⟩
      · by_cases hvz : v = z
        · exact ⟨z, hz_base, by rw [hvz]; exact Finset.mem_insert_self z (G.neighborFinset z)⟩
        · by_cases hv1 : v = s1
          · exact ⟨s1, hs1_base, by rw [hv1]; exact Finset.mem_insert_self s1 (G.neighborFinset s1)⟩
          · by_cases hv2 : v = s2
            · exact ⟨s2, hs2_base, by rw [hv2]; exact Finset.mem_insert_self s2 (G.neighborFinset s2)⟩
            · by_cases hvb : v = b
              · exact ⟨z, hz_base, by rw [hvb]; exact Finset.mem_insert_of_mem ((G.mem_neighborFinset b z).mpr hb_z)⟩
              · have hvS : v ∉ S := by
                  intro hvS; rw [hS_eq] at hvS
                  rcases Finset.mem_insert.mp hvS with h | h
                  · exact hv1 h
                  · exact hv2 (Finset.mem_singleton.mp h)
                have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                let t : Fin 3 := f ⟨v, hvn⟩
                have hvt : v ∈ fib t := by
                  dsimp only [fib, delZ_s4_cutFiber]
                  exact Finset.mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                rcases hcover t with ht | ht | ht
                · have hvab : v ∈ fib i2 := ht ▸ hvt
                  rw [hfib2_eq] at hvab
                  rcases Finset.mem_insert.mp hvab with h | h
                  · exact False.elim (hva h)
                  · exact False.elim (hvb (Finset.mem_singleton.mp h))
                · have hvF : v ∈ fib im := ht ▸ hvt
                  have hgood : G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z := by
                    by_contra hng; push_neg at hng
                    have hmemBad : v ∈ Bad := Finset.mem_filter.mpr ⟨hvF, hng⟩
                    rw [hBad_empty] at hmemBad
                    exact Finset.notMem_empty v hmemBad
                  rcases hgood with h | h | h
                  · exact ⟨s1, hs1_base, Finset.mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h)⟩
                  · exact ⟨s2, hs2_base, Finset.mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h)⟩
                  · exact ⟨z, hz_base, Finset.mem_insert_of_mem ((G.mem_neighborFinset v z).mpr h)⟩
                · have hv3 : v ∈ fib i3 := ht ▸ hvt
                  rcases delZ_s4_dom3_le4 G z hrest s1 s2 S hS_eq (fib i3) hi3c (hzF i3) (hclosed i3) v hv3 with h | h | h
                  · exact ⟨s1, hs1_base, Finset.mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h)⟩
                  · exact ⟨s2, hs2_base, Finset.mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h)⟩
                  · exact ⟨z, hz_base, Finset.mem_insert_of_mem ((G.mem_neighborFinset v z).mpr h)⟩
    exact hcds base (by omega) hbase_conn hbase_dom
  · have hBad_ne : Bad.Nonempty := Finset.nonempty_iff_ne_empty.mpr hBad_empty
    obtain ⟨v0, hv0Bad⟩ := hBad_ne
    obtain ⟨hv0F, hv0_bad⟩ := Finset.mem_filter.mp hv0Bad
    let K : Finset V := Finset.univ.filter (fun w => ReachIn G (fib im) v0 w)
    have hKF : K ⊆ fib im := fun w hw => delZ_s4_k2_n16_reach_end G (fib im) (Finset.mem_filter.mp hw).2
    have hv0K : v0 ∈ K := Finset.mem_filter.mpr ⟨mem_univ v0, delZ_s4_k2_n16_reach_self G (fib im) hv0F⟩
    have hK_closed : ∀ x ∈ K, ∀ y, G.Adj x y → y ∈ fib im → y ∈ K := by
      intro x hx y hxy hyF
      exact Finset.mem_filter.mpr ⟨mem_univ y, delZ_s4_k2_n16_reach_step G (fib im) (Finset.mem_filter.mp hx).2 hxy hyF⟩
    have hK_conn : IsConnectedSet G K := delZ_s4_k2_n16_reach_conn G (fib im) hv0F
    have hK_ge5 : 5 ≤ K.card := by
      have h4 := delZ_s4_bad_internal4 G z hrest s1 s2 S hS_eq (fib im) (hzF im) (hclosed im) v0 hv0F hv0_bad.1 hv0_bad.2.1 hv0_bad.2.2
      have hsub : insert v0 (G.neighborFinset v0 ∩ fib im) ⊆ K := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxN
        · exact hv0K
        · exact hK_closed v0 hv0K x ((G.mem_neighborFinset v0 x).mp (Finset.mem_inter.mp hxN).1) (Finset.mem_inter.mp hxN).2
      have hle := Finset.card_le_card hsub
      have hv0n : v0 ∉ G.neighborFinset v0 ∩ fib im := by
        intro h; exact G.irrefl ((G.mem_neighborFinset v0 v0).mp (Finset.mem_inter.mp h).1)
      rw [Finset.card_insert_of_notMem hv0n] at hle
      omega
    have hK_good : ∃ g ∈ K, G.Adj g s1 ∨ G.Adj g s2 ∨ G.Adj g z := by
      have hprop : ∃ y : V, y ∉ K := by
        by_contra h; push_neg at h
        have huniv : K = Finset.univ := Finset.eq_univ_iff_forall.mpr h
        have hcarduniv : K.card = 16 := by rw [huniv, card_univ, hn16]
        have hle : K.card ≤ (fib im).card := Finset.card_le_card hKF
        omega
      obtain ⟨y, hyK⟩ := hprop
      obtain ⟨p, hq, q, hqK, hpq⟩ := delZ_s4_exists_edge_leaving G hConn K hv0K hyK
      rcases hclosed im p (hKF hq) q hpq with hqF | hqS | hqz
      · exact False.elim (hqK (hK_closed p hq q hpq hqF))
      · rw [hS_eq] at hqS
        rcases Finset.mem_insert.mp hqS with h | h
        · exact ⟨p, hq, Or.inl (h ▸ hpq)⟩
        · exact ⟨p, hq, Or.inr (Or.inl ((Finset.mem_singleton.mp h) ▸ hpq))⟩
      · exact ⟨p, hq, Or.inr (Or.inr (hqz ▸ hpq))⟩
    have hBad_sub_K : ∀ w ∈ fib im, ¬ G.Adj w s1 → ¬ G.Adj w s2 → ¬ G.Adj w z → w ∈ K := by
      intro w hwF hn1 hn2 hnz
      by_contra hwK
      let L : Finset V := Finset.univ.filter (fun u => ReachIn G (fib im) w u)
      have hLw : w ∈ L := Finset.mem_filter.mpr ⟨mem_univ w, delZ_s4_k2_n16_reach_self G (fib im) hwF⟩
      have hLF : L ⊆ fib im := fun u hu => delZ_s4_k2_n16_reach_end G (fib im) (Finset.mem_filter.mp hu).2
      have hL_closed : ∀ x ∈ L, ∀ y, G.Adj x y → y ∈ fib im → y ∈ L := by
        intro x hx y hxy hyF
        exact Finset.mem_filter.mpr ⟨mem_univ y, delZ_s4_k2_n16_reach_step G (fib im) (Finset.mem_filter.mp hx).2 hxy hyF⟩
      have hL_ge5 : 5 ≤ L.card := by
        have h4 := delZ_s4_bad_internal4 G z hrest s1 s2 S hS_eq (fib im) (hzF im) (hclosed im) w hwF hn1 hn2 hnz
        have hsub : insert w (G.neighborFinset w ∩ fib im) ⊆ L := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxN
          · exact hLw
          · exact hL_closed w hLw x ((G.mem_neighborFinset w x).mp (Finset.mem_inter.mp hxN).1) (Finset.mem_inter.mp hxN).2
        have hle := Finset.card_le_card hsub
        have hwn : w ∉ G.neighborFinset w ∩ fib im := by
          intro h; exact G.irrefl ((G.mem_neighborFinset w w).mp (Finset.mem_inter.mp h).1)
        rw [Finset.card_insert_of_notMem hwn] at hle
        omega
      have hdisj : Disjoint K L := by
        rw [Finset.disjoint_left]
        intro z0 hzK hzL
        apply hwK
        have h1 : ReachIn G (fib im) v0 z0 := (Finset.mem_filter.mp hzK).2
        have h2 : ReachIn G (fib im) w z0 := (Finset.mem_filter.mp hzL).2
        exact Finset.mem_filter.mpr ⟨mem_univ w, reachIn_trans h1 (reachIn_symm h2)⟩
      have hcard : K.card + L.card ≤ (fib im).card := by
        have hun : (K ∪ L).card = K.card + L.card := Finset.card_union_of_disjoint hdisj
        have hsub : K ∪ L ⊆ fib im := Finset.union_subset hKF hLF
        have hle := Finset.card_le_card hsub
        omega
      omega
    obtain ⟨g, hgK, hg_good⟩ := hK_good
    have hr1 : 1 ≤ (fib im).card - 4 := by omega
    have hrK : (fib im).card - 4 ≤ K.card := by omega
    obtain ⟨X, hXK, hgX, hXcard, hXconn⟩ :=
      delZ_s4_k2_n16_conn_subset_card G K hK_conn hgK ((fib im).card - 4) hr1 hrK
    have hXF : X ⊆ fib im := fun x hx => hKF (hXK hx)
    have hedge : ∃ x ∈ X, ∃ y ∈ base, G.Adj x y := by
      rcases hg_good with h | h | h
      · exact ⟨g, hgX, s1, hs1_base, h⟩
      · exact ⟨g, hgX, s2, hs2_base, h⟩
      · exact ⟨g, hgX, z, hz_base, h⟩
    obtain ⟨x0, hx0X, y0, hy0base, hx0y0⟩ := hedge
    let D : Finset V := X ∪ base
    have hD_conn : IsConnectedSet G D := delZ_s4_k2_n16_conn_union_edge G hXconn hbase_conn hx0X hy0base hx0y0
    have hD_card : D.card ≤ 8 := by
      have hun := Finset.card_union_le X base
      dsimp only [D]
      omega
    have hD_dom : IsDomSet G D := by
      intro v
      by_cases hva : v = a
      · exact ⟨a, Finset.mem_union_right _ ha_base, by rw [hva]; exact Finset.mem_insert_self a (G.neighborFinset a)⟩
      · by_cases hvz : v = z
        · exact ⟨z, Finset.mem_union_right _ hz_base, by rw [hvz]; exact Finset.mem_insert_self z (G.neighborFinset z)⟩
        · by_cases hv1 : v = s1
          · exact ⟨s1, Finset.mem_union_right _ hs1_base, by rw [hv1]; exact Finset.mem_insert_self s1 (G.neighborFinset s1)⟩
          · by_cases hv2 : v = s2
            · exact ⟨s2, Finset.mem_union_right _ hs2_base, by rw [hv2]; exact Finset.mem_insert_self s2 (G.neighborFinset s2)⟩
            · by_cases hvb : v = b
              · exact ⟨z, Finset.mem_union_right _ hz_base, by rw [hvb]; exact Finset.mem_insert_of_mem ((G.mem_neighborFinset b z).mpr hb_z)⟩
              · have hvS : v ∉ S := by
                  intro hvS; rw [hS_eq] at hvS
                  rcases Finset.mem_insert.mp hvS with h | h
                  · exact hv1 h
                  · exact hv2 (Finset.mem_singleton.mp h)
                have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                let t : Fin 3 := f ⟨v, hvn⟩
                have hvt : v ∈ fib t := by
                  dsimp only [fib, delZ_s4_cutFiber]
                  exact Finset.mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                rcases hcover t with ht | ht | ht
                · have hvab : v ∈ fib i2 := ht ▸ hvt
                  rw [hfib2_eq] at hvab
                  rcases Finset.mem_insert.mp hvab with h | h
                  · exact False.elim (hva h)
                  · exact False.elim (hvb (Finset.mem_singleton.mp h))
                · have hvF : v ∈ fib im := ht ▸ hvt
                  by_cases hgood : G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z
                  · rcases hgood with h | h | h
                    · exact ⟨s1, Finset.mem_union_right _ hs1_base, Finset.mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h)⟩
                    · exact ⟨s2, Finset.mem_union_right _ hs2_base, Finset.mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h)⟩
                    · exact ⟨z, Finset.mem_union_right _ hz_base, Finset.mem_insert_of_mem ((G.mem_neighborFinset v z).mpr h)⟩
                  · push_neg at hgood
                    by_cases hvX : v ∈ X
                    · exact ⟨v, Finset.mem_union_left _ hvX, Finset.mem_insert_self v (G.neighborFinset v)⟩
                    · have hbound := delZ_s4_bad_miss_le G z hrest s1 s2 S hS_eq (fib im) (hzF im) (hclosed im) v hvF hgood.1 hgood.2.1 hgood.2.2
                      have hex : ∃ x ∈ X, G.Adj v x ∨ G.Adj x v := by
                        by_contra hno; push_neg at hno
                        have hsub : X ⊆ ((fib im).erase v).filter (fun w => ¬ G.Adj v w) := by
                          intro x hx
                          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hvX (h ▸ hx), hXF hx⟩, (hno x hx).1⟩
                        have hleX := Finset.card_le_card hsub
                        rw [hXcard] at hleX
                        omega
                      obtain ⟨x, hxX, hAdj⟩ := hex
                      rcases hAdj with h | h
                      · exact ⟨x, Finset.mem_union_left _ hxX, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x).mpr h)⟩
                      · exact ⟨x, Finset.mem_union_left _ hxX, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x).mpr h.symm)⟩
                · have hv3 : v ∈ fib i3 := ht ▸ hvt
                  rcases delZ_s4_dom3_le4 G z hrest s1 s2 S hS_eq (fib i3) hi3c (hzF i3) (hclosed i3) v hv3 with h | h | h
                  · exact ⟨s1, Finset.mem_union_right _ hs1_base, Finset.mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h)⟩
                  · exact ⟨s2, Finset.mem_union_right _ hs2_base, Finset.mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h)⟩
                  · exact ⟨z, Finset.mem_union_right _ hz_base, Finset.mem_insert_of_mem ((G.mem_neighborFinset v z).mpr h)⟩
    exact hcds D hD_card hD_conn hD_dom

/-- `k = 2`, `n = 16`, multiset `(2,3,8)`. -/
theorem delZ_s4_k2_n16_238_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn16 : Fintype.card V = 16)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (h2 : ∃ i : Fin 3, (delZ_s4_cutFiber z S f i).card = 2)
    (h8 : ∃ i : Fin 3, (delZ_s4_cutFiber z S f i).card = 8) : False := by
  classical
  obtain ⟨i2, hi2⟩ := h2
  obtain ⟨i8, hi8⟩ := h8
  have hne : i2 ≠ i8 := by intro h; rw [h] at hi2; omega
  have hval_ne : i2.val ≠ i8.val := fun h => hne (Fin.ext h)
  let i3 : Fin 3 := ⟨3 - i2.val - i8.val, by have := i2.isLt; have := i8.isLt; omega⟩
  have hi3_2 : i3 ≠ i2 := by
    intro h; have hv : i3.val = i2.val := congrArg Fin.val h
    have h2' := i2.isLt; have h8' := i8.isLt; dsimp only [i3] at hv; omega
  have hi3_8 : i3 ≠ i8 := by
    intro h; have hv : i3.val = i8.val := congrArg Fin.val h
    have h2' := i2.isLt; have h8' := i8.isLt; dsimp only [i3] at hv; omega
  exact delZ_s4_k2_n16_low_core G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno
    i2 i8 i3 hne hi3_2 hi3_8 hi2 (by omega) (by omega)

/-- `k = 2`, `n = 16`, multiset `(2,4,7)`. -/
theorem delZ_s4_k2_n16_247_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn16 : Fintype.card V = 16)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (h2 : ∃ i : Fin 3, (delZ_s4_cutFiber z S f i).card = 2)
    (h7 : ∃ i : Fin 3, (delZ_s4_cutFiber z S f i).card = 7) : False := by
  classical
  obtain ⟨i2, hi2⟩ := h2
  obtain ⟨i7, hi7⟩ := h7
  have hne : i2 ≠ i7 := by intro h; rw [h] at hi2; omega
  have hval_ne : i2.val ≠ i7.val := fun h => hne (Fin.ext h)
  let i3 : Fin 3 := ⟨3 - i2.val - i7.val, by have := i2.isLt; have := i7.isLt; omega⟩
  have hi3_2 : i3 ≠ i2 := by
    intro h; have hv : i3.val = i2.val := congrArg Fin.val h
    have h2' := i2.isLt; have h7' := i7.isLt; dsimp only [i3] at hv; omega
  have hi3_7 : i3 ≠ i7 := by
    intro h; have hv : i3.val = i7.val := congrArg Fin.val h
    have h2' := i2.isLt; have h7' := i7.isLt; dsimp only [i3] at hv; omega
  exact delZ_s4_k2_n16_low_core G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno
    i2 i7 i3 hne hi3_2 hi3_7 hi2 (by omega) (by omega)

/-- `k = 2`, `n = 16`, low half dispatcher: if some fiber has size `2`, the multiset is
`(2,2,9)`, `(2,3,8)`, `(2,4,7)` or `(2,5,6)`, each contradicting `Ls G < 8`. -/
theorem delZ_s4_k2_n16_low_dispatch (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn16 : Fintype.card V = 16)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hsmall : ∃ i : Fin 3, (delZ_s4_cutFiber z S f i).card = 2) : False := by
  classical
  obtain ⟨i2, hi2⟩ := hsmall
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hsum : ∑ i : Fin 3, (fib i).card = 13 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h13 : Fintype.card V - 1 - S.card = 13 := by omega
    simpa [fib] using h.trans h13
  have hother : (∑ i ∈ Finset.univ.erase i2, (fib i).card) = 11 := by
    have h := Finset.add_sum_erase Finset.univ (fun i => (fib i).card) (mem_univ i2)
    rw [hsum, hi2] at h; omega
  have herase_card : (Finset.univ.erase i2).card = 2 := by
    rw [Finset.card_erase_of_mem (mem_univ i2), card_univ, Fintype.card_fin]
  obtain ⟨j, k, hjk, heq⟩ := Finset.card_eq_two.mp herase_card
  have hj_er : j ∈ Finset.univ.erase i2 := by rw [heq]; exact Finset.mem_insert_self _ _
  have hk_er : k ∈ Finset.univ.erase i2 := by rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hji : j ≠ i2 := (Finset.mem_erase.mp hj_er).1
  have hki : k ≠ i2 := (Finset.mem_erase.mp hk_er).1
  have hsum_jk : (fib j).card + (fib k).card = 11 := by
    have h := hother
    rw [heq, Finset.sum_pair hjk] at h
    exact h
  have hj2 : 2 ≤ (fib j).card := by
    have hlb := delZ_s4_cutFiber_lb_s4 G z S hrest hzS f hf hno hS2 j; omega
  have hk2 : 2 ≤ (fib k).card := by
    have hlb := delZ_s4_cutFiber_lb_s4 G z S hrest hzS f hf hno hS2 k; omega
  by_cases hj_eq2 : (fib j).card = 2
  · exact delZ_s4_k2_n16_229_contra G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno
      ⟨i2, j, hji.symm, hi2, hj_eq2⟩
  · by_cases hk_eq2 : (fib k).card = 2
    · exact delZ_s4_k2_n16_229_contra G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno
        ⟨i2, k, hki.symm, hi2, hk_eq2⟩
    · by_cases hj8 : (fib j).card = 8
      · exact delZ_s4_k2_n16_238_contra G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno
          ⟨i2, hi2⟩ ⟨j, hj8⟩
      · by_cases hk8 : (fib k).card = 8
        · exact delZ_s4_k2_n16_238_contra G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno
            ⟨i2, hi2⟩ ⟨k, hk8⟩
        · by_cases hj7 : (fib j).card = 7
          · exact delZ_s4_k2_n16_247_contra G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno
              ⟨i2, hi2⟩ ⟨j, hj7⟩
          · by_cases hk7 : (fib k).card = 7
            · exact delZ_s4_k2_n16_247_contra G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno
                ⟨i2, hi2⟩ ⟨k, hk7⟩
            · by_cases hj6 : (fib j).card = 6
              · exact delZ_s4_k2_n16_256_contra G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno
                  ⟨i2, hi2⟩ ⟨j, hj6⟩
              · by_cases hk6 : (fib k).card = 6
                · exact delZ_s4_k2_n16_256_contra G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno
                    ⟨i2, hi2⟩ ⟨k, hk6⟩
                · omega

/-! ### `(3,5,5)` dispatcher and n=16 dispatch reduced to the three remaining multisets -/

/-- `k = 2`, `n = 16`, multiset `(3,5,5)`: dispatcher over `s₁ ~ s₂`, `z`-near/nogood. -/
theorem delZ_s4_k2_n16_355_dispatch (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn16 : Fintype.card V = 16)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hge3 : ∀ i : Fin 3, 3 ≤ (delZ_s4_cutFiber z S f i).card)
    (htwo5 : ∃ i j : Fin 3, i ≠ j ∧ (delZ_s4_cutFiber z S f i).card = 5 ∧ (delZ_s4_cutFiber z S f j).card = 5) :
    False := by
  classical
  obtain ⟨s1, s2, hs12_ne, hS_eq⟩ := Finset.card_eq_two.mp hS2
  by_cases hs12 : G.Adj s1 s2
  · by_cases hz_good : ∃ w : V, G.Adj z w ∧ (G.Adj w s1 ∨ G.Adj w s2)
    · exact delZ_s4_k2_n16_355_s12good_contra G hConn z hrest hdz hLs hn16 S hzS hS2
        f hf hno hge3 htwo5 s1 s2 hS_eq hs12 hz_good
    · have hz_notS : ¬ (G.Adj z s1 ∨ G.Adj z s2) := by
        intro h; rcases h with h | h
        · exact hz_good ⟨s1, h, Or.inr hs12⟩
        · exact hz_good ⟨s2, h, Or.inl hs12.symm⟩
      have hz_nogood : ∀ w : V, G.Adj z w → ¬ (G.Adj w s1 ∨ G.Adj w s2) :=
        fun w hzw hws => hz_good ⟨w, hzw, hws⟩
      exact delZ_s4_k2_n16_355_s12_nogood_contra G hConn z hrest hdz hLs hn16 S hzS hS2
        f hf hno hge3 htwo5 s1 s2 hS_eq hs12 hz_notS hz_nogood
  · have hns12 : ¬ G.Adj s1 s2 := hs12
    by_cases hz_near : G.Adj z s1 ∨ G.Adj z s2 ∨ (∃ w : V, G.Adj z w ∧ (G.Adj w s1 ∨ G.Adj w s2))
    · exact delZ_s4_k2_n16_355_nots12_zconn_contra G hConn z hrest hdz hLs hn16 S hzS hS2
        f hf hno hge3 htwo5 s1 s2 hS_eq hns12 hz_near
    · have hz_notS : ¬ (G.Adj z s1 ∨ G.Adj z s2) := by
        intro h; rcases h with h | h
        · exact hz_near (Or.inl h)
        · exact hz_near (Or.inr (Or.inl h))
      have hz_nogood : ∀ w : V, G.Adj z w → ¬ (G.Adj w s1 ∨ G.Adj w s2) :=
        fun w hzw hws => hz_near (Or.inr (Or.inr ⟨w, hzw, hws⟩))
      exact delZ_s4_k2_n16_355_nots12_nogood_contra G hConn z hrest hdz hLs hn16 S hzS hS2
        f hf hno hge3 htwo5 s1 s2 hS_eq hns12 hz_notS hz_nogood

/-- **n = 16, k = 2 dispatch, reduced to three sockets.** Given closing lemmas for the
multisets `(4,4,5)`, `(3,4,6)` and `(3,3,7)`, all eight fiber multisets are closed:
the low half and `(3,5,5)` are supplied here. -/
theorem delZ_s4_k2_n16_dispatch_of_high (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn16 : Fintype.card V = 16)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (h445 : ∀ (ia ib ic : Fin 3), ia ≠ ib → ia ≠ ic → ib ≠ ic →
      (delZ_s4_cutFiber z S f ia).card = 4 → (delZ_s4_cutFiber z S f ib).card = 4 →
      (delZ_s4_cutFiber z S f ic).card = 5 → False)
    (h346 : ∀ (ia ib ic : Fin 3), ia ≠ ib → ia ≠ ic → ib ≠ ic →
      (delZ_s4_cutFiber z S f ia).card = 3 → (delZ_s4_cutFiber z S f ib).card = 4 →
      (delZ_s4_cutFiber z S f ic).card = 6 → False)
    (h337 : ∀ (ia ib ic : Fin 3), ia ≠ ib → ia ≠ ic → ib ≠ ic →
      (delZ_s4_cutFiber z S f ia).card = 3 → (delZ_s4_cutFiber z S f ib).card = 3 →
      (delZ_s4_cutFiber z S f ic).card = 7 → False) : False := by
  classical
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hsum : ∑ i : Fin 3, (fib i).card = 13 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h13 : Fintype.card V - 1 - S.card = 13 := by omega
    simpa [fib] using h.trans h13
  have hothers : ∀ i : Fin 3, ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      (fib j).card + (fib k).card = 13 - (fib i).card := fun i => by
    have hsum_erase : ∑ t ∈ Finset.univ.erase i, (fib t).card = 13 - (fib i).card := by
      have h := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i)
      rw [hsum] at h
      omega
    have herase_card : (Finset.univ.erase i).card = 2 := by
      rw [Finset.card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    obtain ⟨j, k, hjk, heq⟩ := Finset.card_eq_two.mp herase_card
    have hj_er : j ∈ Finset.univ.erase i := by rw [heq]; exact Finset.mem_insert_self _ _
    have hk_er : k ∈ Finset.univ.erase i := by rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    refine ⟨j, k, (Finset.mem_erase.mp hj_er).1, (Finset.mem_erase.mp hk_er).1, hjk, ?_⟩
    have h := hsum_erase
    rw [heq, Finset.sum_pair hjk] at h
    exact h
  have hge2 : ∀ i : Fin 3, 2 ≤ (fib i).card := fun i => by
    have hlb := delZ_s4_cutFiber_lb_s4 G z S hrest hzS f hf hno hS2 i
    omega
  by_cases hsmall : ∃ i : Fin 3, (fib i).card = 2
  · exact delZ_s4_k2_n16_low_dispatch G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno hsmall
  · have hge3f : ∀ i : Fin 3, 3 ≤ (fib i).card := fun i => by
      have h2 := hge2 i
      have hne : (fib i).card ≠ 2 := fun h => hsmall ⟨i, h⟩
      omega
    have hge3 : ∀ i : Fin 3, 3 ≤ (delZ_s4_cutFiber z S f i).card := hge3f
    by_cases h5 : ∃ i : Fin 3, (fib i).card = 5
    · obtain ⟨i5, hi5⟩ := h5
      obtain ⟨j, k, hjne, hkne, hjk, hsumjk⟩ := hothers i5
      have hj := hge3f j; have hk := hge3f k
      by_cases hj5 : (fib j).card = 5
      · exact delZ_s4_k2_n16_355_dispatch G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno
          hge3 ⟨i5, j, hjne.symm, by simpa [fib] using hi5, by simpa [fib] using hj5⟩
      · by_cases hk5 : (fib k).card = 5
        · exact delZ_s4_k2_n16_355_dispatch G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno
            hge3 ⟨i5, k, hkne.symm, by simpa [fib] using hi5, by simpa [fib] using hk5⟩
        · have hj4 : (fib j).card = 4 := by omega
          have hk4 : (fib k).card = 4 := by omega
          exact h445 j k i5 hjk hjne hkne
            (by simpa [fib] using hj4) (by simpa [fib] using hk4) (by simpa [fib] using hi5)
    · by_cases h7 : ∃ i : Fin 3, (fib i).card = 7
      · obtain ⟨i7, hi7⟩ := h7
        obtain ⟨j, k, hjne, hkne, hjk, hsumjk⟩ := hothers i7
        have hj := hge3f j; have hk := hge3f k
        have hj3 : (fib j).card = 3 := by omega
        have hk3 : (fib k).card = 3 := by omega
        exact h337 j k i7 hjk hjne hkne
          (by simpa [fib] using hj3) (by simpa [fib] using hk3) (by simpa [fib] using hi7)
      · by_cases h6 : ∃ i : Fin 3, (fib i).card = 6
        · obtain ⟨i6, hi6⟩ := h6
          obtain ⟨j, k, hjne, hkne, hjk, hsumjk⟩ := hothers i6
          have hj := hge3f j; have hk := hge3f k
          have hj5 : (fib j).card ≠ 5 := fun h => h5 ⟨j, h⟩
          have hk5 : (fib k).card ≠ 5 := fun h => h5 ⟨k, h⟩
          have hj7 : (fib j).card ≠ 7 := fun h => h7 ⟨j, h⟩
          have hk7 : (fib k).card ≠ 7 := fun h => h7 ⟨k, h⟩
          by_cases hj3 : (fib j).card = 3
          · have hk4 : (fib k).card = 4 := by omega
            exact h346 j k i6 hjk hjne hkne
              (by simpa [fib] using hj3) (by simpa [fib] using hk4) (by simpa [fib] using hi6)
          · have hj4 : (fib j).card = 4 := by omega
            have hk3 : (fib k).card = 3 := by omega
            exact h346 k j i6 hjk.symm hkne hjne
              (by simpa [fib] using hk3) (by simpa [fib] using hj4) (by simpa [fib] using hi6)
        · exfalso
          have hne5 : ∀ i : Fin 3, (fib i).card ≠ 5 := fun i h => h5 ⟨i, h⟩
          have hne6 : ∀ i : Fin 3, (fib i).card ≠ 6 := fun i h => h6 ⟨i, h⟩
          have hne7 : ∀ i : Fin 3, (fib i).card ≠ 7 := fun i h => h7 ⟨i, h⟩
          obtain ⟨j, k, _, _, hjk, hsumjk⟩ := hothers (0 : Fin 3)
          have h0 := hge3f (0 : Fin 3); have hj := hge3f j; have hk := hge3f k
          have h05 := hne5 0; have hj5 := hne5 j; have hk5 := hne5 k
          have h06 := hne6 0; have hj6 := hne6 j; have hk6 := hne6 k
          have h07 := hne7 0; have hj7 := hne7 j; have hk7 := hne7 k
          omega

end WOWII190
