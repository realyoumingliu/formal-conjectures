import WOWII190.DelZ_S4_11to16_NonTough
import WOWII190.R38_S4_FiberDelta

/- Scratch module: `k = 2`, `n = 14`, size-6/7 fiber cases `(2,3,6)` and `(2,2,7)`. -/

noncomputable section
namespace WOWII190
open SimpleGraph Finset Classical
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `k = 2`, `n = 14`, multiset `(2,3,6)`. The size-2 fiber `{a, b}` is full (`a ~ z, s₁, s₂`;
`b ~ z`). If the size-6 fiber has no bad vertex it is dominated by `{s₁, s₂, z}` and
`{a, z, s₁, s₂}` is a CDS. Otherwise `exists_edge_leaving` on the bad-vertex set yields a bad
`w` adjacent to a good `g` (both in the size-6 fiber); every other bad vertex is adjacent to
`w` or `g` (`delZ_s4_bad_miss_le`: a bad vertex misses ≤ 1 of its 5 fiber-mates), so
`{a, z, s₁, s₂, g, w}` is a CDS of size `≤ 6 ≤ 14 − 8`. -/
theorem delZ_s4_k2_n14_236_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn14 : Fintype.card V = 14)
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
  obtain ⟨i0, hsmall_mem⟩ := hsmall
  have hsmall_ne : small.Nonempty := ⟨i0, mem_filter.mpr ⟨mem_univ i0, hsmall_mem⟩⟩
  have hsmall_card1 : small.card = 1 := by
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
  -- size-6 fiber i6 and size-3 fiber i3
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
  have hsum_all : (fib i0').card + (fib i6).card + (fib i3).card = 11 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i0')
    rw [hsum] at h1
    have h2 := Finset.add_sum_erase (Finset.univ.erase i0') (fun t => (fib t).card) hi6_mem
    rw [hi3_eq] at h2
    have h3 : ∑ t ∈ ({i3} : Finset (Fin 3)), (fib t).card = (fib i3).card := by simp
    rw [h3] at h2
    omega
  have hi3_3 : (fib i3).card = 3 := by
    have hge := hfib_ge2 i3
    rw [hfib_i0_2, hi6_6'] at hsum_all
    omega
  have hdom3_i3 : ∀ v ∈ fib i3, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib i3) hi3_3 (hzF i3) (hclosed i3) v hv
  -- bad vertices of the size-6 fiber
  let B : Finset V := (fib i6).filter (fun x => ¬ G.Adj x s1 ∧ ¬ G.Adj x s2 ∧ ¬ G.Adj x z)
  by_cases hB_empty : B = ∅
  · -- all good: D = {a, z, s1, s2}
    let D : Finset V := insert z (insert s2 (insert s1 ({a} : Finset V)))
    have hD_card : D.card ≤ 6 := by
      dsimp only [D]
      have c1 := card_insert_le z (insert s2 (insert s1 ({a} : Finset V)))
      have c2 := card_insert_le s2 (insert s1 ({a} : Finset V))
      have c3 := card_insert_le s1 ({a} : Finset V)
      rw [card_singleton] at c3; omega
    have hD_conn : IsConnectedSet G D := by
      have h0 : IsConnectedSet G ({a} : Finset V) := isConnectedSet_singleton G a
      have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self a) ha_s1.symm
      have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self a)) ha_s2.symm
      exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self a))) ha_z.symm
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
                    rcases hdom3_i3 v (ht3 ▸ hvt) with hvs1 | hvs2
                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                    · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
    exact hcds D (by omega) hD_conn hD_dom
  · -- bad vertices exist: find bad w ~ good g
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
    let D : Finset V := insert w (insert g (insert z (insert s2 (insert s1 ({a} : Finset V)))))
    have hD_card : D.card ≤ 6 := by
      dsimp only [D]
      have c1 := card_insert_le w (insert g (insert z (insert s2 (insert s1 ({a} : Finset V)))))
      have c2 := card_insert_le g (insert z (insert s2 (insert s1 ({a} : Finset V))))
      have c3 := card_insert_le z (insert s2 (insert s1 ({a} : Finset V)))
      have c4 := card_insert_le s2 (insert s1 ({a} : Finset V))
      have c5 := card_insert_le s1 ({a} : Finset V)
      rw [card_singleton] at c5; omega
    have hD_conn : IsConnectedSet G D := by
      have h0 : IsConnectedSet G ({a} : Finset V) := isConnectedSet_singleton G a
      have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self a) ha_s1.symm
      have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self a)) ha_s2.symm
      have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self a))) ha_z.symm
      rcases hg_good with hgs1 | hgs2 | hgz
      · have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 ({a} : Finset V)))) hgs1
        exact isConnectedSet_insert_of_adj G h4 (mem_insert_self g (insert z (insert s2 (insert s1 ({a} : Finset V))))) hwg
      · have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_self s2 (insert s1 ({a} : Finset V)))) hgs2
        exact isConnectedSet_insert_of_adj G h4 (mem_insert_self g (insert z (insert s2 (insert s1 ({a} : Finset V))))) hwg
      · have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self z (insert s2 (insert s1 ({a} : Finset V)))) hgz
        exact isConnectedSet_insert_of_adj G h4 (mem_insert_self g (insert z (insert s2 (insert s1 ({a} : Finset V))))) hwg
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
                            have hg_in : g ∈ ((fib i6).erase v).filter (fun y => ¬ G.Adj v y) :=
                              mem_filter.mpr ⟨mem_erase.mpr ⟨Ne.symm hvg, hg_in⟩, h.2⟩
                            have hw_ne_g2 : w ≠ g := hw_ne_g
                            have h2le : 2 ≤ (((fib i6).erase v).filter (fun y => ¬ G.Adj v y)).card := by
                              have hsub : ({w, g} : Finset V) ⊆ ((fib i6).erase v).filter (fun y => ¬ G.Adj v y) := fun y hy => by
                                rw [mem_insert, mem_singleton] at hy
                                rcases hy with hyw | hyg
                                · exact hyw.symm ▸ hw_in
                                · exact hyg.symm ▸ hg_in
                              have hcard2 : ({w, g} : Finset V).card = 2 := Finset.card_pair hw_ne_g2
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
                        rcases hdom3_i3 v (ht3 ▸ hvt) with hvs1 | hvs2
                        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
    exact hcds D (by omega) hD_conn hD_dom

/-- `k = 2`, `n = 14`, multiset `(2,2,7)`. The two size-2 fibers are both contained in
`N(z)` (`hfib_eq2_z`) and are disjoint, so `z` has `≥ 4` neighbors, contradicting
`deg z < 4`. -/
theorem delZ_s4_k2_n14_227_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn14 : Fintype.card V = 14)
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

end WOWII190
