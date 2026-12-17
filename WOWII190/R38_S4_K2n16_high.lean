import WOWII190.DelZ_S4_11to16_NonTough
import WOWII190.R38_S4_FiberDelta

/- Scratch module: `k = 2`, `n = 16`, high half `(3,3,7),(3,4,6),(3,5,5),(4,4,5)`. -/

noncomputable section
namespace WOWII190
open SimpleGraph Finset Classical
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `k = 2`, `n = 16`, multiset `(3,5,5)`, `s₁ ~ s₂` with a good neighbor `w` of `z`. The size-3
fiber is dominated by `{s₁, s₂}` (`delZ_s4_dom2_3`); each size-5 fiber is dominated by
`{s₁, s₂, z, gᵢ}` (`delZ_s4_bad_univ5`) for a good vertex `gᵢ`. Hence
`{z, w, s₁, s₂, g₁, g₂}` is a CDS of size `≤ 6 ≤ 16 − 8`. -/
theorem delZ_s4_k2_n16_355_s12good_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn16 : Fintype.card V = 16)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hge3 : ∀ i : Fin 3, 3 ≤ (delZ_s4_cutFiber z S f i).card)
    (htwo5 : ∃ i j : Fin 3, i ≠ j ∧ (delZ_s4_cutFiber z S f i).card = 5 ∧ (delZ_s4_cutFiber z S f j).card = 5)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V))
    (hs12 : G.Adj s1 s2)
    (hz_good : ∃ w : V, G.Adj z w ∧ (G.Adj w s1 ∨ G.Adj w s2)) : False := by
  classical
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hsum : ∑ i : Fin 3, (fib i).card = 13 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h13 : Fintype.card V - 1 - S.card = 13 := by omega
    simpa [fib] using h.trans h13
  have hcds : ∀ (D : Finset V), D.card ≤ 8 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hs2F : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S
  obtain ⟨i5a, i5b, hi5a_ne, h5a, h5b⟩ := htwo5
  have h5a' : (fib i5a).card = 5 := by simpa [fib] using h5a
  have h5b' : (fib i5b).card = 5 := by simpa [fib] using h5b
  have hi5a_le5 : (fib i5a).card ≤ 5 := by omega
  have hi5b_le5 : (fib i5b).card ≤ 5 := by omega
  have hi5a_mem : i5a ∈ Finset.univ.erase i5b := Finset.mem_erase.mpr ⟨hi5a_ne, mem_univ i5a⟩
  have herase_i3 : ((Finset.univ.erase i5b).erase i5a).card = 1 := by
    rw [Finset.card_erase_of_mem hi5a_mem, Finset.card_erase_of_mem (mem_univ i5b), card_univ, Fintype.card_fin]
  obtain ⟨i3, hi3_eq⟩ := Finset.card_eq_one.mp herase_i3
  have hi3_mem : i3 ∈ (Finset.univ.erase i5b).erase i5a := by rw [hi3_eq]; exact mem_singleton_self i3
  have hi3_ne_i5a : i3 ≠ i5a := (Finset.mem_erase.mp hi3_mem).1
  have hi3_ne_i5b : i3 ≠ i5b := (Finset.mem_erase.mp (Finset.mem_erase.mp hi3_mem).2).1
  have hsum_all : (fib i5a).card + (fib i5b).card + (fib i3).card = 13 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i5b)
    rw [hsum] at h1
    have h2 := Finset.add_sum_erase (Finset.univ.erase i5b) (fun t => (fib t).card) hi5a_mem
    rw [hi3_eq] at h2
    have h3 : ∑ t ∈ ({i3} : Finset (Fin 3)), (fib t).card = (fib i3).card := by simp
    rw [h3] at h2
    omega
  have hi3_3 : (fib i3).card = 3 := by
    rw [h5a', h5b'] at hsum_all
    have hge := hge3 i3
    omega
  have hdom2_3 : ∀ v ∈ fib i3, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib i3) hi3_3 (hzF i3) (hclosed i3) v hv
  -- good vertices g1, g2 of the two size-5 fibers
  have h5a_nonempty : (fib i5a).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib i5a).card)
  obtain ⟨x1, hx1⟩ := h5a_nonempty
  obtain ⟨g1, hg1, b1, hb1, hg1b1⟩ := delZ_s4_exists_edge_leaving G hConn (fib i5a) hx1 (hzF i5a)
  have hgood_g1 : G.Adj g1 s1 ∨ G.Adj g1 s2 ∨ G.Adj g1 z := by
    have hc := hclosed i5a g1 hg1 b1 hg1b1
    rcases hc with hF | hS | hz
    · exact False.elim (hb1 hF)
    · rw [hS_eq] at hS
      rcases Finset.mem_insert.mp hS with h1 | h2
      · exact Or.inl (h1 ▸ hg1b1)
      · have h2' : b1 = s2 := Finset.mem_singleton.mp h2
        exact Or.inr (Or.inl (h2' ▸ hg1b1))
    · exact Or.inr (Or.inr (hz ▸ hg1b1))
  have h5b_nonempty : (fib i5b).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib i5b).card)
  obtain ⟨x2, hx2⟩ := h5b_nonempty
  obtain ⟨g2, hg2, b2, hb2, hg2b2⟩ := delZ_s4_exists_edge_leaving G hConn (fib i5b) hx2 (hzF i5b)
  have hgood_g2 : G.Adj g2 s1 ∨ G.Adj g2 s2 ∨ G.Adj g2 z := by
    have hc := hclosed i5b g2 hg2 b2 hg2b2
    rcases hc with hF | hS | hz
    · exact False.elim (hb2 hF)
    · rw [hS_eq] at hS
      rcases Finset.mem_insert.mp hS with h1 | h2
      · exact Or.inl (h1 ▸ hg2b2)
      · have h2' : b2 = s2 := Finset.mem_singleton.mp h2
        exact Or.inr (Or.inl (h2' ▸ hg2b2))
    · exact Or.inr (Or.inr (hz ▸ hg2b2))
  obtain ⟨w, hzw, hw⟩ := hz_good
  let D : Finset V := insert g2 (insert g1 (insert s2 (insert s1 (insert w ({z} : Finset V)))))
  have hD_card : D.card ≤ 8 := by
    dsimp only [D]
    have c1 := card_insert_le g2 (insert g1 (insert s2 (insert s1 (insert w ({z} : Finset V)))))
    have c2 := card_insert_le g1 (insert s2 (insert s1 (insert w ({z} : Finset V))))
    have c3 := card_insert_le s2 (insert s1 (insert w ({z} : Finset V)))
    have c4 := card_insert_le s1 (insert w ({z} : Finset V))
    have c5 := card_insert_le w ({z} : Finset V)
    rw [card_singleton] at c5; omega
  have hD_conn : IsConnectedSet G D := by
    have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
    have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzw.symm
    have hbase : IsConnectedSet G (insert s2 (insert s1 (insert w ({z} : Finset V)))) := by
      rcases hw with hw1 | hw2
      · have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hw1.symm
        exact isConnectedSet_insert_of_adj G h2 (mem_insert_self s1 (insert w ({z} : Finset V))) hs12.symm
      · have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hw2.symm
        have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self s2 (insert w ({z} : Finset V))) hs12
        rw [Finset.insert_comm s1 s2 (insert w ({z} : Finset V))] at h3
        exact h3
    rcases hgood_g1 with hg1s1 | hg1s2 | hg1z
    · have h4 := isConnectedSet_insert_of_adj G hbase (mem_insert_of_mem (mem_insert_self s1 (insert w ({z} : Finset V)))) hg1s1
      rcases hgood_g2 with hg2s1 | hg2s2 | hg2z
      · exact isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 (insert w ({z} : Finset V))))) hg2s1
      · exact isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_self s2 (insert s1 (insert w ({z} : Finset V))))) hg2s2
      · exact isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))))) hg2z
    · have h4 := isConnectedSet_insert_of_adj G hbase (mem_insert_self s2 (insert s1 (insert w ({z} : Finset V)))) hg1s2
      rcases hgood_g2 with hg2s1 | hg2s2 | hg2z
      · exact isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 (insert w ({z} : Finset V))))) hg2s1
      · exact isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_self s2 (insert s1 (insert w ({z} : Finset V))))) hg2s2
      · exact isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))))) hg2z
    · have h4 := isConnectedSet_insert_of_adj G hbase (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z)))) hg1z
      rcases hgood_g2 with hg2s1 | hg2s2 | hg2z
      · exact isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 (insert w ({z} : Finset V))))) hg2s1
      · exact isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_self s2 (insert s1 (insert w ({z} : Finset V))))) hg2s2
      · exact isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))))) hg2z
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
          · by_cases hvg1 : v = g1
            · exact ⟨g1, by simp [D], by rw [hvg1]; exact mem_insert_self g1 (G.neighborFinset g1)⟩
            · by_cases hvg2 : v = g2
              · exact ⟨g2, by simp [D], by rw [hvg2]; exact mem_insert_self g2 (G.neighborFinset g2)⟩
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
                by_cases ht3 : t = i3
                · rcases hdom2_3 v (ht3 ▸ hvt) with hvs1 | hvs2
                  · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                  · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                · by_cases ht5a : t = i5a
                  · have hvi5 : v ∈ fib i5a := ht5a ▸ hvt
                    have hdom : G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v g1 := by
                      by_contra hmiss; push Not at hmiss
                      have hvg' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib i5a) hi5a_le5 (hzF i5a) (hclosed i5a) v g1 hvi5 hg1 hvg1 hmiss.2.1 hmiss.2.2.1 hmiss.1
                      exact hmiss.2.2.2 hvg'
                    rcases hdom with hvz' | hvs1 | hvs2 | hvg'
                    · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                    · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                    · exact ⟨g1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g1).mpr hvg')⟩
                  · have ht5b : t = i5b := by
                      by_contra ht5b'
                      have hdist : t.val ≠ i3.val ∧ t.val ≠ i5a.val ∧ t.val ≠ i5b.val := by
                        constructor
                        · intro h; exact ht3 (Fin.eq_of_val_eq h)
                        constructor
                        · intro h; exact ht5a (Fin.eq_of_val_eq h)
                        · intro h; exact ht5b' (Fin.eq_of_val_eq h)
                      omega
                    have hvi5 : v ∈ fib i5b := ht5b ▸ hvt
                    have hdom : G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v g2 := by
                      by_contra hmiss; push Not at hmiss
                      have hvg' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib i5b) hi5b_le5 (hzF i5b) (hclosed i5b) v g2 hvi5 hg2 hvg2 hmiss.2.1 hmiss.2.2.1 hmiss.1
                      exact hmiss.2.2.2 hvg'
                    rcases hdom with hvz' | hvs1 | hvs2 | hvg'
                    · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                    · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                    · exact ⟨g2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g2).mpr hvg')⟩
  exact hcds D (by omega) hD_conn hD_dom

/-- Bridge CDS for the `(3,5,5)` no-good-neighbor cases: `istar` (size 5) carries a `z`-neighbor
`u` and a vertex `g ~ s₁ ∨ g ~ s₂`; the other size-5 fiber is dominated by a good `gother`. If
`u ~ g`, `D = {z,u,g,gother,s₁,s₂}` (size 6); otherwise a connector `x` (`u ~ x`, `x ~ s₁/s₂/g`)
gives `D = {z,u,x,g,gother,s₁,s₂}` (size 7 ≤ 8). -/
private lemma delZ_s4_k2_n16_355_nogood_bridge (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn16 : Fintype.card V = 16)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V))
    (hs12 : G.Adj s1 s2)
    (hz_nogood : ∀ w : V, G.Adj z w → ¬ (G.Adj w s1 ∨ G.Adj w s2))
    (i3 istar iother : Fin 3)
    (h3 : (delZ_s4_cutFiber z S f i3).card = 3)
    (hstar : (delZ_s4_cutFiber z S f istar).card = 5)
    (hother : (delZ_s4_cutFiber z S f iother).card = 5)
    (hstar_ne_other : istar ≠ iother)
    (hdom3 : ∀ v ∈ delZ_s4_cutFiber z S f i3, G.Adj v s1 ∨ G.Adj v s2)
    (u g gother : V)
    (hustar : u ∈ delZ_s4_cutFiber z S f istar) (hzu : G.Adj z u)
    (hgstar : g ∈ delZ_s4_cutFiber z S f istar) (hggood : G.Adj g s1 ∨ G.Adj g s2)
    (hgother : gother ∈ delZ_s4_cutFiber z S f iother)
    (hgood_other : G.Adj gother s1 ∨ G.Adj gother s2 ∨ G.Adj gother z) : False := by
  classical
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hsum : ∑ i : Fin 3, (fib i).card = 13 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h13 : Fintype.card V - 1 - S.card = 13 := by omega
    simpa [fib] using h.trans h13
  have hcds : ∀ (D : Finset V), D.card ≤ 8 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hs2F : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S
  have h3' : (fib i3).card = 3 := by simpa [fib] using h3
  have hstar' : (fib istar).card = 5 := by simpa [fib] using hstar
  have hother' : (fib iother).card = 5 := by simpa [fib] using hother
  have hstar_le5 : (fib istar).card ≤ 5 := by omega
  have hother_le5 : (fib iother).card ≤ 5 := by omega
  have hstar_ne_i3 : istar ≠ i3 := fun h => by
    have : (fib i3).card = 5 := h.symm ▸ hstar'
    rw [h3'] at this; omega
  have hiother_ne_i3 : iother ≠ i3 := fun h => by
    have : (fib i3).card = 5 := h.symm ▸ hother'
    rw [h3'] at this; omega
  have huz : u ≠ z := hzu.ne.symm
  have hu_bad : ¬ G.Adj u s1 ∧ ¬ G.Adj u s2 := by simpa [not_or] using hz_nogood u hzu
  have hdomstar : ∀ v ∈ fib istar, G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v g := fun v hv => by
    by_cases hvg : v = g
    · rw [hvg]
      rcases hggood with h1 | h2
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
    · by_cases hgood : G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2
      · exact hgood.elim (fun hz => Or.inl hz) (fun h => h.elim (fun h1 => Or.inr (Or.inl h1)) (fun h2 => Or.inr (Or.inr (Or.inl h2))))
      · push_neg at hgood
        have hvg' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib istar) hstar_le5 (hzF istar) (hclosed istar) v g hv hgstar hvg hgood.2.1 hgood.2.2 hgood.1
        exact Or.inr (Or.inr (Or.inr hvg'))
  have hdomother : ∀ v ∈ fib iother, G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v gother := fun v hv => by
    by_cases hvg : v = gother
    · rw [hvg]
      rcases hgood_other with h1 | h2 | hz
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inl hz
    · by_cases hgood : G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2
      · exact hgood.elim (fun hz => Or.inl hz) (fun h => h.elim (fun h1 => Or.inr (Or.inl h1)) (fun h2 => Or.inr (Or.inr (Or.inl h2))))
      · push_neg at hgood
        have hvg' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib iother) hother_le5 (hzF iother) (hclosed iother) v gother hv hgother hvg hgood.2.1 hgood.2.2 hgood.1
        exact Or.inr (Or.inr (Or.inr hvg'))
  by_cases hug : G.Adj u g
  · let D : Finset V := insert gother (insert s2 (insert s1 (insert g (insert u ({z} : Finset V)))))
    have hD_card : D.card ≤ 8 := by
      dsimp only [D]
      have c1 := card_insert_le gother (insert s2 (insert s1 (insert g (insert u ({z} : Finset V)))))
      have c2 := card_insert_le s2 (insert s1 (insert g (insert u ({z} : Finset V))))
      have c3 := card_insert_le s1 (insert g (insert u ({z} : Finset V)))
      have c4 := card_insert_le g (insert u ({z} : Finset V))
      have c5 := card_insert_le u ({z} : Finset V)
      rw [card_singleton] at c5; omega
    have hD_conn : IsConnectedSet G D := by
      have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
      have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzu.symm
      have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self u ({z} : Finset V)) hug.symm
      rcases hggood with hgs1 | hgs2
      · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self g (insert u ({z} : Finset V))) hgs1.symm
        have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self s1 (insert g (insert u ({z} : Finset V)))) hs12.symm
        rcases hgood_other with hgs1' | hgs2' | hgz'
        · exact isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_self s1 (insert g (insert u ({z} : Finset V))))) hgs1'
        · exact isConnectedSet_insert_of_adj G h4 (mem_insert_self s2 (insert s1 (insert g (insert u ({z} : Finset V))))) hgs2'
        · exact isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))))) hgz'
      · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self g (insert u ({z} : Finset V))) hgs2.symm
        have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self s2 (insert g (insert u ({z} : Finset V)))) hs12
        rw [Finset.insert_comm s1 s2 (insert g (insert u ({z} : Finset V)))] at h4
        rcases hgood_other with hgs1' | hgs2' | hgz'
        · exact isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_self s1 (insert g (insert u ({z} : Finset V))))) hgs1'
        · exact isConnectedSet_insert_of_adj G h4 (mem_insert_self s2 (insert s1 (insert g (insert u ({z} : Finset V))))) hgs2'
        · exact isConnectedSet_insert_of_adj G h4 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))))) hgz'
    have hD_dom : IsDomSet G D := by
      intro v
      by_cases hvz : v = z
      · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
      · by_cases hvu : v = u
        · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u (G.neighborFinset u)⟩
        · by_cases hvg : v = g
          · exact ⟨g, by simp [D], by rw [hvg]; exact mem_insert_self g (G.neighborFinset g)⟩
          · by_cases hvg0 : v = gother
            · exact ⟨gother, by simp [D], by rw [hvg0]; exact mem_insert_self gother (G.neighborFinset gother)⟩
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
                  by_cases ht3 : t = i3
                  · rcases hdom3 v (ht3 ▸ hvt) with hvs1 | hvs2
                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                    · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                  · by_cases htstar : t = istar
                    · rcases hdomstar v (htstar ▸ hvt) with hvz' | hvs1 | hvs2 | hvg'
                      · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                      · exact ⟨g, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hvg')⟩
                    · have htother : t = iother := by
                        by_contra htother'
                        have hdist : t.val ≠ i3.val ∧ t.val ≠ istar.val ∧ t.val ≠ iother.val := by
                          constructor
                          · intro h; exact ht3 (Fin.eq_of_val_eq h)
                          constructor
                          · intro h; exact htstar (Fin.eq_of_val_eq h)
                          · intro h; exact htother' (Fin.eq_of_val_eq h)
                        omega
                      rcases hdomother v (htother ▸ hvt) with hvz' | hvs1 | hvs2 | hvg'
                      · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                      · exact ⟨gother, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v gother).mpr hvg')⟩
    exact hcds D (by omega) hD_conn hD_dom
  · -- connector `x`
    have hu_internal : 3 ≤ (G.neighborFinset u ∩ fib istar).card := by
      have hu_deg : 4 ≤ (G.neighborFinset u).card := by
        rw [G.card_neighborFinset_eq_degree]; exact hrest u huz
      have hsub : G.neighborFinset u ⊆ (G.neighborFinset u ∩ fib istar) ∪ ({z} : Finset V) := fun w hw => by
        have hadj := (G.mem_neighborFinset u w).mp hw
        have hc := hclosed istar u hustar w hadj
        rcases hc with hF | hS | hz
        · exact mem_union_left _ (mem_inter.mpr ⟨hw, hF⟩)
        · rw [hS_eq] at hS
          rcases Finset.mem_insert.mp hS with h1 | h2
          · exact False.elim (hu_bad.1 (h1 ▸ hadj))
          · have h2' : w = s2 := Finset.mem_singleton.mp h2
            exact False.elim (hu_bad.2 (h2' ▸ hadj))
        · exact mem_union_right _ (by simp [hz])
      have := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_singleton] at this
      omega
    have hex : ∃ x : V, x ∈ fib istar ∧ G.Adj u x ∧ (G.Adj x s1 ∨ G.Adj x s2 ∨ G.Adj x g) := by
      by_contra hno; push_neg at hno
      have h_all_z : ∀ x ∈ fib istar, G.Adj u x → G.Adj x z := fun x hx hux => by
        have hb := hno x hx hux
        by_cases hxz : G.Adj x z
        · exact hxz
        · have hxg_ne : x ≠ g := fun h => hug (h ▸ hux)
          have hxg' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib istar) hstar_le5 (hzF istar) (hclosed istar) x g hx hgstar hxg_ne hb.1 hb.2.1 hxz
          exact False.elim (hb.2.2 hxg')
      have hzdeg : 4 ≤ (G.neighborFinset z).card := by
        have hsub : insert u (G.neighborFinset u ∩ fib istar) ⊆ G.neighborFinset z := fun w hw => by
          rw [mem_insert] at hw
          rcases hw with hwu | hwint
          · exact hwu ▸ (G.mem_neighborFinset z u).mpr hzu
          · exact (G.mem_neighborFinset z w).mpr (h_all_z w (mem_inter.mp hwint).2 ((G.mem_neighborFinset u w).mp (mem_inter.mp hwint).1)).symm
        have hun : u ∉ G.neighborFinset u ∩ fib istar := fun h => G.irrefl ((G.mem_neighborFinset u u).mp (mem_inter.mp h).1)
        have hcard : 4 ≤ (insert u (G.neighborFinset u ∩ fib istar)).card := by
          rw [card_insert_of_notMem hun]
          omega
        exact hcard.trans (card_le_card hsub)
      rw [G.card_neighborFinset_eq_degree] at hzdeg
      omega
    obtain ⟨x, hxstar, hux, hxgood⟩ := hex
    let D : Finset V := insert gother (insert g (insert s2 (insert s1 (insert x (insert u ({z} : Finset V))))))
    have hD_card : D.card ≤ 8 := by
      dsimp only [D]
      have c1 := card_insert_le gother (insert g (insert s2 (insert s1 (insert x (insert u ({z} : Finset V))))))
      have c2 := card_insert_le g (insert s2 (insert s1 (insert x (insert u ({z} : Finset V)))))
      have c3 := card_insert_le s2 (insert s1 (insert x (insert u ({z} : Finset V))))
      have c4 := card_insert_le s1 (insert x (insert u ({z} : Finset V)))
      have c5 := card_insert_le x (insert u ({z} : Finset V))
      have c6 := card_insert_le u ({z} : Finset V)
      rw [card_singleton] at c6; omega
    have hD_conn : IsConnectedSet G D := by
      have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
      have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzu.symm
      have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self u ({z} : Finset V)) hux.symm
      have hbase : IsConnectedSet G (insert g (insert s2 (insert s1 (insert x (insert u ({z} : Finset V)))))) := by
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
      rcases hgood_other with hgs1' | hgs2' | hgz'
      · exact isConnectedSet_insert_of_adj G hbase (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 (insert x (insert u ({z} : Finset V)))))) hgs1'
      · exact isConnectedSet_insert_of_adj G hbase (mem_insert_of_mem (mem_insert_self s2 (insert s1 (insert x (insert u ({z} : Finset V)))))) hgs2'
      · exact isConnectedSet_insert_of_adj G hbase (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z)))))) hgz'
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
            · by_cases hvg0 : v = gother
              · exact ⟨gother, by simp [D], by rw [hvg0]; exact mem_insert_self gother (G.neighborFinset gother)⟩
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
                    by_cases ht3 : t = i3
                    · rcases hdom3 v (ht3 ▸ hvt) with hvs1 | hvs2
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                    · by_cases htstar : t = istar
                      · rcases hdomstar v (htstar ▸ hvt) with hvz' | hvs1 | hvs2 | hvg'
                        · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                        · exact ⟨g, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hvg')⟩
                      · have htother : t = iother := by
                          by_contra htother'
                          have hdist : t.val ≠ i3.val ∧ t.val ≠ istar.val ∧ t.val ≠ iother.val := by
                            constructor
                            · intro h; exact ht3 (Fin.eq_of_val_eq h)
                            constructor
                            · intro h; exact htstar (Fin.eq_of_val_eq h)
                            · intro h; exact htother' (Fin.eq_of_val_eq h)
                          omega
                        rcases hdomother v (htother ▸ hvt) with hvz' | hvs1 | hvs2 | hvg'
                        · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                        · exact ⟨gother, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v gother).mpr hvg')⟩
    exact hcds D (by omega) hD_conn hD_dom

/-- `k = 2`, `n = 16`, multiset `(3,5,5)`, `s₁ ~ s₂` with no good neighbor of `z`. All
`z`-neighbors lie in the two size-5 fibers (the size-3 fiber forces `~s₁∨~s₂`); a closed-set
argument gives a vertex `g ~ s₁ ∨ g ~ s₂` in one size-5 fiber and a `z`-neighbor `u` in that
same fiber, so `delZ_s4_k2_n16_355_nogood_bridge` applies. -/
theorem delZ_s4_k2_n16_355_s12_nogood_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn16 : Fintype.card V = 16)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hge3 : ∀ i : Fin 3, 3 ≤ (delZ_s4_cutFiber z S f i).card)
    (htwo5 : ∃ i j : Fin 3, i ≠ j ∧ (delZ_s4_cutFiber z S f i).card = 5 ∧ (delZ_s4_cutFiber z S f j).card = 5)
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
  have hsum : ∑ i : Fin 3, (fib i).card = 13 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h13 : Fintype.card V - 1 - S.card = 13 := by omega
    simpa [fib] using h.trans h13
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hs2F : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S
  obtain ⟨i5a, i5b, hi5a_ne, h5a, h5b⟩ := htwo5
  have h5a' : (fib i5a).card = 5 := by simpa [fib] using h5a
  have h5b' : (fib i5b).card = 5 := by simpa [fib] using h5b
  have hi5a_mem : i5a ∈ Finset.univ.erase i5b := Finset.mem_erase.mpr ⟨hi5a_ne, mem_univ i5a⟩
  have herase_i3 : ((Finset.univ.erase i5b).erase i5a).card = 1 := by
    rw [Finset.card_erase_of_mem hi5a_mem, Finset.card_erase_of_mem (mem_univ i5b), card_univ, Fintype.card_fin]
  obtain ⟨i3, hi3_eq⟩ := Finset.card_eq_one.mp herase_i3
  have hi3_mem : i3 ∈ (Finset.univ.erase i5b).erase i5a := by rw [hi3_eq]; exact mem_singleton_self i3
  have hi3_ne_i5a : i3 ≠ i5a := (Finset.mem_erase.mp hi3_mem).1
  have hi3_ne_i5b : i3 ≠ i5b := (Finset.mem_erase.mp (Finset.mem_erase.mp hi3_mem).2).1
  have hsum_all : (fib i5a).card + (fib i5b).card + (fib i3).card = 13 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i5b)
    rw [hsum] at h1
    have h2 := Finset.add_sum_erase (Finset.univ.erase i5b) (fun t => (fib t).card) hi5a_mem
    rw [hi3_eq] at h2
    have h3 : ∑ t ∈ ({i3} : Finset (Fin 3)), (fib t).card = (fib i3).card := by simp
    rw [h3] at h2
    omega
  have hi3_3 : (fib i3).card = 3 := by
    rw [h5a', h5b'] at hsum_all
    have hge := hge3 i3
    omega
  have hdom3 : ∀ v ∈ fib i3, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib i3) hi3_3 (hzF i3) (hclosed i3) v hv
  have hz_nbr : ∀ w : V, G.Adj z w → w ∈ fib i5a ∨ w ∈ fib i5b := fun w hzw => by
    have hw_bad : ¬ G.Adj w s1 ∧ ¬ G.Adj w s2 := by simpa [not_or] using hz_nogood w hzw
    have hwz : w ≠ z := hzw.ne.symm
    have hwS : w ∉ S := by
      intro h; rw [hS_eq] at h
      rcases Finset.mem_insert.mp h with h1 | h2
      · exact hz_notS (Or.inl (h1 ▸ hzw))
      · have h2' : w = s2 := Finset.mem_singleton.mp h2
        exact hz_notS (Or.inr (h2' ▸ hzw))
    let iw : Fin 3 := f ⟨w, ⟨hwz, hwS⟩⟩
    have hwi : w ∈ fib iw := by
      dsimp only [fib, delZ_s4_cutFiber]; refine mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩
    by_cases h5a' : iw = i5a
    · exact Or.inl (h5a' ▸ hwi)
    · by_cases h5b'' : iw = i5b
      · exact Or.inr (h5b'' ▸ hwi)
      · have hiw_i3 : iw = i3 := by
          by_contra hiw_i3'
          have hdist : iw.val ≠ i3.val ∧ iw.val ≠ i5a.val ∧ iw.val ≠ i5b.val := by
            constructor
            · intro h; exact hiw_i3' (Fin.eq_of_val_eq h)
            constructor
            · intro h; exact h5a' (Fin.eq_of_val_eq h)
            · intro h; exact h5b'' (Fin.eq_of_val_eq h)
          omega
        have h12 := hdom3 w (hiw_i3 ▸ hwi)
        rcases h12 with h1 | h2
        · exact False.elim (hw_bad.1 h1)
        · exact False.elim (hw_bad.2 h2)
  have hz_has_nbr : ∃ w : V, G.Adj z w := by
    obtain ⟨p⟩ := hConn z s1
    cases p with
    | nil => exact absurd rfl hs1z.symm
    | cons hzw _ => exact ⟨_, hzw⟩
  have hgood_union : ∃ g : V, g ∈ fib i5a ∪ fib i5b ∧ (G.Adj g s1 ∨ G.Adj g s2) := by
    by_contra hno'; push_neg at hno'
    have hclosed_union : ∀ v ∈ insert z (fib i5a ∪ fib i5b), ∀ w, G.Adj v w → w ∈ insert z (fib i5a ∪ fib i5b) := by
      intro v hv w hadj
      rw [mem_insert] at hv
      rcases hv with hvz | hvF
      · have hw_in : w ∈ fib i5a ∨ w ∈ fib i5b := hz_nbr w (hvz ▸ hadj)
        rcases hw_in with hwa | hwb
        · exact mem_insert_of_mem (mem_union_left _ hwa)
        · exact mem_insert_of_mem (mem_union_right _ hwb)
      · have hvb : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 := hno' v hvF
        rw [mem_union] at hvF
        rcases hvF with hva | hvb'
        · rcases hclosed i5a v hva w hadj with hF | hS | hz
          · exact mem_insert_of_mem (mem_union_left _ hF)
          · rw [hS_eq] at hS
            rcases Finset.mem_insert.mp hS with h1 | h2
            · exact False.elim (hvb.1 (h1 ▸ hadj))
            · have h2' : w = s2 := Finset.mem_singleton.mp h2
              exact False.elim (hvb.2 (h2' ▸ hadj))
          · exact hz ▸ mem_insert_self z (fib i5a ∪ fib i5b)
        · rcases hclosed i5b v hvb' w hadj with hF | hS | hz
          · exact mem_insert_of_mem (mem_union_right _ hF)
          · rw [hS_eq] at hS
            rcases Finset.mem_insert.mp hS with h1 | h2
            · exact False.elim (hvb.1 (h1 ▸ hadj))
            · have h2' : w = s2 := Finset.mem_singleton.mp h2
              exact False.elim (hvb.2 (h2' ▸ hadj))
          · exact hz ▸ mem_insert_self z (fib i5a ∪ fib i5b)
    have hx := delZ_s4_exists_edge_leaving G hConn (insert z (fib i5a ∪ fib i5b))
      (by simp : z ∈ insert z (fib i5a ∪ fib i5b))
      (by simp [hs1z, hs1F i5a, hs1F i5b] : s1 ∉ insert z (fib i5a ∪ fib i5b))
    obtain ⟨a, ha, b', hb', hab'⟩ := hx
    exact hb' (hclosed_union a ha b' hab')
  obtain ⟨g, hg_mem, hggood⟩ := hgood_union
  rw [mem_union] at hg_mem
  rcases hg_mem with hgi5a | hgi5b
  · -- g ∈ i5a
    by_cases hz_i5a : ∃ w : V, G.Adj z w ∧ w ∈ fib i5a
    · obtain ⟨u, hzu, hui5a⟩ := hz_i5a
      have hgood_i5b : ∃ g2 ∈ fib i5b, G.Adj g2 s1 ∨ G.Adj g2 s2 ∨ G.Adj g2 z := by
        by_contra hno''; push_neg at hno''
        have hclosed_i5b : ∀ v ∈ fib i5b, ∀ w, G.Adj v w → w ∈ fib i5b := by
          intro v hv w hadj
          have hvb : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 ∧ ¬ G.Adj v z := hno'' v hv
          have hc := hclosed i5b v hv w hadj
          rcases hc with hF | hS | hz
          · exact hF
          · rw [hS_eq] at hS
            rcases Finset.mem_insert.mp hS with h1 | h2
            · exact False.elim (hvb.1 (h1 ▸ hadj))
            · have h2' : w = s2 := Finset.mem_singleton.mp h2
              exact False.elim (hvb.2.1 (h2' ▸ hadj))
          · exact False.elim (hvb.2.2 (hz ▸ hadj))
        have hnb : (fib i5b).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib i5b).card)
        obtain ⟨x, hx⟩ := hnb
        have hx' := delZ_s4_exists_edge_leaving G hConn (fib i5b) hx (hzF i5b)
        obtain ⟨a', ha', b'', hb'', hab''⟩ := hx'
        exact hb'' (hclosed_i5b a' ha' b'' hab'')
      obtain ⟨g2, hg2, hg2good⟩ := hgood_i5b
      exact delZ_s4_k2_n16_355_nogood_bridge G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno s1 s2 hS_eq hs12 hz_nogood i3 i5a i5b hi3_3 h5a' h5b' hi5a_ne hdom3 u g g2 hui5a hzu hgi5a hggood hg2 hg2good
    · -- no z-neighbor in i5a: bridge through i5b
      have hgood_i5b' : ∃ g2 ∈ fib i5b, G.Adj g2 s1 ∨ G.Adj g2 s2 := by
        by_contra hno''; push_neg at hno''
        have hclosed_i5b : ∀ v ∈ insert z (fib i5b), ∀ w, G.Adj v w → w ∈ insert z (fib i5b) := by
          intro v hv w hadj
          rw [mem_insert] at hv
          rcases hv with hvz | hvF
          · have hw_in : w ∈ fib i5a ∨ w ∈ fib i5b := hz_nbr w (hvz ▸ hadj)
            rcases hw_in with hwa | hwb
            · exact False.elim (hz_i5a ⟨w, hvz ▸ hadj, hwa⟩)
            · exact mem_insert_of_mem hwb
          · have hvb : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 := hno'' v hvF
            have hc := hclosed i5b v hvF w hadj
            rcases hc with hF | hS | hz
            · exact mem_insert_of_mem hF
            · rw [hS_eq] at hS
              rcases Finset.mem_insert.mp hS with h1 | h2
              · exact False.elim (hvb.1 (h1 ▸ hadj))
              · have h2' : w = s2 := Finset.mem_singleton.mp h2
                exact False.elim (hvb.2 (h2' ▸ hadj))
            · exact hz ▸ mem_insert_self z (fib i5b)
        have hx := delZ_s4_exists_edge_leaving G hConn (insert z (fib i5b))
          (by simp : z ∈ insert z (fib i5b))
          (by simp [hs1z, hs1F i5b] : s1 ∉ insert z (fib i5b))
        obtain ⟨a', ha', b'', hb'', hab''⟩ := hx
        exact hb'' (hclosed_i5b a' ha' b'' hab'')
      obtain ⟨g2, hg2, hg2good⟩ := hgood_i5b'
      obtain ⟨u, hzu⟩ := hz_has_nbr
      have hui5b : u ∈ fib i5b := by
        have hw_in : u ∈ fib i5a ∨ u ∈ fib i5b := hz_nbr u hzu
        rcases hw_in with hwa | hwb
        · exact False.elim (hz_i5a ⟨u, hzu, hwa⟩)
        · exact hwb
      exact delZ_s4_k2_n16_355_nogood_bridge G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno s1 s2 hS_eq hs12 hz_nogood i3 i5b i5a hi3_3 h5b' h5a' hi5a_ne.symm hdom3 u g2 g hui5b hzu hg2 hg2good hgi5a (hggood.elim (fun h1 => Or.inl h1) (fun h2 => Or.inr (Or.inl h2)))
  · -- g ∈ i5b
    by_cases hz_i5b : ∃ w : V, G.Adj z w ∧ w ∈ fib i5b
    · obtain ⟨u, hzu, hui5b⟩ := hz_i5b
      have hgood_i5a : ∃ g1 ∈ fib i5a, G.Adj g1 s1 ∨ G.Adj g1 s2 ∨ G.Adj g1 z := by
        by_contra hno''; push_neg at hno''
        have hclosed_i5a : ∀ v ∈ fib i5a, ∀ w, G.Adj v w → w ∈ fib i5a := by
          intro v hv w hadj
          have hvb : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 ∧ ¬ G.Adj v z := hno'' v hv
          have hc := hclosed i5a v hv w hadj
          rcases hc with hF | hS | hz
          · exact hF
          · rw [hS_eq] at hS
            rcases Finset.mem_insert.mp hS with h1 | h2
            · exact False.elim (hvb.1 (h1 ▸ hadj))
            · have h2' : w = s2 := Finset.mem_singleton.mp h2
              exact False.elim (hvb.2.1 (h2' ▸ hadj))
          · exact False.elim (hvb.2.2 (hz ▸ hadj))
        have hna : (fib i5a).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib i5a).card)
        obtain ⟨x, hx⟩ := hna
        have hx' := delZ_s4_exists_edge_leaving G hConn (fib i5a) hx (hzF i5a)
        obtain ⟨a', ha', b'', hb'', hab''⟩ := hx'
        exact hb'' (hclosed_i5a a' ha' b'' hab'')
      obtain ⟨g1, hg1, hg1good⟩ := hgood_i5a
      exact delZ_s4_k2_n16_355_nogood_bridge G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno s1 s2 hS_eq hs12 hz_nogood i3 i5b i5a hi3_3 h5b' h5a' hi5a_ne.symm hdom3 u g g1 hui5b hzu hgi5b hggood hg1 hg1good
    · -- no z-neighbor in i5b: bridge through i5a
      have hgood_i5a' : ∃ g1 ∈ fib i5a, G.Adj g1 s1 ∨ G.Adj g1 s2 := by
        by_contra hno''; push_neg at hno''
        have hclosed_i5a : ∀ v ∈ insert z (fib i5a), ∀ w, G.Adj v w → w ∈ insert z (fib i5a) := by
          intro v hv w hadj
          rw [mem_insert] at hv
          rcases hv with hvz | hvF
          · have hw_in : w ∈ fib i5a ∨ w ∈ fib i5b := hz_nbr w (hvz ▸ hadj)
            rcases hw_in with hwa | hwb
            · exact mem_insert_of_mem hwa
            · exact False.elim (hz_i5b ⟨w, hvz ▸ hadj, hwb⟩)
          · have hvb : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 := hno'' v hvF
            have hc := hclosed i5a v hvF w hadj
            rcases hc with hF | hS | hz
            · exact mem_insert_of_mem hF
            · rw [hS_eq] at hS
              rcases Finset.mem_insert.mp hS with h1 | h2
              · exact False.elim (hvb.1 (h1 ▸ hadj))
              · have h2' : w = s2 := Finset.mem_singleton.mp h2
                exact False.elim (hvb.2 (h2' ▸ hadj))
            · exact hz ▸ mem_insert_self z (fib i5a)
        have hx := delZ_s4_exists_edge_leaving G hConn (insert z (fib i5a))
          (by simp : z ∈ insert z (fib i5a))
          (by simp [hs1z, hs1F i5a] : s1 ∉ insert z (fib i5a))
        obtain ⟨a', ha', b'', hb'', hab''⟩ := hx
        exact hb'' (hclosed_i5a a' ha' b'' hab'')
      obtain ⟨g1, hg1, hg1good⟩ := hgood_i5a'
      obtain ⟨u, hzu⟩ := hz_has_nbr
      have hui5a : u ∈ fib i5a := by
        have hw_in : u ∈ fib i5a ∨ u ∈ fib i5b := hz_nbr u hzu
        rcases hw_in with hwa | hwb
        · exact hwa
        · exact False.elim (hz_i5b ⟨u, hzu, hwb⟩)
      exact delZ_s4_k2_n16_355_nogood_bridge G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno s1 s2 hS_eq hs12 hz_nogood i3 i5a i5b hi3_3 h5a' h5b' hi5a_ne hdom3 u g1 g hui5a hzu hg1 hg1good hgi5b (hggood.elim (fun h1 => Or.inl h1) (fun h2 => Or.inr (Or.inl h2)))

/-- In a size-5 fiber, a `~s₁` vertex `w` and a `~s₂` vertex `a` (no double vertex, `z` has no
fiber neighbor) are either adjacent or share a common fiber-neighbor `b`: each misses at most
one fiber-mate (`deg ≥ 4` with one outside neighbor), so when non-adjacent their internal
neighborhoods both equal `F \ {w, a}` (3 vertices). -/
lemma delZ_s4_size5_dist2 (G : SimpleGraph V) [DecidableRel G.Adj]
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

/-- `(3,5,5) ¬s₁~s₂` finder: double vertex, or mixed size-3 bridge, or single-type size-3 with a
size-5 `w~s₁`/`a~s₂` bridge (adjacent or sharing a common neighbor `b`). -/
lemma delZ_s4_k2_n16_355_nots12_finder (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn16 : Fintype.card V = 16)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V))
    (hns12 : ¬ G.Adj s1 s2)
    (i3 i5a i5b : Fin 3)
    (h3 : (delZ_s4_cutFiber z S f i3).card = 3)
    (h5a : (delZ_s4_cutFiber z S f i5a).card = 5)
    (h5b : (delZ_s4_cutFiber z S f i5b).card = 5)
    (hi5a_ne : i5a ≠ i5b)
    (hdom3 : ∀ v ∈ delZ_s4_cutFiber z S f i3, G.Adj v s1 ∨ G.Adj v s2) :
    (∃ d : V, G.Adj d s1 ∧ G.Adj d s2) ∨
    (∃ v1 v2 : V, v1 ∈ delZ_s4_cutFiber z S f i3 ∧ v2 ∈ delZ_s4_cutFiber z S f i3 ∧
      G.Adj v1 s1 ∧ G.Adj v2 s2 ∧ G.Adj v1 z ∧ G.Adj v2 z) ∨
    (∃ i : Fin 3, ∃ v w a : V, (i = i5a ∨ i = i5b) ∧ v ∈ delZ_s4_cutFiber z S f i3 ∧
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
  have h5a' : (fib i5a).card = 5 := by simpa [fib] using h5a
  have h5b' : (fib i5b).card = 5 := by simpa [fib] using h5b
  have hi3_ne_i5a : i3 ≠ i5a := fun h => by
    have : (fib i3).card = 5 := h.symm ▸ h5a'
    rw [h3'] at this; omega
  have hi3_ne_i5b : i3 ≠ i5b := fun h => by
    have : (fib i3).card = 5 := h.symm ▸ h5b'
    rw [h3'] at this; omega
  have hnonempty_i3 : (fib i3).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib i3).card)
  by_cases hdouble : ∃ d : V, G.Adj d s1 ∧ G.Adj d s2
  · exact Or.inl hdouble
  · push_neg at hdouble
    have hi3_z : ∀ v ∈ fib i3, G.Adj v z := fun v hv => by
      have h12 := hdom3 v hv
      rcases h12 with h1 | h2
      · have hn2 : ¬ G.Adj v s2 := fun h2' => hdouble v h1 h2'
        exact delZ_s4_single_z3 G z hrest s1 s2 S hS_eq (fib i3) h3' (hzF i3) (hclosed i3) v hv h1 hn2
      · have hn1 : ¬ G.Adj v s1 := fun h1 => hdouble v h1 h2
        exact delZ_s4_single_z3' G z hrest s1 s2 S hS_eq (fib i3) h3' (hzF i3) (hclosed i3) v hv h2 hn1
    by_cases hmixed : (∃ v1 ∈ fib i3, G.Adj v1 s1) ∧ (∃ v2 ∈ fib i3, G.Adj v2 s2)
    · obtain ⟨⟨v1, hv1, h1⟩, ⟨v2, hv2, h2⟩⟩ := hmixed
      exact Or.inr (Or.inl ⟨v1, v2, hv1, hv2, h1, h2, hi3_z v1 hv1, hi3_z v2 hv2⟩)
    · have hsome : (∃ v ∈ fib i3, G.Adj v s1) ∨ (∃ v ∈ fib i3, G.Adj v s2) := by
        obtain ⟨v, hv⟩ := hnonempty_i3
        have h12 := hdom3 v hv
        rcases h12 with h1 | h2
        · exact Or.inl ⟨v, hv, h1⟩
        · exact Or.inr ⟨v, hv, h2⟩
      have hsingle_dir : ∀ (s1 s2 : V) (hS_eq' : S = ({s1, s2} : Finset V)) (hns12' : ¬ G.Adj s1 s2)
          (hdouble' : ∀ d : V, G.Adj d s1 → ¬ G.Adj d s2)
          (hsome_s1 : ∃ v ∈ fib i3, G.Adj v s1) (hno_s2 : ∀ v ∈ fib i3, ¬ G.Adj v s2),
          ∃ i : Fin 3, ∃ v w a : V, (i = i5a ∨ i = i5b) ∧ v ∈ fib i3 ∧ w ∈ fib i ∧ a ∈ fib i ∧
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
        have hz_n5 : ∀ x ∈ fib i5a ∪ fib i5b, ¬ G.Adj z x := fun x hx5 hzx => by
          have hx_not_i3 : x ∉ fib i3 := by
            rw [Finset.mem_union] at hx5
            rcases hx5 with hx5a | hx5b
            · exact Finset.disjoint_left.mp (hfib_disj i5a i3 hi3_ne_i5a.symm) hx5a
            · exact Finset.disjoint_left.mp (hfib_disj i5b i3 hi3_ne_i5b.symm) hx5b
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
        have hs1_sub : G.neighborFinset s1 ⊆ fib i3 ∪ (fib i5a ∪ fib i5b) := fun x hx => by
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
              · by_cases ht5a : t = i5a
                · exact mem_union_right _ (mem_union_left _ (ht5a ▸ hxt))
                · have ht5b : t = i5b := by
                    by_contra ht5b'
                    have hdist : t.val ≠ i3.val ∧ t.val ≠ i5a.val ∧ t.val ≠ i5b.val := by
                      constructor
                      · intro h; exact ht3 (Fin.eq_of_val_eq h)
                      constructor
                      · intro h; exact ht5a (Fin.eq_of_val_eq h)
                      · intro h; exact ht5b' (Fin.eq_of_val_eq h)
                    omega
                  exact mem_union_right _ (mem_union_right _ (ht5b ▸ hxt))
        have hw_exists : ∃ w ∈ fib i5a ∪ fib i5b, G.Adj s1 w := by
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
        have hs2_sub : G.neighborFinset s2 ⊆ fib i5a ∪ fib i5b := fun x hx => by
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
              · by_cases ht5a : t = i5a
                · exact mem_union_left _ (ht5a ▸ hxt)
                · have ht5b : t = i5b := by
                    by_contra ht5b'
                    have hdist : t.val ≠ i3.val ∧ t.val ≠ i5a.val ∧ t.val ≠ i5b.val := by
                      constructor
                      · intro h; exact ht3 (Fin.eq_of_val_eq h)
                      constructor
                      · intro h; exact ht5a (Fin.eq_of_val_eq h)
                      · intro h; exact ht5b' (Fin.eq_of_val_eq h)
                    omega
                  exact mem_union_right _ (ht5b ▸ hxt)
        have has2_exists : ∃ a ∈ fib i5a ∪ fib i5b, G.Adj a s2 := by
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
              · by_cases ht5a : t = i5a
                · exact False.elim (hz_n5 y (mem_union_left _ (ht5a ▸ hyt)) hzy)
                · have ht5b : t = i5b := by
                    by_contra ht5b'
                    have hdist : t.val ≠ i3.val ∧ t.val ≠ i5a.val ∧ t.val ≠ i5b.val := by
                      constructor
                      · intro h; exact ht3 (Fin.eq_of_val_eq h)
                      constructor
                      · intro h; exact ht5a (Fin.eq_of_val_eq h)
                      · intro h; exact ht5b' (Fin.eq_of_val_eq h)
                    omega
                  exact False.elim (hz_n5 y (mem_union_right _ (ht5b ▸ hyt)) hzy)
        have hboth_fiber : ∃ i : Fin 3, (i = i5a ∨ i = i5b) ∧ (∃ w ∈ fib i, G.Adj w s1) ∧ (∃ a ∈ fib i, G.Adj a s2) := by
          by_contra hnb
          push_neg at hnb
          have hs1_ne_s2' : s1 ≠ s2 := by
            intro h
            have hcard2 : ({s1, s2} : Finset V).card = 2 := hS_eq'.symm ▸ hS2
            rw [h] at hcard2
            simp at hcard2
          rw [Finset.mem_union] at hw5
          rw [Finset.mem_union] at ha5
          rcases hw5 with hw5a | hw5b
          · have hno_s2_i5a : ∀ x ∈ fib i5a, ¬ G.Adj x s2 := fun x hx hxs2 =>
              (hnb i5a (Or.inl rfl)) ⟨w, hw5a, hws1.symm⟩ x hx hxs2
            rcases ha5 with ha5a | ha5b
            · exact False.elim ((hnb i5a (Or.inl rfl)) ⟨w, hw5a, hws1.symm⟩ a ha5a has2)
            · have hno_s1_i5b : ∀ x ∈ fib i5b, ¬ G.Adj x s1 := fun x hx hxs1 =>
                (hnb i5b (Or.inr rfl)) ⟨x, hx, hxs1⟩ a ha5b has2
              have hclosed_A : ∀ x ∈ insert s1 (insert z (fib i3 ∪ fib i5a)), ∀ y, G.Adj x y → y ∈ insert s1 (insert z (fib i3 ∪ fib i5a)) := by
                intro x hxA y hxy
                simp only [Finset.mem_insert, Finset.mem_union] at hxA ⊢
                rcases hxA with hxs1 | hxz | hx3 | hx5a
                · have hy_in : y ∈ fib i3 ∨ y ∈ fib i5a ∨ y ∈ fib i5b := by
                    have h := hs1_sub ((G.mem_neighborFinset s1 y).mpr (hxs1 ▸ hxy))
                    simpa only [Finset.mem_union] using h
                  rcases hy_in with hy3 | hy5a' | hy5b
                  · exact Or.inr (Or.inr (Or.inl hy3))
                  · exact Or.inr (Or.inr (Or.inr hy5a'))
                  · exact False.elim (hno_s1_i5b y hy5b (hxs1 ▸ hxy).symm)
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
                · have hc := hclosed i5a x hx5a y hxy
                  rcases hc with hF | hS | hz'
                  · exact Or.inr (Or.inr (Or.inr hF))
                  · rw [hS_eq'] at hS
                    rcases Finset.mem_insert.mp hS with h1 | h2
                    · exact Or.inl h1
                    · have h2' : y = s2 := Finset.mem_singleton.mp h2
                      exact False.elim (hno_s2_i5a x hx5a (h2' ▸ hxy))
                  · exact Or.inr (Or.inl hz')
              have hs2_not_A : s2 ∉ insert s1 (insert z (fib i3 ∪ fib i5a)) := by
                intro h
                simp only [Finset.mem_insert, Finset.mem_union] at h
                rcases h with hs2s1 | hs2z | hs23 | hs25a
                · exact hs1_ne_s2' hs2s1.symm
                · exact hs2z' hs2z
                · exact hs2F' i3 hs23
                · exact hs2F' i5a hs25a
              have hx := delZ_s4_exists_edge_leaving G hConn (insert s1 (insert z (fib i3 ∪ fib i5a))) (by simp : s1 ∈ insert s1 (insert z (fib i3 ∪ fib i5a))) hs2_not_A
              obtain ⟨p, hp, q, hq, hpq⟩ := hx
              exact hq (hclosed_A p hp q hpq)
          · have hno_s2_i5b : ∀ x ∈ fib i5b, ¬ G.Adj x s2 := fun x hx hxs2 =>
              (hnb i5b (Or.inr rfl)) ⟨w, hw5b, hws1.symm⟩ x hx hxs2
            rcases ha5 with ha5a | ha5b
            · have hno_s1_i5a : ∀ x ∈ fib i5a, ¬ G.Adj x s1 := fun x hx hxs1 =>
                (hnb i5a (Or.inl rfl)) ⟨x, hx, hxs1⟩ a ha5a has2
              have hclosed_B : ∀ x ∈ insert s2 (fib i5a), ∀ y, G.Adj x y → y ∈ insert s2 (fib i5a) := by
                intro x hxB y hxy
                simp only [Finset.mem_insert] at hxB ⊢
                rcases hxB with hxs2 | hx5a
                · have hy_in : y ∈ fib i5a ∨ y ∈ fib i5b := by
                    have h := hs2_sub ((G.mem_neighborFinset s2 y).mpr (hxs2 ▸ hxy))
                    simpa only [Finset.mem_union] using h
                  rcases hy_in with hy5a' | hy5b
                  · exact Or.inr hy5a'
                  · exact False.elim (hno_s2_i5b y hy5b (hxs2 ▸ hxy).symm)
                · have hc := hclosed i5a x hx5a y hxy
                  rcases hc with hF | hS | hz'
                  · exact Or.inr hF
                  · rw [hS_eq'] at hS
                    rcases Finset.mem_insert.mp hS with h1 | h2
                    · have h1' : y = s1 := h1
                      exact False.elim (hno_s1_i5a x hx5a (h1' ▸ hxy))
                    · exact Or.inl (Finset.mem_singleton.mp h2)
                  · exact False.elim (hz_n5 x (mem_union_left _ hx5a) (hz' ▸ hxy).symm)
              have hs1_not_B : s1 ∉ insert s2 (fib i5a) := by
                intro h
                simp only [Finset.mem_insert] at h
                rcases h with hs1s2 | hs15a
                · exact hs1_ne_s2' hs1s2
                · exact hs1F' i5a hs15a
              have hx := delZ_s4_exists_edge_leaving G hConn (insert s2 (fib i5a)) (by simp : s2 ∈ insert s2 (fib i5a)) hs1_not_B
              obtain ⟨p, hp, q, hq, hpq⟩ := hx
              exact hq (hclosed_B p hp q hpq)
            · exact False.elim ((hnb i5b (Or.inr rfl)) ⟨w, hw5b, hws1.symm⟩ a ha5b has2)
        obtain ⟨i, hieq, hw_mem, ha_mem⟩ := hboth_fiber
        obtain ⟨w', hw'i, hw's1⟩ := hw_mem
        obtain ⟨a', ha'i, ha's2⟩ := ha_mem
        have hi5 : (fib i).card = 5 := by
          rcases hieq with hi5a | hi5b
          · rw [hi5a]; exact h5a'
          · rw [hi5b]; exact h5b'
        have hclosed_i : ∀ v ∈ fib i, ∀ x : V, G.Adj v x → x ∈ fib i ∨ x ∈ S ∨ x = z := by
          rcases hieq with hi5a | hi5b
          · intro v hv x hxy
            have hc := hclosed i5a v (hi5a.symm ▸ hv) x hxy
            rcases hc with hF | hS | hz'
            · exact Or.inl (hi5a.symm ▸ hF)
            · exact Or.inr (Or.inl hS)
            · exact Or.inr (Or.inr hz')
          · intro v hv x hxy
            have hc := hclosed i5b v (hi5b.symm ▸ hv) x hxy
            rcases hc with hF | hS | hz'
            · exact Or.inl (hi5b.symm ▸ hF)
            · exact Or.inr (Or.inl hS)
            · exact Or.inr (Or.inr hz')
        have hzn_i : ∀ x ∈ fib i, ¬ G.Adj x z := by
          rcases hieq with hi5a | hi5b
          · exact fun x hx h => hz_n5 x (mem_union_left _ (hi5a ▸ hx)) h.symm
          · exact fun x hx h => hz_n5 x (mem_union_right _ (hi5b ▸ hx)) h.symm
        have hbridge := delZ_s4_size5_dist2 G z hrest s1 s2 S hS_eq' (fib i) (hzF i) hi5 hclosed_i (fun d h => hdouble' d h.1 h.2) hzn_i w' a' hw'i ha'i hw's1 ha's2
        exact ⟨i, v, w', a', hieq, hv, hw'i, ha'i, hv_s1, hvz, hw's1, ha's2, hbridge⟩
      rcases hsome with hs1' | hs2'
      · have hno_s2 : ∀ v ∈ fib i3, ¬ G.Adj v s2 := fun v hv hvs2 =>
          hmixed ⟨hs1', ⟨v, hv, hvs2⟩⟩
        have hbridge := hsingle_dir s1 s2 hS_eq hns12 hdouble hs1' hno_s2
        obtain ⟨i, v, w, a, hieq, hv, hw, ha, hvs1, hvz, hws1, has2, hconn⟩ := hbridge
        exact Or.inr (Or.inr ⟨i, v, w, a, hieq, hv, hw, ha, hvz, Or.inl ⟨hvs1, hws1, has2⟩, hconn⟩)
      · have hno_s1 : ∀ v ∈ fib i3, ¬ G.Adj v s1 := fun v hv hvs1 =>
          hmixed ⟨⟨v, hv, hvs1⟩, hs2'⟩
        have hbridge := hsingle_dir s2 s1 (hS_eq.trans (by ext x; simp [Finset.mem_insert, Finset.mem_singleton, or_comm])) (fun h => hns12 h.symm) (fun d h1 h2 => hdouble d h2 h1) hs2' hno_s1
        obtain ⟨i, v, w, a, hieq, hv, hw, ha, hvs2, hvz, hws2, has1, hconn⟩ := hbridge
        exact Or.inr (Or.inr ⟨i, v, w, a, hieq, hv, hw, ha, hvz, Or.inr ⟨hvs2, hws2, has1⟩, hconn⟩)

/-- `(3,5,5) ¬s₁~s₂`, mixed size-3 bridge: `{z,v₁,s₁,v₂,s₂,g₁,g₂}` (7 ≤ 8). -/
private lemma delZ_s4_k2_n16_355_nots12_mixed_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8) (hn16 : Fintype.card V = 16)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V))
    (i3 i5a i5b : Fin 3)
    (h3 : (delZ_s4_cutFiber z S f i3).card = 3)
    (h5a : (delZ_s4_cutFiber z S f i5a).card = 5)
    (h5b : (delZ_s4_cutFiber z S f i5b).card = 5)
    (hi5a_ne : i5a ≠ i5b)
    (hdom3 : ∀ v ∈ delZ_s4_cutFiber z S f i3, G.Adj v s1 ∨ G.Adj v s2)
    (v1 v2 : V) (hv1 : v1 ∈ delZ_s4_cutFiber z S f i3) (hv2 : v2 ∈ delZ_s4_cutFiber z S f i3)
    (h1 : G.Adj v1 s1) (h2 : G.Adj v2 s2) (hv1z : G.Adj v1 z) (hv2z : G.Adj v2 z) : False := by
  classical
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hcds : ∀ (D : Finset V), D.card ≤ 8 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hs2F : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S
  have h3' : (fib i3).card = 3 := by simpa [fib] using h3
  have h5a' : (fib i5a).card = 5 := by simpa [fib] using h5a
  have h5b' : (fib i5b).card = 5 := by simpa [fib] using h5b
  have hi5a_le5 : (fib i5a).card ≤ 5 := by omega
  have hi5b_le5 : (fib i5b).card ≤ 5 := by omega
  have hi3_ne_i5a : i3 ≠ i5a := fun h => by
    have : (fib i3).card = 5 := h.symm ▸ h5a'; rw [h3'] at this; omega
  have hi3_ne_i5b : i3 ≠ i5b := fun h => by
    have : (fib i3).card = 5 := h.symm ▸ h5b'; rw [h3'] at this; omega
  have hdom3' : ∀ v ∈ fib i3, G.Adj v s1 ∨ G.Adj v s2 := fun v hv => hdom3 v (by simpa [fib] using hv)
  have hv1' : v1 ∈ fib i3 := by simpa [fib] using hv1
  have hv2' : v2 ∈ fib i3 := by simpa [fib] using hv2
  have h5a_nonempty : (fib i5a).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib i5a).card)
  obtain ⟨x1, hx1⟩ := h5a_nonempty
  obtain ⟨g1, hg1, b1, hb1, hg1b1⟩ := delZ_s4_exists_edge_leaving G hConn (fib i5a) hx1 (hzF i5a)
  have hgood_g1 : G.Adj g1 s1 ∨ G.Adj g1 s2 ∨ G.Adj g1 z := by
    have hc := hclosed i5a g1 hg1 b1 hg1b1
    rcases hc with hF | hS | hz
    · exact False.elim (hb1 hF)
    · rw [hS_eq] at hS
      rcases Finset.mem_insert.mp hS with h1 | h2
      · exact Or.inl (h1 ▸ hg1b1)
      · have h2' : b1 = s2 := Finset.mem_singleton.mp h2
        exact Or.inr (Or.inl (h2' ▸ hg1b1))
    · exact Or.inr (Or.inr (hz ▸ hg1b1))
  have h5b_nonempty : (fib i5b).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib i5b).card)
  obtain ⟨x2, hx2⟩ := h5b_nonempty
  obtain ⟨g2, hg2, b2, hb2, hg2b2⟩ := delZ_s4_exists_edge_leaving G hConn (fib i5b) hx2 (hzF i5b)
  have hgood_g2 : G.Adj g2 s1 ∨ G.Adj g2 s2 ∨ G.Adj g2 z := by
    have hc := hclosed i5b g2 hg2 b2 hg2b2
    rcases hc with hF | hS | hz
    · exact False.elim (hb2 hF)
    · rw [hS_eq] at hS
      rcases Finset.mem_insert.mp hS with h1 | h2
      · exact Or.inl (h1 ▸ hg2b2)
      · have h2' : b2 = s2 := Finset.mem_singleton.mp h2
        exact Or.inr (Or.inl (h2' ▸ hg2b2))
    · exact Or.inr (Or.inr (hz ▸ hg2b2))
  let D : Finset V := insert g2 (insert g1 (insert s2 (insert v2 (insert s1 (insert v1 ({z} : Finset V))))))
  have hD_card : D.card ≤ 8 := by
    dsimp only [D]
    have c1 := card_insert_le g2 (insert g1 (insert s2 (insert v2 (insert s1 (insert v1 ({z} : Finset V))))))
    have c2 := card_insert_le g1 (insert s2 (insert v2 (insert s1 (insert v1 ({z} : Finset V)))))
    have c3 := card_insert_le s2 (insert v2 (insert s1 (insert v1 ({z} : Finset V))))
    have c4 := card_insert_le v2 (insert s1 (insert v1 ({z} : Finset V)))
    have c5 := card_insert_le s1 (insert v1 ({z} : Finset V))
    have c6 := card_insert_le v1 ({z} : Finset V)
    rw [card_singleton] at c6; omega
  have hD_conn : IsConnectedSet G D := by
    have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
    have hA := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hv1z
    have hB := isConnectedSet_insert_of_adj G hA (mem_insert_self v1 ({z} : Finset V)) h1.symm
    have hC := isConnectedSet_insert_of_adj G hB (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))) hv2z
    have hD' := isConnectedSet_insert_of_adj G hC (mem_insert_self v2 (insert s1 (insert v1 ({z} : Finset V)))) h2.symm
    have hE : IsConnectedSet G (insert s2 (insert v2 (insert s1 (insert v1 ({z} : Finset V))))) := hD'
    rcases hgood_g1 with hg1s1 | hg1s2 | hg1z
    · have hF := isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 (insert v1 ({z} : Finset V))))) hg1s1
      rcases hgood_g2 with hg2s1 | hg2s2 | hg2z
      · exact isConnectedSet_insert_of_adj G hF (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 (insert v1 ({z} : Finset V)))))) hg2s1
      · exact isConnectedSet_insert_of_adj G hF (mem_insert_of_mem (mem_insert_self s2 (insert v2 (insert s1 (insert v1 ({z} : Finset V)))))) hg2s2
      · exact isConnectedSet_insert_of_adj G hF (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z)))))) hg2z
    · have hF := isConnectedSet_insert_of_adj G hE (mem_insert_self s2 (insert v2 (insert s1 (insert v1 ({z} : Finset V))))) hg1s2
      rcases hgood_g2 with hg2s1 | hg2s2 | hg2z
      · exact isConnectedSet_insert_of_adj G hF (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 (insert v1 ({z} : Finset V)))))) hg2s1
      · exact isConnectedSet_insert_of_adj G hF (mem_insert_of_mem (mem_insert_self s2 (insert v2 (insert s1 (insert v1 ({z} : Finset V)))))) hg2s2
      · exact isConnectedSet_insert_of_adj G hF (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z)))))) hg2z
    · have hF := isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))))) hg1z
      rcases hgood_g2 with hg2s1 | hg2s2 | hg2z
      · exact isConnectedSet_insert_of_adj G hF (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 (insert v1 ({z} : Finset V)))))) hg2s1
      · exact isConnectedSet_insert_of_adj G hF (mem_insert_of_mem (mem_insert_self s2 (insert v2 (insert s1 (insert v1 ({z} : Finset V)))))) hg2s2
      · exact isConnectedSet_insert_of_adj G hF (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z)))))) hg2z
  have hD_dom : IsDomSet G D := by
    intro v
    by_cases hvz : v = z
    · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
    · by_cases hvv1 : v = v1
      · exact ⟨v1, by simp [D], by rw [hvv1]; exact mem_insert_self v1 (G.neighborFinset v1)⟩
      · by_cases hvs1 : v = s1
        · exact ⟨s1, by simp [D], by rw [hvs1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
        · by_cases hvv2 : v = v2
          · exact ⟨v2, by simp [D], by rw [hvv2]; exact mem_insert_self v2 (G.neighborFinset v2)⟩
          · by_cases hvs2 : v = s2
            · exact ⟨s2, by simp [D], by rw [hvs2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
            · by_cases hvg1 : v = g1
              · exact ⟨g1, by simp [D], by rw [hvg1]; exact mem_insert_self g1 (G.neighborFinset g1)⟩
              · by_cases hvg2 : v = g2
                · exact ⟨g2, by simp [D], by rw [hvg2]; exact mem_insert_self g2 (G.neighborFinset g2)⟩
                · have hvS : v ∉ S := by
                    intro h
                    rw [hS_eq] at h
                    rcases Finset.mem_insert.mp h with rfl | hx2
                    · exact hvs1 rfl
                    · exact hvs2 (Finset.mem_singleton.mp hx2)
                  have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                  let t : Fin 3 := f ⟨v, hvn⟩
                  have hvt : v ∈ fib t := by
                    dsimp only [fib, delZ_s4_cutFiber]
                    refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                  by_cases ht3 : t = i3
                  · rcases hdom3' v (ht3 ▸ hvt) with hvs1' | hvs2'
                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1')⟩
                    · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2')⟩
                  · by_cases ht5a : t = i5a
                    · have hvi5 : v ∈ fib i5a := ht5a ▸ hvt
                      have hdom : G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v g1 := by
                        by_contra hmiss; push Not at hmiss
                        have hvg' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib i5a) hi5a_le5 (hzF i5a) (hclosed i5a) v g1 hvi5 hg1 hvg1 hmiss.2.1 hmiss.2.2.1 hmiss.1
                        exact hmiss.2.2.2 hvg'
                      rcases hdom with hvz' | hvs1' | hvs2' | hvg'
                      · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1')⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2')⟩
                      · exact ⟨g1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g1).mpr hvg')⟩
                    · have ht5b : t = i5b := by
                        by_contra ht5b'
                        have hdist : t.val ≠ i3.val ∧ t.val ≠ i5a.val ∧ t.val ≠ i5b.val := by
                          constructor
                          · intro h; exact ht3 (Fin.eq_of_val_eq h)
                          constructor
                          · intro h; exact ht5a (Fin.eq_of_val_eq h)
                          · intro h; exact ht5b' (Fin.eq_of_val_eq h)
                        omega
                      have hvi5 : v ∈ fib i5b := ht5b ▸ hvt
                      have hdom : G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v g2 := by
                        by_contra hmiss; push Not at hmiss
                        have hvg' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib i5b) hi5b_le5 (hzF i5b) (hclosed i5b) v g2 hvi5 hg2 hvg2 hmiss.2.1 hmiss.2.2.1 hmiss.1
                        exact hmiss.2.2.2 hvg'
                      rcases hdom with hvz' | hvs1' | hvs2' | hvg'
                      · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1')⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2')⟩
                      · exact ⟨g2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g2).mpr hvg')⟩
  exact hcds D hD_card hD_conn hD_dom

/-- `(3,5,5) ¬s₁~s₂`, single-type size-3, 1-hop size-5 bridge: `{z,v,sA,w,a,sB,g#}` (7 ≤ 8). -/
private lemma delZ_s4_k2_n16_355_nots12_single1_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8) (hn16 : Fintype.card V = 16)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (sA sB : V) (hSAB : S = ({sA, sB} : Finset V))
    (i3 i5a i5b : Fin 3)
    (h3 : (delZ_s4_cutFiber z S f i3).card = 3)
    (h5a : (delZ_s4_cutFiber z S f i5a).card = 5)
    (h5b : (delZ_s4_cutFiber z S f i5b).card = 5)
    (hi5a_ne : i5a ≠ i5b)
    (hdom3AB : ∀ v ∈ delZ_s4_cutFiber z S f i3, G.Adj v sA ∨ G.Adj v sB)
    (i : Fin 3) (hieq : i = i5a ∨ i = i5b)
    (v w a : V) (hv : v ∈ delZ_s4_cutFiber z S f i3) (hw : w ∈ delZ_s4_cutFiber z S f i) (ha : a ∈ delZ_s4_cutFiber z S f i)
    (hvz : G.Adj v z) (hvsA : G.Adj v sA) (hwsA : G.Adj w sA) (hasB : G.Adj a sB) (hwa : G.Adj w a) : False := by
  classical
  have hsAS : sA ∈ S := by rw [hSAB]; exact mem_insert_self _ _
  have hsBS : sB ∈ S := by rw [hSAB]; exact mem_insert_of_mem (mem_singleton_self _)
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hcds : ∀ (D : Finset V), D.card ≤ 8 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hclosed : ∀ j : Fin 3, ∀ v ∈ fib j, ∀ w, G.Adj v w → w ∈ fib j ∨ w ∈ S ∨ w = z :=
    fun j => delZ_s4_cutFiber_closed G z S f hno j
  have hzF : ∀ j : Fin 3, z ∉ fib j := fun j => delZ_s4_cutFiber_not_mem_z z S f j
  have hsAF : ∀ j : Fin 3, sA ∉ fib j := fun j => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f j) hsAS
  have hsBF : ∀ j : Fin 3, sB ∉ fib j := fun j => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f j) hsBS
  have h3' : (fib i3).card = 3 := by simpa [fib] using h3
  have h5a' : (fib i5a).card = 5 := by simpa [fib] using h5a
  have h5b' : (fib i5b).card = 5 := by simpa [fib] using h5b
  have hi5a_le5 : (fib i5a).card ≤ 5 := by omega
  have hi5b_le5 : (fib i5b).card ≤ 5 := by omega
  have hi3_ne_i5a : i3 ≠ i5a := fun h => by
    have : (fib i3).card = 5 := h.symm ▸ h5a'; rw [h3'] at this; omega
  have hi3_ne_i5b : i3 ≠ i5b := fun h => by
    have : (fib i3).card = 5 := h.symm ▸ h5b'; rw [h3'] at this; omega
  have hdom3AB' : ∀ v ∈ fib i3, G.Adj v sA ∨ G.Adj v sB := fun v hv => hdom3AB v (by simpa [fib] using hv)
  have hv' : v ∈ fib i3 := by simpa [fib] using hv
  have hw' : w ∈ fib i := by simpa [fib] using hw
  have ha' : a ∈ fib i := by simpa [fib] using ha
  have h5a_nonempty : (fib i5a).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib i5a).card)
  obtain ⟨x1, hx1⟩ := h5a_nonempty
  obtain ⟨g1, hg1, b1, hb1, hg1b1⟩ := delZ_s4_exists_edge_leaving G hConn (fib i5a) hx1 (hzF i5a)
  have hgood_g1 : G.Adj g1 sA ∨ G.Adj g1 sB ∨ G.Adj g1 z := by
    have hc := hclosed i5a g1 hg1 b1 hg1b1
    rcases hc with hF | hS | hz
    · exact False.elim (hb1 hF)
    · rw [hSAB] at hS
      rcases Finset.mem_insert.mp hS with h1 | h2
      · exact Or.inl (h1 ▸ hg1b1)
      · have h2' : b1 = sB := Finset.mem_singleton.mp h2
        exact Or.inr (Or.inl (h2' ▸ hg1b1))
    · exact Or.inr (Or.inr (hz ▸ hg1b1))
  have h5b_nonempty : (fib i5b).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib i5b).card)
  obtain ⟨x2, hx2⟩ := h5b_nonempty
  obtain ⟨g2, hg2, b2, hb2, hg2b2⟩ := delZ_s4_exists_edge_leaving G hConn (fib i5b) hx2 (hzF i5b)
  have hgood_g2 : G.Adj g2 sA ∨ G.Adj g2 sB ∨ G.Adj g2 z := by
    have hc := hclosed i5b g2 hg2 b2 hg2b2
    rcases hc with hF | hS | hz
    · exact False.elim (hb2 hF)
    · rw [hSAB] at hS
      rcases Finset.mem_insert.mp hS with h1 | h2
      · exact Or.inl (h1 ▸ hg2b2)
      · have h2' : b2 = sB := Finset.mem_singleton.mp h2
        exact Or.inr (Or.inl (h2' ▸ hg2b2))
    · exact Or.inr (Or.inr (hz ▸ hg2b2))
  rcases hieq with hi5a | hi5b
  · have hw5a' : w ∈ fib i5a := hi5a ▸ hw'
    have ha5a' : a ∈ fib i5a := hi5a ▸ ha'
    let D : Finset V := insert g2 (insert sB (insert a (insert w (insert sA (insert v ({z} : Finset V))))))
    have hD_card : D.card ≤ 8 := by
      dsimp only [D]
      have c1 := card_insert_le g2 (insert sB (insert a (insert w (insert sA (insert v ({z} : Finset V))))))
      have c2 := card_insert_le sB (insert a (insert w (insert sA (insert v ({z} : Finset V)))))
      have c3 := card_insert_le a (insert w (insert sA (insert v ({z} : Finset V))))
      have c4 := card_insert_le w (insert sA (insert v ({z} : Finset V)))
      have c5 := card_insert_le sA (insert v ({z} : Finset V))
      have c6 := card_insert_le v ({z} : Finset V)
      rw [card_singleton] at c6; omega
    have hD_conn : IsConnectedSet G D := by
      have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
      have hA := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hvz
      have hB := isConnectedSet_insert_of_adj G hA (mem_insert_self v ({z} : Finset V)) hvsA.symm
      have hC := isConnectedSet_insert_of_adj G hB (mem_insert_self sA (insert v ({z} : Finset V))) hwsA
      have hD' := isConnectedSet_insert_of_adj G hC (mem_insert_self w (insert sA (insert v ({z} : Finset V)))) hwa.symm
      have hE := isConnectedSet_insert_of_adj G hD' (mem_insert_self a (insert w (insert sA (insert v ({z} : Finset V))))) hasB.symm
      rcases hgood_g2 with hg2sA | hg2sB | hg2z
      · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self sA (insert v ({z} : Finset V)))))) hg2sA
      · exact isConnectedSet_insert_of_adj G hE (mem_insert_self sB (insert a (insert w (insert sA (insert v ({z} : Finset V)))))) hg2sB
      · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z)))))) hg2z
    have hD_dom : IsDomSet G D := by
      intro v0
      by_cases hvz0 : v0 = z
      · exact ⟨z, by simp [D], by rw [hvz0]; exact mem_insert_self z (G.neighborFinset z)⟩
      · by_cases hvv : v0 = v
        · exact ⟨v, by simp [D], by rw [hvv]; exact mem_insert_self v (G.neighborFinset v)⟩
        · by_cases hvsA0 : v0 = sA
          · exact ⟨sA, by simp [D], by rw [hvsA0]; exact mem_insert_self sA (G.neighborFinset sA)⟩
          · by_cases hvw0 : v0 = w
            · exact ⟨w, by simp [D], by rw [hvw0]; exact mem_insert_self w (G.neighborFinset w)⟩
            · by_cases hva0 : v0 = a
              · exact ⟨a, by simp [D], by rw [hva0]; exact mem_insert_self a (G.neighborFinset a)⟩
              · by_cases hvsB0 : v0 = sB
                · exact ⟨sB, by simp [D], by rw [hvsB0]; exact mem_insert_self sB (G.neighborFinset sB)⟩
                · by_cases hvg2 : v0 = g2
                  · exact ⟨g2, by simp [D], by rw [hvg2]; exact mem_insert_self g2 (G.neighborFinset g2)⟩
                  · have hvS : v0 ∉ S := by
                      intro h
                      rw [hSAB] at h
                      rcases Finset.mem_insert.mp h with rfl | hx2
                      · exact hvsA0 rfl
                      · exact hvsB0 (Finset.mem_singleton.mp hx2)
                    have hvn : v0 ≠ z ∧ v0 ∉ S := ⟨hvz0, hvS⟩
                    let t : Fin 3 := f ⟨v0, hvn⟩
                    have hvt : v0 ∈ fib t := by
                      dsimp only [fib, delZ_s4_cutFiber]
                      refine mem_filter.mpr ⟨mem_univ v0, ⟨hvn, rfl⟩⟩
                    by_cases ht3 : t = i3
                    · rcases hdom3AB' v0 (ht3 ▸ hvt) with hvsA' | hvsB'
                      · exact ⟨sA, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 sA).mpr hvsA')⟩
                      · exact ⟨sB, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 sB).mpr hvsB')⟩
                    · by_cases ht5a : t = i5a
                      · have hvi5 : v0 ∈ fib i5a := ht5a ▸ hvt
                        have hdom : G.Adj v0 z ∨ G.Adj v0 sA ∨ G.Adj v0 sB ∨ G.Adj v0 w := by
                          by_contra hmiss; push Not at hmiss
                          have hvg' := delZ_s4_bad_univ5 G z hrest sA sB S hSAB (fib i5a) hi5a_le5 (hzF i5a) (hclosed i5a) v0 w hvi5 hw5a' hvw0 hmiss.2.1 hmiss.2.2.1 hmiss.1
                          exact hmiss.2.2.2 hvg'
                        rcases hdom with hvz' | hvsA' | hvsB' | hvg'
                        · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 z).mpr hvz')⟩
                        · exact ⟨sA, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 sA).mpr hvsA')⟩
                        · exact ⟨sB, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 sB).mpr hvsB')⟩
                        · exact ⟨w, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 w).mpr hvg')⟩
                      · have ht5b : t = i5b := by
                          by_contra ht5b'
                          have hdist : t.val ≠ i3.val ∧ t.val ≠ i5a.val ∧ t.val ≠ i5b.val := by
                            constructor
                            · intro h; exact ht3 (Fin.eq_of_val_eq h)
                            constructor
                            · intro h; exact ht5a (Fin.eq_of_val_eq h)
                            · intro h; exact ht5b' (Fin.eq_of_val_eq h)
                          omega
                        have hvi5 : v0 ∈ fib i5b := ht5b ▸ hvt
                        have hdom : G.Adj v0 z ∨ G.Adj v0 sA ∨ G.Adj v0 sB ∨ G.Adj v0 g2 := by
                          by_contra hmiss; push Not at hmiss
                          have hvg' := delZ_s4_bad_univ5 G z hrest sA sB S hSAB (fib i5b) hi5b_le5 (hzF i5b) (hclosed i5b) v0 g2 hvi5 hg2 hvg2 hmiss.2.1 hmiss.2.2.1 hmiss.1
                          exact hmiss.2.2.2 hvg'
                        rcases hdom with hvz' | hvsA' | hvsB' | hvg'
                        · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 z).mpr hvz')⟩
                        · exact ⟨sA, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 sA).mpr hvsA')⟩
                        · exact ⟨sB, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 sB).mpr hvsB')⟩
                        · exact ⟨g2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 g2).mpr hvg')⟩
    exact hcds D hD_card hD_conn hD_dom
  · have hw5b' : w ∈ fib i5b := hi5b ▸ hw'
    have ha5b' : a ∈ fib i5b := hi5b ▸ ha'
    let D : Finset V := insert g1 (insert sB (insert a (insert w (insert sA (insert v ({z} : Finset V))))))
    have hD_card : D.card ≤ 8 := by
      dsimp only [D]
      have c1 := card_insert_le g1 (insert sB (insert a (insert w (insert sA (insert v ({z} : Finset V))))))
      have c2 := card_insert_le sB (insert a (insert w (insert sA (insert v ({z} : Finset V)))))
      have c3 := card_insert_le a (insert w (insert sA (insert v ({z} : Finset V))))
      have c4 := card_insert_le w (insert sA (insert v ({z} : Finset V)))
      have c5 := card_insert_le sA (insert v ({z} : Finset V))
      have c6 := card_insert_le v ({z} : Finset V)
      rw [card_singleton] at c6; omega
    have hD_conn : IsConnectedSet G D := by
      have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
      have hA := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hvz
      have hB := isConnectedSet_insert_of_adj G hA (mem_insert_self v ({z} : Finset V)) hvsA.symm
      have hC := isConnectedSet_insert_of_adj G hB (mem_insert_self sA (insert v ({z} : Finset V))) hwsA
      have hD' := isConnectedSet_insert_of_adj G hC (mem_insert_self w (insert sA (insert v ({z} : Finset V)))) hwa.symm
      have hE := isConnectedSet_insert_of_adj G hD' (mem_insert_self a (insert w (insert sA (insert v ({z} : Finset V))))) hasB.symm
      rcases hgood_g1 with hg1sA | hg1sB | hg1z
      · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self sA (insert v ({z} : Finset V)))))) hg1sA
      · exact isConnectedSet_insert_of_adj G hE (mem_insert_self sB (insert a (insert w (insert sA (insert v ({z} : Finset V)))))) hg1sB
      · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z)))))) hg1z
    have hD_dom : IsDomSet G D := by
      intro v0
      by_cases hvz0 : v0 = z
      · exact ⟨z, by simp [D], by rw [hvz0]; exact mem_insert_self z (G.neighborFinset z)⟩
      · by_cases hvv : v0 = v
        · exact ⟨v, by simp [D], by rw [hvv]; exact mem_insert_self v (G.neighborFinset v)⟩
        · by_cases hvsA0 : v0 = sA
          · exact ⟨sA, by simp [D], by rw [hvsA0]; exact mem_insert_self sA (G.neighborFinset sA)⟩
          · by_cases hvw0 : v0 = w
            · exact ⟨w, by simp [D], by rw [hvw0]; exact mem_insert_self w (G.neighborFinset w)⟩
            · by_cases hva0 : v0 = a
              · exact ⟨a, by simp [D], by rw [hva0]; exact mem_insert_self a (G.neighborFinset a)⟩
              · by_cases hvsB0 : v0 = sB
                · exact ⟨sB, by simp [D], by rw [hvsB0]; exact mem_insert_self sB (G.neighborFinset sB)⟩
                · by_cases hvg1 : v0 = g1
                  · exact ⟨g1, by simp [D], by rw [hvg1]; exact mem_insert_self g1 (G.neighborFinset g1)⟩
                  · have hvS : v0 ∉ S := by
                      intro h
                      rw [hSAB] at h
                      rcases Finset.mem_insert.mp h with rfl | hx2
                      · exact hvsA0 rfl
                      · exact hvsB0 (Finset.mem_singleton.mp hx2)
                    have hvn : v0 ≠ z ∧ v0 ∉ S := ⟨hvz0, hvS⟩
                    let t : Fin 3 := f ⟨v0, hvn⟩
                    have hvt : v0 ∈ fib t := by
                      dsimp only [fib, delZ_s4_cutFiber]
                      refine mem_filter.mpr ⟨mem_univ v0, ⟨hvn, rfl⟩⟩
                    by_cases ht3 : t = i3
                    · rcases hdom3AB' v0 (ht3 ▸ hvt) with hvsA' | hvsB'
                      · exact ⟨sA, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 sA).mpr hvsA')⟩
                      · exact ⟨sB, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 sB).mpr hvsB')⟩
                    · by_cases ht5b : t = i5b
                      · have hvi5 : v0 ∈ fib i5b := ht5b ▸ hvt
                        have hdom : G.Adj v0 z ∨ G.Adj v0 sA ∨ G.Adj v0 sB ∨ G.Adj v0 w := by
                          by_contra hmiss; push Not at hmiss
                          have hvg' := delZ_s4_bad_univ5 G z hrest sA sB S hSAB (fib i5b) hi5b_le5 (hzF i5b) (hclosed i5b) v0 w hvi5 hw5b' hvw0 hmiss.2.1 hmiss.2.2.1 hmiss.1
                          exact hmiss.2.2.2 hvg'
                        rcases hdom with hvz' | hvsA' | hvsB' | hvg'
                        · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 z).mpr hvz')⟩
                        · exact ⟨sA, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 sA).mpr hvsA')⟩
                        · exact ⟨sB, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 sB).mpr hvsB')⟩
                        · exact ⟨w, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 w).mpr hvg')⟩
                      · have ht5a : t = i5a := by
                          by_contra ht5a'
                          have hdist : t.val ≠ i3.val ∧ t.val ≠ i5a.val ∧ t.val ≠ i5b.val := by
                            constructor
                            · intro h; exact ht3 (Fin.eq_of_val_eq h)
                            constructor
                            · intro h; exact ht5a' (Fin.eq_of_val_eq h)
                            · intro h; exact ht5b (Fin.eq_of_val_eq h)
                          omega
                        have hvi5 : v0 ∈ fib i5a := ht5a ▸ hvt
                        have hdom : G.Adj v0 z ∨ G.Adj v0 sA ∨ G.Adj v0 sB ∨ G.Adj v0 g1 := by
                          by_contra hmiss; push Not at hmiss
                          have hvg' := delZ_s4_bad_univ5 G z hrest sA sB S hSAB (fib i5a) hi5a_le5 (hzF i5a) (hclosed i5a) v0 g1 hvi5 hg1 hvg1 hmiss.2.1 hmiss.2.2.1 hmiss.1
                          exact hmiss.2.2.2 hvg'
                        rcases hdom with hvz' | hvsA' | hvsB' | hvg'
                        · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 z).mpr hvz')⟩
                        · exact ⟨sA, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 sA).mpr hvsA')⟩
                        · exact ⟨sB, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 sB).mpr hvsB')⟩
                        · exact ⟨g1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 g1).mpr hvg')⟩
    exact hcds D hD_card hD_conn hD_dom

/-- `(3,5,5) ¬s₁~s₂`, single-type size-3, 2-hop size-5 bridge: `{z,v,sA,w,b,a,sB,g#}` (8 ≤ 8). -/
private lemma delZ_s4_k2_n16_355_nots12_single2_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8) (hn16 : Fintype.card V = 16)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (sA sB : V) (hSAB : S = ({sA, sB} : Finset V))
    (i3 i5a i5b : Fin 3)
    (h3 : (delZ_s4_cutFiber z S f i3).card = 3)
    (h5a : (delZ_s4_cutFiber z S f i5a).card = 5)
    (h5b : (delZ_s4_cutFiber z S f i5b).card = 5)
    (hi5a_ne : i5a ≠ i5b)
    (hdom3AB : ∀ v ∈ delZ_s4_cutFiber z S f i3, G.Adj v sA ∨ G.Adj v sB)
    (i : Fin 3) (hieq : i = i5a ∨ i = i5b)
    (v w b a : V) (hv : v ∈ delZ_s4_cutFiber z S f i3) (hw : w ∈ delZ_s4_cutFiber z S f i)
    (hb : b ∈ delZ_s4_cutFiber z S f i) (ha : a ∈ delZ_s4_cutFiber z S f i)
    (hvz : G.Adj v z) (hvsA : G.Adj v sA) (hwsA : G.Adj w sA) (hasB : G.Adj a sB)
    (hwb : G.Adj w b) (hab : G.Adj a b) : False := by
  classical
  have hsAS : sA ∈ S := by rw [hSAB]; exact mem_insert_self _ _
  have hsBS : sB ∈ S := by rw [hSAB]; exact mem_insert_of_mem (mem_singleton_self _)
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hcds : ∀ (D : Finset V), D.card ≤ 8 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hclosed : ∀ j : Fin 3, ∀ v ∈ fib j, ∀ w, G.Adj v w → w ∈ fib j ∨ w ∈ S ∨ w = z :=
    fun j => delZ_s4_cutFiber_closed G z S f hno j
  have hzF : ∀ j : Fin 3, z ∉ fib j := fun j => delZ_s4_cutFiber_not_mem_z z S f j
  have hsAF : ∀ j : Fin 3, sA ∉ fib j := fun j => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f j) hsAS
  have hsBF : ∀ j : Fin 3, sB ∉ fib j := fun j => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f j) hsBS
  have h3' : (fib i3).card = 3 := by simpa [fib] using h3
  have h5a' : (fib i5a).card = 5 := by simpa [fib] using h5a
  have h5b' : (fib i5b).card = 5 := by simpa [fib] using h5b
  have hi5a_le5 : (fib i5a).card ≤ 5 := by omega
  have hi5b_le5 : (fib i5b).card ≤ 5 := by omega
  have hi3_ne_i5a : i3 ≠ i5a := fun h => by
    have : (fib i3).card = 5 := h.symm ▸ h5a'; rw [h3'] at this; omega
  have hi3_ne_i5b : i3 ≠ i5b := fun h => by
    have : (fib i3).card = 5 := h.symm ▸ h5b'; rw [h3'] at this; omega
  have hdom3AB' : ∀ v ∈ fib i3, G.Adj v sA ∨ G.Adj v sB := fun v hv => hdom3AB v (by simpa [fib] using hv)
  have hv' : v ∈ fib i3 := by simpa [fib] using hv
  have hw' : w ∈ fib i := by simpa [fib] using hw
  have hb' : b ∈ fib i := by simpa [fib] using hb
  have ha' : a ∈ fib i := by simpa [fib] using ha
  have h5a_nonempty : (fib i5a).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib i5a).card)
  obtain ⟨x1, hx1⟩ := h5a_nonempty
  obtain ⟨g1, hg1, b1, hb1, hg1b1⟩ := delZ_s4_exists_edge_leaving G hConn (fib i5a) hx1 (hzF i5a)
  have hgood_g1 : G.Adj g1 sA ∨ G.Adj g1 sB ∨ G.Adj g1 z := by
    have hc := hclosed i5a g1 hg1 b1 hg1b1
    rcases hc with hF | hS | hz
    · exact False.elim (hb1 hF)
    · rw [hSAB] at hS
      rcases Finset.mem_insert.mp hS with h1 | h2
      · exact Or.inl (h1 ▸ hg1b1)
      · have h2' : b1 = sB := Finset.mem_singleton.mp h2
        exact Or.inr (Or.inl (h2' ▸ hg1b1))
    · exact Or.inr (Or.inr (hz ▸ hg1b1))
  have h5b_nonempty : (fib i5b).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib i5b).card)
  obtain ⟨x2, hx2⟩ := h5b_nonempty
  obtain ⟨g2, hg2, b2, hb2, hg2b2⟩ := delZ_s4_exists_edge_leaving G hConn (fib i5b) hx2 (hzF i5b)
  have hgood_g2 : G.Adj g2 sA ∨ G.Adj g2 sB ∨ G.Adj g2 z := by
    have hc := hclosed i5b g2 hg2 b2 hg2b2
    rcases hc with hF | hS | hz
    · exact False.elim (hb2 hF)
    · rw [hSAB] at hS
      rcases Finset.mem_insert.mp hS with h1 | h2
      · exact Or.inl (h1 ▸ hg2b2)
      · have h2' : b2 = sB := Finset.mem_singleton.mp h2
        exact Or.inr (Or.inl (h2' ▸ hg2b2))
    · exact Or.inr (Or.inr (hz ▸ hg2b2))
  rcases hieq with hi5a | hi5b
  · have hw5a' : w ∈ fib i5a := hi5a ▸ hw'
    have hb5a' : b ∈ fib i5a := hi5a ▸ hb'
    have ha5a' : a ∈ fib i5a := hi5a ▸ ha'
    let D : Finset V := insert g2 (insert sB (insert a (insert b (insert w (insert sA (insert v ({z} : Finset V)))))))
    have hD_card : D.card ≤ 8 := by
      dsimp only [D]
      have c1 := card_insert_le g2 (insert sB (insert a (insert b (insert w (insert sA (insert v ({z} : Finset V)))))))
      have c2 := card_insert_le sB (insert a (insert b (insert w (insert sA (insert v ({z} : Finset V))))))
      have c3 := card_insert_le a (insert b (insert w (insert sA (insert v ({z} : Finset V)))))
      have c4 := card_insert_le b (insert w (insert sA (insert v ({z} : Finset V))))
      have c5 := card_insert_le w (insert sA (insert v ({z} : Finset V)))
      have c6 := card_insert_le sA (insert v ({z} : Finset V))
      have c7 := card_insert_le v ({z} : Finset V)
      rw [card_singleton] at c7; omega
    have hD_conn : IsConnectedSet G D := by
      have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
      have hA := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hvz
      have hB := isConnectedSet_insert_of_adj G hA (mem_insert_self v ({z} : Finset V)) hvsA.symm
      have hC := isConnectedSet_insert_of_adj G hB (mem_insert_self sA (insert v ({z} : Finset V))) hwsA
      have hDb := isConnectedSet_insert_of_adj G hC (mem_insert_self w (insert sA (insert v ({z} : Finset V)))) hwb.symm
      have hE := isConnectedSet_insert_of_adj G hDb (mem_insert_self b (insert w (insert sA (insert v ({z} : Finset V))))) hab
      have hF := isConnectedSet_insert_of_adj G hE (mem_insert_self a (insert b (insert w (insert sA (insert v ({z} : Finset V)))))) hasB.symm
      rcases hgood_g2 with hg2sA | hg2sB | hg2z
      · exact isConnectedSet_insert_of_adj G hF (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self sA (insert v ({z} : Finset V))))))) hg2sA
      · exact isConnectedSet_insert_of_adj G hF (mem_insert_self sB (insert a (insert b (insert w (insert sA (insert v ({z} : Finset V))))))) hg2sB
      · exact isConnectedSet_insert_of_adj G hF (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))))))) hg2z
    have hD_dom : IsDomSet G D := by
      intro v0
      by_cases hvz0 : v0 = z
      · exact ⟨z, by simp [D], by rw [hvz0]; exact mem_insert_self z (G.neighborFinset z)⟩
      · by_cases hvv : v0 = v
        · exact ⟨v, by simp [D], by rw [hvv]; exact mem_insert_self v (G.neighborFinset v)⟩
        · by_cases hvsA0 : v0 = sA
          · exact ⟨sA, by simp [D], by rw [hvsA0]; exact mem_insert_self sA (G.neighborFinset sA)⟩
          · by_cases hvw0 : v0 = w
            · exact ⟨w, by simp [D], by rw [hvw0]; exact mem_insert_self w (G.neighborFinset w)⟩
            · by_cases hvb0 : v0 = b
              · exact ⟨b, by simp [D], by rw [hvb0]; exact mem_insert_self b (G.neighborFinset b)⟩
              · by_cases hva0 : v0 = a
                · exact ⟨a, by simp [D], by rw [hva0]; exact mem_insert_self a (G.neighborFinset a)⟩
                · by_cases hvsB0 : v0 = sB
                  · exact ⟨sB, by simp [D], by rw [hvsB0]; exact mem_insert_self sB (G.neighborFinset sB)⟩
                  · by_cases hvg2 : v0 = g2
                    · exact ⟨g2, by simp [D], by rw [hvg2]; exact mem_insert_self g2 (G.neighborFinset g2)⟩
                    · have hvS : v0 ∉ S := by
                        intro h
                        rw [hSAB] at h
                        rcases Finset.mem_insert.mp h with rfl | hx2
                        · exact hvsA0 rfl
                        · exact hvsB0 (Finset.mem_singleton.mp hx2)
                      have hvn : v0 ≠ z ∧ v0 ∉ S := ⟨hvz0, hvS⟩
                      let t : Fin 3 := f ⟨v0, hvn⟩
                      have hvt : v0 ∈ fib t := by
                        dsimp only [fib, delZ_s4_cutFiber]
                        refine mem_filter.mpr ⟨mem_univ v0, ⟨hvn, rfl⟩⟩
                      by_cases ht3 : t = i3
                      · rcases hdom3AB' v0 (ht3 ▸ hvt) with hvsA' | hvsB'
                        · exact ⟨sA, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 sA).mpr hvsA')⟩
                        · exact ⟨sB, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 sB).mpr hvsB')⟩
                      · by_cases ht5a : t = i5a
                        · have hvi5 : v0 ∈ fib i5a := ht5a ▸ hvt
                          have hdom : G.Adj v0 z ∨ G.Adj v0 sA ∨ G.Adj v0 sB ∨ G.Adj v0 w := by
                            by_contra hmiss; push Not at hmiss
                            have hvg' := delZ_s4_bad_univ5 G z hrest sA sB S hSAB (fib i5a) hi5a_le5 (hzF i5a) (hclosed i5a) v0 w hvi5 hw5a' hvw0 hmiss.2.1 hmiss.2.2.1 hmiss.1
                            exact hmiss.2.2.2 hvg'
                          rcases hdom with hvz' | hvsA' | hvsB' | hvg'
                          · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 z).mpr hvz')⟩
                          · exact ⟨sA, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 sA).mpr hvsA')⟩
                          · exact ⟨sB, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 sB).mpr hvsB')⟩
                          · exact ⟨w, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 w).mpr hvg')⟩
                        · have ht5b : t = i5b := by
                            by_contra ht5b'
                            have hdist : t.val ≠ i3.val ∧ t.val ≠ i5a.val ∧ t.val ≠ i5b.val := by
                              constructor
                              · intro h; exact ht3 (Fin.eq_of_val_eq h)
                              constructor
                              · intro h; exact ht5a (Fin.eq_of_val_eq h)
                              · intro h; exact ht5b' (Fin.eq_of_val_eq h)
                            omega
                          have hvi5 : v0 ∈ fib i5b := ht5b ▸ hvt
                          have hdom : G.Adj v0 z ∨ G.Adj v0 sA ∨ G.Adj v0 sB ∨ G.Adj v0 g2 := by
                            by_contra hmiss; push Not at hmiss
                            have hvg' := delZ_s4_bad_univ5 G z hrest sA sB S hSAB (fib i5b) hi5b_le5 (hzF i5b) (hclosed i5b) v0 g2 hvi5 hg2 hvg2 hmiss.2.1 hmiss.2.2.1 hmiss.1
                            exact hmiss.2.2.2 hvg'
                          rcases hdom with hvz' | hvsA' | hvsB' | hvg'
                          · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 z).mpr hvz')⟩
                          · exact ⟨sA, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 sA).mpr hvsA')⟩
                          · exact ⟨sB, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 sB).mpr hvsB')⟩
                          · exact ⟨g2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 g2).mpr hvg')⟩
    exact hcds D hD_card hD_conn hD_dom
  · have hw5b' : w ∈ fib i5b := hi5b ▸ hw'
    have hb5b' : b ∈ fib i5b := hi5b ▸ hb'
    have ha5b' : a ∈ fib i5b := hi5b ▸ ha'
    let D : Finset V := insert g1 (insert sB (insert a (insert b (insert w (insert sA (insert v ({z} : Finset V)))))))
    have hD_card : D.card ≤ 8 := by
      dsimp only [D]
      have c1 := card_insert_le g1 (insert sB (insert a (insert b (insert w (insert sA (insert v ({z} : Finset V)))))))
      have c2 := card_insert_le sB (insert a (insert b (insert w (insert sA (insert v ({z} : Finset V))))))
      have c3 := card_insert_le a (insert b (insert w (insert sA (insert v ({z} : Finset V)))))
      have c4 := card_insert_le b (insert w (insert sA (insert v ({z} : Finset V))))
      have c5 := card_insert_le w (insert sA (insert v ({z} : Finset V)))
      have c6 := card_insert_le sA (insert v ({z} : Finset V))
      have c7 := card_insert_le v ({z} : Finset V)
      rw [card_singleton] at c7; omega
    have hD_conn : IsConnectedSet G D := by
      have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
      have hA := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hvz
      have hB := isConnectedSet_insert_of_adj G hA (mem_insert_self v ({z} : Finset V)) hvsA.symm
      have hC := isConnectedSet_insert_of_adj G hB (mem_insert_self sA (insert v ({z} : Finset V))) hwsA
      have hDb := isConnectedSet_insert_of_adj G hC (mem_insert_self w (insert sA (insert v ({z} : Finset V)))) hwb.symm
      have hE := isConnectedSet_insert_of_adj G hDb (mem_insert_self b (insert w (insert sA (insert v ({z} : Finset V))))) hab
      have hF := isConnectedSet_insert_of_adj G hE (mem_insert_self a (insert b (insert w (insert sA (insert v ({z} : Finset V)))))) hasB.symm
      rcases hgood_g1 with hg1sA | hg1sB | hg1z
      · exact isConnectedSet_insert_of_adj G hF (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self sA (insert v ({z} : Finset V))))))) hg1sA
      · exact isConnectedSet_insert_of_adj G hF (mem_insert_self sB (insert a (insert b (insert w (insert sA (insert v ({z} : Finset V))))))) hg1sB
      · exact isConnectedSet_insert_of_adj G hF (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))))))) hg1z
    have hD_dom : IsDomSet G D := by
      intro v0
      by_cases hvz0 : v0 = z
      · exact ⟨z, by simp [D], by rw [hvz0]; exact mem_insert_self z (G.neighborFinset z)⟩
      · by_cases hvv : v0 = v
        · exact ⟨v, by simp [D], by rw [hvv]; exact mem_insert_self v (G.neighborFinset v)⟩
        · by_cases hvsA0 : v0 = sA
          · exact ⟨sA, by simp [D], by rw [hvsA0]; exact mem_insert_self sA (G.neighborFinset sA)⟩
          · by_cases hvw0 : v0 = w
            · exact ⟨w, by simp [D], by rw [hvw0]; exact mem_insert_self w (G.neighborFinset w)⟩
            · by_cases hvb0 : v0 = b
              · exact ⟨b, by simp [D], by rw [hvb0]; exact mem_insert_self b (G.neighborFinset b)⟩
              · by_cases hva0 : v0 = a
                · exact ⟨a, by simp [D], by rw [hva0]; exact mem_insert_self a (G.neighborFinset a)⟩
                · by_cases hvsB0 : v0 = sB
                  · exact ⟨sB, by simp [D], by rw [hvsB0]; exact mem_insert_self sB (G.neighborFinset sB)⟩
                  · by_cases hvg1 : v0 = g1
                    · exact ⟨g1, by simp [D], by rw [hvg1]; exact mem_insert_self g1 (G.neighborFinset g1)⟩
                    · have hvS : v0 ∉ S := by
                        intro h
                        rw [hSAB] at h
                        rcases Finset.mem_insert.mp h with rfl | hx2
                        · exact hvsA0 rfl
                        · exact hvsB0 (Finset.mem_singleton.mp hx2)
                      have hvn : v0 ≠ z ∧ v0 ∉ S := ⟨hvz0, hvS⟩
                      let t : Fin 3 := f ⟨v0, hvn⟩
                      have hvt : v0 ∈ fib t := by
                        dsimp only [fib, delZ_s4_cutFiber]
                        refine mem_filter.mpr ⟨mem_univ v0, ⟨hvn, rfl⟩⟩
                      by_cases ht3 : t = i3
                      · rcases hdom3AB' v0 (ht3 ▸ hvt) with hvsA' | hvsB'
                        · exact ⟨sA, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 sA).mpr hvsA')⟩
                        · exact ⟨sB, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 sB).mpr hvsB')⟩
                      · by_cases ht5b : t = i5b
                        · have hvi5 : v0 ∈ fib i5b := ht5b ▸ hvt
                          have hdom : G.Adj v0 z ∨ G.Adj v0 sA ∨ G.Adj v0 sB ∨ G.Adj v0 w := by
                            by_contra hmiss; push Not at hmiss
                            have hvg' := delZ_s4_bad_univ5 G z hrest sA sB S hSAB (fib i5b) hi5b_le5 (hzF i5b) (hclosed i5b) v0 w hvi5 hw5b' hvw0 hmiss.2.1 hmiss.2.2.1 hmiss.1
                            exact hmiss.2.2.2 hvg'
                          rcases hdom with hvz' | hvsA' | hvsB' | hvg'
                          · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 z).mpr hvz')⟩
                          · exact ⟨sA, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 sA).mpr hvsA')⟩
                          · exact ⟨sB, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 sB).mpr hvsB')⟩
                          · exact ⟨w, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 w).mpr hvg')⟩
                        · have ht5a : t = i5a := by
                            by_contra ht5a'
                            have hdist : t.val ≠ i3.val ∧ t.val ≠ i5a.val ∧ t.val ≠ i5b.val := by
                              constructor
                              · intro h; exact ht3 (Fin.eq_of_val_eq h)
                              constructor
                              · intro h; exact ht5a' (Fin.eq_of_val_eq h)
                              · intro h; exact ht5b (Fin.eq_of_val_eq h)
                            omega
                          have hvi5 : v0 ∈ fib i5a := ht5a ▸ hvt
                          have hdom : G.Adj v0 z ∨ G.Adj v0 sA ∨ G.Adj v0 sB ∨ G.Adj v0 g1 := by
                            by_contra hmiss; push Not at hmiss
                            have hvg' := delZ_s4_bad_univ5 G z hrest sA sB S hSAB (fib i5a) hi5a_le5 (hzF i5a) (hclosed i5a) v0 g1 hvi5 hg1 hvg1 hmiss.2.1 hmiss.2.2.1 hmiss.1
                            exact hmiss.2.2.2 hvg'
                          rcases hdom with hvz' | hvsA' | hvsB' | hvg'
                          · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 z).mpr hvz')⟩
                          · exact ⟨sA, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 sA).mpr hvsA')⟩
                          · exact ⟨sB, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 sB).mpr hvsB')⟩
                          · exact ⟨g1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v0 g1).mpr hvg')⟩
    exact hcds D hD_card hD_conn hD_dom

/-- `(3,5,5) ¬s₁~s₂`, no double vertex: dispatch mixed / single-type 1-hop / single-type 2-hop. -/
private lemma delZ_s4_k2_n16_355_nots12_nodouble_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8) (hn16 : Fintype.card V = 16)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V))
    (i3 i5a i5b : Fin 3)
    (h3 : (delZ_s4_cutFiber z S f i3).card = 3)
    (h5a : (delZ_s4_cutFiber z S f i5a).card = 5)
    (h5b : (delZ_s4_cutFiber z S f i5b).card = 5)
    (hi5a_ne : i5a ≠ i5b)
    (hdom3 : ∀ v ∈ delZ_s4_cutFiber z S f i3, G.Adj v s1 ∨ G.Adj v s2)
    (hfind : (∃ v1 v2 : V, v1 ∈ delZ_s4_cutFiber z S f i3 ∧ v2 ∈ delZ_s4_cutFiber z S f i3 ∧
        G.Adj v1 s1 ∧ G.Adj v2 s2 ∧ G.Adj v1 z ∧ G.Adj v2 z) ∨
      (∃ i : Fin 3, ∃ v w a : V, (i = i5a ∨ i = i5b) ∧ v ∈ delZ_s4_cutFiber z S f i3 ∧
        w ∈ delZ_s4_cutFiber z S f i ∧ a ∈ delZ_s4_cutFiber z S f i ∧ G.Adj v z ∧
        ((G.Adj v s1 ∧ G.Adj w s1 ∧ G.Adj a s2) ∨ (G.Adj v s2 ∧ G.Adj w s2 ∧ G.Adj a s1)) ∧
        (G.Adj w a ∨ ∃ b ∈ delZ_s4_cutFiber z S f i, G.Adj w b ∧ G.Adj a b))) : False := by
  classical
  rcases hfind with hmixed | hsingle
  · obtain ⟨v1, v2, hv1, hv2, h1, h2, hv1z, hv2z⟩ := hmixed
    exact delZ_s4_k2_n16_355_nots12_mixed_contra G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno s1 s2 hS_eq i3 i5a i5b h3 h5a h5b hi5a_ne hdom3 v1 v2 hv1 hv2 h1 h2 hv1z hv2z
  · obtain ⟨i, v, w, a, hieq, hv, hw, ha, hvz, horient, hbridge⟩ := hsingle
    rcases horient with h1 | h2
    · rcases hbridge with hwa | hb2
      · exact delZ_s4_k2_n16_355_nots12_single1_contra G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno s1 s2 hS_eq i3 i5a i5b h3 h5a h5b hi5a_ne hdom3 i hieq v w a hv hw ha hvz h1.1 h1.2.1 h1.2.2 hwa
      · obtain ⟨b, hbi, hwb, hab⟩ := hb2
        exact delZ_s4_k2_n16_355_nots12_single2_contra G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno s1 s2 hS_eq i3 i5a i5b h3 h5a h5b hi5a_ne hdom3 i hieq v w b a hv hw hbi ha hvz h1.1 h1.2.1 h1.2.2 hwb hab
    · rcases hbridge with hwa | hb2
      · exact delZ_s4_k2_n16_355_nots12_single1_contra G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno s2 s1 (hS_eq.trans (by ext x; simp [Finset.mem_insert, Finset.mem_singleton, or_comm])) i3 i5a i5b h3 h5a h5b hi5a_ne (fun v hv => (hdom3 v hv).elim (fun h => Or.inr h) (fun h => Or.inl h)) i hieq v w a hv hw ha hvz h2.1 h2.2.1 h2.2.2 hwa
      · obtain ⟨b, hbi, hwb, hab⟩ := hb2
        exact delZ_s4_k2_n16_355_nots12_single2_contra G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno s2 s1 (hS_eq.trans (by ext x; simp [Finset.mem_insert, Finset.mem_singleton, or_comm])) i3 i5a i5b h3 h5a h5b hi5a_ne (fun v hv => (hdom3 v hv).elim (fun h => Or.inr h) (fun h => Or.inl h)) i hieq v w b a hv hw hbi ha hvz h2.1 h2.2.1 h2.2.2 hwb hab

/-- `(3,5,5) ¬s₁~s₂`, `z` near (`z~s₁`, `z~s₂`, or a good neighbor of `z`). -/
theorem delZ_s4_k2_n16_355_nots12_zconn_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn16 : Fintype.card V = 16)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hge3 : ∀ i : Fin 3, 3 ≤ (delZ_s4_cutFiber z S f i).card)
    (htwo5 : ∃ i j : Fin 3, i ≠ j ∧ (delZ_s4_cutFiber z S f i).card = 5 ∧ (delZ_s4_cutFiber z S f j).card = 5)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V))
    (hns12 : ¬ G.Adj s1 s2)
    (hz_near : G.Adj z s1 ∨ G.Adj z s2 ∨ (∃ w : V, G.Adj z w ∧ (G.Adj w s1 ∨ G.Adj w s2))) : False := by
  classical
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hsum : ∑ i : Fin 3, (fib i).card = 13 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h13 : Fintype.card V - 1 - S.card = 13 := by omega
    simpa [fib] using h.trans h13
  have hcds : ∀ (D : Finset V), D.card ≤ 8 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hs2F : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S
  obtain ⟨i5a, i5b, hi5a_ne, h5a, h5b⟩ := htwo5
  have h5a' : (fib i5a).card = 5 := by simpa [fib] using h5a
  have h5b' : (fib i5b).card = 5 := by simpa [fib] using h5b
  have hi5a_le5 : (fib i5a).card ≤ 5 := by omega
  have hi5b_le5 : (fib i5b).card ≤ 5 := by omega
  have hi5a_mem : i5a ∈ Finset.univ.erase i5b := Finset.mem_erase.mpr ⟨hi5a_ne, mem_univ i5a⟩
  have herase_i3 : ((Finset.univ.erase i5b).erase i5a).card = 1 := by
    rw [Finset.card_erase_of_mem hi5a_mem, Finset.card_erase_of_mem (mem_univ i5b), card_univ, Fintype.card_fin]
  obtain ⟨i3, hi3_eq⟩ := Finset.card_eq_one.mp herase_i3
  have hi3_mem : i3 ∈ (Finset.univ.erase i5b).erase i5a := by rw [hi3_eq]; exact mem_singleton_self i3
  have hi3_ne_i5a : i3 ≠ i5a := (Finset.mem_erase.mp hi3_mem).1
  have hi3_ne_i5b : i3 ≠ i5b := (Finset.mem_erase.mp (Finset.mem_erase.mp hi3_mem).2).1
  have hsum_all : (fib i5a).card + (fib i5b).card + (fib i3).card = 13 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i5b)
    rw [hsum] at h1
    have h2 := Finset.add_sum_erase (Finset.univ.erase i5b) (fun t => (fib t).card) hi5a_mem
    rw [hi3_eq] at h2
    have h3 : ∑ t ∈ ({i3} : Finset (Fin 3)), (fib t).card = (fib i3).card := by simp
    rw [h3] at h2
    omega
  have hi3_3 : (fib i3).card = 3 := by
    rw [h5a', h5b'] at hsum_all
    have hge := hge3 i3
    omega
  have hdom3 : ∀ v ∈ fib i3, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib i3) hi3_3 (hzF i3) (hclosed i3) v hv
  have h5a_nonempty : (fib i5a).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib i5a).card)
  obtain ⟨x1, hx1⟩ := h5a_nonempty
  obtain ⟨g1, hg1, b1, hb1, hg1b1⟩ := delZ_s4_exists_edge_leaving G hConn (fib i5a) hx1 (hzF i5a)
  have hgood_g1 : G.Adj g1 s1 ∨ G.Adj g1 s2 ∨ G.Adj g1 z := by
    have hc := hclosed i5a g1 hg1 b1 hg1b1
    rcases hc with hF | hS | hz
    · exact False.elim (hb1 hF)
    · rw [hS_eq] at hS
      rcases Finset.mem_insert.mp hS with h1 | h2
      · exact Or.inl (h1 ▸ hg1b1)
      · have h2' : b1 = s2 := Finset.mem_singleton.mp h2
        exact Or.inr (Or.inl (h2' ▸ hg1b1))
    · exact Or.inr (Or.inr (hz ▸ hg1b1))
  have h5b_nonempty : (fib i5b).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib i5b).card)
  obtain ⟨x2, hx2⟩ := h5b_nonempty
  obtain ⟨g2, hg2, b2, hb2, hg2b2⟩ := delZ_s4_exists_edge_leaving G hConn (fib i5b) hx2 (hzF i5b)
  have hgood_g2 : G.Adj g2 s1 ∨ G.Adj g2 s2 ∨ G.Adj g2 z := by
    have hc := hclosed i5b g2 hg2 b2 hg2b2
    rcases hc with hF | hS | hz
    · exact False.elim (hb2 hF)
    · rw [hS_eq] at hS
      rcases Finset.mem_insert.mp hS with h1 | h2
      · exact Or.inl (h1 ▸ hg2b2)
      · have h2' : b2 = s2 := Finset.mem_singleton.mp h2
        exact Or.inr (Or.inl (h2' ▸ hg2b2))
    · exact Or.inr (Or.inr (hz ▸ hg2b2))
  have hfind := delZ_s4_k2_n16_355_nots12_finder G hConn z hrest hdz hn16 S hzS hS2 f hf hno s1 s2 hS_eq hns12 i3 i5a i5b hi3_3 (by simpa [fib] using h5a) (by simpa [fib] using h5b) hi5a_ne (by simpa [fib] using hdom3)
  rcases hfind with hdouble | hnodouble
  · obtain ⟨d, hd1, hd2⟩ := hdouble
    have hdom6 : ∀ (D : Finset V) (hzD : z ∈ D) (hdD : d ∈ D) (hs1D : s1 ∈ D) (hs2D : s2 ∈ D) (hg1D : g1 ∈ D) (hg2D : g2 ∈ D), IsDomSet G D := by
      intro D hzD hdD hs1D hs2D hg1D hg2D v
      by_cases hvz : v = z
      · exact ⟨z, hzD, by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
      · by_cases hvd : v = d
        · exact ⟨d, hdD, by rw [hvd]; exact mem_insert_self d (G.neighborFinset d)⟩
        · by_cases hvs1 : v = s1
          · exact ⟨s1, hs1D, by rw [hvs1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
          · by_cases hvs2 : v = s2
            · exact ⟨s2, hs2D, by rw [hvs2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
            · by_cases hvg1 : v = g1
              · exact ⟨g1, hg1D, by rw [hvg1]; exact mem_insert_self g1 (G.neighborFinset g1)⟩
              · by_cases hvg2 : v = g2
                · exact ⟨g2, hg2D, by rw [hvg2]; exact mem_insert_self g2 (G.neighborFinset g2)⟩
                · have hvS : v ∉ S := by
                    intro h
                    rw [hS_eq] at h
                    rcases Finset.mem_insert.mp h with rfl | hx2
                    · exact hvs1 rfl
                    · exact hvs2 (Finset.mem_singleton.mp hx2)
                  have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                  let t : Fin 3 := f ⟨v, hvn⟩
                  have hvt : v ∈ fib t := by
                    dsimp only [fib, delZ_s4_cutFiber]
                    refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                  by_cases ht3 : t = i3
                  · rcases hdom3 v (ht3 ▸ hvt) with hvs1' | hvs2'
                    · exact ⟨s1, hs1D, mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1')⟩
                    · exact ⟨s2, hs2D, mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2')⟩
                  · by_cases ht5a : t = i5a
                    · have hvi5 : v ∈ fib i5a := ht5a ▸ hvt
                      have hdom : G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v g1 := by
                        by_contra hmiss; push Not at hmiss
                        have hvg' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib i5a) hi5a_le5 (hzF i5a) (hclosed i5a) v g1 hvi5 hg1 hvg1 hmiss.2.1 hmiss.2.2.1 hmiss.1
                        exact hmiss.2.2.2 hvg'
                      rcases hdom with hvz' | hvs1' | hvs2' | hvg'
                      · exact ⟨z, hzD, mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                      · exact ⟨s1, hs1D, mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1')⟩
                      · exact ⟨s2, hs2D, mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2')⟩
                      · exact ⟨g1, hg1D, mem_insert_of_mem ((G.mem_neighborFinset v g1).mpr hvg')⟩
                    · have ht5b : t = i5b := by
                        by_contra ht5b'
                        have hdist : t.val ≠ i3.val ∧ t.val ≠ i5a.val ∧ t.val ≠ i5b.val := by
                          constructor
                          · intro h; exact ht3 (Fin.eq_of_val_eq h)
                          constructor
                          · intro h; exact ht5a (Fin.eq_of_val_eq h)
                          · intro h; exact ht5b' (Fin.eq_of_val_eq h)
                        omega
                      have hvi5 : v ∈ fib i5b := ht5b ▸ hvt
                      have hdom : G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v g2 := by
                        by_contra hmiss; push Not at hmiss
                        have hvg' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib i5b) hi5b_le5 (hzF i5b) (hclosed i5b) v g2 hvi5 hg2 hvg2 hmiss.2.1 hmiss.2.2.1 hmiss.1
                        exact hmiss.2.2.2 hvg'
                      rcases hdom with hvz' | hvs1' | hvs2' | hvg'
                      · exact ⟨z, hzD, mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                      · exact ⟨s1, hs1D, mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1')⟩
                      · exact ⟨s2, hs2D, mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2')⟩
                      · exact ⟨g2, hg2D, mem_insert_of_mem ((G.mem_neighborFinset v g2).mpr hvg')⟩
    rcases hz_near with hzs1 | hzs2 | hzw
    · let D : Finset V := insert g2 (insert g1 (insert s2 (insert d (insert s1 ({z} : Finset V)))))
      have hD_card : D.card ≤ 8 := by
        dsimp only [D]
        have c1 := card_insert_le g2 (insert g1 (insert s2 (insert d (insert s1 ({z} : Finset V)))))
        have c2 := card_insert_le g1 (insert s2 (insert d (insert s1 ({z} : Finset V))))
        have c3 := card_insert_le s2 (insert d (insert s1 ({z} : Finset V)))
        have c4 := card_insert_le d (insert s1 ({z} : Finset V))
        have c5 := card_insert_le s1 ({z} : Finset V)
        rw [card_singleton] at c5; omega
      have hD_conn : IsConnectedSet G D := by
        have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
        have hA := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzs1.symm
        have hB := isConnectedSet_insert_of_adj G hA (mem_insert_self s1 ({z} : Finset V)) hd1
        have hC := isConnectedSet_insert_of_adj G hB (mem_insert_self d (insert s1 ({z} : Finset V))) hd2.symm
        rcases hgood_g1 with hg1s1 | hg1s2 | hg1z
        · have hE := isConnectedSet_insert_of_adj G hC (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 ({z} : Finset V)))) hg1s1
          rcases hgood_g2 with hg2s1 | hg2s2 | hg2z
          · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 ({z} : Finset V))))) hg2s1
          · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_self s2 (insert d (insert s1 ({z} : Finset V))))) hg2s2
          · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))))) hg2z
        · have hE := isConnectedSet_insert_of_adj G hC (mem_insert_self s2 (insert d (insert s1 ({z} : Finset V)))) hg1s2
          rcases hgood_g2 with hg2s1 | hg2s2 | hg2z
          · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 ({z} : Finset V))))) hg2s1
          · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_self s2 (insert d (insert s1 ({z} : Finset V))))) hg2s2
          · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))))) hg2z
        · have hE := isConnectedSet_insert_of_adj G hC (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z)))) hg1z
          rcases hgood_g2 with hg2s1 | hg2s2 | hg2z
          · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 ({z} : Finset V))))) hg2s1
          · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_self s2 (insert d (insert s1 ({z} : Finset V))))) hg2s2
          · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))))) hg2z
      exact hcds D hD_card hD_conn (hdom6 D (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]))
    · let D : Finset V := insert g2 (insert g1 (insert s1 (insert d (insert s2 ({z} : Finset V)))))
      have hD_card : D.card ≤ 8 := by
        dsimp only [D]
        have c1 := card_insert_le g2 (insert g1 (insert s1 (insert d (insert s2 ({z} : Finset V)))))
        have c2 := card_insert_le g1 (insert s1 (insert d (insert s2 ({z} : Finset V))))
        have c3 := card_insert_le s1 (insert d (insert s2 ({z} : Finset V)))
        have c4 := card_insert_le d (insert s2 ({z} : Finset V))
        have c5 := card_insert_le s2 ({z} : Finset V)
        rw [card_singleton] at c5; omega
      have hD_conn : IsConnectedSet G D := by
        have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
        have hA := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzs2.symm
        have hB := isConnectedSet_insert_of_adj G hA (mem_insert_self s2 ({z} : Finset V)) hd2
        have hC := isConnectedSet_insert_of_adj G hB (mem_insert_self d (insert s2 ({z} : Finset V))) hd1.symm
        rcases hgood_g1 with hg1s1 | hg1s2 | hg1z
        · have hE := isConnectedSet_insert_of_adj G hC (mem_insert_self s1 (insert d (insert s2 ({z} : Finset V)))) hg1s1
          rcases hgood_g2 with hg2s1 | hg2s2 | hg2z
          · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_self s1 (insert d (insert s2 ({z} : Finset V))))) hg2s1
          · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s2 ({z} : Finset V))))) hg2s2
          · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))))) hg2z
        · have hE := isConnectedSet_insert_of_adj G hC (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s2 ({z} : Finset V)))) hg1s2
          rcases hgood_g2 with hg2s1 | hg2s2 | hg2z
          · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_self s1 (insert d (insert s2 ({z} : Finset V))))) hg2s1
          · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s2 ({z} : Finset V))))) hg2s2
          · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))))) hg2z
        · have hE := isConnectedSet_insert_of_adj G hC (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z)))) hg1z
          rcases hgood_g2 with hg2s1 | hg2s2 | hg2z
          · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_self s1 (insert d (insert s2 ({z} : Finset V))))) hg2s1
          · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s2 ({z} : Finset V))))) hg2s2
          · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))))) hg2z
      exact hcds D hD_card hD_conn (hdom6 D (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]))
    · obtain ⟨w, hzw, hw⟩ := hzw
      have hdom7 : ∀ (D : Finset V) (hzD : z ∈ D) (hwD : w ∈ D) (hdD : d ∈ D) (hs1D : s1 ∈ D) (hs2D : s2 ∈ D) (hg1D : g1 ∈ D) (hg2D : g2 ∈ D), IsDomSet G D := by
        intro D hzD hwD hdD hs1D hs2D hg1D hg2D v
        by_cases hvz : v = z
        · exact ⟨z, hzD, by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
        · by_cases hvw : v = w
          · exact ⟨w, hwD, by rw [hvw]; exact mem_insert_self w (G.neighborFinset w)⟩
          · by_cases hvd : v = d
            · exact ⟨d, hdD, by rw [hvd]; exact mem_insert_self d (G.neighborFinset d)⟩
            · by_cases hvs1 : v = s1
              · exact ⟨s1, hs1D, by rw [hvs1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
              · by_cases hvs2 : v = s2
                · exact ⟨s2, hs2D, by rw [hvs2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
                · by_cases hvg1 : v = g1
                  · exact ⟨g1, hg1D, by rw [hvg1]; exact mem_insert_self g1 (G.neighborFinset g1)⟩
                  · by_cases hvg2 : v = g2
                    · exact ⟨g2, hg2D, by rw [hvg2]; exact mem_insert_self g2 (G.neighborFinset g2)⟩
                    · have hvS : v ∉ S := by
                        intro h
                        rw [hS_eq] at h
                        rcases Finset.mem_insert.mp h with rfl | hx2
                        · exact hvs1 rfl
                        · exact hvs2 (Finset.mem_singleton.mp hx2)
                      have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                      let t : Fin 3 := f ⟨v, hvn⟩
                      have hvt : v ∈ fib t := by
                        dsimp only [fib, delZ_s4_cutFiber]
                        refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                      by_cases ht3 : t = i3
                      · rcases hdom3 v (ht3 ▸ hvt) with hvs1' | hvs2'
                        · exact ⟨s1, hs1D, mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1')⟩
                        · exact ⟨s2, hs2D, mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2')⟩
                      · by_cases ht5a : t = i5a
                        · have hvi5 : v ∈ fib i5a := ht5a ▸ hvt
                          have hdom : G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v g1 := by
                            by_contra hmiss; push Not at hmiss
                            have hvg' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib i5a) hi5a_le5 (hzF i5a) (hclosed i5a) v g1 hvi5 hg1 hvg1 hmiss.2.1 hmiss.2.2.1 hmiss.1
                            exact hmiss.2.2.2 hvg'
                          rcases hdom with hvz' | hvs1' | hvs2' | hvg'
                          · exact ⟨z, hzD, mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                          · exact ⟨s1, hs1D, mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1')⟩
                          · exact ⟨s2, hs2D, mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2')⟩
                          · exact ⟨g1, hg1D, mem_insert_of_mem ((G.mem_neighborFinset v g1).mpr hvg')⟩
                        · have ht5b : t = i5b := by
                            by_contra ht5b'
                            have hdist : t.val ≠ i3.val ∧ t.val ≠ i5a.val ∧ t.val ≠ i5b.val := by
                              constructor
                              · intro h; exact ht3 (Fin.eq_of_val_eq h)
                              constructor
                              · intro h; exact ht5a (Fin.eq_of_val_eq h)
                              · intro h; exact ht5b' (Fin.eq_of_val_eq h)
                            omega
                          have hvi5 : v ∈ fib i5b := ht5b ▸ hvt
                          have hdom : G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v g2 := by
                            by_contra hmiss; push Not at hmiss
                            have hvg' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib i5b) hi5b_le5 (hzF i5b) (hclosed i5b) v g2 hvi5 hg2 hvg2 hmiss.2.1 hmiss.2.2.1 hmiss.1
                            exact hmiss.2.2.2 hvg'
                          rcases hdom with hvz' | hvs1' | hvs2' | hvg'
                          · exact ⟨z, hzD, mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                          · exact ⟨s1, hs1D, mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1')⟩
                          · exact ⟨s2, hs2D, mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2')⟩
                          · exact ⟨g2, hg2D, mem_insert_of_mem ((G.mem_neighborFinset v g2).mpr hvg')⟩
      rcases hw with hw1 | hw2
      · let D : Finset V := insert g2 (insert g1 (insert s2 (insert d (insert s1 (insert w ({z} : Finset V))))))
        have hD_card : D.card ≤ 8 := by
          dsimp only [D]
          have c1 := card_insert_le g2 (insert g1 (insert s2 (insert d (insert s1 (insert w ({z} : Finset V))))))
          have c2 := card_insert_le g1 (insert s2 (insert d (insert s1 (insert w ({z} : Finset V)))))
          have c3 := card_insert_le s2 (insert d (insert s1 (insert w ({z} : Finset V))))
          have c4 := card_insert_le d (insert s1 (insert w ({z} : Finset V)))
          have c5 := card_insert_le s1 (insert w ({z} : Finset V))
          have c6 := card_insert_le w ({z} : Finset V)
          rw [card_singleton] at c6; omega
        have hD_conn : IsConnectedSet G D := by
          have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
          have hA := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzw.symm
          have hB := isConnectedSet_insert_of_adj G hA (mem_insert_self w ({z} : Finset V)) hw1.symm
          have hC := isConnectedSet_insert_of_adj G hB (mem_insert_self s1 (insert w ({z} : Finset V))) hd1
          have hD' := isConnectedSet_insert_of_adj G hC (mem_insert_self d (insert s1 (insert w ({z} : Finset V)))) hd2.symm
          rcases hgood_g1 with hg1s1 | hg1s2 | hg1z
          · have hE := isConnectedSet_insert_of_adj G hD' (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 (insert w ({z} : Finset V))))) hg1s1
            rcases hgood_g2 with hg2s1 | hg2s2 | hg2z
            · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 (insert w ({z} : Finset V)))))) hg2s1
            · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_self s2 (insert d (insert s1 (insert w ({z} : Finset V)))))) hg2s2
            · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z)))))) hg2z
          · have hE := isConnectedSet_insert_of_adj G hD' (mem_insert_self s2 (insert d (insert s1 (insert w ({z} : Finset V))))) hg1s2
            rcases hgood_g2 with hg2s1 | hg2s2 | hg2z
            · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 (insert w ({z} : Finset V)))))) hg2s1
            · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_self s2 (insert d (insert s1 (insert w ({z} : Finset V)))))) hg2s2
            · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z)))))) hg2z
          · have hE := isConnectedSet_insert_of_adj G hD' (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))))) hg1z
            rcases hgood_g2 with hg2s1 | hg2s2 | hg2z
            · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 (insert w ({z} : Finset V)))))) hg2s1
            · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_self s2 (insert d (insert s1 (insert w ({z} : Finset V)))))) hg2s2
            · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z)))))) hg2z
        exact hcds D hD_card hD_conn (hdom7 D (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]))
      · let D : Finset V := insert g2 (insert g1 (insert s1 (insert d (insert s2 (insert w ({z} : Finset V))))))
        have hD_card : D.card ≤ 8 := by
          dsimp only [D]
          have c1 := card_insert_le g2 (insert g1 (insert s1 (insert d (insert s2 (insert w ({z} : Finset V))))))
          have c2 := card_insert_le g1 (insert s1 (insert d (insert s2 (insert w ({z} : Finset V)))))
          have c3 := card_insert_le s1 (insert d (insert s2 (insert w ({z} : Finset V))))
          have c4 := card_insert_le d (insert s2 (insert w ({z} : Finset V)))
          have c5 := card_insert_le s2 (insert w ({z} : Finset V))
          have c6 := card_insert_le w ({z} : Finset V)
          rw [card_singleton] at c6; omega
        have hD_conn : IsConnectedSet G D := by
          have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
          have hA := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzw.symm
          have hB := isConnectedSet_insert_of_adj G hA (mem_insert_self w ({z} : Finset V)) hw2.symm
          have hC := isConnectedSet_insert_of_adj G hB (mem_insert_self s2 (insert w ({z} : Finset V))) hd2
          have hD' := isConnectedSet_insert_of_adj G hC (mem_insert_self d (insert s2 (insert w ({z} : Finset V)))) hd1.symm
          rcases hgood_g1 with hg1s1 | hg1s2 | hg1z
          · have hE := isConnectedSet_insert_of_adj G hD' (mem_insert_self s1 (insert d (insert s2 (insert w ({z} : Finset V))))) hg1s1
            rcases hgood_g2 with hg2s1 | hg2s2 | hg2z
            · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_self s1 (insert d (insert s2 (insert w ({z} : Finset V)))))) hg2s1
            · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s2 (insert w ({z} : Finset V)))))) hg2s2
            · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z)))))) hg2z
          · have hE := isConnectedSet_insert_of_adj G hD' (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s2 (insert w ({z} : Finset V))))) hg1s2
            rcases hgood_g2 with hg2s1 | hg2s2 | hg2z
            · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_self s1 (insert d (insert s2 (insert w ({z} : Finset V)))))) hg2s1
            · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s2 (insert w ({z} : Finset V)))))) hg2s2
            · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z)))))) hg2z
          · have hE := isConnectedSet_insert_of_adj G hD' (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))))) hg1z
            rcases hgood_g2 with hg2s1 | hg2s2 | hg2z
            · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_self s1 (insert d (insert s2 (insert w ({z} : Finset V)))))) hg2s1
            · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s2 (insert w ({z} : Finset V)))))) hg2s2
            · exact isConnectedSet_insert_of_adj G hE (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z)))))) hg2z
        exact hcds D hD_card hD_conn (hdom7 D (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]))
  · exact delZ_s4_k2_n16_355_nots12_nodouble_contra G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno s1 s2 hS_eq i3 i5a i5b hi3_3 (by simpa [fib] using h5a) (by simpa [fib] using h5b) hi5a_ne (by simpa [fib] using hdom3) hnodouble

/-- `(3,5,5) ¬s₁~s₂`, `z` far with a double vertex `d~s₁∧d~s₂`: size-5 `u~g` bridge plus `d`. -/
private lemma delZ_s4_k2_n16_355_nots12_nogood_double_bridge (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn16 : Fintype.card V = 16)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V))
    (d : V) (hd1 : G.Adj d s1) (hd2 : G.Adj d s2)
    (hz_nogood : ∀ w : V, G.Adj z w → ¬ (G.Adj w s1 ∨ G.Adj w s2))
    (i3 istar iother : Fin 3)
    (h3 : (delZ_s4_cutFiber z S f i3).card = 3)
    (hstar : (delZ_s4_cutFiber z S f istar).card = 5)
    (hother : (delZ_s4_cutFiber z S f iother).card = 5)
    (hstar_ne_other : istar ≠ iother)
    (hdom3 : ∀ v ∈ delZ_s4_cutFiber z S f i3, G.Adj v s1 ∨ G.Adj v s2)
    (u g gother : V)
    (hustar : u ∈ delZ_s4_cutFiber z S f istar) (hzu : G.Adj z u)
    (hgstar : g ∈ delZ_s4_cutFiber z S f istar) (hggood : G.Adj g s1 ∨ G.Adj g s2)
    (hgother : gother ∈ delZ_s4_cutFiber z S f iother)
    (hgood_other : G.Adj gother s1 ∨ G.Adj gother s2 ∨ G.Adj gother z) : False := by
  classical
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hsum : ∑ i : Fin 3, (fib i).card = 13 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h13 : Fintype.card V - 1 - S.card = 13 := by omega
    simpa [fib] using h.trans h13
  have hcds : ∀ (D : Finset V), D.card ≤ 8 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hs2F : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S
  have h3' : (fib i3).card = 3 := by simpa [fib] using h3
  have hstar' : (fib istar).card = 5 := by simpa [fib] using hstar
  have hother' : (fib iother).card = 5 := by simpa [fib] using hother
  have hstar_le5 : (fib istar).card ≤ 5 := by omega
  have hother_le5 : (fib iother).card ≤ 5 := by omega
  have hstar_ne_i3 : istar ≠ i3 := fun h => by
    have : (fib i3).card = 5 := h.symm ▸ hstar'; rw [h3'] at this; omega
  have hiother_ne_i3 : iother ≠ i3 := fun h => by
    have : (fib i3).card = 5 := h.symm ▸ hother'; rw [h3'] at this; omega
  have huz : u ≠ z := hzu.ne.symm
  have hu_bad : ¬ G.Adj u s1 ∧ ¬ G.Adj u s2 := by simpa [not_or] using hz_nogood u hzu
  have hdom3' : ∀ v ∈ fib i3, G.Adj v s1 ∨ G.Adj v s2 := fun v hv => hdom3 v (by simpa [fib] using hv)
  have hustar' : u ∈ fib istar := by simpa [fib] using hustar
  have hgstar' : g ∈ fib istar := by simpa [fib] using hgstar
  have hgother' : gother ∈ fib iother := by simpa [fib] using hgother
  have hdomstar : ∀ v ∈ fib istar, G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v g := fun v hv => by
    by_cases hvg : v = g
    · rw [hvg]
      rcases hggood with h1 | h2
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
    · by_cases hgood : G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2
      · exact hgood.elim (fun hz => Or.inl hz) (fun h => h.elim (fun h1 => Or.inr (Or.inl h1)) (fun h2 => Or.inr (Or.inr (Or.inl h2))))
      · push_neg at hgood
        have hvg' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib istar) hstar_le5 (hzF istar) (hclosed istar) v g hv hgstar' hvg hgood.2.1 hgood.2.2 hgood.1
        exact Or.inr (Or.inr (Or.inr hvg'))
  have hdomother : ∀ v ∈ fib iother, G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v gother := fun v hv => by
    by_cases hvg : v = gother
    · rw [hvg]
      rcases hgood_other with h1 | h2 | hz
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inl hz
    · by_cases hgood : G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2
      · exact hgood.elim (fun hz => Or.inl hz) (fun h => h.elim (fun h1 => Or.inr (Or.inl h1)) (fun h2 => Or.inr (Or.inr (Or.inl h2))))
      · push_neg at hgood
        have hvg' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib iother) hother_le5 (hzF iother) (hclosed iother) v gother hv hgother' hvg hgood.2.1 hgood.2.2 hgood.1
        exact Or.inr (Or.inr (Or.inr hvg'))
  by_cases hug : G.Adj u g
  · let D : Finset V := insert gother (insert s2 (insert d (insert s1 (insert g (insert u ({z} : Finset V))))))
    have hD_card : D.card ≤ 8 := by
      dsimp only [D]
      have c1 := card_insert_le gother (insert s2 (insert d (insert s1 (insert g (insert u ({z} : Finset V))))))
      have c2 := card_insert_le s2 (insert d (insert s1 (insert g (insert u ({z} : Finset V)))))
      have c3 := card_insert_le d (insert s1 (insert g (insert u ({z} : Finset V))))
      have c4 := card_insert_le s1 (insert g (insert u ({z} : Finset V)))
      have c5 := card_insert_le g (insert u ({z} : Finset V))
      have c6 := card_insert_le u ({z} : Finset V)
      rw [card_singleton] at c6; omega
    have hD_conn : IsConnectedSet G D := by
      have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
      have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzu.symm
      have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self u ({z} : Finset V)) hug.symm
      rcases hggood with hgs1 | hgs2
      · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self g (insert u ({z} : Finset V))) hgs1.symm
        have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self s1 (insert g (insert u ({z} : Finset V)))) hd1
        have h5 := isConnectedSet_insert_of_adj G h4 (mem_insert_self d (insert s1 (insert g (insert u ({z} : Finset V))))) hd2.symm
        rcases hgood_other with hgs1' | hgs2' | hgz'
        · exact isConnectedSet_insert_of_adj G h5 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 (insert g (insert u ({z} : Finset V)))))) hgs1'
        · exact isConnectedSet_insert_of_adj G h5 (mem_insert_self s2 (insert d (insert s1 (insert g (insert u ({z} : Finset V)))))) hgs2'
        · exact isConnectedSet_insert_of_adj G h5 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z)))))) hgz'
      · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self g (insert u ({z} : Finset V))) hgs2.symm
        have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self s2 (insert g (insert u ({z} : Finset V)))) hd2
        have h5 : IsConnectedSet G (insert s1 (insert d (insert s2 (insert g (insert u ({z} : Finset V)))))) :=
          isConnectedSet_insert_of_adj G h4 (mem_insert_self d (insert s2 (insert g (insert u ({z} : Finset V))))) hd1.symm
        rw [Finset.insert_comm s1 d (insert s2 (insert g (insert u ({z} : Finset V))))] at h5
        rw [Finset.insert_comm s1 s2 (insert g (insert u ({z} : Finset V)))] at h5
        rw [Finset.insert_comm d s2 (insert s1 (insert g (insert u ({z} : Finset V))))] at h5
        rcases hgood_other with hgs1' | hgs2' | hgz'
        · exact isConnectedSet_insert_of_adj G h5 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 (insert g (insert u ({z} : Finset V)))))) hgs1'
        · exact isConnectedSet_insert_of_adj G h5 (mem_insert_self s2 (insert d (insert s1 (insert g (insert u ({z} : Finset V)))))) hgs2'
        · exact isConnectedSet_insert_of_adj G h5 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z)))))) hgz'
    have hD_dom : IsDomSet G D := by
      intro v
      by_cases hvz : v = z
      · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
      · by_cases hvu : v = u
        · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u (G.neighborFinset u)⟩
        · by_cases hvg : v = g
          · exact ⟨g, by simp [D], by rw [hvg]; exact mem_insert_self g (G.neighborFinset g)⟩
          · by_cases hvd : v = d
            · exact ⟨d, by simp [D], by rw [hvd]; exact mem_insert_self d (G.neighborFinset d)⟩
            · by_cases hvg0 : v = gother
              · exact ⟨gother, by simp [D], by rw [hvg0]; exact mem_insert_self gother (G.neighborFinset gother)⟩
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
                    by_cases ht3 : t = i3
                    · rcases hdom3' v (ht3 ▸ hvt) with hvs1 | hvs2
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                    · by_cases htstar : t = istar
                      · rcases hdomstar v (htstar ▸ hvt) with hvz' | hvs1 | hvs2 | hvg'
                        · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                        · exact ⟨g, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hvg')⟩
                      · have htother : t = iother := by
                          by_contra htother'
                          have hdist : t.val ≠ i3.val ∧ t.val ≠ istar.val ∧ t.val ≠ iother.val := by
                            constructor
                            · intro h; exact ht3 (Fin.eq_of_val_eq h)
                            constructor
                            · intro h; exact htstar (Fin.eq_of_val_eq h)
                            · intro h; exact htother' (Fin.eq_of_val_eq h)
                          omega
                        rcases hdomother v (htother ▸ hvt) with hvz' | hvs1 | hvs2 | hvg'
                        · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                        · exact ⟨gother, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v gother).mpr hvg')⟩
    exact hcds D hD_card hD_conn hD_dom
  · have hu_internal : 3 ≤ (G.neighborFinset u ∩ fib istar).card := by
      have hu_deg : 4 ≤ (G.neighborFinset u).card := by
        rw [G.card_neighborFinset_eq_degree]; exact hrest u huz
      have hsub : G.neighborFinset u ⊆ (G.neighborFinset u ∩ fib istar) ∪ ({z} : Finset V) := fun w hw => by
        have hadj := (G.mem_neighborFinset u w).mp hw
        have hc := hclosed istar u hustar' w hadj
        rcases hc with hF | hS | hz
        · exact mem_union_left _ (mem_inter.mpr ⟨hw, hF⟩)
        · rw [hS_eq] at hS
          rcases Finset.mem_insert.mp hS with h1 | h2
          · exact False.elim (hu_bad.1 (h1 ▸ hadj))
          · have h2' : w = s2 := Finset.mem_singleton.mp h2
            exact False.elim (hu_bad.2 (h2' ▸ hadj))
        · exact mem_union_right _ (by simp [hz])
      have := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_singleton] at this
      omega
    have hex : ∃ x : V, x ∈ fib istar ∧ G.Adj u x ∧ (G.Adj x s1 ∨ G.Adj x s2 ∨ G.Adj x g) := by
      by_contra hno'; push_neg at hno'
      have h_all_z : ∀ x ∈ fib istar, G.Adj u x → G.Adj x z := fun x hx hux => by
        have hb := hno' x hx hux
        by_cases hxz : G.Adj x z
        · exact hxz
        · have hxg_ne : x ≠ g := fun h => hug (h ▸ hux)
          have hxg' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib istar) hstar_le5 (hzF istar) (hclosed istar) x g hx hgstar' hxg_ne hb.1 hb.2.1 hxz
          exact False.elim (hb.2.2 hxg')
      have hzdeg : 4 ≤ (G.neighborFinset z).card := by
        have hsub : insert u (G.neighborFinset u ∩ fib istar) ⊆ G.neighborFinset z := fun w hw => by
          rw [mem_insert] at hw
          rcases hw with hwu | hwint
          · exact hwu ▸ (G.mem_neighborFinset z u).mpr hzu
          · exact (G.mem_neighborFinset z w).mpr (h_all_z w (mem_inter.mp hwint).2 ((G.mem_neighborFinset u w).mp (mem_inter.mp hwint).1)).symm
        have hun : u ∉ G.neighborFinset u ∩ fib istar := fun h => G.irrefl ((G.mem_neighborFinset u u).mp (mem_inter.mp h).1)
        have hcard : 4 ≤ (insert u (G.neighborFinset u ∩ fib istar)).card := by
          rw [card_insert_of_notMem hun]
          omega
        exact hcard.trans (card_le_card hsub)
      rw [G.card_neighborFinset_eq_degree] at hzdeg
      omega
    obtain ⟨x, hxstar, hux, hxgood⟩ := hex
    let D : Finset V := insert gother (insert g (insert s2 (insert d (insert s1 (insert x (insert u ({z} : Finset V)))))))
    have hD_card : D.card ≤ 8 := by
      dsimp only [D]
      have c1 := card_insert_le gother (insert g (insert s2 (insert d (insert s1 (insert x (insert u ({z} : Finset V)))))))
      have c2 := card_insert_le g (insert s2 (insert d (insert s1 (insert x (insert u ({z} : Finset V))))))
      have c3 := card_insert_le s2 (insert d (insert s1 (insert x (insert u ({z} : Finset V)))))
      have c4 := card_insert_le d (insert s1 (insert x (insert u ({z} : Finset V))))
      have c5 := card_insert_le s1 (insert x (insert u ({z} : Finset V)))
      have c6 := card_insert_le x (insert u ({z} : Finset V))
      have c7 := card_insert_le u ({z} : Finset V)
      rw [card_singleton] at c7; omega
    have hD_conn : IsConnectedSet G D := by
      have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
      have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzu.symm
      have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self u ({z} : Finset V)) hux.symm
      have hbase : IsConnectedSet G (insert g (insert s2 (insert d (insert s1 (insert x (insert u ({z} : Finset V))))))) := by
        rcases hxgood with hxs1 | hxs2 | hxg
        · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self x (insert u ({z} : Finset V))) hxs1.symm
          have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self s1 (insert x (insert u ({z} : Finset V)))) hd1
          have h5 := isConnectedSet_insert_of_adj G h4 (mem_insert_self d (insert s1 (insert x (insert u ({z} : Finset V))))) hd2.symm
          rcases hggood with hgs1 | hgs2
          · exact isConnectedSet_insert_of_adj G h5 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 (insert x (insert u ({z} : Finset V)))))) hgs1
          · exact isConnectedSet_insert_of_adj G h5 (mem_insert_self s2 (insert d (insert s1 (insert x (insert u ({z} : Finset V)))))) hgs2
        · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self x (insert u ({z} : Finset V))) hxs2.symm
          have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self s2 (insert x (insert u ({z} : Finset V)))) hd2
          have h5 : IsConnectedSet G (insert s1 (insert d (insert s2 (insert x (insert u ({z} : Finset V)))))) :=
            isConnectedSet_insert_of_adj G h4 (mem_insert_self d (insert s2 (insert x (insert u ({z} : Finset V))))) hd1.symm
          rw [Finset.insert_comm s1 d (insert s2 (insert x (insert u ({z} : Finset V))))] at h5
          rw [Finset.insert_comm s1 s2 (insert x (insert u ({z} : Finset V)))] at h5
          rw [Finset.insert_comm d s2 (insert s1 (insert x (insert u ({z} : Finset V))))] at h5
          rcases hggood with hgs1 | hgs2
          · exact isConnectedSet_insert_of_adj G h5 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 (insert x (insert u ({z} : Finset V)))))) hgs1
          · exact isConnectedSet_insert_of_adj G h5 (mem_insert_self s2 (insert d (insert s1 (insert x (insert u ({z} : Finset V)))))) hgs2
        · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self x (insert u ({z} : Finset V))) hxg.symm
          rcases hggood with hgs1 | hgs2
          · have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self g (insert x (insert u ({z} : Finset V)))) hgs1.symm
            have h5 := isConnectedSet_insert_of_adj G h4 (mem_insert_self s1 (insert g (insert x (insert u ({z} : Finset V))))) hd1
            have h6 := isConnectedSet_insert_of_adj G h5 (mem_insert_self d (insert s1 (insert g (insert x (insert u ({z} : Finset V)))))) hd2.symm
            rw [Finset.insert_comm s1 g (insert x (insert u ({z} : Finset V)))] at h6
            rw [Finset.insert_comm d g (insert s1 (insert x (insert u ({z} : Finset V))))] at h6
            rw [Finset.insert_comm s2 g (insert d (insert s1 (insert x (insert u ({z} : Finset V)))))] at h6
            exact h6
          · have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self g (insert x (insert u ({z} : Finset V)))) hgs2.symm
            have h5 := isConnectedSet_insert_of_adj G h4 (mem_insert_self s2 (insert g (insert x (insert u ({z} : Finset V))))) hd2
            have h6 : IsConnectedSet G (insert s1 (insert d (insert s2 (insert g (insert x (insert u ({z} : Finset V))))))) :=
              isConnectedSet_insert_of_adj G h5 (mem_insert_self d (insert s2 (insert g (insert x (insert u ({z} : Finset V)))))) hd1.symm
            rw [Finset.insert_comm s1 d (insert s2 (insert g (insert x (insert u ({z} : Finset V)))))] at h6
            rw [Finset.insert_comm s1 s2 (insert g (insert x (insert u ({z} : Finset V))))] at h6
            rw [Finset.insert_comm d s2 (insert s1 (insert g (insert x (insert u ({z} : Finset V)))))] at h6
            rw [Finset.insert_comm s1 g (insert x (insert u ({z} : Finset V)))] at h6
            rw [Finset.insert_comm d g (insert s1 (insert x (insert u ({z} : Finset V))))] at h6
            rw [Finset.insert_comm s2 g (insert d (insert s1 (insert x (insert u ({z} : Finset V)))))] at h6
            exact h6
      rcases hgood_other with hgs1' | hgs2' | hgz'
      · exact isConnectedSet_insert_of_adj G hbase (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 (insert x (insert u ({z} : Finset V))))))) hgs1'
      · exact isConnectedSet_insert_of_adj G hbase (mem_insert_of_mem (mem_insert_self s2 (insert d (insert s1 (insert x (insert u ({z} : Finset V))))))) hgs2'
      · exact isConnectedSet_insert_of_adj G hbase (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))))))) hgz'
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
            · by_cases hvd : v = d
              · exact ⟨d, by simp [D], by rw [hvd]; exact mem_insert_self d (G.neighborFinset d)⟩
              · by_cases hvg0 : v = gother
                · exact ⟨gother, by simp [D], by rw [hvg0]; exact mem_insert_self gother (G.neighborFinset gother)⟩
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
                      by_cases ht3 : t = i3
                      · rcases hdom3' v (ht3 ▸ hvt) with hvs1 | hvs2
                        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                      · by_cases htstar : t = istar
                        · rcases hdomstar v (htstar ▸ hvt) with hvz' | hvs1 | hvs2 | hvg'
                          · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                          · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                          · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                          · exact ⟨g, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hvg')⟩
                        · have htother : t = iother := by
                            by_contra htother'
                            have hdist : t.val ≠ i3.val ∧ t.val ≠ istar.val ∧ t.val ≠ iother.val := by
                              constructor
                              · intro h; exact ht3 (Fin.eq_of_val_eq h)
                              constructor
                              · intro h; exact htstar (Fin.eq_of_val_eq h)
                              · intro h; exact htother' (Fin.eq_of_val_eq h)
                            omega
                          rcases hdomother v (htother ▸ hvt) with hvz' | hvs1 | hvs2 | hvg'
                          · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                          · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                          · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                          · exact ⟨gother, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v gother).mpr hvg')⟩
    exact hcds D hD_card hD_conn hD_dom

/-- `(3,5,5) ¬s₁~s₂`, `z` far (all `z`-neighbors bad). -/
theorem delZ_s4_k2_n16_355_nots12_nogood_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn16 : Fintype.card V = 16)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hge3 : ∀ i : Fin 3, 3 ≤ (delZ_s4_cutFiber z S f i).card)
    (htwo5 : ∃ i j : Fin 3, i ≠ j ∧ (delZ_s4_cutFiber z S f i).card = 5 ∧ (delZ_s4_cutFiber z S f j).card = 5)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V))
    (hns12 : ¬ G.Adj s1 s2)
    (hz_notS : ¬ (G.Adj z s1 ∨ G.Adj z s2))
    (hz_nogood : ∀ w : V, G.Adj z w → ¬ (G.Adj w s1 ∨ G.Adj w s2)) : False := by
  classical
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hs1z : s1 ≠ z := fun h => hzS (h ▸ hs1S)
  have hs2z : s2 ≠ z := fun h => hzS (h ▸ hs2S)
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hsum : ∑ i : Fin 3, (fib i).card = 13 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h13 : Fintype.card V - 1 - S.card = 13 := by omega
    simpa [fib] using h.trans h13
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hs2F : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S
  obtain ⟨i5a, i5b, hi5a_ne, h5a, h5b⟩ := htwo5
  have h5a' : (fib i5a).card = 5 := by simpa [fib] using h5a
  have h5b' : (fib i5b).card = 5 := by simpa [fib] using h5b
  have hi5a_mem : i5a ∈ Finset.univ.erase i5b := Finset.mem_erase.mpr ⟨hi5a_ne, mem_univ i5a⟩
  have herase_i3 : ((Finset.univ.erase i5b).erase i5a).card = 1 := by
    rw [Finset.card_erase_of_mem hi5a_mem, Finset.card_erase_of_mem (mem_univ i5b), card_univ, Fintype.card_fin]
  obtain ⟨i3, hi3_eq⟩ := Finset.card_eq_one.mp herase_i3
  have hi3_mem : i3 ∈ (Finset.univ.erase i5b).erase i5a := by rw [hi3_eq]; exact mem_singleton_self i3
  have hi3_ne_i5a : i3 ≠ i5a := (Finset.mem_erase.mp hi3_mem).1
  have hi3_ne_i5b : i3 ≠ i5b := (Finset.mem_erase.mp (Finset.mem_erase.mp hi3_mem).2).1
  have hsum_all : (fib i5a).card + (fib i5b).card + (fib i3).card = 13 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i5b)
    rw [hsum] at h1
    have h2 := Finset.add_sum_erase (Finset.univ.erase i5b) (fun t => (fib t).card) hi5a_mem
    rw [hi3_eq] at h2
    have h3 : ∑ t ∈ ({i3} : Finset (Fin 3)), (fib t).card = (fib i3).card := by simp
    rw [h3] at h2
    omega
  have hi3_3 : (fib i3).card = 3 := by
    rw [h5a', h5b'] at hsum_all
    have hge := hge3 i3
    omega
  have hdom3 : ∀ v ∈ fib i3, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib i3) hi3_3 (hzF i3) (hclosed i3) v hv
  have hz_nbr : ∀ w : V, G.Adj z w → w ∈ fib i5a ∨ w ∈ fib i5b := fun w hzw => by
    have hw_bad : ¬ G.Adj w s1 ∧ ¬ G.Adj w s2 := by simpa [not_or] using hz_nogood w hzw
    have hwz : w ≠ z := hzw.ne.symm
    have hwS : w ∉ S := by
      intro h; rw [hS_eq] at h
      rcases Finset.mem_insert.mp h with h1 | h2
      · exact hz_notS (Or.inl (h1 ▸ hzw))
      · have h2' : w = s2 := Finset.mem_singleton.mp h2
        exact hz_notS (Or.inr (h2' ▸ hzw))
    let iw : Fin 3 := f ⟨w, ⟨hwz, hwS⟩⟩
    have hwi : w ∈ fib iw := by
      dsimp only [fib, delZ_s4_cutFiber]; refine mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩
    by_cases h5a'' : iw = i5a
    · exact Or.inl (h5a'' ▸ hwi)
    · by_cases h5b'' : iw = i5b
      · exact Or.inr (h5b'' ▸ hwi)
      · have hiw_i3 : iw = i3 := by
          by_contra hiw_i3'
          have hdist : iw.val ≠ i3.val ∧ iw.val ≠ i5a.val ∧ iw.val ≠ i5b.val := by
            constructor
            · intro h; exact hiw_i3' (Fin.eq_of_val_eq h)
            constructor
            · intro h; exact h5a'' (Fin.eq_of_val_eq h)
            · intro h; exact h5b'' (Fin.eq_of_val_eq h)
          omega
        have h12 := hdom3 w (hiw_i3 ▸ hwi)
        rcases h12 with h1 | h2
        · exact False.elim (hw_bad.1 h1)
        · exact False.elim (hw_bad.2 h2)
  have hz_has_nbr : ∃ w : V, G.Adj z w := by
    obtain ⟨p⟩ := hConn z s1
    cases p with
    | nil => exact absurd rfl hs1z.symm
    | cons hzw _ => exact ⟨_, hzw⟩
  have hgood_union : ∃ g : V, g ∈ fib i5a ∪ fib i5b ∧ (G.Adj g s1 ∨ G.Adj g s2) := by
    by_contra hno'; push_neg at hno'
    have hclosed_union : ∀ v ∈ insert z (fib i5a ∪ fib i5b), ∀ w, G.Adj v w → w ∈ insert z (fib i5a ∪ fib i5b) := by
      intro v hv w hadj
      rw [mem_insert] at hv
      rcases hv with hvz | hvF
      · have hw_in : w ∈ fib i5a ∨ w ∈ fib i5b := hz_nbr w (hvz ▸ hadj)
        rcases hw_in with hwa | hwb
        · exact mem_insert_of_mem (mem_union_left _ hwa)
        · exact mem_insert_of_mem (mem_union_right _ hwb)
      · have hvb : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 := hno' v hvF
        rw [mem_union] at hvF
        rcases hvF with hva | hvb'
        · rcases hclosed i5a v hva w hadj with hF | hS | hz
          · exact mem_insert_of_mem (mem_union_left _ hF)
          · rw [hS_eq] at hS
            rcases Finset.mem_insert.mp hS with h1 | h2
            · exact False.elim (hvb.1 (h1 ▸ hadj))
            · have h2' : w = s2 := Finset.mem_singleton.mp h2
              exact False.elim (hvb.2 (h2' ▸ hadj))
          · exact hz ▸ mem_insert_self z (fib i5a ∪ fib i5b)
        · rcases hclosed i5b v hvb' w hadj with hF | hS | hz
          · exact mem_insert_of_mem (mem_union_right _ hF)
          · rw [hS_eq] at hS
            rcases Finset.mem_insert.mp hS with h1 | h2
            · exact False.elim (hvb.1 (h1 ▸ hadj))
            · have h2' : w = s2 := Finset.mem_singleton.mp h2
              exact False.elim (hvb.2 (h2' ▸ hadj))
          · exact hz ▸ mem_insert_self z (fib i5a ∪ fib i5b)
    have hx := delZ_s4_exists_edge_leaving G hConn (insert z (fib i5a ∪ fib i5b))
      (by simp : z ∈ insert z (fib i5a ∪ fib i5b))
      (by simp [hs1z, hs1F i5a, hs1F i5b] : s1 ∉ insert z (fib i5a ∪ fib i5b))
    obtain ⟨a, ha, b', hb', hab'⟩ := hx
    exact hb' (hclosed_union a ha b' hab')
  obtain ⟨g, hg_mem, hggood⟩ := hgood_union
  have hfind := delZ_s4_k2_n16_355_nots12_finder G hConn z hrest hdz hn16 S hzS hS2 f hf hno s1 s2 hS_eq hns12 i3 i5a i5b hi3_3 (by simpa [fib] using h5a) (by simpa [fib] using h5b) hi5a_ne (by simpa [fib] using hdom3)
  rcases hfind with hdouble | hnodouble
  · obtain ⟨d, hd1, hd2⟩ := hdouble
    rw [mem_union] at hg_mem
    rcases hg_mem with hgi5a | hgi5b
    · by_cases hz_i5a : ∃ w : V, G.Adj z w ∧ w ∈ fib i5a
      · obtain ⟨u, hzu, hui5a⟩ := hz_i5a
        have hgood_i5b : ∃ g2 ∈ fib i5b, G.Adj g2 s1 ∨ G.Adj g2 s2 ∨ G.Adj g2 z := by
          by_contra hno''; push_neg at hno''
          have hclosed_i5b : ∀ v ∈ fib i5b, ∀ w, G.Adj v w → w ∈ fib i5b := by
            intro v hv w hadj
            have hvb : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 ∧ ¬ G.Adj v z := hno'' v hv
            have hc := hclosed i5b v hv w hadj
            rcases hc with hF | hS | hz
            · exact hF
            · rw [hS_eq] at hS
              rcases Finset.mem_insert.mp hS with h1 | h2
              · exact False.elim (hvb.1 (h1 ▸ hadj))
              · have h2' : w = s2 := Finset.mem_singleton.mp h2
                exact False.elim (hvb.2.1 (h2' ▸ hadj))
            · exact False.elim (hvb.2.2 (hz ▸ hadj))
          have hnb : (fib i5b).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib i5b).card)
          obtain ⟨x, hx⟩ := hnb
          have hx' := delZ_s4_exists_edge_leaving G hConn (fib i5b) hx (hzF i5b)
          obtain ⟨a', ha', b'', hb'', hab''⟩ := hx'
          exact hb'' (hclosed_i5b a' ha' b'' hab'')
        obtain ⟨g2, hg2, hg2good⟩ := hgood_i5b
        exact delZ_s4_k2_n16_355_nots12_nogood_double_bridge G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno s1 s2 hS_eq d hd1 hd2 hz_nogood i3 i5a i5b hi3_3 h5a' h5b' hi5a_ne hdom3 u g g2 hui5a hzu hgi5a hggood hg2 hg2good
      · have hgood_i5b' : ∃ g2 ∈ fib i5b, G.Adj g2 s1 ∨ G.Adj g2 s2 := by
          by_contra hno''; push_neg at hno''
          have hclosed_i5b : ∀ v ∈ insert z (fib i5b), ∀ w, G.Adj v w → w ∈ insert z (fib i5b) := by
            intro v hv w hadj
            rw [mem_insert] at hv
            rcases hv with hvz | hvF
            · have hw_in : w ∈ fib i5a ∨ w ∈ fib i5b := hz_nbr w (hvz ▸ hadj)
              rcases hw_in with hwa | hwb
              · exact False.elim (hz_i5a ⟨w, hvz ▸ hadj, hwa⟩)
              · exact mem_insert_of_mem hwb
            · have hvb : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 := hno'' v hvF
              have hc := hclosed i5b v hvF w hadj
              rcases hc with hF | hS | hz
              · exact mem_insert_of_mem hF
              · rw [hS_eq] at hS
                rcases Finset.mem_insert.mp hS with h1 | h2
                · exact False.elim (hvb.1 (h1 ▸ hadj))
                · have h2' : w = s2 := Finset.mem_singleton.mp h2
                  exact False.elim (hvb.2 (h2' ▸ hadj))
              · exact hz ▸ mem_insert_self z (fib i5b)
          have hx := delZ_s4_exists_edge_leaving G hConn (insert z (fib i5b))
            (by simp : z ∈ insert z (fib i5b))
            (by simp [hs1z, hs1F i5b] : s1 ∉ insert z (fib i5b))
          obtain ⟨a', ha', b'', hb'', hab''⟩ := hx
          exact hb'' (hclosed_i5b a' ha' b'' hab'')
        obtain ⟨g2, hg2, hg2good⟩ := hgood_i5b'
        obtain ⟨u, hzu⟩ := hz_has_nbr
        have hui5b : u ∈ fib i5b := by
          have hw_in : u ∈ fib i5a ∨ u ∈ fib i5b := hz_nbr u hzu
          rcases hw_in with hwa | hwb
          · exact False.elim (hz_i5a ⟨u, hzu, hwa⟩)
          · exact hwb
        exact delZ_s4_k2_n16_355_nots12_nogood_double_bridge G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno s1 s2 hS_eq d hd1 hd2 hz_nogood i3 i5b i5a hi3_3 h5b' h5a' hi5a_ne.symm hdom3 u g2 g hui5b hzu hg2 hg2good hgi5a (hggood.elim (fun h1 => Or.inl h1) (fun h2 => Or.inr (Or.inl h2)))
    · by_cases hz_i5b : ∃ w : V, G.Adj z w ∧ w ∈ fib i5b
      · obtain ⟨u, hzu, hui5b⟩ := hz_i5b
        have hgood_i5a : ∃ g1 ∈ fib i5a, G.Adj g1 s1 ∨ G.Adj g1 s2 ∨ G.Adj g1 z := by
          by_contra hno''; push_neg at hno''
          have hclosed_i5a : ∀ v ∈ fib i5a, ∀ w, G.Adj v w → w ∈ fib i5a := by
            intro v hv w hadj
            have hvb : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 ∧ ¬ G.Adj v z := hno'' v hv
            have hc := hclosed i5a v hv w hadj
            rcases hc with hF | hS | hz
            · exact hF
            · rw [hS_eq] at hS
              rcases Finset.mem_insert.mp hS with h1 | h2
              · exact False.elim (hvb.1 (h1 ▸ hadj))
              · have h2' : w = s2 := Finset.mem_singleton.mp h2
                exact False.elim (hvb.2.1 (h2' ▸ hadj))
            · exact False.elim (hvb.2.2 (hz ▸ hadj))
          have hna : (fib i5a).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib i5a).card)
          obtain ⟨x, hx⟩ := hna
          have hx' := delZ_s4_exists_edge_leaving G hConn (fib i5a) hx (hzF i5a)
          obtain ⟨a', ha', b'', hb'', hab''⟩ := hx'
          exact hb'' (hclosed_i5a a' ha' b'' hab'')
        obtain ⟨g1, hg1, hg1good⟩ := hgood_i5a
        exact delZ_s4_k2_n16_355_nots12_nogood_double_bridge G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno s1 s2 hS_eq d hd1 hd2 hz_nogood i3 i5b i5a hi3_3 h5b' h5a' hi5a_ne.symm hdom3 u g g1 hui5b hzu hgi5b hggood hg1 hg1good
      · have hgood_i5a' : ∃ g1 ∈ fib i5a, G.Adj g1 s1 ∨ G.Adj g1 s2 := by
          by_contra hno''; push_neg at hno''
          have hclosed_i5a : ∀ v ∈ insert z (fib i5a), ∀ w, G.Adj v w → w ∈ insert z (fib i5a) := by
            intro v hv w hadj
            rw [mem_insert] at hv
            rcases hv with hvz | hvF
            · have hw_in : w ∈ fib i5a ∨ w ∈ fib i5b := hz_nbr w (hvz ▸ hadj)
              rcases hw_in with hwa | hwb
              · exact mem_insert_of_mem hwa
              · exact False.elim (hz_i5b ⟨w, hvz ▸ hadj, hwb⟩)
            · have hvb : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 := hno'' v hvF
              have hc := hclosed i5a v hvF w hadj
              rcases hc with hF | hS | hz
              · exact mem_insert_of_mem hF
              · rw [hS_eq] at hS
                rcases Finset.mem_insert.mp hS with h1 | h2
                · exact False.elim (hvb.1 (h1 ▸ hadj))
                · have h2' : w = s2 := Finset.mem_singleton.mp h2
                  exact False.elim (hvb.2 (h2' ▸ hadj))
              · exact hz ▸ mem_insert_self z (fib i5a)
          have hx := delZ_s4_exists_edge_leaving G hConn (insert z (fib i5a))
            (by simp : z ∈ insert z (fib i5a))
            (by simp [hs1z, hs1F i5a] : s1 ∉ insert z (fib i5a))
          obtain ⟨a', ha', b'', hb'', hab''⟩ := hx
          exact hb'' (hclosed_i5a a' ha' b'' hab'')
        obtain ⟨g1, hg1, hg1good⟩ := hgood_i5a'
        obtain ⟨u, hzu⟩ := hz_has_nbr
        have hui5a : u ∈ fib i5a := by
          have hw_in : u ∈ fib i5a ∨ u ∈ fib i5b := hz_nbr u hzu
          rcases hw_in with hwa | hwb
          · exact hwa
          · exact False.elim (hz_i5b ⟨u, hzu, hwb⟩)
        exact delZ_s4_k2_n16_355_nots12_nogood_double_bridge G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno s1 s2 hS_eq d hd1 hd2 hz_nogood i3 i5a i5b hi3_3 h5a' h5b' hi5a_ne hdom3 u g1 g hui5a hzu hg1 hg1good hgi5b (hggood.elim (fun h1 => Or.inl h1) (fun h2 => Or.inr (Or.inl h2)))
  · exact delZ_s4_k2_n16_355_nots12_nodouble_contra G hConn z hrest hdz hLs hn16 S hzS hS2 f hf hno s1 s2 hS_eq i3 i5a i5b hi3_3 (by simpa [fib] using h5a) (by simpa [fib] using h5b) hi5a_ne (by simpa [fib] using hdom3) hnodouble

end WOWII190
