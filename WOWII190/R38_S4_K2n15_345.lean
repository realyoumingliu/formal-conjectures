import WOWII190.R38_S4_K2n15

/-!
# `R38_S4_K2n15_345.lean` — `k = 2`, `n = 15`, `(3,4,5)` with `s₁ ≁ s₂`

Closes the `(3,4,5)` fiber case of `k = 2`, `n = 15` when `s₁ ≁ s₂`:
`delZ_s4_k2_n15_345_nots12_contra`.  Uses the public finder
`delZ_s4_k2_n15_345_nots12_finder` and `fin3_cover` from `R38_S4_K2n15`.

0 sorry, no custom axioms, no `native_decide`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Domination helper for `(3,4,5)`: `D` containing `{s₁, s₂, z, g}` dominates, where `g ∈ F5`
is a good witness. -/
private lemma delZ_s4_k2_n15_345_dom (G : SimpleGraph V) [DecidableRel G.Adj]
    (z s1 s2 g : V) (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3)
    (fib : Fin 3 → Finset V) (hfib : ∀ i : Fin 3, fib i = delZ_s4_cutFiber z S f i)
    (i5 r3 r4 : Fin 3) (hi5_r3 : i5 ≠ r3) (hi5_r4 : i5 ≠ r4) (hr3_r4 : r3 ≠ r4)
    (hdom3 : ∀ v ∈ fib r3, G.Adj v s1 ∨ G.Adj v s2)
    (hdom4 : ∀ v ∈ fib r4, G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z)
    (hdom5 : ∀ v ∈ fib i5, G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z ∨ G.Adj v g)
    (D : Finset V) (hs1D : s1 ∈ D) (hs2D : s2 ∈ D) (hzD : z ∈ D) (hgD : g ∈ D) : IsDomSet G D := by
  intro v
  by_cases hvz : v = z
  · exact ⟨z, hzD, by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
  by_cases hv1 : v = s1
  · exact ⟨s1, hs1D, by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
  by_cases hv2 : v = s2
  · exact ⟨s2, hs2D, by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
  by_cases hvg : v = g
  · exact ⟨g, hgD, by rw [hvg]; exact mem_insert_self g (G.neighborFinset g)⟩
  · have hvS : v ∉ S := by
      intro h; rw [hS_eq] at h
      rcases Finset.mem_insert.mp h with h1 | h2
      · exact hv1 h1
      · exact hv2 (Finset.mem_singleton.mp h2)
    have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
    let t : Fin 3 := f ⟨v, hvn⟩
    have hvt : v ∈ fib t := by
      rw [hfib t]
      dsimp only [delZ_s4_cutFiber]
      refine Finset.mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
    have hcover : t = i5 ∨ t = r3 ∨ t = r4 := fin3_cover i5 r3 r4 t hi5_r3 hi5_r4 hr3_r4
    rcases hcover with h5 | h3 | h4
    · rcases hdom5 v (h5 ▸ hvt) with hvs1 | hvs2 | hvz' | hvg'
      · exact ⟨s1, hs1D, mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
      · exact ⟨s2, hs2D, mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
      · exact ⟨z, hzD, mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
      · exact ⟨g, hgD, mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hvg')⟩
    · rcases hdom3 v (h3 ▸ hvt) with hvs1 | hvs2
      · exact ⟨s1, hs1D, mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
      · exact ⟨s2, hs2D, mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
    · rcases hdom4 v (h4 ▸ hvt) with hvs1 | hvs2 | hvz'
      · exact ⟨s1, hs1D, mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
      · exact ⟨s2, hs2D, mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
      · exact ⟨z, hzD, mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩

/-- `k = 2`, `n = 15`, multiset `(3,4,5)`, `¬ s₁ ~ s₂`: core contradiction. -/
private lemma delZ_s4_k2_n15_345_nots12_core (G : SimpleGraph V) [DecidableRel G.Adj]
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
    (hns12 : ¬ G.Adj s1 s2) : False := by
  classical
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hs1z : s1 ≠ z := fun h => hzS (h ▸ hs1S)
  have hs2z : s2 ≠ z := fun h => hzS (h ▸ hs2S)
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hfib : ∀ i : Fin 3, fib i = delZ_s4_cutFiber z S f i := fun _ => rfl
  have hcds : ∀ (D : Finset V), D.card ≤ 7 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hs2F : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S
  have hi5_5 : (fib i5).card = 5 := by simpa [fib] using hi5_card
  have hr3_3 : (fib r3).card = 3 := by simpa [fib] using hr3_card
  have hr4_4 : (fib r4).card = 4 := by simpa [fib] using hr4_card
  have hi5_le5 : (fib i5).card ≤ 5 := by omega
  have hr4_le4 : (fib r4).card ≤ 4 := by omega
  have hdom3 : ∀ v ∈ fib r3, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib r3) hr3_3 (hzF r3) (hclosed r3) v hv
  have hdom4 : ∀ v ∈ fib r4, G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z := fun v hv =>
    delZ_s4_dom3_le4 G z hrest s1 s2 S hS_eq (fib r4) hr4_le4 (hzF r4) (hclosed r4) v hv
  have hgood5 : ∃ g ∈ fib i5, G.Adj g s1 ∨ G.Adj g s2 ∨ G.Adj g z := by
    by_contra hno'; push_neg at hno'
    have hclosed5 : ∀ v ∈ fib i5, ∀ w, G.Adj v w → w ∈ fib i5 := fun v hv w hadj => by
      have hb := hno' v hv
      have hc := hclosed i5 v hv w hadj
      rcases hc with hF | hS | hz
      · exact hF
      · rw [hS_eq] at hS
        rcases Finset.mem_insert.mp hS with h1 | h2
        · exact False.elim (hb.1 (h1 ▸ hadj))
        · have h2' : w = s2 := Finset.mem_singleton.mp h2
          exact False.elim (hb.2.1 (h2' ▸ hadj))
      · exact False.elim (hb.2.2 (hz ▸ hadj))
    have hn : (fib i5).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib i5).card)
    obtain ⟨x, hx⟩ := hn
    have hx' := delZ_s4_exists_edge_leaving G hConn (fib i5) hx (hs1F i5)
    obtain ⟨a, ha, b', hb', hab'⟩ := hx'
    exact hb' (hclosed5 a ha b' hab')
  have dom5 : ∀ (g : V) (hgF : g ∈ fib i5) (hggood : G.Adj g s1 ∨ G.Adj g s2 ∨ G.Adj g z),
      ∀ v ∈ fib i5, G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z ∨ G.Adj v g := fun g hgF hggood v hv => by
    by_cases hvg : v = g
    · rcases hggood with h1 | h2 | h3
      · exact Or.inl (hvg.symm ▸ h1)
      · exact Or.inr (Or.inl (hvg.symm ▸ h2))
      · exact Or.inr (Or.inr (Or.inl (hvg.symm ▸ h3)))
    · by_contra hmiss; push_neg at hmiss
      have hvg' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib i5) hi5_le5 (hzF i5) (hclosed i5) v g hv hgF hvg hmiss.1 hmiss.2.1 hmiss.2.2.1
      exact hmiss.2.2.2 hvg'
  have hz_has_nbr : ∃ w : V, G.Adj z w := by
    obtain ⟨p⟩ := hConn z s1
    cases p with
    | nil => exact absurd rfl hs1z.symm
    | cons hzw _ => exact ⟨_, hzw⟩
  by_cases hdouble : ∃ d : V, G.Adj d s1 ∧ G.Adj d s2
  · -- ===== DOUBLE CASE =====
    obtain ⟨d, hds1, hds2⟩ := hdouble
    have hd_ne_s1 : d ≠ s1 := fun h => G.irrefl (h ▸ hds1).symm
    have hd_ne_s2 : d ≠ s2 := fun h => G.irrefl (h ▸ hds2).symm
    obtain ⟨g5, hg5F, hg5good⟩ := hgood5
    have hdom5g := dom5 g5 hg5F hg5good
    by_cases hz_near : G.Adj z s1 ∨ G.Adj z s2
    · let D : Finset V := insert g5 (insert z (insert s2 (insert s1 ({d} : Finset V))))
      have hD_card : D.card ≤ 7 := by
        dsimp only [D]
        have c1 := card_insert_le g5 (insert z (insert s2 (insert s1 ({d} : Finset V))))
        have c2 := card_insert_le z (insert s2 (insert s1 ({d} : Finset V)))
        have c3 := card_insert_le s2 (insert s1 ({d} : Finset V))
        have c4 := card_insert_le s1 ({d} : Finset V)
        rw [card_singleton] at c4; omega
      have hD_conn : IsConnectedSet G D := by
        dsimp only [D]
        have h0 : IsConnectedSet G ({d} : Finset V) := isConnectedSet_singleton G d
        have h1 := isConnectedSet_insert_of_adj G h0 (by simp) hds1.symm
        have h2 := isConnectedSet_insert_of_adj G h1 (by simp) hds2.symm
        have h3 : IsConnectedSet G (insert z (insert s2 (insert s1 ({d} : Finset V)))) := by
          rcases hz_near with hzs1 | hzs2
          · exact isConnectedSet_insert_of_adj G h2 (by simp) hzs1
          · exact isConnectedSet_insert_of_adj G h2 (by simp) hzs2
        rcases hg5good with hg1 | hg2 | hgz
        · exact isConnectedSet_insert_of_adj G h3 (by simp) hg1
        · exact isConnectedSet_insert_of_adj G h3 (by simp) hg2
        · exact isConnectedSet_insert_of_adj G h3 (by simp) hgz
      exact hcds D hD_card hD_conn (delZ_s4_k2_n15_345_dom G z s1 s2 g5 S hS_eq f fib hfib i5 r3 r4 hi5_r3 hi5_r4 hr3_r4 hdom3 hdom4 hdom5g D (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]))
    · -- z far
      have hz_far : ¬ G.Adj z s1 ∧ ¬ G.Adj z s2 := by simpa [not_or] using hz_near
      by_cases hz_good : ∃ x : V, G.Adj z x ∧ (G.Adj x s1 ∨ G.Adj x s2)
      · obtain ⟨w, hzw, hw_good⟩ := hz_good
        have hwz : w ≠ z := hzw.ne.symm
        have hwS : w ∉ S := by
          intro h; rw [hS_eq] at h
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact hz_far.1 (h1 ▸ hzw)
          · have h2' : w = s2 := Finset.mem_singleton.mp h2
            exact hz_far.2 (h2' ▸ hzw)
        rcases hw_good with hws1 | hws2
        · let D : Finset V := insert g5 (insert s2 (insert d (insert s1 (insert w ({z} : Finset V)))))
          have hD_card : D.card ≤ 7 := by
            dsimp only [D]
            have c1 := card_insert_le g5 (insert s2 (insert d (insert s1 (insert w ({z} : Finset V)))))
            have c2 := card_insert_le s2 (insert d (insert s1 (insert w ({z} : Finset V))))
            have c3 := card_insert_le d (insert s1 (insert w ({z} : Finset V)))
            have c4 := card_insert_le s1 (insert w ({z} : Finset V))
            have c5 := card_insert_le w ({z} : Finset V)
            rw [card_singleton] at c5; omega
          have hD_conn : IsConnectedSet G D := by
            dsimp only [D]
            have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
            have h1 := isConnectedSet_insert_of_adj G h0 (by simp) hzw.symm
            have h2 := isConnectedSet_insert_of_adj G h1 (by simp) hws1.symm
            have h3 := isConnectedSet_insert_of_adj G h2 (by simp) hds1
            have h4 := isConnectedSet_insert_of_adj G h3 (by simp) hds2.symm
            rcases hg5good with hg1 | hg2 | hgz
            · exact isConnectedSet_insert_of_adj G h4 (by simp) hg1
            · exact isConnectedSet_insert_of_adj G h4 (by simp) hg2
            · exact isConnectedSet_insert_of_adj G h4 (by simp) hgz
          exact hcds D hD_card hD_conn (delZ_s4_k2_n15_345_dom G z s1 s2 g5 S hS_eq f fib hfib i5 r3 r4 hi5_r3 hi5_r4 hr3_r4 hdom3 hdom4 hdom5g D (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]))
        · let D : Finset V := insert g5 (insert s1 (insert d (insert s2 (insert w ({z} : Finset V)))))
          have hD_card : D.card ≤ 7 := by
            dsimp only [D]
            have c1 := card_insert_le g5 (insert s1 (insert d (insert s2 (insert w ({z} : Finset V)))))
            have c2 := card_insert_le s1 (insert d (insert s2 (insert w ({z} : Finset V))))
            have c3 := card_insert_le d (insert s2 (insert w ({z} : Finset V)))
            have c4 := card_insert_le s2 (insert w ({z} : Finset V))
            have c5 := card_insert_le w ({z} : Finset V)
            rw [card_singleton] at c5; omega
          have hD_conn : IsConnectedSet G D := by
            dsimp only [D]
            have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
            have h1 := isConnectedSet_insert_of_adj G h0 (by simp) hzw.symm
            have h2 := isConnectedSet_insert_of_adj G h1 (by simp) hws2.symm
            have h3 := isConnectedSet_insert_of_adj G h2 (by simp) hds2
            have h4 := isConnectedSet_insert_of_adj G h3 (by simp) hds1.symm
            rcases hg5good with hg1 | hg2 | hgz
            · exact isConnectedSet_insert_of_adj G h4 (by simp) hg1
            · exact isConnectedSet_insert_of_adj G h4 (by simp) hg2
            · exact isConnectedSet_insert_of_adj G h4 (by simp) hgz
          exact hcds D hD_card hD_conn (delZ_s4_k2_n15_345_dom G z s1 s2 g5 S hS_eq f fib hfib i5 r3 r4 hi5_r3 hi5_r4 hr3_r4 hdom3 hdom4 hdom5g D (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]))
      · -- z-far + nogood
        have hz_nogood : ∀ x : V, G.Adj z x → ¬ (G.Adj x s1 ∨ G.Adj x s2) :=
          fun x hzx hxg => hz_good ⟨x, hzx, hxg⟩
        by_cases hz_r4 : ∃ u : V, G.Adj z u ∧ u ∈ fib r4
        · -- Case P: z has a size-4 neighbor
          obtain ⟨u, hzu, hu_r4⟩ := hz_r4
          have hu_bad : ¬ G.Adj u s1 ∧ ¬ G.Adj u s2 := by simpa [not_or] using hz_nogood u hzu
          have hgood_r4 : ∃ g ∈ fib r4, G.Adj g s1 ∨ G.Adj g s2 := by
            by_contra hno'; push_neg at hno'
            have hsub : fib r4 ⊆ G.neighborFinset z := fun v hv => by
              rcases hdom4 v hv with h1 | h2 | hz'
              · exact False.elim ((hno' v hv).1 h1)
              · exact False.elim ((hno' v hv).2 h2)
              · exact (G.mem_neighborFinset z v).mpr hz'.symm
            have hle := card_le_card hsub
            rw [hr4_4, G.card_neighborFinset_eq_degree] at hle
            omega
          obtain ⟨g, hgr4, hggood⟩ := hgood_r4
          have hu_ne_g : u ≠ g := fun h => by
            rcases hggood with h1 | h2
            · exact hu_bad.1 (h.symm ▸ h1)
            · exact hu_bad.2 (h.symm ▸ h2)
          have hug : G.Adj u g := delZ_s4_univ4_z G z hrest s1 s2 S hS_eq (fib r4) hr4_le4 (hzF r4) (hclosed r4) u g hu_r4 hgr4 hu_ne_g hu_bad.1 hu_bad.2
          rcases hggood with hg1 | hg2
          · let D : Finset V := insert g5 (insert s2 (insert d (insert s1 (insert g (insert u ({z} : Finset V))))))
            have hD_card : D.card ≤ 7 := by
              dsimp only [D]
              have c1 := card_insert_le g5 (insert s2 (insert d (insert s1 (insert g (insert u ({z} : Finset V))))))
              have c2 := card_insert_le s2 (insert d (insert s1 (insert g (insert u ({z} : Finset V)))))
              have c3 := card_insert_le d (insert s1 (insert g (insert u ({z} : Finset V))))
              have c4 := card_insert_le s1 (insert g (insert u ({z} : Finset V)))
              have c5 := card_insert_le g (insert u ({z} : Finset V))
              have c6 := card_insert_le u ({z} : Finset V)
              rw [card_singleton] at c6; omega
            have hD_conn : IsConnectedSet G D := by
              dsimp only [D]
              have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
              have h1 := isConnectedSet_insert_of_adj G h0 (by simp) hzu.symm
              have h2 := isConnectedSet_insert_of_adj G h1 (by simp) hug.symm
              have h3 := isConnectedSet_insert_of_adj G h2 (by simp) hg1.symm
              have h4 := isConnectedSet_insert_of_adj G h3 (by simp) hds1
              have h5 := isConnectedSet_insert_of_adj G h4 (by simp) hds2.symm
              rcases hg5good with hg1' | hg2' | hgz'
              · exact isConnectedSet_insert_of_adj G h5 (by simp) hg1'
              · exact isConnectedSet_insert_of_adj G h5 (by simp) hg2'
              · exact isConnectedSet_insert_of_adj G h5 (by simp) hgz'
            exact hcds D hD_card hD_conn (delZ_s4_k2_n15_345_dom G z s1 s2 g5 S hS_eq f fib hfib i5 r3 r4 hi5_r3 hi5_r4 hr3_r4 hdom3 hdom4 hdom5g D (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]))
          · let D : Finset V := insert g5 (insert s1 (insert d (insert s2 (insert g (insert u ({z} : Finset V))))))
            have hD_card : D.card ≤ 7 := by
              dsimp only [D]
              have c1 := card_insert_le g5 (insert s1 (insert d (insert s2 (insert g (insert u ({z} : Finset V))))))
              have c2 := card_insert_le s1 (insert d (insert s2 (insert g (insert u ({z} : Finset V)))))
              have c3 := card_insert_le d (insert s2 (insert g (insert u ({z} : Finset V))))
              have c4 := card_insert_le s2 (insert g (insert u ({z} : Finset V)))
              have c5 := card_insert_le g (insert u ({z} : Finset V))
              have c6 := card_insert_le u ({z} : Finset V)
              rw [card_singleton] at c6; omega
            have hD_conn : IsConnectedSet G D := by
              dsimp only [D]
              have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
              have h1 := isConnectedSet_insert_of_adj G h0 (by simp) hzu.symm
              have h2 := isConnectedSet_insert_of_adj G h1 (by simp) hug.symm
              have h3 := isConnectedSet_insert_of_adj G h2 (by simp) hg2.symm
              have h4 := isConnectedSet_insert_of_adj G h3 (by simp) hds2
              have h5 := isConnectedSet_insert_of_adj G h4 (by simp) hds1.symm
              rcases hg5good with hg1' | hg2' | hgz'
              · exact isConnectedSet_insert_of_adj G h5 (by simp) hg1'
              · exact isConnectedSet_insert_of_adj G h5 (by simp) hg2'
              · exact isConnectedSet_insert_of_adj G h5 (by simp) hgz'
            exact hcds D hD_card hD_conn (delZ_s4_k2_n15_345_dom G z s1 s2 g5 S hS_eq f fib hfib i5 r3 r4 hi5_r3 hi5_r4 hr3_r4 hdom3 hdom4 hdom5g D (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]))
        · -- Case Q: no z-neighbor in F4; all z-neighbors in F5
          push_neg at hz_r4
          have hz_nbr_i5 : ∀ x : V, G.Adj z x → x ∈ fib i5 := fun x hzx => by
            have hx_bad : ¬ G.Adj x s1 ∧ ¬ G.Adj x s2 := by simpa [not_or] using hz_nogood x hzx
            have hxz' : x ≠ z := hzx.ne.symm
            have hxS : x ∉ S := by
              intro h; rw [hS_eq] at h
              rcases Finset.mem_insert.mp h with h1 | h2
              · exact hz_far.1 (h1 ▸ hzx)
              · have h2' : x = s2 := Finset.mem_singleton.mp h2
                exact hz_far.2 (h2' ▸ hzx)
            have hxn : x ≠ z ∧ x ∉ S := ⟨hxz', hxS⟩
            let t : Fin 3 := f ⟨x, hxn⟩
            have hxt : x ∈ fib t := by dsimp only [fib, delZ_s4_cutFiber]; refine mem_filter.mpr ⟨mem_univ x, ⟨hxn, rfl⟩⟩
            have hcover : t = i5 ∨ t = r3 ∨ t = r4 := fin3_cover i5 r3 r4 t hi5_r3 hi5_r4 hr3_r4
            rcases hcover with h5 | h3 | h4
            · exact h5 ▸ hxt
            · have h12 := hdom3 x (h3 ▸ hxt)
              rcases h12 with h1 | h2
              · exact False.elim (hx_bad.1 h1)
              · exact False.elim (hx_bad.2 h2)
            · exact False.elim (hz_r4 x hzx (h4 ▸ hxt))
          have hgood_i5 : ∃ g ∈ fib i5, G.Adj g s1 ∨ G.Adj g s2 := by
            by_contra hno'; push_neg at hno'
            have hclosed_zF5 : ∀ v ∈ insert z (fib i5), ∀ x, G.Adj v x → x ∈ insert z (fib i5) := by
              intro v hv x hadj
              rw [Finset.mem_insert] at hv
              rcases hv with hvz | hvF
              · exact mem_insert_of_mem (hz_nbr_i5 x (hvz ▸ hadj))
              · have hvb : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 := hno' v hvF
                have hc := hclosed i5 v hvF x hadj
                rcases hc with hF | hS | hz'
                · exact mem_insert_of_mem hF
                · rw [hS_eq] at hS
                  rcases Finset.mem_insert.mp hS with h1 | h2
                  · exact False.elim (hvb.1 (h1 ▸ hadj))
                  · have h2' : x = s2 := Finset.mem_singleton.mp h2
                    exact False.elim (hvb.2 (h2' ▸ hadj))
                · exact hz' ▸ mem_insert_self z (fib i5)
            have hx := delZ_s4_exists_edge_leaving G hConn (insert z (fib i5) : Finset V)
              (by simp : z ∈ insert z (fib i5))
              (by simp [hs1z, hs1F i5] : s1 ∉ insert z (fib i5))
            obtain ⟨a, ha, b', hb', hab'⟩ := hx
            exact hb' (hclosed_zF5 a ha b' hab')
          obtain ⟨g, hgi5, hggood⟩ := hgood_i5
          have hdom5g2 := dom5 g hgi5 (hggood.elim (fun h1 => Or.inl h1) (fun h2 => Or.inr (Or.inl h2)))
          have hz_has_nbr2 := hz_has_nbr
          obtain ⟨u, hzu⟩ := hz_has_nbr2
          have hu_i5 : u ∈ fib i5 := hz_nbr_i5 u hzu
          have hu_bad : ¬ G.Adj u s1 ∧ ¬ G.Adj u s2 := by simpa [not_or] using hz_nogood u hzu
          by_cases hug : G.Adj u g
          · -- D = {z, u, g, d, s1, s2}
            rcases hggood with hg1 | hg2
            · let D : Finset V := insert s2 (insert d (insert s1 (insert g (insert u ({z} : Finset V)))))
              have hD_card : D.card ≤ 7 := by
                dsimp only [D]
                have c1 := card_insert_le s2 (insert d (insert s1 (insert g (insert u ({z} : Finset V)))))
                have c2 := card_insert_le d (insert s1 (insert g (insert u ({z} : Finset V))))
                have c3 := card_insert_le s1 (insert g (insert u ({z} : Finset V)))
                have c4 := card_insert_le g (insert u ({z} : Finset V))
                have c5 := card_insert_le u ({z} : Finset V)
                rw [card_singleton] at c5; omega
              have hD_conn : IsConnectedSet G D := by
                dsimp only [D]
                have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
                have h1 := isConnectedSet_insert_of_adj G h0 (by simp) hzu.symm
                have h2 := isConnectedSet_insert_of_adj G h1 (by simp) hug.symm
                have h3 := isConnectedSet_insert_of_adj G h2 (by simp) hg1.symm
                have h4 := isConnectedSet_insert_of_adj G h3 (by simp) hds1
                exact isConnectedSet_insert_of_adj G h4 (by simp) hds2.symm
              exact hcds D hD_card hD_conn (delZ_s4_k2_n15_345_dom G z s1 s2 g S hS_eq f fib hfib i5 r3 r4 hi5_r3 hi5_r4 hr3_r4 hdom3 hdom4 hdom5g2 D (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]))
            · let D : Finset V := insert s1 (insert d (insert s2 (insert g (insert u ({z} : Finset V)))))
              have hD_card : D.card ≤ 7 := by
                dsimp only [D]
                have c1 := card_insert_le s1 (insert d (insert s2 (insert g (insert u ({z} : Finset V)))))
                have c2 := card_insert_le d (insert s2 (insert g (insert u ({z} : Finset V))))
                have c3 := card_insert_le s2 (insert g (insert u ({z} : Finset V)))
                have c4 := card_insert_le g (insert u ({z} : Finset V))
                have c5 := card_insert_le u ({z} : Finset V)
                rw [card_singleton] at c5; omega
              have hD_conn : IsConnectedSet G D := by
                dsimp only [D]
                have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
                have h1 := isConnectedSet_insert_of_adj G h0 (by simp) hzu.symm
                have h2 := isConnectedSet_insert_of_adj G h1 (by simp) hug.symm
                have h3 := isConnectedSet_insert_of_adj G h2 (by simp) hg2.symm
                have h4 := isConnectedSet_insert_of_adj G h3 (by simp) hds2
                exact isConnectedSet_insert_of_adj G h4 (by simp) hds1.symm
              exact hcds D hD_card hD_conn (delZ_s4_k2_n15_345_dom G z s1 s2 g S hS_eq f fib hfib i5 r3 r4 hi5_r3 hi5_r4 hr3_r4 hdom3 hdom4 hdom5g2 D (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]))
          · -- u ≁ g: find connector x ∈ F5
            have hu_internal : 3 ≤ (G.neighborFinset u ∩ fib i5).card := by
              have hu_deg : 4 ≤ (G.neighborFinset u).card := by
                rw [G.card_neighborFinset_eq_degree]; exact hrest u (hzu.ne.symm)
              have hsub : G.neighborFinset u ⊆ (G.neighborFinset u ∩ fib i5) ∪ ({z} : Finset V) := fun x hx => by
                have hadj := (G.mem_neighborFinset u x).mp hx
                have hc := hclosed i5 u hu_i5 x hadj
                rcases hc with hF | hS | hz'
                · exact mem_union_left _ (mem_inter.mpr ⟨hx, hF⟩)
                · rw [hS_eq] at hS
                  rcases Finset.mem_insert.mp hS with h1 | h2
                  · exact False.elim (hu_bad.1 (h1 ▸ hadj))
                  · have h2' : x = s2 := Finset.mem_singleton.mp h2
                    exact False.elim (hu_bad.2 (h2' ▸ hadj))
                · exact hz' ▸ mem_union_right _ (by simp [hz'])
              have hle := (card_le_card hsub).trans (card_union_le _ _)
              rw [Finset.card_singleton] at hle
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
                have hsub : insert u (G.neighborFinset u ∩ fib i5) ⊆ G.neighborFinset z := fun x hx => by
                  rw [Finset.mem_insert] at hx
                  rcases hx with hxu | hxint
                  · exact hxu ▸ (G.mem_neighborFinset z u).mpr hzu
                  · exact (G.mem_neighborFinset z x).mpr (h_all_z x (mem_inter.mp hxint).2 ((G.mem_neighborFinset u x).mp (mem_inter.mp hxint).1)).symm
                have hun : u ∉ G.neighborFinset u ∩ fib i5 := fun h => G.irrefl ((G.mem_neighborFinset u u).mp (mem_inter.mp h).1)
                have hcard : 4 ≤ (insert u (G.neighborFinset u ∩ fib i5)).card := by
                  rw [Finset.card_insert_of_notMem hun]
                  omega
                exact hcard.trans (card_le_card hsub)
              rw [G.card_neighborFinset_eq_degree] at hzdeg
              omega
            obtain ⟨x, hxi5, hux, hxgood⟩ := hex
            rcases hxgood with hxs1 | hxs2 | hxg
            · let D : Finset V := insert g (insert s2 (insert d (insert s1 (insert x (insert u ({z} : Finset V))))))
              have hD_card : D.card ≤ 7 := by
                dsimp only [D]
                have c1 := card_insert_le g (insert s2 (insert d (insert s1 (insert x (insert u ({z} : Finset V))))))
                have c2 := card_insert_le s2 (insert d (insert s1 (insert x (insert u ({z} : Finset V)))))
                have c3 := card_insert_le d (insert s1 (insert x (insert u ({z} : Finset V))))
                have c4 := card_insert_le s1 (insert x (insert u ({z} : Finset V)))
                have c5 := card_insert_le x (insert u ({z} : Finset V))
                have c6 := card_insert_le u ({z} : Finset V)
                rw [card_singleton] at c6; omega
              have hD_conn : IsConnectedSet G D := by
                dsimp only [D]
                have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
                have h1 := isConnectedSet_insert_of_adj G h0 (by simp) hzu.symm
                have h2 := isConnectedSet_insert_of_adj G h1 (by simp) hux.symm
                have h3 := isConnectedSet_insert_of_adj G h2 (by simp) hxs1.symm
                have h4 := isConnectedSet_insert_of_adj G h3 (by simp) hds1
                have h5 := isConnectedSet_insert_of_adj G h4 (by simp) hds2.symm
                rcases hggood with hg1 | hg2
                · exact isConnectedSet_insert_of_adj G h5 (by simp) hg1
                · exact isConnectedSet_insert_of_adj G h5 (by simp) hg2
              exact hcds D hD_card hD_conn (delZ_s4_k2_n15_345_dom G z s1 s2 g S hS_eq f fib hfib i5 r3 r4 hi5_r3 hi5_r4 hr3_r4 hdom3 hdom4 hdom5g2 D (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]))
            · let D : Finset V := insert g (insert s1 (insert d (insert s2 (insert x (insert u ({z} : Finset V))))))
              have hD_card : D.card ≤ 7 := by
                dsimp only [D]
                have c1 := card_insert_le g (insert s1 (insert d (insert s2 (insert x (insert u ({z} : Finset V))))))
                have c2 := card_insert_le s1 (insert d (insert s2 (insert x (insert u ({z} : Finset V)))))
                have c3 := card_insert_le d (insert s2 (insert x (insert u ({z} : Finset V))))
                have c4 := card_insert_le s2 (insert x (insert u ({z} : Finset V)))
                have c5 := card_insert_le x (insert u ({z} : Finset V))
                have c6 := card_insert_le u ({z} : Finset V)
                rw [card_singleton] at c6; omega
              have hD_conn : IsConnectedSet G D := by
                dsimp only [D]
                have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
                have h1 := isConnectedSet_insert_of_adj G h0 (by simp) hzu.symm
                have h2 := isConnectedSet_insert_of_adj G h1 (by simp) hux.symm
                have h3 := isConnectedSet_insert_of_adj G h2 (by simp) hxs2.symm
                have h4 := isConnectedSet_insert_of_adj G h3 (by simp) hds2
                have h5 := isConnectedSet_insert_of_adj G h4 (by simp) hds1.symm
                rcases hggood with hg1 | hg2
                · exact isConnectedSet_insert_of_adj G h5 (by simp) hg1
                · exact isConnectedSet_insert_of_adj G h5 (by simp) hg2
              exact hcds D hD_card hD_conn (delZ_s4_k2_n15_345_dom G z s1 s2 g S hS_eq f fib hfib i5 r3 r4 hi5_r3 hi5_r4 hr3_r4 hdom3 hdom4 hdom5g2 D (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]))
            · rcases hggood with hg1 | hg2
              · let D : Finset V := insert s2 (insert d (insert s1 (insert g (insert x (insert u ({z} : Finset V))))))
                have hD_card : D.card ≤ 7 := by
                  dsimp only [D]
                  have c1 := card_insert_le s2 (insert d (insert s1 (insert g (insert x (insert u ({z} : Finset V))))))
                  have c2 := card_insert_le d (insert s1 (insert g (insert x (insert u ({z} : Finset V)))))
                  have c3 := card_insert_le s1 (insert g (insert x (insert u ({z} : Finset V))))
                  have c4 := card_insert_le g (insert x (insert u ({z} : Finset V)))
                  have c5 := card_insert_le x (insert u ({z} : Finset V))
                  have c6 := card_insert_le u ({z} : Finset V)
                  rw [card_singleton] at c6; omega
                have hD_conn : IsConnectedSet G D := by
                  dsimp only [D]
                  have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
                  have h1 := isConnectedSet_insert_of_adj G h0 (by simp) hzu.symm
                  have h2 := isConnectedSet_insert_of_adj G h1 (by simp) hux.symm
                  have h3 := isConnectedSet_insert_of_adj G h2 (by simp) hxg.symm
                  have h4 := isConnectedSet_insert_of_adj G h3 (by simp) hg1.symm
                  have h5 := isConnectedSet_insert_of_adj G h4 (by simp) hds1
                  exact isConnectedSet_insert_of_adj G h5 (by simp) hds2.symm
                exact hcds D hD_card hD_conn (delZ_s4_k2_n15_345_dom G z s1 s2 g S hS_eq f fib hfib i5 r3 r4 hi5_r3 hi5_r4 hr3_r4 hdom3 hdom4 hdom5g2 D (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]))
              · let D : Finset V := insert s1 (insert d (insert s2 (insert g (insert x (insert u ({z} : Finset V))))))
                have hD_card : D.card ≤ 7 := by
                  dsimp only [D]
                  have c1 := card_insert_le s1 (insert d (insert s2 (insert g (insert x (insert u ({z} : Finset V))))))
                  have c2 := card_insert_le d (insert s2 (insert g (insert x (insert u ({z} : Finset V)))))
                  have c3 := card_insert_le s2 (insert g (insert x (insert u ({z} : Finset V))))
                  have c4 := card_insert_le g (insert x (insert u ({z} : Finset V)))
                  have c5 := card_insert_le x (insert u ({z} : Finset V))
                  have c6 := card_insert_le u ({z} : Finset V)
                  rw [card_singleton] at c6; omega
                have hD_conn : IsConnectedSet G D := by
                  dsimp only [D]
                  have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
                  have h1 := isConnectedSet_insert_of_adj G h0 (by simp) hzu.symm
                  have h2 := isConnectedSet_insert_of_adj G h1 (by simp) hux.symm
                  have h3 := isConnectedSet_insert_of_adj G h2 (by simp) hxg.symm
                  have h4 := isConnectedSet_insert_of_adj G h3 (by simp) hg2.symm
                  have h5 := isConnectedSet_insert_of_adj G h4 (by simp) hds2
                  exact isConnectedSet_insert_of_adj G h5 (by simp) hds1.symm
                exact hcds D hD_card hD_conn (delZ_s4_k2_n15_345_dom G z s1 s2 g S hS_eq f fib hfib i5 r3 r4 hi5_r3 hi5_r4 hr3_r4 hdom3 hdom4 hdom5g2 D (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]))
  · -- ===== NO-DOUBLE =====
    push_neg at hdouble
    have hi3_z : ∀ v ∈ fib r3, G.Adj v z := fun v hv => by
      have h12 := hdom3 v hv
      rcases h12 with h1 | h2
      · have hn2 : ¬ G.Adj v s2 := fun h2' => hdouble v h1 h2'
        exact delZ_s4_single_z3 G z hrest s1 s2 S hS_eq (fib r3) hr3_3 (hzF r3) (hclosed r3) v hv h1 hn2
      · have hn1 : ¬ G.Adj v s1 := fun h1 => hdouble v h1 h2
        exact delZ_s4_single_z3' G z hrest s1 s2 S hS_eq (fib r3) hr3_3 (hzF r3) (hclosed r3) v hv h2 hn1
    have hz_n45 : ∀ x ∈ fib i5 ∪ fib r4, ¬ G.Adj z x := fun x hx5 hzx => by
      have hx_not_r3 : x ∉ fib r3 := by
        rw [Finset.mem_union] at hx5
        rcases hx5 with hx5a | hx4
        · exact Finset.disjoint_left.mp (by
            exact Finset.disjoint_left.mpr fun y hy3 hy5 => by
              obtain ⟨_, hf3⟩ := (Finset.mem_filter.mp hy3).2
              obtain ⟨_, hf5⟩ := (Finset.mem_filter.mp hy5).2
              exact hi5_r3 (hf3.symm.trans hf5)) hx5a
        · exact Finset.disjoint_left.mp (by
            exact Finset.disjoint_left.mpr fun y hy3 hy4 => by
              obtain ⟨_, hf3⟩ := (Finset.mem_filter.mp hy3).2
              obtain ⟨_, hf4⟩ := (Finset.mem_filter.mp hy4).2
              exact hr3_r4 (hf4.symm.trans hf3)) hx4
      have hsub : fib r3 ∪ ({x} : Finset V) ⊆ G.neighborFinset z := fun y hy => by
        rw [Finset.mem_union] at hy
        rcases hy with hy3 | hyx
        · exact (G.mem_neighborFinset z y).mpr (hi3_z y hy3).symm
        · rw [Finset.mem_singleton] at hyx
          exact (G.mem_neighborFinset z y).mpr (hyx.symm ▸ hzx)
      have hcard : (fib r3 ∪ ({x} : Finset V)).card = 4 := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun y hy hys => by
          rw [Finset.mem_singleton] at hys
          exact hx_not_r3 (hys ▸ hy)), hr3_3, Finset.card_singleton]
      have hle := card_le_card hsub
      rw [hcard, G.card_neighborFinset_eq_degree] at hle
      omega
    have hfind := delZ_s4_k2_n15_345_nots12_finder G hConn z hrest hdz hn15 S hzS hS2 f hf hno s1 s2 hS_eq hns12 r3 i5 r4 hr3_card hi5_card hr4_card hi5_r4 hdom3
    rcases hfind with hdbl | hmixed | hsingle
    · exact False.elim (hdbl.elim (fun d h => hdouble d h.1 h.2))
    · -- mixed
      obtain ⟨v1, v2, hv1, hv2, h1, h2, hv1z, hv2z⟩ := hmixed
      have hv1' : v1 ∈ fib r3 := by simpa [fib] using hv1
      have hv2' : v2 ∈ fib r3 := by simpa [fib] using hv2
      obtain ⟨g5, hg5F, hg5good⟩ := hgood5
      have hdom5g := dom5 g5 hg5F hg5good
      let D : Finset V := insert g5 (insert s2 (insert v2 (insert z (insert v1 ({s1} : Finset V)))))
      have hD_card : D.card ≤ 7 := by
        dsimp only [D]
        have c1 := card_insert_le g5 (insert s2 (insert v2 (insert z (insert v1 ({s1} : Finset V)))))
        have c2 := card_insert_le s2 (insert v2 (insert z (insert v1 ({s1} : Finset V))))
        have c3 := card_insert_le v2 (insert z (insert v1 ({s1} : Finset V)))
        have c4 := card_insert_le z (insert v1 ({s1} : Finset V))
        have c5 := card_insert_le v1 ({s1} : Finset V)
        rw [card_singleton] at c5; omega
      have hD_conn : IsConnectedSet G D := by
        dsimp only [D]
        have h0 : IsConnectedSet G ({s1} : Finset V) := isConnectedSet_singleton G s1
        have hv1c := isConnectedSet_insert_of_adj G h0 (by simp) h1
        have hv2c := isConnectedSet_insert_of_adj G hv1c (by simp) hv1z.symm
        have hv3c := isConnectedSet_insert_of_adj G hv2c (by simp) hv2z
        have hv4c := isConnectedSet_insert_of_adj G hv3c (by simp) h2.symm
        rcases hg5good with hg1 | hg2 | hgz
        · exact isConnectedSet_insert_of_adj G hv4c (by simp) hg1
        · exact isConnectedSet_insert_of_adj G hv4c (by simp) hg2
        · exact isConnectedSet_insert_of_adj G hv4c (by simp) hgz
      exact hcds D hD_card hD_conn (delZ_s4_k2_n15_345_dom G z s1 s2 g5 S hS_eq f fib hfib i5 r3 r4 hi5_r3 hi5_r4 hr3_r4 hdom3 hdom4 hdom5g D (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]))
    · -- single-type
      obtain ⟨i, v, w, a, hieq, hv, hw, ha, hvz, htype, hconn⟩ := hsingle
      have hv' : v ∈ fib r3 := by simpa [fib] using hv
      have hw' : w ∈ fib i := by simpa [fib] using hw
      have ha' : a ∈ fib i := by simpa [fib] using ha
      rcases htype with hst1 | hst2
      · -- v~s1, w~s1, a~s2
        obtain ⟨hvs1, hws1, has2⟩ := hst1
        have hz_not_i : ∀ x ∈ fib i, ¬ G.Adj x z := by
          rcases hieq with hi5a | hi4a
          · exact fun x hx h => hz_n45 x (mem_union_left _ (hi5a ▸ hx)) h.symm
          · exact fun x hx h => hz_n45 x (mem_union_right _ (hi4a ▸ hx)) h.symm
        have hw_ns2 : ¬ G.Adj w s2 := fun h => hdouble w hws1 h
        have hw_nz : ¬ G.Adj w z := hz_not_i w hw'
        have hw_ne_a : w ≠ a := fun h => hdouble w hws1 (h ▸ has2)
        by_cases hi_i5 : i = i5
        · -- bridge in F5
          have hw_i5 : w ∈ fib i5 := hi_i5.symm ▸ hw'
          have hdom5w := dom5 w hw_i5 (Or.inl hws1)
          rcases hconn with hwa | hb
          · let D : Finset V := insert s2 (insert a (insert w (insert z (insert v ({s1} : Finset V)))))
            have hD_card : D.card ≤ 7 := by
              dsimp only [D]
              have c1 := card_insert_le s2 (insert a (insert w (insert z (insert v ({s1} : Finset V)))))
              have c2 := card_insert_le a (insert w (insert z (insert v ({s1} : Finset V))))
              have c3 := card_insert_le w (insert z (insert v ({s1} : Finset V)))
              have c4 := card_insert_le z (insert v ({s1} : Finset V))
              have c5 := card_insert_le v ({s1} : Finset V)
              rw [card_singleton] at c5; omega
            have hD_conn : IsConnectedSet G D := by
              dsimp only [D]
              have h0 : IsConnectedSet G ({s1} : Finset V) := isConnectedSet_singleton G s1
              have hv1c := isConnectedSet_insert_of_adj G h0 (by simp) hvs1
              have hv2c := isConnectedSet_insert_of_adj G hv1c (by simp) hvz.symm
              have hv3c := isConnectedSet_insert_of_adj G hv2c (by simp) hws1
              have hv4c := isConnectedSet_insert_of_adj G hv3c (by simp) hwa.symm
              exact isConnectedSet_insert_of_adj G hv4c (by simp) has2.symm
            exact hcds D hD_card hD_conn (delZ_s4_k2_n15_345_dom G z s1 s2 w S hS_eq f fib hfib i5 r3 r4 hi5_r3 hi5_r4 hr3_r4 hdom3 hdom4 hdom5w D (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]))
          · obtain ⟨b, hbi, hwb, hab⟩ := hb
            let D : Finset V := insert s2 (insert a (insert b (insert w (insert z (insert v ({s1} : Finset V))))))
            have hD_card : D.card ≤ 7 := by
              dsimp only [D]
              have c1 := card_insert_le s2 (insert a (insert b (insert w (insert z (insert v ({s1} : Finset V))))))
              have c2 := card_insert_le a (insert b (insert w (insert z (insert v ({s1} : Finset V)))))
              have c3 := card_insert_le b (insert w (insert z (insert v ({s1} : Finset V))))
              have c4 := card_insert_le w (insert z (insert v ({s1} : Finset V)))
              have c5 := card_insert_le z (insert v ({s1} : Finset V))
              have c6 := card_insert_le v ({s1} : Finset V)
              rw [card_singleton] at c6; omega
            have hD_conn : IsConnectedSet G D := by
              dsimp only [D]
              have h0 : IsConnectedSet G ({s1} : Finset V) := isConnectedSet_singleton G s1
              have hv1c := isConnectedSet_insert_of_adj G h0 (by simp) hvs1
              have hv2c := isConnectedSet_insert_of_adj G hv1c (by simp) hvz.symm
              have hv3c := isConnectedSet_insert_of_adj G hv2c (by simp) hws1
              have hv4c := isConnectedSet_insert_of_adj G hv3c (by simp) hwb.symm
              have hv5c := isConnectedSet_insert_of_adj G hv4c (by simp) hab
              exact isConnectedSet_insert_of_adj G hv5c (by simp) has2.symm
            exact hcds D hD_card hD_conn (delZ_s4_k2_n15_345_dom G z s1 s2 w S hS_eq f fib hfib i5 r3 r4 hi5_r3 hi5_r4 hr3_r4 hdom3 hdom4 hdom5w D (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]))
        · -- bridge in F4
          have hw_r4 : w ∈ fib r4 := by
            rcases hieq with h5e | h4e
            · exact False.elim (hi_i5 h5e)
            · exact h4e.symm ▸ hw'
          have ha_r4 : a ∈ fib r4 := by
            rcases hieq with h5e | h4e
            · exact False.elim (hi_i5 h5e)
            · exact h4e.symm ▸ ha'
          obtain ⟨g5, hg5F, hg5good⟩ := hgood5
          have hdom5g := dom5 g5 hg5F hg5good
          have hwa : G.Adj w a := delZ_s4_single_univ4 G z hrest s1 s2 S hS_eq (fib r4) hr4_le4 (hzF r4) (hs1F r4) (hclosed r4) w a hw_r4 ha_r4 hw_ne_a hws1 hw_ns2 hw_nz
          let D : Finset V := insert g5 (insert s2 (insert a (insert w (insert z (insert v ({s1} : Finset V))))))
          have hD_card : D.card ≤ 7 := by
            dsimp only [D]
            have c1 := card_insert_le g5 (insert s2 (insert a (insert w (insert z (insert v ({s1} : Finset V))))))
            have c2 := card_insert_le s2 (insert a (insert w (insert z (insert v ({s1} : Finset V)))))
            have c3 := card_insert_le a (insert w (insert z (insert v ({s1} : Finset V))))
            have c4 := card_insert_le w (insert z (insert v ({s1} : Finset V)))
            have c5 := card_insert_le z (insert v ({s1} : Finset V))
            have c6 := card_insert_le v ({s1} : Finset V)
            rw [card_singleton] at c6; omega
          have hD_conn : IsConnectedSet G D := by
            dsimp only [D]
            have h0 : IsConnectedSet G ({s1} : Finset V) := isConnectedSet_singleton G s1
            have hv1c := isConnectedSet_insert_of_adj G h0 (by simp) hvs1
            have hv2c := isConnectedSet_insert_of_adj G hv1c (by simp) hvz.symm
            have hv3c := isConnectedSet_insert_of_adj G hv2c (by simp) hws1
            have hv4c := isConnectedSet_insert_of_adj G hv3c (by simp) hwa.symm
            have hv5c := isConnectedSet_insert_of_adj G hv4c (by simp) has2.symm
            rcases hg5good with hg1 | hg2 | hgz
            · exact isConnectedSet_insert_of_adj G hv5c (by simp) hg1
            · exact isConnectedSet_insert_of_adj G hv5c (by simp) hg2
            · exact isConnectedSet_insert_of_adj G hv5c (by simp) hgz
          exact hcds D hD_card hD_conn (delZ_s4_k2_n15_345_dom G z s1 s2 g5 S hS_eq f fib hfib i5 r3 r4 hi5_r3 hi5_r4 hr3_r4 hdom3 hdom4 hdom5g D (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]))
      · -- v~s2, w~s2, a~s1 (symmetric)
        obtain ⟨hvs2, hws2, has1⟩ := hst2
        have hz_not_i : ∀ x ∈ fib i, ¬ G.Adj x z := by
          rcases hieq with hi5a | hi4a
          · exact fun x hx h => hz_n45 x (mem_union_left _ (hi5a ▸ hx)) h.symm
          · exact fun x hx h => hz_n45 x (mem_union_right _ (hi4a ▸ hx)) h.symm
        have hw_ns1 : ¬ G.Adj w s1 := fun h => hdouble w h hws2
        have hw_nz : ¬ G.Adj w z := hz_not_i w hw'
        have hw_ne_a : w ≠ a := fun h => hdouble w (h ▸ has1) hws2
        by_cases hi_i5 : i = i5
        · have hw_i5 : w ∈ fib i5 := hi_i5.symm ▸ hw'
          have hdom5w := dom5 w hw_i5 (Or.inr (Or.inl hws2))
          rcases hconn with hwa | hb
          · let D : Finset V := insert s1 (insert a (insert w (insert z (insert v ({s2} : Finset V)))))
            have hD_card : D.card ≤ 7 := by
              dsimp only [D]
              have c1 := card_insert_le s1 (insert a (insert w (insert z (insert v ({s2} : Finset V)))))
              have c2 := card_insert_le a (insert w (insert z (insert v ({s2} : Finset V))))
              have c3 := card_insert_le w (insert z (insert v ({s2} : Finset V)))
              have c4 := card_insert_le z (insert v ({s2} : Finset V))
              have c5 := card_insert_le v ({s2} : Finset V)
              rw [card_singleton] at c5; omega
            have hD_conn : IsConnectedSet G D := by
              dsimp only [D]
              have h0 : IsConnectedSet G ({s2} : Finset V) := isConnectedSet_singleton G s2
              have hv1c := isConnectedSet_insert_of_adj G h0 (by simp) hvs2
              have hv2c := isConnectedSet_insert_of_adj G hv1c (by simp) hvz.symm
              have hv3c := isConnectedSet_insert_of_adj G hv2c (by simp) hws2
              have hv4c := isConnectedSet_insert_of_adj G hv3c (by simp) hwa.symm
              exact isConnectedSet_insert_of_adj G hv4c (by simp) has1.symm
            exact hcds D hD_card hD_conn (delZ_s4_k2_n15_345_dom G z s1 s2 w S hS_eq f fib hfib i5 r3 r4 hi5_r3 hi5_r4 hr3_r4 hdom3 hdom4 hdom5w D (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]))
          · obtain ⟨b, hbi, hwb, hab⟩ := hb
            let D : Finset V := insert s1 (insert a (insert b (insert w (insert z (insert v ({s2} : Finset V))))))
            have hD_card : D.card ≤ 7 := by
              dsimp only [D]
              have c1 := card_insert_le s1 (insert a (insert b (insert w (insert z (insert v ({s2} : Finset V))))))
              have c2 := card_insert_le a (insert b (insert w (insert z (insert v ({s2} : Finset V)))))
              have c3 := card_insert_le b (insert w (insert z (insert v ({s2} : Finset V))))
              have c4 := card_insert_le w (insert z (insert v ({s2} : Finset V)))
              have c5 := card_insert_le z (insert v ({s2} : Finset V))
              have c6 := card_insert_le v ({s2} : Finset V)
              rw [card_singleton] at c6; omega
            have hD_conn : IsConnectedSet G D := by
              dsimp only [D]
              have h0 : IsConnectedSet G ({s2} : Finset V) := isConnectedSet_singleton G s2
              have hv1c := isConnectedSet_insert_of_adj G h0 (by simp) hvs2
              have hv2c := isConnectedSet_insert_of_adj G hv1c (by simp) hvz.symm
              have hv3c := isConnectedSet_insert_of_adj G hv2c (by simp) hws2
              have hv4c := isConnectedSet_insert_of_adj G hv3c (by simp) hwb.symm
              have hv5c := isConnectedSet_insert_of_adj G hv4c (by simp) hab
              exact isConnectedSet_insert_of_adj G hv5c (by simp) has1.symm
            exact hcds D hD_card hD_conn (delZ_s4_k2_n15_345_dom G z s1 s2 w S hS_eq f fib hfib i5 r3 r4 hi5_r3 hi5_r4 hr3_r4 hdom3 hdom4 hdom5w D (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]))
        · have hw_r4 : w ∈ fib r4 := by
            rcases hieq with h5e | h4e
            · exact False.elim (hi_i5 h5e)
            · exact h4e.symm ▸ hw'
          have ha_r4 : a ∈ fib r4 := by
            rcases hieq with h5e | h4e
            · exact False.elim (hi_i5 h5e)
            · exact h4e.symm ▸ ha'
          have hwa : G.Adj w a := delZ_s4_single_univ4' G z hrest s1 s2 S hS_eq (fib r4) hr4_le4 (hzF r4) (hs2F r4) (hclosed r4) w a hw_r4 ha_r4 hw_ne_a hws2 hw_ns1 hw_nz
          obtain ⟨g5, hg5F, hg5good⟩ := hgood5
          have hdom5g := dom5 g5 hg5F hg5good
          let D : Finset V := insert g5 (insert s1 (insert a (insert w (insert z (insert v ({s2} : Finset V))))))
          have hD_card : D.card ≤ 7 := by
            dsimp only [D]
            have c1 := card_insert_le g5 (insert s1 (insert a (insert w (insert z (insert v ({s2} : Finset V))))))
            have c2 := card_insert_le s1 (insert a (insert w (insert z (insert v ({s2} : Finset V)))))
            have c3 := card_insert_le a (insert w (insert z (insert v ({s2} : Finset V))))
            have c4 := card_insert_le w (insert z (insert v ({s2} : Finset V)))
            have c5 := card_insert_le z (insert v ({s2} : Finset V))
            have c6 := card_insert_le v ({s2} : Finset V)
            rw [card_singleton] at c6; omega
          have hD_conn : IsConnectedSet G D := by
            dsimp only [D]
            have h0 : IsConnectedSet G ({s2} : Finset V) := isConnectedSet_singleton G s2
            have hv1c := isConnectedSet_insert_of_adj G h0 (by simp) hvs2
            have hv2c := isConnectedSet_insert_of_adj G hv1c (by simp) hvz.symm
            have hv3c := isConnectedSet_insert_of_adj G hv2c (by simp) hws2
            have hv4c := isConnectedSet_insert_of_adj G hv3c (by simp) hwa.symm
            have hv5c := isConnectedSet_insert_of_adj G hv4c (by simp) has1.symm
            rcases hg5good with hg1 | hg2 | hgz
            · exact isConnectedSet_insert_of_adj G hv5c (by simp) hg1
            · exact isConnectedSet_insert_of_adj G hv5c (by simp) hg2
            · exact isConnectedSet_insert_of_adj G hv5c (by simp) hgz
          exact hcds D hD_card hD_conn (delZ_s4_k2_n15_345_dom G z s1 s2 g5 S hS_eq f fib hfib i5 r3 r4 hi5_r3 hi5_r4 hr3_r4 hdom3 hdom4 hdom5g D (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D]))

/-- `k = 2`, `n = 15`, multiset `(3,4,5)`, `¬ s₁ ~ s₂`. -/
theorem delZ_s4_k2_n15_345_nots12_contra (G : SimpleGraph V) [DecidableRel G.Adj]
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
    (hns12 : ¬ G.Adj s1 s2) : False := by
  classical
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  obtain ⟨i5, hi5_5⟩ := hi5
  have hi5_5' : (fib i5).card = 5 := by simpa [fib] using hi5_5
  have hge3' : ∀ i : Fin 3, 3 ≤ (fib i).card := fun i => by simpa [fib] using hge3 i
  have hle5' : ∀ i : Fin 3, (fib i).card ≤ 5 := fun i => by simpa [fib] using hle5 i
  have hsum : ∑ i : Fin 3, (fib i).card = 12 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h12 : Fintype.card V - 1 - S.card = 12 := by omega
    simpa [fib] using h.trans h12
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
      rw [Finset.sum_insert (by rw [Finset.mem_singleton]; exact hpq)]; simp
    rw [h2, hsum] at h1
    omega
  have hpq_cards : ((fib p).card = 3 ∧ (fib q).card = 4) ∨ ((fib p).card = 4 ∧ (fib q).card = 3) := by
    have hpg := hge3' p; have hqg := hge3' q
    have hpl := hle5' p; have hql := hle5' q
    have hsumq : (fib p).card + (fib q).card = 7 := by omega
    omega
  rcases hpq_cards with ⟨hp3, hq4⟩ | ⟨hp4, hq3⟩
  · exact delZ_s4_k2_n15_345_nots12_core G hConn z hrest hdz hLs hn15 S hzS hS2 f hf hno
      i5 p q hi5_5 (by simpa [fib] using hp3) (by simpa [fib] using hq4)
      hp_ne.symm hq_ne.symm hpq
      s1 s2 hS_eq hns12
  · exact delZ_s4_k2_n15_345_nots12_core G hConn z hrest hdz hLs hn15 S hzS hS2 f hf hno
      i5 q p hi5_5 (by simpa [fib] using hq3) (by simpa [fib] using hp4)
      hq_ne.symm hp_ne.symm hpq.symm
      s1 s2 hS_eq hns12



end WOWII190
