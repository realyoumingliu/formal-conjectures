import WOWII190.R38_S4_K2n16
import WOWII190.Absorption

set_option maxHeartbeats 600000

/-! `k = 2`, `n = 16`, multiset `(3,4,6)`.

Structure: `D = {z, s₁, s₂} ∪ C` where `C` (≤ 5 vertices) simultaneously (a) connects
`{z, s₁, s₂}` and (b) dominates every bad vertex of the size-6 fiber. -/

noncomputable section
namespace WOWII190
open SimpleGraph Finset Classical
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If all `A`-neighbours of `v ∈ F` lie in an `r`-element set, then `v` has at most `r`
neighbours in `F ∪ S ∪ {z}` and hence `≥ 4 - r` neighbours inside `F`. -/
private lemma n16_346_internal_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset V) (S : Finset V) (z : V)
    (hclosed : ∀ v ∈ F, ∀ w, G.Adj v w → w ∈ F ∨ w ∈ S ∨ w = z)
    (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (v : V) (hv : v ∈ F) (hvz : v ≠ z) (r : ℕ)
    (hA : (G.neighborFinset v ∩ insert z S).card ≤ r) :
    4 - r ≤ (G.neighborFinset v ∩ F).card := by
  classical
  have hdeg : 4 ≤ (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest v hvz
  have hsub : G.neighborFinset v ⊆ (G.neighborFinset v ∩ F) ∪ (G.neighborFinset v ∩ insert z S) := by
    intro w hw
    have hadj := (G.mem_neighborFinset v w).mp hw
    rcases hclosed v hv w hadj with hwF | hwS | hwz
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwF⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, Finset.mem_insert_of_mem hwS⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, hwz ▸ Finset.mem_insert_self z S⟩)
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

private lemma reachIn_cons_step' (G : SimpleGraph V) {D : Finset V} {u v w : V}
    (hu : u ∈ D) (hadj : G.Adj u v) (hreach : ReachIn G D v w) : ReachIn G D u w := by
  obtain ⟨p, hp⟩ := hreach
  refine ⟨SimpleGraph.Walk.cons hadj p, ?_⟩
  intro x hx
  rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact hu
  · exact hp x hx

private lemma walk_len_cast (G : SimpleGraph V) {a b w0 : V} (h : a = b) (w : G.Walk a w0) :
    (h ▸ w).length = w.length := by
  cases h; rfl

private lemma isConnectedSet_of_root (G : SimpleGraph V) {D : Finset V} {r : V} (hr : r ∈ D)
    (h : ∀ u ∈ D, ReachIn G D u r) : IsConnectedSet G D := by
  refine ⟨⟨r, hr⟩, ?_⟩
  intro u hu v hv
  exact reachIn_trans (h u hu) (reachIn_symm (h v hv))

/-- Assembly step: given a connector/dominator set `C` of size `≤ 5` for the size-6 fiber,
`D = {z, s₁, s₂} ∪ C` is a CDS of size `≤ 8`, contradicting `Ls G < 8`. -/
private lemma n16_346_assemble (G : SimpleGraph V) [DecidableRel G.Adj]
    (z s1 s2 : V) (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (fib : Fin 3 → Finset V)
    (i3 i4 i6 : Fin 3)
    (hcoverV : ∀ v : V, v ∈ fib i3 ∨ v ∈ fib i4 ∨ v ∈ fib i6 ∨ v ∈ S ∨ v = z)
    (hD3 : ∀ v ∈ fib i3, G.Adj v s1 ∨ G.Adj v s2)
    (hD4 : ∀ v ∈ fib i4, G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z)
    (hSmem : ∀ v, v ∈ S → v = s1 ∨ v = s2)
    (hcds : ∀ D : Finset V, D.card ≤ 8 → IsConnectedSet G D → IsDomSet G D → False)
    (C : Finset V) (hCcard : C.card ≤ 5)
    (hCconn : IsConnectedSet G (insert z (insert s1 (insert s2 C))))
    (hCdom : ∀ w ∈ fib i6, ¬ G.Adj w s1 → ¬ G.Adj w s2 → ¬ G.Adj w z →
      w ∈ C ∨ ∃ x ∈ C, G.Adj w x) : False := by
  classical
  let D : Finset V := insert z (insert s1 (insert s2 C))
  have hD_card : D.card ≤ 8 := by
    dsimp only [D]
    have c1 := card_insert_le z (insert s1 (insert s2 C))
    have c2 := card_insert_le s1 (insert s2 C)
    have c3 := card_insert_le s2 C
    omega
  have hD_conn : IsConnectedSet G D := hCconn
  have hD_dom : IsDomSet G D := by
    intro v
    rcases hcoverV v with h | h | h | h | h
    · rcases hD3 v h with h1 | h2
      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
    · rcases hD4 v h with h1 | h2 | h3
      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
      · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr h3)⟩
    · by_cases hgood : G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z
      · rcases hgood with h1 | h2 | h3
        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h1)⟩
        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h2)⟩
        · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr h3)⟩
      · push_neg at hgood
        rcases hCdom v h hgood.1 hgood.2.1 hgood.2.2 with hvC | ⟨x, hxC, hwx⟩
        · exact ⟨v, by simp [D, hvC], mem_insert_self v (G.neighborFinset v)⟩
        · exact ⟨x, by simp [D, hxC], mem_insert_of_mem ((G.mem_neighborFinset v x).mpr hwx)⟩
    · rcases hSmem v h with hv | hv
      · exact ⟨s1, by simp [D], by rw [hv]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
      · exact ⟨s2, by simp [D], by rw [hv]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
    · exact ⟨z, by simp [D], by rw [h]; exact mem_insert_self z (G.neighborFinset z)⟩
  exact hcds D hD_card hD_conn hD_dom

/-- `k = 2`, `n = 16`, multiset `(3,4,6)`. -/
theorem delZ_s4_k2_n16_346_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn16 : Fintype.card V = 16)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (i3 i4 i6 : Fin 3) (h34 : i3 ≠ i4) (h36 : i3 ≠ i6) (h46 : i4 ≠ i6)
    (hcard3 : (delZ_s4_cutFiber z S f i3).card = 3)
    (hcard4 : (delZ_s4_cutFiber z S f i4).card = 4)
    (hcard6 : (delZ_s4_cutFiber z S f i6).card = 6) : False := by
  classical
  obtain ⟨s1, s2, hs12, hS_eq⟩ := Finset.card_eq_two.mp hS2
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hzs1 : z ≠ s1 := fun h => hzS (h ▸ hs1S)
  have hzs2 : z ≠ s2 := fun h => hzS (h ▸ hs2S)
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hc3 : (fib i3).card = 3 := by simpa [fib] using hcard3
  have hc4 : (fib i4).card = 4 := by simpa [fib] using hcard4
  have hc6 : (fib i6).card = 6 := by simpa [fib] using hcard6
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
  -- covering of `Fin 3`
  have hcover3 : ∀ t : Fin 3, t = i3 ∨ t = i4 ∨ t = i6 := by
    have hcard3' : ({i3, i4, i6} : Finset (Fin 3)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by
            intro h; rcases Finset.mem_insert.mp h with h' | h'
            · exact h34 h'
            · exact h36 (Finset.mem_singleton.mp h')),
          Finset.card_insert_of_notMem (by
            intro h; exact h46 (Finset.mem_singleton.mp h)),
          Finset.card_singleton]
    have huniv : ({i3, i4, i6} : Finset (Fin 3)) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [card_univ, Fintype.card_fin]; omega
    intro t
    have ht : t ∈ ({i3, i4, i6} : Finset (Fin 3)) := by rw [huniv]; exact Finset.mem_univ t
    simpa only [Finset.mem_insert, Finset.mem_singleton] using ht
  have hcoverV : ∀ v : V, v ∈ fib i3 ∨ v ∈ fib i4 ∨ v ∈ fib i6 ∨ v ∈ S ∨ v = z := by
    intro v
    by_cases hvz : v = z
    · exact Or.inr (Or.inr (Or.inr (Or.inr hvz)))
    · by_cases hvS : v ∈ S
      · exact Or.inr (Or.inr (Or.inr (Or.inl hvS)))
      · have hvf : v ∈ fib (f ⟨v, hvz, hvS⟩) := by
          dsimp only [fib, delZ_s4_cutFiber]; exact mem_filter.mpr ⟨mem_univ v, ⟨⟨hvz, hvS⟩, rfl⟩⟩
        rcases hcover3 (f ⟨v, hvz, hvS⟩) with h | h | h
        · exact Or.inl (h ▸ hvf)
        · exact Or.inr (Or.inl (h ▸ hvf))
        · exact Or.inr (Or.inr (Or.inl (h ▸ hvf)))
  have hSmem : ∀ v, v ∈ S → v = s1 ∨ v = s2 := by
    intro v hv; rw [hS_eq] at hv; simpa using hv
  have hD3 : ∀ v ∈ fib i3, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
    delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib i3) hc3 (hzF i3) (hclosed i3) v hv
  have hD4 : ∀ v ∈ fib i4, G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z := fun v hv =>
    delZ_s4_dom3_le4 G z hrest s1 s2 S hS_eq (fib i4) (by omega) (hzF i4) (hclosed i4) v hv
  -- good vertex of `fib i6`
  have hgood6 : ∃ g ∈ fib i6, G.Adj g s1 ∨ G.Adj g s2 ∨ G.Adj g z := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hc6]; norm_num)
    obtain ⟨g, hgF, b, hbF, hgb⟩ := delZ_s4_exists_edge_leaving G hConn (fib i6) hx (hs1F i6)
    have hc := hclosed i6 g hgF b hgb
    rcases hc with hb | hb | hb
    · exact False.elim (hbF hb)
    · rw [hS_eq] at hb
      rcases Finset.mem_insert.mp hb with h | h
      · exact ⟨g, hgF, Or.inl (h ▸ hgb)⟩
      · exact ⟨g, hgF, Or.inr (Or.inl ((Finset.mem_singleton.mp h) ▸ hgb))⟩
    · exact ⟨g, hgF, Or.inr (Or.inr (hb ▸ hgb))⟩
  obtain ⟨g, hgF, hggood⟩ := hgood6
  have hg_int : ∃ y ∈ fib i6, G.Adj g y := by
    by_contra hnone
    have hnone' : ∀ w ∈ fib i6, ¬ G.Adj g w := fun w hw hgw => hnone ⟨w, hw, hgw⟩
    have hgz : g ≠ z := fun h => hzF i6 (h ▸ hgF)
    have hdeg : 4 ≤ (G.neighborFinset g).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest g hgz
    have hsub : G.neighborFinset g ⊆ ({z, s1, s2} : Finset V) := by
      intro w hw
      have hadj := (G.mem_neighborFinset g w).mp hw
      rcases hclosed i6 g hgF w hadj with hwF | hwS | hwz
      · exact False.elim (hnone' w hwF hadj)
      · rw [hS_eq] at hwS
        rcases Finset.mem_insert.mp hwS with h | h
        · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · rw [Finset.mem_singleton.mp h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rw [hwz]; exact Finset.mem_insert_self _ _
    have hle := Finset.card_le_card hsub
    have h3 : ({z, s1, s2} : Finset V).card ≤ 3 := by
      have c1 := Finset.card_insert_le z (insert s1 ({s2} : Finset V))
      have c2 := Finset.card_insert_le s1 ({s2} : Finset V)
      rw [Finset.card_singleton] at c2; omega
    omega
  obtain ⟨y, hyF, hgy⟩ := hg_int
  have hgyne : g ≠ y := hgy.ne
  -- the pair `{g, y}` dominates all bad vertices of `fib i6`
  have hpair_dom : ∀ w ∈ fib i6, ¬ G.Adj w s1 → ¬ G.Adj w s2 → ¬ G.Adj w z →
      w ∈ ({g, y} : Finset V) ∨ ∃ x ∈ ({g, y} : Finset V), G.Adj w x := by
    intro w hwF hn1 hn2 hnz
    by_cases hwg : w = g
    · exact Or.inl (by rw [hwg]; exact Finset.mem_insert_self _ _)
    · by_cases hwy : w = y
      · exact Or.inl (by rw [hwy]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · right
        by_contra hno'; push_neg at hno'
        have hmiss := delZ_s4_bad_miss_le G z hrest s1 s2 S hS_eq (fib i6) (hzF i6) (hclosed i6) w hwF hn1 hn2 hnz
        rw [hc6] at hmiss
        have hsub : ({g, y} : Finset V) ⊆ ((fib i6).erase w).filter (fun u => ¬ G.Adj w u) := by
          intro u hu
          rcases Finset.mem_insert.mp hu with h | h
          · rw [h]
            exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨Ne.symm hwg, hgF⟩,
              fun hadj => hno' g (Finset.mem_insert_self _ _) hadj⟩
          · have hu' : u = y := Finset.mem_singleton.mp h
            rw [hu']
            exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨Ne.symm hwy, hyF⟩,
              fun hadj => hno' y (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hadj⟩
        have hle := Finset.card_le_card hsub
        have hcard2 : ({g, y} : Finset V).card = 2 := Finset.card_pair hgyne
        rw [hcard2] at hle
        omega
  -- counting lemma for `fib i3`: every vertex has ≤ 1 internal neighbour, hence ≥ 2 `A`-neighbours
  have hmulti : ∀ v ∈ fib i3, (G.Adj v z ∧ G.Adj v s1) ∨ (G.Adj v z ∧ G.Adj v s2) ∨ (G.Adj v s1 ∧ G.Adj v s2) := by
    intro v hv
    have hvz : v ≠ z := fun h => hzF i3 (h ▸ hv)
    have hdeg : 4 ≤ (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest v hvz
    have hsub : G.neighborFinset v ⊆ ({z, s1, s2} : Finset V) ∪ (fib i3).erase v := by
      intro w hw
      have hadj := (G.mem_neighborFinset v w).mp hw
      rcases hclosed i3 v hv w hadj with hwF | hwS | hwz
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hadj.ne.symm, hwF⟩)
      · rw [hS_eq] at hwS
        rcases Finset.mem_insert.mp hwS with h | h
        · exact Finset.mem_union_left _ (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · exact Finset.mem_union_left _ (by rw [Finset.mem_singleton.mp h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      · exact Finset.mem_union_left _ (by rw [hwz]; exact Finset.mem_insert_self _ _)
    have hEcard : ((fib i3).erase v).card = 2 := by rw [Finset.card_erase_of_mem hv, hc3]
    have hcount : 2 ≤ (G.neighborFinset v ∩ ({z, s1, s2} : Finset V)).card := by
      have hsub2 : G.neighborFinset v ⊆ (G.neighborFinset v ∩ ({z, s1, s2} : Finset V)) ∪ ((fib i3).erase v) := by
        intro w hw
        rcases Finset.mem_union.mp (hsub hw) with hA | hE
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hA⟩)
        · exact Finset.mem_union_right _ hE
      have hle := (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
      omega
    by_cases hz : G.Adj v z
    · by_cases h1 : G.Adj v s1
      · exact Or.inl ⟨hz, h1⟩
      · by_cases h2 : G.Adj v s2
        · exact Or.inr (Or.inl ⟨hz, h2⟩)
        · exfalso
          have hsubs : G.neighborFinset v ∩ ({z, s1, s2} : Finset V) ⊆ {z} := by
            intro w hw; rw [Finset.mem_inter, G.mem_neighborFinset] at hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw.2 with rfl | rfl | rfl
            · simp
            · exact absurd hw.1 h1
            · exact absurd hw.1 h2
          have hle := Finset.card_le_card hsubs
          rw [Finset.card_singleton] at hle
          omega
    · by_cases h2 : G.Adj v s2
      · by_cases h1 : G.Adj v s1
        · exact Or.inr (Or.inr ⟨h1, h2⟩)
        · exfalso
          have hsubs : G.neighborFinset v ∩ ({z, s1, s2} : Finset V) ⊆ {s2} := by
            intro w hw; rw [Finset.mem_inter, G.mem_neighborFinset] at hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw.2 with rfl | rfl | rfl
            · exact absurd hw.1 hz
            · exact absurd hw.1 h1
            · simp
          have hle := Finset.card_le_card hsubs
          rw [Finset.card_singleton] at hle
          omega
      · exfalso
        have hsubs : G.neighborFinset v ∩ ({z, s1, s2} : Finset V) ⊆ {s1} := by
          intro w hw; rw [Finset.mem_inter, G.mem_neighborFinset] at hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw.2 with rfl | rfl | rfl
          · exact absurd hw.1 hz
          · simp
          · exact absurd hw.1 h2
        have hle := Finset.card_le_card hsubs
        rw [Finset.card_singleton] at hle
        omega
  -- vertices of `fib i3`
  obtain ⟨v0, v1, v2, hv01, hv02, hv12, hF3eq⟩ := Finset.card_eq_three.mp hc3
  have hv0 : v0 ∈ fib i3 := by rw [hF3eq]; simp
  have hv1 : v1 ∈ fib i3 := by rw [hF3eq]; simp
  have hv2 : v2 ∈ fib i3 := by rw [hF3eq]; simp
  by_cases hall3 : ∃ v ∈ fib i3, G.Adj v z ∧ G.Adj v s1 ∧ G.Adj v s2
  · -- Case A: one vertex connects all three of `A`
    obtain ⟨v, hv, hvz, hv1', hv2'⟩ := hall3
    -- connected set `A ∪ {v, g, y}`
    have hconn : IsConnectedSet G (insert z (insert s1 (insert s2 ({v, g, y} : Finset V)))) := by
      apply isConnectedSet_of_root (G := G) (D := (insert z (insert s1 (insert s2 ({v, g, y} : Finset V))))) (r := v) (by simp)
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h | h | h | h | h
      · rw [h]; exact reachIn_cons_step' G (by simp) hvz.symm (reachIn_refl (by simp))
      · rw [h]; exact reachIn_cons_step' G (by simp) hv1'.symm (reachIn_refl (by simp))
      · rw [h]; exact reachIn_cons_step' G (by simp) hv2'.symm (reachIn_refl (by simp))
      · rw [h]; exact reachIn_refl (by simp)
      · rw [h]; rcases hggood with hh | hh | hh
        · exact reachIn_cons_step' G (by simp) hh (reachIn_cons_step' G (by simp) hv1'.symm (reachIn_refl (by simp)))
        · exact reachIn_cons_step' G (by simp) hh (reachIn_cons_step' G (by simp) hv2'.symm (reachIn_refl (by simp)))
        · exact reachIn_cons_step' G (by simp) hh (reachIn_cons_step' G (by simp) hvz.symm (reachIn_refl (by simp)))
      · rw [h]; rcases hggood with hh | hh | hh
        · exact reachIn_cons_step' G (by simp) hgy.symm (reachIn_cons_step' G (by simp) hh (reachIn_cons_step' G (by simp) hv1'.symm (reachIn_refl (by simp))))
        · exact reachIn_cons_step' G (by simp) hgy.symm (reachIn_cons_step' G (by simp) hh (reachIn_cons_step' G (by simp) hv2'.symm (reachIn_refl (by simp))))
        · exact reachIn_cons_step' G (by simp) hgy.symm (reachIn_cons_step' G (by simp) hh (reachIn_cons_step' G (by simp) hvz.symm (reachIn_refl (by simp))))
    refine n16_346_assemble G z s1 s2 S hS_eq fib i3 i4 i6 hcoverV hD3 hD4 hSmem hcds
      ({v, g, y} : Finset V) ?_ hconn ?_
    · have c1 := Finset.card_insert_le v ({g, y} : Finset V)
      have c2 := Finset.card_insert_le g ({y} : Finset V)
      rw [Finset.card_singleton] at c2; omega
    · intro w hwF hn1 hn2 hnz
      rcases hpair_dom w hwF hn1 hn2 hnz with hw | ⟨x, hx, hwx⟩
      · exact Or.inl (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> simp)
      · exact Or.inr ⟨x, by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp, hwx⟩
  · -- no vertex of `fib i3` is adjacent to all three of `A`
    -- choose the pair `{p, q}` of `v0` and the third element `c`
    have hpair_exists : ∃ (p q c : V), (G.Adj v0 p ∧ G.Adj v0 q) ∧ p ≠ q ∧ p ≠ c ∧ q ≠ c ∧
        ({p, q, c} : Finset V) = ({z, s1, s2} : Finset V) := by
      rcases hmulti v0 hv0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨z, s1, s2, ⟨h1, h2⟩, hzs1, hzs2, hs12, rfl⟩
      · exact ⟨z, s2, s1, ⟨h1, h2⟩, hzs2, hzs1, hs12.symm, by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
      · exact ⟨s1, s2, z, ⟨h1, h2⟩, hs12, hzs1.symm, hzs2.symm, by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    obtain ⟨p, q, c, hppp⟩ := hpair_exists
    obtain ⟨⟨hv0p, hv0q⟩, hpq, hpc, hqc, hAeq⟩ := hppp
    have hAmem : ∀ x ∈ ({z, s1, s2} : Finset V), x ∈ ({p, q, c} : Finset V) := fun x hx => by
      rw [hAeq]; exact hx
    -- classification of `fib i3` vertices relative to `{p, q, c}`
    have hcls : ∀ v ∈ fib i3, (G.Adj v p ∧ G.Adj v q) ∨ (G.Adj v c ∧ (G.Adj v p ∨ G.Adj v q)) := by
      intro v hv
      have hvz : v ≠ z := fun h => hzF i3 (h ▸ hv)
      have hdeg : 4 ≤ (G.neighborFinset v).card := by
        rw [G.card_neighborFinset_eq_degree]; exact hrest v hvz
      have hsub : G.neighborFinset v ⊆ ({z, s1, s2} : Finset V) ∪ (fib i3).erase v := by
        intro w hw
        have hadj := (G.mem_neighborFinset v w).mp hw
        rcases hclosed i3 v hv w hadj with hwF | hwS | hwz
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hadj.ne.symm, hwF⟩)
        · rw [hS_eq] at hwS
          rcases Finset.mem_insert.mp hwS with h | h
          · exact Finset.mem_union_left _ (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · exact Finset.mem_union_left _ (by rw [Finset.mem_singleton.mp h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        · exact Finset.mem_union_left _ (by rw [hwz]; exact Finset.mem_insert_self _ _)
      have hEcard : ((fib i3).erase v).card = 2 := by rw [Finset.card_erase_of_mem hv, hc3]
      have hcount : 2 ≤ (G.neighborFinset v ∩ ({z, s1, s2} : Finset V)).card := by
        have hsub2 : G.neighborFinset v ⊆ (G.neighborFinset v ∩ ({z, s1, s2} : Finset V)) ∪ ((fib i3).erase v) := by
          intro w hw
          rcases Finset.mem_union.mp (hsub hw) with hA | hE
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hA⟩)
          · exact Finset.mem_union_right _ hE
        have hle := (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
        omega
      have hcount' : 2 ≤ (G.neighborFinset v ∩ ({p, q, c} : Finset V)).card := by
        rw [hAeq]; exact hcount
      by_cases hp : G.Adj v p
      · by_cases hq : G.Adj v q
        · exact Or.inl ⟨hp, hq⟩
        · by_cases hc' : G.Adj v c
          · exact Or.inr ⟨hc', Or.inl hp⟩
          · exfalso
            have hsubs : G.neighborFinset v ∩ ({p, q, c} : Finset V) ⊆ {p} := by
              intro w hw; rw [Finset.mem_inter, G.mem_neighborFinset] at hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw.2 with rfl | rfl | rfl
              · simp
              · exact absurd hw.1 hq
              · exact absurd hw.1 hc'
            have hle := Finset.card_le_card hsubs
            rw [Finset.card_singleton] at hle
            omega
      · by_cases hq : G.Adj v q
        · by_cases hc' : G.Adj v c
          · exact Or.inr ⟨hc', Or.inr hq⟩
          · exfalso
            have hsubs : G.neighborFinset v ∩ ({p, q, c} : Finset V) ⊆ {q} := by
              intro w hw; rw [Finset.mem_inter, G.mem_neighborFinset] at hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw.2 with rfl | rfl | rfl
              · exact absurd hw.1 hp
              · simp
              · exact absurd hw.1 hc'
            have hle := Finset.card_le_card hsubs
            rw [Finset.card_singleton] at hle
            omega
        · exfalso
          have hsubs : G.neighborFinset v ∩ ({p, q, c} : Finset V) ⊆ {c} := by
            intro w hw; rw [Finset.mem_inter, G.mem_neighborFinset] at hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw.2 with rfl | rfl | rfl
            · exact absurd hw.1 hp
            · exact absurd hw.1 hq
            · simp
          have hle := Finset.card_le_card hsubs
          rw [Finset.card_singleton] at hle
          omega
    by_cases hdiff : ∃ v ∈ fib i3, ¬ (G.Adj v p ∧ G.Adj v q)
    · -- Case B1: some `fib i3` vertex has a different pair: `{v0, v}` connects `A`
      obtain ⟨v, hv, hnot⟩ := hdiff
      have hvc : G.Adj v c ∧ (G.Adj v p ∨ G.Adj v q) := by
        rcases hcls v hv with h | h
        · exact False.elim (hnot h)
        · exact h
      obtain ⟨hvc1, hvc2⟩ := hvc
      have hconn : IsConnectedSet G (insert z (insert s1 (insert s2 ({v0, v, g, y} : Finset V)))) := by
        apply isConnectedSet_of_root (G := G) (D := (insert z (insert s1 (insert s2 ({v0, v, g, y} : Finset V))))) (r := v0) (by simp)
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        have hAsub : ∀ x ∈ ({z, s1, s2} : Finset V), x ∈ (insert z (insert s1 (insert s2 ({v0, v, g, y} : Finset V)))) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl <;> simp
        have hpA : p ∈ ({z, s1, s2} : Finset V) := by rw [← hAeq]; exact Finset.mem_insert_self _ _
        have hqA : q ∈ ({z, s1, s2} : Finset V) := by rw [← hAeq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        have hcA : c ∈ ({z, s1, s2} : Finset V) := by rw [← hAeq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hpD : p ∈ (insert z (insert s1 (insert s2 ({v0, v, g, y} : Finset V)))) := hAsub p hpA
        have hqD : q ∈ (insert z (insert s1 (insert s2 ({v0, v, g, y} : Finset V)))) := hAsub q hqA
        have hcD : c ∈ (insert z (insert s1 (insert s2 ({v0, v, g, y} : Finset V)))) := hAsub c hcA
        have hsmD : ∀ x ∈ ({z, s1, s2} : Finset V), x ∈ (insert z (insert s1 (insert s2 ({v0, v, g, y} : Finset V)))) := hAsub
        have hv_reach : ReachIn G (insert z (insert s1 (insert s2 ({v0, v, g, y} : Finset V)))) v v0 := by
          rcases hvc2 with hh | hh
          · exact reachIn_cons_step' G (by simp) hh (reachIn_cons_step' G hpD hv0p.symm (reachIn_refl (by simp)))
          · exact reachIn_cons_step' G (by simp) hh (reachIn_cons_step' G hqD hv0q.symm (reachIn_refl (by simp)))
        have hAreach : ∀ x ∈ ({z, s1, s2} : Finset V), ReachIn G (insert z (insert s1 (insert s2 ({v0, v, g, y} : Finset V)))) x v0 := by
          intro x hx
          have hm := hAmem x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with e | e | e
          · rw [e]; exact reachIn_cons_step' G hpD hv0p.symm (reachIn_refl (by simp))
          · rw [e]; exact reachIn_cons_step' G hqD hv0q.symm (reachIn_refl (by simp))
          · rw [e]; exact reachIn_cons_step' G hcD hvc1.symm hv_reach
        have hg_reach : ReachIn G (insert z (insert s1 (insert s2 ({v0, v, g, y} : Finset V)))) g v0 := by
          rcases hggood with hh | hh | hh
          · exact reachIn_cons_step' G (by simp) hh (hAreach s1 (by simp))
          · exact reachIn_cons_step' G (by simp) hh (hAreach s2 (by simp))
          · exact reachIn_cons_step' G (by simp) hh (hAreach z (by simp))
        rcases hu with h | h | h | h | h | h | h
        · rw [h]; exact hAreach z (by simp)
        · rw [h]; exact hAreach s1 (by simp)
        · rw [h]; exact hAreach s2 (by simp)
        · rw [h]; exact reachIn_refl (by simp)
        · rw [h]; exact hv_reach
        · rw [h]; exact hg_reach
        · rw [h]; exact reachIn_cons_step' G (by simp) hgy.symm hg_reach
      refine n16_346_assemble G z s1 s2 S hS_eq fib i3 i4 i6 hcoverV hD3 hD4 hSmem hcds
        ({v0, v, g, y} : Finset V) ?_ hconn ?_
      · have c1 := Finset.card_insert_le v0 ({v, g, y} : Finset V)
        have c2 := Finset.card_insert_le v ({g, y} : Finset V)
        have c3 := Finset.card_insert_le g ({y} : Finset V)
        rw [Finset.card_singleton] at c3; omega
      · intro w hwF hn1 hn2 hnz
        have hsub_pair : ∀ z', z' ∈ ({g, y} : Finset V) → z' ∈ ({v0, v, g, y} : Finset V) := by
          intro z' hz'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
          rcases hz' with e | e <;> simp [e]
        rcases hpair_dom w hwF hn1 hn2 hnz with hw | ⟨x, hx, hwx⟩
        · exact Or.inl (hsub_pair w hw)
        · exact Or.inr ⟨x, hsub_pair x hx, hwx⟩
    · -- Case B2: every `fib i3` vertex has pair `{p, q}`: connect the third element `c`
      have hpair_pq : ∀ v ∈ fib i3, G.Adj v p ∧ G.Adj v q := by
        intro v hv
        rcases hcls v hv with h | ⟨hc', hp'⟩
        · exact h
        · exfalso
          refine hdiff ⟨v, hv, ?_⟩
          rintro ⟨a1, a2⟩
          have hmem : ∀ x ∈ ({z, s1, s2} : Finset V), G.Adj v x := fun x hx => by
            have hx' := hAmem x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with h | h | h
            · rw [h]; exact a1
            · rw [h]; exact a2
            · rw [h]; exact hc'
          exact hall3 ⟨v, hv, hmem z (by simp), hmem s1 (by simp), hmem s2 (by simp)⟩
      have hv0pq : G.Adj v0 p ∧ G.Adj v0 q := hpair_pq v0 hv0
      by_cases hc_pq : G.Adj c p ∨ G.Adj c q
      · -- subcase (i): `c` is adjacent to `p` or `q`; `C = {v0, g, y}`
        have hconn : IsConnectedSet G (insert z (insert s1 (insert s2 ({v0, g, y} : Finset V)))) := by
          apply isConnectedSet_of_root (G := G) (D := (insert z (insert s1 (insert s2 ({v0, g, y} : Finset V))))) (r := v0) (by simp)
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          have hAsub : ∀ x ∈ ({z, s1, s2} : Finset V), x ∈ (insert z (insert s1 (insert s2 ({v0, g, y} : Finset V)))) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl | rfl <;> simp
          have hpA : p ∈ ({z, s1, s2} : Finset V) := by rw [← hAeq]; exact Finset.mem_insert_self _ _
          have hqA : q ∈ ({z, s1, s2} : Finset V) := by rw [← hAeq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          have hcA : c ∈ ({z, s1, s2} : Finset V) := by rw [← hAeq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          have hpD : p ∈ (insert z (insert s1 (insert s2 ({v0, g, y} : Finset V)))) := hAsub p hpA
          have hqD : q ∈ (insert z (insert s1 (insert s2 ({v0, g, y} : Finset V)))) := hAsub q hqA
          have hcD : c ∈ (insert z (insert s1 (insert s2 ({v0, g, y} : Finset V)))) := hAsub c hcA
          have hsmD : ∀ x ∈ ({z, s1, s2} : Finset V), x ∈ (insert z (insert s1 (insert s2 ({v0, g, y} : Finset V)))) := hAsub
          have hAreach : ∀ x ∈ ({z, s1, s2} : Finset V), ReachIn G (insert z (insert s1 (insert s2 ({v0, g, y} : Finset V)))) x v0 := by
            intro x hx
            have hm := hAmem x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with e | e | e
            · rw [e]; exact reachIn_cons_step' G hpD hv0p.symm (reachIn_refl (by simp))
            · rw [e]; exact reachIn_cons_step' G hqD hv0q.symm (reachIn_refl (by simp))
            · rw [e]
              rcases hc_pq with hh | hh
              · exact reachIn_cons_step' G hcD hh (reachIn_cons_step' G hpD hv0p.symm (reachIn_refl (by simp)))
              · exact reachIn_cons_step' G hcD hh (reachIn_cons_step' G hqD hv0q.symm (reachIn_refl (by simp)))
          have hg_reach : ReachIn G (insert z (insert s1 (insert s2 ({v0, g, y} : Finset V)))) g v0 := by
            rcases hggood with hh | hh | hh
            · exact reachIn_cons_step' G (by simp) hh (hAreach s1 (by simp))
            · exact reachIn_cons_step' G (by simp) hh (hAreach s2 (by simp))
            · exact reachIn_cons_step' G (by simp) hh (hAreach z (by simp))
          rcases hu with h | h | h | h | h | h
          · rw [h]; exact hAreach z (by simp)
          · rw [h]; exact hAreach s1 (by simp)
          · rw [h]; exact hAreach s2 (by simp)
          · rw [h]; exact reachIn_refl (by simp)
          · rw [h]; exact hg_reach
          · rw [h]; exact reachIn_cons_step' G (by simp) hgy.symm hg_reach
        refine n16_346_assemble G z s1 s2 S hS_eq fib i3 i4 i6 hcoverV hD3 hD4 hSmem hcds
          ({v0, g, y} : Finset V) ?_ hconn ?_
        · have c1 := Finset.card_insert_le v0 ({g, y} : Finset V)
          have c2 := Finset.card_insert_le g ({y} : Finset V)
          rw [Finset.card_singleton] at c2; omega
        · intro w hwF hn1 hn2 hnz
          have hsub_pair : ∀ z', z' ∈ ({g, y} : Finset V) → z' ∈ ({v0, g, y} : Finset V) := by
            intro z' hz'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
            rcases hz' with e | e <;> simp [e]
          rcases hpair_dom w hwF hn1 hn2 hnz with hw | ⟨x, hx, hwx⟩
          · exact Or.inl (hsub_pair w hw)
          · exact Or.inr ⟨x, hsub_pair x hx, hwx⟩
      · push_neg at hc_pq
        obtain ⟨hcp, hcq⟩ := hc_pq
        by_cases hF3c : ∃ v ∈ fib i3, G.Adj v c
        · -- subcase (ii): a `fib i3` vertex is adjacent to `c`; `C = {v, g, y}`
          obtain ⟨v, hv, hvc⟩ := hF3c
          have hvp : G.Adj v p := (hpair_pq v hv).1
          have hvq : G.Adj v q := (hpair_pq v hv).2
          have hconn : IsConnectedSet G (insert z (insert s1 (insert s2 ({v, g, y} : Finset V)))) := by
            apply isConnectedSet_of_root (G := G) (D := (insert z (insert s1 (insert s2 ({v, g, y} : Finset V))))) (r := v) (by simp)
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            have hAsub : ∀ x ∈ ({z, s1, s2} : Finset V), x ∈ (insert z (insert s1 (insert s2 ({v, g, y} : Finset V)))) := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
              rcases hx with rfl | rfl | rfl <;> simp
            have hpA : p ∈ ({z, s1, s2} : Finset V) := by rw [← hAeq]; exact Finset.mem_insert_self _ _
            have hqA : q ∈ ({z, s1, s2} : Finset V) := by rw [← hAeq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            have hcA : c ∈ ({z, s1, s2} : Finset V) := by rw [← hAeq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            have hpD : p ∈ (insert z (insert s1 (insert s2 ({v, g, y} : Finset V)))) := hAsub p hpA
            have hqD : q ∈ (insert z (insert s1 (insert s2 ({v, g, y} : Finset V)))) := hAsub q hqA
            have hcD : c ∈ (insert z (insert s1 (insert s2 ({v, g, y} : Finset V)))) := hAsub c hcA
            have hsmD : ∀ x ∈ ({z, s1, s2} : Finset V), x ∈ (insert z (insert s1 (insert s2 ({v, g, y} : Finset V)))) := hAsub
            have hAreach : ∀ x ∈ ({z, s1, s2} : Finset V), ReachIn G (insert z (insert s1 (insert s2 ({v, g, y} : Finset V)))) x v := by
              intro x hx
              have hm := hAmem x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with e | e | e
              · rw [e]; exact reachIn_cons_step' G hpD hvp.symm (reachIn_refl (by simp))
              · rw [e]; exact reachIn_cons_step' G hqD hvq.symm (reachIn_refl (by simp))
              · rw [e]; exact reachIn_cons_step' G hcD hvc.symm (reachIn_refl (by simp))
            have hg_reach : ReachIn G (insert z (insert s1 (insert s2 ({v, g, y} : Finset V)))) g v := by
              rcases hggood with hh | hh | hh
              · exact reachIn_cons_step' G (by simp) hh (hAreach s1 (by simp))
              · exact reachIn_cons_step' G (by simp) hh (hAreach s2 (by simp))
              · exact reachIn_cons_step' G (by simp) hh (hAreach z (by simp))
            rcases hu with h | h | h | h | h | h
            · rw [h]; exact hAreach z (by simp)
            · rw [h]; exact hAreach s1 (by simp)
            · rw [h]; exact hAreach s2 (by simp)
            · rw [h]; exact reachIn_refl (by simp)
            · rw [h]; exact hg_reach
            · rw [h]; exact reachIn_cons_step' G (by simp) hgy.symm hg_reach
          refine n16_346_assemble G z s1 s2 S hS_eq fib i3 i4 i6 hcoverV hD3 hD4 hSmem hcds
            ({v, g, y} : Finset V) ?_ hconn ?_
          · have c1 := Finset.card_insert_le v ({g, y} : Finset V)
            have c2 := Finset.card_insert_le g ({y} : Finset V)
            rw [Finset.card_singleton] at c2; omega
          · intro w hwF hn1 hn2 hnz
            have hsub_pair : ∀ z', z' ∈ ({g, y} : Finset V) → z' ∈ ({v, g, y} : Finset V) := by
              intro z' hz'
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
              rcases hz' with e | e <;> simp [e]
            rcases hpair_dom w hwF hn1 hn2 hnz with hw | ⟨x, hx, hwx⟩
            · exact Or.inl (hsub_pair w hw)
            · exact Or.inr ⟨x, hsub_pair x hx, hwx⟩
        · -- no `fib i3` vertex is adjacent to `c`
          have hnotF3 : ∀ v ∈ fib i3, ¬ G.Adj v c := by
            intro v hv hvc; exact hF3c ⟨v, hv, hvc⟩
          by_cases hwn : ∃ w, G.Adj c w ∧ (G.Adj w p ∨ G.Adj w q)
          · -- subcase (iii): a neighbour of `c` meets `{p, q}`; `C = {w, v0, g, y}`
            obtain ⟨w, hcw, hwpq⟩ := hwn
            have hconn3 : IsConnectedSet G (insert z (insert s1 (insert s2 ({w, v0, g, y} : Finset V)))) := by
              apply isConnectedSet_of_root (G := G) (D := (insert z (insert s1 (insert s2 ({w, v0, g, y} : Finset V))))) (r := v0) (by simp)
              intro u hu
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              have hAsub : ∀ x ∈ ({z, s1, s2} : Finset V), x ∈ (insert z (insert s1 (insert s2 ({w, v0, g, y} : Finset V)))) := by
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                rcases hx with rfl | rfl | rfl <;> simp
              have hpA : p ∈ ({z, s1, s2} : Finset V) := by rw [← hAeq]; exact Finset.mem_insert_self _ _
              have hqA : q ∈ ({z, s1, s2} : Finset V) := by rw [← hAeq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
              have hcA : c ∈ ({z, s1, s2} : Finset V) := by rw [← hAeq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              have hpD : p ∈ (insert z (insert s1 (insert s2 ({w, v0, g, y} : Finset V)))) := hAsub p hpA
              have hqD : q ∈ (insert z (insert s1 (insert s2 ({w, v0, g, y} : Finset V)))) := hAsub q hqA
              have hcD : c ∈ (insert z (insert s1 (insert s2 ({w, v0, g, y} : Finset V)))) := hAsub c hcA
              have hsmD : ∀ x ∈ ({z, s1, s2} : Finset V), x ∈ (insert z (insert s1 (insert s2 ({w, v0, g, y} : Finset V)))) := hAsub
              have hAreach : ∀ x ∈ ({z, s1, s2} : Finset V), ReachIn G (insert z (insert s1 (insert s2 ({w, v0, g, y} : Finset V)))) x v0 := by
                intro x hx
                have hm := hAmem x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with e | e | e
                · rw [e]; exact reachIn_cons_step' G hpD hv0p.symm (reachIn_refl (by simp))
                · rw [e]; exact reachIn_cons_step' G hqD hv0q.symm (reachIn_refl (by simp))
                · rw [e]
                  rcases hwpq with hh | hh
                  · exact reachIn_cons_step' G hcD hcw (reachIn_cons_step' G (by simp) hh (reachIn_cons_step' G hpD hv0p.symm (reachIn_refl (by simp))))
                  · exact reachIn_cons_step' G hcD hcw (reachIn_cons_step' G (by simp) hh (reachIn_cons_step' G hqD hv0q.symm (reachIn_refl (by simp))))
              have hw_reach : ReachIn G (insert z (insert s1 (insert s2 ({w, v0, g, y} : Finset V)))) w v0 := by
                rcases hwpq with hh | hh
                · exact reachIn_cons_step' G (by simp) hh (reachIn_cons_step' G hpD hv0p.symm (reachIn_refl (by simp)))
                · exact reachIn_cons_step' G (by simp) hh (reachIn_cons_step' G hqD hv0q.symm (reachIn_refl (by simp)))
              have hg_reach : ReachIn G (insert z (insert s1 (insert s2 ({w, v0, g, y} : Finset V)))) g v0 := by
                rcases hggood with hh | hh | hh
                · exact reachIn_cons_step' G (by simp) hh (hAreach s1 (by simp))
                · exact reachIn_cons_step' G (by simp) hh (hAreach s2 (by simp))
                · exact reachIn_cons_step' G (by simp) hh (hAreach z (by simp))
              rcases hu with h | h | h | h | h | h | h
              · rw [h]; exact hAreach z (by simp)
              · rw [h]; exact hAreach s1 (by simp)
              · rw [h]; exact hAreach s2 (by simp)
              · rw [h]; exact hw_reach
              · rw [h]; exact reachIn_refl (by simp)
              · rw [h]; exact hg_reach
              · rw [h]; exact reachIn_cons_step' G (by simp) hgy.symm hg_reach
            refine n16_346_assemble G z s1 s2 S hS_eq fib i3 i4 i6 hcoverV hD3 hD4 hSmem hcds
              ({w, v0, g, y} : Finset V) ?_ hconn3 ?_
            · have c1 := Finset.card_insert_le w ({v0, g, y} : Finset V)
              have c2 := Finset.card_insert_le v0 ({g, y} : Finset V)
              have c3 := Finset.card_insert_le g ({y} : Finset V)
              rw [Finset.card_singleton] at c3; omega
            · intro w2 hwF hn1 hn2 hnz
              have hsub_pair : ∀ z', z' ∈ ({g, y} : Finset V) → z' ∈ ({w, v0, g, y} : Finset V) := by
                intro z' hz'
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
                rcases hz' with e | e <;> simp [e]
              rcases hpair_dom w2 hwF hn1 hn2 hnz with hw | ⟨x, hx, hwx⟩
              · exact Or.inl (hsub_pair w2 hw)
              · exact Or.inr ⟨x, hsub_pair x hx, hwx⟩
          · -- subcase (iv): no neighbour of `c` meets `{p, q}`
            have hnopq_or : ∀ w, G.Adj c w → ¬ (G.Adj w p ∨ G.Adj w q) := by
              intro w hcw h; exact hwn ⟨w, hcw, h⟩
            have hnopq : ∀ w, G.Adj c w → ¬ G.Adj w p ∧ ¬ G.Adj w q := by
              intro w hcw; exact not_or.mp (hnopq_or w hcw)
            have honly : ∀ w, G.Adj c w → w ∈ fib i4 ∨ w ∈ fib i6 := by
              intro w hcw
              have hwz : w ≠ z := by
                intro hw_eq
                have hz_mem : z ∈ ({p, q, c} : Finset V) := by
                  rw [hAeq]; exact Finset.mem_insert_self _ _
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
                rw [hw_eq] at hcw
                rcases hz_mem with h | h | h
                · rw [h] at hcw; exact hcp hcw
                · rw [h] at hcw; exact hcq hcw
                · rw [h] at hcw; exact G.loopless.irrefl c hcw
              have hwA : w ∉ ({z, s1, s2} : Finset V) := by
                intro hwA'
                have hwA'' : w ∈ ({p, q, c} : Finset V) := hAmem w hwA'
                simp only [Finset.mem_insert, Finset.mem_singleton] at hwA''
                rcases hwA'' with h | h | h
                · rw [h] at hcw; exact hcp hcw
                · rw [h] at hcw; exact hcq hcw
                · rw [h] at hcw; exact G.loopless.irrefl c hcw
              rcases hcoverV w with h | h | h | h | h
              · exact False.elim (hnotF3 w h hcw.symm)
              · exact Or.inl h
              · exact Or.inr h
              · exact False.elim (hwA (by
                  have hS' := h
                  rw [hS_eq] at hS'
                  rcases Finset.mem_insert.mp hS' with hh | hh
                  · rw [hh]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                  · rw [Finset.mem_singleton.mp hh]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
              · exact False.elim (hwz h)
            -- `c` has a neighbour
            have hc_nbr : ∃ w, G.Adj c w := by
              obtain ⟨w0'⟩ := hConn c p
              cases w0' with
              | nil => exact False.elim (hpc rfl)
              | @cons _ w _ hadj rest => exact ⟨w, hadj⟩
            -- minimal walk from `c` to `{p, q}`
            have hQex : ∃ ell : ℕ, ∃ t : V, (t = p ∨ t = q) ∧ ∃ w : G.Walk c t, w.length = ell := by
              obtain ⟨w⟩ := hConn c p
              exact ⟨w.length, p, Or.inl rfl, w, rfl⟩
            let ell := Nat.find hQex
            obtain ⟨t, ht, p0, hp0len⟩ := Nat.find_spec hQex
            have hQmin : ∀ ell' < ell, ¬ ∃ t : V, (t = p ∨ t = q) ∧ ∃ w : G.Walk c t, w.length = ell' :=
              fun ell' hlt => Nat.find_min hQex hlt
            cases p0 with
            | nil =>
                rcases ht with h | h
                · exact hpc h.symm
                · exact hqc h.symm
            | @cons _ w0 _ hadj rest =>
                rw [SimpleGraph.Walk.length_cons] at hp0len
                cases rest with
                | nil =>
                    have hadj' : G.Adj c t := hadj
                    rcases ht with h | h
                    · exact hcp (h ▸ hadj')
                    · exact hcq (h ▸ hadj')
                | @cons _ w2 _ hadj2 rest2 =>
                    rw [SimpleGraph.Walk.length_cons] at hp0len
                    let p0' : G.Walk c t := SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons hadj2 rest2)
                    have hlen' : p0'.length = ell := by
                      dsimp only [p0']
                      rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons]
                      omega
                    have hell2 : 2 ≤ ell := by
                      rw [← hlen']; dsimp only [p0']
                      rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons]; omega
                    have hct1 : G.Adj c (p0'.getVert 1) := by
                      have h := SimpleGraph.Walk.adj_getVert_succ p0' (i := 0) (by omega)
                      rwa [SimpleGraph.Walk.getVert_zero] at h
                    have hintA : ∀ i : ℕ, 1 ≤ i → i < ell → p0'.getVert i ∉ ({p, q, c} : Finset V) := by
                      intro i h1 h2 hmem
                      rcases Finset.mem_insert.mp hmem with h | hmem2
                      · obtain ⟨⟨p1, hp1⟩, _⟩ := walk_split_at G p0' i (by omega)
                        exact hQmin i h2 ⟨p0'.getVert i, Or.inl h, p1, hp1⟩
                      · rcases Finset.mem_insert.mp hmem2 with h | hmem3
                        · obtain ⟨⟨p1, hp1⟩, _⟩ := walk_split_at G p0' i (by omega)
                          exact hQmin i h2 ⟨p0'.getVert i, Or.inr h, p1, hp1⟩
                        · have hc_eq : p0'.getVert i = c := Finset.mem_singleton.mp hmem3
                          obtain ⟨_, ⟨p2, hp2⟩⟩ := walk_split_at G p0' i (by omega)
                          have hp2' : (hc_eq ▸ p2).length = ell - i := by
                            have hcast := walk_len_cast G hc_eq p2
                            rw [hlen'] at hp2
                            omega
                          exact hQmin (ell - i) (by omega) ⟨t, ht, hc_eq ▸ p2, hp2'⟩
                    have hfinF : ∀ (F : Finset V), (∀ v ∈ F, ∀ w, G.Adj v w → w ∈ F ∨ w ∈ S ∨ w = z) →
                        p0'.getVert 1 ∈ F → ∀ i : ℕ, 1 ≤ i → i < ell → p0'.getVert i ∈ F := by
                      intro F hcl h1 i hi1 hile
                      induction i with
                      | zero => omega
                      | succ i ih =>
                          rcases Nat.eq_zero_or_pos i with hi0 | hipos
                          · subst hi0; simpa using h1
                          · have hprev : p0'.getVert i ∈ F := ih (by omega) (by omega)
                            have hadj' := SimpleGraph.Walk.adj_getVert_succ p0' (i := i) (by omega)
                            rcases hcl _ hprev _ hadj' with hF | hS | hz
                            · exact hF
                            · exfalso
                              have hmemA : p0'.getVert (i + 1) ∈ ({p, q, c} : Finset V) := by
                                rw [hAeq]
                                have hS' := hS
                                rw [hS_eq] at hS'
                                rcases Finset.mem_insert.mp hS' with hh | hh
                                · rw [hh]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                                · rw [Finset.mem_singleton.mp hh]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                              exact hintA (i + 1) (by omega) hile hmemA
                            · exfalso
                              have hmemA : p0'.getVert (i + 1) ∈ ({p, q, c} : Finset V) := by
                                rw [hAeq, hz]
                                exact Finset.mem_insert_self _ _
                              exact hintA (i + 1) (by omega) hile hmemA
                    have hwm_adj_t : G.Adj (p0'.getVert (ell - 1)) t := by
                      have h := SimpleGraph.Walk.adj_getVert_succ p0' (i := ell - 1) (by omega)
                      have h2 := SimpleGraph.Walk.getVert_length p0'
                      rw [hlen'] at h2
                      have hstep : ell - 1 + 1 = ell := by omega
                      rw [hstep, h2] at h
                      exact h
                    -- good/bad domination by pairs inside `fib i6`
                    have hdom2 : ∀ (u u' : V), u ∈ fib i6 → u' ∈ fib i6 → u ≠ u' →
                        ∀ x ∈ fib i6, ¬ G.Adj x s1 → ¬ G.Adj x s2 → ¬ G.Adj x z →
                        x ∈ ({u, u'} : Finset V) ∨ ∃ y' ∈ ({u, u'} : Finset V), G.Adj x y' := by
                      intro u u' hu hu' huu x hx hn1 hn2 hnz
                      by_cases hxu : x = u
                      · exact Or.inl (by rw [hxu]; exact Finset.mem_insert_self _ _)
                      · by_cases hxu' : x = u'
                        · exact Or.inl (by rw [hxu']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                        · right
                          by_contra hno'; push_neg at hno'
                          have hmiss := delZ_s4_bad_miss_le G z hrest s1 s2 S hS_eq (fib i6) (hzF i6) (hclosed i6) x hx hn1 hn2 hnz
                          rw [hc6] at hmiss
                          have hsub : ({u, u'} : Finset V) ⊆ ((fib i6).erase x).filter (fun y' => ¬ G.Adj x y') := by
                            intro y' hy'
                            rcases Finset.mem_insert.mp hy' with h | h
                            · rw [h]
                              exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨Ne.symm hxu, hu⟩,
                                fun hadj => hno' u (Finset.mem_insert_self _ _) hadj⟩
                            · rw [Finset.mem_singleton.mp h]
                              exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨Ne.symm hxu', hu'⟩,
                                fun hadj => hno' u' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hadj⟩
                          have hle := Finset.card_le_card hsub
                          have hc2 : ({u, u'} : Finset V).card = 2 := Finset.card_pair huu
                          rw [hc2] at hle
                          omega
                    by_cases hw0_4 : p0'.getVert 1 ∈ fib i4
                    · -- F(w0) = fib i4
                      have hn0 : ¬ G.Adj (p0'.getVert 1) p ∧ ¬ G.Adj (p0'.getVert 1) q := hnopq _ hct1
                      have hwmF4 : p0'.getVert (ell - 1) ∈ fib i4 :=
                        hfinF (fib i4) (hclosed i4) hw0_4 (ell - 1) (by omega) (by omega)
                      have hwm_ne_w0 : p0'.getVert (ell - 1) ≠ p0'.getVert 1 := by
                        intro h
                        have h' : G.Adj (p0'.getVert 1) t := h ▸ hwm_adj_t
                        rcases ht with hh | hh
                        · exact hn0.1 (hh ▸ h')
                        · exact hn0.2 (hh ▸ h')
                      have hAle1 : (G.neighborFinset (p0'.getVert 1) ∩ insert z S).card ≤ 1 := by
                        have hsub : G.neighborFinset (p0'.getVert 1) ∩ insert z S ⊆ {c} := by
                          intro w hw; rw [Finset.mem_inter] at hw
                          obtain ⟨hwN, hwA⟩ := hw
                          have hadj := (G.mem_neighborFinset _ w).mp hwN
                          have hwA2 : w ∈ insert z ({s1, s2} : Finset V) := by rw [hS_eq] at hwA; exact hwA
                          have hwA' : w ∈ ({p, q, c} : Finset V) := by rw [hAeq]; exact hwA2
                          simp only [Finset.mem_insert, Finset.mem_singleton] at hwA' ⊢
                          rcases hwA' with h | h | h
                          · exact absurd (h ▸ hadj) hn0.1
                          · exact absurd (h ▸ hadj) hn0.2
                          · exact h
                        have hle := Finset.card_le_card hsub
                        rw [Finset.card_singleton] at hle
                        exact hle
                      have hI3 : 3 ≤ (G.neighborFinset (p0'.getVert 1) ∩ fib i4).card := by
                        have h := n16_346_internal_ge G (fib i4) S z (hclosed i4) hrest (p0'.getVert 1) hw0_4
                          (fun hh => hzF i4 (hh ▸ hw0_4)) 1 hAle1
                        omega
                      have hIsub : G.neighborFinset (p0'.getVert 1) ∩ fib i4 ⊆ (fib i4).erase (p0'.getVert 1) := by
                        intro w hw; rw [Finset.mem_inter] at hw
                        obtain ⟨hwN, hwF⟩ := hw
                        have hadj := (G.mem_neighborFinset _ w).mp hwN
                        exact Finset.mem_erase.mpr ⟨hadj.ne.symm, hwF⟩
                      have hIeq : G.neighborFinset (p0'.getVert 1) ∩ fib i4 = (fib i4).erase (p0'.getVert 1) := by
                        apply Finset.eq_of_subset_of_card_le hIsub
                        rw [Finset.card_erase_of_mem hw0_4, hc4]
                        have hle := Finset.card_le_card hIsub
                        rw [Finset.card_erase_of_mem hw0_4, hc4] at hle
                        omega
                      have hwm_erase : p0'.getVert (ell - 1) ∈ (fib i4).erase (p0'.getVert 1) :=
                        Finset.mem_erase.mpr ⟨hwm_ne_w0, hwmF4⟩
                      have hwm_adj_w0 : G.Adj (p0'.getVert 1) (p0'.getVert (ell - 1)) := by
                        have hmem : p0'.getVert (ell - 1) ∈ G.neighborFinset (p0'.getVert 1) ∩ fib i4 := by
                          rw [hIeq]; exact hwm_erase
                        exact (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hmem).1
                      -- connectivity of `{p, q, c, v0, w0, wm, g, y}`
                      have hv0t : G.Adj v0 t := by
                        rcases ht with h | h
                        · rw [h]; exact hv0pq.1
                        · rw [h]; exact hv0pq.2
                      have htt : G.Adj t (p0'.getVert (ell - 1)) := hwm_adj_t.symm
                      have hconn4 : IsConnectedSet G (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1), g, y} : Finset V)))) := by
                        apply isConnectedSet_of_root (G := G) (D := (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1), g, y} : Finset V))))) (r := (p0'.getVert (ell - 1))) (by simp)
                        intro u hu
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                        have hAsub : ∀ x ∈ ({z, s1, s2} : Finset V), x ∈ (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1), g, y} : Finset V)))) := by
                          intro x hx
                          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                          rcases hx with rfl | rfl | rfl <;> simp
                        have hpA : p ∈ ({z, s1, s2} : Finset V) := by rw [← hAeq]; exact Finset.mem_insert_self _ _
                        have hqA : q ∈ ({z, s1, s2} : Finset V) := by rw [← hAeq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                        have hcA : c ∈ ({z, s1, s2} : Finset V) := by rw [← hAeq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                        have hpD : p ∈ (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1), g, y} : Finset V)))) := hAsub p hpA
                        have hqD : q ∈ (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1), g, y} : Finset V)))) := hAsub q hqA
                        have hcD : c ∈ (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1), g, y} : Finset V)))) := hAsub c hcA
                        have hsmD : ∀ x ∈ ({z, s1, s2} : Finset V), x ∈ (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1), g, y} : Finset V)))) := hAsub
                        have htA : t ∈ ({z, s1, s2} : Finset V) := by
                          rcases ht with hh | hh
                          · rw [hh]; exact hpA
                          · rw [hh]; exact hqA
                        have htD : t ∈ (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1), g, y} : Finset V)))) := hAsub t htA
                        have htreach : ReachIn G (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1), g, y} : Finset V)))) t (p0'.getVert (ell - 1)) :=
                          reachIn_cons_step' G htD hwm_adj_t.symm (reachIn_refl (by simp))
                        have hv0_reach : ReachIn G (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1), g, y} : Finset V)))) v0 (p0'.getVert (ell - 1)) :=
                          reachIn_cons_step' G (by simp) hv0t htreach
                        have hAreach : ∀ x ∈ ({z, s1, s2} : Finset V), ReachIn G (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1), g, y} : Finset V)))) x (p0'.getVert (ell - 1)) := by
                          intro x hx
                          have hm := hAmem x hx
                          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                          rcases hm with e | e | e
                          · rw [e]; exact reachIn_cons_step' G hpD hv0p.symm hv0_reach
                          · rw [e]; exact reachIn_cons_step' G hqD hv0q.symm hv0_reach
                          · rw [e]; exact reachIn_cons_step' G hcD hct1 (reachIn_cons_step' G (by simp) hwm_adj_w0 (reachIn_refl (by simp)))
                        have hw0_reach : ReachIn G (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1), g, y} : Finset V)))) (p0'.getVert 1) (p0'.getVert (ell - 1)) :=
                          reachIn_cons_step' G (by simp) hwm_adj_w0 (reachIn_refl (by simp))
                        have hg_reach : ReachIn G (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1), g, y} : Finset V)))) g (p0'.getVert (ell - 1)) := by
                          rcases hggood with hh | hh | hh
                          · exact reachIn_cons_step' G (by simp) hh (hAreach s1 (by simp))
                          · exact reachIn_cons_step' G (by simp) hh (hAreach s2 (by simp))
                          · exact reachIn_cons_step' G (by simp) hh (hAreach z (by simp))
                        rcases hu with h | h | h | h | h | h | h | h
                        · rw [h]; exact hAreach z (by simp)
                        · rw [h]; exact hAreach s1 (by simp)
                        · rw [h]; exact hAreach s2 (by simp)
                        · rw [h]; exact hv0_reach
                        · rw [h]; exact hw0_reach
                        · rw [h]; exact reachIn_refl (by simp)
                        · rw [h]; exact hg_reach
                        · rw [h]; exact reachIn_cons_step' G (by simp) hgy.symm hg_reach
                      refine n16_346_assemble G z s1 s2 S hS_eq fib i3 i4 i6 hcoverV hD3 hD4 hSmem hcds
                        ({v0, p0'.getVert 1, p0'.getVert (ell - 1), g, y} : Finset V) ?_ hconn4 ?_
                      · have c1 := Finset.card_insert_le v0 ({p0'.getVert 1, p0'.getVert (ell - 1), g, y} : Finset V)
                        have c2 := Finset.card_insert_le (p0'.getVert 1) ({p0'.getVert (ell - 1), g, y} : Finset V)
                        have c3 := Finset.card_insert_le (p0'.getVert (ell - 1)) ({g, y} : Finset V)
                        have c4 := Finset.card_insert_le g ({y} : Finset V)
                        rw [Finset.card_singleton] at c4; omega
                      · intro w2 hwF hn1 hn2 hnz
                        have hsub_pair : ∀ z', z' ∈ ({g, y} : Finset V) →
                            z' ∈ ({v0, p0'.getVert 1, p0'.getVert (ell - 1), g, y} : Finset V) := by
                          intro z' hz'
                          simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
                          rcases hz' with e | e <;> simp [e]
                        rcases hpair_dom w2 hwF hn1 hn2 hnz with hw | ⟨x, hx, hwx⟩
                        · exact Or.inl (hsub_pair w2 hw)
                        · exact Or.inr ⟨x, hsub_pair x hx, hwx⟩
                    · -- F(w0) = fib i6
                      have hw0_6 : p0'.getVert 1 ∈ fib i6 := by
                        rcases honly _ hct1 with h | h
                        · exact False.elim (hw0_4 h)
                        · exact h
                      have hn0 : ¬ G.Adj (p0'.getVert 1) p ∧ ¬ G.Adj (p0'.getVert 1) q := hnopq _ hct1
                      have hwmF6 : p0'.getVert (ell - 1) ∈ fib i6 :=
                        hfinF (fib i6) (hclosed i6) hw0_6 (ell - 1) (by omega) (by omega)
                      have hwm_ne_w0 : p0'.getVert (ell - 1) ≠ p0'.getVert 1 := by
                        intro h
                        have h' : G.Adj (p0'.getVert 1) t := h ▸ hwm_adj_t
                        rcases ht with hh | hh
                        · exact hn0.1 (hh ▸ h')
                        · exact hn0.2 (hh ▸ h')
                      have hwm_not_c : ¬ G.Adj c (p0'.getVert (ell - 1)) := by
                        intro hcw
                        have h' := hnopq _ hcw
                        rcases ht with hh | hh
                        · exact h'.1 (hh ▸ hwm_adj_t)
                        · exact h'.2 (hh ▸ hwm_adj_t)
                      have hAle1 : (G.neighborFinset (p0'.getVert 1) ∩ insert z S).card ≤ 1 := by
                        have hsub : G.neighborFinset (p0'.getVert 1) ∩ insert z S ⊆ {c} := by
                          intro w hw; rw [Finset.mem_inter] at hw
                          obtain ⟨hwN, hwA⟩ := hw
                          have hadj := (G.mem_neighborFinset _ w).mp hwN
                          have hwA2 : w ∈ insert z ({s1, s2} : Finset V) := by rw [hS_eq] at hwA; exact hwA
                          have hwA' : w ∈ ({p, q, c} : Finset V) := by rw [hAeq]; exact hwA2
                          simp only [Finset.mem_insert, Finset.mem_singleton] at hwA' ⊢
                          rcases hwA' with h | h | h
                          · exact absurd (h ▸ hadj) hn0.1
                          · exact absurd (h ▸ hadj) hn0.2
                          · exact h
                        have hle := Finset.card_le_card hsub
                        rw [Finset.card_singleton] at hle
                        exact hle
                      have hI3 : 3 ≤ (G.neighborFinset (p0'.getVert 1) ∩ fib i6).card := by
                        have h := n16_346_internal_ge G (fib i6) S z (hclosed i6) hrest (p0'.getVert 1) hw0_6
                          (fun hh => hzF i6 (hh ▸ hw0_6)) 1 hAle1
                        omega
                      have hAle2 : (G.neighborFinset (p0'.getVert (ell - 1)) ∩ insert z S).card ≤ 2 := by
                        have hsub : G.neighborFinset (p0'.getVert (ell - 1)) ∩ insert z S ⊆ ({p, q} : Finset V) := by
                          intro w hw; rw [Finset.mem_inter] at hw
                          obtain ⟨hwN, hwA⟩ := hw
                          have hadj := (G.mem_neighborFinset _ w).mp hwN
                          have hwA2 : w ∈ insert z ({s1, s2} : Finset V) := by rw [hS_eq] at hwA; exact hwA
                          have hwA' : w ∈ ({p, q, c} : Finset V) := by rw [hAeq]; exact hwA2
                          simp only [Finset.mem_insert, Finset.mem_singleton] at hwA' ⊢
                          rcases hwA' with h | h | h
                          · exact Or.inl h
                          · exact Or.inr h
                          · exfalso
                            rw [h] at hadj
                            exact hwm_not_c hadj.symm
                        have hle := Finset.card_le_card hsub
                        have h2 : ({p, q} : Finset V).card ≤ 2 := by
                          have c1 := Finset.card_insert_le p ({q} : Finset V)
                          rw [Finset.card_singleton] at c1; omega
                        omega
                      have hI2 : 2 ≤ (G.neighborFinset (p0'.getVert (ell - 1)) ∩ fib i6).card := by
                        have h := n16_346_internal_ge G (fib i6) S z (hclosed i6) hrest (p0'.getVert (ell - 1)) hwmF6
                          (fun hh => hzF i6 (hh ▸ hwmF6)) 2 hAle2
                        omega
                      have hIsub0 : G.neighborFinset (p0'.getVert 1) ∩ fib i6 ⊆ (fib i6).erase (p0'.getVert 1) := by
                        intro w hw; rw [Finset.mem_inter] at hw
                        obtain ⟨hwN, hwF⟩ := hw
                        have hadj := (G.mem_neighborFinset _ w).mp hwN
                        exact Finset.mem_erase.mpr ⟨hadj.ne.symm, hwF⟩
                      have hmiss_eq : ((fib i6).erase (p0'.getVert 1)).filter (fun u => ¬ G.Adj (p0'.getVert 1) u)
                          = ((fib i6).erase (p0'.getVert 1)) \ (G.neighborFinset (p0'.getVert 1) ∩ fib i6) := by
                        apply Finset.ext
                        intro w
                        by_cases hw : w ∈ (fib i6).erase (p0'.getVert 1)
                        · simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter, hw, true_and]
                          rw [G.mem_neighborFinset]
                          constructor
                          · intro hnad
                            exact fun hm => hnad hm.1
                          · intro hnot
                            by_cases hadj : G.Adj (p0'.getVert 1) w
                            · exact False.elim (hnot ⟨hadj, (Finset.mem_erase.mp hw).2⟩)
                            · exact hadj
                        · simp [hw]
                      have hmiss_w0 : (((fib i6).erase (p0'.getVert 1)).filter (fun u => ¬ G.Adj (p0'.getVert 1) u)).card ≤ 2 := by
                        rw [hmiss_eq, Finset.card_sdiff_of_subset hIsub0, Finset.card_erase_of_mem hw0_6, hc6]
                        omega
                      by_cases hw0_wm : G.Adj (p0'.getVert 1) (p0'.getVert (ell - 1))
                      · -- `C = {v0, w0, wm}`
                        have hconn6a : IsConnectedSet G (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1)} : Finset V)))) := by
                          apply isConnectedSet_of_root (G := G) (D := (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1)} : Finset V))))) (r := (p0'.getVert (ell - 1))) (by simp)
                          intro u hu
                          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                          have hAsub : ∀ x ∈ ({z, s1, s2} : Finset V), x ∈ (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1)} : Finset V)))) := by
                            intro x hx
                            simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                            rcases hx with rfl | rfl | rfl <;> simp
                          have hpA : p ∈ ({z, s1, s2} : Finset V) := by rw [← hAeq]; exact Finset.mem_insert_self _ _
                          have hqA : q ∈ ({z, s1, s2} : Finset V) := by rw [← hAeq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                          have hcA : c ∈ ({z, s1, s2} : Finset V) := by rw [← hAeq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                          have hpD : p ∈ (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1)} : Finset V)))) := hAsub p hpA
                          have hqD : q ∈ (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1)} : Finset V)))) := hAsub q hqA
                          have hcD : c ∈ (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1)} : Finset V)))) := hAsub c hcA
                          have hsmD : ∀ x ∈ ({z, s1, s2} : Finset V), x ∈ (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1)} : Finset V)))) := hAsub
                          have htA : t ∈ ({z, s1, s2} : Finset V) := by
                            rcases ht with hh | hh
                            · rw [hh]; exact hpA
                            · rw [hh]; exact hqA
                          have htD : t ∈ (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1)} : Finset V)))) := hAsub t htA
                          have hv0t : G.Adj v0 t := by
                            rcases ht with h | h
                            · rw [h]; exact hv0pq.1
                            · rw [h]; exact hv0pq.2
                          have htreach : ReachIn G (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1)} : Finset V)))) t (p0'.getVert (ell - 1)) :=
                            reachIn_cons_step' G htD hwm_adj_t.symm (reachIn_refl (by simp))
                          have hv0_reach : ReachIn G (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1)} : Finset V)))) v0 (p0'.getVert (ell - 1)) :=
                            reachIn_cons_step' G (by simp) hv0t htreach
                          have hAreach : ∀ x ∈ ({z, s1, s2} : Finset V), ReachIn G (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1)} : Finset V)))) x (p0'.getVert (ell - 1)) := by
                            intro x hx
                            have hm := hAmem x hx
                            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                            rcases hm with e | e | e
                            · rw [e]; exact reachIn_cons_step' G hpD hv0p.symm hv0_reach
                            · rw [e]; exact reachIn_cons_step' G hqD hv0q.symm hv0_reach
                            · rw [e]; exact reachIn_cons_step' G hcD hct1 (reachIn_cons_step' G (by simp) hw0_wm (reachIn_refl (by simp)))
                          have hw0_reach : ReachIn G (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1)} : Finset V)))) (p0'.getVert 1) (p0'.getVert (ell - 1)) :=
                            reachIn_cons_step' G (by simp) hw0_wm (reachIn_refl (by simp))
                          rcases hu with h | h | h | h | h | h
                          · rw [h]; exact hAreach z (by simp)
                          · rw [h]; exact hAreach s1 (by simp)
                          · rw [h]; exact hAreach s2 (by simp)
                          · rw [h]; exact hv0_reach
                          · rw [h]; exact hw0_reach
                          · rw [h]; exact reachIn_refl (by simp)
                        refine n16_346_assemble G z s1 s2 S hS_eq fib i3 i4 i6 hcoverV hD3 hD4 hSmem hcds
                          ({v0, p0'.getVert 1, p0'.getVert (ell - 1)} : Finset V) ?_ hconn6a ?_
                        · have c1 := Finset.card_insert_le v0 ({p0'.getVert 1, p0'.getVert (ell - 1)} : Finset V)
                          have c2 := Finset.card_insert_le (p0'.getVert 1) ({p0'.getVert (ell - 1)} : Finset V)
                          rw [Finset.card_singleton] at c2
                          omega
                        · intro w2 hwF hn1 hn2 hnz
                          have hsub_pair : ∀ z', z' ∈ ({p0'.getVert 1, p0'.getVert (ell - 1)} : Finset V) →
                              z' ∈ ({v0, p0'.getVert 1, p0'.getVert (ell - 1)} : Finset V) := by
                            intro z' hz'
                            simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
                            rcases hz' with e | e <;> simp [e]
                          rcases hdom2 (p0'.getVert 1) (p0'.getVert (ell - 1)) hw0_6 hwmF6 hwm_ne_w0.symm w2 hwF hn1 hn2 hnz with hw | ⟨x, hx, hwx⟩
                          · exact Or.inl (hsub_pair w2 hw)
                          · exact Or.inr ⟨x, hsub_pair x hx, hwx⟩
                      · -- `w0` and `wm` non-adjacent: use a common `fib i6` neighbour `s`
                        have hwm_miss : p0'.getVert (ell - 1) ∈
                            ((fib i6).erase (p0'.getVert 1)).filter (fun u => ¬ G.Adj (p0'.getVert 1) u) :=
                          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwm_ne_w0, hwmF6⟩, hw0_wm⟩
                        have hs_exists : ∃ s ∈ fib i6, G.Adj (p0'.getVert (ell - 1)) s ∧ G.Adj (p0'.getVert 1) s := by
                          by_contra hnone
                          have hno : ∀ s ∈ fib i6, G.Adj (p0'.getVert (ell - 1)) s → ¬ G.Adj (p0'.getVert 1) s :=
                            fun s hs h1 h2 => hnone ⟨s, hs, h1, h2⟩
                          have hsub : G.neighborFinset (p0'.getVert (ell - 1)) ∩ fib i6 ⊆
                              (((fib i6).erase (p0'.getVert 1)).filter (fun u => ¬ G.Adj (p0'.getVert 1) u)).erase (p0'.getVert (ell - 1)) := by
                            intro u hu; rw [Finset.mem_inter] at hu
                            obtain ⟨huN, huF⟩ := hu
                            have hadj := (G.mem_neighborFinset _ u).mp huN
                            have hu_ne_w0 : u ≠ p0'.getVert 1 := by
                              intro hh; rw [hh] at hadj; exact hw0_wm hadj.symm
                            have hmiss_u : u ∈ ((fib i6).erase (p0'.getVert 1)).filter (fun u => ¬ G.Adj (p0'.getVert 1) u) :=
                              Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hu_ne_w0, huF⟩, hno u huF hadj⟩
                            exact Finset.mem_erase.mpr ⟨hadj.ne.symm, hmiss_u⟩
                          have hle := Finset.card_le_card hsub
                          rw [Finset.card_erase_of_mem hwm_miss] at hle
                          omega
                        obtain ⟨s, hsF, hwms, hw0s⟩ := hs_exists
                        have hconn6b : IsConnectedSet G (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1), s} : Finset V)))) := by
                          apply isConnectedSet_of_root (G := G) (D := (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1), s} : Finset V))))) (r := (p0'.getVert (ell - 1))) (by simp)
                          intro u hu
                          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                          have hAsub : ∀ x ∈ ({z, s1, s2} : Finset V), x ∈ (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1), s} : Finset V)))) := by
                            intro x hx
                            simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                            rcases hx with rfl | rfl | rfl <;> simp
                          have hpA : p ∈ ({z, s1, s2} : Finset V) := by rw [← hAeq]; exact Finset.mem_insert_self _ _
                          have hqA : q ∈ ({z, s1, s2} : Finset V) := by rw [← hAeq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                          have hcA : c ∈ ({z, s1, s2} : Finset V) := by rw [← hAeq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                          have hpD : p ∈ (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1), s} : Finset V)))) := hAsub p hpA
                          have hqD : q ∈ (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1), s} : Finset V)))) := hAsub q hqA
                          have hcD : c ∈ (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1), s} : Finset V)))) := hAsub c hcA
                          have hsmD : ∀ x ∈ ({z, s1, s2} : Finset V), x ∈ (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1), s} : Finset V)))) := hAsub
                          have htA : t ∈ ({z, s1, s2} : Finset V) := by
                            rcases ht with hh | hh
                            · rw [hh]; exact hpA
                            · rw [hh]; exact hqA
                          have htD : t ∈ (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1), s} : Finset V)))) := hAsub t htA
                          have hv0t : G.Adj v0 t := by
                            rcases ht with h | h
                            · rw [h]; exact hv0pq.1
                            · rw [h]; exact hv0pq.2
                          have htreach : ReachIn G (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1), s} : Finset V)))) t (p0'.getVert (ell - 1)) :=
                            reachIn_cons_step' G htD hwm_adj_t.symm (reachIn_refl (by simp))
                          have hv0_reach : ReachIn G (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1), s} : Finset V)))) v0 (p0'.getVert (ell - 1)) :=
                            reachIn_cons_step' G (by simp) hv0t htreach
                          have hs_reach : ReachIn G (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1), s} : Finset V)))) s (p0'.getVert (ell - 1)) :=
                            reachIn_cons_step' G (by simp) hwms.symm (reachIn_refl (by simp))
                          have hw0_reach : ReachIn G (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1), s} : Finset V)))) (p0'.getVert 1) (p0'.getVert (ell - 1)) :=
                            reachIn_cons_step' G (by simp) hw0s hs_reach
                          have hAreach : ∀ x ∈ ({z, s1, s2} : Finset V), ReachIn G (insert z (insert s1 (insert s2 ({v0, p0'.getVert 1, p0'.getVert (ell - 1), s} : Finset V)))) x (p0'.getVert (ell - 1)) := by
                            intro x hx
                            have hm := hAmem x hx
                            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                            rcases hm with e | e | e
                            · rw [e]; exact reachIn_cons_step' G hpD hv0p.symm hv0_reach
                            · rw [e]; exact reachIn_cons_step' G hqD hv0q.symm hv0_reach
                            · rw [e]; exact reachIn_cons_step' G hcD hct1 hw0_reach
                          rcases hu with h | h | h | h | h | h | h
                          · rw [h]; exact hAreach z (by simp)
                          · rw [h]; exact hAreach s1 (by simp)
                          · rw [h]; exact hAreach s2 (by simp)
                          · rw [h]; exact hv0_reach
                          · rw [h]; exact hw0_reach
                          · rw [h]; exact reachIn_refl (by simp)
                          · rw [h]; exact hs_reach
                        refine n16_346_assemble G z s1 s2 S hS_eq fib i3 i4 i6 hcoverV hD3 hD4 hSmem hcds
                          ({v0, p0'.getVert 1, p0'.getVert (ell - 1), s} : Finset V) ?_ hconn6b ?_
                        · have c1 := Finset.card_insert_le v0 ({p0'.getVert 1, p0'.getVert (ell - 1), s} : Finset V)
                          have c2 := Finset.card_insert_le (p0'.getVert 1) ({p0'.getVert (ell - 1), s} : Finset V)
                          have c3 := Finset.card_insert_le (p0'.getVert (ell - 1)) ({s} : Finset V)
                          rw [Finset.card_singleton] at c3
                          omega
                        · intro w2 hwF hn1 hn2 hnz
                          have hsub_pair : ∀ z', z' ∈ ({p0'.getVert 1, p0'.getVert (ell - 1)} : Finset V) →
                              z' ∈ ({v0, p0'.getVert 1, p0'.getVert (ell - 1), s} : Finset V) := by
                            intro z' hz'
                            simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
                            rcases hz' with e | e <;> simp [e]
                          rcases hdom2 (p0'.getVert 1) (p0'.getVert (ell - 1)) hw0_6 hwmF6 hwm_ne_w0.symm w2 hwF hn1 hn2 hnz with hw | ⟨x, hx, hwx⟩
                          · exact Or.inl (hsub_pair w2 hw)
                          · exact Or.inr ⟨x, hsub_pair x hx, hwx⟩
end WOWII190
