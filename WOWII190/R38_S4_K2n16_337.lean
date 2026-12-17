import WOWII190.R38_S4_K2n16
import WOWII190.Absorption

set_option maxHeartbeats 800000

/-! `k = 2`, `n = 16`, multiset `(3,3,7)`.

Structure: `D = {z, s₁, s₂} ∪ C` where `C` (≤ 5 vertices) connects `A = {z, s₁, s₂}`
and contains at least 3 vertices of the size-7 fibre `R`. -/

noncomputable section
namespace WOWII190
open SimpleGraph Finset Classical
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma mem_toFinset_iff_list {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    a ∈ l.toFinset ↔ a ∈ l := by
  simp [List.mem_toFinset, List.mem_dedup]

private lemma reachIn_cons_step' (G : SimpleGraph V) {D : Finset V} {u v w : V}
    (hu : u ∈ D) (hadj : G.Adj u v) (hreach : ReachIn G D v w) : ReachIn G D u w := by
  obtain ⟨p, hp⟩ := hreach
  refine ⟨SimpleGraph.Walk.cons hadj p, ?_⟩
  intro x hx
  rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact hu
  · exact hp x hx

private lemma isConnectedSet_of_root (G : SimpleGraph V) {D : Finset V} {r : V} (hr : r ∈ D)
    (h : ∀ u ∈ D, ReachIn G D u r) : IsConnectedSet G D := by
  refine ⟨⟨r, hr⟩, ?_⟩
  intro u hu v hv
  exact reachIn_trans (h u hu) (reachIn_symm (h v hv))

/-- Extend a connected set `D ⊇ {z, s₁, s₂}` by one vertex of `R`, as long as `D ∩ R` is small. -/
private lemma n16_337_extend (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z s1 s2 : V) (R D : Finset V)
    (hs1R : s1 ∉ R) (hRcard : R.card = 7)
    (hclosed : ∀ v ∈ R, ∀ w : V, G.Adj v w → w ∈ R ∨ w = s1 ∨ w = s2 ∨ w = z)
    (hzD : z ∈ D) (hs1D : s1 ∈ D) (hs2D : s2 ∈ D)
    (hlt : (D ∩ R).card < 3) :
    ∃ x, x ∈ R ∧ x ∉ D ∧ ∃ d ∈ D, G.Adj x d := by
  classical
  by_contra hno
  push_neg at hno
  have hcard : (R \ D).card + (D ∩ R).card = R.card := by
    have h1' : (R \ D) ∪ (D ∩ R) = R := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have h2' : Disjoint (R \ D) (D ∩ R) := by
      rw [Finset.disjoint_left]; intro x hx hy
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).1
    have h3' := Finset.card_union_of_disjoint h2'
    rw [h1'] at h3'; omega
  have hne : (R \ D).Nonempty := by
    apply Finset.card_pos.mp
    omega
  obtain ⟨x, hx⟩ := hne
  have hcl : ∀ a ∈ R \ D, ∀ b, G.Adj a b → b ∈ R \ D := by
    intro a ha b hab
    have haR : a ∈ R := (Finset.mem_sdiff.mp ha).1
    have haD : a ∉ D := (Finset.mem_sdiff.mp ha).2
    rcases hclosed a haR b hab with h | h | h | h
    · by_cases hbD : b ∈ D
      · exfalso; exact hno a haR haD b hbD hab
      · exact Finset.mem_sdiff.mpr ⟨h, hbD⟩
    · exfalso; exact hno a haR haD s1 hs1D (h ▸ hab)
    · exfalso; exact hno a haR haD s2 hs2D (h ▸ hab)
    · exfalso; exact hno a haR haD z hzD (h ▸ hab)
  obtain ⟨a, ha, b, hb, hab⟩ := delZ_s4_exists_edge_leaving G hConn (R \ D) hx (by
    intro h; exact hs1R (Finset.mem_sdiff.mp h).1)
  exact hb (hcl a ha b hab)

/-- Fill up to `3` vertices of `R`. -/
private lemma n16_337_fill (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z s1 s2 : V) (R : Finset V)
    (hs1R : s1 ∉ R) (hRcard : R.card = 7)
    (hclosed : ∀ v ∈ R, ∀ w : V, G.Adj v w → w ∈ R ∨ w = s1 ∨ w = s2 ∨ w = z) :
    ∀ (k : ℕ) (D : Finset V), IsConnectedSet G D → z ∈ D → s1 ∈ D → s2 ∈ D →
      (D ∩ R).card + k = 3 → D.card ≤ 8 - k →
      ∃ D', IsConnectedSet G D' ∧ z ∈ D' ∧ s1 ∈ D' ∧ s2 ∈ D' ∧ 3 ≤ (D' ∩ R).card ∧ D'.card ≤ 8 := by
  intro k
  induction k with
  | zero =>
    intro D hDc hzD hs1D hs2D hcard hle
    exact ⟨D, hDc, hzD, hs1D, hs2D, by omega, by omega⟩
  | succ k ih =>
    intro D hDc hzD hs1D hs2D hcard hle
    have hk8 : k + 1 ≤ 8 := by omega
    have hlt : (D ∩ R).card < 3 := by omega
    obtain ⟨x, hxR, hxD, d, hdD, hxd⟩ :=
      n16_337_extend G hConn z s1 s2 R D hs1R hRcard hclosed hzD hs1D hs2D hlt
    have hins : IsConnectedSet G (insert x D) := isConnectedSet_insert_of_adj G hDc hdD hxd
    have hinter : (insert x D ∩ R).card = (D ∩ R).card + 1 := by
      have heq : insert x D ∩ R = insert x (D ∩ R) := by
        ext v
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨(rfl | hv), hvR⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hv, hvR⟩
        · rintro (rfl | ⟨hv, hvR⟩)
          · exact ⟨Or.inl rfl, hxR⟩
          · exact ⟨Or.inr hv, hvR⟩
      rw [heq, Finset.card_insert_of_notMem]
      intro hm; exact hxD (Finset.mem_inter.mp hm).1
    have hcard' : (insert x D ∩ R).card + k = 3 := by rw [hinter]; omega
    have hcardD' : (insert x D).card = D.card + 1 := Finset.card_insert_of_notMem hxD
    have hle' : (insert x D).card ≤ 8 - k := by rw [hcardD']; omega
    exact ih (insert x D) hins (Finset.mem_insert_of_mem hzD) (Finset.mem_insert_of_mem hs1D)
      (Finset.mem_insert_of_mem hs2D) hcard' hle'

/-- Assemble the contradiction from a connected set `D' ⊇ {z, s₁, s₂}` of size `≤ 8`
with `≥ 3` vertices in `R`. -/
private lemma n16_337_assemble (G : SimpleGraph V) [DecidableRel G.Adj]
    (z s1 s2 : V) (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (fib : Fin 3 → Finset V)
    (ia ib ic : Fin 3) (h1 : ia ≠ ib) (h2 : ia ≠ ic) (h3 : ib ≠ ic)
    (hP3 : (fib ia).card = 3) (hQ3 : (fib ib).card = 3) (hR7 : (fib ic).card = 7)
    (hdisj : ∀ i j : Fin 3, i ≠ j → Disjoint (fib i) (fib j))
    (hzF : ∀ i, z ∉ fib i) (hs1F : ∀ i, s1 ∉ fib i) (hs2F : ∀ i, s2 ∉ fib i)
    (hcoverV : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ fib ia ∨ v ∈ fib ib ∨ v ∈ fib ic)
    (hSmem : ∀ v : V, v ∈ S → v = s1 ∨ v = s2)
    (hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w : V, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z)
    (domP : ∀ v ∈ fib ia, G.Adj v s1 ∨ G.Adj v s2)
    (domQ : ∀ v ∈ fib ib, G.Adj v s1 ∨ G.Adj v s2)
    (hmissR : ∀ v ∈ fib ic, ¬ G.Adj v z → ¬ G.Adj v s1 → ¬ G.Adj v s2 →
        (((fib ic).erase v).filter (fun w => ¬ G.Adj v w)).card ≤ 2)
    (D' : Finset V) (hD'conn : IsConnectedSet G D')
    (hzD : z ∈ D') (hs1D : s1 ∈ D') (hs2D : s2 ∈ D')
    (hR3 : 3 ≤ (D' ∩ fib ic).card) (hD'8 : D'.card ≤ 8)
    (hcds : ∀ D : Finset V, D.card ≤ 8 → IsConnectedSet G D → IsDomSet G D → False) :
    False := by
  classical
  have hdom : IsDomSet G D' := by
    intro v
    by_cases hvD : v ∈ D'
    · exact ⟨v, hvD, Finset.mem_insert_self v (G.neighborFinset v)⟩
    · have hvz : v ≠ z := fun h => hvD (h ▸ hzD)
      have hv1 : v ≠ s1 := fun h => hvD (h ▸ hs1D)
      have hv2 : v ≠ s2 := fun h => hvD (h ▸ hs2D)
      have hvS : v ∉ S := fun h => by
        rcases hSmem v h with h' | h'
        · exact hv1 h'
        · exact hv2 h'
      rcases hcoverV v with rfl | hvS' | hP | hQ | hR
      · exact absurd rfl hvz
      · exact absurd hvS' hvS
      · rcases domP v hP with h | h
        · exact ⟨s1, hs1D, Finset.mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h)⟩
        · exact ⟨s2, hs2D, Finset.mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h)⟩
      · rcases domQ v hQ with h | h
        · exact ⟨s1, hs1D, Finset.mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h)⟩
        · exact ⟨s2, hs2D, Finset.mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h)⟩
      · by_cases hadjA : G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2
        · rcases hadjA with h | h | h
          · exact ⟨z, hzD, Finset.mem_insert_of_mem ((G.mem_neighborFinset v z).mpr h)⟩
          · exact ⟨s1, hs1D, Finset.mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h)⟩
          · exact ⟨s2, hs2D, Finset.mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h)⟩
        · push_neg at hadjA
          obtain ⟨hnz, hn1, hn2⟩ := hadjA
          let X := D' ∩ fib ic
          have hX3 : 3 ≤ X.card := hR3
          have hex : ∃ x ∈ X, G.Adj v x := by
            by_contra hcon
            push_neg at hcon
            have hsub : X ⊆ ((fib ic).erase v).filter (fun w => ¬ G.Adj v w) := by
              intro x hx
              obtain ⟨hxD, hxR⟩ := Finset.mem_inter.mp hx
              have hxv : x ≠ v := fun h => hvD (h ▸ hxD)
              exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxv, hxR⟩, hcon x hx⟩
            have hle := Finset.card_le_card hsub
            have hm := hmissR v hR hnz hn1 hn2
            omega
          obtain ⟨x, hxX, hvx⟩ := hex
          exact ⟨x, (Finset.mem_inter.mp hxX).1, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x).mpr hvx)⟩
  exact hcds D' hD'8 hD'conn hdom

/-- Counting lemma: `R` with `|R| = 7`, `U, Gs ⊆ R` nonempty, `|U| ≤ 3`,
`U`-vertices have `≥ 3` `R`-neighbours, `Gs`-vertices `≥ 2`, all other `R`-vertices `≥ 4`,
and there is an `R`-walk from `U` to `Gs`; then there is one of length `≤ 3`. -/
private lemma n16_337_walk_le3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (R U Gs : Finset V)
    (hR7 : R.card = 7)
    (hUsub : U ⊆ R) (hGsub : Gs ⊆ R)
    (hUne : U.Nonempty) (hGne : Gs.Nonempty)
    (hUcard : U.card ≤ 3)
    (hUdeg : ∀ u ∈ U, 3 ≤ (R.filter (fun x => G.Adj u x)).card)
    (hBdeg : ∀ x ∈ R, x ∉ U → x ∉ Gs → 4 ≤ (R.filter (fun y => G.Adj x y)).card)
    (hGsdeg : ∀ g ∈ Gs, 2 ≤ (R.filter (fun y => G.Adj g y)).card)
    (hex : ∃ u ∈ U, ∃ g ∈ Gs, ∃ w : G.Walk u g, (∀ z ∈ w.support, z ∈ R)) :
    ∃ u ∈ U, ∃ g ∈ Gs, ∃ w : G.Walk u g, (∀ z ∈ w.support, z ∈ R) ∧ w.length ≤ 3 := by
  classical
  by_contra hno
  let X : ℕ → Finset V := fun k =>
    R.filter (fun x => ∃ u ∈ U, ∃ w : G.Walk u x, (∀ z ∈ w.support, z ∈ R) ∧ w.length ≤ k)
  have hXsub : ∀ k, X k ⊆ R := fun k => Finset.filter_subset _ _
  have hX0 : U ⊆ X 0 := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨hUsub hx, x, hx, SimpleGraph.Walk.nil, ?_, ?_⟩
    · intro z hz
      rw [SimpleGraph.Walk.support_nil] at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rw [hz]; exact hUsub hx
    · simp
  have hXmono : ∀ k, X k ⊆ X (k + 1) := by
    intro k x hx
    obtain ⟨hxR, u, hu, w, hwR, hwlen⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxR, u, hu, w, hwR, le_trans hwlen (Nat.le_succ k)⟩
  have hXcl : ∀ k x, x ∈ X k → ∀ y, G.Adj x y → y ∈ R → y ∈ X (k + 1) := by
    intro k x hx y hxy hyR
    obtain ⟨hxR, u, hu, w, hwR, hwlen⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hyR, u, hu, w.append (SimpleGraph.Walk.cons hxy SimpleGraph.Walk.nil), ?_, ?_⟩
    · intro z hz
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
      rcases hz with h | h
      · exact hwR z h
      · have hcons : (SimpleGraph.Walk.cons hxy (SimpleGraph.Walk.nil : G.Walk y y)).support = [x, y] := by
          rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
        rw [hcons] at h
        have hzy : z = y := List.mem_singleton.mp h
        rw [hzy]; exact hyR
    · rw [SimpleGraph.Walk.length_append]
      have hq : (SimpleGraph.Walk.cons hxy (SimpleGraph.Walk.nil)).length = 1 := by
        rw [SimpleGraph.Walk.length_cons]; simp
      omega
  have hnotGs : ∀ g ∈ Gs, g ∉ X 3 := by
    intro g hg hgX
    obtain ⟨hgR, u, hu, w, hwR, hwlen⟩ := Finset.mem_filter.mp hgX
    exact hno ⟨u, hu, g, hg, w, hwR, hwlen⟩
  have hX2A : ∀ x ∈ X 2, x ∉ Gs := by
    intro x hx hxg
    exact hnotGs x hxg (hXmono 2 hx)
  have hX1ge : 4 ≤ (X 1).card := by
    obtain ⟨u, hu⟩ := hUne
    have hu1 : u ∈ X 1 := hXmono 0 (hX0 hu)
    have hN : R.filter (fun x => G.Adj u x) ⊆ X 1 := by
      intro y hy
      obtain ⟨hyR, huy⟩ := Finset.mem_filter.mp hy
      exact hXcl 0 u (hX0 hu) y huy hyR
    have hsub : insert u (R.filter (fun x => G.Adj u x)) ⊆ X 1 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hu1
      · exact hN hx'
    have huN : u ∉ R.filter (fun x => G.Adj u x) := by
      rintro h; exact (Finset.mem_filter.mp h).2.ne rfl
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem huN] at hc
    have := hUdeg u hu
    omega
  have hX2ge : 4 ≤ (X 2).card := by
    obtain ⟨x, hx⟩ := hUne
    have hx1 : x ∈ X 1 := hXmono 0 (hX0 hx)
    have hxR : x ∈ R := (Finset.mem_filter.mp hx1).1
    have hxg : x ∉ Gs := hX2A x (hXmono 1 hx1)
    have hx2 : x ∈ X 2 := hXmono 1 hx1
    have hdeg : 3 ≤ (R.filter (fun y => G.Adj x y)).card := by
      by_cases hxU : x ∈ U
      · exact hUdeg x hxU
      · have hb := hBdeg x hxR hxU hxg
        omega
    have hN : R.filter (fun y => G.Adj x y) ⊆ X 2 := by
      intro y hy
      obtain ⟨hyR, hxy⟩ := Finset.mem_filter.mp hy
      exact hXcl 1 x hx1 y hxy hyR
    have hsub : insert x (R.filter (fun y => G.Adj x y)) ⊆ X 2 := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hx2
      · exact hN hy'
    have hxN : x ∉ R.filter (fun y => G.Adj x y) := by
      rintro h; exact (Finset.mem_filter.mp h).2.ne rfl
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hxN] at hc
    omega
  have hX2le : (X 2).card ≤ 4 := by
    obtain ⟨g, hg⟩ := hGne
    have hgR : g ∈ R := hGsub hg
    have hgnot2 : g ∉ X 2 := fun h => hnotGs g hg (hXmono 2 h)
    have hN : R.filter (fun y => G.Adj g y) ⊆ R \ X 2 := by
      intro y hy
      obtain ⟨hyR, hgy⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_sdiff.mpr ⟨hyR, fun hyX2 => ?_⟩
      exact hnotGs g hg (hXcl 2 y hyX2 g hgy.symm hgR)
    have hsub : insert g (R.filter (fun y => G.Adj g y)) ⊆ R \ X 2 := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact Finset.mem_sdiff.mpr ⟨hgR, hgnot2⟩
      · exact hN hy'
    have hgN : g ∉ R.filter (fun y => G.Adj g y) := by
      rintro h; exact (Finset.mem_filter.mp h).2.ne rfl
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hgN] at hc
    have hcardY : (R \ X 2).card = R.card - (X 2).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hXsub 2)]
    rw [hcardY, hR7] at hc
    have hgdeg := hGsdeg g hg
    omega
  have hX2card : (X 2).card = 4 := le_antisymm hX2le hX2ge
  have hX1le : (X 1).card ≤ 4 := by
    have h1le := Finset.card_le_card (hXmono 1)
    have h22 : (X (1 + 1)).card = 4 := by
      rw [show (1 : ℕ) + 1 = 2 from rfl]; exact hX2card
    omega
  have hX1card : (X 1).card = 4 := by omega
  have hX1eq : X 1 = X 2 := by
    apply Finset.eq_of_subset_of_card_le (hXmono 1)
    have h22 : (X (1 + 1)).card = 4 := by
      rw [show (1 : ℕ) + 1 = 2 from rfl]; exact hX2card
    omega
  -- `X 1` is closed under `R`-edges
  have hX1closed : ∀ x ∈ X 1, ∀ y, G.Adj x y → y ∈ R → y ∈ X 1 := by
    intro x hx y hxy hyR
    have hxR : x ∈ R := (Finset.mem_filter.mp hx).1
    have hxg : x ∉ Gs := hX2A x (hXmono 1 hx)
    have hdeg : 3 ≤ (R.filter (fun z => G.Adj x z)).card := by
      by_cases hxU : x ∈ U
      · exact hUdeg x hxU
      · have hb := hBdeg x hxR hxU hxg
        omega
    have hN : R.filter (fun z => G.Adj x z) ⊆ X 2 := by
      intro z hz
      obtain ⟨hzR, hxz⟩ := Finset.mem_filter.mp hz
      exact hXcl 1 x hx z hxz hzR
    rw [← hX1eq] at hN
    have hN' : R.filter (fun z => G.Adj x z) ⊆ (X 1).erase x := by
      intro z hz
      obtain ⟨hzR, hxz⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_erase.mpr ⟨hxz.ne.symm, hN hz⟩
    have hcard_erase : ((X 1).erase x).card = 3 := by
      rw [Finset.card_erase_of_mem hx, hX1card]
    have hc := Finset.card_le_card hN'
    rw [hcard_erase] at hc
    have heq : R.filter (fun z => G.Adj x z) = (X 1).erase x :=
      Finset.eq_of_subset_of_card_le hN' (by omega)
    have hy : y ∈ R.filter (fun z => G.Adj x z) := Finset.mem_filter.mpr ⟨hyR, hxy⟩
    rw [heq] at hy
    exact (Finset.mem_erase.mp hy).2
  -- every `R`-walk starting in `X 1` stays inside `X 1`
  have hwalkX1 : ∀ (a b : V) (w : G.Walk a b), a ∈ X 1 → (∀ z ∈ w.support, z ∈ R) →
      ∀ z ∈ w.support, z ∈ X 1 := by
    intro a b w
    induction w with
    | nil =>
      intro ha hsup z hz
      rw [SimpleGraph.Walk.support_nil] at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rw [hz]; exact ha
    | @cons a bb c hadj rest ih =>
      intro ha hsup z hz
      have hbbR : bb ∈ R := by
        apply hsup bb
        rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ rest.start_mem_support
      have hsup' : ∀ z ∈ rest.support, z ∈ R := by
        intro z hz2
        apply hsup z
        rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ hz2
      have hbbX : bb ∈ X 1 := hX1closed a ha bb hadj hbbR
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz2
      · exact ha
      · exact ih hbbX hsup' z hz2
  have hX3sub : ∀ x ∈ X 3, x ∈ X 1 := by
    intro x hx
    obtain ⟨hxR, u, hu, w, hwR, hwlen⟩ := Finset.mem_filter.mp hx
    exact hwalkX1 u x w (hXmono 0 (hX0 hu)) hwR x w.end_mem_support
  have hGsY : Gs ⊆ R \ X 1 := by
    intro g hg
    refine Finset.mem_sdiff.mpr ⟨hGsub hg, fun h => ?_⟩
    exact hnotGs g hg (hXmono 2 (hX1eq ▸ h))
  have hYcard : (R \ X 1).card = 3 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hXsub 1), hR7, hX1card]
  have hYsub : ∀ y ∈ R \ X 1, y ∈ Gs := by
    intro y hy
    obtain ⟨hyR, hyX1⟩ := Finset.mem_sdiff.mp hy
    by_contra hyGs
    have hdeg : 3 ≤ (R.filter (fun z => G.Adj y z)).card := by
      by_cases hyU : y ∈ U
      · exact hUdeg y hyU
      · have hb := hBdeg y hyR hyU hyGs
        omega
    have hN : R.filter (fun z => G.Adj y z) ⊆ (R \ X 1).erase y := by
      intro z hz
      obtain ⟨hzR, hyz⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_erase.mpr ⟨hyz.ne.symm, Finset.mem_sdiff.mpr ⟨hzR, fun hzX1 => ?_⟩⟩
      exact hyX1 (hX1closed z hzX1 y hyz.symm hyR)
    have hc := Finset.card_le_card hN
    rw [Finset.card_erase_of_mem hy, hYcard] at hc
    omega
  have hX1U : X 1 ⊆ U := by
    intro x hx
    have hxR : x ∈ R := (Finset.mem_filter.mp hx).1
    have hxg : x ∉ Gs := by
      intro h; exact (Finset.mem_sdiff.mp (hGsY h)).2 hx
    by_contra hxU
    have hdeg := hBdeg x hxR hxU hxg
    have hNsub : R.filter (fun z => G.Adj x z) ⊆ (X 1).erase x := by
      intro z hz
      obtain ⟨hzR, hxz⟩ := Finset.mem_filter.mp hz
      have hzX2 : z ∈ X 2 := hXcl 1 x hx z hxz hzR
      have hzX1 : z ∈ X 1 := by rwa [← hX1eq] at hzX2
      exact Finset.mem_erase.mpr ⟨hxz.ne.symm, hzX1⟩
    have hc := Finset.card_le_card hNsub
    rw [Finset.card_erase_of_mem hx, hX1card] at hc
    omega
  have hUeq : U = X 1 := by
    apply Finset.Subset.antisymm
    · intro u hu; exact hXmono 0 (hX0 hu)
    · exact hX1U
  have : U.card = 4 := by rw [hUeq, hX1card]
  omega

/-- Attach the support of a walk to a connected set containing its endpoint. -/
private lemma n16_337_attach_walk (G : SimpleGraph V) {C0 : Finset V} (hC0 : IsConnectedSet G C0)
    {u g : V} (w : G.Walk u g) (hg : g ∈ C0) :
    IsConnectedSet G (C0 ∪ w.support.toFinset) := by
  classical
  induction w with
  | nil =>
    convert hC0 using 2
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with h | h
      · exact h
      · rw [mem_toFinset_iff_list] at h
        rw [SimpleGraph.Walk.support_nil] at h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rw [h]; exact hg
    · intro hx
      exact Finset.mem_union_left _ hx
  | @cons a bb c hadj rest ih =>
    have h1 : IsConnectedSet G (C0 ∪ rest.support.toFinset) := ih hg
    have hb : bb ∈ C0 ∪ rest.support.toFinset :=
      Finset.mem_union_right _ (List.mem_toFinset.mpr rest.start_mem_support)
    have h2 := isConnectedSet_insert_of_adj G h1 hb hadj
    have heq : insert a (C0 ∪ rest.support.toFinset) =
        C0 ∪ (SimpleGraph.Walk.cons hadj rest).support.toFinset := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_union, SimpleGraph.Walk.support_cons,
        List.toFinset_cons, List.mem_toFinset, List.mem_cons]
      tauto
    rw [heq] at h2; exact h2

private lemma n16_337_budget (D R A0 : Finset V) (p : V)
    (hsub : D ⊆ A0 ∪ {p} ∪ R) (hA0 : A0.card = 3) (hp : p ∉ A0) (hR4 : (D ∩ R).card ≤ 4) :
    D.card ≤ 8 - (3 - (D ∩ R).card) := by
  classical
  have h1' : D \ R ∪ D ∩ R = D := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have h2' : Disjoint (D \ R) (D ∩ R) := by
    rw [Finset.disjoint_left]; intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2
  have hcard : D.card = (D \ R).card + (D ∩ R).card := by
    have hh := Finset.card_union_of_disjoint h2'
    rw [h1'] at hh
    exact hh
  have hsubR : D \ R ⊆ A0 ∪ {p} := by
    intro x hx
    obtain ⟨hxD, hxR⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_union.mp (hsub hxD) with h | h
    · exact h
    · exact absurd h hxR
  have hc := Finset.card_le_card hsubR
  have hc2 : (A0 ∪ {p}).card ≤ A0.card + 1 := by
    have := Finset.card_union_le A0 ({p} : Finset V)
    simpa using this
  omega

theorem delZ_s4_k2_n16_337_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn16 : Fintype.card V = 16)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (ia ib ic : Fin 3) (h1 : ia ≠ ib) (h2 : ia ≠ ic) (h3 : ib ≠ ic)
    (c1 : (delZ_s4_cutFiber z S f ia).card = 3)
    (c2 : (delZ_s4_cutFiber z S f ib).card = 3)
    (c3 : (delZ_s4_cutFiber z S f ic).card = 7) : False := by
  classical
  obtain ⟨s1, s2, hs12, hS_eq⟩ := Finset.card_eq_two.mp hS2
  have hs1S : s1 ∈ S := by rw [hS_eq]; simp
  have hs2S : s2 ∈ S := by rw [hS_eq]; simp
  have hzs1 : z ≠ s1 := fun h => hzS (h ▸ hs1S)
  have hzs2 : z ≠ s2 := fun h => hzS (h ▸ hs2S)
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hP3 : (fib ia).card = 3 := by simpa [fib] using c1
  have hQ3 : (fib ib).card = 3 := by simpa [fib] using c2
  have hR7 : (fib ic).card = 7 := by simpa [fib] using c3
  have hcds : ∀ (D : Finset V), D.card ≤ 8 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w : V, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z := by
    intro i v hv w hvw
    exact delZ_s4_cutFiber_closed G z S f hno i v hv w hvw
  have hzF : ∀ i, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hs1F : ∀ i, s1 ∉ fib i := fun i =>
    Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hs2F : ∀ i, s2 ∉ fib i := fun i =>
    Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S
  have hdisj : ∀ i j : Fin 3, i ≠ j → Disjoint (fib i) (fib j) := fun i j hij =>
    delZ_s4_cutFiber_disjoint z S f (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hcover3 : ∀ t : Fin 3, t = ia ∨ t = ib ∨ t = ic := by
    intro t
    by_contra hc
    have ht1 : t ≠ ia := fun h => hc (Or.inl h)
    have ht2 : t ≠ ib := fun h => hc (Or.inr (Or.inl h))
    have ht3 : t ≠ ic := fun h => hc (Or.inr (Or.inr h))
    have hcard4 : ({t, ia, ib, ic} : Finset (Fin 3)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp only [Finset.mem_singleton]; exact h3
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h' | h')
        · exact h1 h'
        · exact h2 h'
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h' | h' | h')
        · exact ht1 h'
        · exact ht2 h'
        · exact ht3 h'
    have hle := Finset.card_le_card (Finset.subset_univ ({t, ia, ib, ic} : Finset (Fin 3)))
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  have hcoverV : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ fib ia ∨ v ∈ fib ib ∨ v ∈ fib ic := by
    intro v
    by_cases hvz : v = z
    · exact Or.inl hvz
    by_cases hvS : v ∈ S
    · exact Or.inr (Or.inl hvS)
    have hmem : v ∈ fib (f ⟨v, hvz, hvS⟩) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨hvz, hvS⟩, ?_⟩
      rfl
    rcases hcover3 (f ⟨v, hvz, hvS⟩) with h | h | h
    · rw [h] at hmem; exact Or.inr (Or.inr (Or.inl hmem))
    · rw [h] at hmem; exact Or.inr (Or.inr (Or.inr (Or.inl hmem)))
    · rw [h] at hmem; exact Or.inr (Or.inr (Or.inr (Or.inr hmem)))
  have hSmem : ∀ v : V, v ∈ S → v = s1 ∨ v = s2 := by
    intro v hv; rw [hS_eq] at hv; simpa using hv
  have domP : ∀ v ∈ fib ia, G.Adj v s1 ∨ G.Adj v s2 :=
    fun v hv => delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib ia) hP3 (hzF ia) (hclosed ia) v hv
  have domQ : ∀ v ∈ fib ib, G.Adj v s1 ∨ G.Adj v s2 :=
    fun v hv => delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib ib) hQ3 (hzF ib) (hclosed ib) v hv
  have hmissR : ∀ v ∈ fib ic, ¬ G.Adj v z → ¬ G.Adj v s1 → ¬ G.Adj v s2 →
      (((fib ic).erase v).filter (fun w => ¬ G.Adj v w)).card ≤ 2 := by
    intro v hv hnz hn1 hn2
    have h := delZ_s4_bad_miss_le G z hrest s1 s2 S hS_eq (fib ic) (hzF ic) (hclosed ic) v hv hn1 hn2 hnz
    rw [hR7] at h; omega
  have hclosedR : ∀ v ∈ fib ic, ∀ w : V, G.Adj v w → w ∈ fib ic ∨ w = s1 ∨ w = s2 ∨ w = z := by
    intro v hv w hvw
    rcases hclosed ic v hv w hvw with h | h | h
    · exact Or.inl h
    · rcases hSmem w h with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr h))
  have finish : ∀ D0 : Finset V, IsConnectedSet G D0 → z ∈ D0 → s1 ∈ D0 → s2 ∈ D0 →
      D0.card ≤ 8 - (3 - (D0 ∩ fib ic).card) → False := by
    intro D0 hc hzD hs1D hs2D hle
    by_cases h3' : 3 ≤ (D0 ∩ fib ic).card
    · exact n16_337_assemble G z s1 s2 S hS_eq fib ia ib ic h1 h2 h3 hP3 hQ3 hR7 hdisj hzF hs1F
        hs2F hcoverV hSmem hclosed domP domQ hmissR D0 hc hzD hs1D hs2D h3' (by omega) hcds
    · obtain ⟨D', hD'c, hz', hs1', hs2', hR3', hD'8⟩ :=
        n16_337_fill G hConn z s1 s2 (fib ic) (hs1F ic) hR7 (hclosedR)
          (3 - (D0 ∩ fib ic).card) D0 hc hzD hs1D hs2D (by omega) hle
      exact n16_337_assemble G z s1 s2 S hS_eq fib ia ib ic h1 h2 h3 hP3 hQ3 hR7 hdisj hzF hs1F
        hs2F hcoverV hSmem hclosed domP domQ hmissR D' hD'c hz' hs1' hs2' hR3' hD'8 hcds
  have hA0card : ({z, s1, s2} : Finset V).card = 3 := by
    have h1' : z ∉ ({s1, s2} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact hzs1 h
      · exact hzs2 h
    have h2' : s1 ∉ ({s2} : Finset V) := by
      simp only [Finset.mem_singleton]; exact hs12
    rw [show ({z, s1, s2} : Finset V) = insert z (insert s1 {s2}) from rfl,
      Finset.card_insert_of_notMem h1', Finset.card_insert_of_notMem h2', Finset.card_singleton]
  have nA2 : ∀ (i : Fin 3), (fib i).card = 3 → ∀ v ∈ fib i,
      2 ≤ (G.neighborFinset v ∩ ({z, s1, s2} : Finset V)).card := by
    intro i hi v hv
    have hvz : v ≠ z := fun h => hzF i (h ▸ hv)
    have hvS : v ∉ S := fun h => (Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) h) hv
    have hsub : G.neighborFinset v ⊆ (fib i).erase v ∪ ({z, s1, s2} : Finset V) := by
      intro w hw
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      rcases hclosed i v hv w hadj with h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hadj.ne.symm, h⟩)
      · rw [hS_eq] at h
        rcases Finset.mem_insert.mp h with rfl | h2''
        · exact Finset.mem_union_right _ (by simp)
        · rw [Finset.mem_singleton.mp h2'']
          exact Finset.mem_union_right _ (by simp)
      · exact Finset.mem_union_right _ (by rw [h]; simp)
    have hpart : G.neighborFinset v ⊆ (G.neighborFinset v ∩ (fib i).erase v) ∪
        (G.neighborFinset v ∩ ({z, s1, s2} : Finset V)) := by
      intro w hw
      rcases Finset.mem_union.mp (hsub hw) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, h⟩)
    have hdeg : 4 ≤ (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest v hvz
    have hle1 : (G.neighborFinset v ∩ (fib i).erase v).card ≤ 2 := by
      have hle' : (G.neighborFinset v ∩ (fib i).erase v).card ≤ ((fib i).erase v).card := by
        apply Finset.card_le_card; intro x hx; exact (Finset.mem_inter.mp hx).2
      rw [Finset.card_erase_of_mem hv, hi] at hle'
      omega
    have hle := Finset.card_le_card hpart
    have hle2 := Finset.card_union_le (G.neighborFinset v ∩ (fib i).erase v)
      (G.neighborFinset v ∩ ({z, s1, s2} : Finset V))
    omega
  -- ==== case B3 ====
  by_cases hB3 : ∃ v ∈ fib ia ∪ fib ib, ({z, s1, s2} : Finset V) ⊆ G.neighborFinset v
  · obtain ⟨v, hvPQ, hvA⟩ := hB3
    have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp (hvA (by simp))
    have hvs1 : G.Adj v s1 := (G.mem_neighborFinset v s1).mp (hvA (by simp))
    have hvs2 : G.Adj v s2 := (G.mem_neighborFinset v s2).mp (hvA (by simp))
    have hvR : v ∉ fib ic := by
      rcases Finset.mem_union.mp hvPQ with h | h
      · exact (Finset.disjoint_left.mp (hdisj ia ic h2)) h
      · exact (Finset.disjoint_left.mp (hdisj ib ic h3)) h
    let D0 : Finset V := {z, s1, s2, v}
    have hzD0 : z ∈ D0 := by simp [D0]
    have hs1D0 : s1 ∈ D0 := by simp [D0]
    have hs2D0 : s2 ∈ D0 := by simp [D0]
    have hvD0 : v ∈ D0 := by simp [D0]
    have hD0conn : IsConnectedSet G D0 := by
      apply isConnectedSet_of_root G (r := v) hvD0
      intro u hu
      simp only [D0, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact reachIn_cons_step' G hzD0 hvz.symm (reachIn_refl hvD0)
      · exact reachIn_cons_step' G hs1D0 hvs1.symm (reachIn_refl hvD0)
      · exact reachIn_cons_step' G hs2D0 hvs2.symm (reachIn_refl hvD0)
      · exact reachIn_refl hvD0
    have hD0R : (D0 ∩ fib ic).card = 0 := by
      have hempty : D0 ∩ fib ic = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hxD, hxR⟩ := Finset.mem_inter.mp hx
        simp only [D0, Finset.mem_insert, Finset.mem_singleton] at hxD
        rcases hxD with rfl | rfl | rfl | rfl
        · exact hzF ic hxR
        · exact hs1F ic hxR
        · exact hs2F ic hxR
        · exact hvR hxR
      rw [hempty, Finset.card_empty]
    have hD0card : D0.card ≤ 4 := by
      dsimp only [D0]
      have c1' := Finset.card_insert_le z ({s1, s2, v} : Finset V)
      have c2' := Finset.card_insert_le s1 ({s2, v} : Finset V)
      have c3' := Finset.card_insert_le s2 ({v} : Finset V)
      rw [Finset.card_singleton] at c3'
      omega
    exact finish D0 hD0conn hzD0 hs1D0 hs2D0 (by omega)
  · -- ==== not B3 ====
    have hN2le : ∀ x ∈ fib ia ∪ fib ib,
        (G.neighborFinset x ∩ ({z, s1, s2} : Finset V)).card ≤ 2 := by
      intro x hx
      have hnot : ¬ (({z, s1, s2} : Finset V) ⊆ G.neighborFinset x) := fun h => hB3 ⟨x, hx, h⟩
      rw [Finset.subset_iff] at hnot
      push_neg at hnot
      obtain ⟨a, haA, hav⟩ := hnot
      have hsub : G.neighborFinset x ∩ ({z, s1, s2} : Finset V) ⊆ ({z, s1, s2} : Finset V).erase a := by
        intro y hy
        obtain ⟨hyN, hyA⟩ := Finset.mem_inter.mp hy
        exact Finset.mem_erase.mpr ⟨fun h => hav (h ▸ hyN), hyA⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem haA, hA0card] at hc
      omega
    have hN2ge : ∀ (i : Fin 3), (fib i).card = 3 → ∀ x ∈ fib i,
        2 ≤ (G.neighborFinset x ∩ ({z, s1, s2} : Finset V)).card := nA2
    by_cases hB2 : ∃ v ∈ fib ia ∪ fib ib, ∃ w ∈ fib ia ∪ fib ib,
        G.neighborFinset v ∩ ({z, s1, s2} : Finset V) ≠
          G.neighborFinset w ∩ ({z, s1, s2} : Finset V)
    · -- ==== B2 ====
      obtain ⟨v, hvPQ, w, hwPQ, hne⟩ := hB2
      have hT1ge : 2 ≤ (G.neighborFinset v ∩ ({z, s1, s2} : Finset V)).card := by
        rcases Finset.mem_union.mp hvPQ with h | h
        · exact nA2 ia hP3 v h
        · exact nA2 ib hQ3 v h
      have hT2ge : 2 ≤ (G.neighborFinset w ∩ ({z, s1, s2} : Finset V)).card := by
        rcases Finset.mem_union.mp hwPQ with h | h
        · exact nA2 ia hP3 w h
        · exact nA2 ib hQ3 w h
      have hT1le := hN2le v hvPQ
      have hT2le := hN2le w hwPQ
      obtain ⟨a, ha⟩ : (G.neighborFinset v ∩ ({z, s1, s2} : Finset V) ∩
          (G.neighborFinset w ∩ ({z, s1, s2} : Finset V))).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hdisjT : Disjoint (G.neighborFinset v ∩ ({z, s1, s2} : Finset V))
            (G.neighborFinset w ∩ ({z, s1, s2} : Finset V)) := by
          rw [Finset.disjoint_iff_inter_eq_empty]; exact hempty
        have hu : (G.neighborFinset v ∩ ({z, s1, s2} : Finset V)) ∪
            (G.neighborFinset w ∩ ({z, s1, s2} : Finset V)) ⊆ ({z, s1, s2} : Finset V) := by
          intro x hx
          rcases Finset.mem_union.mp hx with h | h
          · exact (Finset.mem_inter.mp h).2
          · exact (Finset.mem_inter.mp h).2
        have hcard := Finset.card_union_of_disjoint hdisjT
        have hle := Finset.card_le_card hu
        omega
      have hav : G.Adj v a := (G.mem_neighborFinset v a).mp (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).1
      have haw : G.Adj w a := (G.mem_neighborFinset w a).mp (Finset.mem_inter.mp (Finset.mem_inter.mp ha).2).1
      have haA0 : a ∈ ({z, s1, s2} : Finset V) := (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).2
      have hunion : (G.neighborFinset v ∩ ({z, s1, s2} : Finset V)) ∪
          (G.neighborFinset w ∩ ({z, s1, s2} : Finset V)) = ({z, s1, s2} : Finset V) := by
        have hu : (G.neighborFinset v ∩ ({z, s1, s2} : Finset V)) ∪
            (G.neighborFinset w ∩ ({z, s1, s2} : Finset V)) ⊆ ({z, s1, s2} : Finset V) := by
          intro x hx
          rcases Finset.mem_union.mp hx with h | h
          · exact (Finset.mem_inter.mp h).2
          · exact (Finset.mem_inter.mp h).2
        apply Finset.eq_of_subset_of_card_le hu
        have hcardu := Finset.card_union_add_card_inter
          (G.neighborFinset v ∩ ({z, s1, s2} : Finset V))
          (G.neighborFinset w ∩ ({z, s1, s2} : Finset V))
        have hpos : 1 ≤ (G.neighborFinset v ∩ ({z, s1, s2} : Finset V) ∩
            (G.neighborFinset w ∩ ({z, s1, s2} : Finset V))).card :=
          Finset.card_pos.mpr ⟨a, ha⟩
        have hinterle : (G.neighborFinset v ∩ ({z, s1, s2} : Finset V) ∩
            (G.neighborFinset w ∩ ({z, s1, s2} : Finset V))).card ≤ 1 := by
          by_contra hgt
          have hgt' : 2 ≤ (G.neighborFinset v ∩ ({z, s1, s2} : Finset V) ∩
              (G.neighborFinset w ∩ ({z, s1, s2} : Finset V))).card := by omega
          have hsubT : (G.neighborFinset v ∩ ({z, s1, s2} : Finset V) ∩
              (G.neighborFinset w ∩ ({z, s1, s2} : Finset V))) ⊆
              G.neighborFinset v ∩ ({z, s1, s2} : Finset V) := by
            intro x hx; exact (Finset.mem_inter.mp hx).1
          have heq : (G.neighborFinset v ∩ ({z, s1, s2} : Finset V) ∩
              (G.neighborFinset w ∩ ({z, s1, s2} : Finset V))) =
              G.neighborFinset v ∩ ({z, s1, s2} : Finset V) := by
            apply Finset.eq_of_subset_of_card_le hsubT
            omega
          have hTsub : G.neighborFinset v ∩ ({z, s1, s2} : Finset V) ⊆
              G.neighborFinset w ∩ ({z, s1, s2} : Finset V) := by
            intro x hx
            have hxI : x ∈ (G.neighborFinset v ∩ ({z, s1, s2} : Finset V) ∩
                (G.neighborFinset w ∩ ({z, s1, s2} : Finset V))) := by
              rw [heq]; exact hx
            exact (Finset.mem_inter.mp hxI).2
          exact hne (Finset.eq_of_subset_of_card_le hTsub (by omega))
        have hT1eq : (G.neighborFinset v ∩ ({z, s1, s2} : Finset V)).card = 2 :=
          le_antisymm hT1le hT1ge
        have hT2eq : (G.neighborFinset w ∩ ({z, s1, s2} : Finset V)).card = 2 :=
          le_antisymm hT2le hT2ge
        have hinter1 : (G.neighborFinset v ∩ ({z, s1, s2} : Finset V) ∩
            (G.neighborFinset w ∩ ({z, s1, s2} : Finset V))).card = 1 :=
          le_antisymm hinterle hpos
        rw [hT1eq, hT2eq, hinter1] at hcardu
        omega
      let D0 : Finset V := {z, s1, s2, v, w}
      have haD0 : a ∈ D0 := by
        simp only [D0, Finset.mem_insert, Finset.mem_singleton] at haA0 ⊢
        tauto
      have hzD0 : z ∈ D0 := by simp [D0]
      have hs1D0 : s1 ∈ D0 := by simp [D0]
      have hs2D0 : s2 ∈ D0 := by simp [D0]
      have hvD0 : v ∈ D0 := by simp [D0]
      have hwD0 : w ∈ D0 := by simp [D0]
      have hvreach : ∀ u ∈ ({z, s1, s2} : Finset V), ReachIn G D0 u a := by
        intro u hu
        by_cases hua : u = a
        · rw [hua]; exact reachIn_refl haD0
        · have huU : u ∈ (G.neighborFinset v ∩ ({z, s1, s2} : Finset V)) ∪
              (G.neighborFinset w ∩ ({z, s1, s2} : Finset V)) := by rw [hunion]; exact hu
          have huD0 : u ∈ D0 := by
            simp only [D0, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
            tauto
          rcases Finset.mem_union.mp huU with h1' | h2'
          · have huv : G.Adj u v := ((G.mem_neighborFinset v u).mp (Finset.mem_inter.mp h1').1).symm
            exact reachIn_cons_step' G huD0 huv
              (reachIn_cons_step' G hvD0 hav (reachIn_refl haD0))
          · have huw : G.Adj u w := ((G.mem_neighborFinset w u).mp (Finset.mem_inter.mp h2').1).symm
            exact reachIn_cons_step' G huD0 huw
              (reachIn_cons_step' G hwD0 haw (reachIn_refl haD0))
      have hD0conn : IsConnectedSet G D0 := by
        apply isConnectedSet_of_root G (r := a) haD0
        intro u hu
        have hu' : u = z ∨ u = s1 ∨ u = s2 ∨ u = v ∨ u = w := by
          simpa only [D0, Finset.mem_insert, Finset.mem_singleton] using hu
        rcases hu' with h | h | h | h | h
        · rw [h]; exact hvreach z (by simp)
        · rw [h]; exact hvreach s1 (by simp)
        · rw [h]; exact hvreach s2 (by simp)
        · rw [h]; exact reachIn_cons_step' G hvD0 hav (reachIn_refl haD0)
        · rw [h]; exact reachIn_cons_step' G hwD0 haw (reachIn_refl haD0)
      have hD0R : (D0 ∩ fib ic).card = 0 := by
        have hempty : D0 ∩ fib ic = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨hxD, hxR⟩ := Finset.mem_inter.mp hx
          simp only [D0, Finset.mem_insert, Finset.mem_singleton] at hxD
          rcases hxD with rfl | rfl | rfl | rfl | rfl
          · exact hzF ic hxR
          · exact hs1F ic hxR
          · exact hs2F ic hxR
          · rcases Finset.mem_union.mp hvPQ with h | h
            · exact (Finset.disjoint_left.mp (hdisj ia ic h2)) h hxR
            · exact (Finset.disjoint_left.mp (hdisj ib ic h3)) h hxR
          · rcases Finset.mem_union.mp hwPQ with h | h
            · exact (Finset.disjoint_left.mp (hdisj ia ic h2)) h hxR
            · exact (Finset.disjoint_left.mp (hdisj ib ic h3)) h hxR
        rw [hempty, Finset.card_empty]
      have hD0card : D0.card ≤ 5 := by
        dsimp only [D0]
        have c1' := Finset.card_insert_le z ({s1, s2, v, w} : Finset V)
        have c2' := Finset.card_insert_le s1 ({s2, v, w} : Finset V)
        have c3' := Finset.card_insert_le s2 ({v, w} : Finset V)
        have c4' := Finset.card_insert_le v ({w} : Finset V)
        rw [Finset.card_singleton] at c4'
        omega
      exact finish D0 hD0conn hzD0 hs1D0 hs2D0 (by omega)
    · -- ==== SAME: all P∪Q share the same A-neighbourhood T ====
      have hsame : ∀ x ∈ fib ia ∪ fib ib, ∀ y ∈ fib ia ∪ fib ib,
          G.neighborFinset x ∩ ({z, s1, s2} : Finset V) =
            G.neighborFinset y ∩ ({z, s1, s2} : Finset V) := by
        intro x hx y hy
        by_contra hne
        exact hB2 ⟨x, hx, y, hy, hne⟩
      obtain ⟨p, hpP⟩ := Finset.card_pos.mp (by omega : 0 < (fib ia).card)
      have hpPQ : p ∈ fib ia ∪ fib ib := Finset.mem_union_left _ hpP
      let T : Finset V := G.neighborFinset p ∩ ({z, s1, s2} : Finset V)
      have hTveq : ∀ x ∈ fib ia ∪ fib ib, G.neighborFinset x ∩ ({z, s1, s2} : Finset V) = T :=
        fun x hx => hsame x hx p hpPQ
      have hTsub : T ⊆ ({z, s1, s2} : Finset V) := fun x hx => (Finset.mem_inter.mp hx).2
      have hTge : 2 ≤ T.card := nA2 ia hP3 p hpP
      have hTle : T.card ≤ 2 := by
        have := hN2le p hpPQ
        exact this
      have hT2 : T.card = 2 := by omega
      have hAminusc : (({z, s1, s2} : Finset V) \ T).card = 1 := by
        have h1'' : (({z, s1, s2} : Finset V) \ T).card =
            ({z, s1, s2} : Finset V).card - T.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTsub]
        omega
      obtain ⟨a3, ha3⟩ :=
        Finset.card_pos.mp (by omega : 0 < (({z, s1, s2} : Finset V) \ T).card)
      have ha3A : a3 ∈ ({z, s1, s2} : Finset V) := (Finset.mem_sdiff.mp ha3).1
      have ha3T : a3 ∉ T := (Finset.mem_sdiff.mp ha3).2
      have hcoverA0 : ∀ a ∈ ({z, s1, s2} : Finset V), a ∈ T ∨ a = a3 := by
        intro a ha
        by_cases hTa : a ∈ T
        · exact Or.inl hTa
        · right
          have haMem : a ∈ ({z, s1, s2} : Finset V) \ T := Finset.mem_sdiff.mpr ⟨ha, hTa⟩
          exact Finset.card_le_one.mp (by omega : (({z, s1, s2} : Finset V) \ T).card ≤ 1) a haMem a3 ha3
      have ha3z : a3 = z := by
        by_contra hne
        have hzA : z ∈ ({z, s1, s2} : Finset V) := by simp
        have hzT : z ∈ T := by
          rcases hcoverA0 z hzA with h | h
          · exact h
          · exact absurd h.symm hne
        have hNsub : (fib ia) ∪ (fib ib) ⊆ G.neighborFinset z := by
          intro x hx
          have hxPQ : x ∈ fib ia ∪ fib ib := hx
          have hmem : z ∈ G.neighborFinset x ∩ ({z, s1, s2} : Finset V) := by
            rw [hTveq x hxPQ]; exact hzT
          exact (G.mem_neighborFinset z x).mpr ((G.mem_neighborFinset x z).mp (Finset.mem_inter.mp hmem).1).symm
        have hcard1 : ((fib ia) ∪ (fib ib)).card = 6 := by
          have hdisjul : Disjoint (fib ia) (fib ib) := hdisj ia ib h1
          rw [Finset.card_union_of_disjoint hdisjul, hP3, hQ3]
        have hle := Finset.card_le_card hNsub
        rw [G.card_neighborFinset_eq_degree] at hle
        omega
      -- basic facts: s1, s2 ∈ T; z ∉ T
      have hs1T : s1 ∈ T := by
        rcases hcoverA0 s1 (by simp) with h | h
        · exact h
        · exact absurd (h.trans ha3z).symm hzs1
      have hs2T : s2 ∈ T := by
        rcases hcoverA0 s2 (by simp) with h | h
        · exact h
        · exact absurd (h.trans ha3z).symm hzs2
      have hpT : ∀ t' ∈ T, G.Adj p t' := by
        intro t' ht'
        exact (G.mem_neighborFinset p t').mp (Finset.mem_inter.mp ht').1
      have hBconn : IsConnectedSet G ({s1, s2, p} : Finset V) := by
        have h0 : IsConnectedSet G ({s1} : Finset V) := isConnectedSet_singleton G s1
        have h1'' : IsConnectedSet G (insert p {s1}) :=
          isConnectedSet_insert_of_adj G h0 (Finset.mem_singleton_self s1) (hpT s1 hs1T)
        have h2'' : IsConnectedSet G (insert s2 (insert p {s1})) :=
          isConnectedSet_insert_of_adj G h1'' (Finset.mem_insert_self p {s1}) (hpT s2 hs2T).symm
        have heq : insert s2 (insert p ({s1} : Finset V)) = ({s1, s2, p} : Finset V) := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [← heq]; exact h2''
      have hpA : p ∉ ({z, s1, s2} : Finset V) := by
        intro h
        rcases Finset.mem_insert.mp h with h' | h'
        · rw [h'] at hpP; exact hzF ia hpP
        · rcases Finset.mem_insert.mp h' with h'' | h''
          · rw [h''] at hpP; exact hs1F ia hpP
          · rw [Finset.mem_singleton.mp h''] at hpP; exact hs2F ia hpP
      -- split on whether a3 has a neighbour in T
      by_cases hS1 : ∃ t ∈ T, G.Adj a3 t
      · -- ==== S1 ====
        obtain ⟨t, htT, ha3t⟩ := hS1
        have htA : t ∈ ({z, s1, s2} : Finset V) := hTsub htT
        have htD0 : t ∈ ({z, s1, s2, p} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at htA ⊢; tauto
        let D0 : Finset V := {z, s1, s2, p}
        have hzD0 : z ∈ D0 := by simp [D0]
        have hs1D0 : s1 ∈ D0 := by simp [D0]
        have hs2D0 : s2 ∈ D0 := by simp [D0]
        have hpD0 : p ∈ D0 := by simp [D0]
        have htD0' : t ∈ D0 := by
          simp only [D0, Finset.mem_insert, Finset.mem_singleton] at htA ⊢; tauto
        have hD0conn : IsConnectedSet G D0 := by
          apply isConnectedSet_of_root G (r := p) hpD0
          intro u hu
          have hu' : u = z ∨ u = s1 ∨ u = s2 ∨ u = p := by
            simpa only [D0, Finset.mem_insert, Finset.mem_singleton] using hu
          rcases hu' with h | h | h | h
          · rw [h]; exact reachIn_cons_step' G hzD0 (ha3z ▸ ha3t)
              (reachIn_cons_step' G htD0' (hpT t htT).symm (reachIn_refl hpD0))
          · rw [h]; exact reachIn_cons_step' G hs1D0 (hpT s1 hs1T).symm (reachIn_refl hpD0)
          · rw [h]; exact reachIn_cons_step' G hs2D0 (hpT s2 hs2T).symm (reachIn_refl hpD0)
          · rw [h]; exact reachIn_refl hpD0
        have hD0R : (D0 ∩ fib ic).card = 0 := by
          have hempty : D0 ∩ fib ic = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro x hx
            obtain ⟨hxD, hxR⟩ := Finset.mem_inter.mp hx
            simp only [D0, Finset.mem_insert, Finset.mem_singleton] at hxD
            rcases hxD with rfl | rfl | rfl | rfl
            · exact hzF ic hxR
            · exact hs1F ic hxR
            · exact hs2F ic hxR
            · exact (Finset.disjoint_left.mp (hdisj ia ic h2)) hpP hxR
          rw [hempty, Finset.card_empty]
        have hD0card : D0.card ≤ 4 := by
          dsimp only [D0]
          have c1' := Finset.card_insert_le z ({s1, s2, p} : Finset V)
          have c2' := Finset.card_insert_le s1 ({s2, p} : Finset V)
          have c3' := Finset.card_insert_le s2 ({p} : Finset V)
          rw [Finset.card_singleton] at c3'
          omega
        exact finish D0 hD0conn hzD0 hs1D0 hs2D0 (by omega)
      · -- ==== S2: a3 has no neighbour in T ====
        let R := fib ic
        have hR7' : R.card = 7 := hR7
        have hPQs : ∀ x ∈ fib ia ∪ fib ib, G.neighborFinset x ∩ ({z, s1, s2} : Finset V) = T :=
          hTveq
        have hznotT : z ∉ T := by
          rw [← ha3z]; exact ha3T
        have hPQ_no_z : ∀ x ∈ fib ia ∪ fib ib, ¬ G.Adj x z := by
          intro x hx hxz
          have hmem : z ∈ G.neighborFinset x ∩ ({z, s1, s2} : Finset V) :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x z).mpr hxz, by simp⟩
          rw [hPQs x hx] at hmem
          exact hznotT hmem
        -- z has a neighbour
        have hzN : ∃ r, G.Adj z r := by
          by_contra h
          push_neg at h
          obtain ⟨w0⟩ := hConn z s1
          cases w0 with
          | nil => exact hzs1 rfl
          | cons hadj rest => exact h _ hadj
        -- z's neighbours lie in R
        have hzN_R : ∀ r, G.Adj z r → r ∈ R := by
          intro r hzr
          rcases hcoverV r with rfl | hrS | hP | hQ | hR
          · exact absurd rfl hzr.ne
          · rw [hS_eq] at hrS
            rcases Finset.mem_insert.mp hrS with hr1 | hr2
            · exfalso
              rw [hr1] at hzr
              rw [← ha3z] at hzr
              exact hS1 ⟨s1, hs1T, hzr⟩
            · exfalso
              rw [Finset.mem_singleton.mp hr2] at hzr
              rw [← ha3z] at hzr
              exact hS1 ⟨s2, hs2T, hzr⟩
          · exact absurd hzr.symm (hPQ_no_z r (Finset.mem_union_left _ hP))
          · exact absurd hzr.symm (hPQ_no_z r (Finset.mem_union_right _ hQ))
          · exact hR
        let U : Finset V := R.filter (fun x => G.Adj z x)
        let Gs : Finset V := R.filter (fun x => G.Adj x s1 ∨ G.Adj x s2)
        by_cases hUG : ∃ u ∈ U, u ∈ Gs
        · obtain ⟨u, huU, huGs⟩ := hUG
          obtain ⟨huR, hzu⟩ := Finset.mem_filter.mp huU
          have huA : G.Adj u s1 ∨ G.Adj u s2 := (Finset.mem_filter.mp huGs).2
          have hBu : IsConnectedSet G (insert u ({s1, s2, p} : Finset V)) := by
            rcases huA with h | h
            · exact isConnectedSet_insert_of_adj G hBconn (by simp) h
            · exact isConnectedSet_insert_of_adj G hBconn (by simp) h
          have hD0c := isConnectedSet_insert_of_adj G hBu (Finset.mem_insert_self u _) hzu
          let D0 : Finset V := insert z (insert u ({s1, s2, p} : Finset V))
          have hzD0 : z ∈ D0 := by simp [D0]
          have hs1D0 : s1 ∈ D0 := by simp [D0]
          have hs2D0 : s2 ∈ D0 := by simp [D0]
          have hD0conn : IsConnectedSet G D0 := hD0c
          have hsub : D0 ⊆ ({z, s1, s2} : Finset V) ∪ {p} ∪ R := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx2
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
            · rcases Finset.mem_insert.mp hx2 with rfl | hx3
              · exact Finset.mem_union_right _ huR
              · rcases Finset.mem_insert.mp hx3 with rfl | hx4
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
                · rcases Finset.mem_insert.mp hx4 with rfl | hx5
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
                  · rw [Finset.mem_singleton.mp hx5]
                    exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
          have hR4 : (D0 ∩ R).card ≤ 4 := by
            have hupper : D0 ∩ R ⊆ {u} := by
              intro x hx
              obtain ⟨hxD, hxR⟩ := Finset.mem_inter.mp hx
              rcases Finset.mem_insert.mp hxD with rfl | hx2
              · exact absurd hxR (hzF ic)
              · rcases Finset.mem_insert.mp hx2 with rfl | hx3
                · simp
                · rcases Finset.mem_insert.mp hx3 with rfl | hx4
                  · exact absurd hxR (hs1F ic)
                  · rcases Finset.mem_insert.mp hx4 with rfl | hx5
                    · exact absurd hxR (hs2F ic)
                    · rw [Finset.mem_singleton.mp hx5] at hxR
                      exact absurd hxR ((Finset.disjoint_left.mp (hdisj ia ic h2)) hpP)
            have hc := Finset.card_le_card hupper
            rw [Finset.card_singleton] at hc
            exact le_trans hc (by norm_num)
          exact finish D0 hD0conn hzD0 hs1D0 hs2D0
            (n16_337_budget D0 R ({z, s1, s2} : Finset V) p hsub hA0card hpA hR4)
        · push_neg at hUG
          have hUne : U.Nonempty := by
            obtain ⟨r, hzr⟩ := hzN
            exact ⟨r, Finset.mem_filter.mpr ⟨hzN_R r hzr, hzr⟩⟩
          have hGne : Gs.Nonempty := by
            by_contra hne
            rw [Finset.not_nonempty_iff_eq_empty] at hne
            have hcl : ∀ x ∈ insert z R, ∀ y, G.Adj x y → y ∈ insert z R := by
              intro x hx y hxy
              rcases Finset.mem_insert.mp hx with rfl | hxR
              · exact Finset.mem_insert_of_mem (hzN_R y hxy)
              · rcases hclosedR x hxR y hxy with h | h | h | h
                · exact Finset.mem_insert_of_mem h
                · exfalso
                  have hmem : x ∈ Gs := Finset.mem_filter.mpr ⟨hxR, Or.inl (h ▸ hxy)⟩
                  rw [hne] at hmem; exact (Finset.notMem_empty x) hmem
                · exfalso
                  have hmem : x ∈ Gs := Finset.mem_filter.mpr ⟨hxR, Or.inr (h ▸ hxy)⟩
                  rw [hne] at hmem; exact (Finset.notMem_empty x) hmem
                · rw [h]; exact Finset.mem_insert_self z R
            obtain ⟨a, ha, b, hb, hab⟩ := delZ_s4_exists_edge_leaving G hConn (insert z R)
              (Finset.mem_insert_self z R)
              (by
                intro h
                rcases Finset.mem_insert.mp h with h' | h'
                · exact hzs1 h'.symm
                · exact hs1F ic h')
            exact hb (hcl a ha b hab)
          have hUcard : U.card ≤ 3 := by
            have hsubU : U ⊆ G.neighborFinset z := by
              intro x hx
              exact (G.mem_neighborFinset z x).mpr (Finset.mem_filter.mp hx).2
            have hc := Finset.card_le_card hsubU
            rw [G.card_neighborFinset_eq_degree] at hc
            omega
          have hUdeg : ∀ u ∈ U, 3 ≤ (R.filter (fun x => G.Adj u x)).card := by
            intro u hu
            obtain ⟨huR, hzu⟩ := Finset.mem_filter.mp hu
            have huz : u ≠ z := fun h => hzu.ne h.symm
            have hdeg : 4 ≤ G.degree u := hrest u huz
            have hdegN : 4 ≤ (G.neighborFinset u).card := by
              rw [G.card_neighborFinset_eq_degree]; exact hdeg
            have hsub : G.neighborFinset u ⊆ R ∪ {z} := by
              intro y hy
              have huy : G.Adj u y := (G.mem_neighborFinset u y).mp hy
              rcases hclosedR u huR y huy with h | h | h | h
              · exact Finset.mem_union_left _ h
              · exfalso
                exact hUG u hu (Finset.mem_filter.mpr ⟨huR, Or.inl (h ▸ huy)⟩)
              · exfalso
                exact hUG u hu (Finset.mem_filter.mpr ⟨huR, Or.inr (h ▸ huy)⟩)
              · exact Finset.mem_union_right _ (by rw [h]; simp)
            have hpart : G.neighborFinset u ⊆ (G.neighborFinset u ∩ R) ∪
                (G.neighborFinset u ∩ ({z} : Finset V)) := by
              intro y hy
              rcases Finset.mem_union.mp (hsub hy) with h | h
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, h⟩)
              · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy, h⟩)
            have hle := Finset.card_le_card hpart
            have hle2 := Finset.card_union_le (G.neighborFinset u ∩ R)
              (G.neighborFinset u ∩ ({z} : Finset V))
            have hle3 : (G.neighborFinset u ∩ ({z} : Finset V)).card ≤ 1 := by
              have h1' : (G.neighborFinset u ∩ ({z} : Finset V)) ⊆ ({z} : Finset V) :=
                fun x hx => (Finset.mem_inter.mp hx).2
              have h2' := Finset.card_le_card h1'
              rw [Finset.card_singleton] at h2'
              exact h2'
            have heqR : G.neighborFinset u ∩ R = R.filter (fun x => G.Adj u x) := by
              ext y; simp only [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset]; tauto
            rw [heqR] at hle
            rw [heqR] at hle2
            omega
          have hBdeg : ∀ x ∈ R, x ∉ U → x ∉ Gs →
              4 ≤ (R.filter (fun y => G.Adj x y)).card := by
            intro x hxR hxU hxG
            have hxz : ¬ G.Adj x z := fun h => hxU (Finset.mem_filter.mpr ⟨hxR, h.symm⟩)
            have hn1 : ¬ G.Adj x s1 := fun h => hxG (Finset.mem_filter.mpr ⟨hxR, Or.inl h⟩)
            have hn2 : ¬ G.Adj x s2 := fun h => hxG (Finset.mem_filter.mpr ⟨hxR, Or.inr h⟩)
            have hxdeg : 4 ≤ G.degree x := hrest x (fun h => hzF ic (h ▸ hxR))
            have hdegN : 4 ≤ (G.neighborFinset x).card := by
              rw [G.card_neighborFinset_eq_degree]; exact hxdeg
            have hsub : G.neighborFinset x ⊆ R := by
              intro y hy
              have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hy
              rcases hclosedR x hxR y hxy with h | h | h | h
              · exact h
              · exact absurd (h ▸ hxy) hn1
              · exact absurd (h ▸ hxy) hn2
              · exact absurd (h ▸ hxy) hxz
            have heqR : G.neighborFinset x ∩ R = R.filter (fun y => G.Adj x y) := by
              ext y; simp only [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset]; tauto
            have hle1 : (R.filter (fun y => G.Adj x y)).card ≤ (G.neighborFinset x).card := by
              have hsub2 : R.filter (fun y => G.Adj x y) ⊆ G.neighborFinset x := by
                intro y hy; exact (G.mem_neighborFinset x y).mpr (Finset.mem_filter.mp hy).2
              exact Finset.card_le_card hsub2
            have hcardN : (G.neighborFinset x).card = (R.filter (fun y => G.Adj x y)).card := by
              rw [← heqR, Finset.inter_eq_left.mpr hsub]
            omega
          have hGsdeg : ∀ g ∈ Gs, 2 ≤ (R.filter (fun y => G.Adj g y)).card := by
            intro g hg
            obtain ⟨hgR, hgA⟩ := Finset.mem_filter.mp hg
            have hnz : ¬ G.Adj g z := fun h => hUG g (Finset.mem_filter.mpr ⟨hgR, h.symm⟩) hg
            have hgdeg : 4 ≤ G.degree g := hrest g (fun h => hzF ic (h ▸ hgR))
            have hdegN : 4 ≤ (G.neighborFinset g).card := by
              rw [G.card_neighborFinset_eq_degree]; exact hgdeg
            have hsub : G.neighborFinset g ⊆ R ∪ ({s1, s2} : Finset V) := by
              intro y hy
              have hgy : G.Adj g y := (G.mem_neighborFinset g y).mp hy
              rcases hclosedR g hgR y hgy with h | h | h | h
              · exact Finset.mem_union_left _ h
              · exact Finset.mem_union_right _ (by rw [h]; simp)
              · exact Finset.mem_union_right _ (by rw [h]; simp)
              · exact absurd (h ▸ hgy) hnz
            have hpart : G.neighborFinset g ⊆ (G.neighborFinset g ∩ R) ∪
                (G.neighborFinset g ∩ ({s1, s2} : Finset V)) := by
              intro y hy
              rcases Finset.mem_union.mp (hsub hy) with h | h
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, h⟩)
              · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy, h⟩)
            have hle := Finset.card_le_card hpart
            have hle2 := Finset.card_union_le (G.neighborFinset g ∩ R)
              (G.neighborFinset g ∩ ({s1, s2} : Finset V))
            have hle3 : (G.neighborFinset g ∩ ({s1, s2} : Finset V)).card ≤ 2 := by
              have h1' : (G.neighborFinset g ∩ ({s1, s2} : Finset V)) ⊆ ({s1, s2} : Finset V) :=
                fun x hx => (Finset.mem_inter.mp hx).2
              have h2' := Finset.card_le_card h1'
              have hcard2 : ({s1, s2} : Finset V).card = 2 := by
                rw [Finset.card_insert_of_notMem, Finset.card_singleton]
                simp only [Finset.mem_singleton]; exact hs12
              omega
            have heqR : G.neighborFinset g ∩ R = R.filter (fun y => G.Adj g y) := by
              ext y; simp only [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset]; tauto
            rw [heqR] at hle
            rw [heqR] at hle2
            omega
             -- walk existence in R
          have hex : ∃ u ∈ U, ∃ g ∈ Gs, ∃ w : G.Walk u g, (∀ z ∈ w.support, z ∈ R) := by
            let K := R.filter (fun x => ∃ u ∈ U, ∃ w : G.Walk u x, ∀ z ∈ w.support, z ∈ R)
            by_cases hKG : ∃ x ∈ K, x ∈ Gs
            · obtain ⟨x, hxK, hxGs⟩ := hKG
              obtain ⟨_, u, hu, w0, hw0R⟩ := Finset.mem_filter.mp hxK
              exact ⟨u, hu, x, hxGs, w0, hw0R⟩
            · push_neg at hKG
              have hUK : U ⊆ K := by
                intro u hu
                obtain ⟨huR, hzu⟩ := Finset.mem_filter.mp hu
                refine Finset.mem_filter.mpr ⟨huR, u, hu, SimpleGraph.Walk.nil, ?_⟩
                intro z hz
                rw [SimpleGraph.Walk.support_nil] at hz
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
                rw [hz]; exact huR
              have hcl : ∀ x ∈ insert z K, ∀ y, G.Adj x y → y ∈ insert z K := by
                intro x hx y hxy
                rcases Finset.mem_insert.mp hx with rfl | hxK
                · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hzN_R y hxy, y, Finset.mem_filter.mpr ⟨hzN_R y hxy, hxy⟩, SimpleGraph.Walk.nil, by
                    intro z0 hz0
                    rw [SimpleGraph.Walk.support_nil] at hz0
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz0
                    rw [hz0]; exact hzN_R y hxy⟩)
                · obtain ⟨hxR, u, hu, w0, hw0R⟩ := Finset.mem_filter.mp hxK
                  rcases hclosedR x hxR y hxy with h | h | h | h
                  · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h, u, hu, ?_⟩)
                    refine ⟨w0.append (SimpleGraph.Walk.cons hxy SimpleGraph.Walk.nil), ?_⟩
                    intro z0 hz0
                    rw [SimpleGraph.Walk.support_append, List.mem_append] at hz0
                    rcases hz0 with h' | h'
                    · exact hw0R z0 h'
                    · have hcons : (SimpleGraph.Walk.cons hxy (SimpleGraph.Walk.nil : G.Walk y y)).support = [x, y] := by
                        rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
                      rw [hcons] at h'
                      have hzy : z0 = y := List.mem_singleton.mp h'
                      rw [hzy]; exact h
                  · exfalso
                    exact hKG x (Finset.mem_filter.mpr ⟨hxR, u, hu, w0, hw0R⟩)
                      (Finset.mem_filter.mpr ⟨hxR, Or.inl (h ▸ hxy)⟩)
                  · exfalso
                    exact hKG x (Finset.mem_filter.mpr ⟨hxR, u, hu, w0, hw0R⟩)
                      (Finset.mem_filter.mpr ⟨hxR, Or.inr (h ▸ hxy)⟩)
                  · rw [h]; exact Finset.mem_insert_self z K
              obtain ⟨a, ha, b, hb, hab⟩ := delZ_s4_exists_edge_leaving G hConn (insert z K)
                (Finset.mem_insert_self z K)
                (by
                  intro h
                  rcases Finset.mem_insert.mp h with h' | h'
                  · exact hzs1 h'.symm
                  · exact hs1F ic (Finset.mem_filter.mp h').1)
              exact absurd (hcl a ha b hab) hb
          obtain ⟨u, huU, g, hgGs, w, hwR, hwlen⟩ :=
            n16_337_walk_le3 G R U Gs hR7' (Finset.filter_subset _ _) (Finset.filter_subset _ _)
              hUne hGne hUcard hUdeg hBdeg hGsdeg hex
          -- build D0
          have hgT : G.Adj g s1 ∨ G.Adj g s2 := (Finset.mem_filter.mp hgGs).2
          have hBg : IsConnectedSet G (insert g ({s1, s2, p} : Finset V)) := by
            rcases hgT with h | h
            · exact isConnectedSet_insert_of_adj G hBconn (by simp) h
            · exact isConnectedSet_insert_of_adj G hBconn (by simp) h
          have hAtt := n16_337_attach_walk G hBg w (Finset.mem_insert_self g _)
          have hzu : G.Adj z u := (Finset.mem_filter.mp huU).2
          have huIns : u ∈ insert g ({s1, s2, p} : Finset V) ∪ w.support.toFinset :=
            Finset.mem_union_right _ (List.mem_toFinset.mpr w.start_mem_support)
          have hD0c := isConnectedSet_insert_of_adj G hAtt huIns hzu
          let D0 : Finset V := insert z (insert g ({s1, s2, p} : Finset V) ∪ w.support.toFinset)
          have hzD0 : z ∈ D0 := by simp [D0]
          have hs1D0 : s1 ∈ D0 := by simp [D0]
          have hs2D0 : s2 ∈ D0 := by simp [D0]
          have hD0conn : IsConnectedSet G D0 := hD0c
          have hsupp : ∀ x ∈ w.support.toFinset, x ∈ R := by
            intro x hx; exact hwR x ((mem_toFinset_iff_list _ _).mp hx)
          have hsub : D0 ⊆ ({z, s1, s2} : Finset V) ∪ {p} ∪ R := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx2
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
            · rcases Finset.mem_union.mp hx2 with hxB | hxS
              · rcases Finset.mem_insert.mp hxB with rfl | hxB2
                · exact Finset.mem_union_right _ ((Finset.mem_filter.mp hgGs).1)
                · rcases Finset.mem_insert.mp hxB2 with rfl | hxB3
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
                  · rcases Finset.mem_insert.mp hxB3 with rfl | hxB4
                    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
                    · rw [Finset.mem_singleton.mp hxB4]
                      exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
              · exact Finset.mem_union_right _ (hsupp x hxS)
          have hR4 : (D0 ∩ R).card ≤ 4 := by
            have hupper : D0 ∩ R ⊆ w.support.toFinset := by
              intro x hx
              obtain ⟨hxD, hxR⟩ := Finset.mem_inter.mp hx
              rcases Finset.mem_insert.mp hxD with rfl | hx2
              · exact absurd hxR (hzF ic)
              · rcases Finset.mem_union.mp hx2 with hxB | hxS
                · rcases Finset.mem_insert.mp hxB with rfl | hxB2
                  · exact List.mem_toFinset.mpr w.end_mem_support
                  · rcases Finset.mem_insert.mp hxB2 with rfl | hxB3
                    · exact absurd hxR (hs1F ic)
                    · rcases Finset.mem_insert.mp hxB3 with rfl | hxB4
                      · exact absurd hxR (hs2F ic)
                      · rw [Finset.mem_singleton.mp hxB4] at hxR
                        exact absurd hxR ((Finset.disjoint_left.mp (hdisj ia ic h2)) hpP)
                · exact hxS
            have hc := Finset.card_le_card hupper
            have hsup_card : w.support.toFinset.card ≤ 4 := by
              have := List.toFinset_card_le w.support
              rw [SimpleGraph.Walk.length_support] at this
              omega
            omega
          exact finish D0 hD0conn hzD0 hs1D0 hs2D0
            (n16_337_budget D0 R ({z, s1, s2} : Finset V) p hsub hA0card hpA hR4)
          -- note: hR4 is used by budget; `finish` expects the size bound
          -- (already supplied above)

end WOWII190
