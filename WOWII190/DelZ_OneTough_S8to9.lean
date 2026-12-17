import WOWII190.Absorption

/-!
# `DelZ_OneTough_S8to9.lean` — Complete `k ≥ s` (`S.card = s - 1 + a`, `1 ≤ a`) closure for `s ∈ {8, 9}` (0 sorry)

Closes ALL `k ≥ s` (`S.card = s - 1 + a`, `1 ≤ a`, `5 ≤ Δ ≤ s - 1`) branches of `¬ IsOneTough (G - z)`
for `s ∈ {8, 9}`:
- **Wide regime** (`2 * a + 2 ≤ Δ`, covering `(8,5,1)`, `(8,6,1..2)`, `(8,7,1..2)`,
  `(9,5,1)`, `(9,6,1..2)`, `(9,7,1..2)`, `(9,8,1..3)`):
  `W1` satisfies `W1.Nonempty`, `s + 3 ≤ W1.card + Δ`, and `2 * S.card + 4 ≤ 2 * s + Δ`,
  dispatching directly to the Hoa window handler `hHoa`.
- **Tight even regime** (`Δ = 2 * a`, `3 ≤ a`, covering `(8,6,3)`, `(9,6,3)`, `(9,8,4)`):
  `R = ∅`, `|W1| = s + a`. Pick `x₀ ∈ W1` with `¬ G.Adj z x₀` (exists since `deg(z) < s`),
  let `A = N(x₀) ∩ S` (`|A| ≥ s`, `|S \ A| ≤ a - 1`).
  Double-counting over `U ∈ A.powersetCard (a - 1)` splitting `W1.erase x₀` by adjacency to `z`:
  `∑_{v ∈ W1 \ {x₀}} C(|A \ N(v)|, a - 1) ≤ (s - 1) * a + a * 1` (more precisely
  `|Qz| * a + |Qnz| * 1 ≤ (s - 1) * (a - 1) + (s + a - 1) = a * s < C(s, a - 1) ≤ C(|A|, a - 1)`),
  holding for all `s ∈ {8, 9}` (`24 < 28`, `27 < 36`, `36 < 84`).
  Thus `∃ U ∈ A.powersetCard (a - 1)` dominating all of `W1.erase x₀`.
  The connected star `D = insert x₀ U` (`|D| ≤ a`) leaves uncovered `Uncov ⊆ insert z (S \ A)`
  (`|Uncov| ≤ a`), giving `|D| + |Uncov| ≤ 2a = Δ` and `Ls G ≥ 2s` via `cds_absorption`.
- **Tight odd regime** (`Δ = 2 * a + 1`, `2 ≤ a`, covering `(8,5,2)`, `(8,7,3)`, `(9,5,2)`, `(9,7,3)`):
  `|R| = 2`, `|W1| = s + a - 1`. Pick `x₀ ∈ W1` with `¬ G.Adj z x₀`, let `A = N(x₀) ∩ S` (`|A| ≥ s`).
  Double-counting over `U ∈ A.powersetCard a` on `Q = (W1.erase x₀) ∪ R`:
  `∑_{v ∈ Q} C(|A \ N(v)|, a) ≤ (s + a - 2) * C(a, a) + 2 * C(a + 1, a) = s + 3 * a < C(s, a) ≤ C(|A|, a)`,
  holding for all `s ∈ {8, 9}` (`14 < 28`, `17 < 56`, `15 < 36`, `18 < 84`).
  Thus `∃ U ∈ A.powersetCard a` dominating all of `(W1.erase x₀) ∪ R`.
  The connected star `D = insert x₀ U` (`|D| ≤ a + 1`) leaves uncovered `Uncov ⊆ insert z (S \ A)`
  (`|Uncov| ≤ a`), giving `|D| + |Uncov| ≤ 2a + 1 = Δ` and `Ls G ≥ 2s` via `cds_absorption`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma powerset_miss_sum_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (A Q : Finset V) (u : ℕ) :
    ∑ U ∈ A.powersetCard u, (Q.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card =
    ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard u).card := by
  have h1 : ∀ U ∈ A.powersetCard u, (Q.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card =
      ∑ v ∈ Q, if ∀ w ∈ U, ¬ G.Adj w v then 1 else 0 := fun U _ => by rw [card_filter]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← card_filter]; congr 1; ext U; simp only [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨hUA, hUu⟩, hno⟩
    exact ⟨fun w hw => mem_sdiff.mpr ⟨hUA hw, fun h => hno w hw ((G.mem_neighborFinset v w).mp h).symm⟩, hUu⟩
  · rintro ⟨hUsub, hUu⟩
    exact ⟨⟨hUsub.trans sdiff_subset, hUu⟩, fun w hw hwv =>
      (mem_sdiff.mp (hUsub hw)).2 ((G.mem_neighborFinset v w).mpr hwv.symm)⟩

private lemma exists_zero_miss_powersetCard (G : SimpleGraph V) [DecidableRel G.Adj]
    (A Q : Finset V) (u : ℕ)
    (hlt : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard u).card < (A.powersetCard u).card) :
    ∃ U ∈ A.powersetCard u, ∀ v ∈ Q, ∃ w ∈ U, G.Adj w v := by
  rw [← powerset_miss_sum_eq] at hlt
  by_contra hall; push Not at hall
  have hge : (A.powersetCard u).card ≤
      ∑ U ∈ A.powersetCard u, (Q.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card := by
    calc (A.powersetCard u).card = ∑ _U ∈ A.powersetCard u, 1 := by simp
      _ ≤ ∑ U ∈ A.powersetCard u, (Q.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card :=
        sum_le_sum fun U hU => by
          obtain ⟨v, hvQ, hvno⟩ := hall U hU
          exact card_pos.mpr ⟨v, mem_filter.mpr ⟨hvQ, hvno⟩⟩
  omega

/-- Unified star-CDS closure: if `U ∈ (N(x₀) ∩ S).powersetCard u` dominates `(W1.erase x₀) ∪ R`
and `u + 1 + a ≤ Δ`, then `D = insert x₀ U` achieves `Ls G ≥ 2 * s` via `cds_absorption`. -/
lemma delZ_star_cds_of_dom (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ a u : ℕ}
    (hs1 : 1 ≤ s) (ha1 : 1 ≤ a) (hbud : u + 1 + a ≤ Δ)
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (S W1 R : Finset V) (hzW1 : z ∉ W1)
    (hpart : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W1 ∨ v ∈ R)
    (hScard : S.card = s - 1 + a)
    (hW1_N : ∀ w ∈ W1, (G.neighborFinset w).erase z ⊆ S)
    (x₀ : V) (hx₀W1 : x₀ ∈ W1) (hx₀z : ¬ G.Adj z x₀)
    (U : Finset V) (hU : U ∈ (G.neighborFinset x₀ ∩ S).powersetCard u)
    (hUdom : ∀ v ∈ (W1.erase x₀) ∪ R, ∃ w ∈ U, G.Adj w v) :
    (2 * s : ℝ) ≤ Ls G := by
  let A := G.neighborFinset x₀ ∩ S
  have hA_eq : A = G.neighborFinset x₀ := by
    ext v; simp only [A, mem_inter, and_iff_left_iff_imp]
    intro hv
    have hvz : v ≠ z := fun h => hx₀z (h ▸ (G.mem_neighborFinset x₀ v).mp hv).symm
    exact hW1_N x₀ hx₀W1 (mem_erase.mpr ⟨hvz, hv⟩)
  have hA_card : s ≤ A.card := by
    rw [hA_eq, G.card_neighborFinset_eq_degree]
    exact hrest x₀ (fun h => hzW1 (h ▸ hx₀W1))
  let M := S \ A
  have hM_card : M.card ≤ a - 1 := by
    have hsub : A ⊆ S := inter_subset_right
    have h1 : M.card = S.card - A.card := by
      dsimp only [M]; rw [card_sdiff, inter_eq_left.mpr hsub]
    have h2 : A.card ≤ S.card := card_le_card hsub
    omega
  obtain ⟨hUA, hUu⟩ := mem_powersetCard.mp hU
  let D : Finset V := insert x₀ U
  have hD_card : D.card ≤ u + 1 := (card_insert_le x₀ U).trans (by omega)
  have hD_conn : (G.induce (D : Set V)).Connected :=
    connected_insert_star G x₀ U fun w hw => (G.mem_neighborFinset x₀ w).mp (mem_inter.mp (hUA hw)).1
  let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
  have hUncov_sub : Uncov ⊆ insert z M := fun v hv => by
    have hvnotD : v ∉ D := (mem_sdiff.mp (mem_filter.mp hv).1).2
    have hvno : ∀ d ∈ D, ¬ G.Adj d v := (mem_filter.mp hv).2
    rcases hpart v with rfl | hvS | hvW1 | hvR
    · exact mem_insert_self _ M
    · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hvS, fun h =>
        hvno x₀ (mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp h).1)⟩)
    · have hvne : v ≠ x₀ := fun h => hvnotD (h ▸ mem_insert_self _ _)
      obtain ⟨w, hwU, hwv⟩ := hUdom v (mem_union_left _ (mem_erase.mpr ⟨hvne, hvW1⟩))
      exact absurd hwv (hvno w (mem_insert_of_mem hwU))
    · obtain ⟨w, hwU, hwv⟩ := hUdom v (mem_union_right _ hvR)
      exact absurd hwv (hvno w (mem_insert_of_mem hwU))
  have hUncov_card : Uncov.card ≤ a :=
    (card_le_card hUncov_sub).trans ((card_insert_le z M).trans (by omega))
  have habs := cds_absorption G hConn D ⟨x₀, mem_insert_self _ _⟩ hD_conn
  have h2s : 2 * s ≤ Fintype.card V - D.card - Uncov.card := by omega
  exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs

/-- Tight-even (`Δ = 2a`) binomial inequality for `s ∈ {8, 9}`, `3 ≤ a`, `2a ≤ s - 1`:
`a * s < C(s, a - 1)` (`24 < 28`, `27 < 36`, `36 < 84`). -/
lemma ineq_tight_even_s8to9 {s a : ℕ} (hs : s = 8 ∨ s = 9) (ha3 : 3 ≤ a) (h2a : 2 * a ≤ s - 1) :
    a * s < Nat.choose s (a - 1) := by
  rcases hs with rfl | rfl
  · have : a = 3 := by omega
    subst this; decide
  · have : a = 3 ∨ a = 4 := by omega
    rcases this with rfl | rfl <;> decide

/-- Tight-odd (`Δ = 2a + 1`) binomial inequality for `s ∈ {8, 9}`, `2 ≤ a`, `2a + 1 ≤ s - 1`:
`s + 3 * a < C(s, a)` (`14 < 28`, `17 < 56`, `15 < 36`, `18 < 84`). -/
lemma ineq_tight_odd_s8to9 {s a : ℕ} (hs : s = 8 ∨ s = 9) (ha2 : 2 ≤ a) (h2a1 : 2 * a + 1 ≤ s - 1) :
    s + 3 * a < Nat.choose s a := by
  rcases hs with rfl | rfl
  · have : a = 2 ∨ a = 3 := by omega
    rcases this with rfl | rfl <;> decide
  · have : a = 2 ∨ a = 3 := by omega
    rcases this with rfl | rfl <;> decide

/-- Universal tight-even (`Δ = 2a`, `R = ∅`) star-CDS closure whenever `a * s < C(s, a - 1)`. -/
lemma delZ_tight_even_star_close (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s a : ℕ}
    (hs1 : 1 ≤ s) (ha3 : 3 ≤ a) (hI : a * s < Nat.choose s (a - 1))
    (hn : Fintype.card V = 2 * s + 2 * a)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (S W1 : Finset V) (hzW1 : z ∉ W1)
    (hpart : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W1)
    (hScard : S.card = s - 1 + a) (hW1card : W1.card = s + a)
    (hW1_N : ∀ w ∈ W1, (G.neighborFinset w).erase z ⊆ S) :
    (2 * s : ℝ) ≤ Ls G := by
  have hx₀_ex : ∃ x₀ ∈ W1, ¬ G.Adj z x₀ := by
    by_contra hall; push Not at hall
    have hsub : W1 ⊆ G.neighborFinset z := fun w hw => (G.mem_neighborFinset z w).mpr (hall w hw)
    have hle := card_le_card hsub
    rw [G.card_neighborFinset_eq_degree] at hle
    omega
  obtain ⟨x₀, hx₀W1, hx₀z⟩ := hx₀_ex
  let A := G.neighborFinset x₀ ∩ S
  have hA_eq : A = G.neighborFinset x₀ := by
    ext v; simp only [A, mem_inter, and_iff_left_iff_imp]
    intro hv
    have hvz : v ≠ z := fun h => hx₀z (h ▸ (G.mem_neighborFinset x₀ v).mp hv).symm
    exact hW1_N x₀ hx₀W1 (mem_erase.mpr ⟨hvz, hv⟩)
  have hA_card : s ≤ A.card := by
    rw [hA_eq, G.card_neighborFinset_eq_degree]
    exact hrest x₀ (fun h => hzW1 (h ▸ hx₀W1))
  let Q := W1.erase x₀
  have hQ_card : Q.card = s + a - 1 := by dsimp only [Q]; rw [card_erase_of_mem hx₀W1]; omega
  let Qz := Q.filter (fun w => G.Adj z w)
  let Qnz := Q.filter (fun w => ¬ G.Adj z w)
  have hQ_disj : Disjoint Qz Qnz :=
    Finset.disjoint_left.mpr fun w h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hQ_un : Qz ∪ Qnz = Q := by
    ext w; simp only [Qz, Qnz, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hw; by_cases hzw : G.Adj z w; exact Or.inl ⟨hw, hzw⟩; exact Or.inr ⟨hw, hzw⟩
  have hQ_split : Qz.card + Qnz.card = s + a - 1 := by
    rw [← card_union_of_disjoint hQ_disj, hQ_un, hQ_card]
  have hQz_le : Qz.card ≤ s - 1 := by
    have hsub : Qz ⊆ G.neighborFinset z := fun w hw => (G.mem_neighborFinset z w).mpr (mem_filter.mp hw).2
    have hle := card_le_card hsub; rw [G.card_neighborFinset_eq_degree] at hle; omega
  have hmiss_all : ∀ w ∈ Q, (A \ G.neighborFinset w).card ≤ a := fun w hw => by
    have hwW1 : w ∈ W1 := (mem_erase.mp hw).2
    have hwz : w ≠ z := fun h => hzW1 (h ▸ hwW1)
    have hNwS : s - 1 ≤ (G.neighborFinset w ∩ S).card := by
      have h1 : (G.neighborFinset w).erase z ⊆ G.neighborFinset w ∩ S := fun u hu =>
        mem_inter.mpr ⟨(mem_erase.mp hu).2, hW1_N w hwW1 hu⟩
      have h2 := card_le_card h1
      have h3 := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at h3
      have h4 : (G.neighborFinset w).card - 1 ≤ ((G.neighborFinset w).erase z).card := by
        by_cases hm : z ∈ G.neighborFinset w
        · rw [card_erase_of_mem hm]
        · rw [erase_eq_of_notMem hm]; omega
      omega
    have hle1 : (A \ G.neighborFinset w).card ≤ (S \ G.neighborFinset w).card :=
      card_le_card (sdiff_subset_sdiff inter_subset_right (Subset.refl _))
    have hSdiff : (S \ G.neighborFinset w).card = S.card - (G.neighborFinset w ∩ S).card := card_sdiff
    have hleS : (G.neighborFinset w ∩ S).card ≤ S.card := card_le_card inter_subset_right
    omega
  have hmiss_nz : ∀ w ∈ Qnz, (A \ G.neighborFinset w).card ≤ a - 1 := fun w hw => by
    have hwQ : w ∈ Q := (mem_filter.mp hw).1
    have hnotz : ¬ G.Adj z w := (mem_filter.mp hw).2
    have hwW1 : w ∈ W1 := (mem_erase.mp hwQ).2
    have hwz : w ≠ z := fun h => hzW1 (h ▸ hwW1)
    have hNwS : s ≤ (G.neighborFinset w ∩ S).card := by
      have h1 : G.neighborFinset w ⊆ G.neighborFinset w ∩ S := fun u hu => by
        have huz : u ≠ z := fun h => hnotz (h ▸ (G.mem_neighborFinset w u).mp hu).symm
        exact mem_inter.mpr ⟨hu, hW1_N w hwW1 (mem_erase.mpr ⟨huz, hu⟩)⟩
      have h2 := card_le_card h1
      have h3 := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at h3
      omega
    have hle1 : (A \ G.neighborFinset w).card ≤ (S \ G.neighborFinset w).card :=
      card_le_card (sdiff_subset_sdiff inter_subset_right (Subset.refl _))
    have hSdiff : (S \ G.neighborFinset w).card = S.card - (G.neighborFinset w ∩ S).card := card_sdiff
    have hleS : (G.neighborFinset w ∩ S).card ≤ S.card := card_le_card inter_subset_right
    omega
  have hch_a : Nat.choose a (a - 1) = a := by
    rw [← Nat.choose_symm (by omega : a - 1 ≤ a), show a - (a - 1) = 1 by omega, Nat.choose_one_right]
  have hsum_lt : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard (a - 1)).card <
      (A.powersetCard (a - 1)).card := by
    rw [← hQ_un, sum_union hQ_disj, card_powersetCard]
    have hQz_ub : ∑ v ∈ Qz, ((A \ G.neighborFinset v).powersetCard (a - 1)).card ≤ Qz.card * a := by
      calc ∑ v ∈ Qz, ((A \ G.neighborFinset v).powersetCard (a - 1)).card
          = ∑ v ∈ Qz, Nat.choose (A \ G.neighborFinset v).card (a - 1) :=
            sum_congr rfl fun v _ => card_powersetCard (a - 1) _
        _ ≤ ∑ _v ∈ Qz, Nat.choose a (a - 1) :=
            sum_le_sum fun v hv => Nat.choose_le_choose (a - 1) (hmiss_all v (mem_filter.mp hv).1)
        _ = Qz.card * a := by rw [sum_const, smul_eq_mul, hch_a]
    have hQnz_ub : ∑ v ∈ Qnz, ((A \ G.neighborFinset v).powersetCard (a - 1)).card ≤ Qnz.card := by
      calc ∑ v ∈ Qnz, ((A \ G.neighborFinset v).powersetCard (a - 1)).card
          = ∑ v ∈ Qnz, Nat.choose (A \ G.neighborFinset v).card (a - 1) :=
            sum_congr rfl fun v _ => card_powersetCard (a - 1) _
        _ ≤ ∑ _v ∈ Qnz, Nat.choose (a - 1) (a - 1) :=
            sum_le_sum fun v hv => Nat.choose_le_choose (a - 1) (hmiss_nz v hv)
        _ = Qnz.card := by rw [sum_const, smul_eq_mul, Nat.choose_self, mul_one]
    have hlin : Qz.card * a + Qnz.card ≤ a * s := by
      have hmul : Qz.card * (a - 1) ≤ (s - 1) * (a - 1) := Nat.mul_le_mul_right (a - 1) hQz_le
      have hqa : Qz.card * a = Qz.card * (a - 1) + Qz.card := by
        calc Qz.card * a = Qz.card * ((a - 1) + 1) := by congr 1; omega
          _ = Qz.card * (a - 1) + Qz.card := by rw [Nat.mul_add, mul_one]
      have hid : (s - 1) * (a - 1) + (s + a - 1) = a * s := by
        zify [show 1 ≤ s by omega, show 1 ≤ a by omega, show 1 ≤ s + a by omega]
        ring
      omega
    have hchA : Nat.choose s (a - 1) ≤ Nat.choose A.card (a - 1) := Nat.choose_le_choose (a - 1) hA_card
    omega
  obtain ⟨U, hUmem, hUdom⟩ := exists_zero_miss_powersetCard G A Q (a - 1) hsum_lt
  exact delZ_star_cds_of_dom G hConn z hs1 (by omega) (by omega : (a - 1) + 1 + a ≤ 2 * a) hn hrest
    S W1 ∅ hzW1 (fun v => by rcases hpart v with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)))
    hScard hW1_N x₀ hx₀W1 hx₀z U hUmem (fun v hv => by
      rcases mem_union.mp hv with hvQ | hvE
      · exact hUdom v hvQ
      · exact absurd hvE (notMem_empty v))

/-- Universal tight-odd (`Δ = 2a + 1`, `|R| = 2`) star-CDS closure whenever `s + 3 * a < C(s, a)`. -/
lemma delZ_tight_odd_star_close (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s a : ℕ}
    (hs1 : 1 ≤ s) (ha2 : 2 ≤ a) (hI : s + 3 * a < Nat.choose s a)
    (hn : Fintype.card V = 2 * s + (2 * a + 1))
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (S W1 R : Finset V) (hzW1 : z ∉ W1) (hdisj_W1R : Disjoint W1 R)
    (hpart : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W1 ∨ v ∈ R)
    (hScard : S.card = s - 1 + a) (hW1card : W1.card = s + a - 1) (hRcard : R.card = 2)
    (hW1_N : ∀ w ∈ W1, (G.neighborFinset w).erase z ⊆ S)
    (hR_miss : ∀ r ∈ R, (S \ G.neighborFinset r).card ≤ a + 1) :
    (2 * s : ℝ) ≤ Ls G := by
  have hx₀_ex : ∃ x₀ ∈ W1, ¬ G.Adj z x₀ := by
    by_contra hall; push Not at hall
    have hsub : W1 ⊆ G.neighborFinset z := fun w hw => (G.mem_neighborFinset z w).mpr (hall w hw)
    have hle := card_le_card hsub
    rw [G.card_neighborFinset_eq_degree] at hle
    omega
  obtain ⟨x₀, hx₀W1, hx₀z⟩ := hx₀_ex
  let A := G.neighborFinset x₀ ∩ S
  have hA_eq : A = G.neighborFinset x₀ := by
    ext v; simp only [A, mem_inter, and_iff_left_iff_imp]
    intro hv
    have hvz : v ≠ z := fun h => hx₀z (h ▸ (G.mem_neighborFinset x₀ v).mp hv).symm
    exact hW1_N x₀ hx₀W1 (mem_erase.mpr ⟨hvz, hv⟩)
  have hA_card : s ≤ A.card := by
    rw [hA_eq, G.card_neighborFinset_eq_degree]
    exact hrest x₀ (fun h => hzW1 (h ▸ hx₀W1))
  let Q := (W1.erase x₀) ∪ R
  have hQ_disj : Disjoint (W1.erase x₀) R := hdisj_W1R.mono_left (erase_subset _ _)
  have hmiss_W1 : ∀ w ∈ W1.erase x₀, (A \ G.neighborFinset w).card ≤ a := fun w hw => by
    have hwW1 : w ∈ W1 := (mem_erase.mp hw).2
    have hwz : w ≠ z := fun h => hzW1 (h ▸ hwW1)
    have hNwS : s - 1 ≤ (G.neighborFinset w ∩ S).card := by
      have h1 : (G.neighborFinset w).erase z ⊆ G.neighborFinset w ∩ S := fun u hu =>
        mem_inter.mpr ⟨(mem_erase.mp hu).2, hW1_N w hwW1 hu⟩
      have h2 := card_le_card h1
      have h3 := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at h3
      have h4 : (G.neighborFinset w).card - 1 ≤ ((G.neighborFinset w).erase z).card := by
        by_cases hm : z ∈ G.neighborFinset w
        · rw [card_erase_of_mem hm]
        · rw [erase_eq_of_notMem hm]; omega
      omega
    have hle1 : (A \ G.neighborFinset w).card ≤ (S \ G.neighborFinset w).card :=
      card_le_card (sdiff_subset_sdiff inter_subset_right (Subset.refl _))
    have hSdiff : (S \ G.neighborFinset w).card = S.card - (G.neighborFinset w ∩ S).card := card_sdiff
    have hleS : (G.neighborFinset w ∩ S).card ≤ S.card := card_le_card inter_subset_right
    omega
  have hmiss_R : ∀ r ∈ R, (A \ G.neighborFinset r).card ≤ a + 1 := fun r hr =>
    (card_le_card (sdiff_subset_sdiff inter_subset_right (Subset.refl _))).trans (hR_miss r hr)
  have hch_a1 : Nat.choose (a + 1) a = a + 1 := by
    rw [← Nat.choose_symm (by omega : a ≤ a + 1), show a + 1 - a = 1 by omega, Nat.choose_one_right]
  have hsum_lt : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard a).card <
      (A.powersetCard a).card := by
    dsimp only [Q]
    rw [sum_union hQ_disj, card_powersetCard]
    have hW1_ub : ∑ v ∈ W1.erase x₀, ((A \ G.neighborFinset v).powersetCard a).card ≤ s + a - 2 := by
      calc ∑ v ∈ W1.erase x₀, ((A \ G.neighborFinset v).powersetCard a).card
          = ∑ v ∈ W1.erase x₀, Nat.choose (A \ G.neighborFinset v).card a :=
            sum_congr rfl fun v _ => card_powersetCard a _
        _ ≤ ∑ _v ∈ W1.erase x₀, Nat.choose a a :=
            sum_le_sum fun v hv => Nat.choose_le_choose a (hmiss_W1 v hv)
        _ = (W1.erase x₀).card := by rw [sum_const, smul_eq_mul, Nat.choose_self, mul_one]
        _ = s + a - 2 := by rw [card_erase_of_mem hx₀W1]; omega
    have hR_ub : ∑ r ∈ R, ((A \ G.neighborFinset r).powersetCard a).card ≤ 2 * (a + 1) := by
      calc ∑ r ∈ R, ((A \ G.neighborFinset r).powersetCard a).card
          = ∑ r ∈ R, Nat.choose (A \ G.neighborFinset r).card a :=
            sum_congr rfl fun r _ => card_powersetCard a _
        _ ≤ ∑ _r ∈ R, Nat.choose (a + 1) a :=
            sum_le_sum fun r hr => Nat.choose_le_choose a (hmiss_R r hr)
        _ = 2 * (a + 1) := by rw [sum_const, smul_eq_mul, hRcard, hch_a1]
    have hchA : Nat.choose s a ≤ Nat.choose A.card a := Nat.choose_le_choose a hA_card
    omega
  obtain ⟨U, hUmem, hUdom⟩ := exists_zero_miss_powersetCard G A Q a hsum_lt
  exact delZ_star_cds_of_dom G hConn z hs1 (by omega) (by omega : a + 1 + a ≤ 2 * a + 1) hn hrest
    S W1 R hzW1 hpart hScard hW1_N x₀ hx₀W1 hx₀z U hUmem hUdom

/-- Complete `k ≥ s` (`S.card = s - 1 + a`, `1 ≤ a`, `5 ≤ Δ ≤ s - 1`) closure for `s ∈ {8, 9}`:
dispatches the wide regime `2a + 2 ≤ Δ` to `hHoa`, and closes BOTH tight regimes `Δ = 2a`
and `Δ = 2a + 1` unconditionally via star-CDS double counting. -/
lemma delZ_k_ge_s_close_s8to9 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ a : ℕ}
    (hs : s = 8 ∨ s = 9) (hΔ5 : 5 ≤ Δ) (hΔ_sub1 : Δ ≤ s - 1)
    (hHoa : ∀ (W S_W : Finset V), W.Nonempty → Disjoint W S_W → z ∉ W → z ∉ S_W →
      (∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W) →
      s + 3 ≤ W.card + Δ → 2 * S_W.card + 4 ≤ 2 * s + Δ → False)
    (ha1 : 1 ≤ a)
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (hLs : Ls G < 2 * (s : ℝ))
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = s - 1 + a)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    False := by
  classical
  have hs8 : 8 ≤ s := by rcases hs with rfl | rfl <;> omega
  let fib : Fin (S.card + 1) → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (S.card + 1))) fib := by
    intro i _ j _ hij
    change Disjoint (fib i) (fib j)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [fib, mem_filter, mem_univ, true_and] at hw1 hw2
    exact hij (hw1.choose_spec.symm.trans hw2.choose_spec)
  have hfib_ne : ∀ i, 1 ≤ (fib i).card := by
    intro i; obtain ⟨u, hu⟩ := hf i
    exact Finset.card_pos.mpr ⟨u.1, mem_filter.mpr ⟨mem_univ u.1, u.2, hu⟩⟩
  have hunion_eq : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
    ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hwz : w = z
    · exact Or.inr (Or.inl hwz)
    · by_cases hwS : w ∈ S
      · exact Or.inr (Or.inr hwS)
      · exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
  have hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [mem_biUnion, mem_univ, true_and, fib, mem_filter] at hw1
    obtain ⟨_, ⟨hwz, hwS⟩, _⟩ := hw1
    rcases mem_insert.mp hw2 with rfl | hwS'
    · exact hwz rfl
    · exact hwS hwS'
  have hsum_fib : ∑ i : Fin (S.card + 1), (fib i).card = s + Δ - a := by
    have h := congrArg Finset.card hunion_eq
    rw [card_union_of_disjoint hdisj_zS, card_biUnion hfib_disj, card_insert_of_notMem hzS,
        card_univ] at h
    omega
  let I1 : Finset (Fin (S.card + 1)) := Finset.univ.filter (fun i => (fib i).card = 1)
  let I2 : Finset (Fin (S.card + 1)) := Finset.univ.filter (fun i => 2 ≤ (fib i).card)
  have hI_disj : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp only [I1, I2, mem_filter] at h1 h2; omega
  have hI_un : I1 ∪ I2 = Finset.univ := by
    ext i; simp only [mem_union, I1, I2, mem_filter, mem_univ, true_and, iff_true]
    have := hfib_ne i; omega
  have hI_part : I1.card + I2.card = s + a := by
    have h1 := congrArg Finset.card hI_un
    rw [card_union_of_disjoint hI_disj, card_univ, Fintype.card_fin] at h1
    omega
  let W1 : Finset V := I1.biUnion fib
  let R : Finset V := I2.biUnion fib
  have hW1_card : W1.card = I1.card := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _))]
    calc ∑ i ∈ I1, (fib i).card = ∑ _i ∈ I1, 1 := Finset.sum_congr rfl fun i hi => (mem_filter.mp hi).2
      _ = I1.card := by rw [sum_const, smul_eq_mul, mul_one]
  have hR_ge : 2 * I2.card ≤ R.card := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _))]
    calc 2 * I2.card = ∑ _i ∈ I2, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ i ∈ I2, (fib i).card := Finset.sum_le_sum fun i hi => (mem_filter.mp hi).2
  have hW1_R_sum : W1.card + R.card = s + Δ - a := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _)), card_biUnion (hfib_disj.subset (subset_univ _)),
        ← Finset.sum_union hI_disj, hI_un]
    exact hsum_fib
  have h2a_le : 2 * a ≤ Δ := by omega
  have hW1_lb : s + 3 * a ≤ W1.card + Δ := by omega
  have hzW1 : z ∉ W1 := by
    intro h; simp only [W1, mem_biUnion, fib, mem_filter] at h
    obtain ⟨_, _, _, ⟨hz, _⟩, _⟩ := h; exact hz rfl
  have hdisj_W1S : Disjoint W1 S := by
    rw [Finset.disjoint_left]; intro w hw hS
    simp only [W1, mem_biUnion, fib, mem_filter] at hw
    obtain ⟨_, _, _, ⟨_, hnS⟩, _⟩ := hw; exact hnS hS
  have hdisj_W1R : Disjoint W1 R := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    obtain ⟨i, hi1, hwi⟩ := mem_biUnion.mp hw1
    obtain ⟨j, hj2, hwj⟩ := mem_biUnion.mp hw2
    have hij : i ≠ j := fun h => (Finset.disjoint_left.mp hI_disj) hi1 (h ▸ hj2)
    exact (Finset.disjoint_left.mp (hfib_disj (mem_univ i) (mem_univ j) hij)) hwi hwj
  have hW1_N : ∀ w ∈ W1, (G.neighborFinset w).erase z ⊆ S := by
    intro w hw u hu
    have huz : u ≠ z := (mem_erase.mp hu).1
    have hwu : G.Adj w u := (G.mem_neighborFinset w u).mp (mem_erase.mp hu).2
    simp only [W1, mem_biUnion, I1, mem_filter, mem_univ, true_and] at hw
    obtain ⟨i, hi1, hwi⟩ := hw
    obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hwi).2
    by_contra huS
    have hui : u ∈ fib i :=
      mem_filter.mpr ⟨mem_univ u, ⟨huz, huS⟩, (hno ⟨w, hwz, hwS⟩ ⟨u, huz, huS⟩ hwu).symm.trans hfw⟩
    have hpair : ({w, u} : Finset V) ⊆ fib i := by
      intro y hy; rcases mem_insert.mp hy with rfl | hy'
      · exact hwi
      · rw [mem_singleton.mp hy']; exact hui
    have := card_le_card hpair; rw [card_pair hwu.ne] at this; omega
  by_cases hwide : 2 * a + 2 ≤ Δ
  · have hW1_ne : W1.Nonempty := card_pos.mp (by omega)
    exact hHoa W1 S hW1_ne hdisj_W1S hzW1 hzS hW1_N (by omega) (by omega)
  · have hpart : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W1 ∨ v ∈ R := by
      intro v
      by_cases hvz : v = z
      · exact Or.inl hvz
      · by_cases hvS : v ∈ S
        · exact Or.inr (Or.inl hvS)
        · have hv_fib : v ∈ Finset.univ.biUnion fib := by
            have := hunion_eq ▸ mem_univ v
            rcases mem_union.mp this with h1 | h2
            · exact h1
            · exfalso; rcases mem_insert.mp h2 with rfl | hS; exact hvz rfl; exact hvS hS
          obtain ⟨i, _, hvi⟩ := mem_biUnion.mp hv_fib
          by_cases h1 : (fib i).card = 1
          · exact Or.inr (Or.inr (Or.inl (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, h1⟩, hvi⟩)))
          · have := hfib_ne i
            exact Or.inr (Or.inr (Or.inr (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, by omega⟩, hvi⟩)))
    by_cases heven : Δ = 2 * a
    · have ha3 : 3 ≤ a := by omega
      have hR_empty : R = ∅ := card_eq_zero.mp (by omega)
      have hW1_eq : W1.card = s + a := by omega
      have hls := delZ_tight_even_star_close G hConn z (by omega) ha3
        (ineq_tight_even_s8to9 hs ha3 (by omega)) (by omega) hrest hdz S W1 hzW1
        (fun v => by
          rcases hpart v with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · rw [hR_empty] at h; exact absurd h (notMem_empty v))
        hScard hW1_eq hW1_N
      linarith
    · have hodd : Δ = 2 * a + 1 := by omega
      have ha2 : 2 ≤ a := by omega
      have hI2_card : I2.card = 1 := by
        have hR_eq : R.card = I2.card + 1 := by omega
        rcases Nat.eq_zero_or_pos I2.card with h0 | hpos
        · have hempty : I2 = ∅ := Finset.card_eq_zero.mp h0
          have hz : R = ∅ := by dsimp only [R]; rw [hempty, Finset.biUnion_empty]
          rw [hz] at hR_eq; simp only [Finset.card_empty] at hR_eq; omega
        · omega
      have hR_card : R.card = 2 := by omega
      have hW1_eq : W1.card = s + a - 1 := by omega
      obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hI2_card
      have hR_eq_fib : R = fib i0 := by dsimp only [R]; rw [hi0, Finset.singleton_biUnion]
      have hR_miss : ∀ r ∈ R, (S \ G.neighborFinset r).card ≤ a + 1 := fun r hr => by
        have hri : r ∈ fib i0 := hR_eq_fib ▸ hr
        obtain ⟨⟨hrz, hrS⟩, hfr⟩ := (mem_filter.mp hri).2
        have hsub : G.neighborFinset r ⊆ (R.erase r) ∪ insert z (G.neighborFinset r ∩ S) := fun u hu => by
          have hru : G.Adj r u := (G.mem_neighborFinset r u).mp hu
          by_cases huz : u = z
          · exact mem_union_right _ (huz.symm ▸ mem_insert_self z _)
          · by_cases huS : u ∈ S
            · exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hu, huS⟩))
            · refine mem_union_left _ (mem_erase.mpr ⟨hru.ne.symm, ?_⟩)
              rw [hR_eq_fib]
              exact mem_filter.mpr ⟨mem_univ u, ⟨huz, huS⟩, (hno ⟨r, hrz, hrS⟩ ⟨u, huz, huS⟩ hru).symm.trans hfr⟩
        have hdeg := hrest r hrz; rw [← G.card_neighborFinset_eq_degree] at hdeg
        have hle := card_le_card hsub
        have h1 := card_union_le (R.erase r) (insert z (G.neighborFinset r ∩ S))
        have h2 := card_insert_le z (G.neighborFinset r ∩ S)
        rw [card_erase_of_mem hr, hR_card] at h1
        have hSdiff : (S \ G.neighborFinset r).card = S.card - (G.neighborFinset r ∩ S).card := card_sdiff
        have hleS : (G.neighborFinset r ∩ S).card ≤ S.card := card_le_card inter_subset_right
        omega
      have hls := delZ_tight_odd_star_close G hConn z (by omega) ha2
        (ineq_tight_odd_s8to9 hs ha2 (by omega)) (by omega) hrest hdz S W1 R hzW1 hdisj_W1R
        hpart hScard hW1_eq hR_card hW1_N hR_miss
      linarith

end WOWII190
