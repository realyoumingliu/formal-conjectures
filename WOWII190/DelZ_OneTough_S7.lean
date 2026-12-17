import WOWII190.DelZ_OneTough_S8to9

/-!
# `DelZ_OneTough_S7.lean` — Complete `k ≥ s` (`S.card = s - 1 + a`, `1 ≤ a`) closure for `s = 7` (0 sorry)

Closes ALL `k ≥ 7` (`S.card = 6 + a`, `1 ≤ a`, `5 ≤ Δ ≤ 6`) branches of `¬ IsOneTough (G - z)`
for `s = 7`:
- **Wide regime** (`2 * a + 2 ≤ Δ`, covering `(7,5,1)`, `(7,6,1)`, `(7,6,2)`):
  `W1` satisfies `W1.Nonempty`, `s + 3 ≤ W1.card + Δ`, and `2 * S.card + 4 ≤ 2 * s + Δ`,
  dispatching directly to the Hoa window handler `hHoa`.
- **Tight even regime** (`Δ = 2 * a`, uniquely `(7,6,3)` with `a = 3`):
  `R = ∅`, `|S| = 9`, `|W1| = 10`. Pick `x₀ ∈ W1` with `¬ G.Adj z x₀`, let `A = N(x₀) ∩ S` (`|A| ≥ 7`).
  Double-counting over `U ∈ A.powersetCard 2` splitting `Q = W1.erase x₀` into `Qz` and `Qnz`:
  `∑_{v ∈ Q} C(|A \ N(v)|, 2) ≤ |Qz| * 3 + |Qnz| * 1 ≤ 6 * 3 + 3 * 1 = 21 = C(7, 2) ≤ C(|A|, 2)`.
  - If strict inequality `<` holds, `∃ U ∈ A.powersetCard 2` dominates `Q`, giving `D = insert x₀ U`
    (`|D| ≤ 3`, `|Uncov| ≤ 3`, `|D| + |Uncov| ≤ 6 = Δ`) and `Ls G ≥ 14` via `delZ_star_cds_of_dom`.
  - At equality (`∑ = C(|A|, 2) = 21`, the Fano-plane boundary), necessarily `|A| = 7` (so `M = S \ A`
    has `|M| = 2`), `|Qz| = 6`, `|A \ N(v)| = 3` for all `v ∈ Qz`, and `|A \ N(v)| = 2` for all `v ∈ Qnz`.
    Comparing with `|S \ N(v)| ≤ 3` (on `Qz`) and `≤ 2` (on `Qnz`) forces `M ⊆ N(v)` for EVERY `v ∈ Q`.
    Picking `m₁ ∈ M` and `y ∈ Qz`, the 2-vertex edge CDS `D = {m₁, y}` (`|D| ≤ 2`, connected) dominates
    `z`, all of `Q`, and all of `M`, leaving `Uncov ⊆ insert x₀ (A \ N(y))` (`|Uncov| ≤ 1 + 3 = 4`),
    hence `|V| - |D| - |Uncov| ≥ 20 - 2 - 4 = 14 = 2 * 7` and `Ls G ≥ 14` via `cds_absorption`.
- **Tight odd regime** (`Δ = 2 * a + 1`, uniquely `(7,5,2)` with `a = 2`):
  `|R| = 2`, `|W1| = 8`. Double-counting over `U ∈ A.powersetCard 2` on `Q = (W1.erase x₀) ∪ R`:
  `s + 3 * a = 7 + 3 * 2 = 13 < C(7, 2) = 21`, closing directly via `delZ_tight_odd_star_close`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma powerset_miss_sum_eq_s7 (G : SimpleGraph V) [DecidableRel G.Adj]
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

private lemma exists_zero_miss_powersetCard_s7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (A Q : Finset V) (u : ℕ)
    (hlt : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard u).card < (A.powersetCard u).card) :
    ∃ U ∈ A.powersetCard u, ∀ v ∈ Q, ∃ w ∈ U, G.Adj w v := by
  rw [← powerset_miss_sum_eq_s7] at hlt
  by_contra hall; push Not at hall
  have hge : (A.powersetCard u).card ≤
      ∑ U ∈ A.powersetCard u, (Q.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card := by
    calc (A.powersetCard u).card = ∑ _U ∈ A.powersetCard u, 1 := by simp
      _ ≤ ∑ U ∈ A.powersetCard u, (Q.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card :=
        sum_le_sum fun U hU => by
          obtain ⟨v, hvQ, hvno⟩ := hall U hU
          exact card_pos.mpr ⟨v, mem_filter.mpr ⟨hvQ, hvno⟩⟩
  omega

/-- Tight-even (`Δ = 2a`) boundary bound for `s = 7, a = 3` (`Δ = 6`):
`a * s = 21 ≤ C(7, 2) = 21` (with equality at `21 = 21`, resolved by the 2-vertex CDS in
`delZ_tight_even_star_close_s7`). -/
lemma ineq_tight_even_s7 {s a : ℕ} (hs : s = 7) (ha3 : 3 ≤ a) (h2a : 2 * a ≤ 6) :
    a * s ≤ Nat.choose s (a - 1) := by
  subst hs
  have : a = 3 := by omega
  subst this; decide

/-- Tight-odd (`Δ = 2a + 1`) binomial inequality for `s = 7, a = 2` (`Δ = 5`):
`s + 3 * a = 7 + 3 * 2 = 13 < C(7, 2) = 21`. -/
lemma ineq_tight_odd_s7 {s a : ℕ} (hs : s = 7) (ha2 : 2 ≤ a) (h2a1 : 2 * a + 1 ≤ 6) :
    s + 3 * a < Nat.choose s a := by
  subst hs
  have : a = 2 := by omega
  subst this; decide

/-- Tight-even (`s = 7, a = 3, Δ = 6, R = ∅`) closure: uses star-CDS when the double-counting sum
is strictly `< C(|A|, 2)`, and the 2-vertex edge CDS `D = {m₁, y}` (`m₁ ∈ S \ A`, `y ∈ Qz`)
when equality `∑ = 21 = C(7, 2)` holds. -/
lemma delZ_tight_even_star_close_s7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hn : Fintype.card V = 20)
    (hrest : ∀ v : V, v ≠ z → 7 ≤ G.degree v)
    (hdz : G.degree z < 7)
    (S W1 : Finset V) (hzW1 : z ∉ W1)
    (hpart : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W1)
    (hScard : S.card = 9) (hW1card : W1.card = 10)
    (hW1_N : ∀ w ∈ W1, (G.neighborFinset w).erase z ⊆ S) :
    (2 * 7 : ℝ) ≤ Ls G := by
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
  have hA_card : 7 ≤ A.card := by
    rw [hA_eq, G.card_neighborFinset_eq_degree]
    exact hrest x₀ (fun h => hzW1 (h ▸ hx₀W1))
  let Q := W1.erase x₀
  have hQ_card : Q.card = 9 := by dsimp only [Q]; rw [card_erase_of_mem hx₀W1]; omega
  let Qz := Q.filter (fun w => G.Adj z w)
  let Qnz := Q.filter (fun w => ¬ G.Adj z w)
  have hQ_disj : Disjoint Qz Qnz :=
    Finset.disjoint_left.mpr fun w h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hQ_un : Qz ∪ Qnz = Q := by
    ext w; simp only [Qz, Qnz, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hw; by_cases hzw : G.Adj z w; exact Or.inl ⟨hw, hzw⟩; exact Or.inr ⟨hw, hzw⟩
  have hQ_split : Qz.card + Qnz.card = 9 := by
    rw [← card_union_of_disjoint hQ_disj, hQ_un, hQ_card]
  have hQz_le : Qz.card ≤ 6 := by
    have hsub : Qz ⊆ G.neighborFinset z := fun w hw => (G.mem_neighborFinset z w).mpr (mem_filter.mp hw).2
    have hle := card_le_card hsub; rw [G.card_neighborFinset_eq_degree] at hle; omega
  have hSmiss_all : ∀ w ∈ Q, (S \ G.neighborFinset w).card ≤ 3 := fun w hw => by
    have hwW1 : w ∈ W1 := (mem_erase.mp hw).2
    have hwz : w ≠ z := fun h => hzW1 (h ▸ hwW1)
    have hNwS : 6 ≤ (G.neighborFinset w ∩ S).card := by
      have h1 : (G.neighborFinset w).erase z ⊆ G.neighborFinset w ∩ S := fun u hu =>
        mem_inter.mpr ⟨(mem_erase.mp hu).2, hW1_N w hwW1 hu⟩
      have h2 := card_le_card h1
      have h3 := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at h3
      have h4 : (G.neighborFinset w).card - 1 ≤ ((G.neighborFinset w).erase z).card := by
        by_cases hm : z ∈ G.neighborFinset w
        · rw [card_erase_of_mem hm]
        · rw [erase_eq_of_notMem hm]; omega
      omega
    have hSdiff : (S \ G.neighborFinset w).card = S.card - (G.neighborFinset w ∩ S).card := card_sdiff
    have hleS : (G.neighborFinset w ∩ S).card ≤ S.card := card_le_card inter_subset_right
    omega
  have hmiss_all : ∀ w ∈ Q, (A \ G.neighborFinset w).card ≤ 3 := fun w hw =>
    (card_le_card (sdiff_subset_sdiff inter_subset_right (Subset.refl _))).trans (hSmiss_all w hw)
  have hSmiss_nz : ∀ w ∈ Qnz, (S \ G.neighborFinset w).card ≤ 2 := fun w hw => by
    have hwQ : w ∈ Q := (mem_filter.mp hw).1
    have hnotz : ¬ G.Adj z w := (mem_filter.mp hw).2
    have hwW1 : w ∈ W1 := (mem_erase.mp hwQ).2
    have hwz : w ≠ z := fun h => hzW1 (h ▸ hwW1)
    have hNwS : 7 ≤ (G.neighborFinset w ∩ S).card := by
      have h1 : G.neighborFinset w ⊆ G.neighborFinset w ∩ S := fun u hu => by
        have huz : u ≠ z := fun h => hnotz (h ▸ (G.mem_neighborFinset w u).mp hu).symm
        exact mem_inter.mpr ⟨hu, hW1_N w hwW1 (mem_erase.mpr ⟨huz, hu⟩)⟩
      have h2 := card_le_card h1
      have h3 := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at h3
      omega
    have hSdiff : (S \ G.neighborFinset w).card = S.card - (G.neighborFinset w ∩ S).card := card_sdiff
    have hleS : (G.neighborFinset w ∩ S).card ≤ S.card := card_le_card inter_subset_right
    omega
  have hmiss_nz : ∀ w ∈ Qnz, (A \ G.neighborFinset w).card ≤ 2 := fun w hw =>
    (card_le_card (sdiff_subset_sdiff inter_subset_right (Subset.refl _))).trans (hSmiss_nz w hw)
  have hQz_ub : ∑ v ∈ Qz, ((A \ G.neighborFinset v).powersetCard 2).card ≤ Qz.card * 3 := by
    calc ∑ v ∈ Qz, ((A \ G.neighborFinset v).powersetCard 2).card
        = ∑ v ∈ Qz, Nat.choose (A \ G.neighborFinset v).card 2 :=
          sum_congr rfl fun v _ => card_powersetCard 2 _
      _ ≤ ∑ _v ∈ Qz, Nat.choose 3 2 :=
          sum_le_sum fun v hv => Nat.choose_le_choose 2 (hmiss_all v (mem_filter.mp hv).1)
      _ = Qz.card * 3 := by rw [sum_const, smul_eq_mul]; rfl
  have hQnz_ub : ∑ v ∈ Qnz, ((A \ G.neighborFinset v).powersetCard 2).card ≤ Qnz.card := by
    calc ∑ v ∈ Qnz, ((A \ G.neighborFinset v).powersetCard 2).card
        = ∑ v ∈ Qnz, Nat.choose (A \ G.neighborFinset v).card 2 :=
          sum_congr rfl fun v _ => card_powersetCard 2 _
      _ ≤ ∑ _v ∈ Qnz, Nat.choose 2 2 :=
          sum_le_sum fun v hv => Nat.choose_le_choose 2 (hmiss_nz v hv)
      _ = Qnz.card := by rw [sum_const, smul_eq_mul, Nat.choose_self, mul_one]
  have hsum_split : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard 2).card =
      (∑ v ∈ Qz, ((A \ G.neighborFinset v).powersetCard 2).card) +
      (∑ v ∈ Qnz, ((A \ G.neighborFinset v).powersetCard 2).card) := by
    rw [← hQ_un, sum_union hQ_disj]
  by_cases hsum_lt : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard 2).card <
      (A.powersetCard 2).card
  · obtain ⟨U, hUmem, hUdom⟩ := exists_zero_miss_powersetCard_s7 G A Q 2 hsum_lt
    exact delZ_star_cds_of_dom G hConn z (s := 7) (Δ := 6) (a := 3) (u := 2)
      (by omega) (by omega) (by omega) (by omega) hrest S W1 ∅ hzW1
      (fun v => by
        rcases hpart v with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h)))
      (by omega) hW1_N x₀ hx₀W1 hx₀z U hUmem
      (fun v hv => by
        rcases mem_union.mp hv with hvQ | hvE
        · exact hUdom v hvQ
        · exact absurd hvE (notMem_empty v))
  · have hch7 : 21 ≤ (A.powersetCard 2).card := by
      rw [card_powersetCard]
      exact (show 21 = Nat.choose 7 2 by decide) ▸ Nat.choose_le_choose 2 hA_card
    have hA_eq7 : A.card = 7 := by
      by_contra hne
      have h8 : 8 ≤ A.card := by omega
      have hch8 : 28 ≤ (A.powersetCard 2).card := by
        rw [card_powersetCard]
        exact (show 28 = Nat.choose 8 2 by decide) ▸ Nat.choose_le_choose 2 h8
      omega
    have hQz_eq6 : Qz.card = 6 := by omega
    have hQnz_eq3 : Qnz.card = 3 := by omega
    have hQz_sum_eq : ∑ v ∈ Qz, ((A \ G.neighborFinset v).powersetCard 2).card = Qz.card * 3 := by
      omega
    have hQnz_sum_eq : ∑ v ∈ Qnz, ((A \ G.neighborFinset v).powersetCard 2).card = Qnz.card := by
      omega
    have hmiss_Qz_eq : ∀ v ∈ Qz, (A \ G.neighborFinset v).card = 3 := fun v hv => by
      have hle3 : (A \ G.neighborFinset v).card ≤ 3 := hmiss_all v (mem_filter.mp hv).1
      have hterm_le : ∀ w ∈ Qz, ((A \ G.neighborFinset w).powersetCard 2).card ≤ 3 := fun w hw => by
        rw [card_powersetCard]
        exact (Nat.choose_le_choose 2 (hmiss_all w (mem_filter.mp hw).1)).trans (by decide)
      have hterm_eq : ((A \ G.neighborFinset v).powersetCard 2).card = 3 := by
        by_contra hne
        have hlt_v : ((A \ G.neighborFinset v).powersetCard 2).card < 3 :=
          lt_of_le_of_ne (hterm_le v hv) hne
        have her : ∑ w ∈ Qz.erase v, ((A \ G.neighborFinset w).powersetCard 2).card ≤
            (Qz.erase v).card * 3 := by
          calc ∑ w ∈ Qz.erase v, ((A \ G.neighborFinset w).powersetCard 2).card
              ≤ ∑ _w ∈ Qz.erase v, 3 := sum_le_sum fun w hw => hterm_le w (mem_of_mem_erase hw)
            _ = (Qz.erase v).card * 3 := by rw [sum_const, smul_eq_mul]
        have hsp := add_sum_erase Qz (fun w => ((A \ G.neighborFinset w).powersetCard 2).card) hv
        have hce := card_erase_of_mem hv
        omega
      rw [card_powersetCard] at hterm_eq
      by_contra hne
      have hle2 : (A \ G.neighborFinset v).card ≤ 2 := by omega
      have hch2 : Nat.choose (A \ G.neighborFinset v).card 2 ≤ Nat.choose 2 2 :=
        Nat.choose_le_choose 2 hle2
      have : Nat.choose 2 2 = 1 := by decide
      omega
    have hmiss_Qnz_eq : ∀ v ∈ Qnz, (A \ G.neighborFinset v).card = 2 := fun v hv => by
      have hle2 : (A \ G.neighborFinset v).card ≤ 2 := hmiss_nz v hv
      have hterm_le : ∀ w ∈ Qnz, ((A \ G.neighborFinset w).powersetCard 2).card ≤ 1 := fun w hw => by
        rw [card_powersetCard]
        exact (Nat.choose_le_choose 2 (hmiss_nz w hw)).trans (by decide)
      have hterm_eq : ((A \ G.neighborFinset v).powersetCard 2).card = 1 := by
        by_contra hne
        have hlt_v : ((A \ G.neighborFinset v).powersetCard 2).card < 1 :=
          lt_of_le_of_ne (hterm_le v hv) hne
        have her : ∑ w ∈ Qnz.erase v, ((A \ G.neighborFinset w).powersetCard 2).card ≤
            (Qnz.erase v).card := by
          calc ∑ w ∈ Qnz.erase v, ((A \ G.neighborFinset w).powersetCard 2).card
              ≤ ∑ _w ∈ Qnz.erase v, 1 := sum_le_sum fun w hw => hterm_le w (mem_of_mem_erase hw)
            _ = (Qnz.erase v).card := by rw [sum_const, smul_eq_mul, mul_one]
        have hsp := add_sum_erase Qnz (fun w => ((A \ G.neighborFinset w).powersetCard 2).card) hv
        have hce := card_erase_of_mem hv
        omega
      rw [card_powersetCard] at hterm_eq
      by_contra hne
      have hle1 : (A \ G.neighborFinset v).card ≤ 1 := by omega
      have hch1 : Nat.choose (A \ G.neighborFinset v).card 2 ≤ Nat.choose 1 2 :=
        Nat.choose_le_choose 2 hle1
      have : Nat.choose 1 2 = 0 := by decide
      omega
    let M := S \ A
    have hM_card : M.card = 2 := by
      have hsub : A ⊆ S := inter_subset_right
      dsimp only [M]; rw [card_sdiff, inter_eq_left.mpr hsub]; omega
    have hM_sub_N : ∀ v ∈ Q, M ⊆ G.neighborFinset v := fun v hv m hm => by
      have hsub_diff : A \ G.neighborFinset v ⊆ S \ G.neighborFinset v :=
        sdiff_subset_sdiff inter_subset_right (Subset.refl _)
      have hcard_le : (S \ G.neighborFinset v).card ≤ (A \ G.neighborFinset v).card := by
        by_cases hvz : G.Adj z v
        · have hvQz : v ∈ Qz := mem_filter.mpr ⟨hv, hvz⟩
          have h1 := hSmiss_all v hv
          have h2 := hmiss_Qz_eq v hvQz
          omega
        · have hvQnz : v ∈ Qnz := mem_filter.mpr ⟨hv, hvz⟩
          have h1 := hSmiss_nz v hvQnz
          have h2 := hmiss_Qnz_eq v hvQnz
          omega
      have heq : A \ G.neighborFinset v = S \ G.neighborFinset v :=
        eq_of_subset_of_card_le hsub_diff hcard_le
      by_contra hmN
      have hm_in : m ∈ S \ G.neighborFinset v := mem_sdiff.mpr ⟨(mem_sdiff.mp hm).1, hmN⟩
      rw [← heq] at hm_in
      exact (mem_sdiff.mp hm).2 (mem_sdiff.mp hm_in).1
    obtain ⟨m₁, hm₁M⟩ : M.Nonempty := card_pos.mp (by omega)
    obtain ⟨y, hyQz⟩ : Qz.Nonempty := card_pos.mp (by omega)
    have hyQ : y ∈ Q := (mem_filter.mp hyQz).1
    have hzy : G.Adj z y := (mem_filter.mp hyQz).2
    have hm₁y : G.Adj m₁ y := ((G.mem_neighborFinset y m₁).mp (hM_sub_N y hyQ hm₁M)).symm
    let D : Finset V := insert m₁ {y}
    have hD_card : D.card ≤ 2 := (card_insert_le m₁ {y}).trans (by simp)
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_star G m₁ {y} (fun w hw => by rw [mem_singleton.mp hw]; exact hm₁y)
    let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
    have hUncov_sub : Uncov ⊆ insert x₀ (A \ G.neighborFinset y) := fun v hv => by
      have hvno : ∀ d ∈ D, ¬ G.Adj d v := (mem_filter.mp hv).2
      have hno_m₁ : ¬ G.Adj m₁ v := hvno m₁ (mem_insert_self _ _)
      have hno_y : ¬ G.Adj y v := hvno y (mem_insert_of_mem (mem_singleton_self _))
      rcases hpart v with rfl | hvS | hvW1
      · exact absurd hzy.symm hno_y
      · by_cases hvA : v ∈ A
        · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hvA, fun h => hno_y ((G.mem_neighborFinset y v).mp h)⟩)
        · exact absurd ((G.mem_neighborFinset y v).mp (hM_sub_N y hyQ (mem_sdiff.mpr ⟨hvS, hvA⟩))) hno_y
      · by_cases hvx : v = x₀
        · exact hvx ▸ mem_insert_self _ _
        · have hvQ : v ∈ Q := mem_erase.mpr ⟨hvx, hvW1⟩
          exact absurd ((G.mem_neighborFinset v m₁).mp (hM_sub_N v hvQ hm₁M)).symm hno_m₁
    have hUncov_card : Uncov.card ≤ 4 :=
      (card_le_card hUncov_sub).trans
        ((card_insert_le x₀ (A \ G.neighborFinset y)).trans (by have := hmiss_all y hyQ; omega))
    have habs := cds_absorption G hConn D ⟨m₁, mem_insert_self _ _⟩ hD_conn
    have h2s : 2 * 7 ≤ Fintype.card V - D.card - Uncov.card := by omega
    exact (show (2 * 7 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs

/-- Complete `k ≥ s` (`S.card = s - 1 + a`, `1 ≤ a`, `5 ≤ Δ ≤ 6`) closure for `s = 7`:
dispatches the wide regime `2a + 2 ≤ Δ` (`(7,5,1)`, `(7,6,1)`, `(7,6,2)`) to `hHoa`,
closes the tight-even regime `Δ = 2a` (`(7,6,3)`) via `delZ_tight_even_star_close_s7`,
and closes the tight-odd regime `Δ = 2a + 1` (`(7,5,2)`) via `delZ_tight_odd_star_close`. -/
lemma delZ_k_ge_s_close_s7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ a : ℕ}
    (hs : s = 7) (hΔ5 : 5 ≤ Δ) (hΔ_sub1 : Δ ≤ 6)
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
    · have hΔ6 : Δ = 6 := by omega
      have ha3 : a = 3 := by omega
      have hR_empty : R = ∅ := card_eq_zero.mp (by omega)
      have hW1_eq : W1.card = 10 := by omega
      have hls := delZ_tight_even_star_close_s7 G hConn z
        (by omega) (fun v hv => by have := hrest v hv; omega) (by omega) S W1 hzW1
        (fun v => by
          rcases hpart v with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · rw [hR_empty] at h; exact absurd h (notMem_empty v))
        (by omega) hW1_eq hW1_N
      subst hs; push_cast at hLs; linarith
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
        (ineq_tight_odd_s7 hs ha2 (by omega)) (by omega) hrest hdz S W1 R hzW1 hdisj_W1R
        hpart hScard hW1_eq hR_card hW1_N hR_miss
      linarith

end WOWII190
