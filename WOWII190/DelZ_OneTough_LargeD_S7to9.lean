import WOWII190.DelZ_OneTough_K1_S7
import WOWII190.DelZ_OneTough_K1_S8to9
import WOWII190.DelZ_S10_K1_Extreme
import WOWII190.DelZ_OneTough_S8to9

/-!
# `DelZ_OneTough_LargeD_S7to9.lean` — Complete `¬ IsOneTough (G - z)` closure for `s ∈ {7, 8, 9}`, `Δ ∈ {s, s + 1}` (0 sorry)

Proves `delZ_nonOneTough_largeD_s7to9` for ALL 5 large-`Δ` pairs
`(s, Δ) ∈ {(7,7), (7,8), (8,8), (8,9), (9,9)}`, `|V| = 2s + Δ`:
1. **`k = 1`** (`|S| = 1`):
   - `|C1| = s - 1`: `N(z) = C1` forces `deg_{C0} ≥ s - 1`; closes via `conn_dom_of_deg{6,7,8}` (`|D| ≤ Δ`).
   - `(7, 7, |C0| = 10, |C1| = 9)`: Ore / non-Ore + 5-vertex `single_cut` / `≤ 7`-vertex `u_cut` CDS.
   - All other `s ≤ |C1| ≤ |C0|`: CDS `|D| ≤ Δ` via `conn_dom_of_deg{5,6,7}` plus edge bounds
     `conn_dom_deg5_13`, `conn_dom_deg6_15`, `conn_dom_deg7_11_12`.
2. **`2 ≤ k ≤ s - 2`** (`k_mid`):
   - `3 ≤ k ≤ s - 2`: `excess ≤ min 4 k < k + 1` gives a tight fiber `w₀`; `D = insert w₀ (insert z S)`
     has `|D| ≤ k + 2 ≤ s ≤ Δ` and `R = ∅`.
   - `k = 2`: if a tight fiber exists, `hFib_step` (`B₀ = {z, w₀}`, `Big.card ∈ {1, 2}`) gives
     `|D| + |R| ≤ Δ`; otherwise `∀ i, s - 1 ≤ |F i|` gives a `≤ 4`-vertex CDS or connectivity bridge.
3. **`k = s - 1`** (`a = 0`):
   - `I1 = ∅`: every fiber has size `2` or `3`, `∃ i₀` of size `2`; `D = insert w₀ U` (`|U| = 3`)
     dominates ALL fibers, leaving `|R| ≤ 1`, `|D| + |R| ≤ 5 ≤ Δ`.
   - `I1.Nonempty`: high-miss (`s - 2 ≤ |S \ N(v₀)|`) closes via `3..6`-vertex CDS; low-miss
     closes via slope `c_s = (5, 12, 24)` (`c_s * Δ < (Δ - 3) * C(s - 1, 3)`).
4. **`k ≥ s`** (`S.card = s - 1 + a`, `1 ≤ a`):
   - `Δ = 2a`: `delZ_tight_even_star_close`.
   - `Δ = 2a + 1`: `delZ_tight_odd_star_close`.
   - `2a + 2 ≤ Δ`, `a ≥ 2`: `|W1| ≥ s + 5 > deg(z)` gives `x₀ ∈ W1` with `¬ G.Adj z x₀`; `u = a + 1`
     gives `(Δ - 2a + 1) * C(Δ - a, a + 1) < (Δ - 2a - 1) * C(s, a + 1)` and `|D| + |R| ≤ Δ`.
   - `2a + 2 ≤ Δ`, `a = 1`: `|S| = s`; splits cleanly on `∃ x₀ ∈ W1, ¬ G.Adj z x₀` (`I2.card = 1` vs
     `2 ≤ I2.card`) and `∀ w ∈ W1, G.Adj z w` (`|R ∩ N(z)| ≤ I2.card - 2`).
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Shared Powerset Double-Counting & Star-CDS Absorption Helpers -/

private lemma powerset_miss_sum_eq_ld (G : SimpleGraph V) [DecidableRel G.Adj]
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

private lemma exists_lt_miss_powersetCard_ld (G : SimpleGraph V) [DecidableRel G.Adj]
    (A Q : Finset V) (u m : ℕ)
    (hlt : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard u).card < m * (A.powersetCard u).card) :
    ∃ U ∈ A.powersetCard u, (Q.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card < m := by
  rw [← powerset_miss_sum_eq_ld] at hlt
  by_contra hall; push Not at hall
  have hge : m * (A.powersetCard u).card ≤
      ∑ U ∈ A.powersetCard u, (Q.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card := by
    calc m * (A.powersetCard u).card = ∑ _U ∈ A.powersetCard u, m := by simp [mul_comm]
      _ ≤ ∑ U ∈ A.powersetCard u, (Q.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card := sum_le_sum hall
  omega

private lemma delZ_star_cds_of_lt_ld (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ a u m : ℕ}
    (hs1 : 1 ≤ s) (hbud : u + 1 + a + m ≤ Δ)
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (ha1 : 1 ≤ a)
    (S W1 R : Finset V) (hzW1 : z ∉ W1)
    (hpart : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W1 ∨ v ∈ R)
    (hScard : S.card = s - 1 + a)
    (hW1_N : ∀ w ∈ W1, (G.neighborFinset w).erase z ⊆ S)
    (x₀ : V) (hx₀W1 : x₀ ∈ W1) (hx₀z : ¬ G.Adj z x₀)
    (U : Finset V) (hU : U ∈ (G.neighborFinset x₀ ∩ S).powersetCard u)
    (hUdomW1 : ∀ v ∈ W1.erase x₀, ∃ w ∈ U, G.Adj w v)
    (hUmR : (R.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card ≤ m) :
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
    have h1 : M.card = S.card - A.card := Finset.card_sdiff_of_subset hsub
    have h2 : A.card ≤ S.card := card_le_card hsub
    omega
  obtain ⟨hUA, hUu⟩ := mem_powersetCard.mp hU
  let D : Finset V := insert x₀ U
  have hD_card : D.card ≤ u + 1 := (card_insert_le x₀ U).trans (by omega)
  have hD_conn : (G.induce (D : Set V)).Connected :=
    connected_insert_star G x₀ U fun w hw => (G.mem_neighborFinset x₀ w).mp (mem_inter.mp (hUA hw)).1
  let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
  have hUncov_sub : Uncov ⊆ insert z M ∪ R.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v) := fun v hv => by
    have hvnotD : v ∉ D := (mem_sdiff.mp (mem_filter.mp hv).1).2
    have hvno : ∀ d ∈ D, ¬ G.Adj d v := (mem_filter.mp hv).2
    rcases hpart v with rfl | hvS | hvW1 | hvR
    · exact mem_union_left _ (mem_insert_self _ M)
    · exact mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr ⟨hvS, fun h =>
        hvno x₀ (mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp h).1)⟩))
    · have hvne : v ≠ x₀ := fun h => hvnotD (h ▸ mem_insert_self _ _)
      obtain ⟨w, hwU, hwv⟩ := hUdomW1 v (mem_erase.mpr ⟨hvne, hvW1⟩)
      exact absurd hwv (hvno w (mem_insert_of_mem hwU))
    · exact mem_union_right _ (mem_filter.mpr ⟨hvR, fun w hw => hvno w (mem_insert_of_mem hw)⟩)
  have hUncov_card : Uncov.card ≤ a + m := by
    have h1 := card_le_card hUncov_sub
    have h2 := card_union_le (insert z M) (R.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v))
    have h3 := card_insert_le z M
    omega
  have habs := cds_absorption G hConn D ⟨x₀, mem_insert_self _ _⟩ hD_conn
  have h2s : 2 * s ≤ Fintype.card V - D.card - Uncov.card := by omega
  exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs

/-! ### Section 1: `k = 1` (`|S| = 1`) Closure -/

private lemma conn_dom_deg7_11_12 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (w0 : V) (hw0 : w0 ∈ C) (hC12 : C.card ≤ 12)
    (hdegC : ∀ v ∈ C, 7 ≤ (G.neighborFinset v ∩ C).card) :
    ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 3 ∧ IsConnectedSet G D ∧
      ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
  let N0 := G.neighborFinset w0 ∩ C
  let M0 := (C.erase w0) \ N0
  have hN0_sub : N0 ⊆ C.erase w0 := fun x hx =>
    mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w0 x).mp (mem_inter.mp hx).1)).symm, (mem_inter.mp hx).2⟩
  have hN0_ge7 : 7 ≤ N0.card := hdegC w0 hw0
  have hM0_card : M0.card + N0.card = C.card - 1 := by
    have h1 : M0.card = (C.erase w0).card - N0.card := by dsimp only [M0]; rw [card_sdiff, inter_eq_left.mpr hN0_sub]
    have h2 : (C.erase w0).card = C.card - 1 := card_erase_of_mem hw0
    have h3 : N0.card ≤ (C.erase w0).card := card_le_card hN0_sub
    omega
  have hM0_degN0 : ∀ b ∈ M0, 8 - M0.card ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by
    have hbC : b ∈ C := mem_of_mem_erase (mem_sdiff.mp hb).1
    have hbw0 : ¬ G.Adj b w0 := fun h => (mem_sdiff.mp hb).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 b).mpr h.symm, hbC⟩)
    have hsub : G.neighborFinset b ∩ C ⊆ (G.neighborFinset b ∩ N0) ∪ M0.erase b := fun x hx => by
      have hxN := (mem_inter.mp hx).1; have hxC := (mem_inter.mp hx).2
      by_cases hxN0 : x ∈ N0
      · exact mem_union_left _ (mem_inter.mpr ⟨hxN, hxN0⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨((G.mem_neighborFinset b x).mp hxN).ne.symm,
          mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hbw0 (h ▸ (G.mem_neighborFinset b x).mp hxN), hxC⟩, hxN0⟩⟩)
    have h1 := (hdegC b hbC).trans ((card_le_card hsub).trans (card_union_le _ _))
    rw [card_erase_of_mem hb] at h1; have hpos : 1 ≤ M0.card := card_pos.mpr ⟨b, hb⟩; omega
  have hwrap : ∀ K : Finset V, K ⊆ N0 → K.card ≤ 2 → (∀ b ∈ M0, ∃ a ∈ K, G.Adj a b) →
      ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 3 ∧ IsConnectedSet G D ∧ ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := fun K hKN hKc hKdom => by
    have hK_adj : ∀ a ∈ K, G.Adj w0 a := fun a ha => (G.mem_neighborFinset w0 a).mp (mem_inter.mp (hKN ha)).1
    refine ⟨insert w0 K, insert_subset hw0 (hKN.trans (hN0_sub.trans (erase_subset _ _))), mem_insert_self _ _,
      by have := card_insert_le w0 K; omega, connected_star_k1 G w0 K hK_adj, fun v hvC => ?_⟩
    by_cases hvw : v = w0
    · exact Or.inl (hvw ▸ mem_insert_self _ _)
    · by_cases hvn : v ∈ N0
      · exact Or.inr ⟨w0, mem_insert_self _ _, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hvn).1⟩
      · obtain ⟨a, haK, hav⟩ := hKdom v (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hvC⟩, hvn⟩)
        exact Or.inr ⟨a, mem_insert_of_mem haK, hav⟩
  have hall_pos : ∀ b ∈ M0, 1 ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by
    have := hM0_degN0 b hb; omega
  by_cases hM2 : M0.card ≤ 2
  · obtain ⟨K, hKN, hKc, hKd⟩ := exists_cover_le_card G N0 M0 hall_pos
    exact hwrap K hKN (by omega) hKd
  · have hstep : ∀ d t : ℕ, (∀ b ∈ M0, d ≤ (G.neighborFinset b ∩ N0).card) →
        t * N0.card < d * M0.card → M0.card ≤ t + 2 →
        ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 3 ∧ IsConnectedSet G D ∧ ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
      intro d t hd hlt hrem
      obtain ⟨a1, ha1N, ha1hit⟩ := exists_hit_ge G N0 M0 hd hlt
      let R := M0.filter (fun b => ¬ G.Adj a1 b)
      have hRc : R.card ≤ 1 := by
        have h1 : R.card + (G.neighborFinset a1 ∩ M0).card = M0.card := by
          have heq : G.neighborFinset a1 ∩ M0 = M0.filter (fun b => G.Adj a1 b) := by
            ext b; simp [mem_inter, mem_filter, G.mem_neighborFinset, and_comm]
          rw [heq]; dsimp only [R]; rw [add_comm, card_filter_add_card_filter_not]
        omega
      obtain ⟨K, hKN, hKc, hKd⟩ := exists_cover_le_card G N0 R (fun b hb => hall_pos b (mem_filter.mp hb).1)
      refine hwrap (insert a1 K) (insert_subset ha1N hKN) (by have := card_insert_le a1 K; omega) fun b hb => ?_
      by_cases hab : G.Adj a1 b
      · exact ⟨a1, mem_insert_self _ _, hab⟩
      · obtain ⟨a', ha'K, ha'b⟩ := hKd b (mem_filter.mpr ⟨hb, hab⟩)
        exact ⟨a', mem_insert_of_mem ha'K, ha'b⟩
    by_cases hM3 : M0.card = 3
    · exact hstep 5 1 (fun b hb => by have := hM0_degN0 b hb; omega) (by omega) (by omega)
    · have hM4 : M0.card = 4 := by omega
      exact hstep 4 2 (fun b hb => by have := hM0_degN0 b hb; omega) (by omega) (by omega)

private lemma conn_dom_deg5_13 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) (huz : u ≠ z)
    (hrest : ∀ v : V, v ≠ z → 7 ≤ G.degree v)
    (C0 C1 : Finset V) (hz0 : z ∉ C0) (hu0 : u ∉ C0)
    (hpart : ∀ v : V, v = z ∨ v = u ∨ v ∈ C0 ∨ v ∈ C1)
    (hno01 : ∀ a ∈ C0, ∀ b ∈ C1, ¬ G.Adj a b)
    (hC0_13 : C0.card = 13)
    (hdegC0 : ∀ v ∈ C0, 5 ≤ (G.neighborFinset v ∩ C0).card)
    (w0 : V) (hw0 : w0 ∈ C0) (hw0uz : G.Adj u w0 ∨ G.Adj z w0) :
    (∃ D0 ⊆ C0, w0 ∈ D0 ∧ D0.card ≤ 5 ∧ IsConnectedSet G D0 ∧
        ∀ v ∈ C0, v ∈ D0 ∨ ∃ d ∈ D0, G.Adj d v) ∨
    (∃ D : Finset V, D.card ≤ 5 ∧ IsConnectedSet G D ∧ u ∈ D ∧ z ∈ D ∧
        ∀ v ∈ C0, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) := by
  let N0 := G.neighborFinset w0 ∩ C0
  let M0 := (C0.erase w0) \ N0
  have hN0_sub : N0 ⊆ C0.erase w0 := fun x hx =>
    mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w0 x).mp (mem_inter.mp hx).1)).symm, (mem_inter.mp hx).2⟩
  have hN0_ge5 : 5 ≤ N0.card := hdegC0 w0 hw0
  have hM0_card : M0.card + N0.card = 12 := by
    have h1 : M0.card = (C0.erase w0).card - N0.card := by dsimp only [M0]; rw [card_sdiff, inter_eq_left.mpr hN0_sub]
    have h2 : (C0.erase w0).card = 12 := by rw [card_erase_of_mem hw0, hC0_13]
    have h3 : N0.card ≤ (C0.erase w0).card := card_le_card hN0_sub
    omega
  have hM0_split : ∀ b ∈ M0, 5 ≤ (G.neighborFinset b ∩ N0).card + (G.neighborFinset b ∩ M0).card := fun b hb => by
    have hbC : b ∈ C0 := mem_of_mem_erase (mem_sdiff.mp hb).1
    have hbw0 : ¬ G.Adj b w0 := fun h => (mem_sdiff.mp hb).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 b).mpr h.symm, hbC⟩)
    have hsub : G.neighborFinset b ∩ C0 ⊆ (G.neighborFinset b ∩ N0) ∪ (G.neighborFinset b ∩ M0) := fun x hx => by
      have hxN := (mem_inter.mp hx).1; have hxC := (mem_inter.mp hx).2
      by_cases hxN0 : x ∈ N0
      · exact mem_union_left _ (mem_inter.mpr ⟨hxN, hxN0⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hxN, mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hbw0 (h ▸ (G.mem_neighborFinset b x).mp hxN), hxC⟩, hxN0⟩⟩)
    exact (hdegC0 b hbC).trans ((card_le_card hsub).trans (card_union_le _ _))
  have hadj_uz_of_5 : ∀ v ∈ C0, (G.neighborFinset v ∩ C0).card = 5 → G.Adj u v ∧ G.Adj z v := fun v hv h5 => by
    have hdeg := hrest v (fun h => hz0 (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hsub : G.neighborFinset v ⊆ insert u (insert z (G.neighborFinset v ∩ C0)) := fun y hy => by
      rcases hpart y with rfl | rfl | hy0 | hy1
      · exact mem_insert_of_mem (mem_insert_self _ _)
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hy, hy0⟩))
      · exact absurd ((G.mem_neighborFinset v y).mp hy) (hno01 v hv y hy1)
    have hcr : (insert u (insert z (G.neighborFinset v ∩ C0))).card ≤ 7 := by
      have h1 := card_insert_le u (insert z (G.neighborFinset v ∩ C0))
      have h2 := card_insert_le z (G.neighborFinset v ∩ C0); omega
    have heq : G.neighborFinset v = insert u (insert z (G.neighborFinset v ∩ C0)) := eq_of_subset_of_card_le hsub (by omega)
    exact ⟨((G.mem_neighborFinset v u).mp (heq ▸ mem_insert_self _ _)).symm,
           ((G.mem_neighborFinset v z).mp (heq ▸ mem_insert_of_mem (mem_insert_self _ _))).symm⟩
  have hwrap_star : ∀ K : Finset V, K ⊆ N0 → K.card ≤ 4 → (∀ b ∈ M0, ∃ a ∈ K, G.Adj a b) →
      ∃ D0 ⊆ C0, w0 ∈ D0 ∧ D0.card ≤ 5 ∧ IsConnectedSet G D0 ∧ ∀ v ∈ C0, v ∈ D0 ∨ ∃ d ∈ D0, G.Adj d v := fun K hKN hKc hKd => by
    have hK_adj : ∀ a ∈ K, G.Adj w0 a := fun a ha => (G.mem_neighborFinset w0 a).mp (mem_inter.mp (hKN ha)).1
    refine ⟨insert w0 K, insert_subset hw0 (hKN.trans (hN0_sub.trans (erase_subset _ _))), mem_insert_self _ _,
      by have := card_insert_le w0 K; omega, connected_star_k1 G w0 K hK_adj, fun v hvC => ?_⟩
    by_cases hvw : v = w0; exact Or.inl (hvw ▸ mem_insert_self _ _)
    by_cases hvn : v ∈ N0; exact Or.inr ⟨w0, mem_insert_self _ _, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hvn).1⟩
    obtain ⟨a, haK, hav⟩ := hKd v (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hvC⟩, hvn⟩)
    exact Or.inr ⟨a, mem_insert_of_mem haK, hav⟩
  have hwrap_x : ∀ (x v : V) (K : Finset V), x ∈ M0 → v ∈ N0 → G.Adj v x → K ⊆ N0 → K.card ≤ 2 →
      (∀ b ∈ M0, b ≠ x → ¬ G.Adj x b → ∃ a ∈ K, G.Adj a b) →
      ∃ D0 ⊆ C0, w0 ∈ D0 ∧ D0.card ≤ 5 ∧ IsConnectedSet G D0 ∧ ∀ v ∈ C0, v ∈ D0 ∨ ∃ d ∈ D0, G.Adj d v := by
    intro x v K hxM hvN hvx hKN hKc hKd
    have hD1_sub : insert v K ⊆ N0 := insert_subset hvN hKN
    have hD1_conn : IsConnectedSet G (insert w0 (insert v K)) :=
      connected_star_k1 G w0 (insert v K) fun a ha => (G.mem_neighborFinset w0 a).mp (mem_inter.mp (hD1_sub ha)).1
    refine ⟨insert x (insert w0 (insert v K)),
      insert_subset (mem_of_mem_erase (mem_sdiff.mp hxM).1) (insert_subset hw0 (hD1_sub.trans (hN0_sub.trans (erase_subset _ _)))),
      mem_insert_of_mem (mem_insert_self _ _),
      by have c1 := card_insert_le x (insert w0 (insert v K)); have c2 := card_insert_le w0 (insert v K); have c3 := card_insert_le v K; omega,
      isConnectedSet_insert_of_adj G hD1_conn (mem_insert_of_mem (mem_insert_self _ _)) hvx.symm, fun y hyC => ?_⟩
    by_cases hyx : y = x; exact Or.inl (hyx ▸ mem_insert_self _ _)
    by_cases hyw : y = w0; exact Or.inl (hyw ▸ mem_insert_of_mem (mem_insert_self _ _))
    by_cases hyn : y ∈ N0; exact Or.inr ⟨w0, mem_insert_of_mem (mem_insert_self _ _), (G.mem_neighborFinset w0 y).mp (mem_inter.mp hyn).1⟩
    by_cases hxy : G.Adj x y; exact Or.inr ⟨x, mem_insert_self _ _, hxy⟩
    obtain ⟨a, haK, hay⟩ := hKd y (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyw, hyC⟩, hyn⟩) hyx hxy
    exact Or.inr ⟨a, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem haK)), hay⟩
  by_cases hM4 : M0.card ≤ 4
  · obtain ⟨K, hKN, hKc, hKd⟩ := exists_cover_le_card G N0 M0 fun b hb => by
      have h1 : (G.neighborFinset b ∩ M0).card ≤ M0.card - 1 := by
        have hsub : G.neighborFinset b ∩ M0 ⊆ M0.erase b := fun x hx =>
          mem_erase.mpr ⟨((G.mem_neighborFinset b x).mp (mem_inter.mp hx).1).ne.symm, (mem_inter.mp hx).2⟩
        rw [← card_erase_of_mem hb]; exact card_le_card hsub
      have := hM0_split b hb; omega
    exact Or.inl (hwrap_star K hKN (by omega) hKd)
  · by_cases hzero : ∃ x ∈ M0, (G.neighborFinset x ∩ N0).card = 0
    · obtain ⟨x, hxM, hx0⟩ := hzero
      have hxC0 : x ∈ C0 := mem_of_mem_erase (mem_sdiff.mp hxM).1
      have hdegM : 5 ≤ (G.neighborFinset x ∩ M0).card := by have := hM0_split x hxM; omega
      have hsubM : G.neighborFinset x ∩ M0 ⊆ M0.erase x := fun y hy =>
        mem_erase.mpr ⟨((G.mem_neighborFinset x y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
      have hM_le_ge6 : 6 ≤ M0.card := by have := card_le_card hsubM; rw [card_erase_of_mem hxM] at this; omega
      have hD_full : ∀ (D : Finset V), D.card ≤ 5 → IsConnectedSet G D → u ∈ D → z ∈ D → w0 ∈ D → x ∈ D →
          (∀ m ∈ M0, m = x ∨ G.Adj x m ∨ ∃ d ∈ D, G.Adj d m) →
          ∃ D' : Finset V, D'.card ≤ 5 ∧ IsConnectedSet G D' ∧ u ∈ D' ∧ z ∈ D' ∧
            ∀ v ∈ C0, v ∈ D' ∨ ∃ d ∈ D', G.Adj d v := fun D hDc hDconn huD hzD hwD hxD hMdom => by
        refine ⟨D, hDc, hDconn, huD, hzD, fun v hvC0 => ?_⟩
        by_cases hvw : v = w0; exact Or.inl (hvw ▸ hwD)
        by_cases hvn : v ∈ N0; exact Or.inr ⟨w0, hwD, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hvn).1⟩
        rcases hMdom v (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hvC0⟩, hvn⟩) with rfl | hxv | ⟨d, hdD, hdv⟩
        · exact Or.inl hxD
        · exact Or.inr ⟨x, hxD, hxv⟩
        · exact Or.inr ⟨d, hdD, hdv⟩
      by_cases hM6 : M0.card = 6
      · have hx_eq : G.neighborFinset x ∩ M0 = M0.erase x := eq_of_subset_of_card_le hsubM (by rw [card_erase_of_mem hxM]; omega)
        have hdegC0_x : (G.neighborFinset x ∩ C0).card = 5 := by
          have hsub : G.neighborFinset x ∩ C0 ⊆ G.neighborFinset x ∩ M0 := fun y hy => by
            have hyC := (mem_inter.mp hy).2; have hxy := (G.mem_neighborFinset x y).mp (mem_inter.mp hy).1
            have hyw : y ≠ w0 := fun h => (mem_sdiff.mp hxM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 x).mpr (h ▸ hxy.symm), hxC0⟩)
            have hyn : y ∉ N0 := fun h => by
              have : y ∈ G.neighborFinset x ∩ N0 := mem_inter.mpr ⟨(mem_inter.mp hy).1, h⟩
              have hc : 0 < (G.neighborFinset x ∩ N0).card := card_pos.mpr ⟨y, this⟩; omega
            exact mem_inter.mpr ⟨(mem_inter.mp hy).1, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyw, hyC⟩, hyn⟩⟩
          have hsub_c := card_le_card hsub; have hdeg_x := hdegC0 x hxC0; rw [hx_eq, card_erase_of_mem hxM, hM6] at hsub_c; omega
        obtain ⟨hx_u, hx_z⟩ := hadj_uz_of_5 x hxC0 hdegC0_x
        let D4 : Finset V := insert w0 {u, z, x}
        have hDconn : IsConnectedSet G D4 := by
          have h0 : IsConnectedSet G ({x} : Finset V) := ⟨⟨x, mem_singleton_self _⟩, fun a ha b hb => by
            rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact rIn_refl G _ (mem_singleton_self _)⟩
          have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self _) hx_z
          have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self _)) hx_u
          rcases hw0uz with huw | hzw
          · exact isConnectedSet_insert_of_adj G h2 (mem_insert_self _ _) huw.symm
          · exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_self _ _)) hzw.symm
        refine Or.inr (hD_full D4 (by
          dsimp only [D4]
          have c1 := card_insert_le w0 ({u, z, x} : Finset V); have c2 := card_insert_le u ({z, x} : Finset V)
          have c3 := card_insert_le z ({x} : Finset V); simp at c3; omega) hDconn
          (mem_insert_of_mem (mem_insert_self _ _))
          (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
          (mem_insert_self _ _)
          (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))) fun m hm => ?_)
        by_cases hmx : m = x; exact Or.inl hmx
        exact Or.inr (Or.inl ((G.mem_neighborFinset x m).mp (mem_inter.mp (hx_eq ▸ mem_erase.mpr ⟨hmx, hm⟩)).1))
      · have hM7 : M0.card = 7 := by omega
        have hN5 : N0.card = 5 := by omega
        obtain ⟨hw0_u, hw0_z⟩ := hadj_uz_of_5 w0 hw0 (by rw [← hN5])
        have hbase_conn : IsConnectedSet G ({u, z, w0} : Finset V) :=
          isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G
            ⟨⟨w0, mem_singleton_self _⟩, fun a ha b hb => by rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact rIn_refl G _ (mem_singleton_self _)⟩
            (mem_singleton_self _) hw0_z) (mem_insert_of_mem (mem_singleton_self _)) hw0_u
        by_cases hx_all : (G.neighborFinset x ∩ M0).card = 6
        · have hx_eq : G.neighborFinset x ∩ M0 = M0.erase x := eq_of_subset_of_card_le hsubM (by rw [card_erase_of_mem hxM]; omega)
          have hx_uz : G.Adj u x ∨ G.Adj z x := by
            by_contra hno
            have hsub : G.neighborFinset x ⊆ G.neighborFinset x ∩ M0 := fun y hy => by
              have hxy := (G.mem_neighborFinset x y).mp hy
              rcases hpart y with hyz | hyu | hy0 | hy1
              · exact absurd (hyz ▸ hxy.symm) (fun h => hno (Or.inr h))
              · exact absurd (hyu ▸ hxy.symm) (fun h => hno (Or.inl h))
              · have hyw : y ≠ w0 := fun h => (mem_sdiff.mp hxM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 x).mpr (h ▸ hxy.symm), hxC0⟩)
                have hyn : y ∉ N0 := fun h => by
                  have : 0 < (G.neighborFinset x ∩ N0).card := card_pos.mpr ⟨y, mem_inter.mpr ⟨hy, h⟩⟩; omega
                exact mem_inter.mpr ⟨hy, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyw, hy0⟩, hyn⟩⟩
              · exact absurd hxy (hno01 x hxC0 y hy1)
            have h1 := card_le_card hsub; have h2 := hrest x (fun h => hz0 (h ▸ hxC0)); rw [← G.card_neighborFinset_eq_degree] at h2; omega
          let D4 : Finset V := insert x {u, z, w0}
          have hDconn : IsConnectedSet G D4 := by
            rcases hx_uz with hux | hzx
            · exact isConnectedSet_insert_of_adj G hbase_conn (mem_insert_self _ _) hux.symm
            · exact isConnectedSet_insert_of_adj G hbase_conn (mem_insert_of_mem (mem_insert_self _ _)) hzx.symm
          refine Or.inr (hD_full D4 (by
            dsimp only [D4]
            have c1 := card_insert_le x ({u, z, w0} : Finset V); have c2 := card_insert_le u ({z, w0} : Finset V)
            have c3 := card_insert_le z ({w0} : Finset V); simp at c3; omega) hDconn
            (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
            (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
            (mem_insert_self _ _) fun m hm => ?_)
          by_cases hmx : m = x; exact Or.inl hmx
          exact Or.inr (Or.inl ((G.mem_neighborFinset x m).mp (mem_inter.mp (hx_eq ▸ mem_erase.mpr ⟨hmx, hm⟩)).1))
        · have hx5 : (G.neighborFinset x ∩ M0).card = 5 := by have := card_le_card hsubM; rw [card_erase_of_mem hxM] at this; omega
          have hdegC0_x : (G.neighborFinset x ∩ C0).card = 5 := by
            have hsub : G.neighborFinset x ∩ C0 ⊆ G.neighborFinset x ∩ M0 := fun y hy => by
              have hyC := (mem_inter.mp hy).2; have hxy := (G.mem_neighborFinset x y).mp (mem_inter.mp hy).1
              have hyw : y ≠ w0 := fun h => (mem_sdiff.mp hxM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 x).mpr (h ▸ hxy.symm), hxC0⟩)
              have hyn : y ∉ N0 := fun h => by
                have : 0 < (G.neighborFinset x ∩ N0).card := card_pos.mpr ⟨y, mem_inter.mpr ⟨(mem_inter.mp hy).1, h⟩⟩; omega
              exact mem_inter.mpr ⟨(mem_inter.mp hy).1, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyw, hyC⟩, hyn⟩⟩
            have := card_le_card hsub; have := hdegC0 x hxC0; omega
          obtain ⟨hx_u, hx_z⟩ := hadj_uz_of_5 x hxC0 hdegC0_x
          have hmiss1 : (M0.erase x \ G.neighborFinset x).card = 1 := by
            have hsub : G.neighborFinset x ∩ M0 ⊆ M0.erase x := hsubM
            rw [card_sdiff, inter_comm, show M0.erase x ∩ G.neighborFinset x = G.neighborFinset x ∩ M0 by
              ext y; simp [mem_inter, mem_erase, and_comm], card_erase_of_mem hxM]; omega
          obtain ⟨m0, hm0_mem⟩ := card_pos.mp (by omega : 0 < (M0.erase x \ G.neighborFinset x).card)
          have hm0_eq : M0.erase x \ G.neighborFinset x = {m0} := eq_singleton_iff_unique_mem.mpr ⟨hm0_mem, fun y hy => by
            by_contra hne; have h2 := card_le_card (insert_subset hy (singleton_subset_iff.mpr hm0_mem)); rw [card_pair hne] at h2; omega⟩
          have hm0M : m0 ∈ M0 := mem_of_mem_erase (mem_sdiff.mp hm0_mem).1
          by_cases hm0N0 : 1 ≤ (G.neighborFinset m0 ∩ N0).card
          · obtain ⟨a0, ha0⟩ := card_pos.mp hm0N0
            have ha0N : a0 ∈ N0 := (mem_inter.mp ha0).2
            have ha0m0 : G.Adj a0 m0 := ((G.mem_neighborFinset m0 a0).mp (mem_inter.mp ha0).1).symm
            have hw0a0 : G.Adj w0 a0 := (G.mem_neighborFinset w0 a0).mp (mem_inter.mp ha0N).1
            have hDconn : IsConnectedSet G ({a0, x, u, z, w0} : Finset V) :=
              isConnectedSet_insert_of_adj G
                (isConnectedSet_insert_of_adj G hbase_conn (mem_insert_self _ _) hx_u.symm)
                (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))) hw0a0.symm
            refine Or.inr (hD_full {a0, x, u, z, w0} (by
              have c1 := card_insert_le a0 ({x, u, z, w0} : Finset V); have c2 := card_insert_le x ({u, z, w0} : Finset V)
              have c3 := card_insert_le u ({z, w0} : Finset V); have c4 := card_insert_le z ({w0} : Finset V); simp at c4; omega)
              hDconn (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
              (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
              (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))
              (mem_insert_of_mem (mem_insert_self _ _)) fun m hm => ?_)
            by_cases hmx : m = x; exact Or.inl hmx
            by_cases hxm : G.Adj x m; exact Or.inr (Or.inl hxm)
            have hm_sdiff : m ∈ M0.erase x \ G.neighborFinset x :=
              mem_sdiff.mpr ⟨mem_erase.mpr ⟨hmx, hm⟩, fun h => hxm ((G.mem_neighborFinset x m).mp h)⟩
            rw [hm0_eq, mem_singleton] at hm_sdiff
            exact Or.inr (Or.inr ⟨a0, mem_insert_self _ _, hm_sdiff ▸ ha0m0⟩)
          · have hm0N0_0 : (G.neighborFinset m0 ∩ N0).card = 0 := by omega
            have hm0_le5 : (G.neighborFinset m0 ∩ M0).card ≤ 5 := by
              have hsub : G.neighborFinset m0 ∩ M0 ⊆ (M0.erase x).erase m0 := fun y hy => by
                have hyM := (mem_inter.mp hy).2; have hmy := (G.mem_neighborFinset m0 y).mp (mem_inter.mp hy).1
                have hyx : y ≠ x := fun h => (mem_sdiff.mp hm0_mem).2 ((G.mem_neighborFinset x m0).mpr (h ▸ hmy.symm))
                exact mem_erase.mpr ⟨hmy.ne.symm, mem_erase.mpr ⟨hyx, hyM⟩⟩
              have h1 := card_le_card hsub
              rw [card_erase_of_mem (mem_sdiff.mp hm0_mem).1, card_erase_of_mem hxM] at h1; omega
            have hm0_split := hM0_split m0 hm0M
            have hm0C0 : m0 ∈ C0 := mem_of_mem_erase (mem_sdiff.mp hm0M).1
            have hm0w0 : ¬ G.Adj m0 w0 := fun h => (mem_sdiff.mp hm0M).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 m0).mpr h.symm, hm0C0⟩)
            have hsub_C0 : G.neighborFinset m0 ∩ C0 ⊆ (G.neighborFinset m0 ∩ N0) ∪ (G.neighborFinset m0 ∩ M0) := fun y hy => by
              have hyN := (mem_inter.mp hy).1; have hyC := (mem_inter.mp hy).2
              by_cases hyN0 : y ∈ N0
              · exact mem_union_left _ (mem_inter.mpr ⟨hyN, hyN0⟩)
              · exact mem_union_right _ (mem_inter.mpr ⟨hyN, mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hm0w0 (h ▸ (G.mem_neighborFinset m0 y).mp hyN), hyC⟩, hyN0⟩⟩)
            have hle_C0 := (card_le_card hsub_C0).trans (card_union_le _ _)
            have hm0_C0 : (G.neighborFinset m0 ∩ C0).card = 5 := by
              have h1 := hdegC0 m0 hm0C0; omega
            obtain ⟨hm0_u, hm0_z⟩ := hadj_uz_of_5 m0 hm0C0 hm0_C0
            have hDconn : IsConnectedSet G ({m0, x, u, z, w0} : Finset V) :=
              isConnectedSet_insert_of_adj G
                (isConnectedSet_insert_of_adj G hbase_conn (mem_insert_self _ _) hx_u.symm)
                (mem_insert_of_mem (mem_insert_self _ _)) hm0_u.symm
            refine Or.inr (hD_full {m0, x, u, z, w0} (by
              have c1 := card_insert_le m0 ({x, u, z, w0} : Finset V); have c2 := card_insert_le x ({u, z, w0} : Finset V)
              have c3 := card_insert_le u ({z, w0} : Finset V); have c4 := card_insert_le z ({w0} : Finset V); simp at c4; omega)
              hDconn (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
              (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
              (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))
              (mem_insert_of_mem (mem_insert_self _ _)) fun m hm => ?_)
            by_cases hmx : m = x; exact Or.inl hmx
            by_cases hxm : G.Adj x m; exact Or.inr (Or.inl hxm)
            have hm_sdiff : m ∈ M0.erase x \ G.neighborFinset x :=
              mem_sdiff.mpr ⟨mem_erase.mpr ⟨hmx, hm⟩, fun h => hxm ((G.mem_neighborFinset x m).mp h)⟩
            rw [hm0_eq, mem_singleton] at hm_sdiff
            exact Or.inr (Or.inr ⟨u, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), hm_sdiff ▸ hm0_u⟩)
    · push Not at hzero
      have hall_pos : ∀ b ∈ M0, 1 ≤ (G.neighborFinset b ∩ N0).card := fun b hb => Nat.pos_of_ne_zero (hzero b hb)
      by_cases hex : ∃ x ∈ M0, M0.card ≤ (G.neighborFinset x ∩ M0).card + 3
      · obtain ⟨x, hxM, hxd⟩ := hex
        obtain ⟨v, hv⟩ := card_pos.mp (hall_pos x hxM)
        let U := (M0.erase x).filter (fun b => ¬ G.Adj x b)
        have hUc : U.card ≤ 2 := by
          have h1 : (M0.erase x).filter (fun b => G.Adj x b) = G.neighborFinset x ∩ M0 := by
            ext b; simp only [mem_filter, mem_erase, mem_inter, G.mem_neighborFinset]
            exact ⟨fun ⟨⟨_, hbM⟩, hxb⟩ => ⟨hxb, hbM⟩, fun ⟨hxb, hbM⟩ => ⟨⟨hxb.ne.symm, hbM⟩, hxb⟩⟩
          have h2 : U.card + ((M0.erase x).filter (fun b => G.Adj x b)).card = (M0.erase x).card := by
            dsimp only [U]; rw [add_comm, card_filter_add_card_filter_not]
          rw [h1, card_erase_of_mem hxM] at h2; omega
        obtain ⟨K, hKN, hKc, hKd⟩ := exists_cover_le_card G N0 U
          (fun b hb => hall_pos b (mem_of_mem_erase (mem_filter.mp hb).1))
        exact Or.inl (hwrap_x x v K hxM (mem_inter.mp hv).2 ((G.mem_neighborFinset x v).mp (mem_inter.mp hv).1).symm
          hKN (by omega) fun b hb hbx hno => hKd b (mem_filter.mpr ⟨mem_erase.mpr ⟨hbx, hb⟩, hno⟩))
      · push Not at hex
        have hd_hi : ∀ b ∈ M0, 9 - M0.card ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by
          have h1 := hM0_split b hb; have h2 := hex b hb; omega
        have hM_cases : M0.card = 5 ∨ M0.card = 6 ∨ M0.card = 7 := by omega
        rcases hM_cases with h5 | h6 | h7
        · obtain ⟨a1, ha1N, ha1hit⟩ := exists_hit_ge G N0 M0 (d := 4) (t := 2) (fun b hb => by have := hd_hi b hb; omega) (by omega)
          let R := M0.filter (fun b => ¬ G.Adj a1 b)
          have hRc : R.card ≤ 2 := by
            have h1 : R.card + (G.neighborFinset a1 ∩ M0).card = M0.card := by
              have heq : G.neighborFinset a1 ∩ M0 = M0.filter (fun b => G.Adj a1 b) := by
                ext b; simp [mem_inter, mem_filter, G.mem_neighborFinset, and_comm]
              rw [heq]; dsimp only [R]; rw [add_comm, card_filter_add_card_filter_not]
            omega
          obtain ⟨K, hKN, hKc, hKd⟩ := exists_cover_le_card G N0 R (fun b hb => hall_pos b (mem_filter.mp hb).1)
          exact Or.inl (hwrap_star (insert a1 K) (insert_subset ha1N hKN) (by have := card_insert_le a1 K; omega) fun b hb => by
            by_cases hab : G.Adj a1 b; exact ⟨a1, mem_insert_self _ _, hab⟩
            obtain ⟨a', ha'K, ha'b⟩ := hKd b (mem_filter.mpr ⟨hb, hab⟩); exact ⟨a', mem_insert_of_mem ha'K, ha'b⟩)
        · obtain ⟨a1, ha1N, ha1hit⟩ := exists_hit_ge G N0 M0 (d := 3) (t := 2) (fun b hb => by have := hd_hi b hb; omega) (by omega)
          let R := M0.filter (fun b => ¬ G.Adj a1 b)
          have hRc : R.card ≤ 3 := by
            have h1 : R.card + (G.neighborFinset a1 ∩ M0).card = M0.card := by
              have heq : G.neighborFinset a1 ∩ M0 = M0.filter (fun b => G.Adj a1 b) := by
                ext b; simp [mem_inter, mem_filter, G.mem_neighborFinset, and_comm]
              rw [heq]; dsimp only [R]; rw [add_comm, card_filter_add_card_filter_not]
            omega
          obtain ⟨K, hKN, hKc, hKd⟩ := exists_cover_le_card G N0 R (fun b hb => hall_pos b (mem_filter.mp hb).1)
          exact Or.inl (hwrap_star (insert a1 K) (insert_subset ha1N hKN) (by have := card_insert_le a1 K; omega) fun b hb => by
            by_cases hab : G.Adj a1 b; exact ⟨a1, mem_insert_self _ _, hab⟩
            obtain ⟨a', ha'K, ha'b⟩ := hKd b (mem_filter.mpr ⟨hb, hab⟩); exact ⟨a', mem_insert_of_mem ha'K, ha'b⟩)
        · have hN5 : N0.card = 5 := by omega
          have hsum_lt : ∑ b ∈ M0, ((N0 \ G.neighborFinset b).powersetCard 3).card < (N0.powersetCard 3).card := by
            have hle1 : ∀ b ∈ M0, (N0 \ G.neighborFinset b).card ≤ 3 := fun b hb => by
              have h1 := hd_hi b hb
              have h2 : (N0 \ G.neighborFinset b).card = N0.card - (G.neighborFinset b ∩ N0).card := by
                rw [card_sdiff, inter_comm]
              omega
            calc ∑ b ∈ M0, ((N0 \ G.neighborFinset b).powersetCard 3).card
                = ∑ b ∈ M0, Nat.choose (N0 \ G.neighborFinset b).card 3 := sum_congr rfl fun b _ => card_powersetCard 3 _
              _ ≤ ∑ _b ∈ M0, Nat.choose 3 3 := sum_le_sum fun b hb => Nat.choose_le_choose 3 (hle1 b hb)
              _ = 7 := by simp [h7]
              _ < 10 := by decide
              _ = Nat.choose 5 3 := by decide
              _ = (N0.powersetCard 3).card := by rw [card_powersetCard, hN5]
          obtain ⟨U, hUmem, hUlt⟩ := exists_lt_miss_powersetCard_ld G N0 M0 3 1 (by rw [one_mul]; exact hsum_lt)
          obtain ⟨hUN, hU3⟩ := mem_powersetCard.mp hUmem
          exact Or.inl (hwrap_star U hUN (by omega) fun b hb => by
            by_contra hno
            have hmem : b ∈ M0.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v) := by
              refine mem_filter.mpr ⟨hb, fun w hw hwb => hno ⟨w, hw, hwb⟩⟩
            have hpos := card_pos.mpr ⟨b, hmem⟩; omega)

private lemma conn_dom_deg6_15 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) (huz : u ≠ z)
    (hrest : ∀ v : V, v ≠ z → 8 ≤ G.degree v)
    (C0 C1 : Finset V) (hz0 : z ∉ C0) (hu0 : u ∉ C0)
    (hpart : ∀ v : V, v = z ∨ v = u ∨ v ∈ C0 ∨ v ∈ C1)
    (hno01 : ∀ a ∈ C0, ∀ b ∈ C1, ¬ G.Adj a b)
    (hC0_15 : C0.card = 15)
    (hdegC0 : ∀ v ∈ C0, 6 ≤ (G.neighborFinset v ∩ C0).card)
    (w0 : V) (hw0 : w0 ∈ C0) (hw0uz : G.Adj u w0 ∨ G.Adj z w0) :
    (∃ D0 ⊆ C0, w0 ∈ D0 ∧ D0.card ≤ 6 ∧ IsConnectedSet G D0 ∧
        ∀ v ∈ C0, v ∈ D0 ∨ ∃ d ∈ D0, G.Adj d v) ∨
    (∃ D : Finset V, D.card ≤ 5 ∧ IsConnectedSet G D ∧ u ∈ D ∧ z ∈ D ∧
        ∀ v ∈ C0, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) := by
  let N0 := G.neighborFinset w0 ∩ C0
  let M0 := (C0.erase w0) \ N0
  have hN0_sub : N0 ⊆ C0.erase w0 := fun x hx =>
    mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w0 x).mp (mem_inter.mp hx).1)).symm, (mem_inter.mp hx).2⟩
  have hN0_ge6 : 6 ≤ N0.card := hdegC0 w0 hw0
  have hM0_card : M0.card + N0.card = 14 := by
    have h1 : M0.card = (C0.erase w0).card - N0.card := by dsimp only [M0]; rw [card_sdiff, inter_eq_left.mpr hN0_sub]
    have h2 : (C0.erase w0).card = 14 := by rw [card_erase_of_mem hw0, hC0_15]
    have h3 : N0.card ≤ (C0.erase w0).card := card_le_card hN0_sub
    omega
  have hM0_split : ∀ b ∈ M0, 6 ≤ (G.neighborFinset b ∩ N0).card + (G.neighborFinset b ∩ M0).card := fun b hb => by
    have hbC : b ∈ C0 := mem_of_mem_erase (mem_sdiff.mp hb).1
    have hbw0 : ¬ G.Adj b w0 := fun h => (mem_sdiff.mp hb).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 b).mpr h.symm, hbC⟩)
    have hsub : G.neighborFinset b ∩ C0 ⊆ (G.neighborFinset b ∩ N0) ∪ (G.neighborFinset b ∩ M0) := fun x hx => by
      have hxN := (mem_inter.mp hx).1; have hxC := (mem_inter.mp hx).2
      by_cases hxN0 : x ∈ N0
      · exact mem_union_left _ (mem_inter.mpr ⟨hxN, hxN0⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hxN, mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hbw0 (h ▸ (G.mem_neighborFinset b x).mp hxN), hxC⟩, hxN0⟩⟩)
    exact (hdegC0 b hbC).trans ((card_le_card hsub).trans (card_union_le _ _))
  have hadj_uz_of_6 : ∀ v ∈ C0, (G.neighborFinset v ∩ C0).card = 6 → G.Adj u v ∧ G.Adj z v := fun v hv h6 => by
    have hdeg := hrest v (fun h => hz0 (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hsub : G.neighborFinset v ⊆ insert u (insert z (G.neighborFinset v ∩ C0)) := fun y hy => by
      rcases hpart y with rfl | rfl | hy0 | hy1
      · exact mem_insert_of_mem (mem_insert_self _ _)
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hy, hy0⟩))
      · exact absurd ((G.mem_neighborFinset v y).mp hy) (hno01 v hv y hy1)
    have hcr : (insert u (insert z (G.neighborFinset v ∩ C0))).card ≤ 8 := by
      have h1 := card_insert_le u (insert z (G.neighborFinset v ∩ C0))
      have h2 := card_insert_le z (G.neighborFinset v ∩ C0); omega
    have heq : G.neighborFinset v = insert u (insert z (G.neighborFinset v ∩ C0)) := eq_of_subset_of_card_le hsub (by omega)
    exact ⟨((G.mem_neighborFinset v u).mp (heq ▸ mem_insert_self _ _)).symm,
           ((G.mem_neighborFinset v z).mp (heq ▸ mem_insert_of_mem (mem_insert_self _ _))).symm⟩
  have hwrap_star : ∀ K : Finset V, K ⊆ N0 → K.card ≤ 5 → (∀ b ∈ M0, ∃ a ∈ K, G.Adj a b) →
      ∃ D0 ⊆ C0, w0 ∈ D0 ∧ D0.card ≤ 6 ∧ IsConnectedSet G D0 ∧ ∀ v ∈ C0, v ∈ D0 ∨ ∃ d ∈ D0, G.Adj d v := fun K hKN hKc hKd => by
    have hK_adj : ∀ a ∈ K, G.Adj w0 a := fun a ha => (G.mem_neighborFinset w0 a).mp (mem_inter.mp (hKN ha)).1
    refine ⟨insert w0 K, insert_subset hw0 (hKN.trans (hN0_sub.trans (erase_subset _ _))), mem_insert_self _ _,
      by have := card_insert_le w0 K; omega, connected_star_k1 G w0 K hK_adj, fun v hvC => ?_⟩
    by_cases hvw : v = w0; exact Or.inl (hvw ▸ mem_insert_self _ _)
    by_cases hvn : v ∈ N0; exact Or.inr ⟨w0, mem_insert_self _ _, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hvn).1⟩
    obtain ⟨a, haK, hav⟩ := hKd v (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hvC⟩, hvn⟩)
    exact Or.inr ⟨a, mem_insert_of_mem haK, hav⟩
  have hwrap_x : ∀ (x v : V) (K : Finset V), x ∈ M0 → v ∈ N0 → G.Adj v x → K ⊆ N0 → K.card ≤ 3 →
      (∀ b ∈ M0, b ≠ x → ¬ G.Adj x b → ∃ a ∈ K, G.Adj a b) →
      ∃ D0 ⊆ C0, w0 ∈ D0 ∧ D0.card ≤ 6 ∧ IsConnectedSet G D0 ∧ ∀ v ∈ C0, v ∈ D0 ∨ ∃ d ∈ D0, G.Adj d v := by
    intro x v K hxM hvN hvx hKN hKc hKd
    have hD1_sub : insert v K ⊆ N0 := insert_subset hvN hKN
    have hD1_conn : IsConnectedSet G (insert w0 (insert v K)) :=
      connected_star_k1 G w0 (insert v K) fun a ha => (G.mem_neighborFinset w0 a).mp (mem_inter.mp (hD1_sub ha)).1
    refine ⟨insert x (insert w0 (insert v K)),
      insert_subset (mem_of_mem_erase (mem_sdiff.mp hxM).1) (insert_subset hw0 (hD1_sub.trans (hN0_sub.trans (erase_subset _ _)))),
      mem_insert_of_mem (mem_insert_self _ _),
      by have c1 := card_insert_le x (insert w0 (insert v K)); have c2 := card_insert_le w0 (insert v K); have c3 := card_insert_le v K; omega,
      isConnectedSet_insert_of_adj G hD1_conn (mem_insert_of_mem (mem_insert_self _ _)) hvx.symm, fun y hyC => ?_⟩
    by_cases hyx : y = x; exact Or.inl (hyx ▸ mem_insert_self _ _)
    by_cases hyw : y = w0; exact Or.inl (hyw ▸ mem_insert_of_mem (mem_insert_self _ _))
    by_cases hyn : y ∈ N0; exact Or.inr ⟨w0, mem_insert_of_mem (mem_insert_self _ _), (G.mem_neighborFinset w0 y).mp (mem_inter.mp hyn).1⟩
    by_cases hxy : G.Adj x y; exact Or.inr ⟨x, mem_insert_self _ _, hxy⟩
    obtain ⟨a, haK, hay⟩ := hKd y (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyw, hyC⟩, hyn⟩) hyx hxy
    exact Or.inr ⟨a, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem haK)), hay⟩
  by_cases hM5 : M0.card ≤ 5
  · obtain ⟨K, hKN, hKc, hKd⟩ := exists_cover_le_card G N0 M0 fun b hb => by
      have h1 : (G.neighborFinset b ∩ M0).card ≤ M0.card - 1 := by
        have hsub : G.neighborFinset b ∩ M0 ⊆ M0.erase b := fun x hx =>
          mem_erase.mpr ⟨((G.mem_neighborFinset b x).mp (mem_inter.mp hx).1).ne.symm, (mem_inter.mp hx).2⟩
        rw [← card_erase_of_mem hb]; exact card_le_card hsub
      have := hM0_split b hb; omega
    exact Or.inl (hwrap_star K hKN (by omega) hKd)
  · by_cases hzero : ∃ x ∈ M0, (G.neighborFinset x ∩ N0).card = 0
    · obtain ⟨x, hxM, hx0⟩ := hzero
      have hxC0 : x ∈ C0 := mem_of_mem_erase (mem_sdiff.mp hxM).1
      have hdegM : 6 ≤ (G.neighborFinset x ∩ M0).card := by have := hM0_split x hxM; omega
      have hsubM : G.neighborFinset x ∩ M0 ⊆ M0.erase x := fun y hy =>
        mem_erase.mpr ⟨((G.mem_neighborFinset x y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
      have hM_ge7 : 7 ≤ M0.card := by have := card_le_card hsubM; rw [card_erase_of_mem hxM] at this; omega
      have hD_full : ∀ (D : Finset V), D.card ≤ 5 → IsConnectedSet G D → u ∈ D → z ∈ D → w0 ∈ D → x ∈ D →
          (∀ m ∈ M0, m = x ∨ G.Adj x m ∨ ∃ d ∈ D, G.Adj d m) →
          ∃ D' : Finset V, D'.card ≤ 5 ∧ IsConnectedSet G D' ∧ u ∈ D' ∧ z ∈ D' ∧
            ∀ v ∈ C0, v ∈ D' ∨ ∃ d ∈ D', G.Adj d v := fun D hDc hDconn huD hzD hwD hxD hMdom => by
        refine ⟨D, hDc, hDconn, huD, hzD, fun v hvC0 => ?_⟩
        by_cases hvw : v = w0; exact Or.inl (hvw ▸ hwD)
        by_cases hvn : v ∈ N0; exact Or.inr ⟨w0, hwD, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hvn).1⟩
        rcases hMdom v (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hvC0⟩, hvn⟩) with rfl | hxv | ⟨d, hdD, hdv⟩
        · exact Or.inl hxD
        · exact Or.inr ⟨x, hxD, hxv⟩
        · exact Or.inr ⟨d, hdD, hdv⟩
      by_cases hM7 : M0.card = 7
      · have hx_eq : G.neighborFinset x ∩ M0 = M0.erase x := eq_of_subset_of_card_le hsubM (by rw [card_erase_of_mem hxM]; omega)
        have hdegC0_x : (G.neighborFinset x ∩ C0).card = 6 := by
          have hsub : G.neighborFinset x ∩ C0 ⊆ G.neighborFinset x ∩ M0 := fun y hy => by
            have hyC := (mem_inter.mp hy).2; have hxy := (G.mem_neighborFinset x y).mp (mem_inter.mp hy).1
            have hyw : y ≠ w0 := fun h => (mem_sdiff.mp hxM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 x).mpr (h ▸ hxy.symm), hxC0⟩)
            have hyn : y ∉ N0 := fun h => by
              have : 0 < (G.neighborFinset x ∩ N0).card := card_pos.mpr ⟨y, mem_inter.mpr ⟨(mem_inter.mp hy).1, h⟩⟩; omega
            exact mem_inter.mpr ⟨(mem_inter.mp hy).1, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyw, hyC⟩, hyn⟩⟩
          have hsub_c := card_le_card hsub; have hdeg_x := hdegC0 x hxC0; rw [hx_eq, card_erase_of_mem hxM, hM7] at hsub_c; omega
        obtain ⟨hx_u, hx_z⟩ := hadj_uz_of_6 x hxC0 hdegC0_x
        let D4 : Finset V := insert w0 {u, z, x}
        have hDconn : IsConnectedSet G D4 := by
          have h0 : IsConnectedSet G ({x} : Finset V) := ⟨⟨x, mem_singleton_self _⟩, fun a ha b hb => by
            rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact rIn_refl G _ (mem_singleton_self _)⟩
          have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self _) hx_z
          have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self _)) hx_u
          rcases hw0uz with huw | hzw
          · exact isConnectedSet_insert_of_adj G h2 (mem_insert_self _ _) huw.symm
          · exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_self _ _)) hzw.symm
        refine Or.inr (hD_full D4 (by
          dsimp only [D4]
          have c1 := card_insert_le w0 ({u, z, x} : Finset V); have c2 := card_insert_le u ({z, x} : Finset V)
          have c3 := card_insert_le z ({x} : Finset V); simp at c3; omega) hDconn
          (mem_insert_of_mem (mem_insert_self _ _))
          (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
          (mem_insert_self _ _)
          (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))) fun m hm => ?_)
        by_cases hmx : m = x; exact Or.inl hmx
        exact Or.inr (Or.inl ((G.mem_neighborFinset x m).mp (mem_inter.mp (hx_eq ▸ mem_erase.mpr ⟨hmx, hm⟩)).1))
      · have hM8 : M0.card = 8 := by omega
        have hN6 : N0.card = 6 := by omega
        obtain ⟨hw0_u, hw0_z⟩ := hadj_uz_of_6 w0 hw0 (by rw [← hN6])
        have hbase_conn : IsConnectedSet G ({u, z, w0} : Finset V) :=
          isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G
            ⟨⟨w0, mem_singleton_self _⟩, fun a ha b hb => by rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact rIn_refl G _ (mem_singleton_self _)⟩
            (mem_singleton_self _) hw0_z) (mem_insert_of_mem (mem_singleton_self _)) hw0_u
        by_cases hx_all : (G.neighborFinset x ∩ M0).card = 7
        · have hx_eq : G.neighborFinset x ∩ M0 = M0.erase x := eq_of_subset_of_card_le hsubM (by rw [card_erase_of_mem hxM]; omega)
          have hx_uz : G.Adj u x ∨ G.Adj z x := by
            by_contra hno
            have hsub : G.neighborFinset x ⊆ G.neighborFinset x ∩ M0 := fun y hy => by
              have hxy := (G.mem_neighborFinset x y).mp hy
              rcases hpart y with hyz | hyu | hy0 | hy1
              · exact absurd (hyz ▸ hxy.symm) (fun h => hno (Or.inr h))
              · exact absurd (hyu ▸ hxy.symm) (fun h => hno (Or.inl h))
              · have hyw : y ≠ w0 := fun h => (mem_sdiff.mp hxM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 x).mpr (h ▸ hxy.symm), hxC0⟩)
                have hyn : y ∉ N0 := fun h => by
                  have : 0 < (G.neighborFinset x ∩ N0).card := card_pos.mpr ⟨y, mem_inter.mpr ⟨hy, h⟩⟩; omega
                exact mem_inter.mpr ⟨hy, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyw, hy0⟩, hyn⟩⟩
              · exact absurd hxy (hno01 x hxC0 y hy1)
            have h1 := card_le_card hsub; have h2 := hrest x (fun h => hz0 (h ▸ hxC0)); rw [← G.card_neighborFinset_eq_degree] at h2; omega
          let D4 : Finset V := insert x {u, z, w0}
          have hDconn : IsConnectedSet G D4 := by
            rcases hx_uz with hux | hzx
            · exact isConnectedSet_insert_of_adj G hbase_conn (mem_insert_self _ _) hux.symm
            · exact isConnectedSet_insert_of_adj G hbase_conn (mem_insert_of_mem (mem_insert_self _ _)) hzx.symm
          refine Or.inr (hD_full D4 (by
            dsimp only [D4]
            have c1 := card_insert_le x ({u, z, w0} : Finset V); have c2 := card_insert_le u ({z, w0} : Finset V)
            have c3 := card_insert_le z ({w0} : Finset V); simp at c3; omega) hDconn
            (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
            (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
            (mem_insert_self _ _) fun m hm => ?_)
          by_cases hmx : m = x; exact Or.inl hmx
          exact Or.inr (Or.inl ((G.mem_neighborFinset x m).mp (mem_inter.mp (hx_eq ▸ mem_erase.mpr ⟨hmx, hm⟩)).1))
        · have hx6 : (G.neighborFinset x ∩ M0).card = 6 := by have := card_le_card hsubM; rw [card_erase_of_mem hxM] at this; omega
          have hdegC0_x : (G.neighborFinset x ∩ C0).card = 6 := by
            have hsub : G.neighborFinset x ∩ C0 ⊆ G.neighborFinset x ∩ M0 := fun y hy => by
              have hyC := (mem_inter.mp hy).2; have hxy := (G.mem_neighborFinset x y).mp (mem_inter.mp hy).1
              have hyw : y ≠ w0 := fun h => (mem_sdiff.mp hxM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 x).mpr (h ▸ hxy.symm), hxC0⟩)
              have hyn : y ∉ N0 := fun h => by
                have : 0 < (G.neighborFinset x ∩ N0).card := card_pos.mpr ⟨y, mem_inter.mpr ⟨(mem_inter.mp hy).1, h⟩⟩; omega
              exact mem_inter.mpr ⟨(mem_inter.mp hy).1, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyw, hyC⟩, hyn⟩⟩
            have := card_le_card hsub; have := hdegC0 x hxC0; omega
          obtain ⟨hx_u, hx_z⟩ := hadj_uz_of_6 x hxC0 hdegC0_x
          have hmiss1 : (M0.erase x \ G.neighborFinset x).card = 1 := by
            rw [card_sdiff, inter_comm, show M0.erase x ∩ G.neighborFinset x = G.neighborFinset x ∩ M0 by
              ext y; simp [mem_inter, mem_erase, and_comm], card_erase_of_mem hxM]; omega
          obtain ⟨m0, hm0_mem⟩ := card_pos.mp (by omega : 0 < (M0.erase x \ G.neighborFinset x).card)
          have hm0_eq : M0.erase x \ G.neighborFinset x = {m0} := eq_singleton_iff_unique_mem.mpr ⟨hm0_mem, fun y hy => by
            by_contra hne; have h2 := card_le_card (insert_subset hy (singleton_subset_iff.mpr hm0_mem)); rw [card_pair hne] at h2; omega⟩
          have hm0M : m0 ∈ M0 := mem_of_mem_erase (mem_sdiff.mp hm0_mem).1
          by_cases hm0N0 : 1 ≤ (G.neighborFinset m0 ∩ N0).card
          · obtain ⟨a0, ha0⟩ := card_pos.mp hm0N0
            have ha0N : a0 ∈ N0 := (mem_inter.mp ha0).2
            have ha0m0 : G.Adj a0 m0 := ((G.mem_neighborFinset m0 a0).mp (mem_inter.mp ha0).1).symm
            have hw0a0 : G.Adj w0 a0 := (G.mem_neighborFinset w0 a0).mp (mem_inter.mp ha0N).1
            have hDconn : IsConnectedSet G ({a0, x, u, z, w0} : Finset V) :=
              isConnectedSet_insert_of_adj G
                (isConnectedSet_insert_of_adj G hbase_conn (mem_insert_self _ _) hx_u.symm)
                (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))) hw0a0.symm
            refine Or.inr (hD_full {a0, x, u, z, w0} (by
              have c1 := card_insert_le a0 ({x, u, z, w0} : Finset V); have c2 := card_insert_le x ({u, z, w0} : Finset V)
              have c3 := card_insert_le u ({z, w0} : Finset V); have c4 := card_insert_le z ({w0} : Finset V); simp at c4; omega)
              hDconn (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
              (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
              (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))
              (mem_insert_of_mem (mem_insert_self _ _)) fun m hm => ?_)
            by_cases hmx : m = x; exact Or.inl hmx
            by_cases hxm : G.Adj x m; exact Or.inr (Or.inl hxm)
            have hm_sdiff : m ∈ M0.erase x \ G.neighborFinset x :=
              mem_sdiff.mpr ⟨mem_erase.mpr ⟨hmx, hm⟩, fun h => hxm ((G.mem_neighborFinset x m).mp h)⟩
            rw [hm0_eq, mem_singleton] at hm_sdiff
            exact Or.inr (Or.inr ⟨a0, mem_insert_self _ _, hm_sdiff ▸ ha0m0⟩)
          · have hm0N0_0 : (G.neighborFinset m0 ∩ N0).card = 0 := by omega
            have hm0_le6 : (G.neighborFinset m0 ∩ M0).card ≤ 6 := by
              have hsub : G.neighborFinset m0 ∩ M0 ⊆ (M0.erase x).erase m0 := fun y hy => by
                have hyM := (mem_inter.mp hy).2; have hmy := (G.mem_neighborFinset m0 y).mp (mem_inter.mp hy).1
                have hyx : y ≠ x := fun h => (mem_sdiff.mp hm0_mem).2 ((G.mem_neighborFinset x m0).mpr (h ▸ hmy.symm))
                exact mem_erase.mpr ⟨hmy.ne.symm, mem_erase.mpr ⟨hyx, hyM⟩⟩
              have h1 := card_le_card hsub
              rw [card_erase_of_mem (mem_sdiff.mp hm0_mem).1, card_erase_of_mem hxM] at h1; omega
            have hm0_split := hM0_split m0 hm0M
            have hm0C0 : m0 ∈ C0 := mem_of_mem_erase (mem_sdiff.mp hm0M).1
            have hm0w0 : ¬ G.Adj m0 w0 := fun h => (mem_sdiff.mp hm0M).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 m0).mpr h.symm, hm0C0⟩)
            have hsub_C0 : G.neighborFinset m0 ∩ C0 ⊆ (G.neighborFinset m0 ∩ N0) ∪ (G.neighborFinset m0 ∩ M0) := fun y hy => by
              have hyN := (mem_inter.mp hy).1; have hyC := (mem_inter.mp hy).2
              by_cases hyN0 : y ∈ N0
              · exact mem_union_left _ (mem_inter.mpr ⟨hyN, hyN0⟩)
              · exact mem_union_right _ (mem_inter.mpr ⟨hyN, mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hm0w0 (h ▸ (G.mem_neighborFinset m0 y).mp hyN), hyC⟩, hyN0⟩⟩)
            have hle_C0 := (card_le_card hsub_C0).trans (card_union_le _ _)
            have hm0_C0 : (G.neighborFinset m0 ∩ C0).card = 6 := by
              have h1 := hdegC0 m0 hm0C0; omega
            obtain ⟨hm0_u, hm0_z⟩ := hadj_uz_of_6 m0 hm0C0 hm0_C0
            have hDconn : IsConnectedSet G ({m0, x, u, z, w0} : Finset V) :=
              isConnectedSet_insert_of_adj G
                (isConnectedSet_insert_of_adj G hbase_conn (mem_insert_self _ _) hx_u.symm)
                (mem_insert_of_mem (mem_insert_self _ _)) hm0_u.symm
            refine Or.inr (hD_full {m0, x, u, z, w0} (by
              have c1 := card_insert_le m0 ({x, u, z, w0} : Finset V); have c2 := card_insert_le x ({u, z, w0} : Finset V)
              have c3 := card_insert_le u ({z, w0} : Finset V); have c4 := card_insert_le z ({w0} : Finset V); simp at c4; omega)
              hDconn (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
              (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
              (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))
              (mem_insert_of_mem (mem_insert_self _ _)) fun m hm => ?_)
            by_cases hmx : m = x; exact Or.inl hmx
            by_cases hxm : G.Adj x m; exact Or.inr (Or.inl hxm)
            have hm_sdiff : m ∈ M0.erase x \ G.neighborFinset x :=
              mem_sdiff.mpr ⟨mem_erase.mpr ⟨hmx, hm⟩, fun h => hxm ((G.mem_neighborFinset x m).mp h)⟩
            rw [hm0_eq, mem_singleton] at hm_sdiff
            exact Or.inr (Or.inr ⟨u, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), hm_sdiff ▸ hm0_u⟩)
    · push Not at hzero
      have hall_pos : ∀ b ∈ M0, 1 ≤ (G.neighborFinset b ∩ N0).card := fun b hb => Nat.pos_of_ne_zero (hzero b hb)
      by_cases hex : ∃ x ∈ M0, M0.card ≤ (G.neighborFinset x ∩ M0).card + 4
      · obtain ⟨x, hxM, hxd⟩ := hex
        obtain ⟨v, hv⟩ := card_pos.mp (hall_pos x hxM)
        let U := (M0.erase x).filter (fun b => ¬ G.Adj x b)
        have hUc : U.card ≤ 3 := by
          have h1 : (M0.erase x).filter (fun b => G.Adj x b) = G.neighborFinset x ∩ M0 := by
            ext b; simp only [mem_filter, mem_erase, mem_inter, G.mem_neighborFinset]
            exact ⟨fun ⟨⟨_, hbM⟩, hxb⟩ => ⟨hxb, hbM⟩, fun ⟨hxb, hbM⟩ => ⟨⟨hxb.ne.symm, hbM⟩, hxb⟩⟩
          have h2 : U.card + ((M0.erase x).filter (fun b => G.Adj x b)).card = (M0.erase x).card := by
            dsimp only [U]; rw [add_comm, card_filter_add_card_filter_not]
          rw [h1, card_erase_of_mem hxM] at h2; omega
        obtain ⟨K, hKN, hKc, hKd⟩ := exists_cover_le_card G N0 U
          (fun b hb => hall_pos b (mem_of_mem_erase (mem_filter.mp hb).1))
        exact Or.inl (hwrap_x x v K hxM (mem_inter.mp hv).2 ((G.mem_neighborFinset x v).mp (mem_inter.mp hv).1).symm
          hKN (by omega) fun b hb hbx hno => hKd b (mem_filter.mpr ⟨mem_erase.mpr ⟨hbx, hb⟩, hno⟩))
      · push Not at hex
        have hd_hi : ∀ b ∈ M0, 11 - M0.card ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by
          have h1 := hM0_split b hb; have h2 := hex b hb; omega
        have hM_cases : M0.card = 6 ∨ M0.card = 7 ∨ M0.card = 8 := by omega
        rcases hM_cases with h6 | h7 | h8
        · obtain ⟨a1, ha1N, ha1hit⟩ := exists_hit_ge G N0 M0 (d := 5) (t := 2) (fun b hb => by have := hd_hi b hb; omega) (by omega)
          let R := M0.filter (fun b => ¬ G.Adj a1 b)
          have hRc : R.card ≤ 3 := by
            have h1 : R.card + (G.neighborFinset a1 ∩ M0).card = M0.card := by
              have heq : G.neighborFinset a1 ∩ M0 = M0.filter (fun b => G.Adj a1 b) := by
                ext b; simp [mem_inter, mem_filter, G.mem_neighborFinset, and_comm]
              rw [heq]; dsimp only [R]; rw [add_comm, card_filter_add_card_filter_not]
            omega
          obtain ⟨K, hKN, hKc, hKd⟩ := exists_cover_le_card G N0 R (fun b hb => hall_pos b (mem_filter.mp hb).1)
          exact Or.inl (hwrap_star (insert a1 K) (insert_subset ha1N hKN) (by have := card_insert_le a1 K; omega) fun b hb => by
            by_cases hab : G.Adj a1 b; exact ⟨a1, mem_insert_self _ _, hab⟩
            obtain ⟨a', ha'K, ha'b⟩ := hKd b (mem_filter.mpr ⟨hb, hab⟩); exact ⟨a', mem_insert_of_mem ha'K, ha'b⟩)
        · obtain ⟨a1, ha1N, ha1hit⟩ := exists_hit_ge G N0 M0 (d := 4) (t := 3) (fun b hb => by have := hd_hi b hb; omega) (by omega)
          let R := M0.filter (fun b => ¬ G.Adj a1 b)
          have hRc : R.card ≤ 3 := by
            have h1 : R.card + (G.neighborFinset a1 ∩ M0).card = M0.card := by
              have heq : G.neighborFinset a1 ∩ M0 = M0.filter (fun b => G.Adj a1 b) := by
                ext b; simp [mem_inter, mem_filter, G.mem_neighborFinset, and_comm]
              rw [heq]; dsimp only [R]; rw [add_comm, card_filter_add_card_filter_not]
            omega
          obtain ⟨K, hKN, hKc, hKd⟩ := exists_cover_le_card G N0 R (fun b hb => hall_pos b (mem_filter.mp hb).1)
          exact Or.inl (hwrap_star (insert a1 K) (insert_subset ha1N hKN) (by have := card_insert_le a1 K; omega) fun b hb => by
            by_cases hab : G.Adj a1 b; exact ⟨a1, mem_insert_self _ _, hab⟩
            obtain ⟨a', ha'K, ha'b⟩ := hKd b (mem_filter.mpr ⟨hb, hab⟩); exact ⟨a', mem_insert_of_mem ha'K, ha'b⟩)
        · have hN6 : N0.card = 6 := by omega
          have hsum_lt : ∑ b ∈ M0, ((N0 \ G.neighborFinset b).powersetCard 3).card < (N0.powersetCard 3).card := by
            have hle1 : ∀ b ∈ M0, (N0 \ G.neighborFinset b).card ≤ 3 := fun b hb => by
              have h1 := hd_hi b hb
              have h2 : (N0 \ G.neighborFinset b).card = N0.card - (G.neighborFinset b ∩ N0).card := by
                rw [card_sdiff, inter_comm]
              omega
            calc ∑ b ∈ M0, ((N0 \ G.neighborFinset b).powersetCard 3).card
                = ∑ b ∈ M0, Nat.choose (N0 \ G.neighborFinset b).card 3 := sum_congr rfl fun b _ => card_powersetCard 3 _
              _ ≤ ∑ _b ∈ M0, Nat.choose 3 3 := sum_le_sum fun b hb => Nat.choose_le_choose 3 (hle1 b hb)
              _ = 8 := by simp [h8]
              _ < 20 := by decide
              _ = Nat.choose 6 3 := by decide
              _ = (N0.powersetCard 3).card := by rw [card_powersetCard, hN6]
          obtain ⟨U, hUmem, hUlt⟩ := exists_lt_miss_powersetCard_ld G N0 M0 3 1 (by rw [one_mul]; exact hsum_lt)
          obtain ⟨hUN, hU3⟩ := mem_powersetCard.mp hUmem
          exact Or.inl (hwrap_star U hUN (by omega) fun b hb => by
            by_contra hno
            have hmem : b ∈ M0.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v) :=
              mem_filter.mpr ⟨hb, fun w hw hwb => hno ⟨w, hw, hwb⟩⟩
            have hpos := card_pos.mpr ⟨b, hmem⟩; omega)

private lemma k1_split_2s_sub2_resolve (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) {s : ℕ} (hs : s = 7 ∨ s = 8 ∨ s = 9)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (C0 C1 : Finset V) (hz0 : z ∉ C0) (hu0 : u ∉ C0)
    (hpart : ∀ v : V, v = z ∨ v = u ∨ v ∈ C0 ∨ v ∈ C1)
    (hno01 : ∀ a ∈ C0, ∀ b ∈ C1, ¬ G.Adj a b)
    (hC0_eq : C0.card = 2 * s - 2)
    (hdegC0 : ∀ v ∈ C0, s - 2 ≤ (G.neighborFinset v ∩ C0).card)
    (w0 x : V) (hw0 : w0 ∈ C0) (hx : x ∈ C0)
    (hxdom : ∀ v ∈ C0, v = w0 ∨ G.Adj w0 v ∨ v = x ∨ G.Adj x v) :
    (∃ D0 ⊆ C0, w0 ∈ D0 ∧ D0.card ≤ 3 ∧ IsConnectedSet G D0 ∧
        ∀ v ∈ C0, v ∈ D0 ∨ ∃ d ∈ D0, G.Adj d v) ∨
    (∃ D : Finset V, D.card ≤ 4 ∧ IsConnectedSet G D ∧ u ∈ D ∧ z ∈ D ∧
        ∀ v ∈ C0, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) := by
  by_cases hwx : w0 = x
  · refine Or.inl ⟨{w0}, singleton_subset_iff.mpr hw0, mem_singleton_self _, by simp,
      ⟨⟨w0, mem_singleton_self _⟩, fun a ha b hb => by rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact rIn_refl G _ (mem_singleton_self _)⟩,
      fun v hv => ?_⟩
    rcases hxdom v hv with rfl | h2 | rfl | h4
    · exact Or.inl (mem_singleton_self _)
    · exact Or.inr ⟨w0, mem_singleton_self _, h2⟩
    · exact Or.inl (hwx ▸ mem_singleton_self _)
    · exact Or.inr ⟨w0, mem_singleton_self _, hwx ▸ h4⟩
  · by_cases hadj : G.Adj w0 x
    · refine Or.inl ⟨{w0, x}, insert_subset hw0 (singleton_subset_iff.mpr hx), mem_insert_self _ _,
        card_insert_le _ _ |>.trans (by simp),
        isConnectedSet_insert_of_adj G ⟨⟨x, mem_singleton_self _⟩, fun a ha b hb => by
          rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact rIn_refl G _ (mem_singleton_self _)⟩ (mem_singleton_self _) hadj,
        fun v hv => ?_⟩
      rcases hxdom v hv with rfl | h2 | rfl | h4
      · exact Or.inl (mem_insert_self _ _)
      · exact Or.inr ⟨w0, mem_insert_self _ _, h2⟩
      · exact Or.inl (mem_insert_of_mem (mem_singleton_self _))
      · exact Or.inr ⟨x, mem_insert_of_mem (mem_singleton_self _), h4⟩
    · by_cases hmid : ∃ y ∈ C0, G.Adj w0 y ∧ G.Adj y x
      · obtain ⟨y, hyC0, hwy, hyx⟩ := hmid
        have hconn : IsConnectedSet G ({w0, y, x} : Finset V) :=
          isConnectedSet_insert_of_adj G
            (isConnectedSet_insert_of_adj G ⟨⟨x, mem_singleton_self _⟩, fun a ha b hb => by
              rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact rIn_refl G _ (mem_singleton_self _)⟩ (mem_singleton_self _) hyx)
            (mem_insert_self _ _) hwy
        refine Or.inl ⟨{w0, y, x}, insert_subset hw0 (insert_subset hyC0 (singleton_subset_iff.mpr hx)),
          mem_insert_self _ _, by have c1 := card_insert_le w0 ({y, x} : Finset V); have c2 := card_insert_le y ({x} : Finset V); simp at c2; omega,
          hconn, fun v hv => ?_⟩
        rcases hxdom v hv with rfl | h2 | rfl | h4
        · exact Or.inl (mem_insert_self _ _)
        · exact Or.inr ⟨w0, mem_insert_self _ _, h2⟩
        · exact Or.inl (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
        · exact Or.inr ⟨x, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), h4⟩
      · push Not at hmid
        let Nw := G.neighborFinset w0 ∩ C0
        let Nx := G.neighborFinset x ∩ C0
        have hdj : Disjoint Nw Nx := Finset.disjoint_left.mpr fun y h1 h2 =>
          hmid y (mem_inter.mp h1).2 ((G.mem_neighborFinset w0 y).mp (mem_inter.mp h1).1)
            ((G.mem_neighborFinset x y).mp (mem_inter.mp h2).1).symm
        have hsub : Nw ∪ Nx ⊆ (C0.erase w0).erase x := union_subset
          (fun y hy => mem_erase.mpr ⟨fun h => hadj (h ▸ (G.mem_neighborFinset w0 y).mp (mem_inter.mp hy).1),
            mem_erase.mpr ⟨((G.mem_neighborFinset w0 y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩⟩)
          (fun y hy => mem_erase.mpr ⟨((G.mem_neighborFinset x y).mp (mem_inter.mp hy).1).ne.symm,
            mem_erase.mpr ⟨fun h => hadj (h ▸ (G.mem_neighborFinset x y).mp (mem_inter.mp hy).1).symm, (mem_inter.mp hy).2⟩⟩)
        have hcr : ((C0.erase w0).erase x).card = 2 * s - 4 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hwx, hx⟩), card_erase_of_mem hw0, hC0_eq]; omega
        have hNw_le : Nw.card = s - 2 := by
          have hsub_c := card_le_card hsub; rw [card_union_of_disjoint hdj, hcr] at hsub_c
          have hw0_deg : s - 2 ≤ Nw.card := hdegC0 w0 hw0; have hx_deg : s - 2 ≤ Nx.card := hdegC0 x hx
          have hs2 : 2 ≤ s := by rcases hs with rfl | rfl | rfl <;> omega
          omega
        have hNx_le : Nx.card = s - 2 := by
          have hsub_c := card_le_card hsub; rw [card_union_of_disjoint hdj, hcr] at hsub_c
          have hw0_deg : s - 2 ≤ Nw.card := hdegC0 w0 hw0; have hx_deg : s - 2 ≤ Nx.card := hdegC0 x hx
          have hs2 : 2 ≤ s := by rcases hs with rfl | rfl | rfl <;> omega
          omega
        have hadj_uz : ∀ v ∈ C0, (G.neighborFinset v ∩ C0).card = s - 2 → G.Adj u v ∧ G.Adj z v := fun v hv hs2 => by
          have hdeg := hrest v (fun h => hz0 (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg
          have hsubv : G.neighborFinset v ⊆ insert u (insert z (G.neighborFinset v ∩ C0)) := fun y hy => by
            rcases hpart y with hyz | hyu | hy0 | hy1
            · exact hyz ▸ mem_insert_of_mem (mem_insert_self _ _)
            · exact hyu ▸ mem_insert_self _ _
            · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hy, hy0⟩))
            · exact absurd ((G.mem_neighborFinset v y).mp hy) (hno01 v hv y hy1)
          have hcv : (insert u (insert z (G.neighborFinset v ∩ C0))).card ≤ s := by
            have c1 := card_insert_le u (insert z (G.neighborFinset v ∩ C0))
            have c2 := card_insert_le z (G.neighborFinset v ∩ C0); omega
          have heq : G.neighborFinset v = insert u (insert z (G.neighborFinset v ∩ C0)) := eq_of_subset_of_card_le hsubv (by omega)
          exact ⟨((G.mem_neighborFinset v u).mp (heq ▸ mem_insert_self _ _)).symm,
                 ((G.mem_neighborFinset v z).mp (heq ▸ mem_insert_of_mem (mem_insert_self _ _))).symm⟩
        obtain ⟨hwu, hwz⟩ := hadj_uz w0 hw0 hNw_le
        obtain ⟨hxu, hxz⟩ := hadj_uz x hx hNx_le
        let D4 : Finset V := {u, w0, z, x}
        have hconn : IsConnectedSet G D4 :=
          isConnectedSet_insert_of_adj G
            (isConnectedSet_insert_of_adj G
              (isConnectedSet_insert_of_adj G ⟨⟨x, mem_singleton_self _⟩, fun a ha b hb => by
                rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact rIn_refl G _ (mem_singleton_self _)⟩ (mem_singleton_self _) hxz)
              (mem_insert_self _ _) hwz.symm)
            (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) hxu
        refine Or.inr ⟨D4, by
          dsimp only [D4]
          have c1 := card_insert_le u ({w0, z, x} : Finset V); have c2 := card_insert_le w0 ({z, x} : Finset V)
          have c3 := card_insert_le z ({x} : Finset V); simp at c3; omega,
          hconn, mem_insert_self _ _, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), fun v hv => ?_⟩
        rcases hxdom v hv with rfl | h2 | rfl | h4
        · exact Or.inl (mem_insert_of_mem (mem_insert_self _ _))
        · exact Or.inr ⟨w0, mem_insert_of_mem (mem_insert_self _ _), h2⟩
        · exact Or.inl (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
        · exact Or.inr ⟨x, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))), h4⟩

private lemma k1_split_2s_noz_resolve (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) {s : ℕ} (hs1 : 1 ≤ s)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (C0 C1 : Finset V) (hz0 : z ∉ C0) (hu0 : u ∉ C0)
    (hpart : ∀ v : V, v = z ∨ v = u ∨ v ∈ C0 ∨ v ∈ C1)
    (hno01 : ∀ a ∈ C0, ∀ b ∈ C1, ¬ G.Adj a b)
    (hz_no_C0 : ∀ v ∈ C0, ¬ G.Adj z v)
    (hC0_eq : C0.card = 2 * s)
    (hdegC0 : ∀ v ∈ C0, s - 1 ≤ (G.neighborFinset v ∩ C0).card)
    (w0 x : V) (hw0 : w0 ∈ C0) (hx : x ∈ C0)
    (hxdom : ∀ v ∈ C0, v = w0 ∨ G.Adj w0 v ∨ v = x ∨ G.Adj x v) :
    (∃ D0 ⊆ C0, w0 ∈ D0 ∧ D0.card ≤ 3 ∧ IsConnectedSet G D0 ∧
        ∀ v ∈ C0, v ∈ D0 ∨ ∃ d ∈ D0, G.Adj d v) ∨
    (∃ D : Finset V, D.card ≤ 3 ∧ IsConnectedSet G D ∧ u ∈ D ∧
        ∀ v ∈ C0, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) := by
  by_cases hwx : w0 = x
  · refine Or.inl ⟨{w0}, singleton_subset_iff.mpr hw0, mem_singleton_self _, by simp,
      ⟨⟨w0, mem_singleton_self _⟩, fun a ha b hb => by rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact rIn_refl G _ (mem_singleton_self _)⟩,
      fun v hv => ?_⟩
    rcases hxdom v hv with rfl | h2 | rfl | h4
    · exact Or.inl (mem_singleton_self _)
    · exact Or.inr ⟨w0, mem_singleton_self _, h2⟩
    · exact Or.inl (hwx ▸ mem_singleton_self _)
    · exact Or.inr ⟨w0, mem_singleton_self _, hwx ▸ h4⟩
  · by_cases hadj : G.Adj w0 x
    · refine Or.inl ⟨{w0, x}, insert_subset hw0 (singleton_subset_iff.mpr hx), mem_insert_self _ _,
        card_insert_le _ _ |>.trans (by simp),
        isConnectedSet_insert_of_adj G ⟨⟨x, mem_singleton_self _⟩, fun a ha b hb => by
          rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact rIn_refl G _ (mem_singleton_self _)⟩ (mem_singleton_self _) hadj,
        fun v hv => ?_⟩
      rcases hxdom v hv with rfl | h2 | rfl | h4
      · exact Or.inl (mem_insert_self _ _)
      · exact Or.inr ⟨w0, mem_insert_self _ _, h2⟩
      · exact Or.inl (mem_insert_of_mem (mem_singleton_self _))
      · exact Or.inr ⟨x, mem_insert_of_mem (mem_singleton_self _), h4⟩
    · by_cases hmid : ∃ y ∈ C0, G.Adj w0 y ∧ G.Adj y x
      · obtain ⟨y, hyC0, hwy, hyx⟩ := hmid
        have hconn : IsConnectedSet G ({w0, y, x} : Finset V) :=
          isConnectedSet_insert_of_adj G
            (isConnectedSet_insert_of_adj G ⟨⟨x, mem_singleton_self _⟩, fun a ha b hb => by
              rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact rIn_refl G _ (mem_singleton_self _)⟩ (mem_singleton_self _) hyx)
            (mem_insert_self _ _) hwy
        refine Or.inl ⟨{w0, y, x}, insert_subset hw0 (insert_subset hyC0 (singleton_subset_iff.mpr hx)),
          mem_insert_self _ _, by have c1 := card_insert_le w0 ({y, x} : Finset V); have c2 := card_insert_le y ({x} : Finset V); simp at c2; omega,
          hconn, fun v hv => ?_⟩
        rcases hxdom v hv with rfl | h2 | rfl | h4
        · exact Or.inl (mem_insert_self _ _)
        · exact Or.inr ⟨w0, mem_insert_self _ _, h2⟩
        · exact Or.inl (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
        · exact Or.inr ⟨x, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), h4⟩
      · push Not at hmid
        let Nw := G.neighborFinset w0 ∩ C0
        let Nx := G.neighborFinset x ∩ C0
        have hdj : Disjoint Nw Nx := Finset.disjoint_left.mpr fun y h1 h2 =>
          hmid y (mem_inter.mp h1).2 ((G.mem_neighborFinset w0 y).mp (mem_inter.mp h1).1)
            ((G.mem_neighborFinset x y).mp (mem_inter.mp h2).1).symm
        have hsub : Nw ∪ Nx ⊆ (C0.erase w0).erase x := union_subset
          (fun y hy => mem_erase.mpr ⟨fun h => hadj (h ▸ (G.mem_neighborFinset w0 y).mp (mem_inter.mp hy).1),
            mem_erase.mpr ⟨((G.mem_neighborFinset w0 y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩⟩)
          (fun y hy => mem_erase.mpr ⟨((G.mem_neighborFinset x y).mp (mem_inter.mp hy).1).ne.symm,
            mem_erase.mpr ⟨fun h => hadj (h ▸ (G.mem_neighborFinset x y).mp (mem_inter.mp hy).1).symm, (mem_inter.mp hy).2⟩⟩)
        have hcr : ((C0.erase w0).erase x).card = 2 * s - 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hwx, hx⟩), card_erase_of_mem hw0, hC0_eq]; omega
        have hNw_le : Nw.card = s - 1 := by
          have hsub_c := card_le_card hsub; rw [card_union_of_disjoint hdj, hcr] at hsub_c
          have hw0_deg : s - 1 ≤ Nw.card := hdegC0 w0 hw0; have hx_deg : s - 1 ≤ Nx.card := hdegC0 x hx; omega
        have hNx_le : Nx.card = s - 1 := by
          have hsub_c := card_le_card hsub; rw [card_union_of_disjoint hdj, hcr] at hsub_c
          have hw0_deg : s - 1 ≤ Nw.card := hdegC0 w0 hw0; have hx_deg : s - 1 ≤ Nx.card := hdegC0 x hx; omega
        have hadj_u : ∀ v ∈ C0, (G.neighborFinset v ∩ C0).card = s - 1 → G.Adj u v := fun v hv hs1_eq => by
          have hdeg := hrest v (fun h => hz0 (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg
          have hsubv : G.neighborFinset v ⊆ insert u (G.neighborFinset v ∩ C0) := fun y hy => by
            rcases hpart y with hyz | hyu | hy0 | hy1
            · exact absurd (hyz ▸ (G.mem_neighborFinset v y).mp hy).symm (hz_no_C0 v hv)
            · exact hyu ▸ mem_insert_self _ _
            · exact mem_insert_of_mem (mem_inter.mpr ⟨hy, hy0⟩)
            · exact absurd ((G.mem_neighborFinset v y).mp hy) (hno01 v hv y hy1)
          have hcv : (insert u (G.neighborFinset v ∩ C0)).card ≤ s := by
            have c1 := card_insert_le u (G.neighborFinset v ∩ C0); omega
          have heq : G.neighborFinset v = insert u (G.neighborFinset v ∩ C0) := eq_of_subset_of_card_le hsubv (by omega)
          exact ((G.mem_neighborFinset v u).mp (heq ▸ mem_insert_self _ _)).symm
        have hwu : G.Adj u w0 := hadj_u w0 hw0 hNw_le
        have hxu : G.Adj u x := hadj_u x hx hNx_le
        have hconn : IsConnectedSet G ({w0, u, x} : Finset V) :=
          isConnectedSet_insert_of_adj G
            (isConnectedSet_insert_of_adj G ⟨⟨x, mem_singleton_self _⟩, fun a ha b hb => by
              rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact rIn_refl G _ (mem_singleton_self _)⟩ (mem_singleton_self _) hxu)
            (mem_insert_self _ _) hwu.symm
        refine Or.inr ⟨{w0, u, x}, by
          have c1 := card_insert_le w0 ({u, x} : Finset V); have c2 := card_insert_le u ({x} : Finset V); simp at c2; omega,
          hconn, mem_insert_of_mem (mem_insert_self _ _), fun v hv => ?_⟩
        rcases hxdom v hv with rfl | h2 | rfl | h4
        · exact Or.inl (mem_insert_self _ _)
        · exact Or.inr ⟨w0, mem_insert_self _ _, h2⟩
        · exact Or.inl (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
        · exact Or.inr ⟨x, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), h4⟩

private lemma k1_7_7_ore_close [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : u ≠ z)
    (hn : Fintype.card V = 21) (hrest : ∀ v : V, v ≠ z → 7 ≤ G.degree v)
    (hLs : Ls G < 14)
    (C0 C1 : Finset V) (hz0 : z ∉ C0) (hz1 : z ∉ C1) (hu0 : u ∉ C0) (hu1 : u ∉ C1)
    (hdisj : Disjoint C0 C1) (hpart : ∀ v : V, v = z ∨ v = u ∨ v ∈ C0 ∨ v ∈ C1)
    (hno01 : ∀ a ∈ C0, ∀ b ∈ C1, ¬ G.Adj a b)
    (hC0_10 : C0.card = 10) (hC1_9 : C1.card = 9)
    (hdegC0 : ∀ v ∈ C0, 5 ≤ (G.neighborFinset v ∩ C0).card)
    (hdegC1 : ∀ v ∈ C1, 5 ≤ (G.neighborFinset v ∩ C1).card) :
    IsTraceable G := by
  have hcard_sum : C0.card + C1.card + 2 = Fintype.card V := by omega
  have hfinish : ∀ D : Finset V, D.card ≤ 7 → IsConnectedSet G D → IsDomSet G D → False := fun D hDc hDconn hdom => by
    have hls := ls_ge_of_cds G D hDconn hdom
    have h14 : (14 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by exact_mod_cast (show 14 ≤ Fintype.card V - D.card by omega)
    linarith
  have hdeg5_adj : ∀ (Ca Cb : Finset V), z ∉ Ca → u ∉ Ca →
      (∀ w : V, w = z ∨ w = u ∨ w ∈ Ca ∨ w ∈ Cb) → (∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b) →
      ∀ v ∈ Ca, (G.neighborFinset v ∩ Ca).card = 5 → G.Adj u v ∧ G.Adj z v := by
    intro Ca Cb hza hua hpt hnoab v hv h5
    have hdeg := hrest v (fun h => hza (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hsub : G.neighborFinset v ⊆ insert u (insert z (G.neighborFinset v ∩ Ca)) := fun y hy => by
      rcases hpt y with rfl | rfl | hy0 | hy1
      · exact mem_insert_of_mem (mem_insert_self _ _)
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hy, hy0⟩))
      · exact absurd ((G.mem_neighborFinset v y).mp hy) (hnoab v hv y hy1)
    have hcr : (insert u (insert z (G.neighborFinset v ∩ Ca))).card ≤ 7 := by
      have c1 := card_insert_le u (insert z (G.neighborFinset v ∩ Ca))
      have c2 := card_insert_le z (G.neighborFinset v ∩ Ca); omega
    have heq : G.neighborFinset v = insert u (insert z (G.neighborFinset v ∩ Ca)) := eq_of_subset_of_card_le hsub (by omega)
    exact ⟨((G.mem_neighborFinset v u).mp (heq ▸ mem_insert_self _ _)).symm,
           ((G.mem_neighborFinset v z).mp (heq ▸ mem_insert_of_mem (mem_insert_self _ _))).symm⟩
  by_cases hore0 : ∀ x ∈ C0, ∀ y ∈ C0, x ≠ y → ¬ G.Adj x y →
      C0.card + 1 ≤ (G.neighborFinset x ∩ C0).card + (G.neighborFinset y ∩ C0).card
  swap
  · exfalso; push Not at hore0
    obtain ⟨x, hx0, y, hy0, _, _, hlt⟩ := hore0
    have hdeg5 : (G.neighborFinset x ∩ C0).card = 5 := by have := hdegC0 x hx0; have := hdegC0 y hy0; omega
    obtain ⟨hxu, hxz⟩ := hdeg5_adj C0 C1 hz0 hu0 hpart hno01 x hx0 hdeg5
    obtain ⟨D0, _, hxD0, hD0c, hD0conn, hD0dom⟩ := (conn_dom_of_deg5 G C0 x hx0 hdegC0).2.1 (by omega)
    obtain ⟨w1, hw1, y1, hy1Not, hwy1⟩ := exists_edge_leaving_k1 G hConn C1 (card_pos.mp (by omega))
      ⟨z, mem_sdiff.mpr ⟨mem_univ z, hz1⟩⟩
    have hw1uz : G.Adj u w1 ∨ G.Adj z w1 := by
      rcases hpart y1 with rfl | rfl | hy0' | hy1'
      · exact Or.inr hwy1.symm
      · exact Or.inl hwy1.symm
      · exact absurd hwy1.symm (hno01 y1 hy0' w1 hw1)
      · exact absurd hy1' hy1Not
    let hub : V := if G.Adj u w1 then u else z
    have hhub_w1 : G.Adj hub w1 := by dsimp only [hub]; split_ifs with h; exact h; exact hw1uz.resolve_left h
    have hhub_x : G.Adj hub x := by dsimp only [hub]; split_ifs; exact hxu; exact hxz
    obtain ⟨D1, _, hw1D1, hD1c, hD1conn, hD1dom⟩ := (conn_dom_of_deg5 G C1 w1 hw1 hdegC1).2.1 (by omega)
    let D := insert hub D0 ∪ D1
    have hDc : D.card ≤ 7 := by
      dsimp only [D]; have c1 := card_union_le (insert hub D0) D1; have c2 := card_insert_le hub D0; omega
    have hDconn : IsConnectedSet G D := by
      have hA := isConnectedSet_insert_of_adj G hD0conn hxD0 hhub_x
      refine ⟨⟨hub, mem_union_left _ (mem_insert_self _ _)⟩, fun a ha b hb => ?_⟩
      have hAB : ReachIn G D hub w1 := ⟨Walk.cons hhub_w1 Walk.nil, fun w hw => by
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl; exact mem_union_left _ (mem_insert_self _ _); exact mem_union_right _ hw1D1⟩
      have hA_in : ∀ p ∈ insert hub D0, ReachIn G D p hub := fun p hp =>
        reachIn_mono subset_union_left (hA.2 p hp hub (mem_insert_self _ _))
      have hB_in : ∀ q ∈ D1, ReachIn G D w1 q := fun q hq =>
        reachIn_mono subset_union_right (hD1conn.2 w1 hw1D1 q hq)
      rcases mem_union.mp ha with haA | haB <;> rcases mem_union.mp hb with hbA | hbB
      · exact reachIn_mono subset_union_left (hA.2 a haA b hbA)
      · exact reachIn_trans (reachIn_trans (hA_in a haA) hAB) (hB_in b hbB)
      · exact reachIn_trans (reachIn_trans (reachIn_symm (hB_in a haB)) (reachIn_symm hAB)) (reachIn_symm (hA_in b hbA))
      · exact reachIn_mono subset_union_right (hD1conn.2 a haB b hbB)
    refine hfinish D hDc hDconn fun v => ?_
    rcases hpart v with rfl | rfl | hv0 | hv1
    · exact ⟨x, mem_union_left _ (mem_insert_of_mem hxD0), mem_insert_of_mem ((G.mem_neighborFinset v x).mpr hxz)⟩
    · exact ⟨x, mem_union_left _ (mem_insert_of_mem hxD0), mem_insert_of_mem ((G.mem_neighborFinset v x).mpr hxu)⟩
    · rcases hD0dom v hv0 with hvD | ⟨d, hdD, hdv⟩
      · exact ⟨v, mem_union_left _ (mem_insert_of_mem hvD), mem_insert_self _ _⟩
      · exact ⟨d, mem_union_left _ (mem_insert_of_mem hdD), mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
    · rcases hD1dom v hv1 with hvD | ⟨d, hdD, hdv⟩
      · exact ⟨v, mem_union_right _ hvD, mem_insert_self _ _⟩
      · exact ⟨d, mem_union_right _ hdD, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
  have hore1 : ∀ x ∈ C1, ∀ y ∈ C1, x ≠ y → ¬ G.Adj x y →
      C1.card + 1 ≤ (G.neighborFinset x ∩ C1).card + (G.neighborFinset y ∩ C1).card := fun x hx y hy _ _ => by
    have := hdegC1 x hx; have := hdegC1 y hy; omega
  have hHC0 : ∀ a ∈ C0, ∀ b ∈ C0, a ≠ b →
      ∃ P : PathVec G (C0.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ C0 :=
    fun a ha b hb hab => hamPath_in_finset_of_ore G C0 (by omega) hore0 ha hb hab
  have hHC1 : ∀ a ∈ C1, ∀ b ∈ C1, a ≠ b →
      ∃ P : PathVec G (C1.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ C1 :=
    fun a ha b hb hab => hamPath_in_finset_of_ore G C1 (by omega) hore1 ha hb hab
  let U0 := G.neighborFinset u ∩ C0
  let U1 := G.neighborFinset u ∩ C1
  have hu_sum : 6 ≤ U0.card + U1.card := by
    have hsub : G.neighborFinset u ⊆ insert z (U0 ∪ U1) := fun y hy => by
      have hadj : G.Adj u y := (G.mem_neighborFinset u y).mp hy
      rcases hpart y with rfl | rfl | hy0 | hy1
      · exact mem_insert_self _ _
      · exact absurd hadj G.irrefl
      · exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨hy, hy0⟩))
      · exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨hy, hy1⟩))
    have h1 := (card_le_card hsub).trans (card_insert_le _ _)
    have h2 := card_union_le U0 U1
    have hdeg := hrest u huz; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  by_cases hU0_e : U0 = ∅
  · exact k1_traceable_of_u_empty G hConn z u huz C0 C1 (by omega) (by omega) hdisj hz0 hz1 hu0 hu1
      hcard_sum hno01 hHC0 hHC1 hU0_e (by dsimp only [U0, U1] at hu_sum; dsimp only [U0] at hU0_e; rw [hU0_e, card_empty] at hu_sum; omega)
  · by_cases hU1_e : U1 = ∅
    · exact k1_traceable_of_u_empty G hConn z u huz C1 C0 (by omega) (by omega) hdisj.symm hz1 hz0 hu1 hu0
        (by omega) (fun a ha b hb h => hno01 b hb a ha h.symm) hHC1 hHC0 hU1_e
        (by dsimp only [U0, U1] at hu_sum; dsimp only [U1] at hU1_e; rw [hU1_e, card_empty] at hu_sum; omega)
    · have hU0_ne : U0.Nonempty := nonempty_iff_ne_empty.mpr hU0_e
      have hU1_ne : U1.Nonempty := nonempty_iff_ne_empty.mpr hU1_e
      have hglue_diff : ∀ (Ca Cb : Finset V), 3 ≤ Ca.card → 3 ≤ Cb.card → Disjoint Ca Cb →
          z ∉ Ca → z ∉ Cb → u ∉ Ca → u ∉ Cb → Ca.card + Cb.card + 2 = Fintype.card V →
          (∀ a ∈ Ca, ∀ b ∈ Ca, a ≠ b → ∃ P : PathVec G (Ca.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Ca) →
          (∀ a ∈ Cb, ∀ b ∈ Cb, a ≠ b → ∃ P : PathVec G (Cb.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Cb) →
          (G.neighborFinset u ∩ Cb).Nonempty →
          (∃ za ∈ Ca, ∃ ua ∈ Ca, za ≠ ua ∧ G.Adj z za ∧ G.Adj u ua) → IsTraceable G := by
        intro Ca Cb hCa3 hCb3 hdj hza hzb hua hub hcs hHCa hHCb hUb ⟨za, hzaC, ua, huaC, hne, hadj_z, hadj_u⟩
        obtain ⟨ub, hub'⟩ := hUb; have hubC : ub ∈ Cb := (mem_inter.mp hub').2
        have hadj_ub : G.Adj u ub := (G.mem_neighborFinset u ub).mp (mem_inter.mp hub').1
        obtain ⟨bb, hbb⟩ := card_pos.mp (by rw [card_erase_of_mem hubC]; omega : 0 < (Cb.erase ub).card)
        obtain ⟨Pa, hPa0, hPal, hPaC⟩ := hHCa za hzaC ua huaC hne
        obtain ⟨Pb, hPb0, _, hPbC⟩ := hHCb ub hubC bb (mem_erase.mp hbb).2 (mem_erase.mp hbb).1.symm
        let Qa := Pa.consHead z (fun i h => hza (h ▸ hPaC i)) (hPa0 ▸ hadj_z)
        let Qb := Pb.consHead u (fun i h => hub (h ▸ hPbC i)) (hPb0 ▸ hadj_ub)
        have hQal : Qa.f (Fin.last _) = ua := by
          dsimp only [Qa, PathVec.consHead]
          have hnz : ¬ ((Fin.last (Ca.card - 1 + 1)).1 = 0) := by simp
          simp only [hnz, ↓reduceDIte]; convert hPal using 2; exact Fin.ext (by simp)
        have hQb0 : Qb.f 0 = u := by simp [Qb, PathVec.consHead]
        have hQdisj : ∀ i j, Qa.f i ≠ Qb.f j := by
          intro i j; dsimp only [Qa, Qb, PathVec.consHead]
          split_ifs
          · exact huz.symm
          · exact fun h => hzb (h ▸ hPbC _)
          · exact fun h => hua (h ▸ hPaC _)
          · exact fun h => (Finset.disjoint_left.mp hdj) (hPaC _) (h ▸ hPbC _)
        exact isTraceable_of_pathVec_card G (Qa.appendEdge Qb hQdisj (by rw [hQal, hQb0]; exact hadj_u.symm)) (by omega)
      have hglue_zu : ∀ (Ca Cb : Finset V), 3 ≤ Ca.card → 3 ≤ Cb.card → Disjoint Ca Cb →
          z ∉ Ca → z ∉ Cb → u ∉ Ca → u ∉ Cb → Ca.card + Cb.card + 2 = Fintype.card V →
          (∀ a ∈ Ca, ∀ b ∈ Ca, a ≠ b → ∃ P : PathVec G (Ca.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Ca) →
          (∀ a ∈ Cb, ∀ b ∈ Cb, a ≠ b → ∃ P : PathVec G (Cb.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Cb) →
          (G.neighborFinset u ∩ Cb).Nonempty → (∃ za ∈ Ca, G.Adj z za) → G.Adj z u → IsTraceable G := by
        intro Ca Cb hCa3 hCb3 hdj hza hzb hua hub hcs hHCa hHCb hUb ⟨za, hzaC, hadj_z⟩ hadj_zu
        obtain ⟨aa, haa⟩ := card_pos.mp (by rw [card_erase_of_mem hzaC]; omega : 0 < (Ca.erase za).card)
        obtain ⟨ub, hub'⟩ := hUb; have hubC : ub ∈ Cb := (mem_inter.mp hub').2
        have hadj_ub : G.Adj u ub := (G.mem_neighborFinset u ub).mp (mem_inter.mp hub').1
        obtain ⟨bb, hbb⟩ := card_pos.mp (by rw [card_erase_of_mem hubC]; omega : 0 < (Cb.erase ub).card)
        obtain ⟨Pa, _, hPal, hPaC⟩ := hHCa aa (mem_erase.mp haa).2 za hzaC (mem_erase.mp haa).1
        obtain ⟨Pb, hPb0, _, hPbC⟩ := hHCb ub hubC bb (mem_erase.mp hbb).2 (mem_erase.mp hbb).1.symm
        let Qa := Pa.snocTail z (fun i h => hza (h ▸ hPaC i)) (hPal ▸ hadj_z.symm)
        let Qb := Pb.consHead u (fun i h => hub (h ▸ hPbC i)) (hPb0 ▸ hadj_ub)
        have hQal : Qa.f (Fin.last _) = z := by simp [Qa, PathVec.snocTail]
        have hQb0 : Qb.f 0 = u := by simp [Qb, PathVec.consHead]
        have hQdisj : ∀ i j, Qa.f i ≠ Qb.f j := by
          intro i j; dsimp only [Qa, Qb, PathVec.snocTail, PathVec.consHead]
          split_ifs
          · exact fun h => hua (h ▸ hPaC _)
          · exact fun h => (Finset.disjoint_left.mp hdj) (hPaC _) (h ▸ hPbC _)
          · exact huz.symm
          · exact fun h => hzb (h ▸ hPbC _)
        exact isTraceable_of_pathVec_card G (Qa.appendEdge Qb hQdisj (by rw [hQal, hQb0]; exact hadj_zu)) (by omega)
      have hsingle_cut : ∀ (Ca Cb : Finset V) (z0 : V), z ∉ Ca → z ∉ Cb → u ∉ Ca → u ∉ Cb →
          (∀ v : V, v = z ∨ v = u ∨ v ∈ Ca ∨ v ∈ Cb) → (∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b) →
          Ca.card ≤ 10 → Cb.card ≤ 10 →
          z0 ∈ Ca → G.Adj z z0 → G.Adj u z0 →
          (∀ w ∈ Ca, G.Adj z w → w = z0) → (∀ w ∈ Ca, G.Adj u w → w = z0) →
          (∀ w ∈ Cb, ¬ G.Adj z w) → ¬ G.Adj z u → False := by
        intro Ca Cb z0 hza hzb hua hub hpt hnoab hCa10 hCb10 hz0Ca hzz0 huz0 hZeq hUeq hZempty hnzu
        let N0 := G.neighborFinset z0 ∩ Ca
        let Ub := G.neighborFinset u ∩ Cb
        have hN0_card : 5 ≤ N0.card := by
          have hsub : G.neighborFinset z0 ⊆ insert z (insert u N0) := fun w hw => by
            rcases hpt w with rfl | rfl | ha | hb
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_insert_self _ _)
            · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hw, ha⟩))
            · exact absurd ((G.mem_neighborFinset z0 w).mp hw) (hnoab z0 hz0Ca w hb)
          have h1 := (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) _))
          have hdeg := hrest z0 (fun h => hza (h ▸ hz0Ca)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
        have hUb_card : 6 ≤ Ub.card := by
          have hsub : G.neighborFinset u ⊆ insert z0 Ub := fun w hw => by
            have huw := (G.mem_neighborFinset u w).mp hw
            rcases hpt w with rfl | rfl | ha | hb
            · exact absurd huw.symm hnzu
            · exact absurd huw G.irrefl
            · rw [hUeq w ha huw]; exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_inter.mpr ⟨hw, hb⟩)
          have h1 := (card_le_card hsub).trans (card_insert_le _ _)
          have hdeg := hrest u huz; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
        let B0 := Ca \ insert z0 N0
        have hB0_card : B0.card ≤ 4 := by
          have hz0n : z0 ∉ N0 := fun h => G.irrefl ((G.mem_neighborFinset z0 z0).mp (mem_inter.mp h).1)
          rw [card_sdiff, inter_eq_left.mpr (insert_subset hz0Ca inter_subset_right), card_insert_of_notMem hz0n]; omega
        have hB0_miss : ∀ w ∈ B0, (N0.filter (fun x => ¬ G.Adj x w)).card ≤ 2 := fun w hw => by
          have hwC := (mem_sdiff.mp hw).1; have hwn := (mem_sdiff.mp hw).2
          have hwne : w ≠ z0 := fun h => hwn (h ▸ mem_insert_self _ _)
          have hNw : G.neighborFinset w ⊆ Ca.erase w := fun y hy => by
            have hwy := (G.mem_neighborFinset w y).mp hy
            rcases hpt y with rfl | rfl | ha | hb
            · exact absurd (hZeq w hwC hwy.symm) hwne
            · exact absurd (hUeq w hwC hwy.symm) hwne
            · exact mem_erase.mpr ⟨hwy.ne.symm, ha⟩
            · exact absurd hwy (hnoab w hwC y hb)
          have hsub : N0.filter (fun x => ¬ G.Adj x w) ⊆ (Ca.erase w) \ G.neighborFinset w := fun x hx => by
            have hxN := (mem_filter.mp hx).1
            exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hwn (mem_insert_of_mem (h ▸ hxN)), (inter_subset_right : N0 ⊆ Ca) hxN⟩,
              fun h => (mem_filter.mp hx).2 ((G.mem_neighborFinset w x).mp h).symm⟩
          have h1 := card_le_card hsub
          rw [card_sdiff, inter_eq_left.mpr hNw, card_erase_of_mem hwC] at h1
          have hdeg := hrest w (fun h => hza (h ▸ hwC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
        obtain ⟨v1, hv1N, hv1m⟩ := exists_single_avg G N0 B0 hB0_miss (by
          calc B0.card * 2 ≤ 4 * 2 := Nat.mul_le_mul_right _ hB0_card
            _ < (1 + 1) * 5 := by decide
            _ ≤ (1 + 1) * N0.card := Nat.mul_le_mul_left _ hN0_card)
        let B1 := Cb \ Ub
        have hB1_card : B1.card ≤ 4 := by
          have h1 : B1.card = Cb.card - Ub.card := Finset.card_sdiff_of_subset inter_subset_right
          omega
        have hB1_miss : ∀ w ∈ B1, (Ub.filter (fun x => ¬ G.Adj x w)).card ≤ 2 := fun w hw => by
          have hwC := (mem_sdiff.mp hw).1; have hwn := (mem_sdiff.mp hw).2
          have hNw : G.neighborFinset w ⊆ Cb.erase w := fun y hy => by
            have hwy := (G.mem_neighborFinset w y).mp hy
            rcases hpt y with hyz | hyu | ha | hb
            · exact absurd (hyz ▸ hwy).symm (hZempty w hwC)
            · exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr (hyu ▸ hwy).symm, hwC⟩) hwn
            · exact absurd hwy.symm (hnoab y ha w hwC)
            · exact mem_erase.mpr ⟨hwy.ne.symm, hb⟩
          have hsub : Ub.filter (fun x => ¬ G.Adj x w) ⊆ (Cb.erase w) \ G.neighborFinset w := fun x hx => by
            have hxU := (mem_filter.mp hx).1
            exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hwn (h ▸ hxU), (inter_subset_right : Ub ⊆ Cb) hxU⟩,
              fun h => (mem_filter.mp hx).2 ((G.mem_neighborFinset w x).mp h).symm⟩
          have h1 := card_le_card hsub
          rw [Finset.card_sdiff_of_subset hNw, card_erase_of_mem hwC] at h1
          have hdeg := hrest w (fun h => hzb (h ▸ hwC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
        obtain ⟨v2, hv2U, hv2m⟩ := exists_single_avg G Ub B1 hB1_miss (by
          calc B1.card * 2 ≤ 4 * 2 := Nat.mul_le_mul_right _ hB1_card
            _ < (1 + 1) * 6 := by decide
            _ ≤ (1 + 1) * Ub.card := Nat.mul_le_mul_left _ hUb_card)
        let M1 := B0.filter (fun w => ¬ G.Adj v1 w)
        let M2 := B1.filter (fun w => ¬ G.Adj v2 w)
        have hpick1_ex : ∀ w ∈ M1, ∃ y ∈ N0, G.Adj w y := fun w hw => by
          have h1 := hB0_miss w (mem_filter.mp hw).1
          have h2 := card_filter_add_card_filter_not (s := N0) (p := fun x => G.Adj x w)
          obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (N0.filter (fun x => G.Adj x w)).card)
          exact ⟨y, (mem_filter.mp hy).1, (mem_filter.mp hy).2.symm⟩
        have hpick2_ex : ∀ w ∈ M2, ∃ y ∈ Ub, G.Adj w y := fun w hw => by
          have h1 := hB1_miss w (mem_filter.mp hw).1
          have h2 := card_filter_add_card_filter_not (s := Ub) (p := fun x => G.Adj x w)
          obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (Ub.filter (fun x => G.Adj x w)).card)
          exact ⟨y, (mem_filter.mp hy).1, (mem_filter.mp hy).2.symm⟩
        let pick1 : V → V := fun w => if h : w ∈ M1 then (hpick1_ex w h).choose else v1
        let pick2 : V → V := fun w => if h : w ∈ M2 then (hpick2_ex w h).choose else v2
        let D0 : Finset V := {v2, v1, u, z0}
        let D : Finset V := D0 ∪ M1.image pick1 ∪ M2.image pick2
        have hD0_conn : IsConnectedSet G D0 :=
          isConnectedSet_insert_of_adj G
            (isConnectedSet_insert_of_adj G
              (isConnectedSet_insert_of_adj G
                ⟨⟨z0, mem_singleton_self z0⟩, fun x hx y hy => by
                  rw [mem_singleton.mp hx, mem_singleton.mp hy]; exact rIn_refl G _ (mem_singleton_self z0)⟩
                (mem_singleton_self z0) huz0)
              (mem_insert_of_mem (mem_singleton_self z0))
              ((G.mem_neighborFinset z0 v1).mp (mem_inter.mp hv1N).1).symm)
            (mem_insert_of_mem (mem_insert_self u {z0}))
            ((G.mem_neighborFinset u v2).mp (mem_inter.mp hv2U).1).symm
        have hD1_conn : IsConnectedSet G (D0 ∪ M1.image pick1) := by
          refine isConnectedSet_union_of_each_adj G hD0_conn fun e he => ?_
          obtain ⟨w, hw, rfl⟩ := mem_image.mp he
          have hy : pick1 w ∈ N0 := by dsimp only [pick1]; rw [dif_pos hw]; exact (hpick1_ex w hw).choose_spec.1
          exact ⟨z0, by simp [D0], Or.inr ((G.mem_neighborFinset z0 _).mp (mem_inter.mp hy).1).symm⟩
        have hD_conn : IsConnectedSet G D := by
          refine isConnectedSet_union_of_each_adj G hD1_conn fun e he => ?_
          obtain ⟨w, hw, rfl⟩ := mem_image.mp he
          have hy : pick2 w ∈ Ub := by dsimp only [pick2]; rw [dif_pos hw]; exact (hpick2_ex w hw).choose_spec.1
          exact ⟨u, mem_union_left _ (by simp [D0]), Or.inr ((G.mem_neighborFinset u _).mp (mem_inter.mp hy).1).symm⟩
        have hD_dom : IsDomSet G D := fun v => by
          rcases hpt v with hvz | hvu | hv0 | hv1
          · exact ⟨z0, mem_union_left _ (mem_union_left _ (by simp [D0])), mem_insert_of_mem ((G.mem_neighborFinset v z0).mpr (hvz ▸ hzz0))⟩
          · rw [hvu]; exact ⟨u, mem_union_left _ (mem_union_left _ (by simp [D0])), mem_insert_self u _⟩
          · by_cases hvN : v ∈ insert z0 N0
            · rcases mem_insert.mp hvN with hvz0 | hvN'
              · rw [hvz0]; exact ⟨z0, mem_union_left _ (mem_union_left _ (by simp [D0])), mem_insert_self z0 _⟩
              · exact ⟨z0, mem_union_left _ (mem_union_left _ (by simp [D0])),
                  mem_insert_of_mem ((G.mem_neighborFinset v z0).mpr ((G.mem_neighborFinset z0 v).mp (mem_inter.mp hvN').1).symm)⟩
            · have hvB0 : v ∈ B0 := mem_sdiff.mpr ⟨hv0, hvN⟩
              by_cases ha : G.Adj v1 v
              · exact ⟨v1, mem_union_left _ (mem_union_left _ (by simp [D0])), mem_insert_of_mem ((G.mem_neighborFinset v v1).mpr ha.symm)⟩
              · have hvM : v ∈ M1 := mem_filter.mpr ⟨hvB0, ha⟩
                have hadj : G.Adj v (pick1 v) := by dsimp only [pick1]; rw [dif_pos hvM]; exact (hpick1_ex v hvM).choose_spec.2
                exact ⟨pick1 v, mem_union_left _ (mem_union_right _ (mem_image_of_mem pick1 hvM)), mem_insert_of_mem ((G.mem_neighborFinset v _).mpr hadj)⟩
          · by_cases hvU : v ∈ Ub
            · exact ⟨u, mem_union_left _ (mem_union_left _ (by simp [D0])),
                mem_insert_of_mem ((G.mem_neighborFinset v u).mpr ((G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1).symm)⟩
            · have hvB1 : v ∈ B1 := mem_sdiff.mpr ⟨hv1, hvU⟩
              by_cases ha : G.Adj v2 v
              · exact ⟨v2, mem_union_left _ (mem_union_left _ (by simp [D0])), mem_insert_of_mem ((G.mem_neighborFinset v v2).mpr ha.symm)⟩
              · have hvM : v ∈ M2 := mem_filter.mpr ⟨hvB1, ha⟩
                have hadj : G.Adj v (pick2 v) := by dsimp only [pick2]; rw [dif_pos hvM]; exact (hpick2_ex v hvM).choose_spec.2
                exact ⟨pick2 v, mem_union_right _ (mem_image_of_mem pick2 hvM), mem_insert_of_mem ((G.mem_neighborFinset v _).mpr hadj)⟩
        have hD_card : D.card ≤ 7 := by
          have c0 : D0.card ≤ 4 := by
            dsimp only [D0]
            have c1 := card_insert_le v2 ({v1, u, z0} : Finset V); have c2 := card_insert_le v1 ({u, z0} : Finset V)
            have c3 := card_insert_le u ({z0} : Finset V); simp at c3; omega
          have c1 := card_union_le (D0 ∪ M1.image pick1) (M2.image pick2); have c2 := card_union_le D0 (M1.image pick1)
          have c3 := card_image_le (s := M1) (f := pick1); have c4 := card_image_le (s := M2) (f := pick2)
          change M1.card ≤ 1 at hv1m; change M2.card ≤ 1 at hv2m
          change (D0 ∪ M1.image pick1 ∪ M2.image pick2).card ≤ 7; omega
        exact hfinish D hD_card hD_conn hD_dom
      by_cases h0d : ∃ z0 ∈ C0, ∃ u0 ∈ C0, z0 ≠ u0 ∧ G.Adj z z0 ∧ G.Adj u u0
      · exact hglue_diff C0 C1 (by omega) (by omega) hdisj hz0 hz1 hu0 hu1 hcard_sum hHC0 hHC1 hU1_ne h0d
      · by_cases h1d : ∃ z1 ∈ C1, ∃ u1 ∈ C1, z1 ≠ u1 ∧ G.Adj z z1 ∧ G.Adj u u1
        · exact hglue_diff C1 C0 (by omega) (by omega) hdisj.symm hz1 hz0 hu1 hu0 (by omega) hHC1 hHC0 hU0_ne h1d
        · by_cases hzC0 : ∃ z0 ∈ C0, G.Adj z z0
          · by_cases hzu : G.Adj z u
            · exact hglue_zu C0 C1 (by omega) (by omega) hdisj hz0 hz1 hu0 hu1 hcard_sum hHC0 hHC1 hU1_ne hzC0 hzu
            · exfalso
              obtain ⟨z0, hz0C, hadj_zz0⟩ := hzC0
              push Not at h0d h1d
              have hU0_eq : ∀ w ∈ C0, G.Adj u w → w = z0 := fun w hw haw => by
                by_contra hne; exact h0d z0 hz0C w hw (Ne.symm hne) hadj_zz0 haw
              obtain ⟨u0, hu0'⟩ := hU0_ne
              have hu0_eq : u0 = z0 := hU0_eq u0 (mem_inter.mp hu0').2 ((G.mem_neighborFinset u u0).mp (mem_inter.mp hu0').1)
              have hadj_uz0 : G.Adj u z0 := hu0_eq ▸ (G.mem_neighborFinset u u0).mp (mem_inter.mp hu0').1
              have hZ0_eq : ∀ w ∈ C0, G.Adj z w → w = z0 := fun w hw haw => by
                by_contra hne; exact h0d w hw z0 hz0C hne haw hadj_uz0
              have hU0_card1 : U0.card = 1 := by
                have heq : U0 = {z0} := by
                  ext w; simp only [U0, mem_inter, G.mem_neighborFinset, mem_singleton]
                  exact ⟨fun ⟨haw, hw0⟩ => hU0_eq w hw0 haw, fun h => h ▸ ⟨hadj_uz0, hz0C⟩⟩
                rw [heq, card_singleton]
              have hZ1_empty : ∀ w ∈ C1, ¬ G.Adj z w := fun w hw haw => by
                have hpos : 0 < (U1.erase w).card := by
                  by_cases hm : w ∈ U1; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
                obtain ⟨u1, hu1'⟩ := card_pos.mp hpos
                exact h1d w hw u1 (mem_inter.mp (mem_erase.mp hu1').2).2 (mem_erase.mp hu1').1.symm
                  haw ((G.mem_neighborFinset u u1).mp (mem_inter.mp (mem_erase.mp hu1').2).1)
              exact hsingle_cut C0 C1 z0 hz0 hz1 hu0 hu1 hpart hno01 (by omega) (by omega)
                hz0C hadj_zz0 hadj_uz0 hZ0_eq hU0_eq hZ1_empty hzu
          · by_cases hzC1 : ∃ z1 ∈ C1, G.Adj z z1
            · by_cases hzu : G.Adj z u
              · exact hglue_zu C1 C0 (by omega) (by omega) hdisj.symm hz1 hz0 hu1 hu0 (by omega) hHC1 hHC0 hU0_ne hzC1 hzu
              · exfalso
                obtain ⟨z1, hz1C, hadj_zz1⟩ := hzC1
                push Not at h0d h1d hzC0
                have hU1_eq : ∀ w ∈ C1, G.Adj u w → w = z1 := fun w hw haw => by
                  by_contra hne; exact h1d z1 hz1C w hw (Ne.symm hne) hadj_zz1 haw
                obtain ⟨u1, hu1'⟩ := hU1_ne
                have hu1_eq : u1 = z1 := hU1_eq u1 (mem_inter.mp hu1').2 ((G.mem_neighborFinset u u1).mp (mem_inter.mp hu1').1)
                have hadj_uz1 : G.Adj u z1 := hu1_eq ▸ (G.mem_neighborFinset u u1).mp (mem_inter.mp hu1').1
                have hZ1_eq : ∀ w ∈ C1, G.Adj z w → w = z1 := fun w hw haw => by
                  by_contra hne; exact h1d w hw z1 hz1C hne haw hadj_uz1
                have hU1_card1 : U1.card = 1 := by
                  have heq : U1 = {z1} := by
                    ext w; simp only [U1, mem_inter, G.mem_neighborFinset, mem_singleton]
                    exact ⟨fun ⟨haw, hw1⟩ => hU1_eq w hw1 haw, fun h => h ▸ ⟨hadj_uz1, hz1C⟩⟩
                  rw [heq, card_singleton]
                exact hsingle_cut C1 C0 z1 hz1 hz0 hu1 hu0 (fun v => by rcases hpart v with h | h | h | h <;> tauto)
                  (fun a ha b hb h => hno01 b hb a ha h.symm) (by omega) (by omega)
                  hz1C hadj_zz1 hadj_uz1 hZ1_eq hU1_eq hzC0 hzu
            · exfalso
              push Not at hzC0 hzC1
              have hadj_zu : G.Adj z u := by
                obtain ⟨p⟩ := hConn z u
                cases p with
                | nil => exact absurd rfl huz.symm
                | cons hzw _ =>
                  rcases hpart _ with hzz | huu | hw0 | hw1
                  · exact absurd (hzz ▸ hzw) G.irrefl
                  · exact huu ▸ hzw
                  · exact absurd hzw (hzC0 _ hw0)
                  · exact absurd hzw (hzC1 _ hw1)
              have hC0_nbr : ∀ w ∈ C0, G.neighborFinset w ⊆ insert u (C0.erase w) := fun w hw y hy => by
                have hadj := (G.mem_neighborFinset w y).mp hy
                rcases hpart y with rfl | rfl | hy0 | hy1
                · exact absurd hadj.symm (hzC0 w hw)
                · exact mem_insert_self _ _
                · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, hy0⟩)
                · exact absurd hadj (hno01 w hw y hy1)
              have hC1_nbr : ∀ w ∈ C1, G.neighborFinset w ⊆ insert u (C1.erase w) := fun w hw y hy => by
                have hadj := (G.mem_neighborFinset w y).mp hy
                rcases hpart y with rfl | rfl | hy0 | hy1
                · exact absurd hadj.symm (hzC1 w hw)
                · exact mem_insert_self _ _
                · exact absurd hadj.symm (hno01 y hy0 w hw)
                · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, hy1⟩)
              have h6 : 6 ≤ U0.card + U1.card := hu_sum
              have hboth : ∃ E0 E1 : Finset V, E0.card + E1.card ≤ 6 ∧
                  IsConnectedSet G (insert u E0) ∧ IsConnectedSet G (insert u E1) ∧
                  (∀ v ∈ C0, ∃ d ∈ insert u E0, v = d ∨ G.Adj v d) ∧
                  (∀ v ∈ C1, ∃ d ∈ insert u E1, v = d ∨ G.Adj v d) := by
                by_cases hU1_2 : 2 ≤ U1.card
                · obtain ⟨v1, hv1U, v2, hv2U, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < U1.card)
                  have hM0 : ((C1 \ U1).filter (fun w => ∀ x ∈ ({v1, v2} : Finset V), ¬ G.Adj x w)).card ≤ 0 := by
                    rw [Nat.le_zero, card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                    intro w hw
                    have hwC1 := (mem_sdiff.mp (mem_filter.mp hw).1).1
                    have hwnU1 := (mem_sdiff.mp (mem_filter.mp hw).1).2
                    have hNw_sub : G.neighborFinset w ⊆ C1.erase w := fun y hy => by
                      rcases mem_insert.mp (hC1_nbr w hwC1 hy) with hyu | hyC
                      · exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr ((G.mem_neighborFinset w u).mp (hyu ▸ hy)).symm, hwC1⟩) hwnU1
                      · exact hyC
                    have hsub : U1.filter (fun x => ¬ G.Adj x w) ⊆ (C1.erase w) \ G.neighborFinset w := fun x hx => by
                      have hxU := (mem_filter.mp hx).1
                      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hwnU1 (h ▸ hxU), (mem_inter.mp hxU).2⟩,
                        fun h => (mem_filter.mp hx).2 ((G.mem_neighborFinset w x).mp h).symm⟩
                    have h1 := card_le_card hsub; rw [card_sdiff, inter_eq_left.mpr hNw_sub, card_erase_of_mem hwC1] at h1
                    have hdeg := hrest w (fun h => hz1 (h ▸ hwC1)); rw [← G.card_neighborFinset_eq_degree] at hdeg
                    have hpair : ({v1, v2} : Finset V) ⊆ U1.filter (fun x => ¬ G.Adj x w) := by
                      intro x hx; rcases mem_insert.mp hx with hxv1 | hx2
                      · exact hxv1 ▸ mem_filter.mpr ⟨hv1U, (mem_filter.mp hw).2 v1 (mem_insert_self _ _)⟩
                      · rw [mem_singleton.mp hx2]; exact mem_filter.mpr ⟨hv2U, (mem_filter.mp hw).2 v2 (mem_insert_of_mem (mem_singleton_self _))⟩
                    have h2 := card_le_card hpair; rw [card_pair hne] at h2; omega
                  obtain ⟨E1, hE1c, hE1conn, hE1dom⟩ := k1_u_side_cover_s7 G z u (a := 2) (m := 0) (by omega) hrest C1 hz1 (by omega)
                    hC1_nbr {v1, v2} ⟨v1, mem_insert_self _ _⟩ (insert_subset hv1U (singleton_subset_iff.mpr hv2U)) hM0
                  rw [card_pair hne] at hE1c
                  obtain ⟨E0, hE0c, hE0conn, hE0dom⟩ := k1_u_side_cover_one_s7 G z u (a := 3) (by omega) hrest C0 hz0 (by omega)
                    hC0_nbr hU0_ne
                  exact ⟨E0, E1, by omega, hE0conn, hE1conn, hE0dom, hE1dom⟩
                · have hU0_5 : 5 ≤ U0.card := by omega
                  let B0 := C0 \ U0
                  have hB0_card : B0.card ≤ 5 := by
                    dsimp only [B0, U0]; rw [Finset.card_sdiff_of_subset inter_subset_right]; dsimp only [U0] at hU0_5; omega
                  have hB0_miss : ∀ w ∈ B0, (U0.filter (fun x => ¬ G.Adj x w)).card ≤ 2 := fun w hw => by
                    have hwC0 := (mem_sdiff.mp hw).1; have hwnU0 := (mem_sdiff.mp hw).2
                    have hNw_sub : G.neighborFinset w ⊆ C0.erase w := fun y hy => by
                      rcases mem_insert.mp (hC0_nbr w hwC0 hy) with hyu | hyC
                      · exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr ((G.mem_neighborFinset w u).mp (hyu ▸ hy)).symm, hwC0⟩) hwnU0
                      · exact hyC
                    have hsub : U0.filter (fun x => ¬ G.Adj x w) ⊆ (C0.erase w) \ G.neighborFinset w := fun x hx => by
                      have hxU := (mem_filter.mp hx).1
                      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hwnU0 (h ▸ hxU), (mem_inter.mp hxU).2⟩,
                        fun h => (mem_filter.mp hx).2 ((G.mem_neighborFinset w x).mp h).symm⟩
                    have h1 := card_le_card hsub; rw [card_sdiff, inter_eq_left.mpr hNw_sub, card_erase_of_mem hwC0] at h1
                    have hdeg := hrest w (fun h => hz0 (h ▸ hwC0)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
                  obtain ⟨v1, hv1U, v2, hv2U, hne, hm1⟩ := exists_ordered_pair_avg G U0 U0 B0 (Subset.refl _) (r := 2) (m := 1)
                    hB0_miss (by
                      have h1 : B0.card * (2 * (2 - 1)) ≤ 5 * 2 := Nat.mul_le_mul_right _ hB0_card
                      have h2 : (1 + 1) * (5 * (5 - 1)) ≤ (1 + 1) * (U0.card * (U0.card - 1)) :=
                        Nat.mul_le_mul_left _ (Nat.mul_le_mul hU0_5 (Nat.sub_le_sub_right hU0_5 1))
                      omega)
                  have hM0 : ((C0 \ U0).filter (fun w => ∀ x ∈ ({v1, v2} : Finset V), ¬ G.Adj x w)).card ≤ 1 := by
                    refine le_trans (card_le_card fun w hw => ?_) hm1
                    have h1 := (mem_filter.mp hw).1; have h2 := (mem_filter.mp hw).2
                    exact mem_filter.mpr ⟨h1, h2 v1 (mem_insert_self _ _), h2 v2 (mem_insert_of_mem (mem_singleton_self _))⟩
                  obtain ⟨E0, hE0c, hE0conn, hE0dom⟩ := k1_u_side_cover_s7 G z u (a := 3) (m := 1) (by omega) hrest C0 hz0 (by omega)
                    hC0_nbr {v1, v2} ⟨v1, mem_insert_self _ _⟩ (insert_subset hv1U (singleton_subset_iff.mpr hv2U)) hM0
                  rw [card_pair hne] at hE0c
                  obtain ⟨E1, hE1c, hE1conn, hE1dom⟩ := k1_u_side_cover_one_s7 G z u (a := 2) (by omega) hrest C1 hz1 (by omega)
                    hC1_nbr hU1_ne
                  exact ⟨E0, E1, by omega, hE0conn, hE1conn, hE0dom, hE1dom⟩
              obtain ⟨E0, E1, hEc, hE0conn, hE1conn, hE0dom, hE1dom⟩ := hboth
              let D : Finset V := insert u E0 ∪ insert u E1
              have hD_card : D.card ≤ 7 := by
                have h1 : D = insert u (E0 ∪ E1) := by ext x; simp [D]
                rw [h1]; have h2 := card_insert_le u (E0 ∪ E1); have h3 := card_union_le E0 E1; omega
              have hD_conn : IsConnectedSet G D := by
                refine ⟨⟨u, mem_union_left _ (mem_insert_self u E0)⟩, ?_⟩
                have hreach : ∀ x ∈ D, ReachIn G D x u := fun x hx => by
                  rcases mem_union.mp hx with h0 | h1
                  · obtain ⟨p, hp⟩ := hE0conn.2 x h0 u (mem_insert_self u E0)
                    exact ⟨p, fun w hw => mem_union_left _ (hp w hw)⟩
                  · obtain ⟨p, hp⟩ := hE1conn.2 x h1 u (mem_insert_self u E1)
                    exact ⟨p, fun w hw => mem_union_right _ (hp w hw)⟩
                intro x hx y hy; exact rIn_trans G D (hreach x hx) (rIn_symm G D (hreach y hy))
              have hD_dom : IsDomSet G D := fun v => by
                rcases hpart v with hvz | hvu | hv0 | hv1
                · rw [hvz]; exact ⟨u, mem_union_left _ (mem_insert_self u E0), mem_insert_of_mem ((G.mem_neighborFinset z u).mpr hadj_zu)⟩
                · rw [hvu]; exact ⟨u, mem_union_left _ (mem_insert_self u E0), mem_insert_self u _⟩
                · obtain ⟨d, hd, h⟩ := hE0dom v hv0
                  rcases h with hvd | hadj
                  · rw [hvd]; exact ⟨d, mem_union_left _ hd, mem_insert_self d _⟩
                  · exact ⟨d, mem_union_left _ hd, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hadj)⟩
                · obtain ⟨d, hd, h⟩ := hE1dom v hv1
                  rcases h with hvd | hadj
                  · rw [hvd]; exact ⟨d, mem_union_right _ hd, mem_insert_self d _⟩
                  · exact ⟨d, mem_union_right _ hd, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hadj)⟩
              exact hfinish D hD_card hD_conn hD_dom

private lemma delZ_largeD_k1_ordered [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : u ≠ z) {s Δ : ℕ}
    (hpair : (s = 7 ∧ (Δ = 7 ∨ Δ = 8)) ∨ (s = 8 ∧ (Δ = 8 ∨ Δ = 9)) ∨ (s = 9 ∧ Δ = 9))
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (hLs : Ls G < 2 * (s : ℝ))
    (C0 C1 : Finset V) (hz0 : z ∉ C0) (hz1 : z ∉ C1) (hu0 : u ∉ C0) (hu1 : u ∉ C1)
    (hdisj : Disjoint C0 C1)
    (hpart : ∀ v : V, v = z ∨ v = u ∨ v ∈ C0 ∨ v ∈ C1)
    (hno01 : ∀ a ∈ C0, ∀ b ∈ C1, ¬ G.Adj a b)
    (hC0_ge : s - 1 ≤ C0.card) (hC1_ge : s - 1 ≤ C1.card)
    (hC1_le_C0 : C1.card ≤ C0.card)
    (hdegC0 : ∀ v ∈ C0, s - 2 ≤ (G.neighborFinset v ∩ C0).card)
    (hdegC1 : ∀ v ∈ C1, s - 2 ≤ (G.neighborFinset v ∩ C1).card) :
    IsTraceable G := by
  have hcard_sum : C0.card + C1.card = 2 * s + Δ - 2 := by
    have hun : (C0 ∪ C1) ∪ ({z, u} : Finset V) = Finset.univ := by
      ext v; simp only [mem_union, mem_insert, mem_singleton, mem_univ, iff_true]
      rcases hpart v with rfl | rfl | h0 | h1 <;> tauto
    have hdj : Disjoint (C0 ∪ C1) ({z, u} : Finset V) := Finset.disjoint_left.mpr fun v h1 h2 => by
      rcases mem_insert.mp h2 with rfl | h2'
      · exact (mem_union.mp h1).elim hz0 hz1
      · rw [mem_singleton.mp h2'] at h1; exact (mem_union.mp h1).elim hu0 hu1
    have h := congrArg Finset.card hun
    rw [card_union_of_disjoint hdj, card_union_of_disjoint hdisj, card_pair huz.symm, card_univ] at h; omega
  have hC0ne : C0.Nonempty := card_pos.mp (by rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
  have hC1ne : C1.Nonempty := card_pos.mp (by rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
  have hfinish : ∀ D : Finset V, D.card ≤ Δ → IsConnectedSet G D → IsDomSet G D → False := fun D hDc hDconn hdom => by
    have hls := ls_ge_of_cds G D hDconn hdom
    have h2s : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
    linarith
  have hunion_conn : ∀ (A B : Finset V) (a b : V), IsConnectedSet G A → IsConnectedSet G B →
      a ∈ A → b ∈ B → G.Adj a b → IsConnectedSet G (A ∪ B) := by
    intro A B a b hA hB haA hbB hab
    refine ⟨⟨a, mem_union_left _ haA⟩, fun x hx y hy => ?_⟩
    have hAB : ReachIn G (A ∪ B) a b := ⟨Walk.cons hab Walk.nil, fun w hw => by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl; exact mem_union_left _ haA; exact mem_union_right _ hbB⟩
    have hA_in : ∀ p ∈ A, ReachIn G (A ∪ B) p a := fun p hp => reachIn_mono subset_union_left (hA.2 p hp a haA)
    have hB_in : ∀ q ∈ B, ReachIn G (A ∪ B) b q := fun q hq => reachIn_mono subset_union_right (hB.2 b hbB q hq)
    rcases mem_union.mp hx with hxA | hxB <;> rcases mem_union.mp hy with hyA | hyB
    · exact reachIn_mono subset_union_left (hA.2 x hxA y hyA)
    · exact reachIn_trans (reachIn_trans (hA_in x hxA) hAB) (hB_in y hyB)
    · exact reachIn_trans (reachIn_trans (reachIn_symm (hB_in x hxB)) (reachIn_symm hAB)) (reachIn_symm (hA_in y hyA))
    · exact reachIn_mono subset_union_right (hB.2 x hxB y hyB)
  have hex_C0_uz : ∃ w0 ∈ C0, G.Adj u w0 ∨ G.Adj z w0 := by
    obtain ⟨w, hw0, y, hyNot, hwy⟩ := exists_edge_leaving_k1 G hConn C0 hC0ne ⟨z, mem_sdiff.mpr ⟨mem_univ z, hz0⟩⟩
    rcases hpart y with hyz | hyu | hy0 | hy1
    · exact ⟨w, hw0, Or.inr (hyz ▸ hwy.symm)⟩
    · exact ⟨w, hw0, Or.inl (hyu ▸ hwy.symm)⟩
    · exact absurd hy0 hyNot
    · exact absurd hwy (hno01 w hw0 y hy1)
  have hex_C1_uz : ∃ w1 ∈ C1, G.Adj u w1 ∨ G.Adj z w1 := by
    obtain ⟨w, hw1, y, hyNot, hwy⟩ := exists_edge_leaving_k1 G hConn C1 hC1ne ⟨z, mem_sdiff.mpr ⟨mem_univ z, hz1⟩⟩
    rcases hpart y with hyz | hyu | hy0 | hy1
    · exact ⟨w, hw1, Or.inr (hyz ▸ hwy.symm)⟩
    · exact ⟨w, hw1, Or.inl (hyu ▸ hwy.symm)⟩
    · exact absurd hwy.symm (hno01 y hy0 w hw1)
    · exact absurd hy1 hyNot
  by_cases hC1_sm1 : C1.card = s - 1
  · exfalso
    obtain ⟨w1, hw1⟩ := hC1ne
    have hC1_all : ∀ x ∈ C1, G.Adj z x ∧ G.Adj u x ∧ ∀ v ∈ C1, v = x ∨ G.Adj x v := fun x hx => by
      have hxz : x ≠ z := fun h => hz1 (h ▸ hx)
      have hsub : G.neighborFinset x ⊆ insert u (insert z (C1.erase x)) := fun y hy => by
        have hxy := (G.mem_neighborFinset x y).mp hy
        rcases hpart y with rfl | rfl | hy0 | hy1
        · exact mem_insert_of_mem (mem_insert_self _ _)
        · exact mem_insert_self _ _
        · exact absurd hxy.symm (hno01 y hy0 x hx)
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hxy.ne.symm, hy1⟩))
      have hdeg := hrest x hxz; rw [← G.card_neighborFinset_eq_degree] at hdeg
      have hcr : (insert u (insert z (C1.erase x))).card = s := by
        rw [card_insert_of_notMem (fun h => (mem_insert.mp h).elim huz (fun h' => hu1 (mem_of_mem_erase h'))),
            card_insert_of_notMem (fun h => hz1 (mem_of_mem_erase h)), card_erase_of_mem hx, hC1_sm1]; omega
      have heq : G.neighborFinset x = insert u (insert z (C1.erase x)) := eq_of_subset_of_card_le hsub (by omega)
      refine ⟨((G.mem_neighborFinset x z).mp (heq ▸ mem_insert_of_mem (mem_insert_self _ _))).symm,
              ((G.mem_neighborFinset x u).mp (heq ▸ mem_insert_self _ _)).symm, fun v hv => ?_⟩
      by_cases hvx : v = x; exact Or.inl hvx
      exact Or.inr ((G.mem_neighborFinset x v).mp (heq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hvx, hv⟩))))
    have hz_no_C0 : ∀ v ∈ C0, ¬ G.Adj z v := fun v hv hzv => by
      have hsub : insert v C1 ⊆ G.neighborFinset z := insert_subset
        ((G.mem_neighborFinset z v).mpr hzv)
        (fun x hx => (G.mem_neighborFinset z x).mpr (hC1_all x hx).1)
      have hle := card_le_card hsub
      rw [card_insert_of_notMem (Finset.disjoint_left.mp hdisj hv), G.card_neighborFinset_eq_degree] at hle
      omega
    have hdegC0_sm1 : ∀ v ∈ C0, s - 1 ≤ (G.neighborFinset v ∩ C0).card := fun v hv => by
      have hsub : G.neighborFinset v ⊆ insert u (G.neighborFinset v ∩ C0) := fun y hy => by
        have hvy := (G.mem_neighborFinset v y).mp hy
        rcases hpart y with rfl | rfl | hy0 | hy1
        · exact absurd hvy.symm (hz_no_C0 v hv)
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hy, hy0⟩)
        · exact absurd hvy (hno01 v hv y hy1)
      have h1 := (card_le_card hsub).trans (card_insert_le _ _)
      have hdeg := hrest v (fun h => hz0 (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
    obtain ⟨w0, hw0, hw0uz⟩ := hex_C0_uz
    have hw0u : G.Adj u w0 := hw0uz.elim id (fun h => absurd h (hz_no_C0 w0 hw0))
    obtain ⟨hw1z, hw1u, hw1_all⟩ := hC1_all w1 hw1
    have hclose_D0 : ∀ D0 : Finset V, D0 ⊆ C0 → w0 ∈ D0 → D0.card ≤ Δ - 2 → IsConnectedSet G D0 →
        (∀ v ∈ C0, v ∈ D0 ∨ ∃ d ∈ D0, G.Adj d v) → False := fun D0 _ hw0D0 hD0c hD0conn hD0dom => by
      let D := insert w1 (insert u D0)
      have hDc : D.card ≤ Δ := by
        dsimp only [D]; have c1 := card_insert_le w1 (insert u D0); have c2 := card_insert_le u D0; omega
      have hDconn : IsConnectedSet G D :=
        isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD0conn hw0D0 hw0u) (mem_insert_self _ _) hw1u.symm
      refine hfinish D hDc hDconn fun v => ?_
      rcases hpart v with hvz | hvu | hv0 | hv1
      · exact ⟨w1, mem_insert_self _ _, mem_insert_of_mem ((G.mem_neighborFinset v w1).mpr (hvz ▸ hw1z))⟩
      · exact ⟨u, mem_insert_of_mem (mem_insert_self _ _), hvu ▸ mem_insert_self _ _⟩
      · rcases hD0dom v hv0 with hvD | ⟨d, hdD, hdv⟩
        · exact ⟨v, mem_insert_of_mem (mem_insert_of_mem hvD), mem_insert_self _ _⟩
        · exact ⟨d, mem_insert_of_mem (mem_insert_of_mem hdD), mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
      · rcases hw1_all v hv1 with rfl | hvw1
        · exact ⟨v, mem_insert_self _ _, mem_insert_self _ _⟩
        · exact ⟨w1, mem_insert_self _ _, mem_insert_of_mem ((G.mem_neighborFinset v w1).mpr hvw1.symm)⟩
    have hclose_D_full : ∀ Dfull : Finset V, Dfull.card ≤ Δ - 1 → IsConnectedSet G Dfull → u ∈ Dfull →
        (∀ v ∈ C0, v ∈ Dfull ∨ ∃ d ∈ Dfull, G.Adj d v) → False := fun Dfull hDc hDconn huD hDdom => by
      let D := insert w1 Dfull
      have hDc' : D.card ≤ Δ := (card_insert_le w1 Dfull).trans (by omega)
      have hDconn' : IsConnectedSet G D := isConnectedSet_insert_of_adj G hDconn huD hw1u.symm
      refine hfinish D hDc' hDconn' fun v => ?_
      rcases hpart v with hvz | hvu | hv0 | hv1
      · exact ⟨w1, mem_insert_self _ _, mem_insert_of_mem ((G.mem_neighborFinset v w1).mpr (hvz ▸ hw1z))⟩
      · exact ⟨u, mem_insert_of_mem huD, hvu ▸ mem_insert_self _ _⟩
      · rcases hDdom v hv0 with hvD | ⟨d, hdD, hdv⟩
        · exact ⟨v, mem_insert_of_mem hvD, mem_insert_self _ _⟩
        · exact ⟨d, mem_insert_of_mem hdD, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
      · rcases hw1_all v hv1 with rfl | hvw1
        · exact ⟨v, mem_insert_self _ _, mem_insert_self _ _⟩
        · exact ⟨w1, mem_insert_self _ _, mem_insert_of_mem ((G.mem_neighborFinset v w1).mpr hvw1.symm)⟩
    rcases hpair with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨D0, h1, h2, h3, h4, h5⟩ := (conn_dom_of_deg6 G C0 w0 hw0 hdegC0_sm1).2.2.1 (by omega)
      exact hclose_D0 D0 h1 h2 (by omega) h4 h5
    · rcases (conn_dom_of_deg6 G C0 w0 hw0 hdegC0_sm1).2.2.2 (by omega) with ⟨D0, h1, h2, h3, h4, h5⟩ | ⟨x, hxC0, hxdom⟩
      · exact hclose_D0 D0 h1 h2 (by omega) h4 h5
      · rcases k1_split_2s_noz_resolve G z u (s := 7) (by omega) hrest C0 C1 hz0 hu0 hpart hno01 hz_no_C0 (by omega)
          hdegC0_sm1 w0 x hw0 hxC0 hxdom with ⟨D0, h1, h2, h3, h4, h5⟩ | ⟨Df, h1, h2, h3, h4⟩
        · exact hclose_D0 D0 h1 h2 (by omega) h4 h5
        · exact hclose_D_full Df (by omega) h2 h3 h4
    · obtain ⟨D0, h1, h2, h3, h4, h5⟩ := (conn_dom_of_deg7 G C0 w0 hw0 hdegC0_sm1).2.2.1 (by omega)
      exact hclose_D0 D0 h1 h2 (by omega) h4 h5
    · rcases (conn_dom_of_deg7 G C0 w0 hw0 hdegC0_sm1).2.2.2 (by omega) with ⟨D0, h1, h2, h3, h4, h5⟩ | ⟨x, hxC0, hxdom⟩
      · exact hclose_D0 D0 h1 h2 (by omega) h4 h5
      · rcases k1_split_2s_noz_resolve G z u (s := 8) (by omega) hrest C0 C1 hz0 hu0 hpart hno01 hz_no_C0 (by omega)
          hdegC0_sm1 w0 x hw0 hxC0 hxdom with ⟨D0, h1, h2, h3, h4, h5⟩ | ⟨Df, h1, h2, h3, h4⟩
        · exact hclose_D0 D0 h1 h2 (by omega) h4 h5
        · exact hclose_D_full Df (by omega) h2 h3 h4
    · obtain ⟨D0, h1, h2, h3, h4, h5⟩ := (conn_dom_of_deg8 G C0 w0 hw0 hdegC0_sm1).2.2.2.1 (by omega)
      exact hclose_D0 D0 h1 h2 (by omega) h4 h5
  · have hC1_ge_s : s ≤ C1.card := by omega
    by_cases h77_10_9 : s = 7 ∧ Δ = 7 ∧ C0.card = 10 ∧ C1.card = 9
    · rcases h77_10_9 with ⟨rfl, rfl, h10, h9⟩
      exact k1_7_7_ore_close G hConn z u huz hn hrest (by norm_num at hLs; exact hLs)
        C0 C1 hz0 hz1 hu0 hu1 hdisj hpart hno01 h10 h9 hdegC0 hdegC1
    · exfalso
      have hnoC0 : ∀ x ∈ C0, ∀ y : V, y ≠ z → y ≠ u → y ∉ C0 → ¬ G.Adj x y := fun x hx y hyz hyu hy0 => by
        rcases hpart y with h | h | h | hy1; exact absurd h hyz; exact absurd h hyu; exact absurd h hy0; exact hno01 x hx y hy1
      have hnoC1 : ∀ x ∈ C1, ∀ y : V, y ≠ z → y ≠ u → y ∉ C1 → ¬ G.Adj x y := fun x hx y hyz hyu hy1 hxy => by
        rcases hpart y with h | h | hy0 | h; exact hyz h; exact hyu h; exact hno01 y hy0 x hx hxy.symm; exact hy1 h
      have hdeg_sm1_of_not_adj : ∀ (C : Finset V), z ∉ C → u ∉ C →
          (∀ x ∈ C, ∀ y : V, y ≠ z → y ≠ u → y ∉ C → ¬ G.Adj x y) →
          ∀ v ∈ C, ∀ oth : V, (oth = z ∨ oth = u) → ¬ G.Adj v oth → s - 1 ≤ (G.neighborFinset v ∩ C).card := by
        intro C hzC huC hnoC v hvC oth hoth hno_oth
        have hvz : v ≠ z := fun h => hzC (h ▸ hvC)
        let keep : V := if oth = z then u else z
        have hsub : G.neighborFinset v ⊆ insert keep (G.neighborFinset v ∩ C) := fun w hw => by
          have hvw := (G.mem_neighborFinset v w).mp hw
          by_cases hwC : w ∈ C; exact mem_insert_of_mem (mem_inter.mpr ⟨hw, hwC⟩)
          by_cases hwz : w = z
          · rcases hoth with rfl | rfl; exact absurd (hwz ▸ hvw) hno_oth
            dsimp only [keep]; rw [if_neg huz]; exact hwz ▸ mem_insert_self _ _
          by_cases hwu : w = u
          · rcases hoth with rfl | rfl; dsimp only [keep]; rw [if_pos rfl]; exact hwu ▸ mem_insert_self _ _
            exact absurd (hwu ▸ hvw) hno_oth
          exact absurd hvw (hnoC v hvC w hwz hwu hwC)
        have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
        have h1 := (card_le_card hsub).trans (card_insert_le _ _); omega
      have hgetD1_sing : ∀ w1 ∈ C1, C1.card = s → s - 1 ≤ (G.neighborFinset w1 ∩ C1).card →
          ∃ D1 ⊆ C1, w1 ∈ D1 ∧ D1.card ≤ 1 ∧ IsConnectedSet G D1 ∧
            ∀ v ∈ C1, v ∈ D1 ∨ ∃ d ∈ D1, G.Adj d v := fun w1 hw1 hCs hdeg => by
        have hsub : G.neighborFinset w1 ∩ C1 ⊆ C1.erase w1 := fun x hx =>
          mem_erase.mpr ⟨((G.mem_neighborFinset w1 x).mp (mem_inter.mp hx).1).ne.symm, (mem_inter.mp hx).2⟩
        have heq : G.neighborFinset w1 ∩ C1 = C1.erase w1 := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hw1]; omega)
        refine ⟨{w1}, singleton_subset_iff.mpr hw1, mem_singleton_self _, by simp,
          ⟨⟨w1, mem_singleton_self _⟩, fun a ha b hb => by rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact rIn_refl G _ (mem_singleton_self _)⟩,
          fun v hv => ?_⟩
        by_cases hvw : v = w1; exact Or.inl (hvw ▸ mem_singleton_self _)
        exact Or.inr ⟨w1, mem_singleton_self _, (G.mem_neighborFinset w1 v).mp (mem_inter.mp (heq ▸ mem_erase.mpr ⟨hvw, hv⟩)).1⟩
      have hgetD1_gen : ∀ w1 ∈ C1, ∃ D1 ⊆ C1, w1 ∈ D1 ∧ D1.card ≤ (if C1.card ≤ s + 1 then 2 else 3) ∧ IsConnectedSet G D1 ∧
          ∀ v ∈ C1, v ∈ D1 ∨ ∃ d ∈ D1, G.Adj d v := fun w1 hw1 => by
        rcases hpair with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
        · by_cases h8 : C1.card ≤ 8
          · rw [if_pos h8]; exact (conn_dom_of_deg5 G C1 w1 hw1 hdegC1).1 h8
          · exfalso; omega
        · by_cases h8 : C1.card ≤ 8
          · rw [if_pos h8]; exact (conn_dom_of_deg5 G C1 w1 hw1 hdegC1).1 h8
          · rw [if_neg h8]; exact (conn_dom_of_deg5 G C1 w1 hw1 hdegC1).2.1 (by omega)
        · by_cases h9 : C1.card ≤ 9
          · rw [if_pos h9]; exact (conn_dom_of_deg6 G C1 w1 hw1 hdegC1).1 h9
          · rw [if_neg h9]; exact (conn_dom_of_deg6 G C1 w1 hw1 hdegC1).2.1 (by omega)
        · by_cases h9 : C1.card ≤ 9
          · rw [if_pos h9]; exact (conn_dom_of_deg6 G C1 w1 hw1 hdegC1).1 h9
          · rw [if_neg h9]; exact (conn_dom_of_deg6 G C1 w1 hw1 hdegC1).2.1 (by omega)
        · by_cases h10 : C1.card ≤ 10
          · rw [if_pos h10]; exact (conn_dom_of_deg7 G C1 w1 hw1 hdegC1).1 h10
          · rw [if_neg h10]; exact conn_dom_deg7_11_12 G C1 w1 hw1 (by omega) hdegC1
      have hgetC0 : ∀ w0 ∈ C0, G.Adj u w0 ∨ G.Adj z w0 →
          (∃ D0 ⊆ C0, w0 ∈ D0 ∧ D0.card ≤ Δ - (if C1.card = s then 3 else if C1.card ≤ s + 1 then 4 else 5) ∧ IsConnectedSet G D0 ∧
              ∀ v ∈ C0, v ∈ D0 ∨ ∃ d ∈ D0, G.Adj d v) ∨
          (C1.card ≤ s + 1 ∧ ∃ Df : Finset V, Df.card ≤ Δ - 2 ∧ IsConnectedSet G Df ∧ u ∈ Df ∧ z ∈ Df ∧
              ∀ v ∈ C0, v ∈ Df ∨ ∃ d ∈ Df, G.Adj d v) := fun w0 hw0 hw0uz => by
        rcases hpair with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
        · by_cases h7 : C1.card = 7
          · rw [if_pos h7]
            rcases (conn_dom_of_deg5 G C0 w0 hw0 hdegC0).2.2 (by omega) with ⟨D0, h1, h2, h3, h4, h5⟩ | ⟨x, hxC0, hxdom⟩
            · exact Or.inl ⟨D0, h1, h2, by omega, h4, h5⟩
            · rcases k1_split_2s_sub2_resolve G z u (s := 7) (Or.inl rfl) hrest C0 C1 hz0 hu0 hpart hno01 (by omega) hdegC0 w0 x hw0 hxC0 hxdom with
                ⟨D0, h1, h2, h3, h4, h5⟩ | ⟨Df, h1, h2, h3, h4, h5⟩
              · exact Or.inl ⟨D0, h1, h2, by omega, h4, h5⟩
              · exact Or.inr ⟨by omega, Df, by omega, h2, h3, h4, h5⟩
          · rw [if_neg h7, if_pos (by omega : C1.card ≤ 8)]
            obtain ⟨D0, h1, h2, h3, h4, h5⟩ := (conn_dom_of_deg5 G C0 w0 hw0 hdegC0).2.1 (by omega)
            exact Or.inl ⟨D0, h1, h2, by omega, h4, h5⟩
        · by_cases h7 : C1.card = 7
          · rw [if_pos h7]
            rcases conn_dom_deg5_13 G z u huz hrest C0 C1 hz0 hu0 hpart hno01 (by omega) hdegC0 w0 hw0 hw0uz with
              ⟨D0, h1, h2, h3, h4, h5⟩ | ⟨Df, h1, h2, h3, h4, h5⟩
            · exact Or.inl ⟨D0, h1, h2, by omega, h4, h5⟩
            · exact Or.inr ⟨by omega, Df, by omega, h2, h3, h4, h5⟩
          · rw [if_neg h7]
            by_cases h8 : C1.card = 8
            · rw [if_pos (by omega : C1.card ≤ 8)]
              rcases (conn_dom_of_deg5 G C0 w0 hw0 hdegC0).2.2 (by omega) with ⟨D0, h1, h2, h3, h4, h5⟩ | ⟨x, hxC0, hxdom⟩
              · exact Or.inl ⟨D0, h1, h2, by omega, h4, h5⟩
              · rcases k1_split_2s_sub2_resolve G z u (s := 7) (Or.inl rfl) hrest C0 C1 hz0 hu0 hpart hno01 (by omega) hdegC0 w0 x hw0 hxC0 hxdom with
                  ⟨D0, h1, h2, h3, h4, h5⟩ | ⟨Df, h1, h2, h3, h4, h5⟩
                · exact Or.inl ⟨D0, h1, h2, by omega, h4, h5⟩
                · exact Or.inr ⟨by omega, Df, by omega, h2, h3, h4, h5⟩
            · rw [if_neg (by omega : ¬ C1.card ≤ 8)]
              obtain ⟨D0, h1, h2, h3, h4, h5⟩ := (conn_dom_of_deg5 G C0 w0 hw0 hdegC0).2.1 (by omega)
              exact Or.inl ⟨D0, h1, h2, by omega, h4, h5⟩
        · by_cases h8 : C1.card = 8
          · rw [if_pos h8]
            rcases (conn_dom_of_deg6 G C0 w0 hw0 hdegC0).2.2.2 (by omega) with ⟨D0, h1, h2, h3, h4, h5⟩ | ⟨x, hxC0, hxdom⟩
            · exact Or.inl ⟨D0, h1, h2, by omega, h4, h5⟩
            · rcases k1_split_2s_sub2_resolve G z u (s := 8) (Or.inr (Or.inl rfl)) hrest C0 C1 hz0 hu0 hpart hno01 (by omega) hdegC0 w0 x hw0 hxC0 hxdom with
                ⟨D0, h1, h2, h3, h4, h5⟩ | ⟨Df, h1, h2, h3, h4, h5⟩
              · exact Or.inl ⟨D0, h1, h2, by omega, h4, h5⟩
              · exact Or.inr ⟨by omega, Df, by omega, h2, h3, h4, h5⟩
          · rw [if_neg h8]
            by_cases h9 : C1.card = 9
            · rw [if_pos (by omega : C1.card ≤ 9)]
              obtain ⟨D0, h1, h2, h3, h4, h5⟩ := (conn_dom_of_deg6 G C0 w0 hw0 hdegC0).2.2.1 (by omega)
              exact Or.inl ⟨D0, h1, h2, by omega, h4, h5⟩
            · rw [if_neg (by omega : ¬ C1.card ≤ 9)]
              obtain ⟨D0, h1, h2, h3, h4, h5⟩ := (conn_dom_of_deg6 G C0 w0 hw0 hdegC0).2.1 (by omega)
              exact Or.inl ⟨D0, h1, h2, by omega, h4, h5⟩
        · by_cases h8 : C1.card = 8
          · rw [if_pos h8]
            rcases conn_dom_deg6_15 G z u huz hrest C0 C1 hz0 hu0 hpart hno01 (by omega) hdegC0 w0 hw0 hw0uz with
              ⟨D0, h1, h2, h3, h4, h5⟩ | ⟨Df, h1, h2, h3, h4, h5⟩
            · exact Or.inl ⟨D0, h1, h2, by omega, h4, h5⟩
            · exact Or.inr ⟨by omega, Df, by omega, h2, h3, h4, h5⟩
          · rw [if_neg h8]
            by_cases h9 : C1.card = 9
            · rw [if_pos (by omega : C1.card ≤ 9)]
              rcases (conn_dom_of_deg6 G C0 w0 hw0 hdegC0).2.2.2 (by omega) with ⟨D0, h1, h2, h3, h4, h5⟩ | ⟨x, hxC0, hxdom⟩
              · exact Or.inl ⟨D0, h1, h2, by omega, h4, h5⟩
              · rcases k1_split_2s_sub2_resolve G z u (s := 8) (Or.inr (Or.inl rfl)) hrest C0 C1 hz0 hu0 hpart hno01 (by omega) hdegC0 w0 x hw0 hxC0 hxdom with
                  ⟨D0, h1, h2, h3, h4, h5⟩ | ⟨Df, h1, h2, h3, h4, h5⟩
                · exact Or.inl ⟨D0, h1, h2, by omega, h4, h5⟩
                · exact Or.inr ⟨by omega, Df, by omega, h2, h3, h4, h5⟩
            · rw [if_neg (by omega : ¬ C1.card ≤ 9)]
              by_cases h10 : C1.card = 10
              · obtain ⟨D0, h1, h2, h3, h4, h5⟩ := (conn_dom_of_deg6 G C0 w0 hw0 hdegC0).2.2.1 (by omega)
                exact Or.inl ⟨D0, h1, h2, by omega, h4, h5⟩
              · obtain ⟨D0, h1, h2, h3, h4, h5⟩ := (conn_dom_of_deg6 G C0 w0 hw0 hdegC0).2.1 (by omega)
                exact Or.inl ⟨D0, h1, h2, by omega, h4, h5⟩
        · by_cases h9 : C1.card = 9
          · rw [if_pos h9]
            rcases (conn_dom_of_deg7 G C0 w0 hw0 hdegC0).2.2.2 (by omega) with ⟨D0, h1, h2, h3, h4, h5⟩ | ⟨x, hxC0, hxdom⟩
            · exact Or.inl ⟨D0, h1, h2, by omega, h4, h5⟩
            · rcases k1_split_2s_sub2_resolve G z u (s := 9) (Or.inr (Or.inr rfl)) hrest C0 C1 hz0 hu0 hpart hno01 (by omega) hdegC0 w0 x hw0 hxC0 hxdom with
                ⟨D0, h1, h2, h3, h4, h5⟩ | ⟨Df, h1, h2, h3, h4, h5⟩
              · exact Or.inl ⟨D0, h1, h2, by omega, h4, h5⟩
              · exact Or.inr ⟨by omega, Df, by omega, h2, h3, h4, h5⟩
          · rw [if_neg h9]
            by_cases h10 : C1.card = 10
            · rw [if_pos (by omega : C1.card ≤ 10)]
              obtain ⟨D0, h1, h2, h3, h4, h5⟩ := (conn_dom_of_deg7 G C0 w0 hw0 hdegC0).2.2.1 (by omega)
              exact Or.inl ⟨D0, h1, h2, by omega, h4, h5⟩
            · rw [if_neg (by omega : ¬ C1.card ≤ 10)]
              obtain ⟨D0, h1, h2, h3, h4, h5⟩ := (conn_dom_of_deg7 G C0 w0 hw0 hdegC0).2.1 (by omega)
              exact Or.inl ⟨D0, h1, h2, by omega, h4, h5⟩
      have hclose_Dfull : ∀ (Df : Finset V) (w1 : V), w1 ∈ C1 → (G.Adj u w1 ∨ G.Adj z w1) →
          C1.card ≤ s + 1 → Df.card ≤ Δ - 2 → IsConnectedSet G Df → u ∈ Df → z ∈ Df →
          (∀ v ∈ C0, v ∈ Df ∨ ∃ d ∈ Df, G.Adj d v) → False := by
        intro Df w1 hw1 hw1uz hC1s1 hDfc hDfconn huDf hzDf hDfdom
        obtain ⟨D1, _, hw1D1, hD1c, hD1conn, hD1dom⟩ := hgetD1_gen w1 hw1
        rw [if_pos hC1s1] at hD1c
        let hub1 : V := if G.Adj u w1 then u else z
        have hhub1_Df : hub1 ∈ Df := by dsimp only [hub1]; split_ifs; exact huDf; exact hzDf
        have hhub1_w1 : G.Adj hub1 w1 := by dsimp only [hub1]; split_ifs with h; exact h; exact hw1uz.resolve_left h
        let D := Df ∪ D1
        have hDc : D.card ≤ Δ := by
          dsimp only [D]; have h1 := card_union_le Df D1; omega
        have hDconn : IsConnectedSet G D := hunion_conn Df D1 hub1 w1 hDfconn hD1conn hhub1_Df hw1D1 hhub1_w1
        refine hfinish D hDc hDconn fun v => ?_
        rcases hpart v with hvz | hvu | hv0 | hv1
        · exact ⟨z, mem_union_left _ hzDf, hvz ▸ mem_insert_self _ _⟩
        · exact ⟨u, mem_union_left _ huDf, hvu ▸ mem_insert_self _ _⟩
        · rcases hDfdom v hv0 with hvD | ⟨d, hdD, hdv⟩
          · exact ⟨v, mem_union_left _ hvD, mem_insert_self _ _⟩
          · exact ⟨d, mem_union_left _ hdD, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
        · rcases hD1dom v hv1 with hvD | ⟨d, hdD, hdv⟩
          · exact ⟨v, mem_union_right _ hvD, mem_insert_self _ _⟩
          · exact ⟨d, mem_union_right _ hdD, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
      have hsame : ∀ hub oth : V, (hub = u ∧ oth = z ∨ hub = z ∧ oth = u) →
          (∃ w0 ∈ C0, G.Adj hub w0) → (∃ w1 ∈ C1, G.Adj hub w1) → False := by
        intro hub oth hho ⟨w0, hw0, hhw0⟩ ⟨w1, hw1, hhw1⟩
        have hne_ho : hub ≠ oth := by rcases hho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huz; exact huz.symm
        have hoth_uz : oth = z ∨ oth = u := by rcases hho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl rfl; exact Or.inr rfl
        have hhub_uz : G.Adj u w0 ∨ G.Adj z w0 := by
          rcases hho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl hhw0; exact Or.inr hhw0
        have hhub_uz1 : G.Adj u w1 ∨ G.Adj z w1 := by
          rcases hho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl hhw1; exact Or.inr hhw1
        have hpart_ho : ∀ v : V, v = oth ∨ v = hub ∨ v ∈ C0 ∨ v ∈ C1 := fun v => by
          rcases hho with ⟨hhu, hoz⟩ | ⟨hhz, hou⟩
          · rw [hhu, hoz]; exact hpart v
          · rw [hhz, hou]; rcases hpart v with h | h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))
        rcases hgetC0 w0 hw0 hhub_uz with ⟨D0, _, hw0D0, hD0c, hD0conn, hD0dom⟩ | ⟨hC1s1, Df, hDfc, hDfconn, huDf, hzDf, hDfdom⟩
        · by_cases hdom_oth : G.Adj hub oth ∨ G.Adj w0 oth ∨ G.Adj w1 oth
          · obtain ⟨D1, _, hw1D1, hD1c, hD1conn, hD1dom⟩ := hgetD1_gen w1 hw1
            let D := insert hub D0 ∪ D1
            have hDc : D.card ≤ Δ := by
              dsimp only [D]; have c1 := card_union_le (insert hub D0) D1; have c2 := card_insert_le hub D0
              by_cases hs1 : C1.card = s
              · have hs1' : C1.card ≤ s + 1 := by omega
                rw [if_pos hs1] at hD0c; rw [if_pos hs1'] at hD1c; omega
              · by_cases hs2 : C1.card ≤ s + 1
                · rw [if_neg hs1, if_pos hs2] at hD0c; rw [if_pos hs2] at hD1c; omega
                · rw [if_neg hs1, if_neg hs2] at hD0c; rw [if_neg hs2] at hD1c; omega
            have hDconn : IsConnectedSet G D :=
              hunion_conn (insert hub D0) D1 hub w1 (isConnectedSet_insert_of_adj G hD0conn hw0D0 hhw0) hD1conn
                (mem_insert_self _ _) hw1D1 hhw1
            refine hfinish D hDc hDconn fun v => ?_
            rcases hpart_ho v with hvo | hvh | hv0 | hv1
            · rcases hdom_oth with h1 | h2 | h3
              · exact ⟨hub, mem_union_left _ (mem_insert_self _ _), mem_insert_of_mem ((G.mem_neighborFinset v hub).mpr (hvo ▸ h1.symm))⟩
              · exact ⟨w0, mem_union_left _ (mem_insert_of_mem hw0D0), mem_insert_of_mem ((G.mem_neighborFinset v w0).mpr (hvo ▸ h2.symm))⟩
              · exact ⟨w1, mem_union_right _ hw1D1, mem_insert_of_mem ((G.mem_neighborFinset v w1).mpr (hvo ▸ h3.symm))⟩
            · exact ⟨hub, mem_union_left _ (mem_insert_self _ _), hvh ▸ mem_insert_self _ _⟩
            · rcases hD0dom v hv0 with hvD | ⟨d, hdD, hdv⟩
              · exact ⟨v, mem_union_left _ (mem_insert_of_mem hvD), mem_insert_self _ _⟩
              · exact ⟨d, mem_union_left _ (mem_insert_of_mem hdD), mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
            · rcases hD1dom v hv1 with hvD | ⟨d, hdD, hdv⟩
              · exact ⟨v, mem_union_right _ hvD, mem_insert_self _ _⟩
              · exact ⟨d, mem_union_right _ hdD, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
          · push Not at hdom_oth
            have hdeg1_sm1 : s - 1 ≤ (G.neighborFinset w1 ∩ C1).card :=
              hdeg_sm1_of_not_adj C1 hz1 hu1 hnoC1 w1 hw1 oth hoth_uz hdom_oth.2.2
            have hD1_pair : ∃ D1 ⊆ C1, w1 ∈ D1 ∧ D1.card ≤ (if C1.card = s then 1 else if C1.card ≤ s + 1 then 2 else 3) ∧ IsConnectedSet G D1 ∧
                ∀ v ∈ C1, v ∈ D1 ∨ ∃ d ∈ D1, G.Adj d v := by
              by_cases hs1 : C1.card = s
              · rw [if_pos hs1]; exact hgetD1_sing w1 hw1 hs1 hdeg1_sm1
              · rw [if_neg hs1]; obtain ⟨D1, h1, h2, h3, h4, h5⟩ := hgetD1_gen w1 hw1
                exact ⟨D1, h1, h2, h3, h4, h5⟩
            obtain ⟨D1, _, hw1D1, hD1c, hD1conn, hD1dom⟩ := hD1_pair
            let D' := insert hub D0 ∪ D1
            have hD'c : D'.card ≤ Δ - 1 := by
              dsimp only [D']; have c1 := card_union_le (insert hub D0) D1; have c2 := card_insert_le hub D0
              by_cases hs1 : C1.card = s
              · rw [if_pos hs1] at hD0c hD1c; omega
              · by_cases hs2 : C1.card ≤ s + 1
                · rw [if_neg hs1, if_pos hs2] at hD0c hD1c; omega
                · rw [if_neg hs1, if_neg hs2] at hD0c hD1c; omega
            have hD'conn : IsConnectedSet G D' :=
              hunion_conn (insert hub D0) D1 hub w1 (isConnectedSet_insert_of_adj G hD0conn hw0D0 hhw0) hD1conn
                (mem_insert_self _ _) hw1D1 hhw1
            have hD'_dom : ∀ v : V, v ≠ oth → v ∈ D' ∨ ∃ d ∈ D', G.Adj d v := fun v hvo => by
              rcases hpart_ho v with h | hvh | hv0 | hv1
              · exact absurd h hvo
              · exact Or.inl (mem_union_left _ (hvh ▸ mem_insert_self _ _))
              · rcases hD0dom v hv0 with hvD | ⟨d, hdD, hdv⟩
                · exact Or.inl (mem_union_left _ (mem_insert_of_mem hvD))
                · exact Or.inr ⟨d, mem_union_left _ (mem_insert_of_mem hdD), hdv⟩
              · rcases hD1dom v hv1 with hvD | ⟨d, hdD, hdv⟩
                · exact Or.inl (mem_union_right _ hvD)
                · exact Or.inr ⟨d, mem_union_right _ hdD, hdv⟩
            obtain ⟨a, ha, b, _, hab⟩ := exists_edge_leaving_k1 G hConn ({oth} : Finset V) ⟨oth, mem_singleton_self oth⟩
              ⟨hub, mem_sdiff.mpr ⟨mem_univ hub, fun h => hne_ho (mem_singleton.mp h)⟩⟩
            have hob : G.Adj oth b := (mem_singleton.mp ha) ▸ hab
            let D := insert b D'
            have hDc : D.card ≤ Δ := by dsimp only [D]; have := card_insert_le b D'; omega
            have hDconn : IsConnectedSet G D := by
              rcases hD'_dom b hob.ne.symm with hbD | ⟨d, hdD, hdb⟩
              · dsimp only [D]; rw [insert_eq_of_mem hbD]; exact hD'conn
              · exact isConnectedSet_insert_of_adj G hD'conn hdD hdb.symm
            refine hfinish D hDc hDconn fun v => ?_
            by_cases hvo : v = oth
            · exact ⟨b, mem_insert_self _ _, mem_insert_of_mem ((G.mem_neighborFinset v b).mpr (hvo ▸ hob))⟩
            · rcases hD'_dom v hvo with hvD | ⟨d, hdD, hdv⟩
              · exact ⟨v, mem_insert_of_mem hvD, mem_insert_self _ _⟩
              · exact ⟨d, mem_insert_of_mem hdD, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
        · exact hclose_Dfull Df w1 hw1 hhub_uz1 hC1s1 hDfc hDfconn huDf hzDf hDfdom
      by_cases hu01 : (∃ w0 ∈ C0, G.Adj u w0) ∧ (∃ w1 ∈ C1, G.Adj u w1)
      · exact hsame u z (Or.inl ⟨rfl, rfl⟩) hu01.1 hu01.2
      · by_cases hz01 : (∃ w0 ∈ C0, G.Adj z w0) ∧ (∃ w1 ∈ C1, G.Adj z w1)
        · exact hsame z u (Or.inr ⟨rfl, rfl⟩) hz01.1 hz01.2
        · obtain ⟨w0, hw0, hw0uz⟩ := hex_C0_uz
          obtain ⟨w1, hw1, hw1uz⟩ := hex_C1_uz
          have hcross : ∀ (h0 h1 : V), (h0 = u ∧ h1 = z ∨ h0 = z ∧ h1 = u) →
              G.Adj h0 w0 → G.Adj h1 w1 → (∀ w ∈ C0, ¬ G.Adj h1 w) → (∀ w ∈ C1, ¬ G.Adj h0 w) → False := by
            intro h0 h1 h01 hh0w0 hh1w1 hno_h1C0 hno_h0C1
            have hh0_uz : h0 = z ∨ h0 = u := by rcases h01 with ⟨h0u, _⟩ | ⟨h0z, _⟩; exact Or.inr h0u; exact Or.inl h0z
            have hh0_uz_w0 : G.Adj u w0 ∨ G.Adj z w0 := by
              rcases h01 with ⟨h0u, _⟩ | ⟨h0z, _⟩; exact Or.inl (h0u ▸ hh0w0); exact Or.inr (h0z ▸ hh0w0)
            have hh1_uz_w1 : G.Adj u w1 ∨ G.Adj z w1 := by
              rcases h01 with ⟨_, h1z⟩ | ⟨_, h1u⟩; exact Or.inr (h1z ▸ hh1w1); exact Or.inl (h1u ▸ hh1w1)
            have hne01 : h0 ≠ h1 := by rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huz; exact huz.symm
            have hpart01 : ∀ v : V, v = h1 ∨ v = h0 ∨ v ∈ C0 ∨ v ∈ C1 := fun v => by
              rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hpart v
              · rcases hpart v with h | h | h | h
                · exact Or.inr (Or.inl h)
                · exact Or.inl h
                · exact Or.inr (Or.inr (Or.inl h))
                · exact Or.inr (Or.inr (Or.inr h))
            have hh1_not0 : h1 ∉ C0 := by rcases h01 with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hz0; exact hu0
            have hh0h1 : G.Adj h0 h1 := by
              obtain ⟨a, ha, b, hbNot, hab⟩ := exists_edge_leaving_k1 G hConn (insert h0 C0) ⟨h0, mem_insert_self _ _⟩
                ⟨h1, mem_sdiff.mpr ⟨mem_univ h1, fun h => (mem_insert.mp h).elim hne01.symm hh1_not0⟩⟩
              have hbh1 : b = h1 := by
                rcases hpart01 b with h | h | hb0 | hb1
                · exact h
                · exact absurd (h ▸ mem_insert_self _ _) hbNot
                · exact absurd (mem_insert_of_mem hb0) hbNot
                · rcases mem_insert.mp ha with ha0 | haC0
                  · exact absurd (ha0 ▸ hab) (hno_h0C1 b hb1)
                  · exact absurd hab (hno01 a haC0 b hb1)
              rcases mem_insert.mp ha with ha0 | haC0
              · exact ha0 ▸ hbh1 ▸ hab
              · exact absurd (hbh1 ▸ hab).symm (hno_h1C0 a haC0)
            have hdeg1_sm1 : s - 1 ≤ (G.neighborFinset w1 ∩ C1).card :=
              hdeg_sm1_of_not_adj C1 hz1 hu1 hnoC1 w1 hw1 h0 hh0_uz (fun h => hno_h0C1 w1 hw1 h.symm)
            rcases hgetC0 w0 hw0 hh0_uz_w0 with ⟨D0, _, hw0D0, hD0c, hD0conn, hD0dom⟩ | ⟨hC1s1, Df, hDfc, hDfconn, huDf, hzDf, hDfdom⟩
            · have hD1_pair : ∃ D1 ⊆ C1, w1 ∈ D1 ∧ D1.card ≤ (if C1.card = s then 1 else if C1.card ≤ s + 1 then 2 else 3) ∧ IsConnectedSet G D1 ∧
                  ∀ v ∈ C1, v ∈ D1 ∨ ∃ d ∈ D1, G.Adj d v := by
                by_cases hs1 : C1.card = s
                · rw [if_pos hs1]; exact hgetD1_sing w1 hw1 hs1 hdeg1_sm1
                · rw [if_neg hs1]; obtain ⟨D1, h1, h2, h3, h4, h5⟩ := hgetD1_gen w1 hw1
                  exact ⟨D1, h1, h2, h3, h4, h5⟩
              obtain ⟨D1, _, hw1D1, hD1c, hD1conn, hD1dom⟩ := hD1_pair
              let D := insert h0 D0 ∪ insert h1 D1
              have hDc : D.card ≤ Δ := by
                dsimp only [D]; have huni := card_union_le (insert h0 D0) (insert h1 D1)
                have c2 := card_insert_le h0 D0; have c3 := card_insert_le h1 D1
                by_cases hs1 : C1.card = s
                · rw [if_pos hs1] at hD0c hD1c; omega
                · by_cases hs2 : C1.card ≤ s + 1
                  · rw [if_neg hs1, if_pos hs2] at hD0c hD1c; omega
                  · rw [if_neg hs1, if_neg hs2] at hD0c hD1c; omega
              have hDconn : IsConnectedSet G D := hunion_conn (insert h0 D0) (insert h1 D1) h0 h1
                (isConnectedSet_insert_of_adj G hD0conn hw0D0 hh0w0)
                (isConnectedSet_insert_of_adj G hD1conn hw1D1 hh1w1)
                (mem_insert_self _ _) (mem_insert_self _ _) hh0h1
              refine hfinish D hDc hDconn fun v => ?_
              rcases hpart01 v with hv1' | hv0' | hv0 | hv1
              · exact ⟨h1, mem_union_right _ (mem_insert_self _ _), hv1' ▸ mem_insert_self _ _⟩
              · exact ⟨h0, mem_union_left _ (mem_insert_self _ _), hv0' ▸ mem_insert_self _ _⟩
              · rcases hD0dom v hv0 with hvD | ⟨d, hdD, hdv⟩
                · exact ⟨v, mem_union_left _ (mem_insert_of_mem hvD), mem_insert_self _ _⟩
                · exact ⟨d, mem_union_left _ (mem_insert_of_mem hdD), mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
              · rcases hD1dom v hv1 with hvD | ⟨d, hdD, hdv⟩
                · exact ⟨v, mem_union_right _ (mem_insert_of_mem hvD), mem_insert_self _ _⟩
                · exact ⟨d, mem_union_right _ (mem_insert_of_mem hdD), mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
            · exact hclose_Dfull Df w1 hw1 hh1_uz_w1 hC1s1 hDfc hDfconn huDf hzDf hDfdom
          rcases hw0uz with huw0 | hzw0
          · have hnot_uC1 : ∀ w ∈ C1, ¬ G.Adj u w := fun w hw huw => hu01 ⟨⟨w0, hw0, huw0⟩, ⟨w, hw, huw⟩⟩
            have hzw1 : G.Adj z w1 := hw1uz.elim (fun h => absurd h (hnot_uC1 w1 hw1)) id
            have hnot_zC0 : ∀ w ∈ C0, ¬ G.Adj z w := fun w hw hzw => hz01 ⟨⟨w, hw, hzw⟩, ⟨w1, hw1, hzw1⟩⟩
            exact hcross u z (Or.inl ⟨rfl, rfl⟩) huw0 hzw1 hnot_zC0 hnot_uC1
          · have hnot_zC1 : ∀ w ∈ C1, ¬ G.Adj z w := fun w hw hzw => hz01 ⟨⟨w0, hw0, hzw0⟩, ⟨w, hw, hzw⟩⟩
            have huw1 : G.Adj u w1 := hw1uz.elim id (fun h => absurd h (hnot_zC1 w1 hw1))
            have hnot_uC0 : ∀ w ∈ C0, ¬ G.Adj u w := fun w hw huw => hu01 ⟨⟨w, hw, huw⟩, ⟨w1, hw1, huw1⟩⟩
            exact hcross z u (Or.inr ⟨rfl, rfl⟩) hzw0 huw1 hnot_uC0 hnot_zC1

private lemma delZ_largeD_k1 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ : ℕ}
    (hpair : (s = 7 ∧ (Δ = 7 ∨ Δ = 8)) ∨ (s = 8 ∧ (Δ = 8 ∨ Δ = 9)) ∨ (s = 9 ∧ Δ = 9))
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (hLs : Ls G < 2 * (s : ℝ))
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 1)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    IsTraceable G := by
  classical
  obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hScard
  have huz : u ≠ z := fun h => hzS (h ▸ mem_singleton_self u)
  let C0 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ ({u} : Finset V), f ⟨w, h⟩ = 0)
  let C1 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ ({u} : Finset V), f ⟨w, h⟩ = 1)
  have hz0 : z ∉ C0 := fun h => by simp only [C0, mem_filter] at h; exact h.2.choose.1 rfl
  have hz1 : z ∉ C1 := fun h => by simp only [C1, mem_filter] at h; exact h.2.choose.1 rfl
  have hu0 : u ∉ C0 := fun h => by simp only [C0, mem_filter] at h; exact h.2.choose.2 (mem_singleton_self u)
  have hu1 : u ∉ C1 := fun h => by simp only [C1, mem_filter] at h; exact h.2.choose.2 (mem_singleton_self u)
  have hdisj : Disjoint C0 C1 := by
    rw [Finset.disjoint_left]; intro w h0 h1
    simp only [C0, C1, mem_filter, mem_univ, true_and] at h0 h1
    exact absurd (h0.choose_spec.symm.trans h1.choose_spec) (by decide)
  have hpart : ∀ v : V, v = z ∨ v = u ∨ v ∈ C0 ∨ v ∈ C1 := fun v => by
    by_cases hvz : v = z; exact Or.inl hvz
    by_cases hvu : v = u; exact Or.inr (Or.inl hvu)
    have hvn : v ∉ ({u} : Finset V) := fun h => hvu (mem_singleton.mp h)
    have hv2 : (f ⟨v, hvz, hvn⟩).val = 0 ∨ (f ⟨v, hvz, hvn⟩).val = 1 := by
      have := (f ⟨v, hvz, hvn⟩).isLt; omega
    rcases hv2 with h0 | h1
    · exact Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvn⟩, show f ⟨v, hvz, hvn⟩ = 0 from Fin.ext h0⟩)))
    · exact Or.inr (Or.inr (Or.inr (mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvn⟩, show f ⟨v, hvz, hvn⟩ = 1 from Fin.ext h1⟩)))
  have hno01 : ∀ a ∈ C0, ∀ b ∈ C1, ¬ G.Adj a b := fun a ha b hb hadj => by
    simp only [C0, C1, mem_filter, mem_univ, true_and] at ha hb
    obtain ⟨ha', e0⟩ := ha; obtain ⟨hb', e1⟩ := hb
    exact absurd (e0.symm.trans ((hno ⟨a, ha'⟩ ⟨b, hb'⟩ hadj).trans e1)) (by decide)
  have hC0_min : ∀ v ∈ C0, s - 2 ≤ (G.neighborFinset v ∩ C0).card := fun v hv => by
    have hsub : G.neighborFinset v ⊆ insert z (insert u (G.neighborFinset v ∩ C0)) := fun y hy => by
      have hadj := (G.mem_neighborFinset v y).mp hy
      rcases hpart y with hzz | huu | hy0 | hy1
      · rw [hzz]; exact mem_insert_self _ _
      · rw [huu]; exact mem_insert_of_mem (mem_insert_self _ _)
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hy, hy0⟩))
      · exact absurd hadj (hno01 v hv y hy1)
    have h1 := (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) _))
    have hdeg := hrest v (fun h => hz0 (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hC1_min : ∀ v ∈ C1, s - 2 ≤ (G.neighborFinset v ∩ C1).card := fun v hv => by
    have hsub : G.neighborFinset v ⊆ insert z (insert u (G.neighborFinset v ∩ C1)) := fun y hy => by
      have hadj := (G.mem_neighborFinset v y).mp hy
      rcases hpart y with hzz | huu | hy0 | hy1
      · rw [hzz]; exact mem_insert_self _ _
      · rw [huu]; exact mem_insert_of_mem (mem_insert_self _ _)
      · exact absurd hadj.symm (hno01 y hy0 v hv)
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hy, hy1⟩))
    have h1 := (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) _))
    have hdeg := hrest v (fun h => hz1 (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hC0_ge : s - 1 ≤ C0.card := by
    obtain ⟨w, hw⟩ := hf 0
    have hwC0 : w.1 ∈ C0 := mem_filter.mpr ⟨mem_univ w.1, w.2, hw⟩
    have hsub : G.neighborFinset w.1 ∩ C0 ⊆ C0.erase w.1 := fun y hy =>
      mem_erase.mpr ⟨((G.mem_neighborFinset w.1 y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
    have h1 := card_le_card hsub; rw [card_erase_of_mem hwC0] at h1
    have := hC0_min w.1 hwC0; omega
  have hC1_ge : s - 1 ≤ C1.card := by
    obtain ⟨w, hw⟩ := hf 1
    have hwC1 : w.1 ∈ C1 := mem_filter.mpr ⟨mem_univ w.1, w.2, hw⟩
    have hsub : G.neighborFinset w.1 ∩ C1 ⊆ C1.erase w.1 := fun y hy =>
      mem_erase.mpr ⟨((G.mem_neighborFinset w.1 y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
    have h1 := card_le_card hsub; rw [card_erase_of_mem hwC1] at h1
    have := hC1_min w.1 hwC1; omega
  by_cases hle : C1.card ≤ C0.card
  · exact delZ_largeD_k1_ordered G hConn z u huz hpair hn hrest hdz hLs C0 C1 hz0 hz1 hu0 hu1
      hdisj hpart hno01 hC0_ge hC1_ge hle hC0_min hC1_min
  · exact delZ_largeD_k1_ordered G hConn z u huz hpair hn hrest hdz hLs C1 C0 hz1 hz0 hu1 hu0
      hdisj.symm (fun v => by rcases hpart v with h | h | h | h <;> tauto)
      (fun a ha b hb h => hno01 b hb a ha h.symm) hC1_ge hC0_ge (by omega) hC1_min hC0_min

/-! ### Section 2: `2 ≤ k ≤ s - 2` (`k_mid`) Closure -/

private lemma connected_union_clique_ld (G : SimpleGraph V) (z w₀ : V) (B D : Finset V)
    (hB : (G.induce (B : Set V)).Connected) (hzB : z ∈ B) (hwB : w₀ ∈ B)
    (hadj : ∃ d ∈ D, G.Adj z d ∨ G.Adj w₀ d)
    (hDcl : ∀ d ∈ D, ∀ d' ∈ D, d = d' ∨ G.Adj d d') :
    (G.induce ((B ∪ D : Finset V) : Set V)).Connected := by
  obtain ⟨d₀, hd₀D, hd₀adj⟩ := hadj
  have hBD1 : (G.induce ((insert d₀ B : Finset V) : Set V)).Connected := by
    rcases hd₀adj with hzd | hwd
    · exact connected_insert_of_adj G B hB d₀ z hzB hzd
    · exact connected_insert_of_adj G B hB d₀ w₀ hwB hwd
  have hstep_all : ∀ E : Finset V, E ⊆ D → (G.induce ((insert d₀ B ∪ E : Finset V) : Set V)).Connected := by
    intro E; induction E using Finset.induction_on with
    | empty => intro _; rw [union_empty]; exact hBD1
    | @insert a E ha ih =>
      intro hsub
      have hprev := ih (fun x hx => hsub (mem_insert_of_mem hx))
      have haD : a ∈ D := hsub (mem_insert_self _ _)
      rw [Finset.union_insert]
      rcases hDcl d₀ hd₀D a haD with hda0 | hda
      · rw [← hda0, insert_eq_of_mem (mem_union_left _ (mem_insert_self _ _))]; exact hprev
      · exact connected_insert_of_adj G (insert d₀ B ∪ E) hprev a d₀ (mem_union_left _ (mem_insert_self _ _)) hda
  have heq2 : insert d₀ B ∪ D = B ∪ D := by
    rw [Finset.insert_union, insert_eq_of_mem (mem_union_right _ hd₀D)]
  rw [← heq2]; exact hstep_all D (Subset.refl _)

private lemma delZ_largeD_k_mid (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ : ℕ}
    (hpair : (s = 7 ∧ (Δ = 7 ∨ Δ = 8)) ∨ (s = 8 ∧ (Δ = 8 ∨ Δ = 9)) ∨ (s = 9 ∧ Δ = 9))
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hLs : Ls G < 2 * (s : ℝ))
    (S : Finset V) (hzS : z ∉ S)
    (hSlo : 2 ≤ S.card) (hShi : S.card ≤ s - 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    False := by
  have hs7 : 7 ≤ s := by rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hΔ_lo : s ≤ Δ := by rcases hpair with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hΔ_hi : Δ ≤ s + 1 := by rcases hpair with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  let F : Fin (S.card + 1) → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hF_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (S.card + 1))) F := fun i _ j _ hij =>
    Finset.disjoint_left.mpr fun w h1 h2 => by
      obtain ⟨_, e1⟩ := (mem_filter.mp h1).2; obtain ⟨_, e2⟩ := (mem_filter.mp h2).2
      exact hij (e1.symm.trans e2)
  have hF_un : (Finset.univ.biUnion F) ∪ insert z S = Finset.univ := by
    ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hwz : w = z; exact Or.inr (Or.inl hwz)
    by_cases hwS : w ∈ S; exact Or.inr (Or.inr hwS)
    exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
  have hF_disj_zS : Disjoint (Finset.univ.biUnion F) (insert z S) := Finset.disjoint_left.mpr fun w h1 h2 => by
    obtain ⟨_, _, hwF⟩ := mem_biUnion.mp h1
    obtain ⟨⟨hwz, hwS⟩, _⟩ := (mem_filter.mp hwF).2
    rcases mem_insert.mp h2 with hwz' | hS; exact hwz hwz'; exact hwS hS
  have hF_sum : (∑ i : Fin (S.card + 1), (F i).card) + (S.card + 1) = Fintype.card V := by
    have h := congrArg Finset.card hF_un
    rw [card_union_of_disjoint hF_disj_zS, card_biUnion hF_disj, card_insert_of_notMem hzS, card_univ] at h
    omega
  have hF_ge : ∀ i : Fin (S.card + 1), s - S.card ≤ (F i).card := fun i => by
    obtain ⟨⟨w, hwz, hwS⟩, hfw⟩ := hf i
    have hwi : w ∈ F i := mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, hfw⟩
    have hsub : G.neighborFinset w ⊆ ((F i).erase w) ∪ insert z S := fun x hx => by
      have hadj := (G.mem_neighborFinset w x).mp hx
      by_cases hxz : x = z; exact mem_union_right _ (hxz ▸ mem_insert_self z S)
      by_cases hxS : x ∈ S; exact mem_union_right _ (mem_insert_of_mem hxS)
      exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
        (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩⟩)
    have hdeg := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_erase_of_mem hwi, card_insert_of_notMem hzS] at h1
    have hpos : 1 ≤ (F i).card := card_pos.mpr ⟨w, hwi⟩
    omega
  let ex_total : ℕ := ∑ i : Fin (S.card + 1), ((F i).card - (s - S.card))
  have hsum_split : ex_total + (S.card + 1) * (s - S.card) = ∑ i : Fin (S.card + 1), (F i).card := by
    have hadd : ∑ i : Fin (S.card + 1), ((F i).card - (s - S.card) + (s - S.card)) = ∑ i : Fin (S.card + 1), (F i).card :=
      sum_congr rfl fun i _ => Nat.sub_add_cancel (hF_ge i)
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hadd
    exact hadd
  have htight_adj : ∀ i : Fin (S.card + 1), (F i).card = s - S.card → ∀ w ∈ F i, ∀ x ∈ insert z S, G.Adj w x := fun i hi w hwi => by
    obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hwi).2
    have hsub : G.neighborFinset w ⊆ ((F i).erase w) ∪ insert z S := fun x hx => by
      have hadj := (G.mem_neighborFinset w x).mp hx
      by_cases hxz : x = z; exact mem_union_right _ (hxz ▸ mem_insert_self z S)
      by_cases hxS : x ∈ S; exact mem_union_right _ (mem_insert_of_mem hxS)
      exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
        (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩⟩)
    have hdisj : Disjoint ((F i).erase w) (insert z S) := Finset.disjoint_left.mpr fun x h1 h2 => by
      obtain ⟨⟨hxz, hxS⟩, _⟩ := (mem_filter.mp (mem_of_mem_erase h1)).2
      rcases mem_insert.mp h2 with hxz' | hS; exact hxz hxz'; exact hxS hS
    have hcard_rhs : (((F i).erase w) ∪ insert z S).card = s := by
      rw [card_union_of_disjoint hdisj, card_erase_of_mem hwi, card_insert_of_notMem hzS, hi]; omega
    have hdeg := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have heq : G.neighborFinset w = ((F i).erase w) ∪ insert z S := eq_of_subset_of_card_le hsub (by omega)
    intro x hx; exact (G.mem_neighborFinset w x).mp (heq ▸ mem_union_right _ hx)
  let Big : Finset (Fin (S.card + 1)) := Finset.univ.filter (fun i => s - S.card < (F i).card)
  have hsumB : ∑ i ∈ Big, ((F i).card - (s - S.card)) = ex_total := by
    refine sum_subset (subset_univ _) fun i _ hi => ?_
    have := hF_ge i; by_contra hne; exact hi (mem_filter.mpr ⟨mem_univ i, by omega⟩)
  have hBig_le_ex : Big.card ≤ ex_total := by
    calc Big.card = ∑ _i ∈ Big, 1 := by simp
      _ ≤ ∑ i ∈ Big, ((F i).card - (s - S.card)) := sum_le_sum fun i hi => by have := (mem_filter.mp hi).2; omega
      _ = ex_total := hsumB
  by_cases hS3 : 3 ≤ S.card
  · have hex_le_k : ex_total ≤ S.card := by
      by_cases h3 : S.card = 3
      · have hmul : (S.card + 1) * (s - S.card) = 4 * s - 12 := by rw [h3]; omega
        rw [hmul] at hsum_split; omega
      · have h4 : 4 ≤ S.card := by omega
        have hnn : 0 ≤ ((S.card : ℤ) - 2) * ((s : ℤ) - 2 - (S.card : ℤ)) := by
          have h1 : (2 : ℤ) ≤ S.card := by omega
          have h2 : (S.card : ℤ) ≤ (s : ℤ) - 2 := by omega
          nlinarith only [h1, h2]
        have hquad : 3 * s - 3 ≤ (S.card + 1) * (s - S.card) + (S.card + 1) := by
          zify [show 3 ≤ 3 * s by omega, show S.card ≤ s by omega]; nlinarith only [hnn]
        omega
    obtain ⟨i₀, hi₀⟩ := card_pos.mp (show 0 < (Finset.univ \ Big).card by
      rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin]; omega)
    have hi₀_tight : (F i₀).card = s - S.card := by
      have hnot := (mem_sdiff.mp hi₀).2; have hge := hF_ge i₀
      by_contra hne; exact hnot (mem_filter.mpr ⟨mem_univ i₀, by omega⟩)
    obtain ⟨w₀, hw₀⟩ := card_pos.mp (by omega : 0 < (F i₀).card)
    let D := insert w₀ (insert z S)
    have hD_card : D.card ≤ S.card + 2 := by
      dsimp only [D]; have c1 := card_insert_le w₀ (insert z S); rw [card_insert_of_notMem hzS] at c1; exact c1
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_star G w₀ (insert z S) fun x hx => htight_adj i₀ hi₀_tight w₀ hw₀ x hx
    let R := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
    have hR_empty : R = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro v hv
      have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
      have hvz : v ≠ z := fun h => hvnotD (h ▸ mem_insert_of_mem (mem_insert_self _ _))
      have hvS : v ∉ S := fun hS => hvnotD (mem_insert_of_mem (mem_insert_of_mem hS))
      let i := f ⟨v, hvz, hvS⟩
      have hvi : v ∈ F i := mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩
      have hNw_sub : G.neighborFinset v ⊆ (F i).erase v := fun x hx => by
        have hvx := (G.mem_neighborFinset v x).mp hx
        by_cases hxz : x = z; exact absurd (hxz ▸ hvx.symm) (hvno z (mem_insert_of_mem (mem_insert_self _ _)))
        by_cases hxS : x ∈ S; exact absurd hvx.symm (hvno x (mem_insert_of_mem (mem_insert_of_mem hxS)))
        exact mem_erase.mpr ⟨hvx.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
          (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hvx).symm⟩⟩
      have h1 := card_le_card hNw_sub; rw [card_erase_of_mem hvi] at h1
      have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
      have hle_ex : (F i).card - (s - S.card) ≤ ex_total :=
        single_le_sum (fun j _ => Nat.zero_le ((F j).card - (s - S.card))) (mem_univ i)
      omega
    have habs := cds_absorption G hConn D ⟨w₀, mem_insert_self _ _⟩ hD_conn
    have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by rw [hR_empty, card_empty]; omega
    have hreal : (2 * (s : ℝ)) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) := by exact_mod_cast h2s
    linarith
  · have hS2 : S.card = 2 := by omega
    have hex_eq : ex_total = Δ - s + 3 := by
      have hmul : (S.card + 1) * (s - S.card) = 3 * s - 6 := by rw [hS2]; omega
      omega
    by_cases htight : ∃ i₀ : Fin (S.card + 1), (F i₀).card = s - S.card
    · obtain ⟨i₀, hi₀_tight⟩ := htight
      obtain ⟨w₀, hw₀⟩ := card_pos.mp (by omega : 0 < (F i₀).card)
      have hzw₀ : G.Adj w₀ z := htight_adj i₀ hi₀_tight w₀ hw₀ z (mem_insert_self z S)
      have hi₀_nBig : i₀ ∉ Big := fun h => by have := (mem_filter.mp h).2; omega
      have hBig_le2 : Big.card ≤ 2 := by
        have hsub : Big ⊆ Finset.univ.erase i₀ := fun j hj => mem_erase.mpr ⟨fun h => hi₀_nBig (h ▸ hj), mem_univ j⟩
        have h1 := card_le_card hsub; rw [card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin] at h1; omega
      have hBig_ne : Big.Nonempty := by
        by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
        have h0 : ex_total = 0 := by rw [← hsumB, hemp, sum_empty]
        omega
      have hFib_step : ∀ j : Fin (S.card + 1), ∀ ex : ℕ, 1 ≤ ex → ex ≤ 4 → (F j).card = s - S.card + ex →
          ∃ (Dj : Finset V) (Rj : Finset V), Dj.card + Rj.card ≤ ex + 1 ∧ Dj.Nonempty ∧
            (∃ d ∈ Dj, G.Adj z d ∨ G.Adj w₀ d) ∧
            (∀ d ∈ Dj, ∀ d' ∈ Dj, d = d' ∨ G.Adj d d') ∧
            (∀ v ∈ F j, v ∈ Dj ∨ (∃ d ∈ Dj, G.Adj d v) ∨ v ∈ Rj) := by
        intro j ex hex1 hex4 hFj_eq
        by_cases hexz : ∃ v₀ ∈ F j, G.Adj v₀ z
        · obtain ⟨v₀, hv₀, hv₀z_adj⟩ := hexz
          obtain ⟨⟨hv₀z, hv₀S⟩, hfv₀⟩ := (mem_filter.mp hv₀).2
          have hv₀_sub : G.neighborFinset v₀ ⊆ ((F j).erase v₀) ∪ insert z S := fun x hx => by
            have hadj := (G.mem_neighborFinset v₀ x).mp hx
            by_cases hxz : x = z; exact mem_union_right _ (hxz ▸ mem_insert_self z S)
            by_cases hxS : x ∈ S; exact mem_union_right _ (mem_insert_of_mem hxS)
            exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
              (hno ⟨v₀, hv₀z, hv₀S⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv₀⟩⟩)
          have hv₀_disj : Disjoint ((F j).erase v₀) (insert z S) := Finset.disjoint_left.mpr fun x h1 h2 => by
            obtain ⟨⟨hxz, hxS⟩, _⟩ := (mem_filter.mp (mem_of_mem_erase h1)).2
            rcases mem_insert.mp h2 with hxz' | hS; exact hxz hxz'; exact hxS hS
          have hv₀_rhs : (((F j).erase v₀) ∪ insert z S).card = s + ex := by
            rw [card_union_of_disjoint hv₀_disj, card_erase_of_mem hv₀, card_insert_of_notMem hzS, hFj_eq]; omega
          have hv₀_deg := hrest v₀ hv₀z; rw [← G.card_neighborFinset_eq_degree] at hv₀_deg
          have hmiss : ((((F j).erase v₀) ∪ insert z S) \ G.neighborFinset v₀).card ≤ ex := by
            rw [card_sdiff, inter_eq_left.mpr hv₀_sub]; omega
          refine ⟨{v₀}, (((F j).erase v₀) ∪ insert z S) \ G.neighborFinset v₀, by rw [card_singleton]; omega,
            ⟨v₀, mem_singleton_self _⟩, ⟨v₀, mem_singleton_self _, Or.inl hv₀z_adj.symm⟩,
            fun d hd d' hd' => Or.inl ((mem_singleton.mp hd).trans (mem_singleton.mp hd').symm), fun v hv => ?_⟩
          by_cases hvv : v = v₀; exact Or.inl (hvv ▸ mem_singleton_self _)
          by_cases hadj : G.Adj v₀ v; exact Or.inr (Or.inl ⟨v₀, mem_singleton_self _, hadj⟩)
          exact Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_union_left _ (mem_erase.mpr ⟨hvv, hv⟩), fun h => hadj ((G.mem_neighborFinset v₀ v).mp h)⟩))
        · push Not at hexz
          obtain ⟨v_any, hv_any⟩ := card_pos.mp (by omega : 0 < (F j).card)
          have hz_nFj : z ∉ F j := fun h => (mem_filter.mp h).2.1.1 rfl
          obtain ⟨v₀, hv₀, u₀, hu₀_n, hv₀u₀⟩ := exists_edge_leaving_k1 G hConn (F j) ⟨v_any, hv_any⟩
            ⟨z, mem_sdiff.mpr ⟨mem_univ z, hz_nFj⟩⟩
          obtain ⟨⟨hv₀z, hv₀S⟩, hfv₀⟩ := (mem_filter.mp hv₀).2
          have hv₀z_adj : ¬ G.Adj v₀ z := hexz v₀ hv₀
          have hu₀z : u₀ ≠ z := fun h => hv₀z_adj (h ▸ hv₀u₀)
          have hu₀S : u₀ ∈ S := by
            by_contra hu₀nS
            let k := f ⟨u₀, hu₀z, hu₀nS⟩
            have hkj : k = j := (hno ⟨v₀, hv₀z, hv₀S⟩ ⟨u₀, hu₀z, hu₀nS⟩ hv₀u₀).symm.trans hfv₀
            exact hu₀_n (mem_filter.mpr ⟨mem_univ u₀, ⟨hu₀z, hu₀nS⟩, hkj⟩)
          have hv₀_sub' : G.neighborFinset v₀ ⊆ ((F j).erase v₀) ∪ S := fun x hx => by
            have hadj := (G.mem_neighborFinset v₀ x).mp hx
            by_cases hxz : x = z; exact absurd (hxz ▸ hadj) hv₀z_adj
            by_cases hxS : x ∈ S; exact mem_union_right _ hxS
            exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
              (hno ⟨v₀, hv₀z, hv₀S⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv₀⟩⟩)
          have hdj' : Disjoint ((F j).erase v₀) S := Finset.disjoint_left.mpr fun x h1 h2 =>
            (mem_filter.mp (mem_of_mem_erase h1)).2.1.2 h2
          have hrhs' : (((F j).erase v₀) ∪ S).card = s + ex - 1 := by
            rw [card_union_of_disjoint hdj', card_erase_of_mem hv₀, hFj_eq]; omega
          have hv₀_deg := hrest v₀ hv₀z; rw [← G.card_neighborFinset_eq_degree] at hv₀_deg
          have hmiss' : ((((F j).erase v₀) ∪ S) \ G.neighborFinset v₀).card ≤ ex - 1 := by
            rw [card_sdiff, inter_eq_left.mpr hv₀_sub']; omega
          have hw₀u₀ : G.Adj w₀ u₀ := htight_adj i₀ hi₀_tight w₀ hw₀ u₀ (mem_insert_of_mem hu₀S)
          refine ⟨{v₀, u₀}, (((F j).erase v₀) ∪ S) \ G.neighborFinset v₀, ?_, ⟨v₀, mem_insert_self _ _⟩,
            ⟨u₀, mem_insert_of_mem (mem_singleton_self _), Or.inr hw₀u₀⟩, fun d hd d' hd' => ?_, fun v hv => ?_⟩
          · have h1 := card_insert_le v₀ ({u₀} : Finset V); simp at h1; omega
          · rcases mem_insert.mp hd with rfl | hd1 <;> rcases mem_insert.mp hd' with rfl | hd2
            · exact Or.inl rfl
            · exact Or.inr (mem_singleton.mp hd2 ▸ hv₀u₀)
            · exact Or.inr (mem_singleton.mp hd1 ▸ hv₀u₀.symm)
            · exact Or.inl ((mem_singleton.mp hd1).trans (mem_singleton.mp hd2).symm)
          · by_cases hvv : v = v₀; exact Or.inl (hvv ▸ mem_insert_self _ _)
            by_cases hadj : G.Adj v₀ v; exact Or.inr (Or.inl ⟨v₀, mem_insert_self _ _, hadj⟩)
            exact Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_union_left _ (mem_erase.mpr ⟨hvv, hv⟩), fun h => hadj ((G.mem_neighborFinset v₀ v).mp h)⟩))
      have hattach := connected_union_clique_ld G z w₀
      have hB0_conn : (G.induce (({z, w₀} : Finset V) : Set V)).Connected :=
        connected_insert_star G z {w₀} fun x hx => by rw [mem_singleton.mp hx]; exact hzw₀.symm
      have hclose : ∀ (D R_big : Finset V), (G.induce (D : Set V)).Connected →
          z ∈ D → w₀ ∈ D → 2 * s + D.card + R_big.card ≤ Fintype.card V →
          (∀ i ∈ Big, ∀ v ∈ F i, v ∈ D ∨ (∃ d ∈ D, G.Adj d v) ∨ v ∈ R_big) → False := by
        intro D R_big hD_conn hzD hwD hsum hcov
        let R := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
        have hR_sub : R ⊆ R_big := fun v hv => by
          have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
          have hvz : v ≠ z := fun h => hvnotD (h ▸ hzD)
          have hvS : v ∉ S := fun hS => hvno w₀ hwD (htight_adj i₀ hi₀_tight w₀ hw₀ v (mem_insert_of_mem hS))
          let i := f ⟨v, hvz, hvS⟩
          have hvi : v ∈ F i := mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩
          by_cases hiB : i ∈ Big
          · rcases hcov i hiB v hvi with h1 | ⟨d, hd, hadj⟩ | h3
            · exact absurd h1 hvnotD
            · exact absurd hadj (hvno d hd)
            · exact h3
          · exfalso
            have hi_tight : (F i).card = s - S.card := by
              have := hF_ge i; by_contra hne; exact hiB (mem_filter.mpr ⟨mem_univ i, by omega⟩)
            exact hvno z hzD (htight_adj i hi_tight v hvi z (mem_insert_self z S)).symm
        have hR_le := card_le_card hR_sub
        have habs := cds_absorption G hConn D ⟨z, hzD⟩ hD_conn
        have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
        have hreal : (2 * (s : ℝ)) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) := by exact_mod_cast h2s
        linarith
      by_cases hB1 : Big.card = 1
      · obtain ⟨j₀, hj₀B⟩ := hBig_ne
        have hBeq : Big = {j₀} := eq_singleton_iff_unique_mem.mpr ⟨hj₀B, fun j hj => by
          by_contra hne; have h2 := card_le_card (insert_subset hj (singleton_subset_iff.mpr hj₀B)); rw [card_pair hne] at h2; omega⟩
        have hj₀_ex : (F j₀).card = s - S.card + ex_total := by have hsb := hsumB; rw [hBeq, sum_singleton] at hsb; omega
        obtain ⟨D1, R1, hDR1, _, hD1adj, hD1cl, hD1cov⟩ := hFib_step j₀ ex_total (by omega) (by omega) hj₀_ex
        refine hclose ({z, w₀} ∪ D1) R1 (hattach {z, w₀} D1 hB0_conn (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) hD1adj hD1cl)
          (mem_union_left _ (mem_insert_self _ _)) (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))) ?_ fun i hi v hv => ?_
        · have h1 := card_union_le ({z, w₀} : Finset V) D1; have h2 := card_insert_le z ({w₀} : Finset V); simp at h2; omega
        · have hij : i = j₀ := by rw [hBeq] at hi; exact mem_singleton.mp hi
          rcases hD1cov v (hij ▸ hv) with h1 | ⟨d, hd, hadj⟩ | h3
          · exact Or.inl (mem_union_right _ h1)
          · exact Or.inr (Or.inl ⟨d, mem_union_right _ hd, hadj⟩)
          · exact Or.inr (Or.inr h3)
      · have hB2 : Big.card = 2 := by have := hBig_ne.card_pos; omega
        obtain ⟨j₁, hj₁B⟩ := hBig_ne
        obtain ⟨j₂, hj₂B⟩ := card_pos.mp (show 0 < (Big.erase j₁).card by rw [card_erase_of_mem hj₁B]; omega)
        have hj12 : j₂ ≠ j₁ := (mem_erase.mp hj₂B).1
        have hj₂B' : j₂ ∈ Big := mem_of_mem_erase hj₂B
        have hBeq : Big = {j₁, j₂} := (eq_of_subset_of_card_le (insert_subset hj₁B (singleton_subset_iff.mpr hj₂B')) (by rw [card_pair hj12.symm]; omega)).symm
        have hsb := hsumB; rw [hBeq, sum_pair hj12.symm] at hsb
        have hj₁_gt : s - S.card < (F j₁).card := (mem_filter.mp hj₁B).2
        have hj₂_gt : s - S.card < (F j₂).card := (mem_filter.mp hj₂B').2
        set ex₁ := (F j₁).card - (s - S.card)
        set ex₂ := (F j₂).card - (s - S.card)
        obtain ⟨D1, R1, hDR1, _, hD1adj, hD1cl, hD1cov⟩ := hFib_step j₁ ex₁ (by omega) (by omega) (by omega)
        obtain ⟨D2, R2, hDR2, _, hD2adj, hD2cl, hD2cov⟩ := hFib_step j₂ ex₂ (by omega) (by omega) (by omega)
        have hC1 : (G.induce (({z, w₀} ∪ D1 : Finset V) : Set V)).Connected :=
          hattach {z, w₀} D1 hB0_conn (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) hD1adj hD1cl
        have hC2 : (G.induce ((({z, w₀} ∪ D1) ∪ D2 : Finset V) : Set V)).Connected :=
          hattach ({z, w₀} ∪ D1) D2 hC1 (mem_union_left _ (mem_insert_self _ _)) (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))) hD2adj hD2cl
        refine hclose (({z, w₀} ∪ D1) ∪ D2) (R1 ∪ R2) hC2
          (mem_union_left _ (mem_union_left _ (mem_insert_self _ _)))
          (mem_union_left _ (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)))) ?_ fun i hi v hv => ?_
        · have h1 := card_union_le ({z, w₀} ∪ D1) D2; have h2 := card_union_le ({z, w₀} : Finset V) D1
          have h3 := card_insert_le z ({w₀} : Finset V); have h4 := card_union_le R1 R2; simp at h3; omega
        · rw [hBeq] at hi
          rcases mem_insert.mp hi with rfl | hi2
          · rcases hD1cov v hv with h1 | ⟨d, hd, hadj⟩ | h3
            · exact Or.inl (mem_union_left _ (mem_union_right _ h1))
            · exact Or.inr (Or.inl ⟨d, mem_union_left _ (mem_union_right _ hd), hadj⟩)
            · exact Or.inr (Or.inr (mem_union_left _ h3))
          · rw [mem_singleton.mp hi2] at hv
            rcases hD2cov v hv with h1 | ⟨d, hd, hadj⟩ | h3
            · exact Or.inl (mem_union_right _ h1)
            · exact Or.inr (Or.inl ⟨d, mem_union_right _ hd, hadj⟩)
            · exact Or.inr (Or.inr (mem_union_right _ h3))
    · push Not at htight
      have hF_ge_sm1 : ∀ i : Fin (S.card + 1), s - 1 ≤ (F i).card := fun i => by have := hF_ge i; have := htight i; omega
      have hF_le_s : ∀ i : Fin (S.card + 1), (F i).card ≤ s := fun i => by
        have hsplit := add_sum_erase Finset.univ (fun j => (F j).card) (mem_univ i)
        have hother : 2 * (s - 1) ≤ ∑ j ∈ Finset.univ.erase i, (F j).card := by
          calc 2 * (s - 1) = ∑ _j ∈ Finset.univ.erase i, (s - 1) := by
                rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, hS2, smul_eq_mul]
            _ ≤ _ := sum_le_sum fun j _ => hF_ge_sm1 j
        omega
      have hex_i₀ : ∃ i₀ : Fin (S.card + 1), (F i₀).card = s - 1 := by
        by_contra hall; push Not at hall
        have hlb : 3 * s ≤ ∑ i : Fin (S.card + 1), (F i).card := by
          calc 3 * s = ∑ _i : Fin (S.card + 1), s := by simp [hS2]
            _ ≤ _ := sum_le_sum fun i _ => by have := hF_ge_sm1 i; have := hall i; omega
        omega
      obtain ⟨i₀, hi₀_eq⟩ := hex_i₀
      obtain ⟨w₀, hw₀⟩ := card_pos.mp (by omega : 0 < (F i₀).card)
      obtain ⟨⟨hw₀z, hw₀S⟩, hfw₀⟩ := (mem_filter.mp hw₀).2
      have hfib_miss_le : ∀ i : Fin (S.card + 1), ∀ v ∈ F i, ((insert z S) \ G.neighborFinset v).card ≤ (F i).card - (s - 2) := fun i v hvi => by
        obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hvi).2
        have hsub : G.neighborFinset v ⊆ ((F i).erase v) ∪ (G.neighborFinset v ∩ insert z S) := fun x hx => by
          have hadj := (G.mem_neighborFinset v x).mp hx
          by_cases hxz : x = z; exact mem_union_right _ (mem_inter.mpr ⟨hx, hxz ▸ mem_insert_self _ _⟩)
          by_cases hxS : x ∈ S; exact mem_union_right _ (mem_inter.mpr ⟨hx, mem_insert_of_mem hxS⟩)
          exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
            (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩⟩)
        have h1 := (card_le_card hsub).trans (card_union_le _ _)
        rw [card_erase_of_mem hvi] at h1
        have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
        have hle : (G.neighborFinset v ∩ insert z S).card ≤ (insert z S).card := card_le_card inter_subset_right
        rw [card_sdiff, card_insert_of_notMem hzS]; have := hF_ge_sm1 i; omega
      have hw₀_miss := hfib_miss_le i₀ w₀ hw₀
      rw [hi₀_eq] at hw₀_miss
      have hcard_zS : (insert z S).card = 3 := by rw [card_insert_of_notMem hzS, hS2]
      by_cases hw₀_all : (insert z S \ G.neighborFinset w₀).card = 0
      · have hw₀_adj : ∀ x ∈ insert z S, G.Adj w₀ x := fun x hx => by
          by_contra hno_x
          have hmem : x ∈ insert z S \ G.neighborFinset w₀ := mem_sdiff.mpr ⟨hx, fun h => hno_x ((G.mem_neighborFinset w₀ x).mp h)⟩
          rw [card_eq_zero.mp hw₀_all] at hmem; exact notMem_empty x hmem
        let D := insert w₀ (insert z S)
        have hD_card : D.card ≤ 4 := (card_insert_le w₀ (insert z S)).trans (by omega)
        have hD_conn : (G.induce (D : Set V)).Connected := connected_insert_star G w₀ (insert z S) hw₀_adj
        let R := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
        have hR_empty : R = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro v hv
          have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
          have hvz : v ≠ z := fun h => hvnotD (h ▸ mem_insert_of_mem (mem_insert_self _ _))
          have hvS : v ∉ S := fun hS => hvnotD (mem_insert_of_mem (mem_insert_of_mem hS))
          let i := f ⟨v, hvz, hvS⟩
          have hvi : v ∈ F i := mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩
          have hvm := hfib_miss_le i v hvi
          have hsub : insert z S ⊆ insert z S \ G.neighborFinset v := fun x hx =>
            mem_sdiff.mpr ⟨hx, fun h => hvno x (mem_insert_of_mem hx) ((G.mem_neighborFinset v x).mp h).symm⟩
          have hle := card_le_card hsub; rw [hcard_zS] at hle; have := hF_le_s i; omega
        have habs := cds_absorption G hConn D ⟨w₀, mem_insert_self _ _⟩ hD_conn
        have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by rw [hR_empty, card_empty]; omega
        have hreal : (2 * (s : ℝ)) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) := by exact_mod_cast h2s
        linarith
      · have hw₀_1 : (insert z S \ G.neighborFinset w₀).card = 1 := by omega
        obtain ⟨x₀, hx₀_mem⟩ := card_pos.mp (by omega : 0 < (insert z S \ G.neighborFinset w₀).card)
        have hx₀_in : x₀ ∈ insert z S := (mem_sdiff.mp hx₀_mem).1
        let U₀ := (insert z S).erase x₀
        have hU₀_card : U₀.card = 2 := by rw [card_erase_of_mem hx₀_in, hcard_zS]
        have hw₀_U₀ : ∀ x ∈ U₀, G.Adj w₀ x := fun x hx => by
          by_contra hno_x
          have hmem : x ∈ insert z S \ G.neighborFinset w₀ := mem_sdiff.mpr ⟨(mem_erase.mp hx).2, fun h => hno_x ((G.mem_neighborFinset w₀ x).mp h)⟩
          have hpair : ({x₀, x} : Finset V) ⊆ insert z S \ G.neighborFinset w₀ := insert_subset hx₀_mem (singleton_subset_iff.mpr hmem)
          have hle := card_le_card hpair; rw [card_pair (mem_erase.mp hx).1.symm] at hle; omega
        let D₀ := insert w₀ U₀
        have hD₀_card : D₀.card ≤ 3 := (card_insert_le w₀ U₀).trans (by omega)
        have hD₀_conn : (G.induce (D₀ : Set V)).Connected := connected_insert_star G w₀ U₀ hw₀_U₀
        have hsm1_dom : ∀ i : Fin (S.card + 1), (F i).card = s - 1 → ∀ v ∈ F i, ∃ d ∈ U₀, G.Adj d v := fun i hi v hvi => by
          have hvm := hfib_miss_le i v hvi; rw [hi] at hvm
          by_contra hno_u; push Not at hno_u
          have hsub : U₀ ⊆ insert z S \ G.neighborFinset v := fun x hx =>
            mem_sdiff.mpr ⟨(mem_erase.mp hx).2, fun h => hno_u x hx ((G.mem_neighborFinset v x).mp h).symm⟩
          have hle := card_le_card hsub; rw [hU₀_card] at hle; omega
        by_cases hother : ∃ j : Fin (S.card + 1), (F j).card = s ∧ ∃ y ∈ F j, ∀ d ∈ D₀, ¬ G.Adj d y
        · obtain ⟨j, hj_s, y, hyj, hy_no⟩ := hother
          have hy_dom : ∀ v ∈ F j, v = y ∨ G.Adj y v := fun v hv => by
            by_cases hvy : v = y; exact Or.inl hvy
            obtain ⟨⟨hyz, hyS⟩, hfy⟩ := (mem_filter.mp hyj).2
            have hsub : G.neighborFinset y ⊆ insert x₀ ((F j).erase y) := fun w hw => by
              have hyw := (G.mem_neighborFinset y w).mp hw
              by_cases hwx : w = x₀; exact hwx ▸ mem_insert_self _ _
              by_cases hwz : w = z
              · have : z ∈ U₀ := mem_erase.mpr ⟨hwz ▸ hwx, mem_insert_self _ _⟩
                exact absurd (hwz ▸ hyw.symm) (hy_no z (mem_insert_of_mem this))
              by_cases hwS : w ∈ S
              · have : w ∈ U₀ := mem_erase.mpr ⟨hwx, mem_insert_of_mem hwS⟩
                exact absurd hyw.symm (hy_no w (mem_insert_of_mem this))
              exact mem_insert_of_mem (mem_erase.mpr ⟨hyw.ne.symm, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩,
                (hno ⟨y, hyz, hyS⟩ ⟨w, hwz, hwS⟩ hyw).symm.trans hfy⟩⟩)
            have hcr : (insert x₀ ((F j).erase y)).card ≤ s := by
              have c1 := card_insert_le x₀ ((F j).erase y); rw [card_erase_of_mem hyj, hj_s] at c1; omega
            have hdeg := hrest y hyz; rw [← G.card_neighborFinset_eq_degree] at hdeg
            have heq : G.neighborFinset y = insert x₀ ((F j).erase y) := eq_of_subset_of_card_le hsub (by omega)
            exact Or.inr ((G.mem_neighborFinset y v).mp (heq ▸ mem_insert_of_mem (mem_erase.mpr ⟨hvy, hv⟩)))
          have hyx₀ : G.Adj x₀ y := by
            obtain ⟨⟨hyz, hyS⟩, hfy⟩ := (mem_filter.mp hyj).2
            have hsub : G.neighborFinset y ⊆ insert x₀ ((F j).erase y) := fun w hw => by
              have hyw := (G.mem_neighborFinset y w).mp hw
              by_cases hwx : w = x₀; exact hwx ▸ mem_insert_self _ _
              by_cases hwz : w = z
              · exact absurd (hwz ▸ hyw.symm) (hy_no z (mem_insert_of_mem (mem_erase.mpr ⟨hwz ▸ hwx, mem_insert_self _ _⟩)))
              by_cases hwS : w ∈ S
              · exact absurd hyw.symm (hy_no w (mem_insert_of_mem (mem_erase.mpr ⟨hwx, mem_insert_of_mem hwS⟩)))
              exact mem_insert_of_mem (mem_erase.mpr ⟨hyw.ne.symm, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩,
                (hno ⟨y, hyz, hyS⟩ ⟨w, hwz, hwS⟩ hyw).symm.trans hfy⟩⟩)
            have hdeg := hrest y hyz; rw [← G.card_neighborFinset_eq_degree] at hdeg
            have hle : ((F j).erase y).card < s := by rw [card_erase_of_mem hyj, hj_s]; omega
            by_contra hnox
            have hsub2 : G.neighborFinset y ⊆ (F j).erase y := fun w hw =>
              (mem_insert.mp (hsub hw)).elim (fun h => absurd (h ▸ (G.mem_neighborFinset y w).mp hw).symm hnox) id
            have := card_le_card hsub2; omega
          have hΔ_eq : Δ = s + 1 := by
            have hsum_ge : (F j).card + 2 * (s - 1) ≤ ∑ i : Fin (S.card + 1), (F i).card := by
              have hsplit := add_sum_erase Finset.univ (fun i => (F i).card) (mem_univ j)
              have hother : 2 * (s - 1) ≤ ∑ i ∈ Finset.univ.erase j, (F i).card := by
                calc 2 * (s - 1) = ∑ _i ∈ Finset.univ.erase j, (s - 1) := by
                      rw [sum_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, hS2, smul_eq_mul]
                  _ ≤ _ := sum_le_sum fun i _ => hF_ge_sm1 i
              omega
            omega
          let A := insert x₀ (F j)
          have hw₀_nA : w₀ ∉ A := fun h => by
            rcases mem_insert.mp h with hwx | hwF
            · rcases mem_insert.mp hx₀_in with rfl | hxS; exact hw₀z hwx; exact hw₀S (hwx ▸ hxS)
            · have hne : i₀ ≠ j := fun h => by rw [h] at hi₀_eq; omega
              exact (Finset.disjoint_left.mp (hF_disj (mem_univ i₀) (mem_univ j) hne)) hw₀ hwF
          obtain ⟨a, haA, b, hbA, hab⟩ := exists_edge_leaving_k1 G hConn A ⟨y, mem_insert_of_mem hyj⟩
            ⟨w₀, mem_sdiff.mpr ⟨mem_univ w₀, hw₀_nA⟩⟩
          have hb_dom : b ∈ D₀ ∨ ∃ d ∈ D₀, G.Adj d b := by
            by_cases hbD : b ∈ D₀; exact Or.inl hbD
            have hbx₀ : b ≠ x₀ := fun h => hbA (h ▸ mem_insert_self _ _)
            have hbz : b ≠ z := fun h => hbD (mem_insert_of_mem (mem_erase.mpr ⟨h ▸ hbx₀, h ▸ mem_insert_self _ _⟩))
            have hbS : b ∉ S := fun hS => hbD (mem_insert_of_mem (mem_erase.mpr ⟨hbx₀, mem_insert_of_mem hS⟩))
            let k := f ⟨b, hbz, hbS⟩
            have hbk : b ∈ F k := mem_filter.mpr ⟨mem_univ b, ⟨hbz, hbS⟩, rfl⟩
            have hkj : k ≠ j := fun h => hbA (mem_insert_of_mem (h ▸ hbk))
            have hk_eq : (F k).card = s - 1 := by
              have hsplit := add_sum_erase Finset.univ (fun i => (F i).card) (mem_univ j)
              have hsplit2 := add_sum_erase (Finset.univ.erase j) (fun i => (F i).card) (mem_erase.mpr ⟨hkj, mem_univ k⟩)
              have h3 := card_erase_of_mem (mem_erase.mpr ⟨hkj, mem_univ k⟩)
              have h4 : ((Finset.univ.erase j).erase k).card = 1 := by
                rw [h3, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]; omega
              obtain ⟨m, hm⟩ := card_eq_one.mp h4
              have hm_ge := hF_ge_sm1 m
              rw [hm, sum_singleton] at hsplit2
              have := hF_ge_sm1 k; omega
            obtain ⟨d, hdU, hdb⟩ := hsm1_dom k hk_eq b hbk
            exact Or.inr ⟨d, mem_insert_of_mem hdU, hdb⟩
          let D₁ := insert b D₀
          have hD₁_conn : (G.induce (D₁ : Set V)).Connected := by
            rcases hb_dom with hbD | ⟨d, hdD, hdb⟩
            · dsimp only [D₁]; rw [insert_eq_of_mem hbD]; exact hD₀_conn
            · exact connected_insert_of_adj G D₀ hD₀_conn b d hdD hdb
          let D₂ := insert a D₁
          have hD₂_conn : (G.induce (D₂ : Set V)).Connected :=
            connected_insert_of_adj G D₁ hD₁_conn a b (mem_insert_self _ _) hab.symm
          let D₃ := insert x₀ (insert y D₂)
          have hD₃_conn : (G.induce (D₃ : Set V)).Connected := by
            rcases mem_insert.mp haA with hax₀ | haF
            · dsimp only [D₃]; rw [insert_eq_of_mem (mem_insert_of_mem (hax₀ ▸ mem_insert_self _ _))]
              exact connected_insert_of_adj G D₂ hD₂_conn y a (mem_insert_self _ _) (hax₀ ▸ hyx₀)
            · rcases hy_dom a haF with hay | hya
              · have : insert y D₂ = D₂ := insert_eq_of_mem (hay ▸ mem_insert_self _ _)
                dsimp only [D₃]; rw [this]
                exact connected_insert_of_adj G D₂ hD₂_conn x₀ a (mem_insert_self _ _) (hay ▸ hyx₀.symm)
              · exact connected_insert_of_adj G (insert y D₂)
                  (connected_insert_of_adj G D₂ hD₂_conn y a (mem_insert_self _ _) hya.symm)
                  x₀ y (mem_insert_self _ _) hyx₀.symm
          have hD₃_card : D₃.card ≤ 7 := by
            dsimp only [D₃, D₂, D₁]
            have c1 := card_insert_le x₀ (insert y (insert a (insert b D₀)))
            have c2 := card_insert_le y (insert a (insert b D₀))
            have c3 := card_insert_le a (insert b D₀)
            have c4 := card_insert_le b D₀
            omega
          let R := (Finset.univ \ D₃).filter (fun v => ∀ d ∈ D₃, ¬ G.Adj d v)
          have hR_empty : R = ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro v hv
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            have hvx₀ : v ≠ x₀ := fun h => hvnotD (h ▸ mem_insert_self _ _)
            have hvz : v ≠ z := fun h => hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
              (mem_erase.mpr ⟨h ▸ hvx₀, h ▸ mem_insert_self _ _⟩))))))
            have hvS : v ∉ S := fun hS => hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
              (mem_erase.mpr ⟨hvx₀, mem_insert_of_mem hS⟩))))))
            let k := f ⟨v, hvz, hvS⟩
            have hvk : v ∈ F k := mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩
            by_cases hkj : k = j
            · rcases hy_dom v (hkj ▸ hvk) with rfl | hyv
              · exact hvnotD (mem_insert_of_mem (mem_insert_self _ _))
              · exact hvno y (mem_insert_of_mem (mem_insert_self _ _)) hyv
            · have hk_eq : (F k).card = s - 1 := by
                have hsplit := add_sum_erase Finset.univ (fun i => (F i).card) (mem_univ j)
                have hsplit2 := add_sum_erase (Finset.univ.erase j) (fun i => (F i).card) (mem_erase.mpr ⟨hkj, mem_univ k⟩)
                have h3 := card_erase_of_mem (mem_erase.mpr ⟨hkj, mem_univ k⟩)
                have h4 : ((Finset.univ.erase j).erase k).card = 1 := by
                  rw [h3, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]; omega
                obtain ⟨m, hm⟩ := card_eq_one.mp h4
                have hm_ge := hF_ge_sm1 m; rw [hm, sum_singleton] at hsplit2
                have := hF_ge_sm1 k; omega
              obtain ⟨d, hdU, hdv⟩ := hsm1_dom k hk_eq v hvk
              exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hdU))))) hdv
          have habs := cds_absorption G hConn D₃ ⟨x₀, mem_insert_self _ _⟩ hD₃_conn
          have h2s : 2 * s ≤ Fintype.card V - D₃.card - R.card := by rw [hR_empty, card_empty]; omega
          have hreal : (2 * (s : ℝ)) ≤ ((Fintype.card V - D₃.card - R.card : ℕ) : ℝ) := by exact_mod_cast h2s
          linarith
        · push Not at hother
          let R₀ := (Finset.univ \ D₀).filter (fun v => ∀ d ∈ D₀, ¬ G.Adj d v)
          have hR₀_sub : R₀ ⊆ {x₀} := fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            by_cases hvx : v = x₀; exact mem_singleton.mpr hvx
            exfalso
            have hvz : v ≠ z := fun h => by
              have : z ∈ U₀ := mem_erase.mpr ⟨h ▸ hvx, mem_insert_self _ _⟩
              exact hvnotD (h ▸ mem_insert_of_mem this)
            have hvS : v ∉ S := fun hS => by
              have : v ∈ U₀ := mem_erase.mpr ⟨hvx, mem_insert_of_mem hS⟩
              exact hvnotD (mem_insert_of_mem this)
            let i := f ⟨v, hvz, hvS⟩
            have hvi : v ∈ F i := mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩
            by_cases his : (F i).card = s
            · obtain ⟨d, hdD, hdv⟩ := hother i his v hvi
              exact hvno d hdD hdv
            · have hism1 : (F i).card = s - 1 := by have := hF_ge_sm1 i; have := hF_le_s i; omega
              obtain ⟨d, hdU, hdv⟩ := hsm1_dom i hism1 v hvi
              exact hvno d (mem_insert_of_mem hdU) hdv
          have hR₀_le : R₀.card ≤ 1 := (card_le_card hR₀_sub).trans (by simp)
          have habs := cds_absorption G hConn D₀ ⟨w₀, mem_insert_self _ _⟩ hD₀_conn
          have h2s : 2 * s ≤ Fintype.card V - D₀.card - R₀.card := by omega
          have hreal : (2 * (s : ℝ)) ≤ ((Fintype.card V - D₀.card - R₀.card : ℕ) : ℝ) := by exact_mod_cast h2s
          linarith

/-! ### Section 3: `k = s - 1` (`a = 0`) Closure -/

private lemma delZ_largeD_a0 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ : ℕ}
    (hpair : (s = 7 ∧ (Δ = 7 ∨ Δ = 8)) ∨ (s = 8 ∧ (Δ = 8 ∨ Δ = 9)) ∨ (s = 9 ∧ Δ = 9))
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hLs : Ls G < 2 * (s : ℝ))
    (S : Finset V) (hzS : z ∉ S) (hSc : S.card = s - 1)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin s) (hf : Function.Surjective f)
    (hno : ∀ x y : {w : V // w ≠ z ∧ w ∉ S}, G.Adj x.1 y.1 → f x = f y) :
    False := by
  have hs7 : 7 ≤ s := by rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hs9 : s ≤ 9 := by rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hΔ_lo : s ≤ Δ := by rcases hpair with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hΔ_hi : Δ ≤ s + 1 := by rcases hpair with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  let fib : Fin s → Finset V := fun i => Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin s)) fib := fun i _ j _ hij =>
    Finset.disjoint_left.mpr fun w h1 h2 => by
      obtain ⟨_, e1⟩ := (mem_filter.mp h1).2; obtain ⟨_, e2⟩ := (mem_filter.mp h2).2
      exact hij (e1.symm.trans e2)
  have hfib_ne : ∀ i : Fin s, 1 ≤ (fib i).card := fun i => by
    obtain ⟨⟨w, hwz, hwS⟩, hfw⟩ := hf i; exact card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, hfw⟩⟩
  have hfib_sum : ∑ i : Fin s, (fib i).card = s + Δ := by
    have hun : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
      ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
      by_cases hwz : w = z; exact Or.inr (Or.inl hwz)
      by_cases hwS : w ∈ S; exact Or.inr (Or.inr hwS)
      exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
    have hdj : Disjoint (Finset.univ.biUnion fib) (insert z S) := Finset.disjoint_left.mpr fun w h1 h2 => by
      obtain ⟨_, _, hwF⟩ := mem_biUnion.mp h1; obtain ⟨⟨hwz, hwS⟩, _⟩ := (mem_filter.mp hwF).2
      rcases mem_insert.mp h2 with hwz' | hS; exact hwz hwz'; exact hwS hS
    have h := congrArg Finset.card hun
    rw [card_union_of_disjoint hdj, card_biUnion hfib_disj, card_insert_of_notMem hzS, card_univ] at h; omega
  let I1 : Finset (Fin s) := Finset.univ.filter (fun i => (fib i).card = 1)
  let I2 : Finset (Fin s) := Finset.univ.filter (fun i => 2 ≤ (fib i).card)
  have hI2_sum : ∑ i ∈ I2, ((fib i).card - 1) = Δ := by
    have hadd : ∑ i : Fin s, ((fib i).card - 1 + 1) = ∑ i : Fin s, (fib i).card :=
      sum_congr rfl fun i _ => Nat.sub_add_cancel (hfib_ne i)
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hadd
    have hzero : ∑ i : Fin s, ((fib i).card - 1) = ∑ i ∈ I2, ((fib i).card - 1) := by
      symm; refine sum_subset (subset_univ _) fun i _ hi => ?_
      have h1 := hfib_ne i; by_contra hne; exact hi (mem_filter.mpr ⟨mem_univ i, by omega⟩)
    omega
  by_cases hI1_emp : I1 = ∅
  · have hfib_ge2 : ∀ i : Fin s, 2 ≤ (fib i).card := fun i => by
      have h1 := hfib_ne i; by_contra hlt
      have : i ∈ I1 := mem_filter.mpr ⟨mem_univ i, by omega⟩
      rw [hI1_emp] at this; exact notMem_empty i this
    have hfib_le3 : ∀ i : Fin s, (fib i).card ≤ 3 := fun i => by
      have hsplit := add_sum_erase Finset.univ (fun j : Fin s => (fib j).card - 2) (mem_univ i)
      have hsum2 : ∑ j : Fin s, ((fib j).card - 2) = Δ - s := by
        have hadd : ∑ j : Fin s, ((fib j).card - 2 + 2) = ∑ j : Fin s, (fib j).card :=
          sum_congr rfl fun j _ => Nat.sub_add_cancel (hfib_ge2 j)
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hadd; omega
      have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase i, ((fib j).card - 2) := Nat.zero_le _
      omega
    have hex2 : ∃ i₀ : Fin s, (fib i₀).card = 2 := by
      by_contra hall; push Not at hall
      have hlb : 3 * s ≤ ∑ i : Fin s, (fib i).card := by
        calc 3 * s = ∑ _i : Fin s, 3 := by simp [mul_comm]
          _ ≤ _ := sum_le_sum fun i _ => by have := hfib_ge2 i; have := hall i; omega
      omega
    obtain ⟨i₀, hi₀_2⟩ := hex2
    obtain ⟨w₀, hw₀⟩ := card_pos.mp (by omega : 0 < (fib i₀).card)
    obtain ⟨⟨hw₀z, hw₀S⟩, hfw₀⟩ := (mem_filter.mp hw₀).2
    have hw₀_miss_zS : (insert z S \ G.neighborFinset w₀).card ≤ 1 := by
      have hsub : G.neighborFinset w₀ ⊆ ((fib i₀).erase w₀) ∪ (G.neighborFinset w₀ ∩ insert z S) := fun x hx => by
        have hadj := (G.mem_neighborFinset w₀ x).mp hx
        by_cases hxz : x = z; exact mem_union_right _ (mem_inter.mpr ⟨hx, hxz ▸ mem_insert_self _ _⟩)
        by_cases hxS : x ∈ S; exact mem_union_right _ (mem_inter.mpr ⟨hx, mem_insert_of_mem hxS⟩)
        exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
          (hno ⟨w₀, hw₀z, hw₀S⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw₀⟩⟩)
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_erase_of_mem hw₀, hi₀_2] at h1
      have hdeg := hrest w₀ hw₀z; rw [← G.card_neighborFinset_eq_degree] at hdeg
      have hle : (G.neighborFinset w₀ ∩ insert z S).card ≤ (insert z S).card := card_le_card inter_subset_right
      rw [card_sdiff, card_insert_of_notMem hzS]; omega
    have hw₀_S_ge : 3 ≤ (G.neighborFinset w₀ ∩ S).card := by
      have hsub : (S \ G.neighborFinset w₀) ⊆ (insert z S \ G.neighborFinset w₀) :=
        sdiff_subset_sdiff (subset_insert z S) (Subset.refl _)
      have h1 := card_le_card hsub
      rw [card_sdiff] at h1
      have h2 : (G.neighborFinset w₀ ∩ S).card ≤ S.card := card_le_card inter_subset_right
      omega
    obtain ⟨U, hUsub, hU3⟩ := exists_subset_card_eq hw₀_S_ge
    let D := insert w₀ U
    have hD_card : D.card ≤ 4 := (card_insert_le w₀ U).trans (by omega)
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_star G w₀ U fun u hu => (G.mem_neighborFinset w₀ u).mp (mem_inter.mp (hUsub hu)).1
    let R := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
    have hR_sub : R ⊆ insert z S \ G.neighborFinset w₀ := fun v hv => by
      have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
      by_cases hvzS : v ∈ insert z S
      · exact mem_sdiff.mpr ⟨hvzS, fun h => hvno w₀ (mem_insert_self _ _) ((G.mem_neighborFinset w₀ v).mp h)⟩
      · exfalso
        have hvz : v ≠ z := fun h => hvzS (h ▸ mem_insert_self _ _)
        have hvS : v ∉ S := fun hS => hvzS (mem_insert_of_mem hS)
        let i := f ⟨v, hvz, hvS⟩
        have hvi : v ∈ fib i := mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩
        have hsub : G.neighborFinset v ⊆ ((fib i).erase v) ∪ insert z (G.neighborFinset v ∩ S) := fun x hx => by
          have hvx := (G.mem_neighborFinset v x).mp hx
          by_cases hxz : x = z; exact mem_union_right _ (hxz ▸ mem_insert_self _ _)
          by_cases hxS : x ∈ S; exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩))
          exact mem_union_left _ (mem_erase.mpr ⟨hvx.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
            (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hvx).symm⟩⟩)
        have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le _ _) _))
        rw [card_erase_of_mem hvi] at h1
        have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
        have h3 := hfib_le3 i
        have hSmiss : (S \ G.neighborFinset v).card ≤ 2 := by
          rw [card_sdiff]; have hleS : (G.neighborFinset v ∩ S).card ≤ S.card := card_le_card inter_subset_right; omega
        have hU_in : U ⊆ S \ G.neighborFinset v := fun u hu =>
          mem_sdiff.mpr ⟨(mem_inter.mp (hUsub hu)).2, fun h => hvno u (mem_insert_of_mem hu) ((G.mem_neighborFinset v u).mp h).symm⟩
        have hle := card_le_card hU_in; omega
    have hR_le := (card_le_card hR_sub).trans hw₀_miss_zS
    have habs := cds_absorption G hConn D ⟨w₀, mem_insert_self _ _⟩ hD_conn
    have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
    have h2sR : ((2 * s : ℕ) : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) := by exact_mod_cast h2s
    push_cast at h2sR; linarith
  · have hI1_ne : I1.Nonempty := nonempty_iff_ne_empty.mpr hI1_emp
    have hsing_all : ∀ i ∈ I1, ∀ w ∈ fib i, ∀ x ∈ insert z S, G.Adj w x := fun i hi w hw => by
      obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hw).2
      have hfi1 : (fib i).card = 1 := (mem_filter.mp hi).2
      have hsub : G.neighborFinset w ⊆ insert z S := fun x hx => by
        have hwx := (G.mem_neighborFinset w x).mp hx
        by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
        by_cases hxS : x ∈ S; exact mem_insert_of_mem hxS
        exfalso
        have hxi : x ∈ fib i := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hwx).symm.trans hfw⟩
        have hle := card_le_card (insert_subset hw (singleton_subset_iff.mpr hxi)); rw [card_pair hwx.ne] at hle; omega
      have hdeg := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdeg
      have heq : G.neighborFinset w = insert z S := eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem hzS]; omega)
      intro x hx; exact (G.mem_neighborFinset w x).mp (heq ▸ hx)
    obtain ⟨i₁, hi₁⟩ := hI1_ne
    obtain ⟨w₁, hw₁⟩ := card_pos.mp (by have := hfib_ne i₁; omega : 0 < (fib i₁).card)
    have hzw₁ : G.Adj w₁ z := hsing_all i₁ hi₁ w₁ hw₁ z (mem_insert_self z S)
    have hfib_miss : ∀ i ∈ I2, ∀ v ∈ fib i, (S \ G.neighborFinset v).card ≤ (fib i).card - 1 := fun i hi v hv => by
      obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hv).2
      have hsub : G.neighborFinset v ⊆ ((fib i).erase v) ∪ insert z (G.neighborFinset v ∩ S) := fun x hx => by
        have hvx := (G.mem_neighborFinset v x).mp hx
        by_cases hxz : x = z; exact mem_union_right _ (hxz ▸ mem_insert_self _ _)
        by_cases hxS : x ∈ S; exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩))
        exact mem_union_left _ (mem_erase.mpr ⟨hvx.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
          (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hvx).symm.trans hfv⟩⟩)
      have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le _ _) _))
      have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
      have hleS : (G.neighborFinset v ∩ S).card ≤ S.card := card_le_card inter_subset_right
      rw [card_erase_of_mem hv] at h1; rw [card_sdiff]; omega
    by_cases hhi : ∃ i ∈ I2, ∃ v₀ ∈ fib i, s - 2 ≤ (S \ G.neighborFinset v₀).card
    · obtain ⟨j₀, hj₀I2, v₀, hv₀, hv₀m⟩ := hhi
      have hj₀_ge : s - 1 ≤ (fib j₀).card := by have := hfib_miss j₀ hj₀I2 v₀ hv₀; omega
      let E_other := ∑ j ∈ I2.erase j₀, ((fib j).card - 1)
      have hsum_j₀ : ((fib j₀).card - 1) + E_other = Δ := add_sum_erase I2 (fun j => (fib j).card - 1) hj₀I2 |>.trans hI2_sum
      have hE_le3 : E_other ≤ 3 := by omega
      have hrest_card_bound : ((I2.erase j₀).biUnion fib).card ≤ 2 * E_other := by
        have h1 : ((I2.erase j₀).biUnion fib).card ≤ ∑ j ∈ I2.erase j₀, (fib j).card := card_biUnion_le
        have h2 : ∑ j ∈ I2.erase j₀, (fib j).card ≤ 2 * E_other := by
          dsimp only [E_other]; rw [mul_sum]
          exact sum_le_sum fun j hj => by have := (mem_filter.mp (mem_of_mem_erase hj)).2; omega
        exact h1.trans h2
      obtain ⟨⟨hv₀z, hv₀S⟩, hfv₀⟩ := (mem_filter.mp hv₀).2
      have hv₀_sub : G.neighborFinset v₀ ⊆ ((fib j₀).erase v₀) ∪ insert z (G.neighborFinset v₀ ∩ S) := fun x hx => by
        have hvx := (G.mem_neighborFinset v₀ x).mp hx
        by_cases hxz : x = z; exact mem_union_right _ (hxz ▸ mem_insert_self _ _)
        by_cases hxS : x ∈ S; exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩))
        exact mem_union_left _ (mem_erase.mpr ⟨hvx.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
          (hno ⟨v₀, hv₀z, hv₀S⟩ ⟨x, hxz, hxS⟩ hvx).symm.trans hfv₀⟩⟩)
      have hv₀_degS : (G.neighborFinset v₀ ∩ S).card ≤ 1 := by
        have h1 : (S \ G.neighborFinset v₀).card = S.card - (G.neighborFinset v₀ ∩ S).card := by rw [card_sdiff]
        have h2 : (G.neighborFinset v₀ ∩ S).card ≤ S.card := card_le_card inter_subset_right
        omega
      have hv₀_deg := hrest v₀ hv₀z; rw [← G.card_neighborFinset_eq_degree] at hv₀_deg
      have hv₀_missF : (((fib j₀).erase v₀) \ G.neighborFinset v₀).card ≤ (fib j₀).card + 1 - s := by
        have hsub3 : G.neighborFinset v₀ ⊆ (G.neighborFinset v₀ ∩ (fib j₀).erase v₀) ∪ insert z (G.neighborFinset v₀ ∩ S) := fun x hx => by
          rcases mem_union.mp (hv₀_sub hx) with h1 | h2
          · exact mem_union_left _ (mem_inter.mpr ⟨hx, h1⟩)
          · exact mem_union_right _ h2
        have h1 := (card_le_card hsub3).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le _ _) _))
        rw [card_sdiff, card_erase_of_mem hv₀]; omega
      have hclose_a0 : ∀ (a₀ : V) (ha₀ : a₀ ∈ fib j₀) (D : Finset V), (G.induce (D : Set V)).Connected →
          D.card + (((fib j₀).erase a₀) \ G.neighborFinset a₀).card + ((I2.erase j₀).biUnion fib).card ≤ Δ →
          a₀ ∈ D → z ∈ D → w₁ ∈ D → False := fun a₀ ha₀ D hDc hsum_le ha0D hzD hw1D => by
        let R := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
        have hR_sub : R ⊆ (((fib j₀).erase a₀) \ G.neighborFinset a₀) ∪ ((I2.erase j₀).biUnion fib) := fun v hv => by
          have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
          have hvz : v ≠ z := fun h => hvnotD (h ▸ hzD)
          have hvS : v ∉ S := fun hS => hvno w₁ hw1D (hsing_all i₁ hi₁ w₁ hw₁ v (mem_insert_of_mem hS))
          let i := f ⟨v, hvz, hvS⟩
          have hvi : v ∈ fib i := mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩
          by_cases hi2 : i ∈ I2
          · by_cases hij : i = j₀
            · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hvnotD (h ▸ ha0D), hij ▸ hvi⟩,
                fun h => hvno a₀ ha0D ((G.mem_neighborFinset a₀ v).mp h)⟩)
            · exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_erase.mpr ⟨hij, hi2⟩, hvi⟩)
          · exfalso
            have hi1 : i ∈ I1 := mem_filter.mpr ⟨mem_univ i, by have := hfib_ne i; by_contra hne; exact hi2 (mem_filter.mpr ⟨mem_univ i, by omega⟩)⟩
            exact hvno z hzD (hsing_all i hi1 v hvi z (mem_insert_self z S)).symm
        have hR_le := (card_le_card hR_sub).trans (card_union_le _ _)
        have habs := cds_absorption G hConn D ⟨a₀, ha0D⟩ hDc
        have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
        have h2sR : ((2 * s : ℕ) : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) := by exact_mod_cast h2s
        push_cast at h2sR; linarith
      by_cases hv₀z_adj : G.Adj v₀ z
      · by_cases hsp : Δ = s + 1 ∧ E_other = 3
        · rcases hsp with ⟨hΔ_s1, hE3⟩
          have hj₀_sm1 : (fib j₀).card = s - 1 := by omega
          have hmissF0 : (((fib j₀).erase v₀) \ G.neighborFinset v₀).card = 0 := by omega
          by_cases hI2_1 : (I2.erase j₀).card = 1
          · obtain ⟨j₁, hj₁⟩ := card_eq_one.mp hI2_1
            have hj₁_eq : (fib j₁).card = 4 := by
              have : E_other = (fib j₁).card - 1 := by dsimp only [E_other]; rw [hj₁, sum_singleton]
              omega
            have hbi_card : ((I2.erase j₀).biUnion fib).card ≤ 4 := by
              rw [hj₁, singleton_biUnion, hj₁_eq]
            refine hclose_a0 v₀ hv₀ {v₀, z, w₁} (connected_insert_of_adj G {z, w₁}
                (connected_insert_star G z {w₁} fun x hx => by rw [mem_singleton.mp hx]; exact hzw₁.symm)
                v₀ z (mem_insert_self _ _) hv₀z_adj.symm) ?_ (mem_insert_self _ _)
              (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
            have h1 := card_insert_le v₀ ({z, w₁} : Finset V); have h2 := card_insert_le z ({w₁} : Finset V); simp at h2; omega
          · have hI2_ge2 : 2 ≤ (I2.erase j₀).card := by
              by_contra hlt
              have h0 : (I2.erase j₀).card = 0 := by omega
              rw [card_eq_zero] at h0; dsimp only [E_other] at hE3; rw [h0, sum_empty] at hE3; omega
            have hother_le3 : ∀ j ∈ I2.erase j₀, (fib j).card ≤ 3 := fun j hj => by
              have hsplit := add_sum_erase (I2.erase j₀) (fun k => (fib k).card - 1) hj
              have hpos_rest : ((I2.erase j₀).erase j).card ≤ ∑ k ∈ (I2.erase j₀).erase j, ((fib k).card - 1) := by
                calc ((I2.erase j₀).erase j).card = ∑ _k ∈ (I2.erase j₀).erase j, 1 := by simp
                  _ ≤ _ := sum_le_sum fun k hk => by have := (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hk))).2; omega
              rw [card_erase_of_mem hj] at hpos_rest; omega
            have hS3 : 3 ≤ S.card := by omega
            obtain ⟨U, hUsub, hU3⟩ := exists_subset_card_eq hS3
            let D := {v₀, z, w₁} ∪ U
            have hD_card : D.card ≤ 6 := by
              dsimp only [D]; have h1 := card_union_le ({v₀, z, w₁} : Finset V) U
              have h2 := card_insert_le v₀ ({z, w₁} : Finset V); have h3 := card_insert_le z ({w₁} : Finset V); simp at h3; omega
            have hD_conn : (G.induce (D : Set V)).Connected := by
              have hB : (G.induce (({v₀, z, w₁} : Finset V) : Set V)).Connected :=
                connected_insert_of_adj G {z, w₁}
                  (connected_insert_star G z {w₁} fun x hx => by rw [mem_singleton.mp hx]; exact hzw₁.symm)
                  v₀ z (mem_insert_self _ _) hv₀z_adj.symm
              have hstep : ∀ T : Finset V, T ⊆ U → (G.induce (({v₀, z, w₁} ∪ T : Finset V) : Set V)).Connected := by
                intro T; induction T using Finset.induction_on with
                | empty => intro _; rw [union_empty]; exact hB
                | @insert a T ha ih =>
                  intro hsub; rw [Finset.union_insert]
                  exact connected_insert_of_adj G ({v₀, z, w₁} ∪ T) (ih fun x hx => hsub (mem_insert_of_mem hx))
                    a w₁ (mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
                    (hsing_all i₁ hi₁ w₁ hw₁ a (mem_insert_of_mem (hUsub (hsub (mem_insert_self _ _)))))
              exact hstep U (Subset.refl _)
            let R := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
            have hR_empty : R = ∅ := by
              rw [eq_empty_iff_forall_notMem]; intro v hv
              have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
              have hvz : v ≠ z := fun h => hvnotD (mem_union_left _ (h ▸ mem_insert_of_mem (mem_insert_self _ _)))
              have hvS : v ∉ S := fun hS => hvno w₁ (mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
                (hsing_all i₁ hi₁ w₁ hw₁ v (mem_insert_of_mem hS))
              let i := f ⟨v, hvz, hvS⟩
              have hvi : v ∈ fib i := mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩
              by_cases hi2 : i ∈ I2
              · by_cases hij : i = j₀
                · have hmem : v ∈ ((fib j₀).erase v₀) \ G.neighborFinset v₀ :=
                    mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hvnotD (mem_union_left _ (h ▸ mem_insert_self _ _)), hij ▸ hvi⟩,
                      fun h => hvno v₀ (mem_union_left _ (mem_insert_self _ _)) ((G.mem_neighborFinset v₀ v).mp h)⟩
                  rw [card_eq_zero.mp hmissF0] at hmem; exact notMem_empty v hmem
                · have hle3 := hother_le3 i (mem_erase.mpr ⟨hij, hi2⟩)
                  have hm := hfib_miss i hi2 v hvi
                  have hU_in : U ⊆ S \ G.neighborFinset v := fun u hu =>
                    mem_sdiff.mpr ⟨hUsub hu, fun h => hvno u (mem_union_right _ hu) ((G.mem_neighborFinset v u).mp h).symm⟩
                  have hle := card_le_card hU_in; omega
              · have hi1 : i ∈ I1 := mem_filter.mpr ⟨mem_univ i, by have := hfib_ne i; by_contra hne; exact hi2 (mem_filter.mpr ⟨mem_univ i, by omega⟩)⟩
                exact hvno z (mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _))) (hsing_all i hi1 v hvi z (mem_insert_self z S)).symm
            have habs := cds_absorption G hConn D ⟨v₀, mem_union_left _ (mem_insert_self _ _)⟩ hD_conn
            have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by rw [hR_empty, card_empty]; omega
            have h2sR : ((2 * s : ℕ) : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) := by exact_mod_cast h2s
            push_cast at h2sR; linarith
        · refine hclose_a0 v₀ hv₀ {v₀, z, w₁} (connected_insert_of_adj G {z, w₁}
              (connected_insert_star G z {w₁} fun x hx => by rw [mem_singleton.mp hx]; exact hzw₁.symm)
              v₀ z (mem_insert_self _ _) hv₀z_adj.symm) ?_ (mem_insert_self _ _)
            (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
          have h1 := card_insert_le v₀ ({z, w₁} : Finset V); have h2 := card_insert_le z ({w₁} : Finset V); simp at h2; omega
      · have hsub' : G.neighborFinset v₀ ⊆ (G.neighborFinset v₀ ∩ (fib j₀).erase v₀) ∪ (G.neighborFinset v₀ ∩ S) := fun x hx => by
          rcases mem_union.mp (hv₀_sub hx) with h1 | h2
          · exact mem_union_left _ (mem_inter.mpr ⟨hx, h1⟩)
          · rcases mem_insert.mp h2 with hxz | hxS
            · rw [hxz] at hx; exact absurd ((G.mem_neighborFinset v₀ z).mp hx) hv₀z_adj
            · exact mem_union_right _ hxS
        have hcard' := (card_le_card hsub').trans (card_union_le _ _)
        have hle_er : (G.neighborFinset v₀ ∩ (fib j₀).erase v₀).card ≤ ((fib j₀).erase v₀).card := card_le_card inter_subset_right
        rw [card_erase_of_mem hv₀] at hle_er
        by_cases hv₀_posS : 0 < (G.neighborFinset v₀ ∩ S).card
        · have hj₀_ge_s : s ≤ (fib j₀).card := by omega
          have hE_le2 : E_other ≤ Δ - s + 1 := by omega
          have hv₀_missF' : (((fib j₀).erase v₀) \ G.neighborFinset v₀).card ≤ (fib j₀).card - s := by
            rw [card_sdiff, card_erase_of_mem hv₀]; omega
          obtain ⟨u₀, hu₀⟩ := card_pos.mp hv₀_posS
          have hu₀S : u₀ ∈ S := (mem_inter.mp hu₀).2
          have hv₀u₀ : G.Adj v₀ u₀ := (G.mem_neighborFinset v₀ u₀).mp (mem_inter.mp hu₀).1
          have hw₁u₀ : G.Adj w₁ u₀ := hsing_all i₁ hi₁ w₁ hw₁ u₀ (mem_insert_of_mem hu₀S)
          refine hclose_a0 v₀ hv₀ {v₀, u₀, w₁, z}
            (connected_insert_of_adj G {u₀, w₁, z}
              (connected_insert_of_adj G {w₁, z} (connected_insert_star G w₁ {z} fun x hx => by rw [mem_singleton.mp hx]; exact hzw₁)
                u₀ w₁ (mem_insert_self _ _) hw₁u₀)
              v₀ u₀ (mem_insert_self _ _) hv₀u₀.symm)
            ?_ (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
            (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
          have h1 := card_insert_le v₀ ({u₀, w₁, z} : Finset V)
          have h2 := card_insert_le u₀ ({w₁, z} : Finset V); have h3 := card_insert_le w₁ ({z} : Finset V); simp at h3; omega
        · have hj₀_ge_s1 : s + 1 ≤ (fib j₀).card := by omega
          have hE_le1 : E_other ≤ Δ - s := by omega
          have hv₀_S0 : (G.neighborFinset v₀ ∩ S).card = 0 := by omega
          have hv₀_sub_fib : G.neighborFinset v₀ ⊆ (fib j₀).erase v₀ := fun x hx => by
            rcases mem_union.mp (hv₀_sub hx) with h1 | h2
            · exact h1
            · rcases mem_insert.mp h2 with hxz | hxS
              · exact absurd (hxz ▸ (G.mem_neighborFinset v₀ x).mp hx) hv₀z_adj
              · have : x ∈ G.neighborFinset v₀ ∩ S := hxS
                rw [card_eq_zero.mp hv₀_S0] at this; exact absurd this (notMem_empty x)
          have hv₀_missF' : (((fib j₀).erase v₀) \ G.neighborFinset v₀).card ≤ (fib j₀).card - 1 - s := by
            rw [Finset.card_sdiff_of_subset hv₀_sub_fib, card_erase_of_mem hv₀]; omega
          have hz_nf : z ∉ fib j₀ := fun h => (mem_filter.mp h).2.1.1 rfl
          obtain ⟨a₀, ha₀, b₀, hb₀_n, ha₀b₀⟩ := exists_edge_leaving_k1 G hConn (fib j₀) ⟨v₀, hv₀⟩
            ⟨z, mem_sdiff.mpr ⟨mem_univ z, hz_nf⟩⟩
          obtain ⟨⟨ha₀z, ha₀S⟩, hfa₀⟩ := (mem_filter.mp ha₀).2
          have h_end : ∀ D : Finset V, (G.induce (D : Set V)).Connected →
              D.card + (((fib j₀).erase v₀) \ G.neighborFinset v₀).card + ((I2.erase j₀).biUnion fib).card ≤ Δ →
              v₀ ∈ D → z ∈ D → w₁ ∈ D → False := hclose_a0 v₀ hv₀
          by_cases hv₀a₀ : G.Adj v₀ a₀
          · by_cases hb₀z : b₀ = z
            · refine h_end {v₀, a₀, z, w₁}
                (connected_insert_of_adj G {a₀, z, w₁}
                  (connected_insert_of_adj G {z, w₁}
                    (connected_insert_star G z {w₁} fun x hx => by rw [mem_singleton.mp hx]; exact hzw₁.symm)
                    a₀ z (mem_insert_self _ _) (hb₀z ▸ ha₀b₀).symm)
                  v₀ a₀ (mem_insert_self _ _) hv₀a₀.symm)
                ?_ (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
                (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
              have h1 := card_insert_le v₀ ({a₀, z, w₁} : Finset V)
              have h2 := card_insert_le a₀ ({z, w₁} : Finset V); have h3 := card_insert_le z ({w₁} : Finset V); simp at h3; omega
            · have hb₀S : b₀ ∈ S := by
                by_contra hb₀nS
                let k := f ⟨b₀, hb₀z, hb₀nS⟩
                have hkj : k = j₀ := (hno ⟨a₀, ha₀z, ha₀S⟩ ⟨b₀, hb₀z, hb₀nS⟩ ha₀b₀).symm.trans hfa₀
                exact hb₀_n (mem_filter.mpr ⟨mem_univ b₀, ⟨hb₀z, hb₀nS⟩, hkj⟩)
              have hw₁b₀ : G.Adj w₁ b₀ := hsing_all i₁ hi₁ w₁ hw₁ b₀ (mem_insert_of_mem hb₀S)
              refine h_end {v₀, a₀, b₀, w₁, z}
                (connected_insert_of_adj G {a₀, b₀, w₁, z}
                  (connected_insert_of_adj G {b₀, w₁, z}
                    (connected_insert_of_adj G {w₁, z}
                      (connected_insert_star G w₁ {z} fun x hx => by rw [mem_singleton.mp hx]; exact hzw₁)
                      b₀ w₁ (mem_insert_self _ _) hw₁b₀)
                    a₀ b₀ (mem_insert_self _ _) ha₀b₀.symm)
                  v₀ a₀ (mem_insert_self _ _) hv₀a₀.symm)
                ?_ (mem_insert_self _ _)
                (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))
                (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
              have h1 := card_insert_le v₀ ({a₀, b₀, w₁, z} : Finset V)
              have h2 := card_insert_le a₀ ({b₀, w₁, z} : Finset V)
              have h3 := card_insert_le b₀ ({w₁, z} : Finset V); have h4 := card_insert_le w₁ ({z} : Finset V); simp at h4; omega
          · have hav : a₀ ≠ v₀ := fun h => by
              rw [h] at ha₀b₀
              rcases mem_union.mp (hv₀_sub (G.mem_neighborFinset v₀ b₀ |>.mpr ha₀b₀)) with h1 | h2
              · exact hb₀_n (mem_of_mem_erase h1)
              · rcases mem_insert.mp h2 with rfl | hbS
                · exact hv₀z_adj ha₀b₀
                · rw [card_eq_zero.mp hv₀_S0] at hbS; exact absurd hbS (notMem_empty b₀)
            have ha₀_miss : a₀ ∈ ((fib j₀).erase v₀) \ G.neighborFinset v₀ :=
              mem_sdiff.mpr ⟨mem_erase.mpr ⟨hav, ha₀⟩, fun h => hv₀a₀ ((G.mem_neighborFinset v₀ a₀).mp h)⟩
            have hj₀_eq : (fib j₀).card = s + 2 := by
              have hpos := card_pos.mpr ⟨a₀, ha₀_miss⟩; omega
            have hE0 : E_other = 0 := by omega
            have hI2_er_e : (I2.erase j₀) = ∅ := by
              by_contra hne; obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr hne
              have hle := single_le_sum (fun k _ => Nat.zero_le ((fib k).card - 1)) hj
              have h2 := (mem_filter.mp (mem_of_mem_erase hj)).2; omega
            have hmiss_eq : ((fib j₀).erase v₀) \ G.neighborFinset v₀ = {a₀} := eq_singleton_iff_unique_mem.mpr
              ⟨ha₀_miss, fun y hy => by
                by_contra hne; have h2 := card_le_card (insert_subset hy (singleton_subset_iff.mpr ha₀_miss))
                rw [card_pair hne] at h2; omega⟩
            have hv₀_adj_other : ∀ y ∈ fib j₀, y ≠ v₀ → y ≠ a₀ → G.Adj v₀ y := fun y hy hy1 hy2 => by
              by_contra hno_adj
              have hy_m : y ∈ ((fib j₀).erase v₀) \ G.neighborFinset v₀ :=
                mem_sdiff.mpr ⟨mem_erase.mpr ⟨hy1, hy⟩, fun h => hno_adj ((G.mem_neighborFinset v₀ y).mp h)⟩
              rw [hmiss_eq, mem_singleton] at hy_m; exact hy2 hy_m
            have hother_pos : 0 < (((fib j₀).erase v₀).erase a₀).card := by
              rw [card_erase_of_mem (mem_erase.mpr ⟨hav, ha₀⟩), card_erase_of_mem hv₀, hj₀_eq]; omega
            obtain ⟨c₀, hc₀⟩ := card_pos.mp hother_pos
            have hc₀f : c₀ ∈ fib j₀ := mem_of_mem_erase (mem_of_mem_erase hc₀)
            have hc₀v : c₀ ≠ v₀ := (mem_erase.mp (mem_of_mem_erase hc₀)).1
            have hc₀a : c₀ ≠ a₀ := (mem_erase.mp hc₀).1
            have hv₀c₀ : G.Adj v₀ c₀ := hv₀_adj_other c₀ hc₀f hc₀v hc₀a
            have hclose_clean : ∀ D : Finset V, (G.induce (D : Set V)).Connected → D.card ≤ Δ →
                v₀ ∈ D → a₀ ∈ D ∨ (∃ d ∈ D, G.Adj d a₀) → z ∈ D → w₁ ∈ D → False := fun D hDc hDc_le hv0D ha0D hzD hw1D => by
              let R := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
              have hR_empty : R = ∅ := by
                rw [eq_empty_iff_forall_notMem]; intro v hv
                have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                have hvz : v ≠ z := fun h => hvnotD (h ▸ hzD)
                have hvS : v ∉ S := fun hS => hvno w₁ hw1D (hsing_all i₁ hi₁ w₁ hw₁ v (mem_insert_of_mem hS))
                let i := f ⟨v, hvz, hvS⟩
                have hvi : v ∈ fib i := mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩
                by_cases hi2 : i ∈ I2
                · have hij : i = j₀ := by
                    by_contra hij'
                    have : i ∈ I2.erase j₀ := mem_erase.mpr ⟨hij', hi2⟩
                    rw [hI2_er_e] at this; exact notMem_empty i this
                  have hvj : v ∈ fib j₀ := hij ▸ hvi
                  have hvv0 : v ≠ v₀ := fun h => hvnotD (h ▸ hv0D)
                  by_cases hva0 : v = a₀
                  · rcases ha0D with haD | ⟨d, hdD, hda⟩
                    · exact hvnotD (hva0 ▸ haD)
                    · exact hvno d hdD (hva0 ▸ hda)
                  · exact hvno v₀ hv0D (hv₀_adj_other v hvj hvv0 hva0)
                · have hi1 : i ∈ I1 := mem_filter.mpr ⟨mem_univ i, by have := hfib_ne i; by_contra hne; exact hi2 (mem_filter.mpr ⟨mem_univ i, by omega⟩)⟩
                  exact hvno z hzD (hsing_all i hi1 v hvi z (mem_insert_self z S)).symm
              have habs := cds_absorption G hConn D ⟨v₀, hv0D⟩ hDc
              have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by rw [hR_empty, card_empty]; omega
              have h2sR : ((2 * s : ℕ) : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) := by exact_mod_cast h2s
              push_cast at h2sR; linarith
            by_cases hex_adj : ∃ x ∈ (fib j₀).erase a₀, x ≠ v₀ ∧ G.Adj a₀ x
            · obtain ⟨x, hx_er, hxv, hax⟩ := hex_adj
              have hxf : x ∈ fib j₀ := mem_of_mem_erase hx_er
              have hxa : x ≠ a₀ := (mem_erase.mp hx_er).1
              have hv₀x : G.Adj v₀ x := hv₀_adj_other x hxf hxv hxa
              by_cases hb₀z : b₀ = z
              · refine hclose_clean {v₀, x, a₀, z, w₁}
                  (connected_insert_of_adj G {x, a₀, z, w₁}
                    (connected_insert_of_adj G {a₀, z, w₁}
                      (connected_insert_of_adj G {z, w₁}
                        (connected_insert_star G z {w₁} fun u hu => by rw [mem_singleton.mp hu]; exact hzw₁.symm)
                        a₀ z (mem_insert_self _ _) (hb₀z ▸ ha₀b₀).symm)
                      x a₀ (mem_insert_self _ _) hax)
                    v₀ x (mem_insert_self _ _) hv₀x.symm)
                  (by have := card_insert_le v₀ ({x, a₀, z, w₁} : Finset V); have := card_insert_le x ({a₀, z, w₁} : Finset V)
                      have := card_insert_le a₀ ({z, w₁} : Finset V); have := card_insert_le z ({w₁} : Finset V); simp at *; omega)
                  (mem_insert_self _ _) (Or.inl (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
                  (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
                  (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))
              · have hb₀S : b₀ ∈ S := by
                  by_contra hb₀nS
                  let k := f ⟨b₀, hb₀z, hb₀nS⟩
                  have hkj : k = j₀ := (hno ⟨a₀, ha₀z, ha₀S⟩ ⟨b₀, hb₀z, hb₀nS⟩ ha₀b₀).symm.trans hfa₀
                  exact hb₀_n (mem_filter.mpr ⟨mem_univ b₀, ⟨hb₀z, hb₀nS⟩, hkj⟩)
                have hw₁b₀ : G.Adj w₁ b₀ := hsing_all i₁ hi₁ w₁ hw₁ b₀ (mem_insert_of_mem hb₀S)
                refine hclose_clean {v₀, x, a₀, b₀, w₁, z}
                  (connected_insert_of_adj G {x, a₀, b₀, w₁, z}
                    (connected_insert_of_adj G {a₀, b₀, w₁, z}
                      (connected_insert_of_adj G {b₀, w₁, z}
                        (connected_insert_of_adj G {w₁, z}
                          (connected_insert_star G w₁ {z} fun u hu => by rw [mem_singleton.mp hu]; exact hzw₁)
                          b₀ w₁ (mem_insert_self _ _) hw₁b₀)
                        a₀ b₀ (mem_insert_self _ _) ha₀b₀.symm)
                      x a₀ (mem_insert_self _ _) hax)
                    v₀ x (mem_insert_self _ _) hv₀x.symm)
                  (by have := card_insert_le v₀ ({x, a₀, b₀, w₁, z} : Finset V); have := card_insert_le x ({a₀, b₀, w₁, z} : Finset V)
                      have := card_insert_le a₀ ({b₀, w₁, z} : Finset V); have := card_insert_le b₀ ({w₁, z} : Finset V)
                      have := card_insert_le w₁ ({z} : Finset V); simp at *; omega)
                  (mem_insert_self _ _) (Or.inl (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
                  (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))))
                  (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))))
            · push Not at hex_adj
              have ha₀_sub' : G.neighborFinset a₀ ⊆ insert z S := fun x hx => by
                have hax := (G.mem_neighborFinset a₀ x).mp hx
                by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
                by_cases hxS : x ∈ S; exact mem_insert_of_mem hxS
                exfalso
                have hxf : x ∈ fib j₀ := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
                  (hno ⟨a₀, ha₀z, ha₀S⟩ ⟨x, hxz, hxS⟩ hax).symm.trans hfa₀⟩
                by_cases hxv : x = v₀
                · exact hv₀a₀ (hxv ▸ hax.symm)
                · exact hex_adj x (mem_erase.mpr ⟨hax.ne.symm, hxf⟩) hxv hax
              have ha₀_deg := hrest a₀ ha₀z; rw [← G.card_neighborFinset_eq_degree] at ha₀_deg
              have ha₀_eq : G.neighborFinset a₀ = insert z S := eq_of_subset_of_card_le ha₀_sub'
                (by rw [card_insert_of_notMem hzS]; omega)
              have ha₀z : G.Adj z a₀ := ((G.mem_neighborFinset a₀ z).mp (ha₀_eq ▸ mem_insert_self _ _)).symm
              have hz_nea₀ : z ∉ (fib j₀).erase a₀ := fun h => hz_nf (mem_of_mem_erase h)
              obtain ⟨c₀, hc₀_er, d₀, hd₀_n, hc₀d₀⟩ := exists_edge_leaving_k1 G hConn ((fib j₀).erase a₀)
                ⟨v₀, mem_erase.mpr ⟨hav.symm, hv₀⟩⟩ ⟨z, mem_sdiff.mpr ⟨mem_univ z, hz_nea₀⟩⟩
              have hc₀f : c₀ ∈ fib j₀ := mem_of_mem_erase hc₀_er
              have hc₀a : c₀ ≠ a₀ := (mem_erase.mp hc₀_er).1
              have hc₀v : c₀ ≠ v₀ := fun h => by
                rw [h] at hc₀d₀
                rcases mem_union.mp (hv₀_sub ((G.mem_neighborFinset v₀ d₀).mpr hc₀d₀)) with h1 | h2
                · exact hd₀_n (mem_erase.mpr ⟨fun h' => hv₀a₀ (h' ▸ hc₀d₀), mem_of_mem_erase h1⟩)
                · rcases mem_insert.mp h2 with rfl | hdS
                  · exact hv₀z_adj hc₀d₀
                  · rw [card_eq_zero.mp hv₀_S0] at hdS; exact absurd hdS (notMem_empty d₀)
              have hv₀c₀ : G.Adj v₀ c₀ := hv₀_adj_other c₀ hc₀f hc₀v hc₀a
              have hd₀a₀ : d₀ ≠ a₀ := fun h => hex_adj c₀ hc₀_er hc₀v (h ▸ hc₀d₀.symm)
              by_cases hd₀z : d₀ = z
              · refine hclose_clean {v₀, c₀, z, w₁}
                  (connected_insert_of_adj G {c₀, z, w₁}
                    (connected_insert_of_adj G {z, w₁}
                      (connected_insert_star G z {w₁} fun u hu => by rw [mem_singleton.mp hu]; exact hzw₁.symm)
                      c₀ z (mem_insert_self _ _) (hd₀z ▸ hc₀d₀).symm)
                    v₀ c₀ (mem_insert_self _ _) hv₀c₀.symm)
                  (by have := card_insert_le v₀ ({c₀, z, w₁} : Finset V); have := card_insert_le c₀ ({z, w₁} : Finset V)
                      have := card_insert_le z ({w₁} : Finset V); simp at *; omega)
                  (mem_insert_self _ _) (Or.inr ⟨z, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), ha₀z⟩)
                  (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
                  (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
              · have hd₀S : d₀ ∈ S := by
                  by_contra hd₀nS
                  obtain ⟨⟨hc₀z, hc₀S⟩, hfc₀⟩ := (mem_filter.mp hc₀f).2
                  let k := f ⟨d₀, hd₀z, hd₀nS⟩
                  have hkj : k = j₀ := (hno ⟨c₀, hc₀z, hc₀S⟩ ⟨d₀, hd₀z, hd₀nS⟩ hc₀d₀).symm.trans hfc₀
                  exact hd₀_n (mem_erase.mpr ⟨hd₀a₀, mem_filter.mpr ⟨mem_univ d₀, ⟨hd₀z, hd₀nS⟩, hkj⟩⟩)
                have hw₁d₀ : G.Adj w₁ d₀ := hsing_all i₁ hi₁ w₁ hw₁ d₀ (mem_insert_of_mem hd₀S)
                refine hclose_clean {v₀, c₀, d₀, w₁, z}
                  (connected_insert_of_adj G {c₀, d₀, w₁, z}
                    (connected_insert_of_adj G {d₀, w₁, z}
                      (connected_insert_of_adj G {w₁, z}
                        (connected_insert_star G w₁ {z} fun u hu => by rw [mem_singleton.mp hu]; exact hzw₁)
                        d₀ w₁ (mem_insert_self _ _) hw₁d₀)
                      c₀ d₀ (mem_insert_self _ _) hc₀d₀.symm)
                    v₀ c₀ (mem_insert_self _ _) hv₀c₀.symm)
                  (by have := card_insert_le v₀ ({c₀, d₀, w₁, z} : Finset V); have := card_insert_le c₀ ({d₀, w₁, z} : Finset V)
                      have := card_insert_le d₀ ({w₁, z} : Finset V); have := card_insert_le w₁ ({z} : Finset V); simp at *; omega)
                  (mem_insert_self _ _) (Or.inr ⟨z, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))), ha₀z⟩)
                  (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))
                  (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
    · push Not at hhi
      let Big := I2.biUnion fib
      let slope : ℕ := if s = 7 then 5 else if s = 8 then 12 else 24
      have hconv : ∀ a ≤ Δ, (a + 1) * Nat.choose (min a (s - 3)) 3 ≤ slope * a := by
        intro a ha; dsimp only [slope]
        rcases hpair with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> interval_cases a <;> decide
      have hstrict : slope * Δ < (Δ - 3) * Nat.choose (s - 1) 3 := by
        dsimp only [slope]
        rcases hpair with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      have hsum_ub : ∑ v ∈ Big, ((S \ G.neighborFinset v).powersetCard 3).card < (Δ - 3) * (S.powersetCard 3).card := by
        rw [card_powersetCard, hSc]
        have hBig_sum : ∑ v ∈ Big, ((S \ G.neighborFinset v).powersetCard 3).card =
            ∑ i ∈ I2, ∑ v ∈ fib i, Nat.choose (S \ G.neighborFinset v).card 3 := by
          rw [sum_biUnion (fun i _ j _ hij => hfib_disj (mem_univ i) (mem_univ j) hij)]
          exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => card_powersetCard 3 _
        rw [hBig_sum]
        have hle_slope : ∑ i ∈ I2, ∑ v ∈ fib i, Nat.choose (S \ G.neighborFinset v).card 3 ≤ slope * ∑ i ∈ I2, ((fib i).card - 1) := by
          rw [mul_sum]
          refine sum_le_sum fun i hi => ?_
          have hfi2 : 2 ≤ (fib i).card := (mem_filter.mp hi).2
          have hfi_le : (fib i).card - 1 ≤ Δ := by
            have h1 := single_le_sum (fun j _ => Nat.zero_le ((fib j).card - 1)) hi; omega
          calc ∑ v ∈ fib i, Nat.choose (S \ G.neighborFinset v).card 3
              ≤ ∑ _v ∈ fib i, Nat.choose (min ((fib i).card - 1) (s - 3)) 3 := sum_le_sum fun v hv => by
                have h1 := hfib_miss i hi v hv; have h2 := hhi i hi v hv
                exact Nat.choose_le_choose 3 (le_min h1 (by omega))
            _ = (fib i).card * Nat.choose (min ((fib i).card - 1) (s - 3)) 3 := by simp
            _ = (((fib i).card - 1) + 1) * Nat.choose (min ((fib i).card - 1) (s - 3)) 3 := by rw [Nat.sub_add_cancel (by omega)]
            _ ≤ slope * ((fib i).card - 1) := hconv ((fib i).card - 1) hfi_le
        rw [hI2_sum] at hle_slope
        exact hle_slope.trans_lt hstrict
      obtain ⟨U, hUmem, hUR⟩ := exists_lt_miss_powersetCard_ld G S Big 3 (Δ - 3) hsum_ub
      obtain ⟨hUS, hU3⟩ := mem_powersetCard.mp hUmem
      let D := insert w₁ U
      have hD_card : D.card ≤ 4 := (card_insert_le w₁ U).trans (by omega)
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_star G w₁ U fun u hu => hsing_all i₁ hi₁ w₁ hw₁ u (mem_insert_of_mem (hUS hu))
      let R := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
      have hR_sub : R ⊆ Big.filter (fun v => ∀ u ∈ U, ¬ G.Adj u v) := fun v hv => by
        have hvno := (mem_filter.mp hv).2
        have hvz : v ≠ z := fun h => hvno w₁ (mem_insert_self _ _) (h ▸ hzw₁)
        have hvS : v ∉ S := fun hS => hvno w₁ (mem_insert_self _ _) (hsing_all i₁ hi₁ w₁ hw₁ v (mem_insert_of_mem hS))
        let i := f ⟨v, hvz, hvS⟩
        have hvi : v ∈ fib i := mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩
        by_cases hi2 : i ∈ I2
        · exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, hi2, hvi⟩, fun u hu => hvno u (mem_insert_of_mem hu)⟩
        · exfalso
          have hi1 : i ∈ I1 := mem_filter.mpr ⟨mem_univ i, by have := hfib_ne i; by_contra hne; exact hi2 (mem_filter.mpr ⟨mem_univ i, by omega⟩)⟩
          obtain ⟨u, huU⟩ := card_pos.mp (by omega : 0 < U.card)
          exact hvno u (mem_insert_of_mem huU) (hsing_all i hi1 v hvi u (mem_insert_of_mem (hUS huU))).symm
      have hR_le : R.card ≤ Δ - 4 := by have := card_le_card hR_sub; omega
      have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
      have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
      have h2sR : ((2 * s : ℕ) : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) := by exact_mod_cast h2s
      push_cast at h2sR; linarith

/-! ### Section 4: `k ≥ s` (`S.card = s - 1 + a`, `1 ≤ a`) Closure -/

private lemma delZ_largeD_k_ge_s_a1_allz (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ : ℕ}
    (hpair : (s = 7 ∧ (Δ = 7 ∨ Δ = 8)) ∨ (s = 8 ∧ (Δ = 8 ∨ Δ = 9)) ∨ (s = 9 ∧ Δ = 9))
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (hLs : Ls G < 2 * (s : ℝ))
    (S : Finset V) (hzS : z ∉ S) (hS_s : S.card = s)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (fib : Fin (S.card + 1) → Finset V)
    (hfib_disj : Set.Pairwise (Finset.univ : Finset (Fin (S.card + 1))) (fun i j => Disjoint (fib i) (fib j)))
    (hfib_eq : ∀ i, fib i = Finset.univ.filter (fun w => ∃ hw : w ≠ z ∧ w ∉ S, f ⟨w, hw⟩ = i))
    (I2 : Finset (Fin (S.card + 1))) (hI2_eq : I2 = Finset.univ.filter (fun i => 2 ≤ (fib i).card))
    (W1 R : Finset V) (hzW1 : z ∉ W1) (hdisj_W1R : Disjoint W1 R)
    (hpart : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W1 ∨ v ∈ R)
    (hW1_N : ∀ w ∈ W1, (G.neighborFinset w).erase z ⊆ S)
    (hR_eq_bi : R = I2.biUnion fib)
    (hI2_sum : ∑ i ∈ I2, ((fib i).card - 1) = Δ - 2)
    (hR_miss_fib : ∀ i ∈ I2, ∀ r ∈ fib i, (S \ G.neighborFinset r).card ≤ 1 + ((fib i).card - 1))
    (hR_miss_fib_nz : ∀ i ∈ I2, ∀ r ∈ fib i, ¬ G.Adj z r → (S \ G.neighborFinset r).card ≤ ((fib i).card - 1))
    (hW1_card : W1.card = s + 1 - I2.card)
    (hnonadj : ∀ w ∈ W1, G.Adj z w) : False := by
  have hW1_sub_z : W1 ⊆ G.neighborFinset z := fun w hw => (G.mem_neighborFinset z w).mpr (hnonadj w hw)
  have hW1_le : W1.card ≤ G.degree z := by rw [← G.card_neighborFinset_eq_degree]; exact card_le_card hW1_sub_z
  have hI2_ge2 : 2 ≤ I2.card := by omega
  have hI2_le : I2.card ≤ Δ - 2 := by
    calc I2.card = ∑ _i ∈ I2, 1 := by simp
      _ ≤ ∑ i ∈ I2, ((fib i).card - 1) := sum_le_sum fun i hi => by rw [hI2_eq] at hi; have := (mem_filter.mp hi).2; omega
      _ = Δ - 2 := hI2_sum
  have hW1_pos : 0 < W1.card := by omega
  obtain ⟨w₁, hw₁W1⟩ := card_pos.mp hW1_pos
  let A₁ := G.neighborFinset w₁ ∩ S
  have hA₁_ge : s - 1 ≤ A₁.card := by
    have h1 : (G.neighborFinset w₁).erase z ⊆ A₁ := fun u hu => mem_inter.mpr ⟨(mem_erase.mp hu).2, hW1_N w₁ hw₁W1 hu⟩
    have h2 := card_le_card h1; have h3 := hrest w₁ (fun h => hzW1 (h ▸ hw₁W1)); rw [← G.card_neighborFinset_eq_degree] at h3
    have h4 : (G.neighborFinset w₁).card - 1 ≤ ((G.neighborFinset w₁).erase z).card := by
      by_cases hm : z ∈ G.neighborFinset w₁; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
    omega
  have hW1_dom_auto : ∀ U ∈ A₁.powersetCard 2, ∀ v ∈ W1.erase w₁, ∃ w ∈ U, G.Adj w v := by
    intro U hU v hv
    obtain ⟨hUA, hU2⟩ := mem_powersetCard.mp hU
    have hvW1 := (mem_erase.mp hv).2; have hvz : v ≠ z := fun h => hzW1 (h ▸ hvW1)
    have hNwS : s - 1 ≤ (G.neighborFinset v ∩ S).card := by
      have h1 : (G.neighborFinset v).erase z ⊆ G.neighborFinset v ∩ S := fun u hu =>
        mem_inter.mpr ⟨(mem_erase.mp hu).2, hW1_N v hvW1 hu⟩
      have h2 := card_le_card h1; have h3 := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at h3
      have h4 : (G.neighborFinset v).card - 1 ≤ ((G.neighborFinset v).erase z).card := by
        by_cases hm : z ∈ G.neighborFinset v; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
      omega
    have hSmiss : (S \ G.neighborFinset v).card ≤ 1 := by
      rw [card_sdiff]; have hle := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S); omega
    by_contra hnoU; push Not at hnoU
    have hsub : U ⊆ S \ G.neighborFinset v := fun w hw =>
      mem_sdiff.mpr ⟨inter_subset_right (hUA hw), fun h => hnoU w hw ((G.mem_neighborFinset v w).mp h).symm⟩
    have hle := card_le_card hsub; omega
  have hRz_le : (R ∩ G.neighborFinset z).card ≤ I2.card - 2 := by
    have hdj : Disjoint W1 (R ∩ G.neighborFinset z) := hdisj_W1R.mono_right inter_subset_left
    have hsub : W1 ∪ (R ∩ G.neighborFinset z) ⊆ G.neighborFinset z := union_subset hW1_sub_z inter_subset_right
    have h1 := card_le_card hsub; rw [card_union_of_disjoint hdj, G.card_neighborFinset_eq_degree] at h1
    omega
  let maxp := Δ - 1 - I2.card
  let slope := (maxp + 1) * maxp / 2
  have hmaxp_pos : 1 ≤ maxp := by omega
  have hp_max : ∀ i ∈ I2, (fib i).card - 1 ≤ maxp := fun i hi => by
    have hsplit := add_sum_erase I2 (fun j => (fib j).card - 1) hi
    have hrest_ge : I2.card - 1 ≤ ∑ j ∈ I2.erase i, ((fib j).card - 1) := by
      calc I2.card - 1 = ∑ _j ∈ I2.erase i, 1 := by rw [sum_const, card_erase_of_mem hi, smul_eq_mul, mul_one]
        _ ≤ _ := sum_le_sum fun j hj => by
          have hj' := mem_of_mem_erase hj; rw [hI2_eq] at hj'; have := (mem_filter.mp hj').2; omega
    omega
  have hconv : ∀ p, 1 ≤ p → p ≤ maxp → (p + 1) * Nat.choose p 2 ≤ slope * (p - 1) := fun p hp1 hp2 => by
    by_cases hp_eq1 : p = 1
    · rw [hp_eq1]; simp
    · have hp2' : 2 ≤ p := by omega
      have heven_p : 2 ∣ p * (p - 1) := (Nat.even_mul_pred_self p).two_dvd
      rw [Nat.choose_two_right p]
      have hmul : (p + 1) * (p * (p - 1) / 2) = ((p + 1) * p) / 2 * (p - 1) := by
        have hdiv1 : p * (p - 1) / 2 * (p + 1) = (p + 1) * (p * (p - 1)) / 2 := by
          rw [Nat.mul_comm _ (p + 1), Nat.mul_div_assoc (p + 1) heven_p]
        have hdiv2 : (p + 1) * p * (p - 1) / 2 = (p + 1) * p / 2 * (p - 1) := by
          have hdivp : 2 ∣ (p + 1) * p := by rw [Nat.mul_comm]; exact (Nat.even_mul_succ_self p).two_dvd
          rw [Nat.mul_comm ((p + 1) * p) (p - 1), Nat.mul_div_assoc (p - 1) hdivp, Nat.mul_comm]
        rw [Nat.mul_comm (p + 1) (p * (p - 1) / 2), hdiv1, ← Nat.mul_assoc, hdiv2]
      rw [hmul]
      exact Nat.mul_le_mul_right (p - 1) (Nat.div_le_div_right (Nat.mul_le_mul (by omega) hp2))
  have hstep_z : ∀ p, 1 ≤ p → p ≤ maxp → Nat.choose (p + 1) 2 ≤ Nat.choose p 2 + maxp := fun p hp1 hp2 => by
    rw [show Nat.choose (p + 1) 2 = Nat.choose p 1 + Nat.choose p 2 from Nat.choose_succ_succ p 1, Nat.choose_one_right]; omega
  have hR_sum_le : ∑ v ∈ R, ((A₁ \ G.neighborFinset v).powersetCard 2).card ≤
      slope * (Δ - 2 - I2.card) + (I2.card - 2) * maxp := by
    have h1 : ∀ v ∈ R, ((A₁ \ G.neighborFinset v).powersetCard 2).card ≤
        (if v ∈ R ∩ G.neighborFinset z then maxp else 0) +
        ∑ i ∈ I2, if v ∈ fib i then Nat.choose ((fib i).card - 1) 2 else 0 := fun v hv => by
      rw [hR_eq_bi] at hv; obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
      have hpi1 : 1 ≤ (fib i).card - 1 := by rw [hI2_eq] at hi; have := (mem_filter.mp hi).2; omega
      have hpi_max : (fib i).card - 1 ≤ maxp := hp_max i hi
      have hsum_single : (∑ j ∈ I2, if v ∈ fib j then Nat.choose ((fib j).card - 1) 2 else 0) =
          Nat.choose ((fib i).card - 1) 2 := by
        rw [sum_eq_single i]
        · rw [if_pos hvi]
        · intro j hj hji; rw [if_neg fun hvj => (Finset.disjoint_left.mp (hfib_disj (mem_univ i) (mem_univ j) hji.symm)) hvi hvj]
        · intro hni; exact absurd hi hni
      rw [hsum_single, card_powersetCard]
      have hsub : A₁ \ G.neighborFinset v ⊆ S \ G.neighborFinset v := sdiff_subset_sdiff inter_subset_right (Subset.refl _)
      by_cases hvz : G.Adj z v
      · rw [if_pos (mem_inter.mpr ⟨hR_eq_bi ▸ hv, (G.mem_neighborFinset z v).mpr hvz⟩)]
        have hm := (card_le_card hsub).trans (hR_miss_fib i hi v hvi)
        have h2 := Nat.choose_le_choose 2 (show (A₁ \ G.neighborFinset v).card ≤ ((fib i).card - 1) + 1 by omega)
        have h3 := hstep_z ((fib i).card - 1) hpi1 hpi_max
        omega
      · rw [if_neg (fun h => hvz ((G.mem_neighborFinset z v).mp (mem_inter.mp h).2))]
        have hm := (card_le_card hsub).trans (hR_miss_fib_nz i hi v hvi hvz)
        have h2 := Nat.choose_le_choose 2 (show (A₁ \ G.neighborFinset v).card ≤ (fib i).card - 1 by omega)
        omega
    calc ∑ v ∈ R, ((A₁ \ G.neighborFinset v).powersetCard 2).card
        ≤ ∑ v ∈ R, ((if v ∈ R ∩ G.neighborFinset z then maxp else 0) +
            ∑ i ∈ I2, if v ∈ fib i then Nat.choose ((fib i).card - 1) 2 else 0) := sum_le_sum h1
      _ = (∑ v ∈ R, if v ∈ R ∩ G.neighborFinset z then maxp else 0) +
            ∑ i ∈ I2, ∑ v ∈ R, (if v ∈ fib i then Nat.choose ((fib i).card - 1) 2 else 0) := by
          rw [sum_add_distrib, sum_comm]
      _ ≤ (I2.card - 2) * maxp + slope * (Δ - 2 - I2.card) := by
          have hz_part : (∑ v ∈ R, if v ∈ R ∩ G.neighborFinset z then maxp else 0) ≤ (I2.card - 2) * maxp := by
            rw [← sum_filter]
            have heq : R.filter (fun v => v ∈ R ∩ G.neighborFinset z) = R ∩ G.neighborFinset z := by
              ext v; simp [mem_filter, mem_inter]
            rw [heq, sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hRz_le
          have hfib_part : ∑ i ∈ I2, ∑ v ∈ R, (if v ∈ fib i then Nat.choose ((fib i).card - 1) 2 else 0) ≤
              slope * (Δ - 2 - I2.card) := by
            have hsum_m2 : ∑ i ∈ I2, ((fib i).card - 2) = Δ - 2 - I2.card := by
              have hadd : ∑ i ∈ I2, ((fib i).card - 2 + 1) = ∑ i ∈ I2, ((fib i).card - 1) :=
                sum_congr rfl fun i hi => by rw [hI2_eq] at hi; have := (mem_filter.mp hi).2; omega
              rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hadd; omega
            calc ∑ i ∈ I2, ∑ v ∈ R, (if v ∈ fib i then Nat.choose ((fib i).card - 1) 2 else 0)
                = ∑ i ∈ I2, (fib i).card * Nat.choose ((fib i).card - 1) 2 := by
                  refine sum_congr rfl fun i hi => ?_
                  rw [← sum_filter]
                  have heq : R.filter (fun v => v ∈ fib i) = fib i := by
                    ext v; simp only [mem_filter, and_iff_right_iff_imp]; intro hv; rw [hR_eq_bi]; exact mem_biUnion.mpr ⟨i, hi, hv⟩
                  rw [heq, sum_const, smul_eq_mul]
              _ ≤ ∑ i ∈ I2, slope * ((fib i).card - 2) := sum_le_sum fun i hi => by
                  rw [hI2_eq] at hi; have hfi2 : 2 ≤ (fib i).card := (mem_filter.mp hi).2
                  have hpi_max : (fib i).card - 1 ≤ maxp := hp_max i (hI2_eq ▸ hi)
                  have heq1 : (fib i).card = ((fib i).card - 1) + 1 := by omega
                  have heq2 : ((fib i).card - 1) - 1 = (fib i).card - 2 := by omega
                  calc (fib i).card * Nat.choose ((fib i).card - 1) 2
                      = (((fib i).card - 1) + 1) * Nat.choose ((fib i).card - 1) 2 := by conv_lhs => arg 1; rw [heq1]
                    _ ≤ slope * (((fib i).card - 1) - 1) := hconv ((fib i).card - 1) (by omega) hpi_max
                    _ = slope * ((fib i).card - 2) := by rw [heq2]
              _ = slope * ∑ i ∈ I2, ((fib i).card - 2) := by rw [← mul_sum]
              _ = slope * (Δ - 2 - I2.card) := by rw [hsum_m2]
          omega
      _ = slope * (Δ - 2 - I2.card) + (I2.card - 2) * maxp := add_comm _ _
  have hstrict : slope * (Δ - 2 - I2.card) + (I2.card - 2) * maxp < (Δ - 3) * Nat.choose (s - 1) 2 := by
    dsimp only [slope, maxp]
    set k2 := I2.card
    rcases hpair with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> interval_cases k2 <;> decide
  have hsum_lt : ∑ v ∈ R, ((A₁ \ G.neighborFinset v).powersetCard 2).card < (Δ - 3) * (A₁.powersetCard 2).card := by
    rw [card_powersetCard]
    have h2 : (Δ - 3) * Nat.choose (s - 1) 2 ≤ (Δ - 3) * Nat.choose A₁.card 2 :=
      Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 hA₁_ge)
    omega
  obtain ⟨U, hUmem, hUR⟩ := exists_lt_miss_powersetCard_ld G A₁ R 2 (Δ - 3) hsum_lt
  obtain ⟨hUA, hU2⟩ := mem_powersetCard.mp hUmem
  let D : Finset V := insert w₁ U
  have hD_card : D.card ≤ 3 := (card_insert_le w₁ U).trans (by omega)
  have hD_conn : (G.induce (D : Set V)).Connected :=
    connected_insert_star G w₁ U fun u hu => (G.mem_neighborFinset w₁ u).mp (mem_inter.mp (hUA hu)).1
  let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
  have hUncov_sub : Uncov ⊆ (S \ A₁) ∪ R.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v) := fun v hv => by
    have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
    rcases hpart v with rfl | hvS | hvW1 | hvR
    · exact absurd (hnonadj w₁ hw₁W1).symm (hvno w₁ (mem_insert_self _ _))
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hvS, fun h => hvno w₁ (mem_insert_self _ _) ((G.mem_neighborFinset w₁ v).mp (mem_inter.mp h).1)⟩)
    · have hvne : v ≠ w₁ := fun h => hvnotD (h ▸ mem_insert_self _ _)
      obtain ⟨w, hwU, hwv⟩ := hW1_dom_auto U hUmem v (mem_erase.mpr ⟨hvne, hvW1⟩)
      exact absurd hwv (hvno w (mem_insert_of_mem hwU))
    · exact mem_union_right _ (mem_filter.mpr ⟨hvR, fun w hw => hvno w (mem_insert_of_mem hw)⟩)
  have hS_A₁ : (S \ A₁).card ≤ 1 := by
    dsimp only [A₁] at hA₁_ge ⊢; rw [Finset.card_sdiff_of_subset inter_subset_right]; omega
  have hUncov_le : Uncov.card ≤ Δ - 3 := by
    have h1 := (card_le_card hUncov_sub).trans (card_union_le _ _); omega
  have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
  have h2s : 2 * s ≤ Fintype.card V - D.card - Uncov.card := by omega
  have h2sR : ((2 * s : ℕ) : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h2s
  push_cast at h2sR; linarith

private lemma delZ_largeD_k_ge_s (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ a : ℕ}
    (hpair : (s = 7 ∧ (Δ = 7 ∨ Δ = 8)) ∨ (s = 8 ∧ (Δ = 8 ∨ Δ = 9)) ∨ (s = 9 ∧ Δ = 9))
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
  have hs7 : 7 ≤ s := by rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hΔ_lo : s ≤ Δ := by rcases hpair with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hΔ_hi : Δ ≤ s + 1 := by rcases hpair with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  let fib : Fin (S.card + 1) → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (S.card + 1))) fib := fun i _ j _ hij =>
    Finset.disjoint_left.mpr fun w hw1 hw2 => by
      simp only [fib, mem_filter, mem_univ, true_and] at hw1 hw2
      exact hij (hw1.choose_spec.symm.trans hw2.choose_spec)
  have hfib_ne : ∀ i, 1 ≤ (fib i).card := fun i => by
    obtain ⟨u, hu⟩ := hf i; exact card_pos.mpr ⟨u.1, mem_filter.mpr ⟨mem_univ u.1, u.2, hu⟩⟩
  have hunion_eq : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
    ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hwz : w = z; exact Or.inr (Or.inl hwz)
    by_cases hwS : w ∈ S; exact Or.inr (Or.inr hwS)
    exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
  have hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S) := Finset.disjoint_left.mpr fun w hw1 hw2 => by
    simp only [mem_biUnion, mem_univ, true_and, fib, mem_filter] at hw1
    obtain ⟨_, ⟨hwz, hwS⟩, _⟩ := hw1
    rcases mem_insert.mp hw2 with rfl | hwS'; exact hwz rfl; exact hwS hwS'
  have hsum_fib : ∑ i : Fin (S.card + 1), (fib i).card = s + Δ - a := by
    have h := congrArg Finset.card hunion_eq
    rw [card_union_of_disjoint hdisj_zS, card_biUnion hfib_disj, card_insert_of_notMem hzS, card_univ] at h; omega
  let I1 : Finset (Fin (S.card + 1)) := Finset.univ.filter (fun i => (fib i).card = 1)
  let I2 : Finset (Fin (S.card + 1)) := Finset.univ.filter (fun i => 2 ≤ (fib i).card)
  have hI_disj : Disjoint I1 I2 := Finset.disjoint_left.mpr fun i h1 h2 => by
    simp only [I1, I2, mem_filter] at h1 h2; omega
  have hI_un : I1 ∪ I2 = Finset.univ := by
    ext i; simp only [mem_union, I1, I2, mem_filter, mem_univ, true_and, iff_true]; have := hfib_ne i; omega
  have hI_part : I1.card + I2.card = s + a := by
    have h1 := congrArg Finset.card hI_un
    rw [card_union_of_disjoint hI_disj, card_univ, Fintype.card_fin] at h1; omega
  let W1 : Finset V := I1.biUnion fib
  let R : Finset V := I2.biUnion fib
  have hW1_card : W1.card = I1.card := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _))]
    calc ∑ i ∈ I1, (fib i).card = ∑ _i ∈ I1, 1 := sum_congr rfl fun i hi => (mem_filter.mp hi).2
      _ = I1.card := by rw [sum_const, smul_eq_mul, mul_one]
  have hR_ge : 2 * I2.card ≤ R.card := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _))]
    calc 2 * I2.card = ∑ _i ∈ I2, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ i ∈ I2, (fib i).card := sum_le_sum fun i hi => (mem_filter.mp hi).2
  have hW1_R_sum : W1.card + R.card = s + Δ - a := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _)), card_biUnion (hfib_disj.subset (subset_univ _)),
        ← sum_union hI_disj, hI_un]
    exact hsum_fib
  have h2a_le : 2 * a ≤ Δ := by omega
  have hI2_sum : ∑ i ∈ I2, ((fib i).card - 1) = Δ - 2 * a := by
    have h1 : ∑ i ∈ I2, ((fib i).card - 1) + I2.card = R.card := by
      have hadd : ∑ i ∈ I2, ((fib i).card - 1 + 1) = ∑ i ∈ I2, (fib i).card :=
        sum_congr rfl fun i hi => Nat.sub_add_cancel (by have := (mem_filter.mp hi).2; omega)
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hadd
      rw [card_biUnion (hfib_disj.subset (subset_univ _))]
      exact hadd
    omega
  have hzW1 : z ∉ W1 := fun h => by
    simp only [W1, mem_biUnion, fib, mem_filter] at h
    obtain ⟨_, _, _, ⟨hz, _⟩, _⟩ := h; exact hz rfl
  have hdisj_W1R : Disjoint W1 R := Finset.disjoint_left.mpr fun w hw1 hw2 => by
    obtain ⟨i, hi1, hwi⟩ := mem_biUnion.mp hw1; obtain ⟨j, hj2, hwj⟩ := mem_biUnion.mp hw2
    have hij : i ≠ j := fun h => (Finset.disjoint_left.mp hI_disj) hi1 (h ▸ hj2)
    exact (Finset.disjoint_left.mp (hfib_disj (mem_univ i) (mem_univ j) hij)) hwi hwj
  have hW1_N : ∀ w ∈ W1, (G.neighborFinset w).erase z ⊆ S := fun w hw u hu => by
    have huz : u ≠ z := (mem_erase.mp hu).1
    have hwu : G.Adj w u := (G.mem_neighborFinset w u).mp (mem_erase.mp hu).2
    simp only [W1, mem_biUnion, I1, mem_filter, mem_univ, true_and] at hw
    obtain ⟨i, hi1, hwi⟩ := hw; obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hwi).2
    by_contra huS
    have hui : u ∈ fib i :=
      mem_filter.mpr ⟨mem_univ u, ⟨huz, huS⟩, (hno ⟨w, hwz, hwS⟩ ⟨u, huz, huS⟩ hwu).symm.trans hfw⟩
    have hle := card_le_card (insert_subset hwi (singleton_subset_iff.mpr hui))
    rw [card_pair hwu.ne] at hle; omega
  have hpart : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W1 ∨ v ∈ R := fun v => by
    by_cases hvz : v = z; exact Or.inl hvz
    by_cases hvS : v ∈ S; exact Or.inr (Or.inl hvS)
    have hv_fib : v ∈ Finset.univ.biUnion fib := by
      rcases mem_union.mp (hunion_eq ▸ mem_univ v) with h1 | h2; exact h1
      exfalso; rcases mem_insert.mp h2 with rfl | hS; exact hvz rfl; exact hvS hS
    obtain ⟨i, _, hvi⟩ := mem_biUnion.mp hv_fib
    by_cases h1 : (fib i).card = 1
    · exact Or.inr (Or.inr (Or.inl (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, h1⟩, hvi⟩)))
    · have := hfib_ne i
      exact Or.inr (Or.inr (Or.inr (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, by omega⟩, hvi⟩)))
  by_cases heven : Δ = 2 * a
  · have ha3 : 3 ≤ a := by omega
    have hR_empty : R = ∅ := card_eq_zero.mp (by omega)
    have hW1_eq : W1.card = s + a := by omega
    have hineq : a * s < Nat.choose s (a - 1) := by
      rcases hpair with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · have : a = 4 := by omega
        subst this; decide
      · have : a = 4 := by omega
        subst this; decide
      · omega
      · omega
    have hn' : Fintype.card V = 2 * s + 2 * a := by rw [← heven]; exact hn
    have hls := delZ_tight_even_star_close G hConn z (by omega) ha3 hineq hn' hrest hdz S W1 hzW1
      (fun v => by rcases hpart v with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); rw [hR_empty] at h; exact absurd h (notMem_empty v))
      hScard hW1_eq hW1_N
    linarith
  · by_cases hodd : Δ = 2 * a + 1
    · have ha2 : 2 ≤ a := by omega
      have hI2_card : I2.card = 1 := by
        have hR_eq : R.card = I2.card + 1 := by omega
        rcases Nat.eq_zero_or_pos I2.card with h0 | hpos
        · have hempty : I2 = ∅ := card_eq_zero.mp h0
          have hz : R = ∅ := by dsimp only [R]; rw [hempty, biUnion_empty]
          rw [hz] at hR_eq; simp only [card_empty] at hR_eq; omega
        · omega
      have hR_card : R.card = 2 := by omega
      have hW1_eq : W1.card = s + a - 1 := by omega
      obtain ⟨i0, hi0⟩ := card_eq_one.mp hI2_card
      have hR_eq_fib : R = fib i0 := by dsimp only [R]; rw [hi0, singleton_biUnion]
      have hR_miss : ∀ r ∈ R, (S \ G.neighborFinset r).card ≤ a + 1 := fun r hr => by
        have hri : r ∈ fib i0 := hR_eq_fib ▸ hr
        obtain ⟨⟨hrz, hrS⟩, hfr⟩ := (mem_filter.mp hri).2
        have hsub : G.neighborFinset r ⊆ (R.erase r) ∪ insert z (G.neighborFinset r ∩ S) := fun u hu => by
          have hru : G.Adj r u := (G.mem_neighborFinset r u).mp hu
          by_cases huz : u = z; exact mem_union_right _ (huz.symm ▸ mem_insert_self z _)
          by_cases huS : u ∈ S; exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hu, huS⟩))
          refine mem_union_left _ (mem_erase.mpr ⟨hru.ne.symm, ?_⟩)
          rw [hR_eq_fib]; exact mem_filter.mpr ⟨mem_univ u, ⟨huz, huS⟩, (hno ⟨r, hrz, hrS⟩ ⟨u, huz, huS⟩ hru).symm.trans hfr⟩
        have hdeg := hrest r hrz; rw [← G.card_neighborFinset_eq_degree] at hdeg
        have hle := card_le_card hsub
        have h1 := card_union_le (R.erase r) (insert z (G.neighborFinset r ∩ S))
        have h2 := card_insert_le z (G.neighborFinset r ∩ S)
        rw [card_erase_of_mem hr, hR_card] at h1
        have hSdiff : (S \ G.neighborFinset r).card = S.card - (G.neighborFinset r ∩ S).card := card_sdiff
        have hleS : (G.neighborFinset r ∩ S).card ≤ S.card := card_le_card inter_subset_right
        omega
      have hineq : s + 3 * a < Nat.choose s a := by
        rcases hpair with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
        · have : a = 3 := by omega
          subst this; decide
        · omega
        · omega
        · have : a = 4 := by omega
          subst this; decide
        · have : a = 4 := by omega
          subst this; decide
      have hn' : Fintype.card V = 2 * s + (2 * a + 1) := by rw [← hodd]; exact hn
      have hls := delZ_tight_odd_star_close G hConn z (by omega) ha2 hineq hn' hrest hdz
        S W1 R hzW1 hdisj_W1R hpart hScard hW1_eq hR_card hW1_N hR_miss
      linarith
    · have hwide : 2 * a + 2 ≤ Δ := by omega
      have hR_miss_fib : ∀ i ∈ I2, ∀ r ∈ fib i, (S \ G.neighborFinset r).card ≤ a + ((fib i).card - 1) := fun i hi r hr => by
        obtain ⟨⟨hrz, hrS⟩, hfr⟩ := (mem_filter.mp hr).2
        have hsub : G.neighborFinset r ⊆ ((fib i).erase r) ∪ insert z (G.neighborFinset r ∩ S) := fun u hu => by
          have hru : G.Adj r u := (G.mem_neighborFinset r u).mp hu
          by_cases huz : u = z; exact mem_union_right _ (huz.symm ▸ mem_insert_self z _)
          by_cases huS : u ∈ S; exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hu, huS⟩))
          exact mem_union_left _ (mem_erase.mpr ⟨hru.ne.symm, mem_filter.mpr ⟨mem_univ u, ⟨huz, huS⟩,
            (hno ⟨r, hrz, hrS⟩ ⟨u, huz, huS⟩ hru).symm.trans hfr⟩⟩)
        have hdeg := hrest r hrz; rw [← G.card_neighborFinset_eq_degree] at hdeg
        have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le _ _) _))
        rw [card_erase_of_mem hr] at h1
        have hSdiff : (S \ G.neighborFinset r).card = S.card - (G.neighborFinset r ∩ S).card := card_sdiff
        have hleS : (G.neighborFinset r ∩ S).card ≤ S.card := card_le_card inter_subset_right
        omega
      have hR_miss_fib_nz : ∀ i ∈ I2, ∀ r ∈ fib i, ¬ G.Adj z r → (S \ G.neighborFinset r).card ≤ a + ((fib i).card - 1) - 1 := fun i hi r hr hnz => by
        obtain ⟨⟨hrz, hrS⟩, hfr⟩ := (mem_filter.mp hr).2
        have hsub : G.neighborFinset r ⊆ ((fib i).erase r) ∪ (G.neighborFinset r ∩ S) := fun u hu => by
          have hru : G.Adj r u := (G.mem_neighborFinset r u).mp hu
          by_cases huz : u = z; exact absurd (huz ▸ hru.symm) hnz
          by_cases huS : u ∈ S; exact mem_union_right _ (mem_inter.mpr ⟨hu, huS⟩)
          exact mem_union_left _ (mem_erase.mpr ⟨hru.ne.symm, mem_filter.mpr ⟨mem_univ u, ⟨huz, huS⟩,
            (hno ⟨r, hrz, hrS⟩ ⟨u, huz, huS⟩ hru).symm.trans hfr⟩⟩)
        have hdeg := hrest r hrz; rw [← G.card_neighborFinset_eq_degree] at hdeg
        have h1 := (card_le_card hsub).trans (card_union_le _ _)
        rw [card_erase_of_mem hr] at h1
        have hSdiff : (S \ G.neighborFinset r).card = S.card - (G.neighborFinset r ∩ S).card := card_sdiff
        have hleS : (G.neighborFinset r ∩ S).card ≤ S.card := card_le_card inter_subset_right
        omega
      by_cases ha2 : 2 ≤ a
      · have ha_hi : a ≤ 3 := by omega
        by_cases hnonadj2 : ∃ x₀ ∈ W1, ¬ G.Adj z x₀
        · obtain ⟨x₀, hx₀W1, hx₀z⟩ := hnonadj2
          let A := G.neighborFinset x₀ ∩ S
          have hA_eq : A = G.neighborFinset x₀ := by
            ext v; simp only [A, mem_inter, and_iff_left_iff_imp]; intro hv
            have hvz : v ≠ z := fun h => hx₀z (h ▸ (G.mem_neighborFinset x₀ v).mp hv).symm
            exact hW1_N x₀ hx₀W1 (mem_erase.mpr ⟨hvz, hv⟩)
          have hA_card : s ≤ A.card := by rw [hA_eq, G.card_neighborFinset_eq_degree]; exact hrest x₀ (fun h => hzW1 (h ▸ hx₀W1))
          have hW1_dom_auto : ∀ U ∈ A.powersetCard (a + 1), ∀ v ∈ W1.erase x₀, ∃ w ∈ U, G.Adj w v := by
            intro U hU v hv
            obtain ⟨hUA, hUa⟩ := mem_powersetCard.mp hU
            have hvW1 := (mem_erase.mp hv).2; have hvz : v ≠ z := fun h => hzW1 (h ▸ hvW1)
            have hNwS : s - 1 ≤ (G.neighborFinset v ∩ S).card := by
              have h1 : (G.neighborFinset v).erase z ⊆ G.neighborFinset v ∩ S := fun u hu =>
                mem_inter.mpr ⟨(mem_erase.mp hu).2, hW1_N v hvW1 hu⟩
              have h2 := card_le_card h1; have h3 := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at h3
              have h4 : (G.neighborFinset v).card - 1 ≤ ((G.neighborFinset v).erase z).card := by
                by_cases hm : z ∈ G.neighborFinset v; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
              omega
            have hSmiss : (S \ G.neighborFinset v).card ≤ a := by
              have h1 : (S \ G.neighborFinset v).card = S.card - (G.neighborFinset v ∩ S).card := card_sdiff
              have h2 : (G.neighborFinset v ∩ S).card ≤ S.card := card_le_card inter_subset_right
              omega
            by_contra hnoU; push Not at hnoU
            have hsub : U ⊆ S \ G.neighborFinset v := fun w hw =>
              mem_sdiff.mpr ⟨inter_subset_right (hUA hw), fun h => hnoU w hw ((G.mem_neighborFinset v w).mp h).symm⟩
            have hle := card_le_card hsub; omega
          have hineq : (Δ - 2 * a + 1) * Nat.choose (Δ - a) (a + 1) < (Δ - 2 * a - 1) * Nat.choose s (a + 1) := by
            rcases hpair with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
            · have : a = 2 := by omega
              subst this; decide
            · interval_cases a <;> decide
            · interval_cases a <;> decide
            · interval_cases a <;> decide
            · interval_cases a <;> decide
          have hsum_lt : ∑ v ∈ R, ((A \ G.neighborFinset v).powersetCard (a + 1)).card < (Δ - 2 * a - 1) * (A.powersetCard (a + 1)).card := by
            have hrem_pos : 0 < Δ - 2 * a := by omega
            have hfib_step_mul : ∀ i ∈ I2,
                (Δ - 2 * a) * ((fib i).card * Nat.choose (a + ((fib i).card - 1)) (a + 1)) ≤
                ((fib i).card - 1) * ((Δ - 2 * a + 1) * Nat.choose (Δ - a) (a + 1)) := by
              intro i hi
              have hfi2 : 2 ≤ (fib i).card := (mem_filter.mp hi).2
              set p := (fib i).card - 1
              have hp_lo : 1 ≤ p := by omega
              have hp_hi : p ≤ Δ - 2 * a := by
                have := single_le_sum (fun j _ => Nat.zero_le ((fib j).card - 1)) hi; omega
              have hfi_eq : (fib i).card = p + 1 := by omega
              rw [hfi_eq]
              rcases hpair with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
                interval_cases a <;> interval_cases p <;> decide
            have hR_sum_mul : (Δ - 2 * a) * ∑ v ∈ R, ((A \ G.neighborFinset v).powersetCard (a + 1)).card ≤
                (Δ - 2 * a) * ((Δ - 2 * a + 1) * Nat.choose (Δ - a) (a + 1)) := by
              have hR_eq : ∑ v ∈ R, ((A \ G.neighborFinset v).powersetCard (a + 1)).card =
                  ∑ i ∈ I2, ∑ v ∈ fib i, Nat.choose (A \ G.neighborFinset v).card (a + 1) := by
                rw [sum_biUnion (fun i _ j _ hij => hfib_disj (mem_univ i) (mem_univ j) hij)]
                exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => card_powersetCard (a + 1) _
              rw [hR_eq, mul_sum]
              calc ∑ i ∈ I2, (Δ - 2 * a) * ∑ v ∈ fib i, Nat.choose (A \ G.neighborFinset v).card (a + 1)
                  ≤ ∑ i ∈ I2, (Δ - 2 * a) * ((fib i).card * Nat.choose (a + ((fib i).card - 1)) (a + 1)) := by
                    refine sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
                    calc ∑ v ∈ fib i, Nat.choose (A \ G.neighborFinset v).card (a + 1)
                        ≤ ∑ _v ∈ fib i, Nat.choose (a + ((fib i).card - 1)) (a + 1) := sum_le_sum fun v hv => by
                          have hsub : A \ G.neighborFinset v ⊆ S \ G.neighborFinset v :=
                            sdiff_subset_sdiff inter_subset_right (Subset.refl _)
                          exact Nat.choose_le_choose (a + 1) ((card_le_card hsub).trans (hR_miss_fib i hi v hv))
                      _ = (fib i).card * Nat.choose (a + ((fib i).card - 1)) (a + 1) := by simp
                _ ≤ ∑ i ∈ I2, ((fib i).card - 1) * ((Δ - 2 * a + 1) * Nat.choose (Δ - a) (a + 1)) := sum_le_sum hfib_step_mul
                _ = (∑ i ∈ I2, ((fib i).card - 1)) * ((Δ - 2 * a + 1) * Nat.choose (Δ - a) (a + 1)) := by rw [sum_mul]
                _ = (Δ - 2 * a) * ((Δ - 2 * a + 1) * Nat.choose (Δ - a) (a + 1)) := by rw [hI2_sum]
            have hR_sum_le : ∑ v ∈ R, ((A \ G.neighborFinset v).powersetCard (a + 1)).card ≤
                (Δ - 2 * a + 1) * Nat.choose (Δ - a) (a + 1) := Nat.le_of_mul_le_mul_left hR_sum_mul hrem_pos
            have h2 : (Δ - 2 * a - 1) * Nat.choose s (a + 1) ≤ (Δ - 2 * a - 1) * (A.powersetCard (a + 1)).card := by
              rw [card_powersetCard]; exact Nat.mul_le_mul_left _ (Nat.choose_le_choose (a + 1) hA_card)
            omega
          obtain ⟨U, hUmem, hUR⟩ := exists_lt_miss_powersetCard_ld G A R (a + 1) (Δ - 2 * a - 1) hsum_lt
          have hls := delZ_star_cds_of_lt_ld G hConn z (u := a + 1) (m := Δ - 2 * a - 2) (by omega) (by omega) hn hrest ha1
            S W1 R hzW1 hpart hScard hW1_N x₀ hx₀W1 hx₀z U hUmem (hW1_dom_auto U hUmem) (by omega)
          linarith
        · push Not at hnonadj2
          have hW1_sub_z : W1 ⊆ G.neighborFinset z := fun w hw => (G.mem_neighborFinset z w).mpr (hnonadj2 w hw)
          have hW1_le : W1.card ≤ G.degree z := by rw [← G.card_neighborFinset_eq_degree]; exact card_le_card hW1_sub_z
          have hI2_le : I2.card ≤ Δ - 2 * a := by
            calc I2.card = ∑ _i ∈ I2, 1 := by simp
              _ ≤ ∑ i ∈ I2, ((fib i).card - 1) := sum_le_sum fun i hi => by have := (mem_filter.mp hi).2; omega
              _ = Δ - 2 * a := hI2_sum
          have ha2_eq : a = 2 := by omega
          subst ha2_eq
          have hI2_ge3 : 3 ≤ I2.card := by omega
          have hW1_pos : 0 < W1.card := by omega
          obtain ⟨w₁, hw₁W1⟩ := card_pos.mp hW1_pos
          let A₁ := G.neighborFinset w₁ ∩ S
          have hA₁_ge : s - 1 ≤ A₁.card := by
            have h1 : (G.neighborFinset w₁).erase z ⊆ A₁ := fun u hu => mem_inter.mpr ⟨(mem_erase.mp hu).2, hW1_N w₁ hw₁W1 hu⟩
            have h2 := card_le_card h1; have h3 := hrest w₁ (fun h => hzW1 (h ▸ hw₁W1)); rw [← G.card_neighborFinset_eq_degree] at h3
            have h4 : (G.neighborFinset w₁).card - 1 ≤ ((G.neighborFinset w₁).erase z).card := by
              by_cases hm : z ∈ G.neighborFinset w₁; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
            omega
          have hW1_dom_auto : ∀ U ∈ A₁.powersetCard 3, ∀ v ∈ W1.erase w₁, ∃ w ∈ U, G.Adj w v := by
            intro U hU v hv
            obtain ⟨hUA, hU3⟩ := mem_powersetCard.mp hU
            have hvW1 := (mem_erase.mp hv).2; have hvz : v ≠ z := fun h => hzW1 (h ▸ hvW1)
            have hNwS : s - 1 ≤ (G.neighborFinset v ∩ S).card := by
              have h1 : (G.neighborFinset v).erase z ⊆ G.neighborFinset v ∩ S := fun u hu =>
                mem_inter.mpr ⟨(mem_erase.mp hu).2, hW1_N v hvW1 hu⟩
              have h2 := card_le_card h1; have h3 := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at h3
              have h4 : (G.neighborFinset v).card - 1 ≤ ((G.neighborFinset v).erase z).card := by
                by_cases hm : z ∈ G.neighborFinset v; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
              omega
            have hSmiss : (S \ G.neighborFinset v).card ≤ 2 := by
              rw [card_sdiff]; have hle := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S); omega
            by_contra hnoU; push Not at hnoU
            have hsub : U ⊆ S \ G.neighborFinset v := fun w hw =>
              mem_sdiff.mpr ⟨inter_subset_right (hUA hw), fun h => hnoU w hw ((G.mem_neighborFinset v w).mp h).symm⟩
            have hle := card_le_card hsub; omega
          have hR_eq_len : R.card = Δ - 4 + I2.card := by
            have hadd : ∑ i ∈ I2, ((fib i).card - 1 + 1) = ∑ i ∈ I2, (fib i).card :=
              sum_congr rfl fun i hi => Nat.sub_add_cancel (by have := (mem_filter.mp hi).2; omega)
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← card_biUnion (hfib_disj.subset (subset_univ _))] at hadd
            change R.card = Δ - 4 + I2.card; omega
          let maxp := Δ - 3 - I2.card
          have hp_max : ∀ i ∈ I2, (fib i).card - 1 ≤ maxp := fun i hi => by
            have hsplit := add_sum_erase I2 (fun j => (fib j).card - 1) hi
            have hrest_ge : I2.card - 1 ≤ ∑ j ∈ I2.erase i, ((fib j).card - 1) := by
              calc I2.card - 1 = ∑ _j ∈ I2.erase i, 1 := by rw [sum_const, card_erase_of_mem hi, smul_eq_mul, mul_one]
                _ ≤ _ := sum_le_sum fun j hj => by have := (mem_filter.mp (mem_of_mem_erase hj)).2; omega
            omega
          have hstrict : (Δ - 4 + I2.card) * Nat.choose (maxp + 2) 3 < (Δ - 5) * Nat.choose (s - 1) 3 := by
            dsimp only [maxp]
            set k2 := I2.card
            rcases hpair with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> interval_cases k2 <;> decide
          have hsum_lt : ∑ v ∈ R, ((A₁ \ G.neighborFinset v).powersetCard 3).card < (Δ - 5) * (A₁.powersetCard 3).card := by
            rw [card_powersetCard]
            have hR_le : ∑ v ∈ R, ((A₁ \ G.neighborFinset v).powersetCard 3).card ≤
                (Δ - 4 + I2.card) * Nat.choose (maxp + 2) 3 := by
              calc ∑ v ∈ R, ((A₁ \ G.neighborFinset v).powersetCard 3).card
                  = ∑ v ∈ R, Nat.choose (A₁ \ G.neighborFinset v).card 3 := sum_congr rfl fun v _ => card_powersetCard 3 _
                _ ≤ ∑ _v ∈ R, Nat.choose (maxp + 2) 3 := sum_le_sum fun v hv => by
                    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
                    have hsub : A₁ \ G.neighborFinset v ⊆ S \ G.neighborFinset v := sdiff_subset_sdiff inter_subset_right (Subset.refl _)
                    have hm := (card_le_card hsub).trans (hR_miss_fib i hi v hvi)
                    exact Nat.choose_le_choose 3 (by have := hp_max i hi; omega)
                _ = R.card * Nat.choose (maxp + 2) 3 := by simp
                _ = (Δ - 4 + I2.card) * Nat.choose (maxp + 2) 3 := by rw [hR_eq_len]
            have hch : (Δ - 5) * Nat.choose (s - 1) 3 ≤ (Δ - 5) * Nat.choose A₁.card 3 :=
              Nat.mul_le_mul_left _ (Nat.choose_le_choose 3 hA₁_ge)
            omega
          obtain ⟨U, hUmem, hUR⟩ := exists_lt_miss_powersetCard_ld G A₁ R 3 (Δ - 5) hsum_lt
          obtain ⟨hUA, hU3⟩ := mem_powersetCard.mp hUmem
          let D : Finset V := insert w₁ U
          have hD_card : D.card ≤ 4 := (card_insert_le w₁ U).trans (by omega)
          have hD_conn : (G.induce (D : Set V)).Connected :=
            connected_insert_star G w₁ U fun u hu => (G.mem_neighborFinset w₁ u).mp (mem_inter.mp (hUA hu)).1
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_sub : Uncov ⊆ (S \ A₁) ∪ R.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v) := fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            rcases hpart v with rfl | hvS | hvW1 | hvR
            · exact absurd (hnonadj2 w₁ hw₁W1).symm (hvno w₁ (mem_insert_self _ _))
            · exact mem_union_left _ (mem_sdiff.mpr ⟨hvS, fun h => hvno w₁ (mem_insert_self _ _) ((G.mem_neighborFinset w₁ v).mp (mem_inter.mp h).1)⟩)
            · have hvne : v ≠ w₁ := fun h => hvnotD (h ▸ mem_insert_self _ _)
              obtain ⟨w, hwU, hwv⟩ := hW1_dom_auto U hUmem v (mem_erase.mpr ⟨hvne, hvW1⟩)
              exact absurd hwv (hvno w (mem_insert_of_mem hwU))
            · exact mem_union_right _ (mem_filter.mpr ⟨hvR, fun w hw => hvno w (mem_insert_of_mem hw)⟩)
          have hS_A₁ : (S \ A₁).card ≤ 2 := by
            dsimp only [A₁] at hA₁_ge ⊢
            rw [Finset.card_sdiff_of_subset inter_subset_right]; omega
          have hUncov_le : Uncov.card ≤ Δ - 4 := by
            have h1 := (card_le_card hUncov_sub).trans (card_union_le _ _); omega
          have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
          have h2s : 2 * s ≤ Fintype.card V - D.card - Uncov.card := by omega
          have h2sR : ((2 * s : ℕ) : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h2s
          push_cast at h2sR; linarith
      · have ha1_eq : a = 1 := by omega
        subst ha1_eq
        have hS_s : S.card = s := by omega
        by_cases hnonadj : ∃ x₀ ∈ W1, ¬ G.Adj z x₀
        · obtain ⟨x₀, hx₀W1, hx₀z⟩ := hnonadj
          have hNx₀_eq : G.neighborFinset x₀ = S := by
            refine eq_of_subset_of_card_le (fun u hu => ?_) ?_
            · have huz : u ≠ z := fun h => hx₀z (h ▸ (G.mem_neighborFinset x₀ u).mp hu).symm
              exact hW1_N x₀ hx₀W1 (mem_erase.mpr ⟨huz, hu⟩)
            · rw [G.card_neighborFinset_eq_degree, hS_s]; exact hrest x₀ (fun h => hzW1 (h ▸ hx₀W1))
          have hA_eq : G.neighborFinset x₀ ∩ S = S := inter_eq_right.mpr (hNx₀_eq ▸ Subset.refl _)
          have hW1_dom_auto : ∀ U ∈ (G.neighborFinset x₀ ∩ S).powersetCard 2, ∀ v ∈ W1.erase x₀, ∃ w ∈ U, G.Adj w v := by
            intro U hU v hv
            obtain ⟨hUA, hU2⟩ := mem_powersetCard.mp hU
            have hvW1 := (mem_erase.mp hv).2; have hvz : v ≠ z := fun h => hzW1 (h ▸ hvW1)
            have hNwS : s - 1 ≤ (G.neighborFinset v ∩ S).card := by
              have h1 : (G.neighborFinset v).erase z ⊆ G.neighborFinset v ∩ S := fun u hu =>
                mem_inter.mpr ⟨(mem_erase.mp hu).2, hW1_N v hvW1 hu⟩
              have h2 := card_le_card h1; have h3 := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at h3
              have h4 : (G.neighborFinset v).card - 1 ≤ ((G.neighborFinset v).erase z).card := by
                by_cases hm : z ∈ G.neighborFinset v; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
              omega
            have hSmiss : (S \ G.neighborFinset v).card ≤ 1 := by
              rw [card_sdiff]; have hle := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S); omega
            by_contra hnoU; push Not at hnoU
            have hsub : U ⊆ S \ G.neighborFinset v := fun w hw =>
              mem_sdiff.mpr ⟨inter_subset_right (hUA hw), fun h => hnoU w hw ((G.mem_neighborFinset v w).mp h).symm⟩
            have hle := card_le_card hsub; omega
          have hI2_ne : I2.Nonempty := by
            by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
            rw [hemp, sum_empty] at hI2_sum; omega
          by_cases hI2_ge2 : 2 ≤ I2.card
          · let slope : ℕ := if Δ = 7 then 16 else if Δ = 8 then 22 else 29
            have hconv : ∀ p, 1 ≤ p → p ≤ Δ - 3 → (p + 1) * Nat.choose (p + 1) 2 ≤ slope * (p - 1) + 2 := by
              intro p hp1 hp2; dsimp only [slope]
              rcases hpair with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> interval_cases p <;> decide
            have hstrict : slope * (Δ - 4) + 4 < (Δ - 3) * Nat.choose s 2 := by
              dsimp only [slope]
              rcases hpair with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide
            have hsum_lt : ∑ v ∈ R, (((G.neighborFinset x₀ ∩ S) \ G.neighborFinset v).powersetCard 2).card <
                (Δ - 3) * ((G.neighborFinset x₀ ∩ S).powersetCard 2).card := by
              rw [hA_eq, card_powersetCard, hS_s]
              have hR_eq : ∑ v ∈ R, ((S \ G.neighborFinset v).powersetCard 2).card =
                  ∑ i ∈ I2, ∑ v ∈ fib i, Nat.choose (S \ G.neighborFinset v).card 2 := by
                rw [sum_biUnion (fun i _ j _ hij => hfib_disj (mem_univ i) (mem_univ j) hij)]
                exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => card_powersetCard 2 _
              rw [hR_eq]
              have h1 : ∑ i ∈ I2, ∑ v ∈ fib i, Nat.choose (S \ G.neighborFinset v).card 2 ≤
                  ∑ i ∈ I2, (slope * ((fib i).card - 2) + 2) := by
                refine sum_le_sum fun i hi => ?_
                have hfi2 : 2 ≤ (fib i).card := (mem_filter.mp hi).2
                have hpi_le : (fib i).card - 1 ≤ Δ - 3 := by
                  have hsplit := add_sum_erase I2 (fun j => (fib j).card - 1) hi
                  have hrest_ge : 1 ≤ ∑ j ∈ I2.erase i, ((fib j).card - 1) := by
                    have hne : (I2.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem hi]; omega)
                    obtain ⟨j, hj⟩ := hne
                    have hj1 : 0 ≤ (fib j).card - 1 := Nat.zero_le _
                    exact le_trans (by have := (mem_filter.mp (mem_of_mem_erase hj)).2; omega)
                      (single_le_sum (fun _ _ => Nat.zero_le _) hj)
                  omega
                calc ∑ v ∈ fib i, Nat.choose (S \ G.neighborFinset v).card 2
                    ≤ ∑ _v ∈ fib i, Nat.choose (((fib i).card - 1) + 1) 2 := sum_le_sum fun v hv => by
                      have := hR_miss_fib i hi v hv; exact Nat.choose_le_choose 2 (by omega)
                  _ = (fib i).card * Nat.choose (((fib i).card - 1) + 1) 2 := by simp
                  _ = (((fib i).card - 1) + 1) * Nat.choose (((fib i).card - 1) + 1) 2 := by rw [Nat.sub_add_cancel (by omega)]
                  _ ≤ slope * (((fib i).card - 1) - 1) + 2 := hconv ((fib i).card - 1) (by omega) hpi_le
                  _ = slope * ((fib i).card - 2) + 2 := by rw [show ((fib i).card - 1) - 1 = (fib i).card - 2 by omega]
              have hsum_m2 : ∑ i ∈ I2, ((fib i).card - 2) + I2.card = Δ - 2 := by
                have hadd : ∑ i ∈ I2, ((fib i).card - 2 + 1) = ∑ i ∈ I2, ((fib i).card - 1) :=
                  sum_congr rfl fun i hi => by have := (mem_filter.mp hi).2; omega
                rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hadd; omega
              have h2 : ∑ i ∈ I2, (slope * ((fib i).card - 2) + 2) = slope * (Δ - 2 - I2.card) + 2 * I2.card := by
                rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_comm I2.card 2]
                have hsm : ∑ i ∈ I2, ((fib i).card - 2) = Δ - 2 - I2.card := by omega
                rw [hsm]
              have h3 : slope * (Δ - 2 - I2.card) + 2 * I2.card ≤ slope * (Δ - 4) + 4 := by
                have hslope_ge2 : 2 ≤ slope := by dsimp only [slope]; split_ifs <;> omega
                zify [show 2 ≤ Δ by omega, show I2.card ≤ Δ - 2 by omega, show 4 ≤ Δ by omega]
                nlinarith only [hI2_ge2, hslope_ge2]
              omega
            obtain ⟨U, hUmem, hUR⟩ := exists_lt_miss_powersetCard_ld G (G.neighborFinset x₀ ∩ S) R 2 (Δ - 3) hsum_lt
            have hls := delZ_star_cds_of_lt_ld G hConn z (u := 2) (m := Δ - 4) (by omega) (by omega) hn hrest (by omega)
              S W1 R hzW1 hpart hScard hW1_N x₀ hx₀W1 hx₀z U hUmem (hW1_dom_auto U hUmem) (by omega)
            linarith
          · have hI2_1 : I2.card = 1 := by have := hI2_ne.card_pos; omega
            obtain ⟨j₀, hj₀⟩ := card_eq_one.mp hI2_1
            have hR_eq_fib : R = fib j₀ := by dsimp only [R]; rw [hj₀, singleton_biUnion]
            have hR_card : R.card = Δ - 1 := by rw [hR_eq_fib]; have := hI2_sum; rw [hj₀, sum_singleton] at this; omega
            by_cases hlow : ∀ r ∈ R, (S \ G.neighborFinset r).card ≤ s - 2
            · have hineq : (Δ - 1) * Nat.choose (s - 2) 2 < (Δ - 3) * Nat.choose s 2 := by
                rcases hpair with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide
              have hsum_lt : ∑ v ∈ R, (((G.neighborFinset x₀ ∩ S) \ G.neighborFinset v).powersetCard 2).card <
                  (Δ - 3) * ((G.neighborFinset x₀ ∩ S).powersetCard 2).card := by
                rw [hA_eq, card_powersetCard, hS_s]
                calc ∑ v ∈ R, ((S \ G.neighborFinset v).powersetCard 2).card
                    = ∑ v ∈ R, Nat.choose (S \ G.neighborFinset v).card 2 := sum_congr rfl fun v _ => card_powersetCard 2 _
                  _ ≤ ∑ _v ∈ R, Nat.choose (s - 2) 2 := sum_le_sum fun v hv => Nat.choose_le_choose 2 (hlow v hv)
                  _ = (Δ - 1) * Nat.choose (s - 2) 2 := by simp [hR_card]
                  _ < (Δ - 3) * Nat.choose s 2 := hineq
              obtain ⟨U, hUmem, hUR⟩ := exists_lt_miss_powersetCard_ld G (G.neighborFinset x₀ ∩ S) R 2 (Δ - 3) hsum_lt
              have hls := delZ_star_cds_of_lt_ld G hConn z (u := 2) (m := Δ - 4) (by omega) (by omega) hn hrest (by omega)
                S W1 R hzW1 hpart hScard hW1_N x₀ hx₀W1 hx₀z U hUmem (hW1_dom_auto U hUmem) (by omega)
              linarith
            · push Not at hlow
              obtain ⟨r₀, hr₀R, hr₀_miss⟩ := hlow
              have hr₀j : r₀ ∈ fib j₀ := hR_eq_fib ▸ hr₀R
              obtain ⟨⟨hr₀z, hr₀S⟩, hfr₀⟩ := (mem_filter.mp hr₀j).2
              have hr₀_sub : G.neighborFinset r₀ ⊆ (R.erase r₀) ∪ insert z (G.neighborFinset r₀ ∩ S) := fun u hu => by
                have hru := (G.mem_neighborFinset r₀ u).mp hu
                by_cases huz : u = z; exact mem_union_right _ (huz.symm ▸ mem_insert_self z _)
                by_cases huS : u ∈ S; exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hu, huS⟩))
                refine mem_union_left _ (mem_erase.mpr ⟨hru.ne.symm, ?_⟩)
                rw [hR_eq_fib]; exact mem_filter.mpr ⟨mem_univ u, ⟨huz, huS⟩, (hno ⟨r₀, hr₀z, hr₀S⟩ ⟨u, huz, huS⟩ hru).symm.trans hfr₀⟩
              have hr₀_degS : (G.neighborFinset r₀ ∩ S).card ≤ 1 := by
                have h1 : (S \ G.neighborFinset r₀).card = S.card - (G.neighborFinset r₀ ∩ S).card := card_sdiff
                have h2 : (G.neighborFinset r₀ ∩ S).card ≤ S.card := card_le_card inter_subset_right
                omega
              have hr₀_deg := hrest r₀ hr₀z; rw [← G.card_neighborFinset_eq_degree] at hr₀_deg
              by_cases hr₀S_ne : (G.neighborFinset r₀ ∩ S).Nonempty
              · obtain ⟨u₁, hu₁⟩ := hr₀S_ne
                have hu₁S : u₁ ∈ S := (mem_inter.mp hu₁).2
                have hr₀u₁ : G.Adj r₀ u₁ := (G.mem_neighborFinset r₀ u₁).mp (mem_inter.mp hu₁).1
                obtain ⟨u₂, hu₂⟩ := card_pos.mp (by rw [card_erase_of_mem hu₁S]; omega : 0 < (S.erase u₁).card)
                have hu₂S : u₂ ∈ S := (mem_erase.mp hu₂).2
                have hx₀u₁ : G.Adj x₀ u₁ := (G.mem_neighborFinset x₀ u₁).mp (hNx₀_eq.symm ▸ hu₁S)
                have hx₀u₂ : G.Adj x₀ u₂ := (G.mem_neighborFinset x₀ u₂).mp (hNx₀_eq.symm ▸ hu₂S)
                let D : Finset V := {r₀, x₀, u₁, u₂}
                have hD_card : D.card ≤ 4 := by
                  dsimp only [D]
                  have c1 := card_insert_le r₀ ({x₀, u₁, u₂} : Finset V)
                  have c2 := card_insert_le x₀ ({u₁, u₂} : Finset V)
                  have c3 := card_insert_le u₁ ({u₂} : Finset V); simp at c3; omega
                have hD_conn : (G.induce (D : Set V)).Connected :=
                  connected_insert_of_adj G {x₀, u₁, u₂}
                    (connected_insert_star G x₀ {u₁, u₂} fun u hu => by
                      rcases mem_insert.mp hu with hu1 | hu'; exact hu1 ▸ hx₀u₁; rw [mem_singleton.mp hu']; exact hx₀u₂)
                    r₀ u₁ (mem_insert_of_mem (mem_insert_self _ _)) hr₀u₁.symm
                let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                have hUncov_sub : Uncov ⊆ insert z (R.erase r₀) \ G.neighborFinset r₀ := fun v hv => by
                  have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                  rcases hpart v with rfl | hvS | hvW1 | hvR
                  · exact mem_sdiff.mpr ⟨mem_insert_self _ _, fun h => hvno r₀ (mem_insert_self _ _)
                      ((G.mem_neighborFinset r₀ v).mp h)⟩
                  · exact absurd ((G.mem_neighborFinset x₀ v).mp (hNx₀_eq.symm ▸ hvS))
                      (hvno x₀ (mem_insert_of_mem (mem_insert_self _ _)))
                  · exfalso
                    have hvw : v ∈ W1.erase x₀ := mem_erase.mpr ⟨fun h => hvnotD (mem_insert_of_mem (h ▸ mem_insert_self _ _)), hvW1⟩
                    obtain ⟨w, hw, hwv⟩ := hW1_dom_auto {u₁, u₂} (mem_powersetCard.mpr
                      ⟨insert_subset (hA_eq.symm ▸ hu₁S) (singleton_subset_iff.mpr (hA_eq.symm ▸ hu₂S)), card_pair (mem_erase.mp hu₂).1.symm⟩) v hvw
                    rcases mem_insert.mp hw with hwu₁ | hw'
                    · exact hvno u₁ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) (hwu₁ ▸ hwv)
                    · rw [mem_singleton.mp hw'] at hwv
                      exact hvno u₂ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))) hwv
                  · exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨fun h => hvnotD (h ▸ mem_insert_self _ _), hvR⟩),
                      fun h => hvno r₀ (mem_insert_self _ _) ((G.mem_neighborFinset r₀ v).mp h)⟩
                have hUncov_le : Uncov.card ≤ 1 := by
                  have hsub2 : G.neighborFinset r₀ ⊆ insert u₁ (G.neighborFinset r₀ ∩ insert z (R.erase r₀)) := fun y hy => by
                    rcases mem_union.mp (hr₀_sub hy) with hR' | hzs
                    · exact mem_insert_of_mem (mem_inter.mpr ⟨hy, mem_insert_of_mem hR'⟩)
                    · rcases mem_insert.mp hzs with rfl | hyS
                      · exact mem_insert_of_mem (mem_inter.mpr ⟨hy, mem_insert_self _ _⟩)
                      · have hyu1 : y = u₁ := by
                          by_contra hne
                          have h2 := card_le_card (insert_subset hyS (singleton_subset_iff.mpr hu₁))
                          rw [card_pair hne] at h2; omega
                        exact hyu1 ▸ mem_insert_self _ _
                  have hΔ_le : Δ ≤ s + 1 := by rcases hpair with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> omega
                  have h1 := (card_le_card hsub2).trans (card_insert_le _ _)
                  have h2 := card_le_card hUncov_sub
                  rw [card_sdiff] at h2
                  have h3 := card_insert_le z (R.erase r₀); rw [card_erase_of_mem hr₀R, hR_card] at h3
                  omega
                have habs := cds_absorption G hConn D ⟨r₀, mem_insert_self _ _⟩ hD_conn
                have h2s : 2 * s ≤ Fintype.card V - D.card - Uncov.card := by omega
                have h2sR : ((2 * s : ℕ) : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h2s
                push_cast at h2sR; linarith
              · rw [not_nonempty_iff_eq_empty] at hr₀S_ne
                have hr₀_sub' : G.neighborFinset r₀ ⊆ insert z (R.erase r₀) := fun y hy => by
                  rcases mem_union.mp (hr₀_sub hy) with hR' | hzs
                  · exact mem_insert_of_mem hR'
                  · rcases mem_insert.mp hzs with rfl | hyS
                    · exact mem_insert_self _ _
                    · have : y ∈ G.neighborFinset r₀ ∩ S := hyS
                      rw [hr₀S_ne] at this; exact absurd this (notMem_empty y)
                have hcr' : (insert z (R.erase r₀)).card ≤ Δ - 1 := by
                  have h1 := card_insert_le z (R.erase r₀); rw [card_erase_of_mem hr₀R, hR_card] at h1; omega
                have h1 := card_le_card hr₀_sub'
                have hΔ_s1 : Δ = s + 1 := by omega
                have hR_s : R.card = s := by omega
                have hzR : z ∉ R := fun h => by
                  rw [hR_eq_fib] at h; obtain ⟨⟨hz', _⟩, _⟩ := (mem_filter.mp h).2; exact hz' rfl
                have heq' : G.neighborFinset r₀ = insert z (R.erase r₀) := eq_of_subset_of_card_le hr₀_sub' (by
                  rw [card_insert_of_notMem (fun h => hzR (mem_of_mem_erase h)), card_erase_of_mem hr₀R, hR_s]; omega)
                have hr₀_all : ∀ y ∈ insert z R, y = r₀ ∨ G.Adj r₀ y := fun y hy => by
                  by_cases hyr : y = r₀; exact Or.inl hyr
                  rcases mem_insert.mp hy with hyz | hyR
                  · exact Or.inr (hyz ▸ (G.mem_neighborFinset r₀ z).mp (heq' ▸ mem_insert_self _ _))
                  · exact Or.inr ((G.mem_neighborFinset r₀ y).mp (heq' ▸ mem_insert_of_mem (mem_erase.mpr ⟨hyr, hyR⟩)))
                have hx₀_n : x₀ ∉ insert z R := fun h => by
                  rcases mem_insert.mp h with hxz | hxR
                  · exact hzW1 (hxz ▸ hx₀W1)
                  · exact (Finset.disjoint_left.mp hdisj_W1R) hx₀W1 hxR
                obtain ⟨a, haA, b, hbA, hab⟩ := exists_edge_leaving_k1 G hConn (insert z R) ⟨r₀, mem_insert_of_mem hr₀R⟩
                  ⟨x₀, mem_sdiff.mpr ⟨mem_univ x₀, hx₀_n⟩⟩
                have hbz : b ≠ z := fun h => hbA (h ▸ mem_insert_self _ _)
                have hbR : b ∉ R := fun h => hbA (mem_insert_of_mem h)
                rcases hpart b with hbz' | hbS | hbW1 | hbR'
                · exact absurd hbz' hbz
                · obtain ⟨u₂, hu₂⟩ := card_pos.mp (by rw [card_erase_of_mem hbS]; omega : 0 < (S.erase b).card)
                  have hu₂S : u₂ ∈ S := (mem_erase.mp hu₂).2
                  have hx₀b : G.Adj x₀ b := (G.mem_neighborFinset x₀ b).mp (hNx₀_eq.symm ▸ hbS)
                  have hx₀u₂ : G.Adj x₀ u₂ := (G.mem_neighborFinset x₀ u₂).mp (hNx₀_eq.symm ▸ hu₂S)
                  let D : Finset V := insert r₀ {a, b, x₀, u₂}
                  have hD_card : D.card ≤ 5 := by
                    dsimp only [D]
                    have c1 := card_insert_le r₀ ({a, b, x₀, u₂} : Finset V)
                    have c2 := card_insert_le a ({b, x₀, u₂} : Finset V)
                    have c3 := card_insert_le b ({x₀, u₂} : Finset V)
                    have c4 := card_insert_le x₀ ({u₂} : Finset V); simp at c4; omega
                  have hD_conn : (G.induce (D : Set V)).Connected := by
                    have hB : (G.induce (({a, b, x₀, u₂} : Finset V) : Set V)).Connected :=
                      connected_insert_of_adj G {b, x₀, u₂}
                        (connected_insert_of_adj G {x₀, u₂} (connected_insert_star G x₀ {u₂} fun x hx => by rw [mem_singleton.mp hx]; exact hx₀u₂)
                          b x₀ (mem_insert_self _ _) hx₀b)
                        a b (mem_insert_self _ _) hab.symm
                    rcases hr₀_all a haA with har₀ | hra
                    · dsimp only [D]; rw [har₀, insert_eq_of_mem (mem_insert_self _ _)]; exact har₀ ▸ hB
                    · exact connected_insert_of_adj G {a, b, x₀, u₂} hB r₀ a (mem_insert_self _ _) hra.symm
                  let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                  have hUncov_e : Uncov = ∅ := by
                    rw [eq_empty_iff_forall_notMem]; intro v hv
                    have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                    rcases hpart v with hvz | hvS | hvW1 | hvR
                    · exact hvno r₀ (mem_insert_self _ _) ((hr₀_all z (mem_insert_self _ _)).elim (fun h => absurd (hvz.trans h) (fun h' => hvnotD (h' ▸ mem_insert_self _ _))) (fun h => hvz ▸ h))
                    · exact hvno x₀ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
                        ((G.mem_neighborFinset x₀ v).mp (hNx₀_eq.symm ▸ hvS))
                    · have hvw : v ∈ W1.erase x₀ := mem_erase.mpr ⟨fun h => hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (h ▸ mem_insert_self _ _)))), hvW1⟩
                      obtain ⟨w, hw, hwv⟩ := hW1_dom_auto {b, u₂} (mem_powersetCard.mpr
                        ⟨insert_subset (hA_eq.symm ▸ hbS) (singleton_subset_iff.mpr (hA_eq.symm ▸ hu₂S)), card_pair (mem_erase.mp hu₂).1.symm⟩) v hvw
                      rcases mem_insert.mp hw with hwb | hw'
                      · exact hvno b (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) (hwb ▸ hwv)
                      · rw [mem_singleton.mp hw'] at hwv; exact hvno u₂ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))) hwv
                    · exact hvno r₀ (mem_insert_self _ _) ((hr₀_all v (mem_insert_of_mem hvR)).elim (fun h => absurd h (fun h' => hvnotD (h' ▸ mem_insert_self _ _))) id)
                  have habs := cds_absorption G hConn D ⟨r₀, mem_insert_self _ _⟩ hD_conn
                  have h2s : 2 * s ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_e, card_empty]; omega
                  have h2sR : ((2 * s : ℕ) : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h2s
                  push_cast at h2sR; linarith
                · have hbz' : b ≠ z := hbz
                  have hbS_ge : s - 1 ≤ (G.neighborFinset b ∩ S).card := by
                    have h1 : (G.neighborFinset b).erase z ⊆ G.neighborFinset b ∩ S := fun u hu =>
                      mem_inter.mpr ⟨(mem_erase.mp hu).2, hW1_N b hbW1 hu⟩
                    have h2 := card_le_card h1; have h3 := hrest b hbz'; rw [← G.card_neighborFinset_eq_degree] at h3
                    have h4 : (G.neighborFinset b).card - 1 ≤ ((G.neighborFinset b).erase z).card := by
                      by_cases hm : z ∈ G.neighborFinset b; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
                    omega
                  obtain ⟨U, hUsub, hU2⟩ := exists_subset_card_eq (by omega : 2 ≤ (G.neighborFinset b ∩ S).card)
                  obtain ⟨u₁, u₂, hu12, hUeq⟩ := card_eq_two.mp hU2
                  have hu₁b : G.Adj b u₁ := (G.mem_neighborFinset b u₁).mp (mem_inter.mp (hUsub (hUeq.symm ▸ mem_insert_self _ _))).1
                  have hu₂b : G.Adj b u₂ := (G.mem_neighborFinset b u₂).mp (mem_inter.mp (hUsub (hUeq.symm ▸ mem_insert_of_mem (mem_singleton_self _)))).1
                  have hu₁S : u₁ ∈ S := (mem_inter.mp (hUsub (hUeq.symm ▸ mem_insert_self _ _))).2
                  have hu₂S : u₂ ∈ S := (mem_inter.mp (hUsub (hUeq.symm ▸ mem_insert_of_mem (mem_singleton_self _)))).2
                  let D : Finset V := insert r₀ {a, b, u₁, u₂}
                  have hD_card : D.card ≤ 5 := by
                    dsimp only [D]
                    have c1 := card_insert_le r₀ ({a, b, u₁, u₂} : Finset V)
                    have c2 := card_insert_le a ({b, u₁, u₂} : Finset V)
                    have c3 := card_insert_le b ({u₁, u₂} : Finset V)
                    have c4 := card_insert_le u₁ ({u₂} : Finset V); simp at c4; omega
                  have hD_conn : (G.induce (D : Set V)).Connected := by
                    have hB : (G.induce (({a, b, u₁, u₂} : Finset V) : Set V)).Connected :=
                      connected_insert_of_adj G {b, u₁, u₂}
                        (connected_insert_star G b {u₁, u₂} fun x hx => by
                          rcases mem_insert.mp hx with hxu1 | hx'; exact hxu1 ▸ hu₁b; rw [mem_singleton.mp hx']; exact hu₂b)
                        a b (mem_insert_self _ _) hab.symm
                    rcases hr₀_all a haA with har₀ | hra
                    · dsimp only [D]; rw [har₀, insert_eq_of_mem (mem_insert_self _ _)]; exact har₀ ▸ hB
                    · exact connected_insert_of_adj G {a, b, u₁, u₂} hB r₀ a (mem_insert_self _ _) hra.symm
                  let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                  have hUncov_sub : Uncov ⊆ S \ G.neighborFinset b := fun v hv => by
                    have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                    rcases hpart v with hvz | hvS | hvW1 | hvR
                    · exact absurd ((hr₀_all z (mem_insert_self _ _)).elim (fun h => absurd (hvz.trans h) (fun h' => hvnotD (h' ▸ mem_insert_self _ _))) (fun h => hvz ▸ h))
                        (hvno r₀ (mem_insert_self _ _))
                    · exact mem_sdiff.mpr ⟨hvS, fun h => hvno b (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) ((G.mem_neighborFinset b v).mp h)⟩
                    · exfalso
                      have hSmiss : (S \ G.neighborFinset v).card ≤ 1 := by
                        have h1 : (G.neighborFinset v).erase z ⊆ G.neighborFinset v ∩ S := fun u hu =>
                          mem_inter.mpr ⟨(mem_erase.mp hu).2, hW1_N v hvW1 hu⟩
                        have h2 := card_le_card h1; have h3 := hrest v (fun h => hzW1 (h ▸ hvW1)); rw [← G.card_neighborFinset_eq_degree] at h3
                        have h4 : (G.neighborFinset v).card - 1 ≤ ((G.neighborFinset v).erase z).card := by
                          by_cases hm : z ∈ G.neighborFinset v; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
                        have h5 : (S \ G.neighborFinset v).card = S.card - (G.neighborFinset v ∩ S).card := card_sdiff
                        have h6 := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S); omega
                      have hU_in : {u₁, u₂} ⊆ S \ G.neighborFinset v := fun u hu => by
                        rcases mem_insert.mp hu with huu1 | hu'
                        · exact mem_sdiff.mpr ⟨huu1 ▸ hu₁S, fun h => hvno u₁ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) ((G.mem_neighborFinset v u₁).mp (huu1 ▸ h)).symm⟩
                        · rw [mem_singleton.mp hu']
                          exact mem_sdiff.mpr ⟨hu₂S, fun h => hvno u₂ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))) ((G.mem_neighborFinset v u₂).mp h).symm⟩
                      have hle := card_le_card hU_in; rw [card_pair hu12] at hle; omega
                    · exact absurd ((hr₀_all v (mem_insert_of_mem hvR)).elim (fun h => absurd h (fun h' => hvnotD (h' ▸ mem_insert_self _ _))) id)
                        (hvno r₀ (mem_insert_self _ _))
                  have hUncov_le : Uncov.card ≤ 1 := by
                    have h1 := card_le_card hUncov_sub; rw [card_sdiff, hS_s] at h1
                    have h2 := card_le_card (inter_subset_right : G.neighborFinset b ∩ S ⊆ S); omega
                  have habs := cds_absorption G hConn D ⟨r₀, mem_insert_self _ _⟩ hD_conn
                  have h2s : 2 * s ≤ Fintype.card V - D.card - Uncov.card := by omega
                  have h2sR : ((2 * s : ℕ) : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h2s
                  push_cast at h2sR; linarith
                · exact absurd hbR' hbR
        · push Not at hnonadj
          exact delZ_largeD_k_ge_s_a1_allz G hConn z hpair hn hrest hdz hLs S hzS hS_s f hno fib hfib_disj
            (fun i => rfl) I2 rfl W1 R hzW1 hdisj_W1R hpart hW1_N rfl hI2_sum hR_miss_fib
            (fun i hi r hr hnz => by have := hR_miss_fib_nz i hi r hr hnz; omega)
            (by omega) hnonadj

/-! ### Section 5: Top-Level `delZ_nonOneTough_largeD_s7to9` Theorem -/

theorem delZ_nonOneTough_largeD_s7to9 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ : ℕ}
    (hpair : (s = 7 ∧ (Δ = 7 ∨ Δ = 8)) ∨ (s = 8 ∧ (Δ = 8 ∨ Δ = 9)) ∨ (s = 9 ∧ Δ = 9))
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (hLs : Ls G < 2 * (s : ℝ))
    (hnotTough : ¬ IsOneTough (G.induce {v : V | v ≠ z})) :
    IsTraceable G := by
  classical
  unfold IsOneTough at hnotTough; push Not at hnotTough
  obtain ⟨S', hS'_ne, f', hf', hno'⟩ := hnotTough
  let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hScard_eq : S.card = S'.card := card_map _
  have hzS : z ∉ S := fun h => by obtain ⟨x, _, hx⟩ := mem_map.mp h; exact x.2 hx
  have hS_ne : S.Nonempty := ⟨Subtype.val hS'_ne.choose, mem_map.mpr ⟨hS'_ne.choose, hS'_ne.choose_spec, rfl⟩⟩
  let f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1) := fun w =>
    Fin.cast (by omega) (f' ⟨⟨w.1, w.2.1⟩, fun hm => w.2.2 (mem_map.mpr ⟨⟨w.1, w.2.1⟩, hm, rfl⟩)⟩)
  have hf : Function.Surjective f := fun i => by
    obtain ⟨⟨⟨w, hwz⟩, hwS'⟩, hfw⟩ := hf' (Fin.cast (by omega) i)
    have hwS : w ∉ S := fun hm => by
      obtain ⟨x, hx, hxw⟩ := mem_map.mp hm
      have hxw' : x = ⟨w, hwz⟩ := Subtype.ext hxw; rw [hxw'] at hx; exact hwS' hx
    refine ⟨⟨w, hwz, hwS⟩, ?_⟩
    dsimp only [f]
    have : f' ⟨⟨w, hwz⟩, fun hm => hwS (mem_map.mpr ⟨⟨w, hwz⟩, hm, rfl⟩)⟩ = Fin.cast (by omega) i := hfw
    rw [this]; exact Fin.ext (by simp)
  have hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v := fun u v huv => by
    dsimp only [f]; congr 1
    exact hno' ⟨⟨u.1, u.2.1⟩, fun hm => u.2.2 (mem_map.mpr ⟨⟨u.1, u.2.1⟩, hm, rfl⟩)⟩
      ⟨⟨v.1, v.2.1⟩, fun hm => v.2.2 (mem_map.mpr ⟨⟨v.1, v.2.1⟩, hm, rfl⟩)⟩ huv
  by_cases hk1 : S.card = 1
  · let f2 : {w : V // w ≠ z ∧ w ∉ S} → Fin 2 := fun w => Fin.cast (by omega : S.card + 1 = 2) (f w)
    have hf2 : Function.Surjective f2 := fun i => by
      obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : 2 = S.card + 1) i)
      exact ⟨w, by dsimp only [f2]; rw [hw]; exact Fin.ext (by simp)⟩
    have hno2 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f2 u = f2 v := fun u v huv => by
      dsimp only [f2]; rw [hno u v huv]
    exact delZ_largeD_k1 G hConn z hpair hn hrest hdz hLs S hzS hk1 f2 hf2 hno2
  · by_cases hk_mid : S.card ≤ s - 2
    · exfalso
      exact delZ_largeD_k_mid G hConn z hpair hn hrest hLs S hzS (by have := hS_ne.card_pos; omega) hk_mid f hf hno
    · by_cases hk_a0 : S.card = s - 1
      · exfalso
        let f0 : {w : V // w ≠ z ∧ w ∉ S} → Fin s := fun w => Fin.cast (by omega : S.card + 1 = s) (f w)
        have hf0 : Function.Surjective f0 := fun i => by
          obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : s = S.card + 1) i)
          exact ⟨w, by dsimp only [f0]; rw [hw]; exact Fin.ext (by simp)⟩
        have hno0 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f0 u = f0 v := fun u v huv => by
          dsimp only [f0]; rw [hno u v huv]
        exact delZ_largeD_a0 G hConn z hpair hn hrest hLs S hzS hk_a0 f0 hf0 hno0
      · exfalso
        have ha1 : 1 ≤ S.card - (s - 1) := by omega
        have hSc : S.card = s - 1 + (S.card - (s - 1)) := by omega
        exact delZ_largeD_k_ge_s G hConn z hpair ha1 hn hrest hdz hLs S hzS hSc f hf hno

end WOWII190

