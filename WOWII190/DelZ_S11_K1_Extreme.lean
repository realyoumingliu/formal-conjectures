import WOWII190.DelZ_S12_K1_D9_Extreme
import WOWII190.AlonAndDM

/-!
# `DelZ_S11_K1_Extreme.lean` — Extreme `k = 1, Δ ∈ {8, 9}, s = 11` (`|C1| ≤ 12`) CDS closure (0 sorry)
Closes `(s = 11, Δ ∈ {8, 9}, n = 22 + Δ, |S| = 1)` whenever `C1.card ≤ 12` (`|C1| ∈ {10, 11, 12}`):
- `conn_dom_of_deg9`: any `C` with `∀ v ∈ C, 9 ≤ |N(v) ∩ C|` and root `w ∈ C` has a connected
  dominating subset `D ⊆ C` containing `w` with:
  * `|C| ≤ 12 ⇒ |D| ≤ 2`
  * `|C| ≤ 17 ⇒ |D| ≤ 4`
  * `|C| ≤ 18 ⇒ |D| ≤ 5`
  * `|C| ≤ 19 ⇒ |D| ≤ 6`
- Combining `D0 ⊆ C0`, `D1 ⊆ C1` (or single vertex `{w1}` when `|C1| = 10`), and bridge `⊆ {u, z}`
  gives a connected dominating set `D` of size `≤ Δ`, hence `22 ≤ Ls G`!
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Universal connected dominating set of `C` rooted at `w0 ∈ C` when every `v ∈ C` has
    `9 ≤ (G.neighborFinset v ∩ C).card` (uses the `∃ x ∈ M0` high-internal-degree dichotomy!). -/
lemma conn_dom_of_deg9 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (w0 : V) (hw0 : w0 ∈ C)
    (hdegC : ∀ v ∈ C, 9 ≤ (G.neighborFinset v ∩ C).card) :
    (C.card ≤ 12 → ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 2 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) ∧
    (C.card ≤ 17 → ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 4 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) ∧
    (C.card ≤ 18 → ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 5 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) ∧
    (C.card ≤ 19 → ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 6 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) := by
  let N0 := G.neighborFinset w0 ∩ C
  let M0 := (C.erase w0) \ N0
  have hN0_sub : N0 ⊆ C.erase w0 := fun x hx =>
    mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w0 x).mp (mem_inter.mp hx).1)).symm, (mem_inter.mp hx).2⟩
  have hN0_ge9 : 9 ≤ N0.card := hdegC w0 hw0
  have hM0_card : M0.card + N0.card = C.card - 1 := by
    have h1 : M0.card = (C.erase w0).card - N0.card := by dsimp only [M0]; rw [card_sdiff, inter_eq_left.mpr hN0_sub]
    have h2 : (C.erase w0).card = C.card - 1 := card_erase_of_mem hw0
    have h3 : N0.card ≤ (C.erase w0).card := card_le_card hN0_sub
    omega
  have hM0_split : ∀ b ∈ M0, 9 ≤ (G.neighborFinset b ∩ N0).card + (G.neighborFinset b ∩ M0).card := fun b hb => by
    have hbC : b ∈ C := mem_of_mem_erase (mem_sdiff.mp hb).1
    have hbw0 : ¬ G.Adj b w0 := fun h => (mem_sdiff.mp hb).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 b).mpr h.symm, hbC⟩)
    have hsub : G.neighborFinset b ∩ C ⊆ (G.neighborFinset b ∩ N0) ∪ (G.neighborFinset b ∩ M0) := fun x hx => by
      have hxN := (mem_inter.mp hx).1; have hxC := (mem_inter.mp hx).2
      by_cases hxN0 : x ∈ N0
      · exact mem_union_left _ (mem_inter.mpr ⟨hxN, hxN0⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hxN, mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hbw0 (h ▸ (G.mem_neighborFinset b x).mp hxN), hxC⟩, hxN0⟩⟩)
    exact (hdegC b hbC).trans ((card_le_card hsub).trans (card_union_le _ _))
  have hM0_degN0 : ∀ b ∈ M0, 10 - M0.card ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by
    have hsub : G.neighborFinset b ∩ M0 ⊆ M0.erase b := fun x hx =>
      mem_erase.mpr ⟨((G.mem_neighborFinset b x).mp (mem_inter.mp hx).1).ne.symm, (mem_inter.mp hx).2⟩
    have h1 := card_le_card hsub; rw [card_erase_of_mem hb] at h1
    have hpos : 1 ≤ M0.card := card_pos.mpr ⟨b, hb⟩
    have h2 := hM0_split b hb; omega
  have hwrap_star : ∀ K : Finset V, K ⊆ N0 → (∀ b ∈ M0, ∃ a ∈ K, G.Adj a b) →
      insert w0 K ⊆ C ∧ w0 ∈ insert w0 K ∧ IsConnectedSet G (insert w0 K) ∧
      ∀ v ∈ C, v ∈ insert w0 K ∨ ∃ d ∈ insert w0 K, G.Adj d v := fun K hKN hKdom => by
    have hK_adj : ∀ a ∈ K, G.Adj w0 a := fun a ha => (G.mem_neighborFinset w0 a).mp (mem_inter.mp (hKN ha)).1
    refine ⟨insert_subset hw0 (hKN.trans (hN0_sub.trans (erase_subset _ _))), mem_insert_self _ _,
      connected_star_k1 G w0 K hK_adj, fun v hvC => ?_⟩
    by_cases hvw : v = w0
    · exact Or.inl (hvw ▸ mem_insert_self _ _)
    · by_cases hvn : v ∈ N0
      · exact Or.inr ⟨w0, mem_insert_self _ _, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hvn).1⟩
      · obtain ⟨a, haK, hav⟩ := hKdom v (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hvC⟩, hvn⟩)
        exact Or.inr ⟨a, mem_insert_of_mem haK, hav⟩
  have hwrap_x : ∀ (x v : V) (K : Finset V), x ∈ M0 → v ∈ N0 → G.Adj v x → K ⊆ N0 →
      (∀ b ∈ M0, b ≠ x → ¬ G.Adj x b → ∃ a ∈ K, G.Adj a b) →
      insert x (insert w0 (insert v K)) ⊆ C ∧ w0 ∈ insert x (insert w0 (insert v K)) ∧
      IsConnectedSet G (insert x (insert w0 (insert v K))) ∧
      ∀ y ∈ C, y ∈ insert x (insert w0 (insert v K)) ∨ ∃ d ∈ insert x (insert w0 (insert v K)), G.Adj d y := by
    intro x v K hxM hvN hvx hKN hKdom
    have hD1_sub : insert v K ⊆ N0 := insert_subset hvN hKN
    have hD1_adj : ∀ a ∈ insert v K, G.Adj w0 a := fun a ha => (G.mem_neighborFinset w0 a).mp (mem_inter.mp (hD1_sub ha)).1
    have hD1_conn : IsConnectedSet G (insert w0 (insert v K)) := connected_star_k1 G w0 (insert v K) hD1_adj
    refine ⟨insert_subset (mem_of_mem_erase (mem_sdiff.mp hxM).1) (insert_subset hw0 (hD1_sub.trans (hN0_sub.trans (erase_subset _ _)))),
      mem_insert_of_mem (mem_insert_self _ _),
      isConnectedSet_insert_of_adj G hD1_conn (mem_insert_of_mem (mem_insert_self _ _)) hvx.symm, fun y hyC => ?_⟩
    by_cases hyx : y = x
    · exact Or.inl (hyx ▸ mem_insert_self _ _)
    · by_cases hyw : y = w0
      · exact Or.inl (hyw ▸ mem_insert_of_mem (mem_insert_self _ _))
      · by_cases hyn : y ∈ N0
        · exact Or.inr ⟨w0, mem_insert_of_mem (mem_insert_self _ _), (G.mem_neighborFinset w0 y).mp (mem_inter.mp hyn).1⟩
        · by_cases hxy : G.Adj x y
          · exact Or.inr ⟨x, mem_insert_self _ _, hxy⟩
          · obtain ⟨a, haK, hay⟩ := hKdom y (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyw, hyC⟩, hyn⟩) hyx hxy
            exact Or.inr ⟨a, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem haK)), hay⟩
  have hDichot : ∀ (r : ℕ), 1 ≤ r → r ≤ 3 → C.card ≤ 16 + r →
      (∃ x ∈ M0, M0.card ≤ (G.neighborFinset x ∩ M0).card + (r + 1)) →
      ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ r + 3 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
    intro r hr1 hr3 hCcard ⟨x, hxM, hxdeg⟩
    have hxN0_pos : 0 < (G.neighborFinset x ∩ N0).card := by have := hM0_degN0 x hxM; omega
    obtain ⟨v, hv⟩ := card_pos.mp hxN0_pos
    have hvN : v ∈ N0 := (mem_inter.mp hv).2
    have hvx : G.Adj v x := ((G.mem_neighborFinset x v).mp (mem_inter.mp hv).1).symm
    let M1 := (M0.erase x) \ G.neighborFinset x
    have hM1_card : M1.card ≤ r := by
      have hsub : G.neighborFinset x ∩ M0 ⊆ M0.erase x := fun y hy =>
        mem_erase.mpr ⟨((G.mem_neighborFinset x y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
      have h1 : M1.card = (M0.erase x).card - (G.neighborFinset x ∩ M0.erase x).card := by dsimp only [M1]; rw [card_sdiff]
      have h2 : G.neighborFinset x ∩ M0 ⊆ G.neighborFinset x ∩ M0.erase x := fun y hy =>
        mem_inter.mpr ⟨(mem_inter.mp hy).1, hsub hy⟩
      have h3 := card_le_card h2
      rw [card_erase_of_mem hxM] at h1
      have hpos : 1 ≤ M0.card := card_pos.mpr ⟨x, hxM⟩
      omega
    obtain ⟨K, hKN, hKc, hKdom⟩ := exists_cover_le_card G N0 M1 (fun b hb => by
      have := hM0_degN0 b (mem_of_mem_erase (mem_sdiff.mp hb).1); omega)
    obtain ⟨hsub, hw0in, hconn, hdom⟩ := hwrap_x x v K hxM hvN hvx hKN (fun b hb hbx hnxb =>
      hKdom b (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hbx, hb⟩, fun h => hnxb ((G.mem_neighborFinset x b).mp h)⟩))
    refine ⟨insert x (insert w0 (insert v K)), hsub, hw0in, ?_, hconn, hdom⟩
    have h1 := card_insert_le x (insert w0 (insert v K))
    have h2 := card_insert_le w0 (insert v K); have h3 := card_insert_le v K; omega
  have h1step : ∀ (t : ℕ), (∀ b ∈ M0, 1 ≤ (G.neighborFinset b ∩ N0).card) →
      (∃ v1 ∈ N0, t ≤ (G.neighborFinset v1 ∩ M0).card) →
      ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 2 + (M0.card - t) ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
    intro t hdeg1 ⟨v1, hv1N, hhit⟩
    let M1 := M0 \ G.neighborFinset v1
    have hM1c : M1.card ≤ M0.card - t := by
      have h1 : M1.card = M0.card - (G.neighborFinset v1 ∩ M0).card := by dsimp only [M1]; rw [card_sdiff]
      omega
    obtain ⟨K1, hK1N, hK1c, hK1dom⟩ := exists_cover_le_card G N0 M1 (fun b hb => hdeg1 b (mem_sdiff.mp hb).1)
    have hKsub : insert v1 K1 ⊆ N0 := insert_subset hv1N hK1N
    obtain ⟨hsub, hw0in, hconn, hdom⟩ := hwrap_star (insert v1 K1) hKsub (fun b hb => by
      by_cases hvb : b ∈ G.neighborFinset v1
      · exact ⟨v1, mem_insert_self _ _, (G.mem_neighborFinset v1 b).mp hvb⟩
      · obtain ⟨a, ha, hab⟩ := hK1dom b (mem_sdiff.mpr ⟨hb, hvb⟩); exact ⟨a, mem_insert_of_mem ha, hab⟩)
    refine ⟨insert w0 (insert v1 K1), hsub, hw0in, ?_, hconn, hdom⟩
    have h1 := card_insert_le w0 (insert v1 K1); have h2 := card_insert_le v1 K1; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hC12
    by_cases hM0 : M0.card = 0
    · obtain ⟨hsub, hw0in, hconn, hdom⟩ := hwrap_star ∅ (empty_subset _) (fun b hb => absurd hb (card_eq_zero.mp hM0 ▸ notMem_empty b))
      exact ⟨insert w0 ∅, hsub, hw0in, by simp, hconn, hdom⟩
    · have hM2 : M0.card ≤ 2 := by omega
      have hd8 : ∀ b ∈ M0, 8 ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by have := hM0_degN0 b hb; omega
      obtain ⟨v1, hv1N, hhit⟩ := exists_hit_ge G N0 M0 (t := M0.card - 1) hd8 (by
        by_cases h1 : M0.card = 1
        · rw [h1]
          omega
        · have h2 : M0.card = 2 := by omega
          rw [h2] at hM0_card ⊢
          omega)
      obtain ⟨D, hsub, hw0in, hDc, hconn, hdom⟩ := h1step M0.card (fun b hb => by have := hd8 b hb; omega) ⟨v1, hv1N, by omega⟩
      exact ⟨D, hsub, hw0in, by omega, hconn, hdom⟩
  · intro hC17
    by_cases hM3 : M0.card ≤ 3
    · obtain ⟨K, hKN, hKc, hKdom⟩ := exists_cover_le_card G N0 M0 (fun b hb => by have := hM0_degN0 b hb; omega)
      obtain ⟨hsub, hw0in, hconn, hdom⟩ := hwrap_star K hKN hKdom
      exact ⟨insert w0 K, hsub, hw0in, (card_insert_le _ _).trans (by omega), hconn, hdom⟩
    · by_cases hx : ∃ x ∈ M0, M0.card ≤ (G.neighborFinset x ∩ M0).card + 2
      · exact hDichot 1 le_rfl (by omega) hC17 hx
      · push Not at hx
        have hd_hi : ∀ b ∈ M0, 12 - M0.card ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by
          have := hM0_split b hb; have := hx b hb; omega
        by_cases hM6 : M0.card ≤ 6
        · obtain ⟨v1, hv1N, hhit⟩ := exists_hit_ge G N0 M0 (t := M0.card - 3) hd_hi (by
            by_cases h4 : M0.card = 4
            · rw [h4] at hM0_card ⊢
              omega
            · by_cases h5 : M0.card = 5
              · rw [h5] at hM0_card ⊢
                omega
              · have h6 : M0.card = 6 := by omega
                rw [h6] at hM0_card ⊢
                omega)
          obtain ⟨D, hsub, hw0in, hDc, hconn, hdom⟩ := h1step (M0.card - 2) (fun b hb => by have := hd_hi b hb; omega) ⟨v1, hv1N, by omega⟩
          exact ⟨D, hsub, hw0in, by omega, hconn, hdom⟩
        · have hM7 : M0.card = 7 := by omega
          have hN9 : N0.card = 9 := by omega
          have hd5 : ∀ b ∈ M0, 5 ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by have := hd_hi b hb; omega
          obtain ⟨v1, hv1N, hhit1⟩ := exists_hit_ge G N0 M0 (t := 3) hd5 (by omega)
          let M1 := M0 \ G.neighborFinset v1
          have hM1_3 : M1.card ≤ 3 := by
            have h1 : M1.card = M0.card - (G.neighborFinset v1 ∩ M0).card := by dsimp only [M1]; rw [card_sdiff]
            omega
          by_cases hM1_2 : M1.card ≤ 2
          · obtain ⟨D, hsub, hw0in, hDc, hconn, hdom⟩ := h1step 5 (fun b hb => by have := hd5 b hb; omega) ⟨v1, hv1N, by
              have h1 : M1.card = M0.card - (G.neighborFinset v1 ∩ M0).card := by dsimp only [M1]; rw [card_sdiff]
              omega⟩
            exact ⟨D, hsub, hw0in, by omega, hconn, hdom⟩
          · have hM1_eq3 : M1.card = 3 := by omega
            have hdeg1 : ∀ b ∈ M1, 5 ≤ (G.neighborFinset b ∩ N0.erase v1).card := fun b hb => by
              have hsub : G.neighborFinset b ∩ N0 ⊆ G.neighborFinset b ∩ N0.erase v1 := fun y hy =>
                mem_inter.mpr ⟨(mem_inter.mp hy).1, mem_erase.mpr ⟨fun h => (mem_sdiff.mp hb).2
                  ((G.mem_neighborFinset v1 b).mpr (h ▸ (G.mem_neighborFinset b y).mp (mem_inter.mp hy).1).symm), (mem_inter.mp hy).2⟩⟩
              exact (hd5 b (mem_sdiff.mp hb).1).trans (card_le_card hsub)
            have hNer : (N0.erase v1).card = 8 := by rw [card_erase_of_mem hv1N]; omega
            obtain ⟨v2, hv2N, hhit2⟩ := exists_hit_ge G (N0.erase v1) M1 (t := 1) hdeg1 (by omega)
            obtain ⟨K2, hK2N, hK2c, hK2dom⟩ := exists_cover_le_card G N0 (M1 \ G.neighborFinset v2)
              (fun b hb => by have := hd5 b (mem_sdiff.mp (mem_sdiff.mp hb).1).1; omega)
            have hrem2 : (M1 \ G.neighborFinset v2).card ≤ 1 := by
              have h1 : (M1 \ G.neighborFinset v2).card = M1.card - (G.neighborFinset v2 ∩ M1).card := by rw [card_sdiff]
              omega
            obtain ⟨hsub, hw0in, hconn, hdom⟩ := hwrap_star (insert v1 (insert v2 K2))
              (insert_subset hv1N (insert_subset (mem_of_mem_erase hv2N) hK2N)) (fun b hb => by
                by_cases h1 : b ∈ G.neighborFinset v1
                · exact ⟨v1, mem_insert_self _ _, (G.mem_neighborFinset v1 b).mp h1⟩
                · by_cases h2 : b ∈ G.neighborFinset v2
                  · exact ⟨v2, mem_insert_of_mem (mem_insert_self _ _), (G.mem_neighborFinset v2 b).mp h2⟩
                  · obtain ⟨a, ha, hab⟩ := hK2dom b (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hb, h1⟩, h2⟩)
                    exact ⟨a, mem_insert_of_mem (mem_insert_of_mem ha), hab⟩)
            refine ⟨insert w0 (insert v1 (insert v2 K2)), hsub, hw0in, ?_, hconn, hdom⟩
            have h1 := card_insert_le w0 (insert v1 (insert v2 K2))
            have h2 := card_insert_le v1 (insert v2 K2); have h3 := card_insert_le v2 K2; omega
  · intro hC18
    by_cases hM4 : M0.card ≤ 4
    · obtain ⟨K, hKN, hKc, hKdom⟩ := exists_cover_le_card G N0 M0 (fun b hb => by have := hM0_degN0 b hb; omega)
      obtain ⟨hsub, hw0in, hconn, hdom⟩ := hwrap_star K hKN hKdom
      exact ⟨insert w0 K, hsub, hw0in, (card_insert_le _ _).trans (by omega), hconn, hdom⟩
    · by_cases hx : ∃ x ∈ M0, M0.card ≤ (G.neighborFinset x ∩ M0).card + 3
      · exact hDichot 2 (by omega) (by omega) hC18 hx
      · push Not at hx
        have hd_hi : ∀ b ∈ M0, 13 - M0.card ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by
          have := hM0_split b hb; have := hx b hb; omega
        obtain ⟨v1, hv1N, hhit⟩ := exists_hit_ge G N0 M0 (t := M0.card - 4) hd_hi (by
          by_cases h5 : M0.card = 5
          · rw [h5] at hM0_card ⊢
            omega
          · by_cases h6 : M0.card = 6
            · rw [h6] at hM0_card ⊢
              omega
            · by_cases h7 : M0.card = 7
              · rw [h7] at hM0_card ⊢
                omega
              · have h8 : M0.card = 8 := by omega
                rw [h8] at hM0_card ⊢
                omega)
        obtain ⟨D, hsub, hw0in, hDc, hconn, hdom⟩ := h1step (M0.card - 3) (fun b hb => by have := hd_hi b hb; omega) ⟨v1, hv1N, by omega⟩
        exact ⟨D, hsub, hw0in, by omega, hconn, hdom⟩
  · intro hC19
    by_cases hM5 : M0.card ≤ 5
    · obtain ⟨K, hKN, hKc, hKdom⟩ := exists_cover_le_card G N0 M0 (fun b hb => by have := hM0_degN0 b hb; omega)
      obtain ⟨hsub, hw0in, hconn, hdom⟩ := hwrap_star K hKN hKdom
      exact ⟨insert w0 K, hsub, hw0in, (card_insert_le _ _).trans (by omega), hconn, hdom⟩
    · by_cases hx : ∃ x ∈ M0, M0.card ≤ (G.neighborFinset x ∩ M0).card + 4
      · exact hDichot 3 (by omega) le_rfl hC19 hx
      · push Not at hx
        have hd_hi : ∀ b ∈ M0, 14 - M0.card ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by
          have := hM0_split b hb; have := hx b hb; omega
        obtain ⟨v1, hv1N, hhit⟩ := exists_hit_ge G N0 M0 (t := M0.card - 5) hd_hi (by
          by_cases h6 : M0.card = 6
          · rw [h6] at hM0_card ⊢
            omega
          · by_cases h7 : M0.card = 7
            · rw [h7] at hM0_card ⊢
              omega
            · by_cases h8 : M0.card = 8
              · rw [h8] at hM0_card ⊢
                omega
              · have h9 : M0.card = 9 := by omega
                rw [h9] at hM0_card ⊢
                omega)
        obtain ⟨D, hsub, hw0in, hDc, hconn, hdom⟩ := h1step (M0.card - 4) (fun b hb => by have := hd_hi b hb; omega) ⟨v1, hv1N, by omega⟩
        exact ⟨D, hsub, hw0in, by omega, hconn, hdom⟩

/-- **Extreme `k = 1, Δ ∈ {8, 9}, s = 11` (`|C1| ≤ 12`) CDS closure (0 sorry)**:
    Constructs a connected dominating set `D` of size `≤ Δ`, giving `22 ≤ Ls G`! -/
theorem delZ_k1_extreme_s11 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : u ≠ z) {Δ : ℕ} (hΔ89 : Δ = 8 ∨ Δ = 9)
    (hn : Fintype.card V = 22 + Δ) (hrest : ∀ v : V, v ≠ z → 11 ≤ G.degree v)
    (C0 C1 : Finset V) (hC0ne : C0.Nonempty) (hC1ne : C1.Nonempty)
    (hC1_le12 : C1.card ≤ 12)
    (hz0 : z ∉ C0) (hz1 : z ∉ C1) (hu0 : u ∉ C0) (hu1 : u ∉ C1)
    (hdisj : Disjoint C0 C1)
    (hpart : ∀ v : V, v = z ∨ v = u ∨ v ∈ C0 ∨ v ∈ C1)
    (hno01 : ∀ x ∈ C0, ∀ y ∈ C1, ¬ G.Adj x y) :
    (22 : ℝ) ≤ Ls G := by
  have hpart_card : C0.card + C1.card = 20 + Δ := by
    have hun : (C0 ∪ C1) ∪ ({z, u} : Finset V) = Finset.univ := by
      ext v; simp only [mem_union, mem_insert, mem_singleton, mem_univ, iff_true]
      rcases hpart v with h1 | h2 | h3 | h4 <;> tauto
    have hdj : Disjoint (C0 ∪ C1) ({z, u} : Finset V) := Finset.disjoint_left.mpr fun v h1 h2 => by
      rcases mem_insert.mp h2 with hvz | h2'
      · rw [hvz] at h1; exact (mem_union.mp h1).elim hz0 hz1
      · rw [mem_singleton.mp h2'] at h1; exact (mem_union.mp h1).elim hu0 hu1
    have h := congrArg Finset.card hun
    rw [card_union_of_disjoint hdj, card_union_of_disjoint hdisj, card_pair huz.symm, card_univ] at h
    omega
  have hdegC0 : ∀ v ∈ C0, 9 ≤ (G.neighborFinset v ∩ C0).card := fun v hv => by
    have hsub : G.neighborFinset v ⊆ (G.neighborFinset v ∩ C0) ∪ ({z, u} : Finset V) := fun x hx => by
      rcases hpart x with hxz | hxu | hx0 | hx1
      · rw [hxz]; exact mem_union_right _ (mem_insert_self _ _)
      · rw [hxu]; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
      · exact mem_union_left _ (mem_inter.mpr ⟨hx, hx0⟩)
      · exact absurd ((G.mem_neighborFinset v x).mp hx) (hno01 v hv x hx1)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 : ({z, u} : Finset V).card = 2 := card_pair huz.symm
    have h3 : 11 ≤ (G.neighborFinset v).card := by rw [G.card_neighborFinset_eq_degree]; exact hrest v (fun h => hz0 (h ▸ hv))
    omega
  have hdegC1 : ∀ v ∈ C1, 9 ≤ (G.neighborFinset v ∩ C1).card := fun v hv => by
    have hsub : G.neighborFinset v ⊆ (G.neighborFinset v ∩ C1) ∪ ({z, u} : Finset V) := fun x hx => by
      rcases hpart x with hxz | hxu | hx0 | hx1
      · rw [hxz]; exact mem_union_right _ (mem_insert_self _ _)
      · rw [hxu]; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
      · exact absurd ((G.mem_neighborFinset v x).mp hx).symm (hno01 x hx0 v hv)
      · exact mem_union_left _ (mem_inter.mpr ⟨hx, hx1⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 : ({z, u} : Finset V).card = 2 := card_pair huz.symm
    have h3 : 11 ≤ (G.neighborFinset v).card := by rw [G.card_neighborFinset_eq_degree]; exact hrest v (fun h => hz1 (h ▸ hv))
    omega
  have hC1_ge10 : 10 ≤ C1.card := by
    obtain ⟨w, hw⟩ := hC1ne
    have hsub : G.neighborFinset w ∩ C1 ⊆ C1.erase w := fun x hx =>
      mem_erase.mpr ⟨((G.mem_neighborFinset w x).mp (mem_inter.mp hx).1).ne.symm, (mem_inter.mp hx).2⟩
    have h1 := card_le_card hsub; rw [card_erase_of_mem hw] at h1
    have h2 := hdegC1 w hw; have hpos : 1 ≤ C1.card := card_pos.mpr ⟨w, hw⟩; omega
  have hfinish : ∀ D : Finset V, D.card ≤ Δ → IsConnectedSet G D → IsDomSet G D → (22 : ℝ) ≤ Ls G := fun D hDc hDconn hDdom => by
    have hls := ls_ge_of_cds G D hDconn hDdom
    exact le_trans (show (22 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) by exact_mod_cast (by omega : 22 ≤ Fintype.card V - D.card)) hls
  have hunion_conn : ∀ (A B : Finset V) (a b : V), IsConnectedSet G A → IsConnectedSet G B →
      a ∈ A → b ∈ B → G.Adj a b → IsConnectedSet G (A ∪ B) := by
    intro A B a b hA hB ha hb hab
    refine ⟨⟨a, mem_union_left B ha⟩, fun x hx y hy => ?_⟩
    have habR : ReachIn G (A ∪ B) a b :=
      ⟨SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil, fun w hw => by
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with hwa | hwb
        · exact hwa ▸ mem_union_left _ ha
        · exact hwb ▸ mem_union_right _ hb⟩
    have hbaR : ReachIn G (A ∪ B) b a := reachIn_symm habR
    rcases mem_union.mp hx with hxA | hxB <;> rcases mem_union.mp hy with hyA | hyB
    · exact reachIn_mono subset_union_left (hA.2 x hxA y hyA)
    · exact reachIn_trans (reachIn_mono subset_union_left (hA.2 x hxA a ha))
        (reachIn_trans habR (reachIn_mono subset_union_right (hB.2 b hb y hyB)))
    · exact reachIn_trans (reachIn_mono subset_union_right (hB.2 x hxB b hb))
        (reachIn_trans hbaR (reachIn_mono subset_union_left (hA.2 a ha y hyA)))
    · exact reachIn_mono subset_union_right (hB.2 x hxB y hyB)
  have hex_C0_uz : ∃ w0 ∈ C0, G.Adj u w0 ∨ G.Adj z w0 := by
    obtain ⟨w0, hw0, b, hbNot, hwb⟩ := exists_edge_leaving_k1 G hConn C0 hC0ne ⟨z, mem_sdiff.mpr ⟨mem_univ z, hz0⟩⟩
    rcases hpart b with hbz | hbu | hb0 | hb1
    · exact ⟨w0, hw0, Or.inr (hbz ▸ hwb).symm⟩
    · exact ⟨w0, hw0, Or.inl (hbu ▸ hwb).symm⟩
    · exact absurd hb0 hbNot
    · exact absurd hwb (hno01 w0 hw0 b hb1)
  have hex_C1_uz : ∃ w1 ∈ C1, G.Adj u w1 ∨ G.Adj z w1 := by
    obtain ⟨w1, hw1, b, hbNot, hwb⟩ := exists_edge_leaving_k1 G hConn C1 hC1ne ⟨z, mem_sdiff.mpr ⟨mem_univ z, hz1⟩⟩
    rcases hpart b with hbz | hbu | hb0 | hb1
    · exact ⟨w1, hw1, Or.inr (hbz ▸ hwb).symm⟩
    · exact ⟨w1, hw1, Or.inl (hbu ▸ hwb).symm⟩
    · exact absurd hwb.symm (hno01 b hb0 w1 hw1)
    · exact absurd hb1 hbNot
  by_cases hC1_10 : C1.card = 10
  · obtain ⟨w1, hw1C1⟩ := hC1ne
    have hw1_all : ∀ x ∈ C1.erase w1 ∪ ({z, u} : Finset V), G.Adj w1 x := by
      have hsub : G.neighborFinset w1 ⊆ C1.erase w1 ∪ ({z, u} : Finset V) := fun x hx => by
        have hwx := (G.mem_neighborFinset w1 x).mp hx
        rcases hpart x with hxz | hxu | hx0 | hx1
        · rw [hxz]; exact mem_union_right _ (mem_insert_self _ _)
        · rw [hxu]; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
        · exact absurd hwx.symm (hno01 x hx0 w1 hw1C1)
        · exact mem_union_left _ (mem_erase.mpr ⟨hwx.ne.symm, hx1⟩)
      have hdj : Disjoint (C1.erase w1) ({z, u} : Finset V) := Finset.disjoint_left.mpr fun x h1 h2 => by
        have hx1 : x ∈ C1 := mem_of_mem_erase h1
        rcases mem_insert.mp h2 with hxz | h2'
        · rw [hxz] at hx1; exact hz1 hx1
        · rw [mem_singleton.mp h2'] at hx1; exact hu1 hx1
      have hcard_rhs : (C1.erase w1 ∪ ({z, u} : Finset V)).card = 11 := by
        rw [card_union_of_disjoint hdj, card_erase_of_mem hw1C1, card_pair huz.symm]; omega
      have hdeg : 11 ≤ (G.neighborFinset w1).card := by rw [G.card_neighborFinset_eq_degree]; exact hrest w1 (fun h => hz1 (h ▸ hw1C1))
      have heq : G.neighborFinset w1 = C1.erase w1 ∪ ({z, u} : Finset V) := eq_of_subset_of_card_le hsub (by omega)
      intro x hx; exact (G.mem_neighborFinset w1 x).mp (heq ▸ hx)
    have hw1z : G.Adj w1 z := hw1_all z (mem_union_right _ (mem_insert_self _ _))
    have hw1u : G.Adj w1 u := hw1_all u (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)))
    obtain ⟨w0, hw0C0, hw0_uz⟩ := hex_C0_uz
    have hexD0 : ∃ D0 ⊆ C0, w0 ∈ D0 ∧ D0.card ≤ Δ - 3 ∧ IsConnectedSet G D0 ∧ ∀ v ∈ C0, v ∈ D0 ∨ ∃ d ∈ D0, G.Adj d v := by
      rcases hΔ89 with rfl | rfl
      · obtain ⟨D0, h1, h2, h3, h4, h5⟩ := (conn_dom_of_deg9 G C0 w0 hw0C0 hdegC0).2.2.1 (by omega)
        exact ⟨D0, h1, h2, by omega, h4, h5⟩
      · obtain ⟨D0, h1, h2, h3, h4, h5⟩ := (conn_dom_of_deg9 G C0 w0 hw0C0 hdegC0).2.2.2 (by omega)
        exact ⟨D0, h1, h2, by omega, h4, h5⟩
    obtain ⟨D0, hD0C, hw0D0, hD0c, hD0conn, hD0dom⟩ := hexD0
    rcases hw0_uz with huw0 | hzw0
    · let D := insert w1 (insert u D0)
      have hDc : D.card ≤ Δ := by dsimp only [D]; have h1 := card_insert_le w1 (insert u D0); have h2 := card_insert_le u D0; omega
      have hDconn : IsConnectedSet G D :=
        isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD0conn hw0D0 huw0) (mem_insert_self _ _) hw1u
      refine hfinish D hDc hDconn fun v => ?_
      rcases hpart v with hvz | hvu | hv0 | hv1
      · rw [hvz]; exact ⟨w1, mem_insert_self _ _, mem_insert_of_mem ((G.mem_neighborFinset z w1).mpr hw1z.symm)⟩
      · rw [hvu]; exact ⟨u, mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _⟩
      · rcases hD0dom v hv0 with hvD | ⟨d, hdD, hdv⟩
        · exact ⟨v, mem_insert_of_mem (mem_insert_of_mem hvD), mem_insert_self _ _⟩
        · exact ⟨d, mem_insert_of_mem (mem_insert_of_mem hdD), mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
      · by_cases hvw : v = w1
        · rw [hvw]; exact ⟨w1, mem_insert_self _ _, mem_insert_self _ _⟩
        · exact ⟨w1, mem_insert_self _ _, mem_insert_of_mem ((G.mem_neighborFinset v w1).mpr (hw1_all v (mem_union_left _ (mem_erase.mpr ⟨hvw, hv1⟩))).symm)⟩
    · let D := insert w1 (insert z D0)
      have hDc : D.card ≤ Δ := by dsimp only [D]; have h1 := card_insert_le w1 (insert z D0); have h2 := card_insert_le z D0; omega
      have hDconn : IsConnectedSet G D :=
        isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD0conn hw0D0 hzw0) (mem_insert_self _ _) hw1z
      refine hfinish D hDc hDconn fun v => ?_
      rcases hpart v with hvz | hvu | hv0 | hv1
      · rw [hvz]; exact ⟨z, mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _⟩
      · rw [hvu]; exact ⟨w1, mem_insert_self _ _, mem_insert_of_mem ((G.mem_neighborFinset u w1).mpr hw1u.symm)⟩
      · rcases hD0dom v hv0 with hvD | ⟨d, hdD, hdv⟩
        · exact ⟨v, mem_insert_of_mem (mem_insert_of_mem hvD), mem_insert_self _ _⟩
        · exact ⟨d, mem_insert_of_mem (mem_insert_of_mem hdD), mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
      · by_cases hvw : v = w1
        · rw [hvw]; exact ⟨w1, mem_insert_self _ _, mem_insert_self _ _⟩
        · exact ⟨w1, mem_insert_self _ _, mem_insert_of_mem ((G.mem_neighborFinset v w1).mpr (hw1_all v (mem_union_left _ (mem_erase.mpr ⟨hvw, hv1⟩))).symm)⟩
  · have hC1_ge11 : 11 ≤ C1.card := by omega
    have hC0_le : C0.card ≤ 9 + Δ := by omega
    have hgetD0 : ∀ w0 ∈ C0, ∃ D0 ⊆ C0, w0 ∈ D0 ∧ D0.card ≤ Δ - 4 ∧ IsConnectedSet G D0 ∧ ∀ v ∈ C0, v ∈ D0 ∨ ∃ d ∈ D0, G.Adj d v := fun w0 hw0 => by
      rcases hΔ89 with rfl | rfl
      · obtain ⟨D0, h1, h2, h3, h4, h5⟩ := (conn_dom_of_deg9 G C0 w0 hw0 hdegC0).2.1 (by omega)
        exact ⟨D0, h1, h2, by omega, h4, h5⟩
      · obtain ⟨D0, h1, h2, h3, h4, h5⟩ := (conn_dom_of_deg9 G C0 w0 hw0 hdegC0).2.2.1 (by omega)
        exact ⟨D0, h1, h2, by omega, h4, h5⟩
    have hsame : ∀ (hub oth : V), (hub = u ∧ oth = z ∨ hub = z ∧ oth = u) →
        (∃ w0 ∈ C0, G.Adj hub w0) → (∃ w1 ∈ C1, G.Adj hub w1) → (22 : ℝ) ≤ Ls G := by
      intro hub oth hho ⟨w0, hw0, hhw0⟩ ⟨w1, hw1, hhw1⟩
      have hne_ho : hub ≠ oth := by rcases hho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huz; exact huz.symm
      obtain ⟨D0, hD0C, hw0D0, hD0c, hD0conn, hD0dom⟩ := hgetD0 w0 hw0
      obtain ⟨D1, hD1C, hw1D1, hD1c, hD1conn, hD1dom⟩ := (conn_dom_of_deg9 G C1 w1 hw1 hdegC1).1 hC1_le12
      let D' := insert hub D0 ∪ D1
      have hD'_conn : IsConnectedSet G D' :=
        hunion_conn (insert hub D0) D1 hub w1 (isConnectedSet_insert_of_adj G hD0conn hw0D0 hhw0) hD1conn (mem_insert_self _ _) hw1D1 hhw1
      have hD'_card : D'.card ≤ Δ - 1 := by
        dsimp only [D']; have h1 := card_union_le (insert hub D0) D1; have h2 := card_insert_le hub D0; omega
      have hD'_dom : ∀ v : V, v ≠ oth → v ∈ D' ∨ ∃ d ∈ D', G.Adj d v := fun v hvo => by
        by_cases hvh : v = hub
        · exact Or.inl (hvh ▸ mem_union_left _ (mem_insert_self _ _))
        · have hv01 : v ∈ C0 ∨ v ∈ C1 := by
            rcases hpart v with hvz | hvu | hv0 | hv1
            · rcases hho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact absurd hvz hvo; exact absurd hvz hvh
            · rcases hho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact absurd hvu hvh; exact absurd hvu hvo
            · exact Or.inl hv0
            · exact Or.inr hv1
          rcases hv01 with hv0 | hv1
          · rcases hD0dom v hv0 with hvD | ⟨d, hdD, hdv⟩
            · exact Or.inl (mem_union_left _ (mem_insert_of_mem hvD))
            · exact Or.inr ⟨d, mem_union_left _ (mem_insert_of_mem hdD), hdv⟩
          · rcases hD1dom v hv1 with hvD | ⟨d, hdD, hdv⟩
            · exact Or.inl (mem_union_right _ hvD)
            · exact Or.inr ⟨d, mem_union_right _ hdD, hdv⟩
      obtain ⟨a, ha, b, hbNot, hab⟩ := exists_edge_leaving_k1 G hConn ({oth} : Finset V) ⟨oth, mem_singleton_self oth⟩
        ⟨hub, mem_sdiff.mpr ⟨mem_univ hub, fun h => hne_ho (mem_singleton.mp h)⟩⟩
      have hob : G.Adj oth b := (mem_singleton.mp ha) ▸ hab
      let D := insert b D'
      have hDc : D.card ≤ Δ := by dsimp only [D]; have := card_insert_le b D'; omega
      have hDconn : IsConnectedSet G D := by
        rcases hD'_dom b hob.ne.symm with hbD | ⟨d, hdD, hdb⟩
        · convert hD'_conn using 1; exact insert_eq_of_mem hbD
        · exact isConnectedSet_insert_of_adj G hD'_conn hdD hdb.symm
      refine hfinish D hDc hDconn fun v => ?_
      by_cases hvo : v = oth
      · exact ⟨b, mem_insert_self _ _, mem_insert_of_mem ((G.mem_neighborFinset v b).mpr (hvo ▸ hob))⟩
      · rcases hD'_dom v hvo with hvD | ⟨d, hdD, hdv⟩
        · exact ⟨v, mem_insert_of_mem hvD, mem_insert_self _ _⟩
        · exact ⟨d, mem_insert_of_mem hdD, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
    by_cases hu01 : (∃ w0 ∈ C0, G.Adj u w0) ∧ (∃ w1 ∈ C1, G.Adj u w1)
    · exact hsame u z (Or.inl ⟨rfl, rfl⟩) hu01.1 hu01.2
    · by_cases hz01 : (∃ w0 ∈ C0, G.Adj z w0) ∧ (∃ w1 ∈ C1, G.Adj z w1)
      · exact hsame z u (Or.inr ⟨rfl, rfl⟩) hz01.1 hz01.2
      · obtain ⟨w0, hw0, hw0uz⟩ := hex_C0_uz
        obtain ⟨w1, hw1, hw1uz⟩ := hex_C1_uz
        obtain ⟨D0, hD0C, hw0D0, hD0c, hD0conn, hD0dom⟩ := hgetD0 w0 hw0
        obtain ⟨D1, hD1C, hw1D1, hD1c, hD1conn, hD1dom⟩ := (conn_dom_of_deg9 G C1 w1 hw1 hdegC1).1 hC1_le12
        rcases hw0uz with huw0 | hzw0
        · have hnot_uC1 : ∀ w ∈ C1, ¬ G.Adj u w := fun w hw huw => hu01 ⟨⟨w0, hw0, huw0⟩, ⟨w, hw, huw⟩⟩
          have hzw1 : G.Adj z w1 := hw1uz.elim (fun h => absurd h (hnot_uC1 w1 hw1)) id
          have hnot_zC0 : ∀ w ∈ C0, ¬ G.Adj z w := fun w hw hzw => hz01 ⟨⟨w, hw, hzw⟩, ⟨w1, hw1, hzw1⟩⟩
          have huz_adj : G.Adj u z := by
            obtain ⟨a, ha, b, hbNot, hab⟩ := exists_edge_leaving_k1 G hConn (insert u C0) ⟨u, mem_insert_self _ _⟩
              ⟨z, mem_sdiff.mpr ⟨mem_univ z, fun h => (mem_insert.mp h).elim huz.symm hz0⟩⟩
            have hbz : b = z := by
              rcases hpart b with hbz | hbu | hb0 | hb1
              · exact hbz
              · exact absurd (hbu ▸ mem_insert_self _ _) hbNot
              · exact absurd (mem_insert_of_mem hb0) hbNot
              · rcases mem_insert.mp ha with hau | ha0
                · exact absurd (hau ▸ hab) (hnot_uC1 b hb1)
                · exact absurd hab (hno01 a ha0 b hb1)
            rcases mem_insert.mp ha with hau | ha0
            · exact hau ▸ hbz ▸ hab
            · exact absurd (hbz ▸ hab).symm (hnot_zC0 a ha0)
          let D := insert u D0 ∪ insert z D1
          have hDc : D.card ≤ Δ := by
            dsimp only [D]; have h1 := card_union_le (insert u D0) (insert z D1)
            have h2 := card_insert_le u D0; have h3 := card_insert_le z D1; omega
          have hDconn : IsConnectedSet G D :=
            hunion_conn (insert u D0) (insert z D1) u z (isConnectedSet_insert_of_adj G hD0conn hw0D0 huw0)
              (isConnectedSet_insert_of_adj G hD1conn hw1D1 hzw1) (mem_insert_self _ _) (mem_insert_self _ _) huz_adj
          refine hfinish D hDc hDconn fun v => ?_
          rcases hpart v with hvz | hvu | hv0 | hv1
          · rw [hvz]; exact ⟨z, mem_union_right _ (mem_insert_self _ _), mem_insert_self _ _⟩
          · rw [hvu]; exact ⟨u, mem_union_left _ (mem_insert_self _ _), mem_insert_self _ _⟩
          · rcases hD0dom v hv0 with hvD | ⟨d, hdD, hdv⟩
            · exact ⟨v, mem_union_left _ (mem_insert_of_mem hvD), mem_insert_self _ _⟩
            · exact ⟨d, mem_union_left _ (mem_insert_of_mem hdD), mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
          · rcases hD1dom v hv1 with hvD | ⟨d, hdD, hdv⟩
            · exact ⟨v, mem_union_right _ (mem_insert_of_mem hvD), mem_insert_self _ _⟩
            · exact ⟨d, mem_union_right _ (mem_insert_of_mem hdD), mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
        · have hnot_zC1 : ∀ w ∈ C1, ¬ G.Adj z w := fun w hw hzw => hz01 ⟨⟨w0, hw0, hzw0⟩, ⟨w, hw, hzw⟩⟩
          have huw1 : G.Adj u w1 := hw1uz.elim id (fun h => absurd h (hnot_zC1 w1 hw1))
          have hnot_uC0 : ∀ w ∈ C0, ¬ G.Adj u w := fun w hw huw => hu01 ⟨⟨w, hw, huw⟩, ⟨w1, hw1, huw1⟩⟩
          have hzu_adj : G.Adj z u := by
            obtain ⟨a, ha, b, hbNot, hab⟩ := exists_edge_leaving_k1 G hConn (insert z C0) ⟨z, mem_insert_self _ _⟩
              ⟨u, mem_sdiff.mpr ⟨mem_univ u, fun h => (mem_insert.mp h).elim huz hu0⟩⟩
            have hbu : b = u := by
              rcases hpart b with hbz | hbu | hb0 | hb1
              · exact absurd (hbz ▸ mem_insert_self _ _) hbNot
              · exact hbu
              · exact absurd (mem_insert_of_mem hb0) hbNot
              · rcases mem_insert.mp ha with haz | ha0
                · exact absurd (haz ▸ hab) (hnot_zC1 b hb1)
                · exact absurd hab (hno01 a ha0 b hb1)
            rcases mem_insert.mp ha with haz | ha0
            · exact haz ▸ hbu ▸ hab
            · exact absurd (hbu ▸ hab).symm (hnot_uC0 a ha0)
          let D := insert z D0 ∪ insert u D1
          have hDc : D.card ≤ Δ := by
            dsimp only [D]; have h1 := card_union_le (insert z D0) (insert u D1)
            have h2 := card_insert_le z D0; have h3 := card_insert_le u D1; omega
          have hDconn : IsConnectedSet G D :=
            hunion_conn (insert z D0) (insert u D1) z u (isConnectedSet_insert_of_adj G hD0conn hw0D0 hzw0)
              (isConnectedSet_insert_of_adj G hD1conn hw1D1 huw1) (mem_insert_self _ _) (mem_insert_self _ _) hzu_adj
          refine hfinish D hDc hDconn fun v => ?_
          rcases hpart v with hvz | hvu | hv0 | hv1
          · rw [hvz]; exact ⟨z, mem_union_left _ (mem_insert_self _ _), mem_insert_self _ _⟩
          · rw [hvu]; exact ⟨u, mem_union_right _ (mem_insert_self _ _), mem_insert_self _ _⟩
          · rcases hD0dom v hv0 with hvD | ⟨d, hdD, hdv⟩
            · exact ⟨v, mem_union_left _ (mem_insert_of_mem hvD), mem_insert_self _ _⟩
            · exact ⟨d, mem_union_left _ (mem_insert_of_mem hdD), mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
          · rcases hD1dom v hv1 with hvD | ⟨d, hdD, hdv⟩
            · exact ⟨v, mem_union_right _ (mem_insert_of_mem hvD), mem_insert_self _ _⟩
            · exact ⟨d, mem_union_right _ (mem_insert_of_mem hdD), mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩

end WOWII190
