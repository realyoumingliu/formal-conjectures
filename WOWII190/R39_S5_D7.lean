import WOWII190.R38_S5_fix1
import WOWII190.R38_S5_sockfib
import WOWII190.R38_S5_k6

set_option maxHeartbeats 1000000

/-!
# `R39_S5_D7.lean` — Unconditional closure of `S5_k5_sock_d7` (0 sorry)

Closes `S5_k5_sock_d7` (`R38_S5_fix1.lean`, `Δ = 7`, `k = 5`, fibre sizes `(6, 1, 1, 1, 1, 1)`)
**without needing `hno_fib`**, thereby directly discharging `sock_k5_d7` of `R38_S5_assemble2.lean`!

## Proof outline (one-line potential inequality `6 + 24 + 9 = 39 < 40`)
Let `F := fib i_big` (`|F| = 6`) and `W := ⋃_{j ≠ i_big} fib j` (`|W| = 5`).
Every `w' ∈ W` has `|N(w') ∩ S| ≥ 4` (and `= 5` if `¬ z ~ w'`), so:
- any two distinct `s1, s2 ∈ S` dominate all of `W`;
- `|((N(w') ∩ S) ∪ (if z ~ w' then {z} else ∅))| ≥ 5`;
- there exists `w_nz ∈ W` with `¬ z ~ w_nz` (`|W| = 5 > 4 ≥ deg z`), so `N(w_nz) ⊇ S`.

Using `cds_absurd_of_uncov` (`|D| + |R(D)| ≤ 7` is absurd):
1. **Cond 1**: No `w' ∈ W` has `|N(w') ∩ F| ≥ 3` (else `D = {w', s1, s2}` covers `≥ 5 + 5 + 3 = 13`).
   Since `N(w) = insert z U` misses `F`, `∑_{v ∈ F} |N(v) ∩ W| = ∑_{w' ∈ W \ {w}} |N(w') ∩ F| ≤ 8`.
2. **Cond 2**: No `v ∈ F, w' ∈ W` has `v ~ w' ∧ |N(v) ∩ F| ≥ 3` (else `D = {v, w', s1, s2}` covers `≥ 14`).
3. **Cond 3**: No `v ∈ F, s1 ∈ S` has `v ~ s1 ∧ |N(v) ∩ F| + [z ~ v] ≥ 3` (else `D = {v, s1, s2, w_nz}` covers `≥ 14`).
4. **Cond 4**: No `u ∈ F` has `z ~ u ∧ |N(u) ∩ F| ≥ 4` (else `D = {u, z, w, s1, s2}` covers `≥ 15`).
5. **Cond 5**: No `v0 ∈ F` has `|N(v0) ∩ S| = 0 ∧ |N(v0) ∩ W| = 0 ∧ ¬ z ~ v0` (else `v0` dominates `F`,
   and by `hConn` some `v1 ∈ F` has a neighbour `y ∈ S ∪ W ∪ {z}`, giving `D` of size `≤ 6` with `|D| + |R| ≤ 7`).
6. Hence every `v ∈ F` satisfies `C(|S \ N(v)|, 2) ≤ 1 + 3 * |N(v) ∩ W| + 3 * [z ~ v]`.
   Summing over `F` gives `∑_{v ∈ F} C(|S \ N(v)|, 2) ≤ 6 + 3 * 8 + 3 * 3 = 39 < 40 = 4 * C(5, 2)`.
   By `exists_lt_miss_powersetCard_s5`, some `S' ∈ S.powersetCard 2` misses `≤ 3` vertices of `F`,
   so `D = insert w_nz S'` (`|D| = 3`) has `R(D) ⊆ {z} ∪ (missed in F)` of size `≤ 4`, contradiction.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Unconditional proof of `S5_k5_sock_d7`** (0 sorry). -/
theorem S5_k5_sock_d7_proved (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected) (z : V)
    (Δ : ℕ) (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7) (hn : Fintype.card V = 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v) (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    S5_k5_sock_d7 G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno := by
  classical
  intro fib hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb hfull_of_S5 hS_sub_cov
    hex_i1 i_big hfib_big hΔ67 S1 hS1_ge4 hoth_le2 hex_2 hall1 hfib_eq jw hjw w hw s_dummy hs_dummy
    hwz hwS hfw hj1 hwz_adj hfib_j_eq hNw_sub hNw_eq hz_nint hcard_int hdegw hS_int_bounds hne5
    hS_int4 hsdiff s_star hs_star hs_starS hs_star_nw U hU_card hNw_int_eq hNw_eq2 hwU hwz_adj'
    hS_fib_disj close_cds A_conn hzA hwA hU_sub_A hA_conn hΔ7eq
  -- ## 0. Partition `V = {z} ⊔ S ⊔ W ⊔ F`
  have hcardV : Fintype.card V = 17 := by rw [hn, hΔ7eq]
  let F : Finset V := fib i_big
  let J : Finset (Fin 6) := Finset.univ.erase i_big
  let W : Finset V := J.biUnion fib
  let M : Finset V := Finset.univ.biUnion fib
  have hFcard : F.card = 6 := by dsimp only [F]; rw [hfib_eq, hΔ7eq]
  have hJcard : J.card = 5 := by
    rw [card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin]
  have hWcard : W.card = 5 := by
    rw [card_biUnion (hfib_disj.subset (subset_univ J))]
    calc ∑ i ∈ J, (fib i).card = ∑ _i ∈ J, (1 : ℕ) :=
          sum_congr rfl fun i hi => hall1 i (mem_erase.mp hi).1
      _ = 5 := by rw [sum_const, hJcard, smul_eq_mul, mul_one]
  have hDisjFW : Disjoint F W := by
    rw [Finset.disjoint_left]; intro v hvF hvW
    obtain ⟨i, hiJ, hvi⟩ := mem_biUnion.mp hvW
    exact (Finset.disjoint_left.mp (hfib_disj (mem_univ i_big) (mem_univ i) (mem_erase.mp hiJ).1.symm)) hvF hvi
  have hM_eq : M = F ∪ W := by
    ext v; simp only [M, F, W, J, mem_biUnion, mem_univ, true_and, mem_union, mem_erase]
    constructor
    · rintro ⟨i, hvi⟩
      by_cases hi : i = i_big; exact Or.inl (hi ▸ hvi); exact Or.inr ⟨i, ⟨hi, trivial⟩, hvi⟩
    · rintro (h | ⟨i, _, hvi⟩); exact ⟨i_big, h⟩; exact ⟨i, hvi⟩
  have hM_notZS : ∀ v ∈ M, v ≠ z ∧ v ∉ S := fun v hv => by
    have hnot := Finset.disjoint_left.mp hdisj_zS hv
    simp only [mem_insert] at hnot
    exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩
  have hF_notZS : ∀ v ∈ F, v ≠ z ∧ v ∉ S := fun v hv => hM_notZS v (hM_eq ▸ mem_union_left _ hv)
  have hW_notZS : ∀ v ∈ W, v ≠ z ∧ v ∉ S := fun v hv => hM_notZS v (hM_eq ▸ mem_union_right _ hv)
  have hpart4 : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W ∨ v ∈ F := fun v => by
    rcases hpart v with rfl | hvS | ⟨i, hvi⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hvS)
    · by_cases hi : i = i_big
      · subst hi; exact Or.inr (Or.inr (Or.inr hvi))
      · exact Or.inr (Or.inr (Or.inl (mem_biUnion.mpr ⟨i, mem_erase.mpr ⟨hi, mem_univ i⟩, hvi⟩)))
  have hwW : w ∈ W := mem_biUnion.mpr ⟨jw, mem_erase.mpr ⟨hjw, mem_univ jw⟩, hw⟩
  have hUS : U ⊆ S := by rw [← hNw_int_eq]; exact inter_subset_right
  -- Properties of `W`: `|N(w') ∩ S| ≥ 4`, `¬ z ~ w' ⇒ N(w') ⊇ S`, any pair in `S` dominates `W`
  have hW_degS : ∀ w' ∈ W, 4 ≤ (G.neighborFinset w' ∩ S).card ∧
      (¬ G.Adj z w' → (G.neighborFinset w' ∩ S).card = 5) := by
    intro w' hw'
    obtain ⟨i, hiJ, hwi⟩ := mem_biUnion.mp hw'
    have hi1 : (fib i).card = 1 := hall1 i (mem_erase.mp hiJ).1
    have hlb := hdegS_lb i w' hwi; rw [hi1] at hlb
    have hle5 : (G.neighborFinset w' ∩ S).card ≤ 5 :=
      (card_le_card inter_subset_right).trans (le_of_eq hScard)
    exact ⟨hlb.1, fun hnz => by have := hlb.2 hnz; omega⟩
  have hW_cov2 : ∀ s1 ∈ S, ∀ s2 ∈ S, s1 ≠ s2 → ∀ w' ∈ W, G.Adj s1 w' ∨ G.Adj s2 w' := by
    intro s1 hs1 s2 hs2 hne w' hw'
    have hS' : ({s1, s2} : Finset V) ⊆ S := insert_subset hs1 (singleton_subset_iff.mpr hs2)
    have h6 : 6 ≤ ({s1, s2} : Finset V).card + (G.neighborFinset w' ∩ S).card := by
      rw [card_pair hne]; have := (hW_degS w' hw').1; omega
    obtain ⟨s, hs, hsw'⟩ := hS_sub_cov {s1, s2} hS' w' h6
    rcases mem_insert.mp hs with rfl | hs'
    · exact Or.inl hsw'
    · rw [mem_singleton.mp hs'] at hsw'; exact Or.inr hsw'
  have hW_Sz5 : ∀ w' ∈ W, 5 ≤ ((G.neighborFinset w' ∩ S) ∪ (if G.Adj z w' then {z} else ∅)).card := by
    intro w' hw'
    by_cases hzw' : G.Adj z w'
    · simp only [hzw', ↓reduceIte]
      have hznot : z ∉ G.neighborFinset w' ∩ S := fun h => hzS (mem_inter.mp h).2
      rw [union_singleton, card_insert_of_notMem hznot]; have := (hW_degS w' hw').1; omega
    · simp only [hzw', ↓reduceIte, union_empty]; have := (hW_degS w' hw').2 hzw'; omega
  -- Existence of `w_nz ∈ W` with `¬ z ~ w_nz` (so `N(w_nz) ⊇ S`)
  have hex_wnz : ∃ w_nz ∈ W, ¬ G.Adj z w_nz := by
    by_contra hall; push Not at hall
    have hsub : W ⊆ G.neighborFinset z := fun x hx => (G.mem_neighborFinset z x).mpr (hall x hx)
    have hc := card_le_card hsub; rw [hWcard, G.card_neighborFinset_eq_degree] at hc; omega
  obtain ⟨w_nz, hwnz_W, hwnz_nz⟩ := hex_wnz
  have hwnz_all : ∀ s ∈ S, G.Adj w_nz s := hfull_of_S5 w_nz ((hW_degS w_nz hwnz_W).2 hwnz_nz)
  -- ## 1. Cond 1: `∀ w' ∈ W, |N(w') ∩ F| ≤ 2`
  have hCond1 : ∀ w' ∈ W, (G.neighborFinset w' ∩ F).card ≤ 2 := by
    intro w' hw'
    by_contra hgt
    have hge3 : 3 ≤ (G.neighborFinset w' ∩ F).card := by omega
    obtain ⟨s1, hs1, s2, hs2, h12⟩ := Finset.one_lt_card.mp (by have := (hW_degS w' hw').1; omega : 1 < (G.neighborFinset w' ∩ S).card)
    have hw's1 : G.Adj w' s1 := (G.mem_neighborFinset w' s1).mp (mem_inter.mp hs1).1
    have hw's2 : G.Adj w' s2 := (G.mem_neighborFinset w' s2).mp (mem_inter.mp hs2).1
    have hs1S : s1 ∈ S := (mem_inter.mp hs1).2
    have hs2S : s2 ∈ S := (mem_inter.mp hs2).2
    let D : Finset V := insert w' ({s1, s2} : Finset V)
    have hDcard : D.card ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))
    have hDconn : (G.induce (D : Set V)).Connected := by
      refine connected_insert_star G w' ({s1, s2} : Finset V) fun x hx => ?_
      rcases mem_insert.mp hx with h1 | h2
      · rw [h1]; exact hw's1
      · rw [mem_singleton.mp h2]; exact hw's2
    let C1 : Finset V := (G.neighborFinset w' ∩ S) ∪ (if G.Adj z w' then {z} else ∅)
    let C2 : Finset V := G.neighborFinset w' ∩ F
    have hDisj_C1W : Disjoint C1 W := by
      rw [Finset.disjoint_left]; intro x hx1 hxW
      rcases mem_union.mp hx1 with hS | hz
      · exact (hW_notZS x hxW).2 (mem_inter.mp hS).2
      · split_ifs at hz with hzw'
        · exact (hW_notZS x hxW).1 (mem_singleton.mp hz)
        · exact notMem_empty x hz
    have hDisj_WC2 : Disjoint W C2 := Disjoint.mono_right inter_subset_right hDisjFW.symm
    have hDisj_C1C2 : Disjoint C1 C2 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hxF : x ∈ F := (mem_inter.mp hx2).2
      rcases mem_union.mp hx1 with hS | hz
      · exact (hF_notZS x hxF).2 (mem_inter.mp hS).2
      · split_ifs at hz with hzw'
        · exact (hF_notZS x hxF).1 (mem_singleton.mp hz)
        · exact notMem_empty x hz
    let R := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
    have hRsub : R ⊆ Finset.univ \ (C1 ∪ (W ∪ C2)) := fun v hv => by
      have hvno := (mem_filter.mp hv).2
      refine mem_sdiff.mpr ⟨mem_univ v, fun hm => ?_⟩
      rcases mem_union.mp hm with h1 | h23
      · rcases mem_union.mp h1 with hS | hz
        · exact hvno w' (mem_insert_self w' _) ((G.mem_neighborFinset w' v).mp (mem_inter.mp hS).1)
        · split_ifs at hz with hzw'
          · exact hvno w' (mem_insert_self w' _) ((mem_singleton.mp hz) ▸ hzw'.symm)
          · exact notMem_empty v hz
      · rcases mem_union.mp h23 with hvW | h2
        · rcases hW_cov2 s1 hs1S s2 hs2S h12 v hvW with ha | hb
          · exact hvno s1 (mem_insert_of_mem (mem_insert_self s1 _)) ha
          · exact hvno s2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self s2))) hb
        · exact hvno w' (mem_insert_self w' _) ((G.mem_neighborFinset w' v).mp (mem_inter.mp h2).1)
    have hCcard : 13 ≤ (C1 ∪ (W ∪ C2)).card := by
      rw [card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hDisj_C1W, hDisj_C1C2⟩),
        card_union_of_disjoint hDisj_WC2, hWcard]
      have := hW_Sz5 w' hw'; dsimp only [C1, C2]; omega
    have hRle4 : R.card ≤ 4 := by
      have h1 := card_le_card hRsub
      rw [card_sdiff_of_subset (subset_univ _), card_univ] at h1; omega
    exact cds_absurd_of_uncov G hConn Δ hn hLs D ⟨w', mem_insert_self w' _⟩ hDconn
      (by rw [hΔ7eq]; dsimp only [R] at hRle4; omega)
  -- `w` has no neighbours in `F`, so `∑_{v ∈ F} |N(v) ∩ W| ≤ 8`
  have hw_noF : (G.neighborFinset w ∩ F).card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
    have hvF : v ∈ F := (mem_inter.mp hv).2
    have hvNw : v ∈ insert z S := hNw_sub (mem_inter.mp hv).1
    rcases mem_insert.mp hvNw with hvz | hvS
    · exact (hF_notZS v hvF).1 hvz
    · exact (hF_notZS v hvF).2 hvS
  have hsum_FW_le8 : ∑ v ∈ F, (G.neighborFinset v ∩ W).card ≤ 8 := by
    have hswap : ∑ v ∈ F, (G.neighborFinset v ∩ W).card = ∑ w' ∈ W, (G.neighborFinset w' ∩ F).card := by
      have hL : ∀ v ∈ F, (G.neighborFinset v ∩ W).card = ∑ w' ∈ W, (if G.Adj v w' then 1 else 0) :=
        fun v _ => by
          rw [← card_filter]; congr 1; ext w'
          simp only [mem_inter, mem_filter, G.mem_neighborFinset, and_comm]
      have hR : ∀ w' ∈ W, (G.neighborFinset w' ∩ F).card = ∑ v ∈ F, (if G.Adj v w' then 1 else 0) :=
        fun w' _ => by
          rw [← card_filter]; congr 1; ext v
          simp only [mem_inter, mem_filter, G.mem_neighborFinset]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩, fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩⟩
      rw [sum_congr rfl hL, sum_comm, ← sum_congr rfl hR]
    rw [hswap, ← add_sum_erase W (fun w' => (G.neighborFinset w' ∩ F).card) hwW, hw_noF, zero_add]
    calc ∑ w' ∈ W.erase w, (G.neighborFinset w' ∩ F).card
        ≤ ∑ _w' ∈ W.erase w, (2 : ℕ) := sum_le_sum fun w' hw' => hCond1 w' (erase_subset _ _ hw')
      _ = 8 := by rw [sum_const, card_erase_of_mem hwW, hWcard, smul_eq_mul]
  -- `z ~ w` and `w ∉ F`, so `∑_{v ∈ F} [z ~ v] ≤ 3`
  have hsum_zF_le3 : ∑ v ∈ F, (if G.Adj z v then (1 : ℕ) else 0) ≤ 3 := by
    rw [← card_filter]
    have hsub : insert w (F.filter (fun v => G.Adj z v)) ⊆ G.neighborFinset z := fun x hx => by
      rcases mem_insert.mp hx with hxw | hx'
      · rw [hxw]; exact (G.mem_neighborFinset z w).mpr hwz_adj
      · exact (G.mem_neighborFinset z x).mpr (mem_filter.mp hx').2
    have hw_not : w ∉ F.filter (fun v => G.Adj z v) := fun h =>
      (Finset.disjoint_left.mp hDisjFW) (mem_filter.mp h).1 hwW
    have hc := card_le_card hsub
    rw [card_insert_of_notMem hw_not, G.card_neighborFinset_eq_degree] at hc; omega
  -- ## 2. Cond 2: `∀ v ∈ F, ∀ w' ∈ W, G.Adj v w' → (N(v) ∩ F).card ≤ 2`
  have hCond2 : ∀ v ∈ F, ∀ w' ∈ W, G.Adj v w' → (G.neighborFinset v ∩ F).card ≤ 2 := by
    intro v hvF w' hw' hvw'
    by_contra hgt
    have hge3 : 3 ≤ (G.neighborFinset v ∩ F).card := by omega
    obtain ⟨s1, hs1, s2, hs2, h12⟩ := Finset.one_lt_card.mp (by have := (hW_degS w' hw').1; omega : 1 < (G.neighborFinset w' ∩ S).card)
    have hw's1 : G.Adj w' s1 := (G.mem_neighborFinset w' s1).mp (mem_inter.mp hs1).1
    have hw's2 : G.Adj w' s2 := (G.mem_neighborFinset w' s2).mp (mem_inter.mp hs2).1
    have hs1S : s1 ∈ S := (mem_inter.mp hs1).2
    have hs2S : s2 ∈ S := (mem_inter.mp hs2).2
    let D : Finset V := insert w' ({v, s1, s2} : Finset V)
    have hDcard : D.card ≤ 4 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
        (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))))
    have hDconn : (G.induce (D : Set V)).Connected := by
      refine connected_insert_star G w' ({v, s1, s2} : Finset V) fun x hx => ?_
      rcases mem_insert.mp hx with h1 | h2
      · rw [h1]; exact hvw'.symm
      · rcases mem_insert.mp h2 with h3 | h4
        · rw [h3]; exact hw's1
        · rw [mem_singleton.mp h4]; exact hw's2
    let C1 : Finset V := (G.neighborFinset w' ∩ S) ∪ (if G.Adj z w' then {z} else ∅)
    let C2 : Finset V := insert v (G.neighborFinset v ∩ F)
    have hC2_sub_F : C2 ⊆ F := insert_subset hvF inter_subset_right
    have hv_not_NvF : v ∉ G.neighborFinset v ∩ F := fun h =>
      G.irrefl ((G.mem_neighborFinset v v).mp (mem_inter.mp h).1)
    have hC2_ge4 : 4 ≤ C2.card := by dsimp only [C2]; rw [card_insert_of_notMem hv_not_NvF]; omega
    have hDisj_C1W : Disjoint C1 W := by
      rw [Finset.disjoint_left]; intro x hx1 hxW
      rcases mem_union.mp hx1 with hS | hz
      · exact (hW_notZS x hxW).2 (mem_inter.mp hS).2
      · split_ifs at hz with hzw'
        · exact (hW_notZS x hxW).1 (mem_singleton.mp hz)
        · exact notMem_empty x hz
    have hDisj_WC2 : Disjoint W C2 := Disjoint.mono_right hC2_sub_F hDisjFW.symm
    have hDisj_C1C2 : Disjoint C1 C2 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hxF : x ∈ F := hC2_sub_F hx2
      rcases mem_union.mp hx1 with hS | hz
      · exact (hF_notZS x hxF).2 (mem_inter.mp hS).2
      · split_ifs at hz with hzw'
        · exact (hF_notZS x hxF).1 (mem_singleton.mp hz)
        · exact notMem_empty x hz
    let R := (Finset.univ \ D).filter (fun x => ∀ d ∈ D, ¬ G.Adj d x)
    have hRsub : R ⊆ Finset.univ \ (C1 ∪ (W ∪ C2)) := fun x hx => by
      have hxnotD := (mem_sdiff.mp (mem_filter.mp hx).1).2
      have hxno := (mem_filter.mp hx).2
      refine mem_sdiff.mpr ⟨mem_univ x, fun hm => ?_⟩
      rcases mem_union.mp hm with h1 | h23
      · rcases mem_union.mp h1 with hS | hz
        · exact hxno w' (mem_insert_self w' _) ((G.mem_neighborFinset w' x).mp (mem_inter.mp hS).1)
        · split_ifs at hz with hzw'
          · exact hxno w' (mem_insert_self w' _) ((mem_singleton.mp hz) ▸ hzw'.symm)
          · exact notMem_empty x hz
      · rcases mem_union.mp h23 with hxW | h2
        · rcases hW_cov2 s1 hs1S s2 hs2S h12 x hxW with ha | hb
          · exact hxno s1 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 _))) ha
          · exact hxno s2 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self s2)))) hb
        · rcases mem_insert.mp h2 with hxv | hx2'
          · exact hxnotD (hxv ▸ mem_insert_of_mem (mem_insert_self v _))
          · exact hxno v (mem_insert_of_mem (mem_insert_self v _))
              ((G.mem_neighborFinset v x).mp (mem_inter.mp hx2').1)
    have hCcard : 14 ≤ (C1 ∪ (W ∪ C2)).card := by
      rw [card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hDisj_C1W, hDisj_C1C2⟩),
        card_union_of_disjoint hDisj_WC2, hWcard]
      have := hW_Sz5 w' hw'; dsimp only [C1]; omega
    have hRle3 : R.card ≤ 3 := by
      have h1 := card_le_card hRsub
      rw [card_sdiff_of_subset (subset_univ _), card_univ] at h1; omega
    exact cds_absurd_of_uncov G hConn Δ hn hLs D ⟨w', mem_insert_self w' _⟩ hDconn
      (by rw [hΔ7eq]; dsimp only [R] at hRle3; omega)
  -- ## 3. Cond 3: `∀ v ∈ F, ∀ s1 ∈ S, G.Adj v s1 → (N(v) ∩ F).card + [z ~ v] ≤ 2`
  have hCond3 : ∀ v ∈ F, ∀ s1 ∈ S, G.Adj v s1 →
      (G.neighborFinset v ∩ F).card + (if G.Adj z v then 1 else 0) ≤ 2 := by
    intro v hvF s1 hs1S hvs1
    by_contra hgt
    have hge3 : 3 ≤ (G.neighborFinset v ∩ F).card + (if G.Adj z v then 1 else 0) := by omega
    obtain ⟨s2, hs2_er⟩ := card_pos.mp (by rw [card_erase_of_mem hs1S, hScard]; omega : 0 < (S.erase s1).card)
    have hs2ne : s2 ≠ s1 := (mem_erase.mp hs2_er).1
    have hs2S : s2 ∈ S := (mem_erase.mp hs2_er).2
    let D : Finset V := insert v (insert s1 (insert s2 {w_nz}))
    have hDcard : D.card ≤ 4 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
        (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))))
    have hDconn : (G.induce (D : Set V)).Connected := by
      have h1 : (G.induce ((insert s2 {w_nz} : Finset V) : Set V)).Connected := by
        refine connected_insert_star G s2 {w_nz} fun x hx => ?_
        rw [mem_singleton.mp hx]; exact (hwnz_all s2 hs2S).symm
      have h2 : (G.induce ((insert s1 (insert s2 {w_nz}) : Finset V) : Set V)).Connected :=
        connected_insert_of_adj G (insert s2 {w_nz}) h1 s1 w_nz
          (mem_insert_of_mem (mem_singleton_self w_nz)) (hwnz_all s1 hs1S)
      exact connected_insert_of_adj G (insert s1 (insert s2 {w_nz})) h2 v s1
        (mem_insert_self s1 _) hvs1.symm
    let C2 : Finset V := insert v ((G.neighborFinset v ∩ F) ∪ (if G.Adj z v then {z} else ∅))
    have hC2_sub : C2 ⊆ insert z F := fun x hx => by
      rcases mem_insert.mp hx with rfl | hx1
      · exact mem_insert_of_mem hvF
      · rcases mem_union.mp hx1 with hxF | hxz
        · exact mem_insert_of_mem (mem_inter.mp hxF).2
        · split_ifs at hxz with hzv
          · rw [mem_singleton.mp hxz]; exact mem_insert_self z F
          · exact absurd hxz (notMem_empty x)
    have hC2_ge4 : 4 ≤ C2.card := by
      have hv_not : v ∉ (G.neighborFinset v ∩ F) ∪ (if G.Adj z v then {z} else ∅) := fun h => by
        rcases mem_union.mp h with h1 | h2
        · exact G.irrefl ((G.mem_neighborFinset v v).mp (mem_inter.mp h1).1)
        · split_ifs at h2 with hzv
          · exact (hF_notZS v hvF).1 (mem_singleton.mp h2)
          · exact notMem_empty v h2
      have hdisj_Fz : Disjoint (G.neighborFinset v ∩ F) (if G.Adj z v then {z} else ∅) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        split_ifs at hx2 with hzv
        · exact (hF_notZS x (mem_inter.mp hx1).2).1 (mem_singleton.mp hx2)
        · exact notMem_empty x hx2
      dsimp only [C2]
      rw [card_insert_of_notMem hv_not, card_union_of_disjoint hdisj_Fz]
      by_cases hzv : G.Adj z v <;> simp [hzv] at hge3 ⊢ <;> omega
    have hDisj_SW : Disjoint S W := by
      rw [Finset.disjoint_left]; intro x hxS hxW; exact (hW_notZS x hxW).2 hxS
    have hDisj_SC2 : Disjoint S C2 := by
      rw [Finset.disjoint_left]; intro x hxS hx2
      rcases mem_insert.mp (hC2_sub hx2) with hxz | hxF
      · exact hzS (hxz ▸ hxS)
      · exact (hF_notZS x hxF).2 hxS
    have hDisj_WC2 : Disjoint W C2 := by
      rw [Finset.disjoint_left]; intro x hxW hx2
      rcases mem_insert.mp (hC2_sub hx2) with hxz | hxF
      · exact (hW_notZS x hxW).1 hxz
      · exact (Finset.disjoint_left.mp hDisjFW) hxF hxW
    let R := (Finset.univ \ D).filter (fun x => ∀ d ∈ D, ¬ G.Adj d x)
    have hRsub : R ⊆ Finset.univ \ (S ∪ (W ∪ C2)) := fun x hx => by
      have hxnotD := (mem_sdiff.mp (mem_filter.mp hx).1).2
      have hxno := (mem_filter.mp hx).2
      refine mem_sdiff.mpr ⟨mem_univ x, fun hm => ?_⟩
      rcases mem_union.mp hm with hxS | hx23
      · exact hxno w_nz (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self w_nz)))) (hwnz_all x hxS)
      · rcases mem_union.mp hx23 with hxW | hx2
        · rcases hW_cov2 s1 hs1S s2 hs2S hs2ne.symm x hxW with ha | hb
          · exact hxno s1 (mem_insert_of_mem (mem_insert_self s1 _)) ha
          · exact hxno s2 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s2 _))) hb
        · rcases mem_insert.mp hx2 with hxv | hx2'
          · exact hxnotD (hxv ▸ mem_insert_self v _)
          · rcases mem_union.mp hx2' with hxF | hxz
            · exact hxno v (mem_insert_self v _) ((G.mem_neighborFinset v x).mp (mem_inter.mp hxF).1)
            · split_ifs at hxz with hzv
              · exact hxno v (mem_insert_self v _) ((mem_singleton.mp hxz) ▸ hzv.symm)
              · exact notMem_empty x hxz
    have hCcard : 14 ≤ (S ∪ (W ∪ C2)).card := by
      rw [card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hDisj_SW, hDisj_SC2⟩),
        card_union_of_disjoint hDisj_WC2, hScard, hWcard]; omega
    have hRle3 : R.card ≤ 3 := by
      have h1 := card_le_card hRsub
      rw [card_sdiff_of_subset (subset_univ _), card_univ] at h1; omega
    exact cds_absurd_of_uncov G hConn Δ hn hLs D ⟨v, mem_insert_self v _⟩ hDconn
      (by rw [hΔ7eq]; dsimp only [R] at hRle3; omega)
  -- ## 4. Cond 4: `∀ u ∈ F, G.Adj z u → (N(u) ∩ F).card ≤ 3`
  have hCond4 : ∀ u ∈ F, G.Adj z u → (G.neighborFinset u ∩ F).card ≤ 3 := by
    intro u huF hzu
    by_contra hgt
    have hge4 : 4 ≤ (G.neighborFinset u ∩ F).card := by omega
    obtain ⟨s1, hs1U, s2, hs2U, h12⟩ := Finset.one_lt_card.mp (by rw [hU_card]; omega : 1 < U.card)
    let D : Finset V := insert u (insert z (insert w ({s1, s2} : Finset V)))
    have hDcard : D.card ≤ 5 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
        (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))))))
    have hDconn : (G.induce (D : Set V)).Connected := by
      have h1 : (G.induce ((insert w ({s1, s2} : Finset V) : Finset V) : Set V)).Connected := by
        refine connected_insert_star G w ({s1, s2} : Finset V) fun x hx => ?_
        rcases mem_insert.mp hx with hx1 | hx2
        · rw [hx1]; exact hwU s1 hs1U
        · rw [mem_singleton.mp hx2]; exact hwU s2 hs2U
      have h2 : (G.induce ((insert z (insert w ({s1, s2} : Finset V)) : Finset V) : Set V)).Connected :=
        connected_insert_of_adj G (insert w ({s1, s2} : Finset V)) h1 z w (mem_insert_self w _) hwz_adj'
      exact connected_insert_of_adj G (insert z (insert w ({s1, s2} : Finset V))) h2 u z (mem_insert_self z _) hzu
    let C2 : Finset V := insert u (G.neighborFinset u ∩ F)
    have hC2_sub_F : C2 ⊆ F := insert_subset huF inter_subset_right
    have hu_not_NuF : u ∉ G.neighborFinset u ∩ F := fun h =>
      G.irrefl ((G.mem_neighborFinset u u).mp (mem_inter.mp h).1)
    have hC2_ge5 : 5 ≤ C2.card := by dsimp only [C2]; rw [card_insert_of_notMem hu_not_NuF]; omega
    have hz_not_UWC2 : z ∉ U ∪ (W ∪ C2) := fun h => by
      rcases mem_union.mp h with hU | h23
      · exact hzS (hUS hU)
      · rcases mem_union.mp h23 with hW | hF
        · exact (hW_notZS z hW).1 rfl
        · exact (hF_notZS z (hC2_sub_F hF)).1 rfl
    have hDisj_UW : Disjoint U W := by
      rw [Finset.disjoint_left]; intro x hxU hxW; exact (hW_notZS x hxW).2 (hUS hxU)
    have hDisj_UC2 : Disjoint U C2 := by
      rw [Finset.disjoint_left]; intro x hxU hx2; exact (hF_notZS x (hC2_sub_F hx2)).2 (hUS hxU)
    have hDisj_WC2 : Disjoint W C2 := Disjoint.mono_right hC2_sub_F hDisjFW.symm
    let R := (Finset.univ \ D).filter (fun x => ∀ d ∈ D, ¬ G.Adj d x)
    have hRsub : R ⊆ Finset.univ \ insert z (U ∪ (W ∪ C2)) := fun x hx => by
      have hxnotD := (mem_sdiff.mp (mem_filter.mp hx).1).2
      have hxno := (mem_filter.mp hx).2
      refine mem_sdiff.mpr ⟨mem_univ x, fun hm => ?_⟩
      rcases mem_insert.mp hm with hxz | hm1
      · exact hxnotD (hxz ▸ mem_insert_of_mem (mem_insert_self z _))
      · rcases mem_union.mp hm1 with hxU | hx23
        · exact hxno w (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self w _))) (hwU x hxU)
        · rcases mem_union.mp hx23 with hxW | hx2
          · rcases hW_cov2 s1 (hUS hs1U) s2 (hUS hs2U) h12 x hxW with ha | hb
            · exact hxno s1 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 _)))) ha
            · exact hxno s2 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self s2))))) hb
          · rcases mem_insert.mp hx2 with hxu | hx2'
            · exact hxnotD (hxu ▸ mem_insert_self u _)
            · exact hxno u (mem_insert_self u _) ((G.mem_neighborFinset u x).mp (mem_inter.mp hx2').1)
    have hCcard : 15 ≤ (insert z (U ∪ (W ∪ C2))).card := by
      rw [card_insert_of_notMem hz_not_UWC2,
        card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hDisj_UW, hDisj_UC2⟩),
        card_union_of_disjoint hDisj_WC2, hU_card, hWcard]; omega
    have hRle2 : R.card ≤ 2 := by
      have h1 := card_le_card hRsub
      rw [card_sdiff_of_subset (subset_univ _), card_univ] at h1; omega
    exact cds_absurd_of_uncov G hConn Δ hn hLs D ⟨u, mem_insert_self u _⟩ hDconn
      (by rw [hΔ7eq]; dsimp only [R] at hRle2; omega)
  -- ## 5. Cond 5: no `v0 ∈ F` has `N(v0) ⊆ F`
  have hCond5 : ∀ v0 ∈ F, ¬ ((G.neighborFinset v0 ∩ S).card = 0 ∧
      (G.neighborFinset v0 ∩ W).card = 0 ∧ ¬ G.Adj z v0) := by
    intro v0 hv0F ⟨hS0, hW0, hnz0⟩
    have hv0_sub : G.neighborFinset v0 ⊆ F.erase v0 := fun x hx => by
      have hv0x : G.Adj v0 x := (G.mem_neighborFinset v0 x).mp hx
      rcases hpart4 x with rfl | hxS | hxW | hxF
      · exact absurd hv0x.symm hnz0
      · exfalso; have : x ∈ G.neighborFinset v0 ∩ S := mem_inter.mpr ⟨hx, hxS⟩
        rw [card_eq_zero.mp hS0] at this; exact notMem_empty x this
      · exfalso; have : x ∈ G.neighborFinset v0 ∩ W := mem_inter.mpr ⟨hx, hxW⟩
        rw [card_eq_zero.mp hW0] at this; exact notMem_empty x this
      · exact mem_erase.mpr ⟨hv0x.ne.symm, hxF⟩
    have hv0_deg := hrest v0 (hF_notZS v0 hv0F).1
    rw [← G.card_neighborFinset_eq_degree] at hv0_deg
    have hv0_eq : G.neighborFinset v0 = F.erase v0 :=
      eq_of_subset_of_card_le hv0_sub (by rw [card_erase_of_mem hv0F, hFcard]; omega)
    have hv0_allF : ∀ u ∈ F, u ≠ v0 → G.Adj v0 u := fun u huF hne =>
      (G.mem_neighborFinset v0 u).mp (hv0_eq ▸ mem_erase.mpr ⟨hne, huF⟩)
    -- By connectedness, some edge leaves `F`
    have hFne : F.Nonempty := ⟨v0, hv0F⟩
    have hFcne : (Finset.univ \ F).Nonempty := ⟨z, mem_sdiff.mpr ⟨mem_univ z, fun h => (hF_notZS z h).1 rfl⟩⟩
    obtain ⟨v1, hv1F, y, hyNF, hv1y⟩ := exists_edge_leaving_k1 G hConn F hFne hFcne
    have hv10 : v1 ≠ v0 := fun h => by
      have hyin : y ∈ F.erase v0 := hv0_eq ▸ (G.mem_neighborFinset v0 y).mpr (h ▸ hv1y)
      exact hyNF (erase_subset _ _ hyin)
    have hv01 : G.Adj v0 v1 := hv0_allF v1 hv1F hv10
    rcases hpart4 y with hyz | hyS | hyW | hyF
    · -- `y = z`: `D = {v0, v1, z, w, s1, s2}` (`|D| ≤ 6`, covers `z, U, W, F` = 16)
      obtain ⟨s1, hs1U, s2, hs2U, h12⟩ := Finset.one_lt_card.mp (by rw [hU_card]; omega : 1 < U.card)
      let D : Finset V := insert v0 (insert v1 (insert z (insert w ({s1, s2} : Finset V))))
      have hDcard : D.card ≤ 6 :=
        (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ
          ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
            (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))))))))
      have hDconn : (G.induce (D : Set V)).Connected := by
        have h1 : (G.induce ((insert w ({s1, s2} : Finset V) : Finset V) : Set V)).Connected := by
          refine connected_insert_star G w ({s1, s2} : Finset V) fun x hx => ?_
          rcases mem_insert.mp hx with h1 | h2
          · rw [h1]; exact hwU s1 hs1U
          · rw [mem_singleton.mp h2]; exact hwU s2 hs2U
        have h2 : (G.induce ((insert z (insert w ({s1, s2} : Finset V)) : Finset V) : Set V)).Connected :=
          connected_insert_of_adj G (insert w ({s1, s2} : Finset V)) h1 z w (mem_insert_self w _) hwz_adj'
        have h3 : (G.induce ((insert v1 (insert z (insert w ({s1, s2} : Finset V))) : Finset V) : Set V)).Connected :=
          connected_insert_of_adj G (insert z (insert w ({s1, s2} : Finset V))) h2 v1 z (mem_insert_self z _) (hyz ▸ hv1y).symm
        exact connected_insert_of_adj G (insert v1 (insert z (insert w ({s1, s2} : Finset V)))) h3 v0 v1
          (mem_insert_self v1 _) hv01.symm
      have hz_not : z ∉ U ∪ (W ∪ F) := fun h => by
        rcases mem_union.mp h with hU | h23
        · exact hzS (hUS hU)
        · rcases mem_union.mp h23 with hW | hF
          · exact (hW_notZS z hW).1 rfl
          · exact (hF_notZS z hF).1 rfl
      have hDisj_UW : Disjoint U W := by
        rw [Finset.disjoint_left]; intro x hxU hxW; exact (hW_notZS x hxW).2 (hUS hxU)
      have hDisj_UF : Disjoint U F := by
        rw [Finset.disjoint_left]; intro x hxU hxF; exact (hF_notZS x hxF).2 (hUS hxU)
      let R := (Finset.univ \ D).filter (fun x => ∀ d ∈ D, ¬ G.Adj d x)
      have hRsub : R ⊆ Finset.univ \ insert z (U ∪ (W ∪ F)) := fun x hx => by
        have hxnotD := (mem_sdiff.mp (mem_filter.mp hx).1).2
        have hxno := (mem_filter.mp hx).2
        refine mem_sdiff.mpr ⟨mem_univ x, fun hm => ?_⟩
        rcases mem_insert.mp hm with hxz | hm1
        · exact hxnotD (hxz ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self z _)))
        · rcases mem_union.mp hm1 with hxU | hx23
          · exact hxno w (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self w _)))) (hwU x hxU)
          · rcases mem_union.mp hx23 with hxW | hxF
            · rcases hW_cov2 s1 (hUS hs1U) s2 (hUS hs2U) h12 x hxW with ha | hb
              · exact hxno s1 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 _))))) ha
              · exact hxno s2 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self s2)))))) hb
            · by_cases hxv0 : x = v0
              · exact hxnotD (hxv0 ▸ mem_insert_self v0 _)
              · exact hxno v0 (mem_insert_self v0 _) (hv0_allF x hxF hxv0)
      have hCcard : 16 ≤ (insert z (U ∪ (W ∪ F))).card := by
        rw [card_insert_of_notMem hz_not,
          card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hDisj_UW, hDisj_UF⟩),
          card_union_of_disjoint hDisjFW.symm, hU_card, hWcard, hFcard]
      have hRle1 : R.card ≤ 1 := by
        have h1 := card_le_card hRsub; rw [card_sdiff_of_subset (subset_univ _), card_univ] at h1; omega
      exact cds_absurd_of_uncov G hConn Δ hn hLs D ⟨v0, mem_insert_self v0 _⟩ hDconn
        (by rw [hΔ7eq]; dsimp only [R] at hRle1; omega)
    · -- `y ∈ S`: `D = {v0, v1, y, s2, w_nz}` (`|D| ≤ 5`, covers `S, W, F` = 16)
      obtain ⟨s2, hs2_er⟩ := card_pos.mp (by rw [card_erase_of_mem hyS, hScard]; omega : 0 < (S.erase y).card)
      have hs2ne : s2 ≠ y := (mem_erase.mp hs2_er).1
      have hs2S : s2 ∈ S := (mem_erase.mp hs2_er).2
      let D : Finset V := insert v0 (insert v1 (insert y (insert s2 {w_nz})))
      have hDcard : D.card ≤ 5 :=
        (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
          (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))))))
      have hDconn : (G.induce (D : Set V)).Connected := by
        have h1 : (G.induce ((insert s2 {w_nz} : Finset V) : Set V)).Connected := by
          refine connected_insert_star G s2 {w_nz} fun x hx => ?_
          rw [mem_singleton.mp hx]; exact (hwnz_all s2 hs2S).symm
        have h2 : (G.induce ((insert y (insert s2 {w_nz}) : Finset V) : Set V)).Connected :=
          connected_insert_of_adj G (insert s2 {w_nz}) h1 y w_nz (mem_insert_of_mem (mem_singleton_self w_nz)) (hwnz_all y hyS)
        have h3 : (G.induce ((insert v1 (insert y (insert s2 {w_nz})) : Finset V) : Set V)).Connected :=
          connected_insert_of_adj G (insert y (insert s2 {w_nz})) h2 v1 y (mem_insert_self y _) hv1y.symm
        exact connected_insert_of_adj G (insert v1 (insert y (insert s2 {w_nz}))) h3 v0 v1 (mem_insert_self v1 _) hv01.symm
      have hDisj_SW : Disjoint S W := by
        rw [Finset.disjoint_left]; intro x hxS hxW; exact (hW_notZS x hxW).2 hxS
      have hDisj_SF : Disjoint S F := by
        rw [Finset.disjoint_left]; intro x hxS hxF; exact (hF_notZS x hxF).2 hxS
      let R := (Finset.univ \ D).filter (fun x => ∀ d ∈ D, ¬ G.Adj d x)
      have hRsub : R ⊆ Finset.univ \ (S ∪ (W ∪ F)) := fun x hx => by
        have hxnotD := (mem_sdiff.mp (mem_filter.mp hx).1).2
        have hxno := (mem_filter.mp hx).2
        refine mem_sdiff.mpr ⟨mem_univ x, fun hm => ?_⟩
        rcases mem_union.mp hm with hxS | hx23
        · exact hxno w_nz (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self w_nz))))) (hwnz_all x hxS)
        · rcases mem_union.mp hx23 with hxW | hxF
          · rcases hW_cov2 y hyS s2 hs2S hs2ne.symm x hxW with ha | hb
            · exact hxno y (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self y _))) ha
            · exact hxno s2 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s2 _)))) hb
          · by_cases hxv0 : x = v0
            · exact hxnotD (hxv0 ▸ mem_insert_self v0 _)
            · exact hxno v0 (mem_insert_self v0 _) (hv0_allF x hxF hxv0)
      have hCcard : 16 ≤ (S ∪ (W ∪ F)).card := by
        rw [card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hDisj_SW, hDisj_SF⟩),
          card_union_of_disjoint hDisjFW.symm, hScard, hWcard, hFcard]
      have hRle1 : R.card ≤ 1 := by
        have h1 := card_le_card hRsub; rw [card_sdiff_of_subset (subset_univ _), card_univ] at h1; omega
      exact cds_absurd_of_uncov G hConn Δ hn hLs D ⟨v0, mem_insert_self v0 _⟩ hDconn
        (by rw [hΔ7eq]; dsimp only [R] at hRle1; omega)
    · -- `y ∈ W`: `D = {v0, v1, y, s1, s2}` (`|D| ≤ 5`, covers `N(y)∩S, W, F` = ≥ 15)
      obtain ⟨s1, hs1, s2, hs2, h12⟩ := Finset.one_lt_card.mp (by have := (hW_degS y hyW).1; omega : 1 < (G.neighborFinset y ∩ S).card)
      have hys1 : G.Adj y s1 := (G.mem_neighborFinset y s1).mp (mem_inter.mp hs1).1
      have hys2 : G.Adj y s2 := (G.mem_neighborFinset y s2).mp (mem_inter.mp hs2).1
      have hs1S : s1 ∈ S := (mem_inter.mp hs1).2
      have hs2S : s2 ∈ S := (mem_inter.mp hs2).2
      let D : Finset V := insert v0 (insert v1 (insert y ({s1, s2} : Finset V)))
      have hDcard : D.card ≤ 5 :=
        (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
          (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))))))
      have hDconn : (G.induce (D : Set V)).Connected := by
        have h1 : (G.induce ((insert y ({s1, s2} : Finset V) : Finset V) : Set V)).Connected := by
          refine connected_insert_star G y ({s1, s2} : Finset V) fun x hx => ?_
          rcases mem_insert.mp hx with h1 | h2
          · rw [h1]; exact hys1
          · rw [mem_singleton.mp h2]; exact hys2
        have h2 : (G.induce ((insert v1 (insert y ({s1, s2} : Finset V)) : Finset V) : Set V)).Connected :=
          connected_insert_of_adj G (insert y ({s1, s2} : Finset V)) h1 v1 y (mem_insert_self y _) hv1y.symm
        exact connected_insert_of_adj G (insert v1 (insert y ({s1, s2} : Finset V))) h2 v0 v1 (mem_insert_self v1 _) hv01.symm
      let C1 : Finset V := G.neighborFinset y ∩ S
      have hDisj_C1W : Disjoint C1 W := by
        rw [Finset.disjoint_left]; intro x hx1 hxW; exact (hW_notZS x hxW).2 (mem_inter.mp hx1).2
      have hDisj_C1F : Disjoint C1 F := by
        rw [Finset.disjoint_left]; intro x hx1 hxF; exact (hF_notZS x hxF).2 (mem_inter.mp hx1).2
      let R := (Finset.univ \ D).filter (fun x => ∀ d ∈ D, ¬ G.Adj d x)
      have hRsub : R ⊆ Finset.univ \ (C1 ∪ (W ∪ F)) := fun x hx => by
        have hxnotD := (mem_sdiff.mp (mem_filter.mp hx).1).2
        have hxno := (mem_filter.mp hx).2
        refine mem_sdiff.mpr ⟨mem_univ x, fun hm => ?_⟩
        rcases mem_union.mp hm with hx1 | hx23
        · exact hxno y (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self y _)))
            ((G.mem_neighborFinset y x).mp (mem_inter.mp hx1).1)
        · rcases mem_union.mp hx23 with hxW | hxF
          · rcases hW_cov2 s1 hs1S s2 hs2S h12 x hxW with ha | hb
            · exact hxno s1 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s1 _)))) ha
            · exact hxno s2 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self s2))))) hb
          · by_cases hxv0 : x = v0
            · exact hxnotD (hxv0 ▸ mem_insert_self v0 _)
            · exact hxno v0 (mem_insert_self v0 _) (hv0_allF x hxF hxv0)
      have hCcard : 15 ≤ (C1 ∪ (W ∪ F)).card := by
        rw [card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hDisj_C1W, hDisj_C1F⟩),
          card_union_of_disjoint hDisjFW.symm, hWcard, hFcard]
        have := (hW_degS y hyW).1; dsimp only [C1]; omega
      have hRle2 : R.card ≤ 2 := by
        have h1 := card_le_card hRsub; rw [card_sdiff_of_subset (subset_univ _), card_univ] at h1; omega
      exact cds_absurd_of_uncov G hConn Δ hn hLs D ⟨v0, mem_insert_self v0 _⟩ hDconn
        (by rw [hΔ7eq]; dsimp only [R] at hRle2; omega)
    · exact absurd hyF hyNF
  -- ## 6. Per-vertex potential inequality: `C(|S \ N(v)|, 2) ≤ 1 + 3 * |N(v) ∩ W| + 3 * [z ~ v]`
  have hpot : ∀ v ∈ F, ((S \ G.neighborFinset v).powersetCard 2).card ≤
      1 + 3 * (G.neighborFinset v ∩ W).card + 3 * (if G.Adj z v then 1 else 0) := by
    intro v hvF
    rw [card_powersetCard]
    have hdegv := hrest v (hF_notZS v hvF).1
    rw [← G.card_neighborFinset_eq_degree] at hdegv
    have hsub : G.neighborFinset v ⊆ (G.neighborFinset v ∩ S) ∪
        ((G.neighborFinset v ∩ W) ∪ ((G.neighborFinset v ∩ F) ∪ (if G.Adj z v then {z} else ∅))) := fun x hx => by
      have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp hx
      rcases hpart4 x with rfl | hxS | hxW | hxF
      · exact mem_union_right _ (mem_union_right _ (mem_union_right _ (by simp [hvx.symm])))
      · exact mem_union_left _ (mem_inter.mpr ⟨hx, hxS⟩)
      · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hx, hxW⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hx, hxF⟩)))
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := card_union_le (G.neighborFinset v ∩ W) ((G.neighborFinset v ∩ F) ∪ (if G.Adj z v then {z} else ∅))
    have h3 := card_union_le (G.neighborFinset v ∩ F) (if G.Adj z v then ({z} : Finset V) else ∅)
    have h4 : (if G.Adj z v then ({z} : Finset V) else ∅).card = if G.Adj z v then 1 else 0 := by
      split_ifs <;> simp
    have hdeg_split : 5 ≤ (G.neighborFinset v ∩ S).card + (G.neighborFinset v ∩ W).card +
        (G.neighborFinset v ∩ F).card + (if G.Adj z v then 1 else 0) := by omega
    have hsdiff_eq : (S \ G.neighborFinset v).card + (G.neighborFinset v ∩ S).card = 5 := by
      rw [inter_comm, ← hScard]; exact card_sdiff_add_card_inter S (G.neighborFinset v)
    by_cases ha0 : (G.neighborFinset v ∩ S).card = 0
    · have hc5 : (S \ G.neighborFinset v).card = 5 := by omega
      rw [hc5]; have h10 : Nat.choose 5 2 = 10 := (by decide); rw [h10]
      by_cases hW0 : (G.neighborFinset v ∩ W).card = 0
      · exfalso
        by_cases hzv : G.Adj z v
        · have hle3 := hCond4 v hvF hzv; simp only [hzv, ↓reduceIte] at hdeg_split; omega
        · exact hCond5 v hvF ⟨ha0, hW0, hzv⟩
      · obtain ⟨w', hw'_mem⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ W).card)
        have hle2 := hCond2 v hvF w' (mem_inter.mp hw'_mem).2 ((G.mem_neighborFinset v w').mp (mem_inter.mp hw'_mem).1)
        omega
    · obtain ⟨s1, hs1_mem⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ S).card)
      have hle2 := hCond3 v hvF s1 (mem_inter.mp hs1_mem).2 ((G.mem_neighborFinset v s1).mp (mem_inter.mp hs1_mem).1)
      by_cases ha1 : (G.neighborFinset v ∩ S).card = 1
      · have hc4 : (S \ G.neighborFinset v).card = 4 := by omega
        rw [hc4]; have h6 : Nat.choose 4 2 = 6 := (by decide); rw [h6]; omega
      · by_cases ha2 : (G.neighborFinset v ∩ S).card = 2
        · have hc3 : (S \ G.neighborFinset v).card = 3 := by omega
          rw [hc3]; have h3' : Nat.choose 3 2 = 3 := (by decide); rw [h3']; omega
        · have hle2' : (S \ G.neighborFinset v).card ≤ 2 := by omega
          have hch := Nat.choose_le_choose 2 hle2'; simp at hch; omega
  -- ## 7. Sum over `F`: `∑ ≤ 6 + 24 + 9 = 39 < 40`, close by `exists_lt_miss_powersetCard_s5`
  have hSpow : (S.powersetCard 2).card = 10 := by rw [card_powersetCard, hScard]; decide
  have hsum_lt : ∑ v ∈ F, ((S \ G.neighborFinset v).powersetCard 2).card < 4 * (S.powersetCard 2).card := by
    have hsum_le : ∑ v ∈ F, ((S \ G.neighborFinset v).powersetCard 2).card ≤ 39 := by
      calc ∑ v ∈ F, ((S \ G.neighborFinset v).powersetCard 2).card
          ≤ ∑ v ∈ F, (1 + 3 * (G.neighborFinset v ∩ W).card + 3 * (if G.Adj z v then 1 else 0)) :=
            sum_le_sum hpot
        _ = 6 + 3 * ∑ v ∈ F, (G.neighborFinset v ∩ W).card +
            3 * ∑ v ∈ F, (if G.Adj z v then 1 else 0) := by
            rw [sum_add_distrib, sum_add_distrib, sum_const, hFcard, smul_eq_mul, mul_one,
              ← mul_sum, ← mul_sum]
        _ ≤ 39 := by omega
    rw [hSpow]; omega
  obtain ⟨S', hS'mem, hS'lt4⟩ := exists_lt_miss_powersetCard_s5 G S F 2 4 hsum_lt
  obtain ⟨hS'sub, hS'c⟩ := mem_powersetCard.mp hS'mem
  obtain ⟨s1, hs1S', s2, hs2S', h12⟩ := Finset.one_lt_card.mp (by omega : 1 < S'.card)
  let D : Finset V := insert w_nz S'
  have hDcard : D.card ≤ 3 := (card_insert_le _ _).trans (by omega)
  have hDconn : (G.induce (D : Set V)).Connected :=
    connected_insert_star G w_nz S' fun s hs => hwnz_all s (hS'sub hs)
  let R := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
  have hRsub : R ⊆ insert z (F.filter (fun v => ∀ s ∈ S', ¬ G.Adj s v)) := fun v hv => by
    have hvno := (mem_filter.mp hv).2
    rcases hpart4 v with hvz | hvS | hvW | hvF
    · rw [hvz]; exact mem_insert_self z _
    · exact absurd (hwnz_all v hvS) (hvno w_nz (mem_insert_self w_nz _))
    · rcases hW_cov2 s1 (hS'sub hs1S') s2 (hS'sub hs2S') h12 v hvW with ha | hb
      · exact absurd ha (hvno s1 (mem_insert_of_mem hs1S'))
      · exact absurd hb (hvno s2 (mem_insert_of_mem hs2S'))
    · exact mem_insert_of_mem (mem_filter.mpr ⟨hvF, fun s hs => hvno s (mem_insert_of_mem hs)⟩)
  have hRle4 : R.card ≤ 4 := by
    have h1 := (card_le_card hRsub).trans (card_insert_le _ _); omega
  exact cds_absurd_of_uncov G hConn Δ hn hLs D ⟨w_nz, mem_insert_self w_nz _⟩ hDconn
    (by rw [hΔ7eq]; dsimp only [R] at hRle4; omega)

end WOWII190
