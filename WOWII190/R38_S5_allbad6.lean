import WOWII190.R38_S5_allbad7

/-!
# `R38_S5_allbad6.lean` — partial closure of the residual socket `allbad6`

The residual `¬hex_big` socket `S5_k5_sock_nobig_allbad6` (see `R38_S5_allbad7.lean`)
is `¬hex_big` + a `z`-adjacent bad singleton + no `z`-adjacent full singleton, with `Δ ≤ 6`.

Write `v₁` for a bad singleton (`fib j₁ = {v₁}`, `v₁ ~ z`, `v₁` not full). Then
`N(v₁) ∩ S = S \ {sx}` for a unique `sx ∈ S`, and `v₁` is adjacent to all of `S \ {sx}`.

We close three of the four remaining cases with explicit connected dominating sets:

* `S5_k5_nobig_allbad6_fib3` : `Δ = 6` and every fiber has size `≤ 3`.
    uses `D = {z, v₁} ∪ (S \ {sx, s₀})`, `|D| = 5`, `Uncov ⊆ {sx}`.
* `S5_k5_nobig_allbad5_sxfib3` : `Δ = 5`, every fiber `≤ 3`, and `sx` is covered
    (`S5_k5_sxCovered`).  uses `D = {v₁} ∪ (S \ {sx})` or `D = {z, v₁} ∪ (S \ {sx, s₀})`.
* `S5_k5_nobig_allbad6_sx` : `Δ = 6` and `sx` is covered.
    uses `D = {z, v₁} ∪ (S \ {sx})`, `Uncov = ∅`.

The remaining socket `S5_k5_sock_nobig_allbad6_red` captures exactly what is left:
`Δ ≤ 6`, `(Δ = 6 ⇒ some fiber has size 4)`, and no bad singleton has `sx` covered.
`S5_k5_nobig_allbad6_of_red` derives the old socket from it.
-/

set_option maxHeartbeats 2000000

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `sx` of some bad singleton `v₁` (a `z`-adjacent, non-full singleton) is *covered*:
`∃ d ∈ {z, v₁} ∪ (S \ {sx}), G.Adj d sx`. -/
def S5_k5_sxCovered (G : SimpleGraph V) (z : V) (S : Finset V)
    (fib : Fin 6 → Finset V) : Prop :=
  ∃ (j₁ : Fin 6) (v₁ sx : V),
    (fib j₁).card = 1 ∧ v₁ ∈ fib j₁ ∧ G.Adj z v₁ ∧
    ¬ (∀ s ∈ S, G.Adj v₁ s) ∧ sx ∈ S ∧ ¬ G.Adj v₁ sx ∧
    ∃ d ∈ insert z (insert v₁ (S.erase sx)), G.Adj d sx

/-- `Δ = 6` and every fiber has size `≤ 3` closes `allbad` with `D = {z, v₁} ∪ (S \ {sx, s₀})`. -/
theorem S5_k5_nobig_allbad6_fib3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (Δ : ℕ) (hn : Fintype.card V = 10 + Δ)
    (hLs : Ls G < 10) (S : Finset V) (hScard : S.card = 5)
    (fib : Fin 6 → Finset V)
    (hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S))
    (hpart : ∀ (v : V), v = z ∨ v ∈ S ∨ ∃ i, v ∈ fib i)
    (hdegS_lb : ∀ (i : Fin 6), ∀ v ∈ fib i, 5 - (fib i).card ≤ (G.neighborFinset v ∩ S).card ∧ (¬G.Adj z v → 6 - (fib i).card ≤ (G.neighborFinset v ∩ S).card))
    (hzw_pos : ∃ j : Fin 6, (fib j).card = 1 ∧ ∃ w ∈ fib j, G.Adj z w)
    (hnohub : ¬ ∃ j₁ : Fin 6, (fib j₁).card = 1 ∧ ∃ w₁ ∈ fib j₁,
        (∀ s ∈ S, G.Adj w₁ s) ∧ G.Adj z w₁)
    (hΔ6eq : Δ = 6)
    (hfib3 : ∀ (i : Fin 6), (fib i).card ≤ 3) :
    False := by
  obtain ⟨j₁, hj₁_1, v₁, hv₁, hv₁z⟩ := hzw_pos
  have hnotfull : ¬ (∀ s ∈ S, G.Adj v₁ s) :=
    fun hall => hnohub ⟨j₁, hj₁_1, v₁, hv₁, hall, hv₁z⟩
  have hv₁_bi : v₁ ∈ (Finset.univ : Finset (Fin 6)).biUnion fib :=
    Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ j₁, hv₁⟩
  have hv₁_notin : v₁ ∉ insert z S := (Finset.disjoint_left.mp hdisj_zS hv₁_bi)
  obtain ⟨sx, hsxS, hsx_nv⟩ : ∃ sx ∈ S, ¬ G.Adj v₁ sx := by
    by_contra h; push Not at h; exact hnotfull h
  have hNint_sub : G.neighborFinset v₁ ∩ S ⊆ S.erase sx := fun x hx =>
    mem_erase.mpr ⟨fun h => hsx_nv (h ▸ (G.mem_neighborFinset v₁ x).mp (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
  have hlow : 4 ≤ (G.neighborFinset v₁ ∩ S).card := by
    have := (hdegS_lb j₁ v₁ hv₁).1; rw [hj₁_1] at this; omega
  have hSse_card : (S.erase sx).card = 4 := by rw [card_erase_of_mem hsxS, hScard]
  have hcard_le : (G.neighborFinset v₁ ∩ S).card ≤ 4 := by
    have := card_le_card hNint_sub; rw [hSse_card] at this; exact this
  have hcard_eq : (G.neighborFinset v₁ ∩ S).card = 4 := le_antisymm hcard_le hlow
  have hNint_eq : G.neighborFinset v₁ ∩ S = S.erase sx :=
    eq_of_subset_of_card_le hNint_sub (by rw [hcard_eq, hSse_card])
  have hv₁_erase : ∀ s ∈ S.erase sx, G.Adj v₁ s := fun s hs => by
    have hmem : s ∈ G.neighborFinset v₁ ∩ S := hNint_eq ▸ hs
    exact (G.mem_neighborFinset v₁ s).mp (mem_inter.mp hmem).1
  obtain ⟨s₀, hs₀⟩ : (S.erase sx).Nonempty := by
    rw [← Finset.card_pos, hSse_card]; norm_num
  let S'' : Finset V := (S.erase sx).erase s₀
  have hS''_sub : S'' ⊆ S.erase sx := fun s hs => (mem_erase.mp hs).2
  have hS''_card : S''.card = 3 := by
    dsimp only [S'']; rw [card_erase_of_mem hs₀, hSse_card]
  have hSdiff_sub : S \ S'' ⊆ {sx, s₀} := by
    intro s hs
    obtain ⟨hsS, hsnot⟩ := mem_sdiff.mp hs
    by_cases h1 : s = sx
    · exact mem_insert.mpr (Or.inl h1)
    · by_cases h2 : s = s₀
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr h2))
      · exact absurd (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hsS⟩⟩) hsnot
  have hSdiff_card : (S \ S'').card ≤ 2 := by
    have h1 := card_le_card hSdiff_sub
    have h2 : ({sx, s₀} : Finset V).card ≤ 2 := by
      have := card_insert_le sx ({s₀} : Finset V); rw [card_singleton] at this; omega
    omega
  let D : Finset V := insert z (insert v₁ S'')
  have hD_card : D.card ≤ 5 := by
    dsimp only [D]
    have h1 := card_insert_le z (insert v₁ S'')
    have h2 := card_insert_le v₁ S''
    have h3 : S''.card = 3 := hS''_card
    omega
  have hD0_conn : (G.induce ((insert v₁ S'' : Finset V) : Set V)).Connected :=
    connected_insert_star G v₁ S'' (fun u hu => hv₁_erase u (hS''_sub hu))
  have hD_conn : (G.induce (D : Set V)).Connected :=
    connected_insert_of_adj G (insert v₁ S'') hD0_conn z v₁ (mem_insert_self v₁ S'') hv₁z.symm
  have hDne : D.Nonempty :=
    ⟨v₁, by dsimp only [D]; exact mem_insert_of_mem (mem_insert_self v₁ S'')⟩
  let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
  have hUncov_sub : Uncov ⊆ {sx} := fun x hx => by
    have hxnotD : x ∉ D := (mem_sdiff.mp (mem_filter.mp hx).1).2
    have hxno : ∀ d ∈ D, ¬ G.Adj d x := (mem_filter.mp hx).2
    rcases hpart x with rfl | hxS | ⟨j, hxj⟩
    · exact absurd (mem_insert_self _ _) hxnotD
    · by_cases hxs : x = sx
      · rw [mem_singleton]; exact hxs
      · exfalso
        have hxer : x ∈ S.erase sx := mem_erase.mpr ⟨hxs, hxS⟩
        by_cases hxs0 : x = s₀
        · have hadj : G.Adj v₁ s₀ := hv₁_erase s₀ hs₀
          have hadj' : G.Adj v₁ x := by rw [hxs0]; exact hadj
          exact hxno v₁ (mem_insert_of_mem (mem_insert_self v₁ S'')) hadj'
        · have hxS'' : x ∈ S'' := mem_erase.mpr ⟨hxs0, hxer⟩
          exact absurd (mem_insert_of_mem (mem_insert_of_mem hxS'')) hxnotD
    · exfalso
      have hnz : ¬ G.Adj z x := fun h => hxno z (mem_insert_self _ _) h
      have hge : 6 - (fib j).card ≤ (G.neighborFinset x ∩ S).card := (hdegS_lb j x hxj).2 hnz
      have hbj : (fib j).card ≤ 3 := hfib3 j
      have hNge : 3 ≤ (G.neighborFinset x ∩ S).card := by omega
      have hex_s : ∃ s ∈ S'', G.Adj s x := by
        by_contra hnoS''
        push Not at hnoS''
        have hsub : G.neighborFinset x ∩ S ⊆ S \ S'' := by
          intro s hs
          have hsS : s ∈ S := (mem_inter.mp hs).2
          exact mem_sdiff.mpr ⟨hsS, fun hs'' =>
            hnoS'' s hs'' ((G.mem_neighborFinset x s).mp (mem_inter.mp hs).1).symm⟩
        have hcl := card_le_card hsub
        omega
      obtain ⟨s, hsS'', hsadj⟩ := hex_s
      exact hxno s (mem_insert_of_mem (mem_insert_of_mem hsS'')) hsadj
  have hUncov_le : Uncov.card ≤ 1 := (card_le_card hUncov_sub).trans (by rw [card_singleton])
  have habs := cds_absorption G hConn D hDne hD_conn
  have hV : Fintype.card V = 16 := by omega
  have hge10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
  have hge10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast hge10
  have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
  linarith

/-- `Δ = 6` and `sx` covered closes `allbad` with `D = {z, v₁} ∪ (S \ {sx})`, `Uncov = ∅`. -/
theorem S5_k5_nobig_allbad6_sx (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (Δ : ℕ) (hn : Fintype.card V = 10 + Δ)
    (hLs : Ls G < 10) (S : Finset V) (hScard : S.card = 5)
    (fib : Fin 6 → Finset V)
    (hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S))
    (hpart : ∀ (v : V), v = z ∨ v ∈ S ∨ ∃ i, v ∈ fib i)
    (hdegS_lb : ∀ (i : Fin 6), ∀ v ∈ fib i, 5 - (fib i).card ≤ (G.neighborFinset v ∩ S).card ∧ (¬G.Adj z v → 6 - (fib i).card ≤ (G.neighborFinset v ∩ S).card))
    (hbig : ∀ (i : Fin 6), (fib i).card ≤ 4)
    (hΔ6eq : Δ = 6)
    (hcov : S5_k5_sxCovered G z S fib) :
    False := by
  obtain ⟨j₁, v₁, sx, hj₁, hv₁, hv₁z, hnotfull, hsxS, hsx_nv, d, hdD6, hdsx⟩ := hcov
  have hv₁_bi : v₁ ∈ (Finset.univ : Finset (Fin 6)).biUnion fib :=
    Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ j₁, hv₁⟩
  have hNint_sub : G.neighborFinset v₁ ∩ S ⊆ S.erase sx := fun x hx =>
    mem_erase.mpr ⟨fun h => hsx_nv (h ▸ (G.mem_neighborFinset v₁ x).mp (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
  have hlow : 4 ≤ (G.neighborFinset v₁ ∩ S).card := by
    have := (hdegS_lb j₁ v₁ hv₁).1; rw [hj₁] at this; omega
  have hSse_card : (S.erase sx).card = 4 := by rw [card_erase_of_mem hsxS, hScard]
  have hcard_le : (G.neighborFinset v₁ ∩ S).card ≤ 4 := by
    have := card_le_card hNint_sub; rw [hSse_card] at this; exact this
  have hcard_eq : (G.neighborFinset v₁ ∩ S).card = 4 := le_antisymm hcard_le hlow
  have hNint_eq : G.neighborFinset v₁ ∩ S = S.erase sx :=
    eq_of_subset_of_card_le hNint_sub (by rw [hcard_eq, hSse_card])
  have hv₁_erase : ∀ s ∈ S.erase sx, G.Adj v₁ s := fun s hs => by
    have hmem : s ∈ G.neighborFinset v₁ ∩ S := hNint_eq ▸ hs
    exact (G.mem_neighborFinset v₁ s).mp (mem_inter.mp hmem).1
  let D : Finset V := insert z (insert v₁ (S.erase sx))
  have hD_card : D.card ≤ 6 := by
    dsimp only [D]
    have h1 := card_insert_le z (insert v₁ (S.erase sx))
    have h2 := card_insert_le v₁ (S.erase sx)
    omega
  have hD0_conn : (G.induce ((insert v₁ (S.erase sx) : Finset V) : Set V)).Connected :=
    connected_insert_star G v₁ (S.erase sx) (fun u hu => hv₁_erase u hu)
  have hD_conn : (G.induce (D : Set V)).Connected :=
    connected_insert_of_adj G (insert v₁ (S.erase sx)) hD0_conn z v₁
      (mem_insert_self v₁ (S.erase sx)) hv₁z.symm
  have hDne : D.Nonempty :=
    ⟨v₁, by dsimp only [D]; exact mem_insert_of_mem (mem_insert_self v₁ (S.erase sx))⟩
  let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
  have hUncov_sub : Uncov ⊆ {sx} := fun x hx => by
    have hxnotD : x ∉ D := (mem_sdiff.mp (mem_filter.mp hx).1).2
    have hxno : ∀ d ∈ D, ¬ G.Adj d x := (mem_filter.mp hx).2
    rcases hpart x with rfl | hxS | ⟨j, hxj⟩
    · exact absurd (mem_insert_self _ _) hxnotD
    · by_cases hxs : x = sx
      · rw [mem_singleton]; exact hxs
      · exfalso
        have hxer : x ∈ S.erase sx := mem_erase.mpr ⟨hxs, hxS⟩
        exact absurd (mem_insert_of_mem (mem_insert_of_mem hxer)) hxnotD
    · exfalso
      have hnz : ¬ G.Adj z x := fun h => hxno z (mem_insert_self _ _) h
      have hge : 6 - (fib j).card ≤ (G.neighborFinset x ∩ S).card := (hdegS_lb j x hxj).2 hnz
      have hbj : (fib j).card ≤ 4 := hbig j
      have hNge : 2 ≤ (G.neighborFinset x ∩ S).card := by omega
      have hex_s : ∃ s ∈ S.erase sx, G.Adj s x := by
        by_contra hnoS
        push Not at hnoS
        have hsub : G.neighborFinset x ∩ S ⊆ {sx} := by
          intro s hs
          have hsS : s ∈ S := (mem_inter.mp hs).2
          by_cases hss : s = sx
          · rw [mem_singleton]; exact hss
          · exact absurd ((G.mem_neighborFinset x s).mp (mem_inter.mp hs).1).symm
              (hnoS s (mem_erase.mpr ⟨hss, hsS⟩))
        have hcl := (card_le_card hsub).trans (by rw [card_singleton])
        omega
      obtain ⟨s, hsS, hsadj⟩ := hex_s
      exact hxno s (mem_insert_of_mem (mem_insert_of_mem hsS)) hsadj
  have hsx_notmem : sx ∉ Uncov := by
    intro hmem
    exact (mem_filter.mp hmem).2 d hdD6 hdsx
  have hUncov_empty : Uncov = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h1 := hUncov_sub hx
    rw [mem_singleton] at h1
    exact hsx_notmem (h1 ▸ hx)
  have habs := cds_absorption G hConn D hDne hD_conn
  have hV : Fintype.card V = 16 := by omega
  have hUncov0 : Uncov.card = 0 := by rw [hUncov_empty, card_empty]
  have hge10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
  have hge10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast hge10
  have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
  linarith

/-- `Δ = 5`, every fiber `≤ 3`, and `sx` covered closes `allbad`. -/
theorem S5_k5_nobig_allbad5_sxfib3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (Δ : ℕ) (hn : Fintype.card V = 10 + Δ)
    (hLs : Ls G < 10) (S : Finset V) (hScard : S.card = 5)
    (fib : Fin 6 → Finset V)
    (hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S))
    (hpart : ∀ (v : V), v = z ∨ v ∈ S ∨ ∃ i, v ∈ fib i)
    (hdegS_lb : ∀ (i : Fin 6), ∀ v ∈ fib i, 5 - (fib i).card ≤ (G.neighborFinset v ∩ S).card ∧ (¬G.Adj z v → 6 - (fib i).card ≤ (G.neighborFinset v ∩ S).card))
    (hΔ5eq : Δ = 5)
    (hfib3 : ∀ (i : Fin 6), (fib i).card ≤ 3)
    (hcov : S5_k5_sxCovered G z S fib) :
    False := by
  obtain ⟨j₁, v₁, sx, hj₁, hv₁, hv₁z, hnotfull, hsxS, hsx_nv, d, hdD6, hdsx⟩ := hcov
  have hv₁_bi : v₁ ∈ (Finset.univ : Finset (Fin 6)).biUnion fib :=
    Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ j₁, hv₁⟩
  have hNint_sub : G.neighborFinset v₁ ∩ S ⊆ S.erase sx := fun x hx =>
    mem_erase.mpr ⟨fun h => hsx_nv (h ▸ (G.mem_neighborFinset v₁ x).mp (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
  have hlow : 4 ≤ (G.neighborFinset v₁ ∩ S).card := by
    have := (hdegS_lb j₁ v₁ hv₁).1; rw [hj₁] at this; omega
  have hSse_card : (S.erase sx).card = 4 := by rw [card_erase_of_mem hsxS, hScard]
  have hcard_le : (G.neighborFinset v₁ ∩ S).card ≤ 4 := by
    have := card_le_card hNint_sub; rw [hSse_card] at this; exact this
  have hcard_eq : (G.neighborFinset v₁ ∩ S).card = 4 := le_antisymm hcard_le hlow
  have hNint_eq : G.neighborFinset v₁ ∩ S = S.erase sx :=
    eq_of_subset_of_card_le hNint_sub (by rw [hcard_eq, hSse_card])
  have hv₁_erase : ∀ s ∈ S.erase sx, G.Adj v₁ s := fun s hs => by
    have hmem : s ∈ G.neighborFinset v₁ ∩ S := hNint_eq ▸ hs
    exact (G.mem_neighborFinset v₁ s).mp (mem_inter.mp hmem).1
  -- A connected dominating set `D` with `|D| ≤ 5` yields the contradiction.
  have key : ∀ (D : Finset V),
      D.Nonempty → D.card ≤ 5 → (G.induce (D : Set V)).Connected →
      (∀ v : V, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) → False := by
    intro D hDne hDc hDconn hDdom
    let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
    have hR : R = ∅ := by
      rw [← Finset.subset_empty]
      intro x hx
      have hxnotD : x ∉ D := (mem_sdiff.mp (mem_filter.mp hx).1).2
      have hxno : ∀ u ∈ D, ¬ G.Adj u x := (mem_filter.mp hx).2
      rcases hDdom x with h | ⟨dd, hdd, hddx⟩
      · exact absurd h hxnotD
      · exact absurd hddx (hxno dd hdd)
    have hRcard : R.card = 0 := by rw [hR, card_empty]
    have habs := cds_absorption G hConn D hDne hDconn
    have hV : Fintype.card V = 15 := by omega
    have hge10 : 10 ≤ Fintype.card V - D.card - R.card := by omega
    have hge10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) := by exact_mod_cast hge10
    have habs' : ((Fintype.card V - D.card - R.card : ℕ) : ℝ) ≤ Ls G := by simpa [R] using habs
    linarith
  rcases mem_insert.mp hdD6 with hdz | hd'
  · -- `d = z`, so `z ~ sx`
    have hzsx : G.Adj z sx := hdz ▸ hdsx
    obtain ⟨s₀, hs₀⟩ : (S.erase sx).Nonempty := by
      rw [← Finset.card_pos, hSse_card]; norm_num
    let S'' : Finset V := (S.erase sx).erase s₀
    have hS''_sub : S'' ⊆ S.erase sx := fun s hs => (mem_erase.mp hs).2
    have hS''_card : S''.card = 3 := by
      dsimp only [S'']; rw [card_erase_of_mem hs₀, hSse_card]
    have hSdiff_sub : S \ S'' ⊆ {sx, s₀} := by
      intro s hs
      obtain ⟨hsS, hsnot⟩ := mem_sdiff.mp hs
      by_cases h1 : s = sx
      · exact mem_insert.mpr (Or.inl h1)
      · by_cases h2 : s = s₀
        · exact mem_insert.mpr (Or.inr (mem_singleton.mpr h2))
        · exact absurd (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hsS⟩⟩) hsnot
    have hSdiff_card : (S \ S'').card ≤ 2 := by
      have h1 := card_le_card hSdiff_sub
      have h2 : ({sx, s₀} : Finset V).card ≤ 2 := by
        have := card_insert_le sx ({s₀} : Finset V); rw [card_singleton] at this; omega
      omega
    let D : Finset V := insert z (insert v₁ S'')
    refine key D ⟨v₁, ?_⟩ ?_ ?_ ?_
    · dsimp only [D]; exact mem_insert_of_mem (mem_insert_self v₁ S'')
    · dsimp only [D]
      have h1 := card_insert_le z (insert v₁ S'')
      have h2 := card_insert_le v₁ S''
      have h3 : S''.card = 3 := hS''_card
      omega
    · have hD0 : (G.induce ((insert v₁ S'' : Finset V) : Set V)).Connected :=
        connected_insert_star G v₁ S'' (fun u hu => hv₁_erase u (hS''_sub hu))
      exact connected_insert_of_adj G (insert v₁ S'') hD0 z v₁ (mem_insert_self v₁ S'') hv₁z.symm
    · intro v
      rcases hpart v with rfl | hvS | ⟨j, hvj⟩
      · exact Or.inl (mem_insert_self _ _)
      · by_cases hvsx : v = sx
        · right
          refine ⟨z, mem_insert_self _ _, ?_⟩
          rw [hvsx]; exact hzsx
        · by_cases hvs0 : v = s₀
          · right
            refine ⟨v₁, mem_insert_of_mem (mem_insert_self v₁ S''), ?_⟩
            have h1 : G.Adj v₁ s₀ := hv₁_erase s₀ hs₀
            rw [hvs0]; exact h1
          · left
            have hvS'' : v ∈ S'' := mem_erase.mpr ⟨hvs0, mem_erase.mpr ⟨hvsx, hvS⟩⟩
            exact mem_insert_of_mem (mem_insert_of_mem hvS'')
      · by_cases hveq : v = v₁
        · left; rw [hveq]; exact mem_insert_of_mem (mem_insert_self v₁ S'')
        · by_cases hvz : G.Adj z v
          · right
            exact ⟨z, mem_insert_self _ _, hvz⟩
          · right
            have hge := (hdegS_lb j v hvj).2 hvz
            have hbj : (fib j).card ≤ 3 := hfib3 j
            have hNge : 3 ≤ (G.neighborFinset v ∩ S).card := by omega
            have hex_s : ∃ s ∈ S'', G.Adj s v := by
              by_contra hnoS''
              push Not at hnoS''
              have hsub : G.neighborFinset v ∩ S ⊆ S \ S'' := by
                intro s hs
                have hsS : s ∈ S := (mem_inter.mp hs).2
                exact mem_sdiff.mpr ⟨hsS, fun hs'' =>
                  hnoS'' s hs'' ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm⟩
              have hcl := card_le_card hsub
              omega
            obtain ⟨s, hsS'', hsadj⟩ := hex_s
            exact ⟨s, mem_insert_of_mem (mem_insert_of_mem hsS''), hsadj⟩
  · rcases mem_insert.mp hd' with hdv | hdS'
    · exact absurd (hdv ▸ hdsx) hsx_nv
    · -- `d ∈ S \ {sx}`; use `D = {v₁} ∪ (S \ {sx})`
      let D : Finset V := insert v₁ (S.erase sx)
      refine key D ⟨v₁, mem_insert_self v₁ (S.erase sx)⟩ ?_ ?_ ?_
      · dsimp only [D]
        have h1 := card_insert_le v₁ (S.erase sx)
        omega
      · exact connected_insert_star G v₁ (S.erase sx) hv₁_erase
      · intro v
        rcases hpart v with rfl | hvS | ⟨j, hvj⟩
        · right
          exact ⟨v₁, mem_insert_self v₁ (S.erase sx), hv₁z.symm⟩
        · by_cases hvsx : v = sx
          · right
            refine ⟨d, mem_insert_of_mem hdS', ?_⟩
            rw [hvsx]; exact hdsx
          · left
            exact mem_insert_of_mem (mem_erase.mpr ⟨hvsx, hvS⟩)
        · by_cases hveq : v = v₁
          · left; rw [hveq]; exact mem_insert_self v₁ (S.erase sx)
          · right
            have hge := (hdegS_lb j v hvj).1
            have hbj : (fib j).card ≤ 3 := hfib3 j
            have hNge : 2 ≤ (G.neighborFinset v ∩ S).card := by omega
            have hex_s : ∃ s ∈ S.erase sx, G.Adj s v := by
              by_contra hnoS
              push Not at hnoS
              have hsub : G.neighborFinset v ∩ S ⊆ {sx} := by
                intro s hs
                have hsS : s ∈ S := (mem_inter.mp hs).2
                by_cases hss : s = sx
                · rw [mem_singleton]; exact hss
                · exact absurd ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm
                    (hnoS s (mem_erase.mpr ⟨hss, hsS⟩))
              have hcl := (card_le_card hsub).trans (by rw [card_singleton])
              omega
            obtain ⟨s, hsS, hsadj⟩ := hex_s
            exact ⟨s, mem_insert_of_mem hsS, hsadj⟩

/-- Residual `allbad6` socket after the three closures:
`Δ ≤ 6`, `(Δ = 6 ⇒ some fiber has size 4)`, and no bad singleton has `sx` covered. -/
def S5_k5_sock_nobig_allbad6_red (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (Δ : ℕ) (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7)
    (hn : Fintype.card V = 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    Prop :=
  ∀
    (hΔ7' : Δ ≤ 7)
    (fib : Fin 6 → Finset V)
    (hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 6)) fib)
    (hunion_eq : Finset.univ.biUnion fib ∪ insert z S = Finset.univ)
    (hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S))
    (hsum_fib : ∑ i, (fib i).card = 4 + Δ)
    (hpart : ∀ (v : V), v = z ∨ v ∈ S ∨ ∃ i, v ∈ fib i)
    (hfib_pos : ∀ (i : Fin 6), 1 ≤ (fib i).card)
    (hdegS_lb : ∀ (i : Fin 6), ∀ v ∈ fib i, 5 - (fib i).card ≤ (G.neighborFinset v ∩ S).card ∧ (¬G.Adj z v → 6 - (fib i).card ≤ (G.neighborFinset v ∩ S).card))
    (hfull_of_S5 : ∀ (v : V), (G.neighborFinset v ∩ S).card = 5 → ∀ s ∈ S, G.Adj v s)
    (hS_sub_cov : ∀ S' ⊆ S, ∀ (v : V), 6 ≤ S'.card + (G.neighborFinset v ∩ S).card → ∃ s ∈ S', G.Adj s v)
    (hbig : ∀ (i : Fin 6), (fib i).card ≤ 4)
    (hzw_pos : ∃ j : Fin 6, (fib j).card = 1 ∧ ∃ w ∈ fib j, G.Adj z w)
    (hnohub : ¬ ∃ j₁ : Fin 6, (fib j₁).card = 1 ∧ ∃ w₁ ∈ fib j₁,
        (∀ s ∈ S, G.Adj w₁ s) ∧ G.Adj z w₁)
    (hΔ6 : Δ ≤ 6)
    (hnot1 : ¬ (Δ = 6 ∧ ∀ i : Fin 6, (fib i).card ≤ 3))
    (hnot2 : ¬ (Δ = 5 ∧ (∀ i : Fin 6, (fib i).card ≤ 3) ∧ S5_k5_sxCovered G z S fib))
    (hnot3 : ¬ (Δ = 6 ∧ S5_k5_sxCovered G z S fib))
  , False

/-- The original socket `S5_k5_sock_nobig_allbad6` follows from the reduced socket. -/
theorem S5_k5_nobig_allbad6_of_red (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (Δ : ℕ) (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7)
    (hn : Fintype.card V = 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    S5_k5_sock_nobig_allbad6_red G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno →
    S5_k5_sock_nobig_allbad6 G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno := by
  intro hred hΔ7' fib hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb
    hfull_of_S5 hS_sub_cov hbig hzw_pos hnohub hΔ6
  by_cases h6 : Δ = 6
  · by_cases h3 : ∀ i : Fin 6, (fib i).card ≤ 3
    · exact S5_k5_nobig_allbad6_fib3 G hConn z Δ hn hLs S hScard fib hdisj_zS hpart
        hdegS_lb hzw_pos hnohub h6 h3
    · by_cases hsc : S5_k5_sxCovered G z S fib
      · exact S5_k5_nobig_allbad6_sx G hConn z Δ hn hLs S hScard fib hdisj_zS hpart
          hdegS_lb hbig h6 hsc
      · exact hred hΔ7' fib hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb
          hfull_of_S5 hS_sub_cov hbig hzw_pos hnohub hΔ6
          (fun h => h3 h.2) (fun h => by omega) (fun h => hsc h.2)
  · by_cases h5 : Δ = 5
    · by_cases h3 : ∀ i : Fin 6, (fib i).card ≤ 3
      · by_cases hsc : S5_k5_sxCovered G z S fib
        · exact S5_k5_nobig_allbad5_sxfib3 G hConn z Δ hn hLs S hScard fib hdisj_zS hpart
            hdegS_lb h5 h3 hsc
        · exact hred hΔ7' fib hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb
            hfull_of_S5 hS_sub_cov hbig hzw_pos hnohub hΔ6
            (fun h => h6 h.1) (fun h => hsc h.2.2) (fun h => h6 h.1)
      · exact hred hΔ7' fib hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb
          hfull_of_S5 hS_sub_cov hbig hzw_pos hnohub hΔ6
          (fun h => h6 h.1) (fun h => h3 h.2.1) (fun h => h6 h.1)
    · exact hred hΔ7' fib hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb
        hfull_of_S5 hS_sub_cov hbig hzw_pos hnohub hΔ6
        (fun h => h6 h.1) (fun h => h5 h.1) (fun h => h6 h.1)

end WOWII190
