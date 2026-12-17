import WOWII190.DelZ_SmallDelta_K1

/-!
# Chvátal–Erdős (path form) — `s = 3, n = 8, δ ≥ 3` engine (0 sorry / 0 axiom)

Delivered here:
  1. `PathVec.take` / `PathVec.drop` — prefix / suffix combinators.
  2. `traceable_of_pathVec_card` — a `PathVec` covering all vertices gives traceability.
  3. `s3_n8_branch2_traceable` — bipartite-Ore branch.
  4. `s3_n8_of_indep4` — the full `n = 8, δ ≥ 3` engine (bipartite-Ore + pigeonhole 2-CDS).

`chvatal_erdos_traceable` (the longest-path `α ≥ κ + 2` dichotomy) is assembled in a
separate pass: its two non-trivial independent-set edges need a C-walk splice
(`P.f (i+1) ≁ P.f (j+1)` and `P.f (i+1) ∉ N(C)`), which requires `Walk.toPath` →
`PathVec` lifting; `P.f 0 ≁ P.f (i+1)` is already handled below by the same
`take/reverse/drop/appendEdge/consHead` pattern used in `h0j`-style splices.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. Prefix / suffix combinators -/

def PathVec.take {G : SimpleGraph V} {n : ℕ} (P : PathVec G n) (k : ℕ) (hk : k ≤ n) :
    PathVec G k where
  f i := P.f ⟨i.1, by omega⟩
  inj i j h := Fin.ext (by have := congrArg Fin.val (P.inj h); dsimp only at this; exact this)
  adj i := by
    have h := P.adj ⟨i.1, by omega⟩
    convert h using 2 <;> exact Fin.ext (by simp)

def PathVec.drop {G : SimpleGraph V} {n : ℕ} (P : PathVec G n) (k : ℕ) (hk : k ≤ n) :
    PathVec G (n - k) where
  f i := P.f ⟨k + i.1, by omega⟩
  inj i j h := Fin.ext (by have := congrArg Fin.val (P.inj h); dsimp only at this; omega)
  adj i := by
    have hi0 : i.1 < n - k := by have h := i.2; omega
    have hlt : k + i.1 < n := by
      have h1 := Nat.add_lt_add_left hi0 k
      rwa [Nat.add_sub_of_le hk] at h1
    have h := P.adj ⟨k + i.1, hlt⟩
    convert h using 2 <;> exact Fin.ext (by simp [Nat.add_assoc])

/-! ## 2. The `s = 3, n = 8, δ ≥ 3` core -/

/-- A `PathVec` covering all vertices gives a traceable graph. -/
lemma traceable_of_pathVec_card (G : SimpleGraph V) {k : ℕ}
    (P : PathVec G k) (hk : k + 1 = Fintype.card V) : IsTraceable G :=
  ⟨P.f 0, P.f (Fin.last k), PathVec.toWalkAux k P.f P.adj,
    PathVec.isHamiltonian_of_card_eq P hk⟩

/-- **Bipartite-Ore branch.**  With `|V| = 8`, `δ ≥ 3`, an independent set `I` of size
4, `J = V ∖ I`, and every `J`-vertex having at least 2 neighbours in `I`, the graph is
traceable. -/
theorem s3_n8_branch2_traceable (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 8) (hmin : ∀ v : V, 3 ≤ G.degree v)
    (I J : Finset V) (hdisj : Disjoint I J) (hV : Finset.univ = I ∪ J)
    (hIcard : I.card = 4) (hJcard : J.card = 4)
    (hInd : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y)
    (hdI : ∀ x ∈ J, 2 ≤ (G.neighborFinset x ∩ I).card) :
    IsTraceable G := by
  classical
  have hore : ∀ x ∈ I, ∀ y ∈ J, ¬ G.Adj x y →
      4 + 1 ≤ (G.neighborFinset x ∩ J).card + (G.neighborFinset y ∩ I).card := by
    intro x hx y hy hna
    have hxJ : 3 ≤ (G.neighborFinset x ∩ J).card := by
      have hdeg : 3 ≤ G.degree x := hmin x
      rw [← G.card_neighborFinset_eq_degree] at hdeg
      have hsub : G.neighborFinset x ⊆ J := by
        intro u hu
        have huV : u ∈ Finset.univ := Finset.mem_univ u
        have huIJ : u ∈ I ∪ J := by rw [← hV]; exact huV
        rcases Finset.mem_union.mp huIJ with huI | huJ
        · exact absurd ((G.mem_neighborFinset x u).mp hu) (hInd x hx u huI ((G.mem_neighborFinset x u).mp hu).ne)
        · exact huJ
      have heq : G.neighborFinset x ∩ J = G.neighborFinset x := by
        ext u; exact ⟨fun h => (Finset.mem_inter.mp h).1, fun h => Finset.mem_inter.mpr ⟨h, hsub h⟩⟩
      rw [heq, G.card_neighborFinset_eq_degree]
      exact hdeg
    have hyI : 2 ≤ (G.neighborFinset y ∩ I).card := hdI y hy
    omega
  obtain ⟨fx, fy, hfx_inj, hfy_inj, hfx_I, hfy_J, hs1, hs2⟩ :=
    bipartite_hamCycle_of_ore G I J hdisj (k := 4) (by omega) hIcard hJcard hore
  obtain ⟨P, _hP0, _hPl, _hPSW⟩ :=
    bipartiteCycle_path_xy G I J hdisj (by omega) fx fy hfx_inj hfy_inj hfx_I hfy_J
      hs1 hs2 ⟨0, by omega⟩
  refine traceable_of_pathVec_card G P ?_
  simpa [hcard]

/-- **`s3_n8_of_indep4`** — the full `n = 8, δ ≥ 3` engine. -/
theorem s3_n8_of_indep4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 8) (hmin : ∀ v : V, 3 ≤ G.degree v)
    (I : Finset V) (hIcard : I.card = 4)
    (hInd : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
  classical
  let J : Finset V := Finset.univ \ I
  have hJcard : J.card = 4 := by
    dsimp [J]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ I)]
    simpa [Finset.card_univ, hcard, hIcard]
  have hV : Finset.univ = I ∪ J := by
    dsimp [J]; ext v; simp [Finset.mem_sdiff, and_comm]
  have hdisj : Disjoint I J := by
    rw [Finset.disjoint_left]; intro x hxI hxJ
    exact (Finset.mem_sdiff.mp hxJ).2 hxI
  by_cases hcase2 : ∀ x ∈ J, 2 ≤ (G.neighborFinset x ∩ I).card
  · exact Or.inl (s3_n8_branch2_traceable G hcard hmin I J hdisj hV hIcard hJcard hInd hcase2)
  · push_neg at hcase2
    obtain ⟨x₀, hx₀J, hx₀lt⟩ := hcase2
    have hx₀deg : (G.neighborFinset x₀ ∩ I).card ≤ 1 := by omega
    -- Step 1: A := N(x₀) ∩ (J.erase x₀) has |A| ≥ 2
    let A : Finset V := G.neighborFinset x₀ ∩ (J.erase x₀)
    have hA : 2 ≤ A.card := by
      have hdeg : 3 ≤ G.degree x₀ := hmin x₀
      have hNsplit : G.neighborFinset x₀ =
          (G.neighborFinset x₀ ∩ I) ∪ (G.neighborFinset x₀ ∩ (J.erase x₀)) := by
        ext u; constructor
        · intro hu
          have huV : u ∈ Finset.univ := Finset.mem_univ u
          have huIJ : u ∈ I ∪ J := by rw [← hV]; exact huV
          rcases Finset.mem_union.mp huIJ with huI | huJ
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, huI⟩)
          · have hune : u ≠ x₀ := by
              intro hux
              exact G.loopless.irrefl x₀ (by simpa [hux] using (G.mem_neighborFinset x₀ u).mp hu)
            exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, Finset.mem_erase.mpr ⟨hune, huJ⟩⟩)
        · intro hu
          rcases Finset.mem_union.mp hu with h | h
          · exact (Finset.mem_inter.mp h).1
          · exact (Finset.mem_inter.mp h).1
      have hdisj3 : Disjoint (G.neighborFinset x₀ ∩ I) (G.neighborFinset x₀ ∩ (J.erase x₀)) := by
        rw [Finset.disjoint_left]; intro u hu1 hu2
        exact (Finset.disjoint_left.mp hdisj) (Finset.mem_inter.mp hu1).2
          ((Finset.mem_erase.mp (Finset.mem_inter.mp hu2).2).2)
      have hcardN : (G.neighborFinset x₀).card =
          (G.neighborFinset x₀ ∩ I).card + (G.neighborFinset x₀ ∩ (J.erase x₀)).card := by
        have hsc := congrArg Finset.card hNsplit
        rw [Finset.card_union_of_disjoint hdisj3] at hsc
        exact hsc
      rw [← G.card_neighborFinset_eq_degree, hcardN] at hdeg
      dsimp [A]
      omega
    -- Step 2: I₀ := I \ N(x₀) has |I₀| ≥ 3 and every w ∈ I₀ is adjacent to all of J.erase x₀
    let I₀ : Finset V := I \ G.neighborFinset x₀
    have hI₀ : 3 ≤ I₀.card := by
      dsimp [I₀]
      rw [Finset.card_sdiff]
      have hle : (I ∩ G.neighborFinset x₀).card ≤ 1 := by
        simpa [Finset.inter_comm] using hx₀deg
      rw [hIcard]
      omega
    have hI₀_full : ∀ w ∈ I₀, ∀ x ∈ J.erase x₀, G.Adj w x := by
      intro w hw x hx
      have hwI : w ∈ I := (Finset.mem_sdiff.mp hw).1
      have hw_nx₀ : ¬ G.Adj w x₀ := by
        intro hwx
        exact (Finset.mem_sdiff.mp hw).2 ((G.mem_neighborFinset x₀ w).mpr hwx.symm)
      have hwdeg : 3 ≤ G.degree w := hmin w
      rw [← G.card_neighborFinset_eq_degree] at hwdeg
      have hsub : G.neighborFinset w ⊆ J.erase x₀ := by
        intro u hu
        have huV : u ∈ Finset.univ := Finset.mem_univ u
        have huIJ : u ∈ I ∪ J := by rw [← hV]; exact huV
        rcases Finset.mem_union.mp huIJ with huI | huJ
        · exact absurd ((G.mem_neighborFinset w u).mp hu) (hInd w hwI u huI ((G.mem_neighborFinset w u).mp hu).ne)
        · have hune : u ≠ x₀ := by
            intro hux; exact hw_nx₀ (by simpa [hux] using (G.mem_neighborFinset w u).mp hu)
          exact Finset.mem_erase.mpr ⟨hune, huJ⟩
      have hJ0 : (J.erase x₀).card = 3 := by
        rw [Finset.card_erase_of_mem hx₀J, hJcard]
      have hcardeq : (G.neighborFinset w).card = (J.erase x₀).card := by
        have hle : (G.neighborFinset w).card ≤ (J.erase x₀).card := Finset.card_le_card hsub
        rw [hJ0] at hle
        omega
      have hN_eq : G.neighborFinset w = J.erase x₀ :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hcardeq])
      exact (G.mem_neighborFinset w x).mp (by rw [hN_eq]; exact hx)
    -- Step 3: find x₂ ∈ A with ∀ w ∈ I, G.Adj x₂ w
    obtain ⟨x₂, hx₂A, hx₂_all⟩ : ∃ x₂ ∈ A, ∀ w ∈ I, G.Adj x₂ w := by
      by_cases hI_all : I ⊆ I₀
      · obtain ⟨x₂, hx₂A⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        refine ⟨x₂, hx₂A, ?_⟩
        intro w hwI
        have hwI₀ : w ∈ I₀ := hI_all hwI
        have hx₂J : x₂ ∈ J.erase x₀ := (Finset.mem_inter.mp hx₂A).2
        exact (hI₀_full w hwI₀ x₂ hx₂J).symm
      · have hw₄ex : ∃ w₄ ∈ I, w₄ ∈ G.neighborFinset x₀ := by
          by_contra h
          push_neg at h
          have hIsub : I ⊆ I₀ := by
            intro w hwI
            dsimp [I₀]; exact Finset.mem_sdiff.mpr ⟨hwI, by intro hwN; exact h w hwI hwN⟩
          exact hI_all hIsub
        obtain ⟨w₄, hw₄I, hw₄N⟩ := hw₄ex
        let B : Finset V := G.neighborFinset w₄ ∩ (J.erase x₀)
        have hB : 2 ≤ B.card := by
          have hw₄deg : 3 ≤ G.degree w₄ := hmin w₄
          rw [← G.card_neighborFinset_eq_degree] at hw₄deg
          have hsubJ : G.neighborFinset w₄ ⊆ J := by
            intro u hu
            have huV : u ∈ Finset.univ := Finset.mem_univ u
            have huIJ : u ∈ I ∪ J := by rw [← hV]; exact huV
            rcases Finset.mem_union.mp huIJ with huI | huJ
            · exact absurd ((G.mem_neighborFinset w₄ u).mp hu) (hInd w₄ hw₄I u huI ((G.mem_neighborFinset w₄ u).mp hu).ne)
            · exact huJ
          have hNcard : (G.neighborFinset w₄).card =
              (G.neighborFinset w₄ ∩ (J.erase x₀)).card + 1 := by
            have hsplit : G.neighborFinset w₄ =
                insert x₀ (G.neighborFinset w₄ ∩ (J.erase x₀)) := by
              ext u; constructor
              · intro hu
                by_cases hux : u = x₀
                · rw [hux]; exact Finset.mem_insert_self x₀ _
                · exact Finset.mem_insert_of_mem
                    (Finset.mem_inter.mpr ⟨hu, Finset.mem_erase.mpr ⟨hux, hsubJ hu⟩⟩)
              · intro hu
                rcases Finset.mem_insert.mp hu with hu1 | hu2
                · rw [hu1]
                  exact (G.mem_neighborFinset w₄ x₀).mpr ((G.mem_neighborFinset x₀ w₄).mp hw₄N).symm
                · exact (Finset.mem_inter.mp hu2).1
            have hnot : x₀ ∉ G.neighborFinset w₄ ∩ (J.erase x₀) := by
              intro h; exact (Finset.mem_erase.mp (Finset.mem_inter.mp h).2).1 rfl
            have hsc := congrArg Finset.card hsplit
            rw [Finset.card_insert_of_notMem hnot] at hsc
            exact hsc
          rw [hNcard] at hw₄deg
          dsimp [B]
          omega
        have hA_sub : A ⊆ J.erase x₀ := by intro u hu; exact (Finset.mem_inter.mp hu).2
        have hB_sub : B ⊆ J.erase x₀ := by intro u hu; exact (Finset.mem_inter.mp hu).2
        have hJ0 : (J.erase x₀).card = 3 := by rw [Finset.card_erase_of_mem hx₀J, hJcard]
        have hAB_nonempty : (A ∩ B).Nonempty := by
          by_contra h
          have hdisjAB : Disjoint A B := by
            rw [Finset.disjoint_left]
            intro u huA huB
            exact h ⟨u, Finset.mem_inter.mpr ⟨huA, huB⟩⟩
          have hsubAB : A ∪ B ⊆ J.erase x₀ := Finset.union_subset hA_sub hB_sub
          have hle : A.card + B.card ≤ (J.erase x₀).card := by
            have := Finset.card_le_card hsubAB
            rwa [Finset.card_union_of_disjoint hdisjAB] at this
          rw [hJ0] at hle
          omega
        obtain ⟨x₂, hx₂AB⟩ := hAB_nonempty
        refine ⟨x₂, (Finset.mem_inter.mp hx₂AB).1, ?_⟩
        intro w hwI
        by_cases hww₄ : w = w₄
        · rw [hww₄]
          exact ((G.mem_neighborFinset w₄ x₂).mp
            (Finset.mem_inter.mp (Finset.mem_inter.mp hx₂AB).2).1).symm
        · have hwNx₀ : w ∉ G.neighborFinset x₀ := by
            intro hwN
            have hw₄IN : w₄ ∈ G.neighborFinset x₀ ∩ I := Finset.mem_inter.mpr ⟨hw₄N, hw₄I⟩
            have hwIN : w ∈ G.neighborFinset x₀ ∩ I := Finset.mem_inter.mpr ⟨hwN, hwI⟩
            have hw₄w : w₄ = w := Finset.card_le_one.mp hx₀deg w₄ hw₄IN w hwIN
            exact hww₄ hw₄w.symm
          have hwI₀ : w ∈ I₀ := Finset.mem_sdiff.mpr ⟨hwI, hwNx₀⟩
          have hx₂J : x₂ ∈ J.erase x₀ := hA_sub (Finset.mem_inter.mp hx₂AB).1
          exact (hI₀_full w hwI₀ x₂ hx₂J).symm
    -- Step 4: w₁ ∈ I₀, D = {x₂, w₁} is a 2-element CDS
    obtain ⟨w₁, hw₁I₀⟩ : I₀.Nonempty := by exact Finset.card_pos.mp (by omega : 0 < I₀.card)
    have hx₂J : x₂ ∈ J.erase x₀ := (Finset.mem_inter.mp hx₂A).2
    have hw₁x₂ : G.Adj w₁ x₂ := hI₀_full w₁ hw₁I₀ x₂ hx₂J
    let D : Finset V := insert w₁ ({x₂} : Finset V)
    have hDcard : D.card ≤ 2 := by
      dsimp [D]
      by_cases h : w₁ ∈ ({x₂} : Finset V)
      · have hw : w₁ = x₂ := Finset.mem_singleton.mp h
        rw [hw]; simp
      · rw [Finset.card_insert_of_notMem h]; simp
    have hD_conn : IsConnectedSet G D := by
      refine ⟨⟨x₂, by simp [D]⟩, ?_⟩
      intro u hu v hv
      have hmemD : ∀ z, z ∈ D → z = w₁ ∨ z = x₂ := by
        intro z hz; dsimp [D] at hz
        rcases Finset.mem_insert.mp hz with hz1 | hz2
        · exact Or.inl hz1
        · exact Or.inr (Finset.mem_singleton.mp hz2)
      rcases hmemD u hu with huw | hux
      · rcases hmemD v hv with hvw | hvx
        · subst u; subst v; exact rIn_refl G D (by simp [D])
        · subst u; subst v; exact rIn_step G D (by simp [D]) (by simp [D]) hw₁x₂
      · rcases hmemD v hv with hvw | hvx
        · subst u; subst v; exact rIn_step G D (by simp [D]) (by simp [D]) hw₁x₂.symm
        · subst u; subst v; exact rIn_refl G D (by simp [D])
    have hD_dom : IsDomSet G D := by
      intro v
      have hvV : v ∈ Finset.univ := Finset.mem_univ v
      have hvIJ : v ∈ I ∪ J := by rw [← hV]; exact hvV
      rcases Finset.mem_union.mp hvIJ with hvI | hvJ
      · refine ⟨x₂, by simp [D], ?_⟩
        dsimp [closedN]
        have hm : x₂ ∈ G.neighborFinset v := (G.mem_neighborFinset v x₂).mpr (hx₂_all v hvI).symm
        exact Finset.mem_insert_of_mem hm
      · by_cases hvx : v = x₀
        · subst v
          refine ⟨x₂, by simp [D], ?_⟩
          dsimp [closedN]
          exact Finset.mem_insert_of_mem (Finset.mem_inter.mp hx₂A).1
        · refine ⟨w₁, by simp [D], ?_⟩
          dsimp [closedN]
          have hm : w₁ ∈ G.neighborFinset v :=
            (G.mem_neighborFinset v w₁).mpr
              (hI₀_full w₁ hw₁I₀ v (Finset.mem_erase.mpr ⟨hvx, hvJ⟩)).symm
          exact Finset.mem_insert_of_mem hm
    have hls : (6 : ℝ) ≤ Ls G := by
      have hcds := ls_ge_of_cds G D hD_conn hD_dom
      have h6 : (6 : ℝ) ≤ (Fintype.card V - D.card : ℕ) := by
        rw [hcard]
        have hnat : 6 ≤ 8 - D.card := by omega
        exact_mod_cast hnat
      exact h6.trans hcds
    exact Or.inr hls

end WOWII190
