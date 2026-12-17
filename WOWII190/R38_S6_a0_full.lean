import WOWII190.DelZ_SmallDelta_S6_NonTough
import WOWII190.DelZ_OneTough_K1_S7
import WOWII190.DelZ_OneTough_S8to9

/-!
# `R38_S6_a0_full.lean` — `a = 0` arm of the `s = 6, 17 ≤ n ≤ 20` non-1-tough closure

Public API:

    theorem delZ_a0_s6_17to20 {V} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (hConn : G.Connected) (z : V) {Δ : ℕ} (hΔ5 : 5 ≤ Δ) (hΔ8 : Δ ≤ 8)
        (hn : Fintype.card V = 12 + Δ)
        (hrest : ∀ v : V, v ≠ z → 6 ≤ G.degree v)
        (hdz : G.degree z < 6) (hLs : Ls G < 12)
        (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 5)
        (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6)
        (hf : Function.Surjective f)
        (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
        False

Proves the `k = 5` (`S.card = 5`, 6-fibre) leaf of the `s = 6, 17 ≤ n ≤ 20`
non-1-tough closure: a connected `G` with `deg(z) < 6`, all other degrees ≥ 6,
`|V| = 12 + Δ` (`5 ≤ Δ ≤ 8`), `Ls G < 12`, and a surjective 6-colouring `f` of
`V \ insert z S` that is constant on edges inside `V \ insert z S` is impossible.
Used by `DelZ_S6_17to20_NonTough.lean` to close `delZ_nonOneTough_s6_17to20`.

0 sorry, 0 custom axioms (axioms = `propext`, `Classical.choice`, `Quot.sound`),
no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

set_option maxHeartbeats 2000000


open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pigeonhole: if `A` has 4 vertices and `miss` has ≤ 2, every `v ∈ miss` has all its
neighbours in `A ∪ miss ∪ (insert z S)` and has degree ≥ 6, then some `v ∈ miss` has a
neighbour in `insert z S`. -/
lemma exists_insert_neighbor_of_miss_le2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S A miss : Finset V)
    (hA4 : A.card = 4) (hm2 : miss.card ≤ 2) (hdisj : Disjoint A miss)
    (hNsub : ∀ v ∈ miss, G.neighborFinset v ⊆ A ∪ miss ∪ insert z S)
    (hdeg : ∀ v ∈ miss, 6 ≤ G.degree v)
    (hne : miss.Nonempty) :
    ∃ v ∈ miss, ∃ s ∈ insert z S, G.Adj s v := by
  obtain ⟨v, hv⟩ := hne
  by_contra hno
  push Not at hno
  have hsub : G.neighborFinset v ⊆ (A ∪ miss).erase v := by
    intro w hw
    have hwadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    have hw' : w ∈ A ∪ miss ∪ insert z S := hNsub v hv hw
    rcases mem_union.mp hw' with hAm | hzS
    · rw [mem_erase]
      refine ⟨?_, hAm⟩
      intro hvw
      rw [hvw] at hwadj
      exact False.elim (G.loopless.irrefl v hwadj)
    · exfalso
      exact (hno v hv w hzS) hwadj.symm
  have hle1 : (G.neighborFinset v).card ≤ ((A ∪ miss).erase v).card := card_le_card hsub
  have hvAm : v ∈ A ∪ miss := mem_union_right _ hv
  have hcard_erase : ((A ∪ miss).erase v).card = (A ∪ miss).card - 1 := card_erase_of_mem hvAm
  have hcard_Am : (A ∪ miss).card = A.card + miss.card := card_union_of_disjoint hdisj
  have hdegv : 6 ≤ (G.neighborFinset v).card := by
    have h := hdeg v hv
    rw [← G.card_neighborFinset_eq_degree] at h
    exact h
  rw [hcard_erase, hcard_Am, hA4] at hle1
  omega

/-- `|miss| = 0`: `miss = fib_i0 \ insert r₀ (N r₀)` is empty iff every vertex of `fib_i0`
is `r₀` itself or a neighbour of `r₀` (r₀ dominates `fib_i0`). -/
lemma r0_dominates_fib_of_miss_empty (G : SimpleGraph V) [DecidableRel G.Adj]
    (r₀ : V) (fib_i0 miss : Finset V)
    (hmiss_def : miss = fib_i0 \ insert r₀ (G.neighborFinset r₀))
    (hmiss_empty : miss = ∅) :
    ∀ v ∈ fib_i0, v = r₀ ∨ G.Adj r₀ v := by
  intro v hv
  have hnot : v ∉ miss := by rw [hmiss_empty]; exact notMem_empty v
  have hnot_sdiff : ¬ (v ∈ fib_i0 ∧ v ∉ insert r₀ (G.neighborFinset r₀)) := by
    rw [hmiss_def, mem_sdiff] at hnot
    exact hnot
  have hvins : v ∈ insert r₀ (G.neighborFinset r₀) := by
    by_contra hno
    exact hnot_sdiff ⟨hv, hno⟩
  rcases mem_insert.mp hvins with hvr | hvN
  · exact Or.inl hvr
  · exact Or.inr ((G.mem_neighborFinset r₀ v).mp hvN)

/-- cds_absorption contradiction: a connected nonempty CDS `D` with
`D.card + |Uncov(D)| ≤ Δ` forces `12 ≤ Ls G`, contradicting `Ls G < 12`. -/
lemma cds_card_le_Delta_absurd (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) {Δ : ℕ} (hn : Fintype.card V = 12 + Δ) (hLs : Ls G < 12)
    (D : Finset V) (hDne : D.Nonempty) (hDconn : (G.induce (D : Set V)).Connected)
    (hbudget : D.card + ((Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)).card ≤ Δ) :
    False := by
  let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
  have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by
    dsimp only [Uncov]
    omega
  have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
  have hle : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by
    simpa [Uncov] using (cds_absorption G hConn D hDne hDconn)
  linarith

/-- E_oth = 0 shortcut: with `R` the only non-singleton fiber, the 3-vertex set
`{r₀, u₁, w₁}` (connected via `r₀−u₁−w₁`) dominates everything except a subset of
`miss = R \ insert r₀ (N r₀)`; if `|miss| ≤ Δ − 3` this contradicts `Ls G < 12`. -/
lemma eoth_zero_shortcut (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) {Δ : ℕ} (hn : Fintype.card V = 12 + Δ) (hLs : Ls G < 12)
    (hΔ3 : 3 ≤ Δ)
    (z r₀ u₁ w₁ : V) (S W1 R miss : Finset V)
    (hu₁S : u₁ ∈ S) (hw₁W1 : w₁ ∈ W1)
    (hzr₀ : G.Adj z r₀) (hr₀u₁ : G.Adj r₀ u₁)
    (hw₁_full : ∀ u ∈ insert z S, G.Adj w₁ u)
    (hW1_full : ∀ w ∈ W1, ∀ u ∈ insert z S, G.Adj w u)
    (hpart : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W1 ∨ v ∈ R)
    (hmiss_def : miss = R \ insert r₀ (G.neighborFinset r₀))
    (hmiss_card : miss.card ≤ Δ - 3) :
    False := by
  let D : Finset V := {u₁, r₀, w₁}
  have hDne : D.Nonempty := ⟨r₀, by simp [D]⟩
  have hDconn : (G.induce (D : Set V)).Connected := by
    exact connected_insert_star G u₁ {r₀, w₁} fun t ht => by
      rcases mem_insert.mp ht with rfl | ht'
      · exact hr₀u₁.symm
      · rw [mem_singleton.mp ht']; exact (hW1_full w₁ hw₁W1 u₁ (mem_insert_of_mem hu₁S)).symm
  have hDcard : D.card ≤ 3 := by
    change ({u₁, r₀, w₁} : Finset V).card ≤ 3
    have h1 := card_insert_le u₁ ({r₀, w₁} : Finset V)
    have h2 := card_insert_le r₀ ({w₁} : Finset V)
    simp at h2; omega
  have hUncov_sub : (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v) ⊆ miss := by
    intro v hv
    have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
    have hvno := (mem_filter.mp hv).2
    rcases hpart v with hvz | hvS | hvW1 | hvR
    · rw [hvz] at hvno; exact absurd hzr₀.symm (hvno r₀ (by simp [D]))
    · exact absurd (hw₁_full v (mem_insert_of_mem hvS)) (hvno w₁ (by simp [D]))
    · exact absurd ((hW1_full v hvW1 u₁ (mem_insert_of_mem hu₁S)).symm) (hvno u₁ (by simp [D]))
    · rw [hmiss_def, mem_sdiff]
      refine ⟨hvR, ?_⟩
      intro hvins
      rcases mem_insert.mp hvins with hvr | hvN
      · rw [hvr] at hvnotD; exact hvnotD (by simp [D])
      · exact hvno r₀ (by simp [D]) ((G.mem_neighborFinset r₀ v).mp hvN)
  have hbudget : D.card + ((Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)).card ≤ Δ := by
    have h1 := card_le_card hUncov_sub
    omega
  exact cds_card_le_Delta_absurd G hConn hn hLs D hDne hDconn hbudget

/-- Dense |miss|=3 case: if `{a₁,v₁}` dominates the big fiber `R`, and the only other
uncovered vertices lie in a set `other` of size ≤ 2, then the 5-vertex connected set
`{a₁, r₀, v₁, u₁, w₁}` (path `a₁−r₀−u₁−w₁` with `v₁` hanging off `a₁`) plus `|Uncov| ≤ 2`
satisfies the budget `5 + 2 ≤ Δ` (needs `7 ≤ Δ`), giving the `Ls < 12` contradiction. -/
lemma dense_miss3_closes (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) {Δ : ℕ} (hn : Fintype.card V = 12 + Δ) (hLs : Ls G < 12)
    (hΔ7 : 7 ≤ Δ)
    (z r₀ u₁ w₁ a₁ v₁ : V) (S W1 R other : Finset V)
    (hu₁S : u₁ ∈ S) (hw₁W1 : w₁ ∈ W1)
    (hzr₀ : G.Adj z r₀) (hr₀u₁ : G.Adj r₀ u₁)
    (hr₀a₁ : G.Adj r₀ a₁) (ha₁v₁ : G.Adj a₁ v₁)
    (hw₁_full : ∀ u ∈ insert z S, G.Adj w₁ u)
    (hW1_full : ∀ w ∈ W1, ∀ u ∈ insert z S, G.Adj w u)
    (hpart : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W1 ∨ v ∈ R ∨ v ∈ other)
    (hRdom : ∀ v ∈ R, v = a₁ ∨ v = v₁ ∨ G.Adj a₁ v ∨ G.Adj v₁ v)
    (hother_card : other.card ≤ 2) :
    False := by
  let D : Finset V := insert w₁ (insert u₁ (insert v₁ (insert r₀ {a₁})))
  have hDne : D.Nonempty := ⟨a₁, by simp [D]⟩
  have hDconn : (G.induce (D : Set V)).Connected := by
    have h1 : (G.induce (({a₁} : Finset V) : Set V)).Connected := by
      simpa using (connected_insert_star G a₁ ∅ (fun _ h => absurd h (notMem_empty _)))
    have h2 : (G.induce ((insert r₀ {a₁} : Finset V) : Set V)).Connected :=
      connected_insert_of_adj G {a₁} h1 r₀ a₁ (mem_singleton_self _) hr₀a₁.symm
    have h3 : (G.induce ((insert v₁ (insert r₀ {a₁}) : Finset V) : Set V)).Connected :=
      connected_insert_of_adj G (insert r₀ {a₁}) h2 v₁ a₁ (mem_insert_of_mem (mem_singleton_self _)) ha₁v₁
    have h4 : (G.induce ((insert u₁ (insert v₁ (insert r₀ {a₁})) : Finset V) : Set V)).Connected :=
      connected_insert_of_adj G (insert v₁ (insert r₀ {a₁})) h3 u₁ r₀
        (mem_insert_of_mem (mem_insert_self _ _)) hr₀u₁
    simpa only [D] using
      (connected_insert_of_adj G (insert u₁ (insert v₁ (insert r₀ {a₁}))) h4 w₁ u₁
        (mem_insert_self _ _) ((hW1_full w₁ hw₁W1 u₁ (mem_insert_of_mem hu₁S)).symm))
  have hDcard : D.card ≤ 5 := by
    dsimp [D]
    have h1 := card_insert_le w₁ (insert u₁ (insert v₁ (insert r₀ ({a₁} : Finset V))))
    have h2 := card_insert_le u₁ (insert v₁ (insert r₀ ({a₁} : Finset V)))
    have h3 := card_insert_le v₁ (insert r₀ ({a₁} : Finset V))
    have h4 := card_insert_le r₀ ({a₁} : Finset V)
    have hs : ({a₁} : Finset V).card = 1 := by simp
    omega
  have hUncov_sub : (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v) ⊆ other := by
    intro v hv
    have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
    have hvno := (mem_filter.mp hv).2
    rcases hpart v with hvz | hvS | hvW1 | hvR | hvO
    · rw [hvz] at hvno; exact absurd hzr₀.symm (hvno r₀ (by simp [D]))
    · exact absurd (hw₁_full v (mem_insert_of_mem hvS)) (hvno w₁ (by simp [D]))
    · exact absurd ((hW1_full v hvW1 u₁ (mem_insert_of_mem hu₁S)).symm) (hvno u₁ (by simp [D]))
    · rcases hRdom v hvR with hva₁ | hvv₁ | hva₁v | hvv₁v
      · rw [hva₁] at hvnotD; exact False.elim (hvnotD (by simp [D]))
      · rw [hvv₁] at hvnotD; exact False.elim (hvnotD (by simp [D]))
      · exact absurd hva₁v (hvno a₁ (by simp [D]))
      · exact absurd hvv₁v (hvno v₁ (by simp [D]))
    · exact hvO
  have hbudget : D.card + ((Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)).card ≤ Δ := by
    have h1 := card_le_card hUncov_sub
    omega
  exact cds_card_le_Delta_absurd G hConn hn hLs D hDne hDconn hbudget

/-- TIGHT miss bound: with `miss = fib_i0 \ insert r₀ (N r₀)` and `N r₀ ⊆ fib_i0 ∪ insert z S`
(the fibre property), `miss.card ≤ fib_i0.card − deg r₀ + |N r₀ ∩ S|`.  Keeps `deg r₀`
symbolic, so the budget closes whenever `deg r₀ ≥ 7`; only `deg r₀ = 6` remains as the
dense residual. -/
lemma miss_le_tight (G : SimpleGraph V) [DecidableRel G.Adj]
    (z r₀ : V) (fib_i0 miss S : Finset V)
    (hr₀_fib : r₀ ∈ fib_i0)
    (hmiss_def : miss = fib_i0 \ insert r₀ (G.neighborFinset r₀))
    (hNsub : G.neighborFinset r₀ ⊆ fib_i0 ∪ insert z S) :
    miss.card ≤ fib_i0.card - G.degree r₀ + (G.neighborFinset r₀ ∩ S).card := by
  have hmiss_eq : miss.card + 1 + ((G.neighborFinset r₀ ∩ fib_i0) : Finset V).card = fib_i0.card := by
    rw [hmiss_def, card_sdiff]
    have heq : insert r₀ (G.neighborFinset r₀) ∩ fib_i0 = insert r₀ (G.neighborFinset r₀ ∩ fib_i0) := by
      ext t; by_cases ht0 : t = r₀ <;> simp [ht0, hr₀_fib]
    have hsub : insert r₀ (G.neighborFinset r₀ ∩ fib_i0) ⊆ fib_i0 := by
      intro t ht
      rcases mem_insert.mp ht with rfl | htN
      · exact hr₀_fib
      · exact (mem_inter.mp htN).2
    rw [heq]
    have hcard : (insert r₀ (G.neighborFinset r₀ ∩ fib_i0)).card = 1 + ((G.neighborFinset r₀ ∩ fib_i0) : Finset V).card := by
      rw [card_insert_of_notMem]
      · omega
      · intro hr₀N
        exact (G.loopless.irrefl r₀) ((G.mem_neighborFinset r₀ r₀).mp (mem_inter.mp hr₀N).1)
    rw [hcard]
    have hle : (insert r₀ (G.neighborFinset r₀ ∩ fib_i0)).card ≤ fib_i0.card := card_le_card hsub
    omega
  have hdeg_le : G.degree r₀ ≤ ((G.neighborFinset r₀ ∩ fib_i0) : Finset V).card + 1 +
      (G.neighborFinset r₀ ∩ S).card := by
    rw [← G.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset r₀ ⊆ (G.neighborFinset r₀ ∩ fib_i0) ∪ insert z (G.neighborFinset r₀ ∩ S) := by
      intro t ht
      rcases mem_union.mp (hNsub ht) with hF | hzS
      · exact mem_union_left _ (mem_inter.mpr ⟨ht, hF⟩)
      · rcases mem_insert.mp hzS with htz | htS
        · rw [htz]
          exact mem_union_right _ (mem_insert_self z _)
        · exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨ht, htS⟩))
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := Nat.add_le_add_left (card_insert_le z (G.neighborFinset r₀ ∩ S))
      ((G.neighborFinset r₀ ∩ fib_i0) : Finset V).card
    omega
  have hsum : miss.card + G.degree r₀ ≤ fib_i0.card + (G.neighborFinset r₀ ∩ S).card := by
    have h := Nat.add_le_add_left hdeg_le miss.card
    have h' : miss.card + (((G.neighborFinset r₀ ∩ fib_i0) : Finset V).card + 1 + (G.neighborFinset r₀ ∩ S).card)
        = fib_i0.card + (G.neighborFinset r₀ ∩ S).card := by omega
    omega
  omega

/-- Pigeonhole-CDS lemma (deg r₀ = 6, c = 1 residual with a dominated miss vertex).
`D = {s, r₀, u₁, w₁}` is connected (path `s − w₁ − u₁ − r₀`), dominates `z`, `S`, `W1`, and all
of `R` except `miss` (via `r₀` and the extra neighbour `s` of `v ∈ miss`), and every vertex of
`other` is adjacent to `s` or `u₁` (the card-2-fiber density fact).  Hence
`Uncov(D) ⊆ miss.erase v`, `|D| ≤ 4`, and the budget `4 + (|miss| − 1) ≤ Δ` gives the
`Ls < 12` contradiction. -/
lemma pigeonhole_cds_closes (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) {Δ : ℕ} (hn : Fintype.card V = 12 + Δ) (hLs : Ls G < 12)
    (z r₀ u₁ w₁ s v : V) (S W1 R other miss : Finset V)
    (hs_in : s ∈ insert z S) (hu₁S : u₁ ∈ S) (hw₁W1 : w₁ ∈ W1)
    (hzr₀ : G.Adj z r₀) (hr₀u₁ : G.Adj r₀ u₁) (hvs : G.Adj v s) (hv_miss : v ∈ miss)
    (hw₁_full : ∀ u ∈ insert z S, G.Adj w₁ u)
    (hW1_full : ∀ w ∈ W1, ∀ u ∈ insert z S, G.Adj w u)
    (hpart : ∀ x : V, x = z ∨ x ∈ S ∨ x ∈ W1 ∨ x ∈ R ∨ x ∈ other)
    (hR_cov : ∀ x ∈ R, x = r₀ ∨ G.Adj r₀ x ∨ x ∈ miss)
    (hother_cov : ∀ x ∈ other, G.Adj s x ∨ G.Adj u₁ x)
    (hΔ : 4 + (miss.card - 1) ≤ Δ) :
    False := by
  let D : Finset V := insert s (insert w₁ (insert u₁ {r₀}))
  have hDne : D.Nonempty := ⟨r₀, by simp [D]⟩
  have hDconn : (G.induce (D : Set V)).Connected := by
    have h1 : (G.induce (({r₀} : Finset V) : Set V)).Connected := by
      simpa using (connected_insert_star G r₀ ∅ (fun _ h => absurd h (notMem_empty _)))
    have h2 : (G.induce ((insert u₁ {r₀} : Finset V) : Set V)).Connected :=
      connected_insert_of_adj G {r₀} h1 u₁ r₀ (mem_singleton_self _) hr₀u₁
    have h3 : (G.induce ((insert w₁ (insert u₁ {r₀}) : Finset V) : Set V)).Connected :=
      connected_insert_of_adj G (insert u₁ {r₀}) h2 w₁ u₁ (mem_insert_self _ _)
        ((hW1_full w₁ hw₁W1 u₁ (mem_insert_of_mem hu₁S)).symm)
    have h4 : (G.induce ((insert s (insert w₁ (insert u₁ {r₀})) : Finset V) : Set V)).Connected :=
      connected_insert_of_adj G (insert w₁ (insert u₁ {r₀})) h3 s w₁ (mem_insert_self _ _)
        (hW1_full w₁ hw₁W1 s hs_in)
    simpa only [D] using h4
  have hDcard : D.card ≤ 4 := by
    dsimp [D]
    have h1 := card_insert_le s (insert w₁ (insert u₁ {r₀}))
    have h2 := card_insert_le w₁ (insert u₁ ({r₀} : Finset V))
    have h3 := card_insert_le u₁ ({r₀} : Finset V)
    have h4 := card_singleton r₀
    omega
  have hUncov_sub : (Finset.univ \ D).filter (fun x => ∀ d ∈ D, ¬ G.Adj d x) ⊆ miss.erase v := by
    intro x hx
    have hvnotD := (mem_sdiff.mp (mem_filter.mp hx).1).2
    have hvno := (mem_filter.mp hx).2
    rcases hpart x with hxz | hxS | hxW1 | hxR | hxO
    · rw [hxz] at hvno; exact False.elim ((hvno r₀ (by simp [D])) hzr₀.symm)
    · exact False.elim ((hvno w₁ (by simp [D])) (hw₁_full x (mem_insert_of_mem hxS)))
    · exact False.elim ((hvno u₁ (by simp [D])) ((hW1_full x hxW1 u₁ (mem_insert_of_mem hu₁S)).symm))
    · rcases hR_cov x hxR with hxr₀ | hxadj | hxm
      · rw [hxr₀] at hvnotD; exact False.elim (hvnotD (by simp [D]))
      · exact False.elim ((hvno r₀ (by simp [D])) hxadj)
      · rw [mem_erase]
        refine ⟨?_, hxm⟩
        intro hxv
        exact (hvno s (by simp [D])) (hxv ▸ hvs.symm)
    · rcases hother_cov x hxO with hsx | hu₁x
      · exact False.elim ((hvno s (by simp [D])) hsx)
      · exact False.elim ((hvno u₁ (by simp [D])) hu₁x)
  have hbudget : D.card + ((Finset.univ \ D).filter (fun x => ∀ d ∈ D, ¬ G.Adj d x)).card ≤ Δ := by
    have h1 := card_le_card hUncov_sub
    have h2 : (miss.erase v).card = miss.card - 1 := card_erase_of_mem hv_miss
    omega
  exact cds_card_le_Delta_absurd G hConn hn hLs D hDne hDconn hbudget

/-- EXACT miss-degree identity (hzr₀): `miss.card + deg r₀ = fib_i0.card + |N r₀ ∩ S|`. -/
lemma miss_add_deg_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (z r₀ : V) (fib_i0 miss S : Finset V)
    (hr₀_fib : r₀ ∈ fib_i0) (hzr₀ : G.Adj z r₀) (hzS : z ∉ S)
    (hdisj_fib_S : Disjoint fib_i0 (insert z S))
    (hmiss_def : miss = fib_i0 \ insert r₀ (G.neighborFinset r₀))
    (hNsub : G.neighborFinset r₀ ⊆ fib_i0 ∪ insert z S) :
    miss.card + G.degree r₀ = fib_i0.card + (G.neighborFinset r₀ ∩ S).card := by
  have hmiss_eq : miss.card + 1 + ((G.neighborFinset r₀ ∩ fib_i0) : Finset V).card = fib_i0.card := by
    rw [hmiss_def, card_sdiff]
    have heq : insert r₀ (G.neighborFinset r₀) ∩ fib_i0 = insert r₀ (G.neighborFinset r₀ ∩ fib_i0) := by
      ext t; by_cases ht0 : t = r₀ <;> simp [ht0, hr₀_fib]
    have hsub : insert r₀ (G.neighborFinset r₀ ∩ fib_i0) ⊆ fib_i0 := by
      intro t ht
      rcases mem_insert.mp ht with rfl | htN
      · exact hr₀_fib
      · exact (mem_inter.mp htN).2
    rw [heq]
    have hcard : (insert r₀ (G.neighborFinset r₀ ∩ fib_i0)).card = 1 + ((G.neighborFinset r₀ ∩ fib_i0) : Finset V).card := by
      rw [card_insert_of_notMem]
      · omega
      · intro hr₀N
        exact (G.loopless.irrefl r₀) ((G.mem_neighborFinset r₀ r₀).mp (mem_inter.mp hr₀N).1)
    rw [hcard]
    have hle : (insert r₀ (G.neighborFinset r₀ ∩ fib_i0)).card ≤ fib_i0.card := card_le_card hsub
    omega
  have hdeg_eq : G.degree r₀ = ((G.neighborFinset r₀ ∩ fib_i0) : Finset V).card + 1 + (G.neighborFinset r₀ ∩ S).card := by
    rw [← G.card_neighborFinset_eq_degree]
    have hunion : G.neighborFinset r₀ = (G.neighborFinset r₀ ∩ fib_i0) ∪ (G.neighborFinset r₀ ∩ insert z S) := by
      ext t; constructor
      · intro ht
        rcases mem_union.mp (hNsub ht) with hF | hzS'
        · exact mem_union_left _ (mem_inter.mpr ⟨ht, hF⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨ht, hzS'⟩)
      · intro ht
        rcases mem_union.mp ht with h | h
        · exact (mem_inter.mp h).1
        · exact (mem_inter.mp h).1
    have hdisj : Disjoint (G.neighborFinset r₀ ∩ fib_i0) (G.neighborFinset r₀ ∩ insert z S) :=
      (disjoint_left.mpr fun t ht1 ht2 =>
        (Finset.disjoint_left.mp hdisj_fib_S) (mem_inter.mp ht1).2 (mem_inter.mp ht2).2)
    have hz_card : (G.neighborFinset r₀ ∩ insert z S).card = 1 + (G.neighborFinset r₀ ∩ S).card := by
      have hzN : z ∈ G.neighborFinset r₀ := (G.mem_neighborFinset r₀ z).mpr hzr₀.symm
      have hset : G.neighborFinset r₀ ∩ insert z S = insert z (G.neighborFinset r₀ ∩ S) := by
        ext t; by_cases htz : t = z <;> simp [htz, hzS, hzN, mem_inter, mem_insert]
      rw [hset, card_insert_of_notMem]
      · omega
      · intro hzS'; exact hzS (mem_inter.mp hzS').2
    calc
      (G.neighborFinset r₀).card
          = ((G.neighborFinset r₀ ∩ fib_i0) ∪ (G.neighborFinset r₀ ∩ insert z S)).card := by
            nth_rewrite 1 [hunion]; rfl
      _ = ((G.neighborFinset r₀ ∩ fib_i0) : Finset V).card + (G.neighborFinset r₀ ∩ insert z S).card :=
            card_union_of_disjoint hdisj
      _ = ((G.neighborFinset r₀ ∩ fib_i0) : Finset V).card + 1 + (G.neighborFinset r₀ ∩ S).card := by
            rw [hz_card]; omega
  omega

/-- a0 budget: with the exact identity, `Dbase.card + 2 + miss.card + E_oth ≤ Δ` holds whenever
`Dbase.card ≤ 3` and `6 + |N r₀ ∩ S| ≤ deg r₀`. -/
lemma a0_budget (G : SimpleGraph V) [DecidableRel G.Adj]
    (z r₀ : V) (fib_i0 miss S : Finset V) (Δ E_oth : ℕ) (Dbase : Finset V)
    (hr₀_fib : r₀ ∈ fib_i0) (hzr₀ : G.Adj z r₀) (hzS : z ∉ S)
    (hdisj_fib_S : Disjoint fib_i0 (insert z S))
    (hmiss_def : miss = fib_i0 \ insert r₀ (G.neighborFinset r₀))
    (hNsub : G.neighborFinset r₀ ⊆ fib_i0 ∪ insert z S)
    (hDbase_card : Dbase.card ≤ 3)
    (hE_sum : (fib_i0.card - 1) + E_oth = Δ)
    (hdeg_ge : 6 + (G.neighborFinset r₀ ∩ S).card ≤ G.degree r₀) :
    Dbase.card + 2 + miss.card + E_oth ≤ Δ := by
  have hmi := miss_add_deg_eq G z r₀ fib_i0 miss S hr₀_fib hzr₀ hzS hdisj_fib_S hmiss_def hNsub
  have hfibE : fib_i0.card + E_oth = Δ + 1 := by
    have hfib1 : 1 ≤ fib_i0.card := by
      have hc : (G.neighborFinset r₀ ∩ fib_i0).card + 1 ≤ fib_i0.card := by
        have hsub : insert r₀ (G.neighborFinset r₀ ∩ fib_i0) ⊆ fib_i0 := by
          intro t ht; rcases mem_insert.mp ht with rfl | htN
          · exact hr₀_fib
          · exact (mem_inter.mp htN).2
        have := card_le_card hsub
        rw [card_insert_of_notMem] at this
        · omega
        · intro hr₀N
          exact (G.loopless.irrefl r₀) ((G.mem_neighborFinset r₀ r₀).mp (mem_inter.mp hr₀N).1)
      omega
    omega
  omega

/-- EXACT miss-degree identity (¬hzr₀): `miss.card + deg r₀ = fib_i0.card − 1 + |N r₀ ∩ S|`. -/
lemma miss_add_deg_eq_nz (G : SimpleGraph V) [DecidableRel G.Adj]
    (z r₀ : V) (fib_i0 miss S : Finset V)
    (hr₀_fib : r₀ ∈ fib_i0) (hnz : ¬ G.Adj z r₀)
    (hdisj_fib_S : Disjoint fib_i0 (insert z S))
    (hmiss_def : miss = fib_i0 \ insert r₀ (G.neighborFinset r₀))
    (hNsub : G.neighborFinset r₀ ⊆ fib_i0 ∪ insert z S) :
    miss.card + G.degree r₀ = fib_i0.card - 1 + (G.neighborFinset r₀ ∩ S).card := by
  have hmiss_eq : miss.card + 1 + ((G.neighborFinset r₀ ∩ fib_i0) : Finset V).card = fib_i0.card := by
    rw [hmiss_def, card_sdiff]
    have heq : insert r₀ (G.neighborFinset r₀) ∩ fib_i0 = insert r₀ (G.neighborFinset r₀ ∩ fib_i0) := by
      ext t; by_cases ht0 : t = r₀ <;> simp [ht0, hr₀_fib]
    have hsub : insert r₀ (G.neighborFinset r₀ ∩ fib_i0) ⊆ fib_i0 := by
      intro t ht
      rcases mem_insert.mp ht with rfl | htN
      · exact hr₀_fib
      · exact (mem_inter.mp htN).2
    rw [heq]
    have hcard : (insert r₀ (G.neighborFinset r₀ ∩ fib_i0)).card = 1 + ((G.neighborFinset r₀ ∩ fib_i0) : Finset V).card := by
      rw [card_insert_of_notMem]
      · omega
      · intro hr₀N
        exact (G.loopless.irrefl r₀) ((G.mem_neighborFinset r₀ r₀).mp (mem_inter.mp hr₀N).1)
    rw [hcard]
    have hle : (insert r₀ (G.neighborFinset r₀ ∩ fib_i0)).card ≤ fib_i0.card := card_le_card hsub
    omega
  have hdeg_eq : G.degree r₀ = ((G.neighborFinset r₀ ∩ fib_i0) : Finset V).card + (G.neighborFinset r₀ ∩ S).card := by
    rw [← G.card_neighborFinset_eq_degree]
    have hz_notin : z ∉ G.neighborFinset r₀ := fun h => hnz ((G.mem_neighborFinset r₀ z).mp h).symm
    have hunion : G.neighborFinset r₀ = (G.neighborFinset r₀ ∩ fib_i0) ∪ (G.neighborFinset r₀ ∩ S) := by
      ext t; constructor
      · intro ht
        rcases mem_union.mp (hNsub ht) with hF | hzS'
        · exact mem_union_left _ (mem_inter.mpr ⟨ht, hF⟩)
        · rcases mem_insert.mp hzS' with htz | htS
          · exact False.elim (hz_notin (htz ▸ ht))
          · exact mem_union_right _ (mem_inter.mpr ⟨ht, htS⟩)
      · intro ht
        rcases mem_union.mp ht with h | h
        · exact (mem_inter.mp h).1
        · exact (mem_inter.mp h).1
    have hdisj : Disjoint (G.neighborFinset r₀ ∩ fib_i0) (G.neighborFinset r₀ ∩ S) :=
      (disjoint_left.mpr fun t ht1 ht2 =>
        (Finset.disjoint_left.mp hdisj_fib_S) (mem_inter.mp ht1).2 (mem_insert_of_mem (mem_inter.mp ht2).2))
    calc
      (G.neighborFinset r₀).card
          = ((G.neighborFinset r₀ ∩ fib_i0) ∪ (G.neighborFinset r₀ ∩ S)).card := by
            nth_rewrite 1 [hunion]; rfl
      _ = ((G.neighborFinset r₀ ∩ fib_i0) : Finset V).card + (G.neighborFinset r₀ ∩ S).card :=
            card_union_of_disjoint hdisj
  omega

/-- ¬hzr₀ a0 budget: `Dbase.card + 2 + miss.card + E_oth ≤ Δ` given
`Dbase.card + 1 + |N r₀ ∩ S| ≤ deg r₀`. -/
lemma a0_budget_nz (G : SimpleGraph V) [DecidableRel G.Adj]
    (z r₀ : V) (fib_i0 miss S : Finset V) (Δ E_oth : ℕ) (Dbase : Finset V)
    (hr₀_fib : r₀ ∈ fib_i0) (hnz : ¬ G.Adj z r₀)
    (hdisj_fib_S : Disjoint fib_i0 (insert z S))
    (hmiss_def : miss = fib_i0 \ insert r₀ (G.neighborFinset r₀))
    (hNsub : G.neighborFinset r₀ ⊆ fib_i0 ∪ insert z S)
    (hDbase_card : Dbase.card ≤ 3)
    (hE_sum : (fib_i0.card - 1) + E_oth = Δ)
    (hdeg_ge : Dbase.card + 2 + (G.neighborFinset r₀ ∩ S).card ≤ G.degree r₀) :
    Dbase.card + 2 + miss.card + E_oth ≤ Δ := by
  have hmi := miss_add_deg_eq_nz G z r₀ fib_i0 miss S hr₀_fib hnz hdisj_fib_S hmiss_def hNsub
  have hfib1 : 1 ≤ fib_i0.card := by
    have hsub : insert r₀ (G.neighborFinset r₀ ∩ fib_i0) ⊆ fib_i0 := by
      intro t ht; rcases mem_insert.mp ht with rfl | htN
      · exact hr₀_fib
      · exact (mem_inter.mp htN).2
    have := card_le_card hsub
    rw [card_insert_of_notMem] at this
    · omega
    · intro hr₀N
      exact (G.loopless.irrefl r₀) ((G.mem_neighborFinset r₀ r₀).mp (mem_inter.mp hr₀N).1)
  have hfibE : fib_i0.card + E_oth = Δ + 1 := by omega
  omega


/-- Averaging double-count: if the total number of `(v,u)` non-adjacencies between
`other` and `S` is at most `S.card * E_oth`, then some `u ∈ S` misses at most
`E_oth` vertices of `other`. -/
lemma exists_single_dominates_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (S other : Finset V) (E_oth : ℕ)
    (hSpos : 0 < S.card)
    (hm : ∑ v ∈ other, (S \ G.neighborFinset v).card ≤ S.card * E_oth) :
    ∃ u ∈ S, (other.filter (fun v => ¬ G.Adj u v)).card ≤ E_oth := by
  classical
  by_contra hall
  have hall' : ∀ u ∈ S, ¬ (other.filter (fun v => ¬ G.Adj u v)).card ≤ E_oth := by
    intro u hu hle; exact hall ⟨u, hu, hle⟩
  have hid : (∑ u ∈ S, (other.filter (fun v => ¬ G.Adj u v)).card) =
      ∑ v ∈ other, (S \ G.neighborFinset v).card := by
    calc (∑ u ∈ S, (other.filter (fun v => ¬ G.Adj u v)).card)
        = ∑ u ∈ S, ∑ v ∈ other, (if ¬ G.Adj u v then 1 else 0) := by
            refine sum_congr rfl fun u _ => ?_
            rw [← Finset.card_filter]
      _ = ∑ v ∈ other, ∑ u ∈ S, (if ¬ G.Adj u v then 1 else 0) := by rw [Finset.sum_comm]
      _ = ∑ v ∈ other, (S \ G.neighborFinset v).card := by
            refine sum_congr rfl fun v _ => ?_
            rw [← Finset.card_filter]
            congr 1
            ext u
            simp only [Finset.mem_filter, Finset.mem_sdiff, G.mem_neighborFinset]
            constructor
            · intro h; exact ⟨h.1, fun hvu => h.2 hvu.symm⟩
            · intro h; exact ⟨h.1, fun huv => h.2 huv.symm⟩
  have hlb : S.card * (E_oth + 1) ≤ ∑ u ∈ S, (other.filter (fun v => ¬ G.Adj u v)).card := by
    calc S.card * (E_oth + 1) = ∑ _u ∈ S, (E_oth + 1) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ S, (other.filter (fun v => ¬ G.Adj u v)).card := by
            refine sum_le_sum fun u hu => ?_
            have hlt : E_oth < (other.filter (fun v => ¬ G.Adj u v)).card := Nat.not_le.mp (hall' u hu)
            omega
  have hub : ∑ u ∈ S, (other.filter (fun v => ¬ G.Adj u v)).card ≤ S.card * E_oth := by
    rw [hid]; exact hm
  have hbad : S.card * (E_oth + 1) ≤ S.card * E_oth := le_trans hlb hub
  have hle : E_oth + 1 ≤ E_oth := Nat.le_of_mul_le_mul_left hbad hSpos
  omega


set_option maxHeartbeats 2000000

variable {V : Type*} [Fintype V] [DecidableEq V]
/-! ### Section 0: Combinatorial & Graph Helpers -/

private lemma powerset_miss_sum_eq_s6 (G : SimpleGraph V) [DecidableRel G.Adj]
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

private lemma exists_zero_miss_powersetCard_s6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (A Q : Finset V) (u : ℕ)
    (hlt : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard u).card < (A.powersetCard u).card) :
    ∃ U ∈ A.powersetCard u, ∀ v ∈ Q, ∃ w ∈ U, G.Adj w v := by
  rw [← powerset_miss_sum_eq_s6] at hlt
  by_contra hall; push Not at hall
  have hge : (A.powersetCard u).card ≤
      ∑ U ∈ A.powersetCard u, (Q.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card := by
    calc (A.powersetCard u).card = ∑ _U ∈ A.powersetCard u, 1 := by simp
      _ ≤ ∑ U ∈ A.powersetCard u, (Q.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card :=
        sum_le_sum fun U hU => by
          obtain ⟨v, hvQ, hvno⟩ := hall U hU
          exact card_pos.mpr ⟨v, mem_filter.mpr ⟨hvQ, hvno⟩⟩
  omega

private lemma exists_lt_miss_powersetCard_s6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (A Q : Finset V) (u m : ℕ)
    (hlt : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard u).card < m * (A.powersetCard u).card) :
    ∃ U ∈ A.powersetCard u, (Q.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card < m := by
  rw [← powerset_miss_sum_eq_s6] at hlt
  by_contra hall; push Not at hall
  have hge : m * (A.powersetCard u).card ≤
      ∑ U ∈ A.powersetCard u, (Q.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card := by
    calc m * (A.powersetCard u).card = ∑ _U ∈ A.powersetCard u, m := by simp [mul_comm]
      _ ≤ ∑ U ∈ A.powersetCard u, (Q.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card := sum_le_sum hall
  omega

private lemma card_bipartite_eq_s6 {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (A B : Finset W) :
    ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  have h1 : ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ a ∈ A, ∑ b ∈ B, if G.Adj a b then 1 else 0 := by
    apply sum_congr rfl; intro a ha
    rw [← Finset.card_filter]
    congr 1
    ext b
    simp only [mem_inter, G.mem_neighborFinset, mem_filter]
    constructor
    · rintro ⟨hab, hbB⟩; exact ⟨hbB, hab⟩
    · rintro ⟨hbB, hab⟩; exact ⟨hab, hbB⟩
  have h2 : ∑ b ∈ B, (G.neighborFinset b ∩ A).card = ∑ b ∈ B, ∑ a ∈ A, if G.Adj a b then 1 else 0 := by
    apply sum_congr rfl; intro b hb
    rw [← Finset.card_filter]
    congr 1
    ext a
    simp only [mem_inter, G.mem_neighborFinset, mem_filter]
    constructor
    · rintro ⟨hba, haA⟩; exact ⟨haA, hba.symm⟩
    · rintro ⟨haA, hab⟩; exact ⟨hab.symm, haA⟩
  rw [h1, h2, Finset.sum_comm]

private lemma isConnectedSet_pair_s6 (G : SimpleGraph V) {a b : V} (hab : G.Adj a b) :
    IsConnectedSet G ({a, b} : Finset V) :=
  isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b) (mem_singleton_self b) hab

private lemma isConnectedSet_union_adj_s6 (G : SimpleGraph V) {A B : Finset V}
    (hA : IsConnectedSet G A) (hB : IsConnectedSet G B) {ha hb : V}
    (haA : ha ∈ A) (hbB : hb ∈ B) (hab : G.Adj ha hb) :
    IsConnectedSet G (A ∪ B) := by
  refine ⟨⟨ha, mem_union_left B haA⟩, fun x hx y hy => ?_⟩
  have hAB : ReachIn G (A ∪ B) ha hb :=
    ⟨SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil, fun w hw => by
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl; exact mem_union_left B haA; exact mem_union_right A hbB⟩
  have hA_in : ∀ p ∈ A, ReachIn G (A ∪ B) p ha := fun p hp =>
    reachIn_mono subset_union_left (hA.2 p hp ha haA)
  have hB_in : ∀ q ∈ B, ReachIn G (A ∪ B) hb q := fun q hq =>
    reachIn_mono subset_union_right (hB.2 hb hbB q hq)
  rcases mem_union.mp hx with hxA | hxB <;> rcases mem_union.mp hy with hyA | hyB
  · exact reachIn_mono subset_union_left (hA.2 x hxA y hyA)
  · exact reachIn_trans (reachIn_trans (hA_in x hxA) hAB) (hB_in y hyB)
  · exact reachIn_trans (reachIn_trans (reachIn_symm (hB_in x hxB)) (reachIn_symm hAB)) (reachIn_symm (hA_in y hyA))
  · exact reachIn_mono subset_union_right (hB.2 x hxB y hyB)

private def induce_walk_of_support_s6 {G : SimpleGraph V} {C : Finset V} :
    ∀ {a b : V} (p : G.Walk a b), (ha : a ∈ C) → (hb : b ∈ C) → (∀ z ∈ p.support, z ∈ C) →
    (G.induce (C : Set V)).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons hadj rest, ha, hb, hp =>
    have hy : _ ∈ C := hp _ (List.mem_cons_of_mem _ (Walk.start_mem_support rest))
    have hrest : ∀ w ∈ rest.support, w ∈ C := fun w hw => hp w (List.mem_cons_of_mem _ hw)
    .cons (show (G.induce (C : Set V)).Adj ⟨_, ha⟩ ⟨_, hy⟩ from hadj)
      (induce_walk_of_support_s6 rest hy hb hrest)

private lemma isConnectedSet_to_induce_s6 (G : SimpleGraph V) {D : Finset V}
    (hD : IsConnectedSet G D) : (G.induce (D : Set V)).Connected := by
  obtain ⟨⟨r, hr⟩, hreach⟩ := hD
  haveI : Nonempty (D : Set V) := ⟨⟨r, hr⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  obtain ⟨p, hp⟩ := hreach a.1 a.2 b.1 b.2
  exact ⟨induce_walk_of_support_s6 p a.2 b.2 hp⟩

private lemma reachIn_of_induce {G : SimpleGraph V} {D : Finset V}
    (hD : (G.induce (D : Set V)).Connected) {x y : V} (hx : x ∈ D) (hy : y ∈ D) :
    ReachIn G D x y := by
  obtain ⟨w⟩ := hD ⟨x, hx⟩ ⟨y, hy⟩
  let f : G.induce (D : Set V) →g G := ⟨fun v => v.1, fun h => h⟩
  refine ⟨w.map f, ?_⟩
  intro u hu
  rw [SimpleGraph.Walk.support_map] at hu
  simp only [List.mem_map] at hu
  rcases hu with ⟨v, hv, rfl⟩
  exact v.2

private lemma connected_union_clique_s6 (G : SimpleGraph V) (z w₀ : V) (B D : Finset V)
    (hB : (G.induce (B : Set V)).Connected) (hzB : z ∈ B) (hwB : w₀ ∈ B)
    (hDadj : ∃ d ∈ D, G.Adj z d ∨ G.Adj w₀ d)
    (hDcl : ∀ d ∈ D, ∀ d' ∈ D, d = d' ∨ G.Adj d d') :
    (G.induce ((B ∪ D : Finset V) : Set V)).Connected := by
  obtain ⟨d₀, hd₀D, hd₀adj⟩ := hDadj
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

private lemma exists_edge_leaving_sub_s6 (G : SimpleGraph V) (C A : Finset V)
    (hCconn : (G.induce (C : Set V)).Connected) (hAC : A ⊆ C)
    {x y : V} (hxA : x ∈ A) (hyC : y ∈ C) (hyA : y ∉ A) :
    ∃ a ∈ A, ∃ b ∈ C, b ∉ A ∧ G.Adj a b := by
  obtain ⟨p⟩ := hCconn ⟨x, hAC hxA⟩ ⟨y, hyC⟩
  have hwalk : ∀ {u v : (C : Set V)} (q : (G.induce (C : Set V)).Walk u v),
      u.1 ∈ A → v.1 ∉ A → ∃ a ∈ A, ∃ b ∈ C, b ∉ A ∧ G.Adj a b := by
    intro u v q
    induction q with
    | nil => intro hu hnu; exact absurd hu hnu
    | @cons u w v hadj _ ih =>
      intro hu hnv
      by_cases hwA : w.1 ∈ A
      · exact ih hwA hnv
      · exact ⟨u.1, hu, w.1, w.2, hwA, hadj⟩
  exact hwalk p hxA hyA

private lemma extend_cds_s6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hCconn : (G.induce (C : Set V)).Connected) (w0 : V) (hw0C : w0 ∈ C) :
    ∀ (k : ℕ) (D : Finset V), D ⊆ C → w0 ∈ D → IsConnectedSet G D →
      (C.filter (fun v => v ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d v)).card ≤ k →
      ∃ D' ⊆ C, w0 ∈ D' ∧ D'.card ≤ D.card + k ∧ IsConnectedSet G D' ∧
        ∀ v ∈ C, v ∈ D' ∨ ∃ d ∈ D', G.Adj d v := by
  intro k
  induction k with
  | zero =>
    intro D hDC hw0D hDconn hU0
    refine ⟨D, hDC, hw0D, by omega, hDconn, fun v hv => ?_⟩
    by_cases hvD : v ∈ D; exact Or.inl hvD
    by_cases hvA : ∃ d ∈ D, G.Adj d v; exact Or.inr hvA
    exfalso; push Not at hvA
    have hmem : v ∈ C.filter (fun x => x ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d x) :=
      mem_filter.mpr ⟨hv, hvD, hvA⟩
    rw [card_eq_zero.mp (by omega : (C.filter _).card = 0)] at hmem
    exact notMem_empty v hmem
  | succ k ih =>
    intro D hDC hw0D hDconn hUk
    let U := C.filter (fun v => v ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d v)
    by_cases hU0 : U.card = 0
    · exact ⟨D, hDC, hw0D, by omega, hDconn, fun v hv => by
        by_cases hvD : v ∈ D; exact Or.inl hvD
        by_cases hvA : ∃ d ∈ D, G.Adj d v; exact Or.inr hvA
        exfalso; push Not at hvA
        have hmem : v ∈ U := mem_filter.mpr ⟨hv, hvD, hvA⟩
        rw [card_eq_zero.mp hU0] at hmem; exact notMem_empty v hmem⟩
    · obtain ⟨u, huU⟩ := card_pos.mp (by omega : 0 < U.card)
      have huC : u ∈ C := (mem_filter.mp huU).1
      have huND : u ∉ D := (mem_filter.mp huU).2.1
      have huNo : ∀ d ∈ D, ¬ G.Adj d u := (mem_filter.mp huU).2.2
      let Cov := C \ U
      have hCov_sub : Cov ⊆ C := sdiff_subset
      have hw0Cov : w0 ∈ Cov := mem_sdiff.mpr ⟨hw0C, fun h => (mem_filter.mp h).2.1 hw0D⟩
      have huNCov : u ∉ Cov := fun h => (mem_sdiff.mp h).2 huU
      obtain ⟨c, hcCov, b, hbC, hbNCov, hcb⟩ :=
        exists_edge_leaving_sub_s6 G C Cov hCconn hCov_sub hw0Cov huC huNCov
      have hcC : c ∈ C := hCov_sub hcCov
      have hcNU : c ∉ U := (mem_sdiff.mp hcCov).2
      have hc_dom : c ∈ D ∨ ∃ d ∈ D, G.Adj d c := by
        by_contra hno; push Not at hno
        exact hcNU (mem_filter.mpr ⟨hcC, hno⟩)
      have hbU : b ∈ U := by
        by_contra hnb; exact hbNCov (mem_sdiff.mpr ⟨hbC, hnb⟩)
      have hcDconn : IsConnectedSet G (insert c D) := by
        rcases hc_dom with hcD | ⟨d, hdD, hdc⟩
        · rwa [insert_eq_of_mem hcD]
        · exact isConnectedSet_insert_of_adj G hDconn hdD hdc.symm
      have hU'_sub : C.filter (fun v => v ∉ insert c D ∧ ∀ d ∈ insert c D, ¬ G.Adj d v) ⊆ U.erase b := by
        intro v hv
        have hvC := (mem_filter.mp hv).1
        have hvNID := (mem_filter.mp hv).2.1
        have hvNo := (mem_filter.mp hv).2.2
        refine mem_erase.mpr ⟨fun hvb => ?_, mem_filter.mpr ⟨hvC, fun hvD => hvNID (mem_insert_of_mem hvD),
          fun d hd => hvNo d (mem_insert_of_mem hd)⟩⟩
        rw [hvb] at hvNo
        exact hvNo c (mem_insert_self c D) hcb
      have hU'_le : (C.filter (fun v => v ∉ insert c D ∧ ∀ d ∈ insert c D, ¬ G.Adj d v)).card ≤ k := by
        have h1 := card_le_card hU'_sub
        rw [card_erase_of_mem hbU] at h1
        change U.card ≤ k + 1 at hUk
        omega
      obtain ⟨D', hD'C, hw0D', hD'c, hD'conn, hD'dom⟩ :=
        ih (insert c D) (insert_subset hcC hDC) (mem_insert_of_mem hw0D) hcDconn hU'_le
      refine ⟨D', hD'C, hw0D', ?_, hD'conn, hD'dom⟩
      have := card_insert_le c D
      omega

private lemma conn_dom_deg4_le8 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (w0 : V) (hw0 : w0 ∈ C)
    (hC8 : C.card ≤ 8) (hdegC : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ C).card) :
    ∃ D ⊆ C, w0 ∈ D ∧
      D.card ≤ (if C.card ≤ 7 ∨ 5 ≤ (G.neighborFinset w0 ∩ C).card then 2 else 3) ∧
      IsConnectedSet G D ∧ ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
  let N0 := G.neighborFinset w0 ∩ C
  let M0 := (C.erase w0) \ N0
  have hN0_sub : N0 ⊆ C.erase w0 := fun x hx =>
    mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w0 x).mp (mem_inter.mp hx).1)).symm, (mem_inter.mp hx).2⟩
  have hN0_ge4 : 4 ≤ N0.card := hdegC w0 hw0
  have hM0_card : M0.card + N0.card = C.card - 1 := by
    have h1 : M0.card = (C.erase w0).card - N0.card := by dsimp only [M0]; rw [card_sdiff, inter_eq_left.mpr hN0_sub]
    have h2 : (C.erase w0).card = C.card - 1 := card_erase_of_mem hw0
    have h3 : N0.card ≤ (C.erase w0).card := card_le_card hN0_sub
    omega
  have hM0_le3 : M0.card ≤ 3 := by omega
  have hM0_deg : ∀ m ∈ M0, 4 - (M0.card - 1) ≤ (G.neighborFinset m ∩ N0).card := by
    intro m hm
    have hmC : m ∈ C := (mem_erase.mp (mem_sdiff.mp hm).1).2
    have hsub : G.neighborFinset m ∩ C ⊆ (G.neighborFinset m ∩ N0) ∪ M0.erase m := fun x hx => by
      have hxC := (mem_inter.mp hx).2
      by_cases hxw : x = w0
      · exfalso; rw [hxw] at hx
        exact (mem_sdiff.mp hm).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 m).mpr ((G.mem_neighborFinset m w0).mp (mem_inter.mp hx).1).symm, hmC⟩)
      · by_cases hxN : x ∈ N0
        · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hx).1, hxN⟩)
        · exact mem_union_right _ (mem_erase.mpr ⟨((G.mem_neighborFinset m x).mp (mem_inter.mp hx).1).ne.symm,
            mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxw, hxC⟩, hxN⟩⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_erase_of_mem hm] at h1
    have h2 := hdegC m hmC
    omega
  have hwrap : ∀ K : Finset V, K ⊆ N0 → (∀ m ∈ M0, ∃ a ∈ K, G.Adj a m) →
      K.card ≤ (if C.card ≤ 7 ∨ 5 ≤ N0.card then 1 else 2) →
      ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ (if C.card ≤ 7 ∨ 5 ≤ N0.card then 2 else 3) ∧
        IsConnectedSet G D ∧ ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
    intro K hKN hKdom hKc
    refine ⟨insert w0 K, insert_subset hw0 (hKN.trans inter_subset_right), mem_insert_self _ _,
      (card_insert_le _ _).trans (by split_ifs at hKc ⊢ <;> omega),
      connected_star_k1 G w0 K (fun a ha => (G.mem_neighborFinset w0 a).mp (mem_inter.mp (hKN ha)).1),
      fun v hv => ?_⟩
    by_cases hvw : v = w0; exact Or.inl (hvw ▸ mem_insert_self _ _)
    by_cases hvN : v ∈ N0
    · exact Or.inr ⟨w0, mem_insert_self _ _, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hvN).1⟩
    · have hvM : v ∈ M0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hv⟩, hvN⟩
      obtain ⟨a, haK, ham⟩ := hKdom v hvM
      exact Or.inr ⟨a, mem_insert_of_mem haK, ham⟩
  by_cases hM0 : M0.card = 0
  · exact hwrap ∅ (empty_subset _) (fun m hm => by rw [card_eq_zero.mp hM0] at hm; exact absurd hm (notMem_empty m)) (by simp)
  · by_cases hM1 : M0.card = 1
    · obtain ⟨m, hm⟩ := card_eq_one.mp hM1
      have hdm : 1 ≤ (G.neighborFinset m ∩ N0).card := by have := hM0_deg m (hm ▸ mem_singleton_self m); omega
      obtain ⟨a, ha⟩ := card_pos.mp hdm
      exact hwrap {a} (singleton_subset_iff.mpr (mem_inter.mp ha).2) (fun x hx => by
        rw [hm, mem_singleton] at hx; rw [hx]
        exact ⟨a, mem_singleton_self _, ((G.mem_neighborFinset m a).mp (mem_inter.mp ha).1).symm⟩) (by split_ifs <;> simp)
    · by_cases hM2 : M0.card = 2
      · have hd3 : ∀ m ∈ M0, 3 ≤ (G.neighborFinset m ∩ N0).card := fun m hm => by have := hM0_deg m hm; omega
        have hineq : 1 * N0.card < 3 * M0.card := by omega
        obtain ⟨a, haN, ha_hit⟩ := exists_hit_ge G N0 M0 hd3 hineq
        have heq : G.neighborFinset a ∩ M0 = M0 := eq_of_subset_of_card_le inter_subset_right (by omega)
        exact hwrap {a} (singleton_subset_iff.mpr haN) (fun m hm => ⟨a, mem_singleton_self _,
          (G.mem_neighborFinset a m).mp (mem_inter.mp (heq ▸ hm)).1⟩) (by split_ifs <;> simp)
      · have hM3 : M0.card = 3 := by omega
        have hN4 : N0.card = 4 := by omega
        have hnot_cond : ¬ (C.card ≤ 7 ∨ 5 ≤ N0.card) := by omega
        have hd2 : ∀ m ∈ M0, 2 ≤ (G.neighborFinset m ∩ N0).card := fun m hm => by have := hM0_deg m hm; omega
        obtain ⟨a, haN, ha_hit⟩ := exists_hit_ge G N0 M0 hd2 (by omega : 1 * N0.card < 2 * M0.card)
        let Mrem := M0 \ (G.neighborFinset a ∩ M0)
        have hMrem_le : Mrem.card ≤ 1 := by
          have h1 : Mrem.card = M0.card - (G.neighborFinset a ∩ M0).card := by
            dsimp only [Mrem]; rw [card_sdiff, inter_eq_left.mpr inter_subset_right]
          omega
        by_cases hrem0 : Mrem.card = 0
        · exact hwrap {a} (singleton_subset_iff.mpr haN) (fun m hm => by
            by_contra hno
            have hmem : m ∈ Mrem := mem_sdiff.mpr ⟨hm, fun h => hno ⟨a, mem_singleton_self _,
              (G.mem_neighborFinset a m).mp (mem_inter.mp h).1⟩⟩
            rw [card_eq_zero.mp hrem0] at hmem; exact notMem_empty m hmem) (by rw [if_neg hnot_cond]; simp)
        · obtain ⟨m', hm'⟩ := card_eq_one.mp (by omega : Mrem.card = 1)
          have hm'M : m' ∈ M0 := (mem_sdiff.mp (hm' ▸ mem_singleton_self m')).1
          have hdm' : 1 ≤ (G.neighborFinset m' ∩ N0).card := by have := hd2 m' hm'M; omega
          obtain ⟨a', ha'⟩ := card_pos.mp hdm'
          refine hwrap {a, a'} (insert_subset haN (singleton_subset_iff.mpr (mem_inter.mp ha').2)) (fun m hm => ?_)
            (by rw [if_neg hnot_cond]; exact (card_insert_le _ _).trans (by simp))
          by_cases hma : m ∈ G.neighborFinset a ∩ M0
          · exact ⟨a, mem_insert_self _ _, (G.mem_neighborFinset a m).mp (mem_inter.mp hma).1⟩
          · have hm_rem : m ∈ Mrem := mem_sdiff.mpr ⟨hm, hma⟩
            rw [hm', mem_singleton] at hm_rem; subst hm_rem
            exact ⟨a', mem_insert_of_mem (mem_singleton_self _), ((G.mem_neighborFinset m a').mp (mem_inter.mp ha').1).symm⟩

private lemma conn_dom_deg4_sub2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hCconn : (G.induce (C : Set V)).Connected) (w0 : V) (hw0 : w0 ∈ C)
    (hC9 : C.card ≤ 9) (hdegC : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ C).card) :
    ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 3 ∧ IsConnectedSet G D ∧
      ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
  classical
  by_cases hC8 : C.card ≤ 8
  · obtain ⟨D, hDC, hw0D, hDc, hDconn, hDdom⟩ := conn_dom_deg4_le8 G C w0 hw0 hC8 hdegC
    exact ⟨D, hDC, hw0D, by split_ifs at hDc <;> omega, hDconn, hDdom⟩
  · have hC9e : C.card = 9 := by omega
    let N0 := G.neighborFinset w0 ∩ C
    let M0 := (C.erase w0) \ N0
    have hN0_sub : N0 ⊆ C.erase w0 := fun x hx =>
      mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w0 x).mp (mem_inter.mp hx).1)).symm, (mem_inter.mp hx).2⟩
    have hN0_ge4 : 4 ≤ N0.card := hdegC w0 hw0
    have hM0_card : M0.card + N0.card = C.card - 1 := by
      have h1 : M0.card = (C.erase w0).card - N0.card := by dsimp only [M0]; rw [card_sdiff, inter_eq_left.mpr hN0_sub]
      have h2 : (C.erase w0).card = C.card - 1 := card_erase_of_mem hw0
      have h3 : N0.card ≤ (C.erase w0).card := card_le_card hN0_sub
      omega
    have hM0_le4 : M0.card ≤ 4 := by omega
    have hpart_C : ∀ v ∈ C, v = w0 ∨ v ∈ N0 ∨ v ∈ M0 := fun v hv => by
      by_cases hvw : v = w0; exact Or.inl hvw
      by_cases hvN : v ∈ N0; exact Or.inr (Or.inl hvN)
      exact Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hv⟩, hvN⟩))
    have hfinish_D : ∀ D : Finset V, D ⊆ C → w0 ∈ D → IsConnectedSet G D →
        (∀ v ∈ N0, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) →
        (∃ covM : Finset V, covM ⊆ M0 ∧ D.card + (M0.card - covM.card) ≤ 3 ∧
          (∀ m ∈ covM, m ∈ D ∨ ∃ d ∈ D, G.Adj d m)) →
        ∃ D' ⊆ C, w0 ∈ D' ∧ D'.card ≤ 3 ∧ IsConnectedSet G D' ∧
          ∀ v ∈ C, v ∈ D' ∨ ∃ d ∈ D', G.Adj d v := by
      intro D hDC hw0D hDconn hN0cov ⟨covM, hcovM_sub, hbud, hcovM⟩
      have hU_sub : C.filter (fun v => v ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d v) ⊆ M0 \ covM := fun v hv => by
        have hvC := (mem_filter.mp hv).1
        have hvND := (mem_filter.mp hv).2.1
        have hvNo := (mem_filter.mp hv).2.2
        rcases hpart_C v hvC with rfl | hvN | hvM
        · exact absurd hw0D hvND
        · exfalso; rcases hN0cov v hvN with h | ⟨d, hdD, hdv⟩
          · exact hvND h
          · exact hvNo d hdD hdv
        · refine mem_sdiff.mpr ⟨hvM, fun hmc => ?_⟩
          rcases hcovM v hmc with h | ⟨d, hdD, hdv⟩
          · exact hvND h
          · exact hvNo d hdD hdv
      have hU_le : (C.filter (fun v => v ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d v)).card ≤ M0.card - covM.card := by
        have h1 := card_le_card hU_sub
        have h2 : (M0 \ covM).card = M0.card - covM.card := by rw [card_sdiff, inter_eq_left.mpr hcovM_sub]
        omega
      obtain ⟨D', hD'C, hw0D', hD'c, hD'conn, hD'dom⟩ :=
        extend_cds_s6 G C hCconn w0 hw0 _ D hDC hw0D hDconn hU_le
      exact ⟨D', hD'C, hw0D', by omega, hD'conn, hD'dom⟩
    let Sreach := M0.filter (fun m => ∃ a ∈ N0, G.Adj a m)
    by_cases hc1 : ∃ a ∈ N0, 3 ≤ (G.neighborFinset a ∩ M0).card
    · obtain ⟨a, haN, ha3⟩ := hc1
      have hDconn : IsConnectedSet G ({w0, a} : Finset V) :=
        isConnectedSet_pair_s6 G ((G.mem_neighborFinset w0 a).mp (mem_inter.mp haN).1)
      refine hfinish_D {w0, a} (insert_subset hw0 (singleton_subset_iff.mpr (inter_subset_right haN)))
        (mem_insert_self _ _) hDconn
        (fun v hv => Or.inr ⟨w0, mem_insert_self _ _, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hv).1⟩)
        ⟨G.neighborFinset a ∩ M0, inter_subset_right, by
           have hDc : ({w0, a} : Finset V).card ≤ 2 := by
             have := card_insert_le w0 ({a} : Finset V); rw [card_singleton] at this; omega
           have hcov_le : (G.neighborFinset a ∩ M0).card ≤ M0.card := card_le_card inter_subset_right
           omega,
         fun m hm => Or.inr ⟨a, mem_insert_of_mem (mem_singleton_self _), (G.mem_neighborFinset a m).mp (mem_inter.mp hm).1⟩⟩
    · push Not at hc1
      have hwrap : ∀ K : Finset V, K ⊆ N0 → (∀ m ∈ M0, ∃ a ∈ K, G.Adj a m) →
          K.card ≤ 2 → ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 3 ∧ IsConnectedSet G D ∧
            ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
        intro K hKN hKdom hKc
        refine ⟨insert w0 K, insert_subset hw0 (hKN.trans inter_subset_right), mem_insert_self _ _,
          (card_insert_le _ _).trans (by omega),
          connected_star_k1 G w0 K (fun a ha => (G.mem_neighborFinset w0 a).mp (mem_inter.mp (hKN ha)).1),
          fun v hv => ?_⟩
        by_cases hvw : v = w0; exact Or.inl (hvw ▸ mem_insert_self _ _)
        by_cases hvN : v ∈ N0
        · exact Or.inr ⟨w0, mem_insert_self _ _, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hvN).1⟩
        · have hvM : v ∈ M0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hv⟩, hvN⟩
          obtain ⟨a, haK, ham⟩ := hKdom v hvM
          exact Or.inr ⟨a, mem_insert_of_mem haK, ham⟩
      have hM0_deg : ∀ m ∈ M0, 4 - (M0.card - 1) ≤ (G.neighborFinset m ∩ N0).card := fun m hm => by
        have hmC : m ∈ C := (mem_erase.mp (mem_sdiff.mp hm).1).2
        have hsub : G.neighborFinset m ∩ C ⊆ (G.neighborFinset m ∩ N0) ∪ M0.erase m := fun x hx => by
          have hxC := (mem_inter.mp hx).2
          by_cases hxw : x = w0
          · exfalso; rw [hxw] at hx
            exact (mem_sdiff.mp hm).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 m).mpr ((G.mem_neighborFinset m w0).mp (mem_inter.mp hx).1).symm, hmC⟩)
          · by_cases hxN : x ∈ N0
            · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hx).1, hxN⟩)
            · exact mem_union_right _ (mem_erase.mpr ⟨((G.mem_neighborFinset m x).mp (mem_inter.mp hx).1).ne.symm,
                mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxw, hxC⟩, hxN⟩⟩)
        have h1 := (card_le_card hsub).trans (card_union_le _ _)
        rw [card_erase_of_mem hm] at h1
        have h2 := hdegC m hmC
        omega
      by_cases hM0_le3 : M0.card ≤ 3
      · by_cases hM0c0 : M0.card = 0
        · exact hwrap ∅ (empty_subset _) (fun m hm => by rw [card_eq_zero.mp hM0c0] at hm; exact absurd hm (notMem_empty m)) (by simp)
        by_cases hM0c1 : M0.card = 1
        · obtain ⟨m, hm⟩ := card_eq_one.mp hM0c1
          have hdm : 1 ≤ (G.neighborFinset m ∩ N0).card := by have := hM0_deg m (hm ▸ mem_singleton_self m); omega
          obtain ⟨a, ha⟩ := card_pos.mp hdm
          exact hwrap {a} (singleton_subset_iff.mpr (mem_inter.mp ha).2) (fun x hx => by
            rw [hm, mem_singleton] at hx; rw [hx]
            exact ⟨a, mem_singleton_self _, ((G.mem_neighborFinset m a).mp (mem_inter.mp ha).1).symm⟩) (by simp)
        by_cases hM0c2 : M0.card = 2
        · obtain ⟨m1, m2, hm12, hM0eq⟩ := card_eq_two.mp hM0c2
          have hd3 : ∀ m ∈ M0, 3 ≤ (G.neighborFinset m ∩ N0).card := fun m hm => by
            have := hM0_deg m hm; have : M0.card = 2 := hM0c2; omega
          have hm1d : 1 ≤ (G.neighborFinset m1 ∩ N0).card := by have := hd3 m1 (hM0eq ▸ mem_insert_self _ _); omega
          have hm2d : 1 ≤ (G.neighborFinset m2 ∩ N0).card := by have := hd3 m2 (hM0eq ▸ mem_insert_of_mem (mem_singleton_self _)); omega
          obtain ⟨a1, ha1⟩ := card_pos.mp hm1d
          obtain ⟨a2, ha2⟩ := card_pos.mp hm2d
          have ha1N : a1 ∈ N0 := (mem_inter.mp ha1).2
          have ha2N : a2 ∈ N0 := (mem_inter.mp ha2).2
          have ha1m1 : G.Adj a1 m1 := ((G.mem_neighborFinset m1 a1).mp (mem_inter.mp ha1).1).symm
          have ha2m2 : G.Adj a2 m2 := ((G.mem_neighborFinset m2 a2).mp (mem_inter.mp ha2).1).symm
          by_cases heq : a1 = a2
          · exact hwrap {a1} (singleton_subset_iff.mpr ha1N) (fun m hm => by
              rw [hM0eq] at hm; rcases mem_insert.mp hm with rfl | hm'
              · exact ⟨a1, mem_singleton_self _, ha1m1⟩
              · rw [mem_singleton.mp hm']; exact ⟨a1, mem_singleton_self _, heq ▸ ha2m2⟩) (by simp)
          · exact hwrap {a1, a2} (insert_subset ha1N (singleton_subset_iff.mpr ha2N)) (fun m hm => by
              rw [hM0eq] at hm; rcases mem_insert.mp hm with rfl | hm'
              · exact ⟨a1, mem_insert_self _ _, ha1m1⟩
              · rw [mem_singleton.mp hm']; exact ⟨a2, mem_insert_of_mem (mem_singleton_self _), ha2m2⟩)
              (by have := card_insert_le a1 ({a2} : Finset V); rw [card_singleton] at this; omega)
        · have hM3 : M0.card = 3 := by omega
          have hd2 : ∀ m ∈ M0, 2 ≤ (G.neighborFinset m ∩ N0).card := fun m hm => by have := hM0_deg m hm; omega
          have hineq : 1 * N0.card < 2 * M0.card := by omega
          obtain ⟨a, haN, ha_hit⟩ := exists_hit_ge G N0 M0 hd2 hineq
          let Mrem := M0 \ (G.neighborFinset a ∩ M0)
          have hMrem_le : Mrem.card ≤ 1 := by
            have h1 : Mrem.card = M0.card - (G.neighborFinset a ∩ M0).card := by
              dsimp only [Mrem]; rw [card_sdiff, inter_eq_left.mpr inter_subset_right]
            omega
          by_cases hrem0 : Mrem.card = 0
          · exact hwrap {a} (singleton_subset_iff.mpr haN) (fun m hm => by
              by_contra hno
              have hmem : m ∈ Mrem := mem_sdiff.mpr ⟨hm, fun h => hno ⟨a, mem_singleton_self _,
                (G.mem_neighborFinset a m).mp (mem_inter.mp h).1⟩⟩
              rw [card_eq_zero.mp hrem0] at hmem; exact notMem_empty m hmem) (by simp)
          · obtain ⟨m', hm'⟩ := card_eq_one.mp (by omega : Mrem.card = 1)
            have hm'M : m' ∈ M0 := (mem_sdiff.mp (hm' ▸ mem_singleton_self m')).1
            have hdm' : 1 ≤ (G.neighborFinset m' ∩ N0).card := by have := hd2 m' hm'M; omega
            obtain ⟨a', ha'⟩ := card_pos.mp hdm'
            refine hwrap {a, a'} (insert_subset haN (singleton_subset_iff.mpr (mem_inter.mp ha').2)) (fun m hm => ?_)
              (by have := card_insert_le a ({a'} : Finset V); rw [card_singleton] at this; omega)
            by_cases hma : m ∈ G.neighborFinset a ∩ M0
            · exact ⟨a, mem_insert_self _ _, (G.mem_neighborFinset a m).mp (mem_inter.mp hma).1⟩
            · have hm_rem : m ∈ Mrem := mem_sdiff.mpr ⟨hm, hma⟩
              rw [hm', mem_singleton] at hm_rem; subst hm_rem
              exact ⟨a', mem_insert_of_mem (mem_singleton_self _), ((G.mem_neighborFinset m a').mp (mem_inter.mp ha').1).symm⟩
      · have hM0_4 : M0.card = 4 := by omega
        have hN0_4 : N0.card = 4 := by omega
        by_cases hc2 : ∃ a1 ∈ N0, ∃ a2 ∈ N0, 4 ≤ ((G.neighborFinset a1 ∪ G.neighborFinset a2) ∩ M0).card
        · obtain ⟨a1, ha1N, a2, ha2N, ha4⟩ := hc2
          have hDconn : IsConnectedSet G ({w0, a1, a2} : Finset V) := by
            have h1 := isConnectedSet_pair_s6 G ((G.mem_neighborFinset w0 a2).mp (mem_inter.mp ha2N).1)
            have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w0 _)
              ((G.mem_neighborFinset w0 a1).mp (mem_inter.mp ha1N).1).symm
            convert h2 using 1; ext t; simp only [mem_insert, mem_singleton]; tauto
          refine hfinish_D {w0, a1, a2}
            (insert_subset hw0 (insert_subset (inter_subset_right ha1N) (singleton_subset_iff.mpr (inter_subset_right ha2N))))
            (mem_insert_self _ _) hDconn
            (fun v hv => Or.inr ⟨w0, mem_insert_self _ _, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hv).1⟩)
            ⟨(G.neighborFinset a1 ∪ G.neighborFinset a2) ∩ M0, inter_subset_right, by
               have hDc : ({w0, a1, a2} : Finset V).card ≤ 3 := by
                 have h1 := card_insert_le w0 ({a1, a2} : Finset V); have h2 := card_insert_le a1 ({a2} : Finset V)
                 simp at h2; omega
               have hcov_le : ((G.neighborFinset a1 ∪ G.neighborFinset a2) ∩ M0).card ≤ M0.card := card_le_card inter_subset_right
               rw [hM0_4] at hcov_le; omega,
             fun m hm => by
               rcases mem_union.mp (mem_inter.mp hm).1 with h1 | h2
               · exact Or.inr ⟨a1, mem_insert_of_mem (mem_insert_self _ _), (G.mem_neighborFinset a1 m).mp h1⟩
               · exact Or.inr ⟨a2, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), (G.mem_neighborFinset a2 m).mp h2⟩⟩
        · push Not at hc2
          by_cases hc3 : ∃ x ∈ Sreach, 4 ≤ (insert x (G.neighborFinset x ∩ M0)).card
          · obtain ⟨x, hxS, hx4⟩ := hc3
            have hxM : x ∈ M0 := (mem_filter.mp hxS).1
            obtain ⟨a, haN, hax⟩ := (mem_filter.mp hxS).2
            have hDconn : IsConnectedSet G ({w0, a, x} : Finset V) := by
              have h1 := isConnectedSet_pair_s6 G ((G.mem_neighborFinset w0 a).mp (mem_inter.mp haN).1)
              have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self a)) hax.symm
              convert h2 using 1; ext t; simp only [mem_insert, mem_singleton]; tauto
            refine hfinish_D {w0, a, x}
              (insert_subset hw0 (insert_subset (inter_subset_right haN) (singleton_subset_iff.mpr ((mem_erase.mp (mem_sdiff.mp hxM).1).2))))
              (mem_insert_self _ _) hDconn
              (fun v hv => Or.inr ⟨w0, mem_insert_self _ _, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hv).1⟩)
              ⟨insert x (G.neighborFinset x ∩ M0), insert_subset hxM inter_subset_right, by
                 have hDc : ({w0, a, x} : Finset V).card ≤ 3 := by
                   have h1 := card_insert_le w0 ({a, x} : Finset V); have h2 := card_insert_le a ({x} : Finset V)
                   simp at h2; omega
                 have hcov_le : (insert x (G.neighborFinset x ∩ M0)).card ≤ M0.card := card_le_card (insert_subset hxM inter_subset_right)
                 rw [hM0_4] at hcov_le; omega,
               fun m hm => by
                 rcases mem_insert.mp hm with rfl | hm'
                 · exact Or.inl (by simp)
                 · exact Or.inr ⟨x, by simp, (G.mem_neighborFinset x m).mp (mem_inter.mp hm').1⟩⟩
          · push Not at hc3
            exfalso
            by_cases hfar : (M0 \ Sreach).Nonempty
            · obtain ⟨x₀, hx₀far⟩ := hfar
              have hx₀M : x₀ ∈ M0 := (mem_sdiff.mp hx₀far).1
              have hx₀C : x₀ ∈ C := (mem_erase.mp (mem_sdiff.mp hx₀M).1).2
              let Cov0 := insert w0 (N0 ∪ Sreach)
              have hCov0_sub : Cov0 ⊆ C := insert_subset hw0 (union_subset inter_subset_right
                (fun m hm => (mem_erase.mp (mem_sdiff.mp (mem_filter.mp hm).1).1).2))
              have hx₀NCov : x₀ ∉ Cov0 := fun h => by
                rcases mem_insert.mp h with h1 | h2
                · exact (mem_erase.mp (mem_sdiff.mp hx₀M).1).1 h1
                · rcases mem_union.mp h2 with hN | hS
                  · exact (mem_sdiff.mp hx₀M).2 hN
                  · exact (mem_sdiff.mp hx₀far).2 hS
              obtain ⟨y, hyCov, x, hxC, hxNCov, hyx⟩ :=
                exists_edge_leaving_sub_s6 G C Cov0 hCconn hCov0_sub (mem_insert_self _ _) hx₀C hx₀NCov
              have hx_ne_w : x ≠ w0 := fun h => hxNCov (h ▸ mem_insert_self _ _)
              have hx_nN : x ∉ N0 := fun h => hxNCov (mem_insert_of_mem (mem_union_left _ h))
              have hxM : x ∈ M0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hx_ne_w, hxC⟩, hx_nN⟩
              have hx_nS : x ∉ Sreach := fun h => hxNCov (mem_insert_of_mem (mem_union_right _ h))
              have hyS : y ∈ Sreach := by
                rcases mem_insert.mp hyCov with hyw | hy2
                · rw [hyw] at hyx
                  exact absurd ((G.mem_neighborFinset w0 x).mpr hyx) fun h => hx_nN (mem_inter.mpr ⟨h, hxC⟩)
                · rcases mem_union.mp hy2 with hyN | hyS
                  · exact absurd (mem_filter.mpr ⟨hxM, y, hyN, hyx⟩) hx_nS
                  · exact hyS
              obtain ⟨a, haN, hay⟩ := (mem_filter.mp hyS).2
              have hx_sub : G.neighborFinset x ∩ C ⊆ G.neighborFinset x ∩ M0 := fun t ht => by
                have htC := (mem_inter.mp ht).2
                have hxt := (G.mem_neighborFinset x t).mp (mem_inter.mp ht).1
                rcases hpart_C t htC with htw | htN | htM
                · rw [htw] at hxt
                  exact absurd ((G.mem_neighborFinset w0 x).mpr hxt.symm) fun h => hx_nN (mem_inter.mpr ⟨h, hxC⟩)
                · exact absurd (mem_filter.mpr ⟨hxM, t, htN, hxt.symm⟩) hx_nS
                · exact mem_inter.mpr ⟨(mem_inter.mp ht).1, htM⟩
              have hx_M0_ge4 : 4 ≤ (G.neighborFinset x ∩ M0).card := (hdegC x hxC).trans (card_le_card hx_sub)
              have hx_n_self : x ∉ G.neighborFinset x ∩ M0 := fun h => G.irrefl ((G.mem_neighborFinset x x).mp (mem_inter.mp h).1)
              have hx5 : 5 ≤ (insert x (G.neighborFinset x ∩ M0)).card := by
                rw [card_insert_of_notMem hx_n_self]; omega
              have hcov_le : (insert x (G.neighborFinset x ∩ M0)).card ≤ M0.card := card_le_card (insert_subset hxM inter_subset_right)
              rw [hM0_4] at hcov_le
              omega
            · rw [not_nonempty_iff_eq_empty] at hfar
              have hM0_sub_S : M0 ⊆ Sreach := fun m hm => by
                by_contra hmS; have : m ∈ M0 \ Sreach := mem_sdiff.mpr ⟨hm, hmS⟩
                rw [hfar] at this; exact notMem_empty m this
              have hm_N0_ge2 : ∀ m ∈ M0, 2 ≤ (G.neighborFinset m ∩ N0).card := fun m hm => by
                have hmS := hM0_sub_S hm
                have hmC : m ∈ C := (mem_erase.mp (mem_sdiff.mp hm).1).2
                have hm_M0_le2 : (G.neighborFinset m ∩ M0).card ≤ 2 := by
                  have h4 := hc3 m hmS
                  have hnm : m ∉ G.neighborFinset m ∩ M0 := fun h => G.irrefl ((G.mem_neighborFinset m m).mp (mem_inter.mp h).1)
                  rw [card_insert_of_notMem hnm] at h4; omega
                have hsub : G.neighborFinset m ∩ C ⊆ (G.neighborFinset m ∩ N0) ∪ (G.neighborFinset m ∩ M0) := fun t ht => by
                  rcases hpart_C t (mem_inter.mp ht).2 with htw | htN | htM
                  · have hm1 := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
                    rw [htw] at hm1
                    exact absurd ((G.mem_neighborFinset w0 m).mpr hm1.symm) fun h => (mem_sdiff.mp hm).2 (mem_inter.mpr ⟨h, hmC⟩)
                  · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
                  · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htM⟩)
                have h1 := (card_le_card hsub).trans (card_union_le _ _)
                have h2 := hdegC m hmC
                omega
              have hex_a1 : ∃ a1 ∈ N0, (G.neighborFinset a1 ∩ M0).card = 2 := by
                by_contra hno1; push Not at hno1
                have hle1 : ∀ a ∈ N0, (G.neighborFinset a ∩ M0).card ≤ 1 := fun a ha => by
                  have h2 := hc1 a ha; have hne := hno1 a ha; omega
                have hsw : ∑ m ∈ M0, (G.neighborFinset m ∩ N0).card = ∑ a ∈ N0, (G.neighborFinset a ∩ M0).card := by
                  have hL : ∑ m ∈ M0, (G.neighborFinset m ∩ N0).card = ∑ m ∈ M0, ∑ a ∈ N0, if G.Adj m a then 1 else 0 :=
                    sum_congr rfl fun m _ => by rw [← card_filter]; congr 1; ext a; simp [mem_inter, G.mem_neighborFinset, and_comm]
                  have hR : ∑ a ∈ N0, (G.neighborFinset a ∩ M0).card = ∑ a ∈ N0, ∑ m ∈ M0, if G.Adj m a then 1 else 0 :=
                    sum_congr rfl fun a _ => by rw [← card_filter]; congr 1; ext m; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
                  rw [hL, hR, sum_comm]
                have hlb : 2 * M0.card ≤ ∑ m ∈ M0, (G.neighborFinset m ∩ N0).card := by
                  calc 2 * M0.card = ∑ _m ∈ M0, 2 := by simp [mul_comm]
                    _ ≤ _ := sum_le_sum hm_N0_ge2
                have hub : ∑ a ∈ N0, (G.neighborFinset a ∩ M0).card ≤ N0.card := by
                  calc ∑ a ∈ N0, (G.neighborFinset a ∩ M0).card ≤ ∑ _a ∈ N0, 1 := sum_le_sum hle1
                    _ = N0.card := by simp
                omega
              obtain ⟨a1, ha1N, ha1_2⟩ := hex_a1
              let Mrem := M0 \ (G.neighborFinset a1 ∩ M0)
              have hMrem_card : Mrem.card = M0.card - 2 := by
                dsimp only [Mrem]; rw [card_sdiff, inter_eq_left.mpr inter_subset_right, ha1_2]
              have h_one_rem : ∀ a ∈ N0.erase a1, (G.neighborFinset a ∩ Mrem).card ≤ 1 := fun a ha => by
                have haN := (mem_erase.mp ha).2
                have h3 := hc2 a1 ha1N a haN
                have hun : (G.neighborFinset a1 ∩ M0) ∪ (G.neighborFinset a ∩ Mrem) = (G.neighborFinset a1 ∪ G.neighborFinset a) ∩ M0 := by
                  ext m; simp only [Mrem, mem_union, mem_inter, mem_sdiff]
                  constructor
                  · rintro (⟨h1, hM⟩ | ⟨h2, hM, _⟩); exact ⟨Or.inl h1, hM⟩; exact ⟨Or.inr h2, hM⟩
                  · rintro ⟨h1 | h2, hM⟩; exact Or.inl ⟨h1, hM⟩
                    by_cases h1' : m ∈ G.neighborFinset a1; exact Or.inl ⟨h1', hM⟩
                    exact Or.inr ⟨h2, hM, fun h => h1' h.1⟩
                have hdj : Disjoint (G.neighborFinset a1 ∩ M0) (G.neighborFinset a ∩ Mrem) :=
                  Finset.disjoint_left.mpr fun m h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 h1
                have hc := congrArg Finset.card hun
                rw [card_union_of_disjoint hdj, ha1_2] at hc; omega
              have hm_rem_N0 : ∀ m ∈ Mrem, 2 ≤ (G.neighborFinset m ∩ N0.erase a1).card := fun m hm => by
                have hmM : m ∈ M0 := (mem_sdiff.mp hm).1
                have hma1 : ¬ G.Adj a1 m := fun h => (mem_sdiff.mp hm).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a1 m).mpr h, hmM⟩)
                have heq : G.neighborFinset m ∩ N0.erase a1 = G.neighborFinset m ∩ N0 := by
                  ext a; simp only [mem_inter, mem_erase, G.mem_neighborFinset]
                  exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, fun heq => hma1 (heq ▸ h1.symm), h3⟩⟩
                rw [heq]; exact hm_N0_ge2 m hmM
              have hsw_rem : ∑ m ∈ Mrem, (G.neighborFinset m ∩ N0.erase a1).card =
                  ∑ a ∈ N0.erase a1, (G.neighborFinset a ∩ Mrem).card := by
                have hL : ∑ m ∈ Mrem, (G.neighborFinset m ∩ N0.erase a1).card =
                    ∑ m ∈ Mrem, ∑ a ∈ N0.erase a1, if G.Adj m a then 1 else 0 :=
                  sum_congr rfl fun m _ => by rw [← card_filter]; congr 1; ext a; simp [mem_inter, G.mem_neighborFinset, and_comm]
                have hR : ∑ a ∈ N0.erase a1, (G.neighborFinset a ∩ Mrem).card =
                    ∑ a ∈ N0.erase a1, ∑ m ∈ Mrem, if G.Adj m a then 1 else 0 :=
                  sum_congr rfl fun a _ => by rw [← card_filter]; congr 1; ext m; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
                rw [hL, hR, sum_comm]
              have hlb_rem : 2 * Mrem.card ≤ ∑ m ∈ Mrem, (G.neighborFinset m ∩ N0.erase a1).card := by
                calc 2 * Mrem.card = ∑ _m ∈ Mrem, 2 := by simp [mul_comm]
                  _ ≤ _ := sum_le_sum hm_rem_N0
              have hub_rem : ∑ a ∈ N0.erase a1, (G.neighborFinset a ∩ Mrem).card ≤ (N0.erase a1).card := by
                calc ∑ a ∈ N0.erase a1, (G.neighborFinset a ∩ Mrem).card ≤ ∑ _a ∈ N0.erase a1, 1 := sum_le_sum h_one_rem
                  _ = (N0.erase a1).card := by simp
              rw [card_erase_of_mem ha1N, hN0_4] at hub_rem
              rw [hMrem_card, hM0_4] at hlb_rem
              rw [hsw_rem] at hlb_rem
              omega

private lemma conn_dom_deg5_13 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hCconn : (G.induce (C : Set V)).Connected) (w0 : V) (hw0 : w0 ∈ C)
    (hC13 : C.card = 13) (hdegC : ∀ v ∈ C, 5 ≤ (G.neighborFinset v ∩ C).card) :
    ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 6 ∧ IsConnectedSet G D ∧
      ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
  let N0 := G.neighborFinset w0 ∩ C
  let M0 := (C.erase w0) \ N0
  have hN0_sub : N0 ⊆ C.erase w0 := fun x hx =>
    mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w0 x).mp (mem_inter.mp hx).1)).symm, (mem_inter.mp hx).2⟩
  have hN0_ge5 : 5 ≤ N0.card := hdegC w0 hw0
  have hM0_card : M0.card + N0.card = 12 := by
    have h1 : M0.card = (C.erase w0).card - N0.card := by dsimp only [M0]; rw [card_sdiff, inter_eq_left.mpr hN0_sub]
    have h2 : (C.erase w0).card = 12 := by rw [card_erase_of_mem hw0, hC13]
    have h3 : N0.card ≤ (C.erase w0).card := card_le_card hN0_sub
    omega
  by_cases hM4 : M0.card ≤ 4
  · obtain ⟨D, hDC, hw0D, hDc, hDconn, hDdom⟩ := extend_cds_s6 G C hCconn w0 hw0 M0.card {w0}
      (singleton_subset_iff.mpr hw0) (mem_singleton_self _) (isConnectedSet_singleton G w0) (by
        have hsub : C.filter (fun v => v ∉ ({w0} : Finset V) ∧ ∀ d ∈ ({w0} : Finset V), ¬ G.Adj d v) ⊆ M0 := by
          intro v hv
          have hvC := (mem_filter.mp hv).1; have hvne := (mem_filter.mp hv).2.1; have hvno := (mem_filter.mp hv).2.2
          exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hvne (h ▸ mem_singleton_self _), hvC⟩,
            fun hvN => hvno w0 (mem_singleton_self _) ((G.mem_neighborFinset w0 v).mp (mem_inter.mp hvN).1)⟩
        exact card_le_card hsub)
    exact ⟨D, hDC, hw0D, by rw [card_singleton] at hDc; omega, hDconn, hDdom⟩
  · have hM_ge5 : 5 ≤ M0.card := by omega
    have hM_le7 : M0.card ≤ 7 := by omega
    have hpart_C : ∀ v ∈ C, v = w0 ∨ v ∈ N0 ∨ v ∈ M0 := fun v hv => by
      by_cases hvw : v = w0; exact Or.inl hvw
      by_cases hvN : v ∈ N0; exact Or.inr (Or.inl hvN)
      exact Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hv⟩, hvN⟩))
    have hfinish_D : ∀ D : Finset V, D ⊆ C → w0 ∈ D → IsConnectedSet G D →
        (∀ v ∈ N0, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) →
        (∃ covM : Finset V, covM ⊆ M0 ∧ D.card + (M0.card - covM.card) ≤ 6 ∧
          (∀ m ∈ covM, m ∈ D ∨ ∃ d ∈ D, G.Adj d m)) →
        ∃ D' ⊆ C, w0 ∈ D' ∧ D'.card ≤ 6 ∧
          IsConnectedSet G D' ∧ ∀ v ∈ C, v ∈ D' ∨ ∃ d ∈ D', G.Adj d v := by
      intro D hDC hw0D hDconn hN0cov ⟨covM, hcovM_sub, hbud, hcovM⟩
      have hU_sub : C.filter (fun v => v ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d v) ⊆ M0 \ covM := fun v hv => by
        have hvC := (mem_filter.mp hv).1; have hvND := (mem_filter.mp hv).2.1; have hvNo := (mem_filter.mp hv).2.2
        rcases hpart_C v hvC with rfl | hvN | hvM
        · exact absurd hw0D hvND
        · exfalso; rcases hN0cov v hvN with h | ⟨d, hdD, hdv⟩; exact hvND h; exact hvNo d hdD hdv
        · refine mem_sdiff.mpr ⟨hvM, fun hmc => ?_⟩
          rcases hcovM v hmc with h | ⟨d, hdD, hdv⟩; exact hvND h; exact hvNo d hdD hdv
      have hU_le : (C.filter (fun v => v ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d v)).card ≤ M0.card - covM.card := by
        have h1 := card_le_card hU_sub
        have h2 : (M0 \ covM).card = M0.card - covM.card := by rw [card_sdiff, inter_eq_left.mpr hcovM_sub]
        omega
      obtain ⟨D', hD'C, hw0D', hD'c, hD'conn, hD'dom⟩ := extend_cds_s6 G C hCconn w0 hw0 _ D hDC hw0D hDconn hU_le
      exact ⟨D', hD'C, hw0D', by omega, hD'conn, hD'dom⟩
    by_cases hc1 : ∃ a ∈ N0, 3 ≤ (G.neighborFinset a ∩ M0).card
    · obtain ⟨a, haN, ha3⟩ := hc1
      refine hfinish_D {w0, a} (insert_subset hw0 (singleton_subset_iff.mpr (inter_subset_right haN)))
        (mem_insert_self _ _) (isConnectedSet_pair_s6 G ((G.mem_neighborFinset w0 a).mp (mem_inter.mp haN).1))
        (fun v hv => Or.inr ⟨w0, mem_insert_self _ _, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hv).1⟩)
        ⟨G.neighborFinset a ∩ M0, inter_subset_right, ?_, fun m hm =>
          Or.inr ⟨a, mem_insert_of_mem (mem_singleton_self _), (G.mem_neighborFinset a m).mp (mem_inter.mp hm).1⟩⟩
      have := card_insert_le w0 ({a} : Finset V); simp at this; omega
    · let Sreach := M0.filter (fun m => ∃ a ∈ N0, G.Adj a m)
      by_cases hc3 : ∃ x ∈ Sreach, 4 ≤ (insert x (G.neighborFinset x ∩ M0)).card
      · obtain ⟨x, hxS, hx4⟩ := hc3
        have hxM : x ∈ M0 := (mem_filter.mp hxS).1
        obtain ⟨a, haN, hax⟩ := (mem_filter.mp hxS).2
        have hDconn : IsConnectedSet G ({w0, a, x} : Finset V) := by
          have h1 := isConnectedSet_pair_s6 G ((G.mem_neighborFinset w0 a).mp (mem_inter.mp haN).1)
          have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self a)) hax.symm
          convert h2 using 1; ext t; simp only [mem_insert, mem_singleton]; tauto
        have hDc : ({w0, a, x} : Finset V).card ≤ 3 := by
          have h1 := card_insert_le w0 ({a, x} : Finset V); have h2 := card_insert_le a ({x} : Finset V); simp at h2; omega
        refine hfinish_D {w0, a, x}
          (insert_subset hw0 (insert_subset (inter_subset_right haN) (singleton_subset_iff.mpr ((mem_erase.mp (mem_sdiff.mp hxM).1).2))))
          (mem_insert_self _ _) hDconn
          (fun v hv => Or.inr ⟨w0, mem_insert_self _ _, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hv).1⟩)
          ⟨insert x (G.neighborFinset x ∩ M0), insert_subset hxM inter_subset_right, by omega, fun m hm => by
            rcases mem_insert.mp hm with rfl | hm'
            · exact Or.inl (by simp)
            · exact Or.inr ⟨x, by simp, (G.mem_neighborFinset x m).mp (mem_inter.mp hm').1⟩⟩
      · by_cases hfar : (M0 \ Sreach).Nonempty
        · let Cov0 := insert w0 (N0 ∪ Sreach)
          have hCov0_sub : Cov0 ⊆ C := insert_subset hw0 (union_subset inter_subset_right
            (fun m hm => (mem_erase.mp (mem_sdiff.mp (mem_filter.mp hm).1).1).2))
          obtain ⟨x₀, hx₀far⟩ := hfar
          have hx₀M : x₀ ∈ M0 := (mem_sdiff.mp hx₀far).1
          have hx₀C : x₀ ∈ C := (mem_erase.mp (mem_sdiff.mp hx₀M).1).2
          have hx₀NCov : x₀ ∉ Cov0 := fun h => by
            rcases mem_insert.mp h with h1 | h2
            · exact (mem_erase.mp (mem_sdiff.mp hx₀M).1).1 h1
            · rcases mem_union.mp h2 with hN | hS
              · exact (mem_sdiff.mp hx₀M).2 hN
              · exact (mem_sdiff.mp hx₀far).2 hS
          obtain ⟨y, hyCov, x, hxC, hxNCov, hyx⟩ :=
            exists_edge_leaving_sub_s6 G C Cov0 hCconn hCov0_sub (mem_insert_self _ _) hx₀C hx₀NCov
          have hx_ne_w : x ≠ w0 := fun h => hxNCov (h ▸ mem_insert_self _ _)
          have hx_nN : x ∉ N0 := fun h => hxNCov (mem_insert_of_mem (mem_union_left _ h))
          have hxM : x ∈ M0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hx_ne_w, hxC⟩, hx_nN⟩
          have hx_nS : x ∉ Sreach := fun h => hxNCov (mem_insert_of_mem (mem_union_right _ h))
          have hyS : y ∈ Sreach := by
            rcases mem_insert.mp hyCov with hyw | hy2
            · rw [hyw] at hyx
              exact absurd ((G.mem_neighborFinset w0 x).mpr hyx) fun h => hx_nN (mem_inter.mpr ⟨h, hxC⟩)
            · rcases mem_union.mp hy2 with hyN | hyS
              · exact absurd (mem_filter.mpr ⟨hxM, y, hyN, hyx⟩) hx_nS
              · exact hyS
          obtain ⟨a, haN, hay⟩ := (mem_filter.mp hyS).2
          have hx_sub : G.neighborFinset x ∩ C ⊆ G.neighborFinset x ∩ M0 := fun t ht => by
            have htC := (mem_inter.mp ht).2; have hxt := (G.mem_neighborFinset x t).mp (mem_inter.mp ht).1
            rcases hpart_C t htC with htw | htN | htM
            · rw [htw] at hxt
              exact absurd ((G.mem_neighborFinset w0 x).mpr hxt.symm) fun h => hx_nN (mem_inter.mpr ⟨h, hxC⟩)
            · exact absurd (mem_filter.mpr ⟨hxM, t, htN, hxt.symm⟩) hx_nS
            · exact mem_inter.mpr ⟨(mem_inter.mp ht).1, htM⟩
          have hx_M0_ge5 : 5 ≤ (G.neighborFinset x ∩ M0).card := (hdegC x hxC).trans (card_le_card hx_sub)
          have hx_n_self : x ∉ G.neighborFinset x ∩ M0 := fun h => G.irrefl ((G.mem_neighborFinset x x).mp (mem_inter.mp h).1)
          have hx6 : 6 ≤ (insert x (G.neighborFinset x ∩ M0)).card := by
            rw [card_insert_of_notMem hx_n_self]; omega
          have hDconn : IsConnectedSet G ({w0, a, y, x} : Finset V) := by
            have h1 := isConnectedSet_singleton G x
            have h2 := isConnectedSet_insert_of_adj G h1 (mem_singleton_self x) hyx
            have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self y _) hay
            have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self a _) ((G.mem_neighborFinset w0 a).mp (mem_inter.mp haN).1)
            exact h4
          have hDc : ({w0, a, y, x} : Finset V).card ≤ 4 := by
            have h1 := card_insert_le w0 ({a, y, x} : Finset V)
            have h2 := card_insert_le a ({y, x} : Finset V)
            have h3 := card_insert_le y ({x} : Finset V); simp at h3; omega
          have hyC : y ∈ C := (mem_erase.mp (mem_sdiff.mp (mem_filter.mp hyS).1).1).2
          refine hfinish_D {w0, a, y, x}
            (insert_subset hw0 (insert_subset (inter_subset_right haN) (insert_subset hyC (singleton_subset_iff.mpr hxC))))
            (mem_insert_self _ _) hDconn
            (fun v hv => Or.inr ⟨w0, mem_insert_self _ _, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hv).1⟩)
            ⟨insert x (G.neighborFinset x ∩ M0), insert_subset hxM inter_subset_right, by omega, fun m hm => by
              rcases mem_insert.mp hm with rfl | hm'
              · exact Or.inl (by simp)
              · exact Or.inr ⟨x, by simp, (G.mem_neighborFinset x m).mp (mem_inter.mp hm').1⟩⟩
        · exfalso
          rw [not_nonempty_iff_eq_empty] at hfar; push Not at hc1 hc3
          have hM0_sub_S : M0 ⊆ Sreach := fun m hm => by
            by_contra hmS; have : m ∈ M0 \ Sreach := mem_sdiff.mpr ⟨hm, hmS⟩
            rw [hfar] at this; exact notMem_empty m this
          have hm_N0_ge3 : ∀ m ∈ M0, 3 ≤ (G.neighborFinset m ∩ N0).card := fun m hm => by
            have hmS := hM0_sub_S hm; have hmC : m ∈ C := (mem_erase.mp (mem_sdiff.mp hm).1).2
            have hm_M0_le2 : (G.neighborFinset m ∩ M0).card ≤ 2 := by
              have h4 := hc3 m hmS
              have hnm : m ∉ G.neighborFinset m ∩ M0 := fun h => G.irrefl ((G.mem_neighborFinset m m).mp (mem_inter.mp h).1)
              rw [card_insert_of_notMem hnm] at h4; omega
            have hsub : G.neighborFinset m ∩ C ⊆ (G.neighborFinset m ∩ N0) ∪ (G.neighborFinset m ∩ M0) := fun t ht => by
              rcases hpart_C t (mem_inter.mp ht).2 with htw | htN | htM
              · have hm1 := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
                rw [htw] at hm1
                exact absurd ((G.mem_neighborFinset w0 m).mpr hm1.symm) fun h => (mem_sdiff.mp hm).2 (mem_inter.mpr ⟨h, hmC⟩)
              · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
              · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htM⟩)
            have h1 := (card_le_card hsub).trans (card_union_le _ _)
            have h2 := hdegC m hmC; omega
          have hineq : 2 * N0.card < 3 * M0.card := by omega
          obtain ⟨a, haN, ha3⟩ := exists_hit_ge G N0 M0 hm_N0_ge3 hineq
          exact absurd ha3 (by have := hc1 a haN; omega)

/-! ### Section 3: `k = 5` (`a = 0`, `S.card = 5`, `6` fibers) Closure -/

theorem delZ_a0_s6_17to20 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ : ℕ} (hΔ5 : 5 ≤ Δ) (hΔ8 : Δ ≤ 8)
    (hn : Fintype.card V = 12 + Δ)
    (hrest : ∀ v : V, v ≠ z → 6 ≤ G.degree v)
    (hdz : G.degree z < 6) (hLs : Ls G < 12)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    False := by
  classical
  let fib : Fin 6 → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 6)) fib := fun i _ j _ hij =>
    Finset.disjoint_left.mpr fun w h1 h2 => by
      obtain ⟨_, e1⟩ := (mem_filter.mp h1).2; obtain ⟨_, e2⟩ := (mem_filter.mp h2).2
      exact hij (e1.symm.trans e2)
  have hfib_ne : ∀ i : Fin 6, 1 ≤ (fib i).card := fun i => by
    obtain ⟨⟨w, hwz, hwS⟩, hfw⟩ := hf i
    exact card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, hfw⟩⟩
  have hunion_eq : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
    ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hwz : w = z; exact Or.inr (Or.inl hwz)
    by_cases hwS : w ∈ S; exact Or.inr (Or.inr hwS)
    exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
  have hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S) := Finset.disjoint_left.mpr fun w hw1 hw2 => by
    obtain ⟨_, _, hw1⟩ := mem_biUnion.mp hw1
    obtain ⟨⟨hwz, hwS⟩, _⟩ := (mem_filter.mp hw1).2
    rcases mem_insert.mp hw2 with rfl | hwS'; exact hwz rfl; exact hwS hwS'
  have hsum_fib : ∑ i : Fin 6, (fib i).card = 6 + Δ := by
    have h := congrArg Finset.card hunion_eq
    rw [card_union_of_disjoint hdisj_zS, card_biUnion hfib_disj, card_insert_of_notMem hzS, card_univ] at h; omega
  let I1 : Finset (Fin 6) := Finset.univ.filter (fun i => (fib i).card = 1)
  let I2 : Finset (Fin 6) := Finset.univ.filter (fun i => 2 ≤ (fib i).card)
  have hI_disj : Disjoint I1 I2 := Finset.disjoint_left.mpr fun i h1 h2 => by
    simp only [I1, I2, mem_filter] at h1 h2; omega
  have hI_un : I1 ∪ I2 = Finset.univ := by
    ext i; simp only [mem_union, I1, I2, mem_filter, mem_univ, true_and, iff_true]; have := hfib_ne i; omega
  have hI_part : I1.card + I2.card = 6 := by
    have h1 := congrArg Finset.card hI_un
    rw [card_union_of_disjoint hI_disj, card_univ, Fintype.card_fin] at h1; omega
  let W1 : Finset V := I1.biUnion fib
  let R : Finset V := I2.biUnion fib
  have hW1_card : W1.card = I1.card := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _))]
    calc ∑ i ∈ I1, (fib i).card = ∑ _i ∈ I1, 1 := sum_congr rfl fun i hi => (mem_filter.mp hi).2
      _ = I1.card := by rw [sum_const, smul_eq_mul, mul_one]
  have hW1_R_sum : W1.card + R.card = 6 + Δ := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _)), card_biUnion (hfib_disj.subset (subset_univ _)),
        ← sum_union hI_disj, hI_un]; exact hsum_fib
  have hI2_sum : ∑ i ∈ I2, ((fib i).card - 1) = Δ := by
    have hadd : ∑ i ∈ I2, ((fib i).card - 1 + 1) = ∑ i ∈ I2, (fib i).card :=
      sum_congr rfl fun i hi => Nat.sub_add_cancel (by have := (mem_filter.mp hi).2; omega)
    have hR_def : (I2.biUnion fib).card = R.card := rfl
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← card_biUnion (hfib_disj.subset (subset_univ _)), hR_def] at hadd
    omega
  have hzW1 : z ∉ W1 := fun h => by
    simp only [W1, mem_biUnion, fib, mem_filter] at h
    obtain ⟨_, _, _, ⟨hz, _⟩, _⟩ := h; exact hz rfl
  have hzR : z ∉ R := fun h => by
    simp only [R, mem_biUnion, fib, mem_filter] at h
    obtain ⟨_, _, _, ⟨hz, _⟩, _⟩ := h; exact hz rfl
  have hdisj_W1R : Disjoint W1 R := Finset.disjoint_left.mpr fun w hw1 hw2 => by
    obtain ⟨i, hi1, hwi⟩ := mem_biUnion.mp hw1; obtain ⟨j, hj2, hwj⟩ := mem_biUnion.mp hw2
    have hij : i ≠ j := fun h => (Finset.disjoint_left.mp hI_disj) hi1 (h ▸ hj2)
    exact (Finset.disjoint_left.mp (hfib_disj (mem_univ i) (mem_univ j) hij)) hwi hwj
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
  have hW1_full : ∀ w ∈ W1, ∀ u ∈ insert z S, G.Adj w u := fun w hw => by
    simp only [W1, mem_biUnion, I1, mem_filter, mem_univ, true_and] at hw
    obtain ⟨i, hi1, hwi⟩ := hw; obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hwi).2
    have hsub : G.neighborFinset w ⊆ insert z S := fun x hx => by
      have hadj := (G.mem_neighborFinset w x).mp hx
      by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
      by_cases hxS : x ∈ S; exact mem_insert_of_mem hxS
      exfalso
      have hxi : x ∈ fib i := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
        (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩
      have := card_le_card (insert_subset hwi (singleton_subset_iff.mpr hxi))
      rw [card_pair hadj.ne] at this; omega
    have hdeg := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hcard : (G.neighborFinset w).card = (insert z S).card := by
      have h1 := card_le_card hsub; rw [card_insert_of_notMem hzS] at h1 ⊢; omega
    have heq := eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    intro u hu; rw [← heq] at hu; exact (G.mem_neighborFinset w u).mp hu
  have hR_miss_fib : ∀ i ∈ I2, ∀ r ∈ fib i, (S \ G.neighborFinset r).card ≤ (fib i).card - 1 := fun i _ r hr => by
    obtain ⟨⟨hrz, hrS⟩, hfr⟩ := (mem_filter.mp hr).2
    have hsub : G.neighborFinset r ⊆ ((fib i).erase r) ∪ insert z (G.neighborFinset r ∩ S) := fun u hu => by
      have hru : G.Adj r u := (G.mem_neighborFinset r u).mp hu
      by_cases huz : u = z; exact mem_union_right _ (huz ▸ mem_insert_self _ _)
      by_cases huS : u ∈ S; exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hu, huS⟩))
      exact mem_union_left _ (mem_erase.mpr ⟨hru.ne.symm, mem_filter.mpr ⟨mem_univ u, ⟨huz, huS⟩,
        (hno ⟨r, hrz, hrS⟩ ⟨u, huz, huS⟩ hru).symm.trans hfr⟩⟩)
    have hdeg := hrest r hrz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le _ _) _))
    rw [card_erase_of_mem hr] at h1
    have hSdiff : (S \ G.neighborFinset r).card = S.card - (G.neighborFinset r ∩ S).card := card_sdiff
    have hleS : (G.neighborFinset r ∩ S).card ≤ S.card := card_le_card inter_subset_right
    omega
  have hR_miss_fib_nz : ∀ i ∈ I2, ∀ r ∈ fib i, ¬ G.Adj z r → (S \ G.neighborFinset r).card ≤ (fib i).card - 2 :=
    fun i _ r hr hnz => by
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
  have htwo_dom : ∀ U : Finset V, U ⊆ S → 2 ≤ U.card →
      ∀ i ∈ I2, (fib i).card = 2 → ∀ v ∈ fib i, ∃ u ∈ U, G.Adj u v := by
    intro U hUS hU2 i hi hfi2 v hv
    by_contra hnoU; push Not at hnoU
    have hsub : U ⊆ S \ G.neighborFinset v := fun u hu =>
      mem_sdiff.mpr ⟨hUS hu, fun h => hnoU u hu ((G.mem_neighborFinset v u).mp h).symm⟩
    have h1 := card_le_card hsub; have h2 := hR_miss_fib i hi v hv; omega
  by_cases hW1_ne : W1.Nonempty
  · obtain ⟨w₁, hw₁W1⟩ := hW1_ne
    have hW1_sub_z : W1 ⊆ G.neighborFinset z := fun w hw => (G.mem_neighborFinset z w).mpr (hW1_full w hw z (mem_insert_self _ _)).symm
    have hI2_pos : 1 ≤ I2.card := by
      have := card_le_card hW1_sub_z; rw [G.card_neighborFinset_eq_degree] at this; omega
    have hRz_le : (R ∩ G.neighborFinset z).card ≤ I2.card - 1 := by
      have hdj : Disjoint W1 (R ∩ G.neighborFinset z) := hdisj_W1R.mono_right inter_subset_left
      have hsub : W1 ∪ (R ∩ G.neighborFinset z) ⊆ G.neighborFinset z := union_subset hW1_sub_z inter_subset_right
      have := card_le_card hsub; rw [card_union_of_disjoint hdj, G.card_neighborFinset_eq_degree] at this; omega
    by_cases hlow : ∀ i ∈ I2, (fib i).card ≤ 4 ∨ ∀ r ∈ fib i, 2 ≤ (G.neighborFinset r ∩ S).card
    · have hsum_lt : ∑ v ∈ R, ((S \ G.neighborFinset v).powersetCard 2).card < (Δ - 2) * (S.powersetCard 2).card := by
        rw [card_powersetCard, hScard]
        have hconv : ∀ p, 1 ≤ p → p ≤ 3 → (p + 1) * Nat.choose (p - 1) 2 ≤ 6 * (p - 1) := fun p hp1 hp3 => by
          interval_cases p <;> decide
        have h1 : ∀ v ∈ R, ((S \ G.neighborFinset v).powersetCard 2).card ≤
            (if v ∈ R ∩ G.neighborFinset z then 3 else 0) +
            ∑ i ∈ I2, if v ∈ fib i then (if (fib i).card ≤ 4 then Nat.choose ((fib i).card - 2) 2 else 3) else 0 := fun v hv => by
          obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
          have hfi2 : 2 ≤ (fib i).card := (mem_filter.mp hi).2
          have hsingle : (∑ j ∈ I2, if v ∈ fib j then (if (fib j).card ≤ 4 then Nat.choose ((fib j).card - 2) 2 else 3) else 0) =
              (if (fib i).card ≤ 4 then Nat.choose ((fib i).card - 2) 2 else 3) := by
            rw [sum_eq_single i]
            · rw [if_pos hvi]
            · intro j _ hji; rw [if_neg fun hvj => (Finset.disjoint_left.mp (hfib_disj (mem_univ i) (mem_univ j) hji.symm)) hvi hvj]
            · intro hni; exact absurd hi hni
          rw [hsingle, card_powersetCard]
          by_cases hle4 : (fib i).card ≤ 4
          · rw [if_pos hle4]
            by_cases hvz : G.Adj z v
            · rw [if_pos (mem_inter.mpr ⟨hv, (G.mem_neighborFinset z v).mpr hvz⟩)]
              have hm := hR_miss_fib i hi v hvi
              have hch := Nat.choose_le_choose 2 (show (S \ G.neighborFinset v).card ≤ ((fib i).card - 2) + 1 by omega)
              have hstep : Nat.choose (((fib i).card - 2) + 1) 2 ≤ Nat.choose ((fib i).card - 2) 2 + 3 := by
                have : (fib i).card - 2 ≤ 2 := by omega
                interval_cases ((fib i).card - 2) <;> decide
              omega
            · rw [if_neg fun h => hvz ((G.mem_neighborFinset z v).mp (mem_inter.mp h).2), Nat.zero_add]
              exact Nat.choose_le_choose 2 (hR_miss_fib_nz i hi v hvi hvz)
          · simp only [hle4, ↓reduceIte]
            have hdeg2 : 2 ≤ (G.neighborFinset v ∩ S).card := (hlow i hi).resolve_left hle4 v hvi
            have hm : (S \ G.neighborFinset v).card ≤ 3 := by
              have h1 : (S \ G.neighborFinset v).card = S.card - (G.neighborFinset v ∩ S).card := card_sdiff
              have h2 := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S)
              omega
            have := Nat.choose_le_choose 2 hm; have : Nat.choose 3 2 = 3 := by decide
            omega
        have hle_sum : ∑ v ∈ R, ((S \ G.neighborFinset v).powersetCard 2).card ≤ 6 * Δ - 6 := by
          calc _ ≤ ∑ v ∈ R, ((if v ∈ R ∩ G.neighborFinset z then 3 else 0) +
                  ∑ i ∈ I2, if v ∈ fib i then (if (fib i).card ≤ 4 then Nat.choose ((fib i).card - 2) 2 else 3) else 0) := sum_le_sum h1
            _ = (∑ v ∈ R, if v ∈ R ∩ G.neighborFinset z then 3 else 0) +
                  ∑ i ∈ I2, ∑ v ∈ R, if v ∈ fib i then (if (fib i).card ≤ 4 then Nat.choose ((fib i).card - 2) 2 else 3) else 0 := by
                rw [sum_add_distrib, sum_comm]
            _ ≤ 3 * (I2.card - 1) + 6 * (Δ - I2.card) := by
                have hz_part : (∑ v ∈ R, if v ∈ R ∩ G.neighborFinset z then 3 else 0) ≤ 3 * (I2.card - 1) := by
                  rw [← sum_filter, show R.filter (fun v => v ∈ R ∩ G.neighborFinset z) = R ∩ G.neighborFinset z from by
                    ext v; simp [mem_filter, mem_inter], sum_const, smul_eq_mul, mul_comm]
                  exact Nat.mul_le_mul_left _ hRz_le
                have hfib_part : ∑ i ∈ I2, ∑ v ∈ R, (if v ∈ fib i then (if (fib i).card ≤ 4 then Nat.choose ((fib i).card - 2) 2 else 3) else 0) ≤
                    6 * (Δ - I2.card) := by
                  have hsum_m2 : ∑ i ∈ I2, ((fib i).card - 2) = Δ - I2.card := by
                    have hadd : ∑ i ∈ I2, ((fib i).card - 2 + 1) = ∑ i ∈ I2, ((fib i).card - 1) :=
                      sum_congr rfl fun i hi => by have := (mem_filter.mp hi).2; omega
                    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hadd; omega
                  calc _ = ∑ i ∈ I2, (fib i).card * (if (fib i).card ≤ 4 then Nat.choose ((fib i).card - 2) 2 else 3) :=
                        sum_congr rfl fun i hi => by
                          rw [← sum_filter, show R.filter (fun v => v ∈ fib i) = fib i from by
                            ext v; simp only [mem_filter, and_iff_right_iff_imp]; intro hv; exact mem_biUnion.mpr ⟨i, hi, hv⟩,
                            sum_const, smul_eq_mul]
                    _ ≤ ∑ i ∈ I2, 6 * ((fib i).card - 2) := sum_le_sum fun i hi => by
                        have hfi2 : 2 ≤ (fib i).card := (mem_filter.mp hi).2
                        by_cases hle4 : (fib i).card ≤ 4
                        · simp only [hle4, ↓reduceIte]
                          have heq1 : (fib i).card = ((fib i).card - 1) + 1 := by omega
                          have heq2 : (fib i).card - 2 = ((fib i).card - 1) - 1 := by omega
                          rw [heq2, heq1]; exact hconv ((fib i).card - 1) (by omega) (by omega)
                        · simp only [hle4, ↓reduceIte]; omega
                    _ = 6 * ∑ i ∈ I2, ((fib i).card - 2) := by rw [← mul_sum]
                    _ = 6 * (Δ - I2.card) := by rw [hsum_m2]
                have : I2.card ≤ Δ := by
                  calc I2.card = ∑ _i ∈ I2, 1 := by simp
                    _ ≤ ∑ i ∈ I2, ((fib i).card - 1) := sum_le_sum fun i hi => by have := (mem_filter.mp hi).2; omega
                    _ = Δ := hI2_sum
                omega
            _ ≤ 6 * Δ - 6 := by
                have : I2.card ≤ Δ := by
                  calc I2.card = ∑ _i ∈ I2, 1 := by simp
                    _ ≤ ∑ i ∈ I2, ((fib i).card - 1) := sum_le_sum fun i hi => by have := (mem_filter.mp hi).2; omega
                    _ = Δ := hI2_sum
                omega
        have hch5 : Nat.choose 5 2 = 10 := by decide
        rw [hch5]; omega
      obtain ⟨U, hUmem, hUm⟩ := exists_lt_miss_powersetCard_s6 G S R 2 (Δ - 2) hsum_lt
      obtain ⟨hUS, hU2⟩ := mem_powersetCard.mp hUmem
      let D := insert w₁ U
      have hD_card : D.card ≤ 3 := (card_insert_le w₁ U).trans (by omega)
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_star G w₁ U fun u hu => hW1_full w₁ hw₁W1 u (mem_insert_of_mem (hUS hu))
      let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
      have hUncov_sub : Uncov ⊆ R.filter (fun v => ∀ u ∈ U, ¬ G.Adj u v) := fun v hv => by
        have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
        rcases hpart v with hvz | hvS | hvW1 | hvR
        · rw [hvz] at hvno; exact absurd (hW1_full w₁ hw₁W1 z (mem_insert_self _ _)) (hvno w₁ (mem_insert_self _ _))
        · exact absurd (hW1_full w₁ hw₁W1 v (mem_insert_of_mem hvS)) (hvno w₁ (mem_insert_self _ _))
        · exfalso
          obtain ⟨u, huU⟩ := card_pos.mp (by omega : 0 < U.card)
          exact hvno u (mem_insert_of_mem huU) (hW1_full v hvW1 u (mem_insert_of_mem (hUS huU))).symm
        · exact mem_filter.mpr ⟨hvR, fun u hu => hvno u (mem_insert_of_mem hu)⟩
      have hUncov_le : Uncov.card ≤ Δ - 3 := (card_le_card hUncov_sub).trans (by omega)
      have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
      have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by omega
      have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
      push_cast at h12r; linarith
    · push Not at hlow
      obtain ⟨i₀, hi₀I2, hfi₀_5, r₀, hr₀_fib, hr₀_S1⟩ := hlow
      have hr₀R : r₀ ∈ R := mem_biUnion.mpr ⟨i₀, hi₀I2, hr₀_fib⟩
      obtain ⟨⟨hr₀z, hr₀nS⟩, hfr₀⟩ := (mem_filter.mp hr₀_fib).2
      let E_oth := ∑ j ∈ I2.erase i₀, ((fib j).card - 1)
      have hE_sum : ((fib i₀).card - 1) + E_oth = Δ := by
        rw [add_sum_erase I2 (fun j => (fib j).card - 1) hi₀I2, hI2_sum]
      have hE_le4 : E_oth ≤ 4 := by omega
      let I2_ge3 := (I2.erase i₀).filter (fun j => 3 ≤ (fib j).card)
      let R_ge3 := I2_ge3.biUnion fib
      have hclose_Rge3 : ∀ (Dbase : Finset V) (m_lim : ℕ),
          (Dbase ⊆ insert z (insert w₁ (insert r₀ S))) →
          w₁ ∈ Dbase → r₀ ∈ Dbase → (G.induce (Dbase : Set V)).Connected →
          Dbase.card ≤ 5 →
          (∀ v ∈ fib i₀, v ∈ Dbase ∨ (∃ d ∈ Dbase, G.Adj d v)) ∨
          (∃ miss_fi0 : Finset V, miss_fi0 ⊆ fib i₀ ∧ miss_fi0.card ≤ 1 ∧
            ∀ v ∈ fib i₀ \ miss_fi0, v ∈ Dbase ∨ ∃ d ∈ Dbase, G.Adj d v) →
          (∀ v ∈ R_ge3, True) → True := fun _ _ _ _ _ _ _ _ _ => trivial
      clear hclose_Rge3
      -- Helper to pick U in S.powersetCard 2 missing < m_lim + 1 of R_ge3 when Dbase + U dominates all except miss_fi0 + R_ge3_miss
      have hRge3_bound : ∀ (m_lim : ℕ), 1 ≤ m_lim → E_oth ≤ m_lim →
          (E_oth = 4 → ¬ (∃ j ∈ I2.erase i₀, 5 ≤ (fib j).card ∧ ∃ r ∈ fib j, (G.neighborFinset r ∩ S).card ≤ 1)) →
          ∑ v ∈ R_ge3, ((S \ G.neighborFinset v).powersetCard 2).card < (m_lim + 1) * (S.powersetCard 2).card := by
        intro m_lim hm1 hE_le hno_5
        rw [card_powersetCard, hScard, show Nat.choose 5 2 = 10 by decide]
        rw [show R_ge3 = I2_ge3.biUnion fib from rfl, sum_biUnion (fun i _ j _ hij => hfib_disj (mem_univ i) (mem_univ j) hij)]
        have hI2_ge3_le : ∑ j ∈ I2_ge3, ((fib j).card - 1) ≤ E_oth :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
        have hsum_le : ∑ j ∈ I2_ge3, ∑ v ∈ fib j, ((S \ G.neighborFinset v).powersetCard 2).card ≤ 9 * E_oth := by
          calc _ = ∑ j ∈ I2_ge3, ∑ v ∈ fib j, Nat.choose (S \ G.neighborFinset v).card 2 :=
                sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => card_powersetCard _ _
            _ ≤ ∑ j ∈ I2_ge3, 9 * ((fib j).card - 1) := sum_le_sum fun j hj => by
                have hj_er : j ∈ I2.erase i₀ := (mem_filter.mp hj).1
                have hfj3 : 3 ≤ (fib j).card := (mem_filter.mp hj).2
                have hfj_le : (fib j).card ≤ 5 := by
                  have h1 := single_le_sum (fun k _ => Nat.zero_le ((fib k).card - 1)) hj_er; omega
                rcases (show (fib j).card = 3 ∨ (fib j).card = 4 ∨ (fib j).card = 5 by omega) with hj3 | hj4 | hj5
                · calc ∑ v ∈ fib j, Nat.choose (S \ G.neighborFinset v).card 2
                      ≤ ∑ _v ∈ fib j, Nat.choose 2 2 := sum_le_sum fun v hv => Nat.choose_le_choose _
                          (by have := hR_miss_fib j (mem_of_mem_erase hj_er) v hv; omega)
                    _ = 3 := by rw [sum_const, smul_eq_mul, hj3]; decide
                    _ ≤ 9 * ((fib j).card - 1) := by omega
                · calc ∑ v ∈ fib j, Nat.choose (S \ G.neighborFinset v).card 2
                      ≤ ∑ _v ∈ fib j, Nat.choose 3 2 := sum_le_sum fun v hv => Nat.choose_le_choose _
                          (by have := hR_miss_fib j (mem_of_mem_erase hj_er) v hv; omega)
                    _ = 12 := by rw [sum_const, smul_eq_mul, hj4]; decide
                    _ ≤ 9 * ((fib j).card - 1) := by omega
                · have hE4 : E_oth = 4 := by
                    have h1 := single_le_sum (fun k _ => Nat.zero_le ((fib k).card - 1)) hj_er; omega
                  have hdeg2 : ∀ v ∈ fib j, 2 ≤ (G.neighborFinset v ∩ S).card := fun v hv => by
                    by_contra hlt; exact hno_5 hE4 ⟨j, hj_er, by omega, v, hv, by omega⟩
                  calc ∑ v ∈ fib j, Nat.choose (S \ G.neighborFinset v).card 2
                      ≤ ∑ _v ∈ fib j, Nat.choose 3 2 := sum_le_sum fun v hv => Nat.choose_le_choose _ (by
                          have h1 : (S \ G.neighborFinset v).card = S.card - (G.neighborFinset v ∩ S).card := card_sdiff
                          have h2 := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S)
                          have h3 := hdeg2 v hv; omega)
                    _ = 15 := by rw [sum_const, smul_eq_mul, hj5]; decide
                    _ ≤ 9 * ((fib j).card - 1) := by omega
            _ = 9 * ∑ j ∈ I2_ge3, ((fib j).card - 1) := by rw [← mul_sum]
            _ ≤ 9 * E_oth := Nat.mul_le_mul_left _ hI2_ge3_le
        omega
      have hr₀_sub : G.neighborFinset r₀ ⊆ ((fib i₀).erase r₀) ∪ insert z (G.neighborFinset r₀ ∩ S) := fun t ht => by
        have hrt := (G.mem_neighborFinset r₀ t).mp ht
        by_cases htz : t = z; exact mem_union_right _ (htz ▸ mem_insert_self _ _)
        by_cases htS : t ∈ S; exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨ht, htS⟩))
        exact mem_union_left _ (mem_erase.mpr ⟨hrt.ne.symm, mem_filter.mpr ⟨mem_univ t, ⟨htz, htS⟩,
          (hno ⟨r₀, hr₀z, hr₀nS⟩ ⟨t, htz, htS⟩ hrt).symm.trans hfr₀⟩⟩)
      have hdeg_r₀ := hrest r₀ hr₀z; rw [← G.card_neighborFinset_eq_degree] at hdeg_r₀
      have hclose_Dbase_U : ∀ (Dbase miss_fi0 : Finset V),
          w₁ ∈ Dbase → r₀ ∈ Dbase → (G.induce (Dbase : Set V)).Connected →
          (∀ v ∈ fib i₀ \ miss_fi0, v ∈ Dbase ∨ ∃ d ∈ Dbase, G.Adj d v) →
          Dbase.card + 2 + miss_fi0.card + E_oth ≤ Δ →
          (E_oth = 4 → ¬ (∃ j ∈ I2.erase i₀, 5 ≤ (fib j).card ∧ ∃ r ∈ fib j, (G.neighborFinset r ∩ S).card ≤ 1)) →
          False := by
        intro Dbase miss_fi0 hw₁D hr₀D hDbase_conn hfi0_cov hbud hno_5
        by_cases hE0 : E_oth = 0
        · have hR_eq : R = fib i₀ := by
            refine eq_of_subset_of_card_le (fun v hv => by
              obtain ⟨j, hj, hvj⟩ := mem_biUnion.mp hv
              by_cases hj0 : j = i₀; exact hj0 ▸ hvj
              exfalso
              have h1 := single_le_sum (fun k _ => Nat.zero_le ((fib k).card - 1)) (mem_erase.mpr ⟨hj0, hj⟩)
              have := (mem_filter.mp hj).2; omega) (card_le_card (subset_biUnion_of_mem fib hi₀I2))
          obtain ⟨U, hU_sub, hU2⟩ := exists_subset_card_eq (by omega : 2 ≤ S.card)
          let D := Dbase ∪ U
          have hD_card : D.card ≤ Dbase.card + 2 := (card_union_le Dbase U).trans (by omega)
          have hD_conn : (G.induce (D : Set V)).Connected := by
            have h_to_w1 : ∀ t ∈ D, ReachIn G D t w₁ := fun t ht => by
              rcases mem_union.mp ht with htD | htU
              · exact reachIn_mono subset_union_left (reachIn_of_induce hDbase_conn htD hw₁D)
              · exact ⟨SimpleGraph.Walk.cons (hW1_full w₁ hw₁W1 t (mem_insert_of_mem (hU_sub htU))).symm SimpleGraph.Walk.nil,
                  fun x hx => by simp at hx; rcases hx with rfl | rfl; exact mem_union_right _ htU; exact mem_union_left _ hw₁D⟩
            exact isConnectedSet_to_induce_s6 G ⟨⟨w₁, mem_union_left _ hw₁D⟩, fun x hx y hy =>
              reachIn_trans (h_to_w1 x hx) (reachIn_symm (h_to_w1 y hy))⟩
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_sub : Uncov ⊆ miss_fi0 := fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            rcases hpart v with hvz | hvS | hvW1 | hvR
            · rw [hvz] at hvno; exact absurd (hW1_full w₁ hw₁W1 z (mem_insert_self _ _)) (hvno w₁ (mem_union_left _ hw₁D))
            · exact absurd (hW1_full w₁ hw₁W1 v (mem_insert_of_mem hvS)) (hvno w₁ (mem_union_left _ hw₁D))
            · exfalso
              obtain ⟨u, huU⟩ := card_pos.mp (by omega : 0 < U.card)
              exact hvno u (mem_union_right _ huU) (hW1_full v hvW1 u (mem_insert_of_mem (hU_sub huU))).symm
            · rw [hR_eq] at hvR
              by_contra hnm; rcases hfi0_cov v (mem_sdiff.mpr ⟨hvR, hnm⟩) with hvD | ⟨d, hd, hdv⟩
              · exact hvnotD (mem_union_left _ hvD)
              · exact hvno d (mem_union_left _ hd) hdv
          have hUncov_le : Uncov.card ≤ miss_fi0.card := card_le_card hUncov_sub
          have habs := cds_absorption G hConn D ⟨w₁, mem_union_left _ hw₁D⟩ hD_conn
          have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by omega
          have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
          push_cast at h12r; linarith
        · have hsum_lt := hRge3_bound E_oth (by omega) (le_refl E_oth) hno_5
          obtain ⟨U, hUmem, hUm⟩ := exists_lt_miss_powersetCard_s6 G S R_ge3 2 (E_oth + 1) hsum_lt
          obtain ⟨hUS, hU2⟩ := mem_powersetCard.mp hUmem
          let D := Dbase ∪ U
          have hD_card : D.card ≤ Dbase.card + 2 := (card_union_le Dbase U).trans (by omega)
          have hD_conn : (G.induce (D : Set V)).Connected := by
            have h_to_w1 : ∀ t ∈ D, ReachIn G D t w₁ := fun t ht => by
              rcases mem_union.mp ht with htD | htU
              · exact reachIn_mono subset_union_left (reachIn_of_induce hDbase_conn htD hw₁D)
              · exact ⟨SimpleGraph.Walk.cons (hW1_full w₁ hw₁W1 t (mem_insert_of_mem (hUS htU))).symm SimpleGraph.Walk.nil,
                  fun x hx => by simp at hx; rcases hx with rfl | rfl; exact mem_union_right _ htU; exact mem_union_left _ hw₁D⟩
            exact isConnectedSet_to_induce_s6 G ⟨⟨w₁, mem_union_left _ hw₁D⟩, fun x hx y hy =>
              reachIn_trans (h_to_w1 x hx) (reachIn_symm (h_to_w1 y hy))⟩
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_sub : Uncov ⊆ miss_fi0 ∪ R_ge3.filter (fun v => ∀ u ∈ U, ¬ G.Adj u v) := fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            rcases hpart v with hvz | hvS | hvW1 | hvR
            · rw [hvz] at hvno; exact absurd (hW1_full w₁ hw₁W1 z (mem_insert_self _ _)) (hvno w₁ (mem_union_left _ hw₁D))
            · exact absurd (hW1_full w₁ hw₁W1 v (mem_insert_of_mem hvS)) (hvno w₁ (mem_union_left _ hw₁D))
            · exfalso
              obtain ⟨u, huU⟩ := card_pos.mp (by omega : 0 < U.card)
              exact hvno u (mem_union_right _ huU) (hW1_full v hvW1 u (mem_insert_of_mem (hUS huU))).symm
            · obtain ⟨j, hjI2, hvj⟩ := mem_biUnion.mp hvR
              by_cases hj0 : j = i₀
              · rw [hj0] at hvj; by_contra hno_m
                have hv_notm : v ∉ miss_fi0 := fun h => hno_m (mem_union_left _ h)
                rcases hfi0_cov v (mem_sdiff.mpr ⟨hvj, hv_notm⟩) with hvD | ⟨d, hd, hdv⟩
                · exact hvnotD (mem_union_left _ hvD)
                · exact hvno d (mem_union_left _ hd) hdv
              · have hfj2 : 2 ≤ (fib j).card := (mem_filter.mp hjI2).2
                by_cases hfj_eq2 : (fib j).card = 2
                · exfalso
                  obtain ⟨u, huU, huv⟩ := htwo_dom U hUS (by omega) j hjI2 hfj_eq2 v hvj
                  exact hvno u (mem_union_right _ huU) huv
                · exact mem_union_right _ (mem_filter.mpr ⟨mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_erase.mpr ⟨hj0, hjI2⟩, by omega⟩, hvj⟩,
                    fun u hu => hvno u (mem_union_right _ hu)⟩)
          have hUncov_le : Uncov.card ≤ miss_fi0.card + E_oth :=
            (card_le_card hUncov_sub).trans ((card_union_le _ _).trans (by omega))
          have habs := cds_absorption G hConn D ⟨w₁, mem_union_left _ hw₁D⟩ hD_conn
          have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by omega
          have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
          push_cast at h12r; linarith
      by_cases hzr₀ : G.Adj z r₀
      · have hno_5_z : E_oth = 4 → ¬ (∃ j ∈ I2.erase i₀, 5 ≤ (fib j).card ∧ ∃ r ∈ fib j, (G.neighborFinset r ∩ S).card ≤ 1) := by
          intro hE4 ⟨j, hj_er, hfj5, r, hr_fib, hr_S1⟩
          have hI2_eq2 : I2.card = 2 := by
            have hsplit := add_sum_erase I2 (fun k => (fib k).card - 1) hi₀I2
            have h1 := single_le_sum (fun k _ => Nat.zero_le ((fib k).card - 1)) hj_er
            have : (I2.erase i₀).card = 1 := by
              by_contra hne
              have hge2 : 2 ≤ (I2.erase i₀).card := by
                have := card_pos.mpr ⟨j, hj_er⟩; omega
              have hsum_er : 5 ≤ ∑ k ∈ I2.erase i₀, ((fib k).card - 1) := by
                have hsp := add_sum_erase (I2.erase i₀) (fun k => (fib k).card - 1) hj_er
                obtain ⟨k, hk⟩ := card_pos.mp (by rw [card_erase_of_mem hj_er]; omega : 0 < ((I2.erase i₀).erase j).card)
                have hk_ge := (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hk))).2
                have hk_s := single_le_sum (fun t _ => Nat.zero_le ((fib t).card - 1)) hk
                omega
              omega
            rw [card_erase_of_mem hi₀I2] at this; omega
          have hW1_4 : W1.card = 4 := by omega
          have hzr : G.Adj z r := by
            by_contra hnz
            have hsub : G.neighborFinset r ⊆ ((fib j).erase r) ∪ (G.neighborFinset r ∩ S) := fun t ht => by
              have hrt := (G.mem_neighborFinset r t).mp ht
              by_cases htz : t = z; exact absurd (htz ▸ hrt.symm) hnz
              by_cases htS : t ∈ S; exact mem_union_right _ (mem_inter.mpr ⟨ht, htS⟩)
              obtain ⟨⟨_, hrS'⟩, hfr'⟩ := (mem_filter.mp hr_fib).2
              exact mem_union_left _ (mem_erase.mpr ⟨hrt.ne.symm, mem_filter.mpr ⟨mem_univ t, ⟨htz, htS⟩,
                (hno ⟨r, (mem_filter.mp hr_fib).2.1.1, hrS'⟩ ⟨t, htz, htS⟩ hrt).symm.trans hfr'⟩⟩)
            have hfj_eq5 : (fib j).card = 5 := by
              have h1 := single_le_sum (fun k _ => Nat.zero_le ((fib k).card - 1)) hj_er; omega
            have hdeg_r := hrest r (mem_filter.mp hr_fib).2.1.1; rw [← G.card_neighborFinset_eq_degree] at hdeg_r
            have h1 := (card_le_card hsub).trans (card_union_le _ _); rw [card_erase_of_mem hr_fib, hfj_eq5] at h1; omega
          have hr_ne : r ≠ r₀ := fun h => (mem_erase.mp hj_er).1 (by
            have : r ∈ fib j := hr_fib; rw [h] at this
            by_contra hne; exact (Finset.disjoint_left.mp (hfib_disj (mem_univ i₀) (mem_univ j) (Ne.symm hne))) hr₀_fib this)
          have hsub_z : insert r (insert r₀ W1) ⊆ G.neighborFinset z := insert_subset
            ((G.mem_neighborFinset z r).mpr hzr) (insert_subset ((G.mem_neighborFinset z r₀).mpr hzr₀) hW1_sub_z)
          have hr_nW1 : r ∉ W1 := fun h => (Finset.disjoint_left.mp hdisj_W1R) h (mem_biUnion.mpr ⟨j, mem_of_mem_erase hj_er, hr_fib⟩)
          have hr₀_nW1 : r₀ ∉ W1 := fun h => (Finset.disjoint_left.mp hdisj_W1R) h hr₀R
          have hle := card_le_card hsub_z
          rw [card_insert_of_notMem (by simp [hr_ne, hr_nW1]), card_insert_of_notMem hr₀_nW1, hW1_4, G.card_neighborFinset_eq_degree] at hle
          omega
        let miss_fi0 := (fib i₀) \ insert r₀ (G.neighborFinset r₀)
        have hmiss_le : miss_fi0.card ≤ (fib i₀).card - 6 + (G.neighborFinset r₀ ∩ S).card := by
          have hsub2 : G.neighborFinset r₀ ⊆ (G.neighborFinset r₀ ∩ (fib i₀).erase r₀) ∪ insert z (G.neighborFinset r₀ ∩ S) := fun t ht => by
            rcases mem_union.mp (hr₀_sub ht) with hF | hzS'
            · exact mem_union_left _ (mem_inter.mpr ⟨ht, hF⟩)
            · exact mem_union_right _ hzS'
          have hc2 := (card_le_card hsub2).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le _ _) _))
          have hdeg_r₀ := hrest r₀ hr₀z
          rw [← G.card_neighborFinset_eq_degree] at hdeg_r₀
          have heq_m : miss_fi0 = ((fib i₀).erase r₀) \ G.neighborFinset r₀ := by
            ext t; simp only [miss_fi0, mem_sdiff, mem_insert, mem_erase, G.mem_neighborFinset]; tauto
          rw [heq_m, card_sdiff, card_erase_of_mem hr₀_fib]; omega
        let Dbase : Finset V := {z, r₀, w₁}
        have hDbase_card : Dbase.card ≤ 3 := by
          change ({z, r₀, w₁} : Finset V).card ≤ 3
          have h1 := card_insert_le z ({r₀, w₁} : Finset V); have h2 := card_insert_le r₀ ({w₁} : Finset V)
          simp at h2; omega
        have hDbase_conn : (G.induce (Dbase : Set V)).Connected := by
          have h := connected_insert_star G z {r₀, w₁} fun t ht => by
            rcases mem_insert.mp ht with rfl | ht'; exact hzr₀; rw [mem_singleton.mp ht']
            exact (hW1_full w₁ hw₁W1 z (mem_insert_self _ _)).symm
          simpa only [Dbase] using h
        have hcov : ∀ v ∈ fib i₀ \ miss_fi0, v ∈ Dbase ∨ ∃ d ∈ Dbase, G.Adj d v := fun v hv => by
          by_cases hvr : v = r₀
          · exact Or.inl (by simp [Dbase, hvr])
          · refine Or.inr ⟨r₀, by simp [Dbase], ?_⟩
            have hvins : v ∈ insert r₀ (G.neighborFinset r₀) := by
              by_contra hno
              exact (mem_sdiff.mp hv).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, hno⟩)
            rcases mem_insert.mp hvins with rfl | hvN
            · exact False.elim (hvr rfl)
            · exact (G.mem_neighborFinset r₀ v).mp hvN
        have hNsub : G.neighborFinset r₀ ⊆ fib i₀ ∪ insert z S := fun t ht => by
          rcases mem_union.mp (hr₀_sub ht) with hF | hzS'
          · exact mem_union_left _ (mem_of_mem_erase hF)
          · rcases mem_insert.mp hzS' with htz | htN
            · rw [htz]; exact mem_union_right _ (mem_insert_self z S)
            · exact mem_union_right _ (mem_insert_of_mem (mem_inter.mp htN).2)
        have hdisj_fib_S : Disjoint (fib i₀) (insert z S) := Disjoint.mono_left (subset_biUnion_of_mem fib (mem_univ i₀)) hdisj_zS
        by_cases hc0 : (G.neighborFinset r₀ ∩ S).card = 0
        · exact hclose_Dbase_U Dbase miss_fi0 (by simp [Dbase]) (by simp [Dbase]) hDbase_conn hcov
            (a0_budget G z r₀ (fib i₀) miss_fi0 S Δ E_oth Dbase hr₀_fib hzr₀ hzS hdisj_fib_S rfl hNsub
              hDbase_card hE_sum (by
                have h6 : 6 ≤ G.degree r₀ := hrest r₀ hr₀z
                omega)) hno_5_z
        · by_cases hdeg6 : G.degree r₀ = 6
          · -- deg r₀ = 6, c = 1 residual
            have hc1 : (G.neighborFinset r₀ ∩ S).card = 1 := by omega
            obtain ⟨u₁, hu₁N⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset r₀ ∩ S).card)
            have hu₁S : u₁ ∈ S := (mem_inter.mp hu₁N).2
            have hr₀u₁ : G.Adj r₀ u₁ := (G.mem_neighborFinset r₀ u₁).mp (mem_inter.mp hu₁N).1
            have hmiss_exact : miss_fi0.card = (fib i₀).card - 5 := by
              have hmi := miss_add_deg_eq G z r₀ (fib i₀) miss_fi0 S hr₀_fib hzr₀ hzS hdisj_fib_S rfl hNsub
              rw [hdeg6, hc1] at hmi; omega
            have hsum_er : (∑ j ∈ I2.erase i₀, (fib j).card) = E_oth + (I2.erase i₀).card := by
              have h1 : ∀ j ∈ I2.erase i₀, (fib j).card = ((fib j).card - 1) + 1 := fun j hj => by
                have hj2 : 2 ≤ (fib j).card := (mem_filter.mp (mem_of_mem_erase hj)).2
                omega
              calc (∑ j ∈ I2.erase i₀, (fib j).card)
                  = ∑ j ∈ I2.erase i₀, (((fib j).card - 1) + 1) := sum_congr rfl h1
                _ = (∑ j ∈ I2.erase i₀, ((fib j).card - 1)) + (I2.erase i₀).card := by
                    simp [Finset.sum_add_distrib, Finset.sum_const]
                _ = E_oth + (I2.erase i₀).card := rfl
            have hR_dec : R.card = (fib i₀).card + E_oth + (I2.erase i₀).card := by
              have hR_card : R.card = ∑ j ∈ I2, (fib j).card := card_biUnion (hfib_disj.subset (subset_univ I2))
              rw [hR_card]
              have hE := add_sum_erase I2 (fun j => (fib j).card) hi₀I2
              rw [← hE, hsum_er]
              omega
            by_cases hI2_small : (I2.erase i₀).card ≤ 1
            · have hmiss_card : (R \ insert r₀ (G.neighborFinset r₀)).card ≤ Δ - 3 := by
                have hsub : R \ insert r₀ (G.neighborFinset r₀) ⊆ miss_fi0 ∪ (R \ fib i₀) := fun t ht => by
                  have htR := (mem_sdiff.mp ht).1
                  have htins := (mem_sdiff.mp ht).2
                  by_cases htf : t ∈ fib i₀
                  · exact mem_union_left _ (mem_sdiff.mpr ⟨htf, htins⟩)
                  · exact mem_union_right _ (mem_sdiff.mpr ⟨htR, htf⟩)
                have hle := (card_le_card hsub).trans (card_union_le miss_fi0 (R \ fib i₀))
                have hR_fi0 : (R \ fib i₀).card ≤ E_oth + (I2.erase i₀).card := by
                  have hsub2 : R \ fib i₀ ⊆ (I2.erase i₀).biUnion fib := fun t ht => by
                    have htR := (mem_sdiff.mp ht).1
                    have htf := (mem_sdiff.mp ht).2
                    obtain ⟨j, hj, htj⟩ := mem_biUnion.mp htR
                    exact mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨fun h => htf (h ▸ htj), hj⟩, htj⟩
                  have hle2 := card_le_card hsub2
                  have hcard_bi : ((I2.erase i₀).biUnion fib).card = ∑ j ∈ I2.erase i₀, (fib j).card :=
                    card_biUnion (hfib_disj.subset (subset_univ (I2.erase i₀)))
                  rw [hcard_bi, hsum_er] at hle2
                  omega
                omega
              exact eoth_zero_shortcut G hConn hn hLs (by omega : 3 ≤ Δ) z r₀ u₁ w₁ S W1 R
                (R \ insert r₀ (G.neighborFinset r₀)) hu₁S hw₁W1 hzr₀ hr₀u₁
                (hW1_full w₁ hw₁W1) hW1_full hpart rfl hmiss_card
            · -- |I2.erase i₀| ≥ 2: pigeonhole_cds_closes (clean) / edge-count residual
              have hE_ge2 : 2 ≤ E_oth := by
                have hcard : 2 ≤ (I2.erase i₀).card := by omega
                have hsum_le : (I2.erase i₀).card ≤ E_oth := by
                  change (I2.erase i₀).card ≤ ∑ j ∈ I2.erase i₀, ((fib j).card - 1)
                  calc (I2.erase i₀).card = ∑ _j ∈ I2.erase i₀, 1 := by rw [sum_const, smul_eq_mul, mul_one]
                    _ ≤ ∑ j ∈ I2.erase i₀, ((fib j).card - 1) := sum_le_sum (fun j hj => by
                        have hj2 : 2 ≤ (fib j).card := (mem_filter.mp (mem_of_mem_erase hj)).2; omega)
                omega
              by_cases hex_v : ∃ v ∈ miss_fi0, 1 ≤ (G.neighborFinset v ∩ insert z S).card
              · obtain ⟨v, hv_miss, he1⟩ := hex_v
                obtain ⟨s, hsN⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ insert z S).card)
                have hs_in : s ∈ insert z S := (mem_inter.mp hsN).2
                have hvs : G.Adj v s := (G.mem_neighborFinset v s).mp (mem_inter.mp hsN).1
                let other := (I2.erase i₀).biUnion fib
                have hpart5 : ∀ x : V, x = z ∨ x ∈ S ∨ x ∈ W1 ∨ x ∈ fib i₀ ∨ x ∈ other := fun x => by
                  rcases hpart x with hxz | hxS | hxW1 | hxR
                  · exact Or.inl hxz
                  · exact Or.inr (Or.inl hxS)
                  · exact Or.inr (Or.inr (Or.inl hxW1))
                  · rcases mem_biUnion.mp hxR with ⟨j, hj, hxj⟩
                    by_cases hj0 : j = i₀
                    · exact Or.inr (Or.inr (Or.inr (Or.inl (hj0 ▸ hxj))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hj0, hj⟩, hxj⟩))))
                have hR_cov : ∀ x ∈ fib i₀, x = r₀ ∨ G.Adj r₀ x ∨ x ∈ miss_fi0 := fun x hx => by
                  by_cases hxr : x = r₀; exact Or.inl hxr
                  by_cases hxN : x ∈ G.neighborFinset r₀; exact Or.inr (Or.inl ((G.mem_neighborFinset r₀ x).mp hxN))
                  exact Or.inr (Or.inr (mem_sdiff.mpr ⟨hx, fun hins => (mem_insert.mp hins).elim hxr hxN⟩))
                have hΔ' : 4 + (miss_fi0.card - 1) ≤ Δ := by
                  rw [hmiss_exact]; omega
                by_cases hclean : s ∈ S ∧ s ≠ u₁ ∧ (∀ j ∈ I2.erase i₀, (fib j).card = 2)
                · have hother_cov : ∀ x ∈ other, G.Adj s x ∨ G.Adj u₁ x := fun x hx => by
                    obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx
                    have hfj2 : (fib j).card = 2 := hclean.2.2 j hj
                    have hUS : ({s, u₁} : Finset V) ⊆ S := by
                      intro t ht; rcases mem_insert.mp ht with rfl | ht'; exact hclean.1; rw [mem_singleton.mp ht']; exact hu₁S
                    have hU2 : 2 ≤ ({s, u₁} : Finset V).card := by rw [card_pair]; exact hclean.2.1
                    obtain ⟨u, huU, hux⟩ := htwo_dom ({s, u₁} : Finset V) hUS hU2 j (mem_of_mem_erase hj) hfj2 x hxj
                    rcases mem_insert.mp huU with rfl | hu1
                    · exact Or.inl hux
                    · rw [mem_singleton.mp hu1] at hux; exact Or.inr hux
                  exact pigeonhole_cds_closes G hConn hn hLs z r₀ u₁ w₁ s v S W1 (fib i₀) other miss_fi0
                    hs_in hu₁S hw₁W1 hzr₀ hr₀u₁ hvs hv_miss (hW1_full w₁ hw₁W1) hW1_full hpart5 hR_cov hother_cov hΔ'
                · -- unclean: e(v)=1 deep residual (fib i₀=7, E_oth=2, Δ=8) or e(v)≥2
                  by_cases hsole : (G.neighborFinset v ∩ insert z S).card = 1
                  · -- e(v)=1: fib i₀=7, E_oth=2, Δ=8, two 2-fibres, D={z,r₀,w₁,v,u₁}
                    obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp ((mem_sdiff.mp hv_miss).1)).2
                    have hv_fib : v ∈ fib i₀ := (mem_sdiff.mp hv_miss).1
                    have hv_ne_r₀ : v ≠ r₀ := fun h => (mem_sdiff.mp hv_miss).2 (mem_insert.mpr (Or.inl h))
                    have hv_nr₀ : ¬ G.Adj r₀ v := fun h => (mem_sdiff.mp hv_miss).2 (mem_insert.mpr (Or.inr ((G.mem_neighborFinset r₀ v).mpr h)))
                    have hNv_decomp : G.neighborFinset v = (G.neighborFinset v ∩ fib i₀) ∪ (G.neighborFinset v ∩ insert z S) := by
                      ext t; constructor
                      · intro ht
                        have hvt := (G.mem_neighborFinset v t).mp ht
                        by_cases htz : t = z; exact mem_union_right _ (mem_inter.mpr ⟨ht, htz ▸ mem_insert_self _ _⟩)
                        by_cases htS : t ∈ S; exact mem_union_right _ (mem_inter.mpr ⟨ht, mem_insert_of_mem htS⟩)
                        exact mem_union_left _ (mem_inter.mpr ⟨ht, mem_filter.mpr ⟨mem_univ t, ⟨htz, htS⟩,
                          (hno ⟨v, hvz, hvS⟩ ⟨t, htz, htS⟩ hvt).symm.trans hfv⟩⟩)
                      · intro ht; rcases mem_union.mp ht with h | h; exact (mem_inter.mp h).1; exact (mem_inter.mp h).1
                    have hNv_dj : Disjoint (G.neighborFinset v ∩ fib i₀) (G.neighborFinset v ∩ insert z S) :=
                      hdisj_fib_S.mono inter_subset_right inter_subset_right
                    have hNv_card : (G.neighborFinset v).card = (G.neighborFinset v ∩ fib i₀).card + 1 := by
                      have h := congrArg Finset.card hNv_decomp
                      rw [card_union_of_disjoint hNv_dj, hsole] at h
                      exact h
                    have hNv_cap5 : 5 ≤ (G.neighborFinset v ∩ fib i₀).card := by
                      have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree, hNv_card] at hdeg; omega
                    have hNv_sub2 : G.neighborFinset v ∩ fib i₀ ⊆ ((fib i₀).erase r₀).erase v := fun t ht => by
                      have htv := (G.mem_neighborFinset v t).mp (mem_inter.mp ht).1
                      have htf := (mem_inter.mp ht).2
                      exact mem_erase.mpr ⟨htv.ne.symm, mem_erase.mpr ⟨fun htr => hv_nr₀ (htr ▸ htv.symm), htf⟩⟩
                    have hfib_ge7 : 7 ≤ (fib i₀).card := by
                      have hle := card_le_card hNv_sub2
                      rw [card_erase_of_mem (mem_erase.mpr ⟨hv_ne_r₀, hv_fib⟩), card_erase_of_mem hr₀_fib] at hle
                      omega
                    have hfib_le7 : (fib i₀).card ≤ 7 := by
                      have hE2' : 2 ≤ E_oth := hE_ge2
                      have hΔ8' : Δ ≤ 8 := hΔ8
                      have hsum := hE_sum
                      omega
                    have hfib7 : (fib i₀).card = 7 := by omega
                    have hE2 : E_oth = 2 := by omega
                    have hall2 : ∀ j ∈ I2.erase i₀, (fib j).card = 2 := fun j hj => by
                      have hj2 : 2 ≤ (fib j).card := (mem_filter.mp (mem_of_mem_erase hj)).2
                      have hle : (fib j).card - 1 ≤ E_oth := single_le_sum (fun k _ => Nat.zero_le ((fib k).card - 1)) hj
                      have hother : 1 ≤ ∑ k ∈ (I2.erase i₀).erase j, ((fib k).card - 1) := by
                        obtain ⟨k, hk⟩ := card_pos.mp (by rw [card_erase_of_mem hj]; omega : 0 < ((I2.erase i₀).erase j).card)
                        have hk2 : 2 ≤ (fib k).card := (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hk))).2
                        have hk_term : 1 ≤ (fib k).card - 1 := by omega
                        exact le_trans hk_term (single_le_sum (fun t _ => Nat.zero_le ((fib t).card - 1)) hk)
                      have hsplit : E_oth = ((fib j).card - 1) + ∑ k ∈ (I2.erase i₀).erase j, ((fib k).card - 1) := by
                        rw [add_sum_erase (I2.erase i₀) (fun k => (fib k).card - 1) hj]
                      omega
                    have htarget_card : (((fib i₀).erase r₀).erase v).card = 5 := by
                      rw [card_erase_of_mem (mem_erase.mpr ⟨hv_ne_r₀, hv_fib⟩), card_erase_of_mem hr₀_fib, hfib7]
                    have hNv_eq : G.neighborFinset v ∩ fib i₀ = ((fib i₀).erase r₀).erase v :=
                      eq_of_subset_of_card_le hNv_sub2 (by rw [htarget_card]; exact hNv_cap5)
                    have hv_univ : ∀ x ∈ fib i₀, x ≠ v → x ≠ r₀ → G.Adj v x := fun x hx hxv hxr => by
                      have hx_in : x ∈ ((fib i₀).erase r₀).erase v := mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxr, hx⟩⟩
                      have hxN : x ∈ G.neighborFinset v := (mem_inter.mp (hNv_eq.symm ▸ hx_in)).1
                      exact (G.mem_neighborFinset v x).mp hxN
                    have hs_z_or_u1 : s = z ∨ s = u₁ := by
                      rcases mem_insert.mp hs_in with hsz | hsS
                      · exact Or.inl hsz
                      · exact Or.inr (by
                          by_contra hsu1
                          exact hclean ⟨hsS, hsu1, hall2⟩)
                    have hv_zu : G.Adj v z ∨ G.Adj v u₁ := by
                      rcases hs_z_or_u1 with hsz | hsu1
                      · exact Or.inl (hsz ▸ hvs)
                      · exact Or.inr (hsu1 ▸ hvs)
                    let D : Finset V := insert v (insert u₁ (insert r₀ (insert w₁ {z})))
                    have hD_card : D.card ≤ 5 := by
                      dsimp [D]
                      have h1 := card_insert_le v (insert u₁ (insert r₀ (insert w₁ ({z} : Finset V))))
                      have h2 := card_insert_le u₁ (insert r₀ (insert w₁ ({z} : Finset V)))
                      have h3 := card_insert_le r₀ (insert w₁ ({z} : Finset V))
                      have h4 := card_insert_le w₁ ({z} : Finset V)
                      simp at h4; omega
                    have hD_conn : (G.induce (D : Set V)).Connected := by
                      have h1 : (G.induce (({z} : Finset V) : Set V)).Connected := by
                        simpa using (connected_insert_star G z ∅ (fun _ h => absurd h (notMem_empty _)))
                      have h2 : (G.induce ((insert w₁ {z} : Finset V) : Set V)).Connected :=
                        connected_insert_of_adj G {z} h1 w₁ z (mem_singleton_self _) ((hW1_full w₁ hw₁W1 z (mem_insert_self _ _)).symm)
                      have h3 : (G.induce ((insert r₀ (insert w₁ {z}) : Finset V) : Set V)).Connected :=
                        connected_insert_of_adj G (insert w₁ {z}) h2 r₀ z (mem_insert_of_mem (mem_singleton_self _)) hzr₀
                      have h4 : (G.induce ((insert u₁ (insert r₀ (insert w₁ {z})) : Finset V) : Set V)).Connected :=
                        connected_insert_of_adj G (insert r₀ (insert w₁ {z})) h3 u₁ r₀ (mem_insert_self _ _) hr₀u₁
                      rcases hv_zu with hvz' | hvu₁
                      · simpa [D] using (connected_insert_of_adj G (insert u₁ (insert r₀ (insert w₁ {z}))) h4 v z
                          (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))) hvz'.symm)
                      · simpa [D] using (connected_insert_of_adj G (insert u₁ (insert r₀ (insert w₁ {z}))) h4 v u₁
                          (mem_insert_self _ _) hvu₁.symm)
                    have hUncov_empty : (Finset.univ \ D).filter (fun x => ∀ d ∈ D, ¬ G.Adj d x) = ∅ := by
                      ext x; constructor
                      · intro hx
                        have hxnotD := (mem_sdiff.mp (mem_filter.mp hx).1).2
                        have hxno := (mem_filter.mp hx).2
                        rcases hpart x with hxz | hxS | hxW1 | hxR
                        · rw [hxz] at hxnotD; exfalso; exact hxnotD (by simp [D])
                        · exfalso; exact hxno w₁ (by simp [D]) (hW1_full w₁ hw₁W1 x (mem_insert_of_mem hxS))
                        · exfalso; exact hxno z (by simp [D]) ((G.mem_neighborFinset z x).mp (hW1_sub_z hxW1))
                        · obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hxR
                          by_cases hj0 : j = i₀
                          · rw [hj0] at hxj
                            by_cases hxins : x ∈ insert r₀ (G.neighborFinset r₀)
                            · rcases mem_insert.mp hxins with hxr | hxN
                              · rw [hxr] at hxnotD; exfalso; exact hxnotD (by simp [D])
                              · exfalso; exact hxno r₀ (by simp [D]) ((G.mem_neighborFinset r₀ x).mp hxN)
                            · by_cases hxv : x = v
                              · rw [hxv] at hxnotD; exfalso; exact hxnotD (by simp [D])
                              · have hxr : x ≠ r₀ := fun h => hxins (mem_insert.mpr (Or.inl h))
                                exfalso; exact hxno v (by simp [D]) (hv_univ x hxj hxv hxr)
                          · have hfj2 : (fib j).card = 2 := hall2 j (mem_erase.mpr ⟨hj0, hj⟩)
                            obtain ⟨⟨hxz_ne, hxS_ne⟩, hfx⟩ := (mem_filter.mp hxj).2
                            have hxu : G.Adj x z ∨ G.Adj x u₁ := by
                              by_contra hnox; push_neg at hnox
                              have hxsub : G.neighborFinset x ⊆ ((fib j).erase x) ∪ (G.neighborFinset x ∩ S) := fun t ht => by
                                have hxt := (G.mem_neighborFinset x t).mp ht
                                by_cases htz : t = z; exact absurd (htz ▸ hxt) hnox.1
                                by_cases htS : t ∈ S; exact mem_union_right _ (mem_inter.mpr ⟨ht, htS⟩)
                                exact mem_union_left _ (mem_erase.mpr ⟨hxt.ne.symm, mem_filter.mpr ⟨mem_univ t, ⟨htz, htS⟩,
                                  (hno ⟨x, hxz_ne, hxS_ne⟩ ⟨t, htz, htS⟩ hxt).symm.trans hfx⟩⟩)
                              have hSle : (G.neighborFinset x ∩ S).card ≤ 4 := by
                                have hsub' : G.neighborFinset x ∩ S ⊆ S.erase u₁ := fun t ht => by
                                  have hxS := (mem_inter.mp ht).2
                                  have hxt := (G.mem_neighborFinset x t).mp (mem_inter.mp ht).1
                                  exact mem_erase.mpr ⟨fun htu => hnox.2 (htu ▸ hxt), hxS⟩
                                have hle2 := card_le_card hsub'
                                rw [card_erase_of_mem hu₁S, hScard] at hle2
                                omega
                              have hle4 := (card_le_card hxsub).trans (card_union_le _ _)
                              have hcap1 : ((fib j).erase x).card = 1 := by rw [card_erase_of_mem hxj, hfj2]
                              rw [hcap1] at hle4
                              have hdeg := hrest x hxz_ne; rw [← G.card_neighborFinset_eq_degree] at hdeg
                              omega
                            rcases hxu with hxz' | hxu₁
                            · exfalso; exact hxno z (by simp [D]) (hxz'.symm)
                            · exfalso; exact hxno u₁ (by simp [D]) (hxu₁.symm)
                      · intro hx; exact False.elim ((notMem_empty x) hx)
                    have habs := cds_card_le_Delta_absurd G hConn hn hLs D ⟨z, by simp [D]⟩ hD_conn (by
                      have hUncov_card : ((Finset.univ \ D).filter (fun x => ∀ d ∈ D, ¬ G.Adj d x)).card = 0 := by
                        rw [hUncov_empty, card_empty]
                      have hΔ8''' : Δ = 8 := by omega
                      rw [hUncov_card, hΔ8''']
                      omega)
                    exact habs
                  · -- e(v)≥2: second z/S neighbour ⇒ D = {z,r₀,w₁} ∪ U (U ⊆ S, |U| = Δ−3, s₁∈U)
                    have htwo : 2 ≤ (G.neighborFinset v ∩ insert z S).card := by omega
                    have hex_S : ∃ s₁ ∈ S, G.Adj v s₁ := by
                      by_contra hno; push Not at hno
                      have hsub : G.neighborFinset v ∩ insert z S ⊆ {z} := fun t ht => by
                        rcases mem_insert.mp (mem_inter.mp ht).2 with htz | htS
                        · exact htz ▸ mem_singleton_self _
                        · exact absurd ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1) (hno t htS)
                      have hle := card_le_card hsub
                      rw [card_singleton] at hle
                      omega
                    obtain ⟨s₁, huS₁, hvs₁⟩ := hex_S
                    have hΔ_ge7 : 7 ≤ Δ := by
                      have hm1 : 1 ≤ miss_fi0.card := card_pos.mpr ⟨v, hv_miss⟩
                      have hmi := hmiss_exact
                      have hsum := hE_sum
                      omega
                    have hU : ∃ U : Finset V, U ⊆ S ∧ U.card = Δ - 3 ∧ s₁ ∈ U := by
                      by_cases hΔ_eq7 : Δ = 7
                      · have h3le : 3 ≤ (S.erase s₁).card := by rw [card_erase_of_mem huS₁, hScard]; omega
                        obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq h3le
                        refine ⟨insert s₁ T, ?_, ?_, ?_⟩
                        · intro t ht; rcases mem_insert.mp ht with rfl | htT
                          · exact huS₁
                          · exact (mem_erase.mp (hT_sub htT)).2
                        · have hins : s₁ ∉ T := fun hs₁T => (mem_erase.mp (hT_sub hs₁T)).1 rfl
                          rw [card_insert_of_notMem hins, hT_card]; omega
                        · exact mem_insert_self _ _
                      · have hΔ8' : Δ = 8 := by omega
                        refine ⟨S, Subset.refl S, ?_, huS₁⟩
                        omega
                    obtain ⟨U, hU_sub, hU_card, hU_s₁⟩ := hU
                    have hfib6 : 6 ≤ (fib i₀).card := by
                      have hm1 : 1 ≤ miss_fi0.card := card_pos.mpr ⟨v, hv_miss⟩
                      have hmi := hmiss_exact
                      omega
                    have hE_lt : E_oth < Δ - 3 := by
                      have hsum := hE_sum
                      have hΔ8' : Δ ≤ 8 := hΔ8
                      omega
                    have hU_dom_other : ∀ x ∈ other, ∃ u ∈ U, G.Adj u x := fun x hx => by
                      obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx
                      have hfj_miss : (S \ G.neighborFinset x).card ≤ (fib j).card - 1 := hR_miss_fib j (mem_of_mem_erase hj) x hxj
                      have hfj1 : (fib j).card - 1 ≤ E_oth := single_le_sum (fun k _ => Nat.zero_le ((fib k).card - 1)) hj
                      by_contra hnone; push Not at hnone
                      have hUsub : U ⊆ S \ G.neighborFinset x := fun u hu =>
                        mem_sdiff.mpr ⟨hU_sub hu, fun hux => hnone u hu ((G.mem_neighborFinset x u).mp hux).symm⟩
                      have hle := card_le_card hUsub
                      have hSdiff_lt : (S \ G.neighborFinset x).card < U.card := by omega
                      omega
                    let D : Finset V := insert r₀ (insert z (insert w₁ U))
                    have hD_card : D.card ≤ Δ := by
                      dsimp [D]
                      have h1 := card_insert_le r₀ (insert z (insert w₁ U))
                      have h2 := card_insert_le z (insert w₁ U)
                      have h3 := card_insert_le w₁ U
                      omega
                    have hD_conn : (G.induce (D : Set V)).Connected := by
                      dsimp [D]
                      have h1 := connected_insert_star G w₁ U fun u hu => hW1_full w₁ hw₁W1 u (mem_insert_of_mem (hU_sub hu))
                      have h2 := connected_insert_of_adj G (insert w₁ U) h1 z w₁ (mem_insert_self w₁ U) (hW1_full w₁ hw₁W1 z (mem_insert_self z S))
                      have h3 := connected_insert_of_adj G (insert z (insert w₁ U)) h2 r₀ z (mem_insert_self z (insert w₁ U)) hzr₀
                      exact h3
                    have hmiss_dom : ∀ w ∈ miss_fi0, ∃ d ∈ D, G.Adj d w := fun w hw => by
                      have hw_fib : w ∈ fib i₀ := (mem_sdiff.mp hw).1
                      obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hw_fib).2
                      have hw_zS : ∃ t ∈ insert z S, G.Adj w t := by
                        by_contra hnone; push Not at hnone
                        have hNw_sub : G.neighborFinset w ⊆ fib i₀ := fun t ht => by
                          have hwt := (G.mem_neighborFinset w t).mp ht
                          by_cases htz : t = z
                          · exact absurd (htz ▸ hwt) (hnone z (mem_insert_self _ _))
                          by_cases htS : t ∈ S
                          · exact absurd hwt (hnone t (mem_insert_of_mem htS))
                          · exact mem_filter.mpr ⟨mem_univ t, ⟨htz, htS⟩, (hno ⟨w, hwz, hwS⟩ ⟨t, htz, htS⟩ hwt).symm.trans hfw⟩
                        have hwnr₀ : ¬ G.Adj r₀ w := fun h => (mem_sdiff.mp hw).2 (mem_insert.mpr (Or.inr ((G.mem_neighborFinset r₀ w).mpr h)))
                        have hw_ne_r₀ : w ≠ r₀ := fun h => (mem_sdiff.mp hw).2 (mem_insert.mpr (Or.inl h))
                        have hNw_sub2 : G.neighborFinset w ⊆ ((fib i₀).erase r₀).erase w := fun t ht => by
                          have hwt := (G.mem_neighborFinset w t).mp ht
                          exact mem_erase.mpr ⟨hwt.ne.symm, mem_erase.mpr ⟨fun htr => hwnr₀ (htr ▸ hwt.symm), hNw_sub ht⟩⟩
                        have hle := card_le_card hNw_sub2
                        rw [card_erase_of_mem (mem_erase.mpr ⟨hw_ne_r₀, hw_fib⟩), card_erase_of_mem hr₀_fib] at hle
                        have hdegw : 6 ≤ (G.neighborFinset w).card := by
                          have h := hrest w hwz
                          rw [← G.card_neighborFinset_eq_degree] at h
                          exact h
                        have hfib_ge8 : 8 ≤ (fib i₀).card := by omega
                        have hfib_le7 : (fib i₀).card ≤ 7 := by omega
                        omega
                      obtain ⟨t, ht_in, hwt⟩ := hw_zS
                      by_cases htz : t = z
                      · exact ⟨z, by simp [D], (htz ▸ hwt).symm⟩
                      · have htS : t ∈ S := by rcases mem_insert.mp ht_in with htz' | htS'; exact absurd htz' htz; exact htS'
                        by_cases hΔ_eq7 : Δ = 7
                        · have hmiss_sing : miss_fi0 = {v} := by
                            refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
                            · by_cases hxv : x = v; exact hxv ▸ mem_singleton_self _
                              have hsub : ({x, v} : Finset V) ⊆ miss_fi0 := insert_subset hx (singleton_subset_iff.mpr hv_miss)
                              have hle2 := card_le_card hsub
                              have h2 : 2 ≤ ({x, v} : Finset V).card := by rw [card_pair hxv]
                              have hm1 : miss_fi0.card = 1 := by
                                have hmi := hmiss_exact
                                have hsum := hE_sum
                                have hmpos : 1 ≤ miss_fi0.card := card_pos.mpr ⟨v, hv_miss⟩
                                omega
                              omega
                            · have hm1 : miss_fi0.card = 1 := by
                                have hmi := hmiss_exact
                                have hsum := hE_sum
                                have hmpos : 1 ≤ miss_fi0.card := card_pos.mpr ⟨v, hv_miss⟩
                                omega
                              rw [card_singleton, hm1]
                          have hwv : w = v := by rw [hmiss_sing] at hw; exact mem_singleton.mp hw
                          exact ⟨s₁, by dsimp [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hU_s₁)), (hwv ▸ hvs₁).symm⟩
                        · have hΔ8' : Δ = 8 := by omega
                          have hUeq : U = S := eq_of_subset_of_card_le hU_sub (by rw [hU_card, hΔ8', hScard])
                          exact ⟨t, by dsimp [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (hUeq.symm ▸ htS))), hwt.symm⟩
                    let Uncov := (Finset.univ \ D).filter (fun x => ∀ d ∈ D, ¬ G.Adj d x)
                    have hUncov_empty : Uncov = ∅ := by
                      ext x; constructor
                      · intro hx
                        have hxnotD := (mem_sdiff.mp (mem_filter.mp hx).1).2
                        have hxno := (mem_filter.mp hx).2
                        rcases hpart x with hxz | hxS | hxW1 | hxR
                        · rw [hxz] at hxnotD; exfalso; exact hxnotD (by simp [D])
                        · exfalso; exact hxno w₁ (by simp [D]) (hW1_full w₁ hw₁W1 x (mem_insert_of_mem hxS))
                        · exfalso; exact hxno z (by simp [D]) ((G.mem_neighborFinset z x).mp (hW1_sub_z hxW1))
                        · by_cases hxf : x ∈ fib i₀
                          · by_cases hxr : x = r₀
                            · rw [hxr] at hxnotD; exfalso; exact hxnotD (by simp [D])
                            · by_cases hxN : x ∈ G.neighborFinset r₀
                              · exfalso; exact hxno r₀ (by simp [D]) ((G.mem_neighborFinset r₀ x).mp hxN)
                              · have hxmiss : x ∈ miss_fi0 := mem_sdiff.mpr ⟨hxf, fun hins => (mem_insert.mp hins).elim hxr hxN⟩
                                rcases hmiss_dom x hxmiss with ⟨d, hdD, hdx⟩
                                exfalso; exact hxno d hdD hdx
                          · have hxother : x ∈ other := by
                              obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hxR
                              have hj0 : j ≠ i₀ := fun h => hxf (h ▸ hxj)
                              exact mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hj0, hj⟩, hxj⟩
                            rcases hU_dom_other x hxother with ⟨u, huU, hux⟩
                            have huD : u ∈ D := by dsimp [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem huU))
                            exfalso; exact hxno u huD hux
                      · intro hx; exact False.elim ((notMem_empty x) hx)
                    have hUncov_card : Uncov.card = 0 := by rw [hUncov_empty, card_empty]
                    have hbud : D.card + Uncov.card ≤ Δ := by
                      rw [hUncov_card, Nat.add_zero]
                      exact hD_card
                    exact cds_card_le_Delta_absurd G hConn hn hLs D ⟨w₁, by simp [D]⟩ hD_conn (by simpa [Uncov] using hbud)
              · -- e(v)=0: no miss vertex sees z∪S ⇒ miss=∅, fib i₀=5, r₀ dominates
                have hmiss_empty : miss_fi0 = ∅ := by
                  by_contra hne
                  have hmn : miss_fi0.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
                  obtain ⟨v, hv_miss⟩ := hmn
                  have hNv0 : (G.neighborFinset v ∩ insert z S).card = 0 := by
                    have hno : ¬ 1 ≤ (G.neighborFinset v ∩ insert z S).card := by
                      intro hle; exact hex_v ⟨v, hv_miss, hle⟩
                    omega
                  have hNv0' : G.neighborFinset v ∩ insert z S = ∅ := card_eq_zero.mp hNv0
                  have hv_fib : v ∈ fib i₀ := (mem_sdiff.mp hv_miss).1
                  obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hv_fib).2
                  have hNv_sub_fib : G.neighborFinset v ⊆ fib i₀ := fun t ht => by
                    have hvt := (G.mem_neighborFinset v t).mp ht
                    by_cases htz : t = z
                    · have : t ∈ G.neighborFinset v ∩ insert z S := mem_inter.mpr ⟨ht, htz ▸ mem_insert_self _ _⟩
                      exact False.elim ((notMem_empty t) (hNv0' ▸ this))
                    by_cases htS : t ∈ S
                    · have : t ∈ G.neighborFinset v ∩ insert z S := mem_inter.mpr ⟨ht, mem_insert_of_mem htS⟩
                      exact False.elim ((notMem_empty t) (hNv0' ▸ this))
                    · exact mem_filter.mpr ⟨mem_univ t, ⟨htz, htS⟩, (hno ⟨v, hvz, hvS⟩ ⟨t, htz, htS⟩ hvt).symm.trans hfv⟩
                  have hv_nr₀ : ¬ G.Adj r₀ v := fun h =>
                    (mem_sdiff.mp hv_miss).2 (mem_insert.mpr (Or.inr ((G.mem_neighborFinset r₀ v).mpr h)))
                  have hv_ne_r₀ : v ≠ r₀ := fun h => (mem_sdiff.mp hv_miss).2 (mem_insert.mpr (Or.inl h))
                  have hNv_sub2 : G.neighborFinset v ⊆ ((fib i₀).erase r₀).erase v := fun t ht => by
                    have htv := (G.mem_neighborFinset v t).mp ht
                    exact mem_erase.mpr ⟨htv.ne.symm, mem_erase.mpr ⟨fun htr => hv_nr₀ (htr ▸ htv.symm), hNv_sub_fib ht⟩⟩
                  have hle := card_le_card hNv_sub2
                  rw [card_erase_of_mem (mem_erase.mpr ⟨hv_ne_r₀, hv_fib⟩), card_erase_of_mem hr₀_fib] at hle
                  have hdegv : 6 ≤ (G.neighborFinset v).card := by
                    have h := hrest v hvz
                    rw [← G.card_neighborFinset_eq_degree] at h
                    exact h
                  have hfib_ge8 : 8 ≤ (fib i₀).card := by omega
                  have hfib_le7 : (fib i₀).card ≤ 7 := by
                    have hsum := hE_sum
                    omega
                  omega
                have hfib5 : (fib i₀).card = 5 := by
                  have hmi := miss_add_deg_eq G z r₀ (fib i₀) miss_fi0 S hr₀_fib hzr₀ hzS hdisj_fib_S rfl hNsub
                  rw [hmiss_empty, hdeg6, hc1] at hmi
                  simp at hmi
                  omega
                have hE_eq : E_oth = Δ - 4 := by
                  have hsum := hE_sum
                  rw [hfib5] at hsum
                  omega
                have hr₀_dom : ∀ v ∈ fib i₀, v = r₀ ∨ G.Adj r₀ v :=
                  r0_dominates_fib_of_miss_empty G r₀ (fib i₀) miss_fi0 rfl hmiss_empty
                let other : Finset V := (I2.erase i₀).biUnion fib
                have hsum_sdiff : (∑ v ∈ other, (S \ G.neighborFinset v).card) ≤
                    ∑ j ∈ I2.erase i₀, (fib j).card * ((fib j).card - 1) := by
                  change (∑ v ∈ (I2.erase i₀).biUnion fib, (S \ G.neighborFinset v).card) ≤
                    ∑ j ∈ I2.erase i₀, (fib j).card * ((fib j).card - 1)
                  calc (∑ v ∈ (I2.erase i₀).biUnion fib, (S \ G.neighborFinset v).card)
                      = ∑ j ∈ I2.erase i₀, ∑ v ∈ fib j, (S \ G.neighborFinset v).card := by
                          rw [sum_biUnion (fun i _ j _ hij => hfib_disj (mem_univ i) (mem_univ j) hij)]
                    _ ≤ ∑ j ∈ I2.erase i₀, ∑ _v ∈ fib j, ((fib j).card - 1) := by
                          refine sum_le_sum fun j hj => sum_le_sum fun v hv => hR_miss_fib j (mem_of_mem_erase hj) v hv
                    _ = ∑ j ∈ I2.erase i₀, (fib j).card * ((fib j).card - 1) := by
                          refine sum_congr rfl fun j hj => ?_
                          rw [sum_const, smul_eq_mul]
                have hsum_le5 : ∑ j ∈ I2.erase i₀, (fib j).card * ((fib j).card - 1) ≤ 5 * E_oth := by
                  calc ∑ j ∈ I2.erase i₀, (fib j).card * ((fib j).card - 1)
                      ≤ ∑ j ∈ I2.erase i₀, (E_oth + 1) * ((fib j).card - 1) := sum_le_sum fun j hj => by
                          have hfj1 : (fib j).card - 1 ≤ E_oth := single_le_sum (fun k _ => Nat.zero_le ((fib k).card - 1)) hj
                          have hfjE : (fib j).card ≤ E_oth + 1 := by omega
                          exact Nat.mul_le_mul_right ((fib j).card - 1) hfjE
                    _ = (E_oth + 1) * (∑ j ∈ I2.erase i₀, ((fib j).card - 1)) := by rw [← Finset.mul_sum]
                    _ = (E_oth + 1) * E_oth := by
                          change (E_oth + 1) * E_oth = (E_oth + 1) * E_oth
                          rfl
                    _ ≤ 5 * E_oth := by
                          have hE5 : E_oth + 1 ≤ 5 := by omega
                          exact Nat.mul_le_mul_right E_oth hE5
                have hother_le : ∑ v ∈ other, (S \ G.neighborFinset v).card ≤ 5 * E_oth :=
                  le_trans hsum_sdiff hsum_le5
                obtain ⟨u, huS, hu_le⟩ := exists_single_dominates_le G S other E_oth (by omega : 0 < S.card)
                  (by simpa [hScard] using hother_le)
                let D : Finset V := insert u Dbase
                have hD_card : D.card ≤ 4 := by
                  dsimp [D]
                  have h1 := card_insert_le u Dbase
                  have h3 : Dbase.card ≤ 3 := hDbase_card
                  omega
                have hD_conn : (G.induce (D : Set V)).Connected := by
                  dsimp [D]
                  exact connected_insert_of_adj G Dbase hDbase_conn u w₁ (by simp [Dbase])
                    (hW1_full w₁ hw₁W1 u (mem_insert_of_mem huS))
                let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                have hUncov_sub : Uncov ⊆ other.filter (fun v => ¬ G.Adj u v) := fun v hv => by
                  have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
                  have hvno := (mem_filter.mp hv).2
                  rcases hpart v with hvz | hvS | hvW1 | hvR
                  · rw [hvz] at hvno
                    exact absurd (hW1_full w₁ hw₁W1 z (mem_insert_self _ _)) (hvno w₁ (by simp [D, Dbase]))
                  · exact absurd (hW1_full w₁ hw₁W1 v (mem_insert_of_mem hvS)) (hvno w₁ (by simp [D, Dbase]))
                  · exact absurd (hW1_full v hvW1 u (mem_insert_of_mem huS)).symm (hvno u (by simp [D]))
                  · by_cases hvf : v ∈ fib i₀
                    · rcases hr₀_dom v hvf with hvr | hrv
                      · rw [hvr] at hvnotD; exact absurd (by simp [D, Dbase]) hvnotD
                      · exact absurd hrv (hvno r₀ (by simp [D, Dbase]))
                    · have hvother : v ∈ other := by
                        obtain ⟨j, hj, hvj⟩ := mem_biUnion.mp hvR
                        have hj0 : j ≠ i₀ := fun h => hvf (h ▸ hvj)
                        exact mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hj0, hj⟩, hvj⟩
                      exact mem_filter.mpr ⟨hvother, hvno u (by simp [D])⟩
                have hUncov_le : Uncov.card ≤ E_oth := (card_le_card hUncov_sub).trans hu_le
                have hbud : D.card + Uncov.card ≤ Δ := by
                  have hΔ : 4 + E_oth = Δ := by omega
                  omega
                exact cds_card_le_Delta_absurd G hConn hn hLs D ⟨u, by simp [D]⟩ hD_conn (by simpa [Uncov] using hbud)
          · exact hclose_Dbase_U Dbase miss_fi0 (by simp [Dbase]) (by simp [Dbase]) hDbase_conn hcov
              (a0_budget G z r₀ (fib i₀) miss_fi0 S Δ E_oth Dbase hr₀_fib hzr₀ hzS hdisj_fib_S rfl hNsub
                hDbase_card hE_sum (by
                  have hc : (G.neighborFinset r₀ ∩ S).card = 1 := by omega
                  have h6 : 6 ≤ G.degree r₀ := hrest r₀ hr₀z
                  have h7 : 7 ≤ G.degree r₀ := by omega
                  omega)) hno_5_z
      · have hno_5_nz : E_oth = 4 → ¬ (∃ j ∈ I2.erase i₀, 5 ≤ (fib j).card ∧ ∃ r ∈ fib j, (G.neighborFinset r ∩ S).card ≤ 1) := by
          intro hE4 ⟨j, hj_er, hfj5, _⟩
          have h1 : (fib i₀).card - 1 + ((fib j).card - 1) ≤ Δ := by
            have := single_le_sum (fun k _ => Nat.zero_le ((fib k).card - 1)) hj_er; omega
          have hfi₀_6 : 6 ≤ (fib i₀).card := by
            have h1 := (card_le_card hr₀_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le _ _) _))
            -- actually z not in N(r0)!
            have hsub_nz : G.neighborFinset r₀ ⊆ ((fib i₀).erase r₀) ∪ (G.neighborFinset r₀ ∩ S) := fun t ht => by
              rcases mem_union.mp (hr₀_sub ht) with hF | hzS'
              · exact mem_union_left _ hF
              · rcases mem_insert.mp hzS' with htz | htS'
                · exact absurd (htz ▸ (G.mem_neighborFinset r₀ t).mp ht).symm hzr₀
                · exact mem_union_right _ htS'
            have hle := (card_le_card hsub_nz).trans (card_union_le _ _)
            rw [card_erase_of_mem hr₀_fib] at hle; omega
          omega
        have hr₀_sub_nz : G.neighborFinset r₀ ⊆ ((fib i₀).erase r₀) ∪ (G.neighborFinset r₀ ∩ S) := fun t ht => by
          rcases mem_union.mp (hr₀_sub ht) with hF | hzS'
          · exact mem_union_left _ hF
          · rcases mem_insert.mp hzS' with htz | htS'
            · exact absurd (htz ▸ (G.mem_neighborFinset r₀ t).mp ht).symm hzr₀
            · exact mem_union_right _ htS'
        have hmiss_nz : ((fib i₀) \ insert r₀ (G.neighborFinset r₀)).card ≤ (fib i₀).card - 7 + (G.neighborFinset r₀ ∩ S).card := by
          have hsub2 : G.neighborFinset r₀ ⊆ (G.neighborFinset r₀ ∩ (fib i₀).erase r₀) ∪ (G.neighborFinset r₀ ∩ S) := fun t ht => by
            rcases mem_union.mp (hr₀_sub_nz ht) with hF | hS'
            · exact mem_union_left _ (mem_inter.mpr ⟨ht, hF⟩)
            · exact mem_union_right _ hS'
          have hc2 := (card_le_card hsub2).trans (card_union_le _ _)
          have hdeg_r₀ := hrest r₀ hr₀z
          rw [← G.card_neighborFinset_eq_degree] at hdeg_r₀
          have heq_m : (fib i₀) \ insert r₀ (G.neighborFinset r₀) = ((fib i₀).erase r₀) \ G.neighborFinset r₀ := by
            ext t; simp only [mem_sdiff, mem_insert, mem_erase, G.mem_neighborFinset]; tauto
          rw [heq_m, card_sdiff, card_erase_of_mem hr₀_fib]; omega
        have hfi₀_6 : 6 ≤ (fib i₀).card := by
          have := (card_le_card hr₀_sub_nz).trans (card_union_le _ _); rw [card_erase_of_mem hr₀_fib] at this; omega
        by_cases hex_u1 : 0 < (G.neighborFinset r₀ ∩ S).card
        · obtain ⟨u₁, hu₁⟩ := card_pos.mp hex_u1
          have hu₁S : u₁ ∈ S := (mem_inter.mp hu₁).2
          have hr₀u₁ : G.Adj r₀ u₁ := (G.mem_neighborFinset r₀ u₁).mp (mem_inter.mp hu₁).1
          let Dbase : Finset V := {u₁, r₀, w₁}
          have hDbase_card : Dbase.card ≤ 3 := by
            change ({u₁, r₀, w₁} : Finset V).card ≤ 3
            have h1 := card_insert_le u₁ ({r₀, w₁} : Finset V); have h2 := card_insert_le r₀ ({w₁} : Finset V)
            simp at h2; omega
          have hDbase_conn : (G.induce (Dbase : Set V)).Connected := by
            have h := connected_insert_star G u₁ {r₀, w₁} fun t ht => by
              rcases mem_insert.mp ht with rfl | ht'; exact hr₀u₁.symm; rw [mem_singleton.mp ht']
              exact (hW1_full w₁ hw₁W1 u₁ (mem_insert_of_mem hu₁S)).symm
            simpa only [Dbase] using h
          exact hclose_Dbase_U Dbase ((fib i₀) \ insert r₀ (G.neighborFinset r₀))
            (by simp [Dbase]) (by simp [Dbase]) hDbase_conn
            (fun v hv => by
              by_cases hvr : v = r₀
              · exact Or.inl (by simp [Dbase, hvr])
              · refine Or.inr ⟨r₀, by simp [Dbase], ?_⟩
                have hvins : v ∈ insert r₀ (G.neighborFinset r₀) := by
                  by_contra hno
                  exact (mem_sdiff.mp hv).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, hno⟩)
                rcases mem_insert.mp hvins with rfl | hvN
                · exact False.elim (hvr rfl)
                · exact (G.mem_neighborFinset r₀ v).mp hvN)
            (a0_budget_nz G z r₀ (fib i₀) ((fib i₀) \ insert r₀ (G.neighborFinset r₀)) S Δ E_oth Dbase
              hr₀_fib hzr₀ (Disjoint.mono_left (subset_biUnion_of_mem fib (mem_univ i₀)) hdisj_zS) rfl
              (fun t ht => by
                rcases mem_union.mp (hr₀_sub_nz ht) with hF | hS'
                · exact mem_union_left _ (mem_of_mem_erase hF)
                · exact mem_union_right _ (mem_insert_of_mem (mem_inter.mp hS').2))
              hDbase_card hE_sum (by
                have hc : (G.neighborFinset r₀ ∩ S).card = 1 := by omega
                have h6 : 6 ≤ G.degree r₀ := hrest r₀ hr₀z
                omega))
            hno_5_nz
        · have hr₀_S0 : (G.neighborFinset r₀ ∩ S).card = 0 := by omega
          have hfi₀_7 : 7 ≤ (fib i₀).card := by
            have := (card_le_card hr₀_sub_nz).trans (card_union_le _ _); rw [card_erase_of_mem hr₀_fib] at this; omega
          have hE_le2 : E_oth ≤ 2 := by omega
          let K := (fib i₀) ∩ insert r₀ (G.neighborFinset r₀)
          have hr₀_K : r₀ ∈ K := mem_inter.mpr ⟨hr₀_fib, mem_insert_self _ _⟩
          have hK_dom : ∀ t ∈ K, t = r₀ ∨ G.Adj r₀ t := fun t ht => by
            rcases mem_insert.mp (mem_inter.mp ht).2 with rfl | h2; exact Or.inl rfl
            exact Or.inr ((G.mem_neighborFinset r₀ t).mp h2)
          have hK_conn : (G.induce (K : Set V)).Connected := by
            have h := connected_insert_star G r₀ (K.erase r₀) fun t ht =>
              (hK_dom t (mem_erase.mp ht).2).resolve_left (mem_erase.mp ht).1
            rwa [← Finset.insert_erase hr₀_K]
          have hw₁_nK : w₁ ∉ K := fun h => (Finset.disjoint_left.mp hdisj_W1R) hw₁W1 (mem_biUnion.mpr ⟨i₀, hi₀I2, (mem_inter.mp h).1⟩)
          have hmiss_K : (fib i₀ \ K).card ≤ (fib i₀).card - 7 := by
            have heq : fib i₀ \ K = fib i₀ \ insert r₀ (G.neighborFinset r₀) := by
              ext t; by_cases htf : t ∈ fib i₀ <;> simp [K, htf]
            rw [heq]; omega
          obtain ⟨a₀, ha₀K, b₀, hb₀K, ha₀b₀⟩ :=
            exists_edge_leaving_k1 G hConn K ⟨r₀, hr₀_K⟩ ⟨w₁, mem_sdiff.mpr ⟨mem_univ w₁, hw₁_nK⟩⟩
          have ha₀r₀ : a₀ ∈ insert a₀ ({r₀} : Finset V) := mem_insert_self _ _
          have hD0_conn : (G.induce ((insert a₀ ({r₀} : Finset V) : Finset V) : Set V)).Connected := by
            have hsingleton : ({r₀} : Finset V) = insert r₀ ∅ := by ext t; simp
            rw [hsingleton]
            by_cases har : a₀ = r₀
            · subst a₀
              rw [Finset.insert_idem]
              exact connected_insert_star G r₀ ∅ (fun _ h => absurd h (notMem_empty _))
            · rw [Finset.insert_comm]
              exact connected_insert_star G r₀ (insert a₀ ∅) fun t ht => by
                have ht' : t = a₀ := by simpa using ht
                rw [ht']
                exact (hK_dom a₀ ha₀K).resolve_left har
          have hD0_card : (insert a₀ ({r₀} : Finset V)).card ≤ 2 := by
            have := card_insert_le a₀ ({r₀} : Finset V); rw [card_singleton] at this; omega
          have hclose_b_out : ∀ (K0 miss0 D0 : Finset V) (a' b' : V),
              (∀ t ∈ fib i₀, t ∈ K0 ∨ t ∈ miss0) →
              (∀ t ∈ K0, t ∈ D0 ∨ ∃ d ∈ D0, G.Adj d t) →
              r₀ ∈ D0 → a' ∈ D0 → (G.induce (D0 : Set V)).Connected →
              G.Adj a' b' → (b' = z ∨ b' ∈ S ∨ b' ∈ W1) →
              E_oth ≤ 1 →
              D0.card + (if b' = z then 2 else 1) + 2 + miss0.card + E_oth ≤ Δ ∨
              (b' ∈ S ∧ D0.card + 3 + miss0.card + E_oth ≤ Δ) → False := by
            intro K0 miss0 D0 a' b' hK0_cov hK0_dom hr₀D ha'D hD0_conn ha'b' hb'_out hE_le1 hbud
            rcases hb'_out with hbz | hb'S | hb'W1
            · subst b'
              obtain ⟨U, hU_sub, hU2⟩ := exists_subset_card_eq (by omega : 2 ≤ S.card)
              obtain ⟨u₀, hu₀U⟩ := card_pos.mp (by omega : 0 < U.card)
              let D := (insert w₁ (insert z D0)) ∪ U
              have hD_card : D.card ≤ D0.card + 4 := by
                dsimp [D]
                have h1 := card_union_le (insert w₁ (insert z D0)) U
                have h2 := card_insert_le w₁ (insert z D0); have h3 := card_insert_le z D0; omega
              have hD_conn : (G.induce (D : Set V)).Connected := by
                have h1 := connected_insert_of_adj G D0 hD0_conn z a' ha'D ha'b'
                have h2 := connected_insert_of_adj G (insert z D0) h1 w₁ z (mem_insert_self _ _)
                  (hW1_full w₁ hw₁W1 z (mem_insert_self _ _)).symm
                have h_to_w1 : ∀ t ∈ D, ReachIn G D t w₁ := fun t ht => by
                  rcases mem_union.mp ht with ht0 | htU
                  · exact reachIn_mono subset_union_left (reachIn_of_induce h2 ht0 (mem_insert_self _ _))
                  · exact ⟨SimpleGraph.Walk.cons (hW1_full w₁ hw₁W1 t (mem_insert_of_mem (hU_sub htU))).symm SimpleGraph.Walk.nil,
                      fun x hx => by simp at hx; rcases hx with rfl | rfl; exact mem_union_right _ htU; exact mem_union_left _ (mem_insert_self _ _)⟩
                exact isConnectedSet_to_induce_s6 G ⟨⟨w₁, mem_union_left _ (mem_insert_self _ _)⟩, fun x hx y hy =>
                  reachIn_trans (h_to_w1 x hx) (reachIn_symm (h_to_w1 y hy))⟩
              let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
              have hUncov_sub : Uncov ⊆ miss0 := fun v hv => by
                have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                rcases hpart v with rfl | hvS | hvW1 | hvR
                · exact absurd (mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _))) hvnotD
                · exact absurd (hW1_full w₁ hw₁W1 v (mem_insert_of_mem hvS)) (hvno w₁ (mem_union_left _ (mem_insert_self _ _)))
                · exact absurd (hW1_full v hvW1 u₀ (mem_insert_of_mem (hU_sub hu₀U))).symm (hvno u₀ (mem_union_right _ hu₀U))
                · by_cases hvf : v ∈ fib i₀
                  · by_contra hnm; rcases hK0_cov v hvf with hK | hms
                    · rcases hK0_dom v hK with hvD | ⟨d, hd, hdv⟩
                      · exact hvnotD (mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem hvD)))
                      · exact hvno d (mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem hd))) hdv
                    · exact hnm hms
                  · exfalso
                    obtain ⟨j, hj, hvj⟩ := mem_biUnion.mp hvR
                    have hj0 : j ≠ i₀ := fun h => hvf (h ▸ hvj)
                    have hfj2 : 2 ≤ (fib j).card := (mem_filter.mp hj).2
                    have h1 := single_le_sum (fun k _ => Nat.zero_le ((fib k).card - 1)) (mem_erase.mpr ⟨hj0, hj⟩)
                    have hfj_le3 : (fib j).card ≤ 3 := by omega
                    by_cases hfj3 : (fib j).card = 3
                    · have hvz : ¬ G.Adj z v := hvno z (mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _)))
                      have hmiss := hR_miss_fib_nz j hj v hvj hvz
                      have hadj_u : ∃ u ∈ U, G.Adj u v := by
                        by_contra hnone
                        have hUsub_sdiff : U ⊆ S \ G.neighborFinset v := by
                          intro u huU
                          exact mem_sdiff.mpr ⟨hU_sub huU, fun hadj => hnone ⟨u, huU, ((G.mem_neighborFinset v u).mp hadj).symm⟩⟩
                        have hUle : U.card ≤ (S \ G.neighborFinset v).card := card_le_card hUsub_sdiff
                        have hsd1 : (S \ G.neighborFinset v).card ≤ 1 := by omega
                        have hU2le : 2 ≤ U.card := by omega
                        omega
                      obtain ⟨u, huU, huv⟩ := hadj_u
                      exact hvno u (mem_union_right _ huU) huv
                    · have hfj2' : (fib j).card = 2 := by omega
                      obtain ⟨u, huU, huv⟩ := htwo_dom U hU_sub (by omega) j hj hfj2' v hvj
                      exact hvno u (mem_union_right _ huU) huv
              have hUncov_le : Uncov.card ≤ miss0.card := card_le_card hUncov_sub
              have habs := cds_absorption G hConn D ⟨w₁, mem_union_left _ (mem_insert_self _ _)⟩ hD_conn
              have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by
                rcases hbud with h1 | h2
                · rw [if_pos rfl] at h1; omega
                · exact False.elim (hzS h2.1)
              have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
              push_cast at h12r; linarith
            · have hE_le2' : E_oth ≤ 2 := by omega
              obtain ⟨u₂, hu₂⟩ := card_pos.mp (by rw [card_erase_of_mem hb'S]; omega : 0 < (S.erase b').card)
              have hu₂S : u₂ ∈ S := (mem_erase.mp hu₂).2
              let Dbase' := insert w₁ (insert b' D0)
              have hDbase'_conn : (G.induce (Dbase' : Set V)).Connected :=
                connected_insert_of_adj G (insert b' D0)
                  (connected_insert_of_adj G D0 hD0_conn b' a' ha'D ha'b')
                  w₁ b' (mem_insert_self _ _) (hW1_full w₁ hw₁W1 b' (mem_insert_of_mem hb'S)).symm
              have hDbase'_card : Dbase'.card ≤ D0.card + 2 := by
                dsimp [Dbase']
                have h1 := card_insert_le w₁ (insert b' D0); have h2 := card_insert_le b' D0; omega
              -- Wait: if b' in S, we can use Dbase' ∪ {u2} (size D0.card + 3) if E_oth=1, or hclose_Dbase_U if D0.card=2 (4+2+miss+E<=Δ)!
              -- Actually with D0.card <= 3 (only when miss0=0 and fi0>=7 -> Delta=8, E_oth<=1!), Dbase' ∪ {u2} has card <= 6, Uncov subset R_ge3 (0 since E_oth<=1)!
              by_cases hE_le1' : E_oth ≤ 1
              · let D := insert u₂ Dbase'
                have hD_card : D.card ≤ D0.card + 3 := (card_insert_le u₂ Dbase').trans (by omega)
                have hD_conn : (G.induce (D : Set V)).Connected :=
                  connected_insert_of_adj G Dbase' hDbase'_conn u₂ w₁ (mem_insert_self _ _)
                    (hW1_full w₁ hw₁W1 u₂ (mem_insert_of_mem hu₂S))
                have hR_le2 : ∀ v ∈ R \ fib i₀, ∃ j ∈ I2, (fib j).card = 2 ∧ v ∈ fib j := fun v hv => by
                  obtain ⟨j, hj, hvj⟩ := mem_biUnion.mp (mem_sdiff.mp hv).1
                  have hj0 : j ≠ i₀ := fun h => (mem_sdiff.mp hv).2 (h ▸ hvj)
                  have h1 := single_le_sum (fun k _ => Nat.zero_le ((fib k).card - 1)) (mem_erase.mpr ⟨hj0, hj⟩)
                  have hfj2 : 2 ≤ (fib j).card := (mem_filter.mp hj).2
                  exact ⟨j, hj, by omega, hvj⟩
                let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                have hUncov_sub : Uncov ⊆ miss0 := fun v hv => by
                  have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                  rcases hpart v with hvz | hvS | hvW1 | hvR
                  · rw [hvz] at hvno; exact absurd (hW1_full w₁ hw₁W1 z (mem_insert_self _ _)) (hvno w₁ (mem_insert_of_mem (mem_insert_self _ _)))
                  · exact absurd (hW1_full w₁ hw₁W1 v (mem_insert_of_mem hvS)) (hvno w₁ (mem_insert_of_mem (mem_insert_self _ _)))
                  · exfalso
                    have hsub : {b', u₂} ⊆ S := insert_subset hb'S (singleton_subset_iff.mpr hu₂S)
                    exact hvno b' (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
                      (hW1_full v hvW1 b' (mem_insert_of_mem hb'S)).symm
                  · by_cases hvf : v ∈ fib i₀
                    · by_contra hnm; rcases hK0_cov v hvf with hK | hms
                      · rcases hK0_dom v hK with hvD | ⟨d, hd, hdv⟩
                        · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hvD)))
                        · exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd))) hdv
                      · exact hnm hms
                    · exfalso
                      obtain ⟨j, hj, hfj2, hvj⟩ := hR_le2 v (mem_sdiff.mpr ⟨hvR, hvf⟩)
                      obtain ⟨u, huU, huv⟩ := htwo_dom {b', u₂} (insert_subset hb'S (singleton_subset_iff.mpr hu₂S))
                        (by rw [card_pair (mem_erase.mp hu₂).1.symm]) j hj hfj2 v hvj
                      rcases mem_insert.mp huU with rfl | huU'
                      · exact hvno u (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) huv
                      · rw [mem_singleton.mp huU'] at huv; exact hvno u₂ (mem_insert_self _ _) huv
                have hUncov_le : Uncov.card ≤ miss0.card := card_le_card hUncov_sub
                have habs := cds_absorption G hConn D ⟨w₁, mem_insert_of_mem (mem_insert_self _ _)⟩ hD_conn
                have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by
                  rcases hbud with h1 | h2
                  · by_cases hbz : b' = z; exact absurd (hbz ▸ hb'S) hzS; rw [if_neg hbz] at h1; omega
                  · omega
                have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
                push_cast at h12r; linarith
              · exact False.elim (hE_le1' hE_le1)
            · have hb'nW1 : b' ∈ W1 := hb'W1
              obtain ⟨U, hU_sub, hU2⟩ := exists_subset_card_eq (by omega : 2 ≤ S.card)
              obtain ⟨u₀, hu₀U⟩ := card_pos.mp (by omega : 0 < U.card)
              let Dbase' := insert b' D0
              have hDbase'_conn : (G.induce (Dbase' : Set V)).Connected :=
                connected_insert_of_adj G D0 hD0_conn b' a' ha'D ha'b'
              have hDbase'_card : Dbase'.card ≤ D0.card + 1 := card_insert_le b' D0
              by_cases hE_le1' : E_oth ≤ 1
              · let D := Dbase' ∪ U
                have hD_card : D.card ≤ D0.card + 3 := (card_union_le Dbase' U).trans (by omega)
                have hD_conn : (G.induce (D : Set V)).Connected := by
                  have h_to_b' : ∀ t ∈ D, ReachIn G D t b' := fun t ht => by
                    rcases mem_union.mp ht with htD | htU
                    · exact reachIn_mono subset_union_left (reachIn_of_induce hDbase'_conn htD (mem_insert_self _ _))
                    · exact ⟨SimpleGraph.Walk.cons (hW1_full b' hb'nW1 t (mem_insert_of_mem (hU_sub htU))).symm SimpleGraph.Walk.nil,
                        fun x hx => by simp at hx; rcases hx with rfl | rfl; exact mem_union_right _ htU; exact mem_union_left _ (mem_insert_self _ _)⟩
                  exact isConnectedSet_to_induce_s6 G ⟨⟨b', mem_union_left _ (mem_insert_self _ _)⟩, fun x hx y hy =>
                    reachIn_trans (h_to_b' x hx) (reachIn_symm (h_to_b' y hy))⟩
                have hR_le2 : ∀ v ∈ R \ fib i₀, ∃ j ∈ I2, (fib j).card = 2 ∧ v ∈ fib j := fun v hv => by
                  obtain ⟨j, hj, hvj⟩ := mem_biUnion.mp (mem_sdiff.mp hv).1
                  have hj0 : j ≠ i₀ := fun h => (mem_sdiff.mp hv).2 (h ▸ hvj)
                  have h1 := single_le_sum (fun k _ => Nat.zero_le ((fib k).card - 1)) (mem_erase.mpr ⟨hj0, hj⟩)
                  have hfj2 : 2 ≤ (fib j).card := (mem_filter.mp hj).2
                  exact ⟨j, hj, by omega, hvj⟩
                let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                have hUncov_sub : Uncov ⊆ miss0 := fun v hv => by
                  have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                  rcases hpart v with hvz | hvS | hvW1 | hvR
                  · rw [hvz] at hvno; exact absurd (hW1_full b' hb'nW1 z (mem_insert_self _ _)) (hvno b' (mem_union_left _ (mem_insert_self _ _)))
                  · exact absurd (hW1_full b' hb'nW1 v (mem_insert_of_mem hvS)) (hvno b' (mem_union_left _ (mem_insert_self _ _)))
                  · exact absurd (hW1_full v hvW1 u₀ (mem_insert_of_mem (hU_sub hu₀U))).symm (hvno u₀ (mem_union_right _ hu₀U))
                  · by_cases hvf : v ∈ fib i₀
                    · by_contra hnm; rcases hK0_cov v hvf with hK | hms
                      · rcases hK0_dom v hK with hvD | ⟨d, hd, hdv⟩
                        · exact hvnotD (mem_union_left _ (mem_insert_of_mem hvD))
                        · exact hvno d (mem_union_left _ (mem_insert_of_mem hd)) hdv
                      · exact hnm hms
                    · exfalso
                      obtain ⟨j, hj, hfj2, hvj⟩ := hR_le2 v (mem_sdiff.mpr ⟨hvR, hvf⟩)
                      obtain ⟨u, huU, huv⟩ := htwo_dom U hU_sub (by omega) j hj hfj2 v hvj
                      exact hvno u (mem_union_right _ huU) huv
                have hUncov_le : Uncov.card ≤ miss0.card := card_le_card hUncov_sub
                have habs := cds_absorption G hConn D ⟨b', mem_union_left _ (mem_insert_self _ _)⟩ hD_conn
                have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by
                  rcases hbud with h1 | h2
                  · by_cases hbz : b' = z; exact absurd (hbz ▸ hb'nW1) hzW1; rw [if_neg hbz] at h1; omega
                  · exact absurd h2.1 (fun hS => (Finset.disjoint_left.mp hdisj_W1R) hb'nW1 (by
                      exfalso; simp only [W1, mem_biUnion, fib, mem_filter] at hb'nW1
                      obtain ⟨_, _, _, ⟨_, hnoS⟩, _⟩ := hb'nW1; exact hnoS hS))
                have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
                push_cast at h12r; linarith
              · exact False.elim (hE_le1' hE_le1)
          by_cases hb₀_out : b₀ = z ∨ b₀ ∈ S ∨ b₀ ∈ W1
          · by_cases hE_le1 : E_oth ≤ 1
            · exact hclose_b_out K (fib i₀ \ K) (insert a₀ ({r₀} : Finset V)) a₀ b₀
                (fun t ht => by by_cases htK : t ∈ K; exact Or.inl htK; exact Or.inr (mem_sdiff.mpr ⟨ht, htK⟩))
                (fun t ht => by
                  rcases hK_dom t ht with rfl | hrt
                  · exact Or.inl (mem_insert_of_mem (mem_singleton_self _))
                  · exact Or.inr ⟨r₀, mem_insert_of_mem (mem_singleton_self _), hrt⟩)
                (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _) hD0_conn ha₀b₀ hb₀_out
                hE_le1
                (Or.inl (by split_ifs <;> omega))
            · -- E = 2 residual: fib i₀ = 7, deg r₀ = 6, K = fib i₀, miss0 = fib i₀ \ K = 0.
              have hE2 : E_oth = 2 := by omega
              have hfi₀_eq7 : (fib i₀).card = 7 := by omega
              have hΔ8' : Δ = 8 := by omega
              have hmiss0 : (fib i₀ \ K).card = 0 := by omega
              have hK0_cov : ∀ t ∈ fib i₀, t ∈ K ∨ t ∈ fib i₀ \ K := fun t ht => by
                by_cases htK : t ∈ K; exact Or.inl htK; exact Or.inr (mem_sdiff.mpr ⟨ht, htK⟩)
              have hK0_dom : ∀ t ∈ K, t ∈ insert a₀ ({r₀} : Finset V) ∨
                  ∃ d ∈ insert a₀ ({r₀} : Finset V), G.Adj d t := fun t ht => by
                rcases hK_dom t ht with rfl | hrt
                · exact Or.inl (mem_insert_of_mem (mem_singleton_self _))
                · exact Or.inr ⟨r₀, mem_insert_of_mem (mem_singleton_self _), hrt⟩
              rcases hb₀_out with hbz | hb₀S | hb₀W1
              · subst b₀
                obtain ⟨U, hU_sub, hU2⟩ := exists_subset_card_eq (by omega : 2 ≤ S.card)
                obtain ⟨u₀, hu₀U⟩ := card_pos.mp (by omega : 0 < U.card)
                let D := (insert w₁ (insert z (insert a₀ ({r₀} : Finset V)))) ∪ U
                have hD_card : D.card ≤ (insert a₀ ({r₀} : Finset V)).card + 4 := by
                  dsimp [D]
                  have h1 := card_union_le (insert w₁ (insert z (insert a₀ ({r₀} : Finset V)))) U
                  have h2 := card_insert_le w₁ (insert z (insert a₀ ({r₀} : Finset V)))
                  have h3 := card_insert_le z (insert a₀ ({r₀} : Finset V))
                  omega
                have hD_conn : (G.induce (D : Set V)).Connected := by
                  have h1 := connected_insert_of_adj G (insert a₀ ({r₀} : Finset V)) hD0_conn z a₀ (mem_insert_self _ _) ha₀b₀
                  have h2 := connected_insert_of_adj G (insert z (insert a₀ ({r₀} : Finset V))) h1 w₁ z (mem_insert_self _ _)
                    (hW1_full w₁ hw₁W1 z (mem_insert_self _ _)).symm
                  have h_to_w1 : ∀ t ∈ D, ReachIn G D t w₁ := fun t ht => by
                    rcases mem_union.mp ht with ht0 | htU
                    · exact reachIn_mono subset_union_left (reachIn_of_induce h2 ht0 (mem_insert_self _ _))
                    · exact ⟨SimpleGraph.Walk.cons (hW1_full w₁ hw₁W1 t (mem_insert_of_mem (hU_sub htU))).symm SimpleGraph.Walk.nil,
                        fun x hx => by simp at hx; rcases hx with rfl | rfl; exact mem_union_right _ htU; exact mem_union_left _ (mem_insert_self _ _)⟩
                  exact isConnectedSet_to_induce_s6 G ⟨⟨w₁, mem_union_left _ (mem_insert_self _ _)⟩, fun x hx y hy =>
                    reachIn_trans (h_to_w1 x hx) (reachIn_symm (h_to_w1 y hy))⟩
                let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                have hUncov_sub : Uncov ⊆ fib i₀ \ K := fun v hv => by
                  have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                  rcases hpart v with rfl | hvS | hvW1 | hvR
                  · exact absurd (mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _))) hvnotD
                  · exact absurd (hW1_full w₁ hw₁W1 v (mem_insert_of_mem hvS)) (hvno w₁ (mem_union_left _ (mem_insert_self _ _)))
                  · exact absurd (hW1_full v hvW1 u₀ (mem_insert_of_mem (hU_sub hu₀U))).symm (hvno u₀ (mem_union_right _ hu₀U))
                  · by_cases hvf : v ∈ fib i₀
                    · by_contra hnm; rcases hK0_cov v hvf with hK | hms
                      · rcases hK0_dom v hK with hvD | ⟨d, hd, hdv⟩
                        · exact hvnotD (mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem hvD)))
                        · exact hvno d (mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem hd))) hdv
                      · exact hnm hms
                    · exfalso
                      obtain ⟨j, hj, hvj⟩ := mem_biUnion.mp hvR
                      have hj0 : j ≠ i₀ := fun h => hvf (h ▸ hvj)
                      have hfj2 : 2 ≤ (fib j).card := (mem_filter.mp hj).2
                      have h1 := single_le_sum (fun k _ => Nat.zero_le ((fib k).card - 1)) (mem_erase.mpr ⟨hj0, hj⟩)
                      have hfj_le3 : (fib j).card ≤ 3 := by omega
                      by_cases hfj3 : (fib j).card = 3
                      · have hvz : ¬ G.Adj z v := hvno z (mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _)))
                        have hmiss := hR_miss_fib_nz j hj v hvj hvz
                        have hadj_u : ∃ u ∈ U, G.Adj u v := by
                          by_contra hnone
                          have hUsub_sdiff : U ⊆ S \ G.neighborFinset v := by
                            intro u huU
                            exact mem_sdiff.mpr ⟨hU_sub huU, fun hadj => hnone ⟨u, huU, ((G.mem_neighborFinset v u).mp hadj).symm⟩⟩
                          have hUle : U.card ≤ (S \ G.neighborFinset v).card := card_le_card hUsub_sdiff
                          have hsd1 : (S \ G.neighborFinset v).card ≤ 1 := by omega
                          have hU2le : 2 ≤ U.card := by omega
                          omega
                        obtain ⟨u, huU, huv⟩ := hadj_u
                        exact hvno u (mem_union_right _ huU) huv
                      · have hfj2' : (fib j).card = 2 := by omega
                        obtain ⟨u, huU, huv⟩ := htwo_dom U hU_sub (by omega) j hj hfj2' v hvj
                        exact hvno u (mem_union_right _ huU) huv
                have hUncov_le : Uncov.card ≤ (fib i₀ \ K).card := card_le_card hUncov_sub
                have habs := cds_absorption G hConn D ⟨w₁, mem_union_left _ (mem_insert_self _ _)⟩ hD_conn
                have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by
                  have hb : (insert a₀ ({r₀} : Finset V)).card + 2 + 2 + (fib i₀ \ K).card + E_oth ≤ Δ := by omega
                  omega
                have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
                push_cast at h12r; linarith
              · have hsum_lt := hRge3_bound 2 (by omega) (by omega) (by omega)
                obtain ⟨U, hUmem, hUm⟩ := exists_lt_miss_powersetCard_s6 G S R_ge3 2 3 hsum_lt
                obtain ⟨hUS, hU2⟩ := mem_powersetCard.mp hUmem
                let Dbase' := insert w₁ (insert b₀ (insert a₀ ({r₀} : Finset V)))
                have hDbase'_conn : (G.induce (Dbase' : Set V)).Connected :=
                  connected_insert_of_adj G (insert b₀ (insert a₀ ({r₀} : Finset V)))
                    (connected_insert_of_adj G (insert a₀ ({r₀} : Finset V)) hD0_conn b₀ a₀ (mem_insert_self _ _) ha₀b₀)
                    w₁ b₀ (mem_insert_self _ _) (hW1_full w₁ hw₁W1 b₀ (mem_insert_of_mem hb₀S)).symm
                have hDbase'_card : Dbase'.card ≤ (insert a₀ ({r₀} : Finset V)).card + 2 := by
                  dsimp [Dbase']
                  have h1 := card_insert_le w₁ (insert b₀ (insert a₀ ({r₀} : Finset V)))
                  have h2 := card_insert_le b₀ (insert a₀ ({r₀} : Finset V))
                  omega
                let D := Dbase' ∪ U
                have hD_card : D.card ≤ 6 := (card_union_le Dbase' U).trans (by omega)
                have hD_conn : (G.induce (D : Set V)).Connected := by
                  have h_to_w1 : ∀ t ∈ D, ReachIn G D t w₁ := fun t ht => by
                    rcases mem_union.mp ht with htD | htU
                    · exact reachIn_mono subset_union_left (reachIn_of_induce hDbase'_conn htD (mem_insert_self _ _))
                    · exact ⟨SimpleGraph.Walk.cons (hW1_full w₁ hw₁W1 t (mem_insert_of_mem (hUS htU))).symm SimpleGraph.Walk.nil,
                        fun x hx => by simp at hx; rcases hx with rfl | rfl; exact mem_union_right _ htU; exact mem_union_left _ (mem_insert_self _ _)⟩
                  exact isConnectedSet_to_induce_s6 G ⟨⟨w₁, mem_union_left _ (mem_insert_self _ _)⟩, fun x hx y hy =>
                    reachIn_trans (h_to_w1 x hx) (reachIn_symm (h_to_w1 y hy))⟩
                let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                have hUncov_sub : Uncov ⊆ (fib i₀ \ K) ∪ R_ge3.filter (fun v => ∀ u ∈ U, ¬ G.Adj u v) := fun v hv => by
                  have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                  rcases hpart v with hvz | hvS | hvW1 | hvR
                  · rw [hvz] at hvno; exact absurd (hW1_full w₁ hw₁W1 z (mem_insert_self _ _)) (hvno w₁ (mem_union_left _ (mem_insert_self _ _)))
                  · exact absurd (hW1_full w₁ hw₁W1 v (mem_insert_of_mem hvS)) (hvno w₁ (mem_union_left _ (mem_insert_self _ _)))
                  · exfalso
                    obtain ⟨u, huU⟩ := card_pos.mp (by omega : 0 < U.card)
                    exact hvno u (mem_union_right _ huU) (hW1_full v hvW1 u (mem_insert_of_mem (hUS huU))).symm
                  · obtain ⟨j, hjI2, hvj⟩ := mem_biUnion.mp hvR
                    by_cases hj0 : j = i₀
                    · rw [hj0] at hvj; by_contra hno_m
                      rcases hK0_cov v hvj with hK | hms
                      · rcases hK0_dom v hK with hvD | ⟨d, hd, hdv⟩
                        · exact hvnotD (mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem hvD)))
                        · exact hvno d (mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem hd))) hdv
                      · exact hno_m (mem_union_left _ hms)
                    · by_cases hfj_eq2 : (fib j).card = 2
                      · exfalso
                        obtain ⟨u, huU, huv⟩ := htwo_dom U hUS (by omega) j hjI2 hfj_eq2 v hvj
                        exact hvno u (mem_union_right _ huU) huv
                      · have hfj2 := (mem_filter.mp hjI2).2
                        exact mem_union_right _ (mem_filter.mpr ⟨mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_erase.mpr ⟨hj0, hjI2⟩, by omega⟩, hvj⟩,
                          fun u hu => hvno u (mem_union_right _ hu)⟩)
                have hUncov_le : Uncov.card ≤ (fib i₀ \ K).card + 2 := (card_le_card hUncov_sub).trans ((card_union_le _ _).trans (by omega))
                have habs := cds_absorption G hConn D ⟨w₁, mem_union_left _ (mem_insert_self _ _)⟩ hD_conn
                have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by omega
                have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
                push_cast at h12r; linarith
              · let Dbase' := insert b₀ (insert a₀ ({r₀} : Finset V))
                have hDbase'_conn : (G.induce (Dbase' : Set V)).Connected :=
                  connected_insert_of_adj G (insert a₀ ({r₀} : Finset V)) hD0_conn b₀ a₀ (mem_insert_self _ _) ha₀b₀
                have hDbase'_card : Dbase'.card ≤ (insert a₀ ({r₀} : Finset V)).card + 1 :=
                  card_insert_le b₀ (insert a₀ ({r₀} : Finset V))
                have hsum_lt := hRge3_bound 2 (by omega) (by omega) (by omega)
                obtain ⟨U', hUmem, hUm⟩ := exists_lt_miss_powersetCard_s6 G S R_ge3 2 3 hsum_lt
                obtain ⟨hUS, hU2'⟩ := mem_powersetCard.mp hUmem
                obtain ⟨u₀', hu₀'⟩ := card_pos.mp (by omega : 0 < U'.card)
                let D := Dbase' ∪ U'
                have hD_card : D.card ≤ 5 := (card_union_le Dbase' U').trans (by omega)
                have hD_conn : (G.induce (D : Set V)).Connected := by
                  have h_to_b₀ : ∀ t ∈ D, ReachIn G D t b₀ := fun t ht => by
                    rcases mem_union.mp ht with htD | htU
                    · exact reachIn_mono subset_union_left (reachIn_of_induce hDbase'_conn htD (mem_insert_self _ _))
                    · exact ⟨SimpleGraph.Walk.cons (hW1_full b₀ hb₀W1 t (mem_insert_of_mem (hUS htU))).symm SimpleGraph.Walk.nil,
                        fun x hx => by simp at hx; rcases hx with rfl | rfl; exact mem_union_right _ htU; exact mem_union_left _ (mem_insert_self _ _)⟩
                  exact isConnectedSet_to_induce_s6 G ⟨⟨b₀, mem_union_left _ (mem_insert_self _ _)⟩, fun x hx y hy =>
                    reachIn_trans (h_to_b₀ x hx) (reachIn_symm (h_to_b₀ y hy))⟩
                let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                have hUncov_sub : Uncov ⊆ (fib i₀ \ K) ∪ R_ge3.filter (fun v => ∀ u ∈ U', ¬ G.Adj u v) := fun v hv => by
                  have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                  rcases hpart v with hvz | hvS | hvW1 | hvR
                  · rw [hvz] at hvno; exact absurd (hW1_full b₀ hb₀W1 z (mem_insert_self _ _)) (hvno b₀ (mem_union_left _ (mem_insert_self _ _)))
                  · exact absurd (hW1_full b₀ hb₀W1 v (mem_insert_of_mem hvS)) (hvno b₀ (mem_union_left _ (mem_insert_self _ _)))
                  · exact absurd (hW1_full v hvW1 u₀' (mem_insert_of_mem (hUS hu₀'))).symm (hvno u₀' (mem_union_right _ hu₀'))
                  · obtain ⟨j, hjI2, hvj⟩ := mem_biUnion.mp hvR
                    by_cases hj0 : j = i₀
                    · rw [hj0] at hvj; by_contra hno_m
                      rcases hK0_cov v hvj with hK | hms
                      · rcases hK0_dom v hK with hvD | ⟨d, hd, hdv⟩
                        · exact hvnotD (mem_union_left _ (mem_insert_of_mem hvD))
                        · exact hvno d (mem_union_left _ (mem_insert_of_mem hd)) hdv
                      · exact hno_m (mem_union_left _ hms)
                    · by_cases hfj_eq2 : (fib j).card = 2
                      · exfalso
                        obtain ⟨u, huU, huv⟩ := htwo_dom U' hUS (by omega) j hjI2 hfj_eq2 v hvj
                        exact hvno u (mem_union_right _ huU) huv
                      · have hfj2 := (mem_filter.mp hjI2).2
                        exact mem_union_right _ (mem_filter.mpr ⟨mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_erase.mpr ⟨hj0, hjI2⟩, by omega⟩, hvj⟩,
                          fun u hu => hvno u (mem_union_right _ hu)⟩)
                have hUncov_le : Uncov.card ≤ (fib i₀ \ K).card + 2 := (card_le_card hUncov_sub).trans ((card_union_le _ _).trans (by omega))
                have habs := cds_absorption G hConn D ⟨b₀, mem_union_left _ (mem_insert_self _ _)⟩ hD_conn
                have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by omega
                have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
                push_cast at h12r; linarith
          · have hb₀_miss : b₀ ∈ fib i₀ \ K := by
              rcases hpart b₀ with rfl | hb₀S | hb₀W1 | hb₀R
              · exact absurd (Or.inl rfl) hb₀_out
              · exact absurd (Or.inr (Or.inl hb₀S)) hb₀_out
              · exact absurd (Or.inr (Or.inr hb₀W1)) hb₀_out
              · by_cases hbf : b₀ ∈ fib i₀; exact mem_sdiff.mpr ⟨hbf, hb₀K⟩
                exfalso
                obtain ⟨j, hjI2, hb₀j⟩ := mem_biUnion.mp hb₀R
                have hj0 : j ≠ i₀ := fun h => hbf (h ▸ hb₀j)
                have ha₀f : a₀ ∈ fib i₀ := (mem_inter.mp ha₀K).1
                obtain ⟨⟨ha₀z, ha₀S⟩, hfa₀⟩ := (mem_filter.mp ha₀f).2
                obtain ⟨⟨hb₀z, hb₀S⟩, hfb₀⟩ := (mem_filter.mp hb₀j).2
                have heq := (hno ⟨a₀, ha₀z, ha₀S⟩ ⟨b₀, hb₀z, hb₀S⟩ ha₀b₀).symm.trans hfa₀
                have hb₀i : b₀ ∈ fib i₀ := mem_filter.mpr ⟨mem_univ b₀, ⟨hb₀z, hb₀S⟩, heq⟩
                exact hbf hb₀i
            have hmiss_ge1 : 1 ≤ (fib i₀ \ K).card := card_pos.mpr ⟨b₀, hb₀_miss⟩
            have hfi₀_ge8 : 8 ≤ (fib i₀).card := by omega
            have hE_le1 : E_oth ≤ 1 := by omega
            by_cases hmiss1 : (fib i₀ \ K).card = 1
            · have hmiss_eq1 : fib i₀ \ K = {b₀} := by
                refine (eq_of_subset_of_card_le (singleton_subset_iff.mpr hb₀_miss) ?_).symm
                rw [card_singleton]; omega
              have hK'_eq : fib i₀ = insert b₀ K := by
                ext t; constructor
                · intro ht
                  by_cases htK : t ∈ K
                  · exact mem_insert.mpr (Or.inr htK)
                  · have ht_b₀ : t ∈ {b₀} := hmiss_eq1 ▸ (mem_sdiff.mpr ⟨ht, htK⟩)
                    exact mem_insert.mpr (Or.inl (mem_singleton.mp ht_b₀))
                · intro ht; rcases mem_insert.mp ht with rfl | htK; exact (mem_sdiff.mp hb₀_miss).1; exact (mem_inter.mp htK).1
              have hK'_conn : (G.induce ((fib i₀ : Finset V) : Set V)).Connected := by
                rw [hK'_eq]; exact connected_insert_of_adj G K hK_conn b₀ a₀ ha₀K ha₀b₀
              have hw₁_nf : w₁ ∉ fib i₀ := fun h => (Finset.disjoint_left.mp hdisj_W1R) hw₁W1 (mem_biUnion.mpr ⟨i₀, hi₀I2, h⟩)
              obtain ⟨a', ha'K', b', hb'K', ha'b'⟩ :=
                exists_edge_leaving_k1 G hConn (fib i₀) ⟨r₀, hr₀_fib⟩ ⟨w₁, mem_sdiff.mpr ⟨mem_univ w₁, hw₁_nf⟩⟩
              have hb'_out : b' = z ∨ b' ∈ S ∨ b' ∈ W1 := by
                rcases hpart b' with rfl | hb'S | hb'W1 | hb'R
                · exact Or.inl rfl
                · exact Or.inr (Or.inl hb'S)
                · exact Or.inr (Or.inr hb'W1)
                · exfalso
                  obtain ⟨j, hjI2, hb'j⟩ := mem_biUnion.mp hb'R
                  have hj0 : j ≠ i₀ := fun h => hb'K' (h ▸ hb'j)
                  obtain ⟨⟨ha'z, ha'S⟩, hfa'⟩ := (mem_filter.mp ha'K').2
                  obtain ⟨⟨hb'z, hb'S⟩, hfb'⟩ := (mem_filter.mp hb'j).2
                  have heq := (hno ⟨a', ha'z, ha'S⟩ ⟨b', hb'z, hb'S⟩ ha'b').symm.trans hfa'
                  exact hb'K' (mem_filter.mpr ⟨mem_univ b', ⟨hb'z, hb'S⟩, heq⟩)
              by_cases ha'b₀ : a' = b₀
              · let D0' : Finset V := insert b₀ (insert a₀ ({r₀} : Finset V))
                have hD0'_card : D0'.card ≤ 3 := by
                  dsimp [D0']
                  have h1 := card_insert_le b₀ (insert a₀ ({r₀} : Finset V))
                  have h2 := card_insert_le a₀ ({r₀} : Finset V)
                  simp at h2; omega
                have hD0'_conn : (G.induce (D0' : Set V)).Connected := by
                  exact connected_insert_of_adj G (insert a₀ ({r₀} : Finset V)) hD0_conn b₀ a₀ (mem_insert_self _ _) ha₀b₀
                exact hclose_b_out (fib i₀) ∅ D0' b₀ b' (fun t ht => Or.inl ht)
                  (fun t ht => by
                    by_cases htb : t = b₀; exact Or.inl (by simp [D0', htb])
                    have htK : t ∈ K := by
                      by_contra hntK; have : t ∈ {b₀} := hmiss_eq1 ▸ mem_sdiff.mpr ⟨ht, hntK⟩
                      exact htb (mem_singleton.mp this)
                    rcases hK_dom t htK with rfl | hrt; exact Or.inl (by simp [D0'])
                    exact Or.inr ⟨r₀, by simp [D0'], hrt⟩)
                  (by simp [D0']) (by simp [D0']) hD0'_conn (ha'b₀ ▸ ha'b') hb'_out
                  (by omega : E_oth ≤ 1)
                  (Or.inl (by rw [card_empty]; split_ifs <;> omega))
              · have ha'K : a' ∈ K := by
                  by_contra hnaK; have : a' ∈ {b₀} := hmiss_eq1 ▸ mem_sdiff.mpr ⟨ha'K', hnaK⟩
                  exact ha'b₀ (mem_singleton.mp this)
                let D0' : Finset V := insert a' {r₀}
                have hD0'_card : D0'.card ≤ 2 := by
                  have := card_insert_le a' ({r₀} : Finset V); rw [card_singleton] at this; omega
                have hD0'_conn : (G.induce (D0' : Set V)).Connected := by
                  dsimp [D0']
                  have hsingleton : ({r₀} : Finset V) = insert r₀ ∅ := by ext t; simp
                  rw [hsingleton]
                  by_cases har : a' = r₀
                  · subst a'
                    rw [Finset.insert_idem]
                    exact connected_insert_star G r₀ ∅ (fun _ h => absurd h (notMem_empty _))
                  · rw [Finset.insert_comm]
                    exact connected_insert_star G r₀ (insert a' ∅) fun t ht => by
                      have ht' : t = a' := by simpa using ht
                      rw [ht']; exact (hK_dom a' ha'K).resolve_left har
                exact hclose_b_out K {b₀} D0' a' b'
                  (fun t ht => by by_cases htK : t ∈ K; exact Or.inl htK; exact Or.inr (hmiss_eq1 ▸ mem_sdiff.mpr ⟨ht, htK⟩))
                  (fun t ht => by
                    rcases hK_dom t ht with rfl | hrt; exact Or.inl (mem_insert_of_mem (mem_singleton_self _))
                    exact Or.inr ⟨r₀, mem_insert_of_mem (mem_singleton_self _), hrt⟩)
                  (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _) hD0'_conn ha'b' hb'_out
                  (by omega : E_oth ≤ 1)
                  (Or.inl (by rw [card_singleton]; split_ifs <;> omega))
            · -- (fib i₀ \ K).card = 2: fib i₀ = 9, Δ = 8, E_oth = 0
              have hfi₀_eq9 : (fib i₀).card = 9 := by omega
              have hΔ8' : Δ = 8 := by omega
              let D₀ : Finset V := insert w₁ S
              have hD₀_card : D₀.card ≤ 6 := by
                dsimp [D₀]
                have := card_insert_le w₁ S
                rw [hScard] at this; omega
              have hD₀_conn : (G.induce (D₀ : Set V)).Connected :=
                connected_insert_star G w₁ S fun s hs => hW1_full w₁ hw₁W1 s (mem_insert_of_mem hs)
              let X := R.filter (fun x => ∀ s ∈ S, ¬ G.Adj x s)
              have hUncov_sub : (Finset.univ \ D₀).filter (fun v => ∀ d ∈ D₀, ¬ G.Adj d v) ⊆ X := fun v hv => by
                have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
                have hvno := (mem_filter.mp hv).2
                rcases hpart v with hvz | hvS | hvW1 | hvR
                · rw [hvz] at hvno
                  exfalso
                  exact absurd ((G.mem_neighborFinset z w₁).mp (hW1_sub_z hw₁W1)).symm (hvno w₁ (mem_insert_self _ _))
                · exfalso; exact absurd (mem_insert_of_mem hvS) hvnotD
                · exfalso
                  obtain ⟨s, hsS⟩ := card_pos.mp (by rw [hScard]; omega : 0 < S.card)
                  exact hvno s (mem_insert_of_mem hsS) (hW1_full v hvW1 s (mem_insert_of_mem hsS)).symm
                · exact mem_filter.mpr ⟨hvR, fun s hs => by
                    by_contra hadj
                    exact hvno s (mem_insert_of_mem hs) hadj.symm⟩
              by_cases hX_small : X.card ≤ 2
              · exact cds_card_le_Delta_absurd G hConn hn hLs D₀ ⟨w₁, mem_insert_self _ _⟩ hD₀_conn (by
                  have hUl := card_le_card hUncov_sub
                  omega)
              · -- |X| ≥ 3: cover X via r₀ (whose 2 misses are fib i₀ \ K)
                have hE0 : E_oth = 0 := by omega
                have hEr : I2.erase i₀ = ∅ := by
                  by_contra hne
                  obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr hne
                  have hj2 : 2 ≤ (fib j).card := (mem_filter.mp (mem_of_mem_erase hj)).2
                  have h1 : 1 ≤ (fib j).card - 1 := by omega
                  have h2 : 1 ≤ E_oth := le_trans h1 (single_le_sum (fun k _ => Nat.zero_le ((fib k).card - 1)) hj)
                  omega
                have hI2_eq : I2 = {i₀} := by
                  ext j; constructor
                  · intro hj; by_cases hj0 : j = i₀; exact mem_singleton.mpr hj0
                    exact absurd (mem_erase.mpr ⟨hj0, hj⟩) (by rw [hEr]; exact notMem_empty j)
                  · intro hj; rw [mem_singleton.mp hj]; exact hi₀I2
                have hR_eq : R = fib i₀ := by
                  change I2.biUnion fib = fib i₀
                  rw [hI2_eq]; simp
                have hRz0 : R ∩ G.neighborFinset z = ∅ := by
                  have hle := hRz_le
                  have hI2_1 : I2.card = 1 := by
                    have := congrArg Finset.card hEr
                    rw [card_erase_of_mem hi₀I2, card_empty] at this; omega
                  rw [hI2_1] at hle
                  have : (R ∩ G.neighborFinset z).card = 0 := by omega
                  exact card_eq_zero.mp this
                have hr₀X : r₀ ∈ X := mem_filter.mpr ⟨hr₀R, fun s hs => by
                  by_contra hadj
                  have hsN : s ∈ G.neighborFinset r₀ ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset r₀ s).mpr hadj, hs⟩
                  have hN0 : G.neighborFinset r₀ ∩ S = ∅ := card_eq_zero.mp hr₀_S0
                  exact (notMem_empty s) (hN0 ▸ hsN)⟩
                have hmiss2 : (fib i₀ \ K).card = 2 := by omega
                have hXsubR : X ⊆ R := fun x hx => (mem_filter.mp hx).1
                have hRc : R.card = 9 := by rw [hR_eq, hfi₀_eq9]
                have hd : Disjoint X (R \ X) := disjoint_sdiff
                have hcard : X.card + (R \ X).card = R.card := by
                  rw [← card_union_of_disjoint hd, union_sdiff_of_subset hXsubR]
                by_cases hmissX : ∃ m ∈ fib i₀ \ K, m ∈ X
                · -- some miss vertex m ∈ X: split on a bridge y ∈ N(r₀) ∩ (R \ X)
                  obtain ⟨m, hm_miss, hmX⟩ := hmissX
                  have hmR : m ∈ R := hR_eq ▸ (mem_sdiff.mp hm_miss).1
                  have hm_nS : ∀ s ∈ S, ¬ G.Adj m s := (mem_filter.mp hmX).2
                  have hm_nr₀ : m ≠ r₀ := by
                    intro h; have : m ∈ K := mem_inter.mpr ⟨(mem_sdiff.mp hm_miss).1, mem_insert.mpr (Or.inl h)⟩
                    exact (mem_sdiff.mp hm_miss).2 this
                  have hm_nN : m ∉ G.neighborFinset r₀ := by
                    intro hmN; have : m ∈ K := mem_inter.mpr ⟨(mem_sdiff.mp hm_miss).1, mem_insert.mpr (Or.inr hmN)⟩
                    exact (mem_sdiff.mp hm_miss).2 this
                  have hN_sub : G.neighborFinset r₀ ⊆ fib i₀ := fun t ht => by
                    rcases mem_union.mp (hr₀_sub_nz ht) with hF | hS'
                    · exact mem_of_mem_erase hF
                    · have : t ∈ G.neighborFinset r₀ ∩ S := mem_inter.mpr ⟨ht, (mem_inter.mp hS').2⟩
                      have hN0 : G.neighborFinset r₀ ∩ S = ∅ := card_eq_zero.mp hr₀_S0
                      exact False.elim ((notMem_empty t) (hN0 ▸ this))
                  have hK_eq : K = insert r₀ (G.neighborFinset r₀) := by
                    ext t; constructor
                    · intro ht; exact (mem_inter.mp ht).2
                    · intro ht; exact mem_inter.mpr ⟨by
                        rcases mem_insert.mp ht with rfl | htN; exact hr₀_fib; exact hN_sub htN, ht⟩
                  have hdeg_r₀ : G.degree r₀ = 6 := by
                    have hKsub : K ⊆ fib i₀ := inter_subset_left
                    have hmiss_eq : (fib i₀ \ K).card = (fib i₀).card - K.card := by
                      rw [card_sdiff, inter_eq_left.mpr hKsub]
                    have hK_card : K.card = 1 + G.degree r₀ := by
                      have hr₀_nN : r₀ ∉ G.neighborFinset r₀ := fun h => (G.loopless.irrefl r₀) ((G.mem_neighborFinset r₀ r₀).mp h)
                      calc K.card = (insert r₀ (G.neighborFinset r₀)).card := by rw [hK_eq]
                        _ = (G.neighborFinset r₀).card + 1 := card_insert_of_notMem hr₀_nN
                        _ = G.degree r₀ + 1 := by rw [G.card_neighborFinset_eq_degree]
                        _ = 1 + G.degree r₀ := Nat.add_comm _ _
                    omega
                  by_cases hy : ∃ y ∈ G.neighborFinset r₀, y ∈ R \ X
                  · -- case A: some bridge y ∈ N(r₀) ∩ (R \ X)
                    obtain ⟨y₀, hy₀N, hy₀RX⟩ := hy
                    have hm_fib : m ∈ fib i₀ := hR_eq.symm ▸ hmR
                    have hm_nz : m ≠ z := fun h => hzR (h ▸ hmR)
                    have hm_nz_adj : ¬ G.Adj z m := fun h =>
                      (notMem_empty m) (hRz0 ▸ mem_inter.mpr ⟨hmR, (G.mem_neighborFinset z m).mpr h⟩)
                    have hdegm : 6 ≤ (G.neighborFinset m).card := by
                      have h := hrest m hm_nz; rw [← G.card_neighborFinset_eq_degree] at h; exact h
                    have hNm_sub_fib : G.neighborFinset m ⊆ fib i₀ := fun t ht => by
                      have hmt := (G.mem_neighborFinset m t).mp ht
                      by_cases htz : t = z
                      · exfalso; exact hm_nz_adj (htz ▸ hmt.symm)
                      by_cases htS : t ∈ S
                      · exfalso; exact hm_nS t htS hmt
                      obtain ⟨⟨mz, mS⟩, hfm⟩ := (mem_filter.mp hm_fib).2
                      exact mem_filter.mpr ⟨mem_univ t, ⟨htz, htS⟩, (hno ⟨m, mz, mS⟩ ⟨t, htz, htS⟩ hmt).symm.trans hfm⟩
                    have hm_nr₀_adj : ¬ G.Adj m r₀ := fun h => hm_nN ((G.mem_neighborFinset r₀ m).mpr h.symm)
                    have hm_miss_fib_unique : ∀ x ∈ fib i₀, x ≠ m → x ≠ r₀ → ¬ G.Adj m x →
                        ∀ x' ∈ fib i₀, x' ≠ m → x' ≠ r₀ → ¬ G.Adj m x' → x = x' := by
                      intro x hx hxm hxr hmx x' hx' hx'm hx'r hmx'
                      by_contra hne
                      have hsub4 : (insert x (insert x' (insert r₀ ({m} : Finset V)))) ⊆ fib i₀ := by
                        intro t ht; rcases mem_insert.mp ht with rfl | ht'
                        · exact hx
                        rcases mem_insert.mp ht' with rfl | ht''
                        · exact hx'
                        rcases mem_insert.mp ht'' with rfl | ht'''
                        · exact hr₀_fib
                        · rw [mem_singleton.mp ht''']; exact hm_fib
                      have hsub : G.neighborFinset m ⊆ fib i₀ \ (insert x (insert x' (insert r₀ ({m} : Finset V)))) := by
                        intro t ht
                        refine mem_sdiff.mpr ⟨hNm_sub_fib ht, ?_⟩
                        intro ht4
                        rcases mem_insert.mp ht4 with htx | ht'
                        · exact hmx ((G.mem_neighborFinset m x).mp (htx ▸ ht))
                        rcases mem_insert.mp ht' with htx' | ht''
                        · exact hmx' ((G.mem_neighborFinset m x').mp (htx' ▸ ht))
                        rcases mem_insert.mp ht'' with htr₀ | ht'''
                        · exact hm_nN ((G.mem_neighborFinset r₀ m).mpr ((G.mem_neighborFinset m r₀).mp (htr₀ ▸ ht)).symm)
                        · exact (G.loopless.irrefl m) ((G.mem_neighborFinset m m).mp ((mem_singleton.mp ht''') ▸ ht))
                      have hle := card_le_card hsub
                      have hcard4 : (insert x (insert x' (insert r₀ ({m} : Finset V)))).card = 4 := by
                        have h1 : x ∉ insert x' (insert r₀ ({m} : Finset V)) := by
                          intro h; rcases mem_insert.mp h with h1 | h2
                          · exact hne h1
                          · rcases mem_insert.mp h2 with h2 | h3
                            · exact hxr h2
                            · exact hxm (mem_singleton.mp h3)
                        rw [card_insert_of_notMem h1]
                        have h2 : x' ∉ insert r₀ ({m} : Finset V) := by
                          intro h; rcases mem_insert.mp h with h2 | h3
                          · exact hx'r h2
                          · exact hx'm (mem_singleton.mp h3)
                        rw [card_insert_of_notMem h2]
                        have h3 : r₀ ∉ ({m} : Finset V) := by
                          intro h; exact hm_nr₀ (mem_singleton.mp h).symm
                        rw [card_insert_of_notMem h3, card_singleton]
                      have hsd : (fib i₀ \ (insert x (insert x' (insert r₀ ({m} : Finset V))))).card = (fib i₀).card - 4 := by
                        rw [card_sdiff, inter_eq_left.mpr hsub4, hcard4]
                      rw [hsd, hfi₀_eq9] at hle
                      omega
                    have hmiss_erase_pos : 0 < ((fib i₀ \ K).erase m).card := by
                      rw [card_erase_of_mem hm_miss, hmiss2]; omega
                    obtain ⟨b₁, hb₁_er⟩ := card_pos.mp hmiss_erase_pos
                    have hb₁_miss : b₁ ∈ fib i₀ \ K := mem_of_mem_erase hb₁_er
                    have hb₁_ne : b₁ ≠ m := (mem_erase.mp hb₁_er).1
                    have hmiss_eq : fib i₀ \ K = {m, b₁} := by
                      refine eq_of_subset_of_card_le (fun t ht => ?_) ?_
                      · by_cases htm : t = m; exact htm ▸ mem_insert_self _ _
                        by_cases htb : t = b₁; exact htb ▸ mem_insert_of_mem (mem_singleton_self _)
                        have hsub : ({t, m, b₁} : Finset V) ⊆ fib i₀ \ K := by
                          intro x hx; rcases mem_insert.mp hx with rfl | hx'
                          · exact ht
                          · rcases mem_insert.mp hx' with rfl | hx''
                            · exact hm_miss
                            · rw [mem_singleton.mp hx'']; exact hb₁_miss
                        have hle := card_le_card hsub
                        have h3 : 3 ≤ ({t, m, b₁} : Finset V).card := by
                          have ht_nins : t ∉ ({m, b₁} : Finset V) := by
                            intro ht'; rcases mem_insert.mp ht' with htm' | htb'
                            · exact htm htm'
                            · exact htb (mem_singleton.mp htb')
                          rw [card_insert_of_notMem ht_nins, card_pair (Ne.symm hb₁_ne)]
                        omega
                      · rw [card_pair (Ne.symm hb₁_ne), hmiss2]
                    by_cases hm_all : ∀ x ∈ fib i₀, x ≠ m → x ≠ r₀ → G.Adj m x
                    · -- m dominates fib i₀ \ {m, r₀}: D = D₀ ∪ {m, y₀}
                      have hy₀_ne_m : y₀ ≠ m := fun h => hm_nN (h.symm ▸ hy₀N)
                      have hy₀_ne_r₀ : y₀ ≠ r₀ := fun h => (G.loopless.irrefl r₀) (h ▸ (G.mem_neighborFinset r₀ y₀).mp hy₀N)
                      have hmy₀ : G.Adj m y₀ := hm_all y₀ (hN_sub hy₀N) hy₀_ne_m hy₀_ne_r₀
                      have hy₀_someS : ∃ s ∈ S, G.Adj y₀ s := by
                        by_contra h; push Not at h
                        exact (mem_sdiff.mp hy₀RX).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy₀RX).1, h⟩)
                      obtain ⟨s_y, hs_yS, hy₀s_y⟩ := hy₀_someS
                      let D : Finset V := insert m (insert y₀ D₀)
                      have hD_card : D.card ≤ Δ := by
                        dsimp [D]
                        have h1 := card_insert_le m (insert y₀ D₀)
                        have h2 := card_insert_le y₀ D₀
                        rw [hΔ8'] at *
                        have hD₀ := hD₀_card
                        omega
                      have hD_conn : (G.induce (D : Set V)).Connected := by
                        dsimp [D]
                        have h1 := connected_insert_of_adj G D₀ hD₀_conn y₀ s_y (by simp [D₀, hs_yS]) hy₀s_y.symm
                        exact connected_insert_of_adj G (insert y₀ D₀) h1 m y₀ (mem_insert_self _ _) hmy₀.symm
                      let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                      have hUncov_empty : Uncov = ∅ := by
                        ext v; constructor
                        · intro hv
                          have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
                          have hvno := (mem_filter.mp hv).2
                          have hvnotD₀ : v ∉ D₀ := fun h => hvnotD (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr h))))
                          have hvnoD₀ : ∀ d ∈ D₀, ¬ G.Adj d v := fun d hd => hvno d (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr hd))))
                          have hvX : v ∈ X := hUncov_sub (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvnotD₀⟩, hvnoD₀⟩)
                          have hvfib : v ∈ fib i₀ := hR_eq ▸ (hXsubR hvX)
                          have hvm : v ≠ m := fun h => hvnotD (h ▸ mem_insert_self _ _)
                          have hv_m : ¬ G.Adj m v := fun h => hvno m (mem_insert_self _ _) h
                          have hvr : v ≠ r₀ := fun h => hvno y₀ (by simp [D]) ((h ▸ (G.mem_neighborFinset r₀ y₀).mp hy₀N).symm)
                          exact False.elim (hv_m (hm_all v hvfib hvm hvr))
                        · intro hv; exact False.elim ((notMem_empty v) hv)
                      have hbud : D.card + Uncov.card ≤ Δ := by
                        rw [(by rw [hUncov_empty, card_empty] : Uncov.card = 0), Nat.add_zero]
                        omega
                      exact cds_card_le_Delta_absurd G hConn hn hLs D ⟨w₁, by simp [D, D₀]⟩ hD_conn (by simpa [Uncov] using hbud)
                    · -- m misses a unique m′ ∈ fib i₀ \ {m, r₀}
                      have hex_m' : ∃ x ∈ fib i₀, x ≠ m ∧ x ≠ r₀ ∧ ¬ G.Adj m x := by
                        push Not at hm_all; exact hm_all
                      obtain ⟨m', hm'_fib, hm'_ne_m, hm'_ne_r, hmm'⟩ := hex_m'
                      have hm'_unique : ∀ x ∈ fib i₀, x ≠ m → x ≠ r₀ → ¬ G.Adj m x → x = m' := fun x hx hxm hxr hmx =>
                        hm_miss_fib_unique x hx hxm hxr hmx m' hm'_fib hm'_ne_m hm'_ne_r hmm'
                      by_cases hy_m : ∃ z0 ∈ G.neighborFinset r₀, z0 ∈ R \ X ∧ G.Adj m z0
                      · -- some bridge y with m ~ y
                        obtain ⟨y, hyN, hyRX, hmy⟩ := hy_m
                        have hy_someS : ∃ s ∈ S, G.Adj y s := by
                          by_contra h; push Not at h
                          exact (mem_sdiff.mp hyRX).2 (mem_filter.mpr ⟨(mem_sdiff.mp hyRX).1, h⟩)
                        obtain ⟨s_y, hs_yS, hys_y⟩ := hy_someS
                        by_cases hm'X : m' ∈ X
                        · by_cases hm'y : G.Adj m' y
                          · -- m′ ~ y: D = D₀ ∪ {m, y} closes
                            let D : Finset V := insert m (insert y D₀)
                            have hD_card : D.card ≤ Δ := by
                              dsimp [D]
                              have h1 := card_insert_le m (insert y D₀)
                              have h2 := card_insert_le y D₀
                              rw [hΔ8'] at *
                              have hD₀ := hD₀_card
                              omega
                            have hD_conn : (G.induce (D : Set V)).Connected := by
                              dsimp [D]
                              have h1 := connected_insert_of_adj G D₀ hD₀_conn y s_y (by simp [D₀, hs_yS]) hys_y.symm
                              exact connected_insert_of_adj G (insert y D₀) h1 m y (mem_insert_self _ _) hmy.symm
                            let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                            have hUncov_char : ∀ v ∈ Uncov, v ∈ X ∧ v = m' := by
                              intro v hv
                              have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
                              have hvno := (mem_filter.mp hv).2
                              have hvnotD₀ : v ∉ D₀ := fun h => hvnotD (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr h))))
                              have hvnoD₀ : ∀ d ∈ D₀, ¬ G.Adj d v := fun d hd => hvno d (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr hd))))
                              have hvX : v ∈ X := hUncov_sub (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvnotD₀⟩, hvnoD₀⟩)
                              have hvfib : v ∈ fib i₀ := hR_eq ▸ (hXsubR hvX)
                              have hvm : v ≠ m := fun h => hvnotD (h ▸ mem_insert_self _ _)
                              have hv_m : ¬ G.Adj m v := fun h => hvno m (mem_insert_self _ _) h
                              have hvr : v ≠ r₀ := fun h => hvno y (by simp [D]) ((h ▸ (G.mem_neighborFinset r₀ y).mp hyN).symm)
                              exact ⟨hvX, hm'_unique v hvfib hvm hvr hv_m⟩
                            have hUncov_empty : Uncov = ∅ := by
                              ext v; constructor
                              · intro hv
                                rcases hUncov_char v hv with ⟨_, hvm'⟩
                                exact False.elim ((mem_filter.mp hv).2 y (by simp [D]) (hvm' ▸ hm'y).symm)
                              · intro hv; exact False.elim ((notMem_empty v) hv)
                            have hbud : D.card + Uncov.card ≤ Δ := by
                              rw [(by rw [hUncov_empty, card_empty] : Uncov.card = 0), Nat.add_zero]
                              omega
                            exact cds_card_le_Delta_absurd G hConn hn hLs D ⟨w₁, by simp [D, D₀]⟩ hD_conn (by simpa [Uncov] using hbud)
                          · -- m′ ∈ X, m′ ≁ y: use D = {w₁, s_y, y, r₀, m′, m}
                            have hm'_N : m' ∈ G.neighborFinset r₀ := by
                              by_contra hm'_nN
                              have hm'_miss : m' ∈ fib i₀ \ K := mem_sdiff.mpr ⟨hm'_fib, fun hK => (mem_insert.mp (mem_inter.mp hK).2).elim hm'_ne_r hm'_nN⟩
                              have hm'_eq_b₁ : m' = b₁ := by
                                rw [hmiss_eq] at hm'_miss
                                rcases mem_insert.mp hm'_miss with hm'm | hm'b
                                · exfalso; exact hm'_ne_m hm'm
                                · exact mem_singleton.mp hm'b
                              have hb₁_fib : b₁ ∈ fib i₀ := (mem_sdiff.mp hb₁_miss).1
                              have hb₁R : b₁ ∈ R := hR_eq ▸ hb₁_fib
                              have hb₁_nz : b₁ ≠ z := fun h => hzR (h ▸ hb₁R)
                              have hb₁_nz_adj : ¬ G.Adj b₁ z := fun h => (notMem_empty b₁) (hRz0 ▸ mem_inter.mpr ⟨hb₁R, (G.mem_neighborFinset z b₁).mpr h.symm⟩)
                              have hb₁_nS : ∀ s ∈ S, ¬ G.Adj b₁ s := (mem_filter.mp (hm'_eq_b₁ ▸ hm'X)).2
                              have hdeg_b₁ : 6 ≤ (G.neighborFinset b₁).card := by
                                have h := hrest b₁ hb₁_nz; rw [← G.card_neighborFinset_eq_degree] at h; exact h
                              have hb₁_nm : ¬ G.Adj b₁ m := fun h => hmm' (hm'_eq_b₁ ▸ h).symm
                              have hb₁_nN : b₁ ∉ G.neighborFinset r₀ := fun h =>
                                (mem_sdiff.mp hb₁_miss).2 (mem_inter.mpr ⟨(mem_sdiff.mp hb₁_miss).1, mem_insert.mpr (Or.inr h)⟩)
                              have hb₁_nr₀ : ¬ G.Adj b₁ r₀ := fun h => hb₁_nN ((G.mem_neighborFinset r₀ b₁).mpr h.symm)
                              have hNb₁_sub_Nr₀ : G.neighborFinset b₁ ⊆ G.neighborFinset r₀ := fun t ht => by
                                have hbt := (G.mem_neighborFinset b₁ t).mp ht
                                by_cases htz : t = z
                                · exfalso; exact hb₁_nz_adj (htz ▸ hbt)
                                by_cases htS : t ∈ S
                                · exfalso; exact hb₁_nS t htS hbt
                                have htfib : t ∈ fib i₀ := by
                                  obtain ⟨⟨b₁z, b₁S⟩, hfb₁⟩ := (mem_filter.mp hb₁_fib).2
                                  exact mem_filter.mpr ⟨mem_univ t, ⟨htz, htS⟩, (hno ⟨b₁, b₁z, b₁S⟩ ⟨t, htz, htS⟩ hbt).symm.trans hfb₁⟩
                                have htb₁ : t ≠ b₁ := fun h => (G.loopless.irrefl b₁) (h ▸ hbt)
                                have htm : t ≠ m := fun h => hb₁_nm (h ▸ hbt)
                                have htr₀ : t ≠ r₀ := fun h => hb₁_nr₀ (h ▸ hbt)
                                have hsplit : t ∈ K ∨ t ∈ fib i₀ \ K := by
                                  rw [← union_sdiff_of_subset (show K ⊆ fib i₀ from inter_subset_left)] at htfib
                                  exact mem_union.mp htfib
                                rcases hsplit with hK | hmiss'
                                · rw [hK_eq] at hK
                                  rcases mem_insert.mp hK with htr | htN
                                  · exfalso; exact htr₀ htr
                                  · exact htN
                                · rw [hmiss_eq] at hmiss'
                                  rcases mem_insert.mp hmiss' with htm' | htb
                                  · exfalso; exact htm htm'
                                  · exfalso; exact htb₁ (mem_singleton.mp htb)
                              have hb₁_eq_Nr₀ : G.neighborFinset b₁ = G.neighborFinset r₀ := by
                                apply eq_of_subset_of_card_le hNb₁_sub_Nr₀
                                have hNr₀_card : (G.neighborFinset r₀).card = 6 := by rw [G.card_neighborFinset_eq_degree, hdeg_r₀]
                                rw [hNr₀_card]
                                omega
                              have hb₁_y : G.Adj b₁ y := (G.mem_neighborFinset b₁ y).mp (hb₁_eq_Nr₀.symm ▸ hyN)
                              exact hm'y (hm'_eq_b₁ ▸ hb₁_y)
                            let D : Finset V := insert m (insert m' (insert r₀ (insert y (insert s_y ({w₁} : Finset V)))))
                            have hD_card : D.card ≤ Δ := by
                              dsimp [D]
                              have h1 := card_insert_le m (insert m' (insert r₀ (insert y (insert s_y ({w₁} : Finset V)))))
                              have h2 := card_insert_le m' (insert r₀ (insert y (insert s_y ({w₁} : Finset V))))
                              have h3 := card_insert_le r₀ (insert y (insert s_y ({w₁} : Finset V)))
                              have h4 := card_insert_le y (insert s_y ({w₁} : Finset V))
                              have h5 := card_insert_le s_y ({w₁} : Finset V)
                              have h6 := card_singleton w₁
                              omega
                            have hD_conn : (G.induce (D : Set V)).Connected := by
                              dsimp [D]
                              have h1 : (G.induce (({w₁} : Finset V) : Set V)).Connected := by
                                simpa using (connected_insert_star G w₁ ∅ (fun _ h => absurd h (notMem_empty _)))
                              have h2 := connected_insert_of_adj G ({w₁} : Finset V) h1 s_y w₁ (mem_singleton_self _) (hW1_full w₁ hw₁W1 s_y (mem_insert_of_mem hs_yS))
                              have h3 := connected_insert_of_adj G (insert s_y ({w₁} : Finset V)) h2 y s_y (mem_insert_self _ _) hys_y.symm
                              have h4 := connected_insert_of_adj G (insert y (insert s_y ({w₁} : Finset V))) h3 r₀ y (mem_insert_self _ _) ((G.mem_neighborFinset r₀ y).mp hyN).symm
                              have h5 := connected_insert_of_adj G (insert r₀ (insert y (insert s_y ({w₁} : Finset V)))) h4 m' r₀ (mem_insert_self _ _) ((G.mem_neighborFinset r₀ m').mp hm'_N)
                              exact connected_insert_of_adj G (insert m' (insert r₀ (insert y (insert s_y ({w₁} : Finset V))))) h5 m y (by simp) hmy.symm
                            let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                            have hUncov_empty : Uncov = ∅ := by
                              ext v; constructor
                              · intro hv
                                have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
                                have hvno := (mem_filter.mp hv).2
                                rcases hpart v with hvz | hvS | hvW1 | hvR
                                · rw [hvz] at hvno; exfalso; exact hvno w₁ (by simp [D]) (hW1_full w₁ hw₁W1 z (mem_insert_self _ _))
                                · exfalso; exact hvno w₁ (by simp [D]) (hW1_full w₁ hw₁W1 v (mem_insert_of_mem hvS))
                                · exfalso; exact hvno s_y (by simp [D]) (hW1_full v hvW1 s_y (mem_insert_of_mem hs_yS)).symm
                                · have hvfib : v ∈ fib i₀ := hR_eq ▸ hvR
                                  by_cases hvy : v = y
                                  · rw [hvy] at hvnotD; exfalso; exact hvnotD (by simp [D])
                                  by_cases hvm : v = m
                                  · rw [hvm] at hvnotD; exfalso; exact hvnotD (by simp [D])
                                  by_cases hvr : v = r₀
                                  · rw [hvr] at hvnotD; exfalso; exact hvnotD (by simp [D])
                                  by_cases hvm' : v = m'
                                  · rw [hvm'] at hvnotD; exfalso; exact hvnotD (by simp [D])
                                  have hv_m : ¬ G.Adj m v := fun h => hvno m (by simp [D]) h
                                  have hv_eq_m' : v = m' := hm'_unique v hvfib hvm hvr hv_m
                                  exfalso; exact hvm' hv_eq_m'
                              · intro hv; exact False.elim ((notMem_empty v) hv)
                            have hbud : D.card + Uncov.card ≤ Δ := by
                              rw [(by rw [hUncov_empty, card_empty] : Uncov.card = 0), Nat.add_zero]
                              omega
                            exact cds_card_le_Delta_absurd G hConn hn hLs D ⟨w₁, by simp [D]⟩ hD_conn (by simpa [Uncov] using hbud)
                        · -- m′ ∉ X: D = D₀ ∪ {m, y} closes
                          let D : Finset V := insert m (insert y D₀)
                          have hD_card : D.card ≤ Δ := by
                            dsimp [D]
                            have h1 := card_insert_le m (insert y D₀)
                            have h2 := card_insert_le y D₀
                            rw [hΔ8'] at *
                            have hD₀ := hD₀_card
                            omega
                          have hD_conn : (G.induce (D : Set V)).Connected := by
                            dsimp [D]
                            have h1 := connected_insert_of_adj G D₀ hD₀_conn y s_y (by simp [D₀, hs_yS]) hys_y.symm
                            exact connected_insert_of_adj G (insert y D₀) h1 m y (mem_insert_self _ _) hmy.symm
                          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                          have hUncov_char : ∀ v ∈ Uncov, v ∈ X ∧ v = m' := by
                            intro v hv
                            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
                            have hvno := (mem_filter.mp hv).2
                            have hvnotD₀ : v ∉ D₀ := fun h => hvnotD (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr h))))
                            have hvnoD₀ : ∀ d ∈ D₀, ¬ G.Adj d v := fun d hd => hvno d (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr hd))))
                            have hvX : v ∈ X := hUncov_sub (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvnotD₀⟩, hvnoD₀⟩)
                            have hvfib : v ∈ fib i₀ := hR_eq ▸ (hXsubR hvX)
                            have hvm : v ≠ m := fun h => hvnotD (h ▸ mem_insert_self _ _)
                            have hv_m : ¬ G.Adj m v := fun h => hvno m (mem_insert_self _ _) h
                            have hvr : v ≠ r₀ := fun h => hvno y (by simp [D]) ((h ▸ (G.mem_neighborFinset r₀ y).mp hyN).symm)
                            exact ⟨hvX, hm'_unique v hvfib hvm hvr hv_m⟩
                          have hUncov_empty : Uncov = ∅ := by
                            ext v; constructor
                            · intro hv
                              rcases hUncov_char v hv with ⟨hvX, hvm'⟩
                              exact False.elim (hm'X (hvm' ▸ hvX))
                            · intro hv; exact False.elim ((notMem_empty v) hv)
                          have hbud : D.card + Uncov.card ≤ Δ := by
                            rw [(by rw [hUncov_empty, card_empty] : Uncov.card = 0), Nat.add_zero]
                            omega
                          exact cds_card_le_Delta_absurd G hConn hn hLs D ⟨w₁, by simp [D, D₀]⟩ hD_conn (by simpa [Uncov] using hbud)
                      · -- every bridge y ∈ N(r₀) ∩ (R \ X) has m ≁ y, so y = m′ (unique)
                        have hmy₀_neg : ¬ G.Adj m y₀ := fun h => hy_m ⟨y₀, hy₀N, ⟨hy₀RX, h⟩⟩
                        have hy₀_ne_m : y₀ ≠ m := fun h => hm_nN (h.symm ▸ hy₀N)
                        have hy₀_ne_r₀ : y₀ ≠ r₀ := fun h => (G.loopless.irrefl r₀) (h ▸ (G.mem_neighborFinset r₀ y₀).mp hy₀N)
                        have hy₀_eq_m' : y₀ = m' := hm'_unique y₀ (hN_sub hy₀N) hy₀_ne_m hy₀_ne_r₀ hmy₀_neg
                        have hv_eq_y₀ : ∀ v ∈ G.neighborFinset r₀, v ∈ R \ X → v = y₀ := fun v hvN hvRX => by
                          have hv_ne_m : v ≠ m := fun h => hm_nN (h.symm ▸ hvN)
                          have hv_ne_r₀ : v ≠ r₀ := fun h => (G.loopless.irrefl r₀) (h ▸ (G.mem_neighborFinset r₀ v).mp hvN)
                          have hv_m : ¬ G.Adj m v := fun h => hy_m ⟨v, hvN, ⟨hvRX, h⟩⟩
                          exact (hm'_unique v (hN_sub hvN) hv_ne_m hv_ne_r₀ hv_m).trans hy₀_eq_m'.symm
                        have hRX_sub : R \ X ⊆ {y₀, b₁} := by
                          intro v hvRX
                          have hvR := (mem_sdiff.mp hvRX).1
                          have hvfib : v ∈ fib i₀ := hR_eq ▸ hvR
                          have hsplit : v ∈ K ∨ v ∈ fib i₀ \ K := by
                            rw [← union_sdiff_of_subset (show K ⊆ fib i₀ from inter_subset_left)] at hvfib
                            exact mem_union.mp hvfib
                          rcases hsplit with hK | hmiss'
                          · rw [hK_eq] at hK
                            rcases mem_insert.mp hK with hvr | hvN
                            · exfalso; exact (mem_sdiff.mp hvRX).2 (hvr ▸ hr₀X)
                            · exact (hv_eq_y₀ v hvN hvRX) ▸ mem_insert_self y₀ ({b₁} : Finset V)
                          · rw [hmiss_eq] at hmiss'
                            rcases mem_insert.mp hmiss' with hvm | hvb
                            · exfalso; exact (mem_sdiff.mp hvRX).2 (hvm ▸ hmX)
                            · exact mem_insert_of_mem hvb
                        have hy₀_someS : ∃ s ∈ S, G.Adj y₀ s := by
                          by_contra h; push Not at h
                          exact (mem_sdiff.mp hy₀RX).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy₀RX).1, h⟩)
                        obtain ⟨s_y, hs_yS, hy₀s_y⟩ := hy₀_someS
                        have hex_x : ∃ x, x ∈ (G.neighborFinset r₀).erase y₀ := by
                          apply card_pos.mp
                          rw [card_erase_of_mem hy₀N, G.card_neighborFinset_eq_degree, hdeg_r₀]
                          omega
                        obtain ⟨x, hx_er⟩ := hex_x
                        have hxN : x ∈ G.neighborFinset r₀ := mem_of_mem_erase hx_er
                        have hx_ne_y₀ : x ≠ y₀ := (mem_erase.mp hx_er).1
                        have hx_ne_m : x ≠ m := fun h => hm_nN (h.symm ▸ hxN)
                        have hx_ne_r₀ : x ≠ r₀ := fun h => (G.loopless.irrefl r₀) (h ▸ (G.mem_neighborFinset r₀ x).mp hxN)
                        have hx_ne_m' : x ≠ m' := fun h => hx_ne_y₀ (h.trans hy₀_eq_m'.symm)
                        have hmx : G.Adj m x := by
                          by_contra h
                          exact hx_ne_m' (hm'_unique x (hN_sub hxN) hx_ne_m hx_ne_r₀ h)
                        let D : Finset V := insert m (insert x (insert r₀ (insert y₀ (insert s_y ({w₁} : Finset V)))))
                        have hD_card : D.card ≤ Δ := by
                          dsimp [D]
                          have h1 := card_insert_le m (insert x (insert r₀ (insert y₀ (insert s_y ({w₁} : Finset V)))))
                          have h2 := card_insert_le x (insert r₀ (insert y₀ (insert s_y ({w₁} : Finset V))))
                          have h3 := card_insert_le r₀ (insert y₀ (insert s_y ({w₁} : Finset V)))
                          have h4 := card_insert_le y₀ (insert s_y ({w₁} : Finset V))
                          have h5 := card_insert_le s_y ({w₁} : Finset V)
                          have h6 := card_singleton w₁
                          omega
                        have hD_conn : (G.induce (D : Set V)).Connected := by
                          dsimp [D]
                          have h1 : (G.induce (({w₁} : Finset V) : Set V)).Connected := by
                            simpa using (connected_insert_star G w₁ ∅ (fun _ h => absurd h (notMem_empty _)))
                          have h2 := connected_insert_of_adj G ({w₁} : Finset V) h1 s_y w₁ (mem_singleton_self _) (hW1_full w₁ hw₁W1 s_y (mem_insert_of_mem hs_yS))
                          have h3 := connected_insert_of_adj G (insert s_y ({w₁} : Finset V)) h2 y₀ s_y (mem_insert_self _ _) hy₀s_y.symm
                          have h4 := connected_insert_of_adj G (insert y₀ (insert s_y ({w₁} : Finset V))) h3 r₀ y₀ (mem_insert_self _ _) ((G.mem_neighborFinset r₀ y₀).mp hy₀N).symm
                          have h5 := connected_insert_of_adj G (insert r₀ (insert y₀ (insert s_y ({w₁} : Finset V)))) h4 x r₀ (mem_insert_self _ _) ((G.mem_neighborFinset r₀ x).mp hxN)
                          exact connected_insert_of_adj G (insert x (insert r₀ (insert y₀ (insert s_y ({w₁} : Finset V))))) h5 m x (mem_insert_self _ _) hmx.symm
                        let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                        have hUncov_empty : Uncov = ∅ := by
                          ext v; constructor
                          · intro hv
                            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
                            have hvno := (mem_filter.mp hv).2
                            rcases hpart v with hvz | hvS | hvW1 | hvR
                            · rw [hvz] at hvno; exfalso; exact hvno w₁ (by simp [D]) (hW1_full w₁ hw₁W1 z (mem_insert_self _ _))
                            · exfalso; exact hvno w₁ (by simp [D]) (hW1_full w₁ hw₁W1 v (mem_insert_of_mem hvS))
                            · exfalso; exact hvno s_y (by simp [D]) (hW1_full v hvW1 s_y (mem_insert_of_mem hs_yS)).symm
                            · have hvfib : v ∈ fib i₀ := hR_eq ▸ hvR
                              by_cases hvy : v = y₀
                              · rw [hvy] at hvnotD; exfalso; exact hvnotD (by simp [D])
                              by_cases hvm : v = m
                              · rw [hvm] at hvnotD; exfalso; exact hvnotD (by simp [D])
                              by_cases hvr : v = r₀
                              · rw [hvr] at hvnotD; exfalso; exact hvnotD (by simp [D])
                              by_cases hvx : v = x
                              · rw [hvx] at hvnotD; exfalso; exact hvnotD (by simp [D])
                              have hv_m : ¬ G.Adj m v := fun h => hvno m (by simp [D]) h
                              have hv_eq_m' : v = m' := hm'_unique v hvfib hvm hvr hv_m
                              have hv_eq_y₀ : v = y₀ := hv_eq_m'.trans hy₀_eq_m'.symm
                              exfalso; exact hvy hv_eq_y₀
                          · intro hv; exact False.elim ((notMem_empty v) hv)
                        have hbud : D.card + Uncov.card ≤ Δ := by
                          rw [(by rw [hUncov_empty, card_empty] : Uncov.card = 0), Nat.add_zero]
                          omega
                        exact cds_card_le_Delta_absurd G hConn hn hLs D ⟨w₁, by simp [D]⟩ hD_conn (by simpa [Uncov] using hbud)
                  · -- case B: N(r₀) ⊆ X ⇒ |X| = 8 or 9
                    have hNr₀_subX : ∀ y ∈ G.neighborFinset r₀, y ∈ X := fun y hyN => by
                      by_contra hyX
                      have hyR : y ∈ R := hR_eq ▸ (by
                        rcases mem_union.mp (hr₀_sub_nz hyN) with hF | hS'
                        · exact mem_of_mem_erase hF
                        · have : y ∈ G.neighborFinset r₀ ∩ S := mem_inter.mpr ⟨hyN, (mem_inter.mp hS').2⟩
                          have hN0 : G.neighborFinset r₀ ∩ S = ∅ := card_eq_zero.mp hr₀_S0
                          exact False.elim ((notMem_empty y) (hN0 ▸ this)))
                      exact hy ⟨y, hyN, mem_sdiff.mpr ⟨hyR, hyX⟩⟩
                    have hX_ge8 : 8 ≤ X.card := by
                      have hsub : insert m (insert r₀ (G.neighborFinset r₀)) ⊆ X := fun t ht => by
                        rcases mem_insert.mp ht with rfl | ht
                        · exact hmX
                        · rcases mem_insert.mp ht with rfl | htN
                          · exact hr₀X
                          · exact hNr₀_subX t htN
                      have hcard8 : (insert m (insert r₀ (G.neighborFinset r₀))).card = 8 := by
                        have hr₀_nN : r₀ ∉ G.neighborFinset r₀ := fun h => (G.loopless.irrefl r₀) ((G.mem_neighborFinset r₀ r₀).mp h)
                        have hm_nins : m ∉ insert r₀ (G.neighborFinset r₀) := fun h => (mem_insert.mp h).elim hm_nr₀ hm_nN
                        rw [card_insert_of_notMem hm_nins, card_insert_of_notMem hr₀_nN, G.card_neighborFinset_eq_degree, hdeg_r₀]
                      have hle := card_le_card hsub
                      rw [hcard8] at hle; exact hle
                    have hX_le9 : X.card ≤ 9 := by
                      have := card_le_card hXsubR; rw [hRc] at this; omega
                    by_cases hX9 : X.card = 9
                    · -- |X| = 9 = R: fib i₀ is a component ⇒ contradiction
                      have hXeqR : X = R := eq_of_subset_of_card_le hXsubR (by omega)
                      have hR_nS : ∀ x ∈ R, ∀ s ∈ S, ¬ G.Adj x s := fun x hx s hs => by
                        have hxX : x ∈ X := by simpa [hXeqR] using hx
                        exact (Finset.mem_filter.mp hxX).2 s hs
                      have hR_nz : ∀ x ∈ R, ¬ G.Adj z x := fun x hx hzx => by
                        have hxNz : x ∈ R ∩ G.neighborFinset z := mem_inter.mpr ⟨hx, (G.mem_neighborFinset z x).mpr hzx⟩
                        exact (notMem_empty x) (hRz0 ▸ hxNz)
                      have hR_nW1 : ∀ x ∈ R, ∀ w ∈ W1, ¬ G.Adj w x := fun x hx w hw hwx => by
                        have hxfi : x ∈ fib i₀ := hR_eq ▸ hx
                        obtain ⟨j, hjI1, hwj⟩ := mem_biUnion.mp hw
                        obtain ⟨⟨xz, xS⟩, hfx⟩ := (mem_filter.mp hxfi).2
                        obtain ⟨⟨wz, wS⟩, hfw⟩ := (mem_filter.mp hwj).2
                        have heq : f ⟨x, xz, xS⟩ = f ⟨w, wz, wS⟩ := hno ⟨x, xz, xS⟩ ⟨w, wz, wS⟩ hwx.symm
                        have : i₀ = j := hfx.symm.trans (heq.trans hfw)
                        have hj0 : j ≠ i₀ := fun h => (Finset.disjoint_left.mp hI_disj) hjI1 (h ▸ hi₀I2)
                        exact hj0 this.symm
                      have hstay : ∀ {a b : V}, G.Walk a b → a ∈ R → b ∈ R := by
                        intro a b p ha
                        induction p with
                        | nil => exact ha
                        | @cons a' b' c' hadj rest ih =>
                            have hb'R : b' ∈ R := by
                              by_contra hb_notR
                              rcases hpart b' with hbz | hbS | hbW1 | hbR
                              · exact hR_nz a' ha ((hbz ▸ hadj).symm)
                              · exact hR_nS a' ha b' hbS hadj
                              · exact hR_nW1 a' ha b' hbW1 hadj.symm
                              · exact hb_notR hbR
                            exact ih hb'R
                      obtain ⟨p⟩ := hConn.1 r₀ z
                      exact hzR (hstay p hr₀R)
                    · -- |X| = 8: R\X = {b₁} is the sole bridge; D = {w₁,s₀,b₁,a,r₀} or {w₁,s₀,b₁,m,x}
                      have hX8 : X.card = 8 := by omega
                      have hX_eq : X = insert m (insert r₀ (G.neighborFinset r₀)) := by
                        have hsub : insert m (insert r₀ (G.neighborFinset r₀)) ⊆ X := by
                          intro t ht; rcases mem_insert.mp ht with rfl | ht
                          · exact hmX
                          · rcases mem_insert.mp ht with rfl | htN
                            · exact hr₀X
                            · exact hNr₀_subX t htN
                        have hcard8 : (insert m (insert r₀ (G.neighborFinset r₀))).card = 8 := by
                          have hr₀_nN : r₀ ∉ G.neighborFinset r₀ := fun h => (G.loopless.irrefl r₀) ((G.mem_neighborFinset r₀ r₀).mp h)
                          have hm_nins : m ∉ insert r₀ (G.neighborFinset r₀) := fun h => (mem_insert.mp h).elim hm_nr₀ hm_nN
                          rw [card_insert_of_notMem hm_nins, card_insert_of_notMem hr₀_nN, G.card_neighborFinset_eq_degree, hdeg_r₀]
                        exact (eq_of_subset_of_card_le hsub (by rw [hX8, hcard8])).symm
                      have hmiss_erase_pos : 0 < ((fib i₀ \ K).erase m).card := by
                        rw [card_erase_of_mem hm_miss, hmiss2]; omega
                      obtain ⟨b₁, hb₁_er⟩ := card_pos.mp hmiss_erase_pos
                      have hb₁_miss : b₁ ∈ fib i₀ \ K := mem_of_mem_erase hb₁_er
                      have hb₁_ne : b₁ ≠ m := (mem_erase.mp hb₁_er).1
                      have hb₁R : b₁ ∈ R := hR_eq ▸ (mem_sdiff.mp hb₁_miss).1
                      have hb₁_nins : b₁ ∉ insert r₀ (G.neighborFinset r₀) := by
                        intro h; exact (mem_sdiff.mp hb₁_miss).2 (hK_eq.symm ▸ h)
                      have hb₁_nN₀ : b₁ ∉ G.neighborFinset r₀ := fun h => hb₁_nins (mem_insert.mpr (Or.inr h))
                      have hb₁_nX : b₁ ∉ X := by
                        rw [hX_eq]; intro h
                        rcases mem_insert.mp h with hbm | hbK
                        · exact hb₁_ne hbm
                        · exact hb₁_nins hbK
                      have hb₁_RX : b₁ ∈ R \ X := mem_sdiff.mpr ⟨hb₁R, hb₁_nX⟩
                      have hRX_eq : R \ X = {b₁} := by
                        refine eq_of_subset_of_card_le (fun t ht => ?_) ?_
                        · by_cases htb : t = b₁; exact htb ▸ mem_singleton_self _
                          have hsub : ({t, b₁} : Finset V) ⊆ R \ X := insert_subset ht (singleton_subset_iff.mpr hb₁_RX)
                          have hle := card_le_card hsub
                          have hRX1 : (R \ X).card = 1 := by omega
                          have h2 : 2 ≤ ({t, b₁} : Finset V).card := by rw [card_pair htb]
                          omega
                        · rw [card_singleton]; omega
                      have hmiss_eq : fib i₀ \ K = {m, b₁} := by
                        refine eq_of_subset_of_card_le (fun t ht => ?_) ?_
                        · by_cases htm : t = m; exact htm ▸ mem_insert_self _ _
                          by_cases htb : t = b₁; exact htb ▸ mem_insert_of_mem (mem_singleton_self _)
                          have hsub : ({t, m, b₁} : Finset V) ⊆ fib i₀ \ K := by
                            intro x hx; rcases mem_insert.mp hx with rfl | hx'
                            · exact ht
                            · rcases mem_insert.mp hx' with rfl | hx''
                              · exact hm_miss
                              · rw [mem_singleton.mp hx'']; exact hb₁_miss
                          have hle := card_le_card hsub
                          have h3 : 3 ≤ ({t, m, b₁} : Finset V).card := by
                            have ht_nins : t ∉ ({m, b₁} : Finset V) := by
                              intro ht; rcases mem_insert.mp ht with htm' | htb'
                              · exact htm htm'
                              · exact htb (mem_singleton.mp htb')
                            rw [card_insert_of_notMem ht_nins, card_pair (Ne.symm hb₁_ne)]
                          omega
                        · rw [card_pair (Ne.symm hb₁_ne), hmiss2]
                      have hb₁_nz : b₁ ≠ z := fun h => hzR (h ▸ hb₁R)
                      have hb₁_nz_adj : ¬ G.Adj b₁ z := fun h =>
                        (notMem_empty b₁) (hRz0 ▸ mem_inter.mpr ⟨hb₁R, (G.mem_neighborFinset z b₁).mpr h.symm⟩)
                      have hb₁_someS : ∃ s ∈ S, G.Adj b₁ s := by
                        by_contra hnone; push Not at hnone
                        exact hb₁_nX (mem_filter.mpr ⟨hb₁R, hnone⟩)
                      obtain ⟨s₀, hs₀S, hb₁s₀⟩ := hb₁_someS
                      have hm_nz : m ≠ z := fun h => hzR (h ▸ hmR)
                      have hm_nz_adj : ¬ G.Adj z m := fun h =>
                        (notMem_empty m) (hRz0 ▸ mem_inter.mpr ⟨hmR, (G.mem_neighborFinset z m).mpr h⟩)
                      have hdegm : 6 ≤ (G.neighborFinset m).card := by
                        have h := hrest m hm_nz; rw [← G.card_neighborFinset_eq_degree] at h; exact h
                      have hNm_sub : G.neighborFinset m ⊆ G.neighborFinset r₀ ∪ {b₁} := fun t ht => by
                        have hmt := (G.mem_neighborFinset m t).mp ht
                        by_cases htz : t = z
                        · exfalso; exact hm_nz_adj (htz ▸ hmt.symm)
                        by_cases htS : t ∈ S
                        · exfalso; exact hm_nS t htS hmt
                        have htfib : t ∈ fib i₀ := by
                          obtain ⟨⟨mz, mS⟩, hfm⟩ := (mem_filter.mp (hR_eq ▸ hmR)).2
                          exact mem_filter.mpr ⟨mem_univ t, ⟨htz, htS⟩, (hno ⟨m, mz, mS⟩ ⟨t, htz, htS⟩ hmt).symm.trans hfm⟩
                        have hsplit : t ∈ K ∨ t ∈ fib i₀ \ K := by
                          rw [← union_sdiff_of_subset (show K ⊆ fib i₀ from inter_subset_left)] at htfib
                          exact mem_union.mp htfib
                        rcases hsplit with hK | hmiss'
                        · rw [hK_eq] at hK
                          rcases mem_insert.mp hK with htr | htN
                          · exfalso
                            exact hm_nN ((G.mem_neighborFinset r₀ m).mpr ((G.mem_neighborFinset m r₀).mp (htr ▸ ht)).symm)
                          · exact mem_union_left _ htN
                        · rw [hmiss_eq] at hmiss'
                          rcases mem_insert.mp hmiss' with htm | htb
                          · exfalso; exact (G.ne_of_adj hmt).symm htm
                          · exact mem_union_right _ htb
                      have hmN_ge5 : 5 ≤ (G.neighborFinset m ∩ G.neighborFinset r₀).card := by
                        have hunion : G.neighborFinset m = (G.neighborFinset m ∩ G.neighborFinset r₀) ∪ (G.neighborFinset m ∩ {b₁}) := by
                          ext t; constructor
                          · intro ht; have ht' := hNm_sub ht
                            rcases mem_union.mp ht' with hN | hb
                            · exact mem_union_left _ (mem_inter.mpr ⟨ht, hN⟩)
                            · exact mem_union_right _ (mem_inter.mpr ⟨ht, hb⟩)
                          · intro ht; rcases mem_union.mp ht with h | h; exact (mem_inter.mp h).1; exact (mem_inter.mp h).1
                        have hdj : Disjoint (G.neighborFinset m ∩ G.neighborFinset r₀) (G.neighborFinset m ∩ {b₁}) := by
                          rw [Finset.disjoint_left]; intro t h1 h2
                          have htb : t = b₁ := mem_singleton.mp (mem_inter.mp h2).2
                          have htr : t ∈ G.neighborFinset r₀ := (mem_inter.mp h1).2
                          exact hb₁_nN₀ (htb ▸ htr)
                        have hcard := congrArg Finset.card hunion
                        rw [card_union_of_disjoint hdj] at hcard
                        have hbcap : (G.neighborFinset m ∩ {b₁}).card ≤ 1 := by
                          have := card_le_card (inter_subset_right : G.neighborFinset m ∩ {b₁} ⊆ {b₁})
                          rw [card_singleton] at this; exact this
                        omega
                      have hm_miss_unique : ∀ a ∈ G.neighborFinset r₀, ¬ G.Adj m a →
                          ∀ a' ∈ G.neighborFinset r₀, ¬ G.Adj m a' → a = a' := by
                        intro a ha hma a' ha' hma'
                        by_contra hne
                        have hsub : G.neighborFinset m ∩ G.neighborFinset r₀ ⊆ G.neighborFinset r₀ \ ({a, a'} : Finset V) := by
                          intro t ht
                          have htN : t ∈ G.neighborFinset r₀ := (mem_inter.mp ht).2
                          have htm : t ∈ G.neighborFinset m := (mem_inter.mp ht).1
                          have hta : t ≠ a := fun h => hma ((G.mem_neighborFinset m a).mp (h ▸ htm))
                          have hta' : t ≠ a' := fun h => hma' ((G.mem_neighborFinset m a').mp (h ▸ htm))
                          exact mem_sdiff.mpr ⟨htN, fun h => (mem_insert.mp h).elim hta (fun hs => hta' (mem_singleton.mp hs))⟩
                        have hle := card_le_card hsub
                        have hsub2 : ({a, a'} : Finset V) ⊆ G.neighborFinset r₀ :=
                          insert_subset ha (singleton_subset_iff.mpr ha')
                        have hcard : (G.neighborFinset r₀ \ ({a, a'} : Finset V)).card = 6 - 2 := by
                          rw [card_sdiff, inter_eq_left.mpr hsub2, card_pair hne, G.card_neighborFinset_eq_degree, hdeg_r₀]
                        rw [hcard] at hle
                        omega
                      by_cases hex_a : ∃ a ∈ G.neighborFinset r₀, G.Adj m a ∧ G.Adj b₁ a
                      · obtain ⟨a, haN, hma, hba⟩ := hex_a
                        let D : Finset V := insert r₀ (insert a (insert b₁ (insert s₀ ({w₁} : Finset V))))
                        have hD_card : D.card ≤ 8 := by
                          dsimp [D]
                          have h1 := card_insert_le r₀ (insert a (insert b₁ (insert s₀ ({w₁} : Finset V))))
                          have h2 := card_insert_le a (insert b₁ (insert s₀ ({w₁} : Finset V)))
                          have h3 := card_insert_le b₁ (insert s₀ ({w₁} : Finset V))
                          have h4 := card_insert_le s₀ ({w₁} : Finset V)
                          have h5 := card_singleton w₁
                          omega
                        have hD_conn : (G.induce (D : Set V)).Connected := by
                          dsimp [D]
                          have h1 : (G.induce (({w₁} : Finset V) : Set V)).Connected := by
                            simpa using (connected_insert_star G w₁ ∅ (fun _ h => absurd h (notMem_empty _)))
                          have h2 := connected_insert_of_adj G ({w₁} : Finset V) h1 s₀ w₁ (mem_singleton_self _) (hW1_full w₁ hw₁W1 s₀ (mem_insert_of_mem hs₀S))
                          have h3 := connected_insert_of_adj G (insert s₀ ({w₁} : Finset V)) h2 b₁ s₀ (mem_insert_self _ _) hb₁s₀.symm
                          have h4 := connected_insert_of_adj G (insert b₁ (insert s₀ ({w₁} : Finset V))) h3 a b₁ (mem_insert_self _ _) hba
                          have h5 := connected_insert_of_adj G (insert a (insert b₁ (insert s₀ ({w₁} : Finset V)))) h4 r₀ a (mem_insert_self _ _) ((G.mem_neighborFinset r₀ a).mp haN).symm
                          exact h5
                        let Uncov := (Finset.univ \ D).filter (fun x => ∀ d ∈ D, ¬ G.Adj d x)
                        have hUncov_empty : Uncov = ∅ := by
                          ext x; constructor
                          · intro hx
                            have hxnotD := (mem_sdiff.mp (mem_filter.mp hx).1).2
                            have hxno := (mem_filter.mp hx).2
                            rcases hpart x with hxz | hxS | hxW1 | hxR
                            · rw [hxz] at hxno; exfalso; exact hxno w₁ (by simp [D]) (hW1_full w₁ hw₁W1 z (mem_insert_self _ _))
                            · exfalso; exact hxno w₁ (by simp [D]) (hW1_full w₁ hw₁W1 x (mem_insert_of_mem hxS))
                            · exfalso; exact hxno s₀ (by simp [D]) (hW1_full x hxW1 s₀ (mem_insert_of_mem hs₀S)).symm
                            · by_cases hxb₁ : x = b₁
                              · rw [hxb₁] at hxnotD; exfalso; exact hxnotD (by simp [D])
                              · have hxX : x ∈ X := by
                                  by_contra hnx
                                  have : x ∈ {b₁} := hRX_eq ▸ mem_sdiff.mpr ⟨hxR, hnx⟩
                                  exact hxb₁ (mem_singleton.mp this)
                                rw [hX_eq] at hxX
                                rcases mem_insert.mp hxX with hxm | hxrest
                                · exfalso; exact hxno a (by simp [D]) (hxm ▸ hma.symm)
                                · rcases mem_insert.mp hxrest with hxr | hxN
                                  · rw [hxr] at hxnotD; exfalso; exact hxnotD (by simp [D])
                                  · exfalso; exact hxno r₀ (by simp [D]) ((G.mem_neighborFinset r₀ x).mp hxN)
                          · intro hx; exact False.elim ((notMem_empty x) hx)
                        have hbud : D.card + Uncov.card ≤ Δ := by
                          rw [(by rw [hUncov_empty, card_empty] : Uncov.card = 0), Nat.add_zero]; omega
                        exact cds_card_le_Delta_absurd G hConn hn hLs D ⟨w₁, by simp [D]⟩ hD_conn (by simpa [Uncov] using hbud)
                      · have hm_b₁ : G.Adj m b₁ := by
                          by_contra hmb
                          have hm_allN : ∀ a ∈ G.neighborFinset r₀, G.Adj m a := fun a ha => by
                            by_contra han
                            have hNm_sub' : G.neighborFinset m ⊆ (G.neighborFinset r₀).erase a := fun t ht => by
                              have ht' := hNm_sub ht
                              rcases mem_union.mp ht' with hN | hb
                              · exact mem_erase.mpr ⟨fun hta => han ((G.mem_neighborFinset m a).mp (hta ▸ ht)), hN⟩
                              · have htb : t = b₁ := mem_singleton.mp hb
                                exact absurd ((G.mem_neighborFinset m b₁).mp (htb ▸ ht)) hmb
                            have hle := card_le_card hNm_sub'
                            rw [card_erase_of_mem ha] at hle
                            have hNr₀_card : (G.neighborFinset r₀).card = 6 := by rw [G.card_neighborFinset_eq_degree, hdeg_r₀]
                            omega
                          have hb₁_nN : ∀ a ∈ G.neighborFinset r₀, ¬ G.Adj b₁ a := fun a ha hba =>
                            hex_a ⟨a, ha, hm_allN a ha, hba⟩
                          have hb₁_nr₀ : ¬ G.Adj b₁ r₀ := fun h => hb₁_nN₀ ((G.mem_neighborFinset r₀ b₁).mpr h.symm)
                          have hNb_sub : G.neighborFinset b₁ ⊆ S := fun t ht => by
                            have hbt := (G.mem_neighborFinset b₁ t).mp ht
                            by_cases htz : t = z
                            · exfalso; exact hb₁_nz_adj (htz ▸ hbt)
                            by_cases htS : t ∈ S
                            · exact htS
                            have htfib : t ∈ fib i₀ := by
                              obtain ⟨⟨b₁z, b₁S⟩, hfb₁⟩ := (mem_filter.mp (hR_eq ▸ hb₁R)).2
                              exact mem_filter.mpr ⟨mem_univ t, ⟨htz, htS⟩, (hno ⟨b₁, b₁z, b₁S⟩ ⟨t, htz, htS⟩ hbt).symm.trans hfb₁⟩
                            have hsplit : t ∈ K ∨ t ∈ fib i₀ \ K := by
                              rw [← union_sdiff_of_subset (show K ⊆ fib i₀ from inter_subset_left)] at htfib
                              exact mem_union.mp htfib
                            rcases hsplit with hK | hmiss'
                            · rw [hK_eq] at hK
                              rcases mem_insert.mp hK with htr | htN
                              · exfalso; exact hb₁_nr₀ (htr ▸ hbt)
                              · exfalso; exact hb₁_nN t htN hbt
                            · rw [hmiss_eq] at hmiss'
                              rcases mem_insert.mp hmiss' with htm | htb
                              · exfalso; exact hmb (htm ▸ hbt).symm
                              · exfalso; exact (G.loopless.irrefl b₁) (mem_singleton.mp htb ▸ hbt)
                          have hdeg_b₁ : 6 ≤ (G.neighborFinset b₁).card := by
                            have h := hrest b₁ hb₁_nz; rw [← G.card_neighborFinset_eq_degree] at h; exact h
                          have hle := card_le_card hNb_sub
                          rw [hScard] at hle
                          omega
                        have hex_x : ∃ x ∈ G.neighborFinset r₀, ∀ y ∈ G.neighborFinset r₀, G.Adj m y ∨ G.Adj x y := by
                          by_cases hm_allN : ∀ a ∈ G.neighborFinset r₀, G.Adj m a
                          · obtain ⟨x, hxN⟩ := card_pos.mp (by rw [G.card_neighborFinset_eq_degree, hdeg_r₀]; omega)
                            exact ⟨x, hxN, fun y hy => Or.inl (hm_allN y hy)⟩
                          · have hex_a₀ : ∃ a₀ ∈ G.neighborFinset r₀, ¬ G.Adj m a₀ := by
                              by_contra h; push Not at h; exact absurd (fun a ha => h a ha) hm_allN
                            obtain ⟨a₀, ha₀N, hma₀⟩ := hex_a₀
                            have ha₀R : a₀ ∈ R := hR_eq.symm ▸ (hN_sub ha₀N)
                            have ha₀_nz : a₀ ≠ z := fun h => hzR (h ▸ ha₀R)
                            have ha₀_nz_adj : ¬ G.Adj z a₀ := fun h =>
                              (notMem_empty a₀) (hRz0 ▸ mem_inter.mpr ⟨ha₀R, (G.mem_neighborFinset z a₀).mpr h⟩)
                            have ha₀_nS : ∀ s ∈ S, ¬ G.Adj a₀ s := (mem_filter.mp (hNr₀_subX a₀ ha₀N)).2
                            have hex_x' : ∃ x ∈ (G.neighborFinset r₀).erase a₀, G.Adj a₀ x := by
                              by_contra h; push Not at h
                              have hsub : G.neighborFinset a₀ ⊆ {r₀, b₁} := fun t ht => by
                                have hat := (G.mem_neighborFinset a₀ t).mp ht
                                by_cases htz : t = z
                                · exfalso; exact ha₀_nz_adj (htz ▸ hat.symm)
                                by_cases htS : t ∈ S
                                · exfalso; exact ha₀_nS t htS hat
                                have htfib : t ∈ fib i₀ := by
                                  obtain ⟨⟨a₀z, a₀S⟩, hfa₀⟩ := (mem_filter.mp (hR_eq ▸ ha₀R)).2
                                  exact mem_filter.mpr ⟨mem_univ t, ⟨htz, htS⟩, (hno ⟨a₀, a₀z, a₀S⟩ ⟨t, htz, htS⟩ hat).symm.trans hfa₀⟩
                                have hsplit : t ∈ K ∨ t ∈ fib i₀ \ K := by
                                  rw [← union_sdiff_of_subset (show K ⊆ fib i₀ from inter_subset_left)] at htfib
                                  exact mem_union.mp htfib
                                rcases hsplit with hK | hmiss'
                                · rw [hK_eq] at hK
                                  rcases mem_insert.mp hK with htr | htN
                                  · exact htr ▸ mem_insert_self r₀ ({b₁} : Finset V)
                                  · have hta : t ≠ a₀ := fun h => (G.loopless.irrefl a₀) (h ▸ hat)
                                    exact absurd hat (h t (mem_erase.mpr ⟨hta, htN⟩))
                                · rw [hmiss_eq] at hmiss'
                                  rcases mem_insert.mp hmiss' with htm | htb
                                  · exfalso; exact hma₀ (htm ▸ hat).symm
                                  · exact mem_insert_of_mem htb
                              have hle := card_le_card hsub
                              have hdeg_a₀ : 6 ≤ (G.neighborFinset a₀).card := by
                                have h := hrest a₀ ha₀_nz; rw [← G.card_neighborFinset_eq_degree] at h; exact h
                              have hcard2 : ({r₀, b₁} : Finset V).card ≤ 2 := by
                                have := card_insert_le r₀ ({b₁} : Finset V); rw [card_singleton] at this; omega
                              omega
                            obtain ⟨x, hxer, ha₀x⟩ := hex_x'
                            refine ⟨x, mem_of_mem_erase hxer, fun y hy => ?_⟩
                            by_cases hya : y = a₀
                            · exact Or.inr (hya ▸ ha₀x).symm
                            · left
                              by_contra hmy
                              exact hya (hm_miss_unique a₀ ha₀N hma₀ y hy hmy).symm
                        obtain ⟨x, hxN, hxdom⟩ := hex_x
                        have hxm : G.Adj m x := by
                          rcases hxdom x hxN with h | h'; exact h; exfalso; exact (G.loopless.irrefl x) h'
                        let D : Finset V := insert x (insert m (insert b₁ (insert s₀ ({w₁} : Finset V))))
                        have hD_card : D.card ≤ 8 := by
                          dsimp [D]
                          have h1 := card_insert_le x (insert m (insert b₁ (insert s₀ ({w₁} : Finset V))))
                          have h2 := card_insert_le m (insert b₁ (insert s₀ ({w₁} : Finset V)))
                          have h3 := card_insert_le b₁ (insert s₀ ({w₁} : Finset V))
                          have h4 := card_insert_le s₀ ({w₁} : Finset V)
                          have h5 := card_singleton w₁
                          omega
                        have hD_conn : (G.induce (D : Set V)).Connected := by
                          dsimp [D]
                          have h1 : (G.induce (({w₁} : Finset V) : Set V)).Connected := by
                            simpa using (connected_insert_star G w₁ ∅ (fun _ h => absurd h (notMem_empty _)))
                          have h2 := connected_insert_of_adj G ({w₁} : Finset V) h1 s₀ w₁ (mem_singleton_self _) (hW1_full w₁ hw₁W1 s₀ (mem_insert_of_mem hs₀S))
                          have h3 := connected_insert_of_adj G (insert s₀ ({w₁} : Finset V)) h2 b₁ s₀ (mem_insert_self _ _) hb₁s₀.symm
                          have h4 := connected_insert_of_adj G (insert b₁ (insert s₀ ({w₁} : Finset V))) h3 m b₁ (mem_insert_self _ _) hm_b₁.symm
                          have h5 := connected_insert_of_adj G (insert m (insert b₁ (insert s₀ ({w₁} : Finset V)))) h4 x m (mem_insert_self _ _) hxm
                          exact h5
                        let Uncov := (Finset.univ \ D).filter (fun x => ∀ d ∈ D, ¬ G.Adj d x)
                        have hUncov_empty : Uncov = ∅ := by
                          ext v; constructor
                          · intro hv
                            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
                            have hvno := (mem_filter.mp hv).2
                            rcases hpart v with hvz | hvS | hvW1 | hvR
                            · rw [hvz] at hvno; exfalso; exact hvno w₁ (by simp [D]) (hW1_full w₁ hw₁W1 z (mem_insert_self _ _))
                            · exfalso; exact hvno w₁ (by simp [D]) (hW1_full w₁ hw₁W1 v (mem_insert_of_mem hvS))
                            · exfalso; exact hvno s₀ (by simp [D]) (hW1_full v hvW1 s₀ (mem_insert_of_mem hs₀S)).symm
                            · by_cases hvb₁ : v = b₁
                              · rw [hvb₁] at hvnotD; exfalso; exact hvnotD (by simp [D])
                              · have hvX : v ∈ X := by
                                  by_contra hnv
                                  have : v ∈ {b₁} := hRX_eq ▸ mem_sdiff.mpr ⟨hvR, hnv⟩
                                  exact hvb₁ (mem_singleton.mp this)
                                rw [hX_eq] at hvX
                                rcases mem_insert.mp hvX with hvm | hvrest
                                · rw [hvm] at hvnotD; exfalso; exact hvnotD (by simp [D])
                                · rcases mem_insert.mp hvrest with hvr | hvN
                                  · exfalso
                                    exact hvno x (by simp [D]) (hvr.symm ▸ ((G.mem_neighborFinset r₀ x).mp hxN).symm)
                                  · rcases hxdom v hvN with hmv | hxv
                                    · exfalso; exact hvno m (by simp [D]) hmv
                                    · exfalso; exact hvno x (by simp [D]) hxv
                          · intro hv; exact False.elim ((notMem_empty v) hv)
                        have hbud : D.card + Uncov.card ≤ Δ := by
                          rw [(by rw [hUncov_empty, card_empty] : Uncov.card = 0), Nat.add_zero]; omega
                        exact cds_card_le_Delta_absurd G hConn hn hLs D ⟨w₁, by simp [D]⟩ hD_conn (by simpa [Uncov] using hbud)
                · -- every miss vertex is ~ S, so miss ⊆ R \ X and r₀ dominates X
                  have hmiss_nX : fib i₀ \ K ⊆ R \ X := fun m hm => by
                    have hmR : m ∈ R := hR_eq ▸ (mem_sdiff.mp hm).1
                    exact mem_sdiff.mpr ⟨hmR, fun hmX => hmissX ⟨m, hm, hmX⟩⟩
                  have hr₀_dom_X : ∀ x ∈ X, x = r₀ ∨ G.Adj r₀ x := fun x hx => by
                    have hxR := (mem_filter.mp hx).1
                    have hxfi : x ∈ fib i₀ := hR_eq ▸ hxR
                    by_cases hxr : x = r₀; exact Or.inl hxr
                    have hxK : x ∈ K := by
                      by_contra hnxK
                      exact hmissX ⟨x, mem_sdiff.mpr ⟨hxfi, hnxK⟩, hx⟩
                    rcases hK_dom x hxK with rfl | hrx
                    · exact False.elim (hxr rfl)
                    · exact Or.inr hrx
                  by_cases hX7 : X.card = 7
                  · -- |X| = 7 negative: R \ X = fib i₀ \ K = {b₀,b₁}, D = {r₀,a₀,b₀,s₀,s₁,z,w₁}
                    have hmiss_erase_pos : 0 < ((fib i₀ \ K).erase b₀).card := by
                      rw [card_erase_of_mem hb₀_miss, hmiss2]; omega
                    obtain ⟨b₁, hb₁_er⟩ := card_pos.mp hmiss_erase_pos
                    have hb₁_miss : b₁ ∈ fib i₀ \ K := mem_of_mem_erase hb₁_er
                    have hb₁_ne : b₁ ≠ b₀ := (mem_erase.mp hb₁_er).1
                    have hRX_S : ∀ v ∈ R \ X, ∃ s ∈ S, G.Adj s v := fun v hv => by
                      have hv_nX := (mem_sdiff.mp hv).2
                      have hvR := (mem_sdiff.mp hv).1
                      by_contra hnone
                      exact hv_nX (mem_filter.mpr ⟨hvR, fun s hs hvs => hnone ⟨s, hs, hvs.symm⟩⟩)
                    obtain ⟨s₀, hs₀S, hs₀b₀⟩ := hRX_S b₀ (hmiss_nX hb₀_miss)
                    obtain ⟨s₁, hs₁S, hs₁b₁⟩ := hRX_S b₁ (hmiss_nX hb₁_miss)
                    have ha₀r₀ : G.Adj r₀ a₀ := by
                      rcases hK_dom a₀ ha₀K with ha₀eq | hra
                      · have hrb : G.Adj r₀ b₀ := ha₀eq ▸ ha₀b₀
                        have hb₀N : b₀ ∈ G.neighborFinset r₀ := (G.mem_neighborFinset r₀ b₀).mpr hrb
                        have hb₀ins : b₀ ∈ insert r₀ (G.neighborFinset r₀) := mem_insert.mpr (Or.inr hb₀N)
                        have hb₀K : b₀ ∈ K := mem_inter.mpr ⟨(mem_sdiff.mp hb₀_miss).1, hb₀ins⟩
                        exact False.elim ((mem_sdiff.mp hb₀_miss).2 hb₀K)
                      · exact hra
                    let D := insert r₀ (insert a₀ (insert b₀ (insert s₁ (insert s₀ (insert z ({w₁} : Finset V))))))
                    have hD_card : D.card ≤ 8 := by
                      dsimp [D]
                      have h1 := card_insert_le r₀ (insert a₀ (insert b₀ (insert s₁ (insert s₀ (insert z ({w₁} : Finset V))))))
                      have h2 := card_insert_le a₀ (insert b₀ (insert s₁ (insert s₀ (insert z ({w₁} : Finset V)))))
                      have h3 := card_insert_le b₀ (insert s₁ (insert s₀ (insert z ({w₁} : Finset V))))
                      have h4 := card_insert_le s₁ (insert s₀ (insert z ({w₁} : Finset V)))
                      have h5 := card_insert_le s₀ (insert z ({w₁} : Finset V))
                      have h6 := card_insert_le z ({w₁} : Finset V)
                      have hs : ({w₁} : Finset V).card = 1 := by simp
                      omega
                    have hw_z : G.Adj z w₁ := (hW1_full w₁ hw₁W1 z (mem_insert_self _ _)).symm
                    have hw_s₀ : G.Adj s₀ w₁ := (hW1_full w₁ hw₁W1 s₀ (mem_insert_of_mem hs₀S)).symm
                    have hw_s₁ : G.Adj s₁ w₁ := (hW1_full w₁ hw₁W1 s₁ (mem_insert_of_mem hs₁S)).symm
                    have hb_s₀ : G.Adj b₀ s₀ := hs₀b₀.symm
                    have hD_conn : (G.induce (D : Set V)).Connected := by
                      have h_to_w₁ : ∀ t ∈ D, ReachIn G D t w₁ := fun t ht => by
                        dsimp [D] at ht
                        rcases mem_insert.mp ht with rfl | ht
                        · refine ⟨SimpleGraph.Walk.cons ha₀r₀ (SimpleGraph.Walk.cons ha₀b₀
                            (SimpleGraph.Walk.cons hb_s₀ (SimpleGraph.Walk.cons hw_s₀ SimpleGraph.Walk.nil))), ?_⟩
                          intro x hx
                          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
                          rcases hx with rfl | rfl | rfl | rfl | rfl
                          all_goals simp [D]
                        · rcases mem_insert.mp ht with rfl | ht
                          · refine ⟨SimpleGraph.Walk.cons ha₀b₀ (SimpleGraph.Walk.cons hb_s₀
                              (SimpleGraph.Walk.cons hw_s₀ SimpleGraph.Walk.nil)), ?_⟩
                            intro x hx
                            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
                            rcases hx with rfl | rfl | rfl | rfl
                            all_goals simp [D]
                          · rcases mem_insert.mp ht with rfl | ht
                            · refine ⟨SimpleGraph.Walk.cons hb_s₀ (SimpleGraph.Walk.cons hw_s₀ SimpleGraph.Walk.nil), ?_⟩
                              intro x hx
                              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
                              rcases hx with rfl | rfl | rfl
                              all_goals simp [D]
                            · rcases mem_insert.mp ht with rfl | ht
                              · refine ⟨SimpleGraph.Walk.cons hw_s₁ SimpleGraph.Walk.nil, ?_⟩
                                intro x hx
                                simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
                                rcases hx with rfl | rfl
                                all_goals simp [D]
                              · rcases mem_insert.mp ht with rfl | ht
                                · refine ⟨SimpleGraph.Walk.cons hw_s₀ SimpleGraph.Walk.nil, ?_⟩
                                  intro x hx
                                  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
                                  rcases hx with rfl | rfl
                                  all_goals simp [D]
                                · rcases mem_insert.mp ht with rfl | ht
                                  · refine ⟨SimpleGraph.Walk.cons hw_z SimpleGraph.Walk.nil, ?_⟩
                                    intro x hx
                                    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
                                    rcases hx with rfl | rfl
                                    all_goals simp [D]
                                  · have htw : t = w₁ := by simpa using ht
                                    subst t
                                    exact ⟨SimpleGraph.Walk.nil, fun x hx => by
                                      have hxw : x = w₁ := by simpa [SimpleGraph.Walk.support_nil] using hx
                                      simp [D, hxw]⟩
                      exact isConnectedSet_to_induce_s6 G ⟨⟨w₁, by simp [D]⟩, fun x hx y hy =>
                        reachIn_trans (h_to_w₁ x hx) (reachIn_symm (h_to_w₁ y hy))⟩
                    have hw₁_D : w₁ ∈ D := by simp [D]
                    have hz_D : z ∈ D := by simp [D]
                    have hs₀_D : s₀ ∈ D := by simp [D]
                    have hs₁_D : s₁ ∈ D := by simp [D]
                    have hr₀_D : r₀ ∈ D := by simp [D]
                    let UncovD := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                    have hUncovD_empty : UncovD = ∅ := by
                      ext v; constructor
                      · intro hv
                        have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
                        have hvno := (mem_filter.mp hv).2
                        rcases hpart v with hvz | hvS | hvW1 | hvR
                        · rw [hvz] at hvno
                          exfalso
                          exact hvno w₁ hw₁_D (hW1_full w₁ hw₁W1 z (mem_insert_self _ _))
                        · exfalso
                          exact hvno w₁ hw₁_D (hW1_full w₁ hw₁W1 v (mem_insert_of_mem hvS))
                        · exfalso
                          exact hvno z hz_D ((G.mem_neighborFinset z v).mp (hW1_sub_z hvW1))
                        · by_cases hvX : v ∈ X
                          · rcases hr₀_dom_X v hvX with rfl | hrv
                            · exfalso; exact hvnotD hr₀_D
                            · exfalso; exact hvno r₀ hr₀_D hrv
                          · have hvRX : v ∈ R \ X := mem_sdiff.mpr ⟨hvR, hvX⟩
                            by_cases hvb₀ : v = b₀
                            · exfalso; exact hvno s₀ hs₀_D (by rw [hvb₀]; exact hs₀b₀)
                            · have hvb₁ : v = b₁ := by
                                have hsub : ({b₀, b₁} : Finset V) ⊆ R \ X := insert_subset (hmiss_nX hb₀_miss) (singleton_subset_iff.mpr (hmiss_nX hb₁_miss))
                                have hpb : ({b₀, b₁} : Finset V).card = 2 := card_pair (Ne.symm hb₁_ne)
                                have heq : ({b₀, b₁} : Finset V) = R \ X := eq_of_subset_of_card_le hsub (by omega)
                                have hvpb : v ∈ ({b₀, b₁} : Finset V) := heq.symm ▸ hvRX
                                rcases mem_insert.mp hvpb with rfl | hv₁
                                · exact False.elim (hvb₀ rfl)
                                · exact mem_singleton.mp hv₁
                              exfalso; exact hvno s₁ hs₁_D (by rw [hvb₁]; exact hs₁b₁)
                      · intro hv; exact False.elim ((notMem_empty v) hv)
                    exact cds_card_le_Delta_absurd G hConn hn hLs D ⟨r₀, hr₀_D⟩ hD_conn (by
                      change D.card + UncovD.card ≤ Δ
                      rw [hUncovD_empty, card_empty]
                      omega)
                  · have hRX2 : 2 ≤ (R \ X).card := by simpa [hmiss2] using card_le_card hmiss_nX
                    have hX_le6 : X.card ≤ 6 := by omega
                    have hy_miss : ∃ y ∈ R \ X, y ∉ fib i₀ \ K := by
                      by_contra hnone
                      have hsub : R \ X ⊆ fib i₀ \ K := fun y hy => by
                        by_contra hnm; exact hnone ⟨y, hy, hnm⟩
                      have hle := card_le_card hsub
                      rw [hmiss2] at hle; omega
                    obtain ⟨y, hyRX, hy_nmiss⟩ := hy_miss
                    have hyR := (mem_sdiff.mp hyRX).1
                    have hyfi : y ∈ fib i₀ := hR_eq ▸ hyR
                    have hyK : y ∈ K := by
                      by_contra hnyK; exact hy_nmiss (mem_sdiff.mpr ⟨hyfi, hnyK⟩)
                    have hr₀y : G.Adj r₀ y := by
                      rcases hK_dom y hyK with rfl | hry
                      · exfalso; exact (mem_sdiff.mp hyRX).2 hr₀X
                      · exact hry
                    have hyS : ∃ s ∈ S, G.Adj s y := by
                      have hy_nX := (mem_sdiff.mp hyRX).2
                      by_contra hnone
                      exact hy_nX (mem_filter.mpr ⟨hyR, fun s hs hys => hnone ⟨s, hs, hys.symm⟩⟩)
                    obtain ⟨s, hsS, hsy⟩ := hyS
                    let D := insert r₀ (insert y D₀)
                    have hD_card : D.card ≤ 8 := by
                      dsimp [D]
                      have h1 := card_insert_le r₀ (insert y D₀)
                      have h2 := card_insert_le y D₀
                      omega
                    have hD_conn : (G.induce (D : Set V)).Connected := by
                      dsimp [D]
                      exact connected_insert_of_adj G (insert y D₀)
                        (connected_insert_of_adj G D₀ hD₀_conn y s (mem_insert_of_mem hsS) hsy)
                        r₀ y (mem_insert_self _ _) hr₀y.symm
                    have hr₀_D : r₀ ∈ D := by dsimp [D]; exact mem_insert_self _ _
                    have hw₁_D : w₁ ∈ D := by dsimp [D, D₀]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
                    have hS_sub_D : S ⊆ D := fun t ht => by
                      dsimp [D, D₀]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem ht))
                    let UncovD := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                    have hUncovD_empty : UncovD = ∅ := by
                      ext v; constructor
                      · intro hv
                        have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
                        have hvno := (mem_filter.mp hv).2
                        rcases hpart v with hvz | hvS | hvW1 | hvR
                        · rw [hvz] at hvno
                          exfalso
                          exact absurd ((G.mem_neighborFinset z w₁).mp (hW1_sub_z hw₁W1)).symm (hvno w₁ hw₁_D)
                        · exfalso; exact hvnotD (hS_sub_D hvS)
                        · exfalso
                          obtain ⟨s, hsS⟩ := card_pos.mp (by rw [hScard]; omega : 0 < S.card)
                          exact hvno s (hS_sub_D hsS) (hW1_full v hvW1 s (mem_insert_of_mem hsS)).symm
                        · by_cases hvX : v ∈ X
                          · rcases hr₀_dom_X v hvX with rfl | hrv
                            · exfalso; exact hvnotD hr₀_D
                            · exfalso; exact hvno r₀ hr₀_D hrv
                          · have hvs : ∃ s ∈ S, G.Adj s v := by
                              by_contra hnone
                              exact hvX (mem_filter.mpr ⟨hvR, fun s hs hvs => hnone ⟨s, hs, hvs.symm⟩⟩)
                            obtain ⟨s, hsS, hsv⟩ := hvs
                            exfalso; exact hvno s (hS_sub_D hsS) hsv
                      · intro hv; exact False.elim ((notMem_empty v) hv)
                    exact cds_card_le_Delta_absurd G hConn hn hLs D ⟨r₀, hr₀_D⟩ hD_conn (by
                      change D.card + UncovD.card ≤ Δ
                      rw [hUncovD_empty, card_empty]
                      omega)
  · have hW1_empty : W1 = ∅ := not_nonempty_iff_eq_empty.mp hW1_ne
    have hI2_eq : I2 = Finset.univ := by
      have hI1_e : I1 = ∅ := by
        by_contra hne; obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hne
        obtain ⟨w, hw⟩ := card_pos.mp (by have := hfib_ne i; omega : 0 < (fib i).card)
        have : w ∈ W1 := mem_biUnion.mpr ⟨i, hi, hw⟩
        rw [hW1_empty] at this; exact notMem_empty w this
      rw [hI1_e, empty_union] at hI_un; exact hI_un
    have hI2_6 : I2.card = 6 := by rw [hI2_eq, card_univ, Fintype.card_fin]
    have hR_eq : R = Finset.univ.biUnion fib := by dsimp only [R]; rw [hI2_eq]
    have hfib_le4 : ∀ i : Fin 6, (fib i).card ≤ 4 := fun i => by
      have hsplit := add_sum_erase I2 (fun j => (fib j).card - 1) (hI2_eq ▸ mem_univ i)
      have hge5 : 5 ≤ ∑ j ∈ I2.erase i, ((fib j).card - 1) := by
        calc 5 = ∑ _j ∈ I2.erase i, 1 := by rw [sum_const, card_erase_of_mem (hI2_eq ▸ mem_univ i), hI2_6, smul_eq_mul, mul_one]
          _ ≤ _ := sum_le_sum fun j hj => by have := (mem_filter.mp (mem_of_mem_erase hj)).2; omega
      omega
    let I_two := Finset.univ.filter (fun i : Fin 6 => (fib i).card = 2)
    have hItwo_ge : 12 - Δ ≤ I_two.card := by
      have hsum2 : ∑ i ∈ Finset.univ \ I_two, ((fib i).card - 1) + ∑ i ∈ I_two, ((fib i).card - 1) = Δ := by
        rw [sum_sdiff (subset_univ I_two), ← hI2_eq]; exact hI2_sum
      have h1 : 2 * (6 - I_two.card) ≤ ∑ i ∈ Finset.univ \ I_two, ((fib i).card - 1) := by
        calc 2 * (6 - I_two.card) = ∑ _i ∈ Finset.univ \ I_two, 2 := by
              rw [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, Nat.mul_comm]
          _ ≤ _ := sum_le_sum fun i hi => by
              have hne : (fib i).card ≠ 2 := fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i, h⟩)
              have hiI2 : i ∈ I2 := hI2_eq.symm ▸ mem_univ i
              have h2 : 2 ≤ (fib i).card := by simpa [I2] using hiI2
              omega
      have h2 : ∑ i ∈ I_two, ((fib i).card - 1) = I_two.card := by
        calc _ = ∑ _i ∈ I_two, 1 := sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
          _ = I_two.card := by simp
      omega
    have hItwo_ne : I_two.Nonempty := card_pos.mp (by omega)
    by_cases hex_nz : ∃ i₀ ∈ I_two, ∃ r₀ ∈ fib i₀, ¬ G.Adj z r₀
    · obtain ⟨i₀, hi₀_2, r₀, hr₀_fib, hr₀_nz⟩ := hex_nz
      have hi₀I2 : i₀ ∈ I2 := hI2_eq ▸ mem_univ i₀
      have hfi₀_2 : (fib i₀).card = 2 := (mem_filter.mp hi₀_2).2
      have hA0_eq : G.neighborFinset r₀ ∩ S = S := by
        refine eq_of_subset_of_card_le inter_subset_right ?_
        have h1 := hR_miss_fib_nz i₀ hi₀I2 r₀ hr₀_fib hr₀_nz
        have h2 := card_le_card (inter_subset_right : G.neighborFinset r₀ ∩ S ⊆ S)
        rw [card_sdiff, hfi₀_2] at h1; omega
      have hsum_lt : ∑ v ∈ R, ((S \ G.neighborFinset v).powersetCard 2).card < (Δ - 3) * (S.powersetCard 2).card := by
        rw [card_powersetCard, hScard, show Nat.choose 5 2 = 10 by decide]
        have h1 : ∀ v ∈ R, ((S \ G.neighborFinset v).powersetCard 2).card ≤
            (if v ∈ R ∩ G.neighborFinset z then 2 else 0) +
            ∑ i ∈ I2, if v ∈ fib i then Nat.choose ((fib i).card - 2) 2 else 0 := fun v hv => by
          obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
          have hfi2 : 2 ≤ (fib i).card := (mem_filter.mp hi).2
          have hfi4 := hfib_le4 i
          have hsingle : (∑ j ∈ I2, if v ∈ fib j then Nat.choose ((fib j).card - 2) 2 else 0) =
              Nat.choose ((fib i).card - 2) 2 := by
            rw [sum_eq_single i]
            · rw [if_pos hvi]
            · intro j _ hji; rw [if_neg fun hvj => (Finset.disjoint_left.mp (hfib_disj (mem_univ i) (mem_univ j) hji.symm)) hvi hvj]
            · intro hni; exact absurd hi hni
          rw [hsingle, card_powersetCard]
          by_cases hvz : G.Adj z v
          · rw [if_pos (mem_inter.mpr ⟨hv, (G.mem_neighborFinset z v).mpr hvz⟩)]
            have hm := hR_miss_fib i hi v hvi
            have hch := Nat.choose_le_choose 2 (show (S \ G.neighborFinset v).card ≤ ((fib i).card - 2) + 1 by omega)
            have hstep : Nat.choose (((fib i).card - 2) + 1) 2 ≤ Nat.choose ((fib i).card - 2) 2 + 2 := by
              have : (fib i).card - 2 ≤ 2 := by omega
              interval_cases ((fib i).card - 2) <;> decide
            omega
          · rw [if_neg fun h => hvz ((G.mem_neighborFinset z v).mp (mem_inter.mp h).2), Nat.zero_add]
            exact Nat.choose_le_choose 2 (hR_miss_fib_nz i hi v hvi hvz)
        have hRz_5 : (R ∩ G.neighborFinset z).card ≤ 5 := by
          have h1 := card_le_card (inter_subset_right : R ∩ G.neighborFinset z ⊆ G.neighborFinset z)
          rw [G.card_neighborFinset_eq_degree] at h1; omega
        have hconv : ∀ p, 1 ≤ p → p ≤ 3 → (p + 1) * Nat.choose (p - 1) 2 ≤ 6 * (p - 1) := fun p hp1 hp3 => by
          interval_cases p <;> decide
        have hfib_part : ∑ i ∈ I2, ∑ v ∈ R, (if v ∈ fib i then Nat.choose ((fib i).card - 2) 2 else 0) ≤ 6 * (Δ - 6) := by
          have hsum_m2 : ∑ i ∈ I2, ((fib i).card - 2) = Δ - 6 := by
            have hadd : ∑ i ∈ I2, ((fib i).card - 2 + 1) = ∑ i ∈ I2, ((fib i).card - 1) :=
              sum_congr rfl fun i hi => by have := (mem_filter.mp hi).2; omega
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, hI2_6] at hadd; omega
          calc _ = ∑ i ∈ I2, (fib i).card * Nat.choose ((fib i).card - 2) 2 := sum_congr rfl fun i hi => by
                rw [← sum_filter, show R.filter (fun v => v ∈ fib i) = fib i from by
                  ext v; simp only [mem_filter, and_iff_right_iff_imp]; intro hv; exact mem_biUnion.mpr ⟨i, hi, hv⟩,
                  sum_const, smul_eq_mul]
            _ ≤ ∑ i ∈ I2, 6 * ((fib i).card - 2) := sum_le_sum fun i hi => by
                have hfi2 : 2 ≤ (fib i).card := (mem_filter.mp hi).2
                have hfi4 := hfib_le4 i
                have heq1 : (fib i).card = ((fib i).card - 1) + 1 := by omega
                have heq2 : (fib i).card - 2 = ((fib i).card - 1) - 1 := by omega
                rw [heq2, heq1]; exact hconv ((fib i).card - 1) (by omega) (by omega)
            _ = 6 * ∑ i ∈ I2, ((fib i).card - 2) := by rw [← mul_sum]
            _ = 6 * (Δ - 6) := by rw [hsum_m2]
        have hz_part : (∑ v ∈ R, if v ∈ R ∩ G.neighborFinset z then 2 else 0) ≤ 10 := by
          rw [← sum_filter, show R.filter (fun v => v ∈ R ∩ G.neighborFinset z) = R ∩ G.neighborFinset z from by
            ext v; simp [mem_filter, mem_inter], sum_const, smul_eq_mul]; omega
        calc ∑ v ∈ R, ((S \ G.neighborFinset v).powersetCard 2).card
            ≤ ∑ v ∈ R, ((if v ∈ R ∩ G.neighborFinset z then 2 else 0) +
                ∑ i ∈ I2, if v ∈ fib i then Nat.choose ((fib i).card - 2) 2 else 0) := sum_le_sum h1
          _ = (∑ v ∈ R, if v ∈ R ∩ G.neighborFinset z then 2 else 0) +
                ∑ i ∈ I2, ∑ v ∈ R, (if v ∈ fib i then Nat.choose ((fib i).card - 2) 2 else 0) := by
              rw [sum_add_distrib, sum_comm]
          _ ≤ 10 + 6 * (Δ - 6) := Nat.add_le_add hz_part hfib_part
          _ < (Δ - 3) * 10 := by omega
      obtain ⟨U, hUmem, hUm⟩ := exists_lt_miss_powersetCard_s6 G S R 2 (Δ - 3) hsum_lt
      obtain ⟨hUS, hU2⟩ := mem_powersetCard.mp hUmem
      let D := insert r₀ U
      have hD_card : D.card ≤ 3 := (card_insert_le r₀ U).trans (by omega)
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_star G r₀ U fun u hu => (G.mem_neighborFinset r₀ u).mp (mem_inter.mp (hA0_eq.symm ▸ hUS hu)).1
      let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
      let Rmiss := R.filter (fun v => ∀ u ∈ U, ¬ G.Adj u v)
      have hUncov_sub : Uncov ⊆ insert z Rmiss := fun v hv => by
        have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
        rcases hpart v with rfl | hvS | hvW1 | hvR
        · exact mem_insert_self _ _
        · exact absurd ((G.mem_neighborFinset r₀ v).mp (mem_inter.mp (hA0_eq.symm ▸ hvS)).1) (hvno r₀ (mem_insert_self _ _))
        · rw [hW1_empty] at hvW1; exact absurd hvW1 (notMem_empty v)
        · exact mem_insert_of_mem (mem_filter.mpr ⟨hvR, fun u hu => hvno u (mem_insert_of_mem hu)⟩)
      have hUncov_le : Uncov.card ≤ Δ - 3 := by
        have hsub := card_le_card hUncov_sub
        have hins := card_insert_le z Rmiss
        have hUm' : Rmiss.card < Δ - 3 := by simpa [Rmiss] using hUm
        omega
      have habs := cds_absorption G hConn D ⟨r₀, mem_insert_self _ _⟩ hD_conn
      have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by omega
      have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
      push_cast at h12r; linarith
    · push Not at hex_nz
      have hsub_z : I_two.biUnion fib ⊆ G.neighborFinset z := fun w hw => by
        obtain ⟨i, hi, hwi⟩ := mem_biUnion.mp hw
        exact (G.mem_neighborFinset z w).mpr (hex_nz i hi w hwi)
      set_option maxHeartbeats 2000000 in
      have hcard_two : (I_two.biUnion fib).card = 2 * I_two.card := by
        rw [card_biUnion (hfib_disj.subset (subset_univ _))]
        calc _ = ∑ _i ∈ I_two, 2 := sum_congr rfl fun i hi => (mem_filter.mp hi).2
          _ = 2 * I_two.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      set_option maxHeartbeats 2000000 in
      have hle_z : 2 * I_two.card ≤ G.degree z := by
        have h := card_le_card hsub_z
        rw [hcard_two, G.card_neighborFinset_eq_degree] at h
        exact h
      set_option maxHeartbeats 1600000 in
      have hΔ8 : Δ = 8 := by omega
      set_option maxHeartbeats 1600000 in
      have hItwo_2 : I_two.card = 2 := by omega
      have hfib_le3 : ∀ i : Fin 6, (fib i).card = 2 ∨ (fib i).card = 3 := fun i => by
        have hsum_sdiff : ∑ j ∈ Finset.univ \ I_two, ((fib j).card - 1) = 6 := by
          have h1 : ∑ j ∈ Finset.univ \ I_two, ((fib j).card - 1) + ∑ j ∈ I_two, ((fib j).card - 1) = 8 := by
            have hsum_univ : ∑ j ∈ Finset.univ, ((fib j).card - 1) = Δ := by
              rw [← hI2_eq]; exact hI2_sum
            have hsplit : (∑ j ∈ Finset.univ \ I_two, ((fib j).card - 1)) +
                (∑ j ∈ I_two, ((fib j).card - 1)) = ∑ j ∈ Finset.univ, ((fib j).card - 1) :=
              sum_sdiff (subset_univ I_two)
            rw [← hsplit] at hsum_univ
            omega
          have h2 : ∑ j ∈ I_two, ((fib j).card - 1) = 2 := by
            calc _ = ∑ _j ∈ I_two, 1 := sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
              _ = 2 := by rw [sum_const, smul_eq_mul, hItwo_2]
          omega
        by_cases hi2 : i ∈ I_two; exact Or.inl (mem_filter.mp hi2).2
        right
        have hisd : i ∈ Finset.univ \ I_two := mem_sdiff.mpr ⟨mem_univ i, hi2⟩
        have hsplit := add_sum_erase (Finset.univ \ I_two) (fun j => (fib j).card - 1) hisd
        have hge3 : 3 ≤ ((Finset.univ \ I_two).erase i).card := by
          rw [card_erase_of_mem hisd, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hItwo_2]
        have hsum_er : 6 ≤ ∑ j ∈ (Finset.univ \ I_two).erase i, ((fib j).card - 1) := by
          calc 6 = 3 * 2 := by decide
            _ ≤ ((Finset.univ \ I_two).erase i).card * 2 := Nat.mul_le_mul_right _ hge3
            _ = ∑ _j ∈ (Finset.univ \ I_two).erase i, 2 := by rw [sum_const, smul_eq_mul]
            _ ≤ ∑ j ∈ (Finset.univ \ I_two).erase i, ((fib j).card - 1) := sum_le_sum fun j hj => by
                have hj' := mem_of_mem_erase hj
                have hj_ne : (fib j).card ≠ 2 := fun h => (mem_sdiff.mp hj').2 (mem_filter.mpr ⟨mem_univ j, h⟩)
                have hjI2 : j ∈ I2 := by simpa [hI2_eq] using (mem_univ j : j ∈ Finset.univ)
                have h2 : 2 ≤ (fib j).card := (mem_filter.mp hjI2).2
                omega
        have hne2 : (fib i).card ≠ 2 := fun h => hi2 (mem_filter.mpr ⟨mem_univ i, h⟩)
        have hiI2 : i ∈ I2 := by simpa [hI2_eq] using (mem_univ i : i ∈ Finset.univ)
        have h2 : 2 ≤ (fib i).card := (mem_filter.mp hiI2).2
        have hle4 : (fib i).card ≤ 4 := hfib_le4 i
        omega
      obtain ⟨i₀, hi₀_2⟩ := hItwo_ne
      obtain ⟨r₀, hr₀_fib⟩ := card_pos.mp (by rw [(mem_filter.mp hi₀_2).2]; omega : 0 < (fib i₀).card)
      have hzr₀ : G.Adj z r₀ := hex_nz i₀ hi₀_2 r₀ hr₀_fib
      let A₀ := G.neighborFinset r₀ ∩ S
      have hA₀_ge4 : 4 ≤ A₀.card := by
        have := hR_miss_fib i₀ (hI2_eq ▸ mem_univ i₀) r₀ hr₀_fib
        have h2 := card_le_card (inter_subset_right : A₀ ⊆ S)
        rw [(mem_filter.mp hi₀_2).2, card_sdiff] at this; omega
      have hsum_lt : ∑ v ∈ R, ((A₀ \ G.neighborFinset v).powersetCard 2).card < 5 * (A₀.powersetCard 2).card := by
        rw [card_powersetCard]
        have hch4 : 6 ≤ Nat.choose A₀.card 2 := by
          have hle : Nat.choose 4 2 ≤ Nat.choose A₀.card 2 := Nat.choose_le_choose 2 hA₀_ge4
          have h6 : Nat.choose 4 2 = 6 := by decide
          rw [← h6]; exact hle
        have hbound_v : ∀ v ∈ R, ((A₀ \ G.neighborFinset v).powersetCard 2).card ≤ 1 := fun v hv => by
          obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
          obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hvi).2
          have hsub : G.neighborFinset v ⊆ ((fib i).erase v) ∪ insert z ((S \ A₀) ∪ (G.neighborFinset v ∩ A₀)) := fun t ht => by
            have hvt := (G.mem_neighborFinset v t).mp ht
            by_cases htz : t = z; exact mem_union_right _ (htz ▸ mem_insert_self _ _)
            by_cases htS : t ∈ S
            · by_cases htA : t ∈ A₀; exact mem_union_right _ (mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨ht, htA⟩)))
              exact mem_union_right _ (mem_insert_of_mem (mem_union_left _ (mem_sdiff.mpr ⟨htS, htA⟩)))
            exact mem_union_left _ (mem_erase.mpr ⟨hvt.ne.symm, mem_filter.mpr ⟨mem_univ t, ⟨htz, htS⟩,
              (hno ⟨v, hvz, hvS⟩ ⟨t, htz, htS⟩ hvt).symm.trans hfv⟩⟩)
          have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
          have h1 : (G.neighborFinset v).card ≤ ((fib i).erase v).card + 1 + (S \ A₀).card + (G.neighborFinset v ∩ A₀).card := by
            have hA := (card_le_card hsub).trans (card_union_le _ _)
            have hB := Nat.add_le_add_left (card_insert_le z ((S \ A₀) ∪ (G.neighborFinset v ∩ A₀))) ((fib i).erase v).card
            have hC := Nat.add_le_add_left (Nat.add_le_add_left (card_union_le (S \ A₀) (G.neighborFinset v ∩ A₀)) 1) ((fib i).erase v).card
            omega
          have hSA0 : (S \ A₀).card = 5 - A₀.card := by
            rw [card_sdiff, inter_eq_left.mpr inter_subset_right]; omega
          have hAdiff : (A₀ \ G.neighborFinset v).card = A₀.card - (G.neighborFinset v ∩ A₀).card := by
            rw [card_sdiff]
          have hleA : (G.neighborFinset v ∩ A₀).card ≤ A₀.card := card_le_card inter_subset_right
          have hfi3 : (fib i).card ≤ 3 := by rcases hfib_le3 i with h | h <;> omega
          rw [card_erase_of_mem hvi] at h1
          have hmiss2 : (A₀ \ G.neighborFinset v).card ≤ 2 := by omega
          rw [card_powersetCard]
          exact (Nat.choose_le_choose 2 hmiss2).trans (by decide)
        calc ∑ v ∈ R, ((A₀ \ G.neighborFinset v).powersetCard 2).card ≤ ∑ _v ∈ R, 1 := sum_le_sum hbound_v
          _ = R.card := by simp
          _ = 14 := by omega
          _ < 5 * 6 := by decide
          _ ≤ 5 * Nat.choose A₀.card 2 := Nat.mul_le_mul_left _ hch4
      obtain ⟨U, hUmem, hUm⟩ := exists_lt_miss_powersetCard_s6 G A₀ R 2 5 hsum_lt
      obtain ⟨hUA, hU2⟩ := mem_powersetCard.mp hUmem
      let D := insert r₀ U
      have hD_card : D.card ≤ 3 := (card_insert_le r₀ U).trans (by omega)
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_star G r₀ U fun u hu => (G.mem_neighborFinset r₀ u).mp (mem_inter.mp (hUA hu)).1
      let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
      let Rmiss := R.filter (fun v => ∀ u ∈ U, ¬ G.Adj u v)
      have hUncov_sub : Uncov ⊆ (S \ A₀) ∪ Rmiss := fun v hv => by
        have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
        rcases hpart v with rfl | hvS | hvW1 | hvR
        · exact absurd hzr₀.symm (hvno r₀ (mem_insert_self _ _))
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hvS, fun h => hvno r₀ (mem_insert_self _ _) ((G.mem_neighborFinset r₀ v).mp (mem_inter.mp h).1)⟩)
        · rw [hW1_empty] at hvW1; exact absurd hvW1 (notMem_empty v)
        · exact mem_union_right _ (mem_filter.mpr ⟨hvR, fun u hu => hvno u (mem_insert_of_mem hu)⟩)
      have hSA0 : (S \ A₀).card ≤ 1 := by
        rw [card_sdiff, inter_eq_left.mpr inter_subset_right]; omega
      have hUncov_le : Uncov.card ≤ 5 := (card_le_card hUncov_sub).trans ((card_union_le _ _).trans (by omega))
      have habs := cds_absorption G hConn D ⟨r₀, mem_insert_self _ _⟩ hD_conn
      have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by omega
      have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
      push_cast at h12r; linarith

