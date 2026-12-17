import WOWII190.R38_S4_K1_NotUZ7

/-!
# \R38_S4_K1_NotUZ8.lean\ — a counterexample to \K9Structure\

\K9Structure\ (defined in \R38_S4_K1_NotUZ7.lean\) is **false**: the graph
\cone9\ = two cliques \K_5\ sharing the cut vertex \4\ (the cone over
\K_4 \\sqcup K_4\) satisfies all its hypotheses with \A = {4}\, but has no
\4\-set \C0\ containing \A\ and complete to its complement: every \c \\ne 4\
has degree \4 < 5 = 9 - 4\.

The cut vertex \4\ is not an endpoint of any Hamiltonian path (\cone9_no_end\),
and \H.degree x = 3\ is vacuous, so \A = {4}\ is kernel-admissible.

0 sorry, no custom axioms, no \
ative_decide\.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

universe u

/-! ### The counterexample graph: two \K_5\'s sharing a cut vertex -/

/-- Adjacency of \cone9\: cliques \{0,1,2,3,4}\ and \{4,5,6,7,8}\. -/
def coneAdj (a b : Fin 9) : Prop :=
  a ≠ b ∧ (a.1 = 4 ∨ b.1 = 4 ∨ (a.1 < 4 ∧ b.1 < 4) ∨ (5 ≤ a.1 ∧ 5 ≤ b.1))

/-- Two \K_5\'s sharing the cut vertex \4\. -/
def cone9 : SimpleGraph (Fin 9) where
  Adj := coneAdj
  symm := ⟨fun a b h => ⟨h.1.symm, by
    rcases h.2 with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

lemma cone9_adj_iff (a b : Fin 9) :
    cone9.Adj a b ↔
      a ≠ b ∧ (a.1 = 4 ∨ b.1 = 4 ∨ (a.1 < 4 ∧ b.1 < 4) ∨ (5 ≤ a.1 ∧ 5 ≤ b.1)) :=
  Iff.rfl

lemma cone9_mem_neigh (x z : Fin 9) :
    z ∈ cone9.neighborFinset x ↔ cone9.Adj x z :=
  cone9.mem_neighborFinset x z

/-- Neighbour set of a vertex \< 4\ in \cone9\. -/
lemma cone9_neigh_of_lt (x : Fin 9) (hx : x.1 < 4) :
    cone9.neighborFinset x =
      (insert (4 : Fin 9) (Finset.univ.filter (fun z : Fin 9 => z.1 < 4))).erase x := by
  ext z
  rw [cone9_mem_neigh x z, cone9_adj_iff x z]
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, h1 | h2 | h3 | h4⟩
    · omega
    · exact ⟨fun h => hne h.symm, Or.inl (Fin.ext h2)⟩
    · exact ⟨fun h => hne h.symm, Or.inr h3.2⟩
    · omega
  · rintro ⟨hne, h1 | h2⟩
    · exact ⟨fun h => hne h.symm, Or.inr (Or.inl (congrArg Fin.val h1))⟩
    · exact ⟨fun h => hne h.symm, Or.inr (Or.inr (Or.inl ⟨hx, h2⟩))⟩

/-- Neighbour set of a vertex \\\ge 5\ in \cone9\. -/
lemma cone9_neigh_of_ge (x : Fin 9) (hx : 5 ≤ x.1) :
    cone9.neighborFinset x =
      (insert (4 : Fin 9) (Finset.univ.filter (fun z : Fin 9 => 5 ≤ z.1))).erase x := by
  ext z
  rw [cone9_mem_neigh x z, cone9_adj_iff x z]
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, h1 | h2 | h3 | h4⟩
    · omega
    · exact ⟨fun h => hne h.symm, Or.inl (Fin.ext h2)⟩
    · omega
    · exact ⟨fun h => hne h.symm, Or.inr h4.2⟩
  · rintro ⟨hne, h1 | h2⟩
    · exact ⟨fun h => hne h.symm, Or.inr (Or.inl (congrArg Fin.val h1))⟩
    · exact ⟨fun h => hne h.symm, Or.inr (Or.inr (Or.inr ⟨hx, h2⟩))⟩

lemma cone9_deg_of_ne4 (x : Fin 9) (hx : x ≠ 4) : cone9.degree x = 4 := by
  rw [← cone9.card_neighborFinset_eq_degree]
  have hxval : x.1 ≠ 4 := fun h => hx (Fin.ext h)
  rcases Nat.lt_or_ge x.1 4 with hlt | hge
  · rw [cone9_neigh_of_lt x hlt]
    have hmem : x ∈ insert (4 : Fin 9) (Finset.univ.filter (fun z : Fin 9 => z.1 < 4)) := by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr hlt
    rw [Finset.card_erase_of_mem hmem]
    have hc : (insert (4 : Fin 9) (Finset.univ.filter (fun z : Fin 9 => z.1 < 4))).card = 5 := by
      decide
    omega
  · have h5 : 5 ≤ x.1 := by omega
    rw [cone9_neigh_of_ge x h5]
    have hmem : x ∈ insert (4 : Fin 9) (Finset.univ.filter (fun z : Fin 9 => 5 ≤ z.1)) := by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr h5
    rw [Finset.card_erase_of_mem hmem]
    have hc : (insert (4 : Fin 9) (Finset.univ.filter (fun z : Fin 9 => 5 ≤ z.1))).card = 5 := by
      decide
    omega

lemma cone9_deg4 : cone9.degree (4 : Fin 9) = 8 := by
  rw [← cone9.card_neighborFinset_eq_degree]
  have hne : cone9.neighborFinset (4 : Fin 9) = Finset.univ.erase (4 : Fin 9) := by
    ext z
    rw [cone9_mem_neigh (4 : Fin 9) z, cone9_adj_iff (4 : Fin 9) z, Finset.mem_erase]
    constructor
    · rintro ⟨hne, _⟩; exact ⟨fun h => hne h.symm, Finset.mem_univ _⟩
    · rintro ⟨hne, -⟩; exact ⟨hne.symm, Or.inl rfl⟩
  rw [hne, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  decide

lemma cone9_conn : cone9.Connected := by
  refine SimpleGraph.Connected.mk fun u v => ?_
  by_cases hu : u = (4 : Fin 9)
  · subst hu
    by_cases hv : v = (4 : Fin 9)
    · subst hv; exact SimpleGraph.Reachable.refl _
    · have hadj : cone9.Adj (4 : Fin 9) v := ⟨fun h => hv h.symm, Or.inl rfl⟩
      exact hadj.reachable
  · by_cases hv : v = (4 : Fin 9)
    · subst hv
      have hadj : cone9.Adj u (4 : Fin 9) := ⟨hu, Or.inr (Or.inl rfl)⟩
      exact hadj.reachable
    · have h1 : cone9.Adj u (4 : Fin 9) := ⟨hu, Or.inr (Or.inl rfl)⟩
      have h2 : cone9.Adj (4 : Fin 9) v := ⟨fun h => hv h.symm, Or.inl rfl⟩
      exact h1.reachable.trans h2.reachable

/-! ### No Hamilton path of \cone9\ ends at the cut vertex -/

/-- Adjacent non-cut vertices of \cone9\ lie on the same side of \4\. -/
lemma cone9_side_of_adj {a b : Fin 9} (hab : cone9.Adj a b) (ha : a ≠ 4) (hb : b ≠ 4) :
    (a.1 < 4 ↔ b.1 < 4) := by
  rw [cone9_adj_iff] at hab
  have ha4 : a.1 ≠ 4 := fun h => ha (Fin.ext h)
  have hb4 : b.1 ≠ 4 := fun h => hb (Fin.ext h)
  rcases hab.2 with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · omega
  · omega
  · exact ⟨fun _ => h2, fun _ => h1⟩
  · omega

/-- Along an 8-term path of non-cut vertices, the side of \4\ is constant. -/
lemma cone9_side_const (g : Fin 8 → Fin 9) (hno4 : ∀ i, g i ≠ (4 : Fin 9))
    (hadj : ∀ i : Fin 7, cone9.Adj (g i.castSucc) (g i.succ)) :
    ∀ i : Fin 8, ((g i).1 < 4 ↔ (g 0).1 < 4) := by
  have hnat : ∀ k : ℕ, (hk : k < 8) → ((g ⟨k, hk⟩).1 < 4 ↔ (g 0).1 < 4) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : (⟨0, hk⟩ : Fin 8) = 0 := Fin.ext rfl
      rw [h0]
    | succ k ih =>
      intro hk
      have hk7 : k < 7 := by omega
      have hk8 : k < 8 := by omega
      have hprev := ih hk8
      have had := cone9_side_of_adj (hadj ⟨k, hk7⟩) (hno4 (⟨k, hk7⟩ : Fin 7).castSucc)
        (hno4 (⟨k, hk7⟩ : Fin 7).succ)
      have hcast : (⟨k, hk7⟩ : Fin 7).castSucc = (⟨k, hk8⟩ : Fin 8) := by
        apply Fin.ext; rfl
      have hsucc : (⟨k, hk7⟩ : Fin 7).succ = (⟨k + 1, hk⟩ : Fin 8) := by
        apply Fin.ext; rfl
      rw [hcast, hsucc] at had
      exact had.symm.trans hprev
  intro i
  exact hnat i.1 i.2

/-- Counting: 8 distinct non-cut vertices on one side of 4 is impossible
(each side holds only 4 vertices). -/
lemma cone9_side_count (g : Fin 8 → Fin 9) (hinj : Function.Injective g)
    (hno4 : ∀ i, g i ≠ (4 : Fin 9))
    (hside : ∀ i : Fin 8, ((g i).1 < 4 ↔ (g 0).1 < 4)) : False := by
  rcases Nat.lt_or_ge (g 0).1 4 with hlt0 | hge0
  · let S : Finset (Fin 9) := Finset.univ.filter (fun z : Fin 9 => z.1 < 4)
    have hScard : S.card = 4 := by decide
    have hmem : ∀ i : Fin 8, g i ∈ S := fun i => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hside i).mpr hlt0
    have hinj' : Function.Injective (fun i : Fin 8 => (⟨g i, hmem i⟩ : S)) := by
      intro a b h
      exact hinj (congrArg Subtype.val h)
    have h1 := Fintype.card_le_of_injective _ hinj'
    rw [Fintype.card_fin, Fintype.card_coe, hScard] at h1
    omega
  · let S : Finset (Fin 9) := Finset.univ.filter (fun z : Fin 9 => 5 ≤ z.1)
    have hScard : S.card = 4 := by decide
    have hmem : ∀ i : Fin 8, g i ∈ S := fun i => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hnot : ¬ (g i).1 < 4 := fun h => by have h0 := (hside i).mp h; omega
      have hne : (g i).1 ≠ 4 := fun h => hno4 i (Fin.ext h)
      omega
    have hinj' : Function.Injective (fun i : Fin 8 => (⟨g i, hmem i⟩ : S)) := by
      intro a b h
      exact hinj (congrArg Subtype.val h)
    have h1 := Fintype.card_le_of_injective _ hinj'
    rw [Fintype.card_fin, Fintype.card_coe, hScard] at h1
    omega

/-- The cut vertex is not an endpoint of any Hamiltonian path of \cone9\. -/
lemma cone9_no_end (Q : PathVec cone9 8) :
    Q.f 0 ≠ (4 : Fin 9) ∧ Q.f (Fin.last 8) ≠ (4 : Fin 9) := by
  constructor
  · intro h0
    let g : Fin 8 → Fin 9 := fun i => Q.f i.succ
    have hginj : Function.Injective g := by
      intro a b hab
      have h := Q.inj hab
      have hv := congrArg Fin.val h
      simp only [Fin.val_succ] at hv
      exact Fin.ext (by omega)
    have hno4 : ∀ i : Fin 8, g i ≠ (4 : Fin 9) := by
      intro i he
      have h1 : Q.f i.succ = Q.f 0 := he.trans h0.symm
      have h2 := Q.inj h1
      have hv := congrArg Fin.val h2
      simp only [Fin.val_succ, Fin.val_zero] at hv
      omega
    have hadj : ∀ i : Fin 7, cone9.Adj (g i.castSucc) (g i.succ) := by
      intro i
      have hq := Q.adj (⟨i.1 + 1, by omega⟩ : Fin 8)
      have h1 : g i.castSucc = Q.f (⟨i.1 + 1, by omega⟩ : Fin 8).castSucc := by
        have hix : (i.castSucc : Fin 8).succ = (⟨i.1 + 1, by omega⟩ : Fin 8).castSucc := by
          apply Fin.ext; simp
        show Q.f ((i.castSucc : Fin 8).succ) = Q.f ((⟨i.1 + 1, by omega⟩ : Fin 8).castSucc)
        rw [hix]
      have h2 : g i.succ = Q.f (⟨i.1 + 1, by omega⟩ : Fin 8).succ := by
        have hix : (i.succ : Fin 8).succ = (⟨i.1 + 1, by omega⟩ : Fin 8).succ := by
          apply Fin.ext; simp
        show Q.f ((i.succ : Fin 8).succ) = Q.f ((⟨i.1 + 1, by omega⟩ : Fin 8).succ)
        rw [hix]
      rw [h1, h2]
      exact hq
    exact cone9_side_count g hginj hno4 (cone9_side_const g hno4 hadj)
  · intro h8
    let g : Fin 8 → Fin 9 := fun i => Q.f i.castSucc
    have hginj : Function.Injective g := by
      intro a b hab
      have h := Q.inj hab
      have hv := congrArg Fin.val h
      simp only [Fin.val_castSucc] at hv
      exact Fin.ext hv
    have hno4 : ∀ i : Fin 8, g i ≠ (4 : Fin 9) := by
      intro i he
      have h1 : Q.f i.castSucc = Q.f (Fin.last 8) := by
        rw [show Q.f i.castSucc = (4 : Fin 9) from he, h8]
      have h2 := Q.inj h1
      have hv := congrArg Fin.val h2
      simp only [Fin.val_castSucc, Fin.last] at hv
      omega
    have hadj : ∀ i : Fin 7, cone9.Adj (g i.castSucc) (g i.succ) := by
      intro i
      have hq := Q.adj (⟨i.1, by omega⟩ : Fin 8)
      have h1 : g i.castSucc = Q.f (⟨i.1, by omega⟩ : Fin 8).castSucc := by
        have hix : (i.castSucc : Fin 8).castSucc = (⟨i.1, by omega⟩ : Fin 8).castSucc := by
          apply Fin.ext; simp
        show Q.f ((i.castSucc : Fin 8).castSucc) = Q.f ((⟨i.1, by omega⟩ : Fin 8).castSucc)
        rw [hix]
      have h2 : g i.succ = Q.f (⟨i.1, by omega⟩ : Fin 8).succ := by
        have hix : (i.succ : Fin 8).castSucc = (⟨i.1, by omega⟩ : Fin 8).succ := by
          apply Fin.ext; simp
        show Q.f ((i.succ : Fin 8).castSucc) = Q.f ((⟨i.1, by omega⟩ : Fin 8).succ)
        rw [hix]
      rw [h1, h2]
      exact hq
    exact cone9_side_count g hginj hno4 (cone9_side_const g hno4 hadj)

theorem not_K9Structure : ¬ K9Structure.{0} := by
  intro hstruct
  have hcard : Fintype.card (Fin 9) = 9 := by simp
  have hmin : ∀ x : Fin 9, 3 ≤ cone9.degree x := by
    intro x
    by_cases hx : x = 4
    · subst hx; rw [cone9_deg4]; omega
    · rw [cone9_deg_of_ne4 x hx]; omega
  have hAne : ({4} : Finset (Fin 9)).Nonempty := ⟨4, by simp⟩
  have hA3 : ∀ x : Fin 9, cone9.degree x = 3 → x ∈ ({4} : Finset (Fin 9)) := by
    intro x hx
    by_cases hx4 : x = 4
    · subst hx4; exact Finset.mem_singleton_self 4
    · rw [cone9_deg_of_ne4 x hx4] at hx; omega
  have hnoend : ∀ Q : PathVec cone9 8,
      Q.f 0 ∉ ({4} : Finset (Fin 9)) ∧ Q.f (Fin.last 8) ∉ ({4} : Finset (Fin 9)) := by
    intro Q
    obtain ⟨h0, h8⟩ := cone9_no_end Q
    exact ⟨by simpa using h0, by simpa using h8⟩
  obtain ⟨C0, hC0card, hAC0, hcross⟩ :=
    hstruct cone9 hcard cone9_conn hmin {4} hAne hA3 hnoend
  -- some \c ∈ C0\ differs from \4\
  have hex : ∃ c ∈ C0, c ≠ (4 : Fin 9) := by
    by_contra hall
    push Not at hall
    have hsub : C0 ⊆ ({4} : Finset (Fin 9)) := fun c hc => by
      have := hall c hc
      simpa [this]
    have hle := Finset.card_le_card hsub
    rw [hC0card, Finset.card_singleton] at hle
    omega
  obtain ⟨c, hcC0, hc4⟩ := hex
  -- \c\ dominates the \5\ vertices outside \C0\, but has degree \4\
  have hsub : (Finset.univ \ C0 : Finset (Fin 9)) ⊆ cone9.neighborFinset c := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    rw [cone9_mem_neigh c x, cone9_adj_iff c x]
    exact ⟨fun h => hx.2 (h ▸ hcC0), (hcross c hcC0 x hx.2).2⟩
  have h1 := Finset.card_le_card hsub
  have hcardU : (Finset.univ \ C0 : Finset (Fin 9)).card = 9 - C0.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    rfl
  have hdeg := cone9_deg_of_ne4 c hc4
  rw [← cone9.card_neighborFinset_eq_degree] at hdeg
  omega

#print axioms WOWII190.not_K9Structure

end WOWII190
