import WOWII190.R38_S4_K2n16
import WOWII190.Absorption

set_option maxHeartbeats 6000000

/-! `k = 2`, `n = 16`, multiset `(4,4,5)`.

Structure: `D = {z, s₁, s₂} ∪ C` where `C` (≤ 5 vertices) connects `A = {z, s₁, s₂}`
and contains at least one vertex of the size-5 fibre `R`; domination is then automatic. -/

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

/-- Attach the support of a walk to a connected set containing its endpoint. -/
private lemma n16_445_attach_walk (G : SimpleGraph V) {C0 : Finset V} (hC0 : IsConnectedSet G C0)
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

/-- Erasing a repeated vertex from a walk. -/
private lemma walk_drop_loop (G : SimpleGraph V) {x t : V} (p : G.Walk x t) {i j : ℕ}
    (hij : i < j) (hj : j ≤ p.length) (heq : p.getVert i = p.getVert j) :
    ∃ q : G.Walk x t, q.length = i + (p.length - j) := by
  obtain ⟨⟨p1, hp1⟩, _⟩ := walk_split_at G p i (by omega)
  obtain ⟨_, ⟨p2, hp2⟩⟩ := walk_split_at G p j hj
  refine ⟨(p1.copy rfl heq).append p2, ?_⟩
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy, hp1, hp2]

/-- Shortcutting a walk using a chord. -/
private lemma walk_chord_drop (G : SimpleGraph V) {x t : V} (p : G.Walk x t) {i j : ℕ}
    (hij : i < j) (hj : j ≤ p.length) (hadj : G.Adj (p.getVert i) (p.getVert j)) :
    ∃ q : G.Walk x t, q.length = i + 1 + (p.length - j) := by
  obtain ⟨⟨p1, hp1⟩, _⟩ := walk_split_at G p i (by omega)
  obtain ⟨_, ⟨p2, hp2⟩⟩ := walk_split_at G p j hj
  refine ⟨p1.append (SimpleGraph.Walk.cons hadj p2), ?_⟩
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, hp1, hp2]
  omega

/-- **Counting lemma**: any vertex `x ∈ A = {z, s₁, s₂}` has a walk of length `≤ 4`
to a *different* vertex of `A`. -/
private lemma n16_445_walk_le4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z s1 s2 : V) (hzs1 : z ≠ s1) (hzs2 : z ≠ s2) (hs12 : s1 ≠ s2)
    (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (ia ib ic : Fin 3) (h1 : ia ≠ ib) (h2 : ia ≠ ic) (h3 : ib ≠ ic)
    (hP4 : (delZ_s4_cutFiber z S f ia).card = 4)
    (hQ4 : (delZ_s4_cutFiber z S f ib).card = 4)
    (hR5 : (delZ_s4_cutFiber z S f ic).card = 5)
    (hcoverV : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ delZ_s4_cutFiber z S f ia ∨
      v ∈ delZ_s4_cutFiber z S f ib ∨ v ∈ delZ_s4_cutFiber z S f ic)
    (x : V) (hx : x = z ∨ x = s1 ∨ x = s2) :
    ∃ t : V, (t = z ∨ t = s1 ∨ t = s2) ∧ t ≠ x ∧ ∃ w : G.Walk x t, w.length ≤ 4 := by
  classical
  -- some other element of A
  have hexA : ∃ t : V, (t = z ∨ t = s1 ∨ t = s2) ∧ t ≠ x := by
    rcases hx with rfl | rfl | rfl
    · exact ⟨s1, Or.inr (Or.inl rfl), hzs1.symm⟩
    · exact ⟨z, Or.inl rfl, hzs1⟩
    · exact ⟨z, Or.inl rfl, hzs2⟩
  -- minimal walk from x to A \ {x}
  have hexwalk : ∃ n : ℕ, ∃ t : V, (t = z ∨ t = s1 ∨ t = s2) ∧ t ≠ x ∧
      ∃ w : G.Walk x t, w.length = n := by
    obtain ⟨t0, ht0A, ht0ne⟩ := hexA
    obtain ⟨w0⟩ := hConn x t0
    exact ⟨w0.length, t0, ht0A, ht0ne, w0, rfl⟩
  let n := Nat.find hexwalk
  have hspec : ∃ t : V, (t = z ∨ t = s1 ∨ t = s2) ∧ t ≠ x ∧
      ∃ w : G.Walk x t, w.length = n := Nat.find_spec hexwalk
  obtain ⟨t, htA, htx, p, hp⟩ := hspec
  have hmin : ∀ (u : V), (u = z ∨ u = s1 ∨ u = s2) → u ≠ x → ∀ q : G.Walk x u,
      n ≤ q.length := by
    intro u huA hux q
    have hexq : ∃ t' : V, (t' = z ∨ t' = s1 ∨ t' = s2) ∧ t' ≠ x ∧
        ∃ w' : G.Walk x t', w'.length = q.length := ⟨u, huA, hux, q, rfl⟩
    exact Nat.find_min' hexwalk hexq
  by_contra hneg
  have hshort : ∀ (u : V), (u = z ∨ u = s1 ∨ u = s2) → u ≠ x → ∀ q : G.Walk x u,
      5 ≤ q.length := by
    intro u huA hux q
    by_contra hlt
    push_neg at hlt
    exact hneg ⟨u, huA, hux, q, by omega⟩
  have hlen : p.length = n := hp
  have hn5 : 5 ≤ n := by
    have := hshort t htA htx p
    omega
  -- chord shortcut gives contradiction
  have chord : ∀ (i j : ℕ), i + 1 < j → j ≤ n → G.Adj (p.getVert i) (p.getVert j) → False := by
    intro i j hij hjN hadj
    have hij' : i < j := by omega
    have hj : j ≤ p.length := by omega
    obtain ⟨q, hq⟩ := walk_chord_drop G p hij' hj hadj
    have hqn : q.length = i + 1 + (n - j) := by rw [hq, hlen]
    have := hmin t htA htx q
    omega
  have hA0 : p.getVert 0 = x := p.getVert_zero
  have hclosed : ∀ i : Fin 3, ∀ v ∈ delZ_s4_cutFiber z S f i, ∀ w : V, G.Adj v w →
      w ∈ delZ_s4_cutFiber z S f i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  -- no internal A-vertices
  have hnoA : ∀ i : ℕ, 1 ≤ i → i ≤ n - 1 → ¬ (p.getVert i = z ∨ p.getVert i = s1 ∨
      p.getVert i = s2) := by
    intro i hi1 hi2 hmem
    by_cases hix : p.getVert i = x
    · obtain ⟨_, ⟨p2, hp2⟩⟩ := walk_split_at G p i (by omega)
      have hp2' : p2.length = n - i := hp2.trans (by rw [hlen])
      have hq2len : (p2.copy hix rfl).length = p2.length :=
        SimpleGraph.Walk.length_copy ..
      have := hmin t htA htx (p2.copy hix rfl)
      omega
    · obtain ⟨⟨p1, hp1⟩, _⟩ := walk_split_at G p i (by omega)
      have hne : p.getVert i ≠ x := hix
      exact absurd (hmin (p.getVert i) hmem hne p1) (by omega)
  -- no repeats
  have hdist : ∀ i j : ℕ, i < j → j ≤ n → p.getVert i ≠ p.getVert j := by
    intro i j hij hjN heq
    obtain ⟨q, hq⟩ := walk_drop_loop G p hij (by omega) heq
    have hqn : q.length = i + (n - j) := by rw [hq, hlen]
    have := hmin t htA htx q
    omega
  -- v1 is in some fibre
  have hmem1 : p.getVert 1 = z ∨ p.getVert 1 = s1 ∨ p.getVert 1 = s2 ∨
      p.getVert 1 ∈ delZ_s4_cutFiber z S f ia ∨
      p.getVert 1 ∈ delZ_s4_cutFiber z S f ib ∨
      p.getVert 1 ∈ delZ_s4_cutFiber z S f ic := by
    rcases hcoverV (p.getVert 1) with h | h | h | h | h
    · exact Or.inl h
    · rw [hS_eq] at h
      rcases Finset.mem_insert.mp h with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mp h')))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hfiber : ∃ i : Fin 3, p.getVert 1 ∈ delZ_s4_cutFiber z S f i ∧
      (i = ia ∨ i = ib ∨ i = ic) := by
    rcases hmem1 with h | h | h | h | h | h
    · exfalso; exact hnoA 1 (by omega) (by omega) (Or.inl h)
    · exfalso; exact hnoA 1 (by omega) (by omega) (Or.inr (Or.inl h))
    · exfalso; exact hnoA 1 (by omega) (by omega) (Or.inr (Or.inr h))
    · exact ⟨ia, h, Or.inl rfl⟩
    · exact ⟨ib, h, Or.inr (Or.inl rfl)⟩
    · exact ⟨ic, h, Or.inr (Or.inr rfl)⟩
  obtain ⟨fi, hfi1, hfi3⟩ := hfiber
  -- all internal vertices lie in the same fibre
  have hsamefib : ∀ i : ℕ, 1 ≤ i → i ≤ n - 1 →
      p.getVert i ∈ delZ_s4_cutFiber z S f fi := by
    intro i hi1 hi2
    induction i with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simpa using hfi1
      · have hprev : p.getVert k ∈ delZ_s4_cutFiber z S f fi :=
          ih (by omega) (by omega)
        have hadj : G.Adj (p.getVert k) (p.getVert (k + 1)) := by
          have := p.adj_getVert_succ (i := k) (by omega)
          simpa using this
        rcases hclosed fi (p.getVert k) hprev (p.getVert (k + 1)) hadj with h | h | h
        · exact h
        · rw [hS_eq] at h
          rcases Finset.mem_insert.mp h with h' | h'
          · exact absurd (Or.inr (Or.inl h')) (by
              intro hc; exact hnoA (k + 1) hi1 hi2 hc)
          · exact absurd (Or.inr (Or.inr (Finset.mem_singleton.mp h'))) (by
              intro hc; exact hnoA (k + 1) hi1 hi2 hc)
        · exact absurd (Or.inl h) (by intro hc; exact hnoA (k + 1) hi1 hi2 hc)
  -- cardinality: n - 1 ≤ |fibre|
  have hfibcard : n - 1 ≤ (delZ_s4_cutFiber z S f fi).card := by
    let img : Finset V := Finset.univ.image (fun j : Fin (n - 1) => p.getVert (j.1 + 1))
    have himg_sub : img ⊆ delZ_s4_cutFiber z S f fi := by
      intro v hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      exact hsamefib (j.1 + 1) (by omega) (by have := j.2; omega)
    have hcard_img : img.card = n - 1 := by
      dsimp only [img]
      rw [Finset.card_image_of_injOn]
      · rw [Finset.card_univ, Fintype.card_fin]
      · intro a _ b _ hab
        have ha2 : (a : ℕ) + 1 ≤ n - 1 := by have := a.2; omega
        have hb2 : (b : ℕ) + 1 ≤ n - 1 := by have := b.2; omega
        have h : (a : ℕ) + 1 = (b : ℕ) + 1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hdist (a.1 + 1) (b.1 + 1) hlt (by omega) hab
          · exact hdist (b.1 + 1) (a.1 + 1) hgt (by omega) hab.symm
        exact Fin.ext (by omega)
    have := Finset.card_le_card himg_sub
    omega
  -- `v2` has no A-neighbours
  have v2noA : ∀ a : V, (a = z ∨ a = s1 ∨ a = s2) → ¬ G.Adj (p.getVert 2) a := by
    intro a haA hadj2a
    by_cases hax : a = x
    · rw [hax] at hadj2a
      refine chord 0 2 (by omega) (by omega) ?_
      rw [hA0]; exact hadj2a.symm
    · obtain ⟨⟨p1, hp1⟩, _⟩ := walk_split_at G p 2 (by omega)
      let q : G.Walk x a := p1.append (SimpleGraph.Walk.cons hadj2a SimpleGraph.Walk.nil)
      have hqlen : q.length = 3 := by
        dsimp only [q]
        rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, hp1]
        simp
      have := hshort a haA hax q
      omega
  have v2deg : 4 ≤ G.degree (p.getVert 2) :=
    hrest _ (fun h => hnoA 2 (by omega) (by omega) (Or.inl h))
  have v2nb : G.neighborFinset (p.getVert 2) ⊆
      (delZ_s4_cutFiber z S f fi).erase (p.getVert 2) := by
    intro w hw
    have hadj : G.Adj (p.getVert 2) w := (G.mem_neighborFinset _ w).mp hw
    have hmem2 : p.getVert 2 ∈ delZ_s4_cutFiber z S f fi := hsamefib 2 (by omega) (by omega)
    have hwne : w ≠ p.getVert 2 := fun h => G.loopless.irrefl _ (h ▸ hadj)
    rcases hclosed fi (p.getVert 2) hmem2 w hadj with h | h | h
    · exact Finset.mem_erase.mpr ⟨hwne, h⟩
    · rw [hS_eq] at h
      rcases Finset.mem_insert.mp h with h' | h'
      · exact absurd (h' ▸ hadj) (v2noA s1 (Or.inr (Or.inl rfl)))
      · exact absurd (Finset.mem_singleton.mp h' ▸ hadj) (v2noA s2 (Or.inr (Or.inr rfl)))
    · exact absurd (h ▸ hadj) (v2noA z (Or.inl rfl))
  rcases hfi3 with hia | hib | hic
  · subst hia
    have hfr : (delZ_s4_cutFiber z S f fi).card = 4 := hP4
    have hle := Finset.card_le_card v2nb
    rw [Finset.card_erase_of_mem (hsamefib 2 (by omega) (by omega)), hfr,
      G.card_neighborFinset_eq_degree] at hle
    omega
  · subst hib
    have hfr : (delZ_s4_cutFiber z S f fi).card = 4 := hQ4
    have hle := Finset.card_le_card v2nb
    rw [Finset.card_erase_of_mem (hsamefib 2 (by omega) (by omega)), hfr,
      G.card_neighborFinset_eq_degree] at hle
    omega
  · subst hic
    have hfr : (delZ_s4_cutFiber z S f fi).card = 5 := hR5
    have hveq : (G.neighborFinset (p.getVert 2)) =
        (delZ_s4_cutFiber z S f fi).erase (p.getVert 2) :=
      Finset.eq_of_subset_of_card_le v2nb (by
        rw [Finset.card_erase_of_mem (hsamefib 2 (by omega) (by omega)), hfr,
          G.card_neighborFinset_eq_degree]
        omega)
    have hv4mem : p.getVert 4 ∈ (delZ_s4_cutFiber z S f fi).erase (p.getVert 2) := by
      refine Finset.mem_erase.mpr ⟨fun h => hdist 2 4 (by omega) (by omega) h.symm, ?_⟩
      exact hsamefib 4 (by omega) (by omega)
    have hadj24 : G.Adj (p.getVert 2) (p.getVert 4) := by
      have hmem4 : p.getVert 4 ∈ G.neighborFinset (p.getVert 2) := by
        rw [hveq]; exact hv4mem
      exact (G.mem_neighborFinset _ _).mp hmem4
    exact chord 2 4 (by omega) (by omega) hadj24

private lemma three_pick (z s1 s2 a b : V) (hzs1 : z ≠ s1) (hzs2 : z ≠ s2) (hs12 : s1 ≠ s2)
    (ha : a = z ∨ a = s1 ∨ a = s2) (hb : b = z ∨ b = s1 ∨ b = s2) (hab : a ≠ b) :
    ∃ c : V, (c = z ∨ c = s1 ∨ c = s2) ∧ c ≠ a ∧ c ≠ b := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact absurd rfl hab
  · exact ⟨s2, Or.inr (Or.inr rfl), hzs2.symm, hs12.symm⟩
  · exact ⟨s1, Or.inr (Or.inl rfl), hzs1.symm, hs12⟩
  · exact ⟨s2, Or.inr (Or.inr rfl), hs12.symm, hzs2.symm⟩
  · exact absurd rfl hab
  · exact ⟨z, Or.inl rfl, hzs1, hzs2⟩
  · exact ⟨s1, Or.inr (Or.inl rfl), hs12, hzs1.symm⟩
  · exact ⟨z, Or.inl rfl, hzs2, hzs1⟩
  · exact absurd rfl hab

private lemma n16_445_A_card (z s1 s2 : V) (hzs1 : z ≠ s1) (hzs2 : z ≠ s2) (hs12 : s1 ≠ s2) :
    ({z, s1, s2} : Finset V).card = 3 := by
  rw [show ({z, s1, s2} : Finset V) = insert z (insert s1 {s2}) from rfl,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]; exact hs12
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact hzs1 h
    · exact hzs2 h

private lemma pick_three (z s1 s2 a b c : V) (hzs1 : z ≠ s1) (hzs2 : z ≠ s2) (hs12 : s1 ≠ s2)
    (ha : a ∈ ({z, s1, s2} : Finset V)) (hb : b ∈ ({z, s1, s2} : Finset V))
    (hc : c ∈ ({z, s1, s2} : Finset V)) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({z, s1, s2} : Finset V) = ({a, b, c} : Finset V) := by
  have hAmem : ∀ u : V, u ∈ ({z, s1, s2} : Finset V) → u = z ∨ u = s1 ∨ u = s2 := by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu; tauto
  have hcardA := n16_445_A_card z s1 s2 hzs1 hzs2 hs12
  have hcardabc : ({a, b, c} : Finset V).card = 3 := by
    rw [show ({a, b, c} : Finset V) = insert a (insert b {c}) from rfl,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; exact hbc
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact hab h
      · exact hac h
  have hsub : ({a, b, c} : Finset V) ⊆ ({z, s1, s2} : Finset V) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact ha
    · rcases Finset.mem_insert.mp hx2 with rfl | hx3
      · exact hb
      · rw [Finset.mem_singleton.mp hx3]; exact hc
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcardabc, hcardA])).symm

/-- Under no small connector, A = {z, s1, s2} has no internal edge. -/
private lemma n16_445_no_A_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z s1 s2 : V) (hzs1 : z ≠ s1) (hzs2 : z ≠ s2) (hs12 : s1 ≠ s2)
    (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (ia ib ic : Fin 3) (h1 : ia ≠ ib) (h2 : ia ≠ ic) (h3 : ib ≠ ic)
    (hP4 : (delZ_s4_cutFiber z S f ia).card = 4)
    (hQ4 : (delZ_s4_cutFiber z S f ib).card = 4)
    (hR5 : (delZ_s4_cutFiber z S f ic).card = 5)
    (hcoverV : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ delZ_s4_cutFiber z S f ia ∨
      v ∈ delZ_s4_cutFiber z S f ib ∨ v ∈ delZ_s4_cutFiber z S f ic)
    (hsmall : ∀ C : Finset V, C.card ≤ 4 → ¬ IsConnectedSet G ({z, s1, s2} ∪ C))
    (a b : V) (ha : a ∈ ({z, s1, s2} : Finset V)) (hb : b ∈ ({z, s1, s2} : Finset V))
    (hab : a ≠ b) (hadj : G.Adj a b) : False := by
  classical
  have hAmem : ∀ u : V, u ∈ ({z, s1, s2} : Finset V) → u = z ∨ u = s1 ∨ u = s2 := by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu; tauto
  have hAmem' : ∀ u : V, (u = z ∨ u = s1 ∨ u = s2) → u ∈ ({z, s1, s2} : Finset V) := by
    intro u hu; rcases hu with rfl | rfl | rfl <;> simp
  obtain ⟨c, hcA, hca, hcb⟩ := three_pick z s1 s2 a b hzs1 hzs2 hs12 (hAmem a ha) (hAmem b hb) hab
  have hcA' : c ∈ ({z, s1, s2} : Finset V) := hAmem' c hcA
  obtain ⟨t, htA, htc, w, hwlen⟩ :=
    n16_445_walk_le4 G hConn z s1 s2 hzs1 hzs2 hs12 hrest S hS_eq f hno ia ib ic h1 h2 h3
      hP4 hQ4 hR5 hcoverV c hcA
  have htA' : t ∈ ({z, s1, s2} : Finset V) := hAmem' t htA
  have hAeq : ({z, s1, s2} : Finset V) = ({a, b, c} : Finset V) :=
    pick_three z s1 s2 a b c hzs1 hzs2 hs12 ha hb hcA' hab hca.symm hcb.symm
  have htab : t = a ∨ t = b := by
    have ht' : t ∈ ({a, b, c} : Finset V) := hAeq ▸ htA'
    rcases Finset.mem_insert.mp ht' with h | h2
    · exact Or.inl h
    · rcases Finset.mem_insert.mp h2 with h | h2
      · exact Or.inr h
      · exact absurd (Finset.mem_singleton.mp h2) htc
  let supp : Finset V := w.support.toFinset
  let C : Finset V := supp \ {c, t}
  have hc_supp : c ∈ supp := List.mem_toFinset.mpr w.start_mem_support
  have ht_supp : t ∈ supp := List.mem_toFinset.mpr w.end_mem_support
  have hCcard : C.card ≤ 4 := by
    have hct : ({c, t} : Finset V) ⊆ supp := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact hc_supp
      · rw [Finset.mem_singleton.mp hx2]; exact ht_supp
    have hctcard : ({c, t} : Finset V).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact htc.symm),
        Finset.card_singleton]
    have hdiff : C.card = supp.card - ({c, t} : Finset V).card := by
      dsimp only [C]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hct]
    have hsupcard : supp.card ≤ w.length + 1 := by
      dsimp only [supp]
      have := List.toFinset_card_le w.support
      rw [SimpleGraph.Walk.length_support] at this
      exact this
    omega
  have hCconn : IsConnectedSet G (({z, s1, s2} : Finset V) ∪ C) := by
    have hbase : IsConnectedSet G ({a, b} : Finset V) := by
      have h0 : IsConnectedSet G ({a} : Finset V) := isConnectedSet_singleton G a
      have h1 : IsConnectedSet G (insert b ({a} : Finset V)) :=
        isConnectedSet_insert_of_adj G h0 (Finset.mem_singleton_self a) hadj.symm
      have heq : ({a, b} : Finset V) = insert b ({a} : Finset V) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [heq]; exact h1
    have htB : t ∈ ({a, b} : Finset V) := by
      rcases htab with h | h
      · rw [h]; exact Finset.mem_insert_self _ _
      · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hatt := n16_445_attach_walk G hbase w htB
    have hseteq : ({z, s1, s2} : Finset V) ∪ C = ({a, b} : Finset V) ∪ supp := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_union.mp hx with hxA | hxC
        · have hx' : x ∈ ({a, b, c} : Finset V) := hAeq ▸ hxA
          rcases Finset.mem_insert.mp hx' with h | h2
          · exact Finset.mem_union_left _ (by rw [h]; exact Finset.mem_insert_self a {b})
          · rcases Finset.mem_insert.mp h2 with h | h2
            · exact Finset.mem_union_left _
                (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
            · rw [Finset.mem_singleton.mp h2]
              exact Finset.mem_union_right _ hc_supp
        · have hxsupp : x ∈ supp := (Finset.mem_sdiff.mp hxC).1
          by_cases hxc : x = c
          · rw [hxc]; exact Finset.mem_union_right _ hc_supp
          · by_cases hxt : x = t
            · rw [hxt]
              rcases htab with h | h
              · rw [h]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
              · rw [h]; exact Finset.mem_union_left _
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            · exact Finset.mem_union_right _ hxsupp
      · intro hx
        rcases Finset.mem_union.mp hx with hxab | hxsupp
        · rcases Finset.mem_insert.mp hxab with h | h2
          · rw [h]; exact Finset.mem_union_left _ ha
          · rw [Finset.mem_singleton.mp h2]; exact Finset.mem_union_left _ hb
        · by_cases hxc : x = c
          · rw [hxc]; exact Finset.mem_union_left _ hcA'
          · by_cases hxt : x = t
            · rw [hxt]; exact Finset.mem_union_left _ htA'
            · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxsupp, ?_⟩)
              simp only [Finset.mem_insert, Finset.mem_singleton]
              tauto
    rw [hseteq]
    exact hatt
  exact hsmall C (by omega) hCconn

/-- Under no small connector, no vertex outside A is adjacent to two elements of A. -/
private lemma n16_445_no_two_A (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z s1 s2 : V) (hzs1 : z ≠ s1) (hzs2 : z ≠ s2) (hs12 : s1 ≠ s2)
    (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (ia ib ic : Fin 3) (h1 : ia ≠ ib) (h2 : ia ≠ ic) (h3 : ib ≠ ic)
    (hP4 : (delZ_s4_cutFiber z S f ia).card = 4)
    (hQ4 : (delZ_s4_cutFiber z S f ib).card = 4)
    (hR5 : (delZ_s4_cutFiber z S f ic).card = 5)
    (hcoverV : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ delZ_s4_cutFiber z S f ia ∨
      v ∈ delZ_s4_cutFiber z S f ib ∨ v ∈ delZ_s4_cutFiber z S f ic)
    (hsmall : ∀ C : Finset V, C.card ≤ 4 → ¬ IsConnectedSet G ({z, s1, s2} ∪ C))
    (v : V) (hv : v ∉ ({z, s1, s2} : Finset V))
    (a b : V) (ha : a = z ∨ a = s1 ∨ a = s2) (hb : b = z ∨ b = s1 ∨ b = s2)
    (hab : a ≠ b) (hva : G.Adj v a) (hvb : G.Adj v b) : False := by
  classical
  have hAmem' : ∀ u : V, (u = z ∨ u = s1 ∨ u = s2) → u ∈ ({z, s1, s2} : Finset V) := by
    intro u hu; rcases hu with rfl | rfl | rfl <;> simp
  obtain ⟨c, hcA, hca, hcb⟩ := three_pick z s1 s2 a b hzs1 hzs2 hs12 ha hb hab
  obtain ⟨t, htA, htc, w, hwlen⟩ :=
    n16_445_walk_le4 G hConn z s1 s2 hzs1 hzs2 hs12 hrest S hS_eq f hno ia ib ic h1 h2 h3
      hP4 hQ4 hR5 hcoverV c hcA
  have ha' : a ∈ ({z, s1, s2} : Finset V) := hAmem' a ha
  have hb' : b ∈ ({z, s1, s2} : Finset V) := hAmem' b hb
  have hcA' : c ∈ ({z, s1, s2} : Finset V) := hAmem' c hcA
  have htA' : t ∈ ({z, s1, s2} : Finset V) := hAmem' t htA
  have hAeq : ({z, s1, s2} : Finset V) = ({a, b, c} : Finset V) :=
    pick_three z s1 s2 a b c hzs1 hzs2 hs12 ha' hb' hcA' hab hca.symm hcb.symm
  have htab : t = a ∨ t = b := by
    have ht' : t ∈ ({a, b, c} : Finset V) := hAeq ▸ htA'
    rcases Finset.mem_insert.mp ht' with h | h2
    · exact Or.inl h
    · rcases Finset.mem_insert.mp h2 with h | h2
      · exact Or.inr h
      · exact absurd (Finset.mem_singleton.mp h2) htc
  let supp : Finset V := w.support.toFinset
  let C : Finset V := insert v (supp \ {c, t})
  have hc_supp : c ∈ supp := List.mem_toFinset.mpr w.start_mem_support
  have ht_supp : t ∈ supp := List.mem_toFinset.mpr w.end_mem_support
  have hCcard : C.card ≤ 4 := by
    have hct : ({c, t} : Finset V) ⊆ supp := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact hc_supp
      · rw [Finset.mem_singleton.mp hx2]; exact ht_supp
    have hctcard : ({c, t} : Finset V).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact htc.symm),
        Finset.card_singleton]
    have hdiff : (supp \ {c, t}).card = supp.card - 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hct, hctcard]
    have hsupcard : supp.card ≤ w.length + 1 := by
      dsimp only [supp]
      have := List.toFinset_card_le w.support
      rw [SimpleGraph.Walk.length_support] at this
      exact this
    have hins : (insert v (supp \ {c, t})).card ≤ (supp \ {c, t}).card + 1 :=
      Finset.card_insert_le v (supp \ {c, t})
    show (insert v (supp \ {c, t})).card ≤ 4
    omega
  have hCconn : IsConnectedSet G (({z, s1, s2} : Finset V) ∪ C) := by
    have hbase : IsConnectedSet G ({a, b, v} : Finset V) := by
      have h0 : IsConnectedSet G ({v} : Finset V) := isConnectedSet_singleton G v
      have h1 : IsConnectedSet G (insert a ({v} : Finset V)) :=
        isConnectedSet_insert_of_adj G h0 (Finset.mem_singleton_self v) hva.symm
      have h2 : IsConnectedSet G (insert b (insert a ({v} : Finset V))) :=
        isConnectedSet_insert_of_adj G h1
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) hvb.symm
      have heq : ({a, b, v} : Finset V) = insert b (insert a ({v} : Finset V)) := by
        show insert a (insert b ({v} : Finset V)) = insert b (insert a ({v} : Finset V))
        rw [Finset.insert_comm]
      rw [heq]; exact h2
    have htB : t ∈ ({a, b, v} : Finset V) := by
      rcases htab with h | h
      · rw [h]; exact Finset.mem_insert_self _ _
      · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hatt := n16_445_attach_walk G hbase w htB
    have hseteq : ({z, s1, s2} : Finset V) ∪ C = ({a, b, v} : Finset V) ∪ supp := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_union.mp hx with hxA | hxC
        · have hx' : x ∈ ({a, b, c} : Finset V) := hAeq ▸ hxA
          rcases Finset.mem_insert.mp hx' with h | h2
          · exact Finset.mem_union_left _ (by rw [h]; exact Finset.mem_insert_self a {b, v})
          · rcases Finset.mem_insert.mp h2 with h | h2
            · exact Finset.mem_union_left _
                (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self b {v}))
            · rw [Finset.mem_singleton.mp h2]
              exact Finset.mem_union_right _ hc_supp
        · rcases Finset.mem_insert.mp hxC with hxv | hxC'
          · rw [hxv]
            exact Finset.mem_union_left _
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))
          · have hxsupp : x ∈ supp := (Finset.mem_sdiff.mp hxC').1
            by_cases hxc : x = c
            · rw [hxc]; exact Finset.mem_union_right _ hc_supp
            · by_cases hxt : x = t
              · rw [hxt]
                rcases htab with h | h
                · rw [h]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
                · rw [h]; exact Finset.mem_union_left _
                    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              · exact Finset.mem_union_right _ hxsupp
      · intro hx
        rcases Finset.mem_union.mp hx with hxabv | hxsupp
        · rcases Finset.mem_insert.mp hxabv with h | h2
          · rw [h]; exact Finset.mem_union_left _ ha'
          · rcases Finset.mem_insert.mp h2 with h | h2
            · rw [h]; exact Finset.mem_union_left _ hb'
            · rw [Finset.mem_singleton.mp h2]
              exact Finset.mem_union_right _ (Finset.mem_insert_self v _)
        · by_cases hxc : x = c
          · rw [hxc]; exact Finset.mem_union_left _ hcA'
          · by_cases hxt : x = t
            · rw [hxt]; exact Finset.mem_union_left _ htA'
            · refine Finset.mem_union_right _ (Finset.mem_insert_of_mem
                (Finset.mem_sdiff.mpr ⟨hxsupp, ?_⟩))
              simp only [Finset.mem_insert, Finset.mem_singleton]
              tauto
    rw [hseteq]
    exact hatt
  exact hsmall C hCcard hCconn

/-- Common context for the `(4,4,5)` analysis. -/
private structure C445 (G : SimpleGraph V) [DecidableRel G.Adj] where
  hConn : G.Connected
  z : V
  s1 : V
  s2 : V
  hzs1 : z ≠ s1
  hzs2 : z ≠ s2
  hs12 : s1 ≠ s2
  hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v
  hdz : G.degree z < 4
  P : Finset V
  Q : Finset V
  R : Finset V
  hPc : P.card = 4
  hQc : Q.card = 4
  hRc : R.card = 5
  hPQ : Disjoint P Q
  hPR : Disjoint P R
  hQR : Disjoint Q R
  hPA : ∀ v ∈ P, v ∉ ({z, s1, s2} : Finset V)
  hQA : ∀ v ∈ Q, v ∉ ({z, s1, s2} : Finset V)
  hRA : ∀ v ∈ R, v ∉ ({z, s1, s2} : Finset V)
  hcover : ∀ v : V, v ∉ ({z, s1, s2} : Finset V) → v ∈ P ∨ v ∈ Q ∨ v ∈ R
  hclsP : ∀ v ∈ P, ∀ w : V, G.Adj v w → w ∈ P ∨ w = s1 ∨ w = s2 ∨ w = z
  hclsQ : ∀ v ∈ Q, ∀ w : V, G.Adj v w → w ∈ Q ∨ w = s1 ∨ w = s2 ∨ w = z
  hclsR : ∀ v ∈ R, ∀ w : V, G.Adj v w → w ∈ R ∨ w = s1 ∨ w = s2 ∨ w = z
  hdomP : ∀ v ∈ P, G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z
  hdomQ : ∀ v ∈ Q, G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z
  hsmall : ∀ C : Finset V, C.card ≤ 4 → ¬ IsConnectedSet G ({z, s1, s2} ∪ C)
  hAindep : ¬ G.Adj z s1 ∧ ¬ G.Adj z s2 ∧ ¬ G.Adj s1 s2
  hnoTwoA : ∀ v : V, v ∉ ({z, s1, s2} : Finset V) → ∀ a b : V,
      a ∈ ({z, s1, s2} : Finset V) → b ∈ ({z, s1, s2} : Finset V) → a ≠ b →
      ¬ (G.Adj v a ∧ G.Adj v b)
  hz_nbr : ∃ w : V, G.Adj z w

private lemma n16_445_closed_contra (G : SimpleGraph V) (hConn : G.Connected)
    (T : Finset V) (hne : ∃ x, x ∈ T) (hout : ∃ y, y ∉ T)
    (hcl : ∀ x ∈ T, ∀ w : V, G.Adj x w → w ∈ T) : False := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy⟩ := hout
  obtain ⟨a, ha, b, hb, hab⟩ := delZ_s4_exists_edge_leaving G hConn T hx hy
  exact hb (hcl a ha b hab)

private lemma n16_445_R_walk_le2 (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
    (hRcard : R.card = 5)
    (hmiss : ∀ v ∈ R, ((R.erase v).filter (fun w => ¬ G.Adj v w)).card ≤ 1) :
    ∀ x ∈ R, ∀ y ∈ R, ∃ w : G.Walk x y, (∀ u ∈ w.support, u ∈ R) ∧ w.length ≤ 2 := by
  classical
  intro x hx y hy
  by_cases hxy : x = y
  · subst hxy
    refine ⟨SimpleGraph.Walk.nil, ?_, ?_⟩
    · intro u hu
      rw [SimpleGraph.Walk.support_nil] at hu
      simp only [List.mem_singleton] at hu
      rw [hu]; exact hx
    · simp
  · by_cases hadj : G.Adj x y
    · refine ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, ?_, ?_⟩
      · intro u hu
        rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] at hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact hx
        · exact hy
      · simp
    · have hexz : ∃ z : V, z ∈ R ∧ z ≠ x ∧ z ≠ y := by
        by_contra hcon
        have hsub : R ⊆ {x, y} := by
          intro u hu
          by_cases hux : u = x
          · rw [hux]; exact Finset.mem_insert_self _ _
          · have huy : u = y := by
              by_contra huy
              exact hcon ⟨u, hu, hux, huy⟩
            rw [huy]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have h1 := Finset.card_le_card hsub
        have h2 : ({x, y} : Finset V).card ≤ 2 := by
          have := Finset.card_insert_le x ({y} : Finset V)
          rw [Finset.card_singleton] at this; omega
        omega
      obtain ⟨z, hzR, hzx, hzy⟩ := hexz
      have hxz : G.Adj x z := by
        by_contra hn
        have hmem : z ∈ (R.erase x).filter (fun w => ¬ G.Adj x w) :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzx, hzR⟩, hn⟩
        have hmy : y ∈ (R.erase x).filter (fun w => ¬ G.Adj x w) :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hxy h.symm, hy⟩, hadj⟩
        have hle := hmiss x hx
        have h2 : 1 < ((R.erase x).filter (fun w => ¬ G.Adj x w)).card :=
          Finset.one_lt_card.mpr ⟨z, hmem, y, hmy, hzy⟩
        omega
      have hyz : G.Adj z y := by
        by_contra hn
        have hmem : z ∈ (R.erase y).filter (fun w => ¬ G.Adj y w) :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzy, hzR⟩, fun h => hn h.symm⟩
        have hmx : x ∈ (R.erase y).filter (fun w => ¬ G.Adj y w) :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxy, hx⟩, fun h => hadj h.symm⟩
        have hle := hmiss y hy
        have h2 : 1 < ((R.erase y).filter (fun w => ¬ G.Adj y w)).card :=
          Finset.one_lt_card.mpr ⟨z, hmem, x, hmx, hzx⟩
        omega
      refine ⟨SimpleGraph.Walk.cons hxz (SimpleGraph.Walk.cons hyz SimpleGraph.Walk.nil), ?_, ?_⟩
      · intro u hu
        rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons,
          SimpleGraph.Walk.support_nil] at hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact hx
        · exact hzR
        · exact hy
      · simp

/-- In a size-4 fibre, a vertex with a unique `A`-neighbour is adjacent to all fibre mates. -/
private lemma n16_445_huniv4 (G : SimpleGraph V) [DecidableRel G.Adj] (z s1 s2 : V)
    (hzs1 : z ≠ s1) (hzs2 : z ≠ s2) (hs12 : s1 ≠ s2)
    (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (F : Finset V) (hFc : F.card = 4) (hzF : z ∉ F) (hs1F : s1 ∉ F) (hs2F : s2 ∉ F)
    (hcl : ∀ v ∈ F, ∀ w, G.Adj v w → w ∈ F ∨ w = s1 ∨ w = s2 ∨ w = z)
    (hnoTwoF : ∀ v ∈ F, ∀ a b : V, a ∈ ({z, s1, s2} : Finset V) →
      b ∈ ({z, s1, s2} : Finset V) → a ≠ b → ¬ (G.Adj v a ∧ G.Adj v b))
    (v : V) (hv : v ∈ F) (a : V) (haA : a ∈ ({z, s1, s2} : Finset V)) (hva : G.Adj v a)
    (w : V) (hw : w ∈ F) (hwv : w ≠ v) : G.Adj v w := by
  classical
  have hvz : v ≠ z := fun h => hzF (h ▸ hv)
  have hdeg := hrest v hvz
  have hdegN : 4 ≤ (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hdeg
  by_contra hvw
  have hNsub : G.neighborFinset v ⊆ insert a ((F.erase v).erase w) := by
    intro u hu
    have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu
    by_cases hua : u = a
    · rw [hua]; exact Finset.mem_insert_self _ _
    · have huA : u ∉ ({z, s1, s2} : Finset V) := by
        intro huA'
        exact hnoTwoF v hv a u haA huA' (fun h => hua h.symm) ⟨hva, hadj⟩
      rcases hcl v hv u hadj with hF | h | h | h
      · have hue : u ≠ v := hadj.ne.symm
        have huw : u ≠ w := fun h' => hvw (h' ▸ hadj)
        exact Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨huw, Finset.mem_erase.mpr ⟨hue, hF⟩⟩)
      · exact absurd (by rw [h]; simp) huA
      · exact absurd (by rw [h]; simp) huA
      · exact absurd (by rw [h]; simp) huA
  have hm1 : w ∈ F.erase v := Finset.mem_erase.mpr ⟨hwv, hw⟩
  have hc1 : ((F.erase v).erase w).card = 2 := by
    rw [Finset.card_erase_of_mem hm1, Finset.card_erase_of_mem hv, hFc]
  have hle := Finset.card_le_card hNsub
  have hc2 : (insert a ((F.erase v).erase w)).card ≤ 3 := by
    have := Finset.card_insert_le a ((F.erase v).erase w)
    omega
  omega

/-- Build the connector from a "pair in a fibre" plus an `R`-walk. -/
private lemma n16_445_build_pair (G : SimpleGraph V) [DecidableRel G.Adj]
    (A R : Finset V) (a b c x y r s : V) (w : G.Walk r s)
    (haA : a ∈ A) (hbA : b ∈ A) (hcA : c ∈ A) (hAcard : A.card = 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : G.Adj x a) (hyb : G.Adj y b) (hxy : G.Adj x y) (hrc : G.Adj r c)
    (hsa : G.Adj s a ∨ G.Adj s b)
    (hwR : ∀ u ∈ w.support, u ∈ R) (hwlen : w.length ≤ 2) :
    ∃ D0 : Finset V, IsConnectedSet G D0 ∧ D0.card ≤ 8 ∧ 1 ≤ (D0 ∩ R).card ∧ A ⊆ D0 := by
  classical
  have h0 : IsConnectedSet G ({a} : Finset V) := isConnectedSet_singleton G a
  have h1 : IsConnectedSet G (insert x ({a} : Finset V)) :=
    isConnectedSet_insert_of_adj G h0 (Finset.mem_singleton_self a) hxa
  have h2 : IsConnectedSet G (insert y (insert x ({a} : Finset V))) :=
    isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self x {a}) hxy.symm
  have h3 : IsConnectedSet G (insert b (insert y (insert x ({a} : Finset V)))) :=
    isConnectedSet_insert_of_adj G h2 (Finset.mem_insert_self y _) hyb.symm
  have h4 : IsConnectedSet G (insert s (insert b (insert y (insert x ({a} : Finset V))))) := by
    rcases hsa with h | h
    · exact isConnectedSet_insert_of_adj G h3
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self a)))) h
    · exact isConnectedSet_insert_of_adj G h3
        (Finset.mem_insert_self b (insert y (insert x ({a} : Finset V)))) h
  have hatt := n16_445_attach_walk G h4 w
    (Finset.mem_insert_self s (insert b (insert y (insert x ({a} : Finset V)))))
  have h5 : IsConnectedSet G
      (insert c ((insert s (insert b (insert y (insert x ({a} : Finset V))))) ∪
        w.support.toFinset)) := by
    have hr_mem : r ∈ (insert s (insert b (insert y (insert x ({a} : Finset V))))) ∪
        w.support.toFinset :=
      Finset.mem_union_right _ (List.mem_toFinset.mpr w.start_mem_support)
    exact isConnectedSet_insert_of_adj G hatt hr_mem hrc.symm
  refine ⟨insert c ((insert s (insert b (insert y (insert x ({a} : Finset V))))) ∪
      w.support.toFinset), h5, ?_, ?_, ?_⟩
  · -- cardinality
    have hsub : insert c ((insert s (insert b (insert y (insert x ({a} : Finset V))))) ∪
        w.support.toFinset) ⊆ A ∪ ({x, y} ∪ w.support.toFinset) := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu2
      · exact Finset.mem_union_left _ hcA
      · rcases Finset.mem_union.mp hu2 with hu3 | hu4
        · rcases Finset.mem_insert.mp hu3 with hs | hu5
          · rw [hs]; exact Finset.mem_union_right _
              (Finset.mem_union_right _ (List.mem_toFinset.mpr w.end_mem_support))
          · rcases Finset.mem_insert.mp hu5 with hb | hu6
            · rw [hb]; exact Finset.mem_union_left _ hbA
            · rcases Finset.mem_insert.mp hu6 with hy | hu7
              · rw [hy]; exact Finset.mem_union_right _
                  (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
              · rcases Finset.mem_insert.mp hu7 with hx' | hu8
                · rw [hx']; exact Finset.mem_union_right _
                    (Finset.mem_union_left _ (Finset.mem_insert_self x {y}))
                · rw [Finset.mem_singleton.mp hu8]
                  exact Finset.mem_union_left _ haA
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ hu4)
    have hle := Finset.card_le_card hsub
    have h1' : (A ∪ ({x, y} ∪ w.support.toFinset)).card ≤
        A.card + ({x, y} ∪ w.support.toFinset).card := Finset.card_union_le _ _
    have h2' : ({x, y} : Finset V).card ≤ 2 := by
      have := Finset.card_insert_le x ({y} : Finset V)
      rw [Finset.card_singleton] at this; omega
    have h3' : (w.support.toFinset).card ≤ w.length + 1 := by
      have := List.toFinset_card_le w.support
      rw [SimpleGraph.Walk.length_support] at this; exact this
    have h4' : (w.support.toFinset).card ≤ 3 := by omega
    have h5' : ({x, y} ∪ w.support.toFinset).card ≤ 5 := by
      have := Finset.card_union_le ({x, y} : Finset V) w.support.toFinset
      omega
    omega
  · -- R-hit
    have hmem : r ∈ insert c ((insert s (insert b (insert y (insert x ({a} : Finset V))))) ∪
        w.support.toFinset) ∩ R :=
      Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _
        (List.mem_toFinset.mpr w.start_mem_support)), hwR r w.start_mem_support⟩
    exact Finset.card_pos.mpr ⟨r, hmem⟩
  · -- A ⊆ D0
    have hcardabc : ({a, b, c} : Finset V).card = 3 := by
      rw [show ({a, b, c} : Finset V) = insert a (insert b {c}) from rfl,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; exact hbc
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h)
        · exact hab h
        · exact hac h
    have hsubabc : ({a, b, c} : Finset V) ⊆ A := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact haA
      · rcases Finset.mem_insert.mp hx2 with rfl | hx3
        · exact hbA
        · rw [Finset.mem_singleton.mp hx3]; exact hcA
    have hAeq : A = ({a, b, c} : Finset V) :=
      (Finset.eq_of_subset_of_card_le hsubabc (by rw [hcardabc, hAcard])).symm
    intro u hu
    have hu' : u ∈ ({a, b, c} : Finset V) := hAeq ▸ hu
    rcases Finset.mem_insert.mp hu' with ha | hu2
    · rw [ha]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_singleton_self a))))))
    · rcases Finset.mem_insert.mp hu2 with hb | hu3
      · rw [hb]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_insert_of_mem (Finset.mem_insert_self b _)))
      · rw [Finset.mem_singleton.mp hu3]
        exact Finset.mem_insert_self c _

/-- Build `A ∪ R` when `R` is connected and every `A`-element has an `R`-neighbour. -/
private lemma n16_445_build_R (G : SimpleGraph V) [DecidableRel G.Adj]
    (A R : Finset V) (hAcard : A.card = 3) (hRcard : R.card = 5)
    (hRconn : IsConnectedSet G R)
    (hAneigh : ∀ a ∈ A, ∃ r ∈ R, G.Adj a r) :
    ∃ D0 : Finset V, IsConnectedSet G D0 ∧ D0.card ≤ 8 ∧ 1 ≤ (D0 ∩ R).card ∧ A ⊆ D0 := by
  classical
  have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r0, hr0R⟩ := hRne
  have hconn : IsConnectedSet G (A ∪ R) := by
    apply isConnectedSet_of_root G (r := r0) (Finset.mem_union_right _ hr0R)
    intro u hu
    rcases Finset.mem_union.mp hu with huA | huR
    · obtain ⟨r, hrR, hur⟩ := hAneigh u huA
      have h1 : ReachIn G (A ∪ R) r r0 :=
        reachIn_mono (Finset.subset_union_right) (hRconn.2 r hrR r0 hr0R)
      exact reachIn_cons_step' G (Finset.mem_union_left _ huA) hur h1
    · exact reachIn_mono (Finset.subset_union_right) (hRconn.2 u huR r0 hr0R)
  refine ⟨A ∪ R, hconn, ?_, ?_, Finset.subset_union_left⟩
  · have := Finset.card_union_le A R; omega
  · have hmem : r0 ∈ (A ∪ R) ∩ R :=
      Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hr0R, hr0R⟩
    exact Finset.card_pos.mpr ⟨r0, hmem⟩


private lemma C445_hunivP (G : SimpleGraph V) [DecidableRel G.Adj] (ctx : C445 G) :
    ∀ (v : V), v ∈ ctx.P → ∀ (a : V), a ∈ ({ctx.z, ctx.s1, ctx.s2} : Finset V) → G.Adj v a →
      ∀ w ∈ ctx.P, w ≠ v → G.Adj v w :=
  n16_445_huniv4 G ctx.z ctx.s1 ctx.s2 ctx.hzs1 ctx.hzs2 ctx.hs12 ctx.hrest ctx.P ctx.hPc
    (fun h => ctx.hPA ctx.z h (by simp)) (fun h => ctx.hPA ctx.s1 h (by simp))
    (fun h => ctx.hPA ctx.s2 h (by simp)) ctx.hclsP
    (fun v hv a b ha hb hab => ctx.hnoTwoA v (ctx.hPA v hv) a b ha hb hab)

private lemma C445_hunivQ (G : SimpleGraph V) [DecidableRel G.Adj] (ctx : C445 G) :
    ∀ (v : V), v ∈ ctx.Q → ∀ (a : V), a ∈ ({ctx.z, ctx.s1, ctx.s2} : Finset V) → G.Adj v a →
      ∀ w ∈ ctx.Q, w ≠ v → G.Adj v w :=
  n16_445_huniv4 G ctx.z ctx.s1 ctx.s2 ctx.hzs1 ctx.hzs2 ctx.hs12 ctx.hrest ctx.Q ctx.hQc
    (fun h => ctx.hQA ctx.z h (by simp)) (fun h => ctx.hQA ctx.s1 h (by simp))
    (fun h => ctx.hQA ctx.s2 h (by simp)) ctx.hclsQ
    (fun v hv a b ha hb hab => ctx.hnoTwoA v (ctx.hQA v hv) a b ha hb hab)

/-- `R`-vertices have at most one non-neighbour in `R`. -/
private lemma C445_R_miss (G : SimpleGraph V) [DecidableRel G.Adj] (ctx : C445 G) :
    ∀ v ∈ ctx.R, ((ctx.R.erase v).filter (fun w => ¬ G.Adj v w)).card ≤ 1 := by
  classical
  intro v hv
  by_cases hgood : G.Adj v ctx.z ∨ G.Adj v ctx.s1 ∨ G.Adj v ctx.s2
  · have hvz : v ≠ ctx.z := fun h => ctx.hRA v hv (by rw [h]; simp)
    have hdeg := ctx.hrest v hvz
    have hdegN : 4 ≤ (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hdeg
    have hNsub : G.neighborFinset v ⊆ ctx.R ∪ ({ctx.z, ctx.s1, ctx.s2} : Finset V) := by
      intro w hw
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      rcases ctx.hclsR v hv w hadj with h | h | h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (by rw [h]; simp)
      · exact Finset.mem_union_right _ (by rw [h]; simp)
      · exact Finset.mem_union_right _ (by rw [h]; simp)
    have hNA : (G.neighborFinset v ∩ ({ctx.z, ctx.s1, ctx.s2} : Finset V)).card ≤ 1 := by
      rcases hgood with h | h | h
      · have hsub : G.neighborFinset v ∩ ({ctx.z, ctx.s1, ctx.s2} : Finset V) ⊆ {ctx.z} := by
          intro w hw
          obtain ⟨hwn, hwA⟩ := Finset.mem_inter.mp hw
          have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hwn
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwA
          rcases hwA with hwz | hws1 | hws2
          · rw [hwz]; exact Finset.mem_singleton_self ctx.z
          · exact absurd ⟨h, hws1 ▸ hadj⟩
              (ctx.hnoTwoA v (ctx.hRA v hv) ctx.z ctx.s1 (by simp) (by simp) ctx.hzs1)
          · exact absurd ⟨h, hws2 ▸ hadj⟩
              (ctx.hnoTwoA v (ctx.hRA v hv) ctx.z ctx.s2 (by simp) (by simp) ctx.hzs2)
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_singleton] at h1; exact h1
      · have hsub : G.neighborFinset v ∩ ({ctx.z, ctx.s1, ctx.s2} : Finset V) ⊆ {ctx.s1} := by
          intro w hw
          obtain ⟨hwn, hwA⟩ := Finset.mem_inter.mp hw
          have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hwn
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwA
          rcases hwA with hwz | hws1 | hws2
          · exact absurd ⟨hwz ▸ hadj, h⟩
              (ctx.hnoTwoA v (ctx.hRA v hv) ctx.z ctx.s1 (by simp) (by simp) ctx.hzs1)
          · rw [hws1]; exact Finset.mem_singleton_self ctx.s1
          · exact absurd ⟨h, hws2 ▸ hadj⟩
              (ctx.hnoTwoA v (ctx.hRA v hv) ctx.s1 ctx.s2 (by simp) (by simp) ctx.hs12)
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_singleton] at h1; exact h1
      · have hsub : G.neighborFinset v ∩ ({ctx.z, ctx.s1, ctx.s2} : Finset V) ⊆ {ctx.s2} := by
          intro w hw
          obtain ⟨hwn, hwA⟩ := Finset.mem_inter.mp hw
          have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hwn
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwA
          rcases hwA with hwz | hws1 | hws2
          · exact absurd ⟨hwz ▸ hadj, h⟩
              (ctx.hnoTwoA v (ctx.hRA v hv) ctx.z ctx.s2 (by simp) (by simp) ctx.hzs2)
          · exact absurd ⟨hws1 ▸ hadj, h⟩
              (ctx.hnoTwoA v (ctx.hRA v hv) ctx.s1 ctx.s2 (by simp) (by simp) ctx.hs12)
          · rw [hws2]; exact Finset.mem_singleton_self ctx.s2
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_singleton] at h1; exact h1
    have hpart : (G.neighborFinset v ∩ ctx.R) ∪
        (G.neighborFinset v ∩ ({ctx.z, ctx.s1, ctx.s2} : Finset V)) = G.neighborFinset v := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hNsub]
    have hsum : (G.neighborFinset v).card ≤ (G.neighborFinset v ∩ ctx.R).card +
        (G.neighborFinset v ∩ ({ctx.z, ctx.s1, ctx.s2} : Finset V)).card := by
      have h := Finset.card_union_le (G.neighborFinset v ∩ ctx.R)
        (G.neighborFinset v ∩ ({ctx.z, ctx.s1, ctx.s2} : Finset V))
      rwa [hpart] at h
    have hNR : 3 ≤ (G.neighborFinset v ∩ ctx.R).card := by omega
    have hMs : ((ctx.R.erase v).filter (fun w => ¬ G.Adj v w)) ⊆
        (ctx.R.erase v) \ (G.neighborFinset v) := by
      intro x hx
      obtain ⟨hxe, hnadj⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_sdiff.mpr ⟨hxe, fun hN => hnadj ((G.mem_neighborFinset v x).mp hN)⟩
    have hinter : G.neighborFinset v ∩ ctx.R.erase v = G.neighborFinset v ∩ ctx.R := by
      ext x
      constructor
      · intro hx
        obtain ⟨hN, hxε⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_inter.mpr ⟨hN, (Finset.mem_erase.mp hxε).2⟩
      · intro hx
        obtain ⟨hN, hxR⟩ := Finset.mem_inter.mp hx
        have hAdj : G.Adj v x := (G.mem_neighborFinset v x).mp hN
        have hxv : x ≠ v := fun h => G.loopless.irrefl v (h ▸ hAdj)
        exact Finset.mem_inter.mpr ⟨hN, Finset.mem_erase.mpr ⟨hxv, hxR⟩⟩
    have hdiffcard : ((ctx.R.erase v) \ (G.neighborFinset v)).card =
        4 - (G.neighborFinset v ∩ ctx.R).card := by
      rw [Finset.card_sdiff, hinter, Finset.card_erase_of_mem hv, ctx.hRc]
    have hle := Finset.card_le_card hMs
    omega
  · push_neg at hgood
    obtain ⟨hnz, hn1, hn2⟩ := hgood
    have hvz : v ≠ ctx.z := fun h => ctx.hRA v hv (by rw [h]; simp)
    have hdeg := ctx.hrest v hvz
    have hdegN : 4 ≤ (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hdeg
    have hNsub : G.neighborFinset v ⊆ ctx.R.erase v := by
      intro w hw
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      have hwne : w ≠ v := hadj.ne.symm
      rcases ctx.hclsR v hv w hadj with hR | h | h | h
      · exact Finset.mem_erase.mpr ⟨hwne, hR⟩
      · exact absurd (h ▸ hadj) hn1
      · exact absurd (h ▸ hadj) hn2
      · exact absurd (h ▸ hadj) hnz
    have hcardN : (G.neighborFinset v).card ≤ 4 := by
      have h1 := Finset.card_le_card hNsub
      rw [Finset.card_erase_of_mem hv, ctx.hRc] at h1
      omega
    have heq : G.neighborFinset v = ctx.R.erase v :=
      Finset.eq_of_subset_of_card_le hNsub (by
        rw [Finset.card_erase_of_mem hv, ctx.hRc]
        omega)
    have hempty : (ctx.R.erase v).filter (fun w => ¬ G.Adj v w) = ∅ := by
      ext w
      simp only [Finset.notMem_empty, iff_false]
      intro hw
      obtain ⟨hwe, hnadj⟩ := Finset.mem_filter.mp hw
      have : w ∈ G.neighborFinset v := by
        rw [heq]; exact hwe
      exact hnadj ((G.mem_neighborFinset v w).mp this)
    rw [hempty]
    simp

private lemma C445_R_walk (G : SimpleGraph V) [DecidableRel G.Adj] (ctx : C445 G) :
    ∀ x ∈ ctx.R, ∀ y ∈ ctx.R,
      ∃ w : G.Walk x y, (∀ u ∈ w.support, u ∈ ctx.R) ∧ w.length ≤ 2 :=
  n16_445_R_walk_le2 G ctx.R ctx.hRc (C445_R_miss G ctx)

private lemma n16_445_contra_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (a b c x y z' : V)
    (haA : a ∈ A) (hbA : b ∈ A) (hcA : c ∈ A) (hAcard : A.card = 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : G.Adj x a) (hyb : G.Adj y b) (hxy : G.Adj x y)
    (hzy : G.Adj z' y) (hzc : G.Adj z' c)
    (hsmall : ∀ C : Finset V, C.card ≤ 4 → ¬ IsConnectedSet G (A ∪ C)) : False := by
  classical
  have hcardabc : ({a, b, c} : Finset V).card = 3 := by
    rw [show ({a, b, c} : Finset V) = insert a (insert b {c}) from rfl,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; exact hbc
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact hab h
      · exact hac h
  have hsubabc : ({a, b, c} : Finset V) ⊆ A := by
    intro w hw
    rcases Finset.mem_insert.mp hw with h | h2
    · rw [h]; exact haA
    · rcases Finset.mem_insert.mp h2 with h | h3
      · rw [h]; exact hbA
      · rw [Finset.mem_singleton.mp h3]; exact hcA
  have hAeq : A = ({a, b, c} : Finset V) :=
    (Finset.eq_of_subset_of_card_le hsubabc (by rw [hcardabc, hAcard])).symm
  have h0 : IsConnectedSet G ({a} : Finset V) := isConnectedSet_singleton G a
  have h1 := isConnectedSet_insert_of_adj G h0 (Finset.mem_singleton_self a) hxa
  have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self x _) hxy.symm
  have h3 := isConnectedSet_insert_of_adj G h2 (Finset.mem_insert_self y _) hyb.symm
  have h4 := isConnectedSet_insert_of_adj G h3
    (Finset.mem_insert_of_mem (Finset.mem_insert_self y _)) hzy
  have h5 := isConnectedSet_insert_of_adj G h4 (Finset.mem_insert_self z' _) hzc.symm
  have hset : A ∪ ({x, y, z'} : Finset V) =
      insert c (insert z' (insert b (insert y (insert x ({a} : Finset V))))) := by
    apply Finset.Subset.antisymm
    · intro w hw
      rcases Finset.mem_union.mp hw with hwA | hwC
      · have hw' : w ∈ ({a, b, c} : Finset V) := hAeq ▸ hwA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
        rcases hw' with h | h | h
        · rw [h]; simp
        · rw [h]; simp
        · rw [h]; simp
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hwC
        rcases hwC with h | h | h
        · rw [h]; simp
        · rw [h]; simp
        · rw [h]; simp
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h | h | h | h
      · rw [h]; exact Finset.mem_union_left _ hcA
      · rw [h]; exact Finset.mem_union_right _ (by simp)
      · rw [h]; exact Finset.mem_union_left _ hbA
      · rw [h]; exact Finset.mem_union_right _ (by simp)
      · rw [h]; exact Finset.mem_union_right _ (by simp)
      · rw [h]; exact Finset.mem_union_left _ haA
  rw [← hset] at h5
  have hCcard : ({x, y, z'} : Finset V).card ≤ 4 := by
    have h1 := Finset.card_insert_le x ({y, z'} : Finset V)
    have h2 := Finset.card_insert_le y ({z'} : Finset V)
    rw [Finset.card_singleton] at h2
    omega
  exact hsmall ({x, y, z'} : Finset V) hCcard h5

private lemma n16_445_contra_four (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (a b c x y u v : V)
    (haA : a ∈ A) (hbA : b ∈ A) (hcA : c ∈ A) (hAcard : A.card = 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : G.Adj x a) (hyb : G.Adj y b) (hxy : G.Adj x y)
    (huc : G.Adj u c) (huv : G.Adj u v) (hvd : G.Adj v a ∨ G.Adj v b)
    (hsmall : ∀ C : Finset V, C.card ≤ 4 → ¬ IsConnectedSet G (A ∪ C)) : False := by
  classical
  have hcardabc : ({a, b, c} : Finset V).card = 3 := by
    rw [show ({a, b, c} : Finset V) = insert a (insert b {c}) from rfl,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; exact hbc
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact hab h
      · exact hac h
  have hsubabc : ({a, b, c} : Finset V) ⊆ A := by
    intro w hw
    rcases Finset.mem_insert.mp hw with h | h2
    · rw [h]; exact haA
    · rcases Finset.mem_insert.mp h2 with h | h3
      · rw [h]; exact hbA
      · rw [Finset.mem_singleton.mp h3]; exact hcA
  have hAeq : A = ({a, b, c} : Finset V) :=
    (Finset.eq_of_subset_of_card_le hsubabc (by rw [hcardabc, hAcard])).symm
  have h0 : IsConnectedSet G ({a} : Finset V) := isConnectedSet_singleton G a
  have h1 := isConnectedSet_insert_of_adj G h0 (Finset.mem_singleton_self a) hxa
  have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self x _) hxy.symm
  have h3 := isConnectedSet_insert_of_adj G h2 (Finset.mem_insert_self y _) hyb.symm
  have h4 : IsConnectedSet G (insert v (insert b (insert y (insert x ({a} : Finset V))))) := by
    rcases hvd with h | h
    · exact isConnectedSet_insert_of_adj G h3
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self a)))) h
    · exact isConnectedSet_insert_of_adj G h3
        (Finset.mem_insert_self b (insert y (insert x ({a} : Finset V)))) h
  have h5 := isConnectedSet_insert_of_adj G h4
    (Finset.mem_insert_self v (insert b (insert y (insert x ({a} : Finset V))))) huv
  have h6 := isConnectedSet_insert_of_adj G h5
    (Finset.mem_insert_self u (insert v (insert b (insert y (insert x ({a} : Finset V))))))
    huc.symm
  have hset : A ∪ ({x, y, u, v} : Finset V) =
      insert c (insert u (insert v (insert b (insert y (insert x ({a} : Finset V)))))) := by
    apply Finset.Subset.antisymm
    · intro w hw
      rcases Finset.mem_union.mp hw with hwA | hwC
      · have hw' : w ∈ ({a, b, c} : Finset V) := hAeq ▸ hwA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
        rcases hw' with h | h | h
        · rw [h]; simp
        · rw [h]; simp
        · rw [h]; simp
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hwC
        rcases hwC with h | h | h | h
        · rw [h]; simp
        · rw [h]; simp
        · rw [h]; simp
        · rw [h]; simp
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h | h | h | h | h
      · rw [h]; exact Finset.mem_union_left _ hcA
      · rw [h]; exact Finset.mem_union_right _ (by simp)
      · rw [h]; exact Finset.mem_union_right _ (by simp)
      · rw [h]; exact Finset.mem_union_left _ hbA
      · rw [h]; exact Finset.mem_union_right _ (by simp)
      · rw [h]; exact Finset.mem_union_right _ (by simp)
      · rw [h]; exact Finset.mem_union_left _ haA
  rw [← hset] at h6
  have hCcard : ({x, y, u, v} : Finset V).card ≤ 4 := by
    have h1 := Finset.card_insert_le x ({y, u, v} : Finset V)
    have h2 := Finset.card_insert_le y ({u, v} : Finset V)
    have h3 := Finset.card_insert_le u ({v} : Finset V)
    rw [Finset.card_singleton] at h3
    omega
  exact hsmall ({x, y, u, v} : Finset V) hCcard h6

private lemma C445_nbr_notA (G : SimpleGraph V) [DecidableRel G.Adj] (ctx : C445 G)
    {c z : V} (hc : c ∈ ({ctx.z, ctx.s1, ctx.s2} : Finset V)) (hadj : G.Adj c z) :
    z ∉ ({ctx.z, ctx.s1, ctx.s2} : Finset V) := by
  intro hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc hz
  rcases hc with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
  · exact G.loopless.irrefl _ hadj
  · exact ctx.hAindep.1 hadj
  · exact ctx.hAindep.2.1 hadj
  · exact ctx.hAindep.1 hadj.symm
  · exact G.loopless.irrefl _ hadj
  · exact ctx.hAindep.2.2 hadj
  · exact ctx.hAindep.2.1 hadj.symm
  · exact ctx.hAindep.2.2 hadj.symm
  · exact G.loopless.irrefl _ hadj

private lemma C445_pick_Amem (G : SimpleGraph V) [DecidableRel G.Adj] (ctx : C445 G)
    (v : V) (hv : v ∈ ({ctx.z, ctx.s1, ctx.s2} : Finset V)) :
    v = ctx.z ∨ v = ctx.s1 ∨ v = ctx.s2 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  exact hv

private lemma C445_R_conn (G : SimpleGraph V) [DecidableRel G.Adj] (ctx : C445 G) :
    IsConnectedSet G ctx.R := by
  have hne : ctx.R.Nonempty := Finset.card_pos.mp (by rw [ctx.hRc]; omega)
  refine ⟨hne, ?_⟩
  intro x hx y hy
  obtain ⟨w, hwR, hwlen⟩ := C445_R_walk G ctx x hx y hy
  exact ⟨w, fun z hz => hwR z hz⟩

private lemma C445_claimA (G : SimpleGraph V) [DecidableRel G.Adj] (ctx : C445 G)
    (hPpair : ∃ x ∈ ctx.P, ∃ y ∈ ctx.P, ∃ a b : V,
      a ∈ ({ctx.z, ctx.s1, ctx.s2} : Finset V) ∧ b ∈ ({ctx.z, ctx.s1, ctx.s2} : Finset V) ∧
      a ≠ b ∧ G.Adj x a ∧ G.Adj y b) :
    ∃ D0 : Finset V, IsConnectedSet G D0 ∧ ctx.z ∈ D0 ∧ ctx.s1 ∈ D0 ∧ ctx.s2 ∈ D0 ∧
      1 ≤ (D0 ∩ ctx.R).card ∧ D0.card ≤ 8 := by
  classical
  obtain ⟨x, hxP, y, hyP, a, b, haA, hbA, hab, hxa, hyb⟩ := hPpair
  let A : Finset V := {ctx.z, ctx.s1, ctx.s2}
  have hAmem : ∀ v : V, v ∈ A ↔ v = ctx.z ∨ v = ctx.s1 ∨ v = ctx.s2 := fun v => by
    dsimp only [A]; simp
  have hAcard : A.card = 3 := n16_445_A_card ctx.z ctx.s1 ctx.s2 ctx.hzs1 ctx.hzs2 ctx.hs12
  have hzA : ctx.z ∈ A := (hAmem _).mpr (Or.inl rfl)
  have hs1A : ctx.s1 ∈ A := (hAmem _).mpr (Or.inr (Or.inl rfl))
  have hs2A : ctx.s2 ∈ A := (hAmem _).mpr (Or.inr (Or.inr rfl))
  have hxne : x ≠ y := by
    intro h
    exact ctx.hnoTwoA x (ctx.hPA x hxP) a b haA hbA hab ⟨hxa, h ▸ hyb⟩
  have hxy : G.Adj x y := C445_hunivP G ctx x hxP a haA hxa y hyP (Ne.symm hxne)
  obtain ⟨c, hcA, hca, hcb⟩ := three_pick ctx.z ctx.s1 ctx.s2 a b ctx.hzs1 ctx.hzs2 ctx.hs12
      ((hAmem a).mp haA) ((hAmem b).mp hbA) hab
  have hcA' : c ∈ A := (hAmem c).mpr hcA
  have hAeq : A = ({a, b, c} : Finset V) :=
    pick_three ctx.z ctx.s1 ctx.s2 a b c ctx.hzs1 ctx.hzs2 ctx.hs12 haA hbA hcA' hab
      (Ne.symm hca) (Ne.symm hcb)
  have hdab : ∀ d : V, d ∈ A → d ≠ c → d = a ∨ d = b := by
    intro d hd hdc
    have hd' : d ∈ ({a, b, c} : Finset V) := hAeq ▸ hd
    rcases Finset.mem_insert.mp hd' with h1 | h2
    · exact Or.inl h1
    · rcases Finset.mem_insert.mp h2 with h2' | h3
      · exact Or.inr h2'
      · exact absurd (Finset.mem_singleton.mp h3) hdc
  have hPc_no : ∀ w ∈ ctx.P, ¬ G.Adj w c := by
    intro w hw hwc
    have hwne : w ≠ y := by
      intro h; subst h
      exact ctx.hnoTwoA w (ctx.hPA w hw) c b hcA' hbA hcb ⟨hwc, hyb⟩
    have hwy : G.Adj w y := C445_hunivP G ctx w hw c hcA' hwc y hyP (Ne.symm hwne)
    exact n16_445_contra_three G A a b c x y w haA hbA hcA' hAcard hab (Ne.symm hca)
      (Ne.symm hcb) hxa hyb hxy hwy hwc ctx.hsmall
  by_cases hQc : ∃ u ∈ ctx.Q, G.Adj u c
  · obtain ⟨u, huQ, huc⟩ := hQc
    have hQall : ∀ v ∈ ctx.Q, G.Adj v c := by
      intro v hv
      by_contra hvc
      obtain ⟨d, hdA, hvd, hdc⟩ : ∃ d ∈ A, G.Adj v d ∧ d ≠ c := by
        rcases ctx.hdomQ v hv with h1 | h1 | h1
        · exact ⟨ctx.s1, hs1A, h1, fun h => hvc (h ▸ h1)⟩
        · exact ⟨ctx.s2, hs2A, h1, fun h => hvc (h ▸ h1)⟩
        · exact ⟨ctx.z, hzA, h1, fun h => hvc (h ▸ h1)⟩
      have huv : u ≠ v := by
        intro h; subst h
        exact ctx.hnoTwoA u (ctx.hQA u huQ) c d hcA' hdA (Ne.symm hdc) ⟨huc, hvd⟩
      have huvadj : G.Adj u v := C445_hunivQ G ctx u huQ c hcA' huc v hv (Ne.symm huv)
      have hvd' : G.Adj v a ∨ G.Adj v b := by
        rcases hdab d hdA hdc with h | h
        · exact Or.inl (h ▸ hvd)
        · exact Or.inr (h ▸ hvd)
      exact n16_445_contra_four G A a b c x y u v haA hbA hcA' hAcard hab
        (Ne.symm hca) (Ne.symm hcb) hxa hyb hxy huc huvadj hvd' ctx.hsmall
    have hRc_ne : ∃ r ∈ ctx.R, G.Adj r c := by
      by_contra hcon
      have hproper : ∃ yy : V, yy ∉ insert c ctx.Q := by
        refine ⟨a, ?_⟩
        intro hmem
        rcases Finset.mem_insert.mp hmem with h | h
        · exact hca h.symm
        · exact ctx.hQA a h haA
      apply n16_445_closed_contra G ctx.hConn (insert c ctx.Q)
        ⟨c, Finset.mem_insert_self _ _⟩ hproper
      intro w hw z hwz
      rcases Finset.mem_insert.mp hw with hwc | hwQ
      · rw [hwc] at hwz
        have hzA' : z ∉ A := C445_nbr_notA G ctx hcA' hwz
        rcases ctx.hcover z hzA' with hzP | hzQ | hzR
        · exact absurd hwz.symm (hPc_no z hzP)
        · exact Finset.mem_insert_of_mem hzQ
        · exact absurd ⟨z, hzR, hwz.symm⟩ hcon
      · rcases ctx.hclsQ w hwQ z hwz with hzQ | hzs1 | hzs2 | hzz
        · exact Finset.mem_insert_of_mem hzQ
        · rw [hzs1]
          by_cases h1 : ctx.s1 = c
          · rw [h1]; exact Finset.mem_insert_self _ _
          · exact absurd ⟨hQall w hwQ, hzs1 ▸ hwz⟩
              (ctx.hnoTwoA w (ctx.hQA w hwQ) c ctx.s1 hcA' hs1A (Ne.symm h1))
        · rw [hzs2]
          by_cases h1 : ctx.s2 = c
          · rw [h1]; exact Finset.mem_insert_self _ _
          · exact absurd ⟨hQall w hwQ, hzs2 ▸ hwz⟩
              (ctx.hnoTwoA w (ctx.hQA w hwQ) c ctx.s2 hcA' hs2A (Ne.symm h1))
        · rw [hzz]
          by_cases h1 : ctx.z = c
          · rw [h1]; exact Finset.mem_insert_self _ _
          · exact absurd ⟨hQall w hwQ, hzz ▸ hwz⟩
              (ctx.hnoTwoA w (ctx.hQA w hwQ) c ctx.z hcA' hzA (Ne.symm h1))
    have hRab_ne : ∃ s ∈ ctx.R, G.Adj s a ∨ G.Adj s b := by
      by_contra hcon
      have hproper : ∃ yy : V, yy ∉ insert c (ctx.Q ∪ ctx.R) := by
        refine ⟨a, ?_⟩
        intro hmem
        rcases Finset.mem_insert.mp hmem with h | h
        · exact hca h.symm
        · rcases Finset.mem_union.mp h with hQ | hR
          · exact ctx.hQA a hQ haA
          · exact ctx.hRA a hR haA
      apply n16_445_closed_contra G ctx.hConn (insert c (ctx.Q ∪ ctx.R))
        ⟨c, Finset.mem_insert_self _ _⟩ hproper
      intro w hw z hwz
      rcases Finset.mem_insert.mp hw with hwc | hwQR
      · rw [hwc] at hwz
        have hzA' : z ∉ A := C445_nbr_notA G ctx hcA' hwz
        rcases ctx.hcover z hzA' with hzP | hzQ | hzR
        · exact absurd hwz.symm (hPc_no z hzP)
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hzQ)
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hzR)
      · rcases Finset.mem_union.mp hwQR with hwQ | hwR
        · rcases ctx.hclsQ w hwQ z hwz with hzQ | hzs1 | hzs2 | hzz
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hzQ)
          · rw [hzs1]
            by_cases h1 : ctx.s1 = c
            · rw [h1]; exact Finset.mem_insert_self _ _
            · exact absurd ⟨hQall w hwQ, hzs1 ▸ hwz⟩
                (ctx.hnoTwoA w (ctx.hQA w hwQ) c ctx.s1 hcA' hs1A (Ne.symm h1))
          · rw [hzs2]
            by_cases h1 : ctx.s2 = c
            · rw [h1]; exact Finset.mem_insert_self _ _
            · exact absurd ⟨hQall w hwQ, hzs2 ▸ hwz⟩
                (ctx.hnoTwoA w (ctx.hQA w hwQ) c ctx.s2 hcA' hs2A (Ne.symm h1))
          · rw [hzz]
            by_cases h1 : ctx.z = c
            · rw [h1]; exact Finset.mem_insert_self _ _
            · exact absurd ⟨hQall w hwQ, hzz ▸ hwz⟩
                (ctx.hnoTwoA w (ctx.hQA w hwQ) c ctx.z hcA' hzA (Ne.symm h1))
        · rcases ctx.hclsR w hwR z hwz with hzR | hzs1 | hzs2 | hzz
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hzR)
          · rw [hzs1]
            by_cases h1 : ctx.s1 = c
            · rw [h1]; exact Finset.mem_insert_self _ _
            · rcases hdab ctx.s1 hs1A h1 with h | h
              · exact absurd (Or.inl (h ▸ hzs1 ▸ hwz)) (fun hor => hcon ⟨w, hwR, hor⟩)
              · exact absurd (Or.inr (h ▸ hzs1 ▸ hwz)) (fun hor => hcon ⟨w, hwR, hor⟩)
          · rw [hzs2]
            by_cases h1 : ctx.s2 = c
            · rw [h1]; exact Finset.mem_insert_self _ _
            · rcases hdab ctx.s2 hs2A h1 with h | h
              · exact absurd (Or.inl (h ▸ hzs2 ▸ hwz)) (fun hor => hcon ⟨w, hwR, hor⟩)
              · exact absurd (Or.inr (h ▸ hzs2 ▸ hwz)) (fun hor => hcon ⟨w, hwR, hor⟩)
          · rw [hzz]
            by_cases h1 : ctx.z = c
            · rw [h1]; exact Finset.mem_insert_self _ _
            · rcases hdab ctx.z hzA h1 with h | h
              · exact absurd (Or.inl (h ▸ hzz ▸ hwz)) (fun hor => hcon ⟨w, hwR, hor⟩)
              · exact absurd (Or.inr (h ▸ hzz ▸ hwz)) (fun hor => hcon ⟨w, hwR, hor⟩)
    obtain ⟨r, hrR, hrc⟩ := hRc_ne
    obtain ⟨s, hsR, hsa⟩ := hRab_ne
    have hrs : r ≠ s := by
      intro h; subst h
      rcases hsa with hsa | hsb
      · exact ctx.hnoTwoA r (ctx.hRA r hrR) c a hcA' haA hca ⟨hrc, hsa⟩
      · exact ctx.hnoTwoA r (ctx.hRA r hrR) c b hcA' hbA hcb ⟨hrc, hsb⟩
    obtain ⟨w, hwR, hwlen⟩ := C445_R_walk G ctx r hrR s hsR
    obtain ⟨D0, hD0c, hD0card, hD0R, hD0A⟩ :=
      n16_445_build_pair G A ctx.R a b c x y r s w haA hbA hcA' hAcard hab
        (Ne.symm hca) (Ne.symm hcb) hxa hyb hxy hrc hsa hwR hwlen
    exact ⟨D0, hD0c, hD0A hzA, hD0A hs1A, hD0A hs2A, hD0R, hD0card⟩
  · have hQc0 : ∀ w ∈ ctx.Q, ¬ G.Adj w c := by
      intro w hw hwc; exact hQc ⟨w, hw, hwc⟩
    have hcne : ∃ w : V, G.Adj c w := by
      by_cases hcz : c = ctx.z
      · rw [hcz]; exact ctx.hz_nbr
      · have hdeg := ctx.hrest c hcz
        have hpos : 0 < (G.neighborFinset c).card := by
          rw [G.card_neighborFinset_eq_degree]; omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        exact ⟨w, (G.mem_neighborFinset c w).mp hw⟩
    have hRc_ne : ∃ r ∈ ctx.R, G.Adj r c := by
      obtain ⟨w, hwc⟩ := hcne
      have hwA' : w ∉ A := C445_nbr_notA G ctx hcA' hwc
      rcases ctx.hcover w hwA' with hwP | hwQ | hwR
      · exact absurd hwc.symm (hPc_no w hwP)
      · exact absurd hwc.symm (hQc0 w hwQ)
      · exact ⟨w, hwR, hwc.symm⟩
    have hRab_ne : ∃ s ∈ ctx.R, G.Adj s a ∨ G.Adj s b := by
      by_contra hcon
      have hproper : ∃ yy : V, yy ∉ insert c ctx.R := by
        refine ⟨a, ?_⟩
        intro hmem
        rcases Finset.mem_insert.mp hmem with h | h
        · exact hca h.symm
        · exact ctx.hRA a h haA
      apply n16_445_closed_contra G ctx.hConn (insert c ctx.R)
        ⟨c, Finset.mem_insert_self _ _⟩ hproper
      intro w hw z hwz
      rcases Finset.mem_insert.mp hw with hwc | hwR
      · rw [hwc] at hwz
        have hzA' : z ∉ A := C445_nbr_notA G ctx hcA' hwz
        rcases ctx.hcover z hzA' with hzP | hzQ | hzR
        · exact absurd hwz.symm (hPc_no z hzP)
        · exact absurd hwz.symm (hQc0 z hzQ)
        · exact Finset.mem_insert_of_mem hzR
      · rcases ctx.hclsR w hwR z hwz with hzR | hzs1 | hzs2 | hzz
        · exact Finset.mem_insert_of_mem hzR
        · rw [hzs1]
          by_cases h1 : ctx.s1 = c
          · rw [h1]; exact Finset.mem_insert_self _ _
          · rcases hdab ctx.s1 hs1A h1 with h | h
            · exact absurd (Or.inl (h ▸ hzs1 ▸ hwz)) (fun hor => hcon ⟨w, hwR, hor⟩)
            · exact absurd (Or.inr (h ▸ hzs1 ▸ hwz)) (fun hor => hcon ⟨w, hwR, hor⟩)
        · rw [hzs2]
          by_cases h1 : ctx.s2 = c
          · rw [h1]; exact Finset.mem_insert_self _ _
          · rcases hdab ctx.s2 hs2A h1 with h | h
            · exact absurd (Or.inl (h ▸ hzs2 ▸ hwz)) (fun hor => hcon ⟨w, hwR, hor⟩)
            · exact absurd (Or.inr (h ▸ hzs2 ▸ hwz)) (fun hor => hcon ⟨w, hwR, hor⟩)
        · rw [hzz]
          by_cases h1 : ctx.z = c
          · rw [h1]; exact Finset.mem_insert_self _ _
          · rcases hdab ctx.z hzA h1 with h | h
            · exact absurd (Or.inl (h ▸ hzz ▸ hwz)) (fun hor => hcon ⟨w, hwR, hor⟩)
            · exact absurd (Or.inr (h ▸ hzz ▸ hwz)) (fun hor => hcon ⟨w, hwR, hor⟩)
    obtain ⟨r, hrR, hrc⟩ := hRc_ne
    obtain ⟨s, hsR, hsa⟩ := hRab_ne
    have hrs : r ≠ s := by
      intro h; subst h
      rcases hsa with hsa | hsb
      · exact ctx.hnoTwoA r (ctx.hRA r hrR) c a hcA' haA hca ⟨hrc, hsa⟩
      · exact ctx.hnoTwoA r (ctx.hRA r hrR) c b hcA' hbA hcb ⟨hrc, hsb⟩
    obtain ⟨w, hwR, hwlen⟩ := C445_R_walk G ctx r hrR s hsR
    obtain ⟨D0, hD0c, hD0card, hD0R, hD0A⟩ :=
      n16_445_build_pair G A ctx.R a b c x y r s w haA hbA hcA' hAcard hab
        (Ne.symm hca) (Ne.symm hcb) hxa hyb hxy hrc hsa hwR hwlen
    exact ⟨D0, hD0c, hD0A hzA, hD0A hs1A, hD0A hs2A, hD0R, hD0card⟩

private lemma C445_claimB (G : SimpleGraph V) [DecidableRel G.Adj] (ctx : C445 G)
    (p : V) (hpA : p ∈ ({ctx.z, ctx.s1, ctx.s2} : Finset V))
    (hpP : ∀ v ∈ ctx.P, G.Adj v p)
    (hQpair : ∃ x ∈ ctx.Q, ∃ y ∈ ctx.Q, ∃ a b : V,
      a ∈ ({ctx.z, ctx.s1, ctx.s2} : Finset V) ∧ b ∈ ({ctx.z, ctx.s1, ctx.s2} : Finset V) ∧
      a ≠ b ∧ G.Adj x a ∧ G.Adj y b) :
    ∃ D0 : Finset V, IsConnectedSet G D0 ∧ ctx.z ∈ D0 ∧ ctx.s1 ∈ D0 ∧ ctx.s2 ∈ D0 ∧
      1 ≤ (D0 ∩ ctx.R).card ∧ D0.card ≤ 8 := by
  classical
  obtain ⟨x, hxQ, y, hyQ, a, b, haA, hbA, hab, hxa, hyb⟩ := hQpair
  let A : Finset V := {ctx.z, ctx.s1, ctx.s2}
  have hAmem : ∀ v : V, v ∈ A ↔ v = ctx.z ∨ v = ctx.s1 ∨ v = ctx.s2 := fun v => by
    dsimp only [A]; simp
  have hAcard : A.card = 3 := n16_445_A_card ctx.z ctx.s1 ctx.s2 ctx.hzs1 ctx.hzs2 ctx.hs12
  have hzA : ctx.z ∈ A := (hAmem _).mpr (Or.inl rfl)
  have hs1A : ctx.s1 ∈ A := (hAmem _).mpr (Or.inr (Or.inl rfl))
  have hs2A : ctx.s2 ∈ A := (hAmem _).mpr (Or.inr (Or.inr rfl))
  have hxne : x ≠ y := by
    intro h
    exact ctx.hnoTwoA x (ctx.hQA x hxQ) a b haA hbA hab ⟨hxa, h ▸ hyb⟩
  have hxy : G.Adj x y := C445_hunivQ G ctx x hxQ a haA hxa y hyQ (Ne.symm hxne)
  obtain ⟨c, hcA, hca, hcb⟩ := three_pick ctx.z ctx.s1 ctx.s2 a b ctx.hzs1 ctx.hzs2 ctx.hs12
      ((hAmem a).mp haA) ((hAmem b).mp hbA) hab
  have hcA' : c ∈ A := (hAmem c).mpr hcA
  have hAeq : A = ({a, b, c} : Finset V) :=
    pick_three ctx.z ctx.s1 ctx.s2 a b c ctx.hzs1 ctx.hzs2 ctx.hs12 haA hbA hcA' hab
      (Ne.symm hca) (Ne.symm hcb)
  have hdab : ∀ d : V, d ∈ A → d ≠ c → d = a ∨ d = b := by
    intro d hd hdc
    have hd' : d ∈ ({a, b, c} : Finset V) := hAeq ▸ hd
    rcases Finset.mem_insert.mp hd' with h1 | h2
    · exact Or.inl h1
    · rcases Finset.mem_insert.mp h2 with h2' | h3
      · exact Or.inr h2'
      · exact absurd (Finset.mem_singleton.mp h3) hdc
  -- `Q` has no vertex adjacent to `c`
  have hQc0 : ∀ w ∈ ctx.Q, ¬ G.Adj w c := by
    intro w hw hwc
    have hwne : w ≠ y := by
      intro h; subst h
      exact ctx.hnoTwoA w (ctx.hQA w hw) c b hcA' hbA hcb ⟨hwc, hyb⟩
    have hwy : G.Adj w y := C445_hunivQ G ctx w hw c hcA' hwc y hyQ (Ne.symm hwne)
    exact n16_445_contra_three G A a b c x y w haA hbA hcA' hAcard hab (Ne.symm hca)
      (Ne.symm hcb) hxa hyb hxy hwy hwc ctx.hsmall
  have hcne : ∃ w : V, G.Adj c w := by
    by_cases hcz : c = ctx.z
    · rw [hcz]; exact ctx.hz_nbr
    · have hdeg := ctx.hrest c hcz
      have hpos : 0 < (G.neighborFinset c).card := by
        rw [G.card_neighborFinset_eq_degree]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      exact ⟨w, (G.mem_neighborFinset c w).mp hw⟩
  by_cases hpc : p = c
  · -- case p = c : `P` is the single-coloured fibre at `c`
    have hpP' : ∀ v ∈ ctx.P, G.Adj v c := fun v hv => hpc ▸ hpP v hv
    have hPonly : ∀ w ∈ ctx.P, ∀ w' : V, w' ∈ A → G.Adj w w' → w' = c := by
      intro w hw w' hw' hadj
      by_contra hne
      exact ctx.hnoTwoA w (ctx.hPA w hw) c w' hcA' hw' (Ne.symm hne) ⟨hpP' w hw, hadj⟩
    have hRc_ne : ∃ r ∈ ctx.R, G.Adj r c := by
      by_contra hcon
      have hproper : ∃ yy : V, yy ∉ insert c ctx.P := by
        refine ⟨a, ?_⟩
        intro hmem
        rcases Finset.mem_insert.mp hmem with h | h
        · exact hca h.symm
        · exact ctx.hPA a h haA
      apply n16_445_closed_contra G ctx.hConn (insert c ctx.P)
        ⟨c, Finset.mem_insert_self _ _⟩ hproper
      intro w hw z hwz
      rcases Finset.mem_insert.mp hw with hwc | hwP
      · rw [hwc] at hwz
        have hzA' : z ∉ A := C445_nbr_notA G ctx hcA' hwz
        rcases ctx.hcover z hzA' with hzP | hzQ | hzR
        · exact Finset.mem_insert_of_mem hzP
        · exact absurd hwz.symm (hQc0 z hzQ)
        · exact absurd ⟨z, hzR, hwz.symm⟩ hcon
      · rcases ctx.hclsP w hwP z hwz with hzP | hzs1 | hzs2 | hzz
        · exact Finset.mem_insert_of_mem hzP
        · have hz' := hPonly w hwP z (by rw [hzs1]; exact hs1A) hwz
          rw [hz']; exact Finset.mem_insert_self _ _
        · have hz' := hPonly w hwP z (by rw [hzs2]; exact hs2A) hwz
          rw [hz']; exact Finset.mem_insert_self _ _
        · have hz' := hPonly w hwP z (by rw [hzz]; exact hzA) hwz
          rw [hz']; exact Finset.mem_insert_self _ _
    have hRab_ne : ∃ s ∈ ctx.R, G.Adj s a ∨ G.Adj s b := by
      by_contra hcon
      have hRonly : ∀ w ∈ ctx.R, ∀ w' : V, w' ∈ A → G.Adj w w' → w' = c := by
        intro w hw w' hw' hadj
        by_contra hne
        rcases hdab w' hw' hne with h | h
        · exact hcon ⟨w, hw, Or.inl (h ▸ hadj)⟩
        · exact hcon ⟨w, hw, Or.inr (h ▸ hadj)⟩
      have hproper : ∃ yy : V, yy ∉ insert c (ctx.P ∪ ctx.R) := by
        refine ⟨a, ?_⟩
        intro hmem
        rcases Finset.mem_insert.mp hmem with h | h
        · exact hca h.symm
        · rcases Finset.mem_union.mp h with hP | hR
          · exact ctx.hPA a hP haA
          · exact ctx.hRA a hR haA
      apply n16_445_closed_contra G ctx.hConn (insert c (ctx.P ∪ ctx.R))
        ⟨c, Finset.mem_insert_self _ _⟩ hproper
      intro w hw z hwz
      rcases Finset.mem_insert.mp hw with hwc | hwPR
      · rw [hwc] at hwz
        have hzA' : z ∉ A := C445_nbr_notA G ctx hcA' hwz
        rcases ctx.hcover z hzA' with hzP | hzQ | hzR
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hzP)
        · exact absurd hwz.symm (hQc0 z hzQ)
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hzR)
      · rcases Finset.mem_union.mp hwPR with hwP | hwR
        · rcases ctx.hclsP w hwP z hwz with hzP | hzs1 | hzs2 | hzz
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hzP)
          · have hz' := hPonly w hwP z (by rw [hzs1]; exact hs1A) hwz
            rw [hz']; exact Finset.mem_insert_self _ _
          · have hz' := hPonly w hwP z (by rw [hzs2]; exact hs2A) hwz
            rw [hz']; exact Finset.mem_insert_self _ _
          · have hz' := hPonly w hwP z (by rw [hzz]; exact hzA) hwz
            rw [hz']; exact Finset.mem_insert_self _ _
        · rcases ctx.hclsR w hwR z hwz with hzR | hzs1 | hzs2 | hzz
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hzR)
          · have hz' := hRonly w hwR z (by rw [hzs1]; exact hs1A) hwz
            rw [hz']; exact Finset.mem_insert_self _ _
          · have hz' := hRonly w hwR z (by rw [hzs2]; exact hs2A) hwz
            rw [hz']; exact Finset.mem_insert_self _ _
          · have hz' := hRonly w hwR z (by rw [hzz]; exact hzA) hwz
            rw [hz']; exact Finset.mem_insert_self _ _
    obtain ⟨r, hrR, hrc⟩ := hRc_ne
    obtain ⟨s, hsR, hsa⟩ := hRab_ne
    have hrs : r ≠ s := by
      intro h; subst h
      rcases hsa with hsa | hsb
      · exact ctx.hnoTwoA r (ctx.hRA r hrR) c a hcA' haA hca ⟨hrc, hsa⟩
      · exact ctx.hnoTwoA r (ctx.hRA r hrR) c b hcA' hbA hcb ⟨hrc, hsb⟩
    obtain ⟨w, hwR, hwlen⟩ := C445_R_walk G ctx r hrR s hsR
    obtain ⟨D0, hD0c, hD0card, hD0R, hD0A⟩ :=
      n16_445_build_pair G A ctx.R a b c x y r s w haA hbA hcA' hAcard hab
        (Ne.symm hca) (Ne.symm hcb) hxa hyb hxy hrc hsa hwR hwlen
    exact ⟨D0, hD0c, hD0A hzA, hD0A hs1A, hD0A hs2A, hD0R, hD0card⟩
  · -- case p ≠ c : `p ∈ {a, b}`
    have hPonly : ∀ w ∈ ctx.P, ∀ w' : V, w' ∈ A → G.Adj w w' → w' = p := by
      intro w hw w' hw' hadj
      by_contra hne
      exact ctx.hnoTwoA w (ctx.hPA w hw) p w' hpA hw' (Ne.symm hne) ⟨hpP w hw, hadj⟩
    have hRc_ne : ∃ r ∈ ctx.R, G.Adj r c := by
      obtain ⟨w, hwc⟩ := hcne
      have hwA' : w ∉ A := C445_nbr_notA G ctx hcA' hwc
      rcases ctx.hcover w hwA' with hwP | hwQ | hwR
      · exact absurd (hPonly w hwP c hcA' hwc.symm).symm hpc
      · exact absurd hwc.symm (hQc0 w hwQ)
      · exact ⟨w, hwR, hwc.symm⟩
    have hRab_ne : ∃ s ∈ ctx.R, G.Adj s a ∨ G.Adj s b := by
      by_contra hcon
      have hproper : ∃ yy : V, yy ∉ insert c ctx.R := by
        refine ⟨a, ?_⟩
        intro hmem
        rcases Finset.mem_insert.mp hmem with h | h
        · exact hca h.symm
        · exact ctx.hRA a h haA
      apply n16_445_closed_contra G ctx.hConn (insert c ctx.R)
        ⟨c, Finset.mem_insert_self _ _⟩ hproper
      intro w hw z hwz
      rcases Finset.mem_insert.mp hw with hwc | hwR
      · rw [hwc] at hwz
        have hzA' : z ∉ A := C445_nbr_notA G ctx hcA' hwz
        rcases ctx.hcover z hzA' with hzP | hzQ | hzR
        · exact absurd (hPonly z hzP c hcA' hwz.symm).symm hpc
        · exact absurd hwz.symm (hQc0 z hzQ)
        · exact Finset.mem_insert_of_mem hzR
      · rcases ctx.hclsR w hwR z hwz with hzR | hzs1 | hzs2 | hzz
        · exact Finset.mem_insert_of_mem hzR
        · rw [hzs1]; by_cases h1 : ctx.s1 = c
          · rw [h1]; exact Finset.mem_insert_self _ _
          · rcases hdab ctx.s1 hs1A h1 with h | h
            · exact absurd (Or.inl (h ▸ hzs1 ▸ hwz)) (fun hor => hcon ⟨w, hwR, hor⟩)
            · exact absurd (Or.inr (h ▸ hzs1 ▸ hwz)) (fun hor => hcon ⟨w, hwR, hor⟩)
        · rw [hzs2]; by_cases h1 : ctx.s2 = c
          · rw [h1]; exact Finset.mem_insert_self _ _
          · rcases hdab ctx.s2 hs2A h1 with h | h
            · exact absurd (Or.inl (h ▸ hzs2 ▸ hwz)) (fun hor => hcon ⟨w, hwR, hor⟩)
            · exact absurd (Or.inr (h ▸ hzs2 ▸ hwz)) (fun hor => hcon ⟨w, hwR, hor⟩)
        · rw [hzz]; by_cases h1 : ctx.z = c
          · rw [h1]; exact Finset.mem_insert_self _ _
          · rcases hdab ctx.z hzA h1 with h | h
            · exact absurd (Or.inl (h ▸ hzz ▸ hwz)) (fun hor => hcon ⟨w, hwR, hor⟩)
            · exact absurd (Or.inr (h ▸ hzz ▸ hwz)) (fun hor => hcon ⟨w, hwR, hor⟩)
    obtain ⟨r, hrR, hrc⟩ := hRc_ne
    obtain ⟨s, hsR, hsa⟩ := hRab_ne
    have hrs : r ≠ s := by
      intro h; subst h
      rcases hsa with hsa | hsb
      · exact ctx.hnoTwoA r (ctx.hRA r hrR) c a hcA' haA hca ⟨hrc, hsa⟩
      · exact ctx.hnoTwoA r (ctx.hRA r hrR) c b hcA' hbA hcb ⟨hrc, hsb⟩
    obtain ⟨w, hwR, hwlen⟩ := C445_R_walk G ctx r hrR s hsR
    obtain ⟨D0, hD0c, hD0card, hD0R, hD0A⟩ :=
      n16_445_build_pair G A ctx.R a b c x y r s w haA hbA hcA' hAcard hab
        (Ne.symm hca) (Ne.symm hcb) hxa hyb hxy hrc hsa hwR hwlen
    exact ⟨D0, hD0c, hD0A hzA, hD0A hs1A, hD0A hs2A, hD0R, hD0card⟩

private lemma C445_claimC (G : SimpleGraph V) [DecidableRel G.Adj] (ctx : C445 G)
    (p q : V) (hpA : p ∈ ({ctx.z, ctx.s1, ctx.s2} : Finset V))
    (hpP : ∀ v ∈ ctx.P, G.Adj v p)
    (hqA : q ∈ ({ctx.z, ctx.s1, ctx.s2} : Finset V))
    (hqQ : ∀ v ∈ ctx.Q, G.Adj v q) :
    ∃ D0 : Finset V, IsConnectedSet G D0 ∧ ctx.z ∈ D0 ∧ ctx.s1 ∈ D0 ∧ ctx.s2 ∈ D0 ∧
      1 ≤ (D0 ∩ ctx.R).card ∧ D0.card ≤ 8 := by
  classical
  let A : Finset V := {ctx.z, ctx.s1, ctx.s2}
  have hAmem : ∀ v : V, v ∈ A ↔ v = ctx.z ∨ v = ctx.s1 ∨ v = ctx.s2 := fun v => by
    dsimp only [A]; simp
  have hAcard : A.card = 3 := n16_445_A_card ctx.z ctx.s1 ctx.s2 ctx.hzs1 ctx.hzs2 ctx.hs12
  have hzA : ctx.z ∈ A := (hAmem _).mpr (Or.inl rfl)
  have hs1A : ctx.s1 ∈ A := (hAmem _).mpr (Or.inr (Or.inl rfl))
  have hs2A : ctx.s2 ∈ A := (hAmem _).mpr (Or.inr (Or.inr rfl))
  have hpz : p ≠ ctx.z := by
    intro h
    have hsub : ctx.P ⊆ G.neighborFinset ctx.z := by
      intro w hw
      exact (G.mem_neighborFinset ctx.z w).mpr (h ▸ hpP w hw).symm
    have h1 := Finset.card_le_card hsub
    rw [ctx.hPc, G.card_neighborFinset_eq_degree] at h1
    have hdz' := ctx.hdz
    omega
  have hqz : q ≠ ctx.z := by
    intro h
    have hsub : ctx.Q ⊆ G.neighborFinset ctx.z := by
      intro w hw
      exact (G.mem_neighborFinset ctx.z w).mpr (h ▸ hqQ w hw).symm
    have h1 := Finset.card_le_card hsub
    rw [ctx.hQc, G.card_neighborFinset_eq_degree] at h1
    have hdz' := ctx.hdz
    omega
  have hPonly : ∀ w ∈ ctx.P, ∀ w' : V, w' ∈ A → G.Adj w w' → w' = p := by
    intro w hw w' hw' hadj
    by_contra hne
    exact ctx.hnoTwoA w (ctx.hPA w hw) p w' hpA hw' (Ne.symm hne) ⟨hpP w hw, hadj⟩
  have hQonly_gen : ∀ (w : V), w ∈ ctx.Q → G.Adj w q → ∀ w' : V, w' ∈ A → G.Adj w w' → w' = q := by
    intro w hw hwq w' hw' hadj
    by_contra hne
    exact ctx.hnoTwoA w (ctx.hQA w hw) q w' hqA hw' (Ne.symm hne) ⟨hwq, hadj⟩
  by_cases hpq : p = q
  · -- p = q
    have hqQ' : ∀ w ∈ ctx.Q, G.Adj w p := fun w hw => hpq.symm ▸ hqQ w hw
    have hQonly : ∀ w ∈ ctx.Q, ∀ w' : V, w' ∈ A → G.Adj w w' → w' = p :=
      fun w hw w' hw' hadj => hpq.symm ▸ hQonly_gen w hw (hqQ w hw) w' hw' hadj
    have hbor : ∃ b : V, (b = ctx.s1 ∨ b = ctx.s2) ∧ b ≠ p ∧ (p = ctx.s1 ∨ p = ctx.s2) := by
      rcases (C445_pick_Amem G ctx p hpA) with h | h | h
      · exact absurd h hpz
      · exact ⟨ctx.s2, Or.inr rfl, fun hh => ctx.hs12 (h ▸ hh).symm, Or.inl h⟩
      · exact ⟨ctx.s1, Or.inl rfl, fun hh => ctx.hs12 (h ▸ hh), Or.inr h⟩
    obtain ⟨b, hb_or, hbp, hp_or⟩ := hbor
    have hbA : b ∈ A := by
      rcases hb_or with h | h
      · rw [h]; exact hs1A
      · rw [h]; exact hs2A
    have hbz : b ≠ ctx.z := by
      intro h
      rcases hb_or with hb1 | hb2
      · rw [hb1] at h; exact ctx.hzs1 h.symm
      · rw [hb2] at h; exact ctx.hzs2 h.symm
    have hRp_ne : ∃ r ∈ ctx.R, G.Adj r p := by
      by_contra hcon
      have hproper : ∃ yy : V, yy ∉ insert p (ctx.P ∪ ctx.Q) := by
        refine ⟨b, ?_⟩
        intro hmem
        rcases Finset.mem_insert.mp hmem with h | h
        · exact hbp h
        · rcases Finset.mem_union.mp h with hP | hQ
          · exact ctx.hPA b hP hbA
          · exact ctx.hQA b hQ hbA
      apply n16_445_closed_contra G ctx.hConn (insert p (ctx.P ∪ ctx.Q))
        ⟨p, Finset.mem_insert_self _ _⟩ hproper
      intro w hw z hwz
      rcases Finset.mem_insert.mp hw with hwp | hwPQ
      · rw [hwp] at hwz
        have hzA' : z ∉ A := C445_nbr_notA G ctx hpA hwz
        rcases ctx.hcover z hzA' with hzP | hzQ | hzR
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hzP)
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hzQ)
        · exact absurd ⟨z, hzR, hwz.symm⟩ hcon
      · rcases Finset.mem_union.mp hwPQ with hwP | hwQ
        · rcases ctx.hclsP w hwP z hwz with hzP | hzs1 | hzs2 | hzz
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hzP)
          · have hz' := hPonly w hwP z (by rw [hzs1]; exact hs1A) hwz
            rw [hz']; exact Finset.mem_insert_self _ _
          · have hz' := hPonly w hwP z (by rw [hzs2]; exact hs2A) hwz
            rw [hz']; exact Finset.mem_insert_self _ _
          · have hz' := hPonly w hwP z (by rw [hzz]; exact hzA) hwz
            rw [hz']; exact Finset.mem_insert_self _ _
        · rcases ctx.hclsQ w hwQ z hwz with hzQ | hzs1 | hzs2 | hzz
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hzQ)
          · have hz' := hQonly w hwQ z (by rw [hzs1]; exact hs1A) hwz
            rw [hz']; exact Finset.mem_insert_self _ _
          · have hz' := hQonly w hwQ z (by rw [hzs2]; exact hs2A) hwz
            rw [hz']; exact Finset.mem_insert_self _ _
          · have hz' := hQonly w hwQ z (by rw [hzz]; exact hzA) hwz
            rw [hz']; exact Finset.mem_insert_self _ _
    have hRz_ne : ∃ r ∈ ctx.R, G.Adj r ctx.z := by
      obtain ⟨w, hwz⟩ := ctx.hz_nbr
      have hwA' : w ∉ A := C445_nbr_notA G ctx hzA hwz
      rcases ctx.hcover w hwA' with hwP | hwQ | hwR
      · exact absurd (hPonly w hwP ctx.z hzA hwz.symm).symm hpz
      · exact absurd (hQonly w hwQ ctx.z hzA hwz.symm).symm hpz
      · exact ⟨w, hwR, hwz.symm⟩
    have hRb4 : 4 ≤ (ctx.R.filter (fun v => G.Adj v b)).card := by
      have hsub : G.neighborFinset b ⊆ ctx.R.filter (fun v => G.Adj v b) := by
        intro w hw
        have hwb : G.Adj b w := (G.mem_neighborFinset b w).mp hw
        have hwA' : w ∉ A := C445_nbr_notA G ctx hbA hwb
        rcases ctx.hcover w hwA' with hwP | hwQ | hwR
        · exact absurd (hPonly w hwP b hbA hwb.symm) hbp
        · exact absurd (hQonly w hwQ b hbA hwb.symm) hbp
        · exact Finset.mem_filter.mpr ⟨hwR, hwb.symm⟩
      have h1 := Finset.card_le_card hsub
      rw [G.card_neighborFinset_eq_degree] at h1
      have h2 := ctx.hrest b hbz
      omega
    have hRp1 : 1 ≤ (ctx.R.filter (fun v => G.Adj v p)).card := by
      obtain ⟨r, hrR, hrp⟩ := hRp_ne
      exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨hrR, hrp⟩⟩
    have hRz1 : 1 ≤ (ctx.R.filter (fun v => G.Adj v ctx.z)).card := by
      obtain ⟨r, hrR, hrz⟩ := hRz_ne
      exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨hrR, hrz⟩⟩
    have hd1 : Disjoint (ctx.R.filter (fun v => G.Adj v p))
        (ctx.R.filter (fun v => G.Adj v ctx.z)) := by
      rw [Finset.disjoint_left]
      intro v hvp hvz
      obtain ⟨hvR, hvp'⟩ := Finset.mem_filter.mp hvp
      obtain ⟨_, hvz'⟩ := Finset.mem_filter.mp hvz
      exact ctx.hnoTwoA v (ctx.hRA v hvR) p ctx.z hpA hzA hpz ⟨hvp', hvz'⟩
    have hd2 : Disjoint ((ctx.R.filter (fun v => G.Adj v p)) ∪
        (ctx.R.filter (fun v => G.Adj v ctx.z))) (ctx.R.filter (fun v => G.Adj v b)) := by
      rw [Finset.disjoint_left]
      intro v hv hvrb
      obtain ⟨_, hvrb'⟩ := Finset.mem_filter.mp hvrb
      rcases Finset.mem_union.mp hv with hvp | hvz
      · obtain ⟨hvR, hvp'⟩ := Finset.mem_filter.mp hvp
        exact ctx.hnoTwoA v (ctx.hRA v hvR) p b hpA hbA (Ne.symm hbp) ⟨hvp', hvrb'⟩
      · obtain ⟨hvR, hvz'⟩ := Finset.mem_filter.mp hvz
        exact ctx.hnoTwoA v (ctx.hRA v hvR) ctx.z b hzA hbA (Ne.symm hbz) ⟨hvz', hvrb'⟩
    have hsubU : ((ctx.R.filter (fun v => G.Adj v p)) ∪
        (ctx.R.filter (fun v => G.Adj v ctx.z))) ∪
        (ctx.R.filter (fun v => G.Adj v b)) ⊆ ctx.R := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv' | hvb
      · rcases Finset.mem_union.mp hv' with h1 | h2
        · exact (Finset.mem_filter.mp h1).1
        · exact (Finset.mem_filter.mp h2).1
      · exact (Finset.mem_filter.mp hvb).1
    have hcardU : (((ctx.R.filter (fun v => G.Adj v p)) ∪
        (ctx.R.filter (fun v => G.Adj v ctx.z))) ∪
        (ctx.R.filter (fun v => G.Adj v b))).card =
        (ctx.R.filter (fun v => G.Adj v p)).card +
          (ctx.R.filter (fun v => G.Adj v ctx.z)).card +
          (ctx.R.filter (fun v => G.Adj v b)).card := by
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hle := Finset.card_le_card hsubU
    rw [hcardU, ctx.hRc] at hle
    omega
  · -- p ≠ q
    have hQonly : ∀ w ∈ ctx.Q, ∀ w' : V, w' ∈ A → G.Adj w w' → w' = q :=
      fun w hw => hQonly_gen w hw (hqQ w hw)
    have hRp : ∃ r ∈ ctx.R, G.Adj r p := by
      by_contra hcon
      have hproper : ∃ yy : V, yy ∉ insert p ctx.P := by
        refine ⟨q, ?_⟩
        intro hmem
        rcases Finset.mem_insert.mp hmem with h | h
        · exact hpq h.symm
        · exact ctx.hPA q h hqA
      apply n16_445_closed_contra G ctx.hConn (insert p ctx.P)
        ⟨p, Finset.mem_insert_self _ _⟩ hproper
      intro w hw z hwz
      rcases Finset.mem_insert.mp hw with hwp | hwP
      · rw [hwp] at hwz
        have hzA' : z ∉ A := C445_nbr_notA G ctx hpA hwz
        rcases ctx.hcover z hzA' with hzP | hzQ | hzR
        · exact Finset.mem_insert_of_mem hzP
        · exact absurd ⟨hwz.symm, hqQ z hzQ⟩ (ctx.hnoTwoA z (ctx.hQA z hzQ) p q hpA hqA hpq)
        · exact absurd ⟨z, hzR, hwz.symm⟩ hcon
      · rcases ctx.hclsP w hwP z hwz with hzP | hzs1 | hzs2 | hzz
        · exact Finset.mem_insert_of_mem hzP
        · have hz' := hPonly w hwP z (by rw [hzs1]; exact hs1A) hwz
          rw [hz']; exact Finset.mem_insert_self _ _
        · have hz' := hPonly w hwP z (by rw [hzs2]; exact hs2A) hwz
          rw [hz']; exact Finset.mem_insert_self _ _
        · have hz' := hPonly w hwP z (by rw [hzz]; exact hzA) hwz
          rw [hz']; exact Finset.mem_insert_self _ _
    have hRq : ∃ r ∈ ctx.R, G.Adj r q := by
      by_contra hcon
      have hproper : ∃ yy : V, yy ∉ insert q ctx.Q := by
        refine ⟨p, ?_⟩
        intro hmem
        rcases Finset.mem_insert.mp hmem with h | h
        · exact hpq h
        · exact ctx.hQA p h hpA
      apply n16_445_closed_contra G ctx.hConn (insert q ctx.Q)
        ⟨q, Finset.mem_insert_self _ _⟩ hproper
      intro w hw z hwz
      rcases Finset.mem_insert.mp hw with hwq | hwQ
      · rw [hwq] at hwz
        have hzA' : z ∉ A := C445_nbr_notA G ctx hqA hwz
        rcases ctx.hcover z hzA' with hzP | hzQ | hzR
        · exact absurd ⟨hpP z hzP, hwz.symm⟩ (ctx.hnoTwoA z (ctx.hPA z hzP) p q hpA hqA hpq)
        · exact Finset.mem_insert_of_mem hzQ
        · exact absurd ⟨z, hzR, hwz.symm⟩ hcon
      · rcases ctx.hclsQ w hwQ z hwz with hzQ | hzs1 | hzs2 | hzz
        · exact Finset.mem_insert_of_mem hzQ
        · have hz' := hQonly w hwQ z (by rw [hzs1]; exact hs1A) hwz
          rw [hz']; exact Finset.mem_insert_self _ _
        · have hz' := hQonly w hwQ z (by rw [hzs2]; exact hs2A) hwz
          rw [hz']; exact Finset.mem_insert_self _ _
        · have hz' := hQonly w hwQ z (by rw [hzz]; exact hzA) hwz
          rw [hz']; exact Finset.mem_insert_self _ _
    have hRz : ∃ r ∈ ctx.R, G.Adj r ctx.z := by
      obtain ⟨w, hwz⟩ := ctx.hz_nbr
      have hwA' : w ∉ A := C445_nbr_notA G ctx hzA hwz
      rcases ctx.hcover w hwA' with hwP | hwQ | hwR
      · exact absurd (hPonly w hwP ctx.z hzA hwz.symm).symm hpz
      · exact absurd (hQonly w hwQ ctx.z hzA hwz.symm).symm hqz
      · exact ⟨w, hwR, hwz.symm⟩
    have hq1 : q = ctx.s1 ∨ q = ctx.s2 := by
      rcases (C445_pick_Amem G ctx q hqA) with h' | h' | h'
      · exact absurd h' hqz
      · exact Or.inl h'
      · exact Or.inr h'
    have hp_or : p = ctx.s1 ∨ p = ctx.s2 := by
      rcases (C445_pick_Amem G ctx p hpA) with h' | h' | h'
      · exact absurd h' hpz
      · exact Or.inl h'
      · exact Or.inr h'
    have hAneigh : ∀ a ∈ A, ∃ r ∈ ctx.R, G.Adj a r := by
      intro a ha
      rcases (hAmem a).mp ha with h | h | h
      · rw [h]; obtain ⟨r, hrR, hrz⟩ := hRz; exact ⟨r, hrR, hrz.symm⟩
      · rw [h]
        rcases hp_or with hp1 | hp2
        · obtain ⟨r, hrR, hrp⟩ := hRp
          rw [hp1] at hrp; exact ⟨r, hrR, hrp.symm⟩
        · rcases hq1 with hq | hq
          · obtain ⟨r, hrR, hrq⟩ := hRq
            rw [hq] at hrq; exact ⟨r, hrR, hrq.symm⟩
          · exact absurd (hp2.trans hq.symm) hpq
      · rw [h]
        rcases hp_or with hp1 | hp2
        · rcases hq1 with hq | hq
          · exact absurd (hp1.trans hq.symm) hpq
          · obtain ⟨r, hrR, hrq⟩ := hRq
            rw [hq] at hrq; exact ⟨r, hrR, hrq.symm⟩
        · obtain ⟨r, hrR, hrp⟩ := hRp
          rw [hp2] at hrp; exact ⟨r, hrR, hrp.symm⟩
    obtain ⟨D0, hD0c, hD0card, hD0R, hD0A⟩ :=
      n16_445_build_R G A ctx.R hAcard ctx.hRc (C445_R_conn G ctx) hAneigh
    exact ⟨D0, hD0c, hD0A hzA, hD0A hs1A, hD0A hs2A, hD0R, hD0card⟩

private lemma n16_445_extend (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z s1 s2 : V) (R D : Finset V)
    (hs1R : s1 ∉ R)
    (hclosed : ∀ v ∈ R, ∀ w : V, G.Adj v w → w ∈ R ∨ w = s1 ∨ w = s2 ∨ w = z)
    (hzD : z ∈ D) (hs1D : s1 ∈ D) (hs2D : s2 ∈ D)
    (hne : (R \ D).Nonempty) :
    ∃ x, x ∈ R ∧ x ∉ D ∧ ∃ d ∈ D, G.Adj x d := by
  classical
  by_contra hno
  have hcl : ∀ a ∈ R \ D, ∀ b, G.Adj a b → b ∈ R \ D := by
    intro a ha b hab
    have haR : a ∈ R := (Finset.mem_sdiff.mp ha).1
    have haD : a ∉ D := (Finset.mem_sdiff.mp ha).2
    rcases hclosed a haR b hab with h | h | h | h
    · by_cases hbD : b ∈ D
      · exact absurd ⟨a, haR, haD, ⟨b, hbD, hab⟩⟩ hno
      · exact Finset.mem_sdiff.mpr ⟨h, hbD⟩
    · exact absurd ⟨a, haR, haD, ⟨s1, hs1D, h ▸ hab⟩⟩ hno
    · exact absurd ⟨a, haR, haD, ⟨s2, hs2D, h ▸ hab⟩⟩ hno
    · exact absurd ⟨a, haR, haD, ⟨z, hzD, h ▸ hab⟩⟩ hno
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨a, ha, b, hb, hab⟩ := delZ_s4_exists_edge_leaving G hConn (R \ D) hx0 (by
    intro h; exact hs1R (Finset.mem_sdiff.mp h).1)
  exact hb (hcl a ha b hab)

private lemma n16_445_assemble (G : SimpleGraph V) [DecidableRel G.Adj]
    (z s1 s2 : V) (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (fib : Fin 3 → Finset V)
    (ia ib ic : Fin 3) (h1 : ia ≠ ib) (h2 : ia ≠ ic) (h3 : ib ≠ ic)
    (hP4 : (fib ia).card = 4) (hQ4 : (fib ib).card = 4) (hR5 : (fib ic).card = 5)
    (hdisj : ∀ i j : Fin 3, i ≠ j → Disjoint (fib i) (fib j))
    (hzF : ∀ i, z ∉ fib i) (hs1F : ∀ i, s1 ∉ fib i) (hs2F : ∀ i, s2 ∉ fib i)
    (hcoverV : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ fib ia ∨ v ∈ fib ib ∨ v ∈ fib ic)
    (hSmem : ∀ v : V, v ∈ S → v = s1 ∨ v = s2)
    (hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w : V, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z)
    (domP : ∀ v ∈ fib ia, G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z)
    (domQ : ∀ v ∈ fib ib, G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z)
    (hmissR : ∀ v ∈ fib ic, ¬ G.Adj v z → ¬ G.Adj v s1 → ¬ G.Adj v s2 →
        (((fib ic).erase v).filter (fun w => ¬ G.Adj v w)).card ≤ 0)
    (D' : Finset V) (hD'conn : IsConnectedSet G D')
    (hzD : z ∈ D') (hs1D : s1 ∈ D') (hs2D : s2 ∈ D')
    (hR1 : 1 ≤ (D' ∩ fib ic).card) (hD'8 : D'.card ≤ 8)
    (hcds : ∀ D : Finset V, D.card ≤ 8 → IsConnectedSet G D → IsDomSet G D → False) : False := by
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
      · rcases domP v hP with h | h | h
        · exact ⟨s1, hs1D, Finset.mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h)⟩
        · exact ⟨s2, hs2D, Finset.mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h)⟩
        · exact ⟨z, hzD, Finset.mem_insert_of_mem ((G.mem_neighborFinset v z).mpr h)⟩
      · rcases domQ v hQ with h | h | h
        · exact ⟨s1, hs1D, Finset.mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h)⟩
        · exact ⟨s2, hs2D, Finset.mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h)⟩
        · exact ⟨z, hzD, Finset.mem_insert_of_mem ((G.mem_neighborFinset v z).mpr h)⟩
      · by_cases hadjA : G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2
        · rcases hadjA with h | h | h
          · exact ⟨z, hzD, Finset.mem_insert_of_mem ((G.mem_neighborFinset v z).mpr h)⟩
          · exact ⟨s1, hs1D, Finset.mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr h)⟩
          · exact ⟨s2, hs2D, Finset.mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr h)⟩
        · push_neg at hadjA
          obtain ⟨hnz, hn1, hn2⟩ := hadjA
          have hex : ∃ x ∈ D' ∩ fib ic, G.Adj v x := by
            by_contra hcon
            push_neg at hcon
            have hsub : D' ∩ fib ic ⊆ ((fib ic).erase v).filter (fun w => ¬ G.Adj v w) := by
              intro x hx
              obtain ⟨hxD, hxR⟩ := Finset.mem_inter.mp hx
              have hxv : x ≠ v := fun h => hvD (h ▸ hxD)
              exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxv, hxR⟩, hcon x hx⟩
            have hle := Finset.card_le_card hsub
            have hm := hmissR v hR hnz hn1 hn2
            omega
          obtain ⟨x, hxX, hvx⟩ := hex
          exact ⟨x, (Finset.mem_inter.mp hxX).1,
            Finset.mem_insert_of_mem ((G.mem_neighborFinset v x).mpr hvx)⟩
  exact hcds D' hD'8 hD'conn hdom

private lemma C445_core (G : SimpleGraph V) [DecidableRel G.Adj] (ctx : C445 G) :
    ∃ D0 : Finset V, IsConnectedSet G D0 ∧ ctx.z ∈ D0 ∧ ctx.s1 ∈ D0 ∧ ctx.s2 ∈ D0 ∧
      1 ≤ (D0 ∩ ctx.R).card ∧ D0.card ≤ 8 := by
  classical
  let A : Finset V := {ctx.z, ctx.s1, ctx.s2}
  have hAmem : ∀ v : V, v ∈ A ↔ v = ctx.z ∨ v = ctx.s1 ∨ v = ctx.s2 := fun v => by
    dsimp only [A]; simp
  by_cases hPA : ∃ x ∈ ctx.P, ∃ y ∈ ctx.P, ∃ a b : V,
      a ∈ A ∧ b ∈ A ∧ a ≠ b ∧ G.Adj x a ∧ G.Adj y b
  · exact C445_claimA G ctx hPA
  · -- `P` is monochromatic
    have hPsingle : ∃ p ∈ A, ∀ v ∈ ctx.P, G.Adj v p := by
      obtain ⟨v0, hv0P⟩ := Finset.card_pos.mp (by rw [ctx.hPc]; omega)
      have hdom := ctx.hdomP v0 hv0P
      obtain ⟨p, hpA, hv0p⟩ : ∃ p ∈ A, G.Adj v0 p := by
        rcases hdom with h | h | h
        · exact ⟨ctx.s1, (hAmem _).mpr (Or.inr (Or.inl rfl)), h⟩
        · exact ⟨ctx.s2, (hAmem _).mpr (Or.inr (Or.inr rfl)), h⟩
        · exact ⟨ctx.z, (hAmem _).mpr (Or.inl rfl), h⟩
      refine ⟨p, hpA, ?_⟩
      intro v hvP
      have hdomv := ctx.hdomP v hvP
      obtain ⟨d, hdA, hvd⟩ : ∃ d ∈ A, G.Adj v d := by
        rcases hdomv with h | h | h
        · exact ⟨ctx.s1, (hAmem _).mpr (Or.inr (Or.inl rfl)), h⟩
        · exact ⟨ctx.s2, (hAmem _).mpr (Or.inr (Or.inr rfl)), h⟩
        · exact ⟨ctx.z, (hAmem _).mpr (Or.inl rfl), h⟩
      by_contra hvp
      exact hPA ⟨v0, hv0P, v, hvP, p, d, hpA, hdA,
        fun h => hvp (h.symm ▸ hvd), hv0p, hvd⟩
    obtain ⟨p, hpA, hpP⟩ := hPsingle
    by_cases hQB : ∃ x ∈ ctx.Q, ∃ y ∈ ctx.Q, ∃ a b : V,
        a ∈ A ∧ b ∈ A ∧ a ≠ b ∧ G.Adj x a ∧ G.Adj y b
    · exact C445_claimB G ctx p hpA hpP hQB
    · -- `Q` is also monochromatic
      have hQsingle : ∃ q ∈ A, ∀ v ∈ ctx.Q, G.Adj v q := by
        obtain ⟨v0, hv0P⟩ := Finset.card_pos.mp (by rw [ctx.hQc]; omega)
        have hdom := ctx.hdomQ v0 hv0P
        obtain ⟨q, hqA, hv0q⟩ : ∃ q ∈ A, G.Adj v0 q := by
          rcases hdom with h | h | h
          · exact ⟨ctx.s1, (hAmem _).mpr (Or.inr (Or.inl rfl)), h⟩
          · exact ⟨ctx.s2, (hAmem _).mpr (Or.inr (Or.inr rfl)), h⟩
          · exact ⟨ctx.z, (hAmem _).mpr (Or.inl rfl), h⟩
        refine ⟨q, hqA, ?_⟩
        intro v hvQ
        have hdomv := ctx.hdomQ v hvQ
        obtain ⟨d, hdA, hvd⟩ : ∃ d ∈ A, G.Adj v d := by
          rcases hdomv with h | h | h
          · exact ⟨ctx.s1, (hAmem _).mpr (Or.inr (Or.inl rfl)), h⟩
          · exact ⟨ctx.s2, (hAmem _).mpr (Or.inr (Or.inr rfl)), h⟩
          · exact ⟨ctx.z, (hAmem _).mpr (Or.inl rfl), h⟩
        by_contra hqv
        exact hQB ⟨v0, hv0P, v, hvQ, q, d, hqA, hdA,
          fun h => hqv (h.symm ▸ hvd), hv0q, hvd⟩
      obtain ⟨q, hqA, hqQ⟩ := hQsingle
      exact C445_claimC G ctx p q hpA hpP hqA hqQ

theorem delZ_s4_k2_n16_445_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn16 : Fintype.card V = 16)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (ia ib ic : Fin 3) (h1 : ia ≠ ib) (h2 : ia ≠ ic) (h3 : ib ≠ ic)
    (c1 : (delZ_s4_cutFiber z S f ia).card = 4)
    (c2 : (delZ_s4_cutFiber z S f ib).card = 4)
    (c3 : (delZ_s4_cutFiber z S f ic).card = 5) : False := by
  classical
  obtain ⟨s1, s2, hs12, hS_eq⟩ := Finset.card_eq_two.mp hS2
  have hs1S : s1 ∈ S := by rw [hS_eq]; simp
  have hs2S : s2 ∈ S := by rw [hS_eq]; simp
  have hzs1 : z ≠ s1 := fun h => hzS (h ▸ hs1S)
  have hzs2 : z ≠ s2 := fun h => hzS (h ▸ hs2S)
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hP4 : (fib ia).card = 4 := by simpa [fib] using c1
  have hQ4 : (fib ib).card = 4 := by simpa [fib] using c2
  have hR5 : (fib ic).card = 5 := by simpa [fib] using c3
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
  have domP : ∀ v ∈ fib ia, G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z :=
    fun v hv => delZ_s4_dom3_le4 G z hrest s1 s2 S hS_eq (fib ia) (by omega) (hzF ia) (hclosed ia) v hv
  have domQ : ∀ v ∈ fib ib, G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z :=
    fun v hv => delZ_s4_dom3_le4 G z hrest s1 s2 S hS_eq (fib ib) (by omega) (hzF ib) (hclosed ib) v hv
  have hmissR : ∀ v ∈ fib ic, ¬ G.Adj v z → ¬ G.Adj v s1 → ¬ G.Adj v s2 →
      (((fib ic).erase v).filter (fun w => ¬ G.Adj v w)).card ≤ 0 := by
    intro v hv hnz hn1 hn2
    have h := delZ_s4_bad_miss_le G z hrest s1 s2 S hS_eq (fib ic) (hzF ic) (hclosed ic) v hv hn1 hn2 hnz
    rw [hR5] at h
    omega
  have hclosedR : ∀ v ∈ fib ic, ∀ w : V, G.Adj v w → w ∈ fib ic ∨ w = s1 ∨ w = s2 ∨ w = z := by
    intro v hv w hvw
    rcases hclosed ic v hv w hvw with h | h | h
    · exact Or.inl h
    · rcases hSmem w h with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr h))
  have hgoodR : ∃ g ∈ fib ic, G.Adj g z ∨ G.Adj g s1 ∨ G.Adj g s2 := by
    by_contra hcon
    have hbad : ∀ g ∈ fib ic, ¬ (G.Adj g z ∨ G.Adj g s1 ∨ G.Adj g s2) := by
      intro g hg h; exact hcon ⟨g, hg, h⟩
    obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by rw [hR5]; omega)
    obtain ⟨a, haR, b, hbR, hab⟩ := delZ_s4_exists_edge_leaving G hConn (fib ic) ha0 (hzF ic)
    rcases hclosed ic a haR b hab with h | h | h
    · exact hbR h
    · rw [hS_eq] at h
      rcases Finset.mem_insert.mp h with h' | h'
      · exact hbad a haR (Or.inr (Or.inl (h' ▸ hab)))
      · exact hbad a haR (Or.inr (Or.inr (Finset.mem_singleton.mp h' ▸ hab)))
    · exact hbad a haR (Or.inl (h ▸ hab))
  have finish : ∀ D0 : Finset V, IsConnectedSet G D0 → z ∈ D0 → s1 ∈ D0 → s2 ∈ D0 →
      D0.card ≤ 8 - (1 - (D0 ∩ fib ic).card) → False := by
    intro D0 hc hzD hs1D hs2D hle
    by_cases hR1 : 1 ≤ (D0 ∩ fib ic).card
    · have h8 : 8 - (1 - (D0 ∩ fib ic).card) = 8 := by omega
      rw [h8] at hle
      exact n16_445_assemble G z s1 s2 S hS_eq fib ia ib ic h1 h2 h3 hP4 hQ4 hR5 hdisj
        hzF hs1F hs2F hcoverV hSmem hclosed domP domQ hmissR D0 hc hzD hs1D hs2D hR1 hle hcds
    · have hne : ((fib ic) \ D0).Nonempty := by
        apply Finset.card_pos.mp
        have hcard : ((fib ic) \ D0).card + (D0 ∩ fib ic).card = (fib ic).card := by
          have hun : ((fib ic) \ D0) ∪ (D0 ∩ fib ic) = fib ic := by
            ext x
            simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
            tauto
          have hdj : Disjoint ((fib ic) \ D0) (D0 ∩ fib ic) := by
            rw [Finset.disjoint_left]
            intro x hx hy
            exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).1
          have hcu := Finset.card_union_of_disjoint hdj
          rw [hun] at hcu
          exact hcu.symm
        omega
      obtain ⟨x, hxR, hxD, d, hdD, hxd⟩ :=
        n16_445_extend G hConn z s1 s2 (fib ic) D0 (hs1F ic) hclosedR hzD hs1D hs2D hne
      have hins : IsConnectedSet G (insert x D0) := isConnectedSet_insert_of_adj G hc hdD hxd
      have hR1' : 1 ≤ (insert x D0 ∩ fib ic).card := by
        have hmem : x ∈ insert x D0 ∩ fib ic :=
          Finset.mem_inter.mpr ⟨Finset.mem_insert_self x D0, hxR⟩
        exact Finset.card_pos.mpr ⟨x, hmem⟩
      have hcard' : (insert x D0).card ≤ 8 := by
        have := Finset.card_insert_le x D0
        omega
      exact n16_445_assemble G z s1 s2 S hS_eq fib ia ib ic h1 h2 h3 hP4 hQ4 hR5 hdisj
        hzF hs1F hs2F hcoverV hSmem hclosed domP domQ hmissR (insert x D0) hins
        (Finset.mem_insert_of_mem hzD) (Finset.mem_insert_of_mem hs1D)
        (Finset.mem_insert_of_mem hs2D) hR1' hcard' hcds
  by_cases hsmall : ∃ C : Finset V, C.card ≤ 4 ∧ IsConnectedSet G (({z, s1, s2} : Finset V) ∪ C)
  · obtain ⟨C, hCcard, hCconn⟩ := hsmall
    obtain ⟨g, hgR, hgA⟩ := hgoodR
    have hex : ∃ a ∈ ({z, s1, s2} : Finset V), G.Adj g a := by
      rcases hgA with h | h | h
      · exact ⟨z, by simp, h⟩
      · exact ⟨s1, by simp, h⟩
      · exact ⟨s2, by simp, h⟩
    obtain ⟨a, haA, hga⟩ := hex
    have hD0conn : IsConnectedSet G (insert g (({z, s1, s2} : Finset V) ∪ C)) :=
      isConnectedSet_insert_of_adj G hCconn (Finset.mem_union_left _ haA) hga
    have hcard0 : (insert g (({z, s1, s2} : Finset V) ∪ C)).card ≤ 8 := by
      have hc1 := Finset.card_insert_le g (({z, s1, s2} : Finset V) ∪ C)
      have hc2 := Finset.card_union_le ({z, s1, s2} : Finset V) C
      have hc3 := n16_445_A_card z s1 s2 hzs1 hzs2 hs12
      omega
    have hRhit : 1 ≤ (insert g (({z, s1, s2} : Finset V) ∪ C) ∩ fib ic).card := by
      have hmem : g ∈ insert g (({z, s1, s2} : Finset V) ∪ C) ∩ fib ic :=
        Finset.mem_inter.mpr ⟨Finset.mem_insert_self g _, hgR⟩
      exact Finset.card_pos.mpr ⟨g, hmem⟩
    refine finish (insert g (({z, s1, s2} : Finset V) ∪ C)) hD0conn ?_ ?_ ?_ ?_
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simp))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simp))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simp))
    · have h8 : 8 - (1 - (insert g (({z, s1, s2} : Finset V) ∪ C) ∩ fib ic).card) = 8 := by omega
      rw [h8]; exact hcard0
  · have hsmall' : ∀ C : Finset V, C.card ≤ 4 → ¬ IsConnectedSet G (({z, s1, s2} : Finset V) ∪ C) := by
      intro C hC hc; exact hsmall ⟨C, hC, hc⟩
    have hAindep : ¬ G.Adj z s1 ∧ ¬ G.Adj z s2 ∧ ¬ G.Adj s1 s2 := by
      refine ⟨?_, ?_, ?_⟩
      · exact n16_445_no_A_adj G hConn z s1 s2 hzs1 hzs2 hs12 hrest S hS_eq f hno ia ib ic
          h1 h2 h3 hP4 hQ4 hR5 hcoverV hsmall' z s1 (by simp) (by simp) hzs1
      · exact n16_445_no_A_adj G hConn z s1 s2 hzs1 hzs2 hs12 hrest S hS_eq f hno ia ib ic
          h1 h2 h3 hP4 hQ4 hR5 hcoverV hsmall' z s2 (by simp) (by simp) hzs2
      · exact n16_445_no_A_adj G hConn z s1 s2 hzs1 hzs2 hs12 hrest S hS_eq f hno ia ib ic
          h1 h2 h3 hP4 hQ4 hR5 hcoverV hsmall' s1 s2 (by simp) (by simp) hs12
    have hnoTwoA : ∀ v : V, v ∉ ({z, s1, s2} : Finset V) → ∀ a b : V,
        a ∈ ({z, s1, s2} : Finset V) → b ∈ ({z, s1, s2} : Finset V) → a ≠ b →
        ¬ (G.Adj v a ∧ G.Adj v b) := by
      intro v hv a b ha hb hab hcon
      have hAd : ∀ u : V, u ∈ ({z, s1, s2} : Finset V) → u = z ∨ u = s1 ∨ u = s2 := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu; exact hu
      exact n16_445_no_two_A G hConn z s1 s2 hzs1 hzs2 hs12 hrest S hS_eq f hno ia ib ic
        h1 h2 h3 hP4 hQ4 hR5 hcoverV hsmall' v hv a b (hAd a ha) (hAd b hb) hab hcon.1 hcon.2
    have hz_nbr : ∃ w : V, G.Adj z w := by
      obtain ⟨p⟩ := hConn z s1
      cases p with
      | nil => exact absurd rfl hzs1
      | cons h _ => exact ⟨_, h⟩
    let ctx : C445 G :=
      { hConn := hConn, z := z, s1 := s1, s2 := s2, hzs1 := hzs1, hzs2 := hzs2, hs12 := hs12,
        hrest := hrest, hdz := hdz, P := fib ia, Q := fib ib, R := fib ic,
        hPc := hP4, hQc := hQ4, hRc := hR5,
        hPQ := hdisj ia ib h1, hPR := hdisj ia ic h2, hQR := hdisj ib ic h3,
        hPA := fun v hv hA => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hA
          rcases hA with rfl | rfl | rfl
          · exact hzF ia hv
          · exact hs1F ia hv
          · exact hs2F ia hv,
        hQA := fun v hv hA => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hA
          rcases hA with rfl | rfl | rfl
          · exact hzF ib hv
          · exact hs1F ib hv
          · exact hs2F ib hv,
        hRA := fun v hv hA => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hA
          rcases hA with rfl | rfl | rfl
          · exact hzF ic hv
          · exact hs1F ic hv
          · exact hs2F ic hv,
        hcover := fun v hv => by
          rcases hcoverV v with h | h | h | h | h
          · exact absurd (by rw [h]; simp) hv
          · rw [hS_eq] at h
            rcases Finset.mem_insert.mp h with h' | h'
            · exact absurd (by rw [h']; simp) hv
            · exact absurd (by rw [Finset.mem_singleton.mp h']; simp) hv
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h),
        hclsP := fun v hv w hadj => by
          rcases hclosed ia v hv w hadj with h | h | h
          · exact Or.inl h
          · rcases hSmem w h with h' | h'
            · exact Or.inr (Or.inl h')
            · exact Or.inr (Or.inr (Or.inl h'))
          · exact Or.inr (Or.inr (Or.inr h)),
        hclsQ := fun v hv w hadj => by
          rcases hclosed ib v hv w hadj with h | h | h
          · exact Or.inl h
          · rcases hSmem w h with h' | h'
            · exact Or.inr (Or.inl h')
            · exact Or.inr (Or.inr (Or.inl h'))
          · exact Or.inr (Or.inr (Or.inr h)),
        hclsR := fun v hv w hadj => by
          rcases hclosed ic v hv w hadj with h | h | h
          · exact Or.inl h
          · rcases hSmem w h with h' | h'
            · exact Or.inr (Or.inl h')
            · exact Or.inr (Or.inr (Or.inl h'))
          · exact Or.inr (Or.inr (Or.inr h)),
        hdomP := domP, hdomQ := domQ, hsmall := hsmall',
        hAindep := hAindep, hnoTwoA := hnoTwoA, hz_nbr := hz_nbr }
    obtain ⟨D0, hD0c, hzD, hs1D, hs2D, hRhit, hDcard⟩ := C445_core G ctx
    refine finish D0 hD0c hzD hs1D hs2D ?_
    have hRhit' : 1 ≤ (D0 ∩ fib ic).card := hRhit
    have h8 : 8 - (1 - (D0 ∩ fib ic).card) = 8 := by omega
    rw [h8]; exact hDcard

end WOWII190
