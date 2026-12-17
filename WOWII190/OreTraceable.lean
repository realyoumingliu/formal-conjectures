import WOWII190.CaseS2

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Ore's Theorem for Hamiltonian Paths & Cycles (0 sorry) -/

/-- An indexed simple cycle of length `m` (`m ≥ 3`) in `G`. -/
structure CycleVec (G : SimpleGraph V) (m : ℕ) where
  hm : 3 ≤ m
  f : Fin m → V
  inj : Function.Injective f
  adj : ∀ i : Fin m, G.Adj (f i) (f ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩)

omit [Fintype V] [DecidableEq V] in
lemma max_path_no_ore_swap {G : SimpleGraph V} {k : ℕ} (P : PathVec G k)
    (hmax : ∀ k', PathVec G k' → k' ≤ k) {w : V} (hw : w ∉ Set.range P.f)
    {m : ℕ} (hm : m < k + 1) (hmadj : G.Adj (P.f ⟨m, hm⟩) w) :
    ∀ i : Fin k, ¬ (G.Adj (P.f 0) (P.f i.succ) ∧ G.Adj (P.f i.castSucc) (P.f (Fin.last k))) := by
  intro i ⟨h0i, hik⟩
  let c : Fin (k + 1) → V := fun t =>
    if h : t.1 ≤ i.1 then P.f ⟨i.1 - t.1, by omega⟩
    else P.f ⟨t.1, by omega⟩
  have hcinj : Function.Injective c := by
    intro a b hab
    dsimp only [c] at hab
    split_ifs at hab with ha hb hb
    · have h := congrArg Fin.val (P.inj hab); dsimp at h; exact Fin.ext (by omega)
    · have h := congrArg Fin.val (P.inj hab); dsimp at h; omega
    · have h := congrArg Fin.val (P.inj hab); dsimp at h; omega
    · have h := congrArg Fin.val (P.inj hab); dsimp at h; exact Fin.ext (by omega)
  have hcrange : Set.range c = Set.range P.f := by
    ext x; constructor
    · rintro ⟨t, rfl⟩; dsimp only [c]; split_ifs <;> exact ⟨_, rfl⟩
    · rintro ⟨j, rfl⟩
      by_cases hj : j.1 ≤ i.1
      · refine ⟨⟨i.1 - j.1, by omega⟩, ?_⟩
        dsimp only [c]; rw [dif_pos (by omega)]
        congr 1; exact Fin.ext (by change i.1 - (i.1 - j.1) = j.1; omega)
      · refine ⟨j, ?_⟩
        dsimp only [c]; rw [dif_neg hj]
  have hcadj : ∀ t : Fin (k + 1), G.Adj (c t) (c ⟨(t.1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩) := by
    intro t
    by_cases ht1 : t.1 < i.1
    · have ha : t.1 ≤ i.1 := by omega
      have hb : (t.1 + 1) % (k + 1) ≤ i.1 := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      dsimp only [c]; rw [dif_pos ha, dif_pos hb]
      have hmod : (t.1 + 1) % (k + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have := (P.adj ⟨i.1 - t.1 - 1, by omega⟩).symm
      convert this using 2 <;> (apply Fin.ext; simp [hmod]; omega)
    · by_cases ht2 : t.1 = i.1
      · have ha : t.1 ≤ i.1 := by omega
        have hmod : (t.1 + 1) % (k + 1) = i.1 + 1 := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hb : ¬ ((t.1 + 1) % (k + 1) ≤ i.1) := by rw [hmod]; omega
        dsimp only [c]; rw [dif_pos ha, dif_neg hb]
        convert h0i using 2
        · apply Fin.ext; simp [ht2]
        · apply Fin.ext; simp [hmod]
      · by_cases ht3 : t.1 < k
        · have ha : ¬ (t.1 ≤ i.1) := by omega
          have hmod : (t.1 + 1) % (k + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
          have hb : ¬ ((t.1 + 1) % (k + 1) ≤ i.1) := by rw [hmod]; omega
          dsimp only [c]; rw [dif_neg ha, dif_neg hb]
          have := P.adj ⟨t.1, by omega⟩
          convert this using 2 <;> (apply Fin.ext; simp [hmod])
        · have htk : t.1 = k := by omega
          have ha : ¬ (t.1 ≤ i.1) := by omega
          have hmod : (t.1 + 1) % (k + 1) = 0 := by rw [htk, Nat.mod_self]
          have hb : (t.1 + 1) % (k + 1) ≤ i.1 := by rw [hmod]; omega
          dsimp only [c]; rw [dif_neg ha, dif_pos hb]
          convert hik.symm using 2
          · apply Fin.ext; simp [Fin.last, htk]
          · apply Fin.ext; dsimp; rw [hmod]; omega
  have hmem : P.f ⟨m, hm⟩ ∈ Set.range c := by rw [hcrange]; exact ⟨⟨m, hm⟩, rfl⟩
  obtain ⟨r, hr⟩ := hmem
  let g : Fin (k + 2) → V := fun s =>
    if hs : s.1 = 0 then w
    else c ⟨(r.1 + (s.1 - 1)) % (k + 1), Nat.mod_lt _ (by omega)⟩
  have hginj : Function.Injective g := by
    intro a b hab
    dsimp only [g] at hab
    split_ifs at hab with ha hb hb
    · exact Fin.ext (ha.trans hb.symm)
    · have : w ∈ Set.range c := ⟨_, hab.symm⟩
      rw [hcrange] at this; exact absurd this hw
    · have : w ∈ Set.range c := ⟨_, hab⟩
      rw [hcrange] at this; exact absurd this hw
    · have hmod := congrArg Fin.val (hcinj hab)
      dsimp at hmod
      have ha' : a.1 - 1 < k + 1 := by omega
      have hb' : b.1 - 1 < k + 1 := by omega
      have heq_sub : a.1 - 1 = b.1 - 1 := by
        have h1 : (r.1 + (a.1 - 1)) % (k + 1) = (r.1 + (b.1 - 1)) % (k + 1) := hmod
        by_cases hle : r.1 + (a.1 - 1) < k + 1
        · by_cases hleb : r.1 + (b.1 - 1) < k + 1
          · rw [Nat.mod_eq_of_lt hle, Nat.mod_eq_of_lt hleb] at h1; omega
          · have hlt2 : r.1 + (b.1 - 1) - (k + 1) < k + 1 := by omega
            have hmb : (r.1 + (b.1 - 1)) % (k + 1) = r.1 + (b.1 - 1) - (k + 1) := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
            rw [Nat.mod_eq_of_lt hle, hmb] at h1; omega
        · by_cases hleb : r.1 + (b.1 - 1) < k + 1
          · have hlt1 : r.1 + (a.1 - 1) - (k + 1) < k + 1 := by omega
            have hma : (r.1 + (a.1 - 1)) % (k + 1) = r.1 + (a.1 - 1) - (k + 1) := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt1]
            rw [hma, Nat.mod_eq_of_lt hleb] at h1; omega
          · have hlt1 : r.1 + (a.1 - 1) - (k + 1) < k + 1 := by omega
            have hlt2 : r.1 + (b.1 - 1) - (k + 1) < k + 1 := by omega
            have hma : (r.1 + (a.1 - 1)) % (k + 1) = r.1 + (a.1 - 1) - (k + 1) := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt1]
            have hmb : (r.1 + (b.1 - 1)) % (k + 1) = r.1 + (b.1 - 1) - (k + 1) := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
            rw [hma, hmb] at h1; omega
      exact Fin.ext (by omega)
  have hgadj : ∀ s : Fin (k + 1), G.Adj (g s.castSucc) (g s.succ) := by
    intro s
    dsimp only [g]
    simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases hs : s.1 = 0
    · have hs1 : ¬ (s.1 + 1 = 0) := by omega
      rw [dif_pos hs, dif_neg hs1]
      have hr0 : (⟨(r.1 + (s.1 + 1 - 1)) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = r := by
        apply Fin.ext; dsimp
        have : r.1 + s.1 = r.1 := by omega
        rw [this, Nat.mod_eq_of_lt r.2]
      rw [hr0, hr]
      exact hmadj.symm
    · have hs1 : ¬ (s.1 + 1 = 0) := by omega
      rw [dif_neg hs, dif_neg hs1]
      let idx : Fin (k + 1) := ⟨(r.1 + (s.1 - 1)) % (k + 1), Nat.mod_lt _ (by omega)⟩
      have hnext : (⟨(r.1 + (s.1 + 1 - 1)) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) =
          ⟨(idx.1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp [idx]
        have : r.1 + s.1 = (r.1 + (s.1 - 1)) + 1 := by omega
        rw [this, ← Nat.mod_add_mod]
      rw [hnext]
      exact hcadj idx
  have := hmax (k + 1) ⟨g, hginj, hgadj⟩
  omega

lemma ore_pigeonhole_on_path (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (P : PathVec G k)
    (h0_in : ∀ u, G.Adj (P.f 0) u → u ∈ Set.range P.f)
    (hk_in : ∀ u, G.Adj (P.f (Fin.last k)) u → u ∈ Set.range P.f)
    (hdeg : k + 1 ≤ G.degree (P.f 0) + G.degree (P.f (Fin.last k))) :
    ∃ i : Fin k, G.Adj (P.f 0) (P.f i.succ) ∧ G.Adj (P.f i.castSucc) (P.f (Fin.last k)) := by
  let A : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => G.Adj (P.f 0) (P.f i.succ))
  let B : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => G.Adj (P.f i.castSucc) (P.f (Fin.last k)))
  have hAcard : G.degree (P.f 0) ≤ A.card := by
    rw [← G.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset (P.f 0) ⊆ A.image (fun i : Fin k => P.f i.succ) := by
      intro u hu
      rw [G.mem_neighborFinset] at hu
      obtain ⟨j, rfl⟩ := h0_in u hu
      have hj0 : j.1 ≠ 0 := fun h => hu.ne (congrArg P.f (Fin.ext (by simp [h])))
      refine Finset.mem_image.mpr ⟨⟨j.1 - 1, by omega⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have : (⟨j.1 - 1, by omega⟩ : Fin k).succ = j := Fin.ext (by simp; omega)
        rwa [this]
      · congr 1; exact Fin.ext (by simp; omega)
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hBcard : G.degree (P.f (Fin.last k)) ≤ B.card := by
    rw [← G.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset (P.f (Fin.last k)) ⊆ B.image (fun i : Fin k => P.f i.castSucc) := by
      intro u hu
      rw [G.mem_neighborFinset] at hu
      obtain ⟨j, rfl⟩ := hk_in u hu
      have hjk : j.1 ≠ k := fun h => hu.ne (congrArg P.f (Fin.ext (by simp [Fin.last, h])))
      refine Finset.mem_image.mpr ⟨⟨j.1, by omega⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have : (⟨j.1, by omega⟩ : Fin k).castSucc = j := Fin.ext (by simp)
        rw [this]; exact hu.symm
      · rfl
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hinter : (A ∩ B).Nonempty := by
    rw [← Finset.card_pos]
    have hunion : (A ∪ B).card ≤ k := by
      have := Finset.card_le_univ (A ∪ B)
      simpa using this
    have := Finset.card_union_add_card_inter A B
    omega
  obtain ⟨i, hi⟩ := hinter
  rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hi
  exact ⟨i, hi.1.2, hi.2.2⟩

omit [DecidableEq V] in
lemma exists_edge_from_path_outside (G : SimpleGraph V) (hG : G.Connected)
    {k : ℕ} (P : PathVec G k) (hnotfull : k + 1 ≠ Fintype.card V) :
    ∃ m : Fin (k + 1), ∃ w : V, w ∉ Set.range P.f ∧ G.Adj (P.f m) w := by
  have hex_out : ∃ w : V, w ∉ Set.range P.f := by
    by_contra hall
    push Not at hall
    have := Fintype.card_of_bijective ⟨P.inj, hall⟩
    simp only [Fintype.card_fin] at this; exact hnotfull this
  obtain ⟨w0, hw0⟩ := hex_out
  let Q (ℓ : ℕ) : Prop :=
    ∃ i : Fin (k + 1), ∃ w : V, w ∉ Set.range P.f ∧ ∃ p : G.Walk (P.f i) w, p.length = ℓ
  have hQex : ∃ ℓ, Q ℓ := by
    obtain ⟨p⟩ := hG (P.f 0) w0
    exact ⟨p.length, 0, w0, hw0, p, rfl⟩
  let ℓ := Nat.find hQex
  obtain ⟨i0, w1, hw1, p1, hp1len⟩ := Nat.find_spec hQex
  have hQmin : ∀ ℓ' < ℓ, ¬ Q ℓ' := fun ℓ' hlt => Nat.find_min hQex hlt
  cases p1 with
  | nil => exact absurd ⟨i0, rfl⟩ hw1
  | @cons _ u _ hadj rest =>
    by_cases hu : u ∈ Set.range P.f
    · obtain ⟨ju, rfl⟩ := hu
      exact absurd ⟨ju, w1, hw1, rest, rfl⟩ (hQmin rest.length (by simp at hp1len; omega))
    · exact ⟨i0, u, hu, hadj⟩

/-- **Ore's Theorem for Hamiltonian Paths** (0 sorry, 0 custom axioms). -/
theorem isTraceable_of_ore [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected)
    (hOre : ∀ u v : V, u ≠ v → ¬ G.Adj u v → Fintype.card V - 1 ≤ G.degree u + G.degree v) :
    IsTraceable G := by
  obtain ⟨k, P, hmax⟩ := exists_max_pathVec G
  by_cases hfull : k + 1 = Fintype.card V
  · exact ⟨P.f 0, P.f (Fin.last k), PathVec.toWalkAux k P.f P.adj,
      P.isHamiltonian_of_card_eq hfull⟩
  · exfalso
    have hlt_card : k + 1 < Fintype.card V := by
      have hle := Fintype.card_le_of_injective P.f P.inj
      simp only [Fintype.card_fin] at hle; omega
    obtain ⟨mFin, w, hw, hmadj⟩ := exists_edge_from_path_outside G hG P hfull
    have hm1 : 1 ≤ mFin.1 := by
      by_contra h0
      have hm0 : mFin = 0 := Fin.ext (by change mFin.1 = 0; omega)
      rw [hm0] at hmadj
      exact max_path_not_adj_outside_start P hmax hw hmadj
    have hmk : mFin.1 < k := by
      by_contra hge
      have hmk_eq : mFin = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
      rw [hmk_eq] at hmadj
      have hrev_hw : w ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hw ⟨t.rev, ht⟩
      have hrev_adj : G.Adj (P.reverse.f 0) w := by rw [P.reverse_zero]; exact hmadj
      exact max_path_not_adj_outside_start P.reverse hmax hrev_hw hrev_adj
    have hne0k : P.f 0 ≠ P.f (Fin.last k) := fun h => by
      have := congrArg Fin.val (P.inj h); simp [Fin.last] at this; omega
    have hnot_ends : ¬ G.Adj (P.f 0) (P.f (Fin.last k)) :=
      max_path_not_adj_ends P hmax hw hm1 hmk hmadj
    have h0_in : ∀ u, G.Adj (P.f 0) u → u ∈ Set.range P.f := fun u hu => by
      by_contra hnot; exact max_path_not_adj_outside_start P hmax hnot hu
    have hk_in : ∀ u, G.Adj (P.f (Fin.last k)) u → u ∈ Set.range P.f := fun u hu => by
      by_contra hnot
      have hrev_not : u ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hnot ⟨t.rev, ht⟩
      have hrev_adj : G.Adj (P.reverse.f 0) u := by rw [P.reverse_zero]; exact hu
      exact max_path_not_adj_outside_start P.reverse hmax hrev_not hrev_adj
    have hdeg_sum : k + 1 ≤ G.degree (P.f 0) + G.degree (P.f (Fin.last k)) := by
      have := hOre (P.f 0) (P.f (Fin.last k)) hne0k hnot_ends; omega
    obtain ⟨i, h0i, hik⟩ := ore_pigeonhole_on_path G P h0_in hk_in hdeg_sum
    exact max_path_no_ore_swap P hmax hw mFin.2 hmadj i ⟨h0i, hik⟩

/-- **Ore's Theorem for Hamiltonian Cycles** (0 sorry, 0 custom axioms). -/
theorem exists_hamCycle_of_ore (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard3 : 3 ≤ Fintype.card V)
    (hOre : ∀ u v : V, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) :
    Nonempty (CycleVec G (Fintype.card V)) := by
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hConn : G.Connected := by
    refine SimpleGraph.Connected.mk fun u v => ?_
    by_cases huv : u = v
    · subst huv; rfl
    · by_cases hadj : G.Adj u v
      · exact hadj.reachable
      · have hdeg := hOre u v huv hadj
        have hdisj : ((G.neighborFinset u) ∩ (G.neighborFinset v)).Nonempty := by
          rw [← Finset.card_pos]
          have hsub : (G.neighborFinset u ∪ G.neighborFinset v) ⊆ Finset.univ.erase u := by
            intro x hx
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ x⟩
            intro hxu
            subst hxu
            rcases Finset.mem_union.mp hx with h | h
            · rw [G.mem_neighborFinset] at h; exact G.loopless.irrefl _ h
            · rw [G.mem_neighborFinset] at h; exact hadj h.symm
          have hu_le : (G.neighborFinset u ∪ G.neighborFinset v).card ≤ Fintype.card V - 1 := by
            have := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at this
            exact this
          have := Finset.card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
          rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at this
          omega
        obtain ⟨w, hw⟩ := hdisj
        rw [Finset.mem_inter, G.mem_neighborFinset, G.mem_neighborFinset] at hw
        exact hw.1.reachable.trans hw.2.symm.reachable
  obtain ⟨k, P, hmax⟩ := exists_max_pathVec G
  have hfull : k + 1 = Fintype.card V := by
    by_contra hnot
    have hlt : k + 1 < Fintype.card V := by
      have hle := Fintype.card_le_of_injective P.f P.inj
      simp only [Fintype.card_fin] at hle; omega
    obtain ⟨mFin, w, hw, hmadj⟩ := exists_edge_from_path_outside G hConn P hnot
    have hm1 : 1 ≤ mFin.1 := by
      by_contra h0
      have hm0 : mFin = 0 := Fin.ext (by change mFin.1 = 0; omega)
      rw [hm0] at hmadj; exact max_path_not_adj_outside_start P hmax hw hmadj
    have hmk : mFin.1 < k := by
      by_contra hge
      have hmk_eq : mFin = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
      rw [hmk_eq] at hmadj
      have hrev_hw : w ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hw ⟨t.rev, ht⟩
      have hrev_adj : G.Adj (P.reverse.f 0) w := by rw [P.reverse_zero]; exact hmadj
      exact max_path_not_adj_outside_start P.reverse hmax hrev_hw hrev_adj
    have hne0k : P.f 0 ≠ P.f (Fin.last k) := fun h => by
      have := congrArg Fin.val (P.inj h); simp [Fin.last] at this; omega
    have hnot_ends : ¬ G.Adj (P.f 0) (P.f (Fin.last k)) :=
      max_path_not_adj_ends P hmax hw hm1 hmk hmadj
    have h0_in : ∀ u, G.Adj (P.f 0) u → u ∈ Set.range P.f := fun u hu => by
      by_contra hno; exact max_path_not_adj_outside_start P hmax hno hu
    have hk_in : ∀ u, G.Adj (P.f (Fin.last k)) u → u ∈ Set.range P.f := fun u hu => by
      by_contra hno
      have hrev_no : u ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hno ⟨t.rev, ht⟩
      have hrev_adj : G.Adj (P.reverse.f 0) u := by rw [P.reverse_zero]; exact hu
      exact max_path_not_adj_outside_start P.reverse hmax hrev_no hrev_adj
    have hdeg_sum : k + 1 ≤ G.degree (P.f 0) + G.degree (P.f (Fin.last k)) := by
      have := hOre (P.f 0) (P.f (Fin.last k)) hne0k hnot_ends; omega
    obtain ⟨i, h0i, hik⟩ := ore_pigeonhole_on_path G P h0_in hk_in hdeg_sum
    exact max_path_no_ore_swap P hmax hw mFin.2 hmadj i ⟨h0i, hik⟩
  have hbij : Function.Bijective P.f :=
    (Fintype.bijective_iff_injective_and_card P.f).mpr ⟨P.inj, by simpa using hfull⟩
  by_cases hend : G.Adj (P.f 0) (P.f (Fin.last k))
  · refine ⟨⟨hcard3, fun t => P.f ⟨t.1, by omega⟩,
      fun a b h => Fin.ext (by have := congrArg Fin.val (P.inj h); dsimp at this; exact this),
      fun t => ?_⟩⟩
    by_cases htk : t.1 < k
    · have hmod : (t.1 + 1) % Fintype.card V = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have := P.adj ⟨t.1, htk⟩
      convert this using 2 <;> (apply Fin.ext; simp [hmod])
    · have hteq : t.1 = k := by omega
      have hmod : (t.1 + 1) % Fintype.card V = 0 := by
        have : t.1 + 1 = Fintype.card V := by omega
        rw [this, Nat.mod_self]
      convert hend.symm using 2
      · apply Fin.ext; simp [Fin.last, hteq]
      · apply Fin.ext; dsimp; exact hmod
  · have hne0k : P.f 0 ≠ P.f (Fin.last k) := fun h => by
      have := congrArg Fin.val (P.inj h); simp [Fin.last] at this; omega
    have h0_in : ∀ u, G.Adj (P.f 0) u → u ∈ Set.range P.f := fun u _ => hbij.2 u
    have hk_in : ∀ u, G.Adj (P.f (Fin.last k)) u → u ∈ Set.range P.f := fun u _ => hbij.2 u
    have hdeg_sum : k + 1 ≤ G.degree (P.f 0) + G.degree (P.f (Fin.last k)) := by
      have := hOre (P.f 0) (P.f (Fin.last k)) hne0k hend; omega
    obtain ⟨i, h0i, hik⟩ := ore_pigeonhole_on_path G P h0_in hk_in hdeg_sum
    let c : Fin (Fintype.card V) → V := fun t =>
      if h : t.1 ≤ i.1 then P.f ⟨i.1 - t.1, by omega⟩
      else P.f ⟨t.1, by omega⟩
    have hcinj : Function.Injective c := by
      intro a b hab
      dsimp only [c] at hab
      split_ifs at hab with ha hb hb
      · have h := congrArg Fin.val (P.inj hab); dsimp at h; exact Fin.ext (by omega)
      · have h := congrArg Fin.val (P.inj hab); dsimp at h; omega
      · have h := congrArg Fin.val (P.inj hab); dsimp at h; omega
      · have h := congrArg Fin.val (P.inj hab); dsimp at h; exact Fin.ext (by omega)
    refine ⟨⟨hcard3, c, hcinj, fun t => ?_⟩⟩
    by_cases ht1 : t.1 < i.1
    · have ha : t.1 ≤ i.1 := by omega
      have hmod : (t.1 + 1) % Fintype.card V = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hb : (t.1 + 1) % Fintype.card V ≤ i.1 := by rw [hmod]; omega
      dsimp only [c]; rw [dif_pos ha, dif_pos hb]
      have := (P.adj ⟨i.1 - t.1 - 1, by omega⟩).symm
      convert this using 2 <;> (apply Fin.ext; simp [hmod]; omega)
    · by_cases ht2 : t.1 = i.1
      · have ha : t.1 ≤ i.1 := by omega
        have hmod : (t.1 + 1) % Fintype.card V = i.1 + 1 := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hb : ¬ ((t.1 + 1) % Fintype.card V ≤ i.1) := by rw [hmod]; omega
        dsimp only [c]; rw [dif_pos ha, dif_neg hb]
        convert h0i using 2
        · apply Fin.ext; simp [ht2]
        · apply Fin.ext; simp [hmod]
      · by_cases ht3 : t.1 < k
        · have ha : ¬ (t.1 ≤ i.1) := by omega
          have hmod : (t.1 + 1) % Fintype.card V = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
          have hb : ¬ ((t.1 + 1) % Fintype.card V ≤ i.1) := by rw [hmod]; omega
          dsimp only [c]; rw [dif_neg ha, dif_neg hb]
          have := P.adj ⟨t.1, ht3⟩
          convert this using 2 <;> (apply Fin.ext; simp [hmod])
        · have htk : t.1 = k := by omega
          have ha : ¬ (t.1 ≤ i.1) := by omega
          have hmod : (t.1 + 1) % Fintype.card V = 0 := by
            have : t.1 + 1 = Fintype.card V := by omega
            rw [this, Nat.mod_self]
          have hb : (t.1 + 1) % Fintype.card V ≤ i.1 := by rw [hmod]; omega
          dsimp only [c]; rw [dif_neg ha, dif_pos hb]
          convert hik.symm using 2
          · apply Fin.ext; simp [Fin.last, htk]
          · apply Fin.ext; dsimp; rw [hmod]; omega

/-- **Immediate WOWII #190 Small-`n` Closure (δ ≥ s, n ≤ 2s + 1)**: 0 sorry! -/
theorem isTraceable_of_minDeg_and_card_le [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {s : ℕ}
    (hmin : ∀ v : V, s ≤ G.degree v) (hcard : Fintype.card V ≤ 2 * s + 1) :
    IsTraceable G :=
  isTraceable_of_ore G hG fun u v _ _ => by
    have := hmin u; have := hmin v; omega

/-- **Immediate WOWII #190 Small-`n` Closure (ALL connected G with `s = secondSmallestDegree G`, `n ≤ 2s`)**:
0 sorry, 0 custom axioms! -/
theorem isTraceable_of_card_le_two_s [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {s : ℕ} (hs : secondSmallestDegree G = s)
    (hcard : Fintype.card V ≤ 2 * s) :
    IsTraceable G := by
  haveI : Nonempty V := hG.nonempty
  rcases branch_split_of_secondSmallestDegree G with hall | ⟨z, hdz, hrest⟩
  · exact isTraceable_of_minDeg_and_card_le G hG (fun v => hs ▸ hall v) (by omega)
  · by_cases hn3 : Fintype.card V ≤ 3
    · exact isTraceable_of_ore G hG fun u v _ _ => by
        have hu : 1 ≤ G.degree u := by
          obtain ⟨w, hw⟩ := exists_ne u
          obtain ⟨p⟩ := hG u w
          cases p with
          | nil => exact absurd rfl hw.symm
          | @cons _ x _ hadj _ =>
            rw [← G.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨x, by rw [G.mem_neighborFinset]; exact hadj⟩
        have hv : 1 ≤ G.degree v := by
          obtain ⟨w, hw⟩ := exists_ne v
          obtain ⟨p⟩ := hG v w
          cases p with
          | nil => exact absurd rfl hw.symm
          | @cons _ x _ hadj _ =>
            rw [← G.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨x, by rw [G.mem_neighborFinset]; exact hadj⟩
        omega
    · let V' := {v : V // v ≠ z}
      let G' : SimpleGraph V' := G.induce {v : V | v ≠ z}
      have hcardV' : Fintype.card V' = Fintype.card V - 1 := by
        simp [V', Fintype.card_subtype_compl]
      have hdegG' : ∀ v : V', G.degree v.1 - (if G.Adj v.1 z then 1 else 0) ≤ G'.degree v := by
        intro v
        rw [← G.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree]
        have hsub : (G.neighborFinset v.1).erase z ⊆ (G'.neighborFinset v).image Subtype.val := by
          intro w hw
          rw [Finset.mem_erase, G.mem_neighborFinset] at hw
          refine Finset.mem_image.mpr ⟨⟨w, hw.1⟩, ?_, rfl⟩
          rw [G'.mem_neighborFinset]; exact hw.2
        have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
        split_ifs with hadj
        · have hzmem : z ∈ G.neighborFinset v.1 := by rw [G.mem_neighborFinset]; exact hadj
          have := Finset.card_erase_of_mem hzmem; omega
        · have hznot : z ∉ G.neighborFinset v.1 := fun h => hadj (by rwa [G.mem_neighborFinset] at h)
          rw [Finset.erase_eq_of_notMem hznot] at hle; omega
      have hminG' : ∀ v : V', s - 1 ≤ G'.degree v := by
        intro v
        have h1 := hrest v.1 v.2; rw [hs] at h1
        have h2 := hdegG' v
        split_ifs at h2 <;> omega
      have htrace_of_cycle : Nonempty (CycleVec G' (Fintype.card V')) → IsTraceable G := by
        rintro ⟨C⟩
        obtain ⟨y0, hy0⟩ := exists_ne z
        obtain ⟨p⟩ := hG z y0
        have hex_z : ∃ y : V', G.Adj z y.1 := by
          cases p with
          | nil => exact absurd rfl hy0.symm
          | @cons _ x _ hadj _ => exact ⟨⟨x, hadj.ne.symm⟩, hadj⟩
        obtain ⟨y, hyadj⟩ := hex_z
        have hbij : Function.Bijective C.f :=
          (Fintype.bijective_iff_injective_and_card C.f).mpr ⟨C.inj, by simp⟩
        obtain ⟨r, hr⟩ := hbij.2 y
        let Pfull : PathVec G (Fintype.card V') :=
          { f := fun t =>
              if ht : t.1 = 0 then z
              else (C.f ⟨(r.1 + (t.1 - 1)) % Fintype.card V', Nat.mod_lt _ (by omega)⟩).1
            inj := by
              intro a b hab
              dsimp only at hab
              split_ifs at hab with ha hb hb
              · exact Fin.ext (ha.trans hb.symm)
              · exact absurd hab.symm (C.f _).2
              · exact absurd hab (C.f _).2
              · have hsub := Subtype.ext hab
                have hmod := congrArg Fin.val (C.inj hsub)
                dsimp at hmod
                have ha' : a.1 - 1 < Fintype.card V' := by omega
                have hb' : b.1 - 1 < Fintype.card V' := by omega
                have heq_sub : a.1 - 1 = b.1 - 1 := by
                  by_cases hle : r.1 + (a.1 - 1) < Fintype.card V'
                  · by_cases hleb : r.1 + (b.1 - 1) < Fintype.card V'
                    · rw [Nat.mod_eq_of_lt hle, Nat.mod_eq_of_lt hleb] at hmod; omega
                    · have hmb : (r.1 + (b.1 - 1)) % Fintype.card V' = r.1 + (b.1 - 1) - Fintype.card V' := by
                        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                      rw [Nat.mod_eq_of_lt hle, hmb] at hmod; omega
                  · by_cases hleb : r.1 + (b.1 - 1) < Fintype.card V'
                    · have hma : (r.1 + (a.1 - 1)) % Fintype.card V' = r.1 + (a.1 - 1) - Fintype.card V' := by
                        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                      rw [hma, Nat.mod_eq_of_lt hleb] at hmod; omega
                    · have hma : (r.1 + (a.1 - 1)) % Fintype.card V' = r.1 + (a.1 - 1) - Fintype.card V' := by
                        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                      have hmb : (r.1 + (b.1 - 1)) % Fintype.card V' = r.1 + (b.1 - 1) - Fintype.card V' := by
                        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                      rw [hma, hmb] at hmod; omega
                exact Fin.ext (by omega)
            adj := fun t => by
              simp only [Fin.val_castSucc, Fin.val_succ]
              by_cases ht : t.1 = 0
              · have ht1 : ¬ (t.1 + 1 = 0) := by omega
                rw [dif_pos ht, dif_neg ht1]
                have hr0 : (⟨(r.1 + (t.1 + 1 - 1)) % Fintype.card V', Nat.mod_lt _ (by omega)⟩ : Fin (Fintype.card V')) = r := by
                  apply Fin.ext; dsimp
                  have : r.1 + t.1 = r.1 := by omega
                  rw [this, Nat.mod_eq_of_lt r.2]
                rw [hr0, hr]; exact hyadj
              · have ht1 : ¬ (t.1 + 1 = 0) := by omega
                rw [dif_neg ht, dif_neg ht1]
                let idx : Fin (Fintype.card V') :=
                  ⟨(r.1 + (t.1 - 1)) % Fintype.card V', Nat.mod_lt _ (by omega)⟩
                have hnext : (⟨(r.1 + (t.1 + 1 - 1)) % Fintype.card V', Nat.mod_lt _ (by omega)⟩ : Fin (Fintype.card V')) =
                    ⟨(idx.1 + 1) % Fintype.card V', Nat.mod_lt _ (by omega)⟩ := by
                  apply Fin.ext; dsimp [idx]
                  have : r.1 + t.1 = (r.1 + (t.1 - 1)) + 1 := by omega
                  rw [this, ← Nat.mod_add_mod]
                rw [hnext]; exact C.adj idx }
        exact ⟨Pfull.f 0, Pfull.f (Fin.last (Fintype.card V')),
          PathVec.toWalkAux (Fintype.card V') Pfull.f Pfull.adj,
          Pfull.isHamiltonian_of_card_eq (by omega)⟩
      by_cases hlt2s : Fintype.card V ≤ 2 * s - 1
      · exact htrace_of_cycle (exists_hamCycle_of_ore G' (by omega) fun u v _ _ => by
          have := hminG' u; have := hminG' v; omega)
      · have hVeq : Fintype.card V' = 2 * s - 1 := by omega
        have hG'conn : G'.Connected := by
          haveI : Nonempty V' := Fintype.card_pos_iff.mp (by omega)
          refine SimpleGraph.Connected.mk fun u v => ?_
          by_cases huv : u = v
          · subst huv; rfl
          · by_cases hadj : G'.Adj u v
            · exact hadj.reachable
            · have hdisj : ((G'.neighborFinset u) ∩ (G'.neighborFinset v)).Nonempty := by
                rw [← Finset.card_pos]
                have hsub : (G'.neighborFinset u ∪ G'.neighborFinset v) ⊆ (Finset.univ.erase u).erase v := by
                  intro x hx
                  rw [Finset.mem_erase, Finset.mem_erase]
                  refine ⟨?_, ?_, Finset.mem_univ x⟩
                  · intro hxv; subst hxv
                    rcases Finset.mem_union.mp hx with h | h
                    · rw [G'.mem_neighborFinset] at h; exact hadj h
                    · rw [G'.mem_neighborFinset] at h; exact G'.loopless.irrefl _ h
                  · intro hxu; subst hxu
                    rcases Finset.mem_union.mp hx with h | h
                    · rw [G'.mem_neighborFinset] at h; exact G'.loopless.irrefl _ h
                    · rw [G'.mem_neighborFinset] at h; exact hadj h.symm
                have hu_le : (G'.neighborFinset u ∪ G'.neighborFinset v).card ≤ Fintype.card V' - 2 := by
                  have h1 := Finset.card_le_card hsub
                  have hvu : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩
                  rw [Finset.card_erase_of_mem hvu, Finset.card_erase_of_mem (Finset.mem_univ u),
                      Finset.card_univ] at h1
                  exact h1
                have h2 := Finset.card_union_add_card_inter (G'.neighborFinset u) (G'.neighborFinset v)
                rw [G'.card_neighborFinset_eq_degree, G'.card_neighborFinset_eq_degree] at h2
                have := hminG' u; have := hminG' v; omega
              obtain ⟨w, hw⟩ := hdisj
              rw [Finset.mem_inter, G'.mem_neighborFinset, G'.mem_neighborFinset] at hw
              exact hw.1.reachable.trans hw.2.symm.reachable
        haveI : Nonempty V' := hG'conn.nonempty
        obtain ⟨k', P', hmax'⟩ := exists_max_pathVec G'
        have hfull' : k' + 1 = Fintype.card V' := by
          by_contra hnot
          have hlt : k' + 1 < Fintype.card V' := by
            have hle := Fintype.card_le_of_injective P'.f P'.inj
            simp only [Fintype.card_fin] at hle; omega
          obtain ⟨mFin, w, hw, hmadj⟩ := exists_edge_from_path_outside G' hG'conn P' hnot
          have hm1 : 1 ≤ mFin.1 := by
            by_contra h0
            have hm0 : mFin = 0 := Fin.ext (by change mFin.1 = 0; omega)
            rw [hm0] at hmadj; exact max_path_not_adj_outside_start P' hmax' hw hmadj
          have hmk : mFin.1 < k' := by
            by_contra hge
            have hmk_eq : mFin = Fin.last k' := Fin.ext (by simp [Fin.last]; omega)
            rw [hmk_eq] at hmadj
            have hrev_hw : w ∉ Set.range P'.reverse.f := fun ⟨t, ht⟩ => hw ⟨t.rev, ht⟩
            have hrev_adj : G'.Adj (P'.reverse.f 0) w := by rw [P'.reverse_zero]; exact hmadj
            exact max_path_not_adj_outside_start P'.reverse hmax' hrev_hw hrev_adj
          have h0_in : ∀ u, G'.Adj (P'.f 0) u → u ∈ Set.range P'.f := fun u hu => by
            by_contra hno; exact max_path_not_adj_outside_start P' hmax' hno hu
          have hk_in : ∀ u, G'.Adj (P'.f (Fin.last k')) u → u ∈ Set.range P'.f := fun u hu => by
            by_contra hno
            have hrev_no : u ∉ Set.range P'.reverse.f := fun ⟨t, ht⟩ => hno ⟨t.rev, ht⟩
            have hrev_adj : G'.Adj (P'.reverse.f 0) u := by rw [P'.reverse_zero]; exact hu
            exact max_path_not_adj_outside_start P'.reverse hmax' hrev_no hrev_adj
          have hdeg_sum : k' + 1 ≤ G'.degree (P'.f 0) + G'.degree (P'.f (Fin.last k')) := by
            have := hminG' (P'.f 0); have := hminG' (P'.f (Fin.last k')); omega
          obtain ⟨i, h0i, hik⟩ := ore_pigeonhole_on_path G' P' h0_in hk_in hdeg_sum
          exact max_path_no_ore_swap P' hmax' hw mFin.2 hmadj i ⟨h0i, hik⟩
        by_cases hz0 : G.Adj z (P'.f 0).1
        · let Pfull : PathVec G (k' + 1) :=
            { f := fun t => if ht : t.1 = 0 then z else (P'.f ⟨t.1 - 1, by omega⟩).1
              inj := by
                intro a b hab
                dsimp only at hab
                split_ifs at hab with ha hb hb
                · exact Fin.ext (ha.trans hb.symm)
                · exact absurd hab.symm (P'.f _).2
                · exact absurd hab (P'.f _).2
                · have := congrArg Fin.val (P'.inj (Subtype.ext hab))
                  dsimp at this; exact Fin.ext (by omega)
              adj := fun t => by
                simp only [Fin.val_castSucc, Fin.val_succ]
                by_cases ht : t.1 = 0
                · have ht1 : ¬ (t.1 + 1 = 0) := by omega
                  rw [dif_pos ht, dif_neg ht1]
                  have : (⟨t.1 + 1 - 1, by omega⟩ : Fin (k' + 1)) = 0 := Fin.ext (by dsimp; omega)
                  rw [this]; exact hz0
                · have ht1 : ¬ (t.1 + 1 = 0) := by omega
                  rw [dif_neg ht, dif_neg ht1]
                  have hstep : G.Adj (P'.f (⟨t.1 - 1, by omega⟩ : Fin k').castSucc).1
                      (P'.f (⟨t.1 - 1, by omega⟩ : Fin k').succ).1 := P'.adj ⟨t.1 - 1, by omega⟩
                  convert hstep using 2
                  · rfl
                  · congr 1; apply Fin.ext; simp; omega }
          exact ⟨Pfull.f 0, Pfull.f (Fin.last (k' + 1)),
            PathVec.toWalkAux (k' + 1) Pfull.f Pfull.adj,
            Pfull.isHamiltonian_of_card_eq (by omega)⟩
        · have hdeg0_ge : s ≤ G'.degree (P'.f 0) := by
            have h1 := hrest (P'.f 0).1 (P'.f 0).2; rw [hs] at h1
            have h2 := hdegG' (P'.f 0)
            rw [if_neg (fun h => hz0 h.symm)] at h2; omega
          have hbij : Function.Bijective P'.f :=
            (Fintype.bijective_iff_injective_and_card P'.f).mpr ⟨P'.inj, by simpa using hfull'⟩
          apply htrace_of_cycle
          by_cases hend : G'.Adj (P'.f 0) (P'.f (Fin.last k'))
          · refine ⟨⟨by omega, fun t => P'.f ⟨t.1, by omega⟩,
              fun a b h => Fin.ext (by have := congrArg Fin.val (P'.inj h); dsimp at this; exact this),
              fun t => ?_⟩⟩
            by_cases htk : t.1 < k'
            · have hmod : (t.1 + 1) % Fintype.card V' = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
              have := P'.adj ⟨t.1, htk⟩
              convert this using 2 <;> (apply Fin.ext; simp [hmod])
            · have hteq : t.1 = k' := by omega
              have hmod : (t.1 + 1) % Fintype.card V' = 0 := by
                have : t.1 + 1 = Fintype.card V' := by omega
                rw [this, Nat.mod_self]
              convert hend.symm using 2
              · apply Fin.ext; simp [Fin.last, hteq]
              · apply Fin.ext; dsimp; exact hmod
          · have h0_in : ∀ u, G'.Adj (P'.f 0) u → u ∈ Set.range P'.f := fun u _ => hbij.2 u
            have hk_in : ∀ u, G'.Adj (P'.f (Fin.last k')) u → u ∈ Set.range P'.f := fun u _ => hbij.2 u
            have hdeg_sum : k' + 1 ≤ G'.degree (P'.f 0) + G'.degree (P'.f (Fin.last k')) := by
              have := hminG' (P'.f (Fin.last k')); omega
            obtain ⟨i, h0i, hik⟩ := ore_pigeonhole_on_path G' P' h0_in hk_in hdeg_sum
            let c : Fin (Fintype.card V') → V' := fun t =>
              if h : t.1 ≤ i.1 then P'.f ⟨i.1 - t.1, by omega⟩
              else P'.f ⟨t.1, by omega⟩
            have hcinj : Function.Injective c := by
              intro a b hab
              dsimp only [c] at hab
              split_ifs at hab with ha hb hb
              · have h := congrArg Fin.val (P'.inj hab); dsimp at h; exact Fin.ext (by omega)
              · have h := congrArg Fin.val (P'.inj hab); dsimp at h; omega
              · have h := congrArg Fin.val (P'.inj hab); dsimp at h; omega
              · have h := congrArg Fin.val (P'.inj hab); dsimp at h; exact Fin.ext (by omega)
            refine ⟨⟨by omega, c, hcinj, fun t => ?_⟩⟩
            by_cases ht1 : t.1 < i.1
            · have ha : t.1 ≤ i.1 := by omega
              have hmod : (t.1 + 1) % Fintype.card V' = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
              have hb : (t.1 + 1) % Fintype.card V' ≤ i.1 := by rw [hmod]; omega
              dsimp only [c]; rw [dif_pos ha, dif_pos hb]
              have := (P'.adj ⟨i.1 - t.1 - 1, by omega⟩).symm
              convert this using 2 <;> (apply Fin.ext; simp [hmod]; omega)
            · by_cases ht2 : t.1 = i.1
              · have ha : t.1 ≤ i.1 := by omega
                have hmod : (t.1 + 1) % Fintype.card V' = i.1 + 1 := by
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                have hb : ¬ ((t.1 + 1) % Fintype.card V' ≤ i.1) := by rw [hmod]; omega
                dsimp only [c]; rw [dif_pos ha, dif_neg hb]
                convert h0i using 2
                · apply Fin.ext; simp [ht2]
                · apply Fin.ext; simp [hmod]
              · by_cases ht3 : t.1 < k'
                · have ha : ¬ (t.1 ≤ i.1) := by omega
                  have hmod : (t.1 + 1) % Fintype.card V' = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
                  have hb : ¬ ((t.1 + 1) % Fintype.card V' ≤ i.1) := by rw [hmod]; omega
                  dsimp only [c]; rw [dif_neg ha, dif_neg hb]
                  have := P'.adj ⟨t.1, ht3⟩
                  convert this using 2 <;> (apply Fin.ext; simp [hmod])
                · have htk : t.1 = k' := by omega
                  have ha : ¬ (t.1 ≤ i.1) := by omega
                  have hmod : (t.1 + 1) % Fintype.card V' = 0 := by
                    have : t.1 + 1 = Fintype.card V' := by omega
                    rw [this, Nat.mod_self]
                  have hb : (t.1 + 1) % Fintype.card V' ≤ i.1 := by rw [hmod]; omega
                  dsimp only [c]; rw [dif_neg ha, dif_pos hb]
                  convert hik.symm using 2
                  · apply Fin.ext; simp [Fin.last, htk]
                  · apply Fin.ext; dsimp; rw [hmod]; omega

end WOWII190
