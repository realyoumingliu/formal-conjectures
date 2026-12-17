import WOWII190.R38_S4_K1_NotUZ14

/-!
# `R38_S4_K1_NotUZ15.lean` -- far-case progress for `K10CDS`

Session 9.  Continues `R38_S4_K1_NotUZ14.lean`.

Contents (0 sorry, no custom axioms, no `native_decide`):

* `walk_cross`, `exists_cross` -- a connected graph has an edge crossing any
  nonempty proper subset.
* `far_walk` -- walk interface: in a connected graph, a far vertex `z`
  (`z != a`, `not a ~ z`) yields a distance-`2` vertex `y` (`a ~ u ~ y`).
* `K10CDS_far_deg5_complete` -- complete far case `deg a = 5` (`K10CDS_far_deg5`
  of `NotUZ14` plus the walk interface).
* `K10CDS_far_deg4` -- complete far case `deg a = 4` (`|N(a)| = 4`, `|Z| = 5`).
-/

set_option linter.unusedVariables false

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

universe u

/-! ### Crossing-edge lemma -/

private lemma walk_cross {W : Type*} (H : SimpleGraph W) (S : Finset W) :
    ∀ {s z : W} (p : H.Walk s z), s ∈ S → z ∉ S →
      ∃ u ∈ S, ∃ v ∉ S, H.Adj u v := by
  intro s z p
  induction p with
  | nil => intro hs hz; exact absurd hs hz
  | @cons u v w hadj rest ih =>
      intro hu hw
      by_cases hv : v ∈ S
      · exact ih hv hw
      · exact ⟨u, hu, v, hv, hadj⟩

private lemma exists_cross {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hconn : H.Connected) (S : Finset W)
    (hS : S.Nonempty) (hz : ∃ z : W, z ∉ S) :
    ∃ u ∈ S, ∃ v ∉ S, H.Adj u v := by
  obtain ⟨s, hs⟩ := hS
  obtain ⟨z, hz'⟩ := hz
  obtain ⟨p⟩ := hconn.1 s z
  exact walk_cross H S p hs hz'

/-! ### The walk interface -/

/-- In a connected graph, if `z` is far from `a` (`z ≠ a`, `¬ a ~ z`), then there is a
distance-`2` vertex `y` and `u` with `a ~ u ~ y`, `y ≠ a`, `¬ a ~ y`. -/
lemma far_walk {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hconn : H.Connected) (a z : W)
    (hza : z ≠ a) (hnadj : ¬ H.Adj a z) :
    ∃ y u : W, H.Adj a u ∧ H.Adj y u ∧ y ≠ a ∧ ¬ H.Adj a y := by
  classical
  let S0 : Finset W := insert a (H.neighborFinset a)
  have hS0ne : S0.Nonempty := ⟨a, Finset.mem_insert_self a _⟩
  have hzout : z ∉ S0 := by
    simp only [S0, Finset.mem_insert, H.mem_neighborFinset]
    rintro (h | h)
    · exact hza h
    · exact hnadj h
  obtain ⟨u, huS0, v, hvS0, huv⟩ := exists_cross H hconn S0 hS0ne ⟨z, hzout⟩
  have hua : u ≠ a := by
    intro h
    apply hvS0
    apply Finset.mem_insert_of_mem
    exact (H.mem_neighborFinset a v).mpr (by rw [← h]; exact huv)
  have hau : H.Adj a u := by
    rcases Finset.mem_insert.mp huS0 with h | h
    · exact absurd h hua
    · exact (H.mem_neighborFinset a u).mp h
  have hva : v ≠ a := by
    intro h; apply hvS0; rw [h]; exact Finset.mem_insert_self a _
  have hnav : ¬ H.Adj a v := by
    intro h
    apply hvS0
    exact Finset.mem_insert_of_mem ((H.mem_neighborFinset a v).mpr h)
  exact ⟨v, u, hau, huv.symm, hva, hnav⟩

/-- Complete far case `deg a = 5`: `K10CDS_far_deg5` plus the walk interface. -/
lemma K10CDS_far_deg5_complete {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 10) (hconn : H.Connected)
    (hmin : ∀ x, 3 ≤ H.degree x) (a z : W)
    (hza : z ≠ a) (hnadj : ¬ H.Adj a z)
    (hnc : ∀ y : W, H.Adj a y → ¬ H.Adj z y)
    (hdeg : H.degree a = 5) :
    ∃ S : Finset W, S.card ≤ 5 ∧ a ∈ S ∧
      (∀ x ∈ S, ReachIn H S x a) ∧
      (∀ x : W, x ∈ S ∨ ∃ d ∈ S, H.Adj x d) :=
  K10CDS_far_deg5 H hcard hmin a z hza hnadj hnc hdeg (far_walk H hconn a z hza hnadj)

/-! ### Far case `deg a = 4` -/

/-- **Far-vertex case of `K10CDS` when `deg a = 4`**: `|N(a)| = 4`, `|Z| = 5`,
`z ∈ Z` far from `a`.  Then `a` lies in a connected dominating set of size `≤ 5`. -/
lemma K10CDS_far_deg4 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 10) (hconn : H.Connected)
    (hmin : ∀ x, 3 ≤ H.degree x) (a z : W)
    (hza : z ≠ a) (hnadj : ¬ H.Adj a z)
    (hnc : ∀ y : W, H.Adj a y → ¬ H.Adj z y)
    (hdeg : H.degree a = 4) :
    ∃ S : Finset W, S.card ≤ 5 ∧ a ∈ S ∧
      (∀ x ∈ S, ReachIn H S x a) ∧
      (∀ x : W, x ∈ S ∨ ∃ d ∈ S, H.Adj x d) := by
  classical
  let N : Finset W := Finset.univ.filter (fun x => H.Adj a x)
  have hNmem : ∀ x : W, x ∈ N ↔ H.Adj a x := by
    intro x; simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
  have haN : a ∉ N := by rw [hNmem]; exact H.loopless.irrefl a
  have hNcard : N.card = 4 := by
    have hNeq : N = H.neighborFinset a := by
      ext x; rw [hNmem x]
      exact (by rw [H.mem_neighborFinset] : x ∈ H.neighborFinset a ↔ H.Adj a x).symm
    rw [hNeq, H.card_neighborFinset_eq_degree, hdeg]
  let Z : Finset W := Finset.univ \ insert a N
  have hZmem : ∀ x : W, x ∈ Z ↔ x ≠ a ∧ ¬ H.Adj a x := by
    intro x
    simp only [Z, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, hNmem, not_or]
  have hzZ : z ∈ Z := (hZmem z).mpr ⟨hza, hnadj⟩
  have hZcard : Z.card = 5 := by
    have hunion : insert a N ∪ Z = Finset.univ := by
      have hh := Finset.union_sdiff_of_subset (s := insert a N) (t := Finset.univ)
        (Finset.subset_univ _)
      simpa [Z] using hh
    have hdisj : Disjoint (insert a N) Z := by
      rw [Finset.disjoint_left]
      intro x hx hxz
      exact (Finset.mem_sdiff.mp hxz).2 hx
    have hI : (insert a N).card = 5 := by
      rw [Finset.card_insert_of_notMem haN, hNcard]
    have hcount : (insert a N).card + Z.card = 10 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hcard]
    omega
  have hQmem : ∀ x : W, x ∈ H.neighborFinset z ↔ H.Adj z x := fun x => H.mem_neighborFinset z x
  -- `Q := neighborFinset z` sits inside `Z.erase z`
  have hNz_sub : H.neighborFinset z ⊆ Z.erase z := by
    intro w hw
    have hwzw : H.Adj z w := (hQmem w).mp hw
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro hwzz
      rw [hwzz] at hwzw
      exact H.loopless.irrefl z hwzw
    · exact (hZmem w).mpr ⟨fun hwa => hnadj (by rw [hwa] at hwzw; exact hwzw.symm),
        fun haw => hnc w haw hwzw⟩
  have hNdeg : 3 ≤ (H.neighborFinset z).card := by
    rw [H.card_neighborFinset_eq_degree]; exact hmin z
  have hZerase : (Z.erase z).card = 4 := by
    rw [Finset.card_erase_of_mem hzZ, hZcard]
  -- crossing edge from `insert a N` to `Z`
  have hcross : ∃ u : W, u ∈ N ∧ ∃ v : W, v ∈ Z ∧ H.Adj u v := by
    have hS0 : (insert a N).Nonempty := ⟨a, Finset.mem_insert_self a N⟩
    have hznot : z ∉ insert a N := (Finset.mem_sdiff.mp hzZ).2
    obtain ⟨u, huS0, v, hvS0, huv⟩ := exists_cross H hconn (insert a N) hS0 ⟨z, hznot⟩
    have hua : u ≠ a := by
      intro h
      apply hvS0
      apply Finset.mem_insert_of_mem
      exact (hNmem v).mpr (by rw [← h]; exact huv)
    have huN' : u ∈ N := by
      rcases Finset.mem_insert.mp huS0 with h | h
      · exact absurd h hua
      · exact h
    have hvZ : v ∈ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS0⟩
    exact ⟨u, huN', v, hvZ, huv⟩
  by_cases hQeq : H.neighborFinset z = Z.erase z
  · -- Case 1: `z` is complete to `Z \ {z}`
    obtain ⟨u, huN, v, hvZ, huv⟩ := hcross
    have hau : H.Adj a u := (hNmem u).mp huN
    have hvz : v ≠ z := by
      intro h
      rw [h] at huv
      exact hnc u hau huv.symm
    have hzv : H.Adj z v := by
      have hvQ : v ∈ H.neighborFinset z := by
        rw [hQeq]; exact Finset.mem_erase.mpr ⟨hvz, hvZ⟩
      exact (hQmem v).mp hvQ
    let S : Finset W := {a, u, v, z}
    have haS : a ∈ S := by simp [S]
    have huS : u ∈ S := by simp [S]
    have hvS : v ∈ S := by simp [S]
    have hzS : z ∈ S := by simp [S]
    have hreach_u : ReachIn H S u a := rIn_step H S huS haS hau.symm
    have hreach_v : ReachIn H S v a :=
      rIn_trans H S (rIn_step H S hvS huS huv.symm) hreach_u
    have hreach_z : ReachIn H S z a :=
      rIn_trans H S (rIn_step H S hzS hvS hzv) hreach_v
    have hcardS : S.card ≤ 5 := by
      have h1 : S.card ≤ ({u, v, z} : Finset W).card + 1 := by
        simpa [S] using Finset.card_insert_le a ({u, v, z} : Finset W)
      have h2 : ({u, v, z} : Finset W).card ≤ ({v, z} : Finset W).card + 1 :=
        Finset.card_insert_le u ({v, z} : Finset W)
      have h3 : ({v, z} : Finset W).card ≤ ({z} : Finset W).card + 1 :=
        Finset.card_insert_le v ({z} : Finset W)
      have h4 : ({z} : Finset W).card = 1 := Finset.card_singleton z
      omega
    refine ⟨S, hcardS, haS, ?_, ?_⟩
    · intro x hx
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact rIn_refl H S haS
      · exact hreach_u
      · exact hreach_v
      · exact hreach_z
    · intro x
      by_cases hxa : x = a
      · exact Or.inl (by rw [hxa]; exact haS)
      · by_cases hadj : H.Adj a x
        · exact Or.inr ⟨a, haS, hadj.symm⟩
        · have hxZ : x ∈ Z := (hZmem x).mpr ⟨hxa, hadj⟩
          by_cases hxz : x = z
          · exact Or.inl (by rw [hxz]; exact hzS)
          · by_cases hxv : x = v
            · exact Or.inl (by rw [hxv]; exact hvS)
            · have hxQ : x ∈ H.neighborFinset z := by
                rw [hQeq]; exact Finset.mem_erase.mpr ⟨hxz, hxZ⟩
              exact Or.inr ⟨z, hzS, ((hQmem x).mp hxQ).symm⟩
  · -- Case 2: `z` has a unique non-neighbour `p` in `Z \ {z}`
    have hdiffnonempty : (Z.erase z \ H.neighborFinset z).Nonempty := by
      by_contra hc
      rw [Finset.not_nonempty_iff_eq_empty] at hc
      apply hQeq
      exact Finset.Subset.antisymm hNz_sub (Finset.sdiff_eq_empty_iff_subset.mp hc)
    obtain ⟨p, hp⟩ := hdiffnonempty
    rw [Finset.mem_sdiff] at hp
    obtain ⟨hpZerase, hpQ⟩ := hp
    have hpZ : p ∈ Z := Finset.mem_of_mem_erase hpZerase
    have hpz : p ≠ z := (Finset.mem_erase.mp hpZerase).1
    have hpnz : ¬ H.Adj z p := fun h => hpQ ((hQmem p).mpr h)
    have hdiffle : (Z.erase z \ H.neighborFinset z).card ≤ 1 := by
      have hcs := Finset.card_sdiff_of_subset hNz_sub
      have h1 : (H.neighborFinset z).card ≤ 4 := by
        rw [← hZerase]; exact Finset.card_le_card hNz_sub
      omega
    have hdiffcard : (Z.erase z \ H.neighborFinset z).card = 1 := by
      have hpos : 0 < (Z.erase z \ H.neighborFinset z).card :=
        Finset.card_pos.mpr ⟨p, Finset.mem_sdiff.mpr ⟨hpZerase, hpQ⟩⟩
      omega
    have hdiff_eq : Z.erase z \ H.neighborFinset z = {p} := by
      have hsub : ({p} : Finset W) ⊆ Z.erase z \ H.neighborFinset z := by
        intro x hx
        rw [Finset.mem_singleton.mp hx]
        exact Finset.mem_sdiff.mpr ⟨hpZerase, hpQ⟩
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hdiffcard, Finset.card_singleton])).symm
    -- every other `w ∈ Z \ {z, p}` is adjacent to `z`
    have hz_adj : ∀ w : W, w ∈ Z → w ≠ z → w ≠ p → H.Adj z w := by
      intro w hw hwz hwp
      have hwmem : w ∈ Z.erase z := Finset.mem_erase.mpr ⟨hwz, hw⟩
      by_contra hna
      have hnotQ : w ∉ H.neighborFinset z := fun hQ => hna ((hQmem w).mp hQ)
      have hmem : w ∈ Z.erase z \ H.neighborFinset z := Finset.mem_sdiff.mpr ⟨hwmem, hnotQ⟩
      rw [hdiff_eq, Finset.mem_singleton] at hmem
      exact hwp hmem
    by_cases hreach : ∃ q : W, q ∈ H.neighborFinset z ∧ ∃ u : W, u ∈ N ∧ H.Adj u q
    · -- Subcase 2a: some `q ∈ N(z)` is reachable from `N(a)`
      obtain ⟨q, hqQ, u, huN, huq⟩ := hreach
      have hqZ : q ∈ Z := Finset.mem_of_mem_erase (hNz_sub hqQ)
      have hqz : q ≠ z := (Finset.mem_erase.mp (hNz_sub hqQ)).1
      have hzq : H.Adj z q := (hQmem q).mp hqQ
      have hau : H.Adj a u := (hNmem u).mp huN
      by_cases hpq : H.Adj p q
      · -- 2a(i): `p ~ q`
        let S : Finset W := {a, u, q, z, p}
        have haS : a ∈ S := by simp [S]
        have huS : u ∈ S := by simp [S]
        have hqS : q ∈ S := by simp [S]
        have hzS : z ∈ S := by simp [S]
        have hpS : p ∈ S := by simp [S]
        have hreach_u : ReachIn H S u a := rIn_step H S huS haS hau.symm
        have hreach_q : ReachIn H S q a :=
          rIn_trans H S (rIn_step H S hqS huS huq.symm) hreach_u
        have hreach_z : ReachIn H S z a :=
          rIn_trans H S (rIn_step H S hzS hqS hzq) hreach_q
        have hreach_p : ReachIn H S p a :=
          rIn_trans H S (rIn_step H S hpS hqS hpq) hreach_q
        have hcardS : S.card ≤ 5 := by
          have h1 : S.card ≤ ({u, q, z, p} : Finset W).card + 1 := by
            simpa [S] using Finset.card_insert_le a ({u, q, z, p} : Finset W)
          have h2 : ({u, q, z, p} : Finset W).card ≤ ({q, z, p} : Finset W).card + 1 :=
            Finset.card_insert_le u ({q, z, p} : Finset W)
          have h3 : ({q, z, p} : Finset W).card ≤ ({z, p} : Finset W).card + 1 :=
            Finset.card_insert_le q ({z, p} : Finset W)
          have h4 : ({z, p} : Finset W).card ≤ ({p} : Finset W).card + 1 :=
            Finset.card_insert_le z ({p} : Finset W)
          have h5 : ({p} : Finset W).card = 1 := Finset.card_singleton p
          omega
        refine ⟨S, hcardS, haS, ?_, ?_⟩
        · intro x hx
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · exact rIn_refl H S haS
          · exact hreach_u
          · exact hreach_q
          · exact hreach_z
          · exact hreach_p
        · intro x
          by_cases hxa : x = a
          · exact Or.inl (by rw [hxa]; exact haS)
          · by_cases hadj : H.Adj a x
            · exact Or.inr ⟨a, haS, hadj.symm⟩
            · have hxZ : x ∈ Z := (hZmem x).mpr ⟨hxa, hadj⟩
              by_cases hxz : x = z
              · exact Or.inl (by rw [hxz]; exact hzS)
              · by_cases hxp : x = p
                · exact Or.inl (by rw [hxp]; exact hpS)
                · by_cases hxq : x = q
                  · exact Or.inl (by rw [hxq]; exact hqS)
                  · exact Or.inr ⟨z, hzS, (hz_adj x hxZ hxz hxp).symm⟩
      · by_cases hpu : H.Adj p u
        · -- 2a(ii): `p ~ u`
          let S : Finset W := {a, u, q, z, p}
          have haS : a ∈ S := by simp [S]
          have huS : u ∈ S := by simp [S]
          have hqS : q ∈ S := by simp [S]
          have hzS : z ∈ S := by simp [S]
          have hpS : p ∈ S := by simp [S]
          have hreach_u : ReachIn H S u a := rIn_step H S huS haS hau.symm
          have hreach_q : ReachIn H S q a :=
            rIn_trans H S (rIn_step H S hqS huS huq.symm) hreach_u
          have hreach_z : ReachIn H S z a :=
            rIn_trans H S (rIn_step H S hzS hqS hzq) hreach_q
          have hreach_p : ReachIn H S p a :=
            rIn_trans H S (rIn_step H S hpS huS hpu) hreach_u
          have hcardS : S.card ≤ 5 := by
            have h1 : S.card ≤ ({u, q, z, p} : Finset W).card + 1 := by
              simpa [S] using Finset.card_insert_le a ({u, q, z, p} : Finset W)
            have h2 : ({u, q, z, p} : Finset W).card ≤ ({q, z, p} : Finset W).card + 1 :=
              Finset.card_insert_le u ({q, z, p} : Finset W)
            have h3 : ({q, z, p} : Finset W).card ≤ ({z, p} : Finset W).card + 1 :=
              Finset.card_insert_le q ({z, p} : Finset W)
            have h4 : ({z, p} : Finset W).card ≤ ({p} : Finset W).card + 1 :=
              Finset.card_insert_le z ({p} : Finset W)
            have h5 : ({p} : Finset W).card = 1 := Finset.card_singleton p
            omega
          refine ⟨S, hcardS, haS, ?_, ?_⟩
          · intro x hx
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl
            · exact rIn_refl H S haS
            · exact hreach_u
            · exact hreach_q
            · exact hreach_z
            · exact hreach_p
          · intro x
            by_cases hxa : x = a
            · exact Or.inl (by rw [hxa]; exact haS)
            · by_cases hadj : H.Adj a x
              · exact Or.inr ⟨a, haS, hadj.symm⟩
              · have hxZ : x ∈ Z := (hZmem x).mpr ⟨hxa, hadj⟩
                by_cases hxz : x = z
                · exact Or.inl (by rw [hxz]; exact hzS)
                · by_cases hxp : x = p
                  · exact Or.inl (by rw [hxp]; exact hpS)
                  · by_cases hxq : x = q
                    · exact Or.inl (by rw [hxq]; exact hqS)
                    · exact Or.inr ⟨z, hzS, (hz_adj x hxZ hxz hxp).symm⟩
        · -- 2a(iii): `p` has a neighbour `w` in `(Q \ {q}) ∪ (N \ {u})`
          have hpdeg : 3 ≤ (H.neighborFinset p).card := by
            rw [H.card_neighborFinset_eq_degree]; exact hmin p
          have hne : (H.neighborFinset p).Nonempty := by
            rw [← Finset.card_pos]; omega
          obtain ⟨w, hw⟩ := hne
          have hpw : H.Adj p w := (H.mem_neighborFinset p w).mp hw
          have hwdich : (w ∈ N ∧ w ≠ u) ∨ (w ∈ H.neighborFinset z ∧ w ≠ q) := by
            by_cases hwN : w ∈ N
            · left
              refine ⟨hwN, ?_⟩
              intro hwu
              rw [hwu] at hpw
              exact hpu hpw
            · right
              have hwa : w ≠ a := by
                intro h
                rw [h] at hpw
                exact (hZmem p).mp hpZ |>.2 hpw.symm
              have hnaw : ¬ H.Adj a w := fun haw => hwN ((hNmem w).mpr haw)
              have hwZ : w ∈ Z := (hZmem w).mpr ⟨hwa, hnaw⟩
              have hwz : w ≠ z := by
                intro h
                rw [h] at hpw
                exact hpnz hpw.symm
              have hwp : w ≠ p := by
                intro h
                rw [h] at hpw
                exact H.loopless.irrefl p hpw
              have hwQ : w ∈ H.neighborFinset z := by
                by_contra hnotQ
                have hmem : w ∈ Z.erase z \ H.neighborFinset z :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwz, hwZ⟩, hnotQ⟩
                rw [hdiff_eq, Finset.mem_singleton] at hmem
                exact hwp hmem
              refine ⟨hwQ, ?_⟩
              intro hwq
              rw [hwq] at hpw
              exact hpq hpw
          rcases hwdich with ⟨hwN, hwu⟩ | ⟨hwQ, hwq⟩
          · -- 2a(iii-N): `S = {a, u, w, z, q}`
            have haw : H.Adj a w := (hNmem w).mp hwN
            let S : Finset W := {a, u, w, z, q}
            have haS : a ∈ S := by simp [S]
            have huS : u ∈ S := by simp [S]
            have hwS : w ∈ S := by simp [S]
            have hzS : z ∈ S := by simp [S]
            have hqS : q ∈ S := by simp [S]
            have hreach_u : ReachIn H S u a := rIn_step H S huS haS hau.symm
            have hreach_w : ReachIn H S w a := rIn_step H S hwS haS haw.symm
            have hreach_q : ReachIn H S q a :=
              rIn_trans H S (rIn_step H S hqS huS huq.symm) hreach_u
            have hreach_z : ReachIn H S z a :=
              rIn_trans H S (rIn_step H S hzS hqS hzq) hreach_q
            have hcardS : S.card ≤ 5 := by
              have h1 : S.card ≤ ({u, w, z, q} : Finset W).card + 1 := by
                simpa [S] using Finset.card_insert_le a ({u, w, z, q} : Finset W)
              have h2 : ({u, w, z, q} : Finset W).card ≤ ({w, z, q} : Finset W).card + 1 :=
                Finset.card_insert_le u ({w, z, q} : Finset W)
              have h3 : ({w, z, q} : Finset W).card ≤ ({z, q} : Finset W).card + 1 :=
                Finset.card_insert_le w ({z, q} : Finset W)
              have h4 : ({z, q} : Finset W).card ≤ ({q} : Finset W).card + 1 :=
                Finset.card_insert_le z ({q} : Finset W)
              have h5 : ({q} : Finset W).card = 1 := Finset.card_singleton q
              omega
            refine ⟨S, hcardS, haS, ?_, ?_⟩
            · intro x hx
              simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl
              · exact rIn_refl H S haS
              · exact hreach_u
              · exact hreach_w
              · exact hreach_z
              · exact hreach_q
            · intro x
              by_cases hxa : x = a
              · exact Or.inl (by rw [hxa]; exact haS)
              · by_cases hadj : H.Adj a x
                · exact Or.inr ⟨a, haS, hadj.symm⟩
                · have hxZ : x ∈ Z := (hZmem x).mpr ⟨hxa, hadj⟩
                  by_cases hxz : x = z
                  · exact Or.inl (by rw [hxz]; exact hzS)
                  · by_cases hxp : x = p
                    · rw [hxp]
                      exact Or.inr ⟨w, hwS, hpw⟩
                    · by_cases hxq : x = q
                      · exact Or.inl (by rw [hxq]; exact hqS)
                      · exact Or.inr ⟨z, hzS, (hz_adj x hxZ hxz hxp).symm⟩
          · -- 2a(iii-Q): `S = {a, u, z, q, w}`
            have hzw : H.Adj w z := ((hQmem w).mp hwQ).symm
            let S : Finset W := {a, u, z, q, w}
            have haS : a ∈ S := by simp [S]
            have huS : u ∈ S := by simp [S]
            have hzS : z ∈ S := by simp [S]
            have hqS : q ∈ S := by simp [S]
            have hwS : w ∈ S := by simp [S]
            have hreach_u : ReachIn H S u a := rIn_step H S huS haS hau.symm
            have hreach_q : ReachIn H S q a :=
              rIn_trans H S (rIn_step H S hqS huS huq.symm) hreach_u
            have hreach_z : ReachIn H S z a :=
              rIn_trans H S (rIn_step H S hzS hqS hzq) hreach_q
            have hreach_w : ReachIn H S w a :=
              rIn_trans H S (rIn_step H S hwS hzS hzw) hreach_z
            have hcardS : S.card ≤ 5 := by
              have h1 : S.card ≤ ({u, z, q, w} : Finset W).card + 1 := by
                simpa [S] using Finset.card_insert_le a ({u, z, q, w} : Finset W)
              have h2 : ({u, z, q, w} : Finset W).card ≤ ({z, q, w} : Finset W).card + 1 :=
                Finset.card_insert_le u ({z, q, w} : Finset W)
              have h3 : ({z, q, w} : Finset W).card ≤ ({q, w} : Finset W).card + 1 :=
                Finset.card_insert_le z ({q, w} : Finset W)
              have h4 : ({q, w} : Finset W).card ≤ ({w} : Finset W).card + 1 :=
                Finset.card_insert_le q ({w} : Finset W)
              have h5 : ({w} : Finset W).card = 1 := Finset.card_singleton w
              omega
            refine ⟨S, hcardS, haS, ?_, ?_⟩
            · intro x hx
              simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl
              · exact rIn_refl H S haS
              · exact hreach_u
              · exact hreach_z
              · exact hreach_q
              · exact hreach_w
            · intro x
              by_cases hxa : x = a
              · exact Or.inl (by rw [hxa]; exact haS)
              · by_cases hadj : H.Adj a x
                · exact Or.inr ⟨a, haS, hadj.symm⟩
                · have hxZ : x ∈ Z := (hZmem x).mpr ⟨hxa, hadj⟩
                  by_cases hxz : x = z
                  · exact Or.inl (by rw [hxz]; exact hzS)
                  · by_cases hxp : x = p
                    · rw [hxp]
                      exact Or.inr ⟨w, hwS, hpw⟩
                    · by_cases hxq : x = q
                      · exact Or.inl (by rw [hxq]; exact hqS)
                      · exact Or.inr ⟨z, hzS, (hz_adj x hxZ hxz hxp).symm⟩
    · -- Subcase 2b: no `q ∈ N(z)` is reachable from `N(a)`
      push Not at hreach
      have hp_reach : ∃ u : W, u ∈ N ∧ H.Adj p u := by
        obtain ⟨u, huN, v, hvZ, huv⟩ := hcross
        have hvz : v ≠ z := by
          intro h
          rw [h] at huv
          exact hnc u ((hNmem u).mp huN) huv.symm
        have hvp : v = p := by
          by_contra hvp
          have hvQ : v ∈ H.neighborFinset z := by
            by_contra hnotQ
            have hmem : v ∈ Z.erase z \ H.neighborFinset z :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, hvZ⟩, hnotQ⟩
            rw [hdiff_eq, Finset.mem_singleton] at hmem
            exact hvp hmem
          exact hreach v hvQ u huN huv
        rw [hvp] at huv
        exact ⟨u, huN, huv.symm⟩
      obtain ⟨u, huN, hpu⟩ := hp_reach
      have hau : H.Adj a u := (hNmem u).mp huN
      have hpq0 : ∃ q0 : W, q0 ∈ H.neighborFinset z ∧ H.Adj p q0 := by
        by_contra hc
        push Not at hc
        let D : Finset W := insert z (H.neighborFinset z)
        have hDne : D.Nonempty := ⟨z, Finset.mem_insert_self z _⟩
        have haD : a ∉ D := by
          simp only [D, Finset.mem_insert, hQmem]
          rintro (h | h)
          · exact hza h.symm
          · exact hnadj h.symm
        have hclosed : ∀ d ∈ D, ∀ w : W, H.Adj d w → w ∈ D := by
          intro d hd w hdw
          rcases Finset.mem_insert.mp hd with hdz | hdQ
          · -- `d = z`
            rw [hdz] at hdw
            have hwQ : w ∈ H.neighborFinset z := (hQmem w).mpr hdw
            have hwZe : w ∈ Z.erase z := hNz_sub hwQ
            have hwZ : w ∈ Z := Finset.mem_of_mem_erase hwZe
            by_cases hwp : w = p
            · exfalso; rw [hwp] at hdw; exact hpnz hdw
            · refine Finset.mem_insert_of_mem ?_
              by_contra hnotQ
              have hmem : w ∈ Z.erase z \ H.neighborFinset z :=
                Finset.mem_sdiff.mpr ⟨hwZe, hnotQ⟩
              rw [hdiff_eq, Finset.mem_singleton] at hmem
              exact hwp hmem
          · -- `d ∈ Q`: its neighbours lie in `Z`
            have hdZ : d ∈ Z := Finset.mem_of_mem_erase (hNz_sub hdQ)
            have hwa : w ≠ a := by
              intro h
              rw [h] at hdw
              exact (hZmem d).mp hdZ |>.2 hdw.symm
            have hnaw : ¬ H.Adj a w := by
              intro haw
              exact hreach d hdQ w ((hNmem w).mpr haw) hdw.symm
            have hwZ : w ∈ Z := (hZmem w).mpr ⟨hwa, hnaw⟩
            by_cases hwz : w = z
            · rw [hwz]; exact Finset.mem_insert_self z _
            · by_cases hwp : w = p
              · exfalso; rw [hwp] at hdw; exact hc d hdQ hdw.symm
              · by_cases hwq0 : w ∈ H.neighborFinset z
                · exact Finset.mem_insert_of_mem hwq0
                · exfalso
                  have hmem : w ∈ Z.erase z \ H.neighborFinset z :=
                    Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwz, hwZ⟩, hwq0⟩
                  rw [hdiff_eq, Finset.mem_singleton] at hmem
                  exact hwp hmem
        obtain ⟨d, hdD, w, hwD, hdw⟩ := exists_cross H hconn D hDne ⟨a, haD⟩
        exact hwD (hclosed d hdD w hdw)
      obtain ⟨q0, hq0Q, hpq0⟩ := hpq0
      have hzq0 : H.Adj z q0 := (hQmem q0).mp hq0Q
      let S : Finset W := {a, u, p, q0, z}
      have haS : a ∈ S := by simp [S]
      have huS : u ∈ S := by simp [S]
      have hpS : p ∈ S := by simp [S]
      have hq0S : q0 ∈ S := by simp [S]
      have hzS : z ∈ S := by simp [S]
      have hreach_u : ReachIn H S u a := rIn_step H S huS haS hau.symm
      have hreach_p : ReachIn H S p a :=
        rIn_trans H S (rIn_step H S hpS huS hpu) hreach_u
      have hreach_q0 : ReachIn H S q0 a :=
        rIn_trans H S (rIn_step H S hq0S hpS hpq0.symm) hreach_p
      have hreach_z : ReachIn H S z a :=
        rIn_trans H S (rIn_step H S hzS hq0S hzq0) hreach_q0
      have hcardS : S.card ≤ 5 := by
        have h1 : S.card ≤ ({u, p, q0, z} : Finset W).card + 1 := by
          simpa [S] using Finset.card_insert_le a ({u, p, q0, z} : Finset W)
        have h2 : ({u, p, q0, z} : Finset W).card ≤ ({p, q0, z} : Finset W).card + 1 :=
          Finset.card_insert_le u ({p, q0, z} : Finset W)
        have h3 : ({p, q0, z} : Finset W).card ≤ ({q0, z} : Finset W).card + 1 :=
          Finset.card_insert_le p ({q0, z} : Finset W)
        have h4 : ({q0, z} : Finset W).card ≤ ({z} : Finset W).card + 1 :=
          Finset.card_insert_le q0 ({z} : Finset W)
        have h5 : ({z} : Finset W).card = 1 := Finset.card_singleton z
        omega
      refine ⟨S, hcardS, haS, ?_, ?_⟩
      · intro x hx
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact rIn_refl H S haS
        · exact hreach_u
        · exact hreach_p
        · exact hreach_q0
        · exact hreach_z
      · intro x
        by_cases hxa : x = a
        · exact Or.inl (by rw [hxa]; exact haS)
        · by_cases hadj : H.Adj a x
          · exact Or.inr ⟨a, haS, hadj.symm⟩
          · have hxZ : x ∈ Z := (hZmem x).mpr ⟨hxa, hadj⟩
            by_cases hxz : x = z
            · exact Or.inl (by rw [hxz]; exact hzS)
            · by_cases hxp : x = p
              · exact Or.inl (by rw [hxp]; exact hpS)
              · by_cases hxq0 : x = q0
                · exact Or.inl (by rw [hxq0]; exact hq0S)
                · exact Or.inr ⟨z, hzS, (hz_adj x hxZ hxz hxp).symm⟩

/-! ### Assembling the degree-`4`, degree-`5` cases and the remaining gap -/

/-- Every degree-`4` vertex of a connected `10`-vertex graph with `δ ≥ 3` lies in a
connected dominating set of size `≤ 5`. -/
theorem K10CDS_deg4 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 10) (hconn : H.Connected)
    (hmin : ∀ x, 3 ≤ H.degree x) (a : W)
    (hdeg : H.degree a = 4) :
    ∃ S : Finset W, S.card ≤ 5 ∧ a ∈ S ∧
      (∀ x ∈ S, ReachIn H S x a) ∧
      (∀ x : W, x ∈ S ∨ ∃ d ∈ S, H.Adj x d) := by
  by_cases h : ∃ z : W, z ≠ a ∧ ¬ H.Adj a z ∧ ∀ y : W, H.Adj a y → ¬ H.Adj z y
  · obtain ⟨z, hza, hna, hnc⟩ := h
    exact K10CDS_far_deg4 H hcard hconn hmin a z hza hna hnc hdeg
  · push Not at h
    exact K10CDS_dom2 H hcard hmin a (fun x => by
      by_cases hxa : x = a
      · exact Or.inl hxa
      · by_cases hadj : H.Adj a x
        · exact Or.inr (Or.inl hadj)
        · obtain ⟨y, hy1, hy2⟩ := h x hxa hadj
          exact Or.inr (Or.inr ⟨y, hy1, hy2⟩))

/-- Every degree-`5` vertex of a connected `10`-vertex graph with `δ ≥ 3` lies in a
connected dominating set of size `≤ 5`. -/
theorem K10CDS_deg5 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 10) (hconn : H.Connected)
    (hmin : ∀ x, 3 ≤ H.degree x) (a : W)
    (hdeg : H.degree a = 5) :
    ∃ S : Finset W, S.card ≤ 5 ∧ a ∈ S ∧
      (∀ x ∈ S, ReachIn H S x a) ∧
      (∀ x : W, x ∈ S ∨ ∃ d ∈ S, H.Adj x d) := by
  by_cases h : ∃ z : W, z ≠ a ∧ ¬ H.Adj a z ∧ ∀ y : W, H.Adj a y → ¬ H.Adj z y
  · obtain ⟨z, hza, hna, hnc⟩ := h
    exact K10CDS_far_deg5_complete H hcard hconn hmin a z hza hna hnc hdeg
  · push Not at h
    exact K10CDS_dom2 H hcard hmin a (fun x => by
      by_cases hxa : x = a
      · exact Or.inl hxa
      · by_cases hadj : H.Adj a x
        · exact Or.inr (Or.inl hadj)
        · obtain ⟨y, hy1, hy2⟩ := h x hxa hadj
          exact Or.inr (Or.inr ⟨y, hy1, hy2⟩))

/-- Every vertex of degree `≥ 6` of a connected `10`-vertex graph with `δ ≥ 3` lies in a
connected dominating set of size `≤ 5` (there is no far vertex). -/
theorem K10CDS_deg_ge6 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 10)
    (hmin : ∀ x, 3 ≤ H.degree x) (a : W)
    (hdeg : 6 ≤ H.degree a) :
    ∃ S : Finset W, S.card ≤ 5 ∧ a ∈ S ∧
      (∀ x ∈ S, ReachIn H S x a) ∧
      (∀ x : W, x ∈ S ∨ ∃ d ∈ S, H.Adj x d) := by
  refine K10CDS_dom2 H hcard hmin a (fun x => ?_)
  by_cases hxa : x = a
  · exact Or.inl hxa
  · by_cases hadj : H.Adj a x
    · exact Or.inr (Or.inl hadj)
    · by_cases hc : ∃ y : W, H.Adj a y ∧ H.Adj x y
      · exact Or.inr (Or.inr hc)
      · exfalso
        push Not at hc
        classical
        let N : Finset W := Finset.univ.filter (fun y : W => H.Adj a y)
        have hNmem : ∀ y : W, y ∈ N ↔ H.Adj a y := by
          intro y; simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
        have haN : a ∉ N := by rw [hNmem]; exact H.loopless.irrefl a
        have hNcard : N.card = H.degree a := by
          have hNeq : N = H.neighborFinset a := by
            ext y; rw [hNmem y]
            exact (by rw [H.mem_neighborFinset] : y ∈ H.neighborFinset a ↔ H.Adj a y).symm
          rw [hNeq, H.card_neighborFinset_eq_degree]
        let A' : Finset W := insert a N
        have hAcard : A'.card = H.degree a + 1 := by
          rw [Finset.card_insert_of_notMem haN, hNcard]
        let Z : Finset W := Finset.univ \ A'
        have hunion : A' ∪ Z = Finset.univ := by
          have hh := Finset.union_sdiff_of_subset (s := A') (t := Finset.univ)
            (Finset.subset_univ _)
          simpa [Z] using hh
        have hdisj : Disjoint A' Z := by
          rw [Finset.disjoint_left]
          intro y hy hyz
          exact (Finset.mem_sdiff.mp hyz).2 hy
        have hcount : A'.card + Z.card = 10 := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hcard]
        have hxZ : x ∈ Z := by
          simp only [Z, A', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            hNmem, not_or]
          exact ⟨hxa, hadj⟩
        have hsub : H.neighborFinset x ⊆ Z.erase x := by
          intro y hy
          have hxy : H.Adj x y := (H.mem_neighborFinset x y).mp hy
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · intro hyx; rw [hyx] at hxy; exact H.loopless.irrefl x hxy
          · simp only [Z, A', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
              hNmem, not_or]
            exact ⟨fun hya => hadj (by rw [hya] at hxy; exact hxy.symm),
              fun hay => hc y hay hxy⟩
        have hle : (H.neighborFinset x).card ≤ (Z.erase x).card := Finset.card_le_card hsub
        have hZerase : (Z.erase x).card = Z.card - 1 := Finset.card_erase_of_mem hxZ
        have hcardx : (H.neighborFinset x).card = H.degree x := H.card_neighborFinset_eq_degree x
        have hminx := hmin x
        omega

/-- The **remaining gap**: the far case of `K10CDS` for `deg a = 3` (`|N(a)| = 3`,
`|Z| = 6`).  This is the only missing ingredient for `K10CDS_proved`. -/
def K10CDS_far_deg3.{w} : Prop :=
  ∀ {W : Type w} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 10) (hconn : H.Connected)
    (hmin : ∀ x, 3 ≤ H.degree x) (a z : W),
    z ≠ a → ¬ H.Adj a z → (∀ y : W, H.Adj a y → ¬ H.Adj z y) → H.degree a = 3 →
    ∃ S : Finset W, S.card ≤ 5 ∧ a ∈ S ∧
      (∀ x ∈ S, ReachIn H S x a) ∧ (∀ x : W, x ∈ S ∨ ∃ d ∈ S, H.Adj x d)

/-- Every degree-`3` vertex lies in a connected dominating set of size `≤ 5`, **assuming
the far `deg a = 3` case** `h3 : K10CDS_far_deg3`. -/
theorem K10CDS_deg3.{w} (h3 : K10CDS_far_deg3.{w}) :
    ∀ {W : Type w} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (hcard : Fintype.card W = 10) (hconn : H.Connected)
      (hmin : ∀ x, 3 ≤ H.degree x) (a : W), H.degree a = 3 →
      ∃ S : Finset W, S.card ≤ 5 ∧ a ∈ S ∧
        (∀ x ∈ S, ReachIn H S x a) ∧ (∀ x : W, x ∈ S ∨ ∃ d ∈ S, H.Adj x d) := by
  intro W _ _ H _ hcard hconn hmin a hdeg
  by_cases h : ∃ z : W, z ≠ a ∧ ¬ H.Adj a z ∧ ∀ y : W, H.Adj a y → ¬ H.Adj z y
  · obtain ⟨z, hza, hna, hnc⟩ := h
    exact h3 H hcard hconn hmin a z hza hna hnc hdeg
  · push Not at h
    exact K10CDS_dom2 H hcard hmin a (fun x => by
      by_cases hxa : x = a
      · exact Or.inl hxa
      · by_cases hadj : H.Adj a x
        · exact Or.inr (Or.inl hadj)
        · obtain ⟨y, hy1, hy2⟩ := h x hxa hadj
          exact Or.inr (Or.inr ⟨y, hy1, hy2⟩))

/-- **`K10CDS` follows from the far `deg a = 3` case** (degrees `4, 5, ≥ 6` are already
proved). -/
theorem K10CDS_proved_of_deg3.{w} (h3 : K10CDS_far_deg3.{w}) : K10CDS.{w} := by
  intro W _ _ H _ hcard hconn hmin a
  by_cases h3a : H.degree a = 3
  · exact K10CDS_deg3 h3 H hcard hconn hmin a h3a
  · by_cases h4a : H.degree a = 4
    · exact K10CDS_deg4 H hcard hconn hmin a h4a
    · by_cases h5a : H.degree a = 5
      · exact K10CDS_deg5 H hcard hconn hmin a h5a
      · exact K10CDS_deg_ge6 H hcard hmin a (by have := hmin a; omega)

/-- **`K10Kernel` follows from the far `deg a = 3` case** (via `K10Kernel_of_CDS`). -/
theorem K10Kernel_proved_of_deg3.{w} (h3 : K10CDS_far_deg3.{w}) : K10Kernel.{w} :=
  K10Kernel_of_CDS (K10CDS_proved_of_deg3 h3)

#print axioms WOWII190.K10CDS_deg4
#print axioms WOWII190.K10CDS_deg5
#print axioms WOWII190.K10CDS_deg_ge6
#print axioms WOWII190.K10CDS_proved_of_deg3
#print axioms WOWII190.K10Kernel_proved_of_deg3

#print axioms WOWII190.far_walk
#print axioms WOWII190.K10CDS_far_deg5_complete
#print axioms WOWII190.K10CDS_far_deg4

end WOWII190
