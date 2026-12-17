import WOWII190.R38_S4_K1_Core
import WOWII190.R38_S4_FiberDelta
import WOWII190.DelZ_S4_11to16_NonTough
import WOWII190.DelZ_OneTough_K1

/-!
# `R38_S4_K1_H6.lean` — the 6-vertex Hamiltonian-path lemma behind the `(4, 6)` cell

Pure `6`-vertex combinatorics (no `delZ`, no fibre structure):

`hamPath6_of_three`: let `Y` be a `6`-element set on which every vertex has `≥ 3` internal
neighbours, and let `Z, U ⊆ Y` be nonempty, disjoint, with `{v : int v = 3} ⊆ Z ∪ U`.
Then there are `z ∈ Z`, `u ∈ U` and a Hamiltonian path of `G` from `z` to `u` inside `Y`.

This is exactly the hypothesis `hW` that `R38_S4_K1_NotUZ4.lean` had to assume for the
`(4, 6)` cell (`n = 12`).  Ore's Hamiltonian-connectedness threshold `|Y| + 1 = 7 ≤
int a + int b` can fail when `int a = int b = 3`, and the lemma closes precisely that gap.

Proof outline:

* `path5_deg` (5-vertex core, 9-leaf case tree on the edges): a `5`-set `Y'` split into a
  `3`-set `A` (internal degrees `≥ 2`) and a `2`-set `Y' \ A` (internal degrees `≥ 3`), and
  `v0 ∈ A`, admits a Hamiltonian path of `Y'` from `v0` to another vertex of `A`;
  hence `adj_path_of_deg3`: an adjacent pair with a degree-`3` endpoint has a Hamiltonian
  path inside `Y`;
* `nonadj_path_of_deg3`: a non-adjacent pair `a, b` with `int a = int b = 3` has a
  Hamiltonian path unless `Y` is `K₃,₃` (`K33ish`);
* `hamPath6_of_three`: if `Y` has no non-adjacent `3-3` pair then `hamPath_in_finset_of_ore`
  applies; otherwise one of the two lemmas above supplies a cross pair, and if neither
  applies the configuration is forced to be `K₃,₃`, contradiction.

0 sorry, no custom axioms, no `native_decide`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### List-to-`PathVec` and degree-forcing helpers -/

private lemma pathVec_of_list_h6 (G : SimpleGraph V) (L : List V) (hpos : 0 < L.length)
    (hnodup : L.Nodup) (hchain : L.IsChain G.Adj) :
    ∃ P : PathVec G (L.length - 1),
      P.f 0 = L[0] ∧
      P.f (Fin.last (L.length - 1)) = L[L.length - 1] ∧
      ∀ i, P.f i ∈ L := by
  refine ⟨⟨fun i => L[i.1]'(by omega), ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i j hij
    have h := (List.Nodup.getElem_inj_iff hnodup).mp hij
    exact Fin.ext h
  · intro t
    exact List.isChain_iff_getElem.mp hchain t.1 (by omega)
  · rfl
  · simp [Fin.last]
  · intro i; exact List.getElem_mem (by omega)

private lemma path5_mk {G : SimpleGraph V} {S : Finset V} {a b c d e : V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e)
    (d1 : a ≠ b) (d2 : a ≠ c) (d3 : a ≠ d) (d4 : a ≠ e)
    (d5 : b ≠ c) (d6 : b ≠ d) (d7 : b ≠ e)
    (d8 : c ≠ d) (d9 : c ≠ e) (d10 : d ≠ e) :
    ∃ P : PathVec G 4, P.f 0 = a ∧ P.f (Fin.last 4) = e ∧ ∀ i, P.f i ∈ S := by
  have hnod : ([a, b, c, d, e] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    tauto
  have hchain : ([a, b, c, d, e] : List V).IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i h
    have hi : i < 4 := by simp at h; omega
    interval_cases i <;> simp [h1, h2, h3, h4]
  obtain ⟨P, hP0, hPl, hPm⟩ := pathVec_of_list_h6 G [a, b, c, d, e] (by simp) hnod hchain
  refine ⟨P, hP0, hPl, fun i => ?_⟩
  have h := hPm i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · rw [h]; exact ha
  · rw [h]; exact hb
  · rw [h]; exact hc
  · rw [h]; exact hd
  · rw [h]; exact he

private lemma path6_mk {G : SimpleGraph V} {S : Finset V} {a b c d e f : V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S) (hf : f ∈ S)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e)
    (h5 : G.Adj e f)
    (d1 : a ≠ b) (d2 : a ≠ c) (d3 : a ≠ d) (d4 : a ≠ e) (d5 : a ≠ f)
    (d6 : b ≠ c) (d7 : b ≠ d) (d8 : b ≠ e) (d9 : b ≠ f)
    (d10 : c ≠ d) (d11 : c ≠ e) (d12 : c ≠ f)
    (d13 : d ≠ e) (d14 : d ≠ f) (d15 : e ≠ f) :
    ∃ P : PathVec G 5, P.f 0 = a ∧ P.f (Fin.last 5) = f ∧ ∀ i, P.f i ∈ S := by
  have hnod : ([a, b, c, d, e, f] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    tauto
  have hchain : ([a, b, c, d, e, f] : List V).IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i h
    have hi : i < 5 := by simp at h; omega
    interval_cases i <;> simp [h1, h2, h3, h4, h5]
  obtain ⟨P, hP0, hPl, hPm⟩ := pathVec_of_list_h6 G [a, b, c, d, e, f] (by simp) hnod hchain
  refine ⟨P, hP0, hPl, fun i => ?_⟩
  have h := hPm i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h
  · rw [h]; exact ha
  · rw [h]; exact hb
  · rw [h]; exact hc
  · rw [h]; exact hd
  · rw [h]; exact he
  · rw [h]; exact hf

/-- Counting: if `w ∈ Y` has `≥ n - 1` internal neighbours, `E ⊆ Y` is a set of
non-neighbours of `w` with `w ∉ E`, then `w` is adjacent to every `z ∈ Y \ ({w} ∪ E)`. -/
private lemma adj_force {G : SimpleGraph V} [DecidableRel G.Adj] {Y : Finset V} {n : ℕ}
    (hY : Y.card = n)
    {w : V} (hw : w ∈ Y) (E : Finset V) (hEsub : E ⊆ Y) (hEw : w ∉ E)
    (hE : ∀ e ∈ E, ¬ G.Adj w e)
    (hdeg : n - 1 ≤ E.card + (G.neighborFinset w ∩ Y).card) :
    ∀ z ∈ Y, z ≠ w → z ∉ E → G.Adj w z := by
  intro z hz hzw hzE
  by_contra hcon
  have hTsub : insert w (insert z E) ⊆ Y := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | ht'
    · exact hw
    · exact hz
    · exact hEsub ht'
  have hwz : w ≠ z := fun h => hzw h.symm
  have hTcard : (insert w (insert z E)).card = E.card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hEw, hwz]), Finset.card_insert_of_notMem hzE]
  have hTle : E.card + 2 ≤ n := by
    have := Finset.card_le_card hTsub; omega
  have hF : (Y \ insert w (insert z E)).card = n - (E.card + 2) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTsub, hY, hTcard]
  have hsub : G.neighborFinset w ∩ Y ⊆ Y \ insert w (insert z E) := by
    intro t ht
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
    obtain ⟨htN, htY⟩ := ht
    have hadj : G.Adj w t := (G.mem_neighborFinset w t).mp htN
    refine ⟨htY, ?_⟩
    rintro (htw | htz | htE)
    · exact G.loopless.irrefl w (htw ▸ hadj)
    · exact hcon (htz ▸ hadj)
    · exact hE t htE hadj
  have h1 := Finset.card_le_card hsub
  rw [hF] at h1
  omega

private lemma force5_1 {G : SimpleGraph V} [DecidableRel G.Adj] {Y' : Finset V} (hY5 : Y'.card = 5)
    {w a : V} (hw : w ∈ Y') (ha : a ∈ Y') (hwa : w ≠ a)
    (hna : ¬ G.Adj w a) (hdeg : 3 ≤ (G.neighborFinset w ∩ Y').card) :
    ∀ z ∈ Y', z ≠ w → z ≠ a → G.Adj w z := by
  intro z hz hzw hza
  refine adj_force (n := 5) hY5 hw {a} (by simpa using ha) (by simpa using hwa) ?_
    (by simp only [Finset.card_singleton]; omega) z hz hzw (by simpa using hza)
  intro e he
  simp only [Finset.mem_singleton] at he
  rw [he]; exact hna

private lemma force5_2 {G : SimpleGraph V} [DecidableRel G.Adj] {Y' : Finset V} (hY5 : Y'.card = 5)
    {w a b : V} (hw : w ∈ Y') (ha : a ∈ Y') (hb : b ∈ Y')
    (hab : a ≠ b) (hwa : w ≠ a) (hwb : w ≠ b)
    (hna : ¬ G.Adj w a) (hnb : ¬ G.Adj w b)
    (hdeg : 2 ≤ (G.neighborFinset w ∩ Y').card) :
    ∀ z ∈ Y', z ≠ w → z ≠ a → z ≠ b → G.Adj w z := by
  intro z hz hzw hza hzb
  refine adj_force (n := 5) hY5 hw {a, b}
    (by intro e he; rw [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact ha
        · exact hb) (by simp [hwa, hwb]) ?_
    (by rw [Finset.card_pair hab]; omega) z hz hzw (by simp [hza, hzb])
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · exact hna
  · exact hnb

private lemma force6_1 {G : SimpleGraph V} [DecidableRel G.Adj] {Y : Finset V} (hY6 : Y.card = 6)
    {w a : V} (hw : w ∈ Y) (ha : a ∈ Y) (hwa : w ≠ a)
    (hna : ¬ G.Adj w a) (hdeg : 4 ≤ (G.neighborFinset w ∩ Y).card) :
    ∀ z ∈ Y, z ≠ w → z ≠ a → G.Adj w z := by
  intro z hz hzw hza
  refine adj_force (n := 6) hY6 hw {a} (by simpa using ha) (by simpa using hwa) ?_
    (by simp only [Finset.card_singleton]; omega) z hz hzw (by simpa using hza)
  intro e he
  simp only [Finset.mem_singleton] at he
  rw [he]; exact hna

private lemma force6_2 {G : SimpleGraph V} [DecidableRel G.Adj] {Y : Finset V} (hY6 : Y.card = 6)
    {w a b : V} (hw : w ∈ Y) (ha : a ∈ Y) (hb : b ∈ Y)
    (hab : a ≠ b) (hwa : w ≠ a) (hwb : w ≠ b)
    (hna : ¬ G.Adj w a) (hnb : ¬ G.Adj w b)
    (hdeg : 3 ≤ (G.neighborFinset w ∩ Y).card) :
    ∀ z ∈ Y, z ≠ w → z ≠ a → z ≠ b → G.Adj w z := by
  intro z hz hzw hza hzb
  refine adj_force (n := 6) hY6 hw {a, b}
    (by intro e he; rw [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact ha
        · exact hb) (by simp [hwa, hwb]) ?_
    (by rw [Finset.card_pair hab]; omega) z hz hzw (by simp [hza, hzb])
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · exact hna
  · exact hnb

private lemma consHead_last_h6 {G : SimpleGraph V} {k : ℕ} (P : PathVec G k) (x : V)
    (hx : ∀ i, P.f i ≠ x) (hadj : G.Adj x (P.f 0)) :
    (P.consHead x hx hadj).f (Fin.last (k + 1)) = P.f (Fin.last k) := by
  have h : (Fin.last (k + 1)).1 ≠ 0 := by simp [Fin.last]
  dsimp only [PathVec.consHead]
  rw [dif_neg h]
  congr 1

/-! ### The `5`-vertex core -/

/-- **`5`-vertex core.**  `Y'` has `5` elements, `A ⊆ Y'` has `3`, the vertices of `A` have
internal degree `≥ 2`, the two vertices of `Y' \ A` have internal degree `≥ 3`.  Then from
any `v0 ∈ A` there is a Hamiltonian path of `Y'` to another vertex of `A`. -/
private lemma path5_deg (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y' : Finset V) (hY5 : Y'.card = 5)
    (A : Finset V) (hA3 : A.card = 3) (hAsub : A ⊆ Y')
    (hdegA : ∀ v ∈ A, 2 ≤ (G.neighborFinset v ∩ Y').card)
    (hdegB : ∀ v ∈ Y', v ∉ A → 3 ≤ (G.neighborFinset v ∩ Y').card)
    (v0 : V) (hv0 : v0 ∈ A) :
    ∃ w ∈ A, w ≠ v0 ∧ ∃ P : PathVec G 4, P.f 0 = v0 ∧ P.f (Fin.last 4) = w ∧
      ∀ i, P.f i ∈ Y' := by
  classical
  have hB2 : (Y' \ A).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAsub, hY5, hA3]
  obtain ⟨p, q, hpq, hBeq⟩ := Finset.card_eq_two.mp hB2
  have hAp2 : (A.erase v0).card = 2 := by
    rw [Finset.card_erase_of_mem hv0, hA3]
  obtain ⟨x, y, hxy, hAerase⟩ := Finset.card_eq_two.mp hAp2
  have hxE : x ∈ A.erase v0 := by rw [hAerase]; simp
  have hyE : y ∈ A.erase v0 := by rw [hAerase]; simp
  have hxA : x ∈ A := Finset.mem_of_mem_erase hxE
  have hyA : y ∈ A := Finset.mem_of_mem_erase hyE
  have hAeq : A = insert v0 ({x, y} : Finset V) := by
    rw [← Finset.insert_erase hv0, hAerase]
  have hpE : p ∈ Y' \ A := by rw [hBeq]; simp
  have hqE : q ∈ Y' \ A := by rw [hBeq]; simp
  have hpY : p ∈ Y' := (Finset.mem_sdiff.mp hpE).1
  have hqY : q ∈ Y' := (Finset.mem_sdiff.mp hqE).1
  have hpA : p ∉ A := (Finset.mem_sdiff.mp hpE).2
  have hqA : q ∉ A := (Finset.mem_sdiff.mp hqE).2
  have hxY : x ∈ Y' := hAsub hxA
  have hyY : y ∈ Y' := hAsub hyA
  have hvY : v0 ∈ Y' := hAsub hv0
  -- distinctness, both orientations
  have dvx : v0 ≠ x := (Finset.mem_erase.mp hxE).1.symm
  have dvy : v0 ≠ y := (Finset.mem_erase.mp hyE).1.symm
  have dvp : v0 ≠ p := fun h => hpA (h ▸ hv0)
  have dvq : v0 ≠ q := fun h => hqA (h ▸ hv0)
  have dxy : x ≠ y := hxy
  have dxp : x ≠ p := fun h => hpA (h ▸ hxA)
  have dxq : x ≠ q := fun h => hqA (h ▸ hxA)
  have dyp : y ≠ p := fun h => hpA (h ▸ hyA)
  have dyq : y ≠ q := fun h => hqA (h ▸ hyA)
  have dpq : p ≠ q := hpq
  have dvxs : x ≠ v0 := dvx.symm
  have dvys : y ≠ v0 := dvy.symm
  have dvps : p ≠ v0 := dvp.symm
  have dvqs : q ≠ v0 := dvq.symm
  have dxys : y ≠ x := dxy.symm
  have dxps : p ≠ x := dxp.symm
  have dxqs : q ≠ x := dxq.symm
  have dyps : p ≠ y := dyp.symm
  have dyqs : q ≠ y := dyq.symm
  have dpqs : q ≠ p := dpq.symm
  have hYeq : Y' = ({v0, x, y, p, q} : Finset V) := by
    ext z
    constructor
    · intro hz
      by_cases hzA : z ∈ A
      · have hmem : z ∈ insert v0 ({x, y} : Finset V) := by rwa [hAeq] at hzA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
        tauto
      · have hzB : z ∈ Y' \ A := Finset.mem_sdiff.mpr ⟨hz, hzA⟩
        rw [hBeq] at hzB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzB ⊢
        tauto
    · intro hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | hz | hz
      · exact hvY
      · exact hxY
      · exact hyY
      · rw [hz]; exact hpY
      · rw [hz]; exact hqY
  have hdegv : 2 ≤ (G.neighborFinset v0 ∩ Y').card := hdegA v0 hv0
  have hdegx : 2 ≤ (G.neighborFinset x ∩ Y').card := hdegA x hxA
  have hdegy : 2 ≤ (G.neighborFinset y ∩ Y').card := hdegA y hyA
  have hdegp : 3 ≤ (G.neighborFinset p ∩ Y').card := hdegB p hpY hpA
  have hdegq : 3 ≤ (G.neighborFinset q ∩ Y').card := hdegB q hqY hqA
  by_cases hvp : G.Adj v0 p
  · by_cases hxq : G.Adj x q
    · by_cases hyq : G.Adj y q
      · by_cases hxp : G.Adj x p
        · -- L1: v0 - p - x - q - y
          refine ⟨y, hyA, dvys, ?_⟩
          have e1 : G.Adj v0 p := hvp
          have e2 : G.Adj p x := hxp.symm
          have e3 : G.Adj x q := hxq
          have e4 : G.Adj q y := hyq.symm
          obtain ⟨P, hP0, hPl, hPm⟩ := path5_mk hvY hpY hxY hqY hyY e1 e2 e3 e4
            (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption)
          exact ⟨P, hP0, hPl, hPm⟩
        · -- L2: v0 - p - y - q - x
          have hpy : G.Adj p y :=
            force5_1 (w := p) (a := x) hY5 hpY hxY dxps (fun h => hxp h.symm) hdegp
              y hyY dyp dxys
          refine ⟨x, hxA, dvxs, ?_⟩
          have e1 : G.Adj v0 p := hvp
          have e2 : G.Adj p y := hpy
          have e3 : G.Adj y q := hyq
          have e4 : G.Adj q x := hxq.symm
          obtain ⟨P, hP0, hPl, hPm⟩ := path5_mk hvY hpY hyY hqY hxY e1 e2 e3 e4
            (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption)
          exact ⟨P, hP0, hPl, hPm⟩
      · -- ¬ y ~ q
        by_cases hxyA : G.Adj x y
        · -- L3: v0 - p - q - x - y
          have hqp : G.Adj q p :=
            force5_1 (w := q) (a := y) hY5 hqY hyY dyqs (fun h => hyq h.symm) hdegq
              p hpY dpq dyps
          refine ⟨y, hyA, dvys, ?_⟩
          have e1 : G.Adj v0 p := hvp
          have e2 : G.Adj p q := hqp.symm
          have e3 : G.Adj q x := hxq.symm
          have e4 : G.Adj x y := hxyA
          obtain ⟨P, hP0, hPl, hPm⟩ := path5_mk hvY hpY hqY hxY hyY e1 e2 e3 e4
            (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption)
          exact ⟨P, hP0, hPl, hPm⟩
        · -- L4: v0 - y - p - q - x
          have hy2 : ∀ z ∈ Y', z ≠ y → z ≠ x → z ≠ q → G.Adj y z :=
            force5_2 (w := y) (a := x) (b := q) hY5 hyY hxY hqY dxq dxys dyq
              (fun h => hxyA h.symm) hyq hdegy
          have hyv : G.Adj y v0 := hy2 v0 hvY dvy dvx dvq
          have hyp : G.Adj y p := hy2 p hpY dyps dxps dpq
          have hqp : G.Adj q p :=
            force5_1 (w := q) (a := y) hY5 hqY hyY dyqs (fun h => hyq h.symm) hdegq
              p hpY dpq dyps
          refine ⟨x, hxA, dvxs, ?_⟩
          have e1 : G.Adj v0 y := hyv.symm
          have e2 : G.Adj y p := hyp
          have e3 : G.Adj p q := hqp.symm
          have e4 : G.Adj q x := hxq.symm
          obtain ⟨P, hP0, hPl, hPm⟩ := path5_mk hvY hyY hpY hqY hxY e1 e2 e3 e4
            (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption)
          exact ⟨P, hP0, hPl, hPm⟩
    · -- ¬ x ~ q
      by_cases hxyA : G.Adj x y
      · -- L5: v0 - p - q - y - x
        have hq1 : ∀ z ∈ Y', z ≠ q → z ≠ x → G.Adj q z :=
          force5_1 (w := q) (a := x) hY5 hqY hxY dxqs (fun h => hxq h.symm) hdegq
        have hqp : G.Adj q p := hq1 p hpY dpq dxps
        have hqy : G.Adj q y := hq1 y hyY dyq dxys
        refine ⟨x, hxA, dvxs, ?_⟩
        have e1 : G.Adj v0 p := hvp
        have e2 : G.Adj p q := hqp.symm
        have e3 : G.Adj q y := hqy
        have e4 : G.Adj y x := hxyA.symm
        obtain ⟨P, hP0, hPl, hPm⟩ := path5_mk hvY hpY hqY hyY hxY e1 e2 e3 e4
          (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption)
        exact ⟨P, hP0, hPl, hPm⟩
      · -- L6: v0 - x - p - q - y
        have hx2 : ∀ z ∈ Y', z ≠ x → z ≠ q → z ≠ y → G.Adj x z :=
          force5_2 (w := x) (a := q) (b := y) hY5 hxY hqY hyY dyqs dxq dxy hxq
            (fun h => hxyA h) hdegx
        have hxv : G.Adj x v0 := hx2 v0 hvY dvx dvq dvy
        have hxp : G.Adj x p := hx2 p hpY dxps dpq dyps
        have hq1 : ∀ z ∈ Y', z ≠ q → z ≠ x → G.Adj q z :=
          force5_1 (w := q) (a := x) hY5 hqY hxY dxqs (fun h => hxq h.symm) hdegq
        have hqp : G.Adj q p := hq1 p hpY dpq dxps
        have hqy : G.Adj q y := hq1 y hyY dyq dxys
        refine ⟨y, hyA, dvys, ?_⟩
        have e1 : G.Adj v0 x := hxv.symm
        have e2 : G.Adj x p := hxp
        have e3 : G.Adj p q := hqp.symm
        have e4 : G.Adj q y := hqy
        obtain ⟨P, hP0, hPl, hPm⟩ := path5_mk hvY hxY hpY hqY hyY e1 e2 e3 e4
          (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption)
        exact ⟨P, hP0, hPl, hPm⟩
  · by_cases hvq : G.Adj v0 q
    · by_cases hxq : G.Adj x q
      · -- L7: v0 - q - x - p - y
        have hp1 : ∀ z ∈ Y', z ≠ p → z ≠ v0 → G.Adj p z :=
          force5_1 (w := p) (a := v0) hY5 hpY hvY dvps (fun h => hvp h.symm) hdegp
        have hpx : G.Adj p x := hp1 x hxY dxp dvxs
        have hpy : G.Adj p y := hp1 y hyY dyp dvys
        refine ⟨y, hyA, dvys, ?_⟩
        have e1 : G.Adj v0 q := hvq
        have e2 : G.Adj q x := hxq.symm
        have e3 : G.Adj x p := hpx.symm
        have e4 : G.Adj p y := hpy
        obtain ⟨P, hP0, hPl, hPm⟩ := path5_mk hvY hqY hxY hpY hyY e1 e2 e3 e4
          (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption)
        exact ⟨P, hP0, hPl, hPm⟩
      · -- L8: v0 - q - y - p - x
        have hq1 : ∀ z ∈ Y', z ≠ q → z ≠ x → G.Adj q z :=
          force5_1 (w := q) (a := x) hY5 hqY hxY dxqs (fun h => hxq h.symm) hdegq
        have hqy : G.Adj q y := hq1 y hyY dyq dxys
        have hp1 : ∀ z ∈ Y', z ≠ p → z ≠ v0 → G.Adj p z :=
          force5_1 (w := p) (a := v0) hY5 hpY hvY dvps (fun h => hvp h.symm) hdegp
        have hpx : G.Adj p x := hp1 x hxY dxp dvxs
        have hpy : G.Adj p y := hp1 y hyY dyp dvys
        refine ⟨x, hxA, dvxs, ?_⟩
        have e1 : G.Adj v0 q := hvq
        have e2 : G.Adj q y := hqy
        have e3 : G.Adj y p := hpy.symm
        have e4 : G.Adj p x := hpx
        obtain ⟨P, hP0, hPl, hPm⟩ := path5_mk hvY hqY hyY hpY hxY e1 e2 e3 e4
          (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption)
        exact ⟨P, hP0, hPl, hPm⟩
    · -- L9: v0 - x - p - q - y
      have hv2 : ∀ z ∈ Y', z ≠ v0 → z ≠ p → z ≠ q → G.Adj v0 z :=
        force5_2 (w := v0) (a := p) (b := q) hY5 hvY hpY hqY dpq dvp dvq
          (fun h => hvp h) (fun h => hvq h) hdegv
      have hvx : G.Adj v0 x := hv2 x hxY dvxs dxp dxq
      have hp1 : ∀ z ∈ Y', z ≠ p → z ≠ v0 → G.Adj p z :=
        force5_1 (w := p) (a := v0) hY5 hpY hvY dvps (fun h => hvp h.symm) hdegp
      have hpx : G.Adj p x := hp1 x hxY dxp dvxs
      have hpqA : G.Adj p q := hp1 q hqY dpqs dvqs
      have hq1 : ∀ z ∈ Y', z ≠ q → z ≠ v0 → G.Adj q z :=
        force5_1 (w := q) (a := v0) hY5 hqY hvY dvqs (fun h => hvq h.symm) hdegq
      have hqy : G.Adj q y := hq1 y hyY dyq dvys
      refine ⟨y, hyA, dvys, ?_⟩
      have e1 : G.Adj v0 x := hvx
      have e2 : G.Adj x p := hpx.symm
      have e3 : G.Adj p q := hpqA
      have e4 : G.Adj q y := hqy
      obtain ⟨P, hP0, hPl, hPm⟩ := path5_mk hvY hxY hpY hqY hyY e1 e2 e3 e4
        (by assumption) (by assumption) (by assumption) (by assumption)
        (by assumption) (by assumption) (by assumption)
        (by assumption) (by assumption) (by assumption)
      exact ⟨P, hP0, hPl, hPm⟩


private lemma consHead_f_zero_h6 {G : SimpleGraph V} {k : ℕ} (P : PathVec G k) (x : V)
    (hx : ∀ i, P.f i ≠ x) (hadj : G.Adj x (P.f 0)) :
    (P.consHead x hx hadj).f 0 = x := by
  dsimp only [PathVec.consHead]; simp

private lemma consHead_mem_h6 {G : SimpleGraph V} {k : ℕ} (P : PathVec G k) (x : V)
    (hx : ∀ i, P.f i ≠ x) (hadj : G.Adj x (P.f 0)) (S : Finset V)
    (hPS : ∀ i, P.f i ∈ S) : ∀ i, (P.consHead x hx hadj).f i ∈ insert x S := by
  intro i
  by_cases hi : i.1 = 0
  · have h' : (P.consHead x hx hadj).f i = x := by
      dsimp only [PathVec.consHead]; simp [hi]
    rw [h']; exact Finset.mem_insert_self x S
  · have h' : (P.consHead x hx hadj).f i = P.f ⟨i.1 - 1, by omega⟩ := by
      dsimp only [PathVec.consHead]; simp [hi]
    rw [h']; exact Finset.mem_insert_of_mem (hPS _)

/-! ### Adjacent pair with a degree-`3` endpoint -/

/-- **Adjacent pair, degree `3` endpoint.** -/
private lemma adj_path_of_deg3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (hY6 : Y.card = 6)
    (hint : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card)
    {a0 b0 : V} (haY : a0 ∈ Y) (hbY : b0 ∈ Y) (hab : a0 ≠ b0)
    (hadj : G.Adj a0 b0)
    (h3 : (G.neighborFinset a0 ∩ Y).card = 3 ∨ (G.neighborFinset b0 ∩ Y).card = 3) :
    ∃ P : PathVec G 5, P.f 0 = a0 ∧ P.f (Fin.last 5) = b0 ∧ ∀ i, P.f i ∈ Y := by
  classical
  suffices key : ∀ u z : V, u ∈ Y → z ∈ Y → G.Adj u z →
      (G.neighborFinset u ∩ Y).card = 3 →
      ∃ P : PathVec G 5, P.f 0 = u ∧ P.f (Fin.last 5) = z ∧ ∀ i, P.f i ∈ Y by
    rcases h3 with h | h
    · exact key a0 b0 haY hbY hadj h
    · obtain ⟨P, hP0, hPl, hPm⟩ := key b0 a0 hbY haY hadj.symm h
      refine ⟨P.reverse, ?_, ?_, fun i => hPm i.rev⟩
      · rw [PathVec.reverse_zero]; exact hPl
      · rw [PathVec.reverse_last]; exact hP0
  intro u z huY hzY huz hdeg3
  let Y' : Finset V := Y.erase u
  have hY'5 : Y'.card = 5 := by
    rw [show Y' = Y.erase u from rfl, Finset.card_erase_of_mem huY, hY6]
  let Na : Finset V := G.neighborFinset u ∩ Y
  have hNa3 : Na.card = 3 := hdeg3
  have hNasub : Na ⊆ Y' := by
    intro w hw
    have hwY : w ∈ Y := (Finset.mem_inter.mp hw).2
    have hwNu : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_inter.mp hw).1
    exact Finset.mem_erase.mpr ⟨hwNu.ne.symm, hwY⟩
  have hzNa : z ∈ Na := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u z).mpr huz, hzY⟩
  have hdegA : ∀ w ∈ Na, 2 ≤ (G.neighborFinset w ∩ Y').card := by
    intro w hw
    have hwY : w ∈ Y := (Finset.mem_inter.mp hw).2
    have hwNu : G.Adj w u := ((G.mem_neighborFinset u w).mp (Finset.mem_inter.mp hw).1).symm
    have hmem : u ∈ G.neighborFinset w ∩ Y :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w u).mpr hwNu, huY⟩
    have heq : G.neighborFinset w ∩ Y' = (G.neighborFinset w ∩ Y).erase u := by
      ext t
      simp only [Y', Finset.mem_inter, Finset.mem_erase]
      tauto
    rw [heq, Finset.card_erase_of_mem hmem]
    have := hint w hwY
    omega
  have hdegB : ∀ w ∈ Y', w ∉ Na → 3 ≤ (G.neighborFinset w ∩ Y').card := by
    intro w hwY' hwNa
    have hwY : w ∈ Y := Finset.mem_of_mem_erase hwY'
    have hnu : ¬ G.Adj u w := by
      intro h
      exact hwNa (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr h, hwY⟩)
    have hmem : u ∉ G.neighborFinset w ∩ Y := by
      intro h
      exact hnu ((G.mem_neighborFinset w u).mp (Finset.mem_inter.mp h).1).symm
    have heq : G.neighborFinset w ∩ Y' = G.neighborFinset w ∩ Y := by
      ext t
      simp only [Y', Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun h => hmem (Finset.mem_inter.mpr ⟨h ▸ h1, h ▸ h2⟩), h2⟩
    rw [heq]
    exact hint w hwY
  obtain ⟨w, hwNa, hwz, P, hP0, hPl, hPm⟩ :=
    path5_deg G Y' hY'5 Na hNa3 hNasub hdegA hdegB z hzNa
  have hwNu : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_inter.mp hwNa).1
  have hx : ∀ i, P.reverse.f i ≠ u := by
    intro i h
    have hmem : P.reverse.f i ∈ Y' := hPm i.rev
    rw [h] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  have hadju : G.Adj u (P.reverse.f 0) := by
    rw [PathVec.reverse_zero, hPl]
    exact hwNu
  let Q := P.reverse.consHead u hx hadju
  have hQ0 : Q.f 0 = u := by
    dsimp only [Q]
    exact consHead_f_zero_h6 P.reverse u hx hadju
  refine ⟨Q, hQ0, ?_, ?_⟩
  · dsimp only [Q]
    rw [consHead_last_h6 P.reverse u hx hadju, PathVec.reverse_last, hP0]
  · intro i
    dsimp only [Q]
    have h := consHead_mem_h6 P.reverse u hx hadju Y' (fun j => hPm j.rev) i
    rw [Finset.mem_insert] at h
    rcases h with h | h
    · rw [h]; exact huY
    · exact Finset.mem_of_mem_erase h

/-! ### Non-adjacent pair with both endpoints of degree `3` -/

/-- The complete bipartite configuration `K₃,₃` inside `Y`. -/
private def K33ish (G : SimpleGraph V) (Y : Finset V) : Prop :=
  ∃ A0 B0 : Finset V, A0 ⊆ Y ∧ B0 ⊆ Y ∧ A0.card = 3 ∧ B0.card = 3 ∧ Disjoint A0 B0 ∧
    (∀ x ∈ A0, ∀ y ∈ B0, G.Adj x y) ∧
    (∀ x ∈ A0, ∀ y ∈ A0, x ≠ y → ¬ G.Adj x y) ∧
    (∀ x ∈ B0, ∀ y ∈ B0, x ≠ y → ¬ G.Adj x y)

private lemma K33ish_deg3 {G : SimpleGraph V} [DecidableRel G.Adj] {Y : Finset V}
    (hY6 : Y.card = 6) (hint : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card)
    (hK : K33ish G Y) : ∀ v ∈ Y, (G.neighborFinset v ∩ Y).card = 3 := by
  obtain ⟨A0, B0, hA0Y, hB0Y, hA03, hB03, hdjK, hcrossK, hindA, hindB⟩ := hK
  have hun : Y = A0 ∪ B0 :=
            (Finset.eq_of_subset_of_card_le (Finset.union_subset hA0Y hB0Y)
              (by rw [Finset.card_union_of_disjoint hdjK, hY6, hA03, hB03])).symm
  intro v hv
  have hle : (G.neighborFinset v ∩ Y).card ≤ 3 := by
    have hsub : G.neighborFinset v ∩ Y ⊆ (if v ∈ A0 then B0 else A0) := by
      intro w hw
      have hwY := (Finset.mem_inter.mp hw).2
      have hadj := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
      have hwAB : w ∈ A0 ∨ w ∈ B0 := by
        rw [hun] at hwY
        exact Finset.mem_union.mp hwY
      by_cases hvA : v ∈ A0
      · rw [if_pos hvA]
        rcases hwAB with h | h
        · exact absurd hadj (hindA v hvA w h hadj.ne)
        · exact h
      · rw [if_neg hvA]
        rcases hwAB with h | h
        · exact h
        · by_cases hvB : v ∈ B0
          · exact absurd hadj (hindB v hvB w h hadj.ne)
          · exfalso
            have : v ∈ A0 ∪ B0 := by rw [← hun]; exact hv
            rcases Finset.mem_union.mp this with h' | h'
            · exact hvA h'
            · exact hvB h'
    have hc := Finset.card_le_card hsub
    split_ifs at hc with hvA
    · rw [hB03] at hc; exact hc
    · rw [hA03] at hc; exact hc
  have hge := hint v hv
  omega

/-- **Non-adjacent pair, both degrees `3`.** -/
private lemma nonadj_path_of_deg3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (hY6 : Y.card = 6)
    (hint : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card)
    {a0 b0 : V} (haY : a0 ∈ Y) (hbY : b0 ∈ Y) (hab : a0 ≠ b0)
    (hna : ¬ G.Adj a0 b0)
    (ha3 : (G.neighborFinset a0 ∩ Y).card = 3)
    (hb3 : (G.neighborFinset b0 ∩ Y).card = 3)
    (hnk : ¬ K33ish G Y) :
    ∃ P : PathVec G 5, P.f 0 = a0 ∧ P.f (Fin.last 5) = b0 ∧ ∀ i, P.f i ∈ Y := by
  classical
  let NA : Finset V := G.neighborFinset a0 ∩ Y
  let NB : Finset V := G.neighborFinset b0 ∩ Y
  let R : Finset V := (Y.erase a0).erase b0
  have hR4 : R.card = 4 := by
    have h1 : b0 ∈ Y.erase a0 := Finset.mem_erase.mpr ⟨hab.symm, hbY⟩
    rw [show R = (Y.erase a0).erase b0 from rfl, Finset.card_erase_of_mem h1,
      Finset.card_erase_of_mem haY, hY6]
  have hNAR : NA ⊆ R := by
    intro w hw
    have hwN := Finset.mem_inter.mp hw
    have hwA : G.Adj a0 w := (G.mem_neighborFinset a0 w).mp hwN.1
    have hwb : w ≠ b0 := by
      intro h; rw [h] at hwA; exact hna hwA
    exact Finset.mem_erase.mpr ⟨hwb, Finset.mem_erase.mpr ⟨hwA.ne.symm, hwN.2⟩⟩
  have hNBR : NB ⊆ R := by
    intro w hw
    have hwN := Finset.mem_inter.mp hw
    have hwB : G.Adj b0 w := (G.mem_neighborFinset b0 w).mp hwN.1
    have hwa : w ≠ a0 := by
      intro h; rw [h] at hwB; exact hna hwB.symm
    exact Finset.mem_erase.mpr ⟨hwB.ne.symm, Finset.mem_erase.mpr ⟨hwa, hwN.2⟩⟩
  have hC2 : 2 ≤ (NA ∩ NB).card := by
    have hun : (NA ∪ NB).card ≤ 4 := by
      have := Finset.card_le_card (Finset.union_subset hNAR hNBR)
      omega
    have hci := Finset.card_union_add_card_inter NA NB
    have hA3 : NA.card = 3 := ha3
    have hB3 : NB.card = 3 := hb3
    omega
  have hC3le : (NA ∩ NB).card ≤ 3 := by
    have h := Finset.card_le_card (Finset.inter_subset_left : NA ∩ NB ⊆ NA)
    have hA3 : NA.card = 3 := ha3
    omega
  have hCsubA : NA ∩ NB ⊆ NA := Finset.inter_subset_left
  have hCsubB : NA ∩ NB ⊆ NB := Finset.inter_subset_right
  have hNAmem : ∀ c ∈ NA, c ∈ Y ∧ G.Adj a0 c := by
    intro c hc
    exact ⟨(Finset.mem_inter.mp hc).2, (G.mem_neighborFinset a0 c).mp (Finset.mem_inter.mp hc).1⟩
  have hNBmem : ∀ c ∈ NB, c ∈ Y ∧ G.Adj b0 c := by
    intro c hc
    exact ⟨(Finset.mem_inter.mp hc).2, (G.mem_neighborFinset b0 c).mp (Finset.mem_inter.mp hc).1⟩
  have hRmem : ∀ c ∈ R, c ∈ Y ∧ c ≠ a0 ∧ c ≠ b0 := by
    intro c hc
    have h1 := Finset.mem_erase.mp hc
    have h2 := Finset.mem_erase.mp h1.2
    exact ⟨h2.2, h2.1, h1.1⟩
  have F : ∀ (w a b z : V), w ∈ Y → a ∈ Y → b ∈ Y → a ≠ b → w ≠ a → w ≠ b →
      ¬ G.Adj w a → ¬ G.Adj w b → 3 ≤ (G.neighborFinset w ∩ Y).card →
      z ∈ Y → z ≠ w → z ≠ a → z ≠ b → G.Adj w z :=
    fun w a b z hw ha hb hab' hwa hwb hna' hnb' hdeg hz hzw hza hzb =>
      force6_2 (w := w) (a := a) (b := b) hY6 hw ha hb hab' hwa hwb hna' hnb' hdeg z hz hzw hza hzb
  by_cases hC3 : (NA ∩ NB).card = 3
  · -- |C| = 3: `C = NA = NB`, and the remaining vertex `d` is adjacent to all of `C`
    have hNA3 : NA.card = 3 := ha3
    have hNB3 : NB.card = 3 := hb3
    have hCA : NA ∩ NB = NA :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hCB : NA ∩ NB = NB :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have hCsubR : NA ∩ NB ⊆ R := Finset.inter_subset_left.trans hNAR
    have hRC1 : (R \ (NA ∩ NB)).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCsubR, hR4, hC3]
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hRC1
    have hdmem : d ∈ R \ (NA ∩ NB) := by rw [hd]; simp
    have hdR : d ∈ R := (Finset.mem_sdiff.mp hdmem).1
    have hdC : d ∉ NA ∩ NB := (Finset.mem_sdiff.mp hdmem).2
    obtain ⟨hdY, hda0, hdb0⟩ := hRmem d hdR
    have hdna : ¬ G.Adj a0 d := by
      intro h
      exact hdC (by rw [hCA]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a0 d).mpr h, hdY⟩)
    have hdnb : ¬ G.Adj b0 d := by
      intro h
      exact hdC (by rw [hCB]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b0 d).mpr h, hdY⟩)
    have hdCadj : ∀ c ∈ NA ∩ NB, G.Adj d c := by
      intro c hc
      obtain ⟨hcY, hca0, hcb0⟩ := hRmem c (hCsubR hc)
      have hcne : c ≠ d := by
        intro h; exact hdC (h ▸ hc)
      exact F d a0 b0 c hdY haY hbY hab (by assumption) (by assumption)
        (fun h => hdna h.symm) (fun h => hdnb h.symm) (hint d hdY) hcY hcne hca0 hcb0
    by_cases hCe : ∃ c1 ∈ NA ∩ NB, ∃ c2 ∈ NA ∩ NB, c1 ≠ c2 ∧ G.Adj c1 c2
    · obtain ⟨c1, hc1, c2, hc2, hc12, hadjc⟩ := hCe
      have hsub2 : ({c1, c2} : Finset V) ⊆ NA ∩ NB := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hc1
        · exact hc2
      have hcard2 : ({c1, c2} : Finset V).card = 2 := Finset.card_pair hc12
      have hCrest : ((NA ∩ NB) \ {c1, c2}).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub2, hC3, hcard2]
      obtain ⟨c3, hc3⟩ := Finset.card_eq_one.mp hCrest
      have hc3mem : c3 ∈ (NA ∩ NB) \ {c1, c2} := by rw [hc3]; simp
      have hc3C : c3 ∈ NA ∩ NB := (Finset.mem_sdiff.mp hc3mem).1
      have hc3ne : c3 ∉ ({c1, c2} : Finset V) := (Finset.mem_sdiff.mp hc3mem).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc3ne
      obtain ⟨hc3c1, hc3c2⟩ := hc3ne
      obtain ⟨hc3Y, hc3a0, hc3b0⟩ := hRmem c3 (hCsubR hc3C)
      obtain ⟨hc1Y, hc1a0, hc1b0⟩ := hRmem c1 (hCsubR hc1)
      obtain ⟨hc2Y, hc2a0, hc2b0⟩ := hRmem c2 (hCsubR hc2)
      have hA1 : G.Adj a0 c3 := (hNAmem c3 (by rw [← hCA]; exact hc3C)).2
      have hB2 : G.Adj b0 c2 := (hNBmem c2 (by rw [← hCB]; exact hc2)).2
      have hd3 : G.Adj d c3 := hdCadj c3 hc3C
      have hd1 : G.Adj d c1 := hdCadj c1 hc1
      have x_dc3 : c3 ≠ d := fun h => hdC (h ▸ hc3C)
      have x_dc1 : c1 ≠ d := fun h => hdC (h ▸ hc1)
      have x_dc2 : c2 ≠ d := fun h => hdC (h ▸ hc2)
      have x_dc3' : d ≠ c3 := x_dc3.symm
      have x_dc1' : d ≠ c1 := x_dc1.symm
      have x_dc2' : d ≠ c2 := x_dc2.symm
      have x_c3a : a0 ≠ c3 := hc3a0.symm
      have x_c3d : a0 ≠ d := hda0.symm
      have x_a3 : c3 ≠ a0 := hc3a0
      have x_c2a : a0 ≠ c2 := hc2a0.symm
      have x_a2 : c2 ≠ a0 := hc2a0
      have x_c1a : a0 ≠ c1 := hc1a0.symm
      have x_a1 : c1 ≠ a0 := hc1a0
      have x_c3b : b0 ≠ c3 := hc3b0.symm
      have x_b3 : c3 ≠ b0 := hc3b0
      have x_c2b : b0 ≠ c2 := hc2b0.symm
      have x_b2 : c2 ≠ b0 := hc2b0
      have x_c1b : b0 ≠ c1 := hc1b0.symm
      have x_b1 : c1 ≠ b0 := hc1b0
      have x_c1c3 : c3 ≠ c1 := hc3c1
      have x_c2c3 : c3 ≠ c2 := hc3c2
      have x_c3c1 : c1 ≠ c3 := fun h => hc3c1 h.symm
      have x_c3c2 : c2 ≠ c3 := fun h => hc3c2 h.symm
      obtain ⟨P, hP0, hPl, hPm⟩ :=
        path6_mk (S := Y) haY hc3Y hdY hc1Y hc2Y hbY
          (h1 := hA1) (h2 := hd3.symm) (h3 := hd1) (h4 := hadjc) (h5 := hB2.symm)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      exact ⟨P, hP0, hPl, hPm⟩
    · -- `C` is independent: then `Y` is `K₃,₃`
      exfalso
      have hCind : ∀ x ∈ NA ∩ NB, ∀ y ∈ NA ∩ NB, x ≠ y → ¬ G.Adj x y := by
        intro x hx y hy hxy hcon
        exact hCe ⟨x, hx, y, hy, hxy, hcon⟩
      have hCindA : ∀ x ∈ NA, ∀ y ∈ NA, x ≠ y → ¬ G.Adj x y := by
        intro x hx y hy hxy hcon
        exact hCind x (by rw [hCA]; exact hx) y (by rw [hCA]; exact hy) hxy hcon
      have hCindB : ∀ x ∈ NB, ∀ y ∈ NB, x ≠ y → ¬ G.Adj x y := by
        intro x hx y hy hxy hcon
        exact hCind x (by rw [hCB]; exact hx) y (by rw [hCB]; exact hy) hxy hcon
      have hA0card : (insert a0 {b0, d} : Finset V).card = 3 := by
        have h1 : a0 ∉ ({b0, d} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hab, hda0.symm⟩
        rw [Finset.card_insert_of_notMem h1, Finset.card_pair hdb0.symm]
      refine hnk ⟨insert a0 {b0, d}, NA ∩ NB, ?_, ?_, hA0card, hC3, ?_, ?_, ?_, ?_⟩
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact haY
        · exact hbY
        · exact hdY
      · intro z hz
        exact (hNAmem z (hCsubA hz)).1
      · rw [Finset.disjoint_left]
        intro z hz1 hz2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
        obtain ⟨_, hza, hzb⟩ := hRmem z (hCsubR hz2)
        rcases hz1 with h | h | h
        · exact hza h
        · exact hzb h
        · rw [h] at hz2; exact hdC hz2
      · intro x hx y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx | hx
        · rw [hx]; exact (hNAmem y (hCsubA hy)).2
        · rw [hx]; exact (hNBmem y (hCsubB hy)).2
        · rw [hx]; exact (hdCadj y hy)
      · intro x hx y hy hxy hcon
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy
        · exact hxy (hx.trans hy.symm)
        · rw [hx, hy] at hcon; exact hna hcon
        · rw [hx, hy] at hcon; exact hdna hcon
        · rw [hx, hy] at hcon; exact hna hcon.symm
        · exact hxy (hx.trans hy.symm)
        · rw [hx, hy] at hcon; exact hdnb hcon
        · rw [hx, hy] at hcon; exact hdna hcon.symm
        · rw [hx, hy] at hcon; exact hdnb hcon.symm
        · exact hxy (hx.trans hy.symm)
      · intro x hx y hy hxy hcon
        exact hCindA x (hCsubA hx) y (hCsubA hy) hxy hcon
  · -- |C| = 2
    have hC2eq : (NA ∩ NB).card = 2 := by omega
    obtain ⟨c1, c2, hc12, hCeq⟩ := Finset.card_eq_two.mp hC2eq
    have hc1C : c1 ∈ NA ∩ NB := by rw [hCeq]; simp
    have hc2C : c2 ∈ NA ∩ NB := by rw [hCeq]; simp
    have hNAc3 : (NA \ (NA ∩ NB)).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCsubA, ha3, hC2eq]
    obtain ⟨c3, hc3⟩ := Finset.card_eq_one.mp hNAc3
    have hc3mem : c3 ∈ NA \ (NA ∩ NB) := by rw [hc3]; simp
    have hc3A : c3 ∈ NA := (Finset.mem_sdiff.mp hc3mem).1
    have hc3notC : c3 ∉ NA ∩ NB := (Finset.mem_sdiff.mp hc3mem).2
    have hc3B : c3 ∉ NB := fun h => hc3notC (Finset.mem_inter.mpr ⟨hc3A, h⟩)
    have hNBc4 : (NB \ (NA ∩ NB)).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCsubB, hb3, hC2eq]
    obtain ⟨c4, hc4⟩ := Finset.card_eq_one.mp hNBc4
    have hc4mem : c4 ∈ NB \ (NA ∩ NB) := by rw [hc4]; simp
    have hc4B : c4 ∈ NB := (Finset.mem_sdiff.mp hc4mem).1
    have hc4notC : c4 ∉ NA ∩ NB := (Finset.mem_sdiff.mp hc4mem).2
    have hc4A : c4 ∉ NA := fun h => hc4notC (Finset.mem_inter.mpr ⟨h, hc4B⟩)
    obtain ⟨hc1Y, hc1a, hc1b⟩ := hRmem c1 (hNAR (hCsubA hc1C))
    obtain ⟨hc2Y, hc2a, hc2b⟩ := hRmem c2 (hNAR (hCsubA hc2C))
    obtain ⟨hc3Y, hc3a, hc3b⟩ := hRmem c3 (hNAR hc3A)
    obtain ⟨hc4Y, hc4a, hc4b⟩ := hRmem c4 (hNBR hc4B)
    have ha1 : G.Adj a0 c1 := (hNAmem c1 (hCsubA hc1C)).2
    have ha2 : G.Adj a0 c2 := (hNAmem c2 (hCsubA hc2C)).2
    have ha3' : G.Adj a0 c3 := (hNAmem c3 hc3A).2
    have hb1 : G.Adj b0 c1 := (hNBmem c1 (hCsubB hc1C)).2
    have hb2 : G.Adj b0 c2 := (hNBmem c2 (hCsubB hc2C)).2
    have hb4 : G.Adj b0 c4 := (hNBmem c4 hc4B).2
    have hna4 : ¬ G.Adj a0 c4 := by
      intro h
      exact hc4A (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a0 c4).mpr h, hc4Y⟩)
    have hnb3 : ¬ G.Adj b0 c3 := by
      intro h
      exact hc3B (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b0 c3).mpr h, hc3Y⟩)
    have d_a0_c1 : a0 ≠ c1 := ha1.ne
    have d_a0_c2 : a0 ≠ c2 := ha2.ne
    have d_a0_c3 : a0 ≠ c3 := ha3'.ne
    have d_a0_c4 : a0 ≠ c4 := hc4a.symm
    have d_b0_c1 : b0 ≠ c1 := hb1.ne
    have d_b0_c2 : b0 ≠ c2 := hb2.ne
    have d_b0_c3 : b0 ≠ c3 := hc3b.symm
    have d_b0_c4 : b0 ≠ c4 := hb4.ne
    have d_c1_c2 : c1 ≠ c2 := hc12
    have d_c1_c3 : c1 ≠ c3 := by intro h; exact hc3notC (h ▸ hc1C)
    have d_c1_c4 : c1 ≠ c4 := by intro h; exact hc4notC (h ▸ hc1C)
    have d_c2_c3 : c2 ≠ c3 := by intro h; exact hc3notC (h ▸ hc2C)
    have d_c2_c4 : c2 ≠ c4 := by intro h; exact hc4notC (h ▸ hc2C)
    have d_c3_c4 : c3 ≠ c4 := by intro h; exact hc3B (h ▸ hc4B)
    have e_a0_c1 : c1 ≠ a0 := d_a0_c1.symm
    have e_a0_c2 : c2 ≠ a0 := d_a0_c2.symm
    have e_a0_c3 : c3 ≠ a0 := d_a0_c3.symm
    have e_a0_c4 : c4 ≠ a0 := d_a0_c4.symm
    have e_b0_c1 : c1 ≠ b0 := d_b0_c1.symm
    have e_b0_c2 : c2 ≠ b0 := d_b0_c2.symm
    have e_b0_c3 : c3 ≠ b0 := d_b0_c3.symm
    have e_b0_c4 : c4 ≠ b0 := d_b0_c4.symm
    have e_c1_c2 : c2 ≠ c1 := d_c1_c2.symm
    have e_c1_c3 : c3 ≠ c1 := d_c1_c3.symm
    have e_c1_c4 : c4 ≠ c1 := d_c1_c4.symm
    have e_c2_c3 : c3 ≠ c2 := d_c2_c3.symm
    have e_c2_c4 : c4 ≠ c2 := d_c2_c4.symm
    have e_c3_c4 : c4 ≠ c3 := d_c3_c4.symm
    by_cases h34 : G.Adj c3 c4
    · by_cases hA1 : G.Adj c1 c3 ∧ G.Adj c2 c4
      · obtain ⟨P, hP0, hPl, hPm⟩ :=
          path6_mk (S := Y) haY hc1Y hc3Y hc4Y hc2Y hbY
            (h1 := ha1) (h2 := hA1.1) (h3 := h34) (h4 := hA1.2.symm) (h5 := hb2.symm)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
        exact ⟨P, hP0, hPl, hPm⟩
      · by_cases hA2 : G.Adj c2 c3 ∧ G.Adj c1 c4
        · obtain ⟨P, hP0, hPl, hPm⟩ :=
            path6_mk (S := Y) haY hc2Y hc3Y hc4Y hc1Y hbY
              (h1 := ha2) (h2 := hA2.1) (h3 := h34) (h4 := hA2.2.symm) (h5 := hb1.symm)
              (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
              (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
              (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          exact ⟨P, hP0, hPl, hPm⟩
        · by_cases h31 : G.Adj c3 c1
          · have h24 : ¬ G.Adj c2 c4 := by
              intro h; exact hA1 ⟨h31.symm, h⟩
            have h41 : G.Adj c4 c1 :=
              F c4 a0 c2 c1 hc4Y haY hc2Y (by assumption) (by assumption)
                (by assumption) (fun h => hna4 h.symm) (fun h => h24 h.symm)
                (hint c4 hc4Y) hc1Y (by assumption) (by assumption) (by assumption)
            have h23 : ¬ G.Adj c2 c3 := by
              intro h; exact hA2 ⟨h, h41.symm⟩
            have h21 : G.Adj c2 c1 :=
              F c2 c3 c4 c1 hc2Y hc3Y hc4Y (by assumption) (by assumption)
                (by assumption) h23 h24
                (hint c2 hc2Y) hc1Y (by assumption) (by assumption) (by assumption)
            obtain ⟨P, hP0, hPl, hPm⟩ :=
              path6_mk (S := Y) haY hc2Y hc1Y hc3Y hc4Y hbY
                (h1 := ha2) (h2 := h21) (h3 := h31.symm) (h4 := h34) (h5 := hb4.symm)
                (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
                (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
                (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            exact ⟨P, hP0, hPl, hPm⟩
          · have h32 : G.Adj c3 c2 :=
              F c3 b0 c1 c2 hc3Y hbY hc1Y (by assumption) (by assumption)
                (by assumption) (fun h => hnb3 h.symm) (fun h => h31 h) (hint c3 hc3Y)
                hc2Y (by assumption) (by assumption) (by assumption)
            have h14 : ¬ G.Adj c1 c4 := by
              intro h; exact hA2 ⟨h32.symm, h⟩
            have h42 : G.Adj c4 c2 :=
              F c4 a0 c1 c2 hc4Y haY hc1Y (by assumption) (by assumption)
                (by assumption) (fun h => hna4 h.symm) (fun h => h14 h.symm) (hint c4 hc4Y)
                hc2Y (by assumption) (by assumption) (by assumption)
            have h12 : G.Adj c1 c2 :=
              F c1 c3 c4 c2 hc1Y hc3Y hc4Y (by assumption) (by assumption)
                (by assumption) (fun h => h31 h.symm) h14 (hint c1 hc1Y) hc2Y (by assumption)
                (by assumption) (by assumption)
            obtain ⟨P, hP0, hPl, hPm⟩ :=
              path6_mk (S := Y) haY hc1Y hc2Y hc3Y hc4Y hbY
                (h1 := ha1) (h2 := h12) (h3 := h32.symm) (h4 := h34) (h5 := hb4.symm)
                (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
                (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
                (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            exact ⟨P, hP0, hPl, hPm⟩
    · have h31 : G.Adj c3 c1 :=
        F c3 b0 c4 c1 hc3Y hbY hc4Y (by assumption) (by assumption)
          (by assumption) (fun h => hnb3 h.symm) (fun h => h34 h) (hint c3 hc3Y)
          hc1Y (by assumption) (by assumption) (by assumption)
      have h32 : G.Adj c3 c2 :=
        F c3 b0 c4 c2 hc3Y hbY hc4Y (by assumption) (by assumption)
          (by assumption) (fun h => hnb3 h.symm) (fun h => h34 h) (hint c3 hc3Y)
          hc2Y (by assumption) (by assumption) (by assumption)
      have h41 : G.Adj c4 c1 :=
        F c4 a0 c3 c1 hc4Y haY hc3Y (by assumption) (by assumption)
          (by assumption) (fun h => hna4 h.symm) (fun h => h34 h.symm) (hint c4 hc4Y)
          hc1Y (by assumption) (by assumption) (by assumption)
      have h42 : G.Adj c4 c2 :=
        F c4 a0 c3 c2 hc4Y haY hc3Y (by assumption) (by assumption)
          (by assumption) (fun h => hna4 h.symm) (fun h => h34 h.symm) (hint c4 hc4Y)
          hc2Y (by assumption) (by assumption) (by assumption)
      obtain ⟨P, hP0, hPl, hPm⟩ :=
        path6_mk (S := Y) haY hc1Y hc3Y hc2Y hc4Y hbY
          (h1 := ha1) (h2 := h31.symm) (h3 := h32) (h4 := h42.symm) (h5 := hb4.symm)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      exact ⟨P, hP0, hPl, hPm⟩

/-! ### Ore wrap-up and the main 6-vertex lemma -/

private lemma ore_hamPath6 (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V)
    (hY6 : Y.card = 6)
    (hore : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ¬ G.Adj x y →
      7 ≤ (G.neighborFinset x ∩ Y).card + (G.neighborFinset y ∩ Y).card)
    {a0 b0 : V} (haY : a0 ∈ Y) (hbY : b0 ∈ Y) (hab : a0 ≠ b0) :
    ∃ P : PathVec G 5, P.f 0 = a0 ∧ P.f (Fin.last 5) = b0 ∧ ∀ i, P.f i ∈ Y := by
  classical
  obtain ⟨P, hP0, hPl, hPm⟩ := hamPath_in_finset_of_ore G Y (by omega)
    (fun x hx y hy hxy hna => by
      have h := hore x hx y hy hxy hna
      omega) haY hbY hab
  let g : Fin 6 → V := fun i => P.f (Fin.cast (by omega : 6 = (Y.card - 1) + 1) i)
  have hginj : Function.Injective g := by
    intro i j hij
    have h := P.inj hij
    exact Fin.ext (by have := congrArg Fin.val h; simpa using this)
  have hgadj : ∀ i : Fin 5, G.Adj (g i.castSucc) (g i.succ) := by
    intro i
    have e1 : g i.castSucc = P.f (⟨i.1, by omega⟩ : Fin (Y.card - 1)).castSucc := by
      apply congrArg P.f; apply Fin.ext; simp
    have e2 : g i.succ = P.f (⟨i.1, by omega⟩ : Fin (Y.card - 1)).succ := by
      apply congrArg P.f; apply Fin.ext; simp
    rw [e1, e2]
    exact P.adj ⟨i.1, by omega⟩
  have hg0 : g 0 = a0 := by
    have h : g 0 = P.f 0 := by
      apply congrArg P.f; apply Fin.ext; simp
    rw [h, hP0]
  have hgl : g (Fin.last 5) = b0 := by
    have h : g (Fin.last 5) = P.f (Fin.last (Y.card - 1)) := by
      apply congrArg P.f
      apply Fin.ext
      simp only [Fin.val_cast, Fin.val_last]
      omega
    rw [h, hPl]
  exact ⟨⟨g, hginj, hgadj⟩, hg0, hgl, fun i => hPm (Fin.cast _ i)⟩

/-- **The 6-vertex Hamiltonian-path lemma.** -/
theorem hamPath6_of_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (hY6 : Y.card = 6)
    (hint : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card)
    (Z U : Finset V) (hZY : Z ⊆ Y) (hUY : U ⊆ Y) (hZn : Z.Nonempty) (hUn : U.Nonempty)
    (hdj : Disjoint Z U)
    (hint3 : ∀ v ∈ Y, (G.neighborFinset v ∩ Y).card = 3 → v ∈ Z ∪ U) :
    ∃ z1 ∈ Z, ∃ u1 ∈ U, ∃ P : PathVec G 5,
      P.f 0 = z1 ∧ P.f (Fin.last 5) = u1 ∧ ∀ i, P.f i ∈ Y := by
  classical
  obtain ⟨z0, hz0Z⟩ := hZn
  obtain ⟨u0, hu0U⟩ := hUn
  have hZn' : Z.Nonempty := ⟨z0, hz0Z⟩
  have hUn' : U.Nonempty := ⟨u0, hu0U⟩
  have hz0Y : z0 ∈ Y := hZY hz0Z
  have hu0Y : u0 ∈ Y := hUY hu0U
  have hz0u0 : z0 ≠ u0 := fun h => Finset.disjoint_left.mp hdj hz0Z (h ▸ hu0U)
  by_cases hOre : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ¬ G.Adj x y →
      7 ≤ (G.neighborFinset x ∩ Y).card + (G.neighborFinset y ∩ Y).card
  · obtain ⟨P, hP0, hPl, hPm⟩ := ore_hamPath6 G Y hY6 hOre hz0Y hu0Y hz0u0
    exact ⟨z0, hz0Z, u0, hu0U, P, hP0, hPl, hPm⟩
  · push Not at hOre
    obtain ⟨a, haY, b, hbY, hab, hnab, hsum⟩ := hOre
    have ha3 : (G.neighborFinset a ∩ Y).card = 3 := by
      have h1 := hint a haY
      have h2 := hint b hbY
      omega
    have hb3 : (G.neighborFinset b ∩ Y).card = 3 := by
      have h1 := hint a haY
      have h2 := hint b hbY
      omega
    have haZU : a ∈ Z ∪ U := hint3 a haY ha3
    have hbZU : b ∈ Z ∪ U := hint3 b hbY hb3
    by_cases hA : ∃ z ∈ Z, ∃ u ∈ U, G.Adj z u ∧
        ((G.neighborFinset z ∩ Y).card = 3 ∨ (G.neighborFinset u ∩ Y).card = 3)
    · obtain ⟨z, hzZ, u, huU, hadj, hd3⟩ := hA
      have hzu : z ≠ u := hadj.ne
      obtain ⟨P, hP0, hPl, hPm⟩ :=
        adj_path_of_deg3 G Y hY6 hint (hZY hzZ) (hUY huU) hzu hadj hd3
      exact ⟨z, hzZ, u, huU, P, hP0, hPl, hPm⟩
    · by_cases hB : ∃ z ∈ Z, ∃ u ∈ U, ¬ G.Adj z u ∧
          (G.neighborFinset z ∩ Y).card = 3 ∧ (G.neighborFinset u ∩ Y).card = 3 ∧
          ¬ K33ish G Y
      · obtain ⟨z, hzZ, u, huU, hna', hd3a, hd3b, hnk⟩ := hB
        have hzu : z ≠ u := fun h => Finset.disjoint_left.mp hdj hzZ (h ▸ huU)
        obtain ⟨P, hP0, hPl, hPm⟩ :=
          nonadj_path_of_deg3 G Y hY6 hint (hZY hzZ) (hUY huU) hzu hna' hd3a hd3b hnk
        exact ⟨z, hzZ, u, huU, P, hP0, hPl, hPm⟩
      · exfalso
        have hK33contra : K33ish G Y → False := by
          intro hK
          have h3 := K33ish_deg3 hY6 hint hK
          have hnoadj : ∀ z ∈ Z, ∀ u ∈ U, ¬ G.Adj z u := by
            intro z hz u hu hadj
            exact hA ⟨z, hz, u, hu, hadj, Or.inl (h3 z (hZY hz))⟩
          obtain ⟨A0, B0, hA0Y, hB0Y, hA03, hB03, hdjK, hcrossK, hindA, hindB⟩ := hK
          have hun : Y = A0 ∪ B0 :=
            (Finset.eq_of_subset_of_card_le (Finset.union_subset hA0Y hB0Y)
              (by rw [Finset.card_union_of_disjoint hdjK, hY6, hA03, hB03])).symm
          have hmemAB : ∀ v ∈ Y, v ∈ A0 ∨ v ∈ B0 := by
            intro v hv
            have h : v ∈ A0 ∪ B0 := by rw [← hun]; exact hv
            exact Finset.mem_union.mp h
          have hcross_same : ∀ z ∈ Z, ∀ u ∈ U, (z ∈ A0 ↔ u ∈ A0) := by
            intro z hz u hu
            have hna' := hnoadj z hz u hu
            constructor
            · intro hzA
              by_contra huA
              have huB : u ∈ B0 := by
                rcases hmemAB u (hUY hu) with h | h
                · exact absurd h huA
                · exact h
              exact hna' (hcrossK z hzA u huB)
            · intro huA
              by_contra hzA
              have hzB : z ∈ B0 := by
                rcases hmemAB z (hZY hz) with h | h
                · exact absurd h hzA
                · exact h
              exact hna' (hcrossK u huA z hzB).symm
          have hZX : ∀ z ∈ Z, (z ∈ A0 ↔ z0 ∈ A0) := by
            intro z hz
            exact (hcross_same z hz u0 hu0U).trans (hcross_same z0 hz0Z u0 hu0U).symm
          have hUX : ∀ u ∈ U, (u ∈ A0 ↔ z0 ∈ A0) := by
            intro u hu
            exact (hcross_same z0 hz0Z u hu).symm
          have hunZU : ∀ v ∈ Y, v ∈ Z ∪ U := fun v hv => hint3 v hv (h3 v hv)
          by_cases hz0A : z0 ∈ A0
          · have hsub : Y ⊆ A0 := by
              intro v hv
              rcases Finset.mem_union.mp (hunZU v hv) with hvZ | hvU
              · exact (hZX v hvZ).mpr hz0A
              · exact (hUX v hvU).mpr hz0A
            have hc := Finset.card_le_card hsub
            omega
          · have hz0B : z0 ∈ B0 := by
              rcases hmemAB z0 hz0Y with h | h
              · exact absurd h hz0A
              · exact h
            have hsub : Y ⊆ B0 := by
              intro v hv
              rcases Finset.mem_union.mp (hunZU v hv) with hvZ | hvU
              · by_contra hvB
                have hvA : v ∈ A0 := by
                  rcases hmemAB v (hZY hvZ) with h | h
                  · exact h
                  · exact absurd h hvB
                exact hz0A ((hZX v hvZ).mp hvA)
              · by_contra hvB
                have hvA : v ∈ A0 := by
                  rcases hmemAB v (hUY hvU) with h | h
                  · exact h
                  · exact absurd h hvB
                exact hz0A ((hUX v hvU).mp hvA)
            have hc := Finset.card_le_card hsub
            omega
        -- if both `a` and `b` lie in the same part, we get a contradiction
        have hsame : ∀ X X' : Finset V, X ⊆ Y → X' ⊆ Y → X.Nonempty → X'.Nonempty →
            Disjoint X X' →
            (∀ v ∈ Y, (G.neighborFinset v ∩ Y).card = 3 → v ∈ X ∪ X') →
            a ∈ X → b ∈ X →
            (∀ u ∈ X', ¬ G.Adj a u) → (∀ u ∈ X', ¬ G.Adj b u) →
            (∀ z ∈ X, ∀ u ∈ X', ¬ G.Adj z u →
              (G.neighborFinset z ∩ Y).card = 3 → (G.neighborFinset u ∩ Y).card = 3 →
              False) →
            False := by
          intro X X' hXY hX'Y hXn hX'n hdjX hcov haX hbX hnonXu hnonXb hXcross
          have hZa_card : (Y \ (G.neighborFinset a ∩ Y)).card = 3 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right, hY6, ha3]
          have hbZa : b ∈ Y \ (G.neighborFinset a ∩ Y) := by
            refine Finset.mem_sdiff.mpr ⟨hbY, ?_⟩
            simp only [Finset.mem_inter, G.mem_neighborFinset]
            rintro ⟨h, -⟩; exact hnab h
          obtain ⟨c, hcX'⟩ := hX'n
          have hcY : c ∈ Y := hX'Y hcX'
          have hca : c ≠ a := fun h => Finset.disjoint_left.mp hdjX (h ▸ haX) hcX'
          have hcb : c ≠ b := fun h => Finset.disjoint_left.mp hdjX hbX (h ▸ hcX')
          have hac : a ≠ c := hca.symm
          have hbc : b ≠ c := hcb.symm
          have hna_c : ¬ G.Adj a c := hnonXu c hcX'
          have hnb_c : ¬ G.Adj b c := hnonXb c hcX'
          have hcZa : c ∈ Y \ (G.neighborFinset a ∩ Y) := by
            refine Finset.mem_sdiff.mpr ⟨hcY, ?_⟩
            simp only [Finset.mem_inter, G.mem_neighborFinset]
            rintro ⟨h, -⟩; exact hna_c h
          have hcard3 : ({a, b, c} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem
                (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab, hac⟩),
              Finset.card_pair hbc]
          have hZa_eq : Y \ (G.neighborFinset a ∩ Y) = {a, b, c} := by
            have hsub : ({a, b, c} : Finset V) ⊆ Y \ (G.neighborFinset a ∩ Y) := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with h | h | h
              · rw [h]; refine Finset.mem_sdiff.mpr ⟨haY, ?_⟩
                simp only [Finset.mem_inter, G.mem_neighborFinset]
                rintro ⟨h2, -⟩; exact G.loopless.irrefl a h2
              · rw [h]; exact hbZa
              · rw [h]; exact hcZa
            exact (Finset.eq_of_subset_of_card_le hsub (by rw [hZa_card, hcard3])).symm
          have hX'sub : X' ⊆ {c} := by
            intro u hu
            have huY : u ∈ Y := hX'Y hu
            have hua : u ≠ a := fun h => Finset.disjoint_left.mp hdjX (h ▸ haX) hu
            have hub : u ≠ b := fun h => Finset.disjoint_left.mp hdjX hbX (h ▸ hu)
            have huZa : u ∈ Y \ (G.neighborFinset a ∩ Y) := by
              refine Finset.mem_sdiff.mpr ⟨huY, ?_⟩
              simp only [Finset.mem_inter, G.mem_neighborFinset]
              rintro ⟨h, -⟩; exact hnonXu u hu h
            have hmem : u ∈ ({a, b, c} : Finset V) := by rw [← hZa_eq]; exact huZa
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h | h
            · exact absurd h hua
            · exact absurd h hub
            · simp [h]
          have hX'eq : X' = {c} := by
            apply Finset.Subset.antisymm hX'sub
            intro z hz
            simp only [Finset.mem_singleton] at hz
            rw [hz]; exact hcX'
          -- `c` has internal degree `3` as well
          have hZb_card : (Y \ (G.neighborFinset b ∩ Y)).card = 3 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right, hY6, hb3]
          have hc3eq : (G.neighborFinset c ∩ Y).card = 3 := by
            have hsub : G.neighborFinset c ∩ Y ⊆ Y \ {a, b, c} := by
              intro w hw
              have hwY := (Finset.mem_inter.mp hw).2
              have hadj := (G.mem_neighborFinset c w).mp (Finset.mem_inter.mp hw).1
              have hwa : w ≠ a := fun h => hna_c (h ▸ hadj).symm
              have hwb : w ≠ b := fun h => hnb_c (h ▸ hadj).symm
              have hwc : w ≠ c := fun h => G.loopless.irrefl c (h ▸ hadj)
              exact Finset.mem_sdiff.mpr ⟨hwY, by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨hwa, hwb, hwc⟩⟩
            have hP3 : (Y \ {a, b, c} : Finset V).card = 3 := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (by
                    intro z hz
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl | rfl
                    · exact haY
                    · exact hbY
                    · exact hcY),
                hY6, hcard3]
            have hle := Finset.card_le_card hsub
            rw [hP3] at hle
            have := hint c hcY
            omega
          have hZc_card : (Y \ (G.neighborFinset c ∩ Y)).card = 3 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right, hY6, hc3eq]
          have hZc_eq : Y \ (G.neighborFinset c ∩ Y) = {a, b, c} := by
            have hsub : ({a, b, c} : Finset V) ⊆ Y \ (G.neighborFinset c ∩ Y) := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with h | h | h
              · rw [h]; refine Finset.mem_sdiff.mpr ⟨haY, ?_⟩
                simp only [Finset.mem_inter, G.mem_neighborFinset]
                rintro ⟨h2, -⟩; exact hna_c h2.symm
              · rw [h]; refine Finset.mem_sdiff.mpr ⟨hbY, ?_⟩
                simp only [Finset.mem_inter, G.mem_neighborFinset]
                rintro ⟨h2, -⟩; exact hnb_c h2.symm
              · rw [h]; refine Finset.mem_sdiff.mpr ⟨hcY, ?_⟩
                simp only [Finset.mem_inter, G.mem_neighborFinset]
                rintro ⟨h2, -⟩; exact G.loopless.irrefl c h2
            exact (Finset.eq_of_subset_of_card_le hsub (by rw [hZc_card, hcard3])).symm
          have hZb_eq : Y \ (G.neighborFinset b ∩ Y) = {a, b, c} := by
            have hsub : ({a, b, c} : Finset V) ⊆ Y \ (G.neighborFinset b ∩ Y) := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with h | h | h
              · rw [h]; refine Finset.mem_sdiff.mpr ⟨haY, ?_⟩
                simp only [Finset.mem_inter, G.mem_neighborFinset]
                rintro ⟨h2, -⟩; exact hnab h2.symm
              · rw [h]; refine Finset.mem_sdiff.mpr ⟨hbY, ?_⟩
                simp only [Finset.mem_inter, G.mem_neighborFinset]
                rintro ⟨h2, -⟩; exact G.loopless.irrefl b h2
              · rw [h]; refine Finset.mem_sdiff.mpr ⟨hcY, ?_⟩
                simp only [Finset.mem_inter, G.mem_neighborFinset]
                rintro ⟨h2, -⟩; exact hnb_c h2
            exact (Finset.eq_of_subset_of_card_le hsub (by rw [hZb_card, hcard3])).symm
          -- adjacency of `a, b, c` to all of `P := Y \ {a, b, c}`
          have htoP : ∀ (v : V) (hv : v ∈ Y),
              Y \ (G.neighborFinset v ∩ Y) = {a, b, c} →
              ∀ w ∈ Y \ {a, b, c}, G.Adj v w := by
            intro v hv hZveq w hw
            have hwY : w ∈ Y := (Finset.mem_sdiff.mp hw).1
            have hwn : w ∉ ({a, b, c} : Finset V) := (Finset.mem_sdiff.mp hw).2
            by_contra hcon
            have hwN : w ∈ G.neighborFinset v ∩ Y := by
              by_contra hN
              exact hwn (by rw [← hZveq]; exact Finset.mem_sdiff.mpr ⟨hwY, hN⟩)
            exact hcon ((G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hwN).1)
          have haP : ∀ w ∈ Y \ {a, b, c}, G.Adj a w := htoP a haY hZa_eq
          have hbP : ∀ w ∈ Y \ {a, b, c}, G.Adj b w := htoP b hbY hZb_eq
          have hcP : ∀ w ∈ Y \ {a, b, c}, G.Adj c w := htoP c hcY hZc_eq
          have hP3 : (Y \ {a, b, c} : Finset V).card = 3 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (by
                  intro z hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl | rfl
                  · exact haY
                  · exact hbY
                  · exact hcY),
              hY6, hcard3]
          by_cases hPe : ∃ p1 ∈ Y \ {a, b, c}, ∃ p2 ∈ Y \ {a, b, c}, p1 ≠ p2 ∧ G.Adj p1 p2
          · -- cross pair `(a, c)` satisfies `hB`
            have hnk : ¬ K33ish G Y := by
              rintro ⟨A0, B0, hA0Y, hB0Y, hA03, hB03, hdjK, hcrossK, hindA, hindB⟩
              have hun : Y = A0 ∪ B0 :=
            (Finset.eq_of_subset_of_card_le (Finset.union_subset hA0Y hB0Y)
              (by rw [Finset.card_union_of_disjoint hdjK, hY6, hA03, hB03])).symm
              have ha_part : a ∈ A0 ∨ a ∈ B0 := by
                have h : a ∈ A0 ∪ B0 := by rw [← hun]; exact haY
                exact Finset.mem_union.mp h
              obtain ⟨p1, hp1, p2, hp2, hp12, hadj12⟩ := hPe
              rcases ha_part with haA | haB
              · have hA0sub : A0 ⊆ {a, b, c} := by
                  intro z hz
                  by_contra hzc
                  have hzY : z ∈ Y := hA0Y hz
                  have hzN : z ∈ G.neighborFinset a ∩ Y := by
                    by_contra hN
                    have hzZa : z ∈ Y \ (G.neighborFinset a ∩ Y) := Finset.mem_sdiff.mpr ⟨hzY, hN⟩
                    rw [hZa_eq] at hzZa
                    exact hzc hzZa
                  have hadj : G.Adj a z := (G.mem_neighborFinset a z).mp (Finset.mem_inter.mp hzN).1
                  exact hindA a haA z hz (fun h => hzc (by rw [← h]; simp)) hadj
                have hA0eq : A0 = {a, b, c} := by
                  apply Finset.eq_of_subset_of_card_le hA0sub
                  rw [hA03, hcard3]
                have hB0eq : B0 = Y \ {a, b, c} := by
                  apply Finset.eq_of_subset_of_card_le
                  · intro z hz
                    have hzY : z ∈ Y := hB0Y hz
                    have hzA : z ∉ A0 := fun h => Finset.disjoint_left.mp hdjK h hz
                    rw [hA0eq] at hzA
                    exact Finset.mem_sdiff.mpr ⟨hzY, hzA⟩
                  · rw [hB03, hP3]
                exact hindB p1 (by rw [hB0eq]; exact hp1) p2 (by rw [hB0eq]; exact hp2) hp12 hadj12
              · have hB0sub : B0 ⊆ {a, b, c} := by
                  intro z hz
                  by_contra hzc
                  have hzY : z ∈ Y := hB0Y hz
                  have hzN : z ∈ G.neighborFinset a ∩ Y := by
                    by_contra hN
                    have hzZa : z ∈ Y \ (G.neighborFinset a ∩ Y) := Finset.mem_sdiff.mpr ⟨hzY, hN⟩
                    rw [hZa_eq] at hzZa
                    exact hzc hzZa
                  have hadj : G.Adj a z := (G.mem_neighborFinset a z).mp (Finset.mem_inter.mp hzN).1
                  exact hindB a haB z hz (fun h => hzc (by rw [← h]; simp)) hadj
                have hB0eq : B0 = {a, b, c} := by
                  apply Finset.eq_of_subset_of_card_le hB0sub
                  rw [hB03, hcard3]
                have hA0eq : A0 = Y \ {a, b, c} := by
                  apply Finset.eq_of_subset_of_card_le
                  · intro z hz
                    have hzY : z ∈ Y := hA0Y hz
                    have hzB : z ∉ B0 := fun h => Finset.disjoint_left.mp hdjK hz h
                    rw [hB0eq] at hzB
                    exact Finset.mem_sdiff.mpr ⟨hzY, hzB⟩
                  · rw [hA03, hP3]
                exact hindA p1 (by rw [hA0eq]; exact hp1) p2 (by rw [hA0eq]; exact hp2) hp12 hadj12
            exact hXcross a haX c hcX' hna_c ha3 hc3eq
          · -- `P` independent: `Y` is `K₃,₃`
            push Not at hPe
            refine hK33contra ⟨{a, b, c}, Y \ {a, b, c}, ?_, ?_, hcard3, hP3, ?_, ?_, ?_, ?_⟩
            · intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact haY
              · exact hbY
              · exact hcY
            · exact Finset.sdiff_subset
            · rw [Finset.disjoint_left]
              intro z hz1 hz2
              exact (Finset.mem_sdiff.mp hz2).2 hz1
            · intro x hx y hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact haP y hy
              · exact hbP y hy
              · exact hcP y hy
            · intro x hx y hy hxy hcon
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
              rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
              · exact hxy rfl
              · exact hnab hcon
              · exact hna_c hcon
              · exact hnab hcon.symm
              · exact hxy rfl
              · exact hnb_c hcon
              · exact hna_c hcon.symm
              · exact hnb_c hcon.symm
              · exact hxy rfl
            · intro x hx y hy hxy hcon
              exact hPe x hx y hy hxy hcon
        rcases Finset.mem_union.mp haZU with haZ | haU
        · rcases Finset.mem_union.mp hbZU with hbZ | hbU
          · exact hsame Z U hZY hUY hZn' hUn' hdj hint3 haZ hbZ
              (fun u hu h => hA ⟨a, haZ, u, hu, h, Or.inl ha3⟩)
              (fun u hu h => hA ⟨b, hbZ, u, hu, h, Or.inl hb3⟩)
              (fun z hz u hu hna hz3 hu3 => by
                by_cases hK : K33ish G Y
                · exact hK33contra hK
                · exact hB ⟨z, hz, u, hu, hna, hz3, hu3, hK⟩)
          · by_cases hK : K33ish G Y
            · exact hK33contra hK
            · exact hB ⟨a, haZ, b, hbU, hnab, ha3, hb3, hK⟩
        · rcases Finset.mem_union.mp hbZU with hbZ | hbU
          · by_cases hK : K33ish G Y
            · exact hK33contra hK
            · exact hB ⟨b, hbZ, a, haU, fun h => hnab h.symm, hb3, ha3, hK⟩
          · exact hsame U Z hUY hZY hUn' hZn' hdj.symm
              (fun v hv hd => by rw [Finset.union_comm]; exact hint3 v hv hd) haU hbU
              (fun u hu h => hA ⟨u, hu, a, haU, h.symm, Or.inr ha3⟩)
              (fun u hu h => hA ⟨u, hu, b, hbU, h.symm, Or.inr hb3⟩)
              (fun z hz u hu hna hz3 hu3 => by
                by_cases hK : K33ish G Y
                · exact hK33contra hK
                · exact hB ⟨u, hu, z, hz, fun h => hna h.symm, hu3, hz3, hK⟩)

end WOWII190
