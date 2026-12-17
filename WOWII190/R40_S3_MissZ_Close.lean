import WOWII190.R40_S3_MissZ
import WOWII190.AlonAndDM
import WOWII190.JoinTough

/-!
# `R40_S3_MissZ_Close.lean` — structural reductions for the miss-Z branch

In the branch `Option V \ C₀.verts = {some z}` of `delZ_s3_9_10_twoConn`
(`Theorem_S3_N9to13_TwoConn.lean`) we have `z` with `deg_G z = 2`, `N(z) = {a, b}`, and
`htoughJ : IsOneTough (JoinK1 G)`.

**Main result of this file** (`oneTough_joinK1_comps_le_three`): `1`-toughness of `JoinK1 G`
bounds the number of components of `G - {a, b}` by `3`.  Reason: removing
`S = {none, some a, some b}` (`|S| = 3`) from `JoinK1 G` leaves exactly `G - {a, b}` (the apex
`none` is removed, so no extra edges remain), and a `1`-tough graph has `≤ |S|` components
after deleting a nonempty `S`.

Machine evidence (nauty-geng, see `_w/out/R40_190/s3/STATUS_S3_R40.md`): the nontraceable
miss-Z instances split by `t = #components of G - {a,b} \ {{z}}` as

| n | t = 1 | t = 2 | t = 3 |
|---|---|---|---|
| 9 | 42 classes (comp. size 6) | 6 classes (sizes 2+4) | 2 classes (2+2+2) |
| 10 | 2398 (size 7) | 42 (2+5), 50 (3+4) | 14 (2+2+3) |

The `t = 3` rows (2 + 14 iso classes) are exactly the instances that are **not** 1-tough in
`JoinK1 G`; the present lemma kills them in the branch, leaving only `t ≤ 2` (component sizes
`(6)`, `(2,4)` at `n = 9`; `(7)`, `(2,5)`, `(3,4)` at `n = 10`), where `{a, b} ∪ {v}` (n = 9)
or `{a, b} ∪ {v, w}` (n = 10) is verified to be a `MissZCds` certificate.

0 `sorry`, 0 custom axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`1`-toughness of `JoinK1 G` bounds the component count of `G - {a, b}` by `3`.**
(Any `1`-tough graph has at most `|S|` components after deleting a nonempty `S`; here
`S = {none, some a, some b}` and `JoinK1 G - S = G - {a,b}`.) -/
theorem oneTough_joinK1_comps_le_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (htough : IsOneTough (JoinK1 G)) {a b z : V} (hab : a ≠ b) (hza : z ≠ a) (hzb : z ≠ b) :
    (compSet G (Finset.univ \ ({a, b} : Finset V))).card ≤ 3 := by
  classical
  by_contra hle
  push Not at hle
  set C : Finset V := Finset.univ \ ({a, b} : Finset V) with hCdef
  have hzC : z ∈ C := by
    rw [hCdef, Finset.mem_sdiff]
    exact ⟨Finset.mem_univ _, by simp [hza, hzb]⟩
  set Cz : Finset V := compOf G C z with hCzdef
  have hCz_mem : Cz ∈ compSet G C := Finset.mem_image_of_mem (compOf G C) hzC
  -- at least 3 components other than `Cz`
  have herase3 : 3 ≤ ((compSet G C).erase Cz).card := by
    rw [Finset.card_erase_of_mem hCz_mem]; omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq herase3
  obtain ⟨t0, t1, t2, h01, h02, h12, hTeq⟩ := Finset.card_eq_three.mp hTcard
  have ht0m : t0 ∈ (compSet G C).erase Cz := hTsub (by rw [hTeq]; simp)
  have ht1m : t1 ∈ (compSet G C).erase Cz := hTsub (by rw [hTeq]; simp)
  have ht2m : t2 ∈ (compSet G C).erase Cz := hTsub (by rw [hTeq]; simp)
  have ht0ne : t0 ≠ Cz := (Finset.mem_erase.mp ht0m).1
  have ht1ne : t1 ≠ Cz := (Finset.mem_erase.mp ht1m).1
  have ht2ne : t2 ≠ Cz := (Finset.mem_erase.mp ht2m).1
  have ht0c : t0 ∈ compSet G C := Finset.mem_of_mem_erase ht0m
  have ht1c : t1 ∈ compSet G C := Finset.mem_of_mem_erase ht1m
  have ht2c : t2 ∈ compSet G C := Finset.mem_of_mem_erase ht2m
  obtain ⟨x, hxC, hxcomp⟩ := Finset.mem_image.mp ht0c
  obtain ⟨y, hyC, hycomp⟩ := Finset.mem_image.mp ht1c
  obtain ⟨w, hwC, hwcomp⟩ := Finset.mem_image.mp ht2c
  have hxC' : x ∈ C := hxC
  have hyC' : y ∈ C := hyC
  have hwC' : w ∈ C := hwC
  -- `{a, b, z}` are distinct and are not equal to `x, y, w`
  have hxab : x ≠ a ∧ x ≠ b := by
    rw [hCdef, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hxC'
    exact ⟨fun h => hxC'.2 (Or.inl h), fun h => hxC'.2 (Or.inr h)⟩
  have hyab : y ≠ a ∧ y ≠ b := by
    rw [hCdef, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hyC'
    exact ⟨fun h => hyC'.2 (Or.inl h), fun h => hyC'.2 (Or.inr h)⟩
  have hwab : w ≠ a ∧ w ≠ b := by
    rw [hCdef, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hwC'
    exact ⟨fun h => hwC'.2 (Or.inl h), fun h => hwC'.2 (Or.inr h)⟩
  set S : Finset (Option V) := {none, some a, some b} with hSdef
  have hScard : S.card = 3 := by
    have hab' : (some a : Option V) ≠ some b := fun h => hab (Option.some.inj h)
    have h1 : (none : Option V) ≠ some a := by simp
    have h2 : (none : Option V) ≠ some b := by simp
    rw [hSdef]
    rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
      Finset.card_insert_of_notMem (by simp [hab']), Finset.card_singleton]
  have hSne : ∀ v : V, v ≠ a → v ≠ b → (some v : Option V) ∉ S := by
    intro v hva hvb
    rw [hSdef]
    simp [hva, hvb]
  -- the value map on `V`, constant on components of `G - {a, b}`
  let val : V → Fin (S.card + 1) := fun v =>
    if compOf G C v = Cz then (⟨0, by omega⟩ : Fin (S.card + 1))
    else if compOf G C v = compOf G C x then ⟨1, by omega⟩
    else if compOf G C v = compOf G C y then ⟨2, by omega⟩
    else if compOf G C v = compOf G C w then ⟨3, by omega⟩
    else ⟨0, by omega⟩
  have hval0 : ∀ v : V, compOf G C v = Cz → val v = (⟨0, by omega⟩ : Fin (S.card + 1)) := by
    intro v hv
    simp [val, hv]
  have hvalx : val x = (⟨1, by omega⟩ : Fin (S.card + 1)) := by
    have hne : compOf G C x ≠ Cz := by rw [hxcomp]; exact ht0ne
    simp [val, hne]
  have hvaly : val y = (⟨2, by omega⟩ : Fin (S.card + 1)) := by
    have hne1 : compOf G C y ≠ Cz := by rw [hycomp]; exact ht1ne
    have hne2 : compOf G C y ≠ compOf G C x := by rw [hycomp, hxcomp]; exact fun h => h01 h.symm
    simp [val, hne1, hne2]
  have hvalw : val w = (⟨3, by omega⟩ : Fin (S.card + 1)) := by
    have hne1 : compOf G C w ≠ Cz := by rw [hwcomp]; exact ht2ne
    have hne2 : compOf G C w ≠ compOf G C x := by rw [hwcomp, hxcomp]; exact fun h => h02 h.symm
    have hne3 : compOf G C w ≠ compOf G C y := by rw [hwcomp, hycomp]; exact fun h => h12 h.symm
    simp [val, hne1, hne2, hne3]
  let f : {q : Option V // q ∉ S} → Fin (S.card + 1) := fun q =>
    match q.1 with
    | none => ⟨0, by omega⟩
    | some v => val v
  have hf_surj : Function.Surjective f := by
    intro k
    have hk : k.1 < 4 := by omega
    interval_cases hkk : k.1
    · refine ⟨⟨some z, hSne z hza hzb⟩, ?_⟩
      have h1 : f ⟨some z, hSne z hza hzb⟩ = val z := rfl
      rw [h1, hval0 z rfl]
      exact Fin.ext (by simp [hkk])
    · refine ⟨⟨some x, hSne x hxab.1 hxab.2⟩, ?_⟩
      have h1 : f ⟨some x, hSne x hxab.1 hxab.2⟩ = val x := rfl
      rw [h1, hvalx]
      exact Fin.ext (by simp [hkk])
    · refine ⟨⟨some y, hSne y hyab.1 hyab.2⟩, ?_⟩
      have h1 : f ⟨some y, hSne y hyab.1 hyab.2⟩ = val y := rfl
      rw [h1, hvaly]
      exact Fin.ext (by simp [hkk])
    · refine ⟨⟨some w, hSne w hwab.1 hwab.2⟩, ?_⟩
      have h1 : f ⟨some w, hSne w hwab.1 hwab.2⟩ = val w := rfl
      rw [h1, hvalw]
      exact Fin.ext (by simp [hkk])
  obtain ⟨u, v, huv, hne⟩ := htough S (by simp [hSdef]) f hf_surj
  -- `u, v` are `some`-vertices and `G`-adjacent
  have hnoneS : (none : Option V) ∈ S := by rw [hSdef]; simp
  have hu_some : ∃ u' : V, u.1 = some u' := by
    cases hu : u.1 with
    | none => exact absurd (hu ▸ hnoneS) u.2
    | some u' => exact ⟨u', rfl⟩
  obtain ⟨u', hu'⟩ := hu_some
  have hv_some : ∃ v' : V, v.1 = some v' := by
    cases hv : v.1 with
    | none => exact absurd (hv ▸ hnoneS) v.2
    | some v' => exact ⟨v', rfl⟩
  obtain ⟨v', hv'⟩ := hv_some
  have huS : (some u' : Option V) ∉ S := hu' ▸ u.2
  have hvS : (some v' : Option V) ∉ S := hv' ▸ v.2
  have hua : u' ≠ a := fun h => huS (by rw [hSdef]; simp [h])
  have hub : u' ≠ b := fun h => huS (by rw [hSdef]; simp [h])
  have hva : v' ≠ a := fun h => hvS (by rw [hSdef]; simp [h])
  have hvb : v' ≠ b := fun h => hvS (by rw [hSdef]; simp [h])
  have huC : u' ∈ C := by
    rw [hCdef, Finset.mem_sdiff]
    exact ⟨Finset.mem_univ _, by simp [hua, hub]⟩
  have hvC : v' ∈ C := by
    rw [hCdef, Finset.mem_sdiff]
    exact ⟨Finset.mem_univ _, by simp [hva, hvb]⟩
  have hadjG : G.Adj u' v' := by
    have h := huv
    rw [hu', hv'] at h
    exact h
  have hreach : ReachIn G C u' v' := by
    refine ⟨SimpleGraph.Walk.cons hadjG SimpleGraph.Walk.nil, ?_⟩
    intro t ht
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact huC
    · exact hvC
  have hcomp : compOf G C u' = compOf G C v' := compOf_eq_of_reachIn hreach
  have hfu : f u = val u' := by
    have hu_eq : u = ⟨some u', hu' ▸ u.2⟩ := Subtype.ext hu'
    rw [hu_eq]
  have hfv : f v = val v' := by
    have hv_eq : v = ⟨some v', hv' ▸ v.2⟩ := Subtype.ext hv'
    rw [hv_eq]
  have hval_eq : val u' = val v' := by
    simp only [val]
    rw [hcomp]
  rw [hfu, hfv, hval_eq] at hne
  exact hne rfl

end WOWII190
