import WOWII190.DelZ_S4_11to16_NonTough
import WOWII190.R38_S4_FiberDelta

/-!
# `s = 4`, `k = 2` — size-7 fiber connector (shared with `R38_S4_K2n16_high`)

The size-6 counting argument (`deg g ≤ 3 < 4`) does **not** lift to size 7: a bad vertex
misses ≤ 2 (not ≤ 1), so a bad `v₀ ≁ g` forces no degree contradiction (only `deg g ≤ 4`).
The size-7 connector is instead a **connectedness** argument: if `v₀` had no neighbour `w`
with `w ~ s₁/s₂/z/g` and no bad neighbour `w` with a neighbour `x ~ s₁/s₂/z/g`, then every
vertex of `{v₀} ∪ N(v₀)` misses `s₁,s₂,z,g` and (because `v₀` misses ≤ 2) the set
`{v₀} ∪ N(v₀)` would be closed, contradicting `G.Connected`.
-/

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Size-7 bad-vertex connector. `v` is a bad vertex (`v ~̸ s₁,s₂,z`), `g` a good vertex
(`g ~ s₁ ∨ g ~ s₂ ∨ g ~ z`), and `v ≁ g`. Then `v` has a neighbour `w` that is either
directly adjacent to `{s₁,s₂,z,g}` or is itself bad with a neighbour `x` adjacent to
`{s₁,s₂,z,g}`. -/
lemma delZ_s4_size7_bad_conn (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (s1 s2 : V) (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (F : Finset V) (hF7 : F.card = 7) (hzF : z ∉ F)
    (hclosed : ∀ v ∈ F, ∀ w : V, G.Adj v w → w ∈ F ∨ w ∈ S ∨ w = z)
    (v g : V) (hv : v ∈ F) (hg : g ∈ F) (hvg : ¬ G.Adj v g)
    (hv_bad : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 ∧ ¬ G.Adj v z)
    (hg_good : G.Adj g s1 ∨ G.Adj g s2 ∨ G.Adj g z) :
    ∃ w, w ∈ F ∧ G.Adj v w ∧ (G.Adj w s1 ∨ G.Adj w s2 ∨ G.Adj w z ∨ G.Adj w g ∨
      (¬ G.Adj w s1 ∧ ¬ G.Adj w s2 ∧ ¬ G.Adj w z ∧ ∃ x, x ∈ F ∧ G.Adj w x ∧
        (G.Adj x s1 ∨ G.Adj x s2 ∨ G.Adj x z ∨ G.Adj x g))) := by
  classical
  have g_ne_v : g ≠ v := by
    rcases hg_good with h1 | h2 | hz
    · exact fun h => hv_bad.1 (h ▸ h1)
    · exact fun h => hv_bad.2.1 (h ▸ h2)
    · exact fun h => hv_bad.2.2 (h ▸ hz)
  by_contra hno
  have hNv_bad : ∀ w ∈ F, G.Adj v w → ¬ G.Adj w s1 ∧ ¬ G.Adj w s2 ∧ ¬ G.Adj w z ∧ ¬ G.Adj w g := by
    intro w hw hvw
    have h_not := fun h : (G.Adj w s1 ∨ G.Adj w s2 ∨ G.Adj w z ∨ G.Adj w g ∨
        (¬ G.Adj w s1 ∧ ¬ G.Adj w s2 ∧ ¬ G.Adj w z ∧ ∃ x, x ∈ F ∧ G.Adj w x ∧
          (G.Adj x s1 ∨ G.Adj x s2 ∨ G.Adj x z ∨ G.Adj x g))) => hno ⟨w, hw, hvw, h⟩
    refine ⟨(fun h => h_not (Or.inl h)),
      (fun h => h_not (Or.inr (Or.inl h))),
      (fun h => h_not (Or.inr (Or.inr (Or.inl h)))),
      (fun h => h_not (Or.inr (Or.inr (Or.inr (Or.inl h)))))⟩
  have hNv_neigh_bad : ∀ w ∈ F, G.Adj v w → ∀ x ∈ F, G.Adj w x →
      ¬ G.Adj x s1 ∧ ¬ G.Adj x s2 ∧ ¬ G.Adj x z ∧ ¬ G.Adj x g := by
    intro w hw hvw x hx hwx
    have h_not := fun h : (G.Adj w s1 ∨ G.Adj w s2 ∨ G.Adj w z ∨ G.Adj w g ∨
        (¬ G.Adj w s1 ∧ ¬ G.Adj w s2 ∧ ¬ G.Adj w z ∧ ∃ x, x ∈ F ∧ G.Adj w x ∧
          (G.Adj x s1 ∨ G.Adj x s2 ∨ G.Adj x z ∨ G.Adj x g))) => hno ⟨w, hw, hvw, h⟩
    have hwb := hNv_bad w hw hvw
    have h_not_B : ¬ (¬ G.Adj w s1 ∧ ¬ G.Adj w s2 ∧ ¬ G.Adj w z ∧ ∃ x, x ∈ F ∧ G.Adj w x ∧
        (G.Adj x s1 ∨ G.Adj x s2 ∨ G.Adj x z ∨ G.Adj x g)) :=
      fun hB => h_not (Or.inr (Or.inr (Or.inr (Or.inr hB))))
    have hx_not_goodish : ¬ (G.Adj x s1 ∨ G.Adj x s2 ∨ G.Adj x z ∨ G.Adj x g) := by
      intro hgoodish
      exact h_not_B ⟨hwb.1, hwb.2.1, hwb.2.2.1, ⟨x, hx, hwx, hgoodish⟩⟩
    refine ⟨(fun h => hx_not_goodish (Or.inl h)),
      (fun h => hx_not_goodish (Or.inr (Or.inl h))),
      (fun h => hx_not_goodish (Or.inr (Or.inr (Or.inl h)))),
      (fun h => hx_not_goodish (Or.inr (Or.inr (Or.inr h))))⟩
  -- g has an internal (F) neighbour y.
  have hgF_nonempty : (G.neighborFinset g ∩ F).Nonempty := by
    by_contra hnone
    have hsub : G.neighborFinset g ⊆ ({s1, s2, z} : Finset V) := fun w hw => by
      have hadj := (G.mem_neighborFinset g w).mp hw
      have hc := hclosed g hg w hadj
      rcases hc with hwF | hwS | hwz
      · exact False.elim (hnone ⟨w, mem_inter.mpr ⟨hw, hwF⟩⟩)
      · rw [hS_eq] at hwS
        rw [Finset.mem_insert, Finset.mem_singleton] at hwS
        rcases hwS with h1 | h2
        · rw [h1]; exact mem_insert_self s1 (insert s2 ({z} : Finset V))
        · rw [h2]; exact mem_insert_of_mem (mem_insert_self s2 ({z} : Finset V))
      · rw [hwz]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))
    have hle := card_le_card hsub
    have hs3 : ({s1, s2, z} : Finset V).card ≤ 3 := by
      have c1 := card_insert_le s1 (insert s2 ({z} : Finset V))
      have c2 := card_insert_le s2 ({z} : Finset V)
      rw [card_singleton] at c2; omega
    have hdeg : 4 ≤ (G.neighborFinset g).card := by
      have hgz_ne : g ≠ z := fun h => hzF (h ▸ hg)
      rw [G.card_neighborFinset_eq_degree]; exact hrest g hgz_ne
    omega
  obtain ⟨y, hy⟩ := hgF_nonempty
  have hyF : y ∈ F := (Finset.mem_inter.mp hy).2
  have hgy : G.Adj g y := (G.mem_neighborFinset g y).mp (Finset.mem_inter.mp hy).1
  have hy_ne_v : y ≠ v := fun h => hvg (h ▸ hgy).symm
  -- v ≁ y (else connector level 1)
  have hvy' : ¬ G.Adj v y := by
    intro hvy
    have hnot := fun h : (G.Adj y s1 ∨ G.Adj y s2 ∨ G.Adj y z ∨ G.Adj y g ∨
        (¬ G.Adj y s1 ∧ ¬ G.Adj y s2 ∧ ¬ G.Adj y z ∧ ∃ x, x ∈ F ∧ G.Adj y x ∧
          (G.Adj x s1 ∨ G.Adj x s2 ∨ G.Adj x z ∨ G.Adj x g))) => hno ⟨y, hyF, hvy, h⟩
    exact hnot (Or.inr (Or.inr (Or.inr (Or.inl hgy.symm))))
  -- every neighbour a of v satisfies a ≁ y (else connector level 2)
  have hNv_ny : ∀ a ∈ F, G.Adj v a → ¬ G.Adj a y := by
    intro a haF hav_adj hay
    have ha_bad := hNv_bad a haF hav_adj
    have hnot := fun h : (G.Adj a s1 ∨ G.Adj a s2 ∨ G.Adj a z ∨ G.Adj a g ∨
        (¬ G.Adj a s1 ∧ ¬ G.Adj a s2 ∧ ¬ G.Adj a z ∧ ∃ x, x ∈ F ∧ G.Adj a x ∧
          (G.Adj x s1 ∨ G.Adj x s2 ∨ G.Adj x z ∨ G.Adj x g))) => hno ⟨a, haF, hav_adj, h⟩
    exact hnot (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨ha_bad.1, ha_bad.2.1, ha_bad.2.2.1, ⟨y, hyF, hay, Or.inr (Or.inr (Or.inr hgy.symm))⟩⟩))))
  have hM_le2 : ((F.erase v).filter (fun w => ¬ G.Adj v w)).card ≤ 2 := by
    have h := delZ_s4_bad_miss_le G z hrest s1 s2 S hS_eq F hzF hclosed v hv hv_bad.1 hv_bad.2.1 hv_bad.2.2
    rw [hF7] at h
    exact h
  let C : Finset V := insert v (G.neighborFinset v ∩ F)
  have hv_C : v ∈ C := mem_insert_self _ _
  have hg_not_C : g ∉ C := by
    intro h; rw [Finset.mem_insert] at h
    rcases h with hgv | hgN
    · exact g_ne_v hgv
    · exact hvg ((G.mem_neighborFinset v g).mp (Finset.mem_inter.mp hgN).1)
  have hclosed_C : ∀ a ∈ C, ∀ b, G.Adj a b → b ∈ C := by
    intro a ha b hab
    rw [Finset.mem_insert] at ha
    rcases ha with hav | haN
    · have hvab : G.Adj v b := hav ▸ hab
      have hc := hclosed v hv b hvab
      rcases hc with hbF | hbS | hbz
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v b).mpr hvab, hbF⟩)
      · rw [hS_eq] at hbS
        rcases Finset.mem_insert.mp hbS with h1 | h2
        · exact False.elim (hv_bad.1 (h1 ▸ hvab))
        · have h2' : b = s2 := Finset.mem_singleton.mp h2
          exact False.elim (hv_bad.2.1 (h2' ▸ hvab))
      · exact False.elim (hv_bad.2.2 (hbz ▸ hvab))
    · have hav_adj : G.Adj v a := (G.mem_neighborFinset v a).mp (Finset.mem_inter.mp haN).1
      have haF : a ∈ F := (Finset.mem_inter.mp haN).2
      have ha_bad := hNv_bad a haF hav_adj
      have ha_ny : ¬ G.Adj a y := hNv_ny a haF hav_adj
      have hc := hclosed a haF b hab
      rcases hc with hbF | hbS | hbz
      · by_cases hbv : b = v
        · rw [hbv]; exact Finset.mem_insert_self v (G.neighborFinset v ∩ F)
        · have hvb : G.Adj v b := by
            by_contra hvb'
            have hb_bad := hNv_neigh_bad a haF hav_adj b hbF hab
            have hg_ne_b : g ≠ b := by
              rcases hg_good with h1 | h2 | hz
              · exact fun h => hb_bad.1 (h ▸ h1)
              · exact fun h => hb_bad.2.1 (h ▸ h2)
              · exact fun h => hb_bad.2.2.1 (h ▸ hz)
            have hy_ne_b : y ≠ b := fun h => ha_ny (h ▸ hab)
            have hg_in_M : g ∈ (F.erase v).filter (fun w => ¬ G.Adj v w) :=
              Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨g_ne_v, hg⟩, hvg⟩
            have hy_in_M : y ∈ (F.erase v).filter (fun w => ¬ G.Adj v w) :=
              Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hy_ne_v, hyF⟩, hvy'⟩
            have hb_in_M : b ∈ (F.erase v).filter (fun w => ¬ G.Adj v w) :=
              Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hbv, hbF⟩, hvb'⟩
            have htriple : ({g, y, b} : Finset V) ⊆ (F.erase v).filter (fun w => ¬ G.Adj v w) := by
              intro t ht; rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              · exact hg_in_M
              · exact hy_in_M
              · exact hb_in_M
            have hcard3 : ({g, y, b} : Finset V).card = 3 := by
              simp [card_insert_of_notMem, Finset.card_singleton, Finset.mem_singleton,
                hgy.ne, hg_ne_b, hy_ne_b]
            have hle := Finset.card_le_card htriple
            rw [hcard3] at hle
            omega
          exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v b).mpr hvb, hbF⟩)
      · rw [hS_eq] at hbS
        rcases Finset.mem_insert.mp hbS with h1 | h2
        · exact False.elim (ha_bad.1 (h1 ▸ hab))
        · have h2' : b = s2 := Finset.mem_singleton.mp h2
          exact False.elim (ha_bad.2.1 (h2' ▸ hab))
      · exact False.elim (ha_bad.2.2.1 (hbz ▸ hab))
  obtain ⟨a, ha_C, b, hb_not_C, hab⟩ := delZ_s4_exists_edge_leaving G hConn C hv_C hg_not_C
  exact hb_not_C (hclosed_C a ha_C b hab)

end WOWII190
