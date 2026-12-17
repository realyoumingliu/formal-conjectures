import WOWII190.DelZ_SmallDelta_K1
import WOWII190.TreeExt
import WOWII190.Defs

/-!
# `S3_CutVertex.lean` — κ = 1 closure for δ ≥ 3 (0 sorry / 0 axiom)

For every `v`, `3 ≤ G.degree v`, a cut vertex `u` separating `V \ {u}` into two disjoint
nonempty parts `C0, C1` (no cross edges) forces `6 ≤ Ls G`.

Structure (incremental, all 0-sorry):
1. `CompCDS G C u` — the component-level conclusion of `comp_cds_le_sub3`:
   there is `E ⊆ C`, `|E| ≤ |C| - 3`, with `insert u E` connected and dominating `C`.
2. `comp_cds_le_sub3_case1` — the easy case `C ⊆ N(u)` (then `E = ∅`).
3. `s3_cut_vertex_close` — the **assembly theorem**, parameterized by the full component
   lemma `hcomp` (so κ = 1 is fully closed the moment `comp_cds_le_sub3` Cases 2/3 land).
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Component-level CDS conclusion: `E ⊆ C` with `|E| ≤ |C| - 3`, `insert u E` connected
and dominating every vertex of `C`. -/
def CompCDS (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (u : V) : Prop :=
  ∃ E ⊆ C, E.card ≤ C.card - 3 ∧ IsConnectedSet G (insert u E) ∧
    ∀ v ∈ C, ∃ d ∈ insert u E, d ∈ closedN G v

/-- `ReachIn` is monotone in the vertex set. -/
lemma reachIn_mono_sub (G : SimpleGraph V) {C D : Finset V} (h : C ⊆ D) {a b : V} :
    ReachIn G C a b → ReachIn G D a b := by
  rintro ⟨p, hp⟩
  exact ⟨p, fun w hw => h (hp w hw)⟩

/-- **Case 1** of `comp_cds_le_sub3`: if every vertex of `C` is adjacent to `u`, then
`E = ∅` works (`u` alone is a connected dominating set of `C`). -/
theorem comp_cds_le_sub3_case1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u : V) (hCcard : 3 ≤ C.card) (huC : u ∉ C)
    (hsub : C ⊆ G.neighborFinset u) : CompCDS G C u := by
  refine ⟨∅, by simp, ?_, ?_, ?_⟩
  · simp
  · refine ⟨⟨u, by simp⟩, ?_⟩
    intro x hx y hy
    have hx' : x = u := by simpa using hx
    have hy' : y = u := by simpa using hy
    rw [hx', hy']
    exact rIn_refl G ({u} : Finset V) (by simp)
  · intro v hv
    refine ⟨u, by simp, ?_⟩
    dsimp [closedN]
    have hvN : v ∈ G.neighborFinset u := hsub hv
    have hvu : G.Adj v u := ((G.mem_neighborFinset u v).mp hvN).symm
    exact Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hvu)

/-- **Assembly**: κ = 1 with `δ ≥ 3` gives `6 ≤ Ls G`, modulo the component lemma. -/
theorem s3_cut_vertex_close (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hcomp : ∀ (C : Finset V) (u : V), 3 ≤ C.card → u ∉ C → IsConnectedSet G C →
      (∃ x ∈ C, G.Adj u x) → (∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ insert u C).card) →
      CompCDS G C u)
    (u : V) (C0 C1 : Finset V)
    (hC0ne : C0.Nonempty) (hC1ne : C1.Nonempty)
    (hdisj : Disjoint C0 C1)
    (hcover : Finset.univ.erase u = C0 ∪ C1)
    (hnocross : ∀ v ∈ C0, ∀ w ∈ C1, ¬ G.Adj v w)
    (huC0 : ∃ x ∈ C0, G.Adj u x) (huC1 : ∃ x ∈ C1, G.Adj u x)
    (hC0conn : IsConnectedSet G C0) (hC1conn : IsConnectedSet G C1) :
    (6 : ℝ) ≤ Ls G := by
  classical
  have hu_not_union : u ∉ C0 ∪ C1 := by
    have h0 : u ∉ Finset.univ.erase u := by simp
    intro h
    exact h0 (hcover.symm ▸ h)
  have hu_not_C0 : u ∉ C0 := fun h => hu_not_union (Finset.mem_union_left C1 h)
  have hu_not_C1 : u ∉ C1 := fun h => hu_not_union (Finset.mem_union_right C0 h)
  -- neighbourhoods are confined to `{u} ∪ Cᵢ`
  have hNsub0 : ∀ v ∈ C0, G.neighborFinset v ⊆ insert u C0 := by
    intro v hv w hw
    have hwV : w ∈ Finset.univ := Finset.mem_univ w
    by_cases hwu : w = u
    · subst w; exact Finset.mem_insert_self u C0
    · have hwE : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hwu, hwV⟩
      have hwUC : w ∈ C0 ∪ C1 := by rw [← hcover]; exact hwE
      rw [Finset.mem_union] at hwUC
      rcases hwUC with hwC0 | hwC1
      · exact Finset.mem_insert_of_mem hwC0
      · exfalso
        exact hnocross v hv w hwC1 ((G.mem_neighborFinset v w).mp hw)
  have hNsub1 : ∀ v ∈ C1, G.neighborFinset v ⊆ insert u C1 := by
    intro v hv w hw
    have hwV : w ∈ Finset.univ := Finset.mem_univ w
    by_cases hwu : w = u
    · subst w; exact Finset.mem_insert_self u C1
    · have hwE : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hwu, hwV⟩
      have hwUC : w ∈ C0 ∪ C1 := by rw [← hcover]; exact hwE
      rw [Finset.mem_union] at hwUC
      rcases hwUC with hwC0 | hwC1
      · exfalso
        exact hnocross w hwC0 v hv ((G.mem_neighborFinset v w).mp hw).symm
      · exact Finset.mem_insert_of_mem hwC1
  -- each component has at least 3 vertices
  have hC0card : 3 ≤ C0.card := by
    obtain ⟨v, hv⟩ := hC0ne
    have hdeg : 3 ≤ G.degree v := hmin v
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hv_notN : v ∉ G.neighborFinset v :=
      fun h => G.irrefl ((G.mem_neighborFinset v v).mp h)
    have hNsub' : G.neighborFinset v ⊆ (insert u C0).erase v := by
      intro w hw
      exact Finset.mem_erase.mpr ⟨fun hwv => hv_notN (hwv ▸ hw), hNsub0 v hv hw⟩
    have hcard : (G.neighborFinset v).card ≤ ((insert u C0).erase v).card :=
      Finset.card_le_card hNsub'
    have hvIns : v ∈ insert u C0 := Finset.mem_insert_of_mem hv
    have herase : ((insert u C0).erase v).card + 1 = (insert u C0).card :=
      Finset.card_erase_add_one hvIns
    have hins : (insert u C0).card = C0.card + 1 := Finset.card_insert_of_notMem hu_not_C0
    omega
  have hC1card : 3 ≤ C1.card := by
    obtain ⟨v, hv⟩ := hC1ne
    have hdeg : 3 ≤ G.degree v := hmin v
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hv_notN : v ∉ G.neighborFinset v :=
      fun h => G.irrefl ((G.mem_neighborFinset v v).mp h)
    have hNsub' : G.neighborFinset v ⊆ (insert u C1).erase v := by
      intro w hw
      exact Finset.mem_erase.mpr ⟨fun hwv => hv_notN (hwv ▸ hw), hNsub1 v hv hw⟩
    have hcard : (G.neighborFinset v).card ≤ ((insert u C1).erase v).card :=
      Finset.card_le_card hNsub'
    have hvIns : v ∈ insert u C1 := Finset.mem_insert_of_mem hv
    have herase : ((insert u C1).erase v).card + 1 = (insert u C1).card :=
      Finset.card_erase_add_one hvIns
    have hins : (insert u C1).card = C1.card + 1 := Finset.card_insert_of_notMem hu_not_C1
    omega
  -- min degree ≥ 3 into `{u} ∪ Cᵢ`
  have hC0nei : ∀ v ∈ C0, 3 ≤ (G.neighborFinset v ∩ insert u C0).card := by
    intro v hv
    have hdeg : 3 ≤ G.degree v := hmin v
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hInter : G.neighborFinset v ∩ insert u C0 = G.neighborFinset v := by
      ext w; exact ⟨fun h => (Finset.mem_inter.mp h).1, fun h => Finset.mem_inter.mpr ⟨h, hNsub0 v hv h⟩⟩
    have hcardN : (G.neighborFinset v).card = (G.neighborFinset v ∩ insert u C0).card := by
      rw [hInter]
    rw [hcardN] at hdeg
    exact hdeg
  have hC1nei : ∀ v ∈ C1, 3 ≤ (G.neighborFinset v ∩ insert u C1).card := by
    intro v hv
    have hdeg : 3 ≤ G.degree v := hmin v
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hInter : G.neighborFinset v ∩ insert u C1 = G.neighborFinset v := by
      ext w; exact ⟨fun h => (Finset.mem_inter.mp h).1, fun h => Finset.mem_inter.mpr ⟨h, hNsub1 v hv h⟩⟩
    have hcardN : (G.neighborFinset v).card = (G.neighborFinset v ∩ insert u C1).card := by
      rw [hInter]
    rw [hcardN] at hdeg
    exact hdeg
  -- apply the component lemma on both sides
  obtain ⟨E0, hE0sub, hE0card, hE0conn, hE0dom⟩ :=
    hcomp C0 u hC0card hu_not_C0 hC0conn huC0 hC0nei
  obtain ⟨E1, hE1sub, hE1card, hE1conn, hE1dom⟩ :=
    hcomp C1 u hC1card hu_not_C1 hC1conn huC1 hC1nei
  let D : Finset V := insert u (E0 ∪ E1)
  have hE0subD : insert u E0 ⊆ D := by
    intro z hz
    rcases Finset.mem_insert.mp hz with hzu | hzE0
    · rw [hzu]; exact Finset.mem_insert_self u (E0 ∪ E1)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left E1 hzE0)
  have hE1subD : insert u E1 ⊆ D := by
    intro z hz
    rcases Finset.mem_insert.mp hz with hzu | hzE1
    · rw [hzu]; exact Finset.mem_insert_self u (E0 ∪ E1)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right E0 hzE1)
  -- D is connected: everything reaches u inside D
  have hreach_u : ∀ x ∈ D, ReachIn G D x u := by
    intro x hx
    dsimp [D] at hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hxE
    · exact rIn_refl G D (by simp [D])
    · rw [Finset.mem_union] at hxE
      rcases hxE with hxE0 | hxE1
      · have hx0 : x ∈ insert u E0 := Finset.mem_insert_of_mem hxE0
        have hre : ReachIn G (insert u E0) x u :=
          hE0conn.2 x hx0 u (Finset.mem_insert_self u E0)
        exact reachIn_mono_sub G hE0subD hre
      · have hx1 : x ∈ insert u E1 := Finset.mem_insert_of_mem hxE1
        have hre : ReachIn G (insert u E1) x u :=
          hE1conn.2 x hx1 u (Finset.mem_insert_self u E1)
        exact reachIn_mono_sub G hE1subD hre
  have hDconn : IsConnectedSet G D := by
    refine ⟨⟨u, by simp [D]⟩, ?_⟩
    intro x hx y hy
    exact rIn_trans G D (hreach_u x hx) (rIn_symm G D (hreach_u y hy))
  -- D dominates all of V
  have hDdom : IsDomSet G D := by
    intro v
    have hvV : v ∈ Finset.univ := Finset.mem_univ v
    by_cases hvu : v = u
    · subst v
      refine ⟨u, by simp [D], ?_⟩
      dsimp [closedN]
      exact Finset.mem_insert_self u (G.neighborFinset u)
    · have hvE : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hvu, hvV⟩
      have hvUC : v ∈ C0 ∪ C1 := by rw [← hcover]; exact hvE
      rw [Finset.mem_union] at hvUC
      rcases hvUC with hvC0 | hvC1
      · obtain ⟨d, hd0, hdclosed⟩ := hE0dom v hvC0
        exact ⟨d, hE0subD hd0, hdclosed⟩
      · obtain ⟨d, hd1, hdclosed⟩ := hE1dom v hvC1
        exact ⟨d, hE1subD hd1, hdclosed⟩
  -- size bound: |D| ≤ n - 6
  have hDcard : D.card ≤ Fintype.card V - 6 := by
    have hC0C1 : C0.card + C1.card = Fintype.card V - 1 := by
      have huc : (C0 ∪ C1).card = C0.card + C1.card := Finset.card_union_of_disjoint hdisj
      have hEcard : (Finset.univ.erase u).card = C0.card + C1.card := by
        rw [hcover, huc]
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at hEcard
      omega
    dsimp [D]
    calc (insert u (E0 ∪ E1)).card ≤ (E0 ∪ E1).card + 1 := Finset.card_insert_le u (E0 ∪ E1)
      _ ≤ E0.card + E1.card + 1 := Nat.add_le_add_right (Finset.card_union_le E0 E1) 1
      _ ≤ (C0.card - 3) + (C1.card - 3) + 1 := by omega
      _ = Fintype.card V - 6 := by omega
  have h6le : (6 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
    have hC0C1 : C0.card + C1.card = Fintype.card V - 1 := by
      have huc : (C0 ∪ C1).card = C0.card + C1.card := Finset.card_union_of_disjoint hdisj
      have hEcard : (Finset.univ.erase u).card = C0.card + C1.card := by rw [hcover, huc]
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at hEcard
      omega
    have hn : 6 ≤ Fintype.card V := by omega
    have hnat : 6 ≤ Fintype.card V - D.card := by omega
    exact_mod_cast hnat
  exact h6le.trans (ls_ge_of_cds G D hDconn hDdom)

end WOWII190
