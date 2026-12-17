import WOWII190.R38_S4_K1_NotUZ20

/-!
# `R38_S4_K1_NotUZ21.lean` — proof of `K11NoGoodEdgeHub`

Session 15.  Proves the residual hypothesis `K11NoGoodEdgeHub` (E2) of `NotUZ20`,
hence `K11CDS_proved`, `K11Kernel_proved`, and the `(3,11)` / `(11,3)` sockets
without any remaining hypothesis.

No sorry, no custom axioms, no `native_decide`.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

universe u

variable {W : Type*} [Fintype W] [DecidableEq W]

section NGData

variable (H : SimpleGraph W) [DecidableRel H.Adj]

/-- `A` = set of vertices of degree `≥ 4` (the "high" vertices). -/
def ngA : Finset W := Finset.univ.filter (fun v => 4 ≤ H.degree v)

/-- `B` = set of vertices of degree exactly `3`. -/
def ngB : Finset W := Finset.univ.filter (fun v => H.degree v = 3)

/-- number of `B`-neighbours of `b`. -/
def ngdB (b : W) : Nat := ((H.neighborFinset b) ∩ ngB H).card

/-- `T` = twin vertices of `B`: vertices of `B` with exactly one `B`-neighbour. -/
def ngT : Finset W := (ngB H).filter (fun b => ngdB H b = 1)

/-- `M = B ∖ T`: the `B`-vertices with `≥ 2` `B`-neighbours. -/
def ngM : Finset W := (ngB H) \ (ngT H)

lemma mem_ngA {x : W} : x ∈ ngA H ↔ 4 ≤ H.degree x := by
  simp [ngA]

lemma mem_ngB {x : W} : x ∈ ngB H ↔ H.degree x = 3 := by
  simp [ngB]

lemma mem_ngT {x : W} :
    x ∈ ngT H ↔ x ∈ ngB H ∧ ((H.neighborFinset x) ∩ ngB H).card = 1 := by
  simp [ngT, ngdB]

lemma mem_ngM {x : W} : x ∈ ngM H ↔ x ∈ ngB H ∧ x ∉ ngT H := by
  simp [ngM]

lemma ngT_subset_ngB : ngT H ⊆ ngB H := by
  intro x hx
  exact (mem_ngT H).mp hx |>.1

lemma card_neighborFinset {x : W} :
    (H.neighborFinset x).card = H.degree x :=
  H.card_neighborFinset_eq_degree x

/-- Under `δ ≥ 3` and `Δ ≤ 5` every vertex lies in `A ∪ B`. -/
lemma mem_ngA_or_ngB {x : W} (hmin : ∀ x, 3 ≤ H.degree x)
    (hle5 : ∀ x, H.degree x ≤ 5) : x ∈ ngA H ∨ x ∈ ngB H := by
  by_cases h : 4 ≤ H.degree x
  · exact Or.inl ((mem_ngA H).mpr h)
  · right
    exact (mem_ngB H).mpr (by have := hmin x; have := hle5 x; omega)

lemma disjoint_ngA_ngB : Disjoint (ngA H) (ngB H) := by
  rw [Finset.disjoint_iff_ne]
  intro a ha b hb hab
  subst hab
  have h1 := (mem_ngA H).mp ha
  have h2 := (mem_ngB H).mp hb
  omega

lemma ngA_union_ngB (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5) :
    ngA H ∪ ngB H = Finset.univ := by
  ext x
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  exact mem_ngA_or_ngB H hmin hle5

lemma card_ngA_add_card_ngB (hmin : ∀ x, 3 ≤ H.degree x)
    (hle5 : ∀ x, H.degree x ≤ 5) (hcard : Fintype.card W = 11) :
    (ngA H).card + (ngB H).card = 11 := by
  have hu := ngA_union_ngB H hmin hle5
  have h := Finset.card_union_of_disjoint (disjoint_ngA_ngB H)
  rw [hu, Finset.card_univ, hcard] at h
  omega

/-- `B ∖ T` card. -/
lemma card_ngM : (ngM H).card = (ngB H).card - (ngT H).card := by
  have h := Finset.card_sdiff_add_card_eq_card (ngT_subset_ngB H)
  change (ngB H \ ngT H).card = _
  omega

/-- The neighbour finset splits as `A`-neighbours plus `B`-neighbours. -/
lemma card_neighbor_split (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (x : W) :
    H.degree x = ((H.neighborFinset x) ∩ ngA H).card + ((H.neighborFinset x) ∩ ngB H).card := by
  have hun : (H.neighborFinset x ∩ ngA H) ∪ (H.neighborFinset x ∩ ngB H)
      = H.neighborFinset x := by
    ext y
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hy
      rcases mem_ngA_or_ngB H hmin hle5 (x := y) with h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
  have hdisj : Disjoint (H.neighborFinset x ∩ ngA H) (H.neighborFinset x ∩ ngB H) := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab
    subst hab
    exact Finset.disjoint_iff_ne.mp (disjoint_ngA_ngB H) a (Finset.mem_inter.mp ha).2 a
      (Finset.mem_inter.mp hb).2 rfl
  have hc := Finset.card_union_of_disjoint hdisj
  rw [hun] at hc
  rw [← hc, card_neighborFinset]

/-! ### Structural lemmas -/

/-- **(F1)** An edge at a vertex of degree `≥ 4` has a common neighbour of degree `3`. -/
lemma common_deg3_of_adj (hmin : ∀ x, 3 ≤ H.degree x)
    (hno : ∀ x y, ¬ GoodEdge H x y) {x y : W} (hxy : H.Adj x y)
    (hx4 : 4 ≤ H.degree x) :
    ∃ z, H.Adj x z ∧ H.Adj y z ∧ H.degree z = 3 := by
  by_contra hcon
  push_neg at hcon
  apply hno x y
  refine ⟨hxy, ?_, ?_⟩
  · intro z hz1 hz2
    have h := hcon z hz1 hz2
    have := hmin z
    omega
  · set S : Finset W := ((H.neighborFinset x ∪ H.neighborFinset y).erase x).erase y with hS
    have h1 : (H.neighborFinset x).erase y ⊆ S := by
      intro w hw
      rw [Finset.mem_erase] at hw
      obtain ⟨hwy, hwN⟩ := hw
      have hwx : w ≠ x := fun h => by
        rw [h] at hwN
        exact H.irrefl ((H.mem_neighborFinset x x).mp hwN)
      rw [hS]
      simp only [Finset.mem_erase, Finset.mem_union]
      exact ⟨hwy, hwx, Or.inl hwN⟩
    have hcy : y ∈ H.neighborFinset x := (H.mem_neighborFinset x y).mpr hxy
    have hcl := Finset.card_le_card h1
    rw [Finset.card_erase_of_mem hcy] at hcl
    rw [card_neighborFinset] at hcl
    omega

/-- **(F2)** Every `B`-vertex has a `B`-neighbour. -/
lemma exists_Bnbr_of_mem_ngB (hmin : ∀ x, 3 ≤ H.degree x)
    (hle5 : ∀ x, H.degree x ≤ 5) (hno : ∀ x y, ¬ GoodEdge H x y)
    {b : W} (hb : b ∈ ngB H) : ∃ b' ∈ ngB H, H.Adj b b' := by
  by_contra hcon
  push_neg at hcon
  have hdeg : H.degree b = 3 := (mem_ngB H).mp hb
  have hcard : (H.neighborFinset b).card = 3 := by rw [card_neighborFinset, hdeg]
  have hpos : (H.neighborFinset b).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨y, hy⟩ := hpos
  have hby : H.Adj b y := (H.mem_neighborFinset b y).mp hy
  have hyB : y ∉ ngB H := by
    intro hyB
    exact hcon y hyB hby
  have hy4 : 4 ≤ H.degree y := by
    rcases mem_ngA_or_ngB H hmin hle5 (x := y) with h | h
    · exact (mem_ngA H).mp h
    · exact absurd h hyB
  apply hno b y
  refine ⟨hby, ?_, ?_⟩
  · intro z hz1 hz2
    have hzB : z ∉ ngB H := by
      intro hzB
      exact hcon z hzB hz1
    rcases mem_ngA_or_ngB H hmin hle5 (x := z) with h | h
    · exact (mem_ngA H).mp h
    · exact absurd h hzB
  · set S : Finset W := ((H.neighborFinset b ∪ H.neighborFinset y).erase b).erase y with hS
    have h1 : (H.neighborFinset y).erase b ⊆ S := by
      intro w hw
      rw [Finset.mem_erase] at hw
      obtain ⟨hwb, hwN⟩ := hw
      have hwy : w ≠ y := fun h => by
        rw [h] at hwN
        exact H.irrefl ((H.mem_neighborFinset y y).mp hwN)
      rw [hS]
      simp only [Finset.mem_erase, Finset.mem_union]
      exact ⟨hwy, hwb, Or.inr hwN⟩
    have hcy : b ∈ H.neighborFinset y := (H.mem_neighborFinset y b).mpr (by rwa [SimpleGraph.adj_comm])
    have hcl := Finset.card_le_card h1
    rw [Finset.card_erase_of_mem hcy, card_neighborFinset] at hcl
    omega

/-- **(F1')** An edge between `x ∈ A` and `b ∈ B` has a common `B`-neighbour. -/
lemma exists_commonB_of_adj_A_B (hmin : ∀ x, 3 ≤ H.degree x)
    (hno : ∀ x y, ¬ GoodEdge H x y) {x b : W} (hx : x ∈ ngA H)
    (hxb : H.Adj x b) : ∃ z ∈ ngB H, H.Adj x z ∧ H.Adj b z := by
  obtain ⟨z, hxz, hbz, hzdeg⟩ := common_deg3_of_adj H hmin hno hxb ((mem_ngA H).mp hx)
  exact ⟨z, (mem_ngB H).mpr hzdeg, hxz, hbz⟩

/-! ### Twin vertices (`T`) -/

lemma twin_exists_unique {b : W} (hb : b ∈ ngT H) :
    ∃ b' : W, b' ∈ ngB H ∧ H.Adj b b' ∧ ∀ z, z ∈ ngB H → H.Adj b z → z = b' := by
  have h1 : ((H.neighborFinset b) ∩ ngB H).card = 1 := ((mem_ngT H).mp hb).2
  obtain ⟨b', hb'⟩ := Finset.card_eq_one.mp h1
  have hmem : b' ∈ (H.neighborFinset b) ∩ ngB H := by rw [hb']; simp
  have hb'B : b' ∈ ngB H := (Finset.mem_inter.mp hmem).2
  have hb'adj : H.Adj b b' := (H.mem_neighborFinset b b').mp (Finset.mem_inter.mp hmem).1
  refine ⟨b', hb'B, hb'adj, ?_⟩
  intro z hzB hzb
  have hzm : z ∈ (H.neighborFinset b) ∩ ngB H :=
    Finset.mem_inter.mpr ⟨(H.mem_neighborFinset b z).mpr hzb, hzB⟩
  rw [hb'] at hzm
  simpa using hzm

/-- The twin partner of `b ∈ T`. -/
noncomputable def Hpartner (b : W) : W :=
  if h : b ∈ ngT H then Classical.choose (twin_exists_unique H h) else b

lemma partner_spec {b : W} (hb : b ∈ ngT H) :
    Hpartner H b ∈ ngB H ∧ H.Adj b (Hpartner H b) ∧
      ∀ z, z ∈ ngB H → H.Adj b z → z = Hpartner H b := by
  unfold Hpartner
  rw [dif_pos hb]
  exact Classical.choose_spec (twin_exists_unique H hb)

/-- The key twin lemma: for `b ∈ T` with partner `b'`,
`N(b') ∖ {b} = N(b) ∖ {b'}` has `2` elements, all in `A`. -/
lemma twin_erase_eq (hmin : ∀ x, 3 ≤ H.degree x)
    (hle5 : ∀ x, H.degree x ≤ 5) (hno : ∀ x y, ¬ GoodEdge H x y)
    {b : W} (hb : b ∈ ngT H) :
    (H.neighborFinset (Hpartner H b)).erase b = (H.neighborFinset b).erase (Hpartner H b)
    ∧ (H.neighborFinset b).erase (Hpartner H b) ⊆ ngA H
    ∧ ((H.neighborFinset b).erase (Hpartner H b)).card = 2 := by
  obtain ⟨hb'B, hbb', huniq⟩ := partner_spec H hb
  have hbdeg : H.degree b = 3 := (mem_ngB H).mp ((mem_ngT H).mp hb).1
  have hb'deg : H.degree (Hpartner H b) = 3 := (mem_ngB H).mp hb'B
  have hb'mem : Hpartner H b ∈ H.neighborFinset b :=
    (H.mem_neighborFinset b _).mpr hbb'
  have hbmem : b ∈ H.neighborFinset (Hpartner H b) :=
    (H.mem_neighborFinset _ b).mpr (by rwa [SimpleGraph.adj_comm])
  have hcardb : ((H.neighborFinset b).erase (Hpartner H b)).card = 2 := by
    rw [Finset.card_erase_of_mem hb'mem, card_neighborFinset, hbdeg]
  have hcardb' : ((H.neighborFinset (Hpartner H b)).erase b).card = 2 := by
    rw [Finset.card_erase_of_mem hbmem, card_neighborFinset, hb'deg]
  -- the edge is not good; common neighbours have degree ≥ 4
  have hgood : ¬ GoodEdge H b (Hpartner H b) := hno b (Hpartner H b)
  have hcommon : ∀ z, H.Adj b z → H.Adj (Hpartner H b) z → 4 ≤ H.degree z := by
    intro z hz1 hz2
    have hzB : z ∉ ngB H := by
      intro hzB
      have := huniq z hzB hz1
      rw [this] at hz2
      exact H.irrefl hz2
    rcases mem_ngA_or_ngB H hmin hle5 (x := z) with h | h
    · exact (mem_ngA H).mp h
    · exact absurd h hzB
  have hSle : (((H.neighborFinset b ∪ H.neighborFinset (Hpartner H b)).erase b).erase
      (Hpartner H b)).card ≤ 2 := by
    by_contra hcon
    push_neg at hcon
    exact hgood ⟨hbb', hcommon, hcon⟩
  have hS_eq : ((H.neighborFinset b ∪ H.neighborFinset (Hpartner H b)).erase b).erase
      (Hpartner H b)
      = (H.neighborFinset b).erase (Hpartner H b)
        ∪ (H.neighborFinset (Hpartner H b)).erase b := by
    ext w
    constructor
    · intro hw
      simp only [Finset.mem_erase, Finset.mem_union] at hw ⊢
      obtain ⟨h1, h2, h3⟩ := hw
      rcases h3 with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h2, h⟩
    · intro hw
      simp only [Finset.mem_erase, Finset.mem_union] at hw ⊢
      rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hwb : w ≠ b := fun hh => by
          rw [hh] at h2
          exact H.irrefl ((H.mem_neighborFinset b b).mp h2)
        exact ⟨h1, hwb, Or.inl h2⟩
      · have hwb' : w ≠ Hpartner H b := fun hh => by
          rw [hh] at h2
          exact H.irrefl ((H.mem_neighborFinset (Hpartner H b) (Hpartner H b)).mp h2)
        exact ⟨hwb', h1, Or.inr h2⟩
  rw [hS_eq] at hSle
  have hsub1 : (H.neighborFinset b).erase (Hpartner H b) ⊆
      (H.neighborFinset b).erase (Hpartner H b)
        ∪ (H.neighborFinset (Hpartner H b)).erase b := Finset.subset_union_left
  have hcard_union : ((H.neighborFinset b).erase (Hpartner H b)
      ∪ (H.neighborFinset (Hpartner H b)).erase b).card = 2 := by
    have h1 := Finset.card_le_card hsub1
    omega
  have hsub2 : (H.neighborFinset (Hpartner H b)).erase b ⊆
      (H.neighborFinset b).erase (Hpartner H b)
        ∪ (H.neighborFinset (Hpartner H b)).erase b := Finset.subset_union_right
  have hA1 : (H.neighborFinset b).erase (Hpartner H b)
      = (H.neighborFinset b).erase (Hpartner H b)
        ∪ (H.neighborFinset (Hpartner H b)).erase b := by
    apply Finset.eq_of_subset_of_card_le hsub1
    omega
  have hA2 : (H.neighborFinset (Hpartner H b)).erase b
      = (H.neighborFinset b).erase (Hpartner H b)
        ∪ (H.neighborFinset (Hpartner H b)).erase b := by
    apply Finset.eq_of_subset_of_card_le hsub2
    omega
  have heq : (H.neighborFinset b).erase (Hpartner H b)
      = (H.neighborFinset (Hpartner H b)).erase b := hA1.trans hA2.symm
  refine ⟨heq.symm, ?_, hcardb⟩
  intro w hw
  rw [Finset.mem_erase] at hw
  obtain ⟨hwb', hwN⟩ := hw
  have hwB : w ∉ ngB H := by
    intro hwB
    have : w ∈ (H.neighborFinset b) ∩ ngB H :=
      Finset.mem_inter.mpr ⟨hwN, hwB⟩
    have hc : ((H.neighborFinset b) ∩ ngB H).card = 1 := ((mem_ngT H).mp hb).2
    obtain ⟨c, hc'⟩ := Finset.card_eq_one.mp hc
    rw [hc'] at this
    have hwc : w = c := by simpa using this
    have hcB : c ∈ ngB H := by
      have hcm : c ∈ (H.neighborFinset b) ∩ ngB H := by rw [hc']; simp
      exact (Finset.mem_inter.mp hcm).2
    have hcadj : H.Adj b c := by
      have hcm : c ∈ (H.neighborFinset b) ∩ ngB H := by rw [hc']; simp
      exact (H.mem_neighborFinset b c).mp (Finset.mem_inter.mp hcm).1
    have hceq : c = Hpartner H b := huniq c hcB hcadj
    exact hwb' (hwc.trans hceq)
  rcases mem_ngA_or_ngB H hmin hle5 (x := w) with h | h
  · exact h
  · exact absurd h hwB

lemma twin_partner_mem (hmin : ∀ x, 3 ≤ H.degree x)
    (hle5 : ∀ x, H.degree x ≤ 5) (hno : ∀ x y, ¬ GoodEdge H x y)
    {b : W} (hb : b ∈ ngT H) : Hpartner H b ∈ ngT H := by
  obtain ⟨hb'B, hbb', huniq⟩ := partner_spec H hb
  have hbmem : b ∈ (H.neighborFinset (Hpartner H b)) ∩ ngB H :=
    Finset.mem_inter.mpr ⟨(H.mem_neighborFinset _ b).mpr (by rwa [SimpleGraph.adj_comm]),
      ((mem_ngT H).mp hb).1⟩
  have hsub : (H.neighborFinset (Hpartner H b)) ∩ ngB H ⊆ {b} := by
    intro z hz
    rw [Finset.mem_singleton]
    obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
    have hzadj : H.Adj (Hpartner H b) z := (H.mem_neighborFinset _ z).mp hz1
    have hzeq := twin_erase_eq H hmin hle5 hno hb
    -- z = b or z is in A
    by_contra hzb
    have hzmem : z ∈ (H.neighborFinset (Hpartner H b)).erase b := by
      rw [Finset.mem_erase]; exact ⟨hzb, hz1⟩
    rw [hzeq.1] at hzmem
    have hzA := hzeq.2.1 hzmem
    have h4 := (mem_ngA H).mp hzA
    have h3 := (mem_ngB H).mp hz2
    omega
  have hcard1 : ((H.neighborFinset (Hpartner H b)) ∩ ngB H).card = 1 := by
    have hge := Finset.card_le_card hsub
    have hpos : 0 < ((H.neighborFinset (Hpartner H b)) ∩ ngB H).card :=
      Finset.card_pos.mpr ⟨b, hbmem⟩
    rw [Finset.card_singleton] at hge
    omega
  exact (mem_ngT H).mpr ⟨hb'B, hcard1⟩

lemma partner_self (hmin : ∀ x, 3 ≤ H.degree x)
    (hle5 : ∀ x, H.degree x ≤ 5) (hno : ∀ x y, ¬ GoodEdge H x y)
    {b : W} (hb : b ∈ ngT H) : Hpartner H (Hpartner H b) = b := by
  have hb'T := twin_partner_mem H hmin hle5 hno hb
  obtain ⟨hcB, hbc, huniq⟩ := partner_spec H hb'T
  have hbB : b ∈ ngB H := ((mem_ngT H).mp hb).1
  have hadj : H.Adj (Hpartner H b) b := by
    rw [SimpleGraph.adj_comm]
    exact (partner_spec H hb).2.1
  exact (huniq b hbB hadj).symm

lemma partner_ne (hno : ∀ x y, ¬ GoodEdge H x y) {b : W} (hb : b ∈ ngT H) :
    Hpartner H b ≠ b := by
  intro h
  have hadj := (partner_spec H hb).2.1
  rw [h] at hadj
  exact H.irrefl hadj

/-- A twin vertex has exactly `2` `A`-neighbours. -/
lemma twin_A_card (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    {b : W} (hb : b ∈ ngB H) :
    ((H.neighborFinset b) ∩ ngA H).card + ((H.neighborFinset b) ∩ ngB H).card = 3 := by
  rw [← card_neighbor_split H hmin hle5 b, (mem_ngB H).mp hb]

/-- `M = B ∖ T` is closed under `B`-adjacency. -/
lemma M_closed (hmin : ∀ x, 3 ≤ H.degree x)
    (hle5 : ∀ x, H.degree x ≤ 5) (hno : ∀ x y, ¬ GoodEdge H x y)
    {b z : W} (hb : b ∈ ngM H) (hbz : H.Adj b z) (hzB : z ∈ ngB H) : z ∈ ngM H := by
  rw [mem_ngM]
  refine ⟨hzB, ?_⟩
  intro hzT
  have hz'T := twin_partner_mem H hmin hle5 hno hzT
  obtain ⟨hcB, hzc, huniq⟩ := partner_spec H hzT
  have hbB : b ∈ ngB H := (mem_ngM H).mp hb |>.1
  have hadj : H.Adj z b := by rwa [SimpleGraph.adj_comm]
  have hbeq : b = Hpartner H z := huniq b hbB hadj
  have hbT : b ∈ ngT H := by rw [hbeq]; exact hz'T
  exact (mem_ngM H).mp hb |>.2 hbT

/-- Every `M`-vertex has `≥ 2` `B`-neighbours. -/
lemma dB_ge2 (hmin : ∀ x, 3 ≤ H.degree x)
    (hle5 : ∀ x, H.degree x ≤ 5) (hno : ∀ x y, ¬ GoodEdge H x y)
    {b : W} (hb : b ∈ ngM H) : 2 ≤ ((H.neighborFinset b) ∩ ngB H).card := by
  by_contra hcon
  push_neg at hcon
  have hbB : b ∈ ngB H := (mem_ngM H).mp hb |>.1
  obtain ⟨b', hb'B, hbb'⟩ := exists_Bnbr_of_mem_ngB H hmin hle5 hno hbB
  have hpos : 0 < ((H.neighborFinset b) ∩ ngB H).card :=
    Finset.card_pos.mpr ⟨b', Finset.mem_inter.mpr ⟨(H.mem_neighborFinset b b').mpr hbb', hb'B⟩⟩
  have hc1 : ((H.neighborFinset b) ∩ ngB H).card = 1 := by omega
  have hbT : b ∈ ngT H := (mem_ngT H).mpr ⟨hbB, hc1⟩
  exact (mem_ngM H).mp hb |>.2 hbT

/-! ### Counting degrees -/

/-- number of `A`-neighbours of `x`. -/
def ngα (x : W) : Nat := ((H.neighborFinset x) ∩ ngA H).card

/-- number of `B`-neighbours of `x`. -/
def ngβ (x : W) : Nat := ((H.neighborFinset x) ∩ ngB H).card

/-- number of twin (`T`) neighbours of `x`. -/
def ngτ (x : W) : Nat := ((H.neighborFinset x) ∩ ngT H).card

/-- number of `M`-neighbours of `x`. -/
def ngu (x : W) : Nat := ((H.neighborFinset x) ∩ ngM H).card

lemma A_ne_B {a b : W} (ha : a ∈ ngA H) (hb : b ∈ ngB H) : a ≠ b :=
  fun h => (Finset.disjoint_iff_ne.mp (disjoint_ngA_ngB H)) a ha b hb h

lemma B_ne_A {a b : W} (ha : a ∈ ngA H) (hb : b ∈ ngB H) : b ≠ a :=
  (A_ne_B H ha hb).symm

lemma deg_eq_alpha_add_beta (hmin : ∀ x, 3 ≤ H.degree x)
    (hle5 : ∀ x, H.degree x ≤ 5) (x : W) :
    H.degree x = ngα H x + ngβ H x :=
  card_neighbor_split H hmin hle5 x

/-- `B`-neighbours split into `T` and `M`. -/
lemma beta_split (x : W) : ngβ H x = ngτ H x + ngu H x := by
  have hun : (H.neighborFinset x ∩ ngT H) ∪ (H.neighborFinset x ∩ ngM H)
      = H.neighborFinset x ∩ ngB H := by
    ext y
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, (ngT_subset_ngB H) h2⟩
      · exact ⟨h1, ((mem_ngM H).mp h2).1⟩
    · rintro ⟨h1, h2⟩
      by_cases ht : y ∈ ngT H
      · exact Or.inl ⟨h1, ht⟩
      · exact Or.inr ⟨h1, (mem_ngM H).mpr ⟨h2, ht⟩⟩
  have hdisj : Disjoint (H.neighborFinset x ∩ ngT H) (H.neighborFinset x ∩ ngM H) := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab
    subst hab
    have hT : a ∈ ngT H := (Finset.mem_inter.mp ha).2
    have hM : a ∈ ngM H := (Finset.mem_inter.mp hb).2
    exact ((mem_ngM H).mp hM).2 hT
  have hc := Finset.card_union_of_disjoint hdisj
  rw [hun] at hc
  simp only [ngβ, ngτ, ngu]
  omega

/-- For a twin `b ∈ T` and a vertex `x ∉ B`, adjacency is preserved by the partner map. -/
lemma adj_partner (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hno : ∀ x y, ¬ GoodEdge H x y) {b x : W} (hb : b ∈ ngT H)
    (hxB : x ∉ ngB H) :
    H.Adj (Hpartner H b) x ↔ H.Adj b x := by
  have hte := twin_erase_eq H hmin hle5 hno hb
  have hxne_b : x ≠ b := fun h => hxB (by rw [h]; exact ((mem_ngT H).mp hb).1)
  have hpartB : Hpartner H b ∈ ngB H := (partner_spec H hb).1
  have hxne_p : x ≠ Hpartner H b := fun h => hxB (by rw [h]; exact hpartB)
  constructor
  · intro hadj
    have hmem : x ∈ (H.neighborFinset (Hpartner H b)).erase b :=
      Finset.mem_erase.mpr ⟨hxne_b, (H.mem_neighborFinset _ x).mpr hadj⟩
    rw [hte.1] at hmem
    exact (H.mem_neighborFinset b x).mp (Finset.mem_erase.mp hmem).2
  · intro hadj
    have hmem : x ∈ (H.neighborFinset b).erase (Hpartner H b) :=
      Finset.mem_erase.mpr ⟨hxne_p, (H.mem_neighborFinset b x).mpr hadj⟩
    rw [← hte.1] at hmem
    exact (H.mem_neighborFinset (Hpartner H b) x).mp (Finset.mem_erase.mp hmem).2

/-- A fixed-point-free involution on a finite set yields an even cardinality. -/
lemma card_even_of_invol {α : Type*} [DecidableEq α] (f : α → α) (P : Finset α)
    (hP : ∀ a ∈ P, f a ∈ P) (hf : ∀ a ∈ P, f (f a) = a)
    (hne : ∀ a ∈ P, f a ≠ a) : ∃ k, P.card = 2 * k := by
  induction h : P.card using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_cases hP0 : P.Nonempty
    · obtain ⟨a, ha⟩ := hP0
      have hfa : f a ∈ P := hP a ha
      have hne1 : f a ≠ a := hne a ha
      set Q : Finset α := (P.erase a).erase (f a) with hQ
      have hQclose : ∀ b ∈ Q, f b ∈ Q := by
        intro b hb
        rw [hQ, Finset.mem_erase, Finset.mem_erase] at hb ⊢
        obtain ⟨hbfa, hba, hbP⟩ := hb
        refine ⟨?_, ?_, hP b hbP⟩
        · intro h
          have hfb : f (f b) = f (f a) := by rw [h]
          rw [hf b hbP, hf a ha] at hfb
          exact hba hfb
        · intro h
          have hh : f (f b) = f a := by rw [h]
          rw [hf b hbP] at hh
          exact hbfa hh
      have hQlt : Q.card < n := by
        have h1 : P.card = (P.erase a).card + 1 := by
          rw [Finset.card_erase_add_one ha]
        have h2 : (P.erase a).card = Q.card + 1 := by
          rw [hQ, Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hne1, hfa⟩)]
        omega
      have hmemP : ∀ b ∈ Q, b ∈ P := by
        intro b hb
        rw [hQ, Finset.mem_erase, Finset.mem_erase] at hb
        exact hb.2.2
      have hQf : ∀ b ∈ Q, f (f b) = b := fun b hb => hf b (hmemP b hb)
      have hQne : ∀ b ∈ Q, f b ≠ b := fun b hb => hne b (hmemP b hb)
      obtain ⟨k, hk⟩ := ih Q.card hQlt Q hQclose hQf hQne rfl
      have hcardQ : P.card = Q.card + 2 := by
        have h1 : P.card = (P.erase a).card + 1 := by
          rw [Finset.card_erase_add_one ha]
        have h2 : (P.erase a).card = Q.card + 1 := by
          rw [hQ, Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hne1, hfa⟩)]
        omega
      exact ⟨k + 1, by omega⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hP0
      have h0 : P.card = 0 := by rw [hP0]; simp
      exact ⟨0, by omega⟩

/-- `τ x` is even (partner pairing). -/
lemma tau_even (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hno : ∀ x y, ¬ GoodEdge H x y) {x : W} (hx : x ∈ ngA H) :
    ∃ k, ngτ H x = 2 * k := by
  have hxnotB : x ∉ ngB H := fun h =>
    (Finset.disjoint_iff_ne.mp (disjoint_ngA_ngB H)) x hx x h rfl
  have hclose : ∀ b ∈ (H.neighborFinset x) ∩ ngT H,
      Hpartner H b ∈ (H.neighborFinset x) ∩ ngT H := by
    intro b hb
    obtain ⟨hbx, hbT⟩ := Finset.mem_inter.mp hb
    have hadj : H.Adj b x := ((H.mem_neighborFinset x b).mp hbx).symm
    refine Finset.mem_inter.mpr ⟨(H.mem_neighborFinset x _).mpr ?_, ?_⟩
    · rw [SimpleGraph.adj_comm, adj_partner H hmin hle5 hno hbT hxnotB]
      exact hadj
    · exact twin_partner_mem H hmin hle5 hno hbT
  exact card_even_of_invol (Hpartner H) _ hclose
    (fun b hb => partner_self H hmin hle5 hno (Finset.mem_inter.mp hb).2)
    (fun b hb => partner_ne H hno (Finset.mem_inter.mp hb).2)

/-- **`2 * α x ≤ τ x`**: every `A`-neighbour of `x` comes with a twin pair. -/
lemma alpha_two_le_tau (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hno : ∀ x y, ¬ GoodEdge H x y) {x : W} (hx : x ∈ ngA H) :
    2 * ngα H x ≤ ngτ H x := by
  set Y : Finset W := (H.neighborFinset x) ∩ ngA H with hY
  set TB : Finset W := (H.neighborFinset x) ∩ ngT H with hTB
  have hxnotB : x ∉ ngB H := fun h =>
    (Finset.disjoint_iff_ne.mp (disjoint_ngA_ngB H)) x hx x h rfl
  have hchoose : ∀ y : {y // y ∈ Y}, ∃ b, b ∈ ngT H ∧ H.Adj b x ∧ H.Adj b y.1 := by
    intro y
    have hyA : y.1 ∈ ngA H := (Finset.mem_inter.mp y.2).2
    have hxy : H.Adj x y.1 := (H.mem_neighborFinset x y.1).mp (Finset.mem_inter.mp y.2).1
    obtain ⟨z, hxz, hyz, hzdeg⟩ := common_deg3_of_adj H hmin hno hxy ((mem_ngA H).mp hx)
    have hzB : z ∈ ngB H := (mem_ngB H).mpr hzdeg
    obtain ⟨w, hwB, hzw⟩ := exists_Bnbr_of_mem_ngB H hmin hle5 hno hzB
    have h3card : ({x, y.1, w} : Finset W).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]
        exact A_ne_B H hyA hwB
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h)
        · exact hxy.ne h
        · exact A_ne_B H hx hwB h
    have h3sub : ({x, y.1, w} : Finset W) ⊆ H.neighborFinset z := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h | h
      · rw [h]; exact (H.mem_neighborFinset z x).mpr hxz.symm
      · rw [h]; exact (H.mem_neighborFinset z y.1).mpr hyz.symm
      · rw [h]; exact (H.mem_neighborFinset z w).mpr hzw
    have hNcard : (H.neighborFinset z).card = 3 := by
      rw [card_neighborFinset, hzdeg]
    have hNeq : H.neighborFinset z = {x, y.1, w} := by
      have hcl := Finset.card_le_card h3sub
      rw [h3card, hNcard] at hcl
      exact (Finset.eq_of_subset_of_card_le h3sub (by omega)).symm
    have hsub : (H.neighborFinset z) ∩ ngB H ⊆ {w} := by
      intro t ht
      rw [Finset.mem_singleton]
      obtain ⟨htN, htB⟩ := Finset.mem_inter.mp ht
      rw [hNeq] at htN
      simp only [Finset.mem_insert, Finset.mem_singleton] at htN
      rcases htN with h | h | h
      · exact absurd (h ▸ htB) hxnotB
      · exact absurd (h ▸ htB) (fun hb => (Finset.disjoint_iff_ne.mp (disjoint_ngA_ngB H)) y.1 hyA y.1 hb rfl)
      · exact h
    have hwmem : w ∈ (H.neighborFinset z) ∩ ngB H :=
      Finset.mem_inter.mpr ⟨(H.mem_neighborFinset z w).mpr hzw, hwB⟩
    have hcard1 : ((H.neighborFinset z) ∩ ngB H).card = 1 := by
      have hle := Finset.card_le_card hsub
      have hpos : 0 < ((H.neighborFinset z) ∩ ngB H).card := Finset.card_pos.mpr ⟨w, hwmem⟩
      rw [Finset.card_singleton] at hle
      omega
    exact ⟨z, (mem_ngT H).mpr ⟨hzB, hcard1⟩, hxz.symm, hyz.symm⟩
  let g : {y // y ∈ Y} → W := fun y => Classical.choose (hchoose y)
  have hgT : ∀ y : {y // y ∈ Y}, g y ∈ ngT H := fun y =>
    (Classical.choose_spec (hchoose y)).1
  have hgx : ∀ y : {y // y ∈ Y}, H.Adj (g y) x := fun y =>
    (Classical.choose_spec (hchoose y)).2.1
  have hgy : ∀ y : {y // y ∈ Y}, H.Adj (g y) y.1 := fun y =>
    (Classical.choose_spec (hchoose y)).2.2
  have hkey : ∀ y : {y // y ∈ Y},
      (H.neighborFinset (g y)).erase (Hpartner H (g y)) = {x, y.1} := by
    intro y
    have hte := twin_erase_eq H hmin hle5 hno (hgT y)
    have hyA : y.1 ∈ ngA H := (Finset.mem_inter.mp y.2).2
    have hxy : H.Adj x y.1 := (H.mem_neighborFinset x y.1).mp (Finset.mem_inter.mp y.2).1
    have hpB : Hpartner H (g y) ∈ ngB H := (partner_spec H (hgT y)).1
    have hsub2 : ({x, y.1} : Finset W) ⊆ (H.neighborFinset (g y)).erase (Hpartner H (g y)) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [Finset.mem_erase]
      rcases hu with h | h
      · rw [h]
        exact ⟨A_ne_B H hx hpB, (H.mem_neighborFinset (g y) x).mpr (hgx y)⟩
      · rw [h]
        exact ⟨A_ne_B H hyA hpB, (H.mem_neighborFinset (g y) y.1).mpr (hgy y)⟩
    have hcard2 : ({x, y.1} : Finset W).card = 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_singleton]
      simp only [Finset.mem_singleton]
      exact hxy.ne
    have hcl := Finset.card_le_card hsub2
    rw [hcard2, hte.2.2] at hcl
    exact (Finset.eq_of_subset_of_card_le hsub2 (by omega)).symm
  have key_inj : ∀ y y' : {y // y ∈ Y}, g y = g y' → y = y' := by
    intro y y' hgg
    have h1 := hkey y
    have h2 := hkey y'
    rw [hgg] at h1
    have hset : ({x, y.1} : Finset W) = {x, y'.1} := by rw [← h1, h2]
    have hxy : H.Adj x y.1 := (H.mem_neighborFinset x y.1).mp (Finset.mem_inter.mp y.2).1
    have hmem : y.1 ∈ ({x, y'.1} : Finset W) := by rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have heq : y.1 = y'.1 := by
      rcases hmem with h | h
      · exact absurd h.symm hxy.ne
      · exact h
    exact Subtype.ext heq
  let F : {y // y ∈ Y} × Bool → {t // t ∈ TB} := fun p =>
    if p.2 then
      ⟨Hpartner H (g p.1), Finset.mem_inter.mpr
        ⟨(H.mem_neighborFinset x _).mpr (by
            rw [SimpleGraph.adj_comm, adj_partner H hmin hle5 hno (hgT p.1) hxnotB]
            exact hgx p.1),
          twin_partner_mem H hmin hle5 hno (hgT p.1)⟩⟩
    else
      ⟨g p.1, Finset.mem_inter.mpr
        ⟨(H.mem_neighborFinset x _).mpr (hgx p.1).symm, hgT p.1⟩⟩
  have no_mix : ∀ y y' : {y // y ∈ Y}, g y = Hpartner H (g y') → False := by
    intro y y' hcontra
    have hy'p : y'.1 ∈ ngA H := (Finset.mem_inter.mp y'.2).2
    have hbT : g y' ∈ ngT H := hgT y'
    have hbB : g y' ∈ ngB H := ((mem_ngT H).mp (hgT y')).1
    have hte' := twin_erase_eq H hmin hle5 hno (hgT y')
    have hny : (H.neighborFinset (g y)).erase (g y') = {x, y'.1} := by
      rw [hcontra, hte'.1]
      exact hkey y'
    have hgy'B : (g y') ∉ ngA H := fun h => A_ne_B H h hbB rfl
    have hyA : y.1 ∈ ngA H := (Finset.mem_inter.mp y.2).2
    have hymem : y.1 ∈ (H.neighborFinset (g y)).erase (g y') := by
      rw [Finset.mem_erase]
      refine ⟨?_, (H.mem_neighborFinset (g y) y.1).mpr (hgy y)⟩
      intro h
      exact hgy'B (h ▸ hyA)
    rw [hny] at hymem
    have hxy : H.Adj x y.1 := (H.mem_neighborFinset x y.1).mp (Finset.mem_inter.mp y.2).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
    have heq : y.1 = y'.1 := by
      rcases hymem with h | h
      · exact absurd h.symm hxy.ne
      · exact h
    have hyy : y = y' := Subtype.ext heq
    rw [hyy] at hcontra
    exact partner_ne H hno (hgT y') hcontra.symm
  have hinj : Function.Injective F := by
    intro p q hpq
    have hval : (F p).1 = (F q).1 := congrArg Subtype.val hpq
    rcases p with ⟨⟨y, hy⟩, bp⟩
    rcases q with ⟨⟨y', hy'⟩, bq⟩
    cases bp <;> cases bq
    · simp only [F, Bool.false_eq_true, if_false] at hval
      have hyy := key_inj ⟨y, hy⟩ ⟨y', hy'⟩ hval
      exact Prod.ext hyy rfl
    · simp only [F, Bool.false_eq_true, if_false, if_true] at hval
      exact absurd hval (no_mix ⟨y, hy⟩ ⟨y', hy'⟩)
    · simp only [F, Bool.false_eq_true, if_false, if_true] at hval
      exact absurd hval.symm (no_mix ⟨y', hy'⟩ ⟨y, hy⟩)
    · simp only [F, Bool.false_eq_true, if_true] at hval
      have hg : g ⟨y, hy⟩ = g ⟨y', hy'⟩ := by
        have a := partner_self H hmin hle5 hno (hgT ⟨y, hy⟩)
        have b := partner_self H hmin hle5 hno (hgT ⟨y', hy'⟩)
        rw [hval] at a
        rw [b] at a
        exact a.symm
      have hyy := key_inj ⟨y, hy⟩ ⟨y', hy'⟩ hg
      exact Prod.ext hyy rfl
  have hcard := Fintype.card_le_of_injective F hinj
  have hdom : Fintype.card ({y // y ∈ Y} × Bool) = 2 * ngα H x := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
    have : Y.card = ngα H x := by rw [hY]; rfl
    rw [this]; ring
  have hcod : Fintype.card {t // t ∈ TB} = ngτ H x := by
    rw [Fintype.card_coe]
    have : TB.card = ngτ H x := by rw [hTB]; rfl
    exact this
  rw [hdom, hcod] at hcard
  omega

/-- Every `A`-vertex has at least `2` `B`-neighbours. -/
lemma beta_ge_two (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hno : ∀ x y, ¬ GoodEdge H x y) {x : W} (hx : x ∈ ngA H) :
    2 ≤ ngβ H x := by
  have hx4 : 4 ≤ H.degree x := (mem_ngA H).mp hx
  have hsplit := deg_eq_alpha_add_beta H hmin hle5 x
  have hbs := beta_split H x
  obtain ⟨k, hk⟩ := tau_even H hmin hle5 hno hx
  have ha := alpha_two_le_tau H hmin hle5 hno hx
  by_contra hcon
  -- β x ≤ 1
  have hle : ngβ H x ≤ 1 := by omega
  have hτ0 : ngτ H x = 0 := by omega
  have hu0 : ngu H x = 0 := by omega
  have hα0 : ngα H x = 0 := by omega
  omega

/-! ### Double counting and degree identities -/

def ngq2 : Nat := (ngT H).card
def ngq1 : Nat := ∑ x ∈ ngA H, ngu H x
def ngneu : Nat := ∑ x ∈ ngA H, ngα H x
def ngn4 : Nat := ((ngA H).filter (fun v => H.degree v = 4)).card
def ngn5 : Nat := ((ngA H).filter (fun v => H.degree v = 5)).card
def ngp : Nat := (ngA H).card
def ngb : Nat := (ngB H).card
def ngm : Nat := (ngM H).card
def ngD : Nat := 4 * ngn4 H + 5 * ngn5 H

/-- two `2`-element finsets whose union has `≤ 2` elements are equal. -/
lemma eq_of_union_card_le_two {s t : Finset W} (hs : s.card = 2) (ht : t.card = 2)
    (h : (s ∪ t).card ≤ 2) : s = t := by
  have h1 : s ⊆ s ∪ t := Finset.subset_union_left
  have h2 : t ⊆ s ∪ t := Finset.subset_union_right
  have e1 : s = s ∪ t := Finset.eq_of_subset_of_card_le h1 (by omega)
  have e2 : t = s ∪ t := Finset.eq_of_subset_of_card_le h2 (by omega)
  exact e1.trans e2.symm

/-- Every `A`-edge has a twin common neighbour. -/
lemma A_edge_twin (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hno : ∀ x y, ¬ GoodEdge H x y) {x y : W} (hxA : x ∈ ngA H)
    (hyA : y ∈ ngA H) (hxy : H.Adj x y) :
    ∃ b ∈ ngT H, H.Adj b x ∧ H.Adj b y := by
  obtain ⟨z, hxz, hyz, hzdeg⟩ := common_deg3_of_adj H hmin hno hxy ((mem_ngA H).mp hxA)
  have hzB : z ∈ ngB H := (mem_ngB H).mpr hzdeg
  obtain ⟨w, hwB, hzw⟩ := exists_Bnbr_of_mem_ngB H hmin hle5 hno hzB
  have h3card : ({x, y, w} : Finset W).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact A_ne_B H hyA hwB
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact hxy.ne h
      · exact A_ne_B H hxA hwB h
  have h3sub : ({x, y, w} : Finset W) ⊆ H.neighborFinset z := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with h | h | h
    · rw [h]; exact (H.mem_neighborFinset z x).mpr hxz.symm
    · rw [h]; exact (H.mem_neighborFinset z y).mpr hyz.symm
    · rw [h]; exact (H.mem_neighborFinset z w).mpr hzw
  have hNcard : (H.neighborFinset z).card = 3 := by
    rw [card_neighborFinset, hzdeg]
  have hNeq : H.neighborFinset z = {x, y, w} := by
    have hcl := Finset.card_le_card h3sub
    rw [h3card, hNcard] at hcl
    exact (Finset.eq_of_subset_of_card_le h3sub (by omega)).symm
  have hsub : (H.neighborFinset z) ∩ ngB H ⊆ {w} := by
    intro t ht
    rw [Finset.mem_singleton]
    obtain ⟨htN, htB⟩ := Finset.mem_inter.mp ht
    rw [hNeq] at htN
    simp only [Finset.mem_insert, Finset.mem_singleton] at htN
    rcases htN with h | h | h
    · exact absurd (h ▸ htB) (fun hb => (Finset.disjoint_iff_ne.mp (disjoint_ngA_ngB H)) x hxA x hb rfl)
    · exact absurd (h ▸ htB) (fun hb => (Finset.disjoint_iff_ne.mp (disjoint_ngA_ngB H)) y hyA y hb rfl)
    · exact h
  have hwmem : w ∈ (H.neighborFinset z) ∩ ngB H :=
    Finset.mem_inter.mpr ⟨(H.mem_neighborFinset z w).mpr hzw, hwB⟩
  have hcard1 : ((H.neighborFinset z) ∩ ngB H).card = 1 := by
    have hle := Finset.card_le_card hsub
    have hpos : 0 < ((H.neighborFinset z) ∩ ngB H).card := Finset.card_pos.mpr ⟨w, hwmem⟩
    rw [Finset.card_singleton] at hle
    omega
  exact ⟨z, (mem_ngT H).mpr ⟨hzB, hcard1⟩, hxz.symm, hyz.symm⟩

/-- A `B`-edge either has a common `B`-neighbour or is a twin edge. -/
lemma B_edge_witness (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hno : ∀ x y, ¬ GoodEdge H x y) {u v : W} (huB : u ∈ ngB H) (hvB : v ∈ ngB H)
    (huv : H.Adj u v) :
    (∃ w ∈ ngB H, H.Adj w u ∧ H.Adj w v) ∨ (u ∈ ngT H ∧ v = Hpartner H u) := by
  by_cases hW : ∃ w ∈ ngB H, H.Adj w u ∧ H.Adj w v
  · exact Or.inl hW
  · right
    have hcommon : ∀ z, H.Adj u z → H.Adj v z → 4 ≤ H.degree z := by
      intro z hz1 hz2
      have hzB : z ∉ ngB H := fun hzB => hW ⟨z, hzB, hz1.symm, hz2.symm⟩
      rcases mem_ngA_or_ngB H hmin hle5 (x := z) with h | h
      · exact (mem_ngA H).mp h
      · exact absurd h hzB
    have hSle : (((H.neighborFinset u ∪ H.neighborFinset v).erase u).erase v).card ≤ 2 := by
      by_contra hc
      push_neg at hc
      exact hno u v ⟨huv, hcommon, hc⟩
    have hdu : H.degree u = 3 := (mem_ngB H).mp huB
    have hdv : H.degree v = 3 := (mem_ngB H).mp hvB
    have hA1card : ((H.neighborFinset u).erase v).card = 2 := by
      rw [Finset.card_erase_of_mem ((H.mem_neighborFinset u v).mpr huv), card_neighborFinset, hdu]
    have hA2card : ((H.neighborFinset v).erase u).card = 2 := by
      rw [Finset.card_erase_of_mem ((H.mem_neighborFinset v u).mpr huv.symm), card_neighborFinset, hdv]
    have hsub1 : (H.neighborFinset u).erase v ⊆
        ((H.neighborFinset u ∪ H.neighborFinset v).erase u).erase v := by
      intro w hw
      rw [Finset.mem_erase] at hw
      obtain ⟨hwv, hwN⟩ := hw
      have hwu : w ≠ u := fun h => by
        rw [h] at hwN
        exact H.irrefl ((H.mem_neighborFinset u u).mp hwN)
      simp only [Finset.mem_erase, Finset.mem_union]
      exact ⟨hwv, hwu, Or.inl hwN⟩
    have hsub2 : (H.neighborFinset v).erase u ⊆
        ((H.neighborFinset u ∪ H.neighborFinset v).erase u).erase v := by
      intro w hw
      rw [Finset.mem_erase] at hw
      obtain ⟨hwu, hwN⟩ := hw
      have hwv : w ≠ v := fun h => by
        rw [h] at hwN
        exact H.irrefl ((H.mem_neighborFinset v v).mp hwN)
      simp only [Finset.mem_erase, Finset.mem_union]
      exact ⟨hwv, hwu, Or.inr hwN⟩
    have hunion : ((H.neighborFinset u).erase v ∪ (H.neighborFinset v).erase u).card ≤ 2 := by
      have hsubU : (H.neighborFinset u).erase v ∪ (H.neighborFinset v).erase u ⊆
          ((H.neighborFinset u ∪ H.neighborFinset v).erase u).erase v := by
        intro w hw
        rcases Finset.mem_union.mp hw with h | h
        · exact hsub1 h
        · exact hsub2 h
      have := Finset.card_le_card hsubU
      omega
    have heq : (H.neighborFinset u).erase v = (H.neighborFinset v).erase u :=
      eq_of_union_card_le_two hA1card hA2card hunion
    have hAu : (H.neighborFinset u).erase v ⊆ ngA H := by
      intro w hw
      rw [Finset.mem_erase] at hw
      obtain ⟨hwv, hwN⟩ := hw
      have huw : H.Adj u w := (H.mem_neighborFinset u w).mp hwN
      have hvw : H.Adj v w := by
        have hmem : w ∈ (H.neighborFinset v).erase u := by
          rw [← heq]; exact Finset.mem_erase.mpr ⟨hwv, hwN⟩
        exact (H.mem_neighborFinset v w).mp (Finset.mem_erase.mp hmem).2
      have hwB : w ∉ ngB H := fun hwB => hW ⟨w, hwB, huw.symm, hvw.symm⟩
      rcases mem_ngA_or_ngB H hmin hle5 (x := w) with h | h
      · exact h
      · exact absurd h hwB
    have hT : u ∈ ngT H := by
      refine (mem_ngT H).mpr ⟨huB, ?_⟩
      have hsub : (H.neighborFinset u) ∩ ngB H ⊆ {v} := by
        intro z hz
        rw [Finset.mem_singleton]
        obtain ⟨hzN, hzB⟩ := Finset.mem_inter.mp hz
        by_contra hzv
        have hmem : z ∈ (H.neighborFinset u).erase v :=
          Finset.mem_erase.mpr ⟨hzv, hzN⟩
        have hzA := hAu hmem
        exact A_ne_B H hzA hzB rfl
      have hvmem : v ∈ (H.neighborFinset u) ∩ ngB H :=
        Finset.mem_inter.mpr ⟨(H.mem_neighborFinset u v).mpr huv, hvB⟩
      have hle := Finset.card_le_card hsub
      have hpos : 0 < ((H.neighborFinset u) ∩ ngB H).card := Finset.card_pos.mpr ⟨v, hvmem⟩
      rw [Finset.card_singleton] at hle
      omega
    refine ⟨hT, ?_⟩
    obtain ⟨hcB, huc, huniq⟩ := partner_spec H hT
    exact huniq v hvB huv

/-- Every `M`-edge lies in a triangle inside `M`. -/
lemma M_triangle (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hno : ∀ x y, ¬ GoodEdge H x y) {u v : W} (huM : u ∈ ngM H) (hvM : v ∈ ngM H)
    (huv : H.Adj u v) : ∃ w ∈ ngM H, H.Adj u w ∧ H.Adj v w := by
  rcases B_edge_witness H hmin hle5 hno ((mem_ngM H).mp huM).1 ((mem_ngM H).mp hvM).1 huv
    with h | ⟨hT, _⟩
  · obtain ⟨w, hwB, hwu, hwv⟩ := h
    have hwM : w ∈ ngM H := by
      refine (mem_ngM H).mpr ⟨hwB, ?_⟩
      intro hwT
      have hpartT := twin_partner_mem H hmin hle5 hno hwT
      obtain ⟨hcB, hwc, huniq⟩ := partner_spec H hwT
      have huB : u ∈ ngB H := ((mem_ngM H).mp huM).1
      have hueq : u = Hpartner H w := huniq u huB hwu
      have huT : u ∈ ngT H := by rw [hueq]; exact hpartT
      exact ((mem_ngM H).mp huM).2 huT
    exact ⟨w, hwM, hwu.symm, hwv.symm⟩
  · exact absurd hT ((mem_ngM H).mp huM).2

/-- An `A`-vertex adjacent to `b ∈ M` gives `b` an `M`-neighbour also adjacent to `x`. -/
lemma M_self_nbr (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hno : ∀ x y, ¬ GoodEdge H x y) {x b : W} (hx : x ∈ ngA H)
    (hbx : H.Adj x b) (hbM : b ∈ ngM H) :
    ∃ z ∈ ngM H, z ≠ b ∧ H.Adj b z := by
  obtain ⟨z, hzB, hxz, hbz⟩ := exists_commonB_of_adj_A_B H hmin hno hx hbx
  have hzb : z ≠ b := fun h => by rw [h] at hbz; exact H.irrefl hbz
  have hzM : z ∈ ngM H := by
    refine (mem_ngM H).mpr ⟨hzB, ?_⟩
    intro hzT
    have hpartT := twin_partner_mem H hmin hle5 hno hzT
    obtain ⟨hcB, hzc, huniq⟩ := partner_spec H hzT
    have hbB : b ∈ ngB H := ((mem_ngM H).mp hbM).1
    have hbeq : b = Hpartner H z := huniq b hbB hbz.symm
    have hbT : b ∈ ngT H := by rw [hbeq]; exact hpartT
    exact ((mem_ngM H).mp hbM).2 hbT
  exact ⟨z, hzM, hzb, hbz⟩

/-- An `M`-vertex has degree `3`, at most `1` `A`-neighbour and `≥ 2` `B`-neighbours. -/
lemma M_deg (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hno : ∀ x y, ¬ GoodEdge H x y) {b : W} (hb : b ∈ ngM H) :
    H.degree b = 3 ∧ ((H.neighborFinset b) ∩ ngA H).card ≤ 1
      ∧ 2 ≤ ((H.neighborFinset b) ∩ ngB H).card := by
  have hbB : b ∈ ngB H := ((mem_ngM H).mp hb).1
  have hdeg : H.degree b = 3 := (mem_ngB H).mp hbB
  have h2 := dB_ge2 H hmin hle5 hno hb
  have hsp := card_neighbor_split H hmin hle5 b
  rw [hdeg] at hsp
  exact ⟨hdeg, by omega, h2⟩

lemma sum_tau_eq (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hno : ∀ x y, ¬ GoodEdge H x y) :
    ∑ x ∈ ngA H, ngτ H x = 2 * ngq2 H := by
  have h1 : ∀ x : W, ngτ H x = ∑ b ∈ ngT H, (if H.Adj x b then 1 else 0) := by
    intro x
    have hset : (H.neighborFinset x) ∩ ngT H = (ngT H).filter (fun b => H.Adj x b) := by
      ext b
      simp only [Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, (H.mem_neighborFinset x b).mp h1⟩
      · rintro ⟨h2, h1⟩; exact ⟨(H.mem_neighborFinset x b).mpr h1, h2⟩
    rw [ngτ, hset, Finset.card_filter]
  calc ∑ x ∈ ngA H, ngτ H x
      = ∑ x ∈ ngA H, ∑ b ∈ ngT H, (if H.Adj x b then 1 else 0) :=
        Finset.sum_congr rfl (fun x _ => h1 x)
    _ = ∑ b ∈ ngT H, ∑ x ∈ ngA H, (if H.Adj x b then 1 else 0) := Finset.sum_comm
    _ = ∑ b ∈ ngT H, 2 := by
        refine Finset.sum_congr rfl ?_
        intro b hb
        have hset : (H.neighborFinset b) ∩ ngA H = (ngA H).filter (fun x => H.Adj b x) := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_filter]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h2, (H.mem_neighborFinset b x).mp h1⟩
          · rintro ⟨h2, h1⟩; exact ⟨(H.mem_neighborFinset b x).mpr h1, h2⟩
        have hsum2 : ∑ x ∈ ngA H, (if H.Adj x b then 1 else 0)
            = ((H.neighborFinset b) ∩ ngA H).card := by
          rw [hset, Finset.card_filter]
          exact Finset.sum_congr rfl (fun x _ => by
          by_cases h : H.Adj x b
          · have h2 : H.Adj b x := h.symm
            simp [h, h2]
          · have h2 : ¬ H.Adj b x := fun hh => h hh.symm
            simp [h, h2])
        rw [hsum2]
        have hsp := card_neighbor_split H hmin hle5 b
        have hbdeg : H.degree b = 3 := (mem_ngB H).mp ((mem_ngT H).mp hb).1
        have hB1 : ((H.neighborFinset b) ∩ ngB H).card = 1 := ((mem_ngT H).mp hb).2
        rw [hbdeg, hB1] at hsp
        omega
    _ = 2 * ngq2 H := by
        rw [Finset.sum_const, smul_eq_mul, ngq2]
        ring

lemma sum_u_le (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hno : ∀ x y, ¬ GoodEdge H x y) : ngq1 H ≤ ngm H := by
  have h1 : ∀ x : W, ngu H x = ∑ b ∈ ngM H, (if H.Adj x b then 1 else 0) := by
    intro x
    have hset : (H.neighborFinset x) ∩ ngM H = (ngM H).filter (fun b => H.Adj x b) := by
      ext b
      simp only [Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, (H.mem_neighborFinset x b).mp h1⟩
      · rintro ⟨h2, h1⟩; exact ⟨(H.mem_neighborFinset x b).mpr h1, h2⟩
    rw [ngu, hset, Finset.card_filter]
  calc ngq1 H = ∑ x ∈ ngA H, ∑ b ∈ ngM H, (if H.Adj x b then 1 else 0) := by
        rw [ngq1]
        exact Finset.sum_congr rfl (fun x _ => h1 x)
    _ = ∑ b ∈ ngM H, ∑ x ∈ ngA H, (if H.Adj x b then 1 else 0) := Finset.sum_comm
    _ = ∑ b ∈ ngM H, ((H.neighborFinset b) ∩ ngA H).card := by
        refine Finset.sum_congr rfl ?_
        intro b hb
        have hset : (H.neighborFinset b) ∩ ngA H = (ngA H).filter (fun x => H.Adj b x) := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_filter]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h2, (H.mem_neighborFinset b x).mp h1⟩
          · rintro ⟨h2, h1⟩; exact ⟨(H.mem_neighborFinset b x).mpr h1, h2⟩
        rw [hset, Finset.card_filter]
        exact Finset.sum_congr rfl (fun x _ => by
          by_cases h : H.Adj x b
          · have h2 : H.Adj b x := h.symm
            simp [h, h2]
          · have h2 : ¬ H.Adj b x := fun hh => h hh.symm
            simp [h, h2])
    _ ≤ ∑ b ∈ ngM H, 1 := by
        refine Finset.sum_le_sum ?_
        intro b hb
        have hbB : b ∈ ngB H := ((mem_ngM H).mp hb).1
        have h2 := dB_ge2 H hmin hle5 hno hb
        have hsp := card_neighbor_split H hmin hle5 b
        have hbdeg : H.degree b = 3 := (mem_ngB H).mp hbB
        rw [hbdeg] at hsp
        omega
    _ = ngm H := by
        rw [Finset.sum_const, smul_eq_mul, mul_one, ngm]

/-- `∑ α` is even (ordered adjacent pairs come in symmetric pairs). -/
lemma alpha_sum_even (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5) :
    ∃ k, ngneu H = 2 * k := by
  let Q : Finset (W × W) := ((ngA H) ×ˢ (ngA H)).filter (fun p => H.Adj p.1 p.2)
  have hclose : ∀ p ∈ Q, (p.2, p.1) ∈ Q := by
    intro p hp
    simp only [Q, Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  have hf : ∀ p ∈ Q, ((p.2, p.1).2, (p.2, p.1).1) = p := by
    intro p hp
    rfl
  have hne : ∀ p ∈ Q, (p.2, p.1) ≠ p := by
    intro p hp h
    have h1 : p.2 = p.1 := (Prod.mk.inj h).1
    simp only [Q, Finset.mem_filter] at hp
    have h2 : H.Adj p.1 p.2 := hp.2
    rw [h1] at h2
    exact H.irrefl h2
  obtain ⟨k, hk⟩ := card_even_of_invol (fun p : W × W => (p.2, p.1)) Q hclose hf hne
  refine ⟨k, ?_⟩
  have hQeq : Q = ((ngA H) ×ˢ (ngA H)).filter (fun p => H.Adj p.1 p.2) := rfl
  have hQsum : Q.card = ngneu H := by
    rw [hQeq, Finset.card_filter, Finset.sum_product]
    rw [ngneu]
    refine Finset.sum_congr rfl ?_
    intro x hx
    have h2 : (ngA H).filter (fun y => H.Adj x y) = (H.neighborFinset x) ∩ ngA H := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨hyA, hadj⟩; exact ⟨(H.mem_neighborFinset x y).mpr hadj, hyA⟩
      · rintro ⟨hN, hyA⟩; exact ⟨hyA, (H.mem_neighborFinset x y).mp hN⟩
    rw [ngα, ← h2, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← hk]
  exact hQsum.symm

lemma p_eq_n4_add_n5 (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5) :
    ngp H = ngn4 H + ngn5 H := by
  have hsplit : ngA H = ((ngA H).filter (fun v => H.degree v = 4))
      ∪ ((ngA H).filter (fun v => H.degree v = 5)) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      have h4 := (mem_ngA H).mp hx
      have h5 := hle5 x
      by_cases h : H.degree x = 4
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, by omega⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint ((ngA H).filter (fun v => H.degree v = 4))
      ((ngA H).filter (fun v => H.degree v = 5)) := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab
    subst hab
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    omega
  have hc := Finset.card_union_of_disjoint hdisj
  rw [← hsplit] at hc
  simp only [ngp, ngn4, ngn5]
  omega

lemma D_eq_n4n5 (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5) :
    ∑ x ∈ ngA H, H.degree x = 4 * ngn4 H + 5 * ngn5 H := by
  have hsplit : ngA H = ((ngA H).filter (fun v => H.degree v = 4))
      ∪ ((ngA H).filter (fun v => H.degree v = 5)) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      have h4 := (mem_ngA H).mp hx
      have h5 := hle5 x
      by_cases h : H.degree x = 4
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, by omega⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint ((ngA H).filter (fun v => H.degree v = 4))
      ((ngA H).filter (fun v => H.degree v = 5)) := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab
    subst hab
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have h4 : ∑ x ∈ (ngA H).filter (fun v => H.degree v = 4), H.degree x = 4 * ngn4 H := by
    have hc : ∀ x ∈ (ngA H).filter (fun v => H.degree v = 4), H.degree x = 4 :=
      fun x hx => (Finset.mem_filter.mp hx).2
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
    simp only [ngn4]
    ring
  have h5 : ∑ x ∈ (ngA H).filter (fun v => H.degree v = 5), H.degree x = 5 * ngn5 H := by
    have hc : ∀ x ∈ (ngA H).filter (fun v => H.degree v = 5), H.degree x = 5 :=
      fun x hx => (Finset.mem_filter.mp hx).2
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
    simp only [ngn5]
    ring
  rw [h4, h5]

lemma D_eq_sum (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hno : ∀ x y, ¬ GoodEdge H x y) :
    ngD H = ngneu H + 2 * ngq2 H + ngq1 H := by
  have h1 : ngD H = ∑ x ∈ ngA H, H.degree x := by
    rw [ngD, D_eq_n4n5 H hmin hle5]
  rw [h1]
  have h2 : ∀ x ∈ ngA H, H.degree x = ngα H x + ngτ H x + ngu H x := by
    intro x hx
    rw [deg_eq_alpha_add_beta H hmin hle5 x, beta_split H x]
    omega
  rw [Finset.sum_congr rfl h2]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [sum_tau_eq H hmin hle5 hno]
  rfl

lemma two_p_le_beta (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hno : ∀ x y, ¬ GoodEdge H x y) :
    2 * ngp H ≤ 2 * ngq2 H + ngq1 H := by
  have h1 : ∑ x ∈ ngA H, ngβ H x = 2 * ngq2 H + ngq1 H := by
    rw [Finset.sum_congr rfl (fun x _ => beta_split H x)]
    rw [Finset.sum_add_distrib]
    rw [sum_tau_eq H hmin hle5 hno]
    rfl
  have h2 : 2 * ngp H = ∑ x ∈ ngA H, 2 := by
    rw [Finset.sum_const, smul_eq_mul]
    simp only [ngp]
    ring
  rw [h2, ← h1]
  exact Finset.sum_le_sum (fun x hx => beta_ge_two H hmin hle5 hno hx)

lemma D_le (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hno : ∀ x y, ¬ GoodEdge H x y) : ngD H ≤ 3 * ngq2 H + ngq1 H := by
  have hD := D_eq_sum H hmin hle5 hno
  have hne : ngneu H ≤ ngq2 H := by
    have h1 : 2 * ngneu H = ∑ x ∈ ngA H, 2 * ngα H x := by
      rw [ngneu, Finset.mul_sum]
    have h2 : ∑ x ∈ ngA H, 2 * ngα H x ≤ ∑ x ∈ ngA H, ngτ H x :=
      Finset.sum_le_sum (fun x hx => alpha_two_le_tau H hmin hle5 hno hx)
    rw [sum_tau_eq H hmin hle5 hno] at h2
    omega
  omega

lemma D_parity (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hno : ∀ x y, ¬ GoodEdge H x y) : ngD H % 2 = ngq1 H % 2 := by
  obtain ⟨k, hk⟩ := alpha_sum_even H hmin hle5
  have hD := D_eq_sum H hmin hle5 hno
  omega

lemma n4_odd (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hcard : Fintype.card W = 11) : ngn4 H % 2 = 1 := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges H
  have hpart : (∑ v : W, H.degree v)
      = (∑ x ∈ ngA H, H.degree x) + (∑ x ∈ ngB H, H.degree x) := by
    have hu := ngA_union_ngB H hmin hle5
    rw [← hu, Finset.sum_union (disjoint_ngA_ngB H)]
  have hBsum : ∑ x ∈ ngB H, H.degree x = 3 * ngb H := by
    have hc : ∀ x ∈ ngB H, H.degree x = 3 := fun x hx => (mem_ngB H).mp hx
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
    simp only [ngb]
    ring
  have hAsum : ∑ x ∈ ngA H, H.degree x = ngD H := by
    rw [ngD, D_eq_n4n5 H hmin hle5]
  have hpb' : ngp H + ngb H = 11 := by
    simpa [ngp, ngb] using card_ngA_add_card_ngB H hmin hle5 hcard
  have hpn : ngp H = ngn4 H + ngn5 H := p_eq_n4_add_n5 H hmin hle5
  have hDn : ngD H = 4 * ngn4 H + 5 * ngn5 H := rfl
  omega

/-- An A-vertex has no unique M-neighbour. -/
lemma u_ne_one (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hno : ∀ x y, ¬ GoodEdge H x y) {x : W} (hx : x ∈ ngA H) : ngu H x ≠ 1 := by
  intro h1
  have hcard : ((H.neighborFinset x) ∩ ngM H).card = 1 := h1
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard
  have hbm : b ∈ (H.neighborFinset x) ∩ ngM H := by rw [hb]; simp
  obtain ⟨hbx, hbM⟩ := Finset.mem_inter.mp hbm
  have hxb : H.Adj x b := (H.mem_neighborFinset x b).mp hbx
  obtain ⟨z, hzB, hxz, hbz⟩ := exists_commonB_of_adj_A_B H hmin hno hx hxb
  have hzb : z ≠ b := fun h => by rw [h] at hbz; exact H.irrefl hbz
  have hzM : z ∈ ngM H := by
    refine (mem_ngM H).mpr ⟨hzB, ?_⟩
    intro hzT
    have hpartT := twin_partner_mem H hmin hle5 hno hzT
    obtain ⟨hcB, hzc, huniq⟩ := partner_spec H hzT
    have hbB : b ∈ ngB H := ((mem_ngM H).mp hbM).1
    have hbeq : b = Hpartner H z := huniq b hbB hbz.symm
    have hbT : b ∈ ngT H := by rw [hbeq]; exact hpartT
    exact ((mem_ngM H).mp hbM).2 hbT
  have hzN : z ∈ H.neighborFinset x := (H.mem_neighborFinset x z).mpr hxz
  have hzmem : z ∈ (H.neighborFinset x) ∩ ngM H := Finset.mem_inter.mpr ⟨hzN, hzM⟩
  rw [hb] at hzmem
  simp at hzmem
  exact hzb hzmem

lemma m_eq : ngm H = ngb H - ngq2 H := by
  have h := card_ngM H
  simp only [ngm, ngb, ngq2]
  exact h

lemma m_zero_or_ge3 (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hno : ∀ x y, ¬ GoodEdge H x y) : ngm H = 0 ∨ 3 ≤ ngm H := by
  by_cases h : (ngM H).Nonempty
  · right
    obtain ⟨b, hb⟩ := h
    have h2 : 2 ≤ ((H.neighborFinset b) ∩ ngB H).card := dB_ge2 H hmin hle5 hno hb
    have hsub : (H.neighborFinset b) ∩ ngB H ⊆ ngM H := by
      intro z hz
      obtain ⟨hzN, hzB⟩ := Finset.mem_inter.mp hz
      exact M_closed H hmin hle5 hno hb ((H.mem_neighborFinset b z).mp hzN) hzB
    have hsub2 : (H.neighborFinset b) ∩ ngB H ⊆ (ngM H).erase b := by
      intro z hz
      rw [Finset.mem_erase]
      refine ⟨?_, hsub hz⟩
      intro hzb
      rw [hzb] at hz
      exact H.irrefl ((H.mem_neighborFinset b b).mp (Finset.mem_inter.mp hz).1)
    have hc2 := Finset.card_le_card hsub2
    have hcard_erase := Finset.card_erase_add_one hb
    simp only [ngm]
    omega
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [ngm, h]

lemma q1_ne_one (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hno : ∀ x y, ¬ GoodEdge H x y) : ngq1 H ≠ 1 := by
  intro h1
  have hex : ∃ x ∈ ngA H, ngu H x ≠ 0 := by
    by_contra h
    push_neg at h
    have hzero : ngq1 H = 0 := Finset.sum_eq_zero (fun x hx => h x hx)
    omega
  obtain ⟨x, hx, hx0⟩ := hex
  have hx1 : ngu H x ≠ 1 := u_ne_one H hmin hle5 hno hx
  have hx2 : 2 ≤ ngu H x := by omega
  have hle : ngu H x ≤ ngq1 H :=
    Finset.single_le_sum (f := fun y => ngu H y) (fun y _ => Nat.zero_le _) hx
  omega

/-! ### Degree-sequence reduction -/

lemma q2_even (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hno : ∀ x y, ¬ GoodEdge H x y) : ngq2 H % 2 = 0 := by
  obtain ⟨k, hk⟩ := card_even_of_invol (Hpartner H) (ngT H)
    (fun b hb => twin_partner_mem H hmin hle5 hno hb)
    (fun b hb => partner_self H hmin hle5 hno hb)
    (fun b hb => partner_ne H hno hb)
  simp only [ngq2]
  omega

lemma qb_le (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hno : ∀ x y, ¬ GoodEdge H x y) : ngq2 H + ngq1 H ≤ ngb H := by
  have hu := sum_u_le H hmin hle5 hno
  have hm := m_eq H
  have hle : ngq2 H ≤ ngb H := by
    simp only [ngq2, ngb]
    exact Finset.card_le_card (ngT_subset_ngB H)
  omega

lemma p_le_four (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hcard : Fintype.card W = 11) (hno : ∀ x y, ¬ GoodEdge H x y) : ngp H ≤ 4 := by
  have hp5 := two_p_le_beta H hmin hle5 hno
  have hqb := qb_le H hmin hle5 hno
  have hDle := D_le H hmin hle5 hno
  have hDn : ngD H = 4 * ngn4 H + 5 * ngn5 H := rfl
  have hpn := p_eq_n4_add_n5 H hmin hle5
  have hge : 4 * ngp H ≤ ngD H := by
    rw [hpn, hDn, mul_add]
    omega
  have hb : ngp H + ngb H = 11 := by
    simpa [ngp, ngb] using card_ngA_add_card_ngB H hmin hle5 hcard
  omega

lemma degseq_classify_fin :
    ∀ (n4 n5 : Fin 5) (q2 q1 : Fin 12),
      n4.val + n5.val ≤ 4 → n4.val % 2 = 1 → q2.val % 2 = 0 → q1.val ≠ 1 →
      q2.val + q1.val ≤ 11 - (n4.val + n5.val) →
      (4 * n4.val + 5 * n5.val) % 2 = q1.val % 2 →
      4 * n4.val + 5 * n5.val ≤ 3 * q2.val + q1.val →
      (n4.val = 1 ∧ n5.val = 0) ∨ (n4.val = 1 ∧ n5.val = 1)
        ∨ (n4.val = 1 ∧ n5.val = 2) ∨ (n4.val = 3 ∧ n5.val = 0) := by
  decide

lemma degseq_classify (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hcard : Fintype.card W = 11) (hno : ∀ x y, ¬ GoodEdge H x y) :
    (ngn4 H = 1 ∧ ngn5 H = 0) ∨ (ngn4 H = 1 ∧ ngn5 H = 1)
      ∨ (ngn4 H = 1 ∧ ngn5 H = 2) ∨ (ngn4 H = 3 ∧ ngn5 H = 0) := by
  have hp4 := p_le_four H hmin hle5 hcard hno
  have hpn := p_eq_n4_add_n5 H hmin hle5
  have hodd := n4_odd H hmin hle5 hcard
  have hpar := D_parity H hmin hle5 hno
  have hDle := D_le H hmin hle5 hno
  have hqb := qb_le H hmin hle5 hno
  have hq1ne := q1_ne_one H hmin hle5 hno
  have hq2e := q2_even H hmin hle5 hno
  have hb : ngp H + ngb H = 11 := by
    simpa [ngp, ngb] using card_ngA_add_card_ngB H hmin hle5 hcard
  have hq2b : ngq2 H ≤ 11 := by omega
  have hq1b : ngq1 H ≤ 11 := by omega
  have h4b : ngn4 H ≤ 4 := by omega
  have h5b : ngn5 H ≤ 4 := by omega
  have h := degseq_classify_fin ⟨ngn4 H, by omega⟩ ⟨ngn5 H, by omega⟩
    ⟨ngq2 H, by omega⟩ ⟨ngq1 H, by omega⟩
    (by simp only [Fin.val_mk]; omega)
    (by simp only [Fin.val_mk]; exact hodd)
    (by simp only [Fin.val_mk]; exact hq2e)
    (by simp only [Fin.val_mk]; exact hq1ne)
    (by simp only [Fin.val_mk]; omega)
    (by simp only [Fin.val_mk]; simpa [ngD] using hpar)
    (by simp only [Fin.val_mk]; simpa [ngD] using hDle)
  simpa using h

/-! ### Per-degree-sequence configurations -/

lemma cfg_10 (a t u q2 q1 : Nat) (h1 : a + t + u = 4) (ht : 2 * a ≤ t)
    (he : t % 2 = 0) (hq : t ≤ q2) (hu : u = 0 ∨ 2 ≤ u)
    (hs : t = 2 * q2) (hus : u = q1) (hqb : q2 + q1 ≤ 10)
    (hq2e : q2 % 2 = 0) :
    q2 = 0 ∧ a = 0 ∧ t = 0 ∧ u = 4 := by omega

lemma cfg_11 (a1 t1 u1 a2 t2 u2 q2 q1 m : Nat)
    (h1 : a1 + t1 + u1 = 4) (h2 : a2 + t2 + u2 = 5)
    (ht1 : 2 * a1 ≤ t1) (ht2 : 2 * a2 ≤ t2)
    (he1 : t1 % 2 = 0) (he2 : t2 % 2 = 0)
    (hq1 : t1 ≤ q2) (hq2 : t2 ≤ q2)
    (hu1 : u1 = 0 ∨ 2 ≤ u1) (hu2 : u2 = 0 ∨ 2 ≤ u2)
    (hs : t1 + t2 = 2 * q2) (hus : u1 + u2 = q1)
    (hqb : q2 + q1 ≤ 9) (hq2e : q2 % 2 = 0) (hpar : q1 % 2 = 1)
    (hm : m = 9 - q2) (hm3 : m = 0 ∨ 3 ≤ m) :
    (q2 = 0 ∧ t1 = 0 ∧ t2 = 0 ∧ u1 = 4 ∧ u2 = 5)
      ∨ (q2 = 2 ∧ q1 = 5 ∧ t1 = 2 ∧ t2 = 2 ∧ u1 = 2 ∧ u2 = 3 ∧ a1 = 0 ∧ a2 = 0) := by
  omega

lemma cfg_12 (a1 t1 u1 a2 t2 u2 a3 t3 u3 q2 q1 m : Nat)
    (h1 : a1 + t1 + u1 = 4) (h2 : a2 + t2 + u2 = 5) (h3 : a3 + t3 + u3 = 5)
    (ht1 : 2 * a1 ≤ t1) (ht2 : 2 * a2 ≤ t2) (ht3 : 2 * a3 ≤ t3)
    (he1 : t1 % 2 = 0) (he2 : t2 % 2 = 0) (he3 : t3 % 2 = 0)
    (hq1 : t1 ≤ q2) (hq2 : t2 ≤ q2) (hq3 : t3 ≤ q2)
    (hu1 : u1 = 0 ∨ 2 ≤ u1) (hu2 : u2 = 0 ∨ 2 ≤ u2) (hu3 : u3 = 0 ∨ 2 ≤ u3)
    (hs : t1 + t2 + t3 = 2 * q2) (hus : u1 + u2 + u3 = q1)
    (hqb : q2 + q1 ≤ 8) (hq2e : q2 % 2 = 0) (hpar : q1 % 2 = 0)
    (hm : m = 8 - q2) (hm3 : m = 0 ∨ 3 ≤ m) :
    q2 = 4 ∧ q1 = 4 := by omega

lemma cfg_30 (a1 t1 u1 a2 t2 u2 a3 t3 u3 q2 q1 m : Nat)
    (h1 : a1 + t1 + u1 = 4) (h2 : a2 + t2 + u2 = 4) (h3 : a3 + t3 + u3 = 4)
    (ht1 : 2 * a1 ≤ t1) (ht2 : 2 * a2 ≤ t2) (ht3 : 2 * a3 ≤ t3)
    (he1 : t1 % 2 = 0) (he2 : t2 % 2 = 0) (he3 : t3 % 2 = 0)
    (hq1 : t1 ≤ q2) (hq2 : t2 ≤ q2) (hq3 : t3 ≤ q2)
    (hu1 : u1 = 0 ∨ 2 ≤ u1) (hu2 : u2 = 0 ∨ 2 ≤ u2) (hu3 : u3 = 0 ∨ 2 ≤ u3)
    (hs : t1 + t2 + t3 = 2 * q2) (hus : u1 + u2 + u3 = q1)
    (hqb : q2 + q1 ≤ 8) (hq2e : q2 % 2 = 0) (hpar : q1 % 2 = 0)
    (hm : m = 8 - q2) (hm3 : m = 0 ∨ 3 ≤ m) :
    q2 = 4 ∧ q1 = 4 := by omega

/-! ### Final case helpers -/

/-- A closed nonempty proper subset contradicts connectedness. -/
lemma not_connected_of_closed (hconn : H.Connected) {S : Finset W}
    (hclosed : ∀ a ∈ S, ∀ b, H.Adj a b → b ∈ S)
    (hne : S.Nonempty) (hex : ∃ x, x ∉ S) : False := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨x, hx⟩ := hex
  obtain ⟨p⟩ := hconn a x
  have hwalk : ∀ {u v : W} (q : H.Walk u v), u ∈ S → ∀ z ∈ q.support, z ∈ S := by
    intro u v q
    induction q with
    | nil => intro hu z hz; simp at hz; rw [hz]; exact hu
    | @cons u v w hadj rest ih =>
      intro hu z hz
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with h | h
      · rw [h]; exact hu
      · exact ih (hclosed u hu v hadj) z h
  have hmem : x ∈ p.support := by cases p <;> simp
  exact hx (hwalk p ha x hmem)

/-- Double counting: `q1 = ∑_{b ∈ M} |N(b) ∩ A|`. -/
lemma q1_eq_sum_M (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hno : ∀ x y, ¬ GoodEdge H x y) :
    ngq1 H = ∑ b ∈ ngM H, ((H.neighborFinset b) ∩ ngA H).card := by
  have h1 : ∀ x : W, ngu H x = ∑ b ∈ ngM H, (if H.Adj x b then 1 else 0) := by
    intro x
    have hset : (H.neighborFinset x) ∩ ngM H = (ngM H).filter (fun b => H.Adj x b) := by
      ext b
      simp only [Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, (H.mem_neighborFinset x b).mp h1⟩
      · rintro ⟨h2, h1⟩; exact ⟨(H.mem_neighborFinset x b).mpr h1, h2⟩
    rw [ngu, hset, Finset.card_filter]
  calc ngq1 H = ∑ x ∈ ngA H, ∑ b ∈ ngM H, (if H.Adj x b then 1 else 0) := by
        rw [ngq1]
        exact Finset.sum_congr rfl (fun x _ => h1 x)
    _ = ∑ b ∈ ngM H, ∑ x ∈ ngA H, (if H.Adj x b then 1 else 0) := Finset.sum_comm
    _ = ∑ b ∈ ngM H, ((H.neighborFinset b) ∩ ngA H).card := by
        refine Finset.sum_congr rfl ?_
        intro b hb
        have hset : (H.neighborFinset b) ∩ ngA H = (ngA H).filter (fun x => H.Adj b x) := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_filter]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h2, (H.mem_neighborFinset b x).mp h1⟩
          · rintro ⟨h2, h1⟩; exact ⟨(H.mem_neighborFinset b x).mpr h1, h2⟩
        rw [hset, Finset.card_filter]
        exact Finset.sum_congr rfl (fun x _ => by
          by_cases h : H.Adj x b
          · have h2 : H.Adj b x := h.symm
            simp [h, h2]
          · have h2 : ¬ H.Adj b x := fun hh => h hh.symm
            simp [h, h2])

/-- If `q1 = |M|`, then every `M`-vertex has exactly one `A`-neighbour. -/
lemma M_term_eq_one (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hno : ∀ x y, ¬ GoodEdge H x y) (hqm : ngq1 H = ngm H) :
    ∀ b ∈ ngM H, ((H.neighborFinset b) ∩ ngA H).card = 1 := by
  intro b hb
  have hle : ∀ c ∈ ngM H, ((H.neighborFinset c) ∩ ngA H).card ≤ 1 :=
    fun c hc => (M_deg H hmin hle5 hno hc).2.1
  by_contra hne
  have h0 : ((H.neighborFinset b) ∩ ngA H).card = 0 := by
    have := hle b hb
    omega
  have hsum := q1_eq_sum_M H hmin hle5 hno
  have hsplit : ∑ c ∈ ngM H, ((H.neighborFinset c) ∩ ngA H).card
      = ((H.neighborFinset b) ∩ ngA H).card
        + ∑ c ∈ (ngM H).erase b, ((H.neighborFinset c) ∩ ngA H).card := by
    exact (Finset.add_sum_erase _ _ hb).symm
  have hrest : ∑ c ∈ (ngM H).erase b, ((H.neighborFinset c) ∩ ngA H).card
      ≤ ∑ c ∈ (ngM H).erase b, (1 : Nat) := by
    refine Finset.sum_le_sum ?_
    intro c hc
    exact hle c (Finset.mem_of_mem_erase hc)
  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hb] at hrest
  simp only [ngm] at hqm
  have hpos : 0 < (ngM H).card := Finset.card_pos.mpr ⟨b, hb⟩
  omega

/-- `M`-degree `2` when the `A`-degree is `1`. -/
lemma M_card_of (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hno : ∀ x y, ¬ GoodEdge H x y) {b : W} (hb : b ∈ ngM H)
    (h1 : ((H.neighborFinset b) ∩ ngA H).card = 1) :
    ((H.neighborFinset b) ∩ ngM H).card = 2 := by
  have hdeg := (M_deg H hmin hle5 hno hb).1
  have hsp := card_neighbor_split H hmin hle5 b
  rw [hdeg] at hsp
  have hsub : (H.neighborFinset b) ∩ ngM H = (H.neighborFinset b) ∩ ngB H := by
    ext z
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hN, hM⟩; exact ⟨hN, ((mem_ngM H).mp hM).1⟩
    · rintro ⟨hN, hB⟩
      exact ⟨hN, M_closed H hmin hle5 hno hb ((H.mem_neighborFinset b z).mp hN) hB⟩
  rw [hsub]
  omega

/-- No `4`-vertex `2`-regular graph has all edges in triangles. -/
lemma M_contra_four (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hno : ∀ x y, ¬ GoodEdge H x y) (hm : ngm H = 4)
    (hall : ∀ b ∈ ngM H, ((H.neighborFinset b) ∩ ngM H).card = 2) : False := by
  have hpos : 0 < (ngM H).card := by simp only [ngm] at hm; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
  have hb2 : ((H.neighborFinset b) ∩ ngM H).card = 2 := hall b hb
  obtain ⟨p, q, hpq, hNbeq⟩ := Finset.card_eq_two.mp hb2
  have hbp : H.Adj b p := by
    have h : p ∈ (H.neighborFinset b) ∩ ngM H := by rw [hNbeq]; simp
    exact (H.mem_neighborFinset b p).mp (Finset.mem_inter.mp h).1
  have hbq : H.Adj b q := by
    have h : q ∈ (H.neighborFinset b) ∩ ngM H := by rw [hNbeq]; simp
    exact (H.mem_neighborFinset b q).mp (Finset.mem_inter.mp h).1
  have hpM : p ∈ ngM H := by
    have h : p ∈ (H.neighborFinset b) ∩ ngM H := by rw [hNbeq]; simp
    exact (Finset.mem_inter.mp h).2
  have hqM : q ∈ ngM H := by
    have h : q ∈ (H.neighborFinset b) ∩ ngM H := by rw [hNbeq]; simp
    exact (Finset.mem_inter.mp h).2
  -- triangle on edge b-p
  obtain ⟨w, hwM, hbw, hpw⟩ := M_triangle H hmin hle5 hno hb hpM hbp
  have hwN : w ∈ (H.neighborFinset b) ∩ ngM H :=
    Finset.mem_inter.mpr ⟨(H.mem_neighborFinset b w).mpr hbw, hwM⟩
  rw [hNbeq] at hwN
  simp only [Finset.mem_insert, Finset.mem_singleton] at hwN
  have hwq : w = q := by
    rcases hwN with h | h
    · exfalso; rw [h] at hpw; exact H.irrefl hpw
    · exact h
  have hpq_adj : H.Adj p q := by
    rw [← hwq]
    exact hpw
  -- N(p) ∩ M = {b, q}
  have hpeq : (H.neighborFinset p) ∩ ngM H = {b, q} := by
    have hp2 : ((H.neighborFinset p) ∩ ngM H).card = 2 := hall p hpM
    have hsub : ({b, q} : Finset W) ⊆ (H.neighborFinset p) ∩ ngM H := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h
      · rw [h]
        exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset p b).mpr hbp.symm, hb⟩
      · rw [h]
        exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset p q).mpr hpq_adj, hqM⟩
    have hcard2 : ({b, q} : Finset W).card = 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_singleton]
      simp only [Finset.mem_singleton]
      intro h; rw [h] at hbq; exact H.irrefl hbq
    have hcl := Finset.card_le_card hsub
    rw [hcard2, hp2] at hcl
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  -- N(q) ∩ M = {b, p}
  have hqeq : (H.neighborFinset q) ∩ ngM H = {b, p} := by
    have hq2b : ((H.neighborFinset q) ∩ ngM H).card = 2 := hall q hqM
    have hsub : ({b, p} : Finset W) ⊆ (H.neighborFinset q) ∩ ngM H := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h
      · rw [h]
        exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset q b).mpr hbq.symm, hb⟩
      · rw [h]
        exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset q p).mpr hpq_adj.symm, hpM⟩
    have hcard2 : ({b, p} : Finset W).card = 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_singleton]
      simp only [Finset.mem_singleton]
      intro h; rw [h] at hbp; exact H.irrefl hbp
    have hcl := Finset.card_le_card hsub
    rw [hcard2, hq2b] at hcl
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  -- the 4th vertex r
  have hsubM : ({b, p, q} : Finset W) ⊆ ngM H := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hcard3 : ({b, p, q} : Finset W).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; exact hpq
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · rw [h] at hbp; exact H.irrefl hbp
      · rw [h] at hbq; exact H.irrefl hbq
  have hdiffs : ((ngM H) \ {b, p, q}).card = 1 := by
    have h := Finset.card_sdiff_add_card_eq_card hsubM
    rw [hcard3] at h
    simp only [ngm] at hm
    omega
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < ((ngM H) \ {b, p, q}).card)
  have hrM : r ∈ ngM H := (Finset.mem_sdiff.mp hr).1
  have hrnot : r ∉ ({b, p, q} : Finset W) := (Finset.mem_sdiff.mp hr).2
  have hrb : r ≠ b := fun h => hrnot (by rw [h]; simp)
  have hrp : r ≠ p := fun h => hrnot (by rw [h]; simp)
  have hrq : r ≠ q := fun h => hrnot (by rw [h]; simp)
  -- M = insert r {b, p, q}
  have hMeq : ngM H = insert r {b, p, q} := by
    have hsub4 : insert r {b, p, q} ⊆ ngM H := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h | h
      · rw [h]; exact hrM
      · rw [h]; exact hb
      · rw [h]; exact hpM
      · rw [h]; exact hqM
    have hcard4 : (insert r {b, p, q} : Finset W).card = 4 := by
      rw [Finset.card_insert_of_notMem hrnot, hcard3]
    have hcl := Finset.card_le_card hsub4
    rw [hcard4] at hcl
    simp only [ngm] at hm
    exact (Finset.eq_of_subset_of_card_le hsub4 (by omega)).symm
  -- r has no M-neighbour
  have hrN : (H.neighborFinset r) ∩ ngM H = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro z hz
    obtain ⟨hzN, hzM⟩ := Finset.mem_inter.mp hz
    have hrz : H.Adj r z := (H.mem_neighborFinset r z).mp hzN
    have hzmem : z ∈ (insert r {b, p, q} : Finset W) := by
      rw [← hMeq]; exact hzM
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzmem
    rcases hzmem with h | h | h | h
    · rw [h] at hrz; exact H.irrefl hrz
    · rw [h] at hrz
      have h2 : r ∈ (H.neighborFinset b) ∩ ngM H :=
        Finset.mem_inter.mpr ⟨(H.mem_neighborFinset b r).mpr hrz.symm, hrM⟩
      rw [hNbeq] at h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h' | h'
      · exact hrp h'
      · exact hrq h'
    · rw [h] at hrz
      have h2 : r ∈ (H.neighborFinset p) ∩ ngM H :=
        Finset.mem_inter.mpr ⟨(H.mem_neighborFinset p r).mpr hrz.symm, hrM⟩
      rw [hpeq] at h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h' | h'
      · exact hrb h'
      · exact hrq h'
    · rw [h] at hrz
      have h2 : r ∈ (H.neighborFinset q) ∩ ngM H :=
        Finset.mem_inter.mpr ⟨(H.mem_neighborFinset q r).mpr hrz.symm, hrM⟩
      rw [hqeq] at h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h' | h'
      · exact hrb h'
      · exact hrp h'
  have hr2 : ((H.neighborFinset r) ∩ ngM H).card = 2 := hall r hrM
  rw [hrN] at hr2
  simp at hr2

lemma M_contra (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hno : ∀ x y, ¬ GoodEdge H x y) (hm : ngm H = 4) (hq1 : ngq1 H = 4) : False := by
  have hqm : ngq1 H = ngm H := by omega
  have hall := M_term_eq_one H hmin hle5 hno hqm
  exact M_contra_four H hmin hle5 hno hm (fun b hb => M_card_of H hmin hle5 hno hb (hall b hb))

/-! ### Sums over small explicit sets -/

lemma sum_two {f : W → Nat} {a b : W} (hab : a ≠ b) :
    ∑ v ∈ ({a, b} : Finset W), f v = f a + f b := by
  rw [Finset.sum_insert, Finset.sum_singleton]
  simp only [Finset.mem_singleton]
  exact hab

lemma sum_three {f : W → Nat} {a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ v ∈ ({a, b, c} : Finset W), f v = f a + f b + f c := by
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ring
  · simp only [Finset.mem_singleton]; exact hbc
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact hab h
    · exact hac h

/-- `A` is a singleton of degree `4`. -/
lemma one_A (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hp : ngp H = 1) (hn4 : ngn4 H = 1) (hn5 : ngn5 H = 0) :
    ∃ x, ngA H = {x} ∧ H.degree x = 4 := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show (ngA H).card = 1 from hp)
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp
    (show ((ngA H).filter (fun v => H.degree v = 4)).card = 1 from hn4)
  have hyme : y ∈ (ngA H).filter (fun v => H.degree v = 4) := by rw [hy]; simp
  have hyA : y ∈ ngA H := (Finset.mem_filter.mp hyme).1
  have hy4 : H.degree y = 4 := (Finset.mem_filter.mp hyme).2
  have hxy : y = x := by
    rw [hx] at hyA
    simpa using hyA
  refine ⟨x, hx, ?_⟩
  rw [← hxy]
  exact hy4

/-- `A = {x1, x2}` with `deg x1 = 4`, `deg x2 = 5`. -/
lemma two_A (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hp : ngp H = 2) (hn4 : ngn4 H = 1) (hn5 : ngn5 H = 1) :
    ∃ x1 x2, x1 ∈ ngA H ∧ x2 ∈ ngA H ∧ H.degree x1 = 4 ∧ H.degree x2 = 5
      ∧ x1 ≠ x2 ∧ ngA H = {x1, x2} := by
  obtain ⟨x1, hx1⟩ := Finset.card_eq_one.mp
    (show ((ngA H).filter (fun v => H.degree v = 4)).card = 1 from hn4)
  have hx1me : x1 ∈ (ngA H).filter (fun v => H.degree v = 4) := by rw [hx1]; simp
  have hx1A : x1 ∈ ngA H := (Finset.mem_filter.mp hx1me).1
  have hd1 : H.degree x1 = 4 := (Finset.mem_filter.mp hx1me).2
  have herase : ((ngA H).erase x1).card = 1 := by
    rw [Finset.card_erase_of_mem hx1A]
    have hp' : (ngA H).card = 2 := hp
    have hpos : 0 < (ngA H).card := by omega
    omega
  obtain ⟨x2, hx2⟩ := Finset.card_eq_one.mp herase
  have hx2mem : x2 ∈ (ngA H).erase x1 := by rw [hx2]; simp
  have hx2ne : x2 ≠ x1 := (Finset.mem_erase.mp hx2mem).1
  have hx2A : x2 ∈ ngA H := (Finset.mem_erase.mp hx2mem).2
  have hd2 : H.degree x2 = 5 := by
    have h4 := (mem_ngA H).mp hx2A
    have h5 := hle5 x2
    by_contra hne
    have hmem : x2 ∈ (ngA H).filter (fun v => H.degree v = 4) :=
      Finset.mem_filter.mpr ⟨hx2A, by omega⟩
    rw [hx1] at hmem
    simp only [Finset.mem_singleton] at hmem
    exact hx2ne hmem
  have hAeq : ngA H = {x1, x2} := by
    have h := Finset.insert_erase hx1A
    rw [hx2] at h
    exact h.symm
  exact ⟨x1, x2, hx1A, hx2A, hd1, hd2, hx2ne.symm, hAeq⟩

/-- `A = {y, x2, x3}` with `deg y = 4`, `deg x2 = deg x3 = 5`. -/
lemma three_A (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hp : ngp H = 3) (hn4 : ngn4 H = 1) (hn5 : ngn5 H = 2) :
    ∃ y x2 x3, y ∈ ngA H ∧ x2 ∈ ngA H ∧ x3 ∈ ngA H
      ∧ H.degree y = 4 ∧ H.degree x2 = 5 ∧ H.degree x3 = 5
      ∧ y ≠ x2 ∧ y ≠ x3 ∧ x2 ≠ x3 ∧ ngA H = {y, x2, x3} := by
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp
    (show ((ngA H).filter (fun v => H.degree v = 4)).card = 1 from hn4)
  have hyme : y ∈ (ngA H).filter (fun v => H.degree v = 4) := by rw [hy]; simp
  have hyA : y ∈ ngA H := (Finset.mem_filter.mp hyme).1
  have hdy : H.degree y = 4 := (Finset.mem_filter.mp hyme).2
  have herase : ((ngA H).erase y).card = 2 := by
    rw [Finset.card_erase_of_mem hyA]
    have hp' : (ngA H).card = 3 := hp
    omega
  obtain ⟨x2, x3, h23, hx23⟩ := Finset.card_eq_two.mp herase
  have hx2mem : x2 ∈ (ngA H).erase y := by rw [hx23]; simp
  have hx3mem : x3 ∈ (ngA H).erase y := by rw [hx23]; simp
  have hy2 : y ≠ x2 := fun h => (Finset.mem_erase.mp hx2mem).1 h.symm
  have hy3 : y ≠ x3 := fun h => (Finset.mem_erase.mp hx3mem).1 h.symm
  have hx2A : x2 ∈ ngA H := (Finset.mem_erase.mp hx2mem).2
  have hx3A : x3 ∈ ngA H := (Finset.mem_erase.mp hx3mem).2
  have hdx2 : H.degree x2 = 5 := by
    have h4 := (mem_ngA H).mp hx2A
    have h5 := hle5 x2
    by_contra hne
    have hmem : x2 ∈ (ngA H).filter (fun v => H.degree v = 4) :=
      Finset.mem_filter.mpr ⟨hx2A, by omega⟩
    rw [hy] at hmem
    simp only [Finset.mem_singleton] at hmem
    exact (Finset.mem_erase.mp hx2mem).1 hmem
  have hdx3 : H.degree x3 = 5 := by
    have h4 := (mem_ngA H).mp hx3A
    have h5 := hle5 x3
    by_contra hne
    have hmem : x3 ∈ (ngA H).filter (fun v => H.degree v = 4) :=
      Finset.mem_filter.mpr ⟨hx3A, by omega⟩
    rw [hy] at hmem
    simp only [Finset.mem_singleton] at hmem
    exact (Finset.mem_erase.mp hx3mem).1 hmem
  have hAeq : ngA H = {y, x2, x3} := by
    have h := Finset.insert_erase hyA
    rw [hx23] at h
    exact h.symm
  exact ⟨y, x2, x3, hyA, hx2A, hx3A, hdy, hdx2, hdx3, hy2, hy3, h23, hAeq⟩

/-- `A = {x1, x2, x3}`, all of degree `4`. -/
lemma three_A4 (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hp : ngp H = 3) (hn4 : ngn4 H = 3) (hn5 : ngn5 H = 0) :
    ∃ x1 x2 x3, x1 ∈ ngA H ∧ x2 ∈ ngA H ∧ x3 ∈ ngA H
      ∧ H.degree x1 = 4 ∧ H.degree x2 = 4 ∧ H.degree x3 = 4
      ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧ ngA H = {x1, x2, x3} := by
  have hfeq : (ngA H).filter (fun v => H.degree v = 4) = ngA H := by
    have hsub := Finset.filter_subset (fun v => H.degree v = 4) (ngA H)
    have hp' : (ngA H).card = 3 := hp
    have hn4' : ((ngA H).filter (fun v => H.degree v = 4)).card = 3 := hn4
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  have h3 : (ngA H).card = 3 := hp
  obtain ⟨x1, x2, x3, h12, h13, h23, hx⟩ := Finset.card_eq_three.mp h3
  have hmem : ∀ v, v ∈ ({x1, x2, x3} : Finset W) → v ∈ ngA H ∧ H.degree v = 4 := by
    intro v hv
    have hxv : v ∈ ngA H := by rw [hx]; exact hv
    have hf : v ∈ (ngA H).filter (fun w => H.degree w = 4) := by
      rw [hfeq]; exact hxv
    exact ⟨hxv, (Finset.mem_filter.mp hf).2⟩
  have hx1 := hmem x1 (by simp)
  have hx2 := hmem x2 (by simp)
  have hx3 := hmem x3 (by simp)
  exact ⟨x1, x2, x3, hx1.1, hx2.1, hx3.1, hx1.2, hx2.2, hx3.2, h12, h13, h23, hx⟩

/-- Kills sequence `(1,2)`. -/
lemma case_12 (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hcard : Fintype.card W = 11) (hno : ∀ x y, ¬ GoodEdge H x y)
    (h4 : ngn4 H = 1) (h5 : ngn5 H = 2) : False := by
  have hp : ngp H = 3 := by
    have h := p_eq_n4_add_n5 H hmin hle5
    omega
  have hb : ngb H = 8 := by
    have h : ngp H + ngb H = 11 := card_ngA_add_card_ngB H hmin hle5 hcard
    omega
  obtain ⟨y, x2, x3, hy, hx2, hx3, hdy, hdx2, hdx3, hy2, hy3, h23, hAeq⟩ :=
    three_A H hmin hle5 hp h4 h5
  have hq1e : ngq1 H % 2 = 0 := by
    have h := D_parity H hmin hle5 hno
    have hD : ngD H = 14 := by
      simp only [ngD]
      rw [h4, h5]
    rw [hD] at h
    omega
  have hq2e := q2_even H hmin hle5 hno
  have hq2b := qb_le H hmin hle5 hno
  rw [hb] at hq2b
  have hm : ngm H = 8 - ngq2 H := by
    have h := m_eq H
    rw [hb] at h
    exact h
  have hm3 := m_zero_or_ge3 H hmin hle5 hno
  have hq1sum : ngq1 H = ngu H y + ngu H x2 + ngu H x3 := by
    rw [ngq1, hAeq]
    exact sum_three hy2 hy3 h23
  have hq1sum' : ngu H y + ngu H x2 + ngu H x3 = ngq1 H := hq1sum.symm
  have htsum : ngτ H y + ngτ H x2 + ngτ H x3 = 2 * ngq2 H := by
    rw [← sum_tau_eq H hmin hle5 hno, hAeq]
    exact (sum_three hy2 hy3 h23).symm
  have hsplit : ∀ v ∈ ngA H, ngα H v + ngτ H v + ngu H v = H.degree v := by
    intro v hv
    have h1 := deg_eq_alpha_add_beta H hmin hle5 v
    have h2 := beta_split H v
    omega
  have h2a : ∀ v ∈ ngA H, 2 * ngα H v ≤ ngτ H v :=
    fun v hv => alpha_two_le_tau H hmin hle5 hno hv
  have hte : ∀ v ∈ ngA H, ngτ H v % 2 = 0 := by
    intro v hv
    obtain ⟨k, hk⟩ := tau_even H hmin hle5 hno hv
    omega
  have htq : ∀ v ∈ ngA H, ngτ H v ≤ ngq2 H := by
    intro v hv
    simp only [ngτ, ngq2]
    exact Finset.card_le_card (Finset.inter_subset_right)
  have hu : ∀ v ∈ ngA H, ngu H v = 0 ∨ 2 ≤ ngu H v := by
    intro v hv
    have := u_ne_one H hmin hle5 hno hv
    omega
  have hq := cfg_12 (ngα H y) (ngτ H y) (ngu H y) (ngα H x2) (ngτ H x2) (ngu H x2)
    (ngα H x3) (ngτ H x3) (ngu H x3) (ngq2 H) (ngq1 H) (ngm H)
    (by have := hsplit y hy; rw [hdy] at this; omega)
    (by have := hsplit x2 hx2; rw [hdx2] at this; omega)
    (by have := hsplit x3 hx3; rw [hdx3] at this; omega)
    (h2a y hy) (h2a x2 hx2) (h2a x3 hx3)
    (hte y hy) (hte x2 hx2) (hte x3 hx3)
    (htq y hy) (htq x2 hx2) (htq x3 hx3)
    (hu y hy) (hu x2 hx2) (hu x3 hx3)
    htsum hq1sum.symm hq2b hq2e hq1e hm hm3
  exact M_contra H hmin hle5 hno (by rw [hm]; omega) hq.2

/-- Kills sequence `(3,0)`. -/
lemma case_30 (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hcard : Fintype.card W = 11) (hno : ∀ x y, ¬ GoodEdge H x y)
    (h4 : ngn4 H = 3) (h5 : ngn5 H = 0) : False := by
  have hp : ngp H = 3 := by
    have h := p_eq_n4_add_n5 H hmin hle5
    omega
  have hb : ngb H = 8 := by
    have h : ngp H + ngb H = 11 := card_ngA_add_card_ngB H hmin hle5 hcard
    omega
  obtain ⟨x1, x2, x3, hx1, hx2, hx3, hd1, hd2, hd3, h12, h13, h23, hAeq⟩ :=
    three_A4 H hmin hle5 hp h4 h5
  have hq1e : ngq1 H % 2 = 0 := by
    have h := D_parity H hmin hle5 hno
    have hD : ngD H = 12 := by
      simp only [ngD]
      rw [h4, h5]
    rw [hD] at h
    omega
  have hq2e := q2_even H hmin hle5 hno
  have hq2b := qb_le H hmin hle5 hno
  rw [hb] at hq2b
  have hm : ngm H = 8 - ngq2 H := by
    have h := m_eq H
    rw [hb] at h
    exact h
  have hm3 := m_zero_or_ge3 H hmin hle5 hno
  have hq1sum : ngq1 H = ngu H x1 + ngu H x2 + ngu H x3 := by
    rw [ngq1, hAeq]
    exact sum_three h12 h13 h23
  have htsum : ngτ H x1 + ngτ H x2 + ngτ H x3 = 2 * ngq2 H := by
    rw [← sum_tau_eq H hmin hle5 hno, hAeq]
    exact (sum_three h12 h13 h23).symm
  have hsplit : ∀ v ∈ ngA H, ngα H v + ngτ H v + ngu H v = H.degree v := by
    intro v hv
    have h1 := deg_eq_alpha_add_beta H hmin hle5 v
    have h2 := beta_split H v
    omega
  have h2a : ∀ v ∈ ngA H, 2 * ngα H v ≤ ngτ H v :=
    fun v hv => alpha_two_le_tau H hmin hle5 hno hv
  have hte : ∀ v ∈ ngA H, ngτ H v % 2 = 0 := by
    intro v hv
    obtain ⟨k, hk⟩ := tau_even H hmin hle5 hno hv
    omega
  have htq : ∀ v ∈ ngA H, ngτ H v ≤ ngq2 H := by
    intro v hv
    simp only [ngτ, ngq2]
    exact Finset.card_le_card (Finset.inter_subset_right)
  have hu : ∀ v ∈ ngA H, ngu H v = 0 ∨ 2 ≤ ngu H v := by
    intro v hv
    have := u_ne_one H hmin hle5 hno hv
    omega
  have hq := cfg_30 (ngα H x1) (ngτ H x1) (ngu H x1) (ngα H x2) (ngτ H x2) (ngu H x2)
    (ngα H x3) (ngτ H x3) (ngu H x3) (ngq2 H) (ngq1 H) (ngm H)
    (by have := hsplit x1 hx1; rw [hd1] at this; omega)
    (by have := hsplit x2 hx2; rw [hd2] at this; omega)
    (by have := hsplit x3 hx3; rw [hd3] at this; omega)
    (h2a x1 hx1) (h2a x2 hx2) (h2a x3 hx3)
    (hte x1 hx1) (hte x2 hx2) (hte x3 hx3)
    (htq x1 hx1) (htq x2 hx2) (htq x3 hx3)
    (hu x1 hx1) (hu x2 hx2) (hu x3 hx3)
    htsum hq1sum.symm hq2b hq2e hq1e hm hm3
  exact M_contra H hmin hle5 hno (by rw [hm]; omega) hq.2

/-! ### Triangle decomposition when `T = ∅` -/

lemma M_self_nbr' (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hno : ∀ x y, ¬ GoodEdge H x y) {x b : W} (hx : x ∈ ngA H)
    (hbx : H.Adj x b) (hbM : b ∈ ngM H) :
    ∃ z ∈ ngM H, z ≠ b ∧ H.Adj b z ∧ H.Adj x z := by
  obtain ⟨z, hzB, hxz, hbz⟩ := exists_commonB_of_adj_A_B H hmin hno hx hbx
  have hzb : z ≠ b := fun h => by rw [h] at hbz; exact H.irrefl hbz
  have hzM : z ∈ ngM H := by
    refine (mem_ngM H).mpr ⟨hzB, ?_⟩
    intro hzT
    have hpartT := twin_partner_mem H hmin hle5 hno hzT
    obtain ⟨hcB, hzc, huniq⟩ := partner_spec H hzT
    have hbB : b ∈ ngB H := ((mem_ngM H).mp hbM).1
    have hbeq : b = Hpartner H z := huniq b hbB hbz.symm
    have hbT : b ∈ ngT H := by rw [hbeq]; exact hpartT
    exact ((mem_ngM H).mp hbM).2 hbT
  exact ⟨z, hzM, hzb, hbz, hxz⟩

lemma ngM_eq_ngB_of_q2_zero (hT0 : ngq2 H = 0) : ngM H = ngB H := by
  have h : (ngT H).card = 0 := hT0
  have he : ngT H = ∅ := Finset.card_eq_zero.mp h
  simp [ngM, he]

/-- A vertex of a `2`-regular-in-`S` graph closes up into a triangle inside `S`. -/
lemma tri_of_edge (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hno : ∀ x y, ¬ GoodEdge H x y) (hT0 : ngq2 H = 0)
    {S : Finset W} (hSB : ∀ v ∈ S, v ∈ ngB H)
    (hBsub : ∀ b ∈ S, ∀ z ∈ (H.neighborFinset b) ∩ ngB H, z ∈ S)
    (hdeg2 : ∀ b ∈ S, ((H.neighborFinset b) ∩ S).card = 2)
    {b : W} (hb : b ∈ S) :
    ∃ t : Finset W, t.card = 3 ∧ (∀ v ∈ t, (H.neighborFinset v) ∩ S = t.erase v)
      ∧ b ∈ t ∧ t ⊆ S := by
  have hb2 : ((H.neighborFinset b) ∩ S).card = 2 := hdeg2 b hb
  obtain ⟨p, q, hpq, hNpq⟩ := Finset.card_eq_two.mp hb2
  have hmem_p : p ∈ (H.neighborFinset b) ∩ S := by rw [hNpq]; simp
  have hmem_q : q ∈ (H.neighborFinset b) ∩ S := by rw [hNpq]; simp
  have hbp : H.Adj b p := (H.mem_neighborFinset b p).mp (Finset.mem_inter.mp hmem_p).1
  have hbq : H.Adj b q := (H.mem_neighborFinset b q).mp (Finset.mem_inter.mp hmem_q).1
  have hpS : p ∈ S := (Finset.mem_inter.mp hmem_p).2
  have hqS : q ∈ S := (Finset.mem_inter.mp hmem_q).2
  have hbB : b ∈ ngB H := hSB b hb
  have hpB : p ∈ ngB H := hSB p hpS
  -- p and q are adjacent
  have hpq_adj : H.Adj p q := by
    rcases B_edge_witness H hmin hle5 hno hbB hpB hbp with hcomm | ⟨hT, _⟩
    · obtain ⟨w, hwB, hwb, hwp⟩ := hcomm
      have hwbN : w ∈ (H.neighborFinset b) ∩ S :=
        Finset.mem_inter.mpr ⟨(H.mem_neighborFinset b w).mpr hwb.symm,
          hBsub b hb w (Finset.mem_inter.mpr
            ⟨(H.mem_neighborFinset b w).mpr hwb.symm, hwB⟩)⟩
      rw [hNpq] at hwbN
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwbN
      rcases hwbN with h | h
      · rw [h] at hwp; exact (H.irrefl hwp).elim
      · rw [h] at hwp; exact hwp.symm
    · have hTempty : ngT H = ∅ := by
        have h : (ngT H).card = 0 := hT0
        exact Finset.card_eq_zero.mp h
      have : b ∈ ngT H := hT
      rw [hTempty] at this
      exact absurd this (Finset.notMem_empty b)
  refine ⟨insert b ((H.neighborFinset b) ∩ S), ?_, ?_, by simp, ?_⟩
  · have hbnot : b ∉ (H.neighborFinset b) ∩ S := by
      intro h
      exact H.irrefl ((H.mem_neighborFinset b b).mp (Finset.mem_inter.mp h).1)
    rw [Finset.card_insert_of_notMem hbnot]
    rw [show ((H.neighborFinset b) ∩ S).card = 2 from hdeg2 b hb]
  · intro v hv
    have hv3 : v = b ∨ v = p ∨ v = q := by
      simp only [Finset.mem_insert] at hv
      rcases hv with h | h
      · exact Or.inl h
      · rw [hNpq] at h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    have hbnot : b ∉ (H.neighborFinset b) ∩ S := by
      intro h
      exact H.irrefl ((H.mem_neighborFinset b b).mp (Finset.mem_inter.mp h).1)
    have hne_bp : b ≠ p := hbp.ne
    have hne_bq : b ≠ q := hbq.ne
    have hne_pb : p ≠ b := hbp.ne.symm
    have hne_qb : q ≠ b := hbq.ne.symm
    rcases hv3 with h | h | h
    · rw [h]
      have he : (insert b ((H.neighborFinset b) ∩ S)).erase b
          = (H.neighborFinset b) ∩ S := Finset.erase_insert hbnot
      rw [he]
    · rw [h]
      have hNp : (H.neighborFinset p) ∩ S = {b, q} := by
        have hp2 : ((H.neighborFinset p) ∩ S).card = 2 := hdeg2 p hpS
        have hsub : ({b, q} : Finset W) ⊆ (H.neighborFinset p) ∩ S := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz
          · rw [hz]
            exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset p b).mpr hbp.symm, hb⟩
          · rw [hz]
            exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset p q).mpr hpq_adj, hqS⟩
        have hc2 : ({b, q} : Finset W).card = 2 := by
          rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_singleton]
            intro h
            rw [h] at hbq
            exact H.irrefl hbq), Finset.card_singleton]
        have := Finset.card_le_card hsub
        rw [hc2, hp2] at this
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have herase : (insert b ((H.neighborFinset b) ∩ S)).erase p = {b, q} := by
        rw [hNpq]
        ext z
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hzp, h | h | h⟩
          · rw [h]; exact Or.inl rfl
          · exact absurd h hzp
          · rw [h]; exact Or.inr rfl
        · rintro (h | h)
          · rw [h]; exact ⟨hne_bp, Or.inl rfl⟩
          · rw [h]; exact ⟨hpq.symm, Or.inr (Or.inr rfl)⟩
      rw [hNp, herase]
    · rw [h]
      have hNq : (H.neighborFinset q) ∩ S = {b, p} := by
        have hq2b : ((H.neighborFinset q) ∩ S).card = 2 := hdeg2 q hqS
        have hsub : ({b, p} : Finset W) ⊆ (H.neighborFinset q) ∩ S := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz
          · rw [hz]
            exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset q b).mpr hbq.symm, hb⟩
          · rw [hz]
            exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset q p).mpr hpq_adj.symm, hpS⟩
        have hc2 : ({b, p} : Finset W).card = 2 := by
          rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_singleton]
            intro h
            rw [h] at hbp
            exact H.irrefl hbp), Finset.card_singleton]
        have := Finset.card_le_card hsub
        rw [hc2, hq2b] at this
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have herase : (insert b ((H.neighborFinset b) ∩ S)).erase q = {b, p} := by
        rw [hNpq]
        ext z
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hzq, h | h | h⟩
          · rw [h]; exact Or.inl rfl
          · rw [h]; exact Or.inr rfl
          · exact absurd h hzq
        · rintro (h | h)
          · rw [h]; exact ⟨hne_bq, Or.inl rfl⟩
          · rw [h]; exact ⟨hpq, Or.inr (Or.inl rfl)⟩
      rw [hNq, herase]
  · intro v hv
    simp only [Finset.mem_insert] at hv
    rcases hv with h | h
    · rw [h]; exact hb
    · exact (Finset.mem_inter.mp h).2

/-! ### The `(1,1)(a)` configuration: `T = ∅`, `A = {x1, x2}`, `u = (4,5)` -/

lemma case_11a (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hconn : H.Connected) (hcard : Fintype.card W = 11)
    (hno : ∀ x y, ¬ GoodEdge H x y)
    (hq2 : ngq2 H = 0) {x1 x2 : W}
    (hx1 : x1 ∈ ngA H) (hx2 : x2 ∈ ngA H)
    (hd1 : H.degree x1 = 4) (hd2 : H.degree x2 = 5)
    (hne : x1 ≠ x2) (hAeq : ngA H = {x1, x2})
    (hu1 : ngu H x1 = 4) (hu2 : ngu H x2 = 5) : False := by
  -- basic counts
  have hp : ngp H = 2 := by
    have h : (ngA H).card = 2 := by
      rw [hAeq]
      rw [show ({x1, x2} : Finset W).card = 2 from by
        rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_singleton]
          exact hne), Finset.card_singleton]]
    exact h
  have hb : ngb H = 9 := by
    have h : ngp H + ngb H = 11 := card_ngA_add_card_ngB H hmin hle5 hcard
    omega
  have hMB_eq : ngM H = ngB H := ngM_eq_ngB_of_q2_zero H hq2
  have hq1 : ngq1 H = 9 := by
    have h1 : ngq1 H = ngu H x1 + ngu H x2 := by
      rw [ngq1, hAeq]
      exact sum_two hne
    omega
  have hm : ngm H = 9 := by
    have h := m_eq H
    rw [hb] at h
    have hq20 : ngq2 H = 0 := hq2
    omega
  have hqm : ngq1 H = ngm H := by omega
  have hall := M_term_eq_one H hmin hle5 hno hqm
  -- every B-vertex has 2 B-neighbours
  have hdeg2B : ∀ b ∈ ngB H, ((H.neighborFinset b) ∩ ngB H).card = 2 := by
    intro b hb
    have hbM : b ∈ ngM H := by rw [hMB_eq]; exact hb
    have h := M_card_of H hmin hle5 hno hbM (hall b hbM)
    have : ((H.neighborFinset b) ∩ ngM H).card = 2 := h
    rw [hMB_eq] at this
    exact this
  -- triangle decomposition of B
  have hBne : (ngB H).Nonempty := by
    have hcardB : (ngB H).card = 9 := hb
    exact Finset.card_pos.mp (by omega)
  obtain ⟨b0, hb0⟩ := hBne
  obtain ⟨t1, ht1c, ht1p, hb0t1, ht1sub⟩ := tri_of_edge H hmin hle5 hno hq2
    (S := ngB H) (fun v hv => hv) (fun b hb z hz => (Finset.mem_inter.mp hz).2)
    hdeg2B hb0
  set S2 := ngB H \ t1 with hS2
  have hS2card : S2.card = 6 := by
    have h := Finset.card_sdiff_add_card_eq_card ht1sub
    rw [ht1c] at h
    rw [← hS2] at h
    have hcardB : (ngB H).card = 9 := hb
    omega
  have hS2sub : ∀ v ∈ S2, v ∈ ngB H := fun v hv => (Finset.mem_sdiff.mp hv).1
  obtain ⟨b1, hb1⟩ := Finset.card_pos.mp (by rw [hS2card]; omega)
  have hBsub2 : ∀ b ∈ S2, ∀ z ∈ (H.neighborFinset b) ∩ ngB H, z ∈ S2 := by
    intro b hbS2 z hz
    have hbB : b ∈ ngB H := (Finset.mem_sdiff.mp hbS2).1
    have hbnot : b ∉ t1 := (Finset.mem_sdiff.mp hbS2).2
    have hzB : z ∈ ngB H := (Finset.mem_inter.mp hz).2
    have hbz : H.Adj b z := (H.mem_neighborFinset b z).mp (Finset.mem_inter.mp hz).1
    refine Finset.mem_sdiff.mpr ⟨hzB, ?_⟩
    intro hzt1
    have hmem : b ∈ (H.neighborFinset z) ∩ ngB H :=
      Finset.mem_inter.mpr ⟨(H.mem_neighborFinset z b).mpr hbz.symm, hbB⟩
    rw [ht1p z hzt1] at hmem
    exact hbnot (Finset.mem_of_mem_erase hmem)
  have hdeg2S2 : ∀ b ∈ S2, ((H.neighborFinset b) ∩ S2).card = 2 := by
    intro b hbS2
    have hsub : (H.neighborFinset b) ∩ S2 = (H.neighborFinset b) ∩ ngB H := by
      ext z
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨hN, hS⟩; exact ⟨hN, (Finset.mem_sdiff.mp hS).1⟩
      · rintro ⟨hN, hB⟩; exact ⟨hN, hBsub2 b hbS2 z (Finset.mem_inter.mpr ⟨hN, hB⟩)⟩
    rw [hsub]
    exact hdeg2B b (Finset.mem_sdiff.mp hbS2).1
  obtain ⟨t2, ht2c, ht2p, hb1t2, ht2sub⟩ := tri_of_edge H hmin hle5 hno hq2
    hS2sub hBsub2 hdeg2S2 hb1
  -- third triangle
  set t3 := ngB H \ (t1 ∪ t2) with hS3
  have ht1t2disj : Disjoint t1 t2 := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab
    subst hab
    have h : a ∈ S2 := ht2sub hb
    exact (Finset.mem_sdiff.mp h).2 ha
  have ht1t2sub : t1 ∪ t2 ⊆ ngB H := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact ht1sub h
    · exact (Finset.mem_sdiff.mp (ht2sub h)).1
  have hunioncard : (t1 ∪ t2).card = 6 := by
    rw [Finset.card_union_of_disjoint ht1t2disj, ht1c, ht2c]
  have ht3c : t3.card = 3 := by
    have h := Finset.card_sdiff_add_card_eq_card ht1t2sub
    rw [hunioncard] at h
    rw [← hS3] at h
    have hcardB : (ngB H).card = 9 := hb
    omega
  have ht2p' : ∀ v ∈ t2, (H.neighborFinset v) ∩ ngB H = t2.erase v := by
    intro v hv
    have hvS2 : v ∈ S2 := ht2sub hv
    have h := ht2p v hv
    have hsub : (H.neighborFinset v) ∩ S2 = (H.neighborFinset v) ∩ ngB H := by
      ext z
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨hN, hS⟩; exact ⟨hN, (Finset.mem_sdiff.mp hS).1⟩
      · rintro ⟨hN, hB⟩; exact ⟨hN, hBsub2 v hvS2 z (Finset.mem_inter.mpr ⟨hN, hB⟩)⟩
    rw [← hsub]
    exact h
  have ht3p : ∀ v ∈ t3, (H.neighborFinset v) ∩ ngB H = t3.erase v := by
    intro v hv
    have hvB : v ∈ ngB H := (Finset.mem_sdiff.mp hv).1
    have hvnot : v ∉ t1 ∪ t2 := (Finset.mem_sdiff.mp hv).2
    have hvnot1 : v ∉ t1 := fun h => hvnot (Finset.mem_union_left t2 h)
    have hvnot2 : v ∉ t2 := fun h => hvnot (Finset.mem_union_right t1 h)
    have hsub : (H.neighborFinset v) ∩ ngB H ⊆ t3.erase v := by
      intro z hz
      obtain ⟨hzN, hzB⟩ := Finset.mem_inter.mp hz
      have hvz : H.Adj v z := (H.mem_neighborFinset v z).mp hzN
      have hzv : H.Adj z v := hvz.symm
      have hzv_ne : z ≠ v := hvz.ne.symm
      refine Finset.mem_erase.mpr ⟨hzv_ne, Finset.mem_sdiff.mpr ⟨hzB, ?_⟩⟩
      intro hz12
      rcases Finset.mem_union.mp hz12 with h | h
      · have hmem : v ∈ (H.neighborFinset z) ∩ ngB H :=
          Finset.mem_inter.mpr ⟨(H.mem_neighborFinset z v).mpr hzv, hvB⟩
        rw [ht1p z h] at hmem
        exact hvnot1 (Finset.mem_of_mem_erase hmem)
      · have hmem : v ∈ (H.neighborFinset z) ∩ ngB H :=
          Finset.mem_inter.mpr ⟨(H.mem_neighborFinset z v).mpr hzv, hvB⟩
        rw [ht2p' z h] at hmem
        exact hvnot2 (Finset.mem_of_mem_erase hmem)
    have hcard2 : ((H.neighborFinset v) ∩ ngB H).card = 2 := hdeg2B v hvB
    have herasecard : (t3.erase v).card = 2 := by
      rw [Finset.card_erase_of_mem hv, ht3c]
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  have ht3sub : t3 ⊆ ngB H := fun z hz => (Finset.mem_sdiff.mp hz).1
  have hBdecomp : ngB H = t1 ∪ t2 ∪ t3 := by
    ext z
    simp only [Finset.mem_union]
    constructor
    · intro hz
      by_cases h1 : z ∈ t1
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : z ∈ t2
        · exact Or.inl (Or.inr h2)
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨hz, by
            intro hz12
            rcases Finset.mem_union.mp hz12 with h | h
            · exact h1 h
            · exact h2 h⟩)
    · rintro ((h | h) | h)
      · exact ht1sub h
      · exact (Finset.mem_sdiff.mp (ht2sub h)).1
      · exact (Finset.mem_sdiff.mp h).1
  -- the two colours
  set U1 := (H.neighborFinset x1) ∩ ngM H with hU1
  set U2 := (H.neighborFinset x2) ∩ ngM H with hU2
  have hU1card : U1.card = 4 := hu1
  have hU2card : U2.card = 5 := hu2
  have hU1B : U1 ⊆ ngB H := by rw [hU1, hMB_eq]; exact Finset.inter_subset_right
  have hU2B : U2 ⊆ ngB H := by rw [hU2, hMB_eq]; exact Finset.inter_subset_right
  have hminU1 : ∀ u ∈ U1, ∃ z ∈ U1, z ≠ u ∧ H.Adj u z := by
    intro u hu
    obtain ⟨huN, huM⟩ := Finset.mem_inter.mp hu
    have hxu : H.Adj x1 u := (H.mem_neighborFinset x1 u).mp huN
    obtain ⟨z, hzM, hzu, huz, hxz⟩ := M_self_nbr' H hmin hle5 hno hx1 hxu huM
    exact ⟨z, Finset.mem_inter.mpr ⟨(H.mem_neighborFinset x1 z).mpr hxz, hzM⟩, hzu, huz⟩
  have hminU2 : ∀ u ∈ U2, ∃ z ∈ U2, z ≠ u ∧ H.Adj u z := by
    intro u hu
    obtain ⟨huN, huM⟩ := Finset.mem_inter.mp hu
    have hxu : H.Adj x2 u := (H.mem_neighborFinset x2 u).mp huN
    obtain ⟨z, hzM, hzu, huz, hxz⟩ := M_self_nbr' H hmin hle5 hno hx2 hxu huM
    exact ⟨z, Finset.mem_inter.mpr ⟨(H.mem_neighborFinset x2 z).mpr hxz, hzM⟩, hzu, huz⟩
  -- U1, U2 partition B
  have hpart : ∀ b ∈ ngB H, (b ∈ U1 ∧ b ∉ U2) ∨ (b ∈ U2 ∧ b ∉ U1) := by
    intro b hb
    have hbM : b ∈ ngM H := by rw [hMB_eq]; exact hb
    have h1 : ((H.neighborFinset b) ∩ ngA H).card = 1 := hall b hbM
    have hA' : (H.neighborFinset b) ∩ ngA H = (H.neighborFinset b) ∩ ({x1, x2} : Finset W) := by
      rw [hAeq]
    have hcard_eq : ((H.neighborFinset b) ∩ ({x1, x2} : Finset W)).card = 1 := by
      rw [← hA']; exact h1
    have hx1mem : x1 ∈ ngA H := hx1
    have hx2mem : x2 ∈ ngA H := hx2
    have hU1iff : b ∈ U1 ↔ H.Adj x1 b := by
      rw [hU1]
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨hN, _⟩; exact (H.mem_neighborFinset x1 b).mp hN
      · intro h; exact ⟨(H.mem_neighborFinset x1 b).mpr h, hbM⟩
    have hU2iff : b ∈ U2 ↔ H.Adj x2 b := by
      rw [hU2]
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨hN, _⟩; exact (H.mem_neighborFinset x2 b).mp hN
      · intro h; exact ⟨(H.mem_neighborFinset x2 b).mpr h, hbM⟩
    have hboth : ¬ (H.Adj x1 b ∧ H.Adj x2 b) := by
      intro ⟨h1b, h2b⟩
      have hsub : ({x1, x2} : Finset W) ⊆ (H.neighborFinset b) ∩ ({x1, x2} : Finset W) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h
        · rw [h]; exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset b x1).mpr h1b.symm, by simp⟩
        · rw [h]; exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset b x2).mpr h2b.symm, by simp⟩
      have hc2 : ({x1, x2} : Finset W).card = 2 := by
        rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_singleton]; exact hne), Finset.card_singleton]
      have := Finset.card_le_card hsub
      rw [hc2] at this
      omega
    have hone : H.Adj x1 b ∨ H.Adj x2 b := by
      by_contra hcon
      push Not at hcon
      obtain ⟨h1n, h2n⟩ := hcon
      have hempty : (H.neighborFinset b) ∩ ({x1, x2} : Finset W) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        obtain ⟨hzN, hzA⟩ := Finset.mem_inter.mp hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzA
        have hzb : H.Adj b z := (H.mem_neighborFinset b z).mp hzN
        rcases hzA with h | h
        · rw [h] at hzb; exact h1n hzb.symm
        · rw [h] at hzb; exact h2n hzb.symm
      rw [hempty] at hcard_eq
      simp at hcard_eq
    rcases hone with h | h
    · left
      refine ⟨hU1iff.mpr h, fun h2 => hboth ⟨h, hU2iff.mp h2⟩⟩
    · right
      refine ⟨hU2iff.mpr h, fun h1 => hboth ⟨hU1iff.mp h1, h⟩⟩
  have hUdisj : Disjoint U1 U2 := by
    rw [Finset.disjoint_iff_ne]
    intro a ha c hc hac
    subst hac
    have haB : a ∈ ngB H := hU1B ha
    rcases hpart a haB with ⟨_, hnot⟩ | ⟨_, hnot⟩
    · exact hnot hc
    · exact hnot ha
  have hUunion : U1 ∪ U2 = ngB H := by
    ext b
    simp only [Finset.mem_union]
    constructor
    · rintro (h | h)
      · exact hU1B h
      · exact hU2B h
    · intro hb
      rcases hpart b hb with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
  -- every triangle meets U1 in 0 or 3 vertices
  have htri : ∀ t : Finset W, t.card = 3 → t ⊆ ngB H →
      (∀ v ∈ t, (H.neighborFinset v) ∩ ngB H = t.erase v) →
      (t ∩ U1).card = 0 ∨ (t ∩ U1).card = 3 := by
    intro t htc htB htp
    have hle : (t ∩ U1).card ≤ 3 := by
      have h := Finset.card_le_card (Finset.inter_subset_left : t ∩ U1 ⊆ t)
      omega
    have h1 : (t ∩ U1).card ≠ 1 := by
      intro hcard1
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard1
      have hu' : u ∈ t ∩ U1 := by rw [hu]; simp
      obtain ⟨hut, huU1⟩ := Finset.mem_inter.mp hu'
      obtain ⟨z, hzU1, hzu, huz⟩ := hminU1 u huU1
      have hzB : z ∈ ngB H := hU1B hzU1
      have hzN : z ∈ (H.neighborFinset u) ∩ ngB H :=
        Finset.mem_inter.mpr ⟨(H.mem_neighborFinset u z).mpr huz, hzB⟩
      rw [htp u hut] at hzN
      have hz1 : z ∈ t ∩ U1 :=
        Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hzN, hzU1⟩
      rw [hu] at hz1
      simp only [Finset.mem_singleton] at hz1
      exact hzu hz1
    have h2 : (t ∩ U1).card ≠ 2 := by
      intro hcard2
      -- count t ∩ U2
      have hTeq : t = (t ∩ U1) ∪ (t ∩ U2) := by
        ext z
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hz
          have hzB : z ∈ ngB H := htB hz
          have h := hUunion ▸ hzB
          simp only [Finset.mem_union] at h
          rcases h with h1 | h2
          · exact Or.inl ⟨hz, h1⟩
          · exact Or.inr ⟨hz, h2⟩
        · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
      have hdisj : Disjoint (t ∩ U1) (t ∩ U2) := by
        rw [Finset.disjoint_iff_ne]
        intro a ha b hb hab
        subst hab
        exact (Finset.disjoint_iff_ne.mp hUdisj) a (Finset.mem_inter.mp ha).2 a
          (Finset.mem_inter.mp hb).2 rfl
      have hc : (t ∩ U1).card + (t ∩ U2).card = 3 := by
        rw [← Finset.card_union_of_disjoint hdisj, ← hTeq, htc]
      have hcard2' : (t ∩ U2).card = 1 := by omega
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard2'
      have hv' : v ∈ t ∩ U2 := by rw [hv]; simp
      obtain ⟨hvt, hvU2⟩ := Finset.mem_inter.mp hv'
      obtain ⟨z, hzU2, hzv, hvz⟩ := hminU2 v hvU2
      have hzB : z ∈ ngB H := hU2B hzU2
      have hzN : z ∈ (H.neighborFinset v) ∩ ngB H :=
        Finset.mem_inter.mpr ⟨(H.mem_neighborFinset v z).mpr hvz, hzB⟩
      rw [htp v hvt] at hzN
      have hz2 : z ∈ t ∩ U2 :=
        Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hzN, hzU2⟩
      rw [hv] at hz2
      simp only [Finset.mem_singleton] at hz2
      exact hzv hz2
    omega
  have hd1' := htri t1 ht1c ht1sub ht1p
  have hd2' := htri t2 ht2c (fun z hz => (Finset.mem_sdiff.mp (ht2sub hz)).1) ht2p'
  have hd3' := htri t3 ht3c ht3sub ht3p
  -- count U1 through the three triangles
  have hU1_split : (U1 ∩ t1).card + (U1 ∩ t2).card + (U1 ∩ t3).card = 4 := by
    have heq : U1 = (U1 ∩ t1) ∪ (U1 ∩ t2) ∪ (U1 ∩ t3) := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hz
        have hzb : z ∈ ngB H := hU1B hz
        have h := hBdecomp ▸ hzb
        simp only [Finset.mem_union] at h
        rcases h with (h | h) | h
        · exact Or.inl (Or.inl ⟨hz, h⟩)
        · exact Or.inl (Or.inr ⟨hz, h⟩)
        · exact Or.inr ⟨hz, h⟩
      · rintro ((⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩) <;> exact hz
    have d12 : Disjoint (U1 ∩ t1) (U1 ∩ t2) := by
      rw [Finset.disjoint_iff_ne]
      intro a ha b hb hab
      subst hab
      exact (Finset.disjoint_iff_ne.mp ht1t2disj) a (Finset.mem_inter.mp ha).2 a
        (Finset.mem_inter.mp hb).2 rfl
    have d123 : Disjoint ((U1 ∩ t1) ∪ (U1 ∩ t2)) (U1 ∩ t3) := by
      rw [Finset.disjoint_iff_ne]
      intro a ha c hc hac
      subst hac
      have haB : a ∈ t1 ∪ t2 := by
        rcases Finset.mem_union.mp ha with h | h
        · exact Finset.mem_union_left _ (Finset.mem_inter.mp h).2
        · exact Finset.mem_union_right _ (Finset.mem_inter.mp h).2
      have ha3 : a ∈ t3 := (Finset.mem_inter.mp hc).2
      exact (Finset.mem_sdiff.mp ha3).2 haB
    rw [← Finset.card_union_of_disjoint d12, ← Finset.card_union_of_disjoint d123,
      ← heq, hU1card]
  have he1 : (U1 ∩ t1).card = (t1 ∩ U1).card := by rw [Finset.inter_comm]
  have he2 : (U1 ∩ t2).card = (t2 ∩ U1).card := by rw [Finset.inter_comm]
  have he3 : (U1 ∩ t3).card = (t3 ∩ U1).card := by rw [Finset.inter_comm]
  rw [he1, he2, he3] at hU1_split
  rcases hd1' with h | h <;> rcases hd2' with h2 | h2 <;> rcases hd3' with h3 | h3 <;> omega

lemma card_four {a b c d : W} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset W).card = 4 := by
  rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h)
        · exact hab h
        · exact hac h
        · exact had h),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h)
        · exact hbc h
        · exact hbd h),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_singleton]; exact hcd),
      Finset.card_singleton]

/-- Kills sequence `(1,0)`. -/
lemma case_10 (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hconn : H.Connected) (hcard : Fintype.card W = 11)
    (hno : ∀ x y, ¬ GoodEdge H x y)
    {x : W} (hAeq : ngA H = {x}) (hdx : H.degree x = 4)
    (hq2 : ngq2 H = 0) (hα0 : ngα H x = 0) : False := by
  have hxA : x ∈ ngA H := by rw [hAeq]; simp
  have hp : ngp H = 1 := by
    have h : (ngA H).card = 1 := by rw [hAeq]; simp
    exact h
  have hb : ngb H = 10 := by
    have h : ngp H + ngb H = 11 := card_ngA_add_card_ngB H hmin hle5 hcard
    omega
  have hMB_eq : ngM H = ngB H := ngM_eq_ngB_of_q2_zero H hq2
  set U := H.neighborFinset x with hUdef
  have hUcard : U.card = 4 := by
    rw [hUdef, card_neighborFinset, hdx]
  have hNA : (H.neighborFinset x) ∩ ngA H = ∅ := by
    have h : ((H.neighborFinset x) ∩ ngA H).card = 0 := hα0
    exact Finset.card_eq_zero.mp h
  have hUB : ∀ u ∈ U, u ∈ ngB H := by
    intro u hu
    rw [hUdef] at hu
    have hux : H.Adj x u := (H.mem_neighborFinset x u).mp hu
    rcases mem_ngA_or_ngB H hmin hle5 (x := u) with h | h
    · exfalso
      have hmem : u ∈ (H.neighborFinset x) ∩ ngA H := Finset.mem_inter.mpr ⟨hu, h⟩
      rw [hNA] at hmem
      exact Finset.notMem_empty u hmem
    · exact h
  have hUsubB : U ⊆ ngB H := fun u hu => hUB u hu
  have hNB2 : ∀ u ∈ U, ((H.neighborFinset u) ∩ ngB H).card = 2 := by
    intro u hu
    have huM : u ∈ ngM H := by rw [hMB_eq]; exact hUB u hu
    have hux : H.Adj x u := by
      rw [hUdef] at hu
      exact (H.mem_neighborFinset x u).mp hu
    have h1 : ((H.neighborFinset u) ∩ ngA H).card = 1 := by
      have hle := (M_deg H hmin hle5 hno huM).2.1
      have hge : 1 ≤ ((H.neighborFinset u) ∩ ngA H).card := by
        have hmem : x ∈ (H.neighborFinset u) ∩ ngA H :=
          Finset.mem_inter.mpr ⟨(H.mem_neighborFinset u x).mpr hux.symm, hxA⟩
        exact Finset.card_pos.mpr ⟨x, hmem⟩
      omega
    have hdeg := (M_deg H hmin hle5 hno huM).1
    have hsp := card_neighbor_split H hmin hle5 u
    rw [hdeg] at hsp
    omega
  have hNB3 : ∀ w ∈ ngB H, w ∉ U → ((H.neighborFinset w) ∩ ngB H).card = 3 := by
    intro w hwB hwU
    have hwM : w ∈ ngM H := by rw [hMB_eq]; exact hwB
    have h0 : ((H.neighborFinset w) ∩ ngA H).card = 0 := by
      have hempty : (H.neighborFinset w) ∩ ngA H = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        obtain ⟨hzN, hzA⟩ := Finset.mem_inter.mp hz
        have hzx : z = x := by rw [hAeq] at hzA; simpa using hzA
        rw [hzx] at hzN
        have hwx : H.Adj w x := (H.mem_neighborFinset w x).mp hzN
        exact hwU (by rw [hUdef]; exact (H.mem_neighborFinset x w).mpr hwx.symm)
      rw [hempty]; simp
    have hdeg := (M_deg H hmin hle5 hno hwM).1
    have hsp := card_neighbor_split H hmin hle5 w
    rw [hdeg] at hsp
    omega
  set WS := ngB H \ U with hWdef
  have hWB : ∀ z ∈ WS, z ∈ ngB H := fun z hz => (Finset.mem_sdiff.mp hz).1
  have hWnotU : ∀ z ∈ WS, z ∉ U := fun z hz => (Finset.mem_sdiff.mp hz).2
  have hWcard : WS.card = 6 := by
    have h := Finset.card_sdiff_add_card_eq_card hUsubB
    rw [← hWdef] at h
    rw [hUcard] at h
    have hcardB : (ngB H).card = 10 := hb
    omega
  have hpart : ∀ b : W, (H.neighborFinset b) ∩ ngB H
      = ((H.neighborFinset b) ∩ U) ∪ ((H.neighborFinset b) ∩ WS) := by
    intro b
    ext z
    simp only [Finset.mem_inter, Finset.mem_union, hWdef, Finset.mem_sdiff]
    constructor
    · rintro ⟨hN, hB⟩
      by_cases hU : z ∈ U
      · exact Or.inl ⟨hN, hU⟩
      · exact Or.inr ⟨hN, hB, hU⟩
    · rintro (⟨hN, hU⟩ | ⟨hN, hB, _⟩)
      · exact ⟨hN, hUB z hU⟩
      · exact ⟨hN, hB⟩
  have hpartdisj : ∀ b : W, Disjoint ((H.neighborFinset b) ∩ U) ((H.neighborFinset b) ∩ WS) := by
    intro b
    rw [Finset.disjoint_iff_ne]
    intro a ha c hc hac
    subst hac
    exact hWnotU a (Finset.mem_inter.mp hc).2 (Finset.mem_inter.mp ha).2
  have hdU : ∀ u ∈ U, ((H.neighborFinset u) ∩ U).card = 1 ∨ ((H.neighborFinset u) ∩ U).card = 2 := by
    intro u hu
    have hge : 1 ≤ ((H.neighborFinset u) ∩ U).card := by
      have hux : H.Adj x u := by
        rw [hUdef] at hu
        exact (H.mem_neighborFinset x u).mp hu
      have huM : u ∈ ngM H := by rw [hMB_eq]; exact hUB u hu
      obtain ⟨z, hzM, hzu, huz, hxz⟩ := M_self_nbr' H hmin hle5 hno hxA hux huM
      have hzU : z ∈ U := by rw [hUdef]; exact (H.mem_neighborFinset x z).mpr hxz
      exact Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨(H.mem_neighborFinset u z).mpr huz, hzU⟩⟩
    have hle : ((H.neighborFinset u) ∩ U).card ≤ 2 := by
      have h := hNB2 u hu
      have hsub : (H.neighborFinset u) ∩ U ⊆ (H.neighborFinset u) ∩ ngB H := by
        intro z hz
        obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
        exact Finset.mem_inter.mpr ⟨h1, hUB z h2⟩
      have := Finset.card_le_card hsub
      omega
    omega
  by_cases hAll : ∀ u ∈ U, ((H.neighborFinset u) ∩ U).card = 2
  · -- Case A: no U-WS edges, WS is closed
    have hclosed : ∀ a ∈ WS, ∀ b, H.Adj a b → b ∈ WS := by
      intro a ha b hab
      obtain ⟨haB, haU⟩ := Finset.mem_sdiff.mp ha
      rcases mem_ngA_or_ngB H hmin hle5 (x := b) with hbA | hbB
      · exfalso
        have hbx : b = x := by rw [hAeq] at hbA; simpa using hbA
        rw [hbx] at hab
        exact haU (by rw [hUdef]; exact (H.mem_neighborFinset x a).mpr hab.symm)
      · refine Finset.mem_sdiff.mpr ⟨hbB, ?_⟩
        intro hbU
        have hB2 : ((H.neighborFinset b) ∩ ngB H).card = 2 := hNB2 b hbU
        have hU2 : ((H.neighborFinset b) ∩ U).card = 2 := hAll b hbU
        have hsub : (H.neighborFinset b) ∩ U ⊆ (H.neighborFinset b) ∩ ngB H := by
          intro z hz
          obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
          exact Finset.mem_inter.mpr ⟨h1, hUB z h2⟩
        have heq : (H.neighborFinset b) ∩ ngB H = (H.neighborFinset b) ∩ U := by
          have hc := Finset.card_le_card hsub
          rw [hU2, hB2] at hc
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        have hmem : a ∈ (H.neighborFinset b) ∩ ngB H :=
          Finset.mem_inter.mpr ⟨(H.mem_neighborFinset b a).mpr hab.symm, haB⟩
        rw [heq] at hmem
        exact haU (Finset.mem_inter.mp hmem).2
    have hWne : WS.Nonempty := Finset.card_pos.mp (by rw [hWcard]; omega)
    have hxW : x ∉ WS := by
      intro hxW
      have hxB : x ∈ ngB H := hWB x hxW
      exact (Finset.disjoint_iff_ne.mp (disjoint_ngA_ngB H)) x hxA x hxB rfl
    exact not_connected_of_closed H hconn hclosed hWne ⟨x, hxW⟩
  · push Not at hAll
    obtain ⟨u0, hu0U, hu0ne⟩ := hAll
    have hu0d : ((H.neighborFinset u0) ∩ U).card = 1 := by
      rcases hdU u0 hu0U with h | h
      · exact h
      · exact absurd h hu0ne
    obtain ⟨u2, hu0eq⟩ := Finset.card_eq_one.mp hu0d
    have hu0d' : (H.neighborFinset u0) ∩ U = {u2} := hu0eq
    have hu2mem : u2 ∈ (H.neighborFinset u0) ∩ U := by rw [hu0d']; simp
    have hu2U : u2 ∈ U := (Finset.mem_inter.mp hu2mem).2
    have hu0U' : u0 ∈ U := hu0U
    have hu0u2 : H.Adj u0 u2 := (H.mem_neighborFinset u0 u2).mp (Finset.mem_inter.mp hu2mem).1
    by_cases hu2d : ((H.neighborFinset u2) ∩ U).card = 2
    · -- Case B
      have hcardB0 : ((H.neighborFinset u0) ∩ ngB H).card = 2 := hNB2 u0 hu0U
      have hWpart : ((H.neighborFinset u0) ∩ WS).card = 1 := by
        have h := Finset.card_union_of_disjoint (hpartdisj u0)
        rw [← hpart u0] at h
        rw [hu0d', hcardB0] at h
        simp only [Finset.card_singleton] at h
        omega
      obtain ⟨w, hweq⟩ := Finset.card_eq_one.mp hWpart
      have hwmem : w ∈ (H.neighborFinset u0) ∩ WS := by rw [hweq]; simp
      obtain ⟨hwu0N, hwW⟩ := Finset.mem_inter.mp hwmem
      have hwB : w ∈ ngB H := hWB w hwW
      have hwU : w ∉ U := hWnotU w hwW
      have hu0w : H.Adj u0 w := (H.mem_neighborFinset u0 w).mp hwu0N
      have hu0M : u0 ∈ ngM H := by rw [hMB_eq]; exact hUB u0 hu0U
      have hwM : w ∈ ngM H := by rw [hMB_eq]; exact hwB
      obtain ⟨z, hzM, hzu0, hzw⟩ := M_triangle H hmin hle5 hno hu0M hwM hu0w
      have hzB : z ∈ ngB H := by rw [hMB_eq] at hzM; exact hzM
      have hzN : z ∈ (H.neighborFinset u0) ∩ ngB H :=
        Finset.mem_inter.mpr ⟨(H.mem_neighborFinset u0 z).mpr hzu0, hzB⟩
      have hpair : (H.neighborFinset u0) ∩ ngB H = {u2, w} := by
        have hsub : ({u2, w} : Finset W) ⊆ (H.neighborFinset u0) ∩ ngB H := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with h | h
          · rw [h]; exact Finset.mem_inter.mpr
              ⟨(H.mem_neighborFinset u0 u2).mpr hu0u2, hUB u2 hu2U⟩
          · rw [h]; exact Finset.mem_inter.mpr ⟨hwu0N, hwB⟩
        have hc2 : ({u2, w} : Finset W).card = 2 := by
          rw [Finset.card_insert_of_notMem (by
                simp only [Finset.mem_singleton]
                intro h
                exact hwU (h ▸ hu2U)), Finset.card_singleton]
        have hc := Finset.card_le_card hsub
        rw [hc2, hcardB0] at hc
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      rw [hpair] at hzN
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
      have hzu2 : z = u2 := by
        rcases hzN with h | h
        · exact h
        · exfalso
          rw [h] at hzw
          exact H.irrefl hzw
      have hwu2 : H.Adj w u2 := by
        rw [hzu2] at hzw
        exact hzw
      have hNBu2 : ((H.neighborFinset u2) ∩ ngB H).card = 2 := hNB2 u2 hu2U
      have heq2 : (H.neighborFinset u2) ∩ ngB H = (H.neighborFinset u2) ∩ U := by
        have hsub : (H.neighborFinset u2) ∩ U ⊆ (H.neighborFinset u2) ∩ ngB H := by
          intro a ha
          obtain ⟨h1, h2⟩ := Finset.mem_inter.mp ha
          exact Finset.mem_inter.mpr ⟨h1, hUB a h2⟩
        have hc := Finset.card_le_card hsub
        rw [hu2d, hNBu2] at hc
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hwu2mem : w ∈ (H.neighborFinset u2) ∩ ngB H :=
        Finset.mem_inter.mpr ⟨(H.mem_neighborFinset u2 w).mpr hwu2.symm, hwB⟩
      rw [heq2] at hwu2mem
      exact hwU (Finset.mem_inter.mp hwu2mem).2
    · -- Case C: dU(u2) = 1
      have hu2d1 : ((H.neighborFinset u2) ∩ U).card = 1 := by
        rcases hdU u2 hu2U with h | h
        · exact h
        · exact absurd h hu2d
      obtain ⟨z2, hu2eqraw⟩ := Finset.card_eq_one.mp hu2d1
      have hz2mem : z2 ∈ (H.neighborFinset u2) ∩ U := by rw [hu2eqraw]; simp
      have hu0in : u0 ∈ (H.neighborFinset u2) ∩ U :=
        Finset.mem_inter.mpr ⟨(H.mem_neighborFinset u2 u0).mpr hu0u2.symm, hu0U⟩
      have hu0z2 : u0 = z2 := by
        rw [hu2eqraw] at hu0in
        simpa using hu0in
      have hu2d' : (H.neighborFinset u2) ∩ U = {u0} := by
        rw [hu0z2]
        exact hu2eqraw
      have hneq02 : u0 ≠ u2 := fun h => by rw [h] at hu0u2; exact H.irrefl hu0u2
      -- the remaining two vertices of U
      have hpairU : ({u0, u2} : Finset W) ⊆ U := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with h | h
        · rw [h]; exact hu0U
        · rw [h]; exact hu2U
      have hpairUcard : ({u0, u2} : Finset W).card = 2 := by
        rw [Finset.card_insert_of_notMem (by
              simp only [Finset.mem_singleton]; exact hneq02), Finset.card_singleton]
      set Up := U \ {u0, u2} with hUpdef
      have hUpcard : Up.card = 2 := by
        have h := Finset.card_sdiff_add_card_eq_card hpairU
        rw [← hUpdef] at h
        rw [hpairUcard, hUcard] at h
        omega
      have hUpN : ∀ u ∈ Up, (H.neighborFinset u) ∩ U = Up.erase u := by
        intro u hu
        obtain ⟨huU, hunot⟩ := Finset.mem_sdiff.mp hu
        have hune0 : u ≠ u0 := fun h => hunot (by rw [h]; simp)
        have hune2 : u ≠ u2 := fun h => hunot (by rw [h]; simp)
        have hsub : (H.neighborFinset u) ∩ U ⊆ Up.erase u := by
          intro a ha
          obtain ⟨haN, haU⟩ := Finset.mem_inter.mp ha
          have hua : H.Adj u a := (H.mem_neighborFinset u a).mp haN
          refine Finset.mem_erase.mpr ⟨(fun h => ?_), ?_⟩
          · rw [h] at haN
            exact H.irrefl ((H.mem_neighborFinset u u).mp haN)
          · refine Finset.mem_sdiff.mpr ⟨haU, ?_⟩
            intro ha02
            have ha02' : a = u0 ∨ a = u2 := by simpa using ha02
            rcases ha02' with h | h
            · rw [h] at hua
              have hu : u ∈ (H.neighborFinset u0) ∩ U :=
                Finset.mem_inter.mpr ⟨(H.mem_neighborFinset u0 u).mpr hua.symm, huU⟩
              rw [hu0d'] at hu
              simp only [Finset.mem_singleton] at hu
              exact hune2 hu
            · rw [h] at hua
              have hu : u ∈ (H.neighborFinset u2) ∩ U :=
                Finset.mem_inter.mpr ⟨(H.mem_neighborFinset u2 u).mpr hua.symm, huU⟩
              rw [hu2d'] at hu
              simp only [Finset.mem_singleton] at hu
              exact hune0 hu
        have hcarderase : (Up.erase u).card = 1 := by
          rw [Finset.card_erase_of_mem hu, hUpcard]
        have hge : 1 ≤ ((H.neighborFinset u) ∩ U).card := by
          rcases hdU u huU with h | h <;> omega
        apply Finset.eq_of_subset_of_card_le hsub
        omega
      obtain ⟨u3, u4, h34, hUpEq⟩ := Finset.card_eq_two.mp hUpcard
      have hu3Up : u3 ∈ Up := by rw [hUpEq]; simp
      have hu4Up : u4 ∈ Up := by rw [hUpEq]; simp
      have hu3U : u3 ∈ U := (Finset.mem_sdiff.mp hu3Up).1
      have hu4U : u4 ∈ U := (Finset.mem_sdiff.mp hu4Up).1
      have hUeq : U = {u0, u2, u3, u4} := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hz
          by_cases h0 : z = u0
          · exact Or.inl h0
          by_cases h2 : z = u2
          · exact Or.inr (Or.inl h2)
          have hzP : z ∈ Up := Finset.mem_sdiff.mpr ⟨hz, by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h)
            · exact h0 h
            · exact h2 h⟩
          have hmem := hUpEq ▸ hzP
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
        · rintro (h | h | h | h)
          · rw [h]; exact hu0U
          · rw [h]; exact hu2U
          · rw [h]; exact hu3U
          · rw [h]; exact hu4U
      have hdU1 : ∀ u ∈ U, ((H.neighborFinset u) ∩ U).card = 1 := by
        intro u hu
        rcases hdU u hu with h | h
        · exact h
        · exfalso
          have hu4' : u ∈ ({u0, u2, u3, u4} : Finset W) := by rw [← hUeq]; exact hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu4'
          rcases hu4' with h' | h' | h' | h'
          · rw [h'] at h; rw [hu0d] at h; omega
          · rw [h'] at h; rw [hu2d1] at h; omega
          · rw [h'] at h
            have hz := hUpN u3 hu3Up
            have hc : ((H.neighborFinset u3) ∩ U).card = (Up.erase u3).card := by rw [hz]
            rw [Finset.card_erase_of_mem hu3Up, hUpcard] at hc
            omega
          · rw [h'] at h
            have hz := hUpN u4 hu4Up
            have hc : ((H.neighborFinset u4) ∩ U).card = (Up.erase u4).card := by rw [hz]
            rw [Finset.card_erase_of_mem hu4Up, hUpcard] at hc
            omega
      have hWn : ∀ u ∈ U, ((H.neighborFinset u) ∩ WS).card = 1 := by
        intro u hu
        have h := Finset.card_union_of_disjoint (hpartdisj u)
        rw [← hpart u] at h
        rw [hdU1 u hu, hNB2 u hu] at h
        omega
      -- the four WS-neighbours
      obtain ⟨wA, hwAeq0⟩ := Finset.card_eq_one.mp (hWn u0 hu0U)
      have hwAeq : (H.neighborFinset u0) ∩ WS = {wA} := hwAeq0
      have hwAmem : wA ∈ (H.neighborFinset u0) ∩ WS := by rw [hwAeq]; simp
      have hwAW : wA ∈ WS := (Finset.mem_inter.mp hwAmem).2
      have hu0wA : H.Adj u0 wA := (H.mem_neighborFinset u0 wA).mp (Finset.mem_inter.mp hwAmem).1
      obtain ⟨wB0, hwB0eq⟩ := Finset.card_eq_one.mp (hWn u3 hu3U)
      have hwBeq0 : (H.neighborFinset u3) ∩ WS = {wB0} := hwB0eq
      have hwB0mem : wB0 ∈ (H.neighborFinset u3) ∩ WS := by rw [hwBeq0]; simp
      have hwB0W : wB0 ∈ WS := (Finset.mem_inter.mp hwB0mem).2
      have hu3wB : H.Adj u3 wB0 := (H.mem_neighborFinset u3 wB0).mp (Finset.mem_inter.mp hwB0mem).1
      -- N(u0) ∩ B = {u2, wA}
      have hpairA : (H.neighborFinset u0) ∩ ngB H = {u2, wA} := by
        have hsub : ({u2, wA} : Finset W) ⊆ (H.neighborFinset u0) ∩ ngB H := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with h | h
          · rw [h]; exact Finset.mem_inter.mpr
              ⟨(H.mem_neighborFinset u0 u2).mpr hu0u2, hUB u2 hu2U⟩
          · rw [h]; exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset u0 wA).mpr hu0wA, hWB wA hwAW⟩
        have hc2 : ({u2, wA} : Finset W).card = 2 := by
          rw [Finset.card_insert_of_notMem (by
                simp only [Finset.mem_singleton]
                intro h
                exact hWnotU wA hwAW (h ▸ hu2U)), Finset.card_singleton]
        have hB2 := hNB2 u0 hu0U
        have hc := Finset.card_le_card hsub
        rw [hc2, hB2] at hc
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      -- wA ~ u2
      have hwAu2 : H.Adj wA u2 := by
        have hu0M : u0 ∈ ngM H := by rw [hMB_eq]; exact hUB u0 hu0U
        have hwAM : wA ∈ ngM H := by rw [hMB_eq]; exact hWB wA hwAW
        obtain ⟨z, hzM, hzu0, hzw⟩ := M_triangle H hmin hle5 hno hu0M hwAM hu0wA
        have hzB : z ∈ ngB H := by rw [hMB_eq] at hzM; exact hzM
        have hzN : z ∈ (H.neighborFinset u0) ∩ ngB H :=
          Finset.mem_inter.mpr ⟨(H.mem_neighborFinset u0 z).mpr hzu0, hzB⟩
        rw [hpairA] at hzN
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
        rcases hzN with h | h
        · rw [h] at hzw; exact hzw
        · exfalso; rw [h] at hzw; exact H.irrefl hzw
      -- N(u2) ∩ WS = {wA}
      have hN2W : (H.neighborFinset u2) ∩ WS = {wA} := by
        have hsub : ({wA} : Finset W) ⊆ (H.neighborFinset u2) ∩ WS := by
          intro a ha
          simp only [Finset.mem_singleton] at ha
          rw [ha]
          exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset u2 wA).mpr hwAu2.symm, hwAW⟩
        have hWn2 := hWn u2 hu2U
        have hcs : ({wA} : Finset W).card = 1 := Finset.card_singleton wA
        have hc := Finset.card_le_card hsub
        rw [hcs, hWn2] at hc
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      -- N(u3) ∩ B = {u4, wB0}
      have hpairB : (H.neighborFinset u3) ∩ ngB H = {u4, wB0} := by
        have hsub : ({u4, wB0} : Finset W) ⊆ (H.neighborFinset u3) ∩ ngB H := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with h | h
          · rw [h]
            have h34adj : H.Adj u3 u4 := by
              have hz := hUpN u3 hu3Up
              have : u4 ∈ (H.neighborFinset u3) ∩ U := by
                rw [hz]; exact Finset.mem_erase.mpr ⟨h34.symm, by rw [hUpEq]; simp⟩
              exact (H.mem_neighborFinset u3 u4).mp (Finset.mem_inter.mp this).1
            exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset u3 u4).mpr h34adj, hUB u4 hu4U⟩
          · rw [h]; exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset u3 wB0).mpr hu3wB, hWB wB0 hwB0W⟩
        have hc2 : ({u4, wB0} : Finset W).card = 2 := by
          rw [Finset.card_insert_of_notMem (by
                simp only [Finset.mem_singleton]
                intro h
                exact hWnotU wB0 hwB0W (h ▸ hu4U)), Finset.card_singleton]
        have hB3 := hNB2 u3 hu3U
        have hc := Finset.card_le_card hsub
        rw [hc2, hB3] at hc
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hwBu4 : H.Adj wB0 u4 := by
        have hu3M : u3 ∈ ngM H := by rw [hMB_eq]; exact hUB u3 hu3U
        have hwBM : wB0 ∈ ngM H := by rw [hMB_eq]; exact hWB wB0 hwB0W
        obtain ⟨z, hzM, hzu, hzw⟩ := M_triangle H hmin hle5 hno hu3M hwBM hu3wB
        have hzB : z ∈ ngB H := by rw [hMB_eq] at hzM; exact hzM
        have hzN : z ∈ (H.neighborFinset u3) ∩ ngB H :=
          Finset.mem_inter.mpr ⟨(H.mem_neighborFinset u3 z).mpr hzu, hzB⟩
        rw [hpairB] at hzN
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
        rcases hzN with h | h
        · rw [h] at hzw; exact hzw
        · exfalso; rw [h] at hzw; exact H.irrefl hzw
      have hN4W : (H.neighborFinset u4) ∩ WS = {wB0} := by
        have hsub : ({wB0} : Finset W) ⊆ (H.neighborFinset u4) ∩ WS := by
          intro a ha
          simp only [Finset.mem_singleton] at ha
          rw [ha]
          exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset u4 wB0).mpr hwBu4.symm, hwB0W⟩
        have hWn4 := hWn u4 hu4U
        have hcs : ({wB0} : Finset W).card = 1 := Finset.card_singleton wB0
        have hc := Finset.card_le_card hsub
        rw [hcs, hWn4] at hc
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hwAneB : wA ≠ wB0 := by
        intro heq
        have hsub : ({u0, u2, u3, u4} : Finset W) ⊆ (H.neighborFinset wB0) ∩ ngB H := by
          intro c hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with h | h | h | h
          · rw [h]
            exact Finset.mem_inter.mpr
              ⟨(H.mem_neighborFinset wB0 u0).mpr (heq ▸ hu0wA.symm), hUB u0 hu0U⟩
          · rw [h]
            exact Finset.mem_inter.mpr
              ⟨(H.mem_neighborFinset wB0 u2).mpr (heq ▸ hwAu2), hUB u2 hu2U⟩
          · rw [h]
            exact Finset.mem_inter.mpr
              ⟨(H.mem_neighborFinset wB0 u3).mpr hu3wB.symm, hUB u3 hu3U⟩
          · rw [h]
            exact Finset.mem_inter.mpr
              ⟨(H.mem_neighborFinset wB0 u4).mpr hwBu4, hUB u4 hu4U⟩
        have hd02 : u0 ≠ u2 := hneq02
        have hd03 : u0 ≠ u3 := fun h => (Finset.mem_sdiff.mp hu3Up).2 (by rw [← h]; simp)
        have hd04 : u0 ≠ u4 := fun h => (Finset.mem_sdiff.mp hu4Up).2 (by rw [← h]; simp)
        have hd23 : u2 ≠ u3 := fun h => (Finset.mem_sdiff.mp hu3Up).2 (by rw [← h]; simp)
        have hd24 : u2 ≠ u4 := fun h => (Finset.mem_sdiff.mp hu4Up).2 (by rw [← h]; simp)
        have hcard4 : ({u0, u2, u3, u4} : Finset W).card = 4 :=
          card_four hd02 hd03 hd04 hd23 hd24 h34
        have hc := Finset.card_le_card hsub
        rw [hcard4, hNB3 wB0 (hWB wB0 hwB0W) (hWnotU wB0 hwB0W)] at hc
        omega
      -- W0 = WS \ {wA, wB0}
      have hwABsub : ({wA, wB0} : Finset W) ⊆ WS := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h
        · rw [h]; exact hwAW
        · rw [h]; exact hwB0W
      set W0 := WS \ {wA, wB0} with hW0def
      have hW0card : W0.card = 4 := by
        have h := Finset.card_sdiff_add_card_eq_card hwABsub
        rw [← hW0def] at h
        have hc2 : ({wA, wB0} : Finset W).card = 2 := by
          rw [Finset.card_insert_of_notMem (by
                simp only [Finset.mem_singleton]; exact hwAneB), Finset.card_singleton]
        rw [hc2, hWcard] at h
        omega
      have hW0noU : ∀ z ∈ W0, (H.neighborFinset z) ∩ U = ∅ := by
        intro z hz
        obtain ⟨hzW, hznot⟩ := Finset.mem_sdiff.mp hz
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        obtain ⟨hzuN, huU⟩ := Finset.mem_inter.mp hu
        have hzu : H.Adj z u := (H.mem_neighborFinset z u).mp hzuN
        have hzmem : z ∈ (H.neighborFinset u) ∩ WS :=
          Finset.mem_inter.mpr ⟨(H.mem_neighborFinset u z).mpr hzu.symm, hzW⟩
        have hu4' : u ∈ ({u0, u2, u3, u4} : Finset W) := by rw [← hUeq]; exact huU
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu4'
        rcases hu4' with h' | h' | h' | h'
        · rw [h'] at hzmem; rw [hwAeq] at hzmem
          simp only [Finset.mem_singleton] at hzmem
          exact hznot (by rw [hzmem]; simp)
        · rw [h'] at hzmem; rw [hN2W] at hzmem
          simp only [Finset.mem_singleton] at hzmem
          exact hznot (by rw [hzmem]; simp)
        · rw [h'] at hzmem; rw [hwBeq0] at hzmem
          simp only [Finset.mem_singleton] at hzmem
          exact hznot (by rw [hzmem]; simp)
        · rw [h'] at hzmem; rw [hN4W] at hzmem
          simp only [Finset.mem_singleton] at hzmem
          exact hznot (by rw [hzmem]; simp)
      have hW0deg : ∀ z ∈ W0, ((H.neighborFinset z) ∩ WS).card = 3 := by
        intro z hz
        have hzW : z ∈ WS := (Finset.mem_sdiff.mp hz).1
        have hzB : z ∈ ngB H := hWB z hzW
        have h := Finset.card_union_of_disjoint (hpartdisj z)
        rw [← hpart z] at h
        rw [hNB3 z hzB (hWnotU z hzW), hW0noU z hz] at h
        simp at h
        omega
      -- WS-neighbour of wA: a
      have hwAU : (H.neighborFinset wA) ∩ U = {u0, u2} := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hzN, hzU⟩
          have haz : H.Adj wA z := (H.mem_neighborFinset wA z).mp hzN
          have hzmem : wA ∈ (H.neighborFinset z) ∩ WS :=
            Finset.mem_inter.mpr ⟨(H.mem_neighborFinset z wA).mpr haz.symm, hwAW⟩
          have hz4' : z ∈ ({u0, u2, u3, u4} : Finset W) := by rw [← hUeq]; exact hzU
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz4'
          rcases hz4' with h' | h' | h' | h'
          · exact Or.inl h'
          · exact Or.inr h'
          · rw [h'] at hzmem; rw [hwBeq0] at hzmem
            simp only [Finset.mem_singleton] at hzmem
            exact absurd hzmem hwAneB
          · rw [h'] at hzmem; rw [hN4W] at hzmem
            simp only [Finset.mem_singleton] at hzmem
            exact absurd hzmem hwAneB
        · rintro (h | h)
          · rw [h]; exact ⟨(H.mem_neighborFinset wA u0).mpr hu0wA.symm, hu0U⟩
          · rw [h]; exact ⟨(H.mem_neighborFinset wA u2).mpr hwAu2, hu2U⟩
      have hwAWn : ((H.neighborFinset wA) ∩ WS).card = 1 := by
        have h := Finset.card_union_of_disjoint (hpartdisj wA)
        rw [← hpart wA] at h
        rw [hwAU, hNB3 wA (hWB wA hwAW) (hWnotU wA hwAW)] at h
        have hc2 : ({u0, u2} : Finset W).card = 2 := by
          rw [Finset.card_insert_of_notMem (by
                simp only [Finset.mem_singleton]; exact hneq02), Finset.card_singleton]
        rw [hc2] at h
        omega
      obtain ⟨a, haeq⟩ := Finset.card_eq_one.mp hwAWn
      have haWn : (H.neighborFinset wA) ∩ WS = {a} := haeq
      have hamem : a ∈ (H.neighborFinset wA) ∩ WS := by rw [haWn]; simp
      have haW : a ∈ WS := (Finset.mem_inter.mp hamem).2
      have hwAa : H.Adj wA a := (H.mem_neighborFinset wA a).mp (Finset.mem_inter.mp hamem).1
      -- WS-neighbour of wB0: b
      have hwBU : (H.neighborFinset wB0) ∩ U = {u3, u4} := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hzN, hzU⟩
          have hbz : H.Adj wB0 z := (H.mem_neighborFinset wB0 z).mp hzN
          have hzmem : wB0 ∈ (H.neighborFinset z) ∩ WS :=
            Finset.mem_inter.mpr ⟨(H.mem_neighborFinset z wB0).mpr hbz.symm, hwB0W⟩
          have hz4' : z ∈ ({u0, u2, u3, u4} : Finset W) := by rw [← hUeq]; exact hzU
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz4'
          rcases hz4' with h' | h' | h' | h'
          · rw [h'] at hzmem; rw [hwAeq] at hzmem
            simp only [Finset.mem_singleton] at hzmem
            exact absurd hzmem.symm hwAneB
          · rw [h'] at hzmem; rw [hN2W] at hzmem
            simp only [Finset.mem_singleton] at hzmem
            exact absurd hzmem.symm hwAneB
          · exact Or.inl h'
          · exact Or.inr h'
        · rintro (h | h)
          · rw [h]; exact ⟨(H.mem_neighborFinset wB0 u3).mpr hu3wB.symm, hu3U⟩
          · rw [h]; exact ⟨(H.mem_neighborFinset wB0 u4).mpr hwBu4, hu4U⟩
      have hwBWn : ((H.neighborFinset wB0) ∩ WS).card = 1 := by
        have h := Finset.card_union_of_disjoint (hpartdisj wB0)
        rw [← hpart wB0] at h
        rw [hwBU, hNB3 wB0 (hWB wB0 hwB0W) (hWnotU wB0 hwB0W)] at h
        have hc2 : ({u3, u4} : Finset W).card = 2 := by
          rw [Finset.card_insert_of_notMem (by
                simp only [Finset.mem_singleton]; exact h34), Finset.card_singleton]
        rw [hc2] at h
        omega
      obtain ⟨b, hbeq⟩ := Finset.card_eq_one.mp hwBWn
      have hbWn : (H.neighborFinset wB0) ∩ WS = {b} := hbeq
      have hbmem : b ∈ (H.neighborFinset wB0) ∩ WS := by rw [hbWn]; simp
      have hbW : b ∈ WS := (Finset.mem_inter.mp hbmem).2
      have hwBb : H.Adj wB0 b := (H.mem_neighborFinset wB0 b).mp (Finset.mem_inter.mp hbmem).1
      by_cases h1 : a = wB0
      · -- subcase 1: a = wB0 (wA ~ wB0)
        exfalso
        have hB2eq : b = wA := by
          have : wA ∈ (H.neighborFinset wB0) ∩ WS :=
            Finset.mem_inter.mpr ⟨(H.mem_neighborFinset wB0 wA).mpr (h1 ▸ hwAa).symm, hwAW⟩
          rw [hbWn] at this
          have hwb : wA = b := by simpa using this
          simpa using hwb.symm
        have hwAwB : H.Adj wA wB0 := h1 ▸ hwAa
        have hwAM : wA ∈ ngM H := by rw [hMB_eq]; exact hWB wA hwAW
        have hwBM : wB0 ∈ ngM H := by rw [hMB_eq]; exact hWB wB0 hwB0W
        obtain ⟨z, hzM, hzwA, hzwB⟩ := M_triangle H hmin hle5 hno hwAM hwBM hwAwB
        have hzB : z ∈ ngB H := by rw [hMB_eq] at hzM; exact hzM
        have hzA : z ∈ (H.neighborFinset wA) ∩ ngB H :=
          Finset.mem_inter.mpr ⟨(H.mem_neighborFinset wA z).mpr hzwA, hzB⟩
        have hzB' : z ∈ (H.neighborFinset wB0) ∩ ngB H :=
          Finset.mem_inter.mpr ⟨(H.mem_neighborFinset wB0 z).mpr hzwB, hzB⟩
        have hdisjA : z ∈ (H.neighborFinset wA) ∩ U ∨ z ∈ (H.neighborFinset wA) ∩ WS := by
          have hh : z ∈ ((H.neighborFinset wA) ∩ U) ∪ ((H.neighborFinset wA) ∩ WS) := by
            rw [← hpart wA]; exact hzA
          simpa only [Finset.mem_union] using hh
        have hdisjB : z ∈ (H.neighborFinset wB0) ∩ U ∨ z ∈ (H.neighborFinset wB0) ∩ WS := by
          have hh : z ∈ ((H.neighborFinset wB0) ∩ U) ∪ ((H.neighborFinset wB0) ∩ WS) := by
            rw [← hpart wB0]; exact hzB'
          simpa only [Finset.mem_union] using hh
        rcases hdisjA with hA | hA
        · have hz12 : z = u0 ∨ z = u2 := by
            rw [hwAU] at hA
            simpa using hA
          rcases hdisjB with hB' | hB'
          · have hz34 : z = u3 ∨ z = u4 := by
              rw [hwBU] at hB'
              simpa using hB'
            have hd03 : u0 ≠ u3 := fun h => (Finset.mem_sdiff.mp hu3Up).2 (by rw [← h]; simp)
            have hd04 : u0 ≠ u4 := fun h => (Finset.mem_sdiff.mp hu4Up).2 (by rw [← h]; simp)
            have hd23 : u2 ≠ u3 := fun h => (Finset.mem_sdiff.mp hu3Up).2 (by rw [← h]; simp)
            have hd24 : u2 ≠ u4 := fun h => (Finset.mem_sdiff.mp hu4Up).2 (by rw [← h]; simp)
            rcases hz12 with h' | h' <;> rcases hz34 with h'' | h''
            · exact hd03 (h'.symm.trans h'')
            · exact hd04 (h'.symm.trans h'')
            · exact hd23 (h'.symm.trans h'')
            · exact hd24 (h'.symm.trans h'')
          · have hzz : z = wA := by
              rw [hbWn] at hB'
              rw [hB2eq] at hB'
              simpa using hB'
            rw [hzz] at hzwA
            exact H.irrefl hzwA
        · have hzz : z = wB0 := by
            rw [haWn, h1] at hA
            simpa using hA
          rw [hzz] at hzwB
          exact H.irrefl hzwB
      · by_cases h2 : a = b
        · -- subcase 2a: a = b ∈ W0
          exfalso
          have haW0 : a ∈ W0 := Finset.mem_sdiff.mpr ⟨haW, by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h)
            · exact hwAa.ne h.symm
            · exact h1 h⟩
          have haU0 : (H.neighborFinset a) ∩ U = ∅ := hW0noU a haW0
          have haWdeg : ((H.neighborFinset a) ∩ WS).card = 3 := hW0deg a haW0
          have hadegB : ((H.neighborFinset a) ∩ ngB H).card = 3 := by
            have h := Finset.card_union_of_disjoint (hpartdisj a)
            rw [← hpart a] at h
            rw [haU0, haWdeg] at h
            simpa using h
          -- every z ∈ W0 \ {a} is adjacent to a
          have hzadj : ∀ z ∈ W0.erase a, H.Adj a z := by
            intro z hz
            have hzne : z ≠ a := (Finset.mem_erase.mp hz).1
            have hzW0 : z ∈ W0 := (Finset.mem_erase.mp hz).2
            have hzW : z ∈ WS := (Finset.mem_sdiff.mp hzW0).1
            have hznotAB : z ∉ ({wA, wB0} : Finset W) := (Finset.mem_sdiff.mp hzW0).2
            have hzdeg := hW0deg z hzW0
            have hzsub : (H.neighborFinset z) ∩ WS ⊆ W0.erase z := by
              intro c hc
              obtain ⟨hcN, hcW⟩ := Finset.mem_inter.mp hc
              have hzc : H.Adj z c := (H.mem_neighborFinset z c).mp hcN
              have hczne : c ≠ z := hzc.ne.symm
              refine Finset.mem_erase.mpr ⟨hczne, Finset.mem_sdiff.mpr ⟨hcW, ?_⟩⟩
              intro hcAB
              have hcAB' : c = wA ∨ c = wB0 := by simpa using hcAB
              rcases hcAB' with h' | h'
              · have hmem : z ∈ (H.neighborFinset wA) ∩ WS :=
                  Finset.mem_inter.mpr ⟨(H.mem_neighborFinset wA z).mpr (h' ▸ hzc).symm, hzW⟩
                rw [haWn] at hmem
                simp only [Finset.mem_singleton] at hmem
                exact hzne hmem
              · have hmem : z ∈ (H.neighborFinset wB0) ∩ WS :=
                  Finset.mem_inter.mpr ⟨(H.mem_neighborFinset wB0 z).mpr (h' ▸ hzc).symm, hzW⟩
                rw [hbWn] at hmem
                simp only [Finset.mem_singleton] at hmem
                rw [← h2] at hmem
                exact hzne hmem
            have hcarderase : (W0.erase z).card = 3 := by
              rw [Finset.card_erase_of_mem hzW0, hW0card]
            have heq := Finset.eq_of_subset_of_card_le hzsub (by omega)
            have haz : a ∈ (H.neighborFinset z) ∩ WS := by
              rw [heq]
              exact Finset.mem_erase.mpr ⟨hzne.symm, haW0⟩
            exact ((H.mem_neighborFinset z a).mp (Finset.mem_inter.mp haz).1).symm
          -- five distinct neighbours of a
          have hSsub : (({wA, wB0} : Finset W) ∪ (W0.erase a)) ⊆ (H.neighborFinset a) ∩ WS := by
            intro c hc
            rcases Finset.mem_union.mp hc with hc1 | hc1
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hc1
              rcases hc1 with h' | h'
              · rw [h']
                exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset a wA).mpr hwAa.symm, hwAW⟩
              · rw [h']
                exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset a wB0).mpr (h2.symm ▸ hwBb).symm, hwB0W⟩
            · exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset a c).mpr (hzadj c hc1),
                (Finset.mem_sdiff.mp (Finset.mem_erase.mp hc1).2).1⟩
          have hSdisj : Disjoint ({wA, wB0} : Finset W) (W0.erase a) := by
            rw [Finset.disjoint_iff_ne]
            intro c hc d hd hcd
            subst hcd
            simp only [Finset.mem_insert, Finset.mem_singleton] at hc
            have hdW0 : c ∈ W0 := (Finset.mem_erase.mp hd).2
            have hcnot : c ∉ ({wA, wB0} : Finset W) := (Finset.mem_sdiff.mp hdW0).2
            exact hcnot (by simpa using hc)
          have hScard : ((({wA, wB0} : Finset W) ∪ (W0.erase a))).card = 5 := by
            rw [Finset.card_union_of_disjoint hSdisj]
            have hc2 : ({wA, wB0} : Finset W).card = 2 := by
              rw [Finset.card_insert_of_notMem (by
                    simp only [Finset.mem_singleton]; exact hwAneB), Finset.card_singleton]
            have hce : (W0.erase a).card = 3 := by
              rw [Finset.card_erase_of_mem haW0, hW0card]
            omega
          have hle := Finset.card_le_card hSsub
          rw [hScard, haWdeg] at hle
          omega
        · -- subcase 2b: a ≠ b, both in W0
          exfalso
          have haW0 : a ∈ W0 := Finset.mem_sdiff.mpr ⟨haW, by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h)
            · exact hwAa.ne h.symm
            · exact h1 h⟩
          have hbneA : b ≠ wA := by
            intro h
            have hmem : wB0 ∈ (H.neighborFinset wA) ∩ WS :=
              Finset.mem_inter.mpr ⟨(H.mem_neighborFinset wA wB0).mpr (h ▸ hwBb).symm, hwB0W⟩
            rw [haWn] at hmem
            simp only [Finset.mem_singleton] at hmem
            exact h1 hmem.symm
          have hbW0 : b ∈ W0 := Finset.mem_sdiff.mpr ⟨hbW, by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h)
            · exact hbneA h
            · exact hwBb.ne h.symm⟩
          have hbU0 : (H.neighborFinset b) ∩ U = ∅ := hW0noU b hbW0
          have hbWdeg : ((H.neighborFinset b) ∩ WS).card = 3 := hW0deg b hbW0
          have haU0 : (H.neighborFinset a) ∩ U = ∅ := hW0noU a haW0
          have haWdeg : ((H.neighborFinset a) ∩ WS).card = 3 := hW0deg a haW0
          -- Z2 := W0 \ {a, b}, card 2
          have habsub : ({a, b} : Finset W) ⊆ W0 := by
            intro c hc
            simp only [Finset.mem_insert, Finset.mem_singleton] at hc
            rcases hc with h | h
            · rw [h]; exact haW0
            · rw [h]; exact hbW0
          set Z2 := W0 \ ({a, b} : Finset W) with hZ2def
          have hZ2card : Z2.card = 2 := by
            have h := Finset.card_sdiff_add_card_eq_card habsub
            rw [← hZ2def] at h
            have hc2 : ({a, b} : Finset W).card = 2 := by
              rw [Finset.card_insert_of_notMem (by
                    simp only [Finset.mem_singleton]
                    exact fun h' => h2 h'), Finset.card_singleton]
            rw [hc2, hW0card] at h
            omega
          -- every z ∈ Z2 is adjacent to a and to b
          have hZ2adj : ∀ z ∈ Z2, H.Adj z a ∧ H.Adj z b := by
            intro z hz
            obtain ⟨hzW0, hznot⟩ := Finset.mem_sdiff.mp hz
            have hzW : z ∈ WS := (Finset.mem_sdiff.mp hzW0).1
            have hznotAB : z ∉ ({wA, wB0} : Finset W) := (Finset.mem_sdiff.mp hzW0).2
            have hzm : z ∉ ({a, b} : Finset W) := (Finset.mem_sdiff.mp hz).2
            have hza : z ≠ a := fun h => hzm (by simp [h])
            have hzb : z ≠ b := fun h => hzm (by simp [h])
            have hzdeg := hW0deg z hzW0
            have hzsub : (H.neighborFinset z) ∩ WS ⊆ W0.erase z := by
              intro c hc
              obtain ⟨hcN, hcW⟩ := Finset.mem_inter.mp hc
              have hzc : H.Adj z c := (H.mem_neighborFinset z c).mp hcN
              have hczne : c ≠ z := hzc.ne.symm
              refine Finset.mem_erase.mpr ⟨hczne, Finset.mem_sdiff.mpr ⟨hcW, ?_⟩⟩
              intro hcAB
              have hcAB' : c = wA ∨ c = wB0 := by simpa using hcAB
              rcases hcAB' with h' | h'
              · have hmem : z ∈ (H.neighborFinset wA) ∩ WS :=
                  Finset.mem_inter.mpr ⟨(H.mem_neighborFinset wA z).mpr (h' ▸ hzc).symm, hzW⟩
                rw [haWn] at hmem
                simp only [Finset.mem_singleton] at hmem
                exact hza hmem
              · have hmem : z ∈ (H.neighborFinset wB0) ∩ WS :=
                  Finset.mem_inter.mpr ⟨(H.mem_neighborFinset wB0 z).mpr (h' ▸ hzc).symm, hzW⟩
                rw [hbWn] at hmem
                simp only [Finset.mem_singleton] at hmem
                exact hzb hmem
            have hcarderase : (W0.erase z).card = 3 := by
              rw [Finset.card_erase_of_mem hzW0, hW0card]
            have heq := Finset.eq_of_subset_of_card_le hzsub (by omega)
            constructor
            · have haz : a ∈ (H.neighborFinset z) ∩ WS := by
                rw [heq]
                exact Finset.mem_erase.mpr ⟨hza.symm, haW0⟩
              exact (H.mem_neighborFinset z a).mp (Finset.mem_inter.mp haz).1
            · have hbz : b ∈ (H.neighborFinset z) ∩ WS := by
                rw [heq]
                exact Finset.mem_erase.mpr ⟨hzb.symm, hbW0⟩
              exact (H.mem_neighborFinset z b).mp (Finset.mem_inter.mp hbz).1
          -- (N a) ∩ B = (N a) ∩ WS = {wA} ∪ Z2
          have haBset : (H.neighborFinset a) ∩ ngB H = ({wA} : Finset W) ∪ Z2 := by
            have hsub : (({wA} : Finset W) ∪ Z2) ⊆ (H.neighborFinset a) ∩ ngB H := by
              intro c hc
              rcases Finset.mem_union.mp hc with hc1 | hc1
              · have hc1' : c = wA := by simpa using hc1
                rw [hc1']
                exact Finset.mem_inter.mpr
                  ⟨(H.mem_neighborFinset a wA).mpr hwAa.symm, hWB wA hwAW⟩
              · have hzW0 : c ∈ W0 := (Finset.mem_sdiff.mp hc1).1
                have hcW : c ∈ WS := (Finset.mem_sdiff.mp hzW0).1
                exact Finset.mem_inter.mpr
                  ⟨(H.mem_neighborFinset a c).mpr (hZ2adj c hc1).1.symm, hWB c hcW⟩
            have hScard : ((({wA} : Finset W) ∪ Z2)).card = 3 := by
              have hd : Disjoint ({wA} : Finset W) Z2 := by
                rw [Finset.disjoint_iff_ne]
                intro c hc d hd hcd
                have hc' : c = wA := by simpa using hc
                rw [← hcd] at hd
                rw [hc'] at hd
                have hdW0 : wA ∈ W0 := (Finset.mem_sdiff.mp hd).1
                exact (Finset.mem_sdiff.mp hdW0).2 (by simp)
              rw [Finset.card_union_of_disjoint hd, Finset.card_singleton, hZ2card]
            have hc3 : ((H.neighborFinset a) ∩ ngB H).card = 3 := by
              have h := Finset.card_union_of_disjoint (hpartdisj a)
              rw [← hpart a] at h
              rw [haU0, haWdeg] at h
              simpa using h
            have hle := Finset.card_le_card hsub
            rw [hScard, hc3] at hle
            exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          -- (N wA) ∩ B = {u0, u2, a}
          have hwABset : (H.neighborFinset wA) ∩ ngB H = {u0, u2, a} := by
            have hc3 : ((H.neighborFinset wA) ∩ ngB H).card = 3 :=
              hNB3 wA (hWB wA hwAW) (hWnotU wA hwAW)
            have hsub : ({u0, u2, a} : Finset W) ⊆ (H.neighborFinset wA) ∩ ngB H := by
              intro c hc
              simp only [Finset.mem_insert, Finset.mem_singleton] at hc
              rcases hc with h | h | h
              · rw [h]
                exact Finset.mem_inter.mpr
                  ⟨(H.mem_neighborFinset wA u0).mpr hu0wA.symm, hUB u0 hu0U⟩
              · rw [h]
                exact Finset.mem_inter.mpr
                  ⟨(H.mem_neighborFinset wA u2).mpr hwAu2, hUB u2 hu2U⟩
              · rw [h]
                exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset wA a).mpr hwAa, hWB a haW⟩
            have h3 : ({u0, u2, a} : Finset W).card = 3 := by
              rw [Finset.card_insert_of_notMem (by
                    simp only [Finset.mem_insert, Finset.mem_singleton]
                    rintro (h | h)
                    · exact hneq02 h
                    · exact hWnotU a haW (h ▸ hu0U)), Finset.card_insert_of_notMem (by
                    simp only [Finset.mem_singleton]
                    exact fun h' => hWnotU a haW (h' ▸ hu2U)),
                  Finset.card_singleton]
            have hle := Finset.card_le_card hsub
            rw [h3, hc3] at hle
            exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          -- the edge wA-a needs a common M-neighbour
          have hwAM : wA ∈ ngM H := by rw [hMB_eq]; exact hWB wA hwAW
          have haM : a ∈ ngM H := by rw [hMB_eq]; exact hWB a haW
          obtain ⟨z, hzM, hzwA, hzMa⟩ := M_triangle H hmin hle5 hno hwAM haM hwAa
          have hzB : z ∈ ngB H := by rw [hMB_eq] at hzM; exact hzM
          have hzA : z ∈ (H.neighborFinset wA) ∩ ngB H :=
            Finset.mem_inter.mpr ⟨(H.mem_neighborFinset wA z).mpr hzwA, hzB⟩
          have hzA2 : z ∈ (H.neighborFinset a) ∩ ngB H :=
            Finset.mem_inter.mpr ⟨(H.mem_neighborFinset a z).mpr hzMa, hzB⟩
          rw [hwABset] at hzA
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzA
          have hzW : z ∈ WS := by
            have hh : z ∈ ((H.neighborFinset a) ∩ U) ∪ ((H.neighborFinset a) ∩ WS) := by
              rw [← hpart a]; exact hzA2
            have hdis : z ∈ (H.neighborFinset a) ∩ U ∨ z ∈ (H.neighborFinset a) ∩ WS := by
              simpa only [Finset.mem_union] using hh
            rcases hdis with hd | hd
            · rw [haU0] at hd
              exact absurd hd (Finset.notMem_empty z)
            · exact (Finset.mem_inter.mp hd).2
          rw [haBset] at hzA2
          rcases hzA with h' | h' | h'
          · rw [h'] at hzW
            exact hWnotU u0 hzW hu0U
          · rw [h'] at hzW
            exact hWnotU u2 hzW hu2U
          · rw [h'] at hzMa
            exact H.irrefl hzMa


lemma sum_degF_even (F : Finset W) :
    ∃ k, (∑ a ∈ F, ((H.neighborFinset a) ∩ F).card) = 2 * k := by
  let Q : Finset (W × W) := (F ×ˢ F).filter (fun p => H.Adj p.1 p.2)
  have hclose : ∀ p ∈ Q, (p.2, p.1) ∈ Q := by
    intro p hp
    simp only [Q, Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  have hf : ∀ p ∈ Q, ((p.2, p.1).2, (p.2, p.1).1) = p := fun p _ => rfl
  have hne : ∀ p ∈ Q, (p.2, p.1) ≠ p := by
    intro p hp h
    have h1 : p.2 = p.1 := (Prod.mk.inj h).1
    have h2 : H.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
    rw [h1] at h2
    exact H.irrefl h2
  obtain ⟨k, hk⟩ := card_even_of_invol (fun p : W × W => (p.2, p.1)) Q hclose hf hne
  refine ⟨k, ?_⟩
  have hQeq : Q = (F ×ˢ F).filter (fun p => H.Adj p.1 p.2) := rfl
  have hQsum : Q.card = ∑ a ∈ F, ((H.neighborFinset a) ∩ F).card := by
    rw [hQeq, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl ?_
    intro a ha
    have h2 : F.filter (fun c => H.Adj a c) = (H.neighborFinset a) ∩ F := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨hcF, hadj⟩; exact ⟨(H.mem_neighborFinset a c).mpr hadj, hcF⟩
      · rintro ⟨hN, hcF⟩; exact ⟨hcF, (H.mem_neighborFinset a c).mp hN⟩
    rw [← h2, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← hk]
  exact hQsum.symm

/-- Kills the second configuration of sequence `(1,1)`. -/
lemma case_11b (hmin : ∀ x, 3 ≤ H.degree x) (hle5 : ∀ x, H.degree x ≤ 5)
    (hconn : H.Connected) (hcard : Fintype.card W = 11)
    (hno : ∀ x y, ¬ GoodEdge H x y)
    (hq2 : ngq2 H = 2) (hq1 : ngq1 H = 5)
    {x1 x2 : W} (hx1 : x1 ∈ ngA H) (hx2 : x2 ∈ ngA H)
    (hne : x1 ≠ x2) (hAeq : ngA H = {x1, x2})
    (hu1 : ngu H x1 = 2) (hu2 : ngu H x2 = 3) : False := by
  have hp : ngp H = 2 := by
    have h : (ngA H).card = 2 := by
      rw [hAeq]
      rw [show ({x1, x2} : Finset W).card = 2 from by
        rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_singleton]; exact hne), Finset.card_singleton]]
    exact h
  have hb : ngb H = 9 := by
    have h : ngp H + ngb H = 11 := card_ngA_add_card_ngB H hmin hle5 hcard
    omega
  have hm7 : (ngM H).card = 7 := by
    have h := m_eq H
    simp only [ngm] at h
    rw [hb] at h
    have h2 : ngq2 H = 2 := hq2
    omega
  set U1 := (H.neighborFinset x1) ∩ ngM H with hU1def
  set U2 := (H.neighborFinset x2) ∩ ngM H with hU2def
  have hU1card : U1.card = 2 := hu1
  have hU2card : U2.card = 3 := hu2
  have hU1sub : U1 ⊆ ngM H := Finset.inter_subset_right
  have hU2sub : U2 ⊆ ngM H := Finset.inter_subset_right
  have hU12sub : U1 ∪ U2 ⊆ ngM H := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact hU1sub h
    · exact hU2sub h
  -- a vertex of U1 ∪ U2 has exactly one A-neighbour
  have hA1 : ∀ b ∈ U1 ∪ U2, ((H.neighborFinset b) ∩ ngA H).card = 1 := by
    intro b hb
    have hbM : b ∈ ngM H := hU12sub hb
    have hle := (M_deg H hmin hle5 hno hbM).2.1
    have hge : 1 ≤ ((H.neighborFinset b) ∩ ngA H).card := by
      rcases Finset.mem_union.mp hb with h | h
      · have hbx : H.Adj x1 b :=
          (H.mem_neighborFinset x1 b).mp (Finset.mem_inter.mp h).1
        exact Finset.card_pos.mpr ⟨x1, Finset.mem_inter.mpr
          ⟨(H.mem_neighborFinset b x1).mpr hbx.symm, hx1⟩⟩
      · have hbx : H.Adj x2 b :=
          (H.mem_neighborFinset x2 b).mp (Finset.mem_inter.mp h).1
        exact Finset.card_pos.mpr ⟨x2, Finset.mem_inter.mpr
          ⟨(H.mem_neighborFinset b x2).mpr hbx.symm, hx2⟩⟩
    omega
  have hUdisj : Disjoint U1 U2 := by
    rw [Finset.disjoint_iff_ne]
    intro a ha c hc hac
    have ha2 : a ∈ U2 := by rw [hac]; exact hc
    have hMe : a ∈ ngM H := hU1sub ha
    have hle := (M_deg H hmin hle5 hno hMe).2.1
    have h1 : x1 ∈ (H.neighborFinset a) ∩ ngA H := by
      have hx : H.Adj x1 a := (H.mem_neighborFinset x1 a).mp (Finset.mem_inter.mp ha).1
      exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset a x1).mpr hx.symm, hx1⟩
    have h2 : x2 ∈ (H.neighborFinset a) ∩ ngA H := by
      have hx : H.Adj x2 a := (H.mem_neighborFinset x2 a).mp (Finset.mem_inter.mp ha2).1
      exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset a x2).mpr hx.symm, hx2⟩
    have hsub : ({x1, x2} : Finset W) ⊆ (H.neighborFinset a) ∩ ngA H := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h
      · rw [h]; exact h1
      · rw [h]; exact h2
    have hc2 : ({x1, x2} : Finset W).card = 2 := by
      rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_singleton]; exact hne), Finset.card_singleton]
    have h := Finset.card_le_card hsub
    rw [hc2] at h
    omega
  -- the two vertices outside U1 ∪ U2
  set D := ngM H \ (U1 ∪ U2) with hDdef
  have hU12card : (U1 ∪ U2).card = 5 := by
    rw [Finset.card_union_of_disjoint hUdisj, hU1card, hU2card]
  have hDcard : D.card = 2 := by
    have h := Finset.card_sdiff_add_card_eq_card hU12sub
    rw [← hDdef] at h
    rw [hU12card] at h
    have hm := hm7
    omega
  have hDsub : D ⊆ ngM H := fun z hz => (Finset.mem_sdiff.mp hz).1
  have hdeg2U : ∀ b ∈ U1 ∪ U2, ((H.neighborFinset b) ∩ ngM H).card = 2 := by
    intro b hb
    exact M_card_of H hmin hle5 hno (hU12sub hb) (hA1 b hb)
  have hMsub : ∀ b ∈ ngM H, (H.neighborFinset b) ∩ ngM H = (H.neighborFinset b) ∩ ngB H := by
    intro b hb
    ext z
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hN, hM⟩; exact ⟨hN, ((mem_ngM H).mp hM).1⟩
    · rintro ⟨hN, hB⟩
      exact ⟨hN, M_closed H hmin hle5 hno hb ((H.mem_neighborFinset b z).mp hN) hB⟩
  have hdeg3D : ∀ b ∈ D, ((H.neighborFinset b) ∩ ngM H).card = 3 := by
    intro b hb
    have hbM : b ∈ ngM H := hDsub hb
    have hnotU : b ∉ U1 ∪ U2 := (Finset.mem_sdiff.mp hb).2
    have h0 : ((H.neighborFinset b) ∩ ngA H).card = 0 := by
      have hempty : (H.neighborFinset b) ∩ ngA H = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        obtain ⟨haN, haA⟩ := Finset.mem_inter.mp ha
        have hAeq2 : a = x1 ∨ a = x2 := by
          have : a ∈ ({x1, x2} : Finset W) := by rw [← hAeq]; exact haA
          simpa using this
        have hba : H.Adj b a := (H.mem_neighborFinset b a).mp haN
        rcases hAeq2 with h | h
        · rw [h] at hba
          exact hnotU (Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨(H.mem_neighborFinset x1 b).mpr hba.symm, hbM⟩))
        · rw [h] at hba
          exact hnotU (Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨(H.mem_neighborFinset x2 b).mpr hba.symm, hbM⟩))
      rw [hempty]; simp
    have hdeg := (M_deg H hmin hle5 hno hbM).1
    have hsp := card_neighbor_split H hmin hle5 b
    rw [hdeg] at hsp
    rw [hMsub b hbM]
    omega
  have hminU1 : ∀ u ∈ U1, ∃ z ∈ U1, z ≠ u ∧ H.Adj u z := by
    intro u hu
    obtain ⟨huN, huM⟩ := Finset.mem_inter.mp hu
    have hxu : H.Adj x1 u := (H.mem_neighborFinset x1 u).mp huN
    obtain ⟨z, hzM, hzu, huz, hxz⟩ := M_self_nbr' H hmin hle5 hno hx1 hxu huM
    exact ⟨z, Finset.mem_inter.mpr ⟨(H.mem_neighborFinset x1 z).mpr hxz, hzM⟩, hzu, huz⟩
  have hminU2 : ∀ u ∈ U2, ∃ z ∈ U2, z ≠ u ∧ H.Adj u z := by
    intro u hu
    obtain ⟨huN, huM⟩ := Finset.mem_inter.mp hu
    have hxu : H.Adj x2 u := (H.mem_neighborFinset x2 u).mp huN
    obtain ⟨z, hzM, hzu, huz, hxz⟩ := M_self_nbr' H hmin hle5 hno hx2 hxu huM
    exact ⟨z, Finset.mem_inter.mpr ⟨(H.mem_neighborFinset x2 z).mpr hxz, hzM⟩, hzu, huz⟩
  -- pick v ∈ D and set F = N v ∩ M
  obtain ⟨v, hvD⟩ := Finset.card_pos.mp (by rw [hDcard]; omega)
  have hvM : v ∈ ngM H := hDsub hvD
  set F := (H.neighborFinset v) ∩ ngM H with hFdef
  have hFcard : F.card = 3 := hdeg3D v hvD
  have hFsub : F ⊆ ngM H := Finset.inter_subset_right
  have hFnb : ∀ a ∈ F, ∃ z ∈ F, z ≠ a ∧ H.Adj a z := by
    intro a ha
    obtain ⟨haN, haM⟩ := Finset.mem_inter.mp ha
    have hva : H.Adj v a := (H.mem_neighborFinset v a).mp haN
    obtain ⟨z, hzM, hzv, hza⟩ := M_triangle H hmin hle5 hno hvM haM hva
    have hzF : z ∈ F := Finset.mem_inter.mpr ⟨(H.mem_neighborFinset v z).mpr hzv, hzM⟩
    exact ⟨z, hzF, hza.ne.symm, hza⟩
  obtain ⟨kk, hkk⟩ := sum_degF_even (H := H) F
  have hsum3 : 3 ≤ ∑ a ∈ F, ((H.neighborFinset a) ∩ F).card := by
    have h1 : ∀ a ∈ F, 1 ≤ ((H.neighborFinset a) ∩ F).card := by
      intro a ha
      obtain ⟨z, hzF, hzne, hza⟩ := hFnb a ha
      exact Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr
        ⟨(H.mem_neighborFinset a z).mpr hza, hzF⟩⟩
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_const, smul_eq_mul, mul_one] at h2
    rw [show F.card = 3 from hFcard] at h2
    exact h2
  have hex2 : ∃ a ∈ F, ((H.neighborFinset a) ∩ F).card = 2 := by
    by_contra hcon
    push Not at hcon
    have hle1 : ∀ a ∈ F, ((H.neighborFinset a) ∩ F).card ≤ 1 := by
      intro a ha
      have hle2 : ((H.neighborFinset a) ∩ F).card ≤ 2 := by
        have hsub2 : (H.neighborFinset a) ∩ F ⊆ F.erase a := by
          intro z hz
          obtain ⟨hzN, hzF⟩ := Finset.mem_inter.mp hz
          exact Finset.mem_erase.mpr ⟨((H.mem_neighborFinset a z).mp hzN).ne.symm, hzF⟩
        have h := Finset.card_le_card hsub2
        rw [Finset.card_erase_of_mem ha, hFcard] at h
        exact h
      have hne1 : ((H.neighborFinset a) ∩ F).card ≠ 2 := hcon a ha
      omega
    have hle := Finset.sum_le_sum hle1
    rw [Finset.sum_const, smul_eq_mul, mul_one, hFcard] at hle
    rw [hkk] at hle
    rw [hkk] at hsum3
    omega
  obtain ⟨a, haF, ha2⟩ := hex2
  have haM : a ∈ ngM H := hFsub haF
  have hva : H.Adj v a := (H.mem_neighborFinset v a).mp (Finset.mem_inter.mp haF).1
  have hva_ne : v ≠ a := hva.ne
  have haD : a ∈ D := by
    have h3 : 3 ≤ ((H.neighborFinset a) ∩ ngM H).card := by
      have hsub : ((H.neighborFinset a) ∩ F) ⊆ (H.neighborFinset a) ∩ ngM H := by
        intro z hz
        obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
        exact Finset.mem_inter.mpr ⟨h1, hFsub h2⟩
      have hvnotF : v ∉ (H.neighborFinset a) ∩ F := by
        intro h
        have hzF := (Finset.mem_inter.mp h).2
        exact H.irrefl ((H.mem_neighborFinset v v).mp (Finset.mem_inter.mp hzF).1)
      have hvmem : v ∈ (H.neighborFinset a) ∩ ngM H :=
        Finset.mem_inter.mpr ⟨(H.mem_neighborFinset a v).mpr hva.symm, hvM⟩
      have hins : insert v ((H.neighborFinset a) ∩ F) ⊆ (H.neighborFinset a) ∩ ngM H := by
        intro z hz
        rcases Finset.mem_insert.mp hz with h | h
        · rw [h]; exact hvmem
        · exact hsub h
      have hc := Finset.card_le_card hins
      rw [Finset.card_insert_of_notMem hvnotF, ha2] at hc
      exact hc
    have hle3 : ((H.neighborFinset a) ∩ ngM H).card ≤ 3 := by
      have hdeg := (M_deg H hmin hle5 hno haM).1
      have hsp := card_neighbor_split H hmin hle5 a
      rw [hMsub a haM]
      omega
    have ha3card : ((H.neighborFinset a) ∩ ngM H).card = 3 := by omega
    have hnotU : a ∉ U1 ∪ U2 := by
      intro hmem
      have := hdeg2U a hmem
      omega
    exact Finset.mem_sdiff.mpr ⟨haM, hnotU⟩
  have hDpair : ∀ z ∈ D, z = v ∨ z = a := by
    intro z hz
    have hsub : ({v, a} : Finset W) ⊆ D := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with h | h
      · rw [h]; exact hvD
      · rw [h]; exact haD
    have hcard2 : ({v, a} : Finset W).card = 2 := by
      rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_singleton]; exact hva_ne), Finset.card_singleton]
    have hcl := Finset.card_le_card hsub
    rw [hcard2, hDcard] at hcl
    have heq : ({v, a} : Finset W) = D :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hz' : z ∈ ({v, a} : Finset W) := by rw [heq]; exact hz
    simpa using hz'
  -- F \ {a} = {b, c}
  have hFa_card : (F.erase a).card = 2 := by
    rw [Finset.card_erase_of_mem haF, hFcard]
  obtain ⟨b, c, hbc, hFaEq⟩ := Finset.card_eq_two.mp hFa_card
  have hbFa : b ∈ F.erase a := by rw [hFaEq]; simp
  have hcFa : c ∈ F.erase a := by rw [hFaEq]; simp
  have hbne : b ≠ a := (Finset.mem_erase.mp hbFa).1
  have hcne : c ≠ a := (Finset.mem_erase.mp hcFa).1
  have hbF : b ∈ F := (Finset.mem_erase.mp hbFa).2
  have hcF : c ∈ F := (Finset.mem_erase.mp hcFa).2
  have hbM : b ∈ ngM H := hFsub hbF
  have hcM : c ∈ ngM H := hFsub hcF
  have hbv : H.Adj v b := (H.mem_neighborFinset v b).mp (Finset.mem_inter.mp hbF).1
  have hcv : H.Adj v c := (H.mem_neighborFinset v c).mp (Finset.mem_inter.mp hcF).1
  -- (N a) ∩ F = F.erase a = {b, c}
  have haset : (H.neighborFinset a) ∩ F = F.erase a := by
    have hsub : (H.neighborFinset a) ∩ F ⊆ F.erase a := by
      intro z hz
      obtain ⟨hzN, hzF⟩ := Finset.mem_inter.mp hz
      have hza : H.Adj a z := (H.mem_neighborFinset a z).mp hzN
      exact Finset.mem_erase.mpr ⟨hza.ne.symm, hzF⟩
    have hcard2 : (F.erase a).card = 2 := hFa_card
    have hc := Finset.card_le_card hsub
    rw [ha2, hcard2] at hc
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  have hab : H.Adj a b := by
    have : b ∈ (H.neighborFinset a) ∩ F := by rw [haset]; exact hbFa
    exact (H.mem_neighborFinset a b).mp (Finset.mem_inter.mp this).1
  have hac : H.Adj a c := by
    have : c ∈ (H.neighborFinset a) ∩ F := by rw [haset]; exact hcFa
    exact (H.mem_neighborFinset a c).mp (Finset.mem_inter.mp this).1
  -- (N b) ∩ M = {v, a} and (N c) ∩ M = {v, a}
  have hbset : (H.neighborFinset b) ∩ ngM H = {v, a} := by
    have hsub : ({v, a} : Finset W) ⊆ (H.neighborFinset b) ∩ ngM H := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h
      · rw [h]; exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset b v).mpr hbv.symm, hvM⟩
      · rw [h]; exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset b a).mpr hab.symm, haM⟩
    have hcard2 : ({v, a} : Finset W).card = 2 := by
      rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_singleton]; exact hva_ne), Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    rw [hcard2] at hle
    -- |N b ∩ M| = 2
    have hbdeg : ((H.neighborFinset b) ∩ ngM H).card = 2 := by
      by_cases hbD : b ∈ D
      · rcases hDpair b hbD with h | h
        · rw [h] at hbF
          exact absurd ((H.mem_neighborFinset v v).mp (Finset.mem_inter.mp hbF).1) H.irrefl
        · rw [h] at hbne; exact absurd rfl hbne
      · have hbU : b ∈ U1 ∪ U2 := by
          by_contra hnb
          exact hbD (Finset.mem_sdiff.mpr ⟨hbM, hnb⟩)
        exact hdeg2U b hbU
    rw [hbdeg] at hle
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hcset : (H.neighborFinset c) ∩ ngM H = {v, a} := by
    have hsub : ({v, a} : Finset W) ⊆ (H.neighborFinset c) ∩ ngM H := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h
      · rw [h]; exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset c v).mpr hcv.symm, hvM⟩
      · rw [h]; exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset c a).mpr hac.symm, haM⟩
    have hcard2 : ({v, a} : Finset W).card = 2 := by
      rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_singleton]; exact hva_ne), Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    rw [hcard2] at hle
    have hcdeg : ((H.neighborFinset c) ∩ ngM H).card = 2 := by
      by_cases hcD : c ∈ D
      · rcases hDpair c hcD with h | h
        · rw [h] at hcF
          exact absurd ((H.mem_neighborFinset v v).mp (Finset.mem_inter.mp hcF).1) H.irrefl
        · rw [h] at hcne; exact absurd rfl hcne
      · have hcU : c ∈ U1 ∪ U2 := by
          by_contra hnc
          exact hcD (Finset.mem_sdiff.mpr ⟨hcM, hnc⟩)
        exact hdeg2U c hcU
    rw [hcdeg] at hle
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hbc_not : ¬ H.Adj b c := by
    intro hbcadj
    have hcN : c ∈ (H.neighborFinset b) ∩ ngM H :=
      Finset.mem_inter.mpr ⟨(H.mem_neighborFinset b c).mpr hbcadj, hcM⟩
    rw [hbset] at hcN
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcN
    rcases hcN with h | h
    · rw [h] at hcF
      exact H.irrefl ((H.mem_neighborFinset v v).mp (Finset.mem_inter.mp hcF).1)
    · exact hcne h
  -- the isolated triple S = M \ {v, a, b, c}
  have hCsub : ({v, a, b, c} : Finset W) ⊆ ngM H := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h | h | h
    · rw [h]; exact hvM
    · rw [h]; exact haM
    · rw [h]; exact hbM
    · rw [h]; exact hcM
  have hbv_ne : v ≠ b := hbv.ne
  have hcv_ne : v ≠ c := hcv.ne
  have hab_ne : a ≠ b := hbne.symm
  have hac_ne : a ≠ c := hcne.symm
  have hCcard : ({v, a, b, c} : Finset W).card = 4 :=
    card_four hva_ne hbv_ne hcv_ne hab_ne hac_ne hbc
  set S := ngM H \ ({v, a, b, c} : Finset W) with hSdef
  have hScard : S.card = 3 := by
    have h := Finset.card_sdiff_add_card_eq_card hCsub
    rw [← hSdef] at h
    rw [hCcard] at h
    have hm := hm7
    omega
  have hSsub : S ⊆ ngM H := fun z hz => (Finset.mem_sdiff.mp hz).1
  have hSne : ∀ z ∈ S, z ∉ ({v, a, b, c} : Finset W) := fun z hz => (Finset.mem_sdiff.mp hz).2
  -- a's M-neighbourhood is {v, b, c}
  have haMset : (H.neighborFinset a) ∩ ngM H = {v, b, c} := by
    have hcard3 : ((H.neighborFinset a) ∩ ngM H).card = 3 := by
      have h := hdeg3D a haD
      exact h
    have hsub : ({v, b, c} : Finset W) ⊆ (H.neighborFinset a) ∩ ngM H := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h
      · rw [h]; exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset a v).mpr hva.symm, hvM⟩
      · rw [h]; exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset a b).mpr hab, hbM⟩
      · rw [h]; exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset a c).mpr hac, hcM⟩
    have h3 : ({v, b, c} : Finset W).card = 3 := by
      rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h)
            · exact hbv_ne h
            · exact hcv_ne h), Finset.card_insert_of_notMem (by
            simp only [Finset.mem_singleton]
            exact hbc), Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    rw [h3, hcard3] at hle
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  -- S is closed in M
  have hSclosed : ∀ z ∈ S, (H.neighborFinset z) ∩ ngM H ⊆ S := by
    intro z hz w hw
    obtain ⟨hwN, hwM⟩ := Finset.mem_inter.mp hw
    have hzw : H.Adj z w := (H.mem_neighborFinset z w).mp hwN
    have hwz : H.Adj w z := hzw.symm
    refine Finset.mem_sdiff.mpr ⟨hwM, ?_⟩
    intro hwC
    have hwC' : w = v ∨ w = a ∨ w = b ∨ w = c := by simpa using hwC
    have hzC : z ∉ ({v, a, b, c} : Finset W) := hSne z hz
    rcases hwC' with h | h | h | h
    · rw [h] at hwz
      have hzF : z ∈ F :=
        Finset.mem_inter.mpr ⟨(H.mem_neighborFinset v z).mpr hwz, hSsub hz⟩
      by_cases hza : z = a
      · exact hzC (by rw [hza]; simp)
      · have h1 : z ∈ F.erase a := Finset.mem_erase.mpr ⟨hza, hzF⟩
        have hmem : z ∈ ({b, c} : Finset W) := by rw [← hFaEq]; exact h1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h2 | h2
        · exact hzC (by rw [h2]; simp)
        · exact hzC (by rw [h2]; simp)
    · rw [h] at hwz
      have hzN : z ∈ (H.neighborFinset a) ∩ ngM H :=
        Finset.mem_inter.mpr ⟨(H.mem_neighborFinset a z).mpr hwz, hSsub hz⟩
      rw [haMset] at hzN
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
      rcases hzN with h2 | h2 | h2
      · exact hzC (by rw [h2]; simp)
      · exact hzC (by rw [h2]; simp)
      · exact hzC (by rw [h2]; simp)
    · rw [h] at hwz
      have hzN : z ∈ (H.neighborFinset b) ∩ ngM H :=
        Finset.mem_inter.mpr ⟨(H.mem_neighborFinset b z).mpr hwz, hSsub hz⟩
      rw [hbset] at hzN
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
      rcases hzN with h2 | h2
      · exact hzC (by rw [h2]; simp)
      · exact hzC (by rw [h2]; simp)
    · rw [h] at hwz
      have hzN : z ∈ (H.neighborFinset c) ∩ ngM H :=
        Finset.mem_inter.mpr ⟨(H.mem_neighborFinset c z).mpr hwz, hSsub hz⟩
      rw [hcset] at hzN
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
      rcases hzN with h2 | h2
      · exact hzC (by rw [h2]; simp)
      · exact hzC (by rw [h2]; simp)
  -- U1 ∪ U2 = M \ {v, a}
  have hT0eq : U1 ∪ U2 = ngM H \ ({v, a} : Finset W) := by
    ext z
    constructor
    · intro hz
      have hzM := hU12sub hz
      refine Finset.mem_sdiff.mpr ⟨hzM, ?_⟩
      intro h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h3 | h3
      · rw [h3] at hz
        rcases Finset.mem_union.mp hz with h' | h'
        · exact (Finset.mem_sdiff.mp hvD).2 (Finset.mem_union.mpr (Or.inl h'))
        · exact (Finset.mem_sdiff.mp hvD).2 (Finset.mem_union.mpr (Or.inr h'))
      · rw [h3] at hz
        rcases Finset.mem_union.mp hz with h' | h'
        · exact (Finset.mem_sdiff.mp haD).2 (Finset.mem_union.mpr (Or.inl h'))
        · exact (Finset.mem_sdiff.mp haD).2 (Finset.mem_union.mpr (Or.inr h'))
    · intro hz
      obtain ⟨hzM, hznot⟩ := Finset.mem_sdiff.mp hz
      by_contra hzn
      have hzD : z ∈ D := Finset.mem_sdiff.mpr ⟨hzM, hzn⟩
      rcases hDpair z hzD with h | h
      · exact hznot (by rw [h]; simp)
      · exact hznot (by rw [h]; simp)
  -- S-degrees: (N z) ∩ M = S.erase z
  have hSdeg : ∀ z ∈ S, (H.neighborFinset z) ∩ ngM H = S.erase z := by
    intro z hz
    have hzM := hSsub hz
    have hznotC : z ∉ ({v, a, b, c} : Finset W) := hSne z hz
    have hzUU : z ∈ U1 ∪ U2 := by
      have hT : z ∈ ngM H \ ({v, a} : Finset W) := by
        refine Finset.mem_sdiff.mpr ⟨hzM, ?_⟩
        intro h2
        exact hznotC (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2 ⊢
          rcases h2 with h3 | h3
          · exact Or.inl h3
          · exact Or.inr (Or.inl h3))
      rw [← hT0eq] at hT
      exact hT
    have hd2 := hdeg2U z hzUU
    have hsub : (H.neighborFinset z) ∩ ngM H ⊆ S.erase z := by
      intro w hw
      obtain ⟨hwN, hwM⟩ := Finset.mem_inter.mp hw
      have hzw : H.Adj z w := (H.mem_neighborFinset z w).mp hwN
      exact Finset.mem_erase.mpr ⟨hzw.ne.symm, hSclosed z hz (Finset.mem_inter.mpr ⟨hwN, hwM⟩)⟩
    have hcard2 : (S.erase z).card = 2 := by
      rw [Finset.card_erase_of_mem hz, hScard]
    have hle := Finset.card_le_card hsub
    rw [hd2, hcard2] at hle
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  -- U1 ⊆ S
  have hU1S : U1 ⊆ S := by
    intro u hu
    have huU : u ∈ U1 ∪ U2 := Finset.mem_union_left _ hu
    obtain ⟨z, hzU1, hzu, huz⟩ := hminU1 u hu
    have hzU : z ∈ U1 ∪ U2 := Finset.mem_union_left _ hzU1
    have huM := hU12sub huU
    have hzM := hU12sub hzU
    have hznotVA : z ∉ ({v, a} : Finset W) := by
      intro h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h3 | h3
      · rw [h3] at hzU; exact (Finset.mem_sdiff.mp hvD).2 hzU
      · rw [h3] at hzU; exact (Finset.mem_sdiff.mp haD).2 hzU
    have hunotbc : u ∉ ({b, c} : Finset W) := by
      intro hubc
      have hubc' : u = b ∨ u = c := by simpa using hubc
      rcases hubc' with h' | h'
      · rw [h'] at huz
        have hmem : z ∈ (H.neighborFinset b) ∩ ngM H :=
          Finset.mem_inter.mpr ⟨(H.mem_neighborFinset b z).mpr huz, hzM⟩
        rw [hbset] at hmem
        exact hznotVA (by simpa using hmem)
      · rw [h'] at huz
        have hmem : z ∈ (H.neighborFinset c) ∩ ngM H :=
          Finset.mem_inter.mpr ⟨(H.mem_neighborFinset c z).mpr huz, hzM⟩
        rw [hcset] at hmem
        exact hznotVA (by simpa using hmem)
    refine Finset.mem_sdiff.mpr ⟨huM, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h)
    · rw [h] at huU; exact (Finset.mem_sdiff.mp hvD).2 huU
    · rw [h] at huU; exact (Finset.mem_sdiff.mp haD).2 huU
    · exact hunotbc (by rw [h]; simp)
    · exact hunotbc (by rw [h]; simp)
  -- the remaining vertex s0 of S
  have hSdiff : (S \ U1).card = 1 := by
    have h := Finset.card_sdiff_add_card_eq_card hU1S
    rw [hScard, hU1card] at h
    omega
  obtain ⟨s0, hs0eq⟩ := Finset.card_eq_one.mp hSdiff
  have hs0mem : s0 ∈ S \ U1 := by rw [hs0eq]; simp
  have hs0S : s0 ∈ S := (Finset.mem_sdiff.mp hs0mem).1
  have hs0notU1 : s0 ∉ U1 := (Finset.mem_sdiff.mp hs0mem).2
  have hs0C : s0 ∉ ({v, a, b, c} : Finset W) := hSne s0 hs0S
  have hs0notAB : s0 ∉ ({v, a} : Finset W) := by
    intro h2
    exact hs0C (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2 ⊢
      rcases h2 with h3 | h3
      · exact Or.inl h3
      · exact Or.inr (Or.inl h3))
  have hs0U2 : s0 ∈ U2 := by
    have hT : s0 ∈ ngM H \ ({v, a} : Finset W) :=
      Finset.mem_sdiff.mpr ⟨hSsub hs0S, hs0notAB⟩
    have hUU : s0 ∈ U1 ∪ U2 := by rw [hT0eq]; exact hT
    rcases Finset.mem_union.mp hUU with h | h
    · exact absurd h hs0notU1
    · exact h
  -- (N s0) ∩ M = S.erase s0 = U1
  have hs0N : (H.neighborFinset s0) ∩ ngM H = U1 := by
    have hSerase : S.erase s0 = U1 := by
      have hsub : U1 ⊆ S.erase s0 := by
        intro w hw
        exact Finset.mem_erase.mpr ⟨fun h => hs0notU1 (h ▸ hw), hU1S hw⟩
      have hc1 : (S.erase s0).card = 2 := by
        rw [Finset.card_erase_of_mem hs0S, hScard]
      have hcl := Finset.card_le_card hsub
      rw [hU1card, hc1] at hcl
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    rw [hSdeg s0 hs0S, hSerase]
  -- contradiction with min-degree in U2
  obtain ⟨z, hzU2, hzs, hsz⟩ := hminU2 s0 hs0U2
  have hzN : z ∈ (H.neighborFinset s0) ∩ ngM H :=
    Finset.mem_inter.mpr ⟨(H.mem_neighborFinset s0 z).mpr hsz, hU12sub (Finset.mem_union_right _ hzU2)⟩
  rw [hs0N] at hzN
  exact Finset.disjoint_iff_ne.mp hUdisj z hzN z hzU2 rfl

end NGData

/-! ### Assembly: the residual `NG` is proved -/

/-- **`K11NoGoodEdgeHub` is proved**: a connected `11`-vertex graph with `δ ≥ 3` and no
good edge has a vertex of degree `≥ 6`. -/
theorem K11NoGoodEdgeHub_proved.{w} : K11NoGoodEdgeHub.{w} := by
  intro W _ _ H _ hcard hconn hmin hno
  by_contra hcon
  push Not at hcon
  have hle5 : ∀ x : W, H.degree x ≤ 5 := by
    intro x
    have hx := hcon x
    omega
  rcases degseq_classify H hmin hle5 hcard hno with
    ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩
  · -- degree sequence `(1,0)`
    have hp : ngp H = 1 := by
      have h := p_eq_n4_add_n5 H hmin hle5
      omega
    have hb : ngb H = 10 := by
      have h : ngp H + ngb H = 11 := card_ngA_add_card_ngB H hmin hle5 hcard
      omega
    obtain ⟨x, hAeq, hdx⟩ := one_A H hmin hle5 hp h4 h5
    have hxA : x ∈ ngA H := by rw [hAeq]; simp
    have hq1e : ngq1 H % 2 = 0 := by
      have h := D_parity H hmin hle5 hno
      have hD : ngD H = 4 := by
        simp only [ngD]
        rw [h4, h5]
      rw [hD] at h
      omega
    have hq2e := q2_even H hmin hle5 hno
    have hq2b := qb_le H hmin hle5 hno
    rw [hb] at hq2b
    have hq1sum : ngq1 H = ngu H x := by
      rw [ngq1, hAeq]
      simp
    have hsplit : ngα H x + ngτ H x + ngu H x = H.degree x := by
      have h1 := deg_eq_alpha_add_beta H hmin hle5 x
      have h2 := beta_split H x
      omega
    have htq : ngτ H x ≤ ngq2 H := by
      simp only [ngτ, ngq2]
      exact Finset.card_le_card Finset.inter_subset_right
    have hte : ngτ H x % 2 = 0 := by
      obtain ⟨k, hk⟩ := tau_even H hmin hle5 hno hxA
      omega
    have hu : ngu H x = 0 ∨ 2 ≤ ngu H x := by
      have := u_ne_one H hmin hle5 hno hxA
      omega
    have hs : ngτ H x = 2 * ngq2 H := by
      rw [← sum_tau_eq H hmin hle5 hno, hAeq]
      simp
    have hc := cfg_10 (ngα H x) (ngτ H x) (ngu H x) (ngq2 H) (ngq1 H)
      (by rw [hsplit, hdx])
      (alpha_two_le_tau H hmin hle5 hno hxA) hte htq hu hs hq1sum.symm hq2b hq2e
    exact case_10 H hmin hle5 hconn hcard hno hAeq hdx hc.1 hc.2.1
  · -- degree sequence `(1,1)`
    have hp : ngp H = 2 := by
      have h := p_eq_n4_add_n5 H hmin hle5
      omega
    have hb : ngb H = 9 := by
      have h : ngp H + ngb H = 11 := card_ngA_add_card_ngB H hmin hle5 hcard
      omega
    obtain ⟨x1, x2, hx1, hx2, hd1, hd2, hne, hAeq⟩ := two_A H hmin hle5 hp h4 h5
    have hpar : ngq1 H % 2 = 1 := by
      have h := D_parity H hmin hle5 hno
      have hD : ngD H = 9 := by
        simp only [ngD]
        rw [h4, h5]
      rw [hD] at h
      omega
    have hq2e := q2_even H hmin hle5 hno
    have hq2b := qb_le H hmin hle5 hno
    rw [hb] at hq2b
    have hm : ngm H = 9 - ngq2 H := by
      have h := m_eq H
      rw [hb] at h
      exact h
    have hm3 := m_zero_or_ge3 H hmin hle5 hno
    have hq1sum : ngq1 H = ngu H x1 + ngu H x2 := by
      rw [ngq1, hAeq]
      exact sum_two hne
    have htsum : ngτ H x1 + ngτ H x2 = 2 * ngq2 H := by
      rw [← sum_tau_eq H hmin hle5 hno, hAeq]
      exact (sum_two hne).symm
    have hsplit : ∀ v ∈ ngA H, ngα H v + ngτ H v + ngu H v = H.degree v := by
      intro v hv
      have h1 := deg_eq_alpha_add_beta H hmin hle5 v
      have h2 := beta_split H v
      omega
    have h2a : ∀ v ∈ ngA H, 2 * ngα H v ≤ ngτ H v :=
      fun v hv => alpha_two_le_tau H hmin hle5 hno hv
    have hte : ∀ v ∈ ngA H, ngτ H v % 2 = 0 := by
      intro v hv
      obtain ⟨k, hk⟩ := tau_even H hmin hle5 hno hv
      omega
    have htq : ∀ v ∈ ngA H, ngτ H v ≤ ngq2 H := by
      intro v hv
      simp only [ngτ, ngq2]
      exact Finset.card_le_card Finset.inter_subset_right
    have hu : ∀ v ∈ ngA H, ngu H v = 0 ∨ 2 ≤ ngu H v := by
      intro v hv
      have := u_ne_one H hmin hle5 hno hv
      omega
    have hc := cfg_11 (ngα H x1) (ngτ H x1) (ngu H x1) (ngα H x2) (ngτ H x2) (ngu H x2)
      (ngq2 H) (ngq1 H) (ngm H)
      (by have := hsplit x1 hx1; rw [hd1] at this; omega)
      (by have := hsplit x2 hx2; rw [hd2] at this; omega)
      (h2a x1 hx1) (h2a x2 hx2) (hte x1 hx1) (hte x2 hx2)
      (htq x1 hx1) (htq x2 hx2) (hu x1 hx1) (hu x2 hx2)
      htsum hq1sum.symm hq2b hq2e hpar hm hm3
    rcases hc with ⟨hq2, _, _, hu1, hu2⟩ | ⟨hq2, hq1, _, _, hu1, hu2, _, _⟩
    · exact case_11a H hmin hle5 hconn hcard hno hq2 hx1 hx2 hd1 hd2 hne hAeq hu1 hu2
    · exact case_11b H hmin hle5 hconn hcard hno hq2 hq1 hx1 hx2 hne hAeq hu1 hu2
  · -- degree sequence `(1,2)`
    exact case_12 H hmin hle5 hcard hno h4 h5
  · -- degree sequence `(3,0)`
    exact case_30 H hmin hle5 hcard hno h4 h5

/-- The `(3,11)` kernel, unconditionally. -/
theorem K11CDS_proved.{w} : K11CDS.{w} :=
  K11CDS_proved_of_noGoodEdgeHub K11NoGoodEdgeHub_proved.{w}

theorem K11Kernel_proved.{w} : K11Kernel.{w} :=
  K11Kernel_proved_of_noGoodEdgeHub K11NoGoodEdgeHub_proved.{w}

/-- Socket `hE1_notuz_rest` on the `(3, 11)` cell, now **unconditional**. -/
theorem delZ_s4_k1_traceable_311_proved' {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn : 11 ≤ Fintype.card V ∧ Fintype.card V ≤ 16)
    (S : Finset V) (hzS : z ∉ S) (hS1 : S.card = 1)
    (hnotuz : ∀ u : V, S = {u} → ¬ G.Adj u z)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hnocn : ¬ (∀ u : V, S = {u} → ∃ (a : V) (ha : a ≠ z ∧ a ∉ S), G.Adj a u ∧ G.Adj a z ∧
        5 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = f ⟨a, ha⟩)).card ∧
        4 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ ≠ f ⟨a, ha⟩)).card))
    (hLs : Ls G < 8)
    (h3 : (delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3)
    (h11 : (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 11) :
    IsTraceable G :=
  delZ_s4_k1_traceable_311_proved G hConn z hrest hdz hn S hzS hS1 hnotuz f hf hno hnocn hLs
    K11NoGoodEdgeHub_proved.{u} h3 h11

/-- Socket `hE1_notuz_rest` on the `(11, 3)` cell, now **unconditional**. -/
theorem delZ_s4_k1_traceable_113_proved' {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn : 11 ≤ Fintype.card V ∧ Fintype.card V ≤ 16)
    (S : Finset V) (hzS : z ∉ S) (hS1 : S.card = 1)
    (hnotuz : ∀ u : V, S = {u} → ¬ G.Adj u z)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hnocn : ¬ (∀ u : V, S = {u} → ∃ (a : V) (ha : a ≠ z ∧ a ∉ S), G.Adj a u ∧ G.Adj a z ∧
        5 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = f ⟨a, ha⟩)).card ∧
        4 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ ≠ f ⟨a, ha⟩)).card))
    (hLs : Ls G < 8)
    (h11 : (delZ_s4_cutFiber z S f (0 : Fin 2)).card = 11)
    (h3 : (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3) :
    IsTraceable G :=
  delZ_s4_k1_traceable_113_proved G hConn z hrest hdz hn S hzS hS1 hnotuz f hf hno hnocn hLs
    K11NoGoodEdgeHub_proved.{u} h11 h3

#print axioms WOWII190.K11NoGoodEdgeHub_proved
#print axioms WOWII190.K11CDS_proved
#print axioms WOWII190.K11Kernel_proved
#print axioms WOWII190.delZ_s4_k1_traceable_311_proved'
#print axioms WOWII190.delZ_s4_k1_traceable_113_proved'

end WOWII190
