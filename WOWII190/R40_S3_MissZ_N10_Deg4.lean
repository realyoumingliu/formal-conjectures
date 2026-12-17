import WOWII190.R40_S3_H10Kernel
import WOWII190.R39_S3_H10
import WOWII190.AlonBridge
import WOWII190.R40_S3_MissZ

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private def delEdge (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))
  symm := ⟨fun u v h => ⟨h.1.symm, by
    rintro (h1 | h1)
    · exact h.2 (Or.inr ⟨h1.2, h1.1⟩)
    · exact h.2 (Or.inl ⟨h1.2, h1.1⟩)⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

private lemma delEdge_neighborFinset_of_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y v : V) (hvx : v ≠ x) (hvy : v ≠ y) :
    (delEdge G x y).neighborFinset v = G.neighborFinset v := by
  ext w
  simp only [mem_neighborFinset]
  constructor
  · intro h; exact h.1
  · intro hw
    refine ⟨hw, ?_⟩
    rintro (h1 | h1)
    · exact hvx h1.1
    · exact hvy h1.1

private lemma delEdge_neighborFinset_left (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (hxy : G.Adj x y) :
    (delEdge G x y).neighborFinset x = (G.neighborFinset x).erase y := by
  ext w
  simp only [mem_neighborFinset, mem_erase]
  constructor
  · intro h
    refine ⟨?_, h.1⟩
    intro hwy
    exact h.2 (Or.inl ⟨rfl, hwy⟩)
  · rintro ⟨hwy, hw⟩
    refine ⟨hw, ?_⟩
    rintro (h1 | h1)
    · exact hwy h1.2
    · exact hxy.ne h1.1

private lemma delEdge_neighborFinset_right (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (hxy : G.Adj x y) :
    (delEdge G x y).neighborFinset y = (G.neighborFinset y).erase x := by
  ext w
  simp only [mem_neighborFinset, mem_erase]
  constructor
  · intro h
    refine ⟨?_, h.1⟩
    intro hwx
    exact h.2 (Or.inr ⟨rfl, hwx⟩)
  · rintro ⟨hwx, hw⟩
    refine ⟨hw, ?_⟩
    rintro (h1 | h1)
    · exact hxy.ne h1.1.symm
    · exact hwx h1.2

private lemma delEdge_degree_left (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (hxy : G.Adj x y) :
    (delEdge G x y).degree x = G.degree x - 1 := by
  rw [← G.card_neighborFinset_eq_degree, ← (delEdge G x y).card_neighborFinset_eq_degree,
    delEdge_neighborFinset_left G x y hxy, card_erase_of_mem ((G.mem_neighborFinset x y).mpr hxy)]

private lemma delEdge_degree_right (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (hxy : G.Adj x y) :
    (delEdge G x y).degree y = G.degree y - 1 := by
  rw [← G.card_neighborFinset_eq_degree, ← (delEdge G x y).card_neighborFinset_eq_degree,
    delEdge_neighborFinset_right G x y hxy,
    card_erase_of_mem ((G.mem_neighborFinset y x).mpr hxy.symm)]

private lemma exists_walk_delEdge_of_avoid_left {G : SimpleGraph V} [DecidableRel G.Adj]
    (x y : V) :
    ∀ {u v : V} (p : G.Walk u v), (∀ w ∈ p.support, w ≠ x) →
      ∃ q : (delEdge G x y).Walk u v, True := by
  intro u v p
  induction p with
  | nil => intro _; exact ⟨.nil, trivial⟩
  | @cons u w v huw rest ih =>
    intro hp
    have hu_mem : u ∈ (SimpleGraph.Walk.cons huw rest).support := by simp
    have hw_mem : w ∈ (SimpleGraph.Walk.cons huw rest).support := by simp
    have huw' : (delEdge G x y).Adj u w := by
      refine ⟨huw, ?_⟩
      rintro (h1 | h1)
      · exact hp u hu_mem h1.1
      · exact hp w hw_mem h1.2
    have hp' : ∀ t ∈ rest.support, t ≠ x := fun t ht => hp t (by simp [ht])
    obtain ⟨q, hq⟩ := ih hp'
    exact ⟨.cons huw' q, trivial⟩

private lemma delEdge_connected_of_erase_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (z c d : V) (hzc : G.Adj z c) (hzd : G.Adj z d) (hcd : c ≠ d)
    (hconn_z : IsConnectedSet G (Finset.univ.erase z)) :
    (delEdge G z c).Connected := by
  classical
  obtain ⟨w0, hw0⟩ := hconn_z.1
  haveI : Nonempty V := ⟨w0⟩
  have hzd' : (delEdge G z c).Adj z d := by
    refine ⟨hzd, ?_⟩
    rintro (h1 | h1)
    · exact hcd h1.2.symm
    · exact hzc.ne h1.1
  have hR : ∀ w, w ≠ z → (delEdge G z c).Reachable w d := by
    intro w hw
    have hd_ne : d ≠ z := hzd.ne.symm
    obtain ⟨p, hp⟩ := hconn_z.2 w (mem_erase.mpr ⟨hw, mem_univ w⟩) d
      (mem_erase.mpr ⟨hd_ne, mem_univ d⟩)
    have hpz : ∀ t ∈ p.support, t ≠ z := fun t ht => (mem_erase.mp (hp t ht)).1
    obtain ⟨q, hq⟩ := exists_walk_delEdge_of_avoid_left (G := G) z c p hpz
    exact q.reachable
  refine SimpleGraph.Connected.mk ?_
  intro u v
  by_cases huz : u = z
  · by_cases hvz : v = z
    · subst u; subst v; exact SimpleGraph.Reachable.refl z
    · rw [huz]; exact hzd'.reachable.trans (hR v hvz).symm
  · by_cases hvz : v = z
    · rw [hvz]
      exact (hR u huz).trans hzd'.reachable.symm
    · exact (hR u huz).trans (hR v hvz).symm

private lemma walk_delEdge_from_z_eq_of_avoid {G : SimpleGraph V} [DecidableRel G.Adj]
    (z c d : V) (hzc : G.Adj z c) (hNcd : G.neighborFinset z = {c, d}) (hcd : c ≠ d) :
    ∀ {w : V} (p : (delEdge G z c).Walk z w),
      (∀ t ∈ p.support, t ≠ d) → w = z := by
  have hN' : (delEdge G z c).neighborFinset z = {d} := by
    rw [delEdge_neighborFinset_left G z c hzc, hNcd]
    ext v
    simp only [mem_erase, mem_insert, mem_singleton, Finset.mem_singleton]
    constructor
    · rintro ⟨hvc, rfl | rfl⟩
      · exact absurd rfl hvc
      · rfl
    · intro hv
      exact ⟨fun h => hcd (h.symm ▸ hv), Or.inr hv⟩
  intro w p hp
  cases p with
  | nil => rfl
  | @cons _ u w htu rest =>
    have hu_mem : u ∈ (SimpleGraph.Walk.cons htu rest).support := by simp
    have hu_ne_d : u ≠ d := hp u hu_mem
    have hu_mem' : u ∈ (delEdge G z c).neighborFinset z :=
      ((delEdge G z c).mem_neighborFinset z u).mpr htu
    rw [hN'] at hu_mem'
    exact absurd (Finset.mem_singleton.mp hu_mem') hu_ne_d

private lemma not_twoConnected_delEdge {G : SimpleGraph V} [DecidableRel G.Adj]
    (z c d : V) (hcard : Fintype.card V = 10)
    (hzc : G.Adj z c) (hNcd : G.neighborFinset z = {c, d}) (hcd : c ≠ d) :
    ¬ IsTwoConnected (delEdge G z c) := by
  classical
  intro h2
  have hN' : (delEdge G z c).neighborFinset z = {d} := by
    rw [delEdge_neighborFinset_left G z c hzc, hNcd]
    ext v
    simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hvc, rfl | rfl⟩
      · exact absurd rfl hvc
      · rfl
    · intro hv
      exact ⟨fun h => hcd (h.symm ▸ hv), Or.inr hv⟩
  have hzd : G.Adj z d := by
    rw [← G.mem_neighborFinset, hNcd]
    simp
  obtain ⟨w, hw_ne_d, hw_ne_z⟩ : ∃ w : V, w ≠ d ∧ w ≠ z := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset V) ⊆ {d, z} := by
      intro v _
      by_cases hvd : v = d
      · simp [hvd]
      · have hvz := hall v hvd
        simp [hvz]
    have hc := Finset.card_le_card hsub
    have hpair : ({d, z} : Finset V).card ≤ 2 := by
      have h1 := Finset.card_insert_le d ({z} : Finset V)
      simp only [card_singleton] at h1
      omega
    rw [Finset.card_univ, hcard] at hc
    omega
  have hconnS : IsConnectedSet (delEdge G z c) (Finset.univ.erase d) := h2.2 d
  have hz_mem : z ∈ Finset.univ.erase d :=
    Finset.mem_erase.mpr ⟨hzd.ne, Finset.mem_univ z⟩
  have hw_mem : w ∈ Finset.univ.erase d :=
    Finset.mem_erase.mpr ⟨hw_ne_d, Finset.mem_univ w⟩
  obtain ⟨p, hp⟩ := hconnS.2 z hz_mem w hw_mem
  have hp_d : ∀ t ∈ p.support, t ≠ d := fun t ht => (Finset.mem_erase.mp (hp t ht)).1
  have hwz : w = z := walk_delEdge_from_z_eq_of_avoid z c d hzc hNcd hcd p hp_d
  exact hw_ne_z hwz

private lemma isTraceable_of_delEdge {G : SimpleGraph V} [DecidableRel G.Adj]
    (z c : V) (htr : IsTraceable (delEdge G z c)) : IsTraceable G := by
  let hHom : delEdge G z c →g G := ⟨fun v => v, fun {u v} h => h.1⟩
  rcases htr with ⟨a0, b0, p, hp⟩
  refine ⟨a0, b0, p.map hHom, ?_⟩
  intro v
  rw [SimpleGraph.Walk.support_map]
  dsimp [hHom]
  simpa using hp v

private lemma not_nontraceable_n10_of_deg4 {G : SimpleGraph V} [DecidableRel G.Adj]
    {z c d : V} (hcard : Fintype.card V = 10)
    (hconn : G.Connected) (hconn_z : IsConnectedSet G (Finset.univ.erase z))
    (hzc : G.Adj z c) (hzd : G.Adj z d)
    (hNcd : G.neighborFinset z = {c, d}) (hcd : c ≠ d)
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hdegc : 4 ≤ G.degree c)
    (hLs : Ls G < 6) (hntr : ¬ IsTraceable G) : False := by
  classical
  let G' := delEdge G z c
  have hG'_conn : G'.Connected :=
    delEdge_connected_of_erase_connected z c d hzc hzd hcd hconn_z
  have hG'_not2 : ¬ IsTwoConnected G' :=
    not_twoConnected_delEdge z c d hcard hzc hNcd hcd
  have hrest' : ∀ v : V, v ≠ z → 3 ≤ G'.degree v := by
    intro v hvz
    by_cases hvc : v = c
    · rw [hvc]
      change 3 ≤ (delEdge G z c).degree c
      rw [delEdge_degree_right G z c hzc]
      omega
    · change 3 ≤ (delEdge G z c).degree v
      rw [← (delEdge G z c).card_neighborFinset_eq_degree,
        delEdge_neighborFinset_of_ne G z c v hvz hvc,
        G.card_neighborFinset_eq_degree]
      exact hrest v hvz
  have hdz' : G'.degree z < 3 := by
    change (delEdge G z c).degree z < 3
    rw [delEdge_degree_left G z c hzc]
    omega
  have hn9 : 9 ≤ Fintype.card V := by omega
  have hn13 : Fintype.card V ≤ 13 := by omega
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have h11triv : H11L G' z := by
    intro u C1 hres h11 hHP
    omega
  have hcut := delZ_s3_9to13_of_H10L_H11L G' hG'_conn z hrest' hdz' hn9 hn13 hG'_not2
    h10L_proved h11triv
  rcases hcut with htrG' | h6
  · exact hntr (isTraceable_of_delEdge z c htrG')
  · let hHom : G' →g G := ⟨fun v => v, fun {u v} h => h.1⟩
    have hLs_le : Ls G' ≤ Ls G :=
      ls_ge_of_hom_injective G hconn G' hG'_conn hHom (fun x y hxy => by dsimp [hHom] at hxy; exact hxy)
    have : (6 : ℝ) ≤ Ls G := h6.trans hLs_le
    linarith


/-- **n = 10 miss-Z socket, the `deg >= 4` neighbour half** (0 sorry): if one of the two
neighbours of `z` has degree at least 4, deleting the edge to it and applying the cut
closure (whose `H11L` premise is vacuous at `|V| = 10`) yields either a Hamilton path of `G`
(contradicting `hntr`) or `6 <= Ls G` (contradicting `hLs`). Hence a `MissZCds`
certificate exists. -/
theorem missZ_cds_n10_of_deg4_ls {G : SimpleGraph V} [DecidableRel G.Adj]
    {z a b : V} (hcard : Fintype.card V = 10)
    (hconn : G.Connected) (h2a : ∀ u : V, IsConnectedSet G (Finset.univ.erase u))
    (hza : G.Adj z a) (hzb : G.Adj z b)
    (hNab : G.neighborFinset z = {a, b}) (hab : a ≠ b)
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hLs : Ls G < 6)
    (hntr : ¬ IsTraceable G)
    (hdeg4 : 4 ≤ G.degree a ∨ 4 ≤ G.degree b) :
    ∃ D : Finset V, MissZCds G z D := by
  have hfalse : False := by
    rcases hdeg4 with hda | hdb
    · exact not_nontraceable_n10_of_deg4 hcard hconn (h2a z) hza hzb hNab hab
        hrest hdz hda hLs hntr
    · have hNba : G.neighborFinset z = {b, a} := by
        rw [hNab]
        ext v; simp only [mem_insert, mem_singleton]
        constructor <;> intro h <;> tauto
      exact not_nontraceable_n10_of_deg4 hcard hconn (h2a z) hzb hza hNba hab.symm
        hrest hdz hdb hLs hntr
  exact hfalse.elim

end WOWII190
