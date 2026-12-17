import WOWII190.DelZ_S4_11to16_NonTough
import WOWII190.R38_S4_FiberDelta

/- Scratch module: `(3,4,4) ¬s₁~s₂` bridge finder for n = 14, k = 2.

The double vertex is NOT forced here (a size-4 vertex with `v ~ s₁ ∧ ¬ v ~ s₂` can reach
`deg ≥ 4` via three internal neighbors), so the CDS uses an `s₁–a–b–s₂` bridge instead.
This module proves the reusable finder `delZ_s4_k2_n14_344_bridge`:
  `∃ i a b, a ∈ fib i ∧ b ∈ fib i ∧ a ~ s₁ ∧ b ~ s₂ ∧ (a = b ∨ a ~ b)`.
Once green, the lemma (and its helper) is folded into `R38_S4_K2n14.lean`. -/

noncomputable section
namespace WOWII190
open SimpleGraph Finset Classical
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Size-3 fiber: `v ~ s₁` with `¬ v ~ s₂` forces `v` to dominate every other fiber vertex
(because `deg v ≥ 4` and `N(v) ⊆ (F \ {v}) ∪ {s₁, z}` has size at most 4). -/
lemma delZ_s4_size3_full (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (s1 s2 : V) (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (F : Finset V) (hF3 : F.card = 3) (hzF : z ∉ F)
    (hclosed : ∀ v ∈ F, ∀ w, G.Adj v w → w ∈ F ∨ w ∈ S ∨ w = z)
    (v : V) (hv : v ∈ F) (hvs1 : G.Adj v s1) (hn2 : ¬ G.Adj v s2) :
    ∀ w ∈ F, w ≠ v → G.Adj v w := by
  classical
  intro w hw hwv
  have hsub : G.neighborFinset v ⊆ (F.erase v) ∪ ({s1, z} : Finset V) := fun x hx => by
    have hadj := (G.mem_neighborFinset v x).mp hx
    have hc := hclosed v hv x hadj
    rcases hc with hxF | hxS | hxz
    · exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, hxF⟩)
    · rw [hS_eq] at hxS
      rcases Finset.mem_insert.mp hxS with h1 | h2
      · exact mem_union_right _ (by simp [h1])
      · have h2' : x = s2 := Finset.mem_singleton.mp h2
        exact False.elim (hn2 (h2' ▸ hadj))
    · exact mem_union_right _ (by simp [hxz])
  have hrhs : ((F.erase v) ∪ ({s1, z} : Finset V)).card ≤ 4 := by
    have c1 := card_union_le (F.erase v) ({s1, z} : Finset V)
    have c2 := card_insert_le s1 ({z} : Finset V)
    rw [card_singleton] at c2
    rw [card_erase_of_mem hv, hF3] at c1
    omega
  have hvz : v ≠ z := fun h => hzF (h ▸ hv)
  have hdeg : 4 ≤ (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest v hvz
  have heq : G.neighborFinset v = (F.erase v) ∪ ({s1, z} : Finset V) := by
    apply Finset.eq_of_subset_of_card_le hsub
    omega
  have hw_er : w ∈ F.erase v := mem_erase.mpr ⟨hwv, hw⟩
  exact (G.mem_neighborFinset v w).mp (heq.symm ▸ (mem_union_left _ hw_er))

/-- Single-type case of the `(3,4,4) ¬s₁~s₂` bridge: the unique size-3 fiber `q` is entirely
`~ sa` (and, by no-double, `~̸ sb`). Then `z`'s only neighbors are `q`; `sa` and `sb` each have a
size-4 neighbor `a`, `b`; if they lie in different fibers the set `{sa, z} ∪ q ∪ (a's fiber)`
is closed, disconnecting `sb` from `sa` — so `a, b` share a fiber and `a ~ b`. -/
lemma delZ_s4_k2_n14_344_single (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn14 : Fintype.card V = 14)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hge3 : ∀ i : Fin 3, 3 ≤ (delZ_s4_cutFiber z S f i).card)
    (hle4 : ∀ i : Fin 3, (delZ_s4_cutFiber z S f i).card ≤ 4)
    (sa sb : V) (hS_eq : S = ({sa, sb} : Finset V)) (hnsab : ¬ G.Adj sa sb)
    (q : Fin 3) (hq3 : (delZ_s4_cutFiber z S f q).card = 3)
    (hq_all_a : ∀ v ∈ delZ_s4_cutFiber z S f q, G.Adj v sa)
    (hno_double : ∀ d i, d ∈ delZ_s4_cutFiber z S f i → ¬ (G.Adj d sa ∧ G.Adj d sb)) :
    ∃ i : Fin 3, ∃ a b : V, a ∈ delZ_s4_cutFiber z S f i ∧ b ∈ delZ_s4_cutFiber z S f i
      ∧ G.Adj a sa ∧ G.Adj b sb ∧ (a = b ∨ G.Adj a b) := by
  classical
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hsaS : sa ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hsbS : sb ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hsaz : sa ≠ z := fun h => hzS (h ▸ hsaS)
  have hsbz : sb ≠ z := fun h => hzS (h ▸ hsbS)
  have hsasb_ne : sa ≠ sb := by
    intro h
    have hS1 : S.card = 1 := by rw [hS_eq, h]; simp
    omega
  have hsum : ∑ i : Fin 3, (fib i).card = 11 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h11 : Fintype.card V - 1 - S.card = 11 := by omega
    simpa [fib] using h.trans h11
  have hge3' : ∀ i : Fin 3, 3 ≤ (fib i).card := fun i => by simpa [fib] using hge3 i
  have hle4' : ∀ i : Fin 3, (fib i).card ≤ 4 := fun i => by simpa [fib] using hle4 i
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hsaF : ∀ i : Fin 3, sa ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hsaS
  have hsbF : ∀ i : Fin 3, sb ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hsbS
  have hfib_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (fib i) (fib j) := fun i j hij =>
    Finset.disjoint_left.mpr fun w hwi hwj => by
      obtain ⟨_, hf1⟩ := (mem_filter.mp hwi).2
      obtain ⟨_, hf2⟩ := (mem_filter.mp hwj).2
      exact hij (hf1.symm.trans hf2)
  have hq3' : (fib q).card = 3 := by simpa [fib] using hq3
  have hdom2_q : ∀ v ∈ fib q, G.Adj v sa ∨ G.Adj v sb := fun v hv =>
    delZ_s4_dom2_3 G z hrest sa sb S hS_eq (fib q) hq3' (hzF q) (hclosed q) v hv
  have hz_q : ∀ v ∈ fib q, G.Adj v z := fun v hv => by
    have h12 := hdom2_q v hv
    rcases h12 with h1 | h2
    · have hn2 : ¬ G.Adj v sb := fun h2 => hno_double v q hv ⟨h1, h2⟩
      exact delZ_s4_single_z3 G z hrest sa sb S hS_eq (fib q) hq3' (hzF q) (hclosed q) v hv h1 hn2
    · have hn1 : ¬ G.Adj v sa := fun h1 => hno_double v q hv ⟨h1, h2⟩
      exact delZ_s4_single_z3' G z hrest sa sb S hS_eq (fib q) hq3' (hzF q) (hclosed q) v hv h2 hn1
  have hz_deg3 : G.degree z = 3 := by
    have hsub : fib q ⊆ G.neighborFinset z := fun v hv =>
      (G.mem_neighborFinset z v).mpr (hz_q v hv).symm
    have hle1 := card_le_card hsub
    rw [hq3'] at hle1
    rw [G.card_neighborFinset_eq_degree] at hle1
    omega
  have hz_card3 : (G.neighborFinset z).card = 3 := by
    rw [G.card_neighborFinset_eq_degree, hz_deg3]
  have hz_eq : fib q = G.neighborFinset z := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv; exact (G.mem_neighborFinset z v).mpr (hz_q v hv).symm
    · rw [hq3', hz_card3]
  have hz_nbrs_q : ∀ w : V, G.Adj z w → w ∈ fib q := fun w hzw =>
    hz_eq.symm ▸ (G.mem_neighborFinset z w).mpr hzw
  have hz_not_sa : ¬ G.Adj z sa := fun h => hsaF q (hz_nbrs_q sa h)
  have hz_not_sb : ¬ G.Adj z sb := fun h => hsbF q (hz_nbrs_q sb h)
  have hsa_has_a : ∃ a : V, G.Adj a sa ∧ a ∉ fib q := by
    by_contra h; push_neg at h
    have hsub : G.neighborFinset sa ⊆ fib q := fun a ha => by
      have hsaa : G.Adj a sa := ((G.mem_neighborFinset sa a).mp ha).symm
      exact h a hsaa
    have hle := card_le_card hsub
    rw [hq3', G.card_neighborFinset_eq_degree] at hle
    have hdeg_sa : 4 ≤ G.degree sa := hrest sa hsaz
    omega
  have hsb_has_b : ∃ b : V, G.Adj b sb ∧ b ∉ fib q := by
    have hsb_not_q : ∀ v ∈ fib q, ¬ G.Adj v sb := fun v hv h =>
      hno_double v q hv ⟨hq_all_a v hv, h⟩
    have hdeg_sb : 4 ≤ G.degree sb := hrest sb hsbz
    rw [← G.card_neighborFinset_eq_degree] at hdeg_sb
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset sb).card)
    have hbsb : G.Adj b sb := ((G.mem_neighborFinset sb b).mp hb).symm
    have hbnq : b ∉ fib q := fun hbq => hsb_not_q b hbq hbsb
    exact ⟨b, hbsb, hbnq⟩
  obtain ⟨a, hasa, hanq⟩ := hsa_has_a
  obtain ⟨b, hbsb, hbnq⟩ := hsb_has_b
  have haS : a ∉ S := by
    intro h; rw [hS_eq] at h
    rcases Finset.mem_insert.mp h with h1 | h2
    · exact hasa.ne h1
    · have h2' : a = sb := Finset.mem_singleton.mp h2
      exact hnsab (h2' ▸ hasa).symm
  have haz : a ≠ z := fun h => hz_not_sa (h ▸ hasa)
  let ia : Fin 3 := f ⟨a, ⟨haz, haS⟩⟩
  have ha_ia : a ∈ fib ia := by
    dsimp only [fib, delZ_s4_cutFiber]
    refine mem_filter.mpr ⟨mem_univ a, ⟨⟨haz, haS⟩, rfl⟩⟩
  have hia_ne_q : ia ≠ q := fun h => hanq (h ▸ ha_ia)
  have hbS : b ∉ S := by
    intro h; rw [hS_eq] at h
    rcases Finset.mem_insert.mp h with h1 | h2
    · have h1' : b = sa := h1
      exact hnsab (h1' ▸ hbsb)
    · have h2' : b = sb := Finset.mem_singleton.mp h2
      exact hbsb.ne h2'
  have hbz : b ≠ z := fun h => hz_not_sb (h ▸ hbsb)
  let ib : Fin 3 := f ⟨b, ⟨hbz, hbS⟩⟩
  have hb_ib : b ∈ fib ib := by
    dsimp only [fib, delZ_s4_cutFiber]
    refine mem_filter.mpr ⟨mem_univ b, ⟨⟨hbz, hbS⟩, rfl⟩⟩
  have hib_ne_q : ib ≠ q := fun h => hbnq (h ▸ hb_ib)
  by_cases hia_eq_ib : ia = ib
  · have hb_ia : b ∈ fib ia := hia_eq_ib.symm ▸ hb_ib
    have ha_not_sb : ¬ G.Adj a sb := fun h => hno_double a ia ha_ia ⟨hasa, h⟩
    have ha_not_z : ¬ G.Adj a z := fun h => hanq (hz_nbrs_q a h.symm)
    have hab_ne : a ≠ b := fun h => hno_double a ia ha_ia ⟨hasa, h ▸ hbsb⟩
    have hab : G.Adj a b := delZ_s4_single_univ4 G z hrest sa sb S hS_eq (fib ia)
      (hle4' ia) (hzF ia) (hsaF ia) (hclosed ia) a b ha_ia hb_ia hab_ne hasa ha_not_sb ha_not_z
    exact ⟨ia, a, b, by simpa [fib] using ha_ia, by simpa [fib] using hb_ia, hasa, hbsb, Or.inr hab⟩
  · have hia_ne_ib : ia ≠ ib := hia_eq_ib
    by_cases hsa_ib : ∃ c ∈ fib ib, G.Adj c sa
    · obtain ⟨c, hcib, hsca⟩ := hsa_ib
      have hc_not_sb : ¬ G.Adj c sb := fun h => hno_double c ib hcib ⟨hsca, h⟩
      have hc_not_z : ¬ G.Adj c z := fun h =>
        (Finset.disjoint_left.mp (hfib_disj q ib hib_ne_q.symm)) (hz_nbrs_q c h.symm) hcib
      have hcb_ne : c ≠ b := fun h => hno_double c ib hcib ⟨hsca, h ▸ hbsb⟩
      have hcb : G.Adj c b := delZ_s4_single_univ4 G z hrest sa sb S hS_eq (fib ib)
        (hle4' ib) (hzF ib) (hsaF ib) (hclosed ib) c b hcib hb_ib hcb_ne hsca hc_not_sb hc_not_z
      exact ⟨ib, c, b, by simpa [fib] using hcib, by simpa [fib] using hb_ib, hsca, hbsb, Or.inr hcb⟩
    · by_cases hia_sb : ∃ c ∈ fib ia, G.Adj c sb
      · obtain ⟨c, hcia, hcsb⟩ := hia_sb
        have hc_not_sa : ¬ G.Adj c sa := fun h => hno_double c ia hcia ⟨h, hcsb⟩
        have hc_not_z : ¬ G.Adj c z := fun h =>
          (Finset.disjoint_left.mp (hfib_disj q ia hia_ne_q.symm)) (hz_nbrs_q c h.symm) hcia
        have hac_ne : a ≠ c := fun h => hno_double a ia ha_ia ⟨hasa, h ▸ hcsb⟩
        have hca : G.Adj c a := delZ_s4_single_univ4' G z hrest sa sb S hS_eq (fib ia)
          (hle4' ia) (hzF ia) (hsbF ia) (hclosed ia) c a hcia ha_ia hac_ne.symm hcsb hc_not_sa hc_not_z
        exact ⟨ia, a, c, by simpa [fib] using ha_ia, by simpa [fib] using hcia, hasa, hcsb, Or.inr hca.symm⟩
      · let A : Finset V := insert sa (insert z (fib q ∪ fib ia))
        have hqiaib_exhaust : ∀ j : Fin 3, j = q ∨ j = ia ∨ j = ib := fun j => by
          have hvals : j.val = q.val ∨ j.val = ia.val ∨ j.val = ib.val := by
            have hj3 : j.val < 3 := j.isLt
            have hq3v : q.val < 3 := q.isLt
            have hia3v : ia.val < 3 := ia.isLt
            have hib3v : ib.val < 3 := ib.isLt
            have hqia : q.val ≠ ia.val := fun h => hia_ne_q.symm (Fin.ext h)
            have hqib : q.val ≠ ib.val := fun h => hib_ne_q.symm (Fin.ext h)
            have hiaib : ia.val ≠ ib.val := fun h => hia_ne_ib (Fin.ext h)
            omega
          rcases hvals with hjq | hjia | hjib
          · exact Or.inl (Fin.ext hjq)
          · exact Or.inr (Or.inl (Fin.ext hjia))
          · exact Or.inr (Or.inr (Fin.ext hjib))
        have hcover : ∀ y : V, (∃ j : Fin 3, y ∈ fib j) ∨ y = z ∨ y ∈ S := fun y => by
          have hy := (delZ_s4_cutFiber_union z S f hzS).symm ▸ mem_univ y
          rw [mem_union] at hy
          rcases hy with hyF | hyS
          · obtain ⟨j, _, hyj⟩ := Finset.mem_biUnion.mp hyF
            exact Or.inl ⟨j, by simpa [fib] using hyj⟩
          · exact Or.inr (Finset.mem_insert.mp hyS)
        have hA_closed : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A := by
          intro x hx y hxy
          rw [mem_insert, mem_insert, mem_union] at hx
          rcases hx with hxsa | hxz | hxq | hxia
          · have hsay : G.Adj sa y := hxsa ▸ hxy
            have hysb : y ≠ sb := fun h => hnsab (h ▸ hsay)
            have hyib : y ∉ fib ib := fun hyib => hsa_ib ⟨y, hyib, hsay.symm⟩
            rcases hcover y with ⟨jy, hyjy⟩ | hyz | hyS
            · rcases hqiaib_exhaust jy with hq | hia' | hib'
              · exact mem_insert_of_mem (mem_insert_of_mem (by simp [hq ▸ hyjy]))
              · exact mem_insert_of_mem (mem_insert_of_mem (by simp [hia' ▸ hyjy]))
              · exact False.elim (hyib (hib' ▸ hyjy))
            · exact False.elim (hz_not_sa (hyz ▸ hsay).symm)
            · rw [hS_eq] at hyS
              rcases Finset.mem_insert.mp hyS with h1 | h2
              · exact False.elim (hsay.ne h1.symm)
              · exact False.elim (hysb (Finset.mem_singleton.mp h2))
          · have hzy : G.Adj z y := hxz ▸ hxy
            exact mem_insert_of_mem (mem_insert_of_mem (by simp [hz_nbrs_q y hzy]))
          · have hc := hclosed q x hxq y hxy
            rcases hc with hyq | hyS | hyz
            · exact mem_insert_of_mem (mem_insert_of_mem (by simp [hyq]))
            · rw [hS_eq] at hyS
              rcases Finset.mem_insert.mp hyS with h1 | h2
              · exact h1.symm ▸ mem_insert_self sa (insert z (fib q ∪ fib ia))
              · have h2' : y = sb := Finset.mem_singleton.mp h2
                exact False.elim (hno_double x q hxq ⟨hq_all_a x hxq, h2' ▸ hxy⟩)
            · exact hyz.symm ▸ mem_insert_of_mem (mem_insert_self z (fib q ∪ fib ia))
          · have hc := hclosed ia x hxia y hxy
            rcases hc with hyia | hyS | hyz
            · exact mem_insert_of_mem (mem_insert_of_mem (by simp [hyia]))
            · rw [hS_eq] at hyS
              rcases Finset.mem_insert.mp hyS with h1 | h2
              · exact h1.symm ▸ mem_insert_self sa (insert z (fib q ∪ fib ia))
              · have h2' : y = sb := Finset.mem_singleton.mp h2
                exact False.elim (hia_sb ⟨x, hxia, h2' ▸ hxy⟩)
            · exact hyz.symm ▸ mem_insert_of_mem (mem_insert_self z (fib q ∪ fib ia))
        have hsb_not_A : sb ∉ A := by
          intro h
          rw [mem_insert, mem_insert, mem_union] at h
          rcases h with h1 | h2 | h3 | h4
          · exact hsasb_ne h1.symm
          · exact hsbz h2
          · exact hsbF q h3
          · exact hsbF ia h4
        obtain ⟨p⟩ := hConn sa sb
        exact False.elim (hsb_not_A (delZ_s4_walk_end_mem_of_closed G A p (by simp [A]) hA_closed))

/-- `(3,4,4) ¬ s₁~s₂` bridge finder: there exist `a, b` in a common fiber with `a ~ s₁`,
`b ~ s₂` and `a = b ∨ a ~ b`. -/
lemma delZ_s4_k2_n14_344_bridge (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn14 : Fintype.card V = 14)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hge3 : ∀ i : Fin 3, 3 ≤ (delZ_s4_cutFiber z S f i).card)
    (hle4 : ∀ i : Fin 3, (delZ_s4_cutFiber z S f i).card ≤ 4)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V))
    (hns12 : ¬ G.Adj s1 s2) :
    ∃ i : Fin 3, ∃ a b : V, a ∈ delZ_s4_cutFiber z S f i ∧ b ∈ delZ_s4_cutFiber z S f i
      ∧ G.Adj a s1 ∧ G.Adj b s2 ∧ (a = b ∨ G.Adj a b) := by
  classical
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hsum : ∑ i : Fin 3, (fib i).card = 11 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h11 : Fintype.card V - 1 - S.card = 11 := by omega
    simpa [fib] using h.trans h11
  have hge3' : ∀ i : Fin 3, 3 ≤ (fib i).card := fun i => by simpa [fib] using hge3 i
  have hle4' : ∀ i : Fin 3, (fib i).card ≤ 4 := fun i => by simpa [fib] using hle4 i
  have hq_exists : ∃ q : Fin 3, (fib q).card = 3 := by
    by_contra h; push_neg at h
    have hall4 : ∀ i : Fin 3, (fib i).card = 4 := fun i => by
      have hge := hge3' i; have hle := hle4' i
      have hne : (fib i).card ≠ 3 := fun hh => h i hh
      omega
    have hsum4 : ∑ i : Fin 3, (fib i).card = 12 := by
      rw [Finset.sum_congr rfl (fun i _ => hall4 i)]; norm_num
    omega
  obtain ⟨q, hq3⟩ := hq_exists
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  by_cases hdouble : ∃ d : V, (∃ i : Fin 3, d ∈ fib i) ∧ G.Adj d s1 ∧ G.Adj d s2
  · obtain ⟨d, ⟨i, hdi⟩, hd1, hd2⟩ := hdouble
    exact ⟨i, d, d, by simpa [fib] using hdi, by simpa [fib] using hdi, hd1, hd2, Or.inl rfl⟩
  · have hno_double : ∀ d i, d ∈ fib i → ¬ (G.Adj d s1 ∧ G.Adj d s2) := fun d i hdi hd =>
      hdouble ⟨d, ⟨i, hdi⟩, hd⟩
    have hdom2_q : ∀ v ∈ fib q, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
      delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib q) hq3 (hzF q) (hclosed q) v hv
    have hq_both : ((∃ v ∈ fib q, G.Adj v s1) ∧ (∃ v ∈ fib q, G.Adj v s2)) ∨
        (∀ v ∈ fib q, G.Adj v s1) ∨ (∀ v ∈ fib q, G.Adj v s2) := by
      by_cases hall1 : ∀ v ∈ fib q, G.Adj v s1
      · exact Or.inr (Or.inl hall1)
      · push_neg at hall1
        obtain ⟨v0, hv0, hnv0s1⟩ := hall1
        have hv0s2 : G.Adj v0 s2 := by
          have h12 := hdom2_q v0 hv0
          rcases h12 with h1 | h2
          · exact False.elim (hnv0s1 h1)
          · exact h2
        by_cases hall2 : ∀ v ∈ fib q, G.Adj v s2
        · exact Or.inr (Or.inr hall2)
        · push_neg at hall2
          obtain ⟨v1, hv1, hnv1s2⟩ := hall2
          have hv1s1 : G.Adj v1 s1 := by
            have h12 := hdom2_q v1 hv1
            rcases h12 with h1 | h2
            · exact h1
            · exact False.elim (hnv1s2 h2)
          exact Or.inl ⟨⟨v1, hv1, hv1s1⟩, v0, hv0, hv0s2⟩
    rcases hq_both with hboth | hall1 | hall2
    · obtain ⟨⟨q1, hq1, hq1s1⟩, q3, hq3m, hq3s2⟩ := hboth
      have hq1s2 : ¬ G.Adj q1 s2 := fun h => hno_double q1 q hq1 ⟨hq1s1, h⟩
      have hq1q3 : G.Adj q1 q3 := by
        have hfull := delZ_s4_size3_full G z hrest s1 s2 S hS_eq (fib q) hq3 (hzF q) (hclosed q) q1 hq1 hq1s1 hq1s2
        have hq1_ne_q3 : q1 ≠ q3 := fun h => hno_double q1 q hq1 ⟨hq1s1, h ▸ hq3s2⟩
        exact hfull q3 hq3m hq1_ne_q3.symm
      exact ⟨q, q1, q3, by simpa [fib] using hq1, by simpa [fib] using hq3m, hq1s1, hq3s2, Or.inr hq1q3⟩
    · obtain ⟨i, a, b, hia, hib, has1, hbs2, hab⟩ := delZ_s4_k2_n14_344_single G hConn z hrest
        hdz hn14 S hzS hS2 f hf hno hge3 hle4 s1 s2 hS_eq hns12 q (by simpa [fib] using hq3)
        (fun v hv => by simpa [fib] using hall1 v hv) hno_double
      exact ⟨i, a, b, hia, hib, has1, hbs2, hab⟩
    · have hS_eq' : S = ({s2, s1} : Finset V) := by
        rw [hS_eq]; ext x; simp [or_comm]
      have hns21 : ¬ G.Adj s2 s1 := fun h => hns12 h.symm
      obtain ⟨i, a, b, hia, hib, has2, hbs1, hab⟩ := delZ_s4_k2_n14_344_single G hConn z hrest
        hdz hn14 S hzS hS2 f hf hno hge3 hle4 s2 s1 hS_eq' hns21 q (by simpa [fib] using hq3)
        (fun v hv => by simpa [fib] using hall2 v hv) (fun d i hdi hd => hno_double d i hdi ⟨hd.2, hd.1⟩)
      rcases hab with heq | hadj
      · exact ⟨i, b, a, hib, hia, hbs1, has2, Or.inl heq.symm⟩
      · exact ⟨i, b, a, hib, hia, hbs1, has2, Or.inr hadj.symm⟩

/-- `(3,4,4) ¬ s₁~s₂` with `z` near `{s₁, s₂}` (or a good neighbor): the bridge `a, b` plus
`{z, s₁, s₂}` gives a CDS of size `≤ 6 ≤ 14 − 8`. -/
theorem delZ_s4_k2_n14_344_nots12_zconn_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn14 : Fintype.card V = 14)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hge3 : ∀ i : Fin 3, 3 ≤ (delZ_s4_cutFiber z S f i).card)
    (hle4 : ∀ i : Fin 3, (delZ_s4_cutFiber z S f i).card ≤ 4)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V))
    (hns12 : ¬ G.Adj s1 s2)
    (hz_near : G.Adj z s1 ∨ G.Adj z s2 ∨ (∃ w : V, G.Adj z w ∧ (G.Adj w s1 ∨ G.Adj w s2))) : False := by
  classical
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hcds : ∀ (D : Finset V), D.card ≤ 6 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hdom3 : ∀ i : Fin 3, ∀ v ∈ fib i, G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z := fun i v hv =>
    delZ_s4_dom3_le4 G z hrest s1 s2 S hS_eq (fib i) (by simpa [fib] using hle4 i) (hzF i) (hclosed i) v hv
  obtain ⟨i, a, b, hia, hib, has1, hbs2, hab⟩ := delZ_s4_k2_n14_344_bridge G hConn z hrest hdz
    hn14 S hzS hS2 f hf hno hge3 hle4 s1 s2 hS_eq hns12
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hs1z : s1 ≠ z := fun h => hzS (h ▸ hs1S)
  have hs2z : s2 ≠ z := fun h => hzS (h ▸ hs2S)
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hs2F : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs2S
  rcases hz_near with hzs1 | hzs2 | hzgood
  · -- z ~ s1
    let D : Finset V := insert s2 (insert b (insert a (insert s1 ({z} : Finset V))))
    have hD_card : D.card ≤ 6 := by
      dsimp only [D]
      have c1 := card_insert_le s2 (insert b (insert a (insert s1 ({z} : Finset V))))
      have c2 := card_insert_le b (insert a (insert s1 ({z} : Finset V)))
      have c3 := card_insert_le a (insert s1 ({z} : Finset V))
      have c4 := card_insert_le s1 ({z} : Finset V)
      rw [card_singleton] at c4; omega
    have hD_conn : IsConnectedSet G D := by
      have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
      have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzs1.symm
      have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self s1 ({z} : Finset V)) has1
      rcases hab with heq | hadj
      · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self a (insert s1 ({z} : Finset V))) (heq.symm ▸ hbs2).symm
        simpa [D, heq] using h3
      · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self a (insert s1 ({z} : Finset V))) hadj.symm
        exact isConnectedSet_insert_of_adj G h3 (mem_insert_self b (insert a (insert s1 ({z} : Finset V)))) hbs2.symm
    have hD_dom : IsDomSet G D := by
      intro v
      by_cases hvz : v = z
      · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
      · by_cases hv1 : v = s1
        · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
        · by_cases hv2 : v = s2
          · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
          · have hvS : v ∉ S := by
              intro h
              rw [hS_eq] at h
              rcases Finset.mem_insert.mp h with rfl | hx2
              · exact hv1 rfl
              · exact hv2 (Finset.mem_singleton.mp hx2)
            have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
            let t : Fin 3 := f ⟨v, hvn⟩
            have hvt : v ∈ fib t := by
              dsimp only [fib, delZ_s4_cutFiber]
              refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
            rcases hdom3 t v hvt with hvs1 | hvs2 | hvz'
            · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
            · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
            · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
    exact hcds D (by omega) hD_conn hD_dom
  · -- z ~ s2
    let D : Finset V := insert s1 (insert a (insert b (insert s2 ({z} : Finset V))))
    have hD_card : D.card ≤ 6 := by
      dsimp only [D]
      have c1 := card_insert_le s1 (insert a (insert b (insert s2 ({z} : Finset V))))
      have c2 := card_insert_le a (insert b (insert s2 ({z} : Finset V)))
      have c3 := card_insert_le b (insert s2 ({z} : Finset V))
      have c4 := card_insert_le s2 ({z} : Finset V)
      rw [card_singleton] at c4; omega
    have hD_conn : IsConnectedSet G D := by
      have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
      have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzs2.symm
      have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self s2 ({z} : Finset V)) hbs2
      rcases hab with heq | hadj
      · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self b (insert s2 ({z} : Finset V))) (heq ▸ has1).symm
        simpa [D, heq] using h3
      · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self b (insert s2 ({z} : Finset V))) hadj
        exact isConnectedSet_insert_of_adj G h3 (mem_insert_self a (insert b (insert s2 ({z} : Finset V)))) has1.symm
    have hD_dom : IsDomSet G D := by
      intro v
      by_cases hvz : v = z
      · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
      · by_cases hv2 : v = s2
        · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
        · by_cases hv1 : v = s1
          · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
          · have hvS : v ∉ S := by
              intro h
              rw [hS_eq] at h
              rcases Finset.mem_insert.mp h with rfl | hx2
              · exact hv1 rfl
              · exact hv2 (Finset.mem_singleton.mp hx2)
            have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
            let t : Fin 3 := f ⟨v, hvn⟩
            have hvt : v ∈ fib t := by
              dsimp only [fib, delZ_s4_cutFiber]
              refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
            rcases hdom3 t v hvt with hvs1 | hvs2 | hvz'
            · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
            · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
            · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
    exact hcds D (by omega) hD_conn hD_dom
  · -- good neighbor w
    obtain ⟨w, hzw, hw⟩ := hzgood
    rcases hw with hws1 | hws2
    · let D : Finset V := insert s2 (insert b (insert a (insert s1 (insert w ({z} : Finset V)))))
      have hD_card : D.card ≤ 6 := by
        dsimp only [D]
        have c1 := card_insert_le s2 (insert b (insert a (insert s1 (insert w ({z} : Finset V)))))
        have c2 := card_insert_le b (insert a (insert s1 (insert w ({z} : Finset V))))
        have c3 := card_insert_le a (insert s1 (insert w ({z} : Finset V)))
        have c4 := card_insert_le s1 (insert w ({z} : Finset V))
        have c5 := card_insert_le w ({z} : Finset V)
        rw [card_singleton] at c5; omega
      have hD_conn : IsConnectedSet G D := by
        have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
        have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzw.symm
        have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hws1.symm
        have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self s1 (insert w ({z} : Finset V))) has1
        rcases hab with heq | hadj
        · have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self a (insert s1 (insert w ({z} : Finset V)))) (heq.symm ▸ hbs2).symm
          simpa [D, heq] using h4
        · have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self a (insert s1 (insert w ({z} : Finset V)))) hadj.symm
          exact isConnectedSet_insert_of_adj G h4 (mem_insert_self b (insert a (insert s1 (insert w ({z} : Finset V))))) hbs2.symm
      have hD_dom : IsDomSet G D := by
        intro v
        by_cases hvz : v = z
        · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
        · by_cases hvw : v = w
          · exact ⟨w, by simp [D], by rw [hvw]; exact mem_insert_self w (G.neighborFinset w)⟩
          · by_cases hv1 : v = s1
            · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
            · by_cases hv2 : v = s2
              · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
              · have hvS : v ∉ S := by
                  intro h
                  rw [hS_eq] at h
                  rcases Finset.mem_insert.mp h with rfl | hx2
                  · exact hv1 rfl
                  · exact hv2 (Finset.mem_singleton.mp hx2)
                have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                let t : Fin 3 := f ⟨v, hvn⟩
                have hvt : v ∈ fib t := by
                  dsimp only [fib, delZ_s4_cutFiber]
                  refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                rcases hdom3 t v hvt with hvs1 | hvs2 | hvz'
                · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
      exact hcds D (by omega) hD_conn hD_dom
    · let D : Finset V := insert s1 (insert a (insert b (insert s2 (insert w ({z} : Finset V)))))
      have hD_card : D.card ≤ 6 := by
        dsimp only [D]
        have c1 := card_insert_le s1 (insert a (insert b (insert s2 (insert w ({z} : Finset V)))))
        have c2 := card_insert_le a (insert b (insert s2 (insert w ({z} : Finset V))))
        have c3 := card_insert_le b (insert s2 (insert w ({z} : Finset V)))
        have c4 := card_insert_le s2 (insert w ({z} : Finset V))
        have c5 := card_insert_le w ({z} : Finset V)
        rw [card_singleton] at c5; omega
      have hD_conn : IsConnectedSet G D := by
        have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
        have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzw.symm
        have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hws2.symm
        have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self s2 (insert w ({z} : Finset V))) hbs2
        rcases hab with heq | hadj
        · have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self b (insert s2 (insert w ({z} : Finset V)))) (heq ▸ has1).symm
          simpa [D, heq] using h4
        · have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self b (insert s2 (insert w ({z} : Finset V)))) hadj
          exact isConnectedSet_insert_of_adj G h4 (mem_insert_self a (insert b (insert s2 (insert w ({z} : Finset V))))) has1.symm
      have hD_dom : IsDomSet G D := by
        intro v
        by_cases hvz : v = z
        · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
        · by_cases hvw : v = w
          · exact ⟨w, by simp [D], by rw [hvw]; exact mem_insert_self w (G.neighborFinset w)⟩
          · by_cases hv2 : v = s2
            · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
            · by_cases hv1 : v = s1
              · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
              · have hvS : v ∉ S := by
                  intro h
                  rw [hS_eq] at h
                  rcases Finset.mem_insert.mp h with rfl | hx2
                  · exact hv1 rfl
                  · exact hv2 (Finset.mem_singleton.mp hx2)
                have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                let t : Fin 3 := f ⟨v, hvn⟩
                have hvt : v ∈ fib t := by
                  dsimp only [fib, delZ_s4_cutFiber]
                  refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                rcases hdom3 t v hvt with hvs1 | hvs2 | hvz'
                · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
      exact hcds D (by omega) hD_conn hD_dom

/-- `(3,4,4) ¬ s₁~s₂` with `z` far from `{s₁, s₂}` and no good neighbor of `z`. The size-3
fiber forces a double vertex `d` (else its vertices are `z`-neighbors and hence good neighbors),
and `u`'s size-4 fiber supplies a vertex `x` adjacent to `s₁`/`s₂`; `{z,u,x,s₁,d,s₂}` is a CDS. -/
theorem delZ_s4_k2_n14_344_nots12_nogood_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn14 : Fintype.card V = 14)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hge3 : ∀ i : Fin 3, 3 ≤ (delZ_s4_cutFiber z S f i).card)
    (hle4 : ∀ i : Fin 3, (delZ_s4_cutFiber z S f i).card ≤ 4)
    (s1 s2 : V) (hS_eq : S = ({s1, s2} : Finset V))
    (hns12 : ¬ G.Adj s1 s2)
    (hz_far : ¬ G.Adj z s1 ∧ ¬ G.Adj z s2)
    (hz_nogood : ∀ w : V, G.Adj z w → ¬ (G.Adj w s1 ∨ G.Adj w s2)) : False := by
  classical
  let fib : Fin 3 → Finset V := delZ_s4_cutFiber z S f
  have hsum : ∑ i : Fin 3, (fib i).card = 11 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    have h11 : Fintype.card V - 1 - S.card = 11 := by omega
    simpa [fib] using h.trans h11
  have hcds : ∀ (D : Finset V), D.card ≤ 6 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => delZ_s4_cutFiber_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => delZ_s4_cutFiber_not_mem_z z S f i
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hs1z : s1 ≠ z := fun h => hzS (h ▸ hs1S)
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (delZ_s4_cutFiber_disjoint_S z S f i) hs1S
  have hge3' : ∀ i : Fin 3, 3 ≤ (fib i).card := fun i => by simpa [fib] using hge3 i
  have hle4' : ∀ i : Fin 3, (fib i).card ≤ 4 := fun i => by simpa [fib] using hle4 i
  have hdom3 : ∀ i : Fin 3, ∀ v ∈ fib i, G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z := fun i v hv =>
    delZ_s4_dom3_le4 G z hrest s1 s2 S hS_eq (fib i) (hle4' i) (hzF i) (hclosed i) v hv
  -- a double vertex is forced (else the size-3 fiber is impossible)
  have hdouble : ∃ d : V, G.Adj d s1 ∧ G.Adj d s2 := by
    by_contra hno_dbl; push_neg at hno_dbl
    have hq_exists : ∃ q : Fin 3, (fib q).card = 3 := by
      by_contra h; push_neg at h
      have hall4 : ∀ i : Fin 3, (fib i).card = 4 := fun i => by
        have hge := hge3' i; have hle := hle4' i
        have hne : (fib i).card ≠ 3 := fun hh => h i hh
        omega
      have hsum4 : ∑ i : Fin 3, (fib i).card = 12 := by
        rw [Finset.sum_congr rfl (fun i _ => hall4 i)]; norm_num
      omega
    obtain ⟨q, hq3⟩ := hq_exists
    have hdom2_q : ∀ v ∈ fib q, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
      delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib q) hq3 (hzF q) (hclosed q) v hv
    have hq_nonempty : (fib q).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib q).card)
    obtain ⟨v, hv⟩ := hq_nonempty
    have h12 := hdom2_q v hv
    rcases h12 with h1 | h2
    · have hn2 : ¬ G.Adj v s2 := fun h2 => hno_dbl v h1 h2
      have hvz := delZ_s4_single_z3 G z hrest s1 s2 S hS_eq (fib q) hq3 (hzF q) (hclosed q) v hv h1 hn2
      exact hz_nogood v hvz.symm (Or.inl h1)
    · have hn1 : ¬ G.Adj v s1 := fun h1 => hno_dbl v h1 h2
      have hvz := delZ_s4_single_z3' G z hrest s1 s2 S hS_eq (fib q) hq3 (hzF q) (hclosed q) v hv h2 hn1
      exact hz_nogood v hvz.symm (Or.inr h2)
  obtain ⟨d, hd1, hd2⟩ := hdouble
  have hz_has_nbr : ∃ w : V, G.Adj z w := by
    obtain ⟨p0⟩ := hConn z s1
    cases p0 with
    | nil => exact absurd rfl hs1z.symm
    | cons hzw _ => exact ⟨_, hzw⟩
  obtain ⟨u, hzu⟩ := hz_has_nbr
  have hu_bad : ¬ G.Adj u s1 ∧ ¬ G.Adj u s2 := by simpa [not_or] using hz_nogood u hzu
  have huz : u ≠ z := hzu.ne.symm
  have huS : u ∉ S := by
    intro h; rw [hS_eq] at h
    rcases Finset.mem_insert.mp h with h1 | h2
    · exact hz_far.1 (h1 ▸ hzu)
    · have h2' : u = s2 := Finset.mem_singleton.mp h2
      exact hz_far.2 (h2' ▸ hzu)
  let iu : Fin 3 := f ⟨u, ⟨huz, huS⟩⟩
  have hui : u ∈ fib iu := by
    dsimp only [fib, delZ_s4_cutFiber]
    refine mem_filter.mpr ⟨mem_univ u, ⟨⟨huz, huS⟩, rfl⟩⟩
  have hsub_u : G.neighborFinset u ⊆ (fib iu).erase u ∪ ({z} : Finset V) := fun w hw => by
    have hadj := (G.mem_neighborFinset u w).mp hw
    have hc := hclosed iu u hui w hadj
    rcases hc with hF | hS | hz
    · exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, hF⟩)
    · rw [hS_eq] at hS
      rcases Finset.mem_insert.mp hS with h1 | h2
      · exact False.elim (hu_bad.1 (h1 ▸ hadj))
      · have h2' : w = s2 := Finset.mem_singleton.mp h2
        exact False.elim (hu_bad.2 (h2' ▸ hadj))
    · exact mem_union_right _ (by simp [hz])
  have hiu4 : (fib iu).card = 4 := by
    by_cases hiu3 : (fib iu).card = 3
    · have hdeg : 4 ≤ (G.neighborFinset u).card := by
        rw [G.card_neighborFinset_eq_degree]; exact hrest u huz
      have hle_card := (card_le_card hsub_u).trans (card_union_le _ _)
      rw [card_singleton, card_erase_of_mem hui, hiu3] at hle_card
      omega
    · have hge := hge3' iu; have hle := hle4' iu
      omega
  have hiu4_le : (fib iu).card ≤ 4 := by omega
  have hu_all : ∀ x ∈ fib iu, x ≠ u → G.Adj u x := fun x hx hxu => by
    have hsub2 : G.neighborFinset u ∩ fib iu ⊆ (fib iu).erase u := fun w hw =>
      mem_erase.mpr ⟨((G.mem_neighborFinset u w).mp (mem_inter.mp hw).1).ne.symm, (mem_inter.mp hw).2⟩
    have hu_internal : 3 ≤ (G.neighborFinset u ∩ fib iu).card := by
      have hsub' : G.neighborFinset u ⊆ (G.neighborFinset u ∩ fib iu) ∪ ({z} : Finset V) := fun w hw => by
        have hadj := (G.mem_neighborFinset u w).mp hw
        have hc := hclosed iu u hui w hadj
        rcases hc with hF | hS | hz
        · exact mem_union_left _ (mem_inter.mpr ⟨hw, hF⟩)
        · rw [hS_eq] at hS
          rcases Finset.mem_insert.mp hS with h1 | h2
          · exact False.elim (hu_bad.1 (h1 ▸ hadj))
          · have h2' : w = s2 := Finset.mem_singleton.mp h2
            exact False.elim (hu_bad.2 (h2' ▸ hadj))
        · exact mem_union_right _ (by simp [hz])
      have hdeg : 4 ≤ (G.neighborFinset u).card := by
        rw [G.card_neighborFinset_eq_degree]; exact hrest u huz
      have hle_card := (card_le_card hsub').trans (card_union_le _ _)
      rw [card_singleton] at hle_card
      omega
    have hcard3 : ((fib iu).erase u).card = 3 := by rw [card_erase_of_mem hui, hiu4]
    have heq : G.neighborFinset u ∩ fib iu = (fib iu).erase u := by
      apply Finset.eq_of_subset_of_card_le hsub2
      have hle := card_le_card hsub2
      rw [hcard3] at hle
      omega
    have hx_in : x ∈ (fib iu).erase u := mem_erase.mpr ⟨hxu, hx⟩
    have hxmem : x ∈ G.neighborFinset u ∩ fib iu := heq.symm ▸ hx_in
    exact (G.mem_neighborFinset u x).mp (mem_inter.mp hxmem).1
  have hex : ∃ x ∈ fib iu, x ≠ u ∧ (G.Adj x s1 ∨ G.Adj x s2) := by
    by_contra hno'; push_neg at hno'
    have hz_all : ∀ x ∈ fib iu, x ≠ u → G.Adj z x := fun x hx hxu => by
      have hdom := delZ_s4_dom3_le4 G z hrest s1 s2 S hS_eq (fib iu) hiu4_le (hzF iu) (hclosed iu) x hx
      rcases hdom with h1 | h2 | hz'
      · exact False.elim ((hno' x hx hxu).1 h1)
      · exact False.elim ((hno' x hx hxu).2 h2)
      · exact hz'.symm
    have hcard3 : ((fib iu).erase u).card = 3 := by rw [card_erase_of_mem hui, hiu4]
    have hsub_z : (fib iu).erase u ⊆ G.neighborFinset z := fun x hx =>
      (G.mem_neighborFinset z x).mpr (hz_all x (mem_erase.mp hx).2 (mem_erase.mp hx).1)
    have hsub_z2 : (fib iu).erase u ∪ ({u} : Finset V) ⊆ G.neighborFinset z := fun x hx => by
      rw [Finset.mem_union] at hx
      rcases hx with hxer | hxu
      · exact hsub_z hxer
      · rw [Finset.mem_singleton] at hxu
        exact (G.mem_neighborFinset z x).mpr (hxu.symm ▸ hzu)
    have hle_z := card_le_card hsub_z2
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx hu => by
          rw [Finset.mem_singleton] at hu; exact (mem_erase.mp hx).1 hu),
        hcard3, Finset.card_singleton, G.card_neighborFinset_eq_degree] at hle_z
    omega
  obtain ⟨x, hxi, hxu_ne, hxgood⟩ := hex
  have hux : G.Adj u x := hu_all x hxi hxu_ne
  rcases hxgood with hxs1 | hxs2
  · let D : Finset V := insert s2 (insert d (insert s1 (insert x (insert u ({z} : Finset V)))))
    have hD_card : D.card ≤ 6 := by
      dsimp only [D]
      have c1 := card_insert_le s2 (insert d (insert s1 (insert x (insert u ({z} : Finset V)))))
      have c2 := card_insert_le d (insert s1 (insert x (insert u ({z} : Finset V))))
      have c3 := card_insert_le s1 (insert x (insert u ({z} : Finset V)))
      have c4 := card_insert_le x (insert u ({z} : Finset V))
      have c5 := card_insert_le u ({z} : Finset V)
      rw [card_singleton] at c5; omega
    have hD_conn : IsConnectedSet G D := by
      have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
      have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzu.symm
      have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self u ({z} : Finset V)) hux.symm
      have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self x (insert u ({z} : Finset V))) hxs1.symm
      have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self s1 (insert x (insert u ({z} : Finset V)))) hd1
      exact isConnectedSet_insert_of_adj G h4 (mem_insert_self d (insert s1 (insert x (insert u ({z} : Finset V))))) hd2.symm
    have hD_dom : IsDomSet G D := by
      intro v
      by_cases hvz : v = z
      · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
      · by_cases hvu : v = u
        · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u (G.neighborFinset u)⟩
        · by_cases hvx : v = x
          · exact ⟨x, by simp [D], by rw [hvx]; exact mem_insert_self x (G.neighborFinset x)⟩
          · by_cases hvd : v = d
            · exact ⟨d, by simp [D], by rw [hvd]; exact mem_insert_self d (G.neighborFinset d)⟩
            · by_cases hv1 : v = s1
              · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
              · by_cases hv2 : v = s2
                · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
                · have hvS : v ∉ S := by
                    intro h
                    rw [hS_eq] at h
                    rcases Finset.mem_insert.mp h with rfl | hx2
                    · exact hv1 rfl
                    · exact hv2 (Finset.mem_singleton.mp hx2)
                  have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                  let t : Fin 3 := f ⟨v, hvn⟩
                  have hvt : v ∈ fib t := by
                    dsimp only [fib, delZ_s4_cutFiber]
                    refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                  rcases hdom3 t v hvt with hvs1 | hvs2 | hvz'
                  · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                  · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                  · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
    exact hcds D (by omega) hD_conn hD_dom
  · let D : Finset V := insert s1 (insert d (insert s2 (insert x (insert u ({z} : Finset V)))))
    have hD_card : D.card ≤ 6 := by
      dsimp only [D]
      have c1 := card_insert_le s1 (insert d (insert s2 (insert x (insert u ({z} : Finset V)))))
      have c2 := card_insert_le d (insert s2 (insert x (insert u ({z} : Finset V))))
      have c3 := card_insert_le s2 (insert x (insert u ({z} : Finset V)))
      have c4 := card_insert_le x (insert u ({z} : Finset V))
      have c5 := card_insert_le u ({z} : Finset V)
      rw [card_singleton] at c5; omega
    have hD_conn : IsConnectedSet G D := by
      have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
      have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzu.symm
      have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self u ({z} : Finset V)) hux.symm
      have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self x (insert u ({z} : Finset V))) hxs2.symm
      have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self s2 (insert x (insert u ({z} : Finset V)))) hd2
      exact isConnectedSet_insert_of_adj G h4 (mem_insert_self d (insert s2 (insert x (insert u ({z} : Finset V))))) hd1.symm
    have hD_dom : IsDomSet G D := by
      intro v
      by_cases hvz : v = z
      · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
      · by_cases hvu : v = u
        · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u (G.neighborFinset u)⟩
        · by_cases hvx : v = x
          · exact ⟨x, by simp [D], by rw [hvx]; exact mem_insert_self x (G.neighborFinset x)⟩
          · by_cases hvd : v = d
            · exact ⟨d, by simp [D], by rw [hvd]; exact mem_insert_self d (G.neighborFinset d)⟩
            · by_cases hv2 : v = s2
              · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
              · by_cases hv1 : v = s1
                · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
                · have hvS : v ∉ S := by
                    intro h
                    rw [hS_eq] at h
                    rcases Finset.mem_insert.mp h with rfl | hx2
                    · exact hv1 rfl
                    · exact hv2 (Finset.mem_singleton.mp hx2)
                  have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                  let t : Fin 3 := f ⟨v, hvn⟩
                  have hvt : v ∈ fib t := by
                    dsimp only [fib, delZ_s4_cutFiber]
                    refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                  rcases hdom3 t v hvt with hvs1 | hvs2 | hvz'
                  · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                  · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                  · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
    exact hcds D (by omega) hD_conn hD_dom

end WOWII190
