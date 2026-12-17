import WOWII190.R38_S5_fix1
import WOWII190.R38_S5_allbad7
import WOWII190.R38_S5_nobig2

import WOWII190.R38_S5_nosz

/-!
# `R38_S5_k5_of_d7_d6b.lean` — `delZ_k5_s5_14to17` with the `¬hzw_ex` socket discharged

This is `R38_S5_fix1.lean`'s `delZ_k5_s5_14to17_of_sockets` with the call
`exact sock_nosz ...` replaced by the *proved* `S5_k5_sock_nosz_proved`
(`R38_S5_nosz.lean`, 0 sorry). Remaining hypotheses: the two mathematical sockets
`sock_d7` (work 4230) and `sock_d6b` (work 5225), plus `sock_nobig` (the `¬hex_big`
branch, still open; see STATUS_S5_FIX2.md).
-/

set_option maxHeartbeats 1000000

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Local copies of `R38_S5_fix1` private helpers -/

private lemma isConnectedSet_pair_s5 (G : SimpleGraph V) {a b : V} (hab : G.Adj a b) :
    IsConnectedSet G ({a, b} : Finset V) :=
  isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b) (mem_singleton_self b) hab


private lemma isConnectedSet_to_induce_s5 (G : SimpleGraph V) {D : Finset V}
    (hD : IsConnectedSet G D) : (G.induce (D : Set V)).Connected := by
  obtain ⟨⟨r, hr⟩, hreach⟩ := hD
  haveI : Nonempty (D : Set V) := ⟨⟨r, hr⟩⟩
  refine SimpleGraph.Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_
  obtain ⟨w, hw⟩ := hreach x hx y hy
  clear hreach hr r
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hadj p ih =>
    have hb : b ∈ D := hw b (by simp)
    have hrest : ∀ u ∈ p.support, u ∈ D := fun u hu => hw u (by simp [hu])
    exact (SimpleGraph.Adj.reachable (show (G.induce (D : Set V)).Adj ⟨a, hx⟩ ⟨b, hb⟩ from hadj)).trans
      (ih hb hy hrest)


private lemma reachIn_of_induce {G : SimpleGraph V} {D : Finset V}
    (hD : (G.induce (D : Set V)).Connected) {x y : V} (hx : x ∈ D) (hy : y ∈ D) :
    ReachIn G D x y := by
  obtain ⟨w⟩ := hD ⟨x, hx⟩ ⟨y, hy⟩
  let f : G.induce (D : Set V) →g G := ⟨fun v => v.1, fun h => h⟩
  refine ⟨w.map f, ?_⟩
  intro u hu
  rw [SimpleGraph.Walk.support_map] at hu
  simp only [List.mem_map] at hu
  rcases hu with ⟨v, hv, rfl⟩
  exact v.2


private lemma exists_edge_leaving_k1 (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected)
    (A : Finset V) (hAne : A.Nonempty) (hBne : (Finset.univ \ A).Nonempty) :
    ∃ a ∈ A, ∃ b ∉ A, G.Adj a b := by
  obtain ⟨a₀, ha₀⟩ := hAne; obtain ⟨b₀, hb₀⟩ := hBne
  obtain ⟨p⟩ := hConn a₀ b₀
  have hwalk : ∀ {x y : V} (q : G.Walk x y), x ∈ A → y ∉ A → ∃ a ∈ A, ∃ b ∉ A, G.Adj a b := by
    intro x y q
    induction q with
    | nil => intro hx hnx; exact absurd hx hnx
    | @cons x w y hadj rest ih =>
      intro hx hny
      by_cases hw : w ∈ A
      · exact ih hw hny
      · exact ⟨x, hx, w, hw, hadj⟩
  exact hwalk p ha₀ (mem_sdiff.mp hb₀).2


private def k5_fib (z : V) (S : Finset V) (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6) (i : Fin 6) : Finset V :=
  Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)


private lemma hex_D5_s5_witness (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) (w₁ s₀ v_z v' : V)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6)
    (i_big : Fin 6)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hw₁_S : ∀ s ∈ S, G.Adj w₁ s)
    (hs₀S : s₀ ∈ S)
    (hvzs₀ : G.Adj v_z s₀)
    (hzv_z : G.Adj z v_z)
    (hv_zF : v_z ∈ k5_fib z S f i_big)
    (hv'F : v' ∈ k5_fib z S f i_big)
    (hv'er : v' ∈ (k5_fib z S f i_big).erase v_z)
    (hnv'_vz : ¬ G.Adj v_z v')
    (hfib_le : (k5_fib z S f i_big).card ≤ 6) :
    ∃ D : Finset V, D.card ≤ 5 ∧ (G.induce (D : Set V)).Connected ∧ w₁ ∈ D ∧
      (z ∈ D ∨ G.Adj v_z z) ∧ (∃ s ∈ S, s ∈ D) ∧ v_z ∈ D ∧ v' ∈ D := by
  let fib : Fin 6 → Finset V := k5_fib z S f
  have hv_zF' : v_z ∈ fib i_big := by simpa [fib] using hv_zF
  have hv'F' : v' ∈ fib i_big := by simpa [fib] using hv'F
  have hv'er' : v' ∈ (fib i_big).erase v_z := by simpa [fib] using hv'er
  have hfib_le' : (fib i_big).card ≤ 6 := by simpa [fib] using hfib_le
  by_cases hv'S : (G.neighborFinset v' ∩ S).Nonempty
  · obtain ⟨s₁, hs₁⟩ := hv'S
    have hs₁S := (mem_inter.mp hs₁).2
    have hv's₁ := (G.mem_neighborFinset v' s₁).mp (mem_inter.mp hs₁).1
    refine ⟨{w₁, s₀, s₁, v', v_z}, ?_, ?_, mem_insert_self _ _, Or.inr hzv_z.symm,
      ⟨s₀, hs₀S, mem_insert_of_mem (mem_insert_self _ _)⟩,
      mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))),
      mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))⟩
    · have := card_insert_le w₁ {s₀, s₁, v', v_z}; have := card_insert_le s₀ {s₁, v', v_z}
      have := card_insert_le s₁ {v', v_z}; have := card_insert_le v' ({v_z} : Finset V); rw [card_singleton] at *; omega
    · have h1 : (G.induce (({s₁, w₁, s₀} : Finset V) : Set V)).Connected :=
        connected_insert_of_adj G ({w₁, s₀} : Finset V)
          (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G (hw₁_S s₀ hs₀S)))
          s₁ w₁ (mem_insert_self w₁ ({s₀} : Finset V)) (hw₁_S s₁ hs₁S)
      have h2 : (G.induce (({s₁, w₁, s₀, v'} : Finset V) : Set V)).Connected := by
        have h2' := connected_insert_of_adj G ({s₁, w₁, s₀} : Finset V) h1 v' s₁
          (mem_insert_self s₁ ({w₁, s₀} : Finset V)) hv's₁.symm
        have heq2 : ({v', s₁, w₁, s₀} : Finset V) = ({s₁, w₁, s₀, v'} : Finset V) := by
          ext x; simp; tauto
        rw [← heq2]; exact h2'
      have heq : ({w₁, s₀, s₁, v', v_z} : Finset V) = insert v_z ({s₁, w₁, s₀, v'} : Finset V) := by
        ext x; simp; tauto
      rw [heq]
      exact connected_insert_of_adj G ({s₁, w₁, s₀, v'} : Finset V) h2 v_z s₀
        (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) hvzs₀.symm
  · have hv'z : G.Adj z v' := by
      by_contra hnz
      obtain ⟨⟨hv'z', hv'nS⟩, hfv'⟩ := (mem_filter.mp hv'F').2
      have hsub : G.neighborFinset v' ⊆ ((fib i_big).erase v_z).erase v' := fun x hx => by
        have hvx := (G.mem_neighborFinset v' x).mp hx
        by_cases hxz : x = z; exact absurd (hxz ▸ hvx.symm) hnz
        by_cases hxS : x ∈ S; exact absurd (mem_inter.mpr ⟨hx, hxS⟩) (fun h => hv'S ⟨x, h⟩)
        have hxvz : x ≠ v_z := fun h => hnv'_vz (h ▸ hvx).symm
        exact mem_erase.mpr ⟨hvx.ne.symm, mem_erase.mpr ⟨hxvz,
          mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨v', hv'z', hv'nS⟩ ⟨x, hxz, hxS⟩ hvx).symm.trans hfv'⟩⟩⟩
      have h1 := card_le_card hsub; rw [card_erase_of_mem (mem_erase.mpr ⟨(mem_erase.mp hv'er').1, hv'F'⟩), card_erase_of_mem hv_zF'] at h1
      have hdeg := hrest v' hv'z'; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
    refine ⟨{w₁, s₀, v_z, z, v'}, ?_, ?_, mem_insert_self _ _, Or.inl (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))),
      ⟨s₀, hs₀S, mem_insert_of_mem (mem_insert_self _ _)⟩,
      mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)),
      mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))⟩
    · have := card_insert_le w₁ {s₀, v_z, z, v'}; have := card_insert_le s₀ {v_z, z, v'}
      have := card_insert_le v_z {z, v'}; have := card_insert_le z ({v'} : Finset V); rw [card_singleton] at *; omega
    · have h1 : (G.induce (({v_z, w₁, s₀} : Finset V) : Set V)).Connected :=
        connected_insert_of_adj G ({w₁, s₀} : Finset V)
          (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G (hw₁_S s₀ hs₀S)))
          v_z s₀ (mem_insert_of_mem (mem_singleton_self _)) hvzs₀.symm
      have h2 : (G.induce (({v_z, w₁, s₀, z} : Finset V) : Set V)).Connected := by
        have h2' := connected_insert_of_adj G ({v_z, w₁, s₀} : Finset V) h1 z v_z
          (mem_insert_self v_z ({w₁, s₀} : Finset V)) hzv_z.symm
        have heq2 : ({z, v_z, w₁, s₀} : Finset V) = ({v_z, w₁, s₀, z} : Finset V) := by
          ext x; simp; tauto
        rw [← heq2]; exact h2'
      have heq : ({w₁, s₀, v_z, z, v'} : Finset V) = insert v' ({v_z, w₁, s₀, z} : Finset V) := by
        ext x; simp; tauto
      rw [heq]
      exact connected_insert_of_adj G ({v_z, w₁, s₀, z} : Finset V) h2 v' z
        (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))) hv'z


theorem delZ_k5_s5_14to17_of_d7_d6b_allbad6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ : ℕ} (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7)
    (hn : Fintype.card V = 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (sock_d7 : S5_k5_sock_d7 G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno)
    (sock_d6b : S5_k5_sock_d6b G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno)
    (sock_nobig : S5_k5_sock_nobig_allbad6 G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno) :
    False := by
  classical
  let fib : Fin 6 → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 6)) fib := fun i _ j _ hij =>
    Finset.disjoint_left.mpr fun w h1 h2 => by
      obtain ⟨_, e1⟩ := (mem_filter.mp h1).2; obtain ⟨_, e2⟩ := (mem_filter.mp h2).2
      exact hij (e1.symm.trans e2)
  have hunion_eq : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
    ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hwz : w = z; exact Or.inr (Or.inl hwz)
    by_cases hwS : w ∈ S; exact Or.inr (Or.inr hwS)
    exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
  have hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S) := Finset.disjoint_left.mpr fun w hw1 hw2 => by
    obtain ⟨_, _, hw1⟩ := mem_biUnion.mp hw1
    obtain ⟨⟨hwz, hwS⟩, _⟩ := (mem_filter.mp hw1).2
    rcases mem_insert.mp hw2 with rfl | hwS'; exact hwz rfl; exact hwS hwS'
  have hsum_fib : ∑ i : Fin 6, (fib i).card = 4 + Δ := by
    have h := congrArg Finset.card hunion_eq
    rw [card_union_of_disjoint hdisj_zS, card_biUnion hfib_disj, card_insert_of_notMem hzS, card_univ] at h; omega
  have hpart : ∀ v : V, v = z ∨ v ∈ S ∨ ∃ i : Fin 6, v ∈ fib i := fun v => by
    by_cases hvz : v = z; exact Or.inl hvz
    by_cases hvS : v ∈ S; exact Or.inr (Or.inl hvS)
    exact Or.inr (Or.inr ⟨f ⟨v, hvz, hvS⟩, mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩⟩)
  have hfib_pos : ∀ i : Fin 6, 1 ≤ (fib i).card := fun i => by
    obtain ⟨⟨w, hwz, hwS⟩, hfw⟩ := hf i
    exact card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, hfw⟩⟩
  have hdegS_lb : ∀ i : Fin 6, ∀ v ∈ fib i,
      5 - (fib i).card ≤ (G.neighborFinset v ∩ S).card ∧
      (¬ G.Adj z v → 6 - (fib i).card ≤ (G.neighborFinset v ∩ S).card) := fun i v hv => by
    obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hv).2
    have hfi : 1 ≤ (fib i).card := hfib_pos i
    have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hdeg_card : (G.neighborFinset v).card = G.degree v := G.card_neighborFinset_eq_degree v
    have hsub1 : G.neighborFinset v ⊆ insert z ((fib i).erase v) ∪ (G.neighborFinset v ∩ S) := fun x hx => by
      have hadj := (G.mem_neighborFinset v x).mp hx
      by_cases hxz : x = z; exact mem_union_left _ (hxz ▸ mem_insert_self _ _)
      by_cases hxS : x ∈ S; exact mem_union_right _ (mem_inter.mpr ⟨hx, hxS⟩)
      exact mem_union_left _ (mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
        (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩⟩))
    have h1 : G.degree v ≤ (fib i).card + (G.neighborFinset v ∩ S).card := by
      rw [← G.card_neighborFinset_eq_degree]
      have hc := card_le_card hsub1
      have hcu := card_union_le (insert z ((fib i).erase v)) (G.neighborFinset v ∩ S)
      have hci := card_insert_le z ((fib i).erase v)
      rw [card_erase_of_mem hv] at hci
      omega
    refine ⟨by omega, fun hnz => ?_⟩
    have hsub2 : G.neighborFinset v ⊆ (fib i).erase v ∪ (G.neighborFinset v ∩ S) := fun x hx => by
      have hadj := (G.mem_neighborFinset v x).mp hx
      by_cases hxz : x = z; exact absurd (hxz ▸ hadj.symm) hnz
      by_cases hxS : x ∈ S; exact mem_union_right _ (mem_inter.mpr ⟨hx, hxS⟩)
      exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
        (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩⟩)
    have h2 : G.degree v ≤ (fib i).card - 1 + (G.neighborFinset v ∩ S).card := by
      rw [← G.card_neighborFinset_eq_degree]
      have hc := card_le_card hsub2
      have hcu := card_union_le ((fib i).erase v) (G.neighborFinset v ∩ S)
      rw [card_erase_of_mem hv] at hcu
      omega
    omega
  have hfull_of_S5 : ∀ v : V, (G.neighborFinset v ∩ S).card = 5 → ∀ s ∈ S, G.Adj v s := fun v h5 s hs => by
    have heq : G.neighborFinset v ∩ S = S := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact (G.mem_neighborFinset v s).mp (mem_inter.mp (heq ▸ hs)).1
  have hS_sub_cov : ∀ (S' : Finset V), S' ⊆ S → ∀ v : V, 6 ≤ S'.card + (G.neighborFinset v ∩ S).card →
      ∃ s ∈ S', G.Adj s v := fun S' hS' v hge => by
    by_contra hno'
    have hsub : G.neighborFinset v ∩ S ⊆ S \ S' := fun s hs =>
      mem_sdiff.mpr ⟨(mem_inter.mp hs).2, fun h => hno' ⟨s, h, ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm⟩⟩
    have hS'le : S'.card ≤ S.card := card_le_card hS'
    have h1 := card_le_card hsub; rw [card_sdiff_of_subset hS'] at h1; omega
  have hex_i1 : ∃ i₁ : Fin 6, (fib i₁).card = 1 := by
    by_contra hno1; push Not at hno1
    have hge12 : 12 ≤ ∑ i : Fin 6, (fib i).card := by
      calc 12 = ∑ _i : Fin 6, 2 := by rw [sum_const, card_univ, Fintype.card_fin]; norm_num
        _ ≤ _ := sum_le_sum fun i _ => by have := hfib_pos i; have := hno1 i; omega
    omega
  by_cases hex_big : ∃ i_big : Fin 6, 5 ≤ (fib i_big).card
  · obtain ⟨i_big, hfib_big⟩ := hex_big
    have hΔ67 : 6 ≤ Δ := by
      have hsp := add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i_big)
      have hge5 : 5 ≤ ∑ j ∈ Finset.univ.erase i_big, (fib j).card := by
        calc 5 = ∑ _j ∈ Finset.univ.erase i_big, 1 := by
              rw [sum_const, card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin]; norm_num
          _ ≤ _ := sum_le_sum fun j _ => hfib_pos j
      omega
    let S1 := (Finset.univ.erase i_big).filter (fun j => (fib j).card = 1)
    have hS1_ge4 : 4 ≤ S1.card := by
      by_contra hle3
      have hc : ((Finset.univ.erase i_big) \ S1).card ≥ 2 := by
        rw [card_sdiff, inter_eq_left.mpr (by simpa [S1] using filter_subset (fun j => (fib j).card = 1) (Finset.univ.erase i_big)), card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin]
        omega
      have hsp := add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i_big)
      have hsp' : (∑ j ∈ Finset.univ.erase i_big, (fib j).card) =
          (∑ j ∈ (Finset.univ.erase i_big) \ S1, (fib j).card) + (∑ j ∈ S1, (fib j).card) := by
        simpa [S1] using (sum_sdiff (filter_subset (fun j => (fib j).card = 1) (Finset.univ.erase i_big)) (f := fun j => (fib j).card)).symm
      have h1 : S1.card ≤ ∑ j ∈ S1, (fib j).card := by
        calc S1.card = ∑ _j ∈ S1, 1 := by rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ _ := sum_le_sum fun j _ => hfib_pos j
      have h2 : 2 * ((Finset.univ.erase i_big) \ S1).card ≤ ∑ j ∈ (Finset.univ.erase i_big) \ S1, (fib j).card := by
        calc 2 * ((Finset.univ.erase i_big) \ S1).card = ∑ _j ∈ (Finset.univ.erase i_big) \ S1, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ _ := sum_le_sum fun j hj => by
              have hne : (fib j).card ≠ 1 := fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1, h⟩)
              have := hfib_pos j; omega
      have hpartition : S1.card + ((Finset.univ.erase i_big) \ S1).card = 5 := by
        rw [card_sdiff, inter_eq_left.mpr (by simpa [S1] using filter_subset (fun j => (fib j).card = 1) (Finset.univ.erase i_big)), card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin]
        omega
      omega
    have hoth_le2 : ∀ j ≠ i_big, (fib j).card ≤ 2 := fun j hj => by
      have hj_er : j ∈ Finset.univ.erase i_big := mem_erase.mpr ⟨hj, mem_univ j⟩
      have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i_big)
      have hsp2 := add_sum_erase (Finset.univ.erase i_big) (fun t => (fib t).card) hj_er
      have hge4 : 4 ≤ ∑ t ∈ (Finset.univ.erase i_big).erase j, (fib t).card := by
        calc 4 = ∑ _t ∈ (Finset.univ.erase i_big).erase j, 1 := by
              rw [sum_const, card_erase_of_mem hj_er, card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin]; norm_num
          _ ≤ _ := sum_le_sum fun t _ => hfib_pos t
      omega
    by_cases hex_2 : ∃ j₂ : Fin 6, j₂ ≠ i_big ∧ (fib j₂).card = 2
    · obtain ⟨j₂, hj₂_ne, hj₂_2⟩ := hex_2
      have hΔ7_eq : Δ = 7 := by
        have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i_big)
        have hj₂_er : j₂ ∈ Finset.univ.erase i_big := mem_erase.mpr ⟨hj₂_ne, mem_univ _⟩
        have hsp2 := add_sum_erase (Finset.univ.erase i_big) (fun t => (fib t).card) hj₂_er
        have hge4 : 4 ≤ ∑ t ∈ (Finset.univ.erase i_big).erase j₂, (fib t).card := by
          calc 4 = ∑ _t ∈ (Finset.univ.erase i_big).erase j₂, 1 := by
                rw [sum_const, card_erase_of_mem hj₂_er, card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin]; norm_num
            _ ≤ _ := sum_le_sum fun t _ => hfib_pos t
        omega
      have hfib5 : (fib i_big).card = 5 := by
        have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i_big)
        have hj₂_er : j₂ ∈ Finset.univ.erase i_big := mem_erase.mpr ⟨hj₂_ne, mem_univ _⟩
        have hsp2 := add_sum_erase (Finset.univ.erase i_big) (fun t => (fib t).card) hj₂_er
        have hge4 : 4 ≤ ∑ t ∈ (Finset.univ.erase i_big).erase j₂, (fib t).card := by
          calc 4 = ∑ _t ∈ (Finset.univ.erase i_big).erase j₂, 1 := by
                rw [sum_const, card_erase_of_mem hj₂_er, card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin]; norm_num
            _ ≤ _ := sum_le_sum fun t _ => hfib_pos t
        omega
      have hsing_S : ∀ j ∈ S1, ∀ w ∈ fib j, ∀ s ∈ S, G.Adj w s := fun j hj w hw s hs => by
        obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hw).2
        have hj1 : (fib j).card = 1 := (mem_filter.mp hj).2
        have hfib_j_eq : fib j = {w} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr hw) (by rw [hj1, card_singleton])).symm
        have hNw_sub : G.neighborFinset w ⊆ insert z S := fun x hx => by
          have hadj := (G.mem_neighborFinset w x).mp hx
          by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
          by_cases hxS : x ∈ S; exact mem_insert_of_mem hxS
          exfalso
          have hxi : x ∈ fib j := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
            (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩
          rw [hfib_j_eq, mem_singleton] at hxi
          exact hadj.ne hxi.symm
        by_cases hwz_adj : G.Adj z w
        · have hNw_eq : G.neighborFinset w = insert z (G.neighborFinset w ∩ S) := by
            apply Finset.Subset.antisymm
            · intro x hx
              rcases mem_insert.mp (hNw_sub hx) with rfl | hxS
              · exact mem_insert_self _ _
              · exact mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩)
            · intro x hx
              rcases mem_insert.mp hx with hxz | hxint
              · rw [hxz]
                exact (G.mem_neighborFinset w z).mpr hwz_adj.symm
              · exact (mem_inter.mp hxint).1
          have hz_nint : z ∉ G.neighborFinset w ∩ S := fun h => hzS (mem_inter.mp h).2
          have hcard_int : (G.neighborFinset w ∩ S).card = G.degree w - 1 := by
            have hc := congrArg Finset.card hNw_eq
            rw [card_insert_of_notMem hz_nint, G.card_neighborFinset_eq_degree] at hc
            omega
          have hdegw : 5 ≤ G.degree w := hrest w hwz
          have hS_int_bounds : 4 ≤ (G.neighborFinset w ∩ S).card ∧ (G.neighborFinset w ∩ S).card ≤ 5 := by
            constructor
            · rw [hcard_int]; omega
            · exact (card_le_card (inter_subset_right : G.neighborFinset w ∩ S ⊆ S)).trans (by omega)
          have hwS_full : (G.neighborFinset w ∩ S).card = 5 := by
            by_contra hne5
            have hS_int4 : (G.neighborFinset w ∩ S).card = 4 := by omega
            have hsdiff : 0 < (S \ (G.neighborFinset w ∩ S)).card := by
              rw [card_sdiff_of_subset (inter_subset_right : G.neighborFinset w ∩ S ⊆ S), hS_int4, hScard]; omega
            obtain ⟨s_star, hs_star⟩ := card_pos.mp hsdiff
            have hs_starS : s_star ∈ S := (mem_sdiff.mp hs_star).1
            have hs_star_nw : s_star ∉ G.neighborFinset w := fun h =>
              (mem_sdiff.mp hs_star).2 (mem_inter.mpr ⟨h, hs_starS⟩)
            let U : Finset V := S.erase s_star
            have hU_card : U.card = 4 := by rw [card_erase_of_mem hs_starS, hScard]
            have hNw_int_eq : G.neighborFinset w ∩ S = U := by
              have hsub : G.neighborFinset w ∩ S ⊆ U := fun x hx =>
                mem_erase.mpr ⟨fun h => hs_star_nw (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
              exact eq_of_subset_of_card_le hsub (by rw [hS_int4, hU_card])
            have hNw_eq2 : G.neighborFinset w = insert z U := by rw [hNw_eq, hNw_int_eq]
            have hwU : ∀ u ∈ U, G.Adj w u := fun u hu =>
              (G.mem_neighborFinset w u).mp (hNw_eq2.symm ▸ mem_insert_of_mem hu)
            have hwz_adj' : G.Adj w z := hwz_adj.symm
            have hS_fib_disj : Disjoint S (fib i_big) := Finset.disjoint_left.mpr fun x hxS hxF =>
              (Finset.disjoint_left.mp hdisj_zS) (mem_biUnion.mpr ⟨i_big, mem_univ i_big, hxF⟩) (mem_insert_of_mem hxS)
            have hfib_hit_zs : ∀ {u : V}, (∃ i : Fin 6, u ∈ fib i) → G.Adj z u ∨ ∃ s ∈ S, G.Adj u s := by
              intro u ⟨i, hui⟩
              by_cases huz : G.Adj z u
              · exact Or.inl huz
              · have hb := (hdegS_lb i u hui).2 huz
                have hle5 : (fib i).card ≤ 5 := by
                  by_cases hii : i = i_big; rw [hii, hfib5]
                  exact le_trans (hoth_le2 i hii) (by omega)
                have hpos : 0 < (G.neighborFinset u ∩ S).card := by omega
                obtain ⟨s, hs⟩ := card_pos.mp hpos
                exact Or.inr ⟨s, (mem_inter.mp hs).2, (G.mem_neighborFinset u s).mp (mem_inter.mp hs).1⟩
            have close_cds : ∀ D : Finset V, D.Nonempty → D.card ≤ 7 → (G.induce (D : Set V)).Connected →
                (∀ v, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) → False := fun D hDne hDc hDconn hDdom => by
              let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
              have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
                have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
                have hvno := (mem_filter.mp hv).2
                rcases hDdom v with hvD | ⟨d, hdD, hdv⟩
                · exact hvnotD hvD
                · exact hvno d hdD hdv
              have habs := cds_absorption G hConn D hDne hDconn
              have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
              have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
              push_cast at h10r
              have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
              linarith
            let A : Finset V := insert z (insert w U)
            have hzA : z ∈ A := by dsimp only [A]; exact mem_insert_self _ _
            have hwA : w ∈ A := by dsimp only [A]; exact mem_insert_of_mem (mem_insert_self _ _)
            have hU_sub_A : U ⊆ A := by dsimp only [A]; intro u hu; exact mem_insert_of_mem (mem_insert_of_mem hu)
            have hA_card_le6 : A.card ≤ 6 := by
              dsimp only [A]
              have h1 := card_insert_le z (insert w U)
              have h2 := card_insert_le w U
              have hU_le4 : U.card ≤ 4 := by rw [hU_card]
              omega
            have hA_conn : (G.induce (A : Set V)).Connected := by
              dsimp only [A]
              exact connected_insert_of_adj G (insert w U) (connected_insert_star G w U hwU) z w
                (mem_insert_self w U) hwz_adj'
            by_cases hstar_A : ∃ a ∈ A, G.Adj s_star a
            · obtain ⟨a, haA, hsa⟩ := hstar_A
              let D : Finset V := insert s_star A
              have hD_card7 : D.card ≤ 7 := by
                dsimp only [D]
                have h1 := card_insert_le s_star A
                omega
              have hD_conn : (G.induce (D : Set V)).Connected := by
                dsimp only [D]
                exact connected_insert_of_adj G A hA_conn s_star a haA hsa.symm
              have hs_starD : s_star ∈ D := by dsimp only [D]; exact mem_insert_self _ _
              have hS_sub_D : S ⊆ D := fun v hv => by
                by_cases hvs : v = s_star
                · exact hvs ▸ hs_starD
                · dsimp only [D]
                  exact mem_insert_of_mem (hU_sub_A (mem_erase.mpr ⟨hvs, hv⟩))
              have hzD : z ∈ D := by dsimp only [D]; exact mem_insert_of_mem hzA
              have hDdom : ∀ v, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := fun v => by
                rcases hpart v with rfl | hvS | ⟨i, hvi⟩
                · exact Or.inl hzD
                · exact Or.inl (hS_sub_D hvS)
                · rcases hfib_hit_zs ⟨i, hvi⟩ with hzv | ⟨s, hsS, hvs⟩
                  · exact Or.inr ⟨z, hzD, hzv⟩
                  · exact Or.inr ⟨s, hS_sub_D hsS, hvs.symm⟩
              exact close_cds D ⟨s_star, hs_starD⟩ hD_card7 hD_conn hDdom
            · push_neg at hstar_A
              have hs_star_nz : ¬ G.Adj s_star z := hstar_A z hzA
              have hs_star_nw : ¬ G.Adj s_star w := hstar_A w hwA
              have hs_star_nU : ∀ u ∈ U, ¬ G.Adj s_star u := fun u hu => hstar_A u (hU_sub_A hu)
              by_cases hstar_all_fib : ∀ x, G.Adj s_star x → x ∈ fib i_big
              · have hs_star_ne_z : s_star ≠ z := fun h => hzS (h ▸ hs_starS)
                have hdeg_sstar := hrest s_star hs_star_ne_z
                rw [← G.card_neighborFinset_eq_degree] at hdeg_sstar
                have hN_sstar_sub : G.neighborFinset s_star ⊆ fib i_big := fun x hx =>
                  hstar_all_fib x ((G.mem_neighborFinset s_star x).mp hx)
                have hN_sstar_eq : G.neighborFinset s_star = fib i_big :=
                  eq_of_subset_of_card_le hN_sstar_sub (by rw [hfib5]; omega)
                have hstar_all_big : ∀ u ∈ fib i_big, G.Adj s_star u := fun u hu =>
                  (G.mem_neighborFinset s_star u).mp (hN_sstar_eq ▸ hu)
                by_cases hex_uA : ∃ u ∈ fib i_big, G.Adj z u ∨ ∃ s' ∈ U, G.Adj u s'
                · obtain ⟨u, huF, hz_or_U⟩ := hex_uA
                  let D : Finset V := insert u A
                  have hD_card7 : D.card ≤ 7 := by dsimp only [D]; have h1 := card_insert_le u A; omega
                  have hD_conn : (G.induce (D : Set V)).Connected := by
                    dsimp only [D]
                    rcases hz_or_U with hzu | ⟨s', hs'U, hus'⟩
                    · exact connected_insert_of_adj G A hA_conn u z hzA hzu
                    · exact connected_insert_of_adj G A hA_conn u s' (hU_sub_A hs'U) hus'.symm
                  have huD : u ∈ D := by dsimp only [D]; exact mem_insert_self _ _
                  have hzD : z ∈ D := by dsimp only [D]; exact mem_insert_of_mem hzA
                  have hDdom : ∀ v, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := fun v => by
                    rcases hpart v with rfl | hvS | ⟨i, hvi⟩
                    · exact Or.inl hzD
                    · by_cases hvs : v = s_star
                      · exact Or.inr ⟨u, huD, ((hvs ▸ hstar_all_big u huF)).symm⟩
                      · exact Or.inl (by dsimp only [D]; exact mem_insert_of_mem (hU_sub_A (mem_erase.mpr ⟨hvs, hvS⟩)))
                    · obtain ⟨⟨hvz_ne, hvS_ne⟩, hfv_ne⟩ := (mem_filter.mp hvi).2
                      by_cases hii : i = i_big
                      · have hvi_big : v ∈ fib i_big := hii ▸ hvi
                        by_cases hvu : v = u
                        · exact Or.inl (hvu ▸ huD)
                        · by_cases hvz : G.Adj z v
                          · exact Or.inr ⟨z, hzD, hvz⟩
                          · have hb := (hdegS_lb i_big v hvi_big).2 hvz
                            by_cases hvU : ∃ s' ∈ U, G.Adj v s'
                            · obtain ⟨s', hs'U, hvs'⟩ := hvU
                              exact Or.inr ⟨s', by dsimp only [D]; exact mem_insert_of_mem (hU_sub_A hs'U), hvs'.symm⟩
                            · have hv_sstar_only : G.neighborFinset v ∩ S = {s_star} := by
                                have hsub : G.neighborFinset v ∩ S ⊆ {s_star} := fun s hs => by
                                  have hsS := (mem_inter.mp hs).2
                                  by_cases hss : s = s_star; exact hss ▸ mem_singleton_self _
                                  exact False.elim (hvU ⟨s, mem_erase.mpr ⟨hss, hsS⟩, (G.mem_neighborFinset v s).mp (mem_inter.mp hs).1⟩)
                                have hpos : 0 < (G.neighborFinset v ∩ S).card := by omega
                                exact eq_of_subset_of_card_le hsub (by
                                  have hc := card_le_card hsub; rw [card_singleton] at hc
                                  rw [card_singleton]; omega)
                              have hsub : G.neighborFinset v ⊆ (fib i_big).erase v ∪ {s_star} := fun x hx => by
                                have hvx := (G.mem_neighborFinset v x).mp hx
                                rcases hpart x with rfl | hxS | ⟨jx, hxjx⟩
                                · exact False.elim (hvz hvx.symm)
                                · have hxN : x ∈ G.neighborFinset v ∩ S := mem_inter.mpr ⟨hx, hxS⟩
                                  rw [hv_sstar_only] at hxN
                                  exact mem_union_right _ hxN
                                · by_cases hjx : jx = i_big
                                  · exact mem_union_left _ (mem_erase.mpr ⟨hvx.ne.symm, hjx ▸ hxjx⟩)
                                  · exfalso
                                    obtain ⟨⟨hvz2, hvS2⟩, hfv2⟩ := (mem_filter.mp hvi_big).2
                                    obtain ⟨⟨hxz, hxS2⟩, hfx⟩ := (mem_filter.mp hxjx).2
                                    exact hjx (hfx.symm.trans ((hno ⟨v, hvz2, hvS2⟩ ⟨x, hxz, hxS2⟩ hvx).symm.trans hfv2))
                              have hle : ((fib i_big).erase v ∪ {s_star}).card ≤ (G.neighborFinset v).card := by
                                have h1 := card_union_le ((fib i_big).erase v) ({s_star} : Finset V)
                                rw [card_erase_of_mem hvi_big, hfib5, card_singleton] at h1
                                have hdeg := hrest v hvz_ne
                                rw [← G.card_neighborFinset_eq_degree] at hdeg
                                omega
                              have heq := eq_of_subset_of_card_le hsub hle
                              have hu_er : u ∈ (fib i_big).erase v := mem_erase.mpr ⟨fun h => hvu h.symm, huF⟩
                              have huN : u ∈ G.neighborFinset v := heq ▸ mem_union_left _ hu_er
                              exact Or.inr ⟨u, huD, ((G.mem_neighborFinset v u).mp huN).symm⟩
                      · have hb := (hdegS_lb i v hvi).1
                        have hle2 : (fib i).card ≤ 2 := hoth_le2 i hii
                        have hvU : 0 < (G.neighborFinset v ∩ U).card := by
                          have hsub : G.neighborFinset v ∩ U = (G.neighborFinset v ∩ S).erase s_star := by
                            ext x; simp only [mem_inter, mem_erase, U]; tauto
                          rw [hsub]
                          by_cases hs : s_star ∈ G.neighborFinset v ∩ S
                          · rw [card_erase_of_mem hs]; omega
                          · rw [erase_eq_of_notMem hs]; omega
                        obtain ⟨s', hs'⟩ := card_pos.mp hvU
                        exact Or.inr ⟨s', by dsimp only [D]; exact mem_insert_of_mem (hU_sub_A (mem_inter.mp hs').2), ((G.mem_neighborFinset v s').mp (mem_inter.mp hs').1).symm⟩
                  exact close_cds D ⟨u, huD⟩ hD_card7 hD_conn hDdom
                · push_neg at hex_uA
                  let K : Finset V := insert s_star (fib i_big)
                  have hw_nK : w ∉ K := by
                    dsimp only [K]
                    intro h
                    rcases mem_insert.mp h with rfl | hwF
                    · exact hwS hs_starS
                    · exact (Finset.disjoint_left.mp (hfib_disj (mem_univ j) (mem_univ i_big) (by
                          exact (mem_erase.mp (mem_filter.mp hj).1).1))) hw hwF
                  obtain ⟨a, haK, b, hbnK, hab⟩ :=
                    exists_edge_leaving_k1 G hConn K ⟨s_star, by dsimp only [K]; exact mem_insert_self _ _⟩
                      ⟨w, mem_sdiff.mpr ⟨mem_univ w, hw_nK⟩⟩
                  rcases mem_insert.mp haK with rfl | haF
                  · exact hbnK (by dsimp only [K]; exact mem_insert_of_mem (hstar_all_fib b hab))
                  · rcases hpart b with rfl | hbS | ⟨jb, hbjb⟩
                    · exact (hex_uA a haF).1 hab.symm
                    · by_cases hbs : b = s_star
                      · exact hbnK (by dsimp only [K]; exact hbs ▸ mem_insert_self _ _)
                      · have hbU : b ∈ U := mem_erase.mpr ⟨hbs, hbS⟩
                        exact (hex_uA a haF).2 b hbU hab
                    · by_cases hjb : jb = i_big
                      · exact hbnK (by dsimp only [K]; exact mem_insert_of_mem (hjb ▸ hbjb))
                      · exfalso
                        obtain ⟨⟨haz, haS⟩, hfa⟩ := (mem_filter.mp haF).2
                        obtain ⟨⟨hbz, hbS⟩, hfb⟩ := (mem_filter.mp hbjb).2
                        exact hjb (hfb.symm.trans ((hno ⟨a, haz, haS⟩ ⟨b, hbz, hbS⟩ hab).symm.trans hfa))
              · push_neg at hstar_all_fib
                obtain ⟨v, hsv, hv_nbig⟩ := hstar_all_fib
                rcases hpart v with rfl | hvS | ⟨jv, hvjv⟩
                · exact absurd hsv hs_star_nz
                · by_cases hvs : v = s_star
                  · exact absurd (hvs ▸ hsv) (G.irrefl)
                  · have hvU : v ∈ U := mem_erase.mpr ⟨hvs, hvS⟩
                    exact absurd hsv (hs_star_nU v hvU)
                · have hjv_ne : jv ≠ i_big := fun h => hv_nbig (h ▸ hvjv)
                  have hvs : G.Adj v s_star := hsv.symm
                  have hv_U_ge2 : 2 ≤ (G.neighborFinset v ∩ U).card := by
                    have hb := (hdegS_lb jv v hvjv).1
                    have hjv_le2 : (fib jv).card ≤ 2 := hoth_le2 jv hjv_ne
                    have hNS_ge3 : 3 ≤ (G.neighborFinset v ∩ S).card := by omega
                    have hsstar_in : s_star ∈ G.neighborFinset v ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset v s_star).mpr hvs, hs_starS⟩
                    have hsub : G.neighborFinset v ∩ U = (G.neighborFinset v ∩ S).erase s_star := by
                      ext x; simp only [mem_inter, mem_erase, U]; tauto
                    rw [hsub, card_erase_of_mem hsstar_in]; omega
                  let B : Finset V := (fib i_big).filter (fun u => G.neighborFinset u = (fib i_big).erase u ∪ {s_star})
                  let Z : Finset V := (fib i_big).filter (fun u => G.neighborFinset u = (fib i_big).erase u ∪ {z})
                  by_cases hZ0 : Z = ∅
                  · let D : Finset V := insert s_star (insert v (insert w U))
                    have hD_card7 : D.card ≤ 7 := by
                      dsimp only [D]
                      have h1 := card_insert_le s_star (insert v (insert w U))
                      have h2 := card_insert_le v (insert w U)
                      have h3 := card_insert_le w U
                      have hU_le4 : U.card ≤ 4 := by rw [hU_card]
                      omega
                    have hD_conn : (G.induce (D : Set V)).Connected := by
                      dsimp only [D]
                      have h1 := connected_insert_star G w U hwU
                      obtain ⟨u', hu'U⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ U).card)
                      have hu'U' : u' ∈ U := (mem_inter.mp hu'U).2
                      have hvu' : G.Adj v u' := (G.mem_neighborFinset v u').mp (mem_inter.mp hu'U).1
                      have h2 := connected_insert_of_adj G (insert w U) h1 v u' (mem_insert_of_mem hu'U') hvu'.symm
                      exact connected_insert_of_adj G (insert v (insert w U)) h2 s_star v (mem_insert_self _ _) hsv.symm
                    have hwD : w ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
                    have hU_sub_D : U ⊆ D := by dsimp only [D]; intro u hu; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hu))
                    have hs_starD : s_star ∈ D := by dsimp only [D]; exact mem_insert_self _ _
                    have hDdom : ∀ x, x ∈ D ∨ ∃ d ∈ D, G.Adj d x := fun x => by
                      rcases hpart x with rfl | hxS | ⟨i, hxi⟩
                      · exact Or.inr ⟨w, hwD, hwz_adj'⟩
                      · by_cases hxs : x = s_star; exact Or.inl (hxs ▸ hs_starD)
                        exact Or.inl (hU_sub_D (mem_erase.mpr ⟨hxs, hxS⟩))
                      · obtain ⟨⟨hxz_ne, hxS_ne⟩, hfx_ne⟩ := (mem_filter.mp hxi).2
                        by_cases hii : i = i_big
                        · have hxi_big : x ∈ fib i_big := hii ▸ hxi
                          by_cases hx_sstar : G.Adj x s_star
                          · exact Or.inr ⟨s_star, hs_starD, hx_sstar.symm⟩
                          · by_cases hxU : ∃ s' ∈ U, G.Adj x s'
                            · obtain ⟨s', hs'U, hxs'⟩ := hxU
                              exact Or.inr ⟨s', hU_sub_D hs'U, hxs'.symm⟩
                            · exfalso
                              have hsub : G.neighborFinset x ⊆ (fib i_big).erase x ∪ {z} := fun y hy => by
                                have hxy := (G.mem_neighborFinset x y).mp hy
                                rcases hpart y with rfl | hyS | ⟨jy, hyjy⟩
                                · exact mem_union_right _ (mem_singleton_self _)
                                · by_cases hys : y = s_star
                                  · exact False.elim (hx_sstar (hys ▸ hxy))
                                  · have hyU : y ∈ U := mem_erase.mpr ⟨hys, hyS⟩
                                    exact False.elim (hxU ⟨y, hyU, hxy⟩)
                                · by_cases hjy : jy = i_big
                                  · exact mem_union_left _ (mem_erase.mpr ⟨hxy.ne.symm, hjy ▸ hyjy⟩)
                                  · exfalso
                                    obtain ⟨⟨hxz2, hxS2⟩, hfx2⟩ := (mem_filter.mp hxi_big).2
                                    obtain ⟨⟨hyz, hyS⟩, hfy⟩ := (mem_filter.mp hyjy).2
                                    exact hjy (hfy.symm.trans ((hno ⟨x, hxz2, hxS2⟩ ⟨y, hyz, hyS⟩ hxy).symm.trans hfx2))
                              have hle : ((fib i_big).erase x ∪ {z}).card ≤ (G.neighborFinset x).card := by
                                have h1 := card_union_le ((fib i_big).erase x) ({z} : Finset V)
                                rw [card_erase_of_mem hxi_big, hfib5, card_singleton] at h1
                                have hdeg := hrest x hxz_ne
                                rw [← G.card_neighborFinset_eq_degree] at hdeg
                                omega
                              have hx_in_Z : x ∈ Z := mem_filter.mpr ⟨hxi_big, eq_of_subset_of_card_le hsub hle⟩
                              rw [hZ0] at hx_in_Z; exact notMem_empty x hx_in_Z
                        · have hb := (hdegS_lb i x hxi).1
                          have hle2 : (fib i).card ≤ 2 := hoth_le2 i hii
                          have hxU : 0 < (G.neighborFinset x ∩ U).card := by
                            have hsub : G.neighborFinset x ∩ U = (G.neighborFinset x ∩ S).erase s_star := by
                              ext y; simp only [mem_inter, mem_erase, U]; tauto
                            rw [hsub]
                            by_cases hs : s_star ∈ G.neighborFinset x ∩ S
                            · rw [card_erase_of_mem hs]; omega
                            · rw [erase_eq_of_notMem hs]; omega
                          obtain ⟨s', hs'⟩ := card_pos.mp hxU
                          exact Or.inr ⟨s', hU_sub_D (mem_inter.mp hs').2, ((G.mem_neighborFinset x s').mp (mem_inter.mp hs').1).symm⟩
                    exact close_cds D ⟨w, hwD⟩ hD_card7 hD_conn hDdom
                  · by_cases hB0 : B = ∅
                    · let D : Finset V := insert v A
                      have hD_card7 : D.card ≤ 7 := by dsimp only [D]; have h1 := card_insert_le v A; omega
                      have hD_conn : (G.induce (D : Set V)).Connected := by
                        dsimp only [D]
                        obtain ⟨u', hu'U⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ U).card)
                        have hu'U' : u' ∈ U := (mem_inter.mp hu'U).2
                        have hvu' : G.Adj v u' := (G.mem_neighborFinset v u').mp (mem_inter.mp hu'U).1
                        exact connected_insert_of_adj G A hA_conn v u' (hU_sub_A hu'U') hvu'.symm
                      have hzD : z ∈ D := by dsimp only [D]; exact mem_insert_of_mem hzA
                      have hU_sub_D : U ⊆ D := by dsimp only [D]; intro u hu; exact mem_insert_of_mem (hU_sub_A hu)
                      have hvD : v ∈ D := by dsimp only [D]; exact mem_insert_self _ _
                      have hDdom : ∀ x, x ∈ D ∨ ∃ d ∈ D, G.Adj d x := fun x => by
                        rcases hpart x with rfl | hxS | ⟨i, hxi⟩
                        · exact Or.inl hzD
                        · by_cases hxs : x = s_star
                          · exact Or.inr ⟨v, hvD, hxs ▸ hvs⟩
                          · exact Or.inl (hU_sub_D (mem_erase.mpr ⟨hxs, hxS⟩))
                        · obtain ⟨⟨hxz_ne, hxS_ne⟩, hfx_ne⟩ := (mem_filter.mp hxi).2
                          by_cases hii : i = i_big
                          · have hxi_big : x ∈ fib i_big := hii ▸ hxi
                            by_cases hxz : G.Adj z x
                            · exact Or.inr ⟨z, hzD, hxz⟩
                            · by_cases hxU : ∃ s' ∈ U, G.Adj x s'
                              · obtain ⟨s', hs'U, hxs'⟩ := hxU
                                exact Or.inr ⟨s', hU_sub_D hs'U, hxs'.symm⟩
                              · exfalso
                                have hx_sstar : G.Adj x s_star := by
                                  have hb := (hdegS_lb i_big x hxi_big).2 hxz
                                  obtain ⟨s, hs⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset x ∩ S).card)
                                  have hsS := (mem_inter.mp hs).2
                                  by_cases hss : s = s_star; exact hss ▸ (G.mem_neighborFinset x s).mp (mem_inter.mp hs).1
                                  exact False.elim (hxU ⟨s, mem_erase.mpr ⟨hss, hsS⟩, (G.mem_neighborFinset x s).mp (mem_inter.mp hs).1⟩)
                                have hsub : G.neighborFinset x ⊆ (fib i_big).erase x ∪ {s_star} := fun y hy => by
                                  have hxy := (G.mem_neighborFinset x y).mp hy
                                  rcases hpart y with rfl | hyS | ⟨jy, hyjy⟩
                                  · exact False.elim (hxz hxy.symm)
                                  · by_cases hys : y = s_star; exact mem_union_right _ (hys ▸ mem_singleton_self _)
                                    have hyU : y ∈ U := mem_erase.mpr ⟨hys, hyS⟩
                                    exact False.elim (hxU ⟨y, hyU, hxy⟩)
                                  · by_cases hjy : jy = i_big
                                    · exact mem_union_left _ (mem_erase.mpr ⟨hxy.ne.symm, hjy ▸ hyjy⟩)
                                    · exfalso
                                      obtain ⟨⟨hxz2, hxS2⟩, hfx2⟩ := (mem_filter.mp hxi_big).2
                                      obtain ⟨⟨hyz, hyS⟩, hfy⟩ := (mem_filter.mp hyjy).2
                                      exact hjy (hfy.symm.trans ((hno ⟨x, hxz2, hxS2⟩ ⟨y, hyz, hyS⟩ hxy).symm.trans hfx2))
                                have hle : ((fib i_big).erase x ∪ {s_star}).card ≤ (G.neighborFinset x).card := by
                                  have h1 := card_union_le ((fib i_big).erase x) ({s_star} : Finset V)
                                  rw [card_erase_of_mem hxi_big, hfib5, card_singleton] at h1
                                  have hdeg := hrest x hxz_ne
                                  rw [← G.card_neighborFinset_eq_degree] at hdeg
                                  omega
                                have hx_in_B : x ∈ B := mem_filter.mpr ⟨hxi_big, eq_of_subset_of_card_le hsub hle⟩
                                rw [hB0] at hx_in_B; exact notMem_empty x hx_in_B
                          · have hb := (hdegS_lb i x hxi).1
                            have hle2 : (fib i).card ≤ 2 := hoth_le2 i hii
                            have hxU : 0 < (G.neighborFinset x ∩ U).card := by
                              have hsub : G.neighborFinset x ∩ U = (G.neighborFinset x ∩ S).erase s_star := by
                                ext y; simp only [mem_inter, mem_erase, U]; tauto
                              rw [hsub]
                              by_cases hs : s_star ∈ G.neighborFinset x ∩ S
                              · rw [card_erase_of_mem hs]; omega
                              · rw [erase_eq_of_notMem hs]; omega
                            obtain ⟨s', hs'⟩ := card_pos.mp hxU
                            exact Or.inr ⟨s', hU_sub_D (mem_inter.mp hs').2, ((G.mem_neighborFinset x s').mp (mem_inter.mp hs').1).symm⟩
                      exact close_cds D ⟨v, hvD⟩ hD_card7 hD_conn hDdom
                    · have hB_ne : B.Nonempty := nonempty_iff_ne_empty.mpr hB0
                      have hZ_ne : Z.Nonempty := nonempty_iff_ne_empty.mpr hZ0
                      obtain ⟨b, hbB⟩ := hB_ne
                      obtain ⟨zz, hzZ⟩ := hZ_ne
                      have hex_s' : ∃ s' ∈ U, ∀ x ∈ fib i_big, G.neighborFinset x ≠ (fib i_big).erase x ∪ {s'} := by
                        by_contra hno
                        have hall : ∀ s' ∈ U, ∃ x ∈ fib i_big, G.neighborFinset x = (fib i_big).erase x ∪ {s'} := by
                          intro s' hs'
                          by_contra hnx
                          exact hno ⟨s', hs', fun x hx hN => hnx ⟨x, hx, hN⟩⟩
                        let Exts : V → Finset V := fun x => U.filter (fun s' => G.neighborFinset x = (fib i_big).erase x ∪ {s'})
                        have hExts_le1 : ∀ x, (Exts x).card ≤ 1 := fun x => by
                          dsimp only [Exts]
                          by_cases h : (U.filter (fun s' => G.neighborFinset x = (fib i_big).erase x ∪ {s'})).Nonempty
                          · obtain ⟨s1, hs1⟩ := h
                            have hsub : U.filter (fun s' => G.neighborFinset x = (fib i_big).erase x ∪ {s'}) ⊆ {s1} := fun s2 hs2 => by
                              have hN1 : G.neighborFinset x = (fib i_big).erase x ∪ {s1} := (mem_filter.mp hs1).2
                              have hN2 : G.neighborFinset x = (fib i_big).erase x ∪ {s2} := (mem_filter.mp hs2).2
                              have hs2U : s2 ∈ U := (mem_filter.mp hs2).1
                              have hs2S : s2 ∈ S := (mem_erase.mp hs2U).2
                              have hs2N : s2 ∈ G.neighborFinset x := by rw [hN2]; exact mem_union_right _ (mem_singleton_self s2)
                              have hs2in : s2 ∈ (fib i_big).erase x ∪ {s1} := by rw [hN1] at hs2N; exact hs2N
                              rcases mem_union.mp hs2in with he | hs
                              · exfalso; exact (Finset.disjoint_left.mp hS_fib_disj) hs2S (mem_of_mem_erase he)
                              · exact hs
                            have hc := card_le_card hsub; rw [card_singleton] at hc; omega
                          · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp
                        have hExts_b0 : (Exts b).card = 0 := by
                          dsimp only [Exts]
                          by_contra h
                          have hpos : 0 < (U.filter (fun s' => G.neighborFinset b = (fib i_big).erase b ∪ {s'})).card := Nat.pos_of_ne_zero h
                          obtain ⟨s2, hs2⟩ := card_pos.mp hpos
                          have hN : G.neighborFinset b = (fib i_big).erase b ∪ {s2} := (mem_filter.mp hs2).2
                          have hbN : G.neighborFinset b = (fib i_big).erase b ∪ {s_star} := (mem_filter.mp hbB).2
                          have hs_starN : s_star ∈ G.neighborFinset b := by rw [hbN]; exact mem_union_right _ (mem_singleton_self _)
                          have hs_star_in : s_star ∈ (fib i_big).erase b ∪ {s2} := by rw [hN] at hs_starN; exact hs_starN
                          rcases mem_union.mp hs_star_in with he | hs
                          · exact (Finset.disjoint_left.mp hS_fib_disj) hs_starS (mem_of_mem_erase he)
                          · have hs2U : s2 ∈ U := (mem_filter.mp hs2).1
                            exact (mem_erase.mp hs2U).1 (mem_singleton.mp hs).symm
                        have hExts_z0 : (Exts zz).card = 0 := by
                          dsimp only [Exts]
                          by_contra h
                          have hpos : 0 < (U.filter (fun s' => G.neighborFinset zz = (fib i_big).erase zz ∪ {s'})).card := Nat.pos_of_ne_zero h
                          obtain ⟨s2, hs2⟩ := card_pos.mp hpos
                          have hN : G.neighborFinset zz = (fib i_big).erase zz ∪ {s2} := (mem_filter.mp hs2).2
                          have hzN : G.neighborFinset zz = (fib i_big).erase zz ∪ {z} := (mem_filter.mp hzZ).2
                          have hzN2 : z ∈ G.neighborFinset zz := by rw [hzN]; exact mem_union_right _ (mem_singleton_self _)
                          have hz_in : z ∈ (fib i_big).erase zz ∪ {s2} := by rw [hN] at hzN2; exact hzN2
                          rcases mem_union.mp hz_in with he | hs
                          · have hzF : z ∈ fib i_big := mem_of_mem_erase he
                            have hz_bi : z ∈ Finset.univ.biUnion fib := mem_biUnion.mpr ⟨i_big, mem_univ i_big, hzF⟩
                            exact (Finset.disjoint_left.mp hdisj_zS) hz_bi (mem_insert_self _ _)
                          · have hs2U : s2 ∈ U := (mem_filter.mp hs2).1
                            have hs2S : s2 ∈ S := (mem_erase.mp hs2U).2
                            exact hzS ((mem_singleton.mp hs).symm ▸ hs2S)
                        have hbF : b ∈ fib i_big := (mem_filter.mp hbB).1
                        have hzF : zz ∈ fib i_big := (mem_filter.mp hzZ).1
                        have hb_ne_zz : b ≠ zz := by
                          intro h
                          have hbN : G.neighborFinset b = (fib i_big).erase b ∪ {s_star} := (mem_filter.mp hbB).2
                          have hzN : G.neighborFinset zz = (fib i_big).erase zz ∪ {z} := (mem_filter.mp hzZ).2
                          rw [h] at hbN
                          have hs_starN : s_star ∈ G.neighborFinset zz := by rw [hbN]; exact mem_union_right _ (mem_singleton_self _)
                          have hs_star_in : s_star ∈ (fib i_big).erase zz ∪ {z} := by rw [hzN] at hs_starN; exact hs_starN
                          rcases mem_union.mp hs_star_in with he | hs
                          · exact (Finset.disjoint_left.mp hS_fib_disj) hs_starS (mem_of_mem_erase he)
                          · exact hzS ((mem_singleton.mp hs) ▸ hs_starS)
                        have hz_er : zz ∈ (fib i_big).erase b := mem_erase.mpr ⟨hb_ne_zz.symm, hzF⟩
                        have hsplit1 := add_sum_erase (fib i_big) (fun x => (Exts x).card) hbF
                        have hsplit2 := add_sum_erase ((fib i_big).erase b) (fun x => (Exts x).card) hz_er
                        have hsum_rem : ∑ x ∈ ((fib i_big).erase b).erase zz, (Exts x).card ≤ 3 := by
                          calc ∑ x ∈ ((fib i_big).erase b).erase zz, (Exts x).card
                              ≤ ∑ x ∈ ((fib i_big).erase b).erase zz, 1 := sum_le_sum fun x hx => hExts_le1 x
                            _ = (((fib i_big).erase b).erase zz).card := by rw [sum_const, smul_eq_mul, mul_one]
                            _ = 3 := by
                              have h1 := card_erase_of_mem hz_er
                              have h2 := card_erase_of_mem hbF
                              omega
                        have hsum_le3 : ∑ x ∈ fib i_big, (Exts x).card ≤ 3 := by
                          rw [← hsplit1, ← hsplit2, hExts_b0, hExts_z0, zero_add, zero_add]
                          omega
                        have hE_eq_U : (U.filter (fun s' => ∃ x ∈ fib i_big, G.neighborFinset x = (fib i_big).erase x ∪ {s'})) = U := by
                          ext s'; simp only [mem_filter]; constructor
                          · intro h; exact h.1
                          · intro hs'; exact ⟨hs', hall s' hs'⟩
                        have hE_card : (U.filter (fun s' => ∃ x ∈ fib i_big, G.neighborFinset x = (fib i_big).erase x ∪ {s'})).card ≤ 3 := by
                          have hE_sub : (U.filter (fun s' => ∃ x ∈ fib i_big, G.neighborFinset x = (fib i_big).erase x ∪ {s'}))
                              ⊆ (fib i_big).biUnion Exts := fun s' hs' => by
                            obtain ⟨x, hxF, hxN⟩ := (mem_filter.mp hs').2
                            exact mem_biUnion.mpr ⟨x, hxF, mem_filter.mpr ⟨(mem_filter.mp hs').1, hxN⟩⟩
                          have h1 := card_le_card hE_sub
                          have hbi := Finset.card_biUnion_le (s := fib i_big) (t := Exts)
                          exact h1.trans (hbi.trans hsum_le3)
                        rw [hE_eq_U, hU_card] at hE_card
                        omega
                      obtain ⟨s', hs'U, hunreal⟩ := hex_s'
                      let D : Finset V := insert z (insert s_star (insert v (insert w (U.erase s'))))
                      have hD_card7 : D.card ≤ 7 := by
                        dsimp only [D]
                        have h1 := card_insert_le z (insert s_star (insert v (insert w (U.erase s'))))
                        have h2 := card_insert_le s_star (insert v (insert w (U.erase s')))
                        have h3 := card_insert_le v (insert w (U.erase s'))
                        have h4 := card_insert_le w (U.erase s')
                        have hU'le : (U.erase s').card ≤ 3 := by rw [card_erase_of_mem hs'U, hU_card]
                        omega
                      have hD_conn : (G.induce (D : Set V)).Connected := by
                        dsimp only [D]
                        have h1 := connected_insert_star G w (U.erase s') (fun u hu => hwU u (erase_subset _ _ hu))
                        have hvU' : 0 < (G.neighborFinset v ∩ (U.erase s')).card := by
                          have hsub : G.neighborFinset v ∩ (U.erase s') = (G.neighborFinset v ∩ U).erase s' := by
                            ext x; simp only [mem_inter, mem_erase]; tauto
                          rw [hsub]
                          by_cases hs : s' ∈ G.neighborFinset v ∩ U
                          · rw [card_erase_of_mem hs]; omega
                          · rw [erase_eq_of_notMem hs]; omega
                        obtain ⟨u', hu'⟩ := card_pos.mp hvU'
                        have hu'U' : u' ∈ U.erase s' := (mem_inter.mp hu').2
                        have hvu' : G.Adj v u' := (G.mem_neighborFinset v u').mp (mem_inter.mp hu').1
                        have h2 := connected_insert_of_adj G (insert w (U.erase s')) h1 v u' (mem_insert_of_mem hu'U') hvu'.symm
                        have h3 := connected_insert_of_adj G (insert v (insert w (U.erase s'))) h2 s_star v (mem_insert_self v (insert w (U.erase s'))) hsv.symm
                        exact connected_insert_of_adj G (insert s_star (insert v (insert w (U.erase s')))) h3 z w
                          (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self w (U.erase s')))) hwz_adj'
                      have hwD : w ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
                      have hU'D : U.erase s' ⊆ D := by dsimp only [D]; intro u hu; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hu)))
                      have hs_starD : s_star ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_self s_star (insert v (insert w (U.erase s'))))
                      have hzD : z ∈ D := by dsimp only [D]; exact mem_insert_self _ _
                      have hDdom : ∀ x, x ∈ D ∨ ∃ d ∈ D, G.Adj d x := fun x => by
                        rcases hpart x with rfl | hxS | ⟨i, hxi⟩
                        · exact Or.inl hzD
                        · by_cases hxs : x = s_star; exact Or.inl (hxs ▸ hs_starD)
                          by_cases hxs' : x = s'; exact Or.inr ⟨w, hwD, hxs' ▸ hwU s' hs'U⟩
                          exact Or.inl (hU'D (mem_erase.mpr ⟨hxs', mem_erase.mpr ⟨hxs, hxS⟩⟩))
                        · obtain ⟨⟨hxz_ne, hxS_ne⟩, hfx_ne⟩ := (mem_filter.mp hxi).2
                          by_cases hii : i = i_big
                          · have hxi_big : x ∈ fib i_big := hii ▸ hxi
                            by_cases hxz : G.Adj z x
                            · exact Or.inr ⟨z, hzD, hxz⟩
                            · by_cases hx_sstar : G.Adj x s_star
                              · exact Or.inr ⟨s_star, hs_starD, hx_sstar.symm⟩
                              · by_cases hxU' : ∃ u ∈ U.erase s', G.Adj x u
                                · obtain ⟨u, huU', hxu⟩ := hxU'
                                  exact Or.inr ⟨u, hU'D huU', hxu.symm⟩
                                · exfalso
                                  have hx_s' : G.Adj x s' := by
                                    have hb := (hdegS_lb i_big x hxi_big).2 hxz
                                    obtain ⟨s, hs⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset x ∩ S).card)
                                    have hsS := (mem_inter.mp hs).2
                                    by_cases hss : s = s_star; exact False.elim (hx_sstar (hss ▸ (G.mem_neighborFinset x s).mp (mem_inter.mp hs).1))
                                    by_cases hss' : s = s'; exact hss' ▸ (G.mem_neighborFinset x s).mp (mem_inter.mp hs).1
                                    exact False.elim (hxU' ⟨s, mem_erase.mpr ⟨hss', mem_erase.mpr ⟨hss, hsS⟩⟩, (G.mem_neighborFinset x s).mp (mem_inter.mp hs).1⟩)
                                  have hsub : G.neighborFinset x ⊆ (fib i_big).erase x ∪ {s'} := fun y hy => by
                                    have hxy := (G.mem_neighborFinset x y).mp hy
                                    rcases hpart y with rfl | hyS | ⟨jy, hyjy⟩
                                    · exact False.elim (hxz hxy.symm)
                                    · by_cases hys : y = s_star; exact False.elim (hx_sstar (hys ▸ hxy))
                                      by_cases hys' : y = s'; exact mem_union_right _ (hys' ▸ mem_singleton_self _)
                                      have hyU' : y ∈ U.erase s' := mem_erase.mpr ⟨hys', mem_erase.mpr ⟨hys, hyS⟩⟩
                                      exact False.elim (hxU' ⟨y, hyU', hxy⟩)
                                    · by_cases hjy : jy = i_big
                                      · exact mem_union_left _ (mem_erase.mpr ⟨hxy.ne.symm, hjy ▸ hyjy⟩)
                                      · exfalso
                                        obtain ⟨⟨hxz2, hxS2⟩, hfx2⟩ := (mem_filter.mp hxi_big).2
                                        obtain ⟨⟨hyz, hyS⟩, hfy⟩ := (mem_filter.mp hyjy).2
                                        exact hjy (hfy.symm.trans ((hno ⟨x, hxz2, hxS2⟩ ⟨y, hyz, hyS⟩ hxy).symm.trans hfx2))
                                  have hle : ((fib i_big).erase x ∪ {s'}).card ≤ (G.neighborFinset x).card := by
                                    have h1 := card_union_le ((fib i_big).erase x) ({s'} : Finset V)
                                    rw [card_erase_of_mem hxi_big, hfib5, card_singleton] at h1
                                    have hdeg := hrest x hxz_ne
                                    rw [← G.card_neighborFinset_eq_degree] at hdeg
                                    omega
                                  exact hunreal x hxi_big (eq_of_subset_of_card_le hsub hle)
                          · have hb := (hdegS_lb i x hxi).1
                            have hle2 : (fib i).card ≤ 2 := hoth_le2 i hii
                            have hxU' : 0 < (G.neighborFinset x ∩ (U.erase s')).card := by
                              have hsub : G.neighborFinset x ∩ (U.erase s') = ((G.neighborFinset x ∩ S).erase s_star).erase s' := by
                                ext y; simp only [mem_inter, mem_erase, U]; tauto
                              rw [hsub]
                              have hNS3 : 3 ≤ (G.neighborFinset x ∩ S).card := by omega
                              have hle1 : 2 ≤ ((G.neighborFinset x ∩ S).erase s_star).card := by
                                by_cases h1 : s_star ∈ G.neighborFinset x ∩ S
                                · rw [card_erase_of_mem h1]; omega
                                · rw [erase_eq_of_notMem h1]; omega
                              have hle2 : 1 ≤ (((G.neighborFinset x ∩ S).erase s_star).erase s').card := by
                                by_cases h2 : s' ∈ (G.neighborFinset x ∩ S).erase s_star
                                · rw [card_erase_of_mem h2]; omega
                                · rw [erase_eq_of_notMem h2]; omega
                              omega
                            obtain ⟨u, hu⟩ := card_pos.mp hxU'
                            exact Or.inr ⟨u, hU'D (mem_inter.mp hu).2, ((G.mem_neighborFinset x u).mp (mem_inter.mp hu).1).symm⟩
                      exact close_cds D ⟨w, hwD⟩ hD_card7 hD_conn hDdom
          exact hfull_of_S5 w hwS_full s hs
        · exact hfull_of_S5 w (by
            have hb := (hdegS_lb j w hw).2 hwz_adj
            have hu := card_le_card (inter_subset_right : G.neighborFinset w ∩ S ⊆ S)
            omega) s hs
      obtain ⟨j₁, hj₁_S1⟩ := card_pos.mp (by omega : 0 < S1.card)
      obtain ⟨w₁, hw₁⟩ := card_pos.mp (by have := (mem_filter.mp hj₁_S1).2; omega : 0 < (fib j₁).card)
      have hw₁_S := hsing_S j₁ hj₁_S1 w₁ hw₁
      by_cases hex_r0 : ∃ r₀ ∈ fib i_big, (G.neighborFinset r₀ ∩ S).card = 0
      · obtain ⟨r₀, hr₀, hr₀S0⟩ := hex_r0
        have hr₀_z : G.Adj z r₀ := by
          by_contra hnz
          obtain ⟨⟨hr₀z, hr₀nS⟩, hfr₀⟩ := (mem_filter.mp hr₀).2
          have hsub : G.neighborFinset r₀ ⊆ (fib i_big).erase r₀ := fun x hx => by
            have hadj := (G.mem_neighborFinset r₀ x).mp hx
            by_cases hxz : x = z; exact absurd (hxz ▸ hadj.symm) hnz
            by_cases hxS : x ∈ S
            · exfalso; have : x ∈ G.neighborFinset r₀ ∩ S := mem_inter.mpr ⟨hx, hxS⟩
              rw [card_eq_zero.mp hr₀S0] at this; exact notMem_empty x this
            exact mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
              (hno ⟨r₀, hr₀z, hr₀nS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfr₀⟩⟩
          have h1 := card_le_card hsub; rw [card_erase_of_mem hr₀, hfib5] at h1
          have hdeg := hrest r₀ hr₀z; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
        have hr₀_dom : ∀ v ∈ fib i_big, v = r₀ ∨ G.Adj r₀ v := fun v hv => by
          obtain ⟨⟨hr₀z, hr₀nS⟩, hfr₀⟩ := (mem_filter.mp hr₀).2
          have hsub : G.neighborFinset r₀ ⊆ insert z ((fib i_big).erase r₀) := fun x hx => by
            have hadj := (G.mem_neighborFinset r₀ x).mp hx
            by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
            by_cases hxS : x ∈ S
            · exfalso; have : x ∈ G.neighborFinset r₀ ∩ S := mem_inter.mpr ⟨hx, hxS⟩
              rw [card_eq_zero.mp hr₀S0] at this; exact notMem_empty x this
            exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
              (hno ⟨r₀, hr₀z, hr₀nS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfr₀⟩⟩)
          have hzf : z ∉ (fib i_big).erase r₀ := fun h => (mem_filter.mp (mem_of_mem_erase h)).2.1.1 rfl
          have hc5 : (insert z ((fib i_big).erase r₀)).card = 5 := by rw [card_insert_of_notMem hzf, card_erase_of_mem hr₀, hfib5]
          have hdeg := hrest r₀ hr₀z; rw [← G.card_neighborFinset_eq_degree] at hdeg
          have heq := eq_of_subset_of_card_le hsub (by omega)
          by_cases hvr : v = r₀; exact Or.inl hvr
          exact Or.inr ((G.mem_neighborFinset r₀ v).mp (heq ▸ mem_insert_of_mem (mem_erase.mpr ⟨hvr, hv⟩)))
        obtain ⟨s_any, hs_any⟩ := card_pos.mp (by omega : 0 < S.card)
        let K := insert z (fib i_big)
        have hs_nK : s_any ∉ K := fun h => by
          rcases mem_insert.mp h with h1 | h2; exact hzS (h1 ▸ hs_any); exact (mem_filter.mp h2).2.1.2 hs_any
        have hr₀K : r₀ ∈ K := mem_insert_of_mem hr₀
        have hK_conn : (G.induce (K : Set V)).Connected := by
          rw [← Finset.insert_erase hr₀K]
          exact connected_insert_star G r₀ (K.erase r₀) fun t ht => by
            rcases mem_insert.mp (mem_erase.mp ht).2 with rfl | htf
            · exact hr₀_z.symm
            · exact (hr₀_dom t htf).resolve_left (mem_erase.mp ht).1
        obtain ⟨a₀, ha₀K, b₀, hb₀K, ha₀b₀⟩ :=
          exists_edge_leaving_k1 G hConn K ⟨r₀, mem_insert_of_mem hr₀⟩ ⟨s_any, mem_sdiff.mpr ⟨mem_univ s_any, hs_nK⟩⟩
        have hb₀_S_reach : ∃ s₀ ∈ S, (b₀ ∈ S → s₀ = b₀) ∧ (b₀ ∉ S → G.Adj b₀ s₀) := by
          rcases hpart b₀ with rfl | hb₀S | ⟨j, hb₀j⟩
          · exact absurd (mem_insert_self _ _) hb₀K
          · exact ⟨b₀, hb₀S, fun _ => rfl, fun h => absurd hb₀S h⟩
          · have hji : j ≠ i_big := fun h => hb₀K (mem_insert_of_mem (h ▸ hb₀j))
            have hj2 : (fib j).card ≤ 2 := hoth_le2 j hji
            have hpos : 0 < (G.neighborFinset b₀ ∩ S).card := by have := (hdegS_lb j b₀ hb₀j).1; have hu := card_le_card (inter_subset_right : G.neighborFinset b₀ ∩ S ⊆ S); omega
            obtain ⟨s, hs⟩ := card_pos.mp hpos
            exact ⟨s, (mem_inter.mp hs).2, fun h => absurd h (mem_filter.mp hb₀j).2.1.2,
              fun _ => (G.mem_neighborFinset b₀ s).mp (mem_inter.mp hs).1⟩
        obtain ⟨s₀, hs₀S, hb₀_eq, hb₀_adj⟩ := hb₀_S_reach
        obtain ⟨S_rem, hS_rem_sub, hS_rem_c⟩ := Finset.exists_subset_card_eq (by rw [card_erase_of_mem hs₀S, hScard]; omega : 2 ≤ (S.erase s₀).card)
        let S' := insert s₀ S_rem
        have hS'sub : S' ⊆ S := insert_subset hs₀S (hS_rem_sub.trans (erase_subset _ _))
        have hS'c : S'.card = 3 := by rw [card_insert_of_notMem (fun h => (mem_erase.mp (hS_rem_sub h)).1 rfl), hS_rem_c]
        let Dbase := insert a₀ ({r₀} : Finset V)
        have hDb_c : Dbase.card ≤ 2 := by have := card_insert_le a₀ ({r₀} : Finset V); rw [card_singleton] at this; omega
        have hDb_conn : (G.induce (Dbase : Set V)).Connected := by
          dsimp only [Dbase]
          by_cases har : a₀ = r₀
          · rw [har]
            rw [show ({r₀, r₀} : Finset V) = ({r₀} : Finset V) from by simp]
            exact connected_insert_star G r₀ ∅ (fun _ h => absurd h (notMem_empty _))
          · have h_edge : G.Adj a₀ r₀ := by
              rcases mem_insert.mp ha₀K with rfl | haf
              · exact hr₀_z
              · exact ((hr₀_dom a₀ haf).resolve_left har).symm
            exact isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G h_edge)
        by_cases hbS : b₀ ∈ S
        · let D := insert w₁ Dbase ∪ S'
          have hD_c : D.card ≤ 6 := by
            dsimp only [D]
            have h1 := card_union_le (insert w₁ Dbase) S'
            have h2 := card_insert_le w₁ Dbase
            omega
          have hs₀_eq : s₀ = b₀ := hb₀_eq hbS
          have hD_conn : (G.induce (D : Set V)).Connected := by
            have h_to_w1 : ∀ x ∈ D, ReachIn G D x w₁ := fun x hx => by
              have hw1D : w₁ ∈ D := mem_union_left _ (mem_insert_self _ _)
              have hsD : s₀ ∈ D := mem_union_right _ (mem_insert_self _ _)
              have haD : a₀ ∈ D := mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _))
              have hDb_sub : Dbase ⊆ D := subset_union_left.trans' (subset_insert _ _)
              rcases mem_union.mp hx with hx1 | hxS
              · rcases mem_insert.mp hx1 with rfl | hx2; exact reachIn_refl hw1D
                exact reachIn_trans (reachIn_mono hDb_sub (reachIn_of_induce hDb_conn hx2 (mem_insert_self _ _)))
                  (reachIn_trans ⟨SimpleGraph.Walk.cons (hs₀_eq ▸ ha₀b₀) SimpleGraph.Walk.nil,
                    fun y hy => by simp at hy; rcases hy with rfl | rfl; exact haD; exact hsD⟩
                    ⟨SimpleGraph.Walk.cons (hw₁_S s₀ hs₀S).symm SimpleGraph.Walk.nil,
                      fun y hy => by simp at hy; rcases hy with rfl | rfl; exact hsD; exact hw1D⟩)
              · exact ⟨SimpleGraph.Walk.cons (hw₁_S x (hS'sub hxS)).symm SimpleGraph.Walk.nil,
                  fun y hy => by simp at hy; rcases hy with rfl | rfl; exact mem_union_right _ hxS; exact hw1D⟩
            exact isConnectedSet_to_induce_s5 G ⟨⟨w₁, mem_union_left _ (mem_insert_self _ _)⟩,
              fun x hx y hy => reachIn_trans (h_to_w1 x hx) (reachIn_symm (h_to_w1 y hy))⟩
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            have hr₀D : r₀ ∈ D := mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
            have hw₁D : w₁ ∈ D := mem_union_left _ (mem_insert_self _ _)
            rcases hpart v with rfl | hvS | ⟨j, hvj⟩
            · exact hvno r₀ hr₀D hr₀_z.symm
            · exact hvno w₁ hw₁D (hw₁_S v hvS)
            · by_cases hj : j = i_big
              · rcases hr₀_dom v (hj ▸ hvj) with rfl | hrv; exact hvnotD hr₀D; exact hvno r₀ hr₀D hrv
              · have hj2 : (fib j).card ≤ 2 := hoth_le2 j hj
                have := (hdegS_lb j v hvj).1
                obtain ⟨s, hsS', hsv⟩ := hS_sub_cov S' hS'sub v (by omega)
                exact hvno s (mem_union_right _ hsS') hsv
          have habs := cds_absorption G hConn D ⟨w₁, mem_union_left _ (mem_insert_self _ _)⟩ hD_conn
          have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
          have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
          push_cast at h10r
          have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
          linarith
        · let D := insert w₁ (insert b₀ Dbase) ∪ S'
          have hD_c : D.card ≤ 7 := by
            dsimp only [D]
            have h1 := card_union_le (insert w₁ (insert b₀ Dbase)) S'
            have h2 := card_insert_le w₁ (insert b₀ Dbase)
            have h3 := card_insert_le b₀ Dbase
            omega
          have hD_conn : (G.induce (D : Set V)).Connected := by
            have h_to_w1 : ∀ x ∈ D, ReachIn G D x w₁ := fun x hx => by
              have hw1D : w₁ ∈ D := mem_union_left _ (mem_insert_self _ _)
              have hbD : b₀ ∈ D := mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _))
              have hsD : s₀ ∈ D := mem_union_right _ (mem_insert_self _ _)
              have hDb_sub : insert b₀ Dbase ⊆ D := subset_union_left.trans' (subset_insert _ _)
              rcases mem_union.mp hx with hx1 | hxS
              · rcases mem_insert.mp hx1 with rfl | hx2; exact reachIn_refl hw1D
                exact reachIn_trans (reachIn_mono hDb_sub (reachIn_of_induce
                  (connected_insert_of_adj G Dbase hDb_conn b₀ a₀ (mem_insert_self _ _) ha₀b₀) hx2 (mem_insert_self _ _)))
                  (reachIn_trans ⟨SimpleGraph.Walk.cons (hb₀_adj hbS) SimpleGraph.Walk.nil,
                    fun y hy => by simp at hy; rcases hy with rfl | rfl; exact hbD; exact hsD⟩
                    ⟨SimpleGraph.Walk.cons (hw₁_S s₀ hs₀S).symm SimpleGraph.Walk.nil,
                      fun y hy => by simp at hy; rcases hy with rfl | rfl; exact hsD; exact hw1D⟩)
              · exact ⟨SimpleGraph.Walk.cons (hw₁_S x (hS'sub hxS)).symm SimpleGraph.Walk.nil,
                  fun y hy => by simp at hy; rcases hy with rfl | rfl; exact mem_union_right _ hxS; exact hw1D⟩
            exact isConnectedSet_to_induce_s5 G ⟨⟨w₁, mem_union_left _ (mem_insert_self _ _)⟩,
              fun x hx y hy => reachIn_trans (h_to_w1 x hx) (reachIn_symm (h_to_w1 y hy))⟩
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            have hr₀D : r₀ ∈ D := mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
            have hw₁D : w₁ ∈ D := mem_union_left _ (mem_insert_self _ _)
            rcases hpart v with rfl | hvS | ⟨j, hvj⟩
            · exact hvno r₀ hr₀D hr₀_z.symm
            · exact hvno w₁ hw₁D (hw₁_S v hvS)
            · by_cases hj : j = i_big
              · rcases hr₀_dom v (hj ▸ hvj) with rfl | hrv; exact hvnotD hr₀D; exact hvno r₀ hr₀D hrv
              · have hj2 : (fib j).card ≤ 2 := hoth_le2 j hj
                have := (hdegS_lb j v hvj).1
                obtain ⟨s, hsS', hsv⟩ := hS_sub_cov S' hS'sub v (by omega)
                exact hvno s (mem_union_right _ hsS') hsv
          have habs := cds_absorption G hConn D ⟨w₁, mem_union_left _ (mem_insert_self _ _)⟩ hD_conn
          have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
          have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
          push_cast at h10r
          have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
          linarith
      · push Not at hex_r0
        by_cases hex_wz : ∃ j ∈ S1, ∃ w ∈ fib j, G.Adj z w
        · obtain ⟨j, hjS1, w, hw, hzw⟩ := hex_wz
          let D := insert w S
          have hD_c : D.card = 6 := by rw [card_insert_of_notMem (mem_filter.mp hw).2.1.2, hScard]
          have hD_conn : (G.induce (D : Set V)).Connected := connected_insert_star G w S (hsing_S j hjS1 w hw)
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            rcases hpart v with rfl | hvS | ⟨j', hvj'⟩
            · exact hvno w (mem_insert_self _ _) hzw.symm
            · exact hvnotD (mem_insert_of_mem hvS)
            · have hpos : 0 < (G.neighborFinset v ∩ S).card := by
                by_cases hji : j' = i_big; exact Nat.pos_of_ne_zero (hex_r0 v (hji ▸ hvj'))
                have := (hdegS_lb j' v hvj').1; have := hoth_le2 j' hji; omega
              obtain ⟨s, hs⟩ := card_pos.mp hpos
              exact hvno s (mem_insert_of_mem (mem_inter.mp hs).2) ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm
          have habs := cds_absorption G hConn D ⟨w, mem_insert_self _ _⟩ hD_conn
          have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
          have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
          push_cast at h10r
          have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
          linarith
        · obtain ⟨u, hu_z⟩ := card_pos.mp (by
            by_contra h0
            obtain ⟨s₀, hs₀S⟩ := card_pos.mp (by omega : 0 < S.card)
            obtain ⟨wk⟩ := hConn z s₀
            cases wk with
            | nil => exact hzS hs₀S
            | @cons _ y _ hadj _ => exact h0 (card_pos.mpr ⟨y, (G.mem_neighborFinset z y).mpr hadj⟩) :
            0 < (G.neighborFinset z).card)
          have hzu : G.Adj z u := (G.mem_neighborFinset z u).mp hu_z
          rcases hpart u with rfl | huS | ⟨j₀, huj₀⟩
          · exact absurd hzu (G.irrefl)
          · let D := insert w₁ S
            have hD_c : D.card = 6 := by rw [card_insert_of_notMem (mem_filter.mp hw₁).2.1.2, hScard]
            have hD_conn : (G.induce (D : Set V)).Connected := connected_insert_star G w₁ S hw₁_S
            let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
            have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
              have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
              rcases hpart v with rfl | hvS | ⟨j', hvj'⟩
              · exact hvno u (mem_insert_of_mem huS) hzu.symm
              · exact hvnotD (mem_insert_of_mem hvS)
              · have hpos : 0 < (G.neighborFinset v ∩ S).card := by
                  by_cases hji : j' = i_big; exact Nat.pos_of_ne_zero (hex_r0 v (hji ▸ hvj'))
                  have := (hdegS_lb j' v hvj').1; have := hoth_le2 j' hji; omega
                obtain ⟨s, hs⟩ := card_pos.mp hpos
                exact hvno s (mem_insert_of_mem (mem_inter.mp hs).2) ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm
            have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
            have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
            have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
            push_cast at h10r
            have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
            linarith
          · have hpos_u : 0 < (G.neighborFinset u ∩ S).card := by
              by_cases hji : j₀ = i_big; exact Nat.pos_of_ne_zero (hex_r0 u (hji ▸ huj₀))
              have := (hdegS_lb j₀ u huj₀).1; have := hoth_le2 j₀ hji; omega
            obtain ⟨s₀, hs₀⟩ := card_pos.mp hpos_u
            have hs₀S := (mem_inter.mp hs₀).2
            have hus₀ := (G.mem_neighborFinset u s₀).mp (mem_inter.mp hs₀).1
            let D := insert u (insert w₁ S)
            have hD_c : D.card ≤ 7 := (card_insert_le _ _).trans (Nat.succ_le_succ (by rw [card_insert_of_notMem (mem_filter.mp hw₁).2.1.2, hScard]))
            have hD_conn : (G.induce (D : Set V)).Connected :=
              connected_insert_of_adj G (insert w₁ S) (connected_insert_star G w₁ S hw₁_S) u s₀ (mem_insert_of_mem hs₀S) hus₀.symm
            let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
            have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
              have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
              rcases hpart v with rfl | hvS | ⟨j', hvj'⟩
              · exact hvno u (mem_insert_self _ _) hzu.symm
              · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem hvS))
              · have hpos : 0 < (G.neighborFinset v ∩ S).card := by
                  by_cases hji : j' = i_big; exact Nat.pos_of_ne_zero (hex_r0 v (hji ▸ hvj'))
                  have := (hdegS_lb j' v hvj').1; have := hoth_le2 j' hji; omega
                obtain ⟨s, hs⟩ := card_pos.mp hpos
                exact hvno s (mem_insert_of_mem (mem_insert_of_mem (mem_inter.mp hs).2)) ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm
            have habs := cds_absorption G hConn D ⟨w₁, mem_insert_of_mem (mem_insert_self _ _)⟩ hD_conn
            have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
            have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
            push_cast at h10r
            have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
            linarith
    · push Not at hex_2
      have hall1 : ∀ j ≠ i_big, (fib j).card = 1 := fun j hj => by have := hfib_pos j; have := hoth_le2 j hj; have := hex_2 j hj; omega
      have hfib_eq : (fib i_big).card = Δ - 1 := by
        have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i_big)
        have hc5 : ∑ t ∈ Finset.univ.erase i_big, (fib t).card = 5 := by
          calc ∑ t ∈ Finset.univ.erase i_big, (fib t).card = ∑ _t ∈ Finset.univ.erase i_big, 1 := sum_congr rfl fun t ht => hall1 t (mem_erase.mp ht).1
            _ = 5 := by rw [sum_const, card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin]; norm_num
        omega
      have hsing_S' : ∀ j ≠ i_big, ∀ w ∈ fib j, ∀ s ∈ S, G.Adj w s := fun j hj w hw s hs => by
        obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hw).2
        have hj1 : (fib j).card = 1 := hall1 j hj
        by_cases hwz_adj : G.Adj z w
        · -- w ~ z : the singleton misses (at most) one vertex of S; build a size-Δ CDS
          have hfib_j_eq : fib j = {w} :=
            (eq_of_subset_of_card_le (singleton_subset_iff.mpr hw) (by rw [hj1, card_singleton])).symm
          have hNw_sub : G.neighborFinset w ⊆ insert z S := fun x hx => by
            have hadj := (G.mem_neighborFinset w x).mp hx
            by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
            by_cases hxS : x ∈ S; exact mem_insert_of_mem hxS
            exfalso
            have hxi : x ∈ fib j := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
              (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩
            rw [hfib_j_eq, mem_singleton] at hxi
            exact hadj.ne hxi.symm
          have hNw_eq : G.neighborFinset w = insert z (G.neighborFinset w ∩ S) := by
            apply Finset.Subset.antisymm
            · intro x hx
              rcases mem_insert.mp (hNw_sub hx) with hxz | hxS
              · rw [hxz]; exact mem_insert_self _ _
              · exact mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩)
            · intro x hx
              rcases mem_insert.mp hx with hxz | hxint
              · rw [hxz]; exact (G.mem_neighborFinset w z).mpr hwz_adj.symm
              · exact (mem_inter.mp hxint).1
          have hz_nint : z ∉ G.neighborFinset w ∩ S := fun h => hzS (mem_inter.mp h).2
          have hcard_int : (G.neighborFinset w ∩ S).card = G.degree w - 1 := by
            have hc := congrArg Finset.card hNw_eq
            rw [card_insert_of_notMem hz_nint, G.card_neighborFinset_eq_degree] at hc
            omega
          have hdegw : 5 ≤ G.degree w := hrest w hwz
          have hS_int_bounds : 4 ≤ (G.neighborFinset w ∩ S).card ∧ (G.neighborFinset w ∩ S).card ≤ 5 := by
            constructor
            · have hb := (hdegS_lb j w hw).1; rw [hj1] at hb; omega
            · exact (card_le_card (inter_subset_right : G.neighborFinset w ∩ S ⊆ S)).trans (by omega)
          have hwS_full : (G.neighborFinset w ∩ S).card = 5 := by
            by_contra hne5
            have hS_int4 : (G.neighborFinset w ∩ S).card = 4 := by omega
            have hsdiff : 0 < (S \ (G.neighborFinset w ∩ S)).card := by
              rw [card_sdiff_of_subset (inter_subset_right : G.neighborFinset w ∩ S ⊆ S), hS_int4, hScard]; omega
            obtain ⟨s_star, hs_star⟩ := card_pos.mp hsdiff
            have hs_starS : s_star ∈ S := (mem_sdiff.mp hs_star).1
            have hs_star_nw : s_star ∉ G.neighborFinset w := fun h =>
              (mem_sdiff.mp hs_star).2 (mem_inter.mpr ⟨h, hs_starS⟩)
            let U : Finset V := S.erase s_star
            have hU_card : U.card = 4 := by rw [card_erase_of_mem hs_starS, hScard]
            have hNw_int_eq : G.neighborFinset w ∩ S = U := by
              have hsub : G.neighborFinset w ∩ S ⊆ U := fun x hx =>
                mem_erase.mpr ⟨fun h => hs_star_nw (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
              exact eq_of_subset_of_card_le hsub (by rw [hS_int4, hU_card])
            have hNw_eq2 : G.neighborFinset w = insert z U := by rw [hNw_eq, hNw_int_eq]
            have hwU : ∀ u ∈ U, G.Adj w u := fun u hu =>
              (G.mem_neighborFinset w u).mp (hNw_eq2.symm ▸ mem_insert_of_mem hu)
            have hwz_adj' : G.Adj w z := hwz_adj.symm
            have hS_fib_disj : Disjoint S (fib i_big) := Finset.disjoint_left.mpr fun x hxS hxF =>
              (Finset.disjoint_left.mp hdisj_zS) (mem_biUnion.mpr ⟨i_big, mem_univ i_big, hxF⟩) (mem_insert_of_mem hxS)
            have close_cds : ∀ D : Finset V, D.Nonempty → D.card ≤ Δ → (G.induce (D : Set V)).Connected →
                (∀ v, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) → False := fun D hDne hDc hDconn hDdom => by
              let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
              have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
                have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
                have hvno := (mem_filter.mp hv).2
                rcases hDdom v with hvD | ⟨d, hdD, hdv⟩
                · exact hvnotD hvD
                · exact hvno d hdD hdv
              have habs := cds_absorption G hConn D hDne hDconn
              have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
              have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
              push_cast at h10r
              have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
              linarith
            let A : Finset V := insert z (insert w U)
            have hzA : z ∈ A := by dsimp only [A]; exact mem_insert_self _ _
            have hwA : w ∈ A := by dsimp only [A]; exact mem_insert_of_mem (mem_insert_self _ _)
            have hU_sub_A : U ⊆ A := by dsimp only [A]; intro u hu; exact mem_insert_of_mem (mem_insert_of_mem hu)
            have hA_conn : (G.induce (A : Set V)).Connected := by
              dsimp only [A]
              exact connected_insert_of_adj G (insert w U) (connected_insert_star G w U hwU) z w
                (mem_insert_self w U) hwz_adj'
            by_cases hΔ7 : Δ = 7
            · exact sock_d7 fib hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb hfull_of_S5 hS_sub_cov hex_i1 i_big hfib_big hΔ67 S1 hS1_ge4 hoth_le2 hex_2 hall1 hfib_eq j hj w hw s hs hwz hwS ⟨_, hfw⟩ hj1 hwz_adj hfib_j_eq hNw_sub hNw_eq hz_nint hcard_int hdegw hS_int_bounds hne5 hS_int4 hsdiff s_star hs_star hs_starS hs_star_nw U hU_card hNw_int_eq hNw_eq2 hwU hwz_adj' hS_fib_disj close_cds A hzA hwA hU_sub_A hA_conn hΔ7
            · -- Δ = 6 (fib i_big = 5)
              have hfib6 : Δ = 6 := by omega
              have hfib5 : (fib i_big).card = 5 := by rw [hfib_eq, hfib6]
              have hS_eq : S = insert s_star U := (Finset.insert_erase hs_starS).symm
              have hU_sub_S : U ⊆ S := fun t ht => (mem_erase.mp ht).2
              -- every big-fibre vertex hits S, or is z-universal in the big fibre
              have hfib_hit : ∀ u ∈ fib i_big, (∃ t ∈ S, G.Adj u t) ∨
                  (G.Adj z u ∧ ∀ u' ∈ fib i_big, u' ≠ u → G.Adj u u') := by
                intro u huF
                by_cases huS : ∃ t ∈ S, G.Adj u t
                · exact Or.inl huS
                · right
                  obtain ⟨⟨huz_ne, huS_ne⟩, hfu⟩ := (mem_filter.mp huF).2
                  have huz : G.Adj z u := by
                    by_contra hnz
                    have hb := (hdegS_lb i_big u huF).2 hnz
                    rw [hfib5] at hb
                    have h0 : (G.neighborFinset u ∩ S).card = 0 := by
                      rw [Finset.card_eq_zero]
                      apply eq_empty_iff_forall_notMem.mpr
                      intro t ht; exact huS ⟨t, (mem_inter.mp ht).2, (G.mem_neighborFinset u t).mp (mem_inter.mp ht).1⟩
                    omega
                  refine ⟨huz, fun u' hu'F hu'ne => ?_⟩
                  have hsub : G.neighborFinset u ⊆ (fib i_big).erase u ∪ {z} := fun x hx => by
                    have hux := (G.mem_neighborFinset u x).mp hx
                    by_cases hxz : x = z; exact mem_union_right _ (mem_singleton.mpr hxz)
                    by_cases hxS : x ∈ S
                    · exfalso; exact huS ⟨x, hxS, hux⟩
                    · exact mem_union_left _ (mem_erase.mpr ⟨hux.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
                        (hno ⟨u, huz_ne, huS_ne⟩ ⟨x, hxz, hxS⟩ hux).symm.trans hfu⟩⟩)
                  have hle : ((fib i_big).erase u ∪ {z}).card ≤ (G.neighborFinset u).card := by
                    have h1 := card_union_le ((fib i_big).erase u) ({z} : Finset V)
                    rw [card_erase_of_mem huF, hfib5, card_singleton] at h1
                    have hdeg := hrest u huz_ne
                    rw [← G.card_neighborFinset_eq_degree] at hdeg
                    omega
                  have heq := eq_of_subset_of_card_le hsub hle
                  have hu'er : u' ∈ (fib i_big).erase u := mem_erase.mpr ⟨hu'ne, hu'F⟩
                  have hu'N : u' ∈ G.neighborFinset u := heq ▸ mem_union_left _ hu'er
                  exact (G.mem_neighborFinset u u').mp hu'N
              -- singletons hit ≥3 vertices of U, and still hit after dropping 1 or 2
              have hsing_U3 : ∀ {i}, i ≠ i_big → ∀ v ∈ fib i, 3 ≤ (G.neighborFinset v ∩ U).card :=
                fun {i} hii v hvi => by
                  have hb := (hdegS_lb i v hvi).1
                  have hi1 : (fib i).card = 1 := hall1 i hii
                  have hsub : G.neighborFinset v ∩ U = (G.neighborFinset v ∩ S).erase s_star := by
                    ext x; simp only [mem_inter, mem_erase, U]; tauto
                  rw [hsub]
                  by_cases hs0 : s_star ∈ G.neighborFinset v ∩ S
                  · rw [card_erase_of_mem hs0]; omega
                  · rw [erase_eq_of_notMem hs0]; omega
              have hsing_U_drop1 : ∀ {i}, i ≠ i_big → ∀ v ∈ fib i, ∀ s' ∈ U,
                  0 < (G.neighborFinset v ∩ (U.erase s')).card :=
                fun {i} hii v hvi s' hs'U => by
                  have h3 := hsing_U3 hii v hvi
                  have hsub : G.neighborFinset v ∩ (U.erase s') = (G.neighborFinset v ∩ U).erase s' := by
                    ext x; simp only [mem_inter, mem_erase]; tauto
                  rw [hsub]
                  by_cases hs0 : s' ∈ G.neighborFinset v ∩ U
                  · rw [card_erase_of_mem hs0]; omega
                  · rw [erase_eq_of_notMem hs0]; omega
              have hsing_U_drop2 : ∀ {i}, i ≠ i_big → ∀ v ∈ fib i, ∀ s' ∈ U, ∀ s'' ∈ U, s' ≠ s'' →
                  0 < (G.neighborFinset v ∩ ((U.erase s').erase s'')).card :=
                fun {i} hii v hvi s' hs'U s'' hs''U hne => by
                  have h3 := hsing_U3 hii v hvi
                  have hsub : G.neighborFinset v ∩ ((U.erase s').erase s'') = ((G.neighborFinset v ∩ U).erase s').erase s'' := by
                    ext x; simp only [mem_inter, mem_erase]; tauto
                  rw [hsub]
                  have h1 : (G.neighborFinset v ∩ U).card - 1 ≤ ((G.neighborFinset v ∩ U).erase s').card := by
                    by_cases hs1 : s' ∈ G.neighborFinset v ∩ U
                    · rw [card_erase_of_mem hs1]
                    · rw [erase_eq_of_notMem hs1]; omega
                  have h2 : ((G.neighborFinset v ∩ U).erase s').card - 1 ≤ (((G.neighborFinset v ∩ U).erase s').erase s'').card := by
                    by_cases hs2 : s'' ∈ (G.neighborFinset v ∩ U).erase s'
                    · rw [card_erase_of_mem hs2]
                    · rw [erase_eq_of_notMem hs2]; omega
                  omega
              by_cases hstar_A : ∃ a ∈ A, G.Adj s_star a
              · -- Case 1: s_star ~ A
                by_cases hs_star_U : ∃ u' ∈ U, G.Adj s_star u'
                · -- 1a: s_star ~ U
                  by_cases hall_S : ∀ u ∈ fib i_big, ∃ t ∈ S, G.Adj u t
                  · -- no Z vertex: D = {w} ∪ S
                    let D : Finset V := insert w S
                    have hD_c : D.card ≤ Δ := by
                      dsimp only [D]
                      have h1 := card_insert_le w S
                      omega
                    have hD_conn : (G.induce (D : Set V)).Connected := by
                      dsimp only [D]
                      rw [hS_eq, Finset.insert_comm]
                      obtain ⟨u', hu'U, hsu'⟩ := hs_star_U
                      exact connected_insert_of_adj G (insert w U) (connected_insert_star G w U hwU)
                        s_star u' (mem_insert_of_mem hu'U) hsu'.symm
                    have hwD : w ∈ D := by dsimp only [D]; exact mem_insert_self _ _
                    have hS_sub_D : S ⊆ D := by dsimp only [D]; intro t ht; exact mem_insert_of_mem ht
                    have hDdom : ∀ v, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := fun v => by
                      rcases hpart v with rfl | hvS | ⟨i, hvi⟩
                      · exact Or.inr ⟨w, hwD, hwz_adj'⟩
                      · exact Or.inl (hS_sub_D hvS)
                      · by_cases hii : i = i_big
                        · have hvi_big : v ∈ fib i_big := hii ▸ hvi
                          obtain ⟨t, htS, hvt⟩ := hall_S v hvi_big
                          exact Or.inr ⟨t, hS_sub_D htS, hvt.symm⟩
                        · have h3 := hsing_U3 hii v hvi
                          obtain ⟨t, ht⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ U).card)
                          exact Or.inr ⟨t, hS_sub_D (hU_sub_S (mem_inter.mp ht).2), ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1).symm⟩
                    exact close_cds D ⟨w, hwD⟩ hD_c hD_conn hDdom
                  · -- ∃ Z vertex zz
                    push_neg at hall_S
                    obtain ⟨zz, hzzF, hzz_nS⟩ := hall_S
                    have hzz_nS' : ¬ ∃ t ∈ S, G.Adj zz t := fun h => by
                      rcases h with ⟨t, htS, hzt⟩; exact hzz_nS t htS hzt
                    have hzz := (hfib_hit zz hzzF).resolve_left hzz_nS'
                    obtain ⟨u₀, hu₀U, hsu₀⟩ := hs_star_U
                    have hU_erase_ne : 0 < (U.erase u₀).card := by rw [card_erase_of_mem hu₀U, hU_card]; omega
                    obtain ⟨s', hs'U⟩ := card_pos.mp hU_erase_ne
                    let D : Finset V := insert zz (insert z (insert w (U.erase s')))
                    have hD_c : D.card ≤ Δ := by
                      dsimp only [D]
                      have h1 := card_insert_le zz (insert z (insert w (U.erase s')))
                      have h2 := card_insert_le z (insert w (U.erase s'))
                      have h3 := card_insert_le w (U.erase s')
                      have h4 : (U.erase s').card ≤ 3 := by rw [card_erase_of_mem (mem_erase.mp hs'U).2, hU_card]
                      omega
                    have hD_conn : (G.induce (D : Set V)).Connected := by
                      dsimp only [D]
                      have hwU' : ∀ t ∈ U.erase s', G.Adj w t := fun t ht => hwU t (mem_erase.mp ht).2
                      have h0 := connected_insert_star G w (U.erase s') hwU'
                      have h1 := connected_insert_of_adj G (insert w (U.erase s')) h0 z w
                        (mem_insert_self w (U.erase s')) hwz_adj'
                      exact connected_insert_of_adj G (insert z (insert w (U.erase s'))) h1 zz z
                        (mem_insert_self z (insert w (U.erase s'))) hzz.1
                    have hzzD : zz ∈ D := by dsimp only [D]; exact mem_insert_self zz (insert z (insert w (U.erase s')))
                    have hzD : z ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_self z (insert w (U.erase s')))
                    have hwD : w ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self w (U.erase s')))
                    have hUer_sub_D : U.erase s' ⊆ D := by
                      dsimp only [D]; intro t ht; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem ht))
                    have hDdom : ∀ v, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := fun v => by
                      rcases hpart v with rfl | hvS | ⟨i, hvi⟩
                      · exact Or.inl hzD
                      · by_cases hvs : v = s_star
                        · have hu₀D : u₀ ∈ D := hUer_sub_D (mem_erase.mpr ⟨(mem_erase.mp hs'U).1.symm, hu₀U⟩)
                          exact Or.inr ⟨u₀, hu₀D, hvs ▸ hsu₀.symm⟩
                        · by_cases hvs' : v = s'
                          · exact Or.inr ⟨w, hwD, hvs' ▸ (hwU s' (mem_erase.mp hs'U).2)⟩
                          · exact Or.inl (hUer_sub_D (mem_erase.mpr ⟨hvs', mem_erase.mpr ⟨hvs, hvS⟩⟩))
                      · by_cases hii : i = i_big
                        · have hvi_big : v ∈ fib i_big := hii ▸ hvi
                          by_cases hvzz : v = zz
                          · exact Or.inl (hvzz ▸ hzzD)
                          · exact Or.inr ⟨zz, hzzD, hzz.2 v hvi_big hvzz⟩
                        · have h1 := hsing_U_drop1 hii v hvi s' (mem_erase.mp hs'U).2
                          obtain ⟨t, ht⟩ := card_pos.mp h1
                          exact Or.inr ⟨t, hUer_sub_D (mem_inter.mp ht).2, ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1).symm⟩
                    exact close_cds D ⟨zz, hzzD⟩ hD_c hD_conn hDdom
                · -- 1b: s_star ≁ U; from hstar_A get s_star ~ z
                  have hs_star_z : G.Adj s_star z := by
                    obtain ⟨a, haA, hsa⟩ := hstar_A
                    rcases mem_insert.mp haA with haz | hawU
                    · exact haz ▸ hsa
                    · rcases mem_insert.mp hawU with haw | haU
                      · exact False.elim (hs_star_nw ((G.mem_neighborFinset w s_star).mpr (haw ▸ hsa).symm))
                      · exact False.elim (hs_star_U ⟨a, haU, hsa⟩)
                  by_cases hB0 : ∀ u ∈ fib i_big, G.Adj z u ∨ ∃ s' ∈ U, G.Adj u s'
                  · -- no B vertex: D = A
                    let D : Finset V := A
                    have hD_c : D.card ≤ Δ := by
                      dsimp only [D, A]
                      have h1 := card_insert_le z (insert w U)
                      have h2 := card_insert_le w U
                      have h3 : U.card ≤ 4 := by rw [hU_card]
                      omega
                    have hD_conn : (G.induce (D : Set V)).Connected := by simpa [D] using hA_conn
                    have hzD : z ∈ D := by dsimp only [D]; exact hzA
                    have hwD : w ∈ D := by dsimp only [D]; exact hwA
                    have hU_sub_D : U ⊆ D := by dsimp only [D]; intro t ht; exact hU_sub_A ht
                    have hDdom : ∀ v, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := fun v => by
                      rcases hpart v with rfl | hvS | ⟨i, hvi⟩
                      · exact Or.inl hzD
                      · by_cases hvs : v = s_star
                        · exact Or.inr ⟨z, hzD, hvs ▸ hs_star_z.symm⟩
                        · exact Or.inl (hU_sub_D (mem_erase.mpr ⟨hvs, hvS⟩))
                      · by_cases hii : i = i_big
                        · have hvi_big : v ∈ fib i_big := hii ▸ hvi
                          rcases hB0 v hvi_big with hvz | ⟨s', hs'U, hvs'⟩
                          · exact Or.inr ⟨z, hzD, hvz⟩
                          · exact Or.inr ⟨s', hU_sub_D hs'U, hvs'.symm⟩
                        · have h3 := hsing_U3 hii v hvi
                          obtain ⟨t, ht⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ U).card)
                          exact Or.inr ⟨t, hU_sub_D (mem_inter.mp ht).2, ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1).symm⟩
                    exact close_cds D ⟨z, hzD⟩ hD_c hD_conn hDdom
                  · -- ∃ B vertex b
                    push_neg at hB0
                    obtain ⟨b, hbF, hb_nz, hb_nU⟩ := hB0
                    have hb_sstar : G.Adj b s_star := by
                      rcases hfib_hit b hbF with ⟨t, htS, hbt⟩ | hbz
                      · have hts : t = s_star := by
                          by_cases hts0 : t = s_star; exact hts0
                          exfalso; exact hb_nU t (mem_erase.mpr ⟨hts0, htS⟩) hbt
                        exact hts ▸ hbt
                      · exact False.elim (hb_nz hbz.1)
                    have hb_univ : ∀ u ∈ fib i_big, u ≠ b → G.Adj b u := by
                      intro u huF hu_b
                      have hsub : G.neighborFinset b ⊆ (fib i_big).erase b ∪ {s_star} := fun x hx => by
                        have hbx := (G.mem_neighborFinset b x).mp hx
                        by_cases hxs : x = s_star; exact mem_union_right _ (mem_singleton.mpr hxs)
                        by_cases hxz : x = z; exact False.elim (hb_nz (hxz ▸ hbx.symm))
                        by_cases hxS : x ∈ S
                        · have hxU : x ∈ U := mem_erase.mpr ⟨hxs, hxS⟩
                          exact False.elim (hb_nU x hxU hbx)
                        · obtain ⟨⟨hbz, hbS⟩, hfb⟩ := (mem_filter.mp hbF).2
                          exact mem_union_left _ (mem_erase.mpr ⟨hbx.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
                            (hno ⟨b, hbz, hbS⟩ ⟨x, hxz, hxS⟩ hbx).symm.trans hfb⟩⟩)
                      have hle : ((fib i_big).erase b ∪ {s_star}).card ≤ (G.neighborFinset b).card := by
                        have h1 := card_union_le ((fib i_big).erase b) ({s_star} : Finset V)
                        rw [card_erase_of_mem hbF, hfib5, card_singleton] at h1
                        obtain ⟨⟨hbz, hbS⟩, hfb⟩ := (mem_filter.mp hbF).2
                        have hdeg := hrest b hbz
                        rw [← G.card_neighborFinset_eq_degree] at hdeg
                        omega
                      have heq := eq_of_subset_of_card_le hsub hle
                      have hu_er : u ∈ (fib i_big).erase b := mem_erase.mpr ⟨hu_b, huF⟩
                      have huN : u ∈ G.neighborFinset b := heq ▸ mem_union_left _ hu_er
                      exact (G.mem_neighborFinset b u).mp huN
                    have hU_pos : 0 < U.card := by rw [hU_card]; omega
                    obtain ⟨s', hs'U⟩ := card_pos.mp hU_pos
                    have hU_er_pos : 0 < (U.erase s').card := by rw [card_erase_of_mem hs'U, hU_card]; omega
                    obtain ⟨s'', hs''U⟩ := card_pos.mp hU_er_pos
                    have hs's'' : s' ≠ s'' := (mem_erase.mp hs''U).1.symm
                    let D : Finset V := insert b (insert s_star (insert z (insert w ((U.erase s').erase s''))))
                    have hD_c : D.card ≤ Δ := by
                      dsimp only [D]
                      have h1 := card_insert_le b (insert s_star (insert z (insert w ((U.erase s').erase s''))))
                      have h2 := card_insert_le s_star (insert z (insert w ((U.erase s').erase s'')))
                      have h3 := card_insert_le z (insert w ((U.erase s').erase s''))
                      have h4 := card_insert_le w ((U.erase s').erase s'')
                      have h5 : ((U.erase s').erase s'').card ≤ 2 := by
                        rw [card_erase_of_mem hs''U, card_erase_of_mem hs'U, hU_card]
                      omega
                    have hD_conn : (G.induce (D : Set V)).Connected := by
                      dsimp only [D]
                      have hwU' : ∀ t ∈ (U.erase s').erase s'', G.Adj w t := fun t ht =>
                        hwU t ((mem_erase.mp (mem_erase.mp ht).2).2)
                      have h0 := connected_insert_star G w ((U.erase s').erase s'') hwU'
                      have h1 := connected_insert_of_adj G (insert w ((U.erase s').erase s'')) h0 z w
                        (mem_insert_self w ((U.erase s').erase s'')) hwz_adj'
                      have h2 := connected_insert_of_adj G (insert z (insert w ((U.erase s').erase s''))) h1 s_star z
                        (mem_insert_self z (insert w ((U.erase s').erase s''))) hs_star_z.symm
                      exact connected_insert_of_adj G (insert s_star (insert z (insert w ((U.erase s').erase s'')))) h2 b s_star
                        (mem_insert_self s_star (insert z (insert w ((U.erase s').erase s'')))) hb_sstar.symm
                    have hbD : b ∈ D := by dsimp only [D]; exact mem_insert_self b (insert s_star (insert z (insert w ((U.erase s').erase s''))))
                    have hs_starD : s_star ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_self s_star (insert z (insert w ((U.erase s').erase s''))))
                    have hzD : z ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self z (insert w ((U.erase s').erase s''))))
                    have hwD : w ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self w ((U.erase s').erase s''))))
                    have hUer_sub_D : (U.erase s').erase s'' ⊆ D := by
                      dsimp only [D]; intro t ht; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem ht)))
                    have hDdom : ∀ v, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := fun v => by
                      rcases hpart v with rfl | hvS | ⟨i, hvi⟩
                      · exact Or.inl hzD
                      · by_cases hvs : v = s_star
                        · exact Or.inl (hvs ▸ hs_starD)
                        · by_cases hvs' : v = s'
                          · exact Or.inr ⟨w, hwD, hvs' ▸ (hwU s' hs'U)⟩
                          · by_cases hvs'' : v = s''
                            · exact Or.inr ⟨w, hwD, hvs'' ▸ (hwU s'' (mem_erase.mp hs''U).2)⟩
                            · exact Or.inl (hUer_sub_D (mem_erase.mpr ⟨hvs'', mem_erase.mpr ⟨hvs', mem_erase.mpr ⟨hvs, hvS⟩⟩⟩))
                      · by_cases hii : i = i_big
                        · have hvi_big : v ∈ fib i_big := hii ▸ hvi
                          by_cases hvb : v = b
                          · exact Or.inl (hvb ▸ hbD)
                          · exact Or.inr ⟨b, hbD, hb_univ v hvi_big hvb⟩
                        · have h1 := hsing_U_drop2 hii v hvi s' hs'U s'' (mem_erase.mp hs''U).2 hs's''
                          obtain ⟨t, ht⟩ := card_pos.mp h1
                          exact Or.inr ⟨t, hUer_sub_D (mem_inter.mp ht).2, ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1).symm⟩
                    exact close_cds D ⟨b, hbD⟩ hD_c hD_conn hDdom
              · -- Case 2: s_star ≁ A
                have hs_star_nz : ¬ G.Adj s_star z := by intro h; exact hstar_A ⟨z, hzA, h⟩
                have hs_star_nw : ¬ G.Adj s_star w := by intro h; exact hstar_A ⟨w, hwA, h⟩
                have hs_star_nU : ∀ u ∈ U, ¬ G.Adj s_star u := fun u hu => by intro h; exact hstar_A ⟨u, hU_sub_A hu, h⟩
                by_cases hstar_all_fib : ∀ x, G.Adj s_star x → x ∈ fib i_big
                · -- 2a: all s_star-neighbours lie in the big fibre
                  have hs_star_ne_z : s_star ≠ z := fun h => hzS (h ▸ hs_starS)
                  have hdeg_sstar := hrest s_star hs_star_ne_z
                  rw [← G.card_neighborFinset_eq_degree] at hdeg_sstar
                  have hN_sstar_sub : G.neighborFinset s_star ⊆ fib i_big := fun x hx =>
                    hstar_all_fib x ((G.mem_neighborFinset s_star x).mp hx)
                  have hN_sstar_eq : G.neighborFinset s_star = fib i_big :=
                    eq_of_subset_of_card_le hN_sstar_sub (by rw [hfib5]; omega)
                  have hstar_all_big : ∀ u ∈ fib i_big, G.Adj s_star u := fun u hu =>
                    (G.mem_neighborFinset s_star u).mp (hN_sstar_eq ▸ hu)
                  by_cases hex_uA : ∃ u ∈ fib i_big, G.Adj z u ∨ ∃ s' ∈ U, G.Adj u s'
                  · -- 2a(i): pick u₀ hitting {z}∪U; s_star dominates all of the big fibre
                    obtain ⟨u₀, hu₀F, hz_or_U⟩ := hex_uA
                    have hu₀_sstar : G.Adj s_star u₀ := hstar_all_big u₀ hu₀F
                    rcases hz_or_U with hu₀z | ⟨u₁, hu₁U, hu₀u₁⟩
                    · -- u₀ ~ z
                      have hU_pos : 0 < U.card := by rw [hU_card]; omega
                      obtain ⟨s', hs'U⟩ := card_pos.mp hU_pos
                      have hU_er_pos : 0 < (U.erase s').card := by rw [card_erase_of_mem hs'U, hU_card]; omega
                      obtain ⟨s'', hs''U⟩ := card_pos.mp hU_er_pos
                      let D : Finset V := insert s_star (insert u₀ (insert z (insert w ((U.erase s').erase s''))))
                      have hD_c : D.card ≤ Δ := by
                        dsimp only [D]
                        have h1 := card_insert_le s_star (insert u₀ (insert z (insert w ((U.erase s').erase s''))))
                        have h2 := card_insert_le u₀ (insert z (insert w ((U.erase s').erase s'')))
                        have h3 := card_insert_le z (insert w ((U.erase s').erase s''))
                        have h4 := card_insert_le w ((U.erase s').erase s'')
                        have h5 : ((U.erase s').erase s'').card ≤ 2 := by rw [card_erase_of_mem hs''U, card_erase_of_mem hs'U, hU_card]
                        omega
                      have hD_conn : (G.induce (D : Set V)).Connected := by
                        dsimp only [D]
                        have hwU' : ∀ t ∈ (U.erase s').erase s'', G.Adj w t := fun t ht => hwU t ((mem_erase.mp (mem_erase.mp ht).2).2)
                        have h0 := connected_insert_star G w ((U.erase s').erase s'') hwU'
                        have h1 := connected_insert_of_adj G (insert w ((U.erase s').erase s'')) h0 z w
                          (mem_insert_self w ((U.erase s').erase s'')) hwz_adj'
                        have h2 := connected_insert_of_adj G (insert z (insert w ((U.erase s').erase s''))) h1 u₀ z
                          (mem_insert_self z (insert w ((U.erase s').erase s''))) hu₀z
                        exact connected_insert_of_adj G (insert u₀ (insert z (insert w ((U.erase s').erase s'')))) h2 s_star u₀
                          (mem_insert_self u₀ (insert z (insert w ((U.erase s').erase s'')))) hu₀_sstar.symm
                      have hs_starD : s_star ∈ D := by dsimp only [D]; exact mem_insert_self _ _
                      have hu₀D : u₀ ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_self _ _)
                      have hzD : z ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
                      have hwD : w ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
                      have hUer_sub_D : (U.erase s').erase s'' ⊆ D := by
                        dsimp only [D]; intro t ht; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem ht)))
                      have hDdom : ∀ v, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := fun v => by
                        rcases hpart v with rfl | hvS | ⟨i, hvi⟩
                        · exact Or.inl hzD
                        · by_cases hvs : v = s_star
                          · exact Or.inl (hvs ▸ hs_starD)
                          · by_cases hvs' : v = s'
                            · exact Or.inr ⟨w, hwD, hvs' ▸ (hwU s' hs'U)⟩
                            · by_cases hvs'' : v = s''
                              · exact Or.inr ⟨w, hwD, hvs'' ▸ (hwU s'' (mem_erase.mp hs''U).2)⟩
                              · exact Or.inl (hUer_sub_D (mem_erase.mpr ⟨hvs'', mem_erase.mpr ⟨hvs', mem_erase.mpr ⟨hvs, hvS⟩⟩⟩))
                        · by_cases hii : i = i_big
                          · have hvi_big : v ∈ fib i_big := hii ▸ hvi
                            exact Or.inr ⟨s_star, hs_starD, hstar_all_big v hvi_big⟩
                          · have h1 := hsing_U_drop2 hii v hvi s' hs'U s'' (mem_erase.mp hs''U).2 ((mem_erase.mp hs''U).1.symm)
                            obtain ⟨t, ht⟩ := card_pos.mp h1
                            exact Or.inr ⟨t, hUer_sub_D (mem_inter.mp ht).2, ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1).symm⟩
                      exact close_cds D ⟨s_star, hs_starD⟩ hD_c hD_conn hDdom
                    · -- u₀ ~ u₁ ∈ U
                      have hU_er_pos : 0 < (U.erase u₁).card := by rw [card_erase_of_mem hu₁U, hU_card]; omega
                      obtain ⟨s', hs'U⟩ := card_pos.mp hU_er_pos
                      have hs'U' : s' ∈ U := (mem_erase.mp hs'U).2
                      have hs'ne_u₁ : s' ≠ u₁ := (mem_erase.mp hs'U).1
                      have hU_er2_pos : 0 < ((U.erase u₁).erase s').card := by rw [card_erase_of_mem hs'U, card_erase_of_mem hu₁U, hU_card]; omega
                      obtain ⟨s'', hs''U⟩ := card_pos.mp hU_er2_pos
                      have hs''U' : s'' ∈ U := (mem_erase.mp (mem_erase.mp hs''U).2).2
                      have hs''ne_s' : s'' ≠ s' := (mem_erase.mp hs''U).1
                      have hs''ne_u₁ : s'' ≠ u₁ := (mem_erase.mp (mem_erase.mp hs''U).2).1
                      have hs''_in_er_s' : s'' ∈ U.erase s' := mem_erase.mpr ⟨hs''ne_s', hs''U'⟩
                      have hu₁_er : u₁ ∈ (U.erase s').erase s'' := mem_erase.mpr ⟨hs''ne_u₁.symm, mem_erase.mpr ⟨hs'ne_u₁.symm, hu₁U⟩⟩
                      let D : Finset V := insert s_star (insert u₀ (insert z (insert w ((U.erase s').erase s''))))
                      have hD_c : D.card ≤ Δ := by
                        dsimp only [D]
                        have h1 := card_insert_le s_star (insert u₀ (insert z (insert w ((U.erase s').erase s''))))
                        have h2 := card_insert_le u₀ (insert z (insert w ((U.erase s').erase s'')))
                        have h3 := card_insert_le z (insert w ((U.erase s').erase s''))
                        have h4 := card_insert_le w ((U.erase s').erase s'')
                        have h5 : ((U.erase s').erase s'').card ≤ 2 := by rw [card_erase_of_mem hs''_in_er_s', card_erase_of_mem hs'U', hU_card]
                        omega
                      have hD_conn : (G.induce (D : Set V)).Connected := by
                        dsimp only [D]
                        have hwU' : ∀ t ∈ (U.erase s').erase s'', G.Adj w t := fun t ht => hwU t ((mem_erase.mp (mem_erase.mp ht).2).2)
                        have h0 := connected_insert_star G w ((U.erase s').erase s'') hwU'
                        have h1 := connected_insert_of_adj G (insert w ((U.erase s').erase s'')) h0 z w
                          (mem_insert_self w ((U.erase s').erase s'')) hwz_adj'
                        have hu₁D0 : u₁ ∈ insert z (insert w ((U.erase s').erase s'')) :=
                          mem_insert_of_mem (mem_insert_of_mem hu₁_er)
                        have h2 := connected_insert_of_adj G (insert z (insert w ((U.erase s').erase s''))) h1 u₀ u₁ hu₁D0 (hu₀u₁.symm)
                        exact connected_insert_of_adj G (insert u₀ (insert z (insert w ((U.erase s').erase s'')))) h2 s_star u₀
                          (mem_insert_self u₀ (insert z (insert w ((U.erase s').erase s'')))) hu₀_sstar.symm
                      have hs_starD : s_star ∈ D := by dsimp only [D]; exact mem_insert_self _ _
                      have hu₀D : u₀ ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_self _ _)
                      have hzD : z ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
                      have hwD : w ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
                      have hUer_sub_D : (U.erase s').erase s'' ⊆ D := by
                        dsimp only [D]; intro t ht; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem ht)))
                      have hDdom : ∀ v, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := fun v => by
                        rcases hpart v with rfl | hvS | ⟨i, hvi⟩
                        · exact Or.inl hzD
                        · by_cases hvs : v = s_star
                          · exact Or.inl (hvs ▸ hs_starD)
                          · by_cases hvs' : v = s'
                            · exact Or.inr ⟨w, hwD, hvs' ▸ (hwU s' hs'U')⟩
                            · by_cases hvs'' : v = s''
                              · exact Or.inr ⟨w, hwD, hvs'' ▸ (hwU s'' hs''U')⟩
                              · exact Or.inl (hUer_sub_D (mem_erase.mpr ⟨hvs'', mem_erase.mpr ⟨hvs', mem_erase.mpr ⟨hvs, hvS⟩⟩⟩))
                        · by_cases hii : i = i_big
                          · have hvi_big : v ∈ fib i_big := hii ▸ hvi
                            exact Or.inr ⟨s_star, hs_starD, hstar_all_big v hvi_big⟩
                          · have h1 := hsing_U_drop2 hii v hvi s' hs'U' s'' hs''U' hs''ne_s'.symm
                            obtain ⟨t, ht⟩ := card_pos.mp h1
                            exact Or.inr ⟨t, hUer_sub_D (mem_inter.mp ht).2, ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1).symm⟩
                      exact close_cds D ⟨s_star, hs_starD⟩ hD_c hD_conn hDdom
                  · -- 2a(ii): component
                    push_neg at hex_uA
                    let K : Finset V := insert s_star (fib i_big)
                    have hw_nK : w ∉ K := by
                      dsimp only [K]
                      intro h
                      rcases mem_insert.mp h with rfl | hwF
                      · exact hwS hs_starS
                      · exact (Finset.disjoint_left.mp (hfib_disj (mem_univ j) (mem_univ i_big) hj)) hw hwF
                    obtain ⟨a, haK, b, hbnK, hab⟩ :=
                      exists_edge_leaving_k1 G hConn K ⟨s_star, by dsimp only [K]; exact mem_insert_self _ _⟩
                        ⟨w, mem_sdiff.mpr ⟨mem_univ w, hw_nK⟩⟩
                    rcases mem_insert.mp haK with rfl | haF
                    · exact hbnK (by dsimp only [K]; exact mem_insert_of_mem (hstar_all_fib b hab))
                    · rcases hpart b with rfl | hbS | ⟨jb, hbjb⟩
                      · exact (hex_uA a haF).1 hab.symm
                      · by_cases hbs : b = s_star
                        · exact hbnK (by dsimp only [K]; exact hbs ▸ mem_insert_self _ _)
                        · have hbU : b ∈ U := mem_erase.mpr ⟨hbs, hbS⟩
                          exact (hex_uA a haF).2 b hbU hab
                      · by_cases hjb : jb = i_big
                        · exact hbnK (by dsimp only [K]; exact mem_insert_of_mem (hjb ▸ hbjb))
                        · exfalso
                          obtain ⟨⟨haz, haS⟩, hfa⟩ := (mem_filter.mp haF).2
                          obtain ⟨⟨hbz, hbS⟩, hfb⟩ := (mem_filter.mp hbjb).2
                          exact hjb (hfb.symm.trans ((hno ⟨a, haz, haS⟩ ⟨b, hbz, hbS⟩ hab).symm.trans hfa))
                · -- 2b: some s_star-neighbour lies outside the big fibre
                  push_neg at hstar_all_fib
                  obtain ⟨v, hsv, hv_nbig⟩ := hstar_all_fib
                  rcases hpart v with rfl | hvS | ⟨jv, hvjv⟩
                  · exact absurd hsv hs_star_nz
                  · by_cases hvs : v = s_star
                    · exact absurd (hvs ▸ hsv) (G.irrefl)
                    · have hvU : v ∈ U := mem_erase.mpr ⟨hvs, hvS⟩
                      exact absurd hsv (hs_star_nU v hvU)
                  · have hjv_ne : jv ≠ i_big := fun h => hv_nbig (h ▸ hvjv)
                    have hvs : G.Adj v s_star := hsv.symm
                    have hv_U_ge2 : 2 ≤ (G.neighborFinset v ∩ U).card := by
                      have hb := (hdegS_lb jv v hvjv).1
                      have hjv1 : (fib jv).card = 1 := hall1 jv hjv_ne
                      have hsstar_in : s_star ∈ G.neighborFinset v ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset v s_star).mpr hvs, hs_starS⟩
                      have hsub : G.neighborFinset v ∩ U = (G.neighborFinset v ∩ S).erase s_star := by
                        ext x; simp only [mem_inter, mem_erase, U]; tauto
                      rw [hsub, card_erase_of_mem hsstar_in]; omega
                    have hNvU_pos : 0 < (G.neighborFinset v ∩ U).card := by omega
                    obtain ⟨s₁, hs₁⟩ := card_pos.mp hNvU_pos
                    have hs₁U : s₁ ∈ U := (mem_inter.mp hs₁).2
                    have hvs₁ : G.Adj v s₁ := (G.mem_neighborFinset v s₁).mp (mem_inter.mp hs₁).1
                    have hNvU_er : 0 < ((G.neighborFinset v ∩ U).erase s₁).card := by rw [card_erase_of_mem hs₁]; omega
                    obtain ⟨s₂, hs₂⟩ := card_pos.mp hNvU_er
                    have hs₂U : s₂ ∈ U := (mem_inter.mp (mem_erase.mp hs₂).2).2
                    have hvs₂ : G.Adj v s₂ := (G.mem_neighborFinset v s₂).mp (mem_inter.mp (mem_erase.mp hs₂).2).1
                    have hs₁s₂ : s₁ ≠ s₂ := (mem_erase.mp hs₂).1.symm
                    have hsing_U2 : ∀ {i}, i ≠ i_big → ∀ u ∈ fib i, 0 < (G.neighborFinset u ∩ ({s₁, s₂} : Finset V)).card :=
                      fun {i} hii u hui => by
                        have h3 := hsing_U3 hii u hui
                        by_contra h0
                        have hsub : G.neighborFinset u ∩ U ⊆ U \ ({s₁, s₂} : Finset V) := fun s hs =>
                          mem_sdiff.mpr ⟨(mem_inter.mp hs).2, fun h => h0 (card_pos.mpr ⟨s, mem_inter.mpr ⟨(mem_inter.mp hs).1, h⟩⟩)⟩
                        have hsub12 : ({s₁, s₂} : Finset V) ⊆ U := by
                          intro t ht; rw [mem_insert] at ht; rcases ht with h | h
                          · exact h ▸ hs₁U
                          · rw [mem_singleton] at h; exact h ▸ hs₂U
                        have hle := card_le_card hsub
                        have hU_rem : (U \ ({s₁, s₂} : Finset V)).card = 2 := by
                          rw [card_sdiff_of_subset hsub12, hU_card, Finset.card_pair hs₁s₂]
                        omega
                    have hw12 : ∀ t ∈ ({s₁, s₂} : Finset V), G.Adj w t := fun t ht => by
                      rw [mem_insert] at ht; rcases ht with h | h
                      · exact h ▸ hwU s₁ hs₁U
                      · rw [mem_singleton] at h; exact h ▸ hwU s₂ hs₂U
                    by_cases hB : ∃ b ∈ fib i_big, ¬ G.Adj z b ∧ ∀ s' ∈ U, ¬ G.Adj b s'
                    · -- B ≠ ∅
                      obtain ⟨b, hbF, hb_nz, hb_nU⟩ := hB
                      have hb_sstar : G.Adj b s_star := by
                        rcases hfib_hit b hbF with ⟨t, htS, hbt⟩ | hbz
                        · have hts : t = s_star := by
                            by_cases hts0 : t = s_star; exact hts0
                            exfalso; exact hb_nU t (mem_erase.mpr ⟨hts0, htS⟩) hbt
                          exact hts ▸ hbt
                        · exact False.elim (hb_nz hbz.1)
                      have hb_univ : ∀ u ∈ fib i_big, u ≠ b → G.Adj b u := by
                        intro u huF hu_b
                        have hsub : G.neighborFinset b ⊆ (fib i_big).erase b ∪ {s_star} := fun x hx => by
                          have hbx := (G.mem_neighborFinset b x).mp hx
                          by_cases hxs : x = s_star; exact mem_union_right _ (mem_singleton.mpr hxs)
                          by_cases hxz : x = z; exact False.elim (hb_nz (hxz ▸ hbx.symm))
                          by_cases hxS : x ∈ S
                          · have hxU : x ∈ U := mem_erase.mpr ⟨hxs, hxS⟩
                            exact False.elim (hb_nU x hxU hbx)
                          · obtain ⟨⟨hbz, hbS⟩, hfb⟩ := (mem_filter.mp hbF).2
                            exact mem_union_left _ (mem_erase.mpr ⟨hbx.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
                              (hno ⟨b, hbz, hbS⟩ ⟨x, hxz, hxS⟩ hbx).symm.trans hfb⟩⟩)
                        have hle : ((fib i_big).erase b ∪ {s_star}).card ≤ (G.neighborFinset b).card := by
                          have h1 := card_union_le ((fib i_big).erase b) ({s_star} : Finset V)
                          rw [card_erase_of_mem hbF, hfib5, card_singleton] at h1
                          obtain ⟨⟨hbz, hbS⟩, hfb⟩ := (mem_filter.mp hbF).2
                          have hdeg := hrest b hbz
                          rw [← G.card_neighborFinset_eq_degree] at hdeg
                          omega
                        have heq := eq_of_subset_of_card_le hsub hle
                        have hu_er : u ∈ (fib i_big).erase b := mem_erase.mpr ⟨hu_b, huF⟩
                        have huN : u ∈ G.neighborFinset b := heq ▸ mem_union_left _ hu_er
                        exact (G.mem_neighborFinset b u).mp huN
                      let D : Finset V := insert b (insert s_star (insert v (insert w ({s₁, s₂} : Finset V))))
                      have hD_c : D.card ≤ Δ := by
                        dsimp only [D]
                        have h1 := card_insert_le b (insert s_star (insert v (insert w ({s₁, s₂} : Finset V))))
                        have h2 := card_insert_le s_star (insert v (insert w ({s₁, s₂} : Finset V)))
                        have h3 := card_insert_le v (insert w ({s₁, s₂} : Finset V))
                        have h4 := card_insert_le w ({s₁, s₂} : Finset V)
                        have h5 : ({s₁, s₂} : Finset V).card ≤ 2 := by rw [Finset.card_pair hs₁s₂]
                        omega
                      have hD_conn : (G.induce (D : Set V)).Connected := by
                        dsimp only [D]
                        have h0 := connected_insert_star G w ({s₁, s₂} : Finset V) hw12
                        have h1 := connected_insert_of_adj G (insert w ({s₁, s₂} : Finset V)) h0 v s₁
                          (mem_insert_of_mem (mem_insert_self s₁ ({s₂} : Finset V))) hvs₁.symm
                        have h2 := connected_insert_of_adj G (insert v (insert w ({s₁, s₂} : Finset V))) h1 s_star v
                          (mem_insert_self v (insert w ({s₁, s₂} : Finset V))) hvs
                        exact connected_insert_of_adj G (insert s_star (insert v (insert w ({s₁, s₂} : Finset V)))) h2 b s_star
                          (mem_insert_self s_star (insert v (insert w ({s₁, s₂} : Finset V)))) hb_sstar.symm
                      have hbD : b ∈ D := by dsimp only [D]; exact mem_insert_self _ _
                      have hs_starD : s_star ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_self _ _)
                      have hvD : v ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
                      have hwD : w ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
                      have h12_sub_D : ({s₁, s₂} : Finset V) ⊆ D := by
                        dsimp only [D]; intro t ht; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem ht)))
                      have hDdom : ∀ x, x ∈ D ∨ ∃ d ∈ D, G.Adj d x := fun x => by
                        rcases hpart x with rfl | hxS | ⟨i, hxi⟩
                        · exact Or.inr ⟨w, hwD, hwz_adj'⟩
                        · by_cases hxs : x = s_star
                          · exact Or.inl (hxs ▸ hs_starD)
                          · by_cases hxs12 : x ∈ ({s₁, s₂} : Finset V)
                            · exact Or.inl (h12_sub_D hxs12)
                            · exact Or.inr ⟨w, hwD, hwU x (mem_erase.mpr ⟨hxs, hxS⟩)⟩
                        · by_cases hii : i = i_big
                          · have hxi_big : x ∈ fib i_big := hii ▸ hxi
                            by_cases hxb : x = b
                            · exact Or.inl (hxb ▸ hbD)
                            · exact Or.inr ⟨b, hbD, hb_univ x hxi_big hxb⟩
                          · have h1 := hsing_U2 hii x hxi
                            obtain ⟨t, ht⟩ := card_pos.mp h1
                            exact Or.inr ⟨t, h12_sub_D (mem_inter.mp ht).2, ((G.mem_neighborFinset x t).mp (mem_inter.mp ht).1).symm⟩
                      exact close_cds D ⟨b, hbD⟩ hD_c hD_conn hDdom
                    · -- B = ∅
                      push_neg at hB
                      by_cases hZ : ∃ zz ∈ fib i_big, ¬ ∃ t ∈ S, G.Adj zz t
                      · -- Z ≠ ∅
                        obtain ⟨zz, hzzF, hzz_nS⟩ := hZ
                        have hzz_z : G.Adj z zz := by
                          rcases hfib_hit zz hzzF with hS | hz
                          · exact False.elim (hzz_nS hS)
                          · exact hz.1
                        have hzz_univ : ∀ u ∈ fib i_big, u ≠ zz → G.Adj zz u := by
                          rcases hfib_hit zz hzzF with hS | hz
                          · exact False.elim (hzz_nS hS)
                          · exact hz.2
                        let D : Finset V := insert v (insert zz (insert z (insert w ({s₁, s₂} : Finset V))))
                        have hD_c : D.card ≤ Δ := by
                          dsimp only [D]
                          have h1 := card_insert_le v (insert zz (insert z (insert w ({s₁, s₂} : Finset V))))
                          have h2 := card_insert_le zz (insert z (insert w ({s₁, s₂} : Finset V)))
                          have h3 := card_insert_le z (insert w ({s₁, s₂} : Finset V))
                          have h4 := card_insert_le w ({s₁, s₂} : Finset V)
                          have h5 : ({s₁, s₂} : Finset V).card ≤ 2 := by rw [Finset.card_pair hs₁s₂]
                          omega
                        have hD_conn : (G.induce (D : Set V)).Connected := by
                          dsimp only [D]
                          have h0 := connected_insert_star G w ({s₁, s₂} : Finset V) hw12
                          have h1 := connected_insert_of_adj G (insert w ({s₁, s₂} : Finset V)) h0 z w
                            (mem_insert_self w ({s₁, s₂} : Finset V)) hwz_adj'
                          have h2 := connected_insert_of_adj G (insert z (insert w ({s₁, s₂} : Finset V))) h1 zz z
                            (mem_insert_self z (insert w ({s₁, s₂} : Finset V))) hzz_z
                          exact connected_insert_of_adj G (insert zz (insert z (insert w ({s₁, s₂} : Finset V)))) h2 v s₁
                            (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s₁ ({s₂} : Finset V))))) hvs₁.symm
                        have hvD : v ∈ D := by dsimp only [D]; exact mem_insert_self _ _
                        have hzzD : zz ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_self _ _)
                        have hzD : z ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
                        have hwD : w ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
                        have h12_sub_D : ({s₁, s₂} : Finset V) ⊆ D := by
                          dsimp only [D]; intro t ht; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem ht)))
                        have hDdom : ∀ x, x ∈ D ∨ ∃ d ∈ D, G.Adj d x := fun x => by
                          rcases hpart x with rfl | hxS | ⟨i, hxi⟩
                          · exact Or.inl hzD
                          · by_cases hxs : x = s_star
                            · exact Or.inr ⟨v, hvD, hxs ▸ hvs⟩
                            · by_cases hxs12 : x ∈ ({s₁, s₂} : Finset V)
                              · exact Or.inl (h12_sub_D hxs12)
                              · exact Or.inr ⟨w, hwD, hwU x (mem_erase.mpr ⟨hxs, hxS⟩)⟩
                          · by_cases hii : i = i_big
                            · have hxi_big : x ∈ fib i_big := hii ▸ hxi
                              by_cases hxz : x = zz
                              · exact Or.inl (hxz ▸ hzzD)
                              · exact Or.inr ⟨zz, hzzD, hzz_univ x hxi_big hxz⟩
                            · have h1 := hsing_U2 hii x hxi
                              obtain ⟨t, ht⟩ := card_pos.mp h1
                              exact Or.inr ⟨t, h12_sub_D (mem_inter.mp ht).2, ((G.mem_neighborFinset x t).mp (mem_inter.mp ht).1).symm⟩
                        exact close_cds D ⟨v, hvD⟩ hD_c hD_conn hDdom
                      · -- Z = ∅ (and B = ∅)
                        push_neg at hZ
                        have hsing_Uset2 : ∀ (a b : V), a ∈ U → b ∈ U → a ≠ b → ∀ {i}, i ≠ i_big → ∀ u ∈ fib i,
                            0 < (G.neighborFinset u ∩ ({a, b} : Finset V)).card :=
                          fun a b haU hbU hab {i} hii u hui => by
                            have h3 := hsing_U3 hii u hui
                            by_contra h0
                            have hsub : G.neighborFinset u ∩ U ⊆ U \ ({a, b} : Finset V) := fun s hs =>
                              mem_sdiff.mpr ⟨(mem_inter.mp hs).2, fun h => h0 (card_pos.mpr ⟨s, mem_inter.mpr ⟨(mem_inter.mp hs).1, h⟩⟩)⟩
                            have hsub12 : ({a, b} : Finset V) ⊆ U := by
                              intro t ht; rw [mem_insert] at ht; rcases ht with h | h
                              · exact h ▸ haU
                              · rw [mem_singleton] at h; exact h ▸ hbU
                            have hle := card_le_card hsub
                            have hU_rem : (U \ ({a, b} : Finset V)).card = 2 := by
                              rw [card_sdiff_of_subset hsub12, hU_card, Finset.card_pair hab]
                            omega
                        by_cases huniv : ∃ u₀ ∈ fib i_big, (∀ u ∈ fib i_big, u ≠ u₀ → G.Adj u₀ u) ∧ ∃ s ∈ S, G.Adj u₀ s
                        · -- universal u₀ in the big fibre
                          obtain ⟨u₀, hu₀F, hu₀_univ, s₀, hs₀S, hu₀_s0⟩ := huniv
                          by_cases hs₀U : s₀ ∈ U
                          · -- s₀ ∈ U: D = {u₀,v,s₀,w,s₁',s₂'}
                            have hvUer : 0 < (G.neighborFinset v ∩ (U.erase s₀)).card := by
                              have hsub : G.neighborFinset v ∩ (U.erase s₀) = (G.neighborFinset v ∩ U).erase s₀ := by
                                ext x; simp only [mem_inter, mem_erase]; tauto
                              rw [hsub]
                              by_cases h0 : s₀ ∈ G.neighborFinset v ∩ U
                              · rw [card_erase_of_mem h0]; omega
                              · rw [erase_eq_of_notMem h0]; omega
                            obtain ⟨s₁', hs₁'⟩ := card_pos.mp hvUer
                            have hs₁'U' : s₁' ∈ U.erase s₀ := (mem_inter.mp hs₁').2
                            have hvs₁' : G.Adj v s₁' := (G.mem_neighborFinset v s₁').mp (mem_inter.mp hs₁').1
                            have hs₁'U : s₁' ∈ U := (mem_erase.mp hs₁'U').2
                            have hU_er_er_pos : 0 < ((U.erase s₀).erase s₁').card := by rw [card_erase_of_mem hs₁'U', card_erase_of_mem hs₀U, hU_card]; omega
                            obtain ⟨s₂', hs₂'U'⟩ := card_pos.mp hU_er_er_pos
                            have hs₂'U : s₂' ∈ U := (mem_erase.mp (mem_erase.mp hs₂'U').2).2
                            have hs₂'s₁' : s₂' ≠ s₁' := (mem_erase.mp hs₂'U').1
                            let D : Finset V := insert u₀ (insert v (insert s₀ (insert w ({s₁', s₂'} : Finset V))))
                            have hD_c : D.card ≤ Δ := by
                              dsimp only [D]
                              have h1 := card_insert_le u₀ (insert v (insert s₀ (insert w ({s₁', s₂'} : Finset V))))
                              have h2 := card_insert_le v (insert s₀ (insert w ({s₁', s₂'} : Finset V)))
                              have h3 := card_insert_le s₀ (insert w ({s₁', s₂'} : Finset V))
                              have h4 := card_insert_le w ({s₁', s₂'} : Finset V)
                              have h5 : ({s₁', s₂'} : Finset V).card ≤ 2 := by rw [Finset.card_pair hs₂'s₁'.symm]
                              omega
                            have hD_conn : (G.induce (D : Set V)).Connected := by
                              dsimp only [D]
                              have hw12' : ∀ t ∈ ({s₁', s₂'} : Finset V), G.Adj w t := fun t ht => by
                                rw [mem_insert] at ht; rcases ht with h | h
                                · exact h ▸ hwU s₁' hs₁'U
                                · rw [mem_singleton] at h; exact h ▸ hwU s₂' hs₂'U
                              have h0 := connected_insert_star G w ({s₁', s₂'} : Finset V) hw12'
                              have h1 := connected_insert_of_adj G (insert w ({s₁', s₂'} : Finset V)) h0 s₀ w
                                (mem_insert_self w ({s₁', s₂'} : Finset V)) (hwU s₀ hs₀U)
                              have h2 := connected_insert_of_adj G (insert s₀ (insert w ({s₁', s₂'} : Finset V))) h1 v s₁'
                                (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s₁' ({s₂'} : Finset V)))) hvs₁'.symm
                              exact connected_insert_of_adj G (insert v (insert s₀ (insert w ({s₁', s₂'} : Finset V)))) h2 u₀ s₀
                                (mem_insert_of_mem (mem_insert_self s₀ (insert w ({s₁', s₂'} : Finset V)))) hu₀_s0.symm
                            have hu₀D : u₀ ∈ D := by dsimp only [D]; exact mem_insert_self _ _
                            have hvD : v ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_self _ _)
                            have hs₀D : s₀ ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
                            have hwD : w ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
                            have h12_sub_D : ({s₁', s₂'} : Finset V) ⊆ D := by
                              dsimp only [D]; intro t ht; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem ht)))
                            have hDdom : ∀ x, x ∈ D ∨ ∃ d ∈ D, G.Adj d x := fun x => by
                              rcases hpart x with rfl | hxS | ⟨i, hxi⟩
                              · exact Or.inr ⟨w, hwD, hwz_adj'⟩
                              · by_cases hxs : x = s_star
                                · exact Or.inr ⟨v, hvD, hxs ▸ hvs⟩
                                · by_cases hxs0 : x = s₀
                                  · exact Or.inl (hxs0 ▸ hs₀D)
                                  · by_cases hxs12 : x ∈ ({s₁', s₂'} : Finset V)
                                    · exact Or.inl (h12_sub_D hxs12)
                                    · exact Or.inr ⟨w, hwD, hwU x (mem_erase.mpr ⟨hxs, hxS⟩)⟩
                              · by_cases hii : i = i_big
                                · have hxi_big : x ∈ fib i_big := hii ▸ hxi
                                  by_cases hxu : x = u₀
                                  · exact Or.inl (hxu ▸ hu₀D)
                                  · exact Or.inr ⟨u₀, hu₀D, hu₀_univ x hxi_big hxu⟩
                                · have h1 := hsing_Uset2 s₁' s₂' hs₁'U hs₂'U hs₂'s₁'.symm hii x hxi
                                  obtain ⟨t, ht⟩ := card_pos.mp h1
                                  exact Or.inr ⟨t, h12_sub_D (mem_inter.mp ht).2, ((G.mem_neighborFinset x t).mp (mem_inter.mp ht).1).symm⟩
                            exact close_cds D ⟨u₀, hu₀D⟩ hD_c hD_conn hDdom
                          · -- s₀ = s_star: D = {u₀,s_star,v,w,s₁',s₂'}
                            have hs₀_star : s₀ = s_star := by
                              by_contra h; exact hs₀U (mem_erase.mpr ⟨h, hs₀S⟩)
                            have hvU_pos : 0 < (G.neighborFinset v ∩ U).card := by omega
                            obtain ⟨s₁', hs₁'⟩ := card_pos.mp hvU_pos
                            have hs₁'U : s₁' ∈ U := (mem_inter.mp hs₁').2
                            have hvs₁' : G.Adj v s₁' := (G.mem_neighborFinset v s₁').mp (mem_inter.mp hs₁').1
                            have hU_er_pos : 0 < ((G.neighborFinset v ∩ U).erase s₁').card := by rw [card_erase_of_mem hs₁']; omega
                            obtain ⟨s₂', hs₂'⟩ := card_pos.mp hU_er_pos
                            have hs₂'U : s₂' ∈ U := (mem_inter.mp (mem_erase.mp hs₂').2).2
                            have hs₂'s₁' : s₂' ≠ s₁' := (mem_erase.mp hs₂').1
                            let D : Finset V := insert u₀ (insert s_star (insert v (insert w ({s₁', s₂'} : Finset V))))
                            have hD_c : D.card ≤ Δ := by
                              dsimp only [D]
                              have h1 := card_insert_le u₀ (insert s_star (insert v (insert w ({s₁', s₂'} : Finset V))))
                              have h2 := card_insert_le s_star (insert v (insert w ({s₁', s₂'} : Finset V)))
                              have h3 := card_insert_le v (insert w ({s₁', s₂'} : Finset V))
                              have h4 := card_insert_le w ({s₁', s₂'} : Finset V)
                              have h5 : ({s₁', s₂'} : Finset V).card ≤ 2 := by rw [Finset.card_pair hs₂'s₁'.symm]
                              omega
                            have hD_conn : (G.induce (D : Set V)).Connected := by
                              dsimp only [D]
                              have hw12' : ∀ t ∈ ({s₁', s₂'} : Finset V), G.Adj w t := fun t ht => by
                                rw [mem_insert] at ht; rcases ht with h | h
                                · exact h ▸ hwU s₁' hs₁'U
                                · rw [mem_singleton] at h; exact h ▸ hwU s₂' hs₂'U
                              have h0 := connected_insert_star G w ({s₁', s₂'} : Finset V) hw12'
                              have h1 := connected_insert_of_adj G (insert w ({s₁', s₂'} : Finset V)) h0 v s₁'
                                (mem_insert_of_mem (mem_insert_self s₁' ({s₂'} : Finset V))) hvs₁'.symm
                              have h2 := connected_insert_of_adj G (insert v (insert w ({s₁', s₂'} : Finset V))) h1 s_star v
                                (mem_insert_self v (insert w ({s₁', s₂'} : Finset V))) hvs
                              exact connected_insert_of_adj G (insert s_star (insert v (insert w ({s₁', s₂'} : Finset V)))) h2 u₀ s_star
                                (mem_insert_self s_star (insert v (insert w ({s₁', s₂'} : Finset V)))) (hs₀_star ▸ hu₀_s0).symm
                            have hu₀D : u₀ ∈ D := by dsimp only [D]; exact mem_insert_self _ _
                            have hs_starD : s_star ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_self _ _)
                            have hvD : v ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
                            have hwD : w ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
                            have h12_sub_D : ({s₁', s₂'} : Finset V) ⊆ D := by
                              dsimp only [D]; intro t ht; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem ht)))
                            have hDdom : ∀ x, x ∈ D ∨ ∃ d ∈ D, G.Adj d x := fun x => by
                              rcases hpart x with rfl | hxS | ⟨i, hxi⟩
                              · exact Or.inr ⟨w, hwD, hwz_adj'⟩
                              · by_cases hxs : x = s_star
                                · exact Or.inl (hxs ▸ hs_starD)
                                · by_cases hxs12 : x ∈ ({s₁', s₂'} : Finset V)
                                  · exact Or.inl (h12_sub_D hxs12)
                                  · exact Or.inr ⟨w, hwD, hwU x (mem_erase.mpr ⟨hxs, hxS⟩)⟩
                              · by_cases hii : i = i_big
                                · have hxi_big : x ∈ fib i_big := hii ▸ hxi
                                  by_cases hxu : x = u₀
                                  · exact Or.inl (hxu ▸ hu₀D)
                                  · exact Or.inr ⟨u₀, hu₀D, hu₀_univ x hxi_big hxu⟩
                                · have h1 := hsing_Uset2 s₁' s₂' hs₁'U hs₂'U hs₂'s₁'.symm hii x hxi
                                  obtain ⟨t, ht⟩ := card_pos.mp h1
                                  exact Or.inr ⟨t, h12_sub_D (mem_inter.mp ht).2, ((G.mem_neighborFinset x t).mp (mem_inter.mp ht).1).symm⟩
                            exact close_cds D ⟨u₀, hu₀D⟩ hD_c hD_conn hDdom
                        · -- no universal u₀: 2-transversal
                          push_neg at huniv
                          have hF_ge2 : ∀ u ∈ fib i_big, ¬ G.Adj z u → ¬ G.Adj u s_star → 0 < (G.neighborFinset u ∩ U).card →
                              2 ≤ (G.neighborFinset u ∩ U).card := fun u huF hunz hunstar hpos => by
                            by_contra h1
                            have hNU_card1 : (G.neighborFinset u ∩ U).card = 1 := by omega
                            obtain ⟨s, hs⟩ := card_pos.mp hpos
                            have hsU : s ∈ U := (mem_inter.mp hs).2
                            have hus : G.Adj u s := (G.mem_neighborFinset u s).mp (mem_inter.mp hs).1
                            have hNU_eq : G.neighborFinset u ∩ U = {s} := by
                              apply eq_of_subset_of_card_le
                              · intro t ht
                                by_cases hts : t = s
                                · exact mem_singleton.mpr hts
                                · have h2 : ({s, t} : Finset V) ⊆ G.neighborFinset u ∩ U := by
                                    intro x hx; rw [mem_insert] at hx; rcases hx with h | h
                                    · exact h ▸ mem_inter.mpr ⟨(G.mem_neighborFinset u s).mpr hus, hsU⟩
                                    · rw [mem_singleton] at h; exact h ▸ ht
                                  have hcard2 : 2 ≤ (G.neighborFinset u ∩ U).card := by
                                    have hp : ({s, t} : Finset V).card = 2 := Finset.card_pair (by intro h; exact hts h.symm)
                                    rw [← hp]; exact card_le_card h2
                                  omega
                              · rw [hNU_card1]; simp
                            have hu_univ : ∀ u' ∈ fib i_big, u' ≠ u → G.Adj u u' := by
                              intro u' hu'F hu'_u
                              obtain ⟨⟨huz, huS⟩, hfu⟩ := (mem_filter.mp huF).2
                              have hsub : G.neighborFinset u ⊆ (fib i_big).erase u ∪ {s} := fun x hx => by
                                have hux := (G.mem_neighborFinset u x).mp hx
                                by_cases hxs : x = s; exact mem_union_right _ (mem_singleton.mpr hxs)
                                by_cases hxz : x = z; exact False.elim (hunz (hxz ▸ hux.symm))
                                by_cases hxS : x ∈ S
                                · by_cases hxs_star : x = s_star; exact False.elim (hunstar (hxs_star ▸ hux))
                                  have hxU : x ∈ U := mem_erase.mpr ⟨hxs_star, hxS⟩
                                  have hx_in : x ∈ G.neighborFinset u ∩ U := mem_inter.mpr ⟨hx, hxU⟩
                                  exact False.elim (hxs (mem_singleton.mp (hNU_eq ▸ hx_in)))
                                · exact mem_union_left _ (mem_erase.mpr ⟨hux.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
                                    (hno ⟨u, huz, huS⟩ ⟨x, hxz, hxS⟩ hux).symm.trans hfu⟩⟩)
                              have hle : ((fib i_big).erase u ∪ {s}).card ≤ (G.neighborFinset u).card := by
                                have h1 := card_union_le ((fib i_big).erase u) ({s} : Finset V)
                                rw [card_erase_of_mem huF, hfib5, card_singleton] at h1
                                have hdeg := hrest u huz
                                rw [← G.card_neighborFinset_eq_degree] at hdeg
                                omega
                              have heq := eq_of_subset_of_card_le hsub hle
                              have hu'_er : u' ∈ (fib i_big).erase u := mem_erase.mpr ⟨hu'_u, hu'F⟩
                              have hu'N : u' ∈ G.neighborFinset u := heq ▸ mem_union_left _ hu'_er
                              exact (G.mem_neighborFinset u u').mp hu'N
                            have hnot_s : ∀ s ∈ S, ¬ G.Adj u s := huniv u huF hu_univ
                            exact (hnot_s s (mem_erase.mp hsU).2) hus
                          have htrans : ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ (∀ u ∈ fib i_big,
                              (¬ G.Adj z u ∧ ¬ G.Adj u s_star ∧ 0 < (G.neighborFinset u ∩ U).card) → G.Adj u a ∨ G.Adj u b) := by
                            by_contra hnotr
                            have hnotr' : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → ∃ u ∈ fib i_big, ¬ G.Adj z u ∧ ¬ G.Adj u s_star ∧
                                0 < (G.neighborFinset u ∩ U).card ∧ ¬ G.Adj u a ∧ ¬ G.Adj u b := fun a haU b hbU hab => by
                              by_contra hnone
                              have htr_ab : ∀ u ∈ fib i_big, (¬ G.Adj z u ∧ ¬ G.Adj u s_star ∧ 0 < (G.neighborFinset u ∩ U).card) →
                                  G.Adj u a ∨ G.Adj u b := fun u huF hpred => by
                                by_contra hbad; push_neg at hbad
                                exact hnone ⟨u, huF, hpred.1, hpred.2.1, hpred.2.2, hbad.1, hbad.2⟩
                              have htrans_ab : ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ (∀ u ∈ fib i_big,
                                  (¬ G.Adj z u ∧ ¬ G.Adj u s_star ∧ 0 < (G.neighborFinset u ∩ U).card) → G.Adj u a ∨ G.Adj u b) :=
                                ⟨a, haU, ⟨b, hbU, ⟨hab, htr_ab⟩⟩⟩
                              exact hnotr htrans_ab
                            have hU_pos : 0 < U.card := by rw [hU_card]; omega
                            obtain ⟨a, haU⟩ := card_pos.mp hU_pos
                            have h1' : 0 < (U.erase a).card := by rw [card_erase_of_mem haU, hU_card]; omega
                            obtain ⟨b, hbU'⟩ := card_pos.mp h1'
                            have hbU : b ∈ U := (mem_erase.mp hbU').2
                            have hab : a ≠ b := (mem_erase.mp hbU').1.symm
                            have h2' : 0 < ((U.erase a).erase b).card := by rw [card_erase_of_mem hbU', card_erase_of_mem haU, hU_card]; omega
                            obtain ⟨c, hcU'⟩ := card_pos.mp h2'
                            have hcU : c ∈ U := (mem_erase.mp (mem_erase.mp hcU').2).2
                            have hac : a ≠ c := (mem_erase.mp (mem_erase.mp hcU').2).1.symm
                            have hbc : b ≠ c := (mem_erase.mp hcU').1.symm
                            have h3' : 0 < (((U.erase a).erase b).erase c).card := by rw [card_erase_of_mem hcU', card_erase_of_mem hbU', card_erase_of_mem haU, hU_card]; omega
                            obtain ⟨d, hdU'⟩ := card_pos.mp h3'
                            have hdU : d ∈ U := (mem_erase.mp (mem_erase.mp (mem_erase.mp hdU').2).2).2
                            have had : a ≠ d := (mem_erase.mp (mem_erase.mp (mem_erase.mp hdU').2).2).1.symm
                            have hbd : b ≠ d := (mem_erase.mp (mem_erase.mp hdU').2).1.symm
                            have hcd : c ≠ d := (mem_erase.mp hdU').1.symm
                            have hU_eq_gen : ∀ (x y p q : V), x ∈ U → y ∈ U → p ∈ U → q ∈ U → x ≠ y → x ≠ p → x ≠ q → y ≠ p → y ≠ q → p ≠ q →
                                U = insert x (insert y ({p, q} : Finset V)) := fun x y p q hx hy hp hq hxy hxp hxq hyp hyq hpq => by
                              have hsub : ({x, y, p, q} : Finset V) ⊆ U := by
                                intro t ht; rw [mem_insert] at ht; rcases ht with h | h; exact h ▸ hx
                                rw [mem_insert] at h; rcases h with h | h; exact h ▸ hy
                                rw [mem_insert] at h; rcases h with h | h; exact h ▸ hp
                                rw [mem_singleton] at h; exact h ▸ hq
                              have hcard : ({x, y, p, q} : Finset V).card = 4 := by
                                have hx : x ∉ ({y, p, q} : Finset V) := by
                                  intro h; rw [mem_insert] at h; rcases h with h | h
                                  · exact hxy h
                                  · rw [mem_insert] at h; rcases h with h | h
                                    · exact hxp h
                                    · rw [mem_singleton] at h; exact hxq h
                                have hy : y ∉ ({p, q} : Finset V) := by
                                  intro h; rw [mem_insert] at h; rcases h with h | h
                                  · exact hyp h
                                  · rw [mem_singleton] at h; exact hyq h
                                have hp : p ∉ ({q} : Finset V) := by
                                  intro h; rw [mem_singleton] at h; exact hpq h
                                rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hy, Finset.card_insert_of_notMem hp, card_singleton]
                              have hEq : ({x, y, p, q} : Finset V) = U := eq_of_subset_of_card_le hsub (by rw [hU_card, hcard])
                              rw [hEq]
                            have hbadN : ∀ (x y p q : V) (u : V), u ∈ fib i_big → ¬ G.Adj z u → ¬ G.Adj u s_star →
                                0 < (G.neighborFinset u ∩ U).card → ¬ G.Adj u x → ¬ G.Adj u y →
                                U = insert x (insert y ({p, q} : Finset V)) → p ≠ q →
                                G.neighborFinset u ∩ U = ({p, q} : Finset V) := fun x y p q u huF hunz hunstar hpos hunx huny hUxy hpq => by
                              have hge2 := hF_ge2 u huF hunz hunstar hpos
                              apply eq_of_subset_of_card_le
                              · intro t ht
                                have hut : G.Adj u t := (G.mem_neighborFinset u t).mp (mem_inter.mp ht).1
                                have htU : t ∈ U := (mem_inter.mp ht).2
                                have ht_xy : t ∈ insert x (insert y ({p, q} : Finset V)) := hUxy ▸ htU
                                rw [mem_insert] at ht_xy; rcases ht_xy with h | h
                                · exact False.elim (hunx (h ▸ hut))
                                · rw [mem_insert] at h; rcases h with h | h
                                  · exact False.elim (huny (h ▸ hut))
                                  · exact h
                              · rw [Finset.card_pair hpq]; exact hge2
                            have hpair_fst : ∀ (x y w z : V), ({x, y} : Finset V) = ({w, z} : Finset V) → (x = w ∨ x = z) :=
                              fun x y w z h => by
                                have hx_in : x ∈ ({w, z} : Finset V) := h ▸ mem_insert_self x ({y} : Finset V)
                                rw [mem_insert] at hx_in; rcases hx_in with h | h
                                · exact Or.inl h
                                · rw [mem_singleton] at h; exact Or.inr h
                            have hpair_snd : ∀ (x y w z : V), ({x, y} : Finset V) = ({w, z} : Finset V) → (y = w ∨ y = z) :=
                              fun x y w z h => by
                                have hy_in : y ∈ ({w, z} : Finset V) := h ▸ mem_insert_of_mem (mem_singleton_self y)
                                rw [mem_insert] at hy_in; rcases hy_in with h | h
                                · exact Or.inl h
                                · rw [mem_singleton] at h; exact Or.inr h
                            obtain ⟨uab, huabF, huab_nz, huab_ns, huab_pos, huab_na, huab_nb⟩ := hnotr' a haU b hbU hab
                            obtain ⟨uac, huacF, huac_nz, huac_ns, huac_pos, huac_na, huac_nc⟩ := hnotr' a haU c hcU hac
                            obtain ⟨uad, huadF, huad_nz, huad_ns, huad_pos, huad_na, huad_nd⟩ := hnotr' a haU d hdU had
                            obtain ⟨ubc, hubcF, hubc_nz, hubc_ns, hubc_pos, hubc_nb, hubc_nc⟩ := hnotr' b hbU c hcU hbc
                            obtain ⟨ubd, hubdF, hubd_nz, hubd_ns, hubd_pos, hubd_nb, hubd_nd⟩ := hnotr' b hbU d hdU hbd
                            obtain ⟨ucd, hucdF, hucd_nz, hucd_ns, hucd_pos, hucd_nc, hucd_nd⟩ := hnotr' c hcU d hdU hcd
                            have hN_ab : G.neighborFinset uab ∩ U = ({c, d} : Finset V) := hbadN a b c d uab huabF huab_nz huab_ns huab_pos huab_na huab_nb (hU_eq_gen a b c d haU hbU hcU hdU hab hac had hbc hbd hcd) hcd
                            have hN_ac : G.neighborFinset uac ∩ U = ({b, d} : Finset V) := hbadN a c b d uac huacF huac_nz huac_ns huac_pos huac_na huac_nc (hU_eq_gen a c b d haU hcU hbU hdU hac hab had hbc.symm hcd hbd) hbd
                            have hN_ad : G.neighborFinset uad ∩ U = ({b, c} : Finset V) := hbadN a d b c uad huadF huad_nz huad_ns huad_pos huad_na huad_nd (hU_eq_gen a d b c haU hdU hbU hcU had hab hac hbd.symm hcd.symm hbc) hbc
                            have hN_bc : G.neighborFinset ubc ∩ U = ({a, d} : Finset V) := hbadN b c a d ubc hubcF hubc_nz hubc_ns hubc_pos hubc_nb hubc_nc (hU_eq_gen b c a d hbU hcU haU hdU hbc hab.symm hbd hac.symm hcd had) had
                            have hN_bd : G.neighborFinset ubd ∩ U = ({a, c} : Finset V) := hbadN b d a c ubd hubdF hubd_nz hubd_ns hubd_pos hubd_nb hubd_nd (hU_eq_gen b d a c hbU hdU haU hcU hbd hab.symm hbc had.symm hcd.symm hac) hac
                            have hN_cd : G.neighborFinset ucd ∩ U = ({a, b} : Finset V) := hbadN c d a b ucd hucdF hucd_nz hucd_ns hucd_pos hucd_nc hucd_nd (hU_eq_gen c d a b hcU hdU haU hbU hcd hac.symm hbc.symm had.symm hbd.symm hab) hab
                            have hdist : ∀ (u u' : V) (N N' : Finset V), G.neighborFinset u ∩ U = N → G.neighborFinset u' ∩ U = N' → N ≠ N' → u ≠ u' :=
                              fun u u' N N' hN hN' hNN' hu => hNN' (hN.symm.trans (by rw [hu]; exact hN'))
                            have huab_ne_uac : uab ≠ uac := hdist uab uac ({c,d} : Finset V) ({b,d} : Finset V) hN_ab hN_ac (fun h => by rcases hpair_fst c d b d h with h1 | h2; exact hbc h1.symm; exact hcd h2)
                            have huab_ne_uad : uab ≠ uad := hdist uab uad ({c,d} : Finset V) ({b,c} : Finset V) hN_ab hN_ad (fun h => by rcases hpair_snd c d b c h with h1 | h2; exact hbd h1.symm; exact hcd h2.symm)
                            have huab_ne_ubc : uab ≠ ubc := hdist uab ubc ({c,d} : Finset V) ({a,d} : Finset V) hN_ab hN_bc (fun h => by rcases hpair_fst c d a d h with h1 | h2; exact hac h1.symm; exact hcd h2)
                            have huab_ne_ubd : uab ≠ ubd := hdist uab ubd ({c,d} : Finset V) ({a,c} : Finset V) hN_ab hN_bd (fun h => by rcases hpair_snd c d a c h with h1 | h2; exact had h1.symm; exact hcd h2.symm)
                            have huab_ne_ucd : uab ≠ ucd := hdist uab ucd ({c,d} : Finset V) ({a,b} : Finset V) hN_ab hN_cd (fun h => by rcases hpair_fst c d a b h with h1 | h2; exact hac h1.symm; exact hbc h2.symm)
                            have huac_ne_uad : uac ≠ uad := hdist uac uad ({b,d} : Finset V) ({b,c} : Finset V) hN_ac hN_ad (fun h => by rcases hpair_snd b d b c h with h1 | h2; exact hbd h1.symm; exact hcd h2.symm)
                            have huac_ne_ubc : uac ≠ ubc := hdist uac ubc ({b,d} : Finset V) ({a,d} : Finset V) hN_ac hN_bc (fun h => by rcases hpair_fst b d a d h with h1 | h2; exact hab h1.symm; exact hbd h2)
                            have huac_ne_ubd : uac ≠ ubd := hdist uac ubd ({b,d} : Finset V) ({a,c} : Finset V) hN_ac hN_bd (fun h => by rcases hpair_snd b d a c h with h1 | h2; exact had h1.symm; exact hcd h2.symm)
                            have huac_ne_ucd : uac ≠ ucd := hdist uac ucd ({b,d} : Finset V) ({a,b} : Finset V) hN_ac hN_cd (fun h => by rcases hpair_snd b d a b h with h1 | h2; exact had h1.symm; exact hbd h2.symm)
                            have huad_ne_ubc : uad ≠ ubc := hdist uad ubc ({b,c} : Finset V) ({a,d} : Finset V) hN_ad hN_bc (fun h => by rcases hpair_snd b c a d h with h1 | h2; exact hac h1.symm; exact hcd h2)
                            have huad_ne_ubd : uad ≠ ubd := hdist uad ubd ({b,c} : Finset V) ({a,c} : Finset V) hN_ad hN_bd (fun h => by rcases hpair_fst b c a c h with h1 | h2; exact hab h1.symm; exact hbc h2)
                            have huad_ne_ucd : uad ≠ ucd := hdist uad ucd ({b,c} : Finset V) ({a,b} : Finset V) hN_ad hN_cd (fun h => by rcases hpair_snd b c a b h with h1 | h2; exact hac h1.symm; exact hbc h2.symm)
                            have hubc_ne_ubd : ubc ≠ ubd := hdist ubc ubd ({a,d} : Finset V) ({a,c} : Finset V) hN_bc hN_bd (fun h => by rcases hpair_snd a d a c h with h1 | h2; exact had h1.symm; exact hcd h2.symm)
                            have hubc_ne_ucd : ubc ≠ ucd := hdist ubc ucd ({a,d} : Finset V) ({a,b} : Finset V) hN_bc hN_cd (fun h => by rcases hpair_snd a d a b h with h1 | h2; exact had h1.symm; exact hbd h2.symm)
                            have hubd_ne_ucd : ubd ≠ ucd := hdist ubd ucd ({a,c} : Finset V) ({a,b} : Finset V) hN_bd hN_cd (fun h => by rcases hpair_snd a c a b h with h1 | h2; exact hac h1.symm; exact hbc h2.symm)
                            let Six : Finset V := insert uab (insert uac (insert uad (insert ubc (insert ubd ({ucd} : Finset V)))))
                            have hSix_sub : Six ⊆ fib i_big := by
                              intro t ht; dsimp only [Six] at ht
                              rw [mem_insert] at ht; rcases ht with h | h; exact h ▸ huabF
                              rw [mem_insert] at h; rcases h with h | h; exact h ▸ huacF
                              rw [mem_insert] at h; rcases h with h | h; exact h ▸ huadF
                              rw [mem_insert] at h; rcases h with h | h; exact h ▸ hubcF
                              rw [mem_insert] at h; rcases h with h | h; exact h ▸ hubdF
                              rw [mem_singleton] at h; exact h ▸ hucdF
                            have hSix_card : Six.card = 6 := by
                              dsimp only [Six]
                              have hn1 : uab ∉ insert uac (insert uad (insert ubc (insert ubd ({ucd} : Finset V)))) := by
                                intro h; rw [mem_insert] at h; rcases h with h | h; exact huab_ne_uac h
                                rw [mem_insert] at h; rcases h with h | h; exact huab_ne_uad h
                                rw [mem_insert] at h; rcases h with h | h; exact huab_ne_ubc h
                                rw [mem_insert] at h; rcases h with h | h; exact huab_ne_ubd h
                                rw [mem_singleton] at h; exact huab_ne_ucd h
                              have hn2 : uac ∉ insert uad (insert ubc (insert ubd ({ucd} : Finset V))) := by
                                intro h; rw [mem_insert] at h; rcases h with h | h; exact huac_ne_uad h
                                rw [mem_insert] at h; rcases h with h | h; exact huac_ne_ubc h
                                rw [mem_insert] at h; rcases h with h | h; exact huac_ne_ubd h
                                rw [mem_singleton] at h; exact huac_ne_ucd h
                              have hn3 : uad ∉ insert ubc (insert ubd ({ucd} : Finset V)) := by
                                intro h; rw [mem_insert] at h; rcases h with h | h; exact huad_ne_ubc h
                                rw [mem_insert] at h; rcases h with h | h; exact huad_ne_ubd h
                                rw [mem_singleton] at h; exact huad_ne_ucd h
                              have hn4 : ubc ∉ insert ubd ({ucd} : Finset V) := by
                                intro h; rw [mem_insert] at h; rcases h with h | h; exact hubc_ne_ubd h
                                rw [mem_singleton] at h; exact hubc_ne_ucd h
                              have hn5 : ubd ∉ ({ucd} : Finset V) := by
                                intro h; rw [mem_singleton] at h; exact hubd_ne_ucd h
                              rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2, Finset.card_insert_of_notMem hn3, Finset.card_insert_of_notMem hn4, Finset.card_insert_of_notMem hn5, card_singleton]
                            have hle6 : 6 ≤ (fib i_big).card := by
                              rw [← hSix_card]; exact card_le_card hSix_sub
                            rw [hfib5] at hle6; omega
                          obtain ⟨r₁, hr₁U, r₂, hr₂U, hr₁r₂, htr⟩ := htrans
                          by_cases hvr : G.Adj v r₁ ∨ G.Adj v r₂
                          · -- case (a): the transversal hits v
                            let D : Finset V := insert z (insert s_star (insert v (insert w ({r₁, r₂} : Finset V))))
                            have hD_c : D.card ≤ Δ := by
                              dsimp only [D]
                              have h1 := card_insert_le z (insert s_star (insert v (insert w ({r₁, r₂} : Finset V))))
                              have h2 := card_insert_le s_star (insert v (insert w ({r₁, r₂} : Finset V)))
                              have h3 := card_insert_le v (insert w ({r₁, r₂} : Finset V))
                              have h4 := card_insert_le w ({r₁, r₂} : Finset V)
                              have h5 : ({r₁, r₂} : Finset V).card ≤ 2 := by rw [Finset.card_pair hr₁r₂]
                              omega
                            have hv_hit : 0 < (G.neighborFinset v ∩ ({r₁, r₂} : Finset V)).card := by
                              rcases hvr with h | h
                              · exact card_pos.mpr ⟨r₁, mem_inter.mpr ⟨(G.mem_neighborFinset v r₁).mpr h, mem_insert_self r₁ ({r₂} : Finset V)⟩⟩
                              · exact card_pos.mpr ⟨r₂, mem_inter.mpr ⟨(G.mem_neighborFinset v r₂).mpr h, mem_insert_of_mem (mem_singleton_self r₂)⟩⟩
                            obtain ⟨t, ht⟩ := card_pos.mp hv_hit
                            have ht12 : t ∈ ({r₁, r₂} : Finset V) := (mem_inter.mp ht).2
                            have hvt : G.Adj v t := (G.mem_neighborFinset v t).mp (mem_inter.mp ht).1
                            have hD_conn : (G.induce (D : Set V)).Connected := by
                              dsimp only [D]
                              have hw12 : ∀ t ∈ ({r₁, r₂} : Finset V), G.Adj w t := fun t ht => by
                                rw [mem_insert] at ht; rcases ht with h | h
                                · exact h ▸ hwU r₁ hr₁U
                                · rw [mem_singleton] at h; exact h ▸ hwU r₂ hr₂U
                              have h0 := connected_insert_star G w ({r₁, r₂} : Finset V) hw12
                              have h1 := connected_insert_of_adj G (insert w ({r₁, r₂} : Finset V)) h0 v t (mem_insert_of_mem ht12) hvt.symm
                              have h2 := connected_insert_of_adj G (insert v (insert w ({r₁, r₂} : Finset V))) h1 s_star v
                                (mem_insert_self v (insert w ({r₁, r₂} : Finset V))) hvs
                              exact connected_insert_of_adj G (insert s_star (insert v (insert w ({r₁, r₂} : Finset V)))) h2 z w
                                (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self w ({r₁, r₂} : Finset V)))) hwz_adj'
                            have hzD : z ∈ D := by dsimp only [D]; exact mem_insert_self _ _
                            have hs_starD : s_star ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_self _ _)
                            have hvD : v ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
                            have hwD : w ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
                            have h12_sub_D : ({r₁, r₂} : Finset V) ⊆ D := by
                              dsimp only [D]; intro t ht; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem ht)))
                            have hDdom : ∀ x, x ∈ D ∨ ∃ d ∈ D, G.Adj d x := fun x => by
                              rcases hpart x with rfl | hxS | ⟨i, hxi⟩
                              · exact Or.inl hzD
                              · by_cases hxs : x = s_star
                                · exact Or.inl (hxs ▸ hs_starD)
                                · by_cases hxs12 : x ∈ ({r₁, r₂} : Finset V)
                                  · exact Or.inl (h12_sub_D hxs12)
                                  · exact Or.inr ⟨w, hwD, hwU x (mem_erase.mpr ⟨hxs, hxS⟩)⟩
                              · by_cases hii : i = i_big
                                · have hxi_big : x ∈ fib i_big := hii ▸ hxi
                                  by_cases hxz : G.Adj z x
                                  · exact Or.inr ⟨z, hzD, hxz⟩
                                  · by_cases hxs_star : G.Adj x s_star
                                    · exact Or.inr ⟨s_star, hs_starD, hxs_star.symm⟩
                                    · have hpos : 0 < (G.neighborFinset x ∩ U).card := by
                                        rcases hB x hxi_big hxz with ⟨s', hs'U, hxs'⟩
                                        exact card_pos.mpr ⟨s', mem_inter.mpr ⟨(G.mem_neighborFinset x s').mpr hxs', hs'U⟩⟩
                                      rcases htr x hxi_big ⟨hxz, hxs_star, hpos⟩ with h | h
                                      · exact Or.inr ⟨r₁, h12_sub_D (mem_insert_self _ _), h.symm⟩
                                      · exact Or.inr ⟨r₂, h12_sub_D (mem_insert_of_mem (mem_singleton_self _)), h.symm⟩
                                · have h1 := hsing_Uset2 r₁ r₂ hr₁U hr₂U hr₁r₂ hii x hxi
                                  obtain ⟨t, ht⟩ := card_pos.mp h1
                                  exact Or.inr ⟨t, h12_sub_D (mem_inter.mp ht).2, ((G.mem_neighborFinset x t).mp (mem_inter.mp ht).1).symm⟩
                            exact close_cds D ⟨z, hzD⟩ hD_c hD_conn hDdom
                          · -- case (b): transversal misses v ⇒ |N(v)∩U| = 2; D = {w,z,v}∪(U.erase a)
                            exact sock_d6b fib hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb hfull_of_S5 hS_sub_cov hex_i1 i_big hfib_big hΔ67 S1 hS1_ge4 hoth_le2 hex_2 hall1 hfib_eq j hj w hw s hs hwz hwS ⟨_, hfw⟩ hj1 hwz_adj hfib_j_eq hNw_sub hNw_eq hz_nint hcard_int hdegw hS_int_bounds hne5 hS_int4 hsdiff s_star hs_star hs_starS U hU_card hNw_int_eq hNw_eq2 hwU hwz_adj' hS_fib_disj close_cds A hzA hwA hU_sub_A hA_conn hΔ7 hfib6 hfib5 hS_eq hU_sub_S hfib_hit hsing_U3 hsing_U_drop1 hsing_U_drop2 hstar_A hs_star_nz hs_star_nw hs_star_nU v hsv hv_nbig jv hvjv hjv_ne hvs hv_U_ge2 hNvU_pos s₁ hs₁ hs₁U hvs₁ hNvU_er s₂ hs₂ hs₂U hvs₂ hs₁s₂ hsing_U2 hw12 hB hZ hsing_Uset2 huniv hF_ge2 r₁ hr₁U r₂ hr₂U hr₁r₂ htr hvr
          exact hfull_of_S5 w hwS_full s hs
        · -- ¬ w ~ z : the singleton sees all of S
          have hb := (hdegS_lb j w hw).2 hwz_adj
          have h5 : (G.neighborFinset w ∩ S).card = 5 := by
            have hle : (G.neighborFinset w ∩ S).card ≤ 5 :=
              (card_le_card (inter_subset_right : G.neighborFinset w ∩ S ⊆ S)).trans (by omega)
            omega
          exact hfull_of_S5 w h5 s hs
      have hex_w1 : ∃ j₁ : Fin 6, j₁ ≠ i_big ∧ ∃ w₁ ∈ fib j₁,
          (∀ s ∈ S, G.Adj w₁ s) ∧ ((∃ j ≠ i_big, ∃ w ∈ fib j, G.Adj z w) → G.Adj z w₁) := by
        by_cases hzw : ∃ j ≠ i_big, ∃ w ∈ fib j, G.Adj z w
        · obtain ⟨j, hj, w, hw, hzw'⟩ := hzw; exact ⟨j, hj, w, hw, hsing_S' j hj w hw, fun _ => hzw'⟩
        · obtain ⟨j₁, hj₁⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin]; omega :
            0 < (Finset.univ.erase i_big).card)
          obtain ⟨w₁, hw₁⟩ := card_pos.mp (by have := hall1 j₁ (mem_erase.mp hj₁).1; omega : 0 < (fib j₁).card)
          exact ⟨j₁, (mem_erase.mp hj₁).1, w₁, hw₁, hsing_S' j₁ (mem_erase.mp hj₁).1 w₁ hw₁, fun h => absurd h hzw⟩
      obtain ⟨j₁, hj₁_ne, w₁, hw₁, hw₁_S, hw₁_z_if⟩ := hex_w1
      by_cases hzw_ex : ∃ j ≠ i_big, ∃ w ∈ fib j, G.Adj z w
      · have hw₁_z := hw₁_z_if hzw_ex
        by_cases hex_edge_SF : ∃ s₀ ∈ S, ∃ v₀ ∈ fib i_big, G.Adj s₀ v₀
        · obtain ⟨s₀, hs₀S, v₀, hv₀F, hs₀v₀⟩ := hex_edge_SF
          let D := ({w₁, s₀} : Finset V)
          have hD_c : D.card ≤ 2 := card_le_two
          have hD_conn : (G.induce (D : Set V)).Connected :=
            isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G (hw₁_S s₀ hs₀S))
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_sub : Uncov ⊆ (fib i_big).erase v₀ := fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            rcases hpart v with rfl | hvS | ⟨j, hvj⟩
            · exact absurd hw₁_z.symm (hvno w₁ (mem_insert_self _ _))
            · exact absurd (hw₁_S v hvS) (hvno w₁ (mem_insert_self _ _))
            · by_cases hji : j = i_big
              · exact mem_erase.mpr ⟨fun h => hvno s₀ (mem_insert_of_mem (mem_singleton_self _)) (h ▸ hs₀v₀), hji ▸ hvj⟩
              · exact absurd (hsing_S' j hji v hvj s₀ hs₀S).symm (hvno s₀ (mem_insert_of_mem (mem_singleton_self _)))
          have hUncov_le : Uncov.card ≤ Δ - 2 := by
            have h1 := card_le_card hUncov_sub; rw [card_erase_of_mem hv₀F] at h1; omega
          have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
          have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
          have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
          push_cast at h10r
          have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
          linarith
        · push Not at hex_edge_SF
          obtain ⟨v_init, hv_init⟩ := card_pos.mp (by omega : 0 < (fib i_big).card)
          obtain ⟨a₀, ha₀F, b₀, hb₀F, ha₀b₀⟩ :=
            exists_edge_leaving_k1 G hConn (fib i_big) ⟨v_init, hv_init⟩ ⟨w₁, mem_sdiff.mpr ⟨mem_univ w₁, fun h =>
              (Finset.disjoint_left.mp (hfib_disj (mem_univ i_big) (mem_univ j₁) hj₁_ne.symm)) h hw₁⟩⟩
          have hb₀_z : b₀ = z := by
            rcases hpart b₀ with rfl | hb₀S | ⟨j, hb₀j⟩
            · rfl
            · exact absurd ha₀b₀.symm (hex_edge_SF b₀ hb₀S a₀ ha₀F)
            · exfalso
              by_cases hji : j = i_big
              · exact hb₀F (hji ▸ hb₀j)
              · obtain ⟨⟨haz, haS⟩, hfa⟩ := (mem_filter.mp ha₀F).2
                obtain ⟨⟨hbz, hbS⟩, hfb⟩ := (mem_filter.mp hb₀j).2
                exact hji (hfb.symm.trans ((hno ⟨a₀, haz, haS⟩ ⟨b₀, hbz, hbS⟩ ha₀b₀).symm.trans hfa))
          have ha₀z : G.Adj z a₀ := hb₀_z ▸ ha₀b₀.symm
          have ha₀_S0 : G.neighborFinset a₀ ∩ S = ∅ := eq_empty_iff_forall_notMem.mpr fun s hs =>
            hex_edge_SF s (mem_inter.mp hs).2 a₀ ha₀F ((G.mem_neighborFinset a₀ s).mp (mem_inter.mp hs).1).symm
          obtain ⟨⟨haz, haS⟩, hfa⟩ := (mem_filter.mp ha₀F).2
          have hsub_a0 : G.neighborFinset a₀ ⊆ insert z ((fib i_big).erase a₀) := fun x hx => by
            have hax := (G.mem_neighborFinset a₀ x).mp hx
            by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
            by_cases hxS : x ∈ S; exact absurd hax.symm (hex_edge_SF x hxS a₀ ha₀F)
            exact mem_insert_of_mem (mem_erase.mpr ⟨hax.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
              (hno ⟨a₀, haz, haS⟩ ⟨x, hxz, hxS⟩ hax).symm.trans hfa⟩⟩)
          have hdeg_a0 := hrest a₀ haz; rw [← G.card_neighborFinset_eq_degree] at hdeg_a0
          have hmiss_a0 : ((fib i_big).erase a₀ \ G.neighborFinset a₀).card ≤ (fib i_big).card - 5 := by
            have hsub2 : G.neighborFinset a₀ ⊆ insert z (G.neighborFinset a₀ ∩ (fib i_big).erase a₀) := fun x hx => by
              rcases mem_insert.mp (hsub_a0 hx) with rfl | hF
              · exact mem_insert_self _ _
              · exact mem_insert_of_mem (mem_inter.mpr ⟨hx, hF⟩)
            have h1 := (card_le_card hsub2).trans (card_insert_le _ _)
            rw [card_sdiff, card_erase_of_mem ha₀F]; omega
          obtain ⟨s₀, hs₀S⟩ := card_pos.mp (by omega : 0 < S.card)
          let D := ({a₀, z, w₁, s₀} : Finset V)
          have hD_c : D.card ≤ 4 := by
            dsimp only [D]
            have h1 := card_insert_le a₀ ({z, w₁, s₀} : Finset V)
            have h2 := card_insert_le z ({w₁, s₀} : Finset V)
            have h3 := card_insert_le w₁ ({s₀} : Finset V)
            have h3' : ({w₁, s₀} : Finset V).card ≤ 2 := by simpa using h3
            omega
          have hD_conn : (G.induce (D : Set V)).Connected :=
            connected_insert_of_adj G ({z, w₁, s₀} : Finset V)
              (connected_insert_of_adj G ({w₁, s₀} : Finset V)
                (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G (hw₁_S s₀ hs₀S)))
                z w₁ (mem_insert_self _ _) hw₁_z.symm)
              a₀ z (mem_insert_self _ _) ha₀z
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_sub : Uncov ⊆ (fib i_big).erase a₀ \ G.neighborFinset a₀ := fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            rcases hpart v with rfl | hvS | ⟨j, hvj⟩
            · exact absurd (mem_insert_of_mem (mem_insert_self _ _)) hvnotD
            · exact absurd (hw₁_S v hvS) (hvno w₁ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
            · by_cases hji : j = i_big
              · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hvnotD (h ▸ mem_insert_self _ _), hji ▸ hvj⟩,
                  fun h => hvno a₀ (mem_insert_self _ _) ((G.mem_neighborFinset a₀ v).mp h)⟩
              · exact absurd (hsing_S' j hji v hvj s₀ hs₀S).symm (hvno s₀ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))
          have hUncov_le : Uncov.card ≤ Δ - 6 := (card_le_card hUncov_sub).trans (by omega)
          have habs := cds_absorption G hConn D ⟨a₀, mem_insert_self _ _⟩ hD_conn
          have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
          have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
          push_cast at h10r
          have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
          linarith
      · exact S5_k5_sock_nosz_proved G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno hΔ7 hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb hfull_of_S5 hS_sub_cov hex_i1 i_big hfib_big hΔ67 S1 hS1_ge4 hoth_le2 hex_2 hall1 hfib_eq hsing_S' j₁ hj₁_ne w₁ hw₁ hw₁_S hw₁_z_if hzw_ex
  · -- `∀ i : Fin 6, (fib i).card ≤ 4` (socket `S5_k5_sock_nobig_allbad6`)
    have hbig4 : ∀ i : Fin 6, (fib i).card ≤ 4 := fun i => by
      by_contra h; exact hex_big ⟨i, by omega⟩
    exact S5_k5_nobig2_proved6 G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno
      hΔ7 hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb hfull_of_S5
      hS_sub_cov hbig4 sock_nobig

end WOWII190
