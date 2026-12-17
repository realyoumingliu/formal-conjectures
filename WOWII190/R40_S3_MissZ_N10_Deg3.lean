import WOWII190.R40_S3_MissZ_N10_Deg4
import WOWII190.R40_S3_MissZ_N10_OneTough
import WOWII190.R40_S3_MissZ_K1
import WOWII190.R40_S3_MissZ_T2

/-!
# `R40_S3_MissZ_N10_Deg3.lean` — Complete Closure of the `n = 10` Miss-Z Socket (`missZ_socket_n10`)

0 `sorry`, 0 custom axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Section 1: Basic `Fin 9` / `Fin 10` Path Extraction & Splice Helpers -/

private lemma isTraceable_of_inj10 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 10) (g : Fin 10 → V)
    (hinj : Function.Injective g)
    (hadj : ∀ i : Fin 9, G.Adj (g i.castSucc) (g i.succ)) :
    IsTraceable G :=
  isTraceable_of_pathVec_card G ⟨g, hinj, hadj⟩ (by rw [hcard])

private lemma hamPath9_of_traceable_delZ {G : SimpleGraph V} [DecidableRel G.Adj]
    {z : V} (hcard : Fintype.card V = 10)
    (htr : IsTraceable (G.induce {v : V | v ≠ z})) :
    ∃ P : Fin 9 → V, Function.Injective P ∧ (∀ i : Fin 9, P i ≠ z) ∧
      ∀ i : Fin 8, G.Adj (P i.castSucc) (P i.succ) := by
  let H := G.induce {v : V | v ≠ z}
  obtain ⟨u, v, w, (hw : w.IsHamiltonian)⟩ := htr
  have hcardH : Fintype.card {v : V | v ≠ z} = 9 := by
    have hsub : (Finset.univ.filter fun x : V => x ∈ ({v : V | v ≠ z} : Set V)) =
        Finset.univ.erase z := by ext x; simp
    rw [Fintype.card_subtype, hsub, Finset.card_erase_of_mem (Finset.mem_univ z),
      Finset.card_univ, hcard]
  have hnd : w.support.Nodup := hw.isPath.support_nodup
  have hmem_all : ∀ x : {v : V | v ≠ z}, x ∈ w.support := hw.mem_support
  have hlen : w.support.length = 9 := by
    have heq : w.support.toFinset = Finset.univ := by
      ext x; simp [hmem_all x]
    have h1 := List.toFinset_card_of_nodup hnd
    rw [heq, Finset.card_univ, hcardH] at h1
    exact h1.symm
  let P : Fin 9 → V := fun i => (w.support.get ⟨i.1, by omega⟩).1
  have hPinj : Function.Injective P := by
    intro i j hij
    have hsub : w.support[i.1]'(by omega) = w.support[j.1]'(by omega) := Subtype.ext hij
    have heq := (List.Nodup.getElem_inj_iff hnd).mp hsub
    exact Fin.ext heq
  have hPnez : ∀ i : Fin 9, P i ≠ z := fun i => (w.support.get ⟨i.1, by omega⟩).2
  have hPadj : ∀ i : Fin 8, G.Adj (P i.castSucc) (P i.succ) := fun i =>
    (List.isChain_iff_getElem.mp w.isChain_adj_support) i.1 (by omega)
  exact ⟨P, hPinj, hPnez, hPadj⟩

private def spliceZ (k : Nat) (hk : k ≤ 9) (P : Fin 9 → V) (z : V) (t : Fin 10) : V :=
  if h1 : t.1 < k then P ⟨t.1, by omega⟩
  else if h2 : t.1 = k then z
  else P ⟨t.1 - 1, by omega⟩

private lemma spliceZ_injective (k : Nat) (hk : k ≤ 9) (P : Fin 9 → V) (z : V)
    (hPinj : Function.Injective P) (hPnez : ∀ i, P i ≠ z) :
    Function.Injective (spliceZ k hk P z) := by
  intro t1 t2 ht
  unfold spliceZ at ht
  split_ifs at ht with l1 l2 e2 e1 l2' e2'
  · exact Fin.ext (by simpa using congrArg Fin.val (hPinj ht))
  · exact absurd ht (hPnez _)
  · have := congrArg Fin.val (hPinj ht); simp at this; omega
  · exact absurd ht.symm (hPnez _)
  · exact Fin.ext (by omega)
  · exact absurd ht.symm (hPnez _)
  · have := congrArg Fin.val (hPinj ht); simp at this; omega
  · exact absurd ht (hPnez _)
  · have := congrArg Fin.val (hPinj ht); simp at this; exact Fin.ext (by omega)

private lemma isTraceable_spliceZ {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 10) (k : Nat) (hk : k ≤ 9)
    (P : Fin 9 → V) (z : V) (hPinj : Function.Injective P) (hPnez : ∀ i, P i ≠ z)
    (hPadj : ∀ i : Fin 8, G.Adj (P i.castSucc) (P i.succ))
    (hleft : ∀ hlt : 0 < k, G.Adj (P ⟨k - 1, by omega⟩) z)
    (hright : ∀ hlt : k < 9, G.Adj z (P ⟨k, hlt⟩)) :
    IsTraceable G := by
  refine isTraceable_of_inj10 hcard (spliceZ k hk P z)
    (spliceZ_injective k hk P z hPinj hPnez) ?_
  intro t
  have hcs : t.castSucc.1 = t.1 := rfl
  have hsc : t.succ.1 = t.1 + 1 := rfl
  unfold spliceZ
  by_cases h1 : t.1 + 1 < k
  · have l1 : t.castSucc.1 < k := by omega
    have l2 : t.succ.1 < k := by omega
    rw [dif_pos l1, dif_pos l2]
    exact hPadj ⟨t.1, by omega⟩
  · by_cases h2 : t.1 + 1 = k
    · have l1 : t.castSucc.1 < k := by omega
      have l2 : ¬ (t.succ.1 < k) := by omega
      have e2 : t.succ.1 = k := by omega
      rw [dif_pos l1, dif_neg l2, dif_pos e2]
      have hkt : (⟨t.castSucc.1, by omega⟩ : Fin 9) = ⟨k - 1, by omega⟩ :=
        Fin.ext (by simp [hcs]; omega)
      rw [hkt]; exact hleft (by omega)
    · by_cases h3 : t.1 = k
      · have l1 : ¬ (t.castSucc.1 < k) := by omega
        have e1 : t.castSucc.1 = k := by omega
        have l2 : ¬ (t.succ.1 < k) := by omega
        have e2 : t.succ.1 ≠ k := by omega
        rw [dif_neg l1, dif_pos e1, dif_neg l2, dif_neg e2]
        have hkt : (⟨t.succ.1 - 1, by omega⟩ : Fin 9) = ⟨k, by omega⟩ :=
          Fin.ext (by simp [hsc]; omega)
        rw [hkt]; exact hright (by omega)
      · have l1 : ¬ (t.castSucc.1 < k) := by omega
        have e1 : t.castSucc.1 ≠ k := by omega
        have l2 : ¬ (t.succ.1 < k) := by omega
        have e2 : t.succ.1 ≠ k := by omega
        rw [dif_neg l1, dif_neg e1, dif_neg l2, dif_neg e2]
        have hlt8 : t.1 - 1 < 8 := by omega
        have h1' : (⟨t.castSucc.1 - 1, by omega⟩ : Fin 9) = (⟨t.1 - 1, hlt8⟩ : Fin 8).castSucc :=
          Fin.ext (by simp [hcs])
        have h2' : (⟨t.succ.1 - 1, by omega⟩ : Fin 9) = (⟨t.1 - 1, hlt8⟩ : Fin 8).succ :=
          Fin.ext (by simp [hsc]; omega)
        rw [h1', h2']; exact hPadj ⟨t.1 - 1, hlt8⟩

/-! ## Section 2: `deg_G a = 3 ∧ a ~ b` Closure -/

private lemma n10_deg3_adj_ab_traceable {G : SimpleGraph V} [DecidableRel G.Adj]
    {z a b : V} (hcard : Fintype.card V = 10)
    (hza : G.Adj z a) (hzb : G.Adj z b) (hab : G.Adj a b)
    (hda : G.degree a ≤ 3)
    (P : Fin 9 → V) (hPinj : Function.Injective P) (hPnez : ∀ i, P i ≠ z)
    (hPadj : ∀ i : Fin 8, G.Adj (P i.castSucc) (P i.succ)) :
    IsTraceable G := by
  have hsub : (Finset.univ.image P) = Finset.univ.erase z := by
    refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by
      rw [Finset.card_image_of_injective _ hPinj, Finset.card_univ, Fintype.card_fin,
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, hcard])
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_erase.mpr ⟨hPnez i, Finset.mem_univ _⟩
  have ha_mem : a ∈ Finset.univ.image P := by
    rw [hsub]; exact Finset.mem_erase.mpr ⟨hza.ne.symm, Finset.mem_univ a⟩
  obtain ⟨ia, _, hia⟩ := Finset.mem_image.mp ha_mem
  by_cases h0 : ia.1 = 0
  · refine isTraceable_spliceZ hcard 0 (by omega) P z hPinj hPnez hPadj
      (fun h => absurd h (by omega)) (fun _ => ?_)
    have : (⟨0, by omega⟩ : Fin 9) = ia := Fin.ext h0.symm
    rw [this, hia]; exact hza
  · by_cases h8 : ia.1 = 8
    · refine isTraceable_spliceZ hcard 9 (by omega) P z hPinj hPnez hPadj (fun _ => ?_)
        (fun h => absurd h (by omega))
      have : (⟨9 - 1, by omega⟩ : Fin 9) = ia := Fin.ext (by simp [h8])
      rw [this, hia]; exact hza.symm
    · let ip : Fin 9 := ⟨ia.1 - 1, by omega⟩
      let is : Fin 9 := ⟨ia.1 + 1, by omega⟩
      have hip_ne_is : P ip ≠ P is := fun h => by
        have := congrArg Fin.val (hPinj h); dsimp [ip, is] at this; omega
      have hip_ne_z : P ip ≠ z := hPnez ip
      have his_ne_z : P is ≠ z := hPnez is
      have ha_ip : G.Adj a (P ip) := by
        rw [← hia]
        have h := hPadj ⟨ia.1 - 1, by omega⟩
        have h1 : (⟨ia.1 - 1, by omega⟩ : Fin 8).castSucc = ip := Fin.ext rfl
        have h2 : (⟨ia.1 - 1, by omega⟩ : Fin 8).succ = ia := Fin.ext (by simp; omega)
        rw [h1, h2] at h; exact h.symm
      have ha_is : G.Adj a (P is) := by
        rw [← hia]
        have h := hPadj ⟨ia.1, by omega⟩
        have h1 : (⟨ia.1, by omega⟩ : Fin 8).castSucc = ia := Fin.ext rfl
        have h2 : (⟨ia.1, by omega⟩ : Fin 8).succ = is := Fin.ext (by simp [is])
        rw [h1, h2] at h; exact h
      have hsub3 : ({z, P ip, P is} : Finset V) ⊆ G.neighborFinset a := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rw [mem_neighborFinset]
        rcases hw with hwz | hwip | hwis
        · rw [hwz]; exact hza.symm
        · rw [hwip]; exact ha_ip
        · rw [hwis]; exact ha_is
      have hcard3 : ({z, P ip, P is} : Finset V).card = 3 := by
        rw [card_insert_of_notMem (by simp [hip_ne_z.symm, his_ne_z.symm]),
          card_pair hip_ne_is]
      have heqN : G.neighborFinset a = {z, P ip, P is} := by
        refine (eq_of_subset_of_card_le hsub3 ?_).symm
        rw [card_neighborFinset_eq_degree, hcard3]; exact hda
      have hbN : b ∈ ({z, P ip, P is} : Finset V) := by
        rw [← heqN, mem_neighborFinset]; exact hab
      simp only [mem_insert, mem_singleton] at hbN
      rcases hbN with hbz | hbip | hbis
      · exact absurd (hbz ▸ hzb) (G.loopless.irrefl z)
      · refine isTraceable_spliceZ hcard ia.1 (by omega) P z hPinj hPnez hPadj (fun _ => ?_) (fun _ => ?_)
        · have : (⟨ia.1 - 1, by omega⟩ : Fin 9) = ip := rfl
          rw [this, ← hbip]; exact hzb.symm
        · have : (⟨ia.1, by omega⟩ : Fin 9) = ia := Fin.ext rfl
          rw [this, hia]; exact hza
      · refine isTraceable_spliceZ hcard (ia.1 + 1) (by omega) P z hPinj hPnez hPadj (fun _ => ?_) (fun _ => ?_)
        · have : (⟨ia.1 + 1 - 1, by omega⟩ : Fin 9) = ia := Fin.ext (by simp)
          rw [this, hia]; exact hza.symm
        · have : (⟨ia.1 + 1, by omega⟩ : Fin 9) = is := rfl
          rw [this, ← hbis]; exact hzb

/-! ## Section 3: `t = 2` Refutation (`deg a = deg b = 3`, `¬ a ~ b`) -/

private lemma n10_deg3_t2_contra {G : SimpleGraph V} [DecidableRel G.Adj]
    {z a b : V} (hcard : Fintype.card V = 10)
    (h2a : ∀ u : V, IsConnectedSet G (Finset.univ.erase u))
    (hza : G.Adj z a) (hzb : G.Adj z b) (hNab : G.neighborFinset z = {a, b}) (hab : a ≠ b)
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hda : G.degree a = 3) (hdb : G.degree b = 3)
    (htoughJ : IsOneTough (JoinK1 G)) :
    (compSet G (Finset.univ \ ({a, b} : Finset V))).card ≤ 2 := by
  classical
  set C : Finset V := Finset.univ \ ({a, b} : Finset V)
  have hle3 : (compSet G C).card ≤ 3 :=
    oneTough_joinK1_comps_le_three G htoughJ hab hza.ne hzb.ne
  by_contra hgt2
  have h3 : (compSet G C).card = 3 := by omega
  have hzC : z ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [hza.ne, hzb.ne]⟩
  have hCz_eq : compOf G C z = {z} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ⟨hzC, reachIn_refl hzC⟩, fun w hw => ?_⟩
    have hreach := (Finset.mem_filter.mp hw).2
    obtain ⟨p, hp⟩ := hreach
    cases p with
    | nil => rfl
    | @cons _ x _ hzx _ =>
      have hxC : x ∈ C := hp x (by simp)
      have hxab : x = a ∨ x = b := by
        have := (G.mem_neighborFinset z x).mpr hzx
        rw [hNab, Finset.mem_insert, Finset.mem_singleton] at this; exact this
      exfalso
      rcases hxab with hxa | hxb
      · exact (Finset.mem_sdiff.mp hxC).2 (by rw [hxa]; simp)
      · exact (Finset.mem_sdiff.mp hxC).2 (by rw [hxb]; simp)
  have hCz_mem : compOf G C z ∈ compSet G C := Finset.mem_image_of_mem _ hzC
  have her2 : ((compSet G C).erase (compOf G C z)).card = 2 := by
    rw [Finset.card_erase_of_mem hCz_mem, h3]
  obtain ⟨K1, K2, hK12, hKeq2⟩ := Finset.card_eq_two.mp her2
  have hK1_er : K1 ∈ (compSet G C).erase (compOf G C z) := by rw [hKeq2]; simp
  have hK2_er : K2 ∈ (compSet G C).erase (compOf G C z) := by rw [hKeq2]; simp
  have hK1_mem : K1 ∈ compSet G C := Finset.mem_of_mem_erase hK1_er
  have hK2_mem : K2 ∈ compSet G C := Finset.mem_of_mem_erase hK2_er
  have hK1_nez : K1 ≠ compOf G C z := (Finset.mem_erase.mp hK1_er).1
  have hK2_nez : K2 ≠ compOf G C z := (Finset.mem_erase.mp hK2_er).1
  obtain ⟨x1, hx1C, hx1_eq⟩ := Finset.mem_image.mp hK1_mem
  obtain ⟨x2, hx2C, hx2_eq⟩ := Finset.mem_image.mp hK2_mem
  have hx1z : ¬ ReachIn G C x1 z := fun hr => hK1_nez (by rw [← hx1_eq]; exact compOf_eq_of_reachIn hr)
  have hx2z : ¬ ReachIn G C x2 z := fun hr => hK2_nez (by rw [← hx2_eq]; exact compOf_eq_of_reachIn hr)
  have hdisj12 : Disjoint K1 K2 := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    have h1 : compOf G C v = K1 := by rw [← hx1_eq]; exact (compOf_eq_of_reachIn (Finset.mem_filter.mp (hx1_eq ▸ hv1)).2).symm
    have h2 : compOf G C v = K2 := by rw [← hx2_eq]; exact (compOf_eq_of_reachIn (Finset.mem_filter.mp (hx2_eq ▸ hv2)).2).symm
    exact hK12 (h1.symm.trans h2)
  have hK1_subC : K1 ⊆ C := fun v hv => (Finset.mem_filter.mp (hx1_eq ▸ hv)).1
  have hK2_subC : K2 ⊆ C := fun v hv => (Finset.mem_filter.mp (hx2_eq ▸ hv)).1
  have hC8 : C.card = 8 := by
    have hsub : ({a, b} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, hcard, Finset.card_pair hab]
  have hz_notK1 : z ∉ K1 := fun hz1 => hx1z (Finset.mem_filter.mp (hx1_eq ▸ hz1)).2
  have hz_notK2 : z ∉ K2 := fun hz2 => hx2z (Finset.mem_filter.mp (hx2_eq ▸ hz2)).2
  have hK12_sum : K1.card + K2.card ≤ 7 := by
    have hsub : insert z (K1 ∪ K2) ⊆ C := Finset.insert_subset_iff.mpr ⟨hzC, Finset.union_subset hK1_subC hK2_subC⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hz_notK1, hz_notK2]),
      Finset.card_union_of_disjoint hdisj12, hC8] at hc
    omega
  have hsmall : ∀ K K' : Finset V, K ∈ compSet G C → K' ∈ compSet G C → K ≠ K' →
      K ≠ compOf G C z → K' ≠ compOf G C z → Disjoint K K' → K.card ≤ 3 → False := by
    intro K K' hKm hK'm hKK' hKnz hK'nz hdisj hKle3
    obtain ⟨x, hxC, hx_eq⟩ := Finset.mem_image.mp hKm
    obtain ⟨x', hx'C, hx'_eq⟩ := Finset.mem_image.mp hK'm
    have hxz : ¬ ReachIn G C x z := fun hr => hKnz (by rw [← hx_eq]; exact compOf_eq_of_reachIn hr)
    have hx'z : ¬ ReachIn G C x' z := fun hr => hK'nz (by rw [← hx'_eq]; exact compOf_eq_of_reachIn hr)
    have hK_ge2 : 2 ≤ K.card := by
      rw [← hx_eq]; exact compOf_delZ_card_ge_two hrest hxC hxz
    have hzN : ∀ w : V, G.Adj z w → w = a ∨ w = b := fun w hw => by
      have := (G.mem_neighborFinset z w).mpr hw
      rw [hNab, Finset.mem_insert, Finset.mem_singleton] at this; exact this
    obtain ⟨ya, hyaK, hyaa⟩ := compOf_delZ_hits_a h2a hza hzb hzN hxC hxz
    obtain ⟨yb, hybK, hybb⟩ := compOf_delZ_hits_b h2a hza hzb hzN hxC hxz
    obtain ⟨ya', hya'K, hya'a⟩ := compOf_delZ_hits_a h2a hza hzb hzN hx'C hx'z
    obtain ⟨yb', hyb'K, hyb'b⟩ := compOf_delZ_hits_b h2a hza hzb hzN hx'C hx'z
    rw [hx_eq] at hyaK hybK
    rw [hx'_eq] at hya'K hyb'K
    have ha_le1 : (G.neighborFinset a ∩ K).card ≤ 1 := by
      have hsub : insert z (insert ya' (G.neighborFinset a ∩ K)) ⊆ G.neighborFinset a := by
        intro w hw
        simp only [mem_insert] at hw
        rcases hw with hwz | hwya' | hw
        · rw [hwz]; exact (G.mem_neighborFinset a z).mpr hza.symm
        · rw [hwya']; exact (G.mem_neighborFinset a ya').mpr hya'a.symm
        · exact (Finset.mem_inter.mp hw).1
      have hz_notK : z ∉ K := fun hz => hxz (Finset.mem_filter.mp (hx_eq ▸ hz)).2
      have hz_notK' : z ∉ K' := fun hz => hx'z (Finset.mem_filter.mp (hx'_eq ▸ hz)).2
      have hz_not1 : z ∉ insert ya' (G.neighborFinset a ∩ K) := by
        intro h; simp only [mem_insert] at h
        rcases h with h1 | h1
        · exact hz_notK' (h1 ▸ hya'K)
        · exact hz_notK (Finset.mem_inter.mp h1).2
      have hya'_notK : ya' ∉ G.neighborFinset a ∩ K := fun h =>
        Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp h).2 hya'K
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hz_not1, Finset.card_insert_of_notMem hya'_notK,
        G.card_neighborFinset_eq_degree, hda] at hc
      omega
    have hb_le1 : (G.neighborFinset b ∩ K).card ≤ 1 := by
      have hsub : insert z (insert yb' (G.neighborFinset b ∩ K)) ⊆ G.neighborFinset b := by
        intro w hw
        simp only [mem_insert] at hw
        rcases hw with hwz | hwyb' | hw
        · rw [hwz]; exact (G.mem_neighborFinset b z).mpr hzb.symm
        · rw [hwyb']; exact (G.mem_neighborFinset b yb').mpr hyb'b.symm
        · exact (Finset.mem_inter.mp hw).1
      have hz_notK : z ∉ K := fun hz => hxz (Finset.mem_filter.mp (hx_eq ▸ hz)).2
      have hz_notK' : z ∉ K' := fun hz => hx'z (Finset.mem_filter.mp (hx'_eq ▸ hz)).2
      have hz_not1 : z ∉ insert yb' (G.neighborFinset b ∩ K) := by
        intro h; simp only [mem_insert] at h
        rcases h with h1 | h1
        · exact hz_notK' (h1 ▸ hyb'K)
        · exact hz_notK (Finset.mem_inter.mp h1).2
      have hyb'_notK : yb' ∉ G.neighborFinset b ∩ K := fun h =>
        Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp h).2 hyb'K
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hz_not1, Finset.card_insert_of_notMem hyb'_notK,
        G.card_neighborFinset_eq_degree, hdb] at hc
      omega
    have hsum_deg : ∑ v ∈ K, G.degree v ≤ K.card * (K.card - 1) + 2 := by
      have hsub_v : ∀ v ∈ K, G.degree v ≤ (K.card - 1) +
          (if v ∈ G.neighborFinset a ∩ K then 1 else 0) +
          (if v ∈ G.neighborFinset b ∩ K then 1 else 0) := fun v hv => by
        have hsubN : G.neighborFinset v ⊆
            (K.erase v) ∪ (if v ∈ G.neighborFinset a ∩ K then {a} else ∅) ∪
            (if v ∈ G.neighborFinset b ∩ K then {b} else ∅) := fun w hw => by
          have hvw := (G.mem_neighborFinset v w).mp hw
          have hv_mem : v ∈ compOf G C x := hx_eq.symm ▸ hv
          rcases compOf_delZ_neighbor_sub hv_mem hvw with hwK | hwa | hwb
          · have hwK' : w ∈ K := hx_eq ▸ hwK
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hvw.ne.symm, hwK'⟩))
          · have hva : v ∈ G.neighborFinset a ∩ K :=
              Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a v).mpr (hwa ▸ hvw).symm, hv⟩
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (by rw [if_pos hva, hwa]; simp))
          · have hvb : v ∈ G.neighborFinset b ∩ K :=
              Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b v).mpr (hwb ▸ hvw).symm, hv⟩
            exact Finset.mem_union_right _ (by rw [if_pos hvb, hwb]; simp)
        have hc := Finset.card_le_card hsubN
        have hc_le : ((K.erase v) ∪ (if v ∈ G.neighborFinset a ∩ K then {a} else ∅) ∪
            (if v ∈ G.neighborFinset b ∩ K then {b} else ∅)).card ≤
            (K.erase v).card + (if v ∈ G.neighborFinset a ∩ K then 1 else 0) +
            (if v ∈ G.neighborFinset b ∩ K then 1 else 0) := by
          have h1 := Finset.card_union_le ((K.erase v) ∪ (if v ∈ G.neighborFinset a ∩ K then {a} else ∅))
            (if v ∈ G.neighborFinset b ∩ K then {b} else ∅)
          have h2 := Finset.card_union_le (K.erase v) (if v ∈ G.neighborFinset a ∩ K then {a} else ∅)
          have hca : (if v ∈ G.neighborFinset a ∩ K then ({a} : Finset V) else ∅).card =
              if v ∈ G.neighborFinset a ∩ K then 1 else 0 := by split_ifs <;> simp
          have hcb : (if v ∈ G.neighborFinset b ∩ K then ({b} : Finset V) else ∅).card =
              if v ∈ G.neighborFinset b ∩ K then 1 else 0 := by split_ifs <;> simp
          omega
        rw [G.card_neighborFinset_eq_degree] at hc
        rw [Finset.card_erase_of_mem hv] at hc_le
        omega
      have ha_sum : (∑ v ∈ K, if v ∈ G.neighborFinset a ∩ K then 1 else 0) =
          (G.neighborFinset a ∩ K).card := by
        simp only [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter]
        rw [Finset.inter_eq_right.mpr Finset.inter_subset_right]
      have hb_sum : (∑ v ∈ K, if v ∈ G.neighborFinset b ∩ K then 1 else 0) =
          (G.neighborFinset b ∩ K).card := by
        simp only [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter]
        rw [Finset.inter_eq_right.mpr Finset.inter_subset_right]
      calc ∑ v ∈ K, G.degree v
          ≤ ∑ v ∈ K, ((K.card - 1) + (if v ∈ G.neighborFinset a ∩ K then 1 else 0) +
              (if v ∈ G.neighborFinset b ∩ K then 1 else 0)) := Finset.sum_le_sum hsub_v
        _ = K.card * (K.card - 1) + (G.neighborFinset a ∩ K).card + (G.neighborFinset b ∩ K).card := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
                ha_sum, hb_sum]
        _ ≤ K.card * (K.card - 1) + 2 := by omega
    have hsum_lb : 3 * K.card ≤ ∑ v ∈ K, G.degree v := by
      calc 3 * K.card = ∑ _v ∈ K, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ K, G.degree v := Finset.sum_le_sum fun v hv => by
            have hvz : v ≠ z := fun h => hxz (Finset.mem_filter.mp (hx_eq ▸ (h ▸ hv))).2
            exact hrest v hvz
    rcases (by omega : K.card = 2 ∨ K.card = 3) with hk2 | hk3
    · rw [hk2] at hsum_lb hsum_deg; omega
    · rw [hk3] at hsum_lb hsum_deg; omega
  by_cases hle3' : K1.card ≤ 3
  · exact hsmall K1 K2 hK1_mem hK2_mem hK12 hK1_nez hK2_nez hdisj12 hle3'
  · exact hsmall K2 K1 hK2_mem hK1_mem hK12.symm hK2_nez hK1_nez hdisj12.symm (by omega)

/-! ## Section 4: `t = 1` + `¬ IsOneTough (G - z)` Finite `decide` Kernels -/

private def k1PathEdge (m : Nat) (extra : List (Nat × Nat)) (bits : Nat) (u v : Nat) : Bool :=
  if u == v then false
  else if (u + 1 == v && v < m) || (v + 1 == u && u < m) then true
  else if (u == m - 1 && v == m) || (v == m - 1 && u == m) then true
  else
    let a := min u v
    let b := max u v
    (List.range extra.length).any fun idx =>
      match extra[idx]? with
      | some (x, y) => x == a && y == b && ((bits >>> idx) &&& 1 == 1)
      | none => false

private def k1ExtraPairs (m : Nat) : List (Nat × Nat) :=
  ((List.range m).flatMap fun u =>
    (List.range m).filterMap fun v =>
      if u + 1 < v then some (u, v) else none) ++
  ((List.range (m - 1)).map fun u => (u, m))

private def k1Deg (m : Nat) (extra : List (Nat × Nat)) (bits : Nat) (u : Nat) : Nat :=
  (List.range (m + 1)).countP fun v => k1PathEdge m extra bits u v

private def k1TwoConnOk (m : Nat) (extra : List (Nat × Nat)) (bits : Nat) (a : Nat) : Bool :=
  if m < 5 then true
  else
    (List.range m).all fun v =>
      if v == a then true
      else
        (List.range 32).all fun tmask =>
          if tmask == 0 then true
          else
            let inT (x : Nat) : Bool := x < m && (((tmask >>> x) &&& 1) == 1)
            let validT := (List.range m).all fun x => !inT x || (x != v && x != a)
            if !validT then true
            else
              (List.range m).any fun x =>
                inT x && (List.range (m + 1)).any fun y =>
                  y != v && !inT y && k1PathEdge m extra bits x y

private def k1HasHamToSGo (m : Nat) (extra : List (Nat × Nat)) (bits : Nat) :
    Nat → Nat → Nat → Bool
  | 0, _, last => k1PathEdge m extra bits last m
  | fuel + 1, mask, last =>
      (List.range m).any fun nxt =>
        (((mask >>> nxt) &&& 1) == 0) &&
          k1PathEdge m extra bits last nxt &&
          k1HasHamToSGo m extra bits fuel (mask ||| (1 <<< nxt)) nxt

private def k1HasHamToS (m : Nat) (extra : List (Nat × Nat)) (bits : Nat) (a : Nat) : Bool :=
  k1HasHamToSGo m extra bits (m - 1) (1 <<< a) a

private def k1CheckBits (m : Nat) (extra : List (Nat × Nat)) (bits : Nat) : Bool :=
  (List.range m).all fun a =>
    if k1Deg m extra bits a != 2 then true
    else if !((List.range m).all fun u => u == a || 3 ≤ k1Deg m extra bits u) then true
    else if k1HasHamToS m extra bits a then true
    else !k1TwoConnOk m extra bits a

private def k1AllOk (m : Nat) : Bool :=
  let extra := k1ExtraPairs m
  if extra.length ≤ 6 then
    (List.range (1 <<< extra.length)).all (k1CheckBits m extra)
  else
    let half := 1 <<< (extra.length - 5)
    (List.range half).all fun hi =>
      (List.range 32).all fun lo =>
        k1CheckBits m extra (hi * 32 + lo)

private lemma k1AllOk_3 : k1AllOk 3 = true := by decide
private lemma k1AllOk_4 : k1AllOk 4 = true := by decide
private lemma k1AllOk_5 : k1AllOk 5 = true := by decide

private def k234CheckTuple (mask i j : Nat) : Bool :=
  if i == 0 || 8 ≤ i || j == 0 || 8 ≤ j || !(i + 2 ≤ j) then true
  else
    let inS (x : Nat) : Bool := 1 ≤ x && x ≤ 7 && (((mask >>> (x - 1)) &&& 1) == 1)
    let scount := (List.range 7).countP fun t => ((mask >>> t) &&& 1) == 1
    if scount < 2 || 4 < scount then true
    else if (List.range 7).any fun t => inS (t + 1) && inS (t + 2) then true
    else if inS i && inS j then true
    else if mask == ((1 <<< 1) ||| (1 <<< 3) ||| (1 <<< 5)) && i == 1 && j == 7 then true
    else
      let comp (x : Nat) : Nat := (List.range x).countP fun t => inS t
      (List.range 9).any fun x =>
        if x == i || x == j then false
        else
          let deg := (List.range 9).countP fun y =>
            y != x &&
            (inS x || inS y || comp x == comp y) &&
            (if x == i || y == i then (if x < y then y - x == 1 else x - y == 1) else true) &&
            (if x == j || y == j then (if x < y then y - x == 1 else x - y == 1) else true) &&
            !((x == 0 && y == i + 1) || (y == 0 && x == i + 1)) &&
            !((x == 8 && y + 1 == i) || (y == 8 && x + 1 == i)) &&
            !((x == 0 && y == j + 1) || (y == 0 && x == j + 1)) &&
            !((x == 8 && y + 1 == j) || (y == 8 && x + 1 == j))
          deg < 3

private def k234AllOk : Bool :=
  (List.range 128).all fun mask =>
    (List.range 9).all fun i =>
      (List.range 9).all fun j =>
        k234CheckTuple mask i j

private lemma k234AllOk_true : k234AllOk = true := by decide

/-! ## Section 5: Structural Lifting & `missZ_socket_n10` -/

private lemma bit_eq_testBit (n idx : Nat) : (((n >>> idx) &&& 1 == 1) = n.testBit idx) := by
  simp [Nat.testBit, Nat.and_one_is_mod]

private def encodeBitsAux (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => encodeBitsAux f k ||| (if f k then 1 <<< k else 0)

private lemma encodeBitsAux_lt (f : Nat → Bool) : ∀ k, encodeBitsAux f k < 1 <<< k
  | 0 => by simp [encodeBitsAux]
  | k + 1 => by
    have ih := encodeBitsAux_lt f k
    unfold encodeBitsAux
    simp only [Nat.shiftLeft_eq, one_mul] at ih ⊢
    split_ifs
    · exact Nat.or_lt_two_pow (lt_trans ih (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)))
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))
    · simp only [Nat.or_zero]; exact lt_trans ih (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))

private lemma encodeBitsAux_testBit (f : Nat → Bool) :
    ∀ k idx, idx < k → (encodeBitsAux f k).testBit idx = f idx
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, idx, h => by
    unfold encodeBitsAux
    rw [Nat.testBit_or]
    by_cases hlt : idx < k
    · rw [encodeBitsAux_testBit f k idx hlt]
      split_ifs
      · simp [Nat.testBit_shiftLeft, show k ≤ idx ↔ False from ⟨fun hle => absurd hlt (by omega), False.elim⟩]
      · simp
    · have heq : idx = k := by omega
      subst heq
      have hlt0 : encodeBitsAux f idx < 2 ^ idx := by
        simpa [Nat.shiftLeft_eq] using encodeBitsAux_lt f idx
      have h0 : (encodeBitsAux f idx).testBit idx = false :=
        Nat.testBit_lt_two_pow hlt0
      rw [h0]
      split_ifs with hfk
      · simp [hfk, Nat.testBit_shiftLeft]
      · simp [hfk]

private lemma k1ExtraPairs_mem_iff (m : Nat) (x y : Nat) (hx : x < m) (hy : y < m + 1)
    (hxy : x < y) (hnot_path : ¬ (x + 1 = y ∧ y < m)) (hnot_s : ¬ (x = m - 1 ∧ y = m)) :
    (x, y) ∈ k1ExtraPairs m := by
  unfold k1ExtraPairs
  rw [List.mem_append]
  by_cases hym : y < m
  · left
    rw [List.mem_flatMap]
    refine ⟨x, List.mem_range.mpr hx, ?_⟩
    rw [List.mem_filterMap]
    refine ⟨y, List.mem_range.mpr hym, ?_⟩
    rw [if_pos (by omega)]
  · right
    have hy_eq : y = m := by omega
    subst hy_eq
    rw [List.mem_map]
    exact ⟨x, List.mem_range.mpr (by omega), rfl⟩

private lemma k1HasHamToSGo_extract (m : Nat) (extra : List (Nat × Nat)) (bits : Nat) :
    ∀ (fuel mask last : Nat),
      last < m → ((mask >>> last) &&& 1 == 1) = true →
      k1HasHamToSGo m extra bits fuel mask last = true →
      ∃ p : Fin (fuel + 1) → Nat,
        Function.Injective p ∧
        (∀ i, p i < m) ∧
        (∀ i, ((mask >>> p i) &&& 1 == 1) = false ∨ p i = last) ∧
        p 0 = last ∧
        k1PathEdge m extra bits (p ⟨fuel, Nat.lt_succ_self fuel⟩) m = true ∧
        ∀ t : Nat, (ht : t + 1 < fuel + 1) →
          k1PathEdge m extra bits (p ⟨t, by omega⟩) (p ⟨t + 1, ht⟩) = true
  | 0, mask, last, hlt, hmem, hok => by
    refine ⟨fun _ => last, fun i j _ => Fin.ext (by omega), fun _ => hlt,
      fun _ => Or.inr rfl, rfl, ?_, fun t ht => absurd ht (by omega)⟩
    simpa [k1HasHamToSGo] using hok
  | fuel + 1, mask, last, hlt, hmem, hok => by
    unfold k1HasHamToSGo at hok
    rw [List.any_eq_true] at hok
    obtain ⟨nxt, hnxt_mem, hnxt_ok⟩ := hok
    rw [List.mem_range] at hnxt_mem
    simp only [Bool.and_eq_true, beq_iff_eq] at hnxt_ok
    obtain ⟨⟨hnxt_zero, hadj_ln⟩, hrec⟩ := hnxt_ok
    have hnxt_mask_f : ((mask >>> nxt) &&& 1 == 1) = false := by
      simp [hnxt_zero]
    have hnxt_ne_last : nxt ≠ last := fun h => by
      rw [h, hmem] at hnxt_mask_f; exact Bool.noConfusion hnxt_mask_f
    have hmask'_nxt : (((mask ||| 1 <<< nxt) >>> nxt) &&& 1 == 1) = true := by
      rw [bit_eq_testBit, Nat.testBit_or, Nat.testBit_shiftLeft]
      simp
    obtain ⟨q, hqinj, hqlt, hqmask, hq0, hqlast, hqadj⟩ :=
      k1HasHamToSGo_extract m extra bits fuel (mask ||| 1 <<< nxt) nxt hnxt_mem hmask'_nxt hrec
    let p : Fin (fuel + 2) → Nat := fun i => if hi : i.1 = 0 then last else q ⟨i.1 - 1, by omega⟩
    have hq_not_mask : ∀ i, ((mask >>> q i) &&& 1 == 1) = false := fun i => by
      rcases hqmask i with h | h
      · rw [bit_eq_testBit, Nat.testBit_or, Bool.or_eq_false_iff] at h
        rw [bit_eq_testBit]; exact h.1
      · rw [h]; exact hnxt_mask_f
    have hq_ne_last : ∀ i, q i ≠ last := fun i h => by
      have hf := hq_not_mask i
      rw [h, hmem] at hf; exact Bool.noConfusion hf
    refine ⟨p, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      unfold p at hij
      split_ifs at hij with hi hj hj
      · exact Fin.ext (by omega)
      · exact absurd hij.symm (hq_ne_last _)
      · exact absurd hij (hq_ne_last _)
      · have := congrArg Fin.val (hqinj hij); simp at this; exact Fin.ext (by omega)
    · intro i; unfold p; split_ifs; exact hlt; exact hqlt _
    · intro i; unfold p; split_ifs
      · exact Or.inr rfl
      · exact Or.inl (hq_not_mask _)
    · simp [p]
    · have : p ⟨fuel + 1, Nat.lt_succ_self _⟩ = q ⟨fuel, Nat.lt_succ_self _⟩ := by
        simp [p]
      rw [this]; exact hqlast
    · intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        have h1 : p ⟨0, by omega⟩ = last := by simp [p]
        have h2 : p ⟨1, ht⟩ = q 0 := by simp [p]
        rw [h1, h2, hq0]; exact hadj_ln
      · have h1 : p ⟨t, by omega⟩ = q ⟨t - 1, by omega⟩ := by simp [p, ht0]
        have h2 : p ⟨t + 1, ht⟩ = q ⟨t, by omega⟩ := by dsimp only [p]; simp [ht0]
        rw [h1, h2]
        have hqeq : (⟨t, by omega⟩ : Fin (fuel + 1)) = ⟨t - 1 + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hqeq]
        exact hqadj (t - 1) (by omega)

private lemma countP_range_eq_card_filter (n : Nat) (p : Nat → Bool) :
    (List.range n).countP p = (Finset.univ.filter fun x : Fin n => p x.1 = true).card := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.countP_append, ih, List.countP_cons, List.countP_nil]
    have hbij : (Finset.univ.filter fun x : Fin (k + 1) => p x.1 = true).card =
        (Finset.univ.filter fun x : Fin k => p x.1 = true).card + (if p k = true then 1 else 0) := by
      have hpart : (Finset.univ.filter fun x : Fin (k + 1) => p x.1 = true) =
          (Finset.univ.filter fun x : Fin k => p x.1 = true).map
            ⟨Fin.castSucc, Fin.castSucc_injective k⟩ ∪
          (if p k = true then {Fin.last k} else ∅) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · intro hx
          by_cases hxk : x.1 < k
          · left; exact ⟨⟨x.1, hxk⟩, hx, Fin.ext rfl⟩
          · right; have heq : x = Fin.last k := Fin.ext (by simp; omega)
            rw [heq] at hx ⊢
            have hfl : p (Fin.last k).1 = p k := rfl
            rw [hfl] at hx
            rw [if_pos hx]; simp
        · rintro (⟨y, hy, rfl⟩ | h2)
          · exact hy
          · split_ifs at h2 with hp
            · rw [Finset.mem_singleton.mp h2]; exact hp
            · simp at h2
      rw [hpart, Finset.card_union_of_disjoint]
      · rw [Finset.card_map]; split_ifs <;> simp
      · rw [Finset.disjoint_right]; intro x hx1 hx2
        split_ifs at hx1 with hp
        · rw [Finset.mem_singleton.mp hx1] at hx2
          obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hx2
          have := congrArg Fin.val hy; simp at this; omega
        · simp at hx1
    rw [hbij]
    cases hp : p k <;> simp [hp]

private lemma tmask_nonzero_bit (tmask : Fin 32) (h : tmask.1 ≠ 0) :
    ∃ b : Fin 5, ((tmask.1 >>> b.1) &&& 1 == 1) = true := by
  have hall : ∀ x : Fin 32, x.1 ≠ 0 → ∃ b : Fin 5, ((x.1 >>> b.1) &&& 1 == 1) = true := by decide
  exact hall tmask h

private lemma k1Path_to_walk {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : Nat} (hm3 : 3 ≤ m) (hm5 : m ≤ 5) (hcard_m : m = 3 ∨ m = 4 ∨ m = 5)
    (q : Fin m → V) (hqinj : Function.Injective q)
    (hqadj : ∀ t : Nat, (ht : t + 1 < m) → G.Adj (q ⟨t, by omega⟩) (q ⟨t + 1, ht⟩))
    (s : V) (hs_not : ∀ i : Fin m, q i ≠ s)
    (hms : G.Adj (q ⟨m - 1, by omega⟩) s)
    (ia : Fin m)
    (hdeg_a : (Finset.univ.filter (fun w : V =>
      (w = s ∨ ∃ j : Fin m, q j = w) ∧ G.Adj (q ia) w)).card = 2)
    (hdeg_rest : ∀ j : Fin m, j ≠ ia →
      3 ≤ (Finset.univ.filter (fun w : V =>
        (w = s ∨ ∃ k : Fin m, q k = w) ∧ G.Adj (q j) w)).card)
    (h2_conn : m = 5 → ∀ (v : Fin m), v ≠ ia →
      ∀ (T : Finset (Fin m)), T.Nonempty → v ∉ T → ia ∉ T →
        ∃ x ∈ T, (G.Adj (q x) s ∨ ∃ y : Fin m, y ≠ v ∧ y ∉ T ∧ G.Adj (q x) (q y))) :
    ∃ p : Fin m → V, Function.Injective p ∧ (∀ i : Fin m, ∃ j : Fin m, p i = q j) ∧
      p ⟨0, by omega⟩ = q ia ∧ G.Adj (p ⟨m - 1, by omega⟩) s ∧
      ∀ t : Nat, (ht : t + 1 < m) → G.Adj (p ⟨t, by omega⟩) (p ⟨t + 1, ht⟩) := by
  classical
  let extra := k1ExtraPairs m
  let fv : Nat → V := fun u => if hu : u < m then q ⟨u, hu⟩ else s
  have hfv_inj : ∀ u v : Nat, u < m + 1 → v < m + 1 → fv u = fv v → u = v := by
    intro u v hu hv heq
    unfold fv at heq
    split_ifs at heq with hu' hv' hv'
    · exact congrArg Fin.val (hqinj heq)
    · exact absurd heq (hs_not _)
    · exact absurd heq.symm (hs_not _)
    · omega
  let fbit : Nat → Bool := fun idx =>
    match extra[idx]? with
    | some (x, y) => decide (G.Adj (fv x) (fv y))
    | none => false
  let bits := encodeBitsAux fbit extra.length
  have hbits_lt : bits < 1 <<< extra.length := encodeBitsAux_lt fbit extra.length
  have hnodup : extra.Nodup := by
    rcases hcard_m with rfl | rfl | rfl <;> decide
  have hextra_bounds : ∀ x y, (x, y) ∈ extra → x < y ∧ y < m + 1 := by
    intro x y hmem
    dsimp [extra, k1ExtraPairs] at hmem
    rw [List.mem_append] at hmem
    rcases hmem with h1 | h2
    · rw [List.mem_flatMap] at h1
      obtain ⟨u, hu, h1'⟩ := h1
      rw [List.mem_range] at hu
      rw [List.mem_filterMap] at h1'
      obtain ⟨v, hv, h1''⟩ := h1'
      rw [List.mem_range] at hv
      split_ifs at h1'' with huv
      · injection h1'' with hp; cases hp; omega
    · rw [List.mem_map] at h2
      obtain ⟨u, hu, h2'⟩ := h2
      rw [List.mem_range] at hu
      cases h2'
      omega
  have hedge_iff : ∀ u v : Nat, u < m + 1 → v < m + 1 →
      (k1PathEdge m extra bits u v = true ↔ G.Adj (fv u) (fv v)) := by
    intro u v hu hv
    unfold k1PathEdge
    by_cases huv : u = v
    · subst huv; simp [G.loopless.irrefl]
    · rw [if_neg (by simp [huv])]
      by_cases hp : (u + 1 = v ∧ v < m) ∨ (v + 1 = u ∧ u < m)
      · have hpB : ((u + 1 == v && v < m) || (v + 1 == u && u < m)) = true := by
          rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
        rw [if_pos hpB]
        simp only [true_iff]
        rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hu1 : fv u = q ⟨u, by omega⟩ := dif_pos (by omega)
          have hv1 : fv v = q ⟨u + 1, by omega⟩ := by
            dsimp only [fv]; rw [dif_pos h2]; congr 1; exact Fin.ext h1.symm
          rw [hu1, hv1]; exact hqadj u (by omega)
        · have hv1 : fv v = q ⟨v, by omega⟩ := dif_pos (by omega)
          have hu1 : fv u = q ⟨v + 1, by omega⟩ := by
            dsimp only [fv]; rw [dif_pos h2]; congr 1; exact Fin.ext h1.symm
          rw [hu1, hv1]; exact (hqadj v (by omega)).symm
      · have hpB : ((u + 1 == v && v < m) || (v + 1 == u && u < m)) = false := by
          cases h : ((u + 1 == v && v < m) || (v + 1 == u && u < m))
          · rfl
          · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
            exact hp h
        rw [if_neg (by simp [hpB])]
        by_cases hs : (u = m - 1 ∧ v = m) ∨ (v = m - 1 ∧ u = m)
        · have hsB : ((u == m - 1 && v == m) || (v == m - 1 && u == m)) = true := by
            rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
          rw [if_pos hsB]
          simp only [true_iff]
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hu1 : fv u = q ⟨m - 1, by omega⟩ := by
              dsimp only [fv]; rw [dif_pos (by omega)]; congr 1; exact Fin.ext h1
            have hv1 : fv v = s := by dsimp only [fv]; rw [dif_neg (by omega)]
            rw [hu1, hv1]; exact hms
          · have hv1 : fv v = q ⟨m - 1, by omega⟩ := by
              dsimp only [fv]; rw [dif_pos (by omega)]; congr 1; exact Fin.ext h1
            have hu1 : fv u = s := by dsimp only [fv]; rw [dif_neg (by omega)]
            rw [hu1, hv1]; exact hms.symm
        · have hsB : ((u == m - 1 && v == m) || (v == m - 1 && u == m)) = false := by
            cases h : ((u == m - 1 && v == m) || (v == m - 1 && u == m))
            · rfl
            · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
              exact hs h
          rw [if_neg (by simp [hsB])]
          rw [List.any_eq_true]
          have hmem_ex : (min u v, max u v) ∈ extra := by
            apply k1ExtraPairs_mem_iff m (min u v) (max u v) (by omega) (by omega) (by omega)
            · rintro ⟨h1, h2⟩; apply hp
              by_cases hulv : u < v
              · left; exact ⟨by omega, by omega⟩
              · right; exact ⟨by omega, by omega⟩
            · rintro ⟨h1, h2⟩; apply hs
              by_cases hulv : u < v
              · left; exact ⟨by omega, by omega⟩
              · right; exact ⟨by omega, by omega⟩
          constructor
          · rintro ⟨idx, hidx_r, hidx_ok⟩
            rw [List.mem_range] at hidx_r
            cases hget : extra[idx]? with
            | none => simp [hget] at hidx_ok
            | some pr =>
              rcases pr with ⟨x, y⟩
              simp only [hget, Bool.and_eq_true, beq_iff_eq] at hidx_ok
              obtain ⟨⟨hx, hy⟩, hbit⟩ := hidx_ok
              have hbit' : ((bits >>> idx) &&& 1 == 1) = true := beq_iff_eq.mpr hbit
              rw [bit_eq_testBit, encodeBitsAux_testBit fbit extra.length idx hidx_r] at hbit'
              dsimp [fbit] at hbit'
              rw [hget] at hbit'
              simp only [decide_eq_true_eq] at hbit'
              have hpair : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
                rcases le_total u v with hle | hle
                · left; exact ⟨by omega, by omega⟩
                · right; exact ⟨by omega, by omega⟩
              rcases hpair with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
              · rw [hx', hy'] at hbit'; exact hbit'
              · rw [hx', hy'] at hbit'; exact hbit'.symm
          · intro hadj
            obtain ⟨idx, hidx_lt, hidx_get⟩ := List.mem_iff_getElem.mp hmem_ex
            refine ⟨idx, List.mem_range.mpr hidx_lt, ?_⟩
            have hget : extra[idx]? = some (min u v, max u v) := List.getElem?_eq_some_iff.mpr ⟨hidx_lt, hidx_get⟩
            rw [hget]
            simp only [Bool.and_eq_true, beq_iff_eq, true_and]
            rw [← beq_iff_eq, bit_eq_testBit, encodeBitsAux_testBit fbit extra.length idx hidx_lt]
            dsimp [fbit]
            rw [hget]
            rw [decide_eq_true_eq]
            rcases le_total u v with hle | hle
            · simp only [min_eq_left hle, max_eq_right hle]; exact hadj
            · simp only [min_eq_right hle, max_eq_left hle]; exact hadj.symm
  have hdeg_eq : ∀ u : Fin m,
      k1Deg m extra bits u.1 =
        (Finset.univ.filter (fun w : V => (w = s ∨ ∃ j : Fin m, q j = w) ∧ G.Adj (q u) w)).card := by
    intro u
    unfold k1Deg
    rw [countP_range_eq_card_filter]
    refine Finset.card_bij (fun v _ => fv v.1) (fun v hv => ?_) (fun v1 _ v2 _ h => ?_) (fun w hw => ?_)
    · rw [Finset.mem_filter] at hv ⊢
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · dsimp only [fv]
        split_ifs with hvm
        · right; exact ⟨⟨v.1, hvm⟩, rfl⟩
        · left; rfl
      · have heq : q u = fv u.1 := by dsimp only [fv]; rw [dif_pos u.2]
        rw [heq]
        exact (hedge_iff u.1 v.1 (by omega) v.2).mp hv.2
    · exact Fin.ext (hfv_inj v1.1 v2.1 v1.2 v2.2 h)
    · rw [Finset.mem_filter] at hw
      obtain ⟨_, hw_mem, hadj⟩ := hw
      rcases hw_mem with hws | ⟨j, hwj⟩
      · refine ⟨⟨m, Nat.lt_succ_self m⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          by dsimp only [fv]; rw [dif_neg (by omega), hws]⟩
        rw [hedge_iff u.1 m (by omega) (Nat.lt_succ_self m)]
        have h1' : fv u.1 = q u := dif_pos u.2
        have h2' : fv m = s := dif_neg (by omega)
        rw [h1', h2', ← hws]; exact hadj
      · refine ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          by dsimp only [fv]; rw [dif_pos j.2, hwj]⟩
        rw [hedge_iff u.1 j.1 (by omega) (by omega)]
        have h1' : fv u.1 = q u := dif_pos u.2
        have h2' : fv j.1 = q j := dif_pos j.2
        rw [h1', h2', hwj]; exact hadj
  have hall_ok : k1AllOk m = true := by
    rcases hcard_m with rfl | rfl | rfl
    · exact k1AllOk_3
    · exact k1AllOk_4
    · exact k1AllOk_5
  have hcheck : k1CheckBits m extra bits = true := by
    dsimp only [k1AllOk] at hall_ok
    split_ifs at hall_ok with hlen
    · rw [List.all_eq_true] at hall_ok
      exact hall_ok bits (List.mem_range.mpr hbits_lt)
    · rw [List.all_eq_true] at hall_ok
      have heq : 1 <<< extra.length = 32 * (1 <<< (extra.length - 5)) := by
        have hex : extra.length = 5 + (extra.length - 5) := by dsimp [extra]; omega
        conv_lhs => rw [hex]
        rw [Nat.shiftLeft_eq, Nat.pow_add, Nat.shiftLeft_eq]
        have h32 : (2 : Nat) ^ 5 = 32 := rfl
        rw [h32]; ring
      have hdiv : bits / 32 < 1 <<< (extra.length - 5) :=
        Nat.div_lt_of_lt_mul (by rw [← heq]; exact hbits_lt)
      have h1 := hall_ok (bits / 32) (List.mem_range.mpr hdiv)
      rw [List.all_eq_true] at h1
      have h2 := h1 (bits % 32) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
      have : bits / 32 * 32 + bits % 32 = bits := Nat.div_add_mod' bits 32
      rwa [this] at h2
  unfold k1CheckBits at hcheck
  rw [List.all_eq_true] at hcheck
  have hia := hcheck ia.1 (List.mem_range.mpr ia.2)
  have hda2 : k1Deg m extra bits ia.1 = 2 := by rw [hdeg_eq ia]; exact hdeg_a
  have hia1 : (k1Deg m extra bits ia.1 != 2) = false := by simp [hda2]
  rw [hia1] at hia; simp only [Bool.false_eq_true, ↓reduceIte] at hia
  have hrestB : ((List.range m).all fun u => u == ia.1 || 3 ≤ k1Deg m extra bits u) = true := by
    rw [List.all_eq_true]
    intro u hu
    rw [List.mem_range] at hu
    by_cases huia : u = ia.1
    · simp [huia]
    · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      right
      have hne : (⟨u, hu⟩ : Fin m) ≠ ia := fun h => huia (congrArg Fin.val h)
      rw [hdeg_eq ⟨u, hu⟩]
      exact hdeg_rest ⟨u, hu⟩ hne
  rw [hrestB] at hia; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hia
  have hham : k1HasHamToS m extra bits ia.1 = true := by
    by_contra hnf
    have hnf' : k1HasHamToS m extra bits ia.1 = false := Bool.eq_false_iff.mpr hnf
    rw [hnf'] at hia; simp only [Bool.false_eq_true, ↓reduceIte] at hia
    have h2b : k1TwoConnOk m extra bits ia.1 = true := by
      unfold k1TwoConnOk
      split_ifs with hm_lt
      · rfl
      · have hm5' : m = 5 := by omega
        subst hm5'
        rw [List.all_eq_true]; intro v hv
        rw [List.mem_range] at hv
        by_cases hvia : v = ia.1
        · simp [hvia]
        · rw [if_neg (by simp [hvia])]
          rw [List.all_eq_true]; intro tmask htmask
          rw [List.mem_range] at htmask
          by_cases ht0 : tmask = 0
          · simp [ht0]
          · rw [if_neg (by simp [ht0])]
            by_cases hvalid : ((List.range 5).all fun x => !(x < 5 && ((tmask >>> x) &&& 1 == 1)) || (x != v && x != ia.1)) = true
            · simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              let T : Finset (Fin 5) := Finset.univ.filter fun x : Fin 5 => ((tmask >>> x.1) &&& 1 == 1) = true
              have hTne : T.Nonempty := by
                obtain ⟨b, hb⟩ := tmask_nonzero_bit ⟨tmask, htmask⟩ ht0
                exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
              have hv_notT : (⟨v, hv⟩ : Fin 5) ∉ T := fun hmem => by
                rw [List.all_eq_true] at hvalid
                have hx := hvalid v (List.mem_range.mpr hv)
                have hmem' := (Finset.mem_filter.mp hmem).2
                have htrue : (decide (v < 5) && ((tmask >>> v) &&& 1 == 1)) = true := by
                  rw [Bool.and_eq_true]; exact ⟨decide_eq_true hv, hmem'⟩
                change (!(decide (v < 5) && ((tmask >>> v) &&& 1 == 1)) || (v != v && v != ia.1)) = true at hx
                rw [htrue] at hx
                simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne] at hx
                exact hx.1 rfl
              have hia_notT : ia ∉ T := fun hmem => by
                rw [List.all_eq_true] at hvalid
                have hx := hvalid ia.1 (List.mem_range.mpr ia.2)
                have hmem' := (Finset.mem_filter.mp hmem).2
                have htrue : (decide (ia.1 < 5) && ((tmask >>> ia.1) &&& 1 == 1)) = true := by
                  rw [Bool.and_eq_true]; exact ⟨decide_eq_true ia.2, hmem'⟩
                change (!(decide (ia.1 < 5) && ((tmask >>> ia.1) &&& 1 == 1)) || (ia.1 != v && ia.1 != ia.1)) = true at hx
                rw [htrue] at hx
                simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne] at hx
                exact hx.2 rfl
              obtain ⟨x, hxT, hconn⟩ := h2_conn rfl ⟨v, hv⟩ (fun h => hvia (congrArg Fin.val h)) T hTne hv_notT hia_notT
              rw [List.any_eq_true]
              refine ⟨x.1, List.mem_range.mpr x.2, ?_⟩
              have hx_mask : ((tmask >>> x.1) &&& 1 == 1) = true := (Finset.mem_filter.mp hxT).2
              simp only [Bool.and_eq_true, x.2, hx_mask, decide_true, true_and]
              rw [List.any_eq_true]
              rcases hconn with hadjs | ⟨y, hyv, hyT, hadjy⟩
              · refine ⟨5, List.mem_range.mpr (by decide), ?_⟩
                simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
                refine ⟨⟨by omega, by simp⟩, ?_⟩
                rw [hedge_iff x.1 5 (by omega) (by decide)]
                have hfx : fv x.1 = q x := dif_pos x.2
                have hf5 : fv 5 = s := dif_neg (by omega)
                rwa [hfx, hf5]
              · refine ⟨y.1, List.mem_range.mpr (by omega), ?_⟩
                have hy_mask : ((tmask >>> y.1) &&& 1 == 1) = false := by
                  cases h : ((tmask >>> y.1) &&& 1 == 1)
                  · rfl
                  · exfalso; exact hyT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                have hy_not_inT : (!(decide (y.1 < 5) && ((tmask >>> y.1) &&& 1 == 1))) = true := by
                  rw [decide_eq_true y.2, hy_mask]; rfl
                have hy_ne_v : (y.1 != v) = true := bne_iff_ne.mpr (fun h => hyv (Fin.ext h))
                have hedge_xy : k1PathEdge 5 extra bits x.1 y.1 = true := by
                  rw [hedge_iff x.1 y.1 (by omega) (by omega)]
                  have hfx : fv x.1 = q x := dif_pos x.2
                  have hfy : fv y.1 = q y := dif_pos y.2
                  rwa [hfx, hfy]
                change (y.1 != v && !(decide (y.1 < 5) && ((tmask >>> y.1) &&& 1 == 1)) && k1PathEdge 5 extra bits x.1 y.1) = true
                rw [Bool.and_eq_true, Bool.and_eq_true]
                exact ⟨⟨hy_ne_v, hy_not_inT⟩, hedge_xy⟩
            · have hvalid_f : (!((List.range 5).all fun x => !(decide (x < 5) && ((tmask >>> x) &&& 1 == 1)) || (x != v && x != ia.1))) = true := by
                rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hvalid
              dsimp only; rw [if_pos (by simpa using hvalid_f)]
    rw [h2b] at hia; simp at hia
  unfold k1HasHamToS at hham
  have hia_bit : (((1 <<< ia.1) >>> ia.1) &&& 1 == 1) = true := by
    rw [bit_eq_testBit, Nat.testBit_shiftLeft]; simp
  obtain ⟨idxFun, hinj, hlt, _, h0, hlast, hadj⟩ :=
    k1HasHamToSGo_extract m extra bits (m - 1) (1 <<< ia.1) ia.1 ia.2 hia_bit hham
  let p : Fin m → V := fun i => q ⟨idxFun ⟨i.1, by omega⟩, hlt _⟩
  refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have h1 := hqinj hij
    have h2 := congrArg Fin.val h1
    simp only at h2
    have h3 : (⟨i.1, by omega⟩ : Fin (m - 1 + 1)) = ⟨j.1, by omega⟩ := hinj h2
    exact Fin.ext (by simpa using congrArg Fin.val h3)
  · intro i; exact ⟨⟨idxFun ⟨i.1, by omega⟩, hlt _⟩, rfl⟩
  · dsimp only [p]; congr 1; exact Fin.ext h0
  · have he := (hedge_iff (idxFun ⟨m - 1, by omega⟩) m (by have := hlt ⟨m - 1, by omega⟩; omega) (Nat.lt_succ_self m)).mp hlast
    have hf1 : fv (idxFun ⟨m - 1, by omega⟩) = p ⟨m - 1, by omega⟩ := by
      dsimp only [p, fv]; rw [dif_pos (hlt _)]
    have hf2 : fv m = s := by dsimp only [fv]; rw [dif_neg (by omega)]
    rwa [hf1, hf2] at he
  · intro t ht
    have he := (hedge_iff (idxFun ⟨t, by omega⟩) (idxFun ⟨t + 1, by omega⟩)
      (by have := hlt ⟨t, by omega⟩; omega) (by have := hlt ⟨t + 1, by omega⟩; omega)).mp (hadj t (by omega))
    have hf1 : fv (idxFun ⟨t, by omega⟩) = p ⟨t, by omega⟩ := by
      dsimp only [p, fv]; rw [dif_pos (hlt _)]
    have hf2 : fv (idxFun ⟨t + 1, by omega⟩) = p ⟨t + 1, ht⟩ := by
      dsimp only [p, fv]; rw [dif_pos (hlt _)]
    rwa [hf1, hf2] at he

private lemma k1_splice_traceable {G : SimpleGraph V} [DecidableRel G.Adj]
    {z a b sV : V} (hcard : Fintype.card V = 10)
    (hza : G.Adj z a) (hzb : G.Adj z b)
    {m1 m2 : Nat} (hm_sum : m1 + m2 = 8) (hm1 : 3 ≤ m1) (hm2 : 3 ≤ m2)
    (p1 : Fin m1 → V) (hp1_inj : Function.Injective p1)
    (hp1_nez : ∀ i, p1 i ≠ z) (hp1_nes : ∀ i, p1 i ≠ sV)
    (hp1_0 : p1 ⟨0, by omega⟩ = a)
    (hp1_adj : ∀ t : Nat, (ht : t + 1 < m1) → G.Adj (p1 ⟨t, by omega⟩) (p1 ⟨t + 1, ht⟩))
    (p2 : Fin m2 → V) (hp2_inj : Function.Injective p2)
    (hp2_nez : ∀ i, p2 i ≠ z) (hp2_nes : ∀ i, p2 i ≠ sV)
    (hp2_0 : p2 ⟨0, by omega⟩ = b) (hp2_s : G.Adj (p2 ⟨m2 - 1, by omega⟩) sV)
    (hp2_adj : ∀ t : Nat, (ht : t + 1 < m2) → G.Adj (p2 ⟨t, by omega⟩) (p2 ⟨t + 1, ht⟩))
    (hdisj12 : ∀ i j, p1 i ≠ p2 j) (hs_nez : sV ≠ z) :
    IsTraceable G := by
  let g : Fin 10 → V := fun t =>
    if h1 : t.1 < m1 then p1 ⟨m1 - 1 - t.1, by omega⟩
    else if h2 : t.1 = m1 then z
    else if h3 : t.1 < 9 then p2 ⟨t.1 - (m1 + 1), by omega⟩
    else sV
  refine isTraceable_of_inj10 hcard g (fun t1 t2 ht => ?_) (fun t => ?_)
  · unfold g at ht
    split_ifs at ht with l1 l2 l3 e1 l2' l3' h3' l2'' e2'' l3'' l2''' l3''' h3'''
    · have h1 := hp1_inj ht; have hv := congrArg Fin.val h1; simp at hv; exact Fin.ext (by omega)
    · exact absurd ht (hp1_nez _)
    · exact absurd ht (hdisj12 _ _)
    · exact absurd ht (hp1_nes _)
    · exact absurd ht.symm (hp1_nez _)
    · exact Fin.ext (by omega)
    · exact absurd ht.symm (hp2_nez _)
    · exact absurd ht.symm hs_nez
    · exact absurd ht.symm (hdisj12 _ _)
    · exact absurd ht (hp2_nez _)
    · have h2 := hp2_inj ht; have hv := congrArg Fin.val h2; simp at hv; exact Fin.ext (by omega)
    · exact absurd ht (hp2_nes _)
    · exact absurd ht.symm (hp1_nes _)
    · exact absurd ht hs_nez
    · exact absurd ht.symm (hp2_nes _)
    · exact Fin.ext (by omega)
  · dsimp only [g]
    have htc : t.castSucc.1 = t.1 := Fin.val_castSucc t
    have hts : t.succ.1 = t.1 + 1 := Fin.val_succ t
    by_cases h1 : t.1 + 1 < m1
    · rw [dif_pos (by omega), dif_pos (by omega)]
      have h1' : (⟨m1 - 1 - t.castSucc.1, by omega⟩ : Fin m1) = ⟨m1 - 1 - (t.1 + 1) + 1, by omega⟩ :=
        Fin.ext (by simp; omega)
      have h2' : (⟨m1 - 1 - t.succ.1, by omega⟩ : Fin m1) = ⟨m1 - 1 - (t.1 + 1), by omega⟩ :=
        Fin.ext (by simp)
      rw [h1', h2']
      exact (hp1_adj (m1 - 1 - (t.1 + 1)) (by omega)).symm
    · by_cases h2 : t.1 + 1 = m1
      · rw [dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
        have hidx : (⟨m1 - 1 - t.castSucc.1, by omega⟩ : Fin m1) = ⟨0, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hidx, hp1_0]; exact hza.symm
      · by_cases h3 : t.1 = m1
        · rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
          have hidx : (⟨t.succ.1 - (m1 + 1), by omega⟩ : Fin m2) = ⟨0, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hidx, hp2_0]; exact hzb
        · by_cases h4 : t.1 + 1 < 9
          · rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega),
              dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
            have h1' : (⟨t.castSucc.1 - (m1 + 1), by omega⟩ : Fin m2) = ⟨t.1 - (m1 + 1), by omega⟩ :=
              Fin.ext (by simp)
            have h2' : (⟨t.succ.1 - (m1 + 1), by omega⟩ : Fin m2) = ⟨t.1 - (m1 + 1) + 1, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [h1', h2']
            exact hp2_adj (t.1 - (m1 + 1)) (by omega)
          · rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega),
              dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
            have hidx : (⟨t.castSucc.1 - (m1 + 1), by omega⟩ : Fin m2) = ⟨m2 - 1, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hidx]; exact hp2_s

private lemma rotLeft_traceable {G : SimpleGraph V} [DecidableRel G.Adj]
    {z : V} (hcard : Fintype.card V = 10)
    (P : Fin 9 → V) (hPinj : Function.Injective P) (hPnez : ∀ i, P i ≠ z)
    (hPadj : ∀ i : Fin 8, G.Adj (P i.castSucc) (P i.succ))
    (ia : Fin 9) (hia1 : 1 ≤ ia.1) (hia7 : ia.1 ≤ 7)
    (hz : G.Adj z (P ia)) (hrot : G.Adj (P ⟨0, by omega⟩) (P ⟨ia.1 + 1, by omega⟩)) :
    IsTraceable G := by
  let Q : Fin 9 → V := fun t => if ht : t.1 ≤ ia.1 then P ⟨ia.1 - t.1, by omega⟩ else P t
  have hQinj : Function.Injective Q := by
    intro t1 t2 ht
    unfold Q at ht
    split_ifs at ht with l1 l2 l2'
    · have := congrArg Fin.val (hPinj ht); simp at this; exact Fin.ext (by omega)
    · have := congrArg Fin.val (hPinj ht); simp at this; omega
    · have := congrArg Fin.val (hPinj ht); simp at this; omega
    · exact hPinj ht
  have hQnez : ∀ i, Q i ≠ z := fun i => by unfold Q; split_ifs <;> exact hPnez _
  have hQadj : ∀ i : Fin 8, G.Adj (Q i.castSucc) (Q i.succ) := fun i => by
    dsimp only [Q]
    have hic : i.castSucc.1 = i.1 := Fin.val_castSucc i
    have his : i.succ.1 = i.1 + 1 := Fin.val_succ i
    by_cases h1 : i.1 + 1 ≤ ia.1
    · rw [dif_pos (by omega), dif_pos (by omega)]
      have hi1 : (⟨ia.1 - i.castSucc.1, by omega⟩ : Fin 9) = (⟨ia.1 - (i.1 + 1), by omega⟩ : Fin 8).succ :=
        Fin.ext (by simp; omega)
      have hi2 : (⟨ia.1 - i.succ.1, by omega⟩ : Fin 9) = (⟨ia.1 - (i.1 + 1), by omega⟩ : Fin 8).castSucc :=
        Fin.ext (by simp)
      rw [hi1, hi2]
      exact (hPadj ⟨ia.1 - (i.1 + 1), by omega⟩).symm
    · by_cases h2 : i.1 = ia.1
      · rw [dif_pos (by omega), dif_neg (by omega)]
        have hi1 : (⟨ia.1 - i.castSucc.1, by omega⟩ : Fin 9) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hi2 : i.succ = ⟨ia.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi1, hi2]; exact hrot
      · rw [dif_neg (by omega), dif_neg (by omega)]
        exact hPadj i
  refine isTraceable_spliceZ hcard 0 (by omega) Q z hQinj hQnez hQadj
    (fun h => absurd h (by omega)) (fun _ => ?_)
  have hQ0 : Q ⟨0, by omega⟩ = P ia := by simp [Q]
  rw [hQ0]; exact hz

private lemma rotRight_traceable {G : SimpleGraph V} [DecidableRel G.Adj]
    {z : V} (hcard : Fintype.card V = 10)
    (P : Fin 9 → V) (hPinj : Function.Injective P) (hPnez : ∀ i, P i ≠ z)
    (hPadj : ∀ i : Fin 8, G.Adj (P i.castSucc) (P i.succ))
    (ia : Fin 9) (hia1 : 1 ≤ ia.1) (hia7 : ia.1 ≤ 7)
    (hz : G.Adj z (P ia)) (hrot : G.Adj (P ⟨8, by omega⟩) (P ⟨ia.1 - 1, by omega⟩)) :
    IsTraceable G := by
  let Q : Fin 9 → V := fun t => if ht : t.1 < ia.1 then P t else P ⟨8 + ia.1 - t.1, by omega⟩
  have hQinj : Function.Injective Q := by
    intro t1 t2 ht
    unfold Q at ht
    split_ifs at ht with l1 l2 l2'
    · exact hPinj ht
    · have := congrArg Fin.val (hPinj ht); simp at this; omega
    · have := congrArg Fin.val (hPinj ht); simp at this; omega
    · have := congrArg Fin.val (hPinj ht); simp at this; exact Fin.ext (by omega)
  have hQnez : ∀ i, Q i ≠ z := fun i => by unfold Q; split_ifs <;> exact hPnez _
  have hQadj : ∀ i : Fin 8, G.Adj (Q i.castSucc) (Q i.succ) := fun i => by
    dsimp only [Q]
    have hic : i.castSucc.1 = i.1 := Fin.val_castSucc i
    have his : i.succ.1 = i.1 + 1 := Fin.val_succ i
    by_cases h1 : i.1 + 1 < ia.1
    · rw [dif_pos (by omega), dif_pos (by omega)]; exact hPadj i
    · by_cases h2 : i.1 + 1 = ia.1
      · rw [dif_pos (by omega), dif_neg (by omega)]
        have hi1 : i.castSucc = ⟨ia.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hi2 : (⟨8 + ia.1 - i.succ.1, by omega⟩ : Fin 9) = ⟨8, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hi1, hi2]; exact hrot.symm
      · rw [dif_neg (by omega), dif_neg (by omega)]
        have hi1 : (⟨8 + ia.1 - i.castSucc.1, by omega⟩ : Fin 9) = (⟨8 + ia.1 - (i.1 + 1), by omega⟩ : Fin 8).succ :=
          Fin.ext (by simp; omega)
        have hi2 : (⟨8 + ia.1 - i.succ.1, by omega⟩ : Fin 9) = (⟨8 + ia.1 - (i.1 + 1), by omega⟩ : Fin 8).castSucc :=
          Fin.ext (by simp)
        rw [hi1, hi2]
        exact (hPadj ⟨8 + ia.1 - (i.1 + 1), by omega⟩).symm
  refine isTraceable_spliceZ hcard 9 (by omega) Q z hQinj hQnez hQadj (fun _ => ?_)
    (fun h => absurd h (by omega))
  have hQ8 : Q ⟨9 - 1, by omega⟩ = P ia := by
    dsimp only [Q]
    rw [dif_neg (by dsimp; omega)]
    congr 1; exact Fin.ext (by dsimp; omega)
  rw [hQ8]; exact hz.symm

private lemma special_246_1_7_traceable {G : SimpleGraph V} [DecidableRel G.Adj]
    {z : V} (hcard : Fintype.card V = 10)
    (P : Fin 9 → V) (hPinj : Function.Injective P) (hPnez : ∀ i, P i ≠ z)
    (hPadj : ∀ i : Fin 8, G.Adj (P i.castSucc) (P i.succ))
    (hz1 : G.Adj z (P 1)) (h06 : G.Adj (P 0) (P 6)) (h82 : G.Adj (P 8) (P 2)) :
    IsTraceable G := by
  let g : Fin 10 → V := ![z, P 1, P 0, P 6, P 5, P 4, P 3, P 2, P 8, P 7]
  refine isTraceable_of_inj10 hcard g (fun t1 t2 ht => ?_) (fun t => ?_)
  · fin_cases t1 <;> fin_cases t2 <;> dsimp [g] at ht
    all_goals first
      | rfl
      | exact absurd ht (hPnez _)
      | exact absurd ht.symm (hPnez _)
      | (exfalso; have := congrArg Fin.val (hPinj ht); omega)
  · fin_cases t <;> dsimp [g]
    · exact hz1
    · exact (hPadj 0).symm
    · exact h06
    · exact (hPadj 5).symm
    · exact (hPadj 4).symm
    · exact (hPadj 3).symm
    · exact (hPadj 2).symm
    · exact h82.symm
    · exact (hPadj 7).symm

private lemma k234_traceable {G : SimpleGraph V} [DecidableRel G.Adj]
    {z a b : V} (hcard : Fintype.card V = 10)
    (hza : G.Adj z a) (hzb : G.Adj z b) (hNab : G.neighborFinset z = {a, b})
    (hda : G.degree a ≤ 3) (hdb : G.degree b ≤ 3)
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (P : Fin 9 → V) (hPinj : Function.Injective P) (hPnez : ∀ i, P i ≠ z)
    (hPadj : ∀ i : Fin 8, G.Adj (P i.castSucc) (P i.succ))
    (ia jb : Fin 9) (hia_eq : P ia = a) (hjb_eq : P jb = b)
    (hia1 : 1 ≤ ia.1) (hia7 : ia.1 ≤ 7) (hjb1 : 1 ≤ jb.1) (hjb7 : jb.1 ≤ 7)
    (hij : ia.1 + 2 ≤ jb.1)
    (S : Finset (Fin 9)) (hS2 : 2 ≤ S.card) (hS4 : S.card ≤ 4)
    (h0S : (0 : Fin 9) ∉ S) (h8S : (8 : Fin 9) ∉ S)
    (hSno_adj : ∀ s ∈ S, (ht : s.1 + 1 < 9) → (⟨s.1 + 1, ht⟩ : Fin 9) ∉ S)
    (hSab : ¬ (ia ∈ S ∧ jb ∈ S))
    (hsep : ∀ x y : Fin 9, x ∉ S → y ∉ S →
      (S.filter fun s => s.1 < x.1).card ≠ (S.filter fun s => s.1 < y.1).card →
      ¬ G.Adj (P x) (P y)) :
    IsTraceable G := by
  classical
  by_cases r1 : G.Adj (P ⟨0, by omega⟩) (P ⟨ia.1 + 1, by omega⟩)
  · exact rotLeft_traceable hcard P hPinj hPnez hPadj ia hia1 hia7 (hia_eq ▸ hza) r1
  by_cases r2 : G.Adj (P ⟨8, by omega⟩) (P ⟨ia.1 - 1, by omega⟩)
  · exact rotRight_traceable hcard P hPinj hPnez hPadj ia hia1 hia7 (hia_eq ▸ hza) r2
  by_cases r3 : G.Adj (P ⟨0, by omega⟩) (P ⟨jb.1 + 1, by omega⟩)
  · exact rotLeft_traceable hcard P hPinj hPnez hPadj jb hjb1 hjb7 (hjb_eq ▸ hzb) r3
  by_cases r4 : G.Adj (P ⟨8, by omega⟩) (P ⟨jb.1 - 1, by omega⟩)
  · exact rotRight_traceable hcard P hPinj hPnez hPadj jb hjb1 hjb7 (hjb_eq ▸ hzb) r4
  have hP_im : Finset.univ.image P = Finset.univ.erase z := by
    refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by
      rw [Finset.card_image_of_injective _ hPinj, Finset.card_univ, Fintype.card_fin,
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, hcard])
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_erase.mpr ⟨hPnez i, Finset.mem_univ _⟩
  have hP_surj_nez : ∀ w : V, w ≠ z → ∃ y : Fin 9, P y = w := fun w hwz => by
    have hm : w ∈ Finset.univ.image P := by rw [hP_im]; exact Finset.mem_erase.mpr ⟨hwz, Finset.mem_univ w⟩
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hm
    exact ⟨y, hy⟩
  have hnotz : ∀ k : Fin 9, k ≠ ia → k ≠ jb → ¬ G.Adj (P k) z := fun k hkia hkjb hkz => by
    have hm : P k ∈ G.neighborFinset z := (G.mem_neighborFinset z (P k)).mpr hkz.symm
    rw [hNab, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hka | hkb
    · exact hkia (hPinj (hka.trans hia_eq.symm))
    · exact hkjb (hPinj (hkb.trans hjb_eq.symm))
  have hN_deg3 : ∀ (k : Fin 9), 1 ≤ k.1 → k.1 ≤ 7 → G.Adj z (P k) → G.degree (P k) ≤ 3 →
      ∀ (y : Fin 9), G.Adj (P k) (P y) →
        (if k.1 < y.1 then y.1 - k.1 = 1 else k.1 - y.1 = 1) := by
    intro k hk1 hk7 hzk hdk y hky
    let kp : Fin 9 := ⟨k.1 - 1, by omega⟩
    let ks : Fin 9 := ⟨k.1 + 1, by omega⟩
    have hkp_ne : P kp ≠ P ks := fun h => by
      have := congrArg Fin.val (hPinj h); dsimp [kp, ks] at this; omega
    have hakp : G.Adj (P k) (P kp) := by
      have h := hPadj ⟨k.1 - 1, by omega⟩
      have h1 : (⟨k.1 - 1, by omega⟩ : Fin 8).castSucc = kp := Fin.ext rfl
      have h2 : (⟨k.1 - 1, by omega⟩ : Fin 8).succ = k := Fin.ext (by simp; omega)
      rw [h1, h2] at h; exact h.symm
    have haks : G.Adj (P k) (P ks) := by
      have h := hPadj ⟨k.1, by omega⟩
      have h1 : (⟨k.1, by omega⟩ : Fin 8).castSucc = k := Fin.ext rfl
      have h2 : (⟨k.1, by omega⟩ : Fin 8).succ = ks := Fin.ext (by simp [ks])
      rw [h1, h2] at h; exact h
    have hsub : ({z, P kp, P ks} : Finset V) ⊆ G.neighborFinset (P k) := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw; rw [mem_neighborFinset]
      rcases hw with hwz | hwp | hws
      · rw [hwz]; exact hzk.symm
      · rw [hwp]; exact hakp
      · rw [hws]; exact haks
    have hcard3 : ({z, P kp, P ks} : Finset V).card = 3 := by
      rw [card_insert_of_notMem (by simp [(hPnez kp).symm, (hPnez ks).symm]), card_pair hkp_ne]
    have heqN : G.neighborFinset (P k) = {z, P kp, P ks} := by
      refine (eq_of_subset_of_card_le hsub ?_).symm
      rw [G.card_neighborFinset_eq_degree, hcard3]; exact hdk
    have hyN : P y ∈ ({z, P kp, P ks} : Finset V) := by
      rw [← heqN, mem_neighborFinset]; exact hky
    simp only [mem_insert, mem_singleton] at hyN
    rcases hyN with hyz | hyp | hys
    · exact absurd hyz (hPnez y)
    · have := congrArg Fin.val (hPinj hyp); dsimp [kp] at this
      split_ifs <;> omega
    · have := congrArg Fin.val (hPinj hys); dsimp [ks] at this
      split_ifs <;> omega
  let inSb : Nat → Bool := fun t => decide (∃ ht : t + 1 < 9, (⟨t + 1, ht⟩ : Fin 9) ∈ S)
  let mask : Nat := encodeBitsAux inSb 7
  have hmask_lt : mask < 128 := by
    have := encodeBitsAux_lt inSb 7
    simpa [Nat.shiftLeft_eq] using this
  have hmask_iff : ∀ x : Fin 9, (1 ≤ x.1 ∧ x.1 ≤ 7 ∧ ((mask >>> (x.1 - 1)) &&& 1 == 1)) ↔ x ∈ S := by
    intro x
    by_cases hx1 : 1 ≤ x.1 <;> by_cases hx7 : x.1 ≤ 7
    · rw [bit_eq_testBit, encodeBitsAux_testBit inSb 7 (x.1 - 1) (by omega)]
      dsimp [inSb]
      simp only [hx1, hx7, decide_eq_true_eq, true_and]
      constructor
      · rintro ⟨ht, hmem⟩
        have hx : (⟨x.1 - 1 + 1, ht⟩ : Fin 9) = x := Fin.ext (by dsimp; omega)
        rwa [hx] at hmem
      · intro hmem
        refine ⟨by omega, ?_⟩
        have hx : (⟨x.1 - 1 + 1, by omega⟩ : Fin 9) = x := Fin.ext (by dsimp; omega)
        rwa [hx]
    · have hx8 : x = 8 := Fin.ext (by omega)
      subst hx8; simp [h8S]
    · have hx0 : x = 0 := Fin.ext (by omega)
      subst hx0; simp [h0S]
    · omega
  have hcomp_eq : ∀ x : Fin 9,
      (List.range x.1).countP (fun t => 1 ≤ t && t ≤ 7 && (((mask >>> (t - 1)) &&& 1 == 1))) =
      (S.filter fun s => s.1 < x.1).card := by
    intro x
    rw [countP_range_eq_card_filter]
    refine Finset.card_bij (fun t _ => ⟨t.1, Nat.lt_trans t.2 x.2⟩)
      (fun t ht => ?_) (fun t1 _ t2 _ h => Fin.ext (by simpa using congrArg Fin.val h)) (fun s hs => ?_)
    · rw [Finset.mem_filter] at ht ⊢
      refine ⟨?_, t.isLt⟩
      have ht' := ht.2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht'
      exact (hmask_iff ⟨t.1, Nat.lt_trans t.2 x.2⟩).mp ⟨ht'.1.1, ht'.1.2, ht'.2⟩
    · rw [Finset.mem_filter] at hs
      refine ⟨⟨s.1, hs.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
      have hs' := (hmask_iff s).mpr hs.1
      rw [Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨decide_eq_true hs'.1, decide_eq_true hs'.2.1⟩, hs'.2.2⟩
  have hscount : (List.range 7).countP (fun t => ((mask >>> t) &&& 1 == 1)) = S.card := by
    rw [countP_range_eq_card_filter]
    refine Finset.card_bij (fun t _ => ⟨t.1 + 1, by have := t.2; omega⟩) (fun t ht => ?_)
      (fun t1 _ t2 _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega)) (fun s hs => ?_)
    · rw [Finset.mem_filter] at ht
      have ht7 : t.1 < 7 := t.2
      exact (hmask_iff ⟨t.1 + 1, by omega⟩).mp ⟨by dsimp; omega, by dsimp; omega, by simpa using ht.2⟩
    · have hs0 : s.1 ≠ 0 := fun h => h0S ((Fin.ext h : s = 0) ▸ hs)
      have hs8 : s.1 ≠ 8 := fun h => h8S ((Fin.ext h : s = 8) ▸ hs)
      have hs9 : s.1 < 9 := s.2
      refine ⟨⟨s.1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Fin.ext (by dsimp; omega)⟩
      exact ((hmask_iff s).mpr hs).2.2
  have hcheck : k234CheckTuple mask ia.1 jb.1 = true := by
    have hall := k234AllOk_true
    unfold k234AllOk at hall
    rw [List.all_eq_true] at hall
    have h1 := hall mask (List.mem_range.mpr hmask_lt)
    rw [List.all_eq_true] at h1
    have h2 := h1 ia.1 (List.mem_range.mpr ia.2)
    rw [List.all_eq_true] at h2
    exact h2 jb.1 (List.mem_range.mpr jb.2)
  unfold k234CheckTuple at hcheck
  have hpre1 : (ia.1 == 0 || 8 ≤ ia.1 || jb.1 == 0 || 8 ≤ jb.1 || !(ia.1 + 2 ≤ jb.1)) = false := by
    simp [show ia.1 ≠ 0 by omega, show ¬ (8 ≤ ia.1) by omega,
      show jb.1 ≠ 0 by omega, show ¬ (8 ≤ jb.1) by omega, hij]
  rw [if_neg (by rw [hpre1]; exact Bool.false_ne_true)] at hcheck
  dsimp only at hcheck
  have hsc1 : ((List.range 7).countP (fun t => ((mask >>> t) &&& 1 == 1)) < 2 ||
      4 < (List.range 7).countP (fun t => ((mask >>> t) &&& 1 == 1))) = false := by
    rw [hscount]
    simp [show ¬ (S.card < 2) by omega, show ¬ (4 < S.card) by omega]
  rw [if_neg (by rw [hsc1]; exact Bool.false_ne_true)] at hcheck
  have hno_adj_b : ((List.range 7).any fun t =>
      (1 ≤ t + 1 && t + 1 ≤ 7 && (((mask >>> (t + 1 - 1)) &&& 1 == 1))) &&
      (1 ≤ t + 2 && t + 2 ≤ 7 && (((mask >>> (t + 2 - 1)) &&& 1 == 1)))) = false := by
    cases h : ((List.range 7).any fun t => _)
    · rfl
    · exfalso; rw [List.any_eq_true] at h
      obtain ⟨t, ht, hbot⟩ := h
      rw [List.mem_range] at ht
      rw [Bool.and_eq_true] at hbot
      have h1 : (⟨t + 1, by omega⟩ : Fin 9) ∈ S := (hmask_iff ⟨t + 1, by omega⟩).mp (by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbot; exact ⟨hbot.1.1.1, hbot.1.1.2, hbot.1.2⟩)
      have h2 : (⟨t + 2, by omega⟩ : Fin 9) ∈ S := (hmask_iff ⟨t + 2, by omega⟩).mp (by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbot; exact ⟨hbot.2.1.1, hbot.2.1.2, hbot.2.2⟩)
      exact hSno_adj ⟨t + 1, by omega⟩ h1 (by dsimp; omega) h2
  rw [if_neg (by rw [hno_adj_b]; exact Bool.false_ne_true)] at hcheck
  have hnot_ab_S : ((1 ≤ ia.1 && ia.1 ≤ 7 && (((mask >>> (ia.1 - 1)) &&& 1 == 1))) &&
      (1 ≤ jb.1 && jb.1 ≤ 7 && (((mask >>> (jb.1 - 1)) &&& 1 == 1)))) = false := by
    cases h : ((1 ≤ ia.1 && ia.1 ≤ 7 && (((mask >>> (ia.1 - 1)) &&& 1 == 1))) &&
        (1 ≤ jb.1 && jb.1 ≤ 7 && (((mask >>> (jb.1 - 1)) &&& 1 == 1))))
    · rfl
    · exfalso; rw [Bool.and_eq_true] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact hSab ⟨(hmask_iff ia).mp ⟨h.1.1.1, h.1.1.2, h.1.2⟩,
        (hmask_iff jb).mp ⟨h.2.1.1, h.2.1.2, h.2.2⟩⟩
  rw [if_neg (by rw [hnot_ab_S]; exact Bool.false_ne_true)] at hcheck
  by_cases hspec : (mask == ((1 <<< 1) ||| (1 <<< 3) ||| (1 <<< 5)) && ia.1 == 1 && jb.1 == 7) = true
  · simp only [Bool.and_eq_true, beq_iff_eq] at hspec
    obtain ⟨⟨hm42, hia1_eq⟩, hjb7_eq⟩ := hspec
    have hia_f : ia = 1 := Fin.ext hia1_eq
    have hjb_f : jb = 7 := Fin.ext hjb7_eq
    have hz1 : G.Adj z (P 1) := hia_f ▸ (hia_eq ▸ hza)
    have hz7 : G.Adj z (P 7) := hjb_f ▸ (hjb_eq ▸ hzb)
    have h2S : (2 : Fin 9) ∈ S := (hmask_iff 2).mp ⟨by decide, by decide, by rw [hm42]; decide⟩
    have h6S : (6 : Fin 9) ∈ S := (hmask_iff 6).mp ⟨by decide, by decide, by rw [hm42]; decide⟩
    have h3nS : (3 : Fin 9) ∉ S := fun h => by
      have h' := ((hmask_iff 3).mpr h).2.2; rw [hm42] at h'
      exact absurd h' (by decide)
    have h5nS : (5 : Fin 9) ∉ S := fun h => by
      have h' := ((hmask_iff 5).mpr h).2.2; rw [hm42] at h'
      exact absurd h' (by decide)
    have h7nS : (7 : Fin 9) ∉ S := fun h => by
      have h' := ((hmask_iff 7).mpr h).2.2; rw [hm42] at h'
      exact absurd h' (by decide)
    have h1nS : (1 : Fin 9) ∉ S := fun h => by
      have h' := ((hmask_iff 1).mpr h).2.2; rw [hm42] at h'
      exact absurd h' (by decide)
    have h06 : G.Adj (P 0) (P 6) := by
      by_contra hn06
      have hsub2 : G.neighborFinset (P 0) ⊆ {P 1, P 4} := by
        intro w hw
        have hwa : G.Adj (P 0) w := (G.mem_neighborFinset (P 0) w).mp hw
        have hwz : w ≠ z := fun h => hnotz 0 (by rw [hia_f]; decide) (by rw [hjb_f]; decide) (h ▸ hwa)
        obtain ⟨y, rfl⟩ := hP_surj_nez w hwz
        have hy0 : y ≠ 0 := fun h => G.loopless.irrefl (P 0) (h ▸ hwa)
        have hy2 : y ≠ 2 := fun h => by
          have h1 : (⟨0, by omega⟩ : Fin 9) = 0 := rfl
          have h2 : (⟨ia.1 + 1, by omega⟩ : Fin 9) = 2 := Fin.ext (by dsimp; rw [hia1_eq])
          exact r1 (by rw [h1, h2]; exact h ▸ hwa)
        have hy7 : y ≠ 7 := fun h => by
          have := hN_deg3 7 (by decide) (by decide) hz7 (hjb_f ▸ hjb_eq ▸ hdb) 0 ((h ▸ hwa).symm)
          simp at this
        have hsep0 : ∀ t : Fin 9, t ∉ S → (2 : Fin 9) ∈ S.filter (fun s => s.1 < t.1) → y ≠ t := fun t ht h2m hyt => by
          apply hsep 0 t h0S ht
          · have h0e : S.filter (fun s => s.1 < (0 : Fin 9).1) = ∅ := by ext; simp
            rw [h0e, Finset.card_empty]
            exact ne_of_lt (Finset.card_pos.mpr ⟨2, h2m⟩)
          · exact hyt ▸ hwa
        have hy3 : y ≠ 3 := hsep0 3 h3nS (Finset.mem_filter.mpr ⟨h2S, by decide⟩)
        have hy5 : y ≠ 5 := hsep0 5 h5nS (Finset.mem_filter.mpr ⟨h2S, by decide⟩)
        have hy8 : y ≠ 8 := hsep0 8 h8S (Finset.mem_filter.mpr ⟨h2S, by decide⟩)
        fin_cases y
        · exact absurd rfl hy0
        · simp
        · exact absurd rfl hy2
        · exact absurd rfl hy3
        · simp
        · exact absurd rfl hy5
        · exact absurd hwa hn06
        · exact absurd rfl hy7
        · exact absurd rfl hy8
      have hc := Finset.card_le_card hsub2
      rw [G.card_neighborFinset_eq_degree] at hc
      have hle2 := le_trans hc (Finset.card_le_two)
      have h3 := hrest (P 0) (hPnez 0)
      omega
    have h82 : G.Adj (P 8) (P 2) := by
      by_contra hn82
      have hsub2 : G.neighborFinset (P 8) ⊆ {P 7, P 4} := by
        intro w hw
        have hwa : G.Adj (P 8) w := (G.mem_neighborFinset (P 8) w).mp hw
        have hwz : w ≠ z := fun h => hnotz 8 (by rw [hia_f]; decide) (by rw [hjb_f]; decide) (h ▸ hwa)
        obtain ⟨y, rfl⟩ := hP_surj_nez w hwz
        have hy8 : y ≠ 8 := fun h => G.loopless.irrefl (P 8) (h ▸ hwa)
        have hy6 : y ≠ 6 := fun h => by
          have h1 : (⟨8, by omega⟩ : Fin 9) = 8 := rfl
          have h2 : (⟨jb.1 - 1, by omega⟩ : Fin 9) = 6 := Fin.ext (by dsimp; rw [hjb7_eq])
          exact r4 (by rw [h1, h2]; exact h ▸ hwa)
        have hy1 : y ≠ 1 := fun h => by
          have := hN_deg3 1 (by decide) (by decide) hz1 (hia_f ▸ hia_eq ▸ hda) 8 ((h ▸ hwa).symm)
          simp at this
        have hsep8 : ∀ t : Fin 9, t ∉ S → t.1 < 6 → y ≠ t := fun t ht ht6 hyt => by
          apply hsep 8 t h8S ht
          · have h6in : (6 : Fin 9) ∈ S.filter (fun s => s.1 < 8) := Finset.mem_filter.mpr ⟨h6S, by decide⟩
            have h6not : (6 : Fin 9) ∉ S.filter (fun s => s.1 < t.1) := fun hm => by
              have := (Finset.mem_filter.mp hm).2; omega
            have hsub_f : S.filter (fun s => s.1 < t.1) ⊂ S.filter (fun s => s.1 < 8) :=
              Finset.ssubset_iff_subset_ne.mpr ⟨fun s hs => by
                rw [Finset.mem_filter] at hs ⊢; exact ⟨hs.1, by omega⟩,
                fun he => h6not (by rw [he]; exact h6in)⟩
            exact ne_of_gt (by simpa using Finset.card_lt_card hsub_f)
          · exact hyt ▸ hwa
        have hy0 : y ≠ 0 := hsep8 0 h0S (by decide)
        have hy3 : y ≠ 3 := hsep8 3 h3nS (by decide)
        have hy5 : y ≠ 5 := hsep8 5 h5nS (by decide)
        fin_cases y
        · exact absurd rfl hy0
        · exact absurd rfl hy1
        · exact absurd hwa hn82
        · exact absurd rfl hy3
        · simp
        · exact absurd rfl hy5
        · exact absurd rfl hy6
        · simp
        · exact absurd rfl hy8
      have hc := Finset.card_le_card hsub2
      rw [G.card_neighborFinset_eq_degree] at hc
      have hle2 := le_trans hc Finset.card_le_two
      have h3 := hrest (P 8) (hPnez 8)
      omega
    exact special_246_1_7_traceable hcard P hPinj hPnez hPadj hz1 h06 h82
  · rw [if_neg hspec] at hcheck
    rw [List.any_eq_true] at hcheck
    obtain ⟨x, hx_r, hx_ok⟩ := hcheck
    rw [List.mem_range] at hx_r
    by_cases hx_ab : x = ia.1 ∨ x = jb.1
    · have htr : (x == ia.1 || x == jb.1) = true := by
        rcases hx_ab with rfl | rfl <;> simp
      rw [if_pos htr] at hx_ok; exact Bool.noConfusion hx_ok
    · have hf_ab : (x == ia.1 || x == jb.1) = false := by
        cases h : (x == ia.1 || x == jb.1)
        · rfl
        · exfalso; simp only [Bool.or_eq_true, beq_iff_eq] at h; exact hx_ab h
      rw [if_neg (by simp [hf_ab])] at hx_ok
      simp only [decide_eq_true_eq] at hx_ok
      let xf : Fin 9 := ⟨x, hx_r⟩
      have hxia : xf ≠ ia := fun h => hx_ab (Or.inl (congrArg Fin.val h))
      have hxjb : xf ≠ jb := fun h => hx_ab (Or.inr (congrArg Fin.val h))
      let allow (y : Nat) : Bool :=
        (y != x) &&
        ((1 ≤ x && x ≤ 7 && (((mask >>> (x - 1)) &&& 1 == 1))) ||
         (1 ≤ y && y ≤ 7 && (((mask >>> (y - 1)) &&& 1 == 1))) ||
         ((List.range x).countP (fun t => 1 ≤ t && t ≤ 7 && (((mask >>> (t - 1)) &&& 1 == 1))) ==
          (List.range y).countP (fun t => 1 ≤ t && t ≤ 7 && (((mask >>> (t - 1)) &&& 1 == 1))))) &&
        (if x == ia.1 || y == ia.1 then (if x < y then y - x == 1 else x - y == 1) else true) &&
        (if x == jb.1 || y == jb.1 then (if x < y then y - x == 1 else x - y == 1) else true) &&
        !((x == 0 && y == ia.1 + 1) || (y == 0 && x == ia.1 + 1)) &&
        !((x == 8 && y + 1 == ia.1) || (y == 8 && x + 1 == ia.1)) &&
        !((x == 0 && y == jb.1 + 1) || (y == 0 && x == jb.1 + 1)) &&
        !((x == 8 && y + 1 == jb.1) || (y == 8 && x + 1 == jb.1))
      have hsubN : G.neighborFinset (P xf) ⊆
          (Finset.univ.filter fun y : Fin 9 => allow y.1 = true).image P := by
        intro w hw
        have hwa : G.Adj (P xf) w := (G.mem_neighborFinset (P xf) w).mp hw
        have hwz : w ≠ z := fun h => hnotz xf hxia hxjb (h ▸ hwa)
        obtain ⟨y, rfl⟩ := hP_surj_nez w hwz
        refine Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        have hyx : y.1 ≠ x := fun h => G.loopless.irrefl (P xf) (by
          have : y = xf := Fin.ext h; exact this ▸ hwa)
        have hc1 : (y.1 != x) = true := bne_iff_ne.mpr hyx
        have hc2 : ((decide (1 ≤ x) && decide (x ≤ 7) && (((mask >>> (x - 1)) &&& 1 == 1))) ||
            (decide (1 ≤ y.1) && decide (y.1 ≤ 7) && (((mask >>> (y.1 - 1)) &&& 1 == 1))) ||
            ((List.range x).countP (fun t => decide (1 ≤ t) && decide (t ≤ 7) && (((mask >>> (t - 1)) &&& 1 == 1))) ==
             (List.range y.1).countP (fun t => decide (1 ≤ t) && decide (t ≤ 7) && (((mask >>> (t - 1)) &&& 1 == 1))))) = true := by
          by_cases hxS : xf ∈ S
          · have h1 := ((hmask_iff xf).mpr hxS)
            have h1' : (decide (1 ≤ x) && decide (x ≤ 7) && (((mask >>> (x - 1)) &&& 1 == 1))) = true := by
              rw [Bool.and_eq_true, Bool.and_eq_true]; exact ⟨⟨decide_eq_true h1.1, decide_eq_true h1.2.1⟩, h1.2.2⟩
            rw [h1']; rfl
          · by_cases hyS : y ∈ S
            · have h1 := ((hmask_iff y).mpr hyS)
              have h1' : (decide (1 ≤ y.1) && decide (y.1 ≤ 7) && (((mask >>> (y.1 - 1)) &&& 1 == 1))) = true := by
                rw [Bool.and_eq_true, Bool.and_eq_true]; exact ⟨⟨decide_eq_true h1.1, decide_eq_true h1.2.1⟩, h1.2.2⟩
              rw [h1']; simp
            · have hceq : (S.filter fun s => s.1 < xf.1).card = (S.filter fun s => s.1 < y.1).card := by
                by_contra hne
                exact hsep xf y hxS hyS hne hwa
              rw [← hcomp_eq xf, ← hcomp_eq y] at hceq
              have hceqB : ((List.range x).countP (fun t => decide (1 ≤ t) && decide (t ≤ 7) && (((mask >>> (t - 1)) &&& 1 == 1))) ==
                  (List.range y.1).countP (fun t => decide (1 ≤ t) && decide (t ≤ 7) && (((mask >>> (t - 1)) &&& 1 == 1)))) = true :=
                beq_iff_eq.mpr (by simpa using hceq)
              rw [hceqB]; simp
        have hc3 : (if (x == ia.1 || y.1 == ia.1) = true then (if x < y.1 then y.1 - x == 1 else x - y.1 == 1) else true) = true := by
          by_cases hya : y = ia
          · have h1 : (x == ia.1 || y.1 == ia.1) = true := by rw [hya]; simp
            rw [if_pos h1]
            have hd := hN_deg3 ia hia1 hia7 (hia_eq.symm ▸ hza) (hia_eq.symm ▸ hda) xf (by rw [← hya]; exact hwa.symm)
            dsimp [xf] at hd
            by_cases hlt : x < y.1
            · rw [if_pos hlt]; rw [if_neg (by rw [hya] at hlt; omega)] at hd
              simp [show y.1 - x = 1 by rw [hya]; omega]
            · rw [if_neg hlt]
              have hxne : x ≠ ia.1 := fun h => hxia (Fin.ext h)
              have hlt' : ia.1 < x := by rw [hya] at hlt; omega
              rw [if_pos hlt'] at hd
              simp [show x - y.1 = 1 by rw [hya]; omega]
          · have h1 : (x == ia.1 || y.1 == ia.1) = false := by
              have hxne : x ≠ ia.1 := fun h => hxia (Fin.ext h)
              have hyne : y.1 ≠ ia.1 := fun h => hya (Fin.ext h)
              simp [hxne, hyne]
            rw [if_neg (by simp [h1])]
        have hc4 : (if (x == jb.1 || y.1 == jb.1) = true then (if x < y.1 then y.1 - x == 1 else x - y.1 == 1) else true) = true := by
          by_cases hyb : y = jb
          · have h1 : (x == jb.1 || y.1 == jb.1) = true := by rw [hyb]; simp
            rw [if_pos h1]
            have hd := hN_deg3 jb hjb1 hjb7 (hjb_eq.symm ▸ hzb) (hjb_eq.symm ▸ hdb) xf (by rw [← hyb]; exact hwa.symm)
            dsimp [xf] at hd
            by_cases hlt : x < y.1
            · rw [if_pos hlt]; rw [if_neg (by rw [hyb] at hlt; omega)] at hd
              simp [show y.1 - x = 1 by rw [hyb]; omega]
            · rw [if_neg hlt]
              have hxne : x ≠ jb.1 := fun h => hxjb (Fin.ext h)
              have hlt' : jb.1 < x := by rw [hyb] at hlt; omega
              rw [if_pos hlt'] at hd
              simp [show x - y.1 = 1 by rw [hyb]; omega]
          · have h1 : (x == jb.1 || y.1 == jb.1) = false := by
              have hxne : x ≠ jb.1 := fun h => hxjb (Fin.ext h)
              have hyne : y.1 ≠ jb.1 := fun h => hyb (Fin.ext h)
              simp [hxne, hyne]
            rw [if_neg (by simp [h1])]
        have hc5 : !((x == 0 && y.1 == ia.1 + 1) || (y.1 == 0 && x == ia.1 + 1)) = true := by
          rw [Bool.not_eq_true']; cases h : ((x == 0 && y.1 == ia.1 + 1) || (y.1 == 0 && x == ia.1 + 1))
          · rfl
          · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
            rcases h with ⟨hx0, hyi⟩ | ⟨hy0, hxi⟩
            · exact r1 (by
                have hx' : xf = ⟨0, by omega⟩ := Fin.ext hx0
                have hy' : y = ⟨ia.1 + 1, by omega⟩ := Fin.ext hyi
                rw [← hx', ← hy']; exact hwa)
            · exact r1 (by
                have hy' : y = ⟨0, by omega⟩ := Fin.ext hy0
                have hx' : xf = ⟨ia.1 + 1, by omega⟩ := Fin.ext hxi
                rw [← hy', ← hx']; exact hwa.symm)
        have hc6 : !((x == 8 && y.1 + 1 == ia.1) || (y.1 == 8 && x + 1 == ia.1)) = true := by
          rw [Bool.not_eq_true']; cases h : ((x == 8 && y.1 + 1 == ia.1) || (y.1 == 8 && x + 1 == ia.1))
          · rfl
          · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
            rcases h with ⟨hx8, hyi⟩ | ⟨hy8, hxi⟩
            · exact r2 (by
                have hx' : (⟨8, by omega⟩ : Fin 9) = xf := Fin.ext hx8.symm
                have hy' : (⟨ia.1 - 1, by omega⟩ : Fin 9) = y := Fin.ext (by dsimp; omega)
                rw [hx', hy']; exact hwa)
            · exact r2 (by
                have hy' : (⟨8, by omega⟩ : Fin 9) = y := Fin.ext hy8.symm
                have hx' : (⟨ia.1 - 1, by omega⟩ : Fin 9) = xf := Fin.ext (by dsimp [xf]; omega)
                rw [hy', hx']; exact hwa.symm)
        have hc7 : !((x == 0 && y.1 == jb.1 + 1) || (y.1 == 0 && x == jb.1 + 1)) = true := by
          rw [Bool.not_eq_true']; cases h : ((x == 0 && y.1 == jb.1 + 1) || (y.1 == 0 && x == jb.1 + 1))
          · rfl
          · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
            rcases h with ⟨hx0, hyj⟩ | ⟨hy0, hxj⟩
            · exact r3 (by
                have hx' : xf = ⟨0, by omega⟩ := Fin.ext hx0
                have hy' : y = ⟨jb.1 + 1, by omega⟩ := Fin.ext hyj
                rw [← hx', ← hy']; exact hwa)
            · exact r3 (by
                have hy' : y = ⟨0, by omega⟩ := Fin.ext hy0
                have hx' : xf = ⟨jb.1 + 1, by omega⟩ := Fin.ext hxj
                rw [← hy', ← hx']; exact hwa.symm)
        have hc8 : !((x == 8 && y.1 + 1 == jb.1) || (y.1 == 8 && x + 1 == jb.1)) = true := by
          rw [Bool.not_eq_true']; cases h : ((x == 8 && y.1 + 1 == jb.1) || (y.1 == 8 && x + 1 == jb.1))
          · rfl
          · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
            rcases h with ⟨hx8, hyj⟩ | ⟨hy8, hxj⟩
            · exact r4 (by
                have hx' : (⟨8, by omega⟩ : Fin 9) = xf := Fin.ext hx8.symm
                have hy' : (⟨jb.1 - 1, by omega⟩ : Fin 9) = y := Fin.ext (by dsimp; omega)
                rw [hx', hy']; exact hwa)
            · exact r4 (by
                have hy' : (⟨8, by omega⟩ : Fin 9) = y := Fin.ext hy8.symm
                have hx' : (⟨jb.1 - 1, by omega⟩ : Fin 9) = xf := Fin.ext (by dsimp [xf]; omega)
                rw [hy', hx']; exact hwa.symm)
        dsimp only [allow]
        repeat (rw [Bool.and_eq_true]; constructor)
        · exact hc1
        · exact hc2
        · exact hc3
        · exact hc4
        · exact by simpa using hc5
        · exact by simpa using hc6
        · exact by simpa using hc7
        · exact by simpa using hc8
      have hle_deg := (Finset.card_le_card hsubN).trans Finset.card_image_le
      rw [G.card_neighborFinset_eq_degree, ← countP_range_eq_card_filter 9 allow] at hle_deg
      have h3 := hrest (P xf) (hPnez xf)
      change (List.range 9).countP allow < 3 at hx_ok
      omega

private lemma n10_deg3_t1_not_oneTough_traceable {G : SimpleGraph V} [DecidableRel G.Adj]
    {z a b : V} (hcard : Fintype.card V = 10)
    (h2 : IsTwoConnected G)
    (hza : G.Adj z a) (hzb : G.Adj z b) (hNab : G.neighborFinset z = {a, b}) (hab : a ≠ b)
    (hnab : ¬ G.Adj a b)
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hda : G.degree a = 3) (hdb : G.degree b = 3)
    (htoughJ : IsOneTough (JoinK1 G))
    (ht1 : (compSet G (Finset.univ \ ({a, b} : Finset V))).card ≤ 2)
    (hnotToughH : ¬ IsOneTough (G.induce {v : V | v ≠ z}))
    (P : Fin 9 → V) (hPinj : Function.Injective P) (hPnez : ∀ i, P i ≠ z)
    (hPadj : ∀ i : Fin 8, G.Adj (P i.castSucc) (P i.succ)) :
    IsTraceable G := by
  classical
  let H := G.induce {v : V | v ≠ z}
  have hP_im : Finset.univ.image P = Finset.univ.erase z := by
    refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by
      rw [Finset.card_image_of_injective _ hPinj, Finset.card_univ, Fintype.card_fin,
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, hcard])
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_erase.mpr ⟨hPnez i, Finset.mem_univ _⟩
  have hP_surj_nez : ∀ w : V, w ≠ z → ∃ i : Fin 9, P i = w := fun w hwz => by
    have hm : w ∈ Finset.univ.image P := by rw [hP_im]; exact Finset.mem_erase.mpr ⟨hwz, Finset.mem_univ w⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm; exact ⟨i, hi⟩
  obtain ⟨ia, hia_eq⟩ := hP_surj_nez a hza.ne.symm
  obtain ⟨jb, hjb_eq⟩ := hP_surj_nez b hzb.ne.symm
  have hia_ne_jb : ia ≠ jb := fun h => hab (hia_eq.symm.trans (h ▸ hjb_eq))
  -- Endpoint check for `a` and `b`
  by_cases hia0 : ia.1 = 0
  · refine isTraceable_spliceZ hcard 0 (by omega) P z hPinj hPnez hPadj
      (fun h => absurd h (by omega)) (fun _ => ?_)
    have : (⟨0, by omega⟩ : Fin 9) = ia := Fin.ext hia0.symm
    rw [this, hia_eq]; exact hza
  by_cases hia8 : ia.1 = 8
  · refine isTraceable_spliceZ hcard 9 (by omega) P z hPinj hPnez hPadj (fun _ => ?_)
      (fun h => absurd h (by omega))
    have : (⟨9 - 1, by omega⟩ : Fin 9) = ia := Fin.ext (by simp [hia8])
    rw [this, hia_eq]; exact hza.symm
  by_cases hjb0 : jb.1 = 0
  · refine isTraceable_spliceZ hcard 0 (by omega) P z hPinj hPnez hPadj
      (fun h => absurd h (by omega)) (fun _ => ?_)
    have : (⟨0, by omega⟩ : Fin 9) = jb := Fin.ext hjb0.symm
    rw [this, hjb_eq]; exact hzb
  by_cases hjb8 : jb.1 = 8
  · refine isTraceable_spliceZ hcard 9 (by omega) P z hPinj hPnez hPadj (fun _ => ?_)
      (fun h => absurd h (by omega))
    have : (⟨9 - 1, by omega⟩ : Fin 9) = jb := Fin.ext (by simp [hjb8])
    rw [this, hjb_eq]; exact hzb.symm
  -- Unpack `¬ IsOneTough H`
  unfold IsOneTough at hnotToughH
  push Not at hnotToughH
  obtain ⟨SH, hSH_ne, f, hf_surj, hf_const⟩ := hnotToughH
  let S : Finset (Fin 9) := Finset.univ.filter fun i : Fin 9 => (⟨P i, hPnez i⟩ : {v : V | v ≠ z}) ∈ SH
  have hS_card : S.card = SH.card := by
    refine Finset.card_bij (fun i _ => ⟨P i, hPnez i⟩) (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun i1 _ i2 _ h => hPinj (congrArg Subtype.val h)) (fun w hw => ?_)
    obtain ⟨i, hi⟩ := hP_surj_nez w.1 w.2
    have hweq : (⟨P i, hPnez i⟩ : {v : V | v ≠ z}) = w := Subtype.ext hi
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hweq ▸ hw⟩, hweq⟩
  have hS_pos : 1 ≤ S.card := by rw [hS_card]; exact Finset.card_pos.mpr hSH_ne
  have hS_le4 : S.card ≤ 4 := by
    have hle := Fintype.card_le_of_surjective f hf_surj
    have hcard_dom : Fintype.card {w : {v : V | v ≠ z} // w ∉ SH} = 9 - SH.card := by
      have hcardH : Fintype.card {v : V | v ≠ z} = 9 := by
        have hsub : (Finset.univ.filter fun x : V => x ∈ ({v : V | v ≠ z} : Set V)) =
            Finset.univ.erase z := by ext x; simp
        rw [Fintype.card_subtype, hsub, Finset.card_erase_of_mem (Finset.mem_univ z),
          Finset.card_univ, hcard]
      have hsub : (Finset.univ.filter fun w : {v : V | v ≠ z} => w ∉ SH) = Finset.univ \ SH := by
        ext w; simp
      rw [Fintype.card_subtype, hsub, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, hcardH]
    rw [hcard_dom, Fintype.card_fin] at hle
    omega
  -- Pull `f` back to `col : Fin 9 → Fin (SH.card + 1)` on `Fin 9 \ S`
  let col : Fin 9 → Fin (SH.card + 1) := fun i =>
    if hi : i ∈ S then ⟨0, by omega⟩
    else f ⟨⟨P i, hPnez i⟩, fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
  have hcol_adj : ∀ u v : Fin 9, u ∉ S → v ∉ S → G.Adj (P u) (P v) → col u = col v := by
    intro u v hu hv huv
    dsimp only [col]
    rw [dif_neg hu, dif_neg hv]
    by_contra hne
    exact hne (hf_const _ _ huv)
  have hcol_surj : ∀ c : Fin (SH.card + 1), ∃ i : Fin 9, i ∉ S ∧ col i = c := by
    intro c
    obtain ⟨w, hw⟩ := hf_surj c
    obtain ⟨i, hi⟩ := hP_surj_nez w.1.1 w.1.2
    have hi_notS : i ∉ S := fun him => w.2 (by
      have := (Finset.mem_filter.mp him).2
      have hweq : (⟨P i, hPnez i⟩ : {v : V | v ≠ z}) = w.1 := Subtype.ext hi
      rwa [← hweq])
    refine ⟨i, hi_notS, ?_⟩
    dsimp only [col]; rw [dif_neg hi_notS]
    have hweq : (⟨⟨P i, hPnez i⟩, fun h => hi_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩ :
        {w : {v : V | v ≠ z} // w ∉ SH}) = w := Subtype.ext (Subtype.ext hi)
    rwa [hweq]
  -- Count contiguous runs of `Fin 9 \ S`: `0 ∉ S`, `8 ∉ S`, no adjacent pair in `S`, and distinct runs get distinct colors
  let runStart (i : Fin 9) : Bool :=
    decide (i ∉ S ∧ (i.1 = 0 ∨ ∃ hi : 0 < i.1, (⟨i.1 - 1, by omega⟩ : Fin 9) ∈ S))
  have hcol_eq_run : ∀ i : Fin 9, i ∉ S →
      ∃ j : Fin 9, runStart j = true ∧ j.1 ≤ i.1 ∧
        (∀ t : Fin 9, j.1 ≤ t.1 → t.1 ≤ i.1 → t ∉ S) ∧ col i = col j := by
    intro i hi
    -- Induct downwards on `k = i.1`
    suffices ∀ k : Nat, (hk : k < 9) → (⟨k, hk⟩ : Fin 9) ∉ S →
        ∃ j : Fin 9, runStart j = true ∧ j.1 ≤ k ∧
          (∀ t : Fin 9, j.1 ≤ t.1 → t.1 ≤ k → t ∉ S) ∧ col ⟨k, hk⟩ = col j from
      this i.1 i.2 hi
    intro k
    induction k with
    | zero =>
      intro hk h0
      refine ⟨⟨0, hk⟩, ?_, le_rfl, fun t h1 h2 => by
        have : t = ⟨0, hk⟩ := Fin.ext (by omega); exact this ▸ h0, rfl⟩
      simp only [runStart, decide_eq_true_eq]
      exact ⟨h0, Or.inl trivial⟩
    | succ k ih =>
      intro hk hks
      by_cases hk_prev : (⟨k, by omega⟩ : Fin 9) ∈ S
      · refine ⟨⟨k + 1, hk⟩, ?_, le_rfl, fun t h1 h2 => by
          change k + 1 ≤ t.1 at h1; change t.1 ≤ k + 1 at h2
          have : t = ⟨k + 1, hk⟩ := Fin.ext (by dsimp; omega); rw [this]; exact hks, rfl⟩
        simp only [runStart, decide_eq_true_eq]
        exact ⟨hks, Or.inr ⟨by omega, hk_prev⟩⟩
      · obtain ⟨j, hj_r, hj_le, hj_nS, hj_col⟩ := ih (by omega) hk_prev
        refine ⟨j, hj_r, by change j.1 ≤ k + 1; omega, fun t h1 h2 => ?_, ?_⟩
        · change t.1 ≤ k + 1 at h2
          by_cases htk : t.1 = k + 1
          · have : t = ⟨k + 1, hk⟩ := Fin.ext htk; rw [this]; exact hks
          · exact hj_nS t h1 (by omega)
        · have hadj : G.Adj (P ⟨k, by omega⟩) (P ⟨k + 1, hk⟩) := hPadj ⟨k, by omega⟩
          exact (hcol_adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ hk_prev hks hadj).symm.trans hj_col
  let starts : Finset (Fin 9) := Finset.univ.filter fun j : Fin 9 => runStart j = true
  have him_col : (Finset.univ : Finset (Fin (SH.card + 1))) ⊆ starts.image col := fun c _ => by
    obtain ⟨i, hi_nS, hic⟩ := hcol_surj c
    obtain ⟨j, hj_r, _, _, hj_col⟩ := hcol_eq_run i hi_nS
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_r⟩, hj_col.symm.trans hic⟩
  have hstarts_lb : SH.card + 1 ≤ starts.card := by
    have hc := (Finset.card_le_card him_col).trans Finset.card_image_le
    rwa [Finset.card_univ, Fintype.card_fin] at hc
  let S_good : Finset (Fin 9) := S.filter fun s => ∃ ht : s.1 + 1 < 9, (⟨s.1 + 1, ht⟩ : Fin 9) ∉ S
  have hstarts_er_le : (starts.erase 0).card ≤ S_good.card := by
    refine Finset.card_le_card_of_injOn (fun j : Fin 9 => ⟨j.1 - 1, by omega⟩) ?_ ?_
    · intro j hj
      have hjne : j ≠ 0 := (Finset.mem_erase.mp hj).1
      have hjst := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
      simp only [runStart, decide_eq_true_eq] at hjst
      have hj0 : 0 < j.1 := Fin.pos_of_ne_zero hjne
      have hj9 : j.1 < 9 := j.2
      have hj_prev : (⟨j.1 - 1, by omega⟩ : Fin 9) ∈ S := by
        rcases hjst.2 with h0 | ⟨_, hmem⟩
        · exact absurd (Fin.ext h0) hjne
        · exact hmem
      refine Finset.mem_filter.mpr ⟨hj_prev, by change j.1 - 1 + 1 < 9; omega, ?_⟩
      have heq : (⟨(⟨j.1 - 1, by omega⟩ : Fin 9).1 + 1, by change j.1 - 1 + 1 < 9; omega⟩ : Fin 9) = j :=
        Fin.ext (by change j.1 - 1 + 1 = j.1; omega)
      rw [heq]; exact hjst.1
    · intro j1 hj1 j2 hj2 heq
      have hj1ne : j1 ≠ 0 := (Finset.mem_erase.mp hj1).1
      have hj2ne : j2 ≠ 0 := (Finset.mem_erase.mp hj2).1
      have hval := congrArg Fin.val heq
      simp only at hval
      exact Fin.ext (by have h1 : 0 < j1.1 := Fin.pos_of_ne_zero hj1ne
                        have h2 : 0 < j2.1 := Fin.pos_of_ne_zero hj2ne; omega)
  have hstarts_ub : starts.card ≤ (if (0 : Fin 9) ∈ starts then 1 else 0) + S_good.card := by
    by_cases h0m : (0 : Fin 9) ∈ starts
    · have h1 := Finset.card_erase_add_one h0m
      rw [if_pos h0m]; omega
    · rw [Finset.erase_eq_of_notMem h0m] at hstarts_er_le
      rw [if_neg h0m]; omega
  have hS_good_le : S_good.card ≤ S.card := Finset.card_filter_le _ _
  have h0_in_starts : (0 : Fin 9) ∈ starts := by
    by_contra h0n
    rw [if_neg h0n] at hstarts_ub
    omega
  have h0S : (0 : Fin 9) ∉ S := by
    have := (Finset.mem_filter.mp h0_in_starts).2
    simp only [runStart, decide_eq_true_eq] at this
    exact this.1
  have hS_good_eq : S_good = S := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
    rw [if_pos h0_in_starts] at hstarts_ub; omega)
  have h8S : (8 : Fin 9) ∉ S := fun h8m => by
    rw [← hS_good_eq] at h8m
    obtain ⟨ht, _⟩ := (Finset.mem_filter.mp h8m).2
    exact absurd ht (by omega)
  have hSno_adj : ∀ s ∈ S, (ht : s.1 + 1 < 9) → (⟨s.1 + 1, ht⟩ : Fin 9) ∉ S := fun s hs ht => by
    rw [← hS_good_eq] at hs
    exact (Finset.mem_filter.mp hs).2.2
  have hstarts_eq : starts.card = SH.card + 1 := by
    rw [if_pos h0_in_starts] at hstarts_ub; omega
  have him_eq : starts.image col = Finset.univ := by
    refine (Finset.eq_of_subset_of_card_le him_col ?_).symm
    exact Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin, hstarts_eq])
  have hcol_inj_starts : Set.InjOn col starts := by
    rw [← Finset.card_image_iff, him_eq, Finset.card_univ, Fintype.card_fin, hstarts_eq]
  have hsep : ∀ x y : Fin 9, x ∉ S → y ∉ S →
      (S.filter fun s => s.1 < x.1).card ≠ (S.filter fun s => s.1 < y.1).card →
      ¬ G.Adj (P x) (P y) := fun x y hx hy hne hadj => by
    obtain ⟨jx, hjx_r, hjx_le, hjx_nS, hjx_col⟩ := hcol_eq_run x hx
    obtain ⟨jy, hjy_r, hjy_le, hjy_nS, hjy_col⟩ := hcol_eq_run y hy
    have hjx_m : jx ∈ starts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjx_r⟩
    have hjy_m : jy ∈ starts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjy_r⟩
    have hj_ne : jx ≠ jy := by
      intro heq
      rw [← heq] at hjy_nS hjy_le
      apply hne
      congr 1; ext s
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hsS, hsx⟩; refine ⟨hsS, ?_⟩
        by_contra hge
        have h1 : ¬ (jx.1 ≤ s.1 ∧ s.1 ≤ x.1) := fun ⟨a1, a2⟩ => hjx_nS s a1 a2 hsS
        have hsy : s.1 < y.1 := by omega
        exact hjy_nS s (by omega) (by omega) hsS
      · rintro ⟨hsS, hsy⟩; refine ⟨hsS, ?_⟩
        by_contra hge
        have h1 : ¬ (jx.1 ≤ s.1 ∧ s.1 ≤ y.1) := fun ⟨a1, a2⟩ => hjy_nS s a1 a2 hsS
        exact hjx_nS s (by omega) (by omega) hsS
    have hcol_ne : col x ≠ col y := by
      rw [hjx_col, hjy_col]
      intro hcol
      exact hj_ne (hcol_inj_starts hjx_m hjy_m hcol)
    exact hcol_ne (hcol_adj x y hx hy hadj)
  -- Now split `S.card = 1` vs `2 ≤ S.card ≤ 4`!
  by_cases hS1 : S.card = 1
  · obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp hS1
    have hs_mem : s ∈ S := by rw [hs_eq]; simp
    have hs0 : 0 < s.1 := Fin.pos_of_ne_zero (fun h => h0S (h ▸ hs_mem))
    have hs8 : s.1 < 8 := by
      have : s ≠ 8 := fun h => h8S (h ▸ hs_mem)
      omega
    -- `P 0` and `P 8` are separated by `s` (`col 0 ≠ col 8`)
    have h0_nS : (0 : Fin 9) ∉ S := h0S
    have h8_nS : (8 : Fin 9) ∉ S := h8S
    have hcol_08 : col 0 ≠ col 8 := fun heq => by
      obtain ⟨j0, hj0_r, hj0_le, _, hj0_col⟩ := hcol_eq_run 0 h0_nS
      obtain ⟨j8, hj8_r, hj8_le, hj8_nS, hj8_col⟩ := hcol_eq_run 8 h8_nS
      have hj0_eq : j0 = 0 := Fin.ext (by omega)
      have hj8_gt : s.1 < j8.1 := by
        by_contra hle
        exact hj8_nS s (by omega) (by omega) hs_mem
      have hj0_m : j0 ∈ starts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0_r⟩
      have hj8_m : j8 ∈ starts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj8_r⟩
      have hjne : j0 ≠ j8 := fun h => by rw [h] at hj0_eq; omega
      exact hjne (hcol_inj_starts hj0_m hj8_m (hj0_col.symm.trans (heq.trans hj8_col)))
    -- Every `x` with `x.1 < s.1` has `col x = col 0`, every `x` with `s.1 < x.1` has `col x = col 8`
    have hcol_lt : ∀ x : Fin 9, x.1 < s.1 → col x = col 0 := fun x hx => by
      have hx_nS : x ∉ S := fun hm => by rw [hs_eq, Finset.mem_singleton] at hm; rw [hm] at hx; omega
      obtain ⟨jx, hjx_r, hjx_le, _, hjx_col⟩ := hcol_eq_run x hx_nS
      have hjx0 : jx = 0 := by
        by_contra hne
        have hjx_st := (Finset.mem_filter.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjx_r⟩)).2
        simp only [runStart, decide_eq_true_eq] at hjx_st
        rcases hjx_st.2 with h0 | ⟨_, hprev⟩
        · exact hne (Fin.ext h0)
        · rw [hs_eq, Finset.mem_singleton] at hprev
          have := congrArg Fin.val hprev; simp at this; omega
      obtain ⟨j0, _, hj0_le, _, hj0_col⟩ := hcol_eq_run 0 h0_nS
      have hj0_eq : j0 = 0 := Fin.ext (by omega)
      rw [hjx_col, hjx0, hj0_col, hj0_eq]
    have hcol_gt : ∀ x : Fin 9, s.1 < x.1 → col x = col 8 := fun x hx => by
      have hx_nS : x ∉ S := fun hm => by rw [hs_eq, Finset.mem_singleton] at hm; rw [hm] at hx; omega
      obtain ⟨jx, hjx_r, hjx_le, hjx_nS, hjx_col⟩ := hcol_eq_run x hx_nS
      have hjx_gt : s.1 < jx.1 := by
        by_contra hle; exact hjx_nS s (by omega) (by omega) hs_mem
      have hjx_eq : jx.1 = s.1 + 1 := by
        have hjx_st := (Finset.mem_filter.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjx_r⟩)).2
        simp only [runStart, decide_eq_true_eq] at hjx_st
        rcases hjx_st.2 with h0 | ⟨_, hprev⟩
        · omega
        · rw [hs_eq, Finset.mem_singleton] at hprev
          have := congrArg Fin.val hprev; simp at this; omega
      obtain ⟨j8, hj8_r, _, hj8_nS, hj8_col⟩ := hcol_eq_run 8 h8_nS
      have hj8_gt : s.1 < j8.1 := by
        by_contra hle; exact hj8_nS s (by omega) (by omega) hs_mem
      have hj8_eq : j8.1 = s.1 + 1 := by
        have hj8_st := (Finset.mem_filter.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj8_r⟩)).2
        simp only [runStart, decide_eq_true_eq] at hj8_st
        rcases hj8_st.2 with h0 | ⟨_, hprev⟩
        · omega
        · rw [hs_eq, Finset.mem_singleton] at hprev
          have := congrArg Fin.val hprev; simp at this; omega
      have : jx = j8 := Fin.ext (by omega)
      rw [hjx_col, this, ← hj8_col]
    -- Show `s ≠ ia` and `s ≠ jb` using `ht1` (`ReachIn G (univ \ {a,b}) (P 0) (P 8)`)
    set C : Finset V := Finset.univ \ ({a, b} : Finset V)
    have hreach08 : ReachIn G C (P 0) (P 8) := by
      have h0C : P 0 ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h)
        · exact hia0 (congrArg Fin.val (hPinj (h.trans hia_eq.symm))).symm
        · exact hjb0 (congrArg Fin.val (hPinj (h.trans hjb_eq.symm))).symm⟩
      have h8C : P 8 ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h)
        · exact hia8 (congrArg Fin.val (hPinj (h.trans hia_eq.symm))).symm
        · exact hjb8 (congrArg Fin.val (hPinj (h.trans hjb_eq.symm))).symm⟩
      have hzC : z ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [hza.ne, hzb.ne]⟩
      have hCz_eq : compOf G C z = {z} := by
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hzC, reachIn_refl hzC⟩, fun w hw => ?_⟩
        obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hw).2
        cases p with
        | nil => rfl
        | @cons _ x _ hzx _ =>
          have hxC := hp x (by simp)
          have hxab : x = a ∨ x = b := by
            have := (G.mem_neighborFinset z x).mpr hzx; rw [hNab, Finset.mem_insert, Finset.mem_singleton] at this; exact this
          exfalso; rcases hxab with h1 | h1
          · exact (Finset.mem_sdiff.mp hxC).2 (by rw [h1]; simp)
          · exact (Finset.mem_sdiff.mp hxC).2 (by rw [h1]; simp)
      have h0_mem : compOf G C (P 0) ∈ compSet G C := Finset.mem_image_of_mem _ h0C
      have h8_mem : compOf G C (P 8) ∈ compSet G C := Finset.mem_image_of_mem _ h8C
      have hz_mem : compOf G C z ∈ compSet G C := Finset.mem_image_of_mem _ hzC
      have h0_nez : compOf G C (P 0) ≠ compOf G C z := fun h => by
        have : P 0 ∈ compOf G C z := h ▸ Finset.mem_filter.mpr ⟨h0C, reachIn_refl h0C⟩
        rw [hCz_eq, Finset.mem_singleton] at this; exact hPnez 0 this
      have h8_nez : compOf G C (P 8) ≠ compOf G C z := fun h => by
        have : P 8 ∈ compOf G C z := h ▸ Finset.mem_filter.mpr ⟨h8C, reachIn_refl h8C⟩
        rw [hCz_eq, Finset.mem_singleton] at this; exact hPnez 8 this
      have h08_eq : compOf G C (P 0) = compOf G C (P 8) := by
        by_contra hne
        have hsub3 : ({compOf G C z, compOf G C (P 0), compOf G C (P 8)} : Finset (Finset V)) ⊆ compSet G C := by
          intro K hK; simp only [Finset.mem_insert, Finset.mem_singleton] at hK
          rcases hK with rfl | rfl | rfl <;> assumption
        have hc3 : ({compOf G C z, compOf G C (P 0), compOf G C (P 8)} : Finset (Finset V)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h0_nez.symm, h8_nez.symm]), Finset.card_pair hne]
        have := Finset.card_le_card hsub3
        omega
      have hm : P 8 ∈ compOf G C (P 0) := h08_eq ▸ Finset.mem_filter.mpr ⟨h8C, reachIn_refl h8C⟩
      exact (Finset.mem_filter.mp hm).2
    have hs_ne_ia : s ≠ ia := fun h => by
      obtain ⟨p, hp⟩ := hreach08
      have hcol_p : ∀ u v : V, (∀ w ∈ p.support, w ∈ C) → col 0 = col 0 → True := fun _ _ _ _ => trivial
      have hwalk_col : ∀ {x y : V} (q : G.Walk x y), (∀ w ∈ q.support, w ∈ C) →
          ∀ ix iy : Fin 9, P ix = x → P iy = y → ix ∉ S → iy ∉ S → col ix = col iy := by
        intro x y q hq
        induction q with
        | nil => intro ix iy hx hy _ _; have := hPinj (hx.trans hy.symm); rw [this]
        | @cons u u' v huv rest ih =>
          intro ix iy hx hy hix hiy
          have hu'C : u' ∈ C := hq u' (by simp)
          have hu'z : u' ≠ z := fun hz => (Finset.mem_sdiff.mp hu'C).2 (by
            -- `z` is in `C`, wait `u' ≠ z`! Why is `u' ≠ z`?
            -- Because `u' ∈ C = univ \ {a, b}`, wait `u' = z` COULD be in `C`, EXCEPT `z` only connects to `a, b ∉ C`!
            -- Even simpler: `u = P ix ≠ z` is in `C` (`u ≠ a, b`), so `u ≁ z`!
            exfalso
            have hadj : G.Adj z (P ix) := hz ▸ hx ▸ huv.symm
            have hm := (G.mem_neighborFinset z (P ix)).mpr hadj
            rw [hNab, Finset.mem_insert, Finset.mem_singleton] at hm
            have huC := hq u (by simp)
            rcases hm with h1 | h1
            · exact (Finset.mem_sdiff.mp huC).2 (by rw [← hx, h1]; simp)
            · exact (Finset.mem_sdiff.mp huC).2 (by rw [← hx, h1]; simp))
          obtain ⟨iu', hiu'⟩ := hP_surj_nez u' hu'z
          have hiu'_nS : iu' ∉ S := fun hm => by
            rw [hs_eq, Finset.mem_singleton] at hm
            have h1 : iu' = ia := hm.trans h
            rw [h1, hia_eq] at hiu'
            exact (Finset.mem_sdiff.mp hu'C).2 (by rw [← hiu']; simp)
          have h1 := hcol_adj ix iu' hix hiu'_nS (by rw [hx, hiu']; exact huv)
          have h2 := ih (fun w hw => hq w (by simp [hw])) iu' iy hiu' hy hiu'_nS hiy
          exact h1.trans h2
      exact hcol_08 (hwalk_col p hp 0 8 rfl rfl h0_nS h8_nS)
    have hs_ne_jb : s ≠ jb := fun h => by
      obtain ⟨p, hp⟩ := hreach08
      have hwalk_col : ∀ {x y : V} (q : G.Walk x y), (∀ w ∈ q.support, w ∈ C) →
          ∀ ix iy : Fin 9, P ix = x → P iy = y → ix ∉ S → iy ∉ S → col ix = col iy := by
        intro x y q hq
        induction q with
        | nil => intro ix iy hx hy _ _; have := hPinj (hx.trans hy.symm); rw [this]
        | @cons u u' v huv rest ih =>
          intro ix iy hx hy hix hiy
          have hu'C : u' ∈ C := hq u' (by simp)
          have hu'z : u' ≠ z := fun hz => (Finset.mem_sdiff.mp hu'C).2 (by
            exfalso
            have hadj : G.Adj z (P ix) := hz ▸ hx ▸ huv.symm
            have hm := (G.mem_neighborFinset z (P ix)).mpr hadj
            rw [hNab, Finset.mem_insert, Finset.mem_singleton] at hm
            have huC := hq u (by simp)
            rcases hm with h1 | h1
            · exact (Finset.mem_sdiff.mp huC).2 (by rw [← hx, h1]; simp)
            · exact (Finset.mem_sdiff.mp huC).2 (by rw [← hx, h1]; simp))
          obtain ⟨iu', hiu'⟩ := hP_surj_nez u' hu'z
          have hiu'_nS : iu' ∉ S := fun hm => by
            rw [hs_eq, Finset.mem_singleton] at hm
            have h1 : iu' = jb := hm.trans h
            rw [h1, hjb_eq] at hiu'
            exact (Finset.mem_sdiff.mp hu'C).2 (by rw [← hiu']; simp)
          have h1 := hcol_adj ix iu' hix hiu'_nS (by rw [hx, hiu']; exact huv)
          have h2 := ih (fun w hw => hq w (by simp [hw])) iu' iy hiu' hy hiu'_nS hiy
          exact h1.trans h2
      exact hcol_08 (hwalk_col p hp 0 8 rfl rfl h0_nS h8_nS)
    -- By `h2.2 (P s)`, `{ia, jb}` must be on opposite sides of `s`!
    have hopp : (ia.1 < s.1 ∧ s.1 < jb.1) ∨ (jb.1 < s.1 ∧ s.1 < ia.1) := by
      by_contra hsame
      have h0_er : P 0 ∈ Finset.univ.erase (P s) := Finset.mem_erase.mpr ⟨fun h => by
        have := congrArg Fin.val (hPinj h); omega, Finset.mem_univ _⟩
      have h8_er : P 8 ∈ Finset.univ.erase (P s) := Finset.mem_erase.mpr ⟨fun h => by
        have := congrArg Fin.val (hPinj h); omega, Finset.mem_univ _⟩
      obtain ⟨p, hp⟩ := (h2.2 (P s)).2 (P 0) h0_er (P 8) h8_er
      have hp_avoid : ∀ w ∈ p.support, w ≠ P s := fun w hw => (Finset.mem_erase.mp (hp w hw)).1
      have hia_ne_s : ia.1 ≠ s.1 := fun h => hs_ne_ia (Fin.ext h.symm)
      have hjb_ne_s : jb.1 ≠ s.1 := fun h => hs_ne_jb (Fin.ext h.symm)
      rcases (by omega : (ia.1 < s.1 ∧ jb.1 < s.1) ∨ (s.1 < ia.1 ∧ s.1 < jb.1)) with ⟨hia_lt, hjb_lt⟩ | ⟨hia_gt, hjb_gt⟩
      · have hreach_side : ∀ {x y : V} (q : G.Walk x y), (∀ w ∈ q.support, w ≠ P s) →
            (x = z ∨ ∃ ix : Fin 9, P ix = x ∧ ix.1 < s.1) →
            (y = z ∨ ∃ iy : Fin 9, P iy = y ∧ iy.1 < s.1) := by
          intro x y q hq hx
          induction q with
          | nil => exact hx
          | @cons u u' v huv rest ih =>
            apply ih (fun w hw => hq w (by simp [hw]))
            have hu'_nes : u' ≠ P s := hq u' (by simp)
            rcases hx with hxz | ⟨iu, hiu, hiu_lt⟩
            · right
              have hm := (G.mem_neighborFinset z u').mpr (hxz ▸ huv)
              rw [hNab, Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with hua | hub
              · exact ⟨ia, hia_eq.trans hua.symm, hia_lt⟩
              · exact ⟨jb, hjb_eq.trans hub.symm, hjb_lt⟩
            · by_cases hu'z : u' = z
              · left; exact hu'z
              · right
                obtain ⟨iu', hiu'⟩ := hP_surj_nez u' hu'z
                have hiu'_nes : iu' ≠ s := fun h => hu'_nes (by rw [← hiu', h])
                have hiu'_nS : iu' ∉ S := fun hm => by
                  rw [hs_eq, Finset.mem_singleton] at hm; exact hiu'_nes hm
                have hiu_nS : iu ∉ S := fun hm => by
                  rw [hs_eq, Finset.mem_singleton] at hm; rw [hm] at hiu_lt; omega
                have hce := hcol_adj iu iu' hiu_nS hiu'_nS (by rw [hiu, hiu']; exact huv)
                refine ⟨iu', hiu', ?_⟩
                by_contra hge
                have hgt : s.1 < iu'.1 := by
                  have : iu'.1 ≠ s.1 := fun h => hiu'_nes (Fin.ext h)
                  omega
                have h0eq8 : col 0 = col 8 := by
                  rw [← hcol_lt iu hiu_lt, hce, hcol_gt iu' hgt]
                exact hcol_08 h0eq8
        rcases hreach_side p hp_avoid (Or.inr ⟨0, rfl, hs0⟩) with h8z | ⟨i8, hi8, hi8_lt⟩
        · exact hPnez 8 h8z
        · have := congrArg Fin.val (hPinj hi8); omega
      · have hreach_side : ∀ {x y : V} (q : G.Walk x y), (∀ w ∈ q.support, w ≠ P s) →
            (x = z ∨ ∃ ix : Fin 9, P ix = x ∧ s.1 < ix.1) →
            (y = z ∨ ∃ iy : Fin 9, P iy = y ∧ s.1 < iy.1) := by
          intro x y q hq hx
          induction q with
          | nil => exact hx
          | @cons u u' v huv rest ih =>
            apply ih (fun w hw => hq w (by simp [hw]))
            have hu'_nes : u' ≠ P s := hq u' (by simp)
            rcases hx with hxz | ⟨iu, hiu, hiu_gt⟩
            · right
              have hm := (G.mem_neighborFinset z u').mpr (hxz ▸ huv)
              rw [hNab, Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with hua | hub
              · exact ⟨ia, hia_eq.trans hua.symm, hia_gt⟩
              · exact ⟨jb, hjb_eq.trans hub.symm, hjb_gt⟩
            · by_cases hu'z : u' = z
              · left; exact hu'z
              · right
                obtain ⟨iu', hiu'⟩ := hP_surj_nez u' hu'z
                have hiu'_nes : iu' ≠ s := fun h => hu'_nes (by rw [← hiu', h])
                have hiu'_nS : iu' ∉ S := fun hm => by
                  rw [hs_eq, Finset.mem_singleton] at hm; exact hiu'_nes hm
                have hiu_nS : iu ∉ S := fun hm => by
                  rw [hs_eq, Finset.mem_singleton] at hm; rw [hm] at hiu_gt; omega
                have hce := hcol_adj iu iu' hiu_nS hiu'_nS (by rw [hiu, hiu']; exact huv)
                refine ⟨iu', hiu', ?_⟩
                by_contra hle
                have hlt : iu'.1 < s.1 := by
                  have : iu'.1 ≠ s.1 := fun h => hiu'_nes (Fin.ext h)
                  omega
                have h8eq0 : col 8 = col 0 := by
                  rw [← hcol_gt iu hiu_gt, hce, hcol_lt iu' hlt]
                exact hcol_08 h8eq0.symm
        rcases hreach_side p.reverse (fun w hw => hp_avoid w (by simpa [SimpleGraph.Walk.support_reverse] using hw))
            (Or.inr ⟨8, rfl, hs8⟩) with h0z | ⟨i0, hi0, hi0_gt⟩
        · exact hPnez 0 h0z
        · have := congrArg Fin.val (hPinj hi0); omega
    -- Helper: solve `k = 1` given `iL < s < iR`!
    have hsolve_k1 : ∀ (a' b' : V) (iL iR : Fin 9),
        G.Adj z a' → G.Adj z b' → G.neighborFinset z = {a', b'} → a' ≠ b' →
        G.degree a' = 3 → G.degree b' = 3 → P iL = a' → P iR = b' →
        iL.1 < s.1 → s.1 < iR.1 → IsTraceable G := by
      intro a' b' iL iR hza' hzb' hNab' ha'b' hda' hdb' hiL_eq hiR_eq hiL_lt hiR_gt
      have hnotz' : ∀ k : Fin 9, k ≠ iL → k ≠ iR → ¬ G.Adj (P k) z := fun k hkL hkR hkz => by
        have hm := (G.mem_neighborFinset z (P k)).mpr hkz.symm
        rw [hNab', Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h1
        · exact hkL (hPinj (h1.trans hiL_eq.symm))
        · exact hkR (hPinj (h1.trans hiR_eq.symm))
      have hs_ge3 : 3 ≤ s.1 := by
        by_contra hle2
        have h0L : (0 : Fin 9) ≠ iL := fun h => by
          have h0_eq : iL.1 = 0 := (congrArg Fin.val h).symm
          have ha'_or : a' = a ∨ a' = b := by
            have := (G.mem_neighborFinset z a').mpr hza'; rw [hNab, Finset.mem_insert, Finset.mem_singleton] at this; exact this
          rcases ha'_or with haa | hab'
          · exact hia0 (by have := congrArg Fin.val (hPinj (hiL_eq.trans (haa.trans hia_eq.symm))); omega)
          · exact hjb0 (by have := congrArg Fin.val (hPinj (hiL_eq.trans (hab'.trans hjb_eq.symm))); omega)
        have h0R : (0 : Fin 9) ≠ iR := fun h => by have := congrArg Fin.val h; omega
        have hsub : G.neighborFinset (P 0) ⊆ {P 1, P s} := fun w hw => by
          have hwa := (G.mem_neighborFinset (P 0) w).mp hw
          have hwz : w ≠ z := fun hz => hnotz' 0 h0L h0R (hz ▸ hwa)
          obtain ⟨y, rfl⟩ := hP_surj_nez w hwz
          have hy_le : y.1 ≤ s.1 := by
            by_contra hgt
            have hce := hcol_adj 0 y h0_nS (fun hm => by rw [hs_eq, Finset.mem_singleton] at hm; rw [hm] at hgt; omega) hwa
            exact hcol_08 (hce.trans (hcol_gt y (by omega)))
          have hy0 : y.1 ≠ 0 := fun h => G.loopless.irrefl (P 0) ((Fin.ext h : y = 0) ▸ hwa)
          rcases (by omega : s.1 = 1 ∨ s.1 = 2) with hs1 | hs2
          · have : y = s := Fin.ext (by omega); simp [this]
          · have hy12 : y = 1 ∨ y = 2 := by
              rcases (by omega : y.1 = 1 ∨ y.1 = 2) with h1 | h2
              · left; exact Fin.ext h1
              · right; exact Fin.ext h2
            rcases hy12 with hy1 | hy2
            · rw [hy1]; simp
            · have hs2' : s = 2 := Fin.ext (show s.1 = 2 by omega)
              rw [hy2, hs2']; simp
        have hc := (Finset.card_le_card hsub).trans Finset.card_le_two
        rw [G.card_neighborFinset_eq_degree] at hc
        have := hrest (P 0) (hPnez 0)
        omega
      have hs_le5 : s.1 ≤ 5 := by
        by_contra hge6
        have h8L : (8 : Fin 9) ≠ iL := fun h => by have := congrArg Fin.val h; omega
        have h8R : (8 : Fin 9) ≠ iR := fun h => by
          have h8_eq : iR.1 = 8 := (congrArg Fin.val h).symm
          have hb'_or : b' = a ∨ b' = b := by
            have := (G.mem_neighborFinset z b').mpr hzb'; rw [hNab, Finset.mem_insert, Finset.mem_singleton] at this; exact this
          rcases hb'_or with hba | hbb
          · exact hia8 (by have := congrArg Fin.val (hPinj (hiR_eq.trans (hba.trans hia_eq.symm))); omega)
          · exact hjb8 (by have := congrArg Fin.val (hPinj (hiR_eq.trans (hbb.trans hjb_eq.symm))); omega)
        have hsub : G.neighborFinset (P 8) ⊆ {P 7, P s} := fun w hw => by
          have hwa := (G.mem_neighborFinset (P 8) w).mp hw
          have hwz : w ≠ z := fun hz => hnotz' 8 h8L h8R (hz ▸ hwa)
          obtain ⟨y, rfl⟩ := hP_surj_nez w hwz
          have hy_ge : s.1 ≤ y.1 := by
            by_contra hlt
            have hce := hcol_adj 8 y h8_nS (fun hm => by rw [hs_eq, Finset.mem_singleton] at hm; rw [hm] at hlt; omega) hwa
            exact hcol_08 ((hcol_lt y (by omega)).symm.trans hce.symm)
          have hy8 : y.1 ≠ 8 := fun h => G.loopless.irrefl (P 8) ((Fin.ext h : y = 8) ▸ hwa)
          rcases (by omega : s.1 = 7 ∨ s.1 = 6) with hs7 | hs6
          · have : y = s := Fin.ext (by omega); simp [this]
          · rcases (by omega : y.1 = 7 ∨ y.1 = 6) with h7 | h6
            · have : y = 7 := Fin.ext h7; rw [this]; simp
            · have : y = s := Fin.ext (by omega); simp [this]
        have hc := (Finset.card_le_card hsub).trans Finset.card_le_two
        rw [G.card_neighborFinset_eq_degree] at hc
        have := hrest (P 8) (hPnez 8)
        omega
      -- Apply `k1Path_to_walk` to left block `q1 : Fin s.1 → V` and right block `q2 : Fin (8 - s.1) → V`
      have hm1_cases : s.1 = 3 ∨ s.1 = 4 ∨ s.1 = 5 := by omega
      let q1 : Fin s.1 → V := fun t => P ⟨t.1, by omega⟩
      have hq1_inj : Function.Injective q1 := fun t1 t2 ht =>
        Fin.ext (by have := congrArg Fin.val (hPinj ht); simp at this; exact this)
      have hq1_adj : ∀ t : Nat, (ht : t + 1 < s.1) → G.Adj (q1 ⟨t, by omega⟩) (q1 ⟨t + 1, ht⟩) :=
        fun t ht => hPadj ⟨t, by omega⟩
      have hq1_nes : ∀ i : Fin s.1, q1 i ≠ P s := fun i h => by
        have := congrArg Fin.val (hPinj h); simp at this; omega
      have hq1_ms : G.Adj (q1 ⟨s.1 - 1, by omega⟩) (P s) := by
        have h := hPadj ⟨s.1 - 1, by omega⟩
        have h1 : (⟨s.1 - 1, by omega⟩ : Fin 8).castSucc = ⟨s.1 - 1, by omega⟩ := Fin.ext rfl
        have h2 : (⟨s.1 - 1, by omega⟩ : Fin 8).succ = s := Fin.ext (by simp; omega)
        rw [h1, h2] at h; exact h
      have hq1_nbr_sub : ∀ (j : Fin s.1) (w : V), G.Adj (q1 j) w → w ≠ z →
          w = P s ∨ ∃ k : Fin s.1, q1 k = w := fun j w hjw hwz => by
        obtain ⟨y, rfl⟩ := hP_surj_nez w hwz
        by_cases hys : y = s
        · left; rw [hys]
        · right
          have hy_lt : y.1 < s.1 := by
            by_contra hge
            have hgt : s.1 < y.1 := by
              have hne : y.1 ≠ s.1 := fun h => hys (Fin.ext h)
              omega
            have hj_nS : (⟨j.1, by omega⟩ : Fin 9) ∉ S := fun hm => by
              rw [hs_eq, Finset.mem_singleton] at hm; have := congrArg Fin.val hm; simp at this; omega
            have hy_nS : y ∉ S := fun hm => by
              rw [hs_eq, Finset.mem_singleton] at hm; exact hys hm
            have hce := hcol_adj ⟨j.1, by omega⟩ y hj_nS hy_nS hjw
            exact hcol_08 ((hcol_lt ⟨j.1, by omega⟩ j.2).symm.trans (hce.trans (hcol_gt y hgt)))
          exact ⟨⟨y.1, hy_lt⟩, rfl⟩
      have hdeg_q1_a : (Finset.univ.filter (fun w : V =>
          (w = P s ∨ ∃ k : Fin s.1, q1 k = w) ∧ G.Adj (q1 ⟨iL.1, hiL_lt⟩) w)).card = 2 := by
        have hfil : (Finset.univ.filter (fun w : V =>
            (w = P s ∨ ∃ k : Fin s.1, q1 k = w) ∧ G.Adj (q1 ⟨iL.1, hiL_lt⟩) w)) =
            (G.neighborFinset a').erase z := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, G.mem_neighborFinset]
          have hq1L : q1 ⟨iL.1, hiL_lt⟩ = a' := by dsimp [q1]; exact hiL_eq
          rw [hq1L]
          constructor
          · rintro ⟨hw_mem, haw⟩
            exact ⟨fun hwz => by
              rcases hw_mem with hw | ⟨k, hkw⟩
              · exact hPnez s (hw.symm.trans hwz)
              · exact hPnez ⟨k.1, by omega⟩ (hkw.trans hwz), haw⟩
          · rintro ⟨hwz, haw⟩
            exact ⟨hq1_nbr_sub ⟨iL.1, hiL_lt⟩ w (hq1L.symm ▸ haw) hwz, haw⟩
        rw [hfil, Finset.card_erase_of_mem ((G.mem_neighborFinset a' z).mpr hza'.symm),
          G.card_neighborFinset_eq_degree, hda']
      have hdeg_q1_rest : ∀ j : Fin s.1, j ≠ ⟨iL.1, hiL_lt⟩ →
          3 ≤ (Finset.univ.filter (fun w : V =>
            (w = P s ∨ ∃ k : Fin s.1, q1 k = w) ∧ G.Adj (q1 j) w)).card := fun j hj => by
        have hj_ne_L : (⟨j.1, by omega⟩ : Fin 9) ≠ iL := fun h =>
          hj (Fin.ext (by simpa using congrArg Fin.val h))
        have hj_ne_R : (⟨j.1, by omega⟩ : Fin 9) ≠ iR := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        have hj_nz : ¬ G.Adj (q1 j) z := hnotz' ⟨j.1, by omega⟩ hj_ne_L hj_ne_R
        have hfil : (Finset.univ.filter (fun w : V =>
            (w = P s ∨ ∃ k : Fin s.1, q1 k = w) ∧ G.Adj (q1 j) w)) = G.neighborFinset (q1 j) := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, G.mem_neighborFinset]
          constructor
          · exact fun h => h.2
          · intro hjw
            have hwz : w ≠ z := fun h => hj_nz (h ▸ hjw)
            exact ⟨hq1_nbr_sub j w hjw hwz, hjw⟩
        rw [hfil, G.card_neighborFinset_eq_degree]
        exact hrest (q1 j) (hPnez ⟨j.1, by omega⟩)
      have h2_q1 : s.1 = 5 → ∀ v : Fin s.1, v ≠ ⟨iL.1, hiL_lt⟩ →
          ∀ T : Finset (Fin s.1), T.Nonempty → v ∉ T → ⟨iL.1, hiL_lt⟩ ∉ T →
          ∃ x ∈ T, G.Adj (q1 x) (P s) ∨ ∃ y : Fin s.1, y ≠ v ∧ y ∉ T ∧ G.Adj (q1 x) (q1 y) := by
        intro hs5 v hv T hTne hvT hiLT
        by_contra hno
        push Not at hno
        obtain ⟨x0, hx0T⟩ := hTne
        have hx0_er : q1 x0 ∈ Finset.univ.erase (q1 v) := Finset.mem_erase.mpr ⟨fun h => by
          exact hvT ((hq1_inj h) ▸ hx0T), Finset.mem_univ _⟩
        have hz_er : z ∈ Finset.univ.erase (q1 v) := Finset.mem_erase.mpr ⟨(hPnez _).symm, Finset.mem_univ _⟩
        obtain ⟨wp, hwp⟩ := (h2.2 (q1 v)).2 (q1 x0) hx0_er z hz_er
        have hstay : ∀ {u w : V} (r : G.Walk u w), (∀ t ∈ r.support, t ≠ q1 v) →
            (∃ x ∈ T, q1 x = u) → (∃ y ∈ T, q1 y = w) := by
          intro u w r hr hu
          induction r with
          | nil => exact hu
          | @cons u u' w huu' rest ih =>
            apply ih (fun t ht => hr t (by simp [ht]))
            obtain ⟨x, hxT, rfl⟩ := hu
            have hu'_nev : u' ≠ q1 v := hr u' (by simp)
            have hx_neL : (⟨x.1, by omega⟩ : Fin 9) ≠ iL := fun h => by
              apply hiLT
              have hxL : x = ⟨iL.1, hiL_lt⟩ := Fin.ext (by simpa using congrArg Fin.val h)
              rwa [← hxL]
            have hx_neR : (⟨x.1, by omega⟩ : Fin 9) ≠ iR := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            have hu'_nez : u' ≠ z := fun h => hnotz' ⟨x.1, by omega⟩ hx_neL hx_neR (h ▸ huu')
            rcases hq1_nbr_sub x u' huu' hu'_nez with rfl | ⟨y, rfl⟩
            · exact absurd huu' (hno x hxT).1
            · have hy_nev : y ≠ v := fun h => hu'_nev (congrArg q1 h)
              by_cases hyT : y ∈ T
              · exact ⟨y, hyT, rfl⟩
              · exact absurd huu' ((hno x hxT).2 y hy_nev hyT)
        obtain ⟨y, _, hyz⟩ := hstay wp (fun t ht => (Finset.mem_erase.mp (hwp t ht)).1) ⟨x0, hx0T, rfl⟩
        exact hPnez _ hyz
      obtain ⟨p1, hp1_inj, hp1_im, hp1_0, hp1_s, hp1_adj⟩ :=
        k1Path_to_walk (by omega) hs_le5 hm1_cases q1 hq1_inj hq1_adj (P s) hq1_nes hq1_ms
          ⟨iL.1, hiL_lt⟩ hdeg_q1_a hdeg_q1_rest h2_q1
      let m2 := 8 - s.1
      have hm2_cases : m2 = 3 ∨ m2 = 4 ∨ m2 = 5 := by omega
      let q2 : Fin m2 → V := fun t => P ⟨8 - t.1, by omega⟩
      have hq2_inj : Function.Injective q2 := fun t1 t2 ht =>
        Fin.ext (by have := congrArg Fin.val (hPinj ht); simp at this; omega)
      have hq2_adj : ∀ t : Nat, (ht : t + 1 < m2) → G.Adj (q2 ⟨t, by omega⟩) (q2 ⟨t + 1, ht⟩) := fun t ht => by
        dsimp only [q2]
        have hi1 : (⟨8 - (⟨t, by omega⟩ : Fin m2).1, by omega⟩ : Fin 9) = (⟨8 - (t + 1), by omega⟩ : Fin 8).succ :=
          Fin.ext (by simp; omega)
        have hi2 : (⟨8 - (⟨t + 1, ht⟩ : Fin m2).1, by omega⟩ : Fin 9) = (⟨8 - (t + 1), by omega⟩ : Fin 8).castSucc :=
          Fin.ext (by simp)
        rw [hi1, hi2]
        exact (hPadj ⟨8 - (t + 1), by omega⟩).symm
      have hq2_nes : ∀ i : Fin m2, q2 i ≠ P s := fun i h => by
        have := congrArg Fin.val (hPinj h); simp at this; omega
      have hq2_ms : G.Adj (q2 ⟨m2 - 1, by omega⟩) (P s) := by
        have h := (hPadj ⟨s.1, by omega⟩).symm
        have h1 : (⟨s.1, by omega⟩ : Fin 8).succ = ⟨8 - (m2 - 1), by omega⟩ := Fin.ext (by simp [m2]; omega)
        have h2 : (⟨s.1, by omega⟩ : Fin 8).castSucc = s := Fin.ext rfl
        rw [h1, h2] at h; exact h
      have hq2_nbr_sub : ∀ (j : Fin m2) (w : V), G.Adj (q2 j) w → w ≠ z →
          w = P s ∨ ∃ k : Fin m2, q2 k = w := fun j w hjw hwz => by
        obtain ⟨y, rfl⟩ := hP_surj_nez w hwz
        by_cases hys : y = s
        · left; rw [hys]
        · right
          have hy_gt : s.1 < y.1 := by
            by_contra hle
            have hlt : y.1 < s.1 := by
              have hne : y.1 ≠ s.1 := fun h => hys (Fin.ext h)
              omega
            have hj_nS : (⟨8 - j.1, by omega⟩ : Fin 9) ∉ S := fun hm => by
              rw [hs_eq, Finset.mem_singleton] at hm; have := congrArg Fin.val hm; simp at this; omega
            have hy_nS : y ∉ S := fun hm => by
              rw [hs_eq, Finset.mem_singleton] at hm; exact hys hm
            have hce := hcol_adj ⟨8 - j.1, by omega⟩ y hj_nS hy_nS hjw
            have hj_lt : j.1 < 8 - s.1 := j.2
            exact hcol_08 ((hcol_lt y hlt).symm.trans (hce.symm.trans (hcol_gt ⟨8 - j.1, by omega⟩ (by dsimp; omega))))
          exact ⟨⟨8 - y.1, by omega⟩, by dsimp [q2]; congr 1; exact Fin.ext (by simp; omega)⟩
      let iR2 : Fin m2 := ⟨8 - iR.1, by omega⟩
      have hq2_R : q2 iR2 = b' := by
        dsimp [q2, iR2]; convert hiR_eq using 2; exact Fin.ext (by simp; omega)
      have hdeg_q2_b : (Finset.univ.filter (fun w : V =>
          (w = P s ∨ ∃ k : Fin m2, q2 k = w) ∧ G.Adj (q2 iR2) w)).card = 2 := by
        have hfil : (Finset.univ.filter (fun w : V =>
            (w = P s ∨ ∃ k : Fin m2, q2 k = w) ∧ G.Adj (q2 iR2) w)) =
            (G.neighborFinset b').erase z := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, G.mem_neighborFinset]
          rw [hq2_R]
          constructor
          · rintro ⟨hw_mem, hbw⟩
            exact ⟨fun hwz => by
              rcases hw_mem with hw | ⟨k, hkw⟩
              · exact hPnez s (hw.symm.trans hwz)
              · exact hPnez ⟨8 - k.1, by omega⟩ (hkw.trans hwz), hbw⟩
          · rintro ⟨hwz, hbw⟩
            exact ⟨hq2_nbr_sub iR2 w (hq2_R.symm ▸ hbw) hwz, hbw⟩
        rw [hfil, Finset.card_erase_of_mem ((G.mem_neighborFinset b' z).mpr hzb'.symm),
          G.card_neighborFinset_eq_degree, hdb']
      have hdeg_q2_rest : ∀ j : Fin m2, j ≠ iR2 →
          3 ≤ (Finset.univ.filter (fun w : V =>
            (w = P s ∨ ∃ k : Fin m2, q2 k = w) ∧ G.Adj (q2 j) w)).card := fun j hj => by
        have hj_ne_L : (⟨8 - j.1, by omega⟩ : Fin 9) ≠ iL := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        have hj_ne_R : (⟨8 - j.1, by omega⟩ : Fin 9) ≠ iR := fun h => by
          apply hj; apply Fin.ext
          have := congrArg Fin.val h; simp at this; dsimp [iR2]; omega
        have hj_nz : ¬ G.Adj (q2 j) z := hnotz' ⟨8 - j.1, by omega⟩ hj_ne_L hj_ne_R
        have hfil : (Finset.univ.filter (fun w : V =>
            (w = P s ∨ ∃ k : Fin m2, q2 k = w) ∧ G.Adj (q2 j) w)) = G.neighborFinset (q2 j) := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, G.mem_neighborFinset]
          constructor
          · exact fun h => h.2
          · intro hjw
            have hwz : w ≠ z := fun h => hj_nz (h ▸ hjw)
            exact ⟨hq2_nbr_sub j w hjw hwz, hjw⟩
        rw [hfil, G.card_neighborFinset_eq_degree]
        exact hrest (q2 j) (hPnez ⟨8 - j.1, by omega⟩)
      have h2_q2 : m2 = 5 → ∀ v : Fin m2, v ≠ iR2 →
          ∀ T : Finset (Fin m2), T.Nonempty → v ∉ T → iR2 ∉ T →
          ∃ x ∈ T, G.Adj (q2 x) (P s) ∨ ∃ y : Fin m2, y ≠ v ∧ y ∉ T ∧ G.Adj (q2 x) (q2 y) := by
        intro hm5 v hv T hTne hvT hiRT
        by_contra hno
        push Not at hno
        obtain ⟨x0, hx0T⟩ := hTne
        have hx0_er : q2 x0 ∈ Finset.univ.erase (q2 v) := Finset.mem_erase.mpr ⟨fun h => by
          exact hvT ((hq2_inj h) ▸ hx0T), Finset.mem_univ _⟩
        have hz_er : z ∈ Finset.univ.erase (q2 v) := Finset.mem_erase.mpr ⟨(hPnez _).symm, Finset.mem_univ _⟩
        obtain ⟨wp, hwp⟩ := (h2.2 (q2 v)).2 (q2 x0) hx0_er z hz_er
        have hstay : ∀ {u w : V} (r : G.Walk u w), (∀ t ∈ r.support, t ≠ q2 v) →
            (∃ x ∈ T, q2 x = u) → (∃ y ∈ T, q2 y = w) := by
          intro u w r hr hu
          induction r with
          | nil => exact hu
          | @cons u u' w huu' rest ih =>
            apply ih (fun t ht => hr t (by simp [ht]))
            obtain ⟨x, hxT, rfl⟩ := hu
            have hu'_nev : u' ≠ q2 v := hr u' (by simp)
            have hx_neL : (⟨8 - x.1, by omega⟩ : Fin 9) ≠ iL := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            have hx_neR : (⟨8 - x.1, by omega⟩ : Fin 9) ≠ iR := fun h => by
              apply hiRT; convert hxT; apply Fin.ext
              have := congrArg Fin.val h; simp at this; dsimp [iR2]; omega
            have hu'_nez : u' ≠ z := fun h => hnotz' ⟨8 - x.1, by omega⟩ hx_neL hx_neR (h ▸ huu')
            rcases hq2_nbr_sub x u' huu' hu'_nez with rfl | ⟨y, rfl⟩
            · exact absurd huu' (hno x hxT).1
            · have hy_nev : y ≠ v := fun h => hu'_nev (congrArg q2 h)
              by_cases hyT : y ∈ T
              · exact ⟨y, hyT, rfl⟩
              · exact absurd huu' ((hno x hxT).2 y hy_nev hyT)
        obtain ⟨y, _, hyz⟩ := hstay wp (fun t ht => (Finset.mem_erase.mp (hwp t ht)).1) ⟨x0, hx0T, rfl⟩
        exact hPnez _ hyz
      obtain ⟨p2, hp2_inj, hp2_im, hp2_0, hp2_s, hp2_adj⟩ :=
        k1Path_to_walk (by omega) (by omega) hm2_cases q2 hq2_inj hq2_adj (P s) hq2_nes hq2_ms
          iR2 hdeg_q2_b hdeg_q2_rest h2_q2
      have hp1_nez : ∀ i, p1 i ≠ z := fun i => by obtain ⟨j, hj⟩ := hp1_im i; rw [hj]; exact hPnez _
      have hp2_nez : ∀ i, p2 i ≠ z := fun i => by obtain ⟨j, hj⟩ := hp2_im i; rw [hj]; exact hPnez _
      have hp1_nes : ∀ i, p1 i ≠ P s := fun i => by obtain ⟨j, hj⟩ := hp1_im i; rw [hj]; exact hq1_nes j
      have hp2_nes : ∀ i, p2 i ≠ P s := fun i => by obtain ⟨j, hj⟩ := hp2_im i; rw [hj]; exact hq2_nes j
      have hdisj12 : ∀ i j, p1 i ≠ p2 j := fun i j h => by
        obtain ⟨j1, hj1⟩ := hp1_im i
        obtain ⟨j2, hj2⟩ := hp2_im j
        have := congrArg Fin.val (hPinj (hj1.symm.trans (h.trans hj2)))
        simp at this; omega
      exact k1_splice_traceable hcard hza' hzb' (by omega) hs_ge3 (by omega)
        p1 hp1_inj hp1_nez hp1_nes (hp1_0.trans hiL_eq) hp1_adj
        p2 hp2_inj hp2_nez hp2_nes (hp2_0.trans hq2_R) hp2_s hp2_adj
        hdisj12 (hPnez s)
    rcases hopp with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
    · exact hsolve_k1 a b ia jb hza hzb hNab hab hda hdb hia_eq hjb_eq h1 h2'
    · have hNba : G.neighborFinset z = {b, a} := by rw [hNab]; ext; simp [or_comm]
      exact hsolve_k1 b a jb ia hzb hza hNba hab.symm hdb hda hjb_eq hia_eq h1 h2'
  · -- `2 ≤ S.card ≤ 4`
    have hS2 : 2 ≤ S.card := by omega
    have hSab : ¬ (ia ∈ S ∧ jb ∈ S) := by
      rintro ⟨hiaS, hjbS⟩
      let SJ : Finset (Option V) := insert none (S.image fun i => some (P i))
      have hnone_not : (none : Option V) ∉ S.image (fun i => some (P i)) := by
        simp
      have hSJ_card : SJ.card = S.card + 1 := by
        rw [Finset.card_insert_of_notMem hnone_not, Finset.card_image_of_injective _ (fun i1 i2 h =>
          hPinj (Option.some.inj h))]
      let fJ : {w : Option V // w ∉ SJ} → Fin (SJ.card + 1) := fun w =>
        if hz : w.1 = some z then ⟨SH.card + 1, by omega⟩
        else if hn : w.1 = none then absurd (hn ▸ Finset.mem_insert_self none _) w.2
        else
          let v := Option.get w.1 (Option.isSome_iff_ne_none.mpr hn)
          have hwv : w.1 = some v := (Option.some_get _).symm
          have hvz : v ≠ z := fun h => hz (by rw [hwv, h])
          have hv_nSH : (⟨v, hvz⟩ : {x : V | x ≠ z}) ∉ SH := fun hSH => w.2 (by
            obtain ⟨i, hi⟩ := hP_surj_nez v hvz
            have hsub : (⟨P i, hPnez i⟩ : {x : V | x ≠ z}) = ⟨v, hvz⟩ := Subtype.ext hi
            have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub ▸ hSH⟩
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hiS, by rw [hwv, hi]⟩))
          ⟨(f ⟨⟨v, hvz⟩, hv_nSH⟩).1, by omega⟩
      have hfJ_some : ∀ (w : {w : Option V // w ∉ SJ}) (x : V) (hx : w.1 = some x) (hxz : x ≠ z)
          (hx_nSH : (⟨x, hxz⟩ : {y : V | y ≠ z}) ∉ SH),
          (fJ w).1 = (f ⟨⟨x, hxz⟩, hx_nSH⟩).1 := fun w x hx hxz hx_nSH => by
        rcases w with ⟨w1, hw2⟩
        dsimp at hx; subst hx
        have hnz : (some x : Option V) ≠ some z := fun h => hxz (Option.some.inj h)
        have hnn : (some x : Option V) ≠ none := Option.some_ne_none x
        dsimp only [fJ]
        rw [dif_neg hnz, dif_neg hnn]
        rfl
      have hfJ_surj : Function.Surjective fJ := by
        intro c
        by_cases hc_top : c.1 = SH.card + 1
        · have hz_nSJ : (some z : Option V) ∉ SJ := by
            simp only [SJ, Finset.mem_insert, Finset.mem_image, reduceCtorEq, false_or]
            rintro ⟨i, _, hi⟩; exact hPnez i (Option.some.inj hi)
          refine ⟨⟨some z, hz_nSJ⟩, Fin.ext ?_⟩
          simp [fJ, hc_top]
        · have hclt : c.1 < SH.card + 1 := by omega
          obtain ⟨wH, hwH⟩ := hf_surj ⟨c.1, hclt⟩
          have hw_nSJ : (some wH.1.1 : Option V) ∉ SJ := by
            simp only [SJ, Finset.mem_insert, Finset.mem_image, reduceCtorEq, false_or]
            rintro ⟨i, hiS, hi⟩
            have hweq : (⟨P i, hPnez i⟩ : {x : V | x ≠ z}) = wH.1 := Subtype.ext (Option.some.inj hi)
            exact wH.2 (hweq ▸ (Finset.mem_filter.mp hiS).2)
          refine ⟨⟨some wH.1.1, hw_nSJ⟩, Fin.ext ?_⟩
          rw [hfJ_some ⟨some wH.1.1, hw_nSJ⟩ wH.1.1 rfl wH.1.2 wH.2]
          exact congrArg Fin.val hwH
      obtain ⟨u, v, huv, hne⟩ := htoughJ SJ (Finset.insert_nonempty _ _) fJ hfJ_surj
      have hnone_mem : (none : Option V) ∈ SJ := Finset.mem_insert_self _ _
      cases hu1 : u.1 with
      | none => exact absurd (hu1 ▸ hnone_mem) u.2
      | some u' =>
        cases hv1 : v.1 with
        | none => exact absurd (hv1 ▸ hnone_mem) v.2
        | some v' =>
          have hadjG : G.Adj u' v' := by
            have := huv; rw [hu1, hv1] at this; exact this
          by_cases huz : u' = z
          · have hv'_ab : v' = a ∨ v' = b := by
              have := (G.mem_neighborFinset z v').mpr (huz ▸ hadjG)
              rw [hNab, Finset.mem_insert, Finset.mem_singleton] at this; exact this
            apply v.2; rw [hv1]
            rcases hv'_ab with h1 | h1
            · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨ia, hiaS, by rw [hia_eq, h1]⟩)
            · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨jb, hjbS, by rw [hjb_eq, h1]⟩)
          · by_cases hvz : v' = z
            · have hu'_ab : u' = a ∨ u' = b := by
                have := (G.mem_neighborFinset z u').mpr (hvz ▸ hadjG.symm)
                rw [hNab, Finset.mem_insert, Finset.mem_singleton] at this; exact this
              apply u.2; rw [hu1]
              rcases hu'_ab with h1 | h1
              · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨ia, hiaS, by rw [hia_eq, h1]⟩)
              · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨jb, hjbS, by rw [hjb_eq, h1]⟩)
            · have hu'_nSH : (⟨u', huz⟩ : {x : V | x ≠ z}) ∉ SH := fun hSH => u.2 (by
                obtain ⟨i, hi⟩ := hP_surj_nez u' huz
                have hsub : (⟨P i, hPnez i⟩ : {x : V | x ≠ z}) = ⟨u', huz⟩ := Subtype.ext hi
                have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub ▸ hSH⟩
                exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hiS, by rw [hu1, hi]⟩))
              have hv'_nSH : (⟨v', hvz⟩ : {x : V | x ≠ z}) ∉ SH := fun hSH => v.2 (by
                obtain ⟨i, hi⟩ := hP_surj_nez v' hvz
                have hsub : (⟨P i, hPnez i⟩ : {x : V | x ≠ z}) = ⟨v', hvz⟩ := Subtype.ext hi
                have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub ▸ hSH⟩
                exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hiS, by rw [hv1, hi]⟩))
              apply hne; apply Fin.ext
              rw [hfJ_some u u' hu1 huz hu'_nSH, hfJ_some v v' hv1 hvz hv'_nSH]
              exact congrArg Fin.val (hf_const ⟨⟨u', huz⟩, hu'_nSH⟩ ⟨⟨v', hvz⟩, hv'_nSH⟩ hadjG)
    by_cases hij_lt : ia.1 < jb.1
    · by_cases hadj1 : jb.1 = ia.1 + 1
      · have hab' : G.Adj a b := by
          rw [← hia_eq, ← hjb_eq]
          have h := hPadj ⟨ia.1, by omega⟩
          have h1 : (⟨ia.1, by omega⟩ : Fin 8).castSucc = ia := Fin.ext rfl
          have h2 : (⟨ia.1, by omega⟩ : Fin 8).succ = jb := Fin.ext (by simp; omega)
          rw [h1, h2] at h; exact h
        exact n10_deg3_adj_ab_traceable hcard hza hzb hab' (le_of_eq hda) P hPinj hPnez hPadj
      · exact k234_traceable hcard hza hzb hNab (le_of_eq hda) (le_of_eq hdb) hrest P hPinj hPnez hPadj
          ia jb hia_eq hjb_eq (by omega) (by omega) (by omega) (by omega) (by omega)
          S hS2 hS_le4 h0S h8S hSno_adj hSab hsep
    · have hj_lt : jb.1 < ia.1 := by
        have : ia.1 ≠ jb.1 := fun h => hia_ne_jb (Fin.ext h)
        omega
      by_cases hadj1 : ia.1 = jb.1 + 1
      · have hba' : G.Adj b a := by
          rw [← hia_eq, ← hjb_eq]
          have h := hPadj ⟨jb.1, by omega⟩
          have h1 : (⟨jb.1, by omega⟩ : Fin 8).castSucc = jb := Fin.ext rfl
          have h2 : (⟨jb.1, by omega⟩ : Fin 8).succ = ia := Fin.ext (by simp; omega)
          rw [h1, h2] at h; exact h
        exact n10_deg3_adj_ab_traceable hcard hzb hza hba' (le_of_eq hdb) P hPinj hPnez hPadj
      · have hNba : G.neighborFinset z = {b, a} := by rw [hNab]; ext; simp [or_comm]
        exact k234_traceable hcard hzb hza hNba (le_of_eq hdb) (le_of_eq hda) hrest P hPinj hPnez hPadj
          jb ia hjb_eq hia_eq (by omega) (by omega) (by omega) (by omega) (by omega)
          S hS2 hS_le4 h0S h8S hSno_adj (fun h => hSab ⟨h.2, h.1⟩) hsep

/-- **Complete `n = 10` Miss-Z Socket** (0 sorry, 0 custom axioms, no `native_decide`):
combines `missZ_cds_n10_of_deg4_ls` (`deg a ≥ 4 ∨ deg b ≥ 4`), `n10_deg3_adj_ab_traceable`
(`deg a = deg b = 3 ∧ a ~ b`), `missZ_cds_n10_of_oneTough_not_ab` (`a ≁ b ∧ IsOneTough (G - z)`),
`n10_deg3_t2_contra` (`t ≥ 2` impossible), and `n10_deg3_t1_not_oneTough_traceable` (`t = 1`). -/
theorem missZ_socket_n10 {G : SimpleGraph V} [DecidableRel G.Adj] {z : V}
    (hcard : Fintype.card V = 10)
    (h2 : IsTwoConnected G)
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3)
    (hLs : Ls G < 6)
    (htoughJ : IsOneTough (JoinK1 G)) :
    MissZSocket G z := by
  classical
  intro htr hntr
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdz2 : 2 ≤ G.degree z := by
    by_contra hlt
    have hle1 : G.degree z ≤ 1 := by omega
    by_cases h0 : G.degree z = 0
    · obtain ⟨w, hwz⟩ := exists_ne z
      obtain ⟨p⟩ := h2.1 z w
      cases p with
      | nil => exact hwz rfl
      | @cons _ u _ hzu _ =>
        have hpos : 0 < G.degree z := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset z u).mpr hzu⟩
        omega
    · have h1 : G.degree z = 1 := by omega
      rw [← G.card_neighborFinset_eq_degree] at h1
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
      have hzu : G.Adj z u := (G.mem_neighborFinset z u).mp (hu ▸ Finset.mem_singleton_self u)
      obtain ⟨w, hwz, hwu⟩ : ∃ w : V, w ≠ z ∧ w ≠ u := by
        by_contra hall; push Not at hall
        have hsub : (Finset.univ : Finset V) ⊆ {z, u} := fun x _ => by
          by_cases hxz : x = z
          · exact hxz ▸ Finset.mem_insert_self z {u}
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hall x hxz))
        have hc := (Finset.card_le_card hsub).trans Finset.card_le_two
        rw [Finset.card_univ, hcard] at hc; omega
      obtain ⟨p, hp⟩ := (h2.2 u).2 z (Finset.mem_erase.mpr ⟨hzu.ne, Finset.mem_univ _⟩)
        w (Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ _⟩)
      cases p with
      | nil => exact hwz rfl
      | @cons _ x _ hzx rest =>
        have hxu : x = u := Finset.mem_singleton.mp (hu ▸ (G.mem_neighborFinset z x).mpr hzx)
        exact (Finset.mem_erase.mp (hp x (List.mem_cons_of_mem z (SimpleGraph.Walk.start_mem_support rest)))).1 hxu
  have hdz_eq : G.degree z = 2 := by omega
  rw [← G.card_neighborFinset_eq_degree] at hdz_eq
  obtain ⟨a, b, hab, hNab⟩ := Finset.card_eq_two.mp hdz_eq
  have hza : G.Adj z a := (G.mem_neighborFinset z a).mp (hNab ▸ Finset.mem_insert_self _ _)
  have hzb : G.Adj z b := (G.mem_neighborFinset z b).mp (hNab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  by_cases hdeg4 : 4 ≤ G.degree a ∨ 4 ≤ G.degree b
  · exact missZ_cds_n10_of_deg4_ls hcard h2.1 h2.2 hza hzb hNab hab hrest hdz hLs hntr hdeg4
  · push Not at hdeg4
    have hda : G.degree a = 3 := by have := hrest a hza.ne.symm; omega
    have hdb : G.degree b = 3 := by have := hrest b hzb.ne.symm; omega
    obtain ⟨P, hPinj, hPnez, hPadj⟩ := hamPath9_of_traceable_delZ hcard htr
    by_cases hab_adj : G.Adj a b
    · exact (hntr (n10_deg3_adj_ab_traceable hcard hza hzb hab_adj (le_of_eq hda) P hPinj hPnez hPadj)).elim
    · by_cases htoughH : IsOneTough (G.induce {v : V | v ≠ z})
      · exact missZ_cds_n10_of_oneTough_not_ab hcard h2 hza hzb hNab hab hab_adj hrest htoughH hntr
      · have ht1 := n10_deg3_t2_contra hcard h2.2 hza hzb hNab hab hrest hda hdb htoughJ
        exact (hntr (n10_deg3_t1_not_oneTough_traceable hcard h2 hza hzb hNab hab hab_adj
          hrest hda hdb htoughJ ht1 htoughH P hPinj hPnez hPadj)).elim

end WOWII190
