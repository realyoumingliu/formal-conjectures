import WOWII190.DelZ_Window
import WOWII190.HoaClosure

/-!
# `TheoremC_SmallN_OneTough.lean` — Universal small-`n` `IsOneTough (G - z)` closures (0 sorry)
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem not_exists_oneTough_indep_tight {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (htough : IsOneTough H)
    (I : Finset W) (hI_indep : ∀ x ∈ I, ∀ y ∈ I, ¬ H.Adj x y)
    (hN_ne : (Finset.univ.filter (fun z : W => ∃ x ∈ I, H.Adj x z)).Nonempty)
    (hbad : (Finset.univ.filter (fun z : W => ∃ x ∈ I, H.Adj x z)).card < I.card ∨
      ((Finset.univ.filter (fun z : W => ∃ x ∈ I, H.Adj x z)).card ≤ I.card ∧
        (Finset.univ.filter (fun z : W => ∃ x ∈ I, H.Adj x z)).card + I.card < Fintype.card W)) :
    False := by
  set N : Finset W := Finset.univ.filter (fun z : W => ∃ x ∈ I, H.Adj x z)
  have hI_disj_N : Disjoint I N := Finset.disjoint_left.mpr fun x hxI hxN => by
    obtain ⟨y, hyI, hyx⟩ := (Finset.mem_filter.mp hxN).2; exact hI_indep y hyI x hxI hyx
  rcases hbad with hlt | ⟨hle, hsum_lt⟩
  · obtain ⟨I₀, hI₀_sub, hI₀_card⟩ := Finset.exists_subset_card_eq (show N.card + 1 ≤ I.card by omega)
    have hI₀_not_N : ∀ x ∈ I₀, x ∉ N := fun x hx => Finset.disjoint_left.mp hI_disj_N (hI₀_sub hx)
    let e : I₀ ≃ Fin (N.card + 1) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hI₀_card])
    let f : {w : W // w ∉ N} → Fin (N.card + 1) := fun w =>
      if h : w.1 ∈ I₀ then e ⟨w.1, h⟩ else ⟨0, Nat.succ_pos _⟩
    have hf_surj : Function.Surjective f := fun k => by
      let x := e.symm k; refine ⟨⟨x.1, hI₀_not_N x.1 x.2⟩, ?_⟩
      dsimp only [f]; rw [dif_pos x.2]; exact e.apply_symm_apply k
    obtain ⟨u, v, huv, hfne⟩ := htough N hN_ne f hf_surj
    by_cases hu : u.1 ∈ I₀
    · exact v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v.1, u.1, hI₀_sub hu, huv⟩)
    · by_cases hv : v.1 ∈ I₀
      · exact u.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, v.1, hI₀_sub hv, huv.symm⟩)
      · exact hfne (by dsimp only [f]; rw [dif_neg hu, dif_neg hv])
  · obtain ⟨I₀, hI₀_sub, hI₀_card⟩ := Finset.exists_subset_card_eq hle
    have hI₀_not_N : ∀ x ∈ I₀, x ∉ N := fun x hx => Finset.disjoint_left.mp hI_disj_N (hI₀_sub hx)
    have hdisj0 : Disjoint I₀ N := Disjoint.mono_left hI₀_sub hI_disj_N
    have hex_out : ∃ w₀ : W, w₀ ∉ I₀ ∪ N := by
      by_contra hall; push Not at hall
      have hun : I₀ ∪ N = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      have hc := congrArg Finset.card hun
      rw [Finset.card_union_of_disjoint hdisj0, Finset.card_univ] at hc; omega
    obtain ⟨w₀, hw₀⟩ := hex_out
    have hw₀_not_I₀ : w₀ ∉ I₀ := fun h => hw₀ (Finset.mem_union_left _ h)
    have hw₀_not_N : w₀ ∉ N := fun h => hw₀ (Finset.mem_union_right _ h)
    let e : I₀ ≃ Fin N.card := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hI₀_card])
    let f : {w : W // w ∉ N} → Fin (N.card + 1) := fun w =>
      if h : w.1 ∈ I₀ then (e ⟨w.1, h⟩).castSucc else Fin.last N.card
    have hf_surj : Function.Surjective f := fun k => by
      by_cases hk : k.1 < N.card
      · let x := e.symm ⟨k.1, hk⟩; refine ⟨⟨x.1, hI₀_not_N x.1 x.2⟩, ?_⟩
        dsimp only [f]; rw [dif_pos x.2, e.apply_symm_apply]; exact Fin.ext rfl
      · refine ⟨⟨w₀, hw₀_not_N⟩, ?_⟩
        dsimp only [f]; rw [dif_neg hw₀_not_I₀]; exact Fin.ext (by simp [Fin.last]; omega)
    obtain ⟨u, v, huv, hfne⟩ := htough N hN_ne f hf_surj
    by_cases hu : u.1 ∈ I₀
    · exact v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v.1, u.1, hI₀_sub hu, huv⟩)
    · by_cases hv : v.1 ∈ I₀
      · exact u.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, v.1, hI₀_sub hv, huv.symm⟩)
      · exact hfne (by dsimp only [f]; rw [dif_neg hu, dif_neg hv])

theorem isOneTough_joinK1_of_delZ (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (htough : IsOneTough (G.induce {v : V | v ≠ z})) :
    IsOneTough (JoinK1 G) := by
  by_contra hnot
  obtain ⟨S, hSne, f, hsurj, hconst⟩ := exists_cut_of_not_oneTough_joinK1 G hConn hnot
  by_cases hzS : z ∈ S
  · let S' : Finset {v : V | v ≠ z} := Finset.univ.filter (fun v : {v : V | v ≠ z} => v.1 ∈ S)
    have hS'card : S'.card = S.card - 1 := by
      have hinj : Function.Injective (Subtype.val : {v : V | v ≠ z} → V) := Subtype.val_injective
      have himg : S'.image Subtype.val = S.erase z := by
        ext x; simp only [S', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        exact ⟨fun ⟨a, ha, hx⟩ => hx ▸ ⟨a.2, ha⟩, fun ⟨hxz, hxS⟩ => ⟨⟨x, hxz⟩, hxS, rfl⟩⟩
      rw [← Finset.card_image_of_injective S' hinj, himg, Finset.card_erase_of_mem hzS]
    have hmem_S' : ∀ v : {v : V | v ≠ z}, v ∈ S' ↔ v.1 ∈ S := fun v => by simp [S']
    by_cases hS'ne : S'.Nonempty
    · let g : {v : {v : V | v ≠ z} // v ∉ S'} → Fin (S'.card + 1) := fun v =>
        let k := f ⟨v.1.1, fun h => v.2 ((hmem_S' v.1).mpr h)⟩
        if h : k.1 < S'.card + 1 then ⟨k.1, h⟩ else ⟨0, Nat.succ_pos _⟩
      have hg_surj : Function.Surjective g := fun i => by
        obtain ⟨⟨w, hwS⟩, hfw⟩ := hsurj ⟨i.1, by omega⟩
        have hwz : w ≠ z := fun h => hwS (h ▸ hzS)
        refine ⟨⟨⟨w, hwz⟩, fun h => hwS ((hmem_S' ⟨w, hwz⟩).mp h)⟩, ?_⟩
        dsimp only [g]; rw [hfw]; simp [i.2]
      obtain ⟨u, v, huv, hgne⟩ := htough S' hS'ne g hg_surj
      exact hgne (by dsimp only [g]; rw [hconst ⟨u.1.1, fun h => u.2 ((hmem_S' u.1).mpr h)⟩
        ⟨v.1.1, fun h => v.2 ((hmem_S' v.1).mpr h)⟩ huv])
    · have hS1 : S.card = 1 := by
        have h0 : S'.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hS'ne)
        have hpos : 0 < S.card := Finset.card_pos.mpr hSne; omega
      obtain ⟨⟨w0, hw0⟩, hfw0⟩ := hsurj ⟨0, by omega⟩
      obtain ⟨⟨w1, hw1⟩, hfw1⟩ := hsurj ⟨1, by omega⟩
      obtain ⟨⟨w2, hw2⟩, hfw2⟩ := hsurj ⟨2, by omega⟩
      have hw0z : w0 ≠ z := fun h => hw0 (h ▸ hzS)
      have hw1z : w1 ≠ z := fun h => hw1 (h ▸ hzS)
      have hw2z : w2 ≠ z := fun h => hw2 (h ▸ hzS)
      let T0 : Finset {v : V | v ≠ z} := {⟨w0, hw0z⟩}
      have hsub_z : ∀ x : {v : V | v ≠ z}, x.1 ∉ S := fun x h => by
        obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hS1
        have : z = y := Finset.mem_singleton.mp hzS; subst this; exact x.2 (Finset.mem_singleton.mp h)
      have hw2T0 : (⟨w2, hw2z⟩ : {v : V | v ≠ z}) ∉ T0 := fun hm => by
        have heq : w2 = w0 := congrArg Subtype.val (Finset.mem_singleton.mp hm)
        have h := congrArg Fin.val (hfw2.symm.trans ((congrArg f (Subtype.ext heq)).trans hfw0))
        simp at h
      have hw1T0 : (⟨w1, hw1z⟩ : {v : V | v ≠ z}) ∉ T0 := fun hm => by
        have heq : w1 = w0 := congrArg Subtype.val (Finset.mem_singleton.mp hm)
        have h := congrArg Fin.val (hfw1.symm.trans ((congrArg f (Subtype.ext heq)).trans hfw0))
        simp at h
      have hT0c : T0.card = 1 := Finset.card_singleton _
      let g : {v : {v : V | v ≠ z} // v ∉ T0} → Fin (T0.card + 1) := fun v =>
        if f ⟨v.1.1, hsub_z v.1⟩ = f ⟨w1, hw1⟩ then ⟨0, by omega⟩ else ⟨1, by omega⟩
      have hg_surj : Function.Surjective g := fun i => by
        have hi : i.1 = 0 ∨ i.1 = 1 := by have := i.2; omega
        rcases hi with h0 | h1
        · refine ⟨⟨⟨w1, hw1z⟩, hw1T0⟩, ?_⟩; dsimp only [g]; rw [if_pos rfl]; exact Fin.ext (by simp [h0])
        · refine ⟨⟨⟨w2, hw2z⟩, hw2T0⟩, ?_⟩
          have hne : f ⟨w2, hsub_z ⟨w2, hw2z⟩⟩ ≠ f ⟨w1, hw1⟩ := fun h => by
            have hv := congrArg Fin.val (hfw2.symm.trans (h.trans hfw1)); simp at hv
          dsimp only [g]; rw [if_neg hne]; exact Fin.ext (by simp [h1])
      obtain ⟨u, v, huv, hgne⟩ := htough T0 ⟨⟨w0, hw0z⟩, Finset.mem_singleton_self _⟩ g hg_surj
      exact hgne (by dsimp only [g]; rw [hconst ⟨u.1.1, hsub_z u.1⟩ ⟨v.1.1, hsub_z v.1⟩ huv])
  · let S' : Finset {v : V | v ≠ z} := Finset.univ.filter (fun v : {v : V | v ≠ z} => v.1 ∈ S)
    have hS'card : S'.card = S.card := by
      have hinj : Function.Injective (Subtype.val : {v : V | v ≠ z} → V) := Subtype.val_injective
      have himg : S'.image Subtype.val = S := by
        ext x; simp only [S', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, ha, hx⟩ => hx ▸ ha, fun hxS => ⟨⟨x, fun h => hzS (h ▸ hxS)⟩, hxS, rfl⟩⟩
      rw [← Finset.card_image_of_injective S' hinj, himg]
    have hS'ne : S'.Nonempty := Finset.card_pos.mp (by have := Finset.card_pos.mpr hSne; omega)
    have hmem_S' : ∀ v : {v : V | v ≠ z}, v ∈ S' ↔ v.1 ∈ S := fun v => by simp [S']
    let kz := f ⟨z, hzS⟩
    let drop : Fin (S.card + 2) → Fin (S'.card + 1) := fun k =>
      if h : k.1 < kz.1 then ⟨k.1, by have := kz.2; omega⟩
      else if h2 : k.1 = kz.1 then ⟨0, Nat.succ_pos _⟩
      else ⟨k.1 - 1, by have := k.2; omega⟩
    let g : {v : {v : V | v ≠ z} // v ∉ S'} → Fin (S'.card + 1) := fun v =>
      drop (f ⟨v.1.1, fun h => v.2 ((hmem_S' v.1).mpr h)⟩)
    have hg_surj : Function.Surjective g := fun i => by
      by_cases hi : i.1 < kz.1
      · obtain ⟨⟨w, hwS⟩, hfw⟩ := hsurj ⟨i.1, by have := kz.2; omega⟩
        have hwz : w ≠ z := fun h => by
          subst h; have : kz.1 = i.1 := by simpa [kz] using congrArg Fin.val hfw
          omega
        refine ⟨⟨⟨w, hwz⟩, fun h => hwS ((hmem_S' ⟨w, hwz⟩).mp h)⟩, ?_⟩
        dsimp only [g, drop]; rw [hfw]; simp [hi]
      · obtain ⟨⟨w, hwS⟩, hfw⟩ := hsurj ⟨i.1 + 1, by have := i.2; omega⟩
        have hwz : w ≠ z := fun h => by
          subst h; have : kz.1 = i.1 + 1 := by simpa [kz] using congrArg Fin.val hfw
          omega
        refine ⟨⟨⟨w, hwz⟩, fun h => hwS ((hmem_S' ⟨w, hwz⟩).mp h)⟩, ?_⟩
        dsimp only [g, drop]; rw [hfw]
        rw [dif_neg (show ¬ (i.1 + 1 < kz.1) by omega), dif_neg (show ¬ (i.1 + 1 = kz.1) by omega)]
        exact Fin.ext (by simp)
    obtain ⟨u, v, huv, hgne⟩ := htough S' hS'ne g hg_surj
    exact hgne (by dsimp only [g]; rw [hconst ⟨u.1.1, fun h => u.2 ((hmem_S' u.1).mpr h)⟩
      ⟨v.1.1, fun h => v.2 ((hmem_S' v.1).mpr h)⟩ huv])

theorem delZ_traceable_of_oneTough_le_2s3 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ : ℕ} (hs : 3 ≤ s) (hΔ1 : 1 ≤ Δ) (hΔ3 : Δ ≤ 3) (hΔ_le : Δ ≤ s - 2)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v) (hn : Fintype.card V = 2 * s + Δ)
    (htough : IsOneTough (G.induce {v : V | v ≠ z})) : IsTraceable G := by
  by_contra hnotT
  let G' := G.induce {v : V | v ≠ z}
  have hcardV' : Fintype.card ({v : V | v ≠ z} : Set V) = 2 * s + Δ - 1 := by
    rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]; omega
  haveI : Nonempty ({v : V | v ≠ z} : Set V) := Fintype.card_pos_iff.mp (by omega)
  have hminG' : ∀ v : ({v : V | v ≠ z} : Set V), s - 1 ≤ G'.degree v := delZ_degree_ge G z hrest
  obtain ⟨ℓ, C₀, hmax⟩ := exists_max_cycleVec G' (exists_cycle_of_minDeg_ge2 G' (fun v => by have := hminG' v; omega))
  have hℓ_le : ℓ ≤ Fintype.card ({v : V | v ≠ z} : Set V) := by
    have hc := Finset.card_le_card (Finset.subset_univ C₀.verts); rwa [C₀.card_verts, Finset.card_univ] at hc
  have hℓ_lt : ℓ < Fintype.card ({v : V | v ≠ z} : Set V) := by
    by_contra hge
    have hℓ_eq : ℓ = Fintype.card ({v : V | v ≠ z} : Set V) := by omega
    exact hnotT (isTraceable_of_hamCycle_delZ G hConn z (hℓ_eq ▸ C₀))
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : ({v : V | v ≠ z} : Set V), v₀ ∉ C₀.verts := by
    by_contra hall; push Not at hall
    have hc := congrArg Finset.card (Finset.eq_univ_iff_forall.mpr hall)
    rw [C₀.card_verts, Finset.card_univ] at hc; omega
  have hσ3_ge : Fintype.card ({v : V | v ≠ z} : Set V) ≤ 3 * s - 3 := by omega
  have hsigma3 : ∀ x y w : ({v : V | v ≠ z} : Set V), x ≠ y → x ≠ w → y ≠ w →
      ¬ G'.Adj x y → ¬ G'.Adj x w → ¬ G'.Adj y w → 3 * s - 3 ≤ G'.degree x + G'.degree y + G'.degree w := by
    intro x y w _ _ _ _ _ _; have := hminG' x; have := hminG' y; have := hminG' w; omega
  have hdom_all : ∀ C : CycleVec G' ℓ, ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ G'.Adj x y := fun C x hx y hy =>
    bmsv_theorem5 G' htough (fun a b c h1 h2 h3 h4 h5 h6 => hσ3_ge.trans (hsigma3 a b c h1 h2 h3 h4 h5 h6)) C hmax x y hx hy
  obtain ⟨I, hI_indep, hI_card, hNI_card⟩ :=
    hoa_theorem1 G' htough hmax hdom_all hℓ_lt hσ3_ge hsigma3 ⟨C₀, v₀, hv₀, by have := hminG' v₀; omega⟩
  have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x₀, hx₀I⟩ := hIne
  have hN_ne : (Finset.univ.filter (fun w : ({v : V | v ≠ z} : Set V) => ∃ x ∈ I, G'.Adj x w)).Nonempty := by
    have hd : 0 < G'.degree x₀ := by have := hminG' x₀; omega
    rw [← G'.card_neighborFinset_eq_degree] at hd
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hd
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, x₀, hx₀I, (G'.mem_neighborFinset x₀ y).mp hy⟩⟩
  exact not_exists_oneTough_indep_tight G' htough I hI_indep hN_ne (Or.inl (by omega))

theorem isTraceable_of_hamCycle_delZ_addEdge [Nontrivial V] (G : SimpleGraph V) (hConn : G.Connected)
    (z a b : V) (hza : G.Adj z a) (hzb : G.Adj z b)
    (Gstar : SimpleGraph ({v : V | v ≠ z} : Set V))
    (hGstar : ∀ u v : ({v : V | v ≠ z} : Set V), Gstar.Adj u v →
      G.Adj u.1 v.1 ∨ (u.1 = a ∧ v.1 = b) ∨ (u.1 = b ∧ v.1 = a))
    (C : CycleVec Gstar (Fintype.card ({v : V | v ≠ z} : Set V))) :
    IsTraceable G := by
  set m := Fintype.card ({v : V | v ≠ z} : Set V)
  have hm_eq : m = Fintype.card V - 1 := by
    dsimp [m]
    rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
  have hm3 : 3 ≤ m := C.hm
  by_cases huses : ∃ r : Fin m, ¬ G.Adj (C.f r).1 (C.f ⟨(r.1 + 1) % m, Nat.mod_lt _ (by omega)⟩).1
  · obtain ⟨r, hr_not⟩ := huses
    have hr_ab := (hGstar _ _ (C.adj r)).resolve_left hr_not
    have hnext_adj_z : G.Adj z (C.f ⟨(r.1 + 1) % m, Nat.mod_lt _ (by omega)⟩).1 := by
      rcases hr_ab with ⟨_, hb⟩ | ⟨_, ha⟩
      · rw [hb]; exact hzb
      · rw [ha]; exact hza
    have hmod2 : ∀ i : Fin m, i.1 = (r.1 + 1) % m → (i.1 + 1) % m = r.1 → False := by
      intro i h1 h2; have hlt_r := r.2; have hlt_i := i.2
      by_cases hr1 : r.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hr1] at h1
        by_cases hi1 : i.1 + 1 < m
        · rw [Nat.mod_eq_of_lt hi1] at h2; omega
        · have : i.1 + 1 = m := by omega
          rw [this, Nat.mod_self] at h2; omega
      · have : r.1 + 1 = m := by omega
        rw [this, Nat.mod_self] at h1
        have : i.1 + 1 < m := by omega
        rw [Nat.mod_eq_of_lt this] at h2; omega
    have hother_adj : ∀ i : Fin m, i ≠ r →
        G.Adj (C.f i).1 (C.f ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩).1 := by
      intro i hi
      rcases hGstar _ _ (C.adj i) with hGadj | ⟨hia, hib⟩ | ⟨hib, hia⟩
      · exact hGadj
      · exfalso; rcases hr_ab with ⟨hra, hrb⟩ | ⟨hrb, hra⟩
        · exact hi (C.inj (Subtype.ext (hia.trans hra.symm)))
        · exact hmod2 i (congrArg Fin.val (C.inj (Subtype.ext (hia.trans hra.symm))))
            (congrArg Fin.val (C.inj (Subtype.ext (hib.trans hrb.symm))))
      · exfalso; rcases hr_ab with ⟨hra, hrb⟩ | ⟨hrb, hra⟩
        · exact hmod2 i (congrArg Fin.val (C.inj (Subtype.ext (hib.trans hrb.symm))))
            (congrArg Fin.val (C.inj (Subtype.ext (hia.trans hra.symm))))
        · exact hi (C.inj (Subtype.ext (hib.trans hrb.symm)))
    let Pfull : PathVec G m := {
      f := fun t => if h : t.1 = 0 then z
        else (C.f ⟨(r.1 + t.1) % m, Nat.mod_lt _ (by omega)⟩).1
      inj := by
        intro x y hxy; dsimp only at hxy
        by_cases hx : x.1 = 0 <;> by_cases hy : y.1 = 0
        · exact Fin.ext (by omega)
        · rw [dif_pos hx, dif_neg hy] at hxy; exact absurd hxy.symm (C.f _).2
        · rw [dif_neg hx, dif_pos hy] at hxy; exact absurd hxy (C.f _).2
        · rw [dif_neg hx, dif_neg hy] at hxy
          have hmod := congrArg Fin.val (C.inj (Subtype.ext hxy)); dsimp at hmod
          have hr_lt := r.2; have hx_lt := x.2; have hy_lt := y.2
          have hmod_val : ∀ k : ℕ, 1 ≤ k → k ≤ m → (r.1 + k) % m = if r.1 + k < m then r.1 + k else r.1 + k - m := by
            intro k hk1 hkm
            by_cases hlt : r.1 + k < m
            · rw [if_pos hlt, Nat.mod_eq_of_lt hlt]
            · rw [if_neg hlt, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod_val x.1 (by omega) (by omega), hmod_val y.1 (by omega) (by omega)] at hmod
          split_ifs at hmod <;> exact Fin.ext (by omega)
      adj := by
        intro t
        by_cases ht : t.1 = 0
        · have ht1 : ¬ (t.1 + 1 = 0) := by omega
          change G.Adj (if h : t.1 = 0 then z else _) (if h : t.1 + 1 = 0 then z else _)
          rw [dif_pos ht, dif_neg ht1]
          convert hnext_adj_z using 3; apply Fin.ext; simp [ht]
        · have ht1 : ¬ (t.1 + 1 = 0) := by omega
          change G.Adj (if h : t.1 = 0 then z else _) (if h : t.1 + 1 = 0 then z else _)
          rw [dif_neg ht, dif_neg ht1]
          let idx : Fin m := ⟨(r.1 + t.1) % m, Nat.mod_lt _ (by omega)⟩
          have hne_r : idx ≠ r := by
            intro h; have hval := congrArg Fin.val h; dsimp [idx] at hval
            have hr_lt := r.2; have ht_lt := t.2
            by_cases hlt : r.1 + t.1 < m
            · rw [Nat.mod_eq_of_lt hlt] at hval; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
          have hstep := hother_adj idx hne_r
          convert hstep using 3
          · apply Fin.ext; rfl
          · apply Fin.ext; dsimp [idx]; rw [Nat.mod_add_mod, ← Nat.add_assoc]
    }
    exact ⟨Pfull.f 0, Pfull.f (Fin.last m), PathVec.toWalkAux m Pfull.f Pfull.adj,
      Pfull.isHamiltonian_of_card_eq (by omega)⟩
  · push Not at huses
    exact isTraceable_of_hamCycle_delZ G hConn z ⟨C.hm, C.f, C.inj, fun i => huses i⟩
end WOWII190
