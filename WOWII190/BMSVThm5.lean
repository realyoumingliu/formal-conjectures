import WOWII190.BMSVThm5Case2Core
import WOWII190.HoaLemma8

namespace WOWII190

open SimpleGraph Finset Classical

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- **BMSV Theorem 5, Complete Case 2 (forward orientation `u_s`)** (L706–898) -/
theorem bmsv5_case2_u_false (H : SimpleGraph W) [DecidableRel H.Adj]
    (htough : IsOneTough H)
    {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    (hsigma3 : ∀ x y z : W, x ≠ y → x ≠ z → y ≠ z →
      ¬ H.Adj x y → ¬ H.Adj x z → ¬ H.Adj y z →
      Fintype.card W ≤ H.degree x + H.degree y + H.degree z)
    {K : Finset W} (hKne : K.Nonempty)
    (hK_out : ∀ z ∈ K, z ∉ C.verts)
    (hK_closed : ∀ x ∈ K, ∀ y, H.Adj x y → y ∉ C.verts → y ∈ K)
    {A_idx : Finset (Fin ℓ)} (hne : A_idx.Nonempty) (hA2 : 2 ≤ A_idx.card)
    (hA_def : ∀ i : Fin ℓ, i ∈ A_idx ↔ ∃ h ∈ K, H.Adj h (C.f i))
    (hA_no_consec : ∀ a ∈ A_idx, nextIdx a ∉ A_idx)
    (hA_gap2 : ∀ a ∈ A_idx, nextIdx (nextIdx a) ∉ A_idx)
    (hall2 : ∀ i ∈ A_idx, ∀ j ∈ A_idx, i ≠ j → HasKPath H C K 2 i j)
    (hcase2 : ∃ s ∈ A_idx, ∃ y : Fin ℓ,
      y ∉ A_idx ∧ segStart A_idx hne y ≠ s ∧ ReachOut H C (nextIdx s) y) : False := by
  have hℓ := C.hm
  obtain ⟨s, hs, y0, hy0_notA, hy0_seg_ne, hreach0⟩ := hcase2
  let r := segStart A_idx hne y0
  have hr : r ∈ A_idx := segStart_mem A_idx hne y0
  have hrs : r ≠ s := hy0_seg_ne
  let Yset := Finset.univ.filter (fun z : Fin ℓ =>
    z ∉ A_idx ∧ segStart A_idx hne z = r ∧ ReachOut H C (nextIdx s) z)
  have hYne : Yset.Nonempty := ⟨y0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0_notA, rfl, hreach0⟩⟩
  obtain ⟨y_r, hyr_mem, hyr_min⟩ := Finset.exists_min_image Yset (fun z => cycDist r z) hYne
  obtain ⟨hyr_notA, hyr_seg, hreach⟩ := (Finset.mem_filter.mp hyr_mem).2
  have hur := isSegVertex_nextIdx C A_idx hne hr (hA_no_consec r hr)
  have hus := isSegVertex_nextIdx C A_idx hne hs (hA_no_consec s hs)
  have hyr_ne_ur : y_r ≠ nextIdx r := fun h =>
    bmsv5_obs1_not_reachOut C hmax hK_out hK_closed hne hA_def (by omega) hs hr hrs.symm
      (hall2 s hs r hr hrs.symm) hus hur (h ▸ hreach)
  have hyr_ne_uur : y_r ≠ nextIdx (nextIdx r) := fun h =>
    bmsv5_obs2_not_reachOut C hmax hK_out hK_closed hne hA_def hA_no_consec hs hr hrs.symm
      (hall2 s hs r hr hrs.symm) hus (h ▸ hreach)
  have h_yr_bet := (segStart_iff_between A_idx hne hA2 hr).mp ⟨hyr_notA, hyr_seg⟩
  have hd_r_ur : cycDist r (nextIdx r) = 1 := by
    have := cycDist_nextIdx_right hℓ r r (nextIdx_ne_self hℓ r); rwa [cycDist_self] at this
  have hd_r_uur : cycDist r (nextIdx (nextIdx r)) = 2 := by
    have hu_ne : nextIdx (nextIdx r) ≠ r := fun h => hA_gap2 r hr (h.symm ▸ hr)
    have := cycDist_nextIdx_right hℓ r (nextIdx r) hu_ne; omega
  have h3_le_yr : 3 ≤ cycDist r y_r := by
    have hne1 : cycDist r y_r ≠ 1 := fun h => hyr_ne_ur (cycDist_eq_of_eq_mod (by omega : cycDist r y_r = cycDist r (nextIdx r)))
    have hne2 : cycDist r y_r ≠ 2 := fun h => hyr_ne_uur (cycDist_eq_of_eq_mod (by omega : cycDist r y_r = cycDist r (nextIdx (nextIdx r))))
    omega
  let Xset := Finset.univ.filter (fun x : Fin ℓ =>
    IsSegVertex H C A_idx hne r x ∧ cycDist r x < cycDist r y_r)
  have hXne : Xset.Nonempty := ⟨nextIdx r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hur, by omega⟩⟩
  obtain ⟨x_r, hxr_mem, hxr_max⟩ := Finset.exists_max_image Xset (fun x => cycDist r x) hXne
  obtain ⟨hxr, hxr_lt_yr⟩ := (Finset.mem_filter.mp hxr_mem).2
  have h_xr_bet := (segStart_iff_between A_idx hne hA2 hr).mp ⟨hxr.1, hxr.2.1⟩
  have hnxr_ne_r : nextIdx x_r ≠ r := fun h => by
    have : x_r = prevIdx r := nextIdx_injective hℓ (h.trans (nextIdx_prevIdx hℓ r).symm)
    have ha1 : cycDist (prevIdx r) r = 1 := by
      have := cycDist_nextIdx_right hℓ (prevIdx r) (prevIdx r) (nextIdx_ne_self hℓ (prevIdx r))
      rw [cycDist_self, nextIdx_prevIdx hℓ r] at this; exact this
    have ha2 := cycDist_add_symm r (prevIdx r) (fun hh =>
      nextIdx_ne_self hℓ (prevIdx r) (by rw [nextIdx_prevIdx hℓ r]; exact hh))
    have hlt_l := cycDist_lt (by omega : 0 < ℓ) r (nextA A_idx hA2 r)
    rw [this] at h_xr_bet; omega
  have hd_nxr := cycDist_nextIdx_right hℓ r x_r hnxr_ne_r
  have hgap_le2 : cycDist r y_r ≤ cycDist r x_r + 2 := by
    by_contra hgt
    let z1 := nextIdx x_r
    let z2 := nextIdx z1
    have hd_z1 : cycDist r z1 = cycDist r x_r + 1 := hd_nxr
    have hz1_seg := (segStart_iff_between A_idx hne hA2 hr (x := z1)).mpr ⟨by omega, by omega⟩
    have hz2_ne_r : z2 ≠ r := fun h => by
      have : z1 = prevIdx r := nextIdx_injective hℓ (h.trans (nextIdx_prevIdx hℓ r).symm)
      have ha1 : cycDist (prevIdx r) r = 1 := by
        have := cycDist_nextIdx_right hℓ (prevIdx r) (prevIdx r) (nextIdx_ne_self hℓ (prevIdx r))
        rw [cycDist_self, nextIdx_prevIdx hℓ r] at this; exact this
      have ha2 := cycDist_add_symm r (prevIdx r) (fun hh =>
        nextIdx_ne_self hℓ (prevIdx r) (by rw [nextIdx_prevIdx hℓ r]; exact hh))
      have hlt_l := cycDist_lt (by omega : 0 < ℓ) r (nextA A_idx hA2 r)
      have : cycDist r z1 = cycDist r (prevIdx r) := congrArg _ this
      omega
    have hd_z2 : cycDist r z2 = cycDist r z1 + 1 := cycDist_nextIdx_right hℓ r z1 hz2_ne_r
    have hz2_seg := (segStart_iff_between A_idx hne hA2 hr (x := z2)).mpr ⟨by omega, by omega⟩
    have hur_ne_us : nextIdx r ≠ nextIdx s := fun h => hrs (nextIdx_injective hℓ h)
    have hno_ur_nz1 : ¬ H.Adj (C.f (nextIdx r)) (C.f (nextIdx z1)) := fun hadj => by
      have hz1_X : z1 ∈ Xset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hz1_seg.1, hz1_seg.2, hadj⟩, by omega⟩
      have := hxr_max z1 hz1_X; omega
    have hno_ur_nz2 : ¬ H.Adj (C.f (nextIdx r)) (C.f (nextIdx z2)) := fun hadj => by
      have hz2_X : z2 ∈ Xset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hz2_seg.1, hz2_seg.2, hadj⟩, by omega⟩
      have := hxr_max z2 hz2_X; omega
    have hno_us_z1 : ¬ H.Adj (C.f (nextIdx s)) (C.f z1) := fun hadj => by
      have hz1_Y : z1 ∈ Yset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1_seg.1, hz1_seg.2, ReachOut.of_adj hadj⟩
      have := hyr_min z1 hz1_Y; omega
    have hno_us_z2 : ¬ H.Adj (C.f (nextIdx s)) (C.f z2) := fun hadj => by
      have hz2_Y : z2 ∈ Yset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz2_seg.1, hz2_seg.2, ReachOut.of_adj hadj⟩
      have := hyr_min z2 hz2_Y; omega
    have hs_pos : 0 < cycDist r s := by by_contra h0; exact hrs ((cycDist_eq_zero_iff r s).mp (by omega))
    have h_rna := nextA_min A_idx hA2 hs hrs.symm
    have ha_s := cycDist_add_of_le r (nextIdx r) s (by omega)
    have ha_us := cycDist_nextIdx_right hℓ (nextIdx r) s hur_ne_us.symm
    have hz1_arc : cycDist (nextIdx r) z1 < cycDist (nextIdx r) (nextIdx s) := by
      have := cycDist_add_of_le r (nextIdx r) z1 (by omega); omega
    have hz2_arc : cycDist (nextIdx r) z2 < cycDist (nextIdx r) (nextIdx s) := by
      have := cycDist_add_of_le r (nextIdx r) z2 (by omega); omega
    have hz1_out : z1 ∉ BSet H C (nextIdx r) (nextIdx s) := by
      rw [mem_BSet_arc1 C hur_ne_us hz1_arc]; push Not; exact ⟨hno_ur_nz1, hno_us_z1⟩
    have hz2_out : z2 ∉ BSet H C (nextIdx r) (nextIdx s) := by
      rw [mem_BSet_arc1 C hur_ne_us hz2_arc]; push Not; exact ⟨hno_ur_nz2, hno_us_z2⟩
    have hz1_notu : ∀ i ∈ A_idx, i ≠ r → i ≠ s → z1 ≠ nextIdx i := by
      intro i hi hir _ hEq
      have := segStart_nextIdx_of_mem hℓ A_idx hne hi (hA_no_consec i hi)
      rw [← hEq, hz1_seg.2] at this; exact hir this.symm
    have hz2_notu : ∀ i ∈ A_idx, i ≠ r → i ≠ s → z2 ≠ nextIdx i := by
      intro i hi hir _ hEq
      have := segStart_nextIdx_of_mem hℓ A_idx hne hi (hA_no_consec i hi)
      rw [← hEq, hz2_seg.2] at this; exact hir this.symm
    exact bmsv5_obs7 H C hmax hsigma3 hKne hK_out hK_closed hne hA_def hA_no_consec hall2
      hr hs hrs hur hus (nextIdx_ne_self hℓ z1).symm hz1_notu hz2_notu hz1_out hz2_out
  by_cases hgap2 : cycDist r y_r = cycDist r x_r + 2
  · have hpy_ne_r : prevIdx y_r ≠ r := fun h => hyr_ne_ur (by rw [← nextIdx_prevIdx hℓ y_r, h])
    have hd_py := cycDist_nextIdx_right hℓ r (prevIdx y_r) (by rw [nextIdx_prevIdx hℓ y_r]; exact fun h => hyr_notA (h ▸ hr))
    rw [nextIdx_prevIdx hℓ y_r] at hd_py
    have h_gap : nextIdx x_r = prevIdx y_r := cycDist_eq_of_eq_mod (by omega : cycDist r (nextIdx x_r) = cycDist r (prevIdx y_r))
    have hpy_seg := (segStart_iff_between A_idx hne hA2 hr (x := prevIdx y_r)).mpr ⟨by omega, by omega⟩
    have hno_ur_yr : ¬ H.Adj (C.f (nextIdx r)) (C.f y_r) := fun hadj => by
      have hpy_X : prevIdx y_r ∈ Xset := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨hpy_seg.1, hpy_seg.2, by rw [nextIdx_prevIdx hℓ y_r]; exact hadj⟩, by omega⟩
      have := hxr_max (prevIdx y_r) hpy_X; omega
    have hno_us_py : ¬ H.Adj (C.f (nextIdx s)) (C.f (prevIdx y_r)) := fun hadj => by
      have hpy_Y : prevIdx y_r ∈ Yset := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hpy_seg.1, hpy_seg.2, ReachOut.of_adj hadj⟩
      have := hyr_min (prevIdx y_r) hpy_Y; omega
    exact bmsv5_case2_1_false H C hmax hsigma3 hKne hK_out hK_closed hne hA2 hA_def
      hA_no_consec hA_gap2 hall2 hr hs hrs hxr hyr_notA hyr_seg hreach h_gap hno_ur_yr hno_us_py
  · have hxy : nextIdx x_r = y_r := cycDist_eq_of_eq_mod (by omega : cycDist r (nextIdx x_r) = cycDist r y_r)
    by_cases hus_s' : H.Adj (C.f (nextIdx s)) (C.f (nextA A_idx hA2 s))
    · obtain ⟨hws_yr, hny_eq, _, _, hprop12⟩ :=
        bmsv5_case2_2_2_core H C hmax hsigma3 hKne hK_out hK_closed hne hA2 hA_def
          hA_no_consec hA_gap2 hall2 hr hs hrs hxr hxy hyr_notA hyr_seg hreach hus_s'
      let r' := nextA A_idx hA2 r
      let w_r := prevIdx r'
      obtain ⟨hwr_notA, hwr_seg, hwr_next, _, hpwr_notA, hpwr_seg⟩ :=
        segEnd_props hℓ A_idx hne hA2 hA_no_consec hA_gap2 hr
      change w_r ∉ A_idx at hwr_notA; change segStart A_idx hne w_r = r at hwr_seg
      change nextIdx w_r = r' at hwr_next; change prevIdx w_r ∉ A_idx at hpwr_notA
      change segStart A_idx hne (prevIdx w_r) = r at hpwr_seg
      have hny_w : nextIdx (nextIdx y_r) = w_r := by rw [hny_eq, nextIdx_prevIdx hℓ w_r]
      have hws_sv : IsSegVertex H C A_idx hne s (prevIdx (nextA A_idx hA2 s)) := by
        obtain ⟨h1, h2, h3, _, _, _⟩ := segEnd_props hℓ A_idx hne hA2 hA_no_consec hA_gap2 hs
        exact ⟨h1, h2, h3.symm ▸ hus_s'⟩
      have hno_ur_ny : ¬ H.Adj (C.f (nextIdx r)) (C.f (nextIdx y_r)) := fun hadj =>
        bmsv5_obs1_no_adj C hmax hK_out hne (by omega) hr hs hrs (hall2 r hr s hs hrs)
          ⟨hyr_notA, hyr_seg, hadj⟩ hws_sv hws_yr.symm
      have hno_ur_wr : ¬ H.Adj (C.f (nextIdx r)) (C.f w_r) := fun hadj => by
        have h3 := cycDist_add_of_le r (nextIdx r) y_r (by omega)
        have h4 := nextA_min A_idx hA2 hs hrs.symm
        obtain ⟨hws_notA, hws_seg, _, hws_ne_us, _, _⟩ := segEnd_props hℓ A_idx hne hA2 hA_no_consec hA_gap2 hs
        have hws_bet := (segStart_iff_between A_idx hne hA2 hs).mp ⟨hws_notA, hws_seg⟩
        have hmin_sr := nextA_min A_idx hA2 hr hrs
        have hadd_sw := cycDist_add_of_le s (prevIdx (nextA A_idx hA2 s)) r (by omega)
        have hsym_rs := cycDist_add_symm r s hrs
        have hsym_rw := cycDist_add_symm r (prevIdx (nextA A_idx hA2 s)) (fun h => hws_notA (h.symm ▸ hr))
        have h1' : cycDist s (nextIdx s) = 1 := by
          have := cycDist_nextIdx_right hℓ s s (nextIdx_ne_self hℓ s); rwa [cycDist_self] at this
        have hne_1 : cycDist s (prevIdx (nextA A_idx hA2 s)) ≠ 1 := fun h => hws_ne_us (cycDist_eq_of_eq_mod (h.trans h1'.symm))
        have h6 := cycDist_add_of_le r (nextIdx r) (prevIdx (nextA A_idx hA2 s)) (by omega)
        exact bmsv5_obs4 C hmax hK_out hne hA_no_consec hr hs hrs (hall2 r hr s hs hrs) hur hws_sv
          (by rw [cycDist_self]; exact Nat.zero_le _) (by omega) (hny_w.symm ▸ hadj) hws_yr
      have hall_other : ∀ i ∈ A_idx, i ≠ r →
          H.Adj (C.f (nextIdx i)) (C.f y_r) ∧
          H.Adj (C.f (prevIdx (nextA A_idx hA2 i))) (C.f y_r) ∧
          (∀ v : Fin ℓ, 0 < cycDist i v → cycDist i v ≤ cycDist i (nextA A_idx hA2 i) → v ≠ nextIdx i →
            H.Adj (C.f (nextIdx i)) (C.f v)) := by
        intro i hi hir
        have hno_ui_ny : ¬ H.Adj (C.f (nextIdx i)) (C.f (nextIdx y_r)) := by
          by_cases hui_yr : H.Adj (C.f (nextIdx i)) (C.f y_r)
          · have hui_i' : H.Adj (C.f (nextIdx i)) (C.f (nextA A_idx hA2 i)) := by
              by_contra hno
              exact bmsv5_case2_2_1_false H C hmax hsigma3 hKne hK_out hK_closed hne hA2 hA_def
                hA_no_consec hA_gap2 hall2 hr hi hir.symm hxr hxy hyr_notA hyr_seg (ReachOut.of_adj hui_yr) hno
            exact (bmsv5_case2_2_2_core H C hmax hsigma3 hKne hK_out hK_closed hne hA2 hA_def
              hA_no_consec hA_gap2 hall2 hr hi hir.symm hxr hxy hyr_notA hyr_seg (ReachOut.of_adj hui_yr) hui_i').2.2.1
          · intro hui_ny
            exact bmsv5_case2_1_false H C hmax hsigma3 hKne hK_out hK_closed hne hA2 hA_def
              hA_no_consec hA_gap2 hall2 hr hi hir.symm hxr (hny_eq ▸ hpwr_notA) (hny_eq ▸ hpwr_seg)
              (ReachOut.of_adj hui_ny) (by rw [prevIdx_nextIdx hℓ y_r]; exact hxy)
              hno_ur_ny (by rw [prevIdx_nextIdx hℓ y_r]; exact hui_yr)
        have hui_yr : H.Adj (C.f (nextIdx i)) (C.f y_r) := by
          by_contra hno_ui_yr
          have hur_ne_ui : nextIdx r ≠ nextIdx i := fun h => hir (nextIdx_injective hℓ h).symm
          have hi_pos : 0 < cycDist r i := by by_contra h0; exact hir.symm ((cycDist_eq_zero_iff r i).mp (by omega))
          have h_rna := nextA_min A_idx hA2 hi hir
          have ha_y := cycDist_add_of_le r (nextIdx r) y_r (by omega)
          have ha_i := cycDist_add_of_le r (nextIdx r) i (by omega)
          have ha_ui := cycDist_nextIdx_right hℓ (nextIdx r) i hur_ne_ui.symm
          have ha_ny := cycDist_nextIdx_right hℓ (nextIdx r) y_r (fun h => hyr_notA ((nextIdx_injective hℓ h) ▸ hr))
          have hy_out : y_r ∉ BSet H C (nextIdx r) (nextIdx i) := by
            rw [mem_BSet_arc1 C hur_ne_ui (by omega)]; push Not; exact ⟨hno_ur_ny, hno_ui_yr⟩
          have hny_out : nextIdx y_r ∉ BSet H C (nextIdx r) (nextIdx i) := by
            rw [mem_BSet_arc1 C hur_ne_ui (by omega)]; push Not; rw [hny_w]; exact ⟨hno_ur_wr, hno_ui_ny⟩
          have hy_notu : ∀ j ∈ A_idx, j ≠ r → j ≠ i → y_r ≠ nextIdx j := by
            intro j hj hjr _ hEq
            have := segStart_nextIdx_of_mem hℓ A_idx hne hj (hA_no_consec j hj)
            rw [← hEq, hyr_seg] at this; exact hjr this.symm
          have hny_notu : ∀ j ∈ A_idx, j ≠ r → j ≠ i → nextIdx y_r ≠ nextIdx j := by
            intro j hj hjr _ hEq
            have := segStart_nextIdx_of_mem hℓ A_idx hne hj (hA_no_consec j hj)
            rw [← hEq, hny_eq, hpwr_seg] at this; exact hjr this.symm
          exact bmsv5_obs7 H C hmax hsigma3 hKne hK_out hK_closed hne hA_def hA_no_consec hall2
            hr hi hir.symm hur (isSegVertex_nextIdx C A_idx hne hi (hA_no_consec i hi))
            (nextIdx_ne_self hℓ y_r).symm hy_notu hny_notu hy_out hny_out
        have hui_i' : H.Adj (C.f (nextIdx i)) (C.f (nextA A_idx hA2 i)) := by
          by_contra hno
          exact bmsv5_case2_2_1_false H C hmax hsigma3 hKne hK_out hK_closed hne hA2 hA_def
            hA_no_consec hA_gap2 hall2 hr hi hir.symm hxr hxy hyr_notA hyr_seg (ReachOut.of_adj hui_yr) hno
        have hcore := bmsv5_case2_2_2_core H C hmax hsigma3 hKne hK_out hK_closed hne hA2 hA_def
          hA_no_consec hA_gap2 hall2 hr hi hir.symm hxr hxy hyr_notA hyr_seg (ReachOut.of_adj hui_yr) hui_i'
        exact ⟨hui_yr, hcore.1, hcore.2.2.2.1⟩
      let S : Finset W := insert (C.f y_r) (A_idx.image C.f)
      let seeds : Finset W := insert (C.f (nextIdx y_r)) (A_idx.image (fun a => C.f (nextIdx a)))
      have hS_ne : S.Nonempty := ⟨C.f y_r, Finset.mem_insert_self _ _⟩
      have hyr_not_img : C.f y_r ∉ A_idx.image C.f := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨a, ha, hEq⟩
        exact hyr_notA (C.inj hEq ▸ ha)
      have hny_not_uimg : C.f (nextIdx y_r) ∉ A_idx.image (fun a => C.f (nextIdx a)) := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨a, ha, hEq⟩
        have hEq' : nextIdx a = nextIdx y_r := C.inj hEq
        exact hyr_notA ((nextIdx_injective hℓ hEq') ▸ ha)
      have hcard_eq : seeds.card = S.card := by
        have hinj : Function.Injective (fun a : Fin ℓ => C.f (nextIdx a)) :=
          fun _ _ h => nextIdx_injective hℓ (C.inj h)
        rw [Finset.card_insert_of_notMem hny_not_uimg, Finset.card_insert_of_notMem hyr_not_img,
            Finset.card_image_of_injective _ C.inj, Finset.card_image_of_injective _ hinj]
      have hK_disj_S : Disjoint K S := Finset.disjoint_left.mpr fun z hzK hzS => by
        rcases Finset.mem_insert.mp hzS with rfl | hm
        · exact hK_out _ hzK (C.mem_verts.mpr ⟨y_r, rfl⟩)
        · rcases Finset.mem_image.mp hm with ⟨a, _, rfl⟩
          exact hK_out _ hzK (C.mem_verts.mpr ⟨a, rfl⟩)
      have hK_closed_S : ∀ x ∈ K, ∀ y, H.Adj x y → y ∉ S → y ∈ K := by
        intro x hxK y hxy hyS
        by_cases hyC : y ∈ C.verts
        · rcases C.mem_verts.mp hyC with ⟨a, rfl⟩
          have haA : a ∈ A_idx := (hA_def a).mpr ⟨x, hxK, hxy⟩
          exact False.elim (hyS (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ haA)))
        · exact hK_closed x hxK y hxy hyC
      have hseeds_disj_S' : ∀ u ∈ seeds, u ∉ S := by
        intro u huS' huS
        rcases Finset.mem_insert.mp huS' with rfl | hm
        · rcases Finset.mem_insert.mp huS with hEq | hm2
          · exact nextIdx_ne_self hℓ y_r (C.inj hEq)
          · rcases Finset.mem_image.mp hm2 with ⟨a, ha, hEq⟩
            exact hpwr_notA (hny_eq ▸ C.inj hEq ▸ ha)
        · rcases Finset.mem_image.mp hm with ⟨a, ha, rfl⟩
          rcases Finset.mem_insert.mp huS with hEq | hm2
          · exact hyr_ne_ur (C.inj hEq.symm ▸ (by
              have := segStart_nextIdx_of_mem hℓ A_idx hne ha (hA_no_consec a ha)
              rw [C.inj hEq, hyr_seg] at this; exact congrArg nextIdx this.symm))
          · rcases Finset.mem_image.mp hm2 with ⟨b, hb, hEq⟩
            exact hA_no_consec a ha (C.inj hEq ▸ hb)
      have hseeds_disj_K' : ∀ u ∈ seeds, u ∉ K := fun u huS' huK => by
        rcases Finset.mem_insert.mp huS' with rfl | hm
        · exact hK_out _ huK (C.mem_verts.mpr ⟨nextIdx y_r, rfl⟩)
        · rcases Finset.mem_image.mp hm with ⟨a, _, rfl⟩
          exact hK_out _ huK (C.mem_verts.mpr ⟨nextIdx a, rfl⟩)
      let segLabel : Fin ℓ → Option (Fin ℓ) := fun k =>
        if segStart A_idx hne k = r ∧ cycDist r y_r < cycDist r k then none
        else some (segStart A_idx hne k)
      have hS_sub : ∀ k : Fin ℓ, C.f k ∈ S ↔ k ∈ A_idx ∨ k = y_r := by
        intro k; constructor
        · intro hk; rcases Finset.mem_insert.mp hk with hEq | hm
          · exact Or.inr (C.inj hEq)
          · rcases Finset.mem_image.mp hm with ⟨a, ha, hEq⟩
            exact Or.inl (C.inj hEq ▸ ha)
        · rintro (hkA | rfl)
          · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hkA)
          · exact Finset.mem_insert_self _ _
      have hno_walk : ∀ (u : W) (hu : u ∈ seeds) (v : W) (hv : v ∈ seeds), u ≠ v →
          ¬ (H.induce {w : W | w ∉ S}).Reachable
              ⟨u, hseeds_disj_S' u hu⟩ ⟨v, hseeds_disj_S' v hv⟩ := by
        intro u hu v hv huv hreach_uv
        have hidx_of_seed : ∀ z ∈ seeds, ∃ iz : Fin ℓ, C.f iz = z ∧ C.f iz ∉ S ∧
            ((z = C.f (nextIdx y_r) ∧ segLabel iz = none) ∨
             (∃ a ∈ A_idx, z = C.f (nextIdx a) ∧ segLabel iz = some a)) := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hm
          · refine ⟨nextIdx y_r, rfl, hseeds_disj_S' _ hz, Or.inl ⟨rfl, ?_⟩⟩
            have hd_ny := cycDist_nextIdx_right hℓ r y_r (fun h => hpwr_notA (hny_eq ▸ h ▸ hr))
            dsimp only [segLabel]; rw [if_pos ⟨hny_eq ▸ hpwr_seg, by omega⟩]
          · rcases Finset.mem_image.mp hm with ⟨a, ha, rfl⟩
            have hna_notA := hA_no_consec a ha
            have hna_seg := segStart_nextIdx_of_mem hℓ A_idx hne ha hna_notA
            refine ⟨nextIdx a, rfl, hseeds_disj_S' _ hz, Or.inr ⟨a, ha, rfl, ?_⟩⟩
            simp only [segLabel, hna_seg]
            split_ifs with hcond
            · exfalso; rcases hcond with ⟨rfl, hlt⟩; omega
            · rfl
        obtain ⟨iu, rfl, hiu_notS, hiu_lbl⟩ := hidx_of_seed u hu
        obtain ⟨iv, rfl, hiv_notS, hiv_lbl⟩ := hidx_of_seed v hv
        have hlbl_ne : segLabel iu ≠ segLabel iv := by
          rcases hiu_lbl with ⟨hu1, hlu⟩ | ⟨a, _, ha1, hlu⟩ <;>
          rcases hiv_lbl with ⟨hv1, hlv⟩ | ⟨b, _, hb1, hlv⟩
          · exact False.elim (huv (hu1.trans hv1.symm))
          · rw [hlu, hlv]; simp
          · rw [hlu, hlv]; simp
          · rw [hlu, hlv]; intro hEq
            have hab : a = b := Option.some.inj hEq
            exact huv (by rw [ha1, hb1, hab])
        obtain ⟨x, y, hx_notS, hy_notS, hxy_lbl, hxy_reach⟩ :=
          bmsv5_reachOut_of_walk_diff C (S := S) segLabel hiu_notS hiv_notS hlbl_ne hreach_uv
        have ⟨hx_notA, hx_ne_yr⟩ : x ∉ A_idx ∧ x ≠ y_r := by
          rw [hS_sub] at hx_notS; push Not at hx_notS; exact hx_notS
        have ⟨hy_notA, hy_ne_yr⟩ : y ∉ A_idx ∧ y ≠ y_r := by
          rw [hS_sub] at hy_notS; push Not at hy_notS; exact hy_notS
        have htail_mem : ∀ z : Fin ℓ, z ∉ A_idx → segLabel z = none →
            z = nextIdx y_r ∨ z = nextIdx (nextIdx y_r) := by
          intro z hzA hlbl
          have hcond : segStart A_idx hne z = r ∧ cycDist r y_r < cycDist r z := by
            simp only [segLabel] at hlbl
            split_ifs at hlbl with h
            exact h
          have hz_bet := (segStart_iff_between A_idx hne hA2 hr).mp ⟨hzA, hcond.1⟩
          have hd_ny := cycDist_nextIdx_right hℓ r y_r (fun h => hpwr_notA (hny_eq ▸ h ▸ hr))
          have hd_wr := cycDist_nextIdx_right hℓ r (nextIdx y_r) (by rw [hny_w]; exact fun h => hwr_notA (h ▸ hr))
          rw [hny_w] at hd_wr
          have hd_r' := cycDist_nextIdx_right hℓ r w_r (by rw [hwr_next]; exact nextA_ne A_idx hA2 r)
          rw [hwr_next] at hd_r'
          change 0 < cycDist r z ∧ cycDist r z < cycDist r r' at hz_bet
          have hcases : cycDist r z = cycDist r (nextIdx y_r) ∨ cycDist r z = cycDist r w_r := by omega
          rcases hcases with h1 | h2
          · exact Or.inl (cycDist_eq_of_eq_mod h1)
          · exact Or.inr (by rw [hny_w]; exact cycDist_eq_of_eq_mod h2)
        have hseg_sv : ∀ z a : Fin ℓ, z ∉ A_idx → z ≠ y_r → segLabel z = some a →
            a ∈ A_idx ∧ segStart A_idx hne z = a ∧ IsSegVertex H C A_idx hne a z ∧
            (a = r → cycDist r z < cycDist r y_r) := by
          intro z a hzA hzny hlbl
          have ⟨hnotcond, hseg_eq⟩ : ¬ (segStart A_idx hne z = r ∧ cycDist r y_r < cycDist r z) ∧ segStart A_idx hne z = a := by
            simp only [segLabel] at hlbl
            split_ifs at hlbl with h
            exact ⟨h, Option.some.inj hlbl⟩
          have haA : a ∈ A_idx := hseg_eq ▸ segStart_mem A_idx hne z
          have hz_bet := (segStart_iff_between A_idx hne hA2 haA).mp ⟨hzA, hseg_eq⟩
          have hnz_ne_a : nextIdx z ≠ a := fun h => by
            have : z = prevIdx a := nextIdx_injective hℓ (h.trans (nextIdx_prevIdx hℓ a).symm)
            have ha1 : cycDist (prevIdx a) a = 1 := by
              have := cycDist_nextIdx_right hℓ (prevIdx a) (prevIdx a) (nextIdx_ne_self hℓ (prevIdx a))
              rw [cycDist_self, nextIdx_prevIdx hℓ a] at this; exact this
            have ha2 := cycDist_add_symm a (prevIdx a) (fun hh =>
              nextIdx_ne_self hℓ (prevIdx a) (by rw [nextIdx_prevIdx hℓ a]; exact hh))
            have hlt_l := cycDist_lt (by omega : 0 < ℓ) a (nextA A_idx hA2 a)
            rw [this] at hz_bet; omega
          have hd_nz := cycDist_nextIdx_right hℓ a z hnz_ne_a
          have hnz_ne_ua : nextIdx z ≠ nextIdx a := fun h => hzA ((nextIdx_injective hℓ h) ▸ haA)
          by_cases har : a = r
          · subst har
            have hlt_yr : cycDist r z < cycDist r y_r := by
              have hle : cycDist r z ≤ cycDist r y_r := by by_contra hgt; exact hnotcond ⟨hseg_eq, by omega⟩
              exact lt_of_le_of_ne hle (fun h => hzny (cycDist_eq_of_eq_mod h))
            exact ⟨haA, hseg_eq, ⟨hzA, hseg_eq, hprop12 (nextIdx z) (by omega) (by omega) hnz_ne_ua⟩, fun _ => hlt_yr⟩
          · have h11 := (hall_other a haA har).2.2
            exact ⟨haA, hseg_eq, ⟨hzA, hseg_eq, h11 (nextIdx z) (by omega) (by omega) hnz_ne_ua⟩, fun h => False.elim (har h)⟩
        have hkill_some_none : ∀ z t a : Fin ℓ, z ∉ A_idx → z ≠ y_r → t ∉ A_idx →
            segLabel z = some a → segLabel t = none → ¬ ReachOut H C z t := by
          intro z t a hzA hzny htA hzl htl
          obtain ⟨haA, hz_seg, hz_sv, hz_lt_r⟩ := hseg_sv z a hzA hzny hzl
          have ht_mem := htail_mem t htA htl
          by_cases har : a = r
          · subst har
            have hus_yr := (hall_other s hs hrs.symm).1
            exact bmsv5_stepE_no_reachOut_r C hmax hK_out hK_closed hne hA2 hA_def hA_no_consec
              hA_gap2 hall2 hr hs hrs hyr_notA hyr_seg hny_eq hz_sv (hz_lt_r rfl) hus_yr ht_mem
          · obtain ⟨hua_yr, hwa_yr, h11a⟩ := hall_other a haA har
            exact bmsv5_stepE_no_reachOut_other C hmax hK_out hK_closed hne hA2 hA_def hA_no_consec
              hA_gap2 hall2 hr haA har hyr_notA hyr_seg hny_eq hzA hz_seg hua_yr hwa_yr
              (fun _ => hz_sv.2.2) ht_mem
        cases hxL : segLabel x with
        | none =>
          cases hyL : segLabel y with
          | none => exact hxy_lbl (hxL.trans hyL.symm)
          | some b => exact hkill_some_none y x b hy_notA hy_ne_yr hx_notA hyL hxL (ReachOut.symm hxy_reach)
        | some a =>
          cases hyL : segLabel y with
          | none => exact hkill_some_none x y a hx_notA hx_ne_yr hy_notA hxL hyL hxy_reach
          | some b =>
            have hab : a ≠ b := fun h => hxy_lbl (by rw [hxL, hyL, h])
            obtain ⟨haA, _, hx_sv, _⟩ := hseg_sv x a hx_notA hx_ne_yr hxL
            obtain ⟨hbA, _, hy_sv, _⟩ := hseg_sv y b hy_notA hy_ne_yr hyL
            exact bmsv5_obs1_not_reachOut C hmax hK_out hK_closed hne hA_def (by omega) haA hbA hab
              (hall2 a haA b hbA hab) hx_sv hy_sv hxy_reach
      let seedFn : Fin S.card → W := fun j => (seeds.equivFin.symm (j.cast hcard_eq.symm)).1
      have hseedFn_mem : ∀ j : Fin S.card, seedFn j ∈ seeds := fun j => (seeds.equivFin.symm _).2
      have hseedFn_inj : Function.Injective seedFn := fun j1 j2 hEq => by
        have hsub : (seeds.equivFin.symm (j1.cast hcard_eq.symm) : {x // x ∈ seeds}) =
            seeds.equivFin.symm (j2.cast hcard_eq.symm) := Subtype.ext hEq
        have hcast := seeds.equivFin.symm.injective hsub
        exact Fin.ext (by simpa using congrArg Fin.val hcast)
      exact bmsv5_oneTough_of_seeds htough S hS_ne K hKne hK_disj_S hK_closed_S
        seedFn (fun j => hseeds_disj_S' _ (hseedFn_mem j)) (fun j => hseeds_disj_K' _ (hseedFn_mem j))
        (fun j1 j2 hne' => hno_walk _ (hseedFn_mem j1) _ (hseedFn_mem j2) (fun h => hne' (hseedFn_inj h)))
    · exact bmsv5_case2_2_1_false H C hmax hsigma3 hKne hK_out hK_closed hne hA2 hA_def
        hA_no_consec hA_gap2 hall2 hr hs hrs hxr hxy hyr_notA hyr_seg hreach hus_s'

/-! ### Part D: `C.reverse` Duality & Full BMSV (1990) Theorem 5 -/

omit [Fintype W] [DecidableEq W] in
lemma cycDist_revIdx {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (p q : Fin ℓ) :
    cycDist (revIdx p) (revIdx q) = cycDist q p := by
  suffices ∀ n : ℕ, ∀ p q : Fin ℓ, cycDist q p = n → cycDist (revIdx p) (revIdx q) = n from
    this (cycDist q p) p q rfl
  intro n
  induction n with
  | zero =>
    intro p q h0
    have hqp : q = p := (cycDist_eq_zero_iff q p).mp h0
    subst hqp; exact cycDist_self _
  | succ k ih =>
    intro p q hsucc
    have hqp : q ≠ p := fun h => by subst h; rw [cycDist_self] at hsucc; omega
    have h1 : cycDist q (nextIdx q) = 1 := by
      have := cycDist_nextIdx_right hℓ q q (nextIdx_ne_self hℓ q); rwa [cycDist_self] at this
    have hadd := cycDist_add_of_le q (nextIdx q) p (by omega)
    have hih := ih p (nextIdx q) (by omega)
    have hstep : revIdx q = nextIdx (revIdx (nextIdx q)) := by
      have := revIdx_nextIdx hℓ (revIdx (nextIdx q))
      rw [revIdx_involutive, prevIdx_nextIdx hℓ q] at this
      exact (congrArg revIdx this).symm.trans (revIdx_involutive _)
    have hne' : revIdx q ≠ revIdx p := fun h => hqp (revIdx_injective h)
    have h2 := cycDist_nextIdx_right hℓ (revIdx p) (revIdx (nextIdx q)) (hstep ▸ hne')
    rw [← hstep] at h2; omega

/-- **BMSV Theorem 5, Complete Case 2 (reverse orientation `w_i`)** via `C.reverse` duality. -/
theorem bmsv5_case2_w_false (H : SimpleGraph W) [DecidableRel H.Adj]
    (htough : IsOneTough H)
    {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    (hsigma3 : ∀ x y z : W, x ≠ y → x ≠ z → y ≠ z →
      ¬ H.Adj x y → ¬ H.Adj x z → ¬ H.Adj y z →
      Fintype.card W ≤ H.degree x + H.degree y + H.degree z)
    {K : Finset W} (hKne : K.Nonempty)
    (hK_out : ∀ z ∈ K, z ∉ C.verts)
    (hK_closed : ∀ x ∈ K, ∀ y, H.Adj x y → y ∉ C.verts → y ∈ K)
    {A_idx : Finset (Fin ℓ)} (hne : A_idx.Nonempty) (hA2 : 2 ≤ A_idx.card)
    (hA_def : ∀ i : Fin ℓ, i ∈ A_idx ↔ ∃ h ∈ K, H.Adj h (C.f i))
    (hA_no_consec : ∀ a ∈ A_idx, nextIdx a ∉ A_idx)
    (hA_gap2 : ∀ a ∈ A_idx, nextIdx (nextIdx a) ∉ A_idx)
    (hall2 : ∀ i ∈ A_idx, ∀ j ∈ A_idx, i ≠ j → HasKPath H C K 2 i j)
    (hcase2w : ∃ i ∈ A_idx, ∃ w : Fin ℓ, w ∉ A_idx ∧ segStart A_idx hne w = i ∧
      nextIdx w ∈ A_idx ∧ ∃ y : Fin ℓ, y ∉ A_idx ∧ ReachOut H C w y ∧ segStart A_idx hne y ≠ i) :
    False := by
  have hℓ := C.hm
  obtain ⟨i, hi, w, hw_notA, hw_seg, hnw_A, y, hy_notA, hreach_wy, hy_seg_ne⟩ := hcase2w
  let C' := C.reverse
  let A' : Finset (Fin ℓ) := A_idx.image revIdx
  have hA'_mem : ∀ k : Fin ℓ, k ∈ A' ↔ revIdx k ∈ A_idx := fun k => by
    constructor
    · intro hk; rcases Finset.mem_image.mp hk with ⟨a, ha, rfl⟩; rwa [revIdx_involutive]
    · intro hk; exact Finset.mem_image.mpr ⟨revIdx k, hk, revIdx_involutive k⟩
  have hne' : A'.Nonempty := hne.image revIdx
  have hA2' : 2 ≤ A'.card := by rw [Finset.card_image_of_injective _ revIdx_injective]; exact hA2
  have hK_out' : ∀ z ∈ K, z ∉ C'.verts := fun z hz => by rw [C.reverse_verts]; exact hK_out z hz
  have hK_closed' : ∀ x ∈ K, ∀ z, H.Adj x z → z ∉ C'.verts → z ∈ K := fun x hx z hxz hz => by
    rw [C.reverse_verts] at hz; exact hK_closed x hx z hxz hz
  have hA_def' : ∀ k : Fin ℓ, k ∈ A' ↔ ∃ h ∈ K, H.Adj h (C'.f k) := fun k =>
    (hA'_mem k).trans (hA_def (revIdx k))
  have hA_no_consec' : ∀ a' ∈ A', nextIdx a' ∉ A' := by
    intro a' ha' hna'
    rw [hA'_mem] at ha' hna'
    rw [revIdx_nextIdx hℓ a'] at hna'
    exact hA_no_consec (prevIdx (revIdx a')) hna' (by rw [nextIdx_prevIdx hℓ]; exact ha')
  have hA_gap2' : ∀ a' ∈ A', nextIdx (nextIdx a') ∉ A' := by
    intro a' ha' hnna'
    rw [hA'_mem] at ha' hnna'
    rw [revIdx_nextIdx hℓ (nextIdx a'), revIdx_nextIdx hℓ a'] at hnna'
    exact hA_gap2 (prevIdx (prevIdx (revIdx a'))) hnna' (by rw [nextIdx_prevIdx hℓ, nextIdx_prevIdx hℓ]; exact ha')
  have hall2' : ∀ a' ∈ A', ∀ b' ∈ A', a' ≠ b' → HasKPath H C' K 2 a' b' := by
    intro a' ha' b' hb' hab'
    rw [hA'_mem] at ha' hb'
    exact hall2 (revIdx a') ha' (revIdx b') hb' (fun h => hab' (revIdx_injective h))
  let a := nextIdx w
  have haA : a ∈ A_idx := hnw_A
  have ha_eq_nextA : a = nextA A_idx hA2 i := by
    have hw_bet := (segStart_iff_between A_idx hne hA2 hi).mp ⟨hw_notA, hw_seg⟩
    have ha_ne_i : a ≠ i := fun h => by
      have : w = prevIdx i := nextIdx_injective hℓ (h.trans (nextIdx_prevIdx hℓ i).symm)
      have hlt_l := cycDist_lt (by omega : 0 < ℓ) i (nextA A_idx hA2 i)
      have ha1 : cycDist (prevIdx i) i = 1 := by
        have := cycDist_nextIdx_right hℓ (prevIdx i) (prevIdx i) (nextIdx_ne_self hℓ (prevIdx i))
        rw [cycDist_self, nextIdx_prevIdx hℓ i] at this; exact this
      have ha2 := cycDist_add_symm i (prevIdx i) (fun hh =>
        nextIdx_ne_self hℓ (prevIdx i) (by rw [nextIdx_prevIdx hℓ i]; exact hh))
      rw [this] at hw_bet; omega
    have hd_a := cycDist_nextIdx_right hℓ i w ha_ne_i
    change cycDist i a = cycDist i w + 1 at hd_a
    have hmin := nextA_min A_idx hA2 haA ha_ne_i
    exact cycDist_eq_of_eq_mod (by omega : cycDist i a = cycDist i (nextA A_idx hA2 i))
  let a' := revIdx a
  let y' := revIdx y
  have ha' : a' ∈ A' := (hA'_mem a').mpr (by rw [revIdx_involutive]; exact haA)
  have hy'_notA : y' ∉ A' := fun h => hy_notA (by rw [hA'_mem, revIdx_involutive] at h; exact h)
  have hna'_eq : nextIdx a' = revIdx w := by
    apply revIdx_injective
    rw [revIdx_nextIdx hℓ a', revIdx_involutive, revIdx_involutive]
    exact prevIdx_nextIdx hℓ w
  have hreach' : ReachOut H C' (nextIdx a') y' := by
    obtain ⟨Q, hQnd, hQch, hQout, hQlink⟩ := hreach_wy
    refine ⟨Q, hQnd, hQch, fun z hz => by rw [C.reverse_verts]; exact hQout z hz, ?_⟩
    have h1 : C'.f (nextIdx a') = C.f w := by dsimp only [C', CycleVec.reverse]; rw [hna'_eq, revIdx_involutive]
    have h2 : C'.f y' = C.f y := by dsimp only [C', CycleVec.reverse]; rw [revIdx_involutive]
    cases Q with
    | nil => dsimp only at hQlink ⊢; rw [h1, h2]; exact hQlink
    | cons q qs => dsimp only at hQlink ⊢; rw [h1, h2]; exact hQlink
  have hy'_seg_ne : segStart A' hne' y' ≠ a' := by
    intro hseg'
    have hbet' := (segStart_iff_between A' hne' hA2' ha').mp ⟨hy'_notA, hseg'⟩
    have hi' : revIdx i ∈ A' := (hA'_mem _).mpr (by rw [revIdx_involutive]; exact hi)
    have hi'_ne_a' : revIdx i ≠ a' := fun h =>
      nextA_ne A_idx hA2 i (ha_eq_nextA ▸ (revIdx_injective h).symm)
    have hmin' := nextA_min A' hA2' hi' hi'_ne_a'
    have h1 : cycDist a' y' = cycDist y a := by
      simpa [a', y'] using cycDist_revIdx hℓ a y
    have h2 : cycDist a' (revIdx i) = cycDist i a := by
      simpa [a'] using cycDist_revIdx hℓ a i
    have hya_lt : 0 < cycDist y a ∧ cycDist y a < cycDist i a := by omega
    have hsym_ia := cycDist_add_symm i a (ha_eq_nextA ▸ (nextA_ne A_idx hA2 i).symm)
    have hsym_ya := cycDist_add_symm y a (fun h => hy_notA (h ▸ haA))
    have hlt_a := cycDist_lt (by omega : 0 < ℓ) i a
    have hlt_iy := cycDist_lt (by omega : 0 < ℓ) i y
    have hle_iy : cycDist i y ≤ cycDist i a := by
      by_contra hgt
      have hadd := cycDist_add_of_le i a y (by omega)
      omega
    have hadd_iy := cycDist_add_of_le i y a hle_iy
    have hy_ne_i : y ≠ i := fun h => hy_notA (h ▸ hi)
    have hpos_iy : 0 < cycDist i y := by by_contra h0; exact hy_ne_i ((cycDist_eq_zero_iff i y).mp (by omega)).symm
    have hseg_i := (segStart_iff_between A_idx hne hA2 hi).mpr ⟨hpos_iy, by rw [← ha_eq_nextA]; omega⟩
    exact hy_seg_ne hseg_i.2
  exact bmsv5_case2_u_false H htough C' hmax hsigma3 hKne hK_out' hK_closed' hne' hA2'
    hA_def' hA_no_consec' hA_gap2' hall2' ⟨a', ha', y', hy'_notA, hy'_seg_ne, hreach'⟩

/-- **BMSV (1990) Theorem 5** (Bauer–Morgana–Schmeichel–Veldman, Discrete Math. 79, 59–70):
In a 1-tough graph `H` with `σ₃(H) ≥ |V(H)|`, every longest cycle `C` is a **dominating cycle**
(i.e. `V(H) \ V(C)` is an independent set). -/
theorem bmsv_theorem5 (H : SimpleGraph W) [DecidableRel H.Adj]
    (htough : IsOneTough H)
    (hsigma3 : ∀ x y z : W, x ≠ y → x ≠ z → y ≠ z →
      ¬ H.Adj x y → ¬ H.Adj x z → ¬ H.Adj y z →
      Fintype.card W ≤ H.degree x + H.degree y + H.degree z)
    {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ')) :
    ∀ u v : W, u ∉ C.verts → v ∉ C.verts → ¬ H.Adj u v := by
  intro u v hu hv huv
  obtain ⟨K, hK2, hK_out, hK_closed, hK_conn, hA2, hA_no_consec, r0, hr0, s0, hs0, hr0s0, hP0⟩ :=
    bmsv5_component_setup H htough C hmax hu hv huv
  let A_idx : Finset (Fin ℓ) := Finset.univ.filter (fun i : Fin ℓ => ∃ h ∈ K, H.Adj h (C.f i))
  change 2 ≤ A_idx.card at hA2
  have hA_def : ∀ i : Fin ℓ, i ∈ A_idx ↔ ∃ h ∈ K, H.Adj h (C.f i) := fun i => by
    simp [A_idx]
  have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
  have hne : A_idx.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hall2, hA_gap2⟩ :=
    bmsv5_all_hasKPath2 H C hmax hsigma3 hK2 hK_out hK_closed hK_conn hA2 hA_def hA_no_consec
      hr0 hs0 hr0s0 hP0
  by_cases hcase1_u : ∀ i ∈ A_idx, ∀ y ∉ A_idx, ReachOut H C (nextIdx i) y → segStart A_idx hne y = i
  · by_cases hcase1_w : ∀ i ∈ A_idx, ∀ w ∉ A_idx, segStart A_idx hne w = i →
        nextIdx w ∈ A_idx → ∀ y ∉ A_idx, ReachOut H C w y → segStart A_idx hne y = i
    · exact bmsv5_case1_false H htough C hmax hsigma3 hKne hK_out hK_closed hne hA_def
        hA_no_consec hall2 hcase1_u hcase1_w
    · push Not at hcase1_w
      obtain ⟨i, hi, w, hwA, hwseg, hnwA, y, hyA, hreach, hyseg⟩ := hcase1_w
      exact bmsv5_case2_w_false H htough C hmax hsigma3 hKne hK_out hK_closed hne hA2 hA_def
        hA_no_consec hA_gap2 hall2 ⟨i, hi, w, hwA, hwseg, hnwA, y, hyA, hreach, hyseg⟩
  · push Not at hcase1_u
    obtain ⟨i, hi, y, hyA, hreach, hyseg⟩ := hcase1_u
    exact bmsv5_case2_u_false H htough C hmax hsigma3 hKne hK_out hK_closed hne hA2 hA_def
      hA_no_consec hA_gap2 hall2 ⟨i, hi, y, hyA, hyseg, hreach⟩

end WOWII190
