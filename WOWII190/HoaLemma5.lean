import WOWII190.HoaLemma8

namespace WOWII190

open SimpleGraph Finset Classical

variable {W : Type*} [Fintype W] [DecidableEq W]

/-! ## Hoa (1998) Lemma 5 & Segment Infrastructure (`HoaLemma5.lean`, 0 sorry)
Provides:
1. `hoa_len_identity`: `ℓ + |S_idx| = 3 * |Nv| + |T_C|` (exact segment-counting identity).
2. `segStart` & `nextNbr`: segment-indexing helpers on `Fin ℓ` for any nonempty `Nv`.
3. `hoa5_cycle_avoiding_wi`: 3-block splice producing a cycle of length `ℓ` avoiding `w_i` when `u_i ~ w_j`.
4. `hoa_lemma5_max_deg_1seg`: **Hoa (1998) Lemma 5** — if `(C, v)` maximizes `H.degree v` over all
   longest cycles and outside vertices, and `n ≤ sig3 ≤ 3 * H.degree v ≤ sig3 + 2`, then
   `∃ u₁ ∈ S_idx, H.degree (C.f u₁) = H.degree v`.
-/

omit [Fintype W] in
/-- **Exact Cycle Length Identity**: `ℓ + |S_idx| = 3 * |Nv| + |T_C|`. -/
theorem hoa_len_identity {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {v : W} (hv : v ∉ C.verts) :
    ℓ + (Finset.univ.filter (fun i : Fin ℓ => H.Adj v (C.f (prevIdx i)) ∧ H.Adj v (C.f (nextIdx i)))).card =
    3 * (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))).card +
      (Finset.univ \ ((Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))) ∪
        (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))).image nextIdx ∪
        (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))).image prevIdx)).card := by
  let Nv := Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))
  let S_idx := Finset.univ.filter (fun i : Fin ℓ => H.Adj v (C.f (prevIdx i)) ∧ H.Adj v (C.f (nextIdx i)))
  let T_C := Finset.univ \ (Nv ∪ Nv.image nextIdx ∪ Nv.image prevIdx)
  change ℓ + S_idx.card = 3 * Nv.card + T_C.card
  have hℓ := C.hm
  let Np := Nv.image nextIdx
  let Nm := Nv.image prevIdx
  have hNp_card : Np.card = Nv.card := Finset.card_image_of_injective _ (nextIdx_injective hℓ)
  have hNm_card : Nm.card = Nv.card := Finset.card_image_of_injective _ (prevIdx_injective hℓ)
  have hdisj_Np : Disjoint Nv Np := Finset.disjoint_left.mpr fun a ha hap => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hap
    exact max_cycle_no_consec_nbr C hmax hv b (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
  have hdisj_Nm : Disjoint Nv Nm := Finset.disjoint_left.mpr fun a ha ham => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ham
    exact max_cycle_no_consec_nbr C hmax hv (prevIdx b) (Finset.mem_filter.mp ha).2
      (by rw [nextIdx_prevIdx hℓ]; exact (Finset.mem_filter.mp hb).2)
  have hdisj_union : Disjoint Nv (Np ∪ Nm) := Finset.disjoint_union_right.mpr ⟨hdisj_Np, hdisj_Nm⟩
  have hinter : Np ∩ Nm = S_idx := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Np, Nm, Nv, S_idx]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
      have h1 : prevIdx (nextIdx a) = a := prevIdx_nextIdx hℓ a
      have h2 : nextIdx (nextIdx a) = b := by rw [← hba, nextIdx_prevIdx hℓ]
      exact ⟨by rwa [h1], by rwa [h2]⟩
    · rintro ⟨hp, hn⟩
      exact ⟨⟨prevIdx i, hp, nextIdx_prevIdx hℓ i⟩, ⟨nextIdx i, hn, prevIdx_nextIdx hℓ i⟩⟩
  have hcard_pm : (Np ∪ Nm).card + S_idx.card = 2 * Nv.card := by
    have h1 := Finset.card_union_add_card_inter Np Nm
    rw [hNp_card, hNm_card, hinter] at h1; omega
  have hcard_all : (Nv ∪ Np ∪ Nm).card + S_idx.card = 3 * Nv.card := by
    rw [Finset.union_assoc, Finset.card_union_of_disjoint hdisj_union]; omega
  have hTC_add : T_C.card + (Nv ∪ Np ∪ Nm).card = ℓ := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Nv ∪ Np ∪ Nm))
    simpa [T_C, Np, Nm, Finset.card_univ, Fintype.card_fin] using h1
  omega

/-- **Nearest Counterclockwise Element in `Nv`**:
Given a nonempty subset `Nv ⊆ Fin ℓ` and `k : Fin ℓ`, `segStart Nv hne k` is the unique `a ∈ Nv`
minimizing `cycDist a k`. -/
noncomputable def segStart {ℓ : ℕ} (Nv : Finset (Fin ℓ)) (hne : Nv.Nonempty) (k : Fin ℓ) : Fin ℓ :=
  Classical.choose (Finset.exists_min_image Nv (fun a => cycDist a k) hne)

lemma segStart_mem {ℓ : ℕ} (Nv : Finset (Fin ℓ)) (hne : Nv.Nonempty) (k : Fin ℓ) :
    segStart Nv hne k ∈ Nv :=
  (Classical.choose_spec (Finset.exists_min_image Nv (fun a => cycDist a k) hne)).1

lemma segStart_min {ℓ : ℕ} (Nv : Finset (Fin ℓ)) (hne : Nv.Nonempty) (k : Fin ℓ) :
    ∀ b ∈ Nv, cycDist (segStart Nv hne k) k ≤ cycDist b k :=
  (Classical.choose_spec (Finset.exists_min_image Nv (fun a => cycDist a k) hne)).2

lemma segStart_of_mem {ℓ : ℕ} (Nv : Finset (Fin ℓ)) (hne : Nv.Nonempty) {a : Fin ℓ} (ha : a ∈ Nv) :
    segStart Nv hne a = a := by
  have hle := segStart_min Nv hne a a ha
  rw [cycDist_self] at hle
  exact (cycDist_eq_zero_iff _ _).mp (Nat.eq_zero_of_le_zero hle)

lemma segStart_nextIdx_of_mem {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (Nv : Finset (Fin ℓ)) (hne : Nv.Nonempty)
    {a : Fin ℓ} (ha : a ∈ Nv) (hnot : nextIdx a ∉ Nv) :
    segStart Nv hne (nextIdx a) = a := by
  have hda : cycDist a (nextIdx a) = 1 := by
    have := cycDist_nextIdx_right hℓ a a (nextIdx_ne_self hℓ a); rwa [cycDist_self] at this
  have hle := segStart_min Nv hne (nextIdx a) a ha
  have hne0 : segStart Nv hne (nextIdx a) ≠ nextIdx a := fun h => hnot (h ▸ segStart_mem Nv hne _)
  have hpos : 1 ≤ cycDist (segStart Nv hne (nextIdx a)) (nextIdx a) := by
    by_contra h0; exact hne0 ((cycDist_eq_zero_iff _ _).mp (by omega))
  have heq1 : cycDist (segStart Nv hne (nextIdx a)) (nextIdx a) = 1 := by omega
  have hda_sym : cycDist (nextIdx a) a = ℓ - 1 := by
    have := cycDist_add_symm a (nextIdx a) (nextIdx_ne_self hℓ a).symm; omega
  have hs_sym : cycDist (nextIdx a) (segStart Nv hne (nextIdx a)) = ℓ - 1 := by
    have := cycDist_add_symm (segStart Nv hne (nextIdx a)) (nextIdx a) hne0; omega
  exact cycDist_eq_of_eq_mod (hs_sym.trans hda_sym.symm)

lemma segStart_nextIdx_of_not_mem {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (Nv : Finset (Fin ℓ)) (hne : Nv.Nonempty)
    {k : Fin ℓ} (hk : nextIdx k ∉ Nv) :
    segStart Nv hne (nextIdx k) = segStart Nv hne k := by
  have ha : segStart Nv hne k ∈ Nv := segStart_mem Nv hne k
  have hb : segStart Nv hne (nextIdx k) ∈ Nv := segStart_mem Nv hne (nextIdx k)
  have hb_ne_nk : segStart Nv hne (nextIdx k) ≠ nextIdx k := fun h => hk (h ▸ hb)
  have ha_ne_nk : segStart Nv hne k ≠ nextIdx k := fun h => hk (h ▸ ha)
  have h1 : cycDist (segStart Nv hne k) (nextIdx k) = cycDist (segStart Nv hne k) k + 1 :=
    cycDist_nextIdx_right hℓ _ k ha_ne_nk.symm
  have h2 : cycDist (segStart Nv hne (nextIdx k)) (nextIdx k) = cycDist (segStart Nv hne (nextIdx k)) k + 1 :=
    cycDist_nextIdx_right hℓ _ k hb_ne_nk.symm
  have hle1 : cycDist (segStart Nv hne k) k ≤ cycDist (segStart Nv hne (nextIdx k)) k :=
    segStart_min Nv hne k _ hb
  have hle2 : cycDist (segStart Nv hne (nextIdx k)) (nextIdx k) ≤ cycDist (segStart Nv hne k) (nextIdx k) :=
    segStart_min Nv hne (nextIdx k) _ ha
  have heq : cycDist (segStart Nv hne k) k = cycDist (segStart Nv hne (nextIdx k)) k := by omega
  by_cases hak : segStart Nv hne k = k
  · rw [hak, cycDist_self] at heq
    exact ((cycDist_eq_zero_iff _ k).mp heq.symm).trans hak.symm
  · have hbk : segStart Nv hne (nextIdx k) ≠ k := fun h => by
      rw [h, cycDist_self] at heq; exact hak ((cycDist_eq_zero_iff _ k).mp heq)
    have hs1 := cycDist_add_symm (segStart Nv hne k) k hak
    have hs2 := cycDist_add_symm (segStart Nv hne (nextIdx k)) k hbk
    exact cycDist_eq_of_eq_mod (by omega : cycDist k (segStart Nv hne (nextIdx k)) = cycDist k (segStart Nv hne k))

lemma segStart_prevIdx_of_not_mem {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (Nv : Finset (Fin ℓ)) (hne : Nv.Nonempty)
    {k : Fin ℓ} (hk : k ∉ Nv) :
    segStart Nv hne (prevIdx k) = segStart Nv hne k := by
  have h := segStart_nextIdx_of_not_mem hℓ Nv hne (k := prevIdx k) (by rwa [nextIdx_prevIdx hℓ])
  rw [nextIdx_prevIdx hℓ] at h; exact h.symm

lemma erase_nonempty_of_two_le {ℓ : ℕ} (Nv : Finset (Fin ℓ)) (h2 : 2 ≤ Nv.card) (a : Fin ℓ) :
    (Nv.erase a).Nonempty := Finset.card_pos.mp (by
  by_cases ha : a ∈ Nv
  · rw [Finset.card_erase_of_mem ha]; omega
  · rw [Finset.erase_eq_of_notMem ha]; omega)

/-- Nearest clockwise neighbor in `Nv` strictly after `a`. -/
noncomputable def nextNbr {ℓ : ℕ} (Nv : Finset (Fin ℓ)) (h2 : 2 ≤ Nv.card) (a : Fin ℓ) : Fin ℓ :=
  Classical.choose (Finset.exists_min_image (Nv.erase a) (fun b => cycDist a b) (erase_nonempty_of_two_le Nv h2 a))

lemma nextNbr_mem {ℓ : ℕ} (Nv : Finset (Fin ℓ)) (h2 : 2 ≤ Nv.card) (a : Fin ℓ) :
    nextNbr Nv h2 a ∈ Nv :=
  (Finset.mem_erase.mp (Classical.choose_spec
    (Finset.exists_min_image (Nv.erase a) (fun b => cycDist a b) (erase_nonempty_of_two_le Nv h2 a))).1).2

lemma nextNbr_ne {ℓ : ℕ} (Nv : Finset (Fin ℓ)) (h2 : 2 ≤ Nv.card) (a : Fin ℓ) :
    nextNbr Nv h2 a ≠ a :=
  (Finset.mem_erase.mp (Classical.choose_spec
    (Finset.exists_min_image (Nv.erase a) (fun b => cycDist a b) (erase_nonempty_of_two_le Nv h2 a))).1).1

lemma nextNbr_min {ℓ : ℕ} (Nv : Finset (Fin ℓ)) (h2 : 2 ≤ Nv.card) (a : Fin ℓ) :
    ∀ b ∈ Nv, b ≠ a → cycDist a (nextNbr Nv h2 a) ≤ cycDist a b := fun b hb hba =>
  (Classical.choose_spec
    (Finset.exists_min_image (Nv.erase a) (fun b => cycDist a b) (erase_nonempty_of_two_le Nv h2 a))).2 b
    (Finset.mem_erase.mpr ⟨hba, hb⟩)

omit [Fintype W] in
/-- **3-block cycle splice for Hoa Lemma 5 Case 1**:
Given `u = nextIdx a`, `w = nextIdx u` (2-segment!), `v2 = nextIdx w`,
and `b ∈ Nv` with `b ∉ {u, w, v2}` and `H.Adj (C.f u) (C.f (prevIdx b))`:
produces a cycle `C'` of length `ℓ` avoiding `C.f w`! (Works for BOTH `b = a` and `b ≠ a`!) -/
lemma hoa5_cycle_avoiding_wi {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) {v : W} (hv : v ∉ C.verts)
    {a b : Fin ℓ} (hvb : H.Adj v (C.f b))
    (hva3 : H.Adj v (C.f (nextIdx (nextIdx (nextIdx a)))))
    (hadj : H.Adj (C.f (nextIdx a)) (C.f (prevIdx b)))
    (h4 : 4 ≤ ℓ)
    (hb_ne_u : b ≠ nextIdx a)
    (hb_ne_w : b ≠ nextIdx (nextIdx a)) (hb_ne_v2 : b ≠ nextIdx (nextIdx (nextIdx a))) :
    ∃ C' : CycleVec H ℓ, C.f (nextIdx (nextIdx a)) ∉ C'.verts := by
  have hℓ := C.hm
  let u := nextIdx a
  let w := nextIdx u
  let v2 := nextIdx w
  let wj := prevIdx b
  have hdb_u : cycDist b u = cycDist b a + 1 := cycDist_nextIdx_right hℓ b a hb_ne_u.symm
  have hdb_w : cycDist b w = cycDist b u + 1 := cycDist_nextIdx_right hℓ b u hb_ne_w.symm
  have hdb_v2 : cycDist b v2 = cycDist b w + 1 := cycDist_nextIdx_right hℓ b w hb_ne_v2.symm
  have hlt_v2 := cycDist_lt (by omega : 0 < ℓ) b v2
  have hdb_wj : cycDist b wj = ℓ - 1 := by
    have hwb : cycDist wj b = 1 := by
      have := cycDist_nextIdx_right hℓ wj wj (nextIdx_ne_self hℓ wj)
      rw [cycDist_self, nextIdx_prevIdx hℓ] at this; exact this
    have := cycDist_add_symm wj b (prevIdx_ne_self hℓ b); omega
  let p1 := arcFwd C b u
  let p2 := arcRev C wj v2
  let L : List W := [v] ++ p1 ++ p2
  have hne1 : p1 ≠ [] := by intro h; have := congrArg List.length h; simp [p1, arcFwd_length] at this
  have hne2 : p2 ≠ [] := by intro h; have := congrArg List.length h; simp [p2, arcRev_length] at this
  have ht2 := cycDist_add_of_le b v2 wj (by omega)
  have hlenL : L.length = ℓ := by
    simp only [L, p1, p2, List.length_append, List.length_singleton, arcFwd_length, arcRev_length]; omega
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL; omega
  have hnodupL : L.Nodup := by
    have heq : L = ([[v], p1, p2]).flatten := by simp [L, List.append_assoc]
    rw [heq]
    apply nodup_concat_of_pairwise_disj
    · intro B hB; simp at hB
      rcases hB with rfl | rfl | rfl
      · exact List.nodup_singleton v
      · exact arcFwd_nodup C _ _
      · exact arcRev_nodup C _ _
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      refine ⟨⟨not_mem_of_in_interval C hv (arcFwd_in_interval C (base := b) (by rw [cycDist_self]; exact Nat.zero_le _)),
               not_mem_of_in_interval C hv (arcRev_in_interval C (base := b) (by omega))⟩,
              disj_of_cycDist_intervals C
                (arcFwd_in_interval C (base := b) (by rw [cycDist_self]; exact Nat.zero_le _))
                (arcRev_in_interval C (base := b) (by omega)) (by omega), fun _ h => False.elim h⟩
  have hc1 : ([v] ++ p1).IsChain H.Adj :=
    isChain_append_of_adj (List.isChain_singleton v) (arcFwd_isChain C _ _)
      (List.cons_ne_nil _ _) hne1 (by simp [p1, arcFwd_head]; exact hvb)
  have hcL : L.IsChain H.Adj :=
    isChain_append_of_adj hc1 (arcRev_isChain C _ _)
      (by simp) hne2 (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [p1, p2, arcFwd_getLast, arcRev_head]; exact hadj)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f v2 := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne2]; exact arcRev_getLast C _ _
    have hhead : L.head hneL = v := by dsimp only [L]; simp
    rw [hlast, hhead]; exact hva3.symm
  let C0 := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
  let C' : CycleVec H ℓ :=
    { hm := by rw [← hlenL]; exact C0.hm
      f := fun i => C0.f (Fin.cast hlenL.symm i)
      inj := fun i j hij => Fin.ext (by
        have h := C0.inj hij
        have := congrArg Fin.val h; simpa using this)
      adj := fun i => by
        have h := C0.adj (Fin.cast hlenL.symm i)
        convert h using 2
        apply Fin.ext; simp [hlenL] }
  refine ⟨C', fun hmem => ?_⟩
  obtain ⟨i, hi⟩ := C'.mem_verts.mp hmem
  have hwinL : C.f w ∈ L := by
    change C0.f (Fin.cast hlenL.symm i) = C.f w at hi
    rw [← hi]; exact List.get_mem L _
  simp only [L, List.mem_append, List.mem_singleton] at hwinL
  rcases hwinL with (hwv | hwp1) | hwp2
  · exact hv (hwv ▸ C.mem_verts.mpr ⟨w, rfl⟩)
  · obtain ⟨k, hk, hlo, hhi⟩ := arcFwd_in_interval C (base := b) (by rw [cycDist_self]; exact Nat.zero_le _) (C.f w) hwp1
    have := C.inj hk; subst this; omega
  · obtain ⟨k, hk, hlo, hhi⟩ := arcRev_in_interval C (base := b) (by omega) (C.f w) hwp2
    have := C.inj hk; subst this; omega

/-- **Hoa (1998) Lemma 5 (Full 0-Sorry Theorem)**:
Let `H` be a 1-tough graph on `n` vertices with `σ₃(H) ≥ sig3 ≥ n`.
Let `C` be a longest cycle of length `ℓ` and `v ∉ C.verts` such that:
- `hmax_deg`: for EVERY longest cycle `C'` of length `ℓ` and EVERY `w ∉ C'.verts`, `H.degree w ≤ H.degree v`;
- `hdom`: `C` is a dominating cycle;
- `hdegv`: `2 ≤ H.degree v`;
- `hdeg_lo`: `sig3 ≤ 3 * H.degree v` and `hdeg_hi`: `3 * H.degree v ≤ sig3 + 2`.
Then **`∃ u₁ ∈ S_idx, H.degree (C.f u₁) = H.degree v`**! -/
theorem hoa_lemma5_max_deg_1seg (H : SimpleGraph W) [DecidableRel H.Adj]
    (htough : IsOneTough H)
    {ℓ sig3 : ℕ} (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    (hdom : ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ H.Adj x y)
    (hsig3_ge_n : Fintype.card W ≤ sig3)
    (hsigma3 : ∀ x y z : W, x ≠ y → x ≠ z → y ≠ z →
      ¬ H.Adj x y → ¬ H.Adj x z → ¬ H.Adj y z →
      sig3 ≤ H.degree x + H.degree y + H.degree z)
    {v : W} (hv : v ∉ C.verts)
    (hmax_deg : ∀ (C' : CycleVec H ℓ) (w : W), w ∉ C'.verts → H.degree w ≤ H.degree v)
    (hdegv : 2 ≤ H.degree v)
    (hdeg_lo : sig3 ≤ 3 * H.degree v) (hdeg_hi : 3 * H.degree v ≤ sig3 + 2) :
    let S_idx := Finset.univ.filter (fun i : Fin ℓ => H.Adj v (C.f (prevIdx i)) ∧ H.Adj v (C.f (nextIdx i)))
    ∃ u₁ ∈ S_idx, H.degree (C.f u₁) = H.degree v := by
  intro S_idx
  have hℓ := C.hm
  have hsigma3_n : ∀ x y z : W, x ≠ y → x ≠ z → y ≠ z →
      ¬ H.Adj x y → ¬ H.Adj x z → ¬ H.Adj y z →
      Fintype.card W ≤ H.degree x + H.degree y + H.degree z := fun x y z h1 h2 h3 h4 h5 h6 =>
    hsig3_ge_n.trans (hsigma3 x y z h1 h2 h3 h4 h5 h6)
  let Nv := Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))
  let T_C := Finset.univ \ (Nv ∪ Nv.image nextIdx ∪ Nv.image prevIdx)
  have hNv_card : Nv.card = H.degree v := by
    rw [← H.card_neighborFinset_eq_degree]
    have hbij : Nv.image C.f = H.neighborFinset v := by
      ext w
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, H.mem_neighborFinset, Nv]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hvw
        have hwC : w ∈ C.verts := by by_contra hnot; exact hdom v hv w hnot hvw
        obtain ⟨a, rfl⟩ := C.mem_verts.mp hwC
        exact ⟨a, hvw, rfl⟩
    rw [← hbij, Finset.card_image_of_injective _ C.inj]
  have hid : ℓ + S_idx.card = 3 * Nv.card + T_C.card := by
    convert hoa_len_identity C hmax hv
  have hℓ_lt_n : ℓ + 1 ≤ Fintype.card W := by
    have hc := Finset.card_le_card (Finset.subset_univ (insert v C.verts))
    rw [Finset.card_insert_of_notMem hv, C.card_verts, Finset.card_univ] at hc; exact hc
  have hS_deg_le : ∀ u ∈ S_idx, H.degree (C.f u) ≤ H.degree v := fun u hu => by
    have ⟨hpi, hni⟩ := (Finset.mem_filter.mp hu).2
    exact hmax_deg (C.swapAt v hv u hpi.symm hni) (C.f u) (C.not_mem_swapAt_verts v hv u hpi.symm hni)
  by_contra hnone
  push Not at hnone
  have hS_deg_lt : ∀ u ∈ S_idx, H.degree (C.f u) ≤ H.degree v - 1 := fun u hu => by
    have h1 := hS_deg_le u hu; have h2 := hnone u hu; omega
  have hS_pos : 1 ≤ S_idx.card := by omega
  have hL4_next := hoa_lemma4_indep H C hmax hdom hsigma3_n hv hdegv
  have hL4_prev := hoa_lemma4_indep_prev H C hmax hdom hsigma3_n hv hdegv
  have hS_indep : ∀ u₁ ∈ S_idx, ∀ u₂ ∈ S_idx, ¬ H.Adj (C.f u₁) (C.f u₂) := fun u₁ hu₁ u₂ hu₂ => by
    have hm1 : C.f u₁ ∈ (Finset.univ \ C.verts) ∪
        (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))).image (fun a => C.f (nextIdx a)) ∪
        (Finset.univ.filter (fun b : Fin ℓ => ∃ i ∈ S_idx, H.Adj (C.f i) (C.f b))).image (fun b => C.f (nextIdx b)) :=
      Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨prevIdx u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu₁).2.1⟩, by rw [nextIdx_prevIdx hℓ]⟩))
    have hm2 : C.f u₂ ∈ (Finset.univ \ C.verts) ∪
        (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))).image (fun a => C.f (nextIdx a)) ∪
        (Finset.univ.filter (fun b : Fin ℓ => ∃ i ∈ S_idx, H.Adj (C.f i) (C.f b))).image (fun b => C.f (nextIdx b)) :=
      Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨prevIdx u₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu₂).2.1⟩, by rw [nextIdx_prevIdx hℓ]⟩))
    exact hL4_next _ hm1 _ hm2
  have hv_not_S : ∀ u ∈ S_idx, v ≠ C.f u ∧ ¬ H.Adj v (C.f u) := fun u hu =>
    ⟨fun h => hv (h ▸ C.mem_verts.mpr ⟨u, rfl⟩),
     fun hadj => max_cycle_no_consec_nbr C hmax hv (prevIdx u) (Finset.mem_filter.mp hu).2.1 (by rwa [nextIdx_prevIdx hℓ])⟩
  by_cases hs1 : S_idx.card = 1
  · have htC0 : T_C.card = 0 := by omega
    have hTC_empty : T_C = ∅ := Finset.card_eq_zero.mp htC0
    have hmem_all : ∀ k : Fin ℓ, k ∈ Nv ∪ Nv.image nextIdx ∪ Nv.image prevIdx := fun k => by
      by_contra hnot
      have h1 : k ∈ T_C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hnot⟩
      rw [hTC_empty] at h1; exact Finset.notMem_empty k h1
    obtain ⟨u₁, hu₁S⟩ := Finset.card_eq_one.mp hs1
    have hu₁_mem : u₁ ∈ S_idx := hu₁S ▸ Finset.mem_singleton_self u₁
    have hNv_ne : Nv.Nonempty := Finset.card_pos.mp (by omega)
    let T : Finset W := Nv.image C.f
    have hT_card : T.card = Nv.card := Finset.card_image_of_injective _ C.inj
    have hT_ne : T.Nonempty := hNv_ne.image C.f
    have eNv : Nv ≃ Fin T.card := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT_card])
    let f : {w : W // w ∉ T} → Fin (T.card + 1) := fun x =>
      if hxC : x.1 ∈ C.verts then
        let k := Classical.choose (C.mem_verts.mp hxC)
        (eNv ⟨segStart Nv hNv_ne k, segStart_mem Nv hNv_ne k⟩).succ
      else 0
    have hsurj : Function.Surjective f := fun c => by
      refine Fin.cases ?_ ?_ c
      · refine ⟨⟨v, fun hvT => by
          obtain ⟨a, _, heq⟩ := Finset.mem_image.mp hvT
          exact hv (heq ▸ C.mem_verts.mpr ⟨a, rfl⟩)⟩, ?_⟩
        dsimp only [f]; rw [dif_neg hv]
      · intro r
        let a := (eNv.symm r).1
        have ha : a ∈ Nv := (eNv.symm r).2
        have hna_not_Nv : nextIdx a ∉ Nv := fun h =>
          max_cycle_no_consec_nbr C hmax hv a (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp h).2
        have hna_not_T : C.f (nextIdx a) ∉ T := fun hT => by
          obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hT
          exact hna_not_Nv (C.inj heq ▸ hb)
        refine ⟨⟨C.f (nextIdx a), hna_not_T⟩, ?_⟩
        have hmemC : C.f (nextIdx a) ∈ C.verts := C.mem_verts.mpr ⟨nextIdx a, rfl⟩
        dsimp only [f]; rw [dif_pos hmemC]
        have hk : Classical.choose (C.mem_verts.mp hmemC) = nextIdx a :=
          C.inj (Classical.choose_spec (C.mem_verts.mp hmemC))
        have hseg : segStart Nv hNv_ne (Classical.choose (C.mem_verts.mp hmemC)) = a := by
          rw [hk]; exact segStart_nextIdx_of_mem hℓ Nv hNv_ne ha hna_not_Nv
        apply congrArg Fin.succ
        calc eNv ⟨segStart Nv hNv_ne (Classical.choose (C.mem_verts.mp hmemC)), _⟩
            = eNv (eNv.symm r) := congrArg eNv (Subtype.ext hseg)
          _ = r := eNv.apply_symm_apply r
    obtain ⟨x, y, hxy, hfne⟩ := htough T hT_ne f hsurj
    have hout_no : ∀ w ∉ C.verts, ∀ k ∉ Nv, ¬ H.Adj w (C.f k) := fun w hw k hk => by
      rcases Finset.mem_union.mp (hmem_all k) with hk1 | hkm
      · rcases Finset.mem_union.mp hk1 with hkN | hkp
        · exact absurd hkN hk
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hkp
          exact bmsv_lemma8_no_out_to_succ H C hmax hdom hsigma3_n hv hdegv hw (Finset.mem_filter.mp ha).2
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hkm
        exact hL4_prev w (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw⟩)))
          _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
    have hxC : x.1 ∈ C.verts := by
      by_contra hxout
      by_cases hyC : y.1 ∈ C.verts
      · obtain ⟨q, hq⟩ := C.mem_verts.mp hyC
        exact hout_no x.1 hxout q (fun h => y.2 (Finset.mem_image.mpr ⟨q, h, hq⟩)) (hq.symm ▸ hxy)
      · exact hdom x.1 hxout y.1 hyC hxy
    have hyC : y.1 ∈ C.verts := by
      by_contra hyout
      obtain ⟨p, hp⟩ := C.mem_verts.mp hxC
      exact hout_no y.1 hyout p (fun h => x.2 (Finset.mem_image.mpr ⟨p, h, hp⟩)) (hp.symm ▸ hxy.symm)
    obtain ⟨p, hp⟩ := C.mem_verts.mp hxC
    obtain ⟨q, hq⟩ := C.mem_verts.mp hyC
    have hp_not_Nv : p ∉ Nv := fun h => x.2 (Finset.mem_image.mpr ⟨p, h, hp⟩)
    have hq_not_Nv : q ∉ Nv := fun h => y.2 (Finset.mem_image.mpr ⟨q, h, hq⟩)
    have hseg_ne : segStart Nv hNv_ne p ≠ segStart Nv hNv_ne q := by
      intro heq; apply hfne; dsimp only [f]; rw [dif_pos hxC, dif_pos hyC]
      have hkp : Classical.choose (C.mem_verts.mp hxC) = p := C.inj ((Classical.choose_spec (C.mem_verts.mp hxC)).trans hp.symm)
      have hkq : Classical.choose (C.mem_verts.mp hyC) = q := C.inj ((Classical.choose_spec (C.mem_verts.mp hyC)).trans hq.symm)
      simp only [hkp, hkq, heq]
    have hp_pm : p ∈ Nv.image nextIdx ∨ p ∈ Nv.image prevIdx := by
      rcases Finset.mem_union.mp (hmem_all p) with h1 | h2
      · rcases Finset.mem_union.mp h1 with hN | hP
        · exact absurd hN hp_not_Nv
        · exact Or.inl hP
      · exact Or.inr h2
    have hq_pm : q ∈ Nv.image nextIdx ∨ q ∈ Nv.image prevIdx := by
      rcases Finset.mem_union.mp (hmem_all q) with h1 | h2
      · rcases Finset.mem_union.mp h1 with hN | hP
        · exact absurd hN hq_not_Nv
        · exact Or.inl hP
      · exact Or.inr h2
    have hcross : ∃ a b : Fin ℓ, a ∈ Nv ∧ b ∈ Nv ∧
        segStart Nv hNv_ne (nextIdx a) ≠ segStart Nv hNv_ne (prevIdx b) ∧
        H.Adj (C.f (nextIdx a)) (C.f (prevIdx b)) := by
      rcases hp_pm with hpp | hpm <;> rcases hq_pm with hqp | hqm
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpp
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hqp
        exact absurd (hp.symm ▸ hq.symm ▸ hxy) (hL4_next _
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩))) _
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))))
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpp
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hqm
        exact ⟨a, b, ha, hb, hseg_ne, hp.symm ▸ hq.symm ▸ hxy⟩
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hpm
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hqp
        exact ⟨a, b, ha, hb, hseg_ne.symm, (hp.symm ▸ hq.symm ▸ hxy).symm⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpm
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hqm
        exact absurd (hp.symm ▸ hq.symm ▸ hxy) (hL4_prev _
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩))) _
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))))
    obtain ⟨a, b, ha, hb, hseg_ab, hadj_ab⟩ := hcross
    have hva : H.Adj v (C.f a) := (Finset.mem_filter.mp ha).2
    have hvb : H.Adj v (C.f b) := (Finset.mem_filter.mp hb).2
    have hna_not_Nm : nextIdx a ∉ Nv.image prevIdx := fun h => by
      obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp h
      exact hL4_prev _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨c, hc, congrArg C.f hce⟩))) _
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))) hadj_ab
    have hna_not_Nv : nextIdx a ∉ Nv := fun h => max_cycle_no_consec_nbr C hmax hv a hva (Finset.mem_filter.mp h).2
    have hnna_not_Nv : nextIdx (nextIdx a) ∉ Nv := fun h =>
      hna_not_Nm (Finset.mem_image.mpr ⟨nextIdx (nextIdx a), h, prevIdx_nextIdx hℓ _⟩)
    have hnna_not_Np : nextIdx (nextIdx a) ∉ Nv.image nextIdx := fun h => by
      obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp h
      exact hna_not_Nv (nextIdx_injective hℓ heq ▸ hc)
    have hnna_in_Nm : nextIdx (nextIdx a) ∈ Nv.image prevIdx := by
      rcases Finset.mem_union.mp (hmem_all (nextIdx (nextIdx a))) with h1 | h2
      · rcases Finset.mem_union.mp h1 with hN | hP
        · exact absurd hN hnna_not_Nv
        · exact absurd hP hnna_not_Np
      · exact h2
    obtain ⟨v2, hv2_mem, hv2_eq⟩ := Finset.mem_image.mp hnna_in_Nm
    have hv2_is : v2 = nextIdx (nextIdx (nextIdx a)) := by rw [← nextIdx_prevIdx hℓ v2, hv2_eq]
    have hva3 : H.Adj v (C.f (nextIdx (nextIdx (nextIdx a)))) := hv2_is ▸ (Finset.mem_filter.mp hv2_mem).2
    have hb_ne_u : b ≠ nextIdx a := fun h => hna_not_Nv (h ▸ hb)
    have hb_ne_w : b ≠ nextIdx (nextIdx a) := fun h => hnna_not_Nv (h ▸ hb)
    have hb_ne_v2 : b ≠ nextIdx (nextIdx (nextIdx a)) := fun h => by
      apply hseg_ab
      rw [segStart_nextIdx_of_mem hℓ Nv hNv_ne ha hna_not_Nv, h, prevIdx_nextIdx hℓ,
          segStart_nextIdx_of_not_mem hℓ Nv hNv_ne hnna_not_Nv,
          segStart_nextIdx_of_mem hℓ Nv hNv_ne ha hna_not_Nv]
    obtain ⟨C', hw_not_C'⟩ := hoa5_cycle_avoiding_wi C hv hvb hva3 hadj_ab (by omega) hb_ne_u hb_ne_w hb_ne_v2
    have hdeg_wi : H.degree (C.f (nextIdx (nextIdx a))) ≤ H.degree v := hmax_deg C' _ hw_not_C'
    have hwi_ne_v : v ≠ C.f (nextIdx (nextIdx a)) := fun h => hv (h ▸ C.mem_verts.mpr ⟨_, rfl⟩)
    have hwi_not_adj_v : ¬ H.Adj v (C.f (nextIdx (nextIdx a))) := fun h => hnna_not_Nv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hu1_ne_wi : C.f u₁ ≠ C.f (nextIdx (nextIdx a)) := fun h => by
      have heq : u₁ = nextIdx (nextIdx a) := C.inj h
      exact hna_not_Nv (by rw [← prevIdx_nextIdx hℓ (nextIdx a), ← heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu₁_mem).2.1⟩)
    have hu1_not_adj_wi : ¬ H.Adj (C.f u₁) (C.f (nextIdx (nextIdx a))) := by
      have hm1 : C.f u₁ ∈ (Finset.univ \ C.verts) ∪
          (Finset.univ.filter (fun x : Fin ℓ => H.Adj v (C.f x))).image (fun x => C.f (prevIdx x)) ∪
          (Finset.univ.filter (fun b : Fin ℓ => ∃ i ∈ S_idx, H.Adj (C.f i) (C.f b))).image (fun b => C.f (prevIdx b)) :=
        Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨nextIdx u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu₁_mem).2.2⟩, by rw [prevIdx_nextIdx hℓ]⟩))
      have hm2 : C.f (nextIdx (nextIdx a)) ∈ (Finset.univ \ C.verts) ∪
          (Finset.univ.filter (fun x : Fin ℓ => H.Adj v (C.f x))).image (fun x => C.f (prevIdx x)) ∪
          (Finset.univ.filter (fun b : Fin ℓ => ∃ i ∈ S_idx, H.Adj (C.f i) (C.f b))).image (fun b => C.f (prevIdx b)) :=
        Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨nextIdx (nextIdx (nextIdx a)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva3⟩, by rw [prevIdx_nextIdx hℓ]⟩))
      exact hL4_prev _ hm1 _ hm2
    have hsum := hsigma3 v (C.f u₁) (C.f (nextIdx (nextIdx a)))
      (hv_not_S u₁ hu₁_mem).1 hwi_ne_v hu1_ne_wi
      (hv_not_S u₁ hu₁_mem).2 hwi_not_adj_v hu1_not_adj_wi
    have h1 := hS_deg_lt u₁ hu₁_mem
    omega
  · by_cases hs2 : S_idx.card = 2
    · obtain ⟨u₁, u₂, hne12, hpair⟩ := Finset.card_eq_two.mp hs2
      have hu₁ : u₁ ∈ S_idx := hpair ▸ Finset.mem_insert_self _ _
      have hu₂ : u₂ ∈ S_idx := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hsum := hsigma3 v (C.f u₁) (C.f u₂) (hv_not_S u₁ hu₁).1 (hv_not_S u₂ hu₂).1
        (fun h => hne12 (C.inj h)) (hv_not_S u₁ hu₁).2 (hv_not_S u₂ hu₂).2 (hS_indep u₁ hu₁ u₂ hu₂)
      have h1 := hS_deg_lt u₁ hu₁; have h2 := hS_deg_lt u₂ hu₂
      omega
    · have hs3 : 3 ≤ S_idx.card := by omega
      obtain ⟨T3, hT3_sub, hT3_card⟩ := Finset.exists_subset_card_eq hs3
      obtain ⟨u₁, u₂, u₃, h12, h13, h23, hT3_eq⟩ := Finset.card_eq_three.mp hT3_card
      have hu₁ : u₁ ∈ S_idx := hT3_sub (hT3_eq ▸ Finset.mem_insert_self _ _)
      have hu₂ : u₂ ∈ S_idx := hT3_sub (hT3_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hu₃ : u₃ ∈ S_idx := hT3_sub (hT3_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hsum := hsigma3 (C.f u₁) (C.f u₂) (C.f u₃) (fun h => h12 (C.inj h)) (fun h => h13 (C.inj h))
        (fun h => h23 (C.inj h)) (hS_indep u₁ hu₁ u₂ hu₂) (hS_indep u₁ hu₁ u₃ hu₃) (hS_indep u₂ hu₂ u₃ hu₃)
      have h1 := hS_deg_lt u₁ hu₁; have h2 := hS_deg_lt u₂ hu₂; have h3 := hS_deg_lt u₃ hu₃
      omega

end WOWII190
