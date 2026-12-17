import WOWII190.HoaLemma6
import WOWII190.JoinTough

namespace WOWII190

open SimpleGraph Finset Classical

variable {W : Type*} [Fintype W] [DecidableEq W]

section BMSV5Part1

/-- An internal path in `K` (disjoint from `C.verts`) connecting `C.f a` to `C.f b` with at least `m` vertices in `K`. -/
def HasKPath (H : SimpleGraph W) {ℓ : ℕ} (C : CycleVec H ℓ) (K : Finset W)
    (m : ℕ) (a b : Fin ℓ) : Prop :=
  ∃ P : List W, ∃ hne : P ≠ [], m ≤ P.length ∧ P.Nodup ∧ P.IsChain H.Adj ∧
    (∀ z ∈ P, z ∈ K) ∧ H.Adj (C.f a) (P.head hne) ∧ H.Adj (P.getLast hne) (C.f b)

omit [Fintype W] [DecidableEq W] in
lemma HasKPath.symm {H : SimpleGraph W} {ℓ : ℕ} {C : CycleVec H ℓ} {K : Finset W}
    {m : ℕ} {a b : Fin ℓ} (h : HasKPath H C K m a b) : HasKPath H C K m b a := by
  obtain ⟨P, hne, hlen, hnd, hch, hmem, hhd, hlt⟩ := h
  have hne' : P.reverse ≠ [] := by simp [hne]
  refine ⟨P.reverse, hne', by simpa using hlen, List.nodup_reverse.mpr hnd, ?_, ?_, ?_, ?_⟩
  · exact List.isChain_reverse.mpr (hch.imp (fun _ _ h => h.symm))
  · intro z hz; exact hmem z (List.mem_reverse.mp hz)
  · rw [List.head_reverse]; exact hlt.symm
  · rw [List.getLast_reverse]; exact hhd.symm

/-- An `r`-vertex (BMSV L507): `x ∉ A_idx`, `segStart A_idx hne x = r`, and `H.Adj (C.f (nextIdx r)) (C.f (nextIdx x))`. -/
def IsSegVertex (H : SimpleGraph W) {ℓ : ℕ} (C : CycleVec H ℓ) (A_idx : Finset (Fin ℓ))
    (hne : A_idx.Nonempty) (r x : Fin ℓ) : Prop :=
  x ∉ A_idx ∧ segStart A_idx hne x = r ∧ H.Adj (C.f (nextIdx r)) (C.f (nextIdx x))

omit [Fintype W] [DecidableEq W] in
lemma isSegVertex_nextIdx {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) (A_idx : Finset (Fin ℓ))
    (hne : A_idx.Nonempty) {r : Fin ℓ} (hr : r ∈ A_idx) (hnr : nextIdx r ∉ A_idx) :
    IsSegVertex H C A_idx hne r (nextIdx r) :=
  ⟨hnr, segStart_nextIdx_of_mem C.hm A_idx hne hr hnr, C.adj (nextIdx r)⟩

omit [Fintype W] [DecidableEq W] in
lemma walk_to_nodup_chain {H : SimpleGraph W} {x y : W} (p : H.Walk x y) :
    ∃ L : List W, ∃ hne : L ≠ [], L.Nodup ∧ L.IsChain H.Adj ∧
      L.head hne = x ∧ L.getLast hne = y ∧ ∀ z ∈ L, z ∈ p.support := by
  let q := p.toPath
  have hne : q.1.support ≠ [] := SimpleGraph.Walk.support_ne_nil q.1
  refine ⟨q.1.support, hne, q.2.support_nodup, q.1.isChain_adj_support,
    SimpleGraph.Walk.head_support q.1, SimpleGraph.Walk.getLast_support q.1, ?_⟩
  intro z hz
  exact SimpleGraph.Walk.support_toPath_subset_support p hz

omit [Fintype W] [DecidableEq W] in
lemma head_of_eq_append {L P R : List W} (hL : L ≠ []) (hP : P ≠ []) (heq : L = P ++ R) :
    L.head hL = P.head hP := by
  subst heq; exact List.head_append_of_ne_nil hP

omit [Fintype W] in
lemma list_disjoint_of_K {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) {K : Finset W}
    (hK_out : ∀ z ∈ K, z ∉ C.verts) {P L : List W}
    (hPK : ∀ z ∈ P, z ∈ K) (hLC : ∀ z ∈ L, z ∈ C.verts) : List.Disjoint P L :=
  fun z hzP hzL => hK_out z (hPK z hzP) (hLC z hzL)

omit [Fintype W] in
lemma list_disjoint_of_out {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) {Q L : List W}
    (hQ_out : ∀ z ∈ Q, z ∉ C.verts) (hLC : ∀ z ∈ L, z ∈ C.verts) : List.Disjoint Q L :=
  fun z hzQ hzL => hQ_out z hzQ (hLC z hzL)

omit [Fintype W] in
lemma mem_arcFwd_verts {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) (a b : Fin ℓ)
    {z : W} (hz : z ∈ arcFwd C a b) : z ∈ C.verts := by
  obtain ⟨k, rfl, _⟩ := (mem_arcFwd_iff C a b z).mp hz
  exact C.mem_verts.mpr ⟨k, rfl⟩

omit [Fintype W] in
lemma mem_arcRev_verts {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) (a b : Fin ℓ)
    {z : W} (hz : z ∈ arcRev C a b) : z ∈ C.verts :=
  mem_arcFwd_verts C b a (List.mem_reverse.mp hz)

/-- **BMSV Theorem 5 Setup** -/
lemma bmsv5_component_setup (H : SimpleGraph W) [DecidableRel H.Adj]
    (htough : IsOneTough H) {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {a₀ b₀ : W} (ha₀ : a₀ ∉ C.verts) (hb₀ : b₀ ∉ C.verts) (hab₀ : H.Adj a₀ b₀) :
    ∃ K : Finset W,
      2 ≤ K.card ∧
      (∀ z ∈ K, z ∉ C.verts) ∧
      (∀ x ∈ K, ∀ y, H.Adj x y → y ∉ C.verts → y ∈ K) ∧
      (∀ x ∈ K, ∀ y ∈ K, ∃ P : List W, ∃ hne : P ≠ [], P.Nodup ∧ P.IsChain H.Adj ∧
        (∀ z ∈ P, z ∈ K) ∧ P.head hne = x ∧ P.getLast hne = y) ∧
      let A_idx := Finset.univ.filter (fun i : Fin ℓ => ∃ h ∈ K, H.Adj h (C.f i))
      2 ≤ A_idx.card ∧
      (∀ a ∈ A_idx, nextIdx a ∉ A_idx) ∧
      (∃ r ∈ A_idx, ∃ s ∈ A_idx, r ≠ s ∧ HasKPath H C K 2 r s) := by
  have hℓ := C.hm
  let Out : Set W := {w | w ∉ C.verts}
  let Hout := H.induce Out
  let a₀' : Out := ⟨a₀, ha₀⟩
  let b₀' : Out := ⟨b₀, hb₀⟩
  let K : Finset W := Finset.univ.filter (fun w : W => ∃ hw : w ∉ C.verts, Hout.Reachable a₀' ⟨w, hw⟩)
  have ha₀K : a₀ ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀, SimpleGraph.Reachable.refl a₀'⟩
  have hb₀K : b₀ ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₀, SimpleGraph.Adj.reachable hab₀⟩
  have hK_ge2 : 2 ≤ K.card := by
    have hsub : ({a₀, b₀} : Finset W) ⊆ K := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact ha₀K; exact hb₀K
    have h1 := Finset.card_le_card hsub
    rwa [Finset.card_pair (H.ne_of_adj hab₀)] at h1
  have hK_out : ∀ z ∈ K, z ∉ C.verts := fun z hz => (Finset.mem_filter.mp hz).2.1
  have hK_closed : ∀ x ∈ K, ∀ y, H.Adj x y → y ∉ C.verts → y ∈ K := by
    intro x hx y hxy hy
    obtain ⟨hx_out, hreach⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hreach.trans (SimpleGraph.Adj.reachable (show Hout.Adj ⟨x, hx_out⟩ ⟨y, hy⟩ from hxy))⟩
  have hK_path : ∀ x ∈ K, ∀ y ∈ K, ∃ P : List W, ∃ hne : P ≠ [], P.Nodup ∧ P.IsChain H.Adj ∧
      (∀ z ∈ P, z ∈ K) ∧ P.head hne = x ∧ P.getLast hne = y := by
    intro x hx y hy
    obtain ⟨hx_out, hrx⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hy_out, hry⟩ := (Finset.mem_filter.mp hy).2
    obtain ⟨p⟩ := hrx.symm.trans hry
    obtain ⟨L, hne, hnd, hch, hhd, hlt, hsup⟩ := walk_to_nodup_chain p
    have hne' : L.map Subtype.val ≠ [] := fun h => hne (List.map_eq_nil_iff.mp h)
    refine ⟨L.map Subtype.val, hne', hnd.map Subtype.val_injective, ?_, ?_, ?_, ?_⟩
    · rw [List.isChain_map]; exact hch
    · intro z hz
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
      have hu_sup := hsup u hu
      have hru : Hout.Reachable ⟨x, hx_out⟩ u := ⟨p.takeUntil u hu_sup⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, hrx.trans hru⟩
    · rw [List.head_map, hhd]
    · rw [List.getLast_map, hlt]
  let A_idx := Finset.univ.filter (fun i : Fin ℓ => ∃ h ∈ K, H.Adj h (C.f i))
  have hA_ne : A_idx.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    let S : Finset W := {C.f ⟨0, by omega⟩}
    let f : {w // w ∉ S} → Fin (S.card + 1) := fun w =>
      if w.1 ∈ K then ⟨0, by simp [S]⟩ else ⟨1, by simp [S]⟩
    have hsurj : Function.Surjective f := by
      intro ⟨m, hm⟩
      have hSc : S.card = 1 := Finset.card_singleton _
      have hm2 : m = 0 ∨ m = 1 := by omega
      rcases hm2 with rfl | rfl
      · have haS : a₀ ∉ S := fun h => ha₀ (Finset.mem_singleton.mp h ▸ C.mem_verts.mpr ⟨_, rfl⟩)
        refine ⟨⟨a₀, haS⟩, Fin.ext ?_⟩; simp [f, ha₀K]
      · have h1S : C.f ⟨1, by omega⟩ ∉ S := fun h => by
          have := C.inj (Finset.mem_singleton.mp h); simp [Fin.ext_iff] at this
        have h1K : C.f ⟨1, by omega⟩ ∉ K := fun h => hK_out _ h (C.mem_verts.mpr ⟨_, rfl⟩)
        refine ⟨⟨C.f ⟨1, by omega⟩, h1S⟩, Fin.ext ?_⟩; simp [f, h1K]
    obtain ⟨x, y, hxy, hne_f⟩ := htough S (Finset.singleton_nonempty _) f hsurj
    have hcases : (x.1 ∈ K ∧ y.1 ∉ K) ∨ (y.1 ∈ K ∧ x.1 ∉ K) := by
      by_cases hxK : x.1 ∈ K <;> by_cases hyK : y.1 ∈ K
      · exact False.elim (hne_f (by simp [f, hxK, hyK]))
      · exact Or.inl ⟨hxK, hyK⟩
      · exact Or.inr ⟨hyK, hxK⟩
      · exact False.elim (hne_f (by simp [f, hxK, hyK]))
    rcases hcases with ⟨hxK, hyK⟩ | ⟨hyK, hxK⟩
    · have hyC : y.1 ∈ C.verts := by by_contra hno; exact hyK (hK_closed x.1 hxK y.1 hxy hno)
      obtain ⟨j, hj⟩ := C.mem_verts.mp hyC
      have : j ∈ A_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1, hxK, hj ▸ hxy⟩
      rw [hemp] at this; exact Finset.notMem_empty j this
    · have hxC : x.1 ∈ C.verts := by by_contra hno; exact hxK (hK_closed y.1 hyK x.1 hxy.symm hno)
      obtain ⟨j, hj⟩ := C.mem_verts.mp hxC
      have : j ∈ A_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.1, hyK, hj ▸ hxy.symm⟩
      rw [hemp] at this; exact Finset.notMem_empty j this
  have hA_ge2 : 2 ≤ A_idx.card := by
    by_contra hlt
    have hcard1 : A_idx.card = 1 := by have := Finset.card_pos.mpr hA_ne; omega
    obtain ⟨r₀, hr₀_eq⟩ := Finset.card_eq_one.mp hcard1
    let S : Finset W := {C.f r₀}
    let f : {w // w ∉ S} → Fin (S.card + 1) := fun w =>
      if w.1 ∈ K then ⟨0, by simp [S]⟩ else ⟨1, by simp [S]⟩
    have hsurj : Function.Surjective f := by
      intro ⟨m, hm⟩
      have hSc : S.card = 1 := Finset.card_singleton _
      have hm2 : m = 0 ∨ m = 1 := by omega
      rcases hm2 with rfl | rfl
      · have haS : a₀ ∉ S := fun h => ha₀ (Finset.mem_singleton.mp h ▸ C.mem_verts.mpr ⟨_, rfl⟩)
        refine ⟨⟨a₀, haS⟩, Fin.ext ?_⟩; simp [f, ha₀K]
      · have hnrS : C.f (nextIdx r₀) ∉ S := fun h => nextIdx_ne_self hℓ r₀ (C.inj (Finset.mem_singleton.mp h))
        have hnrK : C.f (nextIdx r₀) ∉ K := fun h => hK_out _ h (C.mem_verts.mpr ⟨_, rfl⟩)
        refine ⟨⟨C.f (nextIdx r₀), hnrS⟩, Fin.ext ?_⟩; simp [f, hnrK]
    obtain ⟨x, y, hxy, hne_f⟩ := htough S (Finset.singleton_nonempty _) f hsurj
    have hcases : (x.1 ∈ K ∧ y.1 ∉ K) ∨ (y.1 ∈ K ∧ x.1 ∉ K) := by
      by_cases hxK : x.1 ∈ K <;> by_cases hyK : y.1 ∈ K
      · exact False.elim (hne_f (by simp [f, hxK, hyK]))
      · exact Or.inl ⟨hxK, hyK⟩
      · exact Or.inr ⟨hyK, hxK⟩
      · exact False.elim (hne_f (by simp [f, hxK, hyK]))
    rcases hcases with ⟨hxK, hyK⟩ | ⟨hyK, hxK⟩
    · have hyC : y.1 ∈ C.verts := by by_contra hno; exact hyK (hK_closed x.1 hxK y.1 hxy hno)
      obtain ⟨j, hj⟩ := C.mem_verts.mp hyC
      have hjA : j ∈ A_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1, hxK, hj ▸ hxy⟩
      rw [hr₀_eq, Finset.mem_singleton] at hjA
      exact y.2 (Finset.mem_singleton.mpr (hj.symm.trans (congrArg C.f hjA)))
    · have hxC : x.1 ∈ C.verts := by by_contra hno; exact hxK (hK_closed y.1 hyK x.1 hxy.symm hno)
      obtain ⟨j, hj⟩ := C.mem_verts.mp hxC
      have hjA : j ∈ A_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.1, hyK, hj ▸ hxy.symm⟩
      rw [hr₀_eq, Finset.mem_singleton] at hjA
      exact x.2 (Finset.mem_singleton.mpr (hj.symm.trans (congrArg C.f hjA)))
  have hA_no_consec : ∀ a ∈ A_idx, nextIdx a ∉ A_idx := by
    intro a ha hna
    obtain ⟨h1, hh1K, hh1a⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨h2, hh2K, hh2na⟩ := (Finset.mem_filter.mp hna).2
    obtain ⟨P, hneP, hndP, hchP, hPK, hhdP, hltP⟩ := hK_path h1 hh1K h2 hh2K
    let pC := arcFwd C (nextIdx a) a
    have hneC : pC ≠ [] := by intro h; have := congrArg List.length h; simp [pC, arcFwd_length] at this
    have hd_na_a : cycDist (nextIdx a) a = ℓ - 1 := by
      have h1' : cycDist a (nextIdx a) = 1 := by
        have := cycDist_nextIdx_right hℓ a a (nextIdx_ne_self hℓ a); rw [cycDist_self] at this; exact this
      have := cycDist_add_symm a (nextIdx a) (nextIdx_ne_self hℓ a).symm; omega
    let L := P ++ pC
    have hlenL : L.length = P.length + ℓ := by simp only [L, pC, List.length_append, arcFwd_length]; omega
    have hP_pos : 1 ≤ P.length := List.length_pos_of_ne_nil hneP
    have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL; omega
    have hndL : L.Nodup := List.nodup_append.mpr ⟨hndP, arcFwd_nodup C _ _,
      fun x hx y hy hxy => hK_out x (hPK x hx) (hxy ▸ mem_arcFwd_verts C _ _ hy)⟩
    have hchL : L.IsChain H.Adj :=
      isChain_append_of_adj hchP (arcFwd_isChain C _ _) hneP hneC
        (by rw [hltP, arcFwd_head]; exact hh2na)
    have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
      rw [show L.getLast hneL = C.f a by dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hneC]; exact arcFwd_getLast C _ _,
          (head_of_eq_append hneL hneP rfl).trans hhdP]
      exact hh1a.symm
    exact (hmax L.length (by omega)).false (CycleVec.ofList L (by omega) hndL hchL hwrapL)
  have hex_path2 : ∃ r ∈ A_idx, ∃ s ∈ A_idx, r ≠ s ∧ HasKPath H C K 2 r s := by
    obtain ⟨r, hrA⟩ := hA_ne
    obtain ⟨h1, hh1K, hh1r⟩ := (Finset.mem_filter.mp hrA).2
    by_cases hex_other : ∃ h2 ∈ K, h2 ≠ h1 ∧ ∃ s ∈ A_idx, s ≠ r ∧ H.Adj h2 (C.f s)
    · obtain ⟨h2, hh2K, h21, s, hsA, hsr, hh2s⟩ := hex_other
      obtain ⟨P, hneP, hndP, hchP, hPK, hhdP, hltP⟩ := hK_path h1 hh1K h2 hh2K
      have hP2 : 2 ≤ P.length := by
        by_contra hlt
        have hlen1 : P.length = 1 := by have := List.length_pos_of_ne_nil hneP; omega
        cases P with
        | nil => exact hneP rfl
        | cons x xs =>
          cases xs with
          | nil => simp only [List.head_cons, List.getLast_singleton] at hhdP hltP; exact h21 (hltP.symm.trans hhdP)
          | cons _ _ => simp at hlen1
      exact ⟨r, hrA, s, hsA, hsr.symm, P, hneP, hP2, hndP, hchP, hPK, hhdP ▸ hh1r.symm, hltP ▸ hh2s⟩
    · push Not at hex_other
      obtain ⟨r₁, hr₁A, r₂, hr₂A, hr12⟩ := Finset.one_lt_card.mp (by omega : 1 < A_idx.card)
      obtain ⟨s, hsA, hsr⟩ : ∃ s ∈ A_idx, s ≠ r := by
        by_cases h1 : r₁ = r; exact ⟨r₂, hr₂A, fun h => hr12 (h1.trans h.symm)⟩; exact ⟨r₁, hr₁A, h1⟩
      by_cases hex_h2r : ∃ h2 ∈ K, h2 ≠ h1 ∧ H.Adj h2 (C.f r)
      · obtain ⟨h2, hh2K, h21, hh2r⟩ := hex_h2r
        obtain ⟨hs_v, hhsK, hhs_adj⟩ := (Finset.mem_filter.mp hsA).2
        have hhs_eq : hs_v = h1 := by
          by_contra hne'; exact hex_other hs_v hhsK hne' s hsA hsr hhs_adj
        obtain ⟨P, hneP, hndP, hchP, hPK, hhdP, hltP⟩ := hK_path h2 hh2K h1 hh1K
        have hP2 : 2 ≤ P.length := by
          by_contra hlt
          have hlen1 : P.length = 1 := by have := List.length_pos_of_ne_nil hneP; omega
          cases P with
          | nil => exact hneP rfl
          | cons x xs =>
            cases xs with
            | nil => simp only [List.head_cons, List.getLast_singleton] at hhdP hltP; exact h21 (hhdP.symm.trans hltP)
            | cons _ _ => simp at hlen1
        exact ⟨r, hrA, s, hsA, hsr.symm, P, hneP, hP2, hndP, hchP, hPK, hhdP ▸ hh2r.symm, hltP ▸ hhs_eq ▸ hhs_adj⟩
      · push Not at hex_h2r
        exfalso
        let S : Finset W := {h1}
        let f : {w // w ∉ S} → Fin (S.card + 1) := fun w =>
          if w.1 ∈ K then ⟨0, by simp [S]⟩ else ⟨1, by simp [S]⟩
        have hsurj : Function.Surjective f := by
          intro ⟨m, hm⟩
          have hSc : S.card = 1 := Finset.card_singleton _
          have hm2 : m = 0 ∨ m = 1 := by omega
          rcases hm2 with rfl | rfl
          · obtain ⟨k1, hk1K, k2, hk2K, hk12⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
            obtain ⟨h2, hh2K, h21⟩ : ∃ h2 ∈ K, h2 ≠ h1 := by
              by_cases h : k1 = h1; exact ⟨k2, hk2K, fun h' => hk12 (h.trans h'.symm)⟩; exact ⟨k1, hk1K, h⟩
            have hh2S : h2 ∉ S := fun h => h21 (Finset.mem_singleton.mp h)
            refine ⟨⟨h2, hh2S⟩, Fin.ext ?_⟩; simp [f, hh2K]
          · have hrS : C.f r ∉ S := fun h => hK_out h1 hh1K (Finset.mem_singleton.mp h ▸ C.mem_verts.mpr ⟨r, rfl⟩)
            have hrK : C.f r ∉ K := fun h => hK_out _ h (C.mem_verts.mpr ⟨r, rfl⟩)
            refine ⟨⟨C.f r, hrS⟩, Fin.ext ?_⟩; simp [f, hrK]
        obtain ⟨x, y, hxy, hne_f⟩ := htough S (Finset.singleton_nonempty _) f hsurj
        have hcases : (x.1 ∈ K ∧ y.1 ∉ K) ∨ (y.1 ∈ K ∧ x.1 ∉ K) := by
          by_cases hxK : x.1 ∈ K <;> by_cases hyK : y.1 ∈ K
          · exact False.elim (hne_f (by simp [f, hxK, hyK]))
          · exact Or.inl ⟨hxK, hyK⟩
          · exact Or.inr ⟨hyK, hxK⟩
          · exact False.elim (hne_f (by simp [f, hxK, hyK]))
        rcases hcases with ⟨hxK, hyK⟩ | ⟨hyK, hxK⟩
        · have hx1 : x.1 ≠ h1 := fun h => x.2 (Finset.mem_singleton.mpr h)
          have hyC : y.1 ∈ C.verts := by by_contra hno; exact hyK (hK_closed x.1 hxK y.1 hxy hno)
          obtain ⟨j, hj⟩ := C.mem_verts.mp hyC
          have hjA : j ∈ A_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1, hxK, hj ▸ hxy⟩
          by_cases hjr : j = r
          · exact hex_h2r x.1 hxK hx1 (hjr ▸ hj ▸ hxy)
          · exact hex_other x.1 hxK hx1 j hjA hjr (hj ▸ hxy)
        · have hy1 : y.1 ≠ h1 := fun h => y.2 (Finset.mem_singleton.mpr h)
          have hxC : x.1 ∈ C.verts := by by_contra hno; exact hxK (hK_closed y.1 hyK x.1 hxy.symm hno)
          obtain ⟨j, hj⟩ := C.mem_verts.mp hxC
          have hjA : j ∈ A_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.1, hyK, hj ▸ hxy.symm⟩
          by_cases hjr : j = r
          · exact hex_h2r y.1 hyK hy1 (hjr ▸ hj ▸ hxy.symm)
          · exact hex_other y.1 hyK hy1 j hjA hjr (hj ▸ hxy.symm)
  exact ⟨K, hK_ge2, hK_out, hK_closed, hK_path, hA_ge2, hA_no_consec, hex_path2⟩

omit [Fintype W] [DecidableEq W] in
/-- **Cyclic Coordinate Ordering (relative to `base = nextIdx r`)** -/
lemma bmsv5_seg_coords {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    {A_idx : Finset (Fin ℓ)} (hne : A_idx.Nonempty)
    {r s x_r x_s : Fin ℓ} (hr : r ∈ A_idx) (hs : s ∈ A_idx) (hrs : r ≠ s)
    (hxr : IsSegVertex H C A_idx hne r x_r) (hxs : IsSegVertex H C A_idx hne s x_s) :
    cycDist (nextIdx r) (nextIdx x_r) = cycDist (nextIdx r) x_r + 1 ∧
    cycDist (nextIdx r) (nextIdx x_r) ≤ cycDist (nextIdx r) s ∧
    cycDist (nextIdx r) (nextIdx s) = cycDist (nextIdx r) s + 1 ∧
    cycDist (nextIdx r) (nextIdx s) ≤ cycDist (nextIdx r) x_s ∧
    cycDist (nextIdx r) (nextIdx x_s) = cycDist (nextIdx r) x_s + 1 ∧
    cycDist (nextIdx r) (nextIdx x_s) ≤ cycDist (nextIdx r) r ∧
    cycDist (nextIdx r) r = ℓ - 1 := by
  have hℓ := C.hm
  have hd_ur_r : cycDist (nextIdx r) r = ℓ - 1 := by
    have h1 : cycDist r (nextIdx r) = 1 := by
      have := cycDist_nextIdx_right hℓ r r (nextIdx_ne_self hℓ r); rw [cycDist_self] at this; exact this
    have := cycDist_add_symm r (nextIdx r) (nextIdx_ne_self hℓ r).symm; omega
  have hxr_ne_r : x_r ≠ r := fun h => hxr.1 (h ▸ hr)
  have hxs_ne_s : x_s ≠ s := fun h => hxs.1 (h ▸ hs)
  have hxs_ne_r : x_s ≠ r := fun h => hxs.1 (h ▸ hr)
  have hmin_r := segStart_min A_idx hne x_r s hs; rw [hxr.2.1] at hmin_r
  have hmin_s := segStart_min A_idx hne x_s r hr; rw [hxs.2.1] at hmin_s
  have hlt_r_s : cycDist r x_r < cycDist r s := by
    by_contra hge
    have h1 := cycDist_add_of_le r s x_r (by omega)
    have hpos : 0 < cycDist r s := by
      by_contra h0; exact hrs ((cycDist_eq_zero_iff r s).mp (by omega))
    omega
  have hlt_s_r : cycDist r s < cycDist r x_s := by
    by_contra hge
    have hne_xs : cycDist r x_s ≠ cycDist r s := fun h => hxs_ne_s (cycDist_eq_of_eq_mod h)
    have hlt1 : cycDist r x_s < cycDist r s := by omega
    have h1 := cycDist_add_of_le r x_s s (by omega)
    have h2 := cycDist_add_symm x_s s hxs_ne_s
    have h3 := cycDist_lt (by omega : 0 < ℓ) r s
    omega
  have hshift : ∀ z : Fin ℓ, z ≠ r → cycDist r z = 1 + cycDist (nextIdx r) z := by
    intro z hzr
    have h1 : cycDist r (nextIdx r) = 1 := by
      have := cycDist_nextIdx_right hℓ r r (nextIdx_ne_self hℓ r); rw [cycDist_self] at this; exact this
    have hpos : 0 < cycDist r z := by by_contra h0; exact hzr ((cycDist_eq_zero_iff r z).mp (by omega)).symm
    have h2 := cycDist_add_of_le r (nextIdx r) z (by omega)
    omega
  have hs_sh := hshift s hrs.symm
  have hxr_sh := hshift x_r hxr_ne_r
  have hxs_sh := hshift x_s hxs_ne_r
  have hlt_xr_s : cycDist (nextIdx r) x_r < cycDist (nextIdx r) s := by omega
  have hlt_s_xs : cycDist (nextIdx r) s < cycDist (nextIdx r) x_s := by omega
  have hlt_xs_r : cycDist (nextIdx r) x_s < ℓ - 1 := by
    have := cycDist_lt (by omega : 0 < ℓ) (nextIdx r) x_s
    have hne : cycDist (nextIdx r) x_s ≠ ℓ - 1 := fun h => hxs_ne_r (cycDist_eq_of_eq_mod (h.trans hd_ur_r.symm))
    omega
  have hnxr_ne_ur : nextIdx x_r ≠ nextIdx r := fun h => hxr_ne_r (nextIdx_injective hℓ h)
  have hd_nxr : cycDist (nextIdx r) (nextIdx x_r) = cycDist (nextIdx r) x_r + 1 := cycDist_nextIdx_right hℓ (nextIdx r) x_r hnxr_ne_ur
  have hus_ne_ur : nextIdx s ≠ nextIdx r := fun h => hrs (nextIdx_injective hℓ h).symm
  have hd_us : cycDist (nextIdx r) (nextIdx s) = cycDist (nextIdx r) s + 1 := cycDist_nextIdx_right hℓ (nextIdx r) s hus_ne_ur
  have hnxs_ne_ur : nextIdx x_s ≠ nextIdx r := fun h => hxs_ne_r (nextIdx_injective hℓ h)
  have hd_nxs : cycDist (nextIdx r) (nextIdx x_s) = cycDist (nextIdx r) x_s + 1 := cycDist_nextIdx_right hℓ (nextIdx r) x_s hnxs_ne_ur
  exact ⟨hd_nxr, by omega, hd_us, by omega, hd_nxs, by omega, hd_ur_r⟩

omit [Fintype W] in
/-- **BMSV Observation (1)** (L518–533) -/
lemma bmsv5_obs1_no_path {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {K : Finset W} (hK_out : ∀ z ∈ K, z ∉ C.verts)
    {A_idx : Finset (Fin ℓ)} (hne : A_idx.Nonempty)
    {r s x_r x_s : Fin ℓ} {m : ℕ} (hm : 1 ≤ m)
    (hr : r ∈ A_idx) (hs : s ∈ A_idx) (hrs : r ≠ s)
    (hP : HasKPath H C K m r s)
    (hxr : IsSegVertex H C A_idx hne r x_r) (hxs : IsSegVertex H C A_idx hne s x_s)
    (Q : List W) (hQnd : Q.Nodup) (hQch : Q.IsChain H.Adj)
    (hQout : ∀ z ∈ Q, z ∉ C.verts) (hQdisjK : ∀ z ∈ Q, z ∉ K)
    (hQlink : match Q with
      | [] => H.Adj (C.f x_r) (C.f x_s)
      | q :: qs => H.Adj (C.f x_r) q ∧ H.Adj ((q :: qs).getLast (List.cons_ne_nil q qs)) (C.f x_s)) : False := by
  have hℓ := C.hm
  obtain ⟨P, hneP, hPlen, hPnd, hPch, hPK, hPhd, hPlt⟩ := hP
  obtain ⟨hd_nxr, hle_nxr_s, hd_us, hle_us_xs, hd_nxs, hle_nxs_r, hd_ur_r⟩ :=
    bmsv5_seg_coords C hne hr hs hrs hxr hxs
  let a1 := arcRev C s (nextIdx x_r)
  let a2 := arcFwd C (nextIdx r) x_r
  let a3 := arcRev C x_s (nextIdx s)
  let a4 := arcFwd C (nextIdx x_s) r
  have hne1 : a1 ≠ [] := by intro h; have := congrArg List.length h; simp [a1, arcRev_length] at this
  have hne2 : a2 ≠ [] := by intro h; have := congrArg List.length h; simp [a2, arcFwd_length] at this
  have hne3 : a3 ≠ [] := by intro h; have := congrArg List.length h; simp [a3, arcRev_length] at this
  have hne4 : a4 ≠ [] := by intro h; have := congrArg List.length h; simp [a4, arcFwd_length] at this
  have ht1 := cycDist_add_of_le (nextIdx r) (nextIdx x_r) s hle_nxr_s
  have ht3 := cycDist_add_of_le (nextIdx r) (nextIdx s) x_s hle_us_xs
  have ht4 := cycDist_add_of_le (nextIdx r) (nextIdx x_s) r hle_nxs_r
  let L : List W := P ++ a1 ++ a2 ++ Q ++ a3 ++ a4
  have hlenL : L.length = P.length + Q.length + ℓ := by
    simp only [L, a1, a2, a3, a4, List.length_append, arcFwd_length, arcRev_length]; omega
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL; omega
  have hndL : L.Nodup := by
    have heq : L = ([P, a1, a2, Q, a3, a4]).flatten := by simp [L, List.append_assoc]
    rw [heq]
    apply nodup_concat_of_pairwise_disj
    · intro B hB; simp at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hPnd
      · exact arcRev_nodup C _ _
      · exact arcFwd_nodup C _ _
      · exact hQnd
      · exact arcRev_nodup C _ _
      · exact arcFwd_nodup C _ _
    · have hd0 : cycDist (nextIdx r) (nextIdx r) = 0 := cycDist_self _
      have hi1 := arcRev_in_interval C (base := nextIdx r) (p := nextIdx x_r) (q := s) hle_nxr_s
      have hi2 := arcFwd_in_interval C (base := nextIdx r) (p := nextIdx r) (q := x_r) (by rw [hd0]; exact Nat.zero_le _)
      have hi3 := arcRev_in_interval C (base := nextIdx r) (p := nextIdx s) (q := x_s) hle_us_xs
      have hi4 := arcFwd_in_interval C (base := nextIdx r) (p := nextIdx x_s) (q := r) hle_nxs_r
      have hPQ : List.Disjoint P Q := fun z hzP hzQ => hQdisjK z hzQ (hPK z hzP)
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      exact ⟨⟨list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcRev_verts C _ _ hz),
              list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz),
              hPQ,
              list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcRev_verts C _ _ hz),
              list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz)⟩,
             ⟨disj_of_cycDist_intervals C hi1 hi2 (by omega),
              (list_disjoint_of_out C hQout (fun z hz => mem_arcRev_verts C _ _ hz)).symm,
              disj_of_cycDist_intervals C hi1 hi3 (by omega),
              disj_of_cycDist_intervals C hi1 hi4 (by omega)⟩,
             ⟨(list_disjoint_of_out C hQout (fun z hz => mem_arcFwd_verts C _ _ hz)).symm,
              disj_of_cycDist_intervals C hi2 hi3 (by omega),
              disj_of_cycDist_intervals C hi2 hi4 (by omega)⟩,
             ⟨list_disjoint_of_out C hQout (fun z hz => mem_arcRev_verts C _ _ hz),
              list_disjoint_of_out C hQout (fun z hz => mem_arcFwd_verts C _ _ hz)⟩,
             disj_of_cycDist_intervals C hi3 hi4 (by omega),
             fun _ h => False.elim h⟩
  have hc1 : (P ++ a1).IsChain H.Adj :=
    isChain_append_of_adj hPch (arcRev_isChain C _ _) hneP hne1
      (by simp only [a1, arcRev_head]; exact hPlt)
  have hc2 : (P ++ a1 ++ a2).IsChain H.Adj :=
    isChain_append_of_adj hc1 (arcFwd_isChain C _ _)
      (List.append_ne_nil_of_right_ne_nil _ hne1) hne2
      (by rw [List.getLast_append_of_ne_nil _ hne1]; simp only [a1, a2, arcRev_getLast, arcFwd_head]; exact hxr.2.2.symm)
  have hc3 : (P ++ a1 ++ a2 ++ Q ++ a3).IsChain H.Adj := by
    cases Q with
    | nil =>
      simp only [List.append_nil]
      exact isChain_append_of_adj hc2 (arcRev_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne2) hne3
        (by rw [List.getLast_append_of_ne_nil _ hne2]; simp only [a2, a3, arcFwd_getLast, arcRev_head]; exact hQlink)
    | cons q qs =>
      have hneQ : q :: qs ≠ [] := List.cons_ne_nil _ _
      have hc2q : (P ++ a1 ++ a2 ++ (q :: qs)).IsChain H.Adj :=
        isChain_append_of_adj hc2 hQch (List.append_ne_nil_of_right_ne_nil _ hne2) hneQ
          (by rw [List.getLast_append_of_ne_nil _ hne2]; simp only [a2, arcFwd_getLast, List.head_cons]; exact hQlink.1)
      exact isChain_append_of_adj hc2q (arcRev_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hneQ) hne3
        (by rw [List.getLast_append_of_ne_nil _ hneQ]; simp only [a3, arcRev_head]; exact hQlink.2)
  have hcL : L.IsChain H.Adj :=
    isChain_append_of_adj hc3 (arcFwd_isChain C _ _)
      (List.append_ne_nil_of_right_ne_nil _ hne3) hne4
      (by rw [List.getLast_append_of_ne_nil _ hne3]; simp only [a3, a4, arcRev_getLast, arcFwd_head]; exact hxs.2.2)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f r := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne4]; exact arcFwd_getLast C _ _
    have hhead : L.head hneL = P.head hneP :=
      head_of_eq_append hneL hneP (R := a1 ++ (a2 ++ (Q ++ (a3 ++ a4)))) (by simp only [L, List.append_assoc])
    rw [hlast, hhead]; exact hPhd
  exact (hmax L.length (by omega)).false (CycleVec.ofList L (by omega) hndL hcL hwrapL)

omit [Fintype W] in
lemma bmsv5_obs1_no_adj {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {K : Finset W} (hK_out : ∀ z ∈ K, z ∉ C.verts)
    {A_idx : Finset (Fin ℓ)} (hne : A_idx.Nonempty)
    {r s x_r x_s : Fin ℓ} {m : ℕ} (hm : 1 ≤ m)
    (hr : r ∈ A_idx) (hs : s ∈ A_idx) (hrs : r ≠ s)
    (hP : HasKPath H C K m r s)
    (hxr : IsSegVertex H C A_idx hne r x_r) (hxs : IsSegVertex H C A_idx hne s x_s) :
    ¬ H.Adj (C.f x_r) (C.f x_s) := fun hadj =>
  bmsv5_obs1_no_path C hmax hK_out hne hm hr hs hrs hP hxr hxs []
    List.nodup_nil List.isChain_nil (fun _ h => by cases h) (fun _ h => by cases h) hadj

omit [Fintype W] in
/-- **BMSV Observation (2)** (L534–538) -/
lemma bmsv5_obs2_no_adj_us_next {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {K : Finset W} (hK_out : ∀ z ∈ K, z ∉ C.verts)
    {A_idx : Finset (Fin ℓ)} (hne : A_idx.Nonempty)
    (hA_no_consec : ∀ a ∈ A_idx, nextIdx a ∉ A_idx)
    {r s x_r : Fin ℓ} (hr : r ∈ A_idx) (hs : s ∈ A_idx) (hrs : r ≠ s)
    (hP : HasKPath H C K 2 r s) (hxr : IsSegVertex H C A_idx hne r x_r) :
    ¬ H.Adj (C.f x_r) (C.f (nextIdx (nextIdx s))) := by
  intro hadj
  have hℓ := C.hm
  obtain ⟨P, hneP, hPlen, hPnd, hPch, hPK, hPhd, hPlt⟩ := hP
  have hus_seg := isSegVertex_nextIdx C A_idx hne hs (hA_no_consec s hs)
  obtain ⟨hd_nxr, hle_nxr_s, hd_us, _, hd_nus, hle_nus_r, hd_ur_r⟩ :=
    bmsv5_seg_coords C hne hr hs hrs hxr hus_seg
  let a1 := arcRev C s (nextIdx x_r)
  let a2 := arcFwd C (nextIdx r) x_r
  let a3 := arcFwd C (nextIdx (nextIdx s)) r
  have hne1 : a1 ≠ [] := by intro h; have := congrArg List.length h; simp [a1, arcRev_length] at this
  have hne2 : a2 ≠ [] := by intro h; have := congrArg List.length h; simp [a2, arcFwd_length] at this
  have hne3 : a3 ≠ [] := by intro h; have := congrArg List.length h; simp [a3, arcFwd_length] at this
  have ht1 := cycDist_add_of_le (nextIdx r) (nextIdx x_r) s hle_nxr_s
  have ht3 := cycDist_add_of_le (nextIdx r) (nextIdx (nextIdx s)) r hle_nus_r
  let L : List W := P ++ a1 ++ a2 ++ a3
  have hlenL : L.length = P.length + (ℓ - 1) := by
    simp only [L, a1, a2, a3, List.length_append, arcFwd_length, arcRev_length]; omega
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL; omega
  have hndL : L.Nodup := by
    have heq : L = ([P, a1, a2, a3]).flatten := by simp [L, List.append_assoc]
    rw [heq]
    apply nodup_concat_of_pairwise_disj
    · intro B hB; simp at hB
      rcases hB with rfl | rfl | rfl | rfl
      · exact hPnd
      · exact arcRev_nodup C _ _
      · exact arcFwd_nodup C _ _
      · exact arcFwd_nodup C _ _
    · have hd0 : cycDist (nextIdx r) (nextIdx r) = 0 := cycDist_self _
      have hi1 := arcRev_in_interval C (base := nextIdx r) (p := nextIdx x_r) (q := s) hle_nxr_s
      have hi2 := arcFwd_in_interval C (base := nextIdx r) (p := nextIdx r) (q := x_r) (by rw [hd0]; exact Nat.zero_le _)
      have hi3 := arcFwd_in_interval C (base := nextIdx r) (p := nextIdx (nextIdx s)) (q := r) hle_nus_r
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      exact ⟨⟨list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcRev_verts C _ _ hz),
              list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz),
              list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz)⟩,
             ⟨disj_of_cycDist_intervals C hi1 hi2 (by omega),
              disj_of_cycDist_intervals C hi1 hi3 (by omega)⟩,
             disj_of_cycDist_intervals C hi2 hi3 (by omega),
             fun _ h => False.elim h⟩
  have hc1 : (P ++ a1).IsChain H.Adj :=
    isChain_append_of_adj hPch (arcRev_isChain C _ _) hneP hne1
      (by simp only [a1, arcRev_head]; exact hPlt)
  have hc2 : (P ++ a1 ++ a2).IsChain H.Adj :=
    isChain_append_of_adj hc1 (arcFwd_isChain C _ _)
      (List.append_ne_nil_of_right_ne_nil _ hne1) hne2
      (by rw [List.getLast_append_of_ne_nil _ hne1]; simp only [a1, a2, arcRev_getLast, arcFwd_head]; exact hxr.2.2.symm)
  have hcL : L.IsChain H.Adj :=
    isChain_append_of_adj hc2 (arcFwd_isChain C _ _)
      (List.append_ne_nil_of_right_ne_nil _ hne2) hne3
      (by rw [List.getLast_append_of_ne_nil _ hne2]; simp only [a2, a3, arcFwd_getLast, arcFwd_head]; exact hadj)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f r := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne3]; exact arcFwd_getLast C _ _
    have hhead : L.head hneL = P.head hneP :=
      head_of_eq_append hneL hneP (R := a1 ++ (a2 ++ a3)) (by simp only [L, List.append_assoc])
    rw [hlast, hhead]; exact hPhd
  exact (hmax L.length (by omega)).false (CycleVec.ofList L (by omega) hndL hcL hwrapL)

omit [Fintype W] in
/-- **BMSV Observation (3)** (L539–556) -/
lemma bmsv5_obs3 {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {K : Finset W} (hK_out : ∀ z ∈ K, z ∉ C.verts)
    {A_idx : Finset (Fin ℓ)} (hne : A_idx.Nonempty)
    (hA_no_consec : ∀ a ∈ A_idx, nextIdx a ∉ A_idx)
    {r s x_r x_s v : Fin ℓ}
    (hr : r ∈ A_idx) (hs : s ∈ A_idx) (hrs : r ≠ s)
    (hP : HasKPath H C K 2 r s)
    (hxr : IsSegVertex H C A_idx hne r x_r) (hxs : IsSegVertex H C A_idx hne s x_s)
    (hv_lo : cycDist (nextIdx r) x_r ≤ cycDist (nextIdx r) v)
    (hv_hi : cycDist (nextIdx r) v < cycDist (nextIdx r) x_s)
    (hxr_nv : H.Adj (C.f x_r) (C.f (nextIdx v)))
    (hxs_v : H.Adj (C.f x_s) (C.f v)) : False := by
  have hℓ := C.hm
  obtain ⟨hd_nxr, hle_nxr_s, hd_us, hle_us_xs, hd_nxs, hle_nxs_r, hd_ur_r⟩ :=
    bmsv5_seg_coords C hne hr hs hrs hxr hxs
  have hv_ne_xr : v ≠ x_r := fun h =>
    bmsv5_obs1_no_adj C hmax hK_out hne (by omega) hr hs hrs hP hxr hxs (h ▸ hxs_v.symm)
  have hv_ne_s : v ≠ s := fun h =>
    bmsv5_obs1_no_adj C hmax hK_out hne (by omega) hr hs hrs hP hxr
      (isSegVertex_nextIdx C A_idx hne hs (hA_no_consec s hs)) (h ▸ hxr_nv)
  have hdv_ne_xr : cycDist (nextIdx r) v ≠ cycDist (nextIdx r) x_r := fun h => hv_ne_xr (cycDist_eq_of_eq_mod h)
  have hdv_ne_s : cycDist (nextIdx r) v ≠ cycDist (nextIdx r) s := fun h => hv_ne_s (cycDist_eq_of_eq_mod h)
  have hnv_ne_ur : nextIdx v ≠ nextIdx r := fun h => by
    have : cycDist (nextIdx r) v = ℓ - 1 := (nextIdx_injective hℓ h) ▸ hd_ur_r; omega
  have hd_nv : cycDist (nextIdx r) (nextIdx v) = cycDist (nextIdx r) v + 1 :=
    cycDist_nextIdx_right hℓ (nextIdx r) v hnv_ne_ur
  obtain ⟨P, hneP, hPlen, hPnd, hPch, hPK, hPhd, hPlt⟩ := hP
  by_cases hvs : cycDist (nextIdx r) v < cycDist (nextIdx r) s
  · let a1 := arcRev C s (nextIdx v)
    let a2 := arcRev C x_r (nextIdx r)
    let a3 := arcFwd C (nextIdx x_r) v
    let a4 := arcRev C x_s (nextIdx s)
    let a5 := arcFwd C (nextIdx x_s) r
    have hne1 : a1 ≠ [] := by intro h; have := congrArg List.length h; simp [a1, arcRev_length] at this
    have hne2 : a2 ≠ [] := by intro h; have := congrArg List.length h; simp [a2, arcRev_length] at this
    have hne3 : a3 ≠ [] := by intro h; have := congrArg List.length h; simp [a3, arcFwd_length] at this
    have hne4 : a4 ≠ [] := by intro h; have := congrArg List.length h; simp [a4, arcRev_length] at this
    have hne5 : a5 ≠ [] := by intro h; have := congrArg List.length h; simp [a5, arcFwd_length] at this
    have ht1 := cycDist_add_of_le (nextIdx r) (nextIdx v) s (by omega)
    have ht3 := cycDist_add_of_le (nextIdx r) (nextIdx x_r) v (by omega)
    have ht4 := cycDist_add_of_le (nextIdx r) (nextIdx s) x_s hle_us_xs
    have ht5 := cycDist_add_of_le (nextIdx r) (nextIdx x_s) r hle_nxs_r
    let L : List W := P ++ a1 ++ a2 ++ a3 ++ a4 ++ a5
    have hlenL : L.length = P.length + ℓ := by
      simp only [L, a1, a2, a3, a4, a5, List.length_append, arcFwd_length, arcRev_length]; omega
    have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL; omega
    have hndL : L.Nodup := by
      have heq : L = ([P, a1, a2, a3, a4, a5]).flatten := by simp [L, List.append_assoc]
      rw [heq]
      apply nodup_concat_of_pairwise_disj
      · intro B hB; simp at hB
        rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hPnd
        · exact arcRev_nodup C _ _
        · exact arcRev_nodup C _ _
        · exact arcFwd_nodup C _ _
        · exact arcRev_nodup C _ _
        · exact arcFwd_nodup C _ _
      · have hd0 : cycDist (nextIdx r) (nextIdx r) = 0 := cycDist_self _
        have hi1 := arcRev_in_interval C (base := nextIdx r) (p := nextIdx v) (q := s) (by omega)
        have hi2 := arcRev_in_interval C (base := nextIdx r) (p := nextIdx r) (q := x_r) (by rw [hd0]; exact Nat.zero_le _)
        have hi3 := arcFwd_in_interval C (base := nextIdx r) (p := nextIdx x_r) (q := v) (by omega)
        have hi4 := arcRev_in_interval C (base := nextIdx r) (p := nextIdx s) (q := x_s) hle_us_xs
        have hi5 := arcFwd_in_interval C (base := nextIdx r) (p := nextIdx x_s) (q := r) hle_nxs_r
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, List.Pairwise.nil, and_true]
        exact ⟨⟨list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcRev_verts C _ _ hz),
                list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcRev_verts C _ _ hz),
                list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz),
                list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcRev_verts C _ _ hz),
                list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz)⟩,
               ⟨disj_of_cycDist_intervals C hi1 hi2 (by omega),
                disj_of_cycDist_intervals C hi1 hi3 (by omega),
                disj_of_cycDist_intervals C hi1 hi4 (by omega),
                disj_of_cycDist_intervals C hi1 hi5 (by omega)⟩,
               ⟨disj_of_cycDist_intervals C hi2 hi3 (by omega),
                disj_of_cycDist_intervals C hi2 hi4 (by omega),
                disj_of_cycDist_intervals C hi2 hi5 (by omega)⟩,
               ⟨disj_of_cycDist_intervals C hi3 hi4 (by omega),
                disj_of_cycDist_intervals C hi3 hi5 (by omega)⟩,
               disj_of_cycDist_intervals C hi4 hi5 (by omega),
               fun _ h => False.elim h⟩
    have hc1 : (P ++ a1).IsChain H.Adj :=
      isChain_append_of_adj hPch (arcRev_isChain C _ _) hneP hne1
        (by simp only [a1, arcRev_head]; exact hPlt)
    have hc2 : (P ++ a1 ++ a2).IsChain H.Adj :=
      isChain_append_of_adj hc1 (arcRev_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne1) hne2
        (by rw [List.getLast_append_of_ne_nil _ hne1]; simp only [a1, a2, arcRev_getLast, arcRev_head]; exact hxr_nv.symm)
    have hc3 : (P ++ a1 ++ a2 ++ a3).IsChain H.Adj :=
      isChain_append_of_adj hc2 (arcFwd_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne2) hne3
        (by rw [List.getLast_append_of_ne_nil _ hne2]; simp only [a2, a3, arcRev_getLast, arcFwd_head]; exact hxr.2.2)
    have hc4 : (P ++ a1 ++ a2 ++ a3 ++ a4).IsChain H.Adj :=
      isChain_append_of_adj hc3 (arcRev_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne3) hne4
        (by rw [List.getLast_append_of_ne_nil _ hne3]; simp only [a3, a4, arcFwd_getLast, arcRev_head]; exact hxs_v.symm)
    have hcL : L.IsChain H.Adj :=
      isChain_append_of_adj hc4 (arcFwd_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne4) hne5
        (by rw [List.getLast_append_of_ne_nil _ hne4]; simp only [a4, a5, arcRev_getLast, arcFwd_head]; exact hxs.2.2)
    have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
      have hlast : L.getLast hneL = C.f r := by
        dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne5]; exact arcFwd_getLast C _ _
      have hhead : L.head hneL = P.head hneP :=
        head_of_eq_append hneL hneP (R := a1 ++ (a2 ++ (a3 ++ (a4 ++ a5)))) (by simp only [L, List.append_assoc])
      rw [hlast, hhead]; exact hPhd
    exact (hmax L.length (by omega)).false (CycleVec.ofList L (by omega) hndL hcL hwrapL)
  · let a1 := arcRev C s (nextIdx x_r)
    let a2 := arcFwd C (nextIdx r) x_r
    let a3 := arcFwd C (nextIdx v) x_s
    let a4 := arcRev C v (nextIdx s)
    let a5 := arcFwd C (nextIdx x_s) r
    have hne1 : a1 ≠ [] := by intro h; have := congrArg List.length h; simp [a1, arcRev_length] at this
    have hne2 : a2 ≠ [] := by intro h; have := congrArg List.length h; simp [a2, arcFwd_length] at this
    have hne3 : a3 ≠ [] := by intro h; have := congrArg List.length h; simp [a3, arcFwd_length] at this
    have hne4 : a4 ≠ [] := by intro h; have := congrArg List.length h; simp [a4, arcRev_length] at this
    have hne5 : a5 ≠ [] := by intro h; have := congrArg List.length h; simp [a5, arcFwd_length] at this
    have ht1 := cycDist_add_of_le (nextIdx r) (nextIdx x_r) s hle_nxr_s
    have ht3 := cycDist_add_of_le (nextIdx r) (nextIdx v) x_s (by omega)
    have ht4 := cycDist_add_of_le (nextIdx r) (nextIdx s) v (by omega)
    have ht5 := cycDist_add_of_le (nextIdx r) (nextIdx x_s) r hle_nxs_r
    let L : List W := P ++ a1 ++ a2 ++ a3 ++ a4 ++ a5
    have hlenL : L.length = P.length + ℓ := by
      simp only [L, a1, a2, a3, a4, a5, List.length_append, arcFwd_length, arcRev_length]; omega
    have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL; omega
    have hndL : L.Nodup := by
      have heq : L = ([P, a1, a2, a3, a4, a5]).flatten := by simp [L, List.append_assoc]
      rw [heq]
      apply nodup_concat_of_pairwise_disj
      · intro B hB; simp at hB
        rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hPnd
        · exact arcRev_nodup C _ _
        · exact arcFwd_nodup C _ _
        · exact arcFwd_nodup C _ _
        · exact arcRev_nodup C _ _
        · exact arcFwd_nodup C _ _
      · have hd0 : cycDist (nextIdx r) (nextIdx r) = 0 := cycDist_self _
        have hi1 := arcRev_in_interval C (base := nextIdx r) (p := nextIdx x_r) (q := s) hle_nxr_s
        have hi2 := arcFwd_in_interval C (base := nextIdx r) (p := nextIdx r) (q := x_r) (by rw [hd0]; exact Nat.zero_le _)
        have hi3 := arcFwd_in_interval C (base := nextIdx r) (p := nextIdx v) (q := x_s) (by omega)
        have hi4 := arcRev_in_interval C (base := nextIdx r) (p := nextIdx s) (q := v) (by omega)
        have hi5 := arcFwd_in_interval C (base := nextIdx r) (p := nextIdx x_s) (q := r) hle_nxs_r
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, List.Pairwise.nil, and_true]
        exact ⟨⟨list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcRev_verts C _ _ hz),
                list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz),
                list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz),
                list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcRev_verts C _ _ hz),
                list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz)⟩,
               ⟨disj_of_cycDist_intervals C hi1 hi2 (by omega),
                disj_of_cycDist_intervals C hi1 hi3 (by omega),
                disj_of_cycDist_intervals C hi1 hi4 (by omega),
                disj_of_cycDist_intervals C hi1 hi5 (by omega)⟩,
               ⟨disj_of_cycDist_intervals C hi2 hi3 (by omega),
                disj_of_cycDist_intervals C hi2 hi4 (by omega),
                disj_of_cycDist_intervals C hi2 hi5 (by omega)⟩,
               ⟨disj_of_cycDist_intervals C hi3 hi4 (by omega),
                disj_of_cycDist_intervals C hi3 hi5 (by omega)⟩,
               disj_of_cycDist_intervals C hi4 hi5 (by omega),
               fun _ h => False.elim h⟩
    have hc1 : (P ++ a1).IsChain H.Adj :=
      isChain_append_of_adj hPch (arcRev_isChain C _ _) hneP hne1
        (by simp only [a1, arcRev_head]; exact hPlt)
    have hc2 : (P ++ a1 ++ a2).IsChain H.Adj :=
      isChain_append_of_adj hc1 (arcFwd_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne1) hne2
        (by rw [List.getLast_append_of_ne_nil _ hne1]; simp only [a1, a2, arcRev_getLast, arcFwd_head]; exact hxr.2.2.symm)
    have hc3 : (P ++ a1 ++ a2 ++ a3).IsChain H.Adj :=
      isChain_append_of_adj hc2 (arcFwd_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne2) hne3
        (by rw [List.getLast_append_of_ne_nil _ hne2]; simp only [a2, a3, arcFwd_getLast, arcFwd_head]; exact hxr_nv)
    have hc4 : (P ++ a1 ++ a2 ++ a3 ++ a4).IsChain H.Adj :=
      isChain_append_of_adj hc3 (arcRev_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne3) hne4
        (by rw [List.getLast_append_of_ne_nil _ hne3]; simp only [a3, a4, arcFwd_getLast, arcRev_head]; exact hxs_v)
    have hcL : L.IsChain H.Adj :=
      isChain_append_of_adj hc4 (arcFwd_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne4) hne5
        (by rw [List.getLast_append_of_ne_nil _ hne4]; simp only [a4, a5, arcRev_getLast, arcFwd_head]; exact hxs.2.2)
    have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
      have hlast : L.getLast hneL = C.f r := by
        dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne5]; exact arcFwd_getLast C _ _
      have hhead : L.head hneL = P.head hneP :=
        head_of_eq_append hneL hneP (R := a1 ++ (a2 ++ (a3 ++ (a4 ++ a5)))) (by simp only [L, List.append_assoc])
      rw [hlast, hhead]; exact hPhd
    exact (hmax L.length (by omega)).false (CycleVec.ofList L (by omega) hndL hcL hwrapL)

omit [Fintype W] in
/-- **BMSV Observation (4)** (L557–562) -/
lemma bmsv5_obs4 {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {K : Finset W} (hK_out : ∀ z ∈ K, z ∉ C.verts)
    {A_idx : Finset (Fin ℓ)} (hne : A_idx.Nonempty)
    (hA_no_consec : ∀ a ∈ A_idx, nextIdx a ∉ A_idx)
    {r s x_r x_s v : Fin ℓ}
    (hr : r ∈ A_idx) (hs : s ∈ A_idx) (hrs : r ≠ s)
    (hP : HasKPath H C K 2 r s)
    (hxr : IsSegVertex H C A_idx hne r x_r) (hxs : IsSegVertex H C A_idx hne s x_s)
    (hv_lo : cycDist (nextIdx r) x_r ≤ cycDist (nextIdx r) v)
    (hv_hi : cycDist (nextIdx r) v + 2 ≤ cycDist (nextIdx r) x_s)
    (hxr_nnv : H.Adj (C.f x_r) (C.f (nextIdx (nextIdx v))))
    (hxs_v : H.Adj (C.f x_s) (C.f v)) : False := by
  have hℓ := C.hm
  obtain ⟨hd_nxr, hle_nxr_s, hd_us, hle_us_xs, hd_nxs, hle_nxs_r, hd_ur_r⟩ :=
    bmsv5_seg_coords C hne hr hs hrs hxr hxs
  have hv_ne_xr : v ≠ x_r := fun h =>
    bmsv5_obs1_no_adj C hmax hK_out hne (by omega) hr hs hrs hP hxr hxs (h ▸ hxs_v.symm)
  have hdv_ne_xr : cycDist (nextIdx r) v ≠ cycDist (nextIdx r) x_r := fun h => hv_ne_xr (cycDist_eq_of_eq_mod h)
  have hnv_ne_ur : nextIdx v ≠ nextIdx r := fun h => by
    have : cycDist (nextIdx r) v = ℓ - 1 := (nextIdx_injective hℓ h) ▸ hd_ur_r; omega
  have hd_nv : cycDist (nextIdx r) (nextIdx v) = cycDist (nextIdx r) v + 1 :=
    cycDist_nextIdx_right hℓ (nextIdx r) v hnv_ne_ur
  have hnnv_ne_ur : nextIdx (nextIdx v) ≠ nextIdx r := fun h => by
    have : cycDist (nextIdx r) (nextIdx v) = ℓ - 1 := (nextIdx_injective hℓ h) ▸ hd_ur_r; omega
  have hd_nnv : cycDist (nextIdx r) (nextIdx (nextIdx v)) = cycDist (nextIdx r) v + 2 := by
    have := cycDist_nextIdx_right hℓ (nextIdx r) (nextIdx v) hnnv_ne_ur; omega
  have hnv_ne_s : nextIdx v ≠ s := fun h =>
    bmsv5_obs1_no_adj C hmax hK_out hne (by omega) hr hs hrs hP hxr
      (isSegVertex_nextIdx C A_idx hne hs (hA_no_consec s hs)) (h ▸ hxr_nnv)
  have hv_ne_s : v ≠ s := fun h =>
    bmsv5_obs2_no_adj_us_next C hmax hK_out hne hA_no_consec hr hs hrs hP hxr (h ▸ hxr_nnv)
  have hdv_ne_ps : cycDist (nextIdx r) v + 1 ≠ cycDist (nextIdx r) s := fun h =>
    hnv_ne_s (cycDist_eq_of_eq_mod (hd_nv.trans h))
  have hdv_ne_s : cycDist (nextIdx r) v ≠ cycDist (nextIdx r) s := fun h => hv_ne_s (cycDist_eq_of_eq_mod h)
  obtain ⟨P, hneP, hPlen, hPnd, hPch, hPK, hPhd, hPlt⟩ := hP
  by_cases hvs : cycDist (nextIdx r) v + 2 ≤ cycDist (nextIdx r) s
  · let a1 := arcRev C s (nextIdx (nextIdx v))
    let a2 := arcRev C x_r (nextIdx r)
    let a3 := arcFwd C (nextIdx x_r) v
    let a4 := arcRev C x_s (nextIdx s)
    let a5 := arcFwd C (nextIdx x_s) r
    have hne1 : a1 ≠ [] := by intro h; have := congrArg List.length h; simp [a1, arcRev_length] at this
    have hne2 : a2 ≠ [] := by intro h; have := congrArg List.length h; simp [a2, arcRev_length] at this
    have hne3 : a3 ≠ [] := by intro h; have := congrArg List.length h; simp [a3, arcFwd_length] at this
    have hne4 : a4 ≠ [] := by intro h; have := congrArg List.length h; simp [a4, arcRev_length] at this
    have hne5 : a5 ≠ [] := by intro h; have := congrArg List.length h; simp [a5, arcFwd_length] at this
    have ht1 := cycDist_add_of_le (nextIdx r) (nextIdx (nextIdx v)) s (by omega)
    have ht3 := cycDist_add_of_le (nextIdx r) (nextIdx x_r) v (by omega)
    have ht4 := cycDist_add_of_le (nextIdx r) (nextIdx s) x_s hle_us_xs
    have ht5 := cycDist_add_of_le (nextIdx r) (nextIdx x_s) r hle_nxs_r
    let L : List W := P ++ a1 ++ a2 ++ a3 ++ a4 ++ a5
    have hlenL : L.length = P.length + (ℓ - 1) := by
      simp only [L, a1, a2, a3, a4, a5, List.length_append, arcFwd_length, arcRev_length]; omega
    have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL; omega
    have hndL : L.Nodup := by
      have heq : L = ([P, a1, a2, a3, a4, a5]).flatten := by simp [L, List.append_assoc]
      rw [heq]
      apply nodup_concat_of_pairwise_disj
      · intro B hB; simp at hB
        rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hPnd
        · exact arcRev_nodup C _ _
        · exact arcRev_nodup C _ _
        · exact arcFwd_nodup C _ _
        · exact arcRev_nodup C _ _
        · exact arcFwd_nodup C _ _
      · have hd0 : cycDist (nextIdx r) (nextIdx r) = 0 := cycDist_self _
        have hi1 := arcRev_in_interval C (base := nextIdx r) (p := nextIdx (nextIdx v)) (q := s) (by omega)
        have hi2 := arcRev_in_interval C (base := nextIdx r) (p := nextIdx r) (q := x_r) (by rw [hd0]; exact Nat.zero_le _)
        have hi3 := arcFwd_in_interval C (base := nextIdx r) (p := nextIdx x_r) (q := v) (by omega)
        have hi4 := arcRev_in_interval C (base := nextIdx r) (p := nextIdx s) (q := x_s) hle_us_xs
        have hi5 := arcFwd_in_interval C (base := nextIdx r) (p := nextIdx x_s) (q := r) hle_nxs_r
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, List.Pairwise.nil, and_true]
        exact ⟨⟨list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcRev_verts C _ _ hz),
                list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcRev_verts C _ _ hz),
                list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz),
                list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcRev_verts C _ _ hz),
                list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz)⟩,
               ⟨disj_of_cycDist_intervals C hi1 hi2 (by omega),
                disj_of_cycDist_intervals C hi1 hi3 (by omega),
                disj_of_cycDist_intervals C hi1 hi4 (by omega),
                disj_of_cycDist_intervals C hi1 hi5 (by omega)⟩,
               ⟨disj_of_cycDist_intervals C hi2 hi3 (by omega),
                disj_of_cycDist_intervals C hi2 hi4 (by omega),
                disj_of_cycDist_intervals C hi2 hi5 (by omega)⟩,
               ⟨disj_of_cycDist_intervals C hi3 hi4 (by omega),
                disj_of_cycDist_intervals C hi3 hi5 (by omega)⟩,
               disj_of_cycDist_intervals C hi4 hi5 (by omega),
               fun _ h => False.elim h⟩
    have hc1 : (P ++ a1).IsChain H.Adj :=
      isChain_append_of_adj hPch (arcRev_isChain C _ _) hneP hne1
        (by simp only [a1, arcRev_head]; exact hPlt)
    have hc2 : (P ++ a1 ++ a2).IsChain H.Adj :=
      isChain_append_of_adj hc1 (arcRev_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne1) hne2
        (by rw [List.getLast_append_of_ne_nil _ hne1]; simp only [a1, a2, arcRev_getLast, arcRev_head]; exact hxr_nnv.symm)
    have hc3 : (P ++ a1 ++ a2 ++ a3).IsChain H.Adj :=
      isChain_append_of_adj hc2 (arcFwd_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne2) hne3
        (by rw [List.getLast_append_of_ne_nil _ hne2]; simp only [a2, a3, arcRev_getLast, arcFwd_head]; exact hxr.2.2)
    have hc4 : (P ++ a1 ++ a2 ++ a3 ++ a4).IsChain H.Adj :=
      isChain_append_of_adj hc3 (arcRev_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne3) hne4
        (by rw [List.getLast_append_of_ne_nil _ hne3]; simp only [a3, a4, arcFwd_getLast, arcRev_head]; exact hxs_v.symm)
    have hcL : L.IsChain H.Adj :=
      isChain_append_of_adj hc4 (arcFwd_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne4) hne5
        (by rw [List.getLast_append_of_ne_nil _ hne4]; simp only [a4, a5, arcRev_getLast, arcFwd_head]; exact hxs.2.2)
    have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
      have hlast : L.getLast hneL = C.f r := by
        dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne5]; exact arcFwd_getLast C _ _
      have hhead : L.head hneL = P.head hneP :=
        head_of_eq_append hneL hneP (R := a1 ++ (a2 ++ (a3 ++ (a4 ++ a5)))) (by simp only [L, List.append_assoc])
      rw [hlast, hhead]; exact hPhd
    exact (hmax L.length (by omega)).false (CycleVec.ofList L (by omega) hndL hcL hwrapL)
  · let a1 := arcRev C s (nextIdx x_r)
    let a2 := arcFwd C (nextIdx r) x_r
    let a3 := arcFwd C (nextIdx (nextIdx v)) x_s
    let a4 := arcRev C v (nextIdx s)
    let a5 := arcFwd C (nextIdx x_s) r
    have hne1 : a1 ≠ [] := by intro h; have := congrArg List.length h; simp [a1, arcRev_length] at this
    have hne2 : a2 ≠ [] := by intro h; have := congrArg List.length h; simp [a2, arcFwd_length] at this
    have hne3 : a3 ≠ [] := by intro h; have := congrArg List.length h; simp [a3, arcFwd_length] at this
    have hne4 : a4 ≠ [] := by intro h; have := congrArg List.length h; simp [a4, arcRev_length] at this
    have hne5 : a5 ≠ [] := by intro h; have := congrArg List.length h; simp [a5, arcFwd_length] at this
    have ht1 := cycDist_add_of_le (nextIdx r) (nextIdx x_r) s hle_nxr_s
    have ht3 := cycDist_add_of_le (nextIdx r) (nextIdx (nextIdx v)) x_s (by omega)
    have ht4 := cycDist_add_of_le (nextIdx r) (nextIdx s) v (by omega)
    have ht5 := cycDist_add_of_le (nextIdx r) (nextIdx x_s) r hle_nxs_r
    let L : List W := P ++ a1 ++ a2 ++ a3 ++ a4 ++ a5
    have hlenL : L.length = P.length + (ℓ - 1) := by
      simp only [L, a1, a2, a3, a4, a5, List.length_append, arcFwd_length, arcRev_length]; omega
    have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL; omega
    have hndL : L.Nodup := by
      have heq : L = ([P, a1, a2, a3, a4, a5]).flatten := by simp [L, List.append_assoc]
      rw [heq]
      apply nodup_concat_of_pairwise_disj
      · intro B hB; simp at hB
        rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hPnd
        · exact arcRev_nodup C _ _
        · exact arcFwd_nodup C _ _
        · exact arcFwd_nodup C _ _
        · exact arcRev_nodup C _ _
        · exact arcFwd_nodup C _ _
      · have hd0 : cycDist (nextIdx r) (nextIdx r) = 0 := cycDist_self _
        have hi1 := arcRev_in_interval C (base := nextIdx r) (p := nextIdx x_r) (q := s) hle_nxr_s
        have hi2 := arcFwd_in_interval C (base := nextIdx r) (p := nextIdx r) (q := x_r) (by rw [hd0]; exact Nat.zero_le _)
        have hi3 := arcFwd_in_interval C (base := nextIdx r) (p := nextIdx (nextIdx v)) (q := x_s) (by omega)
        have hi4 := arcRev_in_interval C (base := nextIdx r) (p := nextIdx s) (q := v) (by omega)
        have hi5 := arcFwd_in_interval C (base := nextIdx r) (p := nextIdx x_s) (q := r) hle_nxs_r
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, List.Pairwise.nil, and_true]
        exact ⟨⟨list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcRev_verts C _ _ hz),
                list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz),
                list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz),
                list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcRev_verts C _ _ hz),
                list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz)⟩,
               ⟨disj_of_cycDist_intervals C hi1 hi2 (by omega),
                disj_of_cycDist_intervals C hi1 hi3 (by omega),
                disj_of_cycDist_intervals C hi1 hi4 (by omega),
                disj_of_cycDist_intervals C hi1 hi5 (by omega)⟩,
               ⟨disj_of_cycDist_intervals C hi2 hi3 (by omega),
                disj_of_cycDist_intervals C hi2 hi4 (by omega),
                disj_of_cycDist_intervals C hi2 hi5 (by omega)⟩,
               ⟨disj_of_cycDist_intervals C hi3 hi4 (by omega),
                disj_of_cycDist_intervals C hi3 hi5 (by omega)⟩,
               disj_of_cycDist_intervals C hi4 hi5 (by omega),
               fun _ h => False.elim h⟩
    have hc1 : (P ++ a1).IsChain H.Adj :=
      isChain_append_of_adj hPch (arcRev_isChain C _ _) hneP hne1
        (by simp only [a1, arcRev_head]; exact hPlt)
    have hc2 : (P ++ a1 ++ a2).IsChain H.Adj :=
      isChain_append_of_adj hc1 (arcFwd_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne1) hne2
        (by rw [List.getLast_append_of_ne_nil _ hne1]; simp only [a1, a2, arcRev_getLast, arcFwd_head]; exact hxr.2.2.symm)
    have hc3 : (P ++ a1 ++ a2 ++ a3).IsChain H.Adj :=
      isChain_append_of_adj hc2 (arcFwd_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne2) hne3
        (by rw [List.getLast_append_of_ne_nil _ hne2]; simp only [a2, a3, arcFwd_getLast, arcFwd_head]; exact hxr_nnv)
    have hc4 : (P ++ a1 ++ a2 ++ a3 ++ a4).IsChain H.Adj :=
      isChain_append_of_adj hc3 (arcRev_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne3) hne4
        (by rw [List.getLast_append_of_ne_nil _ hne3]; simp only [a3, a4, arcFwd_getLast, arcRev_head]; exact hxs_v)
    have hcL : L.IsChain H.Adj :=
      isChain_append_of_adj hc4 (arcFwd_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne4) hne5
        (by rw [List.getLast_append_of_ne_nil _ hne4]; simp only [a4, a5, arcRev_getLast, arcFwd_head]; exact hxs.2.2)
    have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
      have hlast : L.getLast hneL = C.f r := by
        dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne5]; exact arcFwd_getLast C _ _
      have hhead : L.head hneL = P.head hneP :=
        head_of_eq_append hneL hneP (R := a1 ++ (a2 ++ (a3 ++ (a4 ++ a5)))) (by simp only [L, List.append_assoc])
      rw [hlast, hhead]; exact hPhd
    exact (hmax L.length (by omega)).false (CycleVec.ofList L (by omega) hndL hcL hwrapL)

end BMSV5Part1

end WOWII190
