import WOWII190.Defs
import WOWII190.DelZ_OneTough_Part1
import WOWII190.ChvatalErdos

/-!
# `R38_S3_CellB.lean` — public CDS-gluing machinery for cell (B) (task-27)

Public re-implementation (do NOT touch `Theorem_S3_N9to13_Cut.lean` 1e665ced):
- `CompCDS_k G C u k` — component-level connected-dominating-set saving `k`.
- `compCDS_k_mono`, `reachIn_mono_sub`.
- `ls6_of_compCDS_gluing` — `C0,C1` partition `V\{u}`, `6 ≤ k0+k1` ⇒ `6 ≤ Ls G`.
- `ls6_of_lollipop` — the deg-2-`z` lollipop: `z ∈ C0` dominated by `u` as an extra leaf, with
  `CompCDS_k G (C0.erase z) u 2` on the remainder and `CompCDS_k G C1 u 3`, gives `6 ≤ Ls G`.

0 `sorry`, 0 custom axioms, NO `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Component-level CDS saving `k`: `E ⊆ C` with `|E| + k ≤ |C|`, `insert u E` connected and
dominating every vertex of `C`. -/
def CompCDS_k (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (u : V) (k : ℕ) : Prop :=
  ∃ E ⊆ C, E.card + k ≤ C.card ∧ IsConnectedSet G (insert u E) ∧
    ∀ v ∈ C, ∃ d ∈ insert u E, d ∈ closedN G v

lemma compCDS_k_mono (G : SimpleGraph V) [DecidableRel G.Adj]
    {C : Finset V} {u : V} {k1 k2 : ℕ} (hle : k2 ≤ k1) (h : CompCDS_k G C u k1) :
    CompCDS_k G C u k2 := by
  obtain ⟨E, hEsub, hEcard, hEconn, hEdom⟩ := h
  exact ⟨E, hEsub, by omega, hEconn, hEdom⟩

/-- `ReachIn` is monotone in the vertex set. -/
lemma reachIn_mono_sub (G : SimpleGraph V) {C D : Finset V} (h : C ⊆ D) {a b : V} :
    ReachIn G C a b → ReachIn G D a b := by
  rintro ⟨p, hp⟩
  exact ⟨p, fun w hw => h (hp w hw)⟩

/-- **CDS gluing**: if `C0, C1` partition `V \ {u}` and satisfy `CompCDS_k` with `6 ≤ k0 + k1`,
then `6 ≤ Ls G`. -/
theorem ls6_of_compCDS_gluing (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (C0 C1 : Finset V) (hdisj : Disjoint C0 C1) (hcover : Finset.univ.erase u = C0 ∪ C1)
    {k0 k1 : ℕ} (hk : 6 ≤ k0 + k1) (h0 : CompCDS_k G C0 u k0) (h1 : CompCDS_k G C1 u k1) :
    (6 : ℝ) ≤ Ls G := by
  obtain ⟨E0, _, hE0card, hE0conn, hE0dom⟩ := h0
  obtain ⟨E1, _, hE1card, hE1conn, hE1dom⟩ := h1
  let D : Finset V := insert u (E0 ∪ E1)
  have hE0subD : insert u E0 ⊆ D := fun w hw => by
    rcases Finset.mem_insert.mp hw with hwu | hw0
    · rw [hwu]; exact Finset.mem_insert_self u _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left E1 hw0)
  have hE1subD : insert u E1 ⊆ D := fun w hw => by
    rcases Finset.mem_insert.mp hw with hwu | hw1
    · rw [hwu]; exact Finset.mem_insert_self u _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right E0 hw1)
  have hreach_u : ∀ w ∈ D, ReachIn G D w u := fun w hw => by
    rcases Finset.mem_insert.mp hw with hwu | hw'
    · rw [hwu]; exact rIn_refl G D (Finset.mem_insert_self u _)
    · rcases Finset.mem_union.mp hw' with hw0 | hw1
      · exact reachIn_mono_sub G hE0subD (hE0conn.2 w (Finset.mem_insert_of_mem hw0) u (Finset.mem_insert_self u _))
      · exact reachIn_mono_sub G hE1subD (hE1conn.2 w (Finset.mem_insert_of_mem hw1) u (Finset.mem_insert_self u _))
  have hDconn : IsConnectedSet G D :=
    ⟨⟨u, Finset.mem_insert_self u _⟩, fun x hx y hy =>
      rIn_trans G D (hreach_u x hx) (rIn_symm G D (hreach_u y hy))⟩
  have hDdom : IsDomSet G D := fun v => by
    by_cases hvu : v = u
    · subst v; exact ⟨u, Finset.mem_insert_self u _, Finset.mem_insert_self u _⟩
    · have hvU : v ∈ C0 ∪ C1 := by rw [← hcover]; exact Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩
      rcases Finset.mem_union.mp hvU with hv0 | hv1
      · obtain ⟨d, hd0, hdcl⟩ := hE0dom v hv0; exact ⟨d, hE0subD hd0, hdcl⟩
      · obtain ⟨d, hd1, hdcl⟩ := hE1dom v hv1; exact ⟨d, hE1subD hd1, hdcl⟩
  have hC0C1 : C0.card + C1.card = Fintype.card V - 1 := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [← hcover, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at h1
    omega
  have hn6 : 6 ≤ Fintype.card V := by omega
  have hDcard : D.card ≤ Fintype.card V - 6 := by
    dsimp [D]
    calc (insert u (E0 ∪ E1)).card ≤ (E0 ∪ E1).card + 1 := Finset.card_insert_le _ _
      _ ≤ E0.card + E1.card + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ Fintype.card V - 6 := by omega
  have h6le : (6 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by exact_mod_cast (by omega : 6 ≤ Fintype.card V - D.card)
  exact h6le.trans (ls_ge_of_cds G D hDconn hDdom)

/-- **Lollipop gluing** (deg-2 `z` variant): `z ∈ C0` is dominated by `u` as an extra leaf;
`C0.erase z` contributes `CompCDS_k 2` and `C1` contributes `CompCDS_k 3`, so `6 ≤ Ls G`. -/
theorem ls6_of_lollipop (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (C0 C1 : Finset V) (z : V) (hzC0 : z ∈ C0) (huz : G.Adj u z)
    (hdisj : Disjoint C0 C1) (hcover : Finset.univ.erase u = C0 ∪ C1)
    (hC0z : CompCDS_k G (C0.erase z) u 2) (hC1 : CompCDS_k G C1 u 3) :
    (6 : ℝ) ≤ Ls G := by
  obtain ⟨E0, _, hE0card, hE0conn, hE0dom⟩ := hC0z
  obtain ⟨E1, _, hE1card, hE1conn, hE1dom⟩ := hC1
  let D : Finset V := insert u (E0 ∪ E1)
  have hE0subD : insert u E0 ⊆ D := fun w hw => by
    rcases Finset.mem_insert.mp hw with hwu | hw0
    · rw [hwu]; exact Finset.mem_insert_self u _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left E1 hw0)
  have hE1subD : insert u E1 ⊆ D := fun w hw => by
    rcases Finset.mem_insert.mp hw with hwu | hw1
    · rw [hwu]; exact Finset.mem_insert_self u _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right E0 hw1)
  have hreach_u : ∀ w ∈ D, ReachIn G D w u := fun w hw => by
    rcases Finset.mem_insert.mp hw with hwu | hw'
    · rw [hwu]; exact rIn_refl G D (Finset.mem_insert_self u _)
    · rcases Finset.mem_union.mp hw' with hw0 | hw1
      · exact reachIn_mono_sub G hE0subD (hE0conn.2 w (Finset.mem_insert_of_mem hw0) u (Finset.mem_insert_self u _))
      · exact reachIn_mono_sub G hE1subD (hE1conn.2 w (Finset.mem_insert_of_mem hw1) u (Finset.mem_insert_self u _))
  have hDconn : IsConnectedSet G D :=
    ⟨⟨u, Finset.mem_insert_self u _⟩, fun x hx y hy =>
      rIn_trans G D (hreach_u x hx) (rIn_symm G D (hreach_u y hy))⟩
  have huz' : G.Adj z u := huz.symm
  have hu_closed_z : u ∈ closedN G z := by
    dsimp [closedN]
    exact Finset.mem_insert_of_mem ((G.mem_neighborFinset z u).mpr huz')
  have hDdom : IsDomSet G D := fun v => by
    by_cases hvu : v = u
    · subst v; exact ⟨u, Finset.mem_insert_self u _, Finset.mem_insert_self u _⟩
    · have hvU : v ∈ C0 ∪ C1 := by rw [← hcover]; exact Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩
      rcases Finset.mem_union.mp hvU with hv0 | hv1
      · by_cases hvz : v = z
        · subst v; exact ⟨u, Finset.mem_insert_self u _, hu_closed_z⟩
        · have hvE : v ∈ C0.erase z := Finset.mem_erase.mpr ⟨hvz, hv0⟩
          obtain ⟨d, hd0, hdcl⟩ := hE0dom v hvE
          exact ⟨d, hE0subD hd0, hdcl⟩
      · obtain ⟨d, hd1, hdcl⟩ := hE1dom v hv1
        exact ⟨d, hE1subD hd1, hdcl⟩
  have hC0C1 : C0.card + C1.card = Fintype.card V - 1 := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [← hcover, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at h1
    omega
  have hC0z_card : (C0.erase z).card = C0.card - 1 := by
    exact Finset.card_erase_of_mem hzC0
  have hDcard : D.card ≤ Fintype.card V - 6 := by
    dsimp [D]
    calc (insert u (E0 ∪ E1)).card ≤ (E0 ∪ E1).card + 1 := Finset.card_insert_le _ _
      _ ≤ E0.card + E1.card + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ (C0.erase z).card - 2 + (C1.card - 3) + 1 := by omega
      _ = Fintype.card V - 6 := by omega
  have h6le : (6 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by exact_mod_cast (by omega : 6 ≤ Fintype.card V - D.card)
  exact h6le.trans (ls_ge_of_cds G D hDconn hDdom)

private lemma reachIn_pathVec_range (G : SimpleGraph V) {k : ℕ} (P : PathVec G k)
    (E : Finset V) {i j : Fin (k + 1)} (hij : i.val ≤ j.val)
    (hE : ∀ m : Fin (k + 1), i.val ≤ m.val → m.val ≤ j.val → P.f m ∈ E) :
    ReachIn G E (P.f i) (P.f j) := by
  have hile : i.val ≤ k := Nat.le_of_lt_succ i.isLt
  have hjle : j.val ≤ k := Nat.le_of_lt_succ j.isLt
  have hstep : ∀ (n : Fin k), i.val ≤ n.val → n.val < j.val →
      ReachIn G E (P.f n.castSucc) (P.f n.succ) := by
    intro n hn hnl
    exact rIn_step G E
      (hE n.castSucc hn (Nat.le_of_lt hnl))
      (hE n.succ (Nat.le_trans hn (Nat.le_succ n.val)) (Nat.succ_le_of_lt hnl))
      (P.adj n)
  let finOf (s : ℕ) (hs : s ≤ j.val) : Fin (k + 1) := ⟨s, Nat.lt_succ_of_le (Nat.le_trans hs hjle)⟩
  have hchain : ∀ (t : ℕ) (hit : i.val ≤ t) (htj : t ≤ j.val),
      ReachIn G E (P.f i) (P.f (finOf t htj)) := by
    intro t
    induction t with
    | zero =>
      intro hit htj
      have hi0 : i.val = 0 := by omega
      have hii : i = finOf 0 htj := Fin.ext (by omega)
      simpa [hii] using (rIn_refl G E (hE i (le_refl _) hij))
    | succ t ih =>
      intro hit htj
      by_cases hieq : i.val = t + 1
      · have hii : i = finOf (t + 1) htj := Fin.ext (by omega)
        simpa [hii] using (rIn_refl G E (hE i (le_refl _) hij))
      · have hit' : i.val ≤ t := by omega
        have htj' : t ≤ j.val := by omega
        have hprev : ReachIn G E (P.f i) (P.f (finOf t htj')) := ih hit' htj'
        have hsl : t < j.val := by omega
        have hsk : t < k := Nat.lt_of_lt_of_le hsl hjle
        have hstepd : ReachIn G E (P.f (finOf t htj')) (P.f (finOf (t + 1) htj)) := by
          simpa [finOf, Fin.castSucc, Fin.succ] using (hstep ⟨t, hsk⟩ hit' hsl)
        exact rIn_trans G E hprev hstepd
  have hfull : ReachIn G E (P.f i) (P.f (finOf j.val (le_refl _))) := hchain j.val hij (le_refl _)
  have hlast : finOf j.val (le_refl _) = j := by apply Fin.ext; rfl
  simpa [hlast, finOf] using hfull

/-- **Bridge**: a Hamilton path `P` of `C` (covering all of `C`, starting at a neighbour of `u`)
plus `u` adjacent to an *internal* vertex of `P` gives `CompCDS_k G C u 2`. -/
theorem compCDS_k_two_of_hamPath_internal (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u : V) {k : ℕ} (hC3 : 3 ≤ C.card)
    (P : PathVec G k) (hkC : k + 1 = C.card)
    (hPcov : ∀ i : Fin (k + 1), P.f i ∈ C) (hPsurj : ∀ v ∈ C, ∃ i : Fin (k + 1), P.f i = v)
    (x : V) (hux : G.Adj u x)
    (hxint : ∃ i : Fin (k + 1), P.f i = x ∧ i ≠ 0 ∧ i ≠ Fin.last k) :
    CompCDS_k G C u 2 := by
  classical
  obtain ⟨xi, hxi, hxi0, hxil⟩ := hxint
  have hk2 : 2 ≤ k := by omega
  let one : Fin (k + 1) := ⟨1, by omega⟩
  let penult : Fin (k + 1) := ⟨k - 1, by omega⟩
  let E : Finset V := (C.erase (P.f 0)).erase (P.f (Fin.last k))
  have hE_mem : ∀ v, v ∈ E ↔ v ∈ C ∧ v ≠ P.f 0 ∧ v ≠ P.f (Fin.last k) := by
    intro v; simp only [E, Finset.mem_erase]; tauto
  have hP0C : P.f 0 ∈ C := hPcov 0
  have hPlC : P.f (Fin.last k) ∈ C := hPcov (Fin.last k)
  have hend_ne : P.f 0 ≠ P.f (Fin.last k) := by
    intro h
    have hinj := P.inj h
    have hval : (0 : Fin (k + 1)).val = (Fin.last k).val := congrArg Fin.val hinj
    have h0k : (0 : ℕ) ≠ k := by omega
    exact h0k (by simpa [Fin.last] using hval)
  have hEcard : E.card + 2 ≤ C.card := by
    have h1 : (C.erase (P.f 0)).card = C.card - 1 := Finset.card_erase_of_mem hP0C
    have hmem : P.f (Fin.last k) ∈ C.erase (P.f 0) := Finset.mem_erase.mpr ⟨hend_ne.symm, hPlC⟩
    have h2 : E.card = (C.erase (P.f 0)).card - 1 := by
      dsimp [E]; exact Finset.card_erase_of_mem hmem
    calc E.card + 2 = (C.erase (P.f 0)).card - 1 + 2 := by rw [h2]
      _ = (C.card - 1) - 1 + 2 := by rw [h1]
      _ = C.card := by omega
      _ ≤ C.card := le_rfl
  have hP_in_E : ∀ i : Fin (k + 1), i ≠ 0 → i ≠ Fin.last k → P.f i ∈ E := by
    intro i hi0 hil
    rw [hE_mem]
    exact ⟨hPcov i, by
      intro h; exact hi0 (by apply Fin.ext; exact congrArg Fin.val (P.inj h)), by
      intro h; exact hil (by apply Fin.ext; exact congrArg Fin.val (P.inj h))⟩
  have hE_nonempty : E.Nonempty := by
    refine ⟨P.f one, ?_⟩
    apply hP_in_E one
    · exact Fin.ne_of_val_ne (by change 1 ≠ 0; omega)
    · exact Fin.ne_of_val_ne (by change 1 ≠ k; omega)
  have hreach1 : ∀ a ∈ E, ReachIn G E (P.f one) a := by
    intro a ha
    rw [hE_mem] at ha
    obtain ⟨haC, ha0, hal⟩ := ha
    obtain ⟨i, hi⟩ := hPsurj a haC
    have hi1 : 1 ≤ i.val := by
      by_contra h; have hi0 : i.val = 0 := by omega
      have hP : P.f i = P.f 0 := by congr; exact Fin.ext hi0
      exact ha0 (hi.symm.trans hP)
    have hil : i.val ≤ k - 1 := by
      have hin : i.val ≤ k := Nat.le_of_lt_succ i.isLt
      have hilast : i.val ≠ k := by
        intro h; have hP : P.f i = P.f (Fin.last k) := by congr; exact Fin.ext (by omega : i.val = k)
        exact hal (hi.symm.trans hP)
      omega
    have hreach := reachIn_pathVec_range G P E (show one.val ≤ i.val by simpa [one] using hi1)
      (fun m hm1 hm2 =>
        have hm1' : 1 ≤ m.val := by simpa [one] using hm1
        have hm2' : m.val ≤ i.val := hm2
        have hkpos : 0 < k := Nat.lt_of_lt_of_le (by norm_num : 0 < 2) hk2
        have hm_ne0 : m ≠ 0 := by
          apply Fin.ne_of_val_ne
          exact Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hm1')
        have hm_nek : m ≠ Fin.last k := by
          apply Fin.ne_of_val_ne
          exact Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hm2' hil) (Nat.pred_lt (Nat.ne_of_gt hkpos)))
        hP_in_E m hm_ne0 hm_nek)
    rwa [hi] at hreach
  have hEconn : IsConnectedSet G E := by
    refine ⟨hE_nonempty, ?_⟩
    intro a ha b hb
    exact rIn_trans G E (rIn_symm G E (hreach1 a ha)) (hreach1 b hb)
  have hxE : x ∈ E := by
    rw [← hxi]
    exact hP_in_E xi hxi0 hxil
  have hinsE : IsConnectedSet G (insert u E) :=
    isConnectedSet_insert_of_adj G hEconn hxE hux
  have hEdom : ∀ v ∈ C, ∃ d ∈ insert u E, d ∈ closedN G v := by
    intro v hv
    by_cases hv0 : v = P.f 0
    · subst v
      refine ⟨P.f one, Finset.mem_insert_of_mem (hP_in_E one (Fin.ne_of_val_ne (by change 1 ≠ 0; omega)) (Fin.ne_of_val_ne (by change 1 ≠ k; omega))), ?_⟩
      dsimp [closedN]
      exact Finset.mem_insert_of_mem ((G.mem_neighborFinset (P.f 0) (P.f one)).mpr (by
        have h0 : G.Adj (P.f (⟨0, by omega⟩ : Fin k).castSucc) (P.f (⟨0, by omega⟩ : Fin k).succ) := P.adj ⟨0, by omega⟩
        have hcast : (⟨0, by omega⟩ : Fin k).castSucc = 0 := by apply Fin.ext; simp
        have hsucc : (⟨0, by omega⟩ : Fin k).succ = one := by apply Fin.ext; simp [one]
        rwa [hcast, hsucc] at h0))
    · by_cases hvl : v = P.f (Fin.last k)
      · subst v
        refine ⟨P.f penult, Finset.mem_insert_of_mem (hP_in_E penult (Fin.ne_of_val_ne (by change k - 1 ≠ 0; omega)) (Fin.ne_of_val_ne (by change k - 1 ≠ k; omega))), ?_⟩
        dsimp [closedN]
        exact Finset.mem_insert_of_mem ((G.mem_neighborFinset (P.f (Fin.last k)) (P.f penult)).mpr (by
          have h0 : G.Adj (P.f (⟨k - 1, by omega⟩ : Fin k).succ) (P.f (⟨k - 1, by omega⟩ : Fin k).castSucc) := (P.adj ⟨k - 1, by omega⟩).symm
          have hsucc : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := by
            apply Fin.ext
            have hkpos : 0 < k := Nat.lt_of_lt_of_le (by norm_num : 0 < 2) hk2
            simpa [Fin.succ, Fin.last] using Nat.succ_pred_eq_of_pos hkpos
          have hcast : (⟨k - 1, by omega⟩ : Fin k).castSucc = penult := by apply Fin.ext; simp [penult, Fin.castSucc]
          rwa [hsucc, hcast] at h0))
      · have hvE : v ∈ E := by
          rw [hE_mem]; exact ⟨hv, hv0, hvl⟩
        refine ⟨v, Finset.mem_insert_of_mem hvE, ?_⟩
        dsimp [closedN]; exact Finset.mem_insert_self v _
  refine ⟨E, ?_, hEcard, hinsE, hEdom⟩
  intro v hv
  rw [hE_mem] at hv
  exact hv.1

/-- **Chord at an endpoint ⇒ 3-leaf CDS** (main case `x = v_i`, `1 ≤ i ≤ m-4`):
Hamilton path `P` of `C`, `u ~ v0` and `u ~ q`, chord `q−x`; witness `E = C \ {v0, v_{m-3}, v_{m-2}}`. -/
theorem chord_endpoint_three_leaves (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u : V) {k : ℕ} (hC4 : 4 ≤ C.card) (hkC : k + 1 = C.card)
    (P : PathVec G k) (hPcov : ∀ i : Fin (k + 1), P.f i ∈ C)
    (hPsurj : ∀ v ∈ C, ∃ i : Fin (k + 1), P.f i = v)
    (hP0u : G.Adj u (P.f 0)) (hu1 : G.Adj u (P.f ⟨1, by omega⟩))
    (x : V) (hxq : G.Adj x (P.f (Fin.last k)))
    (hx_chain : ∃ i : Fin (k + 1), P.f i = x ∧ 1 ≤ i.val ∧ i.val ≤ k - 3) :
    CompCDS_k G C u 3 := by
  classical
  obtain ⟨xi, hxi, hxi1, hxi_le⟩ := hx_chain
  have hk3 : 3 ≤ k := by omega
  have hlt23 : k - 3 < k - 2 := by clear xi hxi hxi1 hxi_le; omega
  have hlt21 : k - 3 < k - 1 := by clear xi hxi hxi1 hxi_le; omega
  let one : Fin (k + 1) := ⟨1, by omega⟩
  let pre1 : Fin (k + 1) := ⟨k - 2, by omega⟩
  let pre0 : Fin (k + 1) := ⟨k - 1, by omega⟩
  let E : Finset V := ((C.erase (P.f 0)).erase (P.f pre1)).erase (P.f pre0)
  have hE_mem : ∀ v, v ∈ E ↔ v ∈ C ∧ v ≠ P.f 0 ∧ v ≠ P.f pre1 ∧ v ≠ P.f pre0 := by
    intro v; simp only [E, Finset.mem_erase]; tauto
  have hP0C : P.f 0 ∈ C := hPcov 0
  have hPpre1C : P.f pre1 ∈ C := hPcov pre1
  have hPpre0C : P.f pre0 ∈ C := hPcov pre0
  have hqC : P.f (Fin.last k) ∈ C := hPcov (Fin.last k)
  have h0_ne_pre1 : P.f 0 ≠ P.f pre1 := by
    intro h; have hval := congrArg Fin.val (P.inj h); simp [pre1] at hval; omega
  have h0_ne_pre0 : P.f 0 ≠ P.f pre0 := by
    intro h; have hval := congrArg Fin.val (P.inj h); simp [pre0] at hval; omega
  have hpre1_ne_pre0 : P.f pre1 ≠ P.f pre0 := by
    intro h; have hval := congrArg Fin.val (P.inj h); simp [pre1, pre0] at hval; omega
  have hEcard : E.card + 3 ≤ C.card := by
    have h1 : (C.erase (P.f 0)).card = C.card - 1 := Finset.card_erase_of_mem hP0C
    have hpre1mem : P.f pre1 ∈ C.erase (P.f 0) := Finset.mem_erase.mpr ⟨h0_ne_pre1.symm, hPpre1C⟩
    have h2 : ((C.erase (P.f 0)).erase (P.f pre1)).card = (C.erase (P.f 0)).card - 1 := Finset.card_erase_of_mem hpre1mem
    have hpre0mem : P.f pre0 ∈ (C.erase (P.f 0)).erase (P.f pre1) := Finset.mem_erase.mpr ⟨hpre1_ne_pre0.symm, Finset.mem_erase.mpr ⟨h0_ne_pre0.symm, hPpre0C⟩⟩
    have h3 : E.card = ((C.erase (P.f 0)).erase (P.f pre1)).card - 1 := by
      dsimp [E]; exact Finset.card_erase_of_mem hpre0mem
    calc E.card + 3 = ((C.erase (P.f 0)).erase (P.f pre1)).card - 1 + 3 := by rw [h3]
      _ = (C.erase (P.f 0)).card - 1 - 1 + 3 := by rw [h2]
      _ = (C.card - 1) - 1 - 1 + 3 := by rw [h1]
      _ = C.card := by omega
      _ ≤ C.card := le_rfl
  have hP_in_E : ∀ i : Fin (k + 1), i ≠ 0 → i ≠ pre1 → i ≠ pre0 → P.f i ∈ E := by
    intro i hi0 hi1 hi2
    rw [hE_mem]
    exact ⟨hPcov i, by
      intro h; exact hi0 (by apply Fin.ext; exact congrArg Fin.val (P.inj h)), by
      intro h; exact hi1 (by apply Fin.ext; exact congrArg Fin.val (P.inj h)), by
      intro h; exact hi2 (by apply Fin.ext; exact congrArg Fin.val (P.inj h))⟩
  have hqE : P.f (Fin.last k) ∈ E := by
    apply hP_in_E (Fin.last k)
    · exact Fin.ne_of_val_ne (by change k ≠ 0; omega)
    · exact Fin.ne_of_val_ne (by change k ≠ k - 2; omega)
    · exact Fin.ne_of_val_ne (by change k ≠ k - 1; omega)
  have hxE : x ∈ E := by
    rw [← hxi]
    apply hP_in_E xi
    · exact Fin.ne_of_val_ne (by change xi.val ≠ 0; omega)
    · exact Fin.ne_of_val_ne (by change xi.val ≠ k - 2; omega)
    · exact Fin.ne_of_val_ne (by change xi.val ≠ k - 1; omega)
  have hP_in_E_between : ∀ (b : Fin (k + 1)) (m : Fin (k + 1)), 1 ≤ m.val → m.val ≤ b.val → b.val ≤ k - 3 → P.f m ∈ E := by
    intro b m hm1 hm2 hb
    have hmne0 : m ≠ 0 := Fin.ne_of_val_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hm1))
    have hmlexi : m.val ≤ k - 3 := Nat.le_trans hm2 hb
    have hmne1 : m ≠ pre1 := Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_of_le_of_lt hmlexi hlt23))
    have hmne2 : m ≠ pre0 := Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_of_le_of_lt hmlexi hlt21))
    exact hP_in_E m hmne0 hmne1 hmne2
  -- reachability inside E: every vertex of E reaches `P.f one` (= v1)
  have hreach1 : ∀ a ∈ E, ReachIn G E (P.f one) a := by
    intro a ha
    rw [hE_mem] at ha
    obtain ⟨haC, ha0, ha1, ha2⟩ := ha
    obtain ⟨i, hi⟩ := hPsurj a haC
    have hi_ne0 : i ≠ 0 := by intro h; exact ha0 (by rw [← hi]; exact congrArg P.f (Fin.ext (by simp [h])))
    by_cases hiq : i = Fin.last k
    · rw [hiq] at hi
      have hpath : ReachIn G E (P.f one) (P.f xi) := by
        have := reachIn_pathVec_range G P E (show one.val ≤ xi.val by simpa [one] using hxi1)
          (fun m hm1 hm2 => hP_in_E_between xi m (by simpa [one] using hm1) hm2 hxi_le)
        simpa [hxi] using this
      have hchord : ReachIn G E (P.f xi) (P.f (Fin.last k)) := by
        exact rIn_step G E (by simpa [hxi] using hxE) hqE (by simpa [← hxi] using hxq)
      have htot : ReachIn G E (P.f one) (P.f (Fin.last k)) := rIn_trans G E hpath hchord
      rwa [hi] at htot
    · have hi1 : 1 ≤ i.val := by
        by_contra h; have hi0 : i.val = 0 := by change i.val = 0; omega
        exact hi_ne0 (Fin.ext hi0)
      have hile : i.val ≤ k - 3 := by
        have hin : i.val ≤ k := Nat.le_of_lt_succ i.isLt
        have hine_k : i.val ≠ k := by intro h; exact hiq (Fin.ext h)
        have hine1 : i.val ≠ k - 2 := by
          intro h; exact ha1 (by rw [← hi]; exact congrArg P.f (Fin.ext (by change i.val = k - 2; exact h)))
        have hine0 : i.val ≠ k - 1 := by
          intro h; exact ha2 (by rw [← hi]; exact congrArg P.f (Fin.ext (by change i.val = k - 1; exact h)))
        have hltk : i.val < k := Nat.lt_of_le_of_ne hin hine_k
        have hle1 : i.val ≤ k - 1 := Nat.le_pred_of_lt hltk
        have hlt1 : i.val < k - 1 := Nat.lt_of_le_of_ne hle1 hine0
        have hle2 : i.val ≤ k - 2 := Nat.le_pred_of_lt hlt1
        have hlt2 : i.val < k - 2 := Nat.lt_of_le_of_ne hle2 hine1
        exact Nat.le_pred_of_lt hlt2
      have hpath : ReachIn G E (P.f one) (P.f i) :=
        reachIn_pathVec_range G P E (show one.val ≤ i.val by simpa [one] using hi1)
          (fun m hm1 hm2 => hP_in_E_between i m (by simpa [one] using hm1) hm2 hile)
      rwa [hi] at hpath
  have honeE : P.f one ∈ E := by
    apply hP_in_E one
    · exact Fin.ne_of_val_ne (by change 1 ≠ 0; omega)
    · exact Fin.ne_of_val_ne (by change 1 ≠ k - 2; omega)
    · exact Fin.ne_of_val_ne (by change 1 ≠ k - 1; omega)
  have hE_nonempty : E.Nonempty := ⟨P.f one, honeE⟩
  have hEconn : IsConnectedSet G E := by
    refine ⟨hE_nonempty, ?_⟩
    intro a ha b hb
    exact rIn_trans G E (rIn_symm G E (hreach1 a ha)) (hreach1 b hb)
  have hinsE : IsConnectedSet G (insert u E) :=
    isConnectedSet_insert_of_adj G hEconn honeE hu1
  have hEdom : ∀ v ∈ C, ∃ d ∈ insert u E, d ∈ closedN G v := by
    intro v hv
    by_cases hv0 : v = P.f 0
    · subst v
      refine ⟨P.f one, Finset.mem_insert_of_mem (by
        apply hP_in_E one
        · exact Fin.ne_of_val_ne (by change 1 ≠ 0; omega)
        · exact Fin.ne_of_val_ne (by change 1 ≠ k - 2; omega)
        · exact Fin.ne_of_val_ne (by change 1 ≠ k - 1; omega)), ?_⟩
      dsimp [closedN]
      exact Finset.mem_insert_of_mem ((G.mem_neighborFinset (P.f 0) (P.f one)).mpr (by
        have h0 : G.Adj (P.f (⟨0, by omega⟩ : Fin k).castSucc) (P.f (⟨0, by omega⟩ : Fin k).succ) := P.adj ⟨0, by omega⟩
        have hcast : (⟨0, by omega⟩ : Fin k).castSucc = 0 := by apply Fin.ext; simp
        have hsucc : (⟨0, by omega⟩ : Fin k).succ = one := by apply Fin.ext; simp [one]
        rwa [hcast, hsucc] at h0))
    · by_cases hv1 : v = P.f pre0
      · subst v
        refine ⟨P.f (Fin.last k), Finset.mem_insert_of_mem hqE, ?_⟩
        dsimp [closedN]
        exact Finset.mem_insert_of_mem ((G.mem_neighborFinset (P.f pre0) (P.f (Fin.last k))).mpr (by
          have h0 : G.Adj (P.f (⟨k - 1, by omega⟩ : Fin k).castSucc) (P.f (⟨k - 1, by omega⟩ : Fin k).succ) := P.adj ⟨k - 1, by omega⟩
          have hcast : (⟨k - 1, by omega⟩ : Fin k).castSucc = pre0 := by apply Fin.ext; simp [pre0]
          have hsucc : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := by
            apply Fin.ext
            have hkpos : 0 < k := Nat.lt_of_lt_of_le (by norm_num : 0 < 3) hk3
            simpa [Fin.succ, Fin.last] using Nat.succ_pred_eq_of_pos hkpos
          rwa [hcast, hsucc] at h0))
      · by_cases hv2 : v = P.f pre1
        · subst v
          refine ⟨P.f ⟨k - 3, by omega⟩, Finset.mem_insert_of_mem (by
            apply hP_in_E ⟨k - 3, by omega⟩
            · exact Fin.ne_of_val_ne (by change k - 3 ≠ 0; omega)
            · exact Fin.ne_of_val_ne (by change k - 3 ≠ k - 2; omega)
            · exact Fin.ne_of_val_ne (by change k - 3 ≠ k - 1; omega)), ?_⟩
          dsimp [closedN]
          exact Finset.mem_insert_of_mem ((G.mem_neighborFinset (P.f pre1) (P.f ⟨k - 3, by omega⟩)).mpr (by
            have h0 : G.Adj (P.f (⟨k - 3, by omega⟩ : Fin k).castSucc) (P.f (⟨k - 3, by omega⟩ : Fin k).succ) := P.adj ⟨k - 3, by omega⟩
            have hcast : (⟨k - 3, by omega⟩ : Fin k).castSucc = ⟨k - 3, by omega⟩ := by apply Fin.ext; simp
            have hsucc : (⟨k - 3, by omega⟩ : Fin k).succ = pre1 := by
              apply Fin.ext
              change k - 3 + 1 = k - 2
              omega
            have h0' : G.Adj (P.f ⟨k - 3, by omega⟩) (P.f pre1) := by simpa [hcast, hsucc] using h0
            exact h0'.symm))
        · have hvE : v ∈ E := by
            rw [hE_mem]; exact ⟨hv, hv0, hv2, hv1⟩
          refine ⟨v, Finset.mem_insert_of_mem hvE, ?_⟩
          dsimp [closedN]; exact Finset.mem_insert_self v _
  refine ⟨E, ?_, hEcard, hinsE, hEdom⟩
  intro v hv
  rw [hE_mem] at hv
  exact hv.1

/-- **Chord at the penultimate vertex** (`x = v_{m-3}`): witness `E = C \ {v0, v1, v_{m-2}}`. -/
theorem chord_endpoint_three_leaves_pred (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u : V) {k : ℕ} (hk4 : 4 ≤ k) (hkC : k + 1 = C.card)
    (P : PathVec G k) (hPcov : ∀ i : Fin (k + 1), P.f i ∈ C)
    (hPsurj : ∀ v ∈ C, ∃ i : Fin (k + 1), P.f i = v)
    (hP0u : G.Adj u (P.f 0)) (hqu : G.Adj u (P.f (Fin.last k)))
    (x : V) (hxq : G.Adj x (P.f (Fin.last k))) (hx_pred : x = P.f ⟨k - 2, by omega⟩) :
    CompCDS_k G C u 3 := by
  classical
  have hk3 : 3 ≤ k := by omega
  let one : Fin (k + 1) := ⟨1, by omega⟩
  let two : Fin (k + 1) := ⟨2, by omega⟩
  let pre1 : Fin (k + 1) := ⟨k - 2, by omega⟩
  let pre0 : Fin (k + 1) := ⟨k - 1, by omega⟩
  let E : Finset V := ((C.erase (P.f 0)).erase (P.f one)).erase (P.f pre0)
  have hE_mem : ∀ v, v ∈ E ↔ v ∈ C ∧ v ≠ P.f 0 ∧ v ≠ P.f one ∧ v ≠ P.f pre0 := by
    intro v; simp only [E, Finset.mem_erase]; tauto
  have hP0C : P.f 0 ∈ C := hPcov 0
  have hP1C : P.f one ∈ C := hPcov one
  have hP0C' : P.f pre0 ∈ C := hPcov pre0
  have hqC : P.f (Fin.last k) ∈ C := hPcov (Fin.last k)
  have h0_ne_1 : P.f 0 ≠ P.f one := by
    intro h
    exact Fin.ne_of_val_ne (by change 0 ≠ 1; omega) (P.inj h)
  have h0_ne_pre0 : P.f 0 ≠ P.f pre0 := by
    intro h; have hval := congrArg Fin.val (P.inj h); simp [pre0] at hval; omega
  have h1_ne_pre0 : P.f one ≠ P.f pre0 := by
    intro h; have hval := congrArg Fin.val (P.inj h); simp [one, pre0] at hval; omega
  have hEcard : E.card + 3 ≤ C.card := by
    have h1 : (C.erase (P.f 0)).card = C.card - 1 := Finset.card_erase_of_mem hP0C
    have h1mem : P.f one ∈ C.erase (P.f 0) := Finset.mem_erase.mpr ⟨h0_ne_1.symm, hP1C⟩
    have h2 : ((C.erase (P.f 0)).erase (P.f one)).card = (C.erase (P.f 0)).card - 1 := Finset.card_erase_of_mem h1mem
    have h0mem : P.f pre0 ∈ (C.erase (P.f 0)).erase (P.f one) := Finset.mem_erase.mpr ⟨h1_ne_pre0.symm, Finset.mem_erase.mpr ⟨h0_ne_pre0.symm, hP0C'⟩⟩
    have h3 : E.card = ((C.erase (P.f 0)).erase (P.f one)).card - 1 := by
      dsimp [E]; exact Finset.card_erase_of_mem h0mem
    calc E.card + 3 = ((C.erase (P.f 0)).erase (P.f one)).card - 1 + 3 := by rw [h3]
      _ = (C.erase (P.f 0)).card - 1 - 1 + 3 := by rw [h2]
      _ = (C.card - 1) - 1 - 1 + 3 := by rw [h1]
      _ = C.card := by omega
      _ ≤ C.card := le_rfl
  have hP_in_E : ∀ i : Fin (k + 1), i ≠ 0 → i ≠ one → i ≠ pre0 → P.f i ∈ E := by
    intro i hi0 hi1 hi2
    rw [hE_mem]
    exact ⟨hPcov i, by
      intro h; exact hi0 (by apply Fin.ext; exact congrArg Fin.val (P.inj h)), by
      intro h; exact hi1 (by apply Fin.ext; exact congrArg Fin.val (P.inj h)), by
      intro h; exact hi2 (by apply Fin.ext; exact congrArg Fin.val (P.inj h))⟩
  have hqE : P.f (Fin.last k) ∈ E := by
    apply hP_in_E (Fin.last k)
    · exact Fin.ne_of_val_ne (by change k ≠ 0; omega)
    · exact Fin.ne_of_val_ne (by change k ≠ 1; omega)
    · exact Fin.ne_of_val_ne (by change k ≠ k - 1; omega)
  have hxE : x ∈ E := by
    rw [hx_pred]
    apply hP_in_E pre1
    · exact Fin.ne_of_val_ne (by change k - 2 ≠ 0; omega)
    · exact Fin.ne_of_val_ne (by change k - 2 ≠ 1; omega)
    · exact Fin.ne_of_val_ne (by change k - 2 ≠ k - 1; omega)
  have hP_in_E_mid : ∀ m : Fin (k + 1), 2 ≤ m.val → m.val ≤ k - 2 → P.f m ∈ E := by
    intro m hm1 hm2
    have hmne0 : m ≠ 0 := Fin.ne_of_val_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.lt_of_lt_of_le (by norm_num : 0 < 2) hm1)))
    have hmne1 : m ≠ one := Fin.ne_of_val_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.one_lt_two hm1))
    have hmne2 : m ≠ pre0 := Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_of_le_of_lt hm2 (by omega : k - 2 < k - 1)))
    exact hP_in_E m hmne0 hmne1 hmne2
  have hreach2 : ∀ a ∈ E, ReachIn G E (P.f two) a := by
    intro a ha
    rw [hE_mem] at ha
    obtain ⟨haC, ha0, ha1, ha2⟩ := ha
    obtain ⟨i, hi⟩ := hPsurj a haC
    by_cases hiq : i = Fin.last k
    · rw [hiq] at hi
      have hpath : ReachIn G E (P.f two) (P.f pre1) := by
        have := reachIn_pathVec_range G P E (show two.val ≤ pre1.val by change 2 ≤ k - 2; omega)
          (fun m hm1 hm2 => hP_in_E_mid m (by simpa [two] using hm1) hm2)
        simpa using this
      have hchord : ReachIn G E (P.f pre1) (P.f (Fin.last k)) := by
        exact rIn_step G E (by simpa [hx_pred] using hxE) hqE (by simpa [hx_pred] using hxq)
      have htot : ReachIn G E (P.f two) (P.f (Fin.last k)) := rIn_trans G E hpath hchord
      rwa [hi] at htot
    · have hi2 : 2 ≤ i.val := by
        have hi1 : 1 ≤ i.val := by
          by_contra h; have hi0 : i.val = 0 := by change i.val = 0; omega
          exact ha0 (by rw [← hi]; exact congrArg P.f (Fin.ext hi0))
        by_contra h
        have hieq1 : i.val = 1 := by change i.val = 1; omega
        exact ha1 (by rw [← hi]; exact congrArg P.f (Fin.ext hieq1))
      have hile : i.val ≤ k - 2 := by
        have hin : i.val ≤ k := Nat.le_of_lt_succ i.isLt
        have hine_k : i.val ≠ k := by intro h; exact hiq (Fin.ext h)
        have hine0 : i.val ≠ k - 1 := by
          intro h; exact ha2 (by rw [← hi]; exact congrArg P.f (Fin.ext (by change i.val = k - 1; exact h)))
        have hltk : i.val < k := Nat.lt_of_le_of_ne hin hine_k
        have hle1 : i.val ≤ k - 1 := Nat.le_pred_of_lt hltk
        have hlt1 : i.val < k - 1 := Nat.lt_of_le_of_ne hle1 hine0
        exact Nat.le_pred_of_lt hlt1
      have hpath : ReachIn G E (P.f two) (P.f i) :=
        reachIn_pathVec_range G P E (show two.val ≤ i.val by simpa [two] using hi2)
          (fun m hm1 hm2 => hP_in_E_mid m (by simpa [two] using hm1) (Nat.le_trans hm2 hile))
      rwa [hi] at hpath
  have hE_nonempty : E.Nonempty := ⟨P.f two, by
    apply hP_in_E two
    · exact Fin.ne_of_val_ne (by change 2 ≠ 0; omega)
    · exact Fin.ne_of_val_ne (by change 2 ≠ 1; omega)
    · exact Fin.ne_of_val_ne (by change 2 ≠ k - 1; omega)⟩
  have hEconn : IsConnectedSet G E := by
    refine ⟨hE_nonempty, ?_⟩
    intro a ha b hb
    exact rIn_trans G E (rIn_symm G E (hreach2 a ha)) (hreach2 b hb)
  have hinsE : IsConnectedSet G (insert u E) :=
    isConnectedSet_insert_of_adj G hEconn hqE hqu
  have hEdom : ∀ v ∈ C, ∃ d ∈ insert u E, d ∈ closedN G v := by
    intro v hv
    by_cases hv0 : v = P.f 0
    · subst v
      refine ⟨u, Finset.mem_insert_self u E, ?_⟩
      dsimp [closedN]
      exact Finset.mem_insert_of_mem ((G.mem_neighborFinset (P.f 0) u).mpr hP0u.symm)
    · by_cases hv1 : v = P.f one
      · subst v
        refine ⟨P.f two, Finset.mem_insert_of_mem (by
          apply hP_in_E two
          · exact Fin.ne_of_val_ne (by change 2 ≠ 0; omega)
          · exact Fin.ne_of_val_ne (by change 2 ≠ 1; omega)
          · exact Fin.ne_of_val_ne (by change 2 ≠ k - 1; omega)), ?_⟩
        dsimp [closedN]
        exact Finset.mem_insert_of_mem ((G.mem_neighborFinset (P.f one) (P.f two)).mpr (by
          have h0 : G.Adj (P.f (⟨1, by omega⟩ : Fin k).castSucc) (P.f (⟨1, by omega⟩ : Fin k).succ) := P.adj ⟨1, by omega⟩
          have hcast : (⟨1, by omega⟩ : Fin k).castSucc = one := by apply Fin.ext; simp [one]
          have hsucc : (⟨1, by omega⟩ : Fin k).succ = two := by apply Fin.ext; simp [two]
          rwa [hcast, hsucc] at h0))
      · by_cases hv2 : v = P.f pre0
        · subst v
          refine ⟨P.f (Fin.last k), Finset.mem_insert_of_mem hqE, ?_⟩
          dsimp [closedN]
          exact Finset.mem_insert_of_mem ((G.mem_neighborFinset (P.f pre0) (P.f (Fin.last k))).mpr (by
            have h0 : G.Adj (P.f (⟨k - 1, by omega⟩ : Fin k).castSucc) (P.f (⟨k - 1, by omega⟩ : Fin k).succ) := P.adj ⟨k - 1, by omega⟩
            have hcast : (⟨k - 1, by omega⟩ : Fin k).castSucc = pre0 := by apply Fin.ext; simp [pre0]
            have hsucc : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := by
              apply Fin.ext
              have hkpos : 0 < k := Nat.lt_of_lt_of_le (by norm_num : 0 < 3) hk3
              simpa [Fin.succ, Fin.last] using Nat.succ_pred_eq_of_pos hkpos
            rwa [hcast, hsucc] at h0))
        · have hvE : v ∈ E := by
            rw [hE_mem]; exact ⟨hv, hv0, hv1, hv2⟩
          refine ⟨v, Finset.mem_insert_of_mem hvE, ?_⟩
          dsimp [closedN]; exact Finset.mem_insert_self v _
  refine ⟨E, ?_, hEcard, hinsE, hEdom⟩
  intro v hv
  rw [hE_mem] at hv
  exact hv.1

/-- **Chord forced at the last endpoint** (deg q ≥ 3, q's neighbours ⊆ C ∪ {u}, q not adjacent
to the start `P.f 0`): the third neighbour is an internal chord vertex, so `chord_endpoint_three_leaves`
(or its pred variant) applies. -/
theorem endpoint_chord_cds3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u : V) {k : ℕ} (hk4 : 4 ≤ k) (hkC : k + 1 = C.card)
    (P : PathVec G k) (hPcov : ∀ i : Fin (k + 1), P.f i ∈ C)
    (hPsurj : ∀ v ∈ C, ∃ i : Fin (k + 1), P.f i = v)
    (hP0u : G.Adj u (P.f 0)) (hqu : G.Adj u (P.f (Fin.last k))) (hu1 : G.Adj u (P.f ⟨1, by omega⟩))
    (hdegq : 3 ≤ G.degree (P.f (Fin.last k))) (huC : u ∉ C)
    (h0q : ¬ G.Adj (P.f 0) (P.f (Fin.last k)))
    (hNq : ∀ w : V, G.Adj (P.f (Fin.last k)) w → w ∈ C ∨ w = u) :
    CompCDS_k G C u 3 := by
  classical
  let q := P.f (Fin.last k)
  let pre : Fin (k + 1) := ⟨k - 1, by omega⟩
  have hqpre_adj : G.Adj q (P.f pre) := by
    have h0 : G.Adj (P.f (⟨k - 1, by omega⟩ : Fin k).castSucc) (P.f (⟨k - 1, by omega⟩ : Fin k).succ) := P.adj ⟨k - 1, by omega⟩
    have hcast : (⟨k - 1, by omega⟩ : Fin k).castSucc = pre := by apply Fin.ext; simp [pre]
    have hsucc : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := by
      apply Fin.ext
      have hkpos : 0 < k := by omega
      simpa [Fin.succ, Fin.last] using Nat.succ_pred_eq_of_pos hkpos
    have h0' : G.Adj (P.f pre) (P.f (Fin.last k)) := by
      simpa [hcast, hsucc] using h0
    exact h0'.symm
  have hthird : ∃ x : V, G.Adj q x ∧ x ≠ u ∧ x ≠ P.f pre := by
    have hcard : 3 ≤ (G.neighborFinset q).card := by rwa [G.card_neighborFinset_eq_degree]
    have huN : u ∈ G.neighborFinset q := (G.mem_neighborFinset q u).mpr hqu.symm
    have hpreN : P.f pre ∈ G.neighborFinset q := (G.mem_neighborFinset q (P.f pre)).mpr hqpre_adj
    have hune : u ≠ P.f pre := by
      intro h; exact huC (h.symm ▸ hPcov pre)
    have hpremem : P.f pre ∈ (G.neighborFinset q).erase u := Finset.mem_erase.mpr ⟨hune.symm, hpreN⟩
    have hcard' : 1 ≤ (((G.neighborFinset q).erase u).erase (P.f pre)).card := by
      have h1 : ((G.neighborFinset q).erase u).card = (G.neighborFinset q).card - 1 := Finset.card_erase_of_mem huN
      have h2 : (((G.neighborFinset q).erase u).erase (P.f pre)).card = ((G.neighborFinset q).erase u).card - 1 := Finset.card_erase_of_mem hpremem
      rw [h2, h1]
      omega
    have hcardpos : 0 < (((G.neighborFinset q).erase u).erase (P.f pre)).card := by omega
    obtain ⟨x, hx⟩ := (Finset.card_pos.mp hcardpos)
    rw [Finset.mem_erase, Finset.mem_erase] at hx
    obtain ⟨hxpre, hxuN⟩ := hx
    obtain ⟨hxu, hxNmem⟩ := hxuN
    have hxN : G.Adj q x := (G.mem_neighborFinset q x).mp hxNmem
    exact ⟨x, hxN, hxu, hxpre⟩
  obtain ⟨x, hxadj, hxu, hxpre⟩ := hthird
  have hxC : x ∈ C := by
    rcases hNq x hxadj with hxC | hxu'
    · exact hxC
    · exact False.elim (hxu hxu')
  obtain ⟨i, hi⟩ := hPsurj x hxC
  have hi0v : i.val ≠ 0 := by
    intro h
    have hx0 : x = P.f 0 := by rw [← hi]; exact congrArg P.f (Fin.ext (by change i.val = 0; exact h))
    exact h0q (hx0 ▸ hxadj.symm)
  have hi_last : i.val ≠ k := by
    intro h
    have hxq : x = q := by rw [← hi]; exact congrArg P.f (Fin.ext (by change i.val = k; exact h))
    exact hxadj.ne hxq.symm
  have hipre : i.val ≠ k - 1 := by
    intro h
    have hxpre' : x = P.f pre := by rw [← hi]; exact congrArg P.f (Fin.ext (by change i.val = k - 1; exact h))
    exact hxpre hxpre'
  by_cases hile : i.val ≤ k - 3
  · have hi1 : 1 ≤ i.val := by omega
    exact chord_endpoint_three_leaves G C u (by omega : 4 ≤ C.card) hkC P hPcov hPsurj hP0u hu1
      x (hxadj.symm) ⟨i, hi, hi1, hile⟩
  · have hieq : i.val = k - 2 := by
      have hin : i.val ≤ k := Nat.le_of_lt_succ i.isLt
      omega
    have hxpred : x = P.f ⟨k - 2, by omega⟩ := by
      rw [← hi]; exact congrArg P.f (Fin.ext (by change i.val = k - 2; exact hieq))
    exact chord_endpoint_three_leaves_pred G C u hk4 hkC P hPcov hPsurj hP0u hqu
      x (hxadj.symm) hxpred

/-- **Chord at the internal vertex `v2`** (`v2 ~ v_j`, `4 ≤ j ≤ k-1`): witness
`E = C \ {v0, v3, v_k}` (3-leaf tree, leaves {v0, v3, v_k}, `u ~ v1 ∈ E`). -/
theorem chord_internal_v2_cds3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u : V) {k : ℕ} (hk4 : 4 ≤ k) (hkC : k + 1 = C.card)
    (P : PathVec G k) (hPcov : ∀ i : Fin (k + 1), P.f i ∈ C)
    (hPsurj : ∀ v ∈ C, ∃ i : Fin (k + 1), P.f i = v)
    (hu1 : G.Adj u (P.f ⟨1, by omega⟩))
    (x : V) (h2x : G.Adj (P.f ⟨2, by omega⟩) x)
    (hx_chain : ∃ i : Fin (k + 1), P.f i = x ∧ 4 ≤ i.val ∧ i.val ≤ k - 1) :
    CompCDS_k G C u 3 := by
  classical
  obtain ⟨xj, hxj, hxj4, hxj_le⟩ := hx_chain
  let one : Fin (k + 1) := ⟨1, by omega⟩
  let two : Fin (k + 1) := ⟨2, by omega⟩
  let three : Fin (k + 1) := ⟨3, by omega⟩
  let E : Finset V := ((C.erase (P.f 0)).erase (P.f three)).erase (P.f (Fin.last k))
  have hE_mem : ∀ v, v ∈ E ↔ v ∈ C ∧ v ≠ P.f 0 ∧ v ≠ P.f three ∧ v ≠ P.f (Fin.last k) := by
    intro v; simp only [E, Finset.mem_erase]; tauto
  have hP0C : P.f 0 ∈ C := hPcov 0
  have hP3C : P.f three ∈ C := hPcov three
  have hqC : P.f (Fin.last k) ∈ C := hPcov (Fin.last k)
  have h0_ne_3 : P.f 0 ≠ P.f three := by
    intro h; exact Fin.ne_of_val_ne (by change 0 ≠ 3; omega) (P.inj h)
  have h0_ne_q : P.f 0 ≠ P.f (Fin.last k) := by
    intro h; exact Fin.ne_of_val_ne (by change 0 ≠ k; omega) (P.inj h)
  have h3_ne_q : P.f three ≠ P.f (Fin.last k) := by
    intro h; exact Fin.ne_of_val_ne (by change 3 ≠ k; omega) (P.inj h)
  have hEcard : E.card + 3 ≤ C.card := by
    have h1 : (C.erase (P.f 0)).card = C.card - 1 := Finset.card_erase_of_mem hP0C
    have h3mem : P.f three ∈ C.erase (P.f 0) := Finset.mem_erase.mpr ⟨h0_ne_3.symm, hP3C⟩
    have h2 : ((C.erase (P.f 0)).erase (P.f three)).card = (C.erase (P.f 0)).card - 1 := Finset.card_erase_of_mem h3mem
    have hqmem : P.f (Fin.last k) ∈ (C.erase (P.f 0)).erase (P.f three) := Finset.mem_erase.mpr ⟨h3_ne_q.symm, Finset.mem_erase.mpr ⟨h0_ne_q.symm, hqC⟩⟩
    have h3 : E.card = ((C.erase (P.f 0)).erase (P.f three)).card - 1 := by
      dsimp [E]; exact Finset.card_erase_of_mem hqmem
    calc E.card + 3 = ((C.erase (P.f 0)).erase (P.f three)).card - 1 + 3 := by rw [h3]
      _ = (C.erase (P.f 0)).card - 1 - 1 + 3 := by rw [h2]
      _ = (C.card - 1) - 1 - 1 + 3 := by rw [h1]
      _ = C.card := by omega
      _ ≤ C.card := le_rfl
  have hP_in_E : ∀ i : Fin (k + 1), i ≠ 0 → i ≠ three → i ≠ Fin.last k → P.f i ∈ E := by
    intro i hi0 hi1 hi2
    rw [hE_mem]
    exact ⟨hPcov i, by
      intro h; exact hi0 (by apply Fin.ext; exact congrArg Fin.val (P.inj h)), by
      intro h; exact hi1 (by apply Fin.ext; exact congrArg Fin.val (P.inj h)), by
      intro h; exact hi2 (by apply Fin.ext; exact congrArg Fin.val (P.inj h))⟩
  have honeE : P.f one ∈ E := by
    apply hP_in_E one
    · exact Fin.ne_of_val_ne (by change 1 ≠ 0; omega)
    · exact Fin.ne_of_val_ne (by change 1 ≠ 3; omega)
    · exact Fin.ne_of_val_ne (by change 1 ≠ k; omega)
  have htwoE : P.f two ∈ E := by
    apply hP_in_E two
    · exact Fin.ne_of_val_ne (by change 2 ≠ 0; omega)
    · exact Fin.ne_of_val_ne (by change 2 ≠ 3; omega)
    · exact Fin.ne_of_val_ne (by change 2 ≠ k; omega)
  have hxjE : P.f xj ∈ E := by
    apply hP_in_E xj
    · exact Fin.ne_of_val_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by norm_num : 0 < 4) hxj4))
    · exact Fin.ne_of_val_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by norm_num : 3 < 4) hxj4))
    · exact Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_of_le_of_lt hxj_le (Nat.pred_lt (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by norm_num : 0 < 4) hk4)))))
  have hP_in_E_mid : ∀ m : Fin (k + 1), 4 ≤ m.val → m.val ≤ k - 1 → P.f m ∈ E := by
    intro m hm1 hm2
    have hmne0 : m.val ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by norm_num : 0 < 4) hm1)
    have hmne3 : m.val ≠ 3 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by norm_num : 3 < 4) hm1)
    have hmnek : m.val ≠ k := Nat.ne_of_lt (Nat.lt_of_le_of_lt hm2 (Nat.pred_lt (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by norm_num : 0 < 4) hk4))))
    exact hP_in_E m (Fin.ne_of_val_ne hmne0) (Fin.ne_of_val_ne hmne3) (Fin.ne_of_val_ne hmnek)
  have h12 : ReachIn G E (P.f one) (P.f two) := by
    exact rIn_step G E honeE htwoE (by
      have h0 : G.Adj (P.f (⟨1, by omega⟩ : Fin k).castSucc) (P.f (⟨1, by omega⟩ : Fin k).succ) := P.adj ⟨1, by omega⟩
      have hcast : (⟨1, by omega⟩ : Fin k).castSucc = one := by apply Fin.ext; simp [one]
      have hsucc : (⟨1, by omega⟩ : Fin k).succ = two := by apply Fin.ext; simp [two]
      rwa [hcast, hsucc] at h0)
  have h2j : ReachIn G E (P.f two) (P.f xj) := by
    exact rIn_step G E htwoE hxjE (by simpa [hxj] using h2x)
  have hreach1 : ∀ a ∈ E, ReachIn G E (P.f one) a := by
    intro a ha
    rw [hE_mem] at ha
    obtain ⟨haC, ha0, ha1, ha2⟩ := ha
    obtain ⟨i, hi⟩ := hPsurj a haC
    by_cases hi1 : i = one
    · rw [← hi, hi1]; exact rIn_refl G E honeE
    · by_cases hi2 : i = two
      · rw [← hi, hi2]; exact h12
      · have hi_ge4 : 4 ≤ i.val := by
          have hine0 : i.val ≠ 0 := by intro h; exact ha0 (by rw [← hi]; exact congrArg P.f (Fin.ext (by change i.val = 0; exact h)))
          have hine3 : i.val ≠ 3 := by intro h; exact ha1 (by rw [← hi]; exact congrArg P.f (Fin.ext (by change i.val = 3; exact h)))
          have hinek : i.val ≠ k := by intro h; exact ha2 (by rw [← hi]; exact congrArg P.f (Fin.ext (by change i.val = k; exact h)))
          have hle : i.val ≤ k := Nat.le_of_lt_succ i.isLt
          have hne1 : i.val ≠ 1 := by intro h; exact hi1 (Fin.ext (by change i.val = 1; exact h))
          have hne2 : i.val ≠ 2 := by intro h; exact hi2 (Fin.ext (by change i.val = 2; exact h))
          omega
        have hile : i.val ≤ k - 1 := by
          have hine0' : i.val ≠ 0 := by intro h; exact ha0 (by rw [← hi]; exact congrArg P.f (Fin.ext (by change i.val = 0; exact h)))
          have hlek : i.val ≤ k := Nat.le_of_lt_succ i.isLt
          have hnek : i.val ≠ k := by intro h; exact ha2 (by rw [← hi]; exact congrArg P.f (Fin.ext (by change i.val = k; exact h)))
          have hltk : i.val < k := Nat.lt_of_le_of_ne hlek hnek
          exact Nat.le_pred_of_lt hltk
        have hji : ReachIn G E (P.f xj) (P.f i) := by
          by_cases hle : xj.val ≤ i.val
          · exact reachIn_pathVec_range G P E hle (fun m hm1 hm2 => hP_in_E_mid m (Nat.le_trans hxj4 hm1) (Nat.le_trans hm2 hile))
          · exact rIn_symm G E (reachIn_pathVec_range G P E (by omega : i.val ≤ xj.val)
              (fun m hm1 hm2 => hP_in_E_mid m (Nat.le_trans hi_ge4 hm1) (Nat.le_trans hm2 hxj_le)))
        have htot : ReachIn G E (P.f one) (P.f i) := rIn_trans G E (rIn_trans G E h12 h2j) hji
        rwa [hi] at htot
  have hE_nonempty : E.Nonempty := ⟨P.f one, honeE⟩
  have hEconn : IsConnectedSet G E := by
    refine ⟨hE_nonempty, ?_⟩
    intro a ha b hb
    exact rIn_trans G E (rIn_symm G E (hreach1 a ha)) (hreach1 b hb)
  have hinsE : IsConnectedSet G (insert u E) :=
    isConnectedSet_insert_of_adj G hEconn honeE hu1
  have hEdom : ∀ v ∈ C, ∃ d ∈ insert u E, d ∈ closedN G v := by
    intro v hv
    by_cases hv0 : v = P.f 0
    · subst v
      refine ⟨P.f one, Finset.mem_insert_of_mem honeE, ?_⟩
      dsimp [closedN]
      exact Finset.mem_insert_of_mem ((G.mem_neighborFinset (P.f 0) (P.f one)).mpr (by
        have h0 : G.Adj (P.f (⟨0, by omega⟩ : Fin k).castSucc) (P.f (⟨0, by omega⟩ : Fin k).succ) := P.adj ⟨0, by omega⟩
        have hcast : (⟨0, by omega⟩ : Fin k).castSucc = 0 := by apply Fin.ext; simp
        have hsucc : (⟨0, by omega⟩ : Fin k).succ = one := by apply Fin.ext; simp [one]
        rwa [hcast, hsucc] at h0))
    · by_cases hv3 : v = P.f three
      · subst v
        refine ⟨P.f two, Finset.mem_insert_of_mem htwoE, ?_⟩
        dsimp [closedN]
        exact Finset.mem_insert_of_mem ((G.mem_neighborFinset (P.f three) (P.f two)).mpr (by
          have h0 : G.Adj (P.f (⟨2, by omega⟩ : Fin k).castSucc) (P.f (⟨2, by omega⟩ : Fin k).succ) := P.adj ⟨2, by omega⟩
          have hcast : (⟨2, by omega⟩ : Fin k).castSucc = two := by apply Fin.ext; simp [two]
          have hsucc : (⟨2, by omega⟩ : Fin k).succ = three := by apply Fin.ext; simp [three]
          have h0' : G.Adj (P.f two) (P.f three) := by simpa [hcast, hsucc] using h0
          exact h0'.symm))
      · by_cases hvq : v = P.f (Fin.last k)
        · subst v
          refine ⟨P.f ⟨k - 1, by omega⟩, Finset.mem_insert_of_mem (by
            apply hP_in_E ⟨k - 1, by omega⟩
            · exact Fin.ne_of_val_ne (by change k - 1 ≠ 0; omega)
            · exact Fin.ne_of_val_ne (by change k - 1 ≠ 3; omega)
            · exact Fin.ne_of_val_ne (by change k - 1 ≠ k; omega)), ?_⟩
          dsimp [closedN]
          exact Finset.mem_insert_of_mem ((G.mem_neighborFinset (P.f (Fin.last k)) (P.f ⟨k - 1, by omega⟩)).mpr (by
            have h0 : G.Adj (P.f (⟨k - 1, by omega⟩ : Fin k).castSucc) (P.f (⟨k - 1, by omega⟩ : Fin k).succ) := P.adj ⟨k - 1, by omega⟩
            have hcast : (⟨k - 1, by omega⟩ : Fin k).castSucc = ⟨k - 1, by omega⟩ := by apply Fin.ext; simp
            have hsucc : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := by
              apply Fin.ext
              have hkpos : 0 < k := by omega
              simpa [Fin.succ, Fin.last] using Nat.succ_pred_eq_of_pos hkpos
            have h0' : G.Adj (P.f ⟨k - 1, by omega⟩) (P.f (Fin.last k)) := by simpa [hcast, hsucc] using h0
            exact h0'.symm))
        · have hvE : v ∈ E := by
            rw [hE_mem]; exact ⟨hv, hv0, hv3, hvq⟩
          refine ⟨v, Finset.mem_insert_of_mem hvE, ?_⟩
          dsimp [closedN]; exact Finset.mem_insert_self v _
  refine ⟨E, ?_, hEcard, hinsE, hEdom⟩
  intro v hv
  rw [hE_mem] at hv
  exact hv.1

/-- Dropping the first vertex of a Hamilton path yields a Hamilton path of `C.erase (P.f 0)`. -/
private lemma drop_first_hamPath (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) (C : Finset V)
    (P : PathVec G k) (hPcov : ∀ i : Fin (k + 1), P.f i ∈ C)
    (hPsurj : ∀ v ∈ C, ∃ i : Fin (k + 1), P.f i = v) :
    (∀ i : Fin (k - 1 + 1), (P.drop 1 hk).f i ∈ C.erase (P.f 0)) ∧
    (∀ v ∈ C.erase (P.f 0), ∃ i : Fin (k - 1 + 1), (P.drop 1 hk).f i = v) := by
  constructor
  · intro i
    dsimp [PathVec.drop]
    have h1 : P.f ⟨1 + i.val, by omega⟩ ∈ C := hPcov ⟨1 + i.val, by omega⟩
    have hne : P.f ⟨1 + i.val, by omega⟩ ≠ P.f 0 := by
      intro h
      have hval : i.val + 1 = 0 := by simpa [Nat.add_comm] using congrArg Fin.val (P.inj h)
      exact Nat.succ_ne_zero i.val hval
    exact Finset.mem_erase.mpr ⟨hne, h1⟩
  · intro v hv
    have hvC : v ∈ C := (Finset.mem_erase.mp hv).2
    have hvne : v ≠ P.f 0 := (Finset.mem_erase.mp hv).1
    obtain ⟨i, hi⟩ := hPsurj v hvC
    have hine : i.val ≠ 0 := by
      intro h; exact hvne (by rw [← hi]; exact congrArg P.f (Fin.ext (by change i.val = 0; exact h)))
    have hin : i.val ≤ k := Nat.le_of_lt_succ i.isLt
    have hi1 : 1 ≤ i.val := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hine)
    refine ⟨⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le_sub_right hin 1) (Nat.lt_succ_self (k - 1))⟩, ?_⟩
    dsimp [PathVec.drop]
    have hcast_val : 1 + (i.val - 1) = i.val := (Nat.add_comm 1 (i.val - 1)).trans (Nat.sub_add_cancel hi1)
    have hcast : (⟨1 + (i.val - 1), by omega⟩ : Fin (k + 1)) = i := Fin.ext hcast_val
    exact (congrArg P.f hcast).trans hi

/-- **Branch (C), k = 4** (chord `v2 ~ q`): `E = C \ {v0, v3, v4} = {v1, v2}`. -/
theorem chord_v2_q_cds3_k4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u : V) (hC : C.card = 5)
    (P : PathVec G 4) (hPcov : ∀ i : Fin 5, P.f i ∈ C)
    (hPsurj : ∀ v ∈ C, ∃ i : Fin 5, P.f i = v)
    (hP0u : G.Adj u (P.f 0)) (hu1 : G.Adj u (P.f ⟨1, by norm_num⟩))
    (h2q : G.Adj (P.f ⟨2, by norm_num⟩) (P.f (Fin.last 4))) :
    CompCDS_k G C u 3 := by
  classical
  let one : Fin 5 := ⟨1, by norm_num⟩
  let two : Fin 5 := ⟨2, by norm_num⟩
  let three : Fin 5 := ⟨3, by norm_num⟩
  let E : Finset V := {P.f one, P.f two}
  have honeE : P.f one ∈ E := by dsimp [E]; exact Finset.mem_insert_self (P.f one) _
  have htwoE : P.f two ∈ E := by dsimp [E]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hne : P.f one ≠ P.f two := by
    intro h; have := congrArg Fin.val (P.inj h); simp [one, two] at this
  have hEcard : E.card + 3 ≤ C.card := by
    dsimp [E]
    have hmem : P.f one ∉ ({P.f two} : Finset V) := by
      intro h; exact hne (Finset.mem_singleton.mp h)
    rw [Finset.card_insert_of_notMem hmem]
    simp [hC]
  have h12adj : G.Adj (P.f one) (P.f two) := by
    have h0 : G.Adj (P.f (⟨1, by norm_num⟩ : Fin 4).castSucc) (P.f (⟨1, by norm_num⟩ : Fin 4).succ) := P.adj ⟨1, by norm_num⟩
    have hcast : (⟨1, by norm_num⟩ : Fin 4).castSucc = one := by apply Fin.ext; simp [one]
    have hsucc : (⟨1, by norm_num⟩ : Fin 4).succ = two := by apply Fin.ext; simp [two]
    exact hcast ▸ (hsucc ▸ h0)
  have hEconn : IsConnectedSet G E := by
    refine ⟨⟨P.f one, honeE⟩, ?_⟩
    intro x hx y hy
    rcases Finset.mem_insert.mp hx with hx1 | hx2
    · rcases Finset.mem_insert.mp hy with hy1 | hy2
      · rw [hx1, hy1]; exact rIn_refl G E honeE
      · have hy2' : y = P.f two := Finset.mem_singleton.mp hy2
        rw [hx1, hy2']; exact rIn_step G E honeE htwoE h12adj
    · have hx2' : x = P.f two := Finset.mem_singleton.mp hx2
      rcases Finset.mem_insert.mp hy with hy1 | hy2
      · rw [hx2', hy1]; exact rIn_symm G E (rIn_step G E honeE htwoE h12adj)
      · have hy2' : y = P.f two := Finset.mem_singleton.mp hy2
        rw [hx2', hy2']; exact rIn_refl G E htwoE
  have hinsE : IsConnectedSet G (insert u E) :=
    isConnectedSet_insert_of_adj G hEconn honeE hu1
  have h23adj : G.Adj (P.f two) (P.f three) := by
    have h0 : G.Adj (P.f (⟨2, by norm_num⟩ : Fin 4).castSucc) (P.f (⟨2, by norm_num⟩ : Fin 4).succ) := P.adj ⟨2, by norm_num⟩
    have hcast : (⟨2, by norm_num⟩ : Fin 4).castSucc = two := by apply Fin.ext; simp [two]
    have hsucc : (⟨2, by norm_num⟩ : Fin 4).succ = three := by apply Fin.ext; simp [three]
    exact hcast ▸ (hsucc ▸ h0)
  have hEdom : ∀ v ∈ C, ∃ d ∈ insert u E, d ∈ closedN G v := by
    intro v hv
    by_cases hv0 : v = P.f 0
    · subst v
      refine ⟨u, Finset.mem_insert_self u E, ?_⟩
      dsimp [closedN]
      exact Finset.mem_insert_of_mem ((G.mem_neighborFinset (P.f 0) u).mpr hP0u.symm)
    · by_cases hv1 : v = P.f one
      · subst v; refine ⟨P.f one, Finset.mem_insert_of_mem honeE, ?_⟩
        dsimp [closedN]; exact Finset.mem_insert_self (P.f one) _
      · by_cases hv2 : v = P.f two
        · subst v; refine ⟨P.f two, Finset.mem_insert_of_mem htwoE, ?_⟩
          dsimp [closedN]; exact Finset.mem_insert_self (P.f two) _
        · by_cases hv3 : v = P.f three
          · subst v
            refine ⟨P.f two, Finset.mem_insert_of_mem htwoE, ?_⟩
            dsimp [closedN]
            exact Finset.mem_insert_of_mem ((G.mem_neighborFinset (P.f three) (P.f two)).mpr h23adj.symm)
          · have hv4 : v = P.f (Fin.last 4) := by
              obtain ⟨i, hi⟩ := hPsurj v hv
              have hine0 : i.val ≠ 0 := by intro h; exact hv0 (by rw [← hi]; exact congrArg P.f (Fin.ext (by change i.val = 0; exact h)))
              have hine1 : i.val ≠ 1 := by intro h; exact hv1 (by rw [← hi]; exact congrArg P.f (Fin.ext (by change i.val = 1; exact h)))
              have hine2 : i.val ≠ 2 := by intro h; exact hv2 (by rw [← hi]; exact congrArg P.f (Fin.ext (by change i.val = 2; exact h)))
              have hine3 : i.val ≠ 3 := by intro h; exact hv3 (by rw [← hi]; exact congrArg P.f (Fin.ext (by change i.val = 3; exact h)))
              have : i.val = 4 := by omega
              rw [← hi]; exact congrArg P.f (Fin.ext (by change i.val = 4; exact this))
            subst v
            refine ⟨P.f two, Finset.mem_insert_of_mem htwoE, ?_⟩
            dsimp [closedN]
            exact Finset.mem_insert_of_mem ((G.mem_neighborFinset (P.f (Fin.last 4)) (P.f two)).mpr h2q.symm)
  refine ⟨E, ?_, hEcard, hinsE, hEdom⟩
  intro v hv
  rw [Finset.mem_insert] at hv
  rcases hv with h | h
  · rw [h]; exact hPcov one
  · rw [Finset.mem_singleton.mp h]; exact hPcov two

private lemma three_neighbors_deg3 (G : SimpleGraph V) [DecidableRel G.Adj] (v a b c : V)
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ G.degree v := by
  rw [← G.card_neighborFinset_eq_degree]
  have hSsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hxa | hxbc
    · rw [hxa]; exact (G.mem_neighborFinset v a).mpr ha
    · rcases hxbc with hxb | hxc
      · rw [hxb]; exact (G.mem_neighborFinset v b).mpr hb
      · rw [hxc]; exact (G.mem_neighborFinset v c).mpr hc
  have hScard : ({a, b, c} : Finset V).card = 3 := by
    have hbc' : b ∉ ({c} : Finset V) := by intro h; exact hbc (Finset.mem_singleton.mp h)
    have hac' : a ∉ (insert b ({c} : Finset V)) := by
      intro h
      rcases Finset.mem_insert.mp h with h' | h''
      · exact hab h'
      · exact hac (Finset.mem_singleton.mp h'')
    rw [Finset.card_insert_of_notMem hac', Finset.card_insert_of_notMem hbc']
    simp
  have hle : ({a, b, c} : Finset V).card ≤ (G.neighborFinset v).card := Finset.card_le_card hSsub
  omega

/-- **3-branch dichotomy** (cell (B)): with `z = P.f 0` (WLOG), either `CompCDS_k G C u 3`
or `CompCDS_k G (C.erase (P.f 0)) u 2`. -/
theorem hamPathNu_dichotomy (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u : V) {k : ℕ} (hk4 : 4 ≤ k) (hkC : k + 1 = C.card)
    (P : PathVec G k) (hPcov : ∀ i : Fin (k + 1), P.f i ∈ C)
    (hPsurj : ∀ v ∈ C, ∃ i : Fin (k + 1), P.f i = v)
    (hP0u : G.Adj u (P.f 0)) (hu1 : G.Adj u (P.f ⟨1, by omega⟩))
    (hdeg0 : G.degree (P.f 0) ≤ 2)
    (hrest : ∀ v ∈ C, v ≠ P.f 0 → 3 ≤ G.degree v)
    (hclosed : ∀ v ∈ C, G.neighborFinset v ⊆ insert u C)
    (huC : u ∉ C) :
    CompCDS_k G C u 3 ∨ CompCDS_k G (C.erase (P.f 0)) u 2 := by
  classical
  by_cases hw3 : ∃ w' : V, w' ∈ C ∧ w' ≠ P.f 0 ∧ w' ≠ P.f ⟨1, by omega⟩ ∧ G.Adj u w'
  · obtain ⟨w', hw'C, hw'0, hw'1, huw'⟩ := hw3
    obtain ⟨j, hj⟩ := hPsurj w' hw'C
    have hj0 : j.val ≠ 0 := by
      intro h; exact hw'0 (by rw [← hj]; exact congrArg P.f (Fin.ext (by change j.val = 0; exact h)))
    have hj1 : j.val ≠ 1 := by
      intro h; exact hw'1 (by rw [← hj]; exact congrArg P.f (Fin.ext (by change j.val = 1; exact h)))
    by_cases hjq : j = Fin.last k
    · -- branch B: w' = q
      have hqu : G.Adj u (P.f (Fin.last k)) := hjq ▸ (hj ▸ huw')
      have hqC : P.f (Fin.last k) ∈ C := hPcov (Fin.last k)
      have hq0 : P.f (Fin.last k) ≠ P.f 0 := by
        intro h
        have hval : k = 0 := congrArg Fin.val (P.inj h)
        omega
      have hdegq : 3 ≤ G.degree (P.f (Fin.last k)) := hrest (P.f (Fin.last k)) hqC hq0
      have h0q : ¬ G.Adj (P.f 0) (P.f (Fin.last k)) := by
        intro h
        have hdeg0' : G.degree (P.f 0) ≤ 2 := hdeg0
        have h12 : G.Adj (P.f 0) (P.f ⟨1, by omega⟩) := by
          have h0 : G.Adj (P.f (⟨0, by omega⟩ : Fin k).castSucc) (P.f (⟨0, by omega⟩ : Fin k).succ) := P.adj ⟨0, by omega⟩
          have hcast : (⟨0, by omega⟩ : Fin k).castSucc = 0 := by apply Fin.ext; simp
          have hsucc : (⟨0, by omega⟩ : Fin k).succ = ⟨1, by omega⟩ := by apply Fin.ext; simp
          exact hcast ▸ (hsucc ▸ h0)
        have hu1_ne : u ≠ P.f ⟨1, by omega⟩ := by
          intro h'; exact huC (h' ▸ hPcov ⟨1, by omega⟩)
        have huq_ne : u ≠ P.f (Fin.last k) := by
          intro h'; exact huC (h' ▸ hPcov (Fin.last k))
        have h1q_ne : P.f ⟨1, by omega⟩ ≠ P.f (Fin.last k) := by
          intro h'
          have hval : k = 1 := congrArg Fin.val (P.inj h'.symm)
          omega
        have h3 : 3 ≤ G.degree (P.f 0) :=
          three_neighbors_deg3 G (P.f 0) u (P.f ⟨1, by omega⟩) (P.f (Fin.last k)) hP0u.symm h12 h hu1_ne huq_ne h1q_ne
        omega
      have hNq : ∀ w : V, G.Adj (P.f (Fin.last k)) w → w ∈ C ∨ w = u := by
        intro w hw
        exact (Finset.mem_insert.mp (hclosed (P.f (Fin.last k)) hqC ((G.mem_neighborFinset _ _).mpr hw))).symm
      exact Or.inl (endpoint_chord_cds3 G C u hk4 hkC P hPcov hPsurj hP0u hqu hu1 hdegq huC h0q hNq)
    · -- branch A: w' internal in P' = P.drop 1
      have hk1 : 1 ≤ k := by omega
      have hjge2 : 2 ≤ j.val := by omega
      have hjlek : j.val ≤ k - 1 := by
        have hlek : j.val ≤ k := Nat.le_of_lt_succ j.isLt
        have hnek : j.val ≠ k := by intro h; exact hjq (Fin.ext (by change j.val = k; exact h))
        have hltk : j.val < k := Nat.lt_of_le_of_ne hlek hnek
        exact Nat.le_pred_of_lt hltk
      have hcov' : ∀ i : Fin (k - 1 + 1), (P.drop 1 hk1).f i ∈ C.erase (P.f 0) := (drop_first_hamPath G hk1 C P hPcov hPsurj).1
      have hsurj' : ∀ v ∈ C.erase (P.f 0), ∃ i : Fin (k - 1 + 1), (P.drop 1 hk1).f i = v := (drop_first_hamPath G hk1 C P hPcov hPsurj).2
      have hC'card : 3 ≤ (C.erase (P.f 0)).card := by
        rw [Finset.card_erase_of_mem (hPcov 0)]; omega
      have hkC' : (k - 1) + 1 = (C.erase (P.f 0)).card := by
        rw [Finset.card_erase_of_mem (hPcov 0), ← hkC]; omega
      have hxint' : ∃ i : Fin (k - 1 + 1), (P.drop 1 hk1).f i = w' ∧ i ≠ 0 ∧ i ≠ Fin.last (k - 1) := by
        refine ⟨⟨j.val - 1, by omega⟩, ?_, ?_, ?_⟩
        · dsimp [PathVec.drop]
          have hcast : (⟨1 + (j.val - 1), by omega⟩ : Fin (k + 1)) = j := Fin.ext (by omega : 1 + (j.val - 1) = j.val)
          exact (congrArg P.f hcast).trans hj
        · exact Fin.ne_of_val_ne (by omega : j.val - 1 ≠ 0)
        · exact Fin.ne_of_val_ne (by omega : j.val - 1 ≠ k - 1)
      exact Or.inr (compCDS_k_two_of_hamPath_internal G (C.erase (P.f 0)) u hC'card (P.drop 1 hk1)
        hkC' hcov' hsurj' w' huw' hxint')
  · -- branch C: N(u)∩C ⊆ {v0, v1}
    have h2u : ¬ G.Adj u (P.f ⟨2, by omega⟩) := by
      intro h
      refine hw3 ⟨P.f ⟨2, by omega⟩, hPcov ⟨2, by omega⟩, ?_, ?_, h⟩
      · intro h'; have hval : 2 = 0 := congrArg Fin.val (P.inj h'); exact absurd hval (by norm_num : (2 : ℕ) ≠ 0)
      · intro h'; have hval : 2 = 1 := congrArg Fin.val (P.inj h'); exact absurd hval (by norm_num : (2 : ℕ) ≠ 1)
    have h20 : ¬ G.Adj (P.f ⟨2, by omega⟩) (P.f 0) := by
      intro h
      have hdeg0' : G.degree (P.f 0) ≤ 2 := hdeg0
      have h01 : G.Adj (P.f 0) (P.f ⟨1, by omega⟩) := by
        have h0 : G.Adj (P.f (⟨0, by omega⟩ : Fin k).castSucc) (P.f (⟨0, by omega⟩ : Fin k).succ) := P.adj ⟨0, by omega⟩
        have hcast : (⟨0, by omega⟩ : Fin k).castSucc = 0 := by apply Fin.ext; simp
        have hsucc : (⟨0, by omega⟩ : Fin k).succ = ⟨1, by omega⟩ := by apply Fin.ext; simp
        exact hcast ▸ (hsucc ▸ h0)
      have hu1_ne : u ≠ P.f ⟨1, by omega⟩ := by
        intro h'; exact huC (h' ▸ hPcov ⟨1, by omega⟩)
      have hu2_ne : u ≠ P.f ⟨2, by omega⟩ := by
        intro h'; exact huC (h' ▸ hPcov ⟨2, by omega⟩)
      have h12_ne : P.f ⟨1, by omega⟩ ≠ P.f ⟨2, by omega⟩ := by
        intro h'; have hval : 1 = 2 := congrArg Fin.val (P.inj h'); exact absurd hval (by norm_num : (1 : ℕ) ≠ 2)
      have h3 : 3 ≤ G.degree (P.f 0) :=
        three_neighbors_deg3 G (P.f 0) u (P.f ⟨1, by omega⟩) (P.f ⟨2, by omega⟩) hP0u.symm h01 h.symm hu1_ne hu2_ne h12_ne
      omega
    have h2C : P.f ⟨2, by omega⟩ ∈ C := hPcov ⟨2, by omega⟩
    have h20_ne : P.f ⟨2, by omega⟩ ≠ P.f 0 := by
      intro h'; have hval : 2 = 0 := congrArg Fin.val (P.inj h'); exact absurd hval (by norm_num : (2 : ℕ) ≠ 0)
    have hdeg2 : 3 ≤ G.degree (P.f ⟨2, by omega⟩) := hrest (P.f ⟨2, by omega⟩) h2C h20_ne
    have hclosed2 : G.neighborFinset (P.f ⟨2, by omega⟩) ⊆ insert u C := hclosed (P.f ⟨2, by omega⟩) h2C
    -- third neighbour of v2: not u, not v0, not v1, not v3; so some v_j, 4 ≤ j ≤ k
    have h21 : G.Adj (P.f ⟨2, by omega⟩) (P.f ⟨1, by omega⟩) := by
      have h0 : G.Adj (P.f (⟨1, by omega⟩ : Fin k).castSucc) (P.f (⟨1, by omega⟩ : Fin k).succ) := P.adj ⟨1, by omega⟩
      have hcast : (⟨1, by omega⟩ : Fin k).castSucc = ⟨1, by omega⟩ := by apply Fin.ext; simp
      have hsucc : (⟨1, by omega⟩ : Fin k).succ = ⟨2, by omega⟩ := by apply Fin.ext; simp
      exact (hcast ▸ (hsucc ▸ h0)).symm
    have h23 : G.Adj (P.f ⟨2, by omega⟩) (P.f ⟨3, by omega⟩) := by
      have h0 : G.Adj (P.f (⟨2, by omega⟩ : Fin k).castSucc) (P.f (⟨2, by omega⟩ : Fin k).succ) := P.adj ⟨2, by omega⟩
      have hcast : (⟨2, by omega⟩ : Fin k).castSucc = ⟨2, by omega⟩ := by apply Fin.ext; simp
      have hsucc : (⟨2, by omega⟩ : Fin k).succ = ⟨3, by omega⟩ := by apply Fin.ext; simp
      exact hcast ▸ (hsucc ▸ h0)
    have hthird : ∃ x : V, G.Adj (P.f ⟨2, by omega⟩) x ∧ x ≠ P.f ⟨1, by omega⟩ ∧ x ≠ P.f ⟨3, by omega⟩ ∧ x ≠ u ∧ x ≠ P.f 0 := by
      have hcard : 3 ≤ (G.neighborFinset (P.f ⟨2, by omega⟩)).card := by rwa [G.card_neighborFinset_eq_degree]
      have h1N : P.f ⟨1, by omega⟩ ∈ G.neighborFinset (P.f ⟨2, by omega⟩) := (G.mem_neighborFinset _ _).mpr h21
      have h3N : P.f ⟨3, by omega⟩ ∈ G.neighborFinset (P.f ⟨2, by omega⟩) := (G.mem_neighborFinset _ _).mpr h23
      have h13 : P.f ⟨1, by omega⟩ ≠ P.f ⟨3, by omega⟩ := by
        intro h'; have hval : 1 = 3 := congrArg Fin.val (P.inj h'); exact absurd hval (by norm_num : (1 : ℕ) ≠ 3)
      have h3mem : P.f ⟨3, by omega⟩ ∈ (G.neighborFinset (P.f ⟨2, by omega⟩)).erase (P.f ⟨1, by omega⟩) := Finset.mem_erase.mpr ⟨h13.symm, h3N⟩
      have hcardpos : 0 < (((G.neighborFinset (P.f ⟨2, by omega⟩)).erase (P.f ⟨1, by omega⟩)).erase (P.f ⟨3, by omega⟩)).card := by
        have h1 : ((G.neighborFinset (P.f ⟨2, by omega⟩)).erase (P.f ⟨1, by omega⟩)).card = (G.neighborFinset (P.f ⟨2, by omega⟩)).card - 1 := Finset.card_erase_of_mem h1N
        have h2 : (((G.neighborFinset (P.f ⟨2, by omega⟩)).erase (P.f ⟨1, by omega⟩)).erase (P.f ⟨3, by omega⟩)).card = ((G.neighborFinset (P.f ⟨2, by omega⟩)).erase (P.f ⟨1, by omega⟩)).card - 1 := Finset.card_erase_of_mem h3mem
        rw [h2, h1]
        have hN2 : 2 ≤ (G.neighborFinset (P.f ⟨2, by omega⟩)).card - 1 := Nat.sub_le_sub_right hcard 1
        have hN3 : 1 ≤ (G.neighborFinset (P.f ⟨2, by omega⟩)).card - 1 - 1 := Nat.sub_le_sub_right hN2 1
        exact Nat.lt_of_lt_of_le (by norm_num : 0 < 1) hN3
      obtain ⟨x, hx⟩ := (Finset.card_pos.mp hcardpos)
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      obtain ⟨hx3, hxuN⟩ := hx
      obtain ⟨hx1, hxNmem⟩ := hxuN
      have hxN : G.Adj (P.f ⟨2, by omega⟩) x := (G.mem_neighborFinset _ _).mp hxNmem
      have hxu_ne : x ≠ u := by
        intro h; exact h2u (h ▸ hxN.symm)
      have hx0 : x ≠ P.f 0 := by
        intro h; exact h20 (h ▸ hxN)
      exact ⟨x, hxN, hx1, hx3, hxu_ne, hx0⟩
    obtain ⟨x, hxadj, hx1, hx3, hxu_ne, hx0⟩ := hthird
    -- x ∈ C, x = P.f i with i ∉ {0,1,2,3}, so 4 ≤ i ≤ k
    have hxC : x ∈ C := by
      have hmem : x ∈ insert u C := hclosed2 ((G.mem_neighborFinset _ _).mpr hxadj)
      rcases Finset.mem_insert.mp hmem with hxu | hxC
      · exact False.elim (hxu_ne hxu)
      · exact hxC
    obtain ⟨i, hi⟩ := hPsurj x hxC
    have hi0 : i.val ≠ 0 := by intro h; exact hx0 (by rw [← hi]; exact congrArg P.f (Fin.ext (by change i.val = 0; exact h)))
    have hi1 : i.val ≠ 1 := by intro h; exact hx1 (by rw [← hi]; exact congrArg P.f (Fin.ext (by change i.val = 1; exact h)))
    have hi3 : i.val ≠ 3 := by intro h; exact hx3 (by rw [← hi]; exact congrArg P.f (Fin.ext (by change i.val = 3; exact h)))
    have hi2 : i.val ≠ 2 := by
      intro h
      have hx2 : x = P.f ⟨2, by omega⟩ := by rw [← hi]; exact congrArg P.f (Fin.ext (by change i.val = 2; exact h))
      exact hxadj.ne hx2.symm
    have hik : i.val ≤ k := Nat.le_of_lt_succ i.isLt
    have hi4 : 4 ≤ i.val := by omega
    by_cases hiq : i = Fin.last k
    · -- chord v2 ~ q
      have h2q : G.Adj (P.f ⟨2, by omega⟩) (P.f (Fin.last k)) := by
        rw [← hi] at hxadj; simpa [hiq] using hxadj
      by_cases hk4eq : k = 4
      · -- k=4 special
        subst k
        exact Or.inl (chord_v2_q_cds3_k4 G C u (by omega : C.card = 5) P hPcov hPsurj hP0u hu1 h2q)
      · -- k ≥ 5: chord_endpoint_three_leaves with x = v2
        have hk5 : 5 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hk4 (by intro h; exact hk4eq h.symm))
        have h2_le : 2 ≤ k - 3 := Nat.sub_le_sub_right hk5 3
        have hxchain : ∃ m : Fin (k + 1), P.f m = P.f ⟨2, by omega⟩ ∧ 1 ≤ m.val ∧ m.val ≤ k - 3 :=
          ⟨⟨2, by omega⟩, rfl, by norm_num, h2_le⟩
        exact Or.inl (chord_endpoint_three_leaves G C u (by omega : 4 ≤ C.card) hkC P hPcov hPsurj hP0u hu1
          (P.f ⟨2, by omega⟩) (by simpa [h2q] using h2q.symm) hxchain)
    · -- chord v2 ~ v_i, 4 ≤ i ≤ k-1
      have hile : i.val ≤ k - 1 := by
        have hnek : i.val ≠ k := by intro h; exact hiq (Fin.ext (by change i.val = k; exact h))
        have hltk : i.val < k := Nat.lt_of_le_of_ne hik hnek
        exact Nat.le_pred_of_lt hltk
      have h2x : G.Adj (P.f ⟨2, by omega⟩) x := hxadj
      exact Or.inl (chord_internal_v2_cds3 G C u hk4 hkC P hPcov hPsurj hu1 x h2x ⟨i, hi, hi4, hile⟩)

private lemma pathVec_reverse_cov_surj (G : SimpleGraph V) {k : ℕ} (P : PathVec G k)
    (C : Finset V) (hPcov : ∀ i : Fin (k + 1), P.f i ∈ C)
    (hPsurj : ∀ v ∈ C, ∃ i : Fin (k + 1), P.f i = v) :
    (∀ i : Fin (k + 1), P.reverse.f i ∈ C) ∧
    (∀ v ∈ C, ∃ i : Fin (k + 1), P.reverse.f i = v) := by
  constructor
  · intro i; dsimp [PathVec.reverse]; exact hPcov i.rev
  · intro v hv
    obtain ⟨j, hj⟩ := hPsurj v hv
    refine ⟨j.rev, ?_⟩
    dsimp [PathVec.reverse]
    rw [Fin.rev_rev]
    exact hj

/-- `z` of degree `≤ 2` that is adjacent to `u ∉ C` is an **endpoint** of a Hamilton path of `C`. -/
private lemma endpoint_of_hamPath_of_deg_le_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u z : V) {k : ℕ} (P : PathVec G k)
    (hPcov : ∀ i : Fin (k + 1), P.f i ∈ C) (hPsurj : ∀ v ∈ C, ∃ i : Fin (k + 1), P.f i = v)
    (hzC : z ∈ C) (huC : u ∉ C) (huz : G.Adj u z) (hdegz : G.degree z ≤ 2) :
    z = P.f 0 ∨ z = P.f (Fin.last k) := by
  classical
  obtain ⟨i, hi⟩ := hPsurj z hzC
  by_cases hi0 : i = 0
  · left; rw [hi0] at hi; exact hi.symm
  · by_cases hil : i = Fin.last k
    · right; rw [hil] at hi; exact hi.symm
    · exfalso
      have hi_ne0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
      have hi_nek : i.val ≠ k := fun h => hil (Fin.ext (by change i.val = k; exact h))
      have hipos : 0 < i.val := Nat.pos_of_ne_zero hi_ne0
      have hiltk : i.val < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hi_nek
      have hleft : G.Adj z (P.f ⟨i.val - 1, by omega⟩) := by
        have h0 : G.Adj (P.f (⟨i.val - 1, by omega⟩ : Fin k).castSucc) (P.f (⟨i.val - 1, by omega⟩ : Fin k).succ) := P.adj ⟨i.val - 1, by omega⟩
        have hcast : (⟨i.val - 1, by omega⟩ : Fin k).castSucc = ⟨i.val - 1, by omega⟩ := by apply Fin.ext; simp
        have hsucc : (⟨i.val - 1, by omega⟩ : Fin k).succ = i := by apply Fin.ext; simp [Fin.succ]; omega
        exact (hi ▸ (hsucc ▸ (hcast ▸ h0))).symm
      have hright : G.Adj z (P.f ⟨i.val + 1, by omega⟩) := by
        have h0 : G.Adj (P.f (⟨i.val, hiltk⟩ : Fin k).castSucc) (P.f (⟨i.val, hiltk⟩ : Fin k).succ) := P.adj ⟨i.val, hiltk⟩
        have hcast : (⟨i.val, hiltk⟩ : Fin k).castSucc = i := by apply Fin.ext; simp
        have hsucc : (⟨i.val, hiltk⟩ : Fin k).succ = ⟨i.val + 1, by omega⟩ := by apply Fin.ext; simp
        have h0' : G.Adj (P.f i) (P.f ⟨i.val + 1, by omega⟩) := by simpa [hcast, hsucc] using h0
        simpa [hi] using h0'
      have hu1 : u ≠ P.f ⟨i.val - 1, by omega⟩ := by
        intro h; exact huC (h ▸ hPcov ⟨i.val - 1, by omega⟩)
      have hu2 : u ≠ P.f ⟨i.val + 1, by omega⟩ := by
        intro h; exact huC (h ▸ hPcov ⟨i.val + 1, by omega⟩)
      have h12 : P.f ⟨i.val - 1, by omega⟩ ≠ P.f ⟨i.val + 1, by omega⟩ := by
        intro h
        have hval : i.val - 1 = i.val + 1 := congrArg Fin.val (P.inj h)
        have hlt : i.val - 1 < i.val + 1 := Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) (Nat.lt_succ_self i.val)
        exact Nat.ne_of_lt hlt hval
      have h3 : 3 ≤ G.degree z :=
        three_neighbors_deg3 G z u (P.f ⟨i.val - 1, by omega⟩) (P.f ⟨i.val + 1, by omega⟩)
          huz.symm hleft hright hu1 hu2 h12
      omega

/-- Drop the first endpoint `P.f 0` of a Hamilton path and use `u`'s adjacency to a
deep-internal vertex (`2 ≤ i ≤ k - 1`) to get `CompCDS_k G (C.erase (P.f 0)) u 2`. -/
private lemma cds2_of_drop_first (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u : V) {k : ℕ} (hk3 : 3 ≤ k) (hkC : k + 1 = C.card)
    (P : PathVec G k) (hPcov : ∀ i : Fin (k + 1), P.f i ∈ C)
    (hPsurj : ∀ v ∈ C, ∃ i : Fin (k + 1), P.f i = v)
    (x : V) (hux : G.Adj u x)
    (hxint : ∃ i : Fin (k + 1), 2 ≤ i.val ∧ i.val ≤ k - 1 ∧ P.f i = x) :
    CompCDS_k G (C.erase (P.f 0)) u 2 := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hcov' : ∀ i : Fin (k - 1 + 1), (P.drop 1 hk1).f i ∈ C.erase (P.f 0) := (drop_first_hamPath G hk1 C P hPcov hPsurj).1
  have hsurj' : ∀ v ∈ C.erase (P.f 0), ∃ i : Fin (k - 1 + 1), (P.drop 1 hk1).f i = v := (drop_first_hamPath G hk1 C P hPcov hPsurj).2
  have hC'card : 3 ≤ (C.erase (P.f 0)).card := by
    rw [Finset.card_erase_of_mem (hPcov 0), ← hkC]; omega
  have hkC' : (k - 1) + 1 = (C.erase (P.f 0)).card := by
    rw [Finset.card_erase_of_mem (hPcov 0), ← hkC]; omega
  obtain ⟨i, hi2, hik1, hix⟩ := hxint
  have hxint' : ∃ i' : Fin (k - 1 + 1), (P.drop 1 hk1).f i' = x ∧ i' ≠ 0 ∧ i' ≠ Fin.last (k - 1) := by
    refine ⟨⟨i.val - 1, by omega⟩, ?_, ?_, ?_⟩
    · dsimp [PathVec.drop]
      have hcast : (⟨1 + (i.val - 1), by omega⟩ : Fin (k + 1)) = i := Fin.ext (by omega : 1 + (i.val - 1) = i.val)
      exact (congrArg P.f hcast).trans hix
    · exact Fin.ne_of_val_ne (by omega : i.val - 1 ≠ 0)
    · exact Fin.ne_of_val_ne (by omega : i.val - 1 ≠ k - 1)
  exact compCDS_k_two_of_hamPath_internal G (C.erase (P.f 0)) u hC'card (P.drop 1 hk1)
    hkC' hcov' hsurj' x hux hxint'

/-- **Cell (B) closure** (oriented, deep internal): `z = P.f 0` (degree `≤ 2`, dominated
by `u`), `u` adjacent to a deep-internal vertex `x = P.f i` (`2 ≤ i ≤ k-1`, so also the
penultimate `i = k-1`); dropping `z` gives `CompCDS_k G (C0.erase z) u 2`, and with the
`CompCDS_k G C1 u 3` component the lollipop gluing yields `6 ≤ Ls G`. -/
theorem cellB_ls6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (u z : V) (C0 C1 : Finset V)
    (hzC0 : z ∈ C0) (huC0 : u ∉ C0) (huz : G.Adj u z)
    (hdisj : Disjoint C0 C1) (hcover : Finset.univ.erase u = C0 ∪ C1)
    (hdegz : G.degree z ≤ 2)
    {k : ℕ} (hkC : k + 1 = C0.card)
    (P : PathVec G k) (hPcov : ∀ i : Fin (k + 1), P.f i ∈ C0)
    (hPsurj : ∀ v ∈ C0, ∃ i : Fin (k + 1), P.f i = v)
    (hz0 : z = P.f 0)
    (hx : V) (hux : G.Adj u hx)
    (hxint : ∃ i : Fin (k + 1), 2 ≤ i.val ∧ i.val ≤ k - 1 ∧ P.f i = hx)
    (hC1 : CompCDS_k G C1 u 3) :
    (6 : ℝ) ≤ Ls G := by
  classical
  obtain ⟨i, hi2, hik1, hix⟩ := hxint
  have hk3 : 3 ≤ k := by omega
  have hcds : CompCDS_k G (C0.erase (P.f 0)) u 2 :=
    cds2_of_drop_first G C0 u hk3 hkC P hPcov hPsurj hx hux ⟨i, hi2, hik1, hix⟩
  have hcds_z : CompCDS_k G (C0.erase z) u 2 := by
    simpa [← hz0] using hcds
  exact ls6_of_lollipop G u C0 C1 z hzC0 huz hdisj hcover hcds_z hC1

/-- **Cell (B) closure** (oriented, shallow internal): `z = P.f 0`, `u ~ z`, `u ~ P.f 1`
(the only internal `u`-neighbour, `4 ≤ k`); the 3-branch dichotomy yields
`CompCDS_k G C0 u 3` (3+3 gluing) or `CompCDS_k G (C0.erase z) u 2` (lollipop). -/
theorem cellB_ls6_shallow (G : SimpleGraph V) [DecidableRel G.Adj]
    (u z : V) (C0 C1 : Finset V)
    (hzC0 : z ∈ C0) (huC0 : u ∉ C0) (huz : G.Adj u z)
    (hdisj : Disjoint C0 C1) (hcover : Finset.univ.erase u = C0 ∪ C1)
    (hdegz : G.degree z ≤ 2)
    (hrest : ∀ v ∈ C0, v ≠ z → 3 ≤ G.degree v)
    (hclosed : ∀ v ∈ C0, G.neighborFinset v ⊆ insert u C0)
    {k : ℕ} (hk4 : 4 ≤ k) (hkC : k + 1 = C0.card)
    (P : PathVec G k) (hPcov : ∀ i : Fin (k + 1), P.f i ∈ C0)
    (hPsurj : ∀ v ∈ C0, ∃ i : Fin (k + 1), P.f i = v)
    (hz0 : z = P.f 0)
    (hu1 : G.Adj u (P.f ⟨1, by omega⟩))
    (hC1 : CompCDS_k G C1 u 3) :
    (6 : ℝ) ≤ Ls G := by
  classical
  have hP0u : G.Adj u (P.f 0) := hz0 ▸ huz
  have hdeg0 : G.degree (P.f 0) ≤ 2 := by
    rw [← hz0]; exact hdegz
  have hrest' : ∀ v ∈ C0, v ≠ P.f 0 → 3 ≤ G.degree v := by
    intro v hv hvne
    exact hrest v hv (by intro h; exact hvne (hz0 ▸ h))
  rcases hamPathNu_dichotomy G C0 u hk4 hkC P hPcov hPsurj hP0u hu1 hdeg0 hrest' hclosed huC0
    with hcds3 | hcds2
  · exact ls6_of_compCDS_gluing G u C0 C1 hdisj hcover (by norm_num) hcds3 hC1
  · have hcds2_z : CompCDS_k G (C0.erase z) u 2 := by
      simpa [← hz0] using hcds2
    exact ls6_of_lollipop G u C0 C1 z hzC0 huz hdisj hcover hcds2_z hC1

end WOWII190
