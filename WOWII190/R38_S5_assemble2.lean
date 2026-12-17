import WOWII190.R38_S5_fix1
import WOWII190.R38_S5_d6b
import WOWII190.R38_S5_k5_of_d7_d6b_allbad6
import WOWII190.R38_S5_allbad6red
import WOWII190.R38_S5_k6
import WOWII190.R38_S5_k7

/-!
# R38_S5_assemble2.lean — assembly of `delZ_nonOneTough_s5_14to17` with **4** sockets
# (session 8): the k = 5 `sock_d6b` socket is now discharged by `R38_S5_d6b`.

This closes the dispatch `S.card = k` over `k = 1, 2..3, 4, 5, 6, 7` **modulo explicit sockets**:

* `k = 1`: `sock_k1` (the `k = 1` branch `delZ_k1_s5_14to17`, still open: drafts have sorries);
* `k = 2..3`: proved (`delZ_k_mid_s5_14to17`, `R38_S5_fix1`);
* `k = 4`: proved (`delZ_k4_s5_14to17`, `R38_S5_fix1`);
* `k = 5`: `sock_k5_d7`, `sock_k5_red2` (**`sock_k5_d6b` proved**: `S5_k5_sock_d6b_proved`) (chain
  `red2 -> red -> nobig_allbad6` via `R38_S5_allbad6red`, `R38_S5_allbad6`,
  then `delZ_k5_s5_14to17_of_d7_d6b_allbad6`);
* `k = 6`: `sock_k6` = `S5_k6_sock_5to7` (`R38_S5_k6`);
* `k = 7`: **proved, no socket** (`delZ_k7_s5_14to17`, `R38_S5_k7`).

No `sorry` / `native_decide` / new axioms.
-/

set_option maxHeartbeats 1000000

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Non-1-tough `G - z` closure for `s = 5, 14 <= n <= 17` (`Δ ∈ {4, 5, 6, 7}`)**,
modulo the explicit sockets listed in the module docstring. -/
theorem delZ_nonOneTough_s5_14to17_4sock [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hn1 : 14 ≤ Fintype.card V) (hn4 : Fintype.card V ≤ 17)
    (hnotTough : ¬ IsOneTough (G.induce {v : V | v ≠ z}))
    (hLs : Ls G < 10)
    (sock_k1 : ∀ (S : Finset V), z ∉ S → S.card = 1 →
        ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2), Function.Surjective f →
        (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) → IsTraceable G)
    (sock_k5_d7 : ∀ (Δ : ℕ) (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7) (hn : Fintype.card V = 10 + Δ)
        (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 5)
        (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6) (hf : Function.Surjective f)
        (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v),
        S5_k5_sock_d7 G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno)
    (sock_k5_red2 : ∀ (Δ : ℕ) (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7) (hn : Fintype.card V = 10 + Δ)
        (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 5)
        (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6) (hf : Function.Surjective f)
        (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v),
        S5_k5_sock_nobig_allbad6_red2 G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno)
    (sock_k6 : ∀ (Δ : ℕ) (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7) (hn : Fintype.card V = 10 + Δ)
        (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 6)
        (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 7) (hf : Function.Surjective f)
        (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v),
        S5_k6_sock_5to7 G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno) :
    IsTraceable G := by
  set Δ := Fintype.card V - 10 with hΔ_def
  have hΔ4 : 4 ≤ Δ := by omega
  have hΔ7 : Δ ≤ 7 := by omega
  have hn_eq : Fintype.card V = 10 + Δ := by omega
  unfold IsOneTough at hnotTough; push Not at hnotTough
  obtain ⟨S', hS'_ne, f', hf', hno'⟩ := hnotTough
  let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hzS : z ∉ S := fun h => by
    obtain ⟨⟨x, hx⟩, _, hxeq⟩ := mem_map.mp h; exact hx hxeq
  have hScard_eq : S.card = S'.card := card_map _
  have hS_ne : S.Nonempty := ⟨hS'_ne.choose.1, mem_map.mpr ⟨hS'_ne.choose, hS'_ne.choose_spec, rfl⟩⟩
  have hmem_S : ∀ w : V, (hw : w ≠ z) → (w ∈ S ↔ (⟨w, hw⟩ : {v : V | v ≠ z}) ∈ S') := fun w hw => by
    simp only [S, mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
    exact ⟨fun ⟨a, ha, hmem, heq⟩ => by subst heq; exact hmem, fun h => ⟨w, hw, h, rfl⟩⟩
  let f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1) := fun w =>
    Fin.cast (by omega : S'.card + 1 = S.card + 1)
      (f' ⟨⟨w.1, w.2.1⟩, fun hm => w.2.2 ((hmem_S w.1 w.2.1).mpr hm)⟩)
  have hf : Function.Surjective f := fun i => by
    obtain ⟨⟨⟨v, hv⟩, hvS'⟩, hfv⟩ := hf' (Fin.cast (by omega : S.card + 1 = S'.card + 1) i)
    refine ⟨⟨v, hv, fun hm => hvS' ((hmem_S v hv).mp hm)⟩, ?_⟩
    dsimp only [f]; rw [hfv]; exact Fin.ext (by simp)
  have hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v := fun u v huv => by
    have heq := hno' ⟨⟨u.1, u.2.1⟩, fun hm => u.2.2 ((hmem_S u.1 u.2.1).mpr hm)⟩
      ⟨⟨v.1, v.2.1⟩, fun hm => v.2.2 ((hmem_S v.1 v.2.1).mpr hm)⟩ huv
    dsimp only [f]; rw [heq]
  have hsurj_le : S.card + 1 ≤ Fintype.card V - 1 - S.card := by
    have hcard_dom : Fintype.card {w : V // w ≠ z ∧ w ∉ S} = Fintype.card V - 1 - S.card := by
      rw [Fintype.card_subtype]
      have heq : (Finset.univ.filter (fun w : V => w ≠ z ∧ w ∉ S)) = Finset.univ \ insert z S := by
        ext w; simp [mem_sdiff, mem_insert, not_or]
      rw [heq, Finset.card_sdiff_of_subset (subset_univ _), card_univ, card_insert_of_notMem hzS]; omega
    have hle := Fintype.card_le_of_surjective f hf
    rw [Fintype.card_fin, hcard_dom] at hle; exact hle
  have hS_ub : S.card ≤ 7 := by omega
  by_cases hk1 : S.card = 1
  · let f2 : {w : V // w ≠ z ∧ w ∉ S} → Fin 2 := fun w => Fin.cast (by omega : S.card + 1 = 2) (f w)
    have hf2 : Function.Surjective f2 := fun i => by
      obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : 2 = S.card + 1) i)
      exact ⟨w, by dsimp only [f2]; rw [hw]; exact Fin.ext (by simp)⟩
    have hno2 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f2 u = f2 v := fun u v huv => by
      dsimp only [f2]; rw [hno u v huv]
    exact sock_k1 S hzS hk1 f2 hf2 hno2
  · by_cases hmid : S.card ≤ 3
    · exfalso
      exact delZ_k_mid_s5_14to17 G hConn z hΔ4 hΔ7 (by have h := Finset.card_pos.mpr hS_ne; omega)
        (by omega) hn_eq hrest hdz hLs S hzS rfl f hf hno
    · by_cases hk4 : S.card = 4
      · exfalso
        let f4 : {w : V // w ≠ z ∧ w ∉ S} → Fin 5 := fun w => Fin.cast (by omega : S.card + 1 = 5) (f w)
        have hf4 : Function.Surjective f4 := fun i => by
          obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : 5 = S.card + 1) i)
          exact ⟨w, by dsimp only [f4]; rw [hw]; exact Fin.ext (by simp)⟩
        have hno4 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f4 u = f4 v := fun u v huv => by
          dsimp only [f4]; rw [hno u v huv]
        exact delZ_k4_s5_14to17 G hConn z hΔ4 hΔ7 hn_eq hrest hdz hLs S hzS hk4 f4 hf4 hno4
      · by_cases hk5 : S.card = 5
        · exfalso
          let f5 : {w : V // w ≠ z ∧ w ∉ S} → Fin 6 := fun w => Fin.cast (by omega : S.card + 1 = 6) (f w)
          have hf5 : Function.Surjective f5 := fun i => by
            obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : 6 = S.card + 1) i)
            exact ⟨w, by dsimp only [f5]; rw [hw]; exact Fin.ext (by simp)⟩
          have hno5 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f5 u = f5 v := fun u v huv => by
            dsimp only [f5]; rw [hno u v huv]
          have hred2 : S5_k5_sock_nobig_allbad6_red2 G hConn z Δ hΔ4 hΔ7 hn_eq hrest hdz hLs S hzS hk5 f5 hf5 hno5 :=
            sock_k5_red2 Δ hΔ4 hΔ7 hn_eq S hzS hk5 f5 hf5 hno5
          have hred : S5_k5_sock_nobig_allbad6_red G hConn z Δ hΔ4 hΔ7 hn_eq hrest hdz hLs S hzS hk5 f5 hf5 hno5 :=
            S5_k5_nobig_allbad6_red_of_red2 G hConn z Δ hΔ4 hΔ7 hn_eq hrest hdz hLs S hzS hk5 f5 hf5 hno5 hred2
          have hnb : S5_k5_sock_nobig_allbad6 G hConn z Δ hΔ4 hΔ7 hn_eq hrest hdz hLs S hzS hk5 f5 hf5 hno5 :=
            S5_k5_nobig_allbad6_of_red G hConn z Δ hΔ4 hΔ7 hn_eq hrest hdz hLs S hzS hk5 f5 hf5 hno5 hred
          exact delZ_k5_s5_14to17_of_d7_d6b_allbad6 G hConn z hΔ4 hΔ7 hn_eq hrest hdz hLs S hzS hk5 f5 hf5 hno5
            (sock_k5_d7 Δ hΔ4 hΔ7 hn_eq S hzS hk5 f5 hf5 hno5)
            (S5_k5_sock_d6b_proved G hConn z Δ hΔ4 hΔ7 hn_eq hrest hdz hLs S hzS hk5 f5 hf5 hno5) hnb
        · by_cases hk6 : S.card = 6
          · let f6 : {w : V // w ≠ z ∧ w ∉ S} → Fin 7 := fun w => Fin.cast (by omega : S.card + 1 = 7) (f w)
            have hf6 : Function.Surjective f6 := fun i => by
              obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : 7 = S.card + 1) i)
              exact ⟨w, by dsimp only [f6]; rw [hw]; exact Fin.ext (by simp)⟩
            have hno6 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f6 u = f6 v := fun u v huv => by
              dsimp only [f6]; rw [hno u v huv]
            exact delZ_k6_s5_14to17 G hConn z hΔ4 hΔ7 hn_eq hrest hdz hLs S hzS hk6 f6 hf6 hno6
              (sock_k6 Δ hΔ4 hΔ7 hn_eq S hzS hk6 f6 hf6 hno6)
          · have hk7 : S.card = 7 := by omega
            have hΔ6 : 6 ≤ Δ := by omega
            let f7 : {w : V // w ≠ z ∧ w ∉ S} → Fin 8 := fun w => Fin.cast (by omega : S.card + 1 = 8) (f w)
            have hf7 : Function.Surjective f7 := fun i => by
              obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : 8 = S.card + 1) i)
              exact ⟨w, by dsimp only [f7]; rw [hw]; exact Fin.ext (by simp)⟩
            have hno7 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f7 u = f7 v := fun u v huv => by
              dsimp only [f7]; rw [hno u v huv]
            exact delZ_k7_s5_14to17 G hConn z hΔ6 hΔ7 hn_eq hrest hdz hLs S hzS hk7 f7 hf7 hno7

end WOWII190
