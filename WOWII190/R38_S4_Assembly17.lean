import WOWII190.R38_S4_Assembly
import WOWII190.R38_S4_K1_NotUZ17
import WOWII190.R38_S4_K1_NotUZ21
import WOWII190.R38_S4_KCells35

/-!
# `R38_S4_Assembly17.lean` — `s = 4` window assembly, **sockets17** (`n = 12` `hTdisc` wired)

Same statement shape as `delZ_nonOneTough_s4_11to16_of_sockets16`
(`R38_S4_Assembly16.lean`, untouched), with the `hTdisc` socket **restricted to
`Fintype.card V ≠ 12`**: the `n = 12` half of `hTdisc` is discharged unconditionally by
`s4w35_hTdisc_n12` (`R38_S4_KCells35.lean`, built on `s4w34_hstar3_n12` of
`R38_S4_KCells34.lean`, which closes `|S| ∈ {3, 4, 5}` at `n = 12`).

Concretely the proof builds
`hTdiscFull : ∀ S, z ∉ S → 3 ≤ S.card → ∀ f, surj → hno → ¬IsConnectedSet G (S ∪ {z}) → IsTraceable G`
by `by_cases h12 : Fintype.card V = 12`:
* `n = 12` → `s4w35_hTdisc_n12 G hConn z hrest hdz hn1 hn2 hLs h12`;
* `n ≠ 12` → the socket `hTdisc` (which carries `Fintype.card V ≠ 12`).

`hTdiscFull` is then fed to `delZ_s4_kge3_contra` exactly as `hTdisc` was in sockets16.

The socket `hE1_notuz_rest` is unchanged from sockets16 (16 refuted `k = 1, u ≉ z`,
common-neighbour-free cells + no-common-neighbour cell + `hLs`).  The recast helpers
`delZ_s4_recastF` / `_surj` / `_const` are reused from `R38_S4_Assembly.lean`.

0 sorry, no `native_decide`, no new axioms.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`s = 4` window assembly, sockets17**: `hTdisc` restricted to `Fintype.card V ≠ 12`;
the `n = 12` half is discharged unconditionally by `s4w35_hTdisc_n12`
(`R38_S4_KCells35.lean`, from `s4w34_hstar3_n12`).

Sockets: `hE1_notuz_rest` (strengthened: refutes `(3,11)` and `(11,3)` as well; carries `hLs`),
`hTdisc` (**only `n ≠ 12`**). -/
theorem delZ_nonOneTough_s4_11to16_of_sockets17 [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 16)
    (hnotTough : ¬ IsOneTough (G.induce {v : V | v ≠ z})) (hLs : Ls G < 8)
    (hE1_notuz_rest : ∀ (S : Finset V), z ∉ S → S.card = 1 →
      (∀ u : V, S = {u} → ¬ G.Adj u z) →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ (∀ u : V, S = {u} → ∃ (a : V) (ha : a ≠ z ∧ a ∉ S), G.Adj a u ∧ G.Adj a z ∧
        5 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = f ⟨a, ha⟩)).card ∧
        4 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ ≠ f ⟨a, ha⟩)).card) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 6) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 6 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 4 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 5) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 5 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 4) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 4 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 6) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 6 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 4) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 7) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 7 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 8) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 8 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 9) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 9 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 10) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 10 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 11) →
      ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 11 ∧ (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3) →
      (hLs : Ls G < 8) →
      IsTraceable G)
    (hTdisc : ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V ≠ 12 → IsTraceable G) :
    IsTraceable G := by
  classical
  obtain ⟨S, f, hzS, hSne, hf, hno, _hsurj, _hS7⟩ :=
    delZ_nonOneTough_s4_11to16_extract G z hn1 hn2 hnotTough
  -- `hTdisc` is only assumed for `Fintype.card V ≠ 12`; the `n = 12` case is closed by
  -- `s4w35_hTdisc_n12` (`R38_S4_KCells35.lean`, i.e. `s4w34_hstar3_n12`).
  have hTdiscFull : ∀ (S' : Finset V), z ∉ S' → 3 ≤ S'.card →
      ∀ (f' : {w : V // w ≠ z ∧ w ∉ S'} → Fin (S'.card + 1)), Function.Surjective f' →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S'}, G.Adj u.1 v.1 → f' u = f' v) →
      ¬ IsConnectedSet G (S' ∪ {z}) → IsTraceable G := by
    intro S' hzS' hS3' f' hf' hno' hnc'
    by_cases h12 : Fintype.card V = 12
    · exact s4w35_hTdisc_n12 G hConn z hrest hdz hn1 hn2 hLs h12 S' hzS' hS3' f' hf' hno' hnc'
    · exact hTdisc S' hzS' hS3' f' hf' hno' hnc' h12
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
  by_cases hS1 : S.card = 1
  · have hc : S.card + 1 = 2 := by omega
    let f2 := delZ_s4_recastF z S hc f
    have hf2 : Function.Surjective f2 := delZ_s4_recastF_surj z S hc f hf
    have hno2 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f2 u = f2 v :=
      delZ_s4_recastF_const G z S hc f hno
    by_cases huz : ∀ u : V, S = {u} → G.Adj u z
    · exact delZ_s4_k1_contra_of_uz_socket G hConn z hrest hdz hLs ⟨hn1, hn2⟩ S hzS hS1 huz
        f2 hf2 hno2
    · have hnotuz' : ∀ u : V, S = {u} → ¬ G.Adj u z := by
        intro u hu huA
        apply huz
        intro u' hu'
        have hu'S : u' ∈ S := hu' ▸ Finset.mem_singleton_self u'
        have hu'u : u' ∈ ({u} : Finset V) := hu ▸ hu'S
        have huv : u' = u := Finset.mem_singleton.mp hu'u
        rw [huv]; exact huA
      by_cases hcn : ∀ u : V, S = {u} → ∃ (a : V) (ha : a ≠ z ∧ a ∉ S),
          G.Adj a u ∧ G.Adj a z ∧
          5 ≤ (Finset.univ.filter (fun w : V =>
            ∃ h : w ≠ z ∧ w ∉ S, f2 ⟨w, h⟩ = f2 ⟨a, ha⟩)).card ∧
          4 ≤ (Finset.univ.filter (fun w : V =>
            ∃ h : w ≠ z ∧ w ∉ S, f2 ⟨w, h⟩ ≠ f2 ⟨a, ha⟩)).card
      · exact delZ_s4_k1_contra_of_notuz_cnbr G hConn z hrest hdz hLs ⟨hn1, hn2⟩ S hzS hS1
          hnotuz' f2 hf2 hno2 hcn
      · -- common-neighbour-free cells of `k = 1, u ≠ z`
        by_cases h36 : (delZ_s4_cutFiber z S f2 (0 : Fin 2)).card = 3 ∧
            (delZ_s4_cutFiber z S f2 (1 : Fin 2)).card = 6
        · exact delZ_s4_k1_traceable_36 G hConn z hrest hdz ⟨hn1, hn2⟩ S hzS hS1 hnotuz' f2 hf2 hno2
            h36.1 h36.2
        · by_cases h63 : (delZ_s4_cutFiber z S f2 (0 : Fin 2)).card = 6 ∧
              (delZ_s4_cutFiber z S f2 (1 : Fin 2)).card = 3
          · exact delZ_s4_k1_traceable_63 G hConn z hrest hdz ⟨hn1, hn2⟩ S hzS hS1 hnotuz' f2 hf2 hno2
              h63.2 h63.1
          · by_cases h45 : (delZ_s4_cutFiber z S f2 (0 : Fin 2)).card = 4 ∧
                (delZ_s4_cutFiber z S f2 (1 : Fin 2)).card = 5
            · exact delZ_s4_k1_traceable_45 G hConn z hrest hdz ⟨hn1, hn2⟩ S hzS hS1 hnotuz' f2 hf2 hno2
                hcn h45.1 h45.2
            · by_cases h54 : (delZ_s4_cutFiber z S f2 (0 : Fin 2)).card = 5 ∧
                  (delZ_s4_cutFiber z S f2 (1 : Fin 2)).card = 4
              · exact delZ_s4_k1_traceable_54 G hConn z hrest hdz ⟨hn1, hn2⟩ S hzS hS1 hnotuz' f2 hf2 hno2
                  hcn h54.2 h54.1
              · by_cases h46 : (delZ_s4_cutFiber z S f2 (0 : Fin 2)).card = 4 ∧
                    (delZ_s4_cutFiber z S f2 (1 : Fin 2)).card = 6
                · exact delZ_s4_k1_traceable_46 G hConn z hrest hdz ⟨hn1, hn2⟩ S hzS hS1 hnotuz' f2 hf2 hno2
                    hcn h46.1 h46.2
                · by_cases h64 : (delZ_s4_cutFiber z S f2 (0 : Fin 2)).card = 6 ∧
                      (delZ_s4_cutFiber z S f2 (1 : Fin 2)).card = 4
                  · exact delZ_s4_k1_traceable_64 G hConn z hrest hdz ⟨hn1, hn2⟩ S hzS hS1 hnotuz' f2 hf2 hno2
                      hcn h64.2 h64.1
                  · by_cases h37 : (delZ_s4_cutFiber z S f2 (0 : Fin 2)).card = 3 ∧
                        (delZ_s4_cutFiber z S f2 (1 : Fin 2)).card = 7
                    · exact delZ_s4_k1_traceable_37 G hConn z hrest hdz ⟨hn1, hn2⟩ S hzS hS1 hnotuz' f2 hf2 hno2
                        hcn h37.1 h37.2
                    · by_cases h73 : (delZ_s4_cutFiber z S f2 (0 : Fin 2)).card = 7 ∧
                          (delZ_s4_cutFiber z S f2 (1 : Fin 2)).card = 3
                      · exact delZ_s4_k1_traceable_73 G hConn z hrest hdz ⟨hn1, hn2⟩ S hzS hS1 hnotuz' f2 hf2 hno2
                          hcn h73.1 h73.2
                      · by_cases h38 : (delZ_s4_cutFiber z S f2 (0 : Fin 2)).card = 3 ∧
                            (delZ_s4_cutFiber z S f2 (1 : Fin 2)).card = 8
                        · exact delZ_s4_k1_traceable_38 G hConn z hrest hdz ⟨hn1, hn2⟩ S hzS hS1 hnotuz' f2 hf2 hno2
                            hcn hLs h38.1 h38.2
                        · by_cases h83 : (delZ_s4_cutFiber z S f2 (0 : Fin 2)).card = 8 ∧
                              (delZ_s4_cutFiber z S f2 (1 : Fin 2)).card = 3
                          · exact delZ_s4_k1_traceable_83 G hConn z hrest hdz ⟨hn1, hn2⟩ S hzS hS1 hnotuz' f2 hf2 hno2
                              hcn hLs h83.1 h83.2
                          · by_cases h39 : (delZ_s4_cutFiber z S f2 (0 : Fin 2)).card = 3 ∧
                                (delZ_s4_cutFiber z S f2 (1 : Fin 2)).card = 9
                            · exact delZ_s4_k1_traceable_39 G hConn z hrest hdz ⟨hn1, hn2⟩ S hzS hS1 hnotuz' f2 hf2 hno2
                                hcn hLs K9Kernel_proved h39.1 h39.2
                            · by_cases h93 : (delZ_s4_cutFiber z S f2 (0 : Fin 2)).card = 9 ∧
                                  (delZ_s4_cutFiber z S f2 (1 : Fin 2)).card = 3
                              · exact delZ_s4_k1_traceable_93 G hConn z hrest hdz ⟨hn1, hn2⟩ S hzS hS1 hnotuz' f2 hf2 hno2
                                  hcn hLs K9Kernel_proved h93.1 h93.2
                              · by_cases h310 : (delZ_s4_cutFiber z S f2 (0 : Fin 2)).card = 3 ∧
                                    (delZ_s4_cutFiber z S f2 (1 : Fin 2)).card = 10
                                · exact delZ_s4_k1_traceable_310_proved G hConn z hrest hdz ⟨hn1, hn2⟩ S
                                    hzS hS1 hnotuz' f2 hf2 hno2 hcn hLs h310.1 h310.2
                                · by_cases h103 : (delZ_s4_cutFiber z S f2 (0 : Fin 2)).card = 10 ∧
                                      (delZ_s4_cutFiber z S f2 (1 : Fin 2)).card = 3
                                  · exact delZ_s4_k1_traceable_103_proved G hConn z hrest hdz ⟨hn1, hn2⟩ S
                                      hzS hS1 hnotuz' f2 hf2 hno2 hcn hLs h103.1 h103.2
                                  · by_cases h311 : (delZ_s4_cutFiber z S f2 (0 : Fin 2)).card = 3 ∧
                                        (delZ_s4_cutFiber z S f2 (1 : Fin 2)).card = 11
                                    · exact delZ_s4_k1_traceable_311_proved' G hConn z hrest hdz
                                        ⟨hn1, hn2⟩ S hzS hS1 hnotuz' f2 hf2 hno2 hcn hLs h311.1 h311.2
                                    · by_cases h113 : (delZ_s4_cutFiber z S f2 (0 : Fin 2)).card = 11 ∧
                                          (delZ_s4_cutFiber z S f2 (1 : Fin 2)).card = 3
                                      · exact delZ_s4_k1_traceable_113_proved' G hConn z hrest hdz
                                          ⟨hn1, hn2⟩ S hzS hS1 hnotuz' f2 hf2 hno2 hcn hLs h113.1 h113.2
                                      · exact hE1_notuz_rest S hzS hS1 hnotuz' f2 hf2 hno2 hcn h36 h63
                                          h45 h54 h46 h64 h37 h73 h38 h83 h39 h93 h310 h103 h311 h113
                                          hLs
  · by_cases hS2 : S.card = 2
    · have hc : S.card + 1 = 3 := by omega
      have hf3 := delZ_s4_recastF_surj z S hc f hf
      have hno3 := delZ_s4_recastF_const G z S hc f hno
      by_cases h16 : Fintype.card V = 16
      · exact (delZ_s4_k2_n16_contra_uncond G hConn z hrest hdz hLs h16 S hzS hS2
          (delZ_s4_recastF z S hc f) hf3 hno3).elim
      · exact (delZ_s4_k2_11to15_contra G hConn z hrest hdz hLs ⟨hn1, by omega⟩ S hzS hS2
          (delZ_s4_recastF z S hc f) hf3 hno3).elim
    · have hS3 : 3 ≤ S.card := by omega
      exact delZ_s4_kge3_contra G hConn z hrest hdz hn1 hn2 hLs S hzS hS3 f hf hno
        (delZ_s4_kge3_Tconn_big_of_big5deep G hConn z hrest hdz hn1 hn2 hLs
          (delZ_s4_kge3_Tconn_big_of_unique G hConn z hrest hdz hn1 hn2 hLs
            (delZ_s4_kge3_Tconn_big_of_uniq6 G hConn z hrest hdz hn1 hn2 hLs
              (delZ_s4_kge3_uniq6 G hConn z hrest hdz hn1 hn2 hLs)))) hTdiscFull

#print axioms WOWII190.delZ_nonOneTough_s4_11to16_of_sockets17

end WOWII190
