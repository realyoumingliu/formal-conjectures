import WOWII190.DelZ_Absorption

/-! # `DelZ_Pigeon_TieBreak.lean` — tie-breaking pigeonhole for `s = 15` (0 sorry) -/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma choose_strict_mono {a b u : ℕ} (hu : 1 ≤ u) (hub : u ≤ b) (hab : a < b) :
    Nat.choose a u < Nat.choose b u := by
  have hstep : ∀ k : ℕ, u ≤ k + 1 → Nat.choose k u < Nat.choose (k + 1) u := fun k hk => by
    obtain ⟨u', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
    rw [Nat.choose_succ_succ]; have := Nat.choose_pos (by omega : u' ≤ k); omega
  have h1 := Nat.choose_le_choose u (by omega : a ≤ b - 1)
  have h2 : Nat.choose (b - 1) u < Nat.choose b u := by
    have hb : b - 1 + 1 = b := by omega
    rw [← hb]; exact hstep (b - 1) (by omega)
  omega

private lemma card_powersetCard_filter_mem {α : Type*} [DecidableEq α]
    (A : Finset α) {v : α} (hv : v ∈ A) {u : ℕ} (hu : 1 ≤ u) :
    ((A.powersetCard u).filter (fun U => v ∈ U)).card = Nat.choose (A.card - 1) (u - 1) := by
  have hfilter : (A.powersetCard u).filter (fun U => v ∈ U) =
      ((A.erase v).powersetCard (u - 1)).image (fun U' => insert v U') := by
    ext U; simp only [mem_filter, mem_powersetCard, mem_image]
    constructor
    · rintro ⟨⟨hUsub, hUcard⟩, hvU⟩
      refine ⟨U.erase v, ⟨fun w hw => mem_erase.mpr ⟨(mem_erase.mp hw).1,
        hUsub (mem_of_mem_erase hw)⟩, by rw [card_erase_of_mem hvU]; omega⟩, insert_erase hvU⟩
    · rintro ⟨U', ⟨hU'sub, hU'card⟩, rfl⟩
      have hv_not : v ∉ U' := fun h => (mem_erase.mp (hU'sub h)).1 rfl
      refine ⟨⟨fun w hw => (mem_insert.mp hw).elim (fun h => h ▸ hv)
        (fun h => mem_of_mem_erase (hU'sub h)), by rw [card_insert_of_notMem hv_not, hU'card]; omega⟩,
        mem_insert_self v U'⟩
  rw [hfilter, card_image_of_injOn]
  · rw [card_powersetCard, card_erase_of_mem hv]
  · intro a ha b hb hab
    have hav : v ∉ a := fun h => (mem_erase.mp ((mem_powersetCard.mp ha).1 h)).1 rfl
    have hbv : v ∉ b := fun h => (mem_erase.mp ((mem_powersetCard.mp hb).1 h)).1 rfl
    ext w; by_cases hwv : w = v
    · subst hwv; exact ⟨fun h => absurd h hav, fun h => absurd h hbv⟩
    · simpa [mem_insert, hwv] using congrArg (w ∈ ·) hab

lemma pigeon_powersetCard_eq_div (G : SimpleGraph V) [DecidableRel G.Adj]
    (Nb1 B : Finset V) {N bnd c dmax u : ℕ}
    (hN : N ≤ Nb1.card) (hu1 : 1 ≤ u) (_hdmax : 1 ≤ dmax)
    (hmiss : ∀ x ∈ B, (Nb1 \ G.neighborFinset x).card ≤ dmax) (hBc : B.card ≤ c)
    (heq : c * Nat.choose dmax u = bnd * Nat.choose N u)
    (hnoDiv : ¬ Nat.choose (dmax - 1) (u - 1) ∣ bnd * Nat.choose (N - 1) (u - 1)) :
    ∃ U ∈ Nb1.powersetCard u, (B.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card < bnd := by
  classical
  let miss : V → Finset V := fun x => Nb1 \ G.neighborFinset x
  have hbnd_pos : 0 < bnd := by
    by_contra h0; rw [show bnd = 0 by omega, zero_mul] at hnoDiv; exact hnoDiv (dvd_zero _)
  have huN : u ≤ N := by
    by_contra hgt; by_cases h1 : u = 1
    · subst h1; simp at hnoDiv
    · rw [Nat.choose_eq_zero_of_lt (by omega : N - 1 < u - 1), mul_zero] at hnoDiv; exact hnoDiv (dvd_zero _)
  have hudmax : u ≤ dmax := by
    by_contra hgt; rw [Nat.choose_eq_zero_of_lt (by omega : dmax < u), mul_zero] at heq
    exact absurd heq.symm (Nat.ne_of_gt (Nat.mul_pos hbnd_pos (Nat.choose_pos huN)))
  by_contra hall; push Not at hall
  let RT : Finset V → Finset V := fun U => B.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)
  have hRT_ge : ∀ U ∈ Nb1.powersetCard u, bnd ≤ (RT U).card := hall
  have hsum : ∑ U ∈ Nb1.powersetCard u, (RT U).card = ∑ x ∈ B, Nat.choose (miss x).card u := by
    calc ∑ U ∈ Nb1.powersetCard u, (RT U).card
        = ∑ U ∈ Nb1.powersetCard u, ∑ x ∈ B, (if ∀ w ∈ U, ¬ G.Adj w x then 1 else 0) :=
            sum_congr rfl fun U _ => by dsimp [RT]; rw [card_filter]
      _ = ∑ x ∈ B, ∑ U ∈ Nb1.powersetCard u, (if ∀ w ∈ U, ¬ G.Adj w x then 1 else 0) := sum_comm
      _ = ∑ x ∈ B, Nat.choose (miss x).card u := by
            refine sum_congr rfl fun x _ => ?_
            rw [← card_powersetCard, ← card_filter]; congr 1; ext U
            simp only [miss, mem_filter, mem_powersetCard]
            exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨fun w hw => mem_sdiff.mpr ⟨h1 hw,
              fun ha => h3 w hw ((G.mem_neighborFinset x w).mp ha).symm⟩, h2⟩,
              fun ⟨h1, h2⟩ => ⟨⟨fun w hw => (mem_sdiff.mp (h1 hw)).1, h2⟩,
              fun w hw ha => (mem_sdiff.mp (h1 hw)).2 ((G.mem_neighborFinset x w).mpr ha.symm)⟩⟩
  have hcardU : (Nb1.powersetCard u).card = Nat.choose Nb1.card u := card_powersetCard u Nb1
  have hlb1 : bnd * Nat.choose N u ≤ bnd * Nat.choose Nb1.card u := Nat.mul_le_mul_left bnd (Nat.choose_le_choose u hN)
  have hlb2 : bnd * Nat.choose Nb1.card u ≤ ∑ U ∈ Nb1.powersetCard u, (RT U).card :=
    (by rw [sum_const, smul_eq_mul, hcardU, Nat.mul_comm] :
      bnd * Nat.choose Nb1.card u = ∑ _U ∈ Nb1.powersetCard u, bnd).trans_le (sum_le_sum hRT_ge)
  have hub1 : ∑ x ∈ B, Nat.choose (miss x).card u ≤ B.card * Nat.choose dmax u :=
    (sum_le_sum fun x hx => Nat.choose_le_choose u (hmiss x hx)).trans_eq (by rw [sum_const, smul_eq_mul])
  have hub2 : B.card * Nat.choose dmax u ≤ c * Nat.choose dmax u := Nat.mul_le_mul_right _ hBc
  have hNb1_eq : Nb1.card = N := by
    by_contra hne
    have := Nat.mul_lt_mul_of_pos_left (choose_strict_mono hu1 (by omega : u ≤ Nb1.card) (by omega : N < Nb1.card)) hbnd_pos
    omega
  have hRT_eq : ∀ U ∈ Nb1.powersetCard u, (RT U).card = bnd := fun U hU => by
    by_contra hne; have hgt : bnd < (RT U).card := by have := hRT_ge U hU; omega
    have hothers : ∑ _W ∈ (Nb1.powersetCard u).erase U, bnd ≤ ∑ W ∈ (Nb1.powersetCard u).erase U, (RT W).card :=
      sum_le_sum fun W hW => hRT_ge W (mem_of_mem_erase hW)
    have h1 := sum_erase_add (Nb1.powersetCard u) (fun _ => bnd) hU
    have h2 := sum_erase_add (Nb1.powersetCard u) (fun W => (RT W).card) hU
    have hconst : ∑ _W ∈ Nb1.powersetCard u, bnd = bnd * Nat.choose N u := by
      rw [sum_const, smul_eq_mul, hcardU, hNb1_eq, Nat.mul_comm]
    omega
  have hmiss_eq : ∀ x ∈ B, (miss x).card = dmax := fun x hx => by
    by_contra hne
    have hle_x : (miss x).card ≤ dmax := hmiss x hx
    have hlt := choose_strict_mono hu1 hudmax (by omega : (miss x).card < dmax)
    have hothers : ∑ y ∈ B.erase x, Nat.choose (miss y).card u ≤ ∑ _y ∈ B.erase x, Nat.choose dmax u :=
      sum_le_sum fun y hy => Nat.choose_le_choose u (hmiss y (mem_of_mem_erase hy))
    have h1 := sum_erase_add B (fun y => Nat.choose (miss y).card u) hx
    have h2 := sum_erase_add B (fun _ => Nat.choose dmax u) hx
    have hconst : ∑ _y ∈ B, Nat.choose dmax u = B.card * Nat.choose dmax u := by rw [sum_const, smul_eq_mul]
    omega
  obtain ⟨v, hvNb1⟩ := card_pos.mp (by omega : 0 < Nb1.card)
  let P : Finset (Finset V) := (Nb1.powersetCard u).filter (fun U => v ∈ U)
  have hP_card : P.card = Nat.choose (N - 1) (u - 1) := by rw [card_powersetCard_filter_mem Nb1 hvNb1 hu1, hNb1_eq]
  have hsum_v : ∑ U ∈ P, (RT U).card = bnd * Nat.choose (N - 1) (u - 1) := by
    rw [sum_congr rfl fun U hU => hRT_eq U (mem_filter.mp hU).1, sum_const, smul_eq_mul, hP_card, Nat.mul_comm]
  have hsum_v2 : ∑ U ∈ P, (RT U).card =
      ∑ x ∈ B, (if v ∈ miss x then Nat.choose (dmax - 1) (u - 1) else 0) := by
    calc ∑ U ∈ P, (RT U).card
        = ∑ U ∈ P, ∑ x ∈ B, (if ∀ w ∈ U, ¬ G.Adj w x then 1 else 0) :=
            sum_congr rfl fun U _ => by dsimp [RT]; rw [card_filter]
      _ = ∑ x ∈ B, ∑ U ∈ P, (if ∀ w ∈ U, ¬ G.Adj w x then 1 else 0) := sum_comm
      _ = ∑ x ∈ B, (if v ∈ miss x then Nat.choose (dmax - 1) (u - 1) else 0) := by
            refine sum_congr rfl fun x hx => ?_
            by_cases hvx : v ∈ miss x
            · rw [if_pos hvx, ← card_filter]
              have hfeq : P.filter (fun U => ∀ w ∈ U, ¬ G.Adj w x) = ((miss x).powersetCard u).filter (fun U => v ∈ U) := by
                ext U; simp only [P, miss, mem_filter, mem_powersetCard]
                exact ⟨fun ⟨⟨⟨h1, h2⟩, hvU⟩, h3⟩ => ⟨⟨fun w hw => mem_sdiff.mpr ⟨h1 hw,
                  fun ha => h3 w hw ((G.mem_neighborFinset x w).mp ha).symm⟩, h2⟩, hvU⟩,
                  fun ⟨⟨h1, h2⟩, hvU⟩ => ⟨⟨⟨fun w hw => (mem_sdiff.mp (h1 hw)).1, h2⟩, hvU⟩,
                  fun w hw ha => (mem_sdiff.mp (h1 hw)).2 ((G.mem_neighborFinset x w).mpr ha.symm)⟩⟩
              rw [hfeq, card_powersetCard_filter_mem _ hvx hu1, hmiss_eq x hx]
            · rw [if_neg hvx]; apply sum_eq_zero; intro U hU
              have hvNx : v ∈ G.neighborFinset x := by by_contra h; exact hvx (mem_sdiff.mpr ⟨hvNb1, h⟩)
              rw [if_neg fun hna => hna v (mem_filter.mp hU).2 ((G.mem_neighborFinset x v).mp hvNx).symm]
  exact hnoDiv ⟨(B.filter (fun x => v ∈ miss x)).card, by
    rw [← hsum_v, hsum_v2, ← sum_filter, sum_const, smul_eq_mul, Nat.mul_comm]⟩

lemma pigeon_tie_15_10_4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (Nb1 B : Finset V) (hN : 15 ≤ Nb1.card)
    (hmiss : ∀ x ∈ B, (Nb1 \ G.neighborFinset x).card ≤ 10) (hBc : B.card ≤ 13) :
    ∃ U ∈ Nb1.powersetCard 4, (B.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card < 2 :=
  pigeon_powersetCard_eq_div G Nb1 B (N := 15) (bnd := 2) (c := 13) (dmax := 10) (u := 4)
    hN (by norm_num) (by norm_num) hmiss hBc (by decide) (by decide)
end WOWII190
