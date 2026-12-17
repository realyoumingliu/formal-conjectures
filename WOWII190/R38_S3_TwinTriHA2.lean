import WOWII190.Defs
import WOWII190.NonOneTough
import WOWII190.DelZ_OneTough_Part1
import WOWII190.DelZ_SmallDelta_A1

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private def wdeg (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (v : V) : ℕ :=
  (G.neighborFinset v ∩ W).card

private lemma wdeg_mono {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V} (h : A ⊆ B) (v : V) :
    wdeg G A v ≤ wdeg G B v :=
  Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl _) h)

private lemma wdeg_split {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    (hAB : Disjoint A B) (v : V) :
    wdeg G (A ∪ B) v = wdeg G A v + wdeg G B v := by
  dsimp only [wdeg]
  rw [Finset.inter_union_distrib_left]
  exact Finset.card_union_of_disjoint
    (Finset.disjoint_left.mpr fun x hx1 hx2 =>
      Finset.disjoint_left.mp hAB (Finset.mem_inter.mp hx1).2 (Finset.mem_inter.mp hx2).2)

private lemma wdeg_le_pred {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {v : V} (hv : v ∈ A) :
    wdeg G A v ≤ A.card - 1 := by
  have hsub : G.neighborFinset v ∩ A ⊆ A.erase v := by
    intro y hy
    have hy' := Finset.mem_inter.mp hy
    refine Finset.mem_erase.mpr ⟨fun he => ?_, hy'.2⟩
    exact G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (he ▸ hy'.1))
  calc wdeg G A v ≤ (A.erase v).card := Finset.card_le_card hsub
    _ = A.card - 1 := Finset.card_erase_of_mem hv

private lemma sum_inter_eq_sum_inter (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  have h1 : ∀ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, (if G.Adj a b then 1 else 0) := by
    intro a _
    rw [← Finset.card_filter]
    refine congrArg Finset.card (Finset.ext fun b => ?_)
    simp only [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset]
    tauto
  have h2 : ∀ b ∈ B, (G.neighborFinset b ∩ A).card = ∑ a ∈ A, (if G.Adj b a then 1 else 0) := by
    intro b _
    rw [← Finset.card_filter]
    refine congrArg Finset.card (Finset.ext fun a => ?_)
    simp only [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset]
    tauto
  calc ∑ a ∈ A, (G.neighborFinset a ∩ B).card
      = ∑ a ∈ A, ∑ b ∈ B, (if G.Adj a b then (1:ℕ) else 0) := Finset.sum_congr rfl h1
    _ = ∑ b ∈ B, ∑ a ∈ A, (if G.Adj a b then (1:ℕ) else 0) := Finset.sum_comm
    _ = ∑ b ∈ B, ∑ a ∈ A, (if G.Adj b a then (1:ℕ) else 0) := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
          simp [G.adj_comm]
    _ = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := Finset.sum_congr rfl (fun b hb => (h2 b hb).symm)

private lemma walk_cross {G : SimpleGraph V} {W S : Finset V} :
    ∀ {a b : V} (p : G.Walk a b), (∀ w ∈ p.support, w ∈ W) → a ∈ S → b ∈ W \ S →
      ∃ s ∈ S, ∃ x ∈ W \ S, G.Adj s x := by
  intro a b p
  induction p with
  | nil =>
      intro _ ha hb
      exact absurd ha (fun h => (Finset.mem_sdiff.mp hb).2 h)
  | @cons a b' b hadj rest ih =>
      intro hsup ha hb
      have hb'W : b' ∈ W := hsup b' (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))
      by_cases hb'S : b' ∈ S
      · exact ih (fun w hw => hsup w (List.mem_cons_of_mem _ hw)) hb'S hb
      · exact ⟨a, ha, b', Finset.mem_sdiff.mpr ⟨hb'W, hb'S⟩, hadj⟩

private def Ucov (G : SimpleGraph V) [DecidableRel G.Adj] (W S T : Finset V) : Finset V :=
  W \ (T ∪ S ∪ W.filter (fun w => ∃ t ∈ T, G.Adj t w))

private lemma mem_Ucov {G : SimpleGraph V} [DecidableRel G.Adj] {W S T : Finset V} {w : V} :
    w ∈ Ucov G W S T ↔ w ∈ W ∧ w ∉ T ∧ w ∉ S ∧ ∀ t ∈ T, ¬ G.Adj t w := by
  simp only [Ucov, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hw, hnot⟩
    exact ⟨hw, fun h => hnot (Or.inl (Or.inl h)), fun h => hnot (Or.inl (Or.inr h)),
      fun t ht hadj => hnot (Or.inr ⟨hw, t, ht, hadj⟩)⟩
  · rintro ⟨hw, hT, hS, hno⟩
    refine ⟨hw, ?_⟩
    rintro ((hT' | hS') | ⟨_, t, ht, hadj⟩)
    · exact hT hT'
    · exact hS hS'
    · exact hno t ht hadj

private lemma card_union_singleton_inter {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {x : V} :
    ({x} ∪ (G.neighborFinset x ∩ A)).card = 1 + wdeg G A x := by
  have hdisj : Disjoint ({x} : Finset V) (G.neighborFinset x ∩ A) := by
    rw [Finset.disjoint_singleton_left]
    intro h
    exact G.loopless.irrefl x ((G.mem_neighborFinset x x).mp (Finset.mem_inter.mp h).1)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
  rfl

/-- `T`-lemma: the `|S| = 3` case. -/
private lemma T_lemma_S3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (hW7 : W.card = 7) (hWconn : IsConnectedSet G W)
    (c : V) (hcW : c ∉ W)
    (S : Finset V) (hSdef : S = G.neighborFinset c ∩ W) (hS3 : S.card = 3)
    (hdeg3 : ∀ v ∈ W, v ∉ G.neighborFinset c → 3 ≤ wdeg G W v) :
    ∃ T : Finset V, T ⊆ W ∧ T.card ≤ 3 ∧ T.Nonempty ∧ IsConnectedSet G (insert c T) ∧
      T.card + (Ucov G W S T).card ≤ 3 := by
  classical
  have hSsub : S ⊆ W := by rw [hSdef]; exact Finset.inter_subset_right
  have hmemS : ∀ v ∈ W, v ∈ S ↔ G.Adj c v := by
    intro v hv
    rw [hSdef]
    simp only [Finset.mem_inter, G.mem_neighborFinset]
    exact ⟨fun h => h.1, fun h => ⟨h, hv⟩⟩
  have hSadj : ∀ s ∈ S, G.Adj c s := fun s hs => (hmemS s (hSsub hs)).mp hs
  set H : Finset V := W \ S with hHdef
  have hHsub : H ⊆ W := Finset.sdiff_subset
  have hHcard : H.card = 4 := by
    have h := Finset.card_sdiff_of_subset hSsub
    rw [hHdef, h, hW7, hS3]
  have hSne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h; rw [h] at hS3; simp at hS3
  have hHne : H.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h; rw [h] at hHcard; simp at hHcard
  have hHdeg : ∀ v ∈ H, 3 ≤ wdeg G W v := by
    intro v hv
    obtain ⟨hvW, hvS⟩ := Finset.mem_sdiff.mp hv
    exact hdeg3 v hvW (fun h => hvS ((hmemS v hvW).mpr ((G.mem_neighborFinset c v).mp h)))
  have hWsplit : W = H ∪ S := by rw [hHdef]; exact (Finset.sdiff_union_of_subset hSsub).symm
  have hHdisj : Disjoint H S :=
    Finset.disjoint_left.mpr fun x hxH hxS => (Finset.mem_sdiff.mp hxH).2 hxS
  have hwsplit : ∀ v, wdeg G W v = wdeg G H v + wdeg G S v := by
    intro v; rw [hWsplit]; exact wdeg_split hHdisj v
  have hk_sum : ∑ v ∈ H, wdeg G S v = ∑ s ∈ S, wdeg G H s := by
    simp only [wdeg]
    exact sum_inter_eq_sum_inter G H S
  by_cases hcase : ∃ s ∈ S, 2 ≤ wdeg G H s
  · obtain ⟨s, hsS, hs2⟩ := hcase
    have hUeq : Ucov G W S ({s} : Finset V) = H \ ({s} ∪ (G.neighborFinset s ∩ H)) := by
      ext w
      rw [mem_Ucov]
      constructor
      · rintro ⟨hwW, hwT, hwS, hno⟩
        have hwH : w ∈ H := Finset.mem_sdiff.mpr ⟨hwW, hwS⟩
        refine Finset.mem_sdiff.mpr ⟨hwH, ?_⟩
        intro hmem
        rcases Finset.mem_union.mp hmem with hws | hwN
        · exact hwT hws
        · exact hno s (Finset.mem_singleton_self s) ((G.mem_neighborFinset s w).mp (Finset.mem_inter.mp hwN).1)
      · intro hw
        obtain ⟨hwHmem, hnot⟩ := Finset.mem_sdiff.mp hw
        obtain ⟨hwW, hwS⟩ := Finset.mem_sdiff.mp hwHmem
        refine ⟨hwW, ?_, hwS, ?_⟩
        · intro hmem; exact hnot (Finset.mem_union_left _ hmem)
        · intro t ht hadj
          rw [Finset.mem_singleton.mp ht] at hadj
          refine hnot (Finset.mem_union_right _ ?_)
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s w).mpr hadj, hwHmem⟩
    have hUcard : (Ucov G W S ({s} : Finset V)).card ≤ 2 := by
      have hXH : (({s} ∪ (G.neighborFinset s ∩ H)) ∩ H) = G.neighborFinset s ∩ H := by
        ext w
        rw [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨h | h, hwH⟩
          · exfalso
            exact (Finset.mem_sdiff.mp hwH).2 (h ▸ hsS)
          · exact h
        · intro h
          exact ⟨Or.inr h, (Finset.mem_inter.mp h).2⟩
      rw [hUeq]
      rw [Finset.card_sdiff (t := H) (s := ({s} ∪ (G.neighborFinset s ∩ H))), hXH, hHcard]
      have hs2' : 2 ≤ (G.neighborFinset s ∩ H).card := hs2
      omega
    refine ⟨{s}, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; rw [Finset.mem_singleton.mp hx]; exact hSsub hsS
    · rw [Finset.card_singleton]; norm_num
    · exact Finset.singleton_nonempty s
    · exact isConnectedSet_insert_of_adj G (isConnectedSet_singleton G s)
        (Finset.mem_singleton_self s) (hSadj s hsS)
    · rw [Finset.card_singleton]; omega
  · have hcase2 : ∀ s ∈ S, wdeg G H s ≤ 1 := by
      intro s hs
      by_contra h
      exact hcase ⟨s, hs, by omega⟩
    have hsumSH : ∑ s ∈ S, wdeg G H s ≤ 3 := by
      calc ∑ s ∈ S, wdeg G H s ≤ ∑ _s ∈ S, 1 := Finset.sum_le_sum hcase2
        _ = 3 := by rw [Finset.sum_const, hS3]; norm_num
    have hk_le : ∑ v ∈ H, wdeg G S v ≤ 3 := by
      rw [hk_sum]; exact hsumSH
    obtain ⟨s0, hs0S⟩ := hSne
    obtain ⟨x0, hx0H⟩ := hHne
    obtain ⟨s, hsS, x, hxWS, hsx⟩ : ∃ s ∈ S, ∃ x ∈ W \ S, G.Adj s x := by
      obtain ⟨p, hp⟩ := hWconn.2 s0 (hSsub hs0S) x0 (hHsub hx0H)
      exact walk_cross p hp hs0S
        (Finset.mem_sdiff.mpr ⟨hHsub hx0H, (Finset.mem_sdiff.mp hx0H).2⟩)
    have hxH : x ∈ H := hxWS
    have hxdeg : 2 ≤ wdeg G H x := by
      by_contra hx1
      have hxle : wdeg G H x ≤ 1 := by omega
      have her_card : (H.erase x).card = 3 := by
        rw [Finset.card_erase_of_mem hxH, hHcard]
      have hNeq : G.neighborFinset x ∩ (H.erase x) = G.neighborFinset x ∩ H := by
        ext z
        rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun he => ?_, h2⟩
          exact G.loopless.irrefl x ((G.mem_neighborFinset x x).mp (he ▸ h1))
      have hBcard : ((H.erase x) \ G.neighborFinset x).card = 3 - wdeg G H x := by
        rw [Finset.card_sdiff (t := (H.erase x)) (s := G.neighborFinset x), hNeq, her_card]
        rfl
      have hBgt : 1 < ((H.erase x) \ G.neighborFinset x).card := by omega
      obtain ⟨y, hyB, z, hzB, hyz⟩ := Finset.one_lt_card.mp hBgt
      have hyf : y ∈ H ∧ y ≠ x ∧ ¬ G.Adj x y := by
        obtain ⟨hyE, hyN⟩ := Finset.mem_sdiff.mp hyB
        obtain ⟨hyx, hyH⟩ := Finset.mem_erase.mp hyE
        exact ⟨hyH, hyx, fun hadj => hyN ((G.mem_neighborFinset x y).mpr hadj)⟩
      have hzf : z ∈ H ∧ z ≠ x ∧ ¬ G.Adj x z := by
        obtain ⟨hzE, hzN⟩ := Finset.mem_sdiff.mp hzB
        obtain ⟨hzx, hzH⟩ := Finset.mem_erase.mp hzE
        exact ⟨hzH, hzx, fun hadj => hzN ((G.mem_neighborFinset x z).mpr hadj)⟩
      have hk_ge1 : ∀ w ∈ H, w ≠ x → ¬ G.Adj x w → 1 ≤ wdeg G S w := by
        intro w hwH hwne hno
        have hwdeg : wdeg G H w ≤ 2 := by
          have hsub : G.neighborFinset w ∩ H ⊆ (H.erase w).erase x := by
            intro v hv
            obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
            have hvA : G.Adj w v := (G.mem_neighborFinset w v).mp hv1
            refine Finset.mem_erase.mpr ⟨fun he => hno ((he ▸ hvA : G.Adj w x).symm), ?_⟩
            exact Finset.mem_erase.mpr ⟨fun he => G.loopless.irrefl w (he ▸ hvA), hv2⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwne.symm, hxH⟩),
            Finset.card_erase_of_mem hwH, hHcard] at hle
          simp only [wdeg]
          omega
        have h3 : 3 ≤ wdeg G W w := hHdeg w hwH
        have hsp : wdeg G W w = wdeg G H w + wdeg G S w := hwsplit w
        simp only [wdeg] at h3 hsp hwdeg ⊢
        omega
      have hky : 1 ≤ wdeg G S y := hk_ge1 y hyf.1 hyf.2.1 hyf.2.2
      have hkz : 1 ≤ wdeg G S z := hk_ge1 z hzf.1 hzf.2.1 hzf.2.2
      have hkx : 2 ≤ wdeg G S x := by
        have h3 := hHdeg x hxH
        have hsp := hwsplit x
        omega
      have hxyz_sub : ({x, y, z} : Finset V) ⊆ H := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact hxH
        · exact hyf.1
        · exact hzf.1
      have hsum_le : ∑ w ∈ ({x, y, z} : Finset V), wdeg G S w ≤ ∑ w ∈ H, wdeg G S w :=
        Finset.sum_le_sum_of_subset_of_nonneg hxyz_sub (fun _ _ _ => Nat.zero_le _)
      have hsum_xyz : ∑ w ∈ ({x, y, z} : Finset V), wdeg G S w
          = wdeg G S x + wdeg G S y + wdeg G S z := by
        have hx1 : x ∉ ({y, z} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h)
          · exact hyf.2.1 h.symm
          · exact hzf.2.1 h.symm
        have hy1 : y ∉ ({z} : Finset V) := by
          simp only [Finset.mem_singleton]
          intro h; exact hyz h
        rw [Finset.sum_insert hx1, Finset.sum_insert hy1, Finset.sum_singleton]
        omega
      omega
    have hxne_s : x ≠ s := fun h => (Finset.mem_sdiff.mp hxWS).2 (h ▸ hsS)
    have hUsub : Ucov G W S ({s, x} : Finset V) ⊆ H \ ({x} ∪ (G.neighborFinset x ∩ H)) := by
      intro w hw
      rw [mem_Ucov] at hw
      obtain ⟨hwW, hwT, hwS, hno⟩ := hw
      have hwH : w ∈ H := Finset.mem_sdiff.mpr ⟨hwW, hwS⟩
      have hwne : w ≠ x := by
        intro he; exact hwT (by rw [he]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self x))
      have hno' : ¬ G.Adj x w :=
        hno x (Finset.mem_insert_of_mem (Finset.mem_singleton_self x))
      refine Finset.mem_sdiff.mpr ⟨hwH, ?_⟩
      intro hmem
      rcases Finset.mem_union.mp hmem with hxw | hxN
      · exact hwne (Finset.mem_singleton.mp hxw)
      · exact hno' ((G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hxN).1)
    have hUcard : (Ucov G W S ({s, x} : Finset V)).card ≤ 1 := by
      have h1 := Finset.card_le_card hUsub
      have hXH : (({x} ∪ (G.neighborFinset x ∩ H)) ∩ H) = {x} ∪ (G.neighborFinset x ∩ H) := by
        ext w
        rw [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨h, _⟩; exact h
        · intro h
          refine ⟨h, ?_⟩
          rcases h with h | h
          · exact h ▸ hxH
          · exact (Finset.mem_inter.mp h).2
      rw [Finset.card_sdiff (t := H) (s := ({x} ∪ (G.neighborFinset x ∩ H))), hXH, hHcard] at h1
      have h4 : ({x} ∪ (G.neighborFinset x ∩ H)).card = 1 + wdeg G H x :=
        card_union_singleton_inter (G := G) (A := H) (x := x)
      have hxdeg' : 2 ≤ (G.neighborFinset x ∩ H).card := hxdeg
      simp only [wdeg] at h4
      simp only [wdeg] at hxdeg
      omega
    have hconn : IsConnectedSet G (insert c ({s, x} : Finset V)) := by
      have hstep1 : IsConnectedSet G (insert c ({s} : Finset V)) :=
        isConnectedSet_insert_of_adj G (isConnectedSet_singleton G s)
          (Finset.mem_singleton_self s) (hSadj s hsS)
      have hs_in : s ∈ insert c ({s} : Finset V) :=
        Finset.mem_insert_of_mem (Finset.mem_singleton_self s)
      have hstep2 : IsConnectedSet G (insert x (insert c ({s} : Finset V))) :=
        isConnectedSet_insert_of_adj G hstep1 hs_in hsx.symm
      have heq : insert x (insert c ({s} : Finset V)) = insert c ({s, x} : Finset V) := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [← heq]; exact hstep2
    refine ⟨{s, x}, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hSsub hsS
      · exact hHsub hxH
    · rw [Finset.card_pair (Ne.symm hxne_s)]; norm_num
    · refine ⟨s, by simp⟩
    · exact hconn
    · rw [Finset.card_pair (Ne.symm hxne_s)]; omega

private def pairsOn (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : ℕ :=
  (A.offDiag.filter (fun p : V × V => G.Adj p.1 p.2)).card

private lemma sum_wdeg_eq_pairsOn (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    ∑ v ∈ A, wdeg G A v = pairsOn G A := by
  have h1 : ∀ v ∈ A, wdeg G A v = ∑ w ∈ A, (if G.Adj v w then 1 else 0) := by
    intro v _
    dsimp only [wdeg]
    rw [← Finset.card_filter]
    refine congrArg Finset.card (Finset.ext fun w => ?_)
    simp only [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset]
    tauto
  calc ∑ v ∈ A, wdeg G A v
      = ∑ v ∈ A, ∑ w ∈ A, (if G.Adj v w then (1 : ℕ) else 0) := Finset.sum_congr rfl h1
    _ = ∑ p ∈ A ×ˢ A, (if G.Adj p.1 p.2 then (1 : ℕ) else 0) := by rw [Finset.sum_product]
    _ = ((A ×ˢ A).filter (fun p : V × V => G.Adj p.1 p.2)).card := by
          rw [Finset.card_filter]
    _ = pairsOn G A := by
          dsimp only [pairsOn]
          congr 1
          ext p
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
          constructor
          · rintro ⟨⟨h1, h2⟩, hadj⟩
            exact ⟨⟨h1, h2, fun he => G.loopless.irrefl p.1 (he ▸ hadj)⟩, hadj⟩
          · rintro ⟨⟨h1, h2, _⟩, hadj⟩
            exact ⟨⟨h1, h2⟩, hadj⟩

private lemma exists_wdeg_gt {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {d : ℕ}
    (h : A.card * d < ∑ v ∈ A, wdeg G A v) : ∃ v ∈ A, d < wdeg G A v := by
  by_contra hno
  push Not at hno
  have hle : ∑ v ∈ A, wdeg G A v ≤ A.card * d := by
    calc ∑ v ∈ A, wdeg G A v ≤ ∑ _v ∈ A, d := Finset.sum_le_sum hno
      _ = A.card * d := by rw [Finset.sum_const, smul_eq_mul]
  omega

private lemma card_offDiag_eq (A : Finset V) : A.offDiag.card = A.card * (A.card - 1) := by
  have hdef : A.offDiag = (A ×ˢ A).filter (fun p : V × V => p.1 ≠ p.2) := by
    ext p; simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_product]; tauto
  rw [hdef, Finset.card_filter, Finset.sum_product]
  have hinner : ∀ x ∈ A, (∑ y ∈ A, (if x ≠ y then (1:ℕ) else 0)) = A.card - 1 := by
    intro x hx
    have h1 : (∑ y ∈ A, (if x ≠ y then (1:ℕ) else 0)) = (A.filter (fun y => x ≠ y)).card :=
      (Finset.card_filter (fun y => x ≠ y) A).symm
    rw [h1]
    have h2 : A.filter (fun y => x ≠ y) = A.erase x := by
      ext y; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    rw [h2, Finset.card_erase_of_mem hx]
  calc ∑ x ∈ A, (∑ y ∈ A, (if x ≠ y then (1:ℕ) else 0))
      = ∑ x ∈ A, (A.card - 1) := Finset.sum_congr rfl hinner
    _ = A.card * (A.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

private lemma Ucov_le_of_cover {G : SimpleGraph V} [DecidableRel G.Adj] {W S : Finset V}
    (H : Finset V) (hHdef : H = W \ S) (T X : Finset V) (hX : X ⊆ H)
    (hcov : ∀ w ∈ H, w ∉ X → w ∈ T ∨ (∃ t ∈ T, G.Adj t w)) :
    (Ucov G W S T).card ≤ X.card := by
  have hsub : Ucov G W S T ⊆ X := by
    intro w hw
    rw [mem_Ucov] at hw
    obtain ⟨hwW, hwT, hwS, hno⟩ := hw
    have hwH : w ∈ H := by rw [hHdef]; exact Finset.mem_sdiff.mpr ⟨hwW, hwS⟩
    by_contra hwX
    rcases hcov w hwH hwX with h | ⟨t, ht, hadj⟩
    · exact hwT h
    · exact hno t ht hadj
  exact Finset.card_le_card hsub

private lemma two_dvd_pairsOn {G : SimpleGraph V} [DecidableRel G.Adj] (A : Finset V) :
    2 ∣ pairsOn G A := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [pairsOn]
  | insert a s ha ih =>
    have hsplit : pairsOn G (insert a s) = pairsOn G s + 2 * (G.neighborFinset a ∩ s).card := by
      rw [← sum_wdeg_eq_pairsOn, Finset.sum_insert ha]
      have h1 : wdeg G (insert a s) a = (G.neighborFinset a ∩ s).card := by
        rw [wdeg]
        congr 1
        ext y
        constructor
        · intro hy
          obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
          rcases Finset.mem_insert.mp hy2 with hy3 | hy4
          · exact absurd ((G.mem_neighborFinset a a).mp (hy3 ▸ hy1)) (G.loopless.irrefl a)
          · exact Finset.mem_inter.mpr ⟨hy1, hy4⟩
        · intro hy
          obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
          exact Finset.mem_inter.mpr ⟨hy1, Finset.mem_insert_of_mem hy2⟩
      have hsing : ∀ x, wdeg G ({a} : Finset V) x = if G.Adj x a then 1 else 0 := by
        intro x
        by_cases h : G.Adj x a
        · rw [if_pos h, wdeg]
          have heq : G.neighborFinset x ∩ ({a} : Finset V) = {a} := by
            ext y
            constructor
            · intro hy; exact (Finset.mem_inter.mp hy).2
            · intro hy
              rw [Finset.mem_singleton] at hy
              rw [hy]
              exact Finset.mem_inter.mpr
                ⟨(G.mem_neighborFinset x a).mpr h, Finset.mem_singleton_self a⟩
          rw [heq, Finset.card_singleton]
        · rw [if_neg h, wdeg]
          have heq : G.neighborFinset x ∩ ({a} : Finset V) = ∅ := by
            by_contra hne
            obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hne
            obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
            rw [Finset.mem_singleton] at hy2
            exact h ((G.mem_neighborFinset x a).mp (hy2 ▸ hy1))
          rw [heq, Finset.card_empty]
      have h2 : ∀ x ∈ s, wdeg G (insert a s) x = wdeg G s x + (if G.Adj x a then 1 else 0) := by
        intro x hx
        have hins : insert a s = s ∪ {a} := by rw [Finset.insert_eq, Finset.union_comm]
        have hdisj : Disjoint s ({a} : Finset V) := Finset.disjoint_singleton_right.mpr ha
        rw [hins, wdeg_split hdisj x, hsing x]
      rw [h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib]
      have h3 : ∑ x ∈ s, (if G.Adj x a then (1:ℕ) else 0) = (G.neighborFinset a ∩ s).card := by
        rw [← Finset.card_filter]
        congr 1
        ext x
        rw [Finset.mem_filter, Finset.mem_inter]
        constructor
        · rintro ⟨hx, hadj⟩; exact ⟨(G.mem_neighborFinset a x).mpr hadj.symm, hx⟩
        · rintro ⟨hx, hxs⟩; exact ⟨hxs, ((G.mem_neighborFinset a x).mp hx).symm⟩
      rw [h3, sum_wdeg_eq_pairsOn G s]
      omega
    rw [hsplit]
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + (G.neighborFinset a ∩ s).card, by omega⟩

private lemma struct_R4 {G : SimpleGraph V} [DecidableRel G.Adj] {R : Finset V}
    (hR : R.card = 4) (hpairs : pairsOn G R = 10) :
    ∃ u1 ∈ R, ∃ u2 ∈ R, u1 ≠ u2 ∧ ¬ G.Adj u1 u2 ∧
      ∀ x ∈ R, ∀ y ∈ R, x ≠ y → ¬ G.Adj x y → (x = u1 ∧ y = u2) ∨ (x = u2 ∧ y = u1) := by
  classical
  have hdx : ∀ x ∈ R, ((R.erase x) \ G.neighborFinset x).card = 3 - wdeg G R x := by
    intro x hx
    have h1 : ((R.erase x) \ G.neighborFinset x).card
        = (R.erase x).card - (G.neighborFinset x ∩ (R.erase x)).card :=
      Finset.card_sdiff (t := (R.erase x)) (s := G.neighborFinset x)
    have h2 : (R.erase x).card = 3 := by rw [Finset.card_erase_of_mem hx, hR]
    have h3 : G.neighborFinset x ∩ (R.erase x) = G.neighborFinset x ∩ R := by
      ext z
      rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun he => ?_, h2⟩
        exact G.loopless.irrefl x ((G.mem_neighborFinset x x).mp (he ▸ h1))
    rw [h1, h2, h3]; rfl
  have hsum_d : ∑ x ∈ R, ((R.erase x) \ G.neighborFinset x).card = 2 := by
    have hsum1 : ∑ x ∈ R, ((R.erase x) \ G.neighborFinset x).card
        = ∑ x ∈ R, (3 - wdeg G R x) := Finset.sum_congr rfl hdx
    have hle : ∀ x ∈ R, wdeg G R x ≤ 3 := by
      intro x hx
      have h := wdeg_le_pred (G := G) (A := R) hx
      rw [hR] at h; exact h
    have hsum2 : ∑ x ∈ R, (3 - wdeg G R x) + ∑ x ∈ R, wdeg G R x = ∑ x ∈ R, (3:ℕ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      have h := hle x hx
      omega
    have hsum3 : ∑ x ∈ R, (3:ℕ) = 12 := by rw [Finset.sum_const, hR]; norm_num
    rw [sum_wdeg_eq_pairsOn, hpairs] at hsum2
    rw [hsum1]
    omega
  have hle1 : ∀ x ∈ R, ((R.erase x) \ G.neighborFinset x).card ≤ 1 := by
    intro x hx
    by_contra hgt
    have h2 : 2 ≤ ((R.erase x) \ G.neighborFinset x).card := by omega
    obtain ⟨y, hy, z, hz, hyz⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < ((R.erase x) \ G.neighborFinset x).card)
    have hyf : y ∈ R ∧ y ≠ x ∧ ¬ G.Adj x y := by
      obtain ⟨hyE, hyN⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨hyx, hyR⟩ := Finset.mem_erase.mp hyE
      exact ⟨hyR, hyx, fun hadj => hyN ((G.mem_neighborFinset x y).mpr hadj)⟩
    have hzf : z ∈ R ∧ z ≠ x ∧ ¬ G.Adj x z := by
      obtain ⟨hzE, hzN⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨hzx, hzR⟩ := Finset.mem_erase.mp hzE
      exact ⟨hzR, hzx, fun hadj => hzN ((G.mem_neighborFinset x z).mpr hadj)⟩
    have hdy : 1 ≤ ((R.erase y) \ G.neighborFinset y).card := by
      have hmem : x ∈ (R.erase y) \ G.neighborFinset y := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hyf.2.1.symm, hx⟩, ?_⟩
        intro h
        exact hyf.2.2 ((G.mem_neighborFinset y x).mp h).symm
      exact Finset.card_pos.mpr ⟨x, hmem⟩
    have hdz : 1 ≤ ((R.erase z) \ G.neighborFinset z).card := by
      have hmem : x ∈ (R.erase z) \ G.neighborFinset z := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzf.2.1.symm, hx⟩, ?_⟩
        intro h
        exact hzf.2.2 ((G.mem_neighborFinset z x).mp h).symm
      exact Finset.card_pos.mpr ⟨x, hmem⟩
    have hsub : ({x, y, z} : Finset V) ⊆ R := by
      intro w hw
      rw [Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · exact hx
      rw [Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · exact hyf.1
      · rw [Finset.mem_singleton.mp hw]; exact hzf.1
    have hsum_le : ∑ w ∈ ({x, y, z} : Finset V), ((R.erase w) \ G.neighborFinset w).card
        ≤ ∑ w ∈ R, ((R.erase w) \ G.neighborFinset w).card :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    have hxyz : ∑ w ∈ ({x, y, z} : Finset V), ((R.erase w) \ G.neighborFinset w).card
        = ((R.erase x) \ G.neighborFinset x).card + ((R.erase y) \ G.neighborFinset y).card
          + ((R.erase z) \ G.neighborFinset z).card := by
      have hx1 : x ∉ ({y, z} : Finset V) := by
        rw [Finset.mem_insert]
        rintro (h | h)
        · exact hyf.2.1 h.symm
        · rw [Finset.mem_singleton] at h; exact hzf.2.1 h.symm
      have hy1 : y ∉ ({z} : Finset V) := by
        rw [Finset.mem_singleton]; intro h; exact hyz h
      rw [Finset.sum_insert hx1, Finset.sum_insert hy1, Finset.sum_singleton]
      omega
    omega
  have hex : ∃ x ∈ R, 1 ≤ ((R.erase x) \ G.neighborFinset x).card := by
    by_contra h
    push Not at h
    have h0 : ∑ x ∈ R, ((R.erase x) \ G.neighborFinset x).card = 0 :=
      Finset.sum_eq_zero (fun x hx => by have := h x hx; omega)
    omega
  obtain ⟨u1, hu1R, hu1d⟩ := hex
  have hu1d1 : ((R.erase u1) \ G.neighborFinset u1).card = 1 := by
    have := hle1 u1 hu1R; omega
  obtain ⟨u2, hu2eq⟩ := Finset.card_eq_one.mp hu1d1
  have hu2mem : u2 ∈ (R.erase u1) \ G.neighborFinset u1 := by
    rw [hu2eq]; exact Finset.mem_singleton_self u2
  have hu2R : u2 ∈ R := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hu2mem).1).2
  have hu2ne : u2 ≠ u1 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hu2mem).1).1
  have hu2nadj : ¬ G.Adj u1 u2 := by
    intro h
    exact (Finset.mem_sdiff.mp hu2mem).2 ((G.mem_neighborFinset u1 u2).mpr h)
  have hu2d : 1 ≤ ((R.erase u2) \ G.neighborFinset u2).card := by
    have hmem : u1 ∈ (R.erase u2) \ G.neighborFinset u2 := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hu2ne.symm, hu1R⟩, ?_⟩
      intro h
      exact hu2nadj ((G.mem_neighborFinset u2 u1).mp h).symm
    exact Finset.card_pos.mpr ⟨u1, hmem⟩
  have hu2eq2 : (R.erase u2) \ G.neighborFinset u2 = {u1} := by
    have h1 := hle1 u2 hu2R
    have h2 : ((R.erase u2) \ G.neighborFinset u2).card = 1 := by omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h2
    have hmem : u1 ∈ (R.erase u2) \ G.neighborFinset u2 := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hu2ne.symm, hu1R⟩, ?_⟩
      intro h
      exact hu2nadj ((G.mem_neighborFinset u2 u1).mp h).symm
    rw [hv] at hmem
    rw [Finset.mem_singleton] at hmem
    rw [hv, hmem]
  have hrest0 : ∑ x ∈ R, ((R.erase x) \ G.neighborFinset x).card
      = ((R.erase u1) \ G.neighborFinset u1).card + ((R.erase u2) \ G.neighborFinset u2).card
        + ∑ x ∈ (R.erase u1).erase u2, ((R.erase x) \ G.neighborFinset x).card := by
    have h1 := Finset.add_sum_erase R (fun x => ((R.erase x) \ G.neighborFinset x).card) hu1R
    have hu2E : u2 ∈ R.erase u1 := Finset.mem_erase.mpr ⟨hu2ne, hu2R⟩
    have h2 := Finset.add_sum_erase (R.erase u1)
      (fun x => ((R.erase x) \ G.neighborFinset x).card) hu2E
    rw [← h1, ← h2]
    omega
  have hsum_rest : ∑ x ∈ (R.erase u1).erase u2, ((R.erase x) \ G.neighborFinset x).card = 0 := by
    rw [hu1d1, hu2eq2, Finset.card_singleton] at hrest0
    omega
  have hdx0 : ∀ x ∈ R, x ≠ u1 → x ≠ u2 → ((R.erase x) \ G.neighborFinset x).card = 0 := by
    intro x hx hxu1 hxu2
    have hxE : x ∈ (R.erase u1).erase u2 :=
      Finset.mem_erase.mpr ⟨hxu2, Finset.mem_erase.mpr ⟨hxu1, hx⟩⟩
    exact (Finset.sum_eq_zero_iff.mp hsum_rest) x hxE
  refine ⟨u1, hu1R, u2, hu2R, hu2ne.symm, hu2nadj, ?_⟩
  intro x hx y hy hxy hno
  by_cases hxu1 : x = u1
  · left
    refine ⟨hxu1, ?_⟩
    have hmem : y ∈ (R.erase u1) \ G.neighborFinset u1 := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨?_, hy⟩, ?_⟩
      · intro h; exact hxy (hxu1.trans h.symm)
      · intro h; exact hno (hxu1 ▸ (G.mem_neighborFinset u1 y).mp h)
    rw [hu2eq] at hmem
    exact Finset.mem_singleton.mp hmem
  · by_cases hxu2 : x = u2
    · right
      refine ⟨hxu2, ?_⟩
      have hmem : y ∈ (R.erase u2) \ G.neighborFinset u2 := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨?_, hy⟩, ?_⟩
        · intro h; exact hxy (hxu2.trans h.symm)
        · intro h; exact hno (hxu2 ▸ (G.mem_neighborFinset u2 y).mp h)
      rw [hu2eq2] at hmem
      exact Finset.mem_singleton.mp hmem
    · exfalso
      have h0 := hdx0 x hx hxu1 hxu2
      have hmem : y ∈ (R.erase x) \ G.neighborFinset x := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxy.symm, hy⟩, ?_⟩
        intro h; exact hno ((G.mem_neighborFinset x y).mp h)
      have hpos := Finset.card_pos.mpr ⟨y, hmem⟩
      omega

set_option maxHeartbeats 2000000 in
private lemma exists_gt_of_sum {A : Finset V} {f : V → ℕ} {d : ℕ}
    (h : A.card * d < ∑ v ∈ A, f v) : ∃ v ∈ A, d < f v := by
  by_contra hno
  push Not at hno
  have hle : ∑ v ∈ A, f v ≤ A.card * d := by
    calc ∑ v ∈ A, f v ≤ ∑ _v ∈ A, d := Finset.sum_le_sum hno
      _ = A.card * d := by rw [Finset.sum_const, smul_eq_mul]
  omega

set_option maxHeartbeats 2000000 in
private lemma T_lemma_S2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (hW7 : W.card = 7) (hWconn : IsConnectedSet G W)
    (c : V) (hcW : c ∉ W)
    (S : Finset V) (hSdef : S = G.neighborFinset c ∩ W) (hS2 : S.card = 2)
    (hdeg3 : ∀ v ∈ W, v ∉ G.neighborFinset c → 3 ≤ wdeg G W v)
    (s1 s2 : V) (hs1 : s1 ∈ S) (hs2 : s2 ∈ S) (hs12 : s1 ≠ s2)
    (hd1 : wdeg G W s1 = 2) (hd2 : wdeg G W s2 = 2) :
    ∃ T : Finset V, T ⊆ W ∧ T.card ≤ 3 ∧ T.Nonempty ∧ IsConnectedSet G (insert c T) ∧
      T.card + (Ucov G W S T).card ≤ 3 := by
  classical
  have hSsub : S ⊆ W := by rw [hSdef]; exact Finset.inter_subset_right
  have hmemS : ∀ v ∈ W, v ∈ S ↔ G.Adj c v := by
    intro v hv
    rw [hSdef]
    simp only [Finset.mem_inter, G.mem_neighborFinset]
    exact ⟨fun h => h.1, fun h => ⟨h, hv⟩⟩
  have hSadj : ∀ s ∈ S, G.Adj c s := fun s hs => (hmemS s (hSsub hs)).mp hs
  have hS_eq : S = {s1, s2} := by
    have hsub : ({s1, s2} : Finset V) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hs1
      · exact hs2
    have hc2 : ({s1, s2} : Finset V).card = 2 := Finset.card_pair hs12
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hS2, hc2])).symm
  set H : Finset V := W \ S with hHdef
  have hHsub : H ⊆ W := Finset.sdiff_subset
  have hHcard : H.card = 5 := by
    have h := Finset.card_sdiff_of_subset hSsub
    rw [hHdef, h, hW7, hS2]
  have hHdeg : ∀ v ∈ H, 3 ≤ wdeg G W v := by
    intro v hv
    obtain ⟨hvW, hvS⟩ := Finset.mem_sdiff.mp hv
    exact hdeg3 v hvW (fun h => hvS ((hmemS v hvW).mpr ((G.mem_neighborFinset c v).mp h)))
  have hWsplit : W = H ∪ S := by rw [hHdef]; exact (Finset.sdiff_union_of_subset hSsub).symm
  have hHdisj : Disjoint H S :=
    Finset.disjoint_left.mpr fun x hxH hxS => (Finset.mem_sdiff.mp hxH).2 hxS
  have hwsplit : ∀ v, wdeg G W v = wdeg G H v + wdeg G S v := by
    intro v; rw [hWsplit]; exact wdeg_split hHdisj v
  have hk_sum : ∑ v ∈ H, wdeg G S v = ∑ s ∈ S, wdeg G H s := by
    simp only [wdeg]
    exact sum_inter_eq_sum_inter G H S
  have hSle : ∀ v, wdeg G S v ≤ 2 := by
    intro v
    have h := Finset.card_le_card
      (Finset.inter_subset_right (s₁ := G.neighborFinset v) (s₂ := S))
    rw [hS2] at h; exact h
  have hHdeg1 : ∀ v ∈ H, 1 ≤ wdeg G H v := by
    intro v hv
    have h3 := hHdeg v hv
    have hsp := hwsplit v
    have hle := hSle v
    omega
  -- pair builder: `T = {s, x}` with `s ∈ S`, `x ∈ H`, `s ~ x`, `Ucov ≤ 1`
  have mk_pair : ∀ (s x : V), s ∈ S → x ∈ H → G.Adj s x →
      (Ucov G W S ({s, x} : Finset V)).card ≤ 1 →
      ∃ T : Finset V, T ⊆ W ∧ T.card ≤ 3 ∧ T.Nonempty ∧ IsConnectedSet G (insert c T) ∧
        T.card + (Ucov G W S T).card ≤ 3 := by
    intro s x hs hx hadj hU
    have hsx : s ≠ x := fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ hs)
    have hconn : IsConnectedSet G (insert c ({s, x} : Finset V)) := by
      have hstep1 : IsConnectedSet G (insert c ({s} : Finset V)) :=
        isConnectedSet_insert_of_adj G (isConnectedSet_singleton G s)
          (Finset.mem_singleton_self s) (hSadj s hs)
      have hsin : s ∈ insert c ({s} : Finset V) :=
        Finset.mem_insert_of_mem (Finset.mem_singleton_self s)
      have hstep2 : IsConnectedSet G (insert x (insert c ({s} : Finset V))) :=
        isConnectedSet_insert_of_adj G hstep1 hsin hadj.symm
      have heq : insert x (insert c ({s} : Finset V)) = insert c ({s, x} : Finset V) := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [← heq]; exact hstep2
    refine ⟨{s, x}, ?_, ?_, ?_, hconn, ?_⟩
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hSsub hs
      · exact hHsub hx
    · rw [Finset.card_pair hsx]; norm_num
    · exact ⟨s, by simp⟩
    · rw [Finset.card_pair hsx]; omega
  -- helper: if `wdeg G H x ≥ 3` then `Ucov({s,x}) ≤ 1`
  have pair_le1_wd3 : ∀ (s x : V), s ∈ S → x ∈ H → G.Adj s x → 3 ≤ wdeg G H x →
      (Ucov G W S ({s, x} : Finset V)).card ≤ 1 := by
    intro s x hs hx hadj hd
    have hcov : ∀ w ∈ H, w ∉ (H \ ({x} ∪ (G.neighborFinset x ∩ H))) →
        w ∈ ({s, x} : Finset V) ∨ (∃ t ∈ ({s, x} : Finset V), G.Adj t w) := by
      intro w hwH hwX
      have hwY : w ∈ ({x} ∪ (G.neighborFinset x ∩ H)) := by
        by_contra h
        exact hwX (Finset.mem_sdiff.mpr ⟨hwH, h⟩)
      rcases Finset.mem_union.mp hwY with hxw | hxN
      · left
        rw [Finset.mem_singleton.mp hxw]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
      · right
        exact ⟨x, Finset.mem_insert_of_mem (Finset.mem_singleton_self x),
          (G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hxN).1⟩
    have hle := Ucov_le_of_cover (G := G) H hHdef ({s, x} : Finset V)
      (H \ ({x} ∪ (G.neighborFinset x ∩ H))) Finset.sdiff_subset hcov
    have hXsub : ({x} ∪ (G.neighborFinset x ∩ H)) ⊆ H := by
      intro w hw
      rcases Finset.mem_union.mp hw with h | h
      · rw [Finset.mem_singleton.mp h]; exact hx
      · exact (Finset.mem_inter.mp h).2
    rw [Finset.card_sdiff_of_subset hXsub, hHcard] at hle
    have hc := card_union_singleton_inter (G := G) (A := H) (x := x)
    have hd' : 3 ≤ wdeg G H x := hd
    omega
  by_cases h12 : G.Adj s1 s2
  · -- ===== case δ = 1 =====
    have hdegS1 : wdeg G S s1 = 1 := by
      have hsub : G.neighborFinset s1 ∩ S = {s2} := by
        ext x
        rw [Finset.mem_inter, Finset.mem_singleton, hS_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hxN, hxs | hxs⟩
          · rw [hxs] at hxN
            exact absurd ((G.mem_neighborFinset s1 s1).mp hxN) (G.loopless.irrefl s1)
          · exact hxs
        · rintro hx
          rw [hx]
          exact ⟨(G.mem_neighborFinset s1 s2).mpr h12, Or.inr rfl⟩
      simp only [wdeg, hsub, Finset.card_singleton]
    have hdegS2 : wdeg G S s2 = 1 := by
      have hsub : G.neighborFinset s2 ∩ S = {s1} := by
        ext x
        rw [Finset.mem_inter, Finset.mem_singleton, hS_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hxN, hxs | hxs⟩
          · exact hxs
          · rw [hxs] at hxN
            exact absurd ((G.mem_neighborFinset s2 s2).mp hxN) (G.loopless.irrefl s2)
        · rintro hx
          rw [hx]
          exact ⟨(G.mem_neighborFinset s2 s1).mpr h12.symm, Or.inl rfl⟩
      simp only [wdeg, hsub, Finset.card_singleton]
    have hHd1 : wdeg G H s1 = 1 := by have hsp := hwsplit s1; omega
    have hHd2 : wdeg G H s2 = 1 := by have hsp := hwsplit s2; omega
    obtain ⟨p, hp_eq⟩ : ∃ p, G.neighborFinset s1 ∩ H = {p} :=
      Finset.card_eq_one.mp (show (G.neighborFinset s1 ∩ H).card = 1 from hHd1)
    obtain ⟨q, hq_eq⟩ : ∃ q, G.neighborFinset s2 ∩ H = {q} :=
      Finset.card_eq_one.mp (show (G.neighborFinset s2 ∩ H).card = 1 from hHd2)
    have hp_mem : p ∈ G.neighborFinset s1 ∩ H := by
      rw [hp_eq]; exact Finset.mem_singleton_self p
    have hp_adj : G.Adj s1 p := (G.mem_neighborFinset s1 p).mp (Finset.mem_inter.mp hp_mem).1
    have hp_H : p ∈ H := (Finset.mem_inter.mp hp_mem).2
    have hq_mem : q ∈ G.neighborFinset s2 ∩ H := by
      rw [hq_eq]; exact Finset.mem_singleton_self q
    have hq_adj : G.Adj s2 q := (G.mem_neighborFinset s2 q).mp (Finset.mem_inter.mp hq_mem).1
    have hq_H : q ∈ H := (Finset.mem_inter.mp hq_mem).2
    have huniq_p : ∀ w ∈ H, G.Adj s1 w → w = p := by
      intro w hwH hadj
      have hmem : w ∈ G.neighborFinset s1 ∩ H :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s1 w).mpr hadj, hwH⟩
      rw [hp_eq] at hmem
      exact Finset.mem_singleton.mp hmem
    have huniq_q : ∀ w ∈ H, G.Adj s2 w → w = q := by
      intro w hwH hadj
      have hmem : w ∈ G.neighborFinset s2 ∩ H :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s2 w).mpr hadj, hwH⟩
      rw [hq_eq] at hmem
      exact Finset.mem_singleton.mp hmem
    by_cases hpd : 3 ≤ wdeg G H p
    · exact mk_pair s1 p hs1 hp_H hp_adj (pair_le1_wd3 s1 p hs1 hp_H hp_adj hpd)
    by_cases hqd : 3 ≤ wdeg G H q
    · exact mk_pair s2 q hs2 hq_H hq_adj (pair_le1_wd3 s2 q hs2 hq_H hq_adj hqd)
    have hple : wdeg G H p ≤ 2 := by omega
    have hqle : wdeg G H q ≤ 2 := by omega
    -- counting: `pairsOn G H ≥ 13`
    have hpairs : 13 ≤ pairsOn G H := by
      have hsumW : ∑ v ∈ H, wdeg G W v = pairsOn G H + (wdeg G H s1 + wdeg G H s2) := by
        rw [Finset.sum_congr rfl (fun v _ => hwsplit v), Finset.sum_add_distrib,
          sum_wdeg_eq_pairsOn G H, hk_sum, hS_eq, Finset.sum_pair hs12]
      have hge : 15 ≤ ∑ v ∈ H, wdeg G W v := by
        calc (15:ℕ) = H.card * 3 := by rw [hHcard]
          _ = ∑ _v ∈ H, 3 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ v ∈ H, wdeg G W v := Finset.sum_le_sum hHdeg
      omega
    have hpairs14 : 14 ≤ pairsOn G H := by
      obtain ⟨kk, hkk⟩ := two_dvd_pairsOn (G := G) H
      omega
    by_cases hpq : p = q
    · -- ---- subcase p = q ----
      -- for `v ∈ H.erase p`: `wdeg G S v = 0`, hence `wdeg G H v = wdeg G W v ≥ 3`
      have hReq : ∀ v ∈ H.erase p, wdeg G S v = 0 := by
        intro v hv
        obtain ⟨hvp, hvH⟩ := Finset.mem_erase.mp hv
        have h0 : G.neighborFinset v ∩ S = ∅ := by
          by_contra hne
          obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          obtain ⟨hxN, hxS⟩ := Finset.mem_inter.mp hx
          have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp hxN
          rw [hS_eq] at hxS
          rcases Finset.mem_insert.mp hxS with h1 | h1
          · exact hvp (huniq_p v hvH (by rw [h1] at hvx; exact hvx.symm))
          · rw [Finset.mem_singleton.mp h1] at hvx
            exact hvp ((huniq_q v hvH hvx.symm).trans hpq.symm)
        simp only [wdeg, h0, Finset.card_empty]
      by_cases hbig : ∃ v ∈ H, v ≠ p ∧ 4 ≤ wdeg G H v
      · -- `T = {s1, p, v}`: `v` is adjacent to all of `H \ {v}`
        obtain ⟨v, hvH, hvp, hv4⟩ := hbig
        have hveq : wdeg G H v = 4 := by
          have hmax := wdeg_le_pred (G := G) (A := H) hvH
          rw [hHcard] at hmax
          omega
        have hv_adj : ∀ w ∈ H, w ≠ v → G.Adj v w := by
          intro w hwH hwne
          by_contra hn
          have hsub : G.neighborFinset v ∩ H ⊆ (H.erase v).erase w := by
            intro y hy
            obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hy2⟩⟩
            · intro h; exact hn (h ▸ (G.mem_neighborFinset v y).mp hy1)
            · intro h; exact G.loopless.irrefl v (h ▸ (G.mem_neighborFinset v y).mp hy1)
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwne, hwH⟩),
            Finset.card_erase_of_mem hvH, hHcard] at hle
          have hveq' : (G.neighborFinset v ∩ H).card = 4 := hveq
          omega
        have hv_p : G.Adj v p := hv_adj p hp_H hvp.symm
        have hTs : s1 ≠ v := fun h => (Finset.mem_sdiff.mp hvH).2 (h ▸ hs1)
        have hTcard : ({s1, p, v} : Finset V).card = 3 := by
          have hsp1 : s1 ≠ p := fun h => (Finset.mem_sdiff.mp hp_H).2 (h ▸ hs1)
          have hnotmem : s1 ∉ ({p, v} : Finset V) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h)
            · exact hsp1 h
            · exact hTs h
          rw [Finset.card_insert_of_notMem hnotmem, Finset.card_pair hvp.symm]
        have hconn : IsConnectedSet G (insert c ({s1, p, v} : Finset V)) := by
          have h1 : IsConnectedSet G (insert c ({s1} : Finset V)) :=
            isConnectedSet_insert_of_adj G (isConnectedSet_singleton G s1)
              (Finset.mem_singleton_self s1) (hSadj s1 hs1)
          have h2 : IsConnectedSet G (insert p (insert c ({s1} : Finset V))) :=
            isConnectedSet_insert_of_adj G h1
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self s1)) hp_adj.symm
          have h3 : IsConnectedSet G (insert v (insert p (insert c ({s1} : Finset V)))) :=
            isConnectedSet_insert_of_adj G h2 (Finset.mem_insert_self p _) hv_p
          have heq : insert v (insert p (insert c ({s1} : Finset V)))
              = insert c ({s1, p, v} : Finset V) := by
            ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          rw [← heq]; exact h3
        have hcov : ∀ w ∈ H, w ∉ (∅ : Finset V) →
            w ∈ ({s1, p, v} : Finset V) ∨ (∃ t ∈ ({s1, p, v} : Finset V), G.Adj t w) := by
          intro w hwH _
          by_cases hwp : w = p
          · left; rw [hwp]; simp
          by_cases hwv : w = v
          · left; rw [hwv]; simp
          · right
            exact ⟨v, by simp, hv_adj w hwH hwv⟩
        have hTU : (Ucov G W S ({s1, p, v} : Finset V)).card ≤ 0 := by
          have h := Ucov_le_of_cover (G := G) H hHdef ({s1, p, v} : Finset V) (∅ : Finset V)
            (Finset.empty_subset _) hcov
          simpa using h
        refine ⟨{s1, p, v}, ?_, ?_, ?_, hconn, ?_⟩
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hSsub hs1
          · exact hHsub hp_H
          · exact hHsub hvH
        · omega
        · exact ⟨s1, by simp⟩
        · omega
      · -- all `v ∈ H.erase p` have `wdeg G H v = 3`
        have hRdeg : ∀ v ∈ H.erase p, wdeg G H v = 3 := by
          intro v hv
          obtain ⟨hvp, hvH⟩ := Finset.mem_erase.mp hv
          have hle3 : wdeg G H v ≤ 3 := by
            by_contra h
            exact hbig ⟨v, hvH, hvp, by omega⟩
          have h3 : 3 ≤ wdeg G H v := by
            have hsp := hwsplit v
            have h0 := hReq v hv
            have hW := hHdeg v hvH
            omega
          omega
        set R : Finset V := H.erase p with hRdef
        have hRcard : R.card = 4 := by
          rw [hRdef, Finset.card_erase_of_mem hp_H, hHcard]
        have hRsplit : ∀ v, wdeg G H v = wdeg G R v + (if G.Adj v p then 1 else 0) := by
          intro v
          have hHins : H = R ∪ {p} := by
            rw [hRdef, Finset.union_comm, ← Finset.insert_eq]
            exact (Finset.insert_erase hp_H).symm
          have hdisj : Disjoint R ({p} : Finset V) :=
            Finset.disjoint_left.mpr fun x hxR hxp => by
              rw [Finset.mem_singleton] at hxp
              rw [hRdef] at hxR
              exact (Finset.mem_erase.mp hxR).1 hxp
          rw [hHins, wdeg_split hdisj v]
          congr 1
          rw [wdeg]
          by_cases h : G.Adj v p
          · rw [if_pos h]
            have heq : G.neighborFinset v ∩ ({p} : Finset V) = {p} := by
              ext w
              constructor
              · intro hw; exact (Finset.mem_inter.mp hw).2
              · intro hw
                rw [Finset.mem_singleton] at hw
                rw [hw]
                exact Finset.mem_inter.mpr
                  ⟨(G.mem_neighborFinset v p).mpr h, Finset.mem_singleton_self p⟩
            rw [heq, Finset.card_singleton]
          · rw [if_neg h]
            have heq : G.neighborFinset v ∩ ({p} : Finset V) = ∅ := by
              by_contra hne
              obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hne
              obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
              rw [Finset.mem_singleton] at hy2
              exact h ((G.mem_neighborFinset v p).mp (hy2 ▸ hy1))
            rw [heq, Finset.card_empty]
        have hsumR : ∑ v ∈ R, wdeg G H v = 12 := by
          calc ∑ v ∈ R, wdeg G H v = ∑ _v ∈ R, 3 := Finset.sum_congr rfl hRdeg
            _ = 12 := by rw [Finset.sum_const, hRcard]; norm_num
        have hsumRp : ∑ v ∈ R, wdeg G H v = pairsOn G R + wdeg G H p := by
          have h1 : ∑ v ∈ R, wdeg G H v
              = ∑ v ∈ R, (wdeg G R v + (if G.Adj v p then (1:ℕ) else 0)) :=
            Finset.sum_congr rfl (fun v _ => hRsplit v)
          rw [h1, Finset.sum_add_distrib]
          congr 1
          · exact sum_wdeg_eq_pairsOn G R
          · have hNpR : (G.neighborFinset p ∩ R).card = wdeg G H p := by
              congr 1
              ext w
              rw [Finset.mem_inter, Finset.mem_inter, hRdef, Finset.mem_erase]
              constructor
              · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
              · rintro ⟨h1, h2⟩
                exact ⟨h1, fun he => G.loopless.irrefl p ((G.mem_neighborFinset p p).mp (he ▸ h1)), h2⟩
            rw [← hNpR, ← Finset.card_filter]
            congr 1
            ext v
            rw [Finset.mem_filter, Finset.mem_inter]
            constructor
            · rintro ⟨hvR, hvp⟩
              exact ⟨(G.mem_neighborFinset p v).mpr hvp.symm, hvR⟩
            · rintro ⟨hvp, hvR⟩
              exact ⟨hvR, ((G.mem_neighborFinset p v).mp hvp).symm⟩
        have hpwdeg : wdeg G H p = 2 := by
          have h1 := hHdeg1 p hp_H
          have h2 := hple
          have h10 : pairsOn G R ≤ 10 := by
            by_contra hgt
            have hoff : R.offDiag.card = 12 := by
              rw [card_offDiag_eq, hRcard]
            have hsplitc : (R.offDiag.filter (fun q' : V × V => G.Adj q'.1 q'.2)).card
                + (R.offDiag.filter (fun q' : V × V => ¬ G.Adj q'.1 q'.2)).card = R.offDiag.card :=
              Finset.card_filter_add_card_filter_not (s := R.offDiag) (fun q' : V × V => G.Adj q'.1 q'.2)
            have hle1 : (R.offDiag.filter (fun q' : V × V => ¬ G.Adj q'.1 q'.2)).card ≤ 1 := by
              have hAe : (R.offDiag.filter (fun q' : V × V => G.Adj q'.1 q'.2)).card = pairsOn G R := rfl
              omega
            have hne0 : (R.offDiag.filter (fun q' : V × V => ¬ G.Adj q'.1 q'.2)).card = 0 := by
              by_contra hne
              have hne2 : R.offDiag.filter (fun q' : V × V => ¬ G.Adj q'.1 q'.2) ≠ ∅ := by
                intro h; exact hne (by rw [h]; simp)
              obtain ⟨pr, hpr⟩ := Finset.nonempty_iff_ne_empty.mpr hne2
              rw [Finset.mem_filter, Finset.mem_offDiag] at hpr
              obtain ⟨⟨hpr1, hpr2, hpne⟩, hpnadj⟩ := hpr
              have hmem2 : (pr.2, pr.1) ∈ R.offDiag.filter (fun q' : V × V => ¬ G.Adj q'.1 q'.2) := by
                rw [Finset.mem_filter, Finset.mem_offDiag]
                exact ⟨⟨hpr2, hpr1, hpne.symm⟩, fun h => hpnadj h.symm⟩
              have hsub2 : ({pr, (pr.2, pr.1)} : Finset (V × V)) ⊆
                  R.offDiag.filter (fun q' : V × V => ¬ G.Adj q'.1 q'.2) := by
                intro z hz
                rcases Finset.mem_insert.mp hz with h1 | h1
                · rw [h1]
                  exact Finset.mem_filter.mpr
                    ⟨Finset.mem_offDiag.mpr ⟨hpr1, hpr2, hpne⟩, hpnadj⟩
                · rw [Finset.mem_singleton.mp h1]; exact hmem2
              have hdist : pr ≠ (pr.2, pr.1) := by
                intro h
                have h1 := congrArg Prod.fst h
                simp at h1
                exact hpne h1
              have hcard := Finset.card_le_card hsub2
              rw [Finset.card_pair hdist] at hcard
              omega
            have hall : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → G.Adj x y := by
              intro x hx y hy hxy
              by_contra hn
              have hmem : (x, y) ∈ R.offDiag.filter (fun q' : V × V => ¬ G.Adj q'.1 q'.2) := by
                rw [Finset.mem_filter, Finset.mem_offDiag]; exact ⟨⟨hx, hy, hxy⟩, hn⟩
              have hpos := Finset.card_pos.mpr ⟨(x, y), hmem⟩
              omega
            have h12 : pairsOn G R = R.offDiag.card := by
              dsimp only [pairsOn]
              congr 1
              ext pr
              rw [Finset.mem_filter]
              constructor
              · rintro ⟨h1, _⟩; exact h1
              · intro h1
                rw [Finset.mem_offDiag] at h1
                exact ⟨Finset.mem_offDiag.mpr h1, hall pr.1 h1.1 pr.2 h1.2.1 h1.2.2⟩
            omega
          omega
        have hp10 : pairsOn G R = 10 := by omega
        obtain ⟨u1, hu1R, u2, hu2R, hu12, hu12nadj, huniq⟩ := struct_R4 hRcard hp10
        have hu1H : u1 ∈ H := by
          have : u1 ∈ H.erase p := by rw [← hRdef]; exact hu1R
          exact (Finset.mem_erase.mp this).2
        have hu2H : u2 ∈ H := by
          have : u2 ∈ H.erase p := by rw [← hRdef]; exact hu2R
          exact (Finset.mem_erase.mp this).2
        have hu1eq : ∀ w ∈ R, w ≠ u1 → w ≠ u2 → G.Adj u1 w := by
          intro w hwR hw1 hw2
          by_contra hn
          rcases huniq u1 hu1R w hwR (fun h => hw1 h.symm) hn with ⟨_, h⟩ | ⟨h, _⟩
          · exact hw2 h
          · exact hu12 h
        have hNu1 : (G.neighborFinset u1 ∩ R).card = 2 := by
          have hsub1 : G.neighborFinset u1 ∩ R ⊆ R \ ({u1, u2} : Finset V) := by
            intro w hw
            obtain ⟨hwN, hwR⟩ := Finset.mem_inter.mp hw
            refine Finset.mem_sdiff.mpr ⟨hwR, ?_⟩
            intro hmem
            rcases Finset.mem_insert.mp hmem with h1 | h1
            · rw [h1] at hwN
              exact G.loopless.irrefl u1 ((G.mem_neighborFinset u1 u1).mp hwN)
            · rw [Finset.mem_singleton.mp h1] at hwN
              exact hu12nadj ((G.mem_neighborFinset u1 u2).mp hwN)
          have hsub2 : R \ ({u1, u2} : Finset V) ⊆ G.neighborFinset u1 ∩ R := by
            intro w hw
            obtain ⟨hwR, hwne⟩ := Finset.mem_sdiff.mp hw
            have hw1 : w ≠ u1 := fun h => hwne (by rw [h]; simp)
            have hw2 : w ≠ u2 := fun h => hwne (by rw [h]; simp)
            exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u1 w).mpr (hu1eq w hwR hw1 hw2), hwR⟩
          have hset := Finset.Subset.antisymm hsub1 hsub2
          rw [hset]
          have hsub12 : ({u1, u2} : Finset V) ⊆ R := by
            intro z hz
            rcases Finset.mem_insert.mp hz with h1 | h1
            · rw [h1]; exact hu1R
            · rw [Finset.mem_singleton.mp h1]; exact hu2R
          rw [Finset.card_sdiff_of_subset hsub12, hRcard, Finset.card_pair hu12]
        have hNu2 : (G.neighborFinset u2 ∩ R).card = 2 := by
          have hsub1 : G.neighborFinset u2 ∩ R ⊆ R \ ({u1, u2} : Finset V) := by
            intro w hw
            obtain ⟨hwN, hwR⟩ := Finset.mem_inter.mp hw
            refine Finset.mem_sdiff.mpr ⟨hwR, ?_⟩
            intro hmem
            rcases Finset.mem_insert.mp hmem with h1 | h1
            · rw [h1] at hwN
              exact hu12nadj ((G.mem_neighborFinset u2 u1).mp hwN).symm
            · rw [Finset.mem_singleton.mp h1] at hwN
              exact G.loopless.irrefl u2 ((G.mem_neighborFinset u2 u2).mp hwN)
          have hsub2 : R \ ({u1, u2} : Finset V) ⊆ G.neighborFinset u2 ∩ R := by
            intro w hw
            obtain ⟨hwR, hwne⟩ := Finset.mem_sdiff.mp hw
            have hw1 : w ≠ u1 := fun h => hwne (by rw [h]; simp)
            have hw2 : w ≠ u2 := fun h => hwne (by rw [h]; simp)
            refine Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u2 w).mpr ?_, hwR⟩
            by_contra hn
            rcases huniq u2 hu2R w hwR (fun h => hw2 h.symm) hn with ⟨h, _⟩ | ⟨_, h⟩
            · exact hu12 h.symm
            · exact hw1 h
          have hset := Finset.Subset.antisymm hsub1 hsub2
          rw [hset]
          have hsub12 : ({u1, u2} : Finset V) ⊆ R := by
            intro z hz
            rcases Finset.mem_insert.mp hz with h1 | h1
            · rw [h1]; exact hu1R
            · rw [Finset.mem_singleton.mp h1]; exact hu2R
          rw [Finset.card_sdiff_of_subset hsub12, hRcard, Finset.card_pair hu12]
        have hu1_p : G.Adj u1 p := by
          have h3 := hRdeg u1 hu1R
          have hsp := hRsplit u1
          by_contra h
          rw [if_neg h] at hsp
          have hNu1' : wdeg G R u1 = (G.neighborFinset u1 ∩ R).card := rfl
          omega
        have hu2_p : G.Adj u2 p := by
          have h3 := hRdeg u2 hu2R
          have hsp := hRsplit u2
          by_contra h
          rw [if_neg h] at hsp
          have hNu2' : wdeg G R u2 = (G.neighborFinset u2 ∩ R).card := rfl
          omega
        have hsp1 : s1 ≠ p := fun h => (Finset.mem_sdiff.mp hp_H).2 (h ▸ hs1)
        have hs1u1 : s1 ≠ u1 := fun h => (Finset.mem_sdiff.mp hu1H).2 (h ▸ hs1)
        have hpu1 : p ≠ u1 := by
          have : u1 ∈ H.erase p := by rw [← hRdef]; exact hu1R
          exact fun h => (Finset.mem_erase.mp this).1 h.symm
        have hTcard : ({s1, p, u1} : Finset V).card = 3 := by
          have hnotmem : s1 ∉ ({p, u1} : Finset V) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h)
            · exact hsp1 h
            · exact hs1u1 h
          rw [Finset.card_insert_of_notMem hnotmem, Finset.card_pair hpu1]
        have hconn : IsConnectedSet G (insert c ({s1, p, u1} : Finset V)) := by
          have h1 : IsConnectedSet G (insert c ({s1} : Finset V)) :=
            isConnectedSet_insert_of_adj G (isConnectedSet_singleton G s1)
              (Finset.mem_singleton_self s1) (hSadj s1 hs1)
          have h2 : IsConnectedSet G (insert p (insert c ({s1} : Finset V))) :=
            isConnectedSet_insert_of_adj G h1
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self s1)) hp_adj.symm
          have h3 : IsConnectedSet G (insert u1 (insert p (insert c ({s1} : Finset V)))) :=
            isConnectedSet_insert_of_adj G h2 (Finset.mem_insert_self p _) hu1_p
          have heq : insert u1 (insert p (insert c ({s1} : Finset V)))
              = insert c ({s1, p, u1} : Finset V) := by
            ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          rw [← heq]; exact h3
        have hcov : ∀ w ∈ H, w ∉ (∅ : Finset V) →
            w ∈ ({s1, p, u1} : Finset V) ∨ (∃ t ∈ ({s1, p, u1} : Finset V), G.Adj t w) := by
          intro w hwH _
          by_cases hwp : w = p
          · left; rw [hwp]; simp
          by_cases hwu1 : w = u1
          · left; rw [hwu1]; simp
          by_cases hwu2 : w = u2
          · right; exact ⟨p, by simp, by rw [hwu2]; exact hu2_p.symm⟩
          · have hwR : w ∈ R := by
              rw [hRdef]; exact Finset.mem_erase.mpr ⟨hwp, hwH⟩
            right; exact ⟨u1, by simp, hu1eq w hwR hwu1 hwu2⟩
        have hTU : (Ucov G W S ({s1, p, u1} : Finset V)).card ≤ 0 := by
          have h := Ucov_le_of_cover (G := G) H hHdef ({s1, p, u1} : Finset V) (∅ : Finset V)
            (Finset.empty_subset _) hcov
          simpa using h
        refine ⟨{s1, p, u1}, ?_, ?_, ?_, hconn, ?_⟩
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hSsub hs1
          · exact hHsub hp_H
          · exact hHsub hu1H
        · omega
        · exact ⟨s1, by simp⟩
        · omega
    · -- ---- subcase p ≠ q ----
      have hpqE : q ∈ H.erase p := Finset.mem_erase.mpr ⟨fun h => hpq h.symm, hq_H⟩
      have hsplit1 : wdeg G H p + ∑ v ∈ H.erase p, wdeg G H v = ∑ v ∈ H, wdeg G H v :=
        Finset.add_sum_erase H (fun v => wdeg G H v) hp_H
      have hsplit2 : wdeg G H q + ∑ v ∈ (H.erase p).erase q, wdeg G H v
          = ∑ v ∈ H.erase p, wdeg G H v :=
        Finset.add_sum_erase (H.erase p) (fun v => wdeg G H v) hpqE
      have hsumH : ∑ v ∈ H, wdeg G H v = pairsOn G H := sum_wdeg_eq_pairsOn G H
      have hpqcard : ((H.erase p).erase q).card = 3 := by
        rw [Finset.card_erase_of_mem hpqE, Finset.card_erase_of_mem hp_H, hHcard]
      have hgt : ((H.erase p).erase q).card * 3 < ∑ v ∈ (H.erase p).erase q, wdeg G H v := by
        rw [hpqcard]; omega
      obtain ⟨w0, hw0E, hw0d⟩ := exists_gt_of_sum (f := fun v => wdeg G H v) (d := 3) hgt
      have hw0q : w0 ≠ q := (Finset.mem_erase.mp hw0E).1
      have hw0p : w0 ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hw0E).2).1
      have hw0H : w0 ∈ H := (Finset.mem_erase.mp (Finset.mem_erase.mp hw0E).2).2
      have hw0d4 : wdeg G H w0 = 4 := by
        have hmax := wdeg_le_pred (G := G) (A := H) hw0H
        rw [hHcard] at hmax
        omega
      have hw0_adj : ∀ w ∈ H, w ≠ w0 → G.Adj w0 w := by
        intro w hwH hwne
        by_contra hn
        have hsub : G.neighborFinset w0 ∩ H ⊆ (H.erase w0).erase w := by
          intro y hy
          obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hy2⟩⟩
          · intro h; exact hn (h ▸ (G.mem_neighborFinset w0 y).mp hy1)
          · intro h; exact G.loopless.irrefl w0 (h ▸ (G.mem_neighborFinset w0 y).mp hy1)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwne, hwH⟩),
          Finset.card_erase_of_mem hw0H, hHcard] at hle
        have hd4 : (G.neighborFinset w0 ∩ H).card = 4 := hw0d4
        omega
      have hsp1 : s1 ≠ p := fun h => (Finset.mem_sdiff.mp hp_H).2 (h ▸ hs1)
      have hs1w0 : s1 ≠ w0 := fun h => (Finset.mem_sdiff.mp hw0H).2 (h ▸ hs1)
      have hTcard : ({s1, p, w0} : Finset V).card = 3 := by
        have hnotmem : s1 ∉ ({p, w0} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h)
          · exact hsp1 h
          · exact hs1w0 h
        rw [Finset.card_insert_of_notMem hnotmem, Finset.card_pair hw0p.symm]
      have hconn : IsConnectedSet G (insert c ({s1, p, w0} : Finset V)) := by
        have h1 : IsConnectedSet G (insert c ({s1} : Finset V)) :=
          isConnectedSet_insert_of_adj G (isConnectedSet_singleton G s1)
            (Finset.mem_singleton_self s1) (hSadj s1 hs1)
        have h2 : IsConnectedSet G (insert p (insert c ({s1} : Finset V))) :=
          isConnectedSet_insert_of_adj G h1
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self s1)) hp_adj.symm
        have hw0p_adj : G.Adj w0 p := hw0_adj p hp_H (Ne.symm hw0p)
        have h3 : IsConnectedSet G (insert w0 (insert p (insert c ({s1} : Finset V)))) :=
          isConnectedSet_insert_of_adj G h2 (Finset.mem_insert_self p _) hw0p_adj
        have heq : insert w0 (insert p (insert c ({s1} : Finset V)))
            = insert c ({s1, p, w0} : Finset V) := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [← heq]; exact h3
      have hcov : ∀ w ∈ H, w ∉ (∅ : Finset V) →
          w ∈ ({s1, p, w0} : Finset V) ∨ (∃ t ∈ ({s1, p, w0} : Finset V), G.Adj t w) := by
        intro w hwH _
        by_cases hwp : w = p
        · left; rw [hwp]; simp
        by_cases hww : w = w0
        · left; rw [hww]; simp
        · right
          exact ⟨w0, by simp, hw0_adj w hwH hww⟩
      have hTU : (Ucov G W S ({s1, p, w0} : Finset V)).card ≤ 0 := by
        have h := Ucov_le_of_cover (G := G) H hHdef ({s1, p, w0} : Finset V) (∅ : Finset V)
          (Finset.empty_subset _) hcov
        simpa using h
      refine ⟨{s1, p, w0}, ?_, ?_, ?_, hconn, ?_⟩
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hSsub hs1
        · exact hHsub hp_H
        · exact hHsub hw0H
      · omega
      · exact ⟨s1, by simp⟩
      · omega
  · -- ===== case δ = 0 =====
    have hdegS1 : wdeg G S s1 = 0 := by
      have h0 : G.neighborFinset s1 ∩ S = ∅ := by
        by_contra hne
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        obtain ⟨hxN, hxS⟩ := Finset.mem_inter.mp hx
        have hxAdj : G.Adj s1 x := (G.mem_neighborFinset s1 x).mp hxN
        rw [hS_eq] at hxS
        rcases Finset.mem_insert.mp hxS with h1 | h1
        · rw [h1] at hxAdj
          exact G.loopless.irrefl s1 hxAdj
        · rw [Finset.mem_singleton.mp h1] at hxAdj
          exact h12 hxAdj
      simp only [wdeg, h0, Finset.card_empty]
    have hdegS2 : wdeg G S s2 = 0 := by
      have h0 : G.neighborFinset s2 ∩ S = ∅ := by
        by_contra hne
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        obtain ⟨hxN, hxS⟩ := Finset.mem_inter.mp hx
        have hxAdj : G.Adj s2 x := (G.mem_neighborFinset s2 x).mp hxN
        rw [hS_eq] at hxS
        rcases Finset.mem_insert.mp hxS with h1 | h1
        · rw [h1] at hxAdj
          exact h12 hxAdj.symm
        · rw [Finset.mem_singleton.mp h1] at hxAdj
          exact G.loopless.irrefl s2 hxAdj
      simp only [wdeg, h0, Finset.card_empty]
    have hHd1 : wdeg G H s1 = 2 := by have hsp := hwsplit s1; omega
    have hHd2 : wdeg G H s2 = 2 := by have hsp := hwsplit s2; omega
    set A1 : Finset V := G.neighborFinset s1 ∩ H with hA1def
    set A2 : Finset V := G.neighborFinset s2 ∩ H with hA2def
    set A : Finset V := A1 ∪ A2 with hAdef
    have hA1card : A1.card = 2 := hHd1
    have hA2card : A2.card = 2 := hHd2
    have hA1sub : A1 ⊆ H := Finset.inter_subset_right
    have hA2sub : A2 ⊆ H := Finset.inter_subset_right
    have hAsub : A ⊆ H := Finset.union_subset hA1sub hA2sub
    have hA1adj : ∀ x ∈ A1, G.Adj s1 x :=
      fun x hx => (G.mem_neighborFinset s1 x).mp (Finset.mem_inter.mp hx).1
    have hA2adj : ∀ x ∈ A2, G.Adj s2 x :=
      fun x hx => (G.mem_neighborFinset s2 x).mp (Finset.mem_inter.mp hx).1
    have hAsub1 : A1 ⊆ A := Finset.subset_union_left
    have hAsub2 : A2 ⊆ A := Finset.subset_union_right
    by_cases hA4 : A.card = 4
    · -- `T = {s1, s2}`
      have hXcard : (H \ A).card = 1 := by
        rw [Finset.card_sdiff_of_subset hAsub, hHcard, hA4]
      have hcov : ∀ w ∈ H, w ∉ (H \ A) →
          w ∈ ({s1, s2} : Finset V) ∨ (∃ t ∈ ({s1, s2} : Finset V), G.Adj t w) := by
        intro w hwH hwX
        have hwA : w ∈ A := by
          by_contra h
          exact hwX (Finset.mem_sdiff.mpr ⟨hwH, h⟩)
        rcases Finset.mem_union.mp hwA with h1 | h2
        · right
          exact ⟨s1, Finset.mem_insert_self s1 _, hA1adj w h1⟩
        · right
          exact ⟨s2, Finset.mem_insert_of_mem (Finset.mem_singleton_self s2), hA2adj w h2⟩
      have hTU : (Ucov G W S ({s1, s2} : Finset V)).card ≤ 1 := by
        have h := Ucov_le_of_cover (G := G) H hHdef ({s1, s2} : Finset V) (H \ A)
          Finset.sdiff_subset hcov
        omega
      have hconn : IsConnectedSet G (insert c ({s1, s2} : Finset V)) := by
        have h1 : IsConnectedSet G (insert c ({s1} : Finset V)) :=
          isConnectedSet_insert_of_adj G (isConnectedSet_singleton G s1)
            (Finset.mem_singleton_self s1) (hSadj s1 hs1)
        have h2 : IsConnectedSet G (insert s2 (insert c ({s1} : Finset V))) :=
          isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self c _) (hSadj s2 hs2).symm
        have heq : insert s2 (insert c ({s1} : Finset V)) = insert c ({s1, s2} : Finset V) := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [← heq]; exact h2
      refine ⟨{s1, s2}, ?_, ?_, ?_, hconn, ?_⟩
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hSsub hs1
        · exact hSsub hs2
      · rw [Finset.card_pair hs12]; norm_num
      · exact ⟨s1, by simp⟩
      · rw [Finset.card_pair hs12]; omega
    · -- `2 ≤ |A| ≤ 3`
      have hAge2 : 2 ≤ A.card := by
        have h := Finset.card_le_card hAsub1
        omega
      have hAle4 : A.card ≤ 4 := by
        calc A.card = (A1 ∪ A2).card := by rw [hAdef]
          _ ≤ A1.card + A2.card := Finset.card_union_le A1 A2
          _ = 4 := by omega
      have hAge3 : A.card ≤ 3 := by omega
      by_cases hx3 : ∃ x ∈ A, 3 ≤ wdeg G H x
      · obtain ⟨x, hxA, hx3'⟩ := hx3
        rcases Finset.mem_union.mp hxA with hx1 | hx2
        · exact mk_pair s1 x hs1 (hAsub hxA) (hA1adj x hx1)
            (pair_le1_wd3 s1 x hs1 (hAsub hxA) (hA1adj x hx1) hx3')
        · exact mk_pair s2 x hs2 (hAsub hxA) (hA2adj x hx2)
            (pair_le1_wd3 s2 x hs2 (hAsub hxA) (hA2adj x hx2) hx3')
      · have hAle2 : ∀ x ∈ A, wdeg G H x ≤ 2 := by
          intro x hx
          by_contra h
          exact hx3 ⟨x, hx, by omega⟩
        set B : Finset V := H \ A with hBdef
        have hBsub : B ⊆ H := Finset.sdiff_subset
        have hBcard : B.card = 5 - A.card := by
          rw [hBdef, Finset.card_sdiff_of_subset hAsub, hHcard]
        have hHAB : H = A ∪ B := by
          rw [hBdef, Finset.union_comm]
          exact (Finset.sdiff_union_of_subset hAsub).symm
        have hABdisj : Disjoint A B :=
          Finset.disjoint_left.mpr fun x hxA hxB => (Finset.mem_sdiff.mp hxB).2 hxA
        have hBdeg3 : ∀ v ∈ B, 3 ≤ wdeg G H v := by
          intro v hv
          obtain ⟨hvH, hvA⟩ := Finset.mem_sdiff.mp hv
          have h0 : G.neighborFinset v ∩ S = ∅ := by
            by_contra hne
            obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
            obtain ⟨hxN, hxS⟩ := Finset.mem_inter.mp hx
            have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp hxN
            rw [hS_eq] at hxS
            rcases Finset.mem_insert.mp hxS with h1 | h1
            · exact hvA (hAsub1 (Finset.mem_inter.mpr
                ⟨(G.mem_neighborFinset s1 v).mpr (by rw [h1] at hvx; exact hvx.symm), hvH⟩))
            · rw [Finset.mem_singleton.mp h1] at hvx
              exact hvA (hAsub2 (Finset.mem_inter.mpr
                ⟨(G.mem_neighborFinset s2 v).mpr hvx.symm, hvH⟩))
          have hs0 : wdeg G S v = 0 := by simp only [wdeg, h0, Finset.card_empty]
          have hsp := hwsplit v
          have hW := hHdeg v hvH
          omega
        have hdbl : ∑ v ∈ B, (G.neighborFinset v ∩ A).card
            = ∑ x ∈ A, (G.neighborFinset x ∩ B).card := sum_inter_eq_sum_inter G B A
        have hBlb : ∀ v ∈ B, A.card - 1 ≤ (G.neighborFinset v ∩ A).card := by
          intro v hv
          have hsp : wdeg G H v = (G.neighborFinset v ∩ A).card + (G.neighborFinset v ∩ B).card := by
            rw [hHAB]; exact wdeg_split hABdisj v
          have hle : (G.neighborFinset v ∩ B).card ≤ B.card - 1 :=
            wdeg_le_pred (G := G) (A := B) hv
          have h3 := hBdeg3 v hv
          omega
        have hBsum : B.card * (A.card - 1) ≤ ∑ v ∈ B, (G.neighborFinset v ∩ A).card := by
          calc B.card * (A.card - 1) = ∑ _v ∈ B, (A.card - 1) := by
                rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ v ∈ B, (G.neighborFinset v ∩ A).card := Finset.sum_le_sum hBlb
        have hexa : ∃ a ∈ A, 2 ≤ (G.neighborFinset a ∩ B).card := by
          by_contra hno
          push Not at hno
          have hsum_le : ∑ x ∈ A, (G.neighborFinset x ∩ B).card ≤ A.card := by
            calc ∑ x ∈ A, (G.neighborFinset x ∩ B).card ≤ ∑ _x ∈ A, 1 :=
                  Finset.sum_le_sum (fun x hx => by have := hno x hx; omega)
              _ = A.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
          rcases (show A.card = 2 ∨ A.card = 3 by omega) with hA2 | hA3
          · rw [hA2, hBcard] at hBsum
            norm_num at hBsum
            omega
          · rw [hA3, hBcard] at hBsum
            norm_num at hBsum
            omega
        obtain ⟨a, haA, ha2⟩ := hexa
        have haH : a ∈ H := hAsub haA
        have hawdeg : wdeg G H a = 2 ∧ (G.neighborFinset a ∩ A).card = 0 := by
          have hsp : wdeg G H a = (G.neighborFinset a ∩ A).card + (G.neighborFinset a ∩ B).card := by
            rw [hHAB]; exact wdeg_split hABdisj a
          have hle := hAle2 a haA
          omega
        have hnoA : ∀ y ∈ A, ¬ G.Adj a y := by
          intro y hy hadj
          have hmem : y ∈ G.neighborFinset a ∩ A :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a y).mpr hadj, hy⟩
          have hpos := Finset.card_pos.mpr ⟨y, hmem⟩
          omega
        rcases Finset.mem_union.mp haA with ha1 | ha2'
        · refine mk_pair s1 a hs1 haH (hA1adj a ha1) ?_
          have hYsub : (A1 ∪ (G.neighborFinset a ∩ H)) ⊆ H :=
            Finset.union_subset hA1sub Finset.inter_subset_right
          have hYdisj : Disjoint A1 (G.neighborFinset a ∩ H) := by
            rw [Finset.disjoint_left]
            intro y hy1 hyN
            exact hnoA y (hAsub1 hy1) ((G.mem_neighborFinset a y).mp (Finset.mem_inter.mp hyN).1)
          have hYcard : (A1 ∪ (G.neighborFinset a ∩ H)).card = 4 := by
            rw [Finset.card_union_of_disjoint hYdisj, hA1card]
            exact congrArg (2 + ·) hawdeg.1
          have hcov : ∀ w ∈ H, w ∉ (H \ (A1 ∪ (G.neighborFinset a ∩ H))) →
              w ∈ ({s1, a} : Finset V) ∨ (∃ t ∈ ({s1, a} : Finset V), G.Adj t w) := by
            intro w hwH hwX
            have hwY : w ∈ A1 ∪ (G.neighborFinset a ∩ H) := by
              by_contra h
              exact hwX (Finset.mem_sdiff.mpr ⟨hwH, h⟩)
            rcases Finset.mem_union.mp hwY with hw1 | hwN
            · right
              exact ⟨s1, Finset.mem_insert_self s1 _, hA1adj w hw1⟩
            · right
              exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_singleton_self a),
                (G.mem_neighborFinset a w).mp (Finset.mem_inter.mp hwN).1⟩
          have hTU := Ucov_le_of_cover (G := G) H hHdef ({s1, a} : Finset V)
            (H \ (A1 ∪ (G.neighborFinset a ∩ H))) Finset.sdiff_subset hcov
          have hXcard : (H \ (A1 ∪ (G.neighborFinset a ∩ H))).card = 1 := by
            rw [Finset.card_sdiff_of_subset hYsub, hHcard, hYcard]
          omega
        · refine mk_pair s2 a hs2 haH (hA2adj a ha2') ?_
          have hYsub : (A2 ∪ (G.neighborFinset a ∩ H)) ⊆ H :=
            Finset.union_subset hA2sub Finset.inter_subset_right
          have hYdisj : Disjoint A2 (G.neighborFinset a ∩ H) := by
            rw [Finset.disjoint_left]
            intro y hy1 hyN
            exact hnoA y (hAsub2 hy1) ((G.mem_neighborFinset a y).mp (Finset.mem_inter.mp hyN).1)
          have hYcard : (A2 ∪ (G.neighborFinset a ∩ H)).card = 4 := by
            rw [Finset.card_union_of_disjoint hYdisj, hA2card]
            exact congrArg (2 + ·) hawdeg.1
          have hcov : ∀ w ∈ H, w ∉ (H \ (A2 ∪ (G.neighborFinset a ∩ H))) →
              w ∈ ({s2, a} : Finset V) ∨ (∃ t ∈ ({s2, a} : Finset V), G.Adj t w) := by
            intro w hwH hwX
            have hwY : w ∈ A2 ∪ (G.neighborFinset a ∩ H) := by
              by_contra h
              exact hwX (Finset.mem_sdiff.mpr ⟨hwH, h⟩)
            rcases Finset.mem_union.mp hwY with hw1 | hwN
            · right
              exact ⟨s2, Finset.mem_insert_self s2 _, hA2adj w hw1⟩
            · right
              exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_singleton_self a),
                (G.mem_neighborFinset a w).mp (Finset.mem_inter.mp hwN).1⟩
          have hTU := Ucov_le_of_cover (G := G) H hHdef ({s2, a} : Finset V)
            (H \ (A2 ∪ (G.neighborFinset a ∩ H))) Finset.sdiff_subset hcov
          have hXcard : (H \ (A2 ∪ (G.neighborFinset a ∩ H))).card = 1 := by
            rw [Finset.card_sdiff_of_subset hYsub, hHcard, hYcard]
          omega

private lemma induce_connected_of_isConnectedSet_ha2 {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hS : IsConnectedSet G S) : (G.induce (S : Set V)).Connected := by
  obtain ⟨x0, hx0⟩ := hS.1
  haveI : Nonempty (S : Set V) := ⟨⟨x0, hx0⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  obtain ⟨p, hp⟩ := hS.2 a.1 a.2 b.1 b.2
  have lift_in : ∀ {x y : V} (q : G.Walk x y) (hx : x ∈ S) (hy : y ∈ S),
      (∀ z ∈ q.support, z ∈ S) → Reachable (G.induce (S : Set V)) ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y q
    induction q with
    | nil => intro hx hy _; exact Reachable.refl _
    | @cons x1 x2 x3 hadj rest ih =>
      intro hx1 hx3 hsup
      have hx2 : x2 ∈ S := hsup x2 (List.mem_cons_of_mem _ (Walk.start_mem_support rest))
      exact (Adj.reachable (show (G.induce (S : Set V)).Adj ⟨x1, hx1⟩ ⟨x2, hx2⟩ from hadj)).trans
        (ih hx2 hx3 (fun z hz => hsup z (List.mem_cons_of_mem _ hz)))
  exact lift_in p a.2 b.2 hp

set_option maxHeartbeats 1000000 in
/--
**Kernel of `hA2`.**  If `W` is a connected `7`-set, `S = N(c) ∩ W` has at most `3` elements,
`W \ S` has all `W`-degrees at least `3`, and `S` contains two distinct vertices of `W`-degree `2`,
then `6 ≤ Ls G`: the T-lemma produces `T ⊆ W` with `|T| + |Ucov T| ≤ 3` and the connected set
`D = {u, a} ∪ ({c} ∪ T)` has at least `6` external neighbours.
-/
theorem twin_tri_hA2_kernel (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected)
    (z u a b c : V)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hNu : G.neighborFinset u = {z, a, b})
    (hdz1 : G.degree z = 1)
    (hda3 : G.degree a = 3)
    (hc_ne_u : c ≠ u)
    (W : Finset V)
    (hzW : z ∉ W) (huW : u ∉ W) (haW : a ∉ W) (hbW : b ∉ W) (hcW : c ∉ W)
    (hW7 : W.card = 7) (hWconn : IsConnectedSet G W)
    (hSle : (G.neighborFinset c ∩ W).card ≤ 3)
    (hdeg3 : ∀ v ∈ W, v ∉ G.neighborFinset c → 3 ≤ (G.neighborFinset v ∩ W).card)
    (s1 s2 : V) (hs1 : s1 ∈ G.neighborFinset c ∩ W) (hs2 : s2 ∈ G.neighborFinset c ∩ W)
    (hs12 : s1 ≠ s2) (hd1 : (G.neighborFinset s1 ∩ W).card = 2)
    (hd2 : (G.neighborFinset s2 ∩ W).card = 2) :
    (6 : ℝ) ≤ Ls G := by
  classical
  -- basic adjacencies
  have hzu : z ∈ G.neighborFinset u := by
    rw [hNu]; exact Finset.mem_insert_self z ({a, b} : Finset V)
  have hau : a ∈ G.neighborFinset u := by
    rw [hNu]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self a ({b} : Finset V))
  have hbu : b ∈ G.neighborFinset u := by
    rw [hNu]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have huz : G.Adj u z := (G.mem_neighborFinset u z).mp hzu
  have hua : G.Adj u a := (G.mem_neighborFinset u a).mp hau
  have hub : G.Adj u b := (G.mem_neighborFinset u b).mp hbu
  -- the seed set
  let S : Finset V := G.neighborFinset c ∩ W
  have hSsub : S ⊆ W := Finset.inter_subset_right
  have hSle' : S.card ≤ 3 := hSle
  have hSge2 : 2 ≤ S.card := by
    have hsub : ({s1, s2} : Finset V) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with h1 | h1
      · rw [h1]; exact hs1
      · rw [Finset.mem_singleton.mp h1]; exact hs2
    have h := Finset.card_le_card hsub
    rw [Finset.card_pair hs12] at h
    exact h
  -- the T-lemma
  have hTex : ∃ T : Finset V, T ⊆ W ∧ T.card ≤ 3 ∧ T.Nonempty ∧
      IsConnectedSet G (insert c T) ∧ T.card + (Ucov G W S T).card ≤ 3 := by
    rcases (show S.card = 2 ∨ S.card = 3 by omega) with h2 | h3
    · exact T_lemma_S2 G W hW7 hWconn c hcW S rfl h2 hdeg3 s1 s2 hs1 hs2 hs12 hd1 hd2
    · exact T_lemma_S3 G W hW7 hWconn c hcW S rfl h3 hdeg3
  obtain ⟨T, hTsub, hTcard, hTne, hTconn, hTU⟩ := hTex
  -- the connected set `D = {u, a} ∪ ({c} ∪ T)`
  let D : Finset V := insert u (insert a (insert c T))
  let F : Finset V := W.filter (fun w => ∃ t ∈ T, G.Adj t w)
  have hUeq : Ucov G W S T = W \ (T ∪ S ∪ F) := rfl
  have hTSFsub : (T ∪ S ∪ F) ⊆ W := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | hF
    · rcases Finset.mem_union.mp h1 with hT | hS
      · exact hTsub hT
      · exact hSsub hS
    · exact (Finset.mem_filter.mp hF).1
  have hUnon : (Ucov G W S T).card = W.card - (T ∪ S ∪ F).card := by
    rw [hUeq]
    exact Finset.card_sdiff_of_subset hTSFsub
  have hKge : T.card + 4 ≤ (T ∪ S ∪ F).card := by
    have h := hTU
    rw [hUnon, hW7] at h
    omega
  -- `Y = (S ∪ F) \ T` has at least 4 elements and lies in the external neighbourhood of `D`
  let Y : Finset V := (S ∪ F) \ T
  have hYsub : Y ⊆ W := by
    intro x hx
    obtain ⟨hx1, _⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_union.mp hx1 with hS | hF
    · exact hSsub hS
    · exact (Finset.mem_filter.mp hF).1
  have hYcard : Y.card = (T ∪ S ∪ F).card - T.card := by
    have hdisj : Disjoint T Y := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx2).2 hx1
    have hunion : T ∪ Y = T ∪ S ∪ F := by
      ext x
      simp only [Y, Finset.mem_union, Finset.mem_sdiff]
      tauto
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion] at h
    omega
  -- `D ∩ W = T`
  have hDW : D ∩ W = T := by
    ext w
    rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert]
    constructor
    · rintro ⟨h | h | h | h, hw⟩
      · exact absurd (h ▸ hw) huW
      · exact absurd (h ▸ hw) haW
      · exact absurd (h ▸ hw) hcW
      · exact h
    · intro h
      exact ⟨Or.inr (Or.inr (Or.inr h)), hTsub h⟩
  have hYD : ∀ w ∈ Y, w ∉ D := by
    intro w hw hwD
    have hwW := hYsub hw
    have hwT : w ∉ T := (Finset.mem_sdiff.mp hw).2
    have : w ∈ D ∩ W := Finset.mem_inter.mpr ⟨hwD, hwW⟩
    rw [hDW] at this
    exact hwT this
  have hYadj : ∀ w ∈ Y, ∃ t ∈ D, G.Adj t w := by
    intro w hw
    obtain ⟨hw1, hwT⟩ := Finset.mem_sdiff.mp hw
    rcases Finset.mem_union.mp hw1 with hS | hF
    · refine ⟨c, ?_, (G.mem_neighborFinset c w).mp (Finset.mem_inter.mp hS).1⟩
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self c T))
    · obtain ⟨_, t, htT, hadj⟩ := Finset.mem_filter.mp hF
      exact ⟨t, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem htT)), hadj⟩
  -- `z ∉ D` and `b ∉ D`
  have hzD : z ∉ D := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with h1 | h1
    · exact huz.ne h1.symm
    · rcases Finset.mem_insert.mp h1 with h2 | h2
      · have : G.degree z = G.degree a := by rw [h2]
        omega
      · rcases Finset.mem_insert.mp h2 with h3 | h3
        · have hc2 : 2 ≤ G.degree c := by
            have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset c := by
              intro x hx
              rcases Finset.mem_insert.mp hx with h | h
              · rw [h]; exact (G.mem_neighborFinset c a).mpr hac.symm
              · rw [Finset.mem_singleton.mp h]; exact (G.mem_neighborFinset c b).mpr hbc.symm
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_pair hab.ne, G.card_neighborFinset_eq_degree] at hcard
            exact hcard
          have : G.degree z = G.degree c := by rw [h3]
          omega
        · exact hzW (hTsub h3)
  have hbD : b ∉ D := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with h1 | h1
    · exact hub.ne h1.symm
    · rcases Finset.mem_insert.mp h1 with h2 | h2
      · exact hab.ne h2.symm
      · rcases Finset.mem_insert.mp h2 with h3 | h3
        · exact hbc.ne h3
        · exact hbW (hTsub h3)
  have hzb : z ≠ b := by
    intro h
    have hb3 : 3 ≤ G.degree b := by
      have hsub : ({u, a, c} : Finset V) ⊆ G.neighborFinset b := by
        intro x hx
        rcases Finset.mem_insert.mp hx with h1 | h1
        · rw [h1]; exact (G.mem_neighborFinset b u).mpr hub.symm
        · rcases Finset.mem_insert.mp h1 with h2 | h2
          · rw [h2]; exact (G.mem_neighborFinset b a).mpr hab.symm
          · rw [Finset.mem_singleton.mp h2]; exact (G.mem_neighborFinset b c).mpr hbc
      have hcard : ({u, a, c} : Finset V).card = 3 := by
        have h1 : u ∉ ({a, c} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (h1 | h1)
          · exact hua.ne h1
          · exact hc_ne_u.symm h1
        have h2 : a ∉ ({c} : Finset V) := by
          rw [Finset.mem_singleton]
          intro h2; exact hac.ne h2
        rw [Finset.card_insert_of_notMem h1, Finset.card_pair hac.ne]
      have hc := Finset.card_le_card hsub
      rw [hcard, G.card_neighborFinset_eq_degree] at hc
      exact hc
    have : G.degree z = G.degree b := by rw [h]
    omega
  -- external neighbourhood of `D`
  let ND : Finset V := Finset.univ.filter (fun v : V => v ∉ D ∧ ∃ u' ∈ D, G.Adj u' v)
  have hzND : z ∈ ND := by
    dsimp only [ND]
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ z, hzD, ⟨u, Finset.mem_insert_self u _, huz⟩⟩
  have hbND : b ∈ ND := by
    dsimp only [ND]
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ b, hbD, ⟨u, Finset.mem_insert_self u _, hub⟩⟩
  have hYND : Y ⊆ ND := by
    intro w hw
    dsimp only [ND]
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ w, hYD w hw, hYadj w hw⟩
  have hzb_sub : ({z, b} : Finset V) ⊆ ND := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · rw [h]; exact hzND
    · rw [Finset.mem_singleton.mp h]; exact hbND
  have hdisj : Disjoint ({z, b} : Finset V) Y := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_insert.mp hx1 with h | h
    · rw [h] at hx2; exact hzW (hYsub hx2)
    · rw [Finset.mem_singleton.mp h] at hx2; exact hbW (hYsub hx2)
  have hcount : 6 ≤ ND.card := by
    have hsub : ({z, b} ∪ Y) ⊆ ND := Finset.union_subset hzb_sub hYND
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hzb] at hle
    omega
  -- `D` is nonempty and connected
  have hDne : D.Nonempty := by
    obtain ⟨t0, ht0⟩ := hTne
    exact ⟨t0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem ht0))⟩
  have hDconn : IsConnectedSet G D := by
    have h1 : IsConnectedSet G (insert a (insert c T)) :=
      isConnectedSet_insert_of_adj G hTconn (Finset.mem_insert_self c T) hac
    exact isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self a (insert c T)) hua
  have hDind : (G.induce (D : Set V)).Connected :=
    induce_connected_of_isConnectedSet_ha2 hDconn
  have hls : (ND.card : ℝ) ≤ Ls G := ls_ge_external_nbrs G hConn D hDne hDind
  have h6 : (6 : ℝ) ≤ (ND.card : ℝ) := by exact_mod_cast hcount
  exact h6.trans hls

end WOWII190
