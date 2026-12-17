import WOWII190.R38_S3_PosaResid12

/-!
# R38_S3_PosaResid13.lean — s3 wrap-up (session 13)

Assembly of SixEndpoint G from the tools of R38_S3_PosaResid12.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. Helpers: covering paths from explicit lists -/

lemma chain4 {G : SimpleGraph V} {a b c d : V} (h1 : G.Adj a b) (h2 : G.Adj b c)
    (h3 : G.Adj c d) :
    ([a, b, c, d] : List V).IsChain G.Adj := by
  simp [List.isChain_cons_cons, h1, h2, h3]

lemma chain5 {G : SimpleGraph V} {a b c d e : V} (h1 : G.Adj a b) (h2 : G.Adj b c)
    (h3 : G.Adj c d) (h4 : G.Adj d e) :
    ([a, b, c, d, e] : List V).IsChain G.Adj := by
  simp [List.isChain_cons_cons, h1, h2, h3, h4]

lemma nodup4 {a b c d : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c)
    (h5 : b ≠ d) (h6 : c ≠ d) :
    ([a, b, c, d] : List V).Nodup := by
  simp [List.nodup_cons, h1, h2, h3, h4, h5, h6]

lemma nodup5 {a b c d e : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : a ≠ e)
    (h5 : b ≠ c) (h6 : b ≠ d) (h7 : b ≠ e) (h8 : c ≠ d) (h9 : c ≠ e) (h10 : d ≠ e) :
    ([a, b, c, d, e] : List V).Nodup := by
  simp [List.nodup_cons, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

/-- A nodup adjacency-chain list of full length covering a set gives HamFromStart at its head. -/
lemma hamFromStart_of_list (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (L : List V)
    (hnodup : L.Nodup) (hchain : L.IsChain G.Adj)
    (hsub : ∀ x ∈ L, x ∈ C) (hlen : L.length = C.card)
    {a : V} (hhead : L.head? = some a) : HamFromStart G C a := by
  classical
  match L, hnodup, hchain, hsub, hlen, hhead with
  | [], _, _, _, _, hhead => simp at hhead
  | x :: t, hnodup, hchain, hsub, hlen, hhead =>
    have hxa : x = a := by simpa using hhead
    subst hxa
    have hlen1 : 1 ≤ (x :: t).length := by simp
    let f : Fin ((x :: t).length - 1 + 1) → V := fun i => (x :: t)[i.1]'(by omega)
    have hinj : Function.Injective f := by
      intro i j hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij)
    have hadj : ∀ i : Fin ((x :: t).length - 1), G.Adj (f i.castSucc) (f i.succ) := by
      intro i
      exact List.isChain_iff_getElem.mp hchain i.1 (by
        have h := i.isLt
        simp only [List.length_cons] at h ⊢
        omega)
    have hsub' : ∀ i, f i ∈ C := by
      intro i
      exact hsub _ (List.getElem_mem (by
        have h := i.isLt
        simp only [List.length_cons] at h ⊢
        omega))
    have hcard : (x :: t).length - 1 + 1 = C.card := by omega
    have h0 : f 0 = x := by simp [f]
    exact hamFromStart_of_body C f hinj hadj hsub' hcard h0

/-! ## 2. Four-point endpoint lemmas -/

/-- If u is a leaf of the 4-set M (in degC), the two remaining vertices are mutually
adjacent and u starts a Hamilton path of M. -/
lemma four_good_of_leaf (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V) (hcard : M.card = 4)
    (u v : V) (hu : u ∈ M) (hv : v ∈ M) (huv : u ≠ v)
    (hdu : degC G M u = 1) (hdv : 1 ≤ degC G M v)
    (hrest : ∀ z ∈ M, z ≠ u → z ≠ v → 2 ≤ degC G M z) :
    HamFromStart G M u := by
  classical
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hdu : (G.neighborFinset u ∩ M).card = 1)
  have hwN : w ∈ G.neighborFinset u ∩ M := by rw [hw]; simp
  obtain ⟨hwN', hwM⟩ := Finset.mem_inter.mp hwN
  have huw : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp hwN'
  have hwu : w ≠ u := by intro h; rw [h] at huw; exact G.loopless.irrefl u huw
  have hadj_u : ∀ z ∈ M, G.Adj u z → z = w := by
    intro z hzM huz
    have hz : z ∈ G.neighborFinset u ∩ M := by
      simp [SimpleGraph.mem_neighborFinset, huz, hzM]
    rw [hw] at hz
    simpa using hz
  have hwM' : w ∈ M.erase u := Finset.mem_erase.mpr ⟨hwu, hwM⟩
  have hAcard : ((M.erase u).erase w).card = 2 := by
    rw [Finset.card_erase_of_mem hwM', Finset.card_erase_of_mem hu, hcard]
  have hmemA : ∀ z ∈ (M.erase u).erase w, z ∈ M ∧ z ≠ u ∧ z ≠ w := by
    intro z hz
    obtain ⟨hzw, hz'⟩ := Finset.mem_erase.mp hz
    obtain ⟨hzu, hzM⟩ := Finset.mem_erase.mp hz'
    exact ⟨hzM, hzu, hzw⟩
  by_cases hwv : w = v
  · subst hwv
    obtain ⟨a, b, hab, hAb⟩ := Finset.card_eq_two.mp hAcard
    have haA : a ∈ (M.erase u).erase w := by rw [hAb]; simp
    have hbA : b ∈ (M.erase u).erase w := by rw [hAb]; simp
    obtain ⟨haM, hau, haw⟩ := hmemA a haA
    obtain ⟨hbM, hbu, hbw⟩ := hmemA b hbA
    have hsub : G.neighborFinset a ∩ M ⊆ {w, b} := by
      intro y hy
      obtain ⟨hyN, hyM⟩ := Finset.mem_inter.mp hy
      have hay : G.Adj a y := (SimpleGraph.mem_neighborFinset G a y).mp hyN
      have hya : y ≠ a := fun h => by rw [h] at hay; exact G.loopless.irrefl a hay
      by_cases hyu : y = u
      · subst hyu
        exact absurd (hadj_u a haM hay.symm) haw
      · by_cases hyw : y = w
        · rw [hyw]; exact Finset.mem_insert_self _ _
        · have hyA : y ∈ (M.erase u).erase w :=
            Finset.mem_erase.mpr ⟨hyw, Finset.mem_erase.mpr ⟨hyu, hyM⟩⟩
          have hyab : y = a ∨ y = b := by
            have : y ∈ ({a, b} : Finset V) := by rwa [hAb] at hyA
            simpa using this
          rcases hyab with h | h
          · exact absurd h hya
          · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have hcardpair : ({w, b} : Finset V).card = 2 := Finset.card_pair hbw.symm
    have heq : G.neighborFinset a ∩ M = {w, b} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcardpair]; exact hrest a haM hau haw)
    have hawA : G.Adj a w := by
      have hmem : w ∈ G.neighborFinset a ∩ M := by rw [heq]; simp
      exact (SimpleGraph.mem_neighborFinset G a w).mp (Finset.mem_inter.mp hmem).1
    have habA : G.Adj a b := by
      have hmem : b ∈ G.neighborFinset a ∩ M := by rw [heq]; simp
      exact (SimpleGraph.mem_neighborFinset G a b).mp (Finset.mem_inter.mp hmem).1
    have hch := chain4 huw hawA.symm habA
    have hnd := nodup4 (a := u) (b := w) (c := a) (d := b) hwu.symm hau.symm hbu.symm (Ne.symm haw) (Ne.symm hbw) hab
    have hsubL : ∀ x ∈ ([u, w, a, b] : List V), x ∈ M := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hu
      · exact hwM
      · exact haM
      · exact hbM
    exact hamFromStart_of_list G M [u, w, a, b] hnd hch hsubL
      (by simp only [List.length_cons, List.length_nil]; omega) rfl
  · have hvA : v ∈ (M.erase u).erase w :=
      Finset.mem_erase.mpr ⟨Ne.symm hwv, Finset.mem_erase.mpr ⟨huv.symm, hv⟩⟩
    have hc1 : (((M.erase u).erase w).erase v).card = 1 := by
      rw [Finset.card_erase_of_mem hvA, hAcard]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc1
    have hz' : z ∈ ((M.erase u).erase w).erase v := by rw [hz]; simp
    obtain ⟨hzv, hzA⟩ := Finset.mem_erase.mp hz'
    obtain ⟨hzM, hzu, hzw⟩ := hmemA z hzA
    have hsub : G.neighborFinset z ∩ M ⊆ {v, w} := by
      intro y hy
      obtain ⟨hyN, hyM⟩ := Finset.mem_inter.mp hy
      have hzy : G.Adj z y := (SimpleGraph.mem_neighborFinset G z y).mp hyN
      have hyz : y ≠ z := fun h => by rw [h] at hzy; exact G.loopless.irrefl z hzy
      by_cases hyu : y = u
      · subst hyu
        exact absurd (hadj_u z hzM hzy.symm) hzw
      · by_cases hyw : y = w
        · rw [hyw]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
        · have hyA : y ∈ (M.erase u).erase w :=
            Finset.mem_erase.mpr ⟨hyw, Finset.mem_erase.mpr ⟨hyu, hyM⟩⟩
          have hyv : y = v := by
            by_contra hnev
            have hmem : y ∈ ((M.erase u).erase w).erase v :=
              Finset.mem_erase.mpr ⟨hnev, hyA⟩
            rw [hz] at hmem
            exact hyz (by simpa using hmem)
          rw [hyv]; exact Finset.mem_insert_self _ _
    have hcardpair : ({v, w} : Finset V).card = 2 := Finset.card_pair (Ne.symm hwv)
    have heq : G.neighborFinset z ∩ M = {v, w} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcardpair]; exact hrest z hzM hzu hzv)
    have hzvA : G.Adj z v := by
      have hmem : v ∈ G.neighborFinset z ∩ M := by rw [heq]; simp
      exact (SimpleGraph.mem_neighborFinset G z v).mp (Finset.mem_inter.mp hmem).1
    have hzwA : G.Adj z w := by
      have hmem : w ∈ G.neighborFinset z ∩ M := by rw [heq]; simp
      exact (SimpleGraph.mem_neighborFinset G z w).mp (Finset.mem_inter.mp hmem).1
    have hch := chain4 huw hzwA.symm hzvA
    have hnd := nodup4 (a := u) (b := w) (c := z) (d := v) hwu.symm hzu.symm huv (Ne.symm hzw) hwv hzv
    have hsubL : ∀ x ∈ ([u, w, z, v] : List V), x ∈ M := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hu
      · exact hwM
      · exact hzM
      · exact hv
    exact hamFromStart_of_list G M [u, w, z, v] hnd hch hsubL
      (by simp only [List.length_cons, List.length_nil]; omega) rfl

/-- **T4a**: in a 4-set, if u ≠ v and every other vertex has degC ≥ 2, then u or 
starts a Hamilton path. -/
lemma four_good_or_good (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V) (hcard : M.card = 4)
    (u v : V) (hu : u ∈ M) (hv : v ∈ M) (huv : u ≠ v)
    (hdu : 1 ≤ degC G M u) (hdv : 1 ≤ degC G M v)
    (hrest : ∀ z ∈ M, z ≠ u → z ≠ v → 2 ≤ degC G M z) :
    HamFromStart G M u ∨ HamFromStart G M v := by
  by_cases h2 : 2 ≤ degC G M u ∧ 2 ≤ degC G M v
  · left
    exact hamFromStart_of_card_four G M hcard (fun z hz => by
      by_cases hzu : z = u
      · subst hzu; exact h2.1
      · by_cases hzv : z = v
        · subst hzv; exact h2.2
        · exact hrest z hz hzu hzv) u hu
  · have h1 : degC G M u = 1 ∨ degC G M v = 1 := by omega
    rcases h1 with h1 | h1
    · exact Or.inl (four_good_of_leaf G M hcard u v hu hv huv h1 hdv hrest)
    · exact (Or.inl (four_good_of_leaf G M hcard v u hv hu huv.symm h1 hdu
        (fun z hz hzv hzu => hrest z hz hzu hzv))).symm

/-- **T4c**: in a 4-set, any vertex with degC ≥ 1 whose three companions have degC ≥ 2
starts a Hamilton path. -/
lemma four_good_of_deg1 (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V) (hcard : M.card = 4)
    (q : V) (hq : q ∈ M) (hdq : 1 ≤ degC G M q)
    (hrest : ∀ z ∈ M, z ≠ q → 2 ≤ degC G M z) :
    HamFromStart G M q := by
  classical
  by_cases h2 : 2 ≤ degC G M q
  · exact hamFromStart_of_card_four G M hcard (fun z hz => by
      by_cases hzq : z = q
      · subst hzq; exact h2
      · exact hrest z hz hzq) q hq
  · have hdq1 : degC G M q = 1 := by omega
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (hdq1 : (G.neighborFinset q ∩ M).card = 1)
    have hrN : r ∈ G.neighborFinset q ∩ M := by rw [hr]; simp
    obtain ⟨hrN', hrM⟩ := Finset.mem_inter.mp hrN
    have hqr : G.Adj q r := (SimpleGraph.mem_neighborFinset G q r).mp hrN'
    have hrq : r ≠ q := by intro h; rw [h] at hqr; exact G.loopless.irrefl q hqr
    have hadj_q : ∀ z ∈ M, G.Adj q z → z = r := by
      intro z hzM hqz
      have hz : z ∈ G.neighborFinset q ∩ M := by
        simp [SimpleGraph.mem_neighborFinset, hqz, hzM]
      rw [hr] at hz
      simpa using hz
    have hrM' : r ∈ M.erase q := Finset.mem_erase.mpr ⟨hrq, hrM⟩
    have hBcard : (M.erase q).card = 3 := by rw [Finset.card_erase_of_mem hq, hcard]
    have hc2 : ((M.erase q).erase r).card = 2 := by
      rw [Finset.card_erase_of_mem hrM', hBcard]
    obtain ⟨x, y, hxy, hxyA⟩ := Finset.card_eq_two.mp hc2
    have hmemB : ∀ z ∈ (M.erase q).erase r, z ∈ M ∧ z ≠ q ∧ z ≠ r := by
      intro z hz
      obtain ⟨hzr, hz'⟩ := Finset.mem_erase.mp hz
      obtain ⟨hzq, hzM⟩ := Finset.mem_erase.mp hz'
      exact ⟨hzM, hzq, hzr⟩
    have hxA : x ∈ (M.erase q).erase r := by rw [hxyA]; simp
    have hyA : y ∈ (M.erase q).erase r := by rw [hxyA]; simp
    obtain ⟨hxM, hxq, hxr⟩ := hmemB x hxA
    obtain ⟨hyM, hyq, hyr⟩ := hmemB y hyA
    have hsub : G.neighborFinset x ∩ M ⊆ {r, y} := by
      intro z hz
      obtain ⟨hzN, hzM⟩ := Finset.mem_inter.mp hz
      have hxz : G.Adj x z := (SimpleGraph.mem_neighborFinset G x z).mp hzN
      have hzx : z ≠ x := fun h => by rw [h] at hxz; exact G.loopless.irrefl x hxz
      by_cases hzq : z = q
      · exfalso; subst hzq; exact hxr (hadj_q x hxM hxz.symm)
      · by_cases hzr : z = r
        · rw [hzr]; exact Finset.mem_insert_self _ _
        · by_cases hzy : z = y
          · rw [hzy]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
          · exfalso
            have hmem : z ∈ (M.erase q).erase r :=
              Finset.mem_erase.mpr ⟨hzr, Finset.mem_erase.mpr ⟨hzq, hzM⟩⟩
            have : z = x ∨ z = y := by
              have h1 : z ∈ ({x, y} : Finset V) := by rwa [hxyA] at hmem
              simpa using h1
            rcases this with h | h
            · exact hzx h
            · exact hzy h
    have hcardpair : ({r, y} : Finset V).card = 2 := Finset.card_pair hyr.symm
    have heq : G.neighborFinset x ∩ M = {r, y} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcardpair]; exact hrest x hxM hxq)
    have hxrA : G.Adj x r := by
      have hmem : r ∈ G.neighborFinset x ∩ M := by rw [heq]; simp
      exact (SimpleGraph.mem_neighborFinset G x r).mp (Finset.mem_inter.mp hmem).1
    have hxyA' : G.Adj x y := by
      have hmem : y ∈ G.neighborFinset x ∩ M := by rw [heq]; simp
      exact (SimpleGraph.mem_neighborFinset G x y).mp (Finset.mem_inter.mp hmem).1
    have hch := chain4 hqr hxrA.symm hxyA'
    have hnd := nodup4 (a := q) (b := r) (c := x) (d := y) hrq.symm hxq.symm hyq.symm (Ne.symm hxr) (Ne.symm hyr) hxy
    have hsubL : ∀ z ∈ ([q, r, x, y] : List V), z ∈ M := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hq
      · exact hrM
      · exact hxM
      · exact hyM
    exact hamFromStart_of_list G M [q, r, x, y] hnd hch hsubL
      (by simp only [List.length_cons, List.length_nil]; omega) rfl


/-- **T4b**: the deficit-budget 4-point lemma. -/
lemma four_good_of_budget (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V) (hcard : M.card = 4)
    (w q : V) (hw : w ∈ M) (hq : q ∈ M) (hwq : w ≠ q)
    (hdw : 1 ≤ degC G M w) (hdq : 1 ≤ degC G M q)
    (hrest : ∀ z ∈ M, z ≠ w → z ≠ q → 2 ≤ degC G M z)
    (hcnt : (M.filter (fun z => z ≠ w ∧ z ≠ q ∧ degC G M z = 2)).card
        + (if degC G M w = 1 then 1 else 0) ≤ 1) :
    HamFromStart G M w := by
  classical
  have hdegu : ∀ u : V, degC G M u = (G.neighborFinset u ∩ M).card := fun u => rfl
  by_cases h2 : 2 ≤ degC G M w ∧ 2 ≤ degC G M q
  · exact hamFromStart_of_card_four G M hcard (fun z hz => by
      by_cases hzw : z = w
      · subst hzw; exact h2.1
      · by_cases hzq : z = q
        · subst hzq; exact h2.2
        · exact hrest z hz hzw hzq) w hw
  · have hc2 : ((M.erase w).erase q).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwq.symm, hq⟩),
        Finset.card_erase_of_mem hw, hcard]
    have hmemA : ∀ z ∈ (M.erase w).erase q, z ∈ M ∧ z ≠ w ∧ z ≠ q := by
      intro z hz
      obtain ⟨hzq', hz'⟩ := Finset.mem_erase.mp hz
      obtain ⟨hzw', hzM'⟩ := Finset.mem_erase.mp hz'
      exact ⟨hzM', hzw', hzq'⟩
    by_cases hd1 : degC G M q = 1
    · obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (hd1 : (G.neighborFinset q ∩ M).card = 1)
      have hrN : r ∈ G.neighborFinset q ∩ M := by rw [hr]; simp
      obtain ⟨hrN', hrM⟩ := Finset.mem_inter.mp hrN
      have hqr : G.Adj q r := (SimpleGraph.mem_neighborFinset G q r).mp hrN'
      have hrq : r ≠ q := by intro h; rw [h] at hqr; exact G.loopless.irrefl q hqr
      have hadj_q : ∀ z ∈ M, G.Adj q z → z = r := by
        intro z hzM hqz
        have hz : z ∈ G.neighborFinset q ∩ M := by
          simp [SimpleGraph.mem_neighborFinset, hqz, hzM]
        rw [hr] at hz
        simpa using hz
      by_cases hrw : r = w
      · exfalso
        have hadj_q' : ∀ z ∈ M, G.Adj q z → z = w := fun z hzM hqz => hrw ▸ hadj_q z hzM hqz
        obtain ⟨a, b, hab, hAb⟩ := Finset.card_eq_two.mp hc2
        have haA : a ∈ (M.erase w).erase q := by rw [hAb]; simp
        have hbA : b ∈ (M.erase w).erase q := by rw [hAb]; simp
        obtain ⟨haM, haw, haq⟩ := hmemA a haA
        obtain ⟨hbM, hbw, hbq⟩ := hmemA b hbA
        have hs : G.neighborFinset a ∩ M ⊆ {w, b} := by
          intro y hy
          obtain ⟨hyN, hyM⟩ := Finset.mem_inter.mp hy
          have hay : G.Adj a y := (SimpleGraph.mem_neighborFinset G a y).mp hyN
          have hya : y ≠ a := fun h => by rw [h] at hay; exact G.loopless.irrefl a hay
          by_cases hyq : y = q
          · exact absurd (hadj_q' a haM (hyq ▸ hay).symm) haw
          · by_cases hyw : y = w
            · rw [hyw]; exact Finset.mem_insert_self _ _
            · have hyA : y ∈ (M.erase w).erase q :=
                Finset.mem_erase.mpr ⟨hyq, Finset.mem_erase.mpr ⟨hyw, hyM⟩⟩
              have h1 : y ∈ ({a, b} : Finset V) := by rwa [hAb] at hyA
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1
              rcases h1 with h | h
              · exact absurd h hya
              · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        have hcardpair : ({w, b} : Finset V).card = 2 := Finset.card_pair (Ne.symm hbw)
        have heq : G.neighborFinset a ∩ M = {w, b} :=
          Finset.eq_of_subset_of_card_le hs (by rw [hcardpair]; exact hrest a haM haw haq)
        have hda2 : degC G M a = 2 := by rw [hdegu a, heq, hcardpair]
        have hs' : G.neighborFinset b ∩ M ⊆ {w, a} := by
          intro y hy
          obtain ⟨hyN, hyM⟩ := Finset.mem_inter.mp hy
          have hby : G.Adj b y := (SimpleGraph.mem_neighborFinset G b y).mp hyN
          have hyb : y ≠ b := fun h => by rw [h] at hby; exact G.loopless.irrefl b hby
          by_cases hyq : y = q
          · exact absurd (hadj_q' b hbM (hyq ▸ hby).symm) hbw
          · by_cases hyw : y = w
            · rw [hyw]; exact Finset.mem_insert_self _ _
            · have hyA : y ∈ (M.erase w).erase q :=
                Finset.mem_erase.mpr ⟨hyq, Finset.mem_erase.mpr ⟨hyw, hyM⟩⟩
              have h1 : y ∈ ({a, b} : Finset V) := by rwa [hAb] at hyA
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1
              rcases h1 with h | h
              · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self a)
              · exact absurd h hyb
        have hcardpair' : ({w, a} : Finset V).card = 2 := Finset.card_pair (Ne.symm haw)
        have heq' : G.neighborFinset b ∩ M = {w, a} :=
          Finset.eq_of_subset_of_card_le hs' (by rw [hcardpair']; exact hrest b hbM hbw hbq)
        have hdb2 : degC G M b = 2 := by rw [hdegu b, heq', hcardpair']
        have hsubf : ({a, b} : Finset V) ⊆
            M.filter (fun z => z ≠ w ∧ z ≠ q ∧ degC G M z = 2) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨haM, haw, haq, hda2⟩
          · exact Finset.mem_filter.mpr ⟨hbM, hbw, hbq, hdb2⟩
        have hge2 : 2 ≤ (M.filter (fun z => z ≠ w ∧ z ≠ q ∧ degC G M z = 2)).card := by
          calc (2 : ℕ) = ({a, b} : Finset V).card := (Finset.card_pair hab).symm
            _ ≤ _ := Finset.card_le_card hsubf
        omega
      · have hrA : r ∈ (M.erase w).erase q :=
          Finset.mem_erase.mpr ⟨hrq, Finset.mem_erase.mpr ⟨hrw, hrM⟩⟩
        have hc1 : (((M.erase w).erase q).erase r).card = 1 := by
          rw [Finset.card_erase_of_mem hrA, hc2]
        obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hc1
        have htmem : t ∈ (((M.erase w).erase q).erase r) := by rw [ht]; simp
        obtain ⟨htr, ht'⟩ := Finset.mem_erase.mp htmem
        obtain ⟨htq, ht''⟩ := Finset.mem_erase.mp ht'
        obtain ⟨htw, htM⟩ := Finset.mem_erase.mp ht''
        have hdt : 2 ≤ degC G M t := hrest t htM htw htq
        have hs : G.neighborFinset t ∩ M ⊆ {w, r} := by
          intro y hy
          obtain ⟨hyN, hyM⟩ := Finset.mem_inter.mp hy
          have hty : G.Adj t y := (SimpleGraph.mem_neighborFinset G t y).mp hyN
          have hyt : y ≠ t := fun h => by rw [h] at hty; exact G.loopless.irrefl t hty
          by_cases hyq : y = q
          · exfalso; subst hyq; exact htr (hadj_q t htM hty.symm)
          · by_cases hyw : y = w
            · rw [hyw]; exact Finset.mem_insert_self _ _
            · by_cases hyr : y = r
              · rw [hyr]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self r)
              · exfalso
                have hmem : y ∈ (((M.erase w).erase q).erase r) :=
                  Finset.mem_erase.mpr ⟨hyr, Finset.mem_erase.mpr ⟨hyq,
                    Finset.mem_erase.mpr ⟨hyw, hyM⟩⟩⟩
                rw [ht] at hmem
                exact hyt (by simpa using hmem)
        have hcardpair : ({w, r} : Finset V).card = 2 := Finset.card_pair (Ne.symm hrw)
        have heq : G.neighborFinset t ∩ M = {w, r} :=
          Finset.eq_of_subset_of_card_le hs (by rw [hcardpair]; exact hdt)
        have htw' : G.Adj t w := by
          have hmem : w ∈ G.neighborFinset t ∩ M := by rw [heq]; simp
          exact (SimpleGraph.mem_neighborFinset G t w).mp (Finset.mem_inter.mp hmem).1
        have htr' : G.Adj t r := by
          have hmem : r ∈ G.neighborFinset t ∩ M := by rw [heq]; simp
          exact (SimpleGraph.mem_neighborFinset G t r).mp (Finset.mem_inter.mp hmem).1
        have hch := chain4 (a := w) (b := t) (c := r) (d := q) htw'.symm htr' hqr.symm
        have hnd := nodup4 (a := w) (b := t) (c := r) (d := q) (Ne.symm htw) (Ne.symm hrw) hwq
          htr htq hrq
        have hsubL : ∀ z ∈ ([w, t, r, q] : List V), z ∈ M := by
          intro z hz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact hw
          · exact htM
          · exact hrM
          · exact hq
        exact hamFromStart_of_list G M [w, t, r, q] hnd hch hsubL
          (by simp only [List.length_cons, List.length_nil]; omega) rfl
    · have hdw1 : degC G M w = 1 := by omega
      obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (hdw1 : (G.neighborFinset w ∩ M).card = 1)
      have hrN : r ∈ G.neighborFinset w ∩ M := by rw [hr]; simp
      obtain ⟨hrN', hrM⟩ := Finset.mem_inter.mp hrN
      have hwr : G.Adj w r := (SimpleGraph.mem_neighborFinset G w r).mp hrN'
      have hrw : r ≠ w := by intro h; rw [h] at hwr; exact G.loopless.irrefl w hwr
      have hadj_w : ∀ z ∈ M, G.Adj w z → z = r := by
        intro z hzM hwz
        have hz : z ∈ G.neighborFinset w ∩ M := by
          simp [SimpleGraph.mem_neighborFinset, hwz, hzM]
        rw [hr] at hz
        simpa using hz
      have hf0 : (M.filter (fun z => z ≠ w ∧ z ≠ q ∧ degC G M z = 2)).card = 0 := by
        have h := hcnt
        rw [if_pos hdw1] at h
        omega
      have hnot2 : ∀ z ∈ M, z ≠ w → z ≠ q → degC G M z ≠ 2 := by
        intro z hzM hzw hzq hd
        have hmem : z ∈ M.filter (fun z => z ≠ w ∧ z ≠ q ∧ degC G M z = 2) :=
          Finset.mem_filter.mpr ⟨hzM, hzw, hzq, hd⟩
        have hpos : 0 < (M.filter (fun z => z ≠ w ∧ z ≠ q ∧ degC G M z = 2)).card :=
          Finset.card_pos.mpr ⟨z, hmem⟩
        omega
      obtain ⟨a, b, hab, hAb⟩ := Finset.card_eq_two.mp hc2
      have haA : a ∈ (M.erase w).erase q := by rw [hAb]; simp
      have hbA : b ∈ (M.erase w).erase q := by rw [hAb]; simp
      obtain ⟨haM, haw, haq⟩ := hmemA a haA
      obtain ⟨hbM, hbw, hbq⟩ := hmemA b hbA
      have hda3 : 3 ≤ degC G M a := by
        have h1 := hrest a haM haw haq
        have h2 := hnot2 a haM haw haq
        omega
      have hs : G.neighborFinset a ∩ M ⊆ {w, q, b} := by
        intro y hy
        obtain ⟨hyN, hyM⟩ := Finset.mem_inter.mp hy
        have hay : G.Adj a y := (SimpleGraph.mem_neighborFinset G a y).mp hyN
        have hya : y ≠ a := fun h => by rw [h] at hay; exact G.loopless.irrefl a hay
        by_cases hyw : y = w
        · rw [hyw]; exact Finset.mem_insert_self _ _
        · by_cases hyq : y = q
          · rw [hyq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · have hyA : y ∈ (M.erase w).erase q :=
              Finset.mem_erase.mpr ⟨hyq, Finset.mem_erase.mpr ⟨hyw, hyM⟩⟩
            have h1 : y ∈ ({a, b} : Finset V) := by rwa [hAb] at hyA
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1 with h | h
            · exact absurd h hya
            · rw [h]
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      have hcard3 : ({w, q, b} : Finset V).card = 3 := by
        have h1 : ({w, q, b} : Finset V) = insert b {w, q} := by
          ext z
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl) <;> simp
        rw [h1, Finset.card_insert_of_notMem (by simp [hbw, hbq]), Finset.card_pair hwq]
      have heq : G.neighborFinset a ∩ M = {w, q, b} :=
        Finset.eq_of_subset_of_card_le hs (by rw [hcard3]; exact hda3)
      have haw' : G.Adj a w := by
        have hmem : w ∈ G.neighborFinset a ∩ M := by rw [heq]; simp
        exact (SimpleGraph.mem_neighborFinset G a w).mp (Finset.mem_inter.mp hmem).1
      have har : a = r := hadj_w a haM haw'.symm
      have hdb3 : 3 ≤ degC G M b := by
        have h1 := hrest b hbM hbw hbq
        have h2 := hnot2 b hbM hbw hbq
        omega
      have hs' : G.neighborFinset b ∩ M ⊆ {w, q, a} := by
        intro y hy
        obtain ⟨hyN, hyM⟩ := Finset.mem_inter.mp hy
        have hby : G.Adj b y := (SimpleGraph.mem_neighborFinset G b y).mp hyN
        have hyb : y ≠ b := fun h => by rw [h] at hby; exact G.loopless.irrefl b hby
        by_cases hyw : y = w
        · rw [hyw]; exact Finset.mem_insert_self _ _
        · by_cases hyq : y = q
          · rw [hyq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · have hyA : y ∈ (M.erase w).erase q :=
              Finset.mem_erase.mpr ⟨hyq, Finset.mem_erase.mpr ⟨hyw, hyM⟩⟩
            have h1 : y ∈ ({a, b} : Finset V) := by rwa [hAb] at hyA
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1 with h | h
            · rw [h]
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self a))
            · exact absurd h hyb
      have hcard3' : ({w, q, a} : Finset V).card = 3 := by
        have h1 : ({w, q, a} : Finset V) = insert a {w, q} := by
          ext z
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl) <;> simp
        rw [h1, Finset.card_insert_of_notMem (by simp [haw, haq]), Finset.card_pair hwq]
      have heq' : G.neighborFinset b ∩ M = {w, q, a} :=
        Finset.eq_of_subset_of_card_le hs' (by rw [hcard3']; exact hdb3)
      have hbw' : G.Adj b w := by
        have hmem : w ∈ G.neighborFinset b ∩ M := by rw [heq']; simp
        exact (SimpleGraph.mem_neighborFinset G b w).mp (Finset.mem_inter.mp hmem).1
      have hbr : b = r := hadj_w b hbM hbw'.symm
      exact absurd (har.trans hbr.symm) hab

/-! ## 3. Five-point endpoint lemmas -/

/-- **O1''**: in a connected 5-set with degC ≥ 2 everywhere, every vertex of degC = 2
starts a Hamilton path. -/
lemma five_deg2_good (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) (hcard : L.card = 5)
    (hmin : ∀ z ∈ L, 2 ≤ degC G L z) (z : V) (hz : z ∈ L) (hz2 : degC G L z = 2) :
    HamFromStart G L z := by
  classical
  obtain ⟨u, v, huv, hN⟩ := Finset.card_eq_two.mp (hz2 : (G.neighborFinset z ∩ L).card = 2)
  have huN : u ∈ G.neighborFinset z ∩ L := by rw [hN]; simp
  have hvN : v ∈ G.neighborFinset z ∩ L := by rw [hN]; simp
  obtain ⟨huN', huL⟩ := Finset.mem_inter.mp huN
  obtain ⟨hvN', hvL⟩ := Finset.mem_inter.mp hvN
  have hzu : G.Adj z u := (SimpleGraph.mem_neighborFinset G z u).mp huN'
  have hzv : G.Adj z v := (SimpleGraph.mem_neighborFinset G z v).mp hvN'
  have huz : u ≠ z := by intro h; rw [h] at hzu; exact G.loopless.irrefl z hzu
  have hvz : v ≠ z := by intro h; rw [h] at hzv; exact G.loopless.irrefl z hzv
  have hMu : degC G (L.erase z) u = degC G L u - 1 := degC_erase_eq_sub L hz hzu.symm
  have hMv : degC G (L.erase z) v = degC G L v - 1 := degC_erase_eq_sub L hz hzv.symm
  have huM : u ∈ L.erase z := Finset.mem_erase.mpr ⟨huz, huL⟩
  have hvM : v ∈ L.erase z := Finset.mem_erase.mpr ⟨hvz, hvL⟩
  have hrest : ∀ w ∈ L.erase z, w ≠ u → w ≠ v → 2 ≤ degC G (L.erase z) w := by
    intro w hw hwu hwv
    obtain ⟨hwz, hwL⟩ := Finset.mem_erase.mp hw
    have hnaz : ¬ G.Adj w z := by
      intro hadj
      have hmem : w ∈ G.neighborFinset z ∩ L := by
        simp [SimpleGraph.mem_neighborFinset, hadj.symm, hwL]
      rw [hN] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact hwu h
      · exact hwv h
    rw [degC_erase_eq L hnaz]
    exact hmin w hwL
  have hcardM : (L.erase z).card = 4 := by rw [Finset.card_erase_of_mem hz, hcard]
  have hdu : 1 ≤ degC G (L.erase z) u := by rw [hMu]; have := hmin u huL; omega
  have hdv : 1 ≤ degC G (L.erase z) v := by rw [hMv]; have := hmin v hvL; omega
  rcases four_good_or_good G (L.erase z) hcardM u v huM hvM huv hdu hdv hrest with h | h
  · exact hamFromStart_prepend_gen L z u (by omega) hz hzu h
  · exact hamFromStart_prepend_gen L z v (by omega) hz hzv h

/-- Extract an adjacency from an explicit equality of neighbourhoods. -/
lemma adj_of_inter_eq {G : SimpleGraph V} [DecidableRel G.Adj] {B A : Finset V} {a b : V}
    (h : G.neighborFinset a ∩ B = A) (hb : b ∈ A) : G.Adj a b := by
  rw [← h] at hb
  exact (SimpleGraph.mem_neighborFinset G a b).mp (Finset.mem_inter.mp hb).1

lemma mem_nbhd_inter {G : SimpleGraph V} [DecidableRel G.Adj] {B : Finset V} {a b : V}
    (hadj : G.Adj a b) (hb : b ∈ B) : b ∈ G.neighborFinset a ∩ B :=
  Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G a b).mpr hadj, hb⟩

/-- A `P_3` core `x - m - y` with `x ≁ y`, together with two non-adjacent vertices `u, v` of
`degC = 2` and `degC ≥ 3` on the core, is impossible: `m` would have `degC ≤ 2`. -/
lemma five_p3_two_deg2_false (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V)
    (x m y u v : V)
    (hmem : ∀ z ∈ L, z = x ∨ z = m ∨ z = y ∨ z = u ∨ z = v)
    (hxL : x ∈ L) (hmL : m ∈ L) (hyL : y ∈ L) (huL : u ∈ L) (hvL : v ∈ L)
    (hxu : x ≠ u) (hxv : x ≠ v) (hmu : m ≠ u) (hmv : m ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (hxm : x ≠ m) (hmy : m ≠ y) (hxy : x ≠ y) (huv : u ≠ v)
    (hdu : degC G L u = 2) (hdv : degC G L v = 2) (hna : ¬ G.Adj u v)
    (hdx : 3 ≤ degC G L x) (hdm : 3 ≤ degC G L m) (hdy : 3 ≤ degC G L y)
    (hxm' : G.Adj x m) (hmy' : G.Adj m y) (hnxy : ¬ G.Adj x y) :
    False := by
  classical
  have hcard3 : ({m, u, v} : Finset V).card = 3 := by
    have h1 : ({m, u, v} : Finset V) = insert m {u, v} := rfl
    rw [h1, Finset.card_insert_of_notMem (by simp [hmu, hmv]), Finset.card_pair huv]
  have hNx : G.neighborFinset x ∩ L ⊆ {m, u, v} := by
    intro z hz
    obtain ⟨hzN, hzL⟩ := Finset.mem_inter.mp hz
    have hxz : G.Adj x z := (SimpleGraph.mem_neighborFinset G x z).mp hzN
    have hzx : z ≠ x := fun h => by rw [h] at hxz; exact G.loopless.irrefl x hxz
    rcases hmem z hzL with h | h | h | h | h
    · rw [h] at hzx; exact absurd rfl hzx
    · rw [h]; simp
    · rw [h] at hxz; exact absurd hxz hnxy
    · rw [h]; simp
    · rw [h]; simp
  have hNxeq : G.neighborFinset x ∩ L = {m, u, v} :=
    Finset.eq_of_subset_of_card_le hNx (by rw [hcard3]; exact hdx)
  have hxmu : G.Adj x u := adj_of_inter_eq hNxeq (by simp)
  have hxmv : G.Adj x v := adj_of_inter_eq hNxeq (by simp)
  have hNy : G.neighborFinset y ∩ L ⊆ {m, u, v} := by
    intro z hz
    obtain ⟨hzN, hzL⟩ := Finset.mem_inter.mp hz
    have hyz : G.Adj y z := (SimpleGraph.mem_neighborFinset G y z).mp hzN
    have hzy : z ≠ y := fun h => by rw [h] at hyz; exact G.loopless.irrefl y hyz
    rcases hmem z hzL with h | h | h | h | h
    · rw [h] at hyz; exact absurd hyz.symm hnxy
    · rw [h]; simp
    · rw [h] at hzy; exact absurd rfl hzy
    · rw [h]; simp
    · rw [h]; simp
  have hNyeq : G.neighborFinset y ∩ L = {m, u, v} :=
    Finset.eq_of_subset_of_card_le hNy (by rw [hcard3]; exact hdy)
  have hymu : G.Adj y u := adj_of_inter_eq hNyeq (by simp)
  have hymv : G.Adj y v := adj_of_inter_eq hNyeq (by simp)
  have hNucard : ({x, y} : Finset V).card = 2 := Finset.card_pair hxy
  have hNusub : ({x, y} : Finset V) ⊆ G.neighborFinset u ∩ L := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_nbhd_inter hxmu.symm hxL
    · exact mem_nbhd_inter hymu.symm hyL
  have hNueq : G.neighborFinset u ∩ L = {x, y} :=
    (Finset.eq_of_subset_of_card_le hNusub (by rw [hNucard]; exact hdu.le)).symm
  have hNvsub : ({x, y} : Finset V) ⊆ G.neighborFinset v ∩ L := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_nbhd_inter hxmv.symm hxL
    · exact mem_nbhd_inter hymv.symm hyL
  have hNveq : G.neighborFinset v ∩ L = {x, y} :=
    (Finset.eq_of_subset_of_card_le hNvsub (by rw [hNucard]; exact hdv.le)).symm
  have hm_notu : ¬ G.Adj m u := by
    intro hadj
    have h1 : m ∈ G.neighborFinset u ∩ L := mem_nbhd_inter hadj.symm hmL
    rw [hNueq] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h | h
    · exact hxm h.symm
    · exact hmy h
  have hm_notv : ¬ G.Adj m v := by
    intro hadj
    have h1 : m ∈ G.neighborFinset v ∩ L := mem_nbhd_inter hadj.symm hmL
    rw [hNveq] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h | h
    · exact hxm h.symm
    · exact hmy h
  have hNm : G.neighborFinset m ∩ L ⊆ {x, y} := by
    intro z hz
    obtain ⟨hzN, hzL⟩ := Finset.mem_inter.mp hz
    have hmz : G.Adj m z := (SimpleGraph.mem_neighborFinset G m z).mp hzN
    rcases hmem z hzL with h | h | h | h | h
    · rw [h]; simp
    · rw [h] at hmz; exact absurd hmz (G.loopless.irrefl m)
    · rw [h]; simp
    · rw [h] at hmz; exact absurd hmz hm_notu
    · rw [h] at hmz; exact absurd hmz hm_notv
  have hle : (G.neighborFinset m ∩ L).card ≤ 2 := by
    calc (G.neighborFinset m ∩ L).card ≤ ({x, y} : Finset V).card := Finset.card_le_card hNm
      _ = 2 := hNucard
  have hdm' : 3 ≤ (G.neighborFinset m ∩ L).card := hdm
  omega

/-- **L5**: a 5-set with a `degC = 1` vertex `p` (unique neighbour `w`), `degC q ≥ 1` and the
rest `≥ 2`, with at most one `degC = 2` vertex outside `{p,q}`: then `p` or `q` starts a
Hamilton path. -/
lemma five_deg1_good (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) (hcard : L.card = 5)
    (hconn : IsConnectedSet G L) (p q : V) (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q)
    (hdp : degC G L p = 1) (hdq : 1 ≤ degC G L q)
    (hrest : ∀ z ∈ L, z ≠ p → z ≠ q → 2 ≤ degC G L z)
    (hcnt : (L.filter (fun z => z ≠ p ∧ z ≠ q ∧ degC G L z = 2)).card ≤ 1) :
    HamFromStart G L p ∨ HamFromStart G L q := by
  classical
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hdp : (G.neighborFinset p ∩ L).card = 1)
  have hwN : w ∈ G.neighborFinset p ∩ L := by rw [hw]; simp
  obtain ⟨hwN', hwL⟩ := Finset.mem_inter.mp hwN
  have hpw : G.Adj p w := (SimpleGraph.mem_neighborFinset G p w).mp hwN'
  have hwp : w ≠ p := by intro h; rw [h] at hpw; exact G.loopless.irrefl p hpw
  have hconnM : IsConnectedSet G (L.erase p) :=
    isConnectedSet_erase_of_degC_one G L (by omega) hconn p hp hdp
  have hMcard : (L.erase p).card = 4 := by rw [Finset.card_erase_of_mem hp, hcard]
  have hwM : w ∈ L.erase p := Finset.mem_erase.mpr ⟨hwp, hwL⟩
  have hnotadj : ∀ z ∈ L, z ≠ w → ¬ G.Adj z p := by
    intro z hzL hzw hadj
    have hmem : z ∈ G.neighborFinset p ∩ L := by
      simp [SimpleGraph.mem_neighborFinset, hadj.symm, hzL]
    rw [hw] at hmem
    simp only [Finset.mem_singleton] at hmem
    exact hzw hmem
  by_cases hwq : w = q
  · have hqM : q ∈ L.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
    have hdMq : degC G (L.erase p) q = degC G L q - 1 := by
      rw [← hwq]
      exact degC_erase_eq_sub L hp hpw.symm
    have hdMq1 : 1 ≤ degC G (L.erase p) q := by
      obtain ⟨x, hxM, hxq⟩ : ∃ x ∈ L.erase p, x ≠ q := by
        have hpos : 0 < ((L.erase p).erase q).card := by
          rw [Finset.card_erase_of_mem hqM, hMcard]
          norm_num
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        exact ⟨x, Finset.mem_of_mem_erase hx, (Finset.mem_erase.mp hx).1⟩
      obtain ⟨pth, hpth⟩ := hconnM.2 q hqM x hxM
      cases pth with
      | nil => exact absurd rfl hxq
      | @cons _ v _ hadj rest =>
        refine Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
        · exact (SimpleGraph.mem_neighborFinset G q v).mpr hadj
        · exact hpth v (by
            rw [SimpleGraph.Walk.support_cons]
            exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))
    have hrestM : ∀ z ∈ L.erase p, z ≠ q → 2 ≤ degC G (L.erase p) z := by
      intro z hz hzq
      obtain ⟨hzp, hzL⟩ := Finset.mem_erase.mp hz
      rw [degC_erase_eq L (hnotadj z hzL (fun h => hzq (h.trans hwq)))]
      exact hrest z hzL hzp hzq
    exact Or.inl (hamFromStart_prepend_gen L p q (by omega) hp (hwq ▸ hpw)
      (four_good_of_deg1 G (L.erase p) hMcard q hqM hdMq1 hrestM))
  · have hqM : q ∈ L.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
    have hdMw : degC G (L.erase p) w = degC G L w - 1 := degC_erase_eq_sub L hp hpw.symm
    have hdMq : degC G (L.erase p) q = degC G L q :=
      degC_erase_eq L (hnotadj q hq (fun h => hwq h.symm))
    have hdw : 1 ≤ degC G (L.erase p) w := by
      have h1 : 2 ≤ degC G L w := hrest w hwL hwp hwq
      omega
    have hrestM : ∀ z ∈ L.erase p, z ≠ w → z ≠ q → 2 ≤ degC G (L.erase p) z := by
      intro z hz hzw hzq
      obtain ⟨hzp, hzL⟩ := Finset.mem_erase.mp hz
      rw [degC_erase_eq L (hnotadj z hzL hzw)]
      exact hrest z hzL hzp hzq
    have hFsub : (L.erase p).filter (fun z => z ≠ w ∧ z ≠ q ∧ degC G (L.erase p) z = 2)
        ⊆ L.filter (fun z => z ≠ p ∧ z ≠ q ∧ degC G L z = 2) := by
      intro z hz
      obtain ⟨hzM, hzw, hzq, hd2⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzp, hzL⟩ := Finset.mem_erase.mp hzM
      have hdzL : degC G L z = 2 := by
        rw [degC_erase_eq L (hnotadj z hzL hzw)] at hd2
        exact hd2
      exact Finset.mem_filter.mpr ⟨hzL, hzp, hzq, hdzL⟩
    have hcntM : ((L.erase p).filter (fun z => z ≠ w ∧ z ≠ q ∧ degC G (L.erase p) z = 2)).card
        + (if degC G (L.erase p) w = 1 then 1 else 0) ≤ 1 := by
      by_cases hdw2 : degC G (L.erase p) w = 1
      · have hwL2 : degC G L w = 2 := by omega
        have hwF : w ∈ L.filter (fun z => z ≠ p ∧ z ≠ q ∧ degC G L z = 2) :=
          Finset.mem_filter.mpr ⟨hwL, hwp, hwq, hwL2⟩
        have hstep : ((L.erase p).filter (fun z => z ≠ w ∧ z ≠ q ∧ degC G (L.erase p) z = 2)).card
            + 1 ≤ (L.filter (fun z => z ≠ p ∧ z ≠ q ∧ degC G L z = 2)).card := by
          have hdisj : w ∉ (L.erase p).filter (fun z => z ≠ w ∧ z ≠ q ∧ degC G (L.erase p) z = 2) := by
            intro h
            exact (Finset.mem_filter.mp h).2.1 rfl
          have hsub : insert w ((L.erase p).filter (fun z => z ≠ w ∧ z ≠ q ∧ degC G (L.erase p) z = 2))
              ⊆ L.filter (fun z => z ≠ p ∧ z ≠ q ∧ degC G L z = 2) := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hwF
            · exact hFsub hz'
          calc ((L.erase p).filter (fun z => z ≠ w ∧ z ≠ q ∧ degC G (L.erase p) z = 2)).card + 1
              = (insert w ((L.erase p).filter (fun z => z ≠ w ∧ z ≠ q ∧ degC G (L.erase p) z = 2))).card := by
                rw [Finset.card_insert_of_notMem hdisj]
            _ ≤ (L.filter (fun z => z ≠ p ∧ z ≠ q ∧ degC G L z = 2)).card :=
                Finset.card_le_card hsub
        rw [if_pos hdw2]
        omega
      · rw [if_neg hdw2]
        have : ((L.erase p).filter (fun z => z ≠ w ∧ z ≠ q ∧ degC G (L.erase p) z = 2)).card
            ≤ (L.filter (fun z => z ≠ p ∧ z ≠ q ∧ degC G L z = 2)).card :=
          Finset.card_le_card hFsub
        omega
    exact Or.inl (hamFromStart_prepend_gen L p w (by omega) hp hpw
      (four_good_of_budget G (L.erase p) hMcard w q hwM hqM hwq hdw (by omega) hrestM hcntM))

/-- **L5' core**: a 5-set whose only vertices of `degC ≤ 2` are two non-adjacent vertices
`u, v` of `degC = 2` (all others `degC ≥ 3`) is Hamiltonian. -/
lemma five_ham_cycle_two_deg2 (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V)
    (hcard : L.card = 5) (u v : V) (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v)
    (hdu : degC G L u = 2) (hdv : degC G L v = 2) (hnauv : ¬ G.Adj u v)
    (hrest : ∀ z ∈ L, z ≠ u → z ≠ v → 3 ≤ degC G L z) :
    ∃ f : Fin 5 → V, Function.Injective f ∧ (∀ i, f i ∈ L) ∧
      ∀ i : Fin 5, G.Adj (f i) (f ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩) := by
  classical
  have hdu' : (G.neighborFinset u ∩ L).card = 2 := hdu
  have hdv' : (G.neighborFinset v ∩ L).card = 2 := hdv
  have hvLu : v ∈ L.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
  have hAcard : ((L.erase u).erase v).card = 3 := by
    rw [Finset.card_erase_of_mem hvLu, Finset.card_erase_of_mem hu, hcard]
  obtain ⟨a, b, c, hab, hac, hbc, hA⟩ := Finset.card_eq_three.mp hAcard
  have hLA : L = insert u (insert v ((L.erase u).erase v)) := by
    rw [Finset.insert_erase hvLu, Finset.insert_erase hu]
  have hmemA : ∀ z, z ∈ ({a, b, c} : Finset V) → z ∈ L ∧ z ≠ u ∧ z ≠ v := by
    intro z hz
    rw [← hA] at hz
    obtain ⟨hzv, hz'⟩ := Finset.mem_erase.mp hz
    obtain ⟨hzu, hzL⟩ := Finset.mem_erase.mp hz'
    exact ⟨hzL, hzu, hzv⟩
  have hmemS : ∀ z ∈ L, z ∈ ({a, b, c, u, v} : Finset V) := by
    intro z hz
    have h2 : z ∈ insert u (insert v ({a, b, c} : Finset V)) := by
      rw [← hA]; exact hLA ▸ hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with h | h | h | h | h <;> (rw [h]; simp)
  have hmemL : ∀ z ∈ L, z = a ∨ z = b ∨ z = c ∨ z = u ∨ z = v := by
    intro z hz
    have h := hmemS z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have haL : a ∈ L := (hmemA a (by simp)).1
  have hbL : b ∈ L := (hmemA b (by simp)).1
  have hcL : c ∈ L := (hmemA c (by simp)).1
  have hau : a ≠ u := (hmemA a (by simp)).2.1
  have hav : a ≠ v := (hmemA a (by simp)).2.2
  have hbu : b ≠ u := (hmemA b (by simp)).2.1
  have hbv : b ≠ v := (hmemA b (by simp)).2.2
  have hcu : c ≠ u := (hmemA c (by simp)).2.1
  have hcv : c ≠ v := (hmemA c (by simp)).2.2
  have hda3 : 3 ≤ degC G L a := hrest a haL hau hav
  have hdb3 : 3 ≤ degC G L b := hrest b hbL hbu hbv
  have hdc3 : 3 ≤ degC G L c := hrest c hcL hcu hcv
  have hdot3 : ({a, b, c} : Finset V).card = 3 := by
    have h1 : ({a, b, c} : Finset V) = insert a {b, c} := rfl
    rw [h1, Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  -- minimum degree at least 1 inside {a,b,c}
  have hinner : ∀ z ∈ ({a, b, c} : Finset V), ∃ y ∈ ({a, b, c} : Finset V), y ≠ z ∧ G.Adj z y := by
    intro z hz
    by_contra hcon
    obtain ⟨hzL, hzu, hzv⟩ := hmemA z hz
    have hsub : G.neighborFinset z ∩ L ⊆ {u, v} := by
      intro y hy
      obtain ⟨hyN, hyL⟩ := Finset.mem_inter.mp hy
      have hzy : G.Adj z y := (SimpleGraph.mem_neighborFinset G z y).mp hyN
      have hyz : y ≠ z := fun h => by rw [h] at hzy; exact G.loopless.irrefl z hzy
      by_cases hyu : y = u
      · rw [hyu]; simp
      · by_cases hyv : y = v
        · rw [hyv]; simp
        · exfalso
          apply hcon
          rcases hmemL y hyL with h | h | h | h | h
          · exact ⟨a, by simp, by simpa [h] using hyz, by simpa [h] using hzy⟩
          · exact ⟨b, by simp, by simpa [h] using hyz, by simpa [h] using hzy⟩
          · exact ⟨c, by simp, by simpa [h] using hyz, by simpa [h] using hzy⟩
          · exact (hyu h).elim
          · exact (hyv h).elim
    have hle : (G.neighborFinset z ∩ L).card ≤ 2 := by
      calc (G.neighborFinset z ∩ L).card ≤ ({u, v} : Finset V).card := Finset.card_le_card hsub
        _ = 2 := Finset.card_pair huv
    have h1 : 3 ≤ (G.neighborFinset z ∩ L).card := hrest z hzL hzu hzv
    omega
  -- neighbour sets of u and v lie inside {a,b,c}
  have hNu_sub : G.neighborFinset u ∩ L ⊆ ({a, b, c} : Finset V) := by
    intro z hz
    obtain ⟨hzN, hzL⟩ := Finset.mem_inter.mp hz
    have huz : G.Adj u z := (SimpleGraph.mem_neighborFinset G u z).mp hzN
    have hzu : z ≠ u := fun h => by rw [h] at huz; exact G.loopless.irrefl u huz
    have hzv : z ≠ v := fun h => by rw [h] at huz; exact hnauv huz
    rcases hmemL z hzL with h | h | h | h | h
    · rw [h]; simp
    · rw [h]; simp
    · rw [h]; simp
    · exact absurd h hzu
    · exact absurd h hzv
  have hNv_sub : G.neighborFinset v ∩ L ⊆ ({a, b, c} : Finset V) := by
    intro z hz
    obtain ⟨hzN, hzL⟩ := Finset.mem_inter.mp hz
    have hvz : G.Adj v z := (SimpleGraph.mem_neighborFinset G v z).mp hzN
    have hzv : z ≠ v := fun h => by rw [h] at hvz; exact G.loopless.irrefl v hvz
    have hzu : z ≠ u := fun h => by rw [h] at hvz; exact hnauv hvz.symm
    rcases hmemL z hzL with h | h | h | h | h
    · rw [h]; simp
    · rw [h]; simp
    · rw [h]; simp
    · exact absurd h hzu
    · exact absurd h hzv
  by_cases h_ab : G.Adj a b
  · by_cases h_bc : G.Adj b c
    · by_cases h_ac : G.Adj a c
      · -- triangle case
        have hinter : ∃ x, x ∈ L ∧ G.Adj u x ∧ G.Adj v x := by
          by_contra hcon
          have hdisj : Disjoint (G.neighborFinset u ∩ L) (G.neighborFinset v ∩ L) := by
            rw [Finset.disjoint_left]
            intro t ht1 ht2
            obtain ⟨ht1N, ht1L⟩ := Finset.mem_inter.mp ht1
            obtain ⟨ht2N, _⟩ := Finset.mem_inter.mp ht2
            exact hcon ⟨t, ht1L, (SimpleGraph.mem_neighborFinset G u t).mp ht1N,
              (SimpleGraph.mem_neighborFinset G v t).mp ht2N⟩
          have hunion_sub : (G.neighborFinset u ∩ L) ∪ (G.neighborFinset v ∩ L) ⊆
              ({a, b, c} : Finset V) := Finset.union_subset hNu_sub hNv_sub
          have hcardU : ((G.neighborFinset u ∩ L) ∪ (G.neighborFinset v ∩ L)).card = 4 := by
            rw [Finset.card_union_of_disjoint hdisj, hdu', hdv']
          have hle := Finset.card_le_card hunion_sub
          rw [hcardU, hdot3] at hle
          omega
        obtain ⟨x, hxL, hux, hvx⟩ := hinter
        have hxNu : x ∈ G.neighborFinset u ∩ L := mem_nbhd_inter hux hxL
        have hxNv : x ∈ G.neighborFinset v ∩ L := mem_nbhd_inter hvx hxL
        have hxA : x ∈ ({a, b, c} : Finset V) := hNu_sub hxNu
        have hc1u : ((G.neighborFinset u ∩ L).erase x).card = 1 := by
          rw [Finset.card_erase_of_mem hxNu, hdu']
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc1u
        have hyE : y ∈ (G.neighborFinset u ∩ L).erase x := by rw [hy]; simp
        obtain ⟨hyx, hyNu⟩ := Finset.mem_erase.mp hyE
        have hNuy : G.neighborFinset u ∩ L = {x, y} := by
          ext t
          constructor
          · intro ht
            by_cases htx : t = x
            · rw [htx]; simp
            · have hmem : t ∈ (G.neighborFinset u ∩ L).erase x :=
                Finset.mem_erase.mpr ⟨htx, ht⟩
              rw [hy] at hmem
              have hty : t = y := by simpa using hmem
              rw [hty]; simp
          · intro ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact hxNu
            · exact hyNu
        have huy : G.Adj u y := (SimpleGraph.mem_neighborFinset G u y).mp (Finset.mem_inter.mp hyNu).1
        have hyL : y ∈ L := (Finset.mem_inter.mp hyNu).2
        have hyA : y ∈ ({a, b, c} : Finset V) := hNu_sub hyNu
        have hxy : x ≠ y := hyx.symm
        have hc1v : ((G.neighborFinset v ∩ L).erase x).card = 1 := by
          rw [Finset.card_erase_of_mem hxNv, hdv']
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc1v
        have hzE : z ∈ (G.neighborFinset v ∩ L).erase x := by rw [hz]; simp
        obtain ⟨hzx, hzNv⟩ := Finset.mem_erase.mp hzE
        have hNvz : G.neighborFinset v ∩ L = {x, z} := by
          ext t
          constructor
          · intro ht
            by_cases htx : t = x
            · rw [htx]; simp
            · have hmem : t ∈ (G.neighborFinset v ∩ L).erase x :=
                Finset.mem_erase.mpr ⟨htx, ht⟩
              rw [hz] at hmem
              have htz : t = z := by simpa using hmem
              rw [htz]; simp
          · intro ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact hxNv
            · exact hzNv
        have hvz : G.Adj v z := (SimpleGraph.mem_neighborFinset G v z).mp (Finset.mem_inter.mp hzNv).1
        have hzL : z ∈ L := (Finset.mem_inter.mp hzNv).2
        have hzA : z ∈ ({a, b, c} : Finset V) := hNv_sub hzNv
        -- y ≠ z
        have hyz : y ≠ z := by
          intro hyzeq
          have hsub2 : ({x, y} : Finset V) ⊆ ({a, b, c} : Finset V) := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact hxA
            · exact hyA
          have hcomp : (({a, b, c} : Finset V) \ ({x, y} : Finset V)).card = 1 := by
            rw [Finset.card_sdiff_of_subset hsub2, hdot3, Finset.card_pair hxy]
          obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hcomp
          have htmem : t ∈ ({a, b, c} : Finset V) \ ({x, y} : Finset V) := by rw [ht]; simp
          obtain ⟨htA, htxy⟩ := Finset.mem_sdiff.mp htmem
          have htx : t ≠ x := fun h => htxy (by rw [h]; simp)
          have hty : t ≠ y := fun h => htxy (by rw [h]; simp)
          have htL : t ∈ L := (hmemA t htA).1
          have hNt_u : t ∉ G.neighborFinset u ∩ L := by
            intro hmem
            have h1 : t ∈ ({x, y} : Finset V) := hNuy ▸ hmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1 with h | h
            · exact htx h
            · exact hty h
          have hNt_v : t ∉ G.neighborFinset v ∩ L := by
            intro hmem
            have h1 : t ∈ ({x, z} : Finset V) := hNvz ▸ hmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1 with h | h
            · exact htx h
            · rw [hyzeq] at hty; exact hty h
          have htsub : G.neighborFinset t ∩ L ⊆ (({a, b, c} : Finset V) \ {t}) := by
            intro s hs
            obtain ⟨hsN, hsL⟩ := Finset.mem_inter.mp hs
            have hts : G.Adj t s := (SimpleGraph.mem_neighborFinset G t s).mp hsN
            have hst : s ≠ t := fun h => by rw [h] at hts; exact G.loopless.irrefl t hts
            refine Finset.mem_sdiff.mpr ⟨?_, by simpa using hst⟩
            rcases hmemL s hsL with h | h | h | h | h
            · rw [h]; simp
            · rw [h]; simp
            · rw [h]; simp
            · exfalso; rw [h] at hts; exact hNt_u (mem_nbhd_inter hts.symm htL)
            · exfalso; rw [h] at hts; exact hNt_v (mem_nbhd_inter hts.symm htL)
          have hd2t : (({a, b, c} : Finset V) \ {t}).card = 2 := by
            rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr htA), hdot3]
            simp
          have hle' : (G.neighborFinset t ∩ L).card ≤ 2 := by
            calc (G.neighborFinset t ∩ L).card ≤ (({a, b, c} : Finset V) \ {t}).card :=
                  Finset.card_le_card htsub
              _ = 2 := hd2t
          have hge : 3 ≤ (G.neighborFinset t ∩ L).card :=
            hrest t htL (hmemA t htA).2.1 (hmemA t htA).2.2
          omega
        -- adjacency y ~ z inside the triangle {a,b,c}
        have hyzadj : G.Adj y z := by
          have hy3 : y = a ∨ y = b ∨ y = c := by
            have h := hyA
            simp only [Finset.mem_insert, Finset.mem_singleton] at h
            exact h
          have hz3 : z = a ∨ z = b ∨ z = c := by
            have h := hzA
            simp only [Finset.mem_insert, Finset.mem_singleton] at h
            exact h
          rcases hy3 with hy3 | hy3 | hy3
          · rcases hz3 with hz3 | hz3 | hz3
            · exact absurd (hy3.trans hz3.symm) hyz
            · rw [hy3, hz3]; exact h_ab
            · rw [hy3, hz3]; exact h_ac
          · rcases hz3 with hz3 | hz3 | hz3
            · rw [hy3, hz3]; exact h_ab.symm
            · exact absurd (hy3.trans hz3.symm) hyz
            · rw [hy3, hz3]; exact h_bc
          · rcases hz3 with hz3 | hz3 | hz3
            · rw [hy3, hz3]; exact h_ac.symm
            · rw [hy3, hz3]; exact h_bc.symm
            · exact absurd (hy3.trans hz3.symm) hyz
        have hxu_adj : G.Adj x u := hux.symm
        have hzv_adj : G.Adj z v := hvz.symm
        have hnod : ([u, y, z, v, x] : List V).Nodup :=
          nodup5 (a := u) (b := y) (c := z) (d := v) (e := x)
            (hmemA y hyA).2.1.symm (hmemA z hzA).2.1.symm huv (hmemA x hxA).2.1.symm
            hyz (hmemA y hyA).2.2 hyx (hmemA z hzA).2.2 hzx
            (hmemA x hxA).2.2.symm
        let f : Fin 5 → V := fun i => ([u, y, z, v, x] : List V)[i.1]'(by
          have := i.isLt
          simp only [List.length_cons, List.length_nil]
          omega)
        refine ⟨f, ?_, ?_, ?_⟩
        · intro i j hij
          exact Fin.ext ((List.Nodup.getElem_inj_iff hnod).mp hij)
        · intro i
          fin_cases i <;> simp [f, hu, hyL, hzL, hv, hxL]
        · intro i
          fin_cases i <;> simp [f, huy, hyzadj, hzv_adj, hvx, hxu_adj]
      · -- edges a-b, b-c, not a-c : P3 with middle b
        exfalso
        exact five_p3_two_deg2_false G L a b c u v hmemL haL hbL hcL hu hv
          hau hav hbu hbv hcu hcv hab hbc hac huv hdu hdv hnauv hda3 hdb3 hdc3
          h_ab h_bc h_ac
    · by_cases h_ac : G.Adj a c
      · -- edges a-b, a-c, not b-c : P3 with middle a
        exfalso
        exact five_p3_two_deg2_false G L b a c u v
          (fun z hz => by
            rcases hmemL z hz with h | h | h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
          hbL haL hcL hu hv hbu hbv hau hav hcu hcv hab.symm hac hbc huv
          hdu hdv hnauv hdb3 hda3 hdc3 h_ab.symm h_ac h_bc
      · exfalso
        obtain ⟨yy, hyA, hyc, hyadj⟩ := hinner c (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyA
        rcases hyA with h | h | h
        · rw [h] at hyadj; exact h_ac hyadj.symm
        · rw [h] at hyadj; exact h_bc hyadj.symm
        · exact hyc h
  · by_cases h_bc : G.Adj b c
    · by_cases h_ac : G.Adj a c
      · -- edges b-c, a-c, not a-b : P3 with middle c
        exfalso
        exact five_p3_two_deg2_false G L a c b u v
          (fun z hz => by
            rcases hmemL z hz with h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
          haL hcL hbL hu hv hau hav hcu hcv hbu hbv hac hbc.symm hab huv
          hdu hdv hnauv hda3 hdc3 hdb3 h_ac h_bc.symm h_ab
      · exfalso
        obtain ⟨yy, hyA, hya, hyadj⟩ := hinner a (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyA
        rcases hyA with h | h | h
        · exact hya h
        · rw [h] at hyadj; exact h_ab hyadj
        · rw [h] at hyadj; exact h_ac hyadj
    · by_cases h_ac : G.Adj a c
      · exfalso
        obtain ⟨yy, hyA, hyb, hyadj⟩ := hinner b (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyA
        rcases hyA with h | h | h
        · rw [h] at hyadj; exact h_ab hyadj.symm
        · exact hyb h
        · rw [h] at hyadj; exact h_bc hyadj
      · exfalso
        obtain ⟨yy, hyA, hya, hyadj⟩ := hinner a (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyA
        rcases hyA with h | h | h
        · exact hya h
        · rw [h] at hyadj; exact h_ab hyadj
        · rw [h] at hyadj; exact h_ac hyadj

/-- A covering `PathVec` of length `C.card - 1` from `a` gives `HamFromStart` at `a`. -/
lemma hamFromStart_of_pathVec (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) {k : ℕ}
    (hk : k + 1 = C.card) (P : PathVec G k) (hsub : ∀ i, P.f i ∈ C) {a : V} (h0 : P.f 0 = a) :
    HamFromStart G C a := by
  have hkc : k = C.card - 1 := by omega
  refine ⟨pathVecCongr hkc P, ?_, ?_, ?_⟩
  · intro i
    exact hsub ⟨i.1, by omega⟩
  · intro v hv
    obtain ⟨i, hi⟩ := exists_idx_of_covers C P hsub hk hv
    exact ⟨⟨i.1, by omega⟩, by simpa [pathVecCongr] using hi⟩
  · simpa [pathVecCongr] using h0

/-- **L5'**: a 5-set with `degC ≥ 2` off `{p,q}`, two marked vertices `p ≠ q` of `degC ≥ 2`
and at most two `degC = 2` vertices outside `{p,q}`: then `p` or `q` starts a Hamilton path. -/
lemma five_two_good (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) (hcard : L.card = 5)
    (p q : V) (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q)
    (hmin : ∀ z ∈ L, z ≠ p → z ≠ q → 2 ≤ degC G L z)
    (hdp : 2 ≤ degC G L p) (hdq : 2 ≤ degC G L q)
    (hcnt : (L.filter (fun z => z ≠ p ∧ z ≠ q ∧ degC G L z = 2)).card ≤ 2) :
    HamFromStart G L p ∨ HamFromStart G L q := by
  classical
  have hminAll : ∀ z ∈ L, 2 ≤ degC G L z := by
    intro z hz
    by_cases hzp : z = p
    · rw [hzp]; exact hdp
    · by_cases hzq : z = q
      · rw [hzq]; exact hdq
      · exact hmin z hz hzp hzq
  by_cases hOre : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ¬ G.Adj u v → 5 ≤ degC G L u + degC G L v
  · obtain ⟨f, hinj, hsub, hadj⟩ := hamCycle_of_ore_finset G L (by omega) (by
      intro u hu v hv huv hna
      rw [hcard]
      exact hOre u hu v hv huv hna)
    exact Or.inl (hamFromStart_of_hamCycleSet G L (by omega) f hinj hsub hadj p hp)
  · have hex : ∃ u, u ∈ L ∧ ∃ v, v ∈ L ∧ u ≠ v ∧ ¬ G.Adj u v ∧
        degC G L u + degC G L v ≤ 4 := by
      by_contra hcon
      push_neg at hcon
      apply hOre
      intro u hu v hv huv hna
      have h1 := hcon u hu v hv huv hna
      omega
    obtain ⟨u, huL, v, hvL, huv, hna, hsum⟩ := hex
    have hu2 : degC G L u = 2 := by have := hminAll u huL; have := hminAll v hvL; omega
    have hv2 : degC G L v = 2 := by have := hminAll u huL; have := hminAll v hvL; omega
    by_cases hp2 : degC G L p = 2
    · exact Or.inl (five_deg2_good G L hcard hminAll p hp hp2)
    · by_cases hq2 : degC G L q = 2
      · exact Or.inr (five_deg2_good G L hcard hminAll q hq hq2)
      · have hp3 : 3 ≤ degC G L p := by omega
        have hq3 : 3 ≤ degC G L q := by omega
        have hup : u ≠ p := by intro h; rw [h] at hu2; omega
        have huq : u ≠ q := by intro h; rw [h] at hu2; omega
        have hvp : v ≠ p := by intro h; rw [h] at hv2; omega
        have hvq : v ≠ q := by intro h; rw [h] at hv2; omega
        have hrest3 : ∀ z ∈ L, z ≠ u → z ≠ v → 3 ≤ degC G L z := by
          intro z hzL hzu hzv
          have hz2 : degC G L z ≠ 2 := by
            intro hd2
            have hzp : z ≠ p := by intro h; rw [h] at hd2; omega
            have hzq : z ≠ q := by intro h; rw [h] at hd2; omega
            have hsub : ({u, v, z} : Finset V) ⊆
                L.filter (fun z => z ≠ p ∧ z ≠ q ∧ degC G L z = 2) := by
              intro t ht
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              · exact Finset.mem_filter.mpr ⟨huL, hup, huq, hu2⟩
              · exact Finset.mem_filter.mpr ⟨hvL, hvp, hvq, hv2⟩
              · exact Finset.mem_filter.mpr ⟨hzL, hzp, hzq, hd2⟩
            have hc3 : ({u, v, z} : Finset V).card = 3 := by
              have h1 : ({u, v, z} : Finset V) = insert u {v, z} := rfl
              rw [h1, Finset.card_insert_of_notMem (by simp [huv, Ne.symm hzu]),
                Finset.card_pair (Ne.symm hzv)]
            have := Finset.card_le_card hsub
            omega
          have h1 := hminAll z hzL
          omega
        obtain ⟨f, hinj, hsub, hadj⟩ := five_ham_cycle_two_deg2 G L hcard u v huL hvL huv hu2 hv2
          hna hrest3
        refine Or.inl (hamFromStart_of_hamCycleSet G L (by omega) (fun i : Fin L.card => f ⟨i.1, by omega⟩)
          ?_ ?_ ?_ p hp)
        · intro i j hij
          have h' := hinj hij
          exact Fin.ext (by simpa using congrArg Fin.val h')
        · intro i
          exact hsub ⟨i.1, by omega⟩
        · intro i
          have h := hadj ⟨i.1, by omega⟩
          have hidx : (⟨(i.1 + 1) % L.card, by
              have h1 := Nat.mod_lt (i.1 + 1) (show 0 < L.card by omega)
              omega⟩ : Fin 5)
              = ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by norm_num)⟩ := by
            apply Fin.ext
            simp [hcard]
          rw [hidx]
          exact h

/-- **SixDeg2**: a connected 6-set with `degC ≥ 2` everywhere, a vertex `x` of `degC = 2` and
at most three `degC = 2` vertices: `x` starts a Hamilton path. -/
lemma hamFromStart_of_card_six_deg2 (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V)
    (hcard : C.card = 6) (hconn : IsConnectedSet G C)
    (hmin : ∀ z ∈ C, 2 ≤ degC G C z)
    (x : V) (hx : x ∈ C) (hx2 : degC G C x = 2)
    (hD : (Finset.univ.filter (fun z : V => z ∈ C ∧ degC G C z = 2)).card ≤ 3) :
    HamFromStart G C x := by
  classical
  obtain ⟨p, q, hpq, hN⟩ := Finset.card_eq_two.mp (hx2 : (G.neighborFinset x ∩ C).card = 2)
  have hpN : p ∈ G.neighborFinset x ∩ C := by rw [hN]; simp
  have hqN : q ∈ G.neighborFinset x ∩ C := by rw [hN]; simp
  obtain ⟨hpN', hpC⟩ := Finset.mem_inter.mp hpN
  obtain ⟨hqN', hqC⟩ := Finset.mem_inter.mp hqN
  have hxp : G.Adj x p := (SimpleGraph.mem_neighborFinset G x p).mp hpN'
  have hxq : G.Adj x q := (SimpleGraph.mem_neighborFinset G x q).mp hqN'
  have hpx : p ≠ x := by intro h; rw [h] at hxp; exact G.loopless.irrefl x hxp
  have hqx : q ≠ x := by intro h; rw [h] at hxq; exact G.loopless.irrefl x hxq
  have hconnL : IsConnectedSet G (C.erase x) :=
    isConnectedSet_erase_of_degC_two_of_min2 G C hcard hconn x hx hx2
      (fun z hz hzx => hmin z hz)
  have hLcard : (C.erase x).card = 5 := by rw [Finset.card_erase_of_mem hx, hcard]
  have hpL : p ∈ C.erase x := Finset.mem_erase.mpr ⟨hpx, hpC⟩
  have hqL : q ∈ C.erase x := Finset.mem_erase.mpr ⟨hqx, hqC⟩
  have hdpL : degC G (C.erase x) p = degC G C p - 1 := degC_erase_eq_sub C hx hxp.symm
  have hdqL : degC G (C.erase x) q = degC G C q - 1 := degC_erase_eq_sub C hx hxq.symm
  have hnotx : ∀ z ∈ C.erase x, z ≠ p → z ≠ q → ¬ G.Adj z x := by
    intro z hz hzp hzq hadj
    obtain ⟨hzx, hzC⟩ := Finset.mem_erase.mp hz
    have hmem : z ∈ G.neighborFinset x ∩ C := mem_nbhd_inter hadj.symm hzC
    rw [hN] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact hzp h
    · exact hzq h
  have hrestL : ∀ z ∈ C.erase x, z ≠ p → z ≠ q → 2 ≤ degC G (C.erase x) z := by
    intro z hz hzp hzq
    obtain ⟨hzx, hzC⟩ := Finset.mem_erase.mp hz
    rw [degC_erase_eq C (hnotx z hz hzp hzq)]
    exact hmin z hzC
  have hcntL : ((C.erase x).filter (fun z => z ≠ p ∧ z ≠ q ∧ degC G (C.erase x) z = 2)).card ≤ 2 := by
    have hsub : (C.erase x).filter (fun z => z ≠ p ∧ z ≠ q ∧ degC G (C.erase x) z = 2)
        ⊆ (Finset.univ.filter (fun z : V => z ∈ C ∧ degC G C z = 2)).erase x := by
      intro z hz
      obtain ⟨hzL, hzp, hzq, hd2⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzx, hzC⟩ := Finset.mem_erase.mp hzL
      have hdzC : degC G C z = 2 := by
        rw [degC_erase_eq C (hnotx z hzL hzp hzq)] at hd2
        exact hd2
      exact Finset.mem_erase.mpr ⟨hzx, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzC, hdzC⟩⟩
    have hxD : x ∈ Finset.univ.filter (fun z : V => z ∈ C ∧ degC G C z = 2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx, hx2⟩
    have hcardD : ((Finset.univ.filter (fun z : V => z ∈ C ∧ degC G C z = 2)).erase x).card
        = (Finset.univ.filter (fun z : V => z ∈ C ∧ degC G C z = 2)).card - 1 :=
      Finset.card_erase_of_mem hxD
    have hle := Finset.card_le_card hsub
    omega
  have hcnt_any : ∀ a b : V, (a = p ∨ a = q) → (b = p ∨ b = q) → a ≠ b →
      degC G C a = 2 →
      ((C.erase x).filter (fun z => z ≠ a ∧ z ≠ b ∧ degC G (C.erase x) z = 2)).card ≤ 1 := by
    intro a b ha hb hab ha2
    have haL : a ∈ C.erase x := by
      rcases ha with h | h
      · rw [h]; exact hpL
      · rw [h]; exact hqL
    obtain ⟨hax, haC⟩ := Finset.mem_erase.mp haL
    have hnotxab : ∀ z ∈ C.erase x, z ≠ a → z ≠ b → ¬ G.Adj z x := by
      intro z hz hza hzb hadj
      have hzp : z ≠ p := by
        rcases ha with h | h
        · rwa [← h]
        · rcases hb with h2 | h2
          · rwa [← h2]
          · exact absurd (h.trans h2.symm) hab
      have hzq : z ≠ q := by
        rcases hb with h | h
        · rcases ha with h2 | h2
          · exact absurd (h2.trans h.symm) hab
          · rwa [← h2]
        · rwa [← h]
      exact hnotx z hz hzp hzq hadj
    set D : Finset V := Finset.univ.filter (fun z : V => z ∈ C ∧ degC G C z = 2) with hD
    have haD : a ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ a, haC, ha2⟩
    have hxD : x ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx, hx2⟩
    have hsub : (C.erase x).filter (fun z => z ≠ a ∧ z ≠ b ∧ degC G (C.erase x) z = 2)
        ⊆ (D.erase x).erase a := by
      intro z hz
      obtain ⟨hzL, hza, hzb, hd2⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzx, hzC⟩ := Finset.mem_erase.mp hzL
      have hdzC : degC G C z = 2 := by
        rw [degC_erase_eq C (hnotxab z hzL hza hzb)] at hd2
        exact hd2
      exact Finset.mem_erase.mpr ⟨hza, Finset.mem_erase.mpr ⟨hzx,
        Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzC, hdzC⟩⟩⟩
    have hpa : a ∈ D.erase x := Finset.mem_erase.mpr ⟨hax, haD⟩
    have hc1 : (D.erase x).card = D.card - 1 := Finset.card_erase_of_mem hxD
    have hc2 : ((D.erase x).erase a).card = (D.erase x).card - 1 :=
      Finset.card_erase_of_mem hpa
    have hle := Finset.card_le_card hsub
    omega
  by_cases hp2 : degC G C p = 2
  · have hdpL1 : degC G (C.erase x) p = 1 := by omega
    have hdqL1 : 1 ≤ degC G (C.erase x) q := by
      have := hmin q hqC
      omega
    have hcnt1 := hcnt_any p q (Or.inl rfl) (Or.inr rfl) hpq hp2
    rcases five_deg1_good G (C.erase x) hLcard hconnL p q hpL hqL hpq hdpL1 hdqL1 hrestL hcnt1
      with h | h
    · exact hamFromStart_prepend_gen C x p (by omega) hx hxp h
    · exact hamFromStart_prepend_gen C x q (by omega) hx hxq h
  · by_cases hq2 : degC G C q = 2
    · have hdqL1 : degC G (C.erase x) q = 1 := by omega
      have hdpL1 : 1 ≤ degC G (C.erase x) p := by
        have := hmin p hpC
        omega
      have hcnt1 := hcnt_any q p (Or.inr rfl) (Or.inl rfl) (fun h => hpq h.symm) hq2
      rcases five_deg1_good G (C.erase x) hLcard hconnL q p hqL hpL (fun h => hpq h.symm)
        hdqL1 hdpL1 (fun z hz hzq hzp => hrestL z hz hzp hzq) hcnt1 with h | h
      · exact hamFromStart_prepend_gen C x q (by omega) hx hxq h
      · exact hamFromStart_prepend_gen C x p (by omega) hx hxp h
    · have hdp2 : 2 ≤ degC G (C.erase x) p := by
        have := hmin p hpC
        omega
      have hdq2 : 2 ≤ degC G (C.erase x) q := by
        have := hmin q hqC
        omega
      rcases five_two_good G (C.erase x) hLcard p q hpL hqL hpq hrestL hdp2 hdq2 hcntL with h | h
      · exact hamFromStart_prepend_gen C x p (by omega) hx hxp h
      · exact hamFromStart_prepend_gen C x q (by omega) hx hxq h

/-- **Endpoint leaf case**: a connected 6-set with `degC x = 1`, `degC y ≥ 2`, `degC ≥ 2` off
`{x,y}` and `degC ≥ 3` off `{x,y}` (no other vertex of `degC ≤ 2`): `x` starts a Hamilton path. -/
lemma sixEndpoint_leaf (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V)
    (hcard : C.card = 6) (hconn : IsConnectedSet G C) (x y : V)
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y)
    (hdx : degC G C x = 1) (hy2 : 2 ≤ degC G C y)
    (hrest3 : ∀ z ∈ C, z ≠ x → z ≠ y → 3 ≤ degC G C z) :
    HamFromStart G C x := by
  classical
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hdx : (G.neighborFinset x ∩ C).card = 1)
  have hwN : w ∈ G.neighborFinset x ∩ C := by rw [hw]; simp
  obtain ⟨hwN', hwC⟩ := Finset.mem_inter.mp hwN
  have hxw : G.Adj x w := (SimpleGraph.mem_neighborFinset G x w).mp hwN'
  have hwx : w ≠ x := by intro h; rw [h] at hxw; exact G.loopless.irrefl x hxw
  have hnotadj : ∀ z ∈ C, z ≠ w → ¬ G.Adj z x := by
    intro z hzC hzw hadj
    have hmem : z ∈ G.neighborFinset x ∩ C := mem_nbhd_inter hadj.symm hzC
    rw [hw] at hmem
    simp only [Finset.mem_singleton] at hmem
    exact hzw hmem
  have hconnL : IsConnectedSet G (C.erase x) :=
    isConnectedSet_erase_of_degC_one G C (by omega) hconn x hx hdx
  have hLcard : (C.erase x).card = 5 := by rw [Finset.card_erase_of_mem hx, hcard]
  have hwL : w ∈ C.erase x := Finset.mem_erase.mpr ⟨hwx, hwC⟩
  by_cases hwy : w = y
  · -- w = y : five-point deg-1 lemma
    have hyL : y ∈ C.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
    have hdyL : degC G (C.erase x) y = degC G C y - 1 := by
      rw [← hwy]
      exact degC_erase_eq_sub C hx hxw.symm
    have hrestL : ∀ z ∈ C.erase x, z ≠ y → 3 ≤ degC G (C.erase x) z := by
      intro z hz hzy
      obtain ⟨hzx, hzC⟩ := Finset.mem_erase.mp hz
      rw [degC_erase_eq C (hnotadj z hzC (fun h => hzy (h.trans hwy)))]
      exact hrest3 z hzC hzx hzy
    have hgood : HamFromStart G (C.erase x) y :=
      hamFromStart_of_card_five_degOne G (C.erase x) hLcard hconnL y hyL (by omega) hrestL
    exact hamFromStart_prepend_gen C x y (by omega) hx (hwy ▸ hxw) hgood
  · -- w ≠ y : 5-vertex two-endpoint lemma gives w → y
    have hyL : y ∈ C.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
    have hdwL : degC G (C.erase x) w = degC G C w - 1 := degC_erase_eq_sub C hx hxw.symm
    have hdyL : degC G (C.erase x) y = degC G C y :=
      degC_erase_eq C (hnotadj y hy (fun h => hwy h.symm))
    have hdw2 : 2 ≤ degC G (C.erase x) w := by
      have h1 : 3 ≤ degC G C w := hrest3 w hwC hwx hwy
      omega
    have hrestL : ∀ z ∈ C.erase x, z ≠ w → z ≠ y → 3 ≤ degC G (C.erase x) z := by
      intro z hz hzw hzy
      obtain ⟨hzx, hzC⟩ := Finset.mem_erase.mp hz
      rw [degC_erase_eq C (hnotadj z hzC hzw)]
      exact hrest3 z hzC hzx hzy
    obtain ⟨P, hPsub, hP0, hPlast⟩ := five_hamPath_twoEndpoints G (C.erase x) hLcard hconnL
      w y hwL hyL hwy hdw2 (by omega) hrestL
    have hgood : HamFromStart G (C.erase x) w :=
      hamFromStart_of_pathVec G (C.erase x) (by omega : (4 : ℕ) + 1 = (C.erase x).card) P hPsub hP0
    exact hamFromStart_prepend_gen C x w (by omega) hx hxw hgood

/-- **`SixEndpoint`** (the ROUND 15 residual 6-vertex statement): assembled from the leaf case,
`SixDeg2`, `T2` and Ore. -/
theorem sixEndpoint (G : SimpleGraph V) [DecidableRel G.Adj] : SixEndpoint G := by
  classical
  intro C hcard hconn x hx y hy hxy hdx1 hdy1 hrest hlow
  set F : Finset V := Finset.univ.filter (fun z : V => z ∈ C ∧
      (((z = x ∨ z = y) ∧ degC G C z = 1) ∨ (z ≠ x ∧ z ≠ y ∧ degC G C z = 2))) with hFdef
  have hFcard : F.card ≤ 1 := hlow
  by_cases hx1 : degC G C x = 1
  · -- leaf at x
    have hxF : x ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx, Or.inl ⟨Or.inl rfl, hx1⟩⟩
    have hFeq : F = {x} := by
      apply Finset.Subset.antisymm
      · intro z hz
        by_contra hzx
        have hpair : ({x, z} : Finset V) ⊆ F := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact hxF
          · exact hz
        have hzx' : z ≠ x := by simpa using hzx
        have hc2 : ({x, z} : Finset V).card = 2 := Finset.card_pair (Ne.symm hzx')
        have := Finset.card_le_card hpair
        omega
      · intro z hz
        simp only [Finset.mem_singleton] at hz
        rw [hz]; exact hxF
    have hy2 : 2 ≤ degC G C y := by
      by_contra hlt
      have hdy1' : degC G C y = 1 := by omega
      have hyF : y ∈ F :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy, Or.inl ⟨Or.inr rfl, hdy1'⟩⟩
      rw [hFeq] at hyF
      simp only [Finset.mem_singleton] at hyF
      exact hxy hyF.symm
    have hrest3 : ∀ z ∈ C, z ≠ x → z ≠ y → 3 ≤ degC G C z := by
      intro z hzC hzx hzy
      have hge2 := hrest z hzC hzx hzy
      have hnotin : z ∉ F := by
        rw [hFeq]
        simp only [Finset.mem_singleton]
        exact hzx
      have hd2 : degC G C z ≠ 2 := by
        intro hd
        exact hnotin (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzC, Or.inr ⟨hzx, hzy, hd⟩⟩)
      omega
    exact Or.inl (sixEndpoint_leaf G C hcard hconn x y hx hy hxy hx1 hy2 hrest3)
  · by_cases hy1 : degC G C y = 1
    · -- leaf at y
      have hyF : y ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy, Or.inl ⟨Or.inr rfl, hy1⟩⟩
      have hFeq : F = {y} := by
        apply Finset.Subset.antisymm
        · intro z hz
          by_contra hzy
          have hpair : ({y, z} : Finset V) ⊆ F := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact hyF
            · exact hz
          have hzy' : z ≠ y := by simpa using hzy
          have hc2 : ({y, z} : Finset V).card = 2 := Finset.card_pair (Ne.symm hzy')
          have := Finset.card_le_card hpair
          omega
        · intro z hz
          simp only [Finset.mem_singleton] at hz
          rw [hz]; exact hyF
      have hx2 : 2 ≤ degC G C x := by
        by_contra hlt
        have hdx1' : degC G C x = 1 := by omega
        have hxF : x ∈ F :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx, Or.inl ⟨Or.inl rfl, hdx1'⟩⟩
        rw [hFeq] at hxF
        simp only [Finset.mem_singleton] at hxF
        exact hxy hxF
      have hrest3 : ∀ z ∈ C, z ≠ y → z ≠ x → 3 ≤ degC G C z := by
        intro z hzC hzy hzx
        have hge2 := hrest z hzC hzx hzy
        have hnotin : z ∉ F := by
          rw [hFeq]
          simp only [Finset.mem_singleton]
          exact hzy
        have hd2 : degC G C z ≠ 2 := by
          intro hd
          exact hnotin (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzC, Or.inr ⟨hzx, hzy, hd⟩⟩)
        omega
      exact Or.inr (sixEndpoint_leaf G C hcard hconn y x hy hx hxy.symm hy1 hx2 hrest3
        |> fun h => h)
    · -- both degC x, degC y ≥ 2
      have hx2' : 2 ≤ degC G C x := by omega
      have hy2' : 2 ≤ degC G C y := by omega
      have hmin : ∀ z ∈ C, 2 ≤ degC G C z := by
        intro z hzC
        by_cases hzx : z = x
        · rw [hzx]; exact hx2'
        · by_cases hzy : z = y
          · rw [hzy]; exact hy2'
          · exact hrest z hzC hzx hzy
      -- the low filter is exactly the set of deg-2 vertices off {x, y}
      have hFeq : F = C.filter (fun z => z ≠ x ∧ z ≠ y ∧ degC G C z = 2) := by
        ext z
        simp only [hFdef, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hzC, hcon⟩
          rcases hcon with ⟨hdisj, h2⟩ | ⟨h3a, h3b, h3c⟩
          · rcases hdisj with h1 | h1
            · exact absurd h2 (by rw [h1]; omega)
            · exact absurd h2 (by rw [h1]; omega)
          · exact ⟨hzC, h3a, h3b, h3c⟩
        · rintro ⟨hzC, h3a, h3b, h3c⟩
          exact ⟨hzC, Or.inr ⟨h3a, h3b, h3c⟩⟩
      -- the full deg-2 set D lies in insert x (insert y F)
      set D : Finset V := Finset.univ.filter (fun z : V => z ∈ C ∧ degC G C z = 2) with hDdef
      have hDsub : D ⊆ insert x (insert y F) := by
        intro z hz
        obtain ⟨_, hzC, hdz⟩ := Finset.mem_filter.mp hz
        by_cases hzx : z = x
        · rw [hzx]; simp
        · by_cases hzy : z = y
          · rw [hzy]; simp
          · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
            rw [hFeq]
            exact Finset.mem_filter.mpr ⟨hzC, hzx, hzy, hdz⟩
      have hDcard : D.card ≤ 3 := by
        have hxy' : x ∉ insert y F := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          constructor
          · exact hxy
          · intro hmem
            have h := (Finset.mem_filter.mp (hFeq ▸ hmem))
            exact h.2.1 rfl
        have hy' : y ∉ F := by
          intro hmem
          have h := (Finset.mem_filter.mp (hFeq ▸ hmem))
          exact h.2.2.1 rfl
        have hle := Finset.card_le_card hDsub
        rw [Finset.card_insert_of_notMem hxy', Finset.card_insert_of_notMem hy'] at hle
        omega
      by_cases hpx : degC G C x = 2
      · exact Or.inl (hamFromStart_of_card_six_deg2 G C hcard hconn hmin x hx hpx hDcard)
      · by_cases hqy : degC G C y = 2
        · exact Or.inr (hamFromStart_of_card_six_deg2 G C hcard hconn hmin y hy hqy hDcard)
        · -- both degC = 3 or more : D has at most one element
          have hDle1 : D.card ≤ 1 := by
            have hDsub' : D ⊆ insert x (insert y F) := hDsub
            -- redo the count with D ∩ {x, y} = ∅
            have hx' : x ∉ D := by
              intro hmem
              obtain ⟨_, _, hdz⟩ := Finset.mem_filter.mp hmem
              omega
            have hy' : y ∉ D := by
              intro hmem
              obtain ⟨_, _, hdz⟩ := Finset.mem_filter.mp hmem
              omega
            have hsub2 : D ⊆ F := by
              intro z hz
              have := hDsub hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with h | h | h
              · exact (hx' (h ▸ hz)).elim
              · exact (hy' (h ▸ hz)).elim
              · exact h
            have := Finset.card_le_card hsub2
            omega
          by_cases hD0 : D = ∅
          · -- Ore on C
            have hOre : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ¬ G.Adj u v → 6 ≤ degC G C u + degC G C v := by
              intro u hu v hv huv hna
              have hu3 : 3 ≤ degC G C u := by
                have h1 := hmin u hu
                have h2 : u ∉ D := by
                  rw [hD0]; simp
                by_contra hlt
                exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu, by omega⟩)
              have hv3 : 3 ≤ degC G C v := by
                have h1 := hmin v hv
                have h2 : v ∉ D := by
                  rw [hD0]; simp
                by_contra hlt
                exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, by omega⟩)
              omega
            exact Or.inl (hamFromStart_of_card_six_ore G C hcard hOre x hx)
          · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hD0
            obtain ⟨_, haC, ha2⟩ := Finset.mem_filter.mp ha
            -- every other vertex of C has degC ≥ 3
            have hrest3 : ∀ z ∈ C, z ≠ a → 3 ≤ degC G C z := by
              intro z hzC hza
              have hge2 := hmin z hzC
              have hzD : z ∉ D := by
                intro hmem
                obtain ⟨_, _, hdz⟩ := Finset.mem_filter.mp hmem
                have hcontra : a = z := by
                  -- D has at most 1 element
                  have hpair : ({a, z} : Finset V) ⊆ D := by
                    intro t ht
                    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                    rcases ht with rfl | rfl
                    · exact ha
                    · exact hmem
                  have hc2 : ({a, z} : Finset V).card = 2 := Finset.card_pair (Ne.symm hza)
                  have := Finset.card_le_card hpair
                  omega
                exact hza hcontra.symm
              by_contra hlt
              exact hzD (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzC, by omega⟩)
            exact Or.inl (hamFromStart_of_card_six_unique_deg2 G C hcard hconn a haC ha2 hrest3 x hx)


end WOWII190
