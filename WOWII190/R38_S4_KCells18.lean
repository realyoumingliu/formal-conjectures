import WOWII190.R38_S4_KCells17

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 0. Helpers -/

private lemma s4w18_conn_singleton (G : SimpleGraph V) (x : V) :
    IsConnectedSet G ({x} : Finset V) := by
  refine ⟨⟨x, Finset.mem_singleton_self x⟩, ?_⟩
  intro u hu v hv
  rw [Finset.mem_singleton] at hu hv
  subst hu
  subst hv
  exact ⟨SimpleGraph.Walk.nil, by simp⟩

private lemma s4w18_conn3_center (G : SimpleGraph V) {a t1 t2 : V}
    (h1 : G.Adj a t1) (h2 : G.Adj a t2) :
    IsConnectedSet G ({a, t1, t2} : Finset V) := by
  have hset : ({a, t1, t2} : Finset V) = insert t2 (insert t1 {a}) := by
    ext x
    simp only [mem_insert, mem_singleton]
    tauto
  rw [hset]
  have h0 : IsConnectedSet G ({a} : Finset V) := s4w18_conn_singleton G a
  have h1' : IsConnectedSet G (insert t1 {a}) :=
    isConnectedSet_insert_of_adj G h0 (Finset.mem_singleton_self a) h1.symm
  exact isConnectedSet_insert_of_adj G h1'
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self a)) h2.symm

private lemma s4w18_triple_card {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset V).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

private lemma s4w18_isDomSet_of (G : SimpleGraph V) [DecidableRel G.Adj] {D : Finset V}
    (h : ∀ x : V, x ∈ D ∨ ∃ d ∈ D, G.Adj x d) : IsDomSet G D := by
  intro x
  rcases h x with hx | ⟨d, hd, hadj⟩
  · exact ⟨x, hx, Finset.mem_insert_self x _⟩
  · exact ⟨d, hd, Finset.mem_insert_of_mem ((G.mem_neighborFinset x d).mpr hadj)⟩

private lemma s4w18_cds3_star (G : SimpleGraph V) [DecidableRel G.Adj]
    (hLs : Ls G < 8) (hn : Fintype.card V = 11)
    (a t1 t2 : V) (h1 : G.Adj a t1) (h2 : G.Adj a t2)
    (hne1 : a ≠ t1) (hne2 : a ≠ t2) (hne3 : t1 ≠ t2)
    (h : ∀ x : V, x ∈ ({a, t1, t2} : Finset V) ∨
      ∃ d ∈ ({a, t1, t2} : Finset V), G.Adj x d) : False := by
  have hcard : ({a, t1, t2} : Finset V).card ≤ 3 := by
    rw [s4w18_triple_card hne1 hne2 hne3]
  exact s4w16_cds3_contra G hLs hn ({a, t1, t2} : Finset V) hcard
    (s4w18_conn3_center G h1 h2) (s4w18_isDomSet_of G h)

private lemma s4w18_exists_adj_of_connected (G : SimpleGraph V) (hConn : G.Connected)
    {x y : V} (hxy : y ≠ x) : ∃ w, G.Adj x w := by
  obtain ⟨p⟩ := hConn x y
  cases p with
  | nil => exact absurd rfl hxy
  | @cons a b c h rest => exact ⟨b, h⟩

private lemma s4w18_fiber_memW (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (i : Fin k) (v : V)
    (hv : v ∈ delZ_s4_cutFiber z S f i) : v ≠ z ∧ v ∉ S := by
  simp only [delZ_s4_cutFiber, Finset.mem_filter] at hv
  obtain ⟨h, _⟩ := hv.2
  exact h

private lemma s4w18_mem_fiber (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (i : Fin k) (v : V)
    (hv : v ≠ z ∧ v ∉ S) (hf : f ⟨v, hv⟩ = i) : v ∈ delZ_s4_cutFiber z S f i := by
  simp only [delZ_s4_cutFiber, Finset.mem_filter]
  exact ⟨Finset.mem_univ v, ⟨hv, hf⟩⟩

/-! ### 1. The core combinatorial theorem for `n = 11`, `|S| = 4` -/

private lemma s4w18_nodup_of_toFinset_card (L : List V)
    (h : L.toFinset.card = L.length) : L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    rcases Classical.em (x ∈ l.toFinset) with hxin | hxnot
    · exfalso
      have heq : (x :: l).toFinset = l.toFinset := by
        rw [List.toFinset_cons]; exact Finset.insert_eq_of_mem hxin
      rw [heq] at h
      have hle : l.toFinset.card ≤ l.length := List.toFinset_card_le l
      simp only [List.length_cons] at h
      omega
    · have hxnotl : x ∉ l := fun hxl => hxnot (List.mem_toFinset.mpr hxl)
      have hcard : l.toFinset.card = l.length := by
        rw [List.toFinset_cons, Finset.card_insert_of_notMem hxnot] at h
        simp only [List.length_cons] at h
        omega
      exact List.nodup_cons.mpr ⟨hxnotl, ih hcard⟩

theorem s4w18_core (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8) (hn : Fintype.card V = 11)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (i0 : Fin (S.card + 1)) (p q : V) (hpqne : p ≠ q)
    (hFpq : delZ_s4_cutFiber z S f i0 = {p, q})
    (hi0one : ∀ i : Fin (S.card + 1), i ≠ i0 → (delZ_s4_cutFiber z S f i).card = 1) :
    IsTraceable G := by
  classical
  set T : Finset V := S ∪ {z} with hTdef
  have hTcard : T.card = 5 := by rw [hTdef]; exact s4w_T_card z S hzS hS4
  have hzT : z ∈ T := by rw [hTdef]; exact Finset.mem_union_right _ (Finset.mem_singleton_self z)
  have hSsub : S ⊆ T := by intro x hx; rw [hTdef]; exact Finset.mem_union_left _ hx
  have hpF : p ∈ delZ_s4_cutFiber z S f i0 := by rw [hFpq]; simp
  have hqF : q ∈ delZ_s4_cutFiber z S f i0 := by rw [hFpq]; simp
  have hpW : p ≠ z ∧ p ∉ S := s4w18_fiber_memW z S f i0 p hpF
  have hqW : q ≠ z ∧ q ∉ S := s4w18_fiber_memW z S f i0 q hqF
  have hpnotT : p ∉ T := by
    rw [hTdef]; intro h; rcases Finset.mem_union.mp h with h' | h'
    · exact hpW.2 h'
    · exact hpW.1 (Finset.mem_singleton.mp h')
  have hqnotT : q ∉ T := by
    rw [hTdef]; intro h; rcases Finset.mem_union.mp h with h' | h'
    · exact hqW.2 h'
    · exact hqW.1 (Finset.mem_singleton.mp h')
  have hFib0 : (delZ_s4_cutFiber z S f i0).card = 2 := by
    rw [hFpq]; simp [hpqne]
  -- the singleton vertices
  set Sg : Finset V := (Finset.univ \ T) \ delZ_s4_cutFiber z S f i0 with hSgdef
  have hFib0sub : delZ_s4_cutFiber z S f i0 ⊆ Finset.univ \ T := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
    have h := s4w18_fiber_memW z S f i0 x hx
    intro hxT
    rw [hTdef] at hxT
    rcases Finset.mem_union.mp hxT with h' | h'
    · exact h.2 h'
    · exact h.1 (Finset.mem_singleton.mp h')
  have hUnivTcard : (Finset.univ \ T : Finset V).card = 6 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, hn, hTcard]
  have hSg_card : Sg.card = 4 := by
    rw [hSgdef, Finset.card_sdiff_of_subset hFib0sub, hUnivTcard, hFib0]
  have hSg_notT : ∀ v ∈ Sg, v ∉ T := by
    intro v hv
    rw [hSgdef] at hv
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2
  have hSg_notF0 : ∀ v ∈ Sg, v ∉ delZ_s4_cutFiber z S f i0 := by
    intro v hv
    rw [hSgdef] at hv
    exact (Finset.mem_sdiff.mp hv).2
  -- misses
  have hmiss_ex : ∀ v : V, ∃ mu : V, v ∈ Sg →
      (mu ∈ T ∧ (∀ t ∈ T, G.Adj v t ↔ t ≠ mu) ∧ G.degree v = 4) := by
    intro v
    by_cases hv : v ∈ Sg
    · have hvnotT : v ∉ T := hSg_notT v hv
      have hvz : v ≠ z := fun h => hvnotT (h ▸ hzT)
      have hvS : v ∉ S := fun h => hvnotT (hSsub h)
      have hvnotF0 : v ∉ delZ_s4_cutFiber z S f i0 := hSg_notF0 v hv
      have hne0 : f ⟨v, hvz, hvS⟩ ≠ i0 := by
        intro h
        exact hvnotF0 (s4w18_mem_fiber z S f i0 v ⟨hvz, hvS⟩ h)
      have hcard1 : (delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩)).card = 1 := hi0one _ hne0
      obtain ⟨mu, hmuT, hmuadj, hmudeg⟩ :=
        s4w17_singleton_miss G z hrest hLs hn S hzS hS4 f hf hno v hvz hvS hcard1
      exact ⟨mu, fun _ => ⟨hmuT, hmuadj, hmudeg⟩⟩
    · exact ⟨v, fun h => absurd h hv⟩
  let miss : V → V := fun v => (hmiss_ex v).choose
  have miss_spec : ∀ v : V, v ∈ Sg →
      (miss v ∈ T ∧ (∀ t ∈ T, G.Adj v t ↔ t ≠ miss v) ∧ G.degree v = 4) :=
    fun v hv => (hmiss_ex v).choose_spec hv
  have two_dom : ∀ v ∈ Sg, ∀ t1 ∈ T, ∀ t2 ∈ T, t1 ≠ t2 → G.Adj v t1 ∨ G.Adj v t2 := by
    intro v hv t1 ht1 t2 ht2 hne
    have hspec := (miss_spec v hv).2.1
    by_contra hc
    push_neg at hc
    have h1 : t1 = miss v := by
      by_contra hne1
      exact hc.1 ((hspec t1 ht1).mpr hne1)
    have h2 : t2 = miss v := by
      by_contra hne2
      exact hc.2 ((hspec t2 ht2).mpr hne2)
    exact hne (h1.trans h2.symm)
  have hW_split : ∀ x : V, x ∉ T → x = p ∨ x = q ∨ x ∈ Sg := by
    intro x hxT
    by_cases hxF : x ∈ delZ_s4_cutFiber z S f i0
    · have hx : x ∈ ({p, q} : Finset V) := by rw [← hFpq]; exact hxF
      rcases Finset.mem_insert.mp hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Finset.mem_singleton.mp h))
    · refine Or.inr (Or.inr ?_)
      rw [hSgdef]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxT⟩, hxF⟩
  have hp_closed : ∀ x, G.Adj p x → x ∈ T ∨ x = q := by
    intro x hpx
    rcases delZ_s4_cutFiber_closed G z S f hno i0 p hpF x hpx with h | h | h
    · have hx : x ∈ ({p, q} : Finset V) := by rw [← hFpq]; exact h
      rcases Finset.mem_insert.mp hx with h1 | h1
      · exact absurd (h1 ▸ hpx) (G.loopless.irrefl p)
      · exact Or.inr (Finset.mem_singleton.mp h1)
    · exact Or.inl (hSsub h)
    · exact Or.inl (h ▸ hzT)
  have hq_closed : ∀ x, G.Adj q x → x ∈ T ∨ x = p := by
    intro x hqx
    rcases delZ_s4_cutFiber_closed G z S f hno i0 q hqF x hqx with h | h | h
    · have hx : x ∈ ({p, q} : Finset V) := by rw [← hFpq]; exact h
      rcases Finset.mem_insert.mp hx with h1 | h1
      · exact Or.inr h1
      · have h1q : x = q := Finset.mem_singleton.mp h1
        exact absurd (h1q ▸ hqx) (G.loopless.irrefl q)
    · exact Or.inl (hSsub h)
    · exact Or.inl (h ▸ hzT)
  set P : Finset V := G.neighborFinset p ∩ T with hPdef
  set Q : Finset V := G.neighborFinset q ∩ T with hQdef
  have hPsub : P ⊆ T := Finset.inter_subset_right
  have hQsub : Q ⊆ T := Finset.inter_subset_right
  have hPmem : ∀ t, t ∈ P ↔ G.Adj p t ∧ t ∈ T := by
    intro t; rw [hPdef]; simp only [Finset.mem_inter, G.mem_neighborFinset]
  have hQmem : ∀ t, t ∈ Q ↔ G.Adj q t ∧ t ∈ T := by
    intro t; rw [hQdef]; simp only [Finset.mem_inter, G.mem_neighborFinset]
  have hPle : P.card ≤ 5 := by
    calc P.card ≤ T.card := Finset.card_le_card hPsub
      _ = 5 := hTcard
  have hQle : Q.card ≤ 5 := by
    calc Q.card ≤ T.card := Finset.card_le_card hQsub
      _ = 5 := hTcard
  have hPge3 : 3 ≤ P.card := by
    have h := s4w17_pair_nt_ge3 G z hrest S hzS f hno i0 p hFib0 hpF
    rw [hPdef]
    simpa [hTdef] using h
  have hQge3 : 3 ≤ Q.card := by
    have h := s4w17_pair_nt_ge3 G z hrest S hzS f hno i0 q hFib0 hqF
    rw [hQdef]
    simpa [hTdef] using h
  -- ### (C): p and q are adjacent
  have hC : G.Adj p q := by
    by_contra hpq
    have hdegp_eq : G.degree p = P.card := by
      have hsub : G.neighborFinset p ⊆ P := by
        intro x hx
        have hpx : G.Adj p x := (G.mem_neighborFinset p x).mp hx
        rcases hp_closed x hpx with hT | hxq
        · exact (hPmem x).mpr ⟨hpx, hT⟩
        · rw [hxq] at hpx; exact absurd hpx hpq
      have hsub2 : P ⊆ G.neighborFinset p := Finset.inter_subset_left
      calc G.degree p = (G.neighborFinset p).card := (G.card_neighborFinset_eq_degree p).symm
        _ = P.card := by rw [Finset.Subset.antisymm hsub hsub2]
    have hdegq_eq : G.degree q = Q.card := by
      have hsub : G.neighborFinset q ⊆ Q := by
        intro x hx
        have hqx : G.Adj q x := (G.mem_neighborFinset q x).mp hx
        rcases hq_closed x hqx with hT | hxp
        · exact (hQmem x).mpr ⟨hqx, hT⟩
        · rw [hxp] at hqx; exact absurd hqx (fun h => hpq h.symm)
      have hsub2 : Q ⊆ G.neighborFinset q := Finset.inter_subset_left
      calc G.degree q = (G.neighborFinset q).card := (G.card_neighborFinset_eq_degree q).symm
        _ = Q.card := by rw [Finset.Subset.antisymm hsub hsub2]
    have hPge4 : 4 ≤ P.card := by rw [← hdegp_eq]; exact hrest p hpW.1
    have hQge4 : 4 ≤ Q.card := by rw [← hdegq_eq]; exact hrest q hqW.1
    have hP_ne5 : P.card ≠ 5 := by
      intro hP5
      have hPT : P = T := Finset.eq_of_subset_of_card_le hPsub (by rw [hTcard, hP5])
      have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨t1, ht1Q⟩ := hQne
      have ht1T : t1 ∈ T := hQsub ht1Q
      have hpt1 : G.Adj p t1 := by
        have ht1P : t1 ∈ P := by rw [hPT]; exact ht1T
        exact (G.mem_neighborFinset p t1).mp (Finset.mem_inter.mp ht1P).1
      have ht1q : G.Adj q t1 := (G.mem_neighborFinset q t1).mp (Finset.mem_inter.mp ht1Q).1
      have herase : (T.erase t1).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_erase_of_mem ht1T, hTcard]; omega
      obtain ⟨t2, ht2⟩ := herase
      have ht2T : t2 ∈ T := (Finset.mem_erase.mp ht2).2
      have ht2ne : t2 ≠ t1 := (Finset.mem_erase.mp ht2).1
      have hpt2 : G.Adj p t2 := by
        have ht2P : t2 ∈ P := by rw [hPT]; exact ht2T
        exact (G.mem_neighborFinset p t2).mp (Finset.mem_inter.mp ht2P).1
      have hp1 : p ≠ t1 := fun h => hpnotT (h ▸ ht1T)
      have hp2 : p ≠ t2 := fun h => hpnotT (h ▸ ht2T)
      have h12 : t1 ≠ t2 := Ne.symm ht2ne
      refine s4w18_cds3_star G hLs hn p t1 t2 hpt1 hpt2 hp1 hp2 h12 ?_
      intro x
      by_cases hxD : x ∈ ({p, t1, t2} : Finset V)
      · exact Or.inl hxD
      · right
        by_cases hxT : x ∈ T
        · have hxP : x ∈ P := by rw [hPT]; exact hxT
          have hpx : G.Adj p x := (G.mem_neighborFinset p x).mp (Finset.mem_inter.mp hxP).1
          exact ⟨p, by simp, hpx.symm⟩
        · rcases hW_split x hxT with hxp | hxq | hxSg
          · rw [hxp] at hxD; exact absurd (by simp) hxD
          · rw [hxq]; exact ⟨t1, by simp, ht1q⟩
          · rcases two_dom x hxSg t1 ht1T t2 ht2T h12 with h | h
            · exact ⟨t1, by simp, h⟩
            · exact ⟨t2, by simp, h⟩
    have hQ_ne5 : Q.card ≠ 5 := by
      intro hQ5
      have hQT : Q = T := Finset.eq_of_subset_of_card_le hQsub (by rw [hTcard, hQ5])
      have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨s1, hs1P⟩ := hPne
      have hs1T : s1 ∈ T := hPsub hs1P
      have hqs1 : G.Adj q s1 := by
        have hs1Q : s1 ∈ Q := by rw [hQT]; exact hs1T
        exact (G.mem_neighborFinset q s1).mp (Finset.mem_inter.mp hs1Q).1
      have hs1p : G.Adj p s1 := (G.mem_neighborFinset p s1).mp (Finset.mem_inter.mp hs1P).1
      have herase : (T.erase s1).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_erase_of_mem hs1T, hTcard]; omega
      obtain ⟨s2, hs2⟩ := herase
      have hs2T : s2 ∈ T := (Finset.mem_erase.mp hs2).2
      have hs2ne : s2 ≠ s1 := (Finset.mem_erase.mp hs2).1
      have hqs2 : G.Adj q s2 := by
        have hs2Q : s2 ∈ Q := by rw [hQT]; exact hs2T
        exact (G.mem_neighborFinset q s2).mp (Finset.mem_inter.mp hs2Q).1
      have hq1 : q ≠ s1 := fun h => hqnotT (h ▸ hs1T)
      have hq2 : q ≠ s2 := fun h => hqnotT (h ▸ hs2T)
      have h12 : s1 ≠ s2 := Ne.symm hs2ne
      refine s4w18_cds3_star G hLs hn q s1 s2 hqs1 hqs2 hq1 hq2 h12 ?_
      intro x
      by_cases hxD : x ∈ ({q, s1, s2} : Finset V)
      · exact Or.inl hxD
      · right
        by_cases hxT : x ∈ T
        · have hxQ : x ∈ Q := by rw [hQT]; exact hxT
          have hqx : G.Adj q x := (G.mem_neighborFinset q x).mp (Finset.mem_inter.mp hxQ).1
          exact ⟨q, by simp, hqx.symm⟩
        · rcases hW_split x hxT with hxp | hxq | hxSg
          · rw [hxp]; exact ⟨s1, by simp, hs1p⟩
          · rw [hxq] at hxD; exact absurd (by simp) hxD
          · rcases two_dom x hxSg s1 hs1T s2 hs2T h12 with h | h
            · exact ⟨s1, by simp, h⟩
            · exact ⟨s2, by simp, h⟩
    have hP4 : P.card = 4 := by omega
    have hQ4 : Q.card = 4 := by omega
    -- ### unique missing elements `mup`, `muq`
    have hTPcard : (T \ P).card = 1 := by
      rw [Finset.card_sdiff_of_subset hPsub, hTcard, hP4]
    obtain ⟨mup, hmupEq⟩ := Finset.card_eq_one.mp hTPcard
    have hmup_T : mup ∈ T := by
      have h : mup ∈ T \ P := by rw [hmupEq]; simp
      exact (Finset.mem_sdiff.mp h).1
    have hmup_notP : mup ∉ P := by
      have h : mup ∈ T \ P := by rw [hmupEq]; simp
      exact (Finset.mem_sdiff.mp h).2
    have hP_char : ∀ t ∈ T, (t ∈ P ↔ t ≠ mup) := by
      intro t ht
      constructor
      · intro htP heq; exact hmup_notP (heq ▸ htP)
      · intro hne
        by_contra hnot
        have h : t ∈ T \ P := Finset.mem_sdiff.mpr ⟨ht, hnot⟩
        rw [hmupEq] at h
        exact hne (Finset.mem_singleton.mp h)
    have hTQcard : (T \ Q).card = 1 := by
      rw [Finset.card_sdiff_of_subset hQsub, hTcard, hQ4]
    obtain ⟨muq, hmuqEq⟩ := Finset.card_eq_one.mp hTQcard
    have hmuq_T : muq ∈ T := by
      have h : muq ∈ T \ Q := by rw [hmuqEq]; simp
      exact (Finset.mem_sdiff.mp h).1
    have hmuq_notQ : muq ∉ Q := by
      have h : muq ∈ T \ Q := by rw [hmuqEq]; simp
      exact (Finset.mem_sdiff.mp h).2
    have hQ_char : ∀ t ∈ T, (t ∈ Q ↔ t ≠ muq) := by
      intro t ht
      constructor
      · intro htQ heq; exact hmuq_notQ (heq ▸ htQ)
      · intro hne
        by_contra hnot
        have h : t ∈ T \ Q := Finset.mem_sdiff.mpr ⟨ht, hnot⟩
        rw [hmuqEq] at h
        exact hne (Finset.mem_singleton.mp h)
    -- ### isolation of `mup` in `G[T]`
    have hmup_iso : ∀ t ∈ T, ¬ G.Adj mup t := by
      intro t ht hadj
      have htne : t ≠ mup := fun h => by
        rw [h] at hadj; exact G.loopless.irrefl mup hadj
      have htP : t ∈ P := (hP_char t ht).mpr htne
      have hpt : G.Adj p t := (G.mem_neighborFinset p t).mp (Finset.mem_inter.mp htP).1
      have hEx : ∃ t2, t2 ∈ P ∧ t2 ≠ t ∧ (t ∈ Q ∨ t2 ∈ Q) := by
        by_cases htQ : t ∈ Q
        · have hne : (P.erase t).Nonempty := by
            apply Finset.card_pos.mp
            rw [Finset.card_erase_of_mem htP, hP4]; omega
          obtain ⟨t2, ht2⟩ := hne
          exact ⟨t2, (Finset.mem_erase.mp ht2).2, (Finset.mem_erase.mp ht2).1, Or.inl htQ⟩
        · have hinter : 0 < (P ∩ Q).card := by
            have h1 := Finset.card_union_add_card_inter P Q
            have h2 : (P ∪ Q).card ≤ T.card :=
              Finset.card_le_card (Finset.union_subset hPsub hQsub)
            rw [hTcard] at h2
            rw [hP4, hQ4] at h1
            omega
          obtain ⟨t2, ht2⟩ := Finset.card_pos.mp hinter
          have ht2P : t2 ∈ P := (Finset.mem_inter.mp ht2).1
          have ht2Q : t2 ∈ Q := (Finset.mem_inter.mp ht2).2
          refine ⟨t2, ht2P, ?_, Or.inr ht2Q⟩
          intro heq
          exact htQ (heq ▸ ht2Q)
      obtain ⟨t2, ht2P, ht2ne, htQor⟩ := hEx
      have hpt2 : G.Adj p t2 := (G.mem_neighborFinset p t2).mp (Finset.mem_inter.mp ht2P).1
      have ht2T : t2 ∈ T := hPsub ht2P
      have hp_t : p ≠ t := fun h => hpnotT (h ▸ ht)
      have hp_t2 : p ≠ t2 := fun h => hpnotT (h ▸ ht2T)
      have htt2 : t ≠ t2 := Ne.symm ht2ne
      refine s4w18_cds3_star G hLs hn p t t2 hpt hpt2 hp_t hp_t2 htt2 ?_
      intro x
      by_cases hxD : x ∈ ({p, t, t2} : Finset V)
      · exact Or.inl hxD
      · right
        by_cases hxT : x ∈ T
        · by_cases hxm : x = mup
          · subst hxm
            exact ⟨t, by simp, hadj⟩
          · have hxP : x ∈ P := (hP_char x hxT).mpr hxm
            have hpx : G.Adj p x := (G.mem_neighborFinset p x).mp (Finset.mem_inter.mp hxP).1
            exact ⟨p, by simp, hpx.symm⟩
        · rcases hW_split x hxT with hxp | hxq | hxSg
          · rw [hxp] at hxD; exact absurd (by simp) hxD
          · rw [hxq]; rcases htQor with htQ | ht2Q
            · exact ⟨t, by simp, (G.mem_neighborFinset q t).mp (Finset.mem_inter.mp htQ).1⟩
            · exact ⟨t2, by simp, (G.mem_neighborFinset q t2).mp (Finset.mem_inter.mp ht2Q).1⟩
          · rcases two_dom x hxSg t ht t2 ht2T htt2 with h | h
            · exact ⟨t, by simp, h⟩
            · exact ⟨t2, by simp, h⟩
    -- ### isolation of `muq` in `G[T]`
    have hmuq_iso : ∀ t ∈ T, ¬ G.Adj muq t := by
      intro t ht hadj
      have htne : t ≠ muq := fun h => by
        rw [h] at hadj; exact G.loopless.irrefl muq hadj
      have htQ : t ∈ Q := (hQ_char t ht).mpr htne
      have hqt : G.Adj q t := (G.mem_neighborFinset q t).mp (Finset.mem_inter.mp htQ).1
      have hEx : ∃ s2, s2 ∈ Q ∧ s2 ≠ t ∧ (t ∈ P ∨ s2 ∈ P) := by
        by_cases htP : t ∈ P
        · have hne : (Q.erase t).Nonempty := by
            apply Finset.card_pos.mp
            rw [Finset.card_erase_of_mem htQ, hQ4]; omega
          obtain ⟨s2, hs2⟩ := hne
          exact ⟨s2, (Finset.mem_erase.mp hs2).2, (Finset.mem_erase.mp hs2).1, Or.inl htP⟩
        · have hinter : 0 < (P ∩ Q).card := by
            have h1 := Finset.card_union_add_card_inter P Q
            have h2 : (P ∪ Q).card ≤ T.card :=
              Finset.card_le_card (Finset.union_subset hPsub hQsub)
            rw [hTcard] at h2
            rw [hP4, hQ4] at h1
            omega
          obtain ⟨s2, hs2⟩ := Finset.card_pos.mp hinter
          have hs2P : s2 ∈ P := (Finset.mem_inter.mp hs2).1
          have hs2Q : s2 ∈ Q := (Finset.mem_inter.mp hs2).2
          refine ⟨s2, hs2Q, ?_, Or.inr hs2P⟩
          intro heq
          exact htP (heq ▸ hs2P)
      obtain ⟨s2, hs2Q, hs2ne, htPor⟩ := hEx
      have hqs2 : G.Adj q s2 := (G.mem_neighborFinset q s2).mp (Finset.mem_inter.mp hs2Q).1
      have hs2T : s2 ∈ T := hQsub hs2Q
      have hq_t : q ≠ t := fun h => hqnotT (h ▸ ht)
      have hq_s2 : q ≠ s2 := fun h => hqnotT (h ▸ hs2T)
      have htt2 : t ≠ s2 := Ne.symm hs2ne
      refine s4w18_cds3_star G hLs hn q t s2 hqt hqs2 hq_t hq_s2 htt2 ?_
      intro x
      by_cases hxD : x ∈ ({q, t, s2} : Finset V)
      · exact Or.inl hxD
      · right
        by_cases hxT : x ∈ T
        · by_cases hxm : x = muq
          · subst hxm
            exact ⟨t, by simp, hadj⟩
          · have hxQ : x ∈ Q := (hQ_char x hxT).mpr hxm
            have hqx : G.Adj q x := (G.mem_neighborFinset q x).mp (Finset.mem_inter.mp hxQ).1
            exact ⟨q, by simp, hqx.symm⟩
        · rcases hW_split x hxT with hxp | hxq | hxSg
          · rw [hxp]; rcases htPor with htP | hs2P
            · exact ⟨t, by simp, (G.mem_neighborFinset p t).mp (Finset.mem_inter.mp htP).1⟩
            · exact ⟨s2, by simp, (G.mem_neighborFinset p s2).mp (Finset.mem_inter.mp hs2P).1⟩
          · rw [hxq] at hxD; exact absurd (by simp) hxD
          · rcases two_dom x hxSg t ht s2 hs2T htt2 with h | h
            · exact ⟨t, by simp, h⟩
            · exact ⟨s2, by simp, h⟩
    -- ### isolation of singleton misses in `G[T]`
    have hmiss_iso : ∀ v ∈ Sg, ∀ t ∈ T, ¬ G.Adj (miss v) t := by
      intro v hv t ht hadj
      have hmt : miss v ∈ T := (miss_spec v hv).1
      have htne : t ≠ miss v := fun h => by
        rw [h] at hadj; exact G.loopless.irrefl (miss v) hadj
      have hvt : G.Adj v t := ((miss_spec v hv).2.1 t ht).mpr htne
      have hEx : ∃ t2, t2 ∈ T ∧ t2 ≠ miss v ∧ t2 ≠ t := by
        have h1 : (T.erase (miss v)).card = 4 := by
          rw [Finset.card_erase_of_mem hmt, hTcard]
        have htmem : t ∈ T.erase (miss v) := Finset.mem_erase.mpr ⟨htne, ht⟩
        have h2 : ((T.erase (miss v)).erase t).card = 3 := by
          rw [Finset.card_erase_of_mem htmem, h1]
        have hne : ((T.erase (miss v)).erase t).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨t2, ht2⟩ := hne
        have ht2' := Finset.mem_erase.mp ht2
        have ht2'' := Finset.mem_erase.mp ht2'.2
        exact ⟨t2, ht2''.2, ht2''.1, ht2'.1⟩
      obtain ⟨t2, ht2T, ht2m, ht2t⟩ := hEx
      have hvt2 : G.Adj v t2 := ((miss_spec v hv).2.1 t2 ht2T).mpr ht2m
      have hvnotT : v ∉ T := hSg_notT v hv
      have hvt_ne : v ≠ t := fun h => hvnotT (h ▸ ht)
      have hvt2_ne : v ≠ t2 := fun h => hvnotT (h ▸ ht2T)
      have htt2 : t ≠ t2 := Ne.symm ht2t
      have hitP : t ∈ P ∨ t2 ∈ P := by
        by_contra hc; push_neg at hc
        have h1 : t = mup := by
          by_contra hne; exact hc.1 ((hP_char t ht).mpr hne)
        have h2 : t2 = mup := by
          by_contra hne; exact hc.2 ((hP_char t2 ht2T).mpr hne)
        exact ht2t (h2.trans h1.symm)
      have hitQ : t ∈ Q ∨ t2 ∈ Q := by
        by_contra hc; push_neg at hc
        have h1 : t = muq := by
          by_contra hne; exact hc.1 ((hQ_char t ht).mpr hne)
        have h2 : t2 = muq := by
          by_contra hne; exact hc.2 ((hQ_char t2 ht2T).mpr hne)
        exact ht2t (h2.trans h1.symm)
      refine s4w18_cds3_star G hLs hn v t t2 hvt hvt2 hvt_ne hvt2_ne htt2 ?_
      intro x
      by_cases hxD : x ∈ ({v, t, t2} : Finset V)
      · exact Or.inl hxD
      · right
        by_cases hxT : x ∈ T
        · by_cases hxm : x = miss v
          · subst hxm
            exact ⟨t, by simp, hadj⟩
          · have hvx : G.Adj v x := ((miss_spec v hv).2.1 x hxT).mpr hxm
            exact ⟨v, by simp, hvx.symm⟩
        · rcases hW_split x hxT with hxp | hxq | hxSg
          · rw [hxp]; rcases hitP with htP | ht2P
            · exact ⟨t, by simp, (G.mem_neighborFinset p t).mp (Finset.mem_inter.mp htP).1⟩
            · exact ⟨t2, by simp, (G.mem_neighborFinset p t2).mp (Finset.mem_inter.mp ht2P).1⟩
          · rw [hxq]; rcases hitQ with htQ | ht2Q
            · exact ⟨t, by simp, (G.mem_neighborFinset q t).mp (Finset.mem_inter.mp htQ).1⟩
            · exact ⟨t2, by simp, (G.mem_neighborFinset q t2).mp (Finset.mem_inter.mp ht2Q).1⟩
          · rcases two_dom x hxSg t ht t2 ht2T htt2 with h | h
            · exact ⟨t, by simp, h⟩
            · exact ⟨t2, by simp, h⟩
    -- ### the set `U` of misses
    set U : Finset V := insert mup (insert muq (Sg.image miss)) with hUdef
    have hUsub : U ⊆ T := by
      intro x hx
      rw [hUdef] at hx
      rcases Finset.mem_insert.mp hx with h | hx
      · exact h ▸ hmup_T
      rcases Finset.mem_insert.mp hx with h | hx
      · exact h ▸ hmuq_T
      rw [Finset.mem_image] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      exact (miss_spec v hv).1
    have hp_notSg : p ∉ Sg := fun h => hSg_notF0 p h hpF
    have hq_notSg : q ∉ Sg := fun h => hSg_notF0 q h hqF
    -- ### Step 3
    have hStep3 : ∀ v ∈ Sg, ∀ w ∈ Sg, miss v ≠ miss w → ∀ t ∈ T, t ∉ U → False := by
      intro v hv w hw hne t htT htU
      have htmissv : t ≠ miss v := fun h => htU (by
        rw [hUdef]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v, hv, h.symm⟩)))
      have htmissw : t ≠ miss w := fun h => htU (by
        rw [hUdef]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨w, hw, h.symm⟩)))
      have hvt : G.Adj v t := ((miss_spec v hv).2.1 t htT).mpr htmissv
      have hwt : G.Adj w t := ((miss_spec w hw).2.1 t htT).mpr htmissw
      have hvw : v ≠ w := fun h => hne (by rw [h])
      have hvnotT : v ∉ T := hSg_notT v hv
      have hwT : w ∉ T := hSg_notT w hw
      have hvtne : v ≠ t := fun h => hvnotT (h ▸ htT)
      have hwtne : w ≠ t := fun h => hwT (h ▸ htT)
      have htne_mup : t ≠ mup := fun h => htU (by rw [hUdef, h]; exact Finset.mem_insert_self _ _)
      have htne_muq : t ≠ muq := fun h => htU (by
        rw [hUdef, h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have htP : t ∈ P := (hP_char t htT).mpr htne_mup
      have htQ : t ∈ Q := (hQ_char t htT).mpr htne_muq
      have hpt : G.Adj p t := (G.mem_neighborFinset p t).mp (Finset.mem_inter.mp htP).1
      have hqt : G.Adj q t := (G.mem_neighborFinset q t).mp (Finset.mem_inter.mp htQ).1
      refine s4w18_cds3_star G hLs hn t v w hvt.symm hwt.symm
        (Ne.symm hvtne) (Ne.symm hwtne) hvw ?_
      intro x
      by_cases hxD : x ∈ ({t, v, w} : Finset V)
      · exact Or.inl hxD
      · right
        by_cases hxT : x ∈ T
        · by_cases hxm : x = miss v
          · subst hxm
            have hwv : G.Adj w (miss v) := ((miss_spec w hw).2.1 (miss v) hxT).mpr hne
            exact ⟨w, by simp, hwv.symm⟩
          · have hvx : G.Adj v x := ((miss_spec v hv).2.1 x hxT).mpr hxm
            exact ⟨v, by simp, hvx.symm⟩
        · rcases hW_split x hxT with hxp | hxq | hxSg
          · rw [hxp]; exact ⟨t, by simp, hpt⟩
          · rw [hxq]; exact ⟨t, by simp, hqt⟩
          · have htmissx : t ≠ miss x := fun h => htU (by
              rw [hUdef]
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, hxSg, h.symm⟩)))
            exact ⟨t, by simp, ((miss_spec x hxSg).2.1 t htT).mpr htmissx⟩
    -- ### Step 4
    have hStep4 : U = T → False := by
      intro hUT
      have hzU : z ∈ U := by rw [hUT]; exact hzT
      have hz_iso : ∀ t ∈ T, ¬ G.Adj z t := by
        rw [hUdef] at hzU
        rcases Finset.mem_insert.mp hzU with h | hzU
        · intro t ht; rw [h]; exact hmup_iso t ht
        rcases Finset.mem_insert.mp hzU with h | hzU
        · intro t ht; rw [h]; exact hmuq_iso t ht
        · rw [Finset.mem_image] at hzU
          obtain ⟨v, hv, hvz⟩ := hzU
          intro t ht; rw [← hvz]; exact hmiss_iso v hv t ht
      set A : Finset V := Sg.filter (fun v => miss v ≠ z) with hAdef
      have hAsub : A ⊆ G.neighborFinset z := by
        intro x hx
        rw [hAdef, Finset.mem_filter] at hx
        obtain ⟨hxSg, hxne⟩ := hx
        exact (G.mem_neighborFinset z x).mpr
          (((miss_spec x hxSg).2.1 z hzT).mpr (Ne.symm hxne)).symm
      have hUcover : U \ {z} ⊆ (A.image miss) ∪ (({mup, muq} : Finset V) \ {z}) := by
        intro x hx
        have hxU : x ∈ U := (Finset.mem_sdiff.mp hx).1
        have hxz : x ≠ z := fun h => (Finset.mem_sdiff.mp hx).2 (by rw [h]; simp)
        rw [hUdef] at hxU
        rcases Finset.mem_insert.mp hxU with h | hxU
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨by rw [h]; simp, by simpa using hxz⟩)
        rcases Finset.mem_insert.mp hxU with h | hxU
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨by rw [h]; simp, by simpa using hxz⟩)
        · rw [Finset.mem_image] at hxU
          obtain ⟨v, hv, hvx⟩ := hxU
          have hvA : v ∈ A := by
            rw [hAdef, Finset.mem_filter]
            refine ⟨hv, ?_⟩
            rw [hvx]; exact hxz
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, hvA, hvx⟩)
      have hcardUdiff : (U \ {z}).card = 4 := by
        have hzU' : z ∈ U := by rw [hUT]; exact hzT
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hzU'), hUT, hTcard,
          Finset.card_singleton]
      have hAU : 4 ≤ A.card + (({mup, muq} : Finset V) \ {z}).card := by
        have h1 : (U \ {z}).card ≤ ((A.image miss) ∪ (({mup, muq} : Finset V) \ {z})).card :=
          Finset.card_le_card hUcover
        have h2 := Finset.card_union_le (A.image miss) (({mup, muq} : Finset V) \ {z})
        have h3 : (A.image miss).card ≤ A.card := Finset.card_image_le
        omega
      have hAle : A.card ≤ G.degree z := by
        rw [← G.card_neighborFinset_eq_degree z]
        exact Finset.card_le_card hAsub
      by_cases h1 : z = mup
      · by_cases h2 : z = muq
        · have hsdiff : (({mup, muq} : Finset V) \ {z}).card = 0 := by
            rw [← h1, ← h2]; simp
          omega
        · have hsdiff : (({mup, muq} : Finset V) \ {z}).card ≤ 1 := by
            have hsub : (({mup, muq} : Finset V) \ {z}) ⊆ {muq} := by
              intro x hx
              have hx' := Finset.mem_sdiff.mp hx
              have hx1 : x ∈ ({mup, muq} : Finset V) := hx'.1
              have hxz : x ≠ z := fun h => hx'.2 (by rw [h]; simp)
              rw [Finset.mem_insert, Finset.mem_singleton] at hx1
              rw [Finset.mem_singleton]
              rcases hx1 with hxm | hxm
              · exact absurd (hxm.trans h1.symm) hxz
              · exact hxm
            calc (({mup, muq} : Finset V) \ {z}).card ≤ ({muq} : Finset V).card :=
                  Finset.card_le_card hsub
              _ = 1 := Finset.card_singleton _
          have hzq : G.Adj q z := by
            have hzQ : z ∈ Q := (hQ_char z hzT).mpr h2
            exact (G.mem_neighborFinset q z).mp (Finset.mem_inter.mp hzQ).1
          have hqN : q ∈ G.neighborFinset z := (G.mem_neighborFinset z q).mpr hzq.symm
          have hqnotA : q ∉ A := by
            intro hc
            rw [hAdef, Finset.mem_filter] at hc
            exact hq_notSg hc.1
          have hsub2 : A ∪ {q} ⊆ G.neighborFinset z := by
            intro x hx
            rcases Finset.mem_union.mp hx with h | h
            · exact hAsub h
            · rw [Finset.mem_singleton.mp h]; exact hqN
          have hdisj : Disjoint A {q} := Finset.disjoint_singleton_right.mpr hqnotA
          have hcard2 : (A ∪ {q}).card = A.card + 1 := by
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
          have hdegA : (A ∪ {q}).card ≤ G.degree z := by
            rw [← G.card_neighborFinset_eq_degree z]
            exact Finset.card_le_card hsub2
          omega
      · by_cases h2 : z = muq
        · have hsdiff : (({mup, muq} : Finset V) \ {z}).card ≤ 1 := by
            have hsub : (({mup, muq} : Finset V) \ {z}) ⊆ {mup} := by
              intro x hx
              have hx' := Finset.mem_sdiff.mp hx
              have hx1 : x ∈ ({mup, muq} : Finset V) := hx'.1
              have hxz : x ≠ z := fun h => hx'.2 (by rw [h]; simp)
              rw [Finset.mem_insert, Finset.mem_singleton] at hx1
              rw [Finset.mem_singleton]
              rcases hx1 with hxm | hxm
              · exact hxm
              · exact absurd (hxm.trans h2.symm) hxz
            calc (({mup, muq} : Finset V) \ {z}).card ≤ ({mup} : Finset V).card :=
                  Finset.card_le_card hsub
              _ = 1 := Finset.card_singleton _
          have hzq : G.Adj p z := by
            have hzP : z ∈ P := (hP_char z hzT).mpr h1
            exact (G.mem_neighborFinset p z).mp (Finset.mem_inter.mp hzP).1
          have hpN : p ∈ G.neighborFinset z := (G.mem_neighborFinset z p).mpr hzq.symm
          have hpnotA : p ∉ A := by
            intro hc
            rw [hAdef, Finset.mem_filter] at hc
            exact hp_notSg hc.1
          have hsub2 : A ∪ {p} ⊆ G.neighborFinset z := by
            intro x hx
            rcases Finset.mem_union.mp hx with h | h
            · exact hAsub h
            · rw [Finset.mem_singleton.mp h]; exact hpN
          have hdisj : Disjoint A {p} := Finset.disjoint_singleton_right.mpr hpnotA
          have hcard2 : (A ∪ {p}).card = A.card + 1 := by
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
          have hdegA : (A ∪ {p}).card ≤ G.degree z := by
            rw [← G.card_neighborFinset_eq_degree z]
            exact Finset.card_le_card hsub2
          omega
        · have hsdiff : (({mup, muq} : Finset V) \ {z}).card ≤ 2 := by
            have hsub : (({mup, muq} : Finset V) \ {z}) ⊆ ({mup, muq} : Finset V) :=
              Finset.sdiff_subset
            have h2c : ({mup, muq} : Finset V).card ≤ 2 := Finset.card_insert_le _ _
            exact le_trans (Finset.card_le_card hsub) h2c
          have hzp : G.Adj p z := by
            have hzP : z ∈ P := (hP_char z hzT).mpr h1
            exact (G.mem_neighborFinset p z).mp (Finset.mem_inter.mp hzP).1
          have hzq : G.Adj q z := by
            have hzQ : z ∈ Q := (hQ_char z hzT).mpr h2
            exact (G.mem_neighborFinset q z).mp (Finset.mem_inter.mp hzQ).1
          have hpN : p ∈ G.neighborFinset z := (G.mem_neighborFinset z p).mpr hzp.symm
          have hqN : q ∈ G.neighborFinset z := (G.mem_neighborFinset z q).mpr hzq.symm
          have hpnotA : p ∉ A := by
            intro hc
            rw [hAdef, Finset.mem_filter] at hc
            exact hp_notSg hc.1
          have hqnotA : q ∉ A := by
            intro hc
            rw [hAdef, Finset.mem_filter] at hc
            exact hq_notSg hc.1
          have hsub2 : A ∪ {p, q} ⊆ G.neighborFinset z := by
            intro x hx
            rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with h | hxp | hxq
            · exact hAsub h
            · rw [hxp]; exact hpN
            · rw [hxq]; exact hqN
          have hcard2 : (A ∪ {p, q}).card = A.card + 2 := by
            have hdisjpq : Disjoint A ({p, q} : Finset V) := by
              rw [Finset.disjoint_left]
              intro x hxA hxpq
              rcases Finset.mem_insert.mp hxpq with hxp | hxpq
              · rw [hxp] at hxA; exact hpnotA hxA
              · have hxq := Finset.mem_singleton.mp hxpq
                rw [hxq] at hxA; exact hqnotA hxA
            have hpq2 : ({p, q} : Finset V).card = 2 := by simp [hpqne]
            rw [Finset.card_union_of_disjoint hdisjpq, hpq2]
          have hdegA : (A ∪ {p, q}).card ≤ G.degree z := by
            rw [← G.card_neighborFinset_eq_degree z]
            exact Finset.card_le_card hsub2
          omega
    -- ### Step 5
    have hStep5 : (∃ mu : V, ∀ v ∈ Sg, miss v = mu) → False := by
      rintro ⟨mu, hmu⟩
      have hSg_ne : Sg.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v0, hv0⟩ := hSg_ne
      by_cases hmu_ne : mu ≠ z
      · have hsub : Sg ⊆ G.neighborFinset z := by
          intro v hv
          have hmv : miss v = mu := hmu v hv
          have h' : G.Adj v z :=
            ((miss_spec v hv).2.1 z hzT).mpr (by rw [hmv]; exact Ne.symm hmu_ne)
          exact (G.mem_neighborFinset z v).mpr h'.symm
        have hle := Finset.card_le_card hsub
        rw [hSg_card] at hle
        rw [G.card_neighborFinset_eq_degree z] at hle
        omega
      · have hmuz : mu = z := by by_contra h; exact hmu_ne h
        have hmissz : ∀ v ∈ Sg, miss v = z := fun v hv => by rw [hmu v hv, hmuz]
        have hzT_iso : ∀ t ∈ T, ¬ G.Adj z t := by
          have h := hmiss_iso v0 hv0
          rw [hmissz v0 hv0] at h
          exact h
        by_cases hzPQ : z ∈ P ∨ z ∈ Q
        · have hex : ∃ t, t ∈ P ∩ Q ∧ t ≠ z := by
            have hc : 3 ≤ (P ∩ Q).card := by
              have h1 := Finset.card_union_add_card_inter P Q
              have h2 : (P ∪ Q).card ≤ T.card :=
                Finset.card_le_card (Finset.union_subset hPsub hQsub)
              rw [hTcard] at h2
              rw [hP4, hQ4] at h1
              omega
            by_contra hcon; push_neg at hcon
            have hsub : P ∩ Q ⊆ {z} := by
              intro x hx
              rw [Finset.mem_singleton]
              by_contra hxz
              exact absurd (hcon x hx) hxz
            have h2 := Finset.card_le_card hsub
            rw [Finset.card_singleton] at h2
            omega
          obtain ⟨t, ht, htz⟩ := hex
          have htP : t ∈ P := (Finset.mem_inter.mp ht).1
          have htQ : t ∈ Q := (Finset.mem_inter.mp ht).2
          have htT : t ∈ T := hPsub htP
          have hv0notT : v0 ∉ T := hSg_notT v0 hv0
          have hne3 : v0 ≠ p := by
            intro h; exact hp_notSg (h ▸ hv0)
          rcases hzPQ with hzP | hzQ
          · -- D = {t, v0, p}
            have htv0 : G.Adj t v0 := by
              have h' : G.Adj v0 t := ((miss_spec v0 hv0).2.1 t htT).mpr
                (by rw [hmissz v0 hv0]; exact htz)
              exact h'.symm
            have htp : G.Adj t p := by
              have h' : G.Adj p t := (G.mem_neighborFinset p t).mp (Finset.mem_inter.mp htP).1
              exact h'.symm
            have hne1 : t ≠ v0 := fun h => hv0notT (h ▸ htT)
            have hne2 : t ≠ p := fun h => hpnotT (h ▸ htT)
            refine s4w18_cds3_star G hLs hn t v0 p htv0 htp hne1 hne2 hne3 ?_
            intro x
            by_cases hxD : x ∈ ({t, v0, p} : Finset V)
            · exact Or.inl hxD
            · right
              by_cases hxT : x ∈ T
              · by_cases hxz : x = z
                · rw [hxz]
                  have hzp : G.Adj z p := by
                    have h' : G.Adj p z :=
                      (G.mem_neighborFinset p z).mp (Finset.mem_inter.mp hzP).1
                    exact h'.symm
                  exact ⟨p, by simp, hzp⟩
                · have hvx : G.Adj v0 x := ((miss_spec v0 hv0).2.1 x hxT).mpr
                    (by rw [hmissz v0 hv0]; exact hxz)
                  exact ⟨v0, by simp, hvx.symm⟩
              · rcases hW_split x hxT with hxp | hxq | hxSg
                · rw [hxp] at hxD; exact absurd (by simp) hxD
                · rw [hxq]; have hqt : G.Adj q t := (G.mem_neighborFinset q t).mp
                    (Finset.mem_inter.mp htQ).1
                  exact ⟨t, by simp, hqt⟩
                · have h' : G.Adj x t := ((miss_spec x hxSg).2.1 t htT).mpr
                    (by rw [hmissz x hxSg]; exact htz)
                  exact ⟨t, by simp, h'⟩
          · -- D = {t, v0, q}
            have htv0 : G.Adj t v0 := by
              have h' : G.Adj v0 t := ((miss_spec v0 hv0).2.1 t htT).mpr
                (by rw [hmissz v0 hv0]; exact htz)
              exact h'.symm
            have htq : G.Adj t q := by
              have h' : G.Adj q t := (G.mem_neighborFinset q t).mp (Finset.mem_inter.mp htQ).1
              exact h'.symm
            have hne1 : t ≠ v0 := fun h => hv0notT (h ▸ htT)
            have hne2 : t ≠ q := fun h => hqnotT (h ▸ htT)
            have hne3' : v0 ≠ q := by
              intro h; exact hq_notSg (h ▸ hv0)
            refine s4w18_cds3_star G hLs hn t v0 q htv0 htq hne1 hne2 hne3' ?_
            intro x
            by_cases hxD : x ∈ ({t, v0, q} : Finset V)
            · exact Or.inl hxD
            · right
              by_cases hxT : x ∈ T
              · by_cases hxz : x = z
                · rw [hxz]
                  have hzq : G.Adj z q := by
                    have h' : G.Adj q z :=
                      (G.mem_neighborFinset q z).mp (Finset.mem_inter.mp hzQ).1
                    exact h'.symm
                  exact ⟨q, by simp, hzq⟩
                · have hvx : G.Adj v0 x := ((miss_spec v0 hv0).2.1 x hxT).mpr
                    (by rw [hmissz v0 hv0]; exact hxz)
                  exact ⟨v0, by simp, hvx.symm⟩
              · rcases hW_split x hxT with hxp | hxq | hxSg
                · rw [hxp]; have hpt : G.Adj p t := (G.mem_neighborFinset p t).mp
                    (Finset.mem_inter.mp htP).1
                  exact ⟨t, by simp, hpt⟩
                · rw [hxq] at hxD; exact absurd (by simp) hxD
                · have h' : G.Adj x t := ((miss_spec x hxSg).2.1 t htT).mpr
                    (by rw [hmissz x hxSg]; exact htz)
                  exact ⟨t, by simp, h'⟩
        · -- neither: z isolated
          have hzP : z ∉ P := fun h => hzPQ (Or.inl h)
          have hzQ : z ∉ Q := fun h => hzPQ (Or.inr h)
          have hempty : G.neighborFinset z = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro x hx
            have hzx : G.Adj z x := (G.mem_neighborFinset z x).mp hx
            by_cases hxT : x ∈ T
            · exact hzT_iso x hxT hzx
            · rcases hW_split x hxT with hxp | hxq | hxSg
              · rw [hxp] at hzx
                exact hzP (Finset.mem_inter.mpr
                  ⟨(G.mem_neighborFinset p z).mpr hzx.symm, hzT⟩)
              · rw [hxq] at hzx
                exact hzQ (Finset.mem_inter.mpr
                  ⟨(G.mem_neighborFinset q z).mpr hzx.symm, hzT⟩)
              · have hne : z ≠ miss x := ((miss_spec x hxSg).2.1 z hzT).mp hzx.symm
                exact hne (hmissz x hxSg).symm
          have hne2 : 1 < Fintype.card V := by omega
          obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card hne2 z
          obtain ⟨w, hw⟩ := s4w18_exists_adj_of_connected G hConn (y := y) hy
          have hmem : w ∈ G.neighborFinset z := (G.mem_neighborFinset z w).mpr hw
          rw [hempty] at hmem
          exact Finset.notMem_empty w hmem
    -- ### conclude the `p ≁ q` branch
    by_cases hall : ∃ mu : V, ∀ v ∈ Sg, miss v = mu
    · exact hStep5 hall
    · obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (show 0 < Sg.card by rw [hSg_card]; omega)
      have hnotall : ∃ w ∈ Sg, miss w ≠ miss v0 := by
        by_contra hc; push_neg at hc
        exact hall ⟨miss v0, fun x hx => hc x hx⟩
      obtain ⟨w, hw, hne⟩ := hnotall
      have hTUsub : T ⊆ U := by
        intro t htT
        by_contra htU
        exact hStep3 v0 hv0 w hw (Ne.symm hne) t htT htU
      have hUT : U = T := Finset.Subset.antisymm hUsub hTUsub
      exact hStep4 hUT
  -- ### (B): singleton misses, and the Hamilton path
  have hp_notSg : p ∉ Sg := fun h => hSg_notF0 p h hpF
  have hq_notSg : q ∉ Sg := fun h => hSg_notF0 q h hqF
  set Im : Finset V := Sg.image miss with hImdef
  have hIm_sub : Im ⊆ T := by
    intro x hx
    rw [hImdef, Finset.mem_image] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    exact (miss_spec v hv).1
  have hzIm : z ∈ Im := by
    by_contra hz
    have hsub : Sg ⊆ G.neighborFinset z := by
      intro v hv
      have hne : miss v ≠ z := fun h => hz (by rw [hImdef]; exact Finset.mem_image.mpr ⟨v, hv, h⟩)
      have h' : G.Adj v z := ((miss_spec v hv).2.1 z hzT).mpr (Ne.symm hne)
      exact (G.mem_neighborFinset z v).mpr h'.symm
    have hle := Finset.card_le_card hsub
    rw [hSg_card] at hle
    rw [G.card_neighborFinset_eq_degree z] at hle
    omega
  have hP_ne5_pq : P.card ≠ 5 := by
    intro hP5
    have hPT : P = T := Finset.eq_of_subset_of_card_le hPsub (by rw [hTcard, hP5])
    have hTne : (T.erase z).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hzT, hTcard]
      omega
    obtain ⟨t2, ht2⟩ := hTne
    have ht2T : t2 ∈ T := (Finset.mem_erase.mp ht2).2
    have ht2ne : t2 ≠ z := (Finset.mem_erase.mp ht2).1
    have hpz : G.Adj p z := by
      have hzP : z ∈ P := by rw [hPT]; exact hzT
      exact (G.mem_neighborFinset p z).mp (Finset.mem_inter.mp hzP).1
    have hpt2 : G.Adj p t2 := by
      have ht2P : t2 ∈ P := by rw [hPT]; exact ht2T
      exact (G.mem_neighborFinset p t2).mp (Finset.mem_inter.mp ht2P).1
    have hpz_ne : p ≠ z := fun h => hpnotT (h ▸ hzT)
    have hpt2_ne : p ≠ t2 := fun h => hpnotT (h ▸ ht2T)
    have hzt2 : z ≠ t2 := Ne.symm ht2ne
    refine s4w18_cds3_star G hLs hn p z t2 hpz hpt2 hpz_ne hpt2_ne hzt2 ?_
    intro x
    by_cases hxD : x ∈ ({p, z, t2} : Finset V)
    · exact Or.inl hxD
    · right
      by_cases hxT : x ∈ T
      · have hxP : x ∈ P := by rw [hPT]; exact hxT
        have hpx : G.Adj p x := (G.mem_neighborFinset p x).mp (Finset.mem_inter.mp hxP).1
        exact ⟨p, by simp, hpx.symm⟩
      · rcases hW_split x hxT with hxp | hxq | hxSg
        · rw [hxp] at hxD; exact absurd (by simp) hxD
        · rw [hxq]; exact ⟨p, by simp, hC.symm⟩
        · rcases two_dom x hxSg z hzT t2 ht2T hzt2 with h | h
          · exact ⟨z, by simp, h⟩
          · exact ⟨t2, by simp, h⟩
  have hQ_ne5_pq : Q.card ≠ 5 := by
    intro hQ5
    have hQT : Q = T := Finset.eq_of_subset_of_card_le hQsub (by rw [hTcard, hQ5])
    have hTne : (T.erase z).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hzT, hTcard]
      omega
    obtain ⟨t2, ht2⟩ := hTne
    have ht2T : t2 ∈ T := (Finset.mem_erase.mp ht2).2
    have ht2ne : t2 ≠ z := (Finset.mem_erase.mp ht2).1
    have hqz : G.Adj q z := by
      have hzQ : z ∈ Q := by rw [hQT]; exact hzT
      exact (G.mem_neighborFinset q z).mp (Finset.mem_inter.mp hzQ).1
    have hqt2 : G.Adj q t2 := by
      have ht2Q : t2 ∈ Q := by rw [hQT]; exact ht2T
      exact (G.mem_neighborFinset q t2).mp (Finset.mem_inter.mp ht2Q).1
    have hqz_ne : q ≠ z := fun h => hqnotT (h ▸ hzT)
    have hqt2_ne : q ≠ t2 := fun h => hqnotT (h ▸ ht2T)
    have hzt2 : z ≠ t2 := Ne.symm ht2ne
    refine s4w18_cds3_star G hLs hn q z t2 hqz hqt2 hqz_ne hqt2_ne hzt2 ?_
    intro x
    by_cases hxD : x ∈ ({q, z, t2} : Finset V)
    · exact Or.inl hxD
    · right
      by_cases hxT : x ∈ T
      · have hxQ : x ∈ Q := by rw [hQT]; exact hxT
        have hqx : G.Adj q x := (G.mem_neighborFinset q x).mp (Finset.mem_inter.mp hxQ).1
        exact ⟨q, by simp, hqx.symm⟩
      · rcases hW_split x hxT with hxp | hxq | hxSg
        · rw [hxp]; exact ⟨q, by simp, hC⟩
        · rw [hxq] at hxD; exact absurd (by simp) hxD
        · rcases two_dom x hxSg z hzT t2 ht2T hzt2 with h | h
          · exact ⟨z, by simp, h⟩
          · exact ⟨t2, by simp, h⟩
  have hP_le4_pq : P.card ≤ 4 := by
    by_contra hc
    exact hP_ne5_pq (by omega)
  have hQ_le4_pq : Q.card ≤ 4 := by
    by_contra hc
    exact hQ_ne5_pq (by omega)
  by_cases hrep : ∃ v, v ∈ Sg ∧ ∃ w, w ∈ Sg ∧ v ≠ w ∧ miss v = miss w
  · -- repeated misses: contradiction
    exfalso
    obtain ⟨v0r, hv0r, w0r, hw0r, hne0r, hmeq0r⟩ := hrep
    have hIm_card_le3 : Im.card ≤ 3 := by
      have hsub : Im ⊆ (Sg.erase w0r).image miss := by
        intro x hx
        rw [hImdef, Finset.mem_image] at hx
        obtain ⟨u, hu, rfl⟩ := hx
        rw [Finset.mem_image]
        by_cases huw : u = w0r
        · refine ⟨v0r, Finset.mem_erase.mpr ⟨hne0r, hv0r⟩, ?_⟩
          rw [huw]; exact hmeq0r
        · exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, rfl⟩
      calc Im.card ≤ ((Sg.erase w0r).image miss).card := Finset.card_le_card hsub
        _ ≤ (Sg.erase w0r).card := Finset.card_image_le
        _ = 3 := by rw [Finset.card_erase_of_mem hw0r, hSg_card]
    have dcontraP : ∀ v : V, v ∈ Sg → ∀ t : V, t ∈ P → t ∉ Im →
        (miss v ∈ P ∨ G.Adj (miss v) t) → False := by
      intro v hv t htP htIm hcond
      have htT : t ∈ T := hPsub htP
      have htne : t ≠ miss v := fun h => htIm (by rw [hImdef]; exact Finset.mem_image.mpr ⟨v, hv, h.symm⟩)
      have hvt : G.Adj v t := ((miss_spec v hv).2.1 t htT).mpr htne
      have hpt : G.Adj p t := (G.mem_neighborFinset p t).mp (Finset.mem_inter.mp htP).1
      have hvtne : v ≠ t := fun h => hSg_notT v hv (h ▸ htT)
      have hptne : p ≠ t := fun h => hpnotT (h ▸ htT)
      have hvne_p : v ≠ p := fun h => hp_notSg (h ▸ hv)
      refine s4w18_cds3_star G hLs hn t v p hvt.symm hpt.symm (Ne.symm hvtne) (Ne.symm hptne) hvne_p ?_
      intro x
      by_cases hxD : x ∈ ({t, v, p} : Finset V)
      · exact Or.inl hxD
      · right
        by_cases hxT : x ∈ T
        · by_cases hxm : x = miss v
          · rw [hxm]
            rcases hcond with hmem | hadj
            · have hpm : G.Adj p (miss v) :=
                (G.mem_neighborFinset p (miss v)).mp (Finset.mem_inter.mp hmem).1
              exact ⟨p, by simp, hpm.symm⟩
            · exact ⟨t, by simp, hadj⟩
          · have hvx : G.Adj v x := ((miss_spec v hv).2.1 x hxT).mpr hxm
            exact ⟨v, by simp, hvx.symm⟩
        · rcases hW_split x hxT with hxp | hxq | hxSg
          · rw [hxp] at hxD; exact absurd (by simp) hxD
          · rw [hxq]; exact ⟨p, by simp, hC.symm⟩
          · have htmissx : t ≠ miss x := fun h => htIm (by rw [hImdef]; exact Finset.mem_image.mpr ⟨x, hxSg, h.symm⟩)
            exact ⟨t, by simp, ((miss_spec x hxSg).2.1 t htT).mpr htmissx⟩
    have dcontraQ : ∀ v : V, v ∈ Sg → ∀ t : V, t ∈ Q → t ∉ Im →
        (miss v ∈ Q ∨ G.Adj (miss v) t) → False := by
      intro v hv t htQ htIm hcond
      have htT : t ∈ T := hQsub htQ
      have htne : t ≠ miss v := fun h => htIm (by rw [hImdef]; exact Finset.mem_image.mpr ⟨v, hv, h.symm⟩)
      have hvt : G.Adj v t := ((miss_spec v hv).2.1 t htT).mpr htne
      have hqt : G.Adj q t := (G.mem_neighborFinset q t).mp (Finset.mem_inter.mp htQ).1
      have hvtne : v ≠ t := fun h => hSg_notT v hv (h ▸ htT)
      have hqtne : q ≠ t := fun h => hqnotT (h ▸ htT)
      have hvne_q : v ≠ q := fun h => hq_notSg (h ▸ hv)
      refine s4w18_cds3_star G hLs hn t v q hvt.symm hqt.symm (Ne.symm hvtne) (Ne.symm hqtne) hvne_q ?_
      intro x
      by_cases hxD : x ∈ ({t, v, q} : Finset V)
      · exact Or.inl hxD
      · right
        by_cases hxT : x ∈ T
        · by_cases hxm : x = miss v
          · rw [hxm]
            rcases hcond with hmem | hadj
            · have hqm : G.Adj q (miss v) :=
                (G.mem_neighborFinset q (miss v)).mp (Finset.mem_inter.mp hmem).1
              exact ⟨q, by simp, hqm.symm⟩
            · exact ⟨t, by simp, hadj⟩
          · have hvx : G.Adj v x := ((miss_spec v hv).2.1 x hxT).mpr hxm
            exact ⟨v, by simp, hvx.symm⟩
        · rcases hW_split x hxT with hxp | hxq | hxSg
          · rw [hxp]; exact ⟨q, by simp, hC⟩
          · rw [hxq] at hxD; exact absurd (by simp) hxD
          · have htmissx : t ≠ miss x := fun h => htIm (by rw [hImdef]; exact Finset.mem_image.mpr ⟨x, hxSg, h.symm⟩)
            exact ⟨t, by simp, ((miss_spec x hxSg).2.1 t htT).mpr htmissx⟩
    by_cases hAP : ∃ v, v ∈ Sg ∧ ∃ t, t ∈ P ∧ t ∉ Im ∧ (miss v ∈ P ∨ G.Adj (miss v) t)
    · obtain ⟨v, hv, t, htP, htIm, hcond⟩ := hAP
      exact dcontraP v hv t htP htIm hcond
    · by_cases hAQ : ∃ v, v ∈ Sg ∧ ∃ t, t ∈ Q ∧ t ∉ Im ∧ (miss v ∈ Q ∨ G.Adj (miss v) t)
      · obtain ⟨v, hv, t, htQ, htIm, hcond⟩ := hAQ
        exact dcontraQ v hv t htQ htIm hcond
      · by_cases hIP : (Im ∩ P).Nonempty
        · -- Case I: P = Q = Im, |Im| = 3
          obtain ⟨m, hm⟩ := hIP
          have hmP : m ∈ P := (Finset.mem_inter.mp hm).2
          have hmIm : m ∈ Im := (Finset.mem_inter.mp hm).1
          have hPsubIm : P ⊆ Im := by
            intro t htP
            by_contra htIm
            rw [hImdef, Finset.mem_image] at hmIm
            obtain ⟨v, hv, hvm⟩ := hmIm
            exact hAP ⟨v, hv, t, htP, htIm, Or.inl (hvm.symm ▸ hmP)⟩
          have hPcard3 : P.card = 3 :=
            le_antisymm (le_trans (Finset.card_le_card hPsubIm) hIm_card_le3) hPge3
          have hPIm : P = Im :=
            Finset.eq_of_subset_of_card_le hPsubIm (by rw [hPcard3]; exact hIm_card_le3)
          have hImcard3 : Im.card = 3 := by rw [← hPIm]; exact hPcard3
          have hQIm : Q = Im := by
            by_cases hIQ : (Im ∩ Q).Nonempty
            · obtain ⟨m2, hm2⟩ := hIQ
              have hm2Q : m2 ∈ Q := (Finset.mem_inter.mp hm2).2
              have hm2Im : m2 ∈ Im := (Finset.mem_inter.mp hm2).1
              have hQsubIm : Q ⊆ Im := by
                intro t htQ
                by_contra htIm
                rw [hImdef, Finset.mem_image] at hm2Im
                obtain ⟨v, hv, hvm⟩ := hm2Im
                exact hAQ ⟨v, hv, t, htQ, htIm, Or.inl (hvm.symm ▸ hm2Q)⟩
              exact Finset.eq_of_subset_of_card_le hQsubIm (by rw [hImcard3]; exact hQge3)
            · exfalso
              have hsub : Q ⊆ T \ Im := by
                intro t htQ
                exact Finset.mem_sdiff.mpr ⟨hQsub htQ,
                  fun htIm => hIQ ⟨t, Finset.mem_inter.mpr ⟨htIm, htQ⟩⟩⟩
              have hcard := Finset.card_le_card hsub
              rw [Finset.card_sdiff_of_subset hIm_sub, hTcard, hImcard3] at hcard
              omega
          have hzP : z ∈ P := by rw [hPIm]; exact hzIm
          have hzQ : z ∈ Q := by rw [hQIm]; exact hzIm
          have hzp : G.Adj p z := (G.mem_neighborFinset p z).mp (Finset.mem_inter.mp hzP).1
          have hzq : G.Adj q z := (G.mem_neighborFinset q z).mp (Finset.mem_inter.mp hzQ).1
          have hIm_erase : (Im.erase z).card = 2 := by
            rw [Finset.card_erase_of_mem hzIm, hImcard3]
          set A2 : Finset V := Sg.filter (fun v => miss v ≠ z) with hA2def
          have hA2_img : Im.erase z ⊆ A2.image miss := by
            intro x hx
            rw [Finset.mem_erase] at hx
            obtain ⟨hxz, hxIm⟩ := hx
            rw [hImdef, Finset.mem_image] at hxIm
            obtain ⟨v, hv, hvm⟩ := hxIm
            rw [Finset.mem_image]
            refine ⟨v, ?_, hvm⟩
            rw [hA2def, Finset.mem_filter]
            exact ⟨hv, by rw [hvm]; exact hxz⟩
          have hA2_card : 2 ≤ A2.card := by
            have h := Finset.card_le_card hA2_img
            rw [hIm_erase] at h
            exact le_trans h Finset.card_image_le
          have hA2_sub : A2 ⊆ G.neighborFinset z := by
            intro v2 hv2
            rw [hA2def, Finset.mem_filter] at hv2
            obtain ⟨hv2Sg, hv2ne⟩ := hv2
            have h' : G.Adj v2 z := ((miss_spec v2 hv2Sg).2.1 z hzT).mpr (Ne.symm hv2ne)
            exact (G.mem_neighborFinset z v2).mpr h'.symm
          have hpN2 : p ∈ G.neighborFinset z := (G.mem_neighborFinset z p).mpr hzp.symm
          have hqN2 : q ∈ G.neighborFinset z := (G.mem_neighborFinset z q).mpr hzq.symm
          have hpA2 : p ∉ A2 := by
            intro h
            rw [hA2def, Finset.mem_filter] at h
            exact hp_notSg h.1
          have hqA2 : q ∉ A2 := by
            intro h
            rw [hA2def, Finset.mem_filter] at h
            exact hq_notSg h.1
          have hBsub : A2 ∪ {p, q} ⊆ G.neighborFinset z := by
            intro x hx
            rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with h | hxp | hxq
            · exact hA2_sub h
            · rw [hxp]; exact hpN2
            · rw [hxq]; exact hqN2
          have hBcard : (A2 ∪ {p, q}).card = A2.card + 2 := by
            have hdisj : Disjoint A2 ({p, q} : Finset V) := by
              rw [Finset.disjoint_left]
              intro x hxA hxpq
              rcases Finset.mem_insert.mp hxpq with hxp | hxq
              · rw [hxp] at hxA; exact hpA2 hxA
              · rw [Finset.mem_singleton.mp hxq] at hxA; exact hqA2 hxA
            have hpq2 : ({p, q} : Finset V).card = 2 := by simp [hpqne]
            rw [Finset.card_union_of_disjoint hdisj, hpq2]
          have hdeg := Finset.card_le_card hBsub
          rw [hBcard] at hdeg
          rw [G.card_neighborFinset_eq_degree z] at hdeg
          omega
        · -- Case II
          have hIPempty : ∀ t, t ∈ P → t ∉ Im := by
            intro t htP htIm
            exact hIP ⟨t, Finset.mem_inter.mpr ⟨htIm, htP⟩⟩
          have hIm_le2 : Im.card ≤ 2 := by
            have hsub : P ⊆ T \ Im := by
              intro t htP
              exact Finset.mem_sdiff.mpr ⟨hPsub htP, hIPempty t htP⟩
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_sdiff_of_subset hIm_sub, hTcard] at hcard
            omega
          have hIQempty : ∀ t, t ∈ Q → t ∉ Im := by
            intro t htQ htIm
            exfalso
            rw [hImdef, Finset.mem_image] at htIm
            obtain ⟨v0, hv0, hv0m⟩ := htIm
            have hQsubIm : Q ⊆ Im := by
              intro s hsQ
              by_contra hsIm
              exact hAQ ⟨v0, hv0, s, hsQ, hsIm, Or.inl (hv0m.symm ▸ htQ)⟩
            have hcard := Finset.card_le_card hQsubIm
            omega
          have hIm_ge1 : 1 ≤ Im.card := by
            have hlt : 0 < Im.card := by
              apply Finset.card_pos.mpr
              have hSgne : Sg.Nonempty := Finset.card_pos.mp (by rw [hSg_card]; omega)
              obtain ⟨v0, hv0⟩ := hSgne
              exact ⟨miss v0, by rw [hImdef]; exact Finset.mem_image.mpr ⟨v0, hv0, rfl⟩⟩
            omega
          rcases (show Im.card = 1 ∨ Im.card = 2 by omega) with hI1 | hI2
          · -- |Im| = 1
            have hIm_eq : Im = {z} := by
              obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hI1
              have hzmem : z ∈ ({y} : Finset V) := by rw [← hy]; exact hzIm
              have hzy : z = y := Finset.mem_singleton.mp hzmem
              rw [hy, ← hzy]
            have hmissz : ∀ v, v ∈ Sg → miss v = z := by
              intro v hv
              have hmem : miss v ∈ Im := by rw [hImdef]; exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
              rw [hIm_eq, Finset.mem_singleton] at hmem
              exact hmem
            have hzP : z ∉ P := fun h => hIPempty z h (by rw [hIm_eq]; simp)
            have hzQ : z ∉ Q := fun h => hIQempty z h (by rw [hIm_eq]; simp)
            have hnozP : ∀ t, t ∈ P → ¬ G.Adj z t := by
              intro t htP hadj
              obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (show 0 < Sg.card by rw [hSg_card]; omega)
              exact hAP ⟨v0, hv0, t, htP, hIPempty t htP, Or.inr (by rw [hmissz v0 hv0]; exact hadj)⟩
            have hnozQ : ∀ t, t ∈ Q → ¬ G.Adj z t := by
              intro t htQ hadj
              obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (show 0 < Sg.card by rw [hSg_card]; omega)
              exact hAQ ⟨v0, hv0, t, htQ, hIQempty t htQ, Or.inr (by rw [hmissz v0 hv0]; exact hadj)⟩
            have hzN : G.neighborFinset z ⊆ T := by
              intro x hx
              have hzx : G.Adj z x := (G.mem_neighborFinset z x).mp hx
              by_contra hxT
              rcases hW_split x hxT with hxp | hxq | hxSg
              · rw [hxp] at hzx
                exact hzP (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p z).mpr hzx.symm, hzT⟩)
              · rw [hxq] at hzx
                exact hzQ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset q z).mpr hzx.symm, hzT⟩)
              · have hne : z ≠ miss x := ((miss_spec x hxSg).2.1 z hzT).mp hzx.symm
                exact hne (by rw [hmissz x hxSg])
            have hzNsub : G.neighborFinset z ⊆ S \ (P ∪ Q) := by
              intro x hx
              have hxT : x ∈ T := hzN hx
              have hzx : G.Adj z x := (G.mem_neighborFinset z x).mp hx
              have hxnot : x ∉ P ∪ Q := by
                intro hxPQ
                rcases Finset.mem_union.mp hxPQ with hxP | hxQ
                · exact hnozP x hxP hzx
                · exact hnozQ x hxQ hzx
              have hxz : x ≠ z := fun h => by
                rw [h] at hx
                exact G.loopless.irrefl z ((G.mem_neighborFinset z z).mp hx)
              have hxS : x ∈ S := by
                have h' := hxT; rw [hTdef] at h'
                rcases Finset.mem_union.mp h' with h | h
                · exact h
                · exact absurd (Finset.mem_singleton.mp h) hxz
              exact Finset.mem_sdiff.mpr ⟨hxS, hxnot⟩
            have hNne : (G.neighborFinset z).Nonempty := by
              have hne2 : 1 < Fintype.card V := by omega
              obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card hne2 z
              obtain ⟨w2, hw2⟩ := s4w18_exists_adj_of_connected G hConn (y := y) hy
              exact ⟨w2, (G.mem_neighborFinset z w2).mpr hw2⟩
            have hPQsub : P ∪ Q ⊆ S := by
              intro x hx
              have hxT : x ∈ T := by
                rcases Finset.mem_union.mp hx with hxP | hxQ
                · exact hPsub hxP
                · exact hQsub hxQ
              have hxz : x ≠ z := by
                intro h
                rcases Finset.mem_union.mp hx with hxP | hxQ
                · exact hzP (h ▸ hxP)
                · exact hzQ (h ▸ hxQ)
              have h' := hxT; rw [hTdef] at h'
              rcases Finset.mem_union.mp h' with h | h
              · exact h
              · exact absurd (Finset.mem_singleton.mp h) hxz
            have hsize : (P ∪ Q).card = 3 := by
              have h1 : (S \ (P ∪ Q)).Nonempty := by
                obtain ⟨x, hx⟩ := hNne
                exact ⟨x, hzNsub hx⟩
              have h2 : 0 < (S \ (P ∪ Q)).card := Finset.card_pos.mpr h1
              rw [Finset.card_sdiff_of_subset hPQsub, hS4] at h2
              have h3 : 3 ≤ (P ∪ Q).card :=
                le_trans hPge3 (Finset.card_le_card Finset.subset_union_left)
              omega
            have hQ3 : Q.card = 3 :=
              le_antisymm (by rw [← hsize]; exact Finset.card_le_card Finset.subset_union_right) hQge3
            have hQueq : P ∪ Q = Q :=
              (Finset.eq_of_subset_of_card_le Finset.subset_union_right (by rw [hsize, hQ3])).symm
            have hPQeq : P ⊆ Q := by rw [← hQueq]; exact Finset.subset_union_left
            have hScard : (S \ (P ∪ Q)).card = 1 := by
              rw [Finset.card_sdiff_of_subset hPQsub, hS4, hsize]
            obtain ⟨a0, ha0Eq⟩ := Finset.card_eq_one.mp hScard
            have ha0_mem : a0 ∈ S \ (P ∪ Q) := by rw [ha0Eq]; simp
            have ha0S : a0 ∈ S := (Finset.mem_sdiff.mp ha0_mem).1
            have ha0not : a0 ∉ P ∪ Q := (Finset.mem_sdiff.mp ha0_mem).2
            have ha0T : a0 ∈ T := hSsub ha0S
            have ha0ne : a0 ≠ z := fun h => hzS (h ▸ ha0S)
            have hza0 : G.Adj z a0 := by
              obtain ⟨x, hx⟩ := hNne
              have hxmem : x ∈ S \ (P ∪ Q) := hzNsub hx
              have hxeq : x = a0 := by
                have h' : x ∈ ({a0} : Finset V) := by rw [← ha0Eq]; exact hxmem
                exact Finset.mem_singleton.mp h'
              rw [hxeq] at hx
              exact (G.mem_neighborFinset z a0).mp hx
            obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (show 0 < Sg.card by rw [hSg_card]; omega)
            have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨t1, ht1P⟩ := hPne
            have ht1T : t1 ∈ T := hPsub ht1P
            have hvt1 : G.Adj v0 t1 := by
              have hne : t1 ≠ miss v0 := by rw [hmissz v0 hv0]; exact fun h => hzP (h ▸ ht1P)
              exact ((miss_spec v0 hv0).2.1 t1 ht1T).mpr hne
            have hva0 : G.Adj v0 a0 := by
              have hne : a0 ≠ miss v0 := by rw [hmissz v0 hv0]; exact ha0ne
              exact ((miss_spec v0 hv0).2.1 a0 ha0T).mpr hne
            have hv0ne_t1 : v0 ≠ t1 := fun h => hSg_notT v0 hv0 (h ▸ ht1T)
            have hv0ne_a0 : v0 ≠ a0 := fun h => hSg_notT v0 hv0 (h ▸ ha0T)
            have ht1a0 : t1 ≠ a0 := fun h => ha0not (Finset.mem_union_left Q (h ▸ ht1P))
            refine s4w18_cds3_star G hLs hn v0 t1 a0 hvt1 hva0 hv0ne_t1 hv0ne_a0 ht1a0 ?_
            intro x
            by_cases hxD : x ∈ ({v0, t1, a0} : Finset V)
            · exact Or.inl hxD
            · right
              by_cases hxT : x ∈ T
              · by_cases hxz : x = z
                · rw [hxz]; exact ⟨a0, by simp, hza0⟩
                · have hne : x ≠ miss v0 := by rw [hmissz v0 hv0]; exact hxz
                  exact ⟨v0, by simp, (((miss_spec v0 hv0).2.1 x hxT).mpr hne).symm⟩
              · rcases hW_split x hxT with hxp | hxq | hxSg
                · rw [hxp]; exact ⟨t1, by simp, (G.mem_neighborFinset p t1).mp (Finset.mem_inter.mp ht1P).1⟩
                · rw [hxq]
                  have ht1Q : t1 ∈ Q := hPQeq ht1P
                  exact ⟨t1, by simp, (G.mem_neighborFinset q t1).mp (Finset.mem_inter.mp ht1Q).1⟩
                · have hne : t1 ≠ miss x := by rw [hmissz x hxSg]; exact fun h => hzP (h ▸ ht1P)
                  exact ⟨t1, by simp, ((miss_spec x hxSg).2.1 t1 ht1T).mpr hne⟩
          · -- |Im| = 2
            have hIm_erase : (Im.erase z).card = 1 := by
              rw [Finset.card_erase_of_mem hzIm, hI2]
            obtain ⟨a0, ha0Eq⟩ := Finset.card_eq_one.mp hIm_erase
            have ha0_mem : a0 ∈ Im.erase z := by rw [ha0Eq]; simp
            have ha0Im : a0 ∈ Im := (Finset.mem_erase.mp ha0_mem).2
            have ha0z : a0 ≠ z := (Finset.mem_erase.mp ha0_mem).1
            have hTIm_card : (T \ Im).card = 3 := by
              rw [Finset.card_sdiff_of_subset hIm_sub, hTcard, hI2]
            have hP_eq : P = T \ Im := by
              apply Finset.eq_of_subset_of_card_le ?_ (by rw [hTIm_card]; exact hPge3)
              intro t htP
              exact Finset.mem_sdiff.mpr ⟨hPsub htP, hIPempty t htP⟩
            have hQ_eq : Q = T \ Im := by
              apply Finset.eq_of_subset_of_card_le ?_ (by rw [hTIm_card]; exact hQge3)
              intro t htQ
              exact Finset.mem_sdiff.mpr ⟨hQsub htQ, hIQempty t htQ⟩
            obtain ⟨vz, hvzSg, hvzm⟩ := Finset.mem_image.mp (show z ∈ Im from hzIm)
            obtain ⟨va, hvaSg, hvam⟩ := Finset.mem_image.mp ha0Im
            have hnoImP : ∀ t, t ∈ P → ¬ G.Adj z t ∧ ¬ G.Adj a0 t := by
              intro t htP
              have htIm : t ∉ Im := hIPempty t htP
              have h1 : ¬(miss vz ∈ P ∨ G.Adj (miss vz) t) :=
                fun h => hAP ⟨vz, hvzSg, t, htP, htIm, h⟩
              have h2 : ¬(miss va ∈ P ∨ G.Adj (miss va) t) :=
                fun h => hAP ⟨va, hvaSg, t, htP, htIm, h⟩
              rw [hvzm] at h1
              rw [hvam] at h2
              exact ⟨fun h => h1 (Or.inr h), fun h => h2 (Or.inr h)⟩
            set Cz : Finset V := Sg.filter (fun v => miss v = a0) with hCzdef
            set Az : Finset V := Sg.filter (fun v => miss v ≠ a0) with hAzdef
            have hCz_card : Cz.card + Az.card = 4 := by
              rw [hCzdef, hAzdef, ← hSg_card]
              exact Finset.card_filter_add_card_filter_not (s := Sg) (fun v => miss v = a0)
            have hCz_pos : 1 ≤ Cz.card := by
              apply Finset.card_pos.mpr
              exact ⟨va, by rw [hCzdef, Finset.mem_filter]; exact ⟨hvaSg, hvam⟩⟩
            have ha0T : a0 ∈ T := hIm_sub ha0Im
            have hA0N : G.neighborFinset a0 ⊆ Az ∪ {z} := by
              intro x hx
              have ha0x : G.Adj a0 x := (G.mem_neighborFinset a0 x).mp hx
              by_cases hxT : x ∈ T
              · by_cases hxIm : x ∈ Im
                · by_cases hxz : x = z
                  · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hxz)
                  · have hxmem : x ∈ Im.erase z := Finset.mem_erase.mpr ⟨hxz, hxIm⟩
                    have h' : x ∈ ({a0} : Finset V) := by rw [← ha0Eq]; exact hxmem
                    have hxa : x = a0 := Finset.mem_singleton.mp h'
                    exact absurd (hxa ▸ ha0x) (G.loopless.irrefl a0)
                · have hxP : x ∈ P := by
                    rw [hP_eq]; exact Finset.mem_sdiff.mpr ⟨hxT, hxIm⟩
                  exact absurd ha0x (hnoImP x hxP).2
              · rcases hW_split x hxT with hxp | hxq | hxSg
                · rw [hxp] at ha0x
                  have hnotP : a0 ∉ P := fun h => hIPempty a0 h ha0Im
                  exact absurd (Finset.mem_inter.mpr
                    ⟨(G.mem_neighborFinset p a0).mpr ha0x.symm, ha0T⟩) hnotP
                · rw [hxq] at ha0x
                  have hnotQ : a0 ∉ Q := fun h => hIQempty a0 h ha0Im
                  exact absurd (Finset.mem_inter.mpr
                    ⟨(G.mem_neighborFinset q a0).mpr ha0x.symm, ha0T⟩) hnotQ
                · rw [Finset.mem_union]
                  left
                  rw [hAzdef, Finset.mem_filter]
                  refine ⟨hxSg, ?_⟩
                  have hne : a0 ≠ miss x := ((miss_spec x hxSg).2.1 a0 ha0T).mp ha0x.symm
                  exact fun hmeq => hne hmeq.symm
            have hdegA0 := Finset.card_le_card hA0N
            have hunion : (Az ∪ {z} : Finset V).card ≤ Az.card + 1 := by
              calc (Az ∪ {z} : Finset V).card ≤ Az.card + ({z} : Finset V).card := Finset.card_union_le _ _
                _ = Az.card + 1 := by rw [Finset.card_singleton]
            have hdeg_le : G.degree a0 ≤ Az.card + 1 := by
              rw [← G.card_neighborFinset_eq_degree a0]
              exact le_trans hdegA0 hunion
            have hdeg_ge : 4 ≤ G.degree a0 := hrest a0 ha0z
            have hCz_le1 : Cz.card ≤ 1 := by omega
            have hAz_card : Az.card = 3 := by omega
            have ha0z_adj : G.Adj a0 z := by
              by_contra hno
              have hsub : G.neighborFinset a0 ⊆ Az := by
                intro x hx
                rcases Finset.mem_union.mp (hA0N hx) with h | h
                · exact h
                · have hxz : x = z := Finset.mem_singleton.mp h
                  rw [hxz] at hx
                  exact absurd ((G.mem_neighborFinset a0 z).mp hx) hno
              have hcard := Finset.card_le_card hsub
              rw [G.card_neighborFinset_eq_degree a0, hAz_card] at hcard
              omega
            obtain ⟨t1, ht1P⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
            have ht1T : t1 ∈ T := hPsub ht1P
            have ht1Q : t1 ∈ Q := by
              rw [hQ_eq]; exact Finset.mem_sdiff.mpr ⟨ht1T, hIPempty t1 ht1P⟩
            have hvat1 : G.Adj va t1 := by
              have hne : t1 ≠ miss va := by
                rw [hvam]; exact fun h => hIPempty t1 ht1P (h ▸ ha0Im)
              exact ((miss_spec va hvaSg).2.1 t1 ht1T).mpr hne
            have hvaz : G.Adj va z := by
              have hne : z ≠ miss va := by rw [hvam]; exact ha0z.symm
              exact ((miss_spec va hvaSg).2.1 z hzT).mpr hne
            have hvane_z : va ≠ z := fun h => hSg_notT va hvaSg (h ▸ hzT)
            have hvane_t1 : va ≠ t1 := fun h => hSg_notT va hvaSg (h ▸ ht1T)
            have hzt1 : z ≠ t1 := fun h => hIPempty t1 ht1P (h ▸ hzIm)
            refine s4w18_cds3_star G hLs hn va z t1 hvaz hvat1 hvane_z hvane_t1 hzt1 ?_
            intro x
            by_cases hxD : x ∈ ({va, z, t1} : Finset V)
            · exact Or.inl hxD
            · right
              by_cases hxT : x ∈ T
              · by_cases hxa : x = a0
                · rw [hxa]; exact ⟨z, by simp, ha0z_adj⟩
                · have hne : x ≠ miss va := by rw [hvam]; exact hxa
                  exact ⟨va, by simp, (((miss_spec va hvaSg).2.1 x hxT).mpr hne).symm⟩
              · rcases hW_split x hxT with hxp | hxq | hxSg
                · rw [hxp]; exact ⟨t1, by simp, (G.mem_neighborFinset p t1).mp (Finset.mem_inter.mp ht1P).1⟩
                · rw [hxq]; exact ⟨t1, by simp, (G.mem_neighborFinset q t1).mp (Finset.mem_inter.mp ht1Q).1⟩
                · by_cases hxz : miss x = z
                  · have hne : t1 ≠ miss x := by rw [hxz]; exact fun h => hzt1 h.symm
                    exact ⟨t1, by simp, ((miss_spec x hxSg).2.1 t1 ht1T).mpr hne⟩
                  · have hxa : miss x = a0 := by
                      have hmem : miss x ∈ Im.erase z := by
                        refine Finset.mem_erase.mpr ⟨hxz, ?_⟩
                        rw [hImdef]; exact Finset.mem_image.mpr ⟨x, hxSg, rfl⟩
                      have h' : miss x ∈ ({a0} : Finset V) := by rw [← ha0Eq]; exact hmem
                      exact Finset.mem_singleton.mp h'
                    have hne : z ≠ miss x := by rw [hxa]; exact ha0z.symm
                    exact ⟨z, by simp, ((miss_spec x hxSg).2.1 z hzT).mpr hne⟩
  · -- injective: misses are pairwise distinct, and z is one of them
    have hinj : ∀ v, v ∈ Sg → ∀ w, w ∈ Sg → miss v = miss w → v = w := by
      intro v hv w hw heq
      by_contra hne
      exact hrep ⟨v, hv, w, hw, hne, heq⟩
    have hIm_card4 : Im.card = 4 := by
      have hinjOn : Set.InjOn miss ↑Sg := fun x hx y hy hxy => hinj x hx y hy hxy
      have hcardSg : (Sg.image miss).card = Sg.card := Finset.card_image_of_injOn hinjOn
      rw [hImdef, hcardSg, hSg_card]
    have hR3_card : (Im.erase z).card = 3 := by
      rw [Finset.card_erase_of_mem hzIm, hIm_card4]
    have hc_ex : ∃ c, c ∈ Im.erase z ∧ c ∈ P := by
      by_contra hcon; push_neg at hcon
      have hsub : P ⊆ T \ (Im.erase z) := by
        intro t htP
        exact Finset.mem_sdiff.mpr ⟨hPsub htP, fun htR => hcon t htR htP⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset ((Finset.erase_subset z Im).trans hIm_sub), hTcard, hR3_card] at hcard
      omega
    obtain ⟨c, hcR3, hcP⟩ := hc_ex
    have hcIm : c ∈ Im := (Finset.mem_erase.mp hcR3).2
    have hcz : c ≠ z := (Finset.mem_erase.mp hcR3).1
    have hab_card : ((Im.erase z).erase c).card = 2 := by
      rw [Finset.card_erase_of_mem hcR3, hR3_card]
    obtain ⟨a, b, hne_ab, habEq⟩ := Finset.card_eq_two.mp hab_card
    have haR3 : a ∈ Im.erase z := by
      have h : a ∈ ((Im.erase z).erase c) := by rw [habEq]; simp
      exact (Finset.mem_erase.mp h).2
    have hbR3 : b ∈ Im.erase z := by
      have h : b ∈ ((Im.erase z).erase c) := by rw [habEq]; simp
      exact (Finset.mem_erase.mp h).2
    have haIm : a ∈ Im := (Finset.mem_erase.mp haR3).2
    have hbIm : b ∈ Im := (Finset.mem_erase.mp hbR3).2
    have hne_ac : a ≠ c := by
      have h : a ∈ ((Im.erase z).erase c) := by rw [habEq]; simp
      exact (Finset.mem_erase.mp h).1
    have hne_bc : b ≠ c := by
      have h : b ∈ ((Im.erase z).erase c) := by rw [habEq]; simp
      exact (Finset.mem_erase.mp h).1
    have haz : a ≠ z := (Finset.mem_erase.mp haR3).1
    have hbz : b ≠ z := (Finset.mem_erase.mp hbR3).1
    have hd_card : (T \ Im).card = 1 := by
      rw [Finset.card_sdiff_of_subset hIm_sub, hTcard, hIm_card4]
    obtain ⟨d, hdEq⟩ := Finset.card_eq_one.mp hd_card
    have hd_mem : d ∈ T \ Im := by rw [hdEq]; simp
    have hdT : d ∈ T := (Finset.mem_sdiff.mp hd_mem).1
    have hdIm : d ∉ Im := (Finset.mem_sdiff.mp hd_mem).2
    obtain ⟨s_z, hs_zSg, hs_zm⟩ := Finset.mem_image.mp (show z ∈ Im from hzIm)
    obtain ⟨s_a, hs_aSg, hs_am⟩ := Finset.mem_image.mp haIm
    obtain ⟨s_b, hs_bSg, hs_bm⟩ := Finset.mem_image.mp hbIm
    obtain ⟨s_c, hs_cSg, hs_cm⟩ := Finset.mem_image.mp hcIm
    -- pairwise distinctness inside T
    have hza : z ≠ a := Ne.symm haz
    have hzb : z ≠ b := Ne.symm hbz
    have hzc : z ≠ c := Ne.symm hcz
    have hzd : z ≠ d := fun h => hdIm (h ▸ hzIm)
    have had : a ≠ d := fun h => hdIm (h ▸ haIm)
    have hbd : b ≠ d := fun h => hdIm (h ▸ hbIm)
    have hcd : c ≠ d := fun h => hdIm (h ▸ hcIm)
    -- pairwise distinctness of singletons
    have hss_za : s_z ≠ s_a := by
      intro h
      have h1 : miss s_z = miss s_a := by rw [h]
      rw [hs_zm, hs_am] at h1
      exact hza h1
    have hss_zb : s_z ≠ s_b := by
      intro h
      have h1 : miss s_z = miss s_b := by rw [h]
      rw [hs_zm, hs_bm] at h1
      exact hzb h1
    have hss_zc : s_z ≠ s_c := by
      intro h
      have h1 : miss s_z = miss s_c := by rw [h]
      rw [hs_zm, hs_cm] at h1
      exact hzc h1
    have hss_ab : s_a ≠ s_b := by
      intro h
      have h1 : miss s_a = miss s_b := by rw [h]
      rw [hs_am, hs_bm] at h1
      exact hne_ab h1
    have hss_ac : s_a ≠ s_c := by
      intro h
      have h1 : miss s_a = miss s_c := by rw [h]
      rw [hs_am, hs_cm] at h1
      exact hne_ac h1
    have hss_bc : s_b ≠ s_c := by
      intro h
      have h1 : miss s_b = miss s_c := by rw [h]
      rw [hs_bm, hs_cm] at h1
      exact hne_bc h1
    have hT5 : ({z, a, b, c, d} : Finset V).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [hza, hzb, hzc, hzd]),
          Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac, had]),
          Finset.card_insert_of_notMem (by simp [hne_bc, hbd]),
          Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
    have hT_eq : T = {z, a, b, c, d} := by
      have hsub : ({z, a, b, c, d} : Finset V) ⊆ T := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact hzT
        · exact hIm_sub haIm
        · exact hIm_sub hbIm
        · exact hIm_sub hcIm
        · exact hdT
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hTcard, hT5])).symm
    have hSg4 : ({s_z, s_a, s_b, s_c} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hss_za, hss_zb, hss_zc]),
          Finset.card_insert_of_notMem (by simp [hss_ab, hss_ac]),
          Finset.card_insert_of_notMem (by simp [hss_bc]), Finset.card_singleton]
    have hSg_eq : Sg = {s_z, s_a, s_b, s_c} := by
      have hsub : ({s_z, s_a, s_b, s_c} : Finset V) ⊆ Sg := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hs_zSg
        · exact hs_aSg
        · exact hs_bSg
        · exact hs_cSg
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hSg_card, hSg4])).symm
    -- the Hamiltonian path
    let L : List V := [z, s_a, b, s_z, a, s_c, d, s_b, c, p, q]
    have hltf : L.toFinset = Finset.univ := by
      ext x
      simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
      by_cases hxT : x ∈ T
      · rw [hT_eq] at hxT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
        rcases hxT with h1 | h1 | h1 | h1 | h1
        · rw [h1]; simp [L]
        · rw [h1]; simp [L]
        · rw [h1]; simp [L]
        · rw [h1]; simp [L]
        · rw [h1]; simp [L]
      · rcases hW_split x hxT with hxp | hxq | hxSg
        · rw [hxp]; simp [L]
        · rw [hxq]; simp [L]
        · rw [hSg_eq] at hxSg
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxSg
          rcases hxSg with h1 | h1 | h1 | h1
          · rw [h1]; simp [L]
          · rw [h1]; simp [L]
          · rw [h1]; simp [L]
          · rw [h1]; simp [L]
    have hcardtf : L.toFinset.card = L.length := by
      rw [hltf, Finset.card_univ, hn]
      simp [L]
    have hnodup : L.Nodup := s4w18_nodup_of_toFinset_card L hcardtf
    have hadj_s : ∀ (sm : V), sm ∈ Sg → ∀ t, t ∈ T → t ≠ miss sm → G.Adj sm t :=
      fun sm hsm t ht hne => ((miss_spec sm hsm).2.1 t ht).mpr hne
    have hchain : L.IsChain G.Adj := by
      simp only [L, List.isChain_cons_cons, List.isChain_singleton, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (hadj_s s_a hs_aSg z hzT (by rw [hs_am]; exact hza)).symm
      · exact hadj_s s_a hs_aSg b (hIm_sub hbIm) (by rw [hs_am]; exact Ne.symm hne_ab)
      · exact (hadj_s s_z hs_zSg b (hIm_sub hbIm) (by rw [hs_zm]; exact hbz)).symm
      · exact hadj_s s_z hs_zSg a (hIm_sub haIm) (by rw [hs_zm]; exact haz)
      · exact (hadj_s s_c hs_cSg a (hIm_sub haIm) (by rw [hs_cm]; exact hne_ac)).symm
      · exact hadj_s s_c hs_cSg d hdT (by rw [hs_cm]; exact Ne.symm hcd)
      · exact (hadj_s s_b hs_bSg d hdT (by rw [hs_bm]; exact Ne.symm hbd)).symm
      · exact hadj_s s_b hs_bSg c (hIm_sub hcIm) (by rw [hs_bm]; exact Ne.symm hne_bc)
      · exact ((G.mem_neighborFinset p c).mp (Finset.mem_inter.mp hcP).1).symm
      · exact hC
    have hlen : L.length = Fintype.card V := by rw [hn]; simp [L]
    have hpos : 0 < L.length := by simp [L]
    exact s4_isTraceable_of_list G L hlen hpos hnodup hchain

/-! ### 2. The `n = 11` core socket: all `S` with `3 ≤ |S|` -/

/-- **`n = 11` core socket**: for `n = 11` the `hcore` socket (every `s ∈ S` has a fibre
neighbour) holds for **all** `S` with `3 ≤ |S|`.

* `|S| = 3`: `s4_tdisc_k3_n11_contra`.
* `|S| = 4`: the fibre multiset is `(2,1,1,1,1)` (`s4w16_fiber_multiset`), and
  `s4w18_core` closes the cell.
* `|S| ≥ 5`: excluded by `s4_tdisc_card_bounds` (`2|S| + 2 ≤ n = 11`). -/
theorem s4w18_hcore_n11 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8) (hn : Fintype.card V = 11)
    (S : Finset V) (hzS : z ∉ S) (hS3 : 3 ≤ S.card)
    (hfib : ∀ s ∈ S, ∃ w : V, w ≠ z ∧ w ∉ S ∧ G.Adj s w)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hTdisc : ¬ IsConnectedSet G (S ∪ {z})) : IsTraceable G := by
  have hbd := s4_tdisc_card_bounds z S hzS f hf (by omega : Fintype.card V ≤ 16)
  have hSle : S.card ≤ 4 := by omega
  rcases (show S.card = 3 ∨ S.card = 4 by omega) with h3 | h4
  · exact (s4_tdisc_k3_n11_contra G z hrest hdz hLs hn S hzS h3 f hf hno).elim
  · obtain ⟨i0, hi0, hone⟩ := s4w16_fiber_multiset G z hrest S hzS h4 f hf hno hn
    obtain ⟨p, q, hpq, hFpq⟩ := Finset.card_eq_two.mp hi0
    exact s4w18_core G hConn z hrest hdz hLs hn S hzS h4 f hf hno i0 p q hpq hFpq hone

/-! ### 3. Assembly of the `hTdisc` socket from the `n ≥ 12` star witness -/

/-- **`hTdisc` socket from the `n ≥ 12` star witness**: the full `hTdisc` socket
(`s4_tdisc_socket_of_core`'s conclusion) follows from the single remaining combinatorial
input `hstar3` for `n ≠ 11`:

for `12 ≤ n ≤ 16`, `S` with `3 ≤ |S|`, every `s ∈ S` having a fibre neighbour,
`¬ IsConnectedSet G (S ∪ {z})`, there is a 3-star `{u, v, w}` with
`|N[{u, v, w}]| ≥ 11`.

The `n = 11` half is discharged by `s4w18_hcore_n11`; the `n ≠ 11` half by
`s4_tdisc_star3_contra`. -/
theorem s4w18_socket_of_hstar3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 16)
    (hLs : Ls G < 8)
    (hstar3 : ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      (∀ s ∈ S, ∃ w : V, w ≠ z ∧ w ∉ S ∧ G.Adj s w) →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V ≠ 11 →
      ∃ (u v w : V), G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
        11 ≤ ((insert u (insert v ({w} : Finset V))).biUnion
          (fun x => closedN G x)).card) :
    ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → IsTraceable G := by
  refine s4_tdisc_socket_of_core G hConn z hrest hdz hn1 hn2 hLs ?_
  intro S hzS hS3 hfib f hf hno hTdisc
  by_cases h11 : Fintype.card V = 11
  · exact s4w18_hcore_n11 G hConn z hrest hdz hLs h11 S hzS hS3 hfib f hf hno hTdisc
  · obtain ⟨u, v, w, huv, huw, hvw, hcard⟩ := hstar3 S hzS hS3 hfib f hf hno hTdisc h11
    exact (s4_tdisc_star3_contra G hConn hLs hn1 u v w huv huw hvw hcard).elim

#print axioms WOWII190.s4w18_core
#print axioms WOWII190.s4w18_hcore_n11

end WOWII190

#print axioms WOWII190.s4w18_socket_of_hstar3
