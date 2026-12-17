import WOWII190.Theorem_S3_N9to13_Cut
import WOWII190.R38_S3_TwinTri
import WOWII190.R38_S3_TwinTriA
import WOWII190.R38_S3_TwinTriHA2
import WOWII190.DeadLeafUnified
import WOWII190.TreeExt
import WOWII190.DelZ_OneTough_Part1

/-!
# `R38_S3_TwinTriPlug.lean` — twin-triangle plug-in for the cut's `hTwin_tri` slot

Target shape (cut `hTwin_tri` slot, with the `Fintype.card V = 12` premise added by the lead):

```
∀ u a b c, Adj a b → Adj a c → Adj b c → N(u) = {z,a,b} → deg z = 1 →
  Fintype.card V = 12 → ¬ IsTraceable G → 6 ≤ Ls G
```

Everything structural is derived here; `hWconn` (W connected in the low-degree case) and
`hA2` (the two-deg-2-seed case) remain as hypotheses for the lead.  Theorem A
(`twin_W_hamPath_from_of_deg_le3`) is instantiated for the single-low case.  No `sorry`,
no `native_decide`, no new axioms.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma induce_connected_of_isConnectedSet_tt {G : SimpleGraph V} [DecidableRel G.Adj]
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

private lemma ls_ge_six_of_deg_ge_six_tt (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) {v₀ : V} (hdeg : 6 ≤ G.degree v₀) : (6 : ℝ) ≤ Ls G := by
  let Tbase : Subgraph G :=
    { verts := {v₀}, Adj := fun _ _ => False, adj_sub := False.elim, edge_vert := False.elim,
      symm := ⟨fun _ _ => False.elim⟩ }
  have hTbase : IsTree Tbase.coe := by
    haveI : Nonempty Tbase.verts := ⟨⟨v₀, rfl⟩⟩
    refine ⟨SimpleGraph.Connected.mk fun a b => ?_, fun _ p hp => ?_⟩
    · have ha : a = ⟨v₀, rfl⟩ := Subtype.ext a.2; have hb : b = ⟨v₀, rfl⟩ := Subtype.ext b.2; rw [ha, hb]
    · cases p with | nil => exact hp.ne_nil rfl | cons hadj _ => exact False.elim hadj
  set S := G.neighborFinset v₀
  have hS_disj : ∀ w ∈ S, w ∉ Tbase.verts := fun w hw hm =>
    G.loopless.irrefl v₀ ((G.mem_neighborFinset v₀ w).mp hw |> fun h => hm ▸ h)
  have hS_adj : ∀ w ∈ S, G.Adj v₀ w := fun w hw => (G.mem_neighborFinset v₀ w).mp hw
  set T0 := addStarSub Tbase v₀ rfl S hS_adj
  have hT0 : IsTree T0.coe := isTree_addStarSub G Tbase hTbase v₀ rfl S hS_disj hS_adj
  have hL0eq : leafFinset T0 = S := by
    ext v; simp only [leafFinset, Finset.mem_filter, Set.mem_toFinset]
    constructor
    · rintro ⟨hv | hv, hdegv⟩
      · have hvv0 : v = v₀ := hv; rw [hvv0] at hdegv
        have hdv0 : T0.degree v₀ = S.card := by
          have hc := addStarSub_degree_center G Tbase v₀ rfl S hS_disj hS_adj
          have hb0 : Tbase.degree v₀ = 0 := by
            change Fintype.card (Tbase.neighborSet v₀) = 0
            rw [Fintype.card_eq_zero_iff]; exact ⟨fun x => False.elim x.2⟩
          have hc' : T0.degree v₀ = Tbase.degree v₀ + S.card := by convert hc
          omega
        rw [G.card_neighborFinset_eq_degree] at hdv0; omega
      · exact hv
    · intro hv; exact ⟨Or.inr hv, addStarSub_degree_new G Tbase v₀ rfl S hS_disj hS_adj hv⟩
  have hL0 : 6 ≤ (leafFinset T0).card := by
    rw [hL0eq, G.card_neighborFinset_eq_degree]; exact hdeg
  have hL0r : (6 : ℝ) ≤ ((leafFinset T0).card : ℝ) := by exact_mod_cast hL0
  exact hL0r.trans (ls_ge_leaves_of_subtree G hConn T0 hT0)

/--
The twin-triangle plug-in.  `hWconn` and `hA2` are the two remaining kernel hypotheses;
Theorem A is instantiated via `twin_W_hamPath_from_of_deg_le3`.
-/
theorem twin_tri_ls6_n12 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (u a b c : V) (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hNu : G.neighborFinset u = {z, a, b}) (hdz1 : G.degree z = 1)
    (hda3 : G.degree a = 3) (hdb3 : G.degree b = 3)
    (hc_ne_u : c ≠ u) (hn12 : Fintype.card V = 12)
    (htr : ¬ IsTraceable G) :
    (6 : ℝ) ≤ Ls G := by
  classical
  let W : Finset V := Finset.univ \ ({z, u, a, b, c} : Finset V)
  let S : Finset V := G.neighborFinset c ∩ W
  -- basic adjacencies from hNu
  have hzNu : z ∈ G.neighborFinset u := by rw [hNu]; exact Finset.mem_insert_self z ({a, b} : Finset V)
  have haNu : a ∈ G.neighborFinset u := by rw [hNu]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self a ({b} : Finset V))
  have hbNu : b ∈ G.neighborFinset u := by rw [hNu]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have huz : G.Adj u z := (G.mem_neighborFinset u z).mp hzNu
  have hua : G.Adj u a := (G.mem_neighborFinset u a).mp haNu
  have hub : G.Adj u b := (G.mem_neighborFinset u b).mp hbNu
  -- N(z) = {u}
  have hNz : G.neighborFinset z = {u} := by
    rw [← G.card_neighborFinset_eq_degree] at hdz1
    exact Eq.symm (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset z u).mpr huz.symm))
      (by rw [Finset.card_singleton]; omega))
  -- pairwise distinctness
  have ha_ne_b : a ≠ b := hab.ne
  have hz_ne_u : z ≠ u := huz.ne.symm
  have hu_ne_a : u ≠ a := hua.ne
  have hu_ne_b : u ≠ b := hub.ne
  have hz_ne_c : z ≠ c := by
    intro h
    have hza : G.Adj z a := h ▸ hac.symm
    have ha_u : a = u := Finset.mem_singleton.mp (hNz ▸ (G.mem_neighborFinset z a).mpr hza)
    exact hua.ne ha_u.symm
  have hc_ne_z : c ≠ z := hz_ne_c.symm
  have hu_ne_c : u ≠ c := hc_ne_u.symm
  have ha_ne_c : a ≠ c := hac.ne
  have hb_ne_c : b ≠ c := hbc.ne
  have hz_ne_a : z ≠ a := by
    intro h
    have hzb : G.Adj z b := h ▸ hab
    have hb_u : b = u := Finset.mem_singleton.mp (hNz ▸ (G.mem_neighborFinset z b).mpr hzb)
    exact hub.ne hb_u.symm
  have hz_ne_b : z ≠ b := by
    intro h
    have hza : G.Adj z a := h ▸ hab.symm
    have ha_u : a = u := Finset.mem_singleton.mp (hNz ▸ (G.mem_neighborFinset z a).mpr hza)
    exact hua.ne ha_u.symm
  -- c is not adjacent to z or u
  have hc_not_z_adj : ¬ G.Adj c z := by
    intro hcz
    have hc_in : c ∈ ({u} : Finset V) := hNz ▸ (G.mem_neighborFinset z c).mpr hcz.symm
    exact hc_ne_u (Finset.mem_singleton.mp hc_in)
  have hc_not_u_adj : ¬ G.Adj c u := by
    intro hcu
    have hc_in : c ∈ ({z, a, b} : Finset V) := hNu ▸ (G.mem_neighborFinset u c).mpr hcu.symm
    rcases Finset.mem_insert.mp hc_in with hcz | hc'
    · exact hc_ne_z hcz
    · rcases Finset.mem_insert.mp hc' with hca | hcb
      · exact ha_ne_c hca.symm
      · exact hb_ne_c (Finset.mem_singleton.mp hcb).symm
  -- N(a) = {u,b,c}, N(b) = {u,a,c}
  have hu_not_bc : u ∉ ({b, c} : Finset V) := by
    intro h; rcases Finset.mem_insert.mp h with hub' | huc'
    · exact hu_ne_b hub'
    · exact hu_ne_c (Finset.mem_singleton.mp huc')
  have hb_not_c : b ∉ ({c} : Finset V) := by
    intro h; exact hb_ne_c (Finset.mem_singleton.mp h)
  have hNa : G.neighborFinset a = ({u, b, c} : Finset V) := by
    refine (Finset.eq_of_subset_of_card_le ?sub ?card).symm
    · intro x hx
      rcases Finset.mem_insert.mp hx with hxu | hx'
      · simpa [hxu] using (G.mem_neighborFinset a u).mpr hua.symm
      · rcases Finset.mem_insert.mp hx' with hxb | hxc
        · simpa [hxb] using (G.mem_neighborFinset a b).mpr hab
        · simpa [Finset.mem_singleton.mp hxc] using (G.mem_neighborFinset a c).mpr hac
    · have hcard3 : ({u, b, c} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem hu_not_bc, Finset.card_insert_of_notMem hb_not_c, Finset.card_singleton]
      have hNacard : (G.neighborFinset a).card = 3 := by rw [G.card_neighborFinset_eq_degree, hda3]
      omega
  have hu_not_ac : u ∉ ({a, c} : Finset V) := by
    intro h; rcases Finset.mem_insert.mp h with hua' | huc'
    · exact hu_ne_a hua'
    · exact hu_ne_c (Finset.mem_singleton.mp huc')
  have ha_not_c : a ∉ ({c} : Finset V) := by
    intro h; exact ha_ne_c (Finset.mem_singleton.mp h)
  have hNb : G.neighborFinset b = ({u, a, c} : Finset V) := by
    apply Eq.symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases Finset.mem_insert.mp hx with hxu | hx'
      · simpa [hxu] using (G.mem_neighborFinset b u).mpr hub.symm
      · rcases Finset.mem_insert.mp hx' with hxa | hxc
        · simpa [hxa] using (G.mem_neighborFinset b a).mpr hab.symm
        · simpa [Finset.mem_singleton.mp hxc] using (G.mem_neighborFinset b c).mpr hbc
    · have hcard3 : ({u, a, c} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem hu_not_ac, Finset.card_insert_of_notMem ha_not_c, Finset.card_singleton]
      have hNacard : (G.neighborFinset b).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdb3]
      omega
  -- membership / non-membership in W
  have hz_notW : z ∉ W := by dsimp [W]; intro h; exact (Finset.mem_sdiff.mp h).2 (by simp)
  have hu_notW : u ∉ W := by dsimp [W]; intro h; exact (Finset.mem_sdiff.mp h).2 (by simp)
  have ha_notW : a ∉ W := by dsimp [W]; intro h; exact (Finset.mem_sdiff.mp h).2 (by simp)
  have hb_notW : b ∉ W := by dsimp [W]; intro h; exact (Finset.mem_sdiff.mp h).2 (by simp)
  have hc_notW : c ∉ W := by dsimp [W]; intro h; exact (Finset.mem_sdiff.mp h).2 (by simp)
  have hW_mem : ∀ v : V, v ∈ W → v ∉ ({z, u, a, b, c} : Finset V) := fun v hv => (Finset.mem_sdiff.mp hv).2
  have hcover : Finset.univ = W ∪ ({z, u, a, b, c} : Finset V) := by
    dsimp [W]
    ext x
    constructor
    · intro _
      by_cases h : x ∈ ({z, u, a, b, c} : Finset V)
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, h⟩)
    · intro hx; exact Finset.mem_univ x
  -- W.card = 7
  have hWcard : W.card = 7 := by
    have hu_not_abc : u ∉ ({a, b, c} : Finset V) := by
      intro h; rcases Finset.mem_insert.mp h with hua' | h'
      · exact hu_ne_a hua'
      · rcases Finset.mem_insert.mp h' with hub' | huc'
        · exact hu_ne_b hub'
        · exact hu_ne_c (Finset.mem_singleton.mp huc')
    have hz_not_uabc : z ∉ ({u, a, b, c} : Finset V) := by
      intro h; rcases Finset.mem_insert.mp h with hzu' | h'
      · exact hz_ne_u hzu'
      · rcases Finset.mem_insert.mp h' with hza' | h''
        · exact hz_ne_a hza'
        · rcases Finset.mem_insert.mp h'' with hzb' | hzc'
          · exact hz_ne_b hzb'
          · exact hz_ne_c (Finset.mem_singleton.mp hzc')
    have ha_not_bc : a ∉ ({b, c} : Finset V) := by
      intro h; rcases Finset.mem_insert.mp h with hab' | hac'
      · exact ha_ne_b hab'
      · exact ha_ne_c (Finset.mem_singleton.mp hac')
    have hb_not_c : b ∉ ({c} : Finset V) := by
      intro h; exact hb_ne_c (Finset.mem_singleton.mp h)
    have hcard5 : ({z, u, a, b, c} : Finset V).card = 5 := by
      rw [Finset.card_insert_of_notMem hz_not_uabc, Finset.card_insert_of_notMem hu_not_abc,
        Finset.card_insert_of_notMem ha_not_bc, Finset.card_insert_of_notMem hb_not_c, Finset.card_singleton]
    have hWcard' : W.card = Fintype.card V - 5 := by
      dsimp [W]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard5, Finset.card_univ]
    omega
  -- "only c connects W to the outside"
  have hW_nbr_sub : ∀ v ∈ W, G.neighborFinset v ⊆ insert c W := by
    intro v hv w hw
    have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    by_cases hwW : w ∈ W
    · exact Finset.mem_insert_of_mem hwW
    · have hw_core : w ∈ ({z, u, a, b, c} : Finset V) := by
        have huniv : w ∈ Finset.univ := Finset.mem_univ w
        rw [hcover] at huniv
        exact (Finset.mem_union.mp huniv).resolve_left hwW
      rcases Finset.mem_insert.mp hw_core with hwz | hw_rest
      · have hzv : G.Adj z v := hwz ▸ hvw.symm
        have hv_u : v = u := Finset.mem_singleton.mp (hNz ▸ (G.mem_neighborFinset z v).mpr hzv)
        exact False.elim (hu_notW (hv_u ▸ hv))
      · rcases Finset.mem_insert.mp hw_rest with hwu | hw_rest'
        · have huv : G.Adj u v := hwu ▸ hvw.symm
          have hv_in : v ∈ ({z, a, b} : Finset V) := hNu ▸ (G.mem_neighborFinset u v).mpr huv
          rcases Finset.mem_insert.mp hv_in with hvz | hv'
          · exact False.elim (hz_notW (hvz ▸ hv))
          · rcases Finset.mem_insert.mp hv' with hva | hvb
            · exact False.elim (ha_notW (hva ▸ hv))
            · exact False.elim (hb_notW (Finset.mem_singleton.mp hvb ▸ hv))
        · rcases Finset.mem_insert.mp hw_rest' with hwa | hw_rest''
          · have hav : G.Adj a v := hwa ▸ hvw.symm
            have hv_in : v ∈ ({u, b, c} : Finset V) := hNa ▸ (G.mem_neighborFinset a v).mpr hav
            rcases Finset.mem_insert.mp hv_in with hvu | hv'
            · exact False.elim (hu_notW (hvu ▸ hv))
            · rcases Finset.mem_insert.mp hv' with hvb | hvc
              · exact False.elim (hb_notW (hvb ▸ hv))
              · exact False.elim (hc_notW (Finset.mem_singleton.mp hvc ▸ hv))
          · rcases Finset.mem_insert.mp hw_rest'' with hwb | hwc
            · have hbv : G.Adj b v := hwb ▸ hvw.symm
              have hv_in : v ∈ ({u, a, c} : Finset V) := hNb ▸ (G.mem_neighborFinset b v).mpr hbv
              rcases Finset.mem_insert.mp hv_in with hvu | hv'
              · exact False.elim (hu_notW (hvu ▸ hv))
              · rcases Finset.mem_insert.mp hv' with hva | hvc
                · exact False.elim (ha_notW (hva ▸ hv))
                · exact False.elim (hc_notW (Finset.mem_singleton.mp hvc ▸ hv))
            · rw [Finset.mem_singleton.mp hwc]; exact Finset.mem_insert_self c W
  -- S nonempty
  have hS_nonempty : S.Nonempty := by
    have hdegc : 3 ≤ G.degree c := hrest c hc_ne_z
    rw [← G.card_neighborFinset_eq_degree] at hdegc
    have hNc_sub : G.neighborFinset c ⊆ insert a (insert b S) := by
      intro x hx
      have hcx : G.Adj c x := (G.mem_neighborFinset c x).mp hx
      by_cases hxW : x ∈ W
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hx, hxW⟩))
      · have hx_core : x ∈ ({z, u, a, b, c} : Finset V) := by
          have huniv : x ∈ Finset.univ := Finset.mem_univ x
          rw [hcover] at huniv
          exact (Finset.mem_union.mp huniv).resolve_left hxW
        rcases Finset.mem_insert.mp hx_core with hxz | hx_rest
        · exact False.elim (hc_not_z_adj (hxz ▸ hcx))
        · rcases Finset.mem_insert.mp hx_rest with hxu | hx_rest'
          · exact False.elim (hc_not_u_adj (hxu ▸ hcx))
          · rcases Finset.mem_insert.mp hx_rest' with hxa | hx_rest''
            · rw [hxa]; exact Finset.mem_insert_self a (insert b S)
            · rcases Finset.mem_insert.mp hx_rest'' with hxb | hxc'
              · rw [hxb]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self b S)
              · exact False.elim (G.loopless.irrefl c ((Finset.mem_singleton.mp hxc') ▸ hcx))
    have hcard_le : (G.neighborFinset c).card ≤ S.card + 2 := by
      have h1 := Finset.card_le_card hNc_sub
      have h2 : (insert a (insert b S)).card ≤ S.card + 2 := by
        calc (insert a (insert b S)).card ≤ (insert b S).card + 1 := Finset.card_insert_le _ _
          _ ≤ (S.card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = S.card + 2 := by omega
      omega
    by_contra hSempty
    have hS0 : S.card = 0 := by
      have hSeq : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSempty
      rw [hSeq]; simp
    omega
  -- degree facts in W
  have hdegW_ge3_nS : ∀ v ∈ W, v ∉ S → 3 ≤ (G.neighborFinset v ∩ W).card := by
    intro v hvW hvS
    have hvz : v ≠ z := by intro h; exact hz_notW (h ▸ hvW)
    have hdeg : 3 ≤ G.degree v := hrest v hvz
    have hsub : G.neighborFinset v ⊆ W := by
      intro w hw
      have hw_cW : w ∈ insert c W := hW_nbr_sub v hvW hw
      rcases Finset.mem_insert.mp hw_cW with hwc | hwW
      · have hvS' : v ∈ S := by
          dsimp [S]
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c v).mpr (hwc ▸ (G.mem_neighborFinset v w).mp hw).symm, hvW⟩
        exact False.elim (hvS hvS')
      · exact hwW
    have hsub2 : G.neighborFinset v ⊆ G.neighborFinset v ∩ W := by
      intro w hw; exact Finset.mem_inter.mpr ⟨hw, hsub hw⟩
    have hcard : G.degree v ≤ (G.neighborFinset v ∩ W).card := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_le_card hsub2
    omega
  have hdegS_ge2 : ∀ s ∈ S, 2 ≤ (G.neighborFinset s ∩ W).card := by
    intro s hsS
    have hsW : s ∈ W := (Finset.mem_inter.mp hsS).2
    have hcs : G.Adj c s := (G.mem_neighborFinset c s).mp (Finset.mem_inter.mp hsS).1
    have hsz : s ≠ z := by intro h; exact hz_notW (h ▸ hsW)
    have hdeg : 3 ≤ G.degree s := hrest s hsz
    have hN_eq : G.neighborFinset s = (G.neighborFinset s ∩ W) ∪ ({c} : Finset V) := by
      ext x; constructor
      · intro hx
        have hxsub := hW_nbr_sub s hsW hx
        rcases Finset.mem_insert.mp hxsub with hxc | hxW
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hxc)
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxW⟩)
      · intro hx
        rcases Finset.mem_union.mp hx with hxinter | hxc
        · exact (Finset.mem_inter.mp hxinter).1
        · exact (Finset.mem_singleton.mp hxc) ▸ (G.mem_neighborFinset s c).mpr hcs.symm
    have hdisj : Disjoint (G.neighborFinset s ∩ W) ({c} : Finset V) := by
      rw [Finset.disjoint_singleton_right]
      intro hcW
      exact hc_notW (Finset.mem_inter.mp hcW).2
    have hNcard : (G.neighborFinset s).card = (G.neighborFinset s ∩ W).card + 1 := by
      have h := congrArg Finset.card hN_eq
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton] at h
      exact h
    have hcard : G.degree s = (G.neighborFinset s ∩ W).card + 1 := by
      rw [← G.card_neighborFinset_eq_degree]
      exact hNcard
    omega
  -- contrapositive of traceability (gluing direction already green)
  have hnoHam : ∀ s ∈ S, ¬ HasHamPathFrom G W s := by
    intro s hsS hP
    have hsW : s ∈ W := (Finset.mem_inter.mp hsS).2
    have hcs : G.Adj c s := (G.mem_neighborFinset c s).mp (Finset.mem_inter.mp hsS).1
    have htr' : IsTraceable G :=
      twin_tri_traceable_of_W_hamPath G z u a b c W huz.symm hua hub hab hac hbc
        hz_ne_u hz_ne_a hz_ne_b hz_ne_c hu_ne_a hu_ne_b hu_ne_c ha_ne_b ha_ne_c hb_ne_c
        (by dsimp [W]) s hcs hsW hP
    exact htr htr'
  have hdeg2_imp_S : ∀ v ∈ W, (G.neighborFinset v ∩ W).card = 2 → v ∈ S := by
    intro v hv h2
    by_contra hvS
    have h3 : 3 ≤ (G.neighborFinset v ∩ W).card := hdegW_ge3_nS v hv hvS
    omega
  have hdeg_ge2_all : ∀ v ∈ W, 2 ≤ (G.neighborFinset v ∩ W).card := by
    intro v hv
    by_cases hvS : v ∈ S
    · exact hdegS_ge2 v hvS
    · exact le_trans (by omega : 2 ≤ 3) (hdegW_ge3_nS v hv hvS)
  -- main case split
  by_cases hdc6 : 6 ≤ G.degree c
  · exact ls_ge_six_of_deg_ge_six_tt G hConn hdc6
  · have hdc_le5 : G.degree c ≤ 5 := by omega
    -- W is connected (component argument)
    have hWnonempty : W.Nonempty := Finset.card_pos.mp (by rw [hWcard]; omega)
    have hS_of_closed_proper : ∀ A : Finset V, A.Nonempty → A ⊆ W →
        (∀ v ∈ A, G.neighborFinset v ∩ W ⊆ A) → A ≠ W → ∃ s ∈ S, s ∈ A := by
      intro A hAnon hAsubW hAclosed hAne
      by_contra hnoS
      have hAclosedG : ∀ v ∈ A, G.neighborFinset v ⊆ A := by
        intro v hv w hw
        have hw_ins : w ∈ insert c W := hW_nbr_sub v (hAsubW hv) hw
        rcases Finset.mem_insert.mp hw_ins with hwc | hwW
        · have hvS : v ∈ S := by
            dsimp [S]
            exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c v).mpr (hwc ▸ (G.mem_neighborFinset v w).mp hw).symm, hAsubW hv⟩
          exact False.elim (hnoS ⟨v, hvS, hv⟩)
        · exact hAclosed v hv (Finset.mem_inter.mpr ⟨hw, hwW⟩)
      obtain ⟨x, hxA⟩ := hAnon
      have hy_exists : ∃ y : V, y ∉ A := by
        by_contra h
        have hW_A : W ⊆ A := by
          intro w hw; by_contra hwA; exact h ⟨w, hwA⟩
        exact hAne (Finset.ext (fun w => ⟨fun hw => hAsubW hw, fun hw => hW_A hw⟩))
      obtain ⟨y, hyA⟩ := hy_exists
      have hstep : ∀ {a b : V} (q : G.Walk a b), b = y → a ∈ A → False := by
        intro a b q
        induction q with
        | nil => intro hby ha; exact hyA (hby ▸ ha)
        | @cons a1 a2 _ hadj rest ih =>
          intro ha2y ha1
          by_cases ha2A : a2 ∈ A
          · exact ih ha2y ha2A
          · exact ha2A (hAclosedG a1 ha1 ((G.mem_neighborFinset a1 a2).mpr hadj))
      obtain ⟨p⟩ := hConn x y
      exact hstep p rfl hxA
    have hcard_ge3_of_closed : ∀ A : Finset V, A.Nonempty → A ⊆ W →
        (∀ v ∈ A, G.neighborFinset v ∩ W ⊆ A) → 3 ≤ A.card := by
      intro A hAnon hAsubW hAclosed
      obtain ⟨v0, hv0⟩ := hAnon
      have hv0W : v0 ∈ W := hAsubW hv0
      have h2 : 2 ≤ (G.neighborFinset v0 ∩ W).card := hdeg_ge2_all v0 hv0W
      have hsub1 : G.neighborFinset v0 ∩ W ⊆ G.neighborFinset v0 ∩ A := by
        intro w hw
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hAclosed v0 hv0 hw⟩
      have hsub2 : G.neighborFinset v0 ∩ A ⊆ A.erase v0 := by
        intro w hw
        have hvw : G.Adj v0 w := (G.mem_neighborFinset v0 w).mp (Finset.mem_inter.mp hw).1
        exact Finset.mem_erase.mpr ⟨hvw.ne.symm, (Finset.mem_inter.mp hw).2⟩
      have hle1 : 2 ≤ (G.neighborFinset v0 ∩ A).card := le_trans h2 (Finset.card_le_card hsub1)
      have hle2 : (G.neighborFinset v0 ∩ A).card ≤ (A.erase v0).card := Finset.card_le_card hsub2
      have hle3 : 2 ≤ (A.erase v0).card := le_trans hle1 hle2
      have hcard : (A.erase v0).card + 1 = A.card := by
        have h := Finset.card_erase_of_mem hv0
        omega
      omega
    have hcard3_all_S : ∀ A : Finset V, A ⊆ W → (∀ v ∈ A, G.neighborFinset v ∩ W ⊆ A) →
        A.card = 3 → ∀ v ∈ A, v ∈ S := by
      intro A hAsubW hAclosed hA3 v hv
      have hvW : v ∈ W := hAsubW hv
      have hdeg_le2 : (G.neighborFinset v ∩ W).card ≤ 2 := by
        have hsub : G.neighborFinset v ∩ W ⊆ A.erase v := by
          intro w hw
          have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
          exact Finset.mem_erase.mpr ⟨hvw.ne.symm, hAclosed v hv hw⟩
        have hle := Finset.card_le_card hsub
        have hcard : (A.erase v).card = 2 := by
          rw [Finset.card_erase_of_mem hv, hA3]
        omega
      have hge2 : 2 ≤ (G.neighborFinset v ∩ W).card := hdeg_ge2_all v hvW
      have h2 : (G.neighborFinset v ∩ W).card = 2 := by omega
      exact hdeg2_imp_S v hvW h2
    have hWconn' : IsConnectedSet G W := by
      refine ⟨hWnonempty, ?_⟩
      intro x hxW y hyW
      by_contra hxy
      let C : Finset V := W.filter (fun v => ReachIn G W x v)
      have hxC : x ∈ C := by dsimp [C]; exact Finset.mem_filter.mpr ⟨hxW, rIn_refl G W hxW⟩
      have hyC : y ∉ C := by
        dsimp [C]; intro hy
        exact hxy (Finset.mem_filter.mp hy).2
      have hCsubW : C ⊆ W := by dsimp [C]; exact Finset.filter_subset _ _
      have hCnonempty : C.Nonempty := ⟨x, hxC⟩
      have hCclosed : ∀ v ∈ C, G.neighborFinset v ∩ W ⊆ C := by
        intro v hv w hw
        have hvReach : ReachIn G W x v := (Finset.mem_filter.mp hv).2
        have hvW : v ∈ W := hCsubW hv
        have hwW : w ∈ W := (Finset.mem_inter.mp hw).2
        have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
        dsimp [C]
        exact Finset.mem_filter.mpr ⟨hwW, rIn_trans G W hvReach (rIn_step G W hvW hwW hvw)⟩
      have hCne : C ≠ W := by
        intro hCW
        exact hyC (by rw [hCW]; exact hyW)
      have hWdiff_sub : W \ C ⊆ W := Finset.sdiff_subset
      have hWdiff_nonempty : (W \ C).Nonempty := ⟨y, Finset.mem_sdiff.mpr ⟨hyW, hyC⟩⟩
      have hWdiff_closed : ∀ v ∈ W \ C, G.neighborFinset v ∩ W ⊆ W \ C := by
        intro v hv w hw
        have hvW : v ∈ W := (Finset.mem_sdiff.mp hv).1
        have hvC : v ∉ C := (Finset.mem_sdiff.mp hv).2
        have hwW : w ∈ W := (Finset.mem_inter.mp hw).2
        have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
        refine Finset.mem_sdiff.mpr ⟨hwW, ?_⟩
        intro hwC
        have hwReach : ReachIn G W x w := (Finset.mem_filter.mp hwC).2
        have hwW' : w ∈ W := hCsubW hwC
        have hvReach : ReachIn G W x v := rIn_trans G W hwReach (rIn_step G W hwW' hvW hvw.symm)
        exact hvC (Finset.mem_filter.mpr ⟨hvW, hvReach⟩)
      have hWdiff_ne : W \ C ≠ W := by
        intro h
        have hx_in : x ∈ W \ C := by rw [h]; exact hxW
        exact (Finset.mem_sdiff.mp hx_in).2 hxC
      have hS_C : ∃ s ∈ S, s ∈ C := hS_of_closed_proper C hCnonempty hCsubW hCclosed hCne
      have hS_Wdiff : ∃ s ∈ S, s ∈ W \ C :=
        hS_of_closed_proper (W \ C) hWdiff_nonempty hWdiff_sub hWdiff_closed hWdiff_ne
      have hCcard_ge3 : 3 ≤ C.card := hcard_ge3_of_closed C hCnonempty hCsubW hCclosed
      have hWdiff_card_ge3 : 3 ≤ (W \ C).card :=
        hcard_ge3_of_closed (W \ C) hWdiff_nonempty hWdiff_sub hWdiff_closed
      have hsum : C.card + (W \ C).card = 7 := by
        have hdisj : Disjoint C (W \ C) := by
          rw [Finset.disjoint_left]; intro t htC htWdiff
          exact (Finset.mem_sdiff.mp htWdiff).2 htC
        have h1 := Finset.card_union_of_disjoint hdisj
        rw [Finset.union_sdiff_of_subset hCsubW, hWcard] at h1
        exact h1.symm
      have hS_ge4 : 4 ≤ S.card := by
        have hcases : C.card = 3 ∨ (W \ C).card = 3 := by omega
        rcases hcases with hC3 | hWdiff3
        · have hCsubS : C ⊆ S := by intro v hv; exact hcard3_all_S C hCsubW hCclosed hC3 v hv
          obtain ⟨s2, hs2S, hs2Wdiff⟩ := hS_Wdiff
          have hs2_notC : s2 ∉ C := (Finset.mem_sdiff.mp hs2Wdiff).2
          have hinsert : insert s2 C ⊆ S := by
            intro t ht
            rcases Finset.mem_insert.mp ht with hts2 | htC
            · simpa [hts2] using hs2S
            · exact hCsubS htC
          have hcard : C.card + 1 ≤ S.card := by
            rw [← Finset.card_insert_of_notMem hs2_notC]
            exact Finset.card_le_card hinsert
          omega
        · have hWdiffsubS : W \ C ⊆ S := by
            intro v hv; exact hcard3_all_S (W \ C) hWdiff_sub hWdiff_closed hWdiff3 v hv
          obtain ⟨s2, hs2S, hs2C⟩ := hS_C
          have hs2_notWdiff : s2 ∉ W \ C := by intro h; exact (Finset.mem_sdiff.mp h).2 hs2C
          have hinsert : insert s2 (W \ C) ⊆ S := by
            intro t ht
            rcases Finset.mem_insert.mp ht with hts2 | htWdiff
            · simpa [hts2] using hs2S
            · exact hWdiffsubS htWdiff
          have hcard : (W \ C).card + 1 ≤ S.card := by
            rw [← Finset.card_insert_of_notMem hs2_notWdiff]
            exact Finset.card_le_card hinsert
          omega
      have hdegc_ge : S.card + 2 ≤ G.degree c := by
        have hsub : insert a (insert b S) ⊆ G.neighborFinset c := by
          intro x hx
          rcases Finset.mem_insert.mp hx with hxa | hx'
          · simpa [hxa] using (G.mem_neighborFinset c a).mpr hac.symm
          · rcases Finset.mem_insert.mp hx' with hxb | hxS
            · simpa [hxb] using (G.mem_neighborFinset c b).mpr hbc.symm
            · exact (Finset.mem_inter.mp hxS).1
        have ha_notin : a ∉ insert b S := by
          intro h
          rcases Finset.mem_insert.mp h with hab' | haS
          · exact ha_ne_b hab'
          · exact ha_notW (Finset.mem_inter.mp haS).2
        have hb_notin : b ∉ S := by
          intro hbS; exact hb_notW (Finset.mem_inter.mp hbS).2
        have hcard : (insert a (insert b S)).card = S.card + 2 := by
          rw [Finset.card_insert_of_notMem ha_notin, Finset.card_insert_of_notMem hb_notin]
        have hle := Finset.card_le_card hsub
        rw [← G.card_neighborFinset_eq_degree]
        rw [hcard] at hle
        exact hle
      have hdegc_ge6 : 6 ≤ G.degree c := by omega
      exact False.elim (by omega)
    by_cases h2low : ∃ s1 : V, ∃ s2 : V, s1 ∈ S ∧ s2 ∈ S ∧ s1 ≠ s2 ∧
        (G.neighborFinset s1 ∩ W).card = 2 ∧ (G.neighborFinset s2 ∩ W).card = 2
    · obtain ⟨s1, s2, hs1S, hs2S, hs12, hd1, hd2⟩ := h2low
      have hSle : (G.neighborFinset c ∩ W).card ≤ 3 := by
        have hsub : insert a (insert b S) ⊆ G.neighborFinset c := by
          intro x hx
          rcases Finset.mem_insert.mp hx with hxa | hx'
          · simpa [hxa] using (G.mem_neighborFinset c a).mpr hac.symm
          · rcases Finset.mem_insert.mp hx' with hxb | hxS
            · simpa [hxb] using (G.mem_neighborFinset c b).mpr hbc.symm
            · exact (Finset.mem_inter.mp hxS).1
        have ha_notin : a ∉ insert b S := by
          intro h
          rcases Finset.mem_insert.mp h with hab' | haS
          · exact ha_ne_b hab'
          · exact ha_notW (Finset.mem_inter.mp haS).2
        have hb_notin : b ∉ S := by
          intro hbS; exact hb_notW (Finset.mem_inter.mp hbS).2
        have hcard : (insert a (insert b S)).card = S.card + 2 := by
          rw [Finset.card_insert_of_notMem ha_notin, Finset.card_insert_of_notMem hb_notin]
        have hle := Finset.card_le_card hsub
        have hSle' : S.card + 2 ≤ G.degree c := by
          rw [← G.card_neighborFinset_eq_degree]
          rw [hcard] at hle
          exact hle
        have hSle'' : S.card ≤ 3 := by omega
        simpa [S] using hSle''
      have hdeg3' : ∀ v ∈ W, v ∉ G.neighborFinset c → 3 ≤ (G.neighborFinset v ∩ W).card := by
        intro v hv hvNc
        have hvS : v ∉ S := by
          intro hvS
          exact hvNc (Finset.mem_inter.mp hvS).1
        exact hdegW_ge3_nS v hv hvS
      exact twin_tri_hA2_kernel G hConn z u a b c hab hac hbc hNu hdz1 hda3 hc_ne_u
        W hz_notW hu_notW ha_notW hb_notW hc_notW hWcard hWconn' hSle hdeg3'
        s1 s2 hs1S hs2S hs12 hd1 hd2
    · by_cases h1low : ∃ s : V, s ∈ S ∧
          ((G.neighborFinset s ∩ W).card = 2 ∨ (G.neighborFinset s ∩ W).card = 3) ∧
          (∀ v : V, v ∈ W → v ≠ s → 3 ≤ (G.neighborFinset v ∩ W).card)
      · obtain ⟨s, hsS, h23, hmin⟩ := h1low
        have hsW : s ∈ W := (Finset.mem_inter.mp hsS).2
        have hP : HasHamPathFrom G W s :=
          twin_W_hamPath_from_of_deg_le3 G W hWcard (induce_connected_of_isConnectedSet_tt (G := G) hWconn')
            s hsW h23 hmin
        exact False.elim (hnoHam s hsS hP)
      · have hall_high : ∀ s ∈ S, 4 ≤ (G.neighborFinset s ∩ W).card := by
          intro s hsS
          have hsW : s ∈ W := (Finset.mem_inter.mp hsS).2
          by_contra hlt
          have hle3 : (G.neighborFinset s ∩ W).card ≤ 3 := by omega
          have hge2 : 2 ≤ (G.neighborFinset s ∩ W).card := hdegS_ge2 s hsS
          have h23s : (G.neighborFinset s ∩ W).card = 2 ∨ (G.neighborFinset s ∩ W).card = 3 := by omega
          by_cases hs2 : (G.neighborFinset s ∩ W).card = 2
          · have hmin : ∀ v ∈ W, v ≠ s → 3 ≤ (G.neighborFinset v ∩ W).card := by
              intro v hv hvs
              by_contra hlt3
              have h2v : (G.neighborFinset v ∩ W).card = 2 := by
                have hge2v := hdeg_ge2_all v hv
                omega
              have hvS' : v ∈ S := hdeg2_imp_S v hv h2v
              exact h2low ⟨s, v, hsS, hvS', hvs.symm, hs2, h2v⟩
            exact h1low ⟨s, hsS, Or.inl hs2, hmin⟩
          · have hs3 : (G.neighborFinset s ∩ W).card = 3 := by omega
            by_cases hex : ∃ v ∈ W, v ≠ s ∧ (G.neighborFinset v ∩ W).card = 2
            · obtain ⟨v, hv, hvs, h2v⟩ := hex
              have hvS' : v ∈ S := hdeg2_imp_S v hv h2v
              have hmin_v : ∀ w ∈ W, w ≠ v → 3 ≤ (G.neighborFinset w ∩ W).card := by
                intro w hw hwv
                by_contra hlt3
                have h2w : (G.neighborFinset w ∩ W).card = 2 := by
                  have hge2w := hdeg_ge2_all w hw
                  omega
                have hwS' : w ∈ S := hdeg2_imp_S w hw h2w
                exact h2low ⟨v, w, hvS', hwS', hwv.symm, h2v, h2w⟩
              exact h1low ⟨v, hvS', Or.inl h2v, hmin_v⟩
            · have hmin : ∀ v ∈ W, v ≠ s → 3 ≤ (G.neighborFinset v ∩ W).card := by
                intro v hv hvs
                have hge2v := hdeg_ge2_all v hv
                by_contra hlt3
                have h2v : (G.neighborFinset v ∩ W).card = 2 := by omega
                exact hex ⟨v, hv, hvs, h2v⟩
              exact h1low ⟨s, hsS, Or.inr hs3, hmin⟩
        obtain ⟨s, hsS⟩ := hS_nonempty
        have hsW : s ∈ W := (Finset.mem_inter.mp hsS).2
        have hdeg4 : 4 ≤ (G.neighborFinset s ∩ W).card := hall_high s hsS
        have hmin : ∀ v ∈ W, v ≠ s → 3 ≤ (G.neighborFinset v ∩ W).card := by
          intro v hv hvs
          by_cases hvS : v ∈ S
          · exact le_trans (by omega : 3 ≤ 4) (hall_high v hvS)
          · exact hdegW_ge3_nS v hv hvS
        obtain ⟨D, hDsub, hsD, hDcard, hDconn, hDdom⟩ :=
          W_cds_le3_of_deg_ge4 G W s hsW hWcard hdeg4 hmin
        have hcs : G.Adj c s := (G.mem_neighborFinset c s).mp (Finset.mem_inter.mp hsS).1
        let Dfull : Finset V := insert u (insert a (insert c D))
        have hDfullconn : IsConnectedSet G Dfull := by
          dsimp [Dfull]
          have h1 : IsConnectedSet G (insert c D) :=
            isConnectedSet_insert_of_adj G hDconn hsD hcs
          have h2 : IsConnectedSet G (insert a (insert c D)) :=
            isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self c D) hac
          exact isConnectedSet_insert_of_adj G h2 (Finset.mem_insert_self a (insert c D)) hua
        have hDfulldom : IsDomSet G Dfull := by
          dsimp [Dfull]
          intro v
          by_cases hvu : v = u
          · subst v
            exact ⟨u, Finset.mem_insert_self u _, Finset.mem_insert_self u (G.neighborFinset u)⟩
          · by_cases hvz : v = z
            · subst v
              exact ⟨u, Finset.mem_insert_self u _, Finset.mem_insert_of_mem ((G.mem_neighborFinset z u).mpr huz.symm)⟩
            · by_cases hva : v = a
              · subst v
                exact ⟨u, Finset.mem_insert_self u _, Finset.mem_insert_of_mem ((G.mem_neighborFinset a u).mpr hua.symm)⟩
              · by_cases hvb : v = b
                · subst v
                  exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_insert_self a (insert c D)),
                      Finset.mem_insert_of_mem ((G.mem_neighborFinset b a).mpr hab.symm)⟩
                · by_cases hvc : v = c
                  · subst v
                    exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_insert_self a (insert c D)),
                        Finset.mem_insert_of_mem ((G.mem_neighborFinset c a).mpr hac.symm)⟩
                  · have hvW : v ∈ W := by
                      have huniv : v ∈ Finset.univ := Finset.mem_univ v
                      rw [hcover] at huniv
                      exact (Finset.mem_union.mp huniv).resolve_right (by
                        intro hv_core
                        rcases Finset.mem_insert.mp hv_core with hvz' | hr
                        · exact hvz hvz'
                        · rcases Finset.mem_insert.mp hr with hvu' | hr'
                          · exact hvu hvu'
                          · rcases Finset.mem_insert.mp hr' with hva' | hr''
                            · exact hva hva'
                            · rcases Finset.mem_insert.mp hr'' with hvb' | hvc'
                              · exact hvb hvb'
                              · exact hvc (Finset.mem_singleton.mp hvc'))
                    obtain ⟨y, hyD, hycl⟩ := hDdom v hvW
                    exact ⟨y, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyD)), hycl⟩
        have hDfullcard : Dfull.card ≤ 6 := by
          dsimp [Dfull]
          calc (insert u (insert a (insert c D))).card
              ≤ (insert a (insert c D)).card + 1 := Finset.card_insert_le _ _
            _ ≤ ((insert c D).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ ≤ ((D.card + 1) + 1) + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
            _ ≤ 6 := by omega
        have hL := ls_ge_of_cds G Dfull hDfullconn hDfulldom
        have h6 : (6 : ℝ) ≤ ((Fintype.card V - Dfull.card : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 6 ≤ Fintype.card V - Dfull.card)
        exact h6.trans hL

end WOWII190
