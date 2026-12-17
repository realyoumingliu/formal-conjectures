import WOWII190.CaseS2
import WOWII190.AlonAndDM

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Bridge Module: `AlonAndDM` + `TreeExt` + `CaseS2` (0 sorry) -/

/-- Lift any spanning tree of an injectively mapped connected graph `f : G' →g G`
to a subtree of `G`, yielding `Ls G' ≤ Ls G` via `ls_ge_leaves_of_subtree`! -/
theorem ls_ge_of_hom_injective {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (G' : SimpleGraph W) [DecidableRel G'.Adj] (hG' : G'.Connected)
    (f : G' →g G) (hf : Function.Injective f) :
    Ls G' ≤ Ls G := by
  haveI : Nonempty W := hG'.nonempty
  have hne : ({T' : Subgraph G' | T'.IsSpanning ∧ IsTree T'.coe}).Nonempty := by
    let w0 : W := Classical.arbitrary W
    let T0 : Subgraph G' :=
      { verts := {w0}
        Adj := fun _ _ => False
        adj_sub := fun h => False.elim h
        edge_vert := fun h => False.elim h
        symm := ⟨fun _ _ h => False.elim h⟩ }
    have hT0 : IsTree T0.coe := by
      haveI : Nonempty T0.verts := ⟨⟨w0, rfl⟩⟩
      refine ⟨SimpleGraph.Connected.mk fun a b => ?_, fun _ p hp => ?_⟩
      · have ha : a = ⟨w0, rfl⟩ := Subtype.ext a.2
        have hb : b = ⟨w0, rfl⟩ := Subtype.ext b.2
        rw [ha, hb]
      · cases p with
        | nil => exact absurd hp.three_le_length (by simp)
        | cons hadj _ => exact False.elim hadj
    have hex_sp : ∀ (k : ℕ) (T : Subgraph G'), IsTree T.coe → T.verts.Nonempty →
        Fintype.card W - T.verts.toFinset.card ≤ k →
        ∃ T' : Subgraph G', T'.IsSpanning ∧ IsTree T'.coe := by
      intro k
      induction k with
      | zero =>
        intro T hT _ hk
        refine ⟨T, ?_, hT⟩
        intro w
        by_contra hw
        have hlt : T.verts.toFinset.card < Fintype.card W := by
          have hss : T.verts.toFinset ⊂ Finset.univ :=
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h =>
              hw (Set.mem_toFinset.mp (h ▸ Finset.mem_univ w))⟩
          simpa using Finset.card_lt_card hss
        omega
      | succ k ih =>
        intro T hT hTne hk
        by_cases hsp : T.IsSpanning
        · exact ⟨T, hsp, hT⟩
        · have hex_out : ∃ x : W, x ∉ T.verts := by
            by_contra hall; push Not at hall; exact hsp hall
          obtain ⟨x0, hx0⟩ := hex_out
          obtain ⟨y0, hy0⟩ := hTne
          let Q (ℓ : ℕ) : Prop :=
            ∃ y ∈ T.verts, ∃ x, x ∉ T.verts ∧ ∃ p : G'.Walk y x, p.length = ℓ
          have hQex : ∃ ℓ, Q ℓ := by
            obtain ⟨p⟩ := hG' y0 x0
            exact ⟨p.length, y0, hy0, x0, hx0, p, rfl⟩
          let ℓ := Nat.find hQex
          obtain ⟨y1, hy1, x1, hx1, p1, hp1len⟩ := Nat.find_spec hQex
          have hQmin : ∀ ℓ' < ℓ, ¬ Q ℓ' := fun ℓ' hlt => Nat.find_min hQex hlt
          have hex_edge : ∃ x y : W, x ∉ T.verts ∧ y ∈ T.verts ∧ G'.Adj x y := by
            cases p1 with
            | nil => exact absurd hy1 hx1
            | @cons _ u _ hadj rest =>
              by_cases hu : u ∈ T.verts
              · exact absurd ⟨u, hu, x1, hx1, rest, rfl⟩
                  (hQmin rest.length (by simp at hp1len; omega))
              · exact ⟨u, y1, hu, hy1, hadj.symm⟩
          obtain ⟨x, y, hx, hy, hadj⟩ := hex_edge
          let T' := addLeafSub T x y hy hadj
          have hT'tr : IsTree T'.coe := isTree_addLeafSub G' T hT x y hx hy hadj
          have hcard_gt : T'.verts.toFinset.card = T.verts.toFinset.card + 1 := by
            have h1 : T'.verts.toFinset = insert x T.verts.toFinset := by
              ext z; simp [T', addLeafSub]
            rw [h1, Finset.card_insert_of_notMem (by simpa using hx)]
          exact ih T' hT'tr ⟨x, Set.mem_insert x T.verts⟩ (by omega)
    exact hex_sp (Fintype.card W) T0 hT0 ⟨w0, rfl⟩ (Nat.sub_le _ _)
  conv_lhs => unfold Ls
  apply csSup_le (hne.image _)
  rintro _ ⟨T', ⟨hT'sp, hT'tr⟩, rfl⟩
  let T : Subgraph G :=
    { verts := Set.range f
      Adj := fun a b => ∃ u v : W, a = f u ∧ b = f v ∧ T'.Adj u v
      adj_sub := by rintro a b ⟨u, v, rfl, rfl, hadj⟩; exact f.map_rel (T'.adj_sub hadj)
      edge_vert := by rintro a b ⟨u, _, rfl, _, _⟩; exact ⟨u, rfl⟩
      symm := ⟨fun a b ⟨u, v, ha, hb, hadj⟩ => ⟨v, u, hb, ha, T'.adj_symm hadj⟩⟩ }
  have hbij_verts : Function.Bijective (fun x : T'.verts => (⟨f x.1, ⟨x.1, rfl⟩⟩ : T.verts)) := by
    refine ⟨fun a b h => Subtype.ext (hf (congrArg Subtype.val h)), ?_⟩
    rintro ⟨a, ⟨u, rfl⟩⟩
    exact ⟨⟨u, hT'sp u⟩, rfl⟩
  let eVerts : T'.verts ≃ T.verts := Equiv.ofBijective _ hbij_verts
  have hT_iso : T'.coe ≃g T.coe :=
    { toEquiv := eVerts
      map_rel_iff' := by
        intro ⟨u, _⟩ ⟨v, _⟩
        change (∃ u' v' : W, f u = f u' ∧ f v = f v' ∧ T'.Adj u' v') ↔ T'.Adj u v
        constructor
        · rintro ⟨u', v', hu, hv, hadj⟩; rw [hf hu, hf hv]; exact hadj
        · intro hadj; exact ⟨u, v, rfl, rfl, hadj⟩ }
  have hT_tree : IsTree T.coe := by
    refine ⟨?_, ?_⟩
    · haveI : Nonempty T.verts := ⟨⟨f (Classical.arbitrary W), ⟨Classical.arbitrary W, rfl⟩⟩⟩
      refine SimpleGraph.Connected.mk fun a b => ?_
      obtain ⟨p⟩ := hT'tr.connected (hT_iso.symm a) (hT_iso.symm b)
      exact ⟨(p.map hT_iso.toHom).copy (hT_iso.apply_symm_apply a) (hT_iso.apply_symm_apply b)⟩
    · intro v p hp
      exact hT'tr.isAcyclic (p.map hT_iso.symm.toHom) (hp.map hT_iso.symm.injective)
  have hdeg_eq : ∀ (x : W) (inst1 : Fintype (T.neighborSet (f x))) (inst2 : Fintype (T'.neighborSet x)),
      @Subgraph.degree V G T (f x) inst1 = @Subgraph.degree W G' T' x inst2 := by
    intro x inst1 inst2
    change @Fintype.card (T.neighborSet (f x)) inst1 = @Fintype.card (T'.neighborSet x) inst2
    have hbij_n : Function.Bijective
        (fun y : T'.neighborSet x => (⟨f y.1, ⟨x, y.1, rfl, rfl, y.2⟩⟩ : T.neighborSet (f x))) := by
      refine ⟨fun a b h => Subtype.ext (hf (congrArg Subtype.val h)), ?_⟩
      rintro ⟨a, ⟨u, v, hfu, rfl, hadj⟩⟩
      have hxu : x = u := hf hfu
      subst hxu
      exact ⟨⟨v, hadj⟩, rfl⟩
    exact (@Fintype.card_congr _ _ inst2 inst1 (Equiv.ofBijective _ hbij_n)).symm
  have hls := ls_ge_leaves_of_subtree G hG T hT_tree
  dsimp only
  refine le_trans (Nat.cast_le.mpr ?_) hls
  refine Finset.card_le_card_of_injOn f (fun v hv => ?_) (fun a _ b _ h => hf h)
  rw [Finset.mem_coe, Finset.mem_filter] at hv ⊢
  refine ⟨?_, (hdeg_eq v _ _).trans hv.2⟩
  exact (@Set.mem_toFinset V T.verts (@Subtype.fintype V (· ∈ T.verts) (fun a => Classical.propDecidable _) _) (f v)).mpr ⟨v, rfl⟩

/-- Elementary linear upper bound on `Real.log` using `(11/10)^40 > 45`: `∀ x > 0, log x ≤ 3 + x / 45`. -/
lemma real_log_le_linear_45 {x : ℝ} (hx : 0 < x) : Real.log x ≤ 3 + x / 45 := by
  have he : (11 / 10 : ℝ) ≤ Real.exp (1 / 10 : ℝ) := by
    have := Real.add_one_le_exp (1 / 10 : ℝ); linarith
  have he4_gt : (45 : ℝ) ≤ Real.exp 4 := by
    have h4 : Real.exp 4 = (Real.exp (1 / 10 : ℝ)) ^ 40 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    have hpow : (11 / 10 : ℝ) ^ 40 ≤ (Real.exp (1 / 10 : ℝ)) ^ 40 := by gcongr
    norm_num at hpow ⊢; linarith
  have he4_pos : 0 < Real.exp 4 := Real.exp_pos 4
  have h1 : Real.log (x / Real.exp 4) ≤ x / Real.exp 4 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hx he4_pos)
  rw [Real.log_div hx.ne' he4_pos.ne', Real.log_exp] at h1
  have h2 : x / Real.exp 4 ≤ x / 45 :=
    div_le_div_of_nonneg_left hx.le (by norm_num) he4_gt
  linarith

/-- Elementary linear upper bound on `Real.log` using `(11/10)^50 > 117`: `∀ x > 0, log x ≤ 4 + x / 117`. -/
lemma real_log_le_linear_117 {x : ℝ} (hx : 0 < x) : Real.log x ≤ 4 + x / 117 := by
  have he : (11 / 10 : ℝ) ≤ Real.exp (1 / 10 : ℝ) := by
    have := Real.add_one_le_exp (1 / 10 : ℝ); linarith
  have he5_gt : (117 : ℝ) ≤ Real.exp 5 := by
    have h5 : Real.exp 5 = (Real.exp (1 / 10 : ℝ)) ^ 50 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h5]
    have hpow : (11 / 10 : ℝ) ^ 50 ≤ (Real.exp (1 / 10 : ℝ)) ^ 50 := by gcongr
    norm_num at hpow ⊢; linarith
  have he5_pos : 0 < Real.exp 5 := Real.exp_pos 5
  have h1 : Real.log (x / Real.exp 5) ≤ x / Real.exp 5 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hx he5_pos)
  rw [Real.log_div hx.ne' he5_pos.ne', Real.log_exp] at h1
  have h2 : x / Real.exp 5 ≤ x / 117 :=
    div_le_div_of_nonneg_left hx.le (by norm_num) he5_gt
  linarith

/-- **Asymptotic Alon–DM Closure for `δ(G) ≥ s`, ALL `s ≥ 44`, ALL `n ≥ 3s`** (0 sorry)! -/
theorem alon_ls_ge_two_s_of_minDeg_ge44 [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {s : ℕ} (hs : 44 ≤ s)
    (hmin : ∀ v : V, s ≤ G.degree v) (hcard : 3 * s ≤ Fintype.card V) :
    (2 * s : ℝ) ≤ Ls G := by
  have hbound := alon_dm_ls_bound G hG s (by omega) hmin
  have hs_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have hlog : Real.log ((s : ℝ) + 1) ≤ 3 + ((s : ℝ) + 1) / 45 := real_log_le_linear_45 hs_pos
  have hsR : (44 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hnR : 3 * (s : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  have hfrac : 3 * (1 + Real.log ((s : ℝ) + 1)) / ((s : ℝ) + 1) ≤ 1 / 3 := by
    rw [div_le_iff₀ hs_pos]
    linarith
  have hmul : 3 * ((Fintype.card V : ℝ) * (1 + Real.log ((s : ℝ) + 1)) / ((s : ℝ) + 1)) ≤
      (Fintype.card V : ℝ) / 3 := by
    have h1 : 3 * ((Fintype.card V : ℝ) * (1 + Real.log ((s : ℝ) + 1)) / ((s : ℝ) + 1)) =
        (Fintype.card V : ℝ) * (3 * (1 + Real.log ((s : ℝ) + 1)) / ((s : ℝ) + 1)) := by ring
    rw [h1]
    have hn0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := by positivity
    nlinarith
  linarith

/-- **Asymptotic Alon–DM Closure for `δ(G) ≥ s`, ALL `s ≥ 86`, ALL `n ≥ 2.5 s`** (0 sorry)! -/
theorem alon_ls_ge_two_s_of_minDeg_ge86_half [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {s : ℕ} (hs : 86 ≤ s)
    (hmin : ∀ v : V, s ≤ G.degree v) (hcard : 5 * s ≤ 2 * Fintype.card V) :
    (2 * s : ℝ) ≤ Ls G := by
  have hbound := alon_dm_ls_bound G hG s (by omega) hmin
  have hs_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have hlog : Real.log ((s : ℝ) + 1) ≤ 4 + ((s : ℝ) + 1) / 117 := real_log_le_linear_117 hs_pos
  have hsR : (86 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hnR : 5 * (s : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by exact_mod_cast hcard
  have hfrac : 3 * (1 + Real.log ((s : ℝ) + 1)) / ((s : ℝ) + 1) ≤ 1 / 5 := by
    rw [div_le_iff₀ hs_pos]
    linarith
  have hmul : 3 * ((Fintype.card V : ℝ) * (1 + Real.log ((s : ℝ) + 1)) / ((s : ℝ) + 1)) ≤
      (Fintype.card V : ℝ) / 5 := by
    have h1 : 3 * ((Fintype.card V : ℝ) * (1 + Real.log ((s : ℝ) + 1)) / ((s : ℝ) + 1)) =
        (Fintype.card V : ℝ) * (3 * (1 + Real.log ((s : ℝ) + 1)) / ((s : ℝ) + 1)) := by ring
    rw [h1]
    have hn0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := by positivity
    nlinarith
  linarith

/-- **Asymptotic Alon–DM Closure for `δ(G) < s` (`G - z` connected), ALL `s ≥ 45`, ALL `n ≥ 3s + 1`** (0 sorry)! -/
theorem alon_ls_ge_two_s_of_del_z_conn_ge45 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {s : ℕ} (hs : 45 ≤ s) (z : V)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hG'conn : (G.induce {v : V | v ≠ z}).Connected)
    (hcard : 3 * s + 1 ≤ Fintype.card V) :
    (2 * s : ℝ) ≤ Ls G := by
  let S : Set V := {v : V | v ≠ z}
  let G' := G.induce S
  haveI : Nonempty S := hG'conn.nonempty
  have hcardS : Fintype.card S = Fintype.card V - 1 := by
    rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp [S]),
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
  have hminG' : ∀ v : S, s - 1 ≤ G'.degree v := by
    intro v
    have h1 := hrest v.1 v.2
    rw [← G.card_neighborFinset_eq_degree] at h1
    rw [← G'.card_neighborFinset_eq_degree]
    have hsub : (G.neighborFinset v.1).erase z ⊆ (G'.neighborFinset v).image Subtype.val := by
      intro w hw
      rw [Finset.mem_erase, G.mem_neighborFinset] at hw
      refine Finset.mem_image.mpr ⟨⟨w, hw.1⟩, ?_, rfl⟩
      rw [G'.mem_neighborFinset]; exact hw.2
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    by_cases hz : z ∈ G.neighborFinset v.1
    · have := Finset.card_erase_of_mem hz; omega
    · rw [Finset.erase_eq_of_notMem hz] at hle; omega
  have hbound := alon_dm_ls_bound G' hG'conn (s - 1) (by omega) hminG'
  have hcast_d : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by
    have : (s - 1 : ℕ) + 1 = s := by omega
    exact_mod_cast this
  rw [hcast_d] at hbound
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hlog : Real.log (s : ℝ) ≤ 3 + (s : ℝ) / 45 := real_log_le_linear_45 hs_pos
  have hsR : (45 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hn'R : 3 * (s : ℝ) ≤ (Fintype.card S : ℝ) := by
    have : 3 * s ≤ Fintype.card S := by omega
    exact_mod_cast this
  have hfrac : 3 * (1 + Real.log (s : ℝ)) / (s : ℝ) ≤ 1 / 3 := by
    rw [div_le_iff₀ hs_pos]
    linarith
  have hmul : 3 * ((Fintype.card S : ℝ) * (1 + Real.log (s : ℝ)) / (s : ℝ)) ≤
      (Fintype.card S : ℝ) / 3 := by
    have h1 : 3 * ((Fintype.card S : ℝ) * (1 + Real.log (s : ℝ)) / (s : ℝ)) =
        (Fintype.card S : ℝ) * (3 * (1 + Real.log (s : ℝ)) / (s : ℝ)) := by ring
    rw [h1]
    have hn0 : (0 : ℝ) ≤ (Fintype.card S : ℝ) := by positivity
    nlinarith
  have hLsG' : (2 * s : ℝ) ≤ Ls G' := by linarith
  let f : G' →g G := ⟨Subtype.val, fun h => h⟩
  exact hLsG'.trans (ls_ge_of_hom_injective G hG G' hG'conn f Subtype.val_injective)

end WOWII190
